import QpcMulti.SingularAttainment

namespace QpcMulti

/-! General scaling for homogeneous order factors.  The residual pair is an
ambient `(r,1)` and the order factor is `(f*r,1)`, whose ambient embedding is
`(f*r,f)`.  The two products are kept distinct throughout. -/

def residualPair (r : Int) : QPair := ⟨r, 1⟩

def scalarPair (k : Int) (x : QPair) : QPair := ⟨k * x.a, k * x.b⟩

def ambientProduct (T D : Int) : List QPair → QPair
  | [] => ⟨1, 0⟩
  | x :: xs => mul T D x (ambientProduct T D xs)

theorem scalarPair_mul (T D : Int) (k l : Int) (x y : QPair) :
    mul T D (scalarPair k x) (scalarPair l y) =
      scalarPair (k * l) (mul T D x y) := by
  cases x; cases y
  simp [scalarPair, mul]
  constructor <;> ring

theorem ambientProduct_eq_orderProduct_adapted
    (T D : Int) (f : Nat) (rs : List Int) :
    ambientProduct T D (rs.map (fun r => adapted f (homogeneousWitness f r))) =
      adapted f (orderProduct T D f (rs.map (homogeneousWitness f))) := by
  induction rs with
  | nil => simp [ambientProduct, orderProduct, adapted]
  | cons r rs ih =>
      simp only [List.map_cons, ambientProduct, orderProduct]
      rw [ih, adapted_orderMul]

theorem ambientProduct_homogeneous_scale
    (T D : Int) (f : Nat) (rs : List Int) :
    ambientProduct T D (rs.map (fun r => adapted f (homogeneousWitness f r))) =
      scalarPair ((f : Int) ^ rs.length)
        (ambientProduct T D (rs.map residualPair)) := by
  induction rs with
  | nil => simp [ambientProduct, scalarPair]
  | cons r rs ih =>
      simp only [List.map_cons, List.length_cons, ambientProduct]
      rw [ih]
      have hfirst : adapted f (homogeneousWitness f r) =
          scalarPair (f : Int) (residualPair r) := by
        simp [adapted, homogeneousWitness, residualPair, scalarPair]
      rw [hfirst, scalarPair_mul]
      simp only [scalarPair, pow_succ]
      congr 1
      all_goals ring

theorem orderProduct_homogeneous_scale
    {T D : Int} {f : Nat} {rs : List Int} (hf : 1 ≤ f)
    (hrs : 1 ≤ rs.length) :
    let residual := ambientProduct T D (rs.map residualPair)
    orderProduct T D f (rs.map (homogeneousWitness f)) =
      ⟨(f : Int) ^ rs.length * residual.a,
        (f : Int) ^ (rs.length - 1) * residual.b⟩ := by
  dsimp
  have ha := ambientProduct_homogeneous_scale T D f rs
  have hcoord : adapted f (orderProduct T D f (rs.map (homogeneousWitness f))) =
      scalarPair ((f : Int) ^ rs.length)
        (ambientProduct T D (rs.map residualPair)) := by
    rw [← ambientProduct_eq_orderProduct_adapted]
    exact ha
  cases hres : ambientProduct T D (rs.map residualPair) with
  | mk a b =>
      simp only [hres, scalarPair, adapted] at hcoord
      cases hprod : orderProduct T D f (rs.map (homogeneousWitness f)) with
      | mk A B =>
          simp only [hprod, adapted] at hcoord
          have hfa : A = (f : Int) ^ rs.length * a := by
            exact congrArg QPair.a hcoord
          have hfb : (f : Int) * B = (f : Int) ^ rs.length * b := by
            exact congrArg QPair.b hcoord
          rw [hfa]
          have hf0 : (f : Int) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hf)
          have hpow : (f : Int) ^ rs.length =
              (f : Int) * (f : Int) ^ (rs.length - 1) := by
            calc
              (f : Int) ^ rs.length = (f : Int) ^ (rs.length - 1 + 1) := by
                congr 1 <;> omega
              _ = (f : Int) ^ (rs.length - 1) * (f : Int) := by
                rw [pow_succ]
              _ = (f : Int) * (f : Int) ^ (rs.length - 1) := by ring
          have hfb' : (f : Int) * B =
              (f : Int) * ((f : Int) ^ (rs.length - 1) * b) := by
            calc
              (f : Int) * B = (f : Int) ^ rs.length * b := hfb
              _ = (f : Int) * ((f : Int) ^ (rs.length - 1) * b) := by
                rw [hpow]
                ring
          have hB : B = (f : Int) ^ (rs.length - 1) * b :=
            Int.eq_of_mul_eq_mul_left hf0 hfb'
          rw [hB]

theorem orderProduct_homogeneous_scale_first
    {T D : Int} {f : Nat} {r : Int} (hf : 1 ≤ f) {rs : List Int} :
    orderProduct T D f ((r :: rs).map (homogeneousWitness f)) =
      let residual := ambientProduct T D ((r :: rs).map residualPair)
      ⟨(f : Int) ^ (r :: rs).length * residual.a,
        (f : Int) ^ ((r :: rs).length - 1) * residual.b⟩ := by
  apply orderProduct_homogeneous_scale hf
  simp

/-! Content consequences of the scaling bridge. -/

theorem natVal_int_gcd_mul_left
    {p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (k : Nat) (hk : k ≠ 0) (x y : Int) (hz : Int.gcd x y ≠ 0) :
    QuadraticPowerContent.natVal p (Int.gcd ((k : Int) * x) ((k : Int) * y)) =
      QuadraticPowerContent.natVal p k +
        QuadraticPowerContent.natVal p (Int.gcd x y) := by
  rw [QuadraticPowerContent.int_gcd_mul_left]
  rw [QuadraticPowerContent.natVal_mul hp (by simpa using hk) hz]

theorem homogeneous_order_content_of_residual_unit
    {T D : Int} {p f h : Nat} {rs : List Int}
    (hrs : 1 ≤ rs.length) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hres : ambientProduct T D (rs.map residualPair) ≠ ⟨0, 0⟩)
    (hbunit : ¬ (p : Int) ∣
      (ambientProduct T D (rs.map residualPair)).b) :
    orderContentVal p
        (orderProduct T D f (rs.map (homogeneousWitness f))) =
      (rs.length - 1) * h := by
  cases hresprod : ambientProduct T D (rs.map residualPair) with
  | mk a b =>
    have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
    have hres' : (⟨a, b⟩ : QPair) ≠ ⟨0, 0⟩ := by
      intro hz
      apply hres
      rw [hresprod]
      cases hz
      rfl
    have hbunit' : ¬ (p : Int) ∣ b := by simpa [hresprod] using hbunit
    have hscale := orderProduct_homogeneous_scale (T := T) (D := D)
      (f := f) (rs := rs) hf hrs
    simp [hresprod] at hscale
    rw [hscale]
    change QuadraticPowerContent.natVal p
      (Int.gcd ((f : Int) ^ rs.length * a)
        ((f : Int) ^ (rs.length - 1) * b)) = (rs.length - 1) * h
    have hpow : (f : Int) ^ rs.length =
        (f : Int) ^ (rs.length - 1) * (f : Int) := by
      calc
        (f : Int) ^ rs.length = (f : Int) ^ (rs.length - 1 + 1) := by
          congr 1 <;> omega
        _ = (f : Int) ^ (rs.length - 1) * (f : Int) := by rw [pow_succ]
    have hgcd : Int.gcd ((f : Int) ^ rs.length * a)
        ((f : Int) ^ (rs.length - 1) * b) =
        ((f : Int) ^ (rs.length - 1)).natAbs *
          Int.gcd ((f : Int) * a) b := by
      rw [hpow]
      simpa [mul_assoc] using
        (Int.gcd_mul_left ((f : Int) ^ (rs.length - 1)) ((f : Int) * a) b)
    have hg : Int.gcd ((f : Int) * a) b ≠ 0 := by
      intro hg
      apply hres'
      have hab := Int.gcd_eq_zero_iff.mp hg
      rcases hab with ⟨ha, hb⟩
      have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left hf0
      cases ha0
      cases hb
      rfl
    rw [hgcd]
    have hpowNat : ((f : Int) ^ (rs.length - 1)).natAbs =
        f ^ (rs.length - 1) := by simp
    rw [hpowNat]
    rw [QuadraticPowerContent.natVal_mul hp (by positivity) (by simpa using hg)]
    rw [QuadraticPowerContent.natVal_pow hp (Nat.ne_of_gt hf)]
    have hvalf : QuadraticPowerContent.natVal p f = h := by
      simpa [conductorVal, QuadraticPowerContent.intVal] using hh
    rw [hvalf]
    have hunit : QuadraticPowerContent.natVal p (Int.gcd ((f : Int) * a) b) = 0 := by
      apply (QuadraticPowerContent.natVal_eq_zero_iff hp.two_le (by simpa using hg)).mpr
      intro hd
      apply hbunit'
      have hbd : (p : Int) ∣ Int.gcd ((f : Int) * a) b := by
        exact_mod_cast hd
      exact dvd_trans hbd (Int.gcd_dvd_right _ _)
    rw [hunit]
    omega

theorem homogeneous_ambient_content_of_residual_unit
    {T D : Int} {p f h : Nat} {rs : List Int}
    (hrs : 1 ≤ rs.length) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hres : ambientProduct T D (rs.map residualPair) ≠ ⟨0, 0⟩)
    (hbunit : ¬ (p : Int) ∣
      (ambientProduct T D (rs.map residualPair)).b) :
    ambientContentVal p f
        (orderProduct T D f (rs.map (homogeneousWitness f))) =
      rs.length * h := by
  cases hresprod : ambientProduct T D (rs.map residualPair) with
  | mk a b =>
    have hres' : (⟨a, b⟩ : QPair) ≠ ⟨0, 0⟩ := by
      intro hz
      apply hres
      rw [hresprod]
      cases hz
      rfl
    have hbunit' : ¬ (p : Int) ∣ b := by simpa [hresprod] using hbunit
    have hscale := orderProduct_homogeneous_scale (T := T) (D := D)
      (f := f) (rs := rs) hf hrs
    simp [hresprod] at hscale
    rw [hscale]
    change QuadraticPowerContent.natVal p
      (Int.gcd ((f : Int) ^ rs.length * a)
        ((f : Int) * ((f : Int) ^ (rs.length - 1) * b))) = rs.length * h
    have hpow : (f : Int) ^ rs.length =
        (f : Int) ^ (rs.length - 1) * (f : Int) := by
      calc
        (f : Int) ^ rs.length = (f : Int) ^ (rs.length - 1 + 1) := by
          congr 1 <;> omega
        _ = (f : Int) ^ (rs.length - 1) * (f : Int) := by rw [pow_succ]
    have hgcd : Int.gcd ((f : Int) ^ rs.length * a)
        ((f : Int) * ((f : Int) ^ (rs.length - 1) * b)) =
        ((f : Int) ^ rs.length).natAbs * Int.gcd a b := by
      rw [show (f : Int) * ((f : Int) ^ (rs.length - 1) * b) =
          (f : Int) ^ rs.length * b by rw [hpow]; ring]
      simpa [mul_assoc] using
        (Int.gcd_mul_left ((f : Int) ^ rs.length) a b)
    have hg : Int.gcd a b ≠ 0 := by
      intro hg
      apply hres'
      have hab := Int.gcd_eq_zero_iff.mp hg
      rcases hab with ⟨ha, hb⟩
      cases ha
      cases hb
      rfl
    rw [hgcd]
    have hpowNat : ((f : Int) ^ rs.length).natAbs = f ^ rs.length := by simp
    rw [hpowNat]
    rw [QuadraticPowerContent.natVal_mul hp (by positivity) (by simpa using hg)]
    rw [QuadraticPowerContent.natVal_pow hp (Nat.ne_of_gt hf)]
    have hvalf : QuadraticPowerContent.natVal p f = h := by
      simpa [conductorVal, QuadraticPowerContent.intVal] using hh
    rw [hvalf]
    have hunit : QuadraticPowerContent.natVal p (Int.gcd a b) = 0 := by
      apply (QuadraticPowerContent.natVal_eq_zero_iff hp.two_le (by simpa using hg)).mpr
      intro hd
      apply hbunit'
      exact dvd_trans (by exact_mod_cast hd) (Int.gcd_dvd_right _ _)
    rw [hunit]
    rfl

theorem homogeneous_order_content_of_residual_scalar_unit
    {T D : Int} {p f h : Nat} {rs : List Int}
    (hrs : 1 ≤ rs.length) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hres : ambientProduct T D (rs.map residualPair) ≠ ⟨0, 0⟩)
    (hbzero : (ambientProduct T D (rs.map residualPair)).b = 0)
    (haunit : ¬ (p : Int) ∣
      (ambientProduct T D (rs.map residualPair)).a) :
    orderContentVal p
        (orderProduct T D f (rs.map (homogeneousWitness f))) =
      rs.length * h := by
  cases hresprod : ambientProduct T D (rs.map residualPair) with
  | mk a b =>
    have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
    have hres' : (⟨a, b⟩ : QPair) ≠ ⟨0, 0⟩ := by
      intro hz
      apply hres
      rw [hresprod]
      cases hz
      rfl
    have haunit' : ¬ (p : Int) ∣ a := by simpa [hresprod] using haunit
    have hbzero' : b = 0 := by simpa [hresprod] using hbzero
    have hscale := orderProduct_homogeneous_scale (T := T) (D := D)
      (f := f) (rs := rs) hf hrs
    simp [hresprod] at hscale
    rw [hscale]
    rw [hbzero']
    simp only [orderContentVal]
    change QuadraticPowerContent.natVal p
      (Int.gcd ((f : Int) ^ rs.length * a)
        ((f : Int) ^ (rs.length - 1) * 0)) = rs.length * h
    simp only [mul_zero, Int.gcd_zero_right]
    rw [Int.natAbs_mul]
    have hpowNat : ((f : Int) ^ rs.length).natAbs = f ^ rs.length := by simp
    rw [hpowNat]
    rw [QuadraticPowerContent.natVal_mul hp (by positivity)
      (by simpa using (show a ≠ 0 from by
        intro ha; apply haunit'; simp [ha]))]
    rw [QuadraticPowerContent.natVal_pow hp (Nat.ne_of_gt hf)]
    have hvalf : QuadraticPowerContent.natVal p f = h := by
      simpa [conductorVal, QuadraticPowerContent.intVal] using hh
    rw [hvalf]
    have hunit : QuadraticPowerContent.natVal p (Int.gcd a 0) = 0 := by
      apply (QuadraticPowerContent.natVal_eq_zero_iff hp.two_le (by
        simpa using (show a ≠ 0 from by
          intro ha; apply haunit'; simp [ha]))).mpr
      intro hd
      apply haunit'
      exact dvd_trans (by exact_mod_cast hd) (Int.gcd_dvd_left _ _)
    have hunit' : QuadraticPowerContent.natVal p a.natAbs = 0 := by
      simpa using hunit
    rw [hunit']
    simp

theorem ambientContent_eq_orderContent_of_b_zero
    {p f : Nat} {x : QPair} (hb : x.b = 0) :
    ambientContentVal p f x = orderContentVal p x := by
  simp [ambientContentVal, orderContentVal, adapted, hb]

theorem homogeneous_ambient_content_of_residual_scalar_unit
    {T D : Int} {p f h : Nat} {rs : List Int}
    (hrs : 1 ≤ rs.length) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hres : ambientProduct T D (rs.map residualPair) ≠ ⟨0, 0⟩)
    (hbzero : (ambientProduct T D (rs.map residualPair)).b = 0)
    (haunit : ¬ (p : Int) ∣
      (ambientProduct T D (rs.map residualPair)).a) :
    ambientContentVal p f
        (orderProduct T D f (rs.map (homogeneousWitness f))) =
      rs.length * h := by
  have horder := homogeneous_order_content_of_residual_scalar_unit
    (T := T) (D := D) (p := p) (f := f) (h := h) (rs := rs)
    hrs hp hf hh hres hbzero haunit
  have hscale := orderProduct_homogeneous_scale (T := T) (D := D)
    (f := f) (rs := rs) hf hrs
  have hprod_b : (orderProduct T D f (rs.map (homogeneousWitness f))).b = 0 := by
    rw [hscale]
    simp [hbzero]
  calc
    ambientContentVal p f
        (orderProduct T D f (rs.map (homogeneousWitness f))) =
      orderContentVal p
        (orderProduct T D f (rs.map (homogeneousWitness f))) :=
      ambientContent_eq_orderContent_of_b_zero hprod_b
    _ = rs.length * h := horder

/-! Inert factors and their norm values. -/

theorem inert_quadF_unit
    {T D : Int} {p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hinert : CoordinateInertAt T D p) (r : Int) :
    ¬ (p : Int) ∣ quadF T D r := by
  rw [show quadF T D r = qNorm T D ⟨r, 1⟩ by simp [quadF, qNorm]]
  apply hinert r 1
  intro hd
  apply hp.ne_one
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)

theorem inert_quadF_nonzero
    {T D : Int} {p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hinert : CoordinateInertAt T D p) (r : Int) :
    quadF T D r ≠ 0 := by
  intro hz
  apply inert_quadF_unit hp hinert r
  rw [hz]
  exact dvd_zero _

theorem inert_homogeneous_factor_properties
    {T D : Int} {p f h : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p) (r : Int) :
    globallyPrimitive (homogeneousWitness f r) ∧
      locallyPrimitive p (homogeneousWitness f r) ∧
      orderNorm T D f (homogeneousWitness f r) ≠ 0 ∧
      orderNormValuation T D f p (homogeneousWitness f r) = 2 * h := by
  have hF := inert_quadF_nonzero hp hinert r
  have hval : QuadraticPowerContent.intVal p (quadF T D r) = 0 :=
    (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hF).mpr
      (inert_quadF_unit hp hinert r)
  refine ⟨?_, homogeneous_locallyPrimitive hp r, ?_, ?_⟩
  · simp [globallyPrimitive, content, homogeneousWitness]
  · rw [homogeneous_factor_norm_formula r]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hF
  · exact homogeneous_factor_valuation_eq hp hf hh hF hval

/-! Residual products used by the two inert parity constructions. -/

theorem mul_one_left (T D : Int) (x : QPair) :
    mul T D ⟨1, 0⟩ x = x := by
  cases x
  simp [mul]

theorem mul_one_right (T D : Int) (x : QPair) :
    mul T D x ⟨1, 0⟩ = x := by
  cases x
  simp [mul]

theorem mul_assoc_ambient (T D : Int) (x y z : QPair) :
    mul T D x (mul T D y z) = mul T D (mul T D x y) z := by
  cases x; cases y; cases z
  simp only [mul]
  congr 1 <;> ring

theorem ambientProduct_append (T D : Int) (xs ys : List QPair) :
    ambientProduct T D (xs ++ ys) =
      mul T D (ambientProduct T D xs) (ambientProduct T D ys) := by
  induction xs with
  | nil => simp [ambientProduct, mul_one_left]
  | cons x xs ih =>
      simp only [List.cons_append, ambientProduct]
      rw [ih, mul_assoc_ambient]

def inertEvenParams (T : Int) (q : Nat) : List Int :=
  (List.flatten (List.replicate (q - 1) ([0, -T] : List Int))) ++ [0, 1 - T]

def inertOddParams (T D : Int) (q : Nat) : List Int :=
  (List.flatten (List.replicate (q - 1) ([0, -T] : List Int))) ++ [0, 1 - T, D - T]

theorem ambientProduct_conjugate_pair (T D : Int) :
    ambientProduct T D ([0, -T].map residualPair) = ⟨-D, 0⟩ := by
  simp [ambientProduct, residualPair, mul]

theorem ambientProduct_even_tail (T D : Int) :
    ambientProduct T D ([0, 1 - T].map residualPair) = ⟨-D, 1⟩ := by
  simp [ambientProduct, residualPair, mul]

theorem ambientProduct_odd_tail (T D : Int) :
    ambientProduct T D ([0, 1 - T, D - T].map residualPair) =
      ⟨-D * (D + 1 - T), 0⟩ := by
  change mul T D ⟨0, 1⟩
      (mul T D ⟨1 - T, 1⟩
        (mul T D ⟨D - T, 1⟩ ⟨1, 0⟩)) = _
  rw [mul_one_right]
  simp only [mul]
  congr 1 <;> ring

theorem ambientProduct_replicate_conjugate (T D : Int) (k : Nat) :
    ambientProduct T D ((List.flatten (List.replicate k ([0, -T] : List Int))).map residualPair) =
      ⟨(-D) ^ k, 0⟩ := by
  induction k with
  | zero => simp [List.flatten, ambientProduct]
  | succ k ih =>
      rw [show List.replicate (Nat.succ k) ([0, -T] : List Int) =
          [0, -T] :: List.replicate k [0, -T] by rfl]
      simp only [List.flatten_cons, List.map_append]
      rw [ambientProduct_append, ambientProduct_conjugate_pair, ih]
      simp [mul, scalarPair]
      rw [pow_succ]
      ring

theorem ambientProduct_inert_even (T D : Int) (q : Nat) :
    ambientProduct T D (inertEvenParams T q |>.map residualPair) =
      ⟨(-D) ^ (q - 1) * (-D), (-D) ^ (q - 1)⟩ := by
  unfold inertEvenParams
  rw [List.map_append, ambientProduct_append,
    ambientProduct_replicate_conjugate, ambientProduct_even_tail]
  simp [mul]

theorem ambientProduct_inert_odd (T D : Int) (q : Nat) :
    ambientProduct T D (inertOddParams T D q |>.map residualPair) =
      ⟨(-D) ^ (q - 1) * (-D * (D + 1 - T)), 0⟩ := by
  unfold inertOddParams
  rw [List.map_append, ambientProduct_append,
    ambientProduct_replicate_conjugate, ambientProduct_odd_tail]
  simp [mul]

theorem inert_unit_pow_negD
    {T D : Int} {p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hinert : CoordinateInertAt T D p) (k : Nat) :
    ¬ (p : Int) ∣ (-D) ^ k := by
  have hD := inert_quadF_unit hp hinert 0
  have hD' : ¬ (p : Int) ∣ D := by simpa [quadF] using hD
  have hD0 : D ≠ 0 := by
    intro hz
    apply hD'
    simp [hz]
  have hneg : ¬ (p : Int) ∣ -D := by simpa using hD'
  have hval : QuadraticPowerContent.intVal p (-D) = 0 :=
    (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le (by simpa using hD0)).mpr hneg
  have hpowval : QuadraticPowerContent.intVal p ((-D) ^ k) = 0 := by
    calc
      QuadraticPowerContent.intVal p ((-D) ^ k) =
          k * QuadraticPowerContent.intVal p (-D) :=
        QuadraticPowerContent.intVal_pow hp (by simpa using hD0)
      _ = 0 := by rw [hval]; simp
  exact (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le
    (pow_ne_zero _ (by simpa using hD0))).mp hpowval

theorem inert_unit_mul
    {p : Nat} (hp : QuadraticPowerContent.IsPrime p) {x y : Int}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ¬ (p : Int) ∣ x) (hy : ¬ (p : Int) ∣ y) :
    ¬ (p : Int) ∣ x * y := by
  have hxv := (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hx0).mpr hx
  have hyv := (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hy0).mpr hy
  apply (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le
    (Int.mul_ne_zero hx0 hy0)).mp
  rw [QuadraticPowerContent.intVal_mul hp hx0 hy0, hxv, hyv]

theorem inert_unit_odd_scalar
    {T D : Int} {p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hinert : CoordinateInertAt T D p) :
    ¬ (p : Int) ∣ -D * (D + 1 - T) := by
  have hD := inert_quadF_unit hp hinert 0
  have hE := inert_quadF_unit hp hinert (1 - T)
  have hD' : ¬ (p : Int) ∣ D := by simpa [quadF] using hD
  have hEpoly : quadF T D (1 - T) = D + 1 - T := by
    simp [quadF]
    ring
  have hE' : ¬ (p : Int) ∣ D + 1 - T := by
    rw [← hEpoly]
    exact hE
  have hD0 : D ≠ 0 := by
    intro hz; apply hD'; simp [hz]
  have hE0 : D + 1 - T ≠ 0 := by
    intro hz; apply hE'; simp [hz]
  apply inert_unit_mul hp (by simpa using hD0) hE0 (by simpa using hD') hE'

theorem inertEvenParams_length (T : Int) (q : Nat) :
    1 ≤ q → (inertEvenParams T q).length = 2 * q := by
  intro hq
  simp [inertEvenParams, List.length_flatten]
  omega

theorem inertOddParams_length (T D : Int) (q : Nat) :
    1 ≤ q → (inertOddParams T D q).length = 2 * q + 1 := by
  intro hq
  simp [inertOddParams, List.length_flatten]
  omega

theorem actualDistance_replicate_even (q h : Nat)
    (hq : 1 ≤ q) (hh : 1 ≤ h) :
    actualDistance (List.replicate (2 * q) (2 * h)) ((2 * q - 1) * h) = h := by
  have hmem : referenceMem (List.replicate (2 * q) (2 * h)) (q * (2 * h)) := by
    apply (referenceMem_replicate_iff (2 * q) (2 * h) (q * (2 * h))).mpr
    refine ⟨q, ?_, rfl⟩
    simpa using (show q ≤ (2 * q) / 2 by omega)
  have hmid : q * (2 * h) = (2 * q - 1) * h + h := by
    calc
      q * (2 * h) = (2 * q) * h := by ring
      _ = ((2 * q - 1) + 1) * h := by congr 1 <;> omega
        _ = (2 * q - 1) * h + h := by rw [Nat.add_mul]; simp
  have hup : actualDistance (List.replicate (2 * q) (2 * h)) ((2 * q - 1) * h) ≤ h := by
    calc
      _ ≤ absDiff ((2 * q - 1) * h) (q * (2 * h)) :=
        actualDistance_lower _ _ hmem
      _ = h := by
        unfold absDiff
        have hlt : (2 * q - 1) * h < q * (2 * h) := by rw [hmid]; omega
        rw [if_pos (Nat.le_of_lt hlt)]
        rw [hmid]
        omega
  obtain ⟨y, hy, heq⟩ :=
    actualDistance_attained (List.replicate (2 * q) (2 * h)) ((2 * q - 1) * h)
  rcases (referenceMem_replicate_iff (2 * q) (2 * h) y).mp hy with ⟨j, hj, rfl⟩
  have hjq : j ≤ q := by simpa using hj
  have hupper : absDiff ((2 * q - 1) * h) (j * (2 * h)) ≤ h := by
    simpa [heq] using hup
  rw [heq]
  by_cases hjeq : j = q
  · subst j
    unfold absDiff
    rw [if_pos (by rw [hmid]; omega)]
    omega
  · have hjlt : j ≤ q - 1 := by omega
    have hlow : j * (2 * h) ≤ (q - 1) * (2 * h) :=
      Nat.mul_le_mul_right (2 * h) hjlt
    have htarget : (2 * q - 1) * h = (q - 1) * (2 * h) + h := by
      calc
        (2 * q - 1) * h = ((q - 1) * 2 + 1) * h := by congr 1 <;> omega
        _ = (q - 1) * (2 * h) + h := by ring
    unfold absDiff
    have hlt : j * (2 * h) < (2 * q - 1) * h := by rw [htarget]; omega
    have hupper' : (2 * q - 1) * h - j * (2 * h) ≤ h := by
      unfold absDiff at hupper
      rw [if_neg (Nat.not_le_of_gt hlt)] at hupper
      exact hupper
    rw [if_neg (Nat.not_le_of_gt hlt)]
    omega

theorem actualDistance_replicate_odd (q h : Nat)
    (hq : 1 ≤ q) (hh : 1 ≤ h) :
    actualDistance (List.replicate (2 * q + 1) (2 * h)) ((2 * q + 1) * h) = h := by
  have hmem : referenceMem (List.replicate (2 * q + 1) (2 * h)) (q * (2 * h)) := by
    apply (referenceMem_replicate_iff (2 * q + 1) (2 * h) (q * (2 * h))).mpr
    refine ⟨q, ?_, rfl⟩
    simpa using (show q ≤ (2 * q + 1) / 2 by omega)
  have hmid : (2 * q + 1) * h = q * (2 * h) + h := by
    calc
      (2 * q + 1) * h = (2 * q) * h + h := by rw [Nat.add_mul]; simp
      _ = q * (2 * h) + h := by ring
  have hup : actualDistance (List.replicate (2 * q + 1) (2 * h)) ((2 * q + 1) * h) ≤ h := by
    calc
      _ ≤ absDiff ((2 * q + 1) * h) (q * (2 * h)) :=
        actualDistance_lower _ _ hmem
      _ = h := by
        unfold absDiff
        have hlt : q * (2 * h) < (2 * q + 1) * h := by rw [hmid]; omega
        rw [if_neg (Nat.not_le_of_gt hlt)]
        rw [hmid]
        omega
  obtain ⟨y, hy, heq⟩ :=
    actualDistance_attained (List.replicate (2 * q + 1) (2 * h)) ((2 * q + 1) * h)
  rcases (referenceMem_replicate_iff (2 * q + 1) (2 * h) y).mp hy with ⟨j, hj, rfl⟩
  have hjq : j ≤ q := by
    have hdiv : (2 * q + 1) / 2 = q := by omega
    simpa [hdiv] using hj
  have hupper : absDiff ((2 * q + 1) * h) (j * (2 * h)) ≤ h := by
    simpa [heq] using hup
  rw [heq]
  by_cases hjeq : j = q
  · subst j
    unfold absDiff
    rw [if_neg (by rw [hmid]; omega)]
    omega
  · have hjlt : j ≤ q - 1 := by omega
    have hlow : j * (2 * h) ≤ (q - 1) * (2 * h) :=
      Nat.mul_le_mul_right (2 * h) hjlt
    have htarget : (2 * q + 1) * h = (q - 1) * (2 * h) + 3 * h := by
      calc
        (2 * q + 1) * h = ((q - 1) * 2 + 3) * h := by congr 1 <;> omega
        _ = (q - 1) * (2 * h) + 3 * h := by ring
    unfold absDiff
    have hlt : j * (2 * h) < (2 * q + 1) * h := by rw [htarget]; omega
    rw [if_neg (Nat.not_le_of_gt hlt)]
    have hupper' : (2 * q + 1) * h - j * (2 * h) ≤ h := by
      unfold absDiff at hupper
      rw [if_neg (Nat.not_le_of_gt hlt)] at hupper
      exact hupper
    exfalso
    omega

theorem inert_homogeneous_weights
    {T D : Int} {p f h : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p) (rs : List Int) :
    (rs.map (homogeneousWitness f)).map (orderNormValuation T D f p) =
      List.replicate rs.length (2 * h) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
      simp only [List.map_cons, List.replicate_succ]
      rw [inert_homogeneous_factor_properties hp hf hh hinert r |>.2.2.2]
      rw [ih]
      simp only [List.length_cons]
      exact (List.replicate_succ).symm

theorem inert_homogeneous_nonzero
    {T D : Int} {p f h : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p) {rs : List Int} :
    ∀ x ∈ rs.map (homogeneousWitness f),
      x ≠ ⟨0,0⟩ ∧ globallyPrimitive x ∧ locallyPrimitive p x ∧
        orderNorm T D f x ≠ 0 := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
  have hprops := inert_homogeneous_factor_properties hp hf hh hinert r
  exact ⟨homogeneous_witness_nonzero f r, hprops.1, hprops.2.1,
    hprops.2.2.1⟩

theorem inert_homogeneous_positive
    {T D : Int} {p f h : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p) (hhpos : 1 ≤ h) {rs : List Int} :
    ∀ x ∈ rs.map (homogeneousWitness f),
      ∃ k, QuadraticPowerContent.eVal p (orderNorm T D f x) =
        QuadraticPowerContent.EVal.fin k ∧ 0 < k := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
  have hprops := inert_homogeneous_factor_properties hp hf hh hinert r
  refine ⟨orderNormValuation T D f p (homogeneousWitness f r),
    QuadraticPowerContent.eVal_of_ne_zero hprops.2.2.1, ?_⟩
  calc
    0 < 2 * h := by omega
    _ = orderNormValuation T D f p (homogeneousWitness f r) :=
      (hprops.2.2.2).symm

theorem prime_dvd_conductor_of_pos
    {p f h : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h) (hhpos : 1 ≤ h) :
    p ∣ f := by
  have hp0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  have hpow : (p : Int) ^ 1 ∣ (f : Int) := by
    apply (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le hp0).mpr
    have hh' : 1 ≤ conductorVal p f := by rw [hh]; exact hhpos
    simpa [conductorVal] using hh'
  apply Int.natCast_dvd_natCast.mp
  simpa [pow_one] using hpow

theorem inert_even_singular_attainment
    {T D : Int} {p f h q : Nat}
    (hq : 1 ≤ q) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2) :
    ∃ w : SingularWitness T D f p (2 * q) h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h := by
  let rs := inertEvenParams T q
  let xs : List QPair := rs.map (homogeneousWitness f)
  have hlenrs : rs.length = 2 * q := by
    dsimp [rs]
    exact inertEvenParams_length T q hq
  have hlen : xs.length = 2 * q := by simpa [xs, hlenrs]
  have hresprod := ambientProduct_inert_even (T := T) (D := D) q
  have hbunit : ¬ (p : Int) ∣
      (ambientProduct T D (rs.map residualPair)).b := by
    simpa [rs, hresprod] using (inert_unit_pow_negD hp hinert (q - 1))
  have hres : ambientProduct T D (rs.map residualPair) ≠ ⟨0, 0⟩ := by
    intro hz
    apply hbunit
    rw [hz]
    simp
  have hcontent := homogeneous_order_content_of_residual_unit
    (T := T) (D := D) (p := p) (f := f) (h := h) (rs := rs)
    (by rw [hlenrs]; omega) hp hf hh hres hbunit
  have hcontent' : orderContentVal p (orderProduct T D f xs) = (2 * q - 1) * h := by
    simpa [xs, hlenrs] using hcontent
  have hvals0 := inert_homogeneous_weights hp hf hh hinert rs
  have hvals : xs.map (orderNormValuation T D f p) =
      List.replicate (2 * q) (2 * h) := by
    simpa [xs, hlenrs] using hvals0
  have hnonzero := inert_homogeneous_nonzero hp hf hh hinert (rs := rs)
  have hpositive := inert_homogeneous_positive hp hf hh hinert hhpos (rs := rs)
  have hpNat : Nat.Prime p := Nat.prime_def.mpr hp
  have hpdvd : p ∣ f := prime_dvd_conductor_of_pos hp hf hh hhpos
  let w : SingularWitness T D f p (2 * q) h := {
    factors := xs
    factor_count := hlen
    prime := hpNat
    conductor_pos := hf
    prime_divides_conductor := hpdvd
    conductor_valuation := hh
    singular_depth := hhpos
    factor_count_pos := by omega
    maximal_integral_basis := hmax
    quadratic_field := hfield
    factors_nonzero := by
      intro x hx
      exact (hnonzero x hx).1
    norm_nonzero := by
      intro x hx
      exact (hnonzero x hx).2.2.2
    globallyPrimitive := by
      intro x hx
      exact (hnonzero x hx).2.1
    locallyPrimitive := by
      intro x hx
      exact (hnonzero x hx).2.2.1
    positiveLocalNormValuation := hpositive }
  refine ⟨w, ?_⟩
  simpa [w, hvals, hcontent'] using
    (actualDistance_replicate_even q h hq hhpos)

theorem inert_odd_singular_attainment
    {T D : Int} {p f h q : Nat}
    (hq : 1 ≤ q) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2) :
    ∃ w : SingularWitness T D f p (2 * q + 1) h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h := by
  let rs := inertOddParams T D q
  let xs : List QPair := rs.map (homogeneousWitness f)
  have hlenrs : rs.length = 2 * q + 1 := by
    dsimp [rs]
    exact inertOddParams_length T D q hq
  have hlen : xs.length = 2 * q + 1 := by simpa [xs, hlenrs]
  have hresprod := ambientProduct_inert_odd (T := T) (D := D) q
  have haunit : ¬ (p : Int) ∣
      (ambientProduct T D (rs.map residualPair)).a := by
    have hD0 : D ≠ 0 := by
      intro hz
      have hD := inert_quadF_unit hp hinert 0
      apply hD
      simp [quadF, hz]
    have hpow0 : (-D) ^ (q - 1) ≠ 0 :=
      pow_ne_zero _ (by simpa using hD0)
    have hscalar : -D * (D + 1 - T) ≠ 0 := by
      intro hz
      have hu := inert_unit_odd_scalar hp hinert
      apply hu
      rw [hz]
      exact dvd_zero _
    have hu := inert_unit_mul hp hpow0 hscalar
      (inert_unit_pow_negD hp hinert (q - 1))
      (inert_unit_odd_scalar hp hinert)
    simpa [rs, hresprod] using hu
  have hbzero : (ambientProduct T D (rs.map residualPair)).b = 0 := by
    simpa [rs, hresprod]
  have hres : ambientProduct T D (rs.map residualPair) ≠ ⟨0, 0⟩ := by
    intro hz
    apply haunit
    rw [hz]
    simp
  have hcontent := homogeneous_order_content_of_residual_scalar_unit
    (T := T) (D := D) (p := p) (f := f) (h := h) (rs := rs)
    (by rw [hlenrs]; omega) hp hf hh hres hbzero haunit
  have hcontent' : orderContentVal p (orderProduct T D f xs) = (2 * q + 1) * h := by
    simpa [xs, hlenrs] using hcontent
  have hvals0 := inert_homogeneous_weights hp hf hh hinert rs
  have hvals : xs.map (orderNormValuation T D f p) =
      List.replicate (2 * q + 1) (2 * h) := by
    simpa [xs, hlenrs] using hvals0
  have hnonzero := inert_homogeneous_nonzero hp hf hh hinert (rs := rs)
  have hpositive := inert_homogeneous_positive hp hf hh hinert hhpos (rs := rs)
  have hpNat : Nat.Prime p := Nat.prime_def.mpr hp
  have hpdvd : p ∣ f := prime_dvd_conductor_of_pos hp hf hh hhpos
  let w : SingularWitness T D f p (2 * q + 1) h := {
    factors := xs
    factor_count := hlen
    prime := hpNat
    conductor_pos := hf
    prime_divides_conductor := hpdvd
    conductor_valuation := hh
    singular_depth := hhpos
    factor_count_pos := by omega
    maximal_integral_basis := hmax
    quadratic_field := hfield
    factors_nonzero := by
      intro x hx
      exact (hnonzero x hx).1
    norm_nonzero := by
      intro x hx
      exact (hnonzero x hx).2.2.2
    globallyPrimitive := by
      intro x hx
      exact (hnonzero x hx).2.1
    locallyPrimitive := by
      intro x hx
      exact (hnonzero x hx).2.2.1
    positiveLocalNormValuation := hpositive }
  refine ⟨w, ?_⟩
  simpa [w, hvals, hcontent'] using
    (actualDistance_replicate_odd q h hq hhpos)

end QpcMulti

namespace QpcMulti

theorem inert_singular_attainment
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2) :
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h := by
  rcases Nat.even_or_odd m with hEven | hOdd
  · rcases hEven with ⟨q, hmq⟩
    have hq : 1 ≤ q := by omega
    obtain ⟨w, hw⟩ := inert_even_singular_attainment
      (T := T) (D := D) (p := p) (f := f) (h := h) (q := q)
      hq hhpos hp hf hh hinert hmax hfield
    subst m
    have hpair : ∃ w : SingularWitness T D f p (2 * q) h,
        actualDistance (w.factors.map (orderNormValuation T D f p))
          (orderContentVal p (orderProduct T D f w.factors)) = h := ⟨w, hw⟩
    have hmq2 : q + q = 2 * q := by omega
    rw [hmq2]
    exact hpair
  · rcases hOdd with ⟨q, hmq⟩
    have hq : 1 ≤ q := by omega
    obtain ⟨w, hw⟩ := inert_odd_singular_attainment
      (T := T) (D := D) (p := p) (f := f) (h := h) (q := q)
      hq hhpos hp hf hh hinert hmax hfield
    subst m
    simpa using ⟨w, hw⟩

theorem inert_singular_exact_maximum
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0, 0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ h) ∧
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h := by
  constructor
  · intro xs hlen hx hprim hnorm
    exact concrete_inert_nonsplit_upper xs (by omega) hp hf hh hinert hx hprim hnorm
  · exact inert_singular_attainment hm hhpos hp hf hh hinert hmax hfield

end QpcMulti

namespace QpcMulti

/-- The split singular constructor exports the proof-carrying witness and its
distance equality together, so the equality cannot be detached from the
constructed factors. -/
theorem split_singular_attainment_with_distance
    {T D : Int} {p f h m U : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (s1 : Int) (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hU : max 1 (2 * (m - 2) * h) ≤ U) :
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = (m - 1) * h := by
  obtain ⟨w⟩ := homogeneous_split_attainment_with_witness
    (T := T) (D := D) (p := p) (f := f) (h := h) (m := m) (U := U)
    hm hhpos hp hf hh hdisc hs hU
  have hpNat : Nat.Prime p := Nat.prime_def.mpr hp
  have hpdvd : p ∣ f := prime_dvd_conductor_of_pos hp hf hh hhpos
  have hposU : 0 < 2 * h + U := by omega
  have hpositive : ∀ x ∈ w.factors,
      ∃ k, QuadraticPowerContent.eVal p (orderNorm T D f x) =
        QuadraticPowerContent.EVal.fin k ∧ 0 < k := by
    intro x hx
    have hnx := w.norm_nonzero x hx
    refine ⟨orderNormValuation T D f p x,
      QuadraticPowerContent.eVal_of_ne_zero hnx, ?_⟩
    have hfactorVal : orderNormValuation T D f p x = 2 * h + U := by
      have hx' : x ∈ homogeneousFactors m f w.r := by
        rw [← w.factors_eq]
        exact hx
      rcases List.mem_replicate.mp hx' with ⟨_, rfl⟩
      exact homogeneous_factor_valuation_eq hp hf hh w.root_nonzero w.root_valuation
    simpa [hfactorVal] using hposU
  let sw : SingularWitness T D f p m h := {
    factors := w.factors
    factor_count := w.factor_count
    prime := hpNat
    conductor_pos := hf
    prime_divides_conductor := hpdvd
    conductor_valuation := hh
    singular_depth := hhpos
    factor_count_pos := hm
    maximal_integral_basis := hmax
    quadratic_field := hfield
    factors_nonzero := w.factor_nonzero
    norm_nonzero := w.norm_nonzero
    globallyPrimitive := w.globally_primitive
    locallyPrimitive := w.locally_primitive
    positiveLocalNormValuation := hpositive }
  refine ⟨sw, ?_⟩
  simpa [sw] using w.distance

end QpcMulti
