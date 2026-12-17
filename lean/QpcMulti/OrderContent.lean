import QuadraticPowerContentAbstract

namespace QpcMulti

/-- The local pair stores coordinates `(a,b)` in the order basis.  Its ambient
   embedding at conductor `f` is `adapted f = (a,f*b)`, matching the frozen
   S1-E adapted-coordinate convention. -/
structure QPair where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def qNorm (T D : Int) (x : QPair) : Int := x.a ^ 2 + T * x.a * x.b + D * x.b ^ 2

def mul (T D : Int) (x y : QPair) : QPair :=
  ⟨x.a * y.a - D * x.b * y.b,
   x.a * y.b + x.b * y.a + T * x.b * y.b⟩

/-! `mul` is multiplication in the ambient `(1,ω)` coordinates.  An order
element is written in adapted coordinates as `a + f b ω`; its product must be
converted back to the order basis.  Keeping the two operations separate is
essential when `f ≠ 1`. -/
def orderMul (T D : Int) (f : Nat) (x y : QPair) : QPair :=
  ⟨x.a * y.a - D * (f : Int) ^ 2 * x.b * y.b,
   x.a * y.b + x.b * y.a + T * (f : Int) * x.b * y.b⟩

def orderProduct (T D : Int) (f : Nat) : List QPair → QPair
  | [] => ⟨1, 0⟩
  | x :: xs => orderMul T D f x (orderProduct T D f xs)

def content (x : QPair) : Nat := Int.gcd x.a x.b

def globallyPrimitive (x : QPair) : Prop := content x = 1

def locallyPrimitive (p : Nat) (x : QPair) : Prop := ¬ (p : Int) ∣ Int.gcd x.a x.b

def adapted (f : Nat) (x : QPair) : QPair := ⟨x.a, (f : Int) * x.b⟩

def ambientContent (f : Nat) (x : QPair) : Nat := content (adapted f x)

theorem norm_mul (T D : Int) (x y : QPair) :
    qNorm T D (mul T D x y) = qNorm T D x * qNorm T D y := by
  cases x; cases y
  simp only [mul, qNorm]
  grind

theorem adapted_orderMul (T D : Int) (f : Nat) (x y : QPair) :
    adapted f (orderMul T D f x y) =
      mul T D (adapted f x) (adapted f y) := by
  cases x; cases y
  simp only [orderMul, adapted, mul]
  congr 1 <;> ring

def orderNorm (T D : Int) (f : Nat) (x : QPair) : Int :=
  qNorm T D (adapted f x)

theorem orderNorm_mul (T D : Int) (f : Nat) (x y : QPair) :
    orderNorm T D f (orderMul T D f x y) =
      orderNorm T D f x * orderNorm T D f y := by
  rw [orderNorm, adapted_orderMul, norm_mul]
  rfl

theorem orderMul_assoc (T D : Int) (f : Nat) (x y z : QPair) :
    orderMul T D f (orderMul T D f x y) z =
      orderMul T D f x (orderMul T D f y z) := by
  cases x; cases y; cases z
  simp only [orderMul]
  congr 1 <;> ring

theorem orderMul_one (T D : Int) (f : Nat) (x : QPair) :
    orderMul T D f x ⟨1, 0⟩ = x := by
  cases x
  simp [orderMul]

theorem orderProduct_norm (T D : Int) (f : Nat) (xs : List QPair) :
    orderNorm T D f (orderProduct T D f xs) =
      (xs.map (orderNorm T D f)).prod := by
  induction xs with
  | nil => simp [orderProduct, orderNorm, adapted, qNorm]
  | cons x xs ih =>
      rw [orderProduct, orderNorm_mul]
      simp only [List.map_cons, List.prod_cons, ih]

theorem orderProduct_nonzero_of_norms
    {T D : Int} {f : Nat} {xs : List QPair}
    (hxs : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    orderProduct T D f xs ≠ ⟨0, 0⟩ := by
  intro hzero
  have hz : orderNorm T D f (orderProduct T D f xs) = 0 := by
    rw [hzero]
    simp [orderNorm, adapted, qNorm]
  rw [orderProduct_norm] at hz
  have hprod : ∀ ys : List QPair,
      (∀ x ∈ ys, orderNorm T D f x ≠ 0) →
      (ys.map (orderNorm T D f)).prod ≠ 0 := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons y ys ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Int.mul_ne_zero (hy y (by simp)) (ih (fun z hz => hy z (by simp [hz])))
  exact (hprod xs hxs) hz

theorem orderProduct_norm_ne_zero
    {T D : Int} {f : Nat} {xs : List QPair}
    (hxs : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    orderNorm T D f (orderProduct T D f xs) ≠ 0 := by
  rw [orderProduct_norm]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Int.mul_ne_zero (hxs x (by simp))
        (ih (fun z hz => hxs z (by simp [hz])))

theorem orderNormValuation_product_add
    {T D : Int} {f p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    {xs : List QPair} (hxs : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    QuadraticPowerContent.intVal p
        (orderNorm T D f (orderProduct T D f xs)) =
      (xs.map (fun x => QuadraticPowerContent.intVal p (orderNorm T D f x))).sum := by
  induction xs with
  | nil =>
      have h1 : QuadraticPowerContent.intVal p (1 : Int) = 0 :=
        (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le (by norm_num)).mpr (by
          intro h
          exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)))
      simpa [orderProduct, orderNorm, adapted, qNorm] using h1
  | cons x xs ih =>
      have hx := hxs x (by simp)
      have hrest : ∀ y ∈ xs, orderNorm T D f y ≠ 0 := by
        intro y hy; exact hxs y (by simp [hy])
      have htail : orderNorm T D f (orderProduct T D f xs) ≠ 0 :=
        orderProduct_norm_ne_zero hrest
      rw [orderProduct, orderNorm_mul]
      rw [QuadraticPowerContent.intVal_mul hp hx htail]
      rw [ih hrest]
      simp

theorem content_zero_iff (x : QPair) : content x = 0 ↔ x.a = 0 ∧ x.b = 0 := by
  simp [content, Int.gcd_eq_zero_iff]

theorem norm_zero_pair (T D : Int) : qNorm T D ⟨0, 0⟩ = 0 := by simp [qNorm]

theorem norm_ne_zero_of_nonzero_product {T D : Int} {x y : QPair}
    (hx : qNorm T D x ≠ 0) (hy : qNorm T D y ≠ 0) : mul T D x y ≠ ⟨0, 0⟩ := by
  intro h
  have hz : qNorm T D (mul T D x y) = 0 := by rw [h]; simp [norm_zero_pair]
  rw [norm_mul] at hz
  exact (Int.mul_ne_zero hx hy) hz

theorem primitive_nonzero_of_b_nonzero {x : QPair} (h : globallyPrimitive x)
    (hb : x.b ≠ 0) : x.a ≠ 0 ∨ x.b ≠ 0 := by exact Or.inr hb

/- Exact frozen S1-E declarations are re-exported without re-proving local
   valuation theory. These names remain the compiled source declarations. -/
namespace Reused
export QuadraticPowerContentAbstract (ambient_prod_content_eq_inf_sum
  prime_ideal_multiplicity_prod abstract_C2 abstract_C1 adapted_coord_norm_eq
  adapted_coord_mul_eq adapted_coord_primitivity adapted_coord_content_eq
  intVal_eq_natAbs_factorization abstract_C1_sharpness_split_five_family
  abstract_C1_sharpness_inert_general abstract_C1_sharpness_ramified_all_primes
  abstract_C1_sharpness_universal)
export QuadraticPowerContent (C2_exact_correction conductorDelta_le)
end Reused

/-! The two local contents used by the normalized conductor-coordinate lemma.
`tK` is the conductor-capped ambient content depth and `t` is the order
coordinate content.  The hypotheses below force the second adapted
coordinate to be a p-unit, so `tK` is the actual ambient coordinate content. -/
def tK (p h : Nat) (a : Int) : Nat := QuadraticPowerContent.depth p h a

def t (p : Nat) (a b : Int) : Nat :=
  QuadraticPowerContent.natVal p (Int.gcd a b)

theorem norm_excess_forces_defect
    {p h : Nat} {t0 d0 a b : Int}
    (hp : QuadraticPowerContent.IsPrime p) (hh : 1 ≤ h)
    (hprim : ¬ p ∣ Int.gcd a b)
    (hz : a ≠ 0 ∨ b ≠ 0)
    (hnorm : QuadraticPowerContent.adaptedNorm p h t0 d0 a b ≠ 0)
    (hexcess : QuadraticPowerContent.intVal p
      (QuadraticPowerContent.adaptedNorm p h t0 d0 a b) > 2 * tK p h a) :
    tK p h a - t p a b = h := by
  have hpos : 1 ≤ QuadraticPowerContent.intVal p
      (QuadraticPowerContent.adaptedNorm p h t0 d0 a b) := by
    have ht : 0 ≤ tK p h a := Nat.zero_le _
    omega
  have hpdvd : (p : Int) ∣ QuadraticPowerContent.adaptedNorm p h t0 d0 a b := by
    have hpow := (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le hnorm).mpr
      (by omega : 1 ≤ QuadraticPowerContent.intVal p
        (QuadraticPowerContent.adaptedNorm p h t0 d0 a b))
    simpa [Int.pow_one] using hpow
  have hforce := QuadraticPowerContent.adapted_dvd_norm_forces hp hh hprim hpdvd
  have hb_unit : ¬ (p : Int) ∣ b := hforce.2.1
  have ht_zero : t p a b = 0 := by
    unfold t
    have hgcd : Int.gcd a b ≠ 0 := by
      intro hg
      apply hprim
      rw [hg]
      exact dvd_zero p
    exact (QuadraticPowerContent.natVal_eq_zero_iff hp.two_le hgcd).mpr hprim
  have hdepth : QuadraticPowerContent.depth p h a = h := by
    unfold tK at hexcess
    have hle := QuadraticPowerContent.depth_le_h p h a
    by_contra hne
    have hlt : QuadraticPowerContent.depth p h a < h := by omega
    have hsh := QuadraticPowerContent.adaptedNorm_eq_shallow hp hh hprim hpdvd hlt
    omega
  simp [tK, hdepth, ht_zero]

end QpcMulti
