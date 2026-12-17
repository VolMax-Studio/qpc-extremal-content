import QpcMulti.OrderContent

namespace QpcMulti

/-- The actual ambient p-content of `a + f*b*ω`, namely
`v_p(gcd(a,f*b))`.  This is not conductor-capped. -/
def ambientContentVal (p f : Nat) (x : QPair) : Nat :=
  QuadraticPowerContent.natVal p (Int.gcd x.a ((f : Int) * x.b))

/-- The actual order-coordinate p-content `v_p(gcd(a,b))`. -/
def orderContentVal (p : Nat) (x : QPair) : Nat :=
  QuadraticPowerContent.natVal p (Int.gcd x.a x.b)

/-- The p-part of the conductor. -/
def conductorVal (p f : Nat) : Nat :=
  QuadraticPowerContent.intVal p (f : Int)

/-- The coordinate norm valuation in the order basis, written in ambient coordinates. -/
def orderNormValuation (T D : Int) (f p : Nat) (x : QPair) : Nat :=
  QuadraticPowerContent.intVal p (qNorm T D (adapted f x))

private theorem gcd_ne_zero_of_pair_ne_zero {x : QPair} (hx : x ≠ ⟨0, 0⟩) :
    Int.gcd x.a x.b ≠ 0 := by
  intro h
  apply hx
  cases x with
  | mk a b =>
    simp_all [Int.gcd_eq_zero_iff]

theorem order_gcd_ne_zero {x : QPair} (hx : x ≠ ⟨0, 0⟩) :
    Int.gcd x.a x.b ≠ 0 :=
  gcd_ne_zero_of_pair_ne_zero hx

private theorem ambient_gcd_ne_zero_of_pair_ne_zero {f : Nat} {x : QPair}
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩) : Int.gcd x.a ((f : Int) * x.b) ≠ 0 := by
  intro h
  cases x with
  | mk a b =>
    simp only [Int.gcd_eq_zero_iff] at h
    rcases h with ⟨ha, hfb⟩
    subst ha
    have hf0 : f ≠ 0 := Nat.ne_of_gt hf
    have hb : b = 0 := (mul_eq_zero.mp hfb).resolve_left (by exact_mod_cast hf0)
    subst hb
    exact hx rfl

theorem ambient_gcd_ne_zero {f : Nat} {x : QPair}
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩) :
    Int.gcd x.a ((f : Int) * x.b) ≠ 0 :=
  ambient_gcd_ne_zero_of_pair_ne_zero hf hx

/-- The ambient content dominates the order content. -/
theorem orderContentVal_le_ambientContentVal
    {p f : Nat} {x : QPair} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩) :
    orderContentVal p x ≤ ambientContentVal p f x := by
  unfold orderContentVal ambientContentVal
  have hg1 : Int.gcd x.a x.b ≠ 0 := gcd_ne_zero_of_pair_ne_zero hx
  have hg2 : Int.gcd x.a ((f : Int) * x.b) ≠ 0 :=
    ambient_gcd_ne_zero_of_pair_ne_zero hf hx
  have hdvd : Int.gcd x.a x.b ∣ Int.gcd x.a ((f : Int) * x.b) := by
    exact Int.dvd_gcd (Int.gcd_dvd_left _ _) (by
      exact dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  have hpow : (p : Int) ^ QuadraticPowerContent.natVal p (Int.gcd x.a x.b) ∣
      (Int.gcd x.a x.b : Int) := by
    have h := QuadraticPowerContent.pow_natVal_dvd (p := p) (n := Int.gcd x.a x.b)
    exact_mod_cast h
  have hpow' : (p : Int) ^ QuadraticPowerContent.natVal p (Int.gcd x.a x.b) ∣
      (Int.gcd x.a ((f : Int) * x.b) : Int) :=
    Int.dvd_trans hpow (by exact_mod_cast hdvd)
  have hle := (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le
      (by exact_mod_cast hg2)).mp hpow'
  simpa [QuadraticPowerContent.intVal] using hle

/-- Actual conductor defect bounds for every nonzero order element. -/
theorem content_defect_bounds
    {p f : Nat} {x : QPair} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩) :
    0 ≤ ambientContentVal p f x - orderContentVal p x ∧
      ambientContentVal p f x - orderContentVal p x ≤ conductorVal p f := by
  unfold ambientContentVal orderContentVal conductorVal
  by_cases ha : x.a = 0
  · have hb : x.b ≠ 0 := by
      intro hb; apply hx; cases x; simp_all
    have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
    have hmulNat := QuadraticPowerContent.natVal_mul hp
      (Int.natAbs_ne_zero.mpr hf0) (Int.natAbs_ne_zero.mpr hb)
    have hmul : QuadraticPowerContent.natVal p ((f : Int) * x.b).natAbs =
        QuadraticPowerContent.intVal p (f : Int) +
          QuadraticPowerContent.natVal p x.b.natAbs := by
      simpa [QuadraticPowerContent.intVal, Int.natAbs_mul] using hmulNat
    simp only [ha, Int.gcd_zero_left]
    rw [hmul]
    omega
  by_cases hb : x.b = 0
  · simp only [hb, Int.gcd_zero_right, mul_zero]
    constructor <;> omega
  have hg1 : Int.gcd x.a x.b ≠ 0 := gcd_ne_zero_of_pair_ne_zero hx
  have hg2 : Int.gcd x.a ((f : Int) * x.b) ≠ 0 :=
    ambient_gcd_ne_zero_of_pair_ne_zero hf hx
  have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  have hfb : (f : Int) * x.b ≠ 0 := mul_ne_zero hf0 hb
  have hA := QuadraticPowerContent.intVal_gcd hp.two_le ha hb
  have hB := QuadraticPowerContent.intVal_gcd hp.two_le ha hfb
  rw [show QuadraticPowerContent.natVal p (Int.gcd x.a x.b) =
      min (QuadraticPowerContent.intVal p x.a) (QuadraticPowerContent.intVal p x.b) by exact hA]
  rw [show QuadraticPowerContent.natVal p (Int.gcd x.a ((f : Int) * x.b)) =
      min (QuadraticPowerContent.intVal p x.a)
        (QuadraticPowerContent.intVal p ((f : Int) * x.b)) by exact hB]
  rw [QuadraticPowerContent.intVal_mul hp hf0 hb]
  constructor <;> omega

end QpcMulti

namespace QpcMulti

/-- In an ambient quadratic norm, if the norm is p-divisible and the
second coordinate is p-divisible, then the first coordinate is p-divisible.
For a primitive pair this excludes a p-divisible second coordinate. -/
theorem prime_norm_forces_second_unit
    {T D : Int} {p : Nat} {a b : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hprim : ¬ (p : Int) ∣ Int.gcd a b)
    (hnorm : (p : Int) ∣ qNorm T D ⟨a, b⟩) :
    ¬ (p : Int) ∣ b := by
  intro hpb
  have hrest : (p : Int) ∣ T * a * b + D * b ^ 2 := by
    apply Int.dvd_add
    · exact dvd_mul_of_dvd_right hpb (T * a)
    · exact dvd_mul_of_dvd_right (dvd_pow hpb (by decide : 2 ≠ 0)) D
  have ha2 : (p : Int) ∣ a ^ 2 := by
    have heq : qNorm T D ⟨a, b⟩ = a ^ 2 + (T * a * b + D * b ^ 2) := by
      simp [qNorm]
      ring
    have hd := Int.dvd_sub hnorm hrest
    simpa [heq] using hd
  have ha : (p : Int) ∣ a := hp.dvd_pow_int ha2
  have hpgNat : p ∣ Int.gcd a b := Int.dvd_gcd (by exact_mod_cast ha) (by exact_mod_cast hpb)
  have hpg : (p : Int) ∣ (Int.gcd a b : Int) := by exact_mod_cast hpgNat
  exact hprim hpg

/-- General norm-excess theorem for every nonzero order element.  The content
values are the actual valuations of `gcd(a,f*b)` and `gcd(a,b)`; no local
primitivity and no conductor-capped depth are assumed. -/
theorem norm_excess_forces_exact_defect_general
    {T D : Int} {p f : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f)
    (hx : x ≠ ⟨0, 0⟩)
    (hnorm : qNorm T D (adapted f x) ≠ 0)
    (hexcess : QuadraticPowerContent.intVal p (qNorm T D (adapted f x)) >
      2 * ambientContentVal p f x) :
    ambientContentVal p f x - orderContentVal p x = conductorVal p f := by
  let y : Int := (f : Int) * x.b
  let C : Nat := ambientContentVal p f x
  let t0 : Nat := orderContentVal p x
  let h : Nat := conductorVal p f
  have hCpow : (p : Int) ^ C ∣ (Int.gcd x.a y : Int) := by
    dsimp [C, ambientContentVal]
    exact_mod_cast (QuadraticPowerContent.pow_natVal_dvd (p := p) (n := Int.gcd x.a y))
  have hpaC : (p : Int) ^ C ∣ x.a :=
    Int.dvd_trans (by exact_mod_cast hCpow) (Int.gcd_dvd_left _ _)
  have hpyC : (p : Int) ^ C ∣ y :=
    Int.dvd_trans (by exact_mod_cast hCpow) (Int.gcd_dvd_right _ _)
  let A : Int := x.a / (p : Int) ^ C
  let B : Int := y / (p : Int) ^ C
  have hAeq : x.a = (p : Int) ^ C * A := by
    dsimp [A]
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpaC).symm
  have hBeq : y = (p : Int) ^ C * B := by
    dsimp [B]
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpyC).symm
  have hnormFactor : qNorm T D (adapted f x) =
      (p : Int) ^ (2 * C) * qNorm T D ⟨A, B⟩ := by
    simp only [adapted, y] at hBeq ⊢
    simp only [qNorm]
    rw [hAeq, hBeq]
    ring
  have hpowN : (p : Int) ^ (2 * C + 1) ∣ qNorm T D (adapted f x) := by
    apply (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le hnorm).mpr
    omega
  have hpowN' : (p : Int) ^ (2 * C + 1) ∣
      (p : Int) ^ (2 * C) * qNorm T D ⟨A, B⟩ := by
    simpa [hnormFactor] using hpowN
  have hpowN'' : (p : Int) ^ (2 * C) * (p : Int) ∣
      (p : Int) ^ (2 * C) * qNorm T D ⟨A, B⟩ := by
    simpa [pow_succ] using hpowN'
  have hnormPrime : (p : Int) ∣ qNorm T D ⟨A, B⟩ := by
    exact Int.dvd_of_mul_dvd_mul_left
      (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hpowN''
  have hprimAB : ¬ (p : Int) ∣ Int.gcd A B := by
    intro hpAB
    have hpABnat : p ∣ Int.gcd A B := by exact_mod_cast hpAB
    have hpa : (p : Int) ∣ A := (Int.dvd_gcd_iff.mp hpABnat).1
    have hpb : (p : Int) ∣ B := (Int.dvd_gcd_iff.mp hpABnat).2
    have hpaC1 : (p : Int) ^ (C + 1) ∣ x.a := by
      rw [hAeq, pow_succ]
      exact Int.mul_dvd_mul (dvd_refl _) hpa
    have hpbC1 : (p : Int) ^ (C + 1) ∣ y := by
      rw [hBeq, pow_succ]
      exact Int.mul_dvd_mul (dvd_refl _) hpb
    have hpgNat : p ^ (C + 1) ∣ Int.gcd x.a y := by
      apply Int.dvd_gcd
      · exact_mod_cast hpaC1
      · exact_mod_cast hpbC1
    have hpg : (p : Int) ^ (C + 1) ∣ (Int.gcd x.a y : Int) := by
      exact_mod_cast hpgNat
    have hg0 : Int.gcd x.a y ≠ 0 := by
      exact ambient_gcd_ne_zero_of_pair_ne_zero hf hx
    have hnoNat := QuadraticPowerContent.not_pow_succ_natVal_dvd hp.two_le
      (by exact_mod_cast hg0)
    apply hnoNat
    dsimp [C, ambientContentVal] at hpg ⊢
    exact_mod_cast hpg
  have hBunit : ¬ (p : Int) ∣ B := prime_norm_forces_second_unit hp hprimAB hnormPrime
  have hBne : B ≠ 0 := by
    intro hB0
    apply hBunit
    rw [hB0]
    exact dvd_zero _
  have hyne : y ≠ 0 := by
    intro hy0
    apply hBne
    have hz : (p : Int) ^ C * B = 0 := by
      simpa [hy0] using hBeq.symm
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  have hYval : QuadraticPowerContent.intVal p y = C := by
    apply (QuadraticPowerContent.intVal_eq_iff hp.two_le hyne).mpr
    constructor
    · exact hpyC
    · intro hnext
      have hp0 : (p : Int) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hcancel : (p : Int) ∣ B := by
        apply Int.dvd_of_mul_dvd_mul_left
          (pow_ne_zero _ hp0)
        rw [hBeq, pow_succ] at hnext
        exact hnext
      exact hBunit hcancel
  have hbf : x.b ≠ 0 := by
    intro hb
    apply hBne
    have hzero : (p : Int) ^ C * B = 0 := by
      simpa [y, hb] using hBeq.symm
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  have hyval_mul := QuadraticPowerContent.intVal_mul hp hf0 hbf
  have hCeq : C = conductorVal p f + QuadraticPowerContent.intVal p x.b := by
    calc
      C = QuadraticPowerContent.intVal p y := hYval.symm
      _ = QuadraticPowerContent.intVal p ((f : Int) * x.b) := by rfl
      _ = QuadraticPowerContent.intVal p (f : Int) +
          QuadraticPowerContent.intVal p x.b := hyval_mul
      _ = conductorVal p f + QuadraticPowerContent.intVal p x.b := by rfl
  have htEq : orderContentVal p x = QuadraticPowerContent.intVal p x.b := by
    by_cases ha : x.a = 0
    · simp [orderContentVal, ha, Int.gcd_zero_left, QuadraticPowerContent.intVal]
    · have hg := QuadraticPowerContent.intVal_gcd hp.two_le ha hbf
      have hale : conductorVal p f + QuadraticPowerContent.intVal p x.b ≤
          QuadraticPowerContent.intVal p x.a := by
        have hpaVal := (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le ha).mp hpaC
        rw [hCeq] at hpaVal
        exact hpaVal
      rw [show orderContentVal p x =
          min (QuadraticPowerContent.intVal p x.a) (QuadraticPowerContent.intVal p x.b) by
            simpa [orderContentVal, QuadraticPowerContent.intVal] using hg]
      exact Nat.min_eq_right (by omega)
  dsimp [C, t0, h] at hCeq htEq ⊢
  rw [htEq]
  omega

end QpcMulti
