import QpcMulti.GeneralDefect

namespace QpcMulti

/-- Ambient coordinates after removing the full local content
`v_p(gcd(a,f b))`. -/
def normalizedAmbient (p f : Nat) (x : QPair) : QPair :=
  let C := ambientContentVal p f x
  ⟨x.a / (p : Int) ^ C, ((f : Int) * x.b) / (p : Int) ^ C⟩

theorem normalizedAmbient_factorization
    {T D : Int} {p f : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩) :
    qNorm T D (adapted f x) =
      (p : Int) ^ (2 * ambientContentVal p f x) *
        qNorm T D (normalizedAmbient p f x) := by
  let C := ambientContentVal p f x
  let y : Int := (f : Int) * x.b
  have hg0 : Int.gcd x.a y ≠ 0 := ambient_gcd_ne_zero hf hx
  have hCpow : (p : Int) ^ C ∣ Int.gcd x.a y := by
    dsimp [C, ambientContentVal, y]
    exact_mod_cast (QuadraticPowerContent.pow_natVal_dvd (p := p)
      (n := Int.gcd x.a y))
  have hpaC : (p : Int) ^ C ∣ x.a :=
    Int.dvd_trans (by exact_mod_cast hCpow) (Int.gcd_dvd_left _ _)
  have hpyC : (p : Int) ^ C ∣ y :=
    Int.dvd_trans (by exact_mod_cast hCpow) (Int.gcd_dvd_right _ _)
  have hAeq : x.a = (p : Int) ^ C * (x.a / (p : Int) ^ C) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpaC).symm
  have hBeq : y = (p : Int) ^ C * (y / (p : Int) ^ C) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpyC).symm
  change qNorm T D ⟨x.a, y⟩ =
    (p : Int) ^ (2 * C) *
      qNorm T D ⟨x.a / (p : Int) ^ C, y / (p : Int) ^ C⟩
  simp only [qNorm]
  have hpC0 : (p : Int) ^ C ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hdivA : ((p : Int) ^ C * (x.a / (p : Int) ^ C)) /
      (p : Int) ^ C = x.a / (p : Int) ^ C :=
    by simpa [Int.mul_comm] using
      (Int.mul_ediv_cancel (x.a / (p : Int) ^ C) hpC0)
  have hdivB : ((p : Int) ^ C * (y / (p : Int) ^ C)) /
      (p : Int) ^ C = y / (p : Int) ^ C :=
    by simpa [Int.mul_comm] using
      (Int.mul_ediv_cancel (y / (p : Int) ^ C) hpC0)
  rw [hAeq, hBeq, hdivA, hdivB]
  ring

theorem normalizedAmbient_localPrimitive
    {p f : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩) :
    ¬ (p : Int) ∣ Int.gcd (normalizedAmbient p f x).a
      (normalizedAmbient p f x).b := by
  let C := ambientContentVal p f x
  let y : Int := (f : Int) * x.b
  have hg0 : Int.gcd x.a y ≠ 0 := ambient_gcd_ne_zero hf hx
  have hCpow : (p : Int) ^ C ∣ Int.gcd x.a y := by
    dsimp [C, ambientContentVal, y]
    exact_mod_cast (QuadraticPowerContent.pow_natVal_dvd (p := p)
      (n := Int.gcd x.a y))
  have hpaC : (p : Int) ^ C ∣ x.a :=
    Int.dvd_trans (by exact_mod_cast hCpow) (Int.gcd_dvd_left _ _)
  have hpyC : (p : Int) ^ C ∣ y :=
    Int.dvd_trans (by exact_mod_cast hCpow) (Int.gcd_dvd_right _ _)
  have hAeq : x.a = (p : Int) ^ C * (x.a / (p : Int) ^ C) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpaC).symm
  have hBeq : y = (p : Int) ^ C * (y / (p : Int) ^ C) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpyC).symm
  intro hprim
  change (p : Int) ∣ Int.gcd (x.a / (p : Int) ^ C) (y / (p : Int) ^ C) at hprim
  have hpa : (p : Int) ∣ (x.a / (p : Int) ^ C) := by
    exact Int.dvd_trans hprim (Int.gcd_dvd_left _ _)
  have hpb : (p : Int) ∣ (y / (p : Int) ^ C) := by
    exact Int.dvd_trans hprim (Int.gcd_dvd_right _ _)
  have hpaC1 : (p : Int) ^ (C + 1) ∣ x.a := by
    rw [hAeq, pow_succ]
    exact Int.mul_dvd_mul (dvd_refl _) hpa
  have hpbC1 : (p : Int) ^ (C + 1) ∣ y := by
    rw [hBeq, pow_succ]
    exact Int.mul_dvd_mul (dvd_refl _) hpb
  have hpgNat : p ^ (C + 1) ∣ Int.gcd x.a y := by
    apply Int.dvd_gcd <;> exact_mod_cast (show (p : Int) ^ (C + 1) ∣ _ from
      (by assumption))
  have hpg : (p : Int) ^ (C + 1) ∣ (Int.gcd x.a y : Int) := by
    exact_mod_cast hpgNat
  have hno := QuadraticPowerContent.not_pow_succ_natVal_dvd hp.two_le hg0
  apply hno
  dsimp [C, ambientContentVal, y] at hpg ⊢
  exact_mod_cast hpg

theorem normalizedAmbient_norm_ne_zero
    {T D : Int} {p f : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩)
    (hnorm : qNorm T D (adapted f x) ≠ 0) :
    qNorm T D (normalizedAmbient p f x) ≠ 0 := by
  intro hzero
  apply hnorm
  rw [normalizedAmbient_factorization hp hf hx, hzero]
  simp

theorem normalizedAmbient_valuation
    {T D : Int} {p f : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩)
    (hnorm : qNorm T D (adapted f x) ≠ 0) :
    QuadraticPowerContent.intVal p (qNorm T D (adapted f x)) =
      2 * ambientContentVal p f x +
        QuadraticPowerContent.intVal p (qNorm T D (normalizedAmbient p f x)) := by
  have hnorm0 := normalizedAmbient_norm_ne_zero hp hf hx hnorm
  rw [normalizedAmbient_factorization hp hf hx,
    QuadraticPowerContent.intVal_mul hp]
  · have hp_pow : QuadraticPowerContent.intVal p ((p : Int) ^
          (2 * ambientContentVal p f x)) =
        2 * ambientContentVal p f x := by
      simp only [QuadraticPowerContent.intVal, Int.natAbs_pow,
        Int.natAbs_natCast]
      rw [QuadraticPowerContent.natVal_prime_pow hp]
    rw [hp_pow]
  · exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  · exact hnorm0

end QpcMulti
