import QuadraticPowerContent.LocalValuation

/-!
# Adapted Conductor Coordinates and Local Basis Compatibility (LEM-PO03)

Defines adapted local coordinates at a conductor prime `p ∣ f` with `h = v_p(f) ≥ 1`:
  `α = a + p^h * b * τ`, `τ^2 - t0 * τ + d0 = 0` (`T = p^h * t0`, `D = p^(2h) * d0`).

Formalizes:
* `LEM-PO03` (`gl2_local_content_invariance`, `gl2_local_primitivity_iff`):
  `GL_2(ℤ_(p))` global-to-local adapted basis transitions preserve `natVal p (gcd a b)` and local primitivity.
* `depth` (`j = min(v_p(a), h)`), forced divisibility `p ∣ a` and `p ∤ b` when `p ∣ A`,
  and exact norm valuation formulas in shallow (`j < h`) and saturated (`j = h`) regimes.
-/

namespace QuadraticPowerContent

/-- Adapted norm form in `R_p = Z_p + p^h S`, where `S = Z_p[τ]` with `τ^2 - t0 τ + d0 = 0`. -/
def adaptedNorm (p h : Nat) (t0 d0 a b : Int) : Int :=
  qNorm ((p : Int) ^ h * t0) ((p : Int) ^ (2 * h) * d0) a b

/-- Adapted first product coordinate in `R_p` (coefficient of `1`). -/
def adaptedX (p h : Nat) (d0 a b c d : Int) : Int :=
  compX ((p : Int) ^ (2 * h) * d0) a b c d

/-- Adapted second product coordinate in `R_p` (coefficient of `p^h τ`). -/
def adaptedY (p h : Nat) (t0 a b c d : Int) : Int :=
  compY ((p : Int) ^ h * t0) a b c d

/-- Conductor depth `min(v_p(a), h)` with `depth p h 0 = h`. -/
def depth (p h : Nat) (a : Int) : Nat :=
  EVal.minNat h (eVal p a)

theorem depth_le_h (p h : Nat) (a : Int) : depth p h a ≤ h := by
  unfold depth
  cases eVal p a with
  | infty => simp
  | fin v => exact Nat.min_le_left h v

theorem depth_eq_zero_iff {p h : Nat} (hp : 2 ≤ p) (hh : 1 ≤ h) (a : Int) :
    depth p h a = 0 ↔ ¬ (p : Int) ∣ a := by
  unfold depth
  by_cases ha : a = 0
  · subst ha; simp [eVal_zero]; omega
  · rw [eVal_of_ne_zero ha, EVal.minNat_fin]
    constructor
    · intro hmin
      have h0 : intVal p a = 0 := by
        simp only [Nat.min_def] at hmin
        split at hmin <;> omega
      exact (intVal_eq_zero_iff hp ha).mp h0
    · intro hnd
      have h0 : intVal p a = 0 := (intVal_eq_zero_iff hp ha).mpr hnd
      rw [h0]; simp

theorem pow_depth_dvd {p h : Nat} (hp : 2 ≤ p) (a : Int) :
    (p : Int) ^ depth p h a ∣ a := by
  unfold depth
  by_cases ha : a = 0
  · subst ha; simp
  · rw [eVal_of_ne_zero ha, EVal.minNat_fin]
    exact (int_pow_dvd_iff_le_intVal hp ha).mpr (Nat.min_le_right _ _)

theorem not_pow_succ_depth_dvd {p h : Nat} (hp : 2 ≤ p) {a : Int} (hlt : depth p h a < h) :
    a ≠ 0 ∧ ¬ (p : Int) ^ (depth p h a + 1) ∣ a := by
  unfold depth at hlt ⊢
  by_cases ha : a = 0
  · subst ha; simp [eVal_zero] at hlt
  · refine ⟨ha, ?_⟩
    rw [eVal_of_ne_zero ha, EVal.minNat_fin] at hlt ⊢
    have hlt_v : intVal p a < h := by
      simp only [Nat.min_def] at hlt
      split at hlt <;> omega
    have heq : Nat.min h (intVal p a) = intVal p a := by
      simp only [Nat.min_def]
      split <;> omega
    rw [heq]
    exact ((intVal_eq_iff hp ha).mp rfl).2

theorem adaptedX_comm (p h : Nat) (d0 a b c d : Int) :
    adaptedX p h d0 c d a b = adaptedX p h d0 a b c d := by
  simp only [adaptedX, compX]; grind

theorem adaptedY_comm (p h : Nat) (t0 a b c d : Int) :
    adaptedY p h t0 c d a b = adaptedY p h t0 a b c d := by
  simp only [adaptedY, compY]; grind

/-- **LEM-PO03 (Global-to-local adapted basis compatibility)**:
For any `n, u : Int` with `¬ p ∣ u` and `(a, b) ≠ (0, 0)`, the `GL_2(ℤ_(p))` basis change
`(a, b) ↦ (a + n * b, u * b)` preserves `natVal p (Int.gcd a b)`. -/
theorem gl2_local_content_invariance (p : Nat) (hp : IsPrime p) (n u a b : Int)
    (hnu : ¬ (p : Int) ∣ u) (hne : a ≠ 0 ∨ b ≠ 0) :
    (a + n * b ≠ 0 ∨ u * b ≠ 0) ∧
    natVal p (Int.gcd (a + n * b) (u * b)) = natVal p (Int.gcd a b) := by
  have hu0 : u ≠ 0 := by intro h0; apply hnu; rw [h0]; exact Int.dvd_zero _
  have hne' : a + n * b ≠ 0 ∨ u * b ≠ 0 := by
    by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a ≠ 0 := hne.resolve_right (fun h => h rfl)
      left; simpa using ha0
    · right; exact Int.mul_ne_zero hu0 hb0
  refine ⟨hne', ?_⟩
  have hg1_ne : Int.gcd (a + n * b) (u * b) ≠ 0 := by
    intro h0
    rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hne' with h | h <;> exact h (by assumption)
  have hg2_ne : Int.gcd a b ≠ 0 := by
    intro h0
    rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hne with h | h <;> exact h (by assumption)
  have hiff : ∀ k : Nat,
      ((p : Int) ^ k ∣ a + n * b ∧ (p : Int) ^ k ∣ u * b) ↔
      ((p : Int) ^ k ∣ a ∧ (p : Int) ^ k ∣ b) := by
    intro k
    constructor
    · rintro ⟨h1, h2⟩
      have hpb : (p : Int) ^ k ∣ b := by
        have hu_nat : ¬ p ∣ u.natAbs := fun h => hnu (Int.ofNat_dvd_left.mpr h)
        have hcop : Nat.Coprime (p ^ k) u.natAbs :=
          (hp.coprime_iff_not_dvd.mpr hu_nat).pow_left k
        have h2_nat : p ^ k ∣ u.natAbs * b.natAbs := by
          rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left, Int.natCast_pow]; exact h2
        rw [← Int.natCast_pow, Int.ofNat_dvd_left]
        exact hcop.dvd_of_dvd_mul_left h2_nat
      have hpa : (p : Int) ^ k ∣ a := by
        have ha_eq : a = (a + n * b) - n * b := by omega
        rw [ha_eq]
        exact Int.dvd_sub h1 (Int.dvd_mul_of_dvd_right hpb)
      exact ⟨hpa, hpb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨Int.dvd_add ha (Int.dvd_mul_of_dvd_right hb),
             Int.dvd_mul_of_dvd_right hb⟩
  have hle_equiv : ∀ k : Nat,
      k ≤ natVal p (Int.gcd (a + n * b) (u * b)) ↔ k ≤ natVal p (Int.gcd a b) := by
    intro k
    rw [← pow_dvd_iff_le_natVal hp.two_le hg1_ne, ← pow_dvd_iff_le_natVal hp.two_le hg2_ne]
    constructor
    · intro h
      have h' : (p : Int) ^ k ∣ ↑(Int.gcd (a + n * b) (u * b)) := by
        rw [← Int.natCast_pow, Int.ofNat_dvd]; exact h
      have h1 : (p : Int) ^ k ∣ a + n * b := Int.dvd_trans h' (Int.gcd_dvd_left _ _)
      have h2 : (p : Int) ^ k ∣ u * b := Int.dvd_trans h' (Int.gcd_dvd_right _ _)
      have hb := (hiff k).mp ⟨h1, h2⟩
      exact Int.dvd_gcd (by rw [Int.natCast_pow]; exact hb.1) (by rw [Int.natCast_pow]; exact hb.2)
    · intro h
      have h' : (p : Int) ^ k ∣ ↑(Int.gcd a b) := by
        rw [← Int.natCast_pow, Int.ofNat_dvd]; exact h
      have h1 : (p : Int) ^ k ∣ a := Int.dvd_trans h' (Int.gcd_dvd_left _ _)
      have h2 : (p : Int) ^ k ∣ b := Int.dvd_trans h' (Int.gcd_dvd_right _ _)
      have hb := (hiff k).mpr ⟨h1, h2⟩
      exact Int.dvd_gcd (by rw [Int.natCast_pow]; exact hb.1) (by rw [Int.natCast_pow]; exact hb.2)
  have h1 := (hle_equiv (natVal p (Int.gcd (a + n * b) (u * b)))).mp (Nat.le_refl _)
  have h2 := (hle_equiv (natVal p (Int.gcd a b))).mpr (Nat.le_refl _)
  omega

/-- **LEM-PO03 (Local primitivity preservation)**. -/
theorem gl2_local_primitivity_iff (p : Nat) (hp : IsPrime p) (n u a b : Int)
    (hnu : ¬ (p : Int) ∣ u) :
    ¬ p ∣ Int.gcd (a + n * b) (u * b) ↔ ¬ p ∣ Int.gcd a b := by
  by_cases hne : a ≠ 0 ∨ b ≠ 0
  · rcases gl2_local_content_invariance p hp n u a b hnu hne with ⟨hne', hval⟩
    have hg1 : Int.gcd (a + n * b) (u * b) ≠ 0 := by
      intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
      rcases hne' with h | h <;> exact h (by assumption)
    have hg2 : Int.gcd a b ≠ 0 := by
      intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
      rcases hne with h | h <;> exact h (by assumption)
    rw [← natVal_eq_zero_iff hp.two_le hg1, ← natVal_eq_zero_iff hp.two_le hg2, hval]
  · have ha0 : a = 0 := Classical.byContradiction (fun h => hne (Or.inl h))
    have hb0 : b = 0 := Classical.byContradiction (fun h => hne (Or.inr h))
    subst ha0; subst hb0
    simp

/-- If `h ≥ 1`, `(a, b)` is locally primitive at `p`, and `p ∣ adaptedNorm`,
then `p ∣ a`, `p ∤ b`, and `1 ≤ depth p h a`. -/
theorem adapted_dvd_norm_forces {p h : Nat} {t0 d0 a b : Int}
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hprim : ¬ p ∣ Int.gcd a b) (hnorm : (p : Int) ∣ adaptedNorm p h t0 d0 a b) :
    (p : Int) ∣ a ∧ ¬ (p : Int) ∣ b ∧ 1 ≤ depth p h a := by
  have hpb : ¬ (p : Int) ∣ b :=
    not_dvd_snd_of_locallyPrimitive_of_dvd_norm hp hprim hnorm
  have hph : (p : Int) ∣ (p : Int) ^ h := by
    rw [← Int.natCast_pow, Int.ofNat_dvd, show h = (h - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have hp2h : (p : Int) ∣ (p : Int) ^ (2 * h) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd, show 2 * h = (2 * h - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have hpa2 : (p : Int) ∣ a ^ 2 := by
    have heq : a ^ 2 = adaptedNorm p h t0 d0 a b -
        (((p : Int) ^ h * t0) * a * b + ((p : Int) ^ (2 * h) * d0) * b ^ 2) := by
      simp only [adaptedNorm, qNorm]; grind
    rw [heq]
    exact Int.dvd_sub hnorm
      (Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hph)))
                   (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hp2h)))
  have hpa : (p : Int) ∣ a := hp.dvd_pow_int hpa2
  have hdep : 1 ≤ depth p h a := by
    have hne0 : depth p h a ≠ 0 := by
      intro h0
      exact ((depth_eq_zero_iff hp.two_le hh a).mp h0) hpa
    omega
  exact ⟨hpa, hpb, hdep⟩

/-- In the shallow regime `j = depth p h a < h` (with `p ∣ adaptedNorm`),
`adaptedNorm ≠ 0` and `intVal p adaptedNorm = 2 * j`. -/
theorem adaptedNorm_eq_shallow {p h : Nat} {t0 d0 a b : Int}
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hprim : ¬ p ∣ Int.gcd a b) (hnorm : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hlt : depth p h a < h) :
    adaptedNorm p h t0 d0 a b ≠ 0 ∧
    intVal p (adaptedNorm p h t0 d0 a b) = 2 * depth p h a := by
  let j := depth p h a
  change j < h at hlt
  have hpb := (adapted_dvd_norm_forces hp hh hprim hnorm).2.1
  have hpa_dvd : (p : Int) ^ j ∣ a := pow_depth_dvd hp.two_le a
  rcases not_pow_succ_depth_dvd hp.two_le hlt with ⟨_ha_ne, hpa_ndvd⟩
  let a1 := a / (p : Int) ^ j
  have ha_eq : a = (p : Int) ^ j * a1 := by
    rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hpa_dvd).symm
  have hpa1 : ¬ (p : Int) ∣ a1 := by
    intro hdiv
    apply hpa_ndvd
    change (p : Int) ^ (j + 1) ∣ a
    rw [ha_eq, Int.pow_succ]
    exact Int.mul_dvd_mul (Int.dvd_refl _) hdiv
  let inner := a1 ^ 2 + (p : Int) ^ (h - j) * t0 * a1 * b + (p : Int) ^ (2 * (h - j)) * d0 * b ^ 2
  have hnorm_fac : adaptedNorm p h t0 d0 a b = (p : Int) ^ (2 * j) * inner := by
    have hp_h : (p : Int) ^ h = (p : Int) ^ j * (p : Int) ^ (h - j) := by
      rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    have hp_2h : (p : Int) ^ (2 * h) = (p : Int) ^ (2 * j) * (p : Int) ^ (2 * (h - j)) := by
      rw [← Int.pow_add, show 2 * j + 2 * (h - j) = 2 * h by omega]
    have hp_2j : (p : Int) ^ (2 * j) = ((p : Int) ^ j) ^ 2 := by
      rw [Nat.mul_comm 2 j, Int.pow_mul]
    simp only [adaptedNorm, qNorm, inner]
    rw [ha_eq, hp_h, hp_2h, hp_2j]
    grind
  have hp_hj : (p : Int) ∣ (p : Int) ^ (h - j) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd, show h - j = (h - j - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have hp_2hj : (p : Int) ∣ (p : Int) ^ (2 * (h - j)) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd, show 2 * (h - j) = (2 * (h - j) - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have hp_inner : ¬ (p : Int) ∣ inner := by
    intro hdiv
    have hpa1_sq : (p : Int) ∣ a1 ^ 2 := by
      have heq : a1 ^ 2 = inner -
          ((p : Int) ^ (h - j) * t0 * a1 * b + (p : Int) ^ (2 * (h - j)) * d0 * b ^ 2) := by
        simp only [inner]; grind
      rw [heq]
      exact Int.dvd_sub hdiv
        (Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hp_hj)))
                     (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hp_2hj)))
    exact hpa1 (hp.dvd_pow_int hpa1_sq)
  have hinner_ne : inner ≠ 0 := fun h0 => hp_inner (by rw [h0]; exact Int.dvd_zero _)
  have hnorm_ne : adaptedNorm p h t0 d0 a b ≠ 0 := by
    rw [hnorm_fac]
    exact Int.mul_ne_zero (int_pow_ne_zero (2 * j) (by have := hp.ne_zero; omega)) hinner_ne
  refine ⟨hnorm_ne, ?_⟩
  rw [hnorm_fac, intVal_mul hp (int_pow_ne_zero (2 * j) (by have := hp.ne_zero; omega)) hinner_ne]
  have hv_pow : intVal p ((p : Int) ^ (2 * j)) = 2 * j := by
    simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]
    exact natVal_prime_pow hp
  have hv_in : intVal p inner = 0 := (intVal_eq_zero_iff hp.two_le hinner_ne).mpr hp_inner
  rw [hv_pow, hv_in, Nat.add_zero]

/-- In the saturated regime `depth p h a = h`, `a = p^h * a1` and
`adaptedNorm = p^(2*h) * qNorm t0 d0 a1 b`. -/
theorem adaptedNorm_eq_saturated {p h : Nat} {t0 d0 a b : Int}
    (hp : IsPrime p) (hdep : depth p h a = h) :
    let a1 := a / (p : Int) ^ h
    a = (p : Int) ^ h * a1 ∧
    adaptedNorm p h t0 d0 a b = (p : Int) ^ (2 * h) * qNorm t0 d0 a1 b ∧
    (adaptedNorm p h t0 d0 a b ≠ 0 →
      qNorm t0 d0 a1 b ≠ 0 ∧
      intVal p (adaptedNorm p h t0 d0 a b) = 2 * h + intVal p (qNorm t0 d0 a1 b)) := by
  intro a1
  have hpa_dvd : (p : Int) ^ h ∣ a := by
    rw [← hdep]; exact pow_depth_dvd hp.two_le a
  have ha_eq : a = (p : Int) ^ h * a1 := by
    rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hpa_dvd).symm
  have hnorm_fac : adaptedNorm p h t0 d0 a b = (p : Int) ^ (2 * h) * qNorm t0 d0 a1 b := by
    have hp_2h : (p : Int) ^ (2 * h) = ((p : Int) ^ h) ^ 2 := by
      rw [Nat.mul_comm 2 h, Int.pow_mul]
    simp only [adaptedNorm, qNorm]
    rw [ha_eq, hp_2h]
    grind
  refine ⟨ha_eq, hnorm_fac, ?_⟩
  intro hne
  rw [hnorm_fac] at hne
  have hq_ne : qNorm t0 d0 a1 b ≠ 0 := by
    intro h0; apply hne; rw [h0, Int.mul_zero]
  refine ⟨hq_ne, ?_⟩
  rw [hnorm_fac, intVal_mul hp (int_pow_ne_zero (2 * h) (by have := hp.ne_zero; omega)) hq_ne]
  have hv_pow : intVal p ((p : Int) ^ (2 * h)) = 2 * h := by
    simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]
    exact natVal_prime_pow hp
  rw [hv_pow]

end QuadraticPowerContent
