import QuadraticPowerContent.ConductorCoordinates

/-!
# Exact Local Conductor Classification (C0 and LEM-PO06)

Formalizes the exhaustive conductor-prime classification `C0` for adapted local coordinates
`α = a + p^h b τ`, `β = c + p^h d τ` (`h ≥ 1`, `τ^2 - t0 τ + d0 = 0`, nonzero norms):
* `C0_unit_norm`: one norm not divisible by `p` gives `t = 0`, `M = 0`.
* `C0_unequal_depths`: `j ≠ ell` gives `t = min j ell`, `M = 2 * min j ell`.
* `C0_equal_shallow`: `j = ell < h` gives `M = 2 * j`, `t = min(2j, j + v_p(u + v + p^(h-j) t0))`
  plus `C0_equal_shallow_prime_two_parity` at `p = 2`.
* `C0_saturated`: `j = ell = h` gives `C0-S` and the `G0`-equivalent formula (`eVal` handles `X = 0` / `Y = 0`).
* All 6 rows of `C0` §4 prime-type table (`LEM-PO06` and wild ramification at `p = 2`),
  the split-`2` positive-residual-valuation property `C0_split_two_positive_residual`,
  and the unified `C0_exhaustive` theorem.
-/

namespace QuadraticPowerContent

/-- Helper: subtract a finite valuation from an extended valuation (keeping `∞`). -/
def EVal.subFin (a : Nat) : EVal → EVal
  | .infty => .infty
  | .fin v => .fin (v - a)

private theorem int_even_or_odd (x : Int) :
    (∃ k : Int, x = 2 * k) ∨ (∃ k : Int, x = 2 * k + 1) := by
  by_cases h : x % 2 = 0
  · exact Or.inl ⟨x / 2, by omega⟩
  · exact Or.inr ⟨x / 2, by omega⟩

private theorem int_odd_of_not_two_dvd {x : Int} (h : ¬ (2 : Int) ∣ x) :
    ∃ k : Int, x = 2 * k + 1 := by
  rcases int_even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact False.elim (h ⟨k, hk⟩)
  · exact ⟨k, hk⟩

private theorem nat_min_add_left (k a b : Nat) : min (k + a) (k + b) = k + min a b := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left h]
  · have hba : b ≤ a := Nat.le_of_not_ge h
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right hba]

private theorem nat_min_eq_if (a b : Nat) : min a b = if a ≤ b then a else b :=
  Nat.min_def

private theorem wild_two_dvd_compY (t0 d0 a1 b c1 d : Int)
    (ht0 : (2 : Int) ∣ t0) (hpb : ¬ (2 : Int) ∣ b) (hpd : ¬ (2 : Int) ∣ d)
    (hFa : (2 : Int) ∣ qNorm t0 d0 a1 b) (hFc : (2 : Int) ∣ qNorm t0 d0 c1 d) :
    (2 : Int) ∣ compY t0 a1 b c1 d := by
  rcases ht0 with ⟨kt, rfl⟩
  rcases int_odd_of_not_two_dvd hpb with ⟨kb, rfl⟩
  rcases int_odd_of_not_two_dvd hpd with ⟨kd, rfl⟩
  rcases hFa with ⟨qa, hqa⟩
  rcases hFc with ⟨qc, hqc⟩
  have hsum_sq : (2 : Int) ∣ (a1 + c1) ^ 2 := by
    refine ⟨qa + qc - kt * a1 * (2 * kb + 1) - kt * c1 * (2 * kd + 1) -
      d0 * (2 * kb ^ 2 + 2 * kb + 2 * kd ^ 2 + 2 * kd + 1) + a1 * c1, ?_⟩
    simp only [qNorm] at hqa hqc
    grind
  have hsum : (2 : Int) ∣ a1 + c1 := isPrime_two.dvd_pow_int hsum_sq
  rcases hsum with ⟨ks, hks⟩
  refine ⟨ks + a1 * kd + kb * c1 + kt * (2 * kb + 1) * (2 * kd + 1), ?_⟩
  simp only [compY]
  grind

theorem adaptedNorm_ne_zero_of_mul_val {p h : Nat} {t0 d0 a b c d : Int}
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0) :
    adaptedX p h d0 a b c d ≠ 0 ∨ adaptedY p h t0 a b c d ≠ 0 := by
  have hm := mul_ne_zero_of_norms_ne_zero (T := (p : Int) ^ h * t0) (D := (p : Int) ^ (2 * h) * d0)
    (α := ⟨a, b⟩) (β := ⟨c, d⟩) hA hB
  by_cases hx : adaptedX p h d0 a b c d = 0
  · by_cases hy : adaptedY p h t0 a b c d = 0
    · exfalso; apply hm
      change (⟨adaptedX p h d0 a b c d, adaptedY p h t0 a b c d⟩ : QPair) = QPair.zero
      rw [hx, hy]; rfl
    · exact Or.inr hy
  · exact Or.inl hx

/-- **C0 Case 0 (Unit norm)**: if `p ∤ A` or `p ∤ B`, then `t = 0` and `M = 0`. -/
theorem C0_unit_norm (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hunit : ¬ (p : Int) ∣ adaptedNorm p h t0 d0 a b ∨ ¬ (p : Int) ∣ adaptedNorm p h t0 d0 c d) :
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let X := adaptedX p h d0 a b c d
    let Y := adaptedY p h t0 a b c d
    natVal p (Int.gcd X Y) = 0 ∧ min (intVal p A) (intVal p B) = 0 := by
  intro A B X Y
  have hg := local_gcd_identity_val ((p : Int) ^ h * t0) ((p : Int) ^ (2 * h) * d0)
    a b c d p hp hab hcd hA hB
  rcases hunit with hnuA | hnuB
  · have hvA : intVal p A = 0 := (intVal_eq_zero_iff hp.two_le hA).mpr hnuA
    have ht0 : natVal p (Int.gcd X Y) = 0 := by
      have h1 := hg.1
      change natVal p (Int.gcd X Y) = EVal.minNat (intVal p A) (eVal p Y) at h1
      rw [h1, hvA]
      cases eVal p Y <;> simp
    exact ⟨ht0, by rw [hvA, Nat.zero_min]⟩
  · have hvB : intVal p B = 0 := (intVal_eq_zero_iff hp.two_le hB).mpr hnuB
    have ht0 : natVal p (Int.gcd X Y) = 0 := by
      have h2 := hg.2
      change natVal p (Int.gcd X Y) = EVal.minNat (intVal p B) (eVal p Y) at h2
      rw [h2, hvB]
      cases eVal p Y <;> simp
    exact ⟨ht0, by rw [hvB, Nat.min_zero]⟩

private theorem C0_unequal_depths_aux (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj_lt : depth p h a < depth p h c) :
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let X := adaptedX p h d0 a b c d
    let Y := adaptedY p h t0 a b c d
    natVal p (Int.gcd X Y) = depth p h a ∧
    min (intVal p A) (intVal p B) = 2 * depth p h a := by
  intro A B X Y
  let j := depth p h a
  let ell := depth p h c
  have hle_h : ell ≤ h := depth_le_h p h c
  have hj_lt_h : j < h := Nat.lt_of_lt_of_le hj_lt hle_h
  have hvA : intVal p A = 2 * j := (adaptedNorm_eq_shallow hp hh hab hdvdA hj_lt_h).2
  have hvB_ge : 2 * j < intVal p B := by
    by_cases hell_lt : ell < h
    · have hvB := (adaptedNorm_eq_shallow hp hh hcd hdvdB hell_lt).2
      rw [hvB]; omega
    · have hell_eq : ell = h := by omega
      have hsat := (adaptedNorm_eq_saturated (p := p) (h := h) (t0 := t0) (d0 := d0) (a := c) (b := d) hp hell_eq).2.2 hB
      rw [hsat.2]; omega
  have hM : min (intVal p A) (intVal p B) = 2 * j := by
    rw [hvA]; exact Nat.min_eq_left (Nat.le_of_lt hvB_ge)
  have hpd : ¬ (p : Int) ∣ d := (adapted_dvd_norm_forces hp hh hcd hdvdB).2.1
  rcases not_pow_succ_depth_dvd hp.two_le hj_lt_h with ⟨ha_ne, ha_ndvd⟩
  have had_ne : a * d ≠ 0 := Int.mul_ne_zero ha_ne (fun h0 => hpd (by rw [h0]; exact Int.dvd_zero _))
  have had_val : intVal p (a * d) = j := by
    have hd_val : intVal p d = 0 :=
      (intVal_eq_zero_iff hp.two_le (fun h0 => hpd (by rw [h0]; exact Int.dvd_zero _))).mpr hpd
    have ha_val : intVal p a = j := by
      rw [intVal_eq_iff hp.two_le ha_ne]
      exact ⟨pow_depth_dvd hp.two_le a, ha_ndvd⟩
    rw [intVal_mul hp ha_ne (fun h0 => hpd (by rw [h0]; exact Int.dvd_zero _)), ha_val, hd_val, Nat.add_zero]
  have hbc_ge : EVal.le (.fin ell) (eVal p (b * c)) := by
    rw [eVal_ge_fin_iff_pow_dvd hp.two_le]
    exact Int.dvd_mul_of_dvd_right (pow_depth_dvd hp.two_le c)
  have hpht_ge : EVal.le (.fin h) (eVal p (((p : Int) ^ h * t0) * b * d)) := by
    rw [eVal_ge_fin_iff_pow_dvd hp.two_le]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_mul_right _ _))
  have hlt1 : EVal.lt (eVal p (a * d)) (eVal p (b * c)) := by
    rw [eVal_of_ne_zero had_ne, had_val]
    cases hbc0 : eVal p (b * c) with
    | infty => exact trivial
    | fin vbc =>
        rw [hbc0, EVal.le_fin_fin] at hbc_ge
        rw [EVal.lt_fin_fin]
        exact Nat.lt_of_lt_of_le hj_lt hbc_ge
  have hlt2 : EVal.lt (eVal p (a * d + b * c)) (eVal p (((p : Int) ^ h * t0) * b * d)) := by
    have hs := (eVal_add_eq_left_of_lt hp.two_le had_ne hlt1).2
    rw [hs, eVal_of_ne_zero had_ne, had_val]
    cases hpt0 : eVal p (((p : Int) ^ h * t0) * b * d) with
    | infty => exact trivial
    | fin vpt =>
        rw [hpt0, EVal.le_fin_fin] at hpht_ge
        rw [EVal.lt_fin_fin]
        exact Nat.lt_of_lt_of_le hj_lt_h hpht_ge
  have hsum1 := eVal_add_eq_left_of_lt hp.two_le had_ne hlt1
  have hsum2 := eVal_add_eq_left_of_lt hp.two_le hsum1.1 hlt2
  have hY_eq : Y = (a * d + b * c) + ((p : Int) ^ h * t0) * b * d := by
    simp only [Y, adaptedY, compY]
  have heY : eVal p Y = .fin j := by
    rw [hY_eq, hsum2.2, hsum1.2, eVal_of_ne_zero had_ne, had_val]
  have hg := local_gcd_identity_val ((p : Int) ^ h * t0) ((p : Int) ^ (2 * h) * d0)
    a b c d p hp hab hcd hA hB
  have ht : natVal p (Int.gcd X Y) = j := by
    have h1 := hg.1
    change natVal p (Int.gcd X Y) = EVal.minNat (intVal p A) (eVal p Y) at h1
    rw [h1, hvA, heY, EVal.minNat_fin]
    exact Nat.min_eq_right (by omega)
  exact ⟨ht, hM⟩

/-- **C0 Case 1 (Unequal depths)**: if `p ∣ A`, `p ∣ B`, and `j ≠ ell`,
then `t = min j ell` and `M = 2 * min j ell`. -/
theorem C0_unequal_depths (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hne : depth p h a ≠ depth p h c) :
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let X := adaptedX p h d0 a b c d
    let Y := adaptedY p h t0 a b c d
    natVal p (Int.gcd X Y) = min (depth p h a) (depth p h c) ∧
    min (intVal p A) (intVal p B) = 2 * min (depth p h a) (depth p h c) := by
  intro A B X Y
  by_cases hj : depth p h a < depth p h c
  · have haux := C0_unequal_depths_aux p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj
    rw [Nat.min_eq_left (Nat.le_of_lt hj)]
    exact haux
  · have hlt : depth p h c < depth p h a := by omega
    have haux := C0_unequal_depths_aux p h t0 d0 c d a b hp hh hcd hab hB hA hdvdB hdvdA hlt
    dsimp only [A, B, X, Y] at *
    rw [Nat.min_eq_right (Nat.le_of_lt hlt), Nat.min_comm (intVal p (adaptedNorm p h t0 d0 a b)) _,
        ← adaptedX_comm p h d0 a b c d, ← adaptedY_comm p h t0 a b c d]
    exact haux

/-- **C0 Case 2 (Equal shallow depths)**: `j = ell < h`, with `a = p^j a1`, `c = p^j c1`,
gives `M = 2*j` and `t = min(2*j, j + v_p(a1*d + c1*b + p^(h-j)*t0*b*d))`. -/
theorem C0_equal_shallow (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (heq : depth p h a = depth p h c) (hlt : depth p h a < h) :
    let j := depth p h a
    let a1 := a / (p : Int) ^ j
    let c1 := c / (p : Int) ^ j
    let S0 := a1 * d + c1 * b + (p : Int) ^ (h - j) * t0 * b * d
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let X := adaptedX p h d0 a b c d
    let Y := adaptedY p h t0 a b c d
    1 ≤ j ∧ min (intVal p A) (intVal p B) = 2 * j ∧
    Y = (p : Int) ^ j * S0 ∧
    natVal p (Int.gcd X Y) = EVal.minNat (2 * j) (EVal.add (.fin j) (eVal p S0)) ∧
    j ≤ natVal p (Int.gcd X Y) ∧ natVal p (Int.gcd X Y) ≤ 2 * j := by
  intro j a1 c1 S0 A B X Y
  have hj_pos : 1 ≤ j := (adapted_dvd_norm_forces hp hh hab hdvdA).2.2
  have hvA : intVal p A = 2 * j := (adaptedNorm_eq_shallow hp hh hab hdvdA hlt).2
  have hlt_c : depth p h c < h := by rw [← heq]; exact hlt
  have hvB : intVal p B = 2 * j := by
    have := (adaptedNorm_eq_shallow hp hh hcd hdvdB hlt_c).2
    rw [← heq] at this; exact this
  have hM : min (intVal p A) (intVal p B) = 2 * j := by
    rw [hvA, hvB, Nat.min_self]
  have ha_dvd : (p : Int) ^ j ∣ a := pow_depth_dvd hp.two_le a
  have hc_dvd : (p : Int) ^ j ∣ c := by
    dsimp only [j]; rw [heq]; exact pow_depth_dvd hp.two_le c
  have ha_eq : a = (p : Int) ^ j * a1 := by rw [Int.mul_comm]; exact (Int.ediv_mul_cancel ha_dvd).symm
  have hc_eq : c = (p : Int) ^ j * c1 := by rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hc_dvd).symm
  have hY_fac : Y = (p : Int) ^ j * S0 := by
    have hp_h : (p : Int) ^ h = (p : Int) ^ j * (p : Int) ^ (h - j) := by
      rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    simp only [Y, adaptedY, compY, S0]
    rw [ha_eq, hc_eq, hp_h]
    grind
  have hg := local_gcd_identity_val ((p : Int) ^ h * t0) ((p : Int) ^ (2 * h) * d0)
    a b c d p hp hab hcd hA hB
  have hpow_eval : eVal p ((p : Int) ^ j) = .fin j := by
    have hpj_ne : (p : Int) ^ j ≠ 0 := int_pow_ne_zero j (by have := hp.ne_zero; omega)
    rw [eVal_of_ne_zero hpj_ne]
    congr 1
    simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]
    exact natVal_prime_pow hp
  have ht_eq : natVal p (Int.gcd X Y) = EVal.minNat (2 * j) (EVal.add (.fin j) (eVal p S0)) := by
    have h1 := hg.1
    change natVal p (Int.gcd X Y) = EVal.minNat (intVal p A) (eVal p Y) at h1
    rw [h1, hvA, hY_fac, eVal_mul hp, hpow_eval]
  have ht_bounds : j ≤ natVal p (Int.gcd X Y) ∧ natVal p (Int.gcd X Y) ≤ 2 * j := by
    rw [ht_eq]
    cases eVal p S0 with
    | infty =>
        simp only [EVal.add, EVal.minNat_infty]
        omega
    | fin vs =>
        simp only [EVal.add_fin, EVal.minNat_fin, nat_min_eq_if]
        split <;> omega
  exact ⟨hj_pos, hM, hY_fac, ht_eq, ht_bounds⟩

/-- **C0 Case 2 (`p = 2` parity tightening)**: at `p = 2` in equal shallow depth,
the residual sum `S0` is automatically even, forcing `j + 1 ≤ t`. -/
theorem C0_equal_shallow_prime_two_parity (h : Nat) (t0 d0 a b c d : Int)
    (hh : 1 ≤ h) (hab : ¬ 2 ∣ Int.gcd a b) (hcd : ¬ 2 ∣ Int.gcd c d)
    (hA : adaptedNorm 2 h t0 d0 a b ≠ 0) (hB : adaptedNorm 2 h t0 d0 c d ≠ 0)
    (hdvdA : (2 : Int) ∣ adaptedNorm 2 h t0 d0 a b)
    (hdvdB : (2 : Int) ∣ adaptedNorm 2 h t0 d0 c d)
    (heq : depth 2 h a = depth 2 h c) (hlt : depth 2 h a < h) :
    let j := depth 2 h a
    let a1 := a / (2 : Int) ^ j
    let c1 := c / (2 : Int) ^ j
    let S0 := a1 * d + c1 * b + (2 : Int) ^ (h - j) * t0 * b * d
    (2 : Int) ∣ S0 ∧ j + 1 ≤ natVal 2 (Int.gcd (adaptedX 2 h d0 a b c d) (adaptedY 2 h t0 a b c d)) := by
  intro j a1 c1 S0
  have hsh := C0_equal_shallow 2 h t0 d0 a b c d isPrime_two hh hab hcd hA hB hdvdA hdvdB heq hlt
  have hj_pos : 1 ≤ j := hsh.1
  have hpb : ¬ (2 : Int) ∣ b := (adapted_dvd_norm_forces isPrime_two hh hab hdvdA).2.1
  have hpd : ¬ (2 : Int) ∣ d := (adapted_dvd_norm_forces isPrime_two hh hcd hdvdB).2.1
  have ha1_nd : ¬ (2 : Int) ∣ a1 := by
    have hns := (not_pow_succ_depth_dvd (p := 2) (h := h) (by decide) hlt).2
    intro hdiv; apply hns
    have ha_eq : a = (2 : Int) ^ j * a1 := by
      rw [Int.mul_comm]; exact (Int.ediv_mul_cancel (pow_depth_dvd (by decide) a)).symm
    have hdiv' : (2 : Int) ^ (j + 1) ∣ a := by
      rw [ha_eq, Int.pow_succ]
      exact Int.mul_dvd_mul (Int.dvd_refl _) hdiv
    exact hdiv'
  have hlt_c : depth 2 h c < h := by rw [← heq]; exact hlt
  have hc1_nd : ¬ (2 : Int) ∣ c1 := by
    have hns := (not_pow_succ_depth_dvd (p := 2) (h := h) (by decide) hlt_c).2
    intro hdiv; apply hns
    have hc_dvd : (2 : Int) ^ j ∣ c := by
      dsimp only [j]; rw [heq]; exact pow_depth_dvd (by decide) c
    have hc_eq : c = (2 : Int) ^ j * c1 := by
      rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hc_dvd).symm
    have hdiv' : (2 : Int) ^ (depth 2 h c + 1) ∣ c := by
      rw [← heq]; change (2 : Int) ^ (j + 1) ∣ c
      rw [hc_eq, Int.pow_succ]
      exact Int.mul_dvd_mul (Int.dvd_refl _) hdiv
    exact hdiv'
  have h2_hj : (2 : Int) ∣ (2 : Int) ^ (h - j) := by
    have hpow : (2 : Int) ^ (h - j) = (2 : Int) ^ ((h - j - 1) + 1) := by congr 1; omega
    rw [hpow, Int.pow_succ]
    exact Int.dvd_mul_left _ _
  have hS0_even : (2 : Int) ∣ S0 := by
    rcases int_odd_of_not_two_dvd ha1_nd with ⟨ka, ha_e⟩
    rcases int_odd_of_not_two_dvd hc1_nd with ⟨kc, hc_e⟩
    rcases int_odd_of_not_two_dvd hpb with ⟨kb, hb_e⟩
    rcases int_odd_of_not_two_dvd hpd with ⟨kd, hd_e⟩
    rcases h2_hj with ⟨kw, hkw⟩
    refine ⟨(2 * ka * kd + ka + kd) + (2 * kc * kb + kc + kb) + 1 + kw * t0 * b * d, ?_⟩
    simp only [S0]
    rw [hkw]
    have h1 : a1 * d = 2 * (2 * ka * kd + ka + kd) + 1 := by rw [ha_e, hd_e]; grind
    have h2 : c1 * b = 2 * (2 * kc * kb + kc + kb) + 1 := by rw [hc_e, hb_e]; grind
    rw [h1, h2]; grind
  refine ⟨hS0_even, ?_⟩
  rw [hsh.2.2.2.1]
  have hge : EVal.le (.fin 1) (eVal 2 S0) := (eVal_ge_fin_iff_pow_dvd (by decide)).mpr (by simpa using hS0_even)
  cases hs0 : eVal 2 S0 with
  | infty => simp only [EVal.add, EVal.minNat_infty]; omega
  | fin vs =>
      rw [hs0, EVal.le_fin_fin] at hge
      simp only [EVal.add_fin, EVal.minNat_fin, nat_min_eq_if]
      split <;> omega

/-- **C0 Case 3 (`C0-S`, Saturated depths `j = ell = h`)**:
Both inputs have `depth p h = h`. Writing `a = p^h a1`, `c = p^h c1`,
`Fa = qNorm t0 d0 a1 b`, `Fc = qNorm t0 d0 c1 d`, `σ = compX d0 a1 b c1 d`, `ρ = compY t0 a1 b c1 d`:
`eVal` formula `min(2h + v_p(σ), h + v_p(ρ))` AND `G0`-equivalent `min(2h + min(a0, b0), h + v_p(ρ))`. -/
theorem C0_saturated (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj : depth p h a = h) (hell : depth p h c = h) :
    let a1 := a / (p : Int) ^ h
    let c1 := c / (p : Int) ^ h
    let Fa := qNorm t0 d0 a1 b
    let Fc := qNorm t0 d0 c1 d
    let σ := compX d0 a1 b c1 d
    let ρ := compY t0 a1 b c1 d
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let X := adaptedX p h d0 a b c d
    let Y := adaptedY p h t0 a b c d
    Fa ≠ 0 ∧ Fc ≠ 0 ∧ ¬ p ∣ Int.gcd a1 b ∧ ¬ p ∣ Int.gcd c1 d ∧
    ¬ (p : Int) ∣ b ∧ ¬ (p : Int) ∣ d ∧
    X = (p : Int) ^ (2 * h) * σ ∧ Y = (p : Int) ^ h * ρ ∧
    min (intVal p A) (intVal p B) = 2 * h + min (intVal p Fa) (intVal p Fc) ∧
    EVal.fin (natVal p (Int.gcd X Y)) =
      EVal.min (EVal.add (.fin (2 * h)) (eVal p σ)) (EVal.add (.fin h) (eVal p ρ)) ∧
    natVal p (Int.gcd X Y) =
      EVal.minNat (2 * h + min (intVal p Fa) (intVal p Fc)) (EVal.add (.fin h) (eVal p ρ)) := by
  intro a1 c1 Fa Fc σ ρ A B X Y
  have hpb := (adapted_dvd_norm_forces hp hh hab hdvdA).2.1
  have hpd := (adapted_dvd_norm_forces hp hh hcd hdvdB).2.1
  have hp_a1b : ¬ p ∣ Int.gcd a1 b := fun hd => hpb (Int.dvd_trans (Int.ofNat_dvd.mpr hd) (Int.gcd_dvd_right _ _))
  have hp_c1d : ¬ p ∣ Int.gcd c1 d := fun hd => hpd (Int.dvd_trans (Int.ofNat_dvd.mpr hd) (Int.gcd_dvd_right _ _))
  have hsatA := adaptedNorm_eq_saturated (p := p) (h := h) (t0 := t0) (d0 := d0) (a := a) (b := b) hp hj
  have hsatB := adaptedNorm_eq_saturated (p := p) (h := h) (t0 := t0) (d0 := d0) (a := c) (b := d) hp hell
  have hFa_ne : Fa ≠ 0 := (hsatA.2.2 hA).1
  have hFc_ne : Fc ≠ 0 := (hsatB.2.2 hB).1
  have hvA : intVal p A = 2 * h + intVal p Fa := (hsatA.2.2 hA).2
  have hvB : intVal p B = 2 * h + intVal p Fc := (hsatB.2.2 hB).2
  have hM : min (intVal p A) (intVal p B) = 2 * h + min (intVal p Fa) (intVal p Fc) := by
    rw [hvA, hvB, nat_min_add_left]
  have hX_fac : X = (p : Int) ^ (2 * h) * σ := by
    have hp_2h : (p : Int) ^ (2 * h) = (p : Int) ^ h * (p : Int) ^ h := by
      rw [← Int.pow_add]; congr 1; omega
    simp only [X, adaptedX, compX, σ]
    rw [hsatA.1, hsatB.1, hp_2h]
    grind
  have hY_fac : Y = (p : Int) ^ h * ρ := by
    simp only [Y, adaptedY, compY, ρ]
    rw [hsatA.1, hsatB.1]
    grind
  have hXY_ne : X ≠ 0 ∨ Y ≠ 0 := adaptedNorm_ne_zero_of_mul_val hA hB
  have hph_val : eVal p ((p : Int) ^ h) = .fin h := by
    have hne : (p : Int) ^ h ≠ 0 := int_pow_ne_zero h (by have := hp.ne_zero; omega)
    rw [eVal_of_ne_zero hne]; congr 1
    simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
  have hp2h_val : eVal p ((p : Int) ^ (2 * h)) = .fin (2 * h) := by
    have hne : (p : Int) ^ (2 * h) ≠ 0 := int_pow_ne_zero (2 * h) (by have := hp.ne_zero; omega)
    rw [eVal_of_ne_zero hne]; congr 1
    simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
  have hEVal : EVal.fin (natVal p (Int.gcd X Y)) =
      EVal.min (EVal.add (.fin (2 * h)) (eVal p σ)) (EVal.add (.fin h) (eVal p ρ)) := by
    rw [eVal_gcd hp.two_le hXY_ne, hX_fac, hY_fac, eVal_mul hp, eVal_mul hp, hp2h_val, hph_val]
  have hg := local_gcd_identity_val ((p : Int) ^ h * t0) ((p : Int) ^ (2 * h) * d0)
    a b c d p hp hab hcd hA hB
  have ht_G0 : natVal p (Int.gcd X Y) =
      EVal.minNat (2 * h + min (intVal p Fa) (intVal p Fc)) (EVal.add (.fin h) (eVal p ρ)) := by
    have h1 := hg.1
    have h2 := hg.2
    change natVal p (Int.gcd X Y) = EVal.minNat (intVal p A) (eVal p Y) at h1
    change natVal p (Int.gcd X Y) = EVal.minNat (intVal p B) (eVal p Y) at h2
    rw [hY_fac, eVal_mul hp, hph_val] at h1 h2
    by_cases hle : intVal p Fa ≤ intVal p Fc
    · have hm : min (intVal p Fa) (intVal p Fc) = intVal p Fa := Nat.min_eq_left hle
      rw [hm, ← hvA, hY_fac]; dsimp only [A] at h1 ⊢; exact h1
    · have hm : min (intVal p Fa) (intVal p Fc) = intVal p Fc := Nat.min_eq_right (Nat.le_of_not_ge hle)
      rw [hm, ← hvB, hY_fac]; dsimp only [B] at h2 ⊢; exact h2
  exact ⟨hFa_ne, hFc_ne, hp_a1b, hp_c1d, hpb, hpd, hX_fac, hY_fac, hM, hEVal, ht_G0⟩

/-! ### C0 §4 Prime-Type Table Rows (Saturated Regime) -/

/-- **C0 §4 Row 1 & Row 3a (`min(a0, b0) = 0`)**:
Covers inert primes (where `a0 = b0 = 0`) and split/ramified cases where at least one
residual norm is a `p`-unit: `M = 2*h`, `t = h + min(h, v_p(ρ))`, and `h ≤ t ≤ 2*h`. -/
theorem C0_saturated_min_zero (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj : depth p h a = h) (hell : depth p h c = h)
    (hmin0 : min (intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b))
                 (intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d)) = 0) :
    let a1 := a / (p : Int) ^ h
    let c1 := c / (p : Int) ^ h
    let ρ := compY t0 a1 b c1 d
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let X := adaptedX p h d0 a b c d
    let Y := adaptedY p h t0 a b c d
    min (intVal p A) (intVal p B) = 2 * h ∧
    natVal p (Int.gcd X Y) = h + EVal.minNat h (eVal p ρ) ∧
    h ≤ natVal p (Int.gcd X Y) ∧ natVal p (Int.gcd X Y) ≤ 2 * h := by
  intro a1 c1 ρ A B X Y
  have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
  have hM : min (intVal p A) (intVal p B) = 2 * h := by
    rw [hsat.2.2.2.2.2.2.2.2.1, hmin0, Nat.add_zero]
  have ht : natVal p (Int.gcd X Y) = h + EVal.minNat h (eVal p ρ) := by
    rw [hsat.2.2.2.2.2.2.2.2.2.2, hmin0, Nat.add_zero]
    cases eVal p ρ with
    | infty => simp [EVal.add]; omega
    | fin vr =>
        simp only [EVal.add_fin, EVal.minNat_fin]
        change Nat.min (2 * h) (h + vr) = h + Nat.min h vr
        rw [show 2 * h = h + h by omega]
        exact nat_min_add_left h h vr
  have hbounds : h ≤ natVal p (Int.gcd X Y) ∧ natVal p (Int.gcd X Y) ≤ 2 * h := by
    rw [ht]
    cases eVal p ρ with
    | infty => simp; omega
    | fin vr =>
        simp only [EVal.minNat_fin]
        have hle : Nat.min h vr ≤ h := Nat.min_le_left _ _
        omega
  exact ⟨hM, ht, hbounds⟩

/-- **C0 §4 Row 3b (Unramified `p ∤ Δ0`, exactly one residual norm valuation positive)**:
forces `p ∤ ρ` and hence `t = h`. -/
theorem C0_saturated_unramified_one_pos (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (_hndisc : ¬ (p : Int) ∣ disc t0 d0)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj : depth p h a = h) (hell : depth p h c = h)
    (hone : (0 < intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b) ∧
             intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d) = 0) ∨
            (intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b) = 0 ∧
             0 < intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d))) :
    let a1 := a / (p : Int) ^ h
    let c1 := c / (p : Int) ^ h
    let ρ := compY t0 a1 b c1 d
    ¬ (p : Int) ∣ ρ ∧
    min (intVal p (adaptedNorm p h t0 d0 a b)) (intVal p (adaptedNorm p h t0 d0 c d)) = 2 * h ∧
    natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d)) = h := by
  intro a1 c1 ρ
  have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm t0 d0 a1 b ≠ 0 := hsat.1
  have hFc_ne : qNorm t0 d0 c1 d ≠ 0 := hsat.2.1
  have hpb : ¬ (p : Int) ∣ b := hsat.2.2.2.2.1
  have hpd : ¬ (p : Int) ∣ d := hsat.2.2.2.2.2.1
  let z0 := a1 * d - b * c1
  have hp_comp : ¬ (p : Int) ∣ compY t0 a1 b c1 d * z0 := by
    rw [complementary_id]
    rcases hone with ⟨hpos, h0⟩ | ⟨h0, hpos⟩
    · have hpFa : (p : Int) ∣ qNorm t0 d0 a1 b := by
        rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hFa_ne]
        exact hpos
      have hnpFc : ¬ (p : Int) ∣ qNorm t0 d0 c1 d :=
        (intVal_eq_zero_iff hp.two_le hFc_ne).mp h0
      intro hdiv
      have h_rhs : (p : Int) ∣ b ^ 2 * qNorm t0 d0 c1 d := by
        have heq : b ^ 2 * qNorm t0 d0 c1 d =
            qNorm t0 d0 a1 b * d ^ 2 - (qNorm t0 d0 a1 b * d ^ 2 - b ^ 2 * qNorm t0 d0 c1 d) := by omega
        rw [heq]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hpFa) hdiv
      rcases hp.dvd_mul_int h_rhs with hpb2 | hpFc
      · exact hpb (hp.dvd_pow_int hpb2)
      · exact hnpFc hpFc
    · have hnpFa : ¬ (p : Int) ∣ qNorm t0 d0 a1 b :=
        (intVal_eq_zero_iff hp.two_le hFa_ne).mp h0
      have hpFc : (p : Int) ∣ qNorm t0 d0 c1 d := by
        rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hFc_ne]
        exact hpos
      intro hdiv
      have h_lhs : (p : Int) ∣ qNorm t0 d0 a1 b * d ^ 2 := by
        have heq : qNorm t0 d0 a1 b * d ^ 2 =
            (qNorm t0 d0 a1 b * d ^ 2 - b ^ 2 * qNorm t0 d0 c1 d) + b ^ 2 * qNorm t0 d0 c1 d := by omega
        rw [heq]
        exact Int.dvd_add hdiv (Int.dvd_mul_of_dvd_right hpFc)
      rcases hp.dvd_mul_int h_lhs with hpFa | hpd2
      · exact hnpFa hpFa
      · exact hpd (hp.dvd_pow_int hpd2)
  have hnp_ρ : ¬ (p : Int) ∣ ρ := fun hdiv => hp_comp (Int.dvd_mul_of_dvd_left hdiv)
  have hmin0 : min (intVal p (qNorm t0 d0 a1 b)) (intVal p (qNorm t0 d0 c1 d)) = 0 := by
    rcases hone with ⟨_, h0⟩ | ⟨h0, _⟩
    · rw [h0]; exact Nat.min_zero _
    · rw [h0]; exact Nat.zero_min _
  have hm0 := C0_saturated_min_zero p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell hmin0
  have heρ : eVal p ρ = .fin 0 := (eVal_eq_fin_zero_iff hp.two_le).mpr hnp_ρ
  refine ⟨hnp_ρ, hm0.1, ?_⟩
  rw [hm0.2.1, heρ, EVal.minNat_fin]
  simp

/-- **C0 §4 Row 2 (Ramified `p ∣ Δ0` in locally maximal `(t0, d0)` — covers wild `p = 2`)**:
Residual valuations `a0, b0 ≤ 1`. If `a0 = 0 ∨ b0 = 0`, `M = 2*h, h ≤ t ≤ 2*h`.
If `a0 = 1 ∧ b0 = 1`, `M = 2*h + 1`, `p ∣ ρ`, `t = h + min(h + 1, v_p(ρ))`, `h + 1 ≤ t ≤ 2*h + 1`. -/
theorem C0_saturated_ramified (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hmax : LocallyMaximalAt t0 d0 p) (hdisc : (p : Int) ∣ disc t0 d0)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj : depth p h a = h) (hell : depth p h c = h) :
    let a1 := a / (p : Int) ^ h
    let c1 := c / (p : Int) ^ h
    let a0 := intVal p (qNorm t0 d0 a1 b)
    let b0 := intVal p (qNorm t0 d0 c1 d)
    let ρ := compY t0 a1 b c1 d
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let t := natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d))
    a0 ≤ 1 ∧ b0 ≤ 1 ∧
    ((a0 = 0 ∨ b0 = 0) ∧ min (intVal p A) (intVal p B) = 2 * h ∧
       t = h + EVal.minNat h (eVal p ρ) ∧ h ≤ t ∧ t ≤ 2 * h ∨
     a0 = 1 ∧ b0 = 1 ∧ min (intVal p A) (intVal p B) = 2 * h + 1 ∧
       (p : Int) ∣ ρ ∧ t = h + EVal.minNat (h + 1) (eVal p ρ) ∧ h + 1 ≤ t ∧ t ≤ 2 * h + 1) := by
  intro a1 c1 a0 b0 ρ A B t
  have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm t0 d0 a1 b ≠ 0 := hsat.1
  have hFc_ne : qNorm t0 d0 c1 d ≠ 0 := hsat.2.1
  have hp_a1b : ¬ p ∣ Int.gcd a1 b := hsat.2.2.1
  have hp_c1d : ¬ p ∣ Int.gcd c1 d := hsat.2.2.2.1
  have hpb : ¬ (p : Int) ∣ b := hsat.2.2.2.2.1
  have hpd : ¬ (p : Int) ∣ d := hsat.2.2.2.2.2.1
  have ha0_le : a0 ≤ 1 := by
    apply Classical.byContradiction
    intro hgt
    have hge2 : 2 ≤ a0 := by omega
    have hsq : (p : Int) ^ 2 ∣ qNorm t0 d0 a1 b := (int_pow_dvd_iff_le_intVal hp.two_le hFa_ne).mpr hge2
    exact not_sq_dvd_norm_of_locallyMaximal hp hmax hp_a1b hdisc hsq
  have hb0_le : b0 ≤ 1 := by
    apply Classical.byContradiction
    intro hgt
    have hge2 : 2 ≤ b0 := by omega
    have hsq : (p : Int) ^ 2 ∣ qNorm t0 d0 c1 d := (int_pow_dvd_iff_le_intVal hp.two_le hFc_ne).mpr hge2
    exact not_sq_dvd_norm_of_locallyMaximal hp hmax hp_c1d hdisc hsq
  refine ⟨ha0_le, hb0_le, ?_⟩
  by_cases hz : a0 = 0 ∨ b0 = 0
  · left
    have hmin0 : min a0 b0 = 0 := by rcases hz with h0 | h0 <;> simp [h0]
    have hm0 := C0_saturated_min_zero p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell hmin0
    exact ⟨hz, hm0⟩
  · right
    have ha0_1 : a0 = 1 := by omega
    have hb0_1 : b0 = 1 := by omega
    have hM : min (intVal p A) (intVal p B) = 2 * h + 1 := by
      dsimp only [A, B, a0, b0, a1, c1] at ha0_1 hb0_1 ⊢
      rw [hsat.2.2.2.2.2.2.2.2.1, ha0_1, hb0_1, Nat.min_self]
    have hpFa : (p : Int) ∣ qNorm t0 d0 a1 b := by
      rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hFa_ne]
      omega
    have hpFc : (p : Int) ∣ qNorm t0 d0 c1 d := by
      rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hFc_ne]
      omega
    have hpρ : (p : Int) ∣ ρ := by
      by_cases hp2 : p = 2
      · subst hp2
        have h2t0 : (2 : Int) ∣ t0 := by
          have ht2 : (2 : Int) ∣ t0 ^ 2 := by
            have heq : t0 ^ 2 = disc t0 d0 + 4 * d0 := by simp [disc]
            rw [heq]; exact Int.dvd_add hdisc (Int.dvd_mul_of_dvd_left (by decide : (2 : Int) ∣ 4))
          exact isPrime_two.dvd_pow_int ht2
        exact wild_two_dvd_compY t0 d0 a1 b c1 d h2t0 hpb hpd hpFa hpFc
      · have hp_not_2 : ¬ (p : Int) ∣ 2 := hp.not_dvd_two_of_ne_two hp2
        have hpa : (p : Int) ∣ 2 * a1 + t0 * b := by
          have hsq : (p : Int) ∣ (2 * a1 + t0 * b) ^ 2 := by
            rw [disc_identity t0 d0 a1 b]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_right hpFa) (Int.dvd_mul_of_dvd_left hdisc)
          exact hp.dvd_pow_int hsq
        have hpc : (p : Int) ∣ 2 * c1 + t0 * d := by
          have hsq : (p : Int) ∣ (2 * c1 + t0 * d) ^ 2 := by
            rw [disc_identity t0 d0 c1 d]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_right hpFc) (Int.dvd_mul_of_dvd_left hdisc)
          exact hp.dvd_pow_int hsq
        have h2ρ : (p : Int) ∣ 2 * ρ := by
          have hid : 2 * ρ = d * (2 * a1 + t0 * b) + b * (2 * c1 + t0 * d) := by
            simp only [ρ, compY]; grind
          rw [hid]
          exact Int.dvd_add (Int.dvd_mul_of_dvd_right hpa) (Int.dvd_mul_of_dvd_right hpc)
        rcases hp.dvd_mul_int h2ρ with h2 | hρ'
        · exact False.elim (hp_not_2 h2)
        · exact hρ'
    have hge1 : EVal.le (.fin 1) (eVal p ρ) :=
      (eVal_ge_fin_iff_pow_dvd hp.two_le).mpr (by rw [Int.pow_one]; exact hpρ)
    have ht_eq : t = h + EVal.minNat (h + 1) (eVal p ρ) := by
      dsimp only [t, a0, b0, a1, c1] at ha0_1 hb0_1 ⊢
      rw [hsat.2.2.2.2.2.2.2.2.2.2, ha0_1, hb0_1, Nat.min_self]
      cases hρ0 : eVal p ρ with
      | infty => simp [EVal.add]; omega
      | fin vr =>
          simp only [EVal.add_fin, EVal.minNat_fin]
          change Nat.min (2 * h + 1) (h + vr) = h + Nat.min (h + 1) vr
          rw [show 2 * h + 1 = h + (h + 1) by omega]
          exact nat_min_add_left h (h + 1) vr
    have ht_bounds : h + 1 ≤ t ∧ t ≤ 2 * h + 1 := by
      rw [ht_eq]
      cases hρ0 : eVal p ρ with
      | infty => simp; omega
      | fin vr =>
          rw [hρ0, EVal.le_fin_fin] at hge1
          simp only [EVal.minNat_fin, nat_min_eq_if]
          split <;> omega
    exact ⟨ha0_1, hb0_1, hM, hpρ, ht_eq, ht_bounds⟩

/-- **C0 §4 Row 4 (Unramified `p ∤ Δ0`, both residual valuations positive, same orientation `p ∣ z0`)**:
`¬ p ∣ ρ`, hence `t = h`. -/
theorem C0_saturated_split_same (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h) (hndisc : ¬ (p : Int) ∣ disc t0 d0)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj : depth p h a = h) (hell : depth p h c = h)
    (ha0 : 0 < intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b))
    (_hb0 : 0 < intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d))
    (hsame : (p : Int) ∣ (a / (p : Int) ^ h) * d - b * (c / (p : Int) ^ h)) :
    let a1 := a / (p : Int) ^ h
    let c1 := c / (p : Int) ^ h
    let ρ := compY t0 a1 b c1 d
    ¬ (p : Int) ∣ ρ ∧
    natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d)) = h := by
  intro a1 c1 ρ
  have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm t0 d0 a1 b ≠ 0 := hsat.1
  have hpb : ¬ (p : Int) ∣ b := hsat.2.2.2.2.1
  have hpd : ¬ (p : Int) ∣ d := hsat.2.2.2.2.2.1
  have hpFa : (p : Int) ∣ qNorm t0 d0 a1 b := by
    rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hFa_ne]
    exact ha0
  have hplin : ¬ (p : Int) ∣ 2 * a1 + t0 * b := by
    intro hdiv
    have hsq : (p : Int) ∣ (2 * a1 + t0 * b) ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_mul_of_dvd_left hdiv
    rw [disc_identity t0 d0 a1 b] at hsq
    have hDb2 : (p : Int) ∣ disc t0 d0 * b ^ 2 := by
      have heq : disc t0 d0 * b ^ 2 = (4 * qNorm t0 d0 a1 b + disc t0 d0 * b ^ 2) - 4 * qNorm t0 d0 a1 b := by
        omega
      rw [heq]; exact Int.dvd_sub hsq (Int.dvd_mul_of_dvd_right hpFa)
    rcases hp.dvd_mul_int hDb2 with hpd' | hpb2
    · exact hndisc hpd'
    · exact hpb (hp.dvd_pow_int hpb2)
  have hnpρ : ¬ (p : Int) ∣ ρ := by
    intro hdiv
    have hsum : (p : Int) ∣ ρ + (a1 * d - b * c1) := Int.dvd_add hdiv hsame
    rw [sum_compY_complementary] at hsum
    rcases hp.dvd_mul_int hsum with hpd' | hplin'
    · exact hpd hpd'
    · exact hplin hplin'
  have heρ : eVal p ρ = .fin 0 := (eVal_eq_fin_zero_iff hp.two_le).mpr hnpρ
  refine ⟨hnpρ, ?_⟩
  rw [hsat.2.2.2.2.2.2.2.2.2.2, heρ, EVal.add_fin, Nat.add_zero, EVal.minNat_fin]
  exact Nat.min_eq_right (by omega)

/-- **C0 §4 Row 5 (Split opposite orientation, `a0 ≠ b0`)**:
`v_p(ρ) = min(a0, b0)` and `t = h + min(a0, b0) = M - h`. -/
theorem C0_saturated_split_opp_uneq (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj : depth p h a = h) (hell : depth p h c = h)
    (_ha0 : 0 < intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b))
    (_hb0 : 0 < intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d))
    (hopp : ¬ (p : Int) ∣ (a / (p : Int) ^ h) * d - b * (c / (p : Int) ^ h))
    (huneq : intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b) ≠
             intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d)) :
    let a1 := a / (p : Int) ^ h
    let c1 := c / (p : Int) ^ h
    let a0 := intVal p (qNorm t0 d0 a1 b)
    let b0 := intVal p (qNorm t0 d0 c1 d)
    let ρ := compY t0 a1 b c1 d
    let M := min (intVal p (adaptedNorm p h t0 d0 a b)) (intVal p (adaptedNorm p h t0 d0 c d))
    ρ ≠ 0 ∧ intVal p ρ = min a0 b0 ∧
    natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d)) = h + min a0 b0 ∧
    natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d)) = M - h := by
  intro a1 c1 a0 b0 ρ M
  have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm t0 d0 a1 b ≠ 0 := hsat.1
  have hFc_ne : qNorm t0 d0 c1 d ≠ 0 := hsat.2.1
  have hpb : ¬ (p : Int) ∣ b := hsat.2.2.2.2.1
  have hpd : ¬ (p : Int) ∣ d := hsat.2.2.2.2.2.1
  have hb_ne : b ≠ 0 := fun h0 => hpb (by rw [h0]; exact Int.dvd_zero _)
  have hd_ne : d ≠ 0 := fun h0 => hpd (by rw [h0]; exact Int.dvd_zero _)
  have hz_ne : a1 * d - b * c1 ≠ 0 := fun h0 => hopp (by rw [h0]; exact Int.dvd_zero _)
  have hval_d : intVal p (d ^ 2) = 0 := by
    rw [intVal_pow hp hd_ne, (intVal_eq_zero_iff hp.two_le hd_ne).mpr hpd, Nat.mul_zero]
  have hval_b : intVal p (b ^ 2) = 0 := by
    rw [intVal_pow hp hb_ne, (intVal_eq_zero_iff hp.two_le hb_ne).mpr hpb, Nat.mul_zero]
  have hval_z : intVal p (a1 * d - b * c1) = 0 :=
    (intVal_eq_zero_iff hp.two_le hz_ne).mpr hopp
  have hFa_d2_ne : qNorm t0 d0 a1 b * d ^ 2 ≠ 0 :=
    Int.mul_ne_zero hFa_ne (int_pow_ne_zero 2 hd_ne)
  have hb2_Fc_ne : b ^ 2 * qNorm t0 d0 c1 d ≠ 0 :=
    Int.mul_ne_zero (int_pow_ne_zero 2 hb_ne) hFc_ne
  have hv_left : intVal p (qNorm t0 d0 a1 b * d ^ 2) = a0 := by
    rw [intVal_mul hp hFa_ne (int_pow_ne_zero 2 hd_ne), hval_d, Nat.add_zero]
  have hv_right : intVal p (b ^ 2 * qNorm t0 d0 c1 d) = b0 := by
    rw [intVal_mul hp (int_pow_ne_zero 2 hb_ne) hFc_ne, hval_b, Nat.zero_add]
  have hcomp := complementary_id t0 d0 a1 b c1 d
  change ρ * (a1 * d - b * c1) = qNorm t0 d0 a1 b * d ^ 2 - b ^ 2 * qNorm t0 d0 c1 d at hcomp
  have hdiff : ρ * (a1 * d - b * c1) ≠ 0 ∧
      intVal p (ρ * (a1 * d - b * c1)) = min a0 b0 := by
    by_cases hlt : a0 < b0
    · have hult : EVal.lt (eVal p (qNorm t0 d0 a1 b * d ^ 2)) (eVal p (b ^ 2 * qNorm t0 d0 c1 d)) := by
        rw [eVal_of_ne_zero hFa_d2_ne, eVal_of_ne_zero hb2_Fc_ne, hv_left, hv_right]
        exact hlt
      have hs := eVal_sub_eq_left_of_lt hp.two_le hFa_d2_ne hult
      rw [← hcomp] at hs
      refine ⟨hs.1, ?_⟩
      have he := hs.2
      rw [eVal_of_ne_zero hs.1, eVal_of_ne_zero hFa_d2_ne, hv_left] at he
      have hmin_eq : min a0 b0 = a0 := Nat.min_eq_left (Nat.le_of_lt hlt)
      rw [hmin_eq]
      exact EVal.fin.inj he
    · have hgt : b0 < a0 := by
        have hne_ab : a0 ≠ b0 := huneq
        omega
      have hult : EVal.lt (eVal p (b ^ 2 * qNorm t0 d0 c1 d)) (eVal p (qNorm t0 d0 a1 b * d ^ 2)) := by
        rw [eVal_of_ne_zero hFa_d2_ne, eVal_of_ne_zero hb2_Fc_ne, hv_left, hv_right]
        exact hgt
      have hs := eVal_sub_eq_left_of_lt hp.two_le hb2_Fc_ne hult
      have hneg_eq : b ^ 2 * qNorm t0 d0 c1 d - qNorm t0 d0 a1 b * d ^ 2 = -(ρ * (a1 * d - b * c1)) := by
        rw [hcomp]; omega
      rw [hneg_eq] at hs
      have hne' : ρ * (a1 * d - b * c1) ≠ 0 := fun h0 => hs.1 (by rw [h0, Int.neg_zero])
      refine ⟨hne', ?_⟩
      have he := hs.2
      rw [eVal_of_ne_zero hs.1, eVal_of_ne_zero hb2_Fc_ne, intVal_neg, hv_right] at he
      have hmin_eq : min a0 b0 = b0 := Nat.min_eq_right (Nat.le_of_lt hgt)
      rw [hmin_eq]
      exact EVal.fin.inj he
  have hρ_ne : ρ ≠ 0 := fun h0 => hdiff.1 (by rw [h0, Int.zero_mul])
  have hρ_val : intVal p ρ = min a0 b0 := by
    have hv := intVal_mul hp hρ_ne hz_ne
    rw [hval_z, Nat.add_zero] at hv
    rw [← hv]
    exact hdiff.2
  have heρ : eVal p ρ = .fin (min a0 b0) := by
    rw [eVal_of_ne_zero hρ_ne, hρ_val]
  have ht_eq : natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d)) = h + min a0 b0 := by
    rw [hsat.2.2.2.2.2.2.2.2.2.2, heρ, EVal.add_fin, EVal.minNat_fin]
    change Nat.min (2 * h + min a0 b0) (h + min a0 b0) = h + min a0 b0
    exact Nat.min_eq_right (by omega)
  have hM_eq : M = 2 * h + min a0 b0 := hsat.2.2.2.2.2.2.2.2.1
  refine ⟨hρ_ne, hρ_val, ht_eq, ?_⟩
  rw [ht_eq, hM_eq]; omega

/-- **C0 §4 Row 6 (Split opposite orientation, `a0 = b0 = L > 0`)**:
`eVal p ρ ≥ .fin L`, `M - h ≤ t ≤ M`, and `t = h + L + EVal.minNat h (EVal.subFin L (eVal p ρ))`. -/
theorem C0_saturated_split_opp_eq (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0)
    (hdvdA : (p : Int) ∣ adaptedNorm p h t0 d0 a b)
    (hdvdB : (p : Int) ∣ adaptedNorm p h t0 d0 c d)
    (hj : depth p h a = h) (hell : depth p h c = h)
    (_ha0 : 0 < intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b))
    (_hb0 : 0 < intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d))
    (hopp : ¬ (p : Int) ∣ (a / (p : Int) ^ h) * d - b * (c / (p : Int) ^ h))
    (heq : intVal p (qNorm t0 d0 (a / (p : Int) ^ h) b) =
           intVal p (qNorm t0 d0 (c / (p : Int) ^ h) d)) :
    let a1 := a / (p : Int) ^ h
    let c1 := c / (p : Int) ^ h
    let L := intVal p (qNorm t0 d0 a1 b)
    let ρ := compY t0 a1 b c1 d
    let M := min (intVal p (adaptedNorm p h t0 d0 a b)) (intVal p (adaptedNorm p h t0 d0 c d))
    let t := natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d))
    M = 2 * h + L ∧
    EVal.le (.fin L) (eVal p ρ) ∧
    t = h + L + EVal.minNat h (EVal.subFin L (eVal p ρ)) ∧
    M - h ≤ t ∧ t ≤ M := by
  intro a1 c1 L ρ M t
  have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm t0 d0 a1 b ≠ 0 := hsat.1
  have hFc_ne : qNorm t0 d0 c1 d ≠ 0 := hsat.2.1
  have hM : M = 2 * h + L := by
    dsimp only [M, L]
    rw [hsat.2.2.2.2.2.2.2.2.1]
    dsimp only [a1, c1] at heq ⊢
    rw [← heq, Nat.min_self]
  have hpL_Fa : (p : Int) ^ L ∣ qNorm t0 d0 a1 b :=
    (int_pow_dvd_iff_le_intVal hp.two_le hFa_ne).mpr (Nat.le_refl L)
  have hpL_Fc : (p : Int) ^ L ∣ qNorm t0 d0 c1 d :=
    (int_pow_dvd_iff_le_intVal hp.two_le hFc_ne).mpr (by rw [← heq]; exact Nat.le_refl L)
  have hpL_prod : (p : Int) ^ L ∣ ρ * (a1 * d - b * c1) := by
    rw [complementary_id]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hpL_Fa) (Int.dvd_mul_of_dvd_right hpL_Fc)
  have hz_nat : ¬ p ∣ (a1 * d - b * c1).natAbs := fun hdiv => hopp (Int.ofNat_dvd_left.mpr hdiv)
  have hcop : Nat.Coprime (p ^ L) (a1 * d - b * c1).natAbs :=
    (hp.coprime_iff_not_dvd.mpr hz_nat).pow_left L
  have hpL_ρ : (p : Int) ^ L ∣ ρ := by
    have hprod_nat : p ^ L ∣ ρ.natAbs * (a1 * d - b * c1).natAbs := by
      rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left, Int.natCast_pow]; exact hpL_prod
    rw [← Int.natCast_pow, Int.ofNat_dvd_left]
    exact hcop.dvd_of_dvd_mul_right hprod_nat
  have hgeL : EVal.le (.fin L) (eVal p ρ) := (eVal_ge_fin_iff_pow_dvd hp.two_le).mpr hpL_ρ
  have ht_eq : t = h + L + EVal.minNat h (EVal.subFin L (eVal p ρ)) := by
    dsimp only [t]
    rw [hsat.2.2.2.2.2.2.2.2.2.2]
    dsimp only [a1, c1, L] at heq ⊢
    rw [← heq, Nat.min_self]
    cases hρ0 : eVal p ρ with
    | infty =>
        simp only [EVal.add, EVal.subFin, EVal.minNat_infty]
        omega
    | fin vr =>
        rw [hρ0, EVal.le_fin_fin] at hgeL
        simp only [EVal.add_fin, EVal.subFin, EVal.minNat_fin]
        change Nat.min (2 * h + L) (h + vr) = h + L + Nat.min h (vr - L)
        rw [show 2 * h + L = (h + L) + h by omega,
            show h + vr = (h + L) + (vr - L) by omega]
        exact nat_min_add_left (h + L) h (vr - L)
  have ht_bounds : M - h ≤ t ∧ t ≤ M := by
    rw [hM, ht_eq]
    cases hρ0 : eVal p ρ with
    | infty =>
        simp only [EVal.subFin, EVal.minNat_infty]; omega
    | fin vr =>
        simp only [EVal.subFin, EVal.minNat_fin]
        have hle : Nat.min h (vr - L) ≤ h := Nat.min_le_left _ _
        omega
  exact ⟨hM, hgeL, ht_eq, ht_bounds⟩

/-- **C0 Split-2 Remark**: when `p = 2` splits in `S` (`t0` odd, `d0` even, so `Δ0 ≡ 1 mod 8`),
every `S`-primitive element `a1 + b τ` with odd `b` has even residual norm (`1 ≤ intVal 2 Fa`). -/
theorem C0_split_two_positive_residual (t0 d0 a1 b : Int)
    (ht0 : ¬ (2 : Int) ∣ t0) (hd0 : (2 : Int) ∣ d0) (hb : ¬ (2 : Int) ∣ b) :
    (2 : Int) ∣ qNorm t0 d0 a1 b := by
  rcases int_odd_of_not_two_dvd ht0 with ⟨kt, ht0_e⟩
  rcases int_odd_of_not_two_dvd hb with ⟨kb, hb_e⟩
  rcases hd0 with ⟨kd, hd0_e⟩
  rcases int_even_or_odd a1 with ⟨ka, ha_e⟩ | ⟨ka, ha_e⟩
  · refine ⟨2 * ka ^ 2 + (2 * kt + 1) * ka * (2 * kb + 1) + kd * (2 * kb + 1) ^ 2, ?_⟩
    simp only [qNorm]; rw [ht0_e, hb_e, hd0_e, ha_e]; grind
  · refine ⟨2 * ka ^ 2 + 2 * ka + kt * (2 * ka + 1) * (2 * kb + 1) +
      (2 * ka * kb + ka + kb + 1) + kd * (2 * kb + 1) ^ 2, ?_⟩
    simp only [qNorm]; rw [ht0_e, hb_e, hd0_e, ha_e]; grind

/-- **C0 Exhaustive Classification**:
Every locally primitive nonzero-norm pair at conductor depth `h ≥ 1` (for any prime `p`,
including wild `p = 2`) falls into one of the exact explicitly characterized regimes above. -/
theorem C0_exhaustive (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hmax : LocallyMaximalAt t0 d0 p)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0) :
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let M := min (intVal p A) (intVal p B)
    let t := natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d))
    (t = 0 ∧ M = 0) ∨
    (depth p h a ≠ depth p h c ∧ t = min (depth p h a) (depth p h c) ∧ M = 2 * min (depth p h a) (depth p h c)) ∨
    (depth p h a = depth p h c ∧ depth p h a < h ∧ M = 2 * depth p h a ∧ depth p h a ≤ t ∧ t ≤ 2 * depth p h a) ∨
    (depth p h a = h ∧ depth p h c = h ∧ (t ≤ M ∧ (M - t ≤ h ∨ t ≤ h))) := by
  intro A B M t
  by_cases hunit : ¬ (p : Int) ∣ A ∨ ¬ (p : Int) ∣ B
  · left
    exact C0_unit_norm p h t0 d0 a b c d hp hab hcd hA hB hunit
  · have hdvdA : (p : Int) ∣ A := Classical.byContradiction (fun h => hunit (Or.inl h))
    have hdvdB : (p : Int) ∣ B := Classical.byContradiction (fun h => hunit (Or.inr h))
    by_cases hne : depth p h a ≠ depth p h c
    · right; left
      exact ⟨hne, C0_unequal_depths p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hne⟩
    · have heq : depth p h a = depth p h c := Classical.byContradiction hne
      by_cases hlt : depth p h a < h
      · right; right; left
        have hsh := C0_equal_shallow p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB heq hlt
        exact ⟨heq, hlt, hsh.2.1, hsh.2.2.2.2⟩
      · right; right; right
        have hle_a : depth p h a ≤ h := depth_le_h p h a
        have hj : depth p h a = h := by omega
        have hell : depth p h c = h := by rw [← heq]; exact hj
        refine ⟨hj, hell, ?_⟩
        let a1 := a / (p : Int) ^ h
        let c1 := c / (p : Int) ^ h
        let a0 := intVal p (qNorm t0 d0 a1 b)
        let b0 := intVal p (qNorm t0 d0 c1 d)
        by_cases hmin0 : min a0 b0 = 0
        · have hm0 := C0_saturated_min_zero p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell hmin0
          have hM_eq : M = 2 * h := hm0.1
          have ht_le : t ≤ M := by rw [hM_eq]; exact hm0.2.2.2
          have ht_ge : h ≤ t := hm0.2.2.1
          exact ⟨ht_le, Or.inl (by rw [hM_eq]; omega)⟩
        · have ha0_pos : 0 < a0 := by
            by_cases h0 : a0 = 0
            · exfalso; apply hmin0; rw [h0, Nat.zero_min]
            · exact Nat.pos_of_ne_zero h0
          have hb0_pos : 0 < b0 := by
            by_cases h0 : b0 = 0
            · exfalso; apply hmin0; rw [h0, Nat.min_zero]
            · exact Nat.pos_of_ne_zero h0
          by_cases hdisc : (p : Int) ∣ disc t0 d0
          · have hram := C0_saturated_ramified p h t0 d0 a b c d hp hh hmax hdisc hab hcd hA hB hdvdA hdvdB hj hell
            rcases hram.2.2 with ⟨hz0, _⟩ | ⟨ha1', hb1', hM_eq, _, _, hlow, hhigh⟩
            · exfalso
              change (a0 = 0 ∨ b0 = 0) at hz0
              rcases hz0 with h0 | h0
              · exact Nat.ne_of_gt ha0_pos h0
              · exact Nat.ne_of_gt hb0_pos h0
            · have hM_eq' : M = 2 * h + 1 := hM_eq
              have ht_le : t ≤ M := by rw [hM_eq']; exact hhigh
              have hgap : M - t ≤ h := by rw [hM_eq']; omega
              exact ⟨ht_le, Or.inl hgap⟩
          · by_cases hsame : (p : Int) ∣ a1 * d - b * c1
            · have hsm := C0_saturated_split_same p h t0 d0 a b c d hp hh hdisc hab hcd hA hB hdvdA hdvdB hj hell ha0_pos hb0_pos hsame
              have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
              have hM_ge : 2 * h ≤ M := by
                dsimp only [M, A, B]
                rw [hsat.2.2.2.2.2.2.2.2.1]; omega
              have ht_eq : t = h := hsm.2
              have ht_le : t ≤ M := by omega
              exact ⟨ht_le, Or.inr (by omega)⟩
            · by_cases huneq : a0 ≠ b0
              · have hop := C0_saturated_split_opp_uneq p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell ha0_pos hb0_pos hsame huneq
                have hsat := C0_saturated p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell
                have hM_eq : M = 2 * h + min a0 b0 := hsat.2.2.2.2.2.2.2.2.1
                have ht_eq : t = h + min a0 b0 := hop.2.2.1
                have ht_le : t ≤ M := by rw [ht_eq, hM_eq]; omega
                have hgap : M - t ≤ h := by rw [ht_eq, hM_eq]; omega
                exact ⟨ht_le, Or.inl hgap⟩
              · have heq_ab : a0 = b0 := Classical.byContradiction huneq
                have hop := C0_saturated_split_opp_eq p h t0 d0 a b c d hp hh hab hcd hA hB hdvdA hdvdB hj hell ha0_pos hb0_pos hsame heq_ab
                have ht_ge : M - h ≤ t := hop.2.2.2.1
                have ht_le : t ≤ M := hop.2.2.2.2
                exact ⟨ht_le, Or.inl (by omega)⟩

end QuadraticPowerContent
