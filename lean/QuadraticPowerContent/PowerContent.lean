import QuadraticPowerContent.LocalValuation

/-!
# General Power Content Identities (P3-G, P3-IFF, P4-IFF)

Formalizes:
* `P3-G` (`general_power_content`): under `k ≥ 2`, primitive signed `k`-th-power norms,
  and `Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1`, `Int.gcd x y = (Int.gcd y (gcd m n))^k`.
* `P3-IFF` (`power_content_iff`): exact pair-specific necessary and sufficient condition for P3.
* `P4-IFF` (`isPow_content_iff`): exact pair-specific necessary and sufficient condition for
  `Int.gcd x y` to be a perfect `k`-th power.
-/

namespace QuadraticPowerContent

/-- Natural-number valuation helper: if every `p^e ∣ Q` satisfies `p ∤ Y ∨ p^(k*e) ∣ Y`,
then `Nat.gcd Y (Q^k) = (Nat.gcd Y Q)^k`. -/
theorem nat_gcd_pow_eq_pow_gcd_of_all_or_nothing (Y Q k : Nat)
    (hk : 1 ≤ k) (hQ : Q ≠ 0)
    (hlocal : ∀ p e : Nat, IsPrime p → 1 ≤ e → p ^ e ∣ Q → ¬ p ∣ Y ∨ p ^ (k * e) ∣ Y) :
    Nat.gcd Y (Q ^ k) = (Nat.gcd Y Q) ^ k := by
  by_cases hY : Y = 0
  · subst hY; simp
  have hQk : Q ^ k ≠ 0 := nat_pow_ne_zero k hQ
  have hL : Nat.gcd Y (Q ^ k) ≠ 0 := by
    intro h0; exact hY (Nat.gcd_eq_zero_iff.mp h0).1
  have hR : (Nat.gcd Y Q) ^ k ≠ 0 := by
    apply nat_pow_ne_zero
    intro h0; exact hY (Nat.gcd_eq_zero_iff.mp h0).1
  have hg : Nat.gcd Y Q ≠ 0 := by
    intro h0; exact hY (Nat.gcd_eq_zero_iff.mp h0).1
  apply eq_of_natVal_eq hL hR
  intro p hp
  rw [natVal_gcd hp.two_le hY hQk, natVal_pow hp hQ,
      natVal_pow hp hg, natVal_gcd hp.two_le hY hQ]
  by_cases he : natVal p Q = 0
  · simp [he]
  · have he_pos : 1 ≤ natVal p Q := Nat.pos_of_ne_zero he
    have hpow : p ^ natVal p Q ∣ Q := pow_natVal_dvd
    rcases hlocal p (natVal p Q) hp he_pos hpow with hnot | hdiv
    · have hy0 : natVal p Y = 0 := natVal_of_not_dvd hY hnot
      simp [hy0]
    · have hle : k * natVal p Q ≤ natVal p Y := (pow_dvd_iff_le_natVal hp.two_le hY).mp hdiv
      have hle_s : natVal p Q ≤ natVal p Y := by
        have h1 : 1 * natVal p Q ≤ k * natVal p Q := Nat.mul_le_mul_right _ hk
        omega
      rw [Nat.min_eq_right hle, Nat.min_eq_right hle_s]

/-- **P3-G (General Power Content Identity)**:
For `k ≥ 2`, `m, n > 0`, primitive inputs with signed `k`-th-power norms `|A| = m^k`, `|B| = n^k`,
and `Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1`, `Int.gcd x y = (Int.gcd y (Nat.gcd m n : Int)) ^ k`. -/
theorem general_power_content (T D a b c d : Int) (k m n : Nat)
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ k)
    (hB : (qNorm T D c d).natAbs = n ^ k)
    (hcop : Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1) :
    let x := compX D a b c d
    let y := compY T a b c d
    Int.gcd x y = (Int.gcd y (Nat.gcd m n : Int)) ^ k := by
  intro x y
  rw [power_gcd_identity T D a b c d k m n (by omega) hm hn hab hcd hA hB]
  let Q := Nat.gcd m n
  have hQ : Q ≠ 0 := by
    intro h0; exact Nat.ne_of_gt hm (Nat.gcd_eq_zero_iff.mp h0).1
  have hlocal : ∀ p e : Nat, IsPrime p → 1 ≤ e → p ^ e ∣ Q →
      ¬ p ∣ y.natAbs ∨ p ^ (k * e) ∣ y.natAbs := by
    intro p e hp he hpe
    have hnot_disc : ¬ (p : Int) ∣ disc T D := by
      intro hpd
      have hp_pow : p ∣ p ^ e := by
        rw [show e = (e - 1) + 1 by omega, Nat.pow_succ]
        exact Nat.dvd_mul_left _ _
      have hp_Q : p ∣ Q := Nat.dvd_trans hp_pow hpe
      have hp_D : p ∣ (disc T D).natAbs := Int.ofNat_dvd_left.mp hpd
      have hp_1 : p ∣ Nat.gcd Q (disc T D).natAbs := Nat.dvd_gcd hp_Q hp_D
      rw [hcop] at hp_1
      exact hp.ne_one (Nat.dvd_one.mp hp_1)
    have hpeInt : (p : Int) ^ e ∣ (Q : Int) := by
      rw [← Int.natCast_pow, Int.ofNat_dvd]; exact hpe
    rcases local_all_or_nothing T D a b c d k p e m n hk he hm hn hp hab hcd hnot_disc hA hB hpeInt with
      hnot | hdiv
    · left; intro hy; exact hnot (Int.ofNat_dvd_left.mpr hy)
    · right; rw [← Int.natCast_pow, Int.ofNat_dvd_left] at hdiv; exact hdiv
  have hnat := nat_gcd_pow_eq_pow_gcd_of_all_or_nothing y.natAbs Q k (by omega) hQ hlocal
  have hL : Int.gcd y ((Q : Int) ^ k) = Nat.gcd y.natAbs (Q ^ k) := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  have hR : (Int.gcd y (Q : Int)) ^ k = (Nat.gcd y.natAbs Q) ^ k := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  rw [hL, hR]
  exact hnat

/-- **P3-IFF (Pair-specific characterization of P3)**:
Under `P1` with `k ≥ 2`, `Int.gcd x y = (Int.gcd y q)^k` holds iff for every prime `p ∣ q`,
either `p ∤ y` (`eVal p y = .fin 0`) or `eVal p y ≥ .fin (k * natVal p q)`. -/
theorem power_content_iff (T D a b c d : Int) (k m n : Nat)
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ k)
    (hB : (qNorm T D c d).natAbs = n ^ k) :
    let q := Nat.gcd m n
    let x := compX D a b c d
    let y := compY T a b c d
    Int.gcd x y = (Int.gcd y (q : Int)) ^ k ↔
      ∀ p : Nat, IsPrime p → p ∣ q →
        (eVal p y = .fin 0 ∨ EVal.le (.fin (k * natVal p q)) (eVal p y)) := by
  intro q x y
  rw [power_gcd_identity T D a b c d k m n (by omega) hm hn hab hcd hA hB]
  have hq : q ≠ 0 := by
    intro h0; exact Nat.ne_of_gt hm (Nat.gcd_eq_zero_iff.mp h0).1
  have hL_eq : Int.gcd y ((q : Int) ^ k) = Nat.gcd y.natAbs (q ^ k) := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  have hR_eq : (Int.gcd y (q : Int)) ^ k = (Nat.gcd y.natAbs q) ^ k := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  rw [hL_eq, hR_eq]
  by_cases hy0 : y = 0
  · rw [hy0]
    simp [eVal_zero]
  · have hy_abs : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
    have hqk : q ^ k ≠ 0 := nat_pow_ne_zero k hq
    have hLg : Nat.gcd y.natAbs (q ^ k) ≠ 0 := by
      intro h0; exact hy_abs (Nat.gcd_eq_zero_iff.mp h0).1
    have hRg : (Nat.gcd y.natAbs q) ^ k ≠ 0 := by
      apply nat_pow_ne_zero
      intro h0; exact hy_abs (Nat.gcd_eq_zero_iff.mp h0).1
    have hgyq : Nat.gcd y.natAbs q ≠ 0 := by
      intro h0; exact hy_abs (Nat.gcd_eq_zero_iff.mp h0).1
    constructor
    · intro hEq p hp hpq
      have hv := congrArg (natVal p) hEq
      rw [natVal_gcd hp.two_le hy_abs hqk, natVal_pow hp hq,
          natVal_pow hp hgyq, natVal_gcd hp.two_le hy_abs hq] at hv
      have hs_pos : 1 ≤ natVal p q :=
        (pow_dvd_iff_le_natVal hp.two_le hq).mp (by simpa using hpq)
      by_cases ht0 : natVal p y.natAbs = 0
      · left; rw [eVal_of_ne_zero hy0]; change EVal.fin (natVal p y.natAbs) = EVal.fin 0; rw [ht0]
      · right
        rw [eVal_of_ne_zero hy0, EVal.le_fin_fin]
        change k * natVal p q ≤ natVal p y.natAbs
        by_cases hts : natVal p y.natAbs < natVal p q
        · rw [Nat.min_eq_left (Nat.le_of_lt hts),
              Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt hts) (Nat.le_mul_of_pos_left _ (by omega)))] at hv
          have hmul : 2 * natVal p y.natAbs ≤ k * natVal p y.natAbs := Nat.mul_le_mul_right _ hk
          omega
        · have hst : natVal p q ≤ natVal p y.natAbs := Nat.le_of_not_lt hts
          rw [Nat.min_eq_right hst] at hv
          by_cases hlt : natVal p y.natAbs < k * natVal p q
          · rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at hv; omega
          · exact Nat.le_of_not_lt hlt
    · intro hcond
      apply eq_of_natVal_eq hLg hRg
      intro p hp
      rw [natVal_gcd hp.two_le hy_abs hqk, natVal_pow hp hq,
          natVal_pow hp hgyq, natVal_gcd hp.two_le hy_abs hq]
      by_cases hpq : p ∣ q
      · rcases hcond p hp hpq with ht0 | hge
        · rw [eVal_of_ne_zero hy0] at ht0
          have ht0' : natVal p y.natAbs = 0 := EVal.fin.inj ht0
          simp [ht0']
        · rw [eVal_of_ne_zero hy0, EVal.le_fin_fin] at hge
          change k * natVal p q ≤ natVal p y.natAbs at hge
          have hst : natVal p q ≤ natVal p y.natAbs :=
            Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hge
          rw [Nat.min_eq_right hge, Nat.min_eq_right hst]
      · have hq0 : natVal p q = 0 := natVal_of_not_dvd hq hpq
        simp [hq0]

/-- **P4-IFF (Pair-specific characterization of perfect `k`-th-power content)**:
Under `P1` with `k ≥ 1`, `Int.gcd x y` is a `k`-th power iff `k ∣ EVal.minNat (k * natVal p q) (eVal p y)`
for every prime `p ∣ q`. -/
theorem isPow_content_iff (T D a b c d : Int) (k m n : Nat)
    (hk : 1 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ k)
    (hB : (qNorm T D c d).natAbs = n ^ k) :
    let q := Nat.gcd m n
    let x := compX D a b c d
    let y := compY T a b c d
    (∃ r : Nat, r ^ k = Int.gcd x y) ↔
      ∀ p : Nat, IsPrime p → p ∣ q → k ∣ EVal.minNat (k * natVal p q) (eVal p y) := by
  intro q x y
  have hg_eq := power_gcd_identity T D a b c d k m n hk hm hn hab hcd hA hB
  change Int.gcd x y = Int.gcd y ((q : Int) ^ k) at hg_eq
  have hA_ne : qNorm T D a b ≠ 0 := by
    intro h0; have : m ^ k = 0 := by rw [← hA, h0]; rfl
    exact nat_pow_ne_zero k (Nat.ne_of_gt hm) this
  have hB_ne : qNorm T D c d ≠ 0 := by
    intro h0; have : n ^ k = 0 := by rw [← hB, h0]; rfl
    exact nat_pow_ne_zero k (Nat.ne_of_gt hn) this
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    have hm_ne := mul_ne_zero_of_norms_ne_zero (α := ⟨a, b⟩) (β := ⟨c, d⟩) hA_ne hB_ne
    by_cases hx0 : x = 0
    · by_cases hy0 : y = 0
      · exfalso; apply hm_ne
        change (⟨x, y⟩ : QPair) = QPair.zero
        rw [hx0, hy0]; rfl
      · exact Or.inr hy0
    · exact Or.inl hx0
  have hg_ne : Int.gcd x y ≠ 0 := by
    intro h0
    rcases Int.gcd_eq_zero_iff.mp h0 with ⟨hx0, hy0⟩
    rcases hxy_ne with h | h
    · exact h hx0
    · exact h hy0
  have hq : q ≠ 0 := by
    intro h0; exact Nat.ne_of_gt hm (Nat.gcd_eq_zero_iff.mp h0).1
  have hqk : q ^ k ≠ 0 := nat_pow_ne_zero k hq
  rw [isPow_iff_forall_prime_dvd_natVal hg_ne hk]
  have hval_eq : ∀ p : Nat, IsPrime p →
      natVal p (Int.gcd x y) = EVal.minNat (k * natVal p q) (eVal p y) := by
    intro p hp
    rw [hg_eq, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    by_cases hy0 : y = 0
    · rw [hy0]
      simp [eVal_zero, natVal_pow hp hq]
    · have hy_abs : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
      rw [natVal_gcd hp.two_le hy_abs hqk, natVal_pow hp hq,
          eVal_of_ne_zero hy0, EVal.minNat_fin, Nat.min_comm]
      rfl
  constructor
  · intro h p hp _hpq
    rw [← hval_eq p hp]
    exact h p hp
  · intro h p hp
    rw [hval_eq p hp]
    by_cases hpq : p ∣ q
    · exact h p hp hpq
    · have hq0 : natVal p q = 0 := natVal_of_not_dvd hq hpq
      rw [hq0, Nat.mul_zero]
      cases eVal p y with
      | infty => exact Nat.dvd_zero k
      | fin v => simp [Nat.dvd_zero]

end QuadraticPowerContent
