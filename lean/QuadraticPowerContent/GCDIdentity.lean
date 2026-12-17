import QuadraticPowerContent.Composition

/-!
# Universal Coordinate GCD Identity (G0, LEM-PO04, P1, P1-mixed)

Formalizes:
* `G0` (`universal_gcd_identity`): for arbitrary integers `T, D` and primitive inputs
  `gcd a b = 1`, `gcd c d = 1`, `gcd x y = gcd y A = gcd y B` with no nonzero-norm
  or non-degeneracy hypothesis.
* `LEM-PO04` (`local_gcd_identity_pow_dvd`, `local_gcd_identity_val`): localized version
  at a prime `p` assuming only `¬ p ∣ gcd a b` and `¬ p ∣ gcd c d`.
* `P1` (`power_gcd_identity`) and `mixed_power_gcd_identity`.
-/

namespace QuadraticPowerContent

/-- **G0 (Universal Coordinate GCD Identity)**:
For all integers `T, D, a, b, c, d` with `Int.gcd a b = 1` and `Int.gcd c d = 1`,
`Int.gcd x y = Int.gcd y A ∧ Int.gcd y A = Int.gcd y B`, including zero norms,
negative norms, degenerate discriminants, and `x = y = 0`. -/
theorem universal_gcd_identity (T D a b c d : Int)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1) :
    let A := qNorm T D a b
    let B := qNorm T D c d
    let x := compX D a b c d
    let y := compY T a b c d
    Int.gcd x y = Int.gcd y A ∧ Int.gcd y A = Int.gcd y B := by
  intro A B x y
  have hleft : ∀ a' b' c' d' : Int,
      Int.gcd a' b' = 1 → Int.gcd c' d' = 1 →
      Int.gcd (compX D a' b' c' d') (compY T a' b' c' d') =
        Int.gcd (compY T a' b' c' d') (qNorm T D a' b') := by
    intro a' b' c' d' hab' hcd'
    let A' := qNorm T D a' b'
    let x' := compX D a' b' c' d'
    let y' := compY T a' b' c' d'
    apply int_gcd_eq_of_dvd_iff
    intro g
    constructor
    · rintro ⟨hgx, hgy⟩
      refine ⟨hgy, ?_⟩
      have hAc : g ∣ A' * c' := by
        have hid := bezout_id_left T D a' b' c' d'
        change (a' + T * b') * x' + D * b' * y' = A' * c' at hid
        rw [← hid]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_right hgx) (Int.dvd_mul_of_dvd_right hgy)
      have hAd : g ∣ A' * d' := by
        have hid := bezout_id_right T D a' b' c' d'
        change a' * y' - b' * x' = A' * d' at hid
        rw [← hid]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hgy) (Int.dvd_mul_of_dvd_right hgx)
      have hAc_nat : g.natAbs ∣ A'.natAbs * c'.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hAc
      have hAd_nat : g.natAbs ∣ A'.natAbs * d'.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hAd
      have hgcd_nat : g.natAbs ∣ Nat.gcd (A'.natAbs * c'.natAbs) (A'.natAbs * d'.natAbs) :=
        Nat.dvd_gcd hAc_nat hAd_nat
      rw [Nat.gcd_mul_left] at hgcd_nat
      have hcd_nat : Nat.gcd c'.natAbs d'.natAbs = 1 := by
        simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hcd'
      rw [hcd_nat, Nat.mul_one] at hgcd_nat
      exact Int.natAbs_dvd_natAbs.mp hgcd_nat
    · rintro ⟨hgy, hgA⟩
      refine ⟨?_, hgy⟩
      have hbx : g ∣ b' * x' := by
        have hid := bezout_id_right T D a' b' c' d'
        change a' * y' - b' * x' = A' * d' at hid
        have heq : b' * x' = a' * y' - A' * d' := by omega
        rw [heq]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hgy) (Int.dvd_mul_of_dvd_left hgA)
      have hbx_nat : g.natAbs ∣ b'.natAbs * x'.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hbx
      have hgA_nat : g.natAbs ∣ A'.natAbs := Int.natAbs_dvd_natAbs.mpr hgA
      have hcop_bA : Nat.Coprime b'.natAbs A'.natAbs := coprime_snd_qNorm_of_primitive hab'
      have hcop_bg : Nat.Coprime b'.natAbs g.natAbs := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.dvd_antisymm _ (Nat.one_dvd _)
        have hd1 : Nat.gcd b'.natAbs g.natAbs ∣ b'.natAbs := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd b'.natAbs g.natAbs ∣ A'.natAbs :=
          Nat.dvd_trans (Nat.gcd_dvd_right _ _) hgA_nat
        have hdg : Nat.gcd b'.natAbs g.natAbs ∣ Nat.gcd b'.natAbs A'.natAbs :=
          Nat.dvd_gcd hd1 hd2
        simpa [hcop_bA.gcd_eq_one] using hdg
      exact Int.natAbs_dvd_natAbs.mp (hcop_bg.symm.dvd_of_dvd_mul_left hbx_nat)
  have h1 : Int.gcd x y = Int.gcd y A := hleft a b c d hab hcd
  have hswapX : compX D c d a b = x := by simp only [x, compX]; grind
  have hswapY : compY T c d a b = y := by simp only [y, compY]; grind
  have h2 : Int.gcd x y = Int.gcd y B := by
    simpa [hswapX, hswapY] using hleft c d a b hcd hab
  exact ⟨h1, h1.symm.trans h2⟩

/-- **LEM-PO04 (Localized G0 Identity, divisibility form)**:
At a prime `p`, assuming only local primitivity `¬ p ∣ gcd a b` and `¬ p ∣ gcd c d`,
`p^k` divides `x` and `y` iff it divides `y` and `A` (resp. `y` and `B`). -/
theorem local_gcd_identity_pow_dvd (T D a b c d : Int) (p k : Nat)
    (hp : IsPrime p) (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d) :
    let A := qNorm T D a b
    let B := qNorm T D c d
    let x := compX D a b c d
    let y := compY T a b c d
    (((p : Int) ^ k ∣ x ∧ (p : Int) ^ k ∣ y) ↔
      ((p : Int) ^ k ∣ y ∧ (p : Int) ^ k ∣ A)) ∧
    (((p : Int) ^ k ∣ x ∧ (p : Int) ^ k ∣ y) ↔
      ((p : Int) ^ k ∣ y ∧ (p : Int) ^ k ∣ B)) := by
  intro A B x y
  have hleft : ∀ a' b' c' d' : Int,
      ¬ p ∣ Int.gcd a' b' → ¬ p ∣ Int.gcd c' d' →
      (((p : Int) ^ k ∣ compX D a' b' c' d' ∧ (p : Int) ^ k ∣ compY T a' b' c' d') ↔
        ((p : Int) ^ k ∣ compY T a' b' c' d' ∧ (p : Int) ^ k ∣ qNorm T D a' b')) := by
    intro a' b' c' d' hab' hcd'
    let A' := qNorm T D a' b'
    let x' := compX D a' b' c' d'
    let y' := compY T a' b' c' d'
    constructor
    · rintro ⟨hgx, hgy⟩
      refine ⟨hgy, ?_⟩
      have hAc : (p : Int) ^ k ∣ A' * c' := by
        have hid := bezout_id_left T D a' b' c' d'
        change (a' + T * b') * x' + D * b' * y' = A' * c' at hid
        rw [← hid]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_right hgx) (Int.dvd_mul_of_dvd_right hgy)
      have hAd : (p : Int) ^ k ∣ A' * d' := by
        have hid := bezout_id_right T D a' b' c' d'
        change a' * y' - b' * x' = A' * d' at hid
        rw [← hid]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hgy) (Int.dvd_mul_of_dvd_right hgx)
      have hAc_nat : p ^ k ∣ A'.natAbs * c'.natAbs := by
        rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left, Int.natCast_pow]; exact hAc
      have hAd_nat : p ^ k ∣ A'.natAbs * d'.natAbs := by
        rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left, Int.natCast_pow]; exact hAd
      have hgcd_nat : p ^ k ∣ Nat.gcd (A'.natAbs * c'.natAbs) (A'.natAbs * d'.natAbs) :=
        Nat.dvd_gcd hAc_nat hAd_nat
      rw [Nat.gcd_mul_left, ← Int.gcd_eq_natAbs_gcd_natAbs] at hgcd_nat
      have hcop : Nat.Coprime (p ^ k) (Int.gcd c' d') :=
        (hp.coprime_iff_not_dvd.mpr hcd').pow_left k
      have hA_nat : p ^ k ∣ A'.natAbs := hcop.dvd_of_dvd_mul_right hgcd_nat
      rw [← Int.natCast_pow, Int.ofNat_dvd_left]
      exact hA_nat
    · rintro ⟨hgy, hgA⟩
      refine ⟨?_, hgy⟩
      cases k with
      | zero => simp
      | succ k' =>
        have hpA : (p : Int) ∣ A' :=
          Int.dvd_trans (by
            rw [← Int.natCast_pow, Int.ofNat_dvd, Nat.pow_succ]
            exact Nat.dvd_mul_left p (p ^ k')) hgA
        have hpb : ¬ (p : Int) ∣ b' :=
          not_dvd_snd_of_locallyPrimitive_of_dvd_norm hp hab' hpA
        have hpb_nat : ¬ p ∣ b'.natAbs := fun h => hpb (Int.ofNat_dvd_left.mpr h)
        have hcop : Nat.Coprime (p ^ (k' + 1)) b'.natAbs :=
          (hp.coprime_iff_not_dvd.mpr hpb_nat).pow_left (k' + 1)
        have hbx : (p : Int) ^ (k' + 1) ∣ b' * x' := by
          have hid := bezout_id_right T D a' b' c' d'
          change a' * y' - b' * x' = A' * d' at hid
          have heq : b' * x' = a' * y' - A' * d' := by omega
          rw [heq]
          exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hgy) (Int.dvd_mul_of_dvd_left hgA)
        have hbx_nat : p ^ (k' + 1) ∣ b'.natAbs * x'.natAbs := by
          rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left, Int.natCast_pow]; exact hbx
        rw [← Int.natCast_pow, Int.ofNat_dvd_left]
        exact hcop.dvd_of_dvd_mul_left hbx_nat
  have h1 := hleft a b c d hab hcd
  have hswapX : compX D c d a b = x := by simp only [x, compX]; grind
  have hswapY : compY T c d a b = y := by simp only [y, compY]; grind
  have h2 : (((p : Int) ^ k ∣ x ∧ (p : Int) ^ k ∣ y) ↔
      ((p : Int) ^ k ∣ y ∧ (p : Int) ^ k ∣ B)) := by
    simpa [hswapX, hswapY] using hleft c d a b hcd hab
  exact ⟨h1, h2⟩

/-- **LEM-PO04 (Valuation form)**:
Under local primitivity and nonzero norms `A ≠ 0, B ≠ 0`,
`natVal p (Int.gcd x y) = EVal.minNat (intVal p A) (eVal p y)` and `= EVal.minNat (intVal p B) (eVal p y)`. -/
theorem local_gcd_identity_val (T D a b c d : Int) (p : Nat)
    (hp : IsPrime p) (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : qNorm T D a b ≠ 0) (hB : qNorm T D c d ≠ 0) :
    let A := qNorm T D a b
    let B := qNorm T D c d
    let x := compX D a b c d
    let y := compY T a b c d
    natVal p (Int.gcd x y) = EVal.minNat (intVal p A) (eVal p y) ∧
    natVal p (Int.gcd x y) = EVal.minNat (intVal p B) (eVal p y) := by
  intro A B x y
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    have hm := mul_ne_zero_of_norms_ne_zero (α := ⟨a, b⟩) (β := ⟨c, d⟩) hA hB
    by_cases hx0 : x = 0
    · by_cases hy0 : y = 0
      · exfalso; apply hm
        change (⟨x, y⟩ : QPair) = QPair.zero
        rw [hx0, hy0]; rfl
      · exact Or.inr hy0
    · exact Or.inl hx0
  have hg_ne : Int.gcd x y ≠ 0 := by
    intro h0
    rcases Int.gcd_eq_zero_iff.mp h0 with ⟨hx0, hy0⟩
    rcases hne with h | h
    · exact h hx0
    · exact h hy0
  have hiff : ∀ N : Int, N ≠ 0 →
      (∀ k : Nat, ((p : Int) ^ k ∣ x ∧ (p : Int) ^ k ∣ y) ↔
        ((p : Int) ^ k ∣ y ∧ (p : Int) ^ k ∣ N)) →
      natVal p (Int.gcd x y) = EVal.minNat (intVal p N) (eVal p y) := by
    intro N hN hpow
    rw [natVal_eq_iff hp.two_le hg_ne]
    constructor
    · have hk_le : (p : Int) ^ EVal.minNat (intVal p N) (eVal p y) ∣ x ∧
          (p : Int) ^ EVal.minNat (intVal p N) (eVal p y) ∣ y := by
        rw [hpow]
        cases hy0 : eVal p y with
        | infty =>
            have hyz : y = 0 := by
              by_cases hz : y = 0
              · exact hz
              · rw [eVal_of_ne_zero hz] at hy0; cases hy0
            rw [hyz, EVal.minNat_infty]
            exact ⟨Int.dvd_zero _, (int_pow_dvd_iff_le_intVal hp.two_le hN).mpr (Nat.le_refl _)⟩
        | fin vy =>
            have hyn : y ≠ 0 := by
              intro h0; rw [h0, eVal_zero] at hy0; cases hy0
            have hvy : vy = intVal p y := by
              rw [eVal_of_ne_zero hyn] at hy0; exact (EVal.fin.inj hy0).symm
            rw [hvy, EVal.minNat_fin]
            exact ⟨(int_pow_dvd_iff_le_intVal hp.two_le hyn).mpr (Nat.min_le_right _ _),
                   (int_pow_dvd_iff_le_intVal hp.two_le hN).mpr (Nat.min_le_left _ _)⟩
      apply Int.dvd_gcd
      · rw [Int.natCast_pow]; exact hk_le.1
      · rw [Int.natCast_pow]; exact hk_le.2
    · intro hsucc
      have hsucc' : (p : Int) ^ (EVal.minNat (intVal p N) (eVal p y) + 1) ∣ x ∧
          (p : Int) ^ (EVal.minNat (intVal p N) (eVal p y) + 1) ∣ y := by
        rw [← Int.natCast_pow]
        exact ⟨Int.dvd_trans (Int.ofNat_dvd.mpr hsucc) (Int.gcd_dvd_left x y),
               Int.dvd_trans (Int.ofNat_dvd.mpr hsucc) (Int.gcd_dvd_right x y)⟩
      rw [hpow] at hsucc'
      have hNle := (int_pow_dvd_iff_le_intVal hp.two_le hN).mp hsucc'.2
      cases hy0 : eVal p y with
      | infty =>
          rw [hy0, EVal.minNat_infty] at hNle
          omega
      | fin vy =>
          have hyn : y ≠ 0 := by
            intro h0; rw [h0, eVal_zero] at hy0; cases hy0
          have hvy : vy = intVal p y := by
            rw [eVal_of_ne_zero hyn] at hy0; exact (EVal.fin.inj hy0).symm
          have hyle := (int_pow_dvd_iff_le_intVal hp.two_le hyn).mp hsucc'.1
          rw [hy0, EVal.minNat_fin, hvy] at hNle hyle
          have hmin : Nat.min (intVal p N) (intVal p y) + 1 ≤ Nat.min (intVal p N) (intVal p y) :=
            Nat.le_min.mpr ⟨hNle, hyle⟩
          omega
  exact ⟨hiff A hA (fun k => (local_gcd_identity_pow_dvd T D a b c d p k hp hab hcd).1),
         hiff B hB (fun k => (local_gcd_identity_pow_dvd T D a b c d p k hp hab hcd).2)⟩

/-- **P1 (General Power GCD Identity)**:
For `k ≥ 1`, `m, n > 0`, primitive `(a,b), (c,d)`, and signed `k`-th-power norms
`|A| = m^k`, `|B| = n^k`, `Int.gcd x y = Int.gcd y ((Nat.gcd m n : Int) ^ k)`. -/
theorem power_gcd_identity (T D a b c d : Int) (k m n : Nat)
    (_hk : 1 ≤ k) (_hm : 0 < m) (_hn : 0 < n)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ k)
    (hB : (qNorm T D c d).natAbs = n ^ k) :
    let x := compX D a b c d
    let y := compY T a b c d
    Int.gcd x y = Int.gcd y ((Nat.gcd m n : Int) ^ k) := by
  intro x y
  have hg := universal_gcd_identity T D a b c d hab hcd
  have h1 : Int.gcd x y = Int.gcd y (qNorm T D a b) := hg.1
  have h2 : Int.gcd x y = Int.gcd y (qNorm T D c d) := hg.1.trans hg.2
  have hgcd_AB : Nat.gcd (qNorm T D a b).natAbs (qNorm T D c d).natAbs = (Nat.gcd m n) ^ k := by
    rw [hA, hB, nat_gcd_pow]
  have hrhs : Int.gcd y ((Nat.gcd m n : Int) ^ k) =
      Nat.gcd y.natAbs ((Nat.gcd m n) ^ k) := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, ← Int.natCast_pow, Int.natAbs_natCast]
  rw [hrhs, ← hgcd_AB, ← Nat.gcd_assoc]
  have hya : Nat.gcd y.natAbs (qNorm T D a b).natAbs = Int.gcd x y := by
    rw [← Int.gcd_eq_natAbs_gcd_natAbs]; exact h1.symm
  have hyb : Nat.gcd y.natAbs (qNorm T D c d).natAbs = Int.gcd x y := by
    rw [← Int.gcd_eq_natAbs_gcd_natAbs]; exact h2.symm
  rw [hya, ← hyb, Nat.gcd_assoc, Nat.gcd_self]

/-- Mixed-power GCD identity: `gcd x y = gcd y (gcd (m^r) (n^s))`. -/
theorem mixed_power_gcd_identity (T D a b c d : Int) (r s m n : Nat)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ r)
    (hB : (qNorm T D c d).natAbs = n ^ s) :
    let x := compX D a b c d
    let y := compY T a b c d
    Int.gcd x y = Int.gcd y ((Nat.gcd (m ^ r) (n ^ s) : Nat) : Int) := by
  intro x y
  have hg := universal_gcd_identity T D a b c d hab hcd
  have h1 : Int.gcd x y = Int.gcd y (qNorm T D a b) := hg.1
  have h2 : Int.gcd x y = Int.gcd y (qNorm T D c d) := hg.1.trans hg.2
  have hrhs : Int.gcd y ((Nat.gcd (m ^ r) (n ^ s) : Nat) : Int) =
      Nat.gcd y.natAbs (Nat.gcd (m ^ r) (n ^ s)) := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  rw [hrhs, ← hA, ← hB, ← Nat.gcd_assoc]
  have hya : Nat.gcd y.natAbs (qNorm T D a b).natAbs = Int.gcd x y := by
    rw [← Int.gcd_eq_natAbs_gcd_natAbs]; exact h1.symm
  have hyb : Nat.gcd y.natAbs (qNorm T D c d).natAbs = Int.gcd x y := by
    rw [← Int.gcd_eq_natAbs_gcd_natAbs]; exact h2.symm
  rw [hya, ← hyb, Nat.gcd_assoc, Nat.gcd_self]

end QuadraticPowerContent
