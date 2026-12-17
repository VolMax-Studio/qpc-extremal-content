import Std

/-!
# Basic elementary number theory and p-adic valuations over `Nat` and `Int`

Self-contained arithmetic layer (no Mathlib dependency):
* `IsPrime`, elementary prime properties, and prime-divisor existence.
* `natVal`, `intVal`, and `EVal`/`eVal` (extended valuations with `v_p(0) = ∞`).
* Strict ultrametric valuation lemmas and `IsPow` prime-valuation characterization.
-/

namespace QuadraticPowerContent

theorem nat_pow_ne_zero {a : Nat} (k : Nat) (ha : a ≠ 0) : a ^ k ≠ 0 :=
  Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero ha))

theorem int_pow_ne_zero {a : Int} (k : Nat) (ha : a ≠ 0) : a ^ k ≠ 0 := by
  intro h
  have h1 : a.natAbs ^ k = 0 := by
    rw [← Int.natAbs_pow, h]
    rfl
  exact nat_pow_ne_zero k (Int.natAbs_ne_zero.mpr ha) h1

theorem mul_min_left (k a b : Nat) : min (k * a) (k * b) = k * min a b := by
  by_cases h : a ≤ b
  · have hk : k * a ≤ k * b := Nat.mul_le_mul_left k h
    rw [Nat.min_eq_left hk, Nat.min_eq_left h]
  · have hba : b ≤ a := Nat.le_of_not_ge h
    have hk : k * b ≤ k * a := Nat.mul_le_mul_left k hba
    rw [Nat.min_eq_right hk, Nat.min_eq_right hba]

/-- Elementary primality on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_of_bounded {p : Nat} (hp : 2 ≤ p)
    (h : ∀ d : Nat, d ≤ p → d ∣ p → d = 1 ∨ d = p) : IsPrime p := by
  refine ⟨hp, fun d hd => ?_⟩
  exact h d (Nat.le_of_dvd (by omega) hd) hd

theorem isPrime_two : IsPrime 2 := by
  apply isPrime_of_bounded (by omega)
  intro d hd _
  rcases Nat.lt_or_eq_of_le hd with hlt | rfl
  · have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · exact Or.inl rfl
  · exact Or.inr rfl

theorem isPrime_three : IsPrime 3 := by
  apply isPrime_of_bounded (by omega)
  intro d hd hdvd
  match d with
  | 0 => omega
  | 1 => exact Or.inl rfl
  | 2 => cases hdvd with | intro k hk => omega
  | 3 => exact Or.inr rfl
  | _ + 4 => omega

theorem isPrime_five : IsPrime 5 := by
  apply isPrime_of_bounded (by omega)
  intro d hd hdvd
  match d with
  | 0 => omega
  | 1 => exact Or.inl rfl
  | 2 | 3 | 4 => cases hdvd with | intro k hk => omega
  | 5 => exact Or.inr rfl
  | _ + 6 => omega

theorem isPrime_seven : IsPrime 7 := by
  apply isPrime_of_bounded (by omega)
  intro d hd hdvd
  match d with
  | 0 => omega
  | 1 => exact Or.inl rfl
  | 2 | 3 | 4 | 5 | 6 => cases hdvd with | intro k hk => omega
  | 7 => exact Or.inr rfl
  | _ + 8 => omega

theorem isPrime_thirteen : IsPrime 13 := by
  apply isPrime_of_bounded (by omega)
  intro d hd hdvd
  match d with
  | 0 => omega
  | 1 => exact Or.inl rfl
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      cases hdvd with | intro k hk => omega
  | 13 => exact Or.inr rfl
  | _ + 14 => omega

namespace IsPrime

theorem two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem one_lt {p : Nat} (hp : IsPrime p) : 1 < p := by have := hp.1; omega
theorem pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by have := hp.1; omega
theorem ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1; omega

theorem coprime_or_dvd {p : Nat} (hp : IsPrime p) (n : Nat) :
    Nat.Coprime p n ∨ p ∣ n := by
  have hdiv : Nat.gcd p n ∣ p := Nat.gcd_dvd_left p n
  rcases hp.2 (Nat.gcd p n) hdiv with h1 | hp'
  · exact Or.inl h1
  · right
    rw [← hp']
    exact Nat.gcd_dvd_right p n

theorem coprime_iff_not_dvd {p : Nat} (hp : IsPrime p) {n : Nat} :
    Nat.Coprime p n ↔ ¬ p ∣ n := by
  constructor
  · intro hcop hdvd
    have h1 : p ∣ Nat.gcd p n := Nat.dvd_gcd (Nat.dvd_refl p) hdvd
    rw [hcop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  · intro hnot
    rcases hp.coprime_or_dvd n with h | hdvd
    · exact h
    · exact False.elim (hnot hdvd)

theorem dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.coprime_or_dvd a with hcop | ha
  · exact Or.inr (hcop.dvd_of_dvd_mul_left h)
  · exact Or.inl ha

theorem dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
      simp only [Nat.pow_zero] at h
      exact False.elim (hp.ne_one (Nat.dvd_one.mp h))
  | succ k ih =>
      rw [Nat.pow_succ] at h
      rcases hp.dvd_mul h with hk | ha
      · exact ih hk
      · exact ha

theorem dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrime p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hn : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hp.dvd_mul hn with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

theorem dvd_pow_int {p : Nat} {a : Int} {k : Nat} (hp : IsPrime p)
    (h : (p : Int) ∣ a ^ k) : (p : Int) ∣ a := by
  have hn : p ∣ a.natAbs ^ k := by
    rw [← Int.natAbs_pow]
    exact Int.ofNat_dvd_left.mp h
  exact Int.ofNat_dvd_left.mpr (hp.dvd_pow hn)

theorem eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (h : p ∣ q) : p = q := by
  rcases hq.2 p h with rfl | hEq
  · exact False.elim (hp.ne_one rfl)
  · exact hEq

theorem not_dvd_two_of_ne_two {p : Nat} (hp : IsPrime p) (hne : p ≠ 2) :
    ¬ (p : Int) ∣ 2 := by
  intro h
  have hn : p ∣ 2 := Int.ofNat_dvd.mp h
  exact hne (hp.eq_of_dvd isPrime_two hn)

end IsPrime

/-- Every natural number `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn2 : 2 ≤ n := by omega
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn2, hp⟩, Nat.dvd_refl n⟩
    · have hnot : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        cases Classical.em (∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n) with
        | inl hex => exact hex
        | inr hno =>
            exfalso
            apply hp
            intro d hd
            by_cases h1 : d = 1
            · exact Or.inl h1
            · by_cases hn' : d = n
              · exact Or.inr hn'
              · exact False.elim (hno ⟨d, hd, h1, hn'⟩)
      rcases hnot with ⟨d, hdn, hd1, hdn_ne⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd_lt : d < n := by omega
      rcases ih d hd_lt (by omega) hd1 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

/-! ### Natural and integer p-adic valuations -/

/-- `p`-adic valuation on `Nat` (`natVal p 0 = 0`; for `n > 0` and `2 ≤ p`, maximal `k` with `p ^ k ∣ n`). -/
def natVal (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ n + 1 then
      have _hlt : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) h.1
      1 + natVal p ((n + 1) / p)
    else 0

theorem natVal_zero (p : Nat) : natVal p 0 = 0 := by simp [natVal]

theorem natVal_one (p : Nat) : natVal p 1 = 0 := by
  simp only [natVal]
  split
  · rename_i hcond
    have : p ≤ 1 := Nat.le_of_dvd (by decide) hcond.2
    omega
  · rfl

theorem natVal_of_not_dvd {p n : Nat} (hn : n ≠ 0) (h : ¬ p ∣ n) :
    natVal p n = 0 := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m =>
      simp only [natVal]
      split
      · rename_i hcond
        exact False.elim (h hcond.2)
      · rfl

theorem natVal_mul_prime {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    natVal p (p * n) = 1 + natVal p n := by
  cases hpn : p * n with
  | zero =>
      have : 0 < p * n := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn)
      omega
  | succ m =>
      have hm : m + 1 = p * n := hpn.symm
      simp only [natVal]
      have hcond : 2 ≤ p ∧ p ∣ m + 1 := ⟨hp, hm ▸ Nat.dvd_mul_right p n⟩
      split
      · have hdiv : (m + 1) / p = n := by
          rw [hm, Nat.mul_div_right n (by omega)]
        rw [hdiv]
      · rename_i hnot
        exact False.elim (hnot hcond)

theorem pow_natVal_dvd {p n : Nat} : p ^ natVal p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natVal]
    | succ m =>
      simp only [natVal]
      split
      · rename_i hcond
        have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) hcond.1
        have hrec : p ^ natVal p ((m + 1) / p) ∣ (m + 1) / p := ih _ hlt
        rw [Nat.pow_add, Nat.pow_one]
        calc p * p ^ natVal p ((m + 1) / p)
            ∣ p * ((m + 1) / p) := Nat.mul_dvd_mul_left p hrec
          _ = m + 1 := Nat.mul_div_cancel' hcond.2
      · simp

theorem not_pow_succ_natVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    ¬ p ^ (natVal p n + 1) ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ m =>
      simp only [natVal]
      split
      · rename_i hcond
        have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) hcond.1
        have hdiv_ne : (m + 1) / p ≠ 0 := by
          intro h0
          have : m + 1 = 0 := by
            calc m + 1 = p * ((m + 1) / p) := (Nat.mul_div_cancel' hcond.2).symm
              _ = 0 := by rw [h0, Nat.mul_zero]
          omega
        have hrec := ih _ hlt hdiv_ne
        intro hdiv
        apply hrec
        have hmul : p * p ^ (natVal p ((m + 1) / p) + 1) ∣ p * ((m + 1) / p) := by
          rw [Nat.mul_div_cancel' hcond.2]
          have heq : p * p ^ (natVal p ((m + 1) / p) + 1) =
              p ^ (1 + natVal p ((m + 1) / p) + 1) := by
            rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
            ac_rfl
          rw [heq]
          exact hdiv
        exact Nat.dvd_of_mul_dvd_mul_left (by omega) hmul
      · rename_i hnot
        intro hdiv
        apply hnot
        refine ⟨hp, ?_⟩
        simpa using hdiv

theorem pow_dvd_iff_le_natVal {p n k : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ natVal p n := by
  constructor
  · intro hk
    apply Classical.byContradiction
    intro hlt
    have hk_ge : natVal p n + 1 ≤ k := by omega
    have hdvd : p ^ (natVal p n + 1) ∣ n :=
      Nat.dvd_trans (Nat.pow_dvd_pow p hk_ge) hk
    exact not_pow_succ_natVal_dvd hp hn hdvd
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) pow_natVal_dvd

theorem natVal_eq_iff {p n k : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    natVal p n = k ↔ p ^ k ∣ n ∧ ¬ p ^ (k + 1) ∣ n := by
  constructor
  · rintro rfl
    exact ⟨pow_natVal_dvd, not_pow_succ_natVal_dvd hp hn⟩
  · rintro ⟨hdvd, hndvd⟩
    have hle1 : k ≤ natVal p n := (pow_dvd_iff_le_natVal hp hn).mp hdvd
    have hle2 : ¬ k + 1 ≤ natVal p n := by
      intro hk
      exact hndvd (Nat.dvd_trans (Nat.pow_dvd_pow p hk) pow_natVal_dvd)
    omega

theorem natVal_eq_zero_iff {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    natVal p n = 0 ↔ ¬ p ∣ n := by
  rw [natVal_eq_iff hp hn]
  simp [Nat.pow_zero, Nat.pow_one]

theorem natVal_mul {p a b : Nat} (hp : IsPrime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    natVal p (a * b) = natVal p a + natVal p b := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  rw [natVal_eq_iff hp.two_le hab]
  let va := natVal p a
  let vb := natVal p b
  let a' := a / p ^ va
  let b' := b / p ^ vb
  have ha_eq : p ^ va * a' = a := Nat.mul_div_cancel' pow_natVal_dvd
  have hb_eq : p ^ vb * b' = b := Nat.mul_div_cancel' pow_natVal_dvd
  have hpa' : ¬ p ∣ a' := by
    intro hdiv
    apply not_pow_succ_natVal_dvd hp.two_le ha
    change p ^ (va + 1) ∣ a
    rw [← ha_eq, Nat.pow_succ]
    exact Nat.mul_dvd_mul_left (p ^ va) hdiv
  have hpb' : ¬ p ∣ b' := by
    intro hdiv
    apply not_pow_succ_natVal_dvd hp.two_le hb
    change p ^ (vb + 1) ∣ b
    rw [← hb_eq, Nat.pow_succ]
    exact Nat.mul_dvd_mul_left (p ^ vb) hdiv
  have hcop : ¬ p ∣ a' * b' := by
    intro hdiv
    rcases hp.dvd_mul hdiv with h1 | h2
    · exact hpa' h1
    · exact hpb' h2
  have hprod : a * b = p ^ (va + vb) * (a' * b') := by
    calc a * b = (p ^ va * a') * (p ^ vb * b') := by rw [ha_eq, hb_eq]
      _ = (p ^ va * p ^ vb) * (a' * b') := by ac_rfl
      _ = p ^ (va + vb) * (a' * b') := by rw [Nat.pow_add]
  constructor
  · rw [hprod]
    exact Nat.dvd_mul_right _ _
  · intro hsucc
    rw [hprod, Nat.pow_succ] at hsucc
    have hpos : 0 < p ^ (va + vb) := Nat.pow_pos hp.pos
    exact hcop (Nat.dvd_of_mul_dvd_mul_left hpos hsucc)

theorem natVal_pow {p a k : Nat} (hp : IsPrime p) (ha : a ≠ 0) :
    natVal p (a ^ k) = k * natVal p a := by
  induction k with
  | zero => simp [natVal_one]
  | succ k ih =>
      rw [Nat.pow_succ, natVal_mul hp (nat_pow_ne_zero k ha) ha, ih, Nat.succ_mul]

theorem natVal_prime_self {p : Nat} (hp : IsPrime p) : natVal p p = 1 := by
  rw [natVal_eq_iff hp.two_le hp.ne_zero]
  refine ⟨by simp, ?_⟩
  rw [Nat.pow_two]
  intro h
  have hle : p * p ≤ p := Nat.le_of_dvd hp.pos h
  have h2 : 2 ≤ p := hp.two_le
  have hmul : 2 * p ≤ p * p := Nat.mul_le_mul_right p h2
  omega

theorem natVal_prime_pow {p k : Nat} (hp : IsPrime p) : natVal p (p ^ k) = k := by
  rw [natVal_pow hp hp.ne_zero, natVal_prime_self hp, Nat.mul_one]

theorem natVal_pow_ge {p k : Nat} (hp : 2 ≤ p) : natVal p (p ^ k) = k := by
  have hne : p ^ k ≠ 0 := nat_pow_ne_zero k (by omega)
  rw [natVal_eq_iff hp hne]
  refine ⟨Nat.dvd_refl _, ?_⟩
  intro hdiv
  have hle : p ^ (k + 1) ≤ p ^ k := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdiv
  rw [Nat.pow_succ] at hle
  have hpos : 0 < p ^ k := Nat.pow_pos (by omega)
  have hmul : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) hp
  omega

theorem natVal_gcd {p a b : Nat} (hp : 2 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0) :
    natVal p (Nat.gcd a b) = min (natVal p a) (natVal p b) := by
  have hg : Nat.gcd a b ≠ 0 := by
    intro h0
    exact ha (Nat.gcd_eq_zero_iff.mp h0).1
  rw [natVal_eq_iff hp hg]
  constructor
  · rw [Nat.dvd_gcd_iff]
    exact ⟨(pow_dvd_iff_le_natVal hp ha).mpr (Nat.min_le_left _ _),
           (pow_dvd_iff_le_natVal hp hb).mpr (Nat.min_le_right _ _)⟩
  · intro hsucc
    rw [Nat.dvd_gcd_iff] at hsucc
    have h1 := (pow_dvd_iff_le_natVal hp ha).mp hsucc.1
    have h2 := (pow_dvd_iff_le_natVal hp hb).mp hsucc.2
    omega

theorem natVal_div {p a b : Nat} (hp : IsPrime p) (ha : a ≠ 0) (hba : b ∣ a) :
    natVal p (a / b) = natVal p a - natVal p b := by
  have hb : b ≠ 0 := by
    intro h0
    subst h0
    exact ha (Nat.zero_dvd.mp hba)
  have hdiv : a / b ≠ 0 := by
    intro h0
    have : a = b * (a / b) := (Nat.mul_div_cancel' hba).symm
    rw [h0, Nat.mul_zero] at this
    exact ha this
  have hmul := Nat.mul_div_cancel' hba
  have hv := natVal_mul hp hb hdiv
  rw [hmul] at hv
  omega

theorem eq_of_natVal_eq {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, IsPrime p → natVal p a = natVal p b) : a = b := by
  let g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have ha' : a / g = 1 := by
    apply Classical.byContradiction
    intro hne
    have hdiv0 : a / g ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hga
      change g * (a / g) = a at this
      rw [h0, Nat.mul_zero] at this
      exact ha this.symm
    rcases exists_prime_dvd hdiv0 hne with ⟨p, hpp, hpd⟩
    have h1 : natVal p (a / g) ≥ 1 := by
      have : p ^ 1 ∣ a / g := by simpa using hpd
      exact (pow_dvd_iff_le_natVal hpp.two_le hdiv0).mp this
    change 1 ≤ natVal p (a / g) at h1
    rw [natVal_div hpp ha hga, natVal_gcd hpp.two_le ha hb, h p hpp] at h1
    omega
  have hb' : b / g = 1 := by
    apply Classical.byContradiction
    intro hne
    have hdiv0 : b / g ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hgb
      change g * (b / g) = b at this
      rw [h0, Nat.mul_zero] at this
      exact hb this.symm
    rcases exists_prime_dvd hdiv0 hne with ⟨p, hpp, hpd⟩
    have h1 : natVal p (b / g) ≥ 1 := by
      have : p ^ 1 ∣ b / g := by simpa using hpd
      exact (pow_dvd_iff_le_natVal hpp.two_le hdiv0).mp this
    change 1 ≤ natVal p (b / g) at h1
    rw [natVal_div hpp hb hgb, natVal_gcd hpp.two_le ha hb, h p hpp] at h1
    omega
  calc a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
    _ = g * 1 := by rw [ha']
    _ = g * (b / g) := by rw [hb']
    _ = b := Nat.mul_div_cancel' hgb

theorem isPow_iff_forall_prime_dvd_natVal {n k : Nat} (hn : n ≠ 0) (hk : 0 < k) :
    (∃ r : Nat, r ^ k = n) ↔ ∀ p, IsPrime p → k ∣ natVal p n := by
  constructor
  · rintro ⟨r, rfl⟩ p hp
    have hr : r ≠ 0 := by
      intro h0
      subst h0
      rw [Nat.zero_pow hk] at hn
      exact hn rfl
    rw [natVal_pow hp hr]
    exact Nat.dvd_mul_right k _
  · intro hdiv
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn1 : n = 1
      · refine ⟨1, ?_⟩; subst hn1; simp
      · rcases exists_prime_dvd hn hn1 with ⟨p, hpp, hpn⟩
        have hv_pos : 1 ≤ natVal p n := by
          have : p ^ 1 ∣ n := by simpa using hpn
          exact (pow_dvd_iff_le_natVal hpp.two_le hn).mp this
        have hkd : k ∣ natVal p n := hdiv p hpp
        have hk_le : k ≤ natVal p n := Nat.le_of_dvd (by omega) hkd
        have hpk_dvd : p ^ k ∣ n := (pow_dvd_iff_le_natVal hpp.two_le hn).mpr hk_le
        let m := n / p ^ k
        have hm_ne : m ≠ 0 := by
          intro hm0
          have := Nat.mul_div_cancel' hpk_dvd
          change p ^ k * m = n at this
          rw [hm0, Nat.mul_zero] at this
          exact hn this.symm
        have hpk_gt1 : 1 < p ^ k := by
          have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
          have h2 := hpp.one_lt
          omega
        have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hpk_gt1
        have hm_div : ∀ q, IsPrime q → k ∣ natVal q m := by
          intro q hqq
          rw [natVal_div hqq hn hpk_dvd, natVal_pow hqq hpp.ne_zero]
          by_cases hqp : q = p
          · subst hqp
            rw [natVal_prime_self hqq, Nat.mul_one]
            exact Nat.dvd_sub (hdiv q hqq) (Nat.dvd_refl k)
          · have hqv : natVal q p = 0 := by
              rw [natVal_eq_zero_iff hqq.two_le hpp.ne_zero]
              intro hdivq
              exact hqp (hqq.eq_of_dvd hpp hdivq)
            rw [hqv, Nat.mul_zero, Nat.sub_zero]
            exact hdiv q hqq
        rcases ih m hm_lt hm_ne hm_div with ⟨r, hr⟩
        refine ⟨p * r, ?_⟩
        rw [Nat.mul_pow, hr]
        exact Nat.mul_div_cancel' hpk_dvd

theorem nat_gcd_pow (m n k : Nat) :
    Nat.gcd (m ^ k) (n ^ k) = (Nat.gcd m n) ^ k := by
  by_cases hk : k = 0
  · subst hk; simp
  by_cases hm : m = 0
  · subst hm; rw [Nat.zero_pow (by omega)]; simp
  by_cases hn : n = 0
  · subst hn; rw [Nat.zero_pow (by omega)]; simp
  have hmk : m ^ k ≠ 0 := nat_pow_ne_zero k hm
  have hnk : n ^ k ≠ 0 := nat_pow_ne_zero k hn
  have hL : Nat.gcd (m ^ k) (n ^ k) ≠ 0 := by
    intro h0; exact hmk (Nat.gcd_eq_zero_iff.mp h0).1
  have hR : (Nat.gcd m n) ^ k ≠ 0 := by
    apply nat_pow_ne_zero
    intro h0; exact hm (Nat.gcd_eq_zero_iff.mp h0).1
  apply eq_of_natVal_eq hL hR
  intro p hp
  have hgn : Nat.gcd m n ≠ 0 := by
    intro h0; exact hm (Nat.gcd_eq_zero_iff.mp h0).1
  rw [natVal_gcd hp.two_le hmk hnk, natVal_pow hp hgn,
      natVal_pow hp hm, natVal_pow hp hn, natVal_gcd hp.two_le hm hn,
      mul_min_left]

/-! ### Integer valuations and extended valuations `EVal` -/

/-- `p`-adic valuation on nonzero integers (via `z.natAbs`). -/
def intVal (p : Nat) (z : Int) : Nat := natVal p z.natAbs

theorem intVal_zero (p : Nat) : intVal p 0 = 0 := by simp [intVal, natVal_zero]

theorem intVal_neg (p : Nat) (z : Int) : intVal p (-z) = intVal p z := by
  simp [intVal]

theorem int_pow_dvd_iff_le_intVal {p : Nat} {z : Int} {k : Nat}
    (hp : 2 ≤ p) (hz : z ≠ 0) :
    (p : Int) ^ k ∣ z ↔ k ≤ intVal p z := by
  have hzAbs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  rw [← Int.natCast_pow, Int.ofNat_dvd_left]
  exact pow_dvd_iff_le_natVal hp hzAbs

theorem intVal_eq_iff {p : Nat} {z : Int} {k : Nat}
    (hp : 2 ≤ p) (hz : z ≠ 0) :
    intVal p z = k ↔ (p : Int) ^ k ∣ z ∧ ¬ (p : Int) ^ (k + 1) ∣ z := by
  have hzAbs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  simpa [intVal, ← Int.natCast_pow, Int.ofNat_dvd_left] using
    natVal_eq_iff (p := p) (n := z.natAbs) (k := k) hp hzAbs

theorem intVal_eq_zero_iff {p : Nat} {z : Int} (hp : 2 ≤ p) (hz : z ≠ 0) :
    intVal p z = 0 ↔ ¬ (p : Int) ∣ z := by
  have h := intVal_eq_iff hp hz (k := 0)
  simpa [Int.pow_zero, Int.pow_one] using h

theorem intVal_mul {p : Nat} {a b : Int} (hp : IsPrime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    intVal p (a * b) = intVal p a + intVal p b := by
  simp only [intVal, Int.natAbs_mul]
  exact natVal_mul hp (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)

theorem intVal_pow {p : Nat} {a : Int} {k : Nat} (hp : IsPrime p) (ha : a ≠ 0) :
    intVal p (a ^ k) = k * intVal p a := by
  simp only [intVal, Int.natAbs_pow]
  exact natVal_pow hp (Int.natAbs_ne_zero.mpr ha)

theorem intVal_gcd {p : Nat} {a b : Int} (hp : 2 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0) :
    natVal p (Int.gcd a b) = min (intVal p a) (intVal p b) := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs]
  exact natVal_gcd hp (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)

theorem intVal_div {p : Nat} {a b : Int} (hp : IsPrime p) (ha : a ≠ 0) (hba : b ∣ a) :
    intVal p (a / b) = intVal p a - intVal p b := by
  have hb : b ≠ 0 := by
    intro h0; subst h0; exact ha (Int.zero_dvd.mp hba)
  have hdiv : a / b ≠ 0 := by
    intro h0
    have := Int.ediv_mul_cancel hba
    rw [h0, Int.zero_mul] at this
    exact ha this.symm
  have hmul := Int.ediv_mul_cancel hba
  have hv := intVal_mul hp hdiv hb
  rw [hmul] at hv
  omega

/-- Extended valuation type `ℕ ∪ {∞}` for exact handling of zero coordinates (`v_p(0) = ∞`). -/
inductive EVal : Type where
  | fin (n : Nat) : EVal
  | infty : EVal
  deriving DecidableEq, Repr

namespace EVal

def le : EVal → EVal → Prop
  | .fin a, .fin b => a ≤ b
  | _, .infty => True
  | .infty, .fin _ => False

def lt : EVal → EVal → Prop
  | .fin a, .fin b => a < b
  | .fin _, .infty => True
  | .infty, _ => False

def min : EVal → EVal → EVal
  | .fin a, .fin b => .fin (Nat.min a b)
  | x, .infty => x
  | .infty, y => y

def add : EVal → EVal → EVal
  | .fin a, .fin b => .fin (a + b)
  | _, _ => .infty

def minNat (k : Nat) : EVal → Nat
  | .fin v => Nat.min k v
  | .infty => k

@[simp] theorem minNat_fin (k v : Nat) : minNat k (.fin v) = Nat.min k v := rfl
@[simp] theorem minNat_infty (k : Nat) : minNat k .infty = k := rfl
@[simp] theorem add_fin (a b : Nat) : add (.fin a) (.fin b) = .fin (a + b) := rfl
@[simp] theorem min_fin (a b : Nat) : min (.fin a) (.fin b) = .fin (Nat.min a b) := rfl
@[simp] theorem min_infty_right (x : EVal) : min x .infty = x := by cases x <;> rfl
@[simp] theorem min_infty_left (x : EVal) : min .infty x = x := by cases x <;> rfl
@[simp] theorem le_fin_fin (a b : Nat) : le (.fin a) (.fin b) ↔ a ≤ b := Iff.rfl
@[simp] theorem le_infty_right (x : EVal) : le x .infty := by cases x <;> trivial
@[simp] theorem lt_fin_fin (a b : Nat) : lt (.fin a) (.fin b) ↔ a < b := Iff.rfl
@[simp] theorem lt_fin_infty (a : Nat) : lt (.fin a) .infty := trivial

end EVal

/-- Extended `p`-adic valuation of an integer (`eVal p 0 = ∞`). -/
def eVal (p : Nat) (z : Int) : EVal :=
  if z = 0 then .infty else .fin (intVal p z)

theorem eVal_zero (p : Nat) : eVal p 0 = .infty := by simp [eVal]

theorem eVal_of_ne_zero {p : Nat} {z : Int} (hz : z ≠ 0) :
    eVal p z = .fin (intVal p z) := by
  simp [eVal, hz]

theorem eVal_ge_fin_iff_pow_dvd {p k : Nat} {z : Int} (hp : 2 ≤ p) :
    EVal.le (.fin k) (eVal p z) ↔ (p : Int) ^ k ∣ z := by
  by_cases hz : z = 0
  · subst hz; simp [eVal]
  · rw [eVal_of_ne_zero hz, EVal.le_fin_fin, int_pow_dvd_iff_le_intVal hp hz]

theorem eVal_eq_fin_zero_iff {p : Nat} {z : Int} (hp : 2 ≤ p) :
    eVal p z = .fin 0 ↔ ¬ (p : Int) ∣ z := by
  by_cases hz : z = 0
  · subst hz; simp [eVal]
  · rw [eVal_of_ne_zero hz]
    constructor
    · intro h
      have h0 : intVal p z = 0 := EVal.fin.inj h
      exact (intVal_eq_zero_iff hp hz).mp h0
    · intro h
      rw [(intVal_eq_zero_iff hp hz).mpr h]

theorem eVal_minNat_eq {p k : Nat} {z : Int} (hp : 2 ≤ p) :
    EVal.minNat k (eVal p z) = natVal p (Int.gcd z ((p : Int) ^ k)) := by
  by_cases hz : z = 0
  · subst hz
    rw [eVal_zero, EVal.minNat_infty, Int.gcd_zero_left]
    have hpk : ((p : Int) ^ k).natAbs = p ^ k := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [hpk, natVal_pow_ge hp]
  · rw [eVal_of_ne_zero hz, EVal.minNat_fin]
    have hpk : ((p : Int) ^ k) ≠ 0 := int_pow_ne_zero k (by omega)
    rw [intVal_gcd hp hz hpk]
    have hval : intVal p ((p : Int) ^ k) = k := by
      simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]
      exact natVal_pow_ge hp
    rw [hval, Nat.min_comm]

theorem eVal_mul {p : Nat} {a b : Int} (hp : IsPrime p) :
    eVal p (a * b) = EVal.add (eVal p a) (eVal p b) := by
  by_cases ha : a = 0
  · subst ha; simp [eVal, EVal.add]
  by_cases hb : b = 0
  · subst hb; simp [eVal, EVal.add]
  have hab : a * b ≠ 0 := Int.mul_ne_zero ha hb
  rw [eVal_of_ne_zero hab, eVal_of_ne_zero ha, eVal_of_ne_zero hb,
      EVal.add_fin, intVal_mul hp ha hb]

theorem eVal_gcd {p : Nat} {a b : Int} (hp : 2 ≤ p) (h : a ≠ 0 ∨ b ≠ 0) :
    .fin (natVal p (Int.gcd a b)) = EVal.min (eVal p a) (eVal p b) := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := h.resolve_left (fun h0 => h0 rfl)
    rw [eVal_zero, EVal.min_infty_left, eVal_of_ne_zero hb, Int.gcd_zero_left]
    rfl
  by_cases hb : b = 0
  · subst hb
    rw [eVal_zero, EVal.min_infty_right, eVal_of_ne_zero ha, Int.gcd_zero_right]
    rfl
  rw [eVal_of_ne_zero ha, eVal_of_ne_zero hb, EVal.min_fin, intVal_gcd hp ha hb]

/-- Strict ultrametric valuation lemma: if `eVal p a < eVal p b` and `a ≠ 0`, then `a + b ≠ 0` and `eVal p (a + b) = eVal p a`. -/
theorem eVal_add_eq_left_of_lt {p : Nat} {a b : Int} (hp : 2 ≤ p)
    (ha : a ≠ 0) (hlt : EVal.lt (eVal p a) (eVal p b)) :
    a + b ≠ 0 ∧ eVal p (a + b) = eVal p a := by
  by_cases hb : b = 0
  · subst hb; simp [ha]
  rw [eVal_of_ne_zero ha, eVal_of_ne_zero hb, EVal.lt_fin_fin] at hlt
  let k := intVal p a
  have hka : (p : Int) ^ k ∣ a := (int_pow_dvd_iff_le_intVal hp ha).mpr (Nat.le_refl k)
  have hna : ¬ (p : Int) ^ (k + 1) ∣ a := ((intVal_eq_iff hp ha).mp rfl).2
  have hkb : (p : Int) ^ (k + 1) ∣ b := (int_pow_dvd_iff_le_intVal hp hb).mpr hlt
  have hkdvd_b : (p : Int) ^ k ∣ b :=
    Int.dvd_trans (by
      rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
      exact Nat.pow_dvd_pow p (Nat.le_succ k)) hkb
  have hsum_ne : a + b ≠ 0 := by
    intro h0
    have hba : a = -b := by omega
    apply hna
    rw [hba]
    exact Int.dvd_neg.mpr hkb
  refine ⟨hsum_ne, ?_⟩
  rw [eVal_of_ne_zero hsum_ne, eVal_of_ne_zero ha]
  congr 1
  rw [intVal_eq_iff hp hsum_ne]
  refine ⟨Int.dvd_add hka hkdvd_b, ?_⟩
  intro hsucc
  apply hna
  have : a = (a + b) - b := by omega
  rw [this]
  exact Int.dvd_sub hsucc hkb

theorem eVal_sub_eq_left_of_lt {p : Nat} {a b : Int} (hp : 2 ≤ p)
    (ha : a ≠ 0) (hlt : EVal.lt (eVal p a) (eVal p b)) :
    a - b ≠ 0 ∧ eVal p (a - b) = eVal p a := by
  have hb : eVal p (-b) = eVal p b := by
    by_cases h0 : b = 0
    · subst h0; simp
    · simp [eVal, h0, intVal_neg]
  rw [Int.sub_eq_add_neg]
  apply eVal_add_eq_left_of_lt hp ha
  simpa [hb] using hlt

theorem int_gcd_mul_left (t : Nat) (x y : Int) :
    Int.gcd (t * x) (t * y) = t * Int.gcd x y := by
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.gcd_mul_left t x.natAbs y.natAbs

theorem int_gcd_eq_of_dvd_iff {a b c d : Int}
    (h : ∀ g : Int, (g ∣ a ∧ g ∣ b) ↔ (g ∣ c ∧ g ∣ d)) :
    Int.gcd a b = Int.gcd c d := by
  apply Nat.dvd_antisymm
  · have hl : ((Int.gcd a b : Int) ∣ c ∧ (Int.gcd a b : Int) ∣ d) :=
      (h (Int.gcd a b : Int)).mp ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩
    exact Int.dvd_gcd hl.1 hl.2
  · have hr : ((Int.gcd c d : Int) ∣ a ∧ (Int.gcd c d : Int) ∣ b) :=
      (h (Int.gcd c d : Int)).mpr ⟨Int.gcd_dvd_left c d, Int.gcd_dvd_right c d⟩
    exact Int.dvd_gcd hr.1 hr.2

end QuadraticPowerContent
