import QuadraticPowerContent.GCDIdentity

/-!
# Local Valuation Dichotomy and All-or-Nothing Law (L0, L1, P2)

Formalizes:
* `L1` (`local_y_saturation`, `local_y_saturation_local`): `p ∤ Δ`, `p^L ∣ A`, `p^L ∣ B`, `p ∣ y → p^L ∣ y`
  (includes `p = 2` when `Δ` is odd, without dividing by `2`).
* `L0` (`local_valuation_dichotomy`): `v_p(gcd x y) ∈ {0, min (v_p A) (v_p B)}`.
* `P2` (`local_all_or_nothing`) and its universal sharpness construction `(2 ± i)^(k*e)`.
* Local/global maximality predicates `LocallyMaximalAt`, `MaximalOrder`, `NonSquareDisc`
  and non-divisibility by `p^2` at ramified maximal primes (including wild `p = 2`).
-/

namespace QuadraticPowerContent

/-- **L1 (Localized form)**: under local primitivity `¬ p ∣ gcd a b` and `¬ p ∣ gcd c d`,
if `p ∤ Δ`, `p^L ∣ A`, `p^L ∣ B`, and `p ∣ y`, then `p^L ∣ y`. Valid at `p = 2` when `Δ` is odd. -/
theorem local_y_saturation_local (T D a b c d : Int) (p L : Nat)
    (hp : IsPrime p) (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hdisc : ¬ (p : Int) ∣ disc T D)
    (hA : (p : Int) ^ L ∣ qNorm T D a b)
    (hB : (p : Int) ^ L ∣ qNorm T D c d)
    (hy : (p : Int) ∣ compY T a b c d) :
    (p : Int) ^ L ∣ compY T a b c d := by
  cases L with
  | zero => simp
  | succ L' =>
      have hp_dvd_pow : (p : Int) ∣ (p : Int) ^ (L' + 1) := by
        rw [← Int.natCast_pow, Int.ofNat_dvd, Nat.pow_succ]
        exact Nat.dvd_mul_left p _
      have hpA : (p : Int) ∣ qNorm T D a b := Int.dvd_trans hp_dvd_pow hA
      have hpB : (p : Int) ∣ qNorm T D c d := Int.dvd_trans hp_dvd_pow hB
      have hpb : ¬ (p : Int) ∣ b := not_dvd_snd_of_locallyPrimitive_of_dvd_norm hp hab hpA
      have hpd : ¬ (p : Int) ∣ d := not_dvd_snd_of_locallyPrimitive_of_dvd_norm hp hcd hpB
      have hp_lin : ¬ (p : Int) ∣ 2 * a + T * b := by
        intro hdiv
        have hsq : (p : Int) ∣ (2 * a + T * b) ^ 2 := by
          rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_mul_of_dvd_left hdiv
        rw [disc_identity T D a b] at hsq
        have h4A : (p : Int) ∣ 4 * qNorm T D a b := Int.dvd_mul_of_dvd_right hpA
        have hDb2 : (p : Int) ∣ disc T D * b ^ 2 := by
          have heq : disc T D * b ^ 2 = (4 * qNorm T D a b + disc T D * b ^ 2) - 4 * qNorm T D a b := by
            omega
          rw [heq]
          exact Int.dvd_sub hsq h4A
        rcases hp.dvd_mul_int hDb2 with hpd' | hpb2
        · exact hdisc hpd'
        · exact hpb (hp.dvd_pow_int hpb2)
      let z := a * d - b * c
      have hpz : ¬ (p : Int) ∣ z := by
        intro hz
        have hsum : (p : Int) ∣ compY T a b c d + z := Int.dvd_add hy hz
        rw [sum_compY_complementary] at hsum
        rcases hp.dvd_mul_int hsum with hpd' | hplin'
        · exact hpd hpd'
        · exact hp_lin hplin'
      have hprod : (p : Int) ^ (L' + 1) ∣ compY T a b c d * z := by
        rw [complementary_id]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hA) (Int.dvd_mul_of_dvd_right hB)
      have hpz_nat : ¬ p ∣ z.natAbs := fun h => hpz (Int.ofNat_dvd_left.mpr h)
      have hcop : Nat.Coprime (p ^ (L' + 1)) z.natAbs :=
        (hp.coprime_iff_not_dvd.mpr hpz_nat).pow_left (L' + 1)
      have hprod_nat : p ^ (L' + 1) ∣ (compY T a b c d).natAbs * z.natAbs := by
        rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left, Int.natCast_pow]
        exact hprod
      rw [← Int.natCast_pow, Int.ofNat_dvd_left]
      exact hcop.dvd_of_dvd_mul_right hprod_nat

/-- **L1 (Primitive form)**: `p ∤ Δ`, `p^L ∣ A`, `p^L ∣ B`, `p ∣ y → p^L ∣ y`. -/
theorem local_y_saturation (T D a b c d : Int) (p L : Nat)
    (hp : IsPrime p) (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hdisc : ¬ (p : Int) ∣ disc T D)
    (hA : (p : Int) ^ L ∣ qNorm T D a b)
    (hB : (p : Int) ^ L ∣ qNorm T D c d)
    (hy : (p : Int) ∣ compY T a b c d) :
    (p : Int) ^ L ∣ compY T a b c d := by
  have hab' : ¬ p ∣ Int.gcd a b := by rw [hab]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hcd' : ¬ p ∣ Int.gcd c d := by rw [hcd]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  exact local_y_saturation_local T D a b c d p L hp hab' hcd' hdisc hA hB hy

/-- **L0 (Fundamental Local Valuation Dichotomy)**:
For nonzero norms `A, B`, primitive inputs `(a,b), (c,d)`, and prime `p ∤ Δ`,
`v_p(gcd x y) ∈ {0, min (v_p A) (v_p B)}`. Includes `p = 2` when `Δ` is odd. -/
theorem local_valuation_dichotomy (T D a b c d : Int) (p : Nat)
    (hp : IsPrime p) (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hdisc : ¬ (p : Int) ∣ disc T D)
    (hA : qNorm T D a b ≠ 0) (hB : qNorm T D c d ≠ 0) :
    let A := qNorm T D a b
    let B := qNorm T D c d
    let x := compX D a b c d
    let y := compY T a b c d
    natVal p (Int.gcd x y) = 0 ∨
      natVal p (Int.gcd x y) = min (intVal p A) (intVal p B) := by
  intro A B x y
  have hab' : ¬ p ∣ Int.gcd a b := by rw [hab]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hcd' : ¬ p ∣ Int.gcd c d := by rw [hcd]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hg := local_gcd_identity_val T D a b c d p hp hab' hcd' hA hB
  by_cases hy : (p : Int) ∣ y
  · right
    let M := min (intVal p A) (intVal p B)
    have hAM : (p : Int) ^ M ∣ A := (int_pow_dvd_iff_le_intVal hp.two_le hA).mpr (Nat.min_le_left _ _)
    have hBM : (p : Int) ^ M ∣ B := (int_pow_dvd_iff_le_intVal hp.two_le hB).mpr (Nat.min_le_right _ _)
    have hyM : (p : Int) ^ M ∣ y := local_y_saturation T D a b c d p M hp hab hcd hdisc hAM hBM hy
    have hge : EVal.le (.fin M) (eVal p y) := (eVal_ge_fin_iff_pow_dvd hp.two_le).mpr hyM
    have hminNat : ∀ v : Nat, v ≤ M → EVal.minNat v (eVal p y) = v := by
      intro v hv
      cases hy0 : eVal p y with
      | infty => rfl
      | fin vy =>
          rw [hy0, EVal.le_fin_fin] at hge
          rw [EVal.minNat_fin]
          exact Nat.min_eq_left (Nat.le_trans hv hge)
    by_cases hle : intVal p A ≤ intVal p B
    · have hminEq : min (intVal p A) (intVal p B) = intVal p A := Nat.min_eq_left hle
      rw [hg.1, hminNat (intVal p A) (by omega), hminEq]
    · have hminEq : min (intVal p A) (intVal p B) = intVal p B := Nat.min_eq_right (Nat.le_of_not_ge hle)
      rw [hg.2, hminNat (intVal p B) (by omega), hminEq]
  · left
    have hy0 : eVal p y = .fin 0 := (eVal_eq_fin_zero_iff hp.two_le).mpr hy
    rw [hg.1, hy0, EVal.minNat_fin]
    exact Nat.min_zero _

/-- **P2 (Local All-or-Nothing Law)**:
If `k ≥ 2`, `e ≥ 1`, `p` is prime with `p ∤ Δ`, `p^e ∣ gcd m n`, and primitive inputs
have signed norms `|A| = m^k`, `|B| = n^k`, then `¬ p ∣ y ∨ p^(k*e) ∣ y`. -/
theorem local_all_or_nothing (T D a b c d : Int) (k p e m n : Nat)
    (_hk : 2 ≤ k) (_he : 1 ≤ e) (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrime p) (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hdisc : ¬ (p : Int) ∣ disc T D)
    (hA : (qNorm T D a b).natAbs = m ^ k)
    (hB : (qNorm T D c d).natAbs = n ^ k)
    (hpe : (p : Int) ^ e ∣ (Nat.gcd m n : Int)) :
    ¬ (p : Int) ∣ compY T a b c d ∨ (p : Int) ^ (k * e) ∣ compY T a b c d := by
  by_cases hy : (p : Int) ∣ compY T a b c d
  · right
    have hpe_nat : p ^ e ∣ Nat.gcd m n := by
      rw [← Int.ofNat_dvd, Int.natCast_pow]; exact hpe
    have hpm : p ^ e ∣ m := Nat.dvd_trans hpe_nat (Nat.gcd_dvd_left m n)
    have hpn : p ^ e ∣ n := Nat.dvd_trans hpe_nat (Nat.gcd_dvd_right m n)
    have hA_pow : (p : Int) ^ (k * e) ∣ qNorm T D a b := by
      rcases hpm with ⟨u, hu⟩
      rw [← Int.natCast_pow, Int.ofNat_dvd_left, hA, hu, Nat.mul_pow, Nat.mul_comm k e, Nat.pow_mul]
      exact Nat.dvd_mul_right _ _
    have hB_pow : (p : Int) ^ (k * e) ∣ qNorm T D c d := by
      rcases hpn with ⟨v, hv⟩
      rw [← Int.natCast_pow, Int.ofNat_dvd_left, hB, hv, Nat.mul_pow, Nat.mul_comm k e, Nat.pow_mul]
      exact Nat.dvd_mul_right _ _
    have _ := hm; have _ := hn
    exact local_y_saturation T D a b c d p (k * e) hp hab hcd hdisc hA_pow hB_pow hy
  · exact Or.inl hy

/-- Recursive Gaussian power `(a + b*i)^n` in `Z[i]` (`T = 0, D = 1`). -/
def gaussianPow (α : QPair) : Nat → QPair
  | 0 => QPair.one
  | n + 1 => α.mul 0 1 (gaussianPow α n)

theorem gaussianPow_norm (α : QPair) (n : Nat) :
    (gaussianPow α n).norm 0 1 = (α.norm 0 1) ^ n := by
  induction n with
  | zero => simp [gaussianPow, QPair.one, QPair.norm, qNorm]
  | succ n ih =>
      rw [gaussianPow, QPair.norm_mul, ih, Int.pow_succ]
      rw [Int.mul_comm]

theorem gaussianPow_conj (α : QPair) (n : Nat) :
    gaussianPow (α.conj 0) n = (gaussianPow α n).conj 0 := by
  induction n with
  | zero => simp [gaussianPow, QPair.one, QPair.conj]
  | succ n ih =>
      simp only [gaussianPow, ih]
      let u := α
      let v := gaussianPow α n
      change (u.conj 0).mul 0 1 (v.conj 0) = (u.mul 0 1 v).conj 0
      cases u; cases v
      simp only [QPair.conj, QPair.mul, compX, compY]
      congr 1 <;> grind

theorem gaussianPow_mul_conj_self (α : QPair) (n : Nat) :
    (gaussianPow α n).mul 0 1 (gaussianPow (α.conj 0) n) = ⟨(α.norm 0 1) ^ n, 0⟩ := by
  rw [gaussianPow_conj, QPair.mul_conj_self, gaussianPow_norm]

theorem gaussianPow_two_plus_i_primitive (n : Nat) :
    (gaussianPow ⟨2, 1⟩ n).Primitive := by
  let γ := gaussianPow ⟨2, 1⟩ n
  change γ.content = 1
  apply Nat.dvd_antisymm _ (Nat.one_dvd _)
  apply Classical.byContradiction
  intro hnot
  have hne1 : γ.content ≠ 1 := fun h1 => hnot (by rw [h1]; exact Nat.dvd_refl 1)
  have hnorm : γ.norm 0 1 = 5 ^ n := by
    change (gaussianPow ⟨2, 1⟩ n).norm 0 1 = 5 ^ n
    rw [gaussianPow_norm]
    have h21 : (⟨2, 1⟩ : QPair).norm 0 1 = 5 := by simp [QPair.norm, qNorm]
    rw [h21]
  have hcontent_ne0 : γ.content ≠ 0 := by
    intro h0
    have hγ0 := (QPair.content_eq_zero_iff γ).mp h0
    have hn0 : γ.norm 0 1 = 0 := by rw [hγ0]; simp [QPair.zero, QPair.norm, qNorm]
    rw [hnorm] at hn0
    exact int_pow_ne_zero n (by decide) hn0
  rcases exists_prime_dvd hcontent_ne0 hne1 with ⟨p, hpp, hpg⟩
  have hpa : (p : Int) ∣ γ.a := Int.dvd_trans (Int.ofNat_dvd.mpr hpg) (Int.gcd_dvd_left _ _)
  have hpb : (p : Int) ∣ γ.b := Int.dvd_trans (Int.ofNat_dvd.mpr hpg) (Int.gcd_dvd_right _ _)
  have hp_norm : (p : Int) ∣ γ.norm 0 1 := by
    change (p : Int) ∣ γ.a ^ 2 + 0 * γ.a * γ.b + 1 * γ.b ^ 2
    have ha2 : γ.a ^ 2 = γ.a * γ.a := by grind
    have hb2 : γ.b ^ 2 = γ.b * γ.b := by grind
    rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.one_mul, ha2, hb2]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left hpa) (Int.dvd_mul_of_dvd_left hpb)
  rw [hnorm] at hp_norm
  have hp5 : (p : Int) ∣ 5 := hpp.dvd_pow_int hp_norm
  have hp_eq5 : p = 5 := hpp.eq_of_dvd isPrime_five (Int.ofNat_dvd.mp hp5)
  subst hp_eq5
  have hinv : ∀ m : Nat, ¬ (5 : Int) ∣ (gaussianPow ⟨2, 1⟩ m).a + 2 * (gaussianPow ⟨2, 1⟩ m).b := by
    intro m
    induction m with
    | zero =>
        simp [gaussianPow, QPair.one]
    | succ m ih =>
        let z := gaussianPow ⟨2, 1⟩ m
        have hstep : (gaussianPow ⟨2, 1⟩ (m + 1)).a + 2 * (gaussianPow ⟨2, 1⟩ (m + 1)).b =
            4 * (z.a + 2 * z.b) - 5 * z.b := by
          simp only [gaussianPow, QPair.mul, compX, compY]
          change (2 * z.a - 1 * 1 * z.b) + 2 * (2 * z.b + 1 * z.a + 0 * 1 * z.b) = 4 * (z.a + 2 * z.b) - 5 * z.b
          grind
        rw [hstep]
        intro hdiv
        have h4 : (5 : Int) ∣ 4 * (z.a + 2 * z.b) := by
          have heq2 : 4 * (z.a + 2 * z.b) = (4 * (z.a + 2 * z.b) - 5 * z.b) + 5 * z.b := by omega
          rw [heq2]; exact Int.dvd_add hdiv (Int.dvd_mul_right 5 _)
        rcases isPrime_five.dvd_mul_int h4 with h54 | h5z
        · cases h54 with | intro k hk => omega
        · exact ih h5z
  exact hinv n (Int.dvd_add hpa (Int.dvd_mul_of_dvd_right hpb))

/-- **P2 Sharpness Witness**: for all `k ≥ 1, e ≥ 1` in `Z[i]`,
`α = (2+i)^(ke)` and `β = (2-i)^(ke)` are primitive with norms `(5^e)^k`,
and their product equals `(5^(k*e), 0)` of content `5^(k*e)`. -/
theorem P2_sharpness (k e : Nat) :
    let α := gaussianPow ⟨2, 1⟩ (k * e)
    let β := gaussianPow (QPair.conj 0 ⟨2, 1⟩) (k * e)
    α.Primitive ∧ β.Primitive ∧
    α.norm 0 1 = ((5 ^ e : Int) ^ k) ∧
    β.norm 0 1 = ((5 ^ e : Int) ^ k) ∧
    α.mul 0 1 β = ⟨5 ^ (k * e), 0⟩ ∧
    (α.mul 0 1 β).content = 5 ^ (k * e) := by
  intro α β
  have hα := gaussianPow_two_plus_i_primitive (k * e)
  have hβ_eq : β = α.conj 0 := gaussianPow_conj ⟨2, 1⟩ (k * e)
  have hβ : β.Primitive := by
    rw [hβ_eq]; change (α.conj 0).content = 1
    rw [QPair.content_conj]; exact hα
  have hnorm_base : (⟨2, 1⟩ : QPair).norm 0 1 = 5 := by simp [QPair.norm, qNorm]
  have hnormα : α.norm 0 1 = (5 ^ e : Int) ^ k := by
    change (gaussianPow ⟨2, 1⟩ (k * e)).norm 0 1 = _
    rw [gaussianPow_norm, hnorm_base, Nat.mul_comm k e, Int.pow_mul]
  have hnormβ : β.norm 0 1 = (5 ^ e : Int) ^ k := by
    rw [hβ_eq, QPair.norm_conj]; exact hnormα
  have hmul : α.mul 0 1 β = ⟨5 ^ (k * e), 0⟩ := by
    have hm := gaussianPow_mul_conj_self ⟨2, 1⟩ (k * e)
    rw [hnorm_base] at hm; exact hm
  have hcont : (α.mul 0 1 β).content = 5 ^ (k * e) := by
    rw [hmul, QPair.content, Int.gcd_zero_right]
    rw [Int.natAbs_pow]; rfl
  exact ⟨hα, hβ, hnormα, hnormβ, hmul, hcont⟩

/-! ### Local maximality and integral-domain predicates -/

/-- Quadratic order `(1, θ)` with `θ^2 - Tθ + D = 0` is locally maximal at prime `p`
iff `p^2 ∤ disc` (for odd `p`) or `disc` is odd / `8, 12 mod 16` (for `p = 2`). -/
def LocallyMaximalAt (T D : Int) (p : Nat) : Prop :=
  if p = 2 then
    ¬ (2 : Int) ∣ disc T D ∨ disc T D % 16 = 8 ∨ disc T D % 16 = 12
  else
    ¬ ((p : Int) ^ 2 ∣ disc T D)

def MaximalOrder (T D : Int) : Prop :=
  ∀ p : Nat, IsPrime p → LocallyMaximalAt T D p

def NonSquareDisc (T D : Int) : Prop :=
  ¬ ∃ s : Int, s ^ 2 = disc T D

/-- In a locally maximal order at a ramified prime `p ∣ Δ`, a locally primitive
element cannot have norm divisible by `p^2` (covers odd `p` and wild `p = 2`). -/
theorem not_sq_dvd_norm_of_locallyMaximal {T D a b : Int} {p : Nat}
    (hp : IsPrime p) (hmax : LocallyMaximalAt T D p)
    (hprim : ¬ p ∣ Int.gcd a b) (hdisc : (p : Int) ∣ disc T D) :
    ¬ (p : Int) ^ 2 ∣ qNorm T D a b := by
  intro hsq
  have hp_dvd_sq : (p : Int) ∣ (p : Int) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_mul_left _ _
  have hpA : (p : Int) ∣ qNorm T D a b := Int.dvd_trans hp_dvd_sq hsq
  have hpb : ¬ (p : Int) ∣ b := not_dvd_snd_of_locallyPrimitive_of_dvd_norm hp hprim hpA
  by_cases hp2 : p = 2
  · subst hp2
    simp only [LocallyMaximalAt, ite_true] at hmax
    rcases hmax with hodd | hmod
    · exact hodd hdisc
    · have h2T : (2 : Int) ∣ T := by
        have hT2 : (2 : Int) ∣ T ^ 2 := by
          have heq : T ^ 2 = disc T D + 4 * D := by simp [disc]
          rw [heq]
          exact Int.dvd_add hdisc (Int.dvd_mul_of_dvd_left (by decide : (2 : Int) ∣ 4))
        exact isPrime_two.dvd_pow_int hT2
      rcases h2T with ⟨t', ht'⟩
      have hdisc_eq : disc T D = 4 * (t' ^ 2 - D) := by
        simp only [disc, ht']; grind
      have hA_eq : qNorm T D a b = a ^ 2 + 2 * t' * a * b + D * b ^ 2 := by
        simp only [qNorm, ht']
      have hsq_rel : (a + t' * b) ^ 2 = qNorm T D a b + (t' ^ 2 - D) * b ^ 2 := by
        rw [hA_eq]; grind
      rcases hsq with ⟨q, hq⟩
      have hb_odd : b % 2 = 1 := by
        have hnd : b % 2 ≠ 0 := fun h0 => hpb (Int.dvd_of_emod_eq_zero h0)
        omega
      have hb2_mod4 : (b ^ 2) % 4 = 1 := by
        have hb_eq : b = 2 * (b / 2) + 1 := by omega
        have heq : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by rw [hb_eq]; grind
        omega
      have htd_mod4 : (t' ^ 2 - D) % 4 = 2 ∨ (t' ^ 2 - D) % 4 = 3 := by
        rw [hdisc_eq] at hmod
        rcases hmod with h8 | h12 <;> omega
      have hprod_mod4 : ((t' ^ 2 - D) * b ^ 2) % 4 = 2 ∨ ((t' ^ 2 - D) * b ^ 2) % 4 = 3 := by
        have hdiv : b ^ 2 = 4 * (b ^ 2 / 4) + 1 := by omega
        have heq : (t' ^ 2 - D) * b ^ 2 = 4 * ((t' ^ 2 - D) * (b ^ 2 / 4)) + (t' ^ 2 - D) := by
          rw [hdiv]; grind
        rcases htd_mod4 with h2 | h3 <;> omega
      have hlhs_mod4 : ((a + t' * b) ^ 2) % 4 = 0 ∨ ((a + t' * b) ^ 2) % 4 = 1 := by
        let s := a + t' * b
        have hs : s % 2 = 0 ∨ s % 2 = 1 := by omega
        rcases hs with h0 | h1
        · have hs2 : s = 2 * (s / 2) := by omega
          have heq : s ^ 2 = 4 * ((s / 2) ^ 2) := by rw [hs2]; grind
          left; change s ^ 2 % 4 = 0; omega
        · have hs2 : s = 2 * (s / 2) + 1 := by omega
          have heq : s ^ 2 = 4 * ((s / 2) ^ 2 + (s / 2)) + 1 := by rw [hs2]; grind
          right; change s ^ 2 % 4 = 1; omega
      have hA_mod4 : qNorm T D a b % 4 = 0 := by rw [hq]; omega
      rw [hsq_rel] at hlhs_mod4
      have hrhs_mod4 : (qNorm T D a b + (t' ^ 2 - D) * b ^ 2) % 4 = 2 ∨
          (qNorm T D a b + (t' ^ 2 - D) * b ^ 2) % 4 = 3 := by
        rcases hprod_mod4 with h2 | h3 <;> omega
      omega
  · simp only [LocallyMaximalAt, hp2, ite_false] at hmax
    have hp2_lin : (p : Int) ∣ 2 * a + T * b := by
      have hsq_lin : (p : Int) ∣ (2 * a + T * b) ^ 2 := by
        rw [disc_identity T D a b]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_right hpA) (Int.dvd_mul_of_dvd_left hdisc)
      exact hp.dvd_pow_int hsq_lin
    have hsq_lhs : (p : Int) ^ 2 ∣ (2 * a + T * b) ^ 2 := by
      rcases hp_lin_step : hp2_lin with ⟨w, hw⟩
      -- Wait, simplify using hw
      rw [hw, Int.mul_pow]
      exact Int.dvd_mul_right _ _
    rw [disc_identity T D a b] at hsq_lhs
    have h4A : (p : Int) ^ 2 ∣ 4 * qNorm T D a b := Int.dvd_mul_of_dvd_right hsq
    have hDb2 : (p : Int) ^ 2 ∣ disc T D * b ^ 2 := by
      have heq : disc T D * b ^ 2 = (4 * qNorm T D a b + disc T D * b ^ 2) - 4 * qNorm T D a b := by
        omega
      rw [heq]; exact Int.dvd_sub hsq_lhs h4A
    have hpb_nat : ¬ p ∣ b.natAbs := fun h => hpb (Int.ofNat_dvd_left.mpr h)
    have hcop : Nat.Coprime (p ^ 2) (b.natAbs ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr hpb_nat).pow_left 2).pow_right 2
    have hprod_nat : p ^ 2 ∣ (disc T D).natAbs * b.natAbs ^ 2 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_mul, ← Int.ofNat_dvd_left, Int.natCast_pow]
      exact hDb2
    apply hmax
    rw [← Int.natCast_pow, Int.ofNat_dvd_left]
    exact hcop.dvd_of_dvd_mul_right hprod_nat

/-- In an order with non-square discriminant, `qNorm T D a b = 0 ↔ a = 0 ∧ b = 0`
(meaning `ℤ[θ]` is an integral domain). -/
theorem qNorm_eq_zero_iff_of_nonSquareDisc {T D a b : Int}
    (hnd : NonSquareDisc T D) :
    qNorm T D a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hnorm
    by_cases hb0 : b = 0
    · subst hb0
      simp only [qNorm, Int.mul_zero, Int.add_zero, Int.zero_pow (by decide : 2 ≠ 0)] at hnorm
      have ha0 : a = 0 := by
        have hsq : a * a = 0 := by
          have : a ^ 2 = a * a := by grind
          rw [← this]; exact hnorm
        rcases Int.mul_eq_zero.mp hsq with h | h <;> exact h
      exact ⟨ha0, rfl⟩
    · exfalso
      have hid := disc_identity T D a b
      rw [hnorm, Int.mul_zero, Int.zero_add] at hid
      let X := 2 * a + T * b
      change X ^ 2 = disc T D * b ^ 2 at hid
      have hX0 : X ≠ 0 := by
        intro hX
        rw [hX, Int.zero_pow (by decide)] at hid
        rcases Int.mul_eq_zero.mp hid.symm with hD0 | hb20
        · apply hnd; refine ⟨0, ?_⟩; simp [hD0]
        · have hb' : b * b = 0 := by
            have : b ^ 2 = b * b := by grind
            rw [← this]; exact hb20
          rcases Int.mul_eq_zero.mp hb' with h | h <;> exact hb0 h
      have hb_dvd_X : b.natAbs ∣ X.natAbs := by
        let g := Nat.gcd b.natAbs X.natAbs
        have hbg : g ∣ b.natAbs := Nat.gcd_dvd_left _ _
        have hXg : g ∣ X.natAbs := Nat.gcd_dvd_right _ _
        by_cases h1 : b.natAbs / g = 1
        · have := Nat.mul_div_cancel' hbg
          change g * (b.natAbs / g) = b.natAbs at this
          rw [h1, Nat.mul_one] at this
          rw [← this]; exact hXg
        · exfalso
          have hdiv0 : b.natAbs / g ≠ 0 := by
            intro h0
            have := Nat.mul_div_cancel' hbg
            change g * (b.natAbs / g) = b.natAbs at this
            rw [h0, Nat.mul_zero] at this
            exact hb0 (Int.natAbs_eq_zero.mp this.symm)
          rcases exists_prime_dvd hdiv0 h1 with ⟨p, hpp, hpd⟩
          have hv_pos : 1 ≤ natVal p (b.natAbs / g) := by
            have : p ^ 1 ∣ b.natAbs / g := by simpa using hpd
            exact (pow_dvd_iff_le_natVal hpp.two_le hdiv0).mp this
          have hbn : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
          have hXn : X.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hX0
          rw [natVal_div hpp hbn hbg, natVal_gcd hpp.two_le hbn hXn] at hv_pos
          -- hv_pos forces natVal p X.natAbs < natVal p b.natAbs
          have hval_eq : 2 * natVal p X.natAbs = natVal p (disc T D).natAbs + 2 * natVal p b.natAbs := by
            have hd0 : disc T D ≠ 0 := by
              intro hd; apply hnd; refine ⟨0, ?_⟩; simp [hd]
            have hX2 := congrArg Int.natAbs hid
            rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at hX2
            have hv := congrArg (natVal p) hX2
            rw [natVal_pow hpp hXn, natVal_mul hpp (Int.natAbs_ne_zero.mpr hd0) (nat_pow_ne_zero 2 hbn),
                natVal_pow hpp hbn] at hv
            exact hv
          omega
      rcases Int.natAbs_dvd_natAbs.mp hb_dvd_X with ⟨s, hs⟩
      apply hnd
      refine ⟨s, ?_⟩
      have hs' : X ^ 2 = s ^ 2 * b ^ 2 := by rw [hs]; grind
      rw [hs'] at hid
      have hb2_ne : b ^ 2 ≠ 0 := int_pow_ne_zero 2 hb0
      exact Int.eq_of_mul_eq_mul_right hb2_ne hid
  · rintro ⟨rfl, rfl⟩
    simp [qNorm]

end QuadraticPowerContent
