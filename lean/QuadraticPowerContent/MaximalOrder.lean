import QuadraticPowerContent.Normalization
import QuadraticPowerContent.PowerContent

/-!
# Maximal Quadratic Orders, Finite Products, Split Orientation, and Nonmaximal Sufficiency (M0, PO10-L1-RAM, M1, N0, N2_local)

Formalizes:
* `M0` (`maximal_order_valuation_dichotomy`): full valuation dichotomy at every prime
  of a locally maximal order `(T, D)`, including ramified primes and wild `p = 2`.
* `PO10-L1-RAM` (`maximal_order_ramified_y_saturation`): explicit ramified `y`-saturation
  obligation from Claude R1.
* `M1` (`maximal_order_power_content`): universal `k`-th-power content identity in maximal orders.
* `N0` (`maximal_order_finite_product_power_content` & `unramified_split_orientation_content`):
  elementary finite-product `k`-th-power content theorem in maximal orders (and its
  normalized norm corollary) plus the exact unramified split-prime orientation valuation formula.
* `N2_local` (`multi_input_nonmaximal_sufficient`): sufficient nonmaximal finite-product criterion
  at arbitrary `(T, D)` when at most one factor divides each conductor prime norm.
-/

namespace QuadraticPowerContent

/-- **M0 (Maximal Quadratic Order Valuation Dichotomy)**:
In any quadratic order locally maximal at `p` (`¬ p^2 ∣ Δ` for odd `p`, or `¬ 2 ∣ Δ` / `Δ % 16 ∈ {8,12}`
for `p = 2`), for locally primitive inputs with nonzero norms `A, B`:
`v_p(gcd x y) ∈ {0, min (v_p A) (v_p B)}`. -/
theorem maximal_order_valuation_dichotomy (T D a b c d : Int) (p : Nat)
    (hp : IsPrime p) (hmax : LocallyMaximalAt T D p)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : qNorm T D a b ≠ 0) (hB : qNorm T D c d ≠ 0) :
    let A := qNorm T D a b
    let B := qNorm T D c d
    let x := compX D a b c d
    let y := compY T a b c d
    natVal p (Int.gcd x y) = 0 ∨
      natVal p (Int.gcd x y) = min (intVal p A) (intVal p B) := by
  intro A B x y
  have hg := local_gcd_identity_val T D a b c d p hp hab hcd hA hB
  by_cases hdisc : (p : Int) ∣ disc T D
  · dsimp only [A, B, x, y] at *
    have hva : intVal p (qNorm T D a b) ≤ 1 := by
      apply Classical.byContradiction
      intro hgt
      have hsq : (p : Int) ^ 2 ∣ qNorm T D a b := (int_pow_dvd_iff_le_intVal hp.two_le hA).mpr (by omega)
      exact not_sq_dvd_norm_of_locallyMaximal hp hmax hab hdisc hsq
    have hvb : intVal p (qNorm T D c d) ≤ 1 := by
      apply Classical.byContradiction
      intro hgt
      have hsq : (p : Int) ^ 2 ∣ qNorm T D c d := (int_pow_dvd_iff_le_intVal hp.two_le hB).mpr (by omega)
      exact not_sq_dvd_norm_of_locallyMaximal hp hmax hcd hdisc hsq
    have ht_le_A : natVal p (Int.gcd (compX D a b c d) (compY T a b c d)) ≤ intVal p (qNorm T D a b) := by
      rw [hg.1]
      cases hy0 : eVal p (compY T a b c d) with
      | infty => exact Nat.le_refl _
      | fin vy => exact Nat.min_le_left _ _
    have ht_le_B : natVal p (Int.gcd (compX D a b c d) (compY T a b c d)) ≤ intVal p (qNorm T D c d) := by
      rw [hg.2]
      cases hy0 : eVal p (compY T a b c d) with
      | infty => exact Nat.le_refl _
      | fin vy => exact Nat.min_le_left _ _
    by_cases hle : intVal p (qNorm T D a b) ≤ intVal p (qNorm T D c d)
    · rw [Nat.min_eq_left hle]; omega
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; omega
  · by_cases hy : (p : Int) ∣ y
    · right
      let M := min (intVal p A) (intVal p B)
      have hAM : (p : Int) ^ M ∣ A := (int_pow_dvd_iff_le_intVal hp.two_le hA).mpr (Nat.min_le_left _ _)
      have hBM : (p : Int) ^ M ∣ B := (int_pow_dvd_iff_le_intVal hp.two_le hB).mpr (Nat.min_le_right _ _)
      have hyM : (p : Int) ^ M ∣ y :=
        local_y_saturation_local T D a b c d p M hp hab hcd hdisc hAM hBM hy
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

/-- **PO10-L1-RAM (Ramified Maximal-Order Saturation)**:
In a locally maximal order at a ramified prime `p ∣ Δ`, `p^L ∣ A` forces `L ≤ 1`,
hence `p ∣ y → p^L ∣ y` holds vacuously for `L ≥ 2` and trivially for `L ≤ 1`. -/
theorem maximal_order_ramified_y_saturation (T D a b c d : Int) (p L : Nat)
    (hp : IsPrime p) (hmax : LocallyMaximalAt T D p)
    (hab : ¬ p ∣ Int.gcd a b)
    (hdisc : (p : Int) ∣ disc T D)
    (hA : (p : Int) ^ L ∣ qNorm T D a b) :
    L ≤ 1 ∧ ((p : Int) ∣ compY T a b c d → (p : Int) ^ L ∣ compY T a b c d) := by
  have hL : L ≤ 1 := by
    apply Classical.byContradiction
    intro hgt
    have hL2 : 2 ≤ L := by omega
    have hp2_L : (p : Int) ^ 2 ∣ (p : Int) ^ L := by
      rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
      exact Nat.pow_dvd_pow p hL2
    exact not_sq_dvd_norm_of_locallyMaximal hp hmax hab hdisc (Int.dvd_trans hp2_L hA)
  refine ⟨hL, ?_⟩
  intro hy
  cases L with
  | zero => rw [Int.pow_zero]; exact Int.one_dvd _
  | succ L' =>
      have h0 : L' = 0 := by omega
      subst h0
      rw [Int.pow_one]; exact hy

/-- Auxiliary: if `LocallyMaximalAt T D p` holds at every prime `p ∣ gcd m n` when `|A| = m^k`
and `k ≥ 2`, then `Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1`. -/
theorem coprime_gcd_disc_of_locallyMaximal {T D a b : Int} {k m n : Nat}
    (hk : 2 ≤ k) (hm : 0 < m)
    (hmax : ∀ p : Nat, IsPrime p → p ∣ Nat.gcd m n → LocallyMaximalAt T D p)
    (hab : Int.gcd a b = 1)
    (hA : (qNorm T D a b).natAbs = m ^ k) :
    Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1 := by
  let Q := Nat.gcd m n
  have hQ_ne : Q ≠ 0 := by
    intro h0; exact Nat.ne_of_gt hm (Nat.gcd_eq_zero_iff.mp h0).1
  have hg_ne : Nat.gcd Q (disc T D).natAbs ≠ 0 := by
    intro h0; exact hQ_ne (Nat.gcd_eq_zero_iff.mp h0).1
  apply Nat.dvd_antisymm _ (Nat.one_dvd _)
  apply Classical.byContradiction
  intro hnot
  have hne1 : Nat.gcd Q (disc T D).natAbs ≠ 1 := fun h1 => hnot (by rw [h1]; exact Nat.dvd_refl 1)
  rcases exists_prime_dvd hg_ne hne1 with ⟨p, hp, hpg⟩
  have hpQ : p ∣ Q := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpD : (p : Int) ∣ disc T D :=
    Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _))
  have hpm : p ∣ m := Nat.dvd_trans hpQ (Nat.gcd_dvd_left m n)
  have hpk : p ^ k ∣ m ^ k := by
    rcases hpm with ⟨q, hq⟩; rw [hq, Nat.mul_pow]; exact Nat.dvd_mul_right _ _
  have hp2 : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p hk
  have hp2_A : (p : Int) ^ 2 ∣ qNorm T D a b := by
    rw [← Int.natCast_pow, Int.ofNat_dvd_left, hA]
    exact Nat.dvd_trans hp2 hpk
  have hab_loc : ¬ p ∣ Int.gcd a b := by rw [hab]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  exact not_sq_dvd_norm_of_locallyMaximal hp (hmax p hp hpQ) hab_loc hpD hp2_A

/-- **M1 (Maximal Quadratic Order Power Content Identity)**:
In a maximal quadratic order (`MaximalOrder T D`), for `k ≥ 2`, `m, n > 0`, and primitive
elements with `|A| = m^k`, `|B| = n^k`, automatically `gcd(gcd m n, Δ) = 1` and
`Int.gcd x y = (Int.gcd y (gcd m n))^k` is a perfect `k`-th power. -/
theorem maximal_order_power_content (T D a b c d : Int) (k m n : Nat)
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmax : MaximalOrder T D)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ k)
    (hB : (qNorm T D c d).natAbs = n ^ k) :
    let x := compX D a b c d
    let y := compY T a b c d
    Int.gcd x y = (Int.gcd y (Nat.gcd m n : Int)) ^ k ∧
    ∃ r : Nat, r ^ k = Int.gcd x y := by
  intro x y
  have hcop : Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1 :=
    coprime_gcd_disc_of_locallyMaximal hk hm (fun p hp _ => hmax p hp) hab hA
  have hEq := general_power_content T D a b c d k m n hk hm hn hab hcd hA hB hcop
  exact ⟨hEq, ⟨Int.gcd y (Nat.gcd m n : Int), hEq.symm⟩⟩

/-! ### Local `p`-normalization helper & N0 (Maximal-Order Finite Products) -/

private theorem dvd_min {k u v : Nat} (hu : k ∣ u) (hv : k ∣ v) : k ∣ min u v := by
  by_cases hle : u ≤ v
  · rw [Nat.min_eq_left hle]; exact hu
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hv

/-- For a single prime `p` with `LocallyMaximalAt T D p` and `k ≥ 2`,
any finite product of `p`-primitive nonzero-norm factors whose norms have `k`-divisible
`p`-adic valuations has nonzero norm, `k ∣ intVal p prod.norm`, and `k ∣ natVal p prod.content`. -/
theorem locally_maximal_finite_product_power_val (T D : Int) (p k : Nat)
    (hp : IsPrime p) (hmax : LocallyMaximalAt T D p) (hk : 2 ≤ k)
    (αs : List QPair)
    (hprim : ∀ α ∈ αs, ¬ p ∣ α.content)
    (hnorm_ne : ∀ α ∈ αs, α.norm T D ≠ 0)
    (hnorm_val : ∀ α ∈ αs, k ∣ intVal p (α.norm T D)) :
    let γ := QPair.prodList T D αs
    γ.norm T D ≠ 0 ∧
    k ∣ intVal p (γ.norm T D) ∧
    k ∣ natVal p γ.content := by
  have _ := hk
  induction αs with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp [QPair.prodList, QPair.one, QPair.norm, qNorm]
      · simp [QPair.prodList, QPair.one, QPair.norm, qNorm, intVal, natVal_one]
      · simp [QPair.prodList, QPair.one, QPair.content, natVal_one]
  | cons α rest ih =>
      have hα_prim : ¬ p ∣ α.content := hprim α (by simp)
      have hα_ne : α.norm T D ≠ 0 := hnorm_ne α (by simp)
      have hα_val : k ∣ intVal p (α.norm T D) := hnorm_val α (by simp)
      have ih_res := ih
        (fun x hx => hprim x (by simp [hx]))
        (fun x hx => hnorm_ne x (by simp [hx]))
        (fun x hx => hnorm_val x (by simp [hx]))
      let β := QPair.prodList T D rest
      have hβ_ne : β.norm T D ≠ 0 := ih_res.1
      have hk_βn : k ∣ intVal p (β.norm T D) := ih_res.2.1
      have hk_βc : k ∣ natVal p β.content := ih_res.2.2
      have hγ_eq : QPair.prodList T D (α :: rest) = α.mul T D β := rfl
      have hγ_ne : (α.mul T D β).norm T D ≠ 0 := by
        rw [QPair.norm_mul]; exact Int.mul_ne_zero hα_ne hβ_ne
      have hk_γn : k ∣ intVal p ((α.mul T D β).norm T D) := by
        rw [QPair.norm_mul, intVal_mul hp hα_ne hβ_ne]
        exact Nat.dvd_add hα_val hk_βn
      let c := natVal p β.content
      let β0 : QPair := ⟨β.a / (p : Int) ^ c, β.b / (p : Int) ^ c⟩
      have hβ_nz : β ≠ QPair.zero := by
        intro h0; apply hβ_ne; rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
      have hβc_pos : 0 < β.content := QPair.content_pos_of_ne_zero hβ_nz
      have hpc_ne : (p : Int) ^ c ≠ 0 := int_pow_ne_zero c (by have := hp.ne_zero; omega)
      have hpc_gcd : (p : Int) ^ c ∣ (β.content : Int) := by
        rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
      have hpc_a : (p : Int) ^ c ∣ β.a := Int.dvd_trans hpc_gcd (Int.gcd_dvd_left _ _)
      have hpc_b : (p : Int) ^ c ∣ β.b := Int.dvd_trans hpc_gcd (Int.gcd_dvd_right _ _)
      have hβ_scale : β = β0.scale ((p : Int) ^ c) := by
        cases hβ : β with
        | mk ba bb =>
            have ha : (p : Int) ^ c ∣ ba := by simpa [hβ] using hpc_a
            have hb : (p : Int) ^ c ∣ bb := by simpa [hβ] using hpc_b
            simp only [β0, QPair.scale, hβ]
            congr 1
            · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel ha).symm
            · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hb).symm
      have hβ0_prim : ¬ p ∣ β0.content := by
        intro hp0
        have hp_c : p ^ c * p ∣ p ^ c * β0.content := Nat.mul_dvd_mul_left _ hp0
        have hcont_eq : β.content = p ^ c * β0.content := by
          rw [congrArg QPair.content hβ_scale]
          simpa [Int.natCast_pow] using QPair.content_scale_nat (p ^ c) β0
        rw [← hcont_eq, ← Nat.pow_succ] at hp_c
        exact not_pow_succ_natVal_dvd hp.two_le (Nat.ne_of_gt hβc_pos) hp_c
      have hβ_norm_scale : β.norm T D = ((p : Int) ^ c) ^ 2 * β0.norm T D := by
        rw [congrArg (QPair.norm T D) hβ_scale, QPair.norm_scale]
      have hβ0_ne : β0.norm T D ≠ 0 := by
        intro h0; rw [h0, Int.mul_zero] at hβ_norm_scale; exact hβ_ne hβ_norm_scale
      have hβ_val_eq : intVal p (β.norm T D) = 2 * c + intVal p (β0.norm T D) := by
        rw [hβ_norm_scale, intVal_mul hp (int_pow_ne_zero 2 hpc_ne) hβ0_ne]
        congr 1
        have hp2c : ((p : Int) ^ c) ^ 2 = (p : Int) ^ (2 * c) := by
          rw [← Int.pow_mul, Nat.mul_comm c 2]
        rw [hp2c]
        simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]
        exact natVal_prime_pow hp
      have h2c_le : 2 * c ≤ intVal p (β.norm T D) := by omega
      have hk_β0n : k ∣ intVal p (β0.norm T D) := by
        have hsub : intVal p (β0.norm T D) = intVal p (β.norm T D) - 2 * c := by omega
        rw [hsub]
        exact Nat.dvd_sub hk_βn (Nat.dvd_trans hk_βc (Nat.dvd_mul_left _ 2))
      have hmul_scale : α.mul T D β = (α.mul T D β0).scale ((p : Int) ^ c) := by
        rw [hβ_scale, QPair.mul_scale]
      have hm0_nz : α.mul T D β0 ≠ QPair.zero :=
        mul_ne_zero_of_norms_ne_zero hα_ne hβ0_ne
      have hm0_pos : 0 < (α.mul T D β0).content := QPair.content_pos_of_ne_zero hm0_nz
      have hm_cont : (α.mul T D β).content = p ^ c * (α.mul T D β0).content := by
        rw [hmul_scale]
        have := QPair.content_scale_nat (p ^ c) (α.mul T D β0)
        simpa [Int.natCast_pow] using this
      have hk_m0c : k ∣ natVal p (α.mul T D β0).content := by
        have hm0 := maximal_order_valuation_dichotomy T D α.a α.b β0.a β0.b p hp hmax
          hα_prim hβ0_prim hα_ne hβ0_ne
        change natVal p (α.mul T D β0).content = 0 ∨
          natVal p (α.mul T D β0).content = min (intVal p (α.norm T D)) (intVal p (β0.norm T D)) at hm0
        rcases hm0 with h0 | hmin
        · rw [h0]; exact Nat.dvd_zero k
        · rw [hmin]; exact dvd_min hα_val hk_β0n
      have hk_γc : k ∣ natVal p (α.mul T D β).content := by
        rw [hm_cont, natVal_mul hp (nat_pow_ne_zero c hp.ne_zero) (Nat.ne_of_gt hm0_pos),
            natVal_prime_pow hp]
        exact Nat.dvd_add hk_βc hk_m0c
      exact ⟨hγ_ne, hk_γn, hk_γc⟩

/-- **N0 (Elementary Maximal-Order Finite Product Power Content)**:
For `MaximalOrder T D`, `k ≥ 2`, and any finite list `αs` of primitive elements with signed
`k`-th power norms `|N(α_i)| = m_i^k` (`m_i > 0`), the unnormalized product `γ = prodList αs`
is nonzero with `(γ.norm T D).natAbs = (∏ m_i)^k`, its content `(γ.content)` is a perfect
`k`-th power `r^k` (`0 < r`), `r^2 ∣ (∏ m_i)^k`, and `|γ.normalize.norm T D| = ((∏ m_i) / r^(2/...)? )` —
specifically `|γ.normalize.norm T D| = M^k` for some `M > 0`. -/
theorem maximal_order_finite_product_power_content (T D : Int) (k : Nat)
    (hk : 2 ≤ k) (hmax : MaximalOrder T D) (αs : List QPair)
    (hprim : ∀ α ∈ αs, α.Primitive)
    (hpow : ∀ α ∈ αs, ∃ m : Nat, 0 < m ∧ (α.norm T D).natAbs = m ^ k) :
    let γ := QPair.prodList T D αs
    γ ≠ QPair.zero ∧
    γ.norm T D ≠ 0 ∧
    (∃ r : Nat, 0 < r ∧ γ.content = r ^ k) ∧
    (∃ M : Nat, 0 < M ∧ (γ.normalize.norm T D).natAbs = M ^ k) := by
  intro γ
  have hnorm_ne : ∀ α ∈ αs, α.norm T D ≠ 0 := by
    intro α hα
    rcases hpow α hα with ⟨m, hm, hnorm⟩
    intro h0
    have ha0 : (α.norm T D).natAbs = 0 := by rw [h0]; rfl
    rw [hnorm] at ha0
    exact nat_pow_ne_zero k (Nat.ne_of_gt hm) ha0
  have hnorm_val : ∀ p : Nat, IsPrime p → ∀ α ∈ αs, k ∣ intVal p (α.norm T D) := by
    intro p hp α hα
    rcases hpow α hα with ⟨m, hm, hnorm⟩
    simp only [intVal, hnorm, natVal_pow hp (Nat.ne_of_gt hm)]
    exact Nat.dvd_mul_right k _
  have hγ_ne_norm : γ.norm T D ≠ 0 :=
    (locally_maximal_finite_product_power_val T D 2 k isPrime_two (hmax 2 isPrime_two) hk αs
      (fun α hα => by rw [hprim α hα]; decide) hnorm_ne (hnorm_val 2 isPrime_two)).1
  have hγ_ne : γ ≠ QPair.zero := by
    intro h0; apply hγ_ne_norm; rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
  have hγ_cont_ne : γ.content ≠ 0 := Nat.ne_of_gt (QPair.content_pos_of_ne_zero hγ_ne)
  have hpow_cont : ∃ r : Nat, r ^ k = γ.content := by
    rw [isPow_iff_forall_prime_dvd_natVal hγ_cont_ne (by omega)]
    intro p hp
    have hloc := locally_maximal_finite_product_power_val T D p k hp (hmax p hp) hk αs
      (fun α hα => by rw [hprim α hα]; exact fun hdvd => hp.ne_one (Nat.dvd_one.mp hdvd))
      hnorm_ne (hnorm_val p hp)
    exact hloc.2.2
  rcases hpow_cont with ⟨r, hr_eq⟩
  have hr_pos : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro hr0; subst hr0
    rw [Nat.zero_pow (by omega)] at hr_eq
    exact hγ_cont_ne hr_eq.symm
  have hprod_pow : ∃ P : Nat, 0 < P ∧ (γ.norm T D).natAbs = P ^ k := by
    clear hγ_ne_norm hγ_ne hγ_cont_ne r hr_eq hr_pos
    induction αs with
    | nil =>
        refine ⟨1, by decide, ?_⟩
        dsimp only [γ]; simp [QPair.prodList, QPair.one, QPair.norm, qNorm]
    | cons α rest ih =>
        rcases hpow α (by simp) with ⟨m, hm, hαn⟩
        rcases ih (fun x hx => hprim x (by simp [hx])) (fun x hx => hpow x (by simp [hx]))
          (fun x hx => hnorm_ne x (by simp [hx]))
          (fun p hp x hx => hnorm_val p hp x (by simp [hx])) with ⟨P', hP', hrest_n⟩
        refine ⟨m * P', Nat.mul_pos hm hP', ?_⟩
        change ((α.mul T D (QPair.prodList T D rest)).norm T D).natAbs = (m * P') ^ k
        rw [QPair.norm_mul, Int.natAbs_mul, hαn, hrest_n, Nat.mul_pow]
  rcases hprod_pow with ⟨P, hP_pos, hP_norm⟩
  have hnorm_surv : ∃ M : Nat, M ^ k = (γ.normalize.norm T D).natAbs := by
    rw [N3_quadratic_order T D γ P k (by omega) hP_pos hP_norm]
    intro p hp
    rw [← hr_eq, natVal_pow hp (Nat.ne_of_gt hr_pos)]
    exact Nat.dvd_trans (Nat.dvd_mul_right k _) (Nat.dvd_mul_left _ 2)
  rcases hnorm_surv with ⟨M, hM_eq⟩
  have hM_pos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro hM0; subst hM0
    rw [Nat.zero_pow (by omega)] at hM_eq
    have hnorm_zero : γ.normalize.norm T D = 0 := Int.natAbs_eq_zero.mp hM_eq.symm
    have hsc := QPair.norm_normalize_mul_sq T D γ
    rw [hnorm_zero, Int.zero_mul] at hsc
    exact hγ_ne_norm hsc.symm
  exact ⟨hγ_ne, hγ_ne_norm, ⟨r, hr_pos, hr_eq.symm⟩, ⟨M, hM_pos, hM_eq.symm⟩⟩

/-! ### N0: Exact Unramified Split-Prime Orientation Content Formula -/

private theorem split_root_quad_sym (T D s1 : Int) :
    (T - s1) ^ 2 - T * (T - s1) + D = s1 ^ 2 - T * s1 + D := by
  grind

private theorem split_root_diff_not_dvd {T D s1 : Int} {p : Nat}
    (hdisc : ¬ (p : Int) ∣ disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) :
    ¬ (p : Int) ∣ (T - s1) - s1 := by
  intro hdiv
  apply hdisc
  have h2s : (p : Int) ∣ 2 * s1 - T := by
    have heq : 2 * s1 - T = -((T - s1) - s1) := by omega
    rw [heq]; exact Int.dvd_neg.mpr hdiv
  have hsq : (p : Int) ∣ (2 * s1 - T) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_mul_of_dvd_left h2s
  have hid : (2 * s1 - T) ^ 2 = 4 * (s1 ^ 2 - T * s1 + D) + disc T D := by
    simp only [disc]; grind
  rw [hid] at hsq
  have heq2 : disc T D = (4 * (s1 ^ 2 - T * s1 + D) + disc T D) - 4 * (s1 ^ 2 - T * s1 + D) := by
    omega
  rw [heq2]
  exact Int.dvd_sub hsq (Int.dvd_mul_of_dvd_right hs)

private theorem split_norm_mod_id (T D s1 a b : Int) :
    qNorm T D a b = (a + s1 * b) * (a + (T - s1) * b) + (s1 ^ 2 - T * s1 + D) * b ^ 2 := by
  simp only [qNorm]; grind

private theorem split_mul_mod_id (T D s : Int) (α β : QPair) :
    (α.mul T D β).a + s * (α.mul T D β).b =
      (α.a + s * α.b) * (β.a + s * β.b) - (s ^ 2 - T * s + D) * α.b * β.b := by
  simp only [QPair.mul, compX, compY]; grind

private theorem split_conj_eval (T s : Int) (α : QPair) :
    (α.conj T).a + s * (α.conj T).b = α.a + (T - s) * α.b := by
  simp only [QPair.conj]; grind

private theorem split_dvd_content_iff_both {T D s1 : Int} {p : Nat}
    (hp : IsPrime p) (hdisc : ¬ (p : Int) ∣ disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) (γ : QPair) :
    p ∣ γ.content ↔ (p : Int) ∣ γ.a + s1 * γ.b ∧ (p : Int) ∣ γ.a + (T - s1) * γ.b := by
  have hdiff := split_root_diff_not_dvd hdisc hs
  constructor
  · intro hpγ
    have hpa : (p : Int) ∣ γ.a := Int.dvd_trans (Int.ofNat_dvd.mpr hpγ) (Int.gcd_dvd_left _ _)
    have hpb : (p : Int) ∣ γ.b := Int.dvd_trans (Int.ofNat_dvd.mpr hpγ) (Int.gcd_dvd_right _ _)
    exact ⟨Int.dvd_add hpa (Int.dvd_mul_of_dvd_right hpb),
           Int.dvd_add hpa (Int.dvd_mul_of_dvd_right hpb)⟩
  · intro ⟨h1, h2⟩
    have hmul : (p : Int) ∣ ((T - s1) - s1) * γ.b := by
      have heq : ((T - s1) - s1) * γ.b = (γ.a + (T - s1) * γ.b) - (γ.a + s1 * γ.b) := by grind
      rw [heq]; exact Int.dvd_sub h2 h1
    rcases hp.dvd_mul_int hmul with hd | hpb
    · exact False.elim (hdiff hd)
    · have hpa : (p : Int) ∣ γ.a := by
        have heq : γ.a = (γ.a + s1 * γ.b) - s1 * γ.b := by grind
        rw [heq]; exact Int.dvd_sub h1 (Int.dvd_mul_of_dvd_right hpb)
      exact Int.dvd_gcd hpa hpb

private theorem split_prim_not_both {T D s1 : Int} {p : Nat}
    (hp : IsPrime p) (hdisc : ¬ (p : Int) ∣ disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) (γ : QPair) (hprim : ¬ p ∣ γ.content) :
    ¬ ((p : Int) ∣ γ.a + s1 * γ.b ∧ (p : Int) ∣ γ.a + (T - s1) * γ.b) := by
  intro hboth
  exact hprim ((split_dvd_content_iff_both hp hdisc hs γ).mpr hboth)

private theorem split_dvd_norm_iff_either {T D s1 : Int} {p : Nat}
    (hp : IsPrime p) (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) (γ : QPair) :
    (p : Int) ∣ γ.norm T D ↔ (p : Int) ∣ γ.a + s1 * γ.b ∨ (p : Int) ∣ γ.a + (T - s1) * γ.b := by
  have hid : γ.norm T D = (γ.a + s1 * γ.b) * (γ.a + (T - s1) * γ.b) + (s1 ^ 2 - T * s1 + D) * γ.b ^ 2 :=
    split_norm_mod_id T D s1 γ.a γ.b
  constructor
  · intro hn
    have hprod : (p : Int) ∣ (γ.a + s1 * γ.b) * (γ.a + (T - s1) * γ.b) := by
      have heq : (γ.a + s1 * γ.b) * (γ.a + (T - s1) * γ.b) =
          γ.norm T D - (s1 ^ 2 - T * s1 + D) * γ.b ^ 2 := by omega
      rw [heq]
      exact Int.dvd_sub hn (Int.dvd_mul_of_dvd_left hs)
    exact hp.dvd_mul_int hprod
  · intro hor
    rw [hid]
    apply Int.dvd_add _ (Int.dvd_mul_of_dvd_left hs)
    rcases hor with h1 | h2
    · exact Int.dvd_mul_of_dvd_left h1
    · exact Int.dvd_mul_of_dvd_right h2

/-- Helper for `N0` split-prime induction: oriented residual state of a normalized factor `γ0`
against `(s1, s2)` matching `(U1, U2)`. -/
private def SplitOriented (T D s1 : Int) (p : Nat) (U1 U2 : Nat) (γ0 : QPair) : Prop :=
  ¬ p ∣ γ0.content ∧ γ0.norm T D ≠ 0 ∧
  (U1 > U2 → intVal p (γ0.norm T D) = U1 - U2 ∧ (p : Int) ∣ γ0.a + s1 * γ0.b ∧ ¬ (p : Int) ∣ γ0.a + (T - s1) * γ0.b) ∧
  (U2 > U1 → intVal p (γ0.norm T D) = U2 - U1 ∧ (p : Int) ∣ γ0.a + (T - s1) * γ0.b ∧ ¬ (p : Int) ∣ γ0.a + s1 * γ0.b) ∧
  (U1 = U2 → ¬ (p : Int) ∣ γ0.norm T D)

private theorem splitOriented_symm {T D s1 : Int} {p U1 U2 : Nat} {γ0 : QPair}
    (h : SplitOriented T D s1 p U1 U2 γ0) :
    SplitOriented T D (T - s1) p U2 U1 γ0 := by
  have heq : T - (T - s1) = s1 := by omega
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · intro h21; rw [heq]; exact h.2.2.2.1 h21
  · intro h12; rw [heq]; exact h.2.2.1 h12
  · intro h12; exact h.2.2.2.2 h12.symm

private theorem splitOriented_single_combine {T D s1 : Int} {p : Nat}
    (hp : IsPrime p) (hdisc : ¬ (p : Int) ∣ disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (α : QPair) (hα_prim : ¬ p ∣ α.content) (hα_ne : α.norm T D ≠ 0)
    (hα_s1 : (p : Int) ∣ α.a + s1 * α.b)
    (γ0' : QPair) (U1' U2' : Nat)
    (hγ0' : SplitOriented T D s1 p U1' U2' γ0') :
    let v := intVal p (α.norm T D)
    let U1 := U1' + v
    let U2 := U2'
    let P := α.mul T D γ0'
    let c0 := natVal p P.content
    let γ0 : QPair := ⟨P.a / (p : Int) ^ c0, P.b / (p : Int) ^ c0⟩
    c0 + min U1' U2' = min U1 U2 ∧
    SplitOriented T D s1 p U1 U2 γ0 := by
  intro v U1 U2 P c0 γ0
  have hα_not_s2 : ¬ (p : Int) ∣ α.a + (T - s1) * α.b := fun h2 =>
    split_prim_not_both hp hdisc hs α hα_prim ⟨hα_s1, h2⟩
  have hα_n_dvd : (p : Int) ∣ α.norm T D :=
    (split_dvd_norm_iff_either hp hs α).mpr (Or.inl hα_s1)
  have hv_pos : 1 ≤ v := by
    dsimp only [v]; rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hα_ne] at hα_n_dvd
    exact hα_n_dvd
  have hP_ne : P.norm T D ≠ 0 := by
    dsimp only [P]; rw [QPair.norm_mul]; exact Int.mul_ne_zero hα_ne hγ0'.2.1
  have hP_nz : P ≠ QPair.zero := by
    intro h0; apply hP_ne; rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
  have hP_pos : 0 < P.content := QPair.content_pos_of_ne_zero hP_nz
  have hpc0_ne : (p : Int) ^ c0 ≠ 0 := int_pow_ne_zero c0 (by have := hp.ne_zero; omega)
  have hpc0_gcd : (p : Int) ^ c0 ∣ (P.content : Int) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
  have hpc0_a : (p : Int) ^ c0 ∣ P.a := Int.dvd_trans hpc0_gcd (Int.gcd_dvd_left _ _)
  have hpc0_b : (p : Int) ^ c0 ∣ P.b := Int.dvd_trans hpc0_gcd (Int.gcd_dvd_right _ _)
  have hP_scale : P = γ0.scale ((p : Int) ^ c0) := by
    cases hP : P with
    | mk pa pb =>
        have ha : (p : Int) ^ c0 ∣ pa := by simpa [hP] using hpc0_a
        have hb : (p : Int) ^ c0 ∣ pb := by simpa [hP] using hpc0_b
        simp only [γ0, QPair.scale, hP]
        congr 1
        · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel ha).symm
        · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hb).symm
  have hP_cont_eq : P.content = p ^ c0 * γ0.content := by
    rw [congrArg QPair.content hP_scale]
    simpa [Int.natCast_pow] using QPair.content_scale_nat (p ^ c0) γ0
  have hγ0_prim : ¬ p ∣ γ0.content := by
    intro hp0
    have hmul : p ^ c0 * p ∣ P.content := by
      rw [hP_cont_eq]; exact Nat.mul_dvd_mul_left _ hp0
    rw [← Nat.pow_succ] at hmul
    exact not_pow_succ_natVal_dvd hp.two_le (Nat.ne_of_gt hP_pos) hmul
  have hP_norm_scale : P.norm T D = ((p : Int) ^ c0) ^ 2 * γ0.norm T D := by
    rw [congrArg (QPair.norm T D) hP_scale, QPair.norm_scale]
  have hγ0_ne : γ0.norm T D ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hP_norm_scale; exact hP_ne hP_norm_scale
  have hval_P_γ0 : intVal p (P.norm T D) = 2 * c0 + intVal p (γ0.norm T D) := by
    rw [hP_norm_scale, intVal_mul hp (int_pow_ne_zero 2 hpc0_ne) hγ0_ne]
    congr 1
    have hp2c : ((p : Int) ^ c0) ^ 2 = (p : Int) ^ (2 * c0) := by
      rw [← Int.pow_mul, Nat.mul_comm c0 2]
    rw [hp2c]; simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
  have hval_P_sum : intVal p (P.norm T D) = v + intVal p (γ0'.norm T D) := by
    dsimp only [P, v]; rw [QPair.norm_mul, intVal_mul hp hα_ne hγ0'.2.1]
  have hdich := maximal_order_valuation_dichotomy T D α.a α.b γ0'.a γ0'.b p hp
    (by by_cases hp2 : p = 2
        · subst hp2; simp [LocallyMaximalAt]; exact Or.inl hdisc
        · simp only [LocallyMaximalAt, hp2, ite_false]
          intro hsq; apply hdisc
          exact Int.dvd_trans (by rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_mul_left _ _) hsq)
    hα_prim hγ0'.1 hα_ne hγ0'.2.1
  change c0 = 0 ∨ c0 = min v (intVal p (γ0'.norm T D)) at hdich
  have hP_s1 : (p : Int) ∣ P.a + s1 * P.b := by
    rw [show P = α.mul T D γ0' from rfl, split_mul_mod_id]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hα_s1) (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs))
  have hs2 : (p : Int) ∣ (T - s1) ^ 2 - T * (T - s1) + D := by
    rw [split_root_quad_sym]; exact hs
  have hP_s2_iff : (p : Int) ∣ P.a + (T - s1) * P.b ↔ (p : Int) ∣ γ0'.a + (T - s1) * γ0'.b := by
    rw [show P = α.mul T D γ0' from rfl, split_mul_mod_id]
    constructor
    · intro hdiv
      have hmul : (p : Int) ∣ (α.a + (T - s1) * α.b) * (γ0'.a + (T - s1) * γ0'.b) := by
        have heq : (α.a + (T - s1) * α.b) * (γ0'.a + (T - s1) * γ0'.b) =
            ((α.a + (T - s1) * α.b) * (γ0'.a + (T - s1) * γ0'.b) -
              ((T - s1) ^ 2 - T * (T - s1) + D) * α.b * γ0'.b) +
              ((T - s1) ^ 2 - T * (T - s1) + D) * α.b * γ0'.b := by omega
        rw [heq]
        exact Int.dvd_add hdiv (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs2))
      rcases hp.dvd_mul_int hmul with h1 | h2
      · exact False.elim (hα_not_s2 h1)
      · exact h2
    · intro h2
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h2) (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs2))
  have hc0_pos_iff : 1 ≤ c0 ↔ (p : Int) ∣ γ0'.a + (T - s1) * γ0'.b := by
    rw [← hP_s2_iff]
    constructor
    · intro hle
      have hpP : p ∣ P.content :=
        Nat.dvd_trans (by rw [← Nat.pow_one p]; exact Nat.pow_dvd_pow p hle) pow_natVal_dvd
      exact ((split_dvd_content_iff_both hp hdisc hs P).mp hpP).2
    · intro hP_s2
      have hpP : p ∣ P.content := (split_dvd_content_iff_both hp hdisc hs P).mpr ⟨hP_s1, hP_s2⟩
      exact (pow_dvd_iff_le_natVal hp.two_le (Nat.ne_of_gt hP_pos)).mp (by simpa using hpP)
  by_cases hcmp : U1' ≥ U2'
  · have hnot_s2 : ¬ (p : Int) ∣ γ0'.a + (T - s1) * γ0'.b := by
      by_cases hgt : U1' > U2'
      · exact (hγ0'.2.2.1 hgt).2.2
      · have heq : U1' = U2' := by omega
        intro h2
        exact hγ0'.2.2.2.2 heq ((split_dvd_norm_iff_either hp hs γ0').mpr (Or.inr h2))
    have hc0_0 : c0 = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos; exact hnot_s2 (hc0_pos_iff.mp hpos)
    have hγ0_eq_P : γ0 = P := by
      simp only [γ0, hc0_0, Int.pow_zero, Int.ediv_one]
    have hmin_eq : c0 + min U1' U2' = min U1 U2 := by
      rw [hc0_0]; dsimp only [U1, U2]; omega
    refine ⟨hmin_eq, hγ0_prim, hγ0_ne, ?_, ?_, ?_⟩
    · intro _
      have hvγ0' : intVal p (γ0'.norm T D) = U1' - U2' := by
        by_cases hgt : U1' > U2'
        · exact (hγ0'.2.2.1 hgt).1
        · have heq : U1' = U2' := by omega
          have := (intVal_eq_zero_iff hp.two_le hγ0'.2.1).mpr (hγ0'.2.2.2.2 heq)
          rw [this]; omega
      have hvn : intVal p (γ0.norm T D) = U1 - U2 := by
        have h2 := hval_P_γ0
        rw [hc0_0, Nat.mul_zero, Nat.zero_add] at h2
        rw [← h2, hval_P_sum, hvγ0']; dsimp only [U1, U2]; omega
      have hγ0_s1 : (p : Int) ∣ γ0.a + s1 * γ0.b := by rw [hγ0_eq_P]; exact hP_s1
      have hγ0_not_s2 : ¬ (p : Int) ∣ γ0.a + (T - s1) * γ0.b := fun h2 =>
        split_prim_not_both hp hdisc hs γ0 hγ0_prim ⟨hγ0_s1, h2⟩
      exact ⟨hvn, hγ0_s1, hγ0_not_s2⟩
    · intro hlt; exfalso; dsimp only [U1, U2] at hlt; omega
    · intro heq; exfalso; dsimp only [U1, U2] at heq; omega
  · have hgt' : U2' > U1' := by omega
    have hγ0'_prop := hγ0'.2.2.2.1 hgt'
    have hγ0'_val : intVal p (γ0'.norm T D) = U2' - U1' := hγ0'_prop.1
    have hγ0'_s2 : (p : Int) ∣ γ0'.a + (T - s1) * γ0'.b := hγ0'_prop.2.1
    have hγ0'_not_s1 : ¬ (p : Int) ∣ γ0'.a + s1 * γ0'.b := hγ0'_prop.2.2
    have hc0_pos : 1 ≤ c0 := hc0_pos_iff.mpr hγ0'_s2
    have hc0_eq : c0 = min v (U2' - U1') := by
      rcases hdich with h0 | hmin
      · omega
      · rw [hmin, hγ0'_val]
    have hmin_eq : c0 + min U1' U2' = min U1 U2 := by
      rw [hc0_eq]; dsimp only [U1, U2]; omega
    have hvn : intVal p (γ0.norm T D) = (v + (U2' - U1')) - 2 * c0 := by
      have := hval_P_γ0
      rw [hval_P_sum, hγ0'_val] at this; omega
    refine ⟨hmin_eq, hγ0_prim, hγ0_ne, ?_, ?_, ?_⟩
    · intro h1gt2
      have hdiff_lt : U2' - U1' < v := by dsimp only [U1, U2] at h1gt2; omega
      have hc0_val : c0 = U2' - U1' := by rw [hc0_eq]; exact Nat.min_eq_right (by omega)
      have hvn1 : intVal p (γ0.norm T D) = U1 - U2 := by
        rw [hvn, hc0_val]; dsimp only [U1, U2]; omega
      have hγ0_n_dvd : (p : Int) ∣ γ0.norm T D := by
        rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hγ0_ne, hvn1]
        dsimp only [U1, U2]; omega
      -- Eliminate opposite branch via cancellation with γ0'.conj
      have hγ0_not_s2 : ¬ (p : Int) ∣ γ0.a + (T - s1) * γ0.b := by
        intro hγ0_s2
        let u := γ0'.norm T D / (p : Int) ^ c0
        have hpc0_γ0' : (p : Int) ^ c0 ∣ γ0'.norm T D :=
          (int_pow_dvd_iff_le_intVal hp.two_le hγ0'.2.1).mpr (by rw [hγ0'_val, hc0_val]; exact Nat.le_refl _)
        have hu_eq : γ0'.norm T D = (p : Int) ^ c0 * u := by
          rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hpc0_γ0').symm
        have hu_nd : ¬ (p : Int) ∣ u := by
          intro hpu
          have h1 : (p : Int) ^ (c0 + 1) ∣ γ0'.norm T D := by
            rw [hu_eq, Int.pow_succ]; exact Int.mul_dvd_mul (Int.dvd_refl _) hpu
          have hle := (int_pow_dvd_iff_le_intVal hp.two_le hγ0'.2.1).mp h1
          omega
        have hid_conj : (γ0.mul T D (γ0'.conj T)).scale ((p : Int) ^ c0) = α.scale (γ0'.norm T D) := by
          calc (γ0.mul T D (γ0'.conj T)).scale ((p : Int) ^ c0)
              = (γ0.scale ((p : Int) ^ c0)).mul T D (γ0'.conj T) := (QPair.scale_mul T D _ _ _).symm
            _ = P.mul T D (γ0'.conj T) := by rw [← hP_scale]
            _ = α.mul T D (γ0'.mul T D (γ0'.conj T)) := by
                  dsimp only [P]; rw [QPair.mul_assoc]
            _ = α.mul T D ⟨γ0'.norm T D, 0⟩ := by rw [QPair.mul_conj_self]
            _ = α.scale (γ0'.norm T D) := by
                  cases α; simp only [QPair.mul, QPair.scale, compX, compY]; congr 1 <;> grind
        have hid_cancel : γ0.mul T D (γ0'.conj T) = α.scale u := by
          apply QPair.scale_eq_cancel hpc0_ne
          rw [hid_conj, hu_eq]
          cases α; simp only [QPair.scale]; congr 1 <;> grind
        have hright_s2 : (p : Int) ∣ (α.scale u).a + (T - s1) * (α.scale u).b := by
          rw [← hid_cancel, split_mul_mod_id]
          exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hγ0_s2)
            (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs2))
        have hscaled_id : (α.scale u).a + (T - s1) * (α.scale u).b =
            u * (α.a + (T - s1) * α.b) := by
          simp only [QPair.scale]; grind
        rw [hscaled_id] at hright_s2
        rcases hp.dvd_mul_int hright_s2 with hu_d | hα_s2
        · exact hu_nd hu_d
        · exact hα_not_s2 hα_s2
      rcases (split_dvd_norm_iff_either hp hs γ0).mp hγ0_n_dvd with hγ0_s1 | hγ0_s2
      · exact ⟨hvn1, hγ0_s1, hγ0_not_s2⟩
      · exact False.elim (hγ0_not_s2 hγ0_s2)
    · intro h2gt1
      have hdiff_gt : v < U2' - U1' := by dsimp only [U1, U2] at h2gt1; omega
      have hc0_val : c0 = v := by rw [hc0_eq]; exact Nat.min_eq_left (by omega)
      have hvn2 : intVal p (γ0.norm T D) = U2 - U1 := by
        rw [hvn, hc0_val]; dsimp only [U1, U2]; omega
      have hγ0_n_dvd : (p : Int) ∣ γ0.norm T D := by
        rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hγ0_ne, hvn2]
        dsimp only [U1, U2]; omega
      have hγ0_not_s1 : ¬ (p : Int) ∣ γ0.a + s1 * γ0.b := by
        intro hγ0_s1
        let u := α.norm T D / (p : Int) ^ v
        have hpv_α : (p : Int) ^ v ∣ α.norm T D :=
          (int_pow_dvd_iff_le_intVal hp.two_le hα_ne).mpr (Nat.le_refl _)
        have hu_eq : α.norm T D = (p : Int) ^ v * u := by
          rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hpv_α).symm
        have hu_nd : ¬ (p : Int) ∣ u := by
          intro hpu
          have h1 : (p : Int) ^ (v + 1) ∣ α.norm T D := by
            rw [hu_eq, Int.pow_succ]; exact Int.mul_dvd_mul (Int.dvd_refl _) hpu
          have hle := (int_pow_dvd_iff_le_intVal hp.two_le hα_ne).mp h1
          omega
        have hid_conj : ((α.conj T).mul T D γ0).scale ((p : Int) ^ v) = γ0'.scale (α.norm T D) := by
          calc ((α.conj T).mul T D γ0).scale ((p : Int) ^ v)
              = (α.conj T).mul T D (γ0.scale ((p : Int) ^ v)) := (QPair.mul_scale T D _ _ _).symm
            _ = (α.conj T).mul T D P := by rw [← hc0_val, ← hP_scale]
            _ = ((α.conj T).mul T D α).mul T D γ0' := by
                  dsimp only [P]; rw [QPair.mul_assoc]
            _ = (⟨α.norm T D, 0⟩ : QPair).mul T D γ0' := by rw [QPair.conj_mul_self]
            _ = γ0'.scale (α.norm T D) := by
                  cases γ0'; simp only [QPair.mul, QPair.scale, compX, compY]; congr 1 <;> grind
        have hid_cancel : (α.conj T).mul T D γ0 = γ0'.scale u := by
          apply QPair.scale_eq_cancel (t := (p : Int) ^ v) (int_pow_ne_zero v (Int.ofNat_ne_zero.mpr hp.ne_zero))
          rw [hid_conj, hu_eq]
          cases γ0'; simp only [QPair.scale]; congr 1 <;> grind
        have hright_s1 : (p : Int) ∣ (γ0'.scale u).a + s1 * (γ0'.scale u).b := by
          rw [← hid_cancel, split_mul_mod_id]
          exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hγ0_s1)
            (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs))
        have hscaled_id : (γ0'.scale u).a + s1 * (γ0'.scale u).b =
            u * (γ0'.a + s1 * γ0'.b) := by
          simp only [QPair.scale]; grind
        rw [hscaled_id] at hright_s1
        rcases hp.dvd_mul_int hright_s1 with hu_d | hγ0'_s1
        · exact hu_nd hu_d
        · exact hγ0'_not_s1 hγ0'_s1
      rcases (split_dvd_norm_iff_either hp hs γ0).mp hγ0_n_dvd with hγ0_s1 | hγ0_s2
      · exact False.elim (hγ0_not_s1 hγ0_s1)
      · exact ⟨hvn2, hγ0_s2, hγ0_not_s1⟩
    · intro heq12
      have hc0_val : c0 = v := by
        rw [hc0_eq]; dsimp only [U1, U2] at heq12; exact Nat.min_eq_left (by omega)
      have hvn0 : intVal p (γ0.norm T D) = 0 := by
        rw [hvn, hc0_val]; dsimp only [U1, U2] at heq12; omega
      exact (intVal_eq_zero_iff hp.two_le hγ0_ne).mp hvn0

private theorem hP_s2_iff_unit {T D s1 : Int} {p : Nat} (hp : IsPrime p)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (α β0 : QPair) (hnot2 : ¬ (p : Int) ∣ α.a + (T - s1) * α.b)
    (hp2 : (p : Int) ∣ (α.mul T D β0).a + (T - s1) * (α.mul T D β0).b) :
    (p : Int) ∣ β0.a + (T - s1) * β0.b := by
  have hs2 : (p : Int) ∣ (T - s1) ^ 2 - T * (T - s1) + D := by
    rw [split_root_quad_sym]; exact hs
  rw [split_mul_mod_id] at hp2
  have hprod : (p : Int) ∣ (α.a + (T - s1) * α.b) * (β0.a + (T - s1) * β0.b) := by
    have heq : (α.a + (T - s1) * α.b) * (β0.a + (T - s1) * β0.b) =
        ((α.a + (T - s1) * α.b) * (β0.a + (T - s1) * β0.b) -
          ((T - s1) ^ 2 - T * (T - s1) + D) * α.b * β0.b) +
          ((T - s1) ^ 2 - T * (T - s1) + D) * α.b * β0.b := by omega
    rw [heq]
    exact Int.dvd_add hp2 (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs2))
  rcases hp.dvd_mul_int hprod with ha | hb
  · exact False.elim (hnot2 ha)
  · exact hb

private theorem split_ind_invariant (T D s1 : Int) (p : Nat)
    (hp : IsPrime p) (hdisc : ¬ (p : Int) ∣ disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (αs : List QPair)
    (hprim : ∀ α ∈ αs, ¬ p ∣ α.content)
    (hnorm_ne : ∀ α ∈ αs, α.norm T D ≠ 0) :
    let u1 := fun α : QPair => if (p : Int) ∣ α.a + s1 * α.b then intVal p (α.norm T D) else 0
    let u2 := fun α : QPair => if (p : Int) ∣ α.a + (T - s1) * α.b then intVal p (α.norm T D) else 0
    let U1 := (αs.map u1).sum
    let U2 := (αs.map u2).sum
    let γ := QPair.prodList T D αs
    let c := natVal p γ.content
    let γ0 : QPair := ⟨γ.a / (p : Int) ^ c, γ.b / (p : Int) ^ c⟩
    c = min U1 U2 ∧ SplitOriented T D s1 p U1 U2 γ0 := by
  induction αs with
  | nil =>
      simp only [List.map_nil, List.sum_nil, QPair.prodList, QPair.one, QPair.content]
      have hc : natVal p (Int.gcd 1 0) = 0 := by
        have : Int.gcd 1 0 = 1 := rfl
        rw [this]; exact natVal_one p
      rw [hc]
      have hdiv0 : (0 : Int) / (p : Int) ^ 0 = 0 := by simp
      refine ⟨by simp, ?_, ?_, fun h => by omega, fun h => by omega, ?_⟩
      · simp [QPair.content]
        exact hp.ne_one
      · simp [QPair.norm, qNorm]
      · intro _
        simp [QPair.norm, qNorm]
        exact fun hdvd => hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd))
  | cons α rest ih =>
      have hα_prim : ¬ p ∣ α.content := hprim α (by simp)
      have hα_ne : α.norm T D ≠ 0 := hnorm_ne α (by simp)
      have ih_res := ih (fun x hx => hprim x (by simp [hx])) (fun x hx => hnorm_ne x (by simp [hx]))
      let u1 := fun x : QPair => if (p : Int) ∣ x.a + s1 * x.b then intVal p (x.norm T D) else 0
      let u2 := fun x : QPair => if (p : Int) ∣ x.a + (T - s1) * x.b then intVal p (x.norm T D) else 0
      let U1' := (rest.map u1).sum
      let U2' := (rest.map u2).sum
      let β := QPair.prodList T D rest
      let c' := natVal p β.content
      let β0 : QPair := ⟨β.a / (p : Int) ^ c', β.b / (p : Int) ^ c'⟩
      have hc'_eq : c' = min U1' U2' := ih_res.1
      have hβ0_or : SplitOriented T D s1 p U1' U2' β0 := ih_res.2
      have hβ_nz : β ≠ QPair.zero := by
        intro h0
        have hbn : β.norm T D = 0 := by rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
        exact hβ0_or.2.1 (by
          have : β = β0.scale ((p : Int) ^ c') := by
            cases hβ : β with
            | mk ba bb =>
                have hpc_ne : (p : Int) ^ c' ≠ 0 := int_pow_ne_zero c' (by have := hp.ne_zero; omega)
                have hpc_gcd : (p : Int) ^ c' ∣ (β.content : Int) := by
                  rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
                have ha : (p : Int) ^ c' ∣ ba := by simpa [hβ] using Int.dvd_trans hpc_gcd (Int.gcd_dvd_left _ _)
                have hb : (p : Int) ^ c' ∣ bb := by simpa [hβ] using Int.dvd_trans hpc_gcd (Int.gcd_dvd_right _ _)
                simp only [β0, QPair.scale, hβ]; congr 1
                · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel ha).symm
                · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hb).symm
          rw [this, QPair.norm_scale] at hbn
          rcases Int.mul_eq_zero.mp hbn with hp0 | h0'
          · exact False.elim (int_pow_ne_zero 2 (int_pow_ne_zero c' (by have := hp.ne_zero; omega)) hp0)
          · exact h0')
      have hβ_scale : β = β0.scale ((p : Int) ^ c') := by
        cases hβ : β with
        | mk ba bb =>
            have hpc_gcd : (p : Int) ^ c' ∣ (β.content : Int) := by
              rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
            have ha : (p : Int) ^ c' ∣ ba := by simpa [hβ] using Int.dvd_trans hpc_gcd (Int.gcd_dvd_left _ _)
            have hb : (p : Int) ^ c' ∣ bb := by simpa [hβ] using Int.dvd_trans hpc_gcd (Int.gcd_dvd_right _ _)
            simp only [β0, QPair.scale, hβ]; congr 1
            · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel ha).symm
            · rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hb).symm
      have hγ_scale : QPair.prodList T D (α :: rest) = (α.mul T D β0).scale ((p : Int) ^ c') := by
        change α.mul T D β = _
        rw [hβ_scale, QPair.mul_scale]
      let P := α.mul T D β0
      let c0 := natVal p P.content
      let γ0 : QPair := ⟨P.a / (p : Int) ^ c0, P.b / (p : Int) ^ c0⟩
      have hP_ne : P.norm T D ≠ 0 := by
        dsimp only [P]; rw [QPair.norm_mul]; exact Int.mul_ne_zero hα_ne hβ0_or.2.1
      have hP_nz : P ≠ QPair.zero := by
        intro h0; apply hP_ne; rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
      have hc_eq : natVal p (QPair.prodList T D (α :: rest)).content = c0 + c' := by
        rw [hγ_scale]
        have hcont : ((P.scale ((p : Int) ^ c')).content) = p ^ c' * P.content := by
          have := QPair.content_scale_nat (p ^ c') P
          simpa [Int.natCast_pow] using this
        rw [hcont, natVal_mul hp (nat_pow_ne_zero c' hp.ne_zero)
            (Nat.ne_of_gt (QPair.content_pos_of_ne_zero hP_nz)), natVal_prime_pow hp]
        omega
      -- Helper to identify normalized quotient of P.scale (p^c') with normalized quotient of P
      have hγ_quot_eq : (⟨(QPair.prodList T D (α :: rest)).a /
            (p : Int) ^ natVal p (QPair.prodList T D (α :: rest)).content,
          (QPair.prodList T D (α :: rest)).b /
            (p : Int) ^ natVal p (QPair.prodList T D (α :: rest)).content⟩ : QPair) = γ0 := by
        rw [hc_eq, hγ_scale]
        have hpc0c'_ne : (p : Int) ^ (c0 + c') ≠ 0 := int_pow_ne_zero (c0 + c') (Int.ofNat_ne_zero.mpr hp.ne_zero)
        have hpc0_gcd : (p : Int) ^ c0 ∣ (P.content : Int) := by
          rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
        have hPa : P.a = (p : Int) ^ c0 * (P.a / (p : Int) ^ c0) := by
          rw [Int.mul_comm]; exact (Int.ediv_mul_cancel (Int.dvd_trans hpc0_gcd (Int.gcd_dvd_left _ _))).symm
        have hPb : P.b = (p : Int) ^ c0 * (P.b / (p : Int) ^ c0) := by
          rw [Int.mul_comm]; exact (Int.ediv_mul_cancel (Int.dvd_trans hpc0_gcd (Int.gcd_dvd_right _ _))).symm
        simp only [QPair.scale]
        have heq_pow : (p : Int) ^ c' * (p : Int) ^ c0 = (p : Int) ^ (c0 + c') := by
          rw [← Int.pow_add, Nat.add_comm c' c0]
        have hdiv_a : ((p : Int) ^ c' * P.a) / (p : Int) ^ (c0 + c') = P.a / (p : Int) ^ c0 := by
          calc ((p : Int) ^ c' * P.a) / (p : Int) ^ (c0 + c')
              = ((p : Int) ^ c' * ((p : Int) ^ c0 * (P.a / (p : Int) ^ c0))) / (p : Int) ^ (c0 + c') := by rw [← hPa]
            _ = ((P.a / (p : Int) ^ c0) * ((p : Int) ^ c' * (p : Int) ^ c0)) / (p : Int) ^ (c0 + c') := by grind
            _ = ((P.a / (p : Int) ^ c0) * (p : Int) ^ (c0 + c')) / (p : Int) ^ (c0 + c') := by rw [heq_pow]
            _ = P.a / (p : Int) ^ c0 := Int.mul_ediv_cancel _ hpc0c'_ne
        have hdiv_b : ((p : Int) ^ c' * P.b) / (p : Int) ^ (c0 + c') = P.b / (p : Int) ^ c0 := by
          calc ((p : Int) ^ c' * P.b) / (p : Int) ^ (c0 + c')
              = ((p : Int) ^ c' * ((p : Int) ^ c0 * (P.b / (p : Int) ^ c0))) / (p : Int) ^ (c0 + c') := by rw [← hPb]
            _ = ((P.b / (p : Int) ^ c0) * ((p : Int) ^ c' * (p : Int) ^ c0)) / (p : Int) ^ (c0 + c') := by grind
            _ = ((P.b / (p : Int) ^ c0) * (p : Int) ^ (c0 + c')) / (p : Int) ^ (c0 + c') := by rw [heq_pow]
            _ = P.b / (p : Int) ^ c0 := Int.mul_ediv_cancel _ hpc0c'_ne
        rw [hdiv_a, hdiv_b]
      change natVal p (QPair.prodList T D (α :: rest)).content =
          min ((α :: rest).map u1).sum ((α :: rest).map u2).sum ∧
        SplitOriented T D s1 p ((α :: rest).map u1).sum ((α :: rest).map u2).sum
          ⟨(QPair.prodList T D (α :: rest)).a / (p : Int) ^ natVal p (QPair.prodList T D (α :: rest)).content,
           (QPair.prodList T D (α :: rest)).b / (p : Int) ^ natVal p (QPair.prodList T D (α :: rest)).content⟩
      rw [hγ_quot_eq]
      by_cases h1 : (p : Int) ∣ α.a + s1 * α.b
      · have h2 : ¬ (p : Int) ∣ α.a + (T - s1) * α.b := fun hd =>
          split_prim_not_both hp hdisc hs α hα_prim ⟨h1, hd⟩
        have hcomb := splitOriented_single_combine hp hdisc hs α hα_prim hα_ne h1 β0 U1' U2' hβ0_or
        simp only [List.map_cons, List.sum_cons, u1, u2, h1, h2, ite_true, ite_false, Nat.zero_add]
        refine ⟨?_, ?_⟩
        · rw [hc_eq, hc'_eq, Nat.add_comm (intVal p (α.norm T D)) U1']
          exact hcomb.1
        · rw [Nat.add_comm (intVal p (α.norm T D)) U1']
          exact hcomb.2
      · by_cases h2 : (p : Int) ∣ α.a + (T - s1) * α.b
        · have hs2 : (p : Int) ∣ (T - s1) ^ 2 - T * (T - s1) + D := by
            rw [split_root_quad_sym]; exact hs
          have hα_s2 : (p : Int) ∣ α.a + (T - s1) * α.b := h2
          have hcomb := splitOriented_single_combine hp hdisc hs2 α hα_prim hα_ne hα_s2 β0 U2' U1'
            (splitOriented_symm hβ0_or)
          have heq_t : T - (T - s1) = s1 := by omega
          have hc_eq' : c0 + min U2' U1' = min (U2' + intVal p (α.norm T D)) U1' := hcomb.1
          have hmin_symm : min U1' U2' = min U2' U1' := Nat.min_comm _ _
          have hmin_symm2 : min U1' (intVal p (α.norm T D) + U2') = min (U2' + intVal p (α.norm T D)) U1' := by
            rw [Nat.min_comm, Nat.add_comm]
          simp only [List.map_cons, List.sum_cons, u1, u2, h1, h2, ite_true, ite_false, Nat.zero_add]
          refine ⟨?_, ?_⟩
          · rw [hc_eq, hc'_eq, hmin_symm, hmin_symm2]
            exact hc_eq'
          · have hsym := splitOriented_symm hcomb.2
            rw [heq_t] at hsym
            change SplitOriented T D s1 p U1' (intVal p (α.norm T D) + U2') γ0
            rw [Nat.add_comm]
            exact hsym
        · have hnot_n : ¬ (p : Int) ∣ α.norm T D := by
            intro hn
            rcases (split_dvd_norm_iff_either hp hs α).mp hn with hs1 | hs2'
            · exact h1 hs1
            · exact h2 hs2'
          have hv0 : intVal p (α.norm T D) = 0 := (intVal_eq_zero_iff hp.two_le hα_ne).mpr hnot_n
          have hunit := unit_norm_preserves_local_content T D p hp α β0
            hnot_n (by
              intro h0
              have : β0.norm T D = 0 := by rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
              exact hβ0_or.2.1 this)
          have hc0_eq0 : c0 = 0 := by
            dsimp only [c0, P]
            rw [hunit.2]
            exact natVal_of_not_dvd (Nat.ne_of_gt (by
              apply QPair.content_pos_of_ne_zero; intro h0
              have : β0.norm T D = 0 := by rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
              exact hβ0_or.2.1 this)) hβ0_or.1
          have hγ0_eq_P : γ0 = P := by simp only [γ0, hc0_eq0, Int.pow_zero, Int.ediv_one]
          simp only [List.map_cons, List.sum_cons, u1, u2, h1, h2, ite_false, Nat.zero_add]
          refine ⟨?_, ?_⟩
          · rw [hc_eq, hc0_eq0, Nat.zero_add, hc'_eq]
          · rw [hγ0_eq_P]
            refine ⟨?_, hP_ne, ?_, ?_, ?_⟩
            · dsimp only [P]
              intro hpP
              have hval_p : natVal p (α.mul T D β0).content ≥ 1 :=
                (pow_dvd_iff_le_natVal hp.two_le (Nat.ne_of_gt (QPair.content_pos_of_ne_zero hP_nz))).mp (by simpa using hpP)
              have hval_0 : natVal p (α.mul T D β0).content = 0 := hc0_eq0
              omega
            · intro hgt
              have h1 := hβ0_or.2.2.1 hgt
              have hvn : intVal p (P.norm T D) = U1' - U2' := by
                dsimp only [P]; rw [QPair.norm_mul, intVal_mul hp hα_ne hβ0_or.2.1, hv0, Nat.zero_add, h1.1]
              have hP_s1 : (p : Int) ∣ P.a + s1 * P.b := by
                dsimp only [P]; rw [split_mul_mod_id]
                exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h1.2.1)
                  (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs))
              have hP_ns2 : ¬ (p : Int) ∣ P.a + (T - s1) * P.b := by
                intro hp2
                have hhm := hP_s2_iff_unit hp hs α β0 h2 hp2
                exact h1.2.2 hhm
              exact ⟨hvn, hP_s1, hP_ns2⟩
            · intro hgt
              have h2' := hβ0_or.2.2.2.1 hgt
              have hvn : intVal p (P.norm T D) = U2' - U1' := by
                dsimp only [P]; rw [QPair.norm_mul, intVal_mul hp hα_ne hβ0_or.2.1, hv0, Nat.zero_add, h2'.1]
              have hs2 : (p : Int) ∣ (T - s1) ^ 2 - T * (T - s1) + D := by
                rw [split_root_quad_sym]; exact hs
              have hP_s2 : (p : Int) ∣ P.a + (T - s1) * P.b := by
                dsimp only [P]; rw [split_mul_mod_id]
                exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h2'.2.1)
                  (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs2))
              have hP_ns1 : ¬ (p : Int) ∣ P.a + s1 * P.b := by
                intro hp1
                have hhm : (p : Int) ∣ β0.a + s1 * β0.b := by
                  dsimp only [P] at hp1
                  rw [split_mul_mod_id] at hp1
                  have hprod : (p : Int) ∣ (α.a + s1 * α.b) * (β0.a + s1 * β0.b) := by
                    have heq : (α.a + s1 * α.b) * (β0.a + s1 * β0.b) =
                        ((α.a + s1 * α.b) * (β0.a + s1 * β0.b) - (s1 ^ 2 - T * s1 + D) * α.b * β0.b) +
                          (s1 ^ 2 - T * s1 + D) * α.b * β0.b := by omega
                    rw [heq]
                    exact Int.dvd_add hp1 (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs))
                  rcases hp.dvd_mul_int hprod with ha | hb
                  · exact False.elim (h1 ha)
                  · exact hb
                exact h2'.2.2 hhm
              exact ⟨hvn, hP_s2, hP_ns1⟩
            · intro heq
              dsimp only [P]; rw [QPair.norm_mul]
              intro hdiv
              rcases hp.dvd_mul_int hdiv with ha | hb
              · exact hnot_n ha
              · exact hβ0_or.2.2.2.2 heq hb

/-- **N0 (Exact Unramified Split-Prime Orientation Content Formula)**:
For prime `p ∤ Δ` and split root `p ∣ s1^2 - T*s1 + D` (`s2 = T - s1`),
for any list `αs` of `p`-primitive nonzero-norm factors, the `p`-adic valuation of the
product content equals `min U_p V_p`, the minimum of the valuation sums along the two
oriented prime ideals above `p`. -/
theorem unramified_split_orientation_content (T D s1 : Int) (p : Nat)
    (hp : IsPrime p) (hdisc : ¬ (p : Int) ∣ disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (αs : List QPair)
    (hprim : ∀ α ∈ αs, ¬ p ∣ α.content)
    (hnorm_ne : ∀ α ∈ αs, α.norm T D ≠ 0) :
    let u1 := fun α : QPair => if (p : Int) ∣ α.a + s1 * α.b then intVal p (α.norm T D) else 0
    let u2 := fun α : QPair => if (p : Int) ∣ α.a + (T - s1) * α.b then intVal p (α.norm T D) else 0
    natVal p (QPair.prodList T D αs).content = min (αs.map u1).sum (αs.map u2).sum :=
  (split_ind_invariant T D s1 p hp hdisc hs αs hprim hnorm_ne).1

/-! ### N2_local: Nonmaximal Finite-Product Sufficient Condition -/

private theorem atMostOne_from_filter_le_one (T D : Int) (p : Nat)
    (α : QPair) (rest : List QPair)
    (hlen : ((α :: rest).filter (fun x => decide ((p : Int) ∣ x.norm T D))).length ≤ 1) :
    (¬ (p : Int) ∣ α.norm T D ∧ (rest.filter (fun x => decide ((p : Int) ∣ x.norm T D))).length ≤ 1) ∨
    (∀ β ∈ rest, ¬ (p : Int) ∣ β.norm T D) := by
  by_cases hx : (p : Int) ∣ α.norm T D
  · right
    have hflt_eq : (α :: rest).filter (fun x => decide ((p : Int) ∣ x.norm T D)) =
        α :: rest.filter (fun x => decide ((p : Int) ∣ x.norm T D)) := by
      simp [List.filter, hx]
    have hlen' : 1 + (rest.filter (fun y => decide ((p : Int) ∣ y.norm T D))).length ≤ 1 := by
      rw [hflt_eq, List.length_cons] at hlen; omega
    have hnil : rest.filter (fun y => decide ((p : Int) ∣ y.norm T D)) = [] := by
      cases hfl : rest.filter (fun y => decide ((p : Int) ∣ y.norm T D)) with
      | nil => rfl
      | cons z zs => rw [hfl, List.length_cons] at hlen'; omega
    intro β hβ hdiv
    have hmem : β ∈ rest.filter (fun y => decide ((p : Int) ∣ y.norm T D)) := by
      rw [List.mem_filter]; exact ⟨hβ, decide_eq_true hdiv⟩
    rw [hnil] at hmem; cases hmem
  · left
    have hflt_eq : (α :: rest).filter (fun x => decide ((p : Int) ∣ x.norm T D)) =
        rest.filter (fun x => decide ((p : Int) ∣ x.norm T D)) := by
      simp [List.filter, hx]
    rw [hflt_eq] at hlen
    exact ⟨hx, hlen⟩

private theorem nonmaximal_filter_le_one_content_val (T D : Int) (p k : Nat)
    (hp : IsPrime p) (hk : 2 ≤ k) (αs : List QPair)
    (hprim : ∀ α ∈ αs, ¬ p ∣ α.content)
    (hnorm_ne : ∀ α ∈ αs, α.norm T D ≠ 0)
    (hflt : (αs.filter (fun α => decide ((p : Int) ∣ α.norm T D))).length ≤ 1) :
    (QPair.prodList T D αs).norm T D ≠ 0 ∧
    k ∣ natVal p (QPair.prodList T D αs).content := by
  have _ := hk
  induction αs with
  | nil =>
      simp [QPair.prodList, QPair.one, QPair.norm, qNorm, QPair.content, natVal_one]
  | cons α rest ih =>
      have hα_ne : α.norm T D ≠ 0 := hnorm_ne α (by simp)
      have hrest_prim : ∀ x ∈ rest, ¬ p ∣ x.content := fun x hx => hprim x (by simp [hx])
      have hrest_ne : ∀ x ∈ rest, x.norm T D ≠ 0 := fun x hx => hnorm_ne x (by simp [hx])
      rcases atMostOne_from_filter_le_one T D p α rest hflt with
        ⟨hα_unit, hrest_flt⟩ | hall_unit
      · have ih_res := ih hrest_prim hrest_ne hrest_flt
        have hrest_nz : QPair.prodList T D rest ≠ QPair.zero := by
          intro h0; apply ih_res.1; rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
        have hu := unit_norm_preserves_local_content T D p hp α (QPair.prodList T D rest) hα_unit hrest_nz
        refine ⟨?_, ?_⟩
        · change (α.mul T D (QPair.prodList T D rest)).norm T D ≠ 0
          rw [QPair.norm_mul]; exact Int.mul_ne_zero hα_ne ih_res.1
        · change k ∣ natVal p (α.mul T D (QPair.prodList T D rest)).content
          rw [hu.2]; exact ih_res.2
      · have hrest_unit : ¬ (p : Int) ∣ (QPair.prodList T D rest).norm T D := by
          rw [QPair.prodList_norm]
          clear hrest_prim hflt ih hprim hnorm_ne
          induction rest with
          | nil => simp; exact fun h1 => hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp h1))
          | cons b bs ihb =>
              simp only [List.map_cons, List.prod_cons]
              intro hmul
              rcases hp.dvd_mul_int hmul with hb | hbs
              · exact hall_unit b (by simp) hb
              · exact ihb (fun x hx => hrest_ne x (List.mem_cons_of_mem b hx))
                  (fun x hx => hall_unit x (by simp [hx])) hbs
        have hα_nz : α ≠ QPair.zero := by
          intro h0; apply hα_ne; rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
        have hu := unit_norm_preserves_local_content T D p hp (QPair.prodList T D rest) α hrest_unit hα_nz
        have hα_nz_cont : α.content ≠ 0 := Nat.ne_of_gt (QPair.content_pos_of_ne_zero hα_nz)
        have hαc0 : natVal p α.content = 0 := natVal_of_not_dvd hα_nz_cont (hprim α (by simp))
        have hγ_ne : (QPair.prodList T D (α :: rest)).norm T D ≠ 0 := by
          change (α.mul T D (QPair.prodList T D rest)).norm T D ≠ 0
          rw [QPair.norm_mul]
          refine Int.mul_ne_zero hα_ne ?_
          intro h0; apply hrest_unit; rw [h0]; exact Int.dvd_zero _
        refine ⟨hγ_ne, ?_⟩
        change k ∣ natVal p (α.mul T D (QPair.prodList T D rest)).content
        rw [QPair.mul_comm, hu.2, hαc0]
        exact Nat.dvd_zero k

/-- **N2_local (Sufficient Nonmaximal Finite-Product Criterion)**:
In an arbitrary quadratic order `(T, D)`, if primitive inputs `α_i` have signed `k`-th-power
norms `|N(α_i)| = m_i^k` (`m_i > 0, k ≥ 2`), and at every conductor prime `p` (`¬ LocallyMaximalAt T D p`)
at most one factor in `αs` has `p ∣ N(α_i)`, then `(prodList T D αs).content` is a `k`-th power. -/
theorem multi_input_nonmaximal_sufficient (T D : Int) (k : Nat)
    (hk : 2 ≤ k) (αs : List QPair)
    (hprim : ∀ α ∈ αs, α.Primitive)
    (hpow : ∀ α ∈ αs, ∃ m : Nat, 0 < m ∧ (α.norm T D).natAbs = m ^ k)
    (hcond : ∀ p : Nat, IsPrime p → ¬ LocallyMaximalAt T D p →
      (αs.filter (fun α => decide ((p : Int) ∣ α.norm T D))).length ≤ 1) :
    let γ := QPair.prodList T D αs
    γ ≠ QPair.zero ∧ ∃ r : Nat, r ^ k = γ.content := by
  intro γ
  have hnorm_ne : ∀ α ∈ αs, α.norm T D ≠ 0 := by
    intro α hα; rcases hpow α hα with ⟨m, hm, hnorm⟩
    intro h0; have ha0 : (α.norm T D).natAbs = 0 := by rw [h0]; rfl
    rw [hnorm] at ha0; exact nat_pow_ne_zero k (Nat.ne_of_gt hm) ha0
  have hloc_prim : ∀ p : Nat, IsPrime p → ∀ α ∈ αs, ¬ p ∣ α.content := by
    intro p hp α hα; rw [hprim α hα]; exact fun hd => hp.ne_one (Nat.dvd_one.mp hd)
  have hγ_norm_ne : γ.norm T D ≠ 0 := by
    by_cases h2max : LocallyMaximalAt T D 2
    · exact (locally_maximal_finite_product_power_val T D 2 k isPrime_two h2max hk αs
        (hloc_prim 2 isPrime_two) hnorm_ne (fun α hα => by
          rcases hpow α hα with ⟨m, hm, hnorm⟩
          simp only [intVal, hnorm, natVal_pow isPrime_two (Nat.ne_of_gt hm)]
          exact Nat.dvd_mul_right k _)).1
    · exact (nonmaximal_filter_le_one_content_val T D 2 k isPrime_two hk αs
        (hloc_prim 2 isPrime_two) hnorm_ne (hcond 2 isPrime_two h2max)).1
  have hγ_nz : γ ≠ QPair.zero := by
    intro h0; apply hγ_norm_ne; rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
  have hγ_cont_ne : γ.content ≠ 0 := Nat.ne_of_gt (QPair.content_pos_of_ne_zero hγ_nz)
  refine ⟨hγ_nz, ?_⟩
  rw [isPow_iff_forall_prime_dvd_natVal hγ_cont_ne (by omega)]
  intro p hp
  by_cases hmax : LocallyMaximalAt T D p
  · exact (locally_maximal_finite_product_power_val T D p k hp hmax hk αs
      (hloc_prim p hp) hnorm_ne (fun α hα => by
        rcases hpow α hα with ⟨m, hm, hnorm⟩
        simp only [intVal, hnorm, natVal_pow hp (Nat.ne_of_gt hm)]
        exact Nat.dvd_mul_right k _)).2.2
  · exact (nonmaximal_filter_le_one_content_val T D p k hp hk αs
      (hloc_prim p hp) hnorm_ne (hcond p hp hmax)).2

end QuadraticPowerContent
