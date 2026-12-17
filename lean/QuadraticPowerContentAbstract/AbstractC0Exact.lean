import QuadraticPowerContentAbstract.AbstractTheorems

/-!
# Exact Abstract `C0` Transport (`R2-F01` Remediation)

Transports every exact residue-sensitive `C0` classification theorem from
`QuadraticPowerContent/ConductorClassification.lean` to arbitrary quadratic number
field orders `quadraticOrder K f` (`1 ≤ f`) without weakening equalities to inequalities
and without adding stronger hypotheses.

Each theorem uses the intrinsic `𝓞 K`-basis adapted coordinates relative to any
quadratic integral basis `B : QIntBasis (𝓞 K) T D`:
* `a := B.basis.repr (α : 𝓞 K) 0` and `b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h`,
* `c := B.basis.repr (β : 𝓞 K) 0` and `d := B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h`,
where `h = f.factorization p`.
-/

namespace QuadraticPowerContentAbstract

open QuadraticPowerContent
open scoped NumberField

section AbstractC0Exact

private theorem coe_mul_ne_zero_of_norm {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f)
    {α β : quadraticOrder K f} (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0) :
    α * β ≠ 0 := by
  have hmul_norm : Algebra.norm ℤ (α * β) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hA hB
  intro h0
  apply hmul_norm
  let B' := B.orderBasis hf
  rw [h0, B'.norm_eq_qNorm 0, B'.coord_zero]
  simp only [QPair.zero, QPair.norm, qNorm]
  ring

private theorem orderBasis_a_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f)
    (α : quadraticOrder K f) :
    B.basis.repr (α : 𝓞 K) 0 = (B.orderBasis hf).basis.repr α 0 :=
  congrArg QPair.a (B.orderBasis_coord_coe hf α)

private theorem adapted_b_eq_div {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    (α : quadraticOrder K f) :
    B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p =
      ((f / p ^ f.factorization p : ℕ) : ℤ) * (B.orderBasis hf).basis.repr α 1 := by
  have hb1 : B.basis.repr (α : 𝓞 K) 1 = (f : ℤ) * (B.orderBasis hf).basis.repr α 1 :=
    congrArg QPair.b (B.orderBasis_coord_coe hf α)
  rw [hb1]
  exact div_f_mul_eq_u_mul f p hp ((B.orderBasis hf).basis.repr α 1)

private theorem adapted_coord_primitivity_intrinsic {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    (α : quadraticOrder K f) :
    IsLocallyPrimitive p α ↔
      ¬ p ∣ Int.gcd (B.basis.repr (α : 𝓞 K) 0)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
  have hprim := adapted_coord_primitivity B hf hp α
  dsimp only at hprim
  rw [hprim, ← orderBasis_a_eq B hf α, ← adapted_b_eq_div B hf hp α]

private theorem adapted_coord_norm_intrinsic {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    (α : quadraticOrder K f) :
    Algebra.norm ℤ α =
      adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
  have hn := adapted_coord_norm_eq B (p := p) hf α
  dsimp only at hn
  rw [hn, ← orderBasis_a_eq B hf α, ← adapted_b_eq_div B hf hp α]

private theorem adapted_coord_mul_intrinsic {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    (α β : quadraticOrder K f) :
    B.basis.repr ((α * β : quadraticOrder K f) : 𝓞 K) 0 =
      adaptedX p (f.factorization p) D (B.basis.repr (α : 𝓞 K) 0)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (β : 𝓞 K) 0)
        (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ∧
    B.basis.repr ((α * β : quadraticOrder K f) : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p =
      adaptedY p (f.factorization p) T (B.basis.repr (α : 𝓞 K) 0)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (β : 𝓞 K) 0)
        (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
  have hmul := adapted_coord_mul_eq B (p := p) hf α β
  dsimp only at hmul
  rw [← orderBasis_a_eq B hf (α * β), ← orderBasis_a_eq B hf α, ← orderBasis_a_eq B hf β,
    ← adapted_b_eq_div B hf hp α, ← adapted_b_eq_div B hf hp β,
    ← adapted_b_eq_div B hf hp (α * β)] at hmul
  exact hmul

private theorem adapted_coord_content_intrinsic {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    {α β : quadraticOrder K f} (hαβ : α * β ≠ 0) :
    ringContentVal p (α * β) =
      natVal p (Int.gcd
        (adaptedX p (f.factorization p) D (B.basis.repr (α : 𝓞 K) 0)
          (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
          (B.basis.repr (β : 𝓞 K) 0)
          (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p))
        (adaptedY p (f.factorization p) T (B.basis.repr (α : 𝓞 K) 0)
          (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
          (B.basis.repr (β : 𝓞 K) 0)
          (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p))) := by
  have hce := adapted_coord_content_eq B hf hp hαβ
  dsimp only at hce
  rw [← orderBasis_a_eq B hf α, ← orderBasis_a_eq B hf β,
    ← adapted_b_eq_div B hf hp α, ← adapted_b_eq_div B hf hp β] at hce
  exact hce

private theorem norm_val_intrinsic {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    {α : quadraticOrder K f} (hA : Algebra.norm ℤ α ≠ 0) :
    intVal p (adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) =
      (Algebra.norm ℤ α).natAbs.factorization p := by
  rw [← adapted_coord_norm_intrinsic B hf hp α, intVal_eq_natAbs_factorization hp hA]

private theorem res_mul_coord_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) (a1 b c1 d : ℤ) :
    B.basis.repr (B.ofCoord ⟨a1, b⟩ * B.ofCoord ⟨c1, d⟩) 0 = compX D a1 b c1 d ∧
    B.basis.repr (B.ofCoord ⟨a1, b⟩ * B.ofCoord ⟨c1, d⟩) 1 = compY T a1 b c1 d := by
  have hm := B.coord_mul (B.ofCoord ⟨a1, b⟩) (B.ofCoord ⟨c1, d⟩)
  rw [B.coord_ofCoord, B.coord_ofCoord] at hm
  have hx := congrArg QPair.a hm
  have hy := congrArg QPair.b hm
  simpa [QIntBasis.coord, QPair.mul] using And.intro hx hy

private theorem res_norm_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) (a1 b : ℤ) :
    Algebra.norm ℤ (B.ofCoord ⟨a1, b⟩) = qNorm T D a1 b := by
  rw [B.norm_eq_qNorm, B.coord_ofCoord]
  rfl

private theorem res_norm_val_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {p : ℕ} (hp : p.Prime)
    {a1 b : ℤ} (hne : qNorm T D a1 b ≠ 0) :
    (Algebra.norm ℤ (B.ofCoord ⟨a1, b⟩)).natAbs.factorization p = intVal p (qNorm T D a1 b) := by
  rw [res_norm_eq B a1 b, intVal_eq_natAbs_factorization hp hne]

private theorem res_primitivity_iff {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) (p : ℕ) (a1 b : ℤ) :
    IsLocallyPrimitive p (B.ofCoord ⟨a1, b⟩) ↔ ¬ p ∣ Int.gcd a1 b := by
  rw [isLocallyPrimitive_iff_coord B.basis p]
  have ha : B.basis.repr (B.ofCoord ⟨a1, b⟩) 0 = a1 := congrArg QPair.a (B.coord_ofCoord _)
  have hb : B.basis.repr (B.ofCoord ⟨a1, b⟩) 1 = b := congrArg QPair.b (B.coord_ofCoord _)
  rw [ha, hb]

private theorem residual_ofCoord_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (_hf : 1 ≤ f) (hp : p.Prime)
    (α : quadraticOrder K f)
    (hdep : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p) :
    let h := f.factorization p
    let a1 := B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h
    let b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h
    (α : 𝓞 K) = (p : 𝓞 K) ^ h * B.ofCoord ⟨a1, b⟩ := by
  let h := f.factorization p
  have hdep' : depth p h (B.basis.repr (α : 𝓞 K) 0) = h := hdep
  have ha_dvd : (p : ℤ) ^ h ∣ B.basis.repr (α : 𝓞 K) 0 := by
    rw [← hdep']
    exact pow_depth_dvd hp.two_le _
  have ha_eq : B.basis.repr (α : 𝓞 K) 0 = (p : ℤ) ^ h * (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel ha_dvd).symm
  have hmem : (f : ℤ) ∣ B.basis.repr (α : 𝓞 K) 1 := (mem_quadraticOrder_iff B f α.1).mp α.2
  have hph_f : (p : ℤ) ^ h ∣ (f : ℤ) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd]
    exact Nat.ordProj_dvd f p
  have hb_dvd : (p : ℤ) ^ h ∣ B.basis.repr (α : 𝓞 K) 1 := Int.dvd_trans hph_f hmem
  have hb_eq : B.basis.repr (α : 𝓞 K) 1 = (p : ℤ) ^ h * (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hb_dvd).symm
  apply B.coord_injective
  have hpow_coe : ((p : 𝓞 K) ^ h) = B.ofCoord ⟨(p : ℤ) ^ h, 0⟩ := by
    simp [QIntBasis.ofCoord]
  rw [hpow_coe, B.coord_mul, B.coord_ofCoord, B.coord_ofCoord]
  simp only [QIntBasis.coord, QPair.mul, compX, compY, mul_zero, sub_zero, add_zero, zero_mul, QPair.mk.injEq]
  exact ⟨ha_eq, hb_eq⟩

/-- **Exact Abstract C0 Case 0 (Unit norm)**:
If `p ∤ Algebra.norm ℤ α` or `p ∤ Algebra.norm ℤ β` in `quadraticOrder K f`, then `t = 0` and `M = 0`. -/
theorem abstract_C0_unit_norm {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hunit : ¬ (p : ℤ) ∣ Algebra.norm ℤ α ∨ ¬ (p : ℤ) ∣ Algebra.norm ℤ β) :
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    t = 0 ∧ M = 0 := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hunit' :
      ¬ (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ∨
      ¬ (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
        (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α, ← adapted_coord_norm_intrinsic B hf hp β]
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_unit_norm p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hab hcd hA' hB' hunit'
  dsimp only at hc ⊢
  rw [adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

/-- **Exact Abstract C0 Case 1 (Unequal depths)**:
When `p ∣ f`, `p ∣ N(α)`, `p ∣ N(β)`, and `depth p h a ≠ depth p h c`, we have
exact equality `t = min j ell` and `M = 2 * min j ell`. -/
theorem abstract_C0_unequal_depths {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hne : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) ≠
           depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0)) :
    let h := f.factorization p
    let j := depth p h (B.basis.repr (α : 𝓞 K) 0)
    let ell := depth p h (B.basis.repr (β : 𝓞 K) 0)
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    t = min j ell ∧ M = 2 * min j ell := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_unequal_depths p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hab hcd hA' hB' hdvdA' hdvdB' hne
  dsimp only at hc ⊢
  rw [adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

/-- **Exact Abstract C0 Case 2 (Equal shallow depths)**:
When `j = ell < h`, establishes exact `M = 2 * j`, exact factorization `Y = p^j * S0`,
exact valuation formula `t = min(2j, j + v_p(S0))` (`S0 = a1*d + c1*b + p^(h-j)*T*b*d`),
and coarse band `j ≤ t ≤ 2*j`. -/
theorem abstract_C0_equal_shallow {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (heq : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) =
           depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0))
    (hlt : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) < f.factorization p) :
    let h := f.factorization p
    let j := depth p h (B.basis.repr (α : 𝓞 K) 0)
    let a1 := B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ j
    let b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h
    let c1 := B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ j
    let d := B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h
    let S0 := a1 * d + c1 * b + (p : ℤ) ^ (h - j) * T * b * d
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    let Y := B.basis.repr ((α * β : quadraticOrder K f) : 𝓞 K) 1 / (p : ℤ) ^ h
    1 ≤ j ∧ M = 2 * j ∧
    Y = (p : ℤ) ^ j * S0 ∧
    t = EVal.minNat (2 * j) (EVal.add (.fin j) (eVal p S0)) ∧
    j ≤ t ∧ t ≤ 2 * j := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_equal_shallow p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hab hcd hA' hB' hdvdA' hdvdB' heq hlt
  have hmul := adapted_coord_mul_intrinsic B hf hp α β
  dsimp only at hc hmul ⊢
  rw [hmul.2, adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

/-- **Exact Abstract C0 Case 2 (`p = 2` parity tightening)**:
At `p = 2` in equal shallow depth, `2 ∣ S0` holds automatically, forcing `j + 1 ≤ ringContentVal 2 (α * β)`. -/
theorem abstract_C0_equal_shallow_prime_two_parity {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ}
    (hf : 1 ≤ f) (h2f : 2 ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive 2 α) (hβ : IsLocallyPrimitive 2 β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (2 : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (2 : ℤ) ∣ Algebra.norm ℤ β)
    (heq : depth 2 (f.factorization 2) (B.basis.repr (α : 𝓞 K) 0) =
           depth 2 (f.factorization 2) (B.basis.repr (β : 𝓞 K) 0))
    (hlt : depth 2 (f.factorization 2) (B.basis.repr (α : 𝓞 K) 0) < f.factorization 2) :
    let h := f.factorization 2
    let j := depth 2 h (B.basis.repr (α : 𝓞 K) 0)
    let a1 := B.basis.repr (α : 𝓞 K) 0 / (2 : ℤ) ^ j
    let b := B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ h
    let c1 := B.basis.repr (β : 𝓞 K) 0 / (2 : ℤ) ^ j
    let d := B.basis.repr (β : 𝓞 K) 1 / (2 : ℤ) ^ h
    let S0 := a1 * d + c1 * b + (2 : ℤ) ^ (h - j) * T * b * d
    (2 : ℤ) ∣ S0 ∧ j + 1 ≤ ringContentVal 2 (α * β) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hh : 1 ≤ f.factorization 2 := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) h2f
  have hab : ¬ 2 ∣ Int.gcd (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) :=
    (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd : ¬ 2 ∣ Int.gcd (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) :=
    (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm 2 (f.factorization 2) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm 2 (f.factorization 2) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : ((2 : ℕ) : ℤ) ∣ adaptedNorm 2 (f.factorization 2) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : ((2 : ℕ) : ℤ) ∣ adaptedNorm 2 (f.factorization 2) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_equal_shallow_prime_two_parity (f.factorization 2) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ f.factorization 2)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (2 : ℤ) ^ f.factorization 2)
    hh hab hcd hA' hB' hdvdA' hdvdB' heq hlt
  dsimp only at hc ⊢
  rw [adapted_coord_content_intrinsic B hf hp hαβ_ne]
  exact hc

/-- **Exact Abstract C0 Case 3 (`C0-S`, Saturated depths `j = ell = h`)**:
Defines residual `𝓞 K`-elements `α_res = a1 + b ω`, `β_res = c1 + d ω` (`α = p^h α_res`, `β = p^h β_res`),
and establishes both the exact `C0-S` formula `v_p(t) = min(2h + v_p(σ), h + v_p(ρ))` and the exact
`G0`-equivalent formula `t = min(2h + min(a0, b0), h + v_p(ρ))`. -/
theorem abstract_C0_saturated {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p) :
    let h := f.factorization p
    let a1 := B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h
    let b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h
    let c1 := B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h
    let d := B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h
    let α_res : 𝓞 K := B.ofCoord ⟨a1, b⟩
    let β_res : 𝓞 K := B.ofCoord ⟨c1, d⟩
    let σ := B.basis.repr (α_res * β_res) 0
    let ρ := B.basis.repr (α_res * β_res) 1
    let a0 := (Algebra.norm ℤ α_res).natAbs.factorization p
    let b0 := (Algebra.norm ℤ β_res).natAbs.factorization p
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    let X := B.basis.repr ((α * β : quadraticOrder K f) : 𝓞 K) 0
    let Y := B.basis.repr ((α * β : quadraticOrder K f) : 𝓞 K) 1 / (p : ℤ) ^ h
    (α : 𝓞 K) = (p : 𝓞 K) ^ h * α_res ∧ (β : 𝓞 K) = (p : 𝓞 K) ^ h * β_res ∧
    IsLocallyPrimitive p α_res ∧ IsLocallyPrimitive p β_res ∧
    Algebra.norm ℤ α_res ≠ 0 ∧ Algebra.norm ℤ β_res ≠ 0 ∧
    ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ d ∧
    X = (p : ℤ) ^ (2 * h) * σ ∧ Y = (p : ℤ) ^ h * ρ ∧
    M = 2 * h + min a0 b0 ∧
    EVal.fin t = EVal.min (EVal.add (.fin (2 * h)) (eVal p σ)) (EVal.add (.fin h) (eVal p ρ)) ∧
    t = EVal.minNat (2 * h + min a0 b0) (EVal.add (.fin h) (eVal p ρ)) := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hsat := C0_saturated p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hab hcd hA' hB' hdvdA' hdvdB' hj hell
  have hmul := adapted_coord_mul_intrinsic B hf hp α β
  have hres := res_mul_coord_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
  have hσ := hres.1
  have hρ := hres.2
  have hnα := res_norm_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
  have hnβ := res_norm_eq B
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
  dsimp only at hsat hmul ⊢
  refine ⟨residual_ofCoord_eq B hf hp α hj, residual_ofCoord_eq B hf hp β hell, ?_, ?_,
    ?_, ?_, hsat.2.2.2.2.1, hsat.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [res_primitivity_iff]; exact hsat.2.2.1
  · rw [res_primitivity_iff]; exact hsat.2.2.2.1
  · rw [hnα]; exact hsat.1
  · rw [hnβ]; exact hsat.2.1
  · rw [hmul.1, hσ]; exact hsat.2.2.2.2.2.2.1
  · rw [hmul.2, hρ]; exact hsat.2.2.2.2.2.2.2.1
  · rw [res_norm_val_eq B hp hsat.1, res_norm_val_eq B hp hsat.2.1,
      ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
    exact hsat.2.2.2.2.2.2.2.2.1
  · rw [hσ, hρ, adapted_coord_content_intrinsic B hf hp hαβ_ne]
    exact hsat.2.2.2.2.2.2.2.2.2.1
  · rw [res_norm_val_eq B hp hsat.1, res_norm_val_eq B hp hsat.2.1, hρ,
      adapted_coord_content_intrinsic B hf hp hαβ_ne]
    exact hsat.2.2.2.2.2.2.2.2.2.2

/-- **Exact Abstract C0 §4 Row 1 & Row 3a (`min a0 b0 = 0`)**:
Covers inert primes and split/ramified cases with at least one residual `p`-unit norm:
`M = 2*h`, `t = h + min(h, v_p(ρ))`, and `h ≤ t ≤ 2*h`. -/
theorem abstract_C0_saturated_min_zero {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p)
    (hmin0 :
      let h := f.factorization p
      let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      min ((Algebra.norm ℤ α_res).natAbs.factorization p) ((Algebra.norm ℤ β_res).natAbs.factorization p) = 0) :
    let h := f.factorization p
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let ρ := B.basis.repr (α_res * β_res) 1
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    M = 2 * h ∧
    t = h + EVal.minNat h (eVal p ρ) ∧
    h ≤ t ∧ t ≤ 2 * h := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.1
  have hFb_ne : qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.2.1
  have hmin0' : min
      (intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)))
      (intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p))) = 0 := by
    dsimp only at hmin0
    rw [← res_norm_val_eq B hp hFa_ne, ← res_norm_val_eq B hp hFb_ne]
    exact hmin0
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_saturated_min_zero p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hab hcd hA' hB' hdvdA' hdvdB' hj hell hmin0'
  have hρ := (res_mul_coord_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)).2
  dsimp only at hc ⊢
  rw [hρ, adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

private theorem residual_norm_zero_val_of_inert {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {p : ℕ} (hp : p.Prime)
    (hinert : (Ideal.span {(p : 𝓞 K)}).IsPrime)
    {x : 𝓞 K} (hx : IsLocallyPrimitive p x) (hx_ne : Algebra.norm ℤ x ≠ 0) :
    (Algebra.norm ℤ x).natAbs.factorization p = 0 := by
  have hndvd : ¬ (p : ℤ) ∣ Algebra.norm ℤ x := by
    intro hdvd
    let a := (B.coord x).a
    let b := (B.coord x).b
    let xconj : 𝓞 K := B.ofCoord ⟨a + T * b, -b⟩
    have hmul : x * xconj = ((Algebra.norm ℤ x : ℤ) : 𝓞 K) := by
      apply B.coord_injective
      nth_rw 1 [← B.ofCoord_coord x]
      have hnc : B.coord ((Algebra.norm ℤ x : ℤ) : 𝓞 K) = ⟨Algebra.norm ℤ x, 0⟩ := by
        have hx0 : ((Algebra.norm ℤ x : ℤ) : 𝓞 K) = B.ofCoord ⟨Algebra.norm ℤ x, 0⟩ := by
          simp [QIntBasis.ofCoord]
        rw [hx0, B.coord_ofCoord]
      rw [B.coord_mul, B.coord_ofCoord, B.coord_ofCoord, hnc, B.norm_eq_qNorm]
      simp only [QPair.mul, compX, compY, QPair.norm, qNorm, QPair.mk.injEq]
      constructor <;> ring
    have hmem : x * xconj ∈ Ideal.span {(p : 𝓞 K)} := by
      rw [hmul, Ideal.mem_span_singleton]
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨(k : 𝓞 K), by exact_mod_cast hk⟩
    rcases hinert.mem_or_mem hmem with hx_mem | hc_mem
    · rw [Ideal.mem_span_singleton] at hx_mem
      have hcd := (dvd_iff_dvd_coords B.basis p x).mp hx_mem
      have hp_gcd : p ∣ Int.gcd (B.basis.repr x 0) (B.basis.repr x 1) :=
        Int.dvd_gcd hcd.1 hcd.2
      exact (isLocallyPrimitive_iff_coord B.basis p x).mp hx hp_gcd
    · rw [Ideal.mem_span_singleton] at hc_mem
      have hcd := (dvd_iff_dvd_coords B.basis p xconj).mp hc_mem
      have hxc0 : B.basis.repr xconj 0 = a + T * b := congrArg QPair.a (B.coord_ofCoord _)
      have hxc1 : B.basis.repr xconj 1 = -b := congrArg QPair.b (B.coord_ofCoord _)
      have hpb : (p : ℤ) ∣ b := Int.dvd_neg.mp (hxc1 ▸ hcd.2)
      have haT : (p : ℤ) ∣ a + T * b := hxc0 ▸ hcd.1
      have hpa : (p : ℤ) ∣ a := by
        have hsub : (p : ℤ) ∣ (a + T * b) - T * b := Int.dvd_sub haT (Int.dvd_mul_of_dvd_right hpb)
        simpa [add_sub_cancel_right] using hsub
      have hp_gcd : p ∣ Int.gcd (B.basis.repr x 0) (B.basis.repr x 1) := Int.dvd_gcd hpa hpb
      exact (isLocallyPrimitive_iff_coord B.basis p x).mp hx hp_gcd
  rw [← intVal_eq_natAbs_factorization hp hx_ne]
  exact (intVal_eq_zero_iff hp.two_le hx_ne).mpr hndvd

/-- **Exact Abstract C0 §4 Row 1 (Inert prime `(Ideal.span {(p : 𝓞 K)}).IsPrime`)**:
In the saturated regime at an inert rational prime `p`, both residual norm valuations vanish
(`a0 = 0 ∧ b0 = 0`), `M = 2*h`, `t = h + min(h, v_p(ρ))`, and `h ≤ t ≤ 2*h`. -/
theorem abstract_C0_saturated_inert {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    (hinert : (Ideal.span {(p : 𝓞 K)}).IsPrime)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p) :
    let h := f.factorization p
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let a0 := (Algebra.norm ℤ α_res).natAbs.factorization p
    let b0 := (Algebra.norm ℤ β_res).natAbs.factorization p
    let ρ := B.basis.repr (α_res * β_res) 1
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    a0 = 0 ∧ b0 = 0 ∧
    M = 2 * h ∧
    t = h + EVal.minNat h (eVal p ρ) ∧
    h ≤ t ∧ t ≤ 2 * h := by
  have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
  have ha0 : (Algebra.norm ℤ (B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p,
      B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p⟩)).natAbs.factorization p = 0 :=
    residual_norm_zero_val_of_inert B hp hinert hsat.2.2.1 hsat.2.2.2.2.1
  have hb0 : (Algebra.norm ℤ (B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p,
      B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p⟩)).natAbs.factorization p = 0 :=
    residual_norm_zero_val_of_inert B hp hinert hsat.2.2.2.1 hsat.2.2.2.2.2.1
  have hmin0 : min
      ((Algebra.norm ℤ (B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p,
        B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p⟩)).natAbs.factorization p)
      ((Algebra.norm ℤ (B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p,
        B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p⟩)).natAbs.factorization p) = 0 := by
    rw [ha0, hb0]; exact Nat.min_self 0
  have hm0 := abstract_C0_saturated_min_zero B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell hmin0
  exact ⟨ha0, hb0, hm0⟩

/-- **Exact Abstract C0 §4 Row 3b (Unramified `p ∤ discr K`, one residual norm positive)**:
Forces `¬ (p : ℤ) ∣ ρ`, `M = 2 * h`, and exact equality `t = h`. -/
theorem abstract_C0_saturated_unramified_one_pos {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    (hndisc : ¬ (p : ℤ) ∣ NumberField.discr K)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p)
    (hone :
      let h := f.factorization p
      let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      (0 < (Algebra.norm ℤ α_res).natAbs.factorization p ∧ (Algebra.norm ℤ β_res).natAbs.factorization p = 0) ∨
      ((Algebra.norm ℤ α_res).natAbs.factorization p = 0 ∧ 0 < (Algebra.norm ℤ β_res).natAbs.factorization p)) :
    let h := f.factorization p
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let ρ := B.basis.repr (α_res * β_res) 1
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    ¬ (p : ℤ) ∣ ρ ∧ M = 2 * h ∧ ringContentVal p (α * β) = h := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hndisc' : ¬ (p : ℤ) ∣ disc T D := by rwa [← ringOfIntegers_discr_eq B]
  have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.1
  have hFb_ne : qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.2.1
  have hone' :
      (0 < intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
          (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) ∧
       intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
          (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) = 0) ∨
      (intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
          (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) = 0 ∧
       0 < intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
          (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p))) := by
    dsimp only at hone
    rw [← res_norm_val_eq B hp hFa_ne, ← res_norm_val_eq B hp hFb_ne]
    exact hone
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_saturated_unramified_one_pos p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hndisc' hab hcd hA' hB' hdvdA' hdvdB' hj hell hone'
  have hρ := (res_mul_coord_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)).2
  dsimp only at hc ⊢
  rw [hρ, adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

/-- **Exact Abstract C0 §4 Row 2 (Ramified `p ∣ discr K`, including wild `p = 2`)**:
Residual valuations `a0, b0 ≤ 1`. When `a0 = 0 ∨ b0 = 0`, `M = 2*h` and `t = h + min(h, v_p(ρ))`.
When `a0 = 1 ∧ b0 = 1`, `M = 2*h + 1`, `p ∣ ρ`, `t = h + min(h + 1, v_p(ρ))`, and `h + 1 ≤ t ≤ 2*h + 1`. -/
theorem abstract_C0_saturated_ramified {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    (hdisc : (p : ℤ) ∣ NumberField.discr K)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p) :
    let h := f.factorization p
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let a0 := (Algebra.norm ℤ α_res).natAbs.factorization p
    let b0 := (Algebra.norm ℤ β_res).natAbs.factorization p
    let ρ := B.basis.repr (α_res * β_res) 1
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    a0 ≤ 1 ∧ b0 ≤ 1 ∧
    ((a0 = 0 ∨ b0 = 0) ∧ M = 2 * h ∧ t = h + EVal.minNat h (eVal p ρ) ∧ h ≤ t ∧ t ≤ 2 * h ∨
     a0 = 1 ∧ b0 = 1 ∧ M = 2 * h + 1 ∧ (p : ℤ) ∣ ρ ∧
       t = h + EVal.minNat (h + 1) (eVal p ρ) ∧ h + 1 ≤ t ∧ t ≤ 2 * h + 1) := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hmax : LocallyMaximalAt T D p := ringOfIntegers_maximalOrder B p hp_is
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdisc' : (p : ℤ) ∣ disc T D := by rwa [← ringOfIntegers_discr_eq B]
  have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.1
  have hFb_ne : qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.2.1
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_saturated_ramified p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hmax hdisc' hab hcd hA' hB' hdvdA' hdvdB' hj hell
  have hρ := (res_mul_coord_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)).2
  dsimp only at hc ⊢
  rw [hρ, res_norm_val_eq B hp hFa_ne, res_norm_val_eq B hp hFb_ne,
    adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

/-- **Exact Abstract C0 §4 Row 4 (Unramified `p ∤ discr K`, both residual positive, same orientation)**:
`¬ (p : ℤ) ∣ ρ` and exact equality `t = h`. -/
theorem abstract_C0_saturated_split_same {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    (hndisc : ¬ (p : ℤ) ∣ NumberField.discr K)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p)
    (ha0 :
      let h := f.factorization p
      let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      0 < (Algebra.norm ℤ α_res).natAbs.factorization p)
    (hb0 :
      let h := f.factorization p
      let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      0 < (Algebra.norm ℤ β_res).natAbs.factorization p)
    (hsame :
      let h := f.factorization p
      let a1 := B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h
      let b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h
      let c1 := B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h
      let d := B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h
      (p : ℤ) ∣ a1 * d - b * c1) :
    let h := f.factorization p
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let ρ := B.basis.repr (α_res * β_res) 1
    ¬ (p : ℤ) ∣ ρ ∧ ringContentVal p (α * β) = h := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hndisc' : ¬ (p : ℤ) ∣ disc T D := by rwa [← ringOfIntegers_discr_eq B]
  have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.1
  have hFb_ne : qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.2.1
  have ha0' : 0 < intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    dsimp only at ha0
    rw [← res_norm_val_eq B hp hFa_ne]
    exact ha0
  have hb0' : 0 < intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    dsimp only at hb0
    rw [← res_norm_val_eq B hp hFb_ne]
    exact hb0
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_saturated_split_same p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hndisc' hab hcd hA' hB' hdvdA' hdvdB' hj hell ha0' hb0' hsame
  have hρ := (res_mul_coord_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)).2
  dsimp only at hc ⊢
  rw [hρ, adapted_coord_content_intrinsic B hf hp hαβ_ne]
  exact hc

/-- **Exact Abstract C0 §4 Row 5 (Split opposite orientation, `a0 ≠ b0`)**:
`ρ ≠ 0`, `v_p(ρ) = min a0 b0`, `t = h + min a0 b0`, and `t = M - h`. -/
theorem abstract_C0_saturated_split_opp_uneq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p)
    (ha0 :
      let h := f.factorization p
      let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      0 < (Algebra.norm ℤ α_res).natAbs.factorization p)
    (hb0 :
      let h := f.factorization p
      let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      0 < (Algebra.norm ℤ β_res).natAbs.factorization p)
    (hopp :
      let h := f.factorization p
      let a1 := B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h
      let b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h
      let c1 := B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h
      let d := B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h
      ¬ (p : ℤ) ∣ a1 * d - b * c1)
    (huneq :
      let h := f.factorization p
      let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      (Algebra.norm ℤ α_res).natAbs.factorization p ≠ (Algebra.norm ℤ β_res).natAbs.factorization p) :
    let h := f.factorization p
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let a0 := (Algebra.norm ℤ α_res).natAbs.factorization p
    let b0 := (Algebra.norm ℤ β_res).natAbs.factorization p
    let ρ := B.basis.repr (α_res * β_res) 1
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    ρ ≠ 0 ∧ ρ.natAbs.factorization p = min a0 b0 ∧
    ringContentVal p (α * β) = h + min a0 b0 ∧
    ringContentVal p (α * β) = M - h := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.1
  have hFb_ne : qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.2.1
  have ha0_eq := res_norm_val_eq B hp hFa_ne
  have hb0_eq := res_norm_val_eq B hp hFb_ne
  have ha0' : 0 < intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    rw [← ha0_eq]; exact ha0
  have hb0' : 0 < intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    rw [← hb0_eq]; exact hb0
  have huneq' :
      intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) ≠
      intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    rw [← ha0_eq, ← hb0_eq]; exact huneq
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_saturated_split_opp_uneq p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hab hcd hA' hB' hdvdA' hdvdB' hj hell ha0' hb0' hopp huneq'
  have hρ := (res_mul_coord_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)).2
  dsimp only at hc ⊢
  have hρ_ne : compY T (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := hc.1
  rw [hρ, ha0_eq, hb0_eq, ← intVal_eq_natAbs_factorization hp hρ_ne,
    adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

/-- **Exact Abstract C0 §4 Row 6 (Split opposite orientation, `a0 = b0 = L > 0`)**:
`M = 2*h + L`, `EVal.le (.fin L) (eVal p ρ)`, `t = h + L + EVal.minNat h (EVal.subFin L (eVal p ρ))`,
and `M - h ≤ t ≤ M`. -/
theorem abstract_C0_saturated_split_opp_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0)
    (hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α) (hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β)
    (hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p)
    (hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p)
    (ha0 :
      let h := f.factorization p
      let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      0 < (Algebra.norm ℤ α_res).natAbs.factorization p)
    (hb0 :
      let h := f.factorization p
      let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      0 < (Algebra.norm ℤ β_res).natAbs.factorization p)
    (hopp :
      let h := f.factorization p
      let a1 := B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h
      let b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h
      let c1 := B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h
      let d := B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h
      ¬ (p : ℤ) ∣ a1 * d - b * c1)
    (heq :
      let h := f.factorization p
      let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
      (Algebra.norm ℤ α_res).natAbs.factorization p = (Algebra.norm ℤ β_res).natAbs.factorization p) :
    let h := f.factorization p
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let β_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ h, B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h⟩
    let L := (Algebra.norm ℤ α_res).natAbs.factorization p
    let ρ := B.basis.repr (α_res * β_res) 1
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    M = 2 * h + L ∧
    EVal.le (.fin L) (eVal p ρ) ∧
    t = h + L + EVal.minNat h (EVal.subFin L (eVal p ρ)) ∧
    M - h ≤ t ∧ t ≤ M := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hab := (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hcd := (adapted_coord_primitivity_intrinsic B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hB' : adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hdvdA' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdB' : (p : ℤ) ∣ adaptedNorm p (f.factorization p) T D (B.basis.repr (β : 𝓞 K) 0)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp β]
  have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
  have hFa_ne : qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.1
  have hFb_ne : qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) ≠ 0 := by
    rw [← res_norm_eq B]; exact hsat.2.2.2.2.2.1
  have ha0_eq := res_norm_val_eq B hp hFa_ne
  have hb0_eq := res_norm_val_eq B hp hFb_ne
  have ha0' : 0 < intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    rw [← ha0_eq]; exact ha0
  have hb0' : 0 < intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
      (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    rw [← hb0_eq]; exact hb0
  have heq' :
      intVal p (qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) =
      intVal p (qNorm T D (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
        (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)) := by
    rw [← ha0_eq, ← hb0_eq]; exact heq
  have hαβ_ne := coe_mul_ne_zero_of_norm B hf hA hB
  have hc := C0_saturated_split_opp_eq p (f.factorization p) T D
    (B.basis.repr (α : 𝓞 K) 0) (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0) (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    hp_is hh hab hcd hA' hB' hdvdA' hdvdB' hj hell ha0' hb0' hopp heq'
  have hρ := (res_mul_coord_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
    (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p)).2
  dsimp only at hc ⊢
  rw [hρ, ha0_eq, adapted_coord_content_intrinsic B hf hp hαβ_ne,
    ← norm_val_intrinsic B hf hp hA, ← norm_val_intrinsic B hf hp hB]
  exact hc

/-- **Exact Abstract C0 Split-2 Residual Positivity Remark**:
When `NumberField.discr K % 8 = 1` (`p = 2` split in `𝓞 K`) and `2 ∣ f`, any saturated
`2`-locally primitive element `α : quadraticOrder K f` with `2 ∣ N(α)` automatically has
`2 ∣ N(α_res)` (`1 ≤ a0`), eliminating the `a0 = 0` split-2 subcase. -/
theorem abstract_C0_split_two_positive_residual {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ}
    (hf : 1 ≤ f) (h2f : 2 ∣ f)
    (hsplit2 : NumberField.discr K % 8 = 1)
    {α : quadraticOrder K f} (hα : IsLocallyPrimitive 2 α) (hA : Algebra.norm ℤ α ≠ 0)
    (hdvdA : (2 : ℤ) ∣ Algebra.norm ℤ α)
    (hj : depth 2 (f.factorization 2) (B.basis.repr (α : 𝓞 K) 0) = f.factorization 2) :
    let h := f.factorization 2
    let α_res : 𝓞 K := B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (2 : ℤ) ^ h, B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ h⟩
    (2 : ℤ) ∣ Algebra.norm ℤ α_res ∧ 1 ≤ (Algebra.norm ℤ α_res).natAbs.factorization 2 := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hh : 1 ≤ f.factorization 2 := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) h2f
  have hab : ¬ 2 ∣ Int.gcd (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) :=
    (adapted_coord_primitivity_intrinsic B hf hp α).mp hα
  have hA' : adaptedNorm 2 (f.factorization 2) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) ≠ 0 := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hdvdA' : ((2 : ℕ) : ℤ) ∣ adaptedNorm 2 (f.factorization 2) T D (B.basis.repr (α : 𝓞 K) 0)
      (B.basis.repr (α : 𝓞 K) 1 / ((2 : ℕ) : ℤ) ^ f.factorization 2) := by
    rwa [← adapted_coord_norm_intrinsic B hf hp α]
  have hforces := adapted_dvd_norm_forces isPrime_two hh hab hdvdA'
  have hpb : ¬ (2 : ℤ) ∣ B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ f.factorization 2 := hforces.2.1
  have hdisc8 : disc T D % 8 = 1 := by rwa [← ringOfIntegers_discr_eq B]
  have hT_odd : ¬ (2 : ℤ) ∣ T := by
    intro ⟨k, hk⟩
    have hev : disc T D = 4 * k ^ 2 - 4 * D := by dsimp [disc]; rw [hk]; ring
    omega
  have hT_sq_mod : ∃ k : ℤ, T ^ 2 = 8 * k + 1 := by
    let q : ℤ := T / 2
    have hq : T = 2 * q + 1 := by omega
    rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with hq0 | hq1
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, q = 2 * m := ⟨q / 2, by omega⟩
      exact ⟨2 * m ^ 2 + m, by rw [hq, hm]; ring⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, q = 2 * m + 1 := ⟨q / 2, by omega⟩
      exact ⟨2 * m ^ 2 + 3 * m + 1, by rw [hq, hm]; ring⟩
  have hD_even : (2 : ℤ) ∣ D := by
    rcases hT_sq_mod with ⟨k, hk⟩
    obtain ⟨dq, hdq⟩ : ∃ dq : ℤ, disc T D = 8 * dq + 1 := ⟨disc T D / 8, by omega⟩
    have h4D : T ^ 2 - 4 * D = disc T D := rfl
    exact ⟨k - dq, by linarith⟩
  have h2q := C0_split_two_positive_residual T D
    (B.basis.repr (α : 𝓞 K) 0 / (2 : ℤ) ^ f.factorization 2)
    (B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ f.factorization 2)
    hT_odd hD_even hpb
  have hsat_A := adaptedNorm_eq_saturated (p := 2) (h := f.factorization 2) (t0 := T) (d0 := D)
    (a := B.basis.repr (α : 𝓞 K) 0) (b := B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ f.factorization 2)
    isPrime_two hj
  have hFa_ne : qNorm T D (B.basis.repr (α : 𝓞 K) 0 / (2 : ℤ) ^ f.factorization 2)
      (B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ f.factorization 2) ≠ 0 := (hsat_A.2.2 hA').1
  have hn := res_norm_eq B
    (B.basis.repr (α : 𝓞 K) 0 / (2 : ℤ) ^ f.factorization 2)
    (B.basis.repr (α : 𝓞 K) 1 / (2 : ℤ) ^ f.factorization 2)
  refine ⟨by rw [hn]; exact h2q, ?_⟩
  rw [res_norm_val_eq B hp hFa_ne]
  exact (int_pow_dvd_iff_le_intVal (p := 2) (k := 1) (by decide) hFa_ne).mp (by simpa using h2q)

/-- **Exact Exhaustive Abstract C0 Classification (`abstract_C0_exact`)**:
Transports the COMPLETE exact residue-sensitive C0 classification (including `S0` formula,
`p = 2` parity tightening, `C0-S`, `G0`-equivalent formula, and all §4 prime-type subcases)
to arbitrary quadratic number field orders `quadraticOrder K f`. -/
theorem abstract_C0_exact {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0) :
    let h := f.factorization p
    let a := B.basis.repr (α : 𝓞 K) 0
    let b := B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ h
    let c := B.basis.repr (β : 𝓞 K) 0
    let d := B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ h
    let j := depth p h a
    let ell := depth p h c
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    let Y := B.basis.repr ((α * β : quadraticOrder K f) : 𝓞 K) 1 / (p : ℤ) ^ h
    (t = 0 ∧ M = 0) ∨
    (j ≠ ell ∧ t = min j ell ∧ M = 2 * min j ell) ∨
    (j = ell ∧ j < h ∧
      let a1 := a / (p : ℤ) ^ j
      let c1 := c / (p : ℤ) ^ j
      let S0 := a1 * d + c1 * b + (p : ℤ) ^ (h - j) * T * b * d
      1 ≤ j ∧ M = 2 * j ∧
      Y = (p : ℤ) ^ j * S0 ∧
      t = EVal.minNat (2 * j) (EVal.add (.fin j) (eVal p S0)) ∧
      (p = 2 → (2 : ℤ) ∣ S0 ∧ j + 1 ≤ t)) ∨
    (j = h ∧ ell = h ∧
      let α_res : 𝓞 K := B.ofCoord ⟨a / (p : ℤ) ^ h, b⟩
      let β_res : 𝓞 K := B.ofCoord ⟨c / (p : ℤ) ^ h, d⟩
      let a0 := (Algebra.norm ℤ α_res).natAbs.factorization p
      let b0 := (Algebra.norm ℤ β_res).natAbs.factorization p
      let σ := B.basis.repr (α_res * β_res) 0
      let ρ := B.basis.repr (α_res * β_res) 1
      M = 2 * h + min a0 b0 ∧
      EVal.fin t = EVal.min (EVal.add (.fin (2 * h)) (eVal p σ)) (EVal.add (.fin h) (eVal p ρ)) ∧
      t = EVal.minNat (2 * h + min a0 b0) (EVal.add (.fin h) (eVal p ρ)) ∧
      (min a0 b0 = 0 ∧ M = 2 * h ∧ t = h + EVal.minNat h (eVal p ρ) ∧
        (¬ (p : ℤ) ∣ NumberField.discr K → (0 < a0 ∨ 0 < b0) → ¬ (p : ℤ) ∣ ρ ∧ t = h) ∨
       (p : ℤ) ∣ NumberField.discr K ∧ a0 = 1 ∧ b0 = 1 ∧ M = 2 * h + 1 ∧ (p : ℤ) ∣ ρ ∧
         t = h + EVal.minNat (h + 1) (eVal p ρ) ∧ h + 1 ≤ t ∧ t ≤ 2 * h + 1 ∨
       ¬ (p : ℤ) ∣ NumberField.discr K ∧ 0 < a0 ∧ 0 < b0 ∧ (p : ℤ) ∣ (a / (p : ℤ) ^ h) * d - b * (c / (p : ℤ) ^ h) ∧
         ¬ (p : ℤ) ∣ ρ ∧ t = h ∨
       0 < a0 ∧ 0 < b0 ∧ ¬ (p : ℤ) ∣ (a / (p : ℤ) ^ h) * d - b * (c / (p : ℤ) ^ h) ∧ a0 ≠ b0 ∧
         ρ ≠ 0 ∧ ρ.natAbs.factorization p = min a0 b0 ∧ t = h + min a0 b0 ∧ t = M - h ∨
       0 < a0 ∧ 0 < b0 ∧ ¬ (p : ℤ) ∣ (a / (p : ℤ) ^ h) * d - b * (c / (p : ℤ) ^ h) ∧ a0 = b0 ∧
         M = 2 * h + a0 ∧ EVal.le (.fin a0) (eVal p ρ) ∧
         t = h + a0 + EVal.minNat h (EVal.subFin a0 (eVal p ρ)) ∧ M - h ≤ t ∧ t ≤ M)) := by
  have hdeg : Module.finrank ℚ K = 2 := by
    rw [← NumberField.RingOfIntegers.rank K, Module.finrank_eq_card_basis B.basis, Fintype.card_fin]
  by_cases hunit : ¬ (p : ℤ) ∣ Algebra.norm ℤ α ∨ ¬ (p : ℤ) ∣ Algebra.norm ℤ β
  · exact Or.inl (abstract_C0_unit_norm hdeg hf hp hα hβ hA hB hunit)
  · have hdvdA : (p : ℤ) ∣ Algebra.norm ℤ α := Classical.byContradiction (fun h => hunit (Or.inl h))
    have hdvdB : (p : ℤ) ∣ Algebra.norm ℤ β := Classical.byContradiction (fun h => hunit (Or.inr h))
    by_cases hne : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) ≠
                  depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0)
    · exact Or.inr (Or.inl ⟨hne, abstract_C0_unequal_depths B hf hp hpf hα hβ hA hB hdvdA hdvdB hne⟩)
    · have heq : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) =
                 depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) :=
        Classical.byContradiction hne
      by_cases hlt : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) < f.factorization p
      · refine Or.inr (Or.inr (Or.inl ⟨heq, hlt, ?_⟩))
        have hsh := abstract_C0_equal_shallow B hf hp hpf hα hβ hA hB hdvdA hdvdB heq hlt
        refine ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, ?_⟩
        intro hp2
        subst hp2
        exact abstract_C0_equal_shallow_prime_two_parity B hf hpf hα hβ hA hB hdvdA hdvdB heq hlt
      · refine Or.inr (Or.inr (Or.inr ?_))
        have hle : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) ≤ f.factorization p :=
          depth_le_h _ _ _
        have hj : depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0) = f.factorization p := by omega
        have hell : depth p (f.factorization p) (B.basis.repr (β : 𝓞 K) 0) = f.factorization p := by
          rw [← heq]; exact hj
        have hsat := abstract_C0_saturated B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell
        refine ⟨hj, hell, hsat.2.2.2.2.2.2.2.2.2.2.1, hsat.2.2.2.2.2.2.2.2.2.2.2.1, hsat.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
        let a0 := (Algebra.norm ℤ (B.ofCoord ⟨B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p,
          B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p⟩)).natAbs.factorization p
        let b0 := (Algebra.norm ℤ (B.ofCoord ⟨B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p,
          B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p⟩)).natAbs.factorization p
        by_cases hmin0 : min a0 b0 = 0
        · left
          have hm0 := abstract_C0_saturated_min_zero B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell hmin0
          refine ⟨hmin0, hm0.1, hm0.2.1, ?_⟩
          intro hndisc hpos
          have hone : (0 < a0 ∧ b0 = 0) ∨ (a0 = 0 ∧ 0 < b0) := by
            rcases hpos with ha_pos | hb_pos
            · exact Or.inl ⟨ha_pos, by omega⟩
            · exact Or.inr ⟨by omega, hb_pos⟩
          have hop := abstract_C0_saturated_unramified_one_pos B hf hp hpf hndisc hα hβ hA hB hdvdA hdvdB hj hell hone
          exact ⟨hop.1, hop.2.2⟩
        · have ha0_pos : 0 < a0 := by
            by_contra hle0
            apply hmin0
            have h0 : a0 = 0 := Nat.eq_zero_of_not_pos hle0
            rw [h0, Nat.zero_min]
          have hb0_pos : 0 < b0 := by
            by_contra hle0
            apply hmin0
            have h0 : b0 = 0 := Nat.eq_zero_of_not_pos hle0
            rw [h0, Nat.min_zero]
          by_cases hdisc : (p : ℤ) ∣ NumberField.discr K
          · right; left
            have hram := abstract_C0_saturated_ramified B hf hp hpf hdisc hα hβ hA hB hdvdA hdvdB hj hell
            rcases hram.2.2 with ⟨hz, _⟩ | hbranch
            · exfalso
              change a0 = 0 ∨ b0 = 0 at hz
              rcases hz with h0 | h0
              · exact Nat.ne_of_gt ha0_pos h0
              · exact Nat.ne_of_gt hb0_pos h0
            · exact ⟨hdisc, hbranch⟩
          · by_cases hsame : (p : ℤ) ∣ (B.basis.repr (α : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p) *
                (B.basis.repr (β : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) -
                (B.basis.repr (α : 𝓞 K) 1 / (p : ℤ) ^ f.factorization p) *
                (B.basis.repr (β : 𝓞 K) 0 / (p : ℤ) ^ f.factorization p)
            · right; right; left
              have hsm := abstract_C0_saturated_split_same B hf hp hpf hdisc hα hβ hA hB hdvdA hdvdB hj hell ha0_pos hb0_pos hsame
              exact ⟨hdisc, ha0_pos, hb0_pos, hsame, hsm⟩
            · by_cases huneq : a0 ≠ b0
              · right; right; right; left
                have hop := abstract_C0_saturated_split_opp_uneq B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell ha0_pos hb0_pos hsame huneq
                exact ⟨ha0_pos, hb0_pos, hsame, huneq, hop⟩
              · right; right; right; right
                have heq_ab : a0 = b0 := Classical.byContradiction huneq
                have hop := abstract_C0_saturated_split_opp_eq B hf hp hpf hα hβ hA hB hdvdA hdvdB hj hell ha0_pos hb0_pos hsame heq_ab
                exact ⟨ha0_pos, hb0_pos, hsame, heq_ab, hop⟩

end AbstractC0Exact

end QuadraticPowerContentAbstract
