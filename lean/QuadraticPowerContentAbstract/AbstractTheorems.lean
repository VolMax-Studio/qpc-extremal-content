import QuadraticPowerContentAbstract.OrderLocalization
import QuadraticPowerContent.MaximalOrder
import QuadraticPowerContent.MixedPower
import QuadraticPowerContent.Normalization
import QuadraticPowerContent.ConductorClassification
import QuadraticPowerContent.ConductorBound
import QuadraticPowerContent.ResidueCorrection

/-!
# S1-D Abstract Theorems: `M0`, `M1`, `N0`–`N3`, `X0`–`X1`, `C0`–`C3`, `C3-PREC` (`DEF-04`)

Lifts every S1-A/B/C coordinate theorem in `QuadraticPowerContent` to intrinsic,
basis-independent statements over arbitrary quadratic number fields `K`
(`Module.finrank ℚ K = 2`), their maximal orders `𝓞 K`, and their arbitrary
conductor orders `quadraticOrder K f = ℤ + f 𝓞 K`, discharging `DEF-01`–`DEF-04`.
-/

namespace QuadraticPowerContentAbstract

open QuadraticPowerContent
open scoped NumberField TensorProduct

/-! ### Intrinsic Normalization & Arbitrary Parenthesization (`RingTree`) -/

section RingNormalization

open Classical in
/-- Intrinsic positive-content normalization in a commutative ring `A`: divides a nonzero `x`
by `ringContent x` inside `A` (returning `0` if `x = 0` or not divisible). -/
noncomputable def ringNormalize {A : Type*} [CommRing A] (x : A) : A :=
  if hx : x ≠ 0 ∧ ∃ y : A, (ringContent x : A) * y = x then
    Classical.choose hx.2
  else 0

private theorem ofCoord_scale {A : Type*} [CommRing A] {T D : ℤ}
    (B : QIntBasis A T D) (c : ℤ) (α : QPair) :
    B.ofCoord (α.scale c) = (c : A) * B.ofCoord α := by
  dsimp [QIntBasis.ofCoord, QPair.scale]
  push_cast
  ring

theorem ringNormalize_eq_ofCoord_normalize {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {T D : ℤ} (B : QIntBasis A T D) (x : A) :
    ringNormalize x = B.ofCoord (B.coord x).normalize := by
  classical
  by_cases hx : x = 0
  · subst hx
    dsimp [ringNormalize]
    split_ifs with hneg
    · exact False.elim (hneg.1 rfl)
    · rw [B.coord_zero, QPair.normalize_zero]
      simp [QIntBasis.ofCoord, QPair.zero]
  · have hy_ex : (ringContent x : A) * B.ofCoord (B.coord x).normalize = x := by
      have hsc := ofCoord_scale B (B.coord x).content (B.coord x).normalize
      rw [QPair.scale_content_normalize, B.ofCoord_coord, B.coord_content] at hsc
      simpa using hsc.symm
    have hpos : x ≠ 0 ∧ ∃ y : A, (ringContent x : A) * y = x :=
      ⟨hx, ⟨B.ofCoord (B.coord x).normalize, hy_ex⟩⟩
    dsimp [ringNormalize]
    split_ifs with h'
    · have hc_pos : 0 < ringContent x := by
        rw [← B.coord_content]
        exact QPair.content_pos_of_ne_zero (fun hc0 => hx ((B.coord_eq_zero_iff x).mp hc0))
      have hc_ne : (ringContent x : A) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos)
      exact mul_left_cancel₀ hc_ne ((Classical.choose_spec h'.2).trans hy_ex.symm)
    · exact False.elim (h' hpos)

theorem ringContent_mul_ringNormalize {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {T D : ℤ} (B : QIntBasis A T D) (x : A) :
    (ringContent x : A) * ringNormalize x = x := by
  rw [ringNormalize_eq_ofCoord_normalize B x]
  have hsc := ofCoord_scale B (B.coord x).content (B.coord x).normalize
  rw [QPair.scale_content_normalize, B.ofCoord_coord, B.coord_content] at hsc
  simpa using hsc.symm

theorem ringNormalize_ne_zero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {T D : ℤ} (B : QIntBasis A T D) {x : A} (hx : x ≠ 0) :
    ringNormalize x ≠ 0 := by
  rw [ringNormalize_eq_ofCoord_normalize B x]
  intro h0
  apply (QPair.normalize_ne_zero (fun hc0 => hx ((B.coord_eq_zero_iff x).mp hc0)))
  have h' := congrArg B.coord h0
  simpa using h'

theorem isPrimitive_ringNormalize {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {T D : ℤ} (B : QIntBasis A T D) {x : A} (hx : x ≠ 0) :
    IsPrimitive (ringNormalize x) := by
  rw [ringNormalize_eq_ofCoord_normalize B x, isPrimitive_iff_coord_primitive B.basis]
  change (B.coord (B.ofCoord (B.coord x).normalize)).Primitive
  rw [B.coord_ofCoord]
  exact QPair.normalize_primitive (fun hc0 => hx ((B.coord_eq_zero_iff x).mp hc0))

theorem norm_ringNormalize_mul_sq {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f : ℕ} (hf : 1 ≤ f) (x : quadraticOrder K f) :
    Algebra.norm ℤ (ringNormalize x) * (ringContent x : ℤ) ^ 2 = Algebra.norm ℤ x := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  let B' := B.orderBasis hf
  rw [ringNormalize_eq_ofCoord_normalize B' x, B'.norm_eq_qNorm, B'.norm_eq_qNorm, ← B'.coord_content]
  change ((B'.coord (B'.ofCoord (B'.coord x).normalize)).norm ((f : ℤ) * T) ((f : ℤ) ^ 2 * D)) *
      ((B'.coord x).content : ℤ) ^ 2 =
    (B'.coord x).norm ((f : ℤ) * T) ((f : ℤ) ^ 2 * D)
  rw [B'.coord_ofCoord]
  exact QPair.norm_normalize_mul_sq _ _ _

/-- Arbitrary binary parenthesization tree over a ring `A` for intrinsic `N1`. -/
inductive RingTree (A : Type*) : Type _ where
  | leaf (α : A) : RingTree A
  | node (l r : RingTree A) : RingTree A

namespace RingTree

def AllNonZero {A : Type*} [Zero A] : RingTree A → Prop
  | .leaf α => α ≠ 0
  | .node l r => l.AllNonZero ∧ r.AllNonZero

def eval {A : Type*} [Mul A] : RingTree A → A
  | .leaf α => α
  | .node l r => l.eval * r.eval

noncomputable def evalStar {A : Type*} [CommRing A] : RingTree A → A
  | .leaf α => ringNormalize α
  | .node l r => ringNormalize (l.evalStar * r.evalStar)

noncomputable def removedContent {A : Type*} [CommRing A] : RingTree A → ℕ
  | .leaf α => ringContent α
  | .node l r =>
      l.removedContent * r.removedContent * ringContent (l.evalStar * r.evalStar)

noncomputable def toQTree {A : Type*} [CommRing A] {T D : ℤ} (B : QIntBasis A T D) : RingTree A → QTree
  | .leaf α => .leaf (B.coord α)
  | .node l r => .node (l.toQTree B) (r.toQTree B)

theorem toQTree_allNonZero {A : Type*} [CommRing A] {T D : ℤ} (B : QIntBasis A T D) :
    ∀ t : RingTree A, (t.toQTree B).AllNonZero ↔ t.AllNonZero
  | .leaf α => by simp [toQTree, QTree.AllNonZero, AllNonZero, B.coord_eq_zero_iff]
  | .node l r => by
      simp [toQTree, QTree.AllNonZero, AllNonZero, toQTree_allNonZero B l, toQTree_allNonZero B r]

theorem toQTree_eval {A : Type*} [CommRing A] {T D : ℤ} (B : QIntBasis A T D) :
    ∀ t : RingTree A, (t.toQTree B).eval T D = B.coord t.eval
  | .leaf α => rfl
  | .node l r => by
      simp [toQTree, QTree.eval, eval, B.coord_mul, toQTree_eval B l, toQTree_eval B r]

theorem toQTree_evalStar {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {T D : ℤ} (B : QIntBasis A T D) :
    ∀ t : RingTree A, (t.toQTree B).evalStar T D = B.coord t.evalStar
  | .leaf α => by
      simp only [toQTree, QTree.evalStar, evalStar, ringNormalize_eq_ofCoord_normalize B α, B.coord_ofCoord]
  | .node l r => by
      simp only [toQTree, QTree.evalStar, evalStar, QPair.star, toQTree_evalStar B l,
        toQTree_evalStar B r, ← B.coord_mul]
      rw [ringNormalize_eq_ofCoord_normalize B (l.evalStar * r.evalStar), B.coord_ofCoord]

theorem toQTree_removedContent {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {T D : ℤ} (B : QIntBasis A T D) :
    ∀ t : RingTree A, (t.toQTree B).removedContent T D = t.removedContent
  | .leaf α => by
      simp [toQTree, QTree.removedContent, removedContent, B.coord_content]
  | .node l r => by
      simp only [toQTree, QTree.removedContent, removedContent,
        toQTree_removedContent B l, toQTree_removedContent B r,
        toQTree_evalStar B l, toQTree_evalStar B r, ← B.coord_mul, B.coord_content]

end RingTree

end RingNormalization

/-! ### Common Order & Conductor Helpers -/

section Helpers

private theorem order_nonSquareDisc {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) :
    NonSquareDisc ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) := by
  rintro ⟨s, hs⟩
  have hdisc : disc ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) = (f : ℤ) ^ 2 * disc T D := by
    dsimp [disc]; ring
  rw [hdisc] at hs
  by_cases hs0 : s = 0
  · subst hs0
    have hf0 : (f : ℤ) ≠ 0 := by omega
    have hf2_ne : (f : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hf0
    have hΔ0 : disc T D = 0 := by
      rw [zero_pow (by decide)] at hs
      rcases mul_eq_zero.mp hs.symm with hf2 | hΔ
      · exact False.elim (hf2_ne hf2)
      · exact hΔ
    exact ringOfIntegers_nonSquareDisc B ⟨0, by simpa using hΔ0.symm⟩
  · have hdvd_abs : f ^ 2 ∣ s.natAbs ^ 2 := by
      rw [← Int.ofNat_dvd, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq]
      exact ⟨disc T D, hs⟩
    have hf0 : f ≠ 0 := Nat.ne_of_gt hf
    have hs_abs_ne : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs0
    have hle : f.factorization ≤ s.natAbs.factorization := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hf0) (pow_ne_zero 2 hs_abs_ne),
        Nat.factorization_pow, Nat.factorization_pow] at hdvd_abs
      intro q
      have hq := hdvd_abs q
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hq
      omega
    obtain ⟨k, hk⟩ := (Nat.factorization_le_iff_dvd hf0 hs_abs_ne).mp hle
    have hk_sq : (f : ℤ) ^ 2 * disc T D = (f : ℤ) ^ 2 * (k : ℤ) ^ 2 := by
      have hss : s ^ 2 = (s.natAbs : ℤ) ^ 2 := (Int.natAbs_sq s).symm
      calc
        (f : ℤ) ^ 2 * disc T D = s ^ 2 := hs.symm
        _ = (s.natAbs : ℤ) ^ 2 := hss
        _ = ((f * k : ℕ) : ℤ) ^ 2 := by rw [hk]
        _ = (f : ℤ) ^ 2 * (k : ℤ) ^ 2 := by push_cast; ring
    have hf2_ne : (f : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    exact ringOfIntegers_nonSquareDisc B ⟨(k : ℤ), (mul_left_cancel₀ hf2_ne hk_sq).symm⟩

private theorem locallyMaximalAt_odd_iff {T D : ℤ} {p : ℕ} (hp2 : p ≠ 2) :
    LocallyMaximalAt T D p ↔ ¬ ((p : ℤ) ^ 2 ∣ disc T D) := by
  simp [LocallyMaximalAt, hp2]

/-- Exact characterization of when `quadraticOrder K f` is locally maximal at prime `p` (`p ∤ f`). -/
theorem order_locallyMaximalAt_iff_not_dvd {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) {p : ℕ} (hp : p.Prime) :
    LocallyMaximalAt ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) p ↔ ¬ p ∣ f := by
  have hmax : MaximalOrder T D := ringOfIntegers_maximalOrder B
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hmax_p : LocallyMaximalAt T D p := hmax p hp_is
  have hdisc : disc ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) = (f : ℤ) ^ 2 * disc T D := by
    dsimp [disc]; ring
  by_cases hp2 : p = 2
  · subst hp2
    simp only [LocallyMaximalAt, ↓reduceIte, hdisc]
    constructor
    · intro h hm2
      rcases hm2 with ⟨k, rfl⟩
      have hsq : ((2 * k : ℕ) : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 := by push_cast; ring
      rw [hsq] at h
      have h2_div : (2 : ℤ) ∣ 4 * (k : ℤ) ^ 2 * disc T D := ⟨2 * (k : ℤ) ^ 2 * disc T D, by ring⟩
      rcases h with hnot | hmod
      · exact hnot h2_div
      · have hmod4 : disc T D % 4 = 0 ∨ disc T D % 4 = 1 := by
          dsimp [disc]
          have hT2 : T ^ 2 % 4 = 0 ∨ T ^ 2 % 4 = 1 := by
            have hT : T % 2 = 0 ∨ T % 2 = 1 := by omega
            rcases hT with h0 | h1
            · obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h0
              left; ring_nf; omega
            · have : T = 2 * (T / 2) + 1 := by omega
              rw [this]; ring_nf; right; omega
          rcases hT2 with h0 | h1 <;> omega
        have hk2 : (k : ℤ) ^ 2 % 4 = 0 ∨ (k : ℤ) ^ 2 % 4 = 1 := by
          have hk : (k : ℤ) % 2 = 0 ∨ (k : ℤ) % 2 = 1 := by omega
          rcases hk with h0 | h1
          · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
            rw [hq]; ring_nf; left; omega
          · have : (k : ℤ) = 2 * ((k : ℤ) / 2) + 1 := by omega
            rw [this]; ring_nf; right; omega
        rcases hmod4 with hd0 | hd1
        · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hd0
          have h16 : (16 : ℤ) ∣ 4 * (k : ℤ) ^ 2 * disc T D := ⟨(k : ℤ) ^ 2 * q, by rw [hq]; ring⟩
          have hm16 : (4 * (k : ℤ) ^ 2 * disc T D) % 16 = 0 := Int.emod_eq_zero_of_dvd h16
          omega
        · have hd_mod16 : disc T D % 16 = 1 ∨ disc T D % 16 = 5 ∨ disc T D % 16 = 9 ∨ disc T D % 16 = 13 := by
            omega
          have hmul_mod : (4 * (k : ℤ) ^ 2 * disc T D) % 16 =
              ((4 * ((k : ℤ) ^ 2 % 4)) * (disc T D % 16)) % 16 := by
            have h4k : (4 * (k : ℤ) ^ 2) % 16 = 4 * ((k : ℤ) ^ 2 % 4) := by omega
            rw [Int.mul_emod, h4k]
          rcases hk2 with h0 | h1
          · rw [h0] at hmul_mod; omega
          · rw [h1] at hmul_mod
            rcases hd_mod16 with ha | ha | ha | ha <;> rw [ha] at hmul_mod <;> omega
    · intro hndvd
      have hfodd : (f : ℤ) % 2 = 1 := by omega
      have hf8 : (f : ℤ) % 8 = 1 ∨ (f : ℤ) % 8 = 3 ∨ (f : ℤ) % 8 = 5 ∨ (f : ℤ) % 8 = 7 := by omega
      have hfsq16 : (f : ℤ) ^ 2 % 16 = 1 ∨ (f : ℤ) ^ 2 % 16 = 9 := by
        have hdecomp : (f : ℤ) = 8 * ((f : ℤ) / 8) + ((f : ℤ) % 8) := by omega
        rw [hdecomp]
        rcases hf8 with hm | hm | hm | hm <;> rw [hm] <;> ring_nf <;> omega
      simp only [LocallyMaximalAt, ↓reduceIte] at hmax_p
      rcases hmax_p with hnd | hmod
      · left
        intro h2
        rcases ((isPrime_iff_natPrime 2).mpr Nat.prime_two).dvd_mul_int h2 with h2f | h2d
        · exact hndvd (Int.ofNat_dvd.mp (((isPrime_iff_natPrime 2).mpr Nat.prime_two).dvd_pow_int h2f))
        · exact hnd h2d
      · right
        have hmul_mod : ((f : ℤ) ^ 2 * disc T D) % 16 =
            (((f : ℤ) ^ 2 % 16) * (disc T D % 16)) % 16 := by
          rw [Int.mul_emod]
        rcases hfsq16 with h1 | h9 <;> rcases hmod with h8 | h12
        · rw [h1, h8] at hmul_mod; omega
        · rw [h1, h12] at hmul_mod; omega
        · rw [h9, h8] at hmul_mod; omega
        · rw [h9, h12] at hmul_mod; omega
  · rw [locallyMaximalAt_odd_iff hp2] at hmax_p ⊢
    rw [hdisc]
    constructor
    · intro hnot hdvd
      apply hnot
      have hsq : (p : ℤ) ^ 2 ∣ (f : ℤ) ^ 2 := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
        exact pow_dvd_pow_of_dvd hdvd 2
      exact Int.dvd_mul_of_dvd_left hsq
    · intro hndvd hdvd
      apply hmax_p
      have hcop_nat : Nat.Coprime (p ^ 2) (f ^ 2) := (hp.coprime_iff_not_dvd.mpr hndvd).pow 2 2
      have hcop : IsCoprime ((p : ℤ) ^ 2) ((f : ℤ) ^ 2) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
      exact hcop.dvd_of_dvd_mul_left hdvd

private theorem list_filter_map_norm_length {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) (p : ℕ) (αs : List (quadraticOrder K f)) :
    ((αs.map (B.orderBasis hf).coord).filter
        (fun q => decide ((p : ℤ) ∣ q.norm ((f : ℤ) * T) ((f : ℤ) ^ 2 * D)))).length =
      (αs.filter (fun α => decide ((p : ℤ) ∣ Algebra.norm ℤ α))).length := by
  induction αs with
  | nil => rfl
  | cons α rest ih =>
      simp only [List.map_cons, List.filter_cons, ← (B.orderBasis hf).norm_eq_qNorm α]
      split_ifs <;> simp [ih]

private theorem norm_ne_zero_of_ne_zero {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {x : 𝓞 K} (hx : x ≠ 0) :
    Algebra.norm ℤ x ≠ 0 := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  rw [B.norm_eq_qNorm]
  exact QPair.norm_ne_zero_of_nonSquareDisc (ringOfIntegers_nonSquareDisc B)
    (fun h0 => hx ((B.coord_eq_zero_iff x).mp h0))

private theorem order_norm_ne_zero_of_ne_zero {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f : ℕ} (hf : 1 ≤ f) {x : quadraticOrder K f} (hx : x ≠ 0) :
    Algebra.norm ℤ x ≠ 0 := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  rw [quadraticOrder_norm_eq B hf x]
  exact norm_ne_zero_of_ne_zero hdeg (fun h0 => hx (Subtype.ext h0))

private theorem order_norm_eq_zero_iff {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f : ℕ} (hf : 1 ≤ f) (x : quadraticOrder K f) :
    Algebra.norm ℤ x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact order_norm_ne_zero_of_ne_zero hdeg hf hne h0
  · rintro rfl
    obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
    rw [(B.orderBasis hf).norm_eq_qNorm, QIntBasis.coord_zero]
    simp [QPair.zero, QPair.norm, qNorm]

private theorem norm_eq_zero_iff {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (x : 𝓞 K) :
    Algebra.norm ℤ x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact norm_ne_zero_of_ne_zero hdeg hne h0
  · rintro rfl
    obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
    rw [B.norm_eq_qNorm, B.coord_zero]
    simp [QPair.zero, QPair.norm, qNorm]

private theorem list_coe_prod {K : Type*} [Field K] [NumberField K] (f : ℕ)
    (αs : List (quadraticOrder K f)) :
    ((αs.prod : quadraticOrder K f) : 𝓞 K) = (αs.map (fun α : quadraticOrder K f => α.1)).prod := by
  induction αs with
  | nil => rfl
  | cons α rest ih => simp [List.prod_cons, ih]

theorem ordCompl_factor_eq {f p : ℕ} :
    (p : ℤ) ^ f.factorization p * ((f / p ^ f.factorization p : ℕ) : ℤ) = (f : ℤ) := by
  have hu : f / p ^ f.factorization p * p ^ f.factorization p = f :=
    Nat.div_mul_cancel (Nat.ordProj_dvd f p)
  exact_mod_cast (Nat.mul_comm _ _).trans hu

private theorem adaptedNorm_mul_u (p h u f : ℕ)
    (hu : (p : ℤ) ^ h * (u : ℤ) = (f : ℤ)) (T D a b : ℤ) :
    qNorm ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) a b = adaptedNorm p h T D a ((u : ℤ) * b) := by
  dsimp [adaptedNorm, qNorm]
  rw [← hu]
  ring

private theorem adaptedXY_mul_u (p h u f : ℕ)
    (hu : (p : ℤ) ^ h * (u : ℤ) = (f : ℤ)) (T D a b c d : ℤ) :
    compX ((f : ℤ) ^ 2 * D) a b c d = adaptedX p h D a ((u : ℤ) * b) c ((u : ℤ) * d) ∧
    (u : ℤ) * compY ((f : ℤ) * T) a b c d = adaptedY p h T a ((u : ℤ) * b) c ((u : ℤ) * d) := by
  dsimp [compX, compY, adaptedX, adaptedY]
  rw [← hu]
  constructor <;> ring

theorem div_f_mul_eq_u_mul (f p : ℕ) (hp : p.Prime) (a : ℤ) :
    (f : ℤ) * a / (p : ℤ) ^ f.factorization p =
      ((f / p ^ f.factorization p : ℕ) : ℤ) * a := by
  have hu := ordCompl_factor_eq (f := f) (p := p)
  have hph_ne : (p : ℤ) ^ f.factorization p ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  rw [← hu, show (p : ℤ) ^ f.factorization p * ((f / p ^ f.factorization p : ℕ) : ℤ) * a =
    (((f / p ^ f.factorization p : ℕ) : ℤ) * a) * (p : ℤ) ^ f.factorization p by ring,
    Int.mul_ediv_cancel _ hph_ne]

theorem adapted_coord_norm_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (α : quadraticOrder K f) :
    let h := f.factorization p
    let u := f / p ^ h
    let B' := B.orderBasis hf
    Algebra.norm ℤ α =
      adaptedNorm p h T D (B'.basis.repr α 0) ((u : ℤ) * B'.basis.repr α 1) := by
  rw [(B.orderBasis hf).norm_eq_qNorm α]
  exact adaptedNorm_mul_u p (f.factorization p) (f / p ^ f.factorization p) f
    (ordCompl_factor_eq (f := f) (p := p)) T D _ _

theorem adapted_coord_mul_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (α β : quadraticOrder K f) :
    let h := f.factorization p
    let u := f / p ^ h
    let B' := B.orderBasis hf
    B'.basis.repr (α * β) 0 =
      adaptedX p h D (B'.basis.repr α 0) ((u : ℤ) * B'.basis.repr α 1)
        (B'.basis.repr β 0) ((u : ℤ) * B'.basis.repr β 1) ∧
    (u : ℤ) * B'.basis.repr (α * β) 1 =
      adaptedY p h T (B'.basis.repr α 0) ((u : ℤ) * B'.basis.repr α 1)
        (B'.basis.repr β 0) ((u : ℤ) * B'.basis.repr β 1) := by
  have hmul := (B.orderBasis hf).coord_mul α β
  have hx := congrArg QPair.a hmul
  have hy := congrArg QPair.b hmul
  dsimp only [QIntBasis.coord, QPair.mul] at hx hy
  have hxy := adaptedXY_mul_u p (f.factorization p) (f / p ^ f.factorization p) f
    (ordCompl_factor_eq (f := f) (p := p)) T D
    ((B.orderBasis hf).basis.repr α 0) ((B.orderBasis hf).basis.repr α 1)
    ((B.orderBasis hf).basis.repr β 0) ((B.orderBasis hf).basis.repr β 1)
  exact ⟨hx.trans hxy.1, (congrArg (fun z => ((f / p ^ f.factorization p : ℕ) : ℤ) * z) hy).trans hxy.2⟩

theorem adapted_coord_primitivity {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    (α : quadraticOrder K f) :
    let h := f.factorization p
    let u := f / p ^ h
    let B' := B.orderBasis hf
    IsLocallyPrimitive p α ↔ ¬ p ∣ Int.gcd (B'.basis.repr α 0) ((u : ℤ) * B'.basis.repr α 1) := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hu_ndvd : ¬ p ∣ f / p ^ f.factorization p := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hf)
  have hu_ndvd_z : ¬ ((p : ℤ) ∣ ((f / p ^ f.factorization p : ℕ) : ℤ)) :=
    fun hz => hu_ndvd (Int.ofNat_dvd.mp hz)
  have hgl := gl2_local_primitivity_iff p hp_is 0 ((f / p ^ f.factorization p : ℕ) : ℤ)
    ((B.orderBasis hf).basis.repr α 0) ((B.orderBasis hf).basis.repr α 1) hu_ndvd_z
  simp only [zero_mul, add_zero] at hgl
  rw [isLocallyPrimitive_iff_coord (B.orderBasis hf).basis p α]
  exact hgl.symm

theorem adapted_coord_content_eq {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    {α β : quadraticOrder K f} (hαβ : α * β ≠ 0) :
    let h := f.factorization p
    let u := f / p ^ h
    let B' := B.orderBasis hf
    ringContentVal p (α * β) =
      natVal p (Int.gcd
        (adaptedX p h D (B'.basis.repr α 0) ((u : ℤ) * B'.basis.repr α 1)
          (B'.basis.repr β 0) ((u : ℤ) * B'.basis.repr β 1))
        (adaptedY p h T (B'.basis.repr α 0) ((u : ℤ) * B'.basis.repr α 1)
          (B'.basis.repr β 0) ((u : ℤ) * B'.basis.repr β 1))) := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hu_ndvd : ¬ p ∣ f / p ^ f.factorization p := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hf)
  have hu_ndvd_z : ¬ ((p : ℤ) ∣ ((f / p ^ f.factorization p : ℕ) : ℤ)) :=
    fun hz => hu_ndvd (Int.ofNat_dvd.mp hz)
  have hne : (B.orderBasis hf).basis.repr (α * β) 0 ≠ 0 ∨
      (B.orderBasis hf).basis.repr (α * β) 1 ≠ 0 := by
    by_contra h0
    apply hαβ
    apply (B.orderBasis hf).basis.ext_elem_iff.mpr
    intro i; fin_cases i <;> simp_all
  have hgl := gl2_local_content_invariance p hp_is 0 ((f / p ^ f.factorization p : ℕ) : ℤ)
    ((B.orderBasis hf).basis.repr (α * β) 0) ((B.orderBasis hf).basis.repr (α * β) 1)
    hu_ndvd_z hne
  simp only [zero_mul, add_zero] at hgl
  obtain ⟨hmul1, hmul2⟩ := adapted_coord_mul_eq B (p := p) hf α β
  dsimp only at hmul1 hmul2 ⊢
  rw [ringContentVal_eq_natVal (B.orderBasis hf).basis hp hαβ,
    ringContent_eq_coord_content (B.orderBasis hf).basis (α * β),
    ← hgl.2, hmul1, hmul2]

end Helpers

/-! ### `M0`, `PO10-L1-RAM`, `M1`, `N0` — Maximal Quadratic Orders `𝓞 K` -/

/-- **M0 (Abstract Maximal Quadratic Order Valuation Dichotomy)**:
In any quadratic number field `K`, at every rational prime `p`, for locally primitive nonzero-norm
`α, β : 𝓞 K`, `v_p(c_{O_K}(α β)) ∈ {0, min(v_p(N(α)), v_p(N(β)))}`. -/
theorem abstract_M0 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {α β : 𝓞 K} (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0) :
    ringContentVal p (α * β) = 0 ∨
      ringContentVal p (α * β) =
        min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p) := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hmax : LocallyMaximalAt T D p := ringOfIntegers_maximalOrder B p hp_is
  rw [isLocallyPrimitive_iff_coord B.basis p α] at hα
  rw [isLocallyPrimitive_iff_coord B.basis p β] at hβ
  rw [B.norm_eq_qNorm α] at hA ⊢
  rw [B.norm_eq_qNorm β] at hB ⊢
  have hM0 := maximal_order_valuation_dichotomy T D
    (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1)
    p hp_is hmax hα hβ hA hB
  have hα_ne : α ≠ 0 := by intro h0; apply hA; rw [h0, B.coord_zero]; simp [QPair.zero, QPair.norm, qNorm]
  have hβ_ne : β ≠ 0 := by intro h0; apply hB; rw [h0, B.coord_zero]; simp [QPair.zero, QPair.norm, qNorm]
  have hαβ_ne : α * β ≠ 0 := mul_ne_zero hα_ne hβ_ne
  rw [ringContentVal_eq_natVal B.basis hp hαβ_ne, ringContent_eq_coord_content B.basis (α * β)]
  have hmul : B.coord (α * β) = (B.coord α).mul T D (B.coord β) := B.coord_mul α β
  have hx : B.basis.repr (α * β) 0 =
      compX D (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
    congrArg QPair.a hmul
  have hy : B.basis.repr (α * β) 1 =
      compY T (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
    congrArg QPair.b hmul
  rw [hx, hy, ← intVal_eq_natAbs_factorization hp hA, ← intVal_eq_natAbs_factorization hp hB]
  exact hM0

/-- **PO10-L1-RAM (Abstract Ramified Saturation)**:
If `p ∣ NumberField.discr K` and `α : 𝓞 K` is `p`-locally primitive with `p^L ∣ N(α)`, then `L ≤ 1`
and `p ∣ coord₁(α * β) → p^L ∣ coord₁(α * β)` in every quadratic integral basis `B`. -/
theorem abstract_PO10_L1_RAM {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {p L : ℕ} (hp : p.Prime)
    (hdisc : (p : ℤ) ∣ NumberField.discr K)
    {α : 𝓞 K} (hα : IsLocallyPrimitive p α)
    (hA : (p : ℤ) ^ L ∣ Algebra.norm ℤ α) :
    L ≤ 1 ∧ ∀ (T D : ℤ) (B : QIntBasis (𝓞 K) T D) (β : 𝓞 K),
      (p : ℤ) ∣ B.basis.repr (α * β) 1 → (p : ℤ) ^ L ∣ B.basis.repr (α * β) 1 := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hL : L ≤ 1 := by
    obtain ⟨T₀, D₀, ⟨B₀⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
    have hα' := (isLocallyPrimitive_iff_coord B₀.basis p α).mp hα
    have hdisc' : (p : ℤ) ∣ disc T₀ D₀ := by rwa [← ringOfIntegers_discr_eq B₀]
    have hA' : (p : ℤ) ^ L ∣ qNorm T₀ D₀ (B₀.basis.repr α 0) (B₀.basis.repr α 1) := by
      have h' := hA
      rw [B₀.norm_eq_qNorm α] at h'
      exact h'
    exact (maximal_order_ramified_y_saturation T₀ D₀
      (B₀.basis.repr α 0) (B₀.basis.repr α 1) 1 0 p L hp_is
      (ringOfIntegers_maximalOrder B₀ p hp_is) hα' hdisc' hA').1
  refine ⟨hL, ?_⟩
  intro T D B β hy
  have hα' := (isLocallyPrimitive_iff_coord B.basis p α).mp hα
  have hdisc' : (p : ℤ) ∣ disc T D := by rwa [← ringOfIntegers_discr_eq B]
  have hA' : (p : ℤ) ^ L ∣ qNorm T D (B.basis.repr α 0) (B.basis.repr α 1) := by
    have h' := hA
    rw [B.norm_eq_qNorm α] at h'
    exact h'
  have hsat := (maximal_order_ramified_y_saturation T D
    (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1)
    p L hp_is (ringOfIntegers_maximalOrder B p hp_is) hα' hdisc' hA').2
  have hy_eq : B.basis.repr (α * β) 1 =
      compY T (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
    congrArg QPair.b (B.coord_mul α β)
  rw [hy_eq] at hy ⊢
  exact hsat hy

/-- **M1 (Abstract Maximal Quadratic Order Power Content Identity)**:
In `𝓞 K`, for `k ≥ 2`, `m, n > 0`, and primitive `α, β` with `|N(α)| = m^k` and `|N(β)| = n^k`,
automatically `gcd(gcd m n, disc K) = 1`, `ringContent (α * β)` is a perfect `k`-th power, and in
every integral basis `(1, ω)` it equals `gcd(coord₁(α * β), gcd m n)^k`. -/
theorem abstract_M1 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {k m n : ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    {α β : 𝓞 K} (hα : IsPrimitive α) (hβ : IsPrimitive β)
    (hA : (Algebra.norm ℤ α).natAbs = m ^ k)
    (hB : (Algebra.norm ℤ β).natAbs = n ^ k) :
    Nat.gcd (Nat.gcd m n) (NumberField.discr K).natAbs = 1 ∧
    (∃ r : ℕ, r ^ k = ringContent (α * β)) ∧
    ∀ (T D : ℤ) (B : QIntBasis (𝓞 K) T D),
      ringContent (α * β) = (Int.gcd (B.basis.repr (α * β) 1) (Nat.gcd m n : ℤ)) ^ k := by
  obtain ⟨T₀, D₀, ⟨B₀⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hα₀ : Int.gcd (B₀.basis.repr α 0) (B₀.basis.repr α 1) = 1 :=
    (isPrimitive_iff_coord_primitive B₀.basis α).mp hα
  have hβ₀ : Int.gcd (B₀.basis.repr β 0) (B₀.basis.repr β 1) = 1 :=
    (isPrimitive_iff_coord_primitive B₀.basis β).mp hβ
  have hA₀ : (qNorm T₀ D₀ (B₀.basis.repr α 0) (B₀.basis.repr α 1)).natAbs = m ^ k := by
    have h' := hA
    rw [B₀.norm_eq_qNorm α] at h'
    exact h'
  have hB₀ : (qNorm T₀ D₀ (B₀.basis.repr β 0) (B₀.basis.repr β 1)).natAbs = n ^ k := by
    have h' := hB
    rw [B₀.norm_eq_qNorm β] at h'
    exact h'
  have hM1₀ := maximal_order_power_content T₀ D₀
    (B₀.basis.repr α 0) (B₀.basis.repr α 1) (B₀.basis.repr β 0) (B₀.basis.repr β 1)
    k m n hk hm hn (ringOfIntegers_maximalOrder B₀) hα₀ hβ₀ hA₀ hB₀
  have hmul₀ : B₀.coord (α * β) = (B₀.coord α).mul T₀ D₀ (B₀.coord β) := B₀.coord_mul α β
  have hx₀ : B₀.basis.repr (α * β) 0 =
      compX D₀ (B₀.basis.repr α 0) (B₀.basis.repr α 1) (B₀.basis.repr β 0) (B₀.basis.repr β 1) :=
    congrArg QPair.a hmul₀
  have hy₀ : B₀.basis.repr (α * β) 1 =
      compY T₀ (B₀.basis.repr α 0) (B₀.basis.repr α 1) (B₀.basis.repr β 0) (B₀.basis.repr β 1) :=
    congrArg QPair.b hmul₀
  refine ⟨?_, ?_, ?_⟩
  · rw [ringOfIntegers_discr_eq B₀]
    exact coprime_gcd_disc_of_locallyMaximal hk hm
      (fun p hp _ => ringOfIntegers_maximalOrder B₀ p hp) hα₀ hA₀
  · rcases hM1₀.2 with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [ringContent_eq_coord_content B₀.basis (α * β), hx₀, hy₀]
    exact hr
  · intro T D B
    have hα_p : Int.gcd (B.basis.repr α 0) (B.basis.repr α 1) = 1 :=
      (isPrimitive_iff_coord_primitive B.basis α).mp hα
    have hβ_p : Int.gcd (B.basis.repr β 0) (B.basis.repr β 1) = 1 :=
      (isPrimitive_iff_coord_primitive B.basis β).mp hβ
    have hA_p : (qNorm T D (B.basis.repr α 0) (B.basis.repr α 1)).natAbs = m ^ k := by
      have h' := hA
      rw [B.norm_eq_qNorm α] at h'
      exact h'
    have hB_p : (qNorm T D (B.basis.repr β 0) (B.basis.repr β 1)).natAbs = n ^ k := by
      have h' := hB
      rw [B.norm_eq_qNorm β] at h'
      exact h'
    have hM1 := maximal_order_power_content T D
      (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1)
      k m n hk hm hn (ringOfIntegers_maximalOrder B) hα_p hβ_p hA_p hB_p
    have hmul : B.coord (α * β) = (B.coord α).mul T D (B.coord β) := B.coord_mul α β
    have hx : B.basis.repr (α * β) 0 =
        compX D (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
      congrArg QPair.a hmul
    have hy : B.basis.repr (α * β) 1 =
        compY T (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
      congrArg QPair.b hmul
    rw [ringContent_eq_coord_content B.basis (α * β), hx, hy]
    exact hM1.1

/-- **N0 (Abstract Maximal-Order Finite Product Power Content)**:
In `𝓞 K`, for `k ≥ 2` and any finite list `αs` of primitive elements with signed `k`-th-power norms
`|N(α)| = m^k` (`m > 0`), `αs.prod ≠ 0`, `ringContent αs.prod` is a positive `k`-th power,
and the primitive normalization `ringNormalize αs.prod` has `k`-th power absolute norm. -/
theorem abstract_N0 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {k : ℕ} (hk : 2 ≤ k)
    (αs : List (𝓞 K)) (hprim : ∀ α ∈ αs, IsPrimitive α)
    (hpow : ∀ α ∈ αs, ∃ m : ℕ, 0 < m ∧ (Algebra.norm ℤ α).natAbs = m ^ k) :
    αs.prod ≠ 0 ∧
    Algebra.norm ℤ αs.prod ≠ 0 ∧
    (∃ r : ℕ, 0 < r ∧ ringContent αs.prod = r ^ k) ∧
    (∃ M : ℕ, 0 < M ∧ (Algebra.norm ℤ (ringNormalize αs.prod)).natAbs = M ^ k) := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hN0 := maximal_order_finite_product_power_content T D k hk
    (ringOfIntegers_maximalOrder B) (αs.map B.coord)
    (by
      intro q hq
      rcases List.mem_map.mp hq with ⟨α, hα, rfl⟩
      exact (isPrimitive_iff_coord_primitive B.basis α).mp (hprim α hα))
    (by
      intro q hq
      rcases List.mem_map.mp hq with ⟨α, hα, rfl⟩
      rcases hpow α hα with ⟨m, hm, hn⟩
      exact ⟨m, hm, by rw [← B.norm_eq_qNorm α]; exact hn⟩)
  dsimp only at hN0
  rw [← B.coord_prod αs] at hN0
  refine ⟨fun h0 => hN0.1 (by rw [h0, B.coord_zero]), ?_, ?_, ?_⟩
  · rw [B.norm_eq_qNorm]; exact hN0.2.1
  · rw [← B.coord_content]; exact hN0.2.2.1
  · rw [ringNormalize_eq_ofCoord_normalize B, B.norm_eq_qNorm, B.coord_ofCoord]
    exact hN0.2.2.2

/-! ### `X0`, `X1` — Mixed-Power Composition in `𝓞 K` -/

/-- **X0 (Abstract Maximal-Order Mixed-Power Dichotomy)**:
In `𝓞 K`, for `r, s ≥ 2`, `m, n > 0`, and primitive `α, β` with `|N(α)| = m^r`, `|N(β)| = n^s`,
`v_p(c_{O_K}(α β)) ∈ {0, min(r v_p(m), s v_p(n))}` at every rational prime `p`. -/
theorem abstract_X0 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {p r s m n : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : 0 < m) (hn : 0 < n) (hp : p.Prime)
    {α β : 𝓞 K} (hα : IsPrimitive α) (hβ : IsPrimitive β)
    (hA : (Algebra.norm ℤ α).natAbs = m ^ r)
    (hB : (Algebra.norm ℤ β).natAbs = n ^ s) :
    ringContentVal p (α * β) = 0 ∨
      ringContentVal p (α * β) = min (r * m.factorization p) (s * n.factorization p) := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hα_p : Int.gcd (B.basis.repr α 0) (B.basis.repr α 1) = 1 :=
    (isPrimitive_iff_coord_primitive B.basis α).mp hα
  have hβ_p : Int.gcd (B.basis.repr β 0) (B.basis.repr β 1) = 1 :=
    (isPrimitive_iff_coord_primitive B.basis β).mp hβ
  have hA_p : (qNorm T D (B.basis.repr α 0) (B.basis.repr α 1)).natAbs = m ^ r := by
    have h' := hA
    rw [B.norm_eq_qNorm α] at h'
    exact h'
  have hB_p : (qNorm T D (B.basis.repr β 0) (B.basis.repr β 1)).natAbs = n ^ s := by
    have h' := hB
    rw [B.norm_eq_qNorm β] at h'
    exact h'
  have hX0 := mixed_power_maximal_order T D
    (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1)
    p r s m n hr hs hm hn hp_is (ringOfIntegers_maximalOrder B) hα_p hβ_p hA_p hB_p
  have hα_ne : α ≠ 0 := by
    intro h0
    apply Nat.ne_of_gt (pow_pos hm r)
    rw [← hA, (norm_eq_zero_iff hdeg α).mpr h0]
    rfl
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply Nat.ne_of_gt (pow_pos hn s)
    rw [← hB, (norm_eq_zero_iff hdeg β).mpr h0]
    rfl
  have hαβ_ne : α * β ≠ 0 := mul_ne_zero hα_ne hβ_ne
  rw [ringContentVal_eq_natVal B.basis hp hαβ_ne, ringContent_eq_coord_content B.basis (α * β)]
  have hmul : B.coord (α * β) = (B.coord α).mul T D (B.coord β) := B.coord_mul α β
  have hx : B.basis.repr (α * β) 0 =
      compX D (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
    congrArg QPair.a hmul
  have hy : B.basis.repr (α * β) 1 =
      compY T (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
    congrArg QPair.b hmul
  rw [hx, hy, ← natVal_eq_factorization hp (Nat.ne_of_gt hm),
    ← natVal_eq_factorization hp (Nat.ne_of_gt hn)]
  exact hX0

/-- **X1 (Abstract Maximal-Order Mixed-Power GCD Exponent Law)**:
In `𝓞 K`, for `r, s ≥ 2`, `m, n > 0`, and primitive `α, β` with `|N(α)| = m^r`, `|N(β)| = n^s`,
`ringContent (α * β)` is always a perfect `gcd(r, s)`-th power. -/
theorem abstract_X1 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {r s m n : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : 0 < m) (hn : 0 < n)
    {α β : 𝓞 K} (hα : IsPrimitive α) (hβ : IsPrimitive β)
    (hA : (Algebra.norm ℤ α).natAbs = m ^ r)
    (hB : (Algebra.norm ℤ β).natAbs = n ^ s) :
    ∃ w : ℕ, w ^ (Nat.gcd r s) = ringContent (α * β) := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hα_p : Int.gcd (B.basis.repr α 0) (B.basis.repr α 1) = 1 :=
    (isPrimitive_iff_coord_primitive B.basis α).mp hα
  have hβ_p : Int.gcd (B.basis.repr β 0) (B.basis.repr β 1) = 1 :=
    (isPrimitive_iff_coord_primitive B.basis β).mp hβ
  have hA_p : (qNorm T D (B.basis.repr α 0) (B.basis.repr α 1)).natAbs = m ^ r := by
    have h' := hA
    rw [B.norm_eq_qNorm α] at h'
    exact h'
  have hB_p : (qNorm T D (B.basis.repr β 0) (B.basis.repr β 1)).natAbs = n ^ s := by
    have h' := hB
    rw [B.norm_eq_qNorm β] at h'
    exact h'
  have hX1 := mixed_power_maximal_order_gcd_exp T D
    (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1)
    r s m n hr hs hm hn (ringOfIntegers_maximalOrder B) hα_p hβ_p hA_p hB_p
  have hmul : B.coord (α * β) = (B.coord α).mul T D (B.coord β) := B.coord_mul α β
  have hx : B.basis.repr (α * β) 0 =
      compX D (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
    congrArg QPair.a hmul
  have hy : B.basis.repr (α * β) 1 =
      compY T (B.basis.repr α 0) (B.basis.repr α 1) (B.basis.repr β 0) (B.basis.repr β 1) :=
    congrArg QPair.b hmul
  rw [ringContent_eq_coord_content B.basis (α * β), hx, hy]
  exact hX1

/-- **X1 Abstract Sharpness Witness** (`𝓞 K` with Gaussian integral basis `(1, i)`):
For every `r, s ≥ 2`, constructs primitive `α, β : 𝓞 K` whose product content `5^r * 13^s` is
a `gcd(r, s)`-th power and cannot be any strictly larger `e`-th power (`e ∣ gcd r s`). -/
theorem abstract_X1_sharpness {K : Type*} [Field K] [NumberField K]
    (B : QIntBasis (𝓞 K) 0 1) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    let u := (s + r - 1) / r
    let v := (r + s - 1) / s
    ∃ α β : 𝓞 K,
      IsPrimitive α ∧ IsPrimitive β ∧
      Algebra.norm ℤ α = ((5 * 13 ^ u : ℤ)) ^ r ∧
      Algebra.norm ℤ β = ((5 ^ v * 13 : ℤ)) ^ s ∧
      ringContent (α * β) = 5 ^ r * 13 ^ s ∧
      (5 ^ (r / Nat.gcd r s) * 13 ^ (s / Nat.gcd r s)) ^ Nat.gcd r s = ringContent (α * β) ∧
      (∀ e w : ℕ, 1 ≤ e → w ^ e = ringContent (α * β) → e ∣ Nat.gcd r s) := by
  let π : QPair := ⟨2, 1⟩
  let ρ : QPair := ⟨3, 2⟩
  let u := (s + r - 1) / r
  let v := (r + s - 1) / s
  let αq := (gaussianPow π r).mul 0 1 (gaussianPow ρ (r * u))
  let βq := (gaussianPow (π.conj 0) (s * v)).mul 0 1 (gaussianPow (ρ.conj 0) s)
  have hsh := mixed_power_sharpness r s hr hs
  refine ⟨B.ofCoord αq, B.ofCoord βq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPrimitive_iff_coord_primitive B.basis]
    change (B.coord (B.ofCoord αq)).Primitive
    rw [B.coord_ofCoord]
    exact hsh.1
  · rw [isPrimitive_iff_coord_primitive B.basis]
    change (B.coord (B.ofCoord βq)).Primitive
    rw [B.coord_ofCoord]
    exact hsh.2.1
  · rw [B.norm_eq_qNorm, B.coord_ofCoord]; exact hsh.2.2.1
  · rw [B.norm_eq_qNorm, B.coord_ofCoord]; exact hsh.2.2.2.1
  · rw [← B.coord_content, B.coord_mul, B.coord_ofCoord, B.coord_ofCoord]; exact hsh.2.2.2.2.1
  · rw [← B.coord_content, B.coord_mul, B.coord_ofCoord, B.coord_ofCoord]; exact hsh.2.2.2.2.2.1
  · rw [← B.coord_content, B.coord_mul, B.coord_ofCoord, B.coord_ofCoord]; exact hsh.2.2.2.2.2.2

/-! ### `N1`, `N2`, `N3` — Arbitrary Orders `quadraticOrder K f` -/

/-- **N1 (Abstract Parenthesization Independence & Removed-Content Product)**:
For any binary parenthesization `t` of nonzero elements in `quadraticOrder K f`,
`t.evalStar = ringNormalize t.eval` and `ringContent t.eval = t.removedContent`. -/
theorem abstract_N1 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f : ℕ} (hf : 1 ≤ f)
    (t : RingTree (quadraticOrder K f)) (ht : t.AllNonZero) :
    t.evalStar = ringNormalize t.eval ∧ ringContent t.eval = t.removedContent := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  let B' := B.orderBasis hf
  have hnd := order_nonSquareDisc B hf
  have ht' : (t.toQTree B').AllNonZero := (RingTree.toQTree_allNonZero B' t).mpr ht
  have hN1 := QTree.evalStar_eq_normalize_eval hnd (t.toQTree B') ht'
  refine ⟨?_, ?_⟩
  · apply B'.coord_injective
    rw [← RingTree.toQTree_evalStar B' t, hN1.1, RingTree.toQTree_eval B' t,
      ringNormalize_eq_ofCoord_normalize B', B'.coord_ofCoord]
  · rw [← B'.coord_content, ← RingTree.toQTree_eval B' t, hN1.2,
      RingTree.toQTree_removedContent B' t]

/-- **N2 (Abstract Sufficient Nonmaximal Finite-Product Criterion)**:
In `quadraticOrder K f` (`1 ≤ f`), if primitive inputs `αs` satisfy `|N(α_i)| = m_i^k`
(`m_i > 0`, `k ≥ 2`) and at each conductor prime `p ∣ f` at most one factor has `p ∣ N(α_i)`,
then `αs.prod ≠ 0` and `ringContent αs.prod` is a perfect `k`-th power. -/
theorem abstract_N2 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f k : ℕ} (hf : 1 ≤ f) (hk : 2 ≤ k)
    (αs : List (quadraticOrder K f))
    (hprim : ∀ α ∈ αs, IsPrimitive α)
    (hpow : ∀ α ∈ αs, ∃ m : ℕ, 0 < m ∧ (Algebra.norm ℤ α).natAbs = m ^ k)
    (hcond : ∀ p : ℕ, p.Prime → p ∣ f →
      (αs.filter (fun α => decide ((p : ℤ) ∣ Algebra.norm ℤ α))).length ≤ 1) :
    αs.prod ≠ 0 ∧ ∃ r : ℕ, r ^ k = ringContent αs.prod := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  let B' := B.orderBasis hf
  have hN2 := multi_input_nonmaximal_sufficient ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) k hk
    (αs.map B'.coord)
    (by
      intro q hq
      rcases List.mem_map.mp hq with ⟨α, hα, rfl⟩
      exact (isPrimitive_iff_coord_primitive B'.basis α).mp (hprim α hα))
    (by
      intro q hq
      rcases List.mem_map.mp hq with ⟨α, hα, rfl⟩
      rcases hpow α hα with ⟨m, hm, hn⟩
      exact ⟨m, hm, by rw [← B'.norm_eq_qNorm α]; exact hn⟩)
    (by
      intro p hp_is hnotmax
      have hp : p.Prime := (isPrime_iff_natPrime p).mp hp_is
      have hpf : p ∣ f := by
        by_contra hnot
        exact hnotmax ((order_locallyMaximalAt_iff_not_dvd B hf hp).mpr hnot)
      rw [list_filter_map_norm_length B hf p αs]
      exact hcond p hp hpf)
  dsimp only at hN2
  rw [← B'.coord_prod αs] at hN2
  refine ⟨fun h0 => hN2.1 (by rw [h0, B'.coord_zero]), ?_⟩
  rw [← B'.coord_content]
  exact hN2.2

/-- **N3 (Abstract Primitive Normalization Criterion)**:
For nonzero `α : quadraticOrder K f` with `|N(α)| = M^k` (`M > 0`, `k ≥ 1`),
`|N(ringNormalize α)|` is a `k`-th power iff `∀ p, p.Prime → k ∣ 2 * ringContentVal p α`. -/
theorem abstract_N3 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f M k : ℕ} (hf : 1 ≤ f)
    (hk : 1 ≤ k) (hM : 0 < M)
    {α : quadraticOrder K f} (hnorm : (Algebra.norm ℤ α).natAbs = M ^ k) :
    (∃ r : ℕ, r ^ k = (Algebra.norm ℤ (ringNormalize α)).natAbs) ↔
      ∀ p : ℕ, p.Prime → k ∣ 2 * ringContentVal p α := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  let B' := B.orderBasis hf
  have hα_ne : α ≠ 0 := by
    intro h0
    apply Nat.ne_of_gt (pow_pos hM k)
    rw [← hnorm, (order_norm_eq_zero_iff hdeg hf α).mpr h0]
    rfl
  have hnorm_q : ((B'.coord α).norm ((f : ℤ) * T) ((f : ℤ) ^ 2 * D)).natAbs = M ^ k := by
    rwa [← B'.norm_eq_qNorm α]
  have hN3 := N3_quadratic_order ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) (B'.coord α) M k hk hM hnorm_q
  rw [ringNormalize_eq_ofCoord_normalize B' α, B'.norm_eq_qNorm, B'.coord_ofCoord]
  rw [hN3]
  constructor
  · intro h p hp
    have hv := h p ((isPrime_iff_natPrime p).mpr hp)
    rwa [B'.coord_content, ← ringContentVal_eq_natVal B'.basis hp hα_ne] at hv
  · intro h p hp_is
    have hp : p.Prime := (isPrime_iff_natPrime p).mp hp_is
    have hv := h p hp
    rwa [ringContentVal_eq_natVal B'.basis hp hα_ne, ← B'.coord_content] at hv

/-- **N3 Corollary (`k = 2`)**: Square absolute norms always survive primitive normalization
in every quadratic order `quadraticOrder K f`. -/
theorem abstract_N3_square_always_survives {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f M : ℕ} (hf : 1 ≤ f) (hM : 0 < M)
    {α : quadraticOrder K f} (hnorm : (Algebra.norm ℤ α).natAbs = M ^ 2) :
    ∃ r : ℕ, r ^ 2 = (Algebra.norm ℤ (ringNormalize α)).natAbs := by
  rw [abstract_N3 hdeg hf (by decide) hM hnorm]
  intro p _hp
  exact Nat.dvd_mul_right 2 _

/-! ### `C0`, `C1`, `C2`, `C3`, `C3-PREC` — Conductor Defects in Arbitrary Quadratic Orders -/

private theorem depth_eq_of_pow_dvd_sub {p h : ℕ} (hp : 2 ≤ p) {a₁ a₂ : ℤ}
    (hsub : (p : ℤ) ^ h ∣ a₁ - a₂) :
    depth p h a₁ = depth p h a₂ := by
  have hle : ∀ x y : ℤ, (p : ℤ) ^ h ∣ x - y → depth p h x ≤ depth p h y := by
    intro x y hxy
    by_contra hlt
    have hlt' : depth p h y < depth p h x := Nat.lt_of_not_ge hlt
    have hx_le : depth p h x ≤ h := depth_le_h p h x
    have hy_lt : depth p h y < h := lt_of_lt_of_le hlt' hx_le
    have hy1_le_hx : depth p h y + 1 ≤ depth p h x := hlt'
    have hy1_le_h : depth p h y + 1 ≤ h := le_trans hy1_le_hx hx_le
    have hdvd_hx : (p : ℤ) ^ (depth p h y + 1) ∣ x := by
      have hp1 : (p : ℤ) ^ (depth p h y + 1) ∣ (p : ℤ) ^ depth p h x := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
        exact Nat.pow_dvd_pow p hy1_le_hx
      exact Int.dvd_trans hp1 (pow_depth_dvd (p := p) (h := h) hp x)
    have hdvd_h : (p : ℤ) ^ (depth p h y + 1) ∣ (p : ℤ) ^ h := by
      rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
      exact Nat.pow_dvd_pow p hy1_le_h
    have hy_eq : y = x - (x - y) := by ring
    have hdvd_y : (p : ℤ) ^ (depth p h y + 1) ∣ y := by
      have hdvd_sub := Int.dvd_sub hdvd_hx (Int.dvd_trans hdvd_h hxy)
      rwa [← hy_eq] at hdvd_sub
    exact (not_pow_succ_depth_dvd (p := p) (h := h) hp hy_lt).2 hdvd_y
  have hsub' : (p : ℤ) ^ h ∣ a₂ - a₁ := by
    have : a₂ - a₁ = -(a₁ - a₂) := by ring
    rw [this]
    exact Int.dvd_neg.mpr hsub
  exact le_antisymm (hle a₁ a₂ hsub) (hle a₂ a₁ hsub')

/-- The conductor depth `depth p (f.factorization p) (B.basis.repr (α : 𝓞 K) 0)` of an element
`α : quadraticOrder K f` is independent of the choice of integral basis `B` of `𝓞 K`. -/
theorem conductorDepth_basis_independent {K : Type*} [Field K] [NumberField K]
    {T₁ D₁ T₂ D₂ : ℤ} (B₁ : QIntBasis (𝓞 K) T₁ D₁) (B₂ : QIntBasis (𝓞 K) T₂ D₂)
    {f p : ℕ} (hp : p.Prime) (α : quadraticOrder K f) :
    depth p (f.factorization p) (B₁.basis.repr (α : 𝓞 K) 0) =
      depth p (f.factorization p) (B₂.basis.repr (α : 𝓞 K) 0) := by
  let n : ℤ := B₁.basis.repr (B₂.basis 1) 0
  let ε : ℤ := B₁.basis.repr (B₂.basis 1) 1
  have hb2_1 : B₂.basis 1 = n • B₁.basis 0 + ε • B₁.basis 1 := by
    have hs := (B₁.basis.sum_repr (B₂.basis 1)).symm
    rw [Fin.sum_univ_two] at hs
    exact hs
  have hb2_0 : B₂.basis 0 = B₁.basis 0 := by rw [B₂.basis_zero, B₁.basis_zero]
  have hsum₂ : (α : 𝓞 K) =
      B₂.basis.repr (α : 𝓞 K) 0 • B₂.basis 0 + B₂.basis.repr (α : 𝓞 K) 1 • B₂.basis 1 := by
    have hs := (B₂.basis.sum_repr (α : 𝓞 K)).symm
    rw [Fin.sum_univ_two] at hs
    exact hs
  have hrepr : B₁.basis.repr (α : 𝓞 K) 0 =
      B₂.basis.repr (α : 𝓞 K) 0 + n * B₂.basis.repr (α : 𝓞 K) 1 := by
    have hα_in_B₁ : (α : 𝓞 K) =
        (B₂.basis.repr (α : 𝓞 K) 0 + n * B₂.basis.repr (α : 𝓞 K) 1) • B₁.basis 0 +
        (ε * B₂.basis.repr (α : 𝓞 K) 1) • B₁.basis 1 := by
      nth_rw 1 [hsum₂, hb2_0, hb2_1, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      congr 2 <;> ring
    have h0 := congrArg (fun z => B₁.basis.repr z 0) hα_in_B₁
    rw [map_add, map_zsmul, map_zsmul] at h0
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self_apply, Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq,
      mul_zero, add_zero] at h0
    exact h0
  have hmem : (f : ℤ) ∣ B₂.basis.repr (α : 𝓞 K) 1 := (mem_quadraticOrder_iff B₂ f α.1).mp α.2
  have hph_f : (p : ℤ) ^ f.factorization p ∣ (f : ℤ) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd]
    exact Nat.ordProj_dvd f p
  have hsub : (p : ℤ) ^ f.factorization p ∣
      B₁.basis.repr (α : 𝓞 K) 0 - B₂.basis.repr (α : 𝓞 K) 0 := by
    rw [hrepr, add_sub_cancel_left]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_trans hph_f hmem)
  exact depth_eq_of_pow_dvd_sub hp.two_le hsub

/-- **C0 Coarse Exhaustive Regime-Bound Wrapper (Backward-Compatible)**:
For any quadratic integral basis `B` of `𝓞 K`, conductor `f ≥ 1`, prime `p ∣ f` (including `p = 2`),
and `p`-locally primitive nonzero-norm `α, β : quadraticOrder K f`, wraps the coarse four-regime
disjunction `C0_exhaustive` (equal-shallow interval `[j, 2j]` and saturated `C1` endpoint band).
For the exact residue-sensitive `C0` equalities (`S0` equal-shallow formula, `p = 2` parity tightening,
`C0-S`, `G0`-equivalent formula, and all saturated prime-type formulas), see `AbstractC0Exact.lean`
(`abstract_C0_exact` and `abstract_C0_*`). -/
theorem abstract_C0 {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0) :
    let h := f.factorization p
    let a := B.basis.repr (α : 𝓞 K) 0
    let c := B.basis.repr (β : 𝓞 K) 0
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    (t = 0 ∧ M = 0) ∨
    (depth p h a ≠ depth p h c ∧ t = min (depth p h a) (depth p h c) ∧ M = 2 * min (depth p h a) (depth p h c)) ∨
    (depth p h a = depth p h c ∧ depth p h a < h ∧ M = 2 * depth p h a ∧ depth p h a ≤ t ∧ t ≤ 2 * depth p h a) ∨
    (depth p h a = h ∧ depth p h c = h ∧ (t ≤ M ∧ (M - t ≤ h ∨ t ≤ h))) := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hmax : LocallyMaximalAt T D p := ringOfIntegers_maximalOrder B p hp_is
  let B' := B.orderBasis hf
  let u : ℕ := f / p ^ f.factorization p
  let btilde : ℤ := (u : ℤ) * B'.basis.repr α 1
  let dtilde : ℤ := (u : ℤ) * B'.basis.repr β 1
  have hab : ¬ p ∣ Int.gcd (B'.basis.repr α 0) btilde :=
    (adapted_coord_primitivity B hf hp α).mp hα
  have hcd : ¬ p ∣ Int.gcd (B'.basis.repr β 0) dtilde :=
    (adapted_coord_primitivity B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B'.basis.repr α 0) btilde ≠ 0 := by
    rwa [← adapted_coord_norm_eq B hf α]
  have hB' : adaptedNorm p (f.factorization p) T D (B'.basis.repr β 0) dtilde ≠ 0 := by
    rwa [← adapted_coord_norm_eq B hf β]
  have hαβ_ne : α * β ≠ 0 := by
    have hmul_norm : Algebra.norm ℤ (α * β) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hA hB
    intro h0
    apply hmul_norm
    rw [h0, B'.norm_eq_qNorm 0, B'.coord_zero]
    simp only [QPair.zero, QPair.norm, qNorm]
    ring
  have hC0 := C0_exhaustive p (f.factorization p) T D
    (B'.basis.repr α 0) btilde (B'.basis.repr β 0) dtilde
    hp_is hh hmax hab hcd hA' hB'
  have ha_coe : B.basis.repr (α : 𝓞 K) 0 = B'.basis.repr α 0 :=
    congrArg QPair.a (B.orderBasis_coord_coe hf α)
  have hc_coe : B.basis.repr (β : 𝓞 K) 0 = B'.basis.repr β 0 :=
    congrArg QPair.a (B.orderBasis_coord_coe hf β)
  have hA_val : intVal p (adaptedNorm p (f.factorization p) T D (B'.basis.repr α 0) btilde) =
      (Algebra.norm ℤ α).natAbs.factorization p := by
    rw [← adapted_coord_norm_eq B hf α, intVal_eq_natAbs_factorization hp hA]
  have hB_val : intVal p (adaptedNorm p (f.factorization p) T D (B'.basis.repr β 0) dtilde) =
      (Algebra.norm ℤ β).natAbs.factorization p := by
    rw [← adapted_coord_norm_eq B hf β, intVal_eq_natAbs_factorization hp hB]
  have ht_val :
      natVal p (Int.gcd
        (adaptedX p (f.factorization p) D (B'.basis.repr α 0) btilde (B'.basis.repr β 0) dtilde)
        (adaptedY p (f.factorization p) T (B'.basis.repr α 0) btilde (B'.basis.repr β 0) dtilde)) =
      ringContentVal p (α * β) :=
    (adapted_coord_content_eq B hf hp hαβ_ne).symm
  dsimp only
  rw [ha_coe, hc_coe, ← hA_val, ← hB_val, ← ht_val]
  exact hC0

/-- **C1 (Abstract Sharp Endpoint Error Bound)**:
In any quadratic order `quadraticOrder K f` (`1 ≤ f`) at any rational prime `p`, for
`p`-locally primitive nonzero-norm `α, β`, `t ≤ M` and `min t (M - t) ≤ v_p(f)`,
where `M = min (v_p(N(α))) (v_p(N(β)))` and `t = v_p(c_R(α β))`. -/
theorem abstract_C1 {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime)
    {α β : quadraticOrder K f}
    (hα : IsLocallyPrimitive p α) (hβ : IsLocallyPrimitive p β)
    (hA : Algebra.norm ℤ α ≠ 0) (hB : Algebra.norm ℤ β ≠ 0) :
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    t ≤ M ∧ min t (M - t) ≤ f.factorization p := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hmax : LocallyMaximalAt T D p := ringOfIntegers_maximalOrder B p hp_is
  let B' := B.orderBasis hf
  let u : ℕ := f / p ^ f.factorization p
  let btilde : ℤ := (u : ℤ) * B'.basis.repr α 1
  let dtilde : ℤ := (u : ℤ) * B'.basis.repr β 1
  have hab : ¬ p ∣ Int.gcd (B'.basis.repr α 0) btilde :=
    (adapted_coord_primitivity B hf hp α).mp hα
  have hcd : ¬ p ∣ Int.gcd (B'.basis.repr β 0) dtilde :=
    (adapted_coord_primitivity B hf hp β).mp hβ
  have hA' : adaptedNorm p (f.factorization p) T D (B'.basis.repr α 0) btilde ≠ 0 := by
    rwa [← adapted_coord_norm_eq B hf α]
  have hB' : adaptedNorm p (f.factorization p) T D (B'.basis.repr β 0) dtilde ≠ 0 := by
    rwa [← adapted_coord_norm_eq B hf β]
  have hαβ_ne : α * β ≠ 0 := by
    have hmul_norm : Algebra.norm ℤ (α * β) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hA hB
    intro h0
    apply hmul_norm
    rw [h0, B'.norm_eq_qNorm 0, B'.coord_zero]
    simp only [QPair.zero, QPair.norm, qNorm]
    ring
  have hC1 := conductor_endpoint_bound p (f.factorization p) T D
    (B'.basis.repr α 0) btilde (B'.basis.repr β 0) dtilde
    hp_is hmax hab hcd hA' hB'
  have hA_val : intVal p (adaptedNorm p (f.factorization p) T D (B'.basis.repr α 0) btilde) =
      (Algebra.norm ℤ α).natAbs.factorization p := by
    rw [← adapted_coord_norm_eq B hf α, intVal_eq_natAbs_factorization hp hA]
  have hB_val : intVal p (adaptedNorm p (f.factorization p) T D (B'.basis.repr β 0) dtilde) =
      (Algebra.norm ℤ β).natAbs.factorization p := by
    rw [← adapted_coord_norm_eq B hf β, intVal_eq_natAbs_factorization hp hB]
  have ht_val :
      natVal p (Int.gcd
        (adaptedX p (f.factorization p) D (B'.basis.repr α 0) btilde (B'.basis.repr β 0) dtilde)
        (adaptedY p (f.factorization p) T (B'.basis.repr α 0) btilde (B'.basis.repr β 0) dtilde)) =
      ringContentVal p (α * β) :=
    (adapted_coord_content_eq B hf hp hαβ_ne).symm
  dsimp only
  rw [← hA_val, ← hB_val, ← ht_val]
  exact hC1

private theorem eVal_mul_not_dvd {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m) (z : ℤ) :
    eVal p (z * (m : ℤ)) = eVal p z := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hm_z : ¬ (p : ℤ) ∣ (m : ℤ) := fun hz => hm (Int.ofNat_dvd.mp hz)
  have hm_ev : eVal p (m : ℤ) = .fin 0 := (eVal_eq_fin_zero_iff hp.two_le).mpr hm_z
  rw [eVal_mul hp_is, hm_ev]
  cases eVal p z <;> simp [EVal.add]

/-- **C2 (Abstract Exact Ambient-to-Order Correction)**:
For any integral basis `B` of `𝓞 K`, conductor `f ≥ 1`, prime `p`, and nonzero `γ : quadraticOrder K f`,
letting `h = f.factorization p`, `C = v_p(c_{O_K}(γ))`, and `V` be the `ω`-coordinate of the
`p`-primitive normalization `γ / p^C` in `𝓞 K`, the conductor defect satisfies `δ = max(0, h - v_p(V)) ≤ h`,
`δ ≤ C`, `v_p(c_R(γ)) = C - δ`, and `v_p(V)` agrees with the normalized-element valuation
`eVal p (B.basis.repr (ringNormalize (γ : 𝓞 K)) 1)`. -/
theorem abstract_C2 {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) {γ : quadraticOrder K f} (hγ : γ ≠ 0) :
    let h := f.factorization p
    let C := ringContentVal p (γ : 𝓞 K)
    let V := B.basis.repr (γ : 𝓞 K) 1 / (p : ℤ) ^ C
    let δ := conductorDelta h (eVal p V)
    δ ≤ h ∧
    δ ≤ C ∧
    ringContentVal p γ = C - δ ∧
    eVal p (B.basis.repr (ringNormalize (γ : 𝓞 K)) 1) = eVal p V := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  let B' := B.orderBasis hf
  let h : ℕ := f.factorization p
  let u : ℕ := f / p ^ h
  have hu := ordCompl_factor_eq (f := f) (p := p)
  have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hf)
  have hu_ndvd_z : ¬ ((p : ℤ) ∣ (u : ℤ)) := fun hz => hu_ndvd (Int.ofNat_dvd.mp hz)
  have hcoe_0 : B.basis.repr (γ : 𝓞 K) 0 = B'.basis.repr γ 0 :=
    congrArg QPair.a (B.orderBasis_coord_coe hf γ)
  have hcoe_1 : B.basis.repr (γ : 𝓞 K) 1 = (f : ℤ) * B'.basis.repr γ 1 :=
    congrArg QPair.b (B.orderBasis_coord_coe hf γ)
  have hγO_ne : (γ : 𝓞 K) ≠ 0 := fun h0 => hγ (Subtype.ext h0)
  have hne : B.basis.repr (γ : 𝓞 K) 0 ≠ 0 ∨ B.basis.repr (γ : 𝓞 K) 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hγO_ne
    apply B.basis.ext_elem_iff.mpr
    intro i; fin_cases i <;> simp [h0]
  have hmem : (p : ℤ) ^ h ∣ B.basis.repr (γ : 𝓞 K) 1 := by
    rw [hcoe_1]
    have hdiv_f : (p : ℤ) ^ h ∣ (f : ℤ) := ⟨(u : ℤ), (ordCompl_factor_eq (f := f) (p := p)).symm⟩
    exact Int.dvd_mul_of_dvd_left hdiv_f
  have hC2 := C2_exact_correction p h (B.basis.repr (γ : 𝓞 K) 0) (B.basis.repr (γ : 𝓞 K) 1)
    hp_is hne hmem
  have hC_eq : ringContentVal p (γ : 𝓞 K) =
      natVal p (Int.gcd (B.basis.repr (γ : 𝓞 K) 0) (B.basis.repr (γ : 𝓞 K) 1)) := by
    rw [ringContentVal_eq_natVal B.basis hp hγO_ne, ringContent_eq_coord_content B.basis (γ : 𝓞 K)]
  have hyS_div : B.basis.repr (γ : 𝓞 K) 1 / (p : ℤ) ^ h = (u : ℤ) * B'.basis.repr γ 1 := by
    rw [hcoe_1]
    exact div_f_mul_eq_u_mul f p hp (B'.basis.repr γ 1)
  have hgl := gl2_local_content_invariance p hp_is 0 (u : ℤ)
    (B'.basis.repr γ 0) (B'.basis.repr γ 1) hu_ndvd_z (by
      by_contra h0
      push Not at h0
      apply hγ
      apply B'.basis.ext_elem_iff.mpr
      intro i; fin_cases i <;> simp [h0])
  simp only [zero_mul, add_zero] at hgl
  have hcR_eq : ringContentVal p γ =
      natVal p (Int.gcd (B.basis.repr (γ : 𝓞 K) 0) (B.basis.repr (γ : 𝓞 K) 1 / (p : ℤ) ^ h)) := by
    rw [ringContentVal_eq_natVal B'.basis hp hγ, ringContent_eq_coord_content B'.basis γ]
    rw [← hgl.2, hcoe_0, hyS_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [← hC_eq] using hC2.2.2.1
  · simpa only [← hC_eq] using hC2.2.2.2.1
  · rw [hcR_eq]
    simpa only [← hC_eq] using hC2.2.2.2.2
  · -- Normalize equality: `B.basis.repr (ringNormalize (γ : 𝓞 K)) 1` vs `V`
    rw [ringNormalize_eq_ofCoord_normalize B (γ : 𝓞 K)]
    have hcoord_norm : B.basis.repr (B.ofCoord (B.coord (γ : 𝓞 K)).normalize) 1 =
        (B.coord (γ : 𝓞 K)).normalize.b := congrArg QPair.b (B.coord_ofCoord _)
    rw [hcoord_norm]
    let xS := B.basis.repr (γ : 𝓞 K) 0
    let yS := B.basis.repr (γ : 𝓞 K) 1
    let g := (B.coord (γ : 𝓞 K)).content
    let C := ringContentVal p (γ : 𝓞 K)
    let m := g / p ^ C
    have hg_def : g = Int.gcd xS yS := rfl
    have hg_ne : g ≠ 0 := by
      rw [hg_def]
      intro h0
      rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
      rcases hne with h' | h' <;> exact h' (by assumption)
    have hC_val : C = natVal p g := by
      dsimp only [C, g]
      exact hC_eq
    have hm_mul : m * p ^ C = g := by
      dsimp [m]
      exact Nat.div_mul_cancel (by rw [hC_val]; exact pow_natVal_dvd)
    have hm_ndvd : ¬ p ∣ m := by
      have hp_factor : C = g.factorization p := by
        rw [hC_val, natVal_eq_factorization hp hg_ne]
      dsimp [m]
      rw [hp_factor]
      exact Nat.not_dvd_ordCompl hp hg_ne
    have hyS_div_g : (B.coord (γ : 𝓞 K)).normalize.b = yS / (g : ℤ) := by
      change (if g = 0 then B.coord (γ : 𝓞 K) else
        ⟨(B.coord (γ : 𝓞 K)).a / (g : ℤ), (B.coord (γ : 𝓞 K)).b / (g : ℤ)⟩).b = yS / (g : ℤ)
      split_ifs with hg0
      · exact False.elim (hg_ne hg0)
      · rfl
    have hg_dvd_yS : (g : ℤ) ∣ yS := Int.gcd_dvd_right xS yS
    have hyS_eq : yS = (yS / (g : ℤ)) * (g : ℤ) := (Int.ediv_mul_cancel hg_dvd_yS).symm
    have hV_eq : yS / (p : ℤ) ^ C = (yS / (g : ℤ)) * (m : ℤ) := by
      have hpC_ne : (p : ℤ) ^ C ≠ 0 := pow_ne_zero C (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hm_z : (g : ℤ) = (m : ℤ) * (p : ℤ) ^ C := by exact_mod_cast hm_mul.symm
      calc
        yS / (p : ℤ) ^ C = (((yS / (g : ℤ)) * (m : ℤ)) * (p : ℤ) ^ C) / (p : ℤ) ^ C := by
          congr 1
          rw [mul_assoc, ← hm_z]
          exact hyS_eq
        _ = (yS / (g : ℤ)) * (m : ℤ) := Int.mul_ediv_cancel _ hpC_ne
    rw [hyS_div_g, hV_eq, eVal_mul_not_dvd hp hm_ndvd (yS / (g : ℤ))]

/-- **C2 Basis Invariance (Arbitrary Integral Bases of `𝓞 K`)**:
The conductor defect `δ = conductorDelta h (eVal p V)` is independent of the choice of
integral basis `B` of `𝓞 K`. -/
theorem abstract_C2_basis_invariance {K : Type*} [Field K] [NumberField K]
    {T₁ D₁ T₂ D₂ : ℤ} (B₁ : QIntBasis (𝓞 K) T₁ D₁) (B₂ : QIntBasis (𝓞 K) T₂ D₂)
    {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime) {γ : quadraticOrder K f} (hγ : γ ≠ 0) :
    let h := f.factorization p
    let C := ringContentVal p (γ : 𝓞 K)
    conductorDelta h (eVal p (B₁.basis.repr (γ : 𝓞 K) 1 / (p : ℤ) ^ C)) =
      conductorDelta h (eVal p (B₂.basis.repr (γ : 𝓞 K) 1 / (p : ℤ) ^ C)) := by
  have h1 := abstract_C2 B₁ hf hp hγ
  have h2 := abstract_C2 B₂ hf hp hγ
  dsimp only at h1 h2
  have hδ1 := h1.2.1
  have hδ2 := h2.2.1
  have heq1 := h1.2.2.1
  have heq2 := h2.2.2.1
  omega

/-- **C3 Global Dedekind-Domain Product Formula (`DEF-04`)**:
In any quadratic order `quadraticOrder K f` (`1 ≤ f`), for every prime `p` and finite list `αs`
of nonzero elements, the `p`-adic order content valuation equals the Dedekind prime-ideal
ambient valuation sum formula minus the normalized-product conductor defect `δ_p`. -/
theorem abstract_C3_global_product_formula {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (αs : List (quadraticOrder K f))
    (hα : ∀ α ∈ αs, α ≠ 0) :
    let γ : quadraticOrder K f := αs.prod
    let C : ℕ :=
      (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).inf'
        (primesOverFinset_nonempty K hp)
        (fun P => (αs.map (fun (α : quadraticOrder K f) => multiplicity P (Ideal.span {(α : 𝓞 K)}))).sum /
          P.ramificationIdx ℤ)
    ringContentVal p γ =
      C - conductorDelta (f.factorization p)
        (eVal p (B.basis.repr (γ : 𝓞 K) 1 / (p : ℤ) ^ ringContentVal p (γ : 𝓞 K))) := by
  have hγ_ne : αs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hα 0 h0 rfl)
  have hC2 := abstract_C2 B hf hp hγ_ne
  dsimp only at hC2
  have hαO : ∀ a ∈ αs.map (fun α : quadraticOrder K f => α.1), a ≠ 0 := by
    intro a ha h0
    rcases List.mem_map.mp ha with ⟨α, hαm, rfl⟩
    exact hα α hαm (Subtype.ext h0)
  have hDedekind := ambient_prod_content_eq_inf_sum K hp
    (αs.map (fun α : quadraticOrder K f => α.1)) hαO
  rw [← list_coe_prod f αs] at hDedekind
  have hmap_eq : ∀ P : Ideal (𝓞 K),
      ((αs.map (fun α : quadraticOrder K f => α.1)).map
          (fun a => multiplicity P (Ideal.span {a}))).sum =
        (αs.map (fun (α : quadraticOrder K f) => multiplicity P (Ideal.span {(α : 𝓞 K)}))).sum := by
    intro P
    simp only [List.map_map, Function.comp_def]
  dsimp only
  rw [hC2.2.2.1, hDedekind]
  congr 1
  refine Finset.inf'_congr (primesOverFinset_nonempty K hp) rfl (fun P _ => ?_)
  rw [hmap_eq P]

private theorem forall₂_to_listRel {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (k : ℕ) :
    ∀ (xs ys : List (quadraticOrder K f)),
      List.Forall₂ (fun α α' => (p : 𝓞 K) ^ k ∣ (α'.1 - α.1)) xs ys →
      ListRel (fun a a' => (p : ℤ) ^ k ∣ a'.a - a.a ∧ (p : ℤ) ^ k ∣ a'.b - a.b)
        (xs.map (fun α => B.coord α.1)) (ys.map (fun α' => B.coord α'.1))
  | [], [], .nil => ListRel.nil
  | a :: as, b :: bs, .cons hd tl => by
      refine ListRel.cons ?_ (forall₂_to_listRel B k as bs tl)
      have hd' : ((p ^ k : ℕ) : 𝓞 K) ∣ (b.1 - a.1) := by simpa [Nat.cast_pow] using hd
      have hcd := (dvd_iff_dvd_coords B.basis (p ^ k) (b.1 - a.1)).mp hd'
      simpa [QIntBasis.coord, Nat.cast_pow, map_sub, Finsupp.coe_sub, Pi.sub_apply] using hcd

/-- **C3-PREC (Abstract Local Finite-Product Precision Sufficiency)**:
Entrywise congruence modulo `(p : 𝓞 K)^(C + h)` (where `C = v_p(c_{O_K}(∏ α_i))`, `h = v_p(f)`)
preserves nonzero product, ambient content valuation, and exact `quadraticOrder K f` content
valuation at `p`. -/
theorem abstract_C3_local_precision_sufficiency {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f p : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f)
    (αs αs' : List (quadraticOrder K f)) (hγ_ne : αs.prod ≠ 0)
    (hcong : List.Forall₂
      (fun (α α' : quadraticOrder K f) =>
        (p : 𝓞 K) ^ (ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) + f.factorization p) ∣
          ((α' : 𝓞 K) - (α : 𝓞 K)))
      αs αs') :
    αs'.prod ≠ 0 ∧
    ringContentVal p ((αs'.prod : quadraticOrder K f) : 𝓞 K) =
      ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) ∧
    ringContentVal p αs'.prod = ringContentVal p αs.prod := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hh : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  let C : ℕ := ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K)
  let h : ℕ := f.factorization p
  let u : ℕ := f / p ^ h
  have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hf)
  have hu_ndvd_z : ¬ ((p : ℤ) ∣ (u : ℤ)) := fun hz => hu_ndvd (Int.ofNat_dvd.mp hz)
  let qαs : List QPair := αs.map (fun α => B.coord α.1)
  let qαs' : List QPair := αs'.map (fun α' => B.coord α'.1)
  have hprod_eq : QPair.prodList T D qαs = B.coord ((αs.prod : quadraticOrder K f) : 𝓞 K) := by
    rw [list_coe_prod f αs, B.coord_prod, List.map_map]
    rfl
  have hprod_eq' : QPair.prodList T D qαs' = B.coord ((αs'.prod : quadraticOrder K f) : 𝓞 K) := by
    rw [list_coe_prod f αs', B.coord_prod, List.map_map]
    rfl
  have hγO_ne : ((αs.prod : quadraticOrder K f) : 𝓞 K) ≠ 0 := fun h0 => hγ_ne (Subtype.ext h0)
  have hq_ne : QPair.prodList T D qαs ≠ QPair.zero := by
    rw [hprod_eq]
    intro h0
    exact hγO_ne ((B.coord_eq_zero_iff _).mp h0)
  have hC_eq : C = natVal p (QPair.prodList T D qαs).content := by
    dsimp only [C]
    rw [hprod_eq, B.coord_content, ringContentVal_eq_natVal B.basis hp hγO_ne]
  have hγ_mem : (p : ℤ) ^ h ∣ (QPair.prodList T D qαs).b := by
    rw [hprod_eq]
    have hmem : (f : ℤ) ∣ B.basis.repr ((αs.prod : quadraticOrder K f) : 𝓞 K) 1 :=
      (mem_quadraticOrder_iff B f _).mp (αs.prod).2
    have hph : (p : ℤ) ^ h ∣ (f : ℤ) := by
      rw [← Int.natCast_pow, Int.ofNat_dvd]
      exact Nat.ordProj_dvd f p
    exact Int.dvd_trans hph hmem
  have hrel : ListRel
      (fun α α' =>
        (p : ℤ) ^ (natVal p (QPair.prodList T D qαs).content + h) ∣ α'.a - α.a ∧
        (p : ℤ) ^ (natVal p (QPair.prodList T D qαs).content + h) ∣ α'.b - α.b)
      qαs qαs' := by
    rw [← hC_eq]
    exact forall₂_to_listRel B (C + h) αs αs' hcong
  have hprec := C3_finite_product_precision_sufficiency p h T D qαs qαs' hp_is hh hq_ne hγ_mem hrel
  have hγO'_ne : ((αs'.prod : quadraticOrder K f) : 𝓞 K) ≠ 0 := by
    intro h0
    apply hprec.2.1
    rw [hprod_eq', h0, B.coord_zero]
  have hγ'_ne : αs'.prod ≠ 0 := fun h0 => hγO'_ne (by rw [h0]; rfl)
  have hC'_eq : ringContentVal p ((αs'.prod : quadraticOrder K f) : 𝓞 K) = C := by
    rw [ringContentVal_eq_natVal B.basis hp hγO'_ne, ← B.coord_content, ← hprod_eq']
    rw [hprec.2.2.1, ← hC_eq]
  let B' := B.orderBasis hf
  have hcR : ringContentVal p αs.prod =
      natVal p (Int.gcd (QPair.prodList T D qαs).a ((QPair.prodList T D qαs).b / (p : ℤ) ^ h)) := by
    rw [ringContentVal_eq_natVal B'.basis hp hγ_ne, ringContent_eq_coord_content B'.basis αs.prod]
    have hc0 : B.basis.repr ((αs.prod : quadraticOrder K f) : 𝓞 K) 0 = B'.basis.repr αs.prod 0 :=
      congrArg QPair.a (B.orderBasis_coord_coe hf αs.prod)
    have hc1 : B.basis.repr ((αs.prod : quadraticOrder K f) : 𝓞 K) 1 = (f : ℤ) * B'.basis.repr αs.prod 1 :=
      congrArg QPair.b (B.orderBasis_coord_coe hf αs.prod)
    have hdiv : (QPair.prodList T D qαs).b / (p : ℤ) ^ h = (u : ℤ) * B'.basis.repr αs.prod 1 := by
      rw [hprod_eq]
      change B.basis.repr ((αs.prod : quadraticOrder K f) : 𝓞 K) 1 / (p : ℤ) ^ h = _
      rw [hc1]
      exact div_f_mul_eq_u_mul f p hp (B'.basis.repr αs.prod 1)
    have hgl := gl2_local_content_invariance p hp_is 0 (u : ℤ)
      (B'.basis.repr αs.prod 0) (B'.basis.repr αs.prod 1) hu_ndvd_z (by
        by_contra h0; push Not at h0; apply hγ_ne
        apply B'.basis.ext_elem_iff.mpr; intro i; fin_cases i <;> simp [h0])
    simp only [zero_mul, add_zero] at hgl
    rw [hprod_eq, show (B.coord ((αs.prod : quadraticOrder K f) : 𝓞 K)).a = B'.basis.repr αs.prod 0
      from hc0, ← hprod_eq, hdiv, hgl.2]
  have hcR' : ringContentVal p αs'.prod =
      natVal p (Int.gcd (QPair.prodList T D qαs').a ((QPair.prodList T D qαs').b / (p : ℤ) ^ h)) := by
    rw [ringContentVal_eq_natVal B'.basis hp hγ'_ne, ringContent_eq_coord_content B'.basis αs'.prod]
    have hc0 : B.basis.repr ((αs'.prod : quadraticOrder K f) : 𝓞 K) 0 = B'.basis.repr αs'.prod 0 :=
      congrArg QPair.a (B.orderBasis_coord_coe hf αs'.prod)
    have hc1 : B.basis.repr ((αs'.prod : quadraticOrder K f) : 𝓞 K) 1 = (f : ℤ) * B'.basis.repr αs'.prod 1 :=
      congrArg QPair.b (B.orderBasis_coord_coe hf αs'.prod)
    have hdiv : (QPair.prodList T D qαs').b / (p : ℤ) ^ h = (u : ℤ) * B'.basis.repr αs'.prod 1 := by
      rw [hprod_eq']
      change B.basis.repr ((αs'.prod : quadraticOrder K f) : 𝓞 K) 1 / (p : ℤ) ^ h = _
      rw [hc1]
      exact div_f_mul_eq_u_mul f p hp (B'.basis.repr αs'.prod 1)
    have hgl := gl2_local_content_invariance p hp_is 0 (u : ℤ)
      (B'.basis.repr αs'.prod 0) (B'.basis.repr αs'.prod 1) hu_ndvd_z (by
        by_contra h0; push Not at h0; apply hγ'_ne
        apply B'.basis.ext_elem_iff.mpr; intro i; fin_cases i <;> simp [h0])
    simp only [zero_mul, add_zero] at hgl
    rw [hprod_eq', show (B.coord ((αs'.prod : quadraticOrder K f) : 𝓞 K)).a = B'.basis.repr αs'.prod 0
      from hc0, ← hprod_eq', hdiv, hgl.2]
  refine ⟨hγ'_ne, hC'_eq, ?_⟩
  rw [hcR', hcR]
  exact hprec.2.2.2

/-- **C3-PREC (Abstract Global CRT Precision Sufficiency)**:
For `1 < f`, setting `M = ∏_{p ∣ f} p^{C_p + v_p(f)}` (`C_p = v_p(c_{O_K}(∏ α_i))`), any list
`αs' : List (𝓞 K)` entrywise congruent to `αs` modulo `M O_K` automatically lies in
`quadraticOrder K f`, has nonzero product, preserves `v_p(c_{O_K})` and `v_p(c_R)` at every
conductor prime `p ∣ f`, and (together with non-conductor ambient valuations) preserves the exact
global integer content `ringContent`. -/
theorem abstract_C3_global_conductor_precision_sufficiency {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f : ℕ} (hf : 1 < f)
    (αs : List (quadraticOrder K f)) (αs' : List (𝓞 K))
    (hγ_ne : αs.prod ≠ 0)
    (hcong :
      let M : ℕ := ∏ p ∈ f.primeFactors,
        p ^ (ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) + f.factorization p)
      List.Forall₂ (fun (α : quadraticOrder K f) (α' : 𝓞 K) =>
        (M : 𝓞 K) ∣ α' - (α : 𝓞 K)) αs αs') :
    (∀ α' ∈ αs', α' ∈ quadraticOrder K f) ∧
    αs'.prod ≠ 0 ∧
    (∀ (γ' : quadraticOrder K f), (γ' : 𝓞 K) = αs'.prod →
      (∀ p ∈ f.primeFactors,
        ringContentVal p (γ' : 𝓞 K) = ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) ∧
        ringContentVal p γ' = ringContentVal p αs.prod) ∧
      ((∀ p : ℕ, p.Prime → ¬ p ∣ f →
          ringContentVal p (γ' : 𝓞 K) = ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K)) →
        ringContent γ' = ringContent αs.prod)) := by
  have hf_le : 1 ≤ f := le_of_lt hf
  have hf0 : f ≠ 0 := by omega
  let M : ℕ := ∏ p ∈ f.primeFactors,
    p ^ (ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) + f.factorization p)
  have hf_dvd_M : f ∣ M := by
    have hf_eq : ∏ p ∈ f.primeFactors, p ^ f.factorization p = f := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hf0
    rw [← hf_eq]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.pow_dvd_pow p (Nat.le_add_left _ _))
  have hmem_all : ∀ α' ∈ αs', α' ∈ quadraticOrder K f := by
    intro α' hα'
    have hfind : ∀ xs ys, List.Forall₂ (fun (α : quadraticOrder K f) (y : 𝓞 K) =>
        (M : 𝓞 K) ∣ y - (α : 𝓞 K)) xs ys → ∀ y ∈ ys, y ∈ quadraticOrder K f := by
      intro xs ys hrel
      induction hrel with
      | nil =>
          intro y hy
          cases hy
      | @cons α₀ y₀ _ _ hd _ ih =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · rcases hd with ⟨q, hq⟩
            rcases (mem_quadraticOrder_iff_def K f α₀.1).mp α₀.2 with ⟨a₀, z₀, hα⟩
            rcases hf_dvd_M with ⟨k, hk⟩
            refine ⟨a₀, z₀ + (k : 𝓞 K) * q, ?_⟩
            have hy_eq : y = α₀.1 + (M : 𝓞 K) * q := eq_add_of_sub_eq' hq
            rw [hy_eq, hα]
            have hMk : (M : 𝓞 K) = (f : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
            rw [hMk]
            ring
          · exact ih y hy
    exact hfind αs αs' hcong α' hα'
  obtain ⟨p₀, hp₀_mem⟩ := Nat.nonempty_primeFactors.mpr hf
  have hlocal_of_mem : ∀ p (hp_mem : p ∈ f.primeFactors),
      ∀ (βs : List (quadraticOrder K f)),
        (βs.map (fun β : quadraticOrder K f => β.1) = αs') →
        βs.prod ≠ 0 ∧
        ringContentVal p ((βs.prod : quadraticOrder K f) : 𝓞 K) =
          ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) ∧
        ringContentVal p βs.prod = ringContentVal p αs.prod := by
    intro p hp_mem βs hβs
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpf : p ∣ f := Nat.dvd_of_mem_primeFactors hp_mem
    have hpk_dvd : p ^ (ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) + f.factorization p) ∣ M :=
      Finset.dvd_prod_of_mem _ hp_mem
    have hcong_loc : List.Forall₂
        (fun (α α' : quadraticOrder K f) =>
          (p : 𝓞 K) ^ (ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) + f.factorization p) ∣
            ((α' : 𝓞 K) - (α : 𝓞 K)))
        αs βs := by
      have hbuild : ∀ (xs : List (quadraticOrder K f)) (ys : List (𝓞 K)) (zs : List (quadraticOrder K f)),
          List.Forall₂ (fun (α : quadraticOrder K f) (y : 𝓞 K) => (M : 𝓞 K) ∣ y - (α : 𝓞 K)) xs ys →
          zs.map (fun z : quadraticOrder K f => z.1) = ys →
          List.Forall₂
            (fun (α α' : quadraticOrder K f) =>
              (p : 𝓞 K) ^ (ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) + f.factorization p) ∣
                ((α' : 𝓞 K) - (α : 𝓞 K)))
            xs zs := by
        intro xs ys zs hrel hz
        induction hrel generalizing zs with
        | nil =>
            cases zs with
            | nil => exact List.Forall₂.nil
            | cons _ _ => simp at hz
        | cons hd _ ih =>
            cases zs with
            | nil => simp at hz
            | cons z zs' =>
                simp only [List.map_cons, List.cons.injEq] at hz
                refine List.Forall₂.cons ?_ (ih zs' hz.2)
                rw [← hz.1] at hd
                have hpkO : (p : 𝓞 K) ^ (ringContentVal p ((αs.prod : quadraticOrder K f) : 𝓞 K) +
                    f.factorization p) ∣ (M : 𝓞 K) := by
                  rcases hpk_dvd with ⟨q, hq⟩
                  exact ⟨(q : 𝓞 K), by exact_mod_cast hq⟩
                exact dvd_trans hpkO hd
      exact hbuild αs αs' βs hcong hβs
    exact abstract_C3_local_precision_sufficiency hdeg hf_le hp_pr hpf αs βs hγ_ne hcong_loc
  have hex_list : ∃ βs : List (quadraticOrder K f),
      βs.map (fun β : quadraticOrder K f => β.1) = αs' := by
    have hbuild : ∀ l : List (𝓞 K), (∀ y ∈ l, y ∈ quadraticOrder K f) →
        ∃ βs : List (quadraticOrder K f), βs.map (fun β => β.1) = l := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons y ys ih =>
          obtain ⟨βs, hβs⟩ := ih (fun z hz => hl z (by simp [hz]))
          exact ⟨⟨y, hl y (by simp)⟩ :: βs, by simp [hβs]⟩
    exact hbuild αs' hmem_all
  rcases hex_list with ⟨βs, hβs⟩
  have hprod_coe : ((βs.prod : quadraticOrder K f) : 𝓞 K) = αs'.prod := by
    rw [list_coe_prod f βs, hβs]
  have hβ_ne : βs.prod ≠ 0 := (hlocal_of_mem p₀ hp₀_mem βs hβs).1
  have hα'_ne : αs'.prod ≠ 0 := by
    rw [← hprod_coe]
    exact fun h0 => hβ_ne (Subtype.ext h0)
  refine ⟨hmem_all, hα'_ne, ?_⟩
  intro γ' hγ'
  have hγ_eq_β : γ' = βs.prod := Subtype.ext (hγ'.trans hprod_coe.symm)
  subst hγ_eq_β
  refine ⟨?_, ?_⟩
  · intro p hp_mem
    exact (hlocal_of_mem p hp_mem βs hβs).2
  · intro hnoncond
    obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
    let B' := B.orderBasis hf_le
    have hc_ne : ringContent βs.prod ≠ 0 := by
      rw [ringContent_eq_coord_content B'.basis βs.prod]
      intro h0
      rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
      apply hβ_ne
      apply B'.basis.ext_elem_iff.mpr
      intro i; fin_cases i <;> simp [h1, h2]
    have hc_ne0 : ringContent αs.prod ≠ 0 := by
      rw [ringContent_eq_coord_content B'.basis αs.prod]
      intro h0
      rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
      apply hγ_ne
      apply B'.basis.ext_elem_iff.mpr
      intro i; fin_cases i <;> simp [h1, h2]
    refine Nat.eq_of_factorization_eq hc_ne hc_ne0 (fun p => ?_)
    by_cases hp : p.Prime
    · rw [← ringContentVal_eq_factorization B'.basis hp hβ_ne,
        ← ringContentVal_eq_factorization B'.basis hp hγ_ne]
      by_cases hpf : p ∣ f
      · exact (hlocal_of_mem p (Nat.mem_primeFactors.mpr ⟨hp, hpf, hf0⟩) βs hβs).2.2
      · have : Fact p.Prime := ⟨hp⟩
        rw [ringContentVal_eq_maxOrder_of_not_dvd K hdeg p hf_le hpf βs.prod hβ_ne,
          ringContentVal_eq_maxOrder_of_not_dvd K hdeg p hf_le hpf αs.prod hγ_ne]
        exact hnoncond p hp hpf
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **C3-PREC Sharpness Failure**:
In any quadratic order `quadraticOrder K f` (`1 ≤ f`) at any conductor prime `p ∣ f`,
for any `C ≥ 1`, precision `p^{C + h - 1}` is insufficient: exhibits nonzero `γ, γ'`
congruent modulo `p^{C + h - 1}` with identical `c_{O_K}` valuation `C` and distinct
order content valuations `c_R = C` vs `c_R = C - 1`. -/
theorem abstract_C3_precision_sharpness_failure {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f p C : ℕ}
    (hf : 1 ≤ f) (hp : p.Prime) (hpf : p ∣ f) (hC : 1 ≤ C) :
    let h := f.factorization p
    ∃ γ γ' : quadraticOrder K f,
      γ ≠ 0 ∧ γ' ≠ 0 ∧
      (p : 𝓞 K) ^ (C + h - 1) ∣ ((γ' : 𝓞 K) - (γ : 𝓞 K)) ∧
      ringContentVal p (γ : 𝓞 K) = C ∧
      ringContentVal p (γ' : 𝓞 K) = C ∧
      ringContentVal p γ = C ∧
      ringContentVal p γ' = C - 1 ∧
      C - 1 ≠ C := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  let B' := B.orderBasis hf
  let h := f.factorization p
  let u := f / p ^ h
  have hh : 1 ≤ h := hp.factorization_pos_of_dvd (Nat.ne_of_gt hf) hpf
  have hu := ordCompl_factor_eq (f := f) (p := p)
  have hp_ne_z : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let γ : quadraticOrder K f := B'.ofCoord ⟨(p : ℤ) ^ C, 0⟩
  let γ' : quadraticOrder K f := B'.ofCoord ⟨(p : ℤ) ^ C, (p : ℤ) ^ (C - 1)⟩
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have h' := congrArg (fun z => B'.basis.repr z 0) h0
    have hrep : B'.basis.repr γ 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
    simp only [hrep, LinearEquiv.map_zero, Finsupp.zero_apply] at h'
    exact pow_ne_zero C hp_ne_z h'
  have hγ'_ne : γ' ≠ 0 := by
    intro h0
    have h' := congrArg (fun z => B'.basis.repr z 0) h0
    have hrep : B'.basis.repr γ' 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
    simp only [hrep, LinearEquiv.map_zero, Finsupp.zero_apply] at h'
    exact pow_ne_zero C hp_ne_z h'
  have hγO_ne : (γ : 𝓞 K) ≠ 0 := fun h0 => hγ_ne (Subtype.ext h0)
  have hγ'O_ne : (γ' : 𝓞 K) ≠ 0 := fun h0 => hγ'_ne (Subtype.ext h0)
  refine ⟨γ, γ', hγ_ne, hγ'_ne, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · -- `(p : 𝓞 K) ^ (C + h - 1) ∣ (γ' : 𝓞 K) - (γ : 𝓞 K)`
    have hdiff : ((γ' : 𝓞 K) - (γ : 𝓞 K)) =
        ((u : ℤ) * (p : ℤ) ^ (C + h - 1) : 𝓞 K) * B.basis 1 := by
      have hsub : γ' - γ = B'.ofCoord ⟨0, (p : ℤ) ^ (C - 1)⟩ := by
        apply B'.coord_injective
        rw [B'.coord_ofCoord]
        have hrepr0 : B'.basis.repr (γ' - γ) 0 = 0 := by
          rw [map_sub]
          have ha' : B'.basis.repr γ' 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
          have ha : B'.basis.repr γ 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
          simp [ha', ha]
        have hrepr1 : B'.basis.repr (γ' - γ) 1 = (p : ℤ) ^ (C - 1) := by
          rw [map_sub]
          have hb' : B'.basis.repr γ' 1 = (p : ℤ) ^ (C - 1) := congrArg QPair.b (B'.coord_ofCoord _)
          have hb : B'.basis.repr γ 1 = 0 := congrArg QPair.b (B'.coord_ofCoord _)
          simp [hb', hb]
        dsimp [QIntBasis.coord]
        rw [hrepr0, hrepr1]
      have hcoe := congrArg Subtype.val hsub
      dsimp only [QIntBasis.ofCoord] at hcoe
      rw [AddSubgroupClass.coe_sub] at hcoe
      push_cast at hcoe
      rw [B.orderBasis_apply_one hf] at hcoe
      have hcoe' : (γ' : 𝓞 K) - (γ : 𝓞 K) = ((f : 𝓞 K) * (p : 𝓞 K) ^ (C - 1)) * B.basis 1 := by
        rw [hcoe]
        ring
      have hfO : (f : 𝓞 K) = (p : 𝓞 K) ^ h * (u : 𝓞 K) := by
        have hfu : p ^ h * u = f := by
          dsimp [u]
          rw [mul_comm]
          exact Nat.div_mul_cancel (Nat.ordProj_dvd f p)
        exact_mod_cast hfu.symm
      have hpow : (p : 𝓞 K) ^ h * (p : 𝓞 K) ^ (C - 1) = (p : 𝓞 K) ^ (C + h - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hcoe', hfO]
      calc
        (((p : 𝓞 K) ^ h * (u : 𝓞 K)) * (p : 𝓞 K) ^ (C - 1)) * B.basis 1
          = (u : 𝓞 K) * ((p : 𝓞 K) ^ h * (p : 𝓞 K) ^ (C - 1)) * B.basis 1 := by ring
        _ = ((u : ℤ) * (p : ℤ) ^ (C + h - 1) : 𝓞 K) * B.basis 1 := by
              rw [hpow]; push_cast; ring
    rw [hdiff]
    refine ⟨(u : 𝓞 K) * B.basis 1, ?_⟩
    push_cast
    ring
  · -- `ringContentVal p (γ : 𝓞 K) = C`
    have hc : B.coord (γ : 𝓞 K) = ⟨(p : ℤ) ^ C, 0⟩ := by
      rw [B.orderBasis_coord_coe hf γ]
      have ha : B'.basis.repr γ 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
      have hb : B'.basis.repr γ 1 = 0 := congrArg QPair.b (B'.coord_ofCoord _)
      rw [ha, hb]
      simp
    rw [ringContentVal_eq_natVal B.basis hp hγO_ne, ringContent_eq_coord_content B.basis (γ : 𝓞 K)]
    have h0 : B.basis.repr (γ : 𝓞 K) 0 = (p : ℤ) ^ C := congrArg QPair.a hc
    have h1 : B.basis.repr (γ : 𝓞 K) 1 = 0 := congrArg QPair.b hc
    rw [h0, h1]
    simp only [Int.gcd_zero_right, Int.natAbs_pow, Int.natAbs_natCast]
    exact natVal_prime_pow hp_is
  · -- `ringContentVal p (γ' : 𝓞 K) = C`
    have hc : B.coord (γ' : 𝓞 K) = ⟨(p : ℤ) ^ C, (f : ℤ) * (p : ℤ) ^ (C - 1)⟩ := by
      rw [B.orderBasis_coord_coe hf γ']
      have ha : B'.basis.repr γ' 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
      have hb : B'.basis.repr γ' 1 = (p : ℤ) ^ (C - 1) := congrArg QPair.b (B'.coord_ofCoord _)
      rw [ha, hb]
    have hy_eq : (f : ℤ) * (p : ℤ) ^ (C - 1) = (u : ℤ) * (p : ℤ) ^ (C + h - 1) := by
      have hfu : (f : ℤ) = (p : ℤ) ^ h * (u : ℤ) := hu.symm
      calc
        (f : ℤ) * (p : ℤ) ^ (C - 1) = ((p : ℤ) ^ h * (u : ℤ)) * (p : ℤ) ^ (C - 1) := by rw [hfu]
        _ = (u : ℤ) * ((p : ℤ) ^ h * (p : ℤ) ^ (C - 1)) := by ring
        _ = (u : ℤ) * (p : ℤ) ^ (h + (C - 1)) := by rw [← pow_add]
        _ = (u : ℤ) * (p : ℤ) ^ (C + h - 1) := by congr 2; omega
    have hg_eq : Int.gcd ((p : ℤ) ^ C) ((u : ℤ) * (p : ℤ) ^ (C + h - 1)) = p ^ C := by
      have hdvd : (p : ℤ) ^ C ∣ (u : ℤ) * (p : ℤ) ^ (C + h - 1) := by
        refine Int.dvd_mul_of_dvd_right ?_
        rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
        exact Nat.pow_dvd_pow p (by omega)
      apply Nat.dvd_antisymm
      · have hleft := Int.ofNat_dvd_left.mp (Int.gcd_dvd_left ((p : ℤ) ^ C) ((u : ℤ) * (p : ℤ) ^ (C + h - 1)))
        simpa [Int.natAbs_pow, Int.natAbs_natCast] using hleft
      · have hg := Int.dvd_gcd (dvd_refl ((p : ℤ) ^ C)) hdvd
        simpa [Int.natAbs_pow, Int.natAbs_natCast] using hg
    rw [ringContentVal_eq_natVal B.basis hp hγ'O_ne, ringContent_eq_coord_content B.basis (γ' : 𝓞 K)]
    have h0 : B.basis.repr (γ' : 𝓞 K) 0 = (p : ℤ) ^ C := congrArg QPair.a hc
    have h1 : B.basis.repr (γ' : 𝓞 K) 1 = (u : ℤ) * (p : ℤ) ^ (C + h - 1) := by
      change (B.coord (γ' : 𝓞 K)).b = _
      rw [hc, hy_eq]
    rw [h0, h1, hg_eq]
    exact natVal_prime_pow hp_is
  · -- `ringContentVal p γ = C`
    rw [ringContentVal_eq_natVal B'.basis hp hγ_ne, ringContent_eq_coord_content B'.basis γ]
    have h0 : B'.basis.repr γ 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
    have h1 : B'.basis.repr γ 1 = 0 := congrArg QPair.b (B'.coord_ofCoord _)
    rw [h0, h1]
    simp only [Int.gcd_zero_right, Int.natAbs_pow, Int.natAbs_natCast]
    exact natVal_prime_pow hp_is
  · -- `ringContentVal p γ' = C - 1`
    rw [ringContentVal_eq_natVal B'.basis hp hγ'_ne, ringContent_eq_coord_content B'.basis γ']
    have h0 : B'.basis.repr γ' 0 = (p : ℤ) ^ C := congrArg QPair.a (B'.coord_ofCoord _)
    have h1 : B'.basis.repr γ' 1 = (p : ℤ) ^ (C - 1) := congrArg QPair.b (B'.coord_ofCoord _)
    have hg_eq : Int.gcd ((p : ℤ) ^ C) ((p : ℤ) ^ (C - 1)) = p ^ (C - 1) := by
      have hdvd : (p : ℤ) ^ (C - 1) ∣ (p : ℤ) ^ C := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
        exact Nat.pow_dvd_pow p (by omega)
      apply Nat.dvd_antisymm
      · have hright := Int.ofNat_dvd_left.mp (Int.gcd_dvd_right ((p : ℤ) ^ C) ((p : ℤ) ^ (C - 1)))
        simpa [Int.natAbs_pow, Int.natAbs_natCast] using hright
      · have hg := Int.dvd_gcd hdvd (dvd_refl ((p : ℤ) ^ (C - 1)))
        simpa [Int.natAbs_pow, Int.natAbs_natCast] using hg
    rw [h0, h1, hg_eq]
    exact natVal_prime_pow hp_is

end QuadraticPowerContentAbstract

