import QuadraticPowerContentAbstract.PrimeBridge
import QuadraticPowerContent.Composition
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# S1-D Bridge 2: Quadratic Number Fields, Integral Bases, Orders, and `DEF-03`

Establishes the exact equivalence between abstract quadratic number fields
`[Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)`, their ring of integers `𝓞 K`,
their nonmaximal orders `quadraticOrder K f = ℤ + f 𝓞 K`, and the explicit coordinate algebra
`QuadraticPowerContent.QPair T D` with `MaximalOrder T D` (`DEF-03`).
-/

namespace QuadraticPowerContentAbstract

open QuadraticPowerContent
open scoped NumberField Polynomial

/-! ### Basis-independent rational content and primitivity -/

/-- An element `x` of a commutative ring `A` is rational-primitive if no prime `p : ℕ` divides `x` in `A`. -/
def IsPrimitive {A : Type*} [CommRing A] (x : A) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : A) ∣ x)

/-- Local rational primitivity of `x : A` at a prime `p : ℕ`. -/
def IsLocallyPrimitive {A : Type*} [CommRing A] (p : ℕ) (x : A) : Prop :=
  ¬ ((p : A) ∣ x)

/-- Rational content valuation `v_p(c_A(x))` defined intrinsically inside `A`. -/
noncomputable def ringContentVal {A : Type*} [CommRing A] (p : ℕ) (x : A) : ℕ :=
  multiplicity (p : A) x

section
open Classical
/-- Intrinsic rational content `c_A(x) : ℕ` of an element `x` in a free rank-2 `ℤ`-algebra `A`. -/
noncomputable def ringContent {A : Type*} [CommRing A] (x : A) : ℕ :=
  if hx : ∃ g : ℕ, (x = 0 → g = 0) ∧ (x ≠ 0 → 0 < g ∧ ∀ d : ℕ, d ∣ g ↔ (d : A) ∣ x) then
    Classical.choose hx
  else 0
end

theorem dvd_iff_dvd_coords {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    (n : ℕ) (x : A) :
    ((n : A) ∣ x) ↔ ((n : ℤ) ∣ b.repr x 0 ∧ (n : ℤ) ∣ b.repr x 1) := by
  constructor
  · rintro ⟨y, rfl⟩
    have hmul : (n : A) * y = (n : ℤ) • y := by simp [zsmul_eq_mul]
    rw [hmul, map_zsmul]
    exact ⟨⟨b.repr y 0, by simp⟩, ⟨b.repr y 1, by simp⟩⟩
  · rintro ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
    refine ⟨q0 • b 0 + q1 • b 1, ?_⟩
    have hmul : (n : A) * (q0 • b 0 + q1 • b 1) = (n : ℤ) • (q0 • b 0 + q1 • b 1) := by
      simp only [zsmul_eq_mul, Int.cast_natCast]
    rw [hmul, smul_add, smul_smul, smul_smul]
    apply b.ext_elem_iff.mpr
    intro i
    rw [map_add, map_zsmul, map_zsmul]
    fin_cases i
    · simp [hq0]
    · simp [hq1]

theorem dvd_iff_dvd_content {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    (n : ℕ) (x : A) :
    ((n : A) ∣ x) ↔ n ∣ Int.gcd (b.repr x 0) (b.repr x 1) := by
  rw [dvd_iff_dvd_coords b n x, Int.ofNat_dvd_left, Int.ofNat_dvd_left]
  change (n ∣ (b.repr x 0).natAbs ∧ n ∣ (b.repr x 1).natAbs) ↔
    n ∣ Nat.gcd (b.repr x 0).natAbs (b.repr x 1).natAbs
  rw [Nat.dvd_gcd_iff]

private theorem gcd_coords_pos_of_ne_zero {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    {x : A} (hx : x ≠ 0) : 0 < Int.gcd (b.repr x 0) (b.repr x 1) := by
  apply Nat.pos_of_ne_zero
  intro h0
  rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h0', h1'⟩
  apply hx
  apply b.ext_elem_iff.mpr
  intro i
  fin_cases i <;> simp [h0', h1']

/-- `ringContent x` equals `Int.gcd (b.repr x 0) (b.repr x 1)` for every `ℤ`-basis `b` of `A`,
establishing basis-independence of coordinate content. -/
theorem ringContent_eq_coord_content {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    (x : A) :
    ringContent x = Int.gcd (b.repr x 0) (b.repr x 1) := by
  classical
  have hex : ∃ g : ℕ, (x = 0 → g = 0) ∧ (x ≠ 0 → 0 < g ∧ ∀ d : ℕ, d ∣ g ↔ (d : A) ∣ x) := by
    refine ⟨Int.gcd (b.repr x 0) (b.repr x 1), ?_, ?_⟩
    · rintro rfl; simp
    · intro hx
      exact ⟨gcd_coords_pos_of_ne_zero b hx, fun d => (dvd_iff_dvd_content b d x).symm⟩
  dsimp only [ringContent]
  simp only [hex, ↓reduceDIte]
  set g := Classical.choose hex
  have hg := Classical.choose_spec hex
  by_cases hx : x = 0
  · subst hx; dsimp [g]; rw [hg.1 rfl]; simp
  · have hpos := (hg.2 hx).1
    have hdvd := (hg.2 hx).2
    apply Nat.dvd_antisymm
    · exact (dvd_iff_dvd_content b g x).mp ((hdvd g).mp dvd_rfl)
    · exact (hdvd (Int.gcd (b.repr x 0) (b.repr x 1))).mpr
        ((dvd_iff_dvd_content b _ x).mpr dvd_rfl)

theorem isPrimitive_iff_coord_primitive {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    (x : A) :
    IsPrimitive x ↔ (⟨b.repr x 0, b.repr x 1⟩ : QuadraticPowerContent.QPair).Primitive := by
  simp only [IsPrimitive, QuadraticPowerContent.QPair.Primitive, QuadraticPowerContent.QPair.content]
  set g := Int.gcd (b.repr x 0) (b.repr x 1)
  have hiff : ∀ p : ℕ, p.Prime → (¬ (p : A) ∣ x ↔ ¬ p ∣ g) := fun p _ => by
    rw [dvd_iff_dvd_content b p x]
  constructor
  · intro hp
    by_cases hx : x = 0
    · subst hx
      exfalso
      exact hp 2 Nat.prime_two (dvd_zero _)
    · have hg_pos : 0 < g := gcd_coords_pos_of_ne_zero b hx
      by_contra hg1
      obtain ⟨p, hp_prime, hpg⟩ :=
        QuadraticPowerContent.exists_prime_dvd (Nat.ne_of_gt hg_pos) hg1
      exact ((hiff p ((isPrime_iff_natPrime p).mp hp_prime)).mp
        (hp p ((isPrime_iff_natPrime p).mp hp_prime))) hpg
  · intro hg1 p hp hdiv
    rw [dvd_iff_dvd_content b p x] at hdiv
    change p ∣ g at hdiv
    rw [hg1] at hdiv
    exact hp.ne_one (Nat.dvd_one.mp hdiv)

theorem isLocallyPrimitive_iff_coord {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    (p : ℕ) (x : A) :
    IsLocallyPrimitive p x ↔ ¬ p ∣ Int.gcd (b.repr x 0) (b.repr x 1) := by
  simp [IsLocallyPrimitive, dvd_iff_dvd_content b p x]

theorem pow_dvd_iff_pow_dvd_ringContent {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    (p k : ℕ) (x : A) :
    (p : A) ^ k ∣ x ↔ p ^ k ∣ ringContent x := by
  rw [← Nat.cast_pow, dvd_iff_dvd_content b (p ^ k) x, ringContent_eq_coord_content b x]

theorem finiteMultiplicity_ring_of_ne_zero {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    {p : ℕ} (hp : p.Prime) {x : A} (hx : x ≠ 0) :
    FiniteMultiplicity (p : A) x := by
  have hg0 : ringContent x ≠ 0 := by
    rw [ringContent_eq_coord_content b x]
    exact Nat.ne_of_gt (gcd_coords_pos_of_ne_zero b hx)
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left hp.prime hg0
  exact ⟨k, fun hdvd => hk ((pow_dvd_iff_pow_dvd_ringContent b p (k + 1) x).mp hdvd)⟩

theorem ringContentVal_eq_natVal {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    {p : ℕ} (hp : p.Prime) {x : A} (hx : x ≠ 0) :
    ringContentVal p x = QuadraticPowerContent.natVal p (ringContent x) := by
  have hfin := finiteMultiplicity_ring_of_ne_zero b hp hx
  have hc_ne : ringContent x ≠ 0 := by
    rw [ringContent_eq_coord_content b x]
    exact Nat.ne_of_gt (gcd_coords_pos_of_ne_zero b hx)
  unfold ringContentVal
  apply le_antisymm
  · rw [← QuadraticPowerContent.pow_dvd_iff_le_natVal hp.two_le hc_ne,
      ← pow_dvd_iff_pow_dvd_ringContent b p _ x]
    exact hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl
  · rw [← hfin.pow_dvd_iff_le_multiplicity, pow_dvd_iff_pow_dvd_ringContent b p _ x]
    exact QuadraticPowerContent.pow_natVal_dvd

theorem ringContentVal_eq_factorization {A : Type*} [CommRing A] (b : Module.Basis (Fin 2) ℤ A)
    {p : ℕ} (hp : p.Prime) {x : A} (hx : x ≠ 0) :
    ringContentVal p x = (ringContent x).factorization p := by
  have hc_ne : ringContent x ≠ 0 := by
    rw [ringContent_eq_coord_content b x]
    exact Nat.ne_of_gt (gcd_coords_pos_of_ne_zero b hx)
  rw [ringContentVal_eq_natVal b hp hx, natVal_eq_factorization hp hc_ne]

/-! ### Quadratic integral bases `QIntBasis A T D` -/

/-- A `ℤ`-basis `(1, θ)` of a commutative ring `A` satisfying `θ^2 = T * θ - D`. -/
structure QIntBasis (A : Type*) [CommRing A] (T D : ℤ) where
  basis : Module.Basis (Fin 2) ℤ A
  basis_zero : basis 0 = 1
  sq_gen : basis 1 ^ 2 = (T : A) * basis 1 - (D : A)

namespace QIntBasis

variable {A : Type*} [CommRing A] {T D : ℤ} (B : QIntBasis A T D)

/-- Coordinate pair `⟨a, b⟩` representing `x = a + b * B.basis 1`. -/
noncomputable def coord (x : A) : QuadraticPowerContent.QPair :=
  ⟨B.basis.repr x 0, B.basis.repr x 1⟩

/-- Ring element `a + b * B.basis 1` attached to coordinate pair `⟨a, b⟩`. -/
noncomputable def ofCoord (α : QuadraticPowerContent.QPair) : A :=
  (α.a : A) + (α.b : A) * B.basis 1

@[simp]
theorem ofCoord_coord (x : A) : B.ofCoord (B.coord x) = x := by
  have hsum := B.basis.sum_repr x
  rw [Fin.sum_univ_two] at hsum
  dsimp [ofCoord, coord]
  rw [zsmul_eq_mul, zsmul_eq_mul, B.basis_zero, mul_one] at hsum
  exact hsum

@[simp]
theorem coord_ofCoord (α : QuadraticPowerContent.QPair) : B.coord (B.ofCoord α) = α := by
  have hsum : α.a • B.basis 0 + α.b • B.basis 1 = B.ofCoord α := by
    simp [ofCoord, B.basis_zero, zsmul_eq_mul]
  have h0 : B.basis.repr (B.ofCoord α) 0 = α.a := by
    rw [← hsum, map_add, map_zsmul, map_zsmul]
    simp
  have h1 : B.basis.repr (B.ofCoord α) 1 = α.b := by
    rw [← hsum, map_add, map_zsmul, map_zsmul]
    simp
  cases α
  simp only [coord, h0, h1]

@[simp]
theorem coord_zero : B.coord 0 = QuadraticPowerContent.QPair.zero := by
  simp [coord, QuadraticPowerContent.QPair.zero]

@[simp]
theorem coord_one : B.coord 1 = QuadraticPowerContent.QPair.one := by
  have h : (1 : A) = B.ofCoord QuadraticPowerContent.QPair.one := by
    simp [ofCoord, QuadraticPowerContent.QPair.one]
  rw [h, B.coord_ofCoord]

theorem ofCoord_injective : Function.Injective B.ofCoord := fun α β h => by
  have := congrArg B.coord h
  simpa using this

theorem coord_injective : Function.Injective B.coord := fun x y h => by
  have := congrArg B.ofCoord h
  simpa using this

theorem coord_eq_zero_iff (x : A) : B.coord x = QuadraticPowerContent.QPair.zero ↔ x = 0 := by
  rw [← B.coord_zero]
  exact B.coord_injective.eq_iff

theorem coord_mul (x y : A) :
    B.coord (x * y) = (B.coord x).mul T D (B.coord y) := by
  apply B.ofCoord_injective
  rw [B.ofCoord_coord]
  have hx := (B.ofCoord_coord x).symm
  have hy := (B.ofCoord_coord y).symm
  nth_rw 1 [hx, hy]
  dsimp [ofCoord, QuadraticPowerContent.QPair.mul, QuadraticPowerContent.compX,
    QuadraticPowerContent.compY, coord]
  have hsq : B.basis 1 * B.basis 1 = (T : A) * B.basis 1 - (D : A) := by
    rw [← sq]; exact B.sq_gen
  calc
    (((B.basis.repr x 0 : A) + (B.basis.repr x 1 : A) * B.basis 1) *
        ((B.basis.repr y 0 : A) + (B.basis.repr y 1 : A) * B.basis 1))
      = (B.basis.repr x 0 * B.basis.repr y 0 : ℤ) +
          (B.basis.repr x 0 * B.basis.repr y 1 + B.basis.repr x 1 * B.basis.repr y 0 : ℤ) * B.basis 1 +
          (B.basis.repr x 1 * B.basis.repr y 1 : ℤ) * (B.basis 1 * B.basis 1) := by
            push_cast; ring
    _ = ((B.basis.repr x 0 * B.basis.repr y 0 - D * B.basis.repr x 1 * B.basis.repr y 1 : ℤ) : A) +
          ((B.basis.repr x 0 * B.basis.repr y 1 + B.basis.repr x 1 * B.basis.repr y 0 +
            T * B.basis.repr x 1 * B.basis.repr y 1 : ℤ) : A) * B.basis 1 := by
            rw [hsq]; push_cast; ring

theorem coord_prod (xs : List A) :
    B.coord xs.prod = QuadraticPowerContent.QPair.prodList T D (xs.map B.coord) := by
  induction xs with
  | nil => simp [QuadraticPowerContent.QPair.prodList]
  | cons x xs ih =>
      simp only [List.prod_cons, List.map_cons, QuadraticPowerContent.QPair.prodList, B.coord_mul, ih]

theorem coord_content (x : A) :
    (B.coord x).content = ringContent x := by
  rw [ringContent_eq_coord_content B.basis x]
  rfl

theorem norm_eq_qNorm (x : A) :
    Algebra.norm ℤ x = (B.coord x).norm T D := by
  rw [Algebra.norm_eq_matrix_det B.basis x, Matrix.det_fin_two]
  have hmul00 : Algebra.leftMulMatrix B.basis x 0 0 = B.basis.repr x 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, B.basis_zero, mul_one]
  have hmul10 : Algebra.leftMulMatrix B.basis x 1 0 = B.basis.repr x 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, B.basis_zero, mul_one]
  have hx1 : x * B.basis 1 =
      B.ofCoord ⟨-D * B.basis.repr x 1, B.basis.repr x 0 + T * B.basis.repr x 1⟩ := by
    have hx := (B.ofCoord_coord x).symm
    nth_rw 1 [hx]
    dsimp [ofCoord, coord]
    have hsq : B.basis 1 * B.basis 1 = (T : A) * B.basis 1 - (D : A) := by
      rw [← sq]; exact B.sq_gen
    calc
      (((B.basis.repr x 0 : A) + (B.basis.repr x 1 : A) * B.basis 1) * B.basis 1)
        = (B.basis.repr x 0 : A) * B.basis 1 + (B.basis.repr x 1 : A) * (B.basis 1 * B.basis 1) := by
          ring
      _ = ((-D * B.basis.repr x 1 : ℤ) : A) +
            ((B.basis.repr x 0 + T * B.basis.repr x 1 : ℤ) : A) * B.basis 1 := by
          rw [hsq]; push_cast; ring
  have hc1 := B.coord_ofCoord ⟨-D * B.basis.repr x 1, B.basis.repr x 0 + T * B.basis.repr x 1⟩
  have hmul01 : Algebra.leftMulMatrix B.basis x 0 1 = -D * B.basis.repr x 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx1]
    exact congrArg QuadraticPowerContent.QPair.a hc1
  have hmul11 : Algebra.leftMulMatrix B.basis x 1 1 = B.basis.repr x 0 + T * B.basis.repr x 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx1]
    exact congrArg QuadraticPowerContent.QPair.b hc1
  rw [hmul00, hmul10, hmul01, hmul11]
  dsimp [QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm, coord]
  ring

theorem trace_one (B : QIntBasis A T D) : Algebra.trace ℤ A 1 = 2 := by
  have h := Algebra.trace_algebraMap_of_basis B.basis 1
  simpa using h

theorem trace_gen : Algebra.trace ℤ A (B.basis 1) = T := by
  rw [Algebra.trace_eq_matrix_trace B.basis (B.basis 1)]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have h10 : Algebra.leftMulMatrix B.basis (B.basis 1) 0 0 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, B.basis_zero, mul_one]
    simp
  have h11 : Algebra.leftMulMatrix B.basis (B.basis 1) 1 1 = T := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, ← sq, B.sq_gen]
    have hx : (T : A) * B.basis 1 - (D : A) = (-D : ℤ) • B.basis 0 + T • B.basis 1 := by
      rw [B.basis_zero, zsmul_eq_mul, zsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hx, map_add, map_zsmul, map_zsmul]
    simp
  rw [h10, h11]
  ring

theorem trace_gen_sq : Algebra.trace ℤ A (B.basis 1 * B.basis 1) = T ^ 2 - 2 * D := by
  have hsq : B.basis 1 * B.basis 1 = T • B.basis 1 - D • (1 : A) := by
    rw [← sq, B.sq_gen, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  rw [hsq, map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, B.trace_gen, B.trace_one]
  ring

theorem discr_eq_disc : Algebra.discr ℤ B.basis = QuadraticPowerContent.disc T D := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, B.basis_zero,
    one_mul, mul_one, B.trace_one, B.trace_gen, B.trace_gen_sq]
  dsimp [QuadraticPowerContent.disc]
  ring

end QIntBasis

/-! ### Existence of `QIntBasis (𝓞 K) T D` and Maximality for Quadratic Number Fields (`DEF-03`) -/

section QuadraticField

variable {K : Type*} [Field K] [NumberField K] {T D : ℤ}

private theorem gcd_one_coeffs_of_one_eq {u v : ℤ} {x0 x1 : 𝓞 K}
    (h1 : (1 : 𝓞 K) = u • x0 + v • x1) :
    Int.gcd u v = 1 := by
  have hdvd1 : ((Int.gcd u v : ℕ) : ℤ) ∣ 1 := by
    have hgu : ((Int.gcd u v : ℕ) : ℤ) ∣ u := Int.gcd_dvd_left u v
    have hgv : ((Int.gcd u v : ℕ) : ℤ) ∣ v := Int.gcd_dvd_right u v
    rcases hgu with ⟨u', hu'⟩
    rcases hgv with ⟨v', hv'⟩
    let d : ℤ := Int.gcd u v
    let y : 𝓞 K := u' • x0 + v' • x1
    have hdy : d • y = (1 : 𝓞 K) := by
      dsimp [y]
      rw [smul_add, smul_smul, smul_smul, ← hu', ← hv', ← h1]
    have hd_ne : (d : K) ≠ 0 := by
      intro hd0
      have hK : (d : K) * (y : K) = 1 := by
        have h' := congrArg (algebraMap (𝓞 K) K) hdy
        simpa [zsmul_eq_mul] using h'
      rw [hd0, zero_mul] at hK
      exact zero_ne_one hK
    have hy_eq : (y : K) = algebraMap ℚ K ((d : ℚ)⁻¹) := by
      have hK : (d : K) * (y : K) = 1 := by
        have h' := congrArg (algebraMap (𝓞 K) K) hdy
        simpa [zsmul_eq_mul] using h'
      have hyinv : (y : K) = (d : K)⁻¹ := eq_inv_of_mul_eq_one_right hK
      rw [hyinv]
      simp [map_inv₀, map_intCast]
    have hint_q : IsIntegral ℤ ((d : ℚ)⁻¹) := by
      rw [← isIntegral_algebraMap_iff (A := ℚ) (B := K) (R := ℤ)]
      rw [← hy_eq]
      exact NumberField.RingOfIntegers.isIntegral_coe y
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
    have hdz : d * z = 1 := by
      apply (Int.cast_injective (α := ℚ))
      have hd0 : (d : ℚ) ≠ 0 := by
        intro hq
        apply hd_ne
        exact_mod_cast hq
      calc
        ((d * z : ℤ) : ℚ) = (d : ℚ) * (algebraMap ℤ ℚ z) := by push_cast; rfl
        _ = (d : ℚ) * (d : ℚ)⁻¹ := by rw [hz]
        _ = 1 := mul_inv_cancel₀ hd0
        _ = ((1 : ℤ) : ℚ) := by simp
    exact ⟨z, hdz.symm⟩
  have hnat : Int.gcd u v ∣ 1 := Int.ofNat_dvd.mp hdvd1
  exact Nat.dvd_one.mp hnat

private def unimodularFin2Equiv (u v r s : ℤ) (hdet : u * s - v * r = 1) :
    (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun f := ![s * f 0 - r * f 1, -v * f 0 + u * f 1]
  invFun g := ![u * g 0 + r * g 1, v * g 0 + s * g 1]
  map_add' f₁ f₂ := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c f := by
    ext i; fin_cases i <;> simp <;> ring
  left_inv f := by
    ext i; fin_cases i
    · dsimp; linear_combination f 0 * hdet
    · dsimp; linear_combination f 1 * hdet
  right_inv g := by
    ext i; fin_cases i
    · dsimp; linear_combination g 0 * hdet
    · dsimp; linear_combination g 1 * hdet

/-- Every quadratic number field `[NumberField K]` with `Module.finrank ℚ K = 2` admits a
`ℤ`-basis `(1, ω)` of `𝓞 K` with explicit integral multiplication table `ω^2 = T * ω - D`. -/
theorem exists_qIntBasis_ringOfIntegers (hdeg : Module.finrank ℚ K = 2) :
    ∃ T D : ℤ, Nonempty (QIntBasis (𝓞 K) T D) := by
  let bK := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis bK, NumberField.RingOfIntegers.rank, hdeg]
  let idxEquiv := (Fintype.equivFinOfCardEq hcard).symm
  let b₀ : Module.Basis (Fin 2) ℤ (𝓞 K) := bK.reindex idxEquiv.symm
  have h1 := (b₀.sum_repr 1).symm
  rw [Fin.sum_univ_two] at h1
  set u := b₀.repr 1 0
  set v := b₀.repr 1 1
  have hgcd : Int.gcd u v = 1 := gcd_one_coeffs_of_one_eq h1
  have hbez := Int.gcd_eq_gcd_ab u v
  rw [hgcd] at hbez
  set r := -Int.gcdB u v
  set s := Int.gcdA u v
  have hdet : u * s - v * r = 1 := by
    dsimp [r, s]
    linear_combination -hbez
  let e : (𝓞 K) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    b₀.equivFun.trans (unimodularFin2Equiv u v r s hdet)
  let b : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.ofEquivFun e
  have hb0 : b 0 = 1 := by
    have hsingle : (Pi.single (0 : Fin 2) (1 : ℤ)) = ![1, 0] := by
      ext i; fin_cases i <;> simp
    calc
      b 0 = e.symm (Pi.single 0 1) := by simp [b]
      _ = b₀.equivFun.symm ((unimodularFin2Equiv u v r s hdet).symm ![1, 0]) := by
          rw [hsingle]; rfl
      _ = b₀.equivFun.symm ![u, v] := by
          congr 1; ext i; fin_cases i <;> simp [unimodularFin2Equiv]
      _ = u • b₀ 0 + v • b₀ 1 := by
          rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]; rfl
      _ = 1 := h1.symm
  let T : ℤ := b.repr (b 1 ^ 2) 1
  let D : ℤ := -(b.repr (b 1 ^ 2) 0)
  have hsq : b 1 ^ 2 = (T : 𝓞 K) * b 1 - (D : 𝓞 K) := by
    have hs := (b.sum_repr (b 1 ^ 2)).symm
    rw [Fin.sum_univ_two, hb0] at hs
    rw [hs, zsmul_eq_mul, zsmul_eq_mul, mul_one]
    push_cast [D, T]
    ring
  exact ⟨T, D, ⟨⟨b, hb0, hsq⟩⟩⟩

theorem ringOfIntegers_discr_eq (B : QIntBasis (𝓞 K) T D) :
    NumberField.discr K = QuadraticPowerContent.disc T D := by
  rw [← NumberField.discr_eq_discr K B.basis, B.discr_eq_disc]

theorem ringOfIntegers_nonSquareDisc (B : QIntBasis (𝓞 K) T D) :
    QuadraticPowerContent.NonSquareDisc T D := by
  rintro ⟨s, hs⟩
  let ω := B.basis 1
  have hfac : ((2 : 𝓞 K) * ω - (T : 𝓞 K) - (s : 𝓞 K)) *
      ((2 : 𝓞 K) * ω - (T : 𝓞 K) + (s : 𝓞 K)) = 0 := by
    have h4 : (4 : 𝓞 K) * ω ^ 2 = (4 : 𝓞 K) * ((T : 𝓞 K) * ω - (D : 𝓞 K)) := by
      rw [B.sq_gen]
    have hΔ : (T : 𝓞 K) ^ 2 - (4 : 𝓞 K) * (D : 𝓞 K) = (s : 𝓞 K) ^ 2 := by
      dsimp [QuadraticPowerContent.disc] at hs
      exact_mod_cast (show T ^ 2 - 4 * D = s ^ 2 from hs.symm)
    linear_combination h4 + hΔ
  rcases mul_eq_zero.mp hfac with hl | hr
  · have hcoef := congrArg (fun x => B.basis.repr x 1) hl
    have h1 : B.basis.repr ((2 : 𝓞 K) * ω - (T : 𝓞 K) - (s : 𝓞 K)) 1 = 2 := by
      have heq : (2 : 𝓞 K) * ω - (T : 𝓞 K) - (s : 𝓞 K) =
          (-(T + s)) • B.basis 0 + (2 : ℤ) • B.basis 1 := by
        rw [B.basis_zero, zsmul_eq_mul, zsmul_eq_mul, mul_one]
        push_cast; ring
      rw [heq, map_add, map_zsmul, map_zsmul]
      simp
    rw [h1, map_zero] at hcoef
    norm_num at hcoef
  · have hcoef := congrArg (fun x => B.basis.repr x 1) hr
    have h1 : B.basis.repr ((2 : 𝓞 K) * ω - (T : 𝓞 K) + (s : 𝓞 K)) 1 = 2 := by
      have heq : (2 : 𝓞 K) * ω - (T : 𝓞 K) + (s : 𝓞 K) =
          (-T + s) • B.basis 0 + (2 : ℤ) • B.basis 1 := by
        rw [B.basis_zero, zsmul_eq_mul, zsmul_eq_mul, mul_one]
        push_cast; ring
      rw [heq, map_add, map_zsmul, map_zsmul]
      simp
    rw [h1, map_zero] at hcoef
    norm_num at hcoef

/-- **DEF-03 (Maximal Quadratic Order Equivalence)**: Any integral basis `B : QIntBasis (𝓞 K) T D`
automatically satisfies the coordinate maximal-order condition `QuadraticPowerContent.MaximalOrder T D`
at every rational prime `p` (including `p = 2`). -/
theorem ringOfIntegers_maximalOrder (B : QIntBasis (𝓞 K) T D) :
    QuadraticPowerContent.MaximalOrder T D := by
  rw [maximalOrder_iff_isFundamentalDiscr, Int.isFundamentalDiscr_def]
  refine ⟨?_, ?_, ?_⟩
  · -- Δ % 4 = 0 ∨ Δ % 4 = 1
    dsimp [QuadraticPowerContent.disc]
    have hsq : T ^ 2 % 4 = 0 ∨ T ^ 2 % 4 = 1 := by
      let q := T / 2
      have hT : T % 2 = 0 ∨ T % 2 = 1 := by omega
      rcases hT with h0 | h1
      · have ht : T = 2 * q := by omega
        have : T ^ 2 = 4 * q ^ 2 := by rw [ht]; ring
        left; omega
      · have ht : T = 2 * q + 1 := by omega
        have : T ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [ht]; ring
        right; omega
    rcases hsq with h0 | h1 <;> omega
  · -- p = 2 maximality
    intro x hx
    have hT2 : (2 : ℤ) ∣ T ^ 2 := by
      have heq : T ^ 2 = 4 * x + 4 * D := by
        rw [← hx]; dsimp [QuadraticPowerContent.disc]; ring
      rw [heq]
      exact ⟨2 * x + 2 * D, by ring⟩
    have hT : (2 : ℤ) ∣ T := (isPrime_iff_natPrime 2).mpr Nat.prime_two |>.dvd_pow_int hT2
    rcases hT with ⟨t, ht⟩
    have hx_eq : x = t ^ 2 - D := by
      have hΔ : T ^ 2 - 4 * D = 4 * x := hx
      have h4 : 4 * (t ^ 2 - D) = 4 * x := by
        calc
          4 * (t ^ 2 - D) = (2 * t) ^ 2 - 4 * D := by ring
          _ = T ^ 2 - 4 * D := by rw [← ht]
          _ = 4 * x := hΔ
      omega
    have hω : ((B.basis 1 : 𝓞 K) : K) ^ 2 =
        2 * (t : K) * (B.basis 1 : K) - (D : K) := by
      have h' := congrArg (algebraMap (𝓞 K) K) B.sq_gen
      have h'' : ((B.basis 1 : 𝓞 K) : K) ^ 2 = (T : K) * (B.basis 1 : K) - (D : K) := by
        simpa using h'
      have htK : (T : K) = 2 * (t : K) := by exact_mod_cast ht
      rw [htK] at h''
      exact h''
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      have hxk : t ^ 2 - D = 4 * k := by rw [← hx_eq, hk]
      let η : K := ((B.basis 1 : K) - (t : K)) / 2
      have hη_sq : η ^ 2 = (k : K) := by
        have h4k : (t : K) ^ 2 - (D : K) = 4 * (k : K) := by exact_mod_cast hxk
        have hsub : ((B.basis 1 : K) - (t : K)) ^ 2 = 4 * (k : K) := by
          linear_combination hω + h4k
        dsimp [η]
        rw [div_pow, hsub]
        norm_num
      have hint : IsIntegral ℤ η := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C k,
          Polynomial.monic_X_pow_sub_C k (by decide : 2 ≠ 0), ?_⟩
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        simpa [sub_eq_zero] using hη_sq
      let y : 𝓞 K := ⟨η, hint⟩
      have h2y_mul : (2 : 𝓞 K) * y = B.basis 1 - (t : 𝓞 K) * B.basis 0 := by
        apply NumberField.RingOfIntegers.ext
        have hyK : (y : K) = η := rfl
        have h0K : ((B.basis 0 : 𝓞 K) : K) = 1 := by simp [B.basis_zero]
        simp only [map_mul, map_sub, map_intCast, map_ofNat, hyK, h0K, mul_one]
        dsimp [η]
        ring
      have h2y : (2 : ℤ) • y = B.basis 1 - t • B.basis 0 := by
        simpa [zsmul_eq_mul] using h2y_mul
      have hcoef := congrArg (fun z => B.basis.repr z 1) h2y
      rw [map_zsmul, map_sub, map_zsmul] at hcoef
      simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, Fin.isValue,
        ↓reduceIte, mul_zero, sub_zero] at hcoef
      omega
    · intro hmod
      let k : ℤ := x / 4
      have hxk : t ^ 2 - D = 4 * k + 1 := by rw [← hx_eq]; omega
      let η : K := ((B.basis 1 : K) - (t : K) + 1) / 2
      have hη_sq : η ^ 2 - η = (k : K) := by
        have h4k : (t : K) ^ 2 - (D : K) = 4 * (k : K) + 1 := by exact_mod_cast hxk
        have hsub : ((B.basis 1 : K) - (t : K)) ^ 2 = 4 * (k : K) + 1 := by
          linear_combination hω + h4k
        dsimp [η]
        field_simp
        linear_combination hsub
      have hint : IsIntegral ℤ η := by
        refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C k), ?_, ?_⟩
        · apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
          rw [Polynomial.degree_X_pow]
          refine (Polynomial.degree_add_le _ _).trans_lt ?_
          rw [Polynomial.degree_X]
          exact max_lt (by decide) (Polynomial.degree_C_le.trans_lt (by decide))
        · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
            Polynomial.eval₂_X, Polynomial.eval₂_C]
          simpa [sub_eq_zero] using (by linear_combination hη_sq : η ^ 2 - (η + (k : K)) = 0)
      let y : 𝓞 K := ⟨η, hint⟩
      have h2y_mul : (2 : 𝓞 K) * y = B.basis 1 - ((t - 1 : ℤ) : 𝓞 K) * B.basis 0 := by
        apply NumberField.RingOfIntegers.ext
        have hyK : (y : K) = η := rfl
        have h0K : ((B.basis 0 : 𝓞 K) : K) = 1 := by simp [B.basis_zero]
        simp only [map_mul, map_sub, map_intCast, map_ofNat, hyK, h0K, mul_one]
        dsimp [η]
        push_cast
        ring
      have h2y : (2 : ℤ) • y = B.basis 1 - (t - 1) • B.basis 0 := by
        simpa [zsmul_eq_mul] using h2y_mul
      have hcoef := congrArg (fun z => B.basis.repr z 1) h2y
      rw [map_zsmul, map_sub, map_zsmul] at hcoef
      simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, Fin.isValue,
        ↓reduceIte, mul_zero, sub_zero] at hcoef
      omega
  · -- odd p maximality
    intro p hp hp_odd ⟨k, hk⟩
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hp_odd
    have hω : ((B.basis 1 : 𝓞 K) : K) ^ 2 = (T : K) * (B.basis 1 : K) - (D : K) := by
      have h' := congrArg (algebraMap (𝓞 K) K) B.sq_gen
      simpa using h'
    let η : K := (2 * (B.basis 1 : K) - (T : K)) / (p : K)
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hη_sq : η ^ 2 = (k : K) := by
      have hk' : (T : K) ^ 2 - 4 * (D : K) = (p : K) ^ 2 * (k : K) := by
        exact_mod_cast (show T ^ 2 - 4 * D = (p : ℤ) ^ 2 * k by
          rw [← hk]; rfl)
      have hlin : (2 * (B.basis 1 : K) - (T : K)) ^ 2 = (p : K) ^ 2 * (k : K) := by
        linear_combination 4 * hω + hk'
      dsimp [η]
      rw [div_pow, hlin, mul_div_cancel_left₀ _ (pow_ne_zero 2 hpK)]
    have hint : IsIntegral ℤ η := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C k,
        Polynomial.monic_X_pow_sub_C k (by decide : 2 ≠ 0), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simpa [sub_eq_zero] using hη_sq
    let y : 𝓞 K := ⟨η, hint⟩
    have hpy_mul : ((p : ℤ) : 𝓞 K) * y = (2 : 𝓞 K) * B.basis 1 - (T : 𝓞 K) * B.basis 0 := by
      apply NumberField.RingOfIntegers.ext
      have hyK : (y : K) = η := rfl
      have h0K : ((B.basis 0 : 𝓞 K) : K) = 1 := by simp [B.basis_zero]
      simp only [map_mul, map_sub, map_intCast, map_ofNat, hyK, h0K, mul_one]
      dsimp [η]
      field_simp
      push_cast
      ring
    have hpy : (p : ℤ) • y = (2 : ℤ) • B.basis 1 - T • B.basis 0 := by
      simpa [zsmul_eq_mul] using hpy_mul
    have hcoef := congrArg (fun z => B.basis.repr z 1) hpy
    rw [map_zsmul, map_sub, map_zsmul, map_zsmul] at hcoef
    simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, Fin.isValue,
      ↓reduceIte, mul_one, mul_zero, sub_zero] at hcoef
    have hp2 : (p : ℤ) ∣ 2 := ⟨B.basis.repr y 1, hcoef.symm⟩
    exact hp_ne2 (Nat.Prime.eq_two_or_odd hp |>.resolve_right (fun _ => by
      have hn : p ∣ 2 := Int.ofNat_dvd.mp hp2
      have hle := Nat.le_of_dvd (by decide) hn
      have h2 := hp.two_le
      omega))

theorem ringOfIntegers_isFundamentalDiscr (hdeg : Module.finrank ℚ K = 2) :
    Int.IsFundamentalDiscr (NumberField.discr K) := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  rw [ringOfIntegers_discr_eq B]
  exact (maximalOrder_iff_isFundamentalDiscr T D).mp (ringOfIntegers_maximalOrder B)

/-! ### Arbitrary Quadratic Orders `O_f = ℤ + f 𝓞 K` and Conductor Ideal -/

/-- The quadratic order `O_f = ℤ + f * 𝓞 K` of conductor `f : ℕ` inside `𝓞 K`. -/
def quadraticOrder (K : Type*) [Field K] [NumberField K] (f : ℕ) : Subring (𝓞 K) where
  carrier := { x : 𝓞 K | ∃ (a : ℤ) (y : 𝓞 K), x = (a : 𝓞 K) + (f : 𝓞 K) * y }
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨ax, yx, rfl⟩ ⟨ay, yy, rfl⟩
    refine ⟨ax + ay, yx + yy, ?_⟩
    push_cast; ring
  neg_mem' := by
    rintro x ⟨ax, yx, rfl⟩
    refine ⟨-ax, -yx, ?_⟩
    push_cast; ring
  mul_mem' := by
    rintro x y ⟨ax, yx, rfl⟩ ⟨ay, yy, rfl⟩
    refine ⟨ax * ay, (ax : 𝓞 K) * yy + (ay : 𝓞 K) * yx + (f : 𝓞 K) * yx * yy, ?_⟩
    push_cast; ring

theorem mem_quadraticOrder_iff_def (K : Type*) [Field K] [NumberField K] (f : ℕ) (x : 𝓞 K) :
    x ∈ quadraticOrder K f ↔ ∃ (a : ℤ) (y : 𝓞 K), x = (a : 𝓞 K) + (f : 𝓞 K) * y :=
  Iff.rfl

theorem quadraticOrder_one (K : Type*) [Field K] [NumberField K] :
    quadraticOrder K 1 = ⊤ := by
  ext x
  simp only [Subring.mem_top, iff_true, mem_quadraticOrder_iff_def]
  exact ⟨0, x, by simp⟩

theorem mem_quadraticOrder_iff (B : QIntBasis (𝓞 K) T D) (f : ℕ) (x : 𝓞 K) :
    x ∈ quadraticOrder K f ↔ (f : ℤ) ∣ B.basis.repr x 1 := by
  constructor
  · rintro ⟨a, y, rfl⟩
    have hx : (a : 𝓞 K) + (f : 𝓞 K) * y =
        (a + (f : ℤ) * B.basis.repr y 0) • B.basis 0 +
          ((f : ℤ) * B.basis.repr y 1) • B.basis 1 := by
      have hy := (B.ofCoord_coord y).symm
      dsimp [QIntBasis.ofCoord, QIntBasis.coord] at hy
      nth_rw 1 [hy]
      rw [B.basis_zero, zsmul_eq_mul, zsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hx, map_add, map_zsmul, map_zsmul]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self_apply, Fin.isValue, ↓reduceIte, mul_zero, zero_add,
      Fin.reduceEq, mul_one]
    exact ⟨B.basis.repr y 1, rfl⟩
  · rintro ⟨q, hq⟩
    refine ⟨B.basis.repr x 0, q • B.basis 1, ?_⟩
    have hx := (B.ofCoord_coord x).symm
    dsimp [QIntBasis.ofCoord, QIntBasis.coord] at hx
    rw [hq] at hx
    rw [zsmul_eq_mul]
    push_cast at hx ⊢
    calc
      x = (B.basis.repr x 0 : 𝓞 K) + ((f : 𝓞 K) * (q : 𝓞 K)) * B.basis 1 := hx
      _ = (B.basis.repr x 0 : 𝓞 K) + (f : 𝓞 K) * ((q : 𝓞 K) * B.basis 1) := by ring

private noncomputable def orderFin2Equiv (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) :
    quadraticOrder K f ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![B.basis.repr x.1 0, B.basis.repr x.1 1 / (f : ℤ)]
  invFun g :=
    ⟨(g 0 : 𝓞 K) + ((f : ℤ) * g 1 : 𝓞 K) * B.basis 1,
      ⟨g 0, g 1 • B.basis 1, by rw [zsmul_eq_mul]; push_cast; ring⟩⟩
  map_add' x y := by
    have hx : (f : ℤ) ∣ B.basis.repr x.1 1 := (mem_quadraticOrder_iff B f x.1).mp x.2
    ext i; fin_cases i
    · simp
    · simp only [AddMemClass.coe_add, map_add, Finsupp.coe_add, Pi.add_apply]
      rw [Int.add_ediv_of_dvd_left hx]
      rfl
  map_smul' c x := by
    have hx : (f : ℤ) ∣ B.basis.repr x.1 1 := (mem_quadraticOrder_iff B f x.1).mp x.2
    rcases hx with ⟨q, hq⟩
    have hf_ne : (f : ℤ) ≠ 0 := by omega
    have hsmul : ((c • x : quadraticOrder K f) : 𝓞 K) = c • (x : 𝓞 K) := by
      simp [zsmul_eq_mul]
    ext i; fin_cases i
    · change B.basis.repr ((c • x : quadraticOrder K f) : 𝓞 K) 0 = c * B.basis.repr x.1 0
      rw [hsmul, map_zsmul]
      rfl
    · change B.basis.repr ((c • x : quadraticOrder K f) : 𝓞 K) 1 / (f : ℤ) =
        c * (B.basis.repr x.1 1 / (f : ℤ))
      rw [hsmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq,
        ← mul_assoc, mul_comm c (f : ℤ), mul_assoc (f : ℤ) c q,
        Int.mul_ediv_cancel_left _ hf_ne, Int.mul_ediv_cancel_left _ hf_ne]
  left_inv x := by
    apply Subtype.ext
    have hx : (f : ℤ) ∣ B.basis.repr x.1 1 := (mem_quadraticOrder_iff B f x.1).mp x.2
    have hmul : (f : ℤ) * (B.basis.repr x.1 1 / (f : ℤ)) = B.basis.repr x.1 1 :=
      Int.mul_ediv_cancel' hx
    dsimp
    rw [show ((f : ℤ) * ((B.basis.repr x.1 1 / (f : ℤ) : ℤ)) : 𝓞 K) = (B.basis.repr x.1 1 : 𝓞 K)
      from by exact_mod_cast hmul]
    exact B.ofCoord_coord x.1
  right_inv g := by
    have hf_ne : (f : ℤ) ≠ 0 := by omega
    let el : 𝓞 K := (g 0 : 𝓞 K) + ((f : ℤ) * g 1 : 𝓞 K) * B.basis 1
    have hc : el = B.ofCoord ⟨g 0, (f : ℤ) * g 1⟩ := by
      simp [el, QIntBasis.ofCoord]
    have hc' := B.coord_ofCoord ⟨g 0, (f : ℤ) * g 1⟩
    rw [← hc] at hc'
    have h0 : B.basis.repr el 0 = g 0 := congrArg QuadraticPowerContent.QPair.a hc'
    have h1 : B.basis.repr el 1 = (f : ℤ) * g 1 := congrArg QuadraticPowerContent.QPair.b hc'
    ext i; fin_cases i
    · change B.basis.repr el 0 = g 0
      exact h0
    · change B.basis.repr el 1 / (f : ℤ) = g 1
      rw [h1, Int.mul_ediv_cancel_left _ hf_ne]

/-- Canonical `ℤ`-basis `(1, f * B.basis 1)` for `quadraticOrder K f`, inducing parameters
`((f : ℤ) * T, (f : ℤ)^2 * D)`. -/
noncomputable def QIntBasis.orderBasis (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) :
    QIntBasis (quadraticOrder K f) ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) :=
  let b := Module.Basis.ofEquivFun (orderFin2Equiv B hf)
  { basis := b
    basis_zero := by
      apply Subtype.ext
      have hsingle : (Pi.single (0 : Fin 2) (1 : ℤ)) = ![1, 0] := by
        ext i; fin_cases i <;> simp
      simp [b, Module.Basis.coe_ofEquivFun, hsingle, orderFin2Equiv]
    sq_gen := by
      apply Subtype.ext
      have hsingle : (Pi.single (1 : Fin 2) (1 : ℤ)) = ![0, 1] := by
        ext i; fin_cases i <;> simp
      have hb1 : ((b 1 : quadraticOrder K f) : 𝓞 K) = (f : 𝓞 K) * B.basis 1 := by
        simp [b, Module.Basis.coe_ofEquivFun, hsingle, orderFin2Equiv]
      have hBsq : B.basis 1 * B.basis 1 = (T : 𝓞 K) * B.basis 1 - (D : 𝓞 K) := by
        rw [← sq]; exact B.sq_gen
      push_cast [sq, hb1]
      calc
        ((f : 𝓞 K) * B.basis 1) * ((f : 𝓞 K) * B.basis 1)
          = ((f : 𝓞 K) * (f : 𝓞 K)) * (B.basis 1 * B.basis 1) := by ring
        _ = ((f : 𝓞 K) * (f : 𝓞 K)) * ((T : 𝓞 K) * B.basis 1 - (D : 𝓞 K)) := by rw [hBsq]
        _ = (f : 𝓞 K) * (T : 𝓞 K) * ((f : 𝓞 K) * B.basis 1) - (f : 𝓞 K) * (f : 𝓞 K) * (D : 𝓞 K) := by ring }

theorem QIntBasis.orderBasis_apply_one (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) :
    (((B.orderBasis hf).basis 1 : quadraticOrder K f) : 𝓞 K) = (f : 𝓞 K) * B.basis 1 := by
  have hsingle : (Pi.single (1 : Fin 2) (1 : ℤ)) = ![0, 1] := by
    ext i; fin_cases i <;> simp
  simp [QIntBasis.orderBasis, Module.Basis.coe_ofEquivFun, hsingle, orderFin2Equiv]

theorem QIntBasis.orderBasis_coord_coe (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f)
    (x : quadraticOrder K f) :
    B.coord (x : 𝓞 K) =
      ⟨(B.orderBasis hf).basis.repr x 0, (f : ℤ) * (B.orderBasis hf).basis.repr x 1⟩ := by
  have h1 : B.basis.repr x.1 1 = (f : ℤ) * (B.basis.repr x.1 1 / (f : ℤ)) :=
    (Int.mul_ediv_cancel' ((mem_quadraticOrder_iff B f x.1).mp x.2)).symm
  dsimp [QIntBasis.coord, QIntBasis.orderBasis, orderFin2Equiv]
  congr 1

theorem quadraticOrder_norm_eq (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f)
    (x : quadraticOrder K f) :
    Algebra.norm ℤ x = Algebra.norm ℤ (x : 𝓞 K) := by
  rw [(B.orderBasis hf).norm_eq_qNorm x, B.norm_eq_qNorm (x : 𝓞 K)]
  have hc := B.orderBasis_coord_coe hf x
  dsimp [QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm] at *
  rw [hc]
  dsimp [QIntBasis.coord]
  ring

theorem quadraticOrder_discr_eq (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) :
    Algebra.discr ℤ (B.orderBasis hf).basis = (f : ℤ) ^ 2 * NumberField.discr K := by
  rw [(B.orderBasis hf).discr_eq_disc, ringOfIntegers_discr_eq B]
  dsimp [QuadraticPowerContent.disc]
  ring

/-- The conductor ideal `{x : 𝓞 K | x * 𝓞 K ⊆ O_f}` inside `𝓞 K`. -/
def conductorIdeal (K : Type*) [Field K] [NumberField K] (f : ℕ) : Ideal (𝓞 K) where
  carrier := { x : 𝓞 K | ∀ y : 𝓞 K, x * y ∈ quadraticOrder K f }
  zero_mem' := fun y => by simp
  add_mem' := fun hx hy y => by
    rw [add_mul]
    exact (quadraticOrder K f).add_mem (hx y) (hy y)
  smul_mem' := fun c x hx y => by
    rw [smul_eq_mul]
    have heq : c * x * y = x * (c * y) := by ring
    rw [heq]
    exact hx (c * y)

theorem conductorIdeal_eq_span (hdeg : Module.finrank ℚ K = 2) (f : ℕ) :
    conductorIdeal K f = Ideal.span {(f : 𝓞 K)} := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  ext x
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hx
    have h1mem : x ∈ quadraticOrder K f := by simpa using hx 1
    have hmem1 : (f : ℤ) ∣ B.basis.repr x 1 := (mem_quadraticOrder_iff B f x).mp h1mem
    have hxω : x * B.basis 1 ∈ quadraticOrder K f := hx (B.basis 1)
    have hmemω : (f : ℤ) ∣ B.basis.repr (x * B.basis 1) 1 :=
      (mem_quadraticOrder_iff B f (x * B.basis 1)).mp hxω
    have hmul_coord : B.basis.repr (x * B.basis 1) 1 = B.basis.repr x 0 + T * B.basis.repr x 1 := by
      have hc := B.coord_mul x (B.basis 1)
      have hb1 : B.coord (B.basis 1) = ⟨0, 1⟩ := by
        have h : B.basis 1 = B.ofCoord ⟨0, 1⟩ := by simp [QIntBasis.ofCoord]
        rw [h, B.coord_ofCoord]
      have hsub := congrArg QuadraticPowerContent.QPair.b hc
      rw [hb1] at hsub
      simpa [QIntBasis.coord, QuadraticPowerContent.QPair.mul, QuadraticPowerContent.compY] using hsub
    rw [hmul_coord] at hmemω
    have hmem0 : (f : ℤ) ∣ B.basis.repr x 0 := by
      have : B.basis.repr x 0 = (B.basis.repr x 0 + T * B.basis.repr x 1) - T * B.basis.repr x 1 := by
        ring
      rw [this]
      exact Int.dvd_sub hmemω (Int.dvd_mul_of_dvd_right hmem1)
    rcases hmem0 with ⟨q0, hq0⟩
    rcases hmem1 with ⟨q1, hq1⟩
    refine ⟨q0 • B.basis 0 + q1 • B.basis 1, ?_⟩
    have hx_eq := (B.ofCoord_coord x).symm
    dsimp [QIntBasis.ofCoord, QIntBasis.coord] at hx_eq
    rw [B.basis_zero, zsmul_eq_mul, zsmul_eq_mul, mul_one]
    rw [hx_eq]
    push_cast [hq0, hq1]
    ring
  · rintro ⟨q, rfl⟩ y
    refine ⟨0, q * y, ?_⟩
    simp [mul_assoc]

/-- Any two `ℤ`-bases `(1, θ')` and `(1, f * ω)` of `quadraticOrder K f` differ by a unimodular
shift `θ' = n + ε * f * ω` with `n : ℤ` and `ε ∈ {1, -1}` (matching `LEM-PO03`). -/
theorem order_basis_transition (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f)
    {T' D' : ℤ} (B' : QIntBasis (quadraticOrder K f) T' D') :
    ∃ (n ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ((B'.basis 1 : quadraticOrder K f) : 𝓞 K) =
        (n : 𝓞 K) + (ε * (f : ℤ) : 𝓞 K) * B.basis 1 := by
  let Bstd := B.orderBasis hf
  let n : ℤ := Bstd.basis.repr (B'.basis 1) 0
  let ε : ℤ := Bstd.basis.repr (B'.basis 1) 1
  have hB1 : B'.basis 1 = n • Bstd.basis 0 + ε • Bstd.basis 1 := by
    have hsum := (Bstd.basis.sum_repr (B'.basis 1)).symm
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  have hBstd1 : Bstd.basis 1 =
      (B'.basis.repr (Bstd.basis 1) 0) • B'.basis 0 +
      (B'.basis.repr (Bstd.basis 1) 1) • B'.basis 1 := by
    have hsum := (B'.basis.sum_repr (Bstd.basis 1)).symm
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  set m := B'.basis.repr (Bstd.basis 1) 0
  set η := B'.basis.repr (Bstd.basis 1) 1
  have hcomp : Bstd.basis 1 =
      (m + η * n) • Bstd.basis 0 + (η * ε) • Bstd.basis 1 := by
    nth_rw 1 [hBstd1, B'.basis_zero, ← Bstd.basis_zero, hB1]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc]
    congr 1
    rw [add_smul]
  have hcoef := congrArg (fun z => Bstd.basis.repr z 1) hcomp
  rw [map_add, map_zsmul, map_zsmul] at hcoef
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self_apply, Fin.isValue, ↓reduceIte, mul_zero, zero_add,
    Fin.reduceEq, mul_one] at hcoef
  have hunit : ε = 1 ∨ ε = -1 := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨η, by
    rw [mul_comm]; exact hcoef.symm⟩)
  refine ⟨n, ε, hunit, ?_⟩
  simp only [zsmul_eq_mul, Bstd.basis_zero] at hB1
  have hcoe := congrArg Subtype.val hB1
  dsimp [Bstd] at hcoe
  rw [B.orderBasis_apply_one hf] at hcoe
  push_cast at hcoe ⊢
  rw [hcoe]
  ring

end QuadraticField

end QuadraticPowerContentAbstract
