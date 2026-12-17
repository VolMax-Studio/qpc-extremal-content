import QuadraticPowerContentAbstract.DedekindContent
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# S1-D Bridge 4: Order Localization, Tensor Product Equivalence, and `DEF-02` / `LEM-PO02`

Establishes the localized-order equivalence at every rational prime `p`:
* `tensorLocOrderEquiv`: `ℤ_(p) ⊗[ℤ] quadraticOrder K f ≃ₐ[ℤ_(p)] locOrder K p f` (`DEF-02`).
* `locOrder_eq_add_pow_locMaxOrder`: `R_(p) = ℤ_(p) + p^{v_p(f)} O_{K,(p)}`.
* `pow_dvd_iff_locOrder_pow_dvd` & `ringContentVal_eq_maxOrder_of_not_dvd` (`LEM-PO02`).
* `isUnit_toLocOrder_of_not_dvd_norm`: unit-norm elements become units in `R_(p)` (`LEM-PO05`).
-/

namespace QuadraticPowerContentAbstract

open scoped NumberField TensorProduct

section IntLocalization

instance intSpanPrime_isPrime (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (prime_int_ideal_isMaximal (Fact.out : p.Prime)).isPrime

/-- Localization of `ℤ` at the prime ideal `(p)`. -/
abbrev IntLoc (p : ℕ) [Fact p.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

-- Ensure `SMul ℤ (IntLoc p)` and `Module ℤ (IntLoc p)` used by `⊗[ℤ]` and `IsScalarTower` match `Algebra ℤ (IntLoc p)` definitionally.
scoped instance (priority := 2000) intLocSMul (p : ℕ) [Fact p.Prime] :
    SMul ℤ (IntLoc p) :=
  (inferInstance : Algebra ℤ (IntLoc p)).toSMul

scoped instance (priority := 2000) intLocIntModule (p : ℕ) [Fact p.Prime] :
    Module ℤ (IntLoc p) :=
  (inferInstance : Algebra ℤ (IntLoc p)).toModule

private theorem primeCompl_ne_zero {p : ℕ} [Fact p.Prime]
    (s : (Ideal.span {(p : ℤ)}).primeCompl) : (s : ℤ) ≠ 0 := by
  intro hs0
  apply s.2
  rw [hs0]
  exact (Ideal.span {(p : ℤ)}).zero_mem

private theorem not_dvd_of_mem_primeCompl {p : ℕ} [Fact p.Prime]
    (s : (Ideal.span {(p : ℤ)}).primeCompl) : ¬ ((p : ℤ) ∣ (s : ℤ)) := by
  intro hdvd
  apply s.2
  exact Ideal.mem_span_singleton.mpr hdvd

private def mkPrimeCompl {p : ℕ} [Fact p.Prime] {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    (Ideal.span {(p : ℤ)}).primeCompl :=
  ⟨u, fun hmem => hu (Ideal.mem_span_singleton.mp hmem)⟩

/-- Canonical embedding `ℤ_(p) →+* K` into any characteristic-zero field `K`. -/
noncomputable def intLocToField (K : Type*) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime] :
    IntLoc p →+* K :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (S := IntLoc p)
    (g := Int.castRingHom K) (fun s => by
      have hs0 : (s : ℤ) ≠ 0 := primeCompl_ne_zero s
      exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hs0))

noncomputable scoped instance intLocAlgebraField (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] : Algebra (IntLoc p) K :=
  (intLocToField K p).toAlgebra

scoped instance intLocIsScalarTower (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] : IsScalarTower ℤ (IntLoc p) K :=
  IsScalarTower.of_algebraMap_eq fun z => by
    change (z : K) = intLocToField K p (algebraMap ℤ (IntLoc p) z)
    symm
    exact IsLocalization.lift_eq (M := (Ideal.span {(p : ℤ)}).primeCompl) (S := IntLoc p)
      (g := Int.castRingHom K) _ z

private theorem intLoc_algebraMap_mul_mk {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] (a : ℤ) (s : (Ideal.span {(p : ℤ)}).primeCompl) :
    (s : K) * algebraMap (IntLoc p) K (Localization.mk a s) = (a : K) := by
  have hloc : algebraMap ℤ (IntLoc p) s * Localization.mk a s = algebraMap ℤ (IntLoc p) a := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_spec']
  have h' := congrArg (algebraMap (IntLoc p) K) hloc
  simpa [map_mul, ← IsScalarTower.algebraMap_apply] using h'

private theorem intLoc_algebraMap_injective (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] : Function.Injective (algebraMap (IntLoc p) K) := by
  intro x y hxy
  induction x using Localization.induction_on with
  | H x =>
    induction y using Localization.induction_on with
    | H y =>
      rcases x with ⟨a, s⟩
      rcases y with ⟨b, t⟩
      have ha := intLoc_algebraMap_mul_mk (K := K) (p := p) a s
      have hb := intLoc_algebraMap_mul_mk (K := K) (p := p) b t
      have hK : (a : K) * (t : K) = (b : K) * (s : K) := by
        calc
          (a : K) * (t : K) =
              ((s : K) * algebraMap (IntLoc p) K (Localization.mk a s)) * (t : K) := by rw [ha]
          _ = ((t : K) * algebraMap (IntLoc p) K (Localization.mk b t)) * (s : K) := by
              rw [hxy]; ring
          _ = (b : K) * (s : K) := by rw [hb]
      have hZ : a * (t : ℤ) = b * (s : ℤ) := by exact_mod_cast hK
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq]
      rw [IsLocalization.eq_iff_exists (M := (Ideal.span {(p : ℤ)}).primeCompl) (S := IntLoc p)]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      linarith

end IntLocalization

section LocalizedOrders

variable (K : Type*) [Field K] [NumberField K]

/-- The localized maximal order `O_{K,(p)} ⊆ K`. -/
def locMaxOrder (p : ℕ) [Fact p.Prime] : Subalgebra (IntLoc p) K where
  carrier := { x : K | ∃ (y : 𝓞 K) (s : (Ideal.span {(p : ℤ)}).primeCompl),
    (s : K) * x = (y : K) }
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, s₁, hx₁⟩ ⟨y₂, s₂, hx₂⟩
    refine ⟨(s₂ : ℤ) • y₁ + (s₁ : ℤ) • y₂, s₁ * s₂, ?_⟩
    push_cast [zsmul_eq_mul]
    calc
      ((s₁ : K) * (s₂ : K)) * (x₁ + x₂)
        = (s₂ : K) * ((s₁ : K) * x₁) + (s₁ : K) * ((s₂ : K) * x₂) := by ring
      _ = (s₂ : K) * (y₁ : K) + (s₁ : K) * (y₂ : K) := by rw [hx₁, hx₂]
  mul_mem' := by
    rintro x₁ x₂ ⟨y₁, s₁, hx₁⟩ ⟨y₂, s₂, hx₂⟩
    refine ⟨y₁ * y₂, s₁ * s₂, ?_⟩
    push_cast
    calc
      ((s₁ : K) * (s₂ : K)) * (x₁ * x₂)
        = ((s₁ : K) * x₁) * ((s₂ : K) * x₂) := by ring
      _ = (y₁ : K) * (y₂ : K) := by rw [hx₁, hx₂]
  algebraMap_mem' := by
    intro a
    induction a using Localization.induction_on with
    | H x =>
      rcases x with ⟨n, s⟩
      refine ⟨(n : 𝓞 K), s, ?_⟩
      simpa using intLoc_algebraMap_mul_mk (K := K) (p := p) n s

/-- The localized order `R_(p) ⊆ K` attached to `quadraticOrder K f = ℤ + f 𝓞 K`. -/
def locOrder (p : ℕ) [Fact p.Prime] (f : ℕ) : Subalgebra (IntLoc p) K where
  carrier := { x : K | ∃ (y : quadraticOrder K f) (s : (Ideal.span {(p : ℤ)}).primeCompl),
    (s : K) * x = ((y : 𝓞 K) : K) }
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, s₁, hx₁⟩ ⟨y₂, s₂, hx₂⟩
    refine ⟨(s₂ : ℤ) • y₁ + (s₁ : ℤ) • y₂, s₁ * s₂, ?_⟩
    have hcoe : ((((s₂ : ℤ) • y₁ + (s₁ : ℤ) • y₂ : quadraticOrder K f) : 𝓞 K) : K) =
        (s₂ : K) * ((y₁ : 𝓞 K) : K) + (s₁ : K) * ((y₂ : 𝓞 K) : K) := by
      simp only [AddMemClass.coe_add, zsmul_eq_mul, MulMemClass.coe_mul]
      push_cast
      rfl
    rw [hcoe]
    push_cast
    calc
      ((s₁ : K) * (s₂ : K)) * (x₁ + x₂)
        = (s₂ : K) * ((s₁ : K) * x₁) + (s₁ : K) * ((s₂ : K) * x₂) := by ring
      _ = (s₂ : K) * ((y₁ : 𝓞 K) : K) + (s₁ : K) * ((y₂ : 𝓞 K) : K) := by rw [hx₁, hx₂]
  mul_mem' := by
    rintro x₁ x₂ ⟨y₁, s₁, hx₁⟩ ⟨y₂, s₂, hx₂⟩
    refine ⟨y₁ * y₂, s₁ * s₂, ?_⟩
    push_cast
    calc
      ((s₁ : K) * (s₂ : K)) * (x₁ * x₂)
        = ((s₁ : K) * x₁) * ((s₂ : K) * x₂) := by ring
      _ = ((y₁ : 𝓞 K) : K) * ((y₂ : 𝓞 K) : K) := by rw [hx₁, hx₂]
  algebraMap_mem' := by
    intro a
    induction a using Localization.induction_on with
    | H x =>
      rcases x with ⟨n, s⟩
      refine ⟨(n : quadraticOrder K f), s, ?_⟩
      have hcoe : (((n : quadraticOrder K f) : 𝓞 K) : K) = (n : K) := by simp
      rw [hcoe]
      exact intLoc_algebraMap_mul_mk (K := K) (p := p) n s

theorem locOrder_le_locMaxOrder (p : ℕ) [Fact p.Prime] (f : ℕ) :
    locOrder K p f ≤ locMaxOrder K p := by
  rintro x ⟨y, s, hxy⟩
  exact ⟨y.1, s, hxy⟩

/-- Canonical `ℤ`-algebra homomorphism `quadraticOrder K f →ₐ[ℤ] locOrder K p f`. -/
def toLocOrder (p : ℕ) [Fact p.Prime] (f : ℕ) :
    quadraticOrder K f →ₐ[ℤ] locOrder K p f where
  toFun y := ⟨((y : 𝓞 K) : K), ⟨y, 1, by simp⟩⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' z := by
    ext
    change ((z : 𝓞 K) : K) = algebraMap ℤ K z
    simp

/-- Canonical `ℤ`-algebra homomorphism `𝓞 K →ₐ[ℤ] locMaxOrder K p`. -/
def toLocMaxOrder (p : ℕ) [Fact p.Prime] :
    𝓞 K →ₐ[ℤ] locMaxOrder K p where
  toFun y := ⟨(y : K), ⟨y, 1, by simp⟩⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' z := by
    ext
    change (z : K) = algebraMap ℤ K z
    simp

private theorem toLocOrder_coe (p : ℕ) [Fact p.Prime] (f : ℕ) (y : quadraticOrder K f) :
    ((toLocOrder K p f y : locOrder K p f) : K) = ((y : 𝓞 K) : K) :=
  rfl

private theorem toLocMaxOrder_coe (p : ℕ) [Fact p.Prime] (y : 𝓞 K) :
    ((toLocMaxOrder K p y : locMaxOrder K p) : K) = (y : K) :=
  rfl

private theorem toLocOrder_injective (p : ℕ) [Fact p.Prime] (f : ℕ) :
    Function.Injective (toLocOrder K p f) := by
  intro y₁ y₂ h
  apply Subtype.ext
  apply NumberField.RingOfIntegers.ext
  exact congrArg (fun z : locOrder K p f => (z : K)) h

private theorem toLocMaxOrder_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (toLocMaxOrder K p) := by
  intro y₁ y₂ h
  apply NumberField.RingOfIntegers.ext
  exact congrArg (fun z : locMaxOrder K p => (z : K)) h

theorem toLocOrder_isLocalizedModule (p : ℕ) [Fact p.Prime] (f : ℕ) :
    IsLocalizedModule (Ideal.span {(p : ℤ)}).primeCompl (toLocOrder K p f).toLinearMap where
  map_units s := by
    have hu : IsUnit (algebraMap ℤ (IntLoc p) s) :=
      IsLocalization.map_units (IntLoc p) s
    rcases hu with ⟨u, hu⟩
    rw [Module.End.isUnit_iff]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply Subtype.ext
      have hK := congrArg (fun z : locOrder K p f => (z : K)) hxy
      have hsx : ((algebraMap ℤ (Module.End ℤ (locOrder K p f)) s x : locOrder K p f) : K) =
          (s : K) * (x : K) := by
        simp [zsmul_eq_mul]
      have hsy : ((algebraMap ℤ (Module.End ℤ (locOrder K p f)) s y : locOrder K p f) : K) =
          (s : K) * (y : K) := by
        simp [zsmul_eq_mul]
      rw [hsx, hsy] at hK
      have hs0 : (s : K) ≠ 0 := by exact_mod_cast primeCompl_ne_zero s
      exact mul_left_cancel₀ hs0 hK
    · intro y
      let uinv : IntLoc p := ((u⁻¹ : (IntLoc p)ˣ) : IntLoc p)
      refine ⟨uinv • y, ?_⟩
      apply Subtype.ext
      have hs_lhs : ((algebraMap ℤ (Module.End ℤ (locOrder K p f)) s (uinv • y) :
          locOrder K p f) : K) = (s : K) * (algebraMap (IntLoc p) K uinv * (y : K)) := by
        simp [Algebra.smul_def]
      have huK : (s : K) * algebraMap (IntLoc p) K uinv = 1 := by
        have hs' : (s : K) = algebraMap (IntLoc p) K (u : IntLoc p) := by
          rw [hu, ← IsScalarTower.algebraMap_apply]
          simp
        rw [hs', ← map_mul]
        simp [uinv]
      rw [hs_lhs, ← mul_assoc, huK, one_mul]
  surj x := by
    rcases x.2 with ⟨y, s, hxy⟩
    refine ⟨⟨y, s⟩, ?_⟩
    apply Subtype.ext
    simpa [Submonoid.smul_def, zsmul_eq_mul, toLocOrder_coe] using hxy
  exists_of_eq h := ⟨1, by rw [one_smul, one_smul, toLocOrder_injective K p f h]⟩

theorem toLocMaxOrder_isLocalizedModule (p : ℕ) [Fact p.Prime] :
    IsLocalizedModule (Ideal.span {(p : ℤ)}).primeCompl (toLocMaxOrder K p).toLinearMap where
  map_units s := by
    have hu : IsUnit (algebraMap ℤ (IntLoc p) s) :=
      IsLocalization.map_units (IntLoc p) s
    rcases hu with ⟨u, hu⟩
    rw [Module.End.isUnit_iff]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply Subtype.ext
      have hK := congrArg (fun z : locMaxOrder K p => (z : K)) hxy
      have hsx : ((algebraMap ℤ (Module.End ℤ (locMaxOrder K p)) s x : locMaxOrder K p) : K) =
          (s : K) * (x : K) := by
        simp [zsmul_eq_mul]
      have hsy : ((algebraMap ℤ (Module.End ℤ (locMaxOrder K p)) s y : locMaxOrder K p) : K) =
          (s : K) * (y : K) := by
        simp [zsmul_eq_mul]
      rw [hsx, hsy] at hK
      have hs0 : (s : K) ≠ 0 := by exact_mod_cast primeCompl_ne_zero s
      exact mul_left_cancel₀ hs0 hK
    · intro y
      let uinv : IntLoc p := ((u⁻¹ : (IntLoc p)ˣ) : IntLoc p)
      refine ⟨uinv • y, ?_⟩
      apply Subtype.ext
      have hs_lhs : ((algebraMap ℤ (Module.End ℤ (locMaxOrder K p)) s (uinv • y) :
          locMaxOrder K p) : K) = (s : K) * (algebraMap (IntLoc p) K uinv * (y : K)) := by
        simp [Algebra.smul_def]
      have huK : (s : K) * algebraMap (IntLoc p) K uinv = 1 := by
        have hs' : (s : K) = algebraMap (IntLoc p) K (u : IntLoc p) := by
          rw [hu, ← IsScalarTower.algebraMap_apply]
          simp
        rw [hs', ← map_mul]
        simp [uinv]
      rw [hs_lhs, ← mul_assoc, huK, one_mul]
  surj x := by
    rcases x.2 with ⟨y, s, hxy⟩
    refine ⟨⟨y, s⟩, ?_⟩
    apply Subtype.ext
    simpa [Submonoid.smul_def, zsmul_eq_mul, toLocMaxOrder_coe] using hxy
  exists_of_eq h := ⟨1, by rw [one_smul, one_smul, toLocMaxOrder_injective K p h]⟩

/-- **DEF-02 (`ℤ_(p) ⊗[ℤ] R ≃ₐ[ℤ_(p)] R_(p)`)**: Canonical `ℤ_(p)`-algebra isomorphism
between the base change `ℤ_(p) ⊗[ℤ] quadraticOrder K f` and `locOrder K p f`. -/
noncomputable def tensorLocOrderEquiv (p : ℕ) [Fact p.Prime] (f : ℕ) :
    TensorProduct ℤ (IntLoc p) (quadraticOrder K f) ≃ₐ[IntLoc p] locOrder K p f :=
  letI := toLocOrder_isLocalizedModule K p f
  let hb : IsBaseChange (IntLoc p) (toLocOrder K p f).toLinearMap :=
    IsLocalizedModule.isBaseChange (Ideal.span {(p : ℤ)}).primeCompl (IntLoc p)
      (toLocOrder K p f).toLinearMap
  AlgEquiv.ofLinearEquiv hb.equiv
    (by
      rw [Algebra.TensorProduct.one_def, hb.equiv_tmul, one_smul]
      exact (toLocOrder K p f).map_one)
    (fun x y => by
      induction x using TensorProduct.inductionOn with
      | tmul s₁ m₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul s₂ m₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, hb.equiv_tmul, hb.equiv_tmul, hb.equiv_tmul]
          change ((s₁ * s₂) • (toLocOrder K p f) (m₁ * m₂)) =
            (s₁ • (toLocOrder K p f) m₁) * (s₂ • (toLocOrder K p f) m₂)
          rw [map_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
        | add y₁ y₂ hy₁ hy₂ =>
          rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂])

/-- Canonical `ℤ_(p)`-algebra isomorphism `ℤ_(p) ⊗[ℤ] 𝓞 K ≃ₐ[ℤ_(p)] locMaxOrder K p`. -/
noncomputable def tensorLocMaxOrderEquiv (p : ℕ) [Fact p.Prime] :
    TensorProduct ℤ (IntLoc p) (𝓞 K) ≃ₐ[IntLoc p] locMaxOrder K p :=
  letI := toLocMaxOrder_isLocalizedModule K p
  let hb : IsBaseChange (IntLoc p) (toLocMaxOrder K p).toLinearMap :=
    IsLocalizedModule.isBaseChange (Ideal.span {(p : ℤ)}).primeCompl (IntLoc p)
      (toLocMaxOrder K p).toLinearMap
  AlgEquiv.ofLinearEquiv hb.equiv
    (by
      rw [Algebra.TensorProduct.one_def, hb.equiv_tmul, one_smul]
      exact (toLocMaxOrder K p).map_one)
    (fun x y => by
      induction x using TensorProduct.inductionOn with
      | tmul s₁ m₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul s₂ m₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, hb.equiv_tmul, hb.equiv_tmul, hb.equiv_tmul]
          change ((s₁ * s₂) • (toLocMaxOrder K p) (m₁ * m₂)) =
            (s₁ • (toLocMaxOrder K p) m₁) * (s₂ • (toLocMaxOrder K p) m₂)
          rw [map_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
        | add y₁ y₂ hy₁ hy₂ =>
          rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂])

theorem tensorLocOrderEquiv_apply_one_tmul (p : ℕ) [Fact p.Prime] (f : ℕ)
    (x : quadraticOrder K f) :
    tensorLocOrderEquiv K p f (1 ⊗ₜ[ℤ] x) = toLocOrder K p f x := by
  let := toLocOrder_isLocalizedModule K p f
  have h : (tensorLocOrderEquiv K p f) (1 ⊗ₜ[ℤ] x) =
      (1 : IntLoc p) • (toLocOrder K p f).toLinearMap x :=
    (IsLocalizedModule.isBaseChange (Ideal.span {(p : ℤ)}).primeCompl (IntLoc p)
      (toLocOrder K p f).toLinearMap).equiv_tmul 1 x
  simpa using h

/-- **DEF-02 Conductor Decomposition**: `R_(p) = ℤ_(p) + p^{v_p(f)} O_{K,(p)}` for all `f ≥ 1`. -/
theorem locOrder_eq_add_pow_locMaxOrder (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) :
    ∀ x : K, x ∈ locOrder K p f ↔
      ∃ (a : IntLoc p) (y : locMaxOrder K p),
        x = algebraMap (IntLoc p) K a + (p : K) ^ (f.factorization p) * (y : K) := by
  have hp : p.Prime := Fact.out
  have hf0 : f ≠ 0 := Nat.ne_of_gt hf
  set h : ℕ := f.factorization p
  set u : ℕ := f / p ^ h
  have hu_mul : u * p ^ h = f := Nat.div_mul_cancel (Nat.ordProj_dvd f p)
  have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hf0
  have hu_ndvd_z : ¬ ((p : ℤ) ∣ (u : ℤ)) := fun hz => hu_ndvd (Int.ofNat_dvd.mp hz)
  let su : (Ideal.span {(p : ℤ)}).primeCompl := mkPrimeCompl hu_ndvd_z
  intro x
  constructor
  · rintro ⟨y₀, s, hsxy⟩
    rcases (mem_quadraticOrder_iff_def K f y₀.1).mp y₀.2 with ⟨a₀, z₀, hy₀⟩
    have hs0 : (s : K) ≠ 0 := by exact_mod_cast primeCompl_ne_zero s
    refine ⟨Localization.mk a₀ s, ⟨((u : ℤ) • z₀ : 𝓞 K) / (s : K), ?_⟩, ?_⟩
    · refine ⟨(u : ℤ) • z₀, s, ?_⟩
      simp [mul_div_cancel₀ _ hs0]
    · have ha_loc := intLoc_algebraMap_mul_mk (K := K) (p := p) a₀ s
      have hyK : ((y₀ : 𝓞 K) : K) = (a₀ : K) + (p : K) ^ h * ((u : K) * (z₀ : K)) := by
        have h' := congrArg (algebraMap (𝓞 K) K) hy₀
        have hfK : (f : K) = (p : K) ^ h * (u : K) := by
          exact_mod_cast hu_mul.symm.trans (Nat.mul_comm u (p ^ h))
        simpa [hfK, mul_assoc] using h'
      have hdiv_cancel : (s : K) * ((((u : ℤ) • z₀ : 𝓞 K) : K) / (s : K)) = (u : K) * (z₀ : K) := by
        rw [mul_div_cancel₀ _ hs0]
        simp [zsmul_eq_mul]
      apply mul_left_cancel₀ hs0
      calc
        (s : K) * x = ((y₀ : 𝓞 K) : K) := hsxy
        _ = (a₀ : K) + (p : K) ^ h * ((u : K) * (z₀ : K)) := hyK
        _ = (s : K) * algebraMap (IntLoc p) K (Localization.mk a₀ s) +
              (p : K) ^ h * ((s : K) * ((((u : ℤ) • z₀ : 𝓞 K) : K) / (s : K))) := by
              rw [ha_loc, hdiv_cancel]
        _ = (s : K) * (algebraMap (IntLoc p) K (Localization.mk a₀ s) +
              (p : K) ^ h * ((((u : ℤ) • z₀ : 𝓞 K) : K) / (s : K))) := by ring
  · rintro ⟨a, y, rfl⟩
    induction a using Localization.induction_on with
    | H a =>
      rcases a with ⟨a₀, s₁⟩
      rcases y.2 with ⟨z₀, s₂, hyz⟩
      have ha_loc := intLoc_algebraMap_mul_mk (K := K) (p := p) a₀ s₁
      let m : 𝓞 K := (((s₂ : ℤ) * (u : ℤ) * a₀ : ℤ) : 𝓞 K) + (f : 𝓞 K) * ((s₁ : ℤ) • z₀)
      have hm_mem : m ∈ quadraticOrder K f :=
        ⟨(s₂ : ℤ) * (u : ℤ) * a₀, (s₁ : ℤ) • z₀, rfl⟩
      refine ⟨⟨m, hm_mem⟩, s₁ * s₂ * su, ?_⟩
      have hfK : (f : K) = (p : K) ^ h * (u : K) := by
        exact_mod_cast hu_mul.symm.trans (Nat.mul_comm u (p ^ h))
      have hmK : (m : K) = (s₂ : K) * (u : K) * (a₀ : K) + (p : K) ^ h * (u : K) * ((s₁ : K) * (z₀ : K)) := by
        dsimp [m]
        simp only [map_add, map_mul, map_intCast, map_natCast, zsmul_eq_mul, hfK,
          Int.cast_mul, Int.cast_natCast]
      rw [hmK]
      simp only [Submonoid.coe_mul, Int.cast_mul, su, mkPrimeCompl, Int.cast_natCast]
      calc
        ((s₁ : K) * (s₂ : K) * (u : K)) *
            (algebraMap (IntLoc p) K (Localization.mk a₀ s₁) + (p : K) ^ h * (y : K))
          = (s₂ : K) * (u : K) * ((s₁ : K) * algebraMap (IntLoc p) K (Localization.mk a₀ s₁)) +
              (p : K) ^ h * (u : K) * ((s₁ : K) * ((s₂ : K) * (y : K))) := by ring
        _ = (s₂ : K) * (u : K) * (a₀ : K) + (p : K) ^ h * (u : K) * ((s₁ : K) * (z₀ : K)) := by
              rw [ha_loc, hyz]

theorem locOrder_eq_pow_factorization (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) :
    locOrder K p f = locOrder K p (p ^ f.factorization p) := by
  have hp : p.Prime := Fact.out
  have hpow_pos : 1 ≤ p ^ f.factorization p := Nat.one_le_pow _ _ hp.pos
  have hfac : (p ^ f.factorization p).factorization p = f.factorization p := by
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, hp.factorization_self,
      smul_eq_mul, mul_one]
  ext x
  rw [locOrder_eq_add_pow_locMaxOrder K p hf, locOrder_eq_add_pow_locMaxOrder K p hpow_pos, hfac]

theorem locOrder_eq_locMaxOrder_of_not_dvd (p : ℕ) [Fact p.Prime] {f : ℕ}
    (hf : 1 ≤ f) (hpf : ¬ p ∣ f) :
    locOrder K p f = locMaxOrder K p := by
  have h0 : f.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpf
  apply le_antisymm
  · exact locOrder_le_locMaxOrder K p f
  · intro x hx
    exact (locOrder_eq_add_pow_locMaxOrder K p hf x).mpr
      ⟨0, ⟨x, hx⟩, by rw [h0, pow_zero, one_mul, map_zero, zero_add]⟩

/-- Equivalence `ℤ_(p) ⊗[ℤ] quadraticOrder K f ≃ₐ[ℤ_(p)] locMaxOrder K p` when `p ∤ f`. -/
noncomputable def tensorLocOrderEquivMax (p : ℕ) [Fact p.Prime] {f : ℕ}
    (hf : 1 ≤ f) (hpf : ¬ p ∣ f) :
    TensorProduct ℤ (IntLoc p) (quadraticOrder K f) ≃ₐ[IntLoc p] locMaxOrder K p :=
  (tensorLocOrderEquiv K p f).trans
    (Subalgebra.equivOfEq (locOrder K p f) (locMaxOrder K p)
      (locOrder_eq_locMaxOrder_of_not_dvd K p hf hpf))

/-- **LEM-PO02 (Part 1, `R_(p)` form)**: Divisibility by `p^r` in `quadraticOrder K f` is
equivalent to divisibility by `p^r` in the localization `locOrder K p f`. -/
theorem pow_dvd_iff_locOrder_pow_dvd (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (x : quadraticOrder K f) (r : ℕ) :
    (p : quadraticOrder K f) ^ r ∣ x ↔ (p : locOrder K p f) ^ r ∣ toLocOrder K p f x := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨toLocOrder K p f q, ?_⟩
    have h' := congrArg (toLocOrder K p f) hq
    simpa [map_mul, map_pow, map_natCast] using h'
  · rintro ⟨z, hz⟩
    rcases z.2 with ⟨y, s, hsy⟩
    have hK : (s : K) * ((x : 𝓞 K) : K) = (p : K) ^ r * ((y : 𝓞 K) : K) := by
      have h' := congrArg (fun w : locOrder K p f => (w : K)) hz
      change ((x : 𝓞 K) : K) = (p : K) ^ r * (z : K) at h'
      calc
        (s : K) * ((x : 𝓞 K) : K) = (s : K) * ((p : K) ^ r * (z : K)) := by rw [h']
        _ = (p : K) ^ r * ((s : K) * (z : K)) := by ring
        _ = (p : K) ^ r * ((y : 𝓞 K) : K) := by rw [hsy]
    have hO : (s : ℤ) • x = ((p : ℤ) ^ r) • y := by
      apply Subtype.ext
      apply NumberField.RingOfIntegers.ext
      simpa [zsmul_eq_mul] using hK
    obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
    let B' := B.orderBasis hf
    have hcop_nat : Nat.Coprime (p ^ r) (s : ℤ).natAbs := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left r
      intro hdvd
      exact not_dvd_of_mem_primeCompl s (Int.ofNat_dvd_left.mpr hdvd)
    have hcop_int : IsCoprime ((p : ℤ) ^ r) (s : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
    have hdvd_coords : ∀ i : Fin 2, ((p ^ r : ℕ) : ℤ) ∣ B'.basis.repr x i := by
      intro i
      have hrepr := congrArg (fun w => B'.basis.repr w i) hO
      rw [map_zsmul, map_zsmul] at hrepr
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
      have hdiv_prod : (p : ℤ) ^ r ∣ (s : ℤ) * B'.basis.repr x i :=
        ⟨B'.basis.repr y i, hrepr⟩
      simpa using hcop_int.dvd_of_dvd_mul_left hdiv_prod
    have hnat : ((p ^ r : ℕ) : quadraticOrder K f) ∣ x :=
      (dvd_iff_dvd_coords B'.basis (p ^ r) x).mpr ⟨hdvd_coords 0, hdvd_coords 1⟩
    simpa [Nat.cast_pow] using hnat

/-- **LEM-PO02 (Part 1, `ℤ_(p) ⊗[ℤ] R` form)**: Divisibility by `p^r` in `quadraticOrder K f`
is equivalent to divisibility by `p^r` in `ℤ_(p) ⊗[ℤ] quadraticOrder K f`. -/
theorem pow_dvd_iff_tensor_pow_dvd (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (x : quadraticOrder K f) (r : ℕ) :
    (p : quadraticOrder K f) ^ r ∣ x ↔
      (p : TensorProduct ℤ (IntLoc p) (quadraticOrder K f)) ^ r ∣ (1 ⊗ₜ[ℤ] x) := by
  rw [pow_dvd_iff_locOrder_pow_dvd K hdeg p hf x r]
  let e := tensorLocOrderEquiv K p f
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    apply e.injective
    rw [map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply,
      tensorLocOrderEquiv_apply_one_tmul]
    exact hz
  · rintro ⟨w, hw⟩
    refine ⟨e w, ?_⟩
    have h' := congrArg e hw
    rw [tensorLocOrderEquiv_apply_one_tmul, map_mul, map_pow, map_natCast] at h'
    exact h'

/-- Divisibility by `p^r` in `𝓞 K` is equivalent to divisibility by `p^r` in `locMaxOrder K p`. -/
theorem pow_dvd_iff_locMaxOrder_pow_dvd (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) [Fact p.Prime] (x : 𝓞 K) (r : ℕ) :
    (p : 𝓞 K) ^ r ∣ x ↔ (p : locMaxOrder K p) ^ r ∣ toLocMaxOrder K p x := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨toLocMaxOrder K p q, ?_⟩
    have h' := congrArg (toLocMaxOrder K p) hq
    simpa [map_mul, map_pow, map_natCast] using h'
  · rintro ⟨z, hz⟩
    rcases z.2 with ⟨y, s, hsy⟩
    have hK : (s : K) * (x : K) = (p : K) ^ r * (y : K) := by
      have h' := congrArg (fun w : locMaxOrder K p => (w : K)) hz
      change (x : K) = (p : K) ^ r * (z : K) at h'
      calc
        (s : K) * (x : K) = (s : K) * ((p : K) ^ r * (z : K)) := by rw [h']
        _ = (p : K) ^ r * ((s : K) * (z : K)) := by ring
        _ = (p : K) ^ r * (y : K) := by rw [hsy]
    have hO : (s : ℤ) • x = ((p : ℤ) ^ r) • y := by
      apply NumberField.RingOfIntegers.ext
      simpa [zsmul_eq_mul] using hK
    obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
    have hcop_nat : Nat.Coprime (p ^ r) (s : ℤ).natAbs := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left r
      intro hdvd
      exact not_dvd_of_mem_primeCompl s (Int.ofNat_dvd_left.mpr hdvd)
    have hcop_int : IsCoprime ((p : ℤ) ^ r) (s : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
    have hdvd_coords : ∀ i : Fin 2, ((p ^ r : ℕ) : ℤ) ∣ B.basis.repr x i := by
      intro i
      have hrepr := congrArg (fun w => B.basis.repr w i) hO
      rw [map_zsmul, map_zsmul] at hrepr
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
      have hdiv_prod : (p : ℤ) ^ r ∣ (s : ℤ) * B.basis.repr x i :=
        ⟨B.basis.repr y i, hrepr⟩
      simpa using hcop_int.dvd_of_dvd_mul_left hdiv_prod
    have hnat : ((p ^ r : ℕ) : 𝓞 K) ∣ x :=
      (dvd_iff_dvd_coords B.basis (p ^ r) x).mpr ⟨hdvd_coords 0, hdvd_coords 1⟩
    simpa [Nat.cast_pow] using hnat

/-- **LEM-PO02 (Part 2)**: For any prime `p ∤ f`, the local content valuation in `quadraticOrder K f`
equals the ambient local content valuation in `𝓞 K`. -/
theorem ringContentVal_eq_maxOrder_of_not_dvd (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (hpf : ¬ p ∣ f)
    (x : quadraticOrder K f) (hx : x ≠ 0) :
    ringContentVal p x = ringContentVal p (x : 𝓞 K) := by
  have hp : p.Prime := Fact.out
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  have hfinR := finiteMultiplicity_ring_of_ne_zero (B.orderBasis hf).basis hp hx
  have hxO : (x : 𝓞 K) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hfinO := finiteMultiplicity_ring_of_ne_zero B.basis hp hxO
  have heq_sub : locOrder K p f = locMaxOrder K p := locOrder_eq_locMaxOrder_of_not_dvd K p hf hpf
  have hdvd_iff : ∀ r : ℕ, (p : quadraticOrder K f) ^ r ∣ x ↔ (p : 𝓞 K) ^ r ∣ (x : 𝓞 K) := by
    intro r
    rw [pow_dvd_iff_locOrder_pow_dvd K hdeg p hf x r,
      pow_dvd_iff_locMaxOrder_pow_dvd K hdeg p (x : 𝓞 K) r]
    constructor
    · rintro ⟨z, hz⟩
      have hz' : z.1 ∈ locMaxOrder K p := by
        rw [← heq_sub]
        exact z.2
      refine ⟨⟨z.1, hz'⟩, ?_⟩
      apply Subtype.ext
      exact congrArg (fun w : locOrder K p f => (w : K)) hz
    · rintro ⟨w, hw⟩
      have hw' : w.1 ∈ locOrder K p f := by
        rw [heq_sub]
        exact w.2
      refine ⟨⟨w.1, hw'⟩, ?_⟩
      apply Subtype.ext
      exact congrArg (fun u : locMaxOrder K p => (u : K)) hw
  unfold ringContentVal
  apply le_antisymm
  · rw [← hfinO.pow_dvd_iff_le_multiplicity, ← hdvd_iff]
    exact hfinR.pow_dvd_iff_le_multiplicity.mpr le_rfl
  · rw [← hfinR.pow_dvd_iff_le_multiplicity, hdvd_iff]
    exact hfinO.pow_dvd_iff_le_multiplicity.mpr le_rfl

theorem isLocallyPrimitive_iff_maxOrder_of_not_dvd (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (hpf : ¬ p ∣ f)
    (x : quadraticOrder K f) :
    IsLocallyPrimitive p x ↔ IsLocallyPrimitive p (x : 𝓞 K) := by
  by_cases hx : x = 0
  · subst hx
    simp [IsLocallyPrimitive]
  · obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
    have hxO : (x : 𝓞 K) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    have hval := ringContentVal_eq_maxOrder_of_not_dvd K hdeg p hf hpf x hx
    have h1 : IsLocallyPrimitive p x ↔ ¬ ((p : quadraticOrder K f) ^ 1 ∣ x) := by
      simp [IsLocallyPrimitive]
    have h2 : IsLocallyPrimitive p (x : 𝓞 K) ↔ ¬ ((p : 𝓞 K) ^ 1 ∣ (x : 𝓞 K)) := by
      simp [IsLocallyPrimitive]
    rw [h1, h2,
      (finiteMultiplicity_ring_of_ne_zero (B.orderBasis hf).basis Fact.out hx).pow_dvd_iff_le_multiplicity,
      (finiteMultiplicity_ring_of_ne_zero B.basis Fact.out hxO).pow_dvd_iff_le_multiplicity]
    change ¬ 1 ≤ ringContentVal p x ↔ ¬ 1 ≤ ringContentVal p (x : 𝓞 K)
    rw [hval]

/-- **LEM-PO05 (Localized Unit-Norm Criterion)**: An element `α : quadraticOrder K f` whose
norm is prime to `p` becomes a unit in `locOrder K p f`. -/
theorem isUnit_toLocOrder_of_not_dvd_norm (hdeg : Module.finrank ℚ K = 2)
    (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (α : quadraticOrder K f)
    (hnorm : ¬ ((p : ℤ) ∣ Algebra.norm ℤ α)) :
    IsUnit (toLocOrder K p f α) := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  let B' := B.orderBasis hf
  let αc : quadraticOrder K f := B'.ofCoord ((B'.coord α).conj ((f : ℤ) * T))
  have hmul_coord : B'.coord (α * αc) =
      (B'.coord α).mul ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) ((B'.coord α).conj ((f : ℤ) * T)) := by
    rw [B'.coord_mul, B'.coord_ofCoord]
  have hconj : (B'.coord α).mul ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) ((B'.coord α).conj ((f : ℤ) * T)) =
      ⟨Algebra.norm ℤ α, 0⟩ := by
    rw [B'.norm_eq_qNorm α]
    cases B'.coord α
    simp only [QuadraticPowerContent.QPair.mul, QuadraticPowerContent.QPair.conj,
      QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm,
      QuadraticPowerContent.compX, QuadraticPowerContent.compY]
    congr 1 <;> ring
  have hmul : α * αc = (Algebra.norm ℤ α : quadraticOrder K f) := by
    apply B'.coord_injective
    rw [hmul_coord, hconj]
    have hnorm_eq : (Algebra.norm ℤ α : quadraticOrder K f) =
        B'.ofCoord ⟨Algebra.norm ℤ α, 0⟩ := by
      simp [QIntBasis.ofCoord]
    rw [hnorm_eq, B'.coord_ofCoord]
  let sn : (Ideal.span {(p : ℤ)}).primeCompl := mkPrimeCompl hnorm
  have hsn_unit : IsUnit (algebraMap ℤ (IntLoc p) sn) := IsLocalization.map_units (IntLoc p) sn
  rcases hsn_unit with ⟨u, hu⟩
  let uinv : IntLoc p := ((u⁻¹ : (IntLoc p)ˣ) : IntLoc p)
  let invEl : locOrder K p f := uinv • toLocOrder K p f αc
  refine isUnit_iff_exists_inv.mpr ⟨invEl, ?_⟩
  calc
    toLocOrder K p f α * invEl
      = uinv • (toLocOrder K p f α * toLocOrder K p f αc) := by
          dsimp [invEl]
          rw [mul_smul_comm]
    _ = uinv • toLocOrder K p f (α * αc) := by rw [← map_mul]
    _ = uinv • toLocOrder K p f (Algebra.norm ℤ α : quadraticOrder K f) := by
          rw [hmul]
    _ = uinv • algebraMap ℤ (locOrder K p f) (sn : ℤ) := by
          simp [sn, mkPrimeCompl]
    _ = uinv • algebraMap (IntLoc p) (locOrder K p f) (algebraMap ℤ (IntLoc p) sn) := by
          rw [← IsScalarTower.algebraMap_apply]
    _ = algebraMap (IntLoc p) (locOrder K p f) (uinv * (u : IntLoc p)) := by
          rw [← hu, Algebra.smul_def, ← map_mul]
    _ = 1 := by simp [uinv]

end LocalizedOrders

end QuadraticPowerContentAbstract
