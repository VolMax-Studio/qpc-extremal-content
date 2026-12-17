import QpcMulti.GeneralDefect
import QpcMulti.QpcMultiUpper
import QpcMulti.LocalValuation

namespace QpcMulti

/-- Adapted coordinates of the homogeneous element `f(r+ω)` are `(f*r,1)`;
its ambient coordinates are `(f*r,f)`. -/
def homogeneousWitness (f : Nat) (r : Int) : QPair := ⟨(f : Int) * r, 1⟩

theorem homogeneous_second_coordinate (f : Nat) (r : Int) :
    (homogeneousWitness f r).b = 1 := by rfl

theorem homogeneous_witness_ambient (f : Nat) (r : Int) :
    adapted f (homogeneousWitness f r) = ⟨(f : Int) * r, (f : Int)⟩ := by
  simp [homogeneousWitness, adapted]

theorem homogeneous_witness_nonzero (f : Nat) (r : Int) :
    homogeneousWitness f r ≠ ⟨0, 0⟩ := by
  intro h
  have hb := congrArg QPair.b h
  simp [homogeneousWitness] at hb

/-! A singular witness is parameterized by the actual quadratic form, order
conductor, common prime, factor count, and conductor valuation.  Every field
is a proof of a fixed property of those parameters and listed factors; the
structure itself does not assert that any witness exists. -/
structure SingularWitness (T D : Int) (f p m h : Nat) where
  factors : List QPair
  factor_count : factors.length = m
  prime : Nat.Prime p
  conductor_pos : 1 ≤ f
  prime_divides_conductor : p ∣ f
  conductor_valuation : conductorVal p f = h
  singular_depth : 1 ≤ h
  factor_count_pos : 2 ≤ m
  maximal_integral_basis : QuadraticPowerContent.MaximalOrder T D
  quadratic_field : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2
  factors_nonzero : ∀ x, x ∈ factors → x ≠ ⟨0, 0⟩
  norm_nonzero : ∀ x, x ∈ factors → orderNorm T D f x ≠ 0
  globallyPrimitive : ∀ x, x ∈ factors → QpcMulti.globallyPrimitive x
  locallyPrimitive : ∀ x, x ∈ factors → QpcMulti.locallyPrimitive p x
  positiveLocalNormValuation :
    ∀ x, x ∈ factors →
      ∃ k, QuadraticPowerContent.eVal p (orderNorm T D f x) =
        QuadraticPowerContent.EVal.fin k ∧ 0 < k

def witnessFactorNorm {T D : Int} {f p m h : Nat}
    (w : SingularWitness T D f p m h) : List Int :=
  w.factors.map (orderNorm T D f)

theorem witness_factor_count {T D : Int} {f p m h : Nat}
    (w : SingularWitness T D f p m h) : w.factors.length = m := w.factor_count

theorem witness_has_fixed_primitive_property {T D : Int} {f p m h : Nat}
    (w : SingularWitness T D f p m h) (x : QPair)
    (hx : x ∈ w.factors) : globallyPrimitive x := by
  exact w.globallyPrimitive x hx

theorem witness_has_positive_local_norm_property {T D : Int} {f p m h : Nat}
    (w : SingularWitness T D f p m h) (x : QPair)
    (hx : x ∈ w.factors) :
    ∃ k, QuadraticPowerContent.eVal p (orderNorm T D f x) =
      QuadraticPowerContent.EVal.fin k ∧ 0 < k := by
  exact w.positiveLocalNormValuation x hx

theorem witness_norm_uses_adapted_coordinates {T D : Int} {f p m h : Nat}
    (w : SingularWitness T D f p m h) (x : QPair) :
    orderNorm T D f x = qNorm T D (adapted f x) := rfl

end QpcMulti
