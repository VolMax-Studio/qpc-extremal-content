import QpcMulti.QpcMultiSharp
import QpcMulti.SplitUpper

namespace QpcMulti

/-- Executable distance controls required by the semantic gate. -/
example : referenceSpectrum [2, 4] = [0, 2] := by decide
example : actualDistance [2, 4] 5 = 3 := by decide
example : actualDistance [2, 4] 1 = 1 := by decide
example : actualDistance [2, 4] 2 = 0 := by decide
example : actualDistance [] 7 = 7 := by decide

/-- The old all-zero consequence is now false at the first nontrivial case. -/
example : actualDistance [2, 4] 5 ≠ 0 := by decide
example : referenceSpectrum [2, 4] ≠ [0, 2, 4, 6] := by decide

/-- The reference value is linked to a genuine partition witness. -/
example : referenceMem [2, 4] 2 ↔
    ∃ l r, IsPartition [2, 4] l r ∧ min l.sum r.sum = 2 :=
  referenceMem_iff_partition_min

/-- A positive-total list cannot be certified by two empty bins. -/
example : ¬ IsPartition [1] [] [] := by
  apply zero_bins_not_partition_of_positive_total
  decide

/-- The local valuation control uses the frozen S1-E valuation. -/
example : intVal 2 8 = 3 := valuation_eight_at_two
example : eVal 2 8 = QuadraticPowerContent.EVal.fin 3 :=
  valuation_eight_at_two_extended

/-- Adapted coordinates are used in the actual norm: the Gaussian pair
`(1,1)` has norm 2, while the discarded `qNorm 0 0` surrogate is 1. -/
example : orderNorm 0 1 1 ⟨1, 1⟩ = 2 := by decide
example : qNorm 0 0 ⟨1, 1⟩ = 1 := by decide

/-! Order multiplication controls.  The old ambient fold gives the wrong
adapted square, while `orderMul` implements `(a+fbω)(c+fdω)` in the order. -/
example : mul 0 1 ⟨1, 1⟩ ⟨1, 1⟩ = ⟨0, 2⟩ := by decide
example : orderNorm 0 1 2 (mul 0 1 ⟨1, 1⟩ ⟨1, 1⟩) = 16 := by decide
example : orderMul 0 1 2 ⟨1, 1⟩ ⟨1, 1⟩ = ⟨-3, 2⟩ := by decide
example : orderNorm 0 1 2 (orderMul 0 1 2 ⟨1, 1⟩ ⟨1, 1⟩) = 25 := by decide
example : orderNorm 0 1 2 ⟨1, 1⟩ * orderNorm 0 1 2 ⟨1, 1⟩ = 25 := by decide
example : orderMul 0 1 3 ⟨-2, 1⟩ ⟨1, -1⟩ = ⟨7, 3⟩ := by decide

/-! The ramified `p=2` factor from `Z[2i]` has valuation three.  It is a
ramified witness, not an inert input accidentally filtered by `2h`. -/
example : adapted 2 ⟨2, 1⟩ = ⟨2, 2⟩ := by decide
example : orderNorm 0 1 2 ⟨2, 1⟩ = 8 := by decide
example : QuadraticPowerContent.intVal 2 (orderNorm 0 1 2 ⟨2, 1⟩) = 3 := by
  norm_num [orderNorm, adapted, qNorm, QuadraticPowerContent.intVal,
    QuadraticPowerContent.natVal]

/-! Residue controls for representative real and imaginary nonsplit forms. -/
example : ¬ (3 : Int) ∣ qNorm 0 1 ⟨0, 1⟩ := by decide
example : ¬ (3 : Int) ∣ qNorm 1 1 ⟨0, 1⟩ := by decide
example : ¬ (2 : Int) ∣ qNorm 1 1 ⟨1, 0⟩ := by decide

example : 2 ≤ ([⟨1, 0⟩, ⟨0, 1⟩] : List QPair).length := by decide
example : 2 ≤ ([⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩] : List QPair).length := by decide

/- A concrete normalized-coordinate instance satisfies the excess hypothesis:
`p=3, h=1, t0=d0=1, (a,b)=(3,1)` has norm 27 and defect 1. -/
example : tK 3 1 3 - t 3 3 1 = 1 := by
  apply norm_excess_forces_defect (p := 3) (h := 1) (t0 := 1) (d0 := 1)
    (a := 3) (b := 1)
  · exact QuadraticPowerContent.isPrime_three
  · decide
  · decide
  · decide
  · norm_num [QuadraticPowerContent.adaptedNorm, QuadraticPowerContent.qNorm]
  · norm_num [tK, QuadraticPowerContent.depth, QuadraticPowerContent.eVal,
      QuadraticPowerContent.intVal, QuadraticPowerContent.natVal,
      QuadraticPowerContent.adaptedNorm, QuadraticPowerContent.qNorm]

/-- Exact length and positive factor count prevent an arbitrary empty witness. -/
theorem no_zero_factor_witness (T D : Int) (f p : Nat) :
    SingularWitness T D f p 0 1 → False := by
  intro w
  have hm := w.factor_count_pos
  omega

/-- A witness record only exports the proofs stored in its contract; it does
not produce a witness record or an existential statement by itself. -/
theorem witness_contract_exports_fixed_properties
    {T D : Int} {f p m h : Nat} (w : SingularWitness T D f p m h)
    {x : QPair} (hx : x ∈ w.factors) :
    x ≠ ⟨0, 0⟩ ∧ globallyPrimitive x ∧ locallyPrimitive p x := by
  exact ⟨w.factors_nonzero x hx, w.globallyPrimitive x hx, w.locallyPrimitive x hx⟩


/-- Mandatory nonprimitive control from `R = Z[5i]`: adapted coordinates
`(50,5)` represent the element `25(2+i)`. -/
example : ambientContentVal 5 5 ⟨50, 5⟩ = 2 := by
  norm_num [ambientContentVal, QuadraticPowerContent.natVal,
    QuadraticPowerContent.intVal]
example : orderContentVal 5 ⟨50, 5⟩ = 1 := by
  norm_num [orderContentVal, QuadraticPowerContent.natVal,
    QuadraticPowerContent.intVal]
example : conductorVal 5 5 = 1 := by
  norm_num [conductorVal, QuadraticPowerContent.intVal,
    QuadraticPowerContent.natVal]

/-- h=0 and a conductor carrying additional prime factors remain actual
content computations: v₅(6)=0 and the defect is zero. -/
example : conductorVal 5 6 = 0 := by
  norm_num [conductorVal, QuadraticPowerContent.intVal,
    QuadraticPowerContent.natVal]
example : ambientContentVal 5 6 ⟨25, 5⟩ = 1 := by
  norm_num [ambientContentVal, QuadraticPowerContent.natVal,
    QuadraticPowerContent.intVal]
example : orderContentVal 5 ⟨25, 5⟩ = 1 := by
  norm_num [orderContentVal, QuadraticPowerContent.natVal,
    QuadraticPowerContent.intVal]
example : ambientContentVal 5 6 ⟨25, 5⟩ - orderContentVal 5 ⟨25, 5⟩ = conductorVal 5 6 := by
  have h := content_defect_bounds (p := 5) (f := 6) (x := ⟨25, 5⟩)
    QuadraticPowerContent.isPrime_five (by decide) (by decide)
  norm_num [ambientContentVal, orderContentVal, conductorVal,
    QuadraticPowerContent.natVal, QuadraticPowerContent.intVal] at h ⊢
example : qNorm 0 1 (adapted 5 ⟨50, 5⟩) = 3125 := by decide
example : QuadraticPowerContent.intVal 5
    (qNorm 0 1 (adapted 5 ⟨50, 5⟩)) = 5 := by
  norm_num [QuadraticPowerContent.intVal, QuadraticPowerContent.natVal, qNorm, adapted]
example : ambientContentVal 5 5 ⟨50, 5⟩ - orderContentVal 5 ⟨50, 5⟩ = 1 := by
  norm_num [ambientContentVal, orderContentVal, QuadraticPowerContent.natVal,
    QuadraticPowerContent.intVal]
example : ambientContentVal 5 5 ⟨50, 5⟩ - orderContentVal 5 ⟨50, 5⟩ = conductorVal 5 5 := by
  exact norm_excess_forces_exact_defect_general
    (T := 0) (D := 1) (p := 5) (f := 5) (x := ⟨50, 5⟩)
    (QuadraticPowerContent.isPrime_five) (by decide) (by decide)
    (by norm_num [qNorm, adapted]) (by norm_num [QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal, qNorm, adapted, ambientContentVal])

/-! The final concrete split theorem is instantiated in both a mixed
orientation case and the h=0 case with large split residual valuations. -/
example : actualDistance
      ([⟨10, 1⟩, ⟨-10, 1⟩].map (orderNormValuation 0 1 5 5))
      (orderContentVal 5 (orderProduct 0 1 5 [⟨10, 1⟩, ⟨-10, 1⟩])) ≤ (2 - 1) * 1 := by
  apply concrete_split_upper (T := 0) (D := 1) (p := 5) (f := 5)
    (h := 1) (s1 := 2)
  · decide
  · exact QuadraticPowerContent.isPrime_five
  · norm_num
  · norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  · norm_num [QuadraticPowerContent.disc]
  · norm_num
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num [locallyPrimitive, content]
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num [orderNorm, adapted, qNorm]

example : actualDistance
      ([⟨3, 4⟩, ⟨3, 4⟩].map (orderNormValuation 0 1 1 5))
      (orderContentVal 5 (orderProduct 0 1 1 [⟨3, 4⟩, ⟨3, 4⟩])) ≤ (2 - 1) * 0 := by
  apply concrete_split_upper (T := 0) (D := 1) (p := 5) (f := 1)
    (h := 0) (s1 := 2)
  · decide
  · exact QuadraticPowerContent.isPrime_five
  · decide
  · norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  · norm_num [QuadraticPowerContent.disc]
  · norm_num
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num [locallyPrimitive, content]
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num [orderNorm, adapted, qNorm]

end QpcMulti
