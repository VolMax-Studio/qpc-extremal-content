import QpcMulti.BalancedPartition
import QpcMulti.LocalValuation

namespace QpcMulti

inductive Regime | split | inert | ramified deriving DecidableEq, Repr

/-- The balanced reference B(v), with duplicate values quotiented. -/
def reference (weights : List Nat) : List Nat := referenceSpectrum weights

def hGap (h : Nat) : Nat := h

def distanceFromReference (weights : List Nat) (value : Nat) : Nat :=
  actualDistance weights value

/-- The universal combinatorial upper bound used by all regimes after a concrete
local bridge supplies the individual valuation bounds. -/
theorem universal_partition_upper_bound (weights : List Nat) (W : Nat)
    (hW : ∀ w ∈ weights, w ≤ W) :
    ∃ p : PartitionWitness weights, partitionGap p ≤ W := by
  exact exists_partition_gap_le weights W hW

/-- The smaller side of every realizable partition is bounded by floor(V/2). -/
theorem universal_floor_half_upper_bound {weights : List Nat}
    (p : PartitionWitness weights) :
    partitionMin p ≤ total weights / 2 := by
  exact partition_min_le_floor_half p

theorem reference_two_four_control : reference [2, 4] = [0, 2] := by
  exact reference_two_four

theorem reference_two_four_has_no_six : ¬ referenceMem [2, 4] 6 := by
  simp [referenceMem, reference_two_four]

end QpcMulti
