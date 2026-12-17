import QpcMulti.BalancedPartition

namespace QpcMulti

/-- Arithmetic threshold expression proposed for the homogeneous family. It is
not a field-theoretic existence or universal extremizer theorem. -/
def homogeneousThreshold (m h : Nat) : Nat := max 1 (2 * (m - 2) * h)

theorem homogeneousThreshold_pos (m h : Nat) : 1 ≤ homogeneousThreshold m h := by
  unfold homogeneousThreshold
  exact Nat.le_max_left _ _

/-- Arithmetic evaluation at h=0 only; no QPC boundary theorem is claimed. -/
theorem threshold_boundary (m : Nat) : homogeneousThreshold m 0 = 1 := by
  simp [homogeneousThreshold]

/-- The one-below-threshold statement is recorded only for the arithmetic
threshold expression; the field-theoretic witness realization is separate. -/
theorem threshold_minus_one_lt (m h : Nat) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hu : 1 ≤ 2 * (m - 2) * h) :
    homogeneousThreshold m h - 1 < homogeneousThreshold m h := by
  have hth := homogeneousThreshold_pos m h
  omega

end QpcMulti
