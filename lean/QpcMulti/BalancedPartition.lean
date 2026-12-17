import Std

namespace QpcMulti

structure BinState where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def place (s : BinState) (w : Nat) : BinState :=
  if s.left ≤ s.right then ⟨s.left + w, s.right⟩ else ⟨s.left, s.right + w⟩

def greedyState : List Nat → BinState
  | [] => ⟨0, 0⟩
  | w :: ws => place (greedyState ws) w

def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

def gap (s : BinState) : Nat := absDiff s.left s.right

/-- Every input item is assigned to exactly one side. -/
inductive IsPartition : List Nat → List Nat → List Nat → Prop
  | nil : IsPartition [] [] []
  | left {w : Nat} {ws l r : List Nat} :
      IsPartition ws l r → IsPartition (w :: ws) (w :: l) r
  | right {w : Nat} {ws l r : List Nat} :
      IsPartition ws l r → IsPartition (w :: ws) l (w :: r)

structure PartitionWitness (weights : List Nat) where
  left : List Nat
  right : List Nat
  split : IsPartition weights left right

namespace IsPartition

theorem sum_conservation {ws l r : List Nat} (h : IsPartition ws l r) :
    l.sum + r.sum = ws.sum := by
  induction h with
  | nil => simp
  | left h ih =>
      simp only [List.sum_cons]
      omega
  | right h ih =>
      simp only [List.sum_cons]
      omega

end IsPartition

def subsetSums : List Nat → List Nat
  | [] => [0]
  | w :: ws => (subsetSums ws).map (fun s => s + w) ++ subsetSums ws

def total (weights : List Nat) : Nat := weights.sum

def balancedPart (weights : List Nat) (s : Nat) : Nat :=
  min s (total weights - s)

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedupNat xs else x :: dedupNat xs

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- B(v): map each subset sum s to min(s,V-s), then sort and remove duplicates. -/
def referenceSpectrum (weights : List Nat) : List Nat :=
  sortNat (dedupNat ((subsetSums weights).map (balancedPart weights)))

def referenceMem (weights : List Nat) (x : Nat) : Prop := x ∈ referenceSpectrum weights

/-! A minimum over a list is undefined for an empty reference.  The old
    implementation silently returned `0` in that case, which made every
    distance zero.  The option records the empty case explicitly. -/
def distanceToList? (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys =>
      match distanceToList? x ys with
      | none => some (absDiff x y)
      | some d => some (min (absDiff x y) d)

def distanceToList (x : Nat) (ys : List Nat) : Option Nat :=
  distanceToList? x ys

def actualDistance (weights : List Nat) (x : Nat) : Nat :=
  (distanceToList x (referenceSpectrum weights)).getD 0


def partitionMin {weights : List Nat} (p : PartitionWitness weights) : Nat :=
  min p.left.sum p.right.sum

def partitionGap {weights : List Nat} (p : PartitionWitness weights) : Nat :=
  absDiff p.left.sum p.right.sum

def greedyPartition : (weights : List Nat) → PartitionWitness weights
  | [] => ⟨[], [], IsPartition.nil⟩
  | w :: ws =>
      let p := greedyPartition ws
      if p.left.sum ≤ p.right.sum then
        ⟨w :: p.left, p.right, IsPartition.left p.split⟩
      else
        ⟨p.left, w :: p.right, IsPartition.right p.split⟩

def greedyStateFromWitness (weights : List Nat) : BinState :=
  let p := greedyPartition weights
  ⟨p.left.sum, p.right.sum⟩

theorem greedyState_eq_witness (weights : List Nat) :
    greedyState weights = greedyStateFromWitness weights := by
  induction weights with
  | nil => rfl
  | cons w ws ih =>
      simp only [greedyState, greedyStateFromWitness]
      rw [ih]
      simp only [greedyStateFromWitness]
      by_cases h : (greedyPartition ws).left.sum ≤ (greedyPartition ws).right.sum
      · simp [greedyPartition, place, h, List.sum_cons, Nat.add_comm]
      · simp [greedyPartition, place, h, List.sum_cons, Nat.add_comm]

theorem subsetSums_realizable (weights : List Nat) {s : Nat} (hs : s ∈ subsetSums weights) :
    ∃ l r, IsPartition weights l r ∧ l.sum = s := by
  induction weights generalizing s with
  | nil =>
      simp only [subsetSums, List.mem_singleton] at hs
      subst s
      exact ⟨[], [], IsPartition.nil, rfl⟩
  | cons w ws ih =>
      simp only [subsetSums, List.mem_append, List.mem_map] at hs
      rcases hs with hs | hs
      · rcases hs with ⟨t, ht, hts⟩
        rcases ih ht with ⟨l, r, hsplit, hsum⟩
        refine ⟨w :: l, r, IsPartition.left hsplit, ?_⟩
        simp only [List.sum_cons]
        omega
      · rcases ih hs with ⟨l, r, hsplit, hsum⟩
        refine ⟨l, w :: r, IsPartition.right hsplit, ?_⟩
        simp [hsum, Nat.add_comm]

theorem partition_subsetSums {weights l r : List Nat}
    (h : IsPartition weights l r) : l.sum ∈ subsetSums weights := by
  induction h with
  | nil => simp [subsetSums]
  | @left w ws l r h ih =>
      have hm : l.sum + w ∈ (subsetSums ws).map (fun s => s + w) := by
        exact List.mem_map.mpr ⟨l.sum, ih, rfl⟩
      have ha : l.sum + w ∈ subsetSums (w :: ws) := by
        exact List.mem_append_left _ hm
      simpa [List.sum_cons, Nat.add_comm] using ha
  | @right w ws l r h ih =>
      have ha : l.sum ∈ subsetSums (w :: ws) := by
        exact List.mem_append_right _ ih
      exact ha

theorem partition_subsetSums_iff {weights : List Nat} (s : Nat) :
    s ∈ subsetSums weights ↔ ∃ l r, IsPartition weights l r ∧ l.sum = s := by
  constructor
  · exact subsetSums_realizable weights
  · rintro ⟨l, r, hsplit, rfl⟩
    exact partition_subsetSums hsplit

theorem partition_conserves {weights : List Nat} (p : PartitionWitness weights) :
    p.left.sum + p.right.sum = total weights := by
  exact IsPartition.sum_conservation p.split

theorem greedy_conserves (weights : List Nat) :
    (greedyPartition weights).left.sum + (greedyPartition weights).right.sum = total weights := by
  exact partition_conserves (greedyPartition weights)

theorem absDiff_add_left_le {a b w W : Nat} (hab : a ≤ b)
    (hgap : b - a ≤ W) (hw : w ≤ W) : absDiff (a + w) b ≤ W := by
  unfold absDiff
  by_cases h : a + w ≤ b
  · simp [h]
    omega
  · simp [h]
    omega

theorem absDiff_add_right_le {a b w W : Nat} (hba : b ≤ a)
    (hgap : a - b ≤ W) (hw : w ≤ W) : absDiff a (b + w) ≤ W := by
  unfold absDiff
  by_cases h : a ≤ b + w
  · simp [h]
    omega
  · simp [h]
    omega

theorem place_gap_le {s : BinState} {w W : Nat} (hs : gap s ≤ W) (hw : w ≤ W) :
    gap (place s w) ≤ W := by
  unfold place
  split
  · rename_i hab
    apply absDiff_add_left_le hab
    · simpa [gap, absDiff, hab] using hs
    · exact hw
  · rename_i hba
    apply absDiff_add_right_le (Nat.le_of_not_ge hba)
    · simpa [gap, absDiff, hba] using hs
    · exact hw

theorem greedy_gap_le (ws : List Nat) (W : Nat) (hW : ∀ w ∈ ws, w ≤ W) :
    gap (greedyState ws) ≤ W := by
  induction ws with
  | nil => simp [greedyState, gap, absDiff]
  | cons w ws ih =>
      simp only [greedyState]
      apply place_gap_le (ih (fun x hx => hW x (List.mem_cons_of_mem w hx)))
      exact hW w (by simp)

theorem exists_partition_gap_le (ws : List Nat) (W : Nat) (hW : ∀ w ∈ ws, w ≤ W) :
    ∃ p : PartitionWitness ws, partitionGap p ≤ W := by
  let p := greedyPartition ws
  refine ⟨p, ?_⟩
  have hs := greedy_gap_le ws W hW
  rw [greedyState_eq_witness] at hs
  exact hs

theorem partition_min_le_floor_half {weights : List Nat} (p : PartitionWitness weights) :
    partitionMin p ≤ total weights / 2 := by
  have hc := partition_conserves p
  unfold partitionMin total at *
  omega

/-- Exact parity gap under the necessary floor-half attainment condition. -/
theorem optimal_partition_floor_half_gap {weights : List Nat}
    (p : PartitionWitness weights) (hopt : partitionMin p = total weights / 2) :
    partitionGap p = total weights % 2 := by
  have hc := partition_conserves p
  unfold partitionGap partitionMin total absDiff at *
  by_cases h : p.left.sum ≤ p.right.sum
  · simp [h] at hopt ⊢
    omega
  · have h' : p.right.sum ≤ p.left.sum := Nat.le_of_not_ge h
    simp [h, h'] at hopt ⊢
    omega

theorem greedy_gap_le_realizable (ws : List Nat) (W : Nat)
    (hW : ∀ w ∈ ws, w ≤ W) :
    partitionGap (greedyPartition ws) ≤ W := by
  have hs := greedy_gap_le ws W hW
  rw [greedyState_eq_witness] at hs
  exact hs

theorem floor_half_gap_of_partition_gap_bound
    {weights : List Nat} (p : PartitionWitness weights) (W : Nat)
    (hgap : partitionGap p ≤ W) :
    total weights / 2 - partitionMin p ≤ W / 2 := by
  have hc := partition_conserves p
  unfold partitionGap absDiff at hgap
  unfold partitionMin
  by_cases h : p.left.sum ≤ p.right.sum
  · simp [h] at hgap ⊢
    omega
  · have h' : p.right.sum ≤ p.left.sum := Nat.le_of_not_ge h
    simp [h, h'] at hgap ⊢
    omega

theorem greedy_all_zero (ws : List Nat) (h : ∀ w ∈ ws, w = 0) :
    greedyState ws = ⟨0, 0⟩ := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      have hw : w = 0 := h w (by simp)
      have hws : ∀ x ∈ ws, x = 0 := by intro x hx; exact h x (by simp [hx])
      simp [greedyState, hw, ih hws, place]

theorem zero_bins_not_partition_of_positive_total
    {weights : List Nat} (hpos : 0 < total weights) :
    ¬ IsPartition weights [] [] := by
  intro h
  have hc := IsPartition.sum_conservation h
  simp only [List.sum_nil, Nat.zero_add] at hc
  have hz : weights.sum = 0 := hc.symm
  unfold total at hpos
  omega

theorem reference_two_four : referenceSpectrum [2, 4] = [0, 2] := by
  simp [referenceSpectrum, dedupNat, sortNat, insertNat, subsetSums, balancedPart, total]

theorem reference_two_four_mem_iff (x : Nat) :
    referenceMem [2, 4] x ↔ x = 0 ∨ x = 2 := by
  simp [referenceMem, reference_two_four]

theorem insertNat_mem_iff (x y : Nat) (ys : List Nat) :
    x ∈ insertNat y ys ↔ x = y ∨ x ∈ ys := by
  induction ys with
  | nil => simp [insertNat]
  | cons z zs ih =>
      by_cases h : y ≤ z
      · simp [insertNat, h]
      · simp [insertNat, h, ih, or_comm, or_left_comm, or_assoc]

theorem dedupNat_mem_iff {x : Nat} {xs : List Nat} :
    x ∈ dedupNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons y ys ih =>
      by_cases h : y ∈ ys
      · simp only [dedupNat, if_pos h]
        constructor
        · intro hx; exact List.mem_cons_of_mem y (ih.mp hx)
        · intro hx
          have hx' : x = y ∨ x ∈ ys := by simpa using hx
          rcases hx' with hxy | hx'
          · exact ih.mpr (hxy ▸ h)
          · exact ih.mpr hx'
      · simp [dedupNat, h, ih]

theorem sortNat_mem_iff {x : Nat} {xs : List Nat} :
    x ∈ sortNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons y ys ih =>
      simp [sortNat, insertNat_mem_iff, ih]

theorem referenceSpectrum_mem_iff {weights : List Nat} {x : Nat} :
    referenceMem weights x ↔
      ∃ s, s ∈ subsetSums weights ∧ balancedPart weights s = x := by
  unfold referenceMem referenceSpectrum
  rw [sortNat_mem_iff, dedupNat_mem_iff]
  simp only [List.mem_map]

theorem referenceMem_iff_partition_min {weights : List Nat} {x : Nat} :
    referenceMem weights x ↔
      ∃ l r, IsPartition weights l r ∧ min l.sum r.sum = x := by
  constructor
  · intro hx
    rcases referenceSpectrum_mem_iff.mp hx with ⟨s, hs, hbal⟩
    rcases subsetSums_realizable weights hs with ⟨l, r, hsplit, hsum⟩
    have hc := IsPartition.sum_conservation hsplit
    have htotal : total weights - l.sum = r.sum := by
      unfold total at hc ⊢
      omega
    refine ⟨l, r, hsplit, ?_⟩
    rw [← hsum, balancedPart, htotal] at hbal
    exact hbal
  · rintro ⟨l, r, hsplit, hmin⟩
    have hs : l.sum ∈ subsetSums weights := partition_subsetSums hsplit
    apply referenceSpectrum_mem_iff.mpr
    refine ⟨l.sum, hs, ?_⟩
    have hc := IsPartition.sum_conservation hsplit
    have htotal : total weights - l.sum = r.sum := by
      unfold total at hc ⊢
      omega
    simpa [balancedPart, htotal] using hmin


theorem exists_attainable_reference_floor_half_gap
    (weights : List Nat) (W : Nat)
    (hW : ∀ w ∈ weights, w ≤ W) :
    ∃ s, referenceMem weights s ∧ total weights / 2 - s ≤ W / 2 := by
  let p := greedyPartition weights
  have hg : partitionGap p ≤ W := greedy_gap_le_realizable weights W hW
  have hgap : total weights / 2 - partitionMin p ≤ W / 2 :=
    floor_half_gap_of_partition_gap_bound p W hg
  have href : referenceMem weights (partitionMin p) := by
    apply referenceSpectrum_mem_iff.mpr
    refine ⟨p.left.sum, partition_subsetSums p.split, ?_⟩
    have hc := partition_conserves p
    have htotal : total weights - p.left.sum = p.right.sum := by
      unfold total at hc ⊢
      omega
    simp [balancedPart, htotal, partitionMin]
  exact ⟨partitionMin p, href, hgap⟩

theorem absDiff_eq_zero_iff {a b : Nat} : absDiff a b = 0 ↔ a = b := by
  unfold absDiff
  by_cases h : a ≤ b
  · simp [h]
    omega
  · simp [h]
    omega

theorem distanceToList?_attained (x : Nat) {ys : List Nat} (hne : ys ≠ []) :
    ∃ y ∈ ys, distanceToList? x ys = some (absDiff x y) := by
  induction ys with
  | nil => exact False.elim (hne rfl)
  | cons y ys ih =>
      cases hrec : distanceToList? x ys with
      | none => exact ⟨y, by simp, by simp [distanceToList?, hrec]⟩
      | some d =>
          have hys : ys ≠ [] := by
            intro h; subst ys; simp [distanceToList?] at hrec
          rcases ih hys with ⟨z, hz, hzval⟩
          have hd : d = absDiff x z := by simpa [hrec] using hzval
          by_cases h : absDiff x y ≤ d
          · refine ⟨y, by simp, ?_⟩
            rw [show distanceToList? x (y :: ys) = some (min (absDiff x y) d) by
              simp [distanceToList?, hrec]]
            exact congrArg some (Nat.min_eq_left h)
          · refine ⟨z, by simp [hz], ?_⟩
            rw [show distanceToList? x (y :: ys) = some (min (absDiff x y) d) by
              simp [distanceToList?, hrec]]
            rw [Nat.min_eq_right (Nat.le_of_not_ge h), hd]

theorem distanceToList?_lower (x : Nat) {ys : List Nat} (hne : ys ≠ [])
    {y : Nat} (hy : y ∈ ys) :
    ∃ d, distanceToList? x ys = some d ∧ d ≤ absDiff x y := by
  induction ys with
  | nil => exact False.elim (hne rfl)
  | cons z zs ih =>
      simp only [List.mem_cons] at hy
      cases hrec : distanceToList? x zs with
      | none =>
          rcases hy with hyz | hy
          · subst y
            exact ⟨absDiff x z, by simp [distanceToList?, hrec], Nat.le_refl _⟩
          · have hzs : zs ≠ [] := by
              intro h; subst zs; simp at hy
            rcases ih hzs hy with ⟨d, hd, _⟩
            rw [hrec] at hd
            cases hd
      | some d =>
          rcases hy with hyz | hy
          · subst y
            exact ⟨min (absDiff x z) d, by simp [distanceToList?, hrec],
                Nat.min_le_left _ _⟩
          · have hzs : zs ≠ [] := by
              intro h; subst zs; simp at hy
            rcases ih hzs hy with ⟨d', hd', hbound⟩
            have heq : d = d' := by simpa [hrec] using hd'
            refine ⟨min (absDiff x z) d, by simp [distanceToList?, hrec], ?_⟩
            exact Nat.le_trans (Nat.min_le_right _ _) (heq ▸ hbound)

theorem distanceToList_zero_iff {x : Nat} {ys : List Nat} (hne : ys ≠ []) :
    distanceToList? x ys = some 0 ↔ x ∈ ys := by
  constructor
  · intro hz
    rcases distanceToList?_attained x hne with ⟨y, hy, hya⟩
    have hzero : absDiff x y = 0 := by simpa [hya] using hz
    exact (absDiff_eq_zero_iff.mp hzero) ▸ hy
  · intro hy
    rcases distanceToList?_lower x hne hy with ⟨d, hd, hbound⟩
    have hbound0 : d ≤ 0 := by simpa [absDiff] using hbound
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hbound0
    simpa [hd0] using hd

theorem subsetSums_nonempty (weights : List Nat) : subsetSums weights ≠ [] := by
  induction weights with
  | nil => simp [subsetSums]
  | cons w ws ih => simp [subsetSums, ih]

theorem dedupNat_ne_nil {xs : List Nat} (h : xs ≠ []) : dedupNat xs ≠ [] := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
      by_cases hx : x ∈ xs
      · simp [dedupNat, hx]
        apply ih
        intro hz
        subst hz
        simp at hx
      · simp [dedupNat, hx]

theorem sortNat_ne_nil {xs : List Nat} (h : xs ≠ []) : sortNat xs ≠ [] := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x xs =>
      cases hs : sortNat xs with
      | nil => simp [sortNat, hs, insertNat]
      | cons y ys =>
          by_cases hxy : x ≤ y <;> simp [sortNat, hs, insertNat, hxy]

theorem referenceSpectrum_nonempty (weights : List Nat) :
    referenceSpectrum weights ≠ [] := by
  apply sortNat_ne_nil
  apply dedupNat_ne_nil
  intro hmap
  have hsub : subsetSums weights = [] := by
    cases hs : subsetSums weights with
    | nil => simpa using hs
    | cons a as => simp [hs] at hmap
  exact (subsetSums_nonempty weights) hsub

theorem referenceSpectrum_empty : referenceSpectrum [] = [0] := by
  simp [referenceSpectrum, subsetSums, dedupNat, sortNat, insertNat, balancedPart, total]

theorem distanceToList_mem_zero {x : Nat} {ys : List Nat} (hne : ys ≠ [])
    (hm : x ∈ ys) : (distanceToList x ys).getD 0 = 0 := by
  have hz := (distanceToList_zero_iff hne).mpr hm
  simpa [distanceToList, hz]

theorem actualDistance_mem_zero (weights : List Nat) {x : Nat}
    (hm : referenceMem weights x) : actualDistance weights x = 0 := by
  exact distanceToList_mem_zero (referenceSpectrum_nonempty weights) hm

theorem actualDistance_lower (weights : List Nat) (x : Nat) {y : Nat}
    (hy : y ∈ referenceSpectrum weights) :
    actualDistance weights x ≤ absDiff x y := by
  rcases distanceToList?_lower x (referenceSpectrum_nonempty weights) hy with ⟨d, hd, hdl⟩
  simpa [actualDistance, distanceToList, hd] using hdl

theorem actualDistance_attained (weights : List Nat) (x : Nat) :
    ∃ y ∈ referenceSpectrum weights, actualDistance weights x = absDiff x y := by
  rcases distanceToList?_attained x (referenceSpectrum_nonempty weights) with ⟨y, hy, hd⟩
  exact ⟨y, hy, by simpa [actualDistance, distanceToList, hd]⟩

theorem actualDistance_zero_iff (weights : List Nat) (x : Nat) :
    actualDistance weights x = 0 ↔ referenceMem weights x := by
  have hne := referenceSpectrum_nonempty weights
  rcases distanceToList?_attained x hne with ⟨y, hy, hd⟩
  have hsome : ∃ d, distanceToList? x (referenceSpectrum weights) = some d :=
    ⟨absDiff x y, hd⟩
  rcases hsome with ⟨d, hd⟩
  simpa [actualDistance, distanceToList, referenceMem, hd] using
    (distanceToList_zero_iff (x := x) hne)

example : referenceSpectrum [2, 4] = [0, 2] := reference_two_four
example : actualDistance [2, 4] 5 = 3 := by decide
example : actualDistance [2, 4] 1 = 1 := by decide
example : actualDistance [2, 4] 2 = 0 := by decide
example : actualDistance [] 7 = 7 := by decide

end QpcMulti
