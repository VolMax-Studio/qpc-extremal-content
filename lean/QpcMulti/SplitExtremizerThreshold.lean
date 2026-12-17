import QpcMulti.RamifiedSingularAttainment

namespace QpcMulti

/-- If `x` is at distance `E`, every realized reference member is at least
`E` away.  This is the direction needed by extremizer arguments; it is not
confused with the upper-bound lemma `actualDistance_lower`. -/
theorem actualDistance_eq_lower_against_reference
    {weights : List Nat} {x E y : Nat}
    (hE : actualDistance weights x = E)
    (hy : referenceMem weights y) :
    E ≤ absDiff x y := by
  rcases distanceToList?_lower x (referenceSpectrum_nonempty weights) hy with
    ⟨d, hd, hbound⟩
  have hget : actualDistance weights x = d := by
    simpa [actualDistance, distanceToList, hd]
  rw [hE] at hget
  omega

/-- The zero reference is always realizable. -/
theorem referenceMem_zero (weights : List Nat) : referenceMem weights 0 := by
  apply referenceSpectrum_mem_iff.mpr
  refine ⟨0, ?_, ?_⟩
  · induction weights with
    | nil => simp [subsetSums]
    | cons w ws ih => simp [subsetSums, ih]
  · simp [balancedPart]

/-- Every list has the empty subset sum. -/
theorem subsetSums_zero (weights : List Nat) : 0 ∈ subsetSums weights := by
  induction weights with
  | nil => simp [subsetSums]
  | cons w ws ih => simp [subsetSums, ih]

/-- Every listed weight is itself an attainable subset sum. -/
theorem subsetSums_mem_of_mem {weights : List Nat} {w : Nat}
    (hw : w ∈ weights) : w ∈ subsetSums weights := by
  induction weights with
  | nil => simp at hw
  | cons a as ih =>
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp [subsetSums, subsetSums_zero]
      · have hi := ih hw
        simp [subsetSums, hi]

/-- The balanced value of a singleton subset is an actual reference member. -/
theorem referenceMem_singleton_balanced {weights : List Nat} {w : Nat}
    (hw : w ∈ weights) :
    referenceMem weights (balancedPart weights w) := by
  apply referenceSpectrum_mem_iff.mpr
  exact ⟨w, subsetSums_mem_of_mem hw, rfl⟩

/-- Pointwise bounded natural lists have the corresponding length-times-bound
sum bound. -/
theorem sum_le_length_mul {weights : List Nat} {h : Nat}
    (hle : ∀ w ∈ weights, w ≤ h) :
    weights.sum ≤ weights.length * h := by
  induction weights with
  | nil => simp
  | cons a as ih =>
      have ha : a ≤ h := hle a (by simp)
      have htail : as.sum ≤ as.length * h := by
        apply ih
        intro w hw
        exact hle w (List.mem_cons_of_mem a hw)
      simp only [List.sum_cons, List.length_cons]
      rw [Nat.succ_mul]
      omega

/-- With at least two positive weights, the complement of every listed weight
is positive.  The `erase` proof keeps duplicate values sound. -/
theorem total_sub_mem_pos
    {weights : List Nat} {w : Nat}
    (hm : 2 ≤ weights.length)
    (hpos : ∀ z ∈ weights, 0 < z)
    (hw : w ∈ weights) :
    0 < weights.sum - w := by
  have herase_len : 0 < (weights.erase w).length := by
    rw [List.length_erase]
    simp [hw]
    omega
  have herase_pos : 0 < (weights.erase w).sum := by
    apply List.sum_pos
    · intro z hz
      exact hpos z (List.mem_of_mem_erase hz)
    · exact List.ne_nil_of_length_pos herase_len
  have hsum := List.sum_erase hw
  omega

/-- A positive extremizer cannot contain a singleton reference value below
twice the target distance.  This is the reusable singleton-partition step in
the one-orientation branch. -/
theorem singleton_extremizer_weight_ge
    {weights : List Nat} {w E t : Nat}
    (hE : actualDistance weights t = E)
    (hwref : referenceMem weights (balancedPart weights w))
    (hposref : 0 < balancedPart weights w)
    (ht : t = E) :
    2 * E ≤ w := by
  have hdist := actualDistance_eq_lower_against_reference hE hwref
  rw [ht] at hdist
  have htw : balancedPart weights w ≤ w := min_le_left _ _
  by_cases hey : E ≤ balancedPart weights w
  · unfold absDiff at hdist
    rw [if_pos hey] at hdist
    omega
  · have hyE : balancedPart weights w ≤ E := by omega
    unfold absDiff at hdist
    rw [if_neg (by omega)] at hdist
    omega

/-- If every entry is bounded by `h`, attaining the maximal possible sum
forces every entry to equal `h`. -/
theorem each_eq_bound_of_sum_eq
    {weights : List Nat} {m h : Nat}
    (hlen : weights.length = m)
    (hle : ∀ w ∈ weights, w ≤ h)
    (hsum : weights.sum = m * h) :
    ∀ w ∈ weights, w = h := by
  induction weights generalizing m with
  | nil =>
      intro w hw
      simp at hw
  | cons a as ih =>
      have hlen' : as.length + 1 = m := by simpa using hlen
      have htail_le : as.sum ≤ as.length * h := by
        exact sum_le_length_mul (fun z hz => hle z (List.mem_cons_of_mem a hz))
      have ha_le : a ≤ h := hle a (by simp)
      have hsum' : a + as.sum = m * h := by simpa using hsum
      have hsum_norm : m * h = as.length * h + h := by
        rw [← hlen']
        rw [Nat.succ_mul]
      have ha_eq : a = h := by omega
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ha_eq
      · have htail_eq : as.sum = as.length * h := by omega
        exact (ih rfl (by
          intro z hz
          exact hle z (List.mem_cons_of_mem a hz)) htail_eq) w hw

/-- Concrete necessity for the one-orientation split branch.  This theorem
uses the actual QpcMulti bridge, product, content and distance definitions;
it is separate from the still-open both-orientation necessity theorem. -/
theorem split_one_orientation_extremizer_threshold
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hcase :
      (splitFirstTotal T D p f s1 xs = 0 ∧
        0 < splitSecondTotal T D p f s1 xs) ∨
      (splitSecondTotal T D p f s1 xs = 0 ∧
        0 < splitFirstTotal T D p f s1 xs))
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) =
      (xs.length - 1) * h) :
    (∀ x ∈ xs, splitFactorContent p f x = h) ∧
    (∀ x ∈ xs, 2 * ((xs.length - 1) * h) ≤
      orderNormValuation T D f p x) := by
  let ws := xs.map (orderNormValuation T D f p)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  have hprodNz : orderProduct T D f xs ≠ ⟨0, 0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hprodC := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hmin : min (splitFirstTotal T D p f s1 xs)
      (splitSecondTotal T D p f s1 xs) = 0 := by
    rcases hcase with ⟨hA0, hB⟩ | ⟨hB0, hA⟩
    · simp [hA0]
    · simp [hB0]
  have hCformula : C = D0 := by
    have hcf : C = D0 + min (splitFirstTotal T D p f s1 xs)
        (splitSecondTotal T D p f s1 xs) := by
      simpa [C, D0, splitContentTotal, splitFirstTotal,
        splitSecondTotal] using hprodC
    rw [hmin] at hcf
    simpa using hcf
  have hc_each : ∀ x ∈ xs, splitFactorContent p f x ≤ h := by
    intro x hxmem
    exact (split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)).1
  have hDupper : D0 ≤ xs.length * h := by
    have hsums := List.sum_le_sum (fun x hxmem => hc_each x hxmem)
    dsimp [D0, splitContentTotal] at hsums ⊢
    simpa using hsums
  have hdecomp := split_weight_sum_decomposition (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1i := s1) xs hp hf hh hdisc hs hx hprim hnorm
  have hVtotal : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) = total ws := by
    have hvsum := orderNormValuation_product_add hp hnorm
    change QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      (xs.map (fun x => QuadraticPowerContent.intVal p
        (qNorm T D (adapted f x)))).sum
    exact hvsum
  have hAB : 0 < (xs.map (splitFirstResidual T D p f s1)).sum +
      (xs.map (splitSecondResidual T D p f s1)).sum := by
    rcases hcase with ⟨hA0, hB⟩ | ⟨hB0, hA⟩
    · dsimp [splitSecondTotal] at hB
      omega
    · dsimp [splitFirstTotal] at hA
      omega
  have hVgt : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) > 2 * C := by
    rw [hVtotal]
    have hdecomp' : total ws = 2 * D0 +
        (xs.map (splitFirstResidual T D p f s1)).sum +
          (xs.map (splitSecondResidual T D p f s1)).sum := by
      change (xs.map (splitFactorWeight T D p f)).sum = _
      simpa [D0, splitContentTotal] using hdecomp
    rw [hdecomp', hCformula]
    omega
  have hnormProd : orderNorm T D f (orderProduct T D f xs) ≠ 0 :=
    orderProduct_norm_ne_zero hnorm
  have hexact := norm_excess_forces_exact_defect_general hp hf hprodNz
    hnormProd hVgt
  have ht_le : orderContentVal p (orderProduct T D f xs) ≤ C :=
    orderContentVal_le_ambientContentVal hp hf hprodNz
  have htexact : orderContentVal p (orderProduct T D f xs) = D0 - h := by
    have hexact' : C - orderContentVal p (orderProduct T D f xs) = h := by
      simpa [C, hh] using hexact
    rw [hCformula] at hexact'
    have ht_le_D : orderContentVal p (orderProduct T D f xs) ≤ D0 := by
      rw [← hCformula]
      exact ht_le
    have heq := (Nat.sub_eq_iff_eq_add' ht_le_D).mp hexact'
    omega
  have hzero : referenceMem ws 0 := referenceMem_zero ws
  have hdistzero := actualDistance_lower ws
    (orderContentVal p (orderProduct T D f xs)) hzero
  have hDlower : xs.length * h ≤ D0 := by
    rw [htexact] at hdistzero
    have habs : absDiff (D0 - h) 0 = D0 - h := by
      unfold absDiff
      by_cases hz : D0 - h = 0
      · rw [if_pos (by omega)]
        simp [hz]
      · have hzpos : 0 < D0 - h := Nat.pos_of_ne_zero hz
        rw [if_neg (by omega)]
        simp
    rw [habs] at hdistzero
    rw [htexact] at hExt
    have hdistE : (xs.length - 1) * h ≤ D0 - h := by
      have hExt' : actualDistance ws (D0 - h) = (xs.length - 1) * h := by
        simpa [ws] using hExt
      rw [← hExt']
      exact hdistzero
    have hlenmul : (xs.length - 1) * h + h = xs.length * h := by
      have hle : h ≤ h * xs.length := by
        have hz := Nat.le_mul_of_pos_left h (by omega : 0 < xs.length)
        simpa [Nat.mul_comm] using hz
      have hc := Nat.sub_add_cancel hle
      rw [Nat.sub_mul]
      simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using hc
    omega
  have hDeq : D0 = xs.length * h := by omega
  have hc_all : ∀ x ∈ xs, splitFactorContent p f x = h := by
    have hcmap : ∀ z ∈ xs.map (splitFactorContent p f), z ≤ h := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hxmem, rfl⟩
      exact hc_each x hxmem
    have hmap := each_eq_bound_of_sum_eq
      (weights := xs.map (splitFactorContent p f))
      (m := xs.length) (h := h) (by simp)
      hcmap
      (by simpa [D0, splitContentTotal] using hDeq)
    intro x hxmem
    exact hmap (splitFactorContent p f x)
      (List.mem_map.mpr ⟨x, hxmem, rfl⟩)
  have hweights_pos : ∀ w ∈ ws, 0 < w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxmem, rfl⟩
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)
    have hc := hc_all x hxmem
    rw [hc] at hd
    have hv := hd.2.1
    have hv' : orderNormValuation T D f p x =
        2 * h + splitFirstResidual T D p f s1 x +
          splitSecondResidual T D p f s1 x := by
      simpa [splitFactorWeight] using hv
    have h2 : 2 * h ≤ orderNormValuation T D f p x := by
      rw [hv']
      omega
    omega
  have hfactor : ∀ x ∈ xs, 2 * ((xs.length - 1) * h) ≤
      orderNormValuation T D f p x := by
    have htE : orderContentVal p (orderProduct T D f xs) =
        (xs.length - 1) * h := by
      rw [htexact, hDeq]
      rw [Nat.sub_mul]
      simp [Nat.mul_comm]
    intro x hxmem
    have hbalpos : 0 < balancedPart ws
        (orderNormValuation T D f p x) := by
      unfold balancedPart total
      have hsub := total_sub_mem_pos (weights := ws)
        (w := orderNormValuation T D f p x) (by simpa [ws] using hm) hweights_pos
        (List.mem_map.mpr ⟨x, hxmem, rfl⟩)
      have hwpos := hweights_pos _
        (List.mem_map.mpr ⟨x, hxmem, rfl⟩)
      change 0 < min (orderNormValuation T D f p x)
        (ws.sum - orderNormValuation T D f p x)
      by_cases hmin : orderNormValuation T D f p x ≤
          ws.sum - orderNormValuation T D f p x
      · rw [min_eq_left hmin]
        exact hwpos
      · have hmin' : ws.sum - orderNormValuation T D f p x ≤
          orderNormValuation T D f p x := by omega
        rw [min_eq_right hmin']
        exact hsub
    have href := referenceMem_singleton_balanced
      (weights := ws) (w := orderNormValuation T D f p x)
      (List.mem_map.mpr ⟨x, hxmem, rfl⟩)
    have hsingle := singleton_extremizer_weight_ge
      (hE := by simpa [ws] using hExt)
      (hwref := href) (hposref := hbalpos)
      (ht := htE)
    exact hsingle
  exact ⟨hc_all, hfactor⟩

/-- Moving one occurrence from the left bin to the right bin preserves the
partition contract and updates the two sums by the moved weight. -/
theorem IsPartition.move_left_to_right
    {ws l r : List Nat} (hp : IsPartition ws l r) {w : Nat}
    (hw : w ∈ l) :
    ∃ l' r', IsPartition ws l' r' ∧ l'.sum + w = l.sum ∧ r'.sum = r.sum + w := by
  induction hp with
  | nil => simp at hw
  | @left w ws l r hp ih =>
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · refine ⟨l, w :: r, IsPartition.right hp, ?_, ?_⟩
        · simp only [List.sum_cons]
          omega
        · simp [List.sum_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      · rcases ih hw with ⟨l', r', hpart, hl, hr⟩
        refine ⟨w :: l', r', IsPartition.left hpart, ?_, ?_⟩
        · simp only [List.sum_cons]
          omega
        · exact hr
  | @right w ws l r hp ih =>
      rcases ih hw with ⟨l', r', hpart, hl, hr⟩
      refine ⟨l', w :: r', IsPartition.right hpart, hl, ?_⟩
      simp only [List.sum_cons]
      omega

/-- Moving every zero entry from the right bin to the left preserves the
partition minimum and leaves a strictly positive right bin. -/
theorem IsPartition.move_right_zeroes
    {ws l r : List Nat} (hp : IsPartition ws l r)
    (hz : ∀ w ∈ r, w = 0) :
    ∃ l' r', IsPartition ws l' r' ∧ l'.sum = l.sum ∧ r'.sum = r.sum ∧
      (∀ w ∈ r', 0 < w) := by
  induction hp with
  | nil => exact ⟨[], [], IsPartition.nil, by simp, by simp, by simp⟩
  | @left w ws l r hp ih =>
      have hz' : ∀ x ∈ r, x = 0 := by intro x hx; exact hz x (by simp [hx])
      rcases ih hz' with ⟨l',r',hs,hl,hr,hpos⟩
      refine ⟨w :: l',r',IsPartition.left hs,?_,hr, hpos⟩
      simp only [List.sum_cons]
      omega
  | @right w ws l r hp ih =>
      have hw0 : w = 0 := hz w (by simp)
      have hz' : ∀ x ∈ r, x = 0 := by intro x hx; exact hz x (by simp [hx])
      rcases ih hz' with ⟨l',r',hs,hl,hr,hpos⟩
      refine ⟨w :: l',r',IsPartition.left hs,?_,?_, hpos⟩
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons, hw0]
        simpa using hr

/-- Exact homogeneous one-below-threshold arithmetic.  This is a purely
combinatorial theorem and makes no field-theoretic existence claim. -/
theorem homogeneous_distance_one_below_threshold
    (m h : Nat) (hm : 3 ≤ m) (hh : 1 ≤ h) :
    actualDistance (List.replicate m (2*h + (2*(m-2)*h - 1))) ((m-1)*h)
      = (m-1)*h - 1 := by
  let x := (m - 1) * h
  let w := 2 * x - 1
  have hxm : 1 ≤ m - 1 := by omega
  have hx : 1 ≤ x := by
    dsimp [x]
    exact Nat.mul_pos (by omega) hh
  have hw : 2*h + (2*(m-2)*h - 1) = w := by
    dsimp [w, x]
    have hm2 : m - 2 + 1 = m - 1 := by omega
    have hhsum : (m - 2) * h + h = (m - 1) * h := by
      calc
        (m - 2) * h + h = (m - 2) * h + 1 * h := by simp
        _ = ((m - 2) + 1) * h := by rw [Nat.add_mul]
        _ = (m - 1) * h := by rw [hm2]
    have hmul : 2 * (m - 2) * h = 2 * ((m - 2) * h) := by ring
    rw [hmul]
    have hm2pos : 0 < m - 2 := by omega
    have hprodpos : 0 < (m - 2) * h := Nat.mul_pos hm2pos (by omega)
    have hsub : 2*h + (2*((m-2)*h)-1) = (2*h+2*((m-2)*h))-1 := by omega
    rw [hsub, ← Nat.mul_add]
    have : h + (m - 2) * h = (m - 1) * h := by omega
    rw [this]
  have hwpos : 0 < w := by dsimp [w]; omega
  have hxe : x ≤ w := by dsimp [w]; omega
  have hmem : referenceMem (List.replicate m w) w := by
    apply (referenceMem_replicate_iff m w w).mpr
    refine ⟨1, ?_, by simp⟩
    omega
  have hupper : actualDistance (List.replicate m w) x ≤ x - 1 := by
    apply le_trans (actualDistance_lower _ _ hmem)
    unfold absDiff
    have hdiff : w - x = x - 1 := by
      dsimp [w]
      omega
    simp [hxe, hdiff]
  have hnot : ∀ y, referenceMem (List.replicate m w) y → x - 1 ≤ absDiff x y := by
    intro y hy
    rcases (referenceMem_replicate_iff m w y).mp hy with ⟨j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst j
      have hx0 : ¬ x ≤ 0 := by omega
      unfold absDiff
      simp [hx0]
    · have hjpos : 1 ≤ j := by omega
      have hwy : w ≤ j * w := by
        have hmulj : 1 * w ≤ j * w := Nat.mul_le_mul_right w hjpos
        simpa using hmulj
      have hxy : x ≤ j * w := le_trans hxe hwy
      unfold absDiff
      rw [if_pos hxy]
      have hsub : w - x ≤ j * w - x := Nat.sub_le_sub_right hwy x
      have hdiff : w - x = x - 1 := by
        dsimp [w]
        omega
      rw [hdiff] at hsub
      exact hsub
  rcases actualDistance_attained (List.replicate m w) x with ⟨y,hy,heq⟩
  have hlower := hnot y hy
  have hres : actualDistance (List.replicate m w) x = x - 1 := by omega
  simpa [x, hw] using hres

end QpcMulti
