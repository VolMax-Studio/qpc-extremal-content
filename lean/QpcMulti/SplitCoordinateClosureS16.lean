import QpcMulti.SplitMixedAttainmentS15

namespace QpcMulti

/-! S0.16 coordinate-level closure.  The definitions in this file deliberately
    expose only coordinate hypotheses: no extremal distance or target content
    is included in the structural predicates. -/

def splitDepthS16 (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) : Nat :=
  splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x

def splitOneOrientationS16 (T D : Int) (p f : Nat) (s1 : Int)
    (xs : List QPair) : Prop :=
  (splitFirstTotal T D p f s1 xs = 0 ∧
      0 < splitSecondTotal T D p f s1 xs) ∨
  (splitSecondTotal T D p f s1 xs = 0 ∧
      0 < splitFirstTotal T D p f s1 xs)

def splitBothOrientationOrderedS16 (T D : Int) (p f h : Nat) (s1 : Int)
    (xs : List QPair) : Prop :=
  0 < splitFirstTotal T D p f s1 xs ∧
  0 < splitSecondTotal T D p f s1 xs ∧
  splitFirstTotal T D p f s1 xs ≤ splitSecondTotal T D p f s1 xs ∧
  (∃ y, splitRightFactors T D p f s1 xs = [y]) ∧
  splitFirstTotal T D p f s1 xs + 2*((xs.length - 2)*h) ≤
    splitSecondTotal T D p f s1 xs

def splitStructuralS16 (T D : Int) (p f h : Nat) (s1 : Int)
    (xs : List QPair) : Prop :=
  (∀ x ∈ xs,
    splitFactorContent p f x = h ∧
      2*((xs.length - 2)*h) ≤ splitDepthS16 T D p f s1 x) ∧
  (splitOneOrientationS16 T D p f s1 xs ∨
    splitBothOrientationOrderedS16 T D p f h s1 xs ∨
    splitBothOrientationOrderedS16 T D p f h (T-s1) xs)

theorem splitDepthS16_eq_bridge
    {T D : Int} {p f h : Nat} {s1 : Int} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : x ≠ ⟨0,0⟩) (hprim : locallyPrimitive p x)
    (hnorm : orderNorm T D f x ≠ 0) :
    orderNormValuation T D f p x =
      2 * splitFactorContent p f x + splitDepthS16 T D p f s1 x := by
  have H := split_factor_bridge_named (T := T) (D := D) (p := p) (f := f)
    (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs hx hprim hnorm
  have hv := H.2.1
  change QuadraticPowerContent.intVal p
      (qNorm T D (adapted f x)) = _ at hv
  change QuadraticPowerContent.intVal p
      (qNorm T D (adapted f x)) = _
  rw [splitDepthS16]
  omega

theorem split_depth_bound_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hc : ∀ x ∈ xs, splitFactorContent p f x = h)
    (hd : ∀ x ∈ xs, 2*((xs.length - 2)*h) ≤
      splitDepthS16 T D p f s1 x) :
    ∀ x ∈ xs, 2*((xs.length - 1)*h) ≤ orderNormValuation T D f p x := by
  intro x hxm
  have hv := splitDepthS16_eq_bridge (T := T) (D := D) (p := p)
    (f := f) (h := h) (s1 := s1) hp hf hh hdisc hs
    (hx x hxm) (hprim x hxm) (hnorm x hxm)
  rw [hc x hxm] at hv
  have hu := hd x hxm
  have hlenpos : 0 < xs.length := by
    cases xs with
    | nil => simp at hxm
    | cons z zs => simp
  have hlenpos' : 1 ≤ xs.length := hlenpos
  have hlen : xs.length - 1 = (xs.length - 2) + 1 := by omega
  have hrel : 2*((xs.length - 1)*h) =
      2*h + 2*((xs.length - 2)*h) := by
    rw [hlen, Nat.add_mul]
    ring
  rw [hrel]
  omega

private theorem sum_lower_of_nonempty_s16
    {q : Nat} {ws : List Nat} (hws : ∀ w ∈ ws, q ≤ w)
    (hne : ws ≠ []) : q ≤ ws.sum := by
  cases ws with
  | nil => contradiction
  | cons w ws =>
      have hw := hws w (by simp)
      exact le_trans hw (Nat.le_add_right w ws.sum)

private theorem sum_member_gap_s16
    {q r : Nat} {ws : List Nat} (hq : 0 < q)
    (hws : ∀ w ∈ ws, q ≤ w) (hr : r ∈ ws) :
    ws.sum = r ∨ r + q ≤ ws.sum := by
  induction ws with
  | nil => simp at hr
  | cons w ws ih =>
      simp only [List.mem_cons] at hr
      by_cases hwr : w = r
      · subst w
        by_cases htail : ws = []
        · left
          simp [htail]
        · have htailq : q ≤ ws.sum := sum_lower_of_nonempty_s16
            (fun z hz => hws z (by simp [hz])) htail
          right
          simp only [List.sum_cons]
          omega
      · have hr' : r ∈ ws := by
          rcases hr with h | h
          · exact (hwr h.symm).elim
          · exact h
        have hi := ih (fun z hz => hws z (by simp [hz])) hr'
        rcases hi with heq | hgap
        · right
          have hw := hws w (by simp)
          simp only [List.sum_cons]
          omega
        · right
          have hw := hws w (by simp)
          simp only [List.sum_cons]
          omega

private theorem partition_member_s16 {ws l r : List Nat}
    (hp : IsPartition ws l r) {w : Nat} (hw : w ∈ ws) :
    w ∈ l ∨ w ∈ r := by
  induction hp with
  | nil => simp at hw
  | left hp ih =>
      simp only [List.mem_cons] at hw ⊢
      rcases hw with rfl | hw
      · exact Or.inl (by simp)
      · rcases ih hw with hl | hr
        · exact Or.inl (by simp [hl])
        · exact Or.inr hr
  | right hp ih =>
      simp only [List.mem_cons] at hw ⊢
      rcases hw with rfl | hw
      · exact Or.inr (by simp)
      · rcases ih hw with hl | hr
        · exact Or.inl hl
        · exact Or.inr (by simp [hr])

private theorem partition_output_member_s16 {ws l r : List Nat}
    (hp : IsPartition ws l r) {w : Nat} (hw : w ∈ l ∨ w ∈ r) :
    w ∈ ws := by
  induction hp with
  | nil => simp at hw
  | left hp ih =>
      simp only [List.mem_cons] at hw ⊢
      rcases hw with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (ih (Or.inl h))
      · exact Or.inr (ih (Or.inr h))
  | right hp ih =>
      simp only [List.mem_cons] at hw ⊢
      rcases hw with h | (h | h)
      · exact Or.inr (ih (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (ih (Or.inr h))

private theorem reference_gap_of_min_weight_s16
    {ws : List Nat} {q t : Nat}
    (hq : 0 < q) (hws : ∀ w ∈ ws, q ≤ w)
    (hy : referenceMem ws t) :
    t = 0 ∨ q ≤ t := by
  rcases referenceMem_iff_partition_min.mp hy with ⟨l,r,hpart,hmin⟩
  by_cases hl : l = []
  · left
    have : t = 0 := by simpa [hl] using hmin.symm
    exact this
  · by_cases hr : r = []
    · left
      have : t = 0 := by simpa [hr] using hmin.symm
      exact this
    · right
      have hll := sum_lower_of_nonempty_s16
        (fun w hw => hws w (by
          exact partition_output_member_s16 hpart (Or.inl hw))) hl
      have hrr := sum_lower_of_nonempty_s16
        (fun w hw => hws w (by
          exact partition_output_member_s16 hpart (Or.inr hw))) hr
      rw [← hmin]
      exact (Nat.le_min).2 ⟨hll, hrr⟩

private theorem map_eq_replicate_s16 {α : Type} (g : α → Nat)
    (xs : List α) (h : Nat) (hall : ∀ x ∈ xs, g x = h) :
    xs.map g = List.replicate xs.length h := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hall x (by simp)
      have htail : ∀ y ∈ xs, g y = h := by
        intro y hy; exact hall y (by simp [hy])
      rw [List.map_cons, hx, ih htail]
      simp [List.replicate_succ]

private theorem distinguished_partition_gap_s16
    {ws l r : List Nat} {q R L t E : Nat}
    (hq : 0 < q) (hpart : IsPartition ws l r)
    (hweights : ∀ w ∈ ws, q ≤ w) (hR : R ∈ ws)
    (htotal : ws.sum = L + R) (hLR : L ≤ R)
    (hTL : L = t + E) (hqE : q = 2*E) :
    E ≤ absDiff t (min l.sum r.sum) := by
  have hcons := IsPartition.sum_conservation hpart
  rcases partition_member_s16 hpart hR with hL | hRside
  · have hgap := sum_member_gap_s16 hq
      (fun w hw => hweights w (partition_output_member_s16 hpart
        (Or.inl hw))) hL
    have hsum : l.sum + r.sum = L + R := by omega
    rcases hgap with heq | hlarge
    · have hother : r.sum = L := by omega
      have hmin : min l.sum r.sum = r.sum := by
        rw [min_eq_right]
        omega
      rw [hmin, hother, hTL]
      simp [absDiff]
    · have hother : r.sum ≤ t - E := by omega
      have hmin : min l.sum r.sum = r.sum := by
        rw [min_eq_right]
        omega
      rw [hmin]
      by_cases hle : t ≤ r.sum
      · have : r.sum = t := by omega
        exfalso
        have hEpos : 0 < E := by omega
        omega
      · rw [show absDiff t r.sum = t - r.sum by simp [absDiff, hle]]
        omega
  · have hgap := sum_member_gap_s16 hq
      (fun w hw => hweights w (partition_output_member_s16 hpart
        (Or.inr hw))) hRside
    have hsum : l.sum + r.sum = L + R := by omega
    rcases hgap with heq | hlarge
    · have hother : l.sum = L := by omega
      have hmin : min l.sum r.sum = l.sum := by
        rw [min_eq_left]
        omega
      rw [hmin, hother, hTL]
      simp [absDiff]
    · have hother : l.sum ≤ t - E := by omega
      have hmin : min l.sum r.sum = l.sum := by
        rw [min_eq_left]
        omega
      rw [hmin]
      by_cases hle : t ≤ l.sum
      · have : l.sum = t := by omega
        exfalso
        have hEpos : 0 < E := by omega
        omega
      · rw [show absDiff t l.sum = t - l.sum by simp [absDiff, hle]]
        omega

theorem split_one_orientation_sufficiency_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hc : ∀ x ∈ xs, splitFactorContent p f x = h)
    (hd : ∀ x ∈ xs, 2*((xs.length - 2)*h) ≤
      splitDepthS16 T D p f s1 x)
    (hcase : splitOneOrientationS16 T D p f s1 xs) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h := by
  let ws := xs.map (orderNormValuation T D f p)
  let t := orderContentVal p (orderProduct T D f xs)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  have hprodNz : orderProduct T D f xs ≠ ⟨0,0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hCbridge := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hD : D0 = xs.length*h := by
    have hmap := map_eq_replicate_s16 (splitFactorContent p f) xs h hc
    simp [D0, splitContentTotal, hmap, List.sum_replicate]
  have hmin : min (splitFirstTotal T D p f s1 xs)
      (splitSecondTotal T D p f s1 xs) = 0 := by
    rcases hcase with ⟨hA0, hB⟩ | ⟨hB0, hA⟩
    · simp [hA0]
    · simp [hB0]
  have hCeq : C = D0 := by
    have hmin' : min (xs.map (splitFirstResidual T D p f s1)).sum
        (xs.map (splitSecondResidual T D p f s1)).sum = 0 := by
      simpa [splitFirstTotal, splitSecondTotal] using hmin
    rw [hmin'] at hCbridge
    simpa [C, D0, splitContentTotal] using hCbridge
  have hdecomp := split_weight_sum_decomposition (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1i := s1) xs hp hf hh hdisc hs hx hprim hnorm
  have hVtotal : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) = ws.sum := by
    have hvsum := orderNormValuation_product_add hp hnorm
    change QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      (xs.map (fun x => QuadraticPowerContent.intVal p
        (qNorm T D (adapted f x)))).sum
    exact hvsum
  have hpositive : 0 < (xs.map (splitFirstResidual T D p f s1)).sum +
      (xs.map (splitSecondResidual T D p f s1)).sum := by
    rcases hcase with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;>
      simp only [splitFirstTotal, splitSecondTotal] at hA hB ⊢ <;> omega
  have hVgt : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) > 2*C := by
    rw [hVtotal]
    have hdecomp' : ws.sum = 2*D0 +
        (xs.map (splitFirstResidual T D p f s1)).sum +
        (xs.map (splitSecondResidual T D p f s1)).sum := by
      change (xs.map (splitFactorWeight T D p f)).sum = _
      simpa [ws, D0, splitContentTotal] using hdecomp
    rw [hdecomp', hCeq]
    omega
  have htexact : t = C - h := by
    have hexact := norm_excess_forces_exact_defect_general hp hf hprodNz
      (orderProduct_norm_ne_zero hnorm) hVgt
    dsimp [t, C] at hexact ⊢
    rw [hh] at hexact
    omega
  have hupper := split_one_orientation_concrete (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1 := s1) xs (by omega)
    hp hf hh hdisc hs hx hprim hnorm hcase
  have ht_eq : t = (xs.length - 1)*h := by
    rw [htexact, hCeq, hD]
    simp [Nat.sub_mul]
  have hweights : ∀ w ∈ ws, 2*((xs.length - 1)*h) ≤ w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxm, rfl⟩
    exact split_depth_bound_s16 xs (by omega) hp hf hh hdisc hs hx hprim hnorm hc hd x hxm
  have hdist_lower : (xs.length - 1)*h ≤ actualDistance ws t := by
    obtain ⟨y, hy, hya⟩ := actualDistance_attained ws t
    have hEpos0 : 0 < (xs.length - 1)*h :=
      Nat.mul_pos (by omega) hhpos
    have hEpos : 0 < 2*((xs.length - 1)*h) := by omega
    have hycase := reference_gap_of_min_weight_s16
      (q := 2*((xs.length - 1)*h)) hEpos hweights hy
    rw [ht_eq] at hya ⊢
    rcases hycase with rfl | hypos
    · have habs : absDiff ((xs.length - 1)*h) 0 =
          (xs.length - 1)*h := by simp [absDiff]
      rw [habs] at hya
      omega
    · have hgt : (xs.length - 1)*h ≤ y := by omega
      have habs : absDiff ((xs.length - 1)*h) y =
          y - (xs.length - 1)*h := by simp [absDiff, hgt]
      rw [habs] at hya
      omega
  apply Nat.le_antisymm
  · simpa [ws] using hupper
  · simpa [ws, t] using hdist_lower

theorem split_both_orientation_sufficiency_ordered_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hc : ∀ x ∈ xs, splitFactorContent p f x = h)
    (hd : ∀ x ∈ xs, 2*((xs.length - 2)*h) ≤
      splitDepthS16 T D p f s1 x)
    (hstruct : splitBothOrientationOrderedS16 T D p f h s1 xs) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h := by
  rcases hstruct with ⟨hA, hB, hAB, ⟨y, hyr⟩, hBbound⟩
  let ws := xs.map (orderNormValuation T D f p)
  let t := orderContentVal p (orderProduct T D f xs)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  let A0 := splitFirstTotal T D p f s1 xs
  let B0 := splitSecondTotal T D p f s1 xs
  let L := splitLeftWeightTotal T D p f s1 xs
  let R := splitRightWeightTotal T D p f s1 xs
  have hprodNz : orderProduct T D f xs ≠ ⟨0,0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hmap := map_eq_replicate_s16 (splitFactorContent p f) xs h hc
  have hD : D0 = xs.length*h := by
    simp [D0, splitContentTotal, hmap, List.sum_replicate]
  have hbridge := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hCformula : C = D0 + A0 := by
    have hcf : C = D0 + min A0 B0 := by
      simpa [C, D0, A0, B0, splitContentTotal, splitFirstTotal,
        splitSecondTotal] using hbridge
    rw [Nat.min_eq_left hAB] at hcf
    exact hcf
  have hpart := split_orientation_partition T D p f s1 xs
  have hpartC := split_content_partition T D p f s1 xs
  have hCLCR := IsPartition.sum_conservation hpartC
  have hrightC : ((splitRightFactors T D p f s1 xs).map
      (splitFactorContent p f)).sum = h := by
    rw [hyr]
    simp [hc y (by
      have hy : y ∈ splitRightFactors T D p f s1 xs := by rw [hyr]; simp
      exact (List.mem_filter.mp hy).1)]
  have hCL : ((splitLeftFactors T D p f s1 xs).map
      (splitFactorContent p f)).sum = (xs.length - 1)*h := by
    have hsums := hCLCR
    have hD' : (xs.map (splitFactorContent p f)).sum = xs.length*h := by
      rw [hmap]
      simp [List.sum_replicate]
    have hsums' : ((splitLeftFactors T D p f s1 xs).map
        (splitFactorContent p f)).sum + h = xs.length*h := by
      simpa [hrightC, hmap, List.sum_replicate] using hsums
    have hnm : 1 ≤ xs.length := by omega
    have hEq : (xs.length - 1)*h + h = xs.length*h := by
      have hlen : xs.length = (xs.length - 1) + 1 := by omega
      rw [hlen, Nat.add_mul]
      simp
    have hsub : (xs.length - 1)*h = xs.length*h - h :=
      Nat.eq_sub_of_add_eq hEq
    omega
  have hLformula : L = 2*((xs.length - 1)*h) + A0 := by
    have hl := split_left_weight_sum (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
    have hla := split_left_first_total T D p f s1 xs
    simpa [L, A0, splitLeftWeightTotal, splitLeftContentTotal,
      splitFirstTotal, hla, hCL] using hl
  have hRformula : R = 2*h + B0 := by
    have hr := split_right_weight_sum (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
    have hrb := split_right_second_total xs hp hf hh hdisc hs hx hprim hnorm
    simpa [R, B0, splitRightWeightTotal, splitRightContentTotal,
      splitSecondTotal, hrb, hrightC] using hr
  have hdecomp := split_weight_sum_decomposition (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1i := s1) xs hp hf hh hdisc hs hx hprim hnorm
  have hVtotal : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) = ws.sum := by
    have hvsum := orderNormValuation_product_add hp hnorm
    change QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      (xs.map (fun x => QuadraticPowerContent.intVal p
        (qNorm T D (adapted f x)))).sum
    exact hvsum
  have hVgt : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) > 2*C := by
    rw [hVtotal]
    have hdecomp' : ws.sum = 2*D0 + A0 + B0 := by
      change (xs.map (splitFactorWeight T D p f)).sum = _
      simpa [ws, D0, A0, B0, splitContentTotal, splitFirstTotal,
        splitSecondTotal] using hdecomp
    rw [hdecomp', hCformula]
    have hUbase : 0 < (xs.length - 2)*h :=
      Nat.mul_pos (by omega) hhpos
    have hUpos : 0 < 2*((xs.length - 2)*h) :=
      Nat.mul_pos (by omega) hUbase
    have hBbound' : A0 + 2*((xs.length - 2)*h) ≤ B0 := by
      simpa [A0, B0] using hBbound
    have hBA : A0 < B0 := by omega
    have hgoal : 2*(D0 + A0) < 2*D0 + A0 + B0 := by omega
    exact hgoal
  have htexact : t = C - h := by
    have hexact := norm_excess_forces_exact_defect_general hp hf hprodNz
      (orderProduct_norm_ne_zero hnorm) hVgt
    dsimp [t, C] at hexact ⊢
    rw [hh] at hexact
    omega
  have htformula : t = (xs.length - 1)*h + A0 := by
    rw [htexact, hCformula, hD]
    have hnm : 1 ≤ xs.length := by omega
    have hle : h ≤ xs.length*h := by
      calc h = 1*h := by simp
        _ ≤ xs.length*h := Nat.mul_le_mul_right h hnm
    calc
      xs.length*h + A0 - h = xs.length*h - h + A0 :=
        Nat.sub_add_comm hle
      _ = (xs.length - 1)*h + A0 := by
        rw [Nat.sub_mul]
        simp
  have hLtarget : L = t + (xs.length - 1)*h := by
    rw [hLformula, htformula]
    omega
  have hRgeL : L ≤ R := by
    rw [hLformula, hRformula]
    have hBbound' : A0 + 2*((xs.length - 2)*h) ≤ B0 := by
      simpa [A0, B0] using hBbound
    have hlen : xs.length - 1 = (xs.length - 2) + 1 := by omega
    have hid : 2*h + 2*((xs.length - 2)*h) =
        2*((xs.length - 1)*h) := by
      rw [hlen, Nat.add_mul]
      ring
    omega
  have hq : 0 < 2*((xs.length - 1)*h) := by
    have hEpos : 0 < (xs.length - 1)*h :=
      Nat.mul_pos (by omega) hhpos
    exact Nat.mul_pos (by omega) hEpos
  have hweights : ∀ w ∈ ws, 2*((xs.length - 1)*h) ≤ w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxm, rfl⟩
    exact split_depth_bound_s16 xs (by omega) hp hf hh hdisc hs hx hprim hnorm hc hd x hxm
  have hRval : R = splitFactorWeight T D p f y := by
    calc
      R = ((splitRightFactors T D p f s1 xs).map
        (splitFactorWeight T D p f)).sum := rfl
      _ = ([y].map (splitFactorWeight T D p f)).sum := by rw [hyr]
      _ = splitFactorWeight T D p f y := by simp
  have hyxs : y ∈ xs := by
    have hy' : y ∈ splitRightFactors T D p f s1 xs := by rw [hyr]; simp
    exact (List.mem_filter.mp hy').1
  have hRmem : R ∈ ws := by
    rw [hRval]
    apply partition_output_member_s16 hpart
    right
    apply List.mem_map.mpr
    refine ⟨y, ?_, rfl⟩
    rw [hyr]
    simp
  have htotal : ws.sum = L + R := by
    have hcst := IsPartition.sum_conservation hpart
    dsimp [ws, L, R, splitLeftWeightTotal, splitRightWeightTotal] at hcst ⊢
    exact hcst.symm
  have hdist_lower : (xs.length - 1)*h ≤ actualDistance ws t := by
    obtain ⟨z, hz, hza⟩ := actualDistance_attained ws t
    rcases referenceMem_iff_partition_min.mp hz with ⟨l,r,hp0,hmin⟩
    have hg := distinguished_partition_gap_s16 hq hp0 hweights hRmem
      htotal hRgeL hLtarget (by rfl)
    rw [hmin] at hg
    rw [hza]
    exact hg
  have hupper := concrete_split_upper xs (by omega) hp hf hh hdisc hs hx hprim hnorm
  apply Nat.le_antisymm
  · simpa [ws, t] using hupper
  · simpa [ws, t] using hdist_lower

theorem splitDepthS16_swap_s14
    (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) :
    splitDepthS16 T D p f (T-s1) x = splitDepthS16 T D p f s1 x := by
  simp [splitDepthS16, splitFirstResidual_swap_s14,
    splitSecondResidual_swap_s14, Nat.add_comm]

theorem split_structural_necessity_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    splitStructuralS16 T D p f h s1 xs := by
  have H := concrete_split_extremizer_threshold_s14 xs (by omega) hhpos hp hf hh
    hdisc hs hx hprim hnorm hExt
  have hfac : ∀ x ∈ xs,
      splitFactorContent p f x = h ∧
        2*((xs.length - 2)*h) ≤ splitDepthS16 T D p f s1 x := by
    intro x hxm
    have hx0 := H.1 x hxm
    exact ⟨hx0.1, by simpa [splitDepthS16] using hx0.2.1⟩
  refine ⟨hfac, ?_⟩
  by_cases hApos : 0 < splitFirstTotal T D p f s1 xs
  · by_cases hBpos : 0 < splitSecondTotal T D p f s1 xs
    · have Hboth := split_both_orientation_equality_structure_unordered_s15 xs hm hhpos hp hf hh
        hdisc hs hx hprim hnorm hApos hBpos hExt
      rcases Hboth with Hle | Hge
      · exact Or.inr (Or.inl ⟨hApos, hBpos, Hle.1,
          Hle.2.2.1, Hle.2.2.2.1⟩)
      · have hA2 : 0 < splitFirstTotal T D p f (T-s1) xs := by
          rw [splitFirstTotal_swap_s14]
          exact hBpos
        have hB2 : 0 < splitSecondTotal T D p f (T-s1) xs := by
          rw [splitSecondTotal_swap_s14]
          exact hApos
        have hAB2 : splitFirstTotal T D p f (T-s1) xs ≤
            splitSecondTotal T D p f (T-s1) xs := by
          rw [splitFirstTotal_swap_s14, splitSecondTotal_swap_s14]
          exact Hge.1
        exact Or.inr (Or.inr ⟨hA2, hB2, hAB2,
          Hge.2.2.1, Hge.2.2.2.1⟩)
    · have hB0 : splitSecondTotal T D p f s1 xs = 0 :=
        Nat.eq_zero_of_not_pos hBpos
      exact Or.inl (show splitOneOrientationS16 T D p f s1 xs from
        Or.inr ⟨hB0, hApos⟩)
  · have hA0 : splitFirstTotal T D p f s1 xs = 0 :=
      Nat.eq_zero_of_not_pos hApos
    by_cases hBpos : 0 < splitSecondTotal T D p f s1 xs
    · exact Or.inl (show splitOneOrientationS16 T D p f s1 xs from
        Or.inl ⟨hA0, hBpos⟩)
    · have hB0 : splitSecondTotal T D p f s1 xs = 0 :=
        Nat.eq_zero_of_not_pos hBpos
      have hz := split_zero_residual_le_h_s14 xs (by omega) hp hf hh hdisc hs
        hx hprim hnorm hA0 hB0
      have hz' : (xs.length - 1)*h ≤ h := by
        simpa [hExt] using hz
      have hmul : h < (xs.length - 1)*h := by
        have hnm : 1 < xs.length - 1 := by omega
        simpa using Nat.mul_lt_mul_of_pos_right hnm hhpos
      exact (Nat.not_le_of_gt hmul hz').elim

theorem split_structural_sufficiency_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hstruct : splitStructuralS16 T D p f h s1 xs) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h := by
  rcases hstruct with ⟨hfac, hreg⟩
  have hc : ∀ x ∈ xs, splitFactorContent p f x = h := by
    intro x hxm; exact (hfac x hxm).1
  have hd : ∀ x ∈ xs, 2*((xs.length - 2)*h) ≤
      splitDepthS16 T D p f s1 x := by
    intro x hxm; exact (hfac x hxm).2
  rcases hreg with hone | hboth
  · exact split_one_orientation_sufficiency_s16 xs hm hhpos hp hf hh hdisc hs
      hx hprim hnorm hc hd hone
  · rcases hboth with hordered | hswapped
    · exact split_both_orientation_sufficiency_ordered_s16 xs hm hhpos hp hf hh
        hdisc hs hx hprim hnorm hc hd hordered
    · have hs2 : (p : Int) ∣ (T-s1)^2 - T*(T-s1) + D :=
        split_root_swap_s14 hs
      have hd2 : ∀ x ∈ xs, 2*((xs.length - 2)*h) ≤
          splitDepthS16 T D p f (T-s1) x := by
        intro x hxm
        simpa [splitDepthS16, splitFirstResidual_swap_s14,
          splitSecondResidual_swap_s14, Nat.add_comm] using hd x hxm
      exact split_both_orientation_sufficiency_ordered_s16 xs hm hhpos hp hf hh
        hdisc hs2 hx hprim hnorm hc hd2 hswapped

theorem split_extremizer_characterization_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h ↔
      splitStructuralS16 T D p f h s1 xs := by
  constructor
  · intro hExt
    exact split_structural_necessity_s16 xs hm hhpos hp hf hh hdisc hs hx hprim hnorm hExt
  · intro hstruct
    exact split_structural_sufficiency_s16 xs hm hhpos hp hf hh hdisc hs hx hprim hnorm hstruct

private theorem mixed_norm_sum_lower_ordered_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA : 0 < splitFirstTotal T D p f s1 xs)
    (hB : 0 < splitSecondTotal T D p f s1 xs)
    (hAB : splitFirstTotal T D p f s1 xs ≤
      splitSecondTotal T D p f s1 xs)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    4*((xs.length - 1)*(xs.length - 1)*h) ≤
      (xs.map (orderNormValuation T D f p)).sum := by
  let U := 2*((xs.length - 2)*h)
  let A0 := splitFirstTotal T D p f s1 xs
  let B0 := splitSecondTotal T D p f s1 xs
  let ws := xs.map (orderNormValuation T D f p)
  have H := split_both_orientation_equality_structure_s15 xs hm hhpos hp hf hh
    hdisc hs hx hprim hnorm hA hB hAB hExt
  have hper := H.1
  obtain ⟨y, hsingleton⟩ := H.2.1
  have hBbound : A0 + U ≤ B0 := by
    simpa [A0, B0, U] using H.2.2.1
  have hpart := split_orientation_partition T D p f s1 xs
  have hleftU : ∀ x ∈ splitLeftFactors T D p f s1 xs,
      U ≤ splitFirstResidual T D p f s1 x := by
    intro x hxm
    have hxs := (List.mem_filter.mp hxm).1
    have hpos : 0 < splitFirstResidual T D p f s1 x := by
      simpa [splitFirstPositiveBool] using (List.mem_filter.mp hxm).2
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxs) (hprim x hxs) (hnorm x hxs)
    have hu2 : splitSecondResidual T D p f s1 x = 0 := by omega
    have hdepth := (hper x hxs).2.1
    dsimp [U]
    omega
  have hleftsum : A0 =
      ((splitLeftFactors T D p f s1 xs).map
        (splitFirstResidual T D p f s1)).sum := by
    symm
    exact split_left_first_total T D p f s1 xs
  have hleftbound : (xs.length - 1)*U ≤ A0 := by
    have hsump := sum_ge_length_mul_s14
      (ws := (splitLeftFactors T D p f s1 xs).map
        (splitFirstResidual T D p f s1))
      (q := U) (by
        intro w hw
        rcases List.mem_map.mp hw with ⟨x, hxm, rfl⟩
        exact hleftU x hxm)
    have hlen : (splitLeftFactors T D p f s1 xs).length +
        (splitRightFactors T D p f s1 xs).length = xs.length := by
      simpa using isPartition_length_conservation hpart
    have hrightlen : (splitRightFactors T D p f s1 xs).length = 1 := by
      rw [hsingleton]
      simp
    have hleftlenW :
        ((splitLeftFactors T D p f s1 xs).map
          (splitFactorWeight T D p f)).length = xs.length - 1 := by
      have hleftlen0 : (splitLeftFactors T D p f s1 xs).length = xs.length - 1 := by
        rw [hsingleton] at hlen
        simp at hlen
        omega
      simpa using hleftlen0
    have hleftlen : (splitLeftFactors T D p f s1 xs).length = xs.length - 1 := by
      simpa using hleftlenW
    rw [← hleftsum] at hsump
    simpa [List.length_map, hleftlen] using hsump
  have hBlower : xs.length*U ≤ B0 := by
    have hUpos : 0 < U := by
      dsimp [U]
      exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hhpos)
    have htmp : (xs.length - 1)*U + U = xs.length*U := by
      have hlen : xs.length = (xs.length - 1)+1 := by omega
      rw [hlen, Nat.add_mul]
      simp [Nat.mul_add]
    rw [← htmp]
    omega
  have hdecomp := split_weight_sum_decomposition (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1i := s1) xs hp hf hh hdisc hs hx hprim hnorm
  have hmapc : xs.map (splitFactorContent p f) = List.replicate xs.length h := by
    apply map_eq_replicate_s16
    intro x hxm
    exact (hper x hxm).1
  have hsum : ws.sum = 2*(xs.length*h) + A0 + B0 := by
    change (xs.map (splitFactorWeight T D p f)).sum = _
    simpa [ws, A0, B0, hmapc, splitFactorContent, splitFirstTotal,
      splitSecondTotal, List.sum_replicate] using hdecomp
  have hA_lb : (xs.length - 1)*U ≤ A0 := hleftbound
  have hB_lb : xs.length*U ≤ B0 := hBlower
  have htarget : 4*((xs.length - 1)*(xs.length - 1)*h) =
      2*(xs.length*h) + 2*((xs.length - 1)*U) + U := by
    dsimp [U]
    let k := xs.length - 2
    have hk1 : xs.length - 1 = k + 1 := by
      dsimp [k]
      omega
    have hk0 : xs.length = k + 2 := by
      dsimp [k]
      omega
    have hk2 : xs.length - 2 = k := by rfl
    have heq : 4*((k+1)*(k+1)*h) =
        2*((k+2)*h) + 2*((k+1)*(2*(k*h))) + 2*(k*h) := by
      ring
    have he1 : 4*((xs.length - 1)*(xs.length - 1)*h) =
        4*((k+1)*(k+1)*h) := by rw [hk1]
    have he2 : 2*((k+2)*h) = 2*(xs.length*h) := by rw [hk0]
    have he3 : 2*((k+1)*(2*(k*h))) =
        2*((xs.length - 1)*(2*((xs.length - 2)*h))) := by
      rw [hk1, hk2]
    have he4 : 2*(k*h) = 2*((xs.length - 2)*h) := by rw [hk2]
    omega
  rw [hsum]
  calc
    4*((xs.length - 1)*(xs.length - 1)*h) =
        2*(xs.length*h) + 2*((xs.length - 1)*U) + U := htarget
    _ ≤ 2*(xs.length*h) + A0 + B0 := by omega

theorem mixed_extremizer_total_norm_lower_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA : 0 < splitFirstTotal T D p f s1 xs)
    (hB : 0 < splitSecondTotal T D p f s1 xs)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    4*((xs.length - 1)*(xs.length - 1)*h) ≤
      (xs.map (orderNormValuation T D f p)).sum := by
  by_cases hAB : splitFirstTotal T D p f s1 xs ≤
      splitSecondTotal T D p f s1 xs
  · exact mixed_norm_sum_lower_ordered_s16 xs hm hhpos hp hf hh hdisc hs hx hprim hnorm
      hA hB hAB hExt
  · have hBA : splitSecondTotal T D p f s1 xs ≤
        splitFirstTotal T D p f s1 xs := Nat.le_of_not_ge hAB
    have hs2 : (p : Int) ∣ (T-s1)^2 - T*(T-s1) + D := split_root_swap_s14 hs
    have hA2 : 0 < splitFirstTotal T D p f (T-s1) xs := by
      rw [splitFirstTotal_swap_s14]
      exact hB
    have hB2 : 0 < splitSecondTotal T D p f (T-s1) xs := by
      rw [splitSecondTotal_swap_s14]
      exact hA
    have hAB2 : splitFirstTotal T D p f (T-s1) xs ≤
        splitSecondTotal T D p f (T-s1) xs := by
      rw [splitFirstTotal_swap_s14, splitSecondTotal_swap_s14]
      exact hBA
    exact mixed_norm_sum_lower_ordered_s16 xs hm hhpos hp hf hh hdisc hs2 hx hprim hnorm
      hA2 hB2 hAB2 hExt

theorem split_extremizer_aggregate_lower_s16
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    2 * xs.length * ((xs.length - 1)*h) ≤
      (xs.map (orderNormValuation T D f p)).sum := by
  exact aggregate_split_extremizer_sum_s14 xs hm hhpos hp hf hh hdisc hs
    hx hprim hnorm hExt

theorem mixed_extremizer_total_norm_attained_s16
    {T D : Int} {p f h m : Nat} {s1 : Int}
    (hm : 3 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D) :
    ∃ w : MixedExtremizerWitness T D p f h m s1,
      (w.factors.map (orderNormValuation T D f p)).sum =
        4*((m-1)*(m-1)*h) := by
  obtain ⟨w⟩ := mixed_split_attainment_s15 hm hhpos hp hf hh hdisc hs
  refine ⟨w, ?_⟩
  have hw := mixed_split_closed_form_s15 w hm
  rw [hw.2]
  simp [List.sum_append, List.sum_replicate]
  have hm2 : m = (m-2)+2 := by omega
  have hm1 : m-1 = (m-2)+1 := by omega
  let k := m-2
  have hk0 : m = k+2 := by simpa [k] using hm2
  have hk1 : m-1 = k+1 := by simpa [k] using hm1
  have hpoly :
      (m-1)*(2*((m-1)*h)) + (m-1)*(2*((m-1)*h)) =
        4*((m-1)*(m-1)*h) := by
    ring
  exact hpoly

theorem split_extremizer_aggregate_attained_s16
    {T D : Int} {p f h m : Nat} {s1 : Int}
    (hm : 3 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D) :
    ∃ w : HomogeneousSplitWitness T D p f h m (2*(m-2)*h),
      (w.factors.map (orderNormValuation T D f p)).sum =
        2*m*((m-1)*h) := by
  let U : Nat := 2*(m-2)*h
  have hU : max 1 U ≤ U := by
    have hUpos : 1 ≤ U := by
      dsimp [U]
      have : 0 < 2*(m-2)*h := by
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hhpos
      omega
    rw [max_eq_right hUpos]
  obtain ⟨w⟩ := homogeneous_split_attainment_with_witness
    (T:=T) (D:=D) (p:=p) (f:=f) (h:=h) (m:=m) (U:=U)
    (s1:=s1) (by omega) hhpos hp hf hh hdisc hs hU
  refine ⟨w, ?_⟩
  rw [w.weights]
  simp [List.sum_replicate]
  dsimp [U]
  let k := m-2
  have hk0 : m = k+2 := by dsimp [k]; omega
  have hk1 : m-1 = k+1 := by dsimp [k]; omega
  have hk2 : m-2 = k := by rfl
  have he1 : m*(2*h + 2*(m-2)*h) =
      (k+2)*(2*h+2*k*h) := by
    calc
      m*(2*h + 2*(m-2)*h) = (k+2)*(2*h + 2*(m-2)*h) := by rw [hk0]
      _ = (k+2)*(2*h + 2*k*h) := by rw [hk2]
  have he2 : 2*m*((m-1)*h) =
      2*(k+2)*((k+1)*h) := by
    calc
      2*m*((m-1)*h) = 2*(k+2)*((m-1)*h) := by rw [hk0]
      _ = 2*(k+2)*((k+1)*h) := by rw [hk1]
  have hring : (k+2)*(2*h+2*k*h) = 2*(k+2)*((k+1)*h) := by ring
  omega

theorem homogeneous_actual_extremizer_iff_s16
    {T D : Int} {p f h m u : Nat} {s1 r : Int}
    (hm : 3 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hrne : quadF T D r ≠ 0)
    (hrv : QuadraticPowerContent.intVal p (quadF T D r) = u) :
    actualDistance ((homogeneousFactors m f r).map
      (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f (homogeneousFactors m f r))) =
        (m-1)*h ↔ 2*(m-2)*h ≤ u := by
  let x : QPair := homogeneousWitness f r
  let xs : List QPair := homogeneousFactors m f r
  have hlen : xs.length = m := by simp [xs, homogeneousFactors]
  have hx0 : x ≠ ⟨0,0⟩ := by
    dsimp [x]
    exact homogeneous_witness_nonzero f r
  have hnormx : orderNorm T D f x ≠ 0 := by
    dsimp [x]
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hrne
  have hprimx : locallyPrimitive p x := by
    dsimp [x, locallyPrimitive, content, homogeneousWitness]
    intro hdiv
    have hdiv' : (p : Int) ∣ (1 : Int) := by
      simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hdiv
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdiv'))
  have hcx : ambientContentVal p f x = h := by
    dsimp [x]
    exact homogeneous_factor_content_eq hf hh r
  have hvx : orderNormValuation T D f p x = 2*h + u := by
    dsimp [x]
    exact homogeneous_factor_valuation_eq hp hf hh hrne hrv
  have hbridge := split_factor_bridge_named (T := T) (D := D) (p := p)
    (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs hx0 hprimx hnormx
  let u1 := splitFirstResidual T D p f s1 x
  let u2 := splitSecondResidual T D p f s1 x
  have hu : u1 + u2 = u := by
    have hval : orderNormValuation T D f p x =
        2 * ambientContentVal p f x + u1 + u2 := by
      simpa [u1, u2, splitFactorContent, splitFactorWeight] using hbridge.2.1
    rw [hcx, hvx] at hval
    omega
  have hu0 : u1 = 0 ∨ u2 = 0 := hbridge.2.2.1
  have hxs : ∀ y ∈ xs, y ≠ ⟨0,0⟩ := by
    intro y hy
    have hyx : y = x := by
      simpa [xs, x] using (List.mem_replicate.mp hy).2
    simpa [hyx] using hx0
  have hprim : ∀ y ∈ xs, locallyPrimitive p y := by
    intro y hy
    have hyx : y = x := by
      simpa [xs, x] using (List.mem_replicate.mp hy).2
    simpa [hyx] using hprimx
  have hnorm : ∀ y ∈ xs, orderNorm T D f y ≠ 0 := by
    intro y hy
    have hyx : y = x := by
      simpa [xs, x] using (List.mem_replicate.mp hy).2
    simpa [hyx] using hnormx
  constructor
  · intro hExt
    have hExt' : actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h := by
      change actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = (m - 1)*h at hExt
      rw [hlen]
      exact hExt
    have hsNec := split_structural_necessity_s16 xs (by rw [hlen]; exact hm) hhpos hp hf hh hdisc hs
      hxs hprim hnorm hExt'
    have hm0 : m ≠ 0 := by omega
    have honefac := hsNec.1 x (by simp [xs, homogeneousFactors, x, hm0])
    have hdepth := honefac.2
    have hdepthx : splitDepthS16 T D p f s1 x = u := by
      dsimp [splitDepthS16, u1, u2]
      exact hu
    rw [hdepthx] at hdepth
    rw [hlen] at hdepth
    simpa [Nat.mul_assoc] using hdepth
  · intro huThreshold
    have hthreshold : 2*((xs.length - 2)*h) ≤ u := by
      rw [hlen]
      simpa [Nat.mul_assoc] using huThreshold
    have hfac : ∀ y ∈ xs,
        splitFactorContent p f y = h ∧
          2*((xs.length - 2)*h) ≤ splitDepthS16 T D p f s1 y := by
      intro y hy
      have hyx : y = x := by
        simpa [xs, x] using (List.mem_replicate.mp hy).2
      constructor
      · rw [hyx]
        change ambientContentVal p f x = h
        exact hcx
      · have hdepthx : splitDepthS16 T D p f s1 x = u := by
          dsimp [splitDepthS16, u1, u2]
          exact hu
        rw [hyx, hdepthx]
        exact hthreshold
    have hone : splitOneOrientationS16 T D p f s1 xs := by
      have hu_pos : 0 < u := by
        have hm2pos : 0 < m-2 := by omega
        have hbase : 0 < 2*(m-2)*h := by
          exact Nat.mul_pos (Nat.mul_pos (by omega) hm2pos) hhpos
        exact lt_of_lt_of_le hbase huThreshold
      have hA : splitFirstTotal T D p f s1 xs = m*u1 := by
        simp [xs, homogeneousFactors, splitFirstTotal, u1, x, List.sum_replicate]
      have hB : splitSecondTotal T D p f s1 xs = m*u2 := by
        simp [xs, homogeneousFactors, splitSecondTotal, u2, x, List.sum_replicate]
      rcases hu0 with hz1 | hz2
      · left
        constructor
        · rw [hA, hz1]
          simp
        · rw [hB]
          have hu2pos : 0 < u2 := by omega
          exact Nat.mul_pos (by omega) hu2pos
      · right
        constructor
        · rw [hB, hz2]
          simp
        · rw [hA]
          have hu1pos : 0 < u1 := by omega
          exact Nat.mul_pos (by omega) hu1pos
    have hres := split_structural_sufficiency_s16 xs (by rw [hlen]; exact hm) hhpos hp hf hh hdisc hs
      hxs hprim hnorm ⟨hfac, Or.inl hone⟩
    rw [hlen] at hres
    exact hres

end QpcMulti
