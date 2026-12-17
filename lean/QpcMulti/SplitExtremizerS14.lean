import QpcMulti.SplitExtremizerThreshold

namespace QpcMulti

 theorem orderMul_comm_s14 (T D : Int) (f : Nat) (x y : QPair) :
    orderMul T D f x y = orderMul T D f y x := by
  cases x; cases y
  simp only [orderMul]
  congr 1 <;> ring

 theorem orderMul_coord_identities_s14 (T D : Int) (f : Nat)
    (x y : QPair) :
    let z := orderMul T D f x y
    (x.a + T * (f : Int) * x.b) * z.a + D * (f : Int)^2 * x.b * z.b =
        orderNorm T D f x * y.a ∧
    -x.b * z.a + x.a * z.b = orderNorm T D f x * y.b := by
  cases x; cases y
  simp only [orderMul, orderNorm, adapted, qNorm]
  constructor <;> ring

 theorem orderContentVal_mul_le_left_s14
    {T D : Int} {p f : Nat} {x y : QPair}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hx : x ≠ ⟨0,0⟩) (hy : y ≠ ⟨0,0⟩)
    (hnx : orderNorm T D f x ≠ 0)
    (hny : orderNorm T D f y ≠ 0)
    (hprimy : locallyPrimitive p y)
    (hprod : orderMul T D f x y ≠ ⟨0,0⟩) :
    orderContentVal p (orderMul T D f x y) ≤ orderNormValuation T D f p x := by
  let z := orderMul T D f x y
  let t := orderContentVal p z
  have hg : (p : Int)^t ∣ Int.gcd z.a z.b := by
    dsimp [t, orderContentVal]
    exact_mod_cast (QuadraticPowerContent.pow_natVal_dvd (p := p)
      (n := Int.gcd z.a z.b))
  have hza : (p : Int)^t ∣ z.a := Int.dvd_trans (by exact_mod_cast hg) (Int.gcd_dvd_left _ _)
  have hzb : (p : Int)^t ∣ z.b := Int.dvd_trans (by exact_mod_cast hg) (Int.gcd_dvd_right _ _)
  have hid := orderMul_coord_identities_s14 T D f x y
  dsimp [z] at hid ⊢
  have hdiv1 : (p : Int)^t ∣ orderNorm T D f x * y.a := by
    rw [← hid.1]
    exact dvd_add (dvd_mul_of_dvd_right hza _) (dvd_mul_of_dvd_right hzb _)
  have hdiv2 : (p : Int)^t ∣ orderNorm T D f x * y.b := by
    rw [← hid.2]
    exact dvd_add (dvd_mul_of_dvd_right hza _) (dvd_mul_of_dvd_right hzb _)
  have hcoord : ¬ (p : Int) ∣ y.a ∨ ¬ (p : Int) ∣ y.b := by
    by_contra hn
    push_neg at hn
    apply hprimy
    exact_mod_cast (Int.dvd_gcd hn.1 hn.2)
  rcases hcoord with ha | hb
  · have haya : y.a ≠ 0 := by intro hzero; rw [hzero] at ha; exact ha (dvd_zero _)
    have hpdiv : (p : Int)^t ∣ orderNorm T D f x * y.a := hdiv1
    have hvalprod : QuadraticPowerContent.intVal p (orderNorm T D f x * y.a) =
        orderNormValuation T D f p x + QuadraticPowerContent.intVal p y.a := by
      rw [QuadraticPowerContent.intVal_mul hp
        hnx (by exact haya)]
      rfl
    have hyval : QuadraticPowerContent.intVal p y.a = 0 :=
      (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le haya).mpr ha
    have hzval : QuadraticPowerContent.intVal p (orderNorm T D f x * y.a) =
        orderNormValuation T D f p x := by simpa [hvalprod, hyval]
    have hle := (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le
      (Int.mul_ne_zero hnx haya)).mp hpdiv
    simpa [hzval] using hle
  · have hby : y.b ≠ 0 := by intro hzero; rw [hzero] at hb; exact hb (dvd_zero _)
    have hpdiv : (p : Int)^t ∣ orderNorm T D f x * y.b := hdiv2
    have hvalprod : QuadraticPowerContent.intVal p (orderNorm T D f x * y.b) =
        orderNormValuation T D f p x + QuadraticPowerContent.intVal p y.b := by
      rw [QuadraticPowerContent.intVal_mul hp
        hnx (by exact hby)]
      rfl
    have hyval : QuadraticPowerContent.intVal p y.b = 0 :=
      (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hby).mpr hb
    have hzval : QuadraticPowerContent.intVal p (orderNorm T D f x * y.b) =
        orderNormValuation T D f p x := by simpa [hvalprod, hyval]
    have hle := (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le
      (Int.mul_ne_zero hnx hby)).mp hpdiv
    simpa [hzval] using hle

end QpcMulti





namespace QpcMulti

theorem referenceMem_two_min_s14 (v1 v2 : Nat) :
    referenceMem [v1,v2] (min v1 v2) := by
  apply referenceMem_iff_partition_min.mpr
  refine ⟨[v1], [v2], ?_, ?_⟩
  · exact IsPartition.left (IsPartition.right IsPartition.nil)
  · simp

theorem two_factor_content_bound_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (x y : QPair)
    (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : x ≠ ⟨0,0⟩) (hy : y ≠ ⟨0,0⟩)
    (hprimx : locallyPrimitive p x) (hprimy : locallyPrimitive p y)
    (hnormx : orderNorm T D f x ≠ 0) (hnormy : orderNorm T D f y ≠ 0) :
    orderContentVal p (orderMul T D f x y) ≤
      min (orderNormValuation T D f p x)
        (orderNormValuation T D f p y) := by
  have hprod : orderMul T D f x y ≠ ⟨0,0⟩ := by
    intro hz
    have hn : orderNorm T D f (orderMul T D f x y) ≠ 0 := by
      rw [orderNorm_mul]
      exact Int.mul_ne_zero hnormx hnormy
    rw [hz] at hn
    simp [orderNorm, adapted, qNorm] at hn
  have hleft := orderContentVal_mul_le_left_s14 hp hf hx hy hnormx hnormy hprimy hprod
  have hright0 := orderContentVal_mul_le_left_s14 (T := T) (D := D) (p := p)
    (f := f) (x := y) (y := x) hp hf hy hx hnormy hnormx hprimx
    (by simpa [orderMul_comm_s14 T D f x y] using hprod)
  exact Nat.le_min.mpr ⟨hleft, by simpa [orderMul_comm_s14 T D f x y] using hright0⟩

theorem split_two_factor_extremizer_threshold_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (x y : QPair)
    (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : x ≠ ⟨0,0⟩) (hy : y ≠ ⟨0,0⟩)
    (hprimx : locallyPrimitive p x) (hprimy : locallyPrimitive p y)
    (hnormx : orderNorm T D f x ≠ 0) (hnormy : orderNorm T D f y ≠ 0)
    (hExt : actualDistance
      [orderNormValuation T D f p x, orderNormValuation T D f p y]
      (orderContentVal p (orderMul T D f x y)) = h) :
    splitFactorContent p f x = h ∧ splitFactorContent p f y = h := by
  let v1 := orderNormValuation T D f p x
  let v2 := orderNormValuation T D f p y
  let t0 := orderContentVal p (orderMul T D f x y)
  have hbound := two_factor_content_bound_s14 x y hhpos hp hf hh hdisc hs hx hy
    hprimx hprimy hnormx hnormy
  have hzero : referenceMem [v1,v2] 0 := referenceMem_zero _
  have hM : referenceMem [v1,v2] (min v1 v2) := referenceMem_two_min_s14 v1 v2
  have hdz := actualDistance_lower [v1,v2] t0 hzero
  have hdm := actualDistance_lower [v1,v2] t0 hM
  have hExt' : actualDistance [v1,v2] t0 = h := by simpa [v1,v2,t0] using hExt
  have htpos : h ≤ t0 := by
    rw [hExt'] at hdz
    have habs : absDiff t0 0 = t0 := by
      unfold absDiff
      by_cases ht : t0 ≤ 0
      · have : t0 = 0 := Nat.eq_zero_of_le_zero ht
        simp [ht, this]
      · simp [ht]
    rw [habs] at hdz
    exact hdz
  have hgap : h ≤ min v1 v2 - t0 := by
    rw [hExt'] at hdm
    have ht : t0 ≤ min v1 v2 := hbound
    have habs : absDiff t0 (min v1 v2) = min v1 v2 - t0 := by
      simp [absDiff, ht]
    simpa [habs] using hdm
  have hvboth : 2*h ≤ v1 ∧ 2*h ≤ v2 := by
    have hm : 2*h ≤ min v1 v2 := by omega
    exact ⟨le_trans hm (min_le_left _ _), le_trans hm (min_le_right _ _)⟩
  have hcx : splitFactorContent p f x = h := by
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs hx hprimx hnormx
    by_contra hc
    have hcle : splitFactorContent p f x < h := by
      have := hd.1
      omega
    have hu1 : splitFirstResidual T D p f s1 x = 0 := by
      by_contra hn
      have hpos : 0 < splitFirstResidual T D p f s1 x := Nat.pos_of_ne_zero hn
      have heq := hd.2.2.2 (Or.inl hpos)
      exact hc heq
    have hu2 : splitSecondResidual T D p f s1 x = 0 := by
      by_contra hn
      have hpos : 0 < splitSecondResidual T D p f s1 x := Nat.pos_of_ne_zero hn
      have heq := hd.2.2.2 (Or.inr hpos)
      exact hc heq
    have hv := hd.2.1
    have hv' : v1 = 2 * splitFactorContent p f x := by
      dsimp [v1]
      simpa [splitFactorWeight, hu1, hu2] using hv
    rw [hv'] at hvboth
    omega
  have hcy : splitFactorContent p f y = h := by
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) (x := y) hp hf hh hdisc hs hy hprimy hnormy
    by_contra hc
    have hcle : splitFactorContent p f y < h := by omega
    have hu1 : splitFirstResidual T D p f s1 y = 0 := by
      by_contra hn
      have hpos : 0 < splitFirstResidual T D p f s1 y := Nat.pos_of_ne_zero hn
      have heq := hd.2.2.2 (Or.inl hpos)
      exact hc heq
    have hu2 : splitSecondResidual T D p f s1 y = 0 := by
      by_contra hn
      have hpos : 0 < splitSecondResidual T D p f s1 y := Nat.pos_of_ne_zero hn
      have heq := hd.2.2.2 (Or.inr hpos)
      exact hc heq
    have hv := hd.2.1
    have hv' : v2 = 2 * splitFactorContent p f y := by
      dsimp [v2]
      simpa [splitFactorWeight, hu1, hu2] using hv
    rw [hv'] at hvboth
    omega
  exact ⟨hcx,hcy⟩

end QpcMulti

namespace QpcMulti

/-- The both-positive split extremizer argument with the first orientation no
larger than the second.  All partition and content quantities are derived from
actual split bridges. -/
theorem split_both_orientation_helper_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA : 0 < splitFirstTotal T D p f s1 xs)
    (hB : 0 < splitSecondTotal T D p f s1 xs)
    (hAB : splitFirstTotal T D p f s1 xs ≤
      splitSecondTotal T D p f s1 xs)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1) * h) :
    ∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2 * ((xs.length - 2) * h) ≤
        splitFirstResidual T D p f s1 x +
          splitSecondResidual T D p f s1 x ∧
      2 * ((xs.length - 1) * h) ≤ orderNormValuation T D f p x := by
  let ws := xs.map (orderNormValuation T D f p)
  let t0 := orderContentVal p (orderProduct T D f xs)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  let A0 := splitFirstTotal T D p f s1 xs
  let B0 := splitSecondTotal T D p f s1 xs
  let CL := splitLeftContentTotal T D p f s1 xs
  let CR := splitRightContentTotal T D p f s1 xs
  let L := splitLeftWeightTotal T D p f s1 xs
  let R := splitRightWeightTotal T D p f s1 xs
  let K := D0 - 2*h
  let E := (xs.length - 1)*h
  have hprodNz : orderProduct T D f xs ≠ ⟨0,0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hprodC := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hCformula : C = D0 + min A0 B0 := by
    simpa [C,D0,A0,B0,splitContentTotal,splitFirstTotal,splitSecondTotal]
      using hprodC
  have hdef := content_defect_bounds hp hf hprodNz
  have ht_le : t0 ≤ C := by
    exact orderContentVal_le_ambientContentVal hp hf hprodNz
  have hC_le_t_h : C ≤ t0 + h := by
    have hdefh := hdef.2
    rw [hh] at hdefh
    dsimp [C,t0] at hdefh ⊢
    omega
  have hc_each : ∀ x ∈ xs, splitFactorContent p f x ≤ h := by
    intro x hxmem
    exact (split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)).1
  have hDupper : D0 ≤ xs.length*h := by
    have hsums := List.sum_le_sum (fun x hxmem => hc_each x hxmem)
    dsimp [D0,splitContentTotal] at hsums ⊢
    simpa using hsums
  have hpart := split_orientation_partition T D p f s1 xs
  have hpartC := split_content_partition T D p f s1 xs
  have hCLCR : CL + CR = D0 := by
    have hc := IsPartition.sum_conservation hpartC
    simpa [CL,CR,D0,splitLeftContentTotal,splitRightContentTotal,
      splitContentTotal] using hc
  have hCL : h ≤ CL := by
    exact split_left_content_ge_h (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm (by
        simpa [A0,splitFirstTotal] using hA)
  have hCR : h ≤ CR := by
    exact split_right_content_ge_h (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm (by
        simpa [B0,splitSecondTotal] using hB)
  have hLformula : L = 2*CL + A0 := by
    have hl := split_left_weight_sum (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
    have hleftA := split_left_first_total T D p f s1 xs
    simpa [L,CL,A0,splitLeftWeightTotal,splitLeftContentTotal,
      splitFirstTotal,hleftA] using hl
  have hRformula : R = 2*CR + B0 := by
    have hr := split_right_weight_sum (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
    have hrightB := split_right_second_total xs hp hf hh hdisc hs hx hprim hnorm
    simpa [R,CR,B0,splitRightWeightTotal,splitRightContentTotal,
      splitSecondTotal,hrightB] using hr
  have hD2h : 2*h ≤ D0 := by omega
  have hD_CL₁ : D0 ≤ 2*CL + K := by dsimp [K]; omega
  have hCL_D₁ : 2*CL ≤ D0 + K := by dsimp [K]; omega
  have hD_CR₁ : D0 ≤ 2*CR + K := by dsimp [K]; omega
  have hCR_D₁ : 2*CR ≤ D0 + K := by dsimp [K]; omega
  have hC_le_s : C ≤ min L R + K := by
    rw [hCformula,hLformula,hRformula]
    by_cases hab : A0 ≤ B0 <;> by_cases hlr : 2*CL+A0 ≤ 2*CR+B0
    all_goals simp [Nat.min_def,hab,hlr] <;> omega
  have hs_le_C : min L R ≤ C + K := by
    rw [hCformula,hLformula,hRformula]
    by_cases hab : A0 ≤ B0 <;> by_cases hlr : 2*CL+A0 ≤ 2*CR+B0
    all_goals simp [Nat.min_def,hab,hlr] <;> omega
  have hpartRef : referenceMem ws (min L R) := by
    apply referenceMem_iff_partition_min.mpr
    refine ⟨(splitLeftFactors T D p f s1 xs).map (splitFactorWeight T D p f),
      (splitRightFactors T D p f s1 xs).map (splitFactorWeight T D p f), hpart, ?_⟩
    rfl
  have hdist := actualDistance_lower ws t0 hpartRef
  have hExt' : actualDistance ws t0 = E := by simpa [ws,E] using hExt
  rw [hExt'] at hdist
  have hts_upper : t0 ≤ min L R + K := by
    exact le_trans ht_le hC_le_s
  have hst_upper : min L R ≤ t0 + K + h := by
    exact le_trans hs_le_C (by omega)
  have hlen2 : xs.length = (xs.length - 2) + 2 := by omega
  have hlen1 : xs.length - 1 = (xs.length - 2) + 1 := by omega
  have hEform : E = (xs.length - 2)*h + h := by
    dsimp [E]
    rw [hlen1, Nat.add_mul]
    simp
  have hlenmul : xs.length*h = E + h := by
    rw [hEform]
    have hm2 : xs.length*h = (xs.length - 2)*h + 2*h := by
      rw [hlen2, Nat.add_mul]
      simp [Nat.mul_add]
    omega
  have hKltE : K < E := by
    have hKupper : K ≤ (xs.length - 2)*h := by
      dsimp [K]
      have hm2 : xs.length*h = (xs.length - 2)*h + 2*h := by
        rw [hlen2, Nat.add_mul]
        simp
      omega
    rw [hEform]
    omega
  have hKplus : K + h = D0 - h := by omega
  have hE_le_gap : E ≤ absDiff t0 (min L R) := by
    exact hdist
  have hDminus_le_E : D0 - h ≤ E := by
    have hsum := hDupper
    omega
  have hs_eq : min L R = t0 + E := by
    unfold absDiff at hE_le_gap
    by_cases hts : t0 ≤ min L R
    · rw [if_pos hts] at hE_le_gap
      have hupper : min L R - t0 ≤ K + h := by omega
      have hupper' : min L R - t0 ≤ E := by
        rw [hKplus] at hupper
        omega
      omega
    · have hst : min L R ≤ t0 := by omega
      rw [if_neg hts] at hE_le_gap
      have hcontra : t0 - min L R ≤ K := by omega
      omega
  have hDeq : D0 = xs.length*h := by
    have hsub : D0 - h = E := by
      omega
    omega
  have hCeq : C = t0 + h := by
    have hsC := hs_le_C
    rw [hs_eq] at hsC
    have hKval : K = (xs.length - 2)*h := by
      dsimp [K]
      have hm2 : xs.length*h = (xs.length - 2)*h + 2*h := by
        rw [hlen2, Nat.add_mul]
        simp
      omega
    omega
  have hsCeq : min L R = C + K := by
    rw [hs_eq,hCeq]
    have hKval : K = (xs.length - 2)*h := by
      dsimp [K]
      have hm2 : xs.length*h = (xs.length - 2)*h + 2*h := by
        rw [hlen2, Nat.add_mul]
        simp
      omega
    omega
  have hc_all : ∀ x ∈ xs, splitFactorContent p f x = h := by
    have hcmap : ∀ z ∈ xs.map (splitFactorContent p f), z ≤ h := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x,hxm,rfl⟩
      exact hc_each x hxm
    have hmap := each_eq_bound_of_sum_eq
      (weights := xs.map (splitFactorContent p f)) (m := xs.length) (h := h)
      (by simp) hcmap (by simpa [D0,splitContentTotal] using hDeq)
    intro x hxm
    exact hmap _ (List.mem_map.mpr ⟨x,hxm,rfl⟩)
  have hCLlower : D0 - h ≤ CL := by
    have hsmin : min L R ≤ L := min_le_left _ _
    rw [hsCeq] at hsmin
    rw [hLformula] at hsmin
    omega
  have hCR_eq : CR = h := by omega
  have hCL_eq : CL = D0 - h := by omega
  have hsum_right : ((splitRightFactors T D p f s1 xs).map
      (splitFactorContent p f)).sum =
      (splitRightFactors T D p f s1 xs).length*h := by
    let q : QPair → Bool := splitFirstPositiveBool T D p f s1
    have hgen : ∀ ys : List QPair, (∀ z ∈ ys, z ∈ xs) →
        ((List.filter (fun z => !(q z)) ys).map (splitFactorContent p f)).sum =
          (List.filter (fun z => !(q z)) ys).length*h := by
      intro ys
      induction ys with
      | nil => intro _; simp
      | cons y ys ih =>
          intro hmem
          by_cases hpz : 0 < splitFirstResidual T D p f s1 y
          · have hq : q y = true := by simp [q, splitFirstPositiveBool, hpz]
            have htail : ∀ z ∈ ys, z ∈ xs := by
              intro z hz; exact hmem z (by simp [hz])
            simp [q, hq, hpz, ih htail]
          · have hyz : splitFirstResidual T D p f s1 y = 0 := Nat.eq_zero_of_not_pos hpz
            have hq : q y = false := by simp [q, splitFirstPositiveBool, hpz]
            have hcy := hc_all y (hmem y (by simp))
            have htail : ∀ z ∈ ys, z ∈ xs := by
              intro z hz; exact hmem z (by simp [hz])
            simp [q, hq, hpz, hyz, hcy, ih htail]
            rw [Nat.add_mul]
            simp [Nat.one_mul, Nat.add_comm]
    have hmem : ∀ z ∈ xs, z ∈ xs := by intro z hz; exact hz
    simpa [splitRightFactors, q] using hgen xs hmem
  have hlen_right : (splitRightFactors T D p f s1 xs).length = 1 := by
    have hs := hsum_right
    dsimp [CR,splitRightContentTotal] at hCR_eq
    rw [hs] at hCR_eq
    have hm : (splitRightFactors T D p f s1 xs).length * h = 1*h := by
      simpa [hCR_eq]
    exact Nat.eq_of_mul_eq_mul_right hhpos hm
  have hright_nonempty : ∃ y, splitRightFactors T D p f s1 xs = [y] := by
    cases hq : splitRightFactors T D p f s1 xs with
    | nil => simp [hq] at hlen_right
    | cons y ys =>
        have hys : ys.length = 0 := by simpa [hq] using hlen_right
        have hys0 : ys = [] := List.eq_nil_of_length_eq_zero hys
        refine ⟨y, ?_⟩
        simp [hq, hys0]
  obtain ⟨yr, hyr⟩ := hright_nonempty
  have hrightB_eq : splitSecondResidual T D p f s1 yr = B0 := by
    have hrB := split_right_second_total xs hp hf hh hdisc hs hx hprim hnorm
    rw [hyr] at hrB
    simpa [B0,splitSecondTotal] using hrB
  have hBbound : A0 + 2*((xs.length - 2)*h) ≤ B0 := by
    have hsR : min L R ≤ R := min_le_right _ _
    rw [hsCeq,hRformula,hCR_eq] at hsR
    have hKval : K = (xs.length - 2)*h := by
      dsimp [K]
      have hm2 : xs.length*h = (xs.length - 2)*h + 2*h := by
        rw [hlen2, Nat.add_mul]
        simp
      omega
    omega
  have hleft_sum : ∀ x ∈ splitLeftFactors T D p f s1 xs,
      2*h + splitFirstResidual T D p f s1 x =
        splitFactorWeight T D p f x := by
    intro x hxm
    have hxs : x ∈ xs := (List.mem_filter.mp hxm).1
    have hpos : 0 < splitFirstResidual T D p f s1 x := by
      have := (List.mem_filter.mp hxm).2
      simpa [splitFirstPositiveBool] using this
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxs) (hprim x hxs) (hnorm x hxs)
    have hc := hc_all x hxs
    have hu2 : splitSecondResidual T D p f s1 x = 0 := by omega
    simpa [splitFactorWeight, hc, hu2] using hd.2.1.symm
  have hright_first_zero : splitFirstResidual T D p f s1 yr = 0 := by
    have hm : yr ∈ splitRightFactors T D p f s1 xs := by
      rw [hyr]
      simp
    have hhf := (List.mem_filter.mp hm).2
    simpa [splitFirstPositiveBool] using hhf
  have hright_second_pos : 0 < splitSecondResidual T D p f s1 yr := by
    rw [hrightB_eq]
    exact hB
  have hCL_each : ∀ x ∈ splitLeftFactors T D p f s1 xs,
      splitFactorContent p f x = h := by
    intro x hxm
    exact hc_all x ((List.mem_filter.mp hxm).1)
  have hmove_bound : ∀ x ∈ splitLeftFactors T D p f s1 xs,
      2*((xs.length - 2)*h) ≤ splitFirstResidual T D p f s1 x := by
    intro x hxm
    have hxs := (List.mem_filter.mp hxm).1
    have hu2 : splitSecondResidual T D p f s1 x = 0 := by
      have hpz := (List.mem_filter.mp hxm).2
      have hpos : 0 < splitFirstResidual T D p f s1 x := by
        simpa [splitFirstPositiveBool] using hpz
      have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
        (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
        (hx x hxs) (hprim x hxs) (hnorm x hxs)
      omega
    have hw := hleft_sum x hxm
    have hpartx : IsPartition ws
        ((splitLeftFactors T D p f s1 xs).map (splitFactorWeight T D p f))
        ((splitRightFactors T D p f s1 xs).map (splitFactorWeight T D p f)) := hpart
    have hwmem : splitFactorWeight T D p f x ∈
        (splitLeftFactors T D p f s1 xs).map (splitFactorWeight T D p f) :=
      List.mem_map.mpr ⟨x,hxm,rfl⟩
    obtain ⟨ll,rr,hpart',hll,hrr⟩ :=
      IsPartition.move_left_to_right hpartx hwmem
    have hL' : ll.sum < rr.sum := by
      have hLorig : ((splitLeftFactors T D p f s1 xs).map
          (splitFactorWeight T D p f)).sum = 2*CL + A0 := by
        have hl := split_left_weight_sum (T := T) (D := D) (p := p) (f := f)
          (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
        have hla := split_left_first_total T D p f s1 xs
        simpa [CL, A0, splitLeftContentTotal, splitFirstTotal, hla] using hl
      have hRorig : ((splitRightFactors T D p f s1 xs).map
          (splitFactorWeight T D p f)).sum = 2*CR + B0 := by
        have hr := split_right_weight_sum (T := T) (D := D) (p := p) (f := f)
          (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
        have hrb := split_right_second_total xs hp hf hh hdisc hs hx hprim hnorm
        simpa [CR, B0, splitRightContentTotal, splitSecondTotal, hrb] using hr
      have hxw : splitFactorWeight T D p f x = 2*h +
          splitFirstResidual T D p f s1 x := hw.symm
      simp only [hLorig,hRorig,hCL_eq,hCR_eq] at hll hrr
      omega
    have href' : referenceMem ws ll.sum := by
      apply referenceMem_iff_partition_min.mpr
      refine ⟨ll,rr,hpart', ?_⟩
      exact Nat.min_eq_left (Nat.le_of_lt hL')
    have hdist' := actualDistance_eq_lower_against_reference hExt' href'
    have hsumid : ll.sum + splitFirstResidual T D p f s1 x =
        t0 + (xs.length - 3)*h := by
      have hLorig : ((splitLeftFactors T D p f s1 xs).map
          (splitFactorWeight T D p f)).sum = 2*CL + A0 := by
        have hl := split_left_weight_sum (T := T) (D := D) (p := p) (f := f)
          (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
        have hla := split_left_first_total T D p f s1 xs
        simpa [CL, A0, splitLeftContentTotal, splitFirstTotal, hla] using hl
      have hxw : splitFactorWeight T D p f x = 2*h +
          splitFirstResidual T D p f s1 x := hw.symm
      have htformula : t0 = D0 + A0 - h := by
        have hCf : C = D0 + A0 := by
          rw [hCformula, Nat.min_eq_left hAB]
        omega
      simp only [hLorig,hCL_eq] at hll
      rw [hxw] at hll
      have hlen3 : xs.length - 1 = (xs.length - 3) + 2 := by omega
      have hlen3mul : E = (xs.length - 3)*h + 2*h := by
        dsimp [E]
        rw [hlen3, Nat.add_mul]
      omega
    by_cases htl : t0 ≤ ll.sum
    · have habs' : absDiff t0 ll.sum = ll.sum - t0 := by simp [absDiff,htl]
      rw [habs'] at hdist'
      have hE3 : (xs.length - 3)*h < E := by
        have hlen3 : xs.length - 1 = (xs.length - 3) + 2 := by omega
        have hlen3mul : E = (xs.length - 3)*h + 2*h := by
          dsimp [E]
          rw [hlen3, Nat.add_mul]
        omega
      have : ll.sum - t0 < E := by
        omega
      omega
    · have hlt : ll.sum ≤ t0 := Nat.le_of_not_ge htl
      have habs' : absDiff t0 ll.sum = t0 - ll.sum := by simp [absDiff,htl,hlt]
      rw [habs'] at hdist'
      have hlen3 : xs.length - 1 = (xs.length - 3) + 2 := by omega
      have hlen3mul : E = (xs.length - 3)*h + 2*h := by
        dsimp [E]
        rw [hlen3, Nat.add_mul]
      have : 2*((xs.length - 2)*h) ≤ splitFirstResidual T D p f s1 x := by
        omega
      exact this
  intro x hxm
  by_cases hleft : x ∈ splitLeftFactors T D p f s1 xs
  · have hxs := (List.mem_filter.mp hleft).1
    have hc := hc_all x hxs
    have hu := hmove_bound x hleft
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxs) (hprim x hxs) (hnorm x hxs)
    have hpos : 0 < splitFirstResidual T D p f s1 x := by
      simpa [splitFirstPositiveBool] using (List.mem_filter.mp hleft).2
    have hu2 : splitSecondResidual T D p f s1 x = 0 := by omega
    have hv := hd.2.1
    have hv' : orderNormValuation T D f p x = 2*h +
        splitFirstResidual T D p f s1 x := by
      simpa [splitFactorWeight, hc, hu2] using hv
    refine ⟨hc, ?_, ?_⟩
    · simpa [hu2] using hu
    · rw [hv']
      omega
  · have hd0 := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxm) (hprim x hxm) (hnorm x hxm)
    have hu1 : splitFirstResidual T D p f s1 x = 0 := by
      by_contra hn
      have hpz : 0 < splitFirstResidual T D p f s1 x := Nat.pos_of_ne_zero hn
      have hleft' : x ∈ splitLeftFactors T D p f s1 xs := by
        exact List.mem_filter.mpr ⟨hxm, by simp [splitFirstPositiveBool, hpz]⟩
      exact hleft hleft'
    have hright : x ∈ splitRightFactors T D p f s1 xs := by
      exact List.mem_filter.mpr ⟨hxm, by simp [splitRightFactors,splitFirstPositiveBool,hu1]⟩
    have heq : x = yr := by
      rw [hyr] at hright
      simpa using hright
    subst x
    have hxs := (List.mem_filter.mp hright).1
    have hc := hc_all yr hxs
    have hv := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := yr) hp hf hh hdisc hs
      (hx yr hxs) (hprim yr hxs) (hnorm yr hxs)
    have hweight : orderNormValuation T D f p yr =
        2*h + splitSecondResidual T D p f s1 yr := by
      simpa [splitFactorWeight,hc,hright_first_zero] using hv.2.1
    refine ⟨hc, ?_, ?_⟩
    · rw [hrightB_eq, hright_first_zero]
      omega
    · rw [hweight]
      omega

end QpcMulti

namespace QpcMulti

theorem splitFirstResidual_swap_s14 (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) :
    splitFirstResidual T D p f (T - s1) x =
      splitSecondResidual T D p f s1 x := by
  simp [splitFirstResidual, splitSecondResidual]

theorem splitSecondResidual_swap_s14 (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) :
    splitSecondResidual T D p f (T - s1) x =
      splitFirstResidual T D p f s1 x := by
  simp [splitFirstResidual, splitSecondResidual]

theorem splitFirstTotal_swap_s14 (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) :
    splitFirstTotal T D p f (T - s1) xs =
      splitSecondTotal T D p f s1 xs := by
  induction xs with
  | nil => simp [splitFirstTotal, splitSecondTotal]
  | cons x xs ih =>
      have hmap : List.map (splitFirstResidual T D p f (T - s1)) xs =
          List.map (splitSecondResidual T D p f s1) xs := by
        apply List.map_congr_left
        intro y hy
        exact splitFirstResidual_swap_s14 T D p f s1 y
      simp only [splitFirstTotal, splitSecondTotal, List.map_cons, List.sum_cons,
        splitFirstResidual_swap_s14, hmap]

theorem splitSecondTotal_swap_s14 (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) :
    splitSecondTotal T D p f (T - s1) xs =
      splitFirstTotal T D p f s1 xs := by
  induction xs with
  | nil => simp [splitFirstTotal, splitSecondTotal]
  | cons x xs ih =>
      have hmap : List.map (splitSecondResidual T D p f (T - s1)) xs =
          List.map (splitFirstResidual T D p f s1) xs := by
        apply List.map_congr_left
        intro y hy
        exact splitSecondResidual_swap_s14 T D p f s1 y
      simp only [splitFirstTotal, splitSecondTotal, List.map_cons, List.sum_cons,
        splitSecondResidual_swap_s14, hmap]

theorem split_root_swap_s14 {T D p : Int} {s1 : Int}
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) :
    (p : Int) ∣ (T - s1) ^ 2 - T * (T - s1) + D := by
  have heq : (T - s1) ^ 2 - T * (T - s1) + D =
      s1 ^ 2 - T * s1 + D := by ring
  rw [heq]
  exact hs

theorem split_one_orientation_extremizer_full_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hcase :
      (splitFirstTotal T D p f s1 xs = 0 ∧ 0 < splitSecondTotal T D p f s1 xs) ∨
      (splitSecondTotal T D p f s1 xs = 0 ∧ 0 < splitFirstTotal T D p f s1 xs))
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    ∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2*((xs.length - 2)*h) ≤
        splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x ∧
      2*((xs.length - 1)*h) ≤ orderNormValuation T D f p x := by
  have H := split_one_orientation_extremizer_threshold xs hm hhpos hp hf hh hdisc hs hx hprim hnorm hcase hExt
  intro x hxm
  have hc := H.1 x hxm
  have hvbound := H.2 x hxm
  have hd := split_factor_bridge_named (T := T) (D := D) (p := p) (f := f)
    (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
    (hx x hxm) (hprim x hxm) (hnorm x hxm)
  have hv := hd.2.1
  have hweight : orderNormValuation T D f p x =
      2*h + splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x := by
    simpa [splitFactorWeight, hc] using hv
  refine ⟨hc, ?_, ?_⟩
  · rw [hweight] at hvbound
    have hlen : xs.length - 1 = (xs.length - 2) + 1 := by omega
    rw [hlen, Nat.add_mul, Nat.mul_add] at hvbound
    omega
  · exact hvbound

theorem split_both_orientation_extremizer_threshold_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA : 0 < splitFirstTotal T D p f s1 xs)
    (hB : 0 < splitSecondTotal T D p f s1 xs)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    ∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2*((xs.length - 2)*h) ≤
        splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x ∧
      2*((xs.length - 1)*h) ≤ orderNormValuation T D f p x := by
  by_cases hAB : splitFirstTotal T D p f s1 xs ≤
      splitSecondTotal T D p f s1 xs
  · exact split_both_orientation_helper_s14 xs hm hhpos hp hf hh hdisc hs hx hprim hnorm hA hB hAB hExt
  · have hBA : splitSecondTotal T D p f s1 xs ≤
        splitFirstTotal T D p f s1 xs := Nat.le_of_not_ge hAB
    let s2 := T - s1
    have hs2 : (p : Int) ∣ s2 ^ 2 - T*s2 + D := by
      dsimp [s2]
      exact split_root_swap_s14 hs
    have hA2 : 0 < splitFirstTotal T D p f s2 xs := by
      dsimp [s2]
      rw [splitFirstTotal_swap_s14]
      exact hB
    have hB2 : 0 < splitSecondTotal T D p f s2 xs := by
      dsimp [s2]
      rw [splitSecondTotal_swap_s14]
      exact hA
    have hAB2 : splitFirstTotal T D p f s2 xs ≤
        splitSecondTotal T D p f s2 xs := by
      dsimp [s2]
      rw [splitFirstTotal_swap_s14, splitSecondTotal_swap_s14]
      exact hBA
    have H := split_both_orientation_helper_s14 (s1 := s2) xs hm hhpos hp hf hh hdisc hs2 hx hprim hnorm hA2 hB2 hAB2 hExt
    intro x hxm
    have Hx := H x hxm
    have hsum : splitFirstResidual T D p f s2 x +
        splitSecondResidual T D p f s2 x =
        splitFirstResidual T D p f s1 x +
        splitSecondResidual T D p f s1 x := by
      dsimp [s2]
      rw [splitFirstResidual_swap_s14, splitSecondResidual_swap_s14]
      omega
    simpa [hsum] using Hx

end QpcMulti

namespace QpcMulti

theorem split_zero_residual_le_h_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA0 : splitFirstTotal T D p f s1 xs = 0)
    (hB0 : splitSecondTotal T D p f s1 xs = 0) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) ≤ h := by
  let ws := xs.map (orderNormValuation T D f p)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  have hprodNz : orderProduct T D f xs ≠ ⟨0, 0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hprodC := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hCformula : C = D0 := by
    have hcf : C = D0 + min (splitFirstTotal T D p f s1 xs)
        (splitSecondTotal T D p f s1 xs) := by
      simpa [C, D0, splitContentTotal, splitFirstTotal,
        splitSecondTotal] using hprodC
    rw [hA0, hB0] at hcf
    simpa using hcf
  have hdef := content_defect_bounds hp hf hprodNz
  rcases hdef with ⟨hdef0, hdefh⟩
  rw [hh] at hdefh
  have hAeach : ∀ x ∈ xs, splitFirstResidual T D p f s1 x = 0 := by
    intro x hxmem
    have hmem : splitFirstResidual T D p f s1 x ∈
        xs.map (splitFirstResidual T D p f s1) := List.mem_map.mpr ⟨x, hxmem, rfl⟩
    have hle := List.le_sum_of_mem hmem
    dsimp [splitFirstTotal] at hA0
    omega
  have hBeach : ∀ x ∈ xs, splitSecondResidual T D p f s1 x = 0 := by
    intro x hxmem
    have hmem : splitSecondResidual T D p f s1 x ∈
        xs.map (splitSecondResidual T D p f s1) := List.mem_map.mpr ⟨x, hxmem, rfl⟩
    have hle := List.le_sum_of_mem hmem
    dsimp [splitSecondTotal] at hB0
    omega
  have hv_each : ∀ x ∈ xs,
      orderNormValuation T D f p x = 2 * splitFactorContent p f x := by
    intro x hxmem
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)
    rw [hAeach x hxmem, hBeach x hxmem] at hd
    simpa [splitFactorWeight] using hd.2
  have hW : ∀ w ∈ ws, w ≤ 2 * h + 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxmem, rfl⟩
    have hc := (split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)).1
    rw [hv_each x hxmem]
    omega
  have hdecomp := split_weight_sum_decomposition (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1i := s1) xs hp hf hh hdisc hs hx hprim hnorm
  have hV : total ws = 2 * D0 := by
    have hA0' : (xs.map (splitFirstResidual T D p f s1)).sum = 0 := by
      simpa [splitFirstTotal] using hA0
    have hB0' : (xs.map (splitSecondResidual T D p f s1)).sum = 0 := by
      simpa [splitSecondTotal] using hB0
    change (xs.map (splitFactorWeight T D p f)).sum = 2 * D0
    simpa [D0, splitContentTotal, hA0', hB0'] using hdecomp
  have ht_le : orderContentVal p (orderProduct T D f xs) ≤ C := by
    exact orderContentVal_le_ambientContentVal hp hf hprodNz
  have hC_le : C ≤ orderContentVal p (orderProduct T D f xs) + h := by
    dsimp [C]
    omega
  have hfloor : C = total ws / 2 := by
    rw [hV]
    omega
  have ht_lower : total ws / 2 - h ≤ orderContentVal p (orderProduct T D f xs) := by
    rw [← hfloor]
    omega
  have ht_upper : orderContentVal p (orderProduct T D f xs) ≤ total ws / 2 := by
    rw [← hfloor]
    exact ht_le
  have hd := actualDistance_le_h_of_floor_content ws h
    (orderContentVal p (orderProduct T D f xs)) hW ht_lower ht_upper
  dsimp [ws] at hd
  exact hd

end QpcMulti


namespace QpcMulti

theorem split_two_factor_extremizer_full_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hlen : xs.length = 2) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    ∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2*((xs.length - 2)*h) ≤
        splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x ∧
      2*((xs.length - 1)*h) ≤ orderNormValuation T D f p x := by
  cases xs with
  | nil => simp at hlen
  | cons x xs =>
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
          have hys : ys = [] := by
            have : ys.length = 0 := by simpa using hlen
            exact List.eq_nil_of_length_eq_zero this
          subst ys
          have hid : orderProduct T D f [x, y] = orderMul T D f x y := by
            simp [orderProduct, orderMul]
          have hlenxy : [x, y].length = 2 := by simp
          have hpair := split_two_factor_extremizer_threshold_s14 x y hhpos hp hf hh
            hdisc hs (hx x (by simp)) (hx y (by simp))
            (hprim x (by simp)) (hprim y (by simp))
            (hnorm x (by simp)) (hnorm y (by simp)) (by simpa [hid] using hExt)
          intro z hz
          have hz' : z = x ∨ z = y := by simpa using hz
          rcases hz' with hzx | hzy
          · subst z
            have hd := split_factor_bridge_named (T := T) (D := D) (p := p) (f := f)
              (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs (hx x (by simp))
              (hprim x (by simp)) (hnorm x (by simp))
            have hv := hd.2.1
            refine ⟨hpair.1, ?_, ?_⟩
            · simp
            · have hv' : orderNormValuation T D f p x =
                  2*h + splitFirstResidual T D p f s1 x +
                    splitSecondResidual T D p f s1 x := by
                have hv0 : orderNormValuation T D f p x =
                    2 * splitFactorContent p f x +
                      splitFirstResidual T D p f s1 x +
                        splitSecondResidual T D p f s1 x := by
                  change splitFactorWeight T D p f x =
                    2 * splitFactorContent p f x +
                      splitFirstResidual T D p f s1 x +
                        splitSecondResidual T D p f s1 x
                  exact hv
                rw [hpair.1] at hv0
                exact hv0
              rw [hlenxy]
              omega
          · subst z
            have hd := split_factor_bridge_named (T := T) (D := D) (p := p) (f := f)
              (h := h) (s1 := s1) (x := y) hp hf hh hdisc hs (hx y (by simp))
              (hprim y (by simp)) (hnorm y (by simp))
            have hv := hd.2.1
            refine ⟨hpair.2, ?_, ?_⟩
            · simp
            · have hv' : orderNormValuation T D f p y =
                  2*h + splitFirstResidual T D p f s1 y +
                    splitSecondResidual T D p f s1 y := by
                have hv0 : orderNormValuation T D f p y =
                    2 * splitFactorContent p f y +
                      splitFirstResidual T D p f s1 y +
                        splitSecondResidual T D p f s1 y := by
                  change splitFactorWeight T D p f y =
                    2 * splitFactorContent p f y +
                      splitFirstResidual T D p f s1 y +
                        splitSecondResidual T D p f s1 y
                  exact hv
                rw [hpair.2] at hv0
                exact hv0
              rw [hlenxy]
              omega

end QpcMulti


namespace QpcMulti

theorem sum_ge_length_mul_s14 {ws : List Nat} {q : Nat}
    (hbound : ∀ w ∈ ws, q ≤ w) : ws.length * q ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      have hw := hbound w (by simp)
      have htail : ∀ z ∈ ws, q ≤ z := by
        intro z hz
        exact hbound z (by simp [hz])
      have hi := ih htail
      simp only [List.length_cons, List.sum_cons]
      rw [Nat.succ_mul]
      omega

theorem concrete_split_extremizer_threshold_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
    (∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2*((xs.length - 2)*h) ≤
        splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x ∧
      2*((xs.length - 1)*h) ≤ orderNormValuation T D f p x) ∧
      2 * xs.length * ((xs.length - 1)*h) ≤
        (xs.map (orderNormValuation T D f p)).sum := by
  have Hall : ∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2*((xs.length - 2)*h) ≤
        splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x ∧
      2*((xs.length - 1)*h) ≤ orderNormValuation T D f p x := by
    by_cases hlen3 : 3 ≤ xs.length
    · by_cases hA : 0 < splitFirstTotal T D p f s1 xs
      · by_cases hB : 0 < splitSecondTotal T D p f s1 xs
        · exact split_both_orientation_extremizer_threshold_s14 xs hlen3 hhpos hp hf hh
            hdisc hs hx hprim hnorm hA hB hExt
        · have hB0 : splitSecondTotal T D p f s1 xs = 0 :=
            Nat.eq_zero_of_not_pos hB
          exact split_one_orientation_extremizer_full_s14 xs (by omega) hhpos hp hf hh
            hdisc hs hx hprim hnorm (Or.inr ⟨hB0, hA⟩) hExt
      · have hA0 : splitFirstTotal T D p f s1 xs = 0 :=
          Nat.eq_zero_of_not_pos hA
        by_cases hB : 0 < splitSecondTotal T D p f s1 xs
        · exact split_one_orientation_extremizer_full_s14 xs (by omega) hhpos hp hf hh
            hdisc hs hx hprim hnorm (Or.inl ⟨hA0, hB⟩) hExt
        · have hB0 : splitSecondTotal T D p f s1 xs = 0 :=
            Nat.eq_zero_of_not_pos hB
          have hzero := split_zero_residual_le_h_s14 xs (by omega) hp hf hh hdisc hs
            hx hprim hnorm hA0 hB0
          have hzero' := hzero
          rw [hExt] at hzero'
          have hlenm : 2 ≤ xs.length - 1 := by omega
          have htwo : h < 2*h := by omega
          have hmul : 2*h ≤ (xs.length - 1)*h :=
            Nat.mul_le_mul_right h hlenm
          omega
    · have hlen2 : xs.length = 2 := by omega
      exact split_two_factor_extremizer_full_s14 xs hlen2 hhpos hp hf hh hdisc hs
        hx hprim hnorm hExt
  refine ⟨Hall, ?_⟩
  let q := 2 * ((xs.length - 1)*h)
  have hq : ∀ w ∈ xs.map (orderNormValuation T D f p), q ≤ w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxm, rfl⟩
    exact (Hall x hxm).2.2
  have hsum := sum_ge_length_mul_s14 hq
  dsimp [q] at hsum
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsum

theorem aggregate_split_extremizer_sum_s14
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1)*h) :
      2 * xs.length * ((xs.length - 1)*h) ≤
        (xs.map (orderNormValuation T D f p)).sum := by
  exact (concrete_split_extremizer_threshold_s14 xs hm hhpos hp hf hh hdisc hs
    hx hprim hnorm hExt).2

end QpcMulti
