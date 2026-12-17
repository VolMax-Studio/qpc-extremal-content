import QpcMulti

namespace QpcMulti

/- These controls instantiate the actual S0.16 contracts.  The arithmetic
   controls are closed; the theorem controls quantify only over the stated
   concrete order hypotheses and apply the exported constructors directly. -/

example : ambientProduct 0 1 ([0, -0].map residualPair) = ⟨-1, 0⟩ := by decide
example : actualDistance (List.replicate 2 3) 1 = 1 := by decide
example : actualDistance (List.replicate 3 3) 3 = 0 := by decide

example {T D : Int} {p f h q : Nat}
    (hq : 1 ≤ q) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h) (hhpos : 1 ≤ h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ xs : List QPair, xs.length = 2*q ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation T D f p x) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h :=
  ramified_singular_even hq hp hf hh hhpos hmax hdisc

example {T D : Int} {p f h q : Nat}
    (hq : 1 ≤ q) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h) (hhpos : 1 ≤ h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ xs : List QPair, xs.length = 2*q+1 ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation T D f p x) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h :=
  ramified_singular_odd hq hp hf hh hhpos hmax hdisc

example {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmaxLocal : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2) :
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h :=
  ramified_singular_attainment hm hhpos hp hf hh hmaxLocal hdisc hmax hfield

example {T D : Int} {p f h m : Nat} {s1 : Int}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) :
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = (m-1)*h :=
  (split_singular_exact_maximum hm hhpos hp hf hh hmax hfield hdisc hs).2

/- Closed p=2 real-quadratic control: Q(sqrt 2), with negative D. -/
private theorem real_maximal_02 : QuadraticPowerContent.MaximalOrder 0 (-2) := by
  apply (QuadraticPowerContentAbstract.maximalOrder_iff_isFundamentalDiscr 0 (-2)).mpr
  norm_num [QuadraticPowerContent.disc, Int.isFundamentalDiscr_def]
  constructor
  · intro x hx
    have hx' : x = 2 := by omega
    subst x
    constructor <;> norm_num
  · intro p hp hodd hdiv
    have hcast : (p ^ 2 : Int) ∣ (8 : Int) := by simpa using hdiv
    have hdNat : p ^ 2 ∣ 8 := Int.natCast_dvd_natCast.mp (by simpa using hcast)
    have hle : p ^ 2 ≤ 8 := Nat.le_of_dvd (by decide) hdNat
    have hpne2 : p ≠ 2 := by
      intro heq
      subst p
      exact (by decide : ¬ Odd (2 : Nat)) hodd
    have hp2 : 2 ≤ p := hp.two_le
    have hp3 : 3 ≤ p := by omega
    nlinarith [hp3]

private theorem real_field_02 : ∀ r : Int, (0:Int)^2 - 4*(-2) ≠ r^2 := by
  intro r
  norm_num
  intro heq
  have hlo : -3 ≤ r := by
    by_contra hn
    have hr : r ≤ -4 := by omega
    nlinarith
  have hhi : r ≤ 3 := by
    by_contra hn
    have hr : 4 ≤ r := by omega
    nlinarith
  interval_cases r <;> norm_num at heq

example : ∃ w : SingularWitness 0 (-2) 2 2 2 1,
    actualDistance (w.factors.map (orderNormValuation 0 (-2) 2 2))
      (orderContentVal 2 (orderProduct 0 (-2) 2 w.factors)) = 1 := by
  have hmaxLocal : QuadraticPowerContent.LocallyMaximalAt 0 (-2) 2 := by
    norm_num [QuadraticPowerContent.LocallyMaximalAt, QuadraticPowerContent.disc]
  have hdisc : (2 : Int) ∣ QuadraticPowerContent.disc 0 (-2) := by
    norm_num [QuadraticPowerContent.disc]
  have hh : conductorVal 2 2 = 1 := by
    norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  exact ramified_singular_attainment (m := 2) (T := 0) (D := -2) (p := 2)
    (f := 2) (h := 1) (by decide) (by decide)
    QuadraticPowerContent.isPrime_two (by decide) hh hmaxLocal hdisc
    real_maximal_02 real_field_02

example : ∃ w : SingularWitness 0 (-2) 2 2 4 1,
    actualDistance (w.factors.map (orderNormValuation 0 (-2) 2 2))
      (orderContentVal 2 (orderProduct 0 (-2) 2 w.factors)) = 1 := by
  have hmaxLocal : QuadraticPowerContent.LocallyMaximalAt 0 (-2) 2 := by
    norm_num [QuadraticPowerContent.LocallyMaximalAt, QuadraticPowerContent.disc]
  have hdisc : (2 : Int) ∣ QuadraticPowerContent.disc 0 (-2) := by
    norm_num [QuadraticPowerContent.disc]
  have hh : conductorVal 2 2 = 1 := by
    norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  exact ramified_singular_attainment (m := 4) (T := 0) (D := -2) (p := 2)
    (f := 2) (h := 1) (by decide) (by decide)
    QuadraticPowerContent.isPrime_two (by decide) hh hmaxLocal hdisc
    real_maximal_02 real_field_02

/- f=6 has an additional prime factor; the declared local depth is still one. -/
example : ∃ w : SingularWitness 0 (-2) 6 2 2 1,
    actualDistance (w.factors.map (orderNormValuation 0 (-2) 6 2))
      (orderContentVal 2 (orderProduct 0 (-2) 6 w.factors)) = 1 := by
  have hmaxLocal : QuadraticPowerContent.LocallyMaximalAt 0 (-2) 2 := by
    norm_num [QuadraticPowerContent.LocallyMaximalAt, QuadraticPowerContent.disc]
  have hdisc : (2 : Int) ∣ QuadraticPowerContent.disc 0 (-2) := by
    norm_num [QuadraticPowerContent.disc]
  have hh : conductorVal 2 6 = 1 := by
    norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  exact ramified_singular_attainment (m := 2) (T := 0) (D := -2) (p := 2)
    (f := 6) (h := 1) (by decide) (by decide)
    QuadraticPowerContent.isPrime_two (by decide) hh hmaxLocal hdisc
    real_maximal_02 real_field_02

/- Closed p=3 imaginary-quadratic control: Q(sqrt -3) in the integral basis. -/
private theorem imag_maximal_11 : QuadraticPowerContent.MaximalOrder 1 1 := by
  apply (QuadraticPowerContentAbstract.maximalOrder_iff_isFundamentalDiscr 1 1).mpr
  norm_num [QuadraticPowerContent.disc, Int.isFundamentalDiscr_def]
  constructor
  · intro x hx
    omega
  · intro p hp hodd hdiv
    have hcast : (p ^ 2 : Int) ∣ (-3 : Int) := by simpa using hdiv
    have hdNat : p ^ 2 ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using hcast)
    have hle : p ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdNat
    nlinarith [hp.two_le]

private theorem imag_field_11 : ∀ r : Int, (1:Int)^2 - 4*1 ≠ r^2 := by
  intro r
  norm_num
  nlinarith [sq_nonneg r]

example : ∃ w : SingularWitness 1 1 3 3 3 1,
    actualDistance (w.factors.map (orderNormValuation 1 1 3 3))
      (orderContentVal 3 (orderProduct 1 1 3 w.factors)) = 1 := by
  have hmaxLocal : QuadraticPowerContent.LocallyMaximalAt 1 1 3 := by
    norm_num [QuadraticPowerContent.LocallyMaximalAt, QuadraticPowerContent.disc]
  have hdisc : (3 : Int) ∣ QuadraticPowerContent.disc 1 1 := by
    norm_num [QuadraticPowerContent.disc]
  have hh : conductorVal 3 3 = 1 := by
    norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  exact ramified_singular_attainment (m := 3) (T := 1) (D := 1) (p := 3)
    (f := 3) (h := 1) (by decide) (by decide)
    QuadraticPowerContent.isPrime_three (by decide) hh hmaxLocal hdisc
    imag_maximal_11 imag_field_11

example : ∃ w : SingularWitness 1 1 3 3 5 1,
    actualDistance (w.factors.map (orderNormValuation 1 1 3 3))
      (orderContentVal 3 (orderProduct 1 1 3 w.factors)) = 1 := by
  have hmaxLocal : QuadraticPowerContent.LocallyMaximalAt 1 1 3 := by
    norm_num [QuadraticPowerContent.LocallyMaximalAt, QuadraticPowerContent.disc]
  have hdisc : (3 : Int) ∣ QuadraticPowerContent.disc 1 1 := by
    norm_num [QuadraticPowerContent.disc]
  have hh : conductorVal 3 3 = 1 := by
    norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  exact ramified_singular_attainment (m := 5) (T := 1) (D := 1) (p := 3)
    (f := 3) (h := 1) (by decide) (by decide)
    QuadraticPowerContent.isPrime_three (by decide) hh hmaxLocal hdisc
    imag_maximal_11 imag_field_11

end QpcMulti

namespace QpcMulti

#check split_extremizer_characterization_s16
#check split_structural_sufficiency_s16
#check split_extremizer_aggregate_lower_s16
#check mixed_extremizer_total_norm_lower_s16
#check mixed_extremizer_total_norm_attained_s16
#check split_extremizer_aggregate_attained_s16
#check homogeneous_actual_extremizer_iff_s16

/- Concrete T=1,D=-4, p=2, f=6 control.  The discriminant is 17 and the
   conductor has an additional prime factor. -/
example : conductorVal 2 6 = 1 := by
  norm_num [conductorVal, QuadraticPowerContent.intVal,
    QuadraticPowerContent.natVal]

example : (¬ (2:Int) ∣ QuadraticPowerContent.disc 1 (-4)) := by
  norm_num [QuadraticPowerContent.disc]

example : QuadraticPowerContent.intVal 2 (quadF 1 (-4) 7) = 2 := by
  norm_num [quadF, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal]

example : QuadraticPowerContent.intVal 2 (quadF 1 (-4) 4) = 4 := by
  norm_num [quadF, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal]

example {m u : Nat} (hm : 3 ≤ m) (hu : 2*(m-2) ≤ u)
    (hrne : quadF 1 (-4) 7 ≠ 0)
    (hrv : QuadraticPowerContent.intVal 2 (quadF 1 (-4) 7) = u) :
    actualDistance ((homogeneousFactors m 6 7).map
      (orderNormValuation 1 (-4) 6 2))
      (orderContentVal 2 (orderProduct 1 (-4) 6 (homogeneousFactors m 6 7))) =
        (m-1) ↔ 2*(m-2) ≤ u := by
  simpa using (homogeneous_actual_extremizer_iff_s16 (T:=1) (D:=-4) (p:=2)
    (f:=6) (h:=1) (m:=m) (u:=u) (s1:=0) (r:=7)
    hm (by decide) QuadraticPowerContent.isPrime_two (by decide)
    (by norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]) (by norm_num [QuadraticPowerContent.disc])
    (by norm_num) hrne hrv)

/- The same iff is exported for m=3,4,5 over the Gaussian split prime. -/
example {m u : Nat} (hm : 3 ≤ m)
    (hrne : quadF 0 1 7 ≠ 0)
    (hrv : QuadraticPowerContent.intVal 5 (quadF 0 1 7) = u) :
    actualDistance ((homogeneousFactors m 5 7).map
      (orderNormValuation 0 1 5 5))
      (orderContentVal 5 (orderProduct 0 1 5 (homogeneousFactors m 5 7))) =
        (m-1) ↔ 2*(m-2) ≤ u := by
  simpa using (homogeneous_actual_extremizer_iff_s16 (T:=0) (D:=1) (p:=5)
    (f:=5) (h:=1) (m:=m) (u:=u) (s1:=2) (r:=7)
    hm (by decide) QuadraticPowerContent.isPrime_five (by decide)
    (by norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]) (by norm_num [QuadraticPowerContent.disc])
    (by norm_num) hrne hrv)

example : ¬ globallyPrimitive (⟨5,0⟩ : QPair) := by
  norm_num [globallyPrimitive, content]

example : ∃ w : MixedExtremizerWitness 0 1 5 5 1 3 2,
    (w.factors.map (orderNormValuation 0 1 5 5)).sum = 16 := by
  obtain ⟨w⟩ := mixed_split_attainment_s15 (T:=0) (D:=1) (p:=5)
    (f:=5) (h:=1) (m:=3) (s1:=2)
    (by decide) (by decide) QuadraticPowerContent.isPrime_five (by decide)
    (by norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]) (by norm_num [QuadraticPowerContent.disc])
    (by norm_num)
  refine ⟨w, ?_⟩
  have hw := mixed_split_closed_form_s15 w (by decide)
  rw [hw.2]
  norm_num [List.sum_replicate]

example : ∃ w : HomogeneousSplitWitness 0 1 5 5 1 3 2,
    (w.factors.map (orderNormValuation 0 1 5 5)).sum = 12 := by
  obtain ⟨w⟩ := split_extremizer_aggregate_attained_s16
    (T:=0) (D:=1) (p:=5) (f:=5) (h:=1) (m:=3) (s1:=2)
    (by decide) (by decide) QuadraticPowerContent.isPrime_five (by decide)
    (by norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]) (by norm_num [QuadraticPowerContent.disc])
    (by norm_num)
  refine ⟨w, ?_⟩
  rw [w.weights]
  norm_num [List.sum_replicate]

example (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) :
    splitDepthS16 T D p f (T-s1) x = splitDepthS16 T D p f s1 x :=
  splitDepthS16_swap_s14 T D p f s1 x

end QpcMulti

namespace QpcMulti

example (m h : Nat) (hm : 3 ≤ m) (hh : 1 ≤ h) :
    actualDistance (List.replicate m (2*h + (2*(m-2)*h - 1))) ((m-1)*h) =
      (m-1)*h - 1 :=
  homogeneous_distance_one_below_threshold m h hm hh

example {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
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
      orderNormValuation T D f p x) :=
  split_one_orientation_extremizer_threshold xs hm hhpos hp hf hh hdisc hs hx hprim hnorm hcase hExt

example :
    actualDistance (List.replicate 2 3) 1 = 1 := by decide

/- Actual Gaussian one-orientation extremizer control.  Both factors are
   concrete adapted coordinates, and the theorem derives their content and
   valuation bounds from the actual split hypotheses. -/
example :
    let xs : List QPair := [⟨10,1⟩,⟨10,1⟩]
    (∀ x ∈ xs, splitFactorContent 5 5 x = 1) ∧
    (∀ x ∈ xs, 2 * (xs.length - 1) ≤ orderNormValuation 0 1 5 5 x) := by
  dsimp
  have H := split_one_orientation_extremizer_threshold
    (T := 0) (D := 1) (p := 5) (f := 5) (h := 1) (s1 := 2)
    [⟨10,1⟩,⟨10,1⟩]
    (by norm_num) (by norm_num)
    QuadraticPowerContent.isPrime_five (by norm_num)
    (by norm_num [conductorVal, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal])
    (by norm_num [QuadraticPowerContent.disc]) (by norm_num)
    (by decide)
    (by norm_num [locallyPrimitive, content])
    (by norm_num [orderNorm, adapted, qNorm])
    (by norm_num [splitFirstTotal, splitSecondTotal, splitFirstResidual, splitSecondResidual,
      normalizedAmbient, ambientCoords, ambientContentVal, orderNormValuation, orderNorm,
      adapted, qNorm, content, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal,
      QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm])
    (by native_decide)
  simpa [splitFactorContent, splitFactorWeight, orderNormValuation, orderNorm, adapted, qNorm, content,
    ambientContentVal, normalizedAmbient, ambientCoords, conductorVal,
    QuadraticPowerContent.intVal, QuadraticPowerContent.natVal] using H

end QpcMulti

namespace QpcMulti

example : orderMul 0 1 2 ⟨1,1⟩ ⟨1,1⟩ = ⟨-3,2⟩ := by decide
example : orderNorm 0 1 2 ⟨-3,2⟩ = 25 := by decide
example : referenceMem [7,3] (min 7 3) := referenceMem_two_min_s14 7 3
example : actualDistance [3,3] 1 = 1 := by decide

/-- Concrete m=2 extremizer control in Z[5i], using the actual product and
    actual split theorem hypotheses. -/
example :
    let xs : List QPair := [⟨10,1⟩,⟨10,1⟩]
    actualDistance (xs.map (orderNormValuation 0 1 5 5))
      (orderContentVal 5 (orderProduct 0 1 5 xs)) = 1 := by
  native_decide

example :
    let xs : List QPair := [⟨10,1⟩,⟨10,1⟩]
    (∀ x ∈ xs, splitFactorContent 5 5 x = 1) ∧
    (∀ x ∈ xs, 2*((xs.length-1)*1) ≤ orderNormValuation 0 1 5 5 x) := by
  dsimp
  norm_num [splitFactorContent, ambientContentVal, adapted, normalizedAmbient,
    ambientCoords, content, splitFactorWeight, orderNormValuation, orderNorm,
    qNorm, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal]

example :
    let xs : List QPair := [⟨10,1⟩,⟨10,1⟩]
    ∀ x ∈ xs,
      splitFactorContent 5 5 x = 1 ∧
      2*((xs.length-2)*1) ≤
        splitFirstResidual 0 1 5 5 2 x + splitSecondResidual 0 1 5 5 2 x ∧
      2*((xs.length-1)*1) ≤ orderNormValuation 0 1 5 5 x := by
  dsimp
  have H := concrete_split_extremizer_threshold_s14
    (T := 0) (D := 1) (p := 5) (f := 5) (h := 1) (s1 := 2)
    [⟨10,1⟩,⟨10,1⟩]
    (by norm_num) (by norm_num)
    QuadraticPowerContent.isPrime_five (by norm_num)
    (by norm_num [conductorVal, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal])
    (by norm_num [QuadraticPowerContent.disc]) (by norm_num)
    (by decide) (by norm_num [locallyPrimitive, content])
    (by norm_num [orderNorm, adapted, qNorm]) (by native_decide)
  exact H.1

end QpcMulti


namespace QpcMulti

#check exact_depth_root_exists_oriented_s15
#check homogeneous_orientation_s15
#check mixed_split_attainment_s15
#check split_extremizer_equality_structure_s15
#check mixed_gap_s15
#check homogeneous_distance_threshold_iff_s15
#check mixed_order_content_closed_s15
#check mixed_split_closed_form_s15
#check split_both_orientation_equality_structure_s15
#check split_both_orientation_equality_structure_unordered_s15

example (m h : Nat) (hm : 3 ≤ m) (hh : 1 ≤ h) :
    actualDistance (List.replicate m (2*h + (2*(m-2)*h - 1))) ((m-1)*h) =
      (m-1)*h - 1 := by
  exact homogeneous_distance_one_below_threshold m h hm hh

/- Concrete split p=5 control in Z[i], f=5, m=3.  The theorem constructs
   both selected orientations and all positive factor valuations. -/
example : Nonempty (MixedExtremizerWitness 0 1 5 5 1 3 2) := by
  apply mixed_split_attainment_s15 (T:=0) (D:=1) (p:=5) (f:=5)
    (h:=1) (m:=3) (s1:=2)
  · decide
  · decide
  · exact QuadraticPowerContent.isPrime_five
  · decide
  · norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  · norm_num [QuadraticPowerContent.disc]
  · norm_num

/- Concrete split p=2 control with an odd discriminant form. -/
example : Nonempty (MixedExtremizerWitness 1 0 2 2 1 3 0) := by
  apply mixed_split_attainment_s15 (T:=1) (D:=0) (p:=2) (f:=2)
    (h:=1) (m:=3) (s1:=0)
  · decide
  · decide
  · exact QuadraticPowerContent.isPrime_two
  · decide
  · norm_num [conductorVal, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]
  · norm_num [QuadraticPowerContent.disc]
  · norm_num

/- The exported necessary threshold is a genuine theorem interface, not a
   certificate field. -/
example {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 3 ≤ xs.length) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hx0 : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA : 0 < splitFirstTotal T D p f s1 xs)
    (hB : 0 < splitSecondTotal T D p f s1 xs)
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length-1)*h) :
    ∀ x ∈ xs, splitFactorContent p f x = h := by
  intro x hx
  exact (split_extremizer_equality_structure_s15 xs hm hhpos hp hf hh
    hdisc hs hx0 hprim hnorm hA hB hExt x hx).1

end QpcMulti
