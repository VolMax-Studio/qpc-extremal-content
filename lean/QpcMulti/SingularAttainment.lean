import QpcMulti.UniversalAttainment
import QpcMulti.QpcMultiSharp
import QpcMulti.Sharpness

namespace QpcMulti

/-! Singular all-positive attainment.

The first theorem transports every field of `HomogeneousSplitWitness` into the
proof-carrying `SingularWitness` contract.  The nonsplit controls below are
genuine order products (no unit padding); their arbitrary-factor extension is
kept separate until the corresponding list-product induction is discharged.
-/

theorem split_singular_attainment
    {T D : Int} {p f h m U : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (s1 : Int) (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hU : max 1 (2 * (m - 2) * h) ≤ U) :
    Nonempty (SingularWitness T D f p m h) := by
  obtain ⟨w⟩ := homogeneous_split_attainment_with_witness
    (T := T) (D := D) (p := p) (f := f) (h := h) (m := m) (U := U)
    hm hhpos hp hf hh hdisc hs hU
  have hpNat : Nat.Prime p := Nat.prime_def.mpr hp
  have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  have hpow : (p : Int) ^ 1 ∣ (f : Int) := by
    apply (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le hf0).mpr
    have hh' : 1 ≤ conductorVal p f := by rw [hh]; exact hhpos
    simpa [conductorVal] using hh'
  have hpdvd : p ∣ f := by
    apply Int.natCast_dvd_natCast.mp
    simpa [pow_one] using hpow
  have hposU : 0 < 2 * h + U := by omega
  have hfactorVal : ∀ x ∈ w.factors,
      orderNormValuation T D f p x = 2 * h + U := by
    intro x hx
    have hx' : x ∈ homogeneousFactors m f w.r := by
      rw [← w.factors_eq]
      exact hx
    have hxrep := List.mem_replicate.mp hx'
    rcases hxrep with ⟨_, rfl⟩
    exact homogeneous_factor_valuation_eq hp hf hh w.root_nonzero w.root_valuation
  have hpositive : ∀ x ∈ w.factors,
      ∃ k, QuadraticPowerContent.eVal p (orderNorm T D f x) =
        QuadraticPowerContent.EVal.fin k ∧ 0 < k := by
    intro x hx
    have hnx := w.norm_nonzero x hx
    refine ⟨orderNormValuation T D f p x, ?_, ?_⟩
    · exact QuadraticPowerContent.eVal_of_ne_zero hnx
    · simpa [hfactorVal x hx] using hposU
  refine ⟨{
    factors := w.factors
    factor_count := w.factor_count
    prime := hpNat
    conductor_pos := hf
    prime_divides_conductor := hpdvd
    conductor_valuation := hh
    singular_depth := hhpos
    factor_count_pos := hm
    maximal_integral_basis := hmax
    quadratic_field := hfield
    factors_nonzero := w.factor_nonzero
    norm_nonzero := w.norm_nonzero
    globallyPrimitive := w.globally_primitive
    locallyPrimitive := w.locally_primitive
    positiveLocalNormValuation := hpositive }⟩

theorem split_singular_distance
    {T D : Int} {p f h m U : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (s1 : Int) (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hU : max 1 (2 * (m - 2) * h) ≤ U) :
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation T D f p x) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = (m - 1) * h := by
  obtain ⟨w⟩ := homogeneous_split_attainment_with_witness
    (T := T) (D := D) (p := p) (f := f) (h := h) (m := m) (U := U)
    hm hhpos hp hf hh hdisc hs hU
  have hpos : ∀ x ∈ w.factors, 0 < orderNormValuation T D f p x := by
    intro x hx
    have hx' : x ∈ homogeneousFactors m f w.r := by
      rw [← w.factors_eq]
      exact hx
    have hxrep := List.mem_replicate.mp hx'
    rcases hxrep with ⟨_, rfl⟩
    rw [homogeneous_factor_valuation_eq hp hf hh w.root_nonzero w.root_valuation]
    omega
  exact ⟨w.factors, w.factor_count, w.globally_primitive, w.locally_primitive,
    w.norm_nonzero, hpos, w.distance⟩

/-! Concrete all-positive nonsplit controls.  They cover the two smallest
factor counts without padding by norm units. -/

theorem inert_singular_m2_control (h : Nat) (hh : 1 ≤ h) :
    let f := 2 ^ h
    let a : QPair := ⟨0, 1⟩
    let xs := [a, a]
    xs.length = 2 ∧
      (∀ x ∈ xs, x ≠ ⟨0, 0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive 2 x) ∧
      (∀ x ∈ xs, orderNorm 1 1 f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation 1 1 f 2 x) ∧
      orderContentVal 2 (orderProduct 1 1 f xs) = h ∧
      actualDistance (xs.map (orderNormValuation 1 1 f 2))
        (orderContentVal 2 (orderProduct 1 1 f xs)) = h := by
  dsimp
  have hb := inert_two_base_attains h hh
  rcases hb with ⟨hv, hc, hd⟩
  have hn : ∀ x ∈ [({a := 0, b := 1} : QPair), {a := 0, b := 1}],
      orderNorm 1 1 (2 ^ h) x ≠ 0 := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [orderNorm, adapted, qNorm]
  refine ⟨by decide, ?_, ?_, ?_, hn, ?_, hc, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [globallyPrimitive, content]
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [locallyPrimitive, content]
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> rw [hv]; omega
  · simpa [hv, hc] using hd

theorem ramified_singular_m2_control (h : Nat) (hh : 1 ≤ h) :
    let f := 2 ^ h
    let a : QPair := ⟨0, 1⟩
    let b : QPair := ⟨(2 : Int) ^ h, 1⟩
    let xs := [a, b]
    xs.length = 2 ∧
      (∀ x ∈ xs, x ≠ ⟨0, 0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive 2 x) ∧
      (∀ x ∈ xs, orderNorm 0 2 f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation 0 2 f 2 x) ∧
      orderContentVal 2 (orderProduct 0 2 f xs) = h ∧
      actualDistance (xs.map (orderNormValuation 0 2 f 2))
        (orderContentVal 2 (orderProduct 0 2 f xs)) = h := by
  dsimp
  have hb := ramified_two_base_attains h hh
  rcases hb with ⟨hva, hvb, hc, hd⟩
  have hna : orderNorm 0 2 (2 ^ h) ({a := 0, b := 1} : QPair) ≠ 0 := by
    simp [orderNorm, adapted, qNorm]
  have hnb : orderNorm 0 2 (2 ^ h)
      ({a := (2 : Int)^h, b := 1} : QPair) ≠ 0 := by
    simp [orderNorm, adapted, qNorm]
    positivity
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, hc, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [globallyPrimitive, content]
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num [locallyPrimitive, content]
  · intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact hna
    · exact hnb
  · intro x hx; simp at hx; rcases hx with rfl | rfl
    · rw [hva]; omega
    · rw [hvb]; omega
  · simpa [hva, hvb, hc] using hd

theorem inert_singular_m3_control (h : Nat) (hh : 1 ≤ h) :
    let f := 2 ^ h
    let a : QPair := ⟨0, 1⟩
    let xs := [a, a, a]
    xs.length = 3 ∧
      (∀ x ∈ xs, x ≠ ⟨0, 0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive 2 x) ∧
      (∀ x ∈ xs, orderNorm 1 1 f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation 1 1 f 2 x) ∧
      orderContentVal 2 (orderProduct 1 1 f xs) = 3 * h ∧
      actualDistance (xs.map (orderNormValuation 1 1 f 2))
        (orderContentVal 2 (orderProduct 1 1 f xs)) = h := by
  dsimp
  have hb := inert_two_base_attains h hh
  have hv : orderNormValuation 1 1 (2 ^ h) 2 ({a := 0, b := 1} : QPair) = 2*h := hb.1
  have hc : orderContentVal 2
      (orderProduct 1 1 (2 ^ h)
        [({a := 0, b := 1} : QPair), {a := 0, b := 1}, {a := 0, b := 1}]) = 3*h := by
    have hprod : orderProduct 1 1 (2 ^ h)
        [({a := 0, b := 1} : QPair), {a := 0, b := 1}, {a := 0, b := 1}] =
        ⟨-((2 : Int)^h)^3, 0⟩ := by
      simp [orderProduct, orderMul]
      constructor <;> ring
    rw [hprod]
    simp only [orderContentVal, Int.gcd_zero_right, Int.natAbs_neg]
    have hpow : ((2 : Int)^h)^3 = (2 : Int)^(h*3) := by
      rw [← Int.pow_mul]
    rw [hpow]
    have habs : (((2 : Int) ^ (h*3)).natAbs) = 2 ^ (h*3) := by simp
    rw [habs]
    simpa [Nat.mul_comm] using
      (QuadraticPowerContent.natVal_prime_pow QuadraticPowerContent.isPrime_two
        (k := h*3))
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, hc, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [globallyPrimitive, content]
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [locallyPrimitive]
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [orderNorm, adapted, qNorm]
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> rw [hv]; omega
  · have hvals : [
        orderNormValuation 1 1 (2 ^ h) 2 ({a := 0, b := 1} : QPair),
        orderNormValuation 1 1 (2 ^ h) 2 ({a := 0, b := 1} : QPair),
        orderNormValuation 1 1 (2 ^ h) 2 ({a := 0, b := 1} : QPair)] =
        [2*h, 2*h, 2*h] := by simp [hv]
    change actualDistance [
      orderNormValuation 1 1 (2 ^ h) 2 ({a := 0, b := 1} : QPair),
      orderNormValuation 1 1 (2 ^ h) 2 ({a := 0, b := 1} : QPair),
      orderNormValuation 1 1 (2 ^ h) 2 ({a := 0, b := 1} : QPair)]
      (orderContentVal 2 (orderProduct 1 1 (2 ^ h)
        [({a := 0, b := 1} : QPair), {a := 0, b := 1}, {a := 0, b := 1}])) = h
    rw [hvals, hc]
    have hd : actualDistance [2*h, 2*h, 2*h] (3*h) = h := by
      have hne : h ≠ 0 := by omega
      clear hb
      have hmem2 : referenceMem [2*h,2*h,2*h] (2*h) := by
        apply (referenceMem_replicate_iff 3 (2*h) (2*h)).mpr
        exact ⟨1, by omega, by simp⟩
      have hupper : actualDistance [2*h,2*h,2*h] (3*h) ≤ h := by
        calc
          _ ≤ absDiff (3*h) (2*h) := actualDistance_lower _ _ hmem2
          _ = h := by
            unfold absDiff
            split <;> omega
      obtain ⟨y, hy, heq⟩ := actualDistance_attained [2*h,2*h,2*h] (3*h)
      rcases (referenceMem_replicate_iff 3 (2*h) y).mp hy with ⟨j, hj, rfl⟩
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · have hcontra := hupper
        rw [heq] at hcontra
        unfold absDiff at hcontra
        simp only [Nat.zero_mul] at hcontra
        rw [heq]
        unfold absDiff
        by_cases hcnd : 3*h ≤ 0
        · simp [hcnd] at hcontra ⊢
          omega
        · simp [hcnd] at hcontra ⊢
          omega
      · rw [heq]
        unfold absDiff
        split <;> omega
    exact hd

/- The odd ramified all-positive family remains an explicit unresolved list-product obligation. -/

end QpcMulti
