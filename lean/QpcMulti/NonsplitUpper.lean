import QpcMulti.Normalization
import QpcMulti.QpcMultiSharp
import QpcMulti.BalancedPartition

namespace QpcMulti

def CoordinateInertAt (T D : Int) (p : Nat) : Prop :=
  ∀ a b : Int, ¬ (p : Int) ∣ b → ¬ (p : Int) ∣ qNorm T D ⟨a, b⟩

theorem inert_primitive_norm_valuation_zero
    {T D : Int} {p : Nat} {a b : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hinert : CoordinateInertAt T D p)
    (hprim : ¬ (p : Int) ∣ Int.gcd a b)
    (hnorm : qNorm T D ⟨a, b⟩ ≠ 0) :
    QuadraticPowerContent.intVal p (qNorm T D ⟨a, b⟩) = 0 := by
  apply (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hnorm).mpr
  intro hdiv
  have hunit := prime_norm_forces_second_unit hp hprim hdiv
  exact hinert a b hunit hdiv

theorem ramified_primitive_norm_valuation_le_one
    {T D : Int} {p : Nat} {a b : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hprim : ¬ (p : Int) ∣ Int.gcd a b)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hnorm : qNorm T D ⟨a, b⟩ ≠ 0) :
    QuadraticPowerContent.intVal p (qNorm T D ⟨a, b⟩) ≤ 1 := by
  by_contra hle
  have htwo : 2 ≤ QuadraticPowerContent.intVal p (qNorm T D ⟨a, b⟩) := by omega
  have hsq : (p : Int) ^ 2 ∣ qNorm T D ⟨a, b⟩ :=
    (QuadraticPowerContent.int_pow_dvd_iff_le_intVal hp.two_le hnorm).mpr htwo
  have hprimNat : ¬ p ∣ Int.gcd a b := by
    intro h
    apply hprim
    exact_mod_cast h
  exact QuadraticPowerContent.not_sq_dvd_norm_of_locallyMaximal hp hmax
    hprimNat hdisc hsq

theorem orderContentVal_zero_of_locallyPrimitive
    {p : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hx : x ≠ ⟨0, 0⟩)
    (hprim : locallyPrimitive p x) :
    orderContentVal p x = 0 := by
  unfold orderContentVal
  apply (QuadraticPowerContent.natVal_eq_zero_iff hp.two_le
    (order_gcd_ne_zero hx)).mpr
  intro h
  exact hprim (by exact_mod_cast h)

theorem inert_factor_norm_bound
    {T D : Int} {p f h : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p)
    (hx : x ≠ ⟨0, 0⟩)
    (hprim : locallyPrimitive p x)
    (hnorm : orderNorm T D f x ≠ 0) :
    QuadraticPowerContent.intVal p (orderNorm T D f x) ≤ 2 * h := by
  have hC := content_defect_bounds hp hf hx
  rcases hC with ⟨hC0, hCraw⟩
  have ht0 := orderContentVal_zero_of_locallyPrimitive hp hx hprim
  have hnorm0 := normalizedAmbient_norm_ne_zero hp hf hx hnorm
  have hres := normalizedAmbient_localPrimitive hp hf hx
  have hu := inert_primitive_norm_valuation_zero hp hinert hres hnorm0
  have hu' : QuadraticPowerContent.intVal p
      (qNorm T D (normalizedAmbient p f x)) = 0 := by simpa using hu
  have hv := normalizedAmbient_valuation hp hf hx hnorm
  have hv' : QuadraticPowerContent.intVal p (orderNorm T D f x) =
      2 * ambientContentVal p f x +
        QuadraticPowerContent.intVal p (qNorm T D (normalizedAmbient p f x)) := by
    simpa [orderNorm] using hv
  have hCle : ambientContentVal p f x ≤ h := by
    rw [← hh]
    omega
  omega

theorem ramified_factor_norm_bound
    {T D : Int} {p f h : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hx : x ≠ ⟨0, 0⟩)
    (hprim : locallyPrimitive p x)
    (hnorm : orderNorm T D f x ≠ 0) :
    QuadraticPowerContent.intVal p (orderNorm T D f x) ≤ 2 * h + 1 := by
  have hC := content_defect_bounds hp hf hx
  rcases hC with ⟨hC0, hCraw⟩
  have ht0 := orderContentVal_zero_of_locallyPrimitive hp hx hprim
  have hnorm0 := normalizedAmbient_norm_ne_zero hp hf hx hnorm
  have hres := normalizedAmbient_localPrimitive hp hf hx
  have hu := ramified_primitive_norm_valuation_le_one hp hmax hres hdisc hnorm0
  have hu' : QuadraticPowerContent.intVal p
      (qNorm T D (normalizedAmbient p f x)) ≤ 1 := by simpa using hu
  have hv := normalizedAmbient_valuation hp hf hx hnorm
  have hv' : QuadraticPowerContent.intVal p (orderNorm T D f x) =
      2 * ambientContentVal p f x +
        QuadraticPowerContent.intVal p (qNorm T D (normalizedAmbient p f x)) := by
    simpa [orderNorm] using hv
  have hCle : ambientContentVal p f x ≤ h := by
    rw [← hh]
    omega
  omega

theorem actualDistance_le_h_of_floor_content
    (weights : List Nat) (h t : Nat)
    (hW : ∀ w ∈ weights, w ≤ 2 * h + 1)
    (ht_lower : total weights / 2 - h ≤ t)
    (ht_upper : t ≤ total weights / 2) :
    actualDistance weights t ≤ h := by
  obtain ⟨s, hs, hgap⟩ := exists_attainable_reference_floor_half_gap weights (2 * h + 1) hW
  have hs_upper : s ≤ total weights / 2 := by
    rcases (referenceMem_iff_partition_min.mp hs) with ⟨l, r, hp, hmin⟩
    rw [← hmin]
    exact partition_min_le_floor_half ⟨l, r, hp⟩
  have hs_lower : total weights / 2 - h ≤ s := by omega
  have hdiff : absDiff t s ≤ h := by
    unfold absDiff
    by_cases hts : t ≤ s
    · simp [hts]
      omega
    · have hst : s ≤ t := Nat.le_of_not_ge hts
      simp [hts, hst]
      omega
  exact le_trans (actualDistance_lower weights t hs) hdiff

theorem inert_product_content_floor
    {T D : Int} {p f h : Nat} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    ambientContentVal p f (orderProduct T D f xs) =
      (xs.map (orderNormValuation T D f p)).sum / 2 := by
  have hprodNorm : orderNorm T D f (orderProduct T D f xs) ≠ 0 :=
    orderProduct_norm_ne_zero hnorm
  have hprodNz : orderProduct T D f xs ≠ ⟨0, 0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hvsum := orderNormValuation_product_add hp hnorm
  have hvsum' : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      (xs.map (orderNormValuation T D f p)).sum := by
    exact hvsum
  have hprodRes := normalizedAmbient_localPrimitive hp hf hprodNz
  have hprodU := inert_primitive_norm_valuation_zero hp hinert hprodRes
    (normalizedAmbient_norm_ne_zero hp hf hprodNz hprodNorm)
  have hprodU' : QuadraticPowerContent.intVal p
      (qNorm T D (normalizedAmbient p f (orderProduct T D f xs))) = 0 := by
    simpa using hprodU
  have hv := normalizedAmbient_valuation hp hf hprodNz hprodNorm
  have hv' : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      2 * ambientContentVal p f (orderProduct T D f xs) +
        QuadraticPowerContent.intVal p
          (qNorm T D (normalizedAmbient p f (orderProduct T D f xs))) := by
    simpa [orderNorm] using hv
  have hfloor : ambientContentVal p f (orderProduct T D f xs) * 2 =
      (xs.map (orderNormValuation T D f p)).sum := by
    omega
  omega

theorem ramified_product_content_floor
    {T D : Int} {p f h : Nat} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    ambientContentVal p f (orderProduct T D f xs) =
      (xs.map (orderNormValuation T D f p)).sum / 2 := by
  have hprodNorm : orderNorm T D f (orderProduct T D f xs) ≠ 0 :=
    orderProduct_norm_ne_zero hnorm
  have hprodNz : orderProduct T D f xs ≠ ⟨0, 0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hvsum := orderNormValuation_product_add hp hnorm
  have hvsum' : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      (xs.map (orderNormValuation T D f p)).sum := by
    exact hvsum
  have hprodRes := normalizedAmbient_localPrimitive hp hf hprodNz
  have hprodU := ramified_primitive_norm_valuation_le_one hp hmax hprodRes hdisc
    (normalizedAmbient_norm_ne_zero hp hf hprodNz hprodNorm)
  have hprodU' : QuadraticPowerContent.intVal p
      (qNorm T D (normalizedAmbient p f (orderProduct T D f xs))) ≤ 1 := by
    simpa using hprodU
  have hv := normalizedAmbient_valuation hp hf hprodNz hprodNorm
  have hv' : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      2 * ambientContentVal p f (orderProduct T D f xs) +
        QuadraticPowerContent.intVal p
          (qNorm T D (normalizedAmbient p f (orderProduct T D f xs))) := by
    simpa [orderNorm] using hv
  have hfloor : ambientContentVal p f (orderProduct T D f xs) * 2 ≤
      (xs.map (orderNormValuation T D f p)).sum ∧
      (xs.map (orderNormValuation T D f p)).sum <
        ambientContentVal p f (orderProduct T D f xs) * 2 + 2 := by
    omega
  rcases hfloor with ⟨hlo, hhi⟩
  omega

theorem inert_content_floor_single
    {T D : Int} {p f h : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h) (hinert : CoordinateInertAt T D p)
    (hx : x ≠ ⟨0, 0⟩) (hprim : locallyPrimitive p x)
    (hnorm : orderNorm T D f x ≠ 0) :
    ambientContentVal p f x = orderNormValuation T D f p x / 2 := by
  have h := inert_product_content_floor [x] hp hf hh hinert
    (by simp [hx]) (by simp [hprim]) (by simp [hnorm])
  simpa [orderProduct, orderMul_one] using h

theorem ramified_content_floor_single
    {T D : Int} {p f h : Nat} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hx : x ≠ ⟨0, 0⟩) (hprim : locallyPrimitive p x)
    (hnorm : orderNorm T D f x ≠ 0) :
    ambientContentVal p f x = orderNormValuation T D f p x / 2 := by
  have h := ramified_product_content_floor [x] hp hf hh hmax hdisc
    (by simp [hx]) (by simp [hprim]) (by simp [hnorm])
  simpa [orderProduct, orderMul_one] using h

theorem concrete_inert_nonsplit_upper
    {T D : Int} {p f h : Nat} (xs : List QPair)
    (hm : 2 ≤ xs.length) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) ≤ h := by
  let ws := xs.map (orderNormValuation T D f p)
  have hW : ∀ w ∈ ws, w ≤ 2 * h + 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxmem, rfl⟩
    have hb := inert_factor_norm_bound hp hf hh hinert (hx x hxmem)
      (hprim x hxmem) (hnorm x hxmem)
    have hb' : orderNormValuation T D f p x ≤ 2 * h := by
      simpa [orderNormValuation, orderNorm] using hb
    omega
  have hprodNz := orderProduct_nonzero_of_norms hnorm
  have hfloor := inert_product_content_floor xs hp hf hh hinert hx hprim hnorm
  have hfloor' : ambientContentVal p f (orderProduct T D f xs) = total ws / 2 := by
    simpa [ws, total] using hfloor
  have hC := content_defect_bounds hp hf hprodNz
  have hle := orderContentVal_le_ambientContentVal hp hf hprodNz
  have hv : orderContentVal p (orderProduct T D f xs) ≤ total ws / 2 := by
    rw [← hfloor']
    exact hle
  have hlow : total ws / 2 - h ≤ orderContentVal p (orderProduct T D f xs) := by
    have hCup := hC.2
    rw [hh] at hCup
    rw [hfloor'] at hCup
    omega
  simpa [ws] using actualDistance_le_h_of_floor_content ws h
    (orderContentVal p (orderProduct T D f xs)) hW hlow hv

theorem concrete_ramified_nonsplit_upper
    {T D : Int} {p f h : Nat} (xs : List QPair)
    (hm : 2 ≤ xs.length) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) ≤ h := by
  let ws := xs.map (orderNormValuation T D f p)
  have hW : ∀ w ∈ ws, w ≤ 2 * h + 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxmem, rfl⟩
    exact ramified_factor_norm_bound hp hf hh hmax hdisc (hx x hxmem)
      (hprim x hxmem) (hnorm x hxmem)
  have hprodNz := orderProduct_nonzero_of_norms hnorm
  have hfloor := ramified_product_content_floor xs hp hf hh hmax hdisc hx hprim hnorm
  have hfloor' : ambientContentVal p f (orderProduct T D f xs) = total ws / 2 := by
    simpa [ws, total] using hfloor
  have hC := content_defect_bounds hp hf hprodNz
  have hle := orderContentVal_le_ambientContentVal hp hf hprodNz
  have hv : orderContentVal p (orderProduct T D f xs) ≤ total ws / 2 := by
    rw [← hfloor']
    exact hle
  have hlow : total ws / 2 - h ≤ orderContentVal p (orderProduct T D f xs) := by
    have hCup := hC.2
    rw [hh] at hCup
    rw [hfloor'] at hCup
    omega
  simpa [ws] using actualDistance_le_h_of_floor_content ws h
    (orderContentVal p (orderProduct T D f xs)) hW hlow hv

end QpcMulti
