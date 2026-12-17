import QpcMulti.FixedOrderSharpness
import QpcMulti.NonsplitUpper

namespace QpcMulti

private theorem linear_root_mod_prime {p : Nat} (hp : Nat.Prime p)
    {q : Int} (hpodd : p % 2 = 1) :
    ∃ s : Int, (p : Int) ∣ 2 * s + q := by
  have hpne2 : p ≠ 2 := by
    intro he
    subst p
    norm_num at hpodd
  have hgn : ¬ p ∣ (2 : Nat) := by
    intro hd
    have hd' : p = 1 ∨ p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd
    rcases hd' with h1 | h2
    · exact hp.ne_one h1
    · exact hpne2 h2
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hcop : Nat.Coprime 2 p :=
    ((hp.coprime_iff_not_dvd).mpr hgn).symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  let z : ZMod p := -(q : ZMod p) * (u : ZMod p)⁻¹
  refine ⟨(z.val : Int), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hz : (z.val : ZMod p) = z := by simpa using (ZMod.natCast_val z)
  rw [Int.cast_add, Int.cast_mul]
  simp only [Int.cast_natCast]
  rw [hz]
  have hu : (u : ZMod p) = (2 : ZMod p) := by rfl
  norm_num only [Int.cast_ofNat]
  rw [← hu]
  have hi : (u : ZMod p)⁻¹ * (u : ZMod p) = 1 := Units.inv_val u
  dsimp [z]
  calc
    (u : ZMod p) * (-(q : ZMod p) * (u : ZMod p)⁻¹) + q =
        q - q * ((u : ZMod p)⁻¹ * (u : ZMod p)) := by ring
    _ = 0 := by rw [hi]; ring

/-- A ramified prime has a repeated root of the coordinate polynomial modulo p.
The p=2 case is handled using the actual discriminant divisibility and the
integral order convention, while odd primes use the invertibility of 2. -/
theorem ramified_repeated_root_exists
    {T D : Int} {p : Nat}
    (hp : QuadraticPowerContent.IsPrime p)
    (_hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ s : Int,
      (p : Int) ∣ quadF T D s ∧
      (p : Int) ∣ quadDeriv T s := by
  have hpNat : Nat.Prime p := Nat.prime_def.mpr hp
  by_cases hp2 : p = 2
  · subst p
    have hT2 : (2 : Int) ∣ T ^ 2 := by
      have heq : T ^ 2 = QuadraticPowerContent.disc T D + 4 * D := by
        simp [QuadraticPowerContent.disc]
      rw [heq]
      exact Int.dvd_add hdisc ⟨2 * D, by ring⟩
    have hT : (2 : Int) ∣ T := QuadraticPowerContent.isPrime_two.dvd_pow_int hT2
    refine ⟨D, ?_, ?_⟩
    · have hDD : (2 : Int) ∣ D ^ 2 + D := by
        rcases Int.even_or_odd D with hEven | hOdd
        · rcases hEven with ⟨k, hk⟩
          refine ⟨2 * k^2 + k, ?_⟩
          rw [hk]
          ring
        · rcases hOdd with ⟨k, hk⟩
          refine ⟨2 * k^2 + 3*k + 1, ?_⟩
          rw [hk]
          ring
      rcases hT with ⟨t, ht⟩
      have hTD : (2 : Int) ∣ T * D := by
        refine ⟨t * D, ?_⟩
        rw [ht]
        ring
      have hsum := Int.dvd_add hDD hTD
      have hsum' : (2 : Int) ∣ D ^ 2 + T * D + D := by
        simpa [add_assoc, add_left_comm, add_comm] using hsum
      simpa [quadF] using hsum'
    · rcases hT with ⟨t, ht⟩
      refine ⟨D + t, ?_⟩
      rw [ht]
      simp [quadDeriv]
      ring
  · have hpodd : p % 2 = 1 := (hpNat.eq_two_or_odd).resolve_left hp2
    obtain ⟨s, hs⟩ := linear_root_mod_prime hpNat hpodd (q := T)
    refine ⟨s, ?_, ?_⟩
    · have hsq : (p : Int) ∣ (2*s + T)^2 := dvd_pow hs (by decide)
      have hfour : (p : Int) ∣ 4 * quadF T D s := by
        have heq : 4 * quadF T D s = (2*s + T)^2 - QuadraticPowerContent.disc T D := by
          simp [quadF, QuadraticPowerContent.disc]
          ring
        rw [heq]
        exact Int.dvd_sub hsq hdisc
      have h4cop : Nat.Coprime p 4 := by
        have hnot : ¬ p ∣ 4 := by
          intro hd
          have hd2 : p ∣ 2^2 := by norm_num at hd ⊢; exact hd
          have hd1 : p ∣ 2 := hpNat.dvd_of_dvd_pow hd2
          exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd1 |>.resolve_left hpNat.ne_one)
        exact (hpNat.coprime_iff_not_dvd).mpr hnot
      have hnat : p ∣ (4 * quadF T D s).natAbs :=
        (Int.ofNat_dvd_left).mp hfour
      have hcop : Nat.Coprime p (4 : Nat) := h4cop
      have hdivnat : p ∣ (quadF T D s).natAbs := by
        apply hcop.dvd_of_dvd_mul_left
        simpa [Int.natAbs_mul] using hnat
      exact (Int.ofNat_dvd_left).mpr hdivnat
    · simpa [quadDeriv] using hs

end QpcMulti

namespace QpcMulti

private theorem ramified_pair_distance (h : Nat) (hh : 1 ≤ h) :
    actualDistance [2*h+1, 2*h] h = h := by
  have hne : h ≠ 0 := by omega
  have hmem0 := (referenceMem_ramified_pair h hh 0).mpr (Or.inl rfl)
  have hup : actualDistance [2*h+1,2*h] h ≤ h := by
    calc
      actualDistance [2*h+1,2*h] h ≤ absDiff h 0 :=
        actualDistance_lower _ _ hmem0
      _ = h := by simp [absDiff, hne]
  obtain ⟨y, hy, heq⟩ := actualDistance_attained [2*h+1,2*h] h
  have hy' := (referenceMem_ramified_pair h hh y).mp hy
  rw [heq]
  have hle2 : h ≤ 2*h := by omega
  rcases hy' with rfl | rfl <;> simp [absDiff, hne, hle2] <;> omega

/-- The repeated-root pair is constructed from the actual ramified order data. -/
theorem ramified_two_factor_attainment
    {T D : Int} {p f h : Nat}
    (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ s r : Int,
      r = s + 1 ∧
      (∀ x ∈ [homogeneousWitness f s, homogeneousWitness f r],
        x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ [homogeneousWitness f s, homogeneousWitness f r],
        globallyPrimitive x) ∧
      (∀ x ∈ [homogeneousWitness f s, homogeneousWitness f r],
        locallyPrimitive p x) ∧
      (∀ x ∈ [homogeneousWitness f s, homogeneousWitness f r],
        orderNorm T D f x ≠ 0) ∧
      (List.map (orderNormValuation T D f p)
        [homogeneousWitness f s, homogeneousWitness f r] = [2*h+1, 2*h]) ∧
      orderContentVal p
        (orderProduct T D f [homogeneousWitness f s, homogeneousWitness f r]) = h ∧
      actualDistance
        (List.map (orderNormValuation T D f p)
          [homogeneousWitness f s, homogeneousWitness f r])
        (orderContentVal p
          (orderProduct T D f [homogeneousWitness f s, homogeneousWitness f r])) = h := by
  obtain ⟨s, hsdiv, hsderiv⟩ := ramified_repeated_root_exists hp hmax hdisc
  let r : Int := s + 1
  have hFrid : quadF T D r = quadF T D s + quadDeriv T s + 1 := by
    dsimp [r, quadF, quadDeriv]
    ring
  have hFrunit : ¬ (p : Int) ∣ quadF T D r := by
    intro hdiv
    have hsum : (p : Int) ∣ quadF T D s + quadDeriv T s :=
      Int.dvd_add hsdiv hsderiv
    have hone : (p : Int) ∣ (1 : Int) := by
      have hdiv' : (p : Int) ∣ quadF T D s + quadDeriv T s + 1 := by
        convert hdiv using 1
        exact hFrid.symm
      have hsub := Int.dvd_sub hdiv' hsum
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hone))
  have hFrne : quadF T D r ≠ 0 := by
    intro hz
    apply hFrunit
    rw [hz]
    exact dvd_zero _
  have hcrunit : ¬ (p : Int) ∣ r + s + T := by
    intro hdiv
    have hone : (p : Int) ∣ (1 : Int) := by
      have hdiv' : (p : Int) ∣ (2*s + T + 1) := by
        convert hdiv using 1
        dsimp [r]
        ring
      have hderiv' : (p : Int) ∣ 2*s + T := by simpa [quadDeriv] using hsderiv
      have hsub := Int.dvd_sub hdiv' hderiv'
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hone))
  have hprim_s : ¬ p ∣ Int.gcd s 1 := by
    intro hd
    have hd1 : p ∣ 1 := dvd_trans hd (by simp)
    exact hp.ne_one (Nat.dvd_one.mp hd1)
  have hsne : quadF T D s ≠ 0 := by
    intro hz
    have hsq : (p : Int)^2 ∣ QuadraticPowerContent.qNorm T D s 1 := by
      rw [show QuadraticPowerContent.qNorm T D s 1 = quadF T D s by
        simp [QuadraticPowerContent.qNorm, quadF], hz]
      exact dvd_zero _
    exact (QuadraticPowerContent.not_sq_dvd_norm_of_locallyMaximal
      (T := T) (D := D) (a := s) (b := 1) (p := p) hp hmax hprim_s hdisc) hsq
  have hsval : QuadraticPowerContent.intVal p (quadF T D s) = 1 := by
    apply (QuadraticPowerContent.intVal_eq_iff hp.two_le hsne).mpr
    refine ⟨by simpa [pow_one] using hsdiv, ?_⟩
    intro hsq
    exact (QuadraticPowerContent.not_sq_dvd_norm_of_locallyMaximal
      (T := T) (D := D) (a := s) (b := 1) (p := p) hp hmax hprim_s hdisc) (by
        simpa [QuadraticPowerContent.qNorm, quadF] using hsq)
  have hrval : QuadraticPowerContent.intVal p (quadF T D r) = 0 := by
    apply (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hFrne).mpr
    exact hFrunit
  let xS : QPair := homogeneousWitness f s
  let xR : QPair := homogeneousWitness f r
  have hxS : xS ≠ ⟨0,0⟩ := by
    dsimp [xS]
    exact homogeneous_witness_nonzero f s
  have hxR : xR ≠ ⟨0,0⟩ := by
    dsimp [xR]
    exact homogeneous_witness_nonzero f r
  have hgS : globallyPrimitive xS := by
    dsimp [xS, globallyPrimitive, content, homogeneousWitness]
    simp
  have hgR : globallyPrimitive xR := by
    dsimp [xR, globallyPrimitive, content, homogeneousWitness]
    simp
  have hlS : locallyPrimitive p xS := by
    dsimp [xS]
    exact homogeneous_locallyPrimitive hp s
  have hlR : locallyPrimitive p xR := by
    dsimp [xR]
    exact homogeneous_locallyPrimitive hp r
  have hnS : orderNorm T D f xS ≠ 0 := by
    dsimp [xS]
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hsne
  have hnR : orderNorm T D f xR ≠ 0 := by
    dsimp [xR]
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hFrne
  have hvS : orderNormValuation T D f p xS = 2*h+1 := by
    dsimp [xS]
    exact homogeneous_factor_valuation_eq hp hf hh hsne hsval
  have hvR : orderNormValuation T D f p xR = 2*h := by
    dsimp [xR]
    exact homogeneous_factor_valuation_eq hp hf hh hFrne hrval
  have hprod : orderProduct T D f [xS,xR] =
      ⟨(f : Int)^2 * (s*r-D), (f : Int) * (r+s+T)⟩ := by
    dsimp [xS, xR, homogeneousWitness, orderProduct, orderMul]
    congr 1 <;> ring
  have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  have hcne : r + s + T ≠ 0 := by
    intro hz
    apply hcrunit
    rw [hz]
    exact dvd_zero _
  have hvalf : QuadraticPowerContent.intVal p (f : Int) = h := by
    simpa [conductorVal] using hh
  have hvalc : QuadraticPowerContent.intVal p (r+s+T) = 0 := by
    apply (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hcne).mpr
    exact hcrunit
  have hvalB : QuadraticPowerContent.intVal p ((f : Int) * (r+s+T)) = h := by
    rw [QuadraticPowerContent.intVal_mul hp hf0 hcne, hvalf, hvalc]
    simp
  have hcontent : orderContentVal p (orderProduct T D f [xS,xR]) = h := by
    rw [hprod]
    unfold orderContentVal
    by_cases hA : (f : Int)^2 * (s*r-D) = 0
    · rw [hA, Int.gcd_zero_left]
      exact hvalB
    · rw [QuadraticPowerContent.intVal_gcd hp.two_le hA
        (mul_ne_zero hf0 hcne)]
      have hsrd : s*r-D ≠ 0 := by
        intro hz
        apply hA
        rw [hz]
        simp
      have hvalA : QuadraticPowerContent.intVal p ((f : Int)^2 * (s*r-D)) ≥ h := by
        rw [QuadraticPowerContent.intVal_mul hp (pow_ne_zero _ hf0) hsrd]
        rw [QuadraticPowerContent.intVal_pow hp hf0]
        omega
      rw [hvalB]
      exact Nat.min_eq_right hvalA
  have hvals : (List.map (orderNormValuation T D f p) [xS,xR]) =
      [2*h+1,2*h] := by simp [hvS, hvR]
  have hdist : actualDistance [2*h+1,2*h] h = h :=
    ramified_pair_distance h hhpos
  refine ⟨s, r, rfl, ?_, ?_, ?_, ?_, hvals, hcontent, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton] at hx
    have hxeq : x = xS ∨ x = xR := by simpa [xS, xR] using hx
    rcases hxeq with rfl | rfl
    · exact hxS
    · exact hxR
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton] at hx
    have hxeq : x = xS ∨ x = xR := by simpa [xS, xR] using hx
    rcases hxeq with rfl | rfl
    · exact hgS
    · exact hgR
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton] at hx
    have hxeq : x = xS ∨ x = xR := by simpa [xS, xR] using hx
    rcases hxeq with rfl | rfl
    · exact hlS
    · exact hlR
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton] at hx
    have hxeq : x = xS ∨ x = xR := by simpa [xS, xR] using hx
    rcases hxeq with rfl | rfl
    · exact hnS
    · exact hnR
  · rw [hvals, hcontent]
    exact hdist

/-- Fixed-order ramified attainment, with all factors and proof obligations
exported after padding the constructed pair by order units. -/
theorem ramified_fixed_order_attainment
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ xs : List QPair, xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h := by
  obtain ⟨s, r, hsr, hnz2, hglob2, hloc2, hnorm2, hvals2, hcontent2, hdist2⟩ :=
    ramified_two_factor_attainment hhpos hp hf hh hmax hdisc
  let xS : QPair := homogeneousWitness f s
  let xR : QPair := homogeneousWitness f r
  let xs : List QPair := [xS,xR] ++ List.replicate (m-2) orderUnit
  have hmemS : xS ∈ [homogeneousWitness f s, homogeneousWitness f r] := by
    simp [xS]
  have hmemR : xR ∈ [homogeneousWitness f s, homogeneousWitness f r] := by
    simp [xR]
  have hlen : xs.length = m := by
    dsimp [xs]
    simp
    omega
  have hnonzero : ∀ x ∈ xs, x ≠ ⟨0,0⟩ := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with hx' | hx
    · subst x
      exact hnz2 xS hmemS
    · rcases List.mem_cons.mp hx with hx' | hx
      · subst x
        exact hnz2 xR hmemR
      · have hu : x = orderUnit := (List.mem_replicate.mp hx).2
        simpa [hu] using orderUnit_nonzero
  have hglob : ∀ x ∈ xs, globallyPrimitive x := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with hx' | hx
    · subst x
      exact hglob2 xS hmemS
    · rcases List.mem_cons.mp hx with hx' | hx
      · subst x
        exact hglob2 xR hmemR
      · have hu : x = orderUnit := (List.mem_replicate.mp hx).2
        simpa [hu] using orderUnit_globallyPrimitive
  have hloc : ∀ x ∈ xs, locallyPrimitive p x := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with hx' | hx
    · subst x
      exact hloc2 xS hmemS
    · rcases List.mem_cons.mp hx with hx' | hx
      · subst x
        exact hloc2 xR hmemR
      · have hu : x = orderUnit := (List.mem_replicate.mp hx).2
        simpa [hu] using orderUnit_locallyPrimitive p hp.two_le
  have hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0 := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with hx' | hx
    · subst x
      exact hnorm2 xS hmemS
    · rcases List.mem_cons.mp hx with hx' | hx
      · subst x
        exact hnorm2 xR hmemR
      · have hu : x = orderUnit := (List.mem_replicate.mp hx).2
        rw [hu, orderUnit_norm]
        norm_num
  have hprod : orderProduct T D f xs = orderProduct T D f [xS,xR] := by
    dsimp [xs]
    exact orderProduct_append_units T D f [xS,xR] (m-2)
  have hvals2' : [xS,xR].map (orderNormValuation T D f p) =
      [2*h+1,2*h] := by simpa [xS, xR] using hvals2
  have hcontent2' : orderContentVal p (orderProduct T D f [xS,xR]) = h := by
    simpa [xS, xR] using hcontent2
  have hdist2' : actualDistance ([xS,xR].map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f [xS,xR])) = h := by
    simpa [xS, xR] using hdist2
  have hvals : xs.map (orderNormValuation T D f p) =
      [2*h+1,2*h] ++ List.replicate (m-2) 0 := by
    change ([xS,xR] ++ List.replicate (m-2) orderUnit).map
      (orderNormValuation T D f p) = _
    rw [List.map_append, hvals2']
    simp [orderUnit_normValuation T D f p hp.two_le]
  refine ⟨xs, hlen, hnonzero, hglob, hloc, hnorm, ?_⟩
  rw [hprod, hcontent2', hvals, actualDistance_append_zeros_eq]
  simpa [hvals2', hcontent2'] using hdist2'

end QpcMulti

namespace QpcMulti

/-- Fixed-coordinate split maximum: the concrete upper theorem and the same
constructed homogeneous witness occur in one statement. -/
theorem split_exact_maximum_pos
    {T D : Int} {p f h m U : Nat} {s1 : Int}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hU : max 1 (2 * (m - 2) * h) ≤ U) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ (m-1)*h) ∧
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = (m-1)*h := by
  constructor
  · intro xs hlen hx hprim hnorm
    have hu := concrete_split_upper xs (by omega) hp hf hh hdisc hs hx hprim hnorm
    simpa [hlen] using hu
  · obtain ⟨w⟩ := homogeneous_split_attainment_with_witness
      hm hhpos hp hf hh hdisc hs hU
    refine ⟨w.factors, w.factor_count, w.factor_nonzero,
      w.globally_primitive, w.locally_primitive, w.norm_nonzero, ?_⟩
    exact w.distance

/-- Fixed-coordinate inert maximum for every positive conductor valuation. -/
theorem inert_exact_maximum_pos
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ h) ∧
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h := by
  constructor
  · intro xs hlen hx hprim hnorm
    apply concrete_inert_nonsplit_upper xs (by omega) hp hf hh hinert hx hprim hnorm
  · obtain ⟨xs, hlen, hnz, hglob, hloc, hnorm, hdist⟩ :=
      inert_fixed_order_attainment hm hhpos hp hf hh hinert
    exact ⟨xs, hlen, hnz, hglob, hloc, hnorm, hdist⟩

/-- Fixed-coordinate ramified maximum for every positive conductor valuation. -/
theorem ramified_exact_maximum_pos
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ h) ∧
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h := by
  constructor
  · intro xs hlen hx hprim hnorm
    apply concrete_ramified_nonsplit_upper xs (by omega) hp hf hh hmax hdisc hx hprim hnorm
  · obtain ⟨xs, hlen, hnz, hglob, hloc, hnorm, hdist⟩ :=
      ramified_fixed_order_attainment hm hhpos hp hf hh hmax hdisc
    exact ⟨xs, hlen, hnz, hglob, hloc, hnorm, hdist⟩

/-- At zero conductor valuation the unit witness attains the zero upper bound. -/
theorem units_exact_maximum_zero
    {T D : Int} {p f m : Nat}
    (hm : 2 ≤ m) (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f) :
    let xs : List QPair := List.replicate m orderUnit
    xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      (∀ x ∈ xs, orderNormValuation T D f p x = 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = 0 := by
  exact units_boundary_attainment_int hm hp hf

end QpcMulti

namespace QpcMulti

/-- Split upper and unit attainment at conductor valuation zero. -/
theorem split_exact_maximum_zero
    {T D : Int} {p f m : Nat} {s1 : Int}
    (hm : 2 ≤ m) (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = 0)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ 0) ∧
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = 0 := by
  constructor
  · intro xs hlen hx hprim hnorm
    have hu := concrete_split_upper xs (by omega) hp hf hh hdisc hs hx hprim hnorm
    simpa [hlen] using hu
  · have hu := units_boundary_attainment_int (T := T) (D := D)
      (p := p) (f := f) hm hp hf
    dsimp at hu
    rcases hu with ⟨hlen, hnz, hglob, hloc, hnorm, _hv, hdist⟩
    exact ⟨List.replicate m orderUnit, hlen, hnz, hglob, hloc, hnorm, hdist⟩

/-- Inert upper and unit attainment at conductor valuation zero. -/
theorem inert_exact_maximum_zero
    {T D : Int} {p f m : Nat}
    (hm : 2 ≤ m) (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = 0)
    (hinert : CoordinateInertAt T D p) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ 0) ∧
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = 0 := by
  constructor
  · intro xs hlen hx hprim hnorm
    have hu := concrete_inert_nonsplit_upper xs (by omega) hp hf hh hinert hx hprim hnorm
    simpa using hu
  · have hu := units_boundary_attainment_int (T := T) (D := D)
      (p := p) (f := f) hm hp hf
    dsimp at hu
    rcases hu with ⟨hlen, hnz, hglob, hloc, hnorm, _hv, hdist⟩
    exact ⟨List.replicate m orderUnit, hlen, hnz, hglob, hloc, hnorm, hdist⟩

/-- Ramified upper and unit attainment at conductor valuation zero. -/
theorem ramified_exact_maximum_zero
    {T D : Int} {p f m : Nat}
    (hm : 2 ≤ m) (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = 0)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ 0) ∧
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = 0 := by
  constructor
  · intro xs hlen hx hprim hnorm
    have hu := concrete_ramified_nonsplit_upper xs (by omega) hp hf hh hmax hdisc hx hprim hnorm
    simpa using hu
  · have hu := units_boundary_attainment_int (T := T) (D := D)
      (p := p) (f := f) hm hp hf
    dsimp at hu
    rcases hu with ⟨hlen, hnz, hglob, hloc, hnorm, _hv, hdist⟩
    exact ⟨List.replicate m orderUnit, hlen, hnz, hglob, hloc, hnorm, hdist⟩

end QpcMulti

namespace QpcMulti

/-- The split exact maximum with the lift depth chosen internally. -/
theorem split_exact_maximum_fixed
    {T D : Int} {p f h m : Nat} {s1 : Int}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ (m-1)*h) ∧
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = (m-1)*h := by
  exact split_exact_maximum_pos (U := max 1 (2 * (m - 2) * h))
    hm hhpos hp hf hh hdisc hs (by rfl)

end QpcMulti
