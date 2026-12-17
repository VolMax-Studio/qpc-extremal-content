import QpcMulti.SplitExtremizerS14

namespace QpcMulti

/-! S0.15: orientation-preserving split lifts and mixed extremizers. -/

theorem mixed_gap_s15 (E k n : Nat) (hE : 1 ≤ E) :
    E ≤ absDiff ((2*n+1)*E) (2*E*k) := by
  unfold absDiff
  by_cases hle : (2*n+1)*E ≤ 2*E*k
  · simp [hle]
    by_cases hk : n+1 ≤ k
    · have hmul : (2*n+1)*E + E ≤ 2*E*k := by
        calc
          (2*n+1)*E + E = 2*(n+1)*E := by ring
          _ ≤ 2*k*E := by gcongr
          _ = 2*E*k := by ring
      omega

    · have hk' : k ≤ n := by omega
      have hmul : 2*E*k ≤ (2*n)*E := by
        calc
          2*E*k = 2*k*E := by ring
          _ ≤ 2*n*E := by gcongr
      have hid : (2*n+1)*E = (2*n)*E + E := by ring
      rw [hid] at hle
      omega
  · simp [hle]
    by_cases hk : n+1 ≤ k
    · have hmul : (2*n+1)*E + E ≤ 2*E*k := by
        calc
          (2*n+1)*E + E = 2*(n+1)*E := by ring
          _ ≤ 2*k*E := by gcongr
          _ = 2*E*k := by ring
      omega
    · have hk' : k ≤ n := by omega
      have hmul : 2*E*k ≤ 2*n*E := by
        calc
          2*E*k = 2*k*E := by ring
          _ ≤ 2*n*E := by gcongr
      have hteq : (2*n+1)*E = 2*n*E + E := by ring
      omega

/- The homogeneous arithmetic family reaches the target exactly precisely at
   the universal residual-depth threshold.  This is a combinatorial statement;
   field-theoretic existence remains supplied by the concrete lift theorem. -/
theorem homogeneous_distance_threshold_iff_s15
    (m h u : Nat) (hm : 3 ≤ m) (hh : 1 ≤ h) :
    actualDistance (List.replicate m (2*h+u)) ((m-1)*h) = (m-1)*h ↔
      2*(m-2)*h ≤ u := by
  constructor
  · intro heq
    by_contra hnot
    have hult : u < 2*(m-2)*h := Nat.lt_of_not_ge hnot
    have hEpos : 0 < (m-1)*h := Nat.mul_pos (by omega) hh
    have hident : 2*((m-1)*h) = 2*h + 2*(m-2)*h := by
      have hmrel : m-1 = (m-2)+1 := by omega
      rw [hmrel]
      ring
    have hwpos : 0 < 2*h+u := by omega
    have hwlt : 2*h+u < 2*((m-1)*h) := by
      rw [hident]
      omega
    have hmem : referenceMem (List.replicate m (2*h+u)) (2*h+u) := by
      apply (referenceMem_replicate_iff m (2*h+u) (2*h+u)).mpr
      refine ⟨1, ?_, by simp⟩
      omega
    have hlow := actualDistance_lower (List.replicate m (2*h+u))
      ((m-1)*h) hmem
    have habs : absDiff ((m-1)*h) (2*h+u) < (m-1)*h := by
      unfold absDiff
      by_cases hle : (m-1)*h ≤ 2*h+u
      · rw [if_pos hle]
        omega
      · rw [if_neg hle]
        omega
    omega
  · intro hu
    exact homogeneous_distance_arithmetic m h u (by omega) hh hu

/-- An exact-depth evaluation can be chosen in the selected split-root residue
class.  The existing exact-depth theorem supplies the valuation; if it lands
at the other simple root, the involution `r ↦ -T-r` preserves `quadF` and
moves it to the selected class. -/
theorem exact_depth_root_exists_oriented_s15
    {T D : Int} {p U : Nat} (hp : Nat.Prime p)
    {s1 : Int}
    (hroot : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hU : 1 ≤ U) :
    ∃ r : Int, quadF T D r ≠ 0 ∧
      QuadraticPowerContent.intVal p (quadF T D r) = U ∧
      (p : Int) ∣ r + s1 := by
  obtain ⟨r, hrne, hrv⟩ := exact_depth_root_exists hp hroot hdisc hU
  have hdiv : (p : Int) ∣ quadF T D r := by
    by_contra hn
    have hz0 : QuadraticPowerContent.intVal p (quadF T D r) = 0 :=
      (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hrne).mpr hn
    omega
  have hzpair : QuadraticPowerContent.QPair.norm T D ⟨r, 1⟩ = quadF T D r := by
    simp [QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm, quadF]
  have hdiv' : (p : Int) ∣ QuadraticPowerContent.QPair.norm T D ⟨r, 1⟩ := by
    simpa [hzpair] using hdiv
  have heither := (split_norm_dvd_iff_either (show QuadraticPowerContent.IsPrime p
      from Nat.prime_def.mp hp) hroot ⟨r, 1⟩).mp hdiv'
  rcases heither with hfirst | hsecond
  · exact ⟨r, hrne, hrv, by simpa using hfirst⟩
  · let r' : Int := -T-r
    have hF : quadF T D r' = quadF T D r := by
      dsimp [r', quadF]
      ring
    have hcongr : (p : Int) ∣ r' + s1 := by
      have hn : (p : Int) ∣ -(r + (T-s1)) := by
        simpa [neg_add] using (dvd_neg.mpr hsecond)
      simpa [r', sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hn
    exact ⟨r', by simpa [hF] using hrne, by simpa [hF] using hrv, hcongr⟩

/-- Homogeneous factors have the normalized ambient coordinates obtained by
removing the full p-content from the conductor. -/
theorem homogeneous_normalized_coordinates_s15
    {p f h : Nat} (hp : Nat.Prime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h) (r : Int) :
    ∃ q : Int,
      (f : Int) = (p : Int)^h * q ∧
      (ambientCoords (normalizedAmbient p f (homogeneousWitness f r))).a = q*r ∧
      (ambientCoords (normalizedAmbient p f (homogeneousWitness f r))).b = q := by
  have hfdvd_nat : p ^ h ∣ f := by
    have hval : QuadraticPowerContent.intVal p (f : Int) = h := by
      simpa [conductorVal] using hh
    have hne : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
    have hi := (QuadraticPowerContent.intVal_eq_iff hp.two_le hne).mp hval
    exact_mod_cast hi.1
  have hfdvd : (p : Int)^h ∣ (f : Int) := by exact_mod_cast hfdvd_nat
  let q : Int := (f : Int) / (p : Int)^h
  have hq : (f : Int) = (p : Int)^h * q := by
    dsimp [q]
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hfdvd).symm
  have hc : ambientContentVal p f (homogeneousWitness f r) = h :=
    homogeneous_factor_content_eq hf hh r
  have hpows : (p : Int)^h ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have ha : ((f : Int) * r) / (p : Int)^h = q*r := by
    rw [hq]
    calc
      ((p : Int)^h * q * r) / (p : Int)^h = (q*r * (p : Int)^h) / (p : Int)^h := by ring
      _ = q*r := Int.mul_ediv_cancel (q*r) hpows
  have hb : ((f : Int) * (1 : Int)) / (p : Int)^h = q := by
    rw [show (f : Int) * (1 : Int) = (f : Int) by ring]
  refine ⟨q, hq, ?_, ?_⟩
  · change ((homogeneousWitness f r).a /
      (p : Int)^ambientContentVal p f (homogeneousWitness f r)) = q*r
    rw [hc]
    simpa [homogeneousWitness] using ha
  · change (((f : Int) * (homogeneousWitness f r).b) /
      (p : Int)^ambientContentVal p f (homogeneousWitness f r)) = q
    rw [hc]
    simpa [homogeneousWitness] using hb

/-- A homogeneous factor lifted in the chosen root class has exactly the
chosen split orientation and exact residual depth. -/
theorem homogeneous_orientation_s15
    {T D : Int} {p f h U : Nat} {s1 r : Int}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D)
    (hrne : quadF T D r ≠ 0)
    (hrv : QuadraticPowerContent.intVal p (quadF T D r) = U)
    (hcongr : (p : Int) ∣ r + s1) :
    splitFirstResidual T D p f s1 (homogeneousWitness f r) = U ∧
      splitSecondResidual T D p f s1 (homogeneousWitness f r) = 0 := by
  have hpnat : Nat.Prime p := Nat.prime_def.mpr hp
  obtain ⟨q, hfq, hza, hzb⟩ := homogeneous_normalized_coordinates_s15 hpnat hf hh r
  let z : QuadraticPowerContent.QPair :=
    ambientCoords (normalizedAmbient p f (homogeneousWitness f r))
  have hzprim := normalizedAmbient_localPrimitive hp hf (homogeneous_witness_nonzero f r)
  have hzprim' : ¬ (p : Int) ∣ Int.gcd z.a z.b := by
    simpa [z, ambientCoords] using hzprim
  have hqunit : ¬ (p : Int) ∣ q := by
    intro hq
    apply hzprim'
    rw [hza, hzb]
    have hg := Int.dvd_gcd (a := q*r) (b := q) (c := p)
      (dvd_mul_of_dvd_left hq r) hq
    have hgi : (p : Int) ∣ Int.gcd (q*r) q := by exact_mod_cast hg
    simpa [mul_comm, Int.gcd_comm] using hgi
  have hfirst : (p : Int) ∣ z.a + s1*z.b := by
    rw [hza, hzb]
    have hd := dvd_mul_of_dvd_left hcongr q
    simpa [mul_add, add_mul, add_comm, add_left_comm, add_assoc, mul_comm] using hd
  have hnormx : orderNorm T D f (homogeneousWitness f r) ≠ 0 := by
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hrne
  have hnormz : QuadraticPowerContent.QPair.norm T D z ≠ 0 := by
    dsimp [z, ambientCoords]
    exact normalizedAmbient_norm_ne_zero hp hf (homogeneous_witness_nonzero f r) hnormx
  have hnormdiv : (p : Int) ∣ QuadraticPowerContent.QPair.norm T D z :=
    (split_norm_dvd_iff_either hp hs z).mpr (Or.inl hfirst)
  have hu_pos : 0 < QuadraticPowerContent.intVal p
      (QuadraticPowerContent.QPair.norm T D z) := by
    have hne : QuadraticPowerContent.intVal p
        (QuadraticPowerContent.QPair.norm T D z) ≠ 0 := by
      intro hz0
      exact hqunit (by
        have hznot := (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hnormz).mp hz0
        exact (hznot hnormdiv).elim)
    exact Nat.pos_of_ne_zero hne
  have hsecond : ¬ (p : Int) ∣ z.a + (T-s1)*z.b := by
    intro h2
    have hmul : (p : Int) ∣ ((T-s1)-s1)*z.b := by
      have hid : ((T-s1)-s1)*z.b =
          (z.a + (T-s1)*z.b) - (z.a + s1*z.b) := by ring
      rw [hid]
      exact Int.dvd_sub h2 hfirst
    rw [hzb] at hmul
    rcases hp.dvd_mul_int hmul with hroot | hq
    · exact split_root_diff_not_dvd hp hdisc hs hroot
    · exact hqunit hq
  have hfirst_def : splitFirstResidual T D p f s1 (homogeneousWitness f r) =
      QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D z) := by
    simp [splitFirstResidual, z, hfirst]
  have hsecond_def : splitSecondResidual T D p f s1 (homogeneousWitness f r) = 0 := by
    simp [splitSecondResidual, z, hsecond]
  have hvalnorm : QuadraticPowerContent.intVal p
      (QuadraticPowerContent.QPair.norm T D z) = U := by
    have hv := normalizedAmbient_valuation hp hf (homogeneous_witness_nonzero f r) hnormx
    have hcx := homogeneous_factor_content_eq hf hh r
    have hvx := homogeneous_factor_valuation_eq hp hf hh hrne hrv
    change QuadraticPowerContent.intVal p
        (qNorm T D (adapted f (homogeneousWitness f r))) = 2*h + U at hvx
    have hv' : 2*h + U = 2*h +
        QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D z) := by
      calc
        2*h + U = QuadraticPowerContent.intVal p
            (qNorm T D (adapted f (homogeneousWitness f r))) := hvx.symm
        _ = 2 * ambientContentVal p f (homogeneousWitness f r) +
            QuadraticPowerContent.intVal p
              (qNorm T D (normalizedAmbient p f (homogeneousWitness f r))) := hv
        _ = 2*h + QuadraticPowerContent.intVal p
            (QuadraticPowerContent.QPair.norm T D z) := by
              simp [hcx, z, ambientCoords, QpcMulti.qNorm,
                QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm]
    omega
  exact ⟨by rw [hfirst_def, hvalnorm], hsecond_def⟩

/-- The mixed family is packaged with all semantic witness obligations and the
actual distance equality. -/
structure MixedExtremizerWitness (T D : Int) (p f h m : Nat) (s1 : Int) where
  firstRoot : Int
  secondRoot : Int
  firstRoot_nonzero : quadF T D firstRoot ≠ 0
  secondRoot_nonzero : quadF T D secondRoot ≠ 0
  firstRoot_depth : QuadraticPowerContent.intVal p (quadF T D firstRoot) = 2*(m-2)*h
  secondRoot_depth : QuadraticPowerContent.intVal p (quadF T D secondRoot) = m*(2*(m-2)*h)
  factors : List QPair
  factors_eq : factors = List.replicate (m-1) (homogeneousWitness f firstRoot) ++
    [homogeneousWitness f secondRoot]
  factor_count : factors.length = m
  factor_nonzero : ∀ x ∈ factors, x ≠ ⟨0,0⟩
  globally_primitive : ∀ x ∈ factors, globallyPrimitive x
  locally_primitive : ∀ x ∈ factors, locallyPrimitive p x
  norm_nonzero : ∀ x ∈ factors, orderNorm T D f x ≠ 0
  positive_norm_valuation : ∀ x ∈ factors,
    0 < orderNormValuation T D f p x
  weights : factors.map (orderNormValuation T D f p) =
    List.replicate (m-1) (2*h+2*(m-2)*h) ++ [2*h+m*(2*(m-2)*h)]
  first_residual_total :
    splitFirstTotal T D p f s1 factors = (m-1)*(2*(m-2)*h)
  second_residual_total :
    splitSecondTotal T D p f s1 factors = m*(2*(m-2)*h)
  ambient_content : ambientContentVal p f (orderProduct T D f factors) =
    m*h + (m-1)*(2*(m-2)*h)
  order_content : orderContentVal p (orderProduct T D f factors) =
    (m-1)*h + (m-1)*(2*(m-2)*h)
  distance : actualDistance (factors.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f factors)) = (m-1)*h
  both_orientations : 0 < splitFirstTotal T D p f s1 factors ∧
    0 < splitSecondTotal T D p f s1 factors

theorem mixed_order_content_closed_s15 (m h : Nat) (hm : 3 ≤ m) :
    (m-1)*h + (m-1)*(2*(m-2)*h) = (2*m-3)*((m-1)*h) := by
  have hm2rel : m = (m-2)+2 := by omega
  have hm1rel : m-1 = (m-2)+1 := by omega
  rw [hm1rel, hm2rel]
  have hsub : m - 2 + 2 - 2 = m-2 := by omega
  have hR : 2*(m-2+2) - 3 = 1 + 2*(m-2) := by omega
  rw [hsub, hR]
  ring

theorem mixed_split_closed_form_s15
    {T D : Int} {p f h m : Nat} {s1 : Int}
    (w : MixedExtremizerWitness T D p f h m s1) (hm : 3 ≤ m) :
    orderContentVal p (orderProduct T D f w.factors) =
        (2*m-3)*((m-1)*h) ∧
      w.factors.map (orderNormValuation T D f p) =
        List.replicate (m-1) (2*((m-1)*h)) ++
          [(m-1)*(2*((m-1)*h))] := by
  have hfirst : 2*h + 2*(m-2)*h = 2*((m-1)*h) := by
    have hmrel : m-1 = (m-2)+1 := by omega
    rw [hmrel]
    ring
  have hsecond : 2*h + m*(2*(m-2)*h) =
      (m-1)*(2*((m-1)*h)) := by
    have hm2rel : m = (m-2)+2 := by omega
    have hm1rel : m-1 = (m-2)+1 := by omega
    rw [hm1rel, hm2rel]
    have hsub : m - 2 + 2 - 2 = m-2 := by omega
    rw [hsub]
    ring
  constructor
  · rw [w.order_content]
    exact mixed_order_content_closed_s15 m h hm
  · rw [w.weights, hfirst, hsecond]

/-- The concrete mixed family at the universal split threshold. -/
theorem mixed_split_attainment_s15
    {T D : Int} {p f h m : Nat} {s1 : Int}
    (hm : 3 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T*s1 + D) :
    Nonempty (MixedExtremizerWitness T D p f h m s1) := by
  let U : Nat := 2*(m-2)*h
  have hm2 : 1 ≤ m-2 := by omega
  have hUpos : 1 ≤ U := by
    dsimp [U]
    have h2m : 0 < 2*(m-2) := Nat.mul_pos (by omega) (by omega)
    have hposU : 0 < (2*(m-2))*h := Nat.mul_pos h2m (by omega)
    omega
  obtain ⟨r1, hr1ne, hr1v, hr1c⟩ := exact_depth_root_exists_oriented_s15
    (T:=T) (D:=D) (p:=p) (U:=U) (Nat.prime_def.mpr hp) hs hdisc hUpos
  have hs2 : (p : Int) ∣ (T-s1)^2 - T*(T-s1) + D := split_root_swap_s14 hs
  obtain ⟨r2, hr2ne, hr2v, hr2c⟩ := exact_depth_root_exists_oriented_s15
    (T:=T) (D:=D) (p:=p) (U:=m*U) (Nat.prime_def.mpr hp) hs2 hdisc (by
      have hposU : 0 < U := Nat.lt_of_lt_of_le (by omega) hUpos
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) hposU))
  let x1 := homogeneousWitness f r1
  let x2 := homogeneousWitness f r2
  let xs : List QPair := List.replicate (m-1) x1 ++ [x2]
  have hx1 : x1 ≠ ⟨0,0⟩ := by exact homogeneous_witness_nonzero f r1
  have hx2 : x2 ≠ ⟨0,0⟩ := by exact homogeneous_witness_nonzero f r2
  have hnx1 : orderNorm T D f x1 ≠ 0 := by
    dsimp [x1]
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hr1ne
  have hnx2 : orderNorm T D f x2 ≠ 0 := by
    dsimp [x2]
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hr2ne
  have hprim1 : globallyPrimitive x1 ∧ locallyPrimitive p x1 := by
    dsimp [x1]
    constructor
    · simp [globallyPrimitive, content, homogeneousWitness]
    · exact homogeneous_locallyPrimitive hp r1
  have hprim2 : globallyPrimitive x2 ∧ locallyPrimitive p x2 := by
    dsimp [x2]
    constructor
    · simp [globallyPrimitive, content, homogeneousWitness]
    · exact homogeneous_locallyPrimitive hp r2
  have ho1 := homogeneous_orientation_s15 hp hf hh hdisc hs hr1ne hr1v hr1c
  have ho2swap := homogeneous_orientation_s15 hp hf hh hdisc hs2 hr2ne hr2v hr2c
  have ho2 : splitFirstResidual T D p f s1 x2 = 0 ∧
      splitSecondResidual T D p f s1 x2 = m*U := by
    have hsum1 := splitFirstResidual_swap_s14 T D p f s1 x2
    have hsum2 := splitSecondResidual_swap_s14 T D p f s1 x2
    rw [hsum1, hsum2] at ho2swap
    exact ⟨ho2swap.2, ho2swap.1⟩
  have hweight1 : orderNormValuation T D f p x1 = 2*h+U :=
    homogeneous_factor_valuation_eq hp hf hh hr1ne hr1v
  have hweight2 : orderNormValuation T D f p x2 = 2*h+m*U :=
    homogeneous_factor_valuation_eq hp hf hh hr2ne hr2v
  have hcount : xs.length = m := by simp [xs]; omega
  have hnonzero : ∀ x ∈ xs, x ≠ ⟨0,0⟩ := by
    intro x hx
    simp only [xs, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨k, rfl⟩ | rfl
    · exact hx1
    · exact hx2
  have hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0 := by
    intro x hx
    simp only [xs, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨k, rfl⟩ | rfl
    · exact hnx1
    · exact hnx2
  have hglob : ∀ x ∈ xs, globallyPrimitive x := by
    intro x hx
    simp only [xs, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨k, rfl⟩ | rfl
    · exact hprim1.1
    · exact hprim2.1
  have hloc : ∀ x ∈ xs, locallyPrimitive p x := by
    intro x hx
    simp only [xs, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨k, rfl⟩ | rfl
    · exact hprim1.2
    · exact hprim2.2
  have hvals : xs.map (orderNormValuation T D f p) =
      List.replicate (m-1) (2*h+U) ++ [2*h+m*U] := by
    simp [xs, x1, x2, hweight1, hweight2]
  have hfirst : splitFirstTotal T D p f s1 xs = (m-1)*U := by
    simp [xs, x1, x2, splitFirstTotal, ho1.1, ho2.1, U, List.sum_replicate]
  have hsecond : splitSecondTotal T D p f s1 xs = m*U := by
    simp [xs, x1, x2, splitSecondTotal, ho1.2, ho2.2, U, List.sum_replicate]
  have hC := split_product_content_bridge_named (T:=T) (D:=D) (p:=p) (f:=f)
    s1 xs hp hf hdisc hs hnonzero hnorm
  have hc1 : splitFactorContent p f x1 = h := by
    dsimp [splitFactorContent, x1]
    exact homogeneous_factor_content_eq hf hh r1
  have hc2 : splitFactorContent p f x2 = h := by
    dsimp [splitFactorContent, x2]
    exact homogeneous_factor_content_eq hf hh r2
  have hmapc : (xs.map (splitFactorContent p f)).sum = m*h := by
    simp [xs, hc1, hc2, List.sum_replicate]
    calc
      (m - 1) * h + h = ((m - 1) + 1) * h := by
        symm
        simpa using Nat.add_mul (m-1) 1 h
      _ = m * h := by rw [show (m-1)+1=m by omega]
  have hfirst' : (xs.map (splitFirstResidual T D p f s1)).sum = (m-1)*U := by
    simpa [splitFirstTotal] using hfirst
  have hsecond' : (xs.map (splitSecondResidual T D p f s1)).sum = m*U := by
    simpa [splitSecondTotal] using hsecond
  have hC' : ambientContentVal p f (orderProduct T D f xs) = m*h + (m-1)*U := by
    rw [hmapc, hfirst', hsecond'] at hC
    have hmin : min ((m-1)*U) (m*U) = (m-1)*U := by
      apply min_eq_left
      exact Nat.mul_le_mul_right U (by omega)
    simpa [hmin] using hC
  have hprodNz : orderProduct T D f xs ≠ ⟨0,0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hV := orderNormValuation_product_add hp hnorm
  have hV' : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      (m-1)*(2*h+U) + (2*h+m*U) := by
    have hvals' : xs.map (fun x => QuadraticPowerContent.intVal p
        (orderNorm T D f x)) =
        List.replicate (m-1) (2*h+U) ++ [2*h+m*U] := by
      exact hvals
    rw [hvals'] at hV
    simpa [List.sum_append, List.sum_replicate] using hV
  have hexcess : QuadraticPowerContent.intVal p
      (qNorm T D (adapted f (orderProduct T D f xs))) >
      2 * ambientContentVal p f (orderProduct T D f xs) := by
    change QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) > _
    rw [hV', hC']
    have hmEq : m = (m-1)+1 := by omega
    have hid : (m-1)*(2*h+U) + (2*h+m*U) =
        2*(m*h + (m-1)*U) + U := by
      rw [hmEq]
      have hsub : m - 1 + 1 - 1 = m-1 := by omega
      rw [hsub]
      ring
    rw [hid]
    have hposU : 0 < U := by
      dsimp [U]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hhpos
    omega
  have hdef := norm_excess_forces_exact_defect_general hp hf hprodNz
    (by simpa [orderNorm] using (orderProduct_norm_ne_zero hnorm)) hexcess
  have ht' : orderContentVal p (orderProduct T D f xs) =
      (m-1)*h + (m-1)*U := by
    rw [hC'] at hdef
    rw [hh] at hdef
    have htle := orderContentVal_le_ambientContentVal hp hf hprodNz
    have heq := (Nat.sub_eq_iff_eq_add (by omega : orderContentVal p
      (orderProduct T D f xs) ≤ m*h+(m-1)*U)).mp hdef
    have hmEq : m = (m-1)+1 := by omega
    have heq2 : h + ((m-1)*h + (m-1)*U) = m*h + (m-1)*U := by
      rw [hmEq, Nat.add_mul]
      have hsub : m - 1 + 1 - 1 = m-1 := by omega
      rw [hsub]
      ring
    have heq3 : h + orderContentVal p (orderProduct T D f xs) =
        h + ((m-1)*h + (m-1)*U) := by
      calc
        h + orderContentVal p (orderProduct T D f xs) =
            m*h + (m-1)*U := heq.symm
        _ = h + ((m-1)*h + (m-1)*U) := heq2.symm
    exact Nat.add_left_cancel heq3
  have hdist_upper := concrete_split_upper xs (by omega) hp hf hh hdisc hs hnonzero hloc hnorm
  have hmul : (m-1)*h + (m-1)*U = (2*m-3)*(m-1)*h := by
    dsimp [U]
    have hm2rel : m = (m-2)+2 := by omega
    have hm1rel : m-1 = (m-2)+1 := by omega
    rw [hm1rel, hm2rel]
    have hsub : m - 2 + 2 - 2 = m-2 := by omega
    have hsub1 : m - 2 + 2 - 2 + 1 = m-2+1 := by omega
    have hR : 2*(m-2+2) - 3 = 1 + 2*(m-2) := by omega
    rw [hsub, hR]
    ring
  have hdist_lower : (m-1)*h ≤ actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) := by
    have hmem : ∀ y ∈ referenceSpectrum (xs.map (orderNormValuation T D f p)),
        (2*(m-1)*h) ∣ y := by
      intro y hy
      rcases (referenceMem_iff_partition_min.mp hy) with ⟨l,r,hpart,hymin⟩
      have hpart' : IsPartition
          (List.replicate (m-1) (2*h+U) ++ [2*h+m*U]) l r := by
        simpa [hvals] using hpart
      have hdiv_left : ∀ {ws l r : List Nat}, IsPartition ws l r →
          (∀ z ∈ ws, (2*(m-1)*h) ∣ z) → ∀ z ∈ l, (2*(m-1)*h) ∣ z := by
        intro ws l r hp0
        induction hp0 with
        | nil =>
            intro hall z hz
            simp at hz
        | left hp ih =>
            intro hall z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hall _ (by simp)
            · apply ih
              · intro y hy
                exact hall _ (by simp [hy])
              · exact hz
        | right hp ih =>
            intro hall z hz
            apply ih
            · intro y hy
              exact hall _ (by simp [hy])
            · exact hz
      have hdiv_right : ∀ {ws l r : List Nat}, IsPartition ws l r →
          (∀ z ∈ ws, (2*(m-1)*h) ∣ z) → ∀ z ∈ r, (2*(m-1)*h) ∣ z := by
        intro ws l r hp0
        induction hp0 with
        | nil =>
            intro hall z hz
            simp at hz
        | left hp ih =>
            intro hall z hz
            apply ih
            · intro y hy
              exact hall _ (by simp [hy])
            · exact hz
        | right hp ih =>
            intro hall z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hall _ (by simp)
            · apply ih
              · intro y hy
                exact hall _ (by simp [hy])
              · exact hz
      have hweight_div : ∀ z ∈ (List.replicate (m-1) (2*h+U) ++ [2*h+m*U]),
          (2*(m-1)*h) ∣ z := by
        intro z hz
        simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hz
        rcases hz with ⟨k, rfl⟩ | rfl
        · refine ⟨1, ?_⟩
          dsimp [U]
          calc
            2*h + 2*(m-2)*h = 2*((m-2)+1)*h := by ring
            _ = 2*(m-1)*h := by rw [show (m-2)+1=m-1 by omega]
            _ = 2*(m-1)*h*1 := by simp
        · refine ⟨m-1, ?_⟩
          dsimp [U]
          have hm2rel : m = (m-2)+2 := by omega
          have hm1rel : m-1 = (m-2)+1 := by omega
          rw [hm1rel, hm2rel]
          have hsub : m - 2 + 2 - 2 = m-2 := by omega
          have hsub1 : m - 2 + 2 - 2 + 1 = m-2+1 := by omega
          rw [hsub]
          ring
      have hall : ∀ z ∈ l, (2*(m-1)*h) ∣ z :=
        hdiv_left hpart' hweight_div
      have hallr : ∀ z ∈ r, (2*(m-1)*h) ∣ z :=
        hdiv_right hpart' hweight_div
      have hl : (2*(m-1)*h) ∣ l.sum := List.dvd_sum hall
      have hr : (2*(m-1)*h) ∣ r.sum := List.dvd_sum hallr
      have hminDiv : (2*(m-1)*h) ∣ min l.sum r.sum := by
        by_cases hle : l.sum ≤ r.sum
        · rw [min_eq_left hle]; exact hl
        · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hle))]; exact hr
      exact hymin ▸ hminDiv
    obtain ⟨y, hy, hya⟩ := actualDistance_attained
      (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs))
    have hd := hmem y hy
    rcases hd with ⟨k, rfl⟩
    have hEpos : 0 < (m-1)*h := Nat.mul_pos (by omega) hhpos
    have hg := mixed_gap_s15 ((m-1)*h) k (m-2) hEpos
    have hg' : (m-1)*h ≤ absDiff
        (orderContentVal p (orderProduct T D f xs)) (2*(m-1)*h*k) := by
      rw [ht']
      have htarget : (m-1)*h + (m-1)*U =
          (2*(m-2)+1) * ((m-1)*h) := by
        dsimp [U]
        ring
      rw [htarget]
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hg
    calc
      (m-1)*h ≤ absDiff (orderContentVal p (orderProduct T D f xs))
          (2*(m-1)*h*k) := hg'
      _ = actualDistance (xs.map (orderNormValuation T D f p))
          (orderContentVal p (orderProduct T D f xs)) := hya.symm
  have hdist_upper' : actualDistance (xs.map (orderNormValuation T D f p))
      ((m-1)*h + (m-1)*U) ≤ (m-1)*h := by
    rw [← ht']
    simpa [hcount] using hdist_upper
  have hdist_lower' : (m-1)*h ≤ actualDistance (xs.map (orderNormValuation T D f p))
      ((m-1)*h + (m-1)*U) := by
    rw [← ht']
    exact hdist_lower
  have hdist_eq : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (m-1)*h := by
    rw [ht']
    apply Nat.le_antisymm
    · exact hdist_upper'
    · exact hdist_lower'
  have hposvals : ∀ x ∈ xs, 0 < orderNormValuation T D f p x := by
    intro x hxmem
    simp only [xs, List.mem_append, List.mem_replicate, List.mem_singleton] at hxmem
    rcases hxmem with ⟨k, rfl⟩ | rfl
    · rw [hweight1]
      dsimp [U]
      omega
    · rw [hweight2]
      dsimp [U]
      omega
  have hboth1 : 0 < splitFirstTotal T D p f s1 xs := by
    rw [hfirst]
    exact Nat.mul_pos (by omega) (by omega)
  have hboth2 : 0 < splitSecondTotal T D p f s1 xs := by
    rw [hsecond]
    exact Nat.mul_pos (by omega) hUpos
  refine ⟨⟨r1,r2,hr1ne,hr2ne,hr1v,hr2v,xs,by rfl,hcount,hnonzero,hglob,hloc,hnorm,hposvals,hvals,hfirst,hsecond,hC',ht',hdist_eq,⟨hboth1,hboth2⟩⟩⟩

theorem split_both_orientation_equality_structure_s15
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
    (∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2 * ((xs.length - 2) * h) ≤
        splitFirstResidual T D p f s1 x +
          splitSecondResidual T D p f s1 x ∧
      2 * ((xs.length - 1) * h) ≤ orderNormValuation T D f p x) ∧
    (∃ y, splitRightFactors T D p f s1 xs = [y]) ∧
    splitFirstTotal T D p f s1 xs + 2*((xs.length - 2)*h) ≤
      splitSecondTotal T D p f s1 xs ∧
    orderContentVal p (orderProduct T D f xs) =
      ambientContentVal p f (orderProduct T D f xs) - h ∧
    (∀ x ∈ xs, 0 < splitFirstResidual T D p f s1 x +
      splitSecondResidual T D p f s1 x) := by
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
  have hright_nonempty' := hright_nonempty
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
  have hper : ∀ x ∈ xs,
      splitFactorContent p f x = h ∧
      2 * ((xs.length - 2) * h) ≤
        splitFirstResidual T D p f s1 x +
          splitSecondResidual T D p f s1 x ∧
      2 * ((xs.length - 1) * h) ≤ orderNormValuation T D f p x := by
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

  have hdefeq : orderContentVal p (orderProduct T D f xs) =
      ambientContentVal p f (orderProduct T D f xs) - h := by
    have hceq' : ambientContentVal p f (orderProduct T D f xs) =
        orderContentVal p (orderProduct T D f xs) + h := by
      simpa [C, t0] using hCeq
    omega
  have hpositive : ∀ x ∈ xs, 0 <
      splitFirstResidual T D p f s1 x + splitSecondResidual T D p f s1 x := by
    intro x hxm
    have hp := hper x hxm
    have hbase : 0 < (xs.length - 2)*h :=
      Nat.mul_pos (by omega) hhpos
    have hpos : 0 < 2*((xs.length - 2)*h) := by omega
    omega
  exact ⟨hper, hright_nonempty', hBbound, hdefeq, hpositive⟩

theorem split_both_orientation_equality_structure_unordered_s15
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
    (hExt : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = (xs.length - 1) * h) :
    (splitFirstTotal T D p f s1 xs ≤ splitSecondTotal T D p f s1 xs ∧
      ((∀ x ∈ xs,
        splitFactorContent p f x = h ∧
        2 * ((xs.length - 2) * h) ≤
          splitFirstResidual T D p f s1 x +
            splitSecondResidual T D p f s1 x ∧
        2 * ((xs.length - 1) * h) ≤ orderNormValuation T D f p x) ∧
       (∃ y, splitRightFactors T D p f s1 xs = [y]) ∧
       splitFirstTotal T D p f s1 xs + 2*((xs.length - 2)*h) ≤
         splitSecondTotal T D p f s1 xs ∧
       orderContentVal p (orderProduct T D f xs) =
         ambientContentVal p f (orderProduct T D f xs) - h ∧
       (∀ x ∈ xs, 0 < splitFirstResidual T D p f s1 x +
         splitSecondResidual T D p f s1 x))) ∨
    (splitSecondTotal T D p f s1 xs ≤ splitFirstTotal T D p f s1 xs ∧
      ((∀ x ∈ xs,
        splitFactorContent p f x = h ∧
        2 * ((xs.length - 2) * h) ≤
          splitFirstResidual T D p f (T-s1) x +
            splitSecondResidual T D p f (T-s1) x ∧
        2 * ((xs.length - 1) * h) ≤ orderNormValuation T D f p x) ∧
       (∃ y, splitRightFactors T D p f (T-s1) xs = [y]) ∧
       splitFirstTotal T D p f (T-s1) xs + 2*((xs.length - 2)*h) ≤
         splitSecondTotal T D p f (T-s1) xs ∧
       orderContentVal p (orderProduct T D f xs) =
         ambientContentVal p f (orderProduct T D f xs) - h ∧
       (∀ x ∈ xs, 0 < splitFirstResidual T D p f (T-s1) x +
         splitSecondResidual T D p f (T-s1) x))) := by
  by_cases hAB : splitFirstTotal T D p f s1 xs ≤
      splitSecondTotal T D p f s1 xs
  · exact Or.inl ⟨hAB, split_both_orientation_equality_structure_s15 xs hm hhpos hp hf hh
      hdisc hs hx hprim hnorm hA hB hAB hExt⟩
  · have hBA : splitSecondTotal T D p f s1 xs ≤
        splitFirstTotal T D p f s1 xs := Nat.le_of_not_ge hAB
    let s2 : Int := T - s1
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
    have H := split_both_orientation_equality_structure_s15 (s1 := s2) xs hm hhpos hp hf hh
      hdisc hs2 hx hprim hnorm hA2 hB2 hAB2 hExt
    exact Or.inr ⟨hBA, by simpa [s2] using H⟩


/-- Public export of the S0.14 necessary equality structure. -/
theorem split_extremizer_equality_structure_s15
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
      (orderContentVal p (orderProduct T D f xs)) = (xs.length-1)*h) :
    ∀ x ∈ xs, splitFactorContent p f x = h ∧
      2*((xs.length-2)*h) ≤ splitFirstResidual T D p f s1 x +
        splitSecondResidual T D p f s1 x ∧
      2*((xs.length-1)*h) ≤ orderNormValuation T D f p x := by
  intro x hxm
  have H := split_both_orientation_extremizer_threshold_s14 xs hm hhpos hp hf hh
    hdisc hs hx hprim hnorm hA hB hExt
  exact H x hxm

end QpcMulti
