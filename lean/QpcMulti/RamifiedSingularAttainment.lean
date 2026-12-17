import QpcMulti.InertSingularAttainment

namespace QpcMulti

/-! S0.12: arbitrary-m ramified singular attainment. -/

/-- The repeated root has exact polynomial valuation one. -/
theorem ramified_root_exact_data
    {T D : Int} {p : Nat}
    (hp : QuadraticPowerContent.IsPrime p)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ r u : Int,
      quadF T D r = (p : Int) * u ∧
      ¬ (p : Int) ∣ u ∧
      quadF T D r ≠ 0 ∧
      (p : Int) ∣ quadDeriv T r := by
  obtain ⟨r, hrdiv, hrderiv⟩ := ramified_repeated_root_exists hp hmax hdisc
  have hprim : ¬ p ∣ Int.gcd r 1 := by
    intro hd
    have hd1 : p ∣ 1 := dvd_trans hd (by simp)
    exact hp.ne_one (Nat.dvd_one.mp hd1)
  have hrne : quadF T D r ≠ 0 := by
    intro hz
    have hsq : (p : Int)^2 ∣ QuadraticPowerContent.qNorm T D r 1 := by
      rw [show QuadraticPowerContent.qNorm T D r 1 = quadF T D r by
        simp [QuadraticPowerContent.qNorm, quadF], hz]
      exact dvd_zero _
    exact (QuadraticPowerContent.not_sq_dvd_norm_of_locallyMaximal
      (T := T) (D := D) (a := r) (b := 1) (p := p) hp hmax hprim hdisc) hsq
  obtain ⟨u, hu⟩ : ∃ u : Int, quadF T D r = (p : Int) * u := hrdiv
  have huunit : ¬ (p : Int) ∣ u := by
    intro hpu
    apply (QuadraticPowerContent.not_sq_dvd_norm_of_locallyMaximal
      (T := T) (D := D) (a := r) (b := 1) (p := p) hp hmax hprim hdisc)
    rw [show QuadraticPowerContent.qNorm T D r 1 = quadF T D r by
      simp [QuadraticPowerContent.qNorm, quadF], hu]
    rcases hpu with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  exact ⟨r, u, hu, huunit, hrne, hrderiv⟩

private theorem ramified_unit_shift
    {T D : Int} {p : Nat} {r u : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hu : quadF T D r = (p : Int) * u)
    (hrderiv : (p : Int) ∣ quadDeriv T r)
    (huunit : ¬ (p : Int) ∣ u) :
    ¬ (p : Int) ∣ quadF T D (r + 1) := by
  intro hdiv
  have hid : quadF T D (r + 1) = quadF T D r + quadDeriv T r + 1 := by
    simp [quadF, quadDeriv]
    ring
  have hsum : (p : Int) ∣ quadF T D r + quadDeriv T r := by
    rw [hu]
    exact Int.dvd_add (dvd_mul_of_dvd_left (dvd_refl (p : Int)) u) hrderiv
  have hone : (p : Int) ∣ (1 : Int) := by
    have hd' : (p : Int) ∣ quadF T D r + quadDeriv T r + 1 := by
      convert hdiv using 1
      exact hid.symm
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (Int.dvd_sub hd' hsum)
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hone))

/-- Polynomial identities used by the odd ramified triple. -/
theorem ramified_residual_pair_identity
    {T D r : Int} :
    mul T D (residualPair r) (residualPair (-r-T)) =
      ⟨-quadF T D r, 0⟩ := by
  simp [residualPair, mul, quadF]
  constructor <;> ring

theorem ramified_residual_shift_identity
    {T D p r u : Int}
    (hu : quadF T D r = p*u)
    (hrderiv : p ∣ quadDeriv T r) :
    mul T D (residualPair r) (residualPair (-r-T+p)) =
      ⟨p*(r-u), p⟩ := by
  simp only [residualPair, mul]
  apply congrArg₂ QPair.mk <;> simp [quadF]
  · calc
      r * (-r - T + p) - D = -quadF T D r + p*r := by simp [quadF]; ring
      _ = p * (r-u) := by rw [hu]; ring
  · ring

theorem ramified_residual_triple_identity
    {T D p r u : Int}
    (hu : quadF T D r = p*u)
    (hrderiv : p ∣ quadDeriv T r) :
    mul T D (⟨p*(r-u),p⟩ : QPair) (residualPair (u-r-T)) =
      ⟨-p * quadF T D (r-u), 0⟩ := by
  simp [residualPair, mul, quadF]
  constructor <;> ring

/-- The two residual factors in the odd triple multiply to a scalar. -/
theorem ramified_residual_triple_product
    {T D p r u : Int}
    (hu : quadF T D r = p*u)
    (hrderiv : p ∣ quadDeriv T r) :
    mul T D (mul T D (residualPair r) (residualPair (-r-T+p)))
      (residualPair (u-r-T)) =
      ⟨-p * quadF T D (r-u), 0⟩ := by
  rw [ramified_residual_shift_identity hu hrderiv]
  exact ramified_residual_triple_identity hu hrderiv

/-- Repeating a residual block with scalar product stays scalar. -/
theorem ambientProduct_replicate_scalar
    {T D : Int} {block : List QPair} {a : Int} {k : Nat}
    (hblock : ambientProduct T D block = ⟨a, 0⟩) :
    ambientProduct T D (List.flatten (List.replicate k block)) =
      ⟨a^k, 0⟩ := by
  induction k with
  | zero => simp [ambientProduct]
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ambientProduct_append]
      rw [hblock, ih]
      simp [mul, pow_succ, mul_comm]

private theorem quadF_conjugate (T D r : Int) :
    quadF T D (-r-T) = quadF T D r := by
  simp [quadF]
  ring

private theorem quadF_shift_unit
    {T D : Int} {p : Nat} {r u : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hu : quadF T D r = (p : Int)*u)
    (hrderiv : (p : Int) ∣ quadDeriv T r)
    (huunit : ¬ (p : Int) ∣ u) :
    ¬ (p : Int) ∣ quadF T D (u-r-T) := by
  intro hdiv
  have hid : quadF T D (u-r-T) = quadF T D r - u * quadDeriv T r + u^2 := by
    simp [quadF, quadDeriv]
    ring
  have hrest : (p : Int) ∣ quadF T D r - u * quadDeriv T r := by
    rw [hu]
    exact Int.dvd_sub (dvd_mul_of_dvd_left (dvd_refl (p : Int)) u)
      (by simpa [mul_comm] using dvd_mul_of_dvd_left hrderiv u)
  have hsq : (p : Int) ∣ u^2 := by
    have hsub := Int.dvd_sub hdiv hrest
    have heq : quadF T D (u-r-T) -
        (quadF T D r - u * quadDeriv T r) = u^2 := by
      rw [hid]
      ring
    rw [heq] at hsub
    exact hsub
  have hu' : (p : Int) ∣ u := hp.dvd_pow_int hsq
  exact huunit hu'

private theorem ramified_value_nonzero_of_unit
    {p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    {z : Int} (hunit : ¬ (p : Int) ∣ z) : z ≠ 0 := by
  intro hz
  apply hunit
  rw [hz]
  exact dvd_zero _

private theorem ramified_exact_one_of_dvd
    {T D : Int} {p : Nat} {s : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hsdiv : (p : Int) ∣ quadF T D s) :
    quadF T D s ≠ 0 ∧
      QuadraticPowerContent.intVal p (quadF T D s) = 1 := by
  have hprim : ¬ p ∣ Int.gcd s 1 := by
    intro hd
    have hd1 : p ∣ 1 := dvd_trans hd (by simp)
    exact hp.ne_one (Nat.dvd_one.mp hd1)
  have hsne : quadF T D s ≠ 0 := by
    intro hz
    apply (QuadraticPowerContent.not_sq_dvd_norm_of_locallyMaximal
      (T := T) (D := D) (a := s) (b := 1) (p := p) hp hmax hprim hdisc)
    rw [show QuadraticPowerContent.qNorm T D s 1 = quadF T D s by
      simp [QuadraticPowerContent.qNorm, quadF], hz]
    exact dvd_zero _
  have hval : QuadraticPowerContent.intVal p (quadF T D s) = 1 := by
    apply (QuadraticPowerContent.intVal_eq_iff hp.two_le hsne).mpr
    refine ⟨by simpa [pow_one] using hsdiv, ?_⟩
    intro hsq
    exact (QuadraticPowerContent.not_sq_dvd_norm_of_locallyMaximal
      (T := T) (D := D) (a := s) (b := 1) (p := p) hp hmax hprim hdisc) (by
        simpa [QuadraticPowerContent.qNorm, quadF] using hsq)
  exact ⟨hsne, hval⟩

private theorem ramified_conjugate_div
    {T D : Int} {p : Nat} {r : Int}
    (hrdiv : (p : Int) ∣ quadF T D r) :
    (p : Int) ∣ quadF T D (-r-T) := by
  rw [quadF_conjugate]
  exact hrdiv

private theorem ramified_shift_div
    {T D : Int} {p : Nat} {r : Int}
    (hrdiv : (p : Int) ∣ quadF T D r)
    (hrderiv : (p : Int) ∣ quadDeriv T r) :
    (p : Int) ∣ quadF T D (-r-T+p) := by
  have hconj : quadF T D (-r-T) = quadF T D r := quadF_conjugate T D r
  have hderiv : (p : Int) ∣ quadDeriv T (-r-T) := by
    rcases hrderiv with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    change 2 * (-r-T) + T = (p : Int) * (-k)
    change 2*r + T = (p : Int) * k at hk
    rw [show 2 * (-r-T) + T = -(2*r+T) by ring, hk]
    ring
  have hid : quadF T D (-r-T+p) =
      quadF T D (-r-T) + (p : Int) * quadDeriv T (-r-T) + (p : Int)^2 := by
    simp [quadF, quadDeriv]
    ring
  rw [hid, hconj]
  exact Int.dvd_add (Int.dvd_add hrdiv
    (dvd_mul_of_dvd_right hderiv (p : Int))) (by
      simpa [pow_two] using
        dvd_mul_of_dvd_left (dvd_refl (p : Int)) (p : Int))

private theorem ramified_factor_contract
    {T D : Int} {p f h U : Nat} {s : Int}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h) (hsne : quadF T D s ≠ 0)
    (hsval : QuadraticPowerContent.intVal p (quadF T D s) = U) :
    let x := homogeneousWitness f s
    x ≠ ⟨0,0⟩ ∧ globallyPrimitive x ∧ locallyPrimitive p x ∧
      orderNorm T D f x ≠ 0 ∧
      orderNormValuation T D f p x = 2*h+U := by
  dsimp
  have hx : homogeneousWitness f s ≠ ⟨0,0⟩ := homogeneous_witness_nonzero f s
  have hg : globallyPrimitive (homogeneousWitness f s) := by
    simp [globallyPrimitive, content, homogeneousWitness]
  have hl : locallyPrimitive p (homogeneousWitness f s) :=
    homogeneous_locallyPrimitive hp s
  have hn : orderNorm T D f (homogeneousWitness f s) ≠ 0 := by
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hsne
  exact ⟨hx, hg, hl, hn,
    homogeneous_factor_valuation_eq hp hf hh hsne hsval⟩

private theorem ramified_partition_form
    {n W : Nat} {l r : List Nat}
    (hp : IsPartition (List.replicate n W ++ [W-1]) l r) :
    (∃ k, k ≤ n ∧ l = List.replicate k W ∧
      r = List.replicate (n-k) W ++ [W-1]) ∨
    (∃ k, k ≤ n ∧ l = List.replicate (n-k) W ++ [W-1] ∧
      r = List.replicate k W) := by
  induction n generalizing l r with
  | zero =>
      cases hp with
      | left h =>
          cases h
          right
          exact ⟨0, by simp, by simp, by simp⟩
      | right h =>
          cases h
          left
          exact ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
      have hshape : List.replicate (Nat.succ n) W ++ [W-1] =
          W :: (List.replicate n W ++ [W-1]) := by
        simp [List.replicate_succ, List.cons_append]
      rw [hshape] at hp
      cases hp with
      | left htail =>
          rcases ih htail with htail | htail
          · rcases htail with ⟨k, hk, hl, hr⟩
            left
            refine ⟨k+1, by omega, ?_, ?_⟩
            · simp [hl, List.replicate_succ]
            · rw [hr]
              congr 1
              rw [Nat.succ_sub_succ_eq_sub]
          · rcases htail with ⟨k, hk, hl, hr⟩
            right
            refine ⟨k, by omega, ?_, hr⟩
            rw [hl]
            rw [Nat.succ_sub hk, List.replicate_succ]
            simp
      | right htail =>
          rcases ih htail with htail | htail
          · rcases htail with ⟨k, hk, hl, hr⟩
            left
            refine ⟨k, by omega, hl, ?_⟩
            rw [hr]
            rw [Nat.succ_sub hk, List.replicate_succ]
            simp
          · rcases htail with ⟨k, hk, hl, hr⟩
            right
            refine ⟨k+1, by omega, ?_, ?_⟩
            · simpa [Nat.succ_sub_succ_eq_sub] using hl
            · simp [hr, List.replicate_succ]

private theorem ramified_replicate_partition
    {m j W : Nat} (hjm : j ≤ m) :
    IsPartition (List.replicate m W) (List.replicate j W)
      (List.replicate (m-j) W) := by
  induction m generalizing j with
  | zero =>
      have : j = 0 := by omega
      subst j
      exact IsPartition.nil
  | succ m ih =>
      by_cases hj : j = 0
      · subst j
        have hi := ih (j := 0) (by omega)
        simpa [List.replicate_succ] using IsPartition.right hi
      · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
        have hi := ih (j := j') (by omega)
        simpa [List.replicate_succ, Nat.succ_sub_succ_eq_sub] using IsPartition.left hi

private theorem ramified_partition_append_right
    {ws l r : List Nat} {w : Nat}
    (hp : IsPartition ws l r) :
    IsPartition (ws ++ [w]) l (r ++ [w]) := by
  induction hp with
  | nil => exact IsPartition.right IsPartition.nil
  | left hp ih =>
      simpa [List.cons_append] using IsPartition.left ih
  | right hp ih =>
      simpa only [List.cons_append] using (IsPartition.right ih)

theorem ramified_reference_mem_iff
    {m W x : Nat} (hm : 2 ≤ m) (hW : 1 ≤ W) :
    referenceMem (List.replicate (m-1) W ++ [W-1]) x ↔
      ∃ k, k ≤ m-1 ∧ x = min (k*W) ((m-k)*W-1) := by
  rw [referenceMem_iff_partition_min]
  constructor
  · rintro ⟨l, r, hp, hmin⟩
    rcases ramified_partition_form hp with hleft | hright
    · rcases hleft with ⟨k, hk, rfl, rfl⟩
      refine ⟨k, hk, ?_⟩
      have hkm : k ≤ m-1 := hk
      have hmin' : min (k*W) ((m-1-k)*W + (W-1)) = x := by
        simpa [List.sum_replicate, Nat.nsmul_eq_mul] using hmin
      have hident : (m-1-k)*W + (W-1) = (m-k)*W-1 := by
        have heq : m-k = (m-1-k)+1 := by omega
        rw [heq, Nat.succ_mul]
        omega
      rw [← hident]
      simpa [Nat.min_comm] using hmin'.symm
    · rcases hright with ⟨k, hk, rfl, rfl⟩
      refine ⟨k, hk, ?_⟩
      have hmin' : min ((m-1-k)*W + (W-1)) (k*W) = x := by
        simpa [List.sum_replicate, Nat.nsmul_eq_mul] using hmin
      have hident : (m-1-k)*W + (W-1) = (m-k)*W-1 := by
        have heq : m-k = (m-1-k)+1 := by omega
        rw [heq, Nat.succ_mul]
        omega
      rw [← hident]
      simpa [Nat.min_comm] using hmin'.symm
  · rintro ⟨k, hk, rfl⟩
    have hp : IsPartition (List.replicate (m-1) W ++ [W-1])
        (List.replicate k W) (List.replicate (m-1-k) W ++ [W-1]) := by
      exact ramified_partition_append_right
        (ramified_replicate_partition (m := m-1) (j := k) hk)
    refine ⟨List.replicate k W, List.replicate (m-1-k) W ++ [W-1], hp, ?_⟩
    simp only [List.sum_replicate, List.sum_append, List.sum_singleton,
      Nat.nsmul_eq_mul]
    have hident : (m-1-k)*W + (W-1) = (m-k)*W-1 := by
      have heq : m-k = (m-1-k)+1 := by omega
      rw [heq, Nat.succ_mul]
      omega
    rw [hident]

private theorem ramified_even_t_minus_h
    {q h : Nat} (hq : 1 ≤ q) :
    ((2*q-1)*h + q-1) - h = (q-1)*(2*h+1) := by
  have h2 : 2*q - 1 = 2*(q-1)+1 := by omega
  rw [h2, Nat.add_sub_assoc (by omega : 1 ≤ q)]
  have hc : 0 < 2*(q-1)+1 := by omega
  have hle : h ≤ (2*(q-1)+1)*h + (q-1) :=
    le_trans (Nat.le_mul_of_pos_left h hc) (Nat.le_add_right _ _)
  apply (Nat.sub_eq_iff_eq_add hle).2
  ring

private theorem ramified_even_t_plus_h
    {q h : Nat} (hq : 1 ≤ q) :
    ((2*q-1)*h + q-1) + h = q*(2*h+1)-1 := by
  have h2 : 2*q - 1 = 2*(q-1)+1 := by omega
  rw [h2, Nat.add_sub_assoc (by omega : 1 ≤ q)]
  have hprod : 0 < q*(2*h+1) := Nat.mul_pos (by omega) (by omega)
  symm
  apply (Nat.sub_eq_iff_eq_add
    (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hprod))).2
  have hqeq : q = (q-1)+1 := (Nat.sub_add_cancel hq).symm
  rw [hqeq]
  simp
  ring

private theorem absDiff_ge_of_le_sub
    {t h y : Nat} (hh : 1 ≤ h) (ht : h ≤ t) (hy : y ≤ t-h) :
    h ≤ absDiff t y := by
  have hyt : y ≤ t := le_trans hy (Nat.sub_le _ _)
  by_cases hty : t ≤ y
  · have heq : t = y := Nat.le_antisymm hty hyt
    subst y
    have heq' : t-h+h=t := Nat.sub_add_cancel ht
    omega
  · unfold absDiff
    rw [if_neg hty]
    have heq : t-h+h=t := Nat.sub_add_cancel ht
    omega

private theorem absDiff_ge_of_ge_add
    {t h y : Nat} (hy : t+h ≤ y) :
    h ≤ absDiff t y := by
  have hty : t ≤ y := le_trans (Nat.le_add_right _ _) hy
  unfold absDiff
  simp [hty]
  omega

private theorem ramified_even_distance_arithmetic
    {q h : Nat} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    actualDistance
      (List.replicate (2*q-1) (2*h+1) ++ [2*h])
      ((2*q-1)*h + q-1) = h := by
  let ws := List.replicate (2*q-1) (2*h+1) ++ [2*h]
  let t := (2*q-1)*h + q-1
  have hmem : referenceMem ws ((q-1)*(2*h+1)) := by
    apply (ramified_reference_mem_iff (m := 2*q) (W := 2*h+1) (x := (q-1)*(2*h+1))
      (by omega) (by omega)).mpr
    refine ⟨q-1, by omega, ?_⟩
    have hq1 : 2*q-(q-1) = q+1 := by omega
    have hineq : (q-1)*(2*h+1) ≤
        (2*q-(q-1))*(2*h+1)-1 := by
      rw [hq1]
      have hqeq : q = (q-1)+1 := (Nat.sub_add_cancel hq).symm
      have hrel : (q+1)*(2*h+1) =
          (q-1)*(2*h+1) + 2*(2*h+1) := by
        rw [hqeq]
        simp
        ring
      rw [hrel]
      omega
    exact (Nat.min_eq_left hineq).symm
  have hup : actualDistance ws t ≤ h := by
    calc
      actualDistance ws t ≤ absDiff t ((q-1)*(2*h+1)) :=
        actualDistance_lower ws t hmem
      _ = h := by
        have heq := ramified_even_t_minus_h (q := q) (h := h) hq
        have hcoef : 1 ≤ 2*q-1 := by omega
        have hle : h ≤ (2*q-1)*h + (q-1) :=
          le_trans (Nat.le_mul_of_pos_left h hcoef) (Nat.le_add_right _ _)
        have hy_le : (q-1)*(2*h+1) ≤ t-h := by
          rw [heq]
        have hstrict : (q-1)*(2*h+1) < t := by
          have hlt : t-h < t := Nat.sub_lt (by omega) hh
          exact lt_of_le_of_lt hy_le hlt
        unfold absDiff
        rw [if_neg (Nat.not_le.mpr hstrict)]
        have htparse : (2*q-1)*h + q - 1 =
            (2*q-1)*h + (q-1) := by
          rw [Nat.add_sub_assoc (by omega : 1 ≤ q)]
        have hle' : h ≤ t := by simpa [t, htparse] using hle
        have hdecomp : t-h+h=t := Nat.sub_add_cancel hle'
        omega
  obtain ⟨y, hy, hdist⟩ := actualDistance_attained ws t
  have hy' : referenceMem ws y := hy
  have hform := (ramified_reference_mem_iff (m := 2*q) (W := 2*h+1) (x := y)
    (by omega) (by omega)).mp hy'
  have hupper : absDiff t y ≤ h := by
    rw [← hdist]
    exact hup
  rw [hdist]
  apply Nat.le_antisymm hupper
  rcases hform with ⟨k, hk, rfl⟩
  have ht : t = (2*q-1)*h + q-1 := rfl
  have htparse : (2*q-1)*h + q - 1 =
      (2*q-1)*h + (q-1) := by
    rw [Nat.add_sub_assoc (by omega : 1 ≤ q)]
  have htmh : h ≤ t := by
    have hcoef : 1 ≤ 2*q-1 := by omega
    have hle : h ≤ (2*q-1)*h + (q-1) :=
      le_trans (Nat.le_mul_of_pos_left h hcoef) (Nat.le_add_right _ _)
    simpa [t, htparse] using hle
  by_cases hklo : k ≤ q-1
  · have hkw : k*(2*h+1) ≤ (q-1)*(2*h+1) :=
      Nat.mul_le_mul_right _ hklo
    apply absDiff_ge_of_le_sub hh htmh
    have htmh : t-h = (q-1)*(2*h+1) := by
      simpa [t] using (ramified_even_t_minus_h (q := q) (h := h) hq)
    rw [htmh]
    exact le_trans (Nat.min_le_left _ _) hkw
  · have hkq : q ≤ k := by omega
    by_cases hkeq : k = q
    · subst k
      have hpos : 0 < q*(2*h+1) := Nat.mul_pos (by omega) (by omega)
      have hmin : min (q*(2*h+1)) ((2*q-q)*(2*h+1)-1) =
          q*(2*h+1)-1 := by
        rw [show 2*q-q=q by omega]
        exact Nat.min_eq_right (Nat.sub_le _ _)
      rw [hmin]
      have heq := ramified_even_t_plus_h (q := q) (h := h) hq
      apply absDiff_ge_of_ge_add
      exact heq.le
    · have hkhi : q+1 ≤ k := by omega
      have hsmall : 2*q-k ≤ q-1 := by omega
      have hmul : (2*q-k)*(2*h+1) ≤ (q-1)*(2*h+1) :=
        Nat.mul_le_mul_right _ hsmall
      apply absDiff_ge_of_le_sub hh htmh
      have htmh : t-h = (q-1)*(2*h+1) := by
        simpa [t] using (ramified_even_t_minus_h (q := q) (h := h) hq)
      rw [htmh]
      exact le_trans (Nat.min_le_right _ _)
        (le_trans (Nat.sub_le ((2*q-k)*(2*h+1)) 1) hmul)

private theorem ramified_odd_t_minus_h
    {q h : Nat} :
    ((2*q+1)*h+q)-h = q*(2*h+1) := by
  have hle : h ≤ (2*q+1)*h+q :=
    le_trans (Nat.le_mul_of_pos_left h (by omega)) (Nat.le_add_right _ _)
  apply (Nat.sub_eq_iff_eq_add hle).2
  ring

private theorem ramified_odd_distance_arithmetic
    {q h : Nat} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    actualDistance
      (List.replicate (2*q) (2*h+1) ++ [2*h])
      ((2*q+1)*h+q) = h := by
  let ws := List.replicate (2*q) (2*h+1) ++ [2*h]
  let t := (2*q+1)*h+q
  have hmem : referenceMem ws (q*(2*h+1)) := by
    apply (ramified_reference_mem_iff (m := 2*q+1) (W := 2*h+1)
      (x := q*(2*h+1)) (by omega) (by omega)).mpr
    refine ⟨q, by omega, ?_⟩
    have hq1 : 2*q+1-q = q+1 := by omega
    have hineq : q*(2*h+1) ≤ (q+1)*(2*h+1)-1 := by
      have hrel : (q+1)*(2*h+1) = q*(2*h+1)+(2*h+1) := by ring
      rw [hrel]
      omega
    apply (Nat.min_eq_left ?_).symm
    rw [hq1]
    exact hineq
  have hup : actualDistance ws t ≤ h := by
    calc
      actualDistance ws t ≤ absDiff t (q*(2*h+1)) :=
        actualDistance_lower ws t hmem
      _ = h := by
        have heq := ramified_odd_t_minus_h (q := q) (h := h)
        have hle : h ≤ t := by
          have h0 : h ≤ (2*q+1)*h+q :=
            le_trans (Nat.le_mul_of_pos_left h (by omega)) (Nat.le_add_right _ _)
          simpa [t] using h0
        have hy_le : q*(2*h+1) ≤ t-h := by
          rw [heq]
        have hstrict : q*(2*h+1) < t := by
          have htpos : 0 < t := by simp [t]; omega
          have hlt : t-h < t := Nat.sub_lt htpos hh
          exact lt_of_le_of_lt hy_le hlt
        unfold absDiff
        rw [if_neg (Nat.not_le.mpr hstrict)]
        have hdecomp : t-h+h=t := Nat.sub_add_cancel hle
        omega
  obtain ⟨y, hy, hdist⟩ := actualDistance_attained ws t
  have hform := (ramified_reference_mem_iff (m := 2*q+1) (W := 2*h+1)
    (x := y) (by omega) (by omega)).mp hy
  have hupper : absDiff t y ≤ h := by
    rw [← hdist]
    exact hup
  rw [hdist]
  apply Nat.le_antisymm hupper
  rcases hform with ⟨k, hk, rfl⟩
  have htmh : t-h = q*(2*h+1) := by
    simpa [t] using (ramified_odd_t_minus_h (q := q) (h := h))
  by_cases hklo : k ≤ q
  · have hkw : k*(2*h+1) ≤ q*(2*h+1) := Nat.mul_le_mul_right _ hklo
    have htm : h ≤ t := by
      have h0 : h ≤ (2*q+1)*h+q :=
        le_trans (Nat.le_mul_of_pos_left h (by omega)) (Nat.le_add_right _ _)
      simpa [t] using h0
    apply absDiff_ge_of_le_sub hh htm
    rw [htmh]
    exact le_trans (Nat.min_le_left _ _) hkw
  · have hkhi : q+1 ≤ k := by omega
    have hsmall : 2*q+1-k ≤ q := by omega
    have hmul : (2*q+1-k)*(2*h+1) ≤ q*(2*h+1) :=
      Nat.mul_le_mul_right _ hsmall
    have htm : h ≤ t := by
      have h0 : h ≤ (2*q+1)*h+q :=
        le_trans (Nat.le_mul_of_pos_left h (by omega)) (Nat.le_add_right _ _)
      simpa [t] using h0
    apply absDiff_ge_of_le_sub hh htm
    rw [htmh]
    exact le_trans (Nat.min_le_right _ _)
      (le_trans (Nat.sub_le ((2*q+1-k)*(2*h+1)) 1) hmul)

private theorem ramified_even_weight_sum
    {q h : Nat} (hq : 1 ≤ q) :
    (2*q-1)*(2*h+1)+2*h = 2*((2*q)*h+q-1)+1 := by
  have h2 : 2*q-1=2*(q-1)+1 := by omega
  rw [h2, Nat.add_sub_assoc (by omega : 1 ≤ q)]
  have hqeq : q=(q-1)+1 := (Nat.sub_add_cancel hq).symm
  rw [hqeq]
  simp
  ring

private theorem ramified_odd_weight_sum
    {q h : Nat} :
    2*q*(2*h+1)+2*h = 2*((2*q+1)*h+q) := by ring

private theorem ramified_flatten_replicate_pair
    (q W : Nat) :
    (List.flatten (List.replicate q ([W,W] : List Nat))) =
      List.replicate (2*q) W := by
  induction q with
  | zero => simp
  | succ q ih =>
      simp [List.replicate_succ, ih]
      congr 1

theorem ramified_singular_even
    {T D : Int} {p f h q : Nat}
    (hq : 1 ≤ q) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hhpos : 1 ≤ h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ xs : List QPair,
      xs.length = 2*q ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation T D f p x) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h := by
  obtain ⟨r, u, hu, huunit, hrne, hrderiv⟩ :=
    ramified_root_exact_data hp hmax hdisc
  have hrdiv : (p : Int) ∣ quadF T D r := ⟨u, hu⟩
  have hroot := ramified_exact_one_of_dvd hp hmax hdisc hrdiv
  have hconj_ne : quadF T D (-r-T) ≠ 0 := by
    rw [quadF_conjugate]
    exact hroot.1
  have hconj_val : QuadraticPowerContent.intVal p (quadF T D (-r-T)) = 1 := by
    rw [quadF_conjugate]
    exact hroot.2
  have hplus_unit := ramified_unit_shift hp hu hrderiv huunit
  have hplus_ne : quadF T D (r+1) ≠ 0 := ramified_value_nonzero_of_unit hp hplus_unit
  have hplus_val : QuadraticPowerContent.intVal p (quadF T D (r+1)) = 0 := by
    exact (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hplus_ne).mpr hplus_unit
  let rs : List Int := List.replicate (2*q-1) r ++ [r+1]
  let xs : List QPair := rs.map (homogeneousWitness f)
  have hlen : xs.length = 2*q := by simp [xs, rs]; omega
  have hrootC := ramified_factor_contract hp hf hh hroot.1 hroot.2
  have hplusC := ramified_factor_contract hp hf hh hplus_ne hplus_val
  have hweights : xs.map (orderNormValuation T D f p) =
      List.replicate (2*q-1) (2*h+1) ++ [2*h] := by
    simp [xs, rs, hrootC.2.2.2.2, hplusC.2.2.2.2]
  have hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    have hs' : s = r ∨ s = r+1 := by
      have hcount : 2*q-1 ≠ 0 := by omega
      simp [rs, hcount] at hs
      exact hs
    rcases hs' with rfl | rfl
    · exact hrootC.1
    · exact hplusC.1
  have hglob : ∀ x ∈ xs, globallyPrimitive x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    simp [globallyPrimitive, content, homogeneousWitness]
  have hloc : ∀ x ∈ xs, locallyPrimitive p x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    exact homogeneous_locallyPrimitive hp s
  have hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    have hs' : s = r ∨ s = r+1 := by
      have hcount : 2*q-1 ≠ 0 := by omega
      simp [rs, hcount] at hs
      exact hs
    rcases hs' with rfl | rfl
    · exact hrootC.2.2.2.1
    · exact hplusC.2.2.2.1
  have hpos : ∀ x ∈ xs, 0 < orderNormValuation T D f p x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    have hs' : s = r ∨ s = r+1 := by
      have hcount : 2*q-1 ≠ 0 := by omega
      simp [rs, hcount] at hs
      exact hs
    rcases hs' with rfl | rfl
    · simpa [hrootC.2.2.2.2] using hhpos
    · simp [hplusC.2.2.2.2]
      omega
  have hC0 := ramified_product_content_floor xs hp hf hh hmax hdisc hx hloc hnorm
  rw [hweights] at hC0
  have hsum : (List.replicate (2*q-1) (2*h+1) ++ [2*h]).sum =
      2*((2*q)*h+q-1)+1 := by
    simp [List.sum_replicate, Nat.nsmul_eq_mul]
    exact ramified_even_weight_sum hq
  have hC : ambientContentVal p f (orderProduct T D f xs) =
      (2*q)*h+q-1 := by
    rw [hC0, hsum]
    omega
  have hprodNz : orderProduct T D f xs ≠ ⟨0,0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hnormProd : orderNorm T D f (orderProduct T D f xs) ≠ 0 :=
    orderProduct_norm_ne_zero hnorm
  have hV := orderNormValuation_product_add hp hnorm
  have hweights' : xs.map (fun x =>
      QuadraticPowerContent.intVal p (orderNorm T D f x)) =
      List.replicate (2*q-1) (2*h+1) ++ [2*h] := by
    change xs.map (fun x =>
      QuadraticPowerContent.intVal p (orderNorm T D f x)) = _ at hweights
    exact hweights
  have hexcess' : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) >
        2 * ambientContentVal p f (orderProduct T D f xs) := by
    rw [hV, hweights', hsum, hC]
    omega
  have hexcess : QuadraticPowerContent.intVal p
      (qNorm T D (adapted f (orderProduct T D f xs))) >
        2 * ambientContentVal p f (orderProduct T D f xs) := by
    simpa [orderNorm] using hexcess'
  have hdef := norm_excess_forces_exact_defect_general hp hf hprodNz
    (by simpa [orderNorm] using hnormProd) hexcess
  have ht : orderContentVal p (orderProduct T D f xs) =
      (2*q-1)*h+q-1 := by
    rw [hC] at hdef
    rw [hh] at hdef
    have ht' : ((2*q)*h+q-1) -
        orderContentVal p (orderProduct T D f xs) = h := hdef
    have h2 : 2*q-1=2*(q-1)+1 := by omega
    have hsplit : (2*q)*h+q-1 =
        ((2*q-1)*h+q-1)+h := by
      rw [h2, Nat.add_sub_assoc (by omega : 1 ≤ q)]
      have hqeq : q=(q-1)+1 := (Nat.sub_add_cancel hq).symm
      rw [hqeq]
      simp
      ring
    have htle : orderContentVal p (orderProduct T D f xs) ≤
        (2*q)*h+q-1 := by omega
    have hsum := (Nat.sub_eq_iff_eq_add htle).1 ht'
    omega
  refine ⟨xs, hlen, hx, hglob, hloc, hnorm, hpos, ?_⟩
  rw [hweights, ht]
  simpa using (ramified_even_distance_arithmetic hq hhpos)

theorem ramified_singular_odd
    {T D : Int} {p f h q : Nat}
    (hq : 1 ≤ q) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hhpos : 1 ≤ h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ∃ xs : List QPair,
      xs.length = 2*q+1 ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      (∀ x ∈ xs, 0 < orderNormValuation T D f p x) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h := by
  obtain ⟨r, u, hu, huunit, hrne, hrderiv⟩ :=
    ramified_root_exact_data hp hmax hdisc
  have hrdiv : (p : Int) ∣ quadF T D r := ⟨u, hu⟩
  have hroot := ramified_exact_one_of_dvd hp hmax hdisc hrdiv
  have hconj_ne : quadF T D (-r-T) ≠ 0 := by
    rw [quadF_conjugate]
    exact hroot.1
  have hconj_val : QuadraticPowerContent.intVal p (quadF T D (-r-T)) = 1 := by
    rw [quadF_conjugate]
    exact hroot.2
  have hshift_div := ramified_shift_div hrdiv hrderiv
  have hshift := ramified_exact_one_of_dvd hp hmax hdisc hshift_div
  have hunitu := quadF_shift_unit hp hu hrderiv huunit
  have hunitu_ne : quadF T D (u-r-T) ≠ 0 :=
    ramified_value_nonzero_of_unit hp hunitu
  have hunitu_val : QuadraticPowerContent.intVal p (quadF T D (u-r-T)) = 0 := by
    exact (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hunitu_ne).mpr hunitu
  let block : List Int := [r, -r-T]
  let tail : List Int := [r, -r-T+p, u-r-T]
  let rs : List Int := List.flatten (List.replicate (q-1) block) ++ tail
  let xs : List QPair := rs.map (homogeneousWitness f)
  have hlen : xs.length = 2*q+1 := by
    simp [xs, rs, block, tail]
    omega
  have hrootC := ramified_factor_contract hp hf hh hroot.1 hroot.2
  have hconjC := ramified_factor_contract hp hf hh hconj_ne hconj_val
  have hshiftC := ramified_factor_contract hp hf hh hshift.1 hshift.2
  have hunitC := ramified_factor_contract hp hf hh hunitu_ne hunitu_val
  have hweights : xs.map (orderNormValuation T D f p) =
      List.replicate (2*q) (2*h+1) ++ [2*h] := by
    have hflat := ramified_flatten_replicate_pair (q-1) (2*h+1)
    simp [xs, rs, block, tail, hrootC.2.2.2.2,
      hconjC.2.2.2.2, hshiftC.2.2.2.2, hunitC.2.2.2.2]
    rw [hflat]
    have hcount : 2*q = (q-1)*2+2 := by omega
    rw [hcount, List.replicate_add]
    have hcomm : 2*(q-1) = (q-1)*2 := by omega
    rw [hcomm]
    simp
  have hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    simp [rs, block, tail] at hs
    rcases hs with hs | hs
    · have hcount : q-1 ≠ 0 := by omega
      have hs' : s = r ∨ s = -r-T := by simpa [hcount] using hs
      rcases hs' with rfl | rfl
      · exact hrootC.1
      · exact hconjC.1
    · rcases hs with rfl | rfl | rfl
      · exact hrootC.1
      · exact hshiftC.1
      · exact hunitC.1
  have hglob : ∀ x ∈ xs, globallyPrimitive x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    simp [globallyPrimitive, content, homogeneousWitness]
  have hloc : ∀ x ∈ xs, locallyPrimitive p x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    exact homogeneous_locallyPrimitive hp s
  have hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    simp [rs, block, tail] at hs
    rcases hs with hs | hs
    · have hcount : q-1 ≠ 0 := by omega
      have hs' : s = r ∨ s = -r-T := by simpa [hcount] using hs
      rcases hs' with rfl | rfl
      · exact hrootC.2.2.2.1
      · exact hconjC.2.2.2.1
    · rcases hs with rfl | rfl | rfl
      · exact hrootC.2.2.2.1
      · exact hshiftC.2.2.2.1
      · exact hunitC.2.2.2.1
  have hpos : ∀ x ∈ xs, 0 < orderNormValuation T D f p x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    simp [rs, block, tail] at hs
    rcases hs with hs | hs
    · have hcount : q-1 ≠ 0 := by omega
      have hs' : s = r ∨ s = -r-T := by simpa [hcount] using hs
      rcases hs' with rfl | rfl
      · simp [hrootC.2.2.2.2]
      · simp [hconjC.2.2.2.2]
    · rcases hs with rfl | rfl | rfl
      · simp [hrootC.2.2.2.2]
      · simp [hshiftC.2.2.2.2]
      · simp [hunitC.2.2.2.2]
        omega
  have hblock : ambientProduct T D (block.map residualPair) =
      ⟨-quadF T D r, 0⟩ := by
    simpa [block, ambientProduct, mul_one_right] using
      (ramified_residual_pair_identity (T := T) (D := D) (r := r))
  have htail : ambientProduct T D (tail.map residualPair) =
      ⟨-p * quadF T D (r-u), 0⟩ := by
    dsimp [tail]
    simp only [List.map_cons, List.map_nil, ambientProduct]
    rw [mul_one_right, mul_assoc_ambient]
    simpa [mul_comm] using (ramified_residual_triple_product hu hrderiv)
  have hres : ambientProduct T D (rs.map residualPair) =
      ⟨(-quadF T D r)^(q-1) * (-p * quadF T D (r-u)), 0⟩ := by
    dsimp [rs]
    have hmap : List.map residualPair
        (List.flatten (List.replicate (q-1) block)) =
        List.flatten (List.replicate (q-1) (block.map residualPair)) := by
      rw [List.map_flatten]
      simp
    rw [List.map_append, hmap, ambientProduct_append]
    rw [ambientProduct_replicate_scalar hblock, htail]
    simp [mul]
  have hprod_b : (orderProduct T D f xs).b = 0 := by
    have hscale := orderProduct_homogeneous_scale (T := T) (D := D)
      (f := f) (rs := rs) hf (by simp [rs, block, tail])
    dsimp at hscale
    rw [hres] at hscale
    simpa [xs, rs] using congrArg QPair.b hscale
  have hC0 := ramified_product_content_floor xs hp hf hh hmax hdisc hx hloc hnorm
  rw [hweights] at hC0
  have hsum : (List.replicate (2*q) (2*h+1) ++ [2*h]).sum =
      2*((2*q+1)*h+q) := by
    simp [List.sum_replicate, Nat.nsmul_eq_mul]
    exact ramified_odd_weight_sum
  have hC : ambientContentVal p f (orderProduct T D f xs) =
      (2*q+1)*h+q := by
    rw [hC0, hsum]
    omega
  have ht : orderContentVal p (orderProduct T D f xs) =
      (2*q+1)*h+q := ambientContent_eq_orderContent_of_b_zero hprod_b ▸ hC
  refine ⟨xs, hlen, hx, hglob, hloc, hnorm, hpos, ?_⟩
  rw [hweights, ht]
  simpa using (ramified_odd_distance_arithmetic hq hhpos)

private theorem make_ramified_singular_witness
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2)
    {xs : List QPair} (hlen : xs.length = m)
    (hx : ∀ x ∈ xs, x ≠ ⟨0,0⟩)
    (hglob : ∀ x ∈ xs, globallyPrimitive x)
    (hloc : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hpos : ∀ x ∈ xs, 0 < orderNormValuation T D f p x)
    (hdist : actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) = h) :
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h := by
  have hpNat : Nat.Prime p := Nat.prime_def.mpr hp
  have hpdvd : p ∣ f := prime_dvd_conductor_of_pos hp hf hh hhpos
  let w : SingularWitness T D f p m h :=
    { factors := xs
      factor_count := hlen
      prime := hpNat
      conductor_pos := hf
      prime_divides_conductor := hpdvd
      conductor_valuation := hh
      singular_depth := hhpos
      factor_count_pos := hm
      maximal_integral_basis := hmax
      quadratic_field := hfield
      factors_nonzero := hx
      norm_nonzero := hnorm
      globallyPrimitive := hglob
      locallyPrimitive := hloc
      positiveLocalNormValuation := by
        intro x hx'
        refine ⟨orderNormValuation T D f p x, ?_, ?_⟩
        · exact QuadraticPowerContent.eVal_of_ne_zero (hnorm x hx')
        · exact hpos x hx' }
  refine ⟨w, ?_⟩
  exact hdist

theorem ramified_singular_attainment
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hmaxOrder : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2) :
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h := by
  rcases Nat.even_or_odd m with hEven | hOdd
  · rcases hEven with ⟨q, hmq⟩
    have hq : 1 ≤ q := by omega
    obtain ⟨xs, hlen, hx, hg, hl, hn, hpv, hd⟩ :=
      ramified_singular_even (T := T) (D := D) (p := p) (f := f)
        (h := h) (q := q) hq hp hf hh hhpos hmax hdisc
    subst m
    have hlen' : xs.length = q + q := by simpa [two_mul] using hlen
    have hw := make_ramified_singular_witness (T := T) (D := D)
      (p := p) (f := f) (h := h) (m := q+q) (by omega) hhpos hp hf hh
      hmaxOrder hfield hlen' hx hg hl hn hpv hd
    exact hw
  · rcases hOdd with ⟨q, hmq⟩
    have hq : 1 ≤ q := by omega
    obtain ⟨xs, hlen, hx, hg, hl, hn, hpv, hd⟩ :=
      ramified_singular_odd (T := T) (D := D) (p := p) (f := f)
        (h := h) (q := q) hq hp hf hh hhpos hmax hdisc
    subst m
    have hw := make_ramified_singular_witness (T := T) (D := D)
      (p := p) (f := f) (h := h) (m := 2*q+1) (by omega) hhpos hp hf hh
      hmaxOrder hfield hlen hx hg hl hn hpv hd
    simpa using hw

theorem ramified_singular_exact_maximum
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmaxLocal : QuadraticPowerContent.LocallyMaximalAt T D p)
    (hdisc : (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ h) ∧
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = h := by
  constructor
  · intro xs hlen hx hl hn
    exact concrete_ramified_nonsplit_upper xs (by omega) hp hf hh
      hmaxLocal hdisc hx hl hn
  · exact ramified_singular_attainment hm hhpos hp hf hh hmaxLocal hdisc hmax hfield

/- A fixed-coordinate split wrapper keeps the universal upper bound and the
   constructed proof-carrying singular witness in one theorem. -/
theorem split_singular_exact_maximum
    {T D : Int} {p f h m : Nat} {s1 : Int}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hmax : QuadraticPowerContent.MaximalOrder T D)
    (hfield : ∀ r : Int, T ^ 2 - 4 * D ≠ r ^ 2)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) :
    (∀ xs : List QPair, xs.length = m →
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) →
      (∀ x ∈ xs, locallyPrimitive p x) →
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) →
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) ≤ (m-1)*h) ∧
    ∃ w : SingularWitness T D f p m h,
      actualDistance (w.factors.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f w.factors)) = (m-1)*h := by
  let U : Nat := max 1 (2 * (m - 2) * h)
  have hU : max 1 (2 * (m - 2) * h) ≤ U := by rfl
  constructor
  · intro xs hlen hx hprim hnorm
    have hu := concrete_split_upper xs (by omega) hp hf hh hdisc hs hx hprim hnorm
    simpa [hlen] using hu
  · exact split_singular_attainment_with_distance
      (T := T) (D := D) (p := p) (f := f) (h := h) (m := m) (U := U)
      hm hhpos hp hf hh hmax hfield hdisc s1 hs hU

end QpcMulti
