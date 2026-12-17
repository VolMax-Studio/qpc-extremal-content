import QpcMulti.Sharpness

namespace QpcMulti

/-! Fixed-coordinate simple-root lifting and universal fixed-order attainment. -/

def quadF (T D r : Int) : Int := r ^ 2 + T * r + D

def quadDeriv (T r : Int) : Int := 2 * r + T

private theorem exists_mod_root_coefficient {p : Nat} (hp : Nat.Prime p)
    {q g : Int} (hg : ¬ (p : Int) ∣ g) :
    ∃ j : Nat, j < p ∧ (p : Int) ∣ q + (j : Int) * g := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hgnat : ¬ p ∣ g.natAbs := by
    intro hd
    apply hg
    apply (Int.natAbs_dvd_natAbs (a := (p : Int)) (b := g)).mp
    simpa using hd
  have hcop : g.natAbs.Coprime p := (hp.coprime_iff_not_dvd).mpr hgnat |>.symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime g.natAbs hcop
  have huabs : (u : ZMod p) = (g.natAbs : ZMod p) := by rfl
  rcases Int.natAbs_eq g with hgpos | hgneg
  · let jz : ZMod p := -(q : ZMod p) * (u : ZMod p)⁻¹
    have hjcast : (jz.val : ZMod p) = jz := by simpa using (ZMod.natCast_val jz)
    refine ⟨jz.val, ZMod.val_lt jz, ?_⟩
    rw [hgpos]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add, Int.cast_mul]
    simp only [Int.cast_natCast]
    change (q : ZMod p) + (jz.val : ZMod p) * (g.natAbs : ZMod p) = 0
    rw [hjcast]
    dsimp [jz]
    rw [← huabs]
    have hi : (u : ZMod p)⁻¹ * (u : ZMod p) = 1 := Units.inv_val u
    calc
      (q : ZMod p) + -q * (u : ZMod p)⁻¹ * u = q - q * ((u : ZMod p)⁻¹ * u) := by ring
      _ = 0 := by rw [hi]; ring
  · let jz : ZMod p := (q : ZMod p) * (u : ZMod p)⁻¹
    have hjcast : (jz.val : ZMod p) = jz := by simpa using (ZMod.natCast_val jz)
    refine ⟨jz.val, ZMod.val_lt jz, ?_⟩
    rw [hgneg]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add, Int.cast_mul]
    simp only [Int.cast_neg, Int.cast_natCast]
    change (q : ZMod p) + (jz.val : ZMod p) * -(g.natAbs : ZMod p) = 0
    rw [hjcast]
    dsimp [jz]
    rw [← huabs]
    have hi : (u : ZMod p)⁻¹ * (u : ZMod p) = 1 := Units.inv_val u
    calc
      (q : ZMod p) + q * (u : ZMod p)⁻¹ * -(u : ZMod p) = q - q * ((u : ZMod p)⁻¹ * u) := by ring
      _ = 0 := by rw [hi]; ring

private theorem exists_mod_nonroot_coefficient {p : Nat} (hp : Nat.Prime p)
    {q g : Int} (hg : ¬ (p : Int) ∣ g) :
    ∃ j : Nat, j < p ∧ ¬ (p : Int) ∣ q + (j : Int) * g := by
  by_cases hq : (p : Int) ∣ q
  · have hp2 := hp.two_le
    refine ⟨1, by omega, ?_⟩
    intro h
    apply hg
    have hs : (p : Int) ∣ (q + (1 : Int) * g) - q := dvd_sub h hq
    simpa [sub_eq_add_neg, add_assoc] using hs
  · have hp2 := hp.two_le
    exact ⟨0, by omega, by simpa using hq⟩

private theorem derivative_unit_of_root_and_disc
    {T D : Int} {p : Nat} (hp : Nat.Prime p) {r : Int}
    (hroot : (p : Int) ∣ quadF T D r)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D) :
    ¬ (p : Int) ∣ quadDeriv T r := by
  intro hg
  apply hdisc
  have hsq : (p : Int) ∣ (quadDeriv T r) ^ 2 := dvd_pow hg (by decide)
  have hfour : (p : Int) ∣ 4 * quadF T D r := dvd_mul_of_dvd_right hroot 4
  have hs : (p : Int) ∣ (quadDeriv T r) ^ 2 - 4 * quadF T D r := dvd_sub hsq hfour
  have heq : quadDeriv T r ^ 2 - 4 * quadF T D r =
      QuadraticPowerContent.disc T D := by
    simp [quadDeriv, quadF, QuadraticPowerContent.disc]
    ring
  rw [heq] at hs
  exact hs

private theorem quadF_lift_identity
    (T D r j : Int) (p k : Nat) (q : Int)
    (hq : quadF T D r = (p : Int)^k * q) :
    quadF T D (r + j * (p : Int)^k) =
      (p : Int)^k * (q + j * quadDeriv T r + j^2 * (p : Int)^k) := by
  calc
    quadF T D (r + j * (p : Int)^k) =
        quadF T D r + j * quadDeriv T r * (p : Int)^k +
          j^2 * (p : Int)^(2*k) := by
            simp [quadF, quadDeriv]
            ring
    _ = (p : Int)^k * (q + j * quadDeriv T r + j^2 * (p : Int)^k) := by
      rw [hq]
      ring

private theorem simple_root_lift_step
    {T D : Int} {p k : Nat} (hp : Nat.Prime p) (hk : 1 ≤ k)
    {r : Int} (hderiv : ¬ (p : Int) ∣ quadDeriv T r)
    (hpow : (p : Int)^k ∣ quadF T D r) :
    ∃ j : Nat, j < p ∧
      (p : Int)^(k+1) ∣ quadF T D (r + (j : Int) * (p : Int)^k) ∧
      ¬ (p : Int) ∣ quadDeriv T (r + (j : Int) * (p : Int)^k) := by
  rcases hpow with ⟨q, hq⟩
  obtain ⟨j, hjlt, hjdiv⟩ := exists_mod_root_coefficient hp hderiv (q := q) (g := quadDeriv T r)
  refine ⟨j, hjlt, ?_, ?_⟩
  · rw [quadF_lift_identity T D r (j : Int) p k q hq]
    have hpk : (p : Int) ∣ (p : Int)^k := by
      rw [show k = (k-1)+1 by omega, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_refl (p : Int)) _
    have hpterm : (p : Int) ∣ (j : Int)^2 * (p : Int)^k :=
      dvd_mul_of_dvd_right hpk _
    have hsum : (p : Int) ∣ q + (j : Int) * quadDeriv T r + (j : Int)^2 * (p : Int)^k := by
      exact dvd_add hjdiv hpterm
    rcases hsum with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hz' : q + (j : Int) * quadDeriv T r + (j : Int)^2 * (p : Int)^k =
        (p : Int) * z := by simpa [pow_two] using hz
    rw [hz', pow_succ]
    ring
  · intro hnew
    apply hderiv
    have hpk : (p : Int) ∣ (p : Int)^k := by
      rw [show k = (k-1)+1 by omega, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_refl (p : Int)) _
    have hterm : (p : Int) ∣ 2 * (j : Int) * (p : Int)^k :=
      dvd_mul_of_dvd_right hpk _
    have heq : quadDeriv T (r + (j : Int) * (p : Int)^k) =
        quadDeriv T r + 2 * (j : Int) * (p : Int)^k := by
      simp [quadDeriv]
      ring
    rw [heq] at hnew
    have hs := dvd_sub hnew hterm
    simpa [sub_eq_add_neg, add_assoc] using hs

/-- A simple root modulo `p` can be lifted to every finite positive depth using
only integer arithmetic.  The derivative remains a unit at every stage. -/
theorem simple_root_lift_exists
    {T D : Int} {p U : Nat} (hp : Nat.Prime p)
    {s1 : Int}
    (hroot : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hU : 1 ≤ U) :
    ∃ r : Int, (p : Int)^U ∣ quadF T D r ∧
      ¬ (p : Int) ∣ quadDeriv T r := by
  let r0 : Int := -s1
  have hroot0 : (p : Int) ∣ quadF T D r0 := by
    dsimp [r0, quadF]
    convert hroot using 1 <;> ring
  have hderiv0 : ¬ (p : Int) ∣ quadDeriv T r0 := by
    exact derivative_unit_of_root_and_disc hp hroot0 hdisc
  have hlift : ∀ n : Nat, ∃ r : Int,
      (p : Int)^(n+1) ∣ quadF T D r ∧
        ¬ (p : Int) ∣ quadDeriv T r := by
    intro n
    induction n with
    | zero =>
        exact ⟨r0, by simpa using hroot0, hderiv0⟩
    | succ n ih =>
        rcases ih with ⟨r, hpow, hderiv⟩
        rcases simple_root_lift_step hp (by omega) hderiv hpow with
          ⟨j, hj, hnext, hnextderiv⟩
        exact ⟨r + (j : Int) * (p : Int)^(n+1), hnext, hnextderiv⟩
  obtain ⟨rU, hpowU, hderivU⟩ := hlift (U - 1)
  have hpowU' : (p : Int)^U ∣ quadF T D rU := by
    simpa [Nat.sub_add_cancel hU] using hpowU
  refine ⟨rU, hpowU', hderivU⟩

/-- For every requested finite depth there is an evaluation with exactly that
valuation.  The final coefficient is chosen outside the unique root residue,
so the evaluation is automatically nonzero. -/
theorem exact_depth_root_exists
    {T D : Int} {p U : Nat} (hp : Nat.Prime p)
    {s1 : Int}
    (hroot : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hU : 1 ≤ U) :
    ∃ r : Int, quadF T D r ≠ 0 ∧
      QuadraticPowerContent.intVal p (quadF T D r) = U := by
  obtain ⟨r0, hpow, hderiv⟩ := simple_root_lift_exists hp hroot hdisc hU
  rcases hpow with ⟨q, hq⟩
  obtain ⟨j, hjlt, hjnot⟩ :=
    exists_mod_nonroot_coefficient hp hderiv (q := q) (g := quadDeriv T r0)
  let r : Int := r0 + (j : Int) * (p : Int)^U
  let w : Int := q + (j : Int) * quadDeriv T r0 +
    (j : Int)^2 * (p : Int)^U
  have hval : quadF T D r = (p : Int)^U * w := by
    dsimp [r, w]
    rw [quadF_lift_identity T D r0 (j : Int) p U q hq]
  have hpterm : (p : Int) ∣ (j : Int)^2 * (p : Int)^U := by
    have hpk : (p : Int) ∣ (p : Int)^U := by
      rw [show U = (U-1)+1 by omega, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_refl (p : Int)) _
    exact dvd_mul_of_dvd_right hpk _
  have hwnot : ¬ (p : Int) ∣ w := by
    intro hw
    apply hjnot
    have hs := dvd_sub hw hpterm
    simpa [w, sub_eq_add_neg, add_assoc] using hs
  have hnotpow : ¬ (p : Int)^(U+1) ∣ quadF T D r := by
    intro hhigh
    rcases hhigh with ⟨z, hz⟩
    have heq : (p : Int)^U * w = (p : Int)^U * ((p : Int) * z) := by
      rw [← hval, hz, pow_succ]
      ring
    have hpU_ne : (p : Int)^U ≠ 0 :=
      Int.pow_ne_zero (by exact_mod_cast hp.ne_zero)
    have hwz : w = (p : Int) * z := mul_left_cancel₀ hpU_ne heq
    exact hwnot ⟨z, hwz⟩
  have hnonzero : quadF T D r ≠ 0 := by
    intro hz
    apply hnotpow
    rw [hz]
    exact dvd_zero _
  exact ⟨r, hnonzero, (QuadraticPowerContent.intVal_eq_iff hp.two_le hnonzero).mpr
    ⟨by rw [hval]; exact dvd_mul_of_dvd_left (dvd_refl _) _, hnotpow⟩⟩

theorem homogeneous_factor_content_eq
    {p f h : Nat} (hf : 1 ≤ f) (hh : conductorVal p f = h) (r : Int) :
    ambientContentVal p f (homogeneousWitness f r) = h := by
  unfold ambientContentVal homogeneousWitness
  rw [show Int.gcd ((f : Int) * r) ((f : Int) * 1) =
      (f : Int).natAbs * Int.gcd r 1 by rw [Int.gcd_mul_left]]
  rw [show Int.gcd r 1 = 1 by simp]
  rw [Int.natAbs_natCast]
  simpa [conductorVal, QuadraticPowerContent.intVal] using hh

theorem homogeneous_locallyPrimitive
    {p f : Nat} (hp : QuadraticPowerContent.IsPrime p) (r : Int) :
    locallyPrimitive p (homogeneousWitness f r) := by
  dsimp [locallyPrimitive, homogeneousWitness]
  intro hdiv
  have hdiv' : (p : Int) ∣ (1 : Int) := by
    simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hdiv
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdiv'))

theorem homogeneous_factor_norm_formula
    {T D : Int} {f : Nat} (r : Int) :
    orderNorm T D f (homogeneousWitness f r) =
      (f : Int)^2 * quadF T D r := by
  simp [orderNorm, adapted, homogeneousWitness, qNorm, quadF]
  ring

theorem homogeneous_factor_valuation_eq
    {T D : Int} {p f h U : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    {r : Int} (hr : quadF T D r ≠ 0)
  (hrv : QuadraticPowerContent.intVal p (quadF T D r) = U) :
    orderNormValuation T D f p (homogeneousWitness f r) = 2*h + U := by
  change QuadraticPowerContent.intVal p
    (orderNorm T D f (homogeneousWitness f r)) = 2*h + U
  rw [homogeneous_factor_norm_formula]
  have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  rw [QuadraticPowerContent.intVal_mul hp (pow_ne_zero _ hf0) hr,
    QuadraticPowerContent.intVal_pow hp hf0]
  have hfval : QuadraticPowerContent.intVal p (f : Int) = h := by
    simpa [conductorVal] using hh
  rw [hrv, hfval]

structure HomogeneousSplitWitness
    (T D : Int) (p f h m U : Nat) where
  r : Int
  root_nonzero : quadF T D r ≠ 0
  root_valuation : QuadraticPowerContent.intVal p (quadF T D r) = U
  factors : List QPair
  factors_eq : factors = homogeneousFactors m f r
  factor_count : factors.length = m
  factor_nonzero : ∀ x ∈ factors, x ≠ ⟨0,0⟩
  globally_primitive : ∀ x ∈ factors, globallyPrimitive x
  locally_primitive : ∀ x ∈ factors, locallyPrimitive p x
  norm_nonzero : ∀ x ∈ factors, orderNorm T D f x ≠ 0
  weights : factors.map (orderNormValuation T D f p) =
    List.replicate m (2*h+U)
  ambient_content :
    ambientContentVal p f (orderProduct T D f factors) = m*h
  order_content :
    orderContentVal p (orderProduct T D f factors) = (m-1)*h
  distance :
    actualDistance (factors.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f factors)) = (m-1)*h

theorem homogeneous_split_attainment_with_witness
    {T D : Int} {p f h m U : Nat} {s1 : Int}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hU : max 1 (2 * (m - 2) * h) ≤ U) :
    Nonempty (HomogeneousSplitWitness T D p f h m U) := by
  have hUpos : 1 ≤ U := le_trans (by simp) hU
  obtain ⟨r, hrne, hrv⟩ := exact_depth_root_exists (Nat.prime_def.mpr hp)
    hs hdisc hUpos
  let x : QPair := homogeneousWitness f r
  have hx : x ≠ ⟨0, 0⟩ := by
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
    have hone : p = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdiv')
    exact hp.ne_one hone
  have hcx : ambientContentVal p f x = h := by
    dsimp [x]
    exact homogeneous_factor_content_eq hf hh r
  have hvx : orderNormValuation T D f p x = 2*h + U := by
    dsimp [x]
    exact homogeneous_factor_valuation_eq hp hf hh hrne hrv
  have hbridge := split_factor_bridge_named (T := T) (D := D) (p := p)
    (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs hx hprimx hnormx
  let u1 := splitFirstResidual T D p f s1 x
  let u2 := splitSecondResidual T D p f s1 x
  have hu : u1 + u2 = U := by
    have hval : orderNormValuation T D f p x =
        2 * ambientContentVal p f x + u1 + u2 := by
      simpa [u1, u2, splitFactorContent, splitFactorWeight] using hbridge.2.1
    rw [hcx, hvx] at hval
    omega
  have hu0 : u1 = 0 ∨ u2 = 0 := by
    exact hbridge.2.2.1
  have hmin : min u1 u2 = 0 := by
    rcases hu0 with h1 | h2
    · simp [h1]
    · simp [h2]
  let xs := homogeneousFactors m f r
  have hxs : ∀ y ∈ xs, y ≠ ⟨0, 0⟩ := by
    intro y hy
    have : y = x := by simpa [xs, x] using (List.mem_replicate.mp hy).2
    simpa [this] using hx
  have hnorms : ∀ y ∈ xs, orderNorm T D f y ≠ 0 := by
    intro y hy
    have : y = x := by simpa [xs, x] using (List.mem_replicate.mp hy).2
    simpa [this] using hnormx
  have hprodC := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hxs hnorms
  have hprodC' : ambientContentVal p f (orderProduct T D f xs) = m*h := by
    have hcx' : splitFactorContent p f (homogeneousWitness f r) = h := by
      simpa [splitFactorContent, x] using hcx
    have hcxamb : ambientContentVal p f (homogeneousWitness f r) = h := by
      simpa [x] using hcx
    have hu1' : splitFirstResidual T D p f s1 (homogeneousWitness f r) = u1 := by
      rfl
    have hu2' : splitSecondResidual T D p f s1 (homogeneousWitness f r) = u2 := by
      rfl
    simpa [xs, homogeneousFactors, splitFactorContent, hcx', hcxamb, hu1', hu2', hmin,
      List.sum_replicate] using hprodC
  have hvals : (xs.map (orderNormValuation T D f p)) =
      List.replicate m (2*h+U) := by
    have hvx' : orderNormValuation T D f p (homogeneousWitness f r) = 2*h+U := by
      simpa [x] using hvx
    simpa [xs, homogeneousFactors, hvx']
  have hprodNz : orderNorm T D f (orderProduct T D f xs) ≠ 0 :=
    orderProduct_norm_ne_zero hnorms
  have hV := orderNormValuation_product_add hp hnorms
  have hV' : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) = m * (2*h+U) := by
    have hvals' : xs.map (fun y => QuadraticPowerContent.intVal p
        (orderNorm T D f y)) = List.replicate m (2*h+U) := by
      change xs.map (fun y => QuadraticPowerContent.intVal p
        (qNorm T D (adapted f y))) = List.replicate m (2*h+U) at hvals
      exact hvals
    rw [hV, hvals']
    simp [List.sum_replicate]
  have hexcess : QuadraticPowerContent.intVal p
      (qNorm T D (adapted f (orderProduct T D f xs))) >
      2 * ambientContentVal p f (orderProduct T D f xs) := by
    change QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) > _
    rw [hV', hprodC']
    have hmpos : 0 < m := by omega
    have hinc : 2*h < 2*h+U := by omega
    calc
      2 * (m*h) = m * (2*h) := by ring
      _ < m * (2*h+U) := Nat.mul_lt_mul_of_pos_left hinc hmpos
  have hdef := norm_excess_forces_exact_defect_general hp hf
    (orderProduct_nonzero_of_norms hnorms) (by simpa [orderNorm] using hprodNz) hexcess
  have ht : orderContentVal p (orderProduct T D f xs) = (m-1)*h := by
    rw [hprodC'] at hdef
    rw [hh] at hdef
    have htle : orderContentVal p (orderProduct T D f xs) ≤ m*h := by
      rw [← hprodC']
      exact orderContentVal_le_ambientContentVal hp hf
        (orderProduct_nonzero_of_norms hnorms)
    have heq := (Nat.sub_eq_iff_eq_add htle).mp hdef
    have hm_eq : m = (m - 1) + 1 := by omega
    have hsplit : m*h = h + ((m-1)*h) := by
      calc
        m*h = ((m-1)+1)*h := congrArg (fun n => n*h) hm_eq
        _ = (m-1)*h + 1*h := by rw [Nat.add_mul]
        _ = h + (m-1)*h := by simp [Nat.mul_one, Nat.add_comm]
    have hadd : h + orderContentVal p (orderProduct T D f xs) =
        h + ((m-1)*h) := by
      calc
        h + orderContentVal p (orderProduct T D f xs) = m*h := heq.symm
        _ = h + ((m-1)*h) := hsplit
    exact Nat.add_left_cancel hadd
  have hcount : xs.length = m := by
    simp [xs, homogeneousFactors]
  have hglobx : globallyPrimitive x := by
    dsimp [x, globallyPrimitive, content, homogeneousWitness]
    simp
  have hglob : ∀ y ∈ xs, globallyPrimitive y := by
    intro y hy
    have hyx : y = x := by
      simpa [xs, x] using (List.mem_replicate.mp hy).2
    simpa [hyx] using hglobx
  have hloc : ∀ y ∈ xs, locallyPrimitive p y := by
    intro y hy
    have hyx : y = x := by
      simpa [xs, x] using (List.mem_replicate.mp hy).2
    simpa [hyx] using hprimx
  refine ⟨⟨r, hrne, hrv, xs, by rfl, hcount, hxs, hglob, hloc,
    hnorms, hvals, hprodC', ht, ?_⟩⟩
  rw [hvals, ht]
  exact homogeneous_distance_arithmetic m h U hm hhpos
    (le_trans (Nat.le_max_right 1 _) hU)

/-- Distance-only compatibility projection from the proof-carrying split witness. -/
theorem homogeneous_split_attainment
    {T D : Int} {p f h m U : Nat} {s1 : Int}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hU : max 1 (2 * (m - 2) * h) ≤ U) :
    ∃ r : Int,
      actualDistance ((homogeneousFactors m f r).map
        (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f (homogeneousFactors m f r))) =
          (m - 1) * h := by
  obtain ⟨w⟩ := homogeneous_split_attainment_with_witness
    hm hhpos hp hf hh hdisc hs hU
  exact ⟨w.r, by simpa [w.factors_eq] using w.distance⟩

/-- The zero-conductor-valuation boundary, with integer quadratic parameters and
all witness obligations exposed. -/
theorem units_boundary_attainment_int
    {T D : Int} {p f m : Nat}
    (hm : 2 ≤ m) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) :
    let xs : List QPair := List.replicate m orderUnit
    xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      (∀ x ∈ xs, orderNormValuation T D f p x = 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = 0 := by
  dsimp
  have hprod : orderProduct T D f (List.replicate m orderUnit) = orderUnit :=
    orderProduct_replicate_units T D f m
  have hmem : ∀ x ∈ List.replicate m orderUnit, x = orderUnit := by
    intro x hx
    exact (List.mem_replicate.mp hx).2
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hmem x hx]
    exact orderUnit_nonzero
  · intro x hx
    rw [hmem x hx]
    exact orderUnit_globallyPrimitive
  · intro x hx
    rw [hmem x hx]
    exact orderUnit_locallyPrimitive p hp.two_le
  · intro x hx
    rw [hmem x hx]
    simpa [orderUnit_norm] using (show orderNorm T D f orderUnit = 1 by
      exact orderUnit_norm T D f)
  · intro x hx
    rw [hmem x hx]
    exact orderUnit_normValuation T D f p hp.two_le
  · rw [hprod]
    have hc : orderContentVal p orderUnit = 0 := by
      simp [orderContentVal, orderUnit, content,
        QuadraticPowerContent.natVal_one]
    rw [hc]
    rw [show (List.replicate m orderUnit).map
        (orderNormValuation T D f p) = List.replicate m 0 by
      simp [orderUnit_normValuation T D f p hp.two_le]]
    exact (actualDistance_replicate_zero_iff m 0 0).mpr
      ⟨0, by omega, by simp⟩

/-- Fixed-order inert attainment.  The two explicit homogeneous factors have
unit residual norms; appending verified units transports the two-factor
attainment to every factor count. -/
theorem inert_fixed_order_attainment
    {T D : Int} {p f h m : Nat}
    (hm : 2 ≤ m) (hhpos : 1 ≤ h) (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hh : conductorVal p f = h)
    (hinert : CoordinateInertAt T D p) :
    ∃ xs : List QPair, xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive p x) ∧
      (∀ x ∈ xs, orderNorm T D f x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation T D f p))
        (orderContentVal p (orderProduct T D f xs)) = h := by
  let x0 : QPair := homogeneousWitness f 0
  let x1 : QPair := homogeneousWitness f (1 - T)
  have hunit : ¬ (p : Int) ∣ (1 : Int) := by
    intro hd
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd))
  have hq0 : ¬ (p : Int) ∣ qNorm T D ⟨0, 1⟩ := hinert 0 1 hunit
  have hq1 : ¬ (p : Int) ∣ qNorm T D ⟨1-T, 1⟩ := hinert (1-T) 1 hunit
  have hF0 : quadF T D 0 ≠ 0 := by
    intro hz
    apply hq0
    have hz' : qNorm T D ⟨0,1⟩ = 0 := by simpa [qNorm, quadF] using hz
    rw [hz']
    exact dvd_zero _
  have hF1 : quadF T D (1-T) ≠ 0 := by
    intro hz
    apply hq1
    have hz' : qNorm T D ⟨1-T,1⟩ = 0 := by simpa [qNorm, quadF] using hz
    rw [hz']
    exact dvd_zero _
  have hval0 : QuadraticPowerContent.intVal p (quadF T D 0) = 0 := by
    apply (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hF0).mpr
    simpa [qNorm, quadF] using hq0
  have hval1 : QuadraticPowerContent.intVal p (quadF T D (1-T)) = 0 := by
    apply (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hF1).mpr
    simpa [qNorm, quadF] using hq1
  have hv0 : orderNormValuation T D f p x0 = 2*h := by
    dsimp [x0]
    simpa using homogeneous_factor_valuation_eq hp hf hh hF0 hval0
  have hv1 : orderNormValuation T D f p x1 = 2*h := by
    dsimp [x1]
    simpa using homogeneous_factor_valuation_eq hp hf hh hF1 hval1
  have hn0 : orderNorm T D f x0 ≠ 0 := by
    dsimp [x0]
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hF0
  have hn1 : orderNorm T D f x1 ≠ 0 := by
    dsimp [x1]
    rw [homogeneous_factor_norm_formula]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hf))) hF1
  have hp0 : locallyPrimitive p x0 := by
    dsimp [x0]
    exact homogeneous_locallyPrimitive hp 0
  have hp1 : locallyPrimitive p x1 := by
    dsimp [x1]
    exact homogeneous_locallyPrimitive hp (1-T)
  have hg0 : globallyPrimitive x0 := by
    dsimp [x0, globallyPrimitive, content, homogeneousWitness]
    simp
  have hg1 : globallyPrimitive x1 := by
    dsimp [x1, globallyPrimitive, content, homogeneousWitness]
    simp
  have hprod2 : orderProduct T D f [x0, x1] =
      ⟨-D * (f : Int)^2, (f : Int)⟩ := by
    dsimp [x0, x1, homogeneousWitness, orderProduct, orderMul]
    congr 1 <;> ring
  have hD0 : D ≠ 0 := by
    intro hz
    apply hF0
    simp [quadF, hz]
  have hf0 : (f : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  have hDval : QuadraticPowerContent.intVal p D = 0 := by
    apply (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hD0).mpr
    simpa [qNorm, quadF] using hq0
  have hfval : QuadraticPowerContent.intVal p (f : Int) = h := by
    simpa [conductorVal] using hh
  have ht2 : orderContentVal p (orderProduct T D f [x0, x1]) = h := by
    rw [hprod2]
    unfold orderContentVal
    have ha : -D * (f : Int)^2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hD0)
      (pow_ne_zero _ hf0)
    rw [QuadraticPowerContent.intVal_gcd hp.two_le ha hf0]
    have hneg : -D * (f : Int)^2 = -(D * (f : Int)^2) := by ring
    rw [hneg, QuadraticPowerContent.intVal_neg,
      QuadraticPowerContent.intVal_mul hp hD0 (pow_ne_zero _ hf0),
      QuadraticPowerContent.intVal_pow hp hf0, hDval, hfval]
    omega
  let xs : List QPair := [x0, x1] ++ List.replicate (m-2) orderUnit
  have hlen : xs.length = m := by
    dsimp [xs]
    simp
    omega
  have hnonzero : ∀ x ∈ xs, x ≠ ⟨0,0⟩ := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact homogeneous_witness_nonzero f 0
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact homogeneous_witness_nonzero f (1-T)
      · have hx' : x = orderUnit := (List.mem_replicate.mp hx).2
        simpa [hx'] using orderUnit_nonzero
  have hglob : ∀ x ∈ xs, globallyPrimitive x := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hg0
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hg1
      · have hx' : x = orderUnit := (List.mem_replicate.mp hx).2
        simpa [hx'] using orderUnit_globallyPrimitive
  have hloc : ∀ x ∈ xs, locallyPrimitive p x := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp0
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hp1
      · have hx' : x = orderUnit := (List.mem_replicate.mp hx).2
        simpa [hx'] using orderUnit_locallyPrimitive p hp.two_le
  have hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0 := by
    intro x hx
    dsimp [xs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn0
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hn1
      · have hx' : x = orderUnit := (List.mem_replicate.mp hx).2
        rw [hx', orderUnit_norm]
        norm_num
  have hvals : xs.map (orderNormValuation T D f p) =
      [2*h, 2*h] ++ List.replicate (m-2) 0 := by
    dsimp [xs]
    simp [hv0, hv1, orderUnit_normValuation T D f p hp.two_le]
  have hprod : orderProduct T D f xs = orderProduct T D f [x0,x1] := by
    dsimp [xs]
    exact orderProduct_append_units T D f [x0,x1] (m-2)
  refine ⟨xs, hlen, hnonzero, hglob, hloc, hnorm, ?_⟩
  rw [hprod, ht2, hvals]
  rw [actualDistance_append_zeros_eq]
  simpa [List.replicate_succ] using
    (homogeneous_distance_arithmetic 2 h 0 (by omega) hhpos (by omega))

end QpcMulti
