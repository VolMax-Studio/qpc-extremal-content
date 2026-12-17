import QuadraticPowerContent.ConductorClassification

/-!
# Sharp Endpoint Error Bound in Conductor Orders (C1)

Formalizes:
* `conductor_endpoint_bound` (**C1**): For any prime `p`, any conductor valuation `h : Nat`
  (covering `h = 0` via `L0` and local maximality, and `h ≥ 1` via `C0_exhaustive`),
  locally maximal residual parameters `(t0, d0)` at `p`, locally primitive inputs `(a, b), (c, d)`
  with nonzero adapted norms `A, B`, and `M = min (v_p A) (v_p B)`, `t = v_p (gcd X Y)`:
  `t ≤ M ∧ min t (M - t) ≤ h`.
* Symbolic universal sharpness constructions for arbitrary `h ≥ 1`:
  - `C1_sharpness_split_five_family` (left endpoint `t = h`, all `h ≥ 1, L ≥ 1`)
  - `C1_sharpness_split_five_right_endpoint` (right endpoint `t = M - h`, all `h ≥ 1, L ≥ 1`)
  - `C1_sharpness_kth_power_family` (`k`-th power norms for all `h ≥ 1, k ≥ 2` and `F0` at `h = 1`)
  - `C1_sharpness_inert_two` (`p = 2`, `t0 = 1, d0 = 1`, Eisenstein conductor, all `h ≥ 1`)
  - `C1_sharpness_inert_general` (general `p ∤ t0, p ∤ d0, p ∤ Δ0`, plus `p = 3, t0 = 1, d0 = 2`)
  - `C1_sharpness_ramified_all_primes` (`d0 = p`, including wild ramification `p = 2`, all `h ≥ 1`)
-/

namespace QuadraticPowerContent

private theorem locallyMaximalAt_of_not_dvd_disc {t0 d0 : Int} {p : Nat}
    (hp : IsPrime p) (hdisc : ¬ (p : Int) ∣ disc t0 d0) :
    LocallyMaximalAt t0 d0 p := by
  by_cases hp2 : p = 2
  · subst hp2
    simp only [LocallyMaximalAt, ite_true]
    exact Or.inl hdisc
  · simp only [LocallyMaximalAt, hp2, ite_false]
    intro hsq
    apply hdisc
    have hp_dvd_sq : (p : Int) ∣ (p : Int) ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_mul_left _ _
    exact Int.dvd_trans hp_dvd_sq hsq

/-- **C1 (Sharp Endpoint Error Bound)**:
For every prime `p`, every conductor exponent `h ≥ 0`, residual basis `(t0, d0)` locally maximal
at `p`, locally primitive inputs `(a, b), (c, d)` with nonzero adapted norms `A, B`:
`t ≤ M` and `min t (M - t) ≤ h`, where `M = min (v_p A) (v_p B)` and `t = v_p (gcd X Y)`. -/
theorem conductor_endpoint_bound (p h : Nat) (t0 d0 a b c d : Int)
    (hp : IsPrime p) (hmax : LocallyMaximalAt t0 d0 p)
    (hab : ¬ p ∣ Int.gcd a b) (hcd : ¬ p ∣ Int.gcd c d)
    (hA : adaptedNorm p h t0 d0 a b ≠ 0) (hB : adaptedNorm p h t0 d0 c d ≠ 0) :
    let A := adaptedNorm p h t0 d0 a b
    let B := adaptedNorm p h t0 d0 c d
    let M := min (intVal p A) (intVal p B)
    let t := natVal p (Int.gcd (adaptedX p h d0 a b c d) (adaptedY p h t0 a b c d))
    t ≤ M ∧ min t (M - t) ≤ h := by
  intro A B M t
  by_cases hh0 : h = 0
  · subst hh0
    have hA' : qNorm t0 d0 a b ≠ 0 := by
      simpa [A, adaptedNorm] using hA
    have hB' : qNorm t0 d0 c d ≠ 0 := by
      simpa [B, adaptedNorm] using hB
    have hg := local_gcd_identity_val t0 d0 a b c d p hp hab hcd hA' hB'
    have hg1 : natVal p (Int.gcd (compX d0 a b c d) (compY t0 a b c d)) =
        EVal.minNat (intVal p (qNorm t0 d0 a b)) (eVal p (compY t0 a b c d)) := hg.1
    have hg2 : natVal p (Int.gcd (compX d0 a b c d) (compY t0 a b c d)) =
        EVal.minNat (intVal p (qNorm t0 d0 c d)) (eVal p (compY t0 a b c d)) := hg.2
    have hX_eq : adaptedX p 0 d0 a b c d = compX d0 a b c d := by
      simp [adaptedX, compX]
    have hY_eq : adaptedY p 0 t0 a b c d = compY t0 a b c d := by
      simp [adaptedY, compY]
    have hA_eq : A = qNorm t0 d0 a b := by
      simp [A, adaptedNorm, qNorm]
    have hB_eq : B = qNorm t0 d0 c d := by
      simp [B, adaptedNorm, qNorm]
    have ht_le_A : t ≤ intVal p (qNorm t0 d0 a b) := by
      dsimp only [t]; rw [hX_eq, hY_eq, hg1]
      cases hy0 : eVal p (compY t0 a b c d) with
      | infty => exact Nat.le_refl _
      | fin vy => exact Nat.min_le_left _ _
    have ht_le_B : t ≤ intVal p (qNorm t0 d0 c d) := by
      dsimp only [t]; rw [hX_eq, hY_eq, hg2]
      cases hy0 : eVal p (compY t0 a b c d) with
      | infty => exact Nat.le_refl _
      | fin vy => exact Nat.min_le_left _ _
    have ht_le_M : t ≤ M := by
      dsimp only [M]; rw [hA_eq, hB_eq]
      exact Nat.le_min.mpr ⟨ht_le_A, ht_le_B⟩
    have hbound : min t (M - t) ≤ 0 := by
      by_cases hdisc : (p : Int) ∣ disc t0 d0
      · have ha0_le1 : intVal p (qNorm t0 d0 a b) ≤ 1 := by
          apply Classical.byContradiction
          intro hgt
          have hsq : (p : Int) ^ 2 ∣ qNorm t0 d0 a b :=
            (int_pow_dvd_iff_le_intVal hp.two_le hA').mpr (by omega)
          exact not_sq_dvd_norm_of_locallyMaximal hp hmax hab hdisc hsq
        have hM_le1 : M ≤ 1 := by
          dsimp only [M]; rw [hA_eq]; exact Nat.le_trans (Nat.min_le_left _ _) ha0_le1
        omega
      · by_cases hy : (p : Int) ∣ compY t0 a b c d
        · let M0 := min (intVal p (qNorm t0 d0 a b)) (intVal p (qNorm t0 d0 c d))
          have hAM : (p : Int) ^ M0 ∣ qNorm t0 d0 a b :=
            (int_pow_dvd_iff_le_intVal hp.two_le hA').mpr (Nat.min_le_left _ _)
          have hBM : (p : Int) ^ M0 ∣ qNorm t0 d0 c d :=
            (int_pow_dvd_iff_le_intVal hp.two_le hB').mpr (Nat.min_le_right _ _)
          have hyM : (p : Int) ^ M0 ∣ compY t0 a b c d :=
            local_y_saturation_local t0 d0 a b c d p M0 hp hab hcd hdisc hAM hBM hy
          have hge : EVal.le (.fin M0) (eVal p (compY t0 a b c d)) :=
            (eVal_ge_fin_iff_pow_dvd hp.two_le).mpr hyM
          have hminNat : ∀ v : Nat, v ≤ M0 → EVal.minNat v (eVal p (compY t0 a b c d)) = v := by
            intro v hv
            cases hy0 : eVal p (compY t0 a b c d) with
            | infty => rfl
            | fin vy =>
                rw [hy0, EVal.le_fin_fin] at hge
                rw [EVal.minNat_fin]
                exact Nat.min_eq_left (Nat.le_trans hv hge)
          have hM_eq : M = M0 := by dsimp only [M, M0]; rw [hA_eq, hB_eq]
          have ht_eq_M : t = M := by
            dsimp only [t]; rw [hX_eq, hY_eq]
            by_cases hle : intVal p (qNorm t0 d0 a b) ≤ intVal p (qNorm t0 d0 c d)
            · have hM0_eq : M0 = intVal p (qNorm t0 d0 a b) := Nat.min_eq_left hle
              rw [hg1, hminNat (intVal p (qNorm t0 d0 a b)) (by omega), hM_eq, hM0_eq]
            · have hM0_eq : M0 = intVal p (qNorm t0 d0 c d) := Nat.min_eq_right (Nat.le_of_not_ge hle)
              rw [hg2, hminNat (intVal p (qNorm t0 d0 c d)) (by omega), hM_eq, hM0_eq]
          rw [ht_eq_M]; simp
        · have hy0 : eVal p (compY t0 a b c d) = .fin 0 := (eVal_eq_fin_zero_iff hp.two_le).mpr hy
          have ht0 : t = 0 := by
            dsimp only [t]; rw [hX_eq, hY_eq, hg1, hy0, EVal.minNat_fin]; exact Nat.min_zero _
          rw [ht0]; simp
    exact ⟨ht_le_M, hbound⟩
  · have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
    have hc0 := C0_exhaustive p h t0 d0 a b c d hp hh hmax hab hcd hA hB
    rcases hc0 with ⟨ht0, hM0⟩ | ⟨_, ht_eq, hM_eq⟩ | ⟨_, hlt, hM_eq, hlow, hhigh⟩ | ⟨_, _, ht_le, hgap⟩
    · dsimp only [t, M, A, B]; rw [ht0, hM0]; omega
    · have hda : depth p h a ≤ h := depth_le_h p h a
      have hdc : depth p h c ≤ h := depth_le_h p h c
      have ht_le_h : t ≤ h := by
        dsimp only [t]; rw [ht_eq]; exact Nat.le_trans (Nat.min_le_left _ _) hda
      have ht_le_M : t ≤ M := by
        dsimp only [t, M, A, B]; rw [ht_eq, hM_eq]; omega
      have hmin_le : min t (M - t) ≤ h := Nat.le_trans (Nat.min_le_left _ _) ht_le_h
      exact ⟨ht_le_M, hmin_le⟩
    · have ht_le_M : t ≤ M := by dsimp only [M, A, B]; rw [hM_eq]; exact hhigh
      have hmin_le : min t (M - t) ≤ h := by
        have hgap : M - t ≤ depth p h a := by dsimp only [M, A, B]; rw [hM_eq]; omega
        exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_lt (Nat.lt_of_le_of_lt hgap hlt))
      exact ⟨ht_le_M, hmin_le⟩
    · refine ⟨ht_le, ?_⟩
      rcases hgap with hR | hL
      · exact Nat.le_trans (Nat.min_le_right _ _) hR
      · exact Nat.le_trans (Nat.min_le_left _ _) hL

/-! ### Universal symbolic sharpness constructions -/

private theorem gaussianPow_add (α : QPair) (m n : Nat) :
    gaussianPow α (m + n) = (gaussianPow α m).mul 0 1 (gaussianPow α n) := by
  induction m with
  | zero =>
      simp only [Nat.zero_add, gaussianPow, QPair.one_mul]
  | succ m ih =>
      rw [Nat.succ_add, gaussianPow, ih, gaussianPow, QPair.mul_assoc]

/-- **C1 Sharpness Family (Split `p = 5` in `Z[5^h i]`, Left Endpoint `t = h`)**:
For every `h ≥ 1` and `L ≥ 1`, let `z = (2 + i)^L` and `α = (5^h * z.a, z.b)`.
Then `α` is primitive, `adaptedNorm 5 h 0 1 α.a α.b = 5^(2*h + L)`, and composing
`α` with `α` gives `M = 2*h + L`, `t = h`, and `min t (M - t) = h`. -/
theorem C1_sharpness_split_five_family (h L : Nat) (hh : 1 ≤ h) (hL : 1 ≤ L) :
    let z := gaussianPow ⟨2, 1⟩ L
    let α : QPair := ⟨(5 : Int) ^ h * z.a, z.b⟩
    let A := adaptedNorm 5 h 0 1 α.a α.b
    let X := adaptedX 5 h 1 α.a α.b α.a α.b
    let Y := adaptedY 5 h 0 α.a α.b α.a α.b
    α.Primitive ∧
    A = (5 : Int) ^ (2 * h + L) ∧
    intVal 5 A = 2 * h + L ∧
    natVal 5 (Int.gcd X Y) = h ∧
    min (natVal 5 (Int.gcd X Y)) (intVal 5 A - natVal 5 (Int.gcd X Y)) = h := by
  intro z α A X Y
  have h5_ne : (5 : Int) ≠ 0 := by decide
  have hz_prim : z.Primitive := gaussianPow_two_plus_i_primitive L
  have hz_norm : z.norm 0 1 = 5 ^ L := by
    dsimp only [z]
    rw [gaussianPow_norm]
    have h21 : (⟨2, 1⟩ : QPair).norm 0 1 = 5 := by simp [QPair.norm, qNorm]
    rw [h21]
  have h5_norm : (5 : Int) ∣ z.norm 0 1 := by
    rw [hz_norm]
    have hdvd : ((5 ^ 1 : Nat) : Int) ∣ ((5 ^ L : Nat) : Int) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 5 hL)
    simpa using hdvd
  have hz_lprim : ¬ 5 ∣ Int.gcd z.a z.b := by
    change ¬ 5 ∣ z.content
    rw [hz_prim]; decide
  have h5_not_zb : ¬ (5 : Int) ∣ z.b :=
    not_dvd_snd_of_locallyPrimitive_of_dvd_norm isPrime_five hz_lprim h5_norm
  have hα_prim : α.Primitive := by
    change α.content = 1
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    apply Classical.byContradiction
    intro hnot
    have hne1 : α.content ≠ 1 := fun h1 => hnot (by rw [h1]; exact Nat.dvd_refl 1)
    have hzb_ne : z.b ≠ 0 := fun h0 => h5_not_zb (by rw [h0]; exact Int.dvd_zero _)
    have hcont_ne : α.content ≠ 0 := by
      intro h0
      have hα0 := (QPair.content_eq_zero_iff α).mp h0
      have hzb0 : z.b = 0 := by
        have := congrArg QPair.b hα0; simpa [α, QPair.zero] using this
      exact hzb_ne hzb0
    rcases exists_prime_dvd hcont_ne hne1 with ⟨q, hqp, hqg⟩
    have hqa : (q : Int) ∣ (5 : Int) ^ h * z.a :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hqg) (Int.gcd_dvd_left _ _)
    have hqb : (q : Int) ∣ z.b :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hqg) (Int.gcd_dvd_right _ _)
    rcases hqp.dvd_mul_int hqa with hq5p | hqza
    · have hq5 : q = 5 := hqp.eq_of_dvd isPrime_five (Int.ofNat_dvd.mp (hqp.dvd_pow_int hq5p))
      subst hq5
      exact h5_not_zb hqb
    · have hq_gcd : q ∣ z.content := by
        change q ∣ Int.gcd z.a z.b
        exact Int.dvd_gcd hqza hqb
      rw [hz_prim] at hq_gcd
      exact hqp.ne_one (Nat.dvd_one.mp hq_gcd)
  have hA_eq : A = (5 : Int) ^ (2 * h + L) := by
    dsimp only [A, adaptedNorm, qNorm, α]
    have hnorm_ab : z.a ^ 2 + z.b ^ 2 = (5 : Int) ^ L := by
      simpa [QPair.norm, qNorm] using hz_norm
    have hpow2h : ((5 : Int) ^ h * z.a) ^ 2 + ((5 : Int) ^ h * 0) * ((5 : Int) ^ h * z.a) * z.b +
        ((5 : Int) ^ (2 * h) * 1) * z.b ^ 2 = (5 : Int) ^ (2 * h) * (z.a ^ 2 + z.b ^ 2) := by
      have hp2 : ((5 : Int) ^ h) ^ 2 = (5 : Int) ^ (2 * h) := by
        rw [← Int.pow_mul, Nat.mul_comm h 2]
      calc ((5 : Int) ^ h * z.a) ^ 2 + ((5 : Int) ^ h * 0) * ((5 : Int) ^ h * z.a) * z.b +
            ((5 : Int) ^ (2 * h) * 1) * z.b ^ 2
          = ((5 : Int) ^ h) ^ 2 * z.a ^ 2 + (5 : Int) ^ (2 * h) * z.b ^ 2 := by grind
        _ = (5 : Int) ^ (2 * h) * (z.a ^ 2 + z.b ^ 2) := by rw [hp2]; grind
    change ((5 : Int) ^ h * z.a) ^ 2 + ((5 : Int) ^ h * 0) * ((5 : Int) ^ h * z.a) * z.b +
        ((5 : Int) ^ (2 * h) * 1) * z.b ^ 2 = (5 : Int) ^ (2 * h + L)
    rw [hpow2h, hnorm_ab, Int.pow_add]
  have hvA : intVal 5 A = 2 * h + L := by
    rw [hA_eq]
    simp only [intVal, Int.natAbs_pow]
    exact natVal_prime_pow isPrime_five
  let z2 := gaussianPow ⟨2, 1⟩ (2 * L)
  have hz2_eq : z2 = z.mul 0 1 z := by
    dsimp only [z2, z]
    rw [show 2 * L = L + L by omega]
    exact gaussianPow_add ⟨2, 1⟩ L L
  have hz2_prim : z2.Primitive := gaussianPow_two_plus_i_primitive (2 * L)
  have hz2_norm : z2.norm 0 1 = 5 ^ (2 * L) := by
    dsimp only [z2]
    rw [gaussianPow_norm]
    have h21 : (⟨2, 1⟩ : QPair).norm 0 1 = 5 := by simp [QPair.norm, qNorm]
    rw [h21]
  have h5_z2_norm : (5 : Int) ∣ z2.norm 0 1 := by
    rw [hz2_norm]
    have hdvd : ((5 ^ 1 : Nat) : Int) ∣ ((5 ^ (2 * L) : Nat) : Int) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 5 (by omega))
    simpa using hdvd
  have hz2_lprim : ¬ 5 ∣ Int.gcd z2.a z2.b := by
    change ¬ 5 ∣ z2.content
    rw [hz2_prim]; decide
  have h5_not_z2b : ¬ (5 : Int) ∣ z2.b :=
    not_dvd_snd_of_locallyPrimitive_of_dvd_norm isPrime_five hz2_lprim h5_z2_norm
  have hX_eq : X = (5 : Int) ^ (2 * h) * z2.a := by
    have hz2a : z2.a = z.a * z.a - z.b * z.b := by
      have := congrArg QPair.a hz2_eq
      simpa [QPair.mul, compX] using this
    dsimp only [X, adaptedX, compX, α]
    rw [hz2a]
    have hp2 : (5 : Int) ^ h * (5 : Int) ^ h = (5 : Int) ^ (2 * h) := by
      rw [← Int.pow_add, show h + h = 2 * h by omega]
    calc ((5 : Int) ^ h * z.a) * ((5 : Int) ^ h * z.a) - (5 : Int) ^ (2 * h) * 1 * z.b * z.b
        = ((5 : Int) ^ h * (5 : Int) ^ h) * (z.a * z.a) - (5 : Int) ^ (2 * h) * (z.b * z.b) := by grind
      _ = (5 : Int) ^ (2 * h) * (z.a * z.a - z.b * z.b) := by rw [hp2]; grind
  have hY_eq : Y = (5 : Int) ^ h * z2.b := by
    have hz2b : z2.b = z.a * z.b + z.b * z.a := by
      have := congrArg QPair.b hz2_eq
      simpa [QPair.mul, compY] using this
    dsimp only [Y, adaptedY, compY, α]
    rw [hz2b]; grind
  have hY_ne : Y ≠ 0 := by
    intro h0; rw [h0] at hY_eq
    rcases Int.mul_eq_zero.mp hY_eq.symm with hp0 | hb0
    · exact int_pow_ne_zero h h5_ne hp0
    · exact h5_not_z2b (by rw [hb0]; exact Int.dvd_zero _)
  have hg_ne : Int.gcd X Y ≠ 0 := by
    intro h0; exact hY_ne (Int.gcd_eq_zero_iff.mp h0).2
  have h5h_dvd_X : (5 : Int) ^ h ∣ X := by
    rw [hX_eq]
    have hpow : (5 : Int) ^ (2 * h) = (5 : Int) ^ h * (5 : Int) ^ h := by
      rw [← Int.pow_add, show h + h = 2 * h by omega]
    rw [hpow]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_right _ _)
  have h5h_dvd_Y : (5 : Int) ^ h ∣ Y := by
    rw [hY_eq]; exact Int.dvd_mul_right _ _
  have ht_ge : h ≤ natVal 5 (Int.gcd X Y) := by
    rw [← pow_dvd_iff_le_natVal isPrime_five.two_le hg_ne]
    exact Int.dvd_gcd h5h_dvd_X h5h_dvd_Y
  have ht_not_ge : ¬ h + 1 ≤ natVal 5 (Int.gcd X Y) := by
    intro hle
    have hdvd : 5 ^ (h + 1) ∣ Int.gcd X Y := (pow_dvd_iff_le_natVal isPrime_five.two_le hg_ne).mpr hle
    have h5h1_Y : (5 : Int) ^ (h + 1) ∣ Y := by
      have hdvd' : ((5 ^ (h + 1) : Nat) : Int) ∣ (Int.gcd X Y : Int) := Int.ofNat_dvd.mpr hdvd
      exact Int.dvd_trans (by simpa using hdvd') (Int.gcd_dvd_right X Y)
    rw [hY_eq, Int.pow_succ] at h5h1_Y
    have hdvd_b : (5 : Int) ∣ z2.b := Int.dvd_of_mul_dvd_mul_left (int_pow_ne_zero h h5_ne) h5h1_Y
    exact h5_not_z2b hdvd_b
  have ht_eq : natVal 5 (Int.gcd X Y) = h := by omega
  have hmin_eq : min (natVal 5 (Int.gcd X Y)) (intVal 5 A - natVal 5 (Int.gcd X Y)) = h := by
    rw [ht_eq, hvA]
    exact Nat.min_eq_left (by omega)
  exact ⟨hα_prim, hA_eq, hvA, ht_eq, hmin_eq⟩

/-- **C1 Sharpness Family (Split `p = 5` in `Z[5^h i]`, Right Endpoint `t = M - h`)**:
For every `h ≥ 1` and `L ≥ 1`, let `z1 = (2 + i)^L`, `z2 = (2 + i)^(L + 1)`,
`α = (5^h * z1.a, z1.b)`, and `β = (5^h * z2.a, -z2.b)`.
Then `α, β` are primitive, `M = 2*h + L`, `t = h + L = M - h`, and `min t (M - t) = h`. -/
theorem C1_sharpness_split_five_right_endpoint (h L : Nat) (hh : 1 ≤ h) (hL : 1 ≤ L) :
    let z1 := gaussianPow ⟨2, 1⟩ L
    let z2 := gaussianPow ⟨2, 1⟩ (L + 1)
    let α : QPair := ⟨(5 : Int) ^ h * z1.a, z1.b⟩
    let β : QPair := ⟨(5 : Int) ^ h * z2.a, -z2.b⟩
    let A := adaptedNorm 5 h 0 1 α.a α.b
    let B := adaptedNorm 5 h 0 1 β.a β.b
    let X := adaptedX 5 h 1 α.a α.b β.a β.b
    let Y := adaptedY 5 h 0 α.a α.b β.a β.b
    α.Primitive ∧ β.Primitive ∧
    intVal 5 A = 2 * h + L ∧ intVal 5 B = 2 * h + L + 1 ∧
    min (intVal 5 A) (intVal 5 B) = 2 * h + L ∧
    natVal 5 (Int.gcd X Y) = h + L ∧
    min (natVal 5 (Int.gcd X Y)) (min (intVal 5 A) (intVal 5 B) - natVal 5 (Int.gcd X Y)) = h := by
  intro z1 z2 α β A B X Y
  have hleft := C1_sharpness_split_five_family h L hh hL
  have hleft2 := C1_sharpness_split_five_family h (L + 1) hh (by omega)
  have hα_prim : α.Primitive := hleft.1
  have hβ_prim : β.Primitive := by
    have hconj : β = (⟨(5 : Int) ^ h * z2.a, z2.b⟩ : QPair).conj 0 := by
      simp [β, QPair.conj]
    change β.content = 1
    rw [hconj, QPair.content_conj]
    exact hleft2.1
  have hvA : intVal 5 A = 2 * h + L := hleft.2.2.1
  have hB_eqA : B = adaptedNorm 5 h 0 1 ((5 : Int) ^ h * z2.a) z2.b := by
    simp only [B, β, adaptedNorm, qNorm]; grind
  have hvB : intVal 5 B = 2 * h + (L + 1) := by
    rw [hB_eqA]; exact hleft2.2.2.1
  have hvB' : intVal 5 B = 2 * h + L + 1 := by rw [hvB]; omega
  have hM : min (intVal 5 A) (intVal 5 B) = 2 * h + L := by
    rw [hvA, hvB']
    exact Nat.min_eq_left (by omega)
  have hz1_norm : z1.norm 0 1 = 5 ^ L := by
    dsimp only [z1]
    rw [gaussianPow_norm]
    have h21 : (⟨2, 1⟩ : QPair).norm 0 1 = 5 := by simp [QPair.norm, qNorm]
    rw [h21]
  have hz2_step : z2 = (⟨2, 1⟩ : QPair).mul 0 1 z1 := by
    dsimp only [z2, z1]
    rw [Nat.add_comm L 1, gaussianPow_add ⟨2, 1⟩ 1 L]
    rfl
  have hz2a : z2.a = 2 * z1.a - z1.b := by
    have := congrArg QPair.a hz2_step
    simpa [QPair.mul, compX] using this
  have hz2b : z2.b = 2 * z1.b + z1.a := by
    have := congrArg QPair.b hz2_step
    simpa [QPair.mul, compY] using this
  have hz1_sq : z1.a ^ 2 + z1.b ^ 2 = (5 : Int) ^ L := by
    simpa [QPair.norm, qNorm] using hz1_norm
  have hX_eq : X = (5 : Int) ^ (2 * h + L) * 2 := by
    dsimp only [X, adaptedX, compX, α, β]
    rw [hz2a, hz2b]
    have hp2 : (5 : Int) ^ h * (5 : Int) ^ h = (5 : Int) ^ (2 * h) := by
      rw [← Int.pow_add, show h + h = 2 * h by omega]
    calc ((5 : Int) ^ h * z1.a) * ((5 : Int) ^ h * (2 * z1.a - z1.b)) -
          (5 : Int) ^ (2 * h) * 1 * z1.b * -(2 * z1.b + z1.a)
        = (5 : Int) ^ h * (5 : Int) ^ h * (2 * z1.a ^ 2 - z1.a * z1.b) +
          (5 : Int) ^ (2 * h) * (2 * z1.b ^ 2 + z1.a * z1.b) := by grind
      _ = (5 : Int) ^ (2 * h) * (2 * (z1.a ^ 2 + z1.b ^ 2)) := by rw [hp2]; grind
      _ = (5 : Int) ^ (2 * h) * (2 * (5 : Int) ^ L) := by rw [hz1_sq]
      _ = (5 : Int) ^ (2 * h + L) * 2 := by rw [Int.pow_add]; grind
  have hY_eq : Y = - (5 : Int) ^ (h + L) := by
    dsimp only [Y, adaptedY, compY, α, β]
    rw [hz2a, hz2b]
    calc ((5 : Int) ^ h * z1.a) * -(2 * z1.b + z1.a) +
          z1.b * ((5 : Int) ^ h * (2 * z1.a - z1.b)) + (5 : Int) ^ h * 0 * z1.b * -(2 * z1.b + z1.a)
        = - (5 : Int) ^ h * (z1.a ^ 2 + z1.b ^ 2) := by grind
      _ = - (5 : Int) ^ h * (5 : Int) ^ L := by rw [hz1_sq]
      _ = - (5 : Int) ^ (h + L) := by rw [Int.pow_add]; grind
  have hvX : intVal 5 X = 2 * h + L := by
    rw [hX_eq, intVal_mul isPrime_five (int_pow_ne_zero _ (by decide)) (by decide)]
    have h1 : intVal 5 ((5 : Int) ^ (2 * h + L)) = 2 * h + L := by
      simp only [intVal, Int.natAbs_pow]; exact natVal_prime_pow isPrime_five
    have h2 : intVal 5 2 = 0 := (intVal_eq_zero_iff isPrime_five.two_le (by decide)).mpr (by decide)
    rw [h1, h2, Nat.add_zero]
  have hvY : intVal 5 Y = h + L := by
    rw [hY_eq, intVal_neg]
    simp only [intVal, Int.natAbs_pow]; exact natVal_prime_pow isPrime_five
  have hX_ne : X ≠ 0 := by rw [hX_eq]; exact Int.mul_ne_zero (int_pow_ne_zero _ (by decide)) (by decide)
  have hY_ne : Y ≠ 0 := by rw [hY_eq]; exact Int.neg_ne_zero.mpr (int_pow_ne_zero _ (by decide))
  have ht_eq : natVal 5 (Int.gcd X Y) = h + L := by
    have hg := intVal_gcd isPrime_five.two_le hX_ne hY_ne
    change natVal 5 (Int.gcd X Y) = min (intVal 5 X) (intVal 5 Y) at hg
    rw [hg, hvX, hvY]
    exact Nat.min_eq_right (by omega)
  have hmin_eq : min (natVal 5 (Int.gcd X Y)) (min (intVal 5 A) (intVal 5 B) - natVal 5 (Int.gcd X Y)) = h := by
    rw [ht_eq, hM]
    rw [Nat.min_eq_right (by omega)]; omega
  exact ⟨hα_prim, hβ_prim, hvA, hvB', hM, ht_eq, hmin_eq⟩

/-- **C1 Sharpness Family for `k`-th Power Norms (all `h ≥ 1, k ≥ 2`)**:
In `Z[5^h i]`, `A = B = (5^m)^k` is achieved for every `h ≥ 1` and `k ≥ 2` with `t = h` and
`min t (M - t) = h`; at `h = 1`, `gcd X Y` is NOT a `k`-th power (**F0**). -/
theorem C1_sharpness_kth_power_family (h k : Nat) (hh : 1 ≤ h) (hk : 2 ≤ k) :
    let L := k - (2 * h) % k
    let m := 2 * h / k + 1
    let z := gaussianPow ⟨2, 1⟩ L
    let α : QPair := ⟨(5 : Int) ^ h * z.a, z.b⟩
    let A := adaptedNorm 5 h 0 1 α.a α.b
    let X := adaptedX 5 h 1 α.a α.b α.a α.b
    let Y := adaptedY 5 h 0 α.a α.b α.a α.b
    α.Primitive ∧
    A = ((5 : Int) ^ m) ^ k ∧
    natVal 5 (Int.gcd X Y) = h ∧
    min (natVal 5 (Int.gcd X Y)) (intVal 5 A - natVal 5 (Int.gcd X Y)) = h ∧
    (h = 1 → ¬ ∃ w : Nat, w ^ k = Int.gcd X Y) := by
  intro L m z α A X Y
  have hmod : (2 * h) % k < k := Nat.mod_lt _ (by omega)
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have hL_sum : 2 * h + L = m * k := by
    have hdiv : 2 * h = k * (2 * h / k) + (2 * h) % k := by
      have := Nat.div_add_mod (2 * h) k; omega
    have hmk : m * k = k * (2 * h / k) + k := by
      dsimp only [m]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * h / k) k]
    dsimp only [L]; omega
  have hsh := C1_sharpness_split_five_family h L hh hL
  refine ⟨hsh.1, ?_, hsh.2.2.2.1, hsh.2.2.2.2, ?_⟩
  · have hA_sh : A = (5 : Int) ^ (2 * h + L) := hsh.2.1
    rw [hA_sh, hL_sum, ← Int.pow_mul]
  · intro hh1 ⟨w, hw⟩
    subst hh1
    have hgcd_pos : Int.gcd X Y ≠ 0 := by
      intro h0
      have hv := hsh.2.2.2.1
      change natVal 5 (Int.gcd X Y) = 1 at hv
      rw [h0, natVal_zero] at hv; omega
    have hw_pos : w ≠ 0 := by
      intro hw0; subst hw0
      rw [Nat.zero_pow (by omega)] at hw
      exact hgcd_pos hw.symm
    have hval := congrArg (natVal 5) hw
    rw [natVal_pow isPrime_five hw_pos] at hval
    have hv1 : natVal 5 (Int.gcd X Y) = 1 := hsh.2.2.2.1
    rw [hv1] at hval
    have hmul1 : k * natVal 5 w = 1 := hval
    have : k ≤ 1 := by
      cases hwv : natVal 5 w with
      | zero => rw [hwv, Nat.mul_zero] at hmul1; omega
      | succ u =>
          rw [hwv] at hmul1
          have : k * (u + 1) ≥ k := Nat.le_mul_of_pos_right k (Nat.succ_pos u)
          omega
    omega

/-- **C1 Sharpness at Inert Prime `p = 2` (`t0 = 1, d0 = 1`, Eisenstein conductor)**:
For all `h ≥ 1`, `LocallyMaximalAt 1 1 2` holds, `α = β = (0, 1)` are primitive,
`M = 2*h`, `t = h`, and `min t (M - t) = h`. -/
theorem C1_sharpness_inert_two (h : Nat) (hh : 1 ≤ h) :
    let α : QPair := ⟨0, 1⟩
    let A := adaptedNorm 2 h 1 1 α.a α.b
    let X := adaptedX 2 h 1 α.a α.b α.a α.b
    let Y := adaptedY 2 h 1 α.a α.b α.a α.b
    LocallyMaximalAt 1 1 2 ∧
    α.Primitive ∧
    A = (2 : Int) ^ (2 * h) ∧
    intVal 2 A = 2 * h ∧
    natVal 2 (Int.gcd X Y) = h ∧
    min (natVal 2 (Int.gcd X Y)) (intVal 2 A - natVal 2 (Int.gcd X Y)) = h := by
  intro α A X Y
  have hmax : LocallyMaximalAt 1 1 2 := by
    apply locallyMaximalAt_of_not_dvd_disc isPrime_two
    simp [disc]
  have hprim : α.Primitive := by simp [QPair.Primitive, QPair.content, α]
  have hA : A = (2 : Int) ^ (2 * h) := by
    simp [A, α, adaptedNorm, qNorm]
  have hvA : intVal 2 A = 2 * h := by
    rw [hA]; simp only [intVal, Int.natAbs_pow]; exact natVal_prime_pow isPrime_two
  have hX : X = - (2 : Int) ^ (2 * h) := by
    simp [X, α, adaptedX, compX]
  have hY : Y = (2 : Int) ^ h := by
    simp [Y, α, adaptedY, compY]
  have ht : natVal 2 (Int.gcd X Y) = h := by
    have hneX : X ≠ 0 := by rw [hX]; exact Int.neg_ne_zero.mpr (int_pow_ne_zero _ (by decide))
    have hneY : Y ≠ 0 := by rw [hY]; exact int_pow_ne_zero _ (by decide)
    have hg := intVal_gcd isPrime_two.two_le hneX hneY
    change natVal 2 (Int.gcd X Y) = min (intVal 2 X) (intVal 2 Y) at hg
    have hvX : intVal 2 X = 2 * h := by
      rw [hX, intVal_neg]; simp only [intVal, Int.natAbs_pow]; exact natVal_prime_pow isPrime_two
    have hvY : intVal 2 Y = h := by
      rw [hY]; simp only [intVal, Int.natAbs_pow]; exact natVal_prime_pow isPrime_two
    rw [hg, hvX, hvY]
    exact Nat.min_eq_right (by omega)
  have hmin : min (natVal 2 (Int.gcd X Y)) (intVal 2 A - natVal 2 (Int.gcd X Y)) = h := by
    rw [ht, hvA]
    exact Nat.min_eq_left (by omega)
  exact ⟨hmax, hprim, hA, hvA, ht, hmin⟩

/-- **C1 Sharpness at Unramified Primes (`p ∤ Δ0`, `p ∤ t0`, `p ∤ d0`)**:
For all `h ≥ 1`, `α = β = (0, 1)` gives `M = 2*h`, `t = h`, and `min t (M - t) = h`. -/
theorem C1_sharpness_inert_general (p h : Nat) (t0 d0 : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (ht0 : ¬ (p : Int) ∣ t0) (hd0 : ¬ (p : Int) ∣ d0) (hdisc : ¬ (p : Int) ∣ disc t0 d0) :
    let α : QPair := ⟨0, 1⟩
    let A := adaptedNorm p h t0 d0 α.a α.b
    let X := adaptedX p h d0 α.a α.b α.a α.b
    let Y := adaptedY p h t0 α.a α.b α.a α.b
    LocallyMaximalAt t0 d0 p ∧
    α.Primitive ∧
    intVal p A = 2 * h ∧
    natVal p (Int.gcd X Y) = h ∧
    min (natVal p (Int.gcd X Y)) (intVal p A - natVal p (Int.gcd X Y)) = h := by
  intro α A X Y
  have hmax : LocallyMaximalAt t0 d0 p := locallyMaximalAt_of_not_dvd_disc hp hdisc
  have hprim : α.Primitive := by simp [QPair.Primitive, QPair.content, α]
  have hp_ne : (p : Int) ≠ 0 := by have := hp.ne_zero; omega
  have ht0_ne : t0 ≠ 0 := fun h0 => ht0 (by rw [h0]; exact Int.dvd_zero _)
  have hd0_ne : d0 ≠ 0 := fun h0 => hd0 (by rw [h0]; exact Int.dvd_zero _)
  have hA : A = (p : Int) ^ (2 * h) * d0 := by
    simp [A, α, adaptedNorm, qNorm]
  have hX : X = - ((p : Int) ^ (2 * h) * d0) := by
    simp [X, α, adaptedX, compX]
  have hY : Y = (p : Int) ^ h * t0 := by
    simp [Y, α, adaptedY, compY]
  have hvA : intVal p A = 2 * h := by
    rw [hA, intVal_mul hp (int_pow_ne_zero _ hp_ne) hd0_ne]
    have h1 : intVal p ((p : Int) ^ (2 * h)) = 2 * h := by
      simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    have h2 : intVal p d0 = 0 := (intVal_eq_zero_iff hp.two_le hd0_ne).mpr hd0
    rw [h1, h2, Nat.add_zero]
  have hvX : intVal p X = 2 * h := by
    rw [hX, intVal_neg, ← hA]; exact hvA
  have hvY : intVal p Y = h := by
    rw [hY, intVal_mul hp (int_pow_ne_zero _ hp_ne) ht0_ne]
    have h1 : intVal p ((p : Int) ^ h) = h := by
      simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    have h2 : intVal p t0 = 0 := (intVal_eq_zero_iff hp.two_le ht0_ne).mpr ht0
    rw [h1, h2, Nat.add_zero]
  have hneX : X ≠ 0 := by
    rw [hX]; exact Int.neg_ne_zero.mpr (Int.mul_ne_zero (int_pow_ne_zero _ hp_ne) hd0_ne)
  have hneY : Y ≠ 0 := by
    rw [hY]; exact Int.mul_ne_zero (int_pow_ne_zero _ hp_ne) ht0_ne
  have ht : natVal p (Int.gcd X Y) = h := by
    have hg := intVal_gcd hp.two_le hneX hneY
    change natVal p (Int.gcd X Y) = min (intVal p X) (intVal p Y) at hg
    rw [hg, hvX, hvY]
    exact Nat.min_eq_right (by omega)
  have hmin : min (natVal p (Int.gcd X Y)) (intVal p A - natVal p (Int.gcd X Y)) = h := by
    rw [ht, hvA]
    exact Nat.min_eq_left (by omega)
  exact ⟨hmax, hprim, hvA, ht, hmin⟩

/-- Concrete inert prime `p = 3` sharpness (`t0 = 1, d0 = 2`, `disc = -7`). -/
theorem C1_sharpness_inert_three (h : Nat) (hh : 1 ≤ h) :
    let α : QPair := ⟨0, 1⟩
    let A := adaptedNorm 3 h 1 2 α.a α.b
    let X := adaptedX 3 h 2 α.a α.b α.a α.b
    let Y := adaptedY 3 h 1 α.a α.b α.a α.b
    LocallyMaximalAt 1 2 3 ∧
    intVal 3 A = 2 * h ∧
    natVal 3 (Int.gcd X Y) = h ∧
    min (natVal 3 (Int.gcd X Y)) (intVal 3 A - natVal 3 (Int.gcd X Y)) = h := by
  have hres := C1_sharpness_inert_general 3 h 1 2 isPrime_three hh
    (by decide) (by decide) (by simp [disc])
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- **C1 Sharpness at Ramified Primes (All `p`, Including Wild `p = 2`, All `h ≥ 1`)**:
With `t0 = 0, d0 = p`, `LocallyMaximalAt 0 p p` holds universally; choosing
`α = (0, 1)` and `β = (p^h, 1)` gives `A = p^(2h+1)`, `B = p^(2h)*(1 + p)`,
`M = 2*h`, `t = h`, and `min t (M - t) = h`. -/
theorem C1_sharpness_ramified_all_primes (p h : Nat) (hp : IsPrime p) (hh : 1 ≤ h) :
    let α : QPair := ⟨0, 1⟩
    let β : QPair := ⟨(p : Int) ^ h, 1⟩
    let A := adaptedNorm p h 0 (p : Int) α.a α.b
    let B := adaptedNorm p h 0 (p : Int) β.a β.b
    let X := adaptedX p h (p : Int) α.a α.b β.a β.b
    let Y := adaptedY p h 0 α.a α.b β.a β.b
    LocallyMaximalAt 0 (p : Int) p ∧
    α.Primitive ∧ β.Primitive ∧
    intVal p A = 2 * h + 1 ∧ intVal p B = 2 * h ∧
    min (intVal p A) (intVal p B) = 2 * h ∧
    natVal p (Int.gcd X Y) = h ∧
    min (natVal p (Int.gcd X Y)) (min (intVal p A) (intVal p B) - natVal p (Int.gcd X Y)) = h := by
  intro α β A B X Y
  have hp_ne : (p : Int) ≠ 0 := by have := hp.ne_zero; omega
  have hmax : LocallyMaximalAt 0 (p : Int) p := by
    by_cases hp2 : p = 2
    · subst hp2; simp [LocallyMaximalAt, disc]
    · simp only [LocallyMaximalAt, hp2, ite_false]
      intro hsq
      have hdisc_eq : disc 0 (p : Int) = -4 * (p : Int) := by simp [disc]; grind
      rw [hdisc_eq, Int.pow_succ, Int.pow_one] at hsq
      have hdiv : (p : Int) ∣ -4 := Int.dvd_of_mul_dvd_mul_right hp_ne (by simpa [Int.mul_comm] using hsq)
      have h4 : (p : Int) ∣ 2 * 2 := by
        have := Int.dvd_neg.mpr hdiv; simpa using this
      rcases hp.dvd_mul_int h4 with h2 | h2 <;> exact hp.not_dvd_two_of_ne_two hp2 h2
  have hα_prim : α.Primitive := by simp [QPair.Primitive, QPair.content, α]
  have hβ_prim : β.Primitive := by
    change Int.gcd ((p : Int) ^ h) 1 = 1
    exact Int.gcd_one_right _
  have hA_eq : A = (p : Int) ^ (2 * h + 1) := by
    dsimp only [A, α, adaptedNorm, qNorm]
    rw [Int.pow_succ]; grind
  have hB_eq : B = (p : Int) ^ (2 * h) * (1 + (p : Int)) := by
    dsimp only [B, β, adaptedNorm, qNorm]
    have hp2 : ((p : Int) ^ h) ^ 2 = (p : Int) ^ (2 * h) := by
      rw [← Int.pow_mul, Nat.mul_comm h 2]
    calc ((p : Int) ^ h) ^ 2 + (p : Int) ^ h * 0 * (p : Int) ^ h * 1 +
          (p : Int) ^ (2 * h) * (p : Int) * 1 ^ 2
        = (p : Int) ^ (2 * h) + (p : Int) ^ (2 * h) * (p : Int) := by rw [hp2]; grind
      _ = (p : Int) ^ (2 * h) * (1 + (p : Int)) := by grind
  have hvA : intVal p A = 2 * h + 1 := by
    rw [hA_eq]; simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
  have h1p_nd : ¬ (p : Int) ∣ 1 + (p : Int) := by
    intro hdiv
    have h1 : (p : Int) ∣ 1 := by
      have : (1 : Int) = (1 + (p : Int)) - (p : Int) := by omega
      rw [this]; exact Int.dvd_sub hdiv (Int.dvd_refl _)
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp h1
    exact hp.ne_one (Nat.dvd_one.mp hnat)
  have h1p_ne : 1 + (p : Int) ≠ 0 := fun h0 => h1p_nd (by rw [h0]; exact Int.dvd_zero _)
  have hvB : intVal p B = 2 * h := by
    rw [hB_eq, intVal_mul hp (int_pow_ne_zero _ hp_ne) h1p_ne]
    have h1 : intVal p ((p : Int) ^ (2 * h)) = 2 * h := by
      simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    have h2 : intVal p (1 + (p : Int)) = 0 := (intVal_eq_zero_iff hp.two_le h1p_ne).mpr h1p_nd
    rw [h1, h2, Nat.add_zero]
  have hM : min (intVal p A) (intVal p B) = 2 * h := by
    rw [hvA, hvB]
    exact Nat.min_eq_right (by omega)
  have hX_eq : X = - (p : Int) ^ (2 * h + 1) := by
    dsimp only [X, α, β, adaptedX, compX]
    rw [Int.pow_succ]; grind
  have hY_eq : Y = (p : Int) ^ h := by
    dsimp only [Y, α, β, adaptedY, compY]; grind
  have hneX : X ≠ 0 := by rw [hX_eq]; exact Int.neg_ne_zero.mpr (int_pow_ne_zero _ hp_ne)
  have hneY : Y ≠ 0 := by rw [hY_eq]; exact int_pow_ne_zero _ hp_ne
  have ht : natVal p (Int.gcd X Y) = h := by
    have hg := intVal_gcd hp.two_le hneX hneY
    change natVal p (Int.gcd X Y) = min (intVal p X) (intVal p Y) at hg
    have hvX : intVal p X = 2 * h + 1 := by
      rw [hX_eq, intVal_neg]; simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    have hvY : intVal p Y = h := by
      rw [hY_eq]; simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    rw [hg, hvX, hvY]
    exact Nat.min_eq_right (by omega)
  have hmin : min (natVal p (Int.gcd X Y)) (min (intVal p A) (intVal p B) - natVal p (Int.gcd X Y)) = h := by
    rw [ht, hM]
    rw [Nat.min_eq_left (by omega)]
  exact ⟨hmax, hα_prim, hβ_prim, hvA, hvB, hM, ht, hmin⟩

end QuadraticPowerContent
