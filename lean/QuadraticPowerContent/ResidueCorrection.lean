import QuadraticPowerContent.ConductorCoordinates
import QuadraticPowerContent.Composition

/-!
# Exact Ambient-to-Order Conductor Correction and Input Precision Sufficiency (C2, C3-PREC)

Formalizes:
* `conductorDelta`: `δ = max(0, h - v_p(V))`, with `δ = 0` when `V = 0`.
* `C2_exact_correction`: for any nonzero `γ = (xS, yS) ∈ R_p`,
  `v_p(c_{R_p}(γ)) = C - δ` with `δ ≤ h`, `δ ≤ C`, and `S`-primitive normalized part `(U, V)`.
* `C2_basis_invariance`: invariance under `Z_p`-basis changes `(1, τ) ↦ (1, n + ε τ)`.
* `C3_precision_sufficiency` & `C3_finite_product_precision_sufficiency` (`C3-PREC`):
  input congruence mod `p^(C+h) S` preserves `R_p`-membership, nonvanishing, `c_S = C`, and `c_R`.
* `C3_precision_sharpness_failure`: for all `C ≥ 1, h ≥ 1`, `p^(C+h-1) S` fails.
-/

namespace QuadraticPowerContent

/-- Conductor correction `δ = max(0, h - v_p(V))` (`δ = 0` when `V = 0`, i.e. `vV = .infty`). -/
def conductorDelta (h : Nat) (vV : EVal) : Nat :=
  match vV with
  | .infty => 0
  | .fin v => h - v

/-- Integer max-form of `conductorDelta`, proved equal to `(conductorDelta h vV : Int)`. -/
def conductorDeltaInt (h : Nat) (vV : EVal) : Int :=
  match vV with
  | .infty => 0
  | .fin v => max 0 ((h : Int) - (v : Int))

theorem conductorDelta_eq_int (h : Nat) (vV : EVal) :
    (conductorDelta h vV : Int) = conductorDeltaInt h vV := by
  cases vV with
  | infty => rfl
  | fin v =>
      simp only [conductorDelta, conductorDeltaInt]
      omega

theorem conductorDelta_le (h : Nat) (vV : EVal) : conductorDelta h vV ≤ h := by
  cases vV with
  | infty => simp [conductorDelta]
  | fin v => simp [conductorDelta]

/-- **C2 (Exact Ambient-to-Order Correction)**:
For any prime `p`, depth `h : Nat`, and nonzero `γ = (xS, yS)` in `R_p` (`p^h ∣ yS`),
let `C = v_p(gcd(xS, yS))`, `(U, V) = (xS / p^C, yS / p^C)`, `(xR, yR) = (xS, yS / p^h)`,
`cR = v_p(gcd(xR, yR))`, and `δ = conductorDelta h (eVal p V)`.
Then `(U, V)` is `S`-primitive at `p`, `δ ≤ h`, `δ ≤ C`, and `cR = C - δ`. -/
theorem C2_exact_correction (p h : Nat) (xS yS : Int)
    (hp : IsPrime p) (hne : xS ≠ 0 ∨ yS ≠ 0) (hmem : (p : Int) ^ h ∣ yS) :
    let C := natVal p (Int.gcd xS yS)
    let U := xS / (p : Int) ^ C
    let V := yS / (p : Int) ^ C
    let xR := xS
    let yR := yS / (p : Int) ^ h
    let cR := natVal p (Int.gcd xR yR)
    let δ := conductorDelta h (eVal p V)
    (xR ≠ 0 ∨ yR ≠ 0) ∧
    ¬ p ∣ Int.gcd U V ∧
    δ ≤ h ∧ δ ≤ C ∧ cR = C - δ := by
  intro C U V xR yR cR δ
  have hph_ne : (p : Int) ^ h ≠ 0 := int_pow_ne_zero h (by have := hp.ne_zero; omega)
  have hpC_ne : (p : Int) ^ C ≠ 0 := int_pow_ne_zero C (by have := hp.ne_zero; omega)
  have hxR_ne : xR ≠ 0 ∨ yR ≠ 0 := by
    by_cases hy0 : yR = 0
    · left
      have hyS0 : yS = 0 := by
        have := (Int.ediv_mul_cancel hmem).symm
        change yS = yR * (p : Int) ^ h at this
        rw [hy0, Int.zero_mul] at this
        exact this
      exact hne.resolve_right (fun h0 => h0 hyS0)
    · exact Or.inr hy0
  have hgS_ne : Int.gcd xS yS ≠ 0 := by
    intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hne with h' | h' <;> exact h' (by assumption)
  have hgR_ne : Int.gcd xR yR ≠ 0 := by
    intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hxR_ne with h' | h' <;> exact h' (by assumption)
  have hpC_gcd : (p : Int) ^ C ∣ (Int.gcd xS yS : Int) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
  have hpC_x : (p : Int) ^ C ∣ xS := Int.dvd_trans hpC_gcd (Int.gcd_dvd_left xS yS)
  have hpC_y : (p : Int) ^ C ∣ yS := Int.dvd_trans hpC_gcd (Int.gcd_dvd_right xS yS)
  have hxS_eq : xS = (p : Int) ^ C * U := by
    rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hpC_x).symm
  have hyS_eq : yS = (p : Int) ^ C * V := by
    rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hpC_y).symm
  have hyS_R : yS = (p : Int) ^ h * yR := by
    rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hmem).symm
  have hprimUV : ¬ p ∣ Int.gcd U V := by
    intro hpUV
    have hpU : (p : Int) ∣ U := Int.dvd_trans (Int.ofNat_dvd.mpr hpUV) (Int.gcd_dvd_left U V)
    have hpV : (p : Int) ∣ V := Int.dvd_trans (Int.ofNat_dvd.mpr hpUV) (Int.gcd_dvd_right U V)
    have hpCx : (p : Int) ^ (C + 1) ∣ xS := by
      rw [hxS_eq, Int.pow_succ]; exact Int.mul_dvd_mul (Int.dvd_refl _) hpU
    have hpCy : (p : Int) ^ (C + 1) ∣ yS := by
      rw [hyS_eq, Int.pow_succ]; exact Int.mul_dvd_mul (Int.dvd_refl _) hpV
    have hpCg : p ^ (C + 1) ∣ Int.gcd xS yS :=
      Int.dvd_gcd (by rw [Int.natCast_pow]; exact hpCx) (by rw [Int.natCast_pow]; exact hpCy)
    exact not_pow_succ_natVal_dvd hp.two_le hgS_ne hpCg
  have hδ_le_h : δ ≤ h := conductorDelta_le h (eVal p V)
  have hcR_eval : EVal.fin cR = EVal.min (eVal p xR) (eVal p yR) :=
    eVal_gcd hp.two_le hxR_ne
  have hgeC_xR : EVal.le (.fin C) (eVal p xR) :=
    (eVal_ge_fin_iff_pow_dvd hp.two_le).mpr hpC_x
  by_cases hV0 : V = 0
  · have hyS0 : yS = 0 := by rw [hyS_eq, hV0, Int.mul_zero]
    have hyR0 : yR = 0 := by
      have : (p : Int) ^ h * yR = 0 := by rw [← hyS_R, hyS0]
      rcases Int.mul_eq_zero.mp this with h0 | h0
      · exact False.elim (hph_ne h0)
      · exact h0
    have hxS_ne : xS ≠ 0 := hne.resolve_right (fun h0 => h0 hyS0)
    have hδ0 : δ = 0 := by dsimp only [δ]; rw [hV0, eVal_zero]; rfl
    have hcR_eq : cR = C := by
      dsimp only [cR, C, xR]; rw [hyS0, hyR0, Int.gcd_zero_right]
    refine ⟨hxR_ne, hprimUV, hδ_le_h, by rw [hδ0]; omega, ?_⟩
    rw [hcR_eq, hδ0, Nat.sub_zero]
  · have hyS_ne : yS ≠ 0 := fun h0 => hV0 (by
      have : (p : Int) ^ C * V = 0 := by rw [← hyS_eq, h0]
      rcases Int.mul_eq_zero.mp this with h' | h'
      · exact False.elim (hpC_ne h')
      · exact h')
    have hyR_ne : yR ≠ 0 := fun h0 => hyS_ne (by rw [hyS_R, h0, Int.mul_zero])
    let v := intVal p V
    have heV : eVal p V = .fin v := eVal_of_ne_zero hV0
    have hyS_val : intVal p yS = C + v := by
      rw [hyS_eq, intVal_mul hp hpC_ne hV0]
      have hv_pow : intVal p ((p : Int) ^ C) = C := by
        simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
      rw [hv_pow]
    have hyR_val_eq : h + intVal p yR = C + v := by
      rw [← hyS_val, hyS_R, intVal_mul hp hph_ne hyR_ne]
      have hv_pow : intVal p ((p : Int) ^ h) = h := by
        simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
      rw [hv_pow]
    have hyR_val : intVal p yR = C + v - h := by omega
    have hδ_eq : δ = h - v := by dsimp only [δ]; rw [heV]; rfl
    have hδ_le_C : δ ≤ C := by rw [hδ_eq]; omega
    have hcR_eq : cR = C - δ := by
      have hmin_eq : EVal.fin cR = EVal.min (eVal p xR) (eVal p yR) := hcR_eval
      rw [eVal_of_ne_zero hyR_ne, hyR_val] at hmin_eq
      cases hx0 : eVal p xR with
      | infty =>
          rw [hx0, EVal.min_infty_left] at hmin_eq
          have hc_v : cR = C + v - h := EVal.fin.inj hmin_eq
          have hxS0 : xS = 0 := by
            apply Classical.byContradiction
            intro hxn
            rw [eVal_of_ne_zero hxn] at hx0; cases hx0
          have hU0 : U = 0 := by
            dsimp only [U]; rw [hxS0, Int.zero_ediv]
          have hpV_nd : ¬ (p : Int) ∣ V := by
            intro hpV
            apply hprimUV
            rw [hU0, Int.gcd_zero_left]
            exact Int.ofNat_dvd_left.mp hpV
          have hv0 : v = 0 := (intVal_eq_zero_iff hp.two_le hV0).mpr hpV_nd
          rw [hc_v, hδ_eq, hv0]; omega
      | fin vx =>
          rw [hx0, EVal.le_fin_fin] at hgeC_xR
          rw [hx0, EVal.min_fin] at hmin_eq
          have hc_v : cR = min vx (C + v - h) := EVal.fin.inj hmin_eq
          by_cases hhv : h ≤ v
          · have hδ0 : δ = 0 := by rw [hδ_eq]; omega
            have hC_le_y : C ≤ C + v - h := by omega
            have hx_ne : xS ≠ 0 := by
              intro hx0'
              have hxR0 : xR = 0 := hx0'
              rw [hxR0, eVal_zero] at hx0; cases hx0
            have hU_ne : U ≠ 0 := fun h0 => hx_ne (by rw [hxS_eq, h0, Int.mul_zero])
            have hvx_eq : vx = C + intVal p U := by
              have he := hx0
              change eVal p xS = .fin vx at he
              rw [eVal_of_ne_zero hx_ne] at he
              have hvx : vx = intVal p xS := (EVal.fin.inj he).symm
              rw [hvx, hxS_eq, intVal_mul hp hpC_ne hU_ne]
              have hv_pow : intVal p ((p : Int) ^ C) = C := by
                simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
              rw [hv_pow]
            by_cases hh0 : h = 0
            · subst hh0
              have hC_min : C = min (C + intVal p U) (C + v) := by
                have hS := eVal_gcd hp.two_le hne
                rw [eVal_of_ne_zero hx_ne, eVal_of_ne_zero hyS_ne, hyS_val] at hS
                have hvx' : intVal p xS = C + intVal p U := by
                  rw [hxS_eq, intVal_mul hp hpC_ne hU_ne]
                  have hv_pow : intVal p ((p : Int) ^ C) = C := by
                    simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
                  rw [hv_pow]
                rw [hvx', EVal.min_fin] at hS
                exact EVal.fin.inj hS
              rw [hc_v, hvx_eq, Nat.sub_zero, ← hC_min, hδ0, Nat.sub_zero]
            · have h1v : 1 ≤ v := by omega
              have hpV : (p : Int) ∣ V := by
                rw [← Int.pow_one (p : Int), int_pow_dvd_iff_le_intVal hp.two_le hV0]
                exact h1v
              have hnpU : ¬ (p : Int) ∣ U := by
                intro hpU; apply hprimUV
                exact Int.dvd_gcd hpU hpV
              have hu0 : intVal p U = 0 := (intVal_eq_zero_iff hp.two_le hU_ne).mpr hnpU
              rw [hc_v, hvx_eq, hu0, Nat.add_zero, hδ0, Nat.sub_zero]
              exact Nat.min_eq_left hC_le_y
          · have hv_lt : v < h := Nat.lt_of_not_ge hhv
            have hy_lt : C + v - h < C := by omega
            rw [hc_v, hδ_eq]
            rw [Nat.min_eq_right (by omega)]
            omega
    exact ⟨hxR_ne, hprimUV, hδ_le_h, hδ_le_C, hcR_eq⟩

/-- **C2 Basis Invariance**: under `(1, τ) ↦ (1, n + ε τ)` (`p ∤ ε`),
the `τ`-coefficient scales by `ε`, leaving `conductorDelta` and `cR` invariant. -/
theorem C2_basis_invariance (p h : Nat) (hp : IsPrime p)
    (n ε xS yS : Int) (hε : ¬ (p : Int) ∣ ε)
    (hne : xS ≠ 0 ∨ yS ≠ 0) (hmem : (p : Int) ^ h ∣ yS) :
    let xS' := xS + n * yS
    let yS' := ε * yS
    let C := natVal p (Int.gcd xS yS)
    let C' := natVal p (Int.gcd xS' yS')
    let V := yS / (p : Int) ^ C
    let V' := yS' / (p : Int) ^ C'
    (p : Int) ^ h ∣ yS' ∧
    C' = C ∧
    conductorDelta h (eVal p V') = conductorDelta h (eVal p V) ∧
    natVal p (Int.gcd xS' (yS' / (p : Int) ^ h)) = natVal p (Int.gcd xS (yS / (p : Int) ^ h)) := by
  intro xS' yS' C C' V V'
  have hmem' : (p : Int) ^ h ∣ yS' := Int.dvd_mul_of_dvd_right hmem
  have hgl := gl2_local_content_invariance p hp n ε xS yS hε hne
  have hC_eq : C' = C := hgl.2
  have hε_ne : ε ≠ 0 := fun h0 => hε (by rw [h0]; exact Int.dvd_zero _)
  have hε_eval : eVal p ε = .fin 0 := (eVal_eq_fin_zero_iff hp.two_le).mpr hε
  have hpC_ne : (p : Int) ^ C ≠ 0 := int_pow_ne_zero C (by have := hp.ne_zero; omega)
  have hpC_y : (p : Int) ^ C ∣ yS := by
    have hg : (p : Int) ^ C ∣ (Int.gcd xS yS : Int) := by
      rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
    exact Int.dvd_trans hg (Int.gcd_dvd_right xS yS)
  have hV'_eq : V' = ε * V := by
    dsimp only [V', V, yS']
    rw [hC_eq]
    have hyS_eq : yS = V * (p : Int) ^ C := (Int.ediv_mul_cancel hpC_y).symm
    have heq : ε * yS = (ε * V) * (p : Int) ^ C := by rw [hyS_eq]; grind
    rw [heq, Int.mul_ediv_cancel _ hpC_ne]
  have heV' : eVal p V' = eVal p V := by
    rw [hV'_eq, eVal_mul hp, hε_eval]
    cases eVal p V with
    | infty => rfl
    | fin v => simp [EVal.add]
  have hδ_eq : conductorDelta h (eVal p V') = conductorDelta h (eVal p V) := by
    dsimp only [conductorDelta]; rw [heV']
  have hc2 := C2_exact_correction p h xS yS hp hne hmem
  have hc2' := C2_exact_correction p h xS' yS' hp hgl.1 hmem'
  have hcR_eq : natVal p (Int.gcd xS' (yS' / (p : Int) ^ h)) =
      natVal p (Int.gcd xS (yS / (p : Int) ^ h)) := by
    have h2' := hc2'.2.2.2.2
    have h2 := hc2.2.2.2.2
    rw [h2', h2]
    change C' - conductorDelta h (eVal p V') = C - conductorDelta h (eVal p V)
    rw [hC_eq, hδ_eq]
  exact ⟨hmem', hC_eq, hδ_eq, hcR_eq⟩

/-- **C3-PREC (Exact Input/Product Precision Sufficiency)**:
If `γ = (xS, yS) ∈ R_p \ {0}` (`h ≥ 1`, `C = v_p(gcd(xS, yS))`) and `γ' = (xS', yS') ∈ S`
satisfies `γ' ≡ γ (mod p^(C+h) S)`, then `γ' ∈ R_p`, `γ' ≠ 0`, `c_S(γ') = C`, and `c_R(γ') = c_R(γ)`. -/
theorem C3_precision_sufficiency (p h : Nat) (xS yS xS' yS' : Int)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hne : xS ≠ 0 ∨ yS ≠ 0) (hmem : (p : Int) ^ h ∣ yS)
    (hcongX : (p : Int) ^ (natVal p (Int.gcd xS yS) + h) ∣ xS' - xS)
    (hcongY : (p : Int) ^ (natVal p (Int.gcd xS yS) + h) ∣ yS' - yS) :
    let C := natVal p (Int.gcd xS yS)
    (p : Int) ^ h ∣ yS' ∧
    (xS' ≠ 0 ∨ yS' ≠ 0) ∧
    natVal p (Int.gcd xS' yS') = C ∧
    natVal p (Int.gcd xS' (yS' / (p : Int) ^ h)) = natVal p (Int.gcd xS (yS / (p : Int) ^ h)) := by
  intro C
  have hph_dvd_Ch : (p : Int) ^ h ∣ (p : Int) ^ (C + h) := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
    exact Nat.pow_dvd_pow p (by omega)
  have hpC_dvd_Ch : (p : Int) ^ C ∣ (p : Int) ^ (C + h) := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
    exact Nat.pow_dvd_pow p (by omega)
  have hmem' : (p : Int) ^ h ∣ yS' := by
    have heq : yS' = (yS' - yS) + yS := by omega
    rw [heq]
    exact Int.dvd_add (Int.dvd_trans hph_dvd_Ch hcongY) hmem
  have hgS_ne : Int.gcd xS yS ≠ 0 := by
    intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hne with h' | h' <;> exact h' (by assumption)
  have hpC_gcd : (p : Int) ^ C ∣ (Int.gcd xS yS : Int) := by
    rw [← Int.natCast_pow, Int.ofNat_dvd]; exact pow_natVal_dvd
  have hpC_x : (p : Int) ^ C ∣ xS := Int.dvd_trans hpC_gcd (Int.gcd_dvd_left xS yS)
  have hpC_y : (p : Int) ^ C ∣ yS := Int.dvd_trans hpC_gcd (Int.gcd_dvd_right xS yS)
  have hnot_C1 : ¬ (p : Int) ^ (C + 1) ∣ xS ∨ ¬ (p : Int) ^ (C + 1) ∣ yS := by
    apply Classical.byContradiction
    intro hboth
    have hx : (p : Int) ^ (C + 1) ∣ xS := Classical.byContradiction (fun h1 => hboth (Or.inl h1))
    have hy : (p : Int) ^ (C + 1) ∣ yS := Classical.byContradiction (fun h2 => hboth (Or.inr h2))
    have hg1 : p ^ (C + 1) ∣ Int.gcd xS yS :=
      Int.dvd_gcd (by rw [Int.natCast_pow]; exact hx) (by rw [Int.natCast_pow]; exact hy)
    exact not_pow_succ_natVal_dvd hp.two_le hgS_ne hg1
  have hpC1_dvd_Ch : (p : Int) ^ (C + 1) ∣ (p : Int) ^ (C + h) := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
    exact Nat.pow_dvd_pow p (by omega)
  have hne' : xS' ≠ 0 ∨ yS' ≠ 0 := by
    rcases hnot_C1 with hnx | hny
    · left
      intro hx0
      apply hnx
      have hneg : (p : Int) ^ (C + 1) ∣ -(xS' - xS) :=
        Int.dvd_neg.mpr (Int.dvd_trans hpC1_dvd_Ch hcongX)
      have heq : xS = -(xS' - xS) + xS' := by omega
      rw [heq, hx0, Int.add_zero]
      rw [hx0] at hneg
      exact hneg
    · right
      intro hy0
      apply hny
      have hneg : (p : Int) ^ (C + 1) ∣ -(yS' - yS) :=
        Int.dvd_neg.mpr (Int.dvd_trans hpC1_dvd_Ch hcongY)
      have heq : yS = -(yS' - yS) + yS' := by omega
      rw [heq, hy0, Int.add_zero]
      rw [hy0] at hneg
      exact hneg
  have hgS'_ne : Int.gcd xS' yS' ≠ 0 := by
    intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hne' with h' | h' <;> exact h' (by assumption)
  have hpC_x' : (p : Int) ^ C ∣ xS' := by
    have heq : xS' = (xS' - xS) + xS := by omega
    rw [heq]
    exact Int.dvd_add (Int.dvd_trans hpC_dvd_Ch hcongX) hpC_x
  have hpC_y' : (p : Int) ^ C ∣ yS' := by
    have heq : yS' = (yS' - yS) + yS := by omega
    rw [heq]
    exact Int.dvd_add (Int.dvd_trans hpC_dvd_Ch hcongY) hpC_y
  have hC'_ge : C ≤ natVal p (Int.gcd xS' yS') := by
    rw [← pow_dvd_iff_le_natVal hp.two_le hgS'_ne]
    exact Int.dvd_gcd (by rw [Int.natCast_pow]; exact hpC_x') (by rw [Int.natCast_pow]; exact hpC_y')
  have hC'_lt : ¬ (C + 1) ≤ natVal p (Int.gcd xS' yS') := by
    intro hle
    have hdvd' : p ^ (C + 1) ∣ Int.gcd xS' yS' := (pow_dvd_iff_le_natVal hp.two_le hgS'_ne).mpr hle
    have hpx' : (p : Int) ^ (C + 1) ∣ xS' := by
      rw [← Int.natCast_pow]; exact Int.dvd_trans (Int.ofNat_dvd.mpr hdvd') (Int.gcd_dvd_left xS' yS')
    have hpy' : (p : Int) ^ (C + 1) ∣ yS' := by
      rw [← Int.natCast_pow]; exact Int.dvd_trans (Int.ofNat_dvd.mpr hdvd') (Int.gcd_dvd_right xS' yS')
    rcases hnot_C1 with hnx | hny
    · apply hnx
      have heq : xS = xS' - (xS' - xS) := by omega
      rw [heq]; exact Int.dvd_sub hpx' (Int.dvd_trans hpC1_dvd_Ch hcongX)
    · apply hny
      have heq : yS = yS' - (yS' - yS) := by omega
      rw [heq]; exact Int.dvd_sub hpy' (Int.dvd_trans hpC1_dvd_Ch hcongY)
  have hC'_eq : natVal p (Int.gcd xS' yS') = C := by omega
  -- Now prove cR' = cR using C2 and congruence yR' ≡ yR (mod p^C) and xS' ≡ xS (mod p^(C+h))
  let yR := yS / (p : Int) ^ h
  let yR' := yS' / (p : Int) ^ h
  have hyR_cong : (p : Int) ^ C ∣ yR' - yR := by
    have hph_ne : (p : Int) ^ h ≠ 0 := int_pow_ne_zero h (by have := hp.ne_zero; omega)
    have hyS_eq : yS = (p : Int) ^ h * yR := by rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hmem).symm
    have hyS'_eq : yS' = (p : Int) ^ h * yR' := by rw [Int.mul_comm]; exact (Int.ediv_mul_cancel hmem').symm
    have hmul : (p : Int) ^ h * (p : Int) ^ C ∣ (p : Int) ^ h * (yR' - yR) := by
      have heq : (p : Int) ^ h * (yR' - yR) = yS' - yS := by rw [hyS_eq, hyS'_eq]; grind
      rw [heq]
      have hpow : (p : Int) ^ h * (p : Int) ^ C = (p : Int) ^ (C + h) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow]; exact hcongY
    have hm_nat : p ^ h * p ^ C ∣ p ^ h * (yR' - yR).natAbs := by
      have hmul' : ((p ^ h * p ^ C : Nat) : Int) ∣ (p : Int) ^ h * (yR' - yR) := by
        rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
        exact hmul
      have hd := Int.ofNat_dvd_left.mp hmul'
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hd
    rw [← Int.natCast_pow, Int.ofNat_dvd_left]
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) hm_nat
  have hxR_cong : (p : Int) ^ C ∣ xS' - xS := Int.dvd_trans hpC_dvd_Ch hcongX
  have hc2 := C2_exact_correction p h xS yS hp hne hmem
  have hc2' := C2_exact_correction p h xS' yS' hp hne' hmem'
  have hgR_ne : Int.gcd xS yR ≠ 0 := by
    intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hc2.1 with h' | h' <;> exact h' (by assumption)
  have hgR'_ne : Int.gcd xS' yR' ≠ 0 := by
    intro h0; rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    rcases hc2'.1 with h' | h' <;> exact h' (by assumption)
  have hcR_le : natVal p (Int.gcd xS yR) ≤ C := by
    have := hc2.2.2.2.2; change natVal p (Int.gcd xS yR) = C - _ at this; omega
  have hcR'_le : natVal p (Int.gcd xS' yR') ≤ C := by
    have := hc2'.2.2.2.2; change natVal p (Int.gcd xS' yR') = natVal p (Int.gcd xS' yS') - _ at this
    rw [hC'_eq] at this; omega
  have hle_iff : ∀ k : Nat, k ≤ C →
      (k ≤ natVal p (Int.gcd xS' yR') ↔ k ≤ natVal p (Int.gcd xS yR)) := by
    intro k hkC
    rw [← pow_dvd_iff_le_natVal hp.two_le hgR'_ne, ← pow_dvd_iff_le_natVal hp.two_le hgR_ne]
    have hpk_dvd_C : (p : Int) ^ k ∣ (p : Int) ^ C := by
      rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]; exact Nat.pow_dvd_pow p hkC
    have hx_diff : (p : Int) ^ k ∣ xS' - xS := Int.dvd_trans hpk_dvd_C hxR_cong
    have hy_diff : (p : Int) ^ k ∣ yR' - yR := Int.dvd_trans hpk_dvd_C hyR_cong
    constructor
    · intro h
      have hx' : (p : Int) ^ k ∣ xS' := by
        rw [← Int.natCast_pow]; exact Int.dvd_trans (Int.ofNat_dvd.mpr h) (Int.gcd_dvd_left xS' yR')
      have hy' : (p : Int) ^ k ∣ yR' := by
        rw [← Int.natCast_pow]; exact Int.dvd_trans (Int.ofNat_dvd.mpr h) (Int.gcd_dvd_right xS' yR')
      have hx : (p : Int) ^ k ∣ xS := by
        have heq : xS = xS' - (xS' - xS) := by omega
        rw [heq]; exact Int.dvd_sub hx' hx_diff
      have hy : (p : Int) ^ k ∣ yR := by
        have heq : yR = yR' - (yR' - yR) := by omega
        rw [heq]; exact Int.dvd_sub hy' hy_diff
      exact Int.dvd_gcd (by rw [Int.natCast_pow]; exact hx) (by rw [Int.natCast_pow]; exact hy)
    · intro h
      have hx : (p : Int) ^ k ∣ xS := by
        rw [← Int.natCast_pow]; exact Int.dvd_trans (Int.ofNat_dvd.mpr h) (Int.gcd_dvd_left xS yR)
      have hy : (p : Int) ^ k ∣ yR := by
        rw [← Int.natCast_pow]; exact Int.dvd_trans (Int.ofNat_dvd.mpr h) (Int.gcd_dvd_right xS yR)
      have hx' : (p : Int) ^ k ∣ xS' := by
        have heq : xS' = (xS' - xS) + xS := by omega
        rw [heq]; exact Int.dvd_add hx_diff hx
      have hy' : (p : Int) ^ k ∣ yR' := by
        have heq : yR' = (yR' - yR) + yR := by omega
        rw [heq]; exact Int.dvd_add hy_diff hy
      exact Int.dvd_gcd (by rw [Int.natCast_pow]; exact hx') (by rw [Int.natCast_pow]; exact hy')
  have hcR_eq : natVal p (Int.gcd xS' yR') = natVal p (Int.gcd xS yR) := by
    have h1 := (hle_iff (natVal p (Int.gcd xS' yR')) hcR'_le).mp (Nat.le_refl _)
    have h2 := (hle_iff (natVal p (Int.gcd xS yR)) hcR_le).mpr (Nat.le_refl _)
    omega
  exact ⟨hmem', hne', hC'_eq, hcR_eq⟩

/-- Binary list relation for entrywise congruence across equal-length lists. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} :
      R x y → ListRel R xs ys → ListRel R (x :: xs) (y :: ys)

private theorem prodList_congruence (t0 d0 M : Int) :
    ∀ (αs αs' : List QPair),
      ListRel (fun α α' => M ∣ α'.a - α.a ∧ M ∣ α'.b - α.b) αs αs' →
      M ∣ (QPair.prodList t0 d0 αs').a - (QPair.prodList t0 d0 αs).a ∧
      M ∣ (QPair.prodList t0 d0 αs').b - (QPair.prodList t0 d0 αs).b
  | [], [], .nil => by simp [QPair.prodList]
  | α :: αs, α' :: αs', .cons ⟨ha, hb⟩ htail => by
      have ih := prodList_congruence t0 d0 M αs αs' htail
      let γ := QPair.prodList t0 d0 αs
      let γ' := QPair.prodList t0 d0 αs'
      change M ∣ γ'.a - γ.a ∧ M ∣ γ'.b - γ.b at ih
      change M ∣ (α'.a * γ'.a - d0 * α'.b * γ'.b) - (α.a * γ.a - d0 * α.b * γ.b) ∧
           M ∣ (α'.a * γ'.b + α'.b * γ'.a + t0 * α'.b * γ'.b) -
               (α.a * γ.b + α.b * γ.a + t0 * α.b * γ.b)
      have hX_id : (α'.a * γ'.a - d0 * α'.b * γ'.b) - (α.a * γ.a - d0 * α.b * γ.b) =
          (α'.a - α.a) * γ'.a + α.a * (γ'.a - γ.a) -
          d0 * ((α'.b - α.b) * γ'.b + α.b * (γ'.b - γ.b)) := by grind
      have hY_id : (α'.a * γ'.b + α'.b * γ'.a + t0 * α'.b * γ'.b) -
          (α.a * γ.b + α.b * γ.a + t0 * α.b * γ.b) =
          (α'.a - α.a) * γ'.b + α.a * (γ'.b - γ.b) +
          (α'.b - α.b) * γ'.a + α.b * (γ'.a - γ.a) +
          t0 * ((α'.b - α.b) * γ'.b + α.b * (γ'.b - γ.b)) := by grind
      constructor
      · rw [hX_id]
        exact Int.dvd_sub
          (Int.dvd_add (Int.dvd_mul_of_dvd_left ha) (Int.dvd_mul_of_dvd_right ih.1))
          (Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_mul_of_dvd_left hb) (Int.dvd_mul_of_dvd_right ih.2)))
      · rw [hY_id]
        exact Int.dvd_add
          (Int.dvd_add
            (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left ha) (Int.dvd_mul_of_dvd_right ih.2))
                         (Int.dvd_mul_of_dvd_left hb))
            (Int.dvd_mul_of_dvd_right ih.1))
          (Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_mul_of_dvd_left hb) (Int.dvd_mul_of_dvd_right ih.2)))

/-- **C3-PREC (Finite-product form)**:
If a finite product `γ = prodList t0 d0 αs` lies in `R_p \ {0}` with ambient valuation `C`,
and `αs'` is entrywise congruent to `αs` modulo `p^(C+h) S`, then `γ' = prodList t0 d0 αs'`
also lies in `R_p \ {0}` and has the exact same `c_S` and `c_R` valuations at `p`. -/
theorem C3_finite_product_precision_sufficiency (p h : Nat) (t0 d0 : Int)
    (αs αs' : List QPair)
    (hp : IsPrime p) (hh : 1 ≤ h)
    (hγ_ne : QPair.prodList t0 d0 αs ≠ QPair.zero)
    (hγ_mem : (p : Int) ^ h ∣ (QPair.prodList t0 d0 αs).b)
    (hcong : ListRel
      (fun α α' =>
        (p : Int) ^ (natVal p (QPair.prodList t0 d0 αs).content + h) ∣ α'.a - α.a ∧
        (p : Int) ^ (natVal p (QPair.prodList t0 d0 αs).content + h) ∣ α'.b - α.b)
      αs αs') :
    let γ := QPair.prodList t0 d0 αs
    let γ' := QPair.prodList t0 d0 αs'
    (p : Int) ^ h ∣ γ'.b ∧
    γ' ≠ QPair.zero ∧
    natVal p γ'.content = natVal p γ.content ∧
    natVal p (Int.gcd γ'.a (γ'.b / (p : Int) ^ h)) =
      natVal p (Int.gcd γ.a (γ.b / (p : Int) ^ h)) := by
  intro γ γ'
  have hprod_cong := prodList_congruence t0 d0 ((p : Int) ^ (natVal p γ.content + h)) αs αs' hcong
  have hne : γ.a ≠ 0 ∨ γ.b ≠ 0 := by
    by_cases ha : γ.a = 0
    · by_cases hb : γ.b = 0
      · exfalso; apply hγ_ne
        change (⟨γ.a, γ.b⟩ : QPair) = ⟨0, 0⟩
        rw [ha, hb]
      · exact Or.inr hb
    · exact Or.inl ha
  have hsuff := C3_precision_sufficiency p h γ.a γ.b γ'.a γ'.b hp hh hne hγ_mem hprod_cong.1 hprod_cong.2
  refine ⟨hsuff.1, ?_, hsuff.2.2⟩
  intro h0
  rcases hsuff.2.1 with h' | h' <;> apply h' <;> rw [h0] <;> rfl

/-- **C3-PREC Sharpness Failure**:
For every prime `p`, `C ≥ 1`, and `h ≥ 1`, precision `p^(C + h - 1) S` is insufficient:
`(p^C, 0)` and `(p^C, p^(C + h - 1))` both lie in `R_p`, are congruent mod `p^(C + h - 1) S`,
have identical `c_S = C`, yet have `c_R = C` vs `c_R = C - 1`. -/
theorem C3_precision_sharpness_failure (p C h : Nat)
    (hp : IsPrime p) (hC : 1 ≤ C) (hh : 1 ≤ h) :
    let xS : Int := (p : Int) ^ C
    let yS : Int := 0
    let xS' : Int := (p : Int) ^ C
    let yS' : Int := (p : Int) ^ (C + h - 1)
    (p : Int) ^ h ∣ yS ∧ (p : Int) ^ h ∣ yS' ∧
    (p : Int) ^ (C + h - 1) ∣ xS' - xS ∧ (p : Int) ^ (C + h - 1) ∣ yS' - yS ∧
    natVal p (Int.gcd xS yS) = C ∧
    natVal p (Int.gcd xS' yS') = C ∧
    natVal p (Int.gcd xS (yS / (p : Int) ^ h)) = C ∧
    natVal p (Int.gcd xS' (yS' / (p : Int) ^ h)) = C - 1 ∧
    C - 1 ≠ C := by
  intro xS yS xS' yS'
  have hp_ne : (p : Int) ≠ 0 := by have := hp.ne_zero; omega
  have hmem : (p : Int) ^ h ∣ yS := Int.dvd_zero _
  have hmem' : (p : Int) ^ h ∣ yS' := by
    dsimp only [yS']
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd]
    exact Nat.pow_dvd_pow p (by omega)
  have hcx : (p : Int) ^ (C + h - 1) ∣ xS' - xS := by simp [xS, xS']
  have hcy : (p : Int) ^ (C + h - 1) ∣ yS' - yS := by simp [yS, yS']
  have hcS : natVal p (Int.gcd xS yS) = C := by
    simp only [xS, yS, Int.gcd_zero_right, Int.natAbs_pow, Int.natAbs_natCast]
    exact natVal_prime_pow hp
  have hcS' : natVal p (Int.gcd xS' yS') = C := by
    have hx_ne : xS' ≠ 0 := int_pow_ne_zero C hp_ne
    have hy_ne : yS' ≠ 0 := int_pow_ne_zero (C + h - 1) hp_ne
    rw [intVal_gcd hp.two_le hx_ne hy_ne]
    have hvx : intVal p xS' = C := by
      simp only [xS', intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    have hvy : intVal p yS' = C + h - 1 := by
      simp only [yS', intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    rw [hvx, hvy]
    exact Nat.min_eq_left (by omega)
  have hcR : natVal p (Int.gcd xS (yS / (p : Int) ^ h)) = C := by
    simpa [yS] using hcS
  have hcR' : natVal p (Int.gcd xS' (yS' / (p : Int) ^ h)) = C - 1 := by
    have hdiv_eq : yS' / (p : Int) ^ h = (p : Int) ^ (C - 1) := by
      have hpow : yS' = (p : Int) ^ (C - 1) * (p : Int) ^ h := by
        dsimp only [yS']; rw [← Int.pow_add]; congr 1; omega
      rw [hpow, Int.mul_ediv_cancel _ (int_pow_ne_zero h hp_ne)]
    rw [hdiv_eq]
    have hx_ne : xS' ≠ 0 := int_pow_ne_zero C hp_ne
    have hy_ne : (p : Int) ^ (C - 1) ≠ 0 := int_pow_ne_zero (C - 1) hp_ne
    rw [intVal_gcd hp.two_le hx_ne hy_ne]
    have hvx : intVal p xS' = C := by
      simp only [xS', intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    have hvy : intVal p ((p : Int) ^ (C - 1)) = C - 1 := by
      simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]; exact natVal_prime_pow hp
    rw [hvx, hvy]
    exact Nat.min_eq_right (by omega)
  exact ⟨hmem, hmem', hcx, hcy, hcS, hcS', hcR, hcR', by omega⟩

end QuadraticPowerContent
