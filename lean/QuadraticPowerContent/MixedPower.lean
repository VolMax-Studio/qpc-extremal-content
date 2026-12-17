import QuadraticPowerContent.MaximalOrder

/-!
# Mixed-Power Composition Dichotomy and Universal GCD Exponent Law (X0, X1)

Formalizes:
* `X0` (`mixed_power_good_prime`, `mixed_power_maximal_order`):
  for mixed exponents `r, s` (`|A| = m^r`, `|B| = n^s`), `v_p(gcd x y) ∈ {0, min (r * v_p m) (s * v_p n)}`
  at `p ∤ Δ` (or at every prime in a maximal quadratic order when `r, s ≥ 2`).
* `X1` (`mixed_power_universal_gcd_exp`, `mixed_power_maximal_order_gcd_exp`):
  `Int.gcd x y` is always a perfect `gcd(r, s)`-th power.
* `X1 Sharpness` (`mixed_power_sharpness`):
  universal sharpness construction in `Z[i]` for ALL `r ≥ 2, s ≥ 2`, giving primitive `α, β`
  with norms `(5 * 13^u)^r`, `(5^v * 13)^s` and product content `5^r * 13^s`, whose maximum
  perfect-power exponent is `Nat.gcd r s`.
-/

namespace QuadraticPowerContent

/-- **X0 (Good-prime mixed-power local valuation dichotomy)**:
If `r, s ≥ 1`, `m, n > 0`, `(a, b), (c, d)` are primitive with `|A| = m^r`, `|B| = n^s`,
and `p ∤ Δ`, then `v_p(gcd x y) ∈ {0, min (r * v_p m) (s * v_p n)}`. -/
theorem mixed_power_good_prime (T D a b c d : Int) (p r s m n : Nat)
    (_hr : 1 ≤ r) (_hs : 1 ≤ s) (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrime p) (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hdisc : ¬ (p : Int) ∣ disc T D)
    (hA : (qNorm T D a b).natAbs = m ^ r)
    (hB : (qNorm T D c d).natAbs = n ^ s) :
    let x := compX D a b c d
    let y := compY T a b c d
    natVal p (Int.gcd x y) = 0 ∨
      natVal p (Int.gcd x y) = min (r * natVal p m) (s * natVal p n) := by
  intro x y
  have hA_ne : qNorm T D a b ≠ 0 := by
    intro h0; have ha0 : (qNorm T D a b).natAbs = 0 := by rw [h0]; rfl
    rw [hA] at ha0; exact nat_pow_ne_zero r (Nat.ne_of_gt hm) ha0
  have hB_ne : qNorm T D c d ≠ 0 := by
    intro h0; have hb0 : (qNorm T D c d).natAbs = 0 := by rw [h0]; rfl
    rw [hB] at hb0; exact nat_pow_ne_zero s (Nat.ne_of_gt hn) hb0
  have hL0 := local_valuation_dichotomy T D a b c d p hp hab hcd hdisc hA_ne hB_ne
  have hvA : intVal p (qNorm T D a b) = r * natVal p m := by
    simp only [intVal, hA, natVal_pow hp (Nat.ne_of_gt hm)]
  have hvB : intVal p (qNorm T D c d) = s * natVal p n := by
    simp only [intVal, hB, natVal_pow hp (Nat.ne_of_gt hn)]
  rcases hL0 with h0 | hmin
  · exact Or.inl h0
  · right; dsimp only [x, y]; rw [hmin, hvA, hvB]

/-- **X0 (Maximal-order mixed-power valuation dichotomy)**:
In a maximal quadratic order (`MaximalOrder T D`), for `r, s ≥ 2`, `m, n > 0`, and primitive inputs
with `|A| = m^r`, `|B| = n^s`, `v_p(gcd x y) ∈ {0, min (r * v_p m) (s * v_p n)}` at every prime `p`. -/
theorem mixed_power_maximal_order (T D a b c d : Int) (p r s m n : Nat)
    (_hr : 2 ≤ r) (_hs : 2 ≤ s) (hm : 0 < m) (hn : 0 < n)
    (hp : IsPrime p) (hmax : MaximalOrder T D)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ r)
    (hB : (qNorm T D c d).natAbs = n ^ s) :
    let x := compX D a b c d
    let y := compY T a b c d
    natVal p (Int.gcd x y) = 0 ∨
      natVal p (Int.gcd x y) = min (r * natVal p m) (s * natVal p n) := by
  intro x y
  have hA_ne : qNorm T D a b ≠ 0 := by
    intro h0; have ha0 : (qNorm T D a b).natAbs = 0 := by rw [h0]; rfl
    rw [hA] at ha0; exact nat_pow_ne_zero r (Nat.ne_of_gt hm) ha0
  have hB_ne : qNorm T D c d ≠ 0 := by
    intro h0; have hb0 : (qNorm T D c d).natAbs = 0 := by rw [h0]; rfl
    rw [hB] at hb0; exact nat_pow_ne_zero s (Nat.ne_of_gt hn) hb0
  have hab' : ¬ p ∣ Int.gcd a b := by rw [hab]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hcd' : ¬ p ∣ Int.gcd c d := by rw [hcd]; exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hM0 := maximal_order_valuation_dichotomy T D a b c d p hp (hmax p hp) hab' hcd' hA_ne hB_ne
  have hvA : intVal p (qNorm T D a b) = r * natVal p m := by
    simp only [intVal, hA, natVal_pow hp (Nat.ne_of_gt hm)]
  have hvB : intVal p (qNorm T D c d) = s * natVal p n := by
    simp only [intVal, hB, natVal_pow hp (Nat.ne_of_gt hn)]
  rcases hM0 with h0 | hmin
  · exact Or.inl h0
  · right; dsimp only [x, y]; rw [hmin, hvA, hvB]

private theorem dvd_min_mixed {d u v : Nat} (hu : d ∣ u) (hv : d ∣ v) : d ∣ min u v := by
  by_cases hle : u ≤ v
  · rw [Nat.min_eq_left hle]; exact hu
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hv

/-- **X1 (Universal Mixed-Power GCD Exponent Law, Discriminant-Coprime Form)**:
Under `r, s ≥ 1`, `m, n > 0`, primitive inputs with `|A| = m^r`, `|B| = n^s`, and
`Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1`, `Int.gcd x y` is a perfect `Nat.gcd r s`-th power. -/
theorem mixed_power_universal_gcd_exp (T D a b c d : Int) (r s m n : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : 0 < m) (hn : 0 < n)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ r)
    (hB : (qNorm T D c d).natAbs = n ^ s)
    (hcop : Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1) :
    let x := compX D a b c d
    let y := compY T a b c d
    ∃ w : Nat, w ^ (Nat.gcd r s) = Int.gcd x y := by
  intro x y
  have hA_ne : qNorm T D a b ≠ 0 := by
    intro h0; have ha0 : (qNorm T D a b).natAbs = 0 := by rw [h0]; rfl
    rw [hA] at ha0; exact nat_pow_ne_zero r (Nat.ne_of_gt hm) ha0
  have hB_ne : qNorm T D c d ≠ 0 := by
    intro h0; have hb0 : (qNorm T D c d).natAbs = 0 := by rw [h0]; rfl
    rw [hB] at hb0; exact nat_pow_ne_zero s (Nat.ne_of_gt hn) hb0
  have hxy_nz : (⟨x, y⟩ : QPair) ≠ QPair.zero :=
    mul_ne_zero_of_norms_ne_zero (T := T) (D := D) (α := ⟨a, b⟩) (β := ⟨c, d⟩) hA_ne hB_ne
  have hg_ne : Int.gcd x y ≠ 0 := by
    intro h0
    rcases Int.gcd_eq_zero_iff.mp h0 with ⟨hx0, hy0⟩
    apply hxy_nz
    change (⟨x, y⟩ : QPair) = QPair.zero
    rw [hx0, hy0]; rfl
  have hd_pos : 0 < Nat.gcd r s := Nat.gcd_pos_of_pos_left s hr
  rw [isPow_iff_forall_prime_dvd_natVal hg_ne hd_pos]
  intro p hp
  by_cases hpq : p ∣ Nat.gcd m n
  · have hnot_disc : ¬ (p : Int) ∣ disc T D := by
      intro hpD
      have h1 : p ∣ Nat.gcd (Nat.gcd m n) (disc T D).natAbs :=
        Nat.dvd_gcd hpq (Int.ofNat_dvd_left.mp hpD)
      rw [hcop] at h1
      exact hp.ne_one (Nat.dvd_one.mp h1)
    have hx0 := mixed_power_good_prime T D a b c d p r s m n hr hs hm hn hp hab hcd hnot_disc hA hB
    rcases hx0 with h0 | hmin
    · rw [h0]; exact Nat.dvd_zero _
    · rw [hmin]
      exact dvd_min_mixed
        (Nat.dvd_trans (Nat.gcd_dvd_left r s) (Nat.dvd_mul_right r _))
        (Nat.dvd_trans (Nat.gcd_dvd_right r s) (Nat.dvd_mul_right s _))
  · have hnot_xy : ¬ p ∣ Int.gcd x y := by
      intro hpg
      have hG0 := universal_gcd_identity T D a b c d hab hcd
      have hyA : Int.gcd x y = Int.gcd y (qNorm T D a b) := hG0.1
      have hyB : Int.gcd x y = Int.gcd y (qNorm T D c d) := hG0.1.trans hG0.2
      have hpA : p ∣ (qNorm T D a b).natAbs :=
        Nat.dvd_trans (by rw [← hyA]; exact hpg) (Int.ofNat_dvd_left.mp (Int.gcd_dvd_right _ _))
      have hpB : p ∣ (qNorm T D c d).natAbs :=
        Nat.dvd_trans (by rw [← hyB]; exact hpg) (Int.ofNat_dvd_left.mp (Int.gcd_dvd_right _ _))
      rw [hA] at hpA
      rw [hB] at hpB
      exact hpq (Nat.dvd_gcd (hp.dvd_pow hpA) (hp.dvd_pow hpB))
    rw [natVal_of_not_dvd hg_ne hnot_xy]
    exact Nat.dvd_zero _

/-- **X1 (Maximal-Order Mixed-Power GCD Exponent Law)**:
In `MaximalOrder T D`, for `r, s ≥ 2`, `m, n > 0`, and primitive inputs with `|A| = m^r, |B| = n^s`,
`Int.gcd x y` is always a perfect `Nat.gcd r s`-th power (no discriminant-coprimality assumption needed). -/
theorem mixed_power_maximal_order_gcd_exp (T D a b c d : Int) (r s m n : Nat)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : 0 < m) (hn : 0 < n)
    (hmax : MaximalOrder T D)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (hA : (qNorm T D a b).natAbs = m ^ r)
    (hB : (qNorm T D c d).natAbs = n ^ s) :
    let x := compX D a b c d
    let y := compY T a b c d
    ∃ w : Nat, w ^ (Nat.gcd r s) = Int.gcd x y := by
  have hcop : Nat.gcd (Nat.gcd m n) (disc T D).natAbs = 1 :=
    coprime_gcd_disc_of_locallyMaximal hr hm (fun p hp _ => hmax p hp) hab hA
  exact mixed_power_universal_gcd_exp T D a b c d r s m n (by omega) (by omega) hm hn hab hcd hA hB hcop

/-! ### X1 Universal Sharpness Construction (`r, s ≥ 2`) in `Z[i]` -/

private theorem gaussian_mul_mod_root (s : Int) (α β : QPair) :
    (α.mul 0 1 β).a + s * (α.mul 0 1 β).b =
      (α.a + s * α.b) * (β.a + s * β.b) - (s ^ 2 + 1) * α.b * β.b := by
  simp only [QPair.mul, compX, compY]; grind

private theorem gaussian_pow_mod_zero {p : Nat} {s : Int}
    (hs : (p : Int) ∣ s ^ 2 + 1) (α : QPair) (n : Nat) (hn : 1 ≤ n)
    (hα : (p : Int) ∣ α.a + s * α.b) :
    (p : Int) ∣ (gaussianPow α n).a + s * (gaussianPow α n).b := by
  cases n with
  | zero => omega
  | succ m =>
      change (p : Int) ∣ (α.mul 0 1 (gaussianPow α m)).a + s * (α.mul 0 1 (gaussianPow α m)).b
      rw [gaussian_mul_mod_root]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hα)
        (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs))

private theorem gaussian_pow_mod_nonzero {p : Nat} {s : Int} (hp : IsPrime p)
    (hs : (p : Int) ∣ s ^ 2 + 1) (α : QPair) (n : Nat)
    (hα : ¬ (p : Int) ∣ α.a + s * α.b) :
    ¬ (p : Int) ∣ (gaussianPow α n).a + s * (gaussianPow α n).b := by
  induction n with
  | zero =>
      simp only [gaussianPow, QPair.one, Int.mul_zero, Int.add_zero]
      exact fun hd => hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hd))
  | succ m ih =>
      change ¬ (p : Int) ∣ (α.mul 0 1 (gaussianPow α m)).a + s * (α.mul 0 1 (gaussianPow α m)).b
      rw [gaussian_mul_mod_root]
      intro hdiv
      have hprod : (p : Int) ∣ (α.a + s * α.b) * ((gaussianPow α m).a + s * (gaussianPow α m).b) := by
        have heq : (α.a + s * α.b) * ((gaussianPow α m).a + s * (gaussianPow α m).b) =
            ((α.a + s * α.b) * ((gaussianPow α m).a + s * (gaussianPow α m).b) -
              (s ^ 2 + 1) * α.b * (gaussianPow α m).b) +
              (s ^ 2 + 1) * α.b * (gaussianPow α m).b := by omega
        rw [heq]
        exact Int.dvd_add hdiv (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs))
      rcases hp.dvd_mul_int hprod with h1 | h2
      · exact hα h1
      · exact ih h2

private theorem gaussian_dvd_content_of_pm {p : Nat} {s : Int}
    (hp : IsPrime p) (hs_nd : ¬ (p : Int) ∣ 2 * s) (γ : QPair)
    (hplus : (p : Int) ∣ γ.a + s * γ.b) (hminus : (p : Int) ∣ γ.a + (-s) * γ.b) :
    p ∣ γ.content := by
  have h2sb : (p : Int) ∣ (2 * s) * γ.b := by
    have heq : (2 * s) * γ.b = (γ.a + s * γ.b) - (γ.a + (-s) * γ.b) := by grind
    rw [heq]; exact Int.dvd_sub hplus hminus
  rcases hp.dvd_mul_int h2sb with h2s | hpb
  · exact False.elim (hs_nd h2s)
  · have hpa : (p : Int) ∣ γ.a := by
      have heq : γ.a = (γ.a + s * γ.b) - s * γ.b := by grind
      rw [heq]; exact Int.dvd_sub hplus (Int.dvd_mul_of_dvd_right hpb)
    exact Int.dvd_gcd hpa hpb

private theorem gaussian_prim_of_pm_nonzero {p : Nat} {s : Int}
    (hp : IsPrime p) (hs : (p : Int) ∣ s ^ 2 + 1)
    (α β : QPair) (hα : ¬ (p : Int) ∣ α.a + s * α.b) (hβ : ¬ (p : Int) ∣ β.a + s * β.b) :
    ¬ (p : Int) ∣ (α.mul 0 1 β).a + s * (α.mul 0 1 β).b := by
  rw [gaussian_mul_mod_root]
  intro hdiv
  have hprod : (p : Int) ∣ (α.a + s * α.b) * (β.a + s * β.b) := by
    have heq : (α.a + s * α.b) * (β.a + s * β.b) =
        ((α.a + s * α.b) * (β.a + s * β.b) - (s ^ 2 + 1) * α.b * β.b) +
          (s ^ 2 + 1) * α.b * β.b := by omega
    rw [heq]
    exact Int.dvd_add hdiv (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hs))
  rcases hp.dvd_mul_int hprod with h1 | h2
  · exact hα h1
  · exact hβ h2

private theorem gaussian_prim_of_norm_factors (γ : QPair) (a b : Nat)
    (hnorm : γ.norm 0 1 = 5 ^ a * 13 ^ b)
    (h5 : ¬ 5 ∣ γ.content) (h13 : ¬ 13 ∣ γ.content) :
    γ.Primitive := by
  change γ.content = 1
  apply Nat.dvd_antisymm _ (Nat.one_dvd _)
  apply Classical.byContradiction
  intro hnot
  have hne1 : γ.content ≠ 1 := fun h1 => hnot (by rw [h1]; exact Nat.dvd_refl 1)
  have hcont_ne : γ.content ≠ 0 := by
    intro h0
    have hγ0 := (QPair.content_eq_zero_iff γ).mp h0
    have hn0 : γ.norm 0 1 = 0 := by rw [hγ0]; simp [QPair.zero, QPair.norm, qNorm]
    rw [hnorm] at hn0
    exact Int.mul_ne_zero (int_pow_ne_zero a (by decide)) (int_pow_ne_zero b (by decide)) hn0
  rcases exists_prime_dvd hcont_ne hne1 with ⟨q, hqp, hqg⟩
  have hqa : (q : Int) ∣ γ.a := Int.dvd_trans (Int.ofNat_dvd.mpr hqg) (Int.gcd_dvd_left _ _)
  have hqb : (q : Int) ∣ γ.b := Int.dvd_trans (Int.ofNat_dvd.mpr hqg) (Int.gcd_dvd_right _ _)
  have hq_norm : (q : Int) ∣ γ.norm 0 1 := by
    change (q : Int) ∣ γ.a ^ 2 + 0 * γ.a * γ.b + 1 * γ.b ^ 2
    rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.one_mul,
        Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left hqa) (Int.dvd_mul_of_dvd_left hqb)
  rw [hnorm] at hq_norm
  rcases hqp.dvd_mul_int hq_norm with hq5p | hq13p
  · have hq5 : q = 5 := hqp.eq_of_dvd isPrime_five (Int.ofNat_dvd.mp (hqp.dvd_pow_int hq5p))
    subst hq5; exact h5 hqg
  · have hq13 : q = 13 := hqp.eq_of_dvd isPrime_thirteen (Int.ofNat_dvd.mp (hqp.dvd_pow_int hq13p))
    subst hq13; exact h13 hqg

/-- **X1 (Universal Sharpness Construction)**:
For ALL `r ≥ 2, s ≥ 2`, let `π = 2 + i`, `ρ = 3 + 2i`, `u = (s + r - 1) / r`, `v = (r + s - 1) / s`,
`α = π^r * ρ^(r*u)`, and `β = (π̄)^(s*v) * (ρ̄)^s` in `Z[i]`.
Then `α, β` are primitive with `α.norm = (5 * 13^u)^r`, `β.norm = (5^v * 13)^s`,
`(α * β).content = 5^r * 13^s`, `(5^(r/d) * 13^(s/d))^d = (α * β).content` for `d = gcd r s`,
and every perfect `e`-th power equal to `(α * β).content` (`e ≥ 1`) satisfies `e ∣ gcd r s`. -/
theorem mixed_power_sharpness (r s : Nat) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    let π : QPair := ⟨2, 1⟩
    let ρ : QPair := ⟨3, 2⟩
    let u := (s + r - 1) / r
    let v := (r + s - 1) / s
    let α := (gaussianPow π r).mul 0 1 (gaussianPow ρ (r * u))
    let β := (gaussianPow (π.conj 0) (s * v)).mul 0 1 (gaussianPow (ρ.conj 0) s)
    let g := (α.mul 0 1 β).content
    α.Primitive ∧ β.Primitive ∧
    α.norm 0 1 = ((5 * 13 ^ u : Int)) ^ r ∧
    β.norm 0 1 = ((5 ^ v * 13 : Int)) ^ s ∧
    g = 5 ^ r * 13 ^ s ∧
    (5 ^ (r / Nat.gcd r s) * 13 ^ (s / Nat.gcd r s)) ^ Nat.gcd r s = g ∧
    (∀ e w : Nat, 1 ≤ e → w ^ e = g → e ∣ Nat.gcd r s) := by
  intro π ρ u v α β g
  have hu_ge : s ≤ r * u := by
    have hdiv := Nat.div_add_mod (s + r - 1) r
    have hmod := Nat.mod_lt (s + r - 1) (by omega : 0 < r)
    dsimp only [u]; omega
  have hv_ge : r ≤ s * v := by
    have hdiv := Nat.div_add_mod (r + s - 1) s
    have hmod := Nat.mod_lt (r + s - 1) (by omega : 0 < s)
    dsimp only [v]; omega
  have huv_pos : 1 ≤ s * v := by omega
  have hπ_norm : π.norm 0 1 = 5 := by simp [π, QPair.norm, qNorm]
  have hρ_norm : ρ.norm 0 1 = 13 := by simp [ρ, QPair.norm, qNorm]
  have hπc_norm : (π.conj 0).norm 0 1 = 5 := by rw [QPair.norm_conj]; exact hπ_norm
  have hρc_norm : (ρ.conj 0).norm 0 1 = 13 := by rw [QPair.norm_conj]; exact hρ_norm
  have hα_norm_raw : α.norm 0 1 = (5 : Int) ^ r * (13 : Int) ^ (r * u) := by
    dsimp only [α]
    rw [QPair.norm_mul, gaussianPow_norm, gaussianPow_norm, hπ_norm, hρ_norm]
  have hα_norm : α.norm 0 1 = ((5 * 13 ^ u : Int)) ^ r := by
    rw [hα_norm_raw, Int.mul_pow, Nat.mul_comm r u, ← Int.pow_mul]
  have hβ_norm_raw : β.norm 0 1 = (5 : Int) ^ (s * v) * (13 : Int) ^ s := by
    dsimp only [β]
    rw [QPair.norm_mul, gaussianPow_norm, gaussianPow_norm, hπc_norm, hρc_norm]
  have hβ_norm : β.norm 0 1 = ((5 ^ v * 13 : Int)) ^ s := by
    rw [hβ_norm_raw, Int.mul_pow, Nat.mul_comm s v, ← Int.pow_mul]
  have h5s : (5 : Int) ∣ (2 : Int) ^ 2 + 1 := by decide
  have h5m : (5 : Int) ∣ (-2 : Int) ^ 2 + 1 := by decide
  have h13s : (13 : Int) ∣ (5 : Int) ^ 2 + 1 := by decide
  have h13m : (13 : Int) ∣ (-5 : Int) ^ 2 + 1 := by decide
  have h5_α_plus : ¬ (5 : Int) ∣ α.a + 2 * α.b :=
    gaussian_prim_of_pm_nonzero isPrime_five h5s _ _
      (gaussian_pow_mod_nonzero isPrime_five h5s π r (by simp [π]))
      (gaussian_pow_mod_nonzero isPrime_five h5s ρ (r * u) (by simp [ρ]))
  have h13_α_minus : ¬ (13 : Int) ∣ α.a + (-5) * α.b :=
    gaussian_prim_of_pm_nonzero isPrime_thirteen h13m _ _
      (gaussian_pow_mod_nonzero isPrime_thirteen h13m π r (by simp [π]))
      (gaussian_pow_mod_nonzero isPrime_thirteen h13m ρ (r * u) (by simp [ρ]))
  have h5_β_minus : ¬ (5 : Int) ∣ β.a + (-2) * β.b :=
    gaussian_prim_of_pm_nonzero isPrime_five h5m _ _
      (gaussian_pow_mod_nonzero isPrime_five h5m (π.conj 0) (s * v) (by simp [π, QPair.conj]))
      (gaussian_pow_mod_nonzero isPrime_five h5m (ρ.conj 0) s (by simp [ρ, QPair.conj]))
  have h13_β_plus : ¬ (13 : Int) ∣ β.a + 5 * β.b :=
    gaussian_prim_of_pm_nonzero isPrime_thirteen h13s _ _
      (gaussian_pow_mod_nonzero isPrime_thirteen h13s (π.conj 0) (s * v) (by simp [π, QPair.conj]))
      (gaussian_pow_mod_nonzero isPrime_thirteen h13s (ρ.conj 0) s (by simp [ρ, QPair.conj]))
  have hα_not5 : ¬ 5 ∣ α.content := fun h5 =>
    h5_α_plus (Int.dvd_add
      (Int.dvd_trans (Int.ofNat_dvd.mpr h5) (Int.gcd_dvd_left _ _))
      (Int.dvd_mul_of_dvd_right (Int.dvd_trans (Int.ofNat_dvd.mpr h5) (Int.gcd_dvd_right _ _))))
  have hα_not13 : ¬ 13 ∣ α.content := fun h13 =>
    h13_α_minus (Int.dvd_add
      (Int.dvd_trans (Int.ofNat_dvd.mpr h13) (Int.gcd_dvd_left _ _))
      (Int.dvd_mul_of_dvd_right (Int.dvd_trans (Int.ofNat_dvd.mpr h13) (Int.gcd_dvd_right _ _))))
  have hβ_not5 : ¬ 5 ∣ β.content := fun h5 =>
    h5_β_minus (Int.dvd_add
      (Int.dvd_trans (Int.ofNat_dvd.mpr h5) (Int.gcd_dvd_left _ _))
      (Int.dvd_mul_of_dvd_right (Int.dvd_trans (Int.ofNat_dvd.mpr h5) (Int.gcd_dvd_right _ _))))
  have hβ_not13 : ¬ 13 ∣ β.content := fun h13 =>
    h13_β_plus (Int.dvd_add
      (Int.dvd_trans (Int.ofNat_dvd.mpr h13) (Int.gcd_dvd_left _ _))
      (Int.dvd_mul_of_dvd_right (Int.dvd_trans (Int.ofNat_dvd.mpr h13) (Int.gcd_dvd_right _ _))))
  have hα_prim : α.Primitive := gaussian_prim_of_norm_factors α r (r * u) hα_norm_raw hα_not5 hα_not13
  have hβ_prim : β.Primitive := gaussian_prim_of_norm_factors β (s * v) s hβ_norm_raw hβ_not5 hβ_not13
  -- Divisibility of product content by 5 and 13
  have h5_α_minus : (5 : Int) ∣ α.a + (-2) * α.b := by
    dsimp only [α]
    rw [gaussian_mul_mod_root]
    have hp1 : (5 : Int) ∣ (gaussianPow π r).a + (-2) * (gaussianPow π r).b :=
      gaussian_pow_mod_zero h5m π r (by omega) (by simp [π])
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hp1)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h5m))
  have h5_β_plus : (5 : Int) ∣ β.a + 2 * β.b := by
    dsimp only [β]
    rw [gaussian_mul_mod_root]
    have hp1 : (5 : Int) ∣ (gaussianPow (π.conj 0) (s * v)).a + 2 * (gaussianPow (π.conj 0) (s * v)).b :=
      gaussian_pow_mod_zero h5s (π.conj 0) (s * v) huv_pos (by simp [π, QPair.conj])
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hp1)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h5s))
  have h13_α_plus : (13 : Int) ∣ α.a + 5 * α.b := by
    dsimp only [α]
    rw [gaussian_mul_mod_root]
    have hp1 : (13 : Int) ∣ (gaussianPow ρ (r * u)).a + 5 * (gaussianPow ρ (r * u)).b :=
      gaussian_pow_mod_zero h13s ρ (r * u) (by omega) (by simp [ρ])
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hp1)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h13s))
  have h13_β_minus : (13 : Int) ∣ β.a + (-5) * β.b := by
    dsimp only [β]
    rw [gaussian_mul_mod_root]
    have hp1 : (13 : Int) ∣ (gaussianPow (ρ.conj 0) s).a + (-5) * (gaussianPow (ρ.conj 0) s).b :=
      gaussian_pow_mod_zero h13m (ρ.conj 0) s (by omega) (by simp [ρ, QPair.conj])
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hp1)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h13m))
  have h5_g : 5 ∣ g := by
    apply gaussian_dvd_content_of_pm (s := (2 : Int)) isPrime_five (by decide) (α.mul 0 1 β)
    · rw [gaussian_mul_mod_root]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h5_β_plus)
        (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h5s))
    · rw [gaussian_mul_mod_root]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left h5_α_minus)
        (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h5m))
  have h13_g : 13 ∣ g := by
    apply gaussian_dvd_content_of_pm (s := (5 : Int)) isPrime_thirteen (by decide) (α.mul 0 1 β)
    · rw [gaussian_mul_mod_root]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left h13_α_plus)
        (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h13s))
    · rw [gaussian_mul_mod_root]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h13_β_minus)
        (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h13m))
  have hα_ne : α.norm 0 1 ≠ 0 := by
    rw [hα_norm_raw]; exact Int.mul_ne_zero (int_pow_ne_zero _ (by decide)) (int_pow_ne_zero _ (by decide))
  have hβ_ne : β.norm 0 1 ≠ 0 := by
    rw [hβ_norm_raw]; exact Int.mul_ne_zero (int_pow_ne_zero _ (by decide)) (int_pow_ne_zero _ (by decide))
  have hγ_ne : (α.mul 0 1 β) ≠ QPair.zero := mul_ne_zero_of_norms_ne_zero hα_ne hβ_ne
  have hg_ne : g ≠ 0 := Nat.ne_of_gt (QPair.content_pos_of_ne_zero hγ_ne)
  have h5_not0 : natVal 5 g ≠ 0 := by
    have hge := (pow_dvd_iff_le_natVal isPrime_five.two_le hg_ne).mp (by rw [Nat.pow_one]; exact h5_g)
    omega
  have h13_not0 : natVal 13 g ≠ 0 := by
    have hge := (pow_dvd_iff_le_natVal isPrime_thirteen.two_le hg_ne).mp (by rw [Nat.pow_one]; exact h13_g)
    omega
  have hv5_α : intVal 5 (α.norm 0 1) = r := by
    rw [hα_norm_raw, intVal_mul isPrime_five (int_pow_ne_zero _ (by decide)) (int_pow_ne_zero _ (by decide))]
    have h1 : intVal 5 ((5 : Int) ^ r) = r := by simp [intVal, natVal_prime_pow isPrime_five]
    have h2 : intVal 5 ((13 : Int) ^ (r * u)) = 0 := by
      simp only [intVal, Int.natAbs_pow]; exact natVal_of_not_dvd (nat_pow_ne_zero _ (by decide)) (fun hd => by
        have := isPrime_five.dvd_pow hd; revert this; decide)
    rw [h1, h2, Nat.add_zero]
  have hv5_β : intVal 5 (β.norm 0 1) = s * v := by
    rw [hβ_norm_raw, intVal_mul isPrime_five (int_pow_ne_zero _ (by decide)) (int_pow_ne_zero _ (by decide))]
    have h1 : intVal 5 ((5 : Int) ^ (s * v)) = s * v := by simp [intVal, natVal_prime_pow isPrime_five]
    have h2 : intVal 5 ((13 : Int) ^ s) = 0 := by
      simp only [intVal, Int.natAbs_pow]; exact natVal_of_not_dvd (nat_pow_ne_zero _ (by decide)) (fun hd => by
        have := isPrime_five.dvd_pow hd; revert this; decide)
    rw [h1, h2, Nat.add_zero]
  have hv13_α : intVal 13 (α.norm 0 1) = r * u := by
    rw [hα_norm_raw, intVal_mul isPrime_thirteen (int_pow_ne_zero _ (by decide)) (int_pow_ne_zero _ (by decide))]
    have h1 : intVal 13 ((5 : Int) ^ r) = 0 := by
      simp only [intVal, Int.natAbs_pow]; exact natVal_of_not_dvd (nat_pow_ne_zero _ (by decide)) (fun hd => by
        have := isPrime_thirteen.dvd_pow hd; revert this; decide)
    have h2 : intVal 13 ((13 : Int) ^ (r * u)) = r * u := by simp [intVal, natVal_prime_pow isPrime_thirteen]
    rw [h1, h2, Nat.zero_add]
  have hv13_β : intVal 13 (β.norm 0 1) = s := by
    rw [hβ_norm_raw, intVal_mul isPrime_thirteen (int_pow_ne_zero _ (by decide)) (int_pow_ne_zero _ (by decide))]
    have h1 : intVal 13 ((5 : Int) ^ (s * v)) = 0 := by
      simp only [intVal, Int.natAbs_pow]; exact natVal_of_not_dvd (nat_pow_ne_zero _ (by decide)) (fun hd => by
        have := isPrime_thirteen.dvd_pow hd; revert this; decide)
    have h2 : intVal 13 ((13 : Int) ^ s) = s := by simp [intVal, natVal_prime_pow isPrime_thirteen]
    rw [h1, h2, Nat.zero_add]
  have hg5 : natVal 5 g = r := by
    have hdich := local_valuation_dichotomy 0 1 α.a α.b β.a β.b 5 isPrime_five
      hα_prim hβ_prim (by simp [disc]) hα_ne hβ_ne
    change natVal 5 g = 0 ∨ natVal 5 g = min (intVal 5 (α.norm 0 1)) (intVal 5 (β.norm 0 1)) at hdich
    rcases hdich with h0 | hmin
    · exact False.elim (h5_not0 h0)
    · rw [hmin, hv5_α, hv5_β, Nat.min_eq_left hv_ge]
  have hg13 : natVal 13 g = s := by
    have hdich := local_valuation_dichotomy 0 1 α.a α.b β.a β.b 13 isPrime_thirteen
      hα_prim hβ_prim (by simp [disc]) hα_ne hβ_ne
    change natVal 13 g = 0 ∨ natVal 13 g = min (intVal 13 (α.norm 0 1)) (intVal 13 (β.norm 0 1)) at hdich
    rcases hdich with h0 | hmin
    · exact False.elim (h13_not0 h0)
    · rw [hmin, hv13_α, hv13_β, Nat.min_eq_right hu_ge]
  have hg_eq : g = 5 ^ r * 13 ^ s := by
    have htarget_ne : 5 ^ r * 13 ^ s ≠ 0 :=
      Nat.mul_ne_zero (nat_pow_ne_zero _ (by decide)) (nat_pow_ne_zero _ (by decide))
    apply eq_of_natVal_eq hg_ne htarget_ne
    intro q hq
    rw [natVal_mul hq (nat_pow_ne_zero _ (by decide)) (nat_pow_ne_zero _ (by decide)),
        natVal_pow hq (by decide), natVal_pow hq (by decide)]
    by_cases hq5 : q = 5
    · subst hq5; rw [hg5, natVal_prime_self isPrime_five, natVal_of_not_dvd (by decide) (by decide)]; omega
    · by_cases hq13 : q = 13
      · subst hq13; rw [hg13, natVal_of_not_dvd (by decide) (by decide), natVal_prime_self isPrime_thirteen]; omega
      · have hnot5 : ¬ q ∣ 5 := fun hd => hq5 (hq.eq_of_dvd isPrime_five hd)
        have hnot13 : ¬ q ∣ 13 := fun hd => hq13 (hq.eq_of_dvd isPrime_thirteen hd)
        have hnotg : ¬ q ∣ g := by
          intro hqg
          have hqa : (q : Int) ∣ (α.mul 0 1 β).a := Int.dvd_trans (Int.ofNat_dvd.mpr hqg) (Int.gcd_dvd_left _ _)
          have hqb : (q : Int) ∣ (α.mul 0 1 β).b := Int.dvd_trans (Int.ofNat_dvd.mpr hqg) (Int.gcd_dvd_right _ _)
          have hqn : (q : Int) ∣ (α.mul 0 1 β).norm 0 1 := by
            change (q : Int) ∣ (α.mul 0 1 β).a ^ 2 + 0 * (α.mul 0 1 β).a * (α.mul 0 1 β).b + 1 * (α.mul 0 1 β).b ^ 2
            rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.one_mul,
                Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_left hqa) (Int.dvd_mul_of_dvd_left hqb)
          rw [QPair.norm_mul] at hqn
          have hqα : (q : Int) ∣ α.norm 0 1 := by
            rcases hq.dvd_mul_int hqn with ha | hb
            · exact ha
            · rw [hβ_norm_raw] at hb
              rcases hq.dvd_mul_int hb with h5p | h13p
              · exact False.elim (hnot5 (Int.ofNat_dvd.mp (hq.dvd_pow_int h5p)))
              · exact False.elim (hnot13 (Int.ofNat_dvd.mp (hq.dvd_pow_int h13p)))
          rw [hα_norm_raw] at hqα
          rcases hq.dvd_mul_int hqα with h5p | h13p
          · exact hnot5 (Int.ofNat_dvd.mp (hq.dvd_pow_int h5p))
          · exact hnot13 (Int.ofNat_dvd.mp (hq.dvd_pow_int h13p))
        rw [natVal_of_not_dvd hg_ne hnotg, natVal_of_not_dvd (by decide) hnot5,
            natVal_of_not_dvd (by decide) hnot13]
        simp
  have hd_pow : (5 ^ (r / Nat.gcd r s) * 13 ^ (s / Nat.gcd r s)) ^ Nat.gcd r s = g := by
    rw [hg_eq, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.div_mul_cancel (Nat.gcd_dvd_left r s),
        Nat.div_mul_cancel (Nat.gcd_dvd_right r s)]
  refine ⟨hα_prim, hβ_prim, hα_norm, hβ_norm, hg_eq, hd_pow, ?_⟩
  intro e w he hw
  have hw_ne : w ≠ 0 := by
    intro hw0; subst hw0
    rw [Nat.zero_pow (by omega)] at hw
    exact hg_ne hw.symm
  have hvw5 := congrArg (natVal 5) hw
  rw [natVal_pow isPrime_five hw_ne, hg5] at hvw5
  have hvw13 := congrArg (natVal 13) hw
  rw [natVal_pow isPrime_thirteen hw_ne, hg13] at hvw13
  exact Nat.dvd_gcd ⟨natVal 5 w, hvw5.symm⟩ ⟨natVal 13 w, hvw13.symm⟩

end QuadraticPowerContent
