import QuadraticPowerContentAbstract.AbstractC0Exact
import QuadraticPowerContent.ConductorBound

/-!
# S1-E C1 Sharpness Transport, Universal Arbitrary-Norm Sharpness, and Non-Vacuity

Addresses `R2-F02` and `P5` non-vacuity without expanding mathematical scope:
* **Part A**: Transports all 7 documented `ConductorBound.lean` symbolic sharpness families into
  quadratic number-field orders `quadraticOrder K (p ^ h)`, preserving every exact equality.
  Notice the `k`-th power norm sharpness family (`abstract_C1_sharpness_kth_power_family`) is
  proved only for the split prime `p = 5` in `ℚ(i)` (orders with `QIntBasis (𝓞 K) 0 1`) and is
  NOT claimed for arbitrary fixed `(K, f, p, k)`.
* **Part B (`abstract_C1_sharpness_universal`)**: Proves universal sharpness of the `C1` endpoint
  bound `min t (M - t) = v_p(f)` for arbitrary fixed quadratic number field `K`, arbitrary
  conductor `1 ≤ f`, and arbitrary rational prime `p` using primitive (arbitrary-norm) elements
  of `quadraticOrder K f`.
* **Part C**: Explicit `QuadField T D := AdjoinRoot (quadPoly T D)` construction proving
  `finrank ℚ = 2`, explicit `QIntBasis (𝓞 (QuadField T D)) T D` under `MaximalOrder T D`, and
  5 concrete non-vacuity witnesses (`ℚ(i)`, `ℚ(√(-3))`, `ℚ(√(-7))`, `ℚ(√(-2))`, `ℚ(√(-5))`).

Contains no custom axioms, no incomplete proofs, and no global, scoped, or local typeclass instances.
-/

namespace QuadraticPowerContentAbstract

open QuadraticPowerContent
open scoped NumberField Polynomial

section SharpnessHelpers

private theorem order_ofCoord_isPrimitive {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) {a b : ℤ}
    (hp : (⟨a, b⟩ : QPair).Primitive) :
    IsPrimitive ((B.orderBasis hf).ofCoord ⟨a, b⟩) := by
  rw [isPrimitive_iff_coord_primitive (B.orderBasis hf).basis]
  have ha : (B.orderBasis hf).basis.repr ((B.orderBasis hf).ofCoord ⟨a, b⟩) 0 = a :=
    congrArg QPair.a ((B.orderBasis hf).coord_ofCoord ⟨a, b⟩)
  have hb : (B.orderBasis hf).basis.repr ((B.orderBasis hf).ofCoord ⟨a, b⟩) 1 = b :=
    congrArg QPair.b ((B.orderBasis hf).coord_ofCoord ⟨a, b⟩)
  rw [ha, hb]
  exact hp

private theorem order_ne_zero_of_norm_ne_zero {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f)
    {x : quadraticOrder K f} (hN : Algebra.norm ℤ x ≠ 0) : x ≠ 0 := by
  intro h0
  subst h0
  apply hN
  rw [(B.orderBasis hf).norm_eq_qNorm 0, QIntBasis.coord_zero]
  simp [QPair.zero, QPair.norm, qNorm]

private theorem pow_factorization_self {p h : ℕ} (hp : p.Prime) :
    (p ^ h).factorization p = h :=
  Nat.factorization_pow_self hp

private theorem pow_div_self_eq_one {p h : ℕ} (hp : p.Prime) :
    p ^ h / p ^ h = 1 :=
  Nat.div_self (pow_pos hp.pos h)

end SharpnessHelpers

/-! ### Part A — Documented `ConductorBound.lean` Sharpness Families in `quadraticOrder K (p ^ h)` -/

section DocumentedSharpnessFamilies

/-- **C1 Split `p = 5` Sharpness Family in `quadraticOrder K (5 ^ h)` (`h ≥ 1, L ≥ 1`)**:
Transports `C1_sharpness_split_five_family` into any quadratic field with `B : QIntBasis (𝓞 K) 0 1`,
preserving every exact equality (`N(α) = 5^(2h+L)`, `t = h`, `min t (M - t) = h`). -/
theorem abstract_C1_sharpness_split_five_family {K : Type*} [Field K] [NumberField K]
    (B : QIntBasis (𝓞 K) 0 1) {h L : ℕ} (hh : 1 ≤ h) (hL : 1 ≤ L) :
    let hf : 1 ≤ 5 ^ h := Nat.one_le_pow h 5 (by decide)
    let B' := B.orderBasis hf
    let z := gaussianPow ⟨2, 1⟩ L
    let α : quadraticOrder K (5 ^ h) := B'.ofCoord ⟨(5 : ℤ) ^ h * z.a, z.b⟩
    IsPrimitive α ∧
    Algebra.norm ℤ α = (5 : ℤ) ^ (2 * h + L) ∧
    (Algebra.norm ℤ α).natAbs.factorization 5 = 2 * h + L ∧
    ringContentVal 5 (α * α) = h ∧
    min (ringContentVal 5 (α * α))
      ((Algebra.norm ℤ α).natAbs.factorization 5 - ringContentVal 5 (α * α)) = h := by
  intro hf B' z α
  have hsh := C1_sharpness_split_five_family h L hh hL
  dsimp only at hsh
  have hp5 : Nat.Prime 5 := by decide
  have hf5 : (5 ^ h).factorization 5 = h := pow_factorization_self hp5
  have hcoord : B'.coord α = ⟨(5 : ℤ) ^ h * z.a, z.b⟩ := B'.coord_ofCoord _
  have ha0 : B'.basis.repr α 0 = (5 : ℤ) ^ h * z.a := congrArg QPair.a hcoord
  have hb0 : B'.basis.repr α 1 = z.b := congrArg QPair.b hcoord
  have hnorm : Algebra.norm ℤ α = (5 : ℤ) ^ (2 * h + L) := by
    rw [adapted_coord_norm_eq B (p := 5) hf α, hf5, pow_div_self_eq_one hp5, ha0, hb0]
    simpa [one_mul] using hsh.2.1
  have hnorm_ne : Algebra.norm ℤ α ≠ 0 := by
    rw [hnorm]; exact pow_ne_zero _ (by decide)
  have hvalN : (Algebra.norm ℤ α).natAbs.factorization 5 = 2 * h + L := by
    rw [← intVal_eq_natAbs_factorization hp5 hnorm_ne, hnorm, ← hsh.2.1]
    exact hsh.2.2.1
  have hmul_ne : α * α ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hnorm_ne hnorm_ne
  have hcontent : ringContentVal 5 (α * α) = h := by
    rw [adapted_coord_content_eq B hf hp5 hmul_ne, hf5, pow_div_self_eq_one hp5, ha0, hb0]
    simpa [one_mul] using hsh.2.2.2.1
  refine ⟨order_ofCoord_isPrimitive B hf hsh.1, hnorm, hvalN, hcontent, ?_⟩
  have hmin := hsh.2.2.2.2
  rw [hsh.2.2.2.1, hsh.2.2.1] at hmin
  rw [hcontent, hvalN]
  exact hmin

/-- **C1 Split `p = 5` Right-Endpoint Sharpness in `quadraticOrder K (5 ^ h)` (`h ≥ 1, L ≥ 1`)**:
Transports `C1_sharpness_split_five_right_endpoint`, realizing `M = 2*h + L` and `t = h + L = M - h`. -/
theorem abstract_C1_sharpness_split_five_right_endpoint {K : Type*} [Field K] [NumberField K]
    (B : QIntBasis (𝓞 K) 0 1) {h L : ℕ} (hh : 1 ≤ h) (hL : 1 ≤ L) :
    let hf : 1 ≤ 5 ^ h := Nat.one_le_pow h 5 (by decide)
    let B' := B.orderBasis hf
    let z1 := gaussianPow ⟨2, 1⟩ L
    let z2 := gaussianPow ⟨2, 1⟩ (L + 1)
    let α : quadraticOrder K (5 ^ h) := B'.ofCoord ⟨(5 : ℤ) ^ h * z1.a, z1.b⟩
    let β : quadraticOrder K (5 ^ h) := B'.ofCoord ⟨(5 : ℤ) ^ h * z2.a, -z2.b⟩
    IsPrimitive α ∧ IsPrimitive β ∧
    (Algebra.norm ℤ α).natAbs.factorization 5 = 2 * h + L ∧
    (Algebra.norm ℤ β).natAbs.factorization 5 = 2 * h + L + 1 ∧
    min ((Algebra.norm ℤ α).natAbs.factorization 5)
      ((Algebra.norm ℤ β).natAbs.factorization 5) = 2 * h + L ∧
    ringContentVal 5 (α * β) = h + L ∧
    min (ringContentVal 5 (α * β))
      (min ((Algebra.norm ℤ α).natAbs.factorization 5)
        ((Algebra.norm ℤ β).natAbs.factorization 5) - ringContentVal 5 (α * β)) = h := by
  intro hf B' z1 z2 α β
  have hsh := C1_sharpness_split_five_right_endpoint h L hh hL
  dsimp only at hsh
  have hp5 : Nat.Prime 5 := by decide
  have hf5 : (5 ^ h).factorization 5 = h := pow_factorization_self hp5
  have ha0 : B'.basis.repr α 0 = (5 : ℤ) ^ h * z1.a := congrArg QPair.a (B'.coord_ofCoord _)
  have hb0 : B'.basis.repr α 1 = z1.b := congrArg QPair.b (B'.coord_ofCoord _)
  have hc0 : B'.basis.repr β 0 = (5 : ℤ) ^ h * z2.a := congrArg QPair.a (B'.coord_ofCoord _)
  have hd0 : B'.basis.repr β 1 = -z2.b := congrArg QPair.b (B'.coord_ofCoord _)
  have hnormA : Algebra.norm ℤ α = adaptedNorm 5 h 0 1 ((5 : ℤ) ^ h * z1.a) z1.b := by
    rw [adapted_coord_norm_eq B (p := 5) hf α, hf5, pow_div_self_eq_one hp5, ha0, hb0]; simp
  have hnormB : Algebra.norm ℤ β = adaptedNorm 5 h 0 1 ((5 : ℤ) ^ h * z2.a) (-z2.b) := by
    rw [adapted_coord_norm_eq B (p := 5) hf β, hf5, pow_div_self_eq_one hp5, hc0, hd0]; simp
  have hAne : Algebra.norm ℤ α ≠ 0 := by
    intro h0
    have := hsh.2.2.1
    rw [← hnormA, h0, intVal_zero] at this
    omega
  have hBne : Algebra.norm ℤ β ≠ 0 := by
    intro h0
    have := hsh.2.2.2.1
    rw [← hnormB, h0, intVal_zero] at this
    omega
  have hvA : (Algebra.norm ℤ α).natAbs.factorization 5 = 2 * h + L := by
    rw [← intVal_eq_natAbs_factorization hp5 hAne, hnormA]
    exact hsh.2.2.1
  have hvB : (Algebra.norm ℤ β).natAbs.factorization 5 = 2 * h + L + 1 := by
    rw [← intVal_eq_natAbs_factorization hp5 hBne, hnormB]
    exact hsh.2.2.2.1
  have hmul_ne : α * β ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hAne hBne
  have hcontent : ringContentVal 5 (α * β) = h + L := by
    rw [adapted_coord_content_eq B hf hp5 hmul_ne, hf5, pow_div_self_eq_one hp5, ha0, hb0, hc0, hd0]
    simpa [one_mul] using hsh.2.2.2.2.2.1
  have hM_eq : min ((Algebra.norm ℤ α).natAbs.factorization 5)
      ((Algebra.norm ℤ β).natAbs.factorization 5) = 2 * h + L := by
    rw [hvA, hvB]; exact Nat.min_eq_left (by omega)
  refine ⟨order_ofCoord_isPrimitive B hf hsh.1, order_ofCoord_isPrimitive B hf hsh.2.1,
    hvA, hvB, hM_eq, hcontent, ?_⟩
  rw [hM_eq, hcontent, Nat.min_eq_right (by omega)]
  omega

/-- **C1 Split `p = 5` `k`-th Power Norm Sharpness & `F0` Witness in `quadraticOrder K (5 ^ h)`**:
Transports `C1_sharpness_kth_power_family` (`h ≥ 1, k ≥ 2`), including the `F0` non-`k`-th-power
content counterexample at `h = 1` in terms of intrinsic `ringContent (α * α)`. -/
theorem abstract_C1_sharpness_kth_power_family {K : Type*} [Field K] [NumberField K]
    (B : QIntBasis (𝓞 K) 0 1) {h k : ℕ} (hh : 1 ≤ h) (hk : 2 ≤ k) :
    let L := k - (2 * h) % k
    let m := 2 * h / k + 1
    let hf : 1 ≤ 5 ^ h := Nat.one_le_pow h 5 (by decide)
    let B' := B.orderBasis hf
    let z := gaussianPow ⟨2, 1⟩ L
    let α : quadraticOrder K (5 ^ h) := B'.ofCoord ⟨(5 : ℤ) ^ h * z.a, z.b⟩
    IsPrimitive α ∧
    Algebra.norm ℤ α = ((5 : ℤ) ^ m) ^ k ∧
    ringContentVal 5 (α * α) = h ∧
    min (ringContentVal 5 (α * α))
      ((Algebra.norm ℤ α).natAbs.factorization 5 - ringContentVal 5 (α * α)) = h ∧
    (h = 1 → ¬ ∃ w : ℕ, w ^ k = ringContent (α * α)) := by
  intro L m hf B' z α
  have hsh := C1_sharpness_kth_power_family h k hh hk
  dsimp only at hsh
  have hp5 : Nat.Prime 5 := by decide
  have hf5 : (5 ^ h).factorization 5 = h := pow_factorization_self hp5
  have ha0 : B'.basis.repr α 0 = (5 : ℤ) ^ h * z.a := congrArg QPair.a (B'.coord_ofCoord _)
  have hb0 : B'.basis.repr α 1 = z.b := congrArg QPair.b (B'.coord_ofCoord _)
  have hnorm : Algebra.norm ℤ α = ((5 : ℤ) ^ m) ^ k := by
    rw [adapted_coord_norm_eq B (p := 5) hf α, hf5, pow_div_self_eq_one hp5, ha0, hb0]
    simpa [one_mul] using hsh.2.1
  have hnorm_ne : Algebra.norm ℤ α ≠ 0 := by
    rw [hnorm]; exact pow_ne_zero _ (pow_ne_zero _ (by decide))
  have hmul_ne : α * α ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hnorm_ne hnorm_ne
  have hcontent : ringContentVal 5 (α * α) = h := by
    rw [adapted_coord_content_eq B hf hp5 hmul_ne, hf5, pow_div_self_eq_one hp5, ha0, hb0]
    simpa [one_mul] using hsh.2.2.1
  have hrc_eq : ringContent (α * α) =
      Int.gcd (adaptedX 5 h 1 ((5 : ℤ) ^ h * z.a) z.b ((5 : ℤ) ^ h * z.a) z.b)
        (adaptedY 5 h 0 ((5 : ℤ) ^ h * z.a) z.b ((5 : ℤ) ^ h * z.a) z.b) := by
    rw [ringContent_eq_coord_content B'.basis (α * α)]
    have hmul := B'.coord_mul α α
    have hx := congrArg QPair.a hmul
    have hy := congrArg QPair.b hmul
    dsimp only [QIntBasis.coord, QPair.mul] at hx hy
    rw [hx, hy, ha0, hb0]
    dsimp only [adaptedX, adaptedY]
    have hp5z : ((5 ^ h : ℕ) : ℤ) ^ 2 = (5 : ℤ) ^ (2 * h) := by
      push_cast; rw [← pow_mul, Nat.mul_comm]
    rw [hp5z]
    simp
  refine ⟨order_ofCoord_isPrimitive B hf hsh.1, hnorm, hcontent, ?_, ?_⟩
  · have hvalN : (Algebra.norm ℤ α).natAbs.factorization 5 =
        intVal 5 (adaptedNorm 5 h 0 1 ((5 : ℤ) ^ h * z.a) z.b) := by
      rw [← intVal_eq_natAbs_factorization hp5 hnorm_ne,
        adapted_coord_norm_eq B (p := 5) hf α, hf5, pow_div_self_eq_one hp5, ha0, hb0]
      simp
    have hmin := hsh.2.2.2.1
    rw [hsh.2.2.1] at hmin
    rw [hcontent, hvalN]
    exact hmin
  · intro hh1 ⟨w, hw⟩
    rw [hrc_eq] at hw
    exact hsh.2.2.2.2 hh1 ⟨w, hw⟩

/-- **C1 Inert Prime `p = 2` Sharpness Family in `quadraticOrder K (2 ^ h)` (`h ≥ 1`)**:
Transports `C1_sharpness_inert_two` into any quadratic field with `B : QIntBasis (𝓞 K) 1 1`. -/
theorem abstract_C1_sharpness_inert_two {K : Type*} [Field K] [NumberField K]
    (B : QIntBasis (𝓞 K) 1 1) {h : ℕ} (hh : 1 ≤ h) :
    let hf : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
    let B' := B.orderBasis hf
    let α : quadraticOrder K (2 ^ h) := B'.ofCoord ⟨0, 1⟩
    LocallyMaximalAt 1 1 2 ∧
    IsPrimitive α ∧
    Algebra.norm ℤ α = (2 : ℤ) ^ (2 * h) ∧
    (Algebra.norm ℤ α).natAbs.factorization 2 = 2 * h ∧
    ringContentVal 2 (α * α) = h ∧
    min (ringContentVal 2 (α * α))
      ((Algebra.norm ℤ α).natAbs.factorization 2 - ringContentVal 2 (α * α)) = h := by
  intro hf B' α
  have hsh := C1_sharpness_inert_two h hh
  dsimp only at hsh
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hf2 : (2 ^ h).factorization 2 = h := pow_factorization_self hp2
  have ha0 : B'.basis.repr α 0 = 0 := congrArg QPair.a (B'.coord_ofCoord _)
  have hb0 : B'.basis.repr α 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hnorm : Algebra.norm ℤ α = (2 : ℤ) ^ (2 * h) := by
    rw [adapted_coord_norm_eq B (p := 2) hf α, hf2, pow_div_self_eq_one hp2, ha0, hb0]
    simpa [one_mul] using hsh.2.2.1
  have hnorm_ne : Algebra.norm ℤ α ≠ 0 := by
    rw [hnorm]; exact pow_ne_zero _ (by decide)
  have hvalN : (Algebra.norm ℤ α).natAbs.factorization 2 = 2 * h := by
    rw [← intVal_eq_natAbs_factorization hp2 hnorm_ne, hnorm, ← hsh.2.2.1]
    exact hsh.2.2.2.1
  have hmul_ne : α * α ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hnorm_ne hnorm_ne
  have hcontent : ringContentVal 2 (α * α) = h := by
    rw [adapted_coord_content_eq B hf hp2 hmul_ne, hf2, pow_div_self_eq_one hp2, ha0, hb0]
    simpa [one_mul] using hsh.2.2.2.2.1
  refine ⟨hsh.1, order_ofCoord_isPrimitive B hf hsh.2.1, hnorm, hvalN, hcontent, ?_⟩
  rw [hcontent, hvalN]
  exact Nat.min_eq_left (by omega)

/-- **C1 Unramified Inert General Sharpness Family in `quadraticOrder K (p ^ h)`**:
Transports `C1_sharpness_inert_general` whenever `B : QIntBasis (𝓞 K) T₀ D₀` satisfies
`p ∤ T₀`, `p ∤ D₀`, and `p ∤ disc T₀ D₀`. -/
theorem abstract_C1_sharpness_inert_general {K : Type*} [Field K] [NumberField K]
    {T₀ D₀ : ℤ} (B : QIntBasis (𝓞 K) T₀ D₀) {p h : ℕ} (hp : p.Prime) (hh : 1 ≤ h)
    (ht0 : ¬ (p : ℤ) ∣ T₀) (hd0 : ¬ (p : ℤ) ∣ D₀) (hdisc : ¬ (p : ℤ) ∣ disc T₀ D₀) :
    let hf : 1 ≤ p ^ h := Nat.one_le_pow h p hp.pos
    let B' := B.orderBasis hf
    let α : quadraticOrder K (p ^ h) := B'.ofCoord ⟨0, 1⟩
    LocallyMaximalAt T₀ D₀ p ∧
    IsPrimitive α ∧
    (Algebra.norm ℤ α).natAbs.factorization p = 2 * h ∧
    ringContentVal p (α * α) = h ∧
    min (ringContentVal p (α * α))
      ((Algebra.norm ℤ α).natAbs.factorization p - ringContentVal p (α * α)) = h := by
  intro hf B' α
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hsh := C1_sharpness_inert_general p h T₀ D₀ hp_is hh ht0 hd0 hdisc
  dsimp only at hsh
  have hfp : (p ^ h).factorization p = h := pow_factorization_self hp
  have ha0 : B'.basis.repr α 0 = 0 := congrArg QPair.a (B'.coord_ofCoord _)
  have hb0 : B'.basis.repr α 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hnorm : Algebra.norm ℤ α = adaptedNorm p h T₀ D₀ 0 1 := by
    rw [adapted_coord_norm_eq B (p := p) hf α, hfp, pow_div_self_eq_one hp, ha0, hb0]; simp
  have hnorm_ne : Algebra.norm ℤ α ≠ 0 := by
    intro h0
    have := hsh.2.2.1
    rw [← hnorm, h0, intVal_zero] at this
    omega
  have hvA : (Algebra.norm ℤ α).natAbs.factorization p = 2 * h := by
    rw [← intVal_eq_natAbs_factorization hp hnorm_ne, hnorm]
    exact hsh.2.2.1
  have hmul_ne : α * α ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hnorm_ne hnorm_ne
  have hcontent : ringContentVal p (α * α) = h := by
    rw [adapted_coord_content_eq B hf hp hmul_ne, hfp, pow_div_self_eq_one hp, ha0, hb0]
    simpa [one_mul] using hsh.2.2.2.1
  refine ⟨hsh.1, order_ofCoord_isPrimitive B hf hsh.2.1, hvA, hcontent, ?_⟩
  rw [hcontent, hvA]
  exact Nat.min_eq_left (by omega)

/-- **C1 Inert Prime `p = 3` Sharpness Family in `quadraticOrder K (3 ^ h)` (`h ≥ 1`)**:
Transports `C1_sharpness_inert_three` into any quadratic field with `B : QIntBasis (𝓞 K) 1 2`. -/
theorem abstract_C1_sharpness_inert_three {K : Type*} [Field K] [NumberField K]
    (B : QIntBasis (𝓞 K) 1 2) {h : ℕ} (hh : 1 ≤ h) :
    let hf : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by decide)
    let B' := B.orderBasis hf
    let α : quadraticOrder K (3 ^ h) := B'.ofCoord ⟨0, 1⟩
    LocallyMaximalAt 1 2 3 ∧
    IsPrimitive α ∧
    (Algebra.norm ℤ α).natAbs.factorization 3 = 2 * h ∧
    ringContentVal 3 (α * α) = h ∧
    min (ringContentVal 3 (α * α))
      ((Algebra.norm ℤ α).natAbs.factorization 3 - ringContentVal 3 (α * α)) = h := by
  exact abstract_C1_sharpness_inert_general B (by decide) hh
    (by decide) (by decide) (by simp [disc])

/-- **C1 Ramified All-Primes Sharpness Family in `quadraticOrder K (p ^ h)` (All `p`, Including Wild `p = 2`)**:
Transports `C1_sharpness_ramified_all_primes` into any quadratic field with
`B : QIntBasis (𝓞 K) 0 (p : ℤ)`. -/
theorem abstract_C1_sharpness_ramified_all_primes {K : Type*} [Field K] [NumberField K]
    {p h : ℕ} (B : QIntBasis (𝓞 K) 0 (p : ℤ)) (hp : p.Prime) (hh : 1 ≤ h) :
    let hf : 1 ≤ p ^ h := Nat.one_le_pow h p hp.pos
    let B' := B.orderBasis hf
    let α : quadraticOrder K (p ^ h) := B'.ofCoord ⟨0, 1⟩
    let β : quadraticOrder K (p ^ h) := B'.ofCoord ⟨(p : ℤ) ^ h, 1⟩
    LocallyMaximalAt 0 (p : ℤ) p ∧
    IsPrimitive α ∧ IsPrimitive β ∧
    (Algebra.norm ℤ α).natAbs.factorization p = 2 * h + 1 ∧
    (Algebra.norm ℤ β).natAbs.factorization p = 2 * h ∧
    min ((Algebra.norm ℤ α).natAbs.factorization p)
      ((Algebra.norm ℤ β).natAbs.factorization p) = 2 * h ∧
    ringContentVal p (α * β) = h ∧
    min (ringContentVal p (α * β))
      (min ((Algebra.norm ℤ α).natAbs.factorization p)
        ((Algebra.norm ℤ β).natAbs.factorization p) - ringContentVal p (α * β)) = h := by
  intro hf B' α β
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hsh := C1_sharpness_ramified_all_primes p h hp_is hh
  dsimp only at hsh
  have hfp : (p ^ h).factorization p = h := pow_factorization_self hp
  have ha0 : B'.basis.repr α 0 = 0 := congrArg QPair.a (B'.coord_ofCoord _)
  have hb0 : B'.basis.repr α 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hc0 : B'.basis.repr β 0 = (p : ℤ) ^ h := congrArg QPair.a (B'.coord_ofCoord _)
  have hd0 : B'.basis.repr β 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hnormA : Algebra.norm ℤ α = adaptedNorm p h 0 (p : ℤ) 0 1 := by
    rw [adapted_coord_norm_eq B (p := p) hf α, hfp, pow_div_self_eq_one hp, ha0, hb0]; simp
  have hnormB : Algebra.norm ℤ β = adaptedNorm p h 0 (p : ℤ) ((p : ℤ) ^ h) 1 := by
    rw [adapted_coord_norm_eq B (p := p) hf β, hfp, pow_div_self_eq_one hp, hc0, hd0]; simp
  have hAne : Algebra.norm ℤ α ≠ 0 := by
    intro h0
    have := hsh.2.2.2.1
    rw [← hnormA, h0, intVal_zero] at this
    omega
  have hBne : Algebra.norm ℤ β ≠ 0 := by
    intro h0
    have := hsh.2.2.2.2.1
    rw [← hnormB, h0, intVal_zero] at this
    omega
  have hvA : (Algebra.norm ℤ α).natAbs.factorization p = 2 * h + 1 := by
    rw [← intVal_eq_natAbs_factorization hp hAne, hnormA]
    exact hsh.2.2.2.1
  have hvB : (Algebra.norm ℤ β).natAbs.factorization p = 2 * h := by
    rw [← intVal_eq_natAbs_factorization hp hBne, hnormB]
    exact hsh.2.2.2.2.1
  have hmul_ne : α * β ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hAne hBne
  have hcontent : ringContentVal p (α * β) = h := by
    rw [adapted_coord_content_eq B hf hp hmul_ne, hfp, pow_div_self_eq_one hp, ha0, hb0, hc0, hd0]
    simpa [one_mul] using hsh.2.2.2.2.2.2.1
  have hM_eq : min ((Algebra.norm ℤ α).natAbs.factorization p)
      ((Algebra.norm ℤ β).natAbs.factorization p) = 2 * h := by
    rw [hvA, hvB]; exact Nat.min_eq_right (by omega)
  refine ⟨hsh.1, order_ofCoord_isPrimitive B hf hsh.2.1, order_ofCoord_isPrimitive B hf hsh.2.2.1,
    hvA, hvB, hM_eq, hcontent, ?_⟩
  rw [hM_eq, hcontent, show 2 * h - h = h by omega, Nat.min_self]

end DocumentedSharpnessFamilies

/-! ### Part B — Universal `C1` Sharpness for Arbitrary Fixed `(K, f, p)` (Arbitrary Norms) -/

section UniversalSharpness

private theorem intVal_pow_self {p k : ℕ} (hp : p.Prime) :
    intVal p ((p : ℤ) ^ k) = k := by
  simp only [intVal, Int.natAbs_pow, Int.natAbs_natCast]
  exact natVal_prime_pow ((isPrime_iff_natPrime p).mpr hp)

private theorem intVal_mul_of_not_dvd {p k : ℕ} (hp : p.Prime) {z : ℤ}
    (hz : ¬ (p : ℤ) ∣ z) :
    intVal p ((p : ℤ) ^ k * z) = k := by
  have hz_ne : z ≠ 0 := fun h0 => hz (by rw [h0]; exact dvd_zero _)
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  rw [intVal_mul hp_is hpk_ne hz_ne, intVal_pow_self hp,
    (intVal_eq_zero_iff hp.two_le hz_ne).mpr hz, Nat.add_zero]

private theorem le_intVal_of_pow_mul {p k : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    k ≤ intVal p ((p : ℤ) ^ k * z) := by
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  rw [intVal_mul hp_is hpk_ne hz, intVal_pow_self hp]
  omega

private theorem intVal_two_pow_mul_exact_one {k : ℕ} {z : ℤ}
    (h2 : (2 : ℤ) ∣ z) (h4 : ¬ (4 : ℤ) ∣ z) :
    intVal 2 ((2 : ℤ) ^ k * z) = k + 1 := by
  rcases h2 with ⟨w, hw⟩
  have hw2 : ¬ (2 : ℤ) ∣ w := by
    intro h2w
    rcases h2w with ⟨m, hm⟩
    exact h4 ⟨m, by rw [hw, hm]; ring⟩
  have heq : (2 : ℤ) ^ k * z = (2 : ℤ) ^ (k + 1) * w := by
    rw [hw, pow_succ]; ring
  rw [heq]
  exact intVal_mul_of_not_dvd Nat.prime_two hw2

private theorem order_nonSquareDisc_of_ring {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) :
    NonSquareDisc ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) := by
  rintro ⟨s, hs⟩
  have hdisc_f : disc ((f : ℤ) * T) ((f : ℤ) ^ 2 * D) = (f : ℤ) ^ 2 * disc T D := by
    dsimp [disc]; ring
  rw [hdisc_f] at hs
  by_cases hs0 : s = 0
  · subst hs0
    have hf2_ne : (f : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have hΔ0 : disc T D = 0 := (mul_eq_zero.mp (by simpa using hs.symm)).resolve_left hf2_ne
    exact ringOfIntegers_nonSquareDisc B ⟨0, by simpa using hΔ0.symm⟩
  · have hf0 : f ≠ 0 := Nat.ne_of_gt hf
    have hs_abs_ne : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs0
    have hdvd_abs : f ^ 2 ∣ s.natAbs ^ 2 := by
      rw [← Int.ofNat_dvd, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq]
      exact ⟨disc T D, hs⟩
    have hle : f.factorization ≤ s.natAbs.factorization := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hf0) (pow_ne_zero 2 hs_abs_ne),
        Nat.factorization_pow, Nat.factorization_pow] at hdvd_abs
      intro r
      have hr := hdvd_abs r
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hr
      omega
    obtain ⟨k, hk⟩ := (Nat.factorization_le_iff_dvd hf0 hs_abs_ne).mp hle
    have hk_sq : (f : ℤ) ^ 2 * disc T D = (f : ℤ) ^ 2 * (k : ℤ) ^ 2 := by
      calc (f : ℤ) ^ 2 * disc T D = s ^ 2 := hs.symm
        _ = (s.natAbs : ℤ) ^ 2 := (Int.natAbs_sq s).symm
        _ = ((f * k : ℕ) : ℤ) ^ 2 := by rw [hk]
        _ = (f : ℤ) ^ 2 * (k : ℤ) ^ 2 := by push_cast; ring
    exact ringOfIntegers_nonSquareDisc B
      ⟨(k : ℤ), (mul_left_cancel₀ (pow_ne_zero 2 (by omega)) hk_sq).symm⟩

private theorem adapted_patternI {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime) (x y : ℤ)
    (hx_ndvd : ¬ (p : ℤ) ∣ (x ^ 2 + T * ((f / p ^ f.factorization p : ℕ) : ℤ) * x +
      D * ((f / p ^ f.factorization p : ℕ) : ℤ) ^ 2))
    (hsum_ndvd : ¬ (p : ℤ) ∣ (x + y + T * ((f / p ^ f.factorization p : ℕ) : ℤ))) :
    let h := f.factorization p
    let B' := B.orderBasis hf
    let α : quadraticOrder K f := B'.ofCoord ⟨(p : ℤ) ^ h * x, 1⟩
    let β : quadraticOrder K f := B'.ofCoord ⟨(p : ℤ) ^ h * y, 1⟩
    IsPrimitive α ∧ IsPrimitive β ∧
    IsLocallyPrimitive p α ∧ IsLocallyPrimitive p β ∧
    Algebra.norm ℤ α ≠ 0 ∧ Algebra.norm ℤ β ≠ 0 ∧
    let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
    let t := ringContentVal p (α * β)
    t ≤ M ∧ min t (M - t) = h := by
  intro h B' α β
  have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
  let u : ℕ := f / p ^ h
  let q := fun z : ℤ => z ^ 2 + T * (u : ℤ) * z + D * (u : ℤ) ^ 2
  have hu_ndvd_nat : ¬ p ∣ u := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hf)
  have hu_ndvd : ¬ (p : ℤ) ∣ (u : ℤ) := fun hd => hu_ndvd_nat (Int.ofNat_dvd.mp hd)
  have hprimα : IsPrimitive α := order_ofCoord_isPrimitive B hf (by simp [QPair.Primitive, QPair.content])
  have hprimβ : IsPrimitive β := order_ofCoord_isPrimitive B hf (by simp [QPair.Primitive, QPair.content])
  have hlprimα : IsLocallyPrimitive p α := fun hd => hprimα p hp hd
  have hlprimβ : IsLocallyPrimitive p β := fun hd => hprimβ p hp hd
  have ha0 : B'.basis.repr α 0 = (p : ℤ) ^ h * x := congrArg QPair.a (B'.coord_ofCoord _)
  have hb0 : B'.basis.repr α 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hc0 : B'.basis.repr β 0 = (p : ℤ) ^ h * y := congrArg QPair.a (B'.coord_ofCoord _)
  have hd0 : B'.basis.repr β 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hnormA : Algebra.norm ℤ α = (p : ℤ) ^ (2 * h) * q x := by
    rw [adapted_coord_norm_eq B (p := p) hf α, ha0, hb0]
    dsimp only [h, u, q, adaptedNorm, qNorm]
    rw [show (p : ℤ) ^ (2 * f.factorization p) = ((p : ℤ) ^ f.factorization p) ^ 2 by
      rw [← pow_mul, Nat.mul_comm]]
    ring
  have hnormB : Algebra.norm ℤ β = (p : ℤ) ^ (2 * h) * q y := by
    rw [adapted_coord_norm_eq B (p := p) hf β, hc0, hd0]
    dsimp only [h, u, q, adaptedNorm, qNorm]
    rw [show (p : ℤ) ^ (2 * f.factorization p) = ((p : ℤ) ^ f.factorization p) ^ 2 by
      rw [← pow_mul, Nat.mul_comm]]
    ring
  have hns := order_nonSquareDisc_of_ring B hf
  have hAne : Algebra.norm ℤ α ≠ 0 := by
    rw [B'.norm_eq_qNorm α]
    exact QPair.norm_ne_zero_of_nonSquareDisc hns (fun h0 => by
      have : (1 : ℤ) = 0 := by rw [← hb0]; exact congrArg QPair.b h0
      exact one_ne_zero this)
  have hBne : Algebra.norm ℤ β ≠ 0 := by
    rw [B'.norm_eq_qNorm β]
    exact QPair.norm_ne_zero_of_nonSquareDisc hns (fun h0 => by
      have : (1 : ℤ) = 0 := by rw [← hd0]; exact congrArg QPair.b h0
      exact one_ne_zero this)
  have hqy_ne : q y ≠ 0 := fun h0 => hBne (by rw [hnormB, h0, mul_zero])
  have hvA : (Algebra.norm ℤ α).natAbs.factorization p = 2 * h := by
    rw [← intVal_eq_natAbs_factorization hp hAne, hnormA]
    exact intVal_mul_of_not_dvd hp hx_ndvd
  have hvB_ge : 2 * h ≤ (Algebra.norm ℤ β).natAbs.factorization p := by
    rw [← intVal_eq_natAbs_factorization hp hBne, hnormB]
    exact le_intVal_of_pow_mul hp hqy_ne
  have hM : min ((Algebra.norm ℤ α).natAbs.factorization p)
      ((Algebra.norm ℤ β).natAbs.factorization p) = 2 * h := by
    rw [hvA]; exact Nat.min_eq_left hvB_ge
  have hmul_ne : α * β ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hAne hBne
  let Xad := adaptedX p h D ((p : ℤ) ^ h * x) ((u : ℤ) * 1) ((p : ℤ) ^ h * y) ((u : ℤ) * 1)
  let Yad := adaptedY p h T ((p : ℤ) ^ h * x) ((u : ℤ) * 1) ((p : ℤ) ^ h * y) ((u : ℤ) * 1)
  have hXeq : Xad = (p : ℤ) ^ (2 * h) * (x * y - D * (u : ℤ) ^ 2) := by
    dsimp only [Xad, adaptedX, compX]
    rw [show (p : ℤ) ^ (2 * h) = ((p : ℤ) ^ h) ^ 2 by rw [← pow_mul, Nat.mul_comm]]
    ring
  have hYeq : Yad = (p : ℤ) ^ h * ((u : ℤ) * (x + y + T * (u : ℤ))) := by
    dsimp only [Yad, adaptedY, compY]
    ring
  have hu_sum_ndvd : ¬ (p : ℤ) ∣ (u : ℤ) * (x + y + T * (u : ℤ)) := by
    intro hdiv
    rcases hp_is.dvd_mul_int hdiv with hu' | hs'
    · exact hu_ndvd hu'
    · exact hsum_ndvd hs'
  have hu_sum_ne : (u : ℤ) * (x + y + T * (u : ℤ)) ≠ 0 :=
    fun h0 => hu_sum_ndvd (by rw [h0]; exact dvd_zero _)
  have hYne : Yad ≠ 0 := by
    rw [hYeq]
    exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)) hu_sum_ne
  have hvY : intVal p Yad = h := by
    rw [hYeq]
    exact intVal_mul_of_not_dvd hp hu_sum_ndvd
  have ht : ringContentVal p (α * β) = h := by
    rw [adapted_coord_content_eq B hf hp hmul_ne, ha0, hb0, hc0, hd0]
    change natVal p (Int.gcd Xad Yad) = h
    by_cases hX0 : Xad = 0
    · rw [hX0, Int.gcd_zero_left]
      exact hvY
    · rw [intVal_gcd hp.two_le hX0 hYne]
      have hX_ge : h ≤ intVal p Xad := by
        have h2h : 2 * h ≤ intVal p Xad := by
          rw [hXeq]
          exact le_intVal_of_pow_mul hp (fun h0 => hX0 (by rw [hXeq, h0, mul_zero]))
        omega
      exact (Nat.min_eq_right (by rw [hvY]; exact hX_ge)).trans hvY
  refine ⟨hprimα, hprimβ, hlprimα, hlprimβ, hAne, hBne, ?_, ?_⟩
  · rw [ht, hM]; omega
  · rw [ht, hM]; exact Nat.min_eq_left (by omega)

private theorem adapted_patternII {K : Type*} [Field K] [NumberField K]
    {T D : ℤ} (B : QIntBasis (𝓞 K) T D) {f : ℕ} (hf : 1 ≤ f) (hh : 1 ≤ f.factorization 2)
    (x y : ℤ)
    (hx2 : (2 : ℤ) ∣ (x ^ 2 + T * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ) * x +
      D * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ) ^ 2))
    (hx4 : ¬ (4 : ℤ) ∣ (x ^ 2 + T * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ) * x +
      D * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ) ^ 2))
    (hy4 : (4 : ℤ) ∣ (y ^ 2 + T * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ) * y +
      D * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ) ^ 2))
    (hsum2 : (2 : ℤ) ∣ (x + y + T * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ)))
    (hsum4 : ¬ (4 : ℤ) ∣ (x + y + T * ((f / 2 ^ f.factorization 2 : ℕ) : ℤ))) :
    let h := f.factorization 2
    let B' := B.orderBasis hf
    let α : quadraticOrder K f := B'.ofCoord ⟨(2 : ℤ) ^ h * x, 1⟩
    let β : quadraticOrder K f := B'.ofCoord ⟨(2 : ℤ) ^ h * y, 1⟩
    IsPrimitive α ∧ IsPrimitive β ∧
    IsLocallyPrimitive 2 α ∧ IsLocallyPrimitive 2 β ∧
    Algebra.norm ℤ α ≠ 0 ∧ Algebra.norm ℤ β ≠ 0 ∧
    let M := min ((Algebra.norm ℤ α).natAbs.factorization 2) ((Algebra.norm ℤ β).natAbs.factorization 2)
    let t := ringContentVal 2 (α * β)
    t ≤ M ∧ min t (M - t) = h := by
  intro h B' α β
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp_is : IsPrime 2 := (isPrime_iff_natPrime 2).mpr hp2
  let u : ℕ := f / 2 ^ h
  let q := fun z : ℤ => z ^ 2 + T * (u : ℤ) * z + D * (u : ℤ) ^ 2
  have hu_ndvd_nat : ¬ 2 ∣ u := Nat.not_dvd_ordCompl hp2 (Nat.ne_of_gt hf)
  have hu_odd : ¬ (2 : ℤ) ∣ (u : ℤ) := fun hd => hu_ndvd_nat (Int.ofNat_dvd.mp hd)
  have hprimα : IsPrimitive α := order_ofCoord_isPrimitive B hf (by simp [QPair.Primitive, QPair.content])
  have hprimβ : IsPrimitive β := order_ofCoord_isPrimitive B hf (by simp [QPair.Primitive, QPair.content])
  have hlprimα : IsLocallyPrimitive 2 α := fun hd => hprimα 2 hp2 hd
  have hlprimβ : IsLocallyPrimitive 2 β := fun hd => hprimβ 2 hp2 hd
  have ha0 : B'.basis.repr α 0 = (2 : ℤ) ^ h * x := congrArg QPair.a (B'.coord_ofCoord _)
  have hb0 : B'.basis.repr α 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hc0 : B'.basis.repr β 0 = (2 : ℤ) ^ h * y := congrArg QPair.a (B'.coord_ofCoord _)
  have hd0 : B'.basis.repr β 1 = 1 := congrArg QPair.b (B'.coord_ofCoord _)
  have hnormA : Algebra.norm ℤ α = (2 : ℤ) ^ (2 * h) * q x := by
    rw [adapted_coord_norm_eq B (p := 2) hf α, ha0, hb0]
    dsimp only [h, u, q, adaptedNorm, qNorm]
    rw [show (2 : ℤ) ^ (2 * f.factorization 2) = ((2 : ℤ) ^ f.factorization 2) ^ 2 by
      rw [← pow_mul, Nat.mul_comm]]
    ring
  have hnormB : Algebra.norm ℤ β = (2 : ℤ) ^ (2 * h) * q y := by
    rw [adapted_coord_norm_eq B (p := 2) hf β, hc0, hd0]
    dsimp only [h, u, q, adaptedNorm, qNorm]
    rw [show (2 : ℤ) ^ (2 * f.factorization 2) = ((2 : ℤ) ^ f.factorization 2) ^ 2 by
      rw [← pow_mul, Nat.mul_comm]]
    ring
  have hns := order_nonSquareDisc_of_ring B hf
  have hAne : Algebra.norm ℤ α ≠ 0 := by
    rw [B'.norm_eq_qNorm α]
    exact QPair.norm_ne_zero_of_nonSquareDisc hns (fun h0 => by
      have : (1 : ℤ) = 0 := by rw [← hb0]; exact congrArg QPair.b h0
      exact one_ne_zero this)
  have hBne : Algebra.norm ℤ β ≠ 0 := by
    rw [B'.norm_eq_qNorm β]
    exact QPair.norm_ne_zero_of_nonSquareDisc hns (fun h0 => by
      have : (1 : ℤ) = 0 := by rw [← hd0]; exact congrArg QPair.b h0
      exact one_ne_zero this)
  have hqy_ne : q y ≠ 0 := fun h0 => hBne (by rw [hnormB, h0, mul_zero])
  have hvA : (Algebra.norm ℤ α).natAbs.factorization 2 = 2 * h + 1 := by
    rw [← intVal_eq_natAbs_factorization hp2 hAne, hnormA]
    exact intVal_two_pow_mul_exact_one hx2 hx4
  have hvB_ge : 2 * h + 2 ≤ (Algebra.norm ℤ β).natAbs.factorization 2 := by
    change (4 : ℤ) ∣ q y at hy4
    rcases hy4 with ⟨my, hmy⟩
    have hmy_ne : my ≠ 0 := fun h0 => hqy_ne (by rw [hmy, h0, mul_zero])
    have heqB : Algebra.norm ℤ β = (2 : ℤ) ^ (2 * h + 2) * my := by
      rw [hnormB, hmy, pow_add]; ring
    rw [← intVal_eq_natAbs_factorization hp2 hBne, heqB]
    exact le_intVal_of_pow_mul hp2 hmy_ne
  have hM : min ((Algebra.norm ℤ α).natAbs.factorization 2)
      ((Algebra.norm ℤ β).natAbs.factorization 2) = 2 * h + 1 := by
    rw [hvA]; exact Nat.min_eq_left (by omega)
  have hmul_ne : α * β ≠ 0 := by
    apply order_ne_zero_of_norm_ne_zero B hf
    rw [map_mul]
    exact mul_ne_zero hAne hBne
  let Xad := adaptedX 2 h D ((2 : ℤ) ^ h * x) ((u : ℤ) * 1) ((2 : ℤ) ^ h * y) ((u : ℤ) * 1)
  let Yad := adaptedY 2 h T ((2 : ℤ) ^ h * x) ((u : ℤ) * 1) ((2 : ℤ) ^ h * y) ((u : ℤ) * 1)
  have hXeq : Xad = (2 : ℤ) ^ (2 * h) * (x * y - D * (u : ℤ) ^ 2) := by
    dsimp only [Xad, adaptedX, compX]
    rw [show (2 : ℤ) ^ (2 * h) = ((2 : ℤ) ^ h) ^ 2 by rw [← pow_mul, Nat.mul_comm]]
    ring
  have hYeq : Yad = (2 : ℤ) ^ h * ((u : ℤ) * (x + y + T * (u : ℤ))) := by
    dsimp only [Yad, adaptedY, compY]
    ring
  have h2u_sum : (2 : ℤ) ∣ (u : ℤ) * (x + y + T * (u : ℤ)) := Int.dvd_mul_of_dvd_right hsum2
  have h4u_sum : ¬ (4 : ℤ) ∣ (u : ℤ) * (x + y + T * (u : ℤ)) := by
    intro ⟨k, hk⟩
    rcases hsum2 with ⟨s, hs⟩
    have hk' : (4 : ℤ) ∣ (u : ℤ) * (2 * s) := by rw [← hs]; exact ⟨k, hk⟩
    have hk'' : (2 : ℤ) * 2 ∣ ((u : ℤ) * s) * 2 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hk'
    have h2us : (2 : ℤ) ∣ (u : ℤ) * s := Int.dvd_of_mul_dvd_mul_right (by decide) hk''
    rcases hp_is.dvd_mul_int h2us with hu' | hs'
    · exact hu_odd hu'
    · rcases hs' with ⟨r, hr⟩
      exact hsum4 ⟨r, by rw [hs, hr]; ring⟩
  have hsum_ne : x + y + T * (u : ℤ) ≠ 0 := fun h0 => hsum4 (by rw [h0]; exact dvd_zero _)
  have hu_ne : (u : ℤ) ≠ 0 := fun h0 => hu_odd (by rw [h0]; exact dvd_zero _)
  have hYne : Yad ≠ 0 := by
    rw [hYeq]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (mul_ne_zero hu_ne hsum_ne)
  have hvY : intVal 2 Yad = h + 1 := by
    rw [hYeq]
    exact intVal_two_pow_mul_exact_one h2u_sum h4u_sum
  have ht : ringContentVal 2 (α * β) = h + 1 := by
    rw [adapted_coord_content_eq B hf hp2 hmul_ne, ha0, hb0, hc0, hd0]
    change natVal 2 (Int.gcd Xad Yad) = h + 1
    by_cases hX0 : Xad = 0
    · rw [hX0, Int.gcd_zero_left]
      exact hvY
    · rw [intVal_gcd hp2.two_le hX0 hYne]
      have hX_ge : h + 1 ≤ intVal 2 Xad := by
        have h2h : 2 * h ≤ intVal 2 Xad := by
          rw [hXeq]
          exact le_intVal_of_pow_mul hp2 (fun h0 => hX0 (by rw [hXeq, h0, mul_zero]))
        omega
      exact (Nat.min_eq_right (by rw [hvY]; exact hX_ge)).trans hvY
  refine ⟨hprimα, hprimβ, hlprimα, hlprimβ, hAne, hBne, ?_, ?_⟩
  · rw [ht, hM]; omega
  · rw [ht, hM]
    have hmin_le : min (h + 1) (2 * h + 1 - (h + 1)) = h := by
      have : 2 * h + 1 - (h + 1) = h := by omega
      rw [this]
      exact Nat.min_eq_right (by omega)
    exact hmin_le

/-- **Universal `C1` Sharpness (Arbitrary Fixed `K`, `f`, `p`, Arbitrary Norms)**:
For EVERY quadratic number field `K`, EVERY conductor `1 ≤ f`, and EVERY rational prime `p`,
there exist primitive (hence `p`-locally primitive) nonzero-norm elements `α, β ∈ quadraticOrder K f`
attaining `min t (M - t) = f.factorization p`.
Note: Does not claim sharpness restricted to `k`-th power norms for arbitrary `(K, f, p, k)`. -/
theorem abstract_C1_sharpness_universal {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime) :
    ∃ α β : quadraticOrder K f,
      IsPrimitive α ∧ IsPrimitive β ∧
      IsLocallyPrimitive p α ∧ IsLocallyPrimitive p β ∧
      Algebra.norm ℤ α ≠ 0 ∧ Algebra.norm ℤ β ≠ 0 ∧
      let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
      let t := ringContentVal p (α * β)
      t ≤ M ∧ min t (M - t) = f.factorization p := by
  obtain ⟨T, D, ⟨B⟩⟩ := exists_qIntBasis_ringOfIntegers (K := K) hdeg
  let h := f.factorization p
  by_cases hh0 : h = 0
  · let B' := B.orderBasis hf
    have ha1 : B'.basis.repr 1 0 = 1 := congrArg QPair.a B'.coord_one
    have hb1 : B'.basis.repr 1 1 = 0 := congrArg QPair.b B'.coord_one
    refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isPrimitive_iff_coord_primitive B'.basis, ha1, hb1]
      simp [QPair.Primitive, QPair.content]
    · rw [isPrimitive_iff_coord_primitive B'.basis, ha1, hb1]
      simp [QPair.Primitive, QPair.content]
    · rw [isLocallyPrimitive_iff_coord B'.basis, ha1, hb1]
      simpa using hp.ne_one
    · rw [isLocallyPrimitive_iff_coord B'.basis, ha1, hb1]
      simpa using hp.ne_one
    · simp
    · simp
    · have hnorm1 : Algebra.norm ℤ (1 : quadraticOrder K f) = 1 := by simp
      have hrc1 : ringContentVal p ((1 : quadraticOrder K f) * 1) = 0 := by
        rw [mul_one, ringContentVal_eq_natVal B'.basis hp one_ne_zero,
          ringContent_eq_coord_content B'.basis 1, ha1, hb1]
        simp [natVal_one]
      dsimp only
      rw [hnorm1, hrc1, show f.factorization p = 0 from hh0]
      simp
  · have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
    let u : ℕ := f / p ^ h
    let q := fun z : ℤ => z ^ 2 + T * (u : ℤ) * z + D * (u : ℤ) ^ 2
    have hu_ndvd_nat : ¬ p ∣ u := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hf)
    have hu_ndvd : ¬ (p : ℤ) ∣ (u : ℤ) := fun hd => hu_ndvd_nat (Int.ofNat_dvd.mp hd)
    have hp_is : IsPrime p := (isPrime_iff_natPrime p).mpr hp
    by_cases hp2 : p = 2
    · subst hp2
      have hu_odd_mod : (u : ℤ) % 2 = 1 := by omega
      by_cases h2T : (2 : ℤ) ∣ T
      · by_cases h2D : (2 : ℤ) ∣ D
        · refine ⟨_, _, adapted_patternI B hf Nat.prime_two 1 0 ?_ ?_⟩
          · rcases h2T with ⟨kt, hkt⟩
            rcases h2D with ⟨kd, hkd⟩
            intro ⟨m, hm⟩
            rw [hkt, hkd] at hm
            have h1 : (1 : ℤ) = 2 * (m - kt * (u : ℤ) - kd * (u : ℤ) ^ 2) := by
              linear_combination hm
            omega
          · rcases h2T with ⟨kt, hkt⟩
            intro ⟨m, hm⟩
            rw [hkt] at hm
            have h1 : (1 : ℤ) = 2 * (m - kt * (u : ℤ)) := by
              linear_combination hm
            omega
        · refine ⟨_, _, adapted_patternI B hf Nat.prime_two 0 1 ?_ ?_⟩
          · intro hdiv
            have hdiv' : (2 : ℤ) ∣ D * (u : ℤ) ^ 2 := by
              rwa [show 0 ^ 2 + T * (u : ℤ) * 0 + D * (u : ℤ) ^ 2 = D * (u : ℤ) ^ 2 by ring] at hdiv
            rcases hp_is.dvd_mul_int hdiv' with hD | hu2
            · exact h2D hD
            · exact hu_ndvd (hp_is.dvd_pow_int hu2)
          · rcases h2T with ⟨kt, hkt⟩
            intro ⟨m, hm⟩
            rw [hkt] at hm
            have h1 : (1 : ℤ) = 2 * (m - kt * (u : ℤ)) := by
              linear_combination hm
            omega
      · by_cases h2D : (2 : ℤ) ∣ D
        · obtain ⟨ku, hku⟩ : ∃ ku : ℤ, (u : ℤ) = 2 * ku + 1 := ⟨(u : ℤ) / 2, by omega⟩
          obtain ⟨kt, hkt⟩ : ∃ kt : ℤ, T = 2 * kt + 1 := ⟨T / 2, by omega⟩
          obtain ⟨kd, hkd⟩ : ∃ kd : ℤ, D = 2 * kd := h2D
          have hq1_2 : (2 : ℤ) ∣ q 1 := by
            dsimp only [q]
            refine ⟨1 + kt + ku + 2 * kt * ku + kd * (2 * ku + 1) ^ 2, ?_⟩
            rw [hkt, hku, hkd]; ring
          have hqm1_2 : (2 : ℤ) ∣ q (-1) := by
            dsimp only [q]
            refine ⟨-kt - ku - 2 * kt * ku + kd * (2 * ku + 1) ^ 2, ?_⟩
            rw [hkt, hku, hkd]; ring
          have hsum_q : q 1 + q (-1) = 2 + 4 * (kd * (2 * ku + 1) ^ 2) := by
            dsimp only [q]; rw [hkd, hku]; ring
          have hsum_mod4 : (q 1 + q (-1)) % 4 = 2 := by
            rw [hsum_q]; omega
          by_cases h4D : (4 : ℤ) ∣ D
          · have hq0_4 : (4 : ℤ) ∣ q 0 := by
              dsimp only [q]
              rcases h4D with ⟨d4, hd4⟩
              exact ⟨d4 * (u : ℤ) ^ 2, by rw [hd4]; ring⟩
            have hex_x : (¬ (4 : ℤ) ∣ q 1) ∨ (¬ (4 : ℤ) ∣ q (-1)) := by
              by_contra hboth
              have h1 : (4 : ℤ) ∣ q 1 := Classical.not_not.mp (fun h => hboth (Or.inl h))
              have h2 : (4 : ℤ) ∣ q (-1) := Classical.not_not.mp (fun h => hboth (Or.inr h))
              have h4s := Int.dvd_add h1 h2
              omega
            rcases hex_x with hqx | hqx
            · have h2x : (2 : ℤ) ∣ 1 + 0 + T * (u : ℤ) := by
                refine ⟨1 + kt + ku + 2 * kt * ku, ?_⟩; rw [hkt, hku]; ring
              have h4x : ¬ (4 : ℤ) ∣ 1 + 0 + T * (u : ℤ) := by
                rcases h4D with ⟨d4, hd4⟩
                intro hd
                apply hqx
                have hq1_eq : q 1 = (1 + 0 + T * (u : ℤ)) + 4 * (d4 * (u : ℤ) ^ 2) := by
                  dsimp only [q]; rw [hd4]; ring
                rw [hq1_eq]
                exact Int.dvd_add hd ⟨d4 * (u : ℤ) ^ 2, by ring⟩
              exact ⟨_, _, adapted_patternII B hf hh1 1 0 hq1_2 hqx hq0_4 h2x h4x⟩
            · have h2x : (2 : ℤ) ∣ (-1) + 0 + T * (u : ℤ) := by
                refine ⟨kt + ku + 2 * kt * ku, ?_⟩; rw [hkt, hku]; ring
              have h4x : ¬ (4 : ℤ) ∣ (-1) + 0 + T * (u : ℤ) := by
                rcases h4D with ⟨d4, hd4⟩
                intro hd
                apply hqx
                have hqm1_eq : q (-1) = -((-1) + 0 + T * (u : ℤ)) + 4 * (d4 * (u : ℤ) ^ 2) := by
                  dsimp only [q]; rw [hd4]; ring
                rw [hqm1_eq]
                exact Int.dvd_add (Int.dvd_neg.mpr hd) ⟨d4 * (u : ℤ) ^ 2, by ring⟩
              exact ⟨_, _, adapted_patternII B hf hh1 (-1) 0 hqm1_2 hqx hq0_4 h2x h4x⟩
          · obtain ⟨d2, hd2⟩ : ∃ d2 : ℤ, kd = 2 * d2 + 1 := by
              refine ⟨kd / 2, ?_⟩
              have : ¬ (2 : ℤ) ∣ kd := fun ⟨m, hm⟩ => h4D ⟨m, by rw [hkd, hm]; ring⟩
              omega
            have hDu_eq : D * (u : ℤ) ^ 2 =
                2 + 4 * (d2 * (2 * ku + 1) ^ 2 + 2 * (ku ^ 2 + ku)) := by
              rw [hkd, hd2, hku]; ring
            have hDu_mod4 : (D * (u : ℤ) ^ 2) % 4 = 2 := by
              rw [hDu_eq]; omega
            have hq0_2 : (2 : ℤ) ∣ q 0 := by
              dsimp only [q]; rw [hkd]; exact ⟨(u : ℤ) ^ 2 * kd, by ring⟩
            have hq0_4 : ¬ (4 : ℤ) ∣ q 0 := by
              dsimp only [q]
              intro hd
              have : (q 0) % 4 = 0 := Int.emod_eq_zero_of_dvd hd
              have hq0eq : q 0 = D * (u : ℤ) ^ 2 := by dsimp only [q]; ring
              rw [hq0eq] at this
              omega
            have hex_y : (4 : ℤ) ∣ q 1 ∨ (4 : ℤ) ∣ q (-1) := by
              have hq1_e : q 1 % 2 = 0 := Int.emod_eq_zero_of_dvd hq1_2
              have hqm1_e : q (-1) % 2 = 0 := Int.emod_eq_zero_of_dvd hqm1_2
              omega
            rcases hex_y with hqy | hqy
            · have hq1_mod4 : q 1 % 4 = 0 := Int.emod_eq_zero_of_dvd hqy
              have h2s : (2 : ℤ) ∣ 0 + 1 + T * (u : ℤ) := by
                refine ⟨1 + kt + ku + 2 * kt * ku, ?_⟩; rw [hkt, hku]; ring
              have h4s : ¬ (4 : ℤ) ∣ 0 + 1 + T * (u : ℤ) := by
                have hrel : 0 + 1 + T * (u : ℤ) = q 1 - D * (u : ℤ) ^ 2 := by
                  dsimp only [q]; ring
                omega
              exact ⟨_, _, adapted_patternII B hf hh1 0 1 hq0_2 hq0_4 hqy h2s h4s⟩
            · have hqm1_mod4 : q (-1) % 4 = 0 := Int.emod_eq_zero_of_dvd hqy
              have h2s : (2 : ℤ) ∣ 0 + (-1) + T * (u : ℤ) := by
                refine ⟨kt + ku + 2 * kt * ku, ?_⟩; rw [hkt, hku]; ring
              have h4s : ¬ (4 : ℤ) ∣ 0 + (-1) + T * (u : ℤ) := by
                have hrel : -(0 + (-1) + T * (u : ℤ)) = q (-1) - D * (u : ℤ) ^ 2 := by
                  dsimp only [q]; ring
                omega
              exact ⟨_, _, adapted_patternII B hf hh1 0 (-1) hq0_2 hq0_4 hqy h2s h4s⟩
        · refine ⟨_, _, adapted_patternI B hf Nat.prime_two 0 0 ?_ ?_⟩
          · intro hdiv
            have hdiv' : (2 : ℤ) ∣ D * (u : ℤ) ^ 2 := by
              rwa [show 0 ^ 2 + T * (u : ℤ) * 0 + D * (u : ℤ) ^ 2 = D * (u : ℤ) ^ 2 by ring] at hdiv
            rcases hp_is.dvd_mul_int hdiv' with hD | hu2
            · exact h2D hD
            · exact hu_ndvd (hp_is.dvd_pow_int hu2)
          · intro hdiv
            have hdiv' : (2 : ℤ) ∣ T * (u : ℤ) := by
              rwa [show 0 + 0 + T * (u : ℤ) = T * (u : ℤ) by ring] at hdiv
            rcases hp_is.dvd_mul_int hdiv' with hT | hu'
            · exact h2T hT
            · exact hu_ndvd hu'
    · have hp_ndvd_2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
        intro hdiv
        have hn : p ∣ 2 := Int.ofNat_dvd.mp hdiv
        have hle := Nat.le_of_dvd (by decide) hn
        have h2 := hp.two_le
        omega
      have hdiff : q 2 - 2 * q 1 + q 0 = 2 := by
        dsimp only [q]; ring
      have hex_x0 : ∃ x0 : ℤ, ¬ (p : ℤ) ∣ q x0 := by
        by_contra hnone
        have h0 : (p : ℤ) ∣ q 0 := Classical.not_not.mp (fun h => hnone ⟨0, h⟩)
        have h1 : (p : ℤ) ∣ q 1 := Classical.not_not.mp (fun h => hnone ⟨1, h⟩)
        have h2 : (p : ℤ) ∣ q 2 := Classical.not_not.mp (fun h => hnone ⟨2, h⟩)
        have hd : (p : ℤ) ∣ q 2 - 2 * q 1 + q 0 :=
          Int.dvd_add (Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1)) h0
        rw [hdiff] at hd
        exact hp_ndvd_2 hd
      obtain ⟨x0, hx0⟩ := hex_x0
      by_cases hmid : (p : ℤ) ∣ (2 * x0 + T * (u : ℤ))
      · refine ⟨_, _, adapted_patternI B hf hp x0 (x0 + 1) hx0 ?_⟩
        intro hdiv
        have h1 : (p : ℤ) ∣ (1 : ℤ) := by
          rw [show (1 : ℤ) = (x0 + (x0 + 1) + T * (u : ℤ)) - (2 * x0 + T * (u : ℤ)) by ring]
          exact Int.dvd_sub hdiv hmid
        exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp h1))
      · refine ⟨_, _, adapted_patternI B hf hp x0 x0 hx0 ?_⟩
        rwa [show x0 + x0 + T * (u : ℤ) = 2 * x0 + T * (u : ℤ) by ring]

end UniversalSharpness

/-! ### Part C — Concrete `QuadField T D`, Integral Basis Reconstruction, and Non-Vacuity Witnesses -/

section ConcreteQuadField

/-- Characteristic quadratic polynomial `X^2 - T*X + D` over `ℚ`. -/
noncomputable def quadPoly (T D : ℤ) : Polynomial ℚ :=
  Polynomial.X ^ 2 - Polynomial.C (T : ℚ) * Polynomial.X + Polynomial.C (D : ℚ)

private theorem quadPoly_eq_add (T D : ℤ) :
    quadPoly T D = Polynomial.X ^ 2 + (Polynomial.C (-(T : ℚ)) * Polynomial.X + Polynomial.C (D : ℚ)) := by
  rw [quadPoly]
  simp only [map_neg]
  ring

private theorem quadPoly_tail_degree_lt (T D : ℤ) :
    (Polynomial.C (-(T : ℚ)) * Polynomial.X + Polynomial.C (D : ℚ)).degree <
      (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_add_le _ _).trans_lt ?_
  refine max_lt ?_ (Polynomial.degree_C_le.trans_lt (by decide))
  exact (Polynomial.degree_C_mul_X_le _).trans_lt (by decide)

theorem quadPoly_monic (T D : ℤ) : (quadPoly T D).Monic := by
  rw [quadPoly_eq_add]
  exact (Polynomial.monic_X_pow 2).add_of_left (quadPoly_tail_degree_lt T D)

theorem quadPoly_natDegree (T D : ℤ) : (quadPoly T D).natDegree = 2 := by
  rw [quadPoly_eq_add, Polynomial.natDegree_add_eq_left_of_degree_lt (quadPoly_tail_degree_lt T D)]
  exact Polynomial.natDegree_X_pow 2

theorem quadPoly_irreducible {T D : ℤ} (hns : NonSquareDisc T D) :
    Irreducible (quadPoly T D) := by
  by_contra hnot
  obtain ⟨c₁, c₂, hc0, hc1⟩ :=
    ((quadPoly_monic T D).not_irreducible_iff_exists_add_mul_eq_coeff (quadPoly_natDegree T D)).mp hnot
  have hcoeff0 : (quadPoly T D).coeff 0 = (D : ℚ) := by
    rw [quadPoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hcoeff1 : (quadPoly T D).coeff 1 = -(T : ℚ) := by
    rw [quadPoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  rw [hcoeff0] at hc0
  rw [hcoeff1] at hc1
  let q : ℚ := c₁ - c₂
  have hq_sq : q ^ 2 = (disc T D : ℚ) := by
    dsimp [q, disc]
    push_cast
    rw [hc0, show (T : ℚ) = -(-(T : ℚ)) by ring, hc1]
    ring
  have hq_num : (q.num : ℚ) / (q.den : ℚ) = q := q.num_div_den
  have hden_pos : 0 < q.den := q.pos
  have hden_ne_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hsq_z_q : ((q.den : ℤ) ^ 2 * disc T D : ℚ) = (q.num ^ 2 : ℚ) := by
    calc
      ((q.den : ℤ) ^ 2 * disc T D : ℚ) = (q.den : ℚ) ^ 2 * q ^ 2 := by rw [hq_sq]; push_cast; ring
      _ = (q.den : ℚ) ^ 2 * ((q.num : ℚ) / (q.den : ℚ)) ^ 2 := by rw [hq_num]
      _ = (q.num ^ 2 : ℚ) := by field_simp
  have hsq_z : (q.den : ℤ) ^ 2 * disc T D = q.num ^ 2 := by exact_mod_cast hsq_z_q
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
    rw [← Int.ofNat_dvd, Nat.cast_pow, Int.natAbs_sq]
    exact ⟨(q.den : ℤ) * disc T D, by rw [← hsq_z]; ring⟩
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
  have hden1 : q.den = 1 := Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  apply hns
  refine ⟨q.num, ?_⟩
  rw [← hsq_z, hden1]
  ring

/-- Quadratic field `ℚ[X] / (X^2 - T*X + D)` via Mathlib `AdjoinRoot`. -/
abbrev QuadField (T D : ℤ) : Type :=
  AdjoinRoot (quadPoly T D)

theorem quadField_finrank (T D : ℤ) : Module.finrank ℚ (QuadField T D) = 2 := by
  have hne : quadPoly T D ≠ 0 := (quadPoly_monic T D).ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim hne, quadPoly_natDegree]

private theorem adjoinRoot_quadPoly_sq (T D : ℤ) :
    AdjoinRoot.root (quadPoly T D) ^ 2 =
      (T : QuadField T D) * AdjoinRoot.root (quadPoly T D) - (D : QuadField T D) := by
  have hev : (Polynomial.X ^ 2 - Polynomial.C (T : ℚ) * Polynomial.X + Polynomial.C (D : ℚ)).eval₂
      (AdjoinRoot.of (quadPoly T D)) (AdjoinRoot.root (quadPoly T D)) = 0 :=
    AdjoinRoot.eval₂_root (quadPoly T D)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hev
  simp only [map_intCast] at hev
  linear_combination hev

/-- Whenever `MaximalOrder T D` holds and `quadPoly T D` is irreducible, the ring of integers
`𝓞 (QuadField T D)` admits an explicit `QIntBasis (𝓞 (QuadField T D)) T D`. -/
theorem quadField_exists_qIntBasis {T D : ℤ} [Fact (Irreducible (quadPoly T D))]
    (hmax : MaximalOrder T D) :
    Nonempty (QIntBasis (𝓞 (QuadField T D)) T D) := by
  let K := QuadField T D
  have hne : quadPoly T D ≠ 0 := (quadPoly_monic T D).ne_zero
  let pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim hne, quadPoly_natDegree]
  let B_K : Module.Basis (Fin 2) ℚ K := pb.basis.reindex (finCongr hdim)
  let θK : K := AdjoinRoot.root (quadPoly T D)
  have hBK0 : B_K 0 = 1 := by
    dsimp [B_K]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    simp
  have hBK1 : B_K 1 = θK := by
    dsimp [B_K, θK]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    simp [pb]
  have hθK_sq : θK ^ 2 = (T : K) * θK - (D : K) := adjoinRoot_quadPoly_sq T D
  have hθK_int : IsIntegral ℤ θK := by
    let pZ : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C T * Polynomial.X + Polynomial.C D
    have hdeg_tail : (Polynomial.C (-T) * Polynomial.X + Polynomial.C D).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt
        (max_lt ?_ (Polynomial.degree_C_le.trans_lt (by decide)))
      exact (Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
    refine ⟨pZ, ?_, ?_⟩
    · dsimp [pZ]
      rw [show Polynomial.X ^ 2 - Polynomial.C T * Polynomial.X + Polynomial.C D =
        Polynomial.X ^ 2 + (Polynomial.C (-T) * Polynomial.X + Polynomial.C D) by
          simp only [map_neg]; ring]
      exact (Polynomial.monic_X_pow 2).add_of_left hdeg_tail
    · dsimp [pZ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      simp only [eq_intCast]
      rw [hθK_sq]
      ring
  let θ₀ : 𝓞 K := ⟨θK, hθK_int⟩
  have hθ0_sq : θ₀ ^ 2 = (T : 𝓞 K) * θ₀ - (D : 𝓞 K) := by
    apply NumberField.RingOfIntegers.ext
    change θK ^ 2 = (T : K) * θK - (D : K)
    exact hθK_sq
  have hmul_step : ∀ (u v : ℚ) (z : K), z = u • B_K 0 + v • B_K 1 →
      z * θK = (-((D : ℚ) * v)) • B_K 0 + (u + (T : ℚ) * v) • B_K 1 := by
    intro u v z hz
    rw [hz, hBK0, hBK1]
    simp only [Algebra.smul_def, mul_one, eq_ratCast]
    have h1 : ((u : K) + (v : K) * θK) * θK = (u : K) * θK + (v : K) * θK ^ 2 := by ring
    rw [h1, hθK_sq]
    push_cast
    ring
  have hBK_trace : ∀ z : K,
      Algebra.trace ℚ K z = 2 * B_K.repr z 0 + (T : ℚ) * B_K.repr z 1 := by
    intro z
    set u := B_K.repr z 0
    set v := B_K.repr z 1
    have hz : z = u • B_K 0 + v • B_K 1 := by
      have hs := (B_K.sum_repr z).symm
      rw [Fin.sum_univ_two] at hs
      exact hs
    rw [Algebra.trace_eq_matrix_trace B_K z, Matrix.trace_fin_two]
    have hm00 : Algebra.leftMulMatrix B_K z 0 0 = u := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hBK0, mul_one]
    have hm11 : Algebra.leftMulMatrix B_K z 1 1 = u + (T : ℚ) * v := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hBK1, hmul_step u v z hz, map_add, map_smul, map_smul]
      simp
    rw [hm00, hm11]
    ring
  have hBK_norm : ∀ z : K,
      Algebra.norm ℚ z =
        (B_K.repr z 0) ^ 2 + (T : ℚ) * B_K.repr z 0 * B_K.repr z 1 + (D : ℚ) * (B_K.repr z 1) ^ 2 := by
    intro z
    set u := B_K.repr z 0
    set v := B_K.repr z 1
    have hz : z = u • B_K 0 + v • B_K 1 := by
      have hs := (B_K.sum_repr z).symm
      rw [Fin.sum_univ_two] at hs
      exact hs
    rw [Algebra.norm_eq_matrix_det B_K z, Matrix.det_fin_two]
    have hm00 : Algebra.leftMulMatrix B_K z 0 0 = u := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hBK0, mul_one]
    have hm10 : Algebra.leftMulMatrix B_K z 1 0 = v := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hBK0, mul_one]
    have hm01 : Algebra.leftMulMatrix B_K z 0 1 = -((D : ℚ) * v) := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hBK1, hmul_step u v z hz, map_add, map_smul, map_smul]
      simp
    have hm11 : Algebra.leftMulMatrix B_K z 1 1 = u + (T : ℚ) * v := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hBK1, hmul_step u v z hz, map_add, map_smul, map_smul]
      simp
    rw [hm00, hm10, hm01, hm11]
    ring
  let vec : Fin 2 → 𝓞 K := ![1, θ₀]
  have hli : LinearIndependent ℤ vec := by
    let coeLin : 𝓞 K →ₗ[ℤ] K :=
      { toFun := fun x => (x : K)
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp [zsmul_eq_mul] }
    have hcomp : LinearIndependent ℤ (coeLin ∘ vec) := by
      have hliQ : LinearIndependent ℚ B_K := B_K.linearIndependent
      have hliZ : LinearIndependent ℤ B_K := hliQ.restrict_scalars' ℤ
      have heq : coeLin ∘ vec = B_K := by
        ext i; fin_cases i
        · simp [coeLin, vec, hBK0]
        · simp [coeLin, vec, hBK1, θ₀]; rfl
      rw [heq]
      exact hliZ
    exact LinearIndependent.of_comp coeLin hcomp
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range vec) := by
    intro x _
    let u : ℚ := B_K.repr (x : K) 0
    let v : ℚ := B_K.repr (x : K) 1
    let t₀ : ℤ := Algebra.trace ℤ (𝓞 K) x
    let n₀ : ℤ := Algebra.norm ℤ x
    have ht_q : (t₀ : ℚ) = 2 * u + (T : ℚ) * v := by
      rw [Algebra.coe_trace_int, hBK_trace]
    have hn_q : (n₀ : ℚ) = u ^ 2 + (T : ℚ) * u * v + (D : ℚ) * v ^ 2 := by
      rw [Algebra.coe_norm_int, hBK_norm]
    have hdisc_q : (t₀ : ℚ) ^ 2 - 4 * (n₀ : ℚ) = (disc T D : ℚ) * v ^ 2 := by
      rw [ht_q, hn_q]
      dsimp [disc]
      push_cast
      ring
    have hv_eq : (v.num : ℚ) / (v.den : ℚ) = v := v.num_div_den
    have hv_pos : 0 < v.den := v.pos
    have hden_ne : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    have hrel_q : ((v.den : ℤ) ^ 2 * (t₀ ^ 2 - 4 * n₀) : ℚ) = (v.num ^ 2 * disc T D : ℚ) := by
      calc
        ((v.den : ℤ) ^ 2 * (t₀ ^ 2 - 4 * n₀) : ℚ) = (v.den : ℚ) ^ 2 * ((t₀ : ℚ) ^ 2 - 4 * (n₀ : ℚ)) := by
          push_cast; ring
        _ = (v.den : ℚ) ^ 2 * ((disc T D : ℚ) * ((v.num : ℚ) / (v.den : ℚ)) ^ 2) := by
          rw [hdisc_q, hv_eq]
        _ = (v.num ^ 2 * disc T D : ℚ) := by field_simp
    have hrel : (v.den : ℤ) ^ 2 * (t₀ ^ 2 - 4 * n₀) = v.num ^ 2 * disc T D := by
      exact_mod_cast hrel_q
    have hden_sq_dvd : v.den ^ 2 ∣ v.num.natAbs ^ 2 * (disc T D).natAbs := by
      have hrel_dvd : (v.den : ℤ) ^ 2 ∣ v.num ^ 2 * disc T D := ⟨t₀ ^ 2 - 4 * n₀, by linarith [hrel]⟩
      rw [← Int.natAbs_pow v.num 2, ← Int.natAbs_mul]
      exact Int.ofNat_dvd_left.mp (by rw [Nat.cast_pow]; exact hrel_dvd)
    have hcop_sq : Nat.Coprime (v.den ^ 2) (v.num.natAbs ^ 2) := v.reduced.symm.pow 2 2
    have hden_sq_dvd_disc : v.den ^ 2 ∣ (disc T D).natAbs := hcop_sq.dvd_of_dvd_mul_left hden_sq_dvd
    have hden1 : v.den = 1 := by
      by_contra hne1
      have hne0 : v.den ≠ 0 := hv_pos.ne'
      obtain ⟨p, hp_is, hpdvd⟩ := exists_prime_dvd hne0 hne1
      by_cases hp2 : p = 2
      · subst hp2
        have h2vd : 2 ∣ v.den := hpdvd
        have hloc2 := hmax 2 hp_is
        simp only [LocallyMaximalAt, ↓reduceIte] at hloc2
        by_cases h4vd : 4 ∣ v.den
        · have h16_nat : 16 ∣ (disc T D).natAbs :=
            Nat.dvd_trans (show 16 ∣ v.den ^ 2 by
              rcases h4vd with ⟨m, hm⟩; exact ⟨m ^ 2, by rw [hm]; ring⟩) hden_sq_dvd_disc
          have h16 : (16 : ℤ) ∣ disc T D := Int.ofNat_dvd_left.mpr h16_nat
          rcases hloc2 with h2nd | hmod
          · exact h2nd (Int.dvd_trans (by decide : (2 : ℤ) ∣ 16) h16)
          · have : disc T D % 16 = 0 := Int.emod_eq_zero_of_dvd h16
            omega
        · obtain ⟨m, hm⟩ := hpdvd
          have hm_odd : m % 2 = 1 := by omega
          have h4_dvd_disc : (4 : ℤ) ∣ disc T D := Int.ofNat_dvd_left.mpr
            (Nat.dvd_trans ⟨m ^ 2, by rw [hm]; ring⟩ hden_sq_dvd_disc)
          rcases hloc2 with h2nd | hmod
          · exact False.elim (h2nd (Int.dvd_trans (by decide : (2 : ℤ) ∣ 4) h4_dvd_disc))
          · have hvnum_odd : ¬ 2 ∣ v.num.natAbs := fun h => by
              have hg := v.reduced.gcd_eq_one
              have : 2 ∣ Nat.gcd v.num.natAbs v.den := Nat.dvd_gcd h h2vd
              omega
            have hnum_odd_z : v.num % 2 = 1 := by omega
            have hnum_sq_mod16 : v.num ^ 2 % 16 = 1 ∨ v.num ^ 2 % 16 = 9 := by
              have hnum8 : v.num % 8 = 1 ∨ v.num % 8 = 3 ∨ v.num % 8 = 5 ∨ v.num % 8 = 7 := by omega
              have hdec : v.num = 8 * (v.num / 8) + v.num % 8 := by omega
              rw [hdec]
              rcases hnum8 with r | r | r | r <;> rw [r] <;> ring_nf <;> omega
            have hm_sq_mod4 : (m : ℤ) ^ 2 % 4 = 1 := by
              have hdec : (m : ℤ) = 2 * ((m : ℤ) / 2) + 1 := by omega
              rw [hdec]; ring_nf; omega
            have hden_sq_mod16 : (v.den : ℤ) ^ 2 % 16 = 4 := by
              rw [hm]; push_cast
              have hm4 : ((m : ℤ) ^ 2) % 4 = 1 := hm_sq_mod4
              have hdec : (m : ℤ) ^ 2 = 4 * ((m : ℤ) ^ 2 / 4) + 1 := by omega
              rw [show (2 * (m : ℤ)) ^ 2 = 4 * (m : ℤ) ^ 2 by ring, hdec]
              ring_nf; omega
            have ht_sq_mod4 : (t₀ ^ 2 - 4 * n₀) % 4 = 0 ∨ (t₀ ^ 2 - 4 * n₀) % 4 = 1 := by
              have ht2 : t₀ % 2 = 0 ∨ t₀ % 2 = 1 := by omega
              rcases ht2 with h0 | h1
              · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
                left; rw [hk]; ring_nf; omega
              · have hdec : t₀ = 2 * (t₀ / 2) + 1 := by omega
                rw [hdec]; right; ring_nf; omega
            have hlhs_mod16 : ((v.den : ℤ) ^ 2 * (t₀ ^ 2 - 4 * n₀)) % 16 = 0 ∨
                ((v.den : ℤ) ^ 2 * (t₀ ^ 2 - 4 * n₀)) % 16 = 4 := by
              rw [Int.mul_emod, hden_sq_mod16]
              rcases ht_sq_mod4 with h0 | h1
              · have hdec : t₀ ^ 2 - 4 * n₀ = 4 * ((t₀ ^ 2 - 4 * n₀) / 4) := by omega
                rw [hdec]; ring_nf; left; omega
              · have hdec : t₀ ^ 2 - 4 * n₀ = 4 * ((t₀ ^ 2 - 4 * n₀) / 4) + 1 := by omega
                rw [hdec]; right; ring_nf; omega
            have hrhs_mod16 : (v.num ^ 2 * disc T D) % 16 = 8 ∨ (v.num ^ 2 * disc T D) % 16 = 12 := by
              rw [Int.mul_emod]
              rcases hnum_sq_mod16 with h1 | h9 <;> rcases hmod with h8 | h12
              · left; rw [h1, h8]; decide
              · right; rw [h1, h12]; decide
              · left; rw [h9, h8]; decide
              · right; rw [h9, h12]; decide
            rw [hrel] at hlhs_mod16
            omega
      · have hp2_dvd_disc : (p : ℤ) ^ 2 ∣ disc T D := by
          rw [← Nat.cast_pow]
          exact Int.ofNat_dvd_left.mpr (Nat.dvd_trans (pow_dvd_pow_of_dvd hpdvd 2) hden_sq_dvd_disc)
        have hlocp := hmax p hp_is
        simp only [LocallyMaximalAt, hp2, ↓reduceIte] at hlocp
        exact hlocp hp2_dvd_disc
    let vZ : ℤ := v.num
    have hv_int : v = (vZ : ℚ) := by dsimp [vZ]; rw [← hv_eq, hden1]; simp
    let m : ℤ := t₀ - T * vZ
    have hm_q : (m : ℚ) = 2 * u := by
      dsimp [m]; push_cast; rw [ht_q, hv_int]; ring
    have hm_sq : (4 * n₀ : ℤ) = m ^ 2 + 2 * T * m * vZ + 4 * D * vZ ^ 2 := by
      have h4n_q : ((4 * n₀ : ℤ) : ℚ) = ((m ^ 2 + 2 * T * m * vZ + 4 * D * vZ ^ 2 : ℤ) : ℚ) := by
        push_cast; rw [hn_q, hm_q, hv_int]; ring
      exact_mod_cast h4n_q
    have hm_even : (2 : ℤ) ∣ m := by
      have hm_mod : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hm_mod with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · have h4e : (m ^ 2 + 2 * T * m * vZ + 4 * D * vZ ^ 2) % 2 = 0 := by
          rw [← hm_sq]; omega
        have hodd : (m ^ 2 + 2 * T * m * vZ + 4 * D * vZ ^ 2) % 2 = 1 := by
          rw [show m = 2 * (m / 2) + 1 by omega]; ring_nf; omega
        omega
    rcases hm_even with ⟨a₀, ha₀⟩
    have hu_int : u = (a₀ : ℚ) := by
      have ha₀_q : (m : ℚ) = 2 * (a₀ : ℚ) := by exact_mod_cast ha₀
      linarith [hm_q, ha₀_q]
    have hx_eq : x = a₀ • vec 0 + vZ • vec 1 := by
      apply NumberField.RingOfIntegers.ext
      have hsum := (B_K.sum_repr (x : K)).symm
      rw [Fin.sum_univ_two, hBK0, hBK1] at hsum
      change (x : K) = u • 1 + v • θK at hsum
      rw [hu_int, hv_int] at hsum
      simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast, mul_one] at hsum
      push_cast
      simp [vec, θ₀, zsmul_eq_mul]
      exact hsum
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨![a₀, vZ], ?_⟩
    simpa [Fin.sum_univ_two] using hx_eq.symm
  refine ⟨⟨Module.Basis.mk hli hsp, ?_, ?_⟩⟩
  · simp [vec]
  · simp only [Module.Basis.mk_apply, Matrix.cons_val_one, vec]
    exact hθ0_sq

/-! #### 5 Concrete Non-Vacuity Witnesses (`P5`) -/

private theorem nonSquareDisc_of_neg {T D : ℤ} (hneg : disc T D < 0) : NonSquareDisc T D := by
  rintro ⟨s, hs⟩
  have h0 : 0 ≤ s ^ 2 := sq_nonneg s
  omega

private theorem maximalOrder_of_bound {T D : ℤ} {d : ℕ} (hd_pos : 0 < d) (hd : disc T D = -(d : ℤ))
    (h2 : LocallyMaximalAt T D 2)
    (hodd : ∀ p : ℕ, IsPrime p → p ≠ 2 → p ^ 2 ≤ d → ¬ (p : ℤ) ^ 2 ∣ disc T D) :
    MaximalOrder T D := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2; exact h2
  · simp only [LocallyMaximalAt, hp2, ↓reduceIte]
    by_cases hle : p ^ 2 ≤ d
    · exact hodd p hp hp2 hle
    · intro hdvd
      have hdvd_nat : p ^ 2 ∣ (disc T D).natAbs :=
        Int.ofNat_dvd_left.mp (by rw [Nat.cast_pow]; exact hdvd)
      rw [hd, Int.natAbs_neg, Int.natAbs_natCast] at hdvd_nat
      exact hle (Nat.le_of_dvd hd_pos hdvd_nat)

/-- **Non-Vacuity 1 (`ℚ(i)`, `T = 0, D = 1`, `Δ = -4`)**:
Verifies `QuadField 0 1` is a quadratic number field with `QIntBasis (𝓞 _) 0 1`, instantiating
`abstract_C1_sharpness_split_five_family` across all `h ≥ 1, L ≥ 1`. -/
theorem nonvacuity_gaussian :
    ∃ (hIrr : Fact (Irreducible (quadPoly 0 1))),
      let _ := hIrr
      Module.finrank ℚ (QuadField 0 1) = 2 ∧
      MaximalOrder 0 1 ∧
      ∃ B : QIntBasis (𝓞 (QuadField 0 1)) 0 1,
        ∀ h L : ℕ, 1 ≤ h → 1 ≤ L →
          let hf : 1 ≤ 5 ^ h := Nat.one_le_pow h 5 (by decide)
          let α : quadraticOrder (QuadField 0 1) (5 ^ h) :=
            (B.orderBasis hf).ofCoord ⟨(5 : ℤ) ^ h * (gaussianPow ⟨2, 1⟩ L).a, (gaussianPow ⟨2, 1⟩ L).b⟩
          IsPrimitive α ∧
          Algebra.norm ℤ α = (5 : ℤ) ^ (2 * h + L) ∧
          ringContentVal 5 (α * α) = h ∧
          min (ringContentVal 5 (α * α))
            ((Algebra.norm ℤ α).natAbs.factorization 5 - ringContentVal 5 (α * α)) = h := by
  have hns : NonSquareDisc 0 1 := nonSquareDisc_of_neg (by decide)
  have hmax : MaximalOrder 0 1 := maximalOrder_of_bound (d := 4) (by decide) (by decide)
    (by simp [LocallyMaximalAt, disc]) (fun p hp hp2 hle _ => by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      nlinarith)
  have hIrr : Fact (Irreducible (quadPoly 0 1)) := ⟨quadPoly_irreducible hns⟩
  refine ⟨hIrr, quadField_finrank 0 1, hmax, ?_⟩
  obtain ⟨B⟩ := quadField_exists_qIntBasis (T := 0) (D := 1) hmax
  refine ⟨B, fun h L hh hL => ?_⟩
  have hres := abstract_C1_sharpness_split_five_family B hh hL
  exact ⟨hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- **Non-Vacuity 2 (`ℚ(√(-3))`, Eisenstein `T = 1, D = 1`, `Δ = -3`)**:
Verifies `QuadField 1 1` is a quadratic number field with `QIntBasis (𝓞 _) 1 1`, instantiating
`abstract_C1_sharpness_inert_two` across all `h ≥ 1`. -/
theorem nonvacuity_eisenstein :
    ∃ (hIrr : Fact (Irreducible (quadPoly 1 1))),
      let _ := hIrr
      Module.finrank ℚ (QuadField 1 1) = 2 ∧
      MaximalOrder 1 1 ∧
      ∃ B : QIntBasis (𝓞 (QuadField 1 1)) 1 1,
        ∀ h : ℕ, 1 ≤ h →
          let hf : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
          let α : quadraticOrder (QuadField 1 1) (2 ^ h) := (B.orderBasis hf).ofCoord ⟨0, 1⟩
          IsPrimitive α ∧
          Algebra.norm ℤ α = (2 : ℤ) ^ (2 * h) ∧
          ringContentVal 2 (α * α) = h ∧
          min (ringContentVal 2 (α * α))
            ((Algebra.norm ℤ α).natAbs.factorization 2 - ringContentVal 2 (α * α)) = h := by
  have hns : NonSquareDisc 1 1 := nonSquareDisc_of_neg (by decide)
  have hmax : MaximalOrder 1 1 := maximalOrder_of_bound (d := 3) (by decide) (by decide)
    (by simp [LocallyMaximalAt, disc]) (fun p hp hp2 hle _ => by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      nlinarith)
  have hIrr : Fact (Irreducible (quadPoly 1 1)) := ⟨quadPoly_irreducible hns⟩
  refine ⟨hIrr, quadField_finrank 1 1, hmax, ?_⟩
  obtain ⟨B⟩ := quadField_exists_qIntBasis (T := 1) (D := 1) hmax
  refine ⟨B, fun h hh => ?_⟩
  have hres := abstract_C1_sharpness_inert_two B hh
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-- **Non-Vacuity 3 (`ℚ(√(-7))`, `T = 1, D = 2`, `Δ = -7`, split `p = 2` & inert `p = 3`)**:
Verifies `QuadField 1 2` is a quadratic number field with `QIntBasis (𝓞 _) 1 2` and
`NumberField.discr (QuadField 1 2) % 8 = 1`, instantiating `abstract_C1_sharpness_inert_three`
and the split-2 positive residual hypothesis of `abstract_C0_split_two_positive_residual`. -/
theorem nonvacuity_disc_neg_seven :
    ∃ (hIrr : Fact (Irreducible (quadPoly 1 2))),
      let _ := hIrr
      Module.finrank ℚ (QuadField 1 2) = 2 ∧
      NumberField.discr (QuadField 1 2) = -7 ∧
      NumberField.discr (QuadField 1 2) % 8 = 1 ∧
      ∃ B : QIntBasis (𝓞 (QuadField 1 2)) 1 2,
        ∀ h : ℕ, 1 ≤ h →
          let hf : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by decide)
          let α : quadraticOrder (QuadField 1 2) (3 ^ h) := (B.orderBasis hf).ofCoord ⟨0, 1⟩
          IsPrimitive α ∧
          (Algebra.norm ℤ α).natAbs.factorization 3 = 2 * h ∧
          ringContentVal 3 (α * α) = h ∧
          min (ringContentVal 3 (α * α))
            ((Algebra.norm ℤ α).natAbs.factorization 3 - ringContentVal 3 (α * α)) = h := by
  have hns : NonSquareDisc 1 2 := nonSquareDisc_of_neg (by decide)
  have hmax : MaximalOrder 1 2 := maximalOrder_of_bound (d := 7) (by decide) (by decide)
    (by simp [LocallyMaximalAt, disc]) (fun p hp hp2 hle _ => by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      nlinarith)
  have hIrr : Fact (Irreducible (quadPoly 1 2)) := ⟨quadPoly_irreducible hns⟩
  obtain ⟨B⟩ := quadField_exists_qIntBasis (T := 1) (D := 2) hmax
  have hdiscr : NumberField.discr (QuadField 1 2) = -7 := by
    rw [ringOfIntegers_discr_eq B]
    decide
  refine ⟨hIrr, quadField_finrank 1 2, hdiscr, by rw [hdiscr]; decide, B, fun h hh => ?_⟩
  have hres := abstract_C1_sharpness_inert_three B hh
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- **Non-Vacuity 4 (`ℚ(√(-2))`, `T = 0, D = 2`, `Δ = -8`, Wild Ramification at `p = 2`)**:
Verifies `QuadField 0 2` is a quadratic number field with `QIntBasis (𝓞 _) 0 2`, instantiating
`abstract_C1_sharpness_ramified_all_primes` at `p = 2` across all `h ≥ 1`. -/
theorem nonvacuity_wild_ramified_two :
    ∃ (hIrr : Fact (Irreducible (quadPoly 0 2))),
      let _ := hIrr
      Module.finrank ℚ (QuadField 0 2) = 2 ∧
      NumberField.discr (QuadField 0 2) = -8 ∧
      ∃ B : QIntBasis (𝓞 (QuadField 0 2)) 0 2,
        ∀ h : ℕ, 1 ≤ h →
          let hf : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
          let α : quadraticOrder (QuadField 0 2) (2 ^ h) := (B.orderBasis hf).ofCoord ⟨0, 1⟩
          let β : quadraticOrder (QuadField 0 2) (2 ^ h) := (B.orderBasis hf).ofCoord ⟨(2 : ℤ) ^ h, 1⟩
          IsPrimitive α ∧ IsPrimitive β ∧
          (Algebra.norm ℤ α).natAbs.factorization 2 = 2 * h + 1 ∧
          (Algebra.norm ℤ β).natAbs.factorization 2 = 2 * h ∧
          ringContentVal 2 (α * β) = h ∧
          min (ringContentVal 2 (α * β))
            (min ((Algebra.norm ℤ α).natAbs.factorization 2)
              ((Algebra.norm ℤ β).natAbs.factorization 2) - ringContentVal 2 (α * β)) = h := by
  have hns : NonSquareDisc 0 2 := nonSquareDisc_of_neg (by decide)
  have hmax : MaximalOrder 0 2 := maximalOrder_of_bound (d := 8) (by decide) (by decide)
    (by simp [LocallyMaximalAt, disc]) (fun p hp hp2 hle _ => by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      nlinarith)
  have hIrr : Fact (Irreducible (quadPoly 0 2)) := ⟨quadPoly_irreducible hns⟩
  obtain ⟨B⟩ := quadField_exists_qIntBasis (T := 0) (D := 2) hmax
  have hdiscr : NumberField.discr (QuadField 0 2) = -8 := by
    rw [ringOfIntegers_discr_eq B]
    decide
  refine ⟨hIrr, quadField_finrank 0 2, hdiscr, B, fun h hh => ?_⟩
  have hres := abstract_C1_sharpness_ramified_all_primes (p := 2) (h := h) B Nat.prime_two hh
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-- **Non-Vacuity 5 (`ℚ(√(-5))`, `T = 0, D = 5`, `Δ = -20`, Non-UFD Class Number 2)**:
Verifies `QuadField 0 5` is a quadratic number field with `QIntBasis (𝓞 _) 0 5` and
`NumberField.discr = -20`, instantiating `abstract_C1_sharpness_universal` for all `f ≥ 1` and `p`. -/
theorem nonvacuity_nonUFD_neg_five :
    ∃ (hIrr : Fact (Irreducible (quadPoly 0 5))),
      let _ := hIrr
      Module.finrank ℚ (QuadField 0 5) = 2 ∧
      NumberField.discr (QuadField 0 5) = -20 ∧
      Nonempty (QIntBasis (𝓞 (QuadField 0 5)) 0 5) ∧
      ∀ {f p : ℕ}, 1 ≤ f → p.Prime →
        ∃ α β : quadraticOrder (QuadField 0 5) f,
          IsPrimitive α ∧ IsPrimitive β ∧
          Algebra.norm ℤ α ≠ 0 ∧ Algebra.norm ℤ β ≠ 0 ∧
          let M := min ((Algebra.norm ℤ α).natAbs.factorization p) ((Algebra.norm ℤ β).natAbs.factorization p)
          let t := ringContentVal p (α * β)
          t ≤ M ∧ min t (M - t) = f.factorization p := by
  have hns : NonSquareDisc 0 5 := nonSquareDisc_of_neg (by decide)
  have hmax : MaximalOrder 0 5 := maximalOrder_of_bound (d := 20) (by decide) (by decide)
    (by simp [LocallyMaximalAt, disc]) (fun p hp hp2 hle hdvd => by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hp4 : p ≤ 4 := by nlinarith
      rcases (by omega : p = 3 ∨ p = 4) with rfl | rfl
      · exact absurd hdvd (by decide)
      · exact absurd ((isPrime_iff_natPrime 4).mp hp) (by decide))
  have hIrr : Fact (Irreducible (quadPoly 0 5)) := ⟨quadPoly_irreducible hns⟩
  obtain ⟨B⟩ := quadField_exists_qIntBasis (T := 0) (D := 5) hmax
  have hdiscr : NumberField.discr (QuadField 0 5) = -20 := by
    rw [ringOfIntegers_discr_eq B]
    decide
  refine ⟨hIrr, quadField_finrank 0 5, hdiscr, ⟨B⟩, fun {f p} hf hp => ?_⟩
  obtain ⟨α, β, ha, hb, _, _, hA, hB, ht⟩ :=
    abstract_C1_sharpness_universal (K := QuadField 0 5) (quadField_finrank 0 5) hf hp
  exact ⟨α, β, ha, hb, hA, hB, ht⟩

end ConcreteQuadField

end QuadraticPowerContentAbstract
