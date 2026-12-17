import QuadraticPowerContent.MixedPower
import QuadraticPowerContent.ConductorBound
import QuadraticPowerContent.ResidueCorrection

/-!
# Adversarial Counterexamples and Boundary Witnesses (F0–F4, CE01–CE11, I-CE-01, I-CE-02)

Every counterexample and boundary witness is verified via kernel-checked proofs only, with no unverified reflection or extra axioms.
-/

namespace QuadraticPowerContent

/-- **CE01**: Unrestricted `P3/P4` fails for squares in nonmaximal `Z[√-3]` (`T = 0, D = 3`),
yet the normalized element preserves a square norm (even though removed content `2` is non-square). -/
theorem CE01_nonmaximal_square_failure_and_norm_survival :
    let α : QPair := ⟨1, 1⟩
    let γ := α.mul 0 3 α
    α.Primitive ∧
    α.norm 0 3 = 2 ^ 2 ∧
    γ = ⟨-2, 2⟩ ∧
    γ.content = 2 ∧
    ¬ (∃ w : Nat, w ^ 2 = γ.content) ∧
    γ.content ≠ (Int.gcd (compY 0 1 1 1 1) 2) ^ 2 ∧
    γ.normalize = ⟨-1, 1⟩ ∧
    γ.normalize.norm 0 3 = 2 ^ 2 := by
  refine ⟨by change Int.gcd 1 1 = 1; decide, by simp [QPair.norm, qNorm], by simp [QPair.mul, compX, compY],
    by simp [QPair.mul, compX, compY, QPair.content], ?_, by simp [QPair.mul, compX, compY, QPair.content],
    by simp [QPair.mul, compX, compY, QPair.normalize, QPair.content],
    by simp [QPair.mul, compX, compY, QPair.normalize, QPair.content, QPair.norm, qNorm]⟩
  rintro ⟨w, hw⟩
  have h1 : w ≤ 1 ∨ 2 ≤ w := by omega
  rcases h1 with hle | hge
  · have : w ^ 2 ≤ 1 := by
      have : w * w ≤ 1 * 1 := Nat.mul_le_mul hle hle
      simpa [Nat.pow_succ, Nat.pow_one] using this
    simp [QPair.mul, compX, compY, QPair.content] at hw; omega
  · have : 4 ≤ w ^ 2 := by
      have : 2 * 2 ≤ w * w := Nat.mul_le_mul hge hge
      simpa [Nat.pow_succ, Nat.pow_one] using this
    simp [QPair.mul, compX, compY, QPair.content] at hw; omega

/-- **CE02**: Odd exponent `k = 3` also fails in nonmaximal `Z[√-7]` (`T = 0, D = 7`),
and normalization fails to preserve a cube norm (`norm = 16`). -/
theorem CE02_odd_cube_and_norm_failure :
    let α : QPair := ⟨1, 1⟩
    let γ := α.mul 0 7 α
    α.Primitive ∧
    α.norm 0 7 = 2 ^ 3 ∧
    γ = ⟨-6, 2⟩ ∧
    γ.content = 2 ∧
    ¬ (∃ w : Nat, w ^ 3 = γ.content) ∧
    γ.normalize = ⟨-3, 1⟩ ∧
    γ.normalize.norm 0 7 = 16 ∧
    ¬ (∃ w : Nat, w ^ 3 = (γ.normalize.norm 0 7).natAbs) := by
  have hγ : (⟨1, 1⟩ : QPair).mul 0 7 ⟨1, 1⟩ = ⟨-6, 2⟩ := by simp [QPair.mul, compX, compY]
  refine ⟨by change Int.gcd 1 1 = 1; decide, by simp [QPair.norm, qNorm], hγ, by rw [hγ]; decide, ?_,
    by rw [hγ]; simp [QPair.normalize, QPair.content]; decide,
    by rw [hγ]; simp [QPair.normalize, QPair.content, QPair.norm, qNorm]; decide, ?_⟩
  · rintro ⟨w, hw⟩
    rw [hγ] at hw
    have hc : (⟨-6, 2⟩ : QPair).content = 2 := by decide
    rw [hc] at hw
    rcases (by omega : w ≤ 1 ∨ 2 ≤ w) with hle | hge
    · have : w ^ 3 ≤ 1 := by
        simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
      omega
    · have : 8 ≤ w ^ 3 := by
        simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
      omega
  · rintro ⟨w, hw⟩
    have hn : (({ a := 1, b := 1 } : QPair).mul 0 7 { a := 1, b := 1 }).normalize.norm 0 7 = 16 := by
      rw [hγ]; simp [QPair.normalize, QPair.content, QPair.norm, qNorm]; decide
    rw [hn] at hw
    change w ^ 3 = 16 at hw
    rcases (by omega : w ≤ 2 ∨ 3 ≤ w) with hle | hge
    · have : w ^ 3 ≤ 8 := by
        simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
      omega
    · have : 27 ≤ w ^ 3 := by
        simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
      omega

/-- **CE02b**: Nonmaximal failure at odd conductor prime `p = 5` in `Z[5i]` (`T = 0, D = 25`), `k = 3`. -/
theorem CE02b_conductor_five_cube_failure :
    let α : QPair := ⟨10, 1⟩
    let γ := α.mul 0 25 α
    α.Primitive ∧
    α.norm 0 25 = 5 ^ 3 ∧
    γ = ⟨75, 20⟩ ∧
    γ.content = 5 ∧
    ¬ (∃ w : Nat, w ^ 3 = γ.content) := by
  have hγ : (⟨10, 1⟩ : QPair).mul 0 25 ⟨10, 1⟩ = ⟨75, 20⟩ := by simp [QPair.mul, compX, compY]
  refine ⟨by change Int.gcd 10 1 = 1; decide, by simp [QPair.norm, qNorm], hγ, by rw [hγ]; decide, ?_⟩
  rintro ⟨w, hw⟩
  rw [hγ] at hw
  have hc : (⟨75, 20⟩ : QPair).content = 5 := by decide
  rw [hc] at hw
  rcases (by omega : w ≤ 1 ∨ 2 ≤ w) with hle | hge
  · have : w ^ 3 ≤ 1 := by
      simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
    omega
  · have : 8 ≤ w ^ 3 := by
      simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
    omega

/-- **CE03 (Universal `k ≥ 2` Disproof of Unrestricted P2/P3/P4)**:
For EVERY `k ≥ 2`, `D = 2^k - 1` defines an order nonmaximal at `p = 2`,
where `α = (1, 1)` is primitive of norm `2^k`, while `α * α = (2 - 2^k, 2)`
has content `2` (never a `k`-th power) and `y = 2` violates `2^k ∣ y` (unrestricted P2). -/
theorem CE03_universal_nonmaximal_failure (k : Nat) (hk : 2 ≤ k) :
    let D : Int := (2 : Int) ^ k - 1
    let α : QPair := ⟨1, 1⟩
    let γ := α.mul 0 D α
    ¬ LocallyMaximalAt 0 D 2 ∧
    α.Primitive ∧
    α.norm 0 D = (2 : Int) ^ k ∧
    γ = ⟨2 - (2 : Int) ^ k, 2⟩ ∧
    γ.content = 2 ∧
    ¬ (∃ w : Nat, w ^ k = γ.content) ∧
    (2 : Int) ∣ γ.b ∧ ¬ (2 : Int) ^ k ∣ γ.b := by
  intro D α γ
  have hnot_max : ¬ LocallyMaximalAt 0 D 2 := by
    simp only [LocallyMaximalAt, ite_true, disc]
    have hk_sub : k = (k - 2) + 2 := by omega
    have h16 : (16 : Int) ∣ 4 * (2 : Int) ^ k := by
      rw [hk_sub, Int.pow_add]
      have : (4 : Int) * ((2 : Int) ^ (k - 2) * (2 : Int) ^ 2) = 16 * (2 : Int) ^ (k - 2) := by grind
      rw [this]; exact Int.dvd_mul_right 16 _
    have hdisc_eq : (0 : Int) ^ 2 - 4 * ((2 : Int) ^ k - 1) = (- (4 * (2 : Int) ^ k)) + 4 := by grind
    have h2 : (2 : Int) ∣ (0 : Int) ^ 2 - 4 * ((2 : Int) ^ k - 1) := by
      rw [hdisc_eq]
      have : (- (4 * (2 : Int) ^ k)) + 4 = 2 * (- (2 * (2 : Int) ^ k) + 2) := by grind
      rw [this]; exact Int.dvd_mul_right 2 _
    have hmod : ((0 : Int) ^ 2 - 4 * ((2 : Int) ^ k - 1)) % 16 = 4 := by
      rw [hdisc_eq]
      rcases h16 with ⟨m, hm⟩
      have heq : -(4 * (2 : Int) ^ k) + 4 = 4 + 16 * (-m) := by rw [hm]; grind
      rw [heq, Int.add_mul_emod_self_left]
      decide
    rintro (hnd | h8 | h12)
    · exact hnd h2
    · omega
    · omega
  have hα_prim : α.Primitive := by change Int.gcd 1 1 = 1; decide
  have hnorm : α.norm 0 D = (2 : Int) ^ k := by simp [α, QPair.norm, qNorm, D]; omega
  have hγ_eq : γ = ⟨2 - (2 : Int) ^ k, 2⟩ := by
    simp [γ, α, QPair.mul, compX, compY, D]; omega
  have hcont : γ.content = 2 := by
    rw [hγ_eq]
    change Int.gcd (2 - (2 : Int) ^ k) 2 = 2
    have h2pow : (2 : Int) ∣ (2 : Int) ^ k := by
      rw [show k = (k - 1) + 1 by omega, Int.pow_succ]; exact Int.dvd_mul_left _ _
    have h2x : (2 : Int) ∣ 2 - (2 : Int) ^ k := Int.dvd_sub (Int.dvd_refl 2) h2pow
    rcases h2x with ⟨m, hm⟩
    rw [hm]
    change Int.gcd (2 * m) (2 * 1) = 2
    rw [Int.gcd_mul_left, Int.gcd_one_right]
    rfl
  refine ⟨hnot_max, hα_prim, hnorm, hγ_eq, hcont, ?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    rw [hcont] at hw
    rcases (by omega : w ≤ 1 ∨ 2 ≤ w) with hle | hge
    · have hw1 : w ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hle k
      rw [Nat.one_pow] at hw1; omega
    · have h2le : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have hwk : 2 ^ k ≤ w ^ k := Nat.pow_le_pow_left hge k
      have : 4 ≤ w ^ k := by omega
      omega
  · rw [hγ_eq]; exact Int.dvd_refl 2
  · rw [hγ_eq]
    intro hdvd
    have : 2 ^ k ∣ 2 := Int.ofNat_dvd_left.mp (by rw [Int.natCast_pow]; exact hdvd)
    have hle : 2 ^ k ≤ 2 := Nat.le_of_dvd (by decide) this
    have h2le : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega

/-- **CE04 (F1 Disproof)**: Perfect `k`-th-power content does NOT imply `P3`:
in `T = 0, D = 12, k = 2`, `α = (2, 1)` has `A = 16 = 4^2`, product `(-8, 4)`
has square content `4 = 2^2`, yet `(gcd(y, q))^2 = 16 ≠ 4`. -/
theorem CE04_kth_power_content_not_imply_P3 :
    let α : QPair := ⟨2, 1⟩
    let γ := α.mul 0 12 α
    α.Primitive ∧
    α.norm 0 12 = 4 ^ 2 ∧
    γ = ⟨-8, 4⟩ ∧
    γ.content = 2 ^ 2 ∧
    (Int.gcd γ.b 4) ^ 2 = 16 ∧
    γ.content ≠ (Int.gcd γ.b 4) ^ 2 := by
  refine ⟨by change Int.gcd 2 1 = 1; decide, by simp [QPair.norm, qNorm], by simp [QPair.mul, compX, compY],
    by simp [QPair.mul, compX, compY, QPair.content]; decide,
    by simp [QPair.mul, compX, compY],
    by simp [QPair.mul, compX, compY, QPair.content]; decide⟩

/-- **CE05 & I-CE-01 (F2 & `p^h S` Input-Residue Disproof)**:
In `Z[3i]` (`T = 0, D = 9`, `p = 3`, `h = 1`), `α = (3, 1)`, `β1 = (3, 1)`, `β2 = (3, -1)`
are all primitive of norm `18`; ambient coordinates `β1_S = (3, 3)`, `β2_S = (3, -3)` satisfy
`β1_S ≡ β2_S (mod 3 Z[i])`; ambient products `(0, 18)` and `(18, 0)` both have ambient content `18` (`v_3 = 2`);
yet order contents in `Z[3i]` are `6` (`v_3 = 1`) and `18` (`v_3 = 2`). -/
theorem CE05_and_ICE01_ambient_and_phS_insufficient :
    let α : QPair := ⟨3, 1⟩
    let β1 : QPair := ⟨3, 1⟩
    let β2 : QPair := ⟨3, -1⟩
    let β1S : QPair := ⟨3, 3⟩
    let β2S : QPair := ⟨3, -3⟩
    let γ1 := α.mul 0 9 β1
    let γ2 := α.mul 0 9 β2
    α.Primitive ∧ β1.Primitive ∧ β2.Primitive ∧
    α.norm 0 9 = 18 ∧ β1.norm 0 9 = 18 ∧ β2.norm 0 9 = 18 ∧
    (3 : Int) ∣ β1S.a - β2S.a ∧ (3 : Int) ∣ β1S.b - β2S.b ∧
    γ1 = ⟨0, 6⟩ ∧ γ2 = ⟨18, 0⟩ ∧
    γ1.content = 6 ∧ γ2.content = 18 ∧
    natVal 3 γ1.content = 1 ∧ natVal 3 γ2.content = 2 ∧
    natVal 3 (⟨0, 18⟩ : QPair).content = 2 ∧ natVal 3 (⟨18, 0⟩ : QPair).content = 2 := by
  have hγ1c : natVal 3 6 = 1 := by
    rw [show (6 : Nat) = 3 * 2 by decide, natVal_mul isPrime_three (by decide) (by decide),
        natVal_prime_self isPrime_three, natVal_of_not_dvd (by decide) (by decide)]
  have hγ2c : natVal 3 18 = 2 := by
    rw [show (18 : Nat) = 3 ^ 2 * 2 by decide, natVal_mul isPrime_three (by decide) (by decide),
        natVal_prime_pow isPrime_three, natVal_of_not_dvd (by decide) (by decide)]
  refine ⟨by change Int.gcd 3 1 = 1; decide, by change Int.gcd 3 1 = 1; decide,
    by change Int.gcd 3 (-1) = 1; decide,
    by simp [QPair.norm, qNorm], by simp [QPair.norm, qNorm], by simp [QPair.norm, qNorm],
    by decide, by decide,
    by simp [QPair.mul, compX, compY], by simp [QPair.mul, compX, compY],
    by simp [QPair.mul, compX, compY, QPair.content],
    by simp [QPair.mul, compX, compY, QPair.content],
    by simp [QPair.mul, compX, compY, QPair.content]; exact hγ1c,
    by simp [QPair.mul, compX, compY, QPair.content]; exact hγ2c,
    by simp [QPair.content]; exact hγ2c,
    by simp [QPair.content]; exact hγ2c⟩

/-- **I-CE-02 (R1 Higher-Depth `p = 2, h = 2` Perturbation Witness)**:
In `Z[4i]` (`T = 0, D = 16`), perturbing `(10101076, 683371)` and `(-109728804, 879463)`
modulo `2^2 Z[i]` (`p^h S`) to `(10101056, 683369)` and `(-109728832, 879459)`
preserves primitivity and `p^h Z[i]`-residues, yet changes `v_2(content)` from `5` to `4`. -/
theorem ICE02_higher_depth_prime_two_witness :
    let α1 : QPair := ⟨10101076, 683371⟩
    let β1 : QPair := ⟨-109728804, 879463⟩
    let α2 : QPair := ⟨10101056, 683369⟩
    let β2 : QPair := ⟨-109728832, 879459⟩
    α1.Primitive ∧ β1.Primitive ∧ α2.Primitive ∧ β2.Primitive ∧
    (4 : Int) ∣ α2.a - α1.a ∧ (4 : Int) ∣ 4 * α2.b - 4 * α1.b ∧
    (4 : Int) ∣ β2.a - β1.a ∧ (4 : Int) ∣ 4 * β2.b - 4 * β1.b ∧
    natVal 2 (α1.mul 0 16 β1).content = 5 ∧
    natVal 2 (α2.mul 0 16 β2).content = 4 := by
  intro α1 β1 α2 β2
  have hα1p : α1.Primitive := by change Int.gcd 10101076 683371 = 1; decide
  have hβ1p : β1.Primitive := by change Int.gcd (-109728804) 879463 = 1; decide
  have hα2p : α2.Primitive := by change Int.gcd 10101056 683369 = 1; decide
  have hβ2p : β2.Primitive := by change Int.gcd (-109728832) 879459 = 1; decide
  have hmod1 : (4 : Int) ∣ α2.a - α1.a := by decide
  have hmod2 : (4 : Int) ∣ 4 * α2.b - 4 * α1.b := by decide
  have hmod3 : (4 : Int) ∣ β2.a - β1.a := by decide
  have hmod4 : (4 : Int) ∣ 4 * β2.b - 4 * β1.b := by decide
  have hv1 : natVal 2 (α1.mul 0 16 β1).content = 5 := by
    have hX : (32 : Int) ∣ (α1.mul 0 16 β1).a := by
      simp [α1, β1, QPair.mul, compX]
    have hY : (32 : Int) ∣ (α1.mul 0 16 β1).b := by
      simp [α1, β1, QPair.mul, compY]
    have hnot : ¬ (64 : Int) ∣ (α1.mul 0 16 β1).a := by
      simp [α1, β1, QPair.mul, compX]
    have hc_ne : (α1.mul 0 16 β1).content ≠ 0 := by
      intro h0
      have ha0 := (QPair.content_eq_zero_iff _).mp h0
      have : (α1.mul 0 16 β1).a = 0 := by rw [ha0]; rfl
      exact hnot (by rw [this]; exact Int.dvd_zero _)
    have hge : 5 ≤ natVal 2 (α1.mul 0 16 β1).content := by
      rw [← pow_dvd_iff_le_natVal isPrime_two.two_le hc_ne]
      exact Int.dvd_gcd (by simpa using hX) (by simpa using hY)
    have hlt : ¬ 6 ≤ natVal 2 (α1.mul 0 16 β1).content := by
      intro hle
      have hdvd := (pow_dvd_iff_le_natVal isPrime_two.two_le hc_ne).mpr hle
      have h64 : (64 : Int) ∣ (α1.mul 0 16 β1).a := by
        have hg : (64 : Int) ∣ ((α1.mul 0 16 β1).content : Int) := by
          have := Int.ofNat_dvd.mpr hdvd
          simpa using this
        exact Int.dvd_trans hg (Int.gcd_dvd_left _ _)
      exact hnot h64
    omega
  have hv2 : natVal 2 (α2.mul 0 16 β2).content = 4 := by
    have hX : (16 : Int) ∣ (α2.mul 0 16 β2).a := by
      simp [α2, β2, QPair.mul, compX]
    have hY : (16 : Int) ∣ (α2.mul 0 16 β2).b := by
      simp [α2, β2, QPair.mul, compY]
    have hnot : ¬ (32 : Int) ∣ (α2.mul 0 16 β2).a := by
      simp [α2, β2, QPair.mul, compX]
    have hc_ne : (α2.mul 0 16 β2).content ≠ 0 := by
      intro h0
      have ha0 := (QPair.content_eq_zero_iff _).mp h0
      have : (α2.mul 0 16 β2).a = 0 := by rw [ha0]; rfl
      exact hnot (by rw [this]; exact Int.dvd_zero _)
    have hge : 4 ≤ natVal 2 (α2.mul 0 16 β2).content := by
      rw [← pow_dvd_iff_le_natVal isPrime_two.two_le hc_ne]
      exact Int.dvd_gcd (by simpa using hX) (by simpa using hY)
    have hlt : ¬ 5 ≤ natVal 2 (α2.mul 0 16 β2).content := by
      intro hle
      have hdvd := (pow_dvd_iff_le_natVal isPrime_two.two_le hc_ne).mpr hle
      have h32 : (32 : Int) ∣ (α2.mul 0 16 β2).a := by
        have hg : (32 : Int) ∣ ((α2.mul 0 16 β2).content : Int) := by
          have := Int.ofNat_dvd.mpr hdvd
          simpa using this
        exact Int.dvd_trans hg (Int.gcd_dvd_left _ _)
      exact hnot h32
    omega
  exact ⟨hα1p, hβ1p, hα2p, hβ2p, hmod1, hmod2, hmod3, hmod4, hv1, hv2⟩

/-- **CE06**: Primitivity is necessary (`α = (2, 0), β = (1, 0)` in `Z[i]`, and swapped). -/
theorem CE06_primitivity_necessary :
    let α : QPair := ⟨2, 0⟩
    let β : QPair := ⟨1, 0⟩
    α.norm 0 1 = 2 ^ 2 ∧ β.norm 0 1 = 1 ^ 2 ∧
    (α.mul 0 1 β).content = 2 ∧ (β.mul 0 1 α).content = 2 ∧
    ¬ (∃ w : Nat, w ^ 2 = (α.mul 0 1 β).content) := by
  refine ⟨by simp [QPair.norm, qNorm], by simp [QPair.norm, qNorm],
    by simp [QPair.mul, compX, compY, QPair.content],
    by simp [QPair.mul, compX, compY, QPair.content], ?_⟩
  rintro ⟨w, hw⟩
  simp [QPair.mul, compX, compY, QPair.content] at hw
  rcases (by omega : w ≤ 1 ∨ 2 ≤ w) with hle | hge
  · have : w ^ 2 ≤ 1 := by simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul hle hle
    omega
  · have : 4 ≤ w ^ 2 := by simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul hge hge
    omega

/-- **CE07**: Power-norm hypothesis is necessary (`(3+4i)(2-i) = 10+5i` in `Z[i]`). -/
theorem CE07_power_norm_necessary :
    let α : QPair := ⟨3, 4⟩
    let β : QPair := ⟨2, -1⟩
    α.Primitive ∧ β.Primitive ∧
    α.norm 0 1 = 5 ^ 2 ∧ β.norm 0 1 = 5 ∧
    α.mul 0 1 β = ⟨10, 5⟩ ∧
    (α.mul 0 1 β).content = 5 ∧
    ¬ (∃ w : Nat, w ^ 2 = (α.mul 0 1 β).content) := by
  have hγ : (⟨3, 4⟩ : QPair).mul 0 1 ⟨2, -1⟩ = ⟨10, 5⟩ := by simp [QPair.mul, compX, compY]
  refine ⟨by change Int.gcd 3 4 = 1; decide, by change Int.gcd 2 (-1) = 1; decide,
    by simp [QPair.norm, qNorm], by simp [QPair.norm, qNorm],
    hγ, by rw [hγ]; decide, ?_⟩
  rintro ⟨w, hw⟩
  rw [hγ] at hw
  have hc : (⟨10, 5⟩ : QPair).content = 5 := by decide
  rw [hc] at hw
  rcases (by omega : w ≤ 2 ∨ 3 ≤ w) with hle | hge
  · have : w ^ 2 ≤ 4 := by simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul hle hle
    omega
  · have : 9 ≤ w ^ 2 := by simpa [Nat.pow_succ, Nat.pow_one] using Nat.mul_le_mul hge hge
    omega

/-- **CE08 (F3 Disproof — Non-UFD Compatibility)**:
In the maximal non-UFD order `Z[√(-5)]` (`T = 0, D = 5`), `α = 2 + √(-5)` is primitive
with norm `9 = 3^2`, product `(2 + √(-5))(2 - √(-5)) = 9` has content `9 = 3^2`,
yet `α` is NOT a unit multiple of any square `u * z^2`. -/
theorem CE08_nonUFD_not_square_up_to_unit :
    let α : QPair := ⟨2, 1⟩
    MaximalOrder 0 5 ∧
    α.Primitive ∧
    α.norm 0 5 = 3 ^ 2 ∧
    α.mul 0 5 (α.conj 0) = ⟨9, 0⟩ ∧
    (α.mul 0 5 (α.conj 0)).content = 3 ^ 2 ∧
    (∀ u v x y : Int, qNorm 0 5 u v = 1 →
      (⟨u, v⟩ : QPair).mul 0 5 ((⟨x, y⟩ : QPair).mul 0 5 ⟨x, y⟩) ≠ α) := by
  refine ⟨?_, by change Int.gcd 2 1 = 1; decide, by simp [QPair.norm, qNorm],
    by simp [QPair.mul, QPair.conj, compX, compY],
    by simp [QPair.mul, QPair.conj, compX, compY, QPair.content], ?_⟩
  · intro p hp
    by_cases hp2 : p = 2
    · subst hp2; simp [LocallyMaximalAt, disc]
    · simp only [LocallyMaximalAt, hp2, ite_false]
      intro hsq
      have hdisc : disc 0 5 = -20 := by simp [disc]
      rw [hdisc] at hsq
      have hp_le : p * p ≤ 20 := by
        have hnat : p ^ 2 ∣ 20 := by
          have hd := Int.ofNat_dvd_left.mp (by rw [← Int.natCast_pow] at hsq; exact hsq)
          simpa using hd
        simpa [Nat.pow_succ, Nat.pow_one] using Nat.le_of_dvd (by decide) hnat
      have hp5 : p = 2 ∨ p = 3 ∨ p = 4 := by
        have hp2_le := hp.two_le
        have hlt : p < 5 := by
          apply Classical.byContradiction
          intro hge
          have h5 : 5 ≤ p := by omega
          have h25 : 5 * 5 ≤ p * p := Nat.mul_le_mul h5 h5
          omega
        omega
      rcases hp5 with rfl | rfl | rfl
      · exact hp2 rfl
      · revert hsq; decide
      · rcases hp.2 2 (by decide) with h1 | h4 <;> omega
  · intro u v x y huv heq
    have huv' : u ^ 2 + 5 * v ^ 2 = 1 := by simpa [qNorm] using huv
    have hv0 : v = 0 := by
      have hu2 : 0 ≤ u ^ 2 := Int.sq_nonneg u
      have hv_cases : v = 0 ∨ 1 ≤ v ^ 2 := by
        rcases Int.lt_trichotomy v 0 with hlt | heq0 | hgt
        · right
          have hvle : v ≤ -1 := by omega
          have hnonneg : 0 ≤ (-v - 1) ^ 2 := Int.sq_nonneg (-v - 1)
          have hsq : v ^ 2 = (-v - 1) ^ 2 + 2 * (-v - 1) + 1 := by grind
          omega
        · exact Or.inl heq0
        · right
          have hvge : 1 ≤ v := by omega
          have hnonneg : 0 ≤ (v - 1) ^ 2 := Int.sq_nonneg (v - 1)
          have hsq : v ^ 2 = (v - 1) ^ 2 + 2 * (v - 1) + 1 := by grind
          omega
      rcases hv_cases with h0 | hge1
      · exact h0
      · omega
    rw [hv0] at huv'
    have hu_sq : u ^ 2 = 1 := by grind
    have hb_eq : ((⟨u, v⟩ : QPair).mul 0 5 ((⟨x, y⟩ : QPair).mul 0 5 ⟨x, y⟩)).b = u * (2 * x * y) := by
      rw [hv0]; simp [QPair.mul, compX, compY]; grind
    have hb1 := congrArg QPair.b heq
    rw [hb_eq] at hb1
    change u * (2 * x * y) = 1 at hb1
    have h2dvd : (2 : Int) ∣ (1 : Int) := by
      rw [← hb1, show u * (2 * x * y) = 2 * (u * x * y) by grind]
      exact Int.dvd_mul_right 2 _
    revert h2dvd; decide

/-- **CE09 (F4 Disproof — Arbitrary Integral Basis Change)**:
In the non-`(1, θ)` Gaussian integral basis `(1 + 3i, i)`, `3 + 4i = 3(1+3i) - 5i`
has norm `25` and square `(-7, 45)` of content `1`, whereas `gcd(45, 5)^2 = 25 ≠ 1`. -/
theorem CE09_basis_change_y_formula_fails :
    let fromAlt := fun u v : Int => (⟨u, 3 * u + v⟩ : QPair)
    let γ := (fromAlt 3 (-5)).mul 0 1 (fromAlt 3 (-5))
    (fromAlt 3 (-5) = ⟨3, 4⟩) ∧
    (⟨3, (-5 : Int)⟩ : QPair).Primitive ∧
    (fromAlt 3 (-5)).norm 0 1 = 5 ^ 2 ∧
    γ = fromAlt (-7) 45 ∧
    Int.gcd (-7) 45 = 1 ∧
    (Int.gcd 45 5) ^ 2 = 25 ∧
    Int.gcd (-7) 45 ≠ (Int.gcd 45 5) ^ 2 := by
  refine ⟨by decide, by change Int.gcd 3 (-5) = 1; decide, by simp [QPair.norm, qNorm],
    by decide, by decide, by decide, by decide⟩

/-- **CE10**: Mixed exponents `(r = 2, s = 3)` yield content `5^2 * 13^3`, not any `d`-th power for `d ≥ 2`. -/
theorem CE10_mixed_2_3_not_nontrivial_power :
    let α : QPair := ⟨-837, -116⟩
    let β : QPair := ⟨-524, 7⟩
    let γ := α.mul 0 1 β
    α.Primitive ∧ β.Primitive ∧
    α.norm 0 1 = 845 ^ 2 ∧ β.norm 0 1 = 65 ^ 3 ∧
    γ = ⟨439400, 54925⟩ ∧
    γ.content = 5 ^ 2 * 13 ^ 3 ∧
    ¬ (∃ d w : Nat, 2 ≤ d ∧ w ^ d = γ.content) := by
  have hαp : (⟨-837, -116⟩ : QPair).Primitive := by change Int.gcd (-837) (-116) = 1; decide
  have hβp : (⟨-524, 7⟩ : QPair).Primitive := by change Int.gcd (-524) 7 = 1; decide
  have hγ : (⟨-837, -116⟩ : QPair).mul 0 1 ⟨-524, 7⟩ = ⟨439400, 54925⟩ := by
    simp [QPair.mul, compX, compY]
  have hc : (⟨439400, 54925⟩ : QPair).content = 5 ^ 2 * 13 ^ 3 := by decide
  refine ⟨hαp, hβp, by simp [QPair.norm, qNorm], by simp [QPair.norm, qNorm],
    hγ, by rw [hγ]; exact hc, ?_⟩
  rintro ⟨d, w, hd, hw⟩
  rw [hγ, hc] at hw
  have hw0 : w ≠ 0 := by
    intro h0; subst h0; rw [Nat.zero_pow (by omega)] at hw; omega
  have hv5 := congrArg (natVal 5) hw
  have hv13 := congrArg (natVal 13) hw
  have h5v : natVal 5 (5 ^ 2 * 13 ^ 3) = 2 := by
    rw [natVal_mul isPrime_five (by decide) (by decide), natVal_prime_pow isPrime_five,
        natVal_of_not_dvd (by decide) (by decide)]
  have h13v : natVal 13 (5 ^ 2 * 13 ^ 3) = 3 := by
    rw [natVal_mul isPrime_thirteen (by decide) (by decide), natVal_of_not_dvd (by decide) (by decide),
        natVal_prime_pow isPrime_thirteen]
  rw [natVal_pow isPrime_five hw0, h5v] at hv5
  rw [natVal_pow isPrime_thirteen hw0, h13v] at hv13
  have hdvd : d ∣ Nat.gcd 2 3 := Nat.dvd_gcd ⟨natVal 5 w, hv5.symm⟩ ⟨natVal 13 w, hv13.symm⟩
  have h1 : Nat.gcd 2 3 = 1 := by decide
  rw [h1] at hdvd
  have := Nat.dvd_one.mp hdvd
  omega

/-- **CE11**: `P2` cannot omit `p ∣ q`: `(3 + 4i)^2` in `Z[i]` has `q = 5`, `y = 24`,
`3 ∣ 24`, `¬ 9 ∣ 24`, `¬ 3 ∣ 5`. -/
theorem CE11_P2_common_root_necessary :
    let α : QPair := ⟨3, 4⟩
    α.Primitive ∧
    α.norm 0 1 = 5 ^ 2 ∧
    compY 0 3 4 3 4 = 24 ∧
    (3 : Int) ∣ compY 0 3 4 3 4 ∧
    ¬ (3 : Int) ^ 2 ∣ compY 0 3 4 3 4 ∧
    ¬ (3 : Nat) ∣ 5 := by
  refine ⟨by change Int.gcd 3 4 = 1; decide, by simp [QPair.norm, qNorm], by simp [compY],
    by simp [compY], by simp [compY], by decide⟩

/-- **Eisenstein Boundary Witnesses (`y = 0` and `x = 0`) and Nonmaximal Individual Success**:
- Eisenstein `(T = -1, D = 1)`: `(8 + 3ω)(5 - 3ω) = 49` (`y = 0`), `(8 + 3ω)(3 + 8ω) = 49ω` (`x = 0`).
- Nonmaximal `Z[√(-3)]` (`T = 0, D = 3`): `(1 + √(-3))(1 - √(-3)) = 4`, content `4 = 2^2` succeeds. -/
theorem Eisenstein_and_nonmaximal_boundary_witnesses :
    (⟨8, 3⟩ : QPair).Primitive ∧ (⟨5, -3⟩ : QPair).Primitive ∧ (⟨3, 8⟩ : QPair).Primitive ∧
    (⟨8, 3⟩ : QPair).norm (-1) 1 = 7 ^ 2 ∧
    (⟨5, -3⟩ : QPair).norm (-1) 1 = 7 ^ 2 ∧
    (⟨3, 8⟩ : QPair).norm (-1) 1 = 7 ^ 2 ∧
    (⟨8, 3⟩ : QPair).mul (-1) 1 ⟨5, -3⟩ = ⟨49, 0⟩ ∧
    ((⟨8, 3⟩ : QPair).mul (-1) 1 ⟨5, -3⟩).content = 7 ^ 2 ∧
    (⟨8, 3⟩ : QPair).mul (-1) 1 ⟨3, 8⟩ = ⟨0, 49⟩ ∧
    ((⟨8, 3⟩ : QPair).mul (-1) 1 ⟨3, 8⟩).content = 7 ^ 2 ∧
    (⟨1, 1⟩ : QPair).mul 0 3 ⟨1, -1⟩ = ⟨4, 0⟩ ∧
    ((⟨1, 1⟩ : QPair).mul 0 3 ⟨1, -1⟩).content = 2 ^ 2 := by
  refine ⟨by change Int.gcd 8 3 = 1; decide,
    by change Int.gcd 5 (-3) = 1; decide,
    by change Int.gcd 3 8 = 1; decide,
    by simp [QPair.norm, qNorm], by simp [QPair.norm, qNorm], by simp [QPair.norm, qNorm],
    by simp [QPair.mul, compX, compY],
    by simp [QPair.mul, compX, compY, QPair.content],
    by simp [QPair.mul, compX, compY],
    by simp [QPair.mul, compX, compY, QPair.content],
    by simp [QPair.mul, compX, compY],
    by simp [QPair.mul, compX, compY, QPair.content]⟩

end QuadraticPowerContent
