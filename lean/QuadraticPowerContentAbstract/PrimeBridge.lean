import QuadraticPowerContent.LocalValuation
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Multiplicity

/-!
# S1-D Bridge 1: Primes, Valuations, and Fundamental Discriminants

Connects the self-contained elementary primitives in `QuadraticPowerContent`
(`IsPrime`, `natVal`, `intVal`, `MaximalOrder`, `disc`) to Mathlib's `Nat.Prime`,
`Nat.factorization`, `multiplicity`, and `Int.IsFundamentalDiscr`.
-/

namespace QuadraticPowerContentAbstract

open QuadraticPowerContent

/-- `QuadraticPowerContent.IsPrime` is equivalent to Mathlib's `Nat.Prime`. -/
theorem isPrime_iff_natPrime (p : ℕ) :
    QuadraticPowerContent.IsPrime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]
  rfl

/-- `QuadraticPowerContent.natVal` agrees with `Nat.factorization` for nonzero inputs. -/
theorem natVal_eq_factorization {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    QuadraticPowerContent.natVal p n = n.factorization p := by
  apply le_antisymm
  · rw [← hp.pow_dvd_iff_le_factorization hn]
    exact QuadraticPowerContent.pow_natVal_dvd
  · rw [← QuadraticPowerContent.pow_dvd_iff_le_natVal hp.two_le hn]
    exact Nat.ordProj_dvd n p

/-- `QuadraticPowerContent.intVal` agrees with `z.natAbs.factorization` for nonzero `z : ℤ`. -/
theorem intVal_eq_natAbs_factorization {p : ℕ} {z : ℤ} (hp : p.Prime) (hz : z ≠ 0) :
    QuadraticPowerContent.intVal p z = z.natAbs.factorization p := by
  exact natVal_eq_factorization hp (Int.natAbs_ne_zero.mpr hz)

/-- `QuadraticPowerContent.natVal` agrees with `multiplicity` over `ℕ` for nonzero inputs. -/
theorem natVal_eq_multiplicity {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    QuadraticPowerContent.natVal p n = multiplicity p n := by
  have hfin : FiniteMultiplicity p n := FiniteMultiplicity.of_prime_left hp.prime hn
  apply le_antisymm
  · rw [← hfin.pow_dvd_iff_le_multiplicity]
    exact QuadraticPowerContent.pow_natVal_dvd
  · rw [← QuadraticPowerContent.pow_dvd_iff_le_natVal hp.two_le hn]
    exact hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl

private theorem disc_emod_four (T D : ℤ) :
    QuadraticPowerContent.disc T D % 4 = 0 ∨ QuadraticPowerContent.disc T D % 4 = 1 := by
  dsimp [QuadraticPowerContent.disc]
  have hsq : T ^ 2 % 4 = 0 ∨ T ^ 2 % 4 = 1 := by
    let q := T / 2
    have hT : T % 2 = 0 ∨ T % 2 = 1 := by omega
    rcases hT with h0 | h1
    · have ht : T = 2 * q := by omega
      have hsq' : T ^ 2 = 4 * q ^ 2 := by rw [ht]; ring
      left; omega
    · have ht : T = 2 * q + 1 := by omega
      have hsq' : T ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [ht]; ring
      right; omega
  rcases hsq with h0 | h1 <;> omega

private theorem locallyMaximal_two_iff (T D : ℤ) :
    QuadraticPowerContent.LocallyMaximalAt T D 2 ↔
      ∀ x : ℤ, QuadraticPowerContent.disc T D = 4 * x → ¬ (4 : ℤ) ∣ x ∧ x % 4 ≠ 1 := by
  simp only [QuadraticPowerContent.LocallyMaximalAt, ite_true]
  constructor
  · intro hmax x hx
    have h2 : (2 : ℤ) ∣ QuadraticPowerContent.disc T D := ⟨2 * x, by rw [hx]; ring⟩
    rcases hmax with hnot | hmod
    · exact False.elim (hnot h2)
    · rcases hmod with h8 | h12 <;> refine ⟨?_, ?_⟩ <;> omega
  · intro h
    by_cases h2 : (2 : ℤ) ∣ QuadraticPowerContent.disc T D
    · right
      have hT2 : (2 : ℤ) ∣ T ^ 2 := by
        have heq : T ^ 2 = QuadraticPowerContent.disc T D + 4 * D := by
          dsimp [QuadraticPowerContent.disc]; ring
        rw [heq]
        exact Int.dvd_add h2 ⟨2 * D, by ring⟩
      have hT : (2 : ℤ) ∣ T :=
        (isPrime_iff_natPrime 2).mpr Nat.prime_two |>.dvd_pow_int hT2
      rcases hT with ⟨t, ht⟩
      have hx : QuadraticPowerContent.disc T D = 4 * (t ^ 2 - D) := by
        dsimp [QuadraticPowerContent.disc]; rw [ht]; ring
      obtain ⟨hnd4, hne1⟩ := h (t ^ 2 - D) hx
      have hx4 : (t ^ 2 - D) % 4 = 2 ∨ (t ^ 2 - D) % 4 = 3 := by
        have hdiv : ¬ (t ^ 2 - D) % 4 = 0 := fun h0 => hnd4 (Int.dvd_of_emod_eq_zero h0)
        omega
      rcases hx4 with h2' | h3'
      · left; omega
      · right; omega
    · exact Or.inl h2

/-- Global maximality in coordinates (`QuadraticPowerContent.MaximalOrder T D`) is equivalent to
`disc T D` being a fundamental discriminant in Mathlib (`Int.IsFundamentalDiscr`). -/
theorem maximalOrder_iff_isFundamentalDiscr (T D : ℤ) :
    QuadraticPowerContent.MaximalOrder T D ↔
      Int.IsFundamentalDiscr (QuadraticPowerContent.disc T D) := by
  rw [Int.isFundamentalDiscr_def]
  constructor
  · intro hmax
    refine ⟨disc_emod_four T D, (locallyMaximal_two_iff T D).mp (hmax 2 QuadraticPowerContent.isPrime_two), ?_⟩
    intro p hp hpodd
    have hpne2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hpodd
    have hloc := hmax p ((isPrime_iff_natPrime p).mpr hp)
    simpa [QuadraticPowerContent.LocallyMaximalAt, hpne2] using hloc
  · rintro ⟨_, h2, hodd⟩ p hp
    have hp' : p.Prime := (isPrime_iff_natPrime p).mp hp
    by_cases hp2 : p = 2
    · subst hp2
      exact (locallyMaximal_two_iff T D).mpr h2
    · have hpodd : Odd p := hp'.odd_of_ne_two hp2
      simpa [QuadraticPowerContent.LocallyMaximalAt, hp2] using hodd p hp' hpodd

end QuadraticPowerContentAbstract
