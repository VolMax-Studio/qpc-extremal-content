import QuadraticPowerContentAbstract.QuadraticOrderEquiv
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# S1-D Bridge 3: Dedekind-Domain Ideal Factorization and Ambient Content (`DEF-01` / `LEM-PO01`)

Proves the Dedekind-domain prime-ideal content formula in any number field `K`:
* `ambient_content_eq_inf_primesOver` (`LEM-PO01`):
  `v_p(c_{O_K}(γ)) = min_{P ∣ p} ⌊ v_P(γ) / e(P/p) ⌋`.
* `prime_ideal_multiplicity_prod`: prime-ideal valuation additivity over finite products.
* `ambient_prod_content_eq_inf_sum` (`DEF-01` product form):
  `v_p(c_{O_K}(∏ α_i)) = min_{P ∣ p} ⌊ (∑ v_P(α_i)) / e(P/p) ⌋`.
-/

namespace QuadraticPowerContentAbstract

open scoped NumberField
open IsDedekindDomain

theorem prime_int_ideal_ne_bot {p : ℕ} (hp : p.Prime) :
    Ideal.span {(p : ℤ)} ≠ ⊥ :=
  Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)

theorem prime_int_ideal_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal := by
  have hirr : Irreducible (p : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  exact PrincipalIdealRing.isMaximal_of_irreducible hirr

theorem primesOverFinset_nonempty (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).Nonempty := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := prime_int_ideal_isMaximal hp
  obtain ⟨P, hPm, hlie⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  refine ⟨P, ?_⟩
  rw [IsDedekindDomain.mem_primesOverFinset_iff (prime_int_ideal_ne_bot hp) (𝓞 K)]
  exact ⟨hPm.isPrime, hlie⟩

private theorem finiteMultiplicity_prime_ideal_span {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {γ : 𝓞 K} (hγ : γ ≠ 0) :
    FiniteMultiplicity P (Ideal.span {γ}) := by
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hI_ne : Ideal.span {γ} ≠ 0 := by
    rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hγ
  exact FiniteMultiplicity.of_prime_left hP_prime hI_ne

private theorem primesOverFinset_coprime {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {P Q : Ideal (𝓞 K)}
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hQ : Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hne : P ≠ Q) :
    IsCoprime P Q := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := prime_int_ideal_isMaximal hp
  have hpb := prime_int_ideal_ne_bot hp
  rw [IsDedekindDomain.mem_primesOverFinset_iff hpb (𝓞 K)] at hP hQ
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpb hP
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpb hQ
  have hP_max : P.IsMaximal := Ideal.IsPrime.isMaximal hP.1 hP0
  have hQ_max : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 hQ0
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  have hle : Q ≤ P := by
    have hP_eq : P = P ⊔ Q := hP_max.eq_of_le htop le_sup_left
    rw [hP_eq]
    exact le_sup_right
  exact hne (hQ_max.eq_of_le hP_max.ne_top hle).symm

/-- **DEF-01 Divisibility Characterization (`p^r ∣ γ` in `𝓞 K` via prime ideals over `p`)**:
For any number field `K`, prime `p`, nonzero `γ : 𝓞 K`, and exponent `r : ℕ`,
`(p : 𝓞 K) ^ r ∣ γ` iff `r ≤ v_P(γ) / e(P/p)` for every prime ideal `P` lying above `(p)`. -/
theorem pow_prime_dvd_iff_forall_primesOver (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {γ : 𝓞 K} (hγ : γ ≠ 0) (r : ℕ) :
    (p : 𝓞 K) ^ r ∣ γ ↔
      ∀ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        r ≤ multiplicity P (Ideal.span {γ}) / P.ramificationIdx ℤ := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := prime_int_ideal_isMaximal hp
  have hpb := prime_int_ideal_ne_bot hp
  set pℤ : Ideal ℤ := Ideal.span {(p : ℤ)}
  set s := IsDedekindDomain.primesOverFinset pℤ (𝓞 K)
  have hmap_span : Ideal.map (algebraMap ℤ (𝓞 K)) pℤ = Ideal.span {(p : 𝓞 K)} := by
    dsimp [pℤ]
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hmap_prod : Ideal.span {(p : 𝓞 K)} = ∏ P ∈ s, P ^ P.ramificationIdx ℤ := by
    rw [← hmap_span, Ideal.map_algebraMap_eq_finsetProd_pow (S := ℤ) (R := 𝓞 K) hpb]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext P
    simpa [s, pℤ] using (IsDedekindDomain.mem_primesOverFinset_iff hpb (𝓞 K)).symm
  have hpow_prod : Ideal.span {(p : 𝓞 K) ^ r} =
      ∏ P ∈ s, P ^ (r * P.ramificationIdx ℤ) := by
    rw [← Ideal.span_singleton_pow, hmap_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [← pow_mul, mul_comm]
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, hpow_prod]
  constructor
  · intro hdvd P hP
    have hP_over := (IsDedekindDomain.mem_primesOverFinset_iff hpb (𝓞 K)).mp hP
    have : P.IsPrime := hP_over.1
    have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpb hP_over
    have hfin := finiteMultiplicity_prime_ideal_span hP_over.1 hP_ne hγ
    have he_pos : 0 < P.ramificationIdx ℤ := Ideal.ramificationIdx_pos P ℤ
    have hsub : P ^ (r * P.ramificationIdx ℤ) ∣ ∏ Q ∈ s, Q ^ (r * Q.ramificationIdx ℤ) :=
      Finset.dvd_prod_of_mem (fun Q : Ideal (𝓞 K) => Q ^ (r * Q.ramificationIdx ℤ)) hP
    have hP_dvd : P ^ (r * P.ramificationIdx ℤ) ∣ Ideal.span {γ} := dvd_trans hsub hdvd
    rw [hfin.pow_dvd_iff_le_multiplicity] at hP_dvd
    exact (Nat.le_div_iff_mul_le he_pos).mpr hP_dvd
  · intro hall
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro P hP Q hQ hne
      exact (primesOverFinset_coprime hp hP hQ hne).pow
    · intro P hP
      have hP_over := (IsDedekindDomain.mem_primesOverFinset_iff hpb (𝓞 K)).mp hP
      have : P.IsPrime := hP_over.1
      have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpb hP_over
      have hfin := finiteMultiplicity_prime_ideal_span hP_over.1 hP_ne hγ
      have he_pos : 0 < P.ramificationIdx ℤ := Ideal.ramificationIdx_pos P ℤ
      rw [hfin.pow_dvd_iff_le_multiplicity]
      exact (Nat.le_div_iff_mul_le he_pos).mp (hall P hP)

private theorem finiteMultiplicity_int_ringOfIntegers (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {γ : 𝓞 K} (hγ : γ ≠ 0) :
    FiniteMultiplicity (p : 𝓞 K) γ := by
  obtain ⟨P₀, hP₀⟩ := primesOverFinset_nonempty K hp
  refine ⟨multiplicity P₀ (Ideal.span {γ}) / P₀.ramificationIdx ℤ, fun hdvd => ?_⟩
  have hle := (pow_prime_dvd_iff_forall_primesOver K hp hγ _).mp hdvd P₀ hP₀
  omega

/-- **LEM-PO01 (`DEF-01` Ambient Content Formula in `𝓞 K`)**:
For any number field `K`, rational prime `p`, and nonzero `γ : 𝓞 K`,
`v_p(c_{O_K}(γ)) = min_{P ∣ p} ⌊ v_P(γ) / e(P/p) ⌋`. -/
theorem ambient_content_eq_inf_primesOver (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {γ : 𝓞 K} (hγ : γ ≠ 0) :
    ringContentVal p γ =
      (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).inf'
        (primesOverFinset_nonempty K hp)
        (fun P => multiplicity P (Ideal.span {γ}) / P.ramificationIdx ℤ) := by
  have hfin := finiteMultiplicity_int_ringOfIntegers K hp hγ
  unfold ringContentVal
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro P hP
    exact (pow_prime_dvd_iff_forall_primesOver K hp hγ _).mp
      (hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl) P hP
  · rw [← hfin.pow_dvd_iff_le_multiplicity, pow_prime_dvd_iff_forall_primesOver K hp hγ]
    intro P hP
    exact Finset.inf'_le _ hP

/-- Prime-ideal valuation additivity over finite products in `𝓞 K`. -/
theorem prime_ideal_multiplicity_prod (K : Type*) [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (αs : List (𝓞 K)) (hα : ∀ α ∈ αs, α ≠ 0) :
    multiplicity P (Ideal.span {αs.prod}) =
      (αs.map (fun α => multiplicity P (Ideal.span {α}))).sum := by
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
  induction αs with
  | nil =>
      simp only [List.prod_nil, List.map_nil, List.sum_nil, Ideal.span_singleton_one]
      rw [← Ideal.one_eq_top]
      exact multiplicity_one_right
  | cons α rest ih =>
      have hα_ne : α ≠ 0 := hα α (by simp)
      have hrest_mem : ∀ x ∈ rest, x ≠ 0 := fun x hx => hα x (by simp [hx])
      have hrest_ne : rest.prod ≠ 0 := List.prod_ne_zero (fun h0 => hrest_mem 0 h0 rfl)
      have hprod_ne : α * rest.prod ≠ 0 := mul_ne_zero hα_ne hrest_ne
      have hfin := finiteMultiplicity_prime_ideal_span hP hP0 hprod_ne
      rw [List.prod_cons]
      rw [← Ideal.span_singleton_mul_span_singleton] at hfin ⊢
      rw [multiplicity_mul hP_prime hfin, List.map_cons, List.sum_cons,
        ih hrest_mem]

/-- **DEF-01 Product Content Formula**:
For any number field `K`, prime `p`, and finite list `αs` of nonzero elements of `𝓞 K`,
`v_p(c_{O_K}(∏ α_i)) = min_{P ∣ p} ⌊ (∑ v_P(α_i)) / e(P/p) ⌋`. -/
theorem ambient_prod_content_eq_inf_sum (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (αs : List (𝓞 K)) (hα : ∀ α ∈ αs, α ≠ 0) :
    ringContentVal p αs.prod =
      (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).inf'
        (primesOverFinset_nonempty K hp)
        (fun P => (αs.map (fun α => multiplicity P (Ideal.span {α}))).sum / P.ramificationIdx ℤ) := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := prime_int_ideal_isMaximal hp
  have hpb := prime_int_ideal_ne_bot hp
  have hprod_ne : αs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hα 0 h0 rfl)
  rw [ambient_content_eq_inf_primesOver K hp hprod_ne]
  have hfun : ∀ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
      multiplicity P (Ideal.span {αs.prod}) / P.ramificationIdx ℤ =
        (αs.map (fun α => multiplicity P (Ideal.span {α}))).sum / P.ramificationIdx ℤ := by
    intro P hP
    have hP_over := (IsDedekindDomain.mem_primesOverFinset_iff hpb (𝓞 K)).mp hP
    have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpb hP_over
    rw [prime_ideal_multiplicity_prod K hP_over.1 hP_ne αs hα]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro P hP
    rw [← hfun P hP]
    exact Finset.inf'_le _ hP
  · rw [Finset.le_inf'_iff]
    intro P hP
    rw [hfun P hP]
    exact Finset.inf'_le _ hP

end QuadraticPowerContentAbstract
