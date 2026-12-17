import QuadraticPowerContentAbstract

namespace QpcMulti

/-- The package now uses the frozen S1-E extended valuation verbatim. -/
abbrev EVal := QuadraticPowerContent.EVal
abbrev eVal := QuadraticPowerContent.eVal
abbrev intVal := QuadraticPowerContent.intVal
abbrev natVal := QuadraticPowerContent.natVal

/-- Zero is represented by the explicit extended value ∞. -/
theorem valuation_zero_is_infinity (p : Nat) : eVal p 0 = QuadraticPowerContent.EVal.infty := by
  exact QuadraticPowerContent.eVal_zero p

/-- A nonzero integer has the actual finite p-adic valuation. -/
theorem valuation_nonzero_is_actual (p : Nat) (n : Int) (hn : n ≠ 0) :
    eVal p n = QuadraticPowerContent.EVal.fin (intVal p n) := by
  exact QuadraticPowerContent.eVal_of_ne_zero hn

/-- Required negative semantic control: v₂(8)=3. -/
theorem valuation_eight_at_two : intVal 2 8 = 3 := by
  simp [QuadraticPowerContent.intVal, QuadraticPowerContent.natVal]

theorem valuation_eight_at_two_extended : eVal 2 8 = QuadraticPowerContent.EVal.fin 3 := by
  simpa [valuation_eight_at_two] using
    (valuation_nonzero_is_actual 2 8 (by decide))

/-- Prime-power divisibility is tied to the actual valuation, with no sentinel
or finite value assigned to zero. -/
theorem valuation_dvd_iff (p k : Nat) (hp : 2 ≤ p) (z : Int) :
    (QuadraticPowerContent.EVal.fin k).le (eVal p z) ↔ (p : Int) ^ k ∣ z := by
  exact QuadraticPowerContent.eVal_ge_fin_iff_pow_dvd hp

/-- The frozen source's exact factorization bridge is exposed under a local
name; its hypotheses are the actual Mathlib primality and nonzero conditions. -/
theorem valuation_factorization_bridge {p : Nat} {z : Int}
    (hp : Nat.Prime p) (hz : z ≠ 0) :
    intVal p z = z.natAbs.factorization p := by
  exact QuadraticPowerContentAbstract.intVal_eq_natAbs_factorization hp hz

/-- The boundary arithmetic is separate from local valuation semantics. -/
theorem zero_conductor_gap (x : Nat) : x - x = 0 := by omega

end QpcMulti
