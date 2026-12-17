import QuadraticPowerContent.Basic
import QuadraticPowerContent.QuadraticNorm
import QuadraticPowerContent.Composition
import QuadraticPowerContent.GCDIdentity
import QuadraticPowerContent.LocalValuation
import QuadraticPowerContent.PowerContent
import QuadraticPowerContent.Normalization
import QuadraticPowerContent.ConductorCoordinates
import QuadraticPowerContent.ConductorClassification
import QuadraticPowerContent.ConductorBound
import QuadraticPowerContent.ResidueCorrection
import QuadraticPowerContent.MaximalOrder
import QuadraticPowerContent.MixedPower
import QuadraticPowerContent.Counterexamples

/-!
# Quadratic Power Content and Conductor Defects — Formal Library Root

Imports all 14 pure Lean 4.34.1 (`Init` + `Std`) formalization modules spanning:
- S1-A Elementary Formal Core (`Basic` .. `Normalization`)
- S1-B Conductor Classification, Sharp Endpoint Bounds, Ambient-to-Order Correction,
  and Input Precision Sufficiency (`ConductorCoordinates` .. `ResidueCorrection`)
- S1-C Maximal Quadratic Orders, Split Orientation, Finite Products, Mixed Powers,
  and Adversarial Counterexamples (`MaximalOrder` .. `Counterexamples`)
-/
