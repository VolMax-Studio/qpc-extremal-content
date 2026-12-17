import QuadraticPowerContent.Basic

/-!
# Quadratic norms, discriminants, and primitive coordinate pairs

Defines the integral quadratic norm polynomial `qNorm T D a b = a^2 + T a b + D b^2`,
discriminant `disc T D = T^2 - 4 D`, and coordinate pairs `QPair` over `(1, θ)` with
`θ^2 - T θ + D = 0`.
-/

namespace QuadraticPowerContent

/-- Norm form `a^2 + T*a*b + D*b^2` in basis `(1, θ)` where `θ^2 - T*θ + D = 0`. -/
def qNorm (T D a b : Int) : Int :=
  a ^ 2 + T * a * b + D * b ^ 2

/-- Discriminant `T^2 - 4*D` of `θ^2 - T*θ + D = 0`. -/
def disc (T D : Int) : Int :=
  T ^ 2 - 4 * D

/-- Coordinate pair `a + b*θ` in a quadratic algebra or order basis `(1, θ)`. -/
structure QPair where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QPair

def one : QPair := ⟨1, 0⟩
def zero : QPair := ⟨0, 0⟩

def content (α : QPair) : Nat :=
  Int.gcd α.a α.b

def Primitive (α : QPair) : Prop :=
  α.content = 1

def LocallyPrimitive (p : Nat) (α : QPair) : Prop :=
  ¬ p ∣ α.content

def norm (T D : Int) (α : QPair) : Int :=
  qNorm T D α.a α.b

def conj (T : Int) (α : QPair) : QPair :=
  ⟨α.a + T * α.b, -α.b⟩

def scale (t : Int) (α : QPair) : QPair :=
  ⟨t * α.a, t * α.b⟩

theorem content_eq_zero_iff (α : QPair) : α.content = 0 ↔ α = zero := by
  simp only [content, Int.gcd_eq_zero_iff]
  constructor
  · rintro ⟨ha, hb⟩; cases α; simp_all [zero]
  · intro h; subst h; simp [zero]

theorem content_pos_of_ne_zero {α : QPair} (h : α ≠ zero) : 0 < α.content := by
  have hne : α.content ≠ 0 := by
    intro h0; exact h ((content_eq_zero_iff α).mp h0)
  exact Nat.pos_of_ne_zero hne

theorem content_scale_nat (t : Nat) (α : QPair) :
    (α.scale t).content = t * α.content := by
  simp [content, scale, int_gcd_mul_left]

theorem content_conj (T : Int) (α : QPair) :
    (α.conj T).content = α.content := by
  simp only [content, conj]
  apply int_gcd_eq_of_dvd_iff
  intro g
  constructor
  · rintro ⟨h1, h2⟩
    have hb : g ∣ α.b := Int.dvd_neg.mp h2
    refine ⟨?_, hb⟩
    have ha : α.a = (α.a + T * α.b) - T * α.b := by omega
    rw [ha]
    exact Int.dvd_sub h1 (Int.dvd_mul_of_dvd_right hb)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Int.dvd_neg.mpr h2⟩
    exact Int.dvd_add h1 (Int.dvd_mul_of_dvd_right h2)

theorem qNorm_scale (T D t a b : Int) :
    qNorm T D (t * a) (t * b) = t ^ 2 * qNorm T D a b := by
  simp only [qNorm]
  grind

theorem qNorm_conj (T D a b : Int) :
    qNorm T D (a + T * b) (-b) = qNorm T D a b := by
  simp only [qNorm]
  grind

theorem norm_scale (T D t : Int) (α : QPair) :
    (α.scale t).norm T D = t ^ 2 * α.norm T D :=
  qNorm_scale T D t α.a α.b

theorem norm_conj (T D : Int) (α : QPair) :
    (α.conj T).norm T D = α.norm T D :=
  qNorm_conj T D α.a α.b

end QPair

theorem qNorm_scale (T D t a b : Int) :
    qNorm T D (t * a) (t * b) = t ^ 2 * qNorm T D a b :=
  QPair.qNorm_scale T D t a b

theorem disc_identity (T D a b : Int) :
    (2 * a + T * b) ^ 2 = 4 * qNorm T D a b + disc T D * b ^ 2 := by
  simp only [qNorm, disc]
  grind

theorem coprime_snd_qNorm_of_primitive {T D a b : Int} (hab : Int.gcd a b = 1) :
    Nat.Coprime b.natAbs (qNorm T D a b).natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_antisymm _ (Nat.one_dvd _)
  let g := Nat.gcd b.natAbs (qNorm T D a b).natAbs
  have hgb_nat : g ∣ b.natAbs := Nat.gcd_dvd_left _ _
  have hgN_nat : g ∣ (qNorm T D a b).natAbs := Nat.gcd_dvd_right _ _
  have hgb : (g : Int) ∣ b := Int.ofNat_dvd_left.mpr hgb_nat
  have hgN : (g : Int) ∣ qNorm T D a b := Int.ofNat_dvd_left.mpr hgN_nat
  have hga2 : (g : Int) ∣ a ^ 2 := by
    have heq : a ^ 2 = qNorm T D a b - b * (T * a + D * b) := by
      simp only [qNorm]; grind
    rw [heq]
    exact Int.dvd_sub hgN (Int.dvd_mul_of_dvd_left hgb)
  have hga2_nat : g ∣ a.natAbs ^ 2 := by
    rw [← Int.natAbs_pow]
    exact Int.ofNat_dvd_left.mp hga2
  have hcop_ba : Nat.Coprime b.natAbs a.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hab
  have hcop_sq : Nat.Coprime b.natAbs (a.natAbs ^ 2) := hcop_ba.pow_right 2
  have hg_dvd_gcd : g ∣ Nat.gcd b.natAbs (a.natAbs ^ 2) := Nat.dvd_gcd hgb_nat hga2_nat
  simpa [hcop_sq.gcd_eq_one] using hg_dvd_gcd

theorem not_dvd_snd_of_locallyPrimitive_of_dvd_norm {p : Nat} {T D a b : Int}
    (hp : IsPrime p) (hprim : ¬ p ∣ Int.gcd a b)
    (hnorm : (p : Int) ∣ qNorm T D a b) : ¬ (p : Int) ∣ b := by
  intro hpb
  have hpa2 : (p : Int) ∣ a ^ 2 := by
    have heq : a ^ 2 = qNorm T D a b - b * (T * a + D * b) := by
      simp only [qNorm]; grind
    rw [heq]
    exact Int.dvd_sub hnorm (Int.dvd_mul_of_dvd_left hpb)
  have hpa : (p : Int) ∣ a := hp.dvd_pow_int hpa2
  exact hprim (Int.dvd_gcd hpa hpb)

end QuadraticPowerContent
