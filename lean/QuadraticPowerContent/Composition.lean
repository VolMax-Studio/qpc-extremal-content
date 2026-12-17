import QuadraticPowerContent.QuadraticNorm

/-!
# Quadratic composition law and polynomial identities

Defines `compX`, `compY`, `QPair.mul`, and `QPair.prodList`, and verifies:
* Norm multiplicativity `qNorm_mul`.
* Ring identities (`mul_comm`, `mul_assoc`, `one_mul`, `mul_one`, `scale_mul`, `conj_mul_self`).
* Bezout / complementary-factor identities used in G0 and L0/L1.
-/

namespace QuadraticPowerContent

def compX (D a b c d : Int) : Int :=
  a * c - D * b * d

def compY (T a b c d : Int) : Int :=
  a * d + b * c + T * b * d

namespace QPair

def mul (T D : Int) (α β : QPair) : QPair :=
  ⟨compX D α.a α.b β.a β.b, compY T α.a α.b β.a β.b⟩

def prodList (T D : Int) : List QPair → QPair
  | [] => QPair.one
  | α :: αs => α.mul T D (prodList T D αs)

theorem mul_comm (T D : Int) (α β : QPair) :
    α.mul T D β = β.mul T D α := by
  cases α; cases β
  simp only [mul, compX, compY]
  congr 1 <;> grind

theorem mul_assoc (T D : Int) (α β γ : QPair) :
    (α.mul T D β).mul T D γ = α.mul T D (β.mul T D γ) := by
  cases α; cases β; cases γ
  simp only [mul, compX, compY]
  congr 1 <;> grind

theorem one_mul (T D : Int) (α : QPair) : QPair.one.mul T D α = α := by
  cases α; simp [one, mul, compX, compY]

theorem mul_one (T D : Int) (α : QPair) : α.mul T D QPair.one = α := by
  cases α; simp [one, mul, compX, compY]

theorem scale_mul (T D t : Int) (α β : QPair) :
    (α.scale t).mul T D β = (α.mul T D β).scale t := by
  cases α; cases β
  simp only [scale, mul, compX, compY]
  congr 1 <;> grind

theorem mul_scale (T D t : Int) (α β : QPair) :
    α.mul T D (β.scale t) = (α.mul T D β).scale t := by
  rw [mul_comm, scale_mul, mul_comm]

theorem norm_mul (T D : Int) (α β : QPair) :
    (α.mul T D β).norm T D = α.norm T D * β.norm T D := by
  cases α; cases β
  simp only [mul, norm, qNorm, compX, compY]
  grind

theorem conj_mul_self (T D : Int) (α : QPair) :
    (α.conj T).mul T D α = ⟨α.norm T D, 0⟩ := by
  cases α
  simp only [conj, mul, norm, qNorm, compX, compY]
  congr 1 <;> grind

theorem mul_conj_self (T D : Int) (α : QPair) :
    α.mul T D (α.conj T) = ⟨α.norm T D, 0⟩ := by
  rw [mul_comm, conj_mul_self]

theorem prodList_norm (T D : Int) (αs : List QPair) :
    (prodList T D αs).norm T D = (αs.map (fun α => α.norm T D)).prod := by
  induction αs with
  | nil => simp [prodList, one, norm, qNorm]
  | cons α αs ih =>
      simp only [prodList, List.map_cons, List.prod_cons, norm_mul, ih]

end QPair

theorem qNorm_mul (T D a b c d : Int) :
    qNorm T D (compX D a b c d) (compY T a b c d) =
      qNorm T D a b * qNorm T D c d :=
  QPair.norm_mul T D ⟨a, b⟩ ⟨c, d⟩

theorem bezout_id_left (T D a b c d : Int) :
    (a + T * b) * compX D a b c d + D * b * compY T a b c d =
      qNorm T D a b * c := by
  simp only [compX, compY, qNorm]
  grind

theorem bezout_id_right (T D a b c d : Int) :
    a * compY T a b c d - b * compX D a b c d =
      qNorm T D a b * d := by
  simp only [compX, compY, qNorm]
  grind

theorem complementary_id (T D a b c d : Int) :
    compY T a b c d * (a * d - b * c) =
      qNorm T D a b * d ^ 2 - b ^ 2 * qNorm T D c d := by
  simp only [compY, qNorm]
  grind

theorem sum_compY_complementary (T a b c d : Int) :
    compY T a b c d + (a * d - b * c) = d * (2 * a + T * b) := by
  simp only [compY]
  grind

theorem mul_ne_zero_of_norms_ne_zero {T D : Int} {α β : QPair}
    (hA : α.norm T D ≠ 0) (hB : β.norm T D ≠ 0) :
    α.mul T D β ≠ QPair.zero := by
  intro h0
  have hnorm : (α.mul T D β).norm T D = 0 := by
    rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
  rw [QPair.norm_mul] at hnorm
  rcases Int.mul_eq_zero.mp hnorm with h1 | h2
  · exact hA h1
  · exact hB h2

end QuadraticPowerContent
