import QuadraticPowerContent.PowerContent

/-!
# Primitive Normalization, Associativity, and Norm Preservation (N1, N3, LEM-PO05)

Formalizes:
* `QPair.normalize` and normalized composition `QPair.star`.
* `N1`: `star_comm`, `star_assoc`, arbitrary binary parenthesization `QTree` independence,
  and equality between the product of removed contents and the raw full product content.
* `N3`: exact criterion `k ∣ 2 * v_p(g)` (equivalently `g` is a `(k / gcd k 2)`-th power)
  for primitive normalization of a raw norm `M^k` to retain `k`-th-power absolute norm;
  square norms (`k = 2`) always survive normalization.
* `LEM-PO05` (`unit_norm_preserves_local_content`): multiplying by an element whose norm
  is not divisible by `p` preserves the `p`-adic content valuation.
-/

namespace QuadraticPowerContent

namespace QPair

/-- Positive-content normalization: divides a nonzero coordinate pair by `α.content`. -/
def normalize (α : QPair) : QPair :=
  let g := α.content
  if g = 0 then α else ⟨α.a / (g : Int), α.b / (g : Int)⟩

/-- Normalized quadratic composition `α ⋆ β := (α * β).normalize`. -/
def star (T D : Int) (α β : QPair) : QPair :=
  (α.mul T D β).normalize

theorem normalize_zero : QPair.zero.normalize = QPair.zero := by
  simp [normalize, content, zero]

theorem normalize_of_primitive {β : QPair} (hβ : β.Primitive) : β.normalize = β := by
  have h1 : β.content = 1 := hβ
  cases β
  simp [normalize, h1]

theorem scale_content_normalize (α : QPair) :
    α.normalize.scale (α.content : Int) = α := by
  by_cases h0 : α = QPair.zero
  · subst h0; simp [scale, content, zero]
  · have hg : α.content ≠ 0 := by
      intro hc; exact h0 ((content_eq_zero_iff α).mp hc)
    simp only [normalize, hg, ite_false, scale]
    have ha : (α.content : Int) ∣ α.a := Int.gcd_dvd_left α.a α.b
    have hb : (α.content : Int) ∣ α.b := Int.gcd_dvd_right α.a α.b
    cases α
    congr 1
    · rw [Int.mul_comm]; exact Int.ediv_mul_cancel ha
    · rw [Int.mul_comm]; exact Int.ediv_mul_cancel hb

theorem normalize_primitive {α : QPair} (h0 : α ≠ QPair.zero) :
    α.normalize.Primitive := by
  have hpos : 0 < α.content := content_pos_of_ne_zero h0
  have hsc := congrArg QPair.content (scale_content_normalize α)
  rw [content_scale_nat] at hsc
  have hmul : α.content * α.normalize.content = α.content * 1 := by
    simpa [Nat.mul_one] using hsc
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

theorem normalize_ne_zero {α : QPair} (h0 : α ≠ QPair.zero) :
    α.normalize ≠ QPair.zero := by
  intro hnorm
  have hprim := normalize_primitive h0
  rw [hnorm, Primitive, content, zero] at hprim
  simp at hprim

theorem norm_normalize_mul_sq (T D : Int) (α : QPair) :
    α.normalize.norm T D * (α.content : Int) ^ 2 = α.norm T D := by
  have h := congrArg (QPair.norm T D) (scale_content_normalize α)
  rw [norm_scale, Int.mul_comm] at h
  exact h

theorem scale_eq_cancel {t : Int} (ht : t ≠ 0) {α β : QPair}
    (h : α.scale t = β.scale t) : α = β := by
  cases α; cases β
  simp only [scale] at h
  have ha := Int.eq_of_mul_eq_mul_left ht (congrArg QPair.a h)
  have hb := Int.eq_of_mul_eq_mul_left ht (congrArg QPair.b h)
  rw [ha, hb]

theorem normalize_scale_pos {t : Nat} (ht : 0 < t) (α : QPair) :
    (α.scale (t : Int)).normalize = α.normalize := by
  by_cases h0 : α = QPair.zero
  · subst h0
    have hsc : QPair.zero.scale (t : Int) = QPair.zero := by
      simp [scale, zero]
    rw [hsc, normalize_zero]
  · have hpos : 0 < α.content := content_pos_of_ne_zero h0
    have hsc_ne : α.scale (t : Int) ≠ QPair.zero := by
      intro hc
      have hcontent : (α.scale (t : Int)).content = 0 := by
        rw [hc]; simp [content, zero]
      rw [content_scale_nat] at hcontent
      rcases Nat.mul_eq_zero.mp hcontent with h | h
      · omega
      · exact h0 ((content_eq_zero_iff α).mp h)
    have h1 := scale_content_normalize (α.scale (t : Int))
    rw [content_scale_nat, Int.natCast_mul] at h1
    have h2 : (α.normalize.scale (α.content : Int)).scale (t : Int) = α.scale (t : Int) := by
      rw [scale_content_normalize]
    have h3 : (α.normalize.scale (α.content : Int)).scale (t : Int) =
        α.normalize.scale ((t : Int) * (α.content : Int)) := by
      cases α.normalize
      simp only [scale]
      congr 1 <;> grind
    rw [h3] at h2
    have htot : (t : Int) * (α.content : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    exact scale_eq_cancel htot (h1.trans h2.symm)

theorem star_comm (T D : Int) (α β : QPair) :
    α.star T D β = β.star T D α := by
  simp only [star, mul_comm]

theorem norm_ne_zero_of_nonSquareDisc {T D : Int} (hnd : NonSquareDisc T D)
    {α : QPair} (hα : α ≠ QPair.zero) : α.norm T D ≠ 0 := by
  intro h0
  rcases (qNorm_eq_zero_iff_of_nonSquareDisc hnd).mp h0 with ⟨ha, hb⟩
  apply hα
  cases α with
  | mk a b =>
      change a = 0 at ha
      change b = 0 at hb
      subst ha; subst hb; rfl

theorem star_assoc (T D : Int) (hnd : NonSquareDisc T D)
    {α β γ : QPair} (hα : α ≠ QPair.zero) (hβ : β ≠ QPair.zero) (hγ : γ ≠ QPair.zero) :
    (α.star T D β).star T D γ = α.star T D (β.star T D γ) := by
  have hαβ : α.mul T D β ≠ QPair.zero :=
    mul_ne_zero_of_norms_ne_zero (norm_ne_zero_of_nonSquareDisc hnd hα) (norm_ne_zero_of_nonSquareDisc hnd hβ)
  have hβγ : β.mul T D γ ≠ QPair.zero :=
    mul_ne_zero_of_norms_ne_zero (norm_ne_zero_of_nonSquareDisc hnd hβ) (norm_ne_zero_of_nonSquareDisc hnd hγ)
  let c1 := (α.mul T D β).content
  let c2 := (β.mul T D γ).content
  have hc1 : 0 < c1 := content_pos_of_ne_zero hαβ
  have hc2 : 0 < c2 := content_pos_of_ne_zero hβγ
  have hL : ((α.star T D β).mul T D γ).scale (c1 : Int) =
      (α.mul T D β).mul T D γ := by
    rw [← scale_mul, star, scale_content_normalize]
  have hR : (α.mul T D (β.star T D γ)).scale (c2 : Int) =
      α.mul T D (β.mul T D γ) := by
    rw [← mul_scale, star, scale_content_normalize]
  calc (α.star T D β).star T D γ
      = ((α.star T D β).mul T D γ).normalize := rfl
    _ = (((α.star T D β).mul T D γ).scale (c1 : Int)).normalize :=
        (normalize_scale_pos hc1 _).symm
    _ = ((α.mul T D β).mul T D γ).normalize := by rw [hL]
    _ = (α.mul T D (β.mul T D γ)).normalize := by rw [mul_assoc]
    _ = ((α.mul T D (β.star T D γ)).scale (c2 : Int)).normalize := by rw [hR]
    _ = (α.mul T D (β.star T D γ)).normalize := normalize_scale_pos hc2 _
    _ = α.star T D (β.star T D γ) := rfl

end QPair

/-- Arbitrary parenthesization tree for `N1` associativity and intermediate-content tracking. -/
inductive QTree : Type where
  | leaf (α : QPair) : QTree
  | node (l r : QTree) : QTree

namespace QTree

def AllNonZero : QTree → Prop
  | .leaf α => α ≠ QPair.zero
  | .node l r => l.AllNonZero ∧ r.AllNonZero

def eval (T D : Int) : QTree → QPair
  | .leaf α => α
  | .node l r => (l.eval T D).mul T D (r.eval T D)

def evalStar (T D : Int) : QTree → QPair
  | .leaf α => α.normalize
  | .node l r => (l.evalStar T D).star T D (r.evalStar T D)

def removedContent (T D : Int) : QTree → Nat
  | .leaf α => α.content
  | .node l r =>
      l.removedContent T D * r.removedContent T D *
        ((l.evalStar T D).mul T D (r.evalStar T D)).content

theorem eval_ne_zero {T D : Int} (hnd : NonSquareDisc T D) :
    ∀ t : QTree, t.AllNonZero → t.eval T D ≠ QPair.zero
  | .leaf _, h => h
  | .node l r, ⟨hl, hr⟩ =>
      mul_ne_zero_of_norms_ne_zero
        (QPair.norm_ne_zero_of_nonSquareDisc hnd (eval_ne_zero hnd l hl))
        (QPair.norm_ne_zero_of_nonSquareDisc hnd (eval_ne_zero hnd r hr))

theorem eval_eq_scale_removedContent {T D : Int} (hnd : NonSquareDisc T D) :
    ∀ t : QTree, t.AllNonZero →
      t.eval T D = (t.evalStar T D).scale (t.removedContent T D : Int) ∧
      0 < t.removedContent T D ∧
      t.evalStar T D ≠ QPair.zero
  | .leaf α, h => by
      refine ⟨(QPair.scale_content_normalize α).symm,
              QPair.content_pos_of_ne_zero h,
              QPair.normalize_ne_zero h⟩
  | .node l r, ⟨hl, hr⟩ => by
      rcases eval_eq_scale_removedContent hnd l hl with ⟨hl_eq, hlc, hlnz⟩
      rcases eval_eq_scale_removedContent hnd r hr with ⟨hr_eq, hrc, hrnz⟩
      have hmul_nz : (l.evalStar T D).mul T D (r.evalStar T D) ≠ QPair.zero :=
        mul_ne_zero_of_norms_ne_zero
          (QPair.norm_ne_zero_of_nonSquareDisc hnd hlnz)
          (QPair.norm_ne_zero_of_nonSquareDisc hnd hrnz)
      have hmc_pos : 0 < ((l.evalStar T D).mul T D (r.evalStar T D)).content :=
        QPair.content_pos_of_ne_zero hmul_nz
      let cl := l.removedContent T D
      let cr := r.removedContent T D
      let cm := ((l.evalStar T D).mul T D (r.evalStar T D)).content
      have hev : (QTree.node l r).eval T D =
          ((l.evalStar T D).mul T D (r.evalStar T D)).scale ((cl : Int) * (cr : Int)) := by
        change (l.eval T D).mul T D (r.eval T D) = _
        rw [hl_eq, hr_eq, QPair.scale_mul, QPair.mul_scale]
        cases (l.evalStar T D).mul T D (r.evalStar T D)
        simp only [QPair.scale]
        congr 1 <;> grind
      have hnorm_sc : (QTree.node l r).eval T D =
          ((QTree.node l r).evalStar T D).scale (((QTree.node l r).removedContent T D) : Int) := by
        rw [hev]
        change (((l.evalStar T D).mul T D (r.evalStar T D)).scale ((cl : Int) * (cr : Int))) =
          (((l.evalStar T D).star T D (r.evalStar T D)).scale (((cl * cr * cm : Nat) : Int)))
        have hbase := QPair.scale_content_normalize ((l.evalStar T D).mul T D (r.evalStar T D))
        change ((l.evalStar T D).star T D (r.evalStar T D)).scale (cm : Int) =
          (l.evalStar T D).mul T D (r.evalStar T D) at hbase
        rw [← hbase]
        cases (l.evalStar T D).star T D (r.evalStar T D)
        simp only [QPair.scale, Int.natCast_mul]
        congr 1 <;> grind
      refine ⟨hnorm_sc, Nat.mul_pos (Nat.mul_pos hlc hrc) hmc_pos,
              QPair.normalize_ne_zero hmul_nz⟩

/-- **N1 (Parenthesization independence & removed-content product)**:
For any binary parenthesization `t` of nonzero elements in a domain order,
`t.evalStar T D = (t.eval T D).normalize` and `(t.eval T D).content = t.removedContent T D`. -/
theorem evalStar_eq_normalize_eval {T D : Int} (hnd : NonSquareDisc T D)
    (t : QTree) (ht : t.AllNonZero) :
    t.evalStar T D = (t.eval T D).normalize ∧
    (t.eval T D).content = t.removedContent T D := by
  rcases eval_eq_scale_removedContent hnd t ht with ⟨heq, hpos, _hnz⟩
  have hstar_prim : (t.evalStar T D).Primitive := by
    cases t with
    | leaf α => exact QPair.normalize_primitive ht
    | node l r =>
        rcases eval_eq_scale_removedContent hnd l ht.1 with ⟨_, _, hlnz⟩
        rcases eval_eq_scale_removedContent hnd r ht.2 with ⟨_, _, hrnz⟩
        exact QPair.normalize_primitive (mul_ne_zero_of_norms_ne_zero
          (QPair.norm_ne_zero_of_nonSquareDisc hnd hlnz)
          (QPair.norm_ne_zero_of_nonSquareDisc hnd hrnz))
  have hcont : (t.eval T D).content = t.removedContent T D := by
    rw [heq, QPair.content_scale_nat, hstar_prim, Nat.mul_one]
  have heval : (t.eval T D).normalize = t.evalStar T D := by
    rw [heq, QPair.normalize_scale_pos hpos]
    exact QPair.normalize_of_primitive hstar_prim
  exact ⟨heval.symm, hcont⟩

end QTree

/-! ### N3: Primitive normalization norm-preservation criterion -/

theorem dvd_gcd_two_equiv (k v : Nat) (hk : 1 ≤ k) :
    (k / Nat.gcd k 2) ∣ v ↔ k ∣ 2 * v := by
  by_cases h2k : 2 ∣ k
  · rcases h2k with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have hgcd : Nat.gcd (2 * m) 2 = 2 := by
      calc Nat.gcd (2 * m) 2 = Nat.gcd (2 * m) (2 * 1) := rfl
        _ = 2 * Nat.gcd m 1 := Nat.gcd_mul_left 2 m 1
        _ = 2 := by simp
    rw [hgcd, Nat.mul_div_right m (by decide)]
    constructor
    · intro h
      have hmul := Nat.mul_dvd_mul_left 2 h
      simpa [Nat.mul_assoc] using hmul
    · intro h
      have hmul : 2 * m ∣ 2 * v := h
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
  · have hcop : Nat.Coprime k 2 := (isPrime_two.coprime_iff_not_dvd.mpr h2k).symm
    rw [hcop.gcd_eq_one, Nat.div_one]
    constructor
    · intro h; exact Nat.dvd_trans h (Nat.dvd_mul_left v 2)
    · intro h; exact hcop.dvd_of_dvd_mul_left h

/-- **N3 (Pure natural-number arithmetic core)**:
For `k ≥ 1`, `M > 0`, `g > 0`, `g^2 ∣ M^k`, the normalized quotient `M^k / g^2`
is a perfect `k`-th power iff `∀ p, IsPrime p → k ∣ 2 * natVal p g`. -/
theorem nat_div_sq_isPow_iff (M g k : Nat)
    (hk : 1 ≤ k) (hM : 0 < M) (hg : 0 < g) (hdvd : g ^ 2 ∣ M ^ k) :
    (∃ r : Nat, r ^ k = M ^ k / g ^ 2) ↔
      ∀ p : Nat, IsPrime p → k ∣ 2 * natVal p g := by
  have hMk : M ^ k ≠ 0 := nat_pow_ne_zero k (Nat.ne_of_gt hM)
  have hg2 : g ^ 2 ≠ 0 := nat_pow_ne_zero 2 (Nat.ne_of_gt hg)
  have hdiv_ne : M ^ k / g ^ 2 ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hdvd
    change g ^ 2 * (M ^ k / g ^ 2) = M ^ k at this
    rw [h0, Nat.mul_zero] at this
    exact hMk this.symm
  rw [isPow_iff_forall_prime_dvd_natVal hdiv_ne hk]
  constructor
  · intro h p hp
    have hv := h p hp
    rw [natVal_div hp hMk hdvd, natVal_pow hp (Nat.ne_of_gt hM),
        natVal_pow hp (Nat.ne_of_gt hg)] at hv
    have hle : 2 * natVal p g ≤ k * natVal p M := by
      have hmul := natVal_div hp hMk hdvd
      have hval_Mk : natVal p (M ^ k) = k * natVal p M := natVal_pow hp (Nat.ne_of_gt hM)
      have hval_g2 : natVal p (g ^ 2) = 2 * natVal p g := natVal_pow hp (Nat.ne_of_gt hg)
      -- Wait: from g^2 ∣ M^k, natVal p (g^2) ≤ natVal p (M^k)
      have hp_le : p ^ (2 * natVal p g) ∣ M ^ k := by
        rw [← hval_g2]
        exact Nat.dvd_trans pow_natVal_dvd hdvd
      have hp_le2 := (pow_dvd_iff_le_natVal hp.two_le hMk).mp hp_le
      omega
    have hsub_eq : k * natVal p M - 2 * natVal p g + 2 * natVal p g = k * natVal p M := by omega
    have hkd : k ∣ k * natVal p M := Nat.dvd_mul_right k _
    have hsum : k ∣ (k * natVal p M - 2 * natVal p g) + 2 * natVal p g := by
      rw [hsub_eq]; exact hkd
    exact (Nat.dvd_add_right hv).mp hsum
  · intro h p hp
    rw [natVal_div hp hMk hdvd, natVal_pow hp (Nat.ne_of_gt hM),
        natVal_pow hp (Nat.ne_of_gt hg)]
    exact Nat.dvd_sub (Nat.dvd_mul_right k _) (h p hp)

/-- **N3 (Equivalent `(k / gcd k 2)`-th-power form)**:
`M^k / g^2` is a `k`-th power iff `g` itself is a `(k / Nat.gcd k 2)`-th power. -/
theorem nat_div_sq_isPow_iff_div_gcd (M g k : Nat)
    (hk : 1 ≤ k) (hM : 0 < M) (hg : 0 < g) (hdvd : g ^ 2 ∣ M ^ k) :
    (∃ r : Nat, r ^ k = M ^ k / g ^ 2) ↔
      ∃ u : Nat, u ^ (k / Nat.gcd k 2) = g := by
  rw [nat_div_sq_isPow_iff M g k hk hM hg hdvd]
  have hgcd_pos : 0 < Nat.gcd k 2 := Nat.gcd_pos_of_pos_right k (by decide)
  have hgcd_le : Nat.gcd k 2 ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_left k 2)
  have hdiv_pos : 0 < k / Nat.gcd k 2 := Nat.div_pos hgcd_le hgcd_pos
  rw [isPow_iff_forall_prime_dvd_natVal (Nat.ne_of_gt hg) hdiv_pos]
  constructor
  · intro h p hp
    exact (dvd_gcd_two_equiv k (natVal p g) hk).mpr (h p hp)
  · intro h p hp
    exact (dvd_gcd_two_equiv k (natVal p g) hk).mp (h p hp)

/-- **N3 (Quadratic-order form)**:
For any nonzero `α` in any quadratic order `(T, D)` with `|N(α)| = M^k` (`M > 0, k ≥ 1`),
`|N(α.normalize)|` is a `k`-th power iff `∀ p, IsPrime p → k ∣ 2 * natVal p α.content`. -/
theorem N3_quadratic_order (T D : Int) (α : QPair) (M k : Nat)
    (hk : 1 ≤ k) (hM : 0 < M) (hnorm : (α.norm T D).natAbs = M ^ k) :
    (∃ r : Nat, r ^ k = (α.normalize.norm T D).natAbs) ↔
      ∀ p : Nat, IsPrime p → k ∣ 2 * natVal p α.content := by
  have hα_ne : α ≠ QPair.zero := by
    intro h0
    have hn0 : (α.norm T D).natAbs = 0 := by rw [h0]; simp [QPair.zero, QPair.norm, qNorm]
    rw [hnorm] at hn0
    exact nat_pow_ne_zero k (Nat.ne_of_gt hM) hn0
  have hg_pos : 0 < α.content := QPair.content_pos_of_ne_zero hα_ne
  have hscale := congrArg Int.natAbs (QPair.norm_normalize_mul_sq T D α)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hnorm] at hscale
  have hdvd : α.content ^ 2 ∣ M ^ k := ⟨(α.normalize.norm T D).natAbs, by rw [← hscale]; ac_rfl⟩
  have hquot : (α.normalize.norm T D).natAbs = M ^ k / α.content ^ 2 := by
    have hg2 : 0 < α.content ^ 2 := Nat.pow_pos hg_pos
    rw [← hscale, Nat.mul_div_cancel _ hg2]
  rw [hquot]
  exact nat_div_sq_isPow_iff M α.content k hk hM hg_pos hdvd

/-- **N3 Corollary (`k = 2`)**: square norms always survive primitive normalization
in every quadratic order, regardless of whether the removed content is a square. -/
theorem N3_square_always_survives (T D : Int) (α : QPair) (M : Nat)
    (hM : 0 < M) (hnorm : (α.norm T D).natAbs = M ^ 2) :
    ∃ r : Nat, r ^ 2 = (α.normalize.norm T D).natAbs := by
  rw [N3_quadratic_order T D α M 2 (by decide) hM hnorm]
  intro p _hp
  exact Nat.dvd_mul_right 2 _

/-! ### LEM-PO05: Unit-norm elements preserve local content -/

/-- **LEM-PO05**: In any quadratic order `(T, D)`, if `¬ p ∣ α.norm T D` and `γ ≠ 0`,
then `α * γ ≠ 0` and `natVal p (α * γ).content = natVal p γ.content`. -/
theorem unit_norm_preserves_local_content (T D : Int) (p : Nat)
    (hp : IsPrime p) (α γ : QPair)
    (hunit : ¬ (p : Int) ∣ α.norm T D) (hγ : γ ≠ QPair.zero) :
    α.mul T D γ ≠ QPair.zero ∧
    natVal p (α.mul T D γ).content = natVal p γ.content := by
  have hN_ne : α.norm T D ≠ 0 := by
    intro h0; apply hunit; rw [h0]; exact Int.dvd_zero _
  have hid : (α.conj T).mul T D (α.mul T D γ) = γ.scale (α.norm T D) := by
    rw [← QPair.mul_assoc, QPair.conj_mul_self]
    cases γ
    simp only [QPair.mul, QPair.scale, compX, compY]
    congr 1 <;> grind
  have hprod_ne : α.mul T D γ ≠ QPair.zero := by
    intro h0
    have hl : (α.conj T).mul T D (α.mul T D γ) = QPair.zero := by
      rw [h0]; cases α.conj T; simp [QPair.mul, QPair.zero, compX, compY]
    rw [hid] at hl
    have hcont : (γ.scale (α.norm T D)).content = 0 := by rw [hl]; rfl
    have hsc : (γ.scale (α.norm T D)).content = (α.norm T D).natAbs * γ.content := by
      simp only [QPair.content, QPair.scale, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul]
      exact Nat.gcd_mul_left (α.norm T D).natAbs γ.a.natAbs γ.b.natAbs
    rw [hsc] at hcont
    rcases Nat.mul_eq_zero.mp hcont with h1 | h2
    · exact hN_ne (Int.natAbs_eq_zero.mp h1)
    · exact hγ ((QPair.content_eq_zero_iff γ).mp h2)
  refine ⟨hprod_ne, ?_⟩
  let c := (α.mul T D γ).content
  have hc_pos : 0 < c := QPair.content_pos_of_ne_zero hprod_ne
  have hγ_pos : 0 < γ.content := QPair.content_pos_of_ne_zero hγ
  have hγ_dvd_c : γ.content ∣ c := by
    have ha : (γ.content : Int) ∣ γ.a := Int.gcd_dvd_left _ _
    have hb : (γ.content : Int) ∣ γ.b := Int.gcd_dvd_right _ _
    have hx : (γ.content : Int) ∣ (α.mul T D γ).a := by
      change (γ.content : Int) ∣ α.a * γ.a - D * α.b * γ.b
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hb)
    have hy : (γ.content : Int) ∣ (α.mul T D γ).b := by
      change (γ.content : Int) ∣ α.a * γ.b + α.b * γ.a + T * α.b * γ.b
      exact Int.dvd_add
        (Int.dvd_add (Int.dvd_mul_of_dvd_right hb) (Int.dvd_mul_of_dvd_right ha))
        (Int.dvd_mul_of_dvd_right hb)
    exact Int.dvd_gcd hx hy
  have hc_dvd_Nγ : c ∣ (α.norm T D).natAbs * γ.content := by
    have hca : (c : Int) ∣ (α.mul T D γ).a := Int.gcd_dvd_left _ _
    have hcb : (c : Int) ∣ (α.mul T D γ).b := Int.gcd_dvd_right _ _
    let β := α.mul T D γ
    let α' := α.conj T
    have hxa : (c : Int) ∣ (α'.mul T D β).a := by
      change (c : Int) ∣ α'.a * β.a - D * α'.b * β.b
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hca) (Int.dvd_mul_of_dvd_right hcb)
    have hyb : (c : Int) ∣ (α'.mul T D β).b := by
      change (c : Int) ∣ α'.a * β.b + α'.b * β.a + T * α'.b * β.b
      exact Int.dvd_add
        (Int.dvd_add (Int.dvd_mul_of_dvd_right hcb) (Int.dvd_mul_of_dvd_right hca))
        (Int.dvd_mul_of_dvd_right hcb)
    have hsc_dvd : c ∣ (γ.scale (α.norm T D)).content := by
      have hc_eq : c = (α.mul T D γ).content := rfl
      rw [← hid]
      exact Int.dvd_gcd hxa hyb
    have hsc_eq : (γ.scale (α.norm T D)).content = (α.norm T D).natAbs * γ.content := by
      simp only [QPair.content, QPair.scale, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul]
      exact Nat.gcd_mul_left (α.norm T D).natAbs γ.a.natAbs γ.b.natAbs
    rw [← hsc_eq]
    exact hsc_dvd
  have h1 : natVal p γ.content ≤ natVal p c := by
    exact (pow_dvd_iff_le_natVal hp.two_le (Nat.ne_of_gt hc_pos)).mp
      (Nat.dvd_trans pow_natVal_dvd hγ_dvd_c)
  have h2 : natVal p c ≤ natVal p ((α.norm T D).natAbs * γ.content) := by
    have hne : (α.norm T D).natAbs * γ.content ≠ 0 :=
      Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hN_ne) (Nat.ne_of_gt hγ_pos)
    exact (pow_dvd_iff_le_natVal hp.two_le hne).mp
      (Nat.dvd_trans pow_natVal_dvd hc_dvd_Nγ)
  rw [natVal_mul hp (Int.natAbs_ne_zero.mpr hN_ne) (Nat.ne_of_gt hγ_pos)] at h2
  have hN0 : natVal p (α.norm T D).natAbs = 0 := by
    rw [natVal_eq_zero_iff hp.two_le (Int.natAbs_ne_zero.mpr hN_ne)]
    intro hdiv; exact hunit (Int.ofNat_dvd_left.mpr hdiv)
  rw [hN0, Nat.zero_add] at h2
  exact Nat.le_antisymm h2 h1

end QuadraticPowerContent
