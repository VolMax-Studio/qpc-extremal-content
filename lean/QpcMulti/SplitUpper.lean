import QpcMulti.NonsplitUpper

namespace QpcMulti

/-- The two prime-ideal orientations above an unramified split prime. -/
inductive SplitOrientation
  | first
  | second
  deriving DecidableEq, Repr

/-- Ambient maximal-order coordinates used only for the split bridge. -/
def toAmbientPair (f : Nat) (x : QPair) : QuadraticPowerContent.QPair :=
  ⟨x.a, (f : Int) * x.b⟩

/-- A normalized pair already stores ambient coordinates; no second conductor factor is applied. -/
def ambientCoords (x : QPair) : QuadraticPowerContent.QPair :=
  ⟨x.a, x.b⟩

/-- Residual valuation in the first split orientation after actual ambient
normalization. -/
def splitFirstResidual (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) : Nat :=
  let r := ambientCoords (normalizedAmbient p f x)
  if (p : Int) ∣ r.a + s1 * r.b then
    QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D r) else 0

/-- Residual valuation in the second split orientation after actual ambient
normalization. -/
def splitSecondResidual (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) : Nat :=
  let r := ambientCoords (normalizedAmbient p f x)
  if (p : Int) ∣ r.a + (T - s1) * r.b then
    QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D r) else 0

/-- Ambient content and order norm valuation functions used by the concrete
split partition. -/
def splitFactorContent (p f : Nat) (x : QPair) : Nat :=
  ambientContentVal p f x

def splitFactorWeight (T D : Int) (p f : Nat) (x : QPair) : Nat :=
  orderNormValuation T D f p x

def splitFirstPositive (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) : Prop :=
  0 < splitFirstResidual T D p f s1 x

def splitFirstPositiveBool (T D : Int) (p f : Nat) (s1 : Int) (x : QPair) : Bool :=
  decide (0 < splitFirstResidual T D p f s1 x)

def splitLeftFactors (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : List QPair :=
  xs.filter (splitFirstPositiveBool T D p f s1)

def splitRightFactors (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : List QPair :=
  xs.filter (fun x => !(splitFirstPositiveBool T D p f s1 x))

def splitContentTotal (p f : Nat) (xs : List QPair) : Nat :=
  (xs.map (splitFactorContent p f)).sum

def splitFirstTotal (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : Nat :=
  (xs.map (splitFirstResidual T D p f s1)).sum

def splitSecondTotal (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : Nat :=
  (xs.map (splitSecondResidual T D p f s1)).sum

def splitLeftContentTotal (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : Nat :=
  ((splitLeftFactors T D p f s1 xs).map (splitFactorContent p f)).sum

def splitRightContentTotal (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : Nat :=
  ((splitRightFactors T D p f s1 xs).map (splitFactorContent p f)).sum

def splitLeftWeightTotal (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : Nat :=
  ((splitLeftFactors T D p f s1 xs).map (splitFactorWeight T D p f)).sum

def splitRightWeightTotal (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) : Nat :=
  ((splitRightFactors T D p f s1 xs).map (splitFactorWeight T D p f)).sum

/-- Filtering by the first positive orientation is an actual partition of the
original valuation list; residual-unit factors go to the right. -/
theorem split_orientation_partition
    (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) :
    IsPartition (xs.map (splitFactorWeight T D p f))
      ((splitLeftFactors T D p f s1 xs).map (splitFactorWeight T D p f))
      ((splitRightFactors T D p f s1 xs).map (splitFactorWeight T D p f)) := by
  induction xs with
  | nil => exact IsPartition.nil
  | cons x xs ih =>
      by_cases hp : 0 < splitFirstResidual T D p f s1 x
      · simp [splitLeftFactors, splitRightFactors, splitFirstPositiveBool, hp]
        exact IsPartition.left ih
      · simp [splitLeftFactors, splitRightFactors, splitFirstPositiveBool, hp]
        exact IsPartition.right ih

theorem toAmbientPair_adapted (f : Nat) (x : QPair) :
    toAmbientPair f x = ⟨(adapted f x).a, (adapted f x).b⟩ := by
  rfl

theorem toAmbientPair_mul (T D : Int) (f : Nat) (x y : QPair) :
    toAmbientPair f (orderMul T D f x y) =
      QuadraticPowerContent.QPair.mul T D (toAmbientPair f x) (toAmbientPair f y) := by
  have h := adapted_orderMul T D f x y
  cases x; cases y
  simp only [toAmbientPair, adapted, orderMul, QuadraticPowerContent.QPair.mul,
    QuadraticPowerContent.compX, QuadraticPowerContent.compY, mul]
  congr 1 <;> ring

theorem toAmbientPair_orderProduct (T D : Int) (f : Nat) (xs : List QPair) :
    toAmbientPair f (orderProduct T D f xs) =
      QuadraticPowerContent.QPair.prodList T D
        (xs.map (fun x => toAmbientPair f x)) := by
  induction xs with
  | nil => simp [orderProduct, adapted, toAmbientPair,
      QuadraticPowerContent.QPair.prodList, QuadraticPowerContent.QPair.one,
      QuadraticPowerContent.QPair.scale]
  | cons x xs ih =>
      simp only [orderProduct, List.map_cons]
      rw [toAmbientPair_mul, ih]
      rfl

/-- Removing ambient p-content from one order factor is an exact scaling identity. -/
theorem adapted_eq_scale_normalized
    {p f : Nat} {x : QPair} (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f) (hx : x ≠ ⟨0, 0⟩) :
    toAmbientPair f x =
      QuadraticPowerContent.QPair.scale
        ((p : Int) ^ ambientContentVal p f x)
        (ambientCoords (normalizedAmbient p f x)) := by
  let C := ambientContentVal p f x
  let y : Int := (f : Int) * x.b
  have hg0 : Int.gcd x.a y ≠ 0 := ambient_gcd_ne_zero hf hx
  have hCpow : (p : Int) ^ C ∣ Int.gcd x.a y := by
    dsimp [C, ambientContentVal, y]
    exact_mod_cast (QuadraticPowerContent.pow_natVal_dvd (p := p)
      (n := Int.gcd x.a y))
  have hpa : (p : Int) ^ C ∣ x.a := Int.dvd_trans (by exact_mod_cast hCpow)
    (Int.gcd_dvd_left _ _)
  have hpb : (p : Int) ^ C ∣ y := Int.dvd_trans (by exact_mod_cast hCpow)
    (Int.gcd_dvd_right _ _)
  have ha : x.a = (p : Int) ^ C * (x.a / (p : Int) ^ C) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpa).symm
  have hb : y = (p : Int) ^ C * (y / (p : Int) ^ C) := by
    rw [Int.mul_comm]
    exact (Int.ediv_mul_cancel hpb).symm
  cases x with
  | mk a b =>
    dsimp [toAmbientPair, normalizedAmbient, adapted, C, y] at *
    simp only [QuadraticPowerContent.QPair.scale]
    congr 1

/-- Product of normalized ambient factors, with the removed p-powers collected. -/
theorem ambientProduct_scale_normalized
    {T D : Int} {p f : Nat} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩) :
    let ys := xs.map (normalizedAmbient p f)
    toAmbientPair f (orderProduct T D f xs) =
      QuadraticPowerContent.QPair.scale
        ((p : Int) ^ (xs.map (ambientContentVal p f)).sum)
        (QuadraticPowerContent.QPair.prodList T D
          (ys.map ambientCoords)) := by
  induction xs with
  | nil => simp [orderProduct, adapted, toAmbientPair,
      QuadraticPowerContent.QPair.prodList, QuadraticPowerContent.QPair.one,
      QuadraticPowerContent.QPair.scale]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, orderProduct]
      have hx0 := hx x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ ⟨0, 0⟩ := by
        intro y hy; exact hx y (by simp [hy])
      rw [toAmbientPair_mul, adapted_eq_scale_normalized hp hf hx0, ih hxs]
      rw [QuadraticPowerContent.QPair.mul_scale,
        QuadraticPowerContent.QPair.scale_mul]
      simp only [QuadraticPowerContent.QPair.scale,
        QuadraticPowerContent.QPair.prodList]
      have hpows : (p : Int) ^ (xs.map (ambientContentVal p f)).sum *
          (p : Int) ^ ambientContentVal p f x =
          (p : Int) ^ (ambientContentVal p f x +
            (xs.map (ambientContentVal p f)).sum) := by
        rw [← pow_add, Nat.add_comm]
      congr 1 <;> (rw [← mul_assoc, hpows])

/-- The p-content of a scaled ambient pair is the scaling exponent plus the
content of the primitive residual. -/
theorem ambientContent_scale_residual
    {p : Nat} {k : Nat} {z : QuadraticPowerContent.QPair}
    (hp : QuadraticPowerContent.IsPrime p) (hz : z ≠ QuadraticPowerContent.QPair.zero) :
    QuadraticPowerContent.natVal p
        (Int.gcd (((p : Int)^k) * z.a) (((p : Int)^k) * z.b)) =
      k + QuadraticPowerContent.natVal p z.content := by
  rw [← Int.natCast_pow, QuadraticPowerContent.int_gcd_mul_left]
  have hcontent : z.content ≠ 0 := by
    intro h0
    apply hz
    exact (QuadraticPowerContent.QPair.content_eq_zero_iff z).mp h0
  change QuadraticPowerContent.natVal p (p ^ k * z.content) =
    k + QuadraticPowerContent.natVal p z.content
  rw [QuadraticPowerContent.natVal_mul hp (pow_ne_zero _ hp.ne_zero) hcontent]
  rw [QuadraticPowerContent.natVal_prime_pow hp]

/-- Conditional split bridge: an actual split root and the normalized factors
are fed to the frozen S1-E orientation theorem.  The conclusion is the actual
order product content formula; no formula is stored as a certificate field. -/
theorem split_product_content_bridge
    {T D : Int} {p f : Nat} (s1 : Int) (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    let azs := (xs.map (normalizedAmbient p f)).map ambientCoords
    ambientContentVal p f (orderProduct T D f xs) =
      (xs.map (ambientContentVal p f)).sum +
        min ((azs.map (fun z =>
          if (p : Int) ∣ z.a + s1 * z.b then
            QuadraticPowerContent.intVal p
              (QuadraticPowerContent.QPair.norm T D z) else 0)).sum)
          ((azs.map (fun z =>
          if (p : Int) ∣ z.a + (T - s1) * z.b then
            QuadraticPowerContent.intVal p
              (QuadraticPowerContent.QPair.norm T D z) else 0)).sum) := by
  let ys := xs.map (normalizedAmbient p f)
  let azs := ys.map ambientCoords
  have hxs_nz : ∀ x ∈ xs, ambientCoords (normalizedAmbient p f x) ≠
      QuadraticPowerContent.QPair.zero := by
    intro x hxmem hz
    have hx0 := hx x hxmem
    have hnormx := hnorm x hxmem
    have hn := normalizedAmbient_norm_ne_zero hp hf hx0 hnormx
    apply hn
    have hzq := congrArg (fun z : QuadraticPowerContent.QPair =>
        QuadraticPowerContent.qNorm T D z.a z.b) hz
    simpa [ambientCoords, QpcMulti.qNorm, QuadraticPowerContent.qNorm,
      QuadraticPowerContent.QPair.zero] using hzq
  have hprim : ∀ z ∈ azs, ¬ p ∣ z.content := by
    intro z hzmem
    rcases List.mem_map.mp hzmem with ⟨y, hymem, rfl⟩
    rcases List.mem_map.mp hymem with ⟨x, hxmem, rfl⟩
    have hx0 := hx x hxmem
    have hpprim := normalizedAmbient_localPrimitive hp hf hx0
    intro hd
    apply hpprim
    exact_mod_cast hd
  have hnorm_ne : ∀ z ∈ azs,
      QuadraticPowerContent.QPair.norm T D z ≠ 0 := by
    intro z hzmem
    rcases List.mem_map.mp hzmem with ⟨y, hymem, rfl⟩
    rcases List.mem_map.mp hymem with ⟨x, hxmem, rfl⟩
    have hx0 := hx x hxmem
    have hn := normalizedAmbient_norm_ne_zero hp hf hx0 (hnorm x hxmem)
    simpa [ambientCoords, QpcMulti.qNorm, QuadraticPowerContent.QPair.norm,
      QuadraticPowerContent.qNorm] using hn
  have hsplit := QuadraticPowerContent.unramified_split_orientation_content
    T D s1 p hp hdisc hs azs hprim hnorm_ne
  have hprodscale := ambientProduct_scale_normalized (T := T) (D := D) xs hp hf hx
  have hprod_nz : QuadraticPowerContent.QPair.prodList T D azs ≠
      QuadraticPowerContent.QPair.zero := by
    intro hz
    have hn : QuadraticPowerContent.QPair.norm T D
        (QuadraticPowerContent.QPair.prodList T D azs) = 0 := by
      rw [hz]; simp [QuadraticPowerContent.QPair.norm,
        QuadraticPowerContent.qNorm, QuadraticPowerContent.QPair.zero]
    rw [QuadraticPowerContent.QPair.prodList_norm] at hn
    have hneprod : (azs.map (fun z =>
        QuadraticPowerContent.QPair.norm T D z)).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hz
      rcases List.mem_map.mp hz with ⟨z, hzmem, hzero⟩
      exact (hnorm_ne z hzmem) hzero
    exact hneprod hn
  have hcontent_scale := ambientContent_scale_residual
    (k := (xs.map (ambientContentVal p f)).sum)
    (z := QuadraticPowerContent.QPair.prodList T D azs) hp hprod_nz
  have hcoord := congrArg (fun z : QuadraticPowerContent.QPair =>
      QuadraticPowerContent.natVal p (Int.gcd z.a z.b)) hprodscale
  have hcoord' : ambientContentVal p f (orderProduct T D f xs) =
      (xs.map (ambientContentVal p f)).sum +
        QuadraticPowerContent.natVal p
          (QuadraticPowerContent.QPair.prodList T D azs).content := by
    calc
      ambientContentVal p f (orderProduct T D f xs) =
          QuadraticPowerContent.natVal p
            (Int.gcd (toAmbientPair f (orderProduct T D f xs)).a
              (toAmbientPair f (orderProduct T D f xs)).b) := by
                rfl
      _ = QuadraticPowerContent.natVal p
            (Int.gcd
              (QuadraticPowerContent.QPair.scale
                ((p : Int) ^ (xs.map (ambientContentVal p f)).sum)
                (QuadraticPowerContent.QPair.prodList T D azs)).a
              (QuadraticPowerContent.QPair.scale
                ((p : Int) ^ (xs.map (ambientContentVal p f)).sum)
                (QuadraticPowerContent.QPair.prodList T D azs)).b) := hcoord
      _ = (xs.map (ambientContentVal p f)).sum +
          QuadraticPowerContent.natVal p
            (QuadraticPowerContent.QPair.prodList T D azs).content := by
              simpa [QuadraticPowerContent.QPair.scale] using hcontent_scale
  rw [hcoord']
  congr 1



/-- The two roots have a unit difference at an unramified split prime. -/
theorem split_root_diff_not_dvd
    {T D : Int} {p : Nat} {s1 : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D) :
    ¬ (p : Int) ∣ (T - s1) - s1 := by
  intro hd
  have hsq : (p : Int) ∣ ((T - s1) - s1) ^ 2 := by
    have hsq' : (p : Int) ∣ ((T - s1) - s1) * ((T - s1) - s1) :=
      Int.dvd_mul_of_dvd_left hd
    simpa [pow_two] using hsq' 
  have hdisc_dvd : (p : Int) ∣ QuadraticPowerContent.disc T D := by
    have hid : QuadraticPowerContent.disc T D =
        ((T - s1) - s1) ^ 2 - 4 * (s1 ^ 2 - T * s1 + D) := by
      simp [QuadraticPowerContent.disc]
      ring
    rw [hid]
    exact Int.dvd_sub hsq (Int.dvd_mul_of_dvd_right hs)
  exact hdisc hdisc_dvd

/-- A locally primitive ambient pair cannot meet both split orientations. -/
theorem split_primitive_not_both
    {T D : Int} {p : Nat} {s1 : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    {z : QuadraticPowerContent.QPair}
    (hprim : ¬ p ∣ z.content) :
    ¬ ((p : Int) ∣ z.a + s1 * z.b ∧
      (p : Int) ∣ z.a + (T - s1) * z.b) := by
  intro hboth
  have hmul : (p : Int) ∣ ((T - s1) - s1) * z.b := by
    have hid : ((T - s1) - s1) * z.b =
        (z.a + (T - s1) * z.b) - (z.a + s1 * z.b) := by ring
    rw [hid]
    exact Int.dvd_sub hboth.2 hboth.1
  rcases hp.dvd_mul_int hmul with hroot | hb
  · exact (split_root_diff_not_dvd hp hdisc hs) hroot
  · have ha : (p : Int) ∣ z.a := by
      have hid : z.a = (z.a + s1 * z.b) - s1 * z.b := by ring
      rw [hid]
      exact Int.dvd_sub hboth.1 (Int.dvd_mul_of_dvd_right hb)
    apply hprim
    exact_mod_cast Int.dvd_gcd ha hb

/-- A split norm is divisible exactly when one of the two root evaluations is. -/
theorem split_norm_dvd_iff_either
    {T D : Int} {p : Nat} {s1 : Int}
    (hp : QuadraticPowerContent.IsPrime p)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (z : QuadraticPowerContent.QPair) :
    (p : Int) ∣ QuadraticPowerContent.QPair.norm T D z ↔
      (p : Int) ∣ z.a + s1 * z.b ∨
      (p : Int) ∣ z.a + (T - s1) * z.b := by
  have hid : QuadraticPowerContent.QPair.norm T D z =
      (z.a + s1 * z.b) * (z.a + (T - s1) * z.b) +
        (s1 ^ 2 - T * s1 + D) * z.b ^ 2 := by
    simp [QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm]
    ring
  constructor
  · intro hn
    have hprod : (p : Int) ∣
        (z.a + s1 * z.b) * (z.a + (T - s1) * z.b) := by
      rw [show (z.a + s1 * z.b) * (z.a + (T - s1) * z.b) =
          QuadraticPowerContent.QPair.norm T D z -
            (s1 ^ 2 - T * s1 + D) * z.b ^ 2 by omega]
      exact Int.dvd_sub hn (Int.dvd_mul_of_dvd_left hs)
    exact hp.dvd_mul_int hprod
  · intro hor
    rw [hid]
    apply Int.dvd_add _ (Int.dvd_mul_of_dvd_left hs)
    rcases hor with h1 | h2
    · exact Int.dvd_mul_of_dvd_left h1
    · exact Int.dvd_mul_of_dvd_right h2

/-- Per-factor split data on the actual order semantics.  The residual values
are actual valuations of the normalized ambient norm, and positive residual
valuation forces full conductor saturation via the general norm-excess lemma. -/
theorem split_factor_bridge
    {T D : Int} {p f h : Nat} {s1 : Int} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : x ≠ ⟨0, 0⟩)
    (hprim : locallyPrimitive p x)
    (hnorm : orderNorm T D f x ≠ 0) :
    let c := ambientContentVal p f x
    let r := ambientCoords (normalizedAmbient p f x)
    let u₁ := if (p : Int) ∣ r.a + s1 * r.b then
      QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D r) else 0
    let u₂ := if (p : Int) ∣ r.a + (T - s1) * r.b then
      QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D r) else 0
    let v := orderNormValuation T D f p x
    c ≤ h ∧ v = 2 * c + u₁ + u₂ ∧
      (u₁ = 0 ∨ u₂ = 0) ∧
      ((0 < u₁ ∨ 0 < u₂) → c = h) := by
  let c := ambientContentVal p f x
  let r := ambientCoords (normalizedAmbient p f x)
  let u₁ := if (p : Int) ∣ r.a + s1 * r.b then
      QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D r) else 0
  let u₂ := if (p : Int) ∣ r.a + (T - s1) * r.b then
      QuadraticPowerContent.intVal p (QuadraticPowerContent.QPair.norm T D r) else 0
  let v := orderNormValuation T D f p x
  have ht0 := orderContentVal_zero_of_locallyPrimitive hp hx hprim
  have hdef := content_defect_bounds hp hf hx
  have hc_le : c ≤ h := by
    dsimp [c]
    rw [← hh]
    omega
  have hval := normalizedAmbient_valuation hp hf hx hnorm
  have hres_ne := normalizedAmbient_norm_ne_zero hp hf hx hnorm
  have hval0 : v = 2 * c +
      QuadraticPowerContent.intVal p (qNorm T D (normalizedAmbient p f x)) := by
    simpa [v, c, orderNormValuation, orderNorm] using hval
  have hval' : v = 2 * c +
      QuadraticPowerContent.intVal p
        (QuadraticPowerContent.QPair.norm T D r) := by
    simpa [r, ambientCoords, QpcMulti.qNorm,
      QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm] using hval0
  have hprimr : ¬ p ∣ r.content := by
    intro hd
    apply normalizedAmbient_localPrimitive hp hf hx
    exact_mod_cast hd
  have hresval : QuadraticPowerContent.intVal p
      (QuadraticPowerContent.QPair.norm T D r) = u₁ + u₂ := by
    by_cases he₁ : (p : Int) ∣ r.a + s1 * r.b
    · have hnormdiv : (p : Int) ∣
          QuadraticPowerContent.QPair.norm T D r :=
        (split_norm_dvd_iff_either hp hs r).mpr (Or.inl he₁)
      have he₂ : ¬ (p : Int) ∣ r.a + (T - s1) * r.b := by
        intro h₂
        exact (split_primitive_not_both hp hdisc hs hprimr) ⟨he₁, h₂⟩
      simp [u₁, u₂, he₁, he₂]
    · by_cases he₂ : (p : Int) ∣ r.a + (T - s1) * r.b
      · have hnormdiv : (p : Int) ∣
            QuadraticPowerContent.QPair.norm T D r :=
          (split_norm_dvd_iff_either hp hs r).mpr (Or.inr he₂)
        simp [u₁, u₂, he₁, he₂]
      · have hnorm_not : ¬ (p : Int) ∣
            QuadraticPowerContent.QPair.norm T D r := by
          intro hd
          rcases (split_norm_dvd_iff_either hp hs r).mp hd with h₁ | h₂
          · exact he₁ h₁
          · exact he₂ h₂
        have hz : QuadraticPowerContent.intVal p
            (QuadraticPowerContent.QPair.norm T D r) = 0 :=
          (QuadraticPowerContent.intVal_eq_zero_iff hp.two_le hres_ne).mpr hnorm_not
        simp [u₁, u₂, he₁, he₂, hz]
  have hu0 : u₁ = 0 ∨ u₂ = 0 := by
    by_cases he₁ : (p : Int) ∣ r.a + s1 * r.b
    · right
      by_cases he₂ : (p : Int) ∣ r.a + (T - s1) * r.b
      · exact False.elim ((split_primitive_not_both hp hdisc hs hprimr) ⟨he₁, he₂⟩)
      · simp [u₂, he₂]
    · left
      simp [u₁, he₁]
  have hexact : (0 < u₁ ∨ 0 < u₂) → c = h := by
    intro hpos
    have hrespos : 0 < QuadraticPowerContent.intVal p
        (QuadraticPowerContent.QPair.norm T D r) := by
      rcases hpos with h1 | h2
      · by_cases he : (p : Int) ∣ r.a + s1 * r.b
        · simpa [u₁, he] using h1
        · simp [u₁, he] at h1
      · by_cases he : (p : Int) ∣ r.a + (T - s1) * r.b
        · simpa [u₂, he] using h2
        · simp [u₂, he] at h2
    have hexcess : QuadraticPowerContent.intVal p
        (qNorm T D (adapted f x)) > 2 * c := by
      have hv := hval'
      omega
    have hg := norm_excess_forces_exact_defect_general hp hf hx hnorm hexcess
    have ht0' : orderContentVal p x = 0 := ht0
    have hhh : conductorVal p f = h := hh
    omega
  have hvsplit : v = 2 * c + u₁ + u₂ := by
    rw [hval', hresval]
    simp [Nat.add_assoc]
  exact ⟨hc_le, hvsplit, hu0, hexact⟩


/-- Named-function form of the factor bridge used by the finite-list proof. -/
theorem split_factor_bridge_named
    {T D : Int} {p f h : Nat} {s1 : Int} {x : QPair}
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : x ≠ ⟨0, 0⟩)
    (hprim : locallyPrimitive p x)
    (hnorm : orderNorm T D f x ≠ 0) :
    splitFactorContent p f x ≤ h ∧
      splitFactorWeight T D p f x =
        2 * splitFactorContent p f x +
          splitFirstResidual T D p f s1 x +
          splitSecondResidual T D p f s1 x ∧
      (splitFirstResidual T D p f s1 x = 0 ∨
        splitSecondResidual T D p f s1 x = 0) ∧
      ((0 < splitFirstResidual T D p f s1 x ∨
        0 < splitSecondResidual T D p f s1 x) →
        splitFactorContent p f x = h) := by
  simpa [splitFactorContent, splitFactorWeight, splitFirstResidual,
    splitSecondResidual] using
    (split_factor_bridge (T := T) (D := D) (p := p) (f := f) (h := h)
      (s1 := s1) (x := x) hp hf hh hdisc hs hx hprim hnorm)

/-- Named-function form of the actual split product-content identity. -/
theorem split_product_content_bridge_named
    {T D : Int} {p f : Nat} (s1 : Int) (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p)
    (hf : 1 ≤ f)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    ambientContentVal p f (orderProduct T D f xs) =
      (xs.map (splitFactorContent p f)).sum +
        min (xs.map (splitFirstResidual T D p f s1)).sum
          (xs.map (splitSecondResidual T D p f s1)).sum := by
  have hfirst : splitFirstResidual T D p f s1 =
      (fun x => if (p : Int) ∣
          (ambientCoords (normalizedAmbient p f x)).a +
            s1 * (ambientCoords (normalizedAmbient p f x)).b then
        QuadraticPowerContent.intVal p
          (QuadraticPowerContent.QPair.norm T D
            (ambientCoords (normalizedAmbient p f x))) else 0) := by
    funext x
    rfl
  have hsecond : splitSecondResidual T D p f s1 =
      (fun x => if (p : Int) ∣
          (ambientCoords (normalizedAmbient p f x)).a +
            (T - s1) * (ambientCoords (normalizedAmbient p f x)).b then
        QuadraticPowerContent.intVal p
          (QuadraticPowerContent.QPair.norm T D
            (ambientCoords (normalizedAmbient p f x))) else 0) := by
    funext x
    rfl
  have hcontent : splitFactorContent p f = ambientContentVal p f := by
    rfl
  rw [hcontent, hfirst, hsecond]
  simpa [List.map_map, Function.comp_apply, Function.comp_def] using
    (split_product_content_bridge s1 xs hp hf hdisc hs hx hnorm)

/-- The content lists are partitioned by the same orientation predicate. -/
theorem split_content_partition
    (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) :
    IsPartition (xs.map (splitFactorContent p f))
      ((splitLeftFactors T D p f s1 xs).map (splitFactorContent p f))
      ((splitRightFactors T D p f s1 xs).map (splitFactorContent p f)) := by
  induction xs with
  | nil => exact IsPartition.nil
  | cons x xs ih =>
      by_cases hp : 0 < splitFirstResidual T D p f s1 x
      · simp [splitLeftFactors, splitRightFactors, splitFirstPositiveBool, hp]
        exact IsPartition.left ih
      · simp [splitLeftFactors, splitRightFactors, splitFirstPositiveBool, hp]
        exact IsPartition.right ih

/-- Additivity of the actual factor decomposition over a finite list. -/
theorem split_weight_sum_decomposition
    {T D : Int} {p f h : Nat} {s1i : Int} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1i ^ 2 - T * s1i + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    (xs.map (splitFactorWeight T D p f)).sum =
      2 * (xs.map (splitFactorContent p f)).sum +
        (xs.map (splitFirstResidual T D p f s1i)).sum +
          (xs.map (splitSecondResidual T D p f s1i)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx0 : x ≠ ⟨0, 0⟩ := hx x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ ⟨0, 0⟩ := by
        intro y hy
        exact hx y (by simp [hy])
      have hp0 := hprim x (by simp)
      have hps : ∀ y ∈ xs, locallyPrimitive p y := by
        intro y hy
        exact hprim y (by simp [hy])
      have hn0 := hnorm x (by simp)
      have hns : ∀ y ∈ xs, orderNorm T D f y ≠ 0 := by
        intro y hy
        exact hnorm y (by simp [hy])
      have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
        (f := f) (h := h) (s1 := s1i) (x := x) hp hf hh hdisc hs hx0 hp0 hn0
      have hi := ih hxs hps hns
      simp only [List.map_cons, List.sum_cons] at hi ⊢
      omega

/-- The first-orientation side has exactly `2 CL + A`; the second
residual is zero on every factor admitted to this side. -/
theorem split_left_weight_sum
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    ((splitLeftFactors T D p f s1 xs).map (splitFactorWeight T D p f)).sum =
      2 * ((splitLeftFactors T D p f s1 xs).map (splitFactorContent p f)).sum +
        ((splitLeftFactors T D p f s1 xs).map
          (splitFirstResidual T D p f s1)).sum := by
  induction xs with
  | nil => simp [splitLeftFactors]
  | cons x xs ih =>
      have hx0 : x ≠ ⟨0, 0⟩ := hx x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ ⟨0, 0⟩ := by
        intro y hy; exact hx y (by simp [hy])
      have hp0 := hprim x (by simp)
      have hps : ∀ y ∈ xs, locallyPrimitive p y := by
        intro y hy; exact hprim y (by simp [hy])
      have hn0 := hnorm x (by simp)
      have hns : ∀ y ∈ xs, orderNorm T D f y ≠ 0 := by
        intro y hy; exact hnorm y (by simp [hy])
      have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
        (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs hx0 hp0 hn0
      have hi := ih hxs hps hns
      by_cases hpos : 0 < splitFirstResidual T D p f s1 x
      · have hu2 : splitSecondResidual T D p f s1 x = 0 := by
          omega
        simp [splitLeftFactors, splitFirstPositiveBool, hpos] at hi ⊢
        omega
      · simp [splitLeftFactors, splitFirstPositiveBool, hpos] at hi ⊢
        exact hi

/-- The complementary side has exactly `2 CR + B`. -/
theorem split_right_weight_sum
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    ((splitRightFactors T D p f s1 xs).map (splitFactorWeight T D p f)).sum =
      2 * ((splitRightFactors T D p f s1 xs).map (splitFactorContent p f)).sum +
        ((splitRightFactors T D p f s1 xs).map
          (splitSecondResidual T D p f s1)).sum := by
  induction xs with
  | nil => simp [splitRightFactors]
  | cons x xs ih =>
      have hx0 : x ≠ ⟨0, 0⟩ := hx x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ ⟨0, 0⟩ := by
        intro y hy; exact hx y (by simp [hy])
      have hp0 := hprim x (by simp)
      have hps : ∀ y ∈ xs, locallyPrimitive p y := by
        intro y hy; exact hprim y (by simp [hy])
      have hn0 := hnorm x (by simp)
      have hns : ∀ y ∈ xs, orderNorm T D f y ≠ 0 := by
        intro y hy; exact hnorm y (by simp [hy])
      have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
        (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs hx0 hp0 hn0
      have hi := ih hxs hps hns
      by_cases hpos : 0 < splitFirstResidual T D p f s1 x
      · simp [splitRightFactors, splitFirstPositiveBool, hpos] at hi ⊢
        exact hi
      · have hu1 : splitFirstResidual T D p f s1 x = 0 := by
          omega
        simp [splitRightFactors, splitFirstPositiveBool, hpos] at hi ⊢
        omega

/-- A positive first-orientation sum supplies a saturated content on the
left side. -/
theorem split_left_content_ge_h
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA : 0 < (xs.map (splitFirstResidual T D p f s1)).sum) :
    h ≤ ((splitLeftFactors T D p f s1 xs).map
      (splitFactorContent p f)).sum := by
  rcases List.sum_pos_iff_exists_pos_nat.mp hA with ⟨u, hu, hu_pos⟩
  rcases List.mem_map.mp hu with ⟨x, hxmem, rfl⟩
  have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
    (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
    (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)
  have hsat : splitFactorContent p f x = h :=
    hd.2.2.2 (Or.inl hu_pos)
  have hleft : x ∈ splitLeftFactors T D p f s1 xs := by
    exact List.mem_filter.mpr ⟨hxmem, by
      simp [splitLeftFactors, splitFirstPositiveBool, hu_pos]⟩
  have hmem : splitFactorContent p f x ∈
      (splitLeftFactors T D p f s1 xs).map (splitFactorContent p f) :=
    List.mem_map.mpr ⟨x, hleft, rfl⟩
  rw [← hsat]
  exact List.le_sum_of_mem hmem

/-- A positive second-orientation sum supplies a saturated content on the
right side; the primitive orientation exclusion puts it there. -/
theorem split_right_content_ge_h
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hB : 0 < (xs.map (splitSecondResidual T D p f s1)).sum) :
    h ≤ ((splitRightFactors T D p f s1 xs).map
      (splitFactorContent p f)).sum := by
  rcases List.sum_pos_iff_exists_pos_nat.mp hB with ⟨u, hu, hu_pos⟩
  rcases List.mem_map.mp hu with ⟨x, hxmem, rfl⟩
  have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
    (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
    (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)
  have hu1_zero : splitFirstResidual T D p f s1 x = 0 := by
    omega
  have hsat : splitFactorContent p f x = h :=
    hd.2.2.2 (Or.inr hu_pos)
  have hright : x ∈ splitRightFactors T D p f s1 xs := by
    exact List.mem_filter.mpr ⟨hxmem, by
      simp [splitRightFactors, splitFirstPositiveBool, hu1_zero]⟩
  have hmem : splitFactorContent p f x ∈
      (splitRightFactors T D p f s1 xs).map (splitFactorContent p f) :=
    List.mem_map.mpr ⟨x, hright, rfl⟩
  rw [← hsat]
  exact List.le_sum_of_mem hmem

theorem split_left_first_total
    (T D : Int) (p f : Nat) (s1 : Int) (xs : List QPair) :
    ((splitLeftFactors T D p f s1 xs).map
      (splitFirstResidual T D p f s1)).sum =
      (xs.map (splitFirstResidual T D p f s1)).sum := by
  induction xs with
  | nil => simp [splitLeftFactors]
  | cons x xs ih =>
      by_cases hp : 0 < splitFirstResidual T D p f s1 x
      · have hn : 0 ≤ splitFirstResidual T D p f s1 x := Nat.zero_le _
        simp [splitLeftFactors, splitFirstPositiveBool, hp] at ih ⊢
        omega
      · have hz : splitFirstResidual T D p f s1 x = 0 := by omega
        simpa [splitLeftFactors, splitFirstPositiveBool, hp, hz] using ih

theorem split_right_second_total
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    ((splitRightFactors T D p f s1 xs).map
      (splitSecondResidual T D p f s1)).sum =
      (xs.map (splitSecondResidual T D p f s1)).sum := by
  induction xs with
  | nil => simp [splitRightFactors]
  | cons x xs ih =>
      have hx0 : x ≠ ⟨0, 0⟩ := hx x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ ⟨0, 0⟩ := by
        intro y hy; exact hx y (by simp [hy])
      have hp0 := hprim x (by simp)
      have hps : ∀ y ∈ xs, locallyPrimitive p y := by
        intro y hy; exact hprim y (by simp [hy])
      have hn0 := hnorm x (by simp)
      have hns : ∀ y ∈ xs, orderNorm T D f y ≠ 0 := by
        intro y hy; exact hnorm y (by simp [hy])
      have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
        (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs hx0 hp0 hn0
      by_cases hp : 0 < splitFirstResidual T D p f s1 x
      · have hz : splitSecondResidual T D p f s1 x = 0 := by omega
        have hi := ih hxs hps hns
        simpa [splitRightFactors, splitFirstPositiveBool, hp, hz] using hi
      · have hz : splitFirstResidual T D p f s1 x = 0 := by omega
        have hi := ih hxs hps hns
        simp [splitRightFactors, splitFirstPositiveBool, hp, hz] at hi ⊢
        omega

/-- Concrete arithmetic for the branch in which both split orientations occur.
The two filtered lists are the actual factor partition, so the witness below
is a member of the reference spectrum rather than a certificate premise. -/
theorem split_both_orientations_upper
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA : 0 < splitFirstTotal T D p f s1 xs)
    (hB : 0 < splitSecondTotal T D p f s1 xs) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) ≤
      (xs.length - 1) * h := by
  let ws := xs.map (orderNormValuation T D f p)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  let A0 := splitFirstTotal T D p f s1 xs
  let B0 := splitSecondTotal T D p f s1 xs
  let CL := splitLeftContentTotal T D p f s1 xs
  let CR := splitRightContentTotal T D p f s1 xs
  let L := splitLeftWeightTotal T D p f s1 xs
  let R := splitRightWeightTotal T D p f s1 xs
  let K := D0 - 2 * h
  have hprodNz : orderProduct T D f xs ≠ ⟨0, 0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hprodC := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hCformula : C = D0 + min A0 B0 := by
    simpa [C, D0, A0, B0, splitContentTotal, splitFirstTotal,
      splitSecondTotal] using hprodC
  have hdef := content_defect_bounds hp hf hprodNz
  rcases hdef with ⟨hdef0, hdefh⟩
  have ht_le : orderContentVal p (orderProduct T D f xs) ≤ C := by
    exact orderContentVal_le_ambientContentVal hp hf hprodNz
  have hC_le_t_h : C ≤ orderContentVal p (orderProduct T D f xs) + h := by
    rw [hh] at hdefh
    dsimp [C]
    omega
  have hc_each : ∀ x ∈ xs, splitFactorContent p f x ≤ h := by
    intro x hxmem
    exact (split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)).1
  have hDupper : D0 ≤ xs.length * h := by
    have hsums := List.sum_le_sum (fun x hxmem => hc_each x hxmem)
    dsimp [D0, splitContentTotal] at hsums ⊢
    simpa using hsums
  have hpart := split_orientation_partition T D p f s1 xs
  have hpartC := split_content_partition T D p f s1 xs
  have hCLCR : CL + CR = D0 := by
    have hc := IsPartition.sum_conservation hpartC
    simpa [CL, CR, D0, splitLeftContentTotal, splitRightContentTotal,
      splitContentTotal] using hc
  have hCL : h ≤ CL := by
    exact split_left_content_ge_h (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm (by
        simpa [A0, splitFirstTotal] using hA)
  have hCR : h ≤ CR := by
    exact split_right_content_ge_h (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm (by
        simpa [B0, splitSecondTotal] using hB)
  have hLformula : L = 2 * CL + A0 := by
    have hl := split_left_weight_sum (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
    have hleftA := split_left_first_total T D p f s1 xs
    simpa [L, CL, A0, splitLeftWeightTotal, splitLeftContentTotal,
      splitFirstTotal, hleftA] using hl
  have hRformula : R = 2 * CR + B0 := by
    have hr := split_right_weight_sum (T := T) (D := D) (p := p) (f := f)
      (h := h) (s1 := s1) xs hp hf hh hdisc hs hx hprim hnorm
    have hrightB := split_right_second_total xs hp hf hh hdisc hs hx hprim hnorm
    simpa [R, CR, B0, splitRightWeightTotal, splitRightContentTotal,
      splitSecondTotal, hrightB] using hr
  have hD_CL₁ : D0 ≤ 2 * CL + K := by
    dsimp [K]
    omega
  have hCL_D₁ : 2 * CL ≤ D0 + K := by
    dsimp [K]
    omega
  have hD_CR₁ : D0 ≤ 2 * CR + K := by
    dsimp [K]
    omega
  have hCR_D₁ : 2 * CR ≤ D0 + K := by
    dsimp [K]
    omega
  have hC_le_s : C ≤ min L R + K := by
    rw [hCformula, hLformula, hRformula]
    by_cases hab : A0 ≤ B0 <;> by_cases hlr : 2 * CL + A0 ≤ 2 * CR + B0
    all_goals simp [Nat.min_def, hab, hlr]
    all_goals omega
  have hs_le_C : min L R ≤ C + K := by
    rw [hCformula, hLformula, hRformula]
    by_cases hab : A0 ≤ B0 <;> by_cases hlr : 2 * CL + A0 ≤ 2 * CR + B0
    all_goals simp [Nat.min_def, hab, hlr]
    all_goals omega
  have hpartRef : referenceMem ws (min L R) := by
    apply referenceMem_iff_partition_min.mpr
    refine ⟨(splitLeftFactors T D p f s1 xs).map (splitFactorWeight T D p f),
      (splitRightFactors T D p f s1 xs).map (splitFactorWeight T D p f), hpart, ?_⟩
    rfl
  have hclose : absDiff (orderContentVal p (orderProduct T D f xs)) (min L R) ≤ K + h := by
    unfold absDiff
    by_cases hts : orderContentVal p (orderProduct T D f xs) ≤ min L R
    · simp [hts]
      omega
    · have hst : min L R ≤ orderContentVal p (orderProduct T D f xs) :=
        Nat.le_of_not_ge hts
      simp [hts, hst]
      omega
  have hK : K + h = D0 - h := by
    dsimp [K]
    have h2h : 2 * h ≤ D0 := by omega
    omega
  have hDh : D0 - h ≤ (xs.length - 1) * h := by
    have hlenmul : (xs.length - 1) * h + h = xs.length * h := by
      calc
        (xs.length - 1) * h + h = (xs.length - 1) * h + 1 * h := by simp
        _ = ((xs.length - 1) + 1) * h := by rw [Nat.add_mul]
        _ = xs.length * h := by congr 1 <;> omega
    omega
  have hdist := actualDistance_lower ws
    (orderContentVal p (orderProduct T D f xs)) hpartRef
  dsimp [ws] at hdist
  rw [hK] at hclose
  exact le_trans hdist (le_trans hclose hDh)

theorem split_one_orientation_upper_local
    {weights : List Nat} {m h t D : Nat}
    (hm : 2 ≤ m) (hD : D ≤ m * h) (ht : t = D - h) :
    actualDistance weights t ≤ (m - 1) * h := by
  have hsub : 0 ∈ subsetSums weights := by
    induction weights with
    | nil => simp [subsetSums]
    | cons w ws ih => simp [subsetSums, ih]
  have hzero : referenceMem weights 0 := by
    apply referenceSpectrum_mem_iff.mpr
    refine ⟨0, hsub, ?_⟩
    simp [balancedPart]
  have hd := actualDistance_lower weights t hzero
  have hm1 : m = (m - 1) + 1 := by omega
  have hD' := hD
  rw [hm1, Nat.add_mul] at hD'
  have htbound : t ≤ (m - 1) * h := by omega
  have habs : absDiff t 0 = t := by
    unfold absDiff
    by_cases ht0 : t ≤ 0
    · have : t = 0 := Nat.eq_zero_of_le_zero ht0
      simp [this]
    · simp [ht0]
  have htbound' : absDiff t 0 ≤ (m - 1) * h := by
    rw [habs]
    exact htbound
  exact le_trans hd htbound'

theorem split_one_orientation_concrete
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hcase :
      (splitFirstTotal T D p f s1 xs = 0 ∧
        0 < splitSecondTotal T D p f s1 xs) ∨
      (splitSecondTotal T D p f s1 xs = 0 ∧
        0 < splitFirstTotal T D p f s1 xs)) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) ≤
      (xs.length - 1) * h := by
  let ws := xs.map (orderNormValuation T D f p)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  let A0 := splitFirstTotal T D p f s1 xs
  let B0 := splitSecondTotal T D p f s1 xs
  have hAplusB : 0 < A0 + B0 := by
    rcases hcase with ⟨hA0, hBpos⟩ | ⟨hB0, hApos⟩ <;>
      dsimp [A0, B0] at * <;> omega
  have hmin : min A0 B0 = 0 := by
    rcases hcase with ⟨hA0, hBpos⟩ | ⟨hB0, hApos⟩
    · simp [A0, B0, hA0]
    · simp [A0, B0, hB0]
  have hprodNz : orderProduct T D f xs ≠ ⟨0, 0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hprodC := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hCformula : C = D0 := by
    have hcf : C = D0 + min A0 B0 := by
      simpa [C, D0, A0, B0, splitContentTotal, splitFirstTotal,
        splitSecondTotal] using hprodC
    rw [hmin] at hcf
    simpa using hcf
  have hc_each : ∀ x ∈ xs, splitFactorContent p f x ≤ h := by
    intro x hxmem
    exact (split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)).1
  have hDupper : D0 ≤ xs.length * h := by
    have hsums := List.sum_le_sum (fun x hxmem => hc_each x hxmem)
    dsimp [D0, splitContentTotal] at hsums ⊢
    simpa using hsums
  have hdecomp := split_weight_sum_decomposition (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1i := s1) xs hp hf hh hdisc hs hx hprim hnorm
  have hVtotal : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) = total ws := by
    have hvsum := orderNormValuation_product_add hp hnorm
    change QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      (xs.map (fun x => QuadraticPowerContent.intVal p
        (qNorm T D (adapted f x)))).sum
    exact hvsum
  have hVgt : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) > 2 * C := by
    have hAB : 0 < (xs.map (splitFirstResidual T D p f s1)).sum +
        (xs.map (splitSecondResidual T D p f s1)).sum := by
      simpa [A0, B0, splitFirstTotal, splitSecondTotal] using hAplusB
    rw [hVtotal]
    have hdecomp' : total ws = 2 * D0 +
        (xs.map (splitFirstResidual T D p f s1)).sum +
          (xs.map (splitSecondResidual T D p f s1)).sum := by
      change (xs.map (splitFactorWeight T D p f)).sum = _
      simpa [D0, splitContentTotal] using hdecomp
    rw [hdecomp']
    rw [hCformula]
    omega
  have hnormProd : orderNorm T D f (orderProduct T D f xs) ≠ 0 :=
    orderProduct_norm_ne_zero hnorm
  have hnormEq : QuadraticPowerContent.intVal p
      (orderNorm T D f (orderProduct T D f xs)) =
      2 * C + QuadraticPowerContent.intVal p
        (qNorm T D (normalizedAmbient p f (orderProduct T D f xs))) := by
    simpa [C, orderNorm] using
      (normalizedAmbient_valuation hp hf hprodNz hnormProd)
  have hexact := norm_excess_forces_exact_defect_general hp hf hprodNz hnormProd hVgt
  have ht_le : orderContentVal p (orderProduct T D f xs) ≤ C :=
    orderContentVal_le_ambientContentVal hp hf hprodNz
  have htexact : orderContentVal p (orderProduct T D f xs) = D0 - h := by
    have hexact' : C - orderContentVal p (orderProduct T D f xs) = h := by
      simpa [C, hh] using hexact
    rw [hCformula] at hexact'
    have ht_le_D : orderContentVal p (orderProduct T D f xs) ≤ D0 := by
      rw [← hCformula]
      exact ht_le
    have heq := (Nat.sub_eq_iff_eq_add' ht_le_D).mp hexact'
    omega
  have hd := split_one_orientation_upper_local (weights := ws) (m := xs.length)
    (h := h) (t := orderContentVal p (orderProduct T D f xs)) (D := D0)
    hm hDupper htexact
  simpa [ws] using hd

theorem split_zero_residual_concrete
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0)
    (hA0 : splitFirstTotal T D p f s1 xs = 0)
    (hB0 : splitSecondTotal T D p f s1 xs = 0) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) ≤
      (xs.length - 1) * h := by
  let ws := xs.map (orderNormValuation T D f p)
  let C := ambientContentVal p f (orderProduct T D f xs)
  let D0 := splitContentTotal p f xs
  have hprodNz : orderProduct T D f xs ≠ ⟨0, 0⟩ :=
    orderProduct_nonzero_of_norms hnorm
  have hprodC := split_product_content_bridge_named (T := T) (D := D)
    (p := p) (f := f) s1 xs hp hf hdisc hs hx hnorm
  have hCformula : C = D0 := by
    have hcf : C = D0 + min (splitFirstTotal T D p f s1 xs)
        (splitSecondTotal T D p f s1 xs) := by
      simpa [C, D0, splitContentTotal, splitFirstTotal,
        splitSecondTotal] using hprodC
    rw [hA0, hB0] at hcf
    simpa using hcf
  have hdef := content_defect_bounds hp hf hprodNz
  rcases hdef with ⟨hdef0, hdefh⟩
  rw [hh] at hdefh
  have hAeach : ∀ x ∈ xs, splitFirstResidual T D p f s1 x = 0 := by
    intro x hxmem
    have hmem : splitFirstResidual T D p f s1 x ∈
        xs.map (splitFirstResidual T D p f s1) := List.mem_map.mpr ⟨x, hxmem, rfl⟩
    have hle := List.le_sum_of_mem hmem
    dsimp [splitFirstTotal] at hA0
    omega
  have hBeach : ∀ x ∈ xs, splitSecondResidual T D p f s1 x = 0 := by
    intro x hxmem
    have hmem : splitSecondResidual T D p f s1 x ∈
        xs.map (splitSecondResidual T D p f s1) := List.mem_map.mpr ⟨x, hxmem, rfl⟩
    have hle := List.le_sum_of_mem hmem
    dsimp [splitSecondTotal] at hB0
    omega
  have hv_each : ∀ x ∈ xs,
      orderNormValuation T D f p x = 2 * splitFactorContent p f x := by
    intro x hxmem
    have hd := split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)
    rw [hAeach x hxmem, hBeach x hxmem] at hd
    simpa [splitFactorWeight] using hd.2
  have hW : ∀ w ∈ ws, w ≤ 2 * h + 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hxmem, rfl⟩
    have hc := (split_factor_bridge_named (T := T) (D := D) (p := p)
      (f := f) (h := h) (s1 := s1) (x := x) hp hf hh hdisc hs
      (hx x hxmem) (hprim x hxmem) (hnorm x hxmem)).1
    rw [hv_each x hxmem]
    omega
  have hdecomp := split_weight_sum_decomposition (T := T) (D := D)
    (p := p) (f := f) (h := h) (s1i := s1) xs hp hf hh hdisc hs hx hprim hnorm
  have hV : total ws = 2 * D0 := by
    have hA0' : (xs.map (splitFirstResidual T D p f s1)).sum = 0 := by
      simpa [splitFirstTotal] using hA0
    have hB0' : (xs.map (splitSecondResidual T D p f s1)).sum = 0 := by
      simpa [splitSecondTotal] using hB0
    change (xs.map (splitFactorWeight T D p f)).sum = 2 * D0
    simpa [D0, splitContentTotal, hA0', hB0'] using hdecomp
  have ht_le : orderContentVal p (orderProduct T D f xs) ≤ C := by
    exact orderContentVal_le_ambientContentVal hp hf hprodNz
  have hC_le : C ≤ orderContentVal p (orderProduct T D f xs) + h := by
    dsimp [C]
    omega
  have hfloor : C = total ws / 2 := by
    rw [hV]
    omega
  have ht_lower : total ws / 2 - h ≤ orderContentVal p (orderProduct T D f xs) := by
    rw [← hfloor]
    omega
  have ht_upper : orderContentVal p (orderProduct T D f xs) ≤ total ws / 2 := by
    rw [← hfloor]
    exact ht_le
  have hd := actualDistance_le_h_of_floor_content ws h
    (orderContentVal p (orderProduct T D f xs)) hW ht_lower ht_upper
  have hmul : h ≤ (xs.length - 1) * h := by
    have hl : 1 ≤ xs.length - 1 := by omega
    have hh' := Nat.mul_le_mul_right h hl
    simpa using hh'
  dsimp [ws] at hd
  exact le_trans hd hmul

theorem concrete_split_upper
    {T D : Int} {p f h : Nat} {s1 : Int} (xs : List QPair)
    (hm : 2 ≤ xs.length)
    (hp : QuadraticPowerContent.IsPrime p) (hf : 1 ≤ f)
    (hh : conductorVal p f = h)
    (hdisc : ¬ (p : Int) ∣ QuadraticPowerContent.disc T D)
    (hs : (p : Int) ∣ s1 ^ 2 - T * s1 + D)
    (hx : ∀ x ∈ xs, x ≠ ⟨0, 0⟩)
    (hprim : ∀ x ∈ xs, locallyPrimitive p x)
    (hnorm : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    actualDistance (xs.map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f xs)) ≤
      (xs.length - 1) * h := by
  by_cases hA : 0 < splitFirstTotal T D p f s1 xs
  · by_cases hB : 0 < splitSecondTotal T D p f s1 xs
    · exact split_both_orientations_upper xs hm hp hf hh hdisc hs hx hprim hnorm hA hB
    · have hB0 : splitSecondTotal T D p f s1 xs = 0 := Nat.eq_zero_of_not_pos hB
      exact split_one_orientation_concrete xs hm hp hf hh hdisc hs hx hprim hnorm
        (Or.inr ⟨hB0, hA⟩)
  · have hA0 : splitFirstTotal T D p f s1 xs = 0 := Nat.eq_zero_of_not_pos hA
    by_cases hB : 0 < splitSecondTotal T D p f s1 xs
    · exact split_one_orientation_concrete xs hm hp hf hh hdisc hs hx hprim hnorm
        (Or.inl ⟨hA0, hB⟩)
    · have hB0 : splitSecondTotal T D p f s1 xs = 0 := Nat.eq_zero_of_not_pos hB
      exact split_zero_residual_concrete xs hm hp hf hh hdisc hs hx hprim hnorm hA0 hB0

/-- Concrete Gaussian split control: a saturated factor at the odd split prime
5 has c=1 and norm valuation 3 in `Z[5 i]`. -/
theorem split_factor_gaussian_control :
    ambientContentVal 5 5 ⟨10, 1⟩ = 1 ∧
      orderNormValuation 0 1 5 5 ⟨10, 1⟩ = 3 := by
  have H := split_factor_bridge (T := 0) (D := 1) (p := 5) (f := 5)
      (h := 1) (s1 := 2) (x := ⟨10, 1⟩)
      QuadraticPowerContent.isPrime_five (by norm_num)
      (by norm_num [conductorVal, QuadraticPowerContent.intVal,
        QuadraticPowerContent.natVal])
      (by norm_num [QuadraticPowerContent.disc]) (by norm_num)
      (by decide) (by norm_num [locallyPrimitive, content])
      (by norm_num [orderNorm, adapted, qNorm])
  norm_num [ambientContentVal, adapted, normalizedAmbient, ambientCoords,
    orderNormValuation, orderNorm, qNorm, locallyPrimitive, content,
    conductorVal, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal,
    QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm] at H ⊢

/-- Concrete split control at p=2 in the imaginary quadratic field of
discriminant -7; the prime 2 is unramified and split here. -/
theorem split_factor_two_control :
    ambientContentVal 2 2 ⟨0, 1⟩ = 1 ∧
      orderNormValuation 1 2 2 2 ⟨0, 1⟩ = 3 := by
  have H := split_factor_bridge (T := 1) (D := 2) (p := 2) (f := 2)
      (h := 1) (s1 := 1) (x := ⟨0, 1⟩)
      QuadraticPowerContent.isPrime_two (by norm_num)
      (by norm_num [conductorVal, QuadraticPowerContent.intVal,
        QuadraticPowerContent.natVal])
      (by norm_num [QuadraticPowerContent.disc]) (by norm_num)
      (by decide) (by norm_num [locallyPrimitive, content])
      (by norm_num [orderNorm, adapted, qNorm])
  norm_num [ambientContentVal, adapted, normalizedAmbient, ambientCoords,
    orderNormValuation, orderNorm, qNorm, locallyPrimitive, content,
    conductorVal, QuadraticPowerContent.intVal, QuadraticPowerContent.natVal,
    QuadraticPowerContent.QPair.norm, QuadraticPowerContent.qNorm] at H ⊢

/-- Concrete two-factor Gaussian product-content control.  This evaluates the
actual order product, not an ambient fold, and checks the proved split bridge. -/
theorem split_product_gaussian_control :
    ambientContentVal 5 5 (orderProduct 0 1 5 [⟨10, 1⟩, ⟨2, 1⟩]) =
      ([⟨10, 1⟩, ⟨2, 1⟩].map (ambientContentVal 5 5)).sum +
        min
          (([⟨10, 1⟩, ⟨2, 1⟩].map (fun x =>
            if (5 : Int) ∣ (ambientCoords (normalizedAmbient 5 5 x)).a +
                2 * (ambientCoords (normalizedAmbient 5 5 x)).b then
              QuadraticPowerContent.intVal 5
                (QuadraticPowerContent.QPair.norm 0 1
                  (ambientCoords (normalizedAmbient 5 5 x)))
            else 0)).sum)
          (([⟨10, 1⟩, ⟨2, 1⟩].map (fun x =>
            if (5 : Int) ∣ (ambientCoords (normalizedAmbient 5 5 x)).a +
                (0 - 2) * (ambientCoords (normalizedAmbient 5 5 x)).b then
              QuadraticPowerContent.intVal 5
                (QuadraticPowerContent.QPair.norm 0 1
                  (ambientCoords (normalizedAmbient 5 5 x)))
            else 0)).sum) := by
  have H := split_product_content_bridge (T := 0) (D := 1) (p := 5) (f := 5)
      (s1 := 2) [⟨10, 1⟩, ⟨2, 1⟩] QuadraticPowerContent.isPrime_five
      (by norm_num) (by norm_num [QuadraticPowerContent.disc]) (by norm_num)
      (by norm_num [QpcMulti.orderNorm, QpcMulti.adapted, QpcMulti.qNorm])
      (by norm_num [orderNorm, adapted, qNorm])
  exact H

end QpcMulti
