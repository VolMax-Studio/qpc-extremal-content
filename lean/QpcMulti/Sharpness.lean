import QpcMulti.SplitUpper
import QpcMulti.ExtremalThreshold
import QpcMulti.QpcMultiSharp

namespace QpcMulti

/-! ## Reference-spectrum transport -/

theorem subsetSums_append_zero_mem_iff (weights : List Nat) (s : Nat) :
    s ∈ subsetSums (weights ++ [0]) ↔ s ∈ subsetSums weights := by
  induction weights generalizing s with
  | nil => simp [subsetSums]
  | cons w ws ih =>
      simp only [List.cons_append, subsetSums, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, hts⟩ | hs)
        · left; exact ⟨t, (ih t).mp ht, hts⟩
        · exact Or.inr ((ih s).mp hs)
      · rintro (⟨t, ht, hts⟩ | hs)
        · left; exact ⟨t, (ih t).mpr ht, hts⟩
        · exact Or.inr ((ih s).mpr hs)

 theorem referenceMem_append_zero_iff (weights : List Nat) (x : Nat) :
    referenceMem (weights ++ [0]) x ↔ referenceMem weights x := by
  rw [referenceSpectrum_mem_iff, referenceSpectrum_mem_iff]
  constructor
  · rintro ⟨s, hs, hbal⟩
    refine ⟨s, (subsetSums_append_zero_mem_iff weights s).mp hs, ?_⟩
    simpa [balancedPart, total] using hbal
  · rintro ⟨s, hs, hbal⟩
    refine ⟨s, (subsetSums_append_zero_mem_iff weights s).mpr hs, ?_⟩
    simpa [balancedPart, total] using hbal

theorem actualDistance_append_zero_eq (weights : List Nat) (x : Nat) :
    actualDistance (weights ++ [0]) x = actualDistance weights x := by
  apply Nat.le_antisymm
  · obtain ⟨y, hy, hdist⟩ := actualDistance_attained weights x
    have hy' : referenceMem (weights ++ [0]) y :=
      (referenceMem_append_zero_iff weights y).mpr hy
    calc
      actualDistance (weights ++ [0]) x ≤ absDiff x y :=
        actualDistance_lower (weights ++ [0]) x hy'
      _ = actualDistance weights x := hdist.symm
  · obtain ⟨y, hy, hdist⟩ := actualDistance_attained (weights ++ [0]) x
    have hy' : referenceMem weights y :=
      (referenceMem_append_zero_iff weights y).mp hy
    calc
      actualDistance weights x ≤ absDiff x y :=
        actualDistance_lower weights x hy'
      _ = actualDistance (weights ++ [0]) x := hdist.symm

private theorem zero_cons_replicate (k : Nat) :
    0 :: List.replicate k 0 = List.replicate k 0 ++ [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      exact congrArg (List.cons 0) ih

theorem actualDistance_append_zeros_eq (weights : List Nat) (k x : Nat) :
    actualDistance (weights ++ List.replicate k 0) x = actualDistance weights x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ]
      rw [zero_cons_replicate, ← List.append_assoc,
        actualDistance_append_zero_eq, ih]

private theorem partition_all_of_input_all {ws : List Nat} {w : Nat}
    (hall : ∀ x ∈ ws, x = w) {l r : List Nat}
    (h : IsPartition ws l r) :
    (∀ x ∈ l, x = w) ∧ (∀ x ∈ r, x = w) := by
  induction h with
  | nil => simp
  | @left w0 ws l r h ih =>
      have hw0 : w0 = w := hall w0 (by simp)
      have hallTail : ∀ x ∈ ws, x = w := by
        intro x hx; exact hall x (by simp [hx])
      have ih' := ih hallTail
      constructor
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw0
        · exact ih'.1 x hx
      · exact ih'.2
  | @right w0 ws l r h ih =>
      have hw0 : w0 = w := hall w0 (by simp)
      have hallTail : ∀ x ∈ ws, x = w := by
        intro x hx; exact hall x (by simp [hx])
      have ih' := ih hallTail
      constructor
      · exact ih'.1
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw0
        · exact ih'.2 x hx

private theorem list_eq_replicate_of_forall_eq {xs : List Nat} {w : Nat}
    (h : ∀ x ∈ xs, x = w) : xs = List.replicate xs.length w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : x = w := h x (by simp)
      have hxs : ∀ y ∈ xs, y = w := by
        intro y hy; exact h y (by simp [hy])
      rw [hx, ih hxs]
      simpa [List.replicate_succ]

private theorem replicate_partition {m j w : Nat} (hjm : j ≤ m) :
    IsPartition (List.replicate m w) (List.replicate j w)
      (List.replicate (m - j) w) := by
  induction m generalizing j with
  | zero =>
      have : j = 0 := by omega
      subst j
      exact IsPartition.nil
  | succ m ih =>
      by_cases hj : j = 0
      · subst j
        have hi := ih (j := 0) (by omega)
        simpa [List.replicate_succ] using IsPartition.right hi
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
          exact ⟨j - 1, by omega⟩
        have hi := ih (j := j') (by omega)
        simpa [List.replicate_succ, Nat.succ_sub_succ_eq_sub] using IsPartition.left hi

theorem isPartition_length_conservation {ws l r : List Nat} (h : IsPartition ws l r) :
    l.length + r.length = ws.length := by
  induction h with
  | nil => simp
  | left h ih =>
      have hi := congrArg (fun n => n + 1) ih
      simp only [List.length_cons] at hi ⊢
      omega
  | right h ih =>
      have hi := congrArg (fun n => n + 1) ih
      simp only [List.length_cons] at hi ⊢
      omega

theorem referenceMem_replicate_iff (m w x : Nat) :
    referenceMem (List.replicate m w) x ↔
      ∃ j, j ≤ m / 2 ∧ x = j * w := by
  constructor
  · intro hx
    rcases referenceMem_iff_partition_min.mp hx with ⟨l, r, hp, hmin⟩
    have hall := partition_all_of_input_all (w := w) (by simp) hp
    have hlrep := list_eq_replicate_of_forall_eq hall.1
    have hrrep := list_eq_replicate_of_forall_eq hall.2
    have hlen := isPartition_length_conservation hp
    have hlsum : l.sum = l.length * w := by rw [hlrep]; simp
    have hrsum : r.sum = r.length * w := by rw [hrrep]; simp
    by_cases hw : w = 0
    · subst w
      simp [hlsum, hrsum] at hmin
      exact ⟨0, by omega, by omega⟩
    · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
      have hlen' : l.length + r.length = m := by simpa using hlen
      by_cases hlr : l.sum ≤ r.sum
      · have hcountMul : l.length * w ≤ r.length * w := by
          simpa [hlsum, hrsum] using hlr
        have hcount : l.length ≤ r.length :=
          Nat.le_of_mul_le_mul_right hcountMul hwpos
        have hbound : l.length ≤ m / 2 := by omega
        refine ⟨l.length, hbound, ?_⟩
        rw [Nat.min_eq_left hlr, hlsum] at hmin
        exact hmin.symm
      · have hrl : r.sum ≤ l.sum := by omega
        have hcountMul : r.length * w ≤ l.length * w := by
          simpa [hlsum, hrsum] using hrl
        have hcount : r.length ≤ l.length :=
          Nat.le_of_mul_le_mul_right hcountMul hwpos
        have hbound : r.length ≤ m / 2 := by omega
        refine ⟨r.length, hbound, ?_⟩
        rw [Nat.min_eq_right hrl, hrsum] at hmin
        exact hmin.symm
  · rintro ⟨j, hj, rfl⟩
    have hjm : j ≤ m := by omega
    have hp := replicate_partition hjm (w := w)
    apply referenceMem_iff_partition_min.mpr
    refine ⟨List.replicate j w, List.replicate (m - j) w, hp, ?_⟩
    simp [List.sum_replicate, balancedPart]
    omega

theorem actualDistance_replicate_zero_iff (m w x : Nat) :
    actualDistance (List.replicate m w) x = 0 ↔
      ∃ j, j ≤ m / 2 ∧ x = j * w := by
  rw [actualDistance_zero_iff, referenceMem_replicate_iff]

theorem actualDistance_replicate_at_reference (m w j : Nat) (hj : j ≤ m / 2) :
    actualDistance (List.replicate m w) (j * w) = 0 := by
  exact (actualDistance_replicate_zero_iff m w (j * w)).mpr ⟨j, hj, rfl⟩

/-! ## Order units and zero-weight padding -/

def orderUnit : QPair := ⟨1, 0⟩

theorem orderMul_orderUnit (T D : Int) (f : Nat) (x : QPair) :
    orderMul T D f x orderUnit = x := by
  simp [orderMul, orderUnit]

theorem orderMul_orderUnit_left (T D : Int) (f : Nat) (x : QPair) :
    orderMul T D f orderUnit x = x := by
  simp [orderMul, orderUnit]

theorem orderUnit_norm (T D : Int) (f : Nat) : orderNorm T D f orderUnit = 1 := by
  simp [orderNorm, adapted, orderUnit, qNorm]

theorem orderUnit_nonzero : orderUnit ≠ ⟨0, 0⟩ := by decide

theorem orderUnit_globallyPrimitive : globallyPrimitive orderUnit := by
  simp [globallyPrimitive, content, orderUnit]

theorem orderUnit_locallyPrimitive (p : Nat) (hp : 2 ≤ p) : locallyPrimitive p orderUnit := by
  intro h
  have hd : p ∣ 1 := by exact_mod_cast h
  have heq : p = 1 := Nat.dvd_one.mp hd
  omega

theorem orderUnit_normValuation (T D : Int) (f p : Nat) (hp : 2 ≤ p) :
    orderNormValuation T D f p orderUnit = 0 := by
  unfold orderNormValuation
  rw [show qNorm T D (adapted f orderUnit) = 1 by simp [adapted, orderUnit, qNorm]]
  exact (QuadraticPowerContent.intVal_eq_zero_iff hp (by decide)).mpr (by
    intro h
    have hd : p ∣ 1 := by exact_mod_cast h
    have heq : p = 1 := Nat.dvd_one.mp hd
    omega)

theorem orderProduct_append (T D : Int) (f : Nat) (xs ys : List QPair) :
    orderProduct T D f (xs ++ ys) =
      orderMul T D f (orderProduct T D f xs) (orderProduct T D f ys) := by
  induction xs with
  | nil =>
      change orderProduct T D f ys = orderMul T D f orderUnit (orderProduct T D f ys)
      rw [orderMul_orderUnit_left]
  | cons x xs ih =>
      simp only [List.cons_append, orderProduct]
      rw [ih, orderMul_assoc]

theorem orderProduct_replicate_units (T D : Int) (f k : Nat) :
    orderProduct T D f (List.replicate k orderUnit) = orderUnit := by
  induction k with
  | zero => simp [orderProduct, orderUnit]
  | succ k ih =>
      rw [List.replicate_succ, orderProduct, ih, orderMul_orderUnit_left]

theorem orderProduct_append_units (T D : Int) (f : Nat) (xs : List QPair) (k : Nat) :
    orderProduct T D f (xs ++ List.replicate k orderUnit) =
      orderProduct T D f xs := by
  rw [orderProduct_append, orderProduct_replicate_units, orderMul_orderUnit]

theorem orderNormValuation_append_units
    {T D : Int} {f p : Nat} (hp : QuadraticPowerContent.IsPrime p)
    (xs : List QPair) (k : Nat)
    (hxs : ∀ x ∈ xs, orderNorm T D f x ≠ 0) :
    (xs ++ List.replicate k orderUnit).map (orderNormValuation T D f p) =
      xs.map (orderNormValuation T D f p) ++ List.replicate k 0 := by
  rw [List.map_append]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.map_cons, orderUnit_normValuation T D f p hp.two_le, ih]
      exact (List.replicate_succ (a := 0) (n := k)).symm

/-! ## Split homogeneous family: the exact theorem is conditional on the missing lift.
The condition is deliberately explicit; S0.6 contains no root-lifting theorem. -/

def homogeneousFactors (m f : Nat) (r : Int) : List QPair :=
  List.replicate m (homogeneousWitness f r)

def rootValuation (T D : Int) (p : Nat) (r : Int) : Nat :=
  QuadraticPowerContent.intVal p (r ^ 2 + T * r + D)

structure SimpleRootLiftData (T D : Int) (p : Nat) (m f h : Nat) where
  r : Int
  u : Nat
  u_lower : max 1 (2 * (m - 2) * h) ≤ u
  root_nonzero : r ^ 2 + T * r + D ≠ 0
  root_valuation : rootValuation T D p r = u

theorem homogeneousFactor_coordinates (f : Nat) (r : Int) :
    homogeneousWitness f r = ⟨(f : Int) * r, 1⟩ := rfl

theorem homogeneousFactor_ambient (f : Nat) (r : Int) :
    adapted f (homogeneousWitness f r) = ⟨(f : Int) * r, (f : Int)⟩ :=
  homogeneous_witness_ambient f r

theorem inert_two_base_attains (h : Nat) (hh : 1 ≤ h) :
    let f := 2^h
    let a : QPair := ⟨0,1⟩
    let xs := [a,a]
    orderNormValuation 1 1 f 2 a = 2*h ∧
    orderContentVal 2 (orderProduct 1 1 f xs) = h ∧
    actualDistance (xs.map (orderNormValuation 1 1 f 2))
      (orderContentVal 2 (orderProduct 1 1 f xs)) = h := by
  dsimp
  have hs := QuadraticPowerContent.C1_sharpness_inert_two h hh
  dsimp at hs
  rcases hs with ⟨hmax, hprim, hA, hval, ht, hmin⟩
  have hpow : ((2 : Int)^h)^2 = (2 : Int)^(2*h) := by
    rw [← Int.pow_mul]
    ring
  have hv : orderNormValuation 1 1 (2^h) 2 (⟨0,1⟩ : QPair) = 2*h := by
    simpa [orderNormValuation, orderNorm, adapted, qNorm,
      QuadraticPowerContent.qNorm, QuadraticPowerContent.adaptedNorm,
      QuadraticPowerContent.gaussianPow, QuadraticPowerContent.QPair.mul,
      QuadraticPowerContent.QPair.one, QuadraticPowerContent.compX,
      QuadraticPowerContent.compY, hpow] using hval
  have hc : orderContentVal 2 (orderProduct 1 1 (2^h) [⟨0,1⟩,⟨0,1⟩]) = h := by
    change QuadraticPowerContent.natVal 2 (Int.gcd
      (orderProduct 1 1 (2^h) [⟨0,1⟩,⟨0,1⟩]).a
      (orderProduct 1 1 (2^h) [⟨0,1⟩,⟨0,1⟩]).b) = _
    simpa [orderProduct, orderMul, orderContentVal, QuadraticPowerContent.adaptedX,
      QuadraticPowerContent.adaptedY, QuadraticPowerContent.compX,
      QuadraticPowerContent.compY, hpow] using ht
  have hd : actualDistance [2*h,2*h] h = h := by
    have hne : h ≠ 0 := by omega
    have hle : h ≤ 2*h := by omega
    have href : referenceSpectrum [2*h,2*h] = [0,2*h] := by
      simp [referenceSpectrum, subsetSums, balancedPart, total, dedupNat, sortNat, insertNat, hne]
    change (distanceToList h (referenceSpectrum [2*h,2*h])).getD 0 = h
    rw [href]
    simp [distanceToList, distanceToList?, absDiff, hle, hne]
    omega
  exact ⟨hv, hc, by simpa [hv, hc] using hd⟩

theorem inert_two_unrestricted_sharpness (m h : Nat) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive 2 x) ∧
      (∀ x ∈ xs, orderNorm 1 1 (2^h) x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation 1 1 (2^h) 2))
        (orderContentVal 2 (orderProduct 1 1 (2^h) xs)) = h := by
  let a : QPair := ⟨0,1⟩
  let xs : List QPair := [a,a] ++ List.replicate (m - 2) orderUnit
  have hbase := inert_two_base_attains h hh
  have hnorma : orderNorm 1 1 (2^h) a ≠ 0 := by simp [a, orderNorm, adapted, qNorm]
  have hva : orderNormValuation 1 1 (2^h) 2 a = 2*h := hbase.1
  have hvals : xs.map (orderNormValuation 1 1 (2^h) 2) =
      [2*h,2*h] ++ List.replicate (m - 2) 0 := by
    rw [show xs = [a,a] ++ List.replicate (m - 2) orderUnit by rfl,
      List.map_append]
    simp only [List.map_cons, List.map_nil]
    have hu := orderNormValuation_append_units (T := 1) (D := 1)
      (f := 2^h) (p := 2) QuadraticPowerContent.isPrime_two [a,a]
      (m - 2) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact hnorma)
    simpa [a, hva] using hu
  have hprod : orderProduct 1 1 (2^h) xs = orderProduct 1 1 (2^h) [a,a] := by
    exact orderProduct_append_units 1 1 (2^h) [a,a] (m - 2)
  refine ⟨xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [xs]
    omega
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | ⟨_, hxu⟩
    · subst x; decide
    · subst x; decide
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | ⟨_, hxu⟩
    · subst x; simp [a, globallyPrimitive, content]
    · subst x; exact orderUnit_globallyPrimitive
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | ⟨_, hxu⟩
    · subst x; simp [a, locallyPrimitive, content]
    · subst x; exact orderUnit_locallyPrimitive 2 (by omega)
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | ⟨_, hxu⟩
    · subst x; exact hnorma
    · subst x; simp [orderUnit_norm]
  · rw [hprod, hbase.2.1, hvals, actualDistance_append_zeros_eq]
    simpa [hbase.1, hbase.2.1] using hbase.2.2


theorem referenceMem_ramified_pair (h : Nat) (hh : 1 ≤ h) (x : Nat) :
    referenceMem [2*h+1,2*h] x ↔ x = 0 ∨ x = 2*h := by
  rw [referenceMem_iff_partition_min]
  constructor
  · rintro ⟨l,r,hp,hmin⟩
    cases hp <;> cases ‹IsPartition _ _ _›
    all_goals cases ‹IsPartition [] _ _› <;> simp_all [List.sum_cons] <;> omega
  · intro hx
    rcases hx with rfl | rfl
    · refine ⟨[], [2*h+1,2*h], ?_, ?_⟩
      · exact IsPartition.right (IsPartition.right IsPartition.nil)
      · simp
    · refine ⟨[2*h], [2*h+1], ?_, ?_⟩
      · exact IsPartition.right (IsPartition.left IsPartition.nil)
      · simp


theorem ramified_two_base_attains (h : Nat) (hh : 1 ≤ h) :
    let f := 2^h
    let a : QPair := ⟨0,1⟩
    let b : QPair := ⟨(2:Int)^h,1⟩
    let xs := [a,b]
    orderNormValuation 0 2 f 2 a = 2*h+1 ∧
    orderNormValuation 0 2 f 2 b = 2*h ∧
    orderContentVal 2 (orderProduct 0 2 f xs) = h ∧
    actualDistance (xs.map (orderNormValuation 0 2 f 2))
      (orderContentVal 2 (orderProduct 0 2 f xs)) = h := by
  dsimp
  have hs := QuadraticPowerContent.C1_sharpness_ramified_all_primes 2 h
    QuadraticPowerContent.isPrime_two hh
  dsimp at hs
  have hpow : (2 : Int) * ((2 : Int)^h)^2 = (2 : Int)^(2*h) * 2 := by
    rw [← Int.pow_mul]
    ring
  rcases hs with ⟨hmax, hprimA, hprimB, hvalA, hvalB, hmin, ht, hdist⟩
  have hvA : orderNormValuation 0 2 (2^h) 2 ⟨0,1⟩ = 2*h+1 := by
    simpa [orderNormValuation, orderNorm, adapted, qNorm,
      QuadraticPowerContent.qNorm, QuadraticPowerContent.adaptedNorm, hpow] using hvalA
  have hvB : orderNormValuation 0 2 (2^h) 2 ⟨(2:Int)^h,1⟩ = 2*h := by
    simpa [orderNormValuation, orderNorm, adapted, qNorm,
      QuadraticPowerContent.qNorm, QuadraticPowerContent.adaptedNorm, hpow] using hvalB
  have hc : orderContentVal 2 (orderProduct 0 2 (2^h)
      [⟨0,1⟩,⟨(2:Int)^h,1⟩]) = h := by
    change QuadraticPowerContent.natVal 2 (Int.gcd
      (orderProduct 0 2 (2^h) [⟨0,1⟩,⟨(2:Int)^h,1⟩]).a
      (orderProduct 0 2 (2^h) [⟨0,1⟩,⟨(2:Int)^h,1⟩]).b) = _
    simpa [orderProduct, orderMul, orderContentVal, QuadraticPowerContent.adaptedX,
      QuadraticPowerContent.adaptedY, QuadraticPowerContent.compX,
      QuadraticPowerContent.compY, hpow] using ht
  have hd : actualDistance [2*h+1,2*h] h = h := by
    have hne : h ≠ 0 := by omega
    have hmem0 := (referenceMem_ramified_pair h hh 0).mpr (Or.inl rfl)
    have hmem2 := (referenceMem_ramified_pair h hh (2*h)).mpr (Or.inr rfl)
    have hup : actualDistance [2*h+1,2*h] h ≤ h := by
      calc
        actualDistance [2*h+1,2*h] h ≤ absDiff h 0 := actualDistance_lower _ _ hmem0
        _ = h := by simp [absDiff, hne]
    obtain ⟨y, hy, heq⟩ := actualDistance_attained [2*h+1,2*h] h
    have hy' := (referenceMem_ramified_pair h hh y).mp hy
    rw [heq]
    have hle2 : h ≤ 2*h := by omega
    rcases hy' with rfl | rfl <;> simp [absDiff, hne, hle2] <;> omega
  exact ⟨hvA, hvB, hc, by simpa [hvA, hvB, hc] using hd⟩

theorem ramified_two_unrestricted_sharpness (m h : Nat) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ xs : List QPair,
      xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      (∀ x ∈ xs, locallyPrimitive 2 x) ∧
      (∀ x ∈ xs, orderNorm 0 2 (2^h) x ≠ 0) ∧
      actualDistance (xs.map (orderNormValuation 0 2 (2^h) 2))
        (orderContentVal 2 (orderProduct 0 2 (2^h) xs)) = h := by
  let a : QPair := ⟨0,1⟩
  let b : QPair := ⟨(2:Int)^h,1⟩
  let xs : List QPair := [a,b] ++ List.replicate (m - 2) orderUnit
  have hbase := ramified_two_base_attains h hh
  have hnorma : orderNorm 0 2 (2^h) a ≠ 0 := by simp [a, orderNorm, adapted, qNorm]
  have hnormb : orderNorm 0 2 (2^h) b ≠ 0 := by
    simp [b, orderNorm, adapted, qNorm]
    positivity
  have hvals : xs.map (orderNormValuation 0 2 (2^h) 2) =
      [2*h+1,2*h] ++ List.replicate (m - 2) 0 := by
    rw [show xs = [a,b] ++ List.replicate (m - 2) orderUnit by rfl,
      List.map_append]
    have hu := orderNormValuation_append_units (T := 0) (D := 2)
      (f := 2^h) (p := 2) QuadraticPowerContent.isPrime_two [a,b] (m - 2)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    simpa [a, b, hbase.1, hbase.2.1] using hu
  have hprod : orderProduct 0 2 (2^h) xs = orderProduct 0 2 (2^h) [a,b] := by
    exact orderProduct_append_units 0 2 (2^h) [a,b] (m - 2)
  refine ⟨xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [xs]; omega
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | hxb | ⟨_, hxu⟩
    · subst x; simp [a]
    · subst x; simp [b]
    · subst x; decide
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | hxb | ⟨_, hxu⟩
    · subst x; simp [a, globallyPrimitive, content]
    · subst x; simp [b, globallyPrimitive, content]
    · subst x; exact orderUnit_globallyPrimitive
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | hxb | ⟨_, hxu⟩
    · subst x; norm_num [a, locallyPrimitive, content]
    · subst x; norm_num [b, locallyPrimitive, content]
    · subst x; exact orderUnit_locallyPrimitive 2 (by omega)
  · intro x hx
    rcases (by simpa [xs] using hx) with hxa | hxb | ⟨_, hxu⟩
    · subst x; exact hnorma
    · subst x; exact hnormb
    · subst x; simp [orderUnit_norm]
  · rw [hprod, hbase.2.2.1, hvals, actualDistance_append_zeros_eq]
    simpa [hbase.1, hbase.2.1, hbase.2.2.1] using hbase.2.2.2


def split_gaussian_simple_root_data (h : Nat) (hh : 1 ≤ h) :
    SimpleRootLiftData 0 1 5 2 (5^h) h := by
  refine ⟨2, 1, ?_, ?_, ?_⟩
  · simp [homogeneousThreshold]
  · norm_num
  · norm_num [rootValuation, QuadraticPowerContent.intVal,
      QuadraticPowerContent.natVal]

theorem split_gaussian_two_attains (h : Nat) (hh : 1 ≤ h) :
    let f := 5^h
    let a : QPair := homogeneousWitness f 2
    let xs := [a,a]
    orderNormValuation 0 1 f 5 a = 2*h+1 ∧
    orderContentVal 5 (orderProduct 0 1 f xs) = h ∧
    actualDistance (xs.map (orderNormValuation 0 1 f 5))
      (orderContentVal 5 (orderProduct 0 1 f xs)) = h := by
  dsimp
  have hs := QuadraticPowerContent.C1_sharpness_split_five_family h 1 hh (by omega)
  dsimp at hs
  rcases hs with ⟨hprim, hA, hval, ht, hmin⟩
  have hpow : ((5 : Int)^h)^2 = (5 : Int)^(2*h) := by
    rw [← Int.pow_mul]
    ring
  have hv : orderNormValuation 0 1 (5^h) 5 (homogeneousWitness (5^h) 2) = 2*h+1 := by
    simpa [homogeneousWitness, orderNormValuation, orderNorm, adapted, qNorm,
      QuadraticPowerContent.qNorm, QuadraticPowerContent.adaptedNorm,
      QuadraticPowerContent.gaussianPow, QuadraticPowerContent.QPair.mul,
      QuadraticPowerContent.QPair.one, QuadraticPowerContent.compX,
      QuadraticPowerContent.compY, hpow] using hval
  have hc : orderContentVal 5 (orderProduct 0 1 (5^h)
      [homogeneousWitness (5^h) 2, homogeneousWitness (5^h) 2]) = h := by
    change QuadraticPowerContent.natVal 5 (Int.gcd
      (orderProduct 0 1 (5^h) [homogeneousWitness (5^h) 2, homogeneousWitness (5^h) 2]).a
      (orderProduct 0 1 (5^h) [homogeneousWitness (5^h) 2, homogeneousWitness (5^h) 2]).b) = _
    simpa [homogeneousWitness, orderProduct, orderMul, orderContentVal,
      QuadraticPowerContent.adaptedX, QuadraticPowerContent.adaptedY,
      QuadraticPowerContent.compX, QuadraticPowerContent.compY,
      QuadraticPowerContent.gaussianPow, QuadraticPowerContent.QPair.mul,
      QuadraticPowerContent.QPair.one, hpow] using ht
  have hd : actualDistance [2*h+1,2*h+1] h = h := by
    have hne : h ≠ 0 := by omega
    have hle : h ≤ 2*h+1 := by omega
    have href : referenceSpectrum [2*h+1,2*h+1] = [0,2*h+1] := by
      simp [referenceSpectrum, subsetSums, balancedPart, total, dedupNat, sortNat, insertNat, hne, hle]
    change (distanceToList h (referenceSpectrum [2*h+1,2*h+1])).getD 0 = h
    rw [href]
    simp [distanceToList, distanceToList?, absDiff, hne, hle]
    omega
  exact ⟨hv, hc, by simpa [hv, hc] using hd⟩

theorem split_gaussian_two_witness_properties (h : Nat) (hh : 1 ≤ h) :
    let a : QPair := homogeneousWitness (5^h) 2
    a ≠ ⟨0,0⟩ ∧ globallyPrimitive a ∧ locallyPrimitive 5 a ∧
      orderNorm 0 1 (5^h) a ≠ 0 := by
  dsimp [homogeneousWitness]
  have hpow : (5 : Int)^h ≠ 0 := by norm_num
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp [globallyPrimitive, content]
  · simp [locallyPrimitive, content]
  · simp [orderNorm, adapted, qNorm]
    positivity


theorem homogeneous_distance_arithmetic (m h u : Nat) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hu : 2 * (m - 2) * h ≤ u) :
    actualDistance (List.replicate m (2*h+u)) ((m-1)*h) = (m-1)*h := by
  have hm1 : 1 ≤ m - 1 := by omega
  have htpos : 0 < (m-1)*h := Nat.mul_pos (by omega) (by omega)
  have hmrel : m - 1 = (m - 2) + 1 := by omega
  have hident : 2 * ((m-1)*h) = 2*h + 2*(m-2)*h := by
    rw [hmrel]
    ring
  have hw2 : 2 * ((m-1)*h) ≤ 2*h+u := by
    rw [hident]
    exact Nat.add_le_add_left hu _
  have hmem0 : referenceMem (List.replicate m (2*h+u)) 0 := by
    apply (referenceMem_replicate_iff m (2*h+u) 0).mpr
    exact ⟨0, by omega, by simp⟩
  have hup : actualDistance (List.replicate m (2*h+u)) ((m-1)*h) ≤ (m-1)*h := by
    calc
      _ ≤ absDiff ((m-1)*h) 0 := actualDistance_lower _ _ hmem0
      _ = (m-1)*h := by simp [absDiff]
  obtain ⟨y, hy, heq⟩ := actualDistance_attained (List.replicate m (2*h+u)) ((m-1)*h)
  rcases (referenceMem_replicate_iff m (2*h+u) y).mp hy with ⟨j, hj, rfl⟩
  rw [heq]
  by_cases hj0 : j = 0
  · subst j; simp [absDiff]
  · have hj1 : 1 ≤ j := by omega
    have hmul : 2*h+u ≤ j * (2*h+u) := Nat.le_mul_of_pos_left _ hj1
    have hwy : 2 * ((m-1)*h) ≤ j * (2*h+u) := by omega
    have habs : absDiff ((m-1)*h) (j * (2*h+u)) =
        j * (2*h+u) - (m-1)*h := by
      unfold absDiff
      simp [Nat.not_le_of_gt (by omega : (m-1)*h < j*(2*h+u)),
        Nat.le_of_lt (by omega : (m-1)*h < j*(2*h+u))]
    rw [habs]
    omega

/-- Conditional homogeneous-family bridge.  The two equalities are the concrete
    valuation/content bridges still missing for a general split order; the
    conclusion is the actual distance calculation, not an assumed distance. -/
theorem homogeneous_family_distance_conditional
    {T D : Int} {p f h m u : Nat} (r : Int)
    (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hu : 2 * (m - 2) * h ≤ u)
    (hweights : (homogeneousFactors m f r).map (orderNormValuation T D f p) =
      List.replicate m (2*h+u))
    (hcontent : orderContentVal p (orderProduct T D f (homogeneousFactors m f r)) =
      (m-1)*h) :
    actualDistance ((homogeneousFactors m f r).map (orderNormValuation T D f p))
      (orderContentVal p (orderProduct T D f (homogeneousFactors m f r))) = (m-1)*h := by
  rw [hweights, hcontent]
  exact homogeneous_distance_arithmetic m h u hm hh hu

/-- At `h = 0`, units give a genuine unrestricted attaining family. -/
theorem units_boundary_attainment (m : Nat) (hm : 2 ≤ m)
    {T D p f : Nat} (hp : 2 ≤ p) :
    let xs : List QPair := List.replicate m orderUnit
    xs.length = m ∧
      (∀ x ∈ xs, x ≠ ⟨0,0⟩) ∧
      (∀ x ∈ xs, globallyPrimitive x) ∧
      actualDistance (xs.map (orderNormValuation (T : Int) (D : Int) f p))
        (orderContentVal p (orderProduct (T : Int) (D : Int) f xs)) = 0 := by
  dsimp
  have hprod : orderProduct (T : Int) (D : Int) f (List.replicate m orderUnit) = orderUnit :=
    orderProduct_replicate_units (T : Int) (D : Int) f m
  have hvals : (List.replicate m orderUnit).map
      (orderNormValuation (T : Int) (D : Int) f p) = List.replicate m 0 := by
    simp [orderUnit_normValuation (T : Int) (D : Int) f p hp]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x = orderUnit := (List.mem_replicate.mp hx).2
    subst x
    exact orderUnit_nonzero
  · intro x hx
    have hx' : x = orderUnit := (List.mem_replicate.mp hx).2
    subst x
    exact orderUnit_globallyPrimitive
  · rw [hprod, hvals]
    have hc : orderContentVal p orderUnit = 0 := by
      simp [orderContentVal, orderUnit, content, QuadraticPowerContent.natVal_one]
    rw [hc]
    exact (actualDistance_replicate_zero_iff m 0 0).mpr ⟨0, by omega, by simp⟩

end QpcMulti
