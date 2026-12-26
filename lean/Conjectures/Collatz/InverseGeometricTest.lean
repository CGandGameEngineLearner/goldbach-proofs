import Mathlib

namespace GeometricProof
open Finset Filter
noncomputable section

private def g (z : ℕ) : ℝ :=
  let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))
  (7 - (A.sum (fun b => (b : ℝ)))) / 2
private def P (t : ℝ) (f : ℕ → ℝ) (z : ℕ) : ℝ :=
  3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then
    t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0)
private def H (t : ℝ) (k z : ℕ) := ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z
private def a (t : ℝ) (z : ℕ) := 1 + (1-t) * g z

private def B (f : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C
private def row (t : ℝ) (z u : ℕ) := P t (fun i => if i = u then 1 else 0) z

private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def V (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
private def F (n k z : ℕ) := ((Finset.Icc 1 (2^n * z)).filter (fun x =>
  V n x = z ∧ ((Finset.range n).filter (fun j => V j x % 2 = 1)).card = k)).card

private def R (t : ℝ) (k z : ℕ) :=
  (1-t)^(k+1) * (2 * (3:ℝ)^(k-1)) * ∑' j : ℕ, (F (j+k) k z : ℝ) * t^j
private def Hard : Prop :=
  ∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 →
    let x : ℝ := (k : ℝ) / (n : ℝ)
    |((2 * 3 ^ (k-1) * F n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - g z * x| ≤ C * x ^ 2


-- The upper endpoint in F merely makes each fibre a finite set.
private def oddCnt (n x : ℕ) := ((range n).filter (fun i => V i x % 2 = 1)).card
private def fibreAt (n k z : ℕ) :=
  (Icc 1 (2^n*z)).filter (fun x => V n x = z ∧ oddCnt n x = k)

private theorem fibreStep (n x : ℕ) : V (n+1) x = T (V n x) := rfl

private theorem fibreBound (n x : ℕ) : x ≤ 2^n * V n x := by
  induction n with
  | zero => change x ≤ 2^0 * x; simp
  | succ n ih =>
    have grow : V n x ≤ 2 * T (V n x) := by unfold T; split <;> omega
    rw [fibreStep, pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ grow)

private theorem fibreMem (n k z x : ℕ) :
    x ∈ fibreAt n k z ↔ 0 < x ∧ V n x = z ∧ oddCnt n x = k := by
  unfold fibreAt
  rw [mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨p,e,w⟩
    exact ⟨⟨p, e ▸ fibreBound n x⟩,e,w⟩

private theorem fibreOdds (n x : ℕ) :
    oddCnt (n+1) x = oddCnt n x + if V n x % 2 = 1 then 1 else 0 := by
  unfold oddCnt
  rw [range_add_one,filter_insert]
  split <;> simp [mem_filter]

-- The even predecessor is always available. An odd predecessor exists exactly
-- in the class 2 modulo 3, and consumes one of the remaining odd steps.
private theorem fibreRec (n k z : ℕ) :
    F (n+1) (k+1) z =
      F n (k+1) (2*z) + if z % 3 = 2 then F n k ((2*z-1)/3) else 0 := by
  let A := fibreAt n (k+1) (2*z)
  let D := if z % 3 = 2 then fibreAt n k ((2*z-1)/3) else ∅
  have uni : fibreAt (n+1) (k+1) z = A ∪ D := by
    ext x
    unfold A D
    rw [fibreMem, mem_union, fibreMem, fibreStep, fibreOdds]
    unfold T
    split_ifs <;> simp only [fibreMem, notMem_empty, or_false] <;> omega
  have dis : Disjoint A D := by
    refine disjoint_left.mpr ?_
    intro x hA hD
    unfold D at hD
    split at hD
    · exact Nat.succ_ne_self k ((fibreMem _ _ _ _ |>.mp hA).2.2.symm.trans
        (fibreMem _ _ _ _ |>.mp hD).2.2)
    · exact notMem_empty _ hD
  change (fibreAt (n+1) (k+1) z).card = _
  rw [uni,card_union_of_disjoint dis]
  unfold D
  split
  · rfl
  · rfl

private theorem fRec (n k z : ℕ) (_hz : 0 < z) :
    F (n+1) (k+1) z = F n (k+1) (2*z) + if z % 3 = 2 then F n k ((2*z-1)/3) else 0 :=
  fibreRec n k z

private theorem fibreInit (k z : ℕ) :
    F 0 k z = if 0 < z ∧ k = 0 then 1 else 0 := by
  have e : fibreAt 0 k z = if 0 < z ∧ k = 0 then {z} else ∅ := by
    ext x
    rw [fibreMem]
    change 0 < x ∧ x = z ∧ oddCnt 0 x = k ↔ _
    split <;> simp [oddCnt] <;> omega
  change (fibreAt 0 k z).card = _
  rw [e]
  split <;> simp

private theorem fibreEven (n z : ℕ) : F (n+1) 0 z = F n 0 (2*z) := by
  have e : fibreAt (n+1) 0 z = fibreAt n 0 (2*z) := by
    ext x
    rw [fibreMem, fibreMem, fibreStep, fibreOdds]
    unfold T
    constructor
    · rintro ⟨hx, ht, hw⟩
      split_ifs at ht hw <;> exact ⟨hx, by omega, by omega⟩
    · rintro ⟨hx, ht, hw⟩
      rw [ht, hw, ite_eq_left (by omega), ite_eq_right (by omega)]
      exact ⟨hx, by omega, rfl⟩
  exact congrArg Finset.card e

private theorem fZero (n z : ℕ) (hz : 0 < z) : F n 0 z = 1 := by
  induction n generalizing z with
  | zero => simp [fibreInit, hz]
  | succ n ih => rw [fibreEven, ih _ (by omega)]

private theorem fMult (n k z : ℕ) (hk : 0 < k) (hz : z % 3 = 0) : F n k z = 0 := by
  induction n generalizing z with
  | zero => rw [fibreInit, ite_eq_right (by omega)]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [fibreRec, ite_eq_right (by omega), add_zero, ih _ (by omega)]

private theorem fLe (n k z : ℕ) : F n k z ≤ Nat.choose n k := by
  induction n generalizing k z with
  | zero =>
    rw [fibreInit]
    split
    · rename_i h
      simp [h.2]
    · exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => rw [fibreEven]; exact (ih 0 _).trans (by simp)
    | succ k =>
      rw [fibreRec, Nat.choose_succ_succ, Nat.add_comm (Nat.choose n k)]
      exact Nat.add_le_add (ih _ _) (by split; exact ih _ _; exact Nat.zero_le _)


private theorem gLe : ∃ G : ℝ, 0 < G ∧ ∀ z, |g z| ≤ G := by
  have hn : 0 ≤ ∑ z ∈ range 9, |g z| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ z ∈ range 9, |g z|, by positivity, ?_⟩
  intro z
  have eq : g z = g (z % 9) := by simp only [g, Nat.mul_mod_mod]
  rw [eq]
  exact (single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 9)))).trans (le_add_of_nonneg_left zero_le_one)

private theorem chooseMajor (t : ℝ) (ht : 0 < t) (_ht' : t < 1) (k z j : ℕ) :
    0 ≤ (F (j+k) k z : ℝ) * t^j ∧
    (F (j+k) k z : ℝ) * t^j ≤ (Nat.choose (j+k) k : ℝ) * t^j := by
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast fLe _ _ _) (by positivity)⟩

private theorem rSumm (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k z : ℕ) :
    Summable (fun j : ℕ => (F (j+k) k z : ℝ) * t^j) := by
  have h : ‖t‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos ht]
  exact Summable.of_nonneg_of_le (fun j => (chooseMajor t ht ht' k z j).1)
    (fun j => (chooseMajor t ht ht' k z j).2) (hasSum_choose_mul_geometric_of_norm_lt_one k h).summable

private theorem rB (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k : ℕ) : B (R t k) := by
  have tq : 0 < 1 - t := sub_pos.mpr ht'
  refine ⟨2 * (3:ℝ)^(k-1), by positivity, ?_⟩
  intro z
  have h : ‖t‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos ht]
  have b := (rSumm t ht ht' k z).tsum_le_tsum (fun j => (chooseMajor t ht ht' k z j).2)
    (hasSum_choose_mul_geometric_of_norm_lt_one k h).summable
  rw [tsum_choose_mul_geometric_of_norm_lt_one k h] at b
  have a : 0 ≤ ∑' j : ℕ, (F (j+k) k z : ℝ) * t^j := tsum_nonneg (fun j => (chooseMajor t ht ht' k z j).1)
  unfold R
  rw [abs_of_nonneg (mul_nonneg (by positivity) a)]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq (by field_simp))


private theorem rowPos (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z u : ℕ) : 0 ≤ row t z u := by
  unfold row P
  refine mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht'.le)) (tsum_nonneg ?_)
  intro j
  split_ifs <;> positivity

private theorem rowZero (t : ℝ) (z u : ℕ) (hu : u % 3 = 0) : row t z u = 0 := by
  unfold row P
  suffices h : ∀ j : ℕ, (if 2^(j+1) * z % 9 ∈ ({4,7} : Finset ℕ) then
      t^j * (if (2^(j+1) * z - 1)/3 = u then (1 : ℝ) else 0) else 0) = 0 by
    rw [tsum_congr h, tsum_zero, mul_zero]
  intro j
  simp only [mem_insert, mem_singleton]
  split_ifs <;> first | omega | simp

private def termP (t : ℝ) (f : ℕ → ℝ) (z j : ℕ) :=
  if 2^(j+1) * z % 9 ∈ ({4,7} : Finset ℕ) then
    t^j * f ((2^(j+1) * z - 1) / 3) else 0

private theorem termControl (t : ℝ) (ht : 0 < t) (z : ℕ)
    (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ u, |f u| ≤ c) (j : ℕ) :
    ‖termP t f z j‖ ≤ t^j * c := by
  rw [Real.norm_eq_abs]
  unfold termP
  split
  · rw [abs_mul, abs_of_pos (pow_pos ht j)]
    exact mul_le_mul_of_nonneg_left (h _) (pow_pos ht j).le
  · rw [abs_zero]; positivity

private theorem imageB (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (f : ℕ → ℝ) (hf : B f) : B (P t f) := by
  obtain ⟨c,hc,h⟩ := hf
  have geo := (summable_geometric_of_lt_one ht.le ht').mul_right c
  have pos : 0 ≤ 3 * (1-t) := by linarith
  refine ⟨3 * (1-t) * (∑' j : ℕ, t^j * c), mul_nonneg pos (tsum_nonneg (fun _ => by positivity)), ?_⟩
  intro z
  have le := termControl t ht z f c hc h
  have s : Summable (fun j => ‖termP t f z j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le geo
  change |3 * (1-t) * ∑' j, termP t f z j| ≤ _
  rw [abs_mul, abs_of_nonneg pos, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm s).trans
    (s.tsum_le_tsum le geo)) pos

-- Each gap contributes at one endpoint. Absolute convergence permits
-- collecting all gaps with the same endpoint, even for signed test functions.
private theorem action (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ)
    (f : ℕ → ℝ) (hf : B f) : HasSum (fun u => row t z u * f u) (P t f z) := by
  obtain ⟨c,hc,h⟩ := hf
  have s : Summable (fun j => ‖termP t f z j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (termControl t ht z f c hc h)
      ((summable_geometric_of_lt_one ht.le ht').mul_right c)
  let dest (j : ℕ) := (2^(j+1) * z - 1) / 3
  let val (j u : ℕ) := if dest j = u then termP t f z j else 0
  have unique (j : ℕ) : HasSum (fun u => ‖val j u‖) ‖termP t f z j‖ := by
    apply (hasSum_ite_eq' (dest j) ‖termP t f z j‖).congr_fun
    intro u
    unfold val
    split <;> simp
  have hv : Summable (Function.uncurry val) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun j => (unique j).summable, s.congr ?_⟩
    intro j
    exact (unique j).tsum_eq.symm
  have he : (∑' u, ∑' j, val j u) = ∑' j, termP t f z j := by
    rw [Summable.tsum_comm (f := val) hv]
    exact tsum_congr fun j => (hasSum_ite_eq' (dest j) (termP t f z j)).tsum_eq
  have hb : HasSum (fun u => ∑' j, val j u) (∑' j, termP t f z j) := by
    rw [← he]
    exact hv.prod_symm.prod.hasSum
  refine (hb.mul_left (3*(1-t))).congr_fun ?_
  intro u
  unfold row P
  rw [mul_assoc, ← tsum_mul_right]
  apply congrArg (3 * (1-t) * ·)
  apply tsum_congr
  intro j
  simp only [val, dest, termP]
  split_ifs <;> simp_all only [mul_one, mul_zero, zero_mul]


-- Split off the last even predecessor before summing over the budget.
private def geoF (t : ℝ) (k z : ℕ) :=
  ∑' j : ℕ, (F (j+k) k z : ℝ) * t^j

private theorem geoRec (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k z : ℕ) (hz : 0 < z) :
    geoF t (k+1) z = t * geoF t (k+1) (2*z) +
      if z % 3 = 2 then geoF t k ((2*z-1)/3) else 0 := by
  let e (j : ℕ) := (F (j+k) (k+1) (2*z) : ℝ) * t^j
  have shift (j : ℕ) : e (j+1) = t * ((F (j+(k+1)) (k+1) (2*z) : ℝ) * t^j) := by
    unfold e
    rw [show j+1+k = j+(k+1) by omega, pow_succ]
    ring
  have he : Summable e := by
    apply (summable_nat_add_iff 1).mp
    exact ((rSumm t ht ht' (k+1) (2*z)).mul_left t).congr fun j => (shift j).symm
  have ev : ∑' j, e j = t * geoF t (k+1) (2*z) := by
    have zero : e 0 = 0 := by
      have eq := fLe k (k+1) (2*z)
      rw [Nat.choose_eq_zero_of_lt (by omega)] at eq
      simp [e, Nat.eq_zero_of_le_zero eq]
    rw [he.tsum_eq_zero_add, zero, zero_add, tsum_congr shift, tsum_mul_left]
    rfl
  rw [← ev]
  by_cases odd : z % 3 = 2
  · rw [ite_eq_left odd, geoF, geoF, ← he.tsum_add (rSumm t ht ht' k _)]
    apply tsum_congr
    intro j
    unfold e
    rw [← Nat.add_assoc, fRec _ _ _ hz, ite_eq_left odd, Nat.cast_add, add_mul]
  · rw [ite_eq_right odd, add_zero, geoF]
    apply tsum_congr
    intro j
    unfold e
    rw [← Nat.add_assoc, fRec _ _ _ hz, ite_eq_right odd, add_zero]

private theorem geomPStep (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (f : ℕ → ℝ) (hf : B f) (z : ℕ) :
    P t f z = t * P t f (2*z) +
      3 * (1-t) * (if 2*z % 9 ∈ ({4,7} : Finset ℕ) then f ((2*z-1)/3) else 0) := by
  obtain ⟨c,hc,h⟩ := hf
  have hs : Summable (termP t f z) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (termControl t ht z f c hc h) ((summable_geometric_of_lt_one ht.le ht').mul_right c))
  have sh (i : ℕ) : termP t f z (i+1) = t * termP t f (2*z) i := by
    unfold termP
    rw [pow_succ 2 (i+1), mul_assoc (2^(i+1)) 2 z, pow_succ' t i, mul_assoc t (t^i)]
    split <;> simp
  change 3 * (1-t) * (∑' i, termP t f z i) = t * (3 * (1-t) * (∑' i, termP t f (2*z) i)) + _
  rw [hs.tsum_eq_zero_add, tsum_congr sh, tsum_mul_left]
  have head : termP t f z 0 = if 2*z % 9 ∈ ({4,7} : Finset ℕ) then f ((2*z-1)/3) else 0 := by
    simp only [termP, zero_add, pow_one, pow_zero, one_mul]
  rw [head]
  ring

-- Bounded solutions of a fixed inhomogeneous doubling equation agree on units.
private theorem geomUnique (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (f d : ℕ → ℝ) (hf : B f) (hd : B d)
    (h : ∀ z : ℕ, z % 3 ≠ 0 → f z - d z = t * (f (2*z) - d (2*z)))
    (z : ℕ) (hz : z % 3 ≠ 0) : f z = d z := by
  obtain ⟨c,_,fc⟩ := hf
  obtain ⟨b,_,db⟩ := hd
  have bound (m : ℕ) : |f z - d z| ≤ t^m * (c+b) := by
    induction m generalizing z with
    | zero =>
      rw [pow_zero, one_mul]
      exact (abs_sub _ _).trans (add_le_add (fc z) (db z))
    | succ m ih =>
      rw [h z hz, abs_mul, abs_of_pos ht, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _ (by omega)) ht.le
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').mul_const (c+b)
  rw [zero_mul] at lim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' lim bound))

private theorem Rstep (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (k z : ℕ) (hk : 1 ≤ k) (hz : z % 3 ≠ 0) :
    R t (k+1) z = P t (R t k) z := by
  refine geomUnique t ht ht' _ _ (rB t ht ht' (k+1)) (imageB t ht ht' _ (rB t ht ht' k)) ?_ z hz
  intro y hy
  have eq : (if y % 3 = 2 then geoF t k ((2*y-1)/3) else 0) =
      if 2*y % 9 ∈ ({4,7} : Finset ℕ) then geoF t k ((2*y-1)/3) else 0 := by
    simp only [mem_insert,mem_singleton]
    split_ifs
    · rfl
    · have h0 : (2*y-1)/3 % 3 = 0 := by omega
      unfold geoF
      simp only [fMult _ k _ hk h0, Nat.cast_zero, zero_mul, tsum_zero]
    · omega
    · rfl
  have f (m x : ℕ) : R t m x = (1-t)^(m+1) * (2 * (3:ℝ)^(m-1)) * geoF t m x := rfl
  rw [geomPStep t ht ht' _ (rB t ht ht' k), f (k+1) y, f (k+1) (2*y), f k,
    geoRec t ht ht' k y (by omega), eq, Nat.add_sub_cancel, pow_succ (1-t) (k+1),
    show (3:ℝ)^k = 3^(k-1) * (3:ℝ) by rw [← pow_succ, Nat.sub_add_cancel hk]]
  split <;> ring

private theorem Rone (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ) (hz : z % 3 ≠ 0) :
    R t 1 z = if z % 3 = 2 then 2/(1+t) else 2*t/(1+t) := by
  let d (y : ℕ) := if y % 3 = 2 then 2/(1+t) else 2*t/(1+t)
  have db : B d := by
    refine ⟨|2/(1+t)| + |2*t/(1+t)|,by positivity,?_⟩
    intro y
    unfold d
    split
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  refine geomUnique t ht ht' _ d (rB t ht ht' 1) db ?_ z hz
  intro y hy
  have f (x : ℕ) : R t 1 x = (1-t)^2 * 2 * geoF t 1 x := by
    unfold R geoF
    norm_num
  rw [f y, f (2*y), geoRec t ht ht' 0 y (by omega)]
  unfold d
  by_cases e : y % 3 = 2
  · have p : 0 < (2*y-1)/3 := by omega
    have ev : geoF t 0 ((2*y-1)/3) = (1-t)⁻¹ := by
      simp only [geoF,fZero _ _ p,Nat.cast_one,one_mul,tsum_geometric_of_lt_one ht.le ht']
    rw [ite_eq_left e, ev, ite_eq_left e, ite_eq_right (by omega : ¬ 2*y % 3 = 2)]
    have ht0 : 0 < 1-t := by linarith
    field_simp
    ring
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_left (by omega : 2*y % 3 = 2)]
    ring

-- A complete period records both the two admissible exponents and their sum.
private def firstDen (t : ℝ) := 1 + t + t^2 + t^3 + t^4 + t^5


-- The unrestricted last predecessor produces opposite first-order errors
-- on the two unit classes. Each six-step period sees one of each sign.
private def sigma (u : ℕ) : ℝ := if u % 3 = 2 then 1 else -1
private def signed (t : ℝ) (z j : ℕ) : ℝ :=
  if 2 ^ (j+1) * z % 9 = 7 then t^j else
  if 2 ^ (j+1) * z % 9 = 4 then -(t^j) else 0

private theorem signPeriod (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ) :
    P t sigma z * firstDen t = 3 * ∑ j ∈ range 6, signed t (z % 9) j := by
  have hs : Summable (signed t z) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one ht.le ht')
    intro i
    unfold signed
    rw [Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_pos ht, ht.le]
  have per (i : ℕ) : signed t z (i+6) = t^6 * signed t z i := by
    have h : 2 ^ (i+6+1) * z % 9 = 2 ^ (i+1) * z % 9 := by
      rw [show i+6+1=i+1+6 by omega, pow_add, mul_right_comm, Nat.mul_mod]
      simp
    unfold signed
    rw [h, pow_add t]
    split_ifs <;> ring
  have small : (∑ j ∈ range 6, signed t (z % 9) j) = ∑ j ∈ range 6, signed t z j := by
    apply sum_congr rfl
    intro j _
    simp only [signed, Nat.mul_mod_mod]
  have full := hs.sum_add_tsum_nat_add 6
  rw [tsum_congr per, hs.tsum_mul_left] at full
  have hH : P t sigma z = 3 * (1-t) * (∑' j, signed t z j) := by
    unfold P
    congr 1
    apply tsum_congr
    intro j
    simp only [mem_insert, mem_singleton, signed, sigma]
    split_ifs <;> first | omega | ring
  rw [hH,small]
  unfold firstDen
  linarith only [full]

private theorem signBound (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ) (hz : z % 3 ≠ 0) :
    |P t sigma z| ≤ 15*(1-t) := by
  have powB (j : ℕ) : 1 - t^j ≤ (j:ℝ) * (1-t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have b := mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht'.le (n := j))
        (sub_nonneg.mpr ht'.le)
      linarith only [ih,b]
  have diff (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) : |t^i-t^j| ≤ 5*(1-t) := by
    have b (k : ℕ) (hk : k ≤ 5) : 1 - t^k ≤ 5 * (1-t) :=
      (powB k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith))
    apply abs_le.mpr
    constructor <;> linarith only [b i hi,b j hj,pow_le_one₀ ht.le ht'.le (n := i),
      pow_le_one₀ ht.le ht'.le (n := j)]
  have small : |∑ j ∈ range 6, signed t (z % 9) j| ≤ 5*(1-t) := by
    have h : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
    rcases h with h|h|h|h|h|h
    · rw [h, show (∑ j ∈ range 6, signed t 1 j) = t^3-t^1 by
        norm_num [sum_range_succ,signed]; ring]
      exact diff 3 1 (by decide) (by decide)
    · rw [h, show (∑ j ∈ range 6, signed t 2 j) = t^2-t^0 by
        norm_num [sum_range_succ,signed]; ring]
      exact diff 2 0 (by decide) (by decide)
    · rw [h, show (∑ j ∈ range 6, signed t 4 j) = t^1-t^5 by
        norm_num [sum_range_succ,signed]; ring]
      exact diff 1 5 (by decide) (by decide)
    · rw [h, show (∑ j ∈ range 6, signed t 5 j) = t^4-t^2 by
        norm_num [sum_range_succ,signed]; ring]
      exact diff 4 2 (by decide) (by decide)
    · rw [h, show (∑ j ∈ range 6, signed t 7 j) = t^5-t^3 by
        norm_num [sum_range_succ,signed]; ring]
      exact diff 5 3 (by decide) (by decide)
    · rw [h, show (∑ j ∈ range 6, signed t 8 j) = t^0-t^4 by
        norm_num [sum_range_succ,signed]; ring]
      exact diff 0 4 (by decide) (by decide)
  have eq := congrArg (fun x : ℝ => |x|) (signPeriod t ht ht' z)
  have d : 1 ≤ firstDen t := by
    unfold firstDen
    linarith only [ht,sq_nonneg t,show 0 < t^3 by positivity,show 0 < t^4 by positivity,show 0 < t^5 by positivity]
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ firstDen t by linarith),abs_of_pos (by norm_num : (0:ℝ)<3)] at eq
  linarith only [le_mul_of_one_le_right (abs_nonneg (P t sigma z)) d,small,eq]

private theorem hBound (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k : ℕ) : B (H t k) := by
  induction k with
  | zero => exact ⟨1,le_of_lt one_pos,fun z => by simp [H]⟩
  | succ k ih =>
    change B ((P t)^[k+1] (fun _ => 1))
    rw [Function.iterate_succ_apply']
    exact imageB t ht ht' _ ih


private theorem hIter (t : ℝ) (k : ℕ) : P t (H t k) = H t (k+1) :=
  (Function.iterate_succ_apply' (P t) k (fun _ : ℕ => (1 : ℝ))).symm

private theorem cancelFirst (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ) (hz : z % 3 ≠ 0) :
    |H t 1 z - R t 2 z| ≤ 15*(1-t)^2 := by
  let d := (1-t)/(1+t)
  have s : B sigma := by
    refine ⟨1, by norm_num, ?_⟩
    intro i
    unfold sigma
    split <;> norm_num
  have h := (action t ht ht' z _ (rB t ht ht' 1)).sub (action t ht ht' z _ (hBound t ht ht' 0))
  have m := (action t ht ht' z _ s).mul_left d
  have eq : R t 2 z - H t 1 z = d * P t sigma z := by
    rw [← Rstep t ht ht' 1 z le_rfl hz, hIter] at h
    apply h.unique
    refine m.congr_fun ?_
    intro u
    by_cases hu : u % 3 = 0
    · simp [rowZero t z u hu]
    rw [Rone t ht ht' u hu, show H t 0 u = 1 by rfl]
    unfold d sigma
    split <;> field_simp <;> ring
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have le : d ≤ 1-t := div_le_self (by linarith) (by linarith)
  rw [abs_sub_comm,eq,abs_mul,abs_of_pos hd]
  exact (mul_le_mul le (signBound t ht ht' z hz) (abs_nonneg _) (by linarith)).trans (le_of_eq (by ring))

private theorem compareR (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k z : ℕ) (hz : z % 3 ≠ 0) :
    |H t (k+1) z - R t (k+2) z| ≤ 15*(1-t)^2 * H t k z := by
  induction k generalizing z with
  | zero =>
    change |H t 1 z - R t 2 z| ≤ 15*(1-t)^2 * 1
    rw [mul_one]
    exact cancelFirst t ht ht' z hz
  | succ k ih =>
    have err := (action t ht ht' z _ (hBound t ht ht' (k+1))).sub
      (action t ht ht' z _ (rB t ht ht' (k+2)))
    have mass := (action t ht ht' z _ (hBound t ht ht' k)).mul_left (15*(1-t)^2)
    rw [hIter, ← Rstep t ht ht' (k+2) z (by omega) hz] at err
    rw [hIter] at mass
    have bound (u : ℕ) :
        |row t z u * H t (k+1) u - row t z u * R t (k+2) u| ≤
          15*(1-t)^2 * (row t z u * H t k u) := by
      by_cases hu : u % 3 = 0
      · simp [rowZero t z u hu]
      have hp := rowPos t ht ht' z u
      rw [← mul_sub, abs_mul, abs_of_nonneg hp, mul_left_comm (15*(1-t)^2)]
      exact mul_le_mul_of_nonneg_left (ih u hu) hp
    apply abs_le.mpr
    exact ⟨hasSum_le (fun u => (abs_le.mp (bound u)).1) mass.neg err,
      hasSum_le (fun u => (abs_le.mp (bound u)).2) err mass⟩


private def cb (j k : ℕ) : ℝ := Nat.choose (j+k) k

-- Multiplication by k/n lowers the binomial index by one.
private theorem cbStep (j k : ℕ) (hk : 0 < k) :
    (k : ℝ) / ((j+k : ℕ) : ℝ) * cb j k = cb j (k-1) := by
  have hn : 0 < ((j+k : ℕ) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff hn.ne', mul_comm, mul_comm (cb j (k-1))]
  unfold cb
  have e := Nat.add_one_mul_choose_eq (j+(k-1)) (k-1)
  rw [show j + (k-1) + 1 = j+k by omega, Nat.sub_add_cancel hk] at e
  exact_mod_cast e.symm

private theorem cbSquare (j k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) / ((j+k : ℕ) : ℝ))^2 * cb j k ≤ 2 * cb j (k-2) := by
  have one : 0 < k-1 := by omega
  have hn : 0 < ((j+(k-1) : ℕ) : ℝ) := by positivity
  have ha : (k : ℝ) / ((j+k : ℕ) : ℝ) ≤
      2 * (((k-1 : ℕ) : ℝ) / ((j+(k-1) : ℕ) : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by exact_mod_cast (show k ≤ 2*(k-1) by omega))
      hn (by exact_mod_cast (show j + (k - 1) ≤ j + k by omega))
  rw [sq, mul_assoc, cbStep j k (by omega)]
  have b := mul_le_mul_of_nonneg_right ha (show 0 ≤ cb j (k-1) by unfold cb; positivity)
  rw [mul_assoc 2, cbStep j _ one, Nat.sub_sub] at b
  exact b

private def res (k z j : ℕ) :=
  2 * (3:ℝ)^(k-1) * F (j+k) k z - cb j k - g z * cb j (k-1)

private theorem longBound (C : ℝ) (hc : 0 < C) (k z j : ℕ) (hk : 2 ≤ k)
    (h : |((2 * 3 ^ (k-1) * F (j+k) k z : ℕ) : ℝ) / (Nat.choose (j+k) k : ℝ) - 1 -
      g z * ((k : ℝ) / ((j+k : ℕ) : ℝ))| ≤ C * ((k : ℝ) / ((j+k : ℕ) : ℝ))^2) :
    |res k z j| ≤ 2*C*cb j (k-2) := by
  have pos : 0 < cb j k := by
    unfold cb
    exact_mod_cast Nat.choose_pos (by omega : k ≤ j+k)
  have p := mul_le_mul_of_nonneg_right h pos.le
  rw [← abs_of_pos pos, ← abs_mul, sub_mul, sub_mul, one_mul, abs_of_pos pos] at p
  change |((2 * 3 ^ (k-1) * F (j+k) k z : ℕ) : ℝ) / cb j k * cb j k - cb j k -
    g z * ((k : ℝ) / ((j+k : ℕ) : ℝ)) * cb j k| ≤ _ at p
  rw [div_mul_cancel₀ _ pos.ne', mul_assoc (g z), cbStep j k (by omega), mul_assoc C] at p
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at p
  exact p.trans (by rw [mul_comm 2 C, mul_assoc]; exact
    mul_le_mul_of_nonneg_left (cbSquare j k hk) hc.le)

-- Before the hard estimate starts, pay a geometric envelope in j.
private theorem shortBound (M : ℕ) (G : ℝ) (hg : 0 < G) (z : ℕ) (hz : |g z| ≤ G)
    (j k : ℕ) (h : j+k < M*k) :
    |res k z j| ≤ (3+G)*(3*4^M)^k*((1:ℝ)/2)^j := by
  have c (b : ℕ) (hb : b ≤ k) : |cb j b| ≤ (2:ℝ)^(j+k) := by
    unfold cb
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.choose_le_two_pow (j+b) b).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+b ≤ j+k))
  have d : (F (j+k) k z : ℝ) ≤ 2^(j+k) := by
    exact_mod_cast (fLe (j+k) k z).trans (Nat.choose_le_two_pow _ _)
  have b3 : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  have d3 : (3:ℝ)^(k-1) ≤ 3^k := pow_le_pow_right₀ (by norm_num) (by omega)
  have ex : (2:ℝ)^(j+k) ≤ ((4:ℝ)^M) ^ k * ((1:ℝ)/2)^j := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold res
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (3:ℝ)^(k-1) * F (j+k) k z), abs_mul]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left d3 (by norm_num : (0:ℝ) ≤ 2)) d
    (by positivity) (by positivity)
  have h2 := mul_le_mul hz (c (k-1) (by omega)) (abs_nonneg _) hg.le
  calc
    _ ≤ (3+G)*3^k * 2^(j+k) := by
      have a := mul_le_mul_of_nonneg_right b3 (by positivity : 0 ≤ (1+G) * (2:ℝ)^(j+k))
      linarith only [h1,h2,c k le_rfl,a]
    _ ≤ _ := by
      rw [mul_pow (3:ℝ)]
      convert mul_le_mul_of_nonneg_left ex (by positivity : 0 ≤ (3+G)*3^k) using 1
      ring

private theorem estimate (hyp : Hard) :
    ∃ u K : ℝ, 0 < u ∧ u < 1 ∧ 0 < K ∧ ∀ t : ℝ, u < t → t < 1 →
      ∀ k z : ℕ, 2 ≤ k → z % 3 ≠ 0 → |R t k z - a t z| ≤ K * (1-t)^2 := by
  obtain ⟨M,C,_,hc,h⟩ := hyp
  obtain ⟨G,hg,hz⟩ := gLe
  let D : ℝ := 3 * 4^M
  have dp : 0 < D := by unfold D; positivity
  let u := max (1/2 : ℝ) (1-1/D)
  refine ⟨u,2*C+2*(3+G)*D,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (sub_lt_self _ (by positivity)),by positivity,?_⟩
  intro t hu ht' k z hk hzu
  have ht : 0 < t := lt_trans (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)) hu
  have tiny : 1 - 1/D < t := (le_max_right _ _).trans_lt hu
  let q := 1-t
  have qp : 0 < q := sub_pos.mpr ht'
  have small : q * D ≤ 1 := (le_div_iff₀ dp).mp (by unfold q; linarith only [tiny])
  have hs (m : ℕ) : HasSum (fun j => cb j m * t^j) (1/q^(m+1)) :=
    hasSum_choose_mul_geometric_of_norm_lt_one m (by rw [Real.norm_eq_abs,abs_of_pos ht]; exact ht')
  let A := 2*(3:ℝ)^(k-1)
  let W := ∑' j : ℕ, (F (j+k) k z : ℝ) * t^j
  let V := A*W - 1/q^(k+1) - g z * (1/q^k)
  have sr : HasSum (fun j => res k z j * t^j) V := by
    have ed := (((rSumm t ht ht' k z).hasSum.mul_left A).sub (hs k)).sub
      ((hs (k-1)).mul_left (g z))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ed
    apply ed.congr_fun
    intro j
    unfold res A
    ring
  let L := 2*C * (1/q^(k-1)) + (3+G)*D^k*2
  let U := fun j => 2*C * (cb j (k-2) * t^j) + (3+G)*D^k*((1:ℝ)/2)^j
  have su : HasSum U L := by
    have half := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show (1-(1:ℝ)/2)⁻¹ = 2 by norm_num] at half
    have tail := hs (k-2)
    rw [show k-2+1 = k-1 by omega] at tail
    exact (tail.mul_left (2*C)).add (half.mul_left ((3+G)*D^k))
  have bound (j : ℕ) : |res k z j * t^j| ≤ U j := by
    rw [abs_mul, abs_of_pos (pow_pos ht _)]
    unfold U
    by_cases big : M*k ≤ j+k
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (longBound C hc k z j hk (h _ _ _ hk big hzu)) (by positivity)
    · refine le_add_of_nonneg_of_le (by unfold cb; positivity) ?_
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.le ht'.le)).trans
        (shortBound M G hg z (hz z) j k (by omega))
  have vd : |V| ≤ L :=
    abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (bound j)).1) su.neg sr,
      hasSum_le (fun j => (abs_le.mp (bound j)).2) sr su⟩
  have idn : R t k z - a t z = q^(k+1) * V := by
    change q^(k+1) * A * W - (1+q*g z) = _
    unfold V
    rw [pow_succ]
    field_simp
    ring
  rw [idn,abs_mul,abs_of_pos (pow_pos qp _)]
  refine (mul_le_mul_of_nonneg_left vd (pow_pos qp _).le).trans ?_
  change _ ≤ (2*C + 2*(3+G)*D) * q^2
  unfold L
  rw [mul_add,add_mul (2*C)]
  apply add_le_add
  · have e : q^(k+1) = q^(k-1) * q^2 := by rw [← pow_add,show k-1+2=k+1 by omega]
    rw [e]
    exact le_of_eq (by field_simp)
  · have d := pow_le_of_le_one (mul_pos qp dp).le small (show k ≠ 0 by omega)
    calc
      _ = (2*(3+G)*q) * (q*D)^k := by rw [mul_pow q D,pow_succ q k]; ring
      _ ≤ (2*(3+G)*q) * (q*D) := mul_le_mul_of_nonneg_left d (by positivity)
      _ = _ := by ring


private theorem uniform : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → t < 1 → ∀ z : ℕ, |a t z| ≤ M := by
  have nonneg : 0 ≤ ∑ i ∈ range 9, |g i| := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨1 + ∑ i ∈ range 9, |g i|, by positivity, ?_⟩
  intro t ht ht' z
  have hg : g z = g (z % 9) := by simp only [g, Nat.mul_mod_mod]
  unfold a
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_pos (sub_pos.mpr ht'), hg]
  apply add_le_add le_rfl
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 ht.le)).trans
    (single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.mod_lt z (by decide))))

private theorem bootstrap (M C D q : ℝ) (hm : 0 < M) (hc : 0 < C) (hd : 0 < D)
    (_hq : 0 < q) (hs : (C+D)*q^2 ≤ 1/2) (u a₀ : ℝ) (ha : |a₀| ≤ M)
    (hu : u ≤ 2*M+1) (v : ℝ) (hv : |v - a₀| ≤ q^2 * (C + (C+D)*u)) :
    v ≤ 2*M+1 ∧ |v - a₀| ≤ (C + (C+D)*(2*M+1))*q^2 := by
  have bound : |v - a₀| ≤ (C + (C+D)*(2*M+1))*q^2 := by
    rw [mul_comm _ (q^2)]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by positivity))) (sq_nonneg _))
  have small := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*M+2 by positivity)
  have diff := mul_nonneg hd.le (sq_nonneg q)
  exact ⟨by linarith only [small,diff,(abs_le.mp ha).2,(abs_le.mp bound).2],bound⟩


-- Close the estimate on a fixed invariant interval. Only the preceding
-- depth enters the comparison, so the final constant is independent of k.
private theorem closeEstimate
    (hyp : ∃ u K : ℝ, 0 < u ∧ u < 1 ∧ 0 < K ∧ ∀ t : ℝ, u < t → t < 1 →
      ∀ k z : ℕ, 2 ≤ k → z % 3 ≠ 0 → |R t k z - a t z| ≤ K * (1-t)^2)
    (comp : ∀ t : ℝ, 0 < t → t < 1 → ∀ k z : ℕ, z % 3 ≠ 0 →
      |H t (k+1) z - R t (k+2) z| ≤ 15*(1-t)^2 * H t k z) :
    ∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ 0 < K ∧ ∀ t : ℝ, t₀ < t → t < 1 →
      ∀ k z : ℕ, 1 ≤ k → z % 3 ≠ 0 → |H t k z - a t z| ≤ K * (1-t) ^ 2 := by
  obtain ⟨u,C,hu,hu',hc,e⟩ := hyp
  obtain ⟨M,hm,hM⟩ := uniform
  let v := max u (1 - 1 / (2 * (C+15)))
  have hv : 0 < v := hu.trans_le (le_max_left _ _)
  have hv' : v < 1 := max_lt hu' (sub_lt_self _ (by positivity))
  refine ⟨v, C + (C+15)*(2*M+1), hv, hv', by positivity, ?_⟩
  intro t ht ht' k z hk hz
  have tu : u < t := lt_of_le_of_lt (le_max_left _ _) ht
  have tp := hu.trans tu
  have tq := sub_pos.mpr ht'
  have small : (C+15)*(1-t)^2 ≤ 1/2 := by
    have eq : 1 - 1 / (2 * (C+15)) < t := lt_of_le_of_lt (le_max_right _ _) ht
    have bd := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*(C+15))).mp
      (by linarith only [eq] : 1-t < 1 / (2*(C+15)))
    have le : (1-t)^2 ≤ 1-t := by nlinarith
    linarith only [bd,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ C+15)]
  have step (j : ℕ) (hj : H t j z ≤ 2*M+1) :
      H t (j+1) z ≤ 2*M+1 ∧
      |H t (j+1) z - a t z| ≤ (C+(C+15)*(2*M+1))*(1-t)^2 := by
    apply bootstrap M C 15 (1-t) hm hc (by norm_num) tq small (2*M+1) _ (hM t tp ht' z) le_rfl
    have r := e t tu ht' (j+2) z (by omega) hz
    have d := (comp t tp ht' j z hz).trans
      (mul_le_mul_of_nonneg_left hj (by positivity))
    refine (abs_sub_le _ (R t (j+2) z) _).trans ((add_le_add d r).trans ?_)
    have rem : 0 ≤ C * (1-t)^2 * (2*M+1) := by positivity
    linarith only [rem]
  have bound (j : ℕ) : H t j z ≤ 2*M+1 := by
    induction j with
    | zero => change (1:ℝ) ≤ _; linarith only [hm]
    | succ j ih => exact (step j ih).1
  cases k with
  | zero => omega
  | succ j => exact (step j (bound j)).2

end
end GeometricProof

open GeometricProof in
theorem Conjectures.Collatz.InverseGeometricTest : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun n k z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => V n x = z ∧ ((Finset.range n).filter (fun j => V j x % 2 = 1)).card = k)).card; let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; let P : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t f z => 3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0); let H : ℝ → ℕ → ℕ → ℝ := fun t k z => ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z; let a : ℝ → ℕ → ℝ := fun t z => 1 + (1-t) * g z; (∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 → let x : ℝ := (k : ℝ) / (n : ℝ); |((2 * 3 ^ (k-1) * F n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - g z * x| ≤ C * x ^ 2) → (∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ 0 < K ∧ ∀ t : ℝ, t₀ < t → t < 1 → ∀ k z : ℕ, 1 ≤ k → z % 3 ≠ 0 → |H t k z - a t z| ≤ K * (1-t) ^ 2))) := by
  intro T' V' F' g' P' H' a' hyp
  exact closeEstimate (estimate hyp) compareR
