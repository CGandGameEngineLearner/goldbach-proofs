import Mathlib

namespace ProbeProof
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
private def dot (S : Finset ℕ) (w f : ℕ → ℝ) := ∑ z ∈ S, w z * f z
private def push (t : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) (u : ℕ) :=
  ∑ z ∈ S, w z * row t z u
private def cost (t : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ z ∈ S, w z) + dot S w (H t 1) - 2 * (∑ u ∈ S, min (w u) (push t S w u))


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

-- A complete period records both the two admissible exponents and their sum.
private def firstDen (t : ℝ) := 1 + t + t^2 + t^3 + t^4 + t^5

private def firstTerm (t : ℝ) (z j : ℕ) : ℝ :=
  if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then t ^ j else 0

private theorem firstPeriod (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ) :
    H t 1 z * firstDen t = 3 * (∑ j ∈ range 6, firstTerm t (z % 9) j) := by
  have hs : Summable (firstTerm t z) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (summable_geometric_of_lt_one ht.le ht')
    · intro i; unfold firstTerm; split <;> positivity
    · intro i; unfold firstTerm; split <;> first | exact le_rfl | positivity
  have per (i : ℕ) : firstTerm t z (i+6) = t^6 * firstTerm t z i := by
    have h : 2 ^ (i+6+1) * z % 9 = 2 ^ (i+1) * z % 9 := by
      rw [show i+6+1=i+1+6 by omega, pow_add, mul_right_comm, Nat.mul_mod]
      simp
    unfold firstTerm
    rw [h, pow_add t, mul_comm (t^i), mul_ite, mul_zero]
  have small : (∑ j ∈ range 6, firstTerm t (z % 9) j) = ∑ j ∈ range 6, firstTerm t z j := by
    apply sum_congr rfl
    intro j _
    unfold firstTerm
    rw [Nat.mul_mod_mod]
  have full := hs.sum_add_tsum_nat_add 6
  rw [tsum_congr per, hs.tsum_mul_left] at full
  have hH : H t 1 z = 3 * (1-t) * (∑' j, firstTerm t z j) := by
    simp only [H, Function.iterate_one, P, mul_one, firstTerm]
  rw [hH,small]
  unfold firstDen
  linarith only [full]

private theorem firstA (t : ℝ) (z : ℕ) : a t z = a t (z % 9) := by
  simp only [a,g,Nat.mul_mod_mod]

private theorem aBound (t : ℝ) (_ht : 0 < t) (_ht' : t < 1) : B (a t) := by
  refine ⟨∑ i ∈ range 9, |a t i|, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro z
  rw [firstA t z]
  exact single_le_sum (f := fun i => |a t i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (Nat.mod_lt z (by decide)))

private theorem firstFormula (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ r : ℝ, |r| ≤ 7 ∧ (H t 1 z - a t z) * firstDen t = r * (1-t)^2 := by
  rw [sub_mul, firstPeriod t ht ht', firstA t z]
  have hc : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
  have low (k : ℕ) : 0 ≤ t^k := by positivity
  have high (k : ℕ) : t^k ≤ 1 := pow_le_one₀ ht.le ht'.le
  rcases hc with h|h|h|h|h|h
  · refine ⟨(-3 - 2*t - 3*t^2 + t^4)/2, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith only [ht,ht',low 2,high 2,low 3,high 3,low 4,high 4]
    · rw [h]
      have hg : g 1 = (7-(6:ℝ))/2 := by
        unfold g
        dsimp only
        rw [← Nat.cast_sum]
        have hc : ∑ b ∈ ((Icc 1 6).filter (fun b : ℕ => 2^b * 1 % 9 ∈ ({4,7} : Finset ℕ))), b = 6 := by decide
        rw [hc]; norm_num
      norm_num [firstTerm, firstDen, sum_range_succ, a, hg]
      ring
  · refine ⟨(1 + 3*t^2 + 4*t^3 + 3*t^4)/2, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith only [ht,ht',low 2,high 2,low 3,high 3,low 4,high 4]
    · rw [h]
      have hg : g 2 = (7-(4:ℝ))/2 := by
        unfold g
        dsimp only
        rw [← Nat.cast_sum]
        have hc : ∑ b ∈ ((Icc 1 6).filter (fun b : ℕ => 2^b * 2 % 9 ∈ ({4,7} : Finset ℕ))), b = 4 := by decide
        rw [hc]; norm_num
      norm_num [firstTerm, firstDen, sum_range_succ, a, hg]
      ring
  · refine ⟨(-1 + 2*t + 3*t^2 + 2*t^3 - t^4)/2, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith only [ht,ht',low 2,high 2,low 3,high 3,low 4,high 4]
    · rw [h]
      have hg : g 4 = (7-(8:ℝ))/2 := by
        unfold g
        dsimp only
        rw [← Nat.cast_sum]
        have hc : ∑ b ∈ ((Icc 1 6).filter (fun b : ℕ => 2^b * 4 % 9 ∈ ({4,7} : Finset ℕ))), b = 8 := by decide
        rw [hc]; norm_num
      norm_num [firstTerm, firstDen, sum_range_succ, a, hg]
      ring
  · refine ⟨(-1 - 4*t - 3*t^2 - 4*t^3 - t^4)/2, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith only [ht,ht',low 2,high 2,low 3,high 3,low 4,high 4]
    · rw [h]
      have hg : g 5 = (7-(8:ℝ))/2 := by
        unfold g
        dsimp only
        rw [← Nat.cast_sum]
        have hc : ∑ b ∈ ((Icc 1 6).filter (fun b : ℕ => 2^b * 5 % 9 ∈ ({4,7} : Finset ℕ))), b = 8 := by decide
        rw [hc]; norm_num
      norm_num [firstTerm, firstDen, sum_range_succ, a, hg]
      ring
  · refine ⟨(1 - 3*t^2 - 2*t^3 - 3*t^4)/2, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith only [ht,ht',low 2,high 2,low 3,high 3,low 4,high 4]
    · rw [h]
      have hg : g 7 = (7-(10:ℝ))/2 := by
        unfold g
        dsimp only
        rw [← Nat.cast_sum]
        have hc : ∑ b ∈ ((Icc 1 6).filter (fun b : ℕ => 2^b * 7 % 9 ∈ ({4,7} : Finset ℕ))), b = 10 := by decide
        rw [hc]; norm_num
      norm_num [firstTerm, firstDen, sum_range_succ, a, hg]
      ring
  · refine ⟨(3 + 4*t + 3*t^2 + t^4)/2, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith only [ht,ht',low 2,high 2,low 3,high 3,low 4,high 4]
    · rw [h]
      have hg : g 8 = (7-(6:ℝ))/2 := by
        unfold g
        dsimp only
        rw [← Nat.cast_sum]
        have hc : ∑ b ∈ ((Icc 1 6).filter (fun b : ℕ => 2^b * 8 % 9 ∈ ({4,7} : Finset ℕ))), b = 6 := by decide
        rw [hc]; norm_num
      norm_num [firstTerm, firstDen, sum_range_succ, a, hg]
      ring

private theorem first : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 < t → t < 1 → ∀ z : ℕ, z % 3 ≠ 0 →
    |H t 1 z - a t z| ≤ D * (1-t)^2 := by
  refine ⟨7,by norm_num,?_⟩
  intro t ht ht' z hz
  obtain ⟨r,hr,eq⟩ := firstFormula t ht ht' z hz
  have d : 1 ≤ firstDen t := by
    unfold firstDen
    linarith only [ht, sq_nonneg t, show 0 < t^3 by positivity, show 0 < t^4 by positivity, show 0 < t^5 by positivity]
  have e := congrArg (fun x : ℝ => |x|) eq
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1-t)),abs_of_nonneg (show 0 ≤ firstDen t by linarith)] at e
  exact (le_mul_of_one_le_right (abs_nonneg _) d).trans
    (e.le.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _)))

private theorem dual (t : ℝ) (ht : 0 < t) (ht' : t < 1) (S : Finset ℕ) (w f : ℕ → ℝ)
    (hf : B f) : HasSum (fun u => push t S w u * f u) (dot S w (P t f)) := by
  have h (z : ℕ) (_ : z ∈ S) :
      HasSum (fun u => w z * row t z u * f u) (w z * P t f z) := by
    simp only [mul_assoc]
    exact (action t ht ht' z f hf).mul_left _
  simp only [push, sum_mul]
  exact hasSum_sum h

private theorem pushPos (t : ℝ) (ht : 0 < t) (ht' : t < 1) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ z ∈ S, 0 ≤ w z) (u : ℕ) : 0 ≤ push t S w u :=
  sum_nonneg (fun z hz => mul_nonneg (hw z hz) (rowPos t ht ht' z u))

private theorem pushZero (t : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) (u : ℕ) (hu : u % 3 = 0) :
    push t S w u = 0 := by simp [push,fun z => rowZero t z u hu]

private theorem hBound (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k : ℕ) : B (H t k) := by
  induction k with
  | zero => exact ⟨1,le_of_lt one_pos,fun z => by simp [H]⟩
  | succ k ih =>
    change B ((P t)^[k+1] (fun _ => 1))
    rw [Function.iterate_succ_apply']
    exact imageB t ht ht' _ ih

private def Legal (S : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ S, i % 3 ≠ 0) ∧ ∀ i ∈ S, 0 ≤ w i
private def Ineq (t A : ℝ) : Prop :=
  ∀ (S : Finset ℕ) (w : ℕ → ℝ), Legal S w → (∑ i ∈ S, w i) = 1 →
    |dot S w (fun i => P t (a t) i - a t i)| ≤ A * cost t S w

-- Homogeneity lets us use unnormalized occupation measures.
private theorem extend (t A : ℝ) (h : Ineq t A) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : Legal S w) : |dot S w (fun i => P t (a t) i - a t i)| ≤ A * cost t S w := by
  let m := ∑ i ∈ S, w i
  have hm : 0 ≤ m := sum_nonneg hw.2
  rcases hm.eq_or_lt with h0|hp
  · have hz (i) (hi : i ∈ S) : w i = 0 := le_antisymm
      ((single_le_sum hw.2 hi).trans h0.ge) (hw.2 i hi)
    have nil (f : ℕ → ℝ) : dot S w f = 0 := sum_eq_zero fun i hi => by rw [hz _ hi, zero_mul]
    have p (u) : push t S w u = 0 := sum_eq_zero fun i hi => by rw [hz _ hi, zero_mul]
    have z : ∑ i ∈ S, min (w i) (push t S w i) = 0 :=
      sum_eq_zero fun i hi => by rw [hz _ hi, p, min_self]
    change 0 = ∑ i ∈ S, w i at h0
    rw [nil, cost, nil, z, ← h0]
    simp
  let v := fun i => w i / m
  have norm : (∑ i ∈ S, v i) = 1 := by unfold v; simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hp.ne'
  have b := h S v ⟨hw.1,fun i hi => div_nonneg (hw.2 i hi) hp.le⟩ norm
  have d (f : ℕ → ℝ) : dot S w f = m * dot S v f := by
    unfold dot v
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by field_simp
  have p (u) : push t S w u = m * push t S v u := d (fun i => row t i u)
  have e : cost t S w = m * cost t S v := by
    have hs : (∑ i ∈ S, w i) = m * ∑ i ∈ S, v i := by rw [norm,mul_one]
    have zz : (∑ i ∈ S, min (w i) (push t S w i)) =
        m * ∑ i ∈ S, min (v i) (push t S v i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [p, mul_min_of_nonneg _ _ hp.le, show m * v i = w i by unfold v; field_simp]
    unfold cost
    rw [hs,d,zz]
    ring
  rw [d,abs_mul,abs_of_pos hp,e,mul_left_comm A m]
  exact mul_le_mul_of_nonneg_left b hp.le


-- Compare the row with its push on all indices, extending the finite row by zero.
private theorem fwdFinite (S : Finset ℕ) (w : ℕ → ℝ) :
    HasSum (fun u => if u ∈ S then w u else 0) (∑ u ∈ S, w u) := by
  have h : HasSum (fun u => if u ∈ S then w u else 0) (∑ u ∈ S, if u ∈ S then w u else 0) :=
    hasSum_sum_of_ne_finset_zero (fun u hu => ite_eq_right hu)
  rw [sum_congr rfl (g := w) (fun i hi => ite_eq_left hi)] at h
  exact h

private theorem fwdDiff (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (S : Finset ℕ) (hs : ∀ z ∈ S, z % 3 ≠ 0) (w : ℕ → ℝ) (hw : ∀ z ∈ S, 0 ≤ w z)
    (f g : ℕ → ℝ) (hf : B f) (hg : B g) (A : ℝ) (_hA : 0 ≤ A)
    (he : ∀ z : ℕ, z % 3 ≠ 0 → |f z - g z| ≤ A) :
    |(dot S w (P t f) - dot S w (P t g)) - (dot S w f - dot S w g)| ≤ A * cost t S w := by
  let a₀ := fun u => if u ∈ S then w u else 0
  let b₀ := push t S w
  have one : B (fun _ => 1) := ⟨1, by norm_num,fun _ => by norm_num⟩
  have m : HasSum b₀ (dot S w (H t 1)) := by
    have r := dual t ht ht' S w (fun _ => 1) one
    simp only [mul_one] at r
    exact r
  have total : HasSum (fun i => A * |b₀ i - a₀ i|) (A * cost t S w) := by
    unfold cost
    have upper := ((fwdFinite S w).add m).sub
      ((fwdFinite S (fun u => min (w u) (b₀ u))).mul_left 2)
    apply (upper.mul_left A).congr_fun
    intro i
    have p : 0 ≤ b₀ i := pushPos t ht ht' S w hw i
    by_cases hi : i ∈ S
    · simp only [a₀, hi, ite_true]
      rcases le_total (w i) (b₀ i) with l | l
      · rw [min_eq_left l, abs_of_nonneg (sub_nonneg.mpr l)]; ring
      · rw [min_eq_right l, abs_of_nonpos (sub_nonpos.mpr l)]; ring
    · simp only [a₀, hi, ite_false, sub_zero, zero_add, mul_zero, abs_of_nonneg p]
  have delta : HasSum (fun i => (b₀ i - a₀ i) * (f i - g i))
      ((dot S w (P t f) - dot S w (P t g)) - (dot S w f - dot S w g)) := by
    have a1 := (dual t ht ht' S w f hf).sub (dual t ht ht' S w g hg)
    have a2 := (fwdFinite S (fun i => w i * f i)).sub (fwdFinite S (fun i => w i * g i))
    apply (a1.sub a2).congr_fun
    intro i
    by_cases hi : i ∈ S <;> simp only [b₀, a₀, hi, ite_true, ite_false] <;> ring
  have bound (i : ℕ) : |(b₀ i - a₀ i) * (f i - g i)| ≤ A * |b₀ i - a₀ i| := by
    by_cases h : i % 3 = 0
    · have hi : i ∉ S := fun hi => hs i hi h
      simp [a₀, b₀, hi, pushZero t S w i h]
    · rw [abs_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (he i h) (abs_nonneg _)
  rw [abs_le]
  constructor
  · exact hasSum_le (fun i => (abs_le.mp (bound i)).1) total.neg delta
  · exact hasSum_le (fun i => (abs_le.mp (bound i)).2) delta total

-- A bounded sequence cannot drift by a fixed positive amount at every step.
private theorem fwdDrift (x : ℕ → ℝ) (a d C : ℝ) (hx : ∀ k, |x k| ≤ a)
    (step : ∀ k, |(x (k+1) - x k) - d| ≤ C) : |d| ≤ C := by
  have h (n : ℕ) : |x n - x 0 - (n : ℝ) * d| ≤ n * C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul,
        show x (n+1) - x 0 - ((n : ℝ) * d + d) =
          x n - x 0 - (n : ℝ) * d + ((x (n+1) - x n) - d) by ring]
      exact (abs_add_le _ _).trans (add_le_add ih (step n))
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt ((a+a) / (|d|-C))
  have lt := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  have bound : |(n : ℝ) * d| ≤ a + a + n * C := by
    rw [show (n : ℝ)*d = x n - x 0 - (x n - x 0 - (n : ℝ)*d) by ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hx n) (hx 0))) (h n))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at bound
  linarith only [lt,bound]

private theorem forward (t : ℝ) (ht : 0 < t) (ht' : t < 1) (A : ℝ) (hA : 0 ≤ A)
    (err : ∀ k z : ℕ, 1 ≤ k → z % 3 ≠ 0 → |H t k z - a t z| ≤ A)
    (S : Finset ℕ) (hs : ∀ z ∈ S, z % 3 ≠ 0) (w : ℕ → ℝ)
    (hw : ∀ z ∈ S, 0 ≤ w z) (norm : (∑ z ∈ S, w z) = 1) :
    |dot S w (fun z => P t (a t) z - a t z)| ≤ A * cost t S w := by
  let x (k : ℕ) := dot S w (H t (k+1)) - dot S w (a t)
  apply fwdDrift x A
  · intro k
    unfold x dot
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ z ∈ S, |w z * H t (k+1) z - w z * a t z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ S, w z * A := by
        apply sum_le_sum
        intro z hz
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw z hz)]
        exact mul_le_mul_of_nonneg_left (err _ _ (by omega) (hs _ hz)) (hw z hz)
      _ = A := by rw [← sum_mul, norm, one_mul]
  · intro k
    have h := fwdDiff t ht ht' S hs w hw (H t (k+1)) (a t) (hBound t ht ht' (k+1))
      (aBound t ht ht') A hA (fun z hz => err _ z (by omega) hz)
    have nxt : H t (k+1+1) = P t (H t (k+1)) := by
      funext z
      unfold H
      rw [Function.iterate_succ_apply']
    have d : dot S w (fun z => P t (a t) z - a t z) = dot S w (P t (a t)) - dot S w (a t) := by
      simp only [dot, mul_sub, sum_sub_distrib]
    unfold x
    rw [nxt, d]
    convert h using 2
    ring


-- Finite truncations preserve the inequality w ≤ point mass + transported w.
private def Oc (t : ℝ) (z : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  Legal S w ∧ ∀ i ∈ S, w i ≤ (if i = z then 1 else 0) + push t S w i

private def liftW (t : ℝ) (z : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  (if i = z then 1 else 0) + push t S w i

private def truncS (R : Finset ℕ) := R.filter (fun i => i % 3 ≠ 0)

private theorem liftOc (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ)
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : Oc t z S w) :
    ∀ᶠ R : Finset ℕ in atTop, Oc t z (truncS R) (liftW t z S w) := by
  apply (eventually_ge_atTop S).mono
  intro R hR
  have sub : S ⊆ truncS R := fun i hi => mem_filter.mpr ⟨hR hi,hw.1.1 i hi⟩
  have lp (i) : 0 ≤ liftW t z S w i :=
    by
      have h := pushPos t ht ht' S w hw.1.2 i
      unfold liftW
      split <;> linarith only [h]
  refine ⟨⟨fun i hi => (mem_filter.mp hi).2,fun i _ => lp i⟩,fun u _ => ?_⟩
  unfold liftW
  refine add_le_add le_rfl ?_
  calc
    push t S w u ≤ ∑ i ∈ S, liftW t z S w i * row t i u :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw.2 i hi) (rowPos t ht ht' i u)
    _ ≤ push t (truncS R) (liftW t z S w) u :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => mul_nonneg (lp i) (rowPos t ht ht' i u))

private theorem liftLimit (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℕ) (hz : z % 3 ≠ 0)
    (S : Finset ℕ) (w f : ℕ → ℝ) (hf : B f) :
    Tendsto (fun R => dot (truncS R) (liftW t z S w) f) atTop
      (nhds (f z + dot S w (P t f))) := by
  have step : HasSum (fun u => liftW t z S w u * f u) (f z + dot S w (P t f)) := by
    refine ((hasSum_ite_eq z (f z)).add (dual t ht ht' S w f hf)).congr_fun ?_
    intro u
    by_cases he : u = z <;> simp [liftW,add_mul,he]
  apply step.congr'
  apply Eventually.of_forall
  intro R
  symm
  apply sum_filter_of_ne
  intro i _ h
  by_contra hn
  have e : i % 3 = 0 := by omega
  have ne : i ≠ z := by omega
  exact h (by simp [liftW,ne,pushZero t S w i e])

private theorem cost_le (t : ℝ) (z : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : Oc t z S w) : cost t S w ≤ 2 + dot S w (H t 1) - dot S w (H t 0) := by
  have b : (∑ i ∈ S, w i) ≤ 1 + ∑ i ∈ S, min (w i) (push t S w i) := by
    calc
      _ ≤ ∑ i ∈ S, ((if i = z then (1:ℝ) else 0) + min (w i) (push t S w i)) := by
        apply sum_le_sum
        intro i hi
        have := hw.2 i hi
        rw [← min_add_add_left]
        exact le_min (le_add_of_nonneg_left (by split <;> norm_num)) this
      _ ≤ _ := by
        rw [sum_add_distrib, sum_ite_eq']
        split <;> linarith
  have e : dot S w (H t 0) = ∑ i ∈ S, w i := by simp [dot,H]
  unfold cost
  linarith only [b,e]

private def G (t : ℝ) (k : ℕ) := (P t)^[k] (a t)
private theorem gBound (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k : ℕ) : B (G t k) := by
  induction k with
  | zero => exact aBound t ht ht'
  | succ k ih =>
    rw [G,Function.iterate_succ_apply']
    exact imageB t ht ht' _ ih
private theorem gStep (t : ℝ) (k : ℕ) : P t (G t k) = G t (k+1) :=
  (Function.iterate_succ_apply' (P t) k (a t)).symm
private theorem hStep (t : ℝ) (k : ℕ) : P t (H t k) = H t (k+1) :=
  (Function.iterate_succ_apply' (P t) k (fun _ : ℕ => (1 : ℝ))).symm


-- Test each finite truncation of a lifted measure, and pass to the limit
-- for four fixed bounded functions. This avoids any uniform tail estimate.
private theorem iterateTest (t : ℝ) (ht : 0 < t) (ht' : t < 1) (A : ℝ) (ha : 0 ≤ A)
    (hyp : Ineq t A) (z : ℕ) (hz : z % 3 ≠ 0) (k : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : Oc t z S w) :
    |G t k z - a t z + (dot S w (G t (k+1)) - dot S w (G t k))| ≤
      A * (1 + H t k z + (dot S w (H t (k+1)) - dot S w (H t k))) := by
  induction k generalizing S w with
  | zero =>
    have b := (extend t A hyp S w hw.1).trans
      (mul_le_mul_of_nonneg_left (cost_le t z S w hw) ha)
    have g0 : G t 0 = a t := rfl
    have g1 : G t 1 = P t (a t) := rfl
    have u0 : H t 0 z = 1 := rfl
    rw [g0,g1,u0,sub_self,zero_add]
    have sub : dot S w (P t (a t)) - dot S w (a t) =
        dot S w (fun i => P t (a t) i - a t i) := by
      simp only [dot,mul_sub,sum_sub_distrib]
    rw [sub,show (1:ℝ)+1 = 2 by norm_num, ← add_sub_assoc]
    exact b
  | succ k ih =>
    have r (j : ℕ) := liftLimit t ht ht' z hz S w _ (gBound t ht ht' j)
    have h (j : ℕ) := liftLimit t ht ht' z hz S w _ (hBound t ht ht' j)
    have left := (((r (k+1)).sub (r k)).const_add (G t k z - a t z)).abs
    have right := (((h (k+1)).sub (h k)).const_add (1 + H t k z)).const_mul A
    have b := le_of_tendsto_of_tendsto left right
      ((liftOc t ht ht' z S w hw).mono (fun R hR => ih _ _ hR))
    simp only [gStep,hStep] at b
    convert b using 2 <;> ring

private theorem estimateG (t : ℝ) (ht : 0 < t) (ht' : t < 1) (A : ℝ) (ha : 0 ≤ A)
    (hyp : Ineq t A) (z : ℕ) (hz : z % 3 ≠ 0) (k : ℕ) :
    |G t k z - a t z| ≤ A * (1 + H t k z) := by
  have empty : Oc t z ∅ (fun _ => 0) := by simp [Oc,Legal]
  simpa [dot] using iterateTest t ht ht' A ha hyp z hz k ∅ _ empty


-- The row is nonnegative and places no mass on multiples of three.
-- Transporting the first-step error therefore costs D times the row mass.
private theorem propagate (t : ℝ) (ht : 0 < t) (ht' : t < 1) (D : ℝ) (_hD : 0 ≤ D)
    (hi : ∀ z : ℕ, z % 3 ≠ 0 → |H t 1 z - a t z| ≤ D)
    (k z : ℕ) (hz : z % 3 ≠ 0) :
    |H t (k+1) z - G t k z| ≤ D * H t k z := by
  induction k generalizing z with
  | zero =>
    change |H t 1 z - a t z| ≤ D * 1
    rw [mul_one]
    exact hi z hz
  | succ k ih =>
    have err := (action t ht ht' z _ (hBound t ht ht' (k+1))).sub
      (action t ht ht' z _ (gBound t ht ht' k))
    have mass := (action t ht ht' z _ (hBound t ht ht' k)).mul_left D
    rw [hStep, gStep] at err
    rw [hStep] at mass
    have bound (u : ℕ) :
        |row t z u * H t (k+1) u - row t z u * G t k u| ≤ D * (row t z u * H t k u) := by
      by_cases hu : u % 3 = 0
      · simp [rowZero t z u hu]
      have hp := rowPos t ht ht' z u
      rw [← mul_sub, abs_mul, abs_of_nonneg hp, mul_left_comm D]
      exact mul_le_mul_of_nonneg_left (ih u hu) hp
    apply abs_le.mpr
    exact ⟨hasSum_le (fun u => (abs_le.mp (bound u)).1) mass.neg err,
      hasSum_le (fun u => (abs_le.mp (bound u)).2) err mass⟩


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

end
end ProbeProof

open ProbeProof in
set_option maxHeartbeats 800000 in
theorem Conjectures.Collatz.InverseFiniteProbes : (by
  classical
  exact (let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; let P : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t f z => 3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0); let H : ℝ → ℕ → ℕ → ℝ := fun t k z => ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z; let a : ℝ → ℕ → ℝ := fun t z => 1 + (1-t) * g z; ((∃ t₀ K : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ 0 < K ∧ ∀ t : ℝ, t₀ < t → t < 1 → ∀ k z : ℕ, 1 ≤ k → z % 3 ≠ 0 → |H t k z - a t z| ≤ K * (1-t) ^ 2) ↔ (∃ τ C : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < C ∧ ∀ t : ℝ, τ < t → t < 1 → ∀ S : Finset ℕ, (∀ z ∈ S, z % 3 ≠ 0) → ∀ w : ℕ → ℝ, (∀ z ∈ S, 0 ≤ w z) → (∑ z ∈ S, w z) = 1 → let b : ℕ → ℝ := fun u => ∑ z ∈ S, w z * P t (fun i => if i = u then 1 else 0) z; let D : ℝ := 1 + (∑ z ∈ S, w z * H t 1 z) - 2 * (∑ u ∈ S, min (w u) (b u)); |∑ z ∈ S, w z * (P t (a t) z - a t z)| ≤ C * (1-t) ^ 2 * D)))) := by
  intro g' P' H' a'
  constructor
  · rintro ⟨u,K,hu,hu',hk,e⟩
    refine ⟨u,K,hu,hu',hk,?_⟩
    intro t ht ht' S hs w hw norm
    have v := forward t (hu.trans ht) ht' (K * (1-t)^2) (by positivity)
      (e t ht ht') S hs w hw norm
    unfold cost at v
    rw [norm] at v
    exact v
  · rintro ⟨u,C,hu,hu',hc,e⟩
    obtain ⟨D,hd,D1⟩ := first
    obtain ⟨M,hm,hM⟩ := uniform
    let v := max u (1 - 1 / (2 * (C+D)))
    have hv : 0 < v := hu.trans_le (le_max_left _ _)
    have hv' : v < 1 := max_lt hu' (sub_lt_self _ (by positivity))
    refine ⟨v, C + (C+D)*(2*M+1), hv, hv', by positivity, ?_⟩
    intro t ht ht' k z hk hz
    have tu : u < t := lt_of_le_of_lt (le_max_left _ _) ht
    have tp := hu.trans tu
    have tq := sub_pos.mpr ht'
    have small : (C+D)*(1-t)^2 ≤ 1/2 := by
      have eq : 1 - 1 / (2 * (C+D)) < t := lt_of_le_of_lt (le_max_right _ _) ht
      have bd := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*(C+D))).mp
        (by linarith only [eq] : 1-t < 1 / (2*(C+D)))
      have le : (1-t)^2 ≤ 1-t := by nlinarith
      linarith only [bd,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ C+D)]
    have hyp : Ineq t (C*(1-t)^2) := by
      intro S w legal norm
      unfold cost
      rw [norm]
      exact e t tu ht' S legal.1 w legal.2 norm
    have step (j : ℕ) (hj : H t j z ≤ 2*M+1) :
        H t (j+1) z ≤ 2*M+1 ∧
        |H t (j+1) z - a t z| ≤ (C+(C+D)*(2*M+1))*(1-t)^2 := by
      apply bootstrap M C D (1-t) hm hc hd tq small _ _ (hM t tp ht' z) hj
      have r := estimateG t tp ht' _ (by positivity) hyp z hz j
      have d := propagate t tp ht' (D*(1-t)^2) (by positivity) (D1 t tp ht') j z hz
      refine (abs_sub_le _ (G t j z) _).trans ((add_le_add d r).trans ?_)
      exact le_of_eq (by ring)
    have bound (j : ℕ) : H t j z ≤ 2*M+1 := by
      induction j with
      | zero => change (1:ℝ) ≤ _; linarith only [hm]
      | succ j ih => exact (step j ih).1
    cases k with
    | zero => omega
    | succ j => exact (step j (bound j)).2
