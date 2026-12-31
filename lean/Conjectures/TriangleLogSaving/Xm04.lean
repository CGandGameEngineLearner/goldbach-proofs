import Mathlib

namespace XM1348
open MeasureTheory

noncomputable def box {n : ℕ} (y c : Fin n → ℝ) (r x : ℝ) :=
  ∑ i : Fin n, Set.indicator (Set.Ico (y i) (y i + r)) (fun _ => c i) x

private theorem width (a b r : ℝ) (hr : 0 < r) :
    max (min (a+r) (b+r) - max a b) 0 = r * max 0 (1 - |a-b|/r) := by
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero, max_comm, mul_sub, mul_one,
    mul_div_cancel₀ _ hr.ne']
  rcases le_total a b with h | h
  · rw [min_eq_left (add_le_add_left h r), max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring_nf
  · rw [min_eq_right (add_le_add_left h r), max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring_nf

theorem mass {n : ℕ} (y c : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun x => box y c r x ^ 2) ∧
    (∫ x : ℝ, box y c r x ^ 2) = r *
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * max 0 (1 - |y i - y j|/r)) := by
  let I (i : Fin n) := Set.Ico (y i) (y i + r)
  let F (i j : Fin n) := (I i ∩ I j).indicator (fun _ => c i * c j)
  have hF (i j : Fin n) : Integrable (F i j) := by
    unfold F I
    rw [Set.Ico_inter_Ico, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hS (i : Fin n) : Integrable (fun x => ∑ j : Fin n, F i j x) :=
    integrable_finsetSum _ (fun j _ => hF i j)
  have eq (x : ℝ) : box y c r x ^ 2 = ∑ i, ∑ j, F i j x := by
    rw [sq, box, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold F I
    simp only [Set.indicator, Set.mem_inter_iff]
    split_ifs <;> simp_all
  simp_rw [eq]
  refine ⟨integrable_finsetSum _ (fun i _ => hS i), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => hS i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hF i j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold F I
  rw [Set.Ico_inter_Ico,integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico,smul_eq_mul,width _ _ _ hr]
  ring

end XM1348


namespace XM1348
open MeasureTheory


set_option maxHeartbeats 1000000 in
theorem point {n : ℕ} (y c : Fin n → ℝ) (α β : ℕ → ℝ) (C : ℝ)
    (hn : ∀ k, 0 ≤ α k ∧ 0 ≤ β k)
    (he : ∀ k : ℕ, 1 ≤ k → k ≤ n → α k + β k = 2 * C)
    (hi : ∀ k l : ℕ, 1 ≤ k → k < l → l ≤ n →
      ∀ u v : ℝ, 2*u*v ≤ α k * u^2 + β l * v^2)
    (hm : Integrable (fun x => box y c (1/2) x ^ 2)) :
    ∃ w : ℝ → ℝ, Integrable w ∧ ∀ x, (box y c 1 x)^2 ≤
      (1+2*C) * (box y c (1/2) (x-1/2))^2 + (box y c (1/2) x)^2 + w x - w (x-1/2) := by
  classical
  let I (x : ℝ) := Finset.univ.filter (fun i => y i ≤ x)
  let r (x : ℝ) := (I x).card
  let s := box y c (1/2)
  have le (x : ℝ) : r x ≤ n := by
    simpa using (Finset.card_le_univ (I x))
  have mr : Measurable r := by
    have e : r = fun x : ℝ => ∑ i : Fin n, if y i ≤ x then (1 : ℕ) else 0 := by
      funext x
      simp [r,I,Finset.sum_boole]
    rw [e]
    apply Finset.measurable_fun_sum
    intro i _
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  let w (x : ℝ) := β (r x) * s x ^ 2
  have hw : Integrable w := by
    let z (k : ℕ) := (r ⁻¹' {k}).indicator (fun x => β k * s x ^ 2)
    have hz (k : ℕ) : Integrable (z k) :=
      (hm.const_mul (β k)).indicator (mr (measurableSet_singleton k))
    have ew : w = fun x => ∑ k ∈ Finset.range (n+1), z k x := by
      funext x
      rw [Finset.sum_eq_single_of_mem (r x) (Finset.mem_range.mpr (Nat.lt_succ_of_le (le x)))]
      · simp [z,w]
      intro k _ hk
      simp [z,Ne.symm hk]
    rw [ew]
    exact integrable_finsetSum _ (fun k _ => hz k)
  have lt (x : ℝ) (h : s x ≠ 0) : r (x-1/2) < r x := by
    apply Finset.card_lt_card
    refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Finset.mem_filter.mp hi).2 (by linarith)⟩, ?_⟩
    intro hs
    apply h
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    intro hx
    have hle := (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i,hx.1⟩))).2
    linarith [hx.2]
  have split (x : ℝ) : box y c 1 x = s (x-1/2) + s x := by
    unfold s box
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Set.indicator,Set.mem_Ico]
    split_ifs <;> try simp
    all_goals exfalso; grind
  refine ⟨w,hw,?_⟩
  intro x
  rw [split]
  change (s (x-1/2) + s x)^2 ≤ (1+2*C) * s (x-1/2)^2 + s x ^ 2 +
    β (r x) * s x ^ 2 - β (r (x-1/2)) * s (x-1/2)^2
  by_cases hx : s (x-1/2) = 0
  · simp only [hx,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (hn _).2 (sq_nonneg _))
  have hp : 1 ≤ r (x-1/2) := by have := lt (x-1/2) hx; omega
  have eb := he _ hp (le _)
  have hcross : 2 * s (x-1/2) * s x ≤ α (r (x-1/2)) * s (x-1/2)^2 + β (r x) * s x ^ 2 := by
    by_cases hy : s x = 0
    · simp only [hy,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      exact mul_nonneg (hn _).1 (sq_nonneg _)
    · exact hi _ _ hp (lt _ hy) (le _) _ _
  nlinarith only [hcross,congrArg (fun a => a * s (x-1/2) ^ 2) eb]
end XM1348

namespace XM1348
open Real
private noncomputable def th (n : ℕ) : ℝ := Real.pi / ((n:ℝ)+1)
private noncomputable def sn (n k : ℕ) : ℝ := Real.sin ((k:ℝ) * th n)
private theorem last (n : ℕ) : sn n (n+1) = 0 := by
  rw [sn, Nat.cast_add, Nat.cast_one, th, mul_div_cancel₀ _ (by positivity), Real.sin_pi]

private theorem pos (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) : 0 < sn n k := by
  have hp : 0 < th n := by unfold th; positivity
  apply Real.sin_pos_of_pos_of_lt_pi (by have h : 0 < k := hk; positivity)
  have hl : (k : ℝ) < (n : ℝ)+1 := by exact_mod_cast (show k < n+1 by omega)
  calc
    _ < ((n:ℝ)+1) * th n := mul_lt_mul_of_pos_right hl hp
    _ = _ := mul_div_cancel₀ _ (by positivity)

private theorem recursion (n k : ℕ) (hk : 1 ≤ k) :
    sn n (k+1) + sn n (k-1) = 2 * Real.cos (th n) * sn n k := by
  simp only [sn, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk, add_mul, sub_mul, one_mul,
    Real.sin_add, Real.sin_sub]
  ring

theorem weights (n : ℕ) (hn : 1 ≤ n) :
    ∃ α β : ℕ → ℝ, (∀ k, 0 ≤ α k ∧ 0 ≤ β k) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n → α k + β k = 2 * Real.cos (Real.pi / ((n:ℝ)+1))) ∧
      ∀ k l : ℕ, 1 ≤ k → k < l → l ≤ n → ∀ u v:ℝ,
        2*u*v ≤ α k * u^2 + β l * v^2 := by
  let α (k : ℕ) := if k ≤ n then sn n (k+1) / sn n k else 0
  let β (k : ℕ) := if k ≤ n then sn n (k-1) / sn n k else 0
  have nn (k : ℕ) (h : k ≤ n+1) : 0 ≤ sn n k := by
    by_cases h0 : k = 0
    · simp [sn,h0]
    by_cases h1 : k = n+1
    · rw [h1,last]
    exact (pos n k (by omega) (by omega)).le
  have monot (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : β i ≤ β j := by
    have hip := pos n i hi (by omega)
    have hjp := pos n j (by omega) hj
    simp only [β,ite_eq_left (show i ≤ n by omega), ite_eq_left hj]
    rw [div_le_div_iff₀ hip hjp, ← sub_nonneg]
    have ident : sn n (j-1) * sn n i - sn n (i-1) * sn n j = sn n 1 * sn n (j-i) := by
      simp only [sn, Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_sub hi,
        Nat.cast_sub hij, Nat.cast_one, sub_mul, one_mul, Real.sin_sub]
      ring
    rw [ident]
    exact mul_nonneg (pos n 1 le_rfl hn).le (nn _ (by omega))
  refine ⟨α,β,?_,?_,?_⟩
  · intro k
    by_cases h : k ≤ n
    · simp only [α,β,ite_eq_left h]
      exact ⟨div_nonneg (nn _ (by omega)) (nn _ (by omega)),
        div_nonneg (nn _ (by omega)) (nn _ (by omega))⟩
    · simp [α,β,h]
  · intro k hk h
    simp only [α,β,ite_eq_left h]
    rw [← add_div,recursion n k hk, mul_div_cancel_right₀ _ (pos n k hk h).ne']
    rfl
  · intro k l hk hl hn' u v
    refine le_trans ?_ (add_le_add_right
      (mul_le_mul_of_nonneg_right (monot (k+1) l (by omega) hl hn') (sq_nonneg v)) _)
    have hk0 := pos n k hk (by omega)
    have hk1 := pos n (k+1) (by omega) (by omega)
    simp only [α,β,ite_eq_left (show k ≤ n by omega), ite_eq_left (show k+1 ≤ n by omega),
      Nat.add_sub_cancel]
    field_simp
    nlinarith [sq_nonneg (sn n (k+1) * u - sn n k * v)]
end XM1348

namespace XM1348

private theorem delta (n k : ℕ) (hk : k ≤ n+1) :
    (∑ j : Fin n, if j.val+1 = k then sn n (j.val+1) else 0) = sn n k := by
  by_cases hl : 1 ≤ k ∧ k ≤ n
  · let j : Fin n := ⟨k-1,by omega⟩
    have hj : j.val+1 = k := Nat.sub_add_cancel hl.1
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [ite_eq_left hj,hj]
    · intro i _ hi
      simp only [ite_eq_right (show i.val+1 ≠ k by intro h; apply hi; ext; omega)]
  · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (show j.val+1 ≠ k by omega))]
    rcases (show k = 0 ∨ k = n+1 by omega) with h | h
    · simp [h,sn]
    · rw [h,last]

private theorem half (i j : ℕ) :
    max 0 (1 - |(i:ℝ)/2 - (j:ℝ)/2| / (1/2)) = if j = i then 1 else 0 := by
  split
  · subst j; norm_num
  · rename_i h
    apply max_eq_left
    rcases lt_or_gt_of_ne h with h | h
    · have hu : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i:ℝ)/2 - (j:ℝ)/2)]
    · have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [neg_le_abs ((i:ℝ)/2 - (j:ℝ)/2)]

private theorem whole (i j : ℕ) :
    max 0 (1 - |(i:ℝ)/2 - (j:ℝ)/2| / 1) =
      (if j = i then (1:ℝ) else 0) +
      ((if j+1 = i then (1:ℝ) else 0) + (if j+1 = i+2 then (1:ℝ) else 0)) / 2 := by
  by_cases h : j = i
  · subst j
    norm_num [show i+1 ≠ i by omega,show i+1 ≠ i+2 by omega]
  by_cases hl : j+1 = i
  · rw [ite_eq_right h,ite_eq_left hl,ite_eq_right (show j+1 ≠ i+2 by omega)]
    subst i
    push_cast
    rw [show ((j:ℝ)+1)/2 - j/2 = 1/2 by ring]
    norm_num
  by_cases hr : j+1 = i+2
  · rw [ite_eq_right h,ite_eq_right hl,ite_eq_left hr]
    have hj : j = i+1 := by omega
    rw [hj]
    push_cast
    rw [show (i:ℝ)/2 - (i+1)/2 = -(1/2) by ring]
    norm_num
  rw [ite_eq_right h,ite_eq_right hl,ite_eq_right hr,zero_add,zero_add,zero_div]
  apply max_eq_left
  rcases lt_or_gt_of_ne h with h | h
  · have hu : (j:ℝ)+2 ≤ i := by exact_mod_cast (show j+2 ≤ i by omega)
    linarith [le_abs_self ((i:ℝ)/2 - (j:ℝ)/2)]
  · have hu : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    linarith [neg_le_abs ((i:ℝ)/2 - (j:ℝ)/2)]

theorem sharp (n : ℕ) (hn : 1 ≤ n) :
    let Q := fun (y c : Fin n → ℝ) (r : ℝ) =>
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * max 0 (1 - |y i-y j|/r)
    let B := 1 + Real.cos (Real.pi / ((n:ℝ) + 1))
    ∃ y c : Fin n → ℝ, Function.Injective y ∧ 0 < Q y c (1/2) ∧
      Q y c 1 = B * Q y c (1/2) := by
  intro Q B
  let y (i : Fin n) := (i.val : ℝ)/2
  let c (i : Fin n) := sn n (i.val+1)
  have diag : Q y c (1/2) = ∑ i, c i * c i := by
    unfold Q y
    simp only [half, mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine ⟨y,c,?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ) = j.val by unfold y at h; linarith)
  · rw [diag]
    exact Finset.sum_pos (fun i _ => mul_self_pos.mpr (pos n (i.val+1) (by omega)
      (by omega)).ne') ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  · rw [diag,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq (j : Fin n) :
        c i * c j * max 0 (1 - |y i-y j| / 1) =
        (if j = i then c i * c i else 0) + (c i / 2) *
         ((if j.val+1 = i.val then sn n (j.val+1) else 0) +
          (if j.val+1 = i.val+2 then sn n (j.val+1) else 0)) := by
      unfold y
      simp only [whole,Fin.val_inj]
      by_cases h : j = i
      · subst j; simp
      simp only [ite_eq_right h, c]
      split_ifs <;> ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      ← Finset.mul_sum, Finset.sum_add_distrib, delta n i.val (by omega),
      delta n (i.val+2) (by omega)]
    have r := recursion n (i.val+1) (by omega)
    rw [Nat.add_sub_cancel] at r
    change c i * c i + c i / 2 * (sn n i.val + sn n (i.val+2)) =
      (1 + Real.cos (th n)) * (c i * c i)
    rw [add_comm (sn n i.val), r]
    unfold c
    ring
end XM1348

open MeasureTheory in
theorem XM1348.total (f g w : ℝ → ℝ) (C A B : ℝ) (hf : Integrable f)
    (hg : Integrable g) (hw : Integrable w)
    (hp : ∀ x, f x ≤ (1+2*C) * g (x-1/2) + g x + w x - w (x-1/2))
    (ha : (∫ x, f x) = 1 * A) (hb : (∫ x, g x) = 1/2 * B) : A ≤ (1+C)*B := by
  have hg' := (hg.comp_sub_right (1/2)).const_mul (1+2*C)
  have hw' := hw.comp_sub_right (1/2)
  have h := integral_mono hf (((hg'.add hg).add hw).sub hw') hp
  erw [integral_sub ((hg'.add hg).add hw) hw',integral_add (hg'.add hg) hw,
    integral_add hg' hg,integral_const_mul,integral_sub_right_eq_self,
    integral_sub_right_eq_self,ha,hb] at h
  linarith

set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Xm04 : (∀ n : ℕ, 1 ≤ n →
let Q := fun (y c : Fin n → ℝ) (r : ℝ) =>
  ∑ i : Fin n, ∑ j : Fin n, c i * c j * max 0 (1 - |y i-y j|/r)
let B := 1 + Real.cos (Real.pi / ((n:ℝ) + 1))
(∀ y c : Fin n → ℝ, Function.Injective y → Q y c 1 ≤ B * Q y c (1/2)) ∧
(∃ y c : Fin n → ℝ, Function.Injective y ∧ 0 < Q y c (1/2) ∧
  Q y c 1 = B * Q y c (1/2))) := by
  intro n hn Q B
  refine ⟨?_, XM1348.sharp n hn⟩
  intro y c _
  obtain ⟨α,β,hp,he,hi⟩ := XM1348.weights n hn
  obtain ⟨hf,ha⟩ := XM1348.mass y c 1 (by norm_num)
  obtain ⟨hg,hb⟩ := XM1348.mass y c (1/2) (by norm_num)
  obtain ⟨w,hw,hpt⟩ := XM1348.point y c α β _ hp he hi hg
  exact XM1348.total (fun x => XM1348.box y c 1 x ^ 2) (fun x => XM1348.box y c (1/2) x ^ 2)
    w (Real.cos (Real.pi / ((n:ℝ)+1))) (Q y c 1) (Q y c (1/2)) hf hg hw hpt ha hb

