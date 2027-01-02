import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.SpinSpace

namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

open scoped Classical Matrix
open Filter Topology
noncomputable section

def topZ (G : Board) (t b : ℝ) :=
  ∑ p ∈ Finset.range (V G / 2 + 1), Real.exp (-b * (p : ℝ)) * W G t p

def grand (G : Board) (t b : ℝ) :=
  ∑ p ∈ Finset.range (V G + 1), Real.exp (-b * (p : ℝ)) * bg G t (fix p)

def normalized (G : Board) (t : ℝ) := Z G t / ((V G : ℝ) + 1)

theorem topZ_pos (G : Board) (t b : ℝ) : 0 < topZ G t b := by
  refine Finset.sum_pos (fun p hp => mul_pos (Real.exp_pos _) (W_pos ?_ t))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hp
  omega

theorem normalized_pos (G : Board) (t : ℝ) : 0 < normalized G t := by
  unfold normalized
  rw [Z_multiplicity]
  apply div_pos _ (by positivity)
  refine Finset.sum_pos (fun p hp => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hp
  have h : 2 * p ≤ V G := by omega
  have h' : 2 * (p : ℝ) ≤ V G := by exact_mod_cast h
  exact mul_pos (by linarith) (W_pos h t)

theorem normalized_le (G : Board) (t : ℝ) : normalized G t ≤ topZ G t 0 := by
  unfold normalized topZ
  rw [Z_multiplicity, div_le_iff₀ (by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_range] at hp
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_comm (W G t p)]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) p])
    (W_pos (by omega) t).le

theorem topZ_zero (G : Board) (t : ℝ) : topZ G t 0 = bg G t (fix (V G / 2)) := by
  simp [sector_sum, topZ]

theorem topZ_le_normalized (G : Board) (t : ℝ) {b : ℝ} (hb : 0 < b) :
    topZ G t b ≤ (1 + 2 / b) * normalized G t := by
  unfold topZ normalized
  rw [Z_multiplicity, ← mul_div_assoc, le_div_iff₀ (by positivity), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_range] at hp
  have h : 2 * p ≤ V G := by omega
  have hv : 2 * (p : ℝ) ≤ V G := by exact_mod_cast h
  have hfac : (V G : ℝ) + 1 ≤ (1 + 2 / b) * ((V G : ℝ) - 2 * p + 1) *
      Real.exp (b * p) := by
    calc
      _ ≤ (1 + 2 * (p : ℝ)) * ((V G : ℝ) - 2 * p + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr hv)]
      _ ≤ ((1 + 2 / b) * Real.exp (b * p)) * ((V G : ℝ) - 2 * p + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b * p))
          (by positivity : (0 : ℝ) ≤ 1 + 2 / b))
        field_simp
        nlinarith [mul_nonneg (sq_nonneg b) (Nat.cast_nonneg (α := ℝ) p)]
      _ = _ := by ring
  rw [neg_mul, Real.exp_neg, mul_right_comm, inv_mul_eq_div, ← mul_assoc (1 + 2 / b)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.exp_pos _)).mpr hfac) (W_pos h t).le

theorem topZ_le_grand (G : Board) (t b : ℝ) : topZ G t b ≤ grand G t b := by
  have hm (m : ℕ) (h : m ≤ V G) : 0 ≤ bg G t (fix m) := by
    rw [sector_sym G t h]
    refine Finset.sum_nonneg fun p hp => ?_
    rw [Finset.mem_range] at hp
    split
    · exact (W_pos (by omega) t).le
    · exact le_rfl
  refine le_trans (b := ∑ m ∈ Finset.range (V G / 2 + 1),
    Real.exp (-b * (m : ℝ)) * bg G t (fix m)) ?_ ?_
  · refine Finset.sum_le_sum fun m hm' => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Finset.mem_range] at hm'
    unfold W
    apply sub_le_self
    split
    · exact le_rfl
    · exact hm _ (by omega)
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro m hm' _
    rw [Finset.mem_range] at hm'
    exact mul_nonneg (Real.exp_pos _).le (hm _ (by omega))

theorem grand_pos (G : Board) (t b : ℝ) : 0 < grand G t b :=
  (topZ_pos G t b).trans_le (topZ_le_grand G t b)

private theorem exp_tail_bound {b : ℝ} (hb : 0 < b) (n p : ℕ) :
    (∑ m ∈ Finset.range (n + 1), if p ≤ m ∧ p ≤ n - m then Real.exp (-b * (m : ℝ)) else 0) ≤
      Real.exp (-b * p) * (1 - Real.exp (-b))⁻¹ := by
  let r := Real.exp (-b)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := hasSum_geometric_of_lt_one (Real.exp_pos (-b)).le hr
  rw [← Finset.sum_filter]
  let S := (Finset.range (n + 1)).filter fun m => p ≤ m ∧ p ≤ n - m
  calc
    _ = ∑ i ∈ S.image (fun m => m - p), Real.exp (-b * p) * r ^ i := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmp := (Finset.mem_filter.mp hm).2.1
        unfold r
        rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hmp]
        congr 1
        ring
      · intro x hx y hy he
        have h1 := (Finset.mem_filter.mp hx).2.1
        have h2 := (Finset.mem_filter.mp hy).2.1
        dsimp at he
        omega
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (h.summable.sum_le_tsum _ (fun i _ => pow_nonneg (Real.exp_pos _).le _)).trans_eq h.tsum_eq

theorem grand_le_topZ (G : Board) (t : ℝ) {b : ℝ} (hb : 0 < b) :
    grand G t b ≤ topZ G t b * (1 - Real.exp (-b))⁻¹ := by
  unfold grand topZ
  have he (m : ℕ) (hm : m ∈ Finset.range (V G + 1)) :
      Real.exp (-b * (m : ℝ)) * bg G t (fix m) =
        ∑ p ∈ Finset.range (V G / 2 + 1),
          (if p ≤ m ∧ p ≤ V G - m then Real.exp (-b * m) else 0) * W G t p := by
    rw [sector_sym G t (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split <;> simp
  rw [Finset.sum_congr rfl he, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [← Finset.sum_mul, mul_right_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (exp_tail_bound hb _ _) (W_pos (by omega) t).le

/-! Complete-graph comparison on a sector. -/

def Comparison (G : Board) (K : ℝ) : Prop :=
  ∀ (p : ℕ) (v : HSec G p → ℝ),
    (∑ x : X G, ∑ y : X G, ∑ A : HSec G p,
      (v (permAction (Equiv.swap x y) A) - v A)^2) ≤
        2 * K * V G * dotProduct v (HMat G p *ᵥ v)

theorem Comparison.gap {G : Board} {K : ℝ} (hc : Comparison G K)
    {p : ℕ} (hp : 2 * p ≤ V G) (i : Fin (kDim G p)) (hK : 0 ≤ K) :
    (p : ℝ) ≤ K * kEval G p i := by
  cases p with
  | zero =>
    rw [Nat.cast_zero]
    exact mul_nonneg hK (kEval_nonneg _ _ _)
  | succ q =>
    let v := (kBasis G (q + 1) i).1.ofLp
    have hv : Sp G q v = 0 := by
      rcases (kBasis G (q + 1) i).2 with ⟨ψ, hψ, heq⟩
      have : v = ψ := congr_arg WithLp.ofLp heq.symm
      rw [this]
      exact hψ
    have hn : dotProduct v v = 1 := by
      unfold v
      rw [← euc_norm_sq_eq_dot, show ‖(kBasis G (q + 1) i).1‖ = ‖kBasis G (q + 1) i‖ from rfl,
        (kBasis G (q + 1)).orthonormal.1 i]
      norm_num
    have hs := hc _ v
    rw [sum_swap_complete_eq, hv, dotProduct_zero, hn, mul_one, sub_zero,
        show HMat G (q+1) *ᵥ v = kEval G (q+1) i • v from HK_kBasis _ _ _,
        dotProduct_smul, smul_eq_mul, hn, mul_one] at hs
    have hsize : 2 * ((q : ℝ) + 1) ≤ V G := by exact_mod_cast hp
    have hpos : (0 : ℝ) < V G := by exact_mod_cast (by omega : 0 < V G)
    apply le_of_mul_le_mul_left _ hpos
    push_cast at hs ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsize (show 0 ≤ (q : ℝ) + 1 by positivity)]

theorem Comparison.shift {G : Board} {K : ℝ} (hc : Comparison G K) (hK : 0 < K)
    {s t a : ℝ} (ha : 0 ≤ a) (hst : s + K * a ≤ t) (b : ℝ) :
    topZ G t b ≤ topZ G s (b + a) := by
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_range] at hp
  have h : 2 * p ≤ V G := by omega
  rw [W_eq_sum_kEval _ _ h, W_eq_sum_kEval _ _ h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (hc.gap h i hK.le) ha,
    mul_le_mul_of_nonneg_right hst (kEval_nonneg G p i)]

theorem Comparison.tail {G : Board} {K : ℝ} (hc : Comparison G K) (hK : 0 < K)
    {s t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hst : s + K * a ≤ t) (P : ℕ) :
    (∑ p ∈ (Finset.range (V G / 2 + 1)).filter (P < ·),
        Real.exp (-b * p) * W G t p) ≤ Real.exp (-a * P) * topZ G s 0 := by
  have h := hc.shift hK ha hst (-a)
  rw [neg_add_cancel] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  unfold topZ
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (P < ·) (Finset.range (V G / 2 + 1)))
    (fun i hi _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (W_pos (by rw [Finset.mem_range] at hi; omega) t).le)))
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (W_pos (by omega) t).le
  rw [Real.exp_le_exp]
  have hm : (P : ℝ) ≤ p := by exact_mod_cast hp.2.le
  nlinarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) p)]

section Paths
variable {G : Board} {p : ℕ}

def jump (v : HSec G p → ℝ) (x y : X G) : ℝ :=
  ‖toEuc G p (fun A => v (permAction (Equiv.swap x y) A) - v A)‖

lemma jump_nn (v : HSec G p → ℝ) (x y : X G) : 0 ≤ jump v x y := norm_nonneg _

lemma jump_sq (v : HSec G p → ℝ) (x y : X G) :
    jump v x y ^ 2 = ∑ A, (v (permAction (Equiv.swap x y) A) - v A)^2 := by
  rw [jump, euc_norm_sq_eq_dot]
  simp [dotProduct, sq]

lemma jump_symm (v : HSec G p → ℝ) (x y : X G) : jump v x y = jump v y x := by
  unfold jump
  rw [Equiv.swap_comm]

lemma jump_self (v : HSec G p → ℝ) (x : X G) : jump v x x = 0 := by
  have h := jump_sq v x x
  simp only [show Equiv.swap x x = (1 : Equiv.Perm (X G)) from Equiv.swap_self x, permAction_one] at h
  simp at h
  exact h

private lemma norm_reindex (w : HSec G p → ℝ) (e : Equiv.Perm (HSec G p)) :
    ‖toEuc G p (w ∘ e)‖ = ‖toEuc G p w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [euc_norm_sq_eq_dot, toEuc_ofLp, dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma jump_step (v : HSec G p → ℝ) (x y z : X G) :
    jump v x z ≤ 2 * jump v x y + jump v y z := by
  by_cases hzx : z = x
  · subst z
    rw [jump_self]
    exact add_nonneg (mul_nonneg (by norm_num) (jump_nn _ _ _)) (jump_nn _ _ _)
  by_cases hzy : z = y
  · subst z
    linarith [jump_nn v x y, jump_nn v y y]
  let a : Equiv.Perm (HSec G p) := permAction (Equiv.swap y x)
  let b : Equiv.Perm (HSec G p) := permAction (Equiv.swap z y)
  let f : HSec G p → ℝ := fun A => v (a A) - v A
  let g : HSec G p → ℝ := fun A => v (b A) - v A
  have key (A : HSec G p) : a (b (a A)) = permAction (Equiv.swap x z) A := by
    unfold a b
    rw [← permAction_trans, ← permAction_trans]
    have e : (Equiv.swap y x).trans ((Equiv.swap z y).trans (Equiv.swap y x)) =
        Equiv.swap x z := Equiv.swap_mul_swap_mul_swap hzy hzx
    rw [e]
  have e : (fun A => v (permAction (Equiv.swap x z) A) - v A) =
      f ∘ (a.trans b) + g ∘ a + f := by
    ext A
    simp only [f, g, Function.comp_apply, Equiv.trans_apply, Pi.add_apply, key]
    ring
  rw [jump_symm v x y, jump_symm v y z]
  unfold jump
  rw [e, map_add, map_add]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_reindex, norm_reindex]
  unfold f g a b
  linarith

def nextSite {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

lemma jump_axis_aux {n : ℕ} (v : HSec G p → ℝ) (f : Fin n → X G)
    (z : X G) (i j : Fin n) (h : i ≤ j) :
    jump v (f i) z ≤
      2 * (∑ k ∈ Finset.Ico i j, jump v (f k) (f (nextSite k))) + jump v (f j) z ∧
    jump v (f j) z ≤
      2 * (∑ k ∈ Finset.Ico i j, jump v (f k) (f (nextSite k))) + jump v (f i) z := by
  cases n
  · exact Fin.elim0 i
  induction j using Fin.induction with
  | zero =>
    have e : i = 0 := le_antisymm h (Fin.zero_le _)
    subst i
    simp
  | succ j ih =>
    by_cases e : i = j.succ
    · subst i
      simp
    have h' : i ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h e ⊢
      omega
    have he : Finset.Ico i j.succ = insert j.castSucc (Finset.Ico i j.castSucc) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ico, Fin.le_def, Fin.lt_def, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc] at h' ⊢
      omega
    rw [he, Finset.sum_insert (by simp), show nextSite j.castSucc = j.succ by
      simp [nextSite, j.isLt]; rfl]
    obtain ⟨h1,h2⟩ := ih h'
    constructor
    · linarith [jump_step v (f j.castSucc) (f j.succ) z]
    · linarith [jump_step v (f j.succ) (f j.castSucc) z,
        jump_symm v (f j.succ) (f j.castSucc)]

lemma jump_axis {n : ℕ} (v : HSec G p → ℝ) (f : Fin n → X G) (i j : Fin n) (z : X G) :
    jump v (f i) z ≤ 2 * (∑ k, jump v (f k) (f (nextSite k))) + jump v (f j) z := by
  have ht (s : Finset (Fin n)) : ∑ k ∈ s, jump v (f k) (f (nextSite k)) ≤
      ∑ k, jump v (f k) (f (nextSite k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => jump_nn _ _ _)
  rcases le_total i j with h|h
  · linarith [(jump_axis_aux v f z i j h).1, ht (Finset.Ico i j)]
  · linarith [(jump_axis_aux v f z j i h).2, ht (Finset.Ico j i)]

lemma jump_segment {n : ℕ} (v : HSec G p → ℝ) (f : Fin n → X G)
    (i j : Fin n) (h : i ≤ j) :
    jump v (f i) (f j)^2 ≤ 4 * ((j.val - i.val : ℕ) : ℝ) *
      ∑ k ∈ Finset.Ico i j, jump v (f k) (f (nextSite k))^2 := by
  have ht := (jump_axis_aux v f (f j) i j h).1
  rw [jump_self, add_zero] at ht
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico i j) (fun _ => (1:ℝ))
    (fun k => jump v (f k) (f (nextSite k)))
  simp only [one_mul, one_pow, Finset.sum_const, Fin.card_Ico, nsmul_eq_mul, mul_one] at hs
  refine (pow_le_pow_left₀ (jump_nn _ _ _) ht 2).trans ?_
  rw [mul_pow, mul_assoc (4:ℝ)]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)

end Paths

abbrev Cell (a b c : ℕ) := Fin a × Fin b × Fin c

def stepX {a b c : ℕ} (x : Cell a b c) : Cell a b c := (nextSite x.1, x.2)

def stepY {a b c : ℕ} (x : Cell a b c) : Cell a b c := (x.1, nextSite x.2.1, x.2.2)

def stepZ {a b c : ℕ} (x : Cell a b c) : Cell a b c := (x.1, x.2.1, nextSite x.2.2)

def box (a b c : ℕ) : Board where
  site := Cell a b c
  finite := inferInstance
  dec := inferInstance
  size := a * b * c
  count := by simp [Cell, mul_assoc]
  neighbor e := ![stepX e.1, stepY e.1, stepZ e.1] e.2

section CellPaths

variable {G : Board} {p a b c : ℕ}

private lemma along {n : ℕ} (f : Fin n → ℝ) {L : ℝ} (hn : n ≤ L) :
    (∑ i, f i)^2 ≤ L * (∑ i, f i^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hn (by positivity))

private lemma path_three {x y z d : ℝ} (hd : 0 ≤ d) (h : d ≤ 2*x + (2*y + (2*z + 0))) :
    d^2 ≤ 12 * (x^2 + y^2 + z^2) := by
  nlinarith [pow_le_pow_left₀ hd h 2, sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]

private lemma box_path (f : Cell a b c ≃ X G) (v : HSec G p → ℝ)
    {L : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (x y : Cell a b c) :
    jump v (f x) (f y)^2 ≤ 12 * L *
      ((∑ i : Fin a, jump v (f (i,x.2)) (f (nextSite i,x.2)) ^ 2) +
       (∑ j : Fin b, jump v (f (y.1,j,x.2.2)) (f (y.1,nextSite j,x.2.2)) ^ 2) +
       (∑ k : Fin c, jump v (f (y.1,y.2.1,k)) (f (y.1,y.2.1,nextSite k)) ^ 2)) := by
  have e := (jump_axis v (fun i => f (i,x.2)) x.1 y.1 (f y)).trans
    (add_le_add_right ((jump_axis v (fun j => f (y.1,j,x.2.2)) x.2.1 y.2.1 (f y)).trans
    (add_le_add_right (jump_axis v (fun k => f (y.1,y.2.1,k)) x.2.2 y.2.2 (f y)) _)) _)
  rw [show f (y.1,y.2.1,y.2.2) = f y from rfl, jump_self] at e
  refine (path_three (jump_nn _ _ _) e).trans ?_
  rw [mul_assoc (12:ℝ) L, mul_add L, mul_add L]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (along _ ha) (along _ hb)) (along _ hc)) (by norm_num)

private lemma count_lines (u v w : Cell a b c → ℝ) :
    (∑ x : Cell a b c, ∑ y : Cell a b c, ((∑ i, u (i,x.2)) +
      (∑ j, v (y.1,j,x.2.2)) + (∑ k, w (y.1,y.2.1,k)))) =
      (Fintype.card (Cell a b c) : ℝ) *
        (a * (∑ x, u x) + b * (∑ x, v x) + c * (∑ x, w x)) := by
  let e : Equiv.Perm (Cell a b c × Cell a b c) :=
    { toFun := fun ⟨x,y⟩ => ((y.1,x.2),(x.1,y.2))
      invFun := fun ⟨x,y⟩ => ((y.1,x.2),(x.1,y.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have mix : (∑ x : Cell a b c, ∑ y : Cell a b c, ∑ j, v (y.1,j,x.2.2)) =
      ∑ x : Cell a b c, ∑ _y : Cell a b c, ∑ j, v (x.1,j,x.2.2) := by
    conv_lhs => rw [← Fintype.sum_prod_type']
    conv_rhs => rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp e (fun xy : Cell a b c × Cell a b c => ∑ j, v (xy.1.1,j,xy.1.2.2))
  have hu : (∑ x : Cell a b c, ∑ i, u (i,x.2)) = a * ∑ x, u x := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := u)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm]
  have hv : (∑ x : Cell a b c, ∑ j, v (x.1,j,x.2.2)) = b * ∑ x, v x := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
  have hw : (∑ y : Cell a b c, ∑ k, w (y.1,y.2.1,k)) = c * ∑ x, w x := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
  simp only [Finset.sum_add_distrib, mix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hu, hv, hw, mul_add]

end CellPaths

section ComparisonBox
variable {G : Board} {a b c : ℕ}

/-- A labelling of an open box retaining every internal edge. -/
structure Chart (G : Board) (a b c : ℕ) where
  map : Cell a b c ≃ X G
  first : ∀ x, stepX x = x ∨ map (stepX x) = tip (l := G) (map x, 0)
  second : ∀ x, stepY x = x ∨ map (stepY x) = tip (l := G) (map x, 1)
  third : ∀ x, stepZ x = x ∨ map (stepZ x) = tip (l := G) (map x, 2)

private lemma chart_energy (e : Chart G a b c) {p : ℕ} (v : HSec G p → ℝ) :
    (∑ x, jump v (e.map x) (e.map (stepX x))^2) +
    (∑ x, jump v (e.map x) (e.map (stepY x))^2) +
    (∑ x, jump v (e.map x) (e.map (stepZ x))^2) ≤
      4 * dotProduct v (HMat G p *ᵥ v) := by
  rw [quad_HMat, ← mul_assoc, show (4:ℝ) * (1/4) = 1 by norm_num, one_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← jump_sq]
  conv_rhs => rw [Fintype.sum_prod_type, ← Equiv.sum_comp e.map]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [Fin.sum_univ_three]
  have h (y : Cell a b c) (i : Fin 3) (he : y = x ∨ e.map y = tip (l := G) (e.map x, i)) :
      jump v (e.map x) (e.map y) ^ 2 ≤ jump v (e.map x) (tip (l := G) (e.map x,i)) ^ 2 := by
    rcases he with h|h
    · rw [h, jump_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [h]
  exact add_le_add (add_le_add (h _ _ (e.first x)) (h _ _ (e.second x))) (h _ _ (e.third x))

theorem Chart.compare (e : Chart G a b c) {L : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) :
    Comparison G (24 * L^2) := by
  intro p v
  have hL : 0 ≤ L := le_trans (Nat.cast_nonneg a) ha
  let f := e.map
  let u : Cell a b c → ℝ := fun x => jump v (f x) (f (stepX x))^2
  let w : Cell a b c → ℝ := fun x => jump v (f x) (f (stepY x))^2
  let z : Cell a b c → ℝ := fun x => jump v (f x) (f (stepZ x))^2
  have h0 : 0 ≤ ∑ x, u x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ ∑ x, w x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ x, z x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : a * (∑ x, u x) + b * (∑ x, w x) + c * (∑ x, z x) ≤
      L * (4 * dotProduct v (HMat G p *ᵥ v)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (chart_energy e v) hL)
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha h0)
      (mul_le_mul_of_nonneg_right hb h1)) (mul_le_mul_of_nonneg_right hc h2)
  simp_rw [← jump_sq]
  rw [← Equiv.sum_comp f]
  calc
    _ ≤ ∑ x : Cell a b c, ∑ y : Cell a b c, 12 * L *
        ((∑ i, u (i,x.2)) + (∑ j, w (y.1,j,x.2.2)) + (∑ k, z (y.1,y.2.1,k))) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Equiv.sum_comp f]
      exact Finset.sum_le_sum fun y _ => box_path f v ha hb hc x y
    _ = 12 * L * (V G * (a * (∑ x, u x) + b * (∑ x, w x) + c * (∑ x, z x))) := by
      simp only [← Finset.mul_sum, count_lines, Fintype.card_congr f, card_X]
    _ ≤ 12 * L * (V G * (L * (4 * dotProduct v (HMat G p *ᵥ v)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = _ := by ring

theorem box_compare {L : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) :
    Comparison (box a b c) (24 * L^2) :=
  Chart.compare ⟨Equiv.refl _, fun _ => Or.inr rfl, fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩
    ha hb hc

end ComparisonBox

def torusMap (l : ℕ) : Cell (l+3) (l+3) (l+3) ≃ X (torus l) where
  toFun x := ![(x.1.val : ZMod (l+3)), (x.2.1.val : ZMod (l+3)), (x.2.2.val : ZMod (l+3))]
  invFun y := (⟨(y 0).val, ZMod.val_lt _⟩, ⟨(y 1).val, ZMod.val_lt _⟩,
    ⟨(y 2).val, ZMod.val_lt _⟩)
  left_inv x := by
    ext <;> simp <;> omega
  right_inv y := by
    funext i
    fin_cases i <;> simp

lemma torusMap_apply (l : ℕ) (x : Cell (l+3) (l+3) (l+3)) (i : Fin 3) :
    torusMap l x i = ![(x.1.val : ZMod (l+3)), (x.2.1.val : ZMod (l+3)), (x.2.2.val : ZMod (l+3))] i := rfl

lemma tip_torus (l : ℕ) (x : X (torus l)) (j i : Fin 3) :
    tip (l := torus l) (x,j) i = x i + if i=j then 1 else 0 := rfl

def torusChart (l : ℕ) : Chart (torus l) (l+3) (l+3) (l+3) where
  map := torusMap l
  first x := by
    by_cases h : x.1.val + 1 < l+3
    · right
      funext i
      fin_cases i <;> simp [tip_torus, torusMap_apply, stepX, nextSite, h]
    · left
      simp [stepX, nextSite, h]
  second x := by
    by_cases h : x.2.1.val + 1 < l+3
    · right
      funext i
      fin_cases i <;> simp [tip_torus, torusMap_apply, stepY, nextSite, h]
    · left
      simp [stepY, nextSite, h]
  third x := by
    by_cases h : x.2.2.val + 1 < l+3
    · right
      funext i
      fin_cases i <;> simp [tip_torus, torusMap_apply, stepZ, nextSite, h]
    · left
      simp [stepZ, nextSite, h]

theorem torus_compare (l : ℕ) : Comparison (torus l) (24 * R l ^ 2) := by
  have h : ((l+3 : ℕ) : ℝ) ≤ R l := by simp [R]
  exact (torusChart l).compare h h h

def rectBox (L : Fin 3 → ℕ) : Board where
  site := ∀ i, Fin (L i)
  finite := inferInstance
  dec := inferInstance
  size := ∏ i, L i
  count := by simp [Fintype.card_pi]
  neighbor e := Function.update e.1 e.2 (nextSite (e.1 e.2))

def rectMap (L : Fin 3 → ℕ) : Cell (L 0) (L 1) (L 2) ≃ X (rectBox L) where
  toFun x := Fin.cases x.1 (Fin.cases x.2.1 (Fin.cases x.2.2 (fun i => Fin.elim0 i)))
  invFun y := (y 0, y 1, y 2)
  left_inv _ := rfl
  right_inv y := by funext i; fin_cases i <;> rfl

def rectChart (L : Fin 3 → ℕ) : Chart (rectBox L) (L 0) (L 1) (L 2) where
  map := rectMap L
  first x := by
    right
    funext i
    fin_cases i <;> rfl
  second x := by
    right
    funext i
    fin_cases i <;> rfl
  third x := by
    right
    funext i
    fin_cases i <;> rfl

theorem rect_compare {L : Fin 3 → ℕ} {r : ℝ} (h : ∀ i, (L i : ℝ) ≤ r) :
    Comparison (rectBox L) (24 * r ^ 2) :=
  (rectChart L).compare (h _) (h _) (h _)

/-! Heat traces with diagonal boundary penalties. -/

abbrev Config (G : Board) := Finset (X G)

def sectorOp (G : Board) (U : Config G → ℝ) (p : ℕ) : Matrix (HSec G p) (HSec G p) ℝ :=
  HMat G p + Matrix.diagonal (fun A => U A.val)

lemma sectorHerm (G : Board) (U : Config G → ℝ) (p : ℕ) :
    (sectorOp G U p).IsHermitian := by
  apply (HMat_isHermitian G p).add
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  simp

def level (G : Board) (U : Config G → ℝ) (p : ℕ) : HSec G p → ℝ :=
  (sectorHerm G U p).eigenvalues

def wave (G : Board) (U : Config G → ℝ) (p : ℕ) (i : HSec G p) : HSec G p → ℝ :=
  ((sectorHerm G U p).eigenvectorBasis i).ofLp

lemma wave_orth (G : Board) (U : Config G → ℝ) (p : ℕ) (i j : HSec G p) :
    dotProduct (wave G U p i) (wave G U p j) = if i = j then 1 else 0 := by
  let w := (sectorHerm G U p).eigenvectorBasis
  have he : dotProduct (wave G U p i) (wave G U p j) = inner ℝ (w j) (w i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [he]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, w.orthonormal.1 i]
    norm_num
  · rw [ite_eq_right h]
    exact w.orthonormal.2 (Ne.symm h)

lemma wave_eigen (G : Board) (U : Config G → ℝ) (p : ℕ) (i : HSec G p) :
    sectorOp G U p *ᵥ wave G U p i = level G U p i • wave G U p i :=
  (sectorHerm G U p).mulVec_eigenvectorBasis i

lemma wave_parseval (G : Board) (U : Config G → ℝ) (p : ℕ) (v : HSec G p → ℝ) :
    ∑ i, dotProduct v (wave G U p i)^2 = dotProduct v v := by
  let w := (sectorHerm G U p).eigenvectorBasis
  have h := w.sum_sq_norm_inner_right (toEuc G p v)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Real.norm_eq_abs, sq_abs,
    euc_norm_sq_eq_dot, toEuc_ofLp] at h
  exact h

lemma wave_expand (G : Board) (U : Config G → ℝ) (p : ℕ) (v : HSec G p → ℝ) :
    ∑ i, dotProduct v (wave G U p i) • wave G U p i = v := by
  let w := (sectorHerm G U p).eigenvectorBasis
  have h := w.sum_repr' (toEuc G p v)
  apply (toEuc G p).injective
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

lemma wave_energy (G : Board) (U : Config G → ℝ) (p : ℕ) (v : HSec G p → ℝ) :
    (∑ i, level G U p i * dotProduct v (wave G U p i)^2) =
      dotProduct v (HMat G p *ᵥ v) + ∑ A, U A.val * v A^2 := by
  have h : dotProduct v (sectorOp G U p *ᵥ v) =
      ∑ i, level G U p i * dotProduct v (wave G U p i)^2 := by
    conv_lhs => rhs; rhs; rw [← wave_expand G U p v]
    rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, wave_eigen, smul_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [← h, sectorOp, Matrix.add_mulVec, dotProduct_add]
  congr 1
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

def penalized (G : Board) (U : Config G → ℝ) (t b : ℝ) :=
  ∑ p ∈ Finset.range (V G + 1), Real.exp (-b * p) *
    ∑ i : HSec G p, Real.exp (-t * level G U p i)

lemma penalized_zero (G : Board) (t b : ℝ) :
    penalized G 0 t b = grand G t b := by
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  let w := (sectorHerm G 0 p).eigenvectorBasis
  let B := w.toBasis.map (toEuc G p).symm
  symm
  apply bg_fix_eq_sum_exp_of_eigenbasis B
  intro i
  have h : sectorOp G 0 p = HMat G p := by simp [sectorOp]
  rw [← h]
  exact wave_eigen G 0 p i

/-! Decomposition of the whole configuration space by particle number. -/

def exchange {G : Board} (e : E G) (A : Config G) : Config G :=
  A.image (Equiv.swap e.1 (tip e))

@[simp] theorem exchange_size {G : Board} (e : E G) (A : Config G) :
    (exchange e A).card = A.card :=
  Finset.card_image_of_injective _ (Equiv.swap _ _).injective

lemma sum_configs (G : Board) (f : Config G → ℝ) :
    ∑ x, f x = ∑ p ∈ Finset.range (V G + 1), ∑ x : HSec G p, f x.val := by
  have h (p : ℕ) : ∑ x : HSec G p, f x.val =
      ∑ A : Config G, if A.card = p then f A else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x.property⟩) (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    exact fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hh : A.card ≤ V G := (Finset.card_le_univ A).trans_eq (card_X G)
  simp [Nat.lt_succ_of_le hh]

def extendSector {G : Board} {p : ℕ} (v : HSec G p → ℝ) (A : Config G) : ℝ :=
  if h : A.card = p then v ⟨A,h⟩ else 0

lemma extended_dot (G : Board) {p : ℕ} (v : HSec G p → ℝ) (f : Config G → ℝ) :
    dotProduct f (extendSector v) = dotProduct (fun A : HSec G p => f A.val) v := by
  rw [dotProduct, sum_configs]
  by_cases hp : p ≤ V G
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))]
    · refine Finset.sum_congr rfl fun A _ => ?_
      simp [extendSector, A.property]
    · intro q _ hne
      exact Finset.sum_eq_zero fun A _ => by simp [extendSector, A.property, hne]
  · have : IsEmpty (HSec G p) := ⟨fun A => hp (A.property ▸
      ((Finset.card_le_univ A.val).trans_eq (card_X G)))⟩
    conv_rhs => rw [dotProduct, Finset.sum_of_isEmpty]
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun A _ => ?_
    have hne : q ≠ p := by rw [Finset.mem_range] at hq; omega
    simp [extendSector, A.property, hne]

def eigenState (G : Board) (U : Config G → ℝ) (A : Config G) : Config G → ℝ :=
  extendSector (wave G U A.card ⟨A,rfl⟩)

def stateCost (G : Board) (U : Config G → ℝ) (t b : ℝ) (A : Config G) :=
  b * (A.card : ℝ) + t * level G U A.card ⟨A,rfl⟩

lemma eigenState_eq {G : Board} {p : ℕ} (U : Config G → ℝ) (A : HSec G p) :
    eigenState G U A.val = extendSector (wave G U p A) := by
  rcases A with ⟨A,rfl⟩
  rfl

lemma stateCost_eq {G : Board} {p : ℕ} (U : Config G → ℝ) (t b : ℝ) (A : HSec G p) :
    stateCost G U t b A.val = b * p + t * level G U p A := by
  rcases A with ⟨A,rfl⟩
  rfl

def form (G : Board) (U : Config G → ℝ) (t b : ℝ) (f : Config G → ℝ) :=
  (∑ A, (b * (A.card : ℝ) + t * U A) * f A ^ 2) +
  t / 4 * ∑ e : E G, ∑ A, (f (exchange e A) - f A)^2

lemma eigenState_norm (G : Board) (U : Config G → ℝ) (A : Config G) :
    dotProduct (eigenState G U A) (eigenState G U A) = 1 := by
  let i : HSec G A.card := ⟨A,rfl⟩
  change dotProduct (extendSector (wave G U A.card i)) (extendSector (wave G U A.card i)) = 1
  rw [extended_dot, show (fun B : HSec G A.card => extendSector (wave G U A.card i) B.val)
      = wave G U A.card i by ext B; simp [extendSector, B.property], wave_orth, ite_eq_left rfl]

lemma eigenState_support (G : Board) (U : Config G → ℝ) (A B : Config G)
    (hne : B.card ≠ A.card) : eigenState G U A B = 0 := by
  simp [eigenState, extendSector, hne]

lemma eigenState_parseval (G : Board) (U : Config G → ℝ) (f : Config G → ℝ) :
    ∑ A, dotProduct f (eigenState G U A)^2 = dotProduct f f := by
  rw [sum_configs]
  conv_rhs => rw [dotProduct, sum_configs]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [eigenState_eq, extended_dot]
  exact wave_parseval G U p (fun A => f A.val)

lemma stateCost_trace (G : Board) (U : Config G → ℝ) (t b : ℝ) :
    ∑ A, Real.exp (-stateCost G U t b A) = penalized G U t b := by
  rw [sum_configs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stateCost_eq, ← Real.exp_add]
  congr 1
  ring

lemma form_expand (G : Board) (U : Config G → ℝ) (t b : ℝ) (f : Config G → ℝ) :
    ∑ A, stateCost G U t b A * dotProduct f (eigenState G U A)^2 = form G U t b f := by
  rw [sum_configs, form]
  conv_rhs =>
    lhs; rw [sum_configs]
  have eh : (∑ e : E G, ∑ A, (f (exchange e A) - f A)^2) =
      ∑ p ∈ Finset.range (V G+1), ∑ e : E G, ∑ A : HSec G p,
        (f (exchange e A.val) - f A.val)^2 := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => sum_configs G _
  rw [eh, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [eigenState_eq, stateCost_eq, extended_dot, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, wave_parseval, wave_energy, quad_HMat]
  simp only [dotProduct, show ∀ A : HSec G p, A.val.card = p from fun A => A.property,
    exchange, permAction_val, sq,
    ← Finset.mul_sum]
  ring

lemma eigenState_energy (G : Board) (U : Config G → ℝ) (t b : ℝ) (A : Config G) :
    form G U t b (eigenState G U A) = stateCost G U t b A := by
  rw [← form_expand]
  have h : ∑ B, dotProduct (eigenState G U A) (eigenState G U B)^2 = 1 :=
    (eigenState_parseval _ _ _).trans (eigenState_norm _ _ _)
  have he (B : Config G) (hB : B ≠ A) :
      dotProduct (eigenState G U A) (eigenState G U B)^2 = 0 := by
    have hn := Finset.single_le_sum (f := fun C => dotProduct (eigenState G U A)
      (eigenState G U C)^2) (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr
        ⟨hB, Finset.mem_univ B⟩ : B ∈ Finset.univ.erase A)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), eigenState_norm, one_pow] at h
    linarith [sq_nonneg (dotProduct (eigenState G U A) (eigenState G U B))]
  rw [Finset.sum_eq_single_of_mem A (Finset.mem_univ _)]
  · rw [eigenState_norm, one_pow, mul_one]
  · intro B _ hB
    rw [he _ hB, mul_zero]

section Joint
variable {G L R' : Board}

def splitForm (L R' : Board) (U : Config L → ℝ) (V' : Config R' → ℝ) (t b : ℝ)
    (f : Config L × Config R' → ℝ) :=
  (∑ y, form L U t b (fun x => f (x,y))) +
  (∑ x, form R' V' t b (fun y => f (x,y)))

def pairState (L R' : Board) (U : Config L → ℝ) (V' : Config R' → ℝ)
    (i : Config L × Config R') (x : Config L × Config R') :=
  eigenState L U i.1 x.1 * eigenState R' V' i.2 x.2

lemma pairState_norm (U : Config L → ℝ) (V' : Config R' → ℝ) (i : Config L × Config R') :
    dotProduct (pairState L R' U V' i) (pairState L R' U V' i) = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans ?_ (mul_one (1:ℝ))
  conv_rhs => lhs; rw [← eigenState_norm L U i.1]
  conv_rhs => rhs; rw [← eigenState_norm R' V' i.2]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold pairState
  ring

private lemma pair_row (U : Config L → ℝ) (V' : Config R' → ℝ)
    (f : Config L × Config R' → ℝ) (i : Config L) (j : Config R') :
    dotProduct f (pairState L R' U V' (i,j)) =
      dotProduct (fun y => dotProduct (fun x => f (x,y)) (eigenState L U i))
        (eigenState R' V' j) := by
  simp only [dotProduct, Fintype.sum_prod_type, pairState, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private lemma pair_col (U : Config L → ℝ) (V' : Config R' → ℝ)
    (f : Config L × Config R' → ℝ) (i : Config L) (j : Config R') :
    dotProduct f (pairState L R' U V' (i,j)) =
      dotProduct (fun x => dotProduct (fun y => f (x,y)) (eigenState R' V' j))
        (eigenState L U i) := by
  simp only [dotProduct, Fintype.sum_prod_type, pairState, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma pairState_parseval (U : Config L → ℝ) (V' : Config R' → ℝ)
    (f : Config L × Config R' → ℝ) :
    ∑ i, dotProduct f (pairState L R' U V' i)^2 = dotProduct f f := by
  rw [Fintype.sum_prod_type]
  simp_rw [pair_row, eigenState_parseval R']
  simp only [dotProduct, ← pow_two]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simpa only [dotProduct, ← pow_two] using eigenState_parseval L U (fun x => f (x,y))

lemma splitForm_expand (U : Config L → ℝ) (V' : Config R' → ℝ) (t b : ℝ)
    (f : Config L × Config R' → ℝ) :
    (∑ i : Config L × Config R', (stateCost L U t b i.1 + stateCost R' V' t b i.2) *
      dotProduct f (pairState L R' U V' i)^2) = splitForm L R' U V' t b f := by
  simp only [add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type, splitForm]
  congr 1
  · simp_rw [pair_row, ← Finset.mul_sum, eigenState_parseval R']
    simp only [dotProduct, ← pow_two, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simpa only [dotProduct] using form_expand L U t b (fun x => f (x,y))
  · rw [Finset.sum_comm]
    simp_rw [pair_col, ← Finset.mul_sum, eigenState_parseval L]
    simp only [dotProduct, ← pow_two, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa only [dotProduct] using form_expand R' V' t b (fun y => f (x,y))

lemma scalar_trace_le {I J : Type} [Fintype I] [Fintype J] (a : I → ℝ) (b : J → ℝ)
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hI : ∀ j, ∑ i, p i j = 1) (hJ : ∀ i, ∑ j, p i j = 1)
    (he : ∀ i, ∑ j, b j * p i j ≤ a i) :
    ∑ i, Real.exp (-a i) ≤ ∑ j, Real.exp (-b j) := by
  calc
    _ ≤ ∑ i, ∑ j, p i j • Real.exp (-b j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : -a i ≤ ∑ j, p i j • (-b j) := by
        simpa only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff,
          mul_comm] using neg_le_neg (he i)
      exact (Real.exp_le_exp.mpr h).trans
        (convexOn_exp.map_sum_le (fun j _ => hp i j) (hJ i) (fun _ _ => Set.mem_univ _))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [smul_eq_mul, ← Finset.sum_mul, hI, one_mul]

end Joint

section Bracketing

variable {G L B : Board}

def jointCost (L B : Board) (U : Config L → ℝ) (V' : Config B → ℝ) (t b : ℝ)
    (i : Config L × Config B) := stateCost L U t b i.1 + stateCost B V' t b i.2

lemma joint_sum (L B : Board) (U : Config L → ℝ) (V' : Config B → ℝ) (t b : ℝ) :
    ∑ i, Real.exp (-jointCost L B U V' t b i) =
      penalized L U t b * penalized B V' t b := by
  rw [← stateCost_trace, ← stateCost_trace, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [jointCost, neg_add, Real.exp_add, Finset.mul_sum]

private theorem transport_dot {α γ : Type} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (f : γ → ℝ) (g : α → ℝ) :
    dotProduct (f ∘ e) g = dotProduct (g ∘ e.symm) f := by
  refine Fintype.sum_equiv e (fun x => f (e x) * g x) (fun y => g (e.symm y) * f y) ?_
  exact fun x => by simp [mul_comm]

private theorem transport_norm {α γ : Type} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (f : γ → ℝ) : dotProduct (f ∘ e) (f ∘ e) = dotProduct f f :=
  Equiv.sum_comp e (fun x => f x * f x)

def overlap (e : Config L × Config B ≃ Config G) (W : Config G → ℝ)
    (U : Config L → ℝ) (V' : Config B → ℝ) (i : Config G) (j : Config L × Config B) :=
  dotProduct (eigenState G W i ∘ e) (pairState L B U V' j) ^ 2

lemma overlap_total_left (e : Config L × Config B ≃ Config G) (W : Config G → ℝ)
    (U : Config L → ℝ) (V' : Config B → ℝ) (j : Config L × Config B) :
    ∑ i, overlap e W U V' i j = 1 := by
  simp only [overlap, transport_dot e, eigenState_parseval, transport_norm, pairState_norm]

lemma overlap_total_right (e : Config L × Config B ≃ Config G) (W : Config G → ℝ)
    (U : Config L → ℝ) (V' : Config B → ℝ) (i : Config G) :
    ∑ j, overlap e W U V' i j = 1 := by
  rw [show (∑ j, overlap e W U V' i j) = dotProduct (eigenState G W i ∘ e)
    (eigenState G W i ∘ e) from pairState_parseval _ _ _, transport_norm, eigenState_norm]

theorem grand_split (e : Config L × Config B ≃ Config G) (t b : ℝ)
    (he : ∀ f, splitForm L B 0 0 t b (f ∘ e) ≤ form G 0 t b f) :
    grand G t b ≤ grand L t b * grand B t b := by
  rw [← penalized_zero, ← penalized_zero, ← penalized_zero, ← joint_sum, ← stateCost_trace]
  apply scalar_trace_le _ _ (overlap e 0 0 0) (fun _ _ => sq_nonneg _)
    (overlap_total_left e 0 0 0) (overlap_total_right e 0 0 0)
  intro i
  exact (splitForm_expand 0 0 t b (eigenState G 0 i ∘ e)).trans_le
    ((he _).trans_eq (eigenState_energy _ _ _ _ _))

theorem penalized_split (e : Config L × Config B ≃ Config G)
    (W : Config G → ℝ) (U : Config L → ℝ) (V' : Config B → ℝ) (t b : ℝ)
    (he : ∀ i, form G W t b (pairState L B U V' i ∘ e.symm) ≤ jointCost L B U V' t b i) :
    penalized L U t b * penalized B V' t b ≤ penalized G W t b := by
  rw [← joint_sum, ← stateCost_trace]
  apply scalar_trace_le _ _ (fun j i => overlap e W U V' i j) (fun _ _ => sq_nonneg _)
    (overlap_total_right e W U V') (overlap_total_left e W U V')
  intro j
  simp only [overlap, transport_dot e, form_expand]
  exact he j

lemma grand_transport {A : Board} (e : Config A ≃ Config G) (U : Config A → ℝ) (t b : ℝ)
    (he : ∀ f, form A U t b (f ∘ e) ≤ form G 0 t b f) :
    grand G t b ≤ penalized A U t b := by
  rw [← penalized_zero, ← stateCost_trace, ← stateCost_trace]
  apply scalar_trace_le _ _ (fun i j =>
    dotProduct (eigenState G 0 i ∘ e) (eigenState A U j) ^ 2) (fun _ _ => sq_nonneg _)
  · intro j
    simp only [transport_dot e, eigenState_parseval, transport_norm, eigenState_norm]
  · intro i
    rw [eigenState_parseval, transport_norm, eigenState_norm]
  · intro i
    rw [form_expand]
    exact (he _).trans_eq (eigenState_energy _ _ _ _ _)

end Bracketing

section Bonds

variable {G : Board}

def occupation (A : Config G) (x : X G) : ℝ := if x ∈ A then 1 else 0

def ends (e : E G) (A : Config G) : ℝ :=
  if e.1 = tip e then 0 else (occupation A e.1 + occupation A (tip e)) / 2

def deficitWall (G : Board) (A : Config G) : ℝ :=
  3 * A.card - ∑ e : E G, ends e A

def boundary (d : Bool) (G : Board) : Config G → ℝ :=
  if d then deficitWall G else 0

def bond (d : Bool) (e : E G) (A : Config G) (f : Config G → ℝ) :=
  if d then ends e A * f A ^ 2 - (f A - f (exchange e A)) * f A / 2
  else (f (exchange e A) - f A)^2 / 4

lemma exchange_inv (e : E G) (A : Config G) : exchange e (exchange e A) = A := by
  ext x
  simp [exchange, Finset.mem_image]

lemma bond_loop (d : Bool) (e : E G) (he : e.1 = tip e) (A : Config G)
    (f : Config G → ℝ) : bond d e A f = 0 := by
  have h : exchange e A = A := by simp [exchange, ← he]
  simp [bond, ends, he, h]

lemma bond_nonneg (d : Bool) (e : E G) (A : Config G)
    (f : Config G → ℝ) (hf : d = true → ∀ x, 0 ≤ f x) : 0 ≤ bond d e A f := by
  cases d with
  | false => exact div_nonneg (sq_nonneg _) (by norm_num)
  | true =>
    by_cases h : e.1 = tip e
    · rw [bond_loop _ _ h]
    have h0 := mul_nonneg (hf rfl (exchange e A)) (hf rfl A)
    by_cases ha : e.1 ∈ A
    · simp only [bond, ↓reduceIte, ends, occupation, h, ha]
      split <;> nlinarith [sq_nonneg (f A)]
    by_cases hb : tip e ∈ A
    · simp only [bond, ↓reduceIte, ends, occupation, h, ha, hb]
      nlinarith
    have hfix : exchange e A = A := by
      ext x
      simp only [exchange, Finset.mem_image]
      constructor
      · rintro ⟨y,hy,rfl⟩
        rw [Equiv.swap_apply_of_ne_of_ne (show y ≠ e.1 by rintro rfl; contradiction)
          (show y ≠ tip e by rintro rfl; contradiction)]
        exact hy
      · intro hx
        exact ⟨x,hx,Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
          (by rintro rfl; contradiction)⟩
    simp [bond, hfix, ends, occupation, h, ha, hb]

def signB (d : Bool) : ℝ := if d then -1 else 1

def chem (d : Bool) (t b : ℝ) : ℝ := if d then b + 3 * t else b

def localCost (d : Bool) (t b : ℝ) (f : Config G → ℝ) (A : Config G) :=
  chem d t b * A.card * f A^2 + signB d * t * (∑ e : E G, bond d e A f)

lemma form_local (G : Board) (d : Bool) (t b : ℝ) (f : Config G → ℝ) :
    form G (boundary d G) t b f = ∑ A, localCost d t b f A := by
  have hs (e : E G) : ∑ A, f (exchange e A)^2 = ∑ A, f A ^ 2 :=
    Equiv.sum_comp (Function.Involutive.toPerm (exchange e) (exchange_inv e)) (fun A => f A ^ 2)
  have he (e : E G) : ∑ A, (f (exchange e A) - f A)^2 =
      ∑ A, 2 * ((f A - f (exchange e A)) * f A) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, sub_mul, ← Finset.mul_sum,
      ← sq, mul_assoc]
    ring
  cases d with
  | false =>
    simp only [form, boundary, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, mul_zero, add_zero,
      localCost, chem, signB, one_mul, bond, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_div]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (E G)))]
    ring
  | true =>
    have hh : form G (deficitWall G) t b f =
        ∑ A, ((b * (A.card : ℝ) + t * deficitWall G A) * f A^2 +
          t/4 * ∑ e : E G, 2 * ((f A - f (exchange e A)) * f A)) := by
      simp only [form, he, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (E G)))]
    rw [show boundary true G = deficitWall G from rfl, hh]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [localCost, chem, signB, bond, ↓reduceIte, deficitWall, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring

lemma form_abs (G : Board) (U : Config G → ℝ) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (f : Config G → ℝ) :
    form G U t b (fun A => |f A|) ≤ form G U t b f := by
  simp only [form, sq_abs]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun A _ => ?_
  exact sq_le_sq.mpr (by simpa using abs_abs_sub_abs_le_abs_sub (f (exchange e A)) (f A))

end Bonds

section Cutting

variable {G L B : Board}

def Retains (L G : Board) (φ : X L → X G) : Prop :=
  ∀ e : E L, e.1 = tip e ∨ φ (tip e) = tip (l := G) (φ e.1,e.2)

lemma mem_exchange {G : Board} (x : X G) (e : E G) (A : Config G) :
    x ∈ exchange e A ↔ Equiv.swap e.1 (tip e) x ∈ A := by
  simp [exchange, Finset.mem_image, Equiv.swap_apply_eq_iff]

lemma minor_bond (d : Bool) (φ : X L → X G) (hφ : Function.Injective φ)
    (h : Retains L G φ) (a : Config L → Config G)
    (ha : ∀ C x, φ x ∈ a C ↔ x ∈ C)
    (hfixed : ∀ z, z ∉ Set.range φ → ∀ C D, z ∈ a C ↔ z ∈ a D)
    (f : Config G → ℝ) (hf : d = true → ∀ x, 0 ≤ f x) (C : Config L) (e : E L) :
    bond d e C (f ∘ a) ≤ bond (G := G) d (φ e.1,e.2) (a C) f := by
  let g : E G := (φ e.1,e.2)
  rcases h e with he | he
  · rw [bond_loop _ _ he]
    exact bond_nonneg _ _ _ _ hf
  have hg : tip g = φ (tip e) := he.symm
  have hx : exchange g (a C) = a (exchange e C) := by
    ext z
    rw [mem_exchange, hg, show g.1 = φ e.1 from rfl]
    by_cases hz : z ∈ Set.range φ
    · obtain ⟨y,rfl⟩ := hz
      rw [ha, mem_exchange]
      simp only [Equiv.swap_apply_def, hφ.eq_iff]
      split_ifs <;> apply ha
    · rw [Equiv.swap_apply_of_ne_of_ne (by intro h0; exact hz ⟨_,h0.symm⟩)
        (by intro h0; exact hz ⟨_,h0.symm⟩)]
      exact hfixed z hz C _
  have hy : ends g (a C) = ends e C := by
    simp only [ends, occupation, hg, show g.1 = φ e.1 from rfl, ha, hφ.eq_iff]
  change _ ≤ bond d g _ _
  simp only [bond, Function.comp_apply, hx, hy, le_refl]

def joinCfg (e : X L ⊕ X B ≃ X G) : Config L × Config B ≃ Config G :=
  (Finset.sumEquiv.toEquiv.symm).trans e.finsetCongr

lemma join_size (e : X L ⊕ X B ≃ X G) (A : Config L) (D : Config B) :
    (joinCfg e (A,D)).card = A.card + D.card := by
  change ((A.disjSum D).map e.toEmbedding).card = _
  rw [Finset.card_map, Finset.card_disjSum]

lemma join_left (e : X L ⊕ X B ≃ X G) (A : Config L) (D : Config B) (x : X L) :
    e (.inl x) ∈ joinCfg e (A,D) ↔ x ∈ A := by
  change _ ∈ (A.disjSum D).map e.toEmbedding ↔ _
  simp

lemma join_right (e : X L ⊕ X B ≃ X G) (A : Config L) (D : Config B) (x : X B) :
    e (.inr x) ∈ joinCfg e (A,D) ↔ x ∈ D := by
  change _ ∈ (A.disjSum D).map e.toEmbedding ↔ _
  simp

lemma split_bonds (d : Bool) (e : X L ⊕ X B ≃ X G)
    (hl : Retains L G (fun x => e (.inl x))) (hr : Retains B G (fun x => e (.inr x)))
    (f : Config G → ℝ) (hf : d = true → ∀ x, 0 ≤ f x) (A : Config L) (D : Config B) :
    (∑ i : E L, bond d i A (fun x => f (joinCfg e (x,D)))) +
    (∑ i : E B, bond d i D (fun y => f (joinCfg e (A,y)))) ≤
      ∑ i : E G, bond d i (joinCfg e (A,D)) f := by
  conv_rhs => rw [Fintype.sum_prod_type, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := X B)]
  apply add_le_add
  · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    refine minor_bond d _ (e.injective.comp Sum.inl_injective) hl
      (fun C => joinCfg e (C,D)) (fun C => join_left e C D) ?_ f hf A (x,i)
    intro z hz C C'
    obtain ⟨x|y,rfl⟩ := e.surjective z
    · exact (hz ⟨x,rfl⟩).elim
    · rw [join_right, join_right]
  · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    refine minor_bond d _ (e.injective.comp Sum.inr_injective) hr
      (fun C => joinCfg e (A,C)) (fun C => join_right e A C) ?_ f hf D (x,i)
    intro z hz C C'
    obtain ⟨x|y,rfl⟩ := e.surjective z
    · rw [join_left, join_left]
    · exact (hz ⟨y,rfl⟩).elim

lemma sum_split_local (d : Bool) (t b : ℝ) (f : Config L × Config B → ℝ) :
    splitForm L B (boundary d L) (boundary d B) t b f =
      ∑ z : Config L × Config B,
        (localCost d t b (fun x => f (x,z.2)) z.1 + localCost d t b (fun y => f (z.1,y)) z.2) := by
  simp only [splitForm, form_local, Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma split_local_ineq (d : Bool) (e : X L ⊕ X B ≃ X G)
    (hl : Retains L G (fun x => e (.inl x))) (hr : Retains B G (fun x => e (.inr x)))
    (t b : ℝ) (ht : 0 ≤ t) (f : Config G → ℝ) (hf : d = true → ∀ x, 0 ≤ f x) :
    signB d * splitForm L B (boundary d L) (boundary d B) t b (f ∘ joinCfg e) ≤
      signB d * form G (boundary d G) t b f := by
  rw [sum_split_local, form_local, ← Equiv.sum_comp (joinCfg e), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨A,D⟩ _ => ?_
  simp only [localCost, Function.comp_apply, join_size, Nat.cast_add]
  have h := mul_le_mul_of_nonneg_left (split_bonds d e hl hr f hf A D) ht
  cases d <;> simp only [signB, Bool.false_eq_true, ↓reduceIte] <;> linarith

lemma cut_grand (e : X L ⊕ X B ≃ X G)
    (hl : Retains L G (fun x => e (.inl x))) (hr : Retains B G (fun x => e (.inr x)))
    {t : ℝ} (ht : 0 ≤ t) (b : ℝ) : grand G t b ≤ grand L t b * grand B t b := by
  apply grand_split (joinCfg e)
  intro f
  simpa only [boundary, signB, Bool.false_eq_true, ↓reduceIte, one_mul] using
    split_local_ineq false e hl hr t b ht f (by simp)

end Cutting

section Rectangles

variable {L : Fin 3 → ℕ} {i : Fin 3} {s k : ℕ}

def offset (i : Fin 3) (s : ℕ) (j : Fin 3) : ℕ := if j = i then s else 0

lemma length_bound (h : s + k ≤ L i) (j : Fin 3) :
    offset i s j + Function.update L i k j ≤ L j := by
  by_cases hj : j = i
  · subst j
    simpa [offset] using h
  · simp [offset, hj]

def piece (h : s + k ≤ L i) (z : X (rectBox (Function.update L i k))) : X (rectBox L) :=
  fun j => ⟨offset i s j + (z j).val, lt_of_lt_of_le (Nat.add_lt_add_left (z j).isLt _)
    (length_bound h j)⟩

lemma piece_inj (h : s + k ≤ L i) : Function.Injective (piece h) := by
  intro x y he
  funext j
  exact Fin.ext (Nat.add_left_cancel (show offset i s j + (x j).val =
    offset i s j + (y j).val from congrArg Fin.val (congrFun he j)))

lemma piece_retains (h : s + k ≤ L i) :
    Retains (rectBox (Function.update L i k)) (rectBox L) (piece h) := by
  rintro ⟨z,j⟩
  change (∀ r, Fin (Function.update L i k r)) at z
  change z = Function.update z j (nextSite (z j)) ∨
    piece h (Function.update z j (nextSite (z j))) =
      Function.update (piece h z) j (nextSite (piece h z j))
  by_cases hj : (z j).val + 1 < Function.update L i k j
  · right
    have hj' : (piece h z j).val + 1 < L j := by
      change offset i s j + (z j).val + 1 < _
      have hh := length_bound h j
      omega
    funext r
    apply Fin.ext
    by_cases hr : r = j
    · subst r
      have he : (nextSite (piece h z j)).val = (piece h z j).val + 1 := by
        rw [nextSite, dite_eq_left hj']
      erw [Function.update_self, he]
      change offset i s j + ((Function.update z j (nextSite (z j))) j).val =
        offset i s j + (z j).val + 1
      rw [Function.update_self, nextSite, dite_eq_left hj]
      exact (Nat.add_assoc _ _ _).symm
    · erw [Function.update_of_ne hr]
      simp only [piece, Function.update_of_ne hr]
  · left
    rw [nextSite, dite_eq_right hj, Function.update_eq_self]

def rectSum {x y : ℕ} (h : x + y = L i) :
    X (rectBox (Function.update L i x)) ⊕ X (rectBox (Function.update L i y)) ≃ X (rectBox L) := by
  let h1 : 0 + x ≤ L i := by omega
  let h2 : x + y ≤ L i := h.le
  let f := Sum.elim (piece h1) (piece h2)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · have hne (a : X (rectBox (Function.update L i x)))
        (b : X (rectBox (Function.update L i y))) : piece h1 a ≠ piece h2 b := by
      intro he
      have hi : offset i 0 i + (a i).val = offset i x i + (b i).val :=
        congrArg Fin.val (congrFun he i)
      have ha : (a i).val < Function.update L i x i := (a i).isLt
      simp [offset] at hi ha
      omega
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (piece_inj h1 he)
    · exact absurd he (hne a b)
    · exact absurd he.symm (hne b a)
    · exact congrArg Sum.inr (piece_inj h2 he)
  · have hr (s k : ℕ) (hsk : s + k ≤ L i) (a : X (rectBox L))
        (h0 : s ≤ (a i).val) (h3 : (a i).val < s + k) : ∃ z, piece hsk z = a := by
      have lower (j : Fin 3) : offset i s j ≤ (a j).val := by
        by_cases hj : j = i
        · subst j; simpa [offset] using h0
        · simp [offset, hj]
      have upper (j : Fin 3) : (a j).val - offset i s j < Function.update L i k j := by
        by_cases hj : j = i
        · subst j; simp only [offset, ↓reduceIte, Function.update_self]; omega
        · simp [offset, hj]
      refine ⟨fun j => ⟨_, upper j⟩, ?_⟩
      funext j
      exact Fin.ext (Nat.add_sub_of_le (lower j))
    intro a
    by_cases hx : (a i).val < x
    · obtain ⟨z,hz⟩ := hr 0 x h1 a (Nat.zero_le _) (by omega)
      exact ⟨.inl z,hz⟩
    · have ha := (a i).isLt
      obtain ⟨z,hz⟩ := hr x y h2 a (by omega) (by omega)
      exact ⟨.inr z,hz⟩

theorem grand_box_split {x y : ℕ} (h : x + y = L i)
    {t : ℝ} (ht : 0 ≤ t) (b : ℝ) : grand (rectBox L) t b ≤
      grand (rectBox (Function.update L i x)) t b * grand (rectBox (Function.update L i y)) t b :=
  cut_grand (rectSum h) (piece_retains (show 0 + x ≤ L i by omega)) (piece_retains h.le) ht b

end Rectangles

section Periodic

abbrev cubeBoard (l : ℕ) := rectBox (fun _ => l+3)

def periodicMap (l : ℕ) : X (cubeBoard l) ≃ X (torus l) where
  toFun x i := ((x i).val : ZMod (l+3))
  invFun y i := ⟨(y i).val, ZMod.val_lt _⟩
  left_inv x := by
    funext i
    exact Fin.ext (ZMod.val_natCast_of_lt (x i).isLt)
  right_inv y := by funext i; exact ZMod.natCast_zmod_val (y i)

lemma periodicMap_retains (l : ℕ) : Retains (cubeBoard l) (torus l) (periodicMap l) := by
  rintro ⟨x,i⟩
  change (Fin 3 → Fin (l+3)) at x
  change x = Function.update x i (nextSite (x i)) ∨
    periodicMap l (Function.update x i (nextSite (x i))) =
      tip (l := torus l) (periodicMap l x,i)
  by_cases h : (x i).val + 1 < l + 3
  · right
    funext j
    change ((((Function.update x i (nextSite (x i))) j).val : ℕ) : ZMod (l+3)) =
      ((x j).val : ZMod (l+3)) + if j = i then 1 else 0
    by_cases e : j = i
    · subst j
      rw [Function.update_self, nextSite, dite_eq_left h, ite_eq_left rfl]
      exact Nat.cast_add_one _
    · rw [Function.update_of_ne e, ite_eq_right e, add_zero]
  · left
    rw [nextSite, dite_eq_right h, Function.update_eq_self]

lemma torus_tip_ne (l : ℕ) (e : E (torus l)) : e.1 ≠ tip e := by
  intro h
  have he : e.1 e.2 = e.1 e.2 + (1 : ZMod (l+3)) := by
    exact (congrFun h e.2).trans (by rw [show tip e e.2 = e.1 e.2 + (if e.2=e.2 then 1 else 0) from rfl, ite_eq_left rfl])
  have : Fact (1 < l+3) := ⟨by omega⟩
  exact one_ne_zero (add_left_cancel (he.symm.trans (add_zero _).symm))

lemma torus_wall (l : ℕ) : deficitWall (torus l) = 0 := by
  funext A
  have h (i : Fin 3) :
      ∑ x : X (torus l), occupation A (tip (l := torus l) (x,i)) =
      ∑ x : X (torus l), occupation A x := by
    let z : Fin 3 → ZMod (l+3) := fun j => if j = i then 1 else 0
    exact Equiv.sum_comp (Equiv.addRight z) (occupation A)
  have hw : ∑ x : X (torus l), occupation A x = (A.card : ℝ) := by simp [occupation]
  have hf (e : E (torus l)) : ends e A = (occupation A e.1 + occupation A (tip e))/2 :=
    ite_eq_right (torus_tip_ne l e)
  rw [deficitWall, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hf, ← Finset.sum_div, Finset.sum_add_distrib, h,
    hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  push_cast
  ring

lemma sum_bonds_periodic (l : ℕ) (d : Bool) (f : Config (torus l) → ℝ)
    (hf : d = true → ∀ x, 0 ≤ f x) (A : Config (cubeBoard l)) :
    ∑ i : E (cubeBoard l), bond d i A (f ∘ (periodicMap l).finsetCongr) ≤
      ∑ i : E (torus l), bond d i ((periodicMap l).finsetCongr A) f := by
  conv_rhs => rw [Fintype.sum_prod_type, ← Equiv.sum_comp (periodicMap l)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
  refine minor_bond d _ (periodicMap l).injective (periodicMap_retains l)
    (periodicMap l).finsetCongr ?_ ?_ f hf A (x,i)
  · intro C z
    simp
  · exact fun z hz => (hz ((periodicMap l).surjective z)).elim

lemma periodic_form (l : ℕ) (d : Bool) {t : ℝ} (ht : 0 ≤ t) (b : ℝ)
    (f : Config (torus l) → ℝ) (hf : d = true → ∀ x, 0 ≤ f x) :
    signB d * form (cubeBoard l) (boundary d (cubeBoard l)) t b
      (f ∘ (periodicMap l).finsetCongr) ≤ signB d * form (torus l) 0 t b f := by
  have hz : boundary d (torus l) = 0 := by simp [boundary, torus_wall]
  rw [← hz, form_local, form_local, ← Equiv.sum_comp (periodicMap l).finsetCongr,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  have h := mul_le_mul_of_nonneg_left (sum_bonds_periodic l d f hf A) ht
  have he : ((periodicMap l).finsetCongr A).card = A.card := Finset.card_map _
  simp only [localCost, Function.comp_apply, he]
  cases d <;> simp only [signB, Bool.false_eq_true, ↓reduceIte] <;> linarith

lemma torus_grand_upper (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    grand (torus l) t b ≤ grand (cubeBoard l) t b := by
  rw [← penalized_zero (cubeBoard l)]
  apply grand_transport (periodicMap l).finsetCongr
  intro f
  simpa only [signB, boundary, Bool.false_eq_true, ↓reduceIte, one_mul] using
    periodic_form l false ht b f (by simp)

end Periodic

lemma orth_of_norm_parseval {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (u : I → A → ℝ) (hu : ∀ i, dotProduct (u i) (u i) = 1)
    (h : ∀ f, ∑ i, dotProduct f (u i)^2 = dotProduct f f) (i j : I) :
    dotProduct (u i) (u j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    rw [hu, ite_eq_left rfl]
  rw [ite_eq_right he]
  have ht := h (u i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hu, one_pow] at ht
  have hn := Finset.single_le_sum (f := fun k => dotProduct (u i) (u k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨Ne.symm he,Finset.mem_univ j⟩ :
      j ∈ Finset.univ.erase i)
  nlinarith

lemma penalized_pos (G : Board) (U : Config G → ℝ) (t b : ℝ) : 0 < penalized G U t b := by
  rw [← stateCost_trace]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

end
end Conjectures.EdgePublic.FerroSingleDeficitEntropy
