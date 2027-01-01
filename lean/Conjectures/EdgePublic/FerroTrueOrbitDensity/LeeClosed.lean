import Conjectures.EdgePublic.FerroTrueOrbitDensity.LeeSymbol

noncomputable section
namespace FTOD.Lee
open Finset Function

variable {A : Type} [Fintype A] [DecidableEq A]

lemma sym_one (x y : A → ℂ) : sym 1 x y = ∏ i, (1 + x i * y i) := by
  have he : ∀ i, 1 + x i * y i = ∑ b : Bool, tag (x i) b * tag (y i) b := by
    intro i
    simp [tag]
  simp_rw [he]
  rw [sym_eq, Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single u]
  · simp [prod_mul_distrib]
  intro v hv
  simp [hv.symm]

lemma stable_one : Stable (1 : Mat A) := by
  intro x y hx hy
  rw [sym_one]
  exact prod_ne_zero_iff.mpr fun i _ =>
    linear_free one_ne_zero (by rw [norm_one]; exact (hx i).le) (hy i)

lemma sym_affine (M : Mat A) (x y : A → ℂ) (i : A) (r : ℂ) :
    sym M (update x i r) y = sym M (update x i 0) y +
      (sym M (update x i 1) y - sym M (update x i 0) y) * r := by
  simp only [sym_eq, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have he (s : ℂ) : (∏ j, tag (update x i s j) (u j)) =
      tag s (u i) * ∏ j ∈ univ.erase i, tag (x j) (u j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), update_self]
    exact congrArg (tag s (u i) * ·) (prod_congr rfl fun j hj => by
      rw [update_of_ne (mem_erase.mp hj).1])
  rw [he r, he 0, he 1]
  cases u i <;> simp [tag]
  ring

lemma sym_bilinear (M : Mat A) (x y : A → ℂ) {i j : A} (hij : i ≠ j) :
    ∃ a b c d : ℂ, ∀ r s, sym M (update (update x i r) j s) y = bil a b c d r s := by
  let f := fun r s => sym M (update (update x i r) j s) y
  have hl (r s) : f r s = f 0 s + (f 1 s - f 0 s) * r := by
    simp only [f, update_comm hij]
    exact sym_affine M _ _ _ _
  have hr (r s) : f r s = f r 0 + (f r 1 - f r 0) * s := sym_affine M _ _ _ _
  refine ⟨f 0 0, f 1 0 - f 0 0, f 0 1 - f 0 0, f 1 1 - f 0 1 - (f 1 0 - f 0 0), ?_⟩
  intro r s
  change f r s = _
  rw [hr r s, hl r 0, hl r 1, bil]
  ring

lemma sym_transpose (M : Mat A) (x y : A → ℂ) : sym M.transpose x y = sym M y x := by
  rw [sym_eq, sym_eq, sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
    rw [Matrix.transpose_apply, mul_comm (∏ _, _) (∏ _, _)]

lemma Stable.transpose {M : Mat A} (h : Stable M) : Stable M.transpose := by
  intro x y hx hy
  rw [sym_transpose]
  exact h y x hy hx

lemma sym_swap (M : Mat A) (x y : A → ℂ) (i j : A) :
    sym (FSM.T (Equiv.swap i j) * M) x y = sym M (x ∘ Equiv.swap i j) y := by
  let σ := Equiv.swap i j
  let e := σ.arrowCongr (Equiv.refl Bool)
  have he (u : A → Bool) : e u = u ∘ σ := by
    funext a
    simp [e, σ]
  have hp (u : A → Bool) : (∏ k, tag ((x ∘ σ) k) (e u k)) = ∏ k, tag (x k) (u k) := by
    rw [he]
    exact Equiv.prod_comp σ fun k => tag (x k) (u k)
  have hm (u v : A → Bool) : (FSM.T σ * M) u v = M (e u) v := by
    simp [Matrix.mul_apply, FSM.T, he]
  rw [sym_eq, sym_eq]
  exact Fintype.sum_equiv e _ _ fun u => sum_congr rfl fun v _ => by rw [hp,hm]

lemma sym_mix (M : Mat A) (x y : A → ℂ) (i j : A) (p : ℝ) :
    sym ((1 + p • FSM.T (Equiv.swap i j)) * M) x y =
      sym M x y + p * sym M (x ∘ Equiv.swap i j) y := by
  rw [add_mul, one_mul, Matrix.smul_mul, ← sym_swap]
  simp only [sym_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, add_mul, sum_add_distrib, mul_assoc, mul_sum]

/-- A swap or a positive multiple of it can be added to the identity and then
applied to a stable symbol. -/
theorem Stable.step {M : Mat A} (h : Stable M) (i j : A) {p : ℝ} (hp : 0 ≤ p) :
    Stable ((1 + p • FSM.T (Equiv.swap i j)) * M) := by
  intro x y hx hy
  rw [sym_mix]
  by_cases hij : i = j
  · subst j
    rw [Equiv.swap_self,show x ∘ ⇑(Equiv.refl A) = x by rfl, ← one_add_mul]
    refine mul_ne_zero ?_ (h _ _ hx hy)
    exact_mod_cast (show 1+p ≠ 0 by positivity)
  obtain ⟨a,b,c,d,he⟩ := sym_bilinear M x y hij
  have hp' : PairFree a b c d := by
    intro u hu v hv
    rw [← he]
    exact h _ _ ((hx.update i hu).update j hv) hy
  have hxy : update (update x i (x j)) j (x i) = x ∘ Equiv.swap i j := by
    funext k
    by_cases hi : k = i
    · simp [hi,hij]
    by_cases hj : k = j
    · simp [hj]
    rw [update_of_ne hj, update_of_ne hi, comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
  have h0 := hp'.symmetrize hp (hx i) (hx j)
  rw [← he, ← he, hxy, update_eq_self, update_eq_self] at h0
  exact h0

end FTOD.Lee

end

noncomputable section
namespace FTOD.Lee
open Filter Finset Function
open scoped Topology

variable {A : Type} [Fintype A] [DecidableEq A]

private def suppress (x : A → ℂ) (D : Finset A) : A → ℂ := fun i => if i ∈ D then 0 else x i

omit [Fintype A] in
private lemma suppress_small {x : A → ℂ} (hx : Small x) (D : Finset A) : Small (suppress x D) := by
  intro i
  unfold suppress
  split
  · simp
  exact hx i

lemma Stable.lower_slot {M : Mat A} (hm : Stable M) {x y : A → ℂ} (hx : Small x) (hy : Small y)
    (i : A) : (1 - ‖x i‖) * ‖sym M (update x i 0) y‖ ≤ ‖sym M x y‖ := by
  have h (r : ℂ) (hr : ‖r‖ < 1) : sym M (update x i 0) y +
      (sym M (update x i 1) y - sym M (update x i 0) y) * r ≠ 0 := by
    rw [← sym_affine]
    exact hm _ _ (hx.update i hr) hy
  have hl := linear_lower (z := x i) h
  rw [← sym_affine, update_eq_self] at hl
  exact hl

lemma Stable.lower_left {M : Mat A} (hm : Stable M) {x y : A → ℂ} (hx : Small x) (hy : Small y) :
    (∏ i, (1 - ‖x i‖)) * ‖sym M 0 y‖ ≤ ‖sym M x y‖ := by
  have h (D : Finset A) : (∏ i ∈ D, (1 - ‖x i‖)) * ‖sym M (suppress x D) y‖ ≤
      ‖sym M x y‖ := by
    induction D using Finset.induction_on with
    | empty => simp only [show suppress x ∅ = x by funext j; simp [suppress], prod_empty,
        one_mul, le_refl]
    | @insert i D hi ih =>
      have he : suppress x (insert i D) = update (suppress x D) i 0 := by
        funext j
        by_cases hj : j = i
        · simp [suppress,hj]
        rw [update_of_ne hj]
        simp [suppress,hj]
      have hu := hm.lower_slot (suppress_small hx D) hy i
      rw [show suppress x D i = x i by simp [suppress,hi]] at hu
      rw [prod_insert hi, he, mul_comm (1 - ‖x i‖), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hu (prod_nonneg fun j _ =>
        sub_nonneg.mpr (hx j).le)).trans ih
  simpa only [show suppress x univ = 0 by funext j; simp [suppress]] using h univ

def invertSpin (u : A → Bool) : A → Bool := fun i => !(u i)

/-- Stability together with positive real weights and spin reversal. -/
structure Good (M : Mat A) : Prop where
  stable : Stable M
  nn : ∀ u v, 0 ≤ M u v
  diag : ∀ u, 1 ≤ M u u
  flip : ∀ u v, M (invertSpin u) (invertSpin v) = M u v

lemma sym_zero (M : Mat A) : sym M 0 0 = (M (fun _ => true) (fun _ => true) : ℂ) := by
  let w : A → Bool := fun _ => true
  have he (u : A → Bool) (hu : u ≠ w) : (∏ i, tag 0 (u i)) = 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact prod_eq_zero (mem_univ i) (by simp [tag, show u i ≠ true from hi])
  rw [sym_eq, Fintype.sum_eq_single w (fun u hu => ?_), Fintype.sum_eq_single w (fun v hv => ?_)]
  · simp [w,tag]
  · simp [he v hv]
  · simp [he u hu]

lemma Good.lower {M : Mat A} (hm : Good M) {x y : A → ℂ} (hx : Small x) (hy : Small y) :
    (∏ i, (1 - ‖x i‖)) * (∏ i, (1 - ‖y i‖)) ≤ ‖sym M x y‖ := by
  have h0 : Small (0 : A → ℂ) := fun _ => by simp
  have hu := hm.stable.transpose.lower_left hy h0
  rw [sym_transpose, sym_transpose, sym_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hm.nn _ _)] at hu
  exact (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right
    (prod_nonneg fun j _ => sub_nonneg.mpr (hy j).le) (hm.diag _)).trans hu)
    (prod_nonneg fun j _ => sub_nonneg.mpr (hx j).le)).trans (hm.stable.lower_left hx hy)

lemma sym_continuous (x y : A → ℂ) : Continuous (fun M : Mat A => sym M x y) := by
  simp only [sym_eq]
  refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_id.matrix_elem u v)).mul_const _

theorem Good.limit {M : ℕ → Mat A} {N : Mat A} (h : ∀ n, Good (M n))
    (hl : Tendsto M atTop (𝓝 N)) : Good N := by
  have he (u v : A → Bool) : Tendsto (fun n => M n u v) atTop (𝓝 (N u v)) :=
    (show Continuous (fun m : Mat A => m u v) from continuous_id.matrix_elem u v).continuousAt.tendsto.comp hl
  constructor
  · intro x y hx hy
    have hu := ((sym_continuous x y).continuousAt.tendsto.comp hl).norm
    have hb := ge_of_tendsto hu (Eventually.of_forall fun n => (h n).lower hx hy)
    exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (prod_pos fun i _ => sub_pos.mpr (hx i))
      (prod_pos fun i _ => sub_pos.mpr (hy i))) hb)
  · exact fun u v => ge_of_tendsto (he u v) (Eventually.of_forall fun n => (h n).nn u v)
  · exact fun u => ge_of_tendsto (he u u) (Eventually.of_forall fun n => (h n).diag u)
  · intro u v
    exact tendsto_nhds_unique ((he (invertSpin u) (invertSpin v)).congr'
      (Eventually.of_forall fun n => (h n).flip u v)) (he u v)

lemma good_one : Good (1 : Mat A) := by
  have hi : Injective (invertSpin (A := A)) := by
    exact LeftInverse.injective (g := invertSpin) (fun u => by funext j; simp [invertSpin])
  refine ⟨stable_one,?_,?_,?_⟩
  · intro u v
    simp only [Matrix.one_apply]
    split <;> norm_num
  · intro u
    simp
  · intro u v
    simp only [Matrix.one_apply, hi.eq_iff]

lemma Good.step {M : Mat A} (h : Good M) (i j : A) {p : ℝ} (hp : 0 ≤ p) :
    Good ((1 + p • FSM.T (Equiv.swap i j)) * M) := by
  let σ := Equiv.swap i j
  have he (u v : A → Bool) :
      ((1 + p • FSM.T σ) * M) u v = M u v + p * M (u ∘ σ) v := by
    rw [add_mul, one_mul, Matrix.smul_mul]
    simp [Matrix.mul_apply, FSM.T]
  refine ⟨h.stable.step i j hp,?_,?_,?_⟩
  · intro u v
    rw [he]
    exact add_nonneg (h.nn _ _) (mul_nonneg hp (h.nn _ _))
  · intro u
    rw [he]
    exact (h.diag _).trans (le_add_of_nonneg_right (mul_nonneg hp (h.nn _ _)))
  · intro u v
    rw [he, he, h.flip, show invertSpin u ∘ σ = invertSpin (u ∘ σ) from rfl, h.flip]

/-- Left multipliers that preserve the four properties on arbitrary input. -/
def Acts (P : Mat A) := ∀ M, Good M → Good (P * M)

lemma acts_one : Acts (1 : Mat A) := fun _ h => by rwa [one_mul]

lemma Acts.mul {P Q : Mat A} (hp : Acts P) (hq : Acts Q) : Acts (P * Q) :=
  fun M h => by rw [mul_assoc]; exact hp _ (hq M h)

lemma Acts.pow {P : Mat A} (hp : Acts P) (n : ℕ) : Acts (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact acts_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem Acts.limit {P : ℕ → Mat A} {Q : Mat A} (h : ∀ n, Acts (P n))
    (hl : Tendsto P atTop (𝓝 Q)) : Acts Q :=
  fun M hm => Good.limit (fun n => h n M hm) (hl.mul_const M)

end FTOD.Lee

end
