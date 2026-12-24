import Mathlib

/-!
# Probabilistic Foundations for Erdos Problem 585

Self-contained finite probability toolkit in `Conjectures.Erdos.P585`:
1. Finite probability space interface (`FinProbSpace`) with probabilities, conditional
   probabilities, expectations, Markov / exponential Markov inequalities, uniform and
   finite product spaces (`FinProbSpace.uniform`, `FinProbSpace.pi`), and support-based
   independence on product spaces.
2. Asymmetric Lovasz Local Lemma (`asymmetric_lll`, `asymmetric_lll_exists`) proved by
   strong induction without division.
3. Symmetric Lovasz Local Lemma (`symmetric_lll`, `symmetric_lll_exists`) deduced from
   `asymmetric_lll`.
4. Supermartingale exponential bound (6.4): elementary convexity bounds
   (`exp_le_one_add_two_mul`, `one_add_two_mul_le_exp`), one-step conditional expectation
   supermartingale lemma (`supermartingale_exp_step_fiber`,
   `supermartingale_exp_step_partition`), abstract tail bound (`supermartingale_exp_tail`),
   and filtration-based tail bounds (`supermartingale_exp_bound`,
   `supermartingale_exp_bound_self`).
5. Hoeffding's lemma (`hoeffding_lemma`) and finite-product / mutually independent
   Hoeffding inequalities (`hoeffding_ineq`, `hoeffding_ineq_lower`,
   `hoeffding_ineq_abs`, `hoeffding_ineq_pi`).
-/

namespace Conjectures.Erdos.P585

/-! ## Section 1: Finite Probability Space Interface -/

/-- A finite discrete probability space on a finite type `Ω`. -/
structure FinProbSpace (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω, w ω = 1

namespace FinProbSpace

section Basic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FinProbSpace Ω)

/-- Probability of an event `E : Finset Ω`. -/
def prob (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, P.w ω

/-- Conditional probability `P(E | F) = P(E ∩ F) / P(F)`. -/
noncomputable def condProb (E F : Finset Ω) : ℝ :=
  P.prob (E ∩ F) / P.prob F

/-- Expectation `E[X] = ∑ ω, w ω * X ω`. -/
def expect (X : Ω → ℝ) : ℝ :=
  ∑ ω, P.w ω * X ω

lemma nonempty (P : FinProbSpace Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum : ∑ ω : Ω, P.w ω = 0 := Finset.sum_eq_zero (fun ω _ => (IsEmpty.false ω).elim)
  linarith [P.sum_w]

lemma prob_nonneg (E : Finset Ω) : 0 ≤ P.prob E :=
  Finset.sum_nonneg (fun ω _ => P.w_nonneg ω)

lemma prob_empty : P.prob ∅ = 0 := by
  simp [prob]

lemma prob_univ : P.prob Finset.univ = 1 :=
  P.sum_w

lemma prob_mono {E F : Finset Ω} (h : E ⊆ F) : P.prob E ≤ P.prob F :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun ω _ _ => P.w_nonneg ω)

lemma prob_le_one (E : Finset Ω) : P.prob E ≤ 1 := by
  rw [← P.prob_univ]
  exact P.prob_mono (Finset.subset_univ E)

lemma prob_union_disjoint {E F : Finset Ω} (h : Disjoint E F) :
    P.prob (E ∪ F) = P.prob E + P.prob F :=
  Finset.sum_union h

lemma prob_sdiff {E F : Finset Ω} (h : F ⊆ E) :
    P.prob (E \ F) = P.prob E - P.prob F := by
  have hadd : P.prob (E \ F) + P.prob F = P.prob E := Finset.sum_sdiff h
  linarith

lemma prob_compl (E : Finset Ω) :
    P.prob (Finset.univ \ E) = 1 - P.prob E := by
  rw [P.prob_sdiff (Finset.subset_univ E), P.prob_univ]

lemma prob_inter_add_sdiff (E F : Finset Ω) :
    P.prob (E ∩ F) + P.prob (F \ E) = P.prob F := by
  have hdisj : Disjoint (E ∩ F) (F \ E) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hunion : (E ∩ F) ∪ (F \ E) = F := by
    ext ω
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← P.prob_union_disjoint hdisj, hunion]

lemma prob_sdiff_eq_sub_inter (E F : Finset Ω) :
    P.prob (F \ E) = P.prob F - P.prob (E ∩ F) := by
  linarith [P.prob_inter_add_sdiff E F]

lemma prob_union_le (E F : Finset Ω) :
    P.prob (E ∪ F) ≤ P.prob E + P.prob F := by
  have hunion : E ∪ F = E ∪ (F \ E) := by
    ext ω
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint E (F \ E) := Finset.disjoint_sdiff
  rw [hunion, P.prob_union_disjoint hdisj]
  linarith [P.prob_mono (Finset.sdiff_subset (s := F) (t := E))]

lemma prob_biUnion_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (E : ι → Finset Ω) :
    P.prob (S.biUnion E) ≤ ∑ i ∈ S, P.prob (E i) := by
  induction S using Finset.induction_on with
  | empty => simp [prob_empty]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (P.prob_union_le (E a) (s.biUnion E)) (by linarith)

lemma exists_pos_of_prob_pos {E : Finset Ω} (h : 0 < P.prob E) :
    ∃ ω ∈ E, 0 < P.w ω := by
  by_contra hall
  push Not at hall
  have hle : P.prob E ≤ 0 := Finset.sum_nonpos (fun ω hω => hall ω hω)
  linarith

lemma condProb_nonneg (E F : Finset Ω) : 0 ≤ P.condProb E F :=
  div_nonneg (P.prob_nonneg (E ∩ F)) (P.prob_nonneg F)

lemma condProb_le_one (E F : Finset Ω) : P.condProb E F ≤ 1 := by
  unfold condProb
  rcases eq_or_lt_of_le (P.prob_nonneg F) with h0 | hpos
  · rw [← h0, div_zero]
    linarith
  · exact (div_le_one hpos).mpr (P.prob_mono Finset.inter_subset_right)

lemma prob_inter_eq_condProb_mul {E F : Finset Ω} (hF : 0 < P.prob F) :
    P.prob (E ∩ F) = P.condProb E F * P.prob F := by
  unfold condProb
  exact (div_mul_cancel₀ _ (ne_of_gt hF)).symm

lemma expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, P.sum_w, one_mul]

lemma expect_add (X Y : Ω → ℝ) :
    P.expect (fun ω => X ω + Y ω) = P.expect X + P.expect Y := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sub (X Y : Ω → ℝ) :
    P.expect (fun ω => X ω - Y ω) = P.expect X - P.expect Y := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expect_smul (c : ℝ) (X : Ω → ℝ) :
    P.expect (fun ω => c * X ω) = c * P.expect X := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  ring

lemma expect_neg (X : Ω → ℝ) :
    P.expect (fun ω => -X ω) = -P.expect X := by
  unfold expect
  simp_rw [mul_neg, Finset.sum_neg_distrib]

lemma expect_sum {ι : Type*} (S : Finset ι) (X : ι → Ω → ℝ) :
    P.expect (fun ω => ∑ i ∈ S, X i ω) = ∑ i ∈ S, P.expect (X i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_nonneg {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ P.expect X :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (P.w_nonneg ω) (hX ω))

lemma expect_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : P.expect X ≤ P.expect Y :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.w_nonneg ω))

lemma expect_indicator (E : Finset Ω) :
    P.expect (fun ω => if ω ∈ E then (1 : ℝ) else 0) = P.prob E := by
  unfold expect prob
  simp

/-- Markov's inequality on a finite probability space. -/
theorem markov_ineq {X : Ω → ℝ} {t : ℝ} (hX : ∀ ω, 0 ≤ X ω) (ht : 0 < t) :
    P.prob (Finset.univ.filter (fun ω => t ≤ X ω)) ≤ P.expect X / t := by
  rw [le_div_iff₀ ht]
  have h1 : P.prob (Finset.univ.filter (fun ω => t ≤ X ω)) * t
      = ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ X ω), P.w ω * t := by
    unfold prob
    rw [Finset.sum_mul]
  rw [h1]
  calc
    ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ X ω), P.w ω * t
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ X ω), P.w ω * X ω :=
      Finset.sum_le_sum (fun ω hω =>
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (P.w_nonneg ω))
    _ ≤ ∑ ω ∈ Finset.univ, P.w ω * X ω :=
      Finset.sum_le_univ_sum_of_nonneg (fun ω => mul_nonneg (P.w_nonneg ω) (hX ω))
    _ = P.expect X := rfl

/-- Exponential Markov (Chernoff) inequality for any `lam ≥ 0` and any `t : ℝ`. -/
theorem exp_markov_ineq {X : Ω → ℝ} {lam t : ℝ} (hlam : 0 ≤ lam) :
    P.prob (Finset.univ.filter (fun ω => t ≤ X ω)) ≤
      Real.exp (-lam * t) * P.expect (fun ω => Real.exp (lam * X ω)) := by
  have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos (lam * t)
  have hmark := P.markov_ineq
    (X := fun ω => Real.exp (lam * X ω))
    (t := Real.exp (lam * t))
    (fun ω => le_of_lt (Real.exp_pos _))
    hexp_pos
  have hsub : Finset.univ.filter (fun ω => t ≤ X ω) ⊆
      Finset.univ.filter (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
  calc
    P.prob (Finset.univ.filter (fun ω => t ≤ X ω))
        ≤ P.prob (Finset.univ.filter (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω))) :=
      P.prob_mono hsub
    _ ≤ P.expect (fun ω => Real.exp (lam * X ω)) / Real.exp (lam * t) := hmark
    _ = Real.exp (-lam * t) * P.expect (fun ω => Real.exp (lam * X ω)) := by
      rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg, neg_mul]

end Basic

/-- Uniform probability space on a finite nonempty type. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] :
    FinProbSpace Ω where
  w _ := (1 : ℝ) / (Fintype.card Ω : ℝ)
  w_nonneg _ := by positivity
  sum_w := by
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hc]

/-- Bernoulli probability space on `Bool` with `P(true) = p` and `P(false) = 1 - p`. -/
def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinProbSpace Bool where
  w b := if b then p else 1 - p
  w_nonneg b := by cases b <;> simp <;> linarith
  sum_w := by simp

lemma bernoulli_prob_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (FinProbSpace.bernoulli p hp0 hp1).prob {true} = p := by
  simp [prob, bernoulli]

lemma bernoulli_expect_ind {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (FinProbSpace.bernoulli p hp0 hp1).expect (fun b => if b then (1 : ℝ) else 0) = p := by
  simp [expect, bernoulli]

/-- Binary product probability space `P × Q`. -/
def prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
    (P : FinProbSpace Ω₁) (Q : FinProbSpace Ω₂) : FinProbSpace (Ω₁ × Ω₂) where
  w p := P.w p.1 * Q.w p.2
  w_nonneg p := mul_nonneg (P.w_nonneg p.1) (Q.w_nonneg p.2)
  sum_w := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_w, mul_one, P.sum_w]

/-- Finite product probability space `∏ i, P i`. -/
def pi {V : Type*} [Fintype V] [DecidableEq V] {Ω : V → Type*}
    [∀ v, Fintype (Ω v)] [∀ v, DecidableEq (Ω v)]
    (Q : ∀ v, FinProbSpace (Ω v)) : FinProbSpace (∀ v, Ω v) where
  w f := ∏ v, (Q v).w (f v)
  w_nonneg f := Finset.prod_nonneg (fun v _ => (Q v).w_nonneg (f v))
  sum_w := by
    rw [← Fintype.prod_sum (fun v a => (Q v).w a)]
    exact Finset.prod_eq_one (fun v _ => (Q v).sum_w)

lemma pi_expect_prod {V : Type*} [Fintype V] [DecidableEq V] {Ω : V → Type*}
    [∀ v, Fintype (Ω v)] [∀ v, DecidableEq (Ω v)]
    (Q : ∀ v, FinProbSpace (Ω v)) (F : ∀ v, Ω v → ℝ) :
    (FinProbSpace.pi Q).expect (fun f => ∏ v, F v (f v)) =
      ∏ v, (Q v).expect (F v) := by
  unfold expect pi
  simp only
  have h1 : ∀ f : ∀ v, Ω v,
      (∏ v, (Q v).w (f v)) * (∏ v, F v (f v)) = ∏ v, (Q v).w (f v) * F v (f v) :=
    fun f => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun v a => (Q v).w a * F v a)).symm

lemma pi_expect_coord {V : Type*} [Fintype V] [DecidableEq V] {Ω : V → Type*}
    [∀ v, Fintype (Ω v)] [∀ v, DecidableEq (Ω v)]
    (Q : ∀ v, FinProbSpace (Ω v)) (v₀ : V) (g : Ω v₀ → ℝ) :
    (FinProbSpace.pi Q).expect (fun f => g (f v₀)) = (Q v₀).expect g := by
  let F : ∀ v, Ω v → ℝ := fun v a => if h : v = v₀ then g (h ▸ a) else 1
  have hprod : ∀ f : ∀ v, Ω v, (∏ v, F v (f v)) = g (f v₀) := by
    intro f
    rw [Finset.prod_eq_single v₀]
    · simp [F]
    · intro v _ hv
      simp [F, hv]
    · intro h
      exact (h (Finset.mem_univ v₀)).elim
  have hexp : ∀ v, (Q v).expect (F v) = if h : v = v₀ then (Q v₀).expect g else 1 := by
    intro v
    by_cases hv : v = v₀
    · subst hv
      simp [F]
    · simp [F, hv, expect_const]
  calc
    (FinProbSpace.pi Q).expect (fun f => g (f v₀))
        = (FinProbSpace.pi Q).expect (fun f => ∏ v, F v (f v)) := by
          simp_rw [hprod]
    _ = ∏ v, (Q v).expect (F v) := pi_expect_prod Q F
    _ = (Q v₀).expect g := by
      rw [Finset.prod_eq_single v₀]
      · simp [hexp]
      · intro v _ hv
        simp [hexp, hv]
      · intro h
        exact (h (Finset.mem_univ v₀)).elim

/-- Functions depending on disjoint coordinate sets of a finite product probability space
have factorizing expectation. -/
theorem pi_expect_mul_of_disjoint_support {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : V → Type*} [∀ v, Fintype (Ω v)] [∀ v, DecidableEq (Ω v)]
    (Q : ∀ v, FinProbSpace (Ω v)) {U W : Finset V} (hdisj : Disjoint U W)
    {g₁ g₂ : (∀ v, Ω v) → ℝ}
    (hg₁ : ∀ f₁ f₂, (∀ v ∈ U, f₁ v = f₂ v) → g₁ f₁ = g₁ f₂)
    (hg₂ : ∀ f₁ f₂, (∀ v ∈ W, f₁ v = f₂ v) → g₂ f₁ = g₂ f₂) :
    (FinProbSpace.pi Q).expect (fun f => g₁ f * g₂ f) =
      (FinProbSpace.pi Q).expect g₁ * (FinProbSpace.pi Q).expect g₂ := by
  have hne : ∀ v, Nonempty (Ω v) := fun v => (Q v).nonempty
  let e : (∀ v, Ω v) ≃ (∀ v : {v // v ∈ U}, Ω v.1) × (∀ v : {v // v ∉ U}, Ω v.1) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ U) Ω
  let b₁ : ∀ v : {v // v ∈ U}, Ω v.1 := fun v => (hne v.1).some
  let b₂ : ∀ v : {v // v ∉ U}, Ω v.1 := fun v => (hne v.1).some
  let G₁ : (∀ v : {v // v ∈ U}, Ω v.1) → ℝ := fun x => g₁ (e.symm (x, b₂))
  let G₂ : (∀ v : {v // v ∉ U}, Ω v.1) → ℝ := fun y => g₂ (e.symm (b₁, y))
  let w₁ : (∀ v : {v // v ∈ U}, Ω v.1) → ℝ := fun x => ∏ v : {v // v ∈ U}, (Q v.1).w (x v)
  let w₂ : (∀ v : {v // v ∉ U}, Ω v.1) → ℝ := fun y => ∏ v : {v // v ∉ U}, (Q v.1).w (y v)
  have hG₁ : ∀ x y, g₁ (e.symm (x, y)) = G₁ x := by
    intro x y
    apply hg₁
    intro v hv
    simp [e, Equiv.piEquivPiSubtypeProd, hv]
  have hG₂ : ∀ x y, g₂ (e.symm (x, y)) = G₂ y := by
    intro x y
    apply hg₂
    intro v hv
    have hvU : v ∉ U := Finset.disjoint_right.mp hdisj hv
    simp [e, Equiv.piEquivPiSubtypeProd, hvU]
  have hw : ∀ x y, (FinProbSpace.pi Q).w (e.symm (x, y)) = w₁ x * w₂ y := by
    intro x y
    unfold pi
    simp only [w₁, w₂]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ U)
      (fun v => (Q v).w (e.symm (x, y) v))]
    congr 1
    · refine Finset.prod_congr (by ext z; simp) (fun v _ => ?_)
      simp [e, Equiv.piEquivPiSubtypeProd, v.2]
    · refine Finset.prod_congr (by ext z; simp) (fun v _ => ?_)
      simp [e, Equiv.piEquivPiSubtypeProd, v.2]
  have hw₁_sum : ∑ x, w₁ x = 1 := by
    simp only [w₁]
    rw [← Fintype.prod_sum (fun (v : {v // v ∈ U}) a => (Q v.1).w a)]
    exact Finset.prod_eq_one (fun v _ => (Q v.1).sum_w)
  have hw₂_sum : ∑ y, w₂ y = 1 := by
    simp only [w₂]
    rw [← Fintype.prod_sum (fun (v : {v // v ∉ U}) a => (Q v.1).w a)]
    exact Finset.prod_eq_one (fun v _ => (Q v.1).sum_w)
  have hfactor : ∀ (h₁ : (∀ v : {v // v ∈ U}, Ω v.1) → ℝ)
      (h₂ : (∀ v : {v // v ∉ U}, Ω v.1) → ℝ),
      (∑ f : ∀ v, Ω v, (FinProbSpace.pi Q).w f * (h₁ (e f).1 * h₂ (e f).2)) =
        (∑ x, w₁ x * h₁ x) * (∑ y, w₂ y * h₂ y) := by
    intro h₁ h₂
    rw [Fintype.sum_equiv e _ (fun p => (w₁ p.1 * w₂ p.2) * (h₁ p.1 * h₂ p.2))]
    · rw [Fintype.sum_prod_type]
      simp_rw [show ∀ x y, (w₁ x * w₂ y) * (h₁ x * h₂ y) = (w₁ x * h₁ x) * (w₂ y * h₂ y)
        from fun x y => by ring]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro f
      have hsymm : e.symm ((e f).1, (e f).2) = f := by simp
      rw [← hsymm, hw, hsymm]
  have he12 : (FinProbSpace.pi Q).expect (fun f => g₁ f * g₂ f) =
      (∑ x, w₁ x * G₁ x) * (∑ y, w₂ y * G₂ y) := by
    unfold expect
    rw [← hfactor G₁ G₂]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have hsymm : e.symm ((e f).1, (e f).2) = f := by simp
    rw [← hG₁ (e f).1 (e f).2, ← hG₂ (e f).1 (e f).2, hsymm]
  have he1 : (FinProbSpace.pi Q).expect g₁ = ∑ x, w₁ x * G₁ x := by
    unfold expect
    have h := hfactor G₁ (fun _ => 1)
    simp only [mul_one, hw₂_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have hsymm : e.symm ((e f).1, (e f).2) = f := by simp
    rw [← hG₁ (e f).1 (e f).2, hsymm]
  have he2 : (FinProbSpace.pi Q).expect g₂ = ∑ y, w₂ y * G₂ y := by
    unfold expect
    have h := hfactor (fun _ => 1) G₂
    simp only [mul_one, one_mul, hw₁_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have hsymm : e.symm ((e f).1, (e f).2) = f := by simp
    rw [← hG₂ (e f).1 (e f).2, hsymm]
  rw [he12, he1, he2]

/-- Events depending on disjoint coordinate sets of a finite product probability space
are independent. -/
theorem pi_prob_inter_of_disjoint_support {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : V → Type*} [∀ v, Fintype (Ω v)] [∀ v, DecidableEq (Ω v)]
    (Q : ∀ v, FinProbSpace (Ω v)) {U W : Finset V} (hdisj : Disjoint U W)
    {E F : Finset (∀ v, Ω v)}
    (hE : ∀ f₁ f₂, (∀ v ∈ U, f₁ v = f₂ v) → (f₁ ∈ E ↔ f₂ ∈ E))
    (hF : ∀ f₁ f₂, (∀ v ∈ W, f₁ v = f₂ v) → (f₁ ∈ F ↔ f₂ ∈ F)) :
    (FinProbSpace.pi Q).prob (E ∩ F) =
      (FinProbSpace.pi Q).prob E * (FinProbSpace.pi Q).prob F := by
  have hind := pi_expect_mul_of_disjoint_support Q hdisj
    (g₁ := fun f => if f ∈ E then (1 : ℝ) else 0)
    (g₂ := fun f => if f ∈ F then (1 : ℝ) else 0)
    (fun f₁ f₂ h => by simp [hE f₁ f₂ h])
    (fun f₁ f₂ h => by simp [hF f₁ f₂ h])
  rw [expect_indicator, expect_indicator] at hind
  rw [← expect_indicator]
  rw [← hind]
  unfold expect
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases hfE : f ∈ E <;> by_cases hfF : f ∈ F <;> simp [hfE, hfF]

end FinProbSpace

/-! ## Section 2: Asymmetric Lovasz Local Lemma -/

/-- The event that none of the bad events `A j` for `j ∈ S` occur, i.e., `⋂_{j ∈ S} (A j)ᶜ`. -/
def avoid {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ A j)

lemma mem_avoid {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : ι → Finset Ω} {S : Finset ι} {ω : Ω} :
    ω ∈ avoid A S ↔ ∀ j ∈ S, ω ∉ A j := by
  simp [avoid]

lemma avoid_empty {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : ι → Finset Ω) : avoid A (∅ : Finset ι) = Finset.univ := by
  ext ω
  simp [avoid]

lemma avoid_eq_sdiff_biUnion {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : ι → Finset Ω) (S : Finset ι) :
    avoid A S = Finset.univ \ S.biUnion A := by
  ext ω
  simp [avoid]

lemma avoid_eq_inf {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : ι → Finset Ω) (S : Finset ι) :
    avoid A S = S.inf (fun j => Finset.univ \ A j) := by
  induction S using Finset.cons_induction with
  | empty =>
    ext ω
    simp [avoid]
  | cons a s ha ih =>
    ext ω
    simp only [Finset.inf_cons, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, ← ih, mem_avoid, Finset.mem_cons]
    constructor
    · intro h
      exact ⟨h a (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩
    · rintro ⟨ha', hs⟩ j (rfl | hj)
      · exact ha'
      · exact hs j hj

lemma avoid_insert {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (A : ι → Finset Ω) (i : ι) (S : Finset ι) :
    avoid A (insert i S) = avoid A S \ A i := by
  ext ω
  simp only [mem_avoid, Finset.mem_insert, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Or.inr hj), h i (Or.inl rfl)⟩
  · rintro ⟨hS, hi⟩ j (rfl | hj)
    · exact hi
    · exact hS j hj

lemma avoid_union {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (A : ι → Finset Ω) (S₁ S₂ : Finset ι) :
    avoid A (S₁ ∪ S₂) = avoid A S₁ ∩ avoid A S₂ := by
  ext ω
  simp only [mem_avoid, Finset.mem_union, Finset.mem_inter]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
  · rintro ⟨h1, h2⟩ j (hj | hj)
    · exact h1 j hj
    · exact h2 j hj

lemma avoid_anti {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : ι → Finset Ω) {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    avoid A S₂ ⊆ avoid A S₁ := by
  intro ω hω
  rw [mem_avoid] at hω ⊢
  exact fun j hj => hω j (h hj)

/-- Helper for product spaces: if each bad event `A i` depends only on coordinates in `supp i`,
and `Γ i` contains all `j ≠ i` whose support meets `supp i`, then the LLL mutual independence
hypothesis holds automatically. -/
theorem pi_lll_indep {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {Ω : V → Type*} [∀ v, Fintype (Ω v)] [∀ v, DecidableEq (Ω v)]
    (Q : ∀ v, FinProbSpace (Ω v))
    (A : ι → Finset (∀ v, Ω v)) (supp : ι → Finset V) (Γ : ι → Finset ι)
    (hsupp : ∀ i f₁ f₂, (∀ v ∈ supp i, f₁ v = f₂ v) → (f₁ ∈ A i ↔ f₂ ∈ A i))
    (hΓ : ∀ i j, j ∉ insert i (Γ i) → Disjoint (supp i) (supp j)) :
    ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      (FinProbSpace.pi Q).prob (A i ∩ avoid A S) =
        (FinProbSpace.pi Q).prob (A i) * (FinProbSpace.pi Q).prob (avoid A S) := by
  intro i S hdisj
  refine FinProbSpace.pi_prob_inter_of_disjoint_support Q (U := supp i) (W := S.biUnion supp)
    ?_ (hsupp i) ?_
  · rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hΓ i j (Finset.disjoint_left.mp hdisj hj)
  · intro f₁ f₂ hagree
    simp only [mem_avoid]
    refine forall₂_congr (fun j hj => ?_)
    have hsub : ∀ v ∈ supp j, f₁ v = f₂ v :=
      fun v hv => hagree v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)
    exact not_congr (hsupp j f₁ f₂ hsub)

/-- Core strong-induction lemma for the Asymmetric Lovasz Local Lemma:
for every `S : Finset ι`,
(1) `∏ j ∈ S, (1 - x j) ≤ P.prob (avoid A S)` (hence `0 < P.prob (avoid A S)`), and
(2) for every `i ∉ S`, `P.prob (A i ∩ avoid A S) ≤ x i * P.prob (avoid A S)`. -/
theorem asymmetric_lll_ind {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (P : FinProbSpace Ω) (A : ι → Finset Ω) (Γ : ι → Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P.prob (A i ∩ avoid A S) = P.prob (A i) * P.prob (avoid A S))
    (hbound : ∀ i, P.prob (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∀ S : Finset ι,
      (∏ j ∈ S, (1 - x j) ≤ P.prob (avoid A S)) ∧
      (∀ i, i ∉ S → P.prob (A i ∩ avoid A S) ≤ x i * P.prob (avoid A S)) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    have hlower : ∏ j ∈ S, (1 - x j) ≤ P.prob (avoid A S) := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
      · simp [avoid_empty, FinProbSpace.prob_univ]
      · let S' := S.erase k
        have hS'card : S'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hk
        have hih := ih S'.card hS'card S' rfl
        have hkS' : k ∉ S' := Finset.notMem_erase k S
        have hins : insert k S' = S := Finset.insert_erase hk
        have h1 : P.prob (avoid A S) = P.prob (avoid A S') - P.prob (A k ∩ avoid A S') := by
          rw [← hins, avoid_insert, P.prob_sdiff_eq_sub_inter]
        have h2 : P.prob (A k ∩ avoid A S') ≤ x k * P.prob (avoid A S') := hih.2 k hkS'
        have h3 : (1 - x k) * P.prob (avoid A S') ≤ P.prob (avoid A S) := by linarith
        have h1xk : 0 ≤ 1 - x k := by linarith [hx1 k]
        calc
          ∏ j ∈ S, (1 - x j) = (1 - x k) * ∏ j ∈ S', (1 - x j) := by
            rw [← hins, Finset.prod_insert hkS']
          _ ≤ (1 - x k) * P.prob (avoid A S') := mul_le_mul_of_nonneg_left hih.1 h1xk
          _ ≤ P.prob (avoid A S) := h3
    refine ⟨hlower, ?_⟩
    intro i hiS
    let S₁ := S ∩ Γ i
    let S₂ := S \ Γ i
    have hS_eq : S₁ ∪ S₂ = S := by
      ext j
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hS₁_sub : S₁ ⊆ Γ i := Finset.inter_subset_right
    have hdisj₁₂ : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
    have hdisj₂ : Disjoint S₂ (insert i (Γ i)) := by
      rw [Finset.disjoint_left]
      intro j hj2 hjins
      have hjS : j ∈ S := (Finset.mem_sdiff.mp hj2).1
      have hjG : j ∉ Γ i := (Finset.mem_sdiff.mp hj2).2
      rcases Finset.mem_insert.mp hjins with rfl | hmemG
      · exact hiS hjS
      · exact hjG hmemG
    have hpeel : ∀ R : Finset ι, R ⊆ S₁ →
        (∏ j ∈ R, (1 - x j)) * P.prob (avoid A S₂) ≤ P.prob (avoid A (R ∪ S₂)) := by
      intro R
      induction R using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert k R' hkR' ihR =>
        intro hsub
        have hR'sub : R' ⊆ S₁ := subset_trans (Finset.subset_insert k R') hsub
        have hkS₁ : k ∈ S₁ := hsub (Finset.mem_insert_self k R')
        have hkS₂ : k ∉ S₂ := Finset.disjoint_left.mp hdisj₁₂ hkS₁
        have hkU : k ∉ R' ∪ S₂ := by
          simp [hkR', hkS₂]
        have hlt : (R' ∪ S₂).card < n := by
          rw [← hcard, ← hS_eq]
          have hss : R' ∪ S₂ ⊂ insert k R' ∪ S₂ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.union_subset_union_left (Finset.subset_insert k R'), ?_⟩
            intro heq
            have : k ∈ R' ∪ S₂ := heq ▸ Finset.mem_union_left S₂ (Finset.mem_insert_self k R')
            exact hkU this
          have hle : (insert k R' ∪ S₂).card ≤ (S₁ ∪ S₂).card :=
            Finset.card_le_card (Finset.union_subset_union_left hsub)
          exact lt_of_lt_of_le (Finset.card_lt_card hss) hle
        have hihR := ih (R' ∪ S₂).card hlt (R' ∪ S₂) rfl
        have hstep : P.prob (A k ∩ avoid A (R' ∪ S₂)) ≤ x k * P.prob (avoid A (R' ∪ S₂)) :=
          hihR.2 k hkU
        have hdiff : P.prob (avoid A (insert k R' ∪ S₂)) =
            P.prob (avoid A (R' ∪ S₂)) - P.prob (A k ∩ avoid A (R' ∪ S₂)) := by
          rw [Finset.insert_union, avoid_insert, P.prob_sdiff_eq_sub_inter]
        have h1xk : 0 ≤ 1 - x k := by linarith [hx1 k]
        calc
          (∏ j ∈ insert k R', (1 - x j)) * P.prob (avoid A S₂)
              = (1 - x k) * ((∏ j ∈ R', (1 - x j)) * P.prob (avoid A S₂)) := by
                rw [Finset.prod_insert hkR', mul_assoc]
          _ ≤ (1 - x k) * P.prob (avoid A (R' ∪ S₂)) :=
                mul_le_mul_of_nonneg_left (ihR hR'sub) h1xk
          _ ≤ P.prob (avoid A (insert k R' ∪ S₂)) := by linarith
    have hprod_le : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) := by
      rw [← Finset.prod_sdiff hS₁_sub]
      have h1 : ∏ j ∈ Γ i \ S₁, (1 - x j) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => by linarith [hx1 j]) (fun j _ => by linarith [hx0 j])
      have h2 : 0 ≤ ∏ j ∈ S₁, (1 - x j) :=
        Finset.prod_nonneg (fun j _ => by linarith [hx1 j])
      nlinarith
    have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
    have hmono : P.prob (A i ∩ avoid A S) ≤ P.prob (A i ∩ avoid A S₂) :=
      P.prob_mono (Finset.inter_subset_inter_left (avoid_anti A hS₂_sub))
    have hpeelS₁ : (∏ j ∈ S₁, (1 - x j)) * P.prob (avoid A S₂) ≤ P.prob (avoid A S) := by
      simpa [hS_eq] using hpeel S₁ Finset.Subset.rfl
    have hpS₂_nn : 0 ≤ P.prob (avoid A S₂) := P.prob_nonneg _
    calc
      P.prob (A i ∩ avoid A S)
          ≤ P.prob (A i ∩ avoid A S₂) := hmono
      _ = P.prob (A i) * P.prob (avoid A S₂) := hind i S₂ hdisj₂
      _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * P.prob (avoid A S₂) :=
            mul_le_mul_of_nonneg_right (hbound i) hpS₂_nn
      _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * P.prob (avoid A S₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (hx0 i)) hpS₂_nn
      _ = x i * ((∏ j ∈ S₁, (1 - x j)) * P.prob (avoid A S₂)) := by ring
      _ ≤ x i * P.prob (avoid A S) := mul_le_mul_of_nonneg_left hpeelS₁ (hx0 i)

/-- Positivity of `P.prob (avoid A S)` and conditional bound `P.condProb (A i) (avoid A S) ≤ x i`
under the Asymmetric LLL hypotheses. -/
theorem asymmetric_lll_condProb {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (P : FinProbSpace Ω) (A : ι → Finset Ω) (Γ : ι → Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P.prob (A i ∩ avoid A S) = P.prob (A i) * P.prob (avoid A S))
    (hbound : ∀ i, P.prob (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j))
    (S : Finset ι) :
    0 < P.prob (avoid A S) ∧ ∀ i, i ∉ S → P.condProb (A i) (avoid A S) ≤ x i := by
  have h := asymmetric_lll_ind P A Γ x hx0 hx1 hind hbound S
  have hpos : 0 < P.prob (avoid A S) :=
    lt_of_lt_of_le (Finset.prod_pos (fun j _ => by linarith [hx1 j])) h.1
  refine ⟨hpos, fun i hi => ?_⟩
  unfold FinProbSpace.condProb
  exact (div_le_iff₀ hpos).mpr (h.2 i hi)

/-- Asymmetric Lovasz Local Lemma: under the dependency-graph bound `P(A_i) ≤ x_i ∏_{j ∈ Γ_i} (1 - x_j)`,
`∏ i, (1 - x i) ≤ P.prob (avoid A Finset.univ)` and `0 < P.prob (avoid A Finset.univ)`. -/
theorem asymmetric_lll {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (A : ι → Finset Ω) (Γ : ι → Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P.prob (A i ∩ avoid A S) = P.prob (A i) * P.prob (avoid A S))
    (hbound : ∀ i, P.prob (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∏ i, (1 - x i) ≤ P.prob (avoid A Finset.univ) ∧ 0 < P.prob (avoid A Finset.univ) := by
  have h := (asymmetric_lll_ind P A Γ x hx0 hx1 hind hbound Finset.univ).1
  refine ⟨h, lt_of_lt_of_le (Finset.prod_pos (fun i _ => by linarith [hx1 i])) h⟩

/-- Existence corollary of the Asymmetric Lovasz Local Lemma: there is an outcome avoiding all
bad events with strictly positive weight. -/
theorem asymmetric_lll_exists {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (A : ι → Finset Ω) (Γ : ι → Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P.prob (A i ∩ avoid A S) = P.prob (A i) * P.prob (avoid A S))
    (hbound : ∀ i, P.prob (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∃ ω ∈ avoid A Finset.univ, 0 < P.w ω :=
  P.exists_pos_of_prob_pos (asymmetric_lll P A Γ x hx0 hx1 hind hbound).2

/-! ## Section 3: Symmetric Lovasz Local Lemma -/

/-- Elementary inequality `(1 - 1 / (d + 1))^d ≥ 1 / e` for all `d ≥ 1`. -/
lemma inv_exp_one_le_one_sub_inv_pow {d : ℕ} (hd : 1 ≤ d) :
    1 / Real.exp 1 ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hrew : (1 : ℝ) - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ := by
    field_simp
    ring
  have hle : (1 : ℝ) + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (d : ℝ))]
  have hpow : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
    have h1 : (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) hle d
    have h2 : (Real.exp (1 / (d : ℝ))) ^ d = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    linarith
  have hbase_pos : 0 < (1 + 1 / (d : ℝ)) ^ d := by positivity
  rw [hrew, inv_pow, one_div]
  exact (inv_le_inv₀ (Real.exp_pos 1) hbase_pos).mpr hpow

/-- Symmetric Lovasz Local Lemma: if every dependency neighborhood has size at most `d`,
every bad event has probability at most `p`, and `e * p * (d + 1) ≤ 1`, then
`0 < P.prob (avoid A Finset.univ)`. -/
theorem symmetric_lll {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (A : ι → Finset Ω) (Γ : ι → Finset ι) (d : ℕ) (p : ℝ)
    (hcard : ∀ i, (Γ i).card ≤ d)
    (hp : ∀ i, P.prob (A i) ≤ p)
    (hepd : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P.prob (A i ∩ avoid A S) = P.prob (A i) * P.prob (avoid A S)) :
    0 < P.prob (avoid A Finset.univ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hexp_gt : (1 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    refine (asymmetric_lll P A Γ (fun _ => 1 / Real.exp 1)
      (fun _ => by positivity)
      (fun _ => by rw [div_lt_one hexp_pos]; exact hexp_gt)
      hind ?_).2
    intro i
    have hGi : Γ i = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard i))
    rw [hGi, Finset.prod_empty, mul_one]
    have hp_le : p ≤ 1 / Real.exp 1 := by
      rw [le_div_iff₀ hexp_pos]
      have : Real.exp 1 * p ≤ 1 := by simpa using hepd
      linarith
    exact le_trans (hp i) hp_le
  · have hd1 : 1 ≤ d := hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    let x : ι → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    refine (asymmetric_lll P A Γ x
      (fun _ => by positivity)
      (fun _ => by rw [div_lt_one hd1_pos]; linarith)
      hind ?_).2
    intro i
    have hbase0 : 0 ≤ (1 : ℝ) - 1 / ((d : ℝ) + 1) := by
      have : 1 / ((d : ℝ) + 1) ≤ 1 := (div_le_one hd1_pos).mpr (by linarith)
      linarith
    have hbase1 : (1 : ℝ) - 1 / ((d : ℝ) + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
      linarith
    have hpow_ge : (1 - 1 / ((d : ℝ) + 1)) ^ d ≤ ∏ j ∈ Γ i, (1 - x j) := by
      simp only [x, Finset.prod_const]
      exact pow_le_pow_of_le_one hbase0 hbase1 (hcard i)
    have hinv_e : 1 / Real.exp 1 ≤ ∏ j ∈ Γ i, (1 - x j) :=
      le_trans (inv_exp_one_le_one_sub_inv_pow hd1) hpow_ge
    have hp_le : p ≤ (1 / ((d : ℝ) + 1)) * (1 / Real.exp 1) := by
      rw [one_div_mul_one_div, le_div_iff₀ (mul_pos hd1_pos hexp_pos)]
      nlinarith
    calc
      P.prob (A i) ≤ p := hp i
      _ ≤ (1 / ((d : ℝ) + 1)) * (1 / Real.exp 1) := hp_le
      _ ≤ x i * ∏ j ∈ Γ i, (1 - x j) :=
            mul_le_mul_of_nonneg_left hinv_e (by positivity)

/-- Existence corollary of the Symmetric Lovasz Local Lemma. -/
theorem symmetric_lll_exists {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (A : ι → Finset Ω) (Γ : ι → Finset ι) (d : ℕ) (p : ℝ)
    (hcard : ∀ i, (Γ i).card ≤ d)
    (hp : ∀ i, P.prob (A i) ≤ p)
    (hepd : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P.prob (A i ∩ avoid A S) = P.prob (A i) * P.prob (avoid A S)) :
    ∃ ω ∈ avoid A Finset.univ, 0 < P.w ω :=
  P.exists_pos_of_prob_pos (symmetric_lll P A Γ d p hcard hp hepd hind)

/-! ## Section 4: Supermartingale Exponential Bound (6.4) -/

/-- Elementary convexity inequality `exp t ≤ 1 + 2 * t` for `t ∈ [0, 1]`. -/
lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + 2 * t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have hexp3 : Real.exp 1 ≤ 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  nlinarith

/-- Elementary inequality `1 + 2 * t ≤ exp (2 * t)` for all `t : ℝ`. -/
lemma one_add_two_mul_le_exp (t : ℝ) : 1 + 2 * t ≤ Real.exp (2 * t) := by
  linarith [Real.add_one_le_exp (2 * t)]

/-- One-step multiplicative supermartingale bound on fibers of a history map `hist : Ω → α`:
if `Y ≥ 0` is constant on fibers of `hist`, `0 ≤ Z ≤ 1`, and on every fiber `E[Z | hist = a] ≤ c`,
then `E[Y * exp(Z - 2c)] ≤ E[Y]`. -/
theorem supermartingale_exp_step_fiber {Ω α : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (P : FinProbSpace Ω) (hist : Ω → α) (Y Z : Ω → ℝ) (c : ℝ)
    (hY0 : ∀ ω, 0 ≤ Y ω)
    (hYmeas : ∀ ω₁ ω₂, hist ω₁ = hist ω₂ → Y ω₁ = Y ω₂)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hcond : ∀ a : α,
      ∑ ω ∈ Finset.univ.filter (fun ω => hist ω = a), P.w ω * Z ω ≤
        c * P.prob (Finset.univ.filter (fun ω => hist ω = a))) :
    P.expect (fun ω => Y ω * Real.exp (Z ω - 2 * c)) ≤ P.expect Y := by
  have hstep1 : P.expect (fun ω => Y ω * Real.exp (Z ω)) ≤
      P.expect (fun ω => Y ω * (1 + 2 * Z ω)) :=
    P.expect_mono (fun ω =>
      mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul (hZ0 ω) (hZ1 ω)) (hY0 ω))
  have hfiber : P.expect (fun ω => Y ω * (1 + 2 * Z ω)) ≤
      Real.exp (2 * c) * P.expect Y := by
    unfold FinProbSpace.expect
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image hist) (g := hist)
      (fun ω hω => Finset.mem_image_of_mem hist hω)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image hist) (g := hist)
      (fun ω hω => Finset.mem_image_of_mem hist hω)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rcases Finset.mem_image.mp ha with ⟨ω₀, _, hω₀⟩
    let F := Finset.univ.filter (fun ω => hist ω = a)
    have hYF : ∀ ω ∈ F, Y ω = Y ω₀ := fun ω hω =>
      hYmeas ω ω₀ ((Finset.mem_filter.mp hω).2.trans hω₀.symm)
    have hLHS : ∑ ω ∈ F, P.w ω * (Y ω * (1 + 2 * Z ω)) =
        Y ω₀ * (P.prob F + 2 * ∑ ω ∈ F, P.w ω * Z ω) := by
      have hrew : ∀ ω ∈ F,
          P.w ω * (Y ω * (1 + 2 * Z ω)) = Y ω₀ * P.w ω + Y ω₀ * (2 * (P.w ω * Z ω)) := by
        intro ω hω
        rw [hYF ω hω]
        ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]
      unfold FinProbSpace.prob
      ring
    have hRHS : Real.exp (2 * c) * ∑ ω ∈ F, P.w ω * Y ω =
        Real.exp (2 * c) * (Y ω₀ * P.prob F) := by
      have hrew : ∀ ω ∈ F, P.w ω * Y ω = Y ω₀ * P.w ω := by
        intro ω hω
        rw [hYF ω hω, mul_comm]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      rfl
    rw [hLHS, hRHS]
    have hcF : ∑ ω ∈ F, P.w ω * Z ω ≤ c * P.prob F := hcond a
    have h1 : P.prob F + 2 * ∑ ω ∈ F, P.w ω * Z ω ≤ (1 + 2 * c) * P.prob F := by linarith
    have h2 : (1 + 2 * c) * P.prob F ≤ Real.exp (2 * c) * P.prob F :=
      mul_le_mul_of_nonneg_right (one_add_two_mul_le_exp c) (P.prob_nonneg F)
    have h3 : Y ω₀ * (P.prob F + 2 * ∑ ω ∈ F, P.w ω * Z ω) ≤
        Y ω₀ * (Real.exp (2 * c) * P.prob F) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h2) (hY0 ω₀)
    linarith
  have hcombined : P.expect (fun ω => Y ω * Real.exp (Z ω)) ≤ Real.exp (2 * c) * P.expect Y :=
    le_trans hstep1 hfiber
  have hrew : P.expect (fun ω => Y ω * Real.exp (Z ω - 2 * c)) =
      Real.exp (-(2 * c)) * P.expect (fun ω => Y ω * Real.exp (Z ω)) := by
    rw [← P.expect_smul]
    unfold FinProbSpace.expect
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    dsimp only
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    ring
  rw [hrew]
  calc
    Real.exp (-(2 * c)) * P.expect (fun ω => Y ω * Real.exp (Z ω))
        ≤ Real.exp (-(2 * c)) * (Real.exp (2 * c) * P.expect Y) :=
          mul_le_mul_of_nonneg_left hcombined (le_of_lt (Real.exp_pos _))
    _ = P.expect Y := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- One-step multiplicative supermartingale bound on a finite partition `parts` of `Finset.univ`. -/
theorem supermartingale_exp_step_partition {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (parts : Finset (Finset Ω))
    (hcover : ∀ ω, ∃ F ∈ parts, ω ∈ F)
    (hdisj : (parts : Set (Finset Ω)).PairwiseDisjoint id)
    (Y Z : Ω → ℝ) (c : ℝ)
    (hY0 : ∀ ω, 0 ≤ Y ω)
    (hYconst : ∀ F ∈ parts, ∀ ω₁ ∈ F, ∀ ω₂ ∈ F, Y ω₁ = Y ω₂)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hcond : ∀ F ∈ parts, ∑ ω ∈ F, P.w ω * Z ω ≤ c * P.prob F) :
    P.expect (fun ω => Y ω * Real.exp (Z ω - 2 * c)) ≤ P.expect Y := by
  let hist : Ω → Finset Ω := fun ω => Classical.choose (hcover ω)
  have hhist_mem : ∀ ω, hist ω ∈ parts ∧ ω ∈ hist ω := fun ω => Classical.choose_spec (hcover ω)
  have hfiber_eq : ∀ F ∈ parts, Finset.univ.filter (fun ω => hist ω = F) = F := by
    intro F hF
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro heq
      rw [← heq]
      exact (hhist_mem ω).2
    · intro hωF
      by_contra hne
      have hd := hdisj (hhist_mem ω).1 hF hne
      exact Finset.disjoint_left.mp hd (hhist_mem ω).2 hωF
  refine supermartingale_exp_step_fiber P hist Y Z c hY0 ?_ hZ0 hZ1 ?_
  · intro ω₁ ω₂ heq
    exact hYconst (hist ω₁) (hhist_mem ω₁).1 ω₁ (hhist_mem ω₁).2 ω₂ (heq ▸ (hhist_mem ω₂).2)
  · intro F
    by_cases hF : F ∈ parts
    · rw [hfiber_eq F hF]
      exact hcond F hF
    · have hemp : Finset.univ.filter (fun ω => hist ω = F) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _ heq
        exact hF (heq ▸ (hhist_mem ω).1)
      rw [hemp, Finset.sum_empty, FinProbSpace.prob_empty, mul_zero]

/-- Abstract finite-step multiplicative supermartingale tail bound (6.4):
if `E[exp(∑_{j ≤ k} (Z_j - 2 c_j))] ≤ E[exp(∑_{j < k} (Z_j - 2 c_j))]` for all `k < N`,
then `P(∑_{j < N} Z_j ≥ t) ≤ exp(2 ∑_{j < N} c_j - t)`. -/
theorem supermartingale_exp_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (Z : ℕ → Ω → ℝ) (c : ℕ → ℝ) (N : ℕ)
    (hsuper : ∀ k < N,
      P.expect (fun ω => Real.exp (∑ j ∈ Finset.range (k + 1), (Z j ω - 2 * c j))) ≤
        P.expect (fun ω => Real.exp (∑ j ∈ Finset.range k, (Z j ω - 2 * c j))))
    (t : ℝ) :
    P.prob (Finset.univ.filter (fun ω => t ≤ ∑ j ∈ Finset.range N, Z j ω)) ≤
      Real.exp (2 * (∑ j ∈ Finset.range N, c j) - t) := by
  have hM_le_one : ∀ m ≤ N,
      P.expect (fun ω => Real.exp (∑ j ∈ Finset.range m, (Z j ω - 2 * c j))) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [FinProbSpace.expect_const]
    | succ k ih =>
      intro hk
      exact le_trans (hsuper k (Nat.lt_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))
  have hN : P.expect (fun ω => Real.exp (∑ j ∈ Finset.range N, (Z j ω - 2 * c j))) ≤ 1 :=
    hM_le_one N le_rfl
  have hmark := P.exp_markov_ineq
    (X := fun ω => ∑ j ∈ Finset.range N, Z j ω) (lam := 1) (t := t) (by norm_num)
  have hexp_eq : P.expect (fun ω => Real.exp (1 * ∑ j ∈ Finset.range N, Z j ω)) =
      Real.exp (2 * ∑ j ∈ Finset.range N, c j) *
        P.expect (fun ω => Real.exp (∑ j ∈ Finset.range N, (Z j ω - 2 * c j))) := by
    rw [← P.expect_smul]
    unfold FinProbSpace.expect
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    dsimp only
    congr 1
    rw [one_mul, ← Real.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  calc
    P.prob (Finset.univ.filter (fun ω => t ≤ ∑ j ∈ Finset.range N, Z j ω))
        ≤ Real.exp (-1 * t) * P.expect (fun ω => Real.exp (1 * ∑ j ∈ Finset.range N, Z j ω)) :=
          hmark
    _ = Real.exp (-1 * t) * (Real.exp (2 * ∑ j ∈ Finset.range N, c j) *
          P.expect (fun ω => Real.exp (∑ j ∈ Finset.range N, (Z j ω - 2 * c j)))) := by
          rw [hexp_eq]
    _ ≤ Real.exp (-1 * t) * (Real.exp (2 * ∑ j ∈ Finset.range N, c j) * 1) := by
          gcongr
    _ = Real.exp (2 * (∑ j ∈ Finset.range N, c j) - t) := by
          rw [mul_one, ← Real.exp_add]
          congr 1
          ring

/-- Concrete supermartingale exponential bound (6.4) with a general finite filtration
`hist k : Ω → H k`: if `0 ≤ Z_k ≤ 1`, past variables `Z_0, ..., Z_{k-1}` are determined by
`hist k`, and `E[Z_k | hist k = a] ≤ c_k` for all `k < N`, then
`P(∑_{j < N} Z_j ≥ t) ≤ exp(2 ∑_{j < N} c_j - t)`. -/
theorem supermartingale_exp_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (Z : ℕ → Ω → ℝ) (c : ℕ → ℝ) (N : ℕ)
    (H : ℕ → Type*) [∀ k, DecidableEq (H k)] (hist : ∀ k, Ω → H k)
    (hZ0 : ∀ k < N, ∀ ω, 0 ≤ Z k ω)
    (hZ1 : ∀ k < N, ∀ ω, Z k ω ≤ 1)
    (hmeas : ∀ k < N, ∀ j < k, ∀ ω₁ ω₂, hist k ω₁ = hist k ω₂ → Z j ω₁ = Z j ω₂)
    (hcond : ∀ k < N, ∀ a : H k,
      ∑ ω ∈ Finset.univ.filter (fun ω => hist k ω = a), P.w ω * Z k ω ≤
        c k * P.prob (Finset.univ.filter (fun ω => hist k ω = a)))
    (t : ℝ) :
    P.prob (Finset.univ.filter (fun ω => t ≤ ∑ j ∈ Finset.range N, Z j ω)) ≤
      Real.exp (2 * (∑ j ∈ Finset.range N, c j) - t) := by
  refine supermartingale_exp_tail P Z c N ?_ t
  intro k hk
  have hstep := supermartingale_exp_step_fiber P (hist k)
    (Y := fun ω => Real.exp (∑ j ∈ Finset.range k, (Z j ω - 2 * c j)))
    (Z := Z k) (c := c k)
    (fun ω => le_of_lt (Real.exp_pos _))
    (fun ω₁ ω₂ heq => by
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hmeas k hk j (Finset.mem_range.mp hj) ω₁ ω₂ heq])
    (hZ0 k hk) (hZ1 k hk) (hcond k hk)
  have heq : P.expect (fun ω => Real.exp (∑ j ∈ Finset.range (k + 1), (Z j ω - 2 * c j))) =
      P.expect (fun ω => Real.exp (∑ j ∈ Finset.range k, (Z j ω - 2 * c j)) *
        Real.exp (Z k ω - 2 * c k)) := by
    unfold FinProbSpace.expect
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    dsimp only
    rw [Finset.sum_range_succ, Real.exp_add]
  rw [heq]
  exact hstep

/-- Self-filtration specialization of `supermartingale_exp_bound`: conditioning directly
on the history tuple `fun j : Fin k => Z j.1 ω`. -/
theorem supermartingale_exp_bound_self {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (Z : ℕ → Ω → ℝ) (c : ℕ → ℝ) (N : ℕ)
    (hZ0 : ∀ k < N, ∀ ω, 0 ≤ Z k ω)
    (hZ1 : ∀ k < N, ∀ ω, Z k ω ≤ 1)
    (hcond : ∀ k < N, ∀ a : Fin k → ℝ,
      ∑ ω ∈ Finset.univ.filter (fun ω => (fun j : Fin k => Z j.1 ω) = a), P.w ω * Z k ω ≤
        c k * P.prob (Finset.univ.filter (fun ω => (fun j : Fin k => Z j.1 ω) = a)))
    (t : ℝ) :
    P.prob (Finset.univ.filter (fun ω => t ≤ ∑ j ∈ Finset.range N, Z j ω)) ≤
      Real.exp (2 * (∑ j ∈ Finset.range N, c j) - t) := by
  classical
  exact supermartingale_exp_bound P Z c N (fun k => Fin k → ℝ)
    (fun k ω j => Z j.1 ω) hZ0 hZ1
    (fun k _ j hj ω₁ ω₂ heq => congrFun heq ⟨j, hj⟩)
    hcond t

/-- Partition-filtration version of the supermartingale exponential bound (6.4):
for each step `k < N`, given a finite partition `parts k` of `Finset.univ` on whose cells
all previous `Z j` (`j < k`) are constant and `E[Z_k | cell] ≤ c k`,
`P(∑_{j < N} Z_j ≥ t) ≤ exp(2 ∑_{j < N} c_j - t)`. -/
theorem supermartingale_exp_bound_partition {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (Z : ℕ → Ω → ℝ) (c : ℕ → ℝ) (N : ℕ)
    (parts : ℕ → Finset (Finset Ω))
    (hcover : ∀ k < N, ∀ ω, ∃ F ∈ parts k, ω ∈ F)
    (hdisj : ∀ k < N, (parts k : Set (Finset Ω)).PairwiseDisjoint id)
    (hZ0 : ∀ k < N, ∀ ω, 0 ≤ Z k ω)
    (hZ1 : ∀ k < N, ∀ ω, Z k ω ≤ 1)
    (hconst : ∀ k < N, ∀ F ∈ parts k, ∀ j < k, ∀ ω₁ ∈ F, ∀ ω₂ ∈ F, Z j ω₁ = Z j ω₂)
    (hcond : ∀ k < N, ∀ F ∈ parts k, ∑ ω ∈ F, P.w ω * Z k ω ≤ c k * P.prob F)
    (t : ℝ) :
    P.prob (Finset.univ.filter (fun ω => t ≤ ∑ j ∈ Finset.range N, Z j ω)) ≤
      Real.exp (2 * (∑ j ∈ Finset.range N, c j) - t) := by
  refine supermartingale_exp_tail P Z c N ?_ t
  intro k hk
  have hstep := supermartingale_exp_step_partition P (parts k) (hcover k hk) (hdisj k hk)
    (Y := fun ω => Real.exp (∑ j ∈ Finset.range k, (Z j ω - 2 * c j)))
    (Z := Z k) (c := c k)
    (fun ω => le_of_lt (Real.exp_pos _))
    (fun F hF ω₁ hω₁ ω₂ hω₂ => by
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hconst k hk F hF j (Finset.mem_range.mp hj) ω₁ hω₁ ω₂ hω₂])
    (hZ0 k hk) (hZ1 k hk) (hcond k hk)
  have heq : P.expect (fun ω => Real.exp (∑ j ∈ Finset.range (k + 1), (Z j ω - 2 * c j))) =
      P.expect (fun ω => Real.exp (∑ j ∈ Finset.range k, (Z j ω - 2 * c j)) *
        Real.exp (Z k ω - 2 * c k)) := by
    unfold FinProbSpace.expect
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    dsimp only
    rw [Finset.sum_range_succ, Real.exp_add]
  rw [heq]
  exact hstep

/-! ## Section 5: Hoeffding's Lemma and Hoeffding's Inequality -/

/-- Core analytic inequality for Hoeffding's lemma:
for `p ∈ [0, 1]` and all `u : ℝ`, `exp(-p * u) * (1 - p + p * exp u) ≤ exp(u^2 / 8)`. -/
lemma hoeffding_analytic_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    Real.exp (-p * u) * (1 - p + p * Real.exp u) ≤ Real.exp (u ^ 2 / 8) := by
  have hD_pos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := by
    intro x
    rcases eq_or_lt_of_le hp0 with rfl | hpos
    · norm_num
    · have h1 : 0 ≤ 1 - p := by linarith
      have h2 : 0 < p * Real.exp x := mul_pos hpos (Real.exp_pos x)
      linarith
  let D : ℝ → ℝ := fun x => 1 - p + p * Real.exp x
  let φ : ℝ → ℝ := fun x => -p * x + Real.log (D x)
  let φ' : ℝ → ℝ := fun x => -p + p * Real.exp x / D x
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 - φ x
  let g' : ℝ → ℝ := fun x => x / 4 - φ' x
  let g'' : ℝ → ℝ := fun x => 1 / 4 - (1 - p) * (p * Real.exp x) / (D x) ^ 2
  have hD_deriv : ∀ x, HasDerivAt D (p * Real.exp x) x := by
    intro x
    exact ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
  have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := by
    intro x
    have h1 : HasDerivAt (fun x => -p * x) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    have h2 : HasDerivAt (fun x => Real.log (D x)) (p * Real.exp x / D x) x :=
      (hD_deriv x).log (ne_of_gt (hD_pos x))
    exact h1.add h2
  have hφ'_deriv : ∀ x, HasDerivAt φ' ((1 - p) * (p * Real.exp x) / (D x) ^ 2) x := by
    intro x
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hdiv := hnum.div (hD_deriv x) (ne_of_gt (hD_pos x))
    have h0 : HasDerivAt (fun _ : ℝ => -p) 0 x := hasDerivAt_const x (-p)
    have hsum := h0.add hdiv
    have hsimp : 0 + (p * Real.exp x * D x - p * Real.exp x * (p * Real.exp x)) / (D x) ^ 2 =
        (1 - p) * (p * Real.exp x) / (D x) ^ 2 := by
      simp only [D]
      ring
    rwa [hsimp] at hsum
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun x => x ^ 2 / 8) (x / 4) x := by
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const 8 using 1
      ring
    exact h1.sub (hφ_deriv x)
  have hg'_deriv : ∀ x, HasDerivAt g' (g'' x) x := by
    intro x
    have h1 : HasDerivAt (fun x => x / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact h1.sub (hφ'_deriv x)
  have hg''_nn : ∀ x, 0 ≤ g'' x := by
    intro x
    have hD2 : 0 < (D x) ^ 2 := sq_pos_of_pos (hD_pos x)
    have h4 : 4 * ((1 - p) * (p * Real.exp x)) ≤ (D x) ^ 2 := by
      simp only [D]
      nlinarith [sq_nonneg ((1 - p) - p * Real.exp x)]
    have hdiv : (1 - p) * (p * Real.exp x) / (D x) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hD2 (by norm_num : (0 : ℝ) < 4)]
      linarith
    simp only [g'']
    linarith
  have hg_diff : Differentiable ℝ g := fun x => (hg_deriv x).differentiableAt
  have hg'_diff : Differentiable ℝ g' := fun x => (hg'_deriv x).differentiableAt
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg hg'_diff (fun x => by rw [(hg'_deriv x).deriv]; exact hg''_nn x)
  have hg0 : g 0 = 0 := by
    simp [g, φ, D]
  have hg'0 : g' 0 = 0 := by
    simp [g', φ', D]
  have hg_nn : 0 ≤ g u := by
    rcases le_total 0 u with hu | hu
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_diff.continuous.continuousOn
          hg_diff.differentiableOn (fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : (0 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
            linarith [hg'_mono hx0, hg'0])
      have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      linarith
    · have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0) hg_diff.continuous.continuousOn
          hg_diff.differentiableOn (fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : x ≤ (0 : ℝ) := Set.mem_Iic.mp (interior_subset hx)
            linarith [hg'_mono hx0, hg'0])
      have := hanti (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
      linarith
  have hφ_le : φ u ≤ u ^ 2 / 8 := by
    simp only [g] at hg_nn
    linarith
  have hexp_φ : Real.exp (φ u) = Real.exp (-p * u) * (1 - p + p * Real.exp u) := by
    simp only [φ, D]
    rw [Real.exp_add, Real.exp_log (hD_pos u)]
  rw [← hexp_φ]
  exact Real.exp_le_exp.mpr hφ_le

/-- Hoeffding's Lemma: if `E[X] = 0` and `a ≤ X ω ≤ b` for all `ω`, then
`E[exp(t * X)] ≤ exp(t^2 * (b - a)^2 / 8)` for all `t : ℝ`. -/
theorem hoeffding_lemma {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (X : Ω → ℝ) (a b : ℝ)
    (hmean : P.expect X = 0)
    (ha : ∀ ω, a ≤ X ω) (hb : ∀ ω, X ω ≤ b) (t : ℝ) :
    P.expect (fun ω => Real.exp (t * X ω)) ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have ha0 : a ≤ 0 := by
    have := P.expect_mono ha
    rw [P.expect_const, hmean] at this
    exact this
  have hb0 : 0 ≤ b := by
    have := P.expect_mono hb
    rw [P.expect_const, hmean] at this
    exact this
  have hab : a ≤ b := le_trans ha0 hb0
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hX0 : ∀ ω, X ω = 0 := fun ω => by linarith [ha ω, hb ω, ha0, hb0]
    simp [hX0, FinProbSpace.expect_const]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hpt : ∀ ω, Real.exp (t * X ω) ≤
        ((b - X ω) / (b - a)) * Real.exp (t * a) +
        ((X ω - a) / (b - a)) * Real.exp (t * b) := by
      intro ω
      have hw1 : 0 ≤ (b - X ω) / (b - a) := div_nonneg (sub_nonneg.mpr (hb ω)) (le_of_lt hba)
      have hw2 : 0 ≤ (X ω - a) / (b - a) := div_nonneg (sub_nonneg.mpr (ha ω)) (le_of_lt hba)
      have hsum : (b - X ω) / (b - a) + (X ω - a) / (b - a) = 1 := by
        field_simp
        ring
      have hconv := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hw1 hw2 hsum
      have harg : (b - X ω) / (b - a) * (t * a) + (X ω - a) / (b - a) * (t * b) = t * X ω := by
        field_simp
        ring
      simpa only [smul_eq_mul, harg] using hconv
    have hexp_le : P.expect (fun ω => Real.exp (t * X ω)) ≤
        (b / (b - a)) * Real.exp (t * a) + (-a / (b - a)) * Real.exp (t * b) := by
      calc
        P.expect (fun ω => Real.exp (t * X ω))
            ≤ P.expect (fun ω => ((b - X ω) / (b - a)) * Real.exp (t * a) +
                ((X ω - a) / (b - a)) * Real.exp (t * b)) := P.expect_mono hpt
        _ = (b / (b - a)) * Real.exp (t * a) + (-a / (b - a)) * Real.exp (t * b) := by
          have hrew : ∀ ω, ((b - X ω) / (b - a)) * Real.exp (t * a) +
              ((X ω - a) / (b - a)) * Real.exp (t * b) =
              ((b / (b - a)) * Real.exp (t * a) + (-a / (b - a)) * Real.exp (t * b)) +
              ((Real.exp (t * b) - Real.exp (t * a)) / (b - a)) * X ω := by
            intro ω
            field_simp
            ring
          simp_rw [hrew]
          rw [P.expect_add, P.expect_const, P.expect_smul, hmean, mul_zero, add_zero]
    let p : ℝ := -a / (b - a)
    have hp0 : 0 ≤ p := div_nonneg (neg_nonneg.mpr ha0) (le_of_lt hba)
    have hp1 : p ≤ 1 := by
      rw [div_le_one hba]
      linarith
    let u : ℝ := t * (b - a)
    have hrew_rhs : (b / (b - a)) * Real.exp (t * a) + (-a / (b - a)) * Real.exp (t * b) =
        Real.exp (-p * u) * (1 - p + p * Real.exp u) := by
      have h1p : 1 - p = b / (b - a) := by
        simp only [p]
        field_simp
        ring
      have hta : -p * u = t * a := by
        simp only [p, u]
        field_simp
      have htb : -p * u + u = t * b := by
        simp only [p, u]
        field_simp
        ring
      rw [mul_add, mul_left_comm (Real.exp (-p * u)) p (Real.exp u),
        ← Real.exp_add, h1p, htb, hta]
      simp only [p]
      ring
    have hbound := hoeffding_analytic_bound hp0 hp1 u
    have hu_sq : u ^ 2 / 8 = t ^ 2 * (b - a) ^ 2 / 8 := by
      simp only [u]
      ring
    rw [hrew_rhs] at hexp_le
    rw [← hu_sq]
    exact le_trans hexp_le hbound

/-- Mutual independence of a family of real random variables `X : ι → Ω → ℝ`:
expectations of arbitrary pointwise products `∏ i, f i (X i)` factorize. -/
def FinProbSpace.MutuallyIndep {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] (P : FinProbSpace Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ f : ι → ℝ → ℝ,
    P.expect (fun ω => ∏ i, f i (X i ω)) = ∏ i, P.expect (fun ω => f i (X i ω))

/-- Classical joint-distribution factorization implies `MutuallyIndep`. -/
theorem FinProbSpace.mutuallyIndep_of_joint_prob {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (hjoint : ∀ v : ι → ℝ,
      P.prob (Finset.univ.filter (fun ω => ∀ i, X i ω = v i)) =
        ∏ i, P.prob (Finset.univ.filter (fun ω => X i ω = v i))) :
    P.MutuallyIndep X := by
  classical
  intro f
  let V : ι → Finset ℝ := fun i => Finset.univ.image (X i)
  let T : Finset (ι → ℝ) := Fintype.piFinset V
  have hmaps : ∀ ω ∈ (Finset.univ : Finset Ω), (fun i => X i ω) ∈ T := by
    intro ω _
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem (X i) (Finset.mem_univ ω)
  have hLHS : P.expect (fun ω => ∏ i, f i (X i ω)) =
      ∑ v ∈ T, ∏ i, P.prob (Finset.univ.filter (fun ω => X i ω = v i)) * f i (v i) := by
    unfold expect
    rw [← Finset.sum_fiberwise_of_maps_to (t := T) (g := fun ω i => X i ω) hmaps]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hfilt : Finset.univ.filter (fun ω => (fun i => X i ω) = v) =
        Finset.univ.filter (fun ω => ∀ i, X i ω = v i) := by
      ext ω
      simp [funext_iff]
    rw [hfilt]
    have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω => ∀ i, X i ω = v i),
        P.w ω * ∏ i, f i (X i ω) =
        P.prob (Finset.univ.filter (fun ω => ∀ i, X i ω = v i)) * ∏ i, f i (v i) := by
      unfold prob
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ω hω => ?_)
      have hXeq := (Finset.mem_filter.mp hω).2
      congr 1
      refine Finset.prod_congr rfl (fun i _ => by rw [hXeq i])
    rw [hcongr, hjoint v, ← Finset.prod_mul_distrib]
  have hRHS_single : ∀ i,
      P.expect (fun ω => f i (X i ω)) =
        ∑ x ∈ V i, P.prob (Finset.univ.filter (fun ω => X i ω = x)) * f i x := by
    intro i
    unfold expect
    rw [← Finset.sum_fiberwise_of_maps_to (t := V i) (g := X i)
      (fun ω hω => Finset.mem_image_of_mem (X i) hω)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold prob
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    dsimp only
    rw [(Finset.mem_filter.mp hω).2]
  rw [hLHS]
  simp_rw [hRHS_single]
  exact (Finset.prod_univ_sum V (fun i x =>
    P.prob (Finset.univ.filter (fun ω => X i ω = x)) * f i x)).symm

/-- Coordinate functions on a finite product probability space are mutually independent. -/
theorem FinProbSpace.pi_mutuallyIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (Q : ∀ i, FinProbSpace (Ω i)) (g : ∀ i, Ω i → ℝ) :
    (FinProbSpace.pi Q).MutuallyIndep (fun i f => g i (f i)) := by
  intro h
  rw [pi_expect_prod Q (fun i a => h i (g i a))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (pi_expect_coord Q i (fun a => h i (g i a))).symm

/-- Hoeffding's inequality (upper tail) for mutually independent bounded random variables:
if `a_i ≤ X_i ≤ b_i` and `0 ≤ s`, then
`P(∑ (X_i - E[X_i]) ≥ s) ≤ exp(-2 s^2 / ∑ (b_i - a_i)^2)`. -/
theorem hoeffding_ineq {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ) (a b : ι → ℝ)
    (ha : ∀ i ω, a i ≤ X i ω) (hb : ∀ i ω, X i ω ≤ b i)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, (X i ω - P.expect (X i)))) ≤
      Real.exp (-2 * s ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  let D : ℝ := ∑ i : ι, (b i - a i) ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rcases eq_or_lt_of_le hD_nn with hD0 | hDpos
  · have hD0' : ∑ i : ι, (b i - a i) ^ 2 = 0 := hD0.symm
    rw [hD0', div_zero, Real.exp_zero]
    exact P.prob_le_one _
  · let t : ℝ := 4 * s / D
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hDpos)
    have hmark := P.exp_markov_ineq
      (X := fun ω => ∑ i, (X i ω - P.expect (X i))) (lam := t) (t := s) ht0
    have hprod_exp : ∀ ω, Real.exp (t * ∑ i, (X i ω - P.expect (X i))) =
        ∏ i, Real.exp (t * (X i ω - P.expect (X i))) := by
      intro ω
      rw [Finset.mul_sum, Real.exp_sum]
    have hmgf : P.expect (fun ω => Real.exp (t * ∑ i, (X i ω - P.expect (X i)))) ≤
        Real.exp (t ^ 2 * D / 8) := by
      simp_rw [hprod_exp]
      rw [hind (fun i x => Real.exp (t * (x - P.expect (X i))))]
      have hterm : ∀ i, P.expect (fun ω => Real.exp (t * (X i ω - P.expect (X i)))) ≤
          Real.exp (t ^ 2 * (b i - a i) ^ 2 / 8) := by
        intro i
        have hmean0 : P.expect (fun ω => X i ω - P.expect (X i)) = 0 := by
          rw [P.expect_sub, P.expect_const, sub_self]
        have hlemma := hoeffding_lemma P (fun ω => X i ω - P.expect (X i))
          (a i - P.expect (X i)) (b i - P.expect (X i)) hmean0
          (fun ω => sub_le_sub_right (ha i ω) _)
          (fun ω => sub_le_sub_right (hb i ω) _) t
        have hdiff : (b i - P.expect (X i)) - (a i - P.expect (X i)) = b i - a i := by ring
        rwa [hdiff] at hlemma
      calc
        ∏ i, P.expect (fun ω => Real.exp (t * (X i ω - P.expect (X i))))
            ≤ ∏ i, Real.exp (t ^ 2 * (b i - a i) ^ 2 / 8) :=
          Finset.prod_le_prod₀
            (fun i _ => P.expect_nonneg (fun ω => le_of_lt (Real.exp_pos _)))
            (fun i _ => hterm i)
        _ = Real.exp (∑ i, t ^ 2 * (b i - a i) ^ 2 / 8) := (Real.exp_sum _ _).symm
        _ = Real.exp (t ^ 2 * D / 8) := by
          congr 1
          simp only [D]
          rw [← Finset.sum_div, ← Finset.mul_sum]
    have hopt : -t * s + t ^ 2 * D / 8 = -2 * s ^ 2 / D := by
      have hDne : D ≠ 0 := ne_of_gt hDpos
      simp only [t]
      field_simp [hDne]
      ring
    calc
      P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, (X i ω - P.expect (X i))))
          ≤ Real.exp (-t * s) *
              P.expect (fun ω => Real.exp (t * ∑ i, (X i ω - P.expect (X i)))) := hmark
      _ ≤ Real.exp (-t * s) * Real.exp (t ^ 2 * D / 8) :=
            mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-2 * s ^ 2 / D) := by
            rw [← Real.exp_add, hopt]

/-- Hoeffding's inequality (lower tail):
`P(∑ (E[X_i] - X_i) ≥ s) ≤ exp(-2 s^2 / ∑ (b_i - a_i)^2)`. -/
theorem hoeffding_ineq_lower {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ) (a b : ι → ℝ)
    (ha : ∀ i ω, a i ≤ X i ω) (hb : ∀ i ω, X i ω ≤ b i)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, (P.expect (X i) - X i ω))) ≤
      Real.exp (-2 * s ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have hind_neg : P.MutuallyIndep (fun i ω => -X i ω) := fun f =>
    hind (fun i x => f i (-x))
  have h := hoeffding_ineq P (fun i ω => -X i ω) (fun i => -b i) (fun i => -a i)
    (fun i ω => neg_le_neg (hb i ω)) (fun i ω => neg_le_neg (ha i ω)) hind_neg hs
  have hfilt : Finset.univ.filter (fun ω => s ≤ ∑ i, (-X i ω - P.expect (fun ω => -X i ω))) =
      Finset.univ.filter (fun ω => s ≤ ∑ i, (P.expect (X i) - X i ω)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinProbSpace.expect_neg]
    have hsum : ∑ i, (-X i ω - -P.expect (X i)) = ∑ i, (P.expect (X i) - X i ω) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum]
  have hden : ∑ i, (-a i - -b i) ^ 2 = ∑ i, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rwa [hfilt, hden] at h

/-- Hoeffding's inequality (two-sided):
`P(|∑ (X_i - E[X_i])| ≥ s) ≤ 2 * exp(-2 s^2 / ∑ (b_i - a_i)^2)`. -/
theorem hoeffding_ineq_abs {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ) (a b : ι → ℝ)
    (ha : ∀ i ω, a i ≤ X i ω) (hb : ∀ i ω, X i ω ≤ b i)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ |∑ i, (X i ω - P.expect (X i))|)) ≤
      2 * Real.exp (-2 * s ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have hsub : Finset.univ.filter (fun ω => s ≤ |∑ i, (X i ω - P.expect (X i))|) ⊆
      Finset.univ.filter (fun ω => s ≤ ∑ i, (X i ω - P.expect (X i))) ∪
      Finset.univ.filter (fun ω => s ≤ ∑ i, (P.expect (X i) - X i ω)) := by
    intro ω hω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rcases le_abs.mp hω with hpos | hneg
    · exact Or.inl hpos
    · right
      have hneg_eq : -(∑ i, (X i ω - P.expect (X i))) = ∑ i, (P.expect (X i) - X i ω) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      linarith
  have hup := hoeffding_ineq P X a b ha hb hind hs
  have hlo := hoeffding_ineq_lower P X a b ha hb hind hs
  calc
    P.prob (Finset.univ.filter (fun ω => s ≤ |∑ i, (X i ω - P.expect (X i))|))
        ≤ P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, (X i ω - P.expect (X i))) ∪
            Finset.univ.filter (fun ω => s ≤ ∑ i, (P.expect (X i) - X i ω))) :=
          P.prob_mono hsub
    _ ≤ P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, (X i ω - P.expect (X i)))) +
          P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, (P.expect (X i) - X i ω))) :=
          P.prob_union_le _ _
    _ ≤ 2 * Real.exp (-2 * s ^ 2 / ∑ i, (b i - a i) ^ 2) := by linarith

/-- Hoeffding's inequality directly on a finite product probability space `FinProbSpace.pi Q`. -/
theorem hoeffding_ineq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (Q : ∀ i, FinProbSpace (Ω i)) (g : ∀ i, Ω i → ℝ) (a b : ι → ℝ)
    (ha : ∀ i x, a i ≤ g i x) (hb : ∀ i x, g i x ≤ b i)
    {s : ℝ} (hs : 0 ≤ s) :
    (FinProbSpace.pi Q).prob
      (Finset.univ.filter (fun f => s ≤ ∑ i, (g i (f i) - (Q i).expect (g i)))) ≤
      Real.exp (-2 * s ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have h := hoeffding_ineq (FinProbSpace.pi Q) (fun i f => g i (f i)) a b
    (fun i f => ha i (f i)) (fun i f => hb i (f i)) (FinProbSpace.pi_mutuallyIndep Q g) hs
  have hexp : ∀ i, (FinProbSpace.pi Q).expect (fun f => g i (f i)) = (Q i).expect (g i) :=
    fun i => FinProbSpace.pi_expect_coord Q i (g i)
  simpa only [hexp] using h

/-- Unit-interval specialization of Hoeffding's inequality (`0 ≤ X_i ≤ 1`):
`P(∑ (X_i - E[X_i]) ≥ s) ≤ exp(-2 s^2 / |ι|)`. -/
theorem hoeffding_ineq_unit {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, (X i ω - P.expect (X i)))) ≤
      Real.exp (-2 * s ^ 2 / (Fintype.card ι : ℝ)) := by
  have h := hoeffding_ineq P X (fun _ => 0) (fun _ => 1) h0 h1 hind hs
  simpa using h

/-- Two-sided unit-interval specialization of Hoeffding's inequality (`0 ≤ X_i ≤ 1`):
`P(|∑ (X_i - E[X_i])| ≥ s) ≤ 2 * exp(-2 s^2 / |ι|)`. -/
theorem hoeffding_ineq_unit_abs {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ |∑ i, (X i ω - P.expect (X i))|)) ≤
      2 * Real.exp (-2 * s ^ 2 / (Fintype.card ι : ℝ)) := by
  have h := hoeffding_ineq_abs P X (fun _ => 0) (fun _ => 1) h0 h1 hind hs
  simpa using h

end Conjectures.Erdos.P585
