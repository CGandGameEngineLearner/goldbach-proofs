import Conjectures.EdgePublic.FerroPermutationComparison

/-
Adapted from Conjectures.EdgePublic.FerroLabelledMixingWindow.HeatKernelAndLiggett
(Apache-2.0, origin/main) and re-targeted onto Conjectures.EdgePublic.FerroPermutationComparison.
-/

namespace FerroPermCmp

open Finset BigOperators

section GenericHeatKernel

noncomputable def torusGen {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) : ESpace α →ₗ[ℝ] ESpace α where
  toFun v := toE fun ω =>
    (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
      (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))
  map_add' u v := by
    ext ω
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro e _; ring
  map_smul' c v := by
    ext ω
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _; ring

noncomputable def torusAdj {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) : ESpace α →ₗ[ℝ] ESpace α where
  toFun v := toE fun ω =>
    ∑ e : Torus l × Fin 3, v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω)
  map_add' u v := by
    ext ω
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]
    rw [Finset.sum_add_distrib]
  map_smul' c v := by
    ext ω
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]

lemma torusGen_apply {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) (ω : α) :
    (torusGen l A v).ofLp ω =
      (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
        (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω)) := rfl

lemma torusAdj_apply {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) (ω : α) :
    (torusAdj l A v).ofLp ω =
      ∑ e : Torus l × Fin 3, v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω) := rfl

lemma torusGen_eq_sub_adj {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) :
    torusGen l A =
      ((3 * (((l + 3) ^ 3 : ℕ) : ℝ)) / 2) • LinearMap.id - (1 / 2 : ℝ) • torusAdj l A := by
  ext v ω
  simp only [torusGen_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    torusAdj_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  have hcard : Fintype.card (Torus l) = (l + 3) ^ 3 := by simp [Torus]
  rw [hcard]; push_cast; ring

lemma torusGen_isSymmetric {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) : (torusGen l A).IsSymmetric := by
  intro u v
  rw [inner_eq_sum, inner_eq_sum]
  simp only [torusGen_apply]
  have hL : ∑ ω : α, ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
        (u.ofLp ω - u.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) * v.ofLp ω =
      (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3, ∑ ω : α,
        (u.ofLp ω - u.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω)) * v.ofLp ω := by
    have h1 : ∀ ω : α, ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          (u.ofLp ω - u.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) * v.ofLp ω =
        ∑ e : Torus l × Fin 3, (1 / 2 : ℝ) *
          ((u.ofLp ω - u.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω)) * v.ofLp ω) := by
      intro ω; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _; rw [Finset.mul_sum]
  have hR : ∑ ω : α, u.ofLp ω * ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
        (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) =
      (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3, ∑ ω : α,
        u.ofLp ω * (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω)) := by
    have h1 : ∀ ω : α, u.ofLp ω * ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) =
        ∑ e : Torus l × Fin 3, (1 / 2 : ℝ) *
          (u.ofLp ω * (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) := by
      intro ω; rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _; rw [Finset.mul_sum]
  rw [hL, hR]; congr 1
  apply Finset.sum_congr rfl; intro e _
  have hinv : ∀ ω : α, A.act (Equiv.swap e.1 (edgeTip e.1 e.2))
      (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω) = ω := fun ω => by
    rw [← A.act_mul, Equiv.swap_mul_self, A.act_one]
  let eqv : α ≃ α :=
    { toFun := A.act (Equiv.swap e.1 (edgeTip e.1 e.2))
      invFun := A.act (Equiv.swap e.1 (edgeTip e.1 e.2))
      left_inv := hinv
      right_inv := hinv }
  have hsw : ∑ ω : α, u.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω) * v.ofLp ω =
      ∑ ω : α, u.ofLp ω * v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω) := by
    refine Fintype.sum_equiv eqv _ _ fun ω => ?_
    simp [eqv, hinv]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, hsw]

lemma inner_torusGen_eq_sum_hForm {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) :
    inner ℝ v (torusGen l A v) =
      ∑ e : Torus l × Fin 3, hForm A e.1 (edgeTip e.1 e.2) v.ofLp := by
  rw [inner_eq_sum]
  simp only [torusGen_apply]
  have h1 : ∑ ω : α, v.ofLp ω * ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
        (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) =
      ∑ e : Torus l × Fin 3, (1 / 2 : ℝ) * ∑ ω : α,
        v.ofLp ω * (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω)) := by
    have hp : ∀ ω : α, v.ofLp ω * ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) =
        ∑ e : Torus l × Fin 3, (1 / 2 : ℝ) *
          (v.ofLp ω * (v.ofLp ω - v.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) := by
      intro ω; rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hp]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _; rw [Finset.mul_sum]
  rw [h1]
  apply Finset.sum_congr rfl; intro e _
  exact (hForm_eq_half_sub A e.1 (edgeTip e.1 e.2) v.ofLp).symm

lemma inner_torusGen_nonneg {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) :
    0 ≤ inner ℝ v (torusGen l A v) := by
  rw [inner_torusGen_eq_sum_hForm]
  exact Finset.sum_nonneg fun e _ => hForm_nonneg A e.1 (edgeTip e.1 e.2) v.ofLp

lemma torusGen_wordAction_eq_HPermOp (l : ℕ) :
    torusGen l (wordAction (Torus l) ((l + 3) ^ 3)) = HPermOp l := by
  ext v w
  rw [torusGen_apply]
  unfold HPermOp
  simp only [LinearMap.sum_apply, swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, actOp_apply, wordAction,
    Equiv.swap_inv, Finset.mul_sum]
  rfl

noncomputable def deltaVec {α : Type*} [Fintype α] [DecidableEq α] (ω : α) : ESpace α :=
  toE fun τ => if τ = ω then (1 : ℝ) else 0

lemma deltaVec_apply {α : Type*} [Fintype α] [DecidableEq α] (ω τ : α) :
    (deltaVec ω).ofLp τ = if τ = ω then 1 else 0 := rfl

lemma inner_deltaVec_left {α : Type*} [Fintype α] [DecidableEq α] (ω : α) (v : ESpace α) :
    inner ℝ (deltaVec ω) v = v.ofLp ω := by
  rw [inner_eq_sum]
  rw [Finset.sum_eq_single ω]
  · simp [deltaVec_apply]
  · intro τ _ hne; simp [deltaVec_apply, hne]
  · intro h; exact absurd (Finset.mem_univ ω) h

noncomputable def heatOp {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) : ESpace α →ₗ[ℝ] ESpace α where
  toFun v :=
    let hS := torusGen_isSymmetric l A
    let b := hS.eigenvectorBasis rfl
    let μ := hS.eigenvalues rfl
    ∑ i : Fin (Module.finrank ℝ (ESpace α)),
      (Real.exp (-t * μ i) * inner ℝ (b i) v) • (b i : ESpace α)
  map_add' u v := by
    simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl; intro i _; congr 1; ring

lemma heatOp_apply_eig {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (v : ESpace α) :
    let hS := torusGen_isSymmetric l A
    let b := hS.eigenvectorBasis rfl
    let μ := hS.eigenvalues rfl
    heatOp l A t v = ∑ i : Fin (Module.finrank ℝ (ESpace α)),
      (Real.exp (-t * μ i) * inner ℝ (b i) v) • (b i : ESpace α) := rfl

lemma heatOp_zero {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) : heatOp l A 0 v = v := by
  rw [heatOp_apply_eig]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact ((torusGen_isSymmetric l A).eigenvectorBasis rfl).sum_repr' v

lemma heatOp_comp {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (s t : ℝ) (v : ESpace α) :
    heatOp l A (s + t) v = heatOp l A s (heatOp l A t v) := by
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  change ∑ i, (Real.exp (-(s + t) * μ i) * inner ℝ (b i) v) • (b i : ESpace α) =
    ∑ i, (Real.exp (-s * μ i) * inner ℝ (b i) (heatOp l A t v)) • (b i : ESpace α)
  apply Finset.sum_congr rfl; intro i _
  congr 1
  have hinner : inner ℝ (b i) (heatOp l A t v) = Real.exp (-t * μ i) * inner ℝ (b i) v := by
    change inner ℝ (b i) (∑ j, (Real.exp (-t * μ j) * inner ℝ (b j) v) • (b j : ESpace α)) = _
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · intro j _ hji
      rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hinner, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma heatOp_isSymmetric {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) : (heatOp l A t).IsSymmetric := by
  intro u v
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  change inner ℝ (∑ i, (Real.exp (-t * μ i) * inner ℝ (b i) u) • (b i : ESpace α)) v =
    inner ℝ u (∑ i, (Real.exp (-t * μ i) * inner ℝ (b i) v) • (b i : ESpace α))
  rw [sum_inner, inner_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm (b i) u]
  ring

lemma heatOp_comm_torusGen {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (v : ESpace α) :
    torusGen l A (heatOp l A t v) = heatOp l A t (torusGen l A v) := by
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  change torusGen l A (∑ i, (Real.exp (-t * μ i) * inner ℝ (b i) v) • (b i : ESpace α)) =
    ∑ i, (Real.exp (-t * μ i) * inner ℝ (b i) (torusGen l A v)) • (b i : ESpace α)
  rw [map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_smul, hS.apply_eigenvectorBasis rfl i, smul_smul]
  rw [← hS (b i) v, hS.apply_eigenvectorBasis rfl i, inner_smul_left, conj_trivial]
  congr 1; ring

lemma heatOp_eigenvalue {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t c : ℝ) {v : ESpace α} (hv : torusGen l A v = c • v) :
    heatOp l A t v = Real.exp (-t * c) • v := by
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  change ∑ i, (Real.exp (-t * μ i) * inner ℝ (b i) v) • (b i : ESpace α) = Real.exp (-t * c) • v
  have hterm : ∀ i, Real.exp (-t * μ i) * inner ℝ (b i) v = Real.exp (-t * c) * inner ℝ (b i) v := by
    intro i
    by_cases h0 : inner ℝ (b i) v = 0
    · simp [h0]
    · have heq : μ i * inner ℝ (b i) v = c * inner ℝ (b i) v := by
        have h1 : inner ℝ (torusGen l A (b i)) v = inner ℝ (b i) (torusGen l A v) := hS (b i) v
        rw [hS.apply_eigenvectorBasis rfl i, hv, inner_smul_left, inner_smul_right, conj_trivial] at h1
        exact h1
      have hμ : μ i = c := mul_right_cancel₀ h0 heq
      rw [hμ]
  simp_rw [hterm, ← smul_smul, ← Finset.smul_sum, b.sum_repr' v]

lemma heatOp_hasDerivAt_coord {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) (ω : α) (t : ℝ) :
    HasDerivAt (fun s => (heatOp l A s v).ofLp ω) (-(torusGen l A (heatOp l A t v)).ofLp ω) t := by
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  have hfun : (fun s => (heatOp l A s v).ofLp ω) =
      fun s => ∑ i : Fin (Module.finrank ℝ (ESpace α)),
        Real.exp (-s * μ i) * (inner ℝ (b i) v * (b i : ESpace α).ofLp ω) := by
    funext s
    rw [heatOp_apply_eig]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin (Module.finrank ℝ (ESpace α)),
        Real.exp (-s * μ i) * (inner ℝ (b i) v * (b i : ESpace α).ofLp ω))
      (∑ i : Fin (Module.finrank ℝ (ESpace α)),
        (Real.exp (-t * μ i) * (-μ i)) * (inner ℝ (b i) v * (b i : ESpace α).ofLp ω)) t := by
    apply HasDerivAt.fun_sum; intro i _
    have hlin : HasDerivAt (fun s : ℝ => -s * μ i) (-μ i) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := hasDerivAt_neg t
      simpa using h1.mul_const (μ i)
    exact ((Real.hasDerivAt_exp (-t * μ i)).comp t hlin).mul_const _
  convert hsum using 1
  have hgen : torusGen l A (heatOp l A t v) =
      ∑ i : Fin (Module.finrank ℝ (ESpace α)),
        (Real.exp (-t * μ i) * inner ℝ (b i) v * μ i) • (b i : ESpace α) := by
    rw [heatOp_apply_eig, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, hS.apply_eigenvectorBasis rfl i, smul_smul]
    congr 1
  rw [hgen]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

noncomputable def netEdge {l n : ℕ} (e : Fin n → Torus l × Fin 3) : Equiv.Perm (Torus l) :=
  (List.finRange n).foldl
    (fun (a : Equiv.Perm (Torus l)) i => a.trans (Equiv.swap (e i).1 (edgeTip (e i).1 (e i).2))) 1

lemma torusAdj_pow_apply {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (n : ℕ) (v : ESpace α) (ω : α) :
    (((torusAdj l A) ^ n) v).ofLp ω =
      ∑ e : Fin n → Torus l × Fin 3, v.ofLp (A.act (netEdge e) ω) := by
  induction n generalizing ω with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, netEdge, List.finRange_zero,
      List.foldl_nil, A.act_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, torusAdj_apply]
    simp_rw [ih]
    let eqv : (Torus l × Fin 3) × (Fin k → Torus l × Fin 3) ≃ (Fin (k + 1) → Torus l × Fin 3) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun e => (e 0, fun i => e i.succ)
        left_inv := fun ⟨a, f⟩ => by ext <;> simp
        right_inv := fun e => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eqv _ _ fun ⟨e₀, f⟩ => ?_
    apply congr_arg v.ofLp
    rw [← A.act_mul]
    congr 1
    dsimp only [eqv, Equiv.coe_fn_mk, netEdge]
    rw [List.finRange_succ, List.foldl_cons]
    have h1t : ∀ σ : Equiv.Perm (Torus l), (1 : Equiv.Perm (Torus l)).trans σ = σ :=
      fun σ => Equiv.ext fun _ => rfl
    rw [h1t, Equiv.Perm.mul_def]
    let ef : Fin (k + 1) → Torus l × Fin 3 := Fin.cons e₀ f
    have hfold_map : ∀ (s : Equiv.Perm (Torus l)) (L : List (Fin k)),
        (L.map Fin.succ).foldl
          (fun a i => a.trans (Equiv.swap (ef i).1 (edgeTip (ef i).1 (ef i).2))) s =
        L.foldl (fun a i => a.trans (Equiv.swap (f i).1 (edgeTip (f i).1 (f i).2))) s := by
      intro s L
      rw [List.foldl_map]
      simp only [ef, Fin.cons_succ]
    have hfold : ∀ (s : Equiv.Perm (Torus l)) (L : List (Fin k)),
        L.foldl (fun a i => a.trans (Equiv.swap (f i).1 (edgeTip (f i).1 (f i).2))) s =
        s.trans (L.foldl (fun a i => a.trans (Equiv.swap (f i).1 (edgeTip (f i).1 (f i).2))) 1) := by
      intro s L
      induction L generalizing s with
      | nil => exact (Equiv.ext fun _ => rfl)
      | cons hd tl ihtl =>
        simp only [List.foldl_cons]
        rw [ihtl, ihtl ((1 : Equiv.Perm (Torus l)).trans _), h1t, Equiv.trans_assoc]
    change (Equiv.swap e₀.1 (edgeTip e₀.1 e₀.2)).trans
        ((List.finRange k).foldl (fun a i => a.trans (Equiv.swap (f i).1 (edgeTip (f i).1 (f i).2))) 1) =
      ((List.finRange k).map Fin.succ).foldl
        (fun a i => a.trans (Equiv.swap (ef i).1 (edgeTip (ef i).1 (ef i).2)))
        (Equiv.swap (ef 0).1 (edgeTip (ef 0).1 (ef 0).2))
    rw [hfold_map]; symm; rw [hfold]; simp [ef]

lemma heatOp_hasSum_net {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (v : ESpace α) (ω : α) :
    HasSum
      (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → Torus l × Fin 3, v.ofLp (A.act (netEdge e) ω))
      (Real.exp (3 * (((l + 3) ^ 3 : ℕ) : ℝ) * t / 2) * (heatOp l A t v).ofLp ω) := by
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  let V : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
  have hadj_eig : ∀ i, torusAdj l A (b i : ESpace α) = (3 * V - 2 * μ i) • (b i : ESpace α) := by
    intro i
    have h1 := congr_arg (fun T => T (b i : ESpace α)) (torusGen_eq_sub_adj l A)
    rw [hS.apply_eigenvectorBasis rfl i] at h1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
    ext τ
    have h2 := congr_arg (fun u : ESpace α => u.ofLp τ) h1
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      RCLike.ofReal_real_eq_id, id_eq] at h2 ⊢
    dsimp only [V, μ, b] at h2 ⊢
    linarith
  have hadj_pow : ∀ (i : Fin (Module.finrank ℝ (ESpace α))) (n : ℕ),
      ((torusAdj l A) ^ n) (b i : ESpace α) = (3 * V - 2 * μ i) ^ n • (b i : ESpace α) := by
    intro i n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hadj_eig i, smul_smul, ← pow_succ]
  have hterm : ∀ n : ℕ,
      (t / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → Torus l × Fin 3, v.ofLp (A.act (netEdge e) ω) =
      ∑ i : Fin (Module.finrank ℝ (ESpace α)),
        (inner ℝ (b i) v * (b i : ESpace α).ofLp ω) *
          (((t / 2) * (3 * V - 2 * μ i)) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [← torusAdj_pow_apply l A n v ω]
    have hv_exp : (((torusAdj l A) ^ n) v).ofLp ω =
        (((torusAdj l A) ^ n) (∑ i, inner ℝ (b i) v • (b i : ESpace α))).ofLp ω := by
      rw [b.sum_repr' v]
    rw [hv_exp, map_sum]
    simp only [map_smul, hadj_pow, smul_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_pow]; ring
  simp_rw [hterm]
  have hsum_i : ∀ i : Fin (Module.finrank ℝ (ESpace α)),
      HasSum (fun n : ℕ => (inner ℝ (b i) v * (b i : ESpace α).ofLp ω) *
          (((t / 2) * (3 * V - 2 * μ i)) ^ n / (n.factorial : ℝ)))
        ((inner ℝ (b i) v * (b i : ESpace α).ofLp ω) * Real.exp ((t / 2) * (3 * V - 2 * μ i))) := by
    intro i
    have hexp : HasSum (fun n : ℕ => ((t / 2) * (3 * V - 2 * μ i)) ^ n / (n.factorial : ℝ))
        (Real.exp ((t / 2) * (3 * V - 2 * μ i))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((t / 2) * (3 * V - 2 * μ i))
    exact hexp.mul_left _
  have htot := hasSum_sum fun i (_ : i ∈ Finset.univ) => hsum_i i
  convert htot using 1
  rw [heatOp_apply_eig]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hexp_eq : Real.exp ((t / 2) * (3 * V - 2 * μ i)) =
      Real.exp (3 * V * t / 2) * Real.exp (-t * μ i) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]; ring

lemma heatOp_summable_net {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (v : ESpace α) (ω : α) :
    Summable fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → Torus l × Fin 3, v.ofLp (A.act (netEdge e) ω) :=
  (heatOp_hasSum_net l A t v ω).summable

lemma heatOp_eq_tsum_net {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (v : ESpace α) (ω : α) :
    (heatOp l A t v).ofLp ω =
      Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * t / 2) *
        ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, v.ofLp (A.act (netEdge e) ω) := by
  rw [(heatOp_hasSum_net l A t v ω).tsum_eq, ← mul_assoc, ← Real.exp_add]
  have h0 : -3 * (((l + 3) ^ 3 : ℕ) : ℝ) * t / 2 + 3 * (((l + 3) ^ 3 : ℕ) : ℝ) * t / 2 = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

lemma heatOp_nonneg {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) {t : ℝ} (ht : 0 ≤ t) {v : ESpace α}
    (hv : ∀ ω, 0 ≤ v.ofLp ω) (ω : α) :
    0 ≤ (heatOp l A t v).ofLp ω := by
  rw [heatOp_eq_tsum_net]
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine tsum_nonneg fun n => mul_nonneg (div_nonneg (pow_nonneg (by linarith) n) (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun e _ => hv _

lemma heatOp_mono {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) {t : ℝ} (ht : 0 ≤ t) {u v : ESpace α}
    (huv : ∀ ω, u.ofLp ω ≤ v.ofLp ω) (ω : α) :
    (heatOp l A t u).ofLp ω ≤ (heatOp l A t v).ofLp ω := by
  have h := heatOp_nonneg l A ht (v := v - u) (fun τ => sub_nonneg.mpr (huv τ)) ω
  rw [map_sub] at h
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at h
  linarith

lemma heatOp_diag_le_of_equivariant {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (l : ℕ)
    (A : PermAction (Torus l) α) (B : PermAction (Torus l) β)
    (φ : α → β) (hφ : ∀ σ ω, φ (A.act σ ω) = B.act σ (φ ω))
    {t : ℝ} (ht : 0 ≤ t) (ω : α) :
    (heatOp l A t (deltaVec ω)).ofLp ω ≤ (heatOp l B t (deltaVec (φ ω))).ofLp (φ ω) := by
  rw [heatOp_eq_tsum_net, heatOp_eq_tsum_net]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine Summable.tsum_le_tsum ?_ (heatOp_summable_net l A t _ _) (heatOp_summable_net l B t _ _)
  intro n
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg (by linarith) n) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum; intro e _
  simp only [deltaVec_apply]
  by_cases h1 : A.act (netEdge e) ω = ω
  · have h2 : B.act (netEdge e) (φ ω) = φ ω := by rw [← hφ, h1]
    simp [h1, h2]
  · simp only [h1, ite_false]
    split_ifs <;> norm_num

end GenericHeatKernel

section PermActionAndTrace

def permAct (l : ℕ) : PermAction (Torus l) (Equiv.Perm (Torus l)) where
  act σ π := π.trans σ
  act_one _π := Equiv.ext fun _ => rfl
  act_mul _σ _τ _π := Equiv.ext fun _ => rfl

lemma heatOp_permAct_eq_bg (l : ℕ) (t : ℝ) (f : Equiv.Perm (Torus l) → ℝ) :
    (heatOp l (permAct l) t (toE f)).ofLp 1 =
      Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * t / 2) *
        ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, f (netEdge e) := by
  rw [heatOp_eq_tsum_net]
  apply congr_arg (Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * t / 2) * ·)
  apply tsum_congr; intro n
  apply congr_arg ((t / 2) ^ n / (n.factorial : ℝ) * ·)
  apply Finset.sum_congr rfl; intro e _
  have h1 : (permAct l).act (netEdge e) 1 = netEdge e := Equiv.ext fun _ => rfl
  rw [h1]; rfl

lemma heatOp_permAct_right_inv (l : ℕ) (t : ℝ) (ρ π σ : Equiv.Perm (Torus l)) :
    (heatOp l (permAct l) t (deltaVec (ρ.trans σ))).ofLp (ρ.trans π) =
      (heatOp l (permAct l) t (deltaVec σ)).ofLp π := by
  rw [heatOp_eq_tsum_net, heatOp_eq_tsum_net]
  apply congr_arg (Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * t / 2) * ·)
  apply tsum_congr; intro n
  apply congr_arg ((t / 2) ^ n / (n.factorial : ℝ) * ·)
  apply Finset.sum_congr rfl; intro e _
  simp only [permAct, deltaVec_apply]
  have hiff : (ρ.trans π).trans (netEdge e) = ρ.trans σ ↔ π.trans (netEdge e) = σ := by
    constructor
    · intro h
      refine Equiv.ext fun x => ?_
      have := congr_arg (fun g : Equiv.Perm (Torus l) => g (ρ.symm x)) h
      simpa [Equiv.trans_apply] using this
    · intro h
      refine Equiv.ext fun x => ?_
      have := congr_arg (fun g : Equiv.Perm (Torus l) => g (ρ x)) h
      simpa [Equiv.trans_apply] using this
  by_cases h : π.trans (netEdge e) = σ
  · rw [ite_eq_left_iff.mpr fun hc => absurd (hiff.mpr h) hc,
      ite_eq_left_iff.mpr fun hc => absurd h hc]
  · rw [ite_eq_right_iff.mpr fun hc => absurd (hiff.mp hc) h,
      ite_eq_right_iff.mpr fun hc => absurd hc h]

lemma perm_D_sq_avg_eq_trace (l : ℕ) (t : ℝ) :
    let V := (l + 3) ^ 3
    (∑ σ : Equiv.Perm (Torus l),
      (((V.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2)) /
        (V.factorial : ℝ) =
      ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) (2 * t) (deltaVec σ)).ofLp σ := by
  intro V
  have hVf_pos : (0 : ℝ) < (V.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos V
  have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (V.factorial : ℝ) := by
    rw [Fintype.card_perm]
    have : Fintype.card (Torus l) = V := by simp [Torus, V]
    rw [this]
  have hdiag : ∀ σ : Equiv.Perm (Torus l),
      (heatOp l (permAct l) (2 * t) (deltaVec σ)).ofLp σ =
      (heatOp l (permAct l) (2 * t) (deltaVec 1)).ofLp 1 := by
    intro σ
    have h := heatOp_permAct_right_inv l (2 * t) σ 1 1
    have h1 : σ.trans (1 : Equiv.Perm (Torus l)) = σ := Equiv.ext fun _ => rfl
    rw [h1] at h
    exact h
  have hR : ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) (2 * t) (deltaVec σ)).ofLp σ =
      (V.factorial : ℝ) * (heatOp l (permAct l) (2 * t) (deltaVec 1)).ofLp 1 := by
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h2t : (heatOp l (permAct l) (2 * t) (deltaVec 1)).ofLp 1 =
      ∑ σ : Equiv.Perm (Torus l), ((heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2 := by
    rw [show (2 * t : ℝ) = t + t by ring, ← inner_deltaVec_left 1, heatOp_comp,
      ← heatOp_isSymmetric, inner_eq_sum]
    apply Finset.sum_congr rfl; intro σ _
    have hsym : (heatOp l (permAct l) t (deltaVec 1)).ofLp σ =
        (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 := by
      rw [← inner_deltaVec_left σ, ← inner_deltaVec_left 1, ← heatOp_isSymmetric, real_inner_comm]
    rw [hsym, sq]
  rw [hR, h2t]
  have hsq : ∑ σ : Equiv.Perm (Torus l),
      ((V.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2 =
      (V.factorial : ℝ) ^ 2 *
        ∑ σ : Equiv.Perm (Torus l), ((heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
  rw [hsq]
  field_simp

end PermActionAndTrace

section OneParticleAndLiggett

def siteAct (l : ℕ) : PermAction (Torus l) (Torus l) where
  act σ x := σ x
  act_one _ := rfl
  act_mul _ _ _ := rfl

def sepAct (l p : ℕ) : PermAction (Torus l) { A : Finset (Torus l) // A.card = p } where
  act σ A := ⟨A.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, A.2]⟩
  act_one A := by apply Subtype.ext; ext x; simp
  act_mul σ τ A := by apply Subtype.ext; ext x; simp [Finset.image_image]

private lemma edgeTip_ne_self {l : ℕ} (x : Torus l) (d : Fin 3) : x ≠ edgeTip x d := by
  intro h
  have h1 := congr_fun h d
  simp only [edgeTip, ite_true] at h1
  have h2 : (1 : ZMod (l + 3)) = 0 := add_left_cancel (a := x d) (by simpa using h1.symm)
  have h3 := congr_arg ZMod.val h2
  have : Fact (1 < l + 3) := ⟨by omega⟩
  rw [ZMod.val_one (l + 3), ZMod.val_zero] at h3
  omega

private lemma one_sub_cos_ge_four_sq {R m : ℕ} (hR : 1 ≤ R) (hm : 2 * m ≤ R) :
    4 * ((m : ℝ) / (R : ℝ)) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * (m : ℝ) / (R : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have htheta_nn : 0 ≤ Real.pi * (m : ℝ) / (R : ℝ) := by positivity
  have htheta_le : Real.pi * (m : ℝ) / (R : ℝ) ≤ Real.pi / 2 := by
    have hmR : 2 * (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast hm
    rw [div_le_div_iff₀ hR_pos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_lb : (2 / Real.pi) * (Real.pi * (m : ℝ) / (R : ℝ)) ≤
      Real.sin (Real.pi * (m : ℝ) / (R : ℝ)) :=
    Real.mul_le_sin htheta_nn htheta_le
  have hsimpl : (2 / Real.pi) * (Real.pi * (m : ℝ) / (R : ℝ)) = 2 * (m : ℝ) / (R : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rw [hsimpl] at hsin_lb
  have hcos : 1 - Real.cos (2 * Real.pi * (m : ℝ) / (R : ℝ)) =
      2 * Real.sin (Real.pi * (m : ℝ) / (R : ℝ)) ^ 2 := by
    have h2 : 2 * Real.pi * (m : ℝ) / (R : ℝ) = 2 * (Real.pi * (m : ℝ) / (R : ℝ)) := by ring
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (m : ℝ) / (R : ℝ))]
  rw [hcos]
  have hsq : (2 * (m : ℝ) / (R : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (m : ℝ) / (R : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin_lb 2
  have h8 : 2 * (2 * (m : ℝ) / (R : ℝ)) ^ 2 = 8 * ((m : ℝ) / (R : ℝ)) ^ 2 := by ring
  nlinarith [sq_nonneg ((m : ℝ) / (R : ℝ))]

private lemma oneD_gauss_sum_le (l : ℕ) :
    let R : ℕ := l + 3
    ∑ m : ZMod R, Real.exp (-((R : ℝ) ^ 2) * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / (R : ℝ)))) ≤ 10 := by
  intro R
  have hR_pos : 1 ≤ R := by dsimp [R]; omega
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hterm : ∀ m : ZMod R,
      Real.exp (-((R : ℝ) ^ 2) * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / (R : ℝ)))) ≤
      Real.exp (-(min (m.val : ℝ) ((R - m.val : ℕ) : ℝ))) := by
    intro m
    apply Real.exp_le_exp.mpr
    have hm_lt : m.val < R := ZMod.val_lt m
    by_cases hhalf : 2 * m.val ≤ R
    · have hlb := one_sub_cos_ge_four_sq hR_pos hhalf
      have hmin : min (m.val : ℝ) ((R - m.val : ℕ) : ℝ) = (m.val : ℝ) := by
        apply min_eq_left
        have : m.val ≤ R - m.val := by omega
        exact_mod_cast this
      rw [hmin]
      have hsq : 4 * (m.val : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / (R : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hlb (sq_nonneg (R : ℝ))
        have h2 : (R : ℝ) ^ 2 * (4 * ((m.val : ℝ) / (R : ℝ)) ^ 2) = 4 * (m.val : ℝ) ^ 2 := by
          field_simp
        linarith
      have hge1 : (m.val : ℝ) ≤ 4 * (m.val : ℝ) ^ 2 := by
        by_cases hm0 : m.val = 0
        · simp [hm0]
        · have : (1 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
          nlinarith
      linarith
    · have hcomp : 2 * (R - m.val) ≤ R := by omega
      have hlb := one_sub_cos_ge_four_sq hR_pos hcomp
      have hcos_eq : Real.cos (2 * Real.pi * ((R - m.val : ℕ) : ℝ) / (R : ℝ)) =
          Real.cos (2 * Real.pi * (m.val : ℝ) / (R : ℝ)) := by
        have harg : 2 * Real.pi * ((R - m.val : ℕ) : ℝ) / (R : ℝ) =
            2 * Real.pi - 2 * Real.pi * (m.val : ℝ) / (R : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hm_lt)]; field_simp
        rw [harg, Real.cos_two_pi_sub]
      rw [hcos_eq] at hlb
      have hmin : min (m.val : ℝ) ((R - m.val : ℕ) : ℝ) = ((R - m.val : ℕ) : ℝ) := by
        apply min_eq_right
        have : R - m.val ≤ m.val := by omega
        exact_mod_cast this
      rw [hmin]
      have hsq : 4 * ((R - m.val : ℕ) : ℝ) ^ 2 ≤
          (R : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / (R : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hlb (sq_nonneg (R : ℝ))
        have h2 : (R : ℝ) ^ 2 * (4 * (((R - m.val : ℕ) : ℝ) / (R : ℝ)) ^ 2) =
            4 * ((R - m.val : ℕ) : ℝ) ^ 2 := by field_simp
        linarith
      have hge1 : ((R - m.val : ℕ) : ℝ) ≤ 4 * ((R - m.val : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((R - m.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ R - m.val by omega)
        nlinarith
      linarith
  refine le_trans (Finset.sum_le_sum fun m _ => hterm m) ?_
  have hsum_range : ∑ m : ZMod R, Real.exp (-(min (m.val : ℝ) ((R - m.val : ℕ) : ℝ))) =
      ∑ j ∈ Finset.range R, Real.exp (-(min (j : ℝ) ((R - j : ℕ) : ℝ))) := by
    refine Finset.sum_bij (fun m _ => m.val) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_range.mpr (ZMod.val_lt m)
    · intro m₁ _ m₂ _ h; exact ZMod.val_injective R h
    · intro j hj; exact ⟨(j : ZMod R), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
    · intro m _; rfl
  rw [hsum_range]
  have hsplit : ∑ j ∈ Finset.range R, Real.exp (-(min (j : ℝ) ((R - j : ℕ) : ℝ))) ≤
      ∑ j ∈ Finset.range R, (Real.exp (-(j : ℝ)) + Real.exp (-((R - j : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum; intro j _
    rcases le_total (j : ℝ) ((R - j : ℕ) : ℝ) with h | h
    · rw [min_eq_left h]; linarith [Real.exp_pos (-((R - j : ℕ) : ℝ))]
    · rw [min_eq_right h]; linarith [Real.exp_pos (-(j : ℝ))]
  refine le_trans hsplit ?_
  rw [Finset.sum_add_distrib]
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, Real.exp (-(j : ℝ)) ≤ 3 := by
    intro n
    have hpow : ∀ j : ℕ, Real.exp (-(j : ℝ)) = (Real.exp (-1)) ^ j := fun j => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    have hlt1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    have hne1 : Real.exp (-1) ≠ 1 := ne_of_lt hlt1
    rw [geom_sum_eq hne1]
    have hden_pos : 0 < 1 - Real.exp (-1) := by linarith
    have hnum_le : 1 - (Real.exp (-1)) ^ n ≤ 1 := by linarith [pow_nonneg (Real.exp_pos (-1)).le n]
    have hfrac : (Real.exp (-1) ^ n - 1) / (Real.exp (-1) - 1) = (1 - Real.exp (-1) ^ n) / (1 - Real.exp (-1)) := by
      field_simp; ring
    rw [hfrac, div_le_iff₀ hden_pos]
    have hexp_le : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by norm_num)
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hgeom2 : ∑ j ∈ Finset.range R, Real.exp (-((R - j : ℕ) : ℝ)) ≤ 3 := by
    have hbij : ∑ j ∈ Finset.range R, Real.exp (-((R - j : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 R, Real.exp (-(k : ℝ)) := by
      refine Finset.sum_bij (fun j _ => R - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨R - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hbij]
    have hsub : Finset.Icc 1 R ⊆ Finset.range (R + 1) := by
      intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le) (hgeom (R + 1))
  linarith [hgeom R, hgeom2]

lemma oneParticle_eigen_cos (l : ℕ) (k y : Torus l) :
    let v : ESpace (Torus l) := toE fun x => Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3))
    let lamk : ℝ := ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3)))
    torusGen l (siteAct l) v = lamk • v := by
  intro v lamk
  ext x
  rw [torusGen_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, v, toE, WithLp.ofLp_toLp, siteAct]
  have hterm : ∀ e : Torus l × Fin 3,
      Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * torusDot k (Equiv.swap e.1 (edgeTip e.1 e.2) x - y) / ((l : ℝ) + 3)) =
      if e.1 = x then
        Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * torusDot k (x + unitVec l e.2 - y) / ((l : ℝ) + 3))
      else if edgeTip e.1 e.2 = x then
        Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * torusDot k (x - unitVec l e.2 - y) / ((l : ℝ) + 3))
      else 0 := by
    intro e
    have htip : edgeTip e.1 e.2 = e.1 + unitVec l e.2 := by funext j; simp [edgeTip, unitVec]
    by_cases h1 : e.1 = x
    · subst h1; simp only [ite_true, Equiv.swap_apply_left, htip]
    · by_cases h2 : edgeTip e.1 e.2 = x
      · simp only [h1, h2, ite_false, ite_true, Equiv.swap_apply_right]
        have he1 : e.1 = x - unitVec l e.2 := by rw [← h2, htip]; abel
        rw [he1]
      · simp only [h1, h2, ite_false]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2), sub_self]
  simp_rw [hterm, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  dsimp only [lamk]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro d _
  have hdisj : ∀ a : Torus l, ¬ (a = x ∧ edgeTip a d = x) := fun a ⟨h1, h2⟩ => by
    subst h1; exact edgeTip_ne_self a d h2.symm
  have hsplit : ∑ a : Torus l,
      (if a = x then
        Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * torusDot k (x + unitVec l d - y) / ((l : ℝ) + 3))
      else if edgeTip a d = x then
        Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * torusDot k (x - unitVec l d - y) / ((l : ℝ) + 3))
      else 0) =
      (Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * torusDot k (x + unitVec l d - y) / ((l : ℝ) + 3))) +
      (Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * torusDot k (x - unitVec l d - y) / ((l : ℝ) + 3))) := by
    have hrew : ∀ a : Torus l,
        (if a = x then
          Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
          Real.cos (2 * Real.pi * torusDot k (x + unitVec l d - y) / ((l : ℝ) + 3))
        else if edgeTip a d = x then
          Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
          Real.cos (2 * Real.pi * torusDot k (x - unitVec l d - y) / ((l : ℝ) + 3))
        else 0) =
        (if a = x then
          Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
          Real.cos (2 * Real.pi * torusDot k (x + unitVec l d - y) / ((l : ℝ) + 3)) else 0) +
        (if a = x - unitVec l d then
          Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) -
          Real.cos (2 * Real.pi * torusDot k (x - unitVec l d - y) / ((l : ℝ) + 3)) else 0) := by
      intro a
      have htip_iff : edgeTip a d = x ↔ a = x - unitVec l d := by
        have htip : edgeTip a d = a + unitVec l d := by funext j; simp [edgeTip, unitVec]
        rw [htip]; constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
      by_cases h1 : a = x
      · have h2 : a ≠ x - unitVec l d := fun h => hdisj a ⟨h1, htip_iff.mpr h⟩
        rw [ite_eq_left_iff.mpr fun hc => absurd h1 hc,
          ite_eq_left_iff.mpr fun hc => absurd h1 hc,
          ite_eq_right_iff.mpr fun hc => absurd hc h2, add_zero]
      · by_cases h2 : a = x - unitVec l d
        · have h3 : edgeTip a d = x := htip_iff.mpr h2
          rw [ite_eq_right_iff.mpr fun hc => absurd hc h1,
            ite_eq_right_iff.mpr fun hc => absurd hc h1,
            ite_eq_left_iff.mpr fun hc => absurd h3 hc,
            ite_eq_left_iff.mpr fun hc => absurd h2 hc, zero_add]
        · have h3 : edgeTip a d ≠ x := fun h => h2 (htip_iff.mp h)
          rw [ite_eq_right_iff.mpr fun hc => absurd hc h1,
            ite_eq_right_iff.mpr fun hc => absurd hc h1,
            ite_eq_right_iff.mpr fun hc => absurd hc h3,
            ite_eq_right_iff.mpr fun hc => absurd hc h2, add_zero]
    simp_rw [hrew, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ x) h
    · rw [Finset.sum_eq_single (x - unitVec l d)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit]
  have hdot : torusDot k (unitVec l d) = ((k d).val : ℝ) := by
    unfold torusDot unitVec
    have : Fact (1 < l + 3) := ⟨by omega⟩
    fin_cases d <;> simp [ZMod.val_one (l + 3)]
  have hcos_plus : Real.cos (2 * Real.pi * torusDot k (x + unitVec l d - y) / ((l : ℝ) + 3)) =
      Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3) +
        2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3)) := by
    have h1 : x + unitVec l d - y = (x - y) + unitVec l d := by abel
    rw [h1, (torusDot_angle_add k (x - y) (unitVec l d)).1, hdot]
    congr 1; ring
  have hcos_minus : Real.cos (2 * Real.pi * torusDot k (x - unitVec l d - y) / ((l : ℝ) + 3)) =
      Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3) -
        2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3)) := by
    have h0 : x - unitVec l d - y = -((y - x) + unitVec l d) := by abel
    rw [h0, (torusDot_angle_neg k ((y - x) + unitVec l d)).1, (torusDot_angle_add k (y - x) (unitVec l d)).1, hdot]
    have harg1 : 2 * Real.pi * (torusDot k (y - x) + ((k d).val : ℝ)) / ((l : ℝ) + 3) =
        2 * Real.pi * torusDot k (y - x) / ((l : ℝ) + 3) + 2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) := by ring
    rw [harg1, Real.cos_add, Real.cos_sub]
    have hyx : y - x = -(x - y) := by abel
    rw [hyx]
    have hA : Real.cos (2 * Real.pi * torusDot k (-(x - y)) / ((l : ℝ) + 3)) =
        Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) := (torusDot_angle_neg k (x - y)).1
    have hB : Real.sin (2 * Real.pi * torusDot k (-(x - y)) / ((l : ℝ) + 3)) =
        -Real.sin (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) := (torusDot_angle_neg k (x - y)).2
    rw [hA, hB]; ring
  rw [hcos_plus, hcos_minus, Real.cos_add, Real.cos_sub]
  ring

lemma oneParticle_heat_Rsq_le (l : ℕ) (x y : Torus l) :
    (heatOp l (siteAct l) (((l : ℝ) + 3) ^ 2) (deltaVec y)).ofLp x ≤
      1000 / (((l + 3) ^ 3 : ℕ) : ℝ) := by
  let N : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  let vk : Torus l → ESpace (Torus l) := fun k =>
    toE fun t => Real.cos (2 * Real.pi * torusDot k (t - y) / ((l : ℝ) + 3))
  let lamk : Torus l → ℝ := fun k =>
    ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3)))
  have hdecomp : deltaVec y = N⁻¹ • ∑ k : Torus l, vk k := by
    ext t
    simp only [deltaVec_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, vk, toE]
    rw [torus_cos_orth l (t - y)]
    by_cases hty : t = y
    · subst hty
      simp only [sub_self, ite_true]
      exact (inv_mul_cancel₀ hN_pos.ne').symm
    · have hne : t - y ≠ 0 := sub_ne_zero.mpr hty
      simp [hty, hne]
  rw [hdecomp, map_smul, map_sum]
  have heig : ∀ k : Torus l,
      heatOp l (siteAct l) (((l : ℝ) + 3) ^ 2) (vk k) =
      Real.exp (-(((l : ℝ) + 3) ^ 2) * lamk k) • vk k := fun k =>
    heatOp_eigenvalue l (siteAct l) (((l : ℝ) + 3) ^ 2) (lamk k) (oneParticle_eigen_cos l k y)
  simp_rw [heig]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    vk, toE]
  have hle_sum : ∑ k : Torus l,
      Real.exp (-(((l : ℝ) + 3) ^ 2) * lamk k) *
        Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) ≤
      ∑ k : Torus l, Real.exp (-(((l : ℝ) + 3) ^ 2) * lamk k) := by
    apply Finset.sum_le_sum; intro k _
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  have hfact : ∑ k : Torus l, Real.exp (-(((l : ℝ) + 3) ^ 2) * lamk k) =
      (∑ m : ZMod (l + 3),
        Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / ((l : ℝ) + 3))))) ^ 3 := by
    let e3 : Torus l ≃ ZMod (l + 3) × ZMod (l + 3) × ZMod (l + 3) :=
      { toFun := fun k => (k 0, k 1, k 2)
        invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun k => funext fun j => by fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have h1 : ∑ k : Torus l, Real.exp (-(((l : ℝ) + 3) ^ 2) * lamk k) =
        ∑ p : ZMod (l + 3) × ZMod (l + 3) × ZMod (l + 3),
          Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (p.1.val : ℝ) / ((l : ℝ) + 3)))) *
          Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (p.2.1.val : ℝ) / ((l : ℝ) + 3)))) *
          Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (p.2.2.val : ℝ) / ((l : ℝ) + 3)))) := by
      refine Fintype.sum_equiv e3 _ _ fun k => ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [e3, Equiv.coe_fn_mk, lamk]; rw [Fin.sum_univ_three]; ring
    rw [h1, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ a : ZMod (l + 3), ∑ b : ZMod (l + 3),
        Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3)))) *
        Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (b.val : ℝ) / ((l : ℝ) + 3))))) =
        (∑ m : ZMod (l + 3),
          Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / ((l : ℝ) + 3))))) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [h2]; ring
  have h1d : ∑ m : ZMod (l + 3),
      Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / ((l : ℝ) + 3)))) ≤ 10 := by
    have h := oneD_gauss_sum_le l
    have hcast : (((l + 3 : ℕ) : ℝ)) = (l : ℝ) + 3 := by push_cast; ring
    simpa [hcast] using h
  have h1d_nn : 0 ≤ ∑ m : ZMod (l + 3),
      Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / ((l : ℝ) + 3)))) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hcube : (∑ m : ZMod (l + 3),
      Real.exp (-(((l : ℝ) + 3) ^ 2) * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / ((l : ℝ) + 3))))) ^ 3 ≤ 1000 := by
    calc _ ≤ (10 : ℝ) ^ 3 := pow_le_pow_left₀ h1d_nn h1d 3
      _ = 1000 := by norm_num
  have hgoal : (1000 : ℝ) / N = N⁻¹ * 1000 := by ring
  change N⁻¹ * _ ≤ (1000 : ℝ) / N
  rw [hgoal]
  exact mul_le_mul_of_nonneg_left (le_trans hle_sum (hfact ▸ hcube)) (inv_nonneg.mpr hN_pos.le)

private lemma sep_gen_sub_indep_nonneg (l p : ℕ) {ψ : Torus l → ℝ} (hψ : ∀ x, 0 ≤ ψ x)
    (A : { S : Finset (Torus l) // S.card = p }) :
    let Φ : ESpace { S : Finset (Torus l) // S.card = p } := toE fun B => ∏ x ∈ B.1, ψ x
    ∑ x ∈ A.1, (torusGen l (siteAct l) (toE ψ)).ofLp x * (∏ w ∈ A.1.erase x, ψ w) ≤
      (torusGen l (sepAct l p) Φ).ofLp A := by
  intro Φ
  rw [torusGen_apply]
  have hLHS : ∑ x ∈ A.1, (torusGen l (siteAct l) (toE ψ)).ofLp x * (∏ w ∈ A.1.erase x, ψ w) =
      (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3, ∑ x ∈ A.1,
        (ψ x - ψ (Equiv.swap e.1 (edgeTip e.1 e.2) x)) * (∏ w ∈ A.1.erase x, ψ w) := by
    have h1 : ∀ x ∈ A.1,
        (torusGen l (siteAct l) (toE ψ)).ofLp x * (∏ w ∈ A.1.erase x, ψ w) =
        (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          (ψ x - ψ (Equiv.swap e.1 (edgeTip e.1 e.2) x)) * (∏ w ∈ A.1.erase x, ψ w) := by
      intro x _
      rw [torusGen_apply]; dsimp only [toE, siteAct]
      rw [mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  rw [hLHS]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro e _
  let u := e.1
  let v := edgeTip e.1 e.2
  have huv : u ≠ v := edgeTip_ne_self e.1 e.2
  have hinner_zero : ∀ x ∈ A.1, x ≠ u → x ≠ v →
      (ψ x - ψ (Equiv.swap u v x)) * (∏ w ∈ A.1.erase x, ψ w) = 0 := by
    intro x _ hxu hxv
    rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, sub_self, zero_mul]
  by_cases hu : u ∈ A.1
  · by_cases hv : v ∈ A.1
    · have himg : A.1.image (Equiv.swap u v) = A.1 := by
        ext t; simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          by_cases h1 : w = u
          · subst h1; simpa using hv
          · by_cases h2 : w = v
            · subst h2; simpa using hu
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro ht
          refine ⟨Equiv.swap u v t, ?_, by simp⟩
          by_cases h1 : t = u
          · subst h1; simpa using hv
          · by_cases h2 : t = v
            · subst h2; simpa using hu
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hR0 : Φ.ofLp A - Φ.ofLp (sepAct l p |>.act (Equiv.swap u v) A) = 0 := by
        dsimp only [Φ, toE, sepAct]; rw [himg, sub_self]
      rw [hR0, ← Finset.add_sum_erase _ _ hu,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)]
      have hrest : ∑ x ∈ (A.1.erase u).erase v,
          (ψ x - ψ (Equiv.swap u v x)) * (∏ w ∈ A.1.erase x, ψ w) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          hinner_zero x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      rw [hrest, add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hprod_u : ∏ w ∈ A.1.erase u, ψ w = ψ v * ∏ w ∈ (A.1.erase u).erase v, ψ w :=
        (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)).symm
      have hprod_v : ∏ w ∈ A.1.erase v, ψ w = ψ u * ∏ w ∈ (A.1.erase u).erase v, ψ w := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv, hu⟩), Finset.erase_right_comm]
      rw [hprod_u, hprod_v]
      have hP_nn : 0 ≤ ∏ w ∈ (A.1.erase u).erase v, ψ w := Finset.prod_nonneg fun w _ => hψ w
      have hfact : (ψ u - ψ v) * (ψ v * ∏ w ∈ (A.1.erase u).erase v, ψ w) +
          (ψ v - ψ u) * (ψ u * ∏ w ∈ (A.1.erase u).erase v, ψ w) =
          -(ψ u - ψ v) ^ 2 * ∏ w ∈ (A.1.erase u).erase v, ψ w := by ring
      rw [hfact]
      nlinarith [sq_nonneg (ψ u - ψ v)]
    · have himg : A.1.image (Equiv.swap u v) = insert v (A.1.erase u) := by
        ext t; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨w, hw, rfl⟩
          by_cases h1 : w = u
          · subst h1; left; simp
          · right
            have h2 : w ≠ v := fun h => hv (h ▸ hw)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨h1, hw⟩
        · rintro (rfl | ⟨hne, ht⟩)
          · exact ⟨u, hu, by simp⟩
          · have h2 : t ≠ v := fun h => hv (h ▸ ht)
            exact ⟨t, ht, Equiv.swap_apply_of_ne_of_ne hne h2⟩
      have hv_not : v ∉ A.1.erase u := fun h => hv (Finset.mem_of_mem_erase h)
      have hR : Φ.ofLp A - Φ.ofLp (sepAct l p |>.act (Equiv.swap u v) A) =
          (ψ u - ψ v) * ∏ w ∈ A.1.erase u, ψ w := by
        dsimp only [Φ, toE, sepAct]
        rw [himg, Finset.prod_insert hv_not, ← Finset.mul_prod_erase A.1 ψ hu]; ring
      rw [hR, Finset.sum_eq_single u]
      · dsimp only [u, v]; rw [Equiv.swap_apply_left]
      · intro x hx hxu
        exact hinner_zero x hx hxu (fun h => hv (h ▸ hx))
      · intro h; exact absurd hu h
  · by_cases hv : v ∈ A.1
    · have himg : A.1.image (Equiv.swap u v) = insert u (A.1.erase v) := by
        ext t; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨w, hw, rfl⟩
          by_cases h2 : w = v
          · subst h2; left; simp
          · right
            have h1 : w ≠ u := fun h => hu (h ▸ hw)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨h2, hw⟩
        · rintro (rfl | ⟨hne, ht⟩)
          · exact ⟨v, hv, by simp⟩
          · have h1 : t ≠ u := fun h => hu (h ▸ ht)
            exact ⟨t, ht, Equiv.swap_apply_of_ne_of_ne h1 hne⟩
      have hu_not : u ∉ A.1.erase v := fun h => hu (Finset.mem_of_mem_erase h)
      have hR : Φ.ofLp A - Φ.ofLp (sepAct l p |>.act (Equiv.swap u v) A) =
          (ψ v - ψ u) * ∏ w ∈ A.1.erase v, ψ w := by
        dsimp only [Φ, toE, sepAct]
        rw [himg, Finset.prod_insert hu_not, ← Finset.mul_prod_erase A.1 ψ hv]; ring
      rw [hR, Finset.sum_eq_single v]
      · dsimp only [u, v]; rw [Equiv.swap_apply_right]
      · intro x hx hxv
        exact hinner_zero x hx (fun h => hu (h ▸ hx)) hxv
      · intro h; exact absurd hv h
    · have himg : A.1.image (Equiv.swap u v) = A.1 := by
        ext t; simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwu : w ≠ u := fun h => hu (h ▸ hw)
          have hwv : w ≠ v := fun h => hv (h ▸ hw)
          rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; exact hw
        · intro ht
          have htu : t ≠ u := fun h => hu (h ▸ ht)
          have htv : t ≠ v := fun h => hv (h ▸ ht)
          exact ⟨t, ht, Equiv.swap_apply_of_ne_of_ne htu htv⟩
      have hR0 : Φ.ofLp A - Φ.ofLp (sepAct l p |>.act (Equiv.swap u v) A) = 0 := by
        dsimp only [Φ, toE, sepAct]; rw [himg, sub_self]
      have hL0 : ∑ x ∈ A.1, (ψ x - ψ (Equiv.swap u v x)) * (∏ w ∈ A.1.erase x, ψ w) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          hinner_zero x hx (fun h => hu (h ▸ hx)) (fun h => hv (h ▸ hx))
      rw [hR0, hL0]

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r => ∏ i ∈ s, f i r)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hfs
    have hfun : (fun r => ∏ i ∈ insert a s, f i r) = fun r => f a r * ∏ i ∈ s, f i r := by
      funext r; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

lemma liggett_sep_product_le (l p : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {φ : Torus l → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (A : { S : Finset (Torus l) // S.card = p }) :
    (heatOp l (sepAct l p) t (toE fun B => ∏ x ∈ B.1, φ x)).ofLp A ≤
      ∏ x ∈ A.1, (heatOp l (siteAct l) t (toE φ)).ofLp x := by
  let hS := torusGen_isSymmetric l (sepAct l p)
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  let ψ : ℝ → ESpace (Torus l) := fun s => heatOp l (siteAct l) s (toE φ)
  let Φ : ℝ → ESpace { S : Finset (Torus l) // S.card = p } := fun s =>
    toE fun B => ∏ x ∈ B.1, (ψ s).ofLp x
  let dΦ : ℝ → ESpace { S : Finset (Torus l) // S.card = p } := fun s =>
    toE fun B => -(∑ x ∈ B.1, (torusGen l (siteAct l) (ψ s)).ofLp x *
      ∏ w ∈ B.1.erase x, (ψ s).ofLp w)
  let g : ℝ → ℝ := fun s => (heatOp l (sepAct l p) (t - s) (Φ s)).ofLp A
  have hΦ_coord : ∀ (s : ℝ) (B : { S : Finset (Torus l) // S.card = p }),
      HasDerivAt (fun r => (Φ r).ofLp B) ((dΦ s).ofLp B) s := by
    intro s B
    have hsite : ∀ x ∈ B.1, HasDerivAt (fun r => (ψ r).ofLp x)
        (-(torusGen l (siteAct l) (ψ s)).ofLp x) s :=
      fun x _ => heatOp_hasDerivAt_coord l (siteAct l) (toE φ) x s
    have hprod := hasDerivAt_finset_prod B.1 (fun x r => (ψ r).ofLp x)
      (fun x => -(torusGen l (siteAct l) (ψ s)).ofLp x) s hsite
    refine hprod.congr_deriv ?_
    dsimp only [dΦ, toE]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g
        ((heatOp l (sepAct l p) (t - s) (torusGen l (sepAct l p) (Φ s) + dΦ s)).ofLp A) s := by
    intro s
    have hg_eq : g = fun r => ∑ i : Fin (Module.finrank ℝ (ESpace { S : Finset (Torus l) // S.card = p })),
        Real.exp (-(t - r) * μ i) * inner ℝ (b i) (Φ r) * (b i : ESpace _).ofLp A := by
      funext r
      dsimp only [g]
      rw [heatOp_apply_eig]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hg_eq]
    have hsum : HasDerivAt
        (fun r => ∑ i : Fin (Module.finrank ℝ (ESpace { S : Finset (Torus l) // S.card = p })),
          Real.exp (-(t - r) * μ i) * inner ℝ (b i) (Φ r) * (b i : ESpace _).ofLp A)
        (∑ i : Fin (Module.finrank ℝ (ESpace { S : Finset (Torus l) // S.card = p })),
          (Real.exp (-(t - s) * μ i) * μ i * inner ℝ (b i) (Φ s) +
           Real.exp (-(t - s) * μ i) * inner ℝ (b i) (dΦ s)) * (b i : ESpace _).ofLp A) s := by
      apply HasDerivAt.fun_sum; intro i _
      have hexp : HasDerivAt (fun r => Real.exp (-(t - r) * μ i)) (Real.exp (-(t - s) * μ i) * μ i) s := by
        have hlin : HasDerivAt (fun r : ℝ => -(t - r) * μ i) (μ i) s := by
          have h1 : HasDerivAt (fun r : ℝ => r - t) (1 - 0) s :=
            (hasDerivAt_id s).sub (hasDerivAt_const s t)
          have h2 : (fun r : ℝ => -(t - r) * μ i) = fun r => (r - t) * μ i := by funext r; ring
          rw [h2]
          simpa using h1.mul_const (μ i)
        exact (Real.hasDerivAt_exp (-(t - s) * μ i)).comp s hlin
      have hinner : HasDerivAt (fun r => inner ℝ (b i) (Φ r)) (inner ℝ (b i) (dΦ s)) s := by
        have hfn : (fun r => inner ℝ (b i) (Φ r)) = fun r => ∑ B, (b i : ESpace _).ofLp B * (Φ r).ofLp B := by
          funext r; exact inner_eq_sum (b i) (Φ r)
        rw [hfn, inner_eq_sum]
        apply HasDerivAt.fun_sum; intro B _
        exact (hΦ_coord s B).const_mul _
      exact (hexp.mul hinner).mul_const _
    refine hsum.congr_deriv ?_
    rw [heatOp_apply_eig]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    change (Real.exp (-(t - s) * μ i) * μ i * inner ℝ (b i) (Φ s) +
        Real.exp (-(t - s) * μ i) * inner ℝ (b i) (dΦ s)) * (b i : ESpace _).ofLp A =
      Real.exp (-(t - s) * μ i) * inner ℝ (b i) (torusGen l (sepAct l p) (Φ s) + dΦ s) * (b i : ESpace _).ofLp A
    rw [inner_add_right, ← hS (b i) (Φ s), hS.apply_eigenvectorBasis rfl i, inner_smul_left, conj_trivial]
    dsimp only [μ, b]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun s _ => (hg_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg_deriv s).deriv]
      apply heatOp_nonneg l (sepAct l p) (by linarith [hs.2])
      intro B
      simp only [WithLp.ofLp_add, Pi.add_apply, dΦ, toE]
      have hψ_nn : ∀ x, 0 ≤ (ψ s).ofLp x := fun x =>
        heatOp_nonneg l (siteAct l) (le_of_lt hs.1) hφ x
      have hstep := sep_gen_sub_indep_nonneg l p hψ_nn B
      have htoE : toE (ψ s).ofLp = ψ s := by ext x; rfl
      rw [htoE] at hstep
      linarith
  have h0t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g, Φ, ψ] at h0t
  rw [sub_zero, sub_self, heatOp_zero l (sepAct l p), heatOp_zero l (siteAct l)] at h0t
  exact h0t

theorem sep_trace_Rsq_le (l p : ℕ) :
    ∑ A : { S : Finset (Torus l) // S.card = p },
      (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A ≤ (3000 : ℝ) ^ p := by
  let N : ℕ := (l + 3) ^ 3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hdiag : ∀ A : { S : Finset (Torus l) // S.card = p },
      (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A ≤
        (1000 * (p : ℝ) / (N : ℝ)) ^ p := by
    intro A
    let φ : Torus l → ℝ := fun x => if x ∈ A.1 then 1 else 0
    have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by dsimp [φ]; split_ifs <;> norm_num
    have hdelta : deltaVec A = toE fun B => ∏ x ∈ B.1, φ x := by
      ext B
      simp only [deltaVec_apply, toE, φ]
      by_cases hBA : B = A
      · subst hBA
        rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
        exact (Finset.prod_eq_one fun x hx => by simp [hx]).symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h hBA]
        have hnot : ¬ B.1 ⊆ A.1 := fun hsub =>
          hBA (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2])))
        rw [Finset.not_subset] at hnot
        obtain ⟨x, hxB, hxA⟩ := hnot
        exact (Finset.prod_eq_zero hxB (by simp [hxA])).symm
    rw [hdelta]
    refine le_trans (liggett_sep_product_le l p (by positivity) hφ_nn A) ?_
    have hsite_le : ∀ x ∈ A.1, (heatOp l (siteAct l) (((l : ℝ) + 3) ^ 2) (toE φ)).ofLp x ≤
        1000 * (p : ℝ) / (N : ℝ) := by
      intro x _
      have hφ_sum : toE φ = ∑ y ∈ A.1, deltaVec y := by
        ext t
        simp only [toE, WithLp.ofLp_sum, Finset.sum_apply, deltaVec_apply, φ]
        by_cases ht : t ∈ A.1
        · rw [ite_eq_left_iff.mpr fun h => absurd ht h, Finset.sum_eq_single t]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro h; exact absurd ht h
        · rw [ite_eq_right_iff.mpr fun h => absurd h ht]
          exact (Finset.sum_eq_zero fun y hy => by simp [show t ≠ y from fun h => ht (h ▸ hy)]).symm
      rw [hφ_sum, map_sum]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      calc ∑ y ∈ A.1, (heatOp l (siteAct l) (((l : ℝ) + 3) ^ 2) (deltaVec y)).ofLp x
          ≤ ∑ _y ∈ A.1, (1000 / (N : ℝ)) := Finset.sum_le_sum fun y _ => oneParticle_heat_Rsq_le l x y
        _ = 1000 * (p : ℝ) / (N : ℝ) := by
            rw [Finset.sum_const, A.2, nsmul_eq_mul]; ring
    have hsite_nn : ∀ x ∈ A.1, 0 ≤ (heatOp l (siteAct l) (((l : ℝ) + 3) ^ 2) (toE φ)).ofLp x :=
      fun x _ => heatOp_nonneg l (siteAct l) (by positivity) (v := toE φ) hφ_nn x
    have hprod_le : ∀ (S : Finset (Torus l)) (f : Torus l → ℝ) (c : ℝ),
        (∀ x ∈ S, 0 ≤ f x) → (∀ x ∈ S, f x ≤ c) → ∏ x ∈ S, f x ≤ ∏ _x ∈ S, c := by
      intro S f c hf0 hfc
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hfa0 := hf0 a (Finset.mem_insert_self a s)
        have hfac := hfc a (Finset.mem_insert_self a s)
        have hs0 : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
        have hsc : ∀ x ∈ s, f x ≤ c := fun x hx => hfc x (Finset.mem_insert_of_mem hx)
        exact mul_le_mul hfac (ih hs0 hsc) (Finset.prod_nonneg hs0) (le_trans hfa0 hfac)
    calc ∏ x ∈ A.1, (heatOp l (siteAct l) (((l : ℝ) + 3) ^ 2) (toE φ)).ofLp x
        ≤ ∏ _x ∈ A.1, (1000 * (p : ℝ) / (N : ℝ)) := hprod_le A.1 _ _ hsite_nn hsite_le
      _ = (1000 * (p : ℝ) / (N : ℝ)) ^ p := by rw [Finset.prod_const, A.2]
  calc ∑ A : { S : Finset (Torus l) // S.card = p },
        (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A
      ≤ ∑ _A : { S : Finset (Torus l) // S.card = p }, (1000 * (p : ℝ) / (N : ℝ)) ^ p :=
        Finset.sum_le_sum fun A _ => hdiag A
    _ = ((N.choose p : ℕ) : ℝ) * (1000 * (p : ℝ) / (N : ℝ)) ^ p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        have hcard : Fintype.card { S : Finset (Torus l) // S.card = p } = N.choose p := by
          have h1 : Fintype.card { S : Finset (Torus l) // S.card = p } =
              (Finset.powersetCard p (Finset.univ : Finset (Torus l))).card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
                invFun := fun A => ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1, Finset.card_powersetCard, Finset.card_univ]
          have : Fintype.card (Torus l) = N := by simp [Torus, N]
          rw [this]
        exact_mod_cast hcard
    _ ≤ (3000 : ℝ) ^ p := by
        have hch : ((N.choose p : ℕ) : ℝ) * (p.factorial : ℝ) ≤ (N : ℝ) ^ p := by
          have hnat : N.choose p * p.factorial ≤ N ^ p := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow N p
          exact_mod_cast hnat
        have hpf_pos : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
        have hch_div : ((N.choose p : ℕ) : ℝ) ≤ (N : ℝ) ^ p / (p.factorial : ℝ) :=
          (le_div_iff₀ hpf_pos).mpr hch
        have hp_exp : (p : ℝ) ^ p / (p.factorial : ℝ) ≤ Real.exp (p : ℝ) := by
          have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) p) (p + 1)
          have h2 : (p : ℝ) ^ p / (p.factorial : ℝ) ≤
              ∑ i ∈ Finset.range (p + 1), (p : ℝ) ^ i / (i.factorial : ℝ) :=
            Finset.single_le_sum (f := fun i => (p : ℝ) ^ i / (i.factorial : ℝ))
              (fun i _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) i) (Nat.cast_nonneg _))
              (Finset.mem_range.mpr (Nat.lt_succ_self p))
          exact le_trans h2 h1
        have he_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hrew : ((N : ℝ) ^ p / (p.factorial : ℝ)) * (1000 * (p : ℝ) / (N : ℝ)) ^ p =
            (1000 : ℝ) ^ p * ((p : ℝ) ^ p / (p.factorial : ℝ)) := by
          rw [mul_div_assoc, mul_pow, div_pow]; field_simp
        calc ((N.choose p : ℕ) : ℝ) * (1000 * (p : ℝ) / (N : ℝ)) ^ p
            ≤ ((N : ℝ) ^ p / (p.factorial : ℝ)) * (1000 * (p : ℝ) / (N : ℝ)) ^ p :=
              mul_le_mul_of_nonneg_right hch_div (by positivity)
          _ = (1000 : ℝ) ^ p * ((p : ℝ) ^ p / (p.factorial : ℝ)) := hrew
          _ ≤ (1000 : ℝ) ^ p * Real.exp (p : ℝ) :=
              mul_le_mul_of_nonneg_left hp_exp (by positivity)
          _ = (1000 * Real.exp 1) ^ p := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          _ ≤ (3000 : ℝ) ^ p := by
              apply pow_le_pow_left₀ (by positivity); linarith

end OneParticleAndLiggett

section ForgetColorsContraction

noncomputable def multiCoeff {N : ℕ} (nu : Fin N → ℕ) (z0 : Fin N) : ℕ :=
  (∑ a ∈ Finset.univ.erase z0, nu a).factorial / ∏ a ∈ Finset.univ.erase z0, (nu a).factorial

private lemma card_words_with_support_aux {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    (nu : Fin N → ℕ) (z0 : Fin N) (A : Finset X)
    (hcardA : A.card = ∑ a ∈ Finset.univ.erase z0, nu a)
    (hsum : ∑ a : Fin N, nu a = Fintype.card X) :
    (Finset.univ.filter (fun w : Word X N =>
      colorCount w = nu ∧ Finset.univ.filter (fun x => w x ≠ z0) = A)).card *
        (∏ a ∈ Finset.univ.erase z0, (nu a).factorial) = A.card.factorial := by
  classical
  let S := Finset.univ.filter (fun w : Word X N =>
    colorCount w = nu ∧ Finset.univ.filter (fun x => w x ≠ z0) = A)
  let p := A.card
  let eA : Fin p ≃ { x : X // x ∈ A } := (Fintype.equivFinOfCardEq (by simp [p])).symm
  let L : List (Fin N) := (Finset.univ.erase z0).toList.flatMap fun a => List.replicate (nu a) a
  have hlen : L.length = p := by
    dsimp only [L]
    rw [List.length_flatMap]
    have hmap : ((Finset.univ.erase z0).toList.map fun a => (List.replicate (nu a) a).length) =
        (Finset.univ.erase z0).toList.map nu := by
      apply List.map_congr_left; intro a _; simp
    rw [hmap]
    have hsumL : ((Finset.univ.erase z0).toList.map nu).sum = ∑ a ∈ Finset.univ.erase z0, nu a := by
      simp
    omega
  let cRef : Fin p → Fin N := fun j => L[j.1]'(hlen.symm ▸ j.2)
  have hcount : ∀ a : Fin N,
      (Finset.univ.filter fun j : Fin p => cRef j = a).card = if a = z0 then 0 else nu a := by
    intro a
    have hfilt : (Finset.univ.filter fun j : Fin p => cRef j = a).card = L.count a := by
      have hmap : L = (List.finRange p).map cRef := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 _
          simp [cRef]
      have h1 : L.count a = ((List.finRange p).filter fun j => decide (cRef j = a)).length := by
        rw [hmap, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
        rfl
      rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange p).filter _)]
      congr 1; ext j; simp
    rw [hfilt]
    dsimp only [L]
    rw [List.count_flatMap]
    have hmap2 : (Finset.univ.erase z0).toList.map (List.count a ∘ fun b => List.replicate (nu b) b) =
        (Finset.univ.erase z0).toList.map (fun b => if a = b then nu b else 0) := by
      apply List.map_congr_left; intro b _
      change List.count a (List.replicate (nu b) b) = if a = b then nu b else 0
      rw [List.count_replicate]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    rw [hmap2]
    have hsumL : ((Finset.univ.erase z0).toList.map (fun b => if a = b then nu b else 0)).sum =
        ∑ b ∈ Finset.univ.erase z0, (if a = b then nu b else 0) := by
      simp
    rw [hsumL]
    by_cases haz : a = z0
    · subst haz; simp only [ite_true]
      exact Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm]
    · simp only [haz, ite_false]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨haz, Finset.mem_univ _⟩) h
  let mapPerm : Equiv.Perm (Fin p) → Word X N := fun π x =>
    if hx : x ∈ A then cRef (π (eA.symm ⟨x, hx⟩)) else z0
  have hmemS : ∀ π : Equiv.Perm (Fin p), mapPerm π ∈ S := by
    intro π
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · funext a
      by_cases haz : a = z0
      · subst haz
        have hcomp : Finset.univ.filter (fun x : X => mapPerm π x = a) = Finset.univ \ A := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mapPerm]
          by_cases hx : x ∈ A
          · simp only [hx, not_true_eq_false, iff_false]
            intro h
            have hcnt := hcount a; simp only [ite_true] at hcnt
            have hpos : 0 < (Finset.univ.filter fun j : Fin p => cRef j = a).card :=
              Finset.card_pos.mpr ⟨π (eA.symm ⟨x, hx⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            omega
          · simp [hx]
        unfold colorCount
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have h1 : nu a + ∑ b ∈ Finset.univ.erase a, nu b = Fintype.card X := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]; exact hsum
        omega
      · unfold colorCount
        have hbij : (Finset.univ.filter fun x : X => mapPerm π x = a).card =
            (Finset.univ.filter fun j : Fin p => cRef j = a).card := by
          refine Finset.card_bij (fun x hx => π (eA.symm ⟨x, ?_⟩)) ?_ ?_ ?_
          · by_contra hxA
            have h := (Finset.mem_filter.mp hx).2
            simp [mapPerm, hxA, Ne.symm haz] at h
          · intro x hx
            have h := (Finset.mem_filter.mp hx).2
            have hxA : x ∈ A := by
              by_contra h0; simp [mapPerm, h0, Ne.symm haz] at h
            simp only [mapPerm, hxA, dite_true] at h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            exact congr_arg Subtype.val (eA.symm.injective (π.injective heq))
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            refine ⟨(eA (π.symm j)).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [mapPerm, (eA (π.symm j)).2, hj']
            · simp
        rw [hbij, hcount a]; simp [haz]
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPerm]
      by_cases hx : x ∈ A
      · simp only [hx, dite_true, iff_true]
        intro h
        have hcnt := hcount z0; simp only [ite_true] at hcnt
        have hpos : 0 < (Finset.univ.filter fun j : Fin p => cRef j = z0).card :=
          Finset.card_pos.mpr ⟨π (eA.symm ⟨x, hx⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      · simp [hx]
  have hfiber : ∀ w ∈ S,
      (Finset.univ.filter fun π : Equiv.Perm (Fin p) => mapPerm π = w).card =
        ∏ a ∈ Finset.univ.erase z0, (nu a).factorial := by
    intro w hw
    obtain ⟨hcc, hsupp⟩ := (Finset.mem_filter.mp hw).2
    let fiberA : Fin N → Finset (Fin p) := fun a => Finset.univ.filter fun j => cRef j = a
    let fiberW : Fin N → Finset (Fin p) := fun a => Finset.univ.filter fun j => w (eA j).1 = a
    have hcard_eq : ∀ a ∈ Finset.univ.erase z0, (fiberW a).card = (fiberA a).card := by
      intro a ha
      have haz : a ≠ z0 := (Finset.mem_erase.mp ha).1
      rw [show (fiberA a).card = nu a by simpa [fiberA, haz] using hcount a]
      have hbij : (fiberW a).card = (Finset.univ.filter fun x : X => w x = a).card := by
        refine Finset.card_bij (fun j _ => (eA j).1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact eA.injective (Subtype.ext h)
        · intro x hx
          have hxa : w x = a := (Finset.mem_filter.mp hx).2
          have hxA : x ∈ A := by
            rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa ▸ haz⟩
          exact ⟨eA.symm ⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxa]⟩, by simp⟩
      rw [hbij]; exact congr_fun hcc a
    have hchar : ∀ π : Equiv.Perm (Fin p),
        mapPerm π = w ↔ ∀ j : Fin p, cRef (π j) = w (eA j).1 := by
      intro π
      constructor
      · intro h j; have := congr_fun h (eA j).1; simpa [mapPerm, (eA j).2] using this
      · intro h; funext x
        by_cases hx : x ∈ A
        · simpa [mapPerm, hx] using h (eA.symm ⟨x, hx⟩)
        · simp only [mapPerm, hx, dite_false]
          by_contra hne
          have hx' : x ∈ Finset.univ.filter (fun y => w y ≠ z0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
          rw [hsupp] at hx'; exact hx hx'
    let P := ∀ a : { a : Fin N // a ∈ Finset.univ.erase z0 },
      { j : Fin p // j ∈ fiberW a.1 } ≃ { j : Fin p // j ∈ fiberA a.1 }
    have hcardP : Fintype.card P = ∏ a ∈ Finset.univ.erase z0, (nu a).factorial := by
      rw [Fintype.card_pi]
      have hprod : ∏ a : { a : Fin N // a ∈ Finset.univ.erase z0 },
          Fintype.card ({ j : Fin p // j ∈ fiberW a.1 } ≃ { j : Fin p // j ∈ fiberA a.1 }) =
          ∏ a : { a : Fin N // a ∈ Finset.univ.erase z0 }, (nu a.1).factorial := by
        apply Finset.prod_congr rfl; intro a _
        have h1 : Fintype.card { j : Fin p // j ∈ fiberW a.1 } = nu a.1 := by
          rw [Fintype.card_coe, hcard_eq a.1 a.2]
          have haz : a.1 ≠ z0 := (Finset.mem_erase.mp a.2).1
          simpa [fiberA, haz] using hcount a.1
        have h2 : Fintype.card { j : Fin p // j ∈ fiberA a.1 } = nu a.1 := by
          rw [Fintype.card_coe]
          have haz : a.1 ≠ z0 := (Finset.mem_erase.mp a.2).1
          simpa [fiberA, haz] using hcount a.1
        have heq : { j : Fin p // j ∈ fiberW a.1 } ≃ { j : Fin p // j ∈ fiberA a.1 } :=
          Fintype.equivOfCardEq (h1.trans h2.symm)
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm, h1]
      rw [hprod]
      exact Finset.prod_coe_sort (Finset.univ.erase z0) (fun a => (nu a).factorial)
    rw [← hcardP, ← Fintype.card_coe]
    let memW : ∀ j : Fin p, w (eA j).1 ∈ Finset.univ.erase z0 := fun j => by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      have hj : (eA j).1 ∈ Finset.univ.filter (fun x => w x ≠ z0) := by
        rw [hsupp]; exact (eA j).2
      exact (Finset.mem_filter.mp hj).2
    let memA : ∀ j : Fin p, cRef j ∈ Finset.univ.erase z0 := fun j => by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hcnt := hcount z0; simp only [ite_true] at hcnt
      have hpos : 0 < (Finset.univ.filter fun i : Fin p => cRef i = z0).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      omega
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ a =>
          { toFun := fun ⟨j, hj⟩ => ⟨π j, by
              have h1 := (hchar π).mp (Finset.mem_filter.mp hπ).2 j
              have h2 : w (eA j).1 = a.1 := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans h2⟩⟩
            invFun := fun ⟨j, hj⟩ => ⟨π.symm j, by
              have h1 := (hchar π).mp (Finset.mem_filter.mp hπ).2 (π.symm j)
              have h2 : cRef j = a.1 := (Finset.mem_filter.mp hj).2
              simp only [Equiv.apply_symm_apply] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm.trans h2⟩⟩
            left_inv := fun ⟨j, _⟩ => by ext; simp
            right_inv := fun ⟨j, _⟩ => by ext; simp }
        invFun := fun f =>
          let π : Equiv.Perm (Fin p) :=
            { toFun := fun j => (f ⟨w (eA j).1, memW j⟩ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
              invFun := fun j => ((f ⟨cRef j, memA j⟩).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
              left_inv := fun j => by
                dsimp only
                have hc : cRef (f ⟨w (eA j).1, memW j⟩ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 = w (eA j).1 :=
                  (Finset.mem_filter.mp (f ⟨w (eA j).1, memW j⟩ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
                have ha : (⟨cRef (f ⟨w (eA j).1, memW j⟩ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1, memA _⟩ :
                    { a : Fin N // a ∈ Finset.univ.erase z0 }) = ⟨w (eA j).1, memW j⟩ := Subtype.ext hc
                have hcast : ∀ (a b : { a : Fin N // a ∈ Finset.univ.erase z0 }) (h : a = b)
                    (x : { j : Fin p // j ∈ fiberA a.1 }) (y : { j : Fin p // j ∈ fiberA b.1 }),
                    x.1 = y.1 → ((f a).symm x).1 = ((f b).symm y).1 := by
                  rintro a _ rfl x y hxy; rw [Subtype.ext hxy]
                rw [hcast _ _ ha _ _ rfl]; simp
              right_inv := fun j => by
                dsimp only
                have hw' : w (eA ((f ⟨cRef j, memA j⟩).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1).1 = cRef j :=
                  (Finset.mem_filter.mp ((f ⟨cRef j, memA j⟩).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
                have ha : (⟨w (eA ((f ⟨cRef j, memA j⟩).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1).1, memW _⟩ :
                    { a : Fin N // a ∈ Finset.univ.erase z0 }) = ⟨cRef j, memA j⟩ := Subtype.ext hw'
                have hcast : ∀ (a b : { a : Fin N // a ∈ Finset.univ.erase z0 }) (h : a = b)
                    (x : { j : Fin p // j ∈ fiberW a.1 }) (y : { j : Fin p // j ∈ fiberW b.1 }),
                    x.1 = y.1 → (f a x).1 = (f b y).1 := by
                  rintro a _ rfl x y hxy; rw [Subtype.ext hxy]
                rw [hcast _ _ ha _ _ rfl]; simp }
          ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar π).mpr fun j =>
            (Finset.mem_filter.mp (f ⟨w (eA j).1, memW j⟩ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2⟩⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext; refine Equiv.ext fun j => ?_; rfl
        right_inv := fun f => by
          funext a; refine Equiv.ext fun ⟨j, hj⟩ => ?_; apply Subtype.ext
          have hja : w (eA j).1 = a.1 := (Finset.mem_filter.mp hj).2
          have ha : (⟨w (eA j).1, memW j⟩ : { b : Fin N // b ∈ Finset.univ.erase z0 }) = a := Subtype.ext hja
          have hcast : ∀ (b c : { b : Fin N // b ∈ Finset.univ.erase z0 }) (h : b = c)
              (x : { j : Fin p // j ∈ fiberW b.1 }) (y : { j : Fin p // j ∈ fiberW c.1 }),
              x.1 = y.1 → (f b x).1 = (f c y).1 := by
            rintro b _ rfl x y hxy; rw [Subtype.ext hxy]
          exact hcast _ _ ha ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ ⟨j, hj⟩ rfl }
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin p))).card =
      ∑ w ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin p) => mapPerm π = w).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := mapPerm) (fun π _ => hmemS π)]
    apply Finset.sum_congr rfl; intro w _; rw [Finset.card_eq_sum_ones]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  have hsum_fib : ∑ w ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin p) => mapPerm π = w).card =
      S.card * ∏ a ∈ Finset.univ.erase z0, (nu a).factorial := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hsum_fib] at hpart
  exact hpart.symm

lemma card_words_with_support {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    (nu : Fin N → ℕ) (z0 : Fin N) (A : Finset X)
    (hcardA : A.card = ∑ a ∈ Finset.univ.erase z0, nu a)
    (hsum : ∑ a : Fin N, nu a = Fintype.card X) :
    (Finset.univ.filter (fun w : Word X N =>
      colorCount w = nu ∧ Finset.univ.filter (fun x => w x ≠ z0) = A)).card =
      multiCoeff nu z0 := by
  have hprod_pos : 0 < ∏ a ∈ Finset.univ.erase z0, (nu a).factorial :=
    Finset.prod_pos fun a _ => Nat.factorial_pos _
  have hmul := card_words_with_support_aux nu z0 A hcardA hsum
  rw [hcardA] at hmul
  unfold multiCoeff
  exact Nat.eq_div_of_mul_eq_left hprod_pos.ne' hmul

private lemma word_heat_diag_le_sep (l m p : ℕ)
    (w : Word (Torus l) m) (z0 : Fin m)
    (A : { S : Finset (Torus l) // S.card = p })
    (hA : A.1 = Finset.univ.filter fun x : Torus l => w x ≠ z0) :
    (heatOp l (wordAction (Torus l) m) (((l : ℝ) + 3) ^ 2) (deltaVec w)).ofLp w ≤
      (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A := by
  rw [heatOp_eq_tsum_net, heatOp_eq_tsum_net]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine Summable.tsum_le_tsum ?_ (heatOp_summable_net _ _ _ _ _) (heatOp_summable_net _ _ _ _ _)
  intro n
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg (by positivity) n) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum; intro e _
  simp only [deltaVec_apply, wordAction, sepAct]
  by_cases h1 : (fun x => w ((netEdge e)⁻¹ x)) = w
  · have h2 : A.1.image (netEdge e) = A.1 := by
      rw [hA]
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hw : w y = w ((netEdge e) y) := by
          have h := congr_fun h1 ((netEdge e) y)
          simpa using h
        rw [← hw]; exact hy
      · intro hx
        refine ⟨(netEdge e)⁻¹ x, ?_, by simp⟩
        have hw : w ((netEdge e)⁻¹ x) = w x := congr_fun h1 x
        rwa [hw]
    have h2' : (⟨A.1.image (netEdge e), by rw [Finset.card_image_of_injective _ (netEdge e).injective, A.2]⟩ :
        { S : Finset (Torus l) // S.card = p }) = A := Subtype.ext h2
    rw [ite_eq_left_iff.mpr fun hc => absurd h1 hc, ite_eq_left_iff.mpr fun hc => absurd h2' hc]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc h1]
    split_ifs <;> norm_num

theorem word_weight_trace_Rsq_le (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (hsum : ∑ a : Fin ((l + 3) ^ 3), nu a = (l + 3) ^ 3) :
    let N : ℕ := (l + 3) ^ 3
    let z0 : Fin N := ⟨0, by positivity⟩
    let p : ℕ := N - nu z0
    ∑ w ∈ Finset.univ.filter (fun w : Word (Torus l) N => colorCount w = nu),
      (heatOp l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) (deltaVec w)).ofLp w ≤
      (multiCoeff nu z0 : ℝ) * (3000 : ℝ) ^ p := by
  intro N z0 p
  have hnu0_le : nu z0 ≤ N := by
    have h1 : nu z0 ≤ ∑ a : Fin N, nu a :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
    have h2 : ∑ a : Fin N, nu a = N := hsum
    omega
  have hp_sum : ∑ a ∈ Finset.univ.erase z0, nu a = p := by
    have h1 : nu z0 + ∑ a ∈ Finset.univ.erase z0, nu a = N := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ z0)]; exact hsum
    omega
  let S : Finset (Word (Torus l) N) := Finset.univ.filter (fun w => colorCount w = nu)
  have hsupp_card : ∀ w : Word (Torus l) N, colorCount w = nu →
      (Finset.univ.filter fun x : Torus l => w x ≠ z0).card = p := by
    intro w hcc
    have hdisj : Disjoint (Finset.univ.filter fun x : Torus l => w x ≠ z0)
        (Finset.univ.filter fun x : Torus l => w x = z0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : (Finset.univ.filter fun x : Torus l => w x ≠ z0) ∪
        (Finset.univ.filter fun x : Torus l => w x = z0) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em' (w x = z0)
    have h1 : (Finset.univ.filter fun x : Torus l => w x ≠ z0).card +
        (Finset.univ.filter fun x : Torus l => w x = z0).card = Fintype.card (Torus l) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have h2 : (Finset.univ.filter fun x : Torus l => w x = z0).card = nu z0 := congr_fun hcc z0
    have h3 : Fintype.card (Torus l) = N := by simp [Torus, N]
    omega
  let supp : Word (Torus l) N → Finset (Torus l) := fun w => Finset.univ.filter fun x => w x ≠ z0
  have hsupp_mem : ∀ w ∈ S, supp w ∈ Finset.powersetCard p (Finset.univ : Finset (Torus l)) := by
    intro w hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsupp_card w (Finset.mem_filter.mp hw).2⟩
  change ∑ w ∈ S, (heatOp l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) (deltaVec w)).ofLp w ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hsupp_mem]
  have hfib_le : ∀ A ∈ Finset.powersetCard p (Finset.univ : Finset (Torus l)),
      ∑ w ∈ S.filter (fun w => supp w = A),
        (heatOp l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) (deltaVec w)).ofLp w ≤
      (multiCoeff nu z0 : ℝ) *
        (if hA : A ∈ Finset.powersetCard p (Finset.univ : Finset (Torus l)) then
          (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2)
            (deltaVec ⟨A, (Finset.mem_powersetCard.mp hA).2⟩)).ofLp
              ⟨A, (Finset.mem_powersetCard.mp hA).2⟩ else 0) := by
    intro A hA
    simp only [hA, ↓reduceDIte]
    let Asub : { B : Finset (Torus l) // B.card = p } := ⟨A, (Finset.mem_powersetCard.mp hA).2⟩
    have hle1 : ∑ w ∈ S.filter (fun w => supp w = A),
        (heatOp l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) (deltaVec w)).ofLp w ≤
      ∑ _w ∈ S.filter (fun w => supp w = A),
        (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2) (deltaVec Asub)).ofLp Asub := by
      apply Finset.sum_le_sum; intro w hw
      exact word_heat_diag_le_sep l N p w z0 Asub (Finset.mem_filter.mp hw).2.symm
    refine le_trans hle1 ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun w => supp w = A)).card = multiCoeff nu z0 := by
      have hfilt : S.filter (fun w => supp w = A) =
          Finset.univ.filter (fun w : Word (Torus l) N =>
            colorCount w = nu ∧ Finset.univ.filter (fun x => w x ≠ z0) = A) := by
        ext w; simp [S, supp]
      rw [hfilt]
      exact card_words_with_support nu z0 A ((Finset.mem_powersetCard.mp hA).2.trans hp_sum.symm)
        (by simpa [Torus, N] using hsum)
    rw [hcard]
  have hsum_fib := Finset.sum_le_sum hfib_le
  refine le_trans hsum_fib ?_
  rw [← Finset.mul_sum]
  have hsum_eq : ∑ A ∈ (Finset.powersetCard p (Finset.univ : Finset (Torus l))).attach,
      (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2)
        (deltaVec ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩)).ofLp
          ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ =
      ∑ A : { B : Finset (Torus l) // B.card = p },
        (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A := by
    refine Finset.sum_bij (fun A _ => ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h; exact Subtype.ext (congr_arg (Subtype.val : { B : Finset (Torus l) // B.card = p } → _) h)
    · intro B _
      exact ⟨⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro _ _; rfl
  have hrew : ∑ A ∈ Finset.powersetCard p (Finset.univ : Finset (Torus l)),
      (if hA : A ∈ Finset.powersetCard p (Finset.univ : Finset (Torus l)) then
        (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2)
          (deltaVec ⟨A, (Finset.mem_powersetCard.mp hA).2⟩)).ofLp
            ⟨A, (Finset.mem_powersetCard.mp hA).2⟩ else 0) =
      ∑ A : { B : Finset (Torus l) // B.card = p },
        (heatOp l (sepAct l p) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A := by
    rw [← Finset.sum_attach (Finset.powersetCard p (Finset.univ : Finset (Torus l)))]
    simpa using hsum_eq
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (sep_trace_Rsq_le l p) (Nat.cast_nonneg _)

def OmegaK (l k : ℕ) := { f : Fin k → Torus l // Function.Injective f }

instance (l k : ℕ) : Fintype (OmegaK l k) := by unfold OmegaK; infer_instance
instance (l k : ℕ) : DecidableEq (OmegaK l k) := by unfold OmegaK; infer_instance

def omegaAct (l k : ℕ) : PermAction (Torus l) (OmegaK l k) where
  act σ f := ⟨σ ∘ f.1, σ.injective.comp f.2⟩
  act_one f := by apply Subtype.ext; ext i; rfl
  act_mul σ τ f := by apply Subtype.ext; ext i; rfl

theorem labeled_k_trace_Rsq_le (l k : ℕ) :
    ∑ f : OmegaK l k,
      (heatOp l (omegaAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec f)).ofLp f ≤
      (k.factorial : ℝ) * (3000 : ℝ) ^ k := by
  let φ : OmegaK l k → { A : Finset (Torus l) // A.card = k } := fun f =>
    ⟨Finset.univ.image f.1, by rw [Finset.card_image_of_injective _ f.2, Finset.card_univ, Fintype.card_fin]⟩
  have hφ_eqv : ∀ σ f, φ ((omegaAct l k).act σ f) = (sepAct l k).act σ (φ f) := by
    intro σ f
    apply Subtype.ext; ext x
    simp [φ, omegaAct, sepAct, Finset.image_image]
  have hle : ∑ f : OmegaK l k, (heatOp l (omegaAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec f)).ofLp f ≤
      ∑ f : OmegaK l k, (heatOp l (sepAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec (φ f))).ofLp (φ f) :=
    Finset.sum_le_sum fun f _ =>
      heatOp_diag_le_of_equivariant l (omegaAct l k) (sepAct l k) φ hφ_eqv (by positivity) f
  refine le_trans hle ?_
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := φ)]
  have hfib : ∀ A : { A : Finset (Torus l) // A.card = k },
      ∑ f ∈ Finset.univ.filter (fun f : OmegaK l k => φ f = A),
        (heatOp l (sepAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec (φ f))).ofLp (φ f) =
      (k.factorial : ℝ) *
        (heatOp l (sepAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A := by
    intro A
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : OmegaK l k => φ f = A),
        (heatOp l (sepAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec (φ f))).ofLp (φ f) =
        (heatOp l (sepAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec A)).ofLp A := by
      intro f hf; rw [(Finset.mem_filter.mp hf).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun f : OmegaK l k => φ f = A)).card = k.factorial := by
      let eA : Fin k ≃ { x : Torus l // x ∈ A.1 } :=
        (Fintype.equivFinOfCardEq (by simp [A.2])).symm
      rw [← Fintype.card_coe]
      have hperm : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [← hperm]
      refine Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ =>
            let hA : Finset.univ.image f.1 = A.1 := congr_arg Subtype.val (Finset.mem_filter.mp hf).2
            let g : Fin k → Fin k := fun i => eA.symm ⟨f.1 i, hA ▸ Finset.mem_image_of_mem f.1 (Finset.mem_univ i)⟩
            have hbij : Function.Bijective g := (Finite.injective_iff_bijective).mp fun i j hij =>
              f.2 (congr_arg Subtype.val (eA.symm.injective hij))
            Equiv.ofBijective g hbij
          invFun := fun π =>
            ⟨⟨fun i => (eA (π i)).1, fun i j hij => π.injective (eA.injective (Subtype.ext hij))⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
              ext x; simp only [φ, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩; exact (eA (π i)).2
              · intro hx; exact ⟨π.symm (eA.symm ⟨x, hx⟩), by simp⟩)⟩⟩
          left_inv := fun ⟨f, hf⟩ => by
            apply Subtype.ext; apply Subtype.ext; funext i; simp [Equiv.ofBijective_apply]
          right_inv := fun π => by
            refine Equiv.ext fun i => ?_; simp }
    exact_mod_cast hcard
  simp_rw [hfib, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sep_trace_Rsq_le l k) (Nat.cast_nonneg _)

end ForgetColorsContraction

end FerroPermCmp
