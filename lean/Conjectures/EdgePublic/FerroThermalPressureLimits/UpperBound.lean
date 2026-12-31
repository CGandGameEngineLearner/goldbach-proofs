import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBoundGlobal
import Conjectures.EdgePublic.FerroThermalPressureLimits.MacroBound
import Conjectures.EdgePublic.FerroThermalPressureLimits.MacroSplit
import Conjectures.EdgePublic.FerroThermalPressureLimits.UpperBoundBox
import Conjectures.EdgePublic.FerroThermalPressureLimits.SingleBoxUpper

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part 7: Global Upper Bounds (`b > 0` via Tilted Product, `b = 0` via Macro-Tree) -/

private lemma dotProduct_eq_inner_real {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    dotProduct x.ofLp y.ofLp = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]

private lemma isHermitian_smul_real {n : Type*} {M : Matrix n n ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

private lemma card_secSub_eq_choose {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (p : ℕ) :
    Module.finrank ℝ (secSub S p) = S.card.choose p := by
  let S_p := Finset.univ.filter fun η : S → Bool => downCount S η = p
  let u : S_p → secSub S p := fun η => ⟨singleVec η.1, fun θ hθ => by
    rw [singleVec_apply, ite_eq_right (fun h => hθ (by rw [h]; exact (Finset.mem_filter.mp η.2).2))]⟩
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro η₁ η₂
    change inner ℝ (singleVec η₁.1) (singleVec η₂.1) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, singleVec_apply, mul_ite, mul_one, mul_zero]
    by_cases h : η₁ = η₂
    · subst h; simp
    · rw [ite_eq_right h, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      exact ite_eq_right fun he => h (Subtype.ext he)
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨v, hv⟩ _
    have hexp : (⟨v, hv⟩ : secSub S p) = ∑ η : S_p, v.ofLp η.1 • u η := by
      apply Subtype.ext; ext θ
      have hval : (↑(∑ η : S_p, v.ofLp η.1 • u η) : EuclideanSpace ℝ (S → Bool)).ofLp θ =
          ∑ η : S_p, v.ofLp η.1 * singleVec η.1 θ := by
        rw [Submodule.coe_sum]
        simp [Finset.sum_apply, u]
      change v.ofLp θ = (↑(∑ η : S_p, v.ofLp η.1 • u η) : EuclideanSpace ℝ (S → Bool)).ofLp θ
      rw [hval]
      by_cases hθ : downCount S θ = p
      · let η0 : S_p := ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩⟩
        rw [Finset.sum_eq_single η0]
        · simp [singleVec_apply, η0]
        · intro η _ hne; simp [singleVec_apply, ite_eq_right (fun (he : θ = η.1) => hne (Subtype.ext he.symm))]
        · intro h; exact absurd (Finset.mem_univ η0) h
      · rw [hv θ hθ]; symm
        exact Finset.sum_eq_zero fun η _ => by
          rw [singleVec_apply, ite_eq_right (fun h => hθ (by rw [h]; exact (Finset.mem_filter.mp η.2).2)), mul_zero]
    rw [hexp]
    exact Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩)
  have hdim : Module.finrank ℝ (secSub S p) = S_p.card := by
    rw [← finrank_top ℝ (secSub S p), ← hspan, finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_coe]
  rw [hdim]
  have heq_ch : S_p.card = ((Finset.univ : Finset S).powersetCard p).card :=
    Finset.card_bij (fun η _ => Finset.univ.filter fun x : S => η x = false)
      (fun η hη => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hη).2⟩)
      (fun η₁ _ η₂ _ h => funext fun x => by
        have hx := Finset.ext_iff.mp h x
        cases h1 : η₁ x <;> cases h2 : η₂ x
        · rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2] at hx; simp at hx
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2] at hx; simp at hx
        · rfl)
      (fun s hs => ⟨fun x => !decide (x ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have : (Finset.univ.filter fun x : S => (!decide (x ∈ s)) = false) = s := by ext x; simp
        unfold downCount; rw [this]; exact (Finset.mem_powersetCard.mp hs).2⟩, by ext x; simp⟩)
  rw [heq_ch, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

private lemma exp_sum_quad_jensen {n α ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (b₁ : OrthonormalBasis α ℝ (EuclideanSpace ℝ n))
    (b₂ : OrthonormalBasis ι ℝ (EuclideanSpace ℝ n))
    (μ₁ : α → ℝ) (μ₂ : ι → ℝ)
    (hquad : ∀ i : ι, ∑ a : α, μ₁ a * (inner ℝ (b₁ a) (b₂ i)) ^ 2 = μ₂ i) :
    ∑ i : ι, Real.exp (-μ₂ i) ≤ ∑ a : α, Real.exp (-μ₁ a) := by
  calc ∑ i : ι, Real.exp (-μ₂ i)
      ≤ ∑ i : ι, ∑ a : α, (inner ℝ (b₁ a) (b₂ i)) ^ 2 * Real.exp (-μ₁ a) :=
        Finset.sum_le_sum fun i _ => by
          rw [← hquad i]
          have hs1 : ∑ a : α, (inner ℝ (b₁ a) (b₂ i)) ^ 2 = 1 := by
            simpa [b₂.orthonormal.1 i] using b₁.sum_sq_inner_right (b₂ i)
          simpa [smul_eq_mul, Finset.sum_neg_distrib, mul_comm] using
            convexOn_exp.map_sum_le (t := Finset.univ)
              (w := fun a => (inner ℝ (b₁ a) (b₂ i)) ^ 2) (p := fun a => -μ₁ a)
              (fun _ _ => sq_nonneg _) hs1 (fun _ _ => Set.mem_univ _)
    _ = ∑ a : α, (∑ i : ι, (inner ℝ (b₁ a) (b₂ i)) ^ 2) * Real.exp (-μ₁ a) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ a : α, Real.exp (-μ₁ a) :=
        Finset.sum_congr rfl fun a _ => by
          have hp : ∑ i : ι, (inner ℝ (b₁ a) (b₂ i)) ^ 2 = 1 := by
            simpa [real_inner_comm, b₁.orthonormal.1 a] using b₂.sum_sq_inner_right (b₁ a)
          rw [hp, one_mul]

/-- Step 1: `∑_{p ≤ |S|/2} e^{-b p} W(β, p)` bounded by `Tr exp(-(b N_↓ + β H))` on any graph `(S, E_S)`. -/
private lemma tilted_sec_le_exp_eig {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (E_S : Finset (S × S)) (b β : ℝ)
    (hM_herm : (b • Matrix.diagonal (fun η : S → Bool => (downCount S η : ℝ)) + β • graphHB S E_S).IsHermitian) :
    ∑ p ∈ Finset.range (S.card + 1), Real.exp (-b * (p : ℝ)) *
        subTrace (graphHB S E_S) (graphHB_isHermitian S E_S) (secSub S p)
          (fun _ => graphHB_preserves_secSub S E_S p) β ≤
      ∑ i : S → Bool, Real.exp (-hM_herm.eigenvalues i) := by
  let N_op : Matrix (S → Bool) (S → Bool) ℝ := Matrix.diagonal fun η => (downCount S η : ℝ)
  let M : Matrix (S → Bool) (S → Bool) ℝ := b • N_op + β • graphHB S E_S
  let bp : ∀ p : Fin (S.card + 1), OrthonormalBasis (Fin (Module.finrank ℝ (secSub S p.val))) ℝ (secSub S p.val) :=
    fun p => (restrictMat_isSymmetric (graphHB_isHermitian S E_S) (secSub S p.val)
      (fun _ => graphHB_preserves_secSub S E_S p.val)).eigenvectorBasis rfl
  let evp : ∀ p : Fin (S.card + 1), Fin (Module.finrank ℝ (secSub S p.val)) → ℝ :=
    fun p => (restrictMat_isSymmetric (graphHB_isHermitian S E_S) (secSub S p.val)
      (fun _ => graphHB_preserves_secSub S E_S p.val)).eigenvalues rfl
  let ι := Σ p : Fin (S.card + 1), Fin (Module.finrank ℝ (secSub S p.val))
  let u : ι → EuclideanSpace ℝ (S → Bool) := fun q => (bp q.1 q.2).1
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩
    by_cases hp : p₁ = p₂
    · subst hp; simp only [u]
      by_cases hk : k₁ = k₂
      · subst hk; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq,
          show ‖((bp p₁ k₁).1 : EuclideanSpace ℝ (S → Bool))‖ = ‖bp p₁ k₁‖ from rfl,
          (bp p₁).orthonormal.1 k₁, one_pow]
      · have hne : (⟨p₁, k₁⟩ : ι) ≠ ⟨p₁, k₂⟩ := fun h => hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [ite_eq_right hne]
        exact (orthonormal_iff_ite.mp (bp p₁).orthonormal k₁ k₂).trans (ite_eq_right hk)
    · rw [ite_eq_right fun h => hp (congr_arg Sigma.fst h), EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      exact Finset.sum_eq_zero fun η _ => by
        by_cases hc : downCount S η = p₁.val
        · rw [(bp p₂ k₂).2 η (fun h => hp (Fin.ext (hc.symm.trans h))), zero_mul]
        · rw [(bp p₁ k₁).2 η hc, mul_zero]
  have hcard_ι : Fintype.card ι = Module.finrank ℝ (EuclideanSpace ℝ (S → Bool)) := by
    rw [Fintype.card_sigma, finrank_euclideanSpace]
    simp_rw [card_secSub_eq_choose S, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun p => S.card.choose p), Nat.sum_range_choose,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  let b_sec := mkONB u hu_orth hcard_ι
  have hM_eig : ∀ q : ι, M.mulVec (b_sec q).ofLp = (b * (q.1.val : ℝ) + β * evp q.1 q.2) • (b_sec q).ofLp :=
    fun ⟨p, k⟩ => by
      simp only [b_sec, mkONB_apply, u, M]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      have hN : N_op.mulVec (bp p k).1.ofLp = (p.val : ℝ) • (bp p k).1.ofLp := by
        ext η; simp only [N_op, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hc : downCount S η = p.val
        · rw [hc]
        · rw [(bp p k).2 η hc, mul_zero, mul_zero]
      have hH : (graphHB S E_S).mulVec (bp p k).1.ofLp = evp p k • (bp p k).1.ofLp :=
        congr_arg WithLp.ofLp (congr_arg Subtype.val ((restrictMat_isSymmetric (graphHB_isHermitian S E_S)
          (secSub S p.val) (fun _ => graphHB_preserves_secSub S E_S p.val)).apply_eigenvectorBasis rfl k))
      rw [hN, hH, smul_smul, smul_smul, ← add_smul]
  have hlhs : ∑ p ∈ Finset.range (S.card + 1), Real.exp (-b * (p : ℝ)) *
        subTrace (graphHB S E_S) (graphHB_isHermitian S E_S) (secSub S p)
          (fun _ => graphHB_preserves_secSub S E_S p) β =
      ∑ q : ι, Real.exp (-(b * (q.1.val : ℝ) + β * evp q.1 q.2)) := by
    rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [subTrace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← Real.exp_add]; congr 1; ring
  rw [hlhs]
  refine exp_sum_quad_jensen hM_herm.eigenvectorBasis b_sec hM_herm.eigenvalues
    (fun q => b * (q.1.val : ℝ) + β * evp q.1 q.2) fun q => ?_
  let eb := hM_herm.eigenvectorBasis
  have h1 : dotProduct (b_sec q).ofLp (M.mulVec (b_sec q).ofLp) = b * (q.1.val : ℝ) + β * evp q.1 q.2 := by
    rw [hM_eig q, dotProduct_smul, smul_eq_mul, dotProduct_eq_inner_real (b_sec q) (b_sec q),
        real_inner_self_eq_norm_sq, b_sec.orthonormal.1 q, one_pow, mul_one]
  rw [← h1]
  have hsum_v : (b_sec q).ofLp = ∑ i, inner ℝ (eb i) (b_sec q) • (eb i).ofLp := by
    ext η; simpa using congr_fun (congr_arg WithLp.ofLp (eb.sum_repr' (b_sec q)).symm) η
  conv_rhs => rw [hsum_v]
  rw [Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hM_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
        dotProduct_eq_inner_real (eb i) (eb i), real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow, mul_one]; ring
  · intro j _ hji
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hM_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
        dotProduct_eq_inner_real (eb i) (eb j), orthonormal_iff_ite.mp eb.orthonormal i j,
        ite_eq_right hji.symm]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Reverse direction: `Tr exp(-(b N_↓ + β H)) ≤ ∑_{p ≤ |S|} e^{-b p} subTrace (secSub S p) β`. -/
private lemma exp_eig_le_tilted_sec {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (E_S : Finset (S × S)) (b β : ℝ)
    (hM_herm : (b • Matrix.diagonal (fun η : S → Bool => (downCount S η : ℝ)) + β • graphHB S E_S).IsHermitian) :
    ∑ i : S → Bool, Real.exp (-hM_herm.eigenvalues i) ≤
      ∑ p ∈ Finset.range (S.card + 1), Real.exp (-b * (p : ℝ)) *
        subTrace (graphHB S E_S) (graphHB_isHermitian S E_S) (secSub S p)
          (fun _ => graphHB_preserves_secSub S E_S p) β := by
  let N_op : Matrix (S → Bool) (S → Bool) ℝ := Matrix.diagonal fun η => (downCount S η : ℝ)
  let M : Matrix (S → Bool) (S → Bool) ℝ := b • N_op + β • graphHB S E_S
  let bp : ∀ p : Fin (S.card + 1), OrthonormalBasis (Fin (Module.finrank ℝ (secSub S p.val))) ℝ (secSub S p.val) :=
    fun p => (restrictMat_isSymmetric (graphHB_isHermitian S E_S) (secSub S p.val)
      (fun _ => graphHB_preserves_secSub S E_S p.val)).eigenvectorBasis rfl
  let evp : ∀ p : Fin (S.card + 1), Fin (Module.finrank ℝ (secSub S p.val)) → ℝ :=
    fun p => (restrictMat_isSymmetric (graphHB_isHermitian S E_S) (secSub S p.val)
      (fun _ => graphHB_preserves_secSub S E_S p.val)).eigenvalues rfl
  let ι := Σ p : Fin (S.card + 1), Fin (Module.finrank ℝ (secSub S p.val))
  let u : ι → EuclideanSpace ℝ (S → Bool) := fun q => (bp q.1 q.2).1
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩
    by_cases hp : p₁ = p₂
    · subst hp; simp only [u]
      by_cases hk : k₁ = k₂
      · subst hk; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq,
          show ‖((bp p₁ k₁).1 : EuclideanSpace ℝ (S → Bool))‖ = ‖bp p₁ k₁‖ from rfl,
          (bp p₁).orthonormal.1 k₁, one_pow]
      · have hne : (⟨p₁, k₁⟩ : ι) ≠ ⟨p₁, k₂⟩ := fun h => hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [ite_eq_right hne]
        exact (orthonormal_iff_ite.mp (bp p₁).orthonormal k₁ k₂).trans (ite_eq_right hk)
    · rw [ite_eq_right fun h => hp (congr_arg Sigma.fst h), EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      exact Finset.sum_eq_zero fun η _ => by
        by_cases hc : downCount S η = p₁.val
        · rw [(bp p₂ k₂).2 η (fun h => hp (Fin.ext (hc.symm.trans h))), zero_mul]
        · rw [(bp p₁ k₁).2 η hc, mul_zero]
  have hcard_ι : Fintype.card ι = Module.finrank ℝ (EuclideanSpace ℝ (S → Bool)) := by
    rw [Fintype.card_sigma, finrank_euclideanSpace]
    simp_rw [card_secSub_eq_choose S, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun p => S.card.choose p), Nat.sum_range_choose,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  let b_sec := mkONB u hu_orth hcard_ι
  have hM_eig : ∀ q : ι, M.mulVec (b_sec q).ofLp = (b * (q.1.val : ℝ) + β * evp q.1 q.2) • (b_sec q).ofLp :=
    fun ⟨p, k⟩ => by
      simp only [b_sec, mkONB_apply, u, M]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      have hN : N_op.mulVec (bp p k).1.ofLp = (p.val : ℝ) • (bp p k).1.ofLp := by
        ext η; simp only [N_op, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hc : downCount S η = p.val
        · rw [hc]
        · rw [(bp p k).2 η hc, mul_zero, mul_zero]
      have hH : (graphHB S E_S).mulVec (bp p k).1.ofLp = evp p k • (bp p k).1.ofLp :=
        congr_arg WithLp.ofLp (congr_arg Subtype.val ((restrictMat_isSymmetric (graphHB_isHermitian S E_S)
          (secSub S p.val) (fun _ => graphHB_preserves_secSub S E_S p.val)).apply_eigenvectorBasis rfl k))
      rw [hN, hH, smul_smul, smul_smul, ← add_smul]
  have hrhs : ∑ p ∈ Finset.range (S.card + 1), Real.exp (-b * (p : ℝ)) *
        subTrace (graphHB S E_S) (graphHB_isHermitian S E_S) (secSub S p)
          (fun _ => graphHB_preserves_secSub S E_S p) β =
      ∑ q : ι, Real.exp (-(b * (q.1.val : ℝ) + β * evp q.1 q.2)) := by
    rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [subTrace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← Real.exp_add]; congr 1; ring
  rw [hrhs]
  refine exp_sum_quad_jensen b_sec hM_herm.eigenvectorBasis
    (fun q => b * (q.1.val : ℝ) + β * evp q.1 q.2) hM_herm.eigenvalues fun i => ?_
  let vi := hM_herm.eigenvectorBasis i
  have h1 : dotProduct vi.ofLp (M.mulVec vi.ofLp) = hM_herm.eigenvalues i := by
    rw [hM_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
        dotProduct_eq_inner_real vi vi, real_inner_self_eq_norm_sq,
        hM_herm.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  rw [← h1]
  have hsum_v : vi.ofLp = ∑ q : ι, inner ℝ (b_sec q) vi • (b_sec q).ofLp := by
    ext η; simpa using congr_fun (congr_arg WithLp.ofLp (b_sec.sum_repr' vi).symm) η
  conv_rhs => rw [hsum_v]
  rw [Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single q₁]
  · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hM_eig q₁, dotProduct_smul, smul_eq_mul, dotProduct_eq_inner_real (b_sec q₁) (b_sec q₁),
        real_inner_self_eq_norm_sq, b_sec.orthonormal.1 q₁, one_pow, mul_one]; ring
  · intro q₂ _ hne
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hM_eig q₂, dotProduct_smul, smul_eq_mul, dotProduct_eq_inner_real (b_sec q₁) (b_sec q₂),
        orthonormal_iff_ite.mp b_sec.orthonormal q₁ q₂, ite_eq_right hne.symm]; ring
  · intro h; exact absurd (Finset.mem_univ q₁) h

/-- For `b > 0`, the global tilted trace over `univX l` factorizes over the equal-box partition `eqBox l m`
with NO blk-tree overhead (`H_l ≥ H_loc`, `N_↓ = ∑ N_{↓, idx}`)! -/
private lemma global_tilted_trace_le_prod_boxes {l m : ℕ} (hm_pos : 0 < m)
    {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) :
    let E_box : (B : Finset (ferroX l)) → Finset (B × B) := fun B =>
      (Finset.univ.filter fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B).attach.image
        fun ⟨e, he⟩ => (⟨e.1, (Finset.mem_filter.mp he).2.1⟩, ⟨ferroTip e, (Finset.mem_filter.mp he).2.2⟩)
    ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p ≤
      ∏ idx : Fin 3 → Fin m,
        ((1 / (1 - Real.exp (-b))) *
          ∑ q ∈ Finset.range ((eqBox l m idx).card / 2 + 1),
            Real.exp (-b * (q : ℝ)) *
              subTrace (graphHB (eqBox l m idx) (E_box (eqBox l m idx)))
                (graphHB_isHermitian _ _) (hwSub _ q) (fun _ => graphHB_preserves_hwSub _ _ q) β) := by
  intro E_box
  let U := univX l
  let B := fun idx : Fin 3 → Fin m => eqBox l m idx
  let N_op : ∀ (S : Finset (ferroX l)), Matrix (S → Bool) (S → Bool) ℝ := fun S =>
    Matrix.diagonal fun η => (downCount S η : ℝ)
  let M_all : Matrix (U → Bool) (U → Bool) ℝ := b • N_op U + β • graphHB U (univEdges l)
  have hM_herm : M_all.IsHermitian :=
    Matrix.IsHermitian.add (isHermitian_smul_real (Matrix.isHermitian_diagonal _) b)
      (isHermitian_smul_real (graphHB_isHermitian U (univEdges l)) β)
  -- Step 1: `∑_{p ≤ V/2} e^{-b p} W_l(β, p) ≤ ∑_{p ≤ V} e^{-b p} subTrace (secSub U p) β ≤ ∑_i e^{-λ_i(M_all)}`
  have hW_le_tr : ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p ≤
      ∑ i : U → Bool, Real.exp (-hM_herm.eigenvalues i) := by
    have hV_eq : U.card = ferroV l := by simp [U, univX, ferroV]
    have hsub_le : ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p ≤
        ∑ p ∈ Finset.range (U.card + 1), Real.exp (-b * (p : ℝ)) *
          subTrace (graphHB U (univEdges l)) (graphHB_isHermitian U (univEdges l))
            (secSub U p) (fun _ => graphHB_preserves_secSub U (univEdges l) p) β := by
      have h1 : ∀ p ∈ Finset.range (ferroV l / 2 + 1),
          ferroW l β p ≤ subTrace (graphHB U (univEdges l)) (graphHB_isHermitian U (univEdges l))
            (secSub U p) (fun _ => graphHB_preserves_secSub U (univEdges l) p) β := fun p hp => by
        have hp' : p ≤ ferroV l / 2 := by have := Finset.mem_range.mp hp; omega
        have hpU : p ≤ U.card / 2 := by rw [hV_eq]; exact hp'
        rw [ferroW_eq_subTrace_hwSub l β hp',
            subTrace_secSub_eq_sum_hwSub U (univEdges l) (by omega) β]
        exact Finset.single_le_sum
          (fun k _ => subTrace_nonneg (graphHB U (univEdges l)) (graphHB_isHermitian U (univEdges l))
            (hwSub U k) (fun _ => graphHB_preserves_hwSub U (univEdges l) k) β)
          (Finset.mem_range.mpr (by omega))
      calc _ ≤ ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) *
              subTrace (graphHB U (univEdges l)) (graphHB_isHermitian U (univEdges l))
                (secSub U p) (fun _ => graphHB_preserves_secSub U (univEdges l) p) β :=
              Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h1 p hp) (Real.exp_pos _).le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by rw [hV_eq]; omega))
              fun k _ _ => mul_nonneg (Real.exp_pos _).le
                (subTrace_nonneg (graphHB U (univEdges l)) (graphHB_isHermitian U (univEdges l))
                  (secSub U k) (fun _ => graphHB_preserves_secSub U (univEdges l) k) β)
    exact hsub_le.trans (tilted_sec_le_exp_eig U (univEdges l) b β hM_herm)
  -- Step 2: Tensor product eigenbasis of `M_loc = ∑ idx, (b * N_{↓, idx} + β * H_{idx})`!
  let M_box : ∀ idx : Fin 3 → Fin m, Matrix (B idx → Bool) (B idx → Bool) ℝ := fun idx =>
    b • N_op (B idx) + β • graphHB (B idx) (E_box (B idx))
  have hMb_herm : ∀ idx, (M_box idx).IsHermitian := fun idx =>
    Matrix.IsHermitian.add (isHermitian_smul_real (Matrix.isHermitian_diagonal _) b)
      (isHermitian_smul_real (graphHB_isHermitian _ _) β)
  let eU : (U → Bool) ≃ ((idx : Fin 3 → Fin m) → (B idx → Bool)) :=
    { toFun := fun η idx x => η ⟨x.1, Finset.mem_univ _⟩
      invFun := fun f x =>
        let j := Classical.choose (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))
        f j ⟨x.1, (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))).2⟩
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun idx => funext fun x => by
        dsimp only
        set j' := Classical.choose (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))
        have hx' := (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ x.1))).2
        have heq : j' = idx := by by_contra hne; exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne) hx' x.2
        have hc : ∀ {j₁ j₂ : Fin 3 → Fin m}, j₁ = j₂ → ∀ (h1 : x.1 ∈ B j₁) (h2 : x.1 ∈ B j₂),
            f j₁ ⟨x.1, h1⟩ = f j₂ ⟨x.1, h2⟩ := by rintro _ _ rfl _ _; rfl
        exact hc heq hx' x.2 }
  let κ := (idx : Fin 3 → Fin m) → (B idx → Bool)
  let b_prod : OrthonormalBasis κ ℝ (EuclideanSpace ℝ (U → Bool)) := mkONB
    (fun ξ => WithLp.toLp 2 fun η => ∏ idx : Fin 3 → Fin m, ((hMb_herm idx).eigenvectorBasis (ξ idx)).ofLp (eU η idx))
    (by
      rw [orthonormal_iff_ite]; intro ξ₁ ξ₂
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      rw [Fintype.sum_equiv eU _ (fun f => ∏ idx, ((hMb_herm idx).eigenvectorBasis (ξ₁ idx)).ofLp (f idx) *
          ((hMb_herm idx).eigenvectorBasis (ξ₂ idx)).ofLp (f idx)) fun η => by
        rw [mul_comm, ← Finset.prod_mul_distrib]]
      rw [← Fintype.prod_sum fun idx θ => ((hMb_herm idx).eigenvectorBasis (ξ₁ idx)).ofLp θ *
          ((hMb_herm idx).eigenvectorBasis (ξ₂ idx)).ofLp θ]
      have hfac : ∀ idx, ∑ θ : B idx → Bool, ((hMb_herm idx).eigenvectorBasis (ξ₁ idx)).ofLp θ *
          ((hMb_herm idx).eigenvectorBasis (ξ₂ idx)).ofLp θ = if ξ₁ idx = ξ₂ idx then 1 else 0 := fun idx => by
        rw [show (∑ θ, _ * _) = dotProduct _ _ from rfl, dotProduct_eq_inner_real]
        exact orthonormal_iff_ite.mp (hMb_herm idx).eigenvectorBasis.orthonormal (ξ₁ idx) (ξ₂ idx)
      simp_rw [hfac]
      by_cases h : ξ₁ = ξ₂
      · subst h; simp
      · rw [ite_eq_right h]
        have hex : ∃ idx, ξ₁ idx ≠ ξ₂ idx := by by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨idx, hidx⟩
        exact Finset.prod_eq_zero (Finset.mem_univ idx) (ite_eq_right hidx))
    (by
      rw [finrank_euclideanSpace]
      exact (Fintype.card_congr eU.symm).trans rfl)
  let lam_prod : κ → ℝ := fun ξ => ∑ idx : Fin 3 → Fin m, (hMb_herm idx).eigenvalues (ξ idx)
  have hprod_le_M : ∀ v : EuclideanSpace ℝ (U → Bool),
      ∑ ξ : κ, lam_prod ξ * (inner ℝ (b_prod ξ) v) ^ 2 ≤ dotProduct v.ofLp (M_all.mulVec v.ofLp) := by
    intro v
    have hloc_quad : ∑ ξ : κ, lam_prod ξ * (inner ℝ (b_prod ξ) v) ^ 2 =
        b * (∑ η : U → Bool, (downCount U η : ℝ) * (v.ofLp η) ^ 2) +
        β * ∑ idx : Fin 3 → Fin m, ∑ e ∈ E_box (B idx),
          dotProduct v.ofLp ((edgeHB U ⟨e.1.1, Finset.mem_univ _⟩ ⟨e.2.1, Finset.mem_univ _⟩).mulVec v.ofLp) := by
      have hterm_idx : ∀ idx : Fin 3 → Fin m,
          ∑ ξ : κ, (hMb_herm idx).eigenvalues (ξ idx) * (inner ℝ (b_prod ξ) v) ^ 2 =
          b * (∑ η : U → Bool, (downCount (B idx) (eU η idx) : ℝ) * (v.ofLp η) ^ 2) +
          β * ∑ e ∈ E_box (B idx),
            dotProduct v.ofLp ((edgeHB U ⟨e.1.1, Finset.mem_univ _⟩ ⟨e.2.1, Finset.mem_univ _⟩).mulVec v.ofLp) := fun idx => by
        let κ_r := ∀ j : {j : Fin 3 → Fin m // j ≠ idx}, B j.1 → Bool
        let join : (B idx → Bool) → κ_r → ((j : Fin 3 → Fin m) → (B j → Bool)) :=
          fun θ f j => if h : j = idx then h ▸ θ else f ⟨j, h⟩
        have hjoin_self : ∀ θ f, join θ f idx = θ := fun θ f => by simp [join]
        have hjoin_ne : ∀ θ f (j : Fin 3 → Fin m) (h : j ≠ idx), join θ f j = f ⟨j, h⟩ := fun θ f j h => by simp [join, h]
        let eκ : κ ≃ (B idx → Bool) × κ_r :=
          { toFun := fun ξ => (ξ idx, fun j => ξ j.1)
            invFun := fun p => join p.1 p.2
            left_inv := fun ξ => funext fun j => by
              dsimp only [join]; split_ifs with h
              · subst h; rfl
              · rfl
            right_inv := fun ⟨θ, f⟩ => Prod.ext (hjoin_self θ f) (funext fun j => hjoin_ne θ f j.1 j.2) }
        let b_r : OrthonormalBasis κ_r ℝ (EuclideanSpace ℝ κ_r) := mkONB
          (fun ξr => WithLp.toLp 2 fun fr => ∏ j : {j : Fin 3 → Fin m // j ≠ idx},
            ((hMb_herm j.1).eigenvectorBasis (ξr j)).ofLp (fr j))
          (by
            rw [orthonormal_iff_ite]; intro ξ₁ ξ₂
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
            rw [Finset.sum_congr rfl fun fr _ => by
              rw [mul_comm, ← Finset.prod_mul_distrib]]
            rw [← Fintype.prod_sum fun (j : {j : Fin 3 → Fin m // j ≠ idx}) θ =>
              ((hMb_herm j.1).eigenvectorBasis (ξ₁ j)).ofLp θ * ((hMb_herm j.1).eigenvectorBasis (ξ₂ j)).ofLp θ]
            have hfac : ∀ j : {j : Fin 3 → Fin m // j ≠ idx},
                ∑ θ : B j.1 → Bool, ((hMb_herm j.1).eigenvectorBasis (ξ₁ j)).ofLp θ *
                  ((hMb_herm j.1).eigenvectorBasis (ξ₂ j)).ofLp θ = if ξ₁ j = ξ₂ j then 1 else 0 := fun j => by
              rw [show (∑ θ, _ * _) = dotProduct _ _ from rfl, dotProduct_eq_inner_real]
              exact orthonormal_iff_ite.mp (hMb_herm j.1).eigenvectorBasis.orthonormal (ξ₁ j) (ξ₂ j)
            simp_rw [hfac]
            by_cases h : ξ₁ = ξ₂
            · subst h; simp
            · rw [ite_eq_right h]
              have hex : ∃ j, ξ₁ j ≠ ξ₂ j := by by_contra hall; push Not at hall; exact h (funext hall)
              rcases hex with ⟨j, hj⟩
              exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))
          (by rw [finrank_euclideanSpace])
        let w : κ_r → (B idx → Bool) → ℝ := fun ξr θ =>
          ∑ fr : κ_r, v.ofLp (eU.symm (join θ fr)) * (b_r ξr).ofLp fr
        have hinner_split : ∀ (θq : B idx → Bool) (ξr : κ_r),
            inner ℝ (b_prod (join θq ξr)) v =
            inner ℝ ((hMb_herm idx).eigenvectorBasis θq) (WithLp.toLp 2 (w ξr)) := fun θq ξr => by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct, b_prod, mkONB_apply, w]
          rw [Fintype.sum_equiv eU _ (fun f => (∏ j, ((hMb_herm j).eigenvectorBasis (join θq ξr j)).ofLp (f j)) *
            v.ofLp (eU.symm f)) fun η => by rw [Equiv.symm_apply_apply, mul_comm]]
          rw [Fintype.sum_equiv eκ _ (fun p => (∏ j, ((hMb_herm j).eigenvectorBasis (join θq ξr j)).ofLp (join p.1 p.2 j)) *
            v.ofLp (eU.symm (join p.1 p.2))) fun f => by
              have hf : join (f idx) (fun j => f j.1) = f := eκ.left_inv f
              simp only [eκ, Equiv.coe_fn_mk, hf]]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun fr _ => ?_
          have hprod_s : ∏ j : Fin 3 → Fin m, ((hMb_herm j).eigenvectorBasis (join θq ξr j)).ofLp (join θ fr j) =
              ((hMb_herm idx).eigenvectorBasis θq).ofLp θ * (b_r ξr).ofLp fr := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), hjoin_self, hjoin_self]
            have hbr_eq : (b_r ξr).ofLp fr =
                ∏ j : {j : Fin 3 → Fin m // j ≠ idx}, ((hMb_herm j.1).eigenvectorBasis (ξr j)).ofLp (fr j) := by
              simp [b_r, mkONB_apply]
            rw [hbr_eq]
            congr 1
            refine Finset.prod_bij (fun (j : Fin 3 → Fin m) hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin 3 → Fin m // j ≠ idx}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congr_arg Subtype.val h)
              (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
              (fun j hj => by
                have hj' := (Finset.mem_erase.mp hj).1
                have h1 : join θq ξr j = ξr ⟨j, hj'⟩ := hjoin_ne θq ξr j hj'
                have h2 : join θ fr j = fr ⟨j, hj'⟩ := hjoin_ne θ fr j hj'
                simp only [h1, h2])
          rw [hprod_s]; ring
        have hdiag_quad : ∀ ξr : κ_r,
            ∑ θq : B idx → Bool, (hMb_herm idx).eigenvalues θq *
              (inner ℝ ((hMb_herm idx).eigenvectorBasis θq) (WithLp.toLp 2 (w ξr))) ^ 2 =
            dotProduct (w ξr) ((M_box idx).mulVec (w ξr)) := fun ξr => by
          let eb := (hMb_herm idx).eigenvectorBasis
          have hexp : WithLp.toLp 2 (w ξr) = ∑ θq, inner ℝ (eb θq) (WithLp.toLp 2 (w ξr)) • eb θq :=
            (eb.sum_repr' _).symm
          have hof : w ξr = ∑ θq, inner ℝ (eb θq) (WithLp.toLp 2 (w ξr)) • (eb θq).ofLp := by
            have := congr_arg WithLp.ofLp hexp; ext θ; simpa using congr_fun this θ
          symm; conv_lhs => rw [hof]
          rw [Matrix.mulVec_sum, sum_dotProduct]
          refine Finset.sum_congr rfl fun θq _ => ?_
          rw [dotProduct_sum, Finset.sum_eq_single θq]
          · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
                (hMb_herm idx).mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
                dotProduct_eq_inner_real (eb θq) (eb θq), real_inner_self_eq_norm_sq, eb.orthonormal.1 θq, one_pow, mul_one]; ring
          · intro θ₂ _ hne
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
                (hMb_herm idx).mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
                dotProduct_eq_inner_real (eb θq) (eb θ₂), orthonormal_iff_ite.mp eb.orthonormal θq θ₂,
                ite_eq_right hne.symm]; ring
          · intro h; exact absurd (Finset.mem_univ θq) h
        calc ∑ ξ : κ, (hMb_herm idx).eigenvalues (ξ idx) * (inner ℝ (b_prod ξ) v) ^ 2
            = ∑ ξr : κ_r, ∑ θq : B idx → Bool, (hMb_herm idx).eigenvalues θq *
                (inner ℝ (b_prod (join θq ξr)) v) ^ 2 := by
              rw [Fintype.sum_equiv eκ _ (fun p => (hMb_herm idx).eigenvalues p.1 *
                (inner ℝ (b_prod (join p.1 p.2)) v) ^ 2) fun ξ => by
                  have hξ : join (ξ idx) (fun j => ξ j.1) = ξ := eκ.left_inv ξ
                  simp only [eκ, Equiv.coe_fn_mk, hξ]]
              rw [Fintype.sum_prod_type, Finset.sum_comm]
          _ = ∑ ξr : κ_r, dotProduct (w ξr) ((M_box idx).mulVec (w ξr)) :=
              Finset.sum_congr rfl fun ξr _ => by simp_rw [hinner_split _ ξr]; exact hdiag_quad ξr
          _ = b * (∑ ξr : κ_r, ∑ θ : B idx → Bool, (downCount (B idx) θ : ℝ) * (w ξr θ) ^ 2) +
              β * (∑ e ∈ E_box (B idx), (1 / 4 : ℝ) *
                ∑ θ : B idx → Bool, ∑ ξr : κ_r, (w ξr θ - w ξr (θ ∘ Equiv.swap e.1 e.2)) ^ 2) := by
              have hexp_w : ∀ ξr : κ_r, dotProduct (w ξr) ((M_box idx).mulVec (w ξr)) =
                  b * (∑ θ : B idx → Bool, (downCount (B idx) θ : ℝ) * (w ξr θ) ^ 2) +
                  β * ∑ e ∈ E_box (B idx), (1 / 4 : ℝ) *
                    ∑ θ : B idx → Bool, (w ξr θ - w ξr (θ ∘ Equiv.swap e.1 e.2)) ^ 2 := fun ξr => by
                dsimp only [M_box, N_op, graphHB]
                rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
                    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
                    Matrix.sum_mulVec, dotProduct_sum]
                refine congrArg₂ (· + ·) (congrArg (b * ·) ?_) (congrArg (β * ·) ?_)
                · simp only [dotProduct, Matrix.mulVec_diagonal]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                · exact Finset.sum_congr rfl fun e _ => edgeHB_quad_eq (B idx) e.1 e.2 (w ξr)
              rw [Finset.sum_congr rfl fun ξr _ => hexp_w ξr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              refine congrArg (fun x => b * _ + β * x) ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← Finset.mul_sum]
              exact congrArg ((1 / 4 : ℝ) * ·) Finset.sum_comm
          _ = b * (∑ η : U → Bool, (downCount (B idx) (eU η idx) : ℝ) * (v.ofLp η) ^ 2) +
              β * ∑ e ∈ E_box (B idx),
                dotProduct v.ofLp ((edgeHB U ⟨e.1.1, Finset.mem_univ _⟩ ⟨e.2.1, Finset.mem_univ _⟩).mulVec v.ofLp) := by
              have hparse : ∀ g : κ_r → ℝ,
                  ∑ ξr : κ_r, (∑ fr : κ_r, g fr * (b_r ξr).ofLp fr) ^ 2 = ∑ fr : κ_r, g fr ^ 2 := fun g => by
                calc ∑ ξr : κ_r, (∑ fr : κ_r, g fr * (b_r ξr).ofLp fr) ^ 2
                    = ∑ ξr : κ_r, ‖inner ℝ (b_r ξr) (WithLp.toLp 2 g)‖ ^ 2 :=
                      Finset.sum_congr rfl fun ξr _ => by
                        rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct]
                        simp only [star_trivial, dotProduct]
                  _ = ‖WithLp.toLp 2 g‖ ^ 2 := b_r.sum_sq_norm_inner_right (WithLp.toLp 2 g)
                  _ = ∑ fr : κ_r, g fr ^ 2 := by
                      rw [EuclideanSpace.norm_sq_eq]
                      exact Finset.sum_congr rfl fun fr _ => by rw [Real.norm_eq_abs, sq_abs]
              refine congrArg₂ (· + ·) (congrArg (b * ·) ?_) (congrArg (β * ·) ?_)
              · rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum]
                have h1 : ∀ θ : B idx → Bool, ∑ ξr : κ_r, (w ξr θ) ^ 2 =
                    ∑ fr : κ_r, (v.ofLp (eU.symm (join θ fr))) ^ 2 := fun θ => hparse _
                simp_rw [h1, Finset.mul_sum]
                rw [Fintype.sum_equiv eU _ (fun f => (downCount (B idx) (f idx) : ℝ) * (v.ofLp (eU.symm f)) ^ 2)
                  fun η => by simp]
                rw [Fintype.sum_equiv eκ _ (fun p => (downCount (B idx) p.1 : ℝ) * (v.ofLp (eU.symm (join p.1 p.2))) ^ 2)
                  fun f => by
                    have hf : join (f idx) (fun j => f j.1) = f := eκ.left_inv f
                    simp only [eκ, Equiv.coe_fn_mk, hf]]
                rw [Fintype.sum_prod_type]
              · refine Finset.sum_congr rfl fun e _ => ?_
                rw [edgeHB_quad_eq]; refine congrArg ((1 / 4 : ℝ) * ·) ?_
                have hdiff : ∀ θ : B idx → Bool,
                    ∑ ξr : κ_r, (w ξr θ - w ξr (θ ∘ Equiv.swap e.1 e.2)) ^ 2 =
                    ∑ fr : κ_r, (v.ofLp (eU.symm (join θ fr)) - v.ofLp (eU.symm (join (θ ∘ Equiv.swap e.1 e.2) fr))) ^ 2 :=
                  fun θ => by
                    have heq : ∀ ξr, w ξr θ - w ξr (θ ∘ Equiv.swap e.1 e.2) =
                        ∑ fr : κ_r, (v.ofLp (eU.symm (join θ fr)) - v.ofLp (eU.symm (join (θ ∘ Equiv.swap e.1 e.2) fr))) *
                          (b_r ξr).ofLp fr := fun ξr => by
                      dsimp only [w]; rw [← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl fun _ _ => by ring
                    simp_rw [heq]; exact hparse _
                simp_rw [hdiff]
                symm
                rw [Fintype.sum_equiv eU _ (fun f => (v.ofLp (eU.symm f) -
                    v.ofLp (eU.symm (Function.update f idx (f idx ∘ Equiv.swap e.1 e.2)))) ^ 2) fun η => by
                  have hsw : eU (η ∘ Equiv.swap ⟨e.1.1, Finset.mem_univ _⟩ ⟨e.2.1, Finset.mem_univ _⟩) =
                      Function.update (eU η) idx (eU η idx ∘ Equiv.swap e.1 e.2) := by
                    funext j; by_cases hj : j = idx
                    · subst hj; funext x; rw [Function.update_self]
                      dsimp only [eU, Equiv.coe_fn_mk, Function.comp]
                      by_cases h1 : x = e.1
                      · subst h1; simp only [Equiv.swap_apply_left]
                      · by_cases h2 : x = e.2
                        · subst h2; simp only [Equiv.swap_apply_right]
                        · have h1' : (⟨x.1, Finset.mem_univ _⟩ : U) ≠ ⟨e.1.1, Finset.mem_univ _⟩ :=
                            fun h => h1 (Subtype.ext (congrArg (Subtype.val : U → ferroX l) h))
                          have h2' : (⟨x.1, Finset.mem_univ _⟩ : U) ≠ ⟨e.2.1, Finset.mem_univ _⟩ :=
                            fun h => h2 (Subtype.ext (congrArg (Subtype.val : U → ferroX l) h))
                          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
                    · funext x; rw [Function.update_of_ne hj]; dsimp only [eU, Equiv.coe_fn_mk, Function.comp]
                      rw [Equiv.swap_apply_of_ne_of_ne]
                      · intro h; exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hj) x.2 (by
                          have : x.1 = e.1.1 := congr_arg Subtype.val h; rw [this]; exact e.1.2)
                      · intro h; exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hj) x.2 (by
                          have : x.1 = e.2.1 := congr_arg Subtype.val h; rw [this]; exact e.2.2)
                  simp only [Equiv.symm_apply_apply, ← hsw]]
                rw [Fintype.sum_equiv eκ _ (fun p => (v.ofLp (eU.symm (join p.1 p.2)) -
                    v.ofLp (eU.symm (join (p.1 ∘ Equiv.swap e.1 e.2) p.2))) ^ 2) fun f => by
                  have hupd : Function.update f idx (f idx ∘ Equiv.swap e.1 e.2) =
                      join (f idx ∘ Equiv.swap e.1 e.2) (fun j => f j.1) := by
                    funext j; dsimp only [join]; by_cases hj : j = idx
                    · subst hj; simp
                    · simp [hj]
                  have hf : join (f idx) (fun j => f j.1) = f := eκ.left_inv f
                  simp only [eκ, Equiv.coe_fn_mk, hupd, hf]]
                rw [Fintype.sum_prod_type]
      calc ∑ ξ : κ, lam_prod ξ * (inner ℝ (b_prod ξ) v) ^ 2
          = ∑ idx : Fin 3 → Fin m, ∑ ξ : κ, (hMb_herm idx).eigenvalues (ξ idx) * (inner ℝ (b_prod ξ) v) ^ 2 := by
            simp_rw [lam_prod, Finset.sum_mul]; exact Finset.sum_comm
        _ = b * (∑ η : U → Bool, (∑ idx : Fin 3 → Fin m, (downCount (B idx) (eU η idx) : ℝ)) * (v.ofLp η) ^ 2) +
            β * ∑ idx : Fin 3 → Fin m, ∑ e ∈ E_box (B idx),
              dotProduct v.ofLp ((edgeHB U ⟨e.1.1, Finset.mem_univ _⟩ ⟨e.2.1, Finset.mem_univ _⟩).mulVec v.ofLp) := by
            simp_rw [hterm_idx, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        _ = _ := by
            congr 2; refine Finset.sum_congr rfl fun η _ => ?_
            congr 1; norm_cast
            have hdj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 → Fin m)) : Set (Fin 3 → Fin m))
                (fun idx => (Finset.univ.filter fun x : B idx => eU η idx x = false).image Subtype.val) := by
              intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
              rcases Finset.mem_image.mp h1 with ⟨y₁, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨y₂, _, heq⟩
              exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne) y₁.2 (heq ▸ y₂.2)
            have hun : ((Finset.univ : Finset (Fin 3 → Fin m)).biUnion
                (fun idx => (Finset.univ.filter fun x : B idx => eU η idx x = false).image Subtype.val)) =
                (Finset.univ.filter fun x : U => η x = false).image Subtype.val := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, eU, Equiv.coe_fn_mk]
              constructor
              · rintro ⟨idx, y, hy, rfl⟩; exact ⟨⟨y.1, Finset.mem_univ _⟩, hy, rfl⟩
              · rintro ⟨y, hy, rfl⟩
                have : y.1 ∈ (Finset.univ : Finset (Fin 3 → Fin m)).biUnion (eqBox l m) := by
                  rw [eqBox_cover l m hm_pos]; exact Finset.mem_univ _
                rcases Finset.mem_biUnion.mp this with ⟨idx, _, hidx⟩
                exact ⟨idx, ⟨y.1, hidx⟩, hy, rfl⟩
            have hcard_l : ∑ idx : Fin 3 → Fin m, downCount (B idx) (eU η idx) =
                ((Finset.univ : Finset (Fin 3 → Fin m)).biUnion
                  (fun idx => (Finset.univ.filter fun x : B idx => eU η idx x = false).image Subtype.val)).card := by
              rw [Finset.card_biUnion hdj]
              exact Finset.sum_congr rfl fun idx _ =>
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            rw [hcard_l, hun, Finset.card_image_of_injective _ Subtype.val_injective]; rfl
    have hM_quad : dotProduct v.ofLp (M_all.mulVec v.ofLp) =
        b * (∑ η : U → Bool, (downCount U η : ℝ) * (v.ofLp η) ^ 2) +
        β * ∑ e : ferroE l, dotProduct v.ofLp ((edgeHB U ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩).mulVec v.ofLp) := by
      dsimp only [M_all, N_op, graphHB]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Matrix.sum_mulVec, dotProduct_sum]
      refine congrArg₂ (· + ·) (congrArg (b * ·) (by simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring)) (congrArg (β * ·) ?_)
      dsimp only [univEdges]
      rw [Finset.sum_image (fun e₁ _ e₂ _ h =>
        ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h)))]
    rw [hloc_quad, hM_quad]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ.le)
    have hdisj_e : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 → Fin m)) : Set (Fin 3 → Fin m))
        (fun idx => Finset.univ.filter fun e : ferroE l => e.1 ∈ B idx ∧ ferroTip e ∈ B idx) := by
      intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
      exact Finset.disjoint_left.mp (eqBox_disjoint hm_pos hne) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    let g_e : ferroE l → ℝ := fun e =>
      dotProduct v.ofLp ((edgeHB U ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩).mulVec v.ofLp)
    calc ∑ idx : Fin 3 → Fin m, ∑ e ∈ E_box (B idx),
            dotProduct v.ofLp ((edgeHB U ⟨e.1.1, Finset.mem_univ _⟩ ⟨e.2.1, Finset.mem_univ _⟩).mulVec v.ofLp)
        = ∑ idx : Fin 3 → Fin m, ∑ e ∈ Finset.univ.filter (fun e : ferroE l => e.1 ∈ B idx ∧ ferroTip e ∈ B idx), g_e e :=
          Finset.sum_congr rfl fun idx _ => by
            dsimp only [E_box]
            rw [Finset.sum_image (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h =>
              Subtype.ext (ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h))))]
            exact Finset.sum_attach (Finset.univ.filter fun e : ferroE l => e.1 ∈ B idx ∧ ferroTip e ∈ B idx) g_e
      _ = ∑ e ∈ (Finset.univ : Finset (Fin 3 → Fin m)).biUnion
            (fun idx => Finset.univ.filter fun e : ferroE l => e.1 ∈ B idx ∧ ferroTip e ∈ B idx), g_e e :=
          (Finset.sum_biUnion hdisj_e).symm
      _ ≤ ∑ e : ferroE l, g_e e := Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _) fun e _ _ => by
          dsimp only [g_e]; rw [edgeHB_quad_eq]; positivity
  have hweyl := weyl_exp_trace_le hM_herm b_prod lam_prod hprod_le_M zero_le_one
  have hfactor : ∑ ξ : κ, Real.exp (-lam_prod ξ) = ∏ idx : Fin 3 → Fin m,
      ∑ θ : B idx → Bool, Real.exp (-(hMb_herm idx).eigenvalues θ) := by
    simp_rw [lam_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact (Fintype.prod_sum fun idx θ => Real.exp (-(hMb_herm idx).eigenvalues θ)).symm
  have hbox_eq : ∀ idx : Fin 3 → Fin m,
      ∑ θ : B idx → Bool, Real.exp (-(hMb_herm idx).eigenvalues θ) ≤
      (1 / (1 - Real.exp (-b))) *
        ∑ q ∈ Finset.range ((B idx).card / 2 + 1),
          Real.exp (-b * (q : ℝ)) *
            subTrace (graphHB (B idx) (E_box (B idx))) (graphHB_isHermitian _ _)
              (hwSub _ q) (fun _ => graphHB_preserves_hwSub _ _ q) β := fun idx =>
    (exp_eig_le_tilted_sec (B idx) (E_box (B idx)) b β (hMb_herm idx)).trans
      (tiltedTrace_graphHB_le_hw (B idx) (E_box (B idx)) hb β)
  refine hW_le_tr.trans ?_
  have hweyl' : ∑ i : U → Bool, Real.exp (-hM_herm.eigenvalues i) ≤ ∑ ξ : κ, Real.exp (-lam_prod ξ) := by
    simpa using hweyl
  exact hweyl'.trans (hfactor.le.trans (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun idx _ => hbox_eq idx)))

private lemma eqBox_edges_eq {l m : ℕ} (_hm_pos : 0 < m) (hm_ge2 : 2 ≤ m)
    (idx : Fin 3 → Fin m)
    (hR_ge10 : 10 ≤ (l : ℝ) + 3)
    (hside_b : ∀ i : Fin 3,
      ((l + 3 : ℕ) : ℝ) / (m : ℝ) - 1 ≤
        ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) ∧
      ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) ≤
        ((l + 3 : ℕ) : ℝ) / (m : ℝ) + 1)
    (hhi : ∀ i : Fin 3, eqPartHi (l + 3) m (idx i).val ≤ l + 3) :
    ((Finset.univ.filter fun e : ferroE l => e.1 ∈ eqBox l m idx ∧ ferroTip e ∈ eqBox l m idx).attach.image
        fun (p : {e : ferroE l // e ∈ Finset.univ.filter fun e : ferroE l => e.1 ∈ eqBox l m idx ∧ ferroTip e ∈ eqBox l m idx}) =>
          ((⟨p.1.1, (Finset.mem_filter.mp p.2).2.1⟩ : eqBox l m idx),
           (⟨ferroTip p.1, (Finset.mem_filter.mp p.2).2.2⟩ : eqBox l m idx))) =
      ((boxEdges l (fun i => eqPartLo (l + 3) m (idx i).val) (fun i => eqPartHi (l + 3) m (idx i).val)).attach.image
        fun (p : {e : ferroE l // e ∈ boxEdges l (fun i => eqPartLo (l + 3) m (idx i).val) (fun i => eqPartHi (l + 3) m (idx i).val)}) =>
          ((⟨p.1.1, (boxEdges_subset_endpoints hhi p.2).1⟩ : eqBox l m idx),
           (⟨ferroTip p.1, (boxEdges_subset_endpoints hhi p.2).2⟩ : eqBox l m idx))) := by
  ext ⟨u, v⟩; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨e, he, huv⟩
    have hmem := (Finset.mem_filter.mp he).2
    have hx : eqPartLo (l + 3) m (idx e.2).val ≤ (e.1 e.2).val ∧ (e.1 e.2).val < eqPartHi (l + 3) m (idx e.2).val :=
      (Finset.mem_filter.mp hmem.1).2 e.2
    have hy : eqPartLo (l + 3) m (idx e.2).val ≤ (ferroTip e e.2).val ∧ (ferroTip e e.2).val < eqPartHi (l + 3) m (idx e.2).val :=
      (Finset.mem_filter.mp hmem.2).2 e.2
    have htip_val : (ferroTip e e.2).val = ((e.1 e.2).val + 1) % (l + 3) := by
      simp only [ferroTip, ↓reduceIte, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3)]
    have hhi_e : eqPartHi (l + 3) m (idx e.2).val ≤ l + 3 := hhi e.2
    have hlt : (e.1 e.2).val + 1 < eqPartHi (l + 3) m (idx e.2).val := by
      by_cases hw : (e.1 e.2).val + 1 = l + 3
      · rw [hw, Nat.mod_self] at htip_val
        have hlo0 : eqPartLo (l + 3) m (idx e.2).val = 0 := by omega
        have hb2 := (hside_b e.2).2
        have hRm_lt : ((l + 3 : ℕ) : ℝ) / (m : ℝ) + 1 < (l : ℝ) + 3 := by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          have hdiv : ((l + 3 : ℕ) : ℝ) / (m : ℝ) ≤ ((l + 3 : ℕ) : ℝ) / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hm2
          push_cast at hdiv ⊢; linarith
        have hhi_lt : ((eqPartHi (l + 3) m (idx e.2).val : ℕ) : ℝ) < (l : ℝ) + 3 := by
          rw [show eqPartHi (l + 3) m (idx e.2).val = eqPartHi (l + 3) m (idx e.2).val - eqPartLo (l + 3) m (idx e.2).val by omega]
          exact hb2.trans_lt hRm_lt
        have hhi_lt_n : eqPartHi (l + 3) m (idx e.2).val < l + 3 := by exact_mod_cast hhi_lt
        omega
      · have hmod_lt : (e.1 e.2).val + 1 < l + 3 := by
          have hltz : (e.1 e.2).val < l + 3 := ZMod.val_lt (e.1 e.2)
          omega
        rw [Nat.mod_eq_of_lt hmod_lt] at htip_val
        omega
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, hlt⟩, huv⟩
  · rintro ⟨e, he, huv⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (boxEdges_subset_endpoints hhi he).1, (boxEdges_subset_endpoints hhi he).2⟩, huv⟩

private lemma ferroF_upper_bound_pos {b ε : ℝ} (hb0 : 0 < b) (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ B0 : ℝ, 16 ≤ B0 ∧
        ∀ (l : ℕ) (β : ℝ), B0 ≤ β →
          10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt β ≤ (l : ℝ) + 3 →
          ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p ≤
            Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b + ε)) := by
  have hb : 0 ≤ b := hb0.le
  have hP_pos : 0 < pressP b := pressP_pos hb
  exact (by
    -- Case `b > 0`: direct tilted product factorization (NO blk tree!)
    obtain ⟨K1, hK1_ge, hbox⟩ := single_box_upper_bound hb (show 0 < ε / 4 by linarith)
    obtain ⟨K2, hK2_gt⟩ := exists_nat_gt (max (4 * (Real.log (1 / (1 - Real.exp (-b))) + 1) / ε)
      (16 * (pressP b + 1) / ε))
    refine ⟨max K1 (max K2 4), le_trans (by omega : 1 ≤ K1) (le_max_left _ _), fun K hK => ?_⟩
    have hK_ge1 : K1 ≤ K := (le_max_left _ _).trans hK
    have hK_ge2 : K2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
    have hK_ge4 : 4 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
    have hK_r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
    obtain ⟨B1, hB1_ge, hbox_K⟩ := hbox K hK_ge1
    refine ⟨max B1 16, le_max_right _ _, fun l β hβ hR_big => ?_⟩
    have hB1 : B1 ≤ β := (le_max_left _ _).trans hβ
    have hβ16 : 16 ≤ β := (le_max_right _ _).trans hβ
    have hβ_pos : 0 < β := by linarith
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hsqrt_ge4 : 4 ≤ Real.sqrt β := by nlinarith [Real.sq_sqrt hβ_pos.le]
    set R : ℝ := (l : ℝ) + 3
    set m : ℕ := ⌊R / (((K : ℝ) + 1) * Real.sqrt β)⌋₊
    -- Wait: to keep box side `≤ (K + 1) * √β`, use `m := ⌈R / ((K + 1/2) * √β)⌉₊`!
    -- Better: `m := ⌊R / ((K + 1/2) * √β)⌋₊` has `R/m ≤ (K + 7/10)*√β`, so `R/m + 1 ≤ (K + 1)*√β`!
    let m' : ℕ := ⌊R / (((K : ℝ) + 1 / 2) * Real.sqrt β)⌋₊
    have hm'_ge2 : 2 ≤ m' := by
      refine Nat.le_floor ?_; rw [le_div_iff₀ (by positivity)]
      have h1 : (2 : ℝ) * ((K : ℝ) + 1 / 2) ≤ 10 * ((K : ℝ) + 1) ^ 2 := by nlinarith [hK_r]
      calc (2 : ℝ) * (((K : ℝ) + 1 / 2) * Real.sqrt β)
          = (2 * ((K : ℝ) + 1 / 2)) * Real.sqrt β := by ring
        _ ≤ (10 * ((K : ℝ) + 1) ^ 2) * Real.sqrt β := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        _ ≤ R := hR_big
    have hm'_pos : 0 < m' := by omega
    have hRm_lo : ((K : ℝ) + 1 / 2) * Real.sqrt β ≤ R / (m' : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hm'_pos)]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1 / 2) * Real.sqrt β)).mp (Nat.floor_le (by positivity : 0 ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β)))]
    have hRm_hi : R / (m' : ℝ) ≤ ((K : ℝ) + 7 / 10) * Real.sqrt β := by
      have h2 : 10 * ((K : ℝ) + 1) ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hR_big, hK_r, hsqrt_pos]
      have h3 : (1 - 1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) ≤ (m' : ℝ) := by
        have hlt := Nat.lt_floor_add_one (R / (((K : ℝ) + 1 / 2) * Real.sqrt β))
        have : 1 ≤ (1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        linarith
      have h4 : (K : ℝ) + 1 / 2 ≤ ((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1))) := by
        have hne : (K : ℝ) + 1 ≠ 0 := by linarith
        have hdiff : ((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1))) - ((K : ℝ) + 1 / 2) =
          (2 * (K : ℝ) + 2 - ((K : ℝ) + 7 / 10)) / (10 * ((K : ℝ) + 1)) := by field_simp [hne]; ring
        linarith [div_nonneg (by linarith : 0 ≤ 2 * (K : ℝ) + 2 - ((K : ℝ) + 7 / 10)) (by positivity : 0 ≤ 10 * ((K : ℝ) + 1))]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm'_pos)]
      calc R = ((K : ℝ) + 1 / 2) * Real.sqrt β * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) := by
              have hne : ((K : ℝ) + 1 / 2) * Real.sqrt β ≠ 0 := by positivity
              field_simp [hne]
        _ ≤ (((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1)))) * Real.sqrt β *
              (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hsqrt_pos.le) (by positivity)
        _ = ((K : ℝ) + 7 / 10) * Real.sqrt β *
              ((1 - 1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β))) := by ring
        _ ≤ ((K : ℝ) + 7 / 10) * Real.sqrt β * (m' : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
    refine (global_tilted_trace_le_prod_boxes (l := l) hm'_pos hb0 hβ_pos).trans ?_
    have hlog_bd : Real.log (1 / (1 - Real.exp (-b))) ≤ (K : ℝ) ^ 3 * (ε / 4) := by
      have h1 : 4 * (Real.log (1 / (1 - Real.exp (-b))) + 1) / ε ≤ (K : ℝ) :=
        ((le_max_left _ _).trans hK2_gt.le).trans (by exact_mod_cast hK_ge2)
      have h2 : Real.log (1 / (1 - Real.exp (-b))) + 1 ≤ (K : ℝ) * (ε / 4) := by linarith [(div_le_iff₀ hε).mp h1]
      have h3 : (K : ℝ) ≤ (K : ℝ) ^ 3 := by nlinarith
      nlinarith [hε]
    have hpref_pos : 0 < 1 / (1 - Real.exp (-b)) :=
      div_pos one_pos (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)])
    let E_box : (B : Finset (ferroX l)) → Finset (B × B) := fun B =>
      (Finset.univ.filter fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B).attach.image
        fun ⟨e, he⟩ => (⟨e.1, (Finset.mem_filter.mp he).2.1⟩, ⟨ferroTip e, (Finset.mem_filter.mp he).2.2⟩)
    have hbox_le : ∀ idx : Fin 3 → Fin m',
        (1 / (1 - Real.exp (-b))) *
          ∑ q ∈ Finset.range ((eqBox l m' idx).card / 2 + 1),
            Real.exp (-b * (q : ℝ)) *
              subTrace (graphHB (eqBox l m' idx) (E_box (eqBox l m' idx)))
                (graphHB_isHermitian (eqBox l m' idx) (E_box (eqBox l m' idx)))
                (hwSub (eqBox l m' idx) q)
                (fun _ => graphHB_preserves_hwSub (eqBox l m' idx) (E_box (eqBox l m' idx)) q) β ≤
        Real.exp (Real.log (1 / (1 - Real.exp (-b))) + ((K : ℝ) + 1) ^ 3 * (pressP b + ε / 4)) := fun idx => by
      have hside_b := fun i => eqPartHi_sub_eqPartLo_bounds (l + 3) m' (idx i).val hm'_pos
      have hside_ge2 : ∀ i, 2 ≤ eqPartHi (l + 3) m' (idx i).val - eqPartLo (l + 3) m' (idx i).val := fun i => by
        have h1 : (2 : ℝ) ≤ ((eqPartHi (l + 3) m' (idx i).val - eqPartLo (l + 3) m' (idx i).val : ℕ) : ℝ) := by
          have hb1 := (hside_b i).1; dsimp [R] at hRm_lo; push_cast at hb1
          have h2 : (4 : ℝ) ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := by
            calc (4 : ℝ) = 1 * 4 := by ring
              _ ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := mul_le_mul (by linarith) hsqrt_ge4 (by norm_num) (by linarith)
          linarith
        exact_mod_cast h1
      have hside_le : ∀ i, ((eqPartHi (l + 3) m' (idx i).val - eqPartLo (l + 3) m' (idx i).val : ℕ) : ℝ) ≤
          ((K : ℝ) + 1) * Real.sqrt β := fun i => by
        have hb2 := (hside_b i).2; dsimp [R] at hRm_hi; push_cast at hb2
        have h1 : (1 : ℝ) ≤ (3 / 10 : ℝ) * Real.sqrt β := by linarith
        linarith
      have hhi : ∀ i, eqPartHi (l + 3) m' (idx i).val ≤ l + 3 := fun i => eqPartHi_le (l + 3) m' (idx i).val hm'_pos (idx i).isLt
      have hR_ge10 : 10 ≤ R := by
        have hsq : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
        calc (10 : ℝ) = 10 * 1 * 1 := by ring
          _ ≤ 10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt β :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by linarith) (by norm_num) (by positivity)
          _ ≤ R := hR_big
      have hE_match := eqBox_edges_eq hm'_pos hm'_ge2 idx hR_ge10 hside_b hhi
      have hside_lo : ∀ i, Real.sqrt β ≤
          ((eqPartHi (l + 3) m' (idx i).val - eqPartLo (l + 3) m' (idx i).val : ℕ) : ℝ) := fun i => by
        have hb1 := (hside_b i).1; dsimp [R] at hRm_lo; push_cast at hb1
        have h2 : Real.sqrt β + 1 ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := by
          calc Real.sqrt β + 1 ≤ Real.sqrt β + Real.sqrt β := by linarith
            _ = 2 * Real.sqrt β := by ring
            _ ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
        linarith
      have hsb := hbox_K l (fun i => eqPartLo (l + 3) m' (idx i).val) (fun i => eqPartHi (l + 3) m' (idx i).val)
        hhi hside_ge2 β hB1 hside_lo hside_le (E_box (eqBox l m' idx)) hE_match
      rw [Real.exp_add, Real.exp_log hpref_pos]
      exact mul_le_mul_of_nonneg_left hsb hpref_pos.le
    refine (Finset.prod_le_prod₀ (fun idx _ => mul_nonneg hpref_pos.le
      (Finset.sum_nonneg fun q _ => mul_nonneg (Real.exp_pos _).le
        (subTrace_nonneg (graphHB (eqBox l m' idx) (E_box (eqBox l m' idx)))
          (graphHB_isHermitian (eqBox l m' idx) (E_box (eqBox l m' idx)))
          (hwSub (eqBox l m' idx) q)
          (fun _ => graphHB_preserves_hwSub (eqBox l m' idx) (E_box (eqBox l m' idx)) q) β)))
      (fun idx _ => hbox_le idx)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, show Fintype.card (Fin 3 → Fin m') = m' ^ 3 by simp, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hQ_eq : (ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) = (R / Real.sqrt β) ^ 3 := by
      have hV : (ferroV l : ℝ) = R ^ 3 := by dsimp [ferroV, R]; push_cast; rfl
      rw [hV, div_pow, show (Real.sqrt β) ^ 3 = β ^ ((3 : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
        exact congrArg (β ^ ·) (by norm_num),
        show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv]
    rw [hQ_eq]
    have hmK_le : (m' : ℝ) * (K : ℝ) ≤ R / Real.sqrt β := by
      have h1 : (m' : ℝ) * (((K : ℝ) + 1 / 2) * Real.sqrt β) ≤ R :=
        (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
      rw [le_div_iff₀ hsqrt_pos]; nlinarith [h1, hsqrt_pos, Nat.cast_nonneg (α := ℝ) m']
    have hcube_ratio : ((K : ℝ) + 1) ^ 3 ≤ (K : ℝ) ^ 3 * (1 + 4 / (K : ℝ)) := by
      have h1 : ((K : ℝ) + 1) ^ 3 = (K : ℝ) ^ 3 + 3 * (K : ℝ) ^ 2 + 3 * (K : ℝ) + 1 := by ring
      have h2 : (K : ℝ) ^ 3 * (4 / (K : ℝ)) = 4 * (K : ℝ) ^ 2 := by
        have hne : (K : ℝ) ≠ 0 := by linarith
        field_simp [hne]
      have h3 : 3 * (K : ℝ) + 1 ≤ (K : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hK_r (by linarith : (0 : ℝ) ≤ (K : ℝ))
        linarith
      linarith
    have hratio_bd : (4 / (K : ℝ)) * (pressP b + ε / 4) ≤ ε / 2 := by
      have h1 : 16 * (pressP b + 1) / ε ≤ (K : ℝ) :=
        ((le_max_right _ _).trans hK2_gt.le).trans (by exact_mod_cast hK_ge2)
      have h2 : 16 * (pressP b + 1) ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp h1
      have h3 : 4 * pressP b ≤ (K : ℝ) * ε / 4 := by linarith [h2]
      have h4 : ε ≤ (K : ℝ) * ε / 4 := by
        have := mul_le_mul_of_nonneg_right hK_r hε.le; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    have hstep1 : Real.log (1 / (1 - Real.exp (-b))) + ((K : ℝ) + 1) ^ 3 * (pressP b + ε / 4) ≤
        (K : ℝ) ^ 3 * (pressP b + ε) := by
      have hpos_p : 0 ≤ pressP b + ε / 4 := by linarith
      have hK3_nn : 0 ≤ (K : ℝ) ^ 3 := pow_nonneg (by linarith) 3
      calc Real.log (1 / (1 - Real.exp (-b))) + ((K : ℝ) + 1) ^ 3 * (pressP b + ε / 4)
          ≤ (K : ℝ) ^ 3 * (ε / 4) + ((K : ℝ) ^ 3 * (1 + 4 / (K : ℝ))) * (pressP b + ε / 4) := add_le_add hlog_bd (mul_le_mul_of_nonneg_right hcube_ratio hpos_p)
        _ = (K : ℝ) ^ 3 * (pressP b + ε / 2 + (4 / (K : ℝ)) * (pressP b + ε / 4)) := by ring
        _ ≤ (K : ℝ) ^ 3 * (pressP b + ε / 2 + ε / 2) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio_bd) hK3_nn
        _ = (K : ℝ) ^ 3 * (pressP b + ε) := by ring
    calc ((m' ^ 3 : ℕ) : ℝ) * (Real.log (1 / (1 - Real.exp (-b))) + ((K : ℝ) + 1) ^ 3 * (pressP b + ε / 4))
        ≤ ((m' : ℝ) * (K : ℝ)) ^ 3 * (pressP b + ε) := by
            push_cast; rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ ≤ (R / Real.sqrt β) ^ 3 * (pressP b + ε) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmK_le 3) (by linarith))

private lemma ferroF_zero_arith {K K_eff m : ℕ} {δ ε R β : ℝ}
    (hK_r : (48 : ℝ) ≤ (K : ℝ)) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hε : 0 < ε) (hβ_pos : 0 < β)
    (hδ_bd : (1 - δ) ^ (-(3 : ℝ) / 2) * (pressP 0 + ε / 4) ≤ pressP 0 + ε / 2)
    (hK2_log : 8 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) / (K : ℝ) ^ 3 ≤ ε / 4)
    (hK3_le : 96 * (pressP 0 + 1) / (ε * Real.sqrt (1 - δ)) ≤ (K : ℝ))
    (hKeff_def : K_eff = ⌈((K : ℝ) + 1) / Real.sqrt (1 - δ)⌉₊)
    (hm_fl : (m : ℝ) ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) :
    8 * (m : ℝ) ^ 3 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) +
      ((m ^ 3 : ℕ) : ℝ) * (((K_eff : ℝ) + 1) ^ 3 * (pressP 0 + ε / 4)) ≤
      (R / Real.sqrt β) ^ 3 * (pressP 0 + ε) := by
  have hP_pos : 0 < pressP 0 := pressP_pos le_rfl
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsq1δ : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
  have hmK_le : (m : ℝ) * (K : ℝ) ≤ R / Real.sqrt β := by
    have h1 : (m : ℝ) * (((K : ℝ) + 1 / 2) * Real.sqrt β) ≤ R :=
      (le_div_iff₀ (by positivity)).mp hm_fl
    rw [le_div_iff₀ hsqrt_pos]
    calc (m : ℝ) * (K : ℝ) * Real.sqrt β
        ≤ (m : ℝ) * ((K : ℝ) + 1 / 2) * Real.sqrt β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)) hsqrt_pos.le
      _ = (m : ℝ) * (((K : ℝ) + 1 / 2) * Real.sqrt β) := by ring
      _ ≤ R := h1
  have hKeff_le : (K_eff : ℝ) + 1 ≤ ((K : ℝ) + 3) / Real.sqrt (1 - δ) := by
    have h1 : (K_eff : ℝ) ≤ ((K : ℝ) + 1) / Real.sqrt (1 - δ) + 1 := by
      rw [hKeff_def]
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ((K : ℝ) + 1) / Real.sqrt (1 - δ))]
    have h2 : (1 : ℝ) ≤ 1 / Real.sqrt (1 - δ) := by
      rw [one_le_div hsq1δ]; exact Real.sqrt_le_one.mpr (by linarith)
    have h3 : ((K : ℝ) + 1) / Real.sqrt (1 - δ) + 2 / Real.sqrt (1 - δ) = ((K : ℝ) + 3) / Real.sqrt (1 - δ) := by ring
    have h2' : (2 : ℝ) ≤ 2 / Real.sqrt (1 - δ) := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * (1 / Real.sqrt (1 - δ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 2 / Real.sqrt (1 - δ) := by ring
    linarith
  have hKeff_cube : ((K_eff : ℝ) + 1) ^ 3 ≤ (((K : ℝ) + 3) ^ 3) * (1 - δ) ^ (-(3 : ℝ) / 2) := by
    have hpow := pow_le_pow_left₀ (by positivity) hKeff_le 3
    refine hpow.trans_eq ?_
    rw [div_pow, show (Real.sqrt (1 - δ)) ^ 3 = (1 - δ) ^ ((3 : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - δ)]
      exact congrArg ((1 - δ) ^ ·) (by norm_num),
      show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by linarith : 0 ≤ 1 - δ), ← div_eq_mul_inv]
  have hK3_ratio : ((K : ℝ) + 3) ^ 3 * (pressP 0 + ε / 2) ≤ (K : ℝ) ^ 3 * (pressP 0 + 3 * ε / 4) := by
    have h2 : 96 * (pressP 0 + 1) ≤ (K : ℝ) * ε := by
      have h1' := (div_le_iff₀ (mul_pos hε hsq1δ)).mp hK3_le
      have hsq1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      calc 96 * (pressP 0 + 1) ≤ (K : ℝ) * (ε * Real.sqrt (1 - δ)) := h1'
        _ = ((K : ℝ) * ε) * Real.sqrt (1 - δ) := by ring
        _ ≤ ((K : ℝ) * ε) * 1 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = (K : ℝ) * ε := mul_one _
    have hcube : ((K : ℝ) + 3) ^ 3 ≤ (K : ℝ) ^ 3 + 12 * (K : ℝ) ^ 2 := by
      have h1' : 27 * (K : ℝ) + 27 ≤ 3 * (K : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hK_r (by linarith : (0 : ℝ) ≤ (K : ℝ))
        linarith
      linarith [show ((K : ℝ) + 3) ^ 3 = (K : ℝ) ^ 3 + 9 * (K : ℝ) ^ 2 + 27 * (K : ℝ) + 27 by ring]
    have h12_bd : 12 * (pressP 0 + ε / 2) ≤ (K : ℝ) * (ε / 4) := by
      have hp_bd : 12 * pressP 0 ≤ (K : ℝ) * ε / 8 := by linarith [h2]
      have he_bd : 6 * ε ≤ (K : ℝ) * ε / 8 := by
        have := mul_le_mul_of_nonneg_right hK_r hε.le; linarith
      linarith
    calc ((K : ℝ) + 3) ^ 3 * (pressP 0 + ε / 2)
        ≤ ((K : ℝ) ^ 3 + 12 * (K : ℝ) ^ 2) * (pressP 0 + ε / 2) :=
          mul_le_mul_of_nonneg_right hcube (by linarith)
      _ = (K : ℝ) ^ 3 * (pressP 0 + ε / 2) + (K : ℝ) ^ 2 * (12 * (pressP 0 + ε / 2)) := by ring
      _ ≤ (K : ℝ) ^ 3 * (pressP 0 + ε / 2) + (K : ℝ) ^ 2 * ((K : ℝ) * (ε / 4)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h12_bd (sq_nonneg _))
      _ = (K : ℝ) ^ 3 * (pressP 0 + 3 * ε / 4) := by ring
  have hlog_step : 8 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) ≤ (K : ℝ) ^ 3 * (ε / 4) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ 3)).mp hK2_log
    linarith
  have htot_K : 8 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) + ((K_eff : ℝ) + 1) ^ 3 * (pressP 0 + ε / 4) ≤
      (K : ℝ) ^ 3 * (pressP 0 + ε) := by
    have h1 : ((K_eff : ℝ) + 1) ^ 3 * (pressP 0 + ε / 4) ≤ ((K : ℝ) + 3) ^ 3 * (pressP 0 + ε / 2) := by
      calc _ ≤ (((K : ℝ) + 3) ^ 3 * (1 - δ) ^ (-(3 : ℝ) / 2)) * (pressP 0 + ε / 4) :=
              mul_le_mul_of_nonneg_right hKeff_cube (by linarith)
        _ = ((K : ℝ) + 3) ^ 3 * ((1 - δ) ^ (-(3 : ℝ) / 2) * (pressP 0 + ε / 4)) := by ring
        _ ≤ ((K : ℝ) + 3) ^ 3 * (pressP 0 + ε / 2) := mul_le_mul_of_nonneg_left hδ_bd (by positivity)
    linarith [hlog_step, h1, hK3_ratio]
  calc 8 * (m : ℝ) ^ 3 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) +
        ((m ^ 3 : ℕ) : ℝ) * (((K_eff : ℝ) + 1) ^ 3 * (pressP 0 + ε / 4))
      = (m : ℝ) ^ 3 * (8 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) + ((K_eff : ℝ) + 1) ^ 3 * (pressP 0 + ε / 4)) := by
          push_cast; ring
    _ ≤ (m : ℝ) ^ 3 * ((K : ℝ) ^ 3 * (pressP 0 + ε)) := mul_le_mul_of_nonneg_left htot_K (by positivity)
    _ = ((m : ℝ) * (K : ℝ)) ^ 3 * (pressP 0 + ε) := by ring
    _ ≤ (R / Real.sqrt β) ^ 3 * (pressP 0 + ε) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmK_le 3) (by linarith)

private lemma ferroF_upper_bound_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ B0 : ℝ, 16 ≤ B0 ∧
        ∀ (l : ℕ) (β : ℝ), B0 ≤ β →
          10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt β ≤ (l : ℝ) + 3 →
          ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-(0 : ℝ) * (p : ℝ)) * ferroW l β p ≤
            Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP 0 + ε)) := by
  have hP_pos : 0 < pressP 0 := pressP_pos le_rfl
  exact (by
    -- Case `b = 0`: blk-tree splitting bound (`δ` fixed first, then `K → ∞`!)
    -- Fix `δ ∈ (0, 1/2)` so that `(1 - δ)^(-3/2) * (pressP 0 + ε / 4) < pressP 0 + ε / 2`!
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
        (1 - δ) ^ (-(3 : ℝ) / 2) * (pressP 0 + ε / 4) ≤ pressP 0 + ε / 2 := by
      have hlim : Filter.Tendsto (fun δ : ℝ => (1 - δ) ^ (-(3 : ℝ) / 2) * (pressP 0 + ε / 4))
          (nhds 0) (nhds (pressP 0 + ε / 4)) := by
        have hc : ContinuousAt (fun δ : ℝ => (1 - δ) ^ (-(3 : ℝ) / 2) * (pressP 0 + ε / 4)) 0 := by
          refine ContinuousAt.mul ?_ continuousAt_const
          exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by show (1 : ℝ) - 0 ≠ 0; norm_num))
        simpa using hc.tendsto
      have hev := (hlim.eventually (ge_mem_nhds (by linarith : pressP 0 + ε / 4 < pressP 0 + ε / 2)))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨r, hr, hball⟩
      refine ⟨min (r / 2) (1 / 4), by positivity, by linarith [min_le_right (r / 2) (1 / 4)],
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith [min_le_left (r / 2) (1 / 4)])⟩
    rcases hδ_ex with ⟨δ, hδ0, hδ_half, hδ_bd⟩
    obtain ⟨K1, hK1_ge, hbox⟩ := single_box_upper_bound (b := 0) le_rfl (show 0 < ε / 4 by linarith)
    -- Pick `K0` large enough that `8 * log(12000 * (K+1)^2 / δ) / K^3 ≤ ε / 4` and `(1 + 3/K)^3 * (pressP 0 + ε/2) ≤ pressP 0 + 3*ε/4`!
    have hK_log_lim : Filter.Tendsto (fun K : ℕ => 8 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) / (K : ℝ) ^ 3)
        Filter.atTop (nhds 0) := by
      have hle : ∀ᶠ K : ℕ in Filter.atTop,
          0 ≤ 8 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) / (K : ℝ) ^ 3 ∧
          8 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) / (K : ℝ) ^ 3 ≤
            8 * (12000 * ((K : ℝ) + 1) ^ 2 / δ) / (K : ℝ) ^ 3 := by
        filter_upwards [Filter.eventually_ge_atTop 1] with K hK
        have hpos : 1 ≤ 12000 * ((K : ℝ) + 1) ^ 2 / δ := by
          rw [one_le_div hδ0]; nlinarith [Nat.cast_nonneg (α := ℝ) K, hδ_half]
        exact ⟨div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hpos)) (by positivity),
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 12000 * ((K : ℝ) + 1) ^ 2 / δ)]) (by norm_num)) (by positivity)⟩
      have hlim_hi : Filter.Tendsto (fun K : ℕ => 8 * (12000 * ((K : ℝ) + 1) ^ 2 / δ) / (K : ℝ) ^ 3)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun K : ℕ => (8 * 12000 / δ) * (4 / (K : ℝ))) Filter.atTop (nhds 0) := by
          have := tendsto_const_nhds (x := (4 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.mul this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
          (Filter.Eventually.of_forall fun _ => by positivity) ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with K hK
        have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hK_ne : (K : ℝ) ≠ 0 := by linarith
        have hsq : ((K : ℝ) + 1) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
        have heq : (8 * 12000 / δ) * (4 / (K : ℝ)) = 8 * (12000 * (4 * (K : ℝ) ^ 2) / δ) / (K : ℝ) ^ 3 := by
          field_simp [hδ0.ne', hK_ne]
        rw [heq]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hδ0.le) (by norm_num)) (by positivity)
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
    have hlog_ev := hK_log_lim.eventually (ge_mem_nhds (by linarith : 0 < ε / 4))
    rw [Filter.eventually_atTop] at hlog_ev
    rcases hlog_ev with ⟨K2, hK2_log⟩
    obtain ⟨K3, hK3_gt⟩ := exists_nat_gt (96 * (pressP 0 + 1) / (ε * Real.sqrt (1 - δ)))
    refine ⟨max K1 (max K2 (max K3 48)), le_trans (by omega : 1 ≤ K1) (le_max_left _ _), fun K hK => ?_⟩
    have hK_ge1 : K1 ≤ K := (le_max_left _ _).trans hK
    have hK_ge2 : K2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
    have hK_ge3 : K3 ≤ K := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK
    have hK_ge4 : 48 ≤ K := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK
    have hK_r : (48 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
    set K_eff : ℕ := ⌈((K : ℝ) + 1) / Real.sqrt (1 - δ)⌉₊
    have hsq1δ : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
    have hKeff_ge : K ≤ K_eff := by
      have h1 : (K : ℝ) ≤ ((K : ℝ) + 1) / Real.sqrt (1 - δ) := by
        rw [le_div_iff₀ hsq1δ]
        have : Real.sqrt (1 - δ) ≤ 1 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - δ)]
        nlinarith
      exact Nat.cast_le (α := ℝ).mp (h1.trans (Nat.le_ceil _))
    obtain ⟨B1, hB1_ge, hbox_K⟩ := hbox K_eff (hK_ge1.trans hKeff_ge)
    refine ⟨max (B1 / (1 - δ)) 16, le_max_right _ _, fun l β hβ hR_big => ?_⟩
    have hβ_sub : B1 ≤ β * (1 - δ) := by
      have := (div_le_iff₀ (by linarith : 0 < 1 - δ)).mp ((le_max_left _ _).trans hβ)
      linarith
    have hβ16 : 16 ≤ β := (le_max_right _ _).trans hβ
    have hβ_pos : 0 < β := by linarith
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hsqrt_ge4 : 4 ≤ Real.sqrt β := by nlinarith [Real.sq_sqrt hβ_pos.le]
    set R : ℝ := (l : ℝ) + 3
    set m : ℕ := ⌊R / (((K : ℝ) + 1 / 2) * Real.sqrt β)⌋₊
    have hm_ge2 : 2 ≤ m := by
      refine Nat.le_floor ?_; rw [le_div_iff₀ (by positivity)]
      have h1 : (2 : ℝ) * ((K : ℝ) + 1 / 2) ≤ 10 * ((K : ℝ) + 1) ^ 2 := by nlinarith [hK_r]
      calc (2 : ℝ) * (((K : ℝ) + 1 / 2) * Real.sqrt β)
          = (2 * ((K : ℝ) + 1 / 2)) * Real.sqrt β := by ring
        _ ≤ (10 * ((K : ℝ) + 1) ^ 2) * Real.sqrt β := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        _ ≤ R := hR_big
    have hm_pos : 0 < m := by omega
    have hm_le_R : m ≤ l + 3 := by
      have h1 : (m : ℝ) ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β) := Nat.floor_le (by positivity)
      have h2 : R / (((K : ℝ) + 1 / 2) * Real.sqrt β) ≤ R :=
        div_le_self (by positivity) (by nlinarith [hK_r, hsqrt_ge4])
      have h3 : (m : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by push_cast; exact h1.trans h2
      exact Nat.cast_le (α := ℝ).mp h3
    have hRm_lo : ((K : ℝ) + 1 / 2) * Real.sqrt β ≤ R / (m : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1 / 2) * Real.sqrt β)).mp (Nat.floor_le (by positivity : 0 ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β)))]
    have hRm_hi : R / (m : ℝ) ≤ ((K : ℝ) + 7 / 10) * Real.sqrt β := by
      have h2 : 10 * ((K : ℝ) + 1) ≤ R / (((K : ℝ) + 1 / 2) * Real.sqrt β) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hR_big, hK_r, hsqrt_pos]
      have h3 : (1 - 1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) ≤ (m : ℝ) := by
        have hlt := Nat.lt_floor_add_one (R / (((K : ℝ) + 1 / 2) * Real.sqrt β))
        have : 1 ≤ (1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        linarith
      have h4 : (K : ℝ) + 1 / 2 ≤ ((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1))) := by
        have hne : (K : ℝ) + 1 ≠ 0 := by linarith
        have hdiff : ((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1))) - ((K : ℝ) + 1 / 2) =
          (2 * (K : ℝ) + 2 - ((K : ℝ) + 7 / 10)) / (10 * ((K : ℝ) + 1)) := by field_simp [hne]; ring
        linarith [div_nonneg (by linarith : 0 ≤ 2 * (K : ℝ) + 2 - ((K : ℝ) + 7 / 10)) (by positivity : 0 ≤ 10 * ((K : ℝ) + 1))]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
      calc R = ((K : ℝ) + 1 / 2) * Real.sqrt β * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) := by
              have hne : ((K : ℝ) + 1 / 2) * Real.sqrt β ≠ 0 := by positivity
              field_simp [hne]
        _ ≤ (((K : ℝ) + 7 / 10) * (1 - 1 / (10 * ((K : ℝ) + 1)))) * Real.sqrt β *
              (R / (((K : ℝ) + 1 / 2) * Real.sqrt β)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hsqrt_pos.le) (by positivity)
        _ = ((K : ℝ) + 7 / 10) * Real.sqrt β *
              ((1 - 1 / (10 * ((K : ℝ) + 1))) * (R / (((K : ℝ) + 1 / 2) * Real.sqrt β))) := by ring
        _ ≤ ((K : ℝ) + 7 / 10) * Real.sqrt β * (m : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hhi_box : ∀ (idx : Fin 3 → Fin m) (i : Fin 3),
        ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β := fun idx i => by
      have := (eqPartHi_sub_eqPartLo_bounds (l + 3) m (idx i).val hm_pos).2
      dsimp [R] at hRm_hi; push_cast at this; nlinarith [hRm_hi, hsqrt_ge4]
    have hmac := blk_hw_splitting_bound hm_pos hm_le_R (by omega : 1 ≤ K) hβ_pos hδ0 (by linarith) hhi_box
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    refine hmac.trans ?_
    let E_box : (B : Finset (ferroX l)) → Finset (B × B) := fun B =>
      (Finset.univ.filter fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B).attach.image
        fun ⟨e, he⟩ => (⟨e.1, (Finset.mem_filter.mp he).2.1⟩, ⟨ferroTip e, (Finset.mem_filter.mp he).2.2⟩)
    have hbox_le : ∀ idx : Fin 3 → Fin m,
        ∑ p ∈ Finset.range ((eqBox l m idx).card / 2 + 1),
          subTrace (graphHB (eqBox l m idx) (E_box (eqBox l m idx)))
            (graphHB_isHermitian (eqBox l m idx) (E_box (eqBox l m idx)))
            (hwSub (eqBox l m idx) p)
            (fun _ => graphHB_preserves_hwSub (eqBox l m idx) (E_box (eqBox l m idx)) p) (β * (1 - δ)) ≤
        Real.exp (((K_eff : ℝ) + 1) ^ 3 * (pressP 0 + ε / 4)) := fun idx => by
      have hside_b := fun i => eqPartHi_sub_eqPartLo_bounds (l + 3) m (idx i).val hm_pos
      have hside_ge2 : ∀ i, 2 ≤ eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val := fun i => by
        have h1 : (2 : ℝ) ≤ ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) := by
          have hb1 := (hside_b i).1; dsimp [R] at hRm_lo; push_cast at hb1
          have h2 : (4 : ℝ) ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := by
            calc (4 : ℝ) = 1 * 4 := by ring
              _ ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := mul_le_mul (by linarith) hsqrt_ge4 (by norm_num) (by linarith)
          linarith
        exact_mod_cast h1
      have hside_le : ∀ i, ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) ≤
          ((K_eff : ℝ) + 1) * Real.sqrt (β * (1 - δ)) := fun i => by
        have h1 := hhi_box idx i
        have h2 : Real.sqrt (β * (1 - δ)) = Real.sqrt β * Real.sqrt (1 - δ) := Real.sqrt_mul hβ_pos.le _
        have h3 : ((K : ℝ) + 1) / Real.sqrt (1 - δ) ≤ (K_eff : ℝ) + 1 := by linarith [Nat.le_ceil (((K : ℝ) + 1) / Real.sqrt (1 - δ))]
        have h4 := (div_le_iff₀ hsq1δ).mp h3
        rw [h2]
        calc ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ)
            ≤ ((K : ℝ) + 1) * Real.sqrt β := h1
          _ ≤ (((K_eff : ℝ) + 1) * Real.sqrt (1 - δ)) * Real.sqrt β := mul_le_mul_of_nonneg_right h4 hsqrt_pos.le
          _ = ((K_eff : ℝ) + 1) * (Real.sqrt β * Real.sqrt (1 - δ)) := by ring
      have hhi : ∀ i, eqPartHi (l + 3) m (idx i).val ≤ l + 3 := fun i => eqPartHi_le (l + 3) m (idx i).val hm_pos (idx i).isLt
      have hR_ge10 : 10 ≤ R := by
        have hsq : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
        calc (10 : ℝ) = 10 * 1 * 1 := by ring
          _ ≤ 10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt β :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by linarith) (by norm_num) (by positivity)
          _ ≤ R := hR_big
      have hE_match := eqBox_edges_eq hm_pos hm_ge2 idx hR_ge10 hside_b hhi
      have hside_lo : ∀ i, Real.sqrt (β * (1 - δ)) ≤
          ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) := fun i => by
        have h1 : Real.sqrt (β * (1 - δ)) ≤ Real.sqrt β := Real.sqrt_le_sqrt (by
          calc β * (1 - δ) ≤ β * 1 := mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
            _ = β := mul_one β)
        have hb1 := (hside_b i).1; dsimp [R] at hRm_lo; push_cast at hb1
        have h2 : Real.sqrt β + 1 ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := by
          calc Real.sqrt β + 1 ≤ Real.sqrt β + Real.sqrt β := by linarith
            _ = 2 * Real.sqrt β := by ring
            _ ≤ ((K : ℝ) + 1 / 2) * Real.sqrt β := mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
        linarith
      have hsb := hbox_K l (fun i => eqPartLo (l + 3) m (idx i).val) (fun i => eqPartHi (l + 3) m (idx i).val)
        hhi hside_ge2 (β * (1 - δ)) hβ_sub hside_lo hside_le (E_box (eqBox l m idx)) hE_match
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hsb
      exact hsb
    have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 3 → Fin m)))
      (fun idx _ => Finset.sum_nonneg fun p _ =>
        subTrace_nonneg (graphHB (eqBox l m idx) (E_box (eqBox l m idx)))
          (graphHB_isHermitian (eqBox l m idx) (E_box (eqBox l m idx)))
          (hwSub (eqBox l m idx) p)
          (fun _ => graphHB_preserves_hwSub (eqBox l m idx) (E_box (eqBox l m idx)) p) (β * (1 - δ)))
      (fun idx _ => hbox_le idx)
    refine (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans ?_
    rw [Finset.prod_const, Finset.card_univ, show Fintype.card (Fin 3 → Fin m) = m ^ 3 by simp, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hQ_eq : (ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) = (R / Real.sqrt β) ^ 3 := by
      have hV : (ferroV l : ℝ) = R ^ 3 := by dsimp [ferroV, R]; push_cast; rfl
      rw [hV, div_pow, show (Real.sqrt β) ^ 3 = β ^ ((3 : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
        exact congrArg (β ^ ·) (by norm_num),
        show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv]
    rw [hQ_eq]
    exact ferroF_zero_arith hK_r hδ0 hδ_half hε hβ_pos hδ_bd (hK2_log K hK_ge2)
      (hK3_gt.le.trans (by exact_mod_cast hK_ge3)) rfl (Nat.floor_le (by positivity)))

/-- Global upper bound on `∑_{p ≤ V_l / 2} e^{-b p} W_l(β, p)` for ANY `b ≥ 0` and `ε > 0`! -/
theorem ferroF_upper_bound {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ B0 : ℝ, 16 ≤ B0 ∧
        ∀ (l : ℕ) (β : ℝ), B0 ≤ β →
          10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt β ≤ (l : ℝ) + 3 →
          ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l β p ≤
            Real.exp ((ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2) * (pressP b + ε)) := by
  by_cases hb0 : 0 < b
  · exact ferroF_upper_bound_pos hb0 hε
  · have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) hb
    subst hb_eq
    exact ferroF_upper_bound_zero hε

end Conjectures.EdgePublic.FerroThermalPressureLimits
