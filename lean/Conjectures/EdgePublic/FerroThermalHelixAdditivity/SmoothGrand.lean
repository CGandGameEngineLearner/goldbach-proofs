import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothPot

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Grand-canonical operator `Tr exp(-(opMat G K + b N))`, configuration-space transport,
disjoint-box splitting, and exact comparison with `topZMat`.
-/

namespace FerroHelix

open FerroPermCmp

section GrandPot

/-- Full configuration-space operator `∑_{x,y} K x y • (1/2)(1 - P_{xy}) + b N`. -/
noncomputable def grandForm (G : Board) (K : X G → X G → ℝ) (b : ℝ) (f : Config G → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : X G, ∑ y : X G, K x y *
    ∑ A : Config G, (f (A.image (Equiv.swap x y)) - f A) ^ 2 +
  b * ∑ A : Config G, (A.card : ℝ) * f A ^ 2

/-- Configuration-space matrix of `opMat G K + b N`. -/
noncomputable def grandMatOp (G : Board) (K : X G → X G → ℝ) (b : ℝ) :
    Matrix (Config G) (Config G) ℝ :=
  (∑ x : X G, ∑ y : X G, (K x y / 2) •
    ((1 : Matrix (Config G) (Config G) ℝ) -
      Matrix.of fun A B : Config G => if B = A.image (Equiv.swap x y) then (1 : ℝ) else 0)) +
  Matrix.diagonal fun A : Config G => b * (A.card : ℝ)

lemma grandMatOp_isHermitian (G : Board) (K : X G → X G → ℝ) (b : ℝ) :
    (grandMatOp G K b).IsHermitian := by
  unfold grandMatOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 2; ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    have hiff : A = B.image (Equiv.swap x y) ↔ B = A.image (Equiv.swap x y) := by
      have hinv : ∀ C : Config G, (C.image (Equiv.swap x y)).image (Equiv.swap x y) = C := fun C => by
        rw [Finset.image_image]; ext z; simp [Equiv.swap_apply_self]
      constructor
      · intro h; rw [h, hinv]
      · intro h; rw [h, hinv]
    by_cases h : B = A.image (Equiv.swap x y)
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
  · ext A B; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    by_cases h : A = B
    · subst h; simp
    · simp [h, Ne.symm h]

lemma grandMatOp_quad (G : Board) (K : X G → X G → ℝ) (b : ℝ) (f : Config G → ℝ) :
    dotProduct f (grandMatOp G K b *ᵥ f) = grandForm G K b f := by
  unfold grandMatOp grandForm
  rw [Matrix.add_mulVec, dotProduct_add]
  congr 1
  · simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    have hperm : ∀ A : Config G, (Matrix.of (fun C D : Config G =>
        if D = C.image (Equiv.swap x y) then (1 : ℝ) else 0) *ᵥ f) A =
        f (A.image (Equiv.swap x y)) := fun A => by
      simp [Matrix.mulVec, dotProduct]
    have hsq : ∑ A : Config G, f (A.image (Equiv.swap x y)) ^ 2 = ∑ A : Config G, f A ^ 2 := by
      have hinv : ∀ A : Config G, (A.image (Equiv.swap x y)).image (Equiv.swap x y) = A := fun A => by
        rw [Finset.image_image]; ext z; simp [Equiv.swap_apply_self]
      let e : Config G ≃ Config G :=
        { toFun := fun A => A.image (Equiv.swap x y)
          invFun := fun A => A.image (Equiv.swap x y)
          left_inv := hinv
          right_inv := hinv }
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    have h1 : dotProduct f f - dotProduct f (Matrix.of (fun C D : Config G =>
          if D = C.image (Equiv.swap x y) then (1 : ℝ) else 0) *ᵥ f) =
        ∑ A : Config G, f A * (f A - f (A.image (Equiv.swap x y))) := by
      simp only [dotProduct, hperm, ← Finset.sum_sub_distrib, mul_sub]
    rw [h1]
    have h2 : ∑ A : Config G, (f (A.image (Equiv.swap x y)) - f A) ^ 2 =
        2 * ∑ A : Config G, f A * (f A - f (A.image (Equiv.swap x y))) := by
      have ha : ∑ A : Config G, (f (A.image (Equiv.swap x y)) - f A) ^ 2 =
          ∑ A : Config G, f (A.image (Equiv.swap x y)) ^ 2 -
          2 * ∑ A : Config G, f A * f (A.image (Equiv.swap x y)) +
          ∑ A : Config G, f A ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hb : ∑ A : Config G, f A * (f A - f (A.image (Equiv.swap x y))) =
          ∑ A : Config G, f A ^ 2 -
          ∑ A : Config G, f A * f (A.image (Equiv.swap x y)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [ha, hsq, hb]; ring
    rw [h2]; ring
  · simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring

noncomputable def grandLin (G : Board) (K : X G → X G → ℝ) (b : ℝ) :
    EuclideanSpace ℝ (Config G) →ₗ[ℝ] EuclideanSpace ℝ (Config G) :=
  Matrix.toEuclideanLin (grandMatOp G K b)

lemma grandLin_isSymmetric (G : Board) (K : X G → X G → ℝ) (b : ℝ) :
    (grandLin G K b).IsSymmetric := by
  intro u v
  change inner ℝ (Matrix.toEuclideanLin (grandMatOp G K b) u) v =
    inner ℝ u (Matrix.toEuclideanLin (grandMatOp G K b) v)
  have hinner : ∀ a b : EuclideanSpace ℝ (Config G), inner ℝ a b = dotProduct a.ofLp b.ofLp :=
    fun a b => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner, hinner]
  change dotProduct (grandMatOp G K b *ᵥ u.ofLp) v.ofLp =
    dotProduct u.ofLp (grandMatOp G K b *ᵥ v.ofLp)
  have hT : (grandMatOp G K b)ᵀ = grandMatOp G K b := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using grandMatOp_isHermitian G K b
  rw [dotProduct_comm _ v.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

private lemma on_euc_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ κ)) (i : ι) :
    ∑ x : κ, (b i).ofLp x ^ 2 = 1 := by
  have h : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

private lemma on_euc_dot_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ κ)) (i : ι) :
    dotProduct (b i).ofLp (b i).ofLp = 1 := by
  unfold dotProduct; simpa only [sq] using on_euc_norm_sq b i

private lemma euc_sum_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ κ)) (f : κ → ℝ) :
    ∑ i : ι, (dotProduct f (b i).ofLp) ^ 2 = ∑ x : κ, f x ^ 2 := by
  have h := b.sum_sq_inner_right (WithLp.toLp 2 f)
  have hinner : ∀ i, inner ℝ (WithLp.toLp 2 f) (b i) = dotProduct f (b i).ofLp := fun i => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hsum : ∑ i : ι, (dotProduct f (b i).ofLp) ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 :=
    (Finset.sum_congr rfl fun i _ => by rw [← hinner i, real_inner_comm]).trans h
  rw [hsum, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun x _ => by simp only [Real.norm_eq_abs, sq_abs]

private noncomputable def configEquivIdx (G : Board) :
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Config G))) ≃ Config G :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_euclideanSpace])

noncomputable def grandBasis (G : Board) (K : X G → X G → ℝ) (b : ℝ) :
    OrthonormalBasis (Config G) ℝ (EuclideanSpace ℝ (Config G)) :=
  ((grandLin_isSymmetric G K b).eigenvectorBasis rfl).reindex (configEquivIdx G)

noncomputable def grandEval (G : Board) (K : X G → X G → ℝ) (b : ℝ) : Config G → ℝ :=
  fun i => (grandLin_isSymmetric G K b).eigenvalues rfl ((configEquivIdx G).symm i)

lemma grandBasis_eig (G : Board) (K : X G → X G → ℝ) (b : ℝ) (i : Config G) :
    grandMatOp G K b *ᵥ (grandBasis G K b i).ofLp = grandEval G K b i • (grandBasis G K b i).ofLp := by
  have h := (grandLin_isSymmetric G K b).apply_eigenvectorBasis rfl ((configEquivIdx G).symm i)
  have h' : (grandLin G K b) (grandBasis G K b i) = grandEval G K b i • grandBasis G K b i := by
    simpa only [grandBasis, grandEval, OrthonormalBasis.reindex_apply, RCLike.ofReal_real_eq_id, id_eq] using h
  exact congrArg WithLp.ofLp h'

lemma grandForm_expand (G : Board) (K : X G → X G → ℝ) (b : ℝ) (f : Config G → ℝ) :
    ∑ i : Config G, grandEval G K b i * (dotProduct f (grandBasis G K b i).ofLp) ^ 2 =
      grandForm G K b f := by
  have hdot : ∀ u v : EuclideanSpace ℝ (Config G), inner ℝ u v = dotProduct u.ofLp v.ofLp :=
    fun u v => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  let fE : EuclideanSpace ℝ (Config G) := WithLp.toLp 2 f
  have hexp := (grandBasis G K b).sum_repr' fE
  have h := congrArg (fun w => inner ℝ fE (grandLin G K b w)) hexp
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right] at h
  have hl : ∀ i, inner ℝ fE (grandLin G K b (grandBasis G K b i)) =
      grandEval G K b i * dotProduct f (grandBasis G K b i).ofLp := fun i => by
    rw [hdot]; change dotProduct f (grandMatOp G K b *ᵥ (grandBasis G K b i).ofLp) = _
    rw [grandBasis_eig, dotProduct_smul, smul_eq_mul]
  have hR : inner ℝ fE (grandLin G K b fE) = dotProduct f (grandMatOp G K b *ᵥ f) := hdot _ _
  rw [hR] at h
  have hsum : ∑ i, inner ℝ (grandBasis G K b i) fE * inner ℝ fE (grandLin G K b (grandBasis G K b i)) =
      ∑ i, grandEval G K b i * (dotProduct f (grandBasis G K b i).ofLp) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      rw [hl i, hdot, dotProduct_comm (grandBasis G K b i).ofLp f]; ring
  have hpull : ∑ i, inner ℝ fE (inner ℝ (grandBasis G K b i) fE • grandLin G K b (grandBasis G K b i)) =
      ∑ i, inner ℝ (grandBasis G K b i) fE * inner ℝ fE (grandLin G K b (grandBasis G K b i)) :=
    Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  rw [← grandMatOp_quad, ← h, ← hsum, ← hpull]

/-- Grand-canonical trace `Tr exp(-(opMat G K + b N))`. -/
noncomputable def grandMat (G : Board) (K : X G → X G → ℝ) (b : ℝ) : ℝ :=
  ∑ i : Config G, Real.exp (-grandEval G K b i)

lemma grandMat_pos (G : Board) (K : X G → X G → ℝ) (b : ℝ) : 0 < grandMat G K b :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma grandMat_transport {A G : Board} (e : X A ≃ X G) {KA : X A → X A → ℝ} {KG : X G → X G → ℝ}
    (b : ℝ) (hdom : ∀ x y : X A, x ≠ y → KA x y ≤ KG (e x) (e y)) :
    grandMat G KG b ≤ grandMat A KA b := by
  let bG := grandBasis G KG b
  let bA := grandBasis A KA b
  let eC : Config A ≃ Config G := e.finsetCongr
  let p_mat : Config G → Config A → ℝ := fun i j => (dotProduct ((bG i).ofLp ∘ eC) (bA j).ofLp) ^ 2
  have hdot : ∀ u v : EuclideanSpace ℝ (Config A), inner ℝ u v = dotProduct u.ofLp v.ofLp :=
    fun u v => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hdotG : ∀ u v : EuclideanSpace ℝ (Config G), inner ℝ u v = dotProduct u.ofLp v.ofLp :=
    fun u v => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have htd : ∀ (f : Config G → ℝ) (g : Config A → ℝ),
      dotProduct (f ∘ eC) g = dotProduct (g ∘ eC.symm) f := fun f g =>
    Fintype.sum_equiv eC _ _ fun C => by simp [mul_comm]
  have htn : ∀ f : Config G → ℝ, dotProduct (f ∘ eC) (f ∘ eC) = dotProduct f f :=
    fun f => Equiv.sum_comp eC fun C => f C * f C
  have hI : ∀ j, ∑ i, p_mat i j = 1 := fun j => by
    calc ∑ i, p_mat i j
        = ∑ i, (dotProduct ((bA j).ofLp ∘ eC.symm) (bG i).ofLp) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by dsimp [p_mat]; rw [htd (bG i).ofLp (bA j).ofLp]
      _ = ∑ D, ((bA j).ofLp (eC.symm D)) ^ 2 := euc_sum_sq_eq bG ((bA j).ofLp ∘ eC.symm)
      _ = ∑ C, ((bA j).ofLp C) ^ 2 := Equiv.sum_comp eC.symm fun C => ((bA j).ofLp C) ^ 2
      _ = 1 := on_euc_norm_sq bA j
  have hJ : ∀ i, ∑ j, p_mat i j = 1 := fun i => by
    calc ∑ j, p_mat i j
        = ∑ C, ((bG i).ofLp (eC C)) ^ 2 := euc_sum_sq_eq bA ((bG i).ofLp ∘ eC)
      _ = ∑ D, ((bG i).ofLp D) ^ 2 := Equiv.sum_comp eC fun D => ((bG i).ofLp D) ^ 2
      _ = 1 := on_euc_norm_sq bG i
  refine scalar_trace_le (grandEval G KG b) (grandEval A KA b) p_mat (fun _ _ => sq_nonneg _) hI hJ ?_
  intro i
  rw [grandForm_expand A KA b ((bG i).ofLp ∘ eC)]
  have hG : grandEval G KG b i = grandForm G KG b (bG i).ofLp := by
    rw [← grandMatOp_quad, grandBasis_eig, dotProduct_smul, smul_eq_mul, on_euc_dot_self bG i, mul_one]
  rw [hG]; unfold grandForm
  have hcard : ∑ C : Config A, (C.card : ℝ) * ((bG i).ofLp (eC C)) ^ 2 =
      ∑ D : Config G, (D.card : ℝ) * ((bG i).ofLp D) ^ 2 :=
    Fintype.sum_equiv eC _ _ fun C => by simp [eC]
  rw [show (∑ C : Config A, (C.card : ℝ) * (((bG i).ofLp ∘ eC) C) ^ 2) =
    ∑ D : Config G, (D.card : ℝ) * ((bG i).ofLp D) ^ 2 from hcard]
  have hterm : ∑ x : X A, ∑ y : X A, KA x y *
        ∑ C : Config A, ((bG i).ofLp (eC (C.image (Equiv.swap x y))) - (bG i).ofLp (eC C)) ^ 2 ≤
      ∑ u : X G, ∑ v : X G, KG u v *
        ∑ D : Config G, ((bG i).ofLp (D.image (Equiv.swap u v)) - (bG i).ofLp D) ^ 2 := by
    conv_rhs => rw [← Equiv.sum_comp e]; arg 2; ext x; rw [← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hsq : ∑ C : Config A, ((bG i).ofLp (eC (C.image (Equiv.swap x y))) - (bG i).ofLp (eC C)) ^ 2 =
        ∑ D : Config G, ((bG i).ofLp (D.image (Equiv.swap (e x) (e y))) - (bG i).ofLp D) ^ 2 :=
      Fintype.sum_equiv eC _ _ fun C => by
        have hset : eC (C.image (Equiv.swap x y)) = (eC C).image (Equiv.swap (e x) (e y)) := by
          ext z; simp only [eC, Equiv.finsetCongr_apply, Finset.mem_map, Finset.mem_image,
            Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
            refine ⟨e a, ⟨a, ha, rfl⟩, ?_⟩
            by_cases hax : a = x
            · subst hax; simp
            · by_cases hay : a = y
              · subst hay; simp
              · simp [Equiv.swap_apply_of_ne_of_ne hax hay,
                  Equiv.swap_apply_of_ne_of_ne (e.injective.ne hax) (e.injective.ne hay)]
          · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
            refine ⟨Equiv.swap x y a, ⟨a, ha, rfl⟩, ?_⟩
            by_cases hax : a = x
            · subst hax; simp
            · by_cases hay : a = y
              · subst hay; simp
              · simp [Equiv.swap_apply_of_ne_of_ne hax hay,
                  Equiv.swap_apply_of_ne_of_ne (e.injective.ne hax) (e.injective.ne hay)]
        rw [hset]
    rw [hsq]
    by_cases hxy : x = y
    · subst hxy
      have h0 : ∑ D : Config G, ((bG i).ofLp (D.image (Equiv.swap (e x) (e x))) - (bG i).ofLp D) ^ 2 = 0 := by
        simp [Equiv.swap_self]
      rw [h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hdom x y hxy) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [Function.comp_apply] at hterm ⊢
  linarith only [hterm]

private def configProdEquiv {G L B : Board} (e : X L ⊕ X B ≃ X G) :
    Config L × Config B ≃ Config G where
  toFun := fun ⟨A, C⟩ =>
    A.map ⟨fun x => e (.inl x), e.injective.comp Sum.inl_injective⟩ ∪
    C.map ⟨fun y => e (.inr y), e.injective.comp Sum.inr_injective⟩
  invFun := fun D =>
    (Finset.univ.filter fun x : X L => e (.inl x) ∈ D,
     Finset.univ.filter fun y : X B => e (.inr y) ∈ D)
  left_inv := fun ⟨A, C⟩ => by
    apply Prod.ext <;> ext x <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
    · constructor
      · rintro (⟨a, ha, he⟩ | ⟨c, _, he⟩)
        · have hax : a = x := Sum.inl_injective (e.injective he); exact hax ▸ ha
        · cases e.injective he
      · intro hx; exact Or.inl ⟨x, hx, rfl⟩
    · constructor
      · rintro (⟨a, _, he⟩ | ⟨c, hc, he⟩)
        · cases e.injective he
        · have hcx : c = x := Sum.inr_injective (e.injective he); exact hcx ▸ hc
      · intro hx; exact Or.inr ⟨x, hx, rfl⟩
  right_inv := fun D => by
    ext z
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩) <;> assumption
    · intro hz
      rcases h : e.symm z with a | c
      · left; exact ⟨a, by simpa [← h] using hz, by rw [← h, Equiv.apply_symm_apply]⟩
      · right; exact ⟨c, by simpa [← h] using hz, by rw [← h, Equiv.apply_symm_apply]⟩

private lemma configProd_swapL {G L B : Board} (e : X L ⊕ X B ≃ X G)
    (x y : X L) (A : Config L) (C : Config B) :
    (configProdEquiv e (A, C)).image (Equiv.swap (e (.inl x)) (e (.inl y))) =
      configProdEquiv e (A.image (Equiv.swap x y), C) := by
  ext z; simp only [configProdEquiv, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_union,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩, rfl⟩
    · left; refine ⟨Equiv.swap x y a, ⟨a, ha, rfl⟩, ?_⟩
      by_cases hax : a = x
      · subst hax; simp
      · by_cases hay : a = y
        · subst hay; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hax hay,
            Equiv.swap_apply_of_ne_of_ne (e.injective.ne (Sum.inl_injective.ne hax))
              (e.injective.ne (Sum.inl_injective.ne hay))]
    · right; exact ⟨c, hc, (Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by simp)) (e.injective.ne (by simp))).symm⟩
  · rintro (⟨a', ⟨a, ha, rfl⟩, rfl⟩ | ⟨c, hc, rfl⟩)
    · refine ⟨e (.inl a), Or.inl ⟨a, ha, rfl⟩, ?_⟩
      by_cases hax : a = x
      · subst hax; simp
      · by_cases hay : a = y
        · subst hay; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hax hay,
            Equiv.swap_apply_of_ne_of_ne (e.injective.ne (Sum.inl_injective.ne hax))
              (e.injective.ne (Sum.inl_injective.ne hay))]
    · exact ⟨e (.inr c), Or.inr ⟨c, hc, rfl⟩,
        Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by simp)) (e.injective.ne (by simp))⟩

private lemma configProd_swapR {G L B : Board} (e : X L ⊕ X B ≃ X G)
    (x y : X B) (A : Config L) (C : Config B) :
    (configProdEquiv e (A, C)).image (Equiv.swap (e (.inr x)) (e (.inr y))) =
      configProdEquiv e (A, C.image (Equiv.swap x y)) := by
  ext z; simp only [configProdEquiv, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_union,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩, rfl⟩
    · left; exact ⟨a, ha, (Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by simp)) (e.injective.ne (by simp))).symm⟩
    · right; refine ⟨Equiv.swap x y c, ⟨c, hc, rfl⟩, ?_⟩
      by_cases hcx : c = x
      · subst hcx; simp
      · by_cases hcy : c = y
        · subst hcy; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hcx hcy,
            Equiv.swap_apply_of_ne_of_ne (e.injective.ne (Sum.inr_injective.ne hcx))
              (e.injective.ne (Sum.inr_injective.ne hcy))]
  · rintro (⟨a, ha, rfl⟩ | ⟨c', ⟨c, hc, rfl⟩, rfl⟩)
    · exact ⟨e (.inl a), Or.inl ⟨a, ha, rfl⟩,
        Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by simp)) (e.injective.ne (by simp))⟩
    · refine ⟨e (.inr c), Or.inr ⟨c, hc, rfl⟩, ?_⟩
      by_cases hcx : c = x
      · subst hcx; simp
      · by_cases hcy : c = y
        · subst hcy; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hcx hcy,
            Equiv.swap_apply_of_ne_of_ne (e.injective.ne (Sum.inr_injective.ne hcx))
              (e.injective.ne (Sum.inr_injective.ne hcy))]

private lemma configProd_card {G L B : Board} (e : X L ⊕ X B ≃ X G)
    (A : Config L) (C : Config B) :
    (configProdEquiv e (A, C)).card = A.card + C.card := by
  change (A.map _ ∪ C.map _).card = A.card + C.card
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨c, _, he⟩ := Finset.mem_map.mp h2
    cases e.injective he), Finset.card_map, Finset.card_map]

private lemma grandForm_split_le {G L B : Board} (e : X L ⊕ X B ≃ X G)
    {KG : X G → X G → ℝ} {KL : X L → X L → ℝ} {KB : X B → X B → ℝ} (b : ℝ)
    (hL : ∀ x y : X L, x ≠ y → KL x y ≤ KG (e (.inl x)) (e (.inl y)))
    (hB : ∀ x y : X B, x ≠ y → KB x y ≤ KG (e (.inr x)) (e (.inr y)))
    (hcross1 : ∀ (x : X L) (y : X B), 0 ≤ KG (e (.inl x)) (e (.inr y)))
    (hcross2 : ∀ (x : X B) (y : X L), 0 ≤ KG (e (.inr x)) (e (.inl y)))
    (g : Config G → ℝ) :
    ∑ C : Config B, grandForm L KL b (fun A => g (configProdEquiv e (A, C))) +
      ∑ A : Config L, grandForm B KB b (fun C => g (configProdEquiv e (A, C))) ≤
      grandForm G KG b g := by
  let eC := configProdEquiv e
  let f : Config L × Config B → ℝ := fun ac => g (eC ac)
  unfold grandForm
  have hcard_eq : ∑ C : Config B, b * ∑ A : Config L, (A.card : ℝ) * f (A, C) ^ 2 +
        ∑ A : Config L, b * ∑ C : Config B, (C.card : ℝ) * f (A, C) ^ 2 =
      b * ∑ D : Config G, (D.card : ℝ) * g D ^ 2 := by
    simp_rw [← Finset.mul_sum, ← mul_add]
    congr 1; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun C _ => ?_
    dsimp [f, eC]; rw [configProd_card e A C, Nat.cast_add]; ring
  have hLL : ∑ C : Config B, ∑ x : X L, ∑ y : X L, KL x y *
        ∑ A : Config L, (f (A.image (Equiv.swap x y), C) - f (A, C)) ^ 2 ≤
      ∑ x : X L, ∑ y : X L, KG (e (.inl x)) (e (.inl y)) *
        ∑ D : Config G, (g (D.image (Equiv.swap (e (.inl x)) (e (.inl y)))) - g D) ^ 2 := by
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.mul_sum]
    have hsq : ∑ C : Config B, ∑ A : Config L, (f (A.image (Equiv.swap x y), C) - f (A, C)) ^ 2 =
        ∑ D : Config G, (g (D.image (Equiv.swap (e (.inl x)) (e (.inl y)))) - g D) ^ 2 := by
      rw [Finset.sum_comm, ← Equiv.sum_comp eC, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by
        dsimp [f, eC]; rw [configProd_swapL e x y A C]
    rw [hsq]
    by_cases hxy : x = y
    · subst hxy; simp [Equiv.swap_self]
    · exact mul_le_mul_of_nonneg_right (hL x y hxy) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hBB : ∑ A : Config L, ∑ x : X B, ∑ y : X B, KB x y *
        ∑ C : Config B, (f (A, C.image (Equiv.swap x y)) - f (A, C)) ^ 2 ≤
      ∑ x : X B, ∑ y : X B, KG (e (.inr x)) (e (.inr y)) *
        ∑ D : Config G, (g (D.image (Equiv.swap (e (.inr x)) (e (.inr y)))) - g D) ^ 2 := by
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.mul_sum]
    have hsq : ∑ A : Config L, ∑ C : Config B, (f (A, C.image (Equiv.swap x y)) - f (A, C)) ^ 2 =
        ∑ D : Config G, (g (D.image (Equiv.swap (e (.inr x)) (e (.inr y)))) - g D) ^ 2 := by
      rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by
        dsimp [f, eC]; rw [configProd_swapR e x y A C]
    rw [hsq]
    by_cases hxy : x = y
    · subst hxy; simp [Equiv.swap_self]
    · exact mul_le_mul_of_nonneg_right (hB x y hxy) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hkin : ∑ C : Config B, (1 / 4 : ℝ) * ∑ x : X L, ∑ y : X L, KL x y *
          ∑ A : Config L, (f (A.image (Equiv.swap x y), C) - f (A, C)) ^ 2 +
        ∑ A : Config L, (1 / 4 : ℝ) * ∑ x : X B, ∑ y : X B, KB x y *
          ∑ C : Config B, (f (A, C.image (Equiv.swap x y)) - f (A, C)) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ u : X G, ∑ v : X G, KG u v *
          ∑ D : Config G, (g (D.image (Equiv.swap u v)) - g D) ^ 2 := by
    conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp_rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hc1 : 0 ≤ ∑ x : X L, ∑ y : X B, KG (e (.inl x)) (e (.inr y)) *
        ∑ D : Config G, (g (D.image (Equiv.swap (e (.inl x)) (e (.inr y)))) - g D) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hcross1 x y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hc2 : 0 ≤ ∑ x : X B, ∑ y : X L, KG (e (.inr x)) (e (.inl y)) *
        ∑ D : Config G, (g (D.image (Equiv.swap (e (.inr x)) (e (.inl y)))) - g D) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hcross2 x y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith only [hLL, hBB, hc1, hc2]
  simp_rw [Finset.sum_add_distrib]
  linarith only [hkin, hcard_eq]

private lemma tensor_trace_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eC : α × β ≃ γ)
    (bG : OrthonormalBasis γ ℝ (EuclideanSpace ℝ γ))
    (bL : OrthonormalBasis α ℝ (EuclideanSpace ℝ α))
    (bB : OrthonormalBasis β ℝ (EuclideanSpace ℝ β))
    (μG : γ → ℝ) (μL : α → ℝ) (μB : β → ℝ)
    (QL : (α → ℝ) → ℝ) (QB : (β → ℝ) → ℝ) (QG : (γ → ℝ) → ℝ)
    (hG_eq : ∀ k, μG k = QG (bG k).ofLp)
    (hL_exp : ∀ f, QL f = ∑ i, μL i * (dotProduct f (bL i).ofLp) ^ 2)
    (hB_exp : ∀ f, QB f = ∑ j, μB j * (dotProduct f (bB j).ofLp) ^ 2)
    (hform : ∀ g : γ → ℝ,
      ∑ C : β, QL (fun A => g (eC (A, C))) + ∑ A : α, QB (fun C => g (eC (A, C))) ≤ QG g) :
    ∑ k, Real.exp (-μG k) ≤ (∑ i, Real.exp (-μL i)) * (∑ j, Real.exp (-μB j)) := by
  let pairB : α × β → α × β → ℝ := fun ⟨i, j⟩ ⟨A, C⟩ => (bL i).ofLp A * (bB j).ofLp C
  let p_mat : γ → α × β → ℝ := fun k ij => (dotProduct ((bG k).ofLp ∘ eC) (pairB ij)) ^ 2
  have hsum_pair : ∑ ij : α × β, Real.exp (-(μL ij.1 + μB ij.2)) =
      (∑ i, Real.exp (-μL i)) * (∑ j, Real.exp (-μB j)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [neg_add, Real.exp_add, Finset.mul_sum]
  have hrow : ∀ (f : α × β → ℝ) (i : α) (j : β),
      dotProduct f (pairB (i, j)) =
        dotProduct (fun C => dotProduct (fun A => f (A, C)) (bL i).ofLp) (bB j).ofLp := by
    intro f i j; simp only [dotProduct, Fintype.sum_prod_type, pairB, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hcol : ∀ (f : α × β → ℝ) (i : α) (j : β),
      dotProduct f (pairB (i, j)) =
        dotProduct (fun A => dotProduct (fun C => f (A, C)) (bB j).ofLp) (bL i).ofLp := by
    intro f i j; simp only [dotProduct, Fintype.sum_prod_type, pairB, Finset.sum_mul]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring
  have hpars : ∀ f : α × β → ℝ, ∑ ij : α × β, dotProduct f (pairB ij) ^ 2 = ∑ ac, f ac ^ 2 := by
    intro f; rw [Fintype.sum_prod_type]
    have h1 : ∀ i : α, ∑ j : β, dotProduct f (pairB (i, j)) ^ 2 =
        ∑ C : β, (dotProduct (fun A => f (A, C)) (bL i).ofLp) ^ 2 := fun i => by
      simp_rw [hrow f i]
      exact euc_sum_sq_eq bB (fun C => dotProduct (fun A => f (A, C)) (bL i).ofLp)
    simp_rw [h1]; rw [Finset.sum_comm]
    simp_rw [show ∀ C : β, ∑ i : α, (dotProduct (fun A => f (A, C)) (bL i).ofLp) ^ 2 =
        ∑ A : α, (f (A, C)) ^ 2 from fun C => euc_sum_sq_eq bL (fun A => f (A, C))]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  have hI : ∀ ij, ∑ k, p_mat k ij = 1 := fun ⟨i, j⟩ => by
    have htd : ∀ k, dotProduct ((bG k).ofLp ∘ eC) (pairB (i, j)) =
        dotProduct (pairB (i, j) ∘ eC.symm) (bG k).ofLp := fun k =>
      Fintype.sum_equiv eC _ _ fun ac => by
        change (bG k).ofLp (eC ac) * pairB (i, j) ac = pairB (i, j) (eC.symm (eC ac)) * (bG k).ofLp (eC ac)
        rw [Equiv.symm_apply_apply, mul_comm]
    calc ∑ k, p_mat k (i, j)
        = ∑ k, (dotProduct (pairB (i, j) ∘ eC.symm) (bG k).ofLp) ^ 2 :=
            Finset.sum_congr rfl fun k _ => by dsimp [p_mat]; rw [htd k]
      _ = ∑ D, (pairB (i, j) (eC.symm D)) ^ 2 := euc_sum_sq_eq bG _
      _ = ∑ AC, (pairB (i, j) AC) ^ 2 := Equiv.sum_comp eC.symm fun AC => (pairB (i, j) AC) ^ 2
      _ = (∑ A, ((bL i).ofLp A) ^ 2) * (∑ C, ((bB j).ofLp C) ^ 2) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            exact Finset.sum_congr rfl fun A _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by dsimp [pairB]; ring
      _ = 1 := by rw [on_euc_norm_sq bL i, on_euc_norm_sq bB j, mul_one]
  have hJ : ∀ k, ∑ ij, p_mat k ij = 1 := fun k => by
    calc ∑ ij, p_mat k ij
        = ∑ ac, ((bG k).ofLp (eC ac)) ^ 2 := hpars ((bG k).ofLp ∘ eC)
      _ = ∑ D, ((bG k).ofLp D) ^ 2 := Equiv.sum_comp eC fun D => ((bG k).ofLp D) ^ 2
      _ = 1 := on_euc_norm_sq bG k
  rw [← hsum_pair]
  calc ∑ k : γ, Real.exp (-μG k)
      ≤ ∑ k : γ, ∑ ij : α × β, p_mat k ij * Real.exp (-(μL ij.1 + μB ij.2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        let f : α × β → ℝ := (bG k).ofLp ∘ eC
        have hsplit : ∑ ij : α × β, (μL ij.1 + μB ij.2) * p_mat k ij =
            ∑ C : β, QL (fun A => f (A, C)) + ∑ A : α, QB (fun C => f (A, C)) := by
          have hpm : ∀ i j, p_mat k (i, j) = (dotProduct f (pairB (i, j))) ^ 2 := fun _ _ => rfl
          simp_rw [add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type, hpm]
          congr 1
          · simp_rw [hrow f]
            have h1 : ∀ i : α, ∑ j : β, μL i *
                  (dotProduct (fun C => dotProduct (fun A => f (A, C)) (bL i).ofLp) (bB j).ofLp) ^ 2 =
                μL i * ∑ C : β, (dotProduct (fun A => f (A, C)) (bL i).ofLp) ^ 2 :=
              fun i => by rw [← Finset.mul_sum, euc_sum_sq_eq bB]
            simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun C _ => (hL_exp (fun A => f (A, C))).symm
          · rw [Finset.sum_comm]; simp_rw [hcol f]
            have h1 : ∀ j : β, ∑ i : α, μB j *
                  (dotProduct (fun A => dotProduct (fun C => f (A, C)) (bB j).ofLp) (bL i).ofLp) ^ 2 =
                μB j * ∑ A : α, (dotProduct (fun C => f (A, C)) (bB j).ofLp) ^ 2 :=
              fun j => by rw [← Finset.mul_sum, euc_sum_sq_eq bL]
            simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun A _ => (hB_exp (fun C => f (A, C))).symm
        have he : ∑ ij : α × β, (μL ij.1 + μB ij.2) * p_mat k ij ≤ μG k := by
          rw [hsplit, hG_eq k]; exact hform (bG k).ofLp
        have hneg : -μG k ≤ ∑ ij : α × β, p_mat k ij * (-(μL ij.1 + μB ij.2)) := by
          have heq : ∑ ij : α × β, p_mat k ij * (-(μL ij.1 + μB ij.2)) =
              -(∑ ij : α × β, (μL ij.1 + μB ij.2) * p_mat k ij) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [heq]; linarith only [he]
        have hcvx := convexOn_exp.map_sum_le (t := Finset.univ) (w := p_mat k)
          (p := fun ij : α × β => -(μL ij.1 + μB ij.2))
          (fun ij _ => sq_nonneg _) (hJ k) (fun _ _ => Set.mem_univ _)
        exact (Real.exp_le_exp.mpr hneg).trans (by simpa only [smul_eq_mul] using hcvx)
    _ = ∑ ij : α × β, Real.exp (-(μL ij.1 + μB ij.2)) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hI, one_mul]

lemma grandMat_split {G L B : Board} (e : X L ⊕ X B ≃ X G)
    {KG : X G → X G → ℝ} {KL : X L → X L → ℝ} {KB : X B → X B → ℝ} (b : ℝ)
    (hL : ∀ x y : X L, x ≠ y → KL x y ≤ KG (e (.inl x)) (e (.inl y)))
    (hB : ∀ x y : X B, x ≠ y → KB x y ≤ KG (e (.inr x)) (e (.inr y)))
    (hcross1 : ∀ (x : X L) (y : X B), 0 ≤ KG (e (.inl x)) (e (.inr y)))
    (hcross2 : ∀ (x : X B) (y : X L), 0 ≤ KG (e (.inr x)) (e (.inl y))) :
    grandMat G KG b ≤ grandMat L KL b * grandMat B KB b :=
  tensor_trace_le (configProdEquiv e) (grandBasis G KG b) (grandBasis L KL b) (grandBasis B KB b)
    (grandEval G KG b) (grandEval L KL b) (grandEval B KB b)
    (grandForm L KL b) (grandForm B KB b) (grandForm G KG b)
    (fun k => by
      rw [← grandMatOp_quad, grandBasis_eig, dotProduct_smul, smul_eq_mul,
        on_euc_dot_self (grandBasis G KG b) k, mul_one])
    (fun f => (grandForm_expand L KL b f).symm) (fun f => (grandForm_expand B KB b f).symm)
    (grandForm_split_le e b hL hB hcross1 hcross2)

/-- `topZMat G K b ≤ grandMat G K b` since `KSub G p` embeds orthogonally into `Config G`. -/
lemma topZMat_le_grandMat (G : Board) (K : X G → X G → ℝ) (b : ℝ) :
    topZMat G K b ≤ grandMat G K b := by
  let I := Σ p : Fin (V G / 2 + 1), Fin (kDim G p.val)
  let emb : I → Config G → ℝ := fun ⟨p, i⟩ A =>
    if h : A.card = p.val then (kerBasisK G K p.val i).1.ofLp ⟨A, h⟩ else 0
  let ev : I → ℝ := fun ⟨p, i⟩ => kerEvalK G K p.val i + b * (p.val : ℝ)
  let bG := grandBasis G K b
  have hdotG : ∀ u v : EuclideanSpace ℝ (Config G), inner ℝ u v = dotProduct u.ofLp v.ofLp :=
    fun u v => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hemb_on : ∀ a b' : I, dotProduct (emb a) (emb b') = if a = b' then 1 else 0 := by
    rintro ⟨p1, i1⟩ ⟨p2, i2⟩
    by_cases hp : p1 = p2
    · subst hp
      simp only [dotProduct, emb]
      have hs : ∑ A : Config G, (if h : A.card = p1.val then (kerBasisK G K p1.val i1).1.ofLp ⟨A, h⟩ else 0) *
            (if h : A.card = p1.val then (kerBasisK G K p1.val i2).1.ofLp ⟨A, h⟩ else 0) =
          dotProduct (kerBasisK G K p1.val i1).1.ofLp (kerBasisK G K p1.val i2).1.ofLp := by
        unfold dotProduct
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config G => A.card = p1.val))
          (fun A _ hna => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hna; simp [hna])]
        refine (Finset.sum_bij (fun (A : HSec G p1.val) _ => A.1)
          (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun ⟨A, hA⟩ _ => by simp [hA])).symm
      rw [hs]
      have horth := orthonormal_iff_ite.mp (kerBasisK G K p1.val).orthonormal i1 i2
      have hdot : inner ℝ (kerBasisK G K p1.val i1) (kerBasisK G K p1.val i2) =
          dotProduct (kerBasisK G K p1.val i1).1.ofLp (kerBasisK G K p1.val i2).1.ofLp := by
        change inner ℝ (kerBasisK G K p1.val i1).1 (kerBasisK G K p1.val i2).1 = _
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [← hdot, horth]
      by_cases hi : i1 = i2
      · subst hi; simp
      · rw [ite_eq_right hi, ite_eq_right fun (h : (⟨p1, i1⟩ : I) = ⟨p1, i2⟩) => hi (eq_of_heq (Sigma.mk.inj h).2)]
    · rw [ite_eq_right (fun h => hp (congrArg Sigma.fst h))]
      refine Finset.sum_eq_zero fun A _ => ?_
      dsimp [emb]
      by_cases h1 : A.card = p1.val
      · have h2 : A.card ≠ p2.val := fun h2 => hp (Fin.ext (h1.symm.trans h2))
        rw [dite_eq_left h1, dite_eq_right h2, mul_zero]
      · rw [dite_eq_right h1, zero_mul]
  have hemb_eig : ∀ a : I, grandForm G K b (emb a) = ev a := by
    rintro ⟨p, i⟩
    unfold grandForm
    have hcard_swap : ∀ (x y : X G) (A : Config G), (A.image (Equiv.swap x y)).card = A.card :=
      fun x y A => Finset.card_image_of_injective _ (Equiv.swap x y).injective
    have h1 : (1 / 4 : ℝ) * ∑ x : X G, ∑ y : X G, K x y *
          ∑ A : Config G, (emb ⟨p, i⟩ (A.image (Equiv.swap x y)) - emb ⟨p, i⟩ A) ^ 2 =
        dotProduct (kerBasisK G K p.val i).1.ofLp (opMat G K p.val *ᵥ (kerBasisK G K p.val i).1.ofLp) := by
      rw [opMat_quad]; congr 1; refine Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_; congr 1
      have hsub : ∀ A : Config G, A.card ≠ p.val →
          (emb ⟨p, i⟩ (A.image (Equiv.swap x y)) - emb ⟨p, i⟩ A) ^ 2 = 0 := fun A hA => by
        dsimp [emb]; rw [dite_eq_right (by rwa [hcard_swap]), dite_eq_right hA]; norm_num
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config G => A.card = p.val))
        (fun A _ hna => hsub A (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hna; exact hna))]
      exact (Finset.sum_bij (fun (A : HSec G p.val) _ => A.1)
        (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨A, hA⟩ _ => by
          dsimp [emb]; rw [dite_eq_left (by rw [hcard_swap]; exact hA), dite_eq_left hA]; rfl)).symm
    have h2 : ∑ A : Config G, (A.card : ℝ) * (emb ⟨p, i⟩ A) ^ 2 = (p.val : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config G => A.card = p.val))
        (fun A _ hna => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hna
          dsimp [emb]; rw [dite_eq_right hna]; norm_num)]
      have hsub : ∀ A ∈ Finset.univ.filter (fun A : Config G => A.card = p.val),
          (A.card : ℝ) * (emb ⟨p, i⟩ A) ^ 2 = (p.val : ℝ) * (emb ⟨p, i⟩ A) ^ 2 := fun A hA => by
        rw [(Finset.mem_filter.mp hA).2]
      rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
      have hnorm : ∑ A ∈ Finset.univ.filter (fun A : Config G => A.card = p.val), (emb ⟨p, i⟩ A) ^ 2 = 1 := by
        have := hemb_on ⟨p, i⟩ ⟨p, i⟩
        rw [ite_eq_left rfl, dotProduct] at this
        have hsub0 : ∑ A : Config G, emb ⟨p, i⟩ A * emb ⟨p, i⟩ A =
            ∑ A ∈ Finset.univ.filter (fun A : Config G => A.card = p.val), emb ⟨p, i⟩ A * emb ⟨p, i⟩ A :=
          (Finset.sum_subset (Finset.subset_univ _) fun A _ hna => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hna
            dsimp [emb]; rw [dite_eq_right hna, mul_zero]).symm
        exact (Finset.sum_congr rfl fun _ _ => sq _).trans (hsub0.symm.trans this)
      rw [hnorm, mul_one]
    rw [h1, h2, kerBasisK_eig, dotProduct_smul, smul_eq_mul, kerBasisK_norm, mul_one]
  -- Apply Jensen on `emb a` expanded in `grandBasis G K b`!
  have hstep : ∀ a : I, Real.exp (-ev a) ≤
      ∑ j : Config G, (dotProduct (emb a) (bG j).ofLp) ^ 2 * Real.exp (-grandEval G K b j) := by
    intro a
    have hsum1 : ∑ j : Config G, (dotProduct (emb a) (bG j).ofLp) ^ 2 = 1 := by
      rw [euc_sum_sq_eq bG (emb a)]
      have := hemb_on a a; rw [ite_eq_left rfl, dotProduct] at this
      simpa only [sq] using this
    have havg : -ev a ≤ ∑ j : Config G, (dotProduct (emb a) (bG j).ofLp) ^ 2 * (-grandEval G K b j) := by
      rw [← hemb_eig a, ← grandForm_expand G K b (emb a)]
      simp_rw [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)
    exact (Real.exp_le_exp.mpr havg).trans
      (convexOn_exp.map_sum_le (fun _ _ => sq_nonneg _) hsum1 (fun _ _ => Set.mem_univ _))
  have hcol : ∀ j : Config G, ∑ a : I, (dotProduct (emb a) (bG j).ofLp) ^ 2 ≤ 1 := by
    intro j
    have hvec_norm : dotProduct (bG j).ofLp (bG j).ofLp = 1 := on_euc_dot_self bG j
    set r : Config G → ℝ := (bG j).ofLp - ∑ a : I, dotProduct (emb a) (bG j).ofLp • emb a
    have hr_nn : 0 ≤ dotProduct r r := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hcross : ∀ a : I, dotProduct (emb a) (∑ c : I, dotProduct (emb c) (bG j).ofLp • emb c) =
        dotProduct (emb a) (bG j).ofLp := fun a => by
      rw [dotProduct_sum]; rw [Finset.sum_eq_single a]
      · rw [dotProduct_smul, smul_eq_mul, hemb_on a a, ite_eq_left rfl, mul_one]
      · intro c _ hne; rw [dotProduct_smul, smul_eq_mul, hemb_on a c, ite_eq_right (Ne.symm hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hss : dotProduct (∑ a : I, dotProduct (emb a) (bG j).ofLp • emb a)
        (∑ c : I, dotProduct (emb c) (bG j).ofLp • emb c) =
        ∑ a : I, (dotProduct (emb a) (bG j).ofLp) ^ 2 := by
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_dotProduct, smul_eq_mul, hcross a, sq]
    have hsr : dotProduct (bG j).ofLp (∑ a : I, dotProduct (emb a) (bG j).ofLp • emb a) =
        ∑ a : I, (dotProduct (emb a) (bG j).ofLp) ^ 2 := by
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (bG j).ofLp, sq]
    have hexp : dotProduct r r = dotProduct (bG j).ofLp (bG j).ofLp - ∑ a : I, (dotProduct (emb a) (bG j).ofLp) ^ 2 := by
      dsimp [r]; rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hss, hsr]
      have hsr' : dotProduct (∑ a : I, dotProduct (emb a) (bG j).ofLp • emb a) (bG j).ofLp =
          ∑ a : I, (dotProduct (emb a) (bG j).ofLp) ^ 2 := by rw [dotProduct_comm, hsr]
      rw [hsr']; ring
    linarith only [hr_nn, hexp, hvec_norm]
  calc topZMat G K b
      = ∑ a : I, Real.exp (-ev a) := by
        unfold topZMat kerSpTrace
        rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_add]; congr 1; dsimp [ev]; ring
    _ ≤ ∑ a : I, ∑ j : Config G, (dotProduct (emb a) (bG j).ofLp) ^ 2 * Real.exp (-grandEval G K b j) :=
        Finset.sum_le_sum fun a _ => hstep a
    _ = ∑ j : Config G, (∑ a : I, (dotProduct (emb a) (bG j).ofLp) ^ 2) * Real.exp (-grandEval G K b j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Config G, Real.exp (-grandEval G K b j) :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (Real.exp_pos _).le (hcol j)

private lemma trace_pow_eq_of_basis {α K : Type} [Fintype α] [DecidableEq α]
    [Fintype K] [DecidableEq K] (M : Matrix α α ℝ)
    (b : Module.Basis K ℝ (α → ℝ)) (μ : K → ℝ) (hb : ∀ k, M *ᵥ b k = μ k • b k) (n : ℕ) :
    (M ^ n).trace = ∑ k : K, μ k ^ n := by
  let P : Matrix α K ℝ := fun A k => b k A
  let Q : Matrix K α ℝ := fun k A => (b.repr (Pi.single A 1)) k
  have hQP : Q * P = 1 := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ A : α, b k₂ A • (Pi.single A (1 : ℝ) : α → ℝ) = b k₂ := by
      ext B; simp [Finset.sum_apply, Pi.single_apply]
    have he : ∑ A : α, Q k₁ A * P A k₂ = b.repr (∑ A : α, b k₂ A • Pi.single A 1) k₁ := by
      rw [map_sum]
      change ∑ A : α, Q k₁ A * P A k₂ = (∑ A : α, b.repr (b k₂ A • Pi.single A 1)) k₁
      rw [show ∀ (s : Finset α) (f : α → K →₀ ℝ), (∑ A ∈ s, f A) k₁ = ∑ A ∈ s, f A k₁ by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; dsimp [Q, P]; ring
    rw [he, hsum, b.repr_self, Finsupp.single_apply]
    by_cases h : k₁ = k₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have hpow : ∀ k : K, M ^ n *ᵥ b k = μ k ^ n • b k := by
    intro k; induction n with
    | zero => simp
    | succ n' ihn =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihn, Matrix.mulVec_smul, hb k, smul_smul, pow_succ]
  have hsim : Q * (M ^ n * P) = Matrix.diagonal (fun k => μ k ^ n) := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have h1 : ∀ A, (M ^ n * P) A k₂ = μ k₂ ^ n * P A k₂ := fun A => by
      rw [Matrix.mul_apply]
      have := congr_fun (hpow k₂) A
      simpa [P, Matrix.mulVec, dotProduct] using this
    simp_rw [h1]
    have h2 : ∑ A, Q k₁ A * (μ k₂ ^ n * P A k₂) = μ k₂ ^ n * (Q * P) k₁ k₂ := by
      rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, hQP, Matrix.one_apply]; split_ifs with hk
    · subst hk; simp
    · simp
  have hPQ : P * Q = 1 := by
    ext B A
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hr := congr_fun (b.sum_repr (Pi.single A (1 : ℝ))) B
    rw [Finset.sum_apply] at hr
    simpa only [P, Q, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_comm] using hr
  calc (M ^ n).trace = (M ^ n * (P * Q)).trace := by rw [hPQ, Matrix.mul_one]
    _ = ((M ^ n * P) * Q).trace := by rw [Matrix.mul_assoc]
    _ = (Q * (M ^ n * P)).trace := Matrix.trace_mul_comm _ _
    _ = ∑ k : K, μ k ^ n := by rw [hsim, Matrix.trace_diagonal]

private lemma sum_exp_eq_of_eigenbasis {α I J : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix α α ℝ)
    (b₁ : Module.Basis I ℝ (α → ℝ)) (μ₁ : I → ℝ) (h₁ : ∀ i, M *ᵥ b₁ i = μ₁ i • b₁ i)
    (b₂ : Module.Basis J ℝ (α → ℝ)) (μ₂ : J → ℝ) (h₂ : ∀ j, M *ᵥ b₂ j = μ₂ j • b₂ j) :
    ∑ i : I, Real.exp (-μ₁ i) = ∑ j : J, Real.exp (-μ₂ j) := by
  have hsum_eq : ∀ n : ℕ, ∑ i : I, μ₁ i ^ n = ∑ j : J, μ₂ j ^ n :=
    fun n => (trace_pow_eq_of_basis M b₁ μ₁ h₁ n).symm.trans (trace_pow_eq_of_basis M b₂ μ₂ h₂ n)
  have hexp_eq : ∀ x : ℝ, Real.exp (-x) = ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) * x ^ n := by
    intro x; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun n => by rw [neg_pow]; ring
  have hsm : ∀ x : ℝ, Summable fun n : ℕ => (-1 : ℝ) ^ n / (n.factorial : ℝ) * x ^ n := fun x =>
    (Real.summable_pow_div_factorial |x|).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
        Nat.abs_cast, one_div_mul_eq_div]
  simp_rw [hexp_eq]
  rw [← Summable.tsum_finsetSum (fun i _ => hsm (μ₁ i)),
      ← Summable.tsum_finsetSum (fun j _ => hsm (μ₂ j))]
  exact tsum_congr fun n => by rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_eq n]

private lemma opMat_euc_isSymmetric (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    (Matrix.toEuclideanLin (opMat G K p)).IsSymmetric := fun u v => by
  have hinner : ∀ a c : Vec G p, inner ℝ a c = dotProduct a.ofLp c.ofLp :=
    fun a c => by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner, hinner]
  change dotProduct (opMat G K p *ᵥ u.ofLp) v.ofLp = dotProduct u.ofLp (opMat G K p *ᵥ v.ofLp)
  have hT : (opMat G K p)ᵀ = opMat G K p := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using opMat_isHermitian G K p
  rw [dotProduct_comm _ v.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

private lemma finrank_vec_eq (G : Board) (p : ℕ) :
    Module.finrank ℝ (Vec G p) = Fintype.card (HSec G p) :=
  finrank_euclideanSpace

private noncomputable def secBasis (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    OrthonormalBasis (Fin (Fintype.card (HSec G p))) ℝ (Vec G p) :=
  (opMat_euc_isSymmetric G K p).eigenvectorBasis (finrank_vec_eq G p)

private noncomputable def secEval (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    Fin (Fintype.card (HSec G p)) → ℝ :=
  (opMat_euc_isSymmetric G K p).eigenvalues (finrank_vec_eq G p)

private lemma secBasis_eig (G : Board) (K : X G → X G → ℝ) (p : ℕ) (i : Fin (Fintype.card (HSec G p))) :
    opMat G K p *ᵥ (secBasis G K p i).ofLp = secEval G K p i • (secBasis G K p i).ofLp := by
  exact congrArg WithLp.ofLp ((opMat_euc_isSymmetric G K p).apply_eigenvectorBasis _ i)

private lemma secBasis_norm_sq (G : Board) (K : X G → X G → ℝ) (p : ℕ) (i : Fin (Fintype.card (HSec G p))) :
    ∑ A : HSec G p, ((secBasis G K p i).ofLp A) ^ 2 = 1 := by
  have h : ‖secBasis G K p i‖ ^ 2 = 1 := by rw [(secBasis G K p).orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

private lemma secBasis_dot_self (G : Board) (K : X G → X G → ℝ) (p : ℕ) (i : Fin (Fintype.card (HSec G p))) :
    dotProduct (secBasis G K p i).ofLp (secBasis G K p i).ofLp = 1 := by
  unfold dotProduct; simpa only [sq] using secBasis_norm_sq G K p i

private lemma secBasis_sum_sq_eq (G : Board) (K : X G → X G → ℝ) (p : ℕ) (f : HSec G p → ℝ) :
    ∑ i : Fin (Fintype.card (HSec G p)), (dotProduct f (secBasis G K p i).ofLp) ^ 2 = ∑ A, f A ^ 2 := by
  have h := (secBasis G K p).sum_sq_inner_right (WithLp.toLp 2 f)
  have hi : ∀ i, inner ℝ (WithLp.toLp 2 f) (secBasis G K p i) = dotProduct f (secBasis G K p i).ofLp :=
    fun i => by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hsum : ∑ i, (dotProduct f (secBasis G K p i).ofLp) ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 :=
    (Finset.sum_congr rfl fun i _ => by rw [← hi i, real_inner_comm]).trans h
  rw [hsum, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun A _ => by simp only [Real.norm_eq_abs, sq_abs]

private noncomputable def secTrace (G : Board) (K : X G → X G → ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card (HSec G p)), Real.exp (-secEval G K p i)

private lemma secTrace_eq_sum_kerSpTrace (G : Board) (K : X G → X G → ℝ) (p : ℕ)
    (hp : 2 * p ≤ V G) :
    secTrace G K p = ∑ q ∈ Finset.range (p + 1), kerSpTrace G K q := by
  induction p with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    have hcard : Fintype.card (Fin (Fintype.card (HSec G 0))) = kDim G 0 := by
      rw [Fintype.card_fin, card_HSec, kDim_eq_choose (by omega)]
      simp [Nat.choose_zero_right]
    symm
    refine kerSpTrace_eq_sum_of_basis G K 0 (fun i => (secBasis G K 0 i).ofLp) (secEval G K 0)
      (fun i j => by
        have hdot : inner ℝ (secBasis G K 0 i) (secBasis G K 0 j) =
            dotProduct (secBasis G K 0 i).ofLp (secBasis G K 0 j).ofLp := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rw [← hdot]
        by_cases h : i = j
        · subst h; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, (secBasis G K 0).orthonormal.1 i, one_pow]
        · rw [ite_eq_right h]; exact (secBasis G K 0).orthonormal.2 h)
      (fun _ => Submodule.mem_top) hcard (fun i => secBasis_eig G K 0 i)
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    let nQ := Fintype.card (HSec G q)
    let vFun : Fin (kDim G (q + 1)) ⊕ Fin nQ → (HSec G (q + 1) → ℝ) :=
      Sum.elim (fun i => (kerBasisK G K (q + 1) i).1.ofLp) (fun j => Sm G q (secBasis G K q j).ofLp)
    let lamFun : Fin (kDim G (q + 1)) ⊕ Fin nQ → ℝ :=
      Sum.elim (kerEvalK G K (q + 1)) (secEval G K q)
    have hv_li : LinearIndependent ℝ vFun := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fintype.sum_sum_type] at hc
      set uK : HSec G (q + 1) → ℝ := ∑ i, c (.inl i) • (kerBasisK G K (q + 1) i).1.ofLp
      set uI : HSec G q → ℝ := ∑ j, c (.inr j) • (secBasis G K q j).ofLp
      have hu_eq : uK + Sm G q uI = 0 := by simpa [uK, uI, vFun, map_sum, map_smul] using hc
      have huK_ker : Sp G q uK = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul]; have hm := kerBasisK_mem G K (q + 1) i
        simp only [KSub, LinearMap.mem_ker] at hm; rw [hm, smul_zero]
      have horth : dotProduct uK (Sm G q uI) = 0 := by rw [← Sp_Sm_adjoint, huK_ker, zero_dotProduct]
      have hSm0 : Sm G q uI = 0 := by
        have hsq : dotProduct (Sm G q uI) (Sm G q uI) = 0 := by
          have : Sm G q uI = -uK := eq_neg_of_add_eq_zero_right hu_eq
          calc dotProduct (Sm G q uI) (Sm G q uI) = dotProduct (-uK) (Sm G q uI) := by rw [← this]
            _ = -dotProduct uK (Sm G q uI) := neg_dotProduct _ _
            _ = 0 := by rw [horth, neg_zero]
        ext A; have hle := (Finset.single_le_sum (fun B _ => mul_self_nonneg _) (Finset.mem_univ A)).trans hsq.le
        exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
      have huI0 : uI = 0 := Sm_injective hp (by rw [hSm0, map_zero])
      have huK0 : uK = 0 := by rw [hSm0, add_zero] at hu_eq; exact hu_eq
      rintro (i | j)
      · have : ∑ i', c (.inl i') • kerBasisK G K (q + 1) i' = 0 := by
          apply Subtype.ext; ext A; simpa [uK, Finset.sum_apply, Pi.smul_apply] using congr_fun huK0 A
        exact Fintype.linearIndependent_iff.mp (kerBasisK G K (q + 1)).toBasis.linearIndependent _ this i
      · have : ∑ j', c (.inr j') • secBasis G K q j' = 0 := by
          ext A; simpa [uI, Finset.sum_apply, Pi.smul_apply] using congr_fun huI0 A
        exact Fintype.linearIndependent_iff.mp (secBasis G K q).toBasis.linearIndependent _ this j
    have hv_card : Fintype.card (Fin (kDim G (q + 1)) ⊕ Fin nQ) =
        Module.finrank ℝ (HSec G (q + 1) → ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_fin, nQ, Module.finrank_fintype_fun_eq_card, card_HSec]
      rw [kDim_eq_choose hp]
      change ((V G).choose (q + 1) - (V G).choose q) + (V G).choose q = (V G).choose (q + 1)
      have hle := card_HSec_lt_succ hp; rw [card_HSec, card_HSec] at hle
      exact Nat.sub_add_cancel hle.le
    have : Nonempty (Fin (kDim G (q + 1)) ⊕ Fin nQ) := ⟨.inr ⟨0, card_HSec_pos (by omega)⟩⟩
    let bComb := basisOfLinearIndependentOfCardEqFinrank hv_li hv_card
    have htr : secTrace G K (q + 1) = ∑ ij : Fin (kDim G (q + 1)) ⊕ Fin nQ, Real.exp (-lamFun ij) := by
      let b1 : Module.Basis (Fin (Fintype.card (HSec G (q + 1)))) ℝ (HSec G (q + 1) → ℝ) :=
        (secBasis G K (q + 1)).toBasis.map (WithLp.linearEquiv 2 ℝ (HSec G (q + 1) → ℝ))
      refine sum_exp_eq_of_eigenbasis (opMat G K (q + 1)) b1 (secEval G K (q + 1))
        (fun i => secBasis_eig G K (q + 1) i) bComb lamFun (by
          rintro (i | j)
          · simp only [bComb, coe_basisOfLinearIndependentOfCardEqFinrank]
            exact kerBasisK_eig G K (q + 1) i
          · simp only [bComb, coe_basisOfLinearIndependentOfCardEqFinrank]
            change opMat G K (q + 1) *ᵥ Sm G q (secBasis G K q j).ofLp =
              secEval G K q j • Sm G q (secBasis G K q j).ofLp
            rw [opMat_comm_Sm, secBasis_eig G K q j, map_smul])
    rw [htr, Fintype.sum_sum_type]; dsimp [lamFun]; rw [add_comm]; rfl

private lemma trace_le_of_quad_equiv {α β I J : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype I] [Fintype J]
    (M1 : Matrix β β ℝ) (M2 : Matrix α α ℝ)
    (b2 : OrthonormalBasis I ℝ (EuclideanSpace ℝ α)) (μ2 : I → ℝ)
    (b1 : OrthonormalBasis J ℝ (EuclideanSpace ℝ β)) (μ1 : J → ℝ)
    (hb2 : ∀ i, M2 *ᵥ (b2 i).ofLp = μ2 i • (b2 i).ofLp)
    (hb1 : ∀ j, M1 *ᵥ (b1 j).ofLp = μ1 j • (b1 j).ofLp)
    (e : α ≃ β)
    (hquad : ∀ v : α → ℝ, dotProduct v (M2 *ᵥ v) = dotProduct (v ∘ e.symm) (M1 *ᵥ (v ∘ e.symm))) :
    ∑ i, Real.exp (-μ2 i) ≤ ∑ j, Real.exp (-μ1 j) := by
  let p_mat : I → J → ℝ := fun i j => (dotProduct ((b2 i).ofLp ∘ e.symm) (b1 j).ofLp) ^ 2
  refine scalar_trace_le μ2 μ1 p_mat (fun _ _ => sq_nonneg _)
    (fun j => by
      have ht : ∀ i, dotProduct ((b2 i).ofLp ∘ e.symm) (b1 j).ofLp =
          dotProduct ((b1 j).ofLp ∘ e) (b2 i).ofLp :=
        fun i => Fintype.sum_equiv e.symm _ _ fun _ => by simp [mul_comm]
      calc ∑ i, p_mat i j = ∑ i, (dotProduct ((b1 j).ofLp ∘ e) (b2 i).ofLp) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by dsimp [p_mat]; rw [ht i]
        _ = ∑ A, ((b1 j).ofLp (e A)) ^ 2 := euc_sum_sq_eq b2 _
        _ = ∑ B, ((b1 j).ofLp B) ^ 2 := Equiv.sum_comp e fun B => ((b1 j).ofLp B) ^ 2
        _ = 1 := on_euc_norm_sq b1 j)
    (fun i => by
      calc ∑ j, p_mat i j = ∑ A, ((b2 i).ofLp (e.symm A)) ^ 2 := euc_sum_sq_eq b1 _
        _ = ∑ B, ((b2 i).ofLp B) ^ 2 := Equiv.sum_comp e.symm fun B => ((b2 i).ofLp B) ^ 2
        _ = 1 := on_euc_norm_sq b2 i)
    (fun i => by
      have he2 : μ2 i = dotProduct (b2 i).ofLp (M2 *ᵥ (b2 i).ofLp) := by
        rw [hb2 i, dotProduct_smul, smul_eq_mul, on_euc_dot_self b2 i, mul_one]
      rw [he2, hquad (b2 i).ofLp]
      let fE : EuclideanSpace ℝ β := WithLp.toLp 2 ((b2 i).ofLp ∘ e.symm)
      have hdot : ∀ u v : EuclideanSpace ℝ β, inner ℝ u v = dotProduct u.ofLp v.ofLp :=
        fun u v => by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      have h := congrArg (fun w => inner ℝ fE (Matrix.toEuclideanLin M1 w)) (b1.sum_repr' fE)
      simp only [map_sum, map_smul, inner_sum] at h
      have hpull : ∑ j, inner ℝ fE (inner ℝ (b1 j) fE • Matrix.toEuclideanLin M1 (b1 j)) =
          ∑ j, inner ℝ (b1 j) fE * inner ℝ fE (Matrix.toEuclideanLin M1 (b1 j)) :=
        Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _
      rw [hpull] at h
      have hR : inner ℝ fE (Matrix.toEuclideanLin M1 fE) =
          dotProduct ((b2 i).ofLp ∘ e.symm) (M1 *ᵥ ((b2 i).ofLp ∘ e.symm)) := hdot _ _
      rw [hR] at h; rw [← h]
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      have hl : inner ℝ fE (Matrix.toEuclideanLin M1 (b1 j)) =
          μ1 j * dotProduct ((b2 i).ofLp ∘ e.symm) (b1 j).ofLp := by
        rw [hdot]; change dotProduct fE.ofLp (M1 *ᵥ (b1 j).ofLp) = _
        rw [hb1 j, dotProduct_smul, smul_eq_mul]
      have hd : inner ℝ (b1 j) fE = dotProduct ((b2 i).ofLp ∘ e.symm) (b1 j).ofLp := by
        rw [hdot, dotProduct_comm]
      rw [hl, hd]; dsimp [p_mat]; ring)

private lemma secTrace_le_of_equiv (G : Board) (K : X G → X G → ℝ) {p q : ℕ}
    (e : HSec G p ≃ HSec G q)
    (hquad : ∀ v : HSec G p → ℝ,
      dotProduct v (opMat G K p *ᵥ v) = dotProduct (v ∘ e.symm) (opMat G K q *ᵥ (v ∘ e.symm))) :
    secTrace G K p ≤ secTrace G K q :=
  trace_le_of_quad_equiv (opMat G K q) (opMat G K p)
    (secBasis G K p) (secEval G K p) (secBasis G K q) (secEval G K q)
    (secBasis_eig G K p) (secBasis_eig G K q) e hquad

private lemma secTrace_symm (G : Board) (K : X G → X G → ℝ) {p : ℕ} (hp : p ≤ V G) :
    secTrace G K (V G - p) = secTrace G K p := by
  let eC : HSec G p ≃ HSec G (V G - p) :=
    { toFun := fun A => ⟨A.1ᶜ, by rw [Finset.card_compl, card_X, A.2]⟩
      invFun := fun B => ⟨B.1ᶜ, by rw [Finset.card_compl, card_X, B.2]; omega⟩
      left_inv := fun A => Subtype.ext (compl_compl A.1)
      right_inv := fun B => Subtype.ext (compl_compl B.1) }
  have hconj : ∀ (x y : X G) (A : HSec G p),
      permAction (Equiv.swap x y) (eC A) = eC (permAction (Equiv.swap x y) A) := by
    intro x y A; apply Subtype.ext; ext z
    change z ∈ (A.1ᶜ).image (Equiv.swap x y) ↔ z ∈ (A.1.image (Equiv.swap x y))ᶜ
    simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨w, hw, rfl⟩ ⟨u, hu, he⟩
      exact hw (by rwa [← (Equiv.swap x y).injective he])
    · intro h; refine ⟨Equiv.swap x y z, ?_, Equiv.swap_apply_self x y z⟩
      intro hm; exact h ⟨Equiv.swap x y z, hm, Equiv.swap_apply_self x y z⟩
  have hquad : ∀ v : HSec G (V G - p) → ℝ,
      dotProduct v (opMat G K (V G - p) *ᵥ v) = dotProduct (v ∘ eC) (opMat G K p *ᵥ (v ∘ eC)) := by
    intro v; rw [opMat_quad, opMat_quad]; congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_; congr 1
    symm; exact Fintype.sum_equiv eC _ _ fun A => by dsimp [Function.comp]; rw [hconj]
  refine le_antisymm (secTrace_le_of_equiv G K eC.symm hquad)
    (secTrace_le_of_equiv G K eC fun w => ?_)
  have h := hquad (w ∘ eC.symm)
  have hcomp : (w ∘ eC.symm) ∘ eC = w := by ext A; simp
  rw [hcomp] at h; exact h.symm

private lemma grandMat_le_sum_secTrace (G : Board) (K : X G → X G → ℝ) (b : ℝ) :
    grandMat G K b ≤ ∑ p ∈ Finset.range (V G + 1), Real.exp (-b * p) * secTrace G K p := by
  let bSec := secBasis G K
  let μSec := secEval G K
  let I := Σ p : Fin (V G + 1), Fin (Fintype.card (HSec G p.val))
  have hcard_I : Fintype.card I = Fintype.card (Config G) := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin, card_HSec]
    have hsum : ∑ p ∈ Finset.range (V G + 1), (V G).choose p = 2 ^ V G := Nat.sum_range_choose (V G)
    rw [Fin.sum_univ_eq_sum_range (fun p => (V G).choose p), hsum]
    change 2 ^ V G = Fintype.card (Finset (X G)); rw [Fintype.card_finset, card_X]
  let emb : I → Config G → ℝ := fun ⟨p, i⟩ A =>
    if h : A.card = p.val then (bSec p.val i).ofLp ⟨A, h⟩ else 0
  let ev : I → ℝ := fun ⟨p, i⟩ => μSec p.val i + b * (p.val : ℝ)
  let bG := grandBasis G K b
  let p_mat : Config G → I → ℝ := fun k a => (dotProduct (bG k).ofLp (emb a)) ^ 2
  have hsum_I : ∑ a : I, Real.exp (-ev a) = ∑ p ∈ Finset.range (V G + 1), Real.exp (-b * p) * secTrace G K p := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold secTrace; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
      rw [← Real.exp_add]; congr 1; dsimp [ev]; ring
  rw [← hsum_I]
  have hcard_swap : ∀ (x y : X G) (A : Config G), (A.image (Equiv.swap x y)).card = A.card :=
    fun x y A => Finset.card_image_of_injective _ (Equiv.swap x y).injective
  have hemb_on : ∀ a b' : I, dotProduct (emb a) (emb b') = if a = b' then 1 else 0 := by
    rintro ⟨p1, i1⟩ ⟨p2, i2⟩
    by_cases hp : p1 = p2
    · subst hp
      have hs : dotProduct (emb ⟨p1, i1⟩) (emb ⟨p1, i2⟩) =
          dotProduct (bSec p1.val i1).ofLp (bSec p1.val i2).ofLp := by
        unfold dotProduct
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config G => A.card = p1.val))
          (fun A _ hna => by dsimp [emb]; rw [dite_eq_right (by simpa using hna)]; ring)]
        exact (Finset.sum_bij (fun (A : HSec G p1.val) _ => A.1)
          (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun ⟨A, hA⟩ _ => by dsimp [emb]; rw [dite_eq_left hA, dite_eq_left hA])).symm
      rw [hs]
      have hd : inner ℝ (bSec p1.val i1) (bSec p1.val i2) =
          dotProduct (bSec p1.val i1).ofLp (bSec p1.val i2).ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [← hd]
      by_cases hi : i1 = i2
      · subst hi; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, (bSec p1.val).orthonormal.1 i1, one_pow]
      · rw [ite_eq_right (by intro h; cases h; exact hi rfl)]; exact (bSec p1.val).orthonormal.2 hi
    · rw [ite_eq_right (fun h => hp (congrArg Sigma.fst h))]
      refine Finset.sum_eq_zero fun A _ => ?_; dsimp [emb]
      by_cases h1 : A.card = p1.val
      · rw [dite_eq_right (fun h2 => hp (Fin.ext (h1.symm.trans h2))), mul_zero]
      · rw [dite_eq_right h1, zero_mul]
  have hemb_on_E : Orthonormal ℝ (fun a : I => WithLp.toLp 2 (emb a)) := by
    rw [orthonormal_iff_ite]; intro a b'
    change inner ℝ (WithLp.toLp 2 (emb a)) (WithLp.toLp 2 (emb b')) = _
    have hd : inner ℝ (WithLp.toLp 2 (emb a)) (WithLp.toLp 2 (emb b')) = dotProduct (emb a) (emb b') := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hd, hemb_on]
  let eB : OrthonormalBasis I ℝ (EuclideanSpace ℝ (Config G)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hemb_on_E (by
      have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun a : I => WithLp.toLp 2 (emb a))) =
          Module.finrank ℝ (EuclideanSpace ℝ (Config G)) := by
        rw [finrank_span_eq_card hemb_on_E.linearIndependent, hcard_I, finrank_euclideanSpace]
      rw [Submodule.eq_top_of_finrank_eq hdim, Submodule.top_orthogonal_eq_bot])
  have hdotG : ∀ u v : EuclideanSpace ℝ (Config G), inner ℝ u v = dotProduct u.ofLp v.ofLp :=
    fun u v => by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have heig_a : ∀ a : I, grandMatOp G K b *ᵥ emb a = ev a • emb a := by
    rintro ⟨p, i⟩; ext A
    unfold grandMatOp
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Matrix.sum_mulVec, Finset.sum_apply]
    simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec]
    have hterm : ∀ x y : X G,
        ((Matrix.of fun C D : Config G => if D = C.image (Equiv.swap x y) then (1 : ℝ) else 0) *ᵥ
          emb ⟨p, i⟩) A = emb ⟨p, i⟩ (A.image (Equiv.swap x y)) := fun x y => by
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hterm]
    by_cases hA : A.card = p.val
    · have h1 := congr_fun (secBasis_eig G K p.val i) ⟨A, hA⟩
      have h2 : (opMat G K p.val *ᵥ (bSec p.val i).ofLp) ⟨A, hA⟩ =
          ∑ x : X G, ∑ y : X G, (K x y / 2) *
            ((bSec p.val i).ofLp ⟨A, hA⟩ - (bSec p.val i).ofLp (permAction (Equiv.swap x y) ⟨A, hA⟩)) := by
        unfold opMat hSwapMatGen
        simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
          smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, permMat_swap_mulVec]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have he_eq : ∀ x y : X G, emb ⟨p, i⟩ (A.image (Equiv.swap x y)) =
          (bSec p.val i).ofLp (permAction (Equiv.swap x y) ⟨A, hA⟩) := fun x y => by
        dsimp [emb]; rw [dite_eq_left (by rw [hcard_swap]; exact hA)]; rfl
      simp_rw [he_eq]
      have hA_eq : emb ⟨p, i⟩ A = (bSec p.val i).ofLp ⟨A, hA⟩ := by dsimp [emb]; rw [dite_eq_left hA]
      rw [hA_eq, hA, ← h2]
      change (opMat G K p.val *ᵥ (bSec p.val i).ofLp) ⟨A, hA⟩ + b * (p.val : ℝ) * (bSec p.val i).ofLp ⟨A, hA⟩ =
        (μSec p.val i + b * (p.val : ℝ)) * (bSec p.val i).ofLp ⟨A, hA⟩
      change (opMat G K p.val *ᵥ (bSec p.val i).ofLp) ⟨A, hA⟩ = μSec p.val i * (bSec p.val i).ofLp ⟨A, hA⟩ at h1
      rw [h1]; ring
    · have hA0 : emb ⟨p, i⟩ A = 0 := by dsimp [emb]; rw [dite_eq_right hA]
      have hS0 : ∀ x y : X G, emb ⟨p, i⟩ (A.image (Equiv.swap x y)) = 0 := fun x y => by
        dsimp [emb]; rw [dite_eq_right (by rwa [hcard_swap])]
      simp [hA0, hS0]
  refine scalar_trace_le (grandEval G K b) ev p_mat (fun _ _ => sq_nonneg _)
    (fun a => by
      have := bG.sum_sq_inner_right (WithLp.toLp 2 (emb a))
      have hn : ‖WithLp.toLp 2 (emb a)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [sq, dotProduct] using hemb_on a a
      simpa only [p_mat, hdotG, real_inner_comm (WithLp.toLp 2 _), hn] using this)
    (fun k => by
      have := eB.sum_sq_inner_right (bG k)
      have hn : ‖bG k‖ ^ 2 = 1 := by rw [bG.orthonormal.1 k, one_pow]
      simpa only [p_mat, hdotG, dotProduct_comm _ (bG k).ofLp, hn, eB, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk] using this)
    (fun k => by
      have hge : grandEval G K b k = grandForm G K b (bG k).ofLp := by
        rw [← grandMatOp_quad, grandBasis_eig, dotProduct_smul, smul_eq_mul, on_euc_dot_self bG k, mul_one]
      rw [hge]; refine le_of_eq ?_
      have hexp := eB.sum_repr' (bG k)
      have h := congrArg (fun w => inner ℝ (bG k) (grandLin G K b w)) hexp
      simp only [map_sum, map_smul, inner_sum, inner_smul_right] at h
      have hl : ∀ a, inner ℝ (bG k) (grandLin G K b (eB a)) = ev a * dotProduct (bG k).ofLp (emb a) :=
        fun a => by
          have hea : eB a = WithLp.toLp 2 (emb a) := by
            simp only [eB, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
          rw [hea, hdotG]
          have hlin : (grandLin G K b (WithLp.toLp 2 (emb a))).ofLp = grandMatOp G K b *ᵥ emb a := rfl
          rw [hlin, heig_a, dotProduct_smul, smul_eq_mul]
      have hR : inner ℝ (bG k) (grandLin G K b (bG k)) =
          dotProduct (bG k).ofLp (grandMatOp G K b *ᵥ (bG k).ofLp) := hdotG _ _
      rw [hR] at h; simp_rw [hl, hdotG] at h
      rw [← grandMatOp_quad, ← h]
      exact Finset.sum_congr rfl fun a _ => by
        have hea : (eB a).ofLp = emb a := by simp only [eB, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
        rw [hea, dotProduct_comm (emb a)]; dsimp [p_mat]; ring)

/-- Exact `grandMat ≤ (1 - exp (-b))⁻¹ * topZMat` for any pair kernel `K` and `b > 0`! -/
lemma grandMat_le_topZMat (G : Board) (K : X G → X G → ℝ) {b : ℝ} (hb : 0 < b) :
    grandMat G K b ≤ (1 - Real.exp (-b))⁻¹ * topZMat G K b := by
  refine (grandMat_le_sum_secTrace G K b).trans ?_
  have hZ_bound : ∀ p : ℕ, p ≤ V G →
      secTrace G K p ≤ ∑ q ∈ Finset.range (min p (V G - p) + 1), kerSpTrace G K q := by
    intro p hp
    rcases le_or_gt (2 * p) (V G) with h | h
    · rw [min_eq_left (by omega)]; exact (secTrace_eq_sum_kerSpTrace G K p h).le
    · rw [min_eq_right (by omega), ← secTrace_symm G K hp]
      exact (secTrace_eq_sum_kerSpTrace G K (V G - p) (by omega)).le
  calc ∑ p ∈ Finset.range (V G + 1), Real.exp (-b * p) * secTrace G K p
      ≤ ∑ p ∈ Finset.range (V G + 1), Real.exp (-b * p) *
          ∑ q ∈ Finset.range (min p (V G - p) + 1), kerSpTrace G K q :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (hZ_bound p (by rw [Finset.mem_range] at hp; omega)) (Real.exp_pos _).le
    _ ≤ ∑ q ∈ Finset.range (V G / 2 + 1),
          (∑ p ∈ Finset.range (V G + 1), if q ≤ p then Real.exp (-b * p) else 0) * kerSpTrace G K q := by
        simp_rw [Finset.mul_sum]
        have hswap : ∀ p ∈ Finset.range (V G + 1),
            ∑ q ∈ Finset.range (min p (V G - p) + 1), Real.exp (-b * p) * kerSpTrace G K q ≤
            ∑ q ∈ Finset.range (V G / 2 + 1), (if q ≤ p then Real.exp (-b * p) else 0) * kerSpTrace G K q := by
          intro p hp; rw [Finset.mem_range] at hp
          have hsub : Finset.range (min p (V G - p) + 1) ⊆ Finset.range (V G / 2 + 1) :=
            Finset.range_mono (by omega)
          calc ∑ q ∈ Finset.range (min p (V G - p) + 1), Real.exp (-b * p) * kerSpTrace G K q
              = ∑ q ∈ Finset.range (min p (V G - p) + 1), (if q ≤ p then Real.exp (-b * p) else 0) * kerSpTrace G K q := by
                refine Finset.sum_congr rfl fun q hq => ?_
                rw [Finset.mem_range] at hq
                rw [ite_eq_left (by omega)]
            _ ≤ ∑ q ∈ Finset.range (V G / 2 + 1), (if q ≤ p then Real.exp (-b * p) else 0) * kerSpTrace G K q :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
                  mul_nonneg (by split_ifs; exact (Real.exp_pos _).le; exact le_rfl)
                    (kerSpTrace_nonneg_of_eq_W G K q)
        refine (Finset.sum_le_sum hswap).trans_eq ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - Real.exp (-b))⁻¹ * topZMat G K b := by
        unfold topZMat; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (kerSpTrace_nonneg_of_eq_W G K q)
        have hsub : ∑ p ∈ Finset.range (V G + 1), (if q ≤ p then Real.exp (-b * p) else 0) =
            ∑ k ∈ Finset.range (V G + 1 - q), Real.exp (-b * (q + k)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p _ => p - q) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega
          · intro p1 h1 p2 h2 he; simp only [Finset.mem_filter] at h1 h2; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨q + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro p hp; simp only [Finset.mem_filter] at hp
            congr 1; congr 1
            exact_mod_cast (by omega : p = q + (p - q))
        rw [hsub]
        have hfac : ∑ k ∈ Finset.range (V G + 1 - q), Real.exp (-b * (q + k)) =
            Real.exp (-b * q) * ∑ k ∈ Finset.range (V G + 1 - q), (Real.exp (-b)) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [hfac, mul_comm (1 - Real.exp (-b))⁻¹]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-b)).le (Real.exp_lt_one_iff.mpr (by linarith))
        rw [← hg.tsum_eq]
        exact hg.summable.sum_le_tsum _ fun _ _ => by positivity

end GrandPot

end FerroHelix
