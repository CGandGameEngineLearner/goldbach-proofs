import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.PartitionLimits

/-
Shared sector spectral decomposition (`sector_rho_spectral`), `sector_v_rho_limit`,
`sector_tail_proj_limit`, exact continuum kernel expansion (`free_kernel_eq_tsum_Phi`),
and complete proof of Conjunct 1 (`conjunct1_bo3`, Eq. (Bo3)).
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

/-! ### Shared definitions for `(Bo3)` -/

def freeKernel (sel : Bool) (t b : ℝ) (x y : Tor3) : ℂ :=
  ∑' k : K, if keepMode sel k then
    (Real.exp (-modeCost sel t b k) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * (x i - y i) : ℝ) : ℂ))
  else 0

def freeDens (sel : Bool) (t b : ℝ) (p : ℕ) (x y : Cp p) : ℂ :=
  ((1 / Zcont sel t b : ℝ) : ℂ) *
    (∑ σ : Equiv.Perm (Fin p), ∏ i : Fin p, freeKernel sel t b (x i) (y (σ i))) /
    (p.factorial : ℂ)

def actualDens (sel : Bool) (t b : ℝ) (p l : ℕ) (x y : Cp p) : ℂ :=
  if (state p l x).card = p ∧ (state p l y).card = p then
    (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) *
      rho sel t b l (state p l x) (state p l y)
  else 0

def orth (M n : ℕ) (f : (p : ℕ) → Fin n → Cp p → ℂ) : Prop :=
  (∀ p ≤ M, ∀ i : Fin n, MeasureTheory.MemLp (f p i) 2 (mc p)) ∧
  ∀ i j : Fin n, (∑ p ∈ Finset.range (M + 1), ∫ x, star (f p i x) * f p j x ∂mc p) =
    if i = j then 1 else 0

def rhoSec (sel : Bool) (t b : ℝ) (l p : ℕ) :
    Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ :=
  fun A B => rho sel t b l A.1 B.1

def keepOcc (sel : Bool) (p : ℕ) (a : O) : Prop :=
  number a = p ∧ (sel = false ∨ a 0 = 0)

def vVec (sel : Bool) (l p : ℕ) (a : O) (ha : number a = p) : FerroSpinGap.HSec l p → ℂ :=
  if sel then topSec l p *ᵥ psi l a ha else psi l a ha

private lemma tendsto_sqrt_atTop_s : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun c => Filter.eventually_atTop.mpr
    ⟨max c 0 ^ 2, fun _ hx =>
      (le_max_left c 0).trans ((Real.sqrt_sq (le_max_right c 0)).symm.trans_le (Real.sqrt_le_sqrt hx))⟩

private lemma tendsto_V_atTop_s : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop := by
  have hR : Filter.Tendsto R Filter.atTop Filter.atTop := by
    unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simp_rw [V_eq_R_pow]; exact (Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hR

private lemma tendsto_finset_sum_rs {α β : Type*} {l : Filter β} (s : Finset α)
    (f : α → β → ℝ) (g : α → ℝ) (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (g a))) :
    Filter.Tendsto (fun b => ∑ a ∈ s, f a b) l (nhds (∑ a ∈ s, g a)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma secNorm_sub_comm_s {l p : ℕ} (x y : FerroSpinGap.HSec l p → ℂ) :
    secNorm (x - y) = secNorm (y - x) := by
  unfold secNorm secNormSq; congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; rw [norm_sub_rev]

private lemma secInner_sub_right_s {l p : ℕ} (u v w : FerroSpinGap.HSec l p → ℂ) :
    secInner u (v - w) = secInner u v - secInner u w := by
  unfold secInner; simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma secInner_smul_right_s {l p : ℕ} (c : ℂ) (u v : FerroSpinGap.HSec l p → ℂ) :
    secInner u (c • v) = c * secInner u v := by
  unfold secInner; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma onb_inner_ite_s {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (i j : ι) :
    inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  · rw [ite_eq_right h, b.orthonormal.2 h]

private lemma secNormSq_eq_secInner_c {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) :
    (secNormSq u : ℂ) = secInner u u := by
  unfold secNormSq secInner; rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma topMat_symm_s (l p : ℕ) (C D : FerroSpinGap.HSec l p) :
    topMat l p D C = topMat l p C D := by
  have h := congrFun (congrFun (topMat_isHermitian l p) D) C
  rw [Matrix.conjTranspose_apply, star_trivial] at h
  exact h.symm

/-! ### Shared sector spectral decomposition & tail projection limit (reused by `Bo5.lean`) -/

lemma heatSec_mulVec_kBasis {l p : ℕ} (t : ℝ) (i : Fin (FerroSpinGap.kDim l p)) :
    heatSec l p t *ᵥ (fun A => ((FerroSpinGap.kBasis l p i).1.ofLp A : ℂ)) =
    (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) : ℂ) •
      (fun A => ((FerroSpinGap.kBasis l p i).1.ofLp A : ℂ)) := by
  let hH := FerroSpinGap.HMat_isHermitian l p
  let bH := hH.eigenvectorBasis
  let lamH := hH.eigenvalues
  let kb := FerroSpinGap.kBasis l p
  have hzero : ∀ j : FerroSpinGap.HSec l p,
      lamH j ≠ FerroSpinGap.kEval l p i → inner ℝ (kb i).1 (bH j) = 0 := fun j hne => by
    have hsym := FerroSpinGap.HEuc_isSymmetric l p (kb i).1 (bH j)
    have h1 : FerroSpinGap.HEuc l p (kb i).1 = FerroSpinGap.kEval l p i • (kb i).1 := by
      ext A; exact congrFun (FerroSpinGap.HK_kBasis l p i) A
    have h2 : FerroSpinGap.HEuc l p (bH j) = lamH j • bH j := by
      ext A; exact congrFun (hH.mulVec_eigenvectorBasis j) A
    rw [h1, h2, inner_smul_left, inner_smul_right] at hsym; simp only [conj_trivial] at hsym
    exact (mul_eq_zero.mp (by linarith : (FerroSpinGap.kEval l p i - lamH j) * inner ℝ (kb i).1 (bH j) = 0)).resolve_left
      (sub_ne_zero.mpr hne.symm)
  funext A; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp_rw [heatSec_apply_eigen bH lamH t (fun j => hH.mulVec_eigenvectorBasis j) A]
  rw [← Complex.ofReal_mul]
  have hreal : ∑ B : FerroSpinGap.HSec l p,
      (∑ j, Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B) * (kb i).1.ofLp B =
      Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) * (kb i).1.ofLp A := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have heq_j : ∀ j : FerroSpinGap.HSec l p,
        ∑ B, Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B * (kb i).1.ofLp B =
        Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) * (inner ℝ (bH j) (kb i).1 * (bH j).ofLp A) := fun j => by
      have hin : inner ℝ (bH j) (kb i).1 = ∑ B, (bH j).ofLp B * (kb i).1.ofLp B := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
      rw [hin, Finset.sum_mul, Finset.mul_sum]
      by_cases he : lamH j = FerroSpinGap.kEval l p i
      · exact Finset.sum_congr rfl fun B _ => by rw [he]; ring
      · have hz := hzero j he; rw [real_inner_comm] at hz
        have hsum0 : ∑ B, (bH j).ofLp B * (kb i).1.ofLp B = 0 := by rw [← hin, hz]
        have hl : ∑ B, Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B * (kb i).1.ofLp B = 0 := by
          simp_rw [show ∀ B, Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B * (kb i).1.ofLp B =
            (Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A) * ((bH j).ofLp B * (kb i).1.ofLp B) from fun _ => by ring]
          rw [← Finset.mul_sum, hsum0, mul_zero]
        have hr : ∑ B, Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) * ((bH j).ofLp B * (kb i).1.ofLp B * (bH j).ofLp A) = 0 := by
          simp_rw [show ∀ B, Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) * ((bH j).ofLp B * (kb i).1.ofLp B * (bH j).ofLp A) =
            (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) * (bH j).ofLp A) * ((bH j).ofLp B * (kb i).1.ofLp B) from fun _ => by ring]
          rw [← Finset.mul_sum, hsum0, mul_zero]
        rw [hl, hr]
    simp_rw [heq_j, ← Finset.mul_sum]; congr 1
    have hrepr := congrArg (fun x : FerroSpinGap.Vec l p => x.ofLp A) (bH.sum_repr (kb i).1)
    simpa [bH.repr_apply_apply] using hrepr
  rw [← hreal, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun B _ => by push_cast; rfl

lemma rhoSec_true_eq_mul {l p : ℕ} {t b : ℝ} (ht : 0 ≤ t) (hp : 2 * p ≤ V l) :
    rhoSec true t b l p =
      ((((V l : ℝ) - 2 * p + 1) / (Matrix.trace (heat l t)).re : ℝ) : ℂ) •
        (topSec l p * heatSec l p t) := by
  ext A B
  have htr : Matrix.trace (heat l t) = ((Matrix.trace (heat l t)).re : ℂ) := by
    rw [trace_heat_eq_ferroZ, Complex.ofReal_re]
  have hsum : (∑ C ∈ Finset.powersetCard p Finset.univ, (top p A.1 C : ℂ) * heat l t C B.1) =
      (topSec l p * heatSec l p t) A B := by
    simp only [Matrix.mul_apply, topSec, heatSec, secMat]
    refine Finset.sum_bij (fun C hC => ⟨C, (Finset.mem_powersetCard.mp hC).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun C _ => ⟨C.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, C.2⟩, rfl⟩)
      (fun C _ => rfl)
  simp only [rhoSec, rho, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
    A.2, B.2, hp, and_self]
  rw [htr, hsum, Complex.ofReal_div, Complex.ofReal_re]

lemma rhoSec_false_eq_mul {l p : ℕ} {t b : ℝ} (ht : 0 ≤ t) :
    rhoSec false t b l p =
      ((Real.exp (-b * (p : ℝ)) / (∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re) : ℝ) : ℂ) •
        heatSec l p t := by
  have hden_eq : (∑ C : Q l, (Real.exp (-b * C.card) : ℂ) * heat l t C C) =
      ((∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun C _ => by rw [Complex.ofReal_mul, ← heat_diag_eq_re]
  ext A B; simp only [rhoSec, rho, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
    Matrix.smul_apply, smul_eq_mul, hden_eq, A.2, heatSec, secMat]
  rw [Complex.ofReal_div, div_mul_eq_mul_div]
  rfl

private lemma kBasis_eigenvector_orth (l p : ℕ) (hH : (FerroSpinGap.HMat l p).IsHermitian)
    (i : Fin (FerroSpinGap.kDim l p)) (j : FerroSpinGap.HSec l p)
    (hne : hH.eigenvalues j ≠ FerroSpinGap.kEval l p i) :
    inner ℝ (FerroSpinGap.kBasis l p i).1 (hH.eigenvectorBasis j) = 0 := by
  let bH := hH.eigenvectorBasis
  let lamH := hH.eigenvalues
  let kb := FerroSpinGap.kBasis l p
  have hsym := FerroSpinGap.HEuc_isSymmetric l p (kb i).1 (bH j)
  have h1 : FerroSpinGap.HEuc l p (kb i).1 = FerroSpinGap.kEval l p i • (kb i).1 := by
    ext C; exact congrFun (FerroSpinGap.HK_kBasis l p i) C
  have h2 : FerroSpinGap.HEuc l p (bH j) = lamH j • bH j := by
    ext C; exact congrFun (hH.mulVec_eigenvectorBasis j) C
  rw [h1, h2, inner_smul_left, inner_smul_right] at hsym; simp only [conj_trivial] at hsym
  exact (mul_eq_zero.mp (by linarith : (FerroSpinGap.kEval l p i - lamH j) * inner ℝ (kb i).1 (bH j) = 0)).resolve_left
    (sub_ne_zero.mpr hne.symm)

private lemma topMat_proj_kBasis {l p : ℕ} (hp : 2 * p ≤ V l) (v : FerroSpinGap.Vec l p) :
    FerroSpinGap.toEuc l p (topMat l p *ᵥ v.ofLp) =
      ∑ i : Fin (FerroSpinGap.kDim l p),
        inner ℝ (FerroSpinGap.kBasis l p i).1 v • (FerroSpinGap.kBasis l p i).1 := by
  let kb := FerroSpinGap.kBasis l p
  let w : FerroSpinGap.KEuc l p := ⟨FerroSpinGap.toEuc l p (topMat l p *ᵥ v.ofLp),
    ⟨topMat l p *ᵥ v.ofLp, topMat_mulVec_mem_KSub hp v.ofLp, rfl⟩⟩
  have hw := congrArg Subtype.val (kb.sum_repr w).symm
  simp only [Submodule.coe_sum] at hw
  change w.1 = _; rw [hw]; refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  rw [kb.repr_apply_apply]; change inner ℝ (kb i).1 (FerroSpinGap.toEuc l p (topMat l p *ᵥ v.ofLp)) = inner ℝ (kb i).1 v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, FerroSpinGap.toEuc_ofLp]
  have hfix : topMat l p *ᵥ (kb i).1.ofLp = (kb i).1.ofLp := by
    rcases (kb i).2 with ⟨ψ, hψ, he⟩
    rw [show (kb i).1.ofLp = ψ from congrArg WithLp.ofLp he.symm]
    exact topMat_mulVec_of_mem_KSub hp ψ hψ
  have hdot : dotProduct (topMat l p *ᵥ v.ofLp) (kb i).1.ofLp =
      dotProduct v.ofLp (topMat l p *ᵥ (kb i).1.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by
      rw [topMat_symm_s l p C D]; ring
  rw [hdot, hfix, dotProduct_comm]

private lemma topSec_sum_eq_aux {ι E : Type*} [Fintype ι] [Fintype E]
    (lamH : E → ℝ) (kEval : ι → ℝ) (bH : E → E → ℝ) (kb : ι → E → ℝ)
    (tRl2 : ℝ) (A B : E)
    (hrepr : ∀ i : ι, ∑ j : E, (∑ C : E, bH j C * kb i C) * bH j B = kb i B)
    (hzero : ∀ i : ι, ∀ j : E, lamH j ≠ kEval i → ∑ C : E, kb i C * bH j C = 0) :
    ∑ j : E, Real.exp (-tRl2 * lamH j) *
      (∑ i : ι, (∑ C : E, kb i C * bH j C) * kb i A) * bH j B =
    ∑ i : ι, Real.exp (-tRl2 * kEval i) * kb i A * kb i B := by
  rw [Finset.sum_congr rfl fun j _ => show Real.exp (-tRl2 * lamH j) *
      (∑ i : ι, (∑ C : E, kb i C * bH j C) * kb i A) * bH j B =
      ∑ i : ι, Real.exp (-tRl2 * lamH j) * ((∑ C : E, kb i C * bH j C) * kb i A) * bH j B by
    rw [Finset.mul_sum, Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ∀ j : E,
      Real.exp (-tRl2 * lamH j) * ((∑ C : E, kb i C * bH j C) * kb i A) * bH j B =
      Real.exp (-tRl2 * kEval i) * kb i A * ((∑ C : E, bH j C * kb i C) * bH j B) := fun j => by
    have hcomm : ∑ C : E, kb i C * bH j C = ∑ C : E, bH j C * kb i C :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    by_cases hj : lamH j = kEval i
    · rw [hj, hcomm]; ring
    · have hz := hzero i j hj
      rw [hz, ← hcomm, hz, zero_mul, mul_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => he j, ← Finset.mul_sum, hrepr i]

private lemma topMat_mulVec_apply_kBasis {l p : ℕ} (hp : 2 * p ≤ V l) (A : FerroSpinGap.HSec l p)
    (v : FerroSpinGap.Vec l p) :
    (topMat l p *ᵥ v.ofLp) A =
    ∑ i : Fin (FerroSpinGap.kDim l p),
      (∑ C : FerroSpinGap.HSec l p, (FerroSpinGap.kBasis l p i).1.ofLp C * v.ofLp C) *
        (FerroSpinGap.kBasis l p i).1.ofLp A := by
  have h := congrArg (fun x : FerroSpinGap.Vec l p => x.ofLp A) (topMat_proj_kBasis hp v)
  change (topMat l p *ᵥ v.ofLp) A =
    (∑ i : Fin (FerroSpinGap.kDim l p),
      inner ℝ (FerroSpinGap.kBasis l p i).1 v • (FerroSpinGap.kBasis l p i).1).ofLp A at h
  rw [h, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ C : FerroSpinGap.HSec l p, v.ofLp C * star ((FerroSpinGap.kBasis l p i).1.ofLp C) = _
  exact Finset.sum_congr rfl fun _ _ => by rw [star_trivial, mul_comm]

private lemma eigenvector_sum_repr_coord {l p : ℕ}
    (bH : OrthonormalBasis (FerroSpinGap.HSec l p) ℝ (FerroSpinGap.Vec l p))
    (v : FerroSpinGap.Vec l p) (B : FerroSpinGap.HSec l p) :
    ∑ j : FerroSpinGap.HSec l p, (∑ C : FerroSpinGap.HSec l p, (bH j).ofLp C * v.ofLp C) * (bH j).ofLp B =
      v.ofLp B := by
  have hr := congrArg (fun x : FerroSpinGap.Vec l p => x.ofLp B) (bH.sum_repr v)
  rw [WithLp.ofLp_sum, Finset.sum_apply] at hr
  rw [← hr]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, bH.repr_apply_apply]
  congr 1; rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = ∑ C : FerroSpinGap.HSec l p, v.ofLp C * star ((bH j).ofLp C)
  exact Finset.sum_congr rfl fun _ _ => by rw [star_trivial, mul_comm]

private lemma topSec_mul_heatSec_real {l p : ℕ} {t : ℝ}
    (hH : (FerroSpinGap.HMat l p).IsHermitian) (A B : FerroSpinGap.HSec l p) :
    (topSec l p * heatSec l p t) A B =
    ((∑ j : FerroSpinGap.HSec l p, Real.exp (-t * R l ^ 2 * hH.eigenvalues j) *
      (topMat l p *ᵥ (hH.eigenvectorBasis j).ofLp) A * (hH.eigenvectorBasis j).ofLp B : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, topSec]
  simp_rw [heatSec_apply_eigen hH.eigenvectorBasis hH.eigenvalues t (fun j => hH.mulVec_eigenvectorBasis j) _ B]
  rw [Complex.ofReal_sum]; simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun C _ => by ring

private lemma topSec_mul_heatSec_eq_aux {l p : ℕ} {t : ℝ} (hp : 2 * p ≤ V l)
    (hH : (FerroSpinGap.HMat l p).IsHermitian)
    (A B : FerroSpinGap.HSec l p) :
    (topSec l p * heatSec l p t) A B =
    ∑ i : Fin (FerroSpinGap.kDim l p),
      (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) : ℂ) *
        (((FerroSpinGap.kBasis l p i).1.ofLp A : ℂ)) *
        star (((FerroSpinGap.kBasis l p i).1.ofLp B : ℂ)) := by
  rw [topSec_mul_heatSec_real hH A B]
  have hsum_eq : ∑ j : FerroSpinGap.HSec l p, Real.exp (-t * R l ^ 2 * hH.eigenvalues j) *
      (topMat l p *ᵥ (hH.eigenvectorBasis j).ofLp) A * (hH.eigenvectorBasis j).ofLp B =
      ∑ i : Fin (FerroSpinGap.kDim l p),
        Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) *
          (FerroSpinGap.kBasis l p i).1.ofLp A * (FerroSpinGap.kBasis l p i).1.ofLp B := by
    rw [Finset.sum_congr rfl fun j _ => by
      rw [topMat_mulVec_apply_kBasis hp A (hH.eigenvectorBasis j),
        show -t * R l ^ 2 * hH.eigenvalues j = -(t * R l ^ 2) * hH.eigenvalues j by ring]]
    exact topSec_sum_eq_aux hH.eigenvalues (FerroSpinGap.kEval l p)
      (fun j C => (hH.eigenvectorBasis j).ofLp C) (fun i C => (FerroSpinGap.kBasis l p i).1.ofLp C)
      (t * R l ^ 2) A B
      (fun i => eigenvector_sum_repr_coord hH.eigenvectorBasis (FerroSpinGap.kBasis l p i).1 B)
      (fun i j hj => by
        have hz := kBasis_eigenvector_orth l p hH i j hj
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hz
        change ∑ C : FerroSpinGap.HSec l p, (hH.eigenvectorBasis j).ofLp C *
          star ((FerroSpinGap.kBasis l p i).1.ofLp C) = 0 at hz
        rw [← hz]; exact Finset.sum_congr rfl fun _ _ => by rw [star_trivial, mul_comm])
  rw [hsum_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; rw [Complex.star_def, Complex.conj_ofReal]

private lemma topSec_mul_heatSec_eq {l p : ℕ} {t : ℝ} (hp : 2 * p ≤ V l)
    (A B : FerroSpinGap.HSec l p) :
    (topSec l p * heatSec l p t) A B =
    ∑ i : Fin (FerroSpinGap.kDim l p),
      (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) : ℂ) *
        (((FerroSpinGap.kBasis l p i).1.ofLp A : ℂ)) *
        star (((FerroSpinGap.kBasis l p i).1.ofLp B : ℂ)) :=
  topSec_mul_heatSec_eq_aux hp (FerroSpinGap.HMat_isHermitian l p) A B

lemma rhoSec_spectral (sel : Bool) {t b : ℝ} (ht : 0 < t) (l p : ℕ) :
    ∃ (n : ℕ) (μ : Fin n → ℝ) (u : Fin n → (FerroSpinGap.HSec l p → ℂ)),
      (∀ i, 0 ≤ μ i) ∧
      (∀ i j, secInner (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ A B, rhoSec sel t b l p A B = ∑ i : Fin n, (μ i : ℂ) * u i A * star (u i B)) ∧
      (∑ i : Fin n, μ i = ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) := by
  cases sel with
  | false =>
    let hH := FerroSpinGap.HMat_isHermitian l p
    let bH := hH.eigenvectorBasis
    let lamH := hH.eigenvalues
    let eqv : Fin (Fintype.card (FerroSpinGap.HSec l p)) ≃ FerroSpinGap.HSec l p :=
      (Fintype.equivFin (FerroSpinGap.HSec l p)).symm
    let den : ℝ := ∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re
    have hden_pos : 0 < den := Finset.sum_pos (fun C _ => mul_pos (Real.exp_pos _) (heat_diag_pos l t C)) Finset.univ_nonempty
    let μ : Fin (Fintype.card (FerroSpinGap.HSec l p)) → ℝ :=
      fun i => (Real.exp (-b * (p : ℝ)) / den) * Real.exp (-t * R l ^ 2 * lamH (eqv i))
    let u : Fin (Fintype.card (FerroSpinGap.HSec l p)) → (FerroSpinGap.HSec l p → ℂ) :=
      fun i A => ((bH (eqv i)).ofLp A : ℂ)
    refine ⟨Fintype.card (FerroSpinGap.HSec l p), μ, u,
      fun i => mul_nonneg (div_nonneg (Real.exp_pos _).le hden_pos.le) (Real.exp_pos _).le,
      fun i j => by
        have horth := onb_inner_ite_s bH (eqv i) (eqv j)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
        unfold secInner; dsimp [u]
        have hc := congrArg (fun x : ℝ => (x : ℂ)) horth
        simp only [star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] at hc
        convert hc using 1
        · exact Finset.sum_congr rfl fun A _ => by rw [Complex.conj_ofReal, mul_comm]
        · by_cases h : i = j <;> simp [h, eqv.injective.eq_iff],
      fun A B => by
        rw [rhoSec_false_eq_mul ht.le, Matrix.smul_apply, smul_eq_mul,
          heatSec_apply_eigen bH lamH t (fun j => hH.mulVec_eigenvectorBasis j) A B,
          Complex.ofReal_sum, Finset.mul_sum]
        refine (Fintype.sum_equiv eqv _ _ fun i => ?_).symm
        dsimp [μ, u, den]
        rw [Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
        ring,
      by
        have hdiag : ∀ A : FerroSpinGap.HSec l p, (rhoSec false t b l p A A).re =
            ∑ i, μ i * ((bH (eqv i)).ofLp A) ^ 2 := fun A => by
          rw [rhoSec_false_eq_mul ht.le, Matrix.smul_apply, smul_eq_mul,
            heatSec_apply_eigen bH lamH t (fun j => hH.mulVec_eigenvectorBasis j) A A,
            ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
          exact (Fintype.sum_equiv eqv _ _ fun i => by dsimp [μ]; ring).symm
        simp_rw [hdiag]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        have h1 : ‖bH (eqv i)‖ = 1 := bH.orthonormal.1 (eqv i)
        have h2 : ∑ A : FerroSpinGap.HSec l p, ((bH (eqv i)).ofLp A) ^ 2 = 1 := by
          have := congrArg (· ^ 2) h1
          rw [one_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        rw [h2, mul_one]⟩
  | true =>
    by_cases hp : 2 * p ≤ V l
    · let kb := FerroSpinGap.kBasis l p
      let den : ℝ := (Matrix.trace (heat l t)).re
      have hden_pos : 0 < den := trace_heat_pos l t ht.le
      let μ : Fin (FerroSpinGap.kDim l p) → ℝ :=
        fun i => (((V l : ℝ) - 2 * p + 1) / den) * Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i)
      let u : Fin (FerroSpinGap.kDim l p) → (FerroSpinGap.HSec l p → ℂ) :=
        fun i A => ((kb i).1.ofLp A : ℂ)
      refine ⟨FerroSpinGap.kDim l p, μ, u,
        fun i => mul_nonneg (div_nonneg (by linarith [show (2 : ℝ) * p ≤ V l by exact_mod_cast hp]) hden_pos.le) (Real.exp_pos _).le,
        fun i j => by
          have horth := onb_inner_ite_s kb i j
          rw [show inner ℝ (kb i) (kb j) = inner ℝ (kb i).1 (kb j).1 from rfl,
            EuclideanSpace.inner_eq_star_dotProduct] at horth
          unfold secInner; dsimp [u]
          have hc := congrArg (fun x : ℝ => (x : ℂ)) horth
          simp only [star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] at hc
          convert hc using 1
          · exact Finset.sum_congr rfl fun A _ => by rw [Complex.conj_ofReal, mul_comm]
          · by_cases h : i = j <;> simp [h],
        fun A B => by
          rw [rhoSec_true_eq_mul ht.le hp, Matrix.smul_apply, smul_eq_mul, topSec_mul_heatSec_eq hp A B, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by dsimp [μ, u, den]; push_cast; ring,
        by
          have hdiag : ∀ A : FerroSpinGap.HSec l p, (rhoSec true t b l p A A).re =
              ∑ i : Fin (FerroSpinGap.kDim l p), μ i * ((kb i).1.ofLp A) ^ 2 := fun A => by
            rw [rhoSec_true_eq_mul ht.le hp, Matrix.smul_apply, smul_eq_mul, topSec_mul_heatSec_eq hp A A, Finset.mul_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [μ, den]; rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
              ← Complex.ofReal_mul, Complex.ofReal_re]; ring
          simp_rw [hdiag]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          have h1 : ‖(kb i).1‖ = 1 := kb.orthonormal.1 i
          have h2 : ∑ A : FerroSpinGap.HSec l p, ((kb i).1.ofLp A) ^ 2 = 1 := by
            have := congrArg (· ^ 2) h1
            rw [one_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          rw [h2, mul_one]⟩
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun A B => by simp [rhoSec, rho, A.2, hp],
        by
          symm
          exact Finset.sum_eq_zero fun A _ => by
            simp only [rhoSec, rho, Matrix.of_apply, ↓reduceIte, A.2, hp, and_false, Complex.zero_re]⟩

lemma tendsto_vVec_sub_psi (sel : Bool) (p : ℕ) (a : O) (ha : keepOcc sel p a) :
    Filter.Tendsto (fun l : ℕ => secNorm (vVec sel l p a ha.1 - psi l a ha.1))
      Filter.atTop (nhds 0) := by
  cases sel with
  | false => simp [vVec, secNorm, secNormSq]
  | true =>
    have h0 : a 0 = 0 := ha.2.resolve_left (by decide)
    have hR_at : Filter.Tendsto R Filter.atTop Filter.atTop := by
      unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hV_at := tendsto_V_atTop_s
    have hden_at : Filter.Tendsto (fun l : ℕ => Real.sqrt ((V l : ℝ) * ((V l : ℝ) - 2 * (p : ℝ) + 2)))
        Filter.atTop Filter.atTop :=
      tendsto_sqrt_atTop_s.comp (Filter.tendsto_atTop.mpr fun c => by
        filter_upwards [hV_at.eventually_ge_atTop (max c 0), hV_at.eventually_ge_atTop (2 * (p : ℝ))] with l h1 h2
        nlinarith [le_max_left c 0, le_max_right c 0])
    let M : ℕ := a.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => secNorm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨max (2 * p) (M + 1), fun l hl => by
        have h2p : 2 * p ≤ V l := ((le_max_left _ _).trans hl).trans (by
          unfold V; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))
        have hsup : ∀ k ∈ a.support, ∀ i : Fin 3, (k i).natAbs < l + 3 := fun k hk i => by
          have := (Finset.le_sup (f := fun i : Fin 3 => (k i).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk)
          have := (le_max_right _ _).trans hl; omega
        exact topSec_psi_approx_of_zero_eq h2p a ha.1 h0 hsup⟩)
      (tendsto_const_nhds.div_atTop hden_at)

private lemma tendsto_psi_norm_s (p : ℕ) (a : O) (ha : number a = p) :
    Filter.Tendsto (fun l : ℕ => secNorm (psi l a ha)) Filter.atTop (nhds 1) := by
  let M : ℕ := a.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
  have hsq : Filter.Tendsto (fun l : ℕ => secNormSq (psi l a ha)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun l : ℕ => ‖secInner (psi l a ha) (psi l a ha) - 1‖) Filter.atTop (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨2 * M, fun l hl => by
          simpa using psi_inner_eq l a a ha ha fun k1 hk1 k2 hk2 i => by
            have h1 : (k1 i).natAbs ≤ M := (Finset.le_sup (f := fun i : Fin 3 => (k1 i).natAbs) (Finset.mem_univ i)).trans
              (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk1)
            have h2 : (k2 i).natAbs ≤ M := (Finset.le_sup (f := fun i : Fin 3 => (k2 i).natAbs) (Finset.mem_univ i)).trans
              (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk2)
            omega⟩)
        (tendsto_const_nhds.div_atTop tendsto_V_atTop_s)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) h0)
    rw [← secNormSq_eq_secInner_c, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  have h := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at h
  exact h

lemma tendsto_vVec_inner (sel : Bool) (p : ℕ) (a b' : O) (ha : keepOcc sel p a) (hb' : keepOcc sel p b') :
    Filter.Tendsto (fun l : ℕ => secInner (vVec sel l p a ha.1) (vVec sel l p b' hb'.1))
      Filter.atTop (nhds (if a = b' then 1 else 0)) := by
  let M1 : ℕ := a.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
  let M2 : ℕ := b'.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
  let M : ℕ := max M1 M2
  have hpsi : Filter.Tendsto (fun l : ℕ =>
      ‖secInner (psi l a ha.1) (psi l b' hb'.1) - if a = b' then 1 else 0‖) Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨2 * M, fun l hl => psi_inner_eq l a b' ha.1 hb'.1 fun k1 hk1 k2 hk2 i => by
        have h1 : (k1 i).natAbs ≤ M1 := (Finset.le_sup (f := fun i : Fin 3 => (k1 i).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk1)
        have h2 : (k2 i).natAbs ≤ M2 := (Finset.le_sup (f := fun i : Fin 3 => (k2 i).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk2)
        have hM1 : M1 ≤ M := le_max_left M1 M2
        have hM2 : M2 ≤ M := le_max_right M1 M2
        omega⟩)
      (tendsto_const_nhds.div_atTop tendsto_V_atTop_s)
  have hna : Filter.Tendsto (fun l : ℕ => secNorm (psi l a ha.1)) Filter.atTop (nhds 1) :=
    tendsto_psi_norm_s p a ha.1
  have hnb : Filter.Tendsto (fun l : ℕ => secNorm (vVec sel l p b' hb'.1)) Filter.atTop (nhds 1) := by
    have hpb := tendsto_psi_norm_s p b' hb'.1
    have h0 : Filter.Tendsto (fun l : ℕ => ‖secNorm (vVec sel l p b' hb'.1) - secNorm (psi l b' hb'.1)‖) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun l => by
        rw [Real.norm_eq_abs]; refine abs_le.mpr ⟨?_, ?_⟩
        · have h := secNorm_add_le (vVec sel l p b' hb'.1) (psi l b' hb'.1 - vVec sel l p b' hb'.1)
          rw [show vVec sel l p b' hb'.1 + (psi l b' hb'.1 - vVec sel l p b' hb'.1) = psi l b' hb'.1 by funext A; simp,
            secNorm_sub_comm_s] at h; linarith
        · have h := secNorm_add_le (vVec sel l p b' hb'.1 - psi l b' hb'.1) (psi l b' hb'.1)
          rw [show (vVec sel l p b' hb'.1 - psi l b' hb'.1) + psi l b' hb'.1 = vVec sel l p b' hb'.1 by funext A; simp] at h; linarith)
        (tendsto_vVec_sub_psi sel p b' hb')
    have h1 : Filter.Tendsto (fun l : ℕ => secNorm (vVec sel l p b' hb'.1) - secNorm (psi l b' hb'.1)) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h0)
    simpa using h1.add hpb
  have hbd : ∀ l : ℕ, ‖secInner (vVec sel l p a ha.1) (vVec sel l p b' hb'.1) - if a = b' then 1 else 0‖ ≤
      (secNorm (vVec sel l p a ha.1 - psi l a ha.1) * secNorm (vVec sel l p b' hb'.1) +
        secNorm (psi l a ha.1) * secNorm (vVec sel l p b' hb'.1 - psi l b' hb'.1)) +
      ‖secInner (psi l a ha.1) (psi l b' hb'.1) - if a = b' then 1 else 0‖ := fun l => by
    have htri : secInner (vVec sel l p a ha.1) (vVec sel l p b' hb'.1) - (if a = b' then 1 else 0) =
        secInner (vVec sel l p a ha.1 - psi l a ha.1) (vVec sel l p b' hb'.1) +
        secInner (psi l a ha.1) (vVec sel l p b' hb'.1 - psi l b' hb'.1) +
        (secInner (psi l a ha.1) (psi l b' hb'.1) - if a = b' then 1 else 0) := by
      unfold secInner; simp_rw [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [htri]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (secInner_norm_le _ _) (secInner_norm_le _ _))) le_rfl)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbd ?_)
  simpa using (((tendsto_vVec_sub_psi sel p a ha).mul hnb).add (hna.mul (tendsto_vVec_sub_psi sel p b' hb'))).add hpsi

private lemma tendsto_vVec_inner_heat (sel : Bool) {t : ℝ} (ht : 0 < t) (p : ℕ)
    (a b' : O) (ha : keepOcc sel p a) (hb' : keepOcc sel p b') :
    Filter.Tendsto (fun l : ℕ =>
      secInner (vVec sel l p a ha.1) (heatSec l p t *ᵥ vVec sel l p b' hb'.1))
      Filter.atTop (nhds (if a = b' then (Real.exp (-t * energy a) : ℂ) else 0)) := by
  have hR_at : Filter.Tendsto R Filter.atTop Filter.atTop := by
    unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hheat_norm : ∀ l : ℕ, ∀ u : FerroSpinGap.HSec l p → ℂ,
      secNorm (heatSec l p t *ᵥ u) ≤ secNorm u := fun l u =>
    secMat_mulVec_norm_le_of_re_nonpos (by rw [Complex.ofReal_re]; nlinarith [sq_nonneg (R l)]) u
  have hheat_v : Filter.Tendsto (fun l : ℕ =>
      secNorm (heatSec l p t *ᵥ vVec sel l p b' hb'.1 -
        (Real.exp (-t * enLat l b') : ℂ) • vVec sel l p b' hb'.1)) Filter.atTop (nhds 0) := by
    have hbd : Filter.Tendsto (fun l : ℕ =>
        2 * secNorm (vVec sel l p b' hb'.1 - psi l b' hb'.1) + t * defectBound p b' / Real.sqrt (R l))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_vVec_sub_psi sel p b' hb').const_mul 2).add
        (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop_s.comp hR_at))
    refine squeeze_zero (fun _ => secNorm_nonneg _) (fun l => ?_) hbd
    have hid : heatSec l p t *ᵥ vVec sel l p b' hb'.1 - (Real.exp (-t * enLat l b') : ℂ) • vVec sel l p b' hb'.1 =
        heatSec l p t *ᵥ (vVec sel l p b' hb'.1 - psi l b' hb'.1) +
        (heatSec l p t *ᵥ psi l b' hb'.1 - (Real.exp (-t * enLat l b') : ℂ) • psi l b' hb'.1) +
        (Real.exp (-t * enLat l b') : ℂ) • (psi l b' hb'.1 - vVec sel l p b' hb'.1) := by
      funext A; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]; ring
    rw [hid]
    have h1 := secNorm_add_le (heatSec l p t *ᵥ (vVec sel l p b' hb'.1 - psi l b' hb'.1) +
      (heatSec l p t *ᵥ psi l b' hb'.1 - (Real.exp (-t * enLat l b') : ℂ) • psi l b' hb'.1))
      ((Real.exp (-t * enLat l b') : ℂ) • (psi l b' hb'.1 - vVec sel l p b' hb'.1))
    have h2 := secNorm_add_le (heatSec l p t *ᵥ (vVec sel l p b' hb'.1 - psi l b' hb'.1))
      (heatSec l p t *ᵥ psi l b' hb'.1 - (Real.exp (-t * enLat l b') : ℂ) • psi l b' hb'.1)
    have h3 : secNorm ((Real.exp (-t * enLat l b') : ℂ) • (psi l b' hb'.1 - vVec sel l p b' hb'.1)) ≤
        secNorm (vVec sel l p b' hb'.1 - psi l b' hb'.1) := by
      rw [secNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle1 : Real.exp (-t * enLat l b') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [enLat_nonneg l b'])
      rw [secNorm_sub_comm_s]; exact mul_le_of_le_one_left (secNorm_nonneg _) hle1
    linarith [hheat_norm l (vVec sel l p b' hb'.1 - psi l b' hb'.1), heatSec_psi_approx l b' hb'.1 ht.le]
  have hna : Filter.Tendsto (fun l : ℕ => secNorm (vVec sel l p a ha.1)) Filter.atTop (nhds 1) := by
    have hsq : Filter.Tendsto (fun l : ℕ => secNormSq (vVec sel l p a ha.1)) Filter.atTop (nhds 1) := by
      have h := tendsto_vVec_inner sel p a a ha ha
      rw [ite_eq_left rfl] at h
      have hre := (Complex.continuous_re.tendsto 1).comp h
      refine hre.congr fun l => ?_
      change (secInner (vVec sel l p a ha.1) (vVec sel l p a ha.1)).re = secNormSq _
      rw [← secNormSq_eq_secInner_c, Complex.ofReal_re]
    have h := (Real.continuous_sqrt.tendsto 1).comp hsq
    rw [Real.sqrt_one] at h; exact h
  have hmain : Filter.Tendsto (fun l : ℕ =>
      (Real.exp (-t * enLat l b') : ℂ) * secInner (vVec sel l p a ha.1) (vVec sel l p b' hb'.1))
      Filter.atTop (nhds (if a = b' then (Real.exp (-t * energy a) : ℂ) else 0)) := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := -t)).mul (tendsto_enLat b')))
    have h2 := h1.mul (tendsto_vVec_inner sel p a b' ha hb')
    by_cases hab : a = b'
    · subst hab; simpa using h2
    · simpa [hab] using h2
  have herr_bd : ∀ l : ℕ,
      ‖secInner (vVec sel l p a ha.1) (heatSec l p t *ᵥ vVec sel l p b' hb'.1) -
        (Real.exp (-t * enLat l b') : ℂ) * secInner (vVec sel l p a ha.1) (vVec sel l p b' hb'.1)‖ ≤
      secNorm (vVec sel l p a ha.1) *
        secNorm (heatSec l p t *ᵥ vVec sel l p b' hb'.1 - (Real.exp (-t * enLat l b') : ℂ) • vVec sel l p b' hb'.1) := fun l => by
    rw [← secInner_smul_right_s, ← secInner_sub_right_s]
    exact secInner_norm_le _ _
  have herr : Filter.Tendsto (fun l : ℕ =>
      ‖secInner (vVec sel l p a ha.1) (heatSec l p t *ᵥ vVec sel l p b' hb'.1) -
        (Real.exp (-t * enLat l b') : ℂ) * secInner (vVec sel l p a ha.1) (vVec sel l p b' hb'.1)‖)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) herr_bd (by simpa using hna.mul hheat_v)
  have h0 : Filter.Tendsto (fun l : ℕ =>
      secInner (vVec sel l p a ha.1) (heatSec l p t *ᵥ vVec sel l p b' hb'.1) -
        (Real.exp (-t * enLat l b') : ℂ) * secInner (vVec sel l p a ha.1) (vVec sel l p b' hb'.1))
      Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using herr)
  simpa using h0.add hmain

lemma tendsto_vVec_rhoSec_vVec (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ)
    (a b' : O) (ha : keepOcc sel p a) (hb' : keepOcc sel p b') :
    Filter.Tendsto (fun l : ℕ =>
      secInner (vVec sel l p a ha.1) (rhoSec sel t b l p *ᵥ vVec sel l p b' hb'.1))
      Filter.atTop (nhds (if a = b' then ((w sel t b a / Zcont sel t b : ℝ) : ℂ) else 0)) := by
  have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
  have hinner_heat := tendsto_vVec_inner_heat sel ht p a b' ha hb'
  cases sel with
  | false =>
    have hcoeff : Filter.Tendsto (fun l : ℕ =>
        ((Real.exp (-b * (p : ℝ)) / (∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re) : ℝ) : ℂ))
        Filter.atTop (nhds ((Real.exp (-b * (p : ℝ)) / Zcont false t b : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div (tendsto_part_false ht hb) hZ_pos.ne')
    have hlim := hcoeff.mul hinner_heat
    have hrhs : ((Real.exp (-b * (p : ℝ)) / Zcont false t b : ℝ) : ℂ) *
        (if a = b' then (Real.exp (-t * energy a) : ℂ) else 0) =
        if a = b' then ((w false t b a / Zcont false t b : ℝ) : ℂ) else 0 := by
      by_cases hab : a = b'
      · subst hab; simp only [↓reduceIte]; unfold w; simp only [Bool.false_eq_true, ↓reduceIte, ha.1]
        rw [← Complex.ofReal_mul]; congr 1
        rw [show -t * energy a - b * (p : ℝ) = -b * (p : ℝ) + -t * energy a by ring, Real.exp_add]; ring
      · simp [hab]
    rw [hrhs] at hlim
    refine hlim.congr fun l => ?_
    rw [rhoSec_false_eq_mul ht.le, Matrix.smul_mulVec, secInner_smul_right_s]
  | true =>
    have hV_at := tendsto_V_atTop_s
    have hratio : Filter.Tendsto (fun l : ℕ => ((V l : ℝ) - 2 * p + 1) / ((V l : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have heq : (fun l : ℕ => ((V l : ℝ) - 2 * p + 1) / ((V l : ℝ) + 1)) =
          fun l => 1 - 2 * (p : ℝ) / ((V l : ℝ) + 1) := funext fun l => by
        have hne : (V l : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [heq]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 hV_at))
    have hcoeff : Filter.Tendsto (fun l : ℕ =>
        ((((V l : ℝ) - 2 * p + 1) / (Matrix.trace (heat l t)).re : ℝ) : ℂ))
        Filter.atTop (nhds ((1 / Zcont true t b : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      have heq : (fun l : ℕ => ((V l : ℝ) - 2 * p + 1) / (Matrix.trace (heat l t)).re) =
          fun l => (((V l : ℝ) - 2 * p + 1) / ((V l : ℝ) + 1)) / ((Matrix.trace (heat l t)).re / ((V l : ℝ) + 1)) :=
        funext fun l => by
          have hne : (V l : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
      rw [heq]; exact hratio.div (tendsto_part_true ht hb) hZ_pos.ne'
    have hlim := hcoeff.mul hinner_heat
    have hrhs : ((1 / Zcont true t b : ℝ) : ℂ) * (if a = b' then (Real.exp (-t * energy a) : ℂ) else 0) =
        if a = b' then ((w true t b a / Zcont true t b : ℝ) : ℂ) else 0 := by
      by_cases hab : a = b'
      · subst hab; simp only [↓reduceIte]; unfold w; simp only [↓reduceIte, ha.2.resolve_left (by decide)]
        rw [← Complex.ofReal_mul]; congr 1; ring
      · simp [hab]
    rw [hrhs] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨2 * p, fun l hl => ?_⟩)
    have h2p : 2 * p ≤ V l := hl.trans (by
      unfold V; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))
    dsimp only
    have hmul := @rhoSec_true_eq_mul l p t b ht.le h2p
    rw [hmul, show (((((V l : ℝ) - 2 * p + 1) / (Matrix.trace (heat l t)).re : ℝ) : ℂ) •
        (topSec l p * heatSec l p t)) *ᵥ vVec true l p b' hb'.1 =
      ((((V l : ℝ) - 2 * p + 1) / (Matrix.trace (heat l t)).re : ℝ) : ℂ) •
        (topSec l p *ᵥ (heatSec l p t *ᵥ vVec true l p b' hb'.1)) by
      funext A; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        Pi.smul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      secInner_smul_right_s]
    refine congrArg (fun x : ℂ => ((((V l : ℝ) - 2 * p + 1) / (Matrix.trace (heat l t)).re : ℝ) : ℂ) * x) ?_
    have hself : topSec l p *ᵥ vVec true l p a ha.1 = vVec true l p a ha.1 := by
      funext A; apply Complex.ext
      · have hre := topMat_mulVec_of_mem_KSub h2p (topMat l p *ᵥ fun B => (psi l a ha.1 B).re)
          (topMat_mulVec_mem_KSub h2p _)
        simpa [vVec, Matrix.mulVec, dotProduct, topSec, Complex.re_sum] using congrFun hre A
      · have him := topMat_mulVec_of_mem_KSub h2p (topMat l p *ᵥ fun B => (psi l a ha.1 B).im)
          (topMat_mulVec_mem_KSub h2p _)
        simpa [vVec, Matrix.mulVec, dotProduct, topSec, Complex.im_sum] using congrFun him A
    have hdot : ∀ u w : FerroSpinGap.HSec l p → ℂ,
        secInner u (topSec l p *ᵥ w) = secInner (topSec l p *ᵥ u) w := fun u w => by
      unfold secInner; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
      simp only [topSec, Complex.star_def, map_mul, Complex.conj_ofReal, topMat_symm_s l p C D]; ring
    rw [hdot, hself]

lemma tendsto_trace_rhoSec (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ) :
    Filter.Tendsto (fun l : ℕ => ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re)
      Filter.atTop (nhds ((if sel then Wfree t p else Real.exp (-b * (p : ℝ)) * Tfree t p) / Zcont sel t b)) := by
  have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
  cases sel with
  | false =>
    have h1 := (tendsto_const_nhds (x := Real.exp (-b * (p : ℝ))).mul (tendsto_trace_heatSec_eq ht hb p)).div
      (tendsto_part_false ht hb) hZ_pos.ne'
    refine h1.congr fun l => ?_
    simp_rw [rhoSec_false_eq_mul ht.le, Matrix.smul_apply, smul_eq_mul]
    have htr : ∑ A : FerroSpinGap.HSec l p,
        (((Real.exp (-b * (p : ℝ)) / ∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re : ℝ) : ℂ) *
          heatSec l p t A A).re =
        (Real.exp (-b * (p : ℝ)) / ∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re) *
          (Matrix.trace (heatSec l p t)).re := by
      simp_rw [← Complex.re_sum, ← Finset.mul_sum]
      change (((Real.exp (-b * (p : ℝ)) / _ : ℝ) : ℂ) * Matrix.trace (heatSec l p t)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htr]; dsimp only [Pi.div_apply]; rw [div_mul_eq_mul_div]
  | true =>
    have hV_at := tendsto_V_atTop_s
    have hratio : Filter.Tendsto (fun l : ℕ => ((V l : ℝ) - 2 * p + 1) / ((V l : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have heq : (fun l : ℕ => ((V l : ℝ) - 2 * p + 1) / ((V l : ℝ) + 1)) =
          fun l => 1 - 2 * (p : ℝ) / ((V l : ℝ) + 1) := funext fun l => by
        have hne : (V l : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [heq]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 hV_at))
    have h1 := (hratio.mul (tendsto_W_eq ht hb p)).div (tendsto_part_true ht hb) hZ_pos.ne'
    simpa only [one_mul, ↓reduceIte] using h1.congr' (Filter.eventually_atTop.mpr ⟨2 * p, fun l hl => by
      have h2p : 2 * p ≤ V l := hl.trans (by
        unfold V; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))
      have hsum : ∑ A : FerroSpinGap.HSec l p, (rhoSec true t b l p A A).re =
          (((V l : ℝ) - 2 * p + 1) * FerroSpinGap.W l (t * R l ^ 2) p) / (Matrix.trace (heat l t)).re := by
        have h := congrArg Complex.re (trace_rho_sector_true_eq (t := t) (b := b) h2p)
        rw [Complex.re_sum, Complex.ofReal_re] at h
        rw [← h]; exact Finset.sum_bij (fun A _ => A.1)
          (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq)
          (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      dsimp only [Pi.div_apply]; rw [hsum]
      have hne : (V l : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]⟩)

lemma free_sector_weight_eq (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ) :
    (∑' a : {a : O // keepOcc sel p a}, w sel t b a.1) =
    if sel then Wfree t p else Real.exp (-b * (p : ℝ)) * Tfree t p := by
  cases sel with
  | true =>
    unfold Wfree
    rw [← tsum_subtype_eq_of_support_subset (f := fun a : O => if number a = p ∧ a 0 = 0 then Real.exp (-t * energy a) else 0)
      (s := {a : O | keepOcc true p a}) fun a ha => by
        by_contra h
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_imp] at ha
        exact h ⟨ha.1.1, Or.inr ha.1.2⟩]
    exact tsum_congr fun ⟨a, ha1, ha2⟩ => by unfold w; simp [ha2.resolve_left (by decide), ha1]
  | false =>
    unfold Tfree; rw [← tsum_mul_left]
    rw [← tsum_subtype_eq_of_support_subset (f := fun a : O => Real.exp (-b * (p : ℝ)) * (if number a = p then Real.exp (-t * energy a) else 0))
      (s := {a : O | keepOcc false p a}) fun a ha => by
        by_contra h
        simp only [Function.mem_support, ne_eq, mul_eq_zero, ite_eq_right_iff, not_or, not_imp] at ha
        exact h ⟨ha.2.1, Or.inl rfl⟩]
    exact tsum_congr fun ⟨a, ha1, _⟩ => by
      unfold w; simp only [Bool.false_eq_true, ↓reduceIte, ha1, ← Real.exp_add]; congr 1; ring

lemma sector_proj_residual_tendsto (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ)
    (S : Finset {a : O // keepOcc sel p a}) :
    Filter.Tendsto (fun l : ℕ =>
      let v := fun a : {a : O // keepOcc sel p a} => vVec sel l p a.1 a.2.1
      (∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) -
      2 * (∑ a ∈ S, (secInner (v a) (rhoSec sel t b l p *ᵥ v a)).re) +
      (∑ a ∈ S, ∑ b' ∈ S,
        (secInner (v b') (rhoSec sel t b l p *ᵥ v a) * secInner (v a) (v b')).re))
      Filter.atTop (nhds (((∑' a : {a : O // keepOcc sel p a}, w sel t b a.1) -
        ∑ a ∈ S, w sel t b a.1) / Zcont sel t b)) := by
  have h1 := tendsto_trace_rhoSec sel ht hb p
  rw [← free_sector_weight_eq sel ht hb p] at h1
  have h2 : Filter.Tendsto (fun l : ℕ =>
      ∑ a ∈ S, (secInner (vVec sel l p a.1 a.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1)).re)
      Filter.atTop (nhds (∑ a ∈ S, w sel t b a.1 / Zcont sel t b)) :=
    tendsto_finset_sum_rs S _ _ fun a _ => by
      have h := (Complex.continuous_re.tendsto _).comp (tendsto_vVec_rhoSec_vVec sel ht hb p a.1 a.1 a.2 a.2)
      simp only [Function.comp_def, ↓reduceIte, Complex.ofReal_re] at h
      exact h
  have h3 : Filter.Tendsto (fun l : ℕ =>
      ∑ a ∈ S, ∑ b' ∈ S,
        (secInner (vVec sel l p b'.1 b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1) *
          secInner (vVec sel l p a.1 a.2.1) (vVec sel l p b'.1 b'.2.1)).re)
      Filter.atTop (nhds (∑ a ∈ S, w sel t b a.1 / Zcont sel t b)) :=
    tendsto_finset_sum_rs S _ _ fun a ha => by
      have hi : Filter.Tendsto (fun l : ℕ =>
          ∑ b' ∈ S, (secInner (vVec sel l p b'.1 b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1) *
            secInner (vVec sel l p a.1 a.2.1) (vVec sel l p b'.1 b'.2.1)).re)
          Filter.atTop (nhds (∑ b' ∈ S, ((if b' = a then ((w sel t b b'.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
            (if a = b' then (1 : ℂ) else 0)).re)) :=
        tendsto_finset_sum_rs S _ _ fun b' _ => by
          have ha1 := tendsto_vVec_rhoSec_vVec sel ht hb p b'.1 a.1 b'.2 a.2
          have ha2 := tendsto_vVec_inner sel p a.1 b'.1 a.2 b'.2
          have hc1 : (if b'.1 = a.1 then ((w sel t b b'.1 / Zcont sel t b : ℝ) : ℂ) else 0) =
              if b' = a then ((w sel t b b'.1 / Zcont sel t b : ℝ) : ℂ) else 0 := by
            by_cases h : b' = a
            · simp [h]
            · simp [h, show b'.1 ≠ a.1 from fun he => h (Subtype.ext he)]
          have hc2 : (if a.1 = b'.1 then (1 : ℂ) else 0) = if a = b' then 1 else 0 := by
            by_cases h : a = b'
            · simp [h]
            · simp [h, show a.1 ≠ b'.1 from fun he => h (Subtype.ext he)]
          rw [hc1] at ha1; rw [hc2] at ha2
          exact Complex.continuous_re.tendsto _ |>.comp (ha1.mul ha2)
      have hsimp : ∑ b' ∈ S, ((if b' = a then ((w sel t b b'.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
          (if a = b' then (1 : ℂ) else 0)).re = w sel t b a.1 / Zcont sel t b := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b' _ hne; simp [hne]
        · intro h; exact absurd ha h
      rwa [hsimp] at hi
  have hlim := (h1.sub (h2.const_mul 2)).add h3
  have hrhs : (∑' a : {a : O // keepOcc sel p a}, w sel t b a.1) / Zcont sel t b -
      2 * (∑ a ∈ S, w sel t b a.1 / Zcont sel t b) + ∑ a ∈ S, w sel t b a.1 / Zcont sel t b =
      ((∑' a : {a : O // keepOcc sel p a}, w sel t b a.1) - ∑ a ∈ S, w sel t b a.1) / Zcont sel t b := by
    rw [← Finset.sum_div]; ring
  rwa [hrhs] at hlim

private lemma res_normSq_expand {l p : ℕ} {α : Type*} (S : Finset α)
    (v : α → (FerroSpinGap.HSec l p → ℂ)) (u : FerroSpinGap.HSec l p → ℂ) (hu : secNormSq u = 1) :
    (secNormSq (fun A => u A - ∑ a ∈ S, secInner (v a) u * v a A) : ℂ) =
      1 - 2 * ((∑ a ∈ S, ‖secInner (v a) u‖ ^ 2 : ℝ) : ℂ) +
      ∑ a ∈ S, ∑ b' ∈ S, star (secInner (v a) u) * secInner (v b') u * secInner (v a) (v b') := by
  let c : α → ℂ := fun a => secInner (v a) u
  let wv : FerroSpinGap.HSec l p → ℂ := fun A => ∑ a ∈ S, c a * v a A
  have h1 : (secNormSq (fun A => u A - wv A) : ℂ) =
      ∑ A, star (u A - wv A) * (u A - wv A) := secNormSq_eq_secInner_c _
  change (secNormSq (fun A => u A - wv A) : ℂ) =
    1 - 2 * ((∑ a ∈ S, ‖c a‖ ^ 2 : ℝ) : ℂ) +
    ∑ a ∈ S, ∑ b' ∈ S, star (c a) * c b' * secInner (v a) (v b')
  rw [h1]
  simp_rw [star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hA : ∑ A, star (u A) * u A = 1 := by
    rw [show (∑ A, star (u A) * u A) = secInner u u from rfl, ← secNormSq_eq_secInner_c, hu, Complex.ofReal_one]
  have hB : ∑ A, star (u A) * wv A = ∑ a ∈ S, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
    change ∑ A, star (u A) * (∑ a ∈ S, c a * v a A) = _
    rw [Finset.sum_congr rfl fun A _ => Finset.mul_sum S _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ A, star (u A) * (c a * v a A) = c a * star (c a) := by
      change _ = c a * star (secInner (v a) u)
      unfold secInner; rw [star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by rw [star_mul, star_star]; ring
    rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hC : ∑ A, star (wv A) * u A = ∑ a ∈ S, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
    change ∑ A, star (∑ a ∈ S, c a * v a A) * u A = _
    rw [Finset.sum_congr rfl fun A _ => by rw [star_sum, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ A, star (c a * v a A) * u A = star (c a) * c a := by
      change _ = star (c a) * secInner (v a) u
      unfold secInner; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by rw [star_mul]; ring
    rw [this, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hD : ∑ A, star (wv A) * wv A =
      ∑ a ∈ S, ∑ b' ∈ S, star (c a) * c b' * secInner (v a) (v b') := by
    change ∑ A, star (∑ a ∈ S, c a * v a A) * (∑ b' ∈ S, c b' * v b' A) = _
    rw [Finset.sum_congr rfl fun A _ => by
      rw [star_sum, Finset.sum_mul]]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun A _ => Finset.mul_sum S _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    unfold secInner; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by rw [star_mul]; ring
  rw [hA, hB, hC, hD, Complex.ofReal_sum]; ring

lemma sum_mu_res_normSq_eq {l p n : ℕ} (μ : Fin n → ℝ) (u : Fin n → (FerroSpinGap.HSec l p → ℂ))
    (rhoP : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ)
    (hmat : ∀ A B, rhoP A B = ∑ i : Fin n, (μ i : ℂ) * u i A * star (u i B))
    (htr : ∑ i : Fin n, μ i = ∑ A : FerroSpinGap.HSec l p, (rhoP A A).re)
    (horth : ∀ i, secNormSq (u i) = 1)
    {α : Type*} (S : Finset α) (v : α → (FerroSpinGap.HSec l p → ℂ)) :
    let wRes : Fin n → (FerroSpinGap.HSec l p → ℂ) :=
      fun i A => u i A - ∑ a ∈ S, secInner (v a) (u i) * v a A
    ∑ i : Fin n, μ i * secNormSq (wRes i) =
      (∑ A : FerroSpinGap.HSec l p, (rhoP A A).re) -
      2 * (∑ a ∈ S, (secInner (v a) (rhoP *ᵥ v a)).re) +
      (∑ a ∈ S, ∑ b' ∈ S, (secInner (v b') (rhoP *ᵥ v a) * secInner (v a) (v b')).re) := by
  intro wRes
  have hq : ∀ a b' : α,
      ∑ i : Fin n, (μ i : ℂ) * secInner (v b') (u i) * secInner (u i) (v a) =
      secInner (v b') (rhoP *ᵥ v a) := fun a b' => by
    unfold secInner
    calc ∑ i, (μ i : ℂ) * (∑ A, star (v b' A) * u i A) * (∑ B, star (u i B) * v a B)
        = ∑ i, ∑ A, ∑ B, (μ i : ℂ) * (star (v b' A) * u i A) * (star (u i B) * v a B) :=
          Finset.sum_congr rfl fun i _ =>
            calc (μ i : ℂ) * (∑ A, star (v b' A) * u i A) * (∑ B, star (u i B) * v a B)
                = (∑ A, (μ i : ℂ) * (star (v b' A) * u i A)) * ∑ B, star (u i B) * v a B := by
                    rw [← Finset.mul_sum]
              _ = ∑ A, ((μ i : ℂ) * (star (v b' A) * u i A)) * ∑ B, star (u i B) * v a B := Finset.sum_mul _ _ _
              _ = ∑ A, ∑ B, (μ i : ℂ) * (star (v b' A) * u i A) * (star (u i B) * v a B) :=
                  Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ A, ∑ B, ∑ i, star (v b' A) * (((μ i : ℂ) * u i A * star (u i B)) * v a B) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ => ?_
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ A, star (v b' A) * (rhoP *ᵥ v a) A :=
          Finset.sum_congr rfl fun A _ => by
            simp_rw [Matrix.mulVec, dotProduct, hmat, Finset.sum_mul, Finset.mul_sum]
  have hc_eq : ((∑ i : Fin n, μ i * secNormSq (wRes i) : ℝ) : ℂ) =
      ((∑ A : FerroSpinGap.HSec l p, (rhoP A A).re : ℝ) : ℂ) -
      2 * (∑ a ∈ S, secInner (v a) (rhoP *ᵥ v a)) +
      ∑ a ∈ S, ∑ b' ∈ S, secInner (v b') (rhoP *ᵥ v a) * secInner (v a) (v b') := by
    rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl fun i _ => by
      rw [Complex.ofReal_mul, res_normSq_expand S v (u i) (horth i)]]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one]
    have hs1 : ∑ i : Fin n, (μ i : ℂ) = ((∑ A : FerroSpinGap.HSec l p, (rhoP A A).re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, htr]
    have hs2 : ∑ i : Fin n, (μ i : ℂ) * (2 * ((∑ a ∈ S, ‖secInner (v a) (u i)‖ ^ 2 : ℝ) : ℂ)) =
        2 * ∑ a ∈ S, secInner (v a) (rhoP *ᵥ v a) := by
      simp_rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        show (μ i : ℂ) * (2 * ((‖secInner (v a) (u i)‖ ^ 2 : ℝ) : ℂ)) =
          2 * ((μ i : ℂ) * secInner (v a) (u i) * secInner (u i) (v a)) from by
            have hc : secInner (u i) (v a) = star (secInner (v a) (u i)) := by
              unfold secInner; rw [star_sum]; exact Finset.sum_congr rfl fun A _ => by rw [star_mul, star_star, mul_comm]
            rw [hc, Complex.star_def, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hq a a, Finset.mul_sum]
    have hs3 : ∑ i : Fin n, (μ i : ℂ) * (∑ a ∈ S, ∑ b' ∈ S,
          star (secInner (v a) (u i)) * secInner (v b') (u i) * secInner (v a) (v b')) =
        ∑ a ∈ S, ∑ b' ∈ S, secInner (v b') (rhoP *ᵥ v a) * secInner (v a) (v b') := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← hq a b', Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : secInner (u i) (v a) = star (secInner (v a) (u i)) := by
        unfold secInner; rw [star_sum]; exact Finset.sum_congr rfl fun A _ => by rw [star_mul, star_star, mul_comm]
      rw [hc]; ring
    rw [hs1, hs2, hs3]
  have hr := congrArg Complex.re hc_eq
  simpa [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.re_sum,
    show ∀ x : ℂ, (2 * x).re = 2 * x.re from fun x => by simp [Complex.mul_re]] using hr


end FerroDQSTL
