import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.FreeFockOps

/-
Fixed-particle sector spectral convergence (Eq. (Bo6)):
- Symmetric discrete plane waves `psi l p α` on `FerroSpinGap.HSec l p`
- Almost-orthonormality: `|⟨psi α, psi β⟩ - δ_{α, β}| ≤ C_p / V l`
- Explicit defect bound: `‖(R² H_R - enLat l α) psi α‖₂ ≤ C_{p, α} / √(R l)`
- Duhamel bound for both `heat l t` and `unitU l s`
- Strong action limits of `create l f`, `ann l f`, `dens l f`, and `topMat l p`
- Operator norm bounds for `heat l t`, `unitU l s`, `op l j f`
- Grid embedding `J_l` into `L²([0, 1]^{3p})` and `J_l (psi l p α) → Φ_α` in `L²`
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

/-! ### Helper norms & operator bounds on `FerroSpinGap.HSec l p` -/

def secInner {l p : ℕ} (u v : FerroSpinGap.HSec l p → ℂ) : ℂ :=
  ∑ A : FerroSpinGap.HSec l p, star (u A) * v A

def secNormSq {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) : ℝ :=
  ∑ A : FerroSpinGap.HSec l p, ‖u A‖ ^ 2

def secNorm {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) : ℝ :=
  Real.sqrt (secNormSq u)

lemma secNormSq_nonneg {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) : 0 ≤ secNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma secNorm_nonneg {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) : 0 ≤ secNorm u :=
  Real.sqrt_nonneg _

lemma secNorm_sq {l p : ℕ} (u : FerroSpinGap.HSec l p → ℂ) : secNorm u ^ 2 = secNormSq u :=
  Real.sq_sqrt (secNormSq_nonneg u)

lemma secNorm_add_le {l p : ℕ} (u v : FerroSpinGap.HSec l p → ℂ) :
    secNorm (u + v) ≤ secNorm u + secNorm v := by
  have hcs : ∑ A : FerroSpinGap.HSec l p, ‖u A‖ * ‖v A‖ ≤ secNorm u * secNorm v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun A => ‖u A‖) (fun A => ‖v A‖)
    unfold secNorm secNormSq
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le h
  have hsq : secNormSq (u + v) ≤ (secNorm u + secNorm v) ^ 2 := by
    unfold secNormSq
    calc ∑ A : FerroSpinGap.HSec l p, ‖u A + v A‖ ^ 2
        ≤ ∑ A : FerroSpinGap.HSec l p, (‖u A‖ + ‖v A‖) ^ 2 :=
          Finset.sum_le_sum fun A _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = secNormSq u + 2 * ∑ A, ‖u A‖ * ‖v A‖ + secNormSq v := by
          unfold secNormSq
          simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ (secNorm u + secNorm v) ^ 2 := by
          rw [add_sq, secNorm_sq, secNorm_sq]; linarith
  exact Real.sqrt_le_iff.mpr ⟨by linarith [secNorm_nonneg u, secNorm_nonneg v], hsq⟩

lemma secNorm_sub_le {l p : ℕ} (u v : FerroSpinGap.HSec l p → ℂ) :
    secNorm (u - v) ≤ secNorm u + secNorm v := by
  have heq : u - v = u + (-v) := sub_eq_add_neg u v
  rw [heq]
  have hn : secNorm (-v) = secNorm v := by unfold secNorm secNormSq; simp
  simpa [hn] using secNorm_add_le u (-v)

lemma secNorm_smul {l p : ℕ} (c : ℂ) (u : FerroSpinGap.HSec l p → ℂ) :
    secNorm (c • u) = ‖c‖ * secNorm u := by
  unfold secNorm secNormSq
  simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma secInner_norm_le {l p : ℕ} (u v : FerroSpinGap.HSec l p → ℂ) :
    ‖secInner u v‖ ≤ secNorm u * secNorm v := by
  unfold secInner
  calc ‖∑ A, star (u A) * v A‖
      ≤ ∑ A, ‖u A‖ * ‖v A‖ := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp))
    _ ≤ secNorm u * secNorm v := by
        unfold secNorm secNormSq
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun A => ‖u A‖) (fun A => ‖v A‖))

lemma secNorm_sum_le {l p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FerroSpinGap.HSec l p → ℂ) :
    secNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, secNorm (f i) := by
  induction s using Finset.induction with
  | empty => unfold secNorm secNormSq; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (secNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma secNormSq_parseval_gen {l p : ℕ}
    (b : OrthonormalBasis (FerroSpinGap.HSec l p) ℝ (EuclideanSpace ℝ (FerroSpinGap.HSec l p)))
    (u : FerroSpinGap.HSec l p → ℂ) :
    secNormSq u = ∑ i : FerroSpinGap.HSec l p, ‖secInner (fun A => ((b i).ofLp A : ℂ)) u‖ ^ 2 := by
  have hre := b.sum_sq_inner_right (FerroSpinGap.toEuc l p fun A => (u A).re)
  have him := b.sum_sq_inner_right (FerroSpinGap.toEuc l p fun A => (u A).im)
  have hsq : ∀ A, ‖u A‖ ^ 2 = (u A).re ^ 2 + (u A).im ^ 2 := fun A => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsqi : ∀ i, ‖secInner (fun A => ((b i).ofLp A : ℂ)) u‖ ^ 2 =
      (inner ℝ (b i) (FerroSpinGap.toEuc l p fun A => (u A).re)) ^ 2 +
      (inner ℝ (b i) (FerroSpinGap.toEuc l p fun A => (u A).im)) ^ 2 := fun i => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre_eq : (secInner (fun A => ((b i).ofLp A : ℂ)) u).re =
        inner ℝ (b i) (FerroSpinGap.toEuc l p fun A => (u A).re) := by
      unfold secInner; simp [Complex.re_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have him_eq : (secInner (fun A => ((b i).ofLp A : ℂ)) u).im =
        inner ℝ (b i) (FerroSpinGap.toEuc l p fun A => (u A).im) := by
      unfold secInner; simp [Complex.im_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hre_eq, him_eq]; ring
  simp_rw [hsqi, Finset.sum_add_distrib, hre, him]
  unfold secNormSq; simp_rw [hsq, Finset.sum_add_distrib]
  have hn : ∀ g : FerroSpinGap.HSec l p → ℝ, ‖FerroSpinGap.toEuc l p g‖ ^ 2 = ∑ A, (g A) ^ 2 :=
    fun g => by rw [FerroSpinGap.euc_norm_sq_eq_dot]; simp [dotProduct, sq]
  rw [hn, hn]

private lemma secInner_secMat_mulVec_gen {l p : ℕ}
    (b : OrthonormalBasis (FerroSpinGap.HSec l p) ℝ (EuclideanSpace ℝ (FerroSpinGap.HSec l p)))
    (lam : FerroSpinGap.HSec l p → ℝ)
    (heig : ∀ i, FerroSpinGap.HMat l p *ᵥ (b i).ofLp = lam i • (b i).ofLp)
    (c : ℂ) (v : FerroSpinGap.HSec l p → ℂ) (i : FerroSpinGap.HSec l p) :
    secInner (fun A => ((b i).ofLp A : ℂ)) (secMat l p c *ᵥ v) =
      Complex.exp (c * (lam i : ℂ)) * secInner (fun A => ((b i).ofLp A : ℂ)) v := by
  have hentry : ∀ A B, secMat l p c A B =
      ∑ j, Complex.exp (c * (lam j : ℂ)) * ((b j).ofLp A : ℂ) * ((b j).ofLp B : ℂ) :=
    fun A B => secMat_apply_eigen b lam c heig A B
  unfold secInner; simp only [Matrix.mulVec, dotProduct]
  calc ∑ A, star ((b i).ofLp A : ℂ) * ∑ B, secMat l p c A B * v B
      = ∑ A, ∑ B, ∑ j, star ((b i).ofLp A : ℂ) *
          (Complex.exp (c * (lam j : ℂ)) * ((b j).ofLp A : ℂ) * ((b j).ofLp B : ℂ) * v B) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
        rw [hentry A B, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ j, Complex.exp (c * (lam j : ℂ)) * (∑ A, ((b i).ofLp A : ℂ) * ((b j).ofLp A : ℂ)) *
          ∑ B, ((b j).ofLp B : ℂ) * v B := by
        calc ∑ A, ∑ B, ∑ j, _ = ∑ A, ∑ j, ∑ B, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ A, ∑ B, _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_comm]
              calc ∑ B, ∑ A, star ((b i).ofLp A : ℂ) * (Complex.exp (c * (lam j : ℂ)) * ((b j).ofLp A : ℂ) * ((b j).ofLp B : ℂ) * v B)
                  = ∑ B, (Complex.exp (c * (lam j : ℂ)) * ∑ A, ((b i).ofLp A : ℂ) * ((b j).ofLp A : ℂ)) * (((b j).ofLp B : ℂ) * v B) :=
                    Finset.sum_congr rfl fun B _ => by
                      rw [Finset.mul_sum, Finset.sum_mul]
                      exact Finset.sum_congr rfl fun A _ => by simp [Complex.conj_ofReal]; ring
                _ = (Complex.exp (c * (lam j : ℂ)) * ∑ A, ((b i).ofLp A : ℂ) * ((b j).ofLp A : ℂ)) * ∑ B, ((b j).ofLp B : ℂ) * v B :=
                    (Finset.mul_sum _ _ _).symm
    _ = Complex.exp (c * (lam i : ℂ)) * ∑ B, star ((b i).ofLp B : ℂ) * v B := by
        have horth : ∀ j, ∑ A, ((b i).ofLp A : ℂ) * ((b j).ofLp A : ℂ) = if i = j then 1 else 0 := fun j => by
          have h1 : ∑ A, (b i).ofLp A * (b j).ofLp A = if i = j then 1 else 0 := by
            by_cases hij : i = j
            · subst hij; rw [ite_eq_left rfl]
              have h2 := FerroSpinGap.euc_norm_sq_eq_dot (b i); rw [b.orthonormal.1 i, one_pow] at h2
              simpa [dotProduct] using h2.symm
            · rw [ite_eq_right hij]
              have h : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hij
              rw [EuclideanSpace.inner_eq_star_dotProduct] at h
              simpa [dotProduct, mul_comm] using h
          rw [show (∑ A, ((b i).ofLp A : ℂ) * ((b j).ofLp A : ℂ)) =
            ((∑ A, (b i).ofLp A * (b j).ofLp A : ℝ) : ℂ) by push_cast; rfl, h1]
          split_ifs <;> simp
        simp_rw [horth]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h

lemma secMat_mulVec_norm_le_of_re_nonpos {l p : ℕ} {c : ℂ} (hc : c.re ≤ 0)
    (v : FerroSpinGap.HSec l p → ℂ) :
    secNorm (secMat l p c *ᵥ v) ≤ secNorm v := by
  have heig : ∀ i, FerroSpinGap.HMat l p *ᵥ ((FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis i).ofLp =
      (FerroSpinGap.HMat_isHermitian l p).eigenvalues i • ((FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis i).ofLp :=
    fun i => (FerroSpinGap.HMat_isHermitian l p).mulVec_eigenvectorBasis i
  unfold secNorm
  refine Real.sqrt_le_sqrt ?_
  rw [secNormSq_parseval_gen (FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis (secMat l p c *ᵥ v),
      secNormSq_parseval_gen (FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis v]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [secInner_secMat_mulVec_gen _ _ heig c v i, norm_mul, mul_pow]
  have hlam : 0 ≤ (FerroSpinGap.HMat_isHermitian l p).eigenvalues i := by
    have hq := FerroSpinGap.quad_HMat_nonneg ((FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis i).ofLp
    rw [heig i, dotProduct_smul, smul_eq_mul] at hq
    have hn : dotProduct ((FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis i).ofLp
        ((FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis i).ofLp = 1 := by
      have h2 := FerroSpinGap.euc_norm_sq_eq_dot ((FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis i)
      rw [(FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis.orthonormal.1 i, one_pow] at h2; exact h2.symm
    rw [hn, mul_one] at hq; exact hq
  have hexp_le : ‖Complex.exp (c * ((FerroSpinGap.HMat_isHermitian l p).eigenvalues i : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith)
  have hexp_sq : ‖Complex.exp (c * ((FerroSpinGap.HMat_isHermitian l p).eigenvalues i : ℂ))‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (Complex.exp (c * ((FerroSpinGap.HMat_isHermitian l p).eigenvalues i : ℂ)))
    nlinarith
  exact mul_le_of_le_one_left (sq_nonneg _) hexp_sq

lemma secMat_mulVec_duhamel {l p : ℕ} {c : ℂ} (hc : c.re ≤ 0) {E0 : ℝ} (hE0 : 0 ≤ E0)
    (v : FerroSpinGap.HSec l p → ℂ) :
    secNorm (secMat l p c *ᵥ v - Complex.exp (c * (E0 : ℂ)) • v) ≤
      ‖c‖ * secNorm (fun A => (∑ B : FerroSpinGap.HSec l p, ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B) - (E0 : ℂ) * v A) := by
  have hlip : ∀ (lam0 : ℝ), 0 ≤ lam0 → ‖Complex.exp (c * (lam0 : ℂ)) - Complex.exp (c * (E0 : ℂ))‖ ≤ ‖c‖ * |lam0 - E0| :=
    fun lam0 hlam0 => by
      let g : ℝ → ℂ := fun u => Complex.exp (c * ((E0 + u * (lam0 - E0) : ℝ) : ℂ))
      have hdg : ∀ u : ℝ, HasDerivAt g (c * ((lam0 - E0 : ℝ) : ℂ) * g u) u := fun u => by
        have hl : HasDerivAt (fun u : ℝ => c * ((E0 + u * (lam0 - E0) : ℝ) : ℂ)) (c * ((lam0 - E0 : ℝ) : ℂ)) u := by
          have h1 : HasDerivAt (fun u : ℝ => E0 + u * (lam0 - E0)) (lam0 - E0) u := by
            simpa using ((hasDerivAt_id u).mul_const (lam0 - E0)).const_add E0
          have h2 : HasDerivAt (fun u : ℝ => ((E0 + u * (lam0 - E0) : ℝ) : ℂ)) ((lam0 - E0 : ℝ) : ℂ) u := by
            have hof := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h1
            simpa [Function.comp_def] using hof
          simpa [mul_comm] using h2.const_mul c
        simpa [g, mul_comm] using hl.cexp
      have hcont : Continuous (fun u : ℝ => c * ((lam0 - E0 : ℝ) : ℂ) * g u) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const)))))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun u _ => hdg u) (hcont.intervalIntegrable 0 1)
      have hdiff : g 1 - g 0 = Complex.exp (c * (lam0 : ℂ)) - Complex.exp (c * (E0 : ℂ)) := by
        dsimp [g]; simp [add_sub_cancel]
      rw [← hdiff, ← hftc]
      calc ‖∫ u in (0 : ℝ)..1, c * ((lam0 - E0 : ℝ) : ℂ) * g u‖
          ≤ ∫ u in (0 : ℝ)..1, ‖c‖ * |lam0 - E0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ intervalIntegrable_const
            refine Filter.Eventually.of_forall fun u hu => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hgu : ‖g u‖ ≤ 1 := by
              dsimp [g]; rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
              have hu0 := (Set.mem_Ioc.mp hu).1.le
              have hu1 := (Set.mem_Ioc.mp hu).2
              have hnn : 0 ≤ E0 + u * (lam0 - E0) := by nlinarith
              nlinarith
            exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hgu
        _ = ‖c‖ * |lam0 - E0| := by simp
  let b := (FerroSpinGap.HMat_isHermitian l p).eigenvectorBasis
  let lam := (FerroSpinGap.HMat_isHermitian l p).eigenvalues
  have heig : ∀ i, FerroSpinGap.HMat l p *ᵥ (b i).ofLp = lam i • (b i).ofLp :=
    fun i => (FerroSpinGap.HMat_isHermitian l p).mulVec_eigenvectorBasis i
  have hcomp_ex : ∀ i, secInner (fun A => ((b i).ofLp A : ℂ)) (secMat l p c *ᵥ v - Complex.exp (c * (E0 : ℂ)) • v) =
      (Complex.exp (c * (lam i : ℂ)) - Complex.exp (c * (E0 : ℂ))) * secInner (fun A => ((b i).ofLp A : ℂ)) v :=
    fun i => by
      have hl : secInner (fun A => ((b i).ofLp A : ℂ)) (secMat l p c *ᵥ v - Complex.exp (c * (E0 : ℂ)) • v) =
          secInner (fun A => ((b i).ofLp A : ℂ)) (secMat l p c *ᵥ v) -
            Complex.exp (c * (E0 : ℂ)) * secInner (fun A => ((b i).ofLp A : ℂ)) v := by
        unfold secInner; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hl, secInner_secMat_mulVec_gen b lam heig c v i]; ring
  have hcomp_H : ∀ i, secInner (fun A => ((b i).ofLp A : ℂ))
      (fun A => (∑ B : FerroSpinGap.HSec l p, ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B) - (E0 : ℂ) * v A) =
      (((lam i - E0 : ℝ) : ℂ)) * secInner (fun A => ((b i).ofLp A : ℂ)) v := fun i => by
    unfold secInner
    have h1 : ∑ A, star ((b i).ofLp A : ℂ) * ∑ B, ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B =
        (lam i : ℂ) * ∑ B, star ((b i).ofLp B : ℂ) * v B := by
      calc ∑ A, star ((b i).ofLp A : ℂ) * ∑ B, ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B
          = ∑ A, ∑ B, star ((b i).ofLp A : ℂ) * (((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ B, ∑ A, star ((b i).ofLp A : ℂ) * (((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B) := Finset.sum_comm
        _ = ∑ B, (lam i : ℂ) * (star ((b i).ofLp B : ℂ) * v B) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            have he : ∑ A, (b i).ofLp A * FerroSpinGap.HMat l p A B = lam i * (b i).ofLp B := by
              have hsym : ∀ A, FerroSpinGap.HMat l p A B = FerroSpinGap.HMat l p B A := fun A =>
                congrFun (congrFun (FerroSpinGap.HMat_isHermitian l p) B) A
              calc ∑ A, (b i).ofLp A * FerroSpinGap.HMat l p A B
                  = ∑ A, FerroSpinGap.HMat l p B A * (b i).ofLp A := Finset.sum_congr rfl fun A _ => by rw [hsym A]; ring
                _ = (FerroSpinGap.HMat l p *ᵥ (b i).ofLp) B := rfl
                _ = lam i * (b i).ofLp B := by rw [heig i]; rfl
            calc ∑ A, star ((b i).ofLp A : ℂ) * (((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B)
                = ((∑ A, (b i).ofLp A * FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B := by
                  push_cast; rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun A _ => by simp [Complex.conj_ofReal]; ring
              _ = (lam i : ℂ) * (star ((b i).ofLp B : ℂ) * v B) := by
                  rw [he]; simp [Complex.conj_ofReal]; ring
        _ = (lam i : ℂ) * ∑ B, star ((b i).ofLp B : ℂ) * v B := (Finset.mul_sum _ _ _).symm
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1]
    have h2 : ∑ A, star ((b i).ofLp A : ℂ) * ((E0 : ℂ) * v A) = (E0 : ℂ) * ∑ A, star ((b i).ofLp A : ℂ) * v A := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; push_cast; ring
  have hsq : secNormSq (secMat l p c *ᵥ v - Complex.exp (c * (E0 : ℂ)) • v) ≤
      ‖c‖ ^ 2 * secNormSq (fun A => (∑ B : FerroSpinGap.HSec l p, ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * v B) - (E0 : ℂ) * v A) := by
    rw [secNormSq_parseval_gen b, secNormSq_parseval_gen b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcomp_ex i, hcomp_H i, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow]
    have hlam : 0 ≤ lam i := by
      have hq := FerroSpinGap.quad_HMat_nonneg (b i).ofLp
      rw [heig i, dotProduct_smul, smul_eq_mul] at hq
      have hn : dotProduct (b i).ofLp (b i).ofLp = 1 := by
        have h2 := FerroSpinGap.euc_norm_sq_eq_dot (b i); rw [b.orthonormal.1 i, one_pow] at h2; exact h2.symm
      rw [hn, mul_one] at hq; exact hq
    have hli := hlip (lam i) hlam
    have hsq_li := pow_le_pow_left₀ (norm_nonneg _) hli 2
    rw [mul_pow] at hsq_li
    nlinarith [sq_nonneg ‖secInner (fun A => ((b i).ofLp A : ℂ)) v‖]
  unfold secNorm
  rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-! ### Discrete-to-continuum occupation states `psi l p α` -/

def occFact (α : O) : ℕ := α.prod fun _ n => n.factorial

lemma occFact_pos (α : O) : 0 < occFact α :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

lemma exists_occTuple (α : O) :
    ∃ k : Fin (number α) → K, ∀ m : K, (Finset.univ.filter fun r => k r = m).card = α m := by
  let S : Multiset K := α.sum fun m n => Multiset.replicate n m
  have hcard : S.card = number α := by
    dsimp [S, number, Finsupp.sum]
    have : ∀ (s : Finset K), (∑ m ∈ s, Multiset.replicate (α m) m).card = ∑ m ∈ s, α m := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, Multiset.card_replicate, ih]
    exact this α.support
  let L := S.toList
  have hlen : L.length = number α := by rw [Multiset.length_toList, hcard]
  refine ⟨fun r => L.get (r.cast hlen.symm), fun m => ?_⟩
  have hcnt : L.count m = α m := by
    rw [← Multiset.coe_count, Multiset.coe_toList]
    dsimp [S, Finsupp.sum]
    have : ∀ (s : Finset K), Multiset.count m (∑ k ∈ s, Multiset.replicate (α k) k) = if m ∈ s then α m else 0 :=
      fun s => by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
          by_cases hma : m = a
          · subst hma; simp [ha]
          · simp [hma, Ne.symm hma]
    rw [this α.support]
    by_cases hm : m ∈ α.support
    · simp [hm]
    · simp [hm, Finsupp.notMem_support_iff.mp hm]
  rw [← hcnt]
  have h1 : (Finset.univ.filter fun r : Fin (number α) => L.get (r.cast hlen.symm) = m).card =
      (Finset.univ.filter fun r : Fin L.length => L.get r = m).card :=
    Finset.card_bij (fun r _ => r.cast hlen.symm)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r hr => ⟨r.cast hlen, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, by ext; simp⟩)
  rw [h1, List.count_eq_length_filter]
  have h2 : ∀ (xs : List K), (Finset.univ.filter fun r : Fin xs.length => xs.get r = m).card =
      (xs.filter fun x => x == m).length := fun xs => by
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.length_cons, List.filter_cons]
      have hsp : (Finset.univ.filter fun r : Fin (tl.length + 1) => (a :: tl).get r = m).card =
          (if a = m then 1 else 0) + (Finset.univ.filter fun r : Fin tl.length => tl.get r = m).card := by
        have hpart : (Finset.univ.filter fun r : Fin (tl.length + 1) => (a :: tl).get r = m) =
            (if a = m then {0} else ∅) ∪
              (Finset.univ.filter fun r : Fin tl.length => tl.get r = m).image Fin.succ := by
          ext r; cases r using Fin.cases with
          | zero => by_cases h : a = m <;> simp [h]
          | succ j => by_cases h : a = m <;> simp [h]
        rw [hpart, Finset.card_union_of_disjoint (by
          by_cases h : a = m <;> simp [h, Finset.disjoint_left])]
        congr 1
        · by_cases h : a = m <;> simp [h]
        · exact Finset.card_image_of_injective _ (Fin.succ_injective _)
      rw [hsp, ih]
      by_cases h : a = m <;> simp [h, add_comm]
  exact h2 L

def occTuple (α : O) : Fin (number α) → K := Classical.choose (exists_occTuple α)

lemma occTuple_count (α : O) (m : K) :
    (Finset.univ.filter fun r => occTuple α r = m).card = α m :=
  Classical.choose_spec (exists_occTuple α) m

lemma occTuple_mem_support (α : O) (r : Fin (number α)) : occTuple α r ∈ α.support := by
  rw [Finsupp.mem_support_iff]
  have h := occTuple_count α (occTuple α r)
  have hpos : 0 < (Finset.univ.filter fun s => occTuple α s = occTuple α r).card :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  omega

lemma card_perm_comp_occTuple (α β : O) (hp : number α = number β) :
    (Finset.univ.filter fun p : (Equiv.Perm (Fin (number α))) × (Equiv.Perm (Fin (number β))) =>
      ∀ r : Fin (number α), occTuple α (p.1 r) = occTuple β (p.2 (r.cast hp))).card =
    if α = β then (number α).factorial * occFact α else 0 := by
  by_cases hab : α = β
  · subst hab; rw [ite_eq_left rfl]
    have h1 : ∀ τ : Equiv.Perm (Fin (number α)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (number α)) =>
          ∀ r, occTuple α (τ r) = occTuple α (σ r)).card = occFact α := fun τ => by
      have heq : (Finset.univ.filter fun σ : Equiv.Perm (Fin (number α)) =>
          ∀ r, occTuple α (τ r) = occTuple α (σ r)).card =
          (Finset.univ.filter fun ρ : Equiv.Perm (Fin (number α)) =>
            ∀ r, occTuple α (ρ r) = occTuple α r).card :=
        Finset.card_bij (fun σ _ => τ.symm.trans σ)
          (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
            have := (Finset.mem_filter.mp hσ).2 (τ.symm r)
            simpa [Equiv.trans_apply] using this.symm⟩)
          (fun σ1 σ2 _ _ heq => Equiv.ext fun r => by
            have := congrArg (fun ρ : Equiv.Perm _ => ρ (τ r)) heq
            simpa [Equiv.trans_apply] using this)
          (fun ρ hρ => ⟨τ.trans ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
            have := (Finset.mem_filter.mp hρ).2 (τ r)
            simpa [Equiv.trans_apply] using this.symm⟩, by ext r; simp⟩)
      rw [heq]
      -- Equivalence between fiber-preserving permutations and `∀ m ∈ α.support, Perm (fiber m)`!
      let fib : K → Type := fun m => {r : Fin (number α) // occTuple α r = m}
      let e : {ρ : Equiv.Perm (Fin (number α)) // ∀ r, occTuple α (ρ r) = occTuple α r} ≃
          (∀ m : α.support, Equiv.Perm (fib m.1)) :=
        { toFun := fun ρ m =>
            { toFun := fun r => ⟨ρ.1 r.1, by rw [ρ.2, r.2]⟩
              invFun := fun r => ⟨ρ.1.symm r.1, by
                have := ρ.2 (ρ.1.symm r.1); simp at this; rw [← this, r.2]⟩
              left_inv := fun r => Subtype.ext (ρ.1.symm_apply_apply r.1)
              right_inv := fun r => Subtype.ext (ρ.1.apply_symm_apply r.1) }
          invFun := fun g =>
            have hsymm_congr : ∀ (m1 m2 : α.support), m1 = m2 → ∀ (x : Fin (number α))
                (hx1 : occTuple α x = m1.1) (hx2 : occTuple α x = m2.1),
                ((g m1).symm ⟨x, hx1⟩).1 = ((g m2).symm ⟨x, hx2⟩).1 := by
              rintro m _ rfl x hx1 hx2; rfl
            have happly_congr : ∀ (m1 m2 : α.support), m1 = m2 → ∀ (x : Fin (number α))
                (hx1 : occTuple α x = m1.1) (hx2 : occTuple α x = m2.1),
                (g m1 ⟨x, hx1⟩).1 = (g m2 ⟨x, hx2⟩).1 := by
              rintro m _ rfl x hx1 hx2; rfl
            ⟨{ toFun := fun r => (g ⟨occTuple α r, occTuple_mem_support α r⟩ ⟨r, rfl⟩).1
               invFun := fun r => ((g ⟨occTuple α r, occTuple_mem_support α r⟩).symm ⟨r, rfl⟩).1
               left_inv := fun r => by
                 set m : α.support := ⟨occTuple α r, occTuple_mem_support α r⟩
                 set s := g m ⟨r, rfl⟩
                 have hm : (⟨occTuple α s.1, occTuple_mem_support α s.1⟩ : α.support) = m := Subtype.ext s.2
                 calc ((g ⟨occTuple α s.1, occTuple_mem_support α s.1⟩).symm ⟨s.1, rfl⟩).1
                     = ((g m).symm ⟨s.1, s.2⟩).1 := hsymm_congr _ _ hm s.1 rfl s.2
                   _ = ((g m).symm (g m ⟨r, rfl⟩)).1 := rfl
                   _ = r := congrArg Subtype.val ((g m).symm_apply_apply ⟨r, rfl⟩)
               right_inv := fun r => by
                 set m : α.support := ⟨occTuple α r, occTuple_mem_support α r⟩
                 set s := (g m).symm ⟨r, rfl⟩
                 have hm : (⟨occTuple α s.1, occTuple_mem_support α s.1⟩ : α.support) = m := Subtype.ext s.2
                 calc (g ⟨occTuple α s.1, occTuple_mem_support α s.1⟩ ⟨s.1, rfl⟩).1
                     = (g m ⟨s.1, s.2⟩).1 := happly_congr _ _ hm s.1 rfl s.2
                   _ = (g m ((g m).symm ⟨r, rfl⟩)).1 := rfl
                   _ = r := congrArg Subtype.val ((g m).apply_symm_apply ⟨r, rfl⟩) },
             fun r => (g ⟨occTuple α r, occTuple_mem_support α r⟩ ⟨r, rfl⟩).2⟩
          left_inv := fun ρ => Subtype.ext (Equiv.ext fun _ => rfl)
          right_inv := fun g => funext fun m => Equiv.ext fun ⟨r, hr⟩ => by
            apply Subtype.ext
            have hm : (⟨occTuple α r, occTuple_mem_support α r⟩ : α.support) = m := Subtype.ext hr
            change (g ⟨occTuple α r, occTuple_mem_support α r⟩ ⟨r, rfl⟩).1 = (g m ⟨r, hr⟩).1
            cases hm; rfl }
      rw [show (Finset.univ.filter fun ρ : Equiv.Perm (Fin (number α)) =>
            ∀ r, occTuple α (ρ r) = occTuple α r).card =
          Fintype.card {ρ : Equiv.Perm (Fin (number α)) // ∀ r, occTuple α (ρ r) = occTuple α r} from
        (Fintype.card_subtype _).symm, Fintype.card_congr e, Fintype.card_pi]
      unfold occFact Finsupp.prod
      rw [← Finset.prod_coe_sort α.support]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [Fintype.card_perm]
      congr 1
      rw [Fintype.card_subtype, occTuple_count]
    rw [show (Finset.univ.filter fun p : Equiv.Perm (Fin (number α)) × Equiv.Perm (Fin (number α)) =>
          ∀ r, occTuple α (p.1 r) = occTuple α (p.2 (r.cast hp))).card =
        ∑ τ : Equiv.Perm (Fin (number α)),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (number α)) =>
            ∀ r, occTuple α (τ r) = occTuple α (σ r)).card by
      rw [← Finset.card_sigma]
      exact Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
        (fun p hp' => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
          simpa using (Finset.mem_filter.mp hp').2 r⟩⟩)
        (fun _ _ _ _ h => by injection h with h1 h2; exact Prod.ext h1 h2)
        (fun ⟨τ, σ⟩ h => ⟨(τ, σ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
          simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2 r⟩, rfl⟩)]
    simp_rw [h1]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [ite_eq_right hab, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨τ, σ⟩ _ heq; apply hab; ext m
    rw [← occTuple_count α m, ← occTuple_count β m]
    exact Finset.card_bij (fun r _ => σ (τ.symm r |>.cast hp))
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := heq (τ.symm r); rw [Equiv.apply_symm_apply] at h
        rw [← h, (Finset.mem_filter.mp hr).2]⟩)
      (fun r1 r2 _ _ h => τ.symm.injective (Fin.ext (by
        have := σ.injective h; simpa using congrArg Fin.val this)))
      (fun s hs => ⟨τ ((σ.symm s).cast hp.symm), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := heq ((σ.symm s).cast hp.symm)
        have hcast : ((σ.symm s).cast hp.symm).cast hp = σ.symm s := by ext; rfl
        rw [hcast, Equiv.apply_symm_apply] at h
        rw [h, (Finset.mem_filter.mp hs).2]⟩, by simp⟩)

def psi (l : ℕ) {p : ℕ} (α : O) (hα : number α = p) (A : FerroSpinGap.HSec l p) : ℂ :=
  (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)) : ℂ)⁻¹ *
    ∑ x : {x : Fin p → X l // Function.Injective x ∧ Finset.univ.image x = A.1},
      ∏ r : Fin p,
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (r.cast hα.symm) i : ℝ) * sample (x.1 r) i : ℝ) : ℂ))

def psiNormSqBound (p : ℕ) : ℝ := ((p.factorial : ℝ) ^ 2) * ((p : ℝ) ^ 2)

lemma psi_inner_eq (l : ℕ) {p : ℕ} (α β : O) (hα : number α = p) (hβ : number β = p)
    (hl : ∀ k1 ∈ α.support, ∀ k2 ∈ β.support, ∀ i : Fin 3, (k1 i - k2 i).natAbs < l + 3) :
    ‖secInner (psi l α hα) (psi l β hβ) - (if α = β then 1 else 0)‖ ≤ psiNormSqBound p / (V l : ℝ) := by
  -- Express `secInner (psi α) (psi β)` as `(1/p!) ∑_{x : Injective} conj(φ_α x) φ_β x`
  -- where `φ_α x = (V^p * p! * occFact α)^{-1/2} ∑_{τ : Perm (Fin p)} ∏_r exp(2πi k_α(τ r) · x_r / R)`.
  let φ : (α : O) → number α = p → (Fin p → X l) → ℂ := fun α hα x =>
    (Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ) * (occFact α : ℝ)) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p,
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α ((τ r).cast hα.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ))
  have hphi_full : ∑ x : Fin p → X l, star (φ α hα x) * φ β hβ x = if α = β then 1 else 0 := by
    let cα : ℝ := Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ) * (occFact α : ℝ))
    let cβ : ℝ := Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ) * (occFact β : ℝ))
    have hcα_pos : 0 < cα := Real.sqrt_pos.mpr (by have := V_real_pos l; have := occFact_pos α; positivity)
    have hcβ_pos : 0 < cβ := Real.sqrt_pos.mpr (by have := V_real_pos l; have := occFact_pos β; positivity)
    have hsum_eq : ∑ x : Fin p → X l, star (φ α hα x) * φ β hβ x =
        ((cα * cβ : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p), ∑ σ : Equiv.Perm (Fin p),
          ∏ r : Fin p, ∑ u : X l,
            Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
              ((occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i : ℤ) : ℝ) * sample u i : ℝ) : ℂ)) := by
      dsimp only [φ]
      have hconj : ∀ x : Fin p → X l,
          star ((cα : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p,
            Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α ((τ r).cast hα.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ))) =
          (cα : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p,
            Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α ((τ r).cast hα.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ)) :=
        fun x => by
          rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
          refine congrArg ((cα : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun τ _ => ?_)
          rw [map_prod]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hrew : ∀ x : Fin p → X l,
          star ((cα : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p,
            Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α ((τ r).cast hα.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ))) *
          ((cβ : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p,
            Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple β ((σ r).cast hβ.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ))) =
          ((cα * cβ : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p), ∑ σ : Equiv.Perm (Fin p),
            ∏ r : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
              ((occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i : ℤ) : ℝ) * sample (x r) i : ℝ) : ℂ)) :=
        fun x => by
          rw [hconj x]
          have hpull : ∀ (S1 S2 : ℂ), ((cα : ℂ)⁻¹ * S1) * ((cβ : ℂ)⁻¹ * S2) = ((cα * cβ : ℝ) : ℂ)⁻¹ * (S1 * S2) :=
            fun S1 S2 => by rw [Complex.ofReal_mul, mul_inv]; ring
          rw [hpull]
          refine congrArg (((cα * cβ : ℝ) : ℂ)⁻¹ * ·) ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Complex.exp_add]; refine congrArg Complex.exp ?_
          push_cast
          have hsum_add : ∀ s : Finset (Fin 3),
              -(Complex.I * (2 * (Real.pi : ℂ) * ∑ i ∈ s, ((occTuple α ((τ r).cast hα.symm) i : ℂ)) * (sample (x r) i : ℂ))) +
              Complex.I * (2 * (Real.pi : ℂ) * ∑ i ∈ s, ((occTuple β ((σ r).cast hβ.symm) i : ℂ)) * (sample (x r) i : ℂ)) =
              Complex.I * (2 * (Real.pi : ℂ) * ∑ i ∈ s, (((occTuple β ((σ r).cast hβ.symm) i : ℂ)) - (occTuple α ((τ r).cast hα.symm) i : ℂ)) * (sample (x r) i : ℂ)) :=
            fun s => by
              rw [show -(Complex.I * (2 * (Real.pi : ℂ) * ∑ i ∈ s, _)) + Complex.I * (2 * (Real.pi : ℂ) * ∑ i ∈ s, _) =
                Complex.I * (2 * (Real.pi : ℂ) * (∑ i ∈ s, ((occTuple β ((σ r).cast hβ.symm) i : ℂ)) * (sample (x r) i : ℂ) -
                  ∑ i ∈ s, ((occTuple α ((τ r).cast hα.symm) i : ℂ)) * (sample (x r) i : ℂ))) by ring,
                ← Finset.sum_sub_distrib]
              exact congrArg (fun z => Complex.I * (2 * (Real.pi : ℂ) * z))
                (Finset.sum_congr rfl fun _ _ => by ring)
          simpa [neg_mul] using hsum_add Finset.univ
      rw [Finset.sum_congr rfl fun x _ => hrew x, ← Finset.mul_sum]
      refine congrArg (((cα * cβ : ℝ) : ℂ)⁻¹ * ·) ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      exact (Fintype.prod_sum (fun (r : Fin p) (u : X l) =>
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
          ((occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i : ℤ) : ℝ) * sample u i : ℝ) : ℂ)))).symm
    rw [hsum_eq]
    have hinner : ∀ (τ σ : Equiv.Perm (Fin p)),
        (∏ r : Fin p, ∑ u : X l,
          Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
            ((occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i : ℤ) : ℝ) * sample u i : ℝ) : ℂ))) =
        ((V l : ℝ) ^ p : ℂ) * if (∀ r : Fin p, occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm)) then 1 else 0 :=
      fun τ σ => by
        have h1 : ∀ r : Fin p, (∑ u : X l,
            Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
              ((occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i : ℤ) : ℝ) * sample u i : ℝ) : ℂ))) =
            ((V l : ℝ) : ℂ) * if occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm) then 1 else 0 := by
          intro r
          have hs := sum_torus_exp l (fun i => occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i)
          have hne : ((V l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (V_real_pos l).ne'
          have h2 := congrArg (((V l : ℝ) : ℂ) * ·) hs
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h2
          rw [h2]; congr 1
          have hiff : (∀ i : Fin 3, (l + 3 : ℤ) ∣ occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i) ↔
              occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm) := by
            constructor
            · intro hall; funext i; by_contra hneq
              have hd := hall i
              have hlt := hl (occTuple α ((τ r).cast hα.symm)) (occTuple_mem_support α _)
                (occTuple β ((σ r).cast hβ.symm)) (occTuple_mem_support β _) i
              have hpos : 0 < (occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i).natAbs :=
                Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hneq))
              have hle : l + 3 ≤ (occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i).natAbs :=
                Nat.le_of_dvd hpos (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd)
              have habs : (occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i).natAbs =
                  (occTuple α ((τ r).cast hα.symm) i - occTuple β ((σ r).cast hβ.symm) i).natAbs := by
                rw [← Int.natAbs_neg]; congr 1; ring
              omega
            · intro heq; rw [heq]; intro i; simp
          by_cases h : occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm)
          · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
        calc ∏ r : Fin p, ∑ u : X l,
              Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3,
                ((occTuple β ((σ r).cast hβ.symm) i - occTuple α ((τ r).cast hα.symm) i : ℤ) : ℝ) * sample u i : ℝ) : ℂ))
            = ∏ r : Fin p, (((V l : ℝ) : ℂ) * if occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm) then 1 else 0) :=
              Finset.prod_congr rfl fun r _ => h1 r
          _ = ((V l : ℝ) ^ p : ℂ) * ∏ r : Fin p, (if occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm) then (1 : ℂ) else 0) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = _ := by
              congr 1
              by_cases hall : ∀ r, occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm)
              · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun r _ => ite_eq_left (hall r)
              · rw [ite_eq_right hall]; push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
                exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
    simp_rw [hinner, ← Finset.mul_sum]
    have hcnt : (∑ τ : Equiv.Perm (Fin p), ∑ σ : Equiv.Perm (Fin p),
        if (∀ r : Fin p, occTuple α ((τ r).cast hα.symm) = occTuple β ((σ r).cast hβ.symm)) then (1 : ℂ) else 0) =
        if α = β then ((p.factorial * occFact α : ℕ) : ℂ) else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_eq := card_perm_comp_occTuple α β (hα.trans hβ.symm)
      have hbij : (Finset.univ.filter fun q : Equiv.Perm (Fin p) × Equiv.Perm (Fin p) =>
            ∀ r : Fin p, occTuple α ((q.1 r).cast hα.symm) = occTuple β ((q.2 r).cast hβ.symm)).card =
          (Finset.univ.filter fun q : Equiv.Perm (Fin (number α)) × Equiv.Perm (Fin (number β)) =>
            ∀ r : Fin (number α), occTuple α (q.1 r) = occTuple β (q.2 (r.cast (hα.trans hβ.symm)))).card := by
        let ea : Equiv.Perm (Fin p) ≃ Equiv.Perm (Fin (number α)) := Equiv.permCongr (finCongr hα.symm)
        let eb : Equiv.Perm (Fin p) ≃ Equiv.Perm (Fin (number β)) := Equiv.permCongr (finCongr hβ.symm)
        refine Finset.card_bij (fun q _ => (ea q.1, eb q.2))
          (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
            have := (Finset.mem_filter.mp hq).2 (r.cast hα)
            simpa [ea, eb, Equiv.permCongr_apply] using this⟩)
          (fun q1 q2 _ _ heq => Prod.ext (ea.injective (congrArg Prod.fst heq)) (eb.injective (congrArg Prod.snd heq)))
          (fun q hq => ⟨(ea.symm q.1, eb.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
            have := (Finset.mem_filter.mp hq).2 (r.cast hα.symm)
            simpa [ea, eb, Equiv.permCongr_apply] using this⟩, by simp⟩)
      rw [hbij, hcard_eq, hα]; split_ifs <;> simp
    rw [hcnt]
    by_cases hab : α = β
    · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
      have hsq : cα * cβ = (V l : ℝ) ^ p * (p.factorial : ℝ) * (occFact α : ℝ) :=
        Real.mul_self_sqrt (by have := V_real_pos l; have := occFact_pos α; positivity)
      rw [hsq]; push_cast
      have hne : ((V l : ℝ) : ℂ) ^ p * (p.factorial : ℂ) * (occFact α : ℂ) ≠ 0 := by
        have hv : ((V l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (V_real_pos l).ne'
        have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
        have ho : (occFact α : ℂ) ≠ 0 := by exact_mod_cast (occFact_pos α).ne'
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero p hv) hf) ho
      field_simp [hne]; exact div_self (by
        have hv : ((l : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (l : ℝ) + 3 ≠ 0 by positivity)
        have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
        have ho : (occFact α : ℂ) ≠ 0 := by exact_mod_cast (occFact_pos α).ne'
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero p (pow_ne_zero 3 hv)) hf) ho)
    · simp [hab]
  -- Match `secInner (psi α) (psi β)` with `∑_{x : Injective} star (φ α x) * φ β x`!
  have hmatch : secInner (psi l α hα) (psi l β hβ) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin p → X l => Function.Injective x), star (φ α hα x) * φ β hβ x := by
    have hpsi_eq : ∀ (γ : O) (hγ : number γ = p) (A : FerroSpinGap.HSec l p) (x : Fin p → X l),
        Function.Injective x → Finset.univ.image x = A.1 →
        psi l γ hγ A = (Real.sqrt (p.factorial : ℝ) : ℂ) * φ γ hγ x := fun γ hγ A x hxi hxm => by
      dsimp [psi, φ]
      have hc : (Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ) * (occFact γ : ℝ)) : ℂ) =
          (Real.sqrt (p.factorial : ℝ) : ℂ) * (Real.sqrt ((V l : ℝ) ^ p * (occFact γ : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
        congr 2; ring
      rw [hc, mul_inv, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos p)).ne'),
        one_mul]
      congr 1
      let mkE : ∀ (z : Fin p → X l), Function.Injective z → Finset.univ.image z = A.1 → (Fin p ≃ A.1) :=
        fun z hzi hzm => Equiv.ofBijective
          (fun r => ⟨z r, hzm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
          ⟨fun r1 r2 h => hzi (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hzm.symm ▸ hu); exact ⟨r, rfl⟩⟩
      let ex : Fin p ≃ A.1 := mkE x hxi hxm
      have hex_val : ∀ r : Fin p, (ex r).1 = x r := fun _ => rfl
      have hmkE_val : ∀ (z : Fin p → X l) (hzi : Function.Injective z) (hzm : Finset.univ.image z = A.1) (r : Fin p),
          (mkE z hzi hzm r).1 = z r := fun _ _ _ _ => rfl
      have hbij_eq :
          (∑ y : {y : Fin p → X l // Function.Injective y ∧ Finset.univ.image y = A.1},
            ∏ r : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple γ (r.cast hγ.symm) i : ℝ) * sample (y.1 r) i : ℝ) : ℂ))) =
          ∑ τ : Equiv.Perm (Fin p),
            ∏ r : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple γ ((τ r).cast hγ.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ)) :=
        Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
          (fun y _ => ex.trans (mkE y.1 y.2.1 y.2.2).symm)
          (fun _ _ => Finset.mem_univ _)
          (fun y1 _ y2 _ heq => Subtype.ext (funext fun r => by
            have h1 : (ex.trans (mkE y1.1 y1.2.1 y1.2.2).symm).symm r =
                (ex.trans (mkE y2.1 y2.2.1 y2.2.2).symm).symm r :=
              congrArg (fun τ : Equiv.Perm (Fin p) => τ.symm r) heq
            have hval : ∀ (z : Fin p → X l) (hzi : Function.Injective z) (hzm : Finset.univ.image z = A.1),
                (ex.trans (mkE z hzi hzm).symm).symm r = ex.symm (mkE z hzi hzm r) := fun _ _ _ => rfl
            rw [hval y1.1 y1.2.1 y1.2.2, hval y2.1 y2.2.1 y2.2.2] at h1
            have := congrArg (fun s => (ex s).1) h1
            have h1' : (mkE y1.1 y1.2.1 y1.2.2 r).1 = (mkE y2.1 y2.2.1 y2.2.2 r).1 := by
              simpa [ex.apply_symm_apply] using this
            simpa [hmkE_val] using h1'))
          (fun τ _ => by
            have hzmτ : Finset.univ.image (x ∘ τ.symm) = A.1 := by
              ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
              constructor
              · rintro ⟨r, rfl⟩; exact hxm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
              · intro hu; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hxm.symm ▸ hu); exact ⟨τ r, by simp⟩
            refine ⟨⟨x ∘ τ.symm, hxi.comp τ.symm.injective, hzmτ⟩, Finset.mem_univ _, Equiv.ext fun r => ?_⟩
            let ey := mkE (x ∘ τ.symm) (hxi.comp τ.symm.injective) hzmτ
            change ey.symm (ex r) = τ r
            apply ey.injective; apply Subtype.ext
            rw [ey.apply_symm_apply, hex_val r, hmkE_val (x ∘ τ.symm) (hxi.comp τ.symm.injective) hzmτ]; simp [Function.comp_apply])
          (fun y _ => by
            let τ : Equiv.Perm (Fin p) := ex.trans (mkE y.1 y.2.1 y.2.2).symm
            exact Finset.prod_bij (fun r _ => τ.symm r) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => τ.symm.injective h) (fun r _ => ⟨τ r, Finset.mem_univ _, by simp⟩)
              fun r _ => by
                have hxy : y.1 r = x (τ.symm r) := by
                  have := congrArg Subtype.val (ex.apply_symm_apply (mkE y.1 y.2.1 y.2.2 r))
                  rw [hex_val, hmkE_val y.1 y.2.1 y.2.2 r] at this; exact this.symm
                have htr : τ (τ.symm r) = r := τ.apply_symm_apply r
                rw [hxy, htr])
      exact hbij_eq
    -- Fiber over `A = univ.image x`: each `A` has exactly `p!` injective enumerations `x`!
    let injSet : Finset (Fin p → X l) := Finset.univ.filter fun x => Function.Injective x
    have hsum_fib : ∑ x ∈ injSet, star (φ α hα x) * φ β hβ x =
        ∑ A : FerroSpinGap.HSec l p,
          ∑ x ∈ injSet.filter (fun x => Finset.univ.image x = A.1), star (φ α hα x) * φ β hβ x := by
      have := Finset.sum_fiberwise_of_maps_to (s := injSet)
        (t := (Finset.univ : Finset (FerroSpinGap.HSec l p)).image Subtype.val)
        (g := fun x : Fin p → X l => Finset.univ.image x)
        (fun x hx => Finset.mem_image.mpr ⟨⟨Finset.univ.image x, by
          rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hx).2, Finset.card_univ, Fintype.card_fin]⟩,
          Finset.mem_univ _, rfl⟩)
        (fun x => star (φ α hα x) * φ β hβ x)
      rw [← this, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    rw [show (Finset.univ.filter fun x : Fin p → X l => Function.Injective x) = injSet from rfl, hsum_fib]
    unfold secInner
    refine Finset.sum_congr rfl fun A _ => ?_
    -- Pick a representative injective enumeration `x₀` of `A.1`.
    have heq_card : Fintype.card (Fin p) = Fintype.card A.1 := by
      rw [Fintype.card_fin, Fintype.card_coe, A.2]
    let e0 : Fin p ≃ A.1 := Fintype.equivOfCardEq heq_card
    let x0 : Fin p → X l := fun r => (e0 r).1
    have hx0i : Function.Injective x0 := fun r1 r2 h => e0.injective (Subtype.ext h)
    have hx0m : Finset.univ.image x0 = A.1 := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, x0]; constructor
      · rintro ⟨r, rfl⟩; exact (e0 r).2
      · intro hu; exact ⟨e0.symm ⟨u, hu⟩, by simp⟩
    have hconst : ∀ x ∈ injSet.filter (fun x => Finset.univ.image x = A.1),
        star (φ α hα x) * φ β hβ x =
        ((p.factorial : ℂ))⁻¹ * (star (psi l α hα A) * psi l β hβ A) := fun x hx => by
      have hxi : Function.Injective x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hxm : Finset.univ.image x = A.1 := (Finset.mem_filter.mp hx).2
      have h1 := hpsi_eq α hα A x hxi hxm
      have h2 := hpsi_eq β hβ A x hxi hxm
      conv_rhs => rw [h1, h2]; simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      have hsq : (Real.sqrt (p.factorial : ℝ) : ℂ) * (Real.sqrt (p.factorial : ℝ) : ℂ) = (p.factorial : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
      have hne : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
      field_simp [hne]
      calc star (φ α hα x) * φ β hβ x * (p.factorial : ℂ)
          = star (φ α hα x) * φ β hβ x * ((Real.sqrt (p.factorial : ℝ) : ℂ) * (Real.sqrt (p.factorial : ℝ) : ℂ)) := by rw [hsq]
        _ = _ := by rw [Complex.star_def]; ring
    rw [Finset.sum_congr rfl hconst]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hfib_card : (injSet.filter (fun x => Finset.univ.image x = A.1)).card = p.factorial := by
      have h := Finset.card_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
        (t := injSet.filter (fun x => Finset.univ.image x = A.1))
        (fun τ _ => x0 ∘ τ)
        (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0i.comp τ.injective⟩, by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
          · rintro ⟨r, rfl⟩; exact hx0m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · intro hu; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hx0m.symm ▸ hu); exact ⟨τ.symm r, by simp⟩⟩)
        (fun τ1 _ τ2 _ heq => Equiv.ext fun r => hx0i (congrFun heq r))
        (fun x hx => by
          have hxi : Function.Injective x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hxm : Finset.univ.image x = A.1 := (Finset.mem_filter.mp hx).2
          let ex : Fin p ≃ A.1 := Equiv.ofBijective
            (fun r => ⟨x r, hxm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
            ⟨fun r1 r2 he => hxi (congrArg Subtype.val he),
             fun ⟨u, hu⟩ => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hxm.symm ▸ hu); exact ⟨r, rfl⟩⟩
          refine ⟨ex.trans e0.symm, Finset.mem_univ _, funext fun r => ?_⟩
          change (e0 (e0.symm (ex r))).1 = x r
          rw [e0.apply_symm_apply]; rfl)
      rw [← h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hfib_card, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos p).ne'), one_mul]
  rw [hmatch, ← hphi_full]
  have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin p → X l => Function.Injective x), star (φ α hα x) * φ β hβ x) -
      ∑ x : Fin p → X l, star (φ α hα x) * φ β hβ x =
      -∑ x ∈ Finset.univ.filter (fun x : Fin p → X l => ¬ Function.Injective x), star (φ α hα x) * φ β hβ x := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin p → X l => Function.Injective x)
      (fun x => star (φ α hα x) * φ β hβ x)
    rw [← hsplit]; ring
  rw [hsub, norm_neg]
  have hphi_bd : ∀ (γ : O) (hγ : number γ = p) (x : Fin p → X l),
      ‖φ γ hγ x‖ ≤ Real.sqrt (p.factorial : ℝ) / Real.sqrt ((V l : ℝ) ^ p) := fun γ hγ x => by
    dsimp [φ]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs : ‖∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p,
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple γ ((τ r).cast hγ.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ))‖ ≤
        (p.factorial : ℝ) := by
      calc _ ≤ ∑ _τ : Equiv.Perm (Fin p), (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ =>
              (norm_prod _ _).le.trans (le_of_eq (Finset.prod_eq_one fun r _ => by rw [Complex.norm_exp]; simp)))
        _ = (p.factorial : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hden_ge : Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ)) ≤
        Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ) * (occFact γ : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) (by exact_mod_cast occFact_pos γ))
    have hpos1 : 0 < Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ)) :=
      Real.sqrt_pos.mpr (by have := V_real_pos l; positivity)
    calc (Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ) * (occFact γ : ℝ)))⁻¹ * _
        ≤ (Real.sqrt ((V l : ℝ) ^ p * (p.factorial : ℝ)))⁻¹ * (p.factorial : ℝ) :=
          mul_le_mul (inv_anti₀ hpos1 hden_ge) hs (norm_nonneg _) (by positivity)
      _ = Real.sqrt (p.factorial : ℝ) / Real.sqrt ((V l : ℝ) ^ p) := by
          rw [Real.sqrt_mul (by positivity), mul_inv, mul_assoc,
            show (Real.sqrt (p.factorial : ℝ))⁻¹ * (p.factorial : ℝ) = Real.sqrt (p.factorial : ℝ) by
              have hp0 : 0 < Real.sqrt (p.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos p)
              rw [inv_mul_eq_div, div_eq_iff hp0.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]]
          rw [div_eq_inv_mul]
  have hcnt_noninj : ((Finset.univ.filter fun x : Fin p → X l => ¬ Function.Injective x).card : ℝ) ≤
      (p : ℝ) ^ 2 * (V l : ℝ) ^ (p - 1) := by
    cases p with
    | zero =>
      have : (Finset.univ.filter fun x : Fin 0 → X l => ¬ Function.Injective x) = ∅ := by
        ext x; simp [Function.Injective]
      rw [this]; simp
    | succ q =>
      have hsub_u : (Finset.univ.filter fun x : Fin (q + 1) → X l => ¬ Function.Injective x) ⊆
          Finset.univ.biUnion fun ij : {ij : Fin (q + 1) × Fin (q + 1) // ij.1 ≠ ij.2} =>
            Finset.univ.filter fun x : Fin (q + 1) → X l => x ij.1.1 = x ij.1.2 := by
        intro x hx
        have hni : ¬ Function.Injective x := (Finset.mem_filter.mp hx).2
        unfold Function.Injective at hni; push Not at hni
        obtain ⟨i, j, hij, hne⟩ := hni
        exact Finset.mem_biUnion.mpr ⟨⟨(i, j), hne⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      have hcard_pair : ∀ ij : {ij : Fin (q + 1) × Fin (q + 1) // ij.1 ≠ ij.2},
          (Finset.univ.filter fun x : Fin (q + 1) → X l => x ij.1.1 = x ij.1.2).card = V l ^ q := fun ⟨⟨i, j⟩, hne⟩ => by
        let e : {x : Fin (q + 1) → X l // x i = x j} ≃ ({r : Fin (q + 1) // r ≠ j} → X l) :=
          { toFun := fun x r => x.1 r.1
            invFun := fun f => ⟨fun r => if hr : r = j then f ⟨i, hne⟩ else f ⟨r, hr⟩, by simp [hne]⟩
            left_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun r => by by_cases hr : r = j <;> simp [hr, hx])
            right_inv := fun f => funext fun ⟨r, hr⟩ => by simp [hr] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_X]
        congr 1; rw [Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩]; omega
      have hnat : (Finset.univ.filter fun x : Fin (q + 1) → X l => ¬ Function.Injective x).card ≤
          (q + 1) ^ 2 * V l ^ q := by
        calc _ ≤ ∑ ij : {ij : Fin (q + 1) × Fin (q + 1) // ij.1 ≠ ij.2},
                (Finset.univ.filter fun x : Fin (q + 1) → X l => x ij.1.1 = x ij.1.2).card :=
              (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
          _ = Fintype.card {ij : Fin (q + 1) × Fin (q + 1) // ij.1 ≠ ij.2} * V l ^ q := by
              simp_rw [hcard_pair]; rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
          _ ≤ (q + 1) ^ 2 * V l ^ q := by
              refine Nat.mul_le_mul_right _ ?_
              calc _ ≤ Fintype.card (Fin (q + 1) × Fin (q + 1)) := Fintype.card_subtype_le _
                _ = (q + 1) ^ 2 := by rw [Fintype.card_prod, Fintype.card_fin, sq]
      simpa using (by exact_mod_cast hnat : ((Finset.univ.filter fun x : Fin (q + 1) → X l => ¬ Function.Injective x).card : ℝ) ≤ _)
  calc ‖∑ x ∈ Finset.univ.filter (fun x : Fin p → X l => ¬ Function.Injective x), star (φ α hα x) * φ β hβ x‖
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin p → X l => ¬ Function.Injective x), ‖φ α hα x‖ * ‖φ β hβ x‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp))
    _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin p → X l => ¬ Function.Injective x), (p.factorial : ℝ) / (V l : ℝ) ^ p :=
        Finset.sum_le_sum fun x _ => by
          have h1 := hphi_bd α hα x; have h2 := hphi_bd β hβ x
          refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_self_sqrt (by positivity)]
    _ = ((Finset.univ.filter fun x : Fin p → X l => ¬ Function.Injective x).card : ℝ) * ((p.factorial : ℝ) / (V l : ℝ) ^ p) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((p : ℝ) ^ 2 * (V l : ℝ) ^ (p - 1)) * ((p.factorial : ℝ) / (V l : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_right hcnt_noninj (by positivity)
    _ ≤ psiNormSqBound p / (V l : ℝ) := by
        unfold psiNormSqBound
        cases p with
        | zero => simp
        | succ q =>
          have hpow : (V l : ℝ) ^ (q + 1) = (V l : ℝ) ^ q * (V l : ℝ) := pow_succ _ _
          have hv : (V l : ℝ) ≠ 0 := (V_real_pos l).ne'
          rw [Nat.add_sub_cancel, hpow]
          have hfac_ge : (1 : ℝ) ≤ ((q + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (q + 1)
          calc (((q + 1 : ℕ) : ℝ) ^ 2 * (V l : ℝ) ^ q) * (((q + 1).factorial : ℝ) / ((V l : ℝ) ^ q * (V l : ℝ)))
              = ((q + 1).factorial : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 2 / (V l : ℝ) := by field_simp [hv]
            _ ≤ ((q + 1).factorial : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 / (V l : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) (V_real_pos l).le

/-! ### Lattice dispersion `enLat` and explicit Hamiltonian defect bound -/

def epsLat (l : ℕ) (k : K) : ℝ :=
  R l ^ 2 * ∑ i : Fin 3, (1 - Real.cos (2 * Real.pi * (k i : ℝ) / R l))

def enLat (l : ℕ) (α : O) : ℝ := α.sum fun k n => (n : ℝ) * epsLat l k

lemma epsLat_nonneg (l : ℕ) (k : K) : 0 ≤ epsLat l k :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _))

lemma enLat_nonneg (l : ℕ) (α : O) : 0 ≤ enLat l α :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (epsLat_nonneg l _)

lemma enLat_eq_sum_occTuple (l : ℕ) (α : O) :
    enLat l α = ∑ r : Fin (number α), epsLat l (occTuple α r) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := α.support)
    (g := occTuple α) (fun r _ => occTuple_mem_support α r) (fun r => epsLat l (occTuple α r))]
  unfold enLat Finsupp.sum
  dsimp only
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  calc ∑ r ∈ Finset.univ.filter (fun r => occTuple α r = k), epsLat l (occTuple α r)
      = ∑ _r ∈ Finset.univ.filter (fun r => occTuple α r = k), epsLat l k :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    _ = ((Finset.univ.filter fun r => occTuple α r = k).card : ℝ) * epsLat l k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (α k : ℝ) * epsLat l k := by rw [occTuple_count]

private lemma tendsto_R_sq_one_sub_cos (x : ℝ) :
    Filter.Tendsto (fun l : ℕ => R l ^ 2 * (1 - Real.cos (x / R l))) Filter.atTop (nhds (x ^ 2 / 2)) := by
  have hR_top : Filter.Tendsto R Filter.atTop Filter.atTop := by
    unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hzero : Filter.Tendsto (fun l : ℕ => x / (2 * R l)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hR_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hsin_sq : ∀ l : ℕ, R l ^ 2 * (1 - Real.cos (x / R l)) =
      2 * R l ^ 2 * Real.sin (x / (2 * R l)) ^ 2 := fun l => by
    have hR : R l ≠ 0 := (R_pos l).ne'
    rw [show x / R l = 2 * (x / (2 * R l)) by field_simp [hR], Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (x / (2 * R l)); nlinarith
  simp_rw [hsin_sq]
  by_cases hx : x = 0
  · subst hx; simp
  · have hratio : Filter.Tendsto (fun l : ℕ => Real.sin (x / (2 * R l)) / (x / (2 * R l)))
        Filter.atTop (nhds 1) := by
      have hnhds : Filter.Tendsto (fun l : ℕ => x / (2 * R l)) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
        tendsto_nhdsWithin_iff.mpr ⟨hzero, Filter.Eventually.of_forall fun l =>
          div_ne_zero hx (mul_ne_zero two_ne_zero (R_pos l).ne')⟩
      have hsin0 : Filter.Tendsto (fun y : ℝ => Real.sin y / y) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
        have hd := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
        rw [Real.cos_zero] at hd
        refine hd.congr fun y => by simp [slope_def_field]
      exact hsin0.comp hnhds
    have heq : ∀ l : ℕ, 2 * R l ^ 2 * Real.sin (x / (2 * R l)) ^ 2 =
        (x ^ 2 / 2) * (Real.sin (x / (2 * R l)) / (x / (2 * R l))) ^ 2 := fun l => by
      have hR : R l ≠ 0 := (R_pos l).ne'
      field_simp [hR, hx]
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := x ^ 2 / 2)).mul (hratio.pow 2)

lemma tendsto_enLat (α : O) : Filter.Tendsto (fun l : ℕ => enLat l α) Filter.atTop (nhds (energy α)) := by
  have heps : ∀ k : K, Filter.Tendsto (fun l : ℕ => epsLat l k) Filter.atTop (nhds (eps k)) := fun k => by
    unfold epsLat eps
    have h0 := tendsto_R_sq_one_sub_cos (2 * Real.pi * (k 0 : ℝ))
    have h1 := tendsto_R_sq_one_sub_cos (2 * Real.pi * (k 1 : ℝ))
    have h2 := tendsto_R_sq_one_sub_cos (2 * Real.pi * (k 2 : ℝ))
    have hl : (fun l : ℕ => R l ^ 2 * ∑ i : Fin 3, (1 - Real.cos (2 * Real.pi * (k i : ℝ) / R l))) =
        fun l : ℕ => R l ^ 2 * (1 - Real.cos (2 * Real.pi * (k 0 : ℝ) / R l)) +
          R l ^ 2 * (1 - Real.cos (2 * Real.pi * (k 1 : ℝ) / R l)) +
          R l ^ 2 * (1 - Real.cos (2 * Real.pi * (k 2 : ℝ) / R l)) :=
      funext fun l => by rw [Fin.sum_univ_three]; ring
    have hr : 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2 =
        (2 * Real.pi * (k 0 : ℝ)) ^ 2 / 2 + (2 * Real.pi * (k 1 : ℝ)) ^ 2 / 2 + (2 * Real.pi * (k 2 : ℝ)) ^ 2 / 2 := by
      rw [Fin.sum_univ_three]; ring
    rw [hl, hr]; exact (h0.add h1).add h2
  have htsum : ∀ (s : Finset K), (∀ k ∈ s, Filter.Tendsto (fun l => (α k : ℝ) * epsLat l k) Filter.atTop (nhds ((α k : ℝ) * eps k))) →
      Filter.Tendsto (fun l => ∑ k ∈ s, (α k : ℝ) * epsLat l k) Filter.atTop (nhds (∑ k ∈ s, (α k : ℝ) * eps k)) :=
    fun s hs => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have h1 : (fun l => ∑ k ∈ insert a s, (α k : ℝ) * epsLat l k) =
            fun l => (α a : ℝ) * epsLat l a + ∑ k ∈ s, (α k : ℝ) * epsLat l k :=
          funext fun l => Finset.sum_insert ha
        rw [h1, Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
  exact htsum α.support fun k _ => (heps k).const_mul (α k : ℝ)

lemma norm_one_sub_exp_I_le (θ : ℝ) : ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have h1 : 1 - Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · simp
    · congr 1; push_cast; ring
  rw [h1, norm_mul, show ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, one_mul]
  have h2 : Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (-2 * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
    rw [show -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; simp; ring
  rw [h2, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

def kMax (α : O) : ℝ := ∑ k ∈ α.support, ∑ i : Fin 3, |(k i : ℝ)|

lemma kMax_nonneg (α : O) : 0 ≤ kMax α :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_coord_le_kMax (α : O) {k : K} (hk : k ∈ α.support) (i : Fin 3) :
    |(k i : ℝ)| ≤ kMax α :=
  le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (k j : ℝ)) (Finset.mem_univ i))
    (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun j _ => abs_nonneg (m j : ℝ)) hk)

def defectBound (p : ℕ) (α : O) : ℝ :=
  Real.sqrt (3 * (p.factorial : ℝ) ^ 2 * (6 * (p : ℝ) * Real.pi * kMax α) ^ 2)

lemma defectBound_nonneg (p : ℕ) (α : O) : 0 ≤ defectBound p α := Real.sqrt_nonneg _

private def prevSite {l : ℕ} (u : X l) (i : Fin 3) : X l := fun j => u j - if j = i then 1 else 0

private lemma tip_prevSite {l : ℕ} (u : X l) (i : Fin 3) : tip (prevSite u i, i) = u := by
  ext j; unfold tip prevSite; by_cases h : j = i <;> simp [h]

private lemma prevSite_tip {l : ℕ} (e : E l) : prevSite (tip e) e.2 = e.1 := by
  ext j; unfold tip prevSite; by_cases h : j = e.2 <;> simp [h]

private lemma site_ne_tip {l : ℕ} (e : E l) : e.1 ≠ tip e := by
  intro h; have h1 := congrFun h e.2; unfold tip at h1; simp at h1
  have h01 : (1 : ZMod (l + 3)) ≠ 0 := by
    intro hz
    have hval := congrArg ZMod.val hz
    simp only [ZMod.val_zero] at hval
    have : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one_eq_one_mod (l + 3) ▸ Nat.mod_eq_of_lt (by omega)
    omega
  exact h01 h1

lemma card_colliding_HSec (l p : ℕ) :
    ((Finset.univ : Finset (FerroSpinGap.HSec l p)).filter fun A =>
      ∃ u ∈ A.1, ∃ i : Fin 3, tip (u, i) ∈ A.1).card ≤ 3 * V l ^ (p - 1) := by
  cases p with
  | zero =>
    have hempty : ((Finset.univ : Finset (FerroSpinGap.HSec l 0)).filter fun A =>
        ∃ u ∈ A.1, ∃ i : Fin 3, tip (u, i) ∈ A.1) = ∅ := by
      ext A; simp [Finset.card_eq_zero.mp A.2]
    rw [hempty]; simp
  | succ q =>
    cases q with
    | zero =>
      have hempty : ((Finset.univ : Finset (FerroSpinGap.HSec l 1)).filter fun A =>
          ∃ u ∈ A.1, ∃ i : Fin 3, tip (u, i) ∈ A.1) = ∅ := by
        ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨u, hu, i, ht⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp A.2
        have h1 : u = a := Finset.mem_singleton.mp (ha ▸ hu)
        have h2 : tip (u, i) = a := Finset.mem_singleton.mp (ha ▸ ht)
        exact site_ne_tip (u, i) (h1.trans h2.symm)
      rw [hempty]; simp
    | succ r =>
      let img := (Finset.univ : Finset (E l)).biUnion fun e =>
        ((Finset.univ : Finset (X l)).powersetCard r).image fun S => insert e.1 (insert (tip e) S)
      have hcard_le : ((Finset.univ : Finset (FerroSpinGap.HSec l (r + 2))).filter fun A =>
          ∃ u ∈ A.1, ∃ i : Fin 3, tip (u, i) ∈ A.1).card ≤ img.card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro A hA
        obtain ⟨u, hu, i, ht⟩ := (Finset.mem_filter.mp hA).2
        refine Finset.mem_biUnion.mpr ⟨(u, i), Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
        let S : Q l := (A.1.erase u).erase (tip (u, i))
        have hSc : S.card = r := by
          have ht' : tip (u, i) ∈ A.1.erase u := Finset.mem_erase.mpr ⟨(site_ne_tip (u, i)).symm, ht⟩
          rw [Finset.card_erase_of_mem ht', Finset.card_erase_of_mem hu, A.2]; omega
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, ?_⟩
        ext x; simp only [Finset.mem_insert, S, Finset.mem_erase]; constructor
        · rintro (rfl | rfl | ⟨_, _, hx⟩) <;> assumption
        · intro hx
          by_cases h1 : x = u
          · exact Or.inl h1
          · by_cases h2 : x = tip (u, i)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
      have hpow_le : ((Finset.univ : Finset (X l)).powersetCard r).card ≤ V l ^ r := by
        rw [Finset.card_powersetCard, Finset.card_univ, card_X]
        have hmul : (V l).choose r * r.factorial ≤ V l ^ r := by
          rw [mul_comm ((V l).choose r), ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow (V l) r
        exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)).trans hmul
      calc _ ≤ img.card := hcard_le
        _ ≤ ∑ e : E l, (((Finset.univ : Finset (X l)).powersetCard r).image fun S => insert e.1 (insert (tip e) S)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e : E l, V l ^ r := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hpow_le
        _ = 3 * V l * V l ^ r := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, FerroSpinGap.card_E]
        _ = 3 * V l ^ (r + 1) := by ring

lemma HMat_psi_defect (l : ℕ) {p : ℕ} (α : O) (hα : number α = p) :
    secNorm (fun A => (∑ B : FerroSpinGap.HSec l p, ((R l ^ 2 * FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B) -
      (enLat l α : ℂ) * psi l α hα A) ≤ defectBound p α / Real.sqrt (R l) := by
  let Ephase : (Fin p → X l) → ℂ := fun x =>
    ∏ r : Fin p, Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (r.cast hα.symm) i : ℝ) * sample (x r) i : ℝ) : ℂ))
  let enum : FerroSpinGap.HSec l p → Finset (Fin p → X l) := fun A =>
    Finset.univ.filter fun x => Function.Injective x ∧ Finset.univ.image x = A.1
  let normC : ℝ := (Real.sqrt ((V l : ℝ) ^ p * (occFact α : ℝ)))⁻¹
  have hpsi_rew : ∀ A : FerroSpinGap.HSec l p, psi l α hα A = (normC : ℂ) * ∑ x ∈ enum A, Ephase x := fun A => by
    unfold psi; dsimp [normC, Ephase, enum]; push_cast; congr 1
    exact Finset.sum_bij (fun x _ => x.1)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hH_act : ∀ A : FerroSpinGap.HSec l p,
      ∑ B : FerroSpinGap.HSec l p, ((R l ^ 2 * FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B =
      ((R l ^ 2 / 2 : ℝ) : ℂ) * ∑ e : E l,
        (psi l α hα A - psi l α hα (FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A)) := fun A => by
    have h1 : ∀ B : FerroSpinGap.HSec l p, FerroSpinGap.HMat l p A B =
        (1 / 2 : ℝ) * ∑ e : E l, ((if A = B then (1 : ℝ) else 0) -
          if FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A = B then 1 else 0) := fun B => by
      have hb := congrArg Complex.re (H_block A B)
      rw [Complex.ofReal_re] at hb; rw [← hb]
      unfold H; simp only [Matrix.of_apply]
      have : (1 / 2 : ℂ) * ∑ e : E l, ((if A.1 = B.1 then (1 : ℂ) else 0) -
          if A.1.image (Equiv.swap e.1 (tip e)) = B.1 then 1 else 0) =
          (((1 / 2 : ℝ) * ∑ e : E l, ((if A = B then (1 : ℝ) else 0) -
          if FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A = B then 1 else 0) : ℝ) : ℂ) := by
        push_cast; congr 1; refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        · by_cases h : A = B
          · subst h; simp
          · have hne : A.1 ≠ B.1 := fun he => h (Subtype.ext he); simp [h, hne]
        · have heq : (A.1.image (Equiv.swap e.1 (tip e)) = B.1) ↔
              (FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A = B) :=
            ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
          by_cases h : FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A = B <;> simp [heq, h]
      rw [this, Complex.ofReal_re]
    calc ∑ B, ((R l ^ 2 * FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B
        = ((R l ^ 2 / 2 : ℝ) : ℂ) * ∑ B, ∑ e : E l,
            (((if A = B then (1 : ℂ) else 0) -
              if FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A = B then 1 else 0) * psi l α hα B) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
          rw [h1 B]
          let dE : E l → ℝ := fun e =>
            (if A = B then (1 : ℝ) else 0) - if FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A = B then 1 else 0
          calc ((R l ^ 2 * ((1 / 2 : ℝ) * ∑ e : E l, dE e) : ℝ) : ℂ) * psi l α hα B
              = ((R l ^ 2 / 2 : ℝ) : ℂ) * (((∑ e : E l, dE e : ℝ) : ℂ) * psi l α hα B) := by
                rw [show R l ^ 2 * ((1 / 2 : ℝ) * ∑ e : E l, dE e) = (R l ^ 2 / 2) * ∑ e : E l, dE e by ring,
                  Complex.ofReal_mul, mul_assoc]
            _ = ((R l ^ 2 / 2 : ℝ) : ℂ) * ∑ e : E l, ((dE e : ℂ) * psi l α hα B) := by
                rw [Complex.ofReal_sum, Finset.sum_mul]
            _ = _ := by
                refine congrArg (((R l ^ 2 / 2 : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun e _ => ?_)
                dsimp only [dE]; rw [Complex.ofReal_sub]; split_ifs <;> simp
      _ = ((R l ^ 2 / 2 : ℝ) : ℂ) * ∑ e : E l,
            (psi l α hα A - psi l α hα (FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A)) := by
          congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
          simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
          simp
  have hsample_tip : ∀ (u : X l) (i j : Fin 3) (m : ℤ),
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * sample (tip (u, i)) j : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * sample u j : ℝ) : ℂ)) *
        if j = i then Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / R l : ℝ) : ℂ)) else 1 :=
    fun u i j m => by
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, ← Complex.exp_add]
        unfold sample tip; simp only [↓reduceIte]
        have hmod : ((u j + 1 : ZMod (l + 3)).val : ℝ) = ((u j).val : ℝ) + 1 -
            if (u j).val + 1 = l + 3 then (l + 3 : ℝ) else 0 := by
          have hv := ZMod.val_add (u j) (1 : ZMod (l + 3))
          have h1v : (1 : ZMod (l + 3)).val = 1 :=
            ZMod.val_one_eq_one_mod (l + 3) ▸ Nat.mod_eq_of_lt (by omega)
          rw [h1v] at hv
          have hlt := ZMod.val_lt (u j)
          by_cases he : (u j).val + 1 = l + 3
          · rw [he, Nat.mod_self] at hv; simp only [he, ↓reduceIte, hv, Nat.cast_zero]
            have hc : ((u j).val : ℝ) + 1 = (l : ℝ) + 3 := by exact_mod_cast he
            linarith
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; simp only [he, ↓reduceIte, hv, Nat.cast_add, Nat.cast_one, sub_zero]
        rw [hmod]
        by_cases he : (u j).val + 1 = l + 3
        · simp only [he, ↓reduceIte]
          have hR : (l + 3 : ℝ) = R l := rfl
          have hRne : (R l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (R_pos l).ne'
          rw [hR]
          have hper : Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * ((((u j).val : ℝ) + 1 - R l) / R l) : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * ((((u j).val : ℝ) + 1) / R l) : ℝ) : ℂ) +
                (-m : ℤ) * (2 * Real.pi * Complex.I)) := by
            congr 1; push_cast
            have hRc : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast (show (l : ℝ) + 3 ≠ 0 by positivity)
            change Complex.I * (2 * ↑Real.pi * ↑m * ((↑(u j).val + 1 - ((l : ℂ) + 3)) / ((l : ℂ) + 3))) =
              Complex.I * (2 * ↑Real.pi * ↑m * ((↑(u j).val + 1) / ((l : ℂ) + 3))) + -↑m * (2 * ↑Real.pi * Complex.I)
            field_simp [hRc]; ring
          rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          congr 1; push_cast; ring
        · simp only [he, ↓reduceIte, sub_zero]; congr 1; push_cast; ring
      · rw [ite_eq_right hji, mul_one]; unfold sample tip; simp [hji]
  have hE_swap : ∀ (x : Fin p → X l) (e : E l), Function.Injective x →
      let A := Finset.univ.image x
      (e.1 ∈ A ∧ tip e ∉ A → ∀ r0 : Fin p, x r0 = e.1 →
        Ephase (Equiv.swap e.1 (tip e) ∘ x) = Ephase x *
          Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r0.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ))) ∧
      (e.1 ∉ A ∧ tip e ∈ A → ∀ r0 : Fin p, x r0 = tip e →
        Ephase (Equiv.swap e.1 (tip e) ∘ x) = Ephase x *
          Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r0.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ))) := by
    intro x e hxi A
    let F : Fin p → X l → ℂ := fun r y =>
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (occTuple α (r.cast hα.symm) i : ℝ) * sample y i : ℝ) : ℂ))
    have hprod_step : ∀ (u v : X l) (r0 : Fin p), x r0 = u → v ∉ A →
        (∏ r : Fin p, F r (Equiv.swap u v (x r))) =
        (∏ r ∈ Finset.univ.erase r0, F r (x r)) * F r0 v :=
      fun u v r0 hr0 hv => by
        rw [← Finset.mul_prod_erase (s := Finset.univ) (f := fun r : Fin p => F r (Equiv.swap u v (x r)))
          (a := r0) (Finset.mem_univ r0), mul_comm]
        have hhead : F r0 (Equiv.swap u v (x r0)) = F r0 v := by rw [hr0, Equiv.swap_apply_left]
        have htail : (∏ r ∈ Finset.univ.erase r0, F r (Equiv.swap u v (x r))) =
            ∏ r ∈ Finset.univ.erase r0, F r (x r) :=
          Finset.prod_congr rfl fun r hr => by
            have hne_u : x r ≠ u := fun he => (Finset.mem_erase.mp hr).1 (hxi (he.trans hr0.symm))
            have hne_v : x r ≠ v := fun he => hv (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
            rw [Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
        rw [hhead, htail]
    have hratio : ∀ (u : X l) (i : Fin 3) (m : K),
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (m j : ℝ) * sample (tip (u, i)) j : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (m j : ℝ) * sample u j : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) / R l : ℝ) : ℂ)) := fun u i m => by
      have hsp : ∀ y : X l, Complex.exp (Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (m j : ℝ) * sample y j : ℝ) : ℂ)) =
          ∏ j : Fin 3, Complex.exp (Complex.I * ((2 * Real.pi * (m j : ℝ) * sample y j : ℝ) : ℂ)) := fun y => by
        rw [← Complex.exp_sum]; congr 1; push_cast
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsp (tip (u, i)), hsp u]
      simp_rw [hsample_tip u i _ _, Finset.prod_mul_distrib]
      congr 1; simp
    constructor
    · rintro ⟨_, ht⟩ r0 hr0
      change (∏ r : Fin p, F r (Equiv.swap e.1 (tip e) (x r))) = _
      rw [hprod_step e.1 (tip e) r0 hr0 ht]
      have hr : F r0 (tip e) = F r0 e.1 * Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r0.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ)) :=
        hratio e.1 e.2 (occTuple α (r0.cast hα.symm))
      rw [hr]; dsimp only [Ephase]
      rw [← Finset.mul_prod_erase (s := Finset.univ) (f := fun r => F r (x r)) (a := r0) (Finset.mem_univ r0), hr0]; ring
    · rintro ⟨hu, _⟩ r0 hr0
      have hsw : Equiv.swap e.1 (tip e) = Equiv.swap (tip e) e.1 := Equiv.swap_comm _ _
      rw [hsw]
      change (∏ r : Fin p, F r (Equiv.swap (tip e) e.1 (x r))) = _
      rw [hprod_step (tip e) e.1 r0 hr0 hu]
      have hr : F r0 (tip e) = F r0 e.1 * Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r0.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ)) :=
        hratio e.1 e.2 (occTuple α (r0.cast hα.symm))
      have hback : F r0 e.1 = F r0 (tip e) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r0.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ)) := by
        rw [hr, mul_assoc, ← Complex.exp_add]; rw [show Complex.I * ((2 * Real.pi * (occTuple α (r0.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ) +
          -Complex.I * ((2 * Real.pi * (occTuple α (r0.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
      rw [hback]; dsimp only [Ephase]
      rw [← Finset.mul_prod_erase (s := Finset.univ) (f := fun r => F r (x r)) (a := r0) (Finset.mem_univ r0), hr0]; ring
  let res : FerroSpinGap.HSec l p → ℂ := fun A =>
    (∑ B : FerroSpinGap.HSec l p, ((R l ^ 2 * FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B) -
      (enLat l α : ℂ) * psi l α hα A
  have hres_edge : ∀ (A : FerroSpinGap.HSec l p) (e : E l),
      psi l α hα A - psi l α hα (FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A) =
      (normC : ℂ) * ∑ x ∈ enum A, (Ephase x - Ephase (Equiv.swap e.1 (tip e) ∘ x)) := fun A e => by
    rw [hpsi_rew A, hpsi_rew _, ← mul_sub]
    refine congrArg ((normC : ℂ) * ·) ?_
    have hbij : ∑ y ∈ enum (FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A), Ephase y =
        ∑ x ∈ enum A, Ephase (Equiv.swap e.1 (tip e) ∘ x) := by
      symm
      refine Finset.sum_bij (fun x _ => Equiv.swap e.1 (tip e) ∘ x) ?_
        (fun x1 _ x2 _ heq => funext fun r => (Equiv.swap e.1 (tip e)).injective (congrFun heq r))
        (fun y hy => ⟨Equiv.swap e.1 (tip e) ∘ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Equiv.swap e.1 (tip e)).injective.comp (Finset.mem_filter.mp hy).2.1, by
            ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            have hm : (Finset.univ.image y) = A.1.image (Equiv.swap e.1 (tip e)) := (Finset.mem_filter.mp hy).2.2
            constructor
            · rintro ⟨r, rfl⟩
              obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp (hm ▸ Finset.mem_image_of_mem y (Finset.mem_univ r))
              rw [← hw']; simpa using hw
            · intro hu
              obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hm.symm ▸ Finset.mem_image_of_mem (Equiv.swap e.1 (tip e)) hu)
              exact ⟨r, by rw [hr]; simp⟩⟩, funext fun r => by simp⟩)
        (fun _ _ => rfl)
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Equiv.swap e.1 (tip e)).injective.comp (Finset.mem_filter.mp hx).2.1, ?_⟩
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      change (∃ a, (Equiv.swap e.1 (tip e)) (x a) = u) ↔ u ∈ A.1.image (Equiv.swap e.1 (tip e))
      rw [← (Finset.mem_filter.mp hx).2.2]; simp [Finset.mem_image]
    rw [hbij, ← Finset.sum_sub_distrib]
  have hres_formula : ∀ A : FerroSpinGap.HSec l p,
      res A = -((R l ^ 2 / 2 : ℝ) : ℂ) * (normC : ℂ) * ∑ x ∈ enum A, Ephase x *
        ∑ r : Fin p, ∑ i : Fin 3,
          ((if tip (x r, i) ∈ A.1 then 1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0) +
           (if prevSite (x r) i ∈ A.1 then 1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0)) :=
    fun A => by
      dsimp [res]
      have hrew_sum : ∑ e : E l, (psi l α hα A - psi l α hα (FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A)) =
          (normC : ℂ) * ∑ e : E l, ∑ x ∈ enum A, (Ephase x - Ephase (Equiv.swap e.1 (tip e) ∘ x)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => hres_edge A e
      rw [hH_act A, hrew_sum, hpsi_rew A]
      have hgood : ∀ e : E l,
          ∑ x ∈ enum A, (Ephase x - Ephase (Equiv.swap e.1 (tip e) ∘ x)) =
          ∑ x ∈ enum A, Ephase x * ∑ r : Fin p,
            ((if x r = e.1 ∧ tip e ∉ A.1 then 1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ)) else 0) +
             (if x r = tip e ∧ e.1 ∉ A.1 then 1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ)) else 0)) :=
        fun e => by
          by_cases hu : e.1 ∈ A.1 <;> by_cases ht : tip e ∈ A.1
          · have hperm : FerroSpinGap.permAction (Equiv.swap e.1 (tip e)) A = A := Subtype.ext (by
              ext w
              change w ∈ A.1.image (Equiv.swap e.1 (tip e)) ↔ w ∈ A.1
              simp only [Finset.mem_image]; constructor
              · rintro ⟨a, ha, rfl⟩
                by_cases h1 : a = e.1
                · subst h1; simpa using ht
                · by_cases h2 : a = tip e
                  · subst h2; simpa using hu
                  · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
              · intro hw
                by_cases h1 : w = e.1
                · subst h1; exact ⟨tip e, ht, by simp⟩
                · by_cases h2 : w = tip e
                  · subst h2; exact ⟨e.1, hu, by simp⟩
                  · exact ⟨w, hw, Equiv.swap_apply_of_ne_of_ne h1 h2⟩)
            have h0 : ∑ x ∈ enum A, (Ephase x - Ephase (Equiv.swap e.1 (tip e) ∘ x)) = 0 := by
              have := hres_edge A e
              rw [hperm, sub_self] at this
              have hne : (normC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero
                (Real.sqrt_pos.mpr (by have := V_real_pos l; have := occFact_pos α; positivity)).ne')
              exact (mul_eq_zero.mp this.symm).resolve_left hne
            rw [h0]; symm; refine Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
            simp [hu, ht]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxi := (Finset.mem_filter.mp hx).2.1
            have hxm := (Finset.mem_filter.mp hx).2.2
            obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (hxm.symm ▸ hu)
            rw [Finset.sum_eq_single r0]
            · simp only [hr0, ht, not_false_eq_true, and_self, hu, not_true_eq_false, and_false, ↓reduceIte, add_zero]
              rw [(hE_swap x e hxi).1 ⟨hxm.symm ▸ hu, hxm.symm ▸ ht⟩ r0 hr0]; ring
            · intro r _ hne
              have h1 : x r ≠ e.1 := fun he => hne (hxi (he.trans hr0.symm))
              simp [h1, hu]
            · intro h; exact absurd (Finset.mem_univ r0) h
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxi := (Finset.mem_filter.mp hx).2.1
            have hxm := (Finset.mem_filter.mp hx).2.2
            obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (hxm.symm ▸ ht)
            rw [Finset.sum_eq_single r0]
            · simp only [hr0, hu, not_false_eq_true, and_self, ht, not_true_eq_false, and_false, ↓reduceIte, zero_add]
              rw [(hE_swap x e hxi).2 ⟨hxm.symm ▸ hu, hxm.symm ▸ ht⟩ r0 hr0]; ring
            · intro r _ hne
              have h1 : x r ≠ tip e := fun he => hne (hxi (he.trans hr0.symm))
              simp [h1, ht]
            · intro h; exact absurd (Finset.mem_univ r0) h
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxm := (Finset.mem_filter.mp hx).2.2
            have heq : Equiv.swap e.1 (tip e) ∘ x = x := funext fun r =>
              Equiv.swap_apply_of_ne_of_ne
                (fun h => hu (h ▸ hxm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)))
                (fun h => ht (h ▸ hxm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)))
            rw [heq, sub_self]; symm; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
            have h1 : x r ≠ e.1 := fun h => hu (h ▸ hxm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
            have h2 : x r ≠ tip e := fun h => ht (h ▸ hxm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
            simp [h1, h2]
      simp_rw [hgood]; rw [Finset.sum_comm]
      have hreidx : ∀ x ∈ enum A,
          ∑ e : E l, Ephase x * ∑ r : Fin p,
            ((if x r = e.1 ∧ tip e ∉ A.1 then 1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ)) else 0) +
             (if x r = tip e ∧ e.1 ∉ A.1 then 1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) e.2 : ℝ) / R l : ℝ) : ℂ)) else 0)) =
          Ephase x * ∑ r : Fin p, ∑ i : Fin 3,
            ((if tip (x r, i) ∉ A.1 then 1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0) +
             (if prevSite (x r) i ∉ A.1 then 1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0)) :=
        fun x _ => by
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib]; congr 1
          · rw [Finset.sum_eq_single (x r)]
            · simp
            · intro u _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single (prevSite (x r) i)]
            · simp [tip_prevSite]
            · intro u _ hne
              have : x r ≠ tip (u, i) := fun he => hne (by rw [he, prevSite_tip])
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
      have hen : (enLat l α : ℂ) = ((R l ^ 2 / 2 : ℝ) : ℂ) * ∑ r : Fin p, ∑ i : Fin 3,
          ((1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ))) +
           (1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)))) := by
        rw [enLat_eq_sum_occTuple]
        have hre : ∀ r : Fin p, ∑ i : Fin 3,
            ((1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ))) +
             (1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)))) =
            ((2 * ∑ i : Fin 3, (1 - Real.cos (2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l)) : ℝ) : ℂ) :=
          fun r => by
            rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            set θ : ℝ := 2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l
            have hc1 : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
              rw [mul_comm, Complex.exp_mul_I]; simp
            have hc2 : Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
              rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
              simp; ring
            rw [hc1, hc2, Complex.ofReal_sub, Complex.ofReal_one]; ring
        simp_rw [hre, ← Complex.ofReal_sum]
        rw [show (∑ r : Fin (number α), epsLat l (occTuple α r)) = ∑ r : Fin p, epsLat l (occTuple α (r.cast hα.symm)) from
          Fintype.sum_equiv (finCongr hα) _ _ fun r => by congr 2]
        unfold epsLat; push_cast
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [Finset.sum_congr rfl hreidx, hen]
      have hfactor : ∀ (f1 : (Fin p → X l) → Fin p → Fin 3 → ℂ) (f2 : Fin p → Fin 3 → ℂ),
          ((R l ^ 2 / 2 : ℝ) : ℂ) * ((normC : ℂ) * ∑ x ∈ enum A, Ephase x * ∑ r : Fin p, ∑ i : Fin 3, f1 x r i) -
          (((R l ^ 2 / 2 : ℝ) : ℂ) * ∑ r : Fin p, ∑ i : Fin 3, f2 r i) * ((normC : ℂ) * ∑ x ∈ enum A, Ephase x) =
          -((R l ^ 2 / 2 : ℝ) : ℂ) * (normC : ℂ) * ∑ x ∈ enum A, Ephase x *
            ((∑ r : Fin p, ∑ i : Fin 3, f2 r i) - (∑ r : Fin p, ∑ i : Fin 3, f1 x r i)) :=
        fun f1 f2 => by
          have hs : ∑ x ∈ enum A, Ephase x * ((∑ r, ∑ i, f2 r i) - (∑ r, ∑ i, f1 x r i)) =
              (∑ r, ∑ i, f2 r i) * (∑ x ∈ enum A, Ephase x) -
              ∑ x ∈ enum A, Ephase x * ∑ r, ∑ i, f1 x r i := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (∑ x ∈ enum A, Ephase x)]
          rw [hs]; ring
      rw [hfactor]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_; congr 1
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : tip (x r, i) ∈ A.1 <;> by_cases h2 : prevSite (x r) i ∈ A.1 <;> simp [h1, h2]
  let colSet := (Finset.univ : Finset (FerroSpinGap.HSec l p)).filter fun A =>
    ∃ u ∈ A.1, ∃ i : Fin 3, tip (u, i) ∈ A.1
  have hres_zero : ∀ A : FerroSpinGap.HSec l p, A ∉ colSet → res A = 0 := fun A hA => by
    rw [hres_formula A]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_))
    have hxr : x r ∈ A.1 := (Finset.mem_filter.mp hx).2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have h1 : tip (x r, i) ∉ A.1 := fun ht => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x r, hxr, i, ht⟩)
    have h2 : prevSite (x r) i ∉ A.1 := fun hp => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, prevSite (x r) i, hp, i, by rwa [tip_prevSite]⟩)
    simp [h1, h2]
  have hres_bd : ∀ A : FerroSpinGap.HSec l p,
      ‖res A‖ ≤ ((p.factorial : ℝ) / Real.sqrt ((V l : ℝ) ^ p)) * (6 * (p : ℝ) * Real.pi * kMax α * R l) := fun A => by
    rw [hres_formula A, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hnormC : normC ≤ (Real.sqrt ((V l : ℝ) ^ p))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by have := V_real_pos l; positivity))
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) (by exact_mod_cast occFact_pos α)))
    have hcard_enum : (enum A).card = p.factorial := by
      have heq_c : Fintype.card (Fin p) = Fintype.card A.1 := by rw [Fintype.card_fin, Fintype.card_coe, A.2]
      let e0 : Fin p ≃ A.1 := Fintype.equivOfCardEq heq_c
      let x0 : Fin p → X l := fun r => (e0 r).1
      have hx0i : Function.Injective x0 := fun r1 r2 h => e0.injective (Subtype.ext h)
      have hx0m : Finset.univ.image x0 = A.1 := by
        ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, x0]; constructor
        · rintro ⟨r, rfl⟩; exact (e0 r).2
        · intro hu; exact ⟨e0.symm ⟨u, hu⟩, by simp⟩
      have h := Finset.card_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin p)))) (t := enum A)
        (fun τ _ => x0 ∘ τ)
        (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0i.comp τ.injective, by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]; constructor
          · rintro ⟨r, rfl⟩; exact hx0m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · intro hu; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hx0m.symm ▸ hu); exact ⟨τ.symm r, by simp⟩⟩)
        (fun τ1 _ τ2 _ heq => Equiv.ext fun r => hx0i (congrFun heq r))
        (fun x hx => by
          have hxi := (Finset.mem_filter.mp hx).2.1; have hxm := (Finset.mem_filter.mp hx).2.2
          let ex : Fin p ≃ A.1 := Equiv.ofBijective
            (fun r => ⟨x r, hxm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
            ⟨fun r1 r2 he => hxi (congrArg Subtype.val he),
             fun ⟨u, hu⟩ => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hxm.symm ▸ hu); exact ⟨r, rfl⟩⟩
          refine ⟨ex.trans e0.symm, Finset.mem_univ _, funext fun r => by change (e0 (e0.symm (ex r))).1 = x r; rw [e0.apply_symm_apply]; rfl⟩)
      rw [← h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hinner_bd : ∀ x ∈ enum A,
        ‖Ephase x * ∑ r : Fin p, ∑ i : Fin 3,
          ((if tip (x r, i) ∈ A.1 then 1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0) +
           (if prevSite (x r) i ∈ A.1 then 1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0))‖ ≤
        12 * (p : ℝ) * Real.pi * kMax α / R l := fun x _ => by
      rw [norm_mul, show ‖Ephase x‖ = 1 by dsimp [Ephase]; rw [norm_prod]; exact Finset.prod_eq_one fun _ _ => by rw [Complex.norm_exp]; simp, one_mul]
      calc _ ≤ ∑ r : Fin p, ∑ i : Fin 3, (4 * Real.pi * kMax α / R l) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
              refine (norm_add_le _ _).trans ?_
              have hlip : ∀ sgn : ℝ, |sgn| = 1 →
                  ‖1 - Complex.exp (Complex.I * ((sgn * (2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l) : ℝ) : ℂ))‖ ≤
                  2 * Real.pi * kMax α / R l := fun sgn hsgn => by
                refine (norm_one_sub_exp_I_le _).trans ?_
                rw [abs_mul, hsgn, one_mul, abs_div, abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos (R_pos l)]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (abs_coord_le_kMax α (occTuple_mem_support α _) i) (by positivity))
                  (R_pos l).le
              have hb1 : ‖if tip (x r, i) ∈ A.1 then 1 - Complex.exp (Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0‖ ≤
                  2 * Real.pi * kMax α / R l := by
                split_ifs
                · simpa using hlip 1 (by norm_num)
                · simp; have := kMax_nonneg α; have := R_pos l; positivity
              have hb2 : ‖if prevSite (x r) i ∈ A.1 then 1 - Complex.exp (-Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ)) else 0‖ ≤
                  2 * Real.pi * kMax α / R l := by
                split_ifs
                · rw [show -Complex.I * ((2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l : ℝ) : ℂ) =
                    Complex.I * (((-1 : ℝ) * (2 * Real.pi * (occTuple α (r.cast hα.symm) i : ℝ) / R l) : ℝ) : ℂ) by push_cast; ring]
                  exact hlip (-1) (by norm_num)
                · simp; have := kMax_nonneg α; have := R_pos l; positivity
              exact (add_le_add hb1 hb2).trans_eq (by ring)))
        _ = 12 * (p : ℝ) * Real.pi * kMax α / R l := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_bd : ‖∑ x ∈ enum A, Ephase x * _‖ ≤ (p.factorial : ℝ) * (12 * (p : ℝ) * Real.pi * kMax α / R l) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hinner_bd).trans_eq (by rw [Finset.sum_const, hcard_enum, nsmul_eq_mul]))
    calc R l ^ 2 / 2 * normC * _
        ≤ R l ^ 2 / 2 * (Real.sqrt ((V l : ℝ) ^ p))⁻¹ * ((p.factorial : ℝ) * (12 * (p : ℝ) * Real.pi * kMax α / R l)) := by
          have := kMax_nonneg α; have := R_pos l
          refine mul_le_mul (mul_le_mul_of_nonneg_left hnormC (by positivity)) hsum_bd (norm_nonneg _) (by positivity)
      _ = ((p.factorial : ℝ) / Real.sqrt ((V l : ℝ) ^ p)) * (6 * (p : ℝ) * Real.pi * kMax α * R l) := by
          field_simp [(R_pos l).ne']; ring
  unfold secNorm defectBound
  rw [show Real.sqrt (3 * (p.factorial : ℝ) ^ 2 * (6 * (p : ℝ) * Real.pi * kMax α) ^ 2) / Real.sqrt (R l) =
      Real.sqrt (3 * (p.factorial : ℝ) ^ 2 * (6 * (p : ℝ) * Real.pi * kMax α) ^ 2 / R l) from
    (Real.sqrt_div (by positivity) _).symm]
  refine Real.sqrt_le_sqrt ?_
  unfold secNormSq
  rw [show (∑ A : FerroSpinGap.HSec l p, ‖res A‖ ^ 2) = ∑ A ∈ colSet, ‖res A‖ ^ 2 by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA => by rw [hres_zero A hA]; simp]
  calc ∑ A ∈ colSet, ‖res A‖ ^ 2
      ≤ ∑ _A ∈ colSet, (((p.factorial : ℝ) / Real.sqrt ((V l : ℝ) ^ p)) * (6 * (p : ℝ) * Real.pi * kMax α * R l)) ^ 2 :=
        Finset.sum_le_sum fun A _ => pow_le_pow_left₀ (norm_nonneg _) (hres_bd A) 2
    _ = (colSet.card : ℝ) * (((p.factorial : ℝ) ^ 2 / (V l : ℝ) ^ p) * (6 * (p : ℝ) * Real.pi * kMax α) ^ 2 * R l ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; congr 1
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow]; ring
    _ ≤ (3 * (V l : ℝ) ^ (p - 1)) * (((p.factorial : ℝ) ^ 2 / (V l : ℝ) ^ p) * (6 * (p : ℝ) * Real.pi * kMax α) ^ 2 * R l ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_colliding_HSec l p) (by positivity)
    _ ≤ 3 * (p.factorial : ℝ) ^ 2 * (6 * (p : ℝ) * Real.pi * kMax α) ^ 2 / R l := by
        cases p with
        | zero => simp
        | succ q =>
          rw [Nat.add_sub_cancel, pow_succ, V_eq_R_pow]
          have hR : R l ≠ 0 := (R_pos l).ne'
          have hV : (R l ^ 3) ^ q ≠ 0 := pow_ne_zero q (pow_ne_zero 3 hR)
          apply le_of_eq; field_simp [hR, hV]; ring

lemma heatSec_psi_approx (l : ℕ) {p : ℕ} (α : O) (hα : number α = p) {t : ℝ} (ht : 0 ≤ t) :
    secNorm (heatSec l p t *ᵥ psi l α hα - (Real.exp (-t * enLat l α) : ℂ) • psi l α hα) ≤
      t * defectBound p α / Real.sqrt (R l) := by
  have hRc : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast (show (l : ℝ) + 3 ≠ 0 by positivity)
  have hc : (((-t * R l ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
    rw [Complex.ofReal_re]; nlinarith [sq_nonneg (R l)]
  have hE0 : 0 ≤ enLat l α / R l ^ 2 := div_nonneg (enLat_nonneg l α) (sq_nonneg _)
  have h1 := secMat_mulVec_duhamel (l := l) (p := p) hc hE0 (psi l α hα)
  have harg : (((-t * R l ^ 2 : ℝ) : ℂ)) * ((enLat l α / R l ^ 2 : ℝ) : ℂ) = ((-t * enLat l α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [(R_pos l).ne']
  rw [harg, ← Complex.ofReal_exp] at h1
  have hnorm_c : ‖(((-t * R l ^ 2 : ℝ) : ℂ))‖ = t * R l ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg (R l)])]; ring
  rw [hnorm_c] at h1
  have hscale : (fun A => (∑ B : FerroSpinGap.HSec l p, ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B) -
      ((enLat l α / R l ^ 2 : ℝ) : ℂ) * psi l α hα A) =
      ((R l ^ 2 : ℝ)⁻¹ : ℂ) • (fun A => (∑ B : FerroSpinGap.HSec l p, ((R l ^ 2 * FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B) -
        (enLat l α : ℂ) * psi l α hα A) := by
    funext A; simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun B _ => ?_; unfold R; push_cast; field_simp [hRc]
    · unfold R; push_cast; field_simp [hRc]
  rw [hscale, secNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (R_pos l)),
    ← mul_assoc, mul_inv_cancel_right₀ (sq_pos_of_pos (R_pos l)).ne'] at h1
  exact h1.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (HMat_psi_defect l α hα) ht)

lemma unitUSec_psi_approx (l : ℕ) {p : ℕ} (α : O) (hα : number α = p) (s : ℝ) :
    secNorm (secMat l p (Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)) *ᵥ psi l α hα -
      Complex.exp (Complex.I * ((s * enLat l α : ℝ) : ℂ)) • psi l α hα) ≤
      |s| * defectBound p α / Real.sqrt (R l) := by
  have hRc : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast (show (l : ℝ) + 3 ≠ 0 by positivity)
  have hc : (Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; norm_num
  have hE0 : 0 ≤ enLat l α / R l ^ 2 := div_nonneg (enLat_nonneg l α) (sq_nonneg _)
  have h1 := secMat_mulVec_duhamel (l := l) (p := p) hc hE0 (psi l α hα)
  have harg : (Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)) * ((enLat l α / R l ^ 2 : ℝ) : ℂ) =
      Complex.I * ((s * enLat l α : ℝ) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul]; congr 2; field_simp [(R_pos l).ne']
  rw [harg] at h1
  have hnorm_c : ‖Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)‖ = |s| * R l ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos (R_pos l))]
  rw [hnorm_c] at h1
  have hscale : (fun A => (∑ B : FerroSpinGap.HSec l p, ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B) -
      ((enLat l α / R l ^ 2 : ℝ) : ℂ) * psi l α hα A) =
      ((R l ^ 2 : ℝ)⁻¹ : ℂ) • (fun A => (∑ B : FerroSpinGap.HSec l p, ((R l ^ 2 * FerroSpinGap.HMat l p A B : ℝ) : ℂ) * psi l α hα B) -
        (enLat l α : ℂ) * psi l α hα A) := by
    funext A; simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun B _ => ?_; unfold R; push_cast; field_simp [hRc]
    · unfold R; push_cast; field_simp [hRc]
  rw [hscale, secNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (R_pos l)),
    ← mul_assoc, mul_inv_cancel_right₀ (sq_pos_of_pos (R_pos l)).ne'] at h1
  exact h1.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (HMat_psi_defect l α hα) (abs_nonneg s))

end FerroDQSTL
