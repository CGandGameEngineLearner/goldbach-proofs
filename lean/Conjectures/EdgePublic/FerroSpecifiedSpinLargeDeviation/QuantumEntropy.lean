import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MatrixTools

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section QuantumEntropy

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def negEnt {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)

noncomputable def gibbsZ {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-β * hH.eigenvalues i)

noncomputable def gibbsMat {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) : Matrix n n ℂ :=
  hermFunc hH (fun x => Real.exp (-β * x))

lemma gibbsMat_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat hH β).IsHermitian :=
  hermFunc_isHermitian hH _

lemma gibbsMat_posSemidef {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat hH β).PosSemidef :=
  hermFunc_posSemidef hH _ fun _ => (Real.exp_pos _).le

lemma gibbsMat_trace {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat hH β).trace = (gibbsZ hH β : ℂ) := by
  unfold gibbsMat hermFunc gibbsZ
  rw [hermFuncC_trace, Complex.ofReal_sum]

lemma gibbsZ_pos [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < gibbsZ hH β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma gibbsMat_eq_matExp {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsMat hH β = matExp ((-β : ℂ) • H) := by
  rw [matExp_eq_hermFuncC hH (-β : ℂ)]
  unfold gibbsMat hermFunc
  refine hermFuncC_congr hH fun i => ?_
  rw [show (-β : ℂ) = ((-β : ℝ) : ℂ) by simp, ← Complex.ofReal_mul, Complex.ofReal_exp]

lemma gibbsMat_commute_of_commute {H B : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (hHB : H * B = B * H) : gibbsMat hH β * B = B * gibbsMat hH β :=
  hermFuncC_commute_of_commute hH (fun x => (Real.exp (-β * x) : ℂ)) hHB

noncomputable def relEntGibbs {ρ H : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hH : H.IsHermitian)
    (β : ℝ) : ℝ :=
  negEnt hρ + β * qExpR ρ H + Real.log (gibbsZ hH β)

lemma toEucCLM_eigenvector {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : n) :
    toEucCLM A (hA.eigenvectorBasis j) = (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  ext a
  have hm := congr_fun (hA.mulVec_eigenvectorBasis j) a
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hm
  exact hm

lemma inner_mul_inner_symm (x y : EuclideanSpace ℂ n) :
    inner ℂ x y * inner ℂ y x = ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm y x, Complex.mul_conj']; push_cast; rfl

lemma inner_self_eq_one_of_unit {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    inner ℂ v v = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hv]; norm_num

lemma proj_comp_idemp {P : Matrix n n ℂ} (hP2 : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
  abel

lemma xlogx_sub_xlogy_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log x - x * Real.log y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    rw [Real.log_div hy.ne' hxpos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hxpos.le
    have hdiv : x * (y / x - 1) = y - x := by field_simp [hxpos.ne']
    linarith

lemma qExpR_eq_double_sum {ρ H : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hH : H.IsHermitian) :
    qExpR ρ H = ∑ i, ∑ j,
      ‖inner ℂ (hρ.eigenvectorBasis i) (hH.eigenvectorBasis j)‖ ^ 2 *
        (hρ.eigenvalues i * hH.eigenvalues j) := by
  set u := hρ.eigenvectorBasis
  set v := hH.eigenvectorBasis
  change (qExp ρ H).re = _
  rw [qExp_eq_sum_eigs hρ H, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp : u i = ∑ j, inner ℂ (v j) (u i) • v j := (v.sum_repr' (u i)).symm
  have hHv : toEucCLM H (u i) = ∑ j, ((hH.eigenvalues j : ℂ) * inner ℂ (v j) (u i)) • v j := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, toEucCLM_eigenvector hH j, smul_smul, mul_comm]
  rw [hHv, inner_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  have hprod : inner ℂ (v j) (u i) * inner ℂ (u i) (v j) = ((‖inner ℂ (u i) (v j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, inner_mul_inner_symm]
  rw [show (hρ.eigenvalues i : ℂ) * (((hH.eigenvalues j : ℂ) * inner ℂ (v j) (u i)) * inner ℂ (u i) (v j)) =
    (hρ.eigenvalues i : ℂ) * ((hH.eigenvalues j : ℂ) * (inner ℂ (v j) (u i) * inner ℂ (u i) (v j))) by ring,
    hprod, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

lemma relEntGibbs_nonneg [Nonempty n] {ρ H : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hH : H.IsHermitian) (β : ℝ) :
    0 ≤ relEntGibbs hρ.hermitian hH β := by
  have hZpos : 0 < gibbsZ hH β := gibbsZ_pos hH β
  set u := hρ.hermitian.eigenvectorBasis
  set v := hH.eigenvectorBasis
  set lam := hρ.hermitian.eigenvalues
  let q : n → ℝ := fun j => Real.exp (-β * hH.eigenvalues j) / gibbsZ hH β
  have hq_pos : ∀ j, 0 < q j := fun j => div_pos (Real.exp_pos _) hZpos
  have hq_sum : ∑ j, q j = 1 := by
    dsimp only [q]; rw [← Finset.sum_div]; exact div_self hZpos.ne'
  let T : n → n → ℝ := fun i j => ‖inner ℂ (u i) (v j)‖ ^ 2
  have hT_nn : ∀ i j, 0 ≤ T i j := fun _ _ => sq_nonneg _
  have hT_row : ∀ i, ∑ j, T i j = 1 := fun i => by
    have h := v.sum_sq_norm_inner_right (u i)
    rw [u.orthonormal.1 i, one_pow] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun j _ => by dsimp only [T]; rw [norm_inner_symm]
  have hT_col : ∀ j, ∑ i, T i j = 1 := fun j => by
    have h := u.sum_sq_norm_inner_right (v j)
    rw [v.orthonormal.1 j, one_pow] at h
    exact h
  have hE : qExpR ρ H = ∑ i, ∑ j, T i j * (lam i * hH.eigenvalues j) :=
    qExpR_eq_double_sum hρ.hermitian hH
  have hrel_eq : relEntGibbs hρ.hermitian hH β =
      ∑ i, ∑ j, T i j * (lam i * Real.log (lam i) - lam i * Real.log (q j)) := by
    unfold relEntGibbs negEnt
    have hlogq : ∀ j, Real.log (q j) = -β * hH.eigenvalues j - Real.log (gibbsZ hH β) := fun j => by
      dsimp only [q]; rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    have hterm : ∀ i j, T i j * (lam i * Real.log (lam i) - lam i * Real.log (q j)) =
        T i j * (lam i * Real.log (lam i)) + β * (T i j * (lam i * hH.eigenvalues j)) +
        Real.log (gibbsZ hH β) * (T i j * lam i) := fun i j => by rw [hlogq j]; ring
    have hsum : ∑ i, ∑ j, T i j * (lam i * Real.log (lam i) - lam i * Real.log (q j)) =
        (∑ i, ∑ j, T i j * (lam i * Real.log (lam i))) +
        β * (∑ i, ∑ j, T i j * (lam i * hH.eigenvalues j)) +
        Real.log (gibbsZ hH β) * (∑ i, ∑ j, T i j * lam i) := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, ← hE]
    have h2 : ∑ i, ∑ j, T i j * (lam i * Real.log (lam i)) = ∑ i, lam i * Real.log (lam i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hT_row i, one_mul]
    have h3 : ∑ i, ∑ j, T i j * lam i = 1 := by
      rw [← hρ.sum_eigs_eq_one]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hT_row i, one_mul]
    rw [h2, h3, mul_one]
  rw [hrel_eq]
  calc (0 : ℝ) = (∑ i, lam i) - (∑ j, q j) := by rw [hρ.sum_eigs_eq_one, hq_sum, sub_self]
    _ = (∑ i, ∑ j, T i j * lam i) - (∑ i, ∑ j, T i j * q j) := by
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hT_row i, one_mul]
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hT_col j, one_mul]
    _ = ∑ i, ∑ j, T i j * (lam i - q j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, ∑ j, T i j * (lam i * Real.log (lam i) - lam i * Real.log (q j)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (xlogx_sub_xlogy_ge (hρ.eigs_nonneg i) (hq_pos j)) (hT_nn i j)

lemma gibbs_energy_bound [Nonempty n] {ρ H : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hH : H.IsHermitian) (β : ℝ) :
    (β / 2) * qExpR ρ H ≤
      relEntGibbs hρ.hermitian hH β + Real.log (gibbsZ hH (β / 2)) - Real.log (gibbsZ hH β) := by
  have h0 := relEntGibbs_nonneg hρ hH (β / 2)
  unfold relEntGibbs at h0 ⊢
  linarith

lemma negEnt_unitary_conj {ρ U : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hU : Uᴴ * U = 1) :
    negEnt (show (U * ρ * Uᴴ).IsHermitian from by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hρ.eq, Matrix.mul_assoc]) = negEnt hρ := by
  set h1 : (U * ρ * Uᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.mul_assoc]
  have hchar : (U * ρ * Uᴴ).charpoly = ρ.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have heig : h1.eigenvalues = hρ.eigenvalues :=
    (h1.eigenvalues_eq_eigenvalues_iff hρ).mpr hchar
  unfold negEnt
  rw [heig]

lemma relEntGibbs_unitary_conj {ρ H U : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hH : H.IsHermitian)
    (hU : Uᴴ * U = 1) (β : ℝ) :
    relEntGibbs (show (U * ρ * Uᴴ).IsHermitian from by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hρ.eq, Matrix.mul_assoc]) hH β =
      relEntGibbs hρ hH β + β * (qExpR (U * ρ * Uᴴ) H - qExpR ρ H) := by
  unfold relEntGibbs
  rw [negEnt_unitary_conj hρ hU]
  ring

lemma xlogx_convex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x * Real.log x) :=
  Real.convexOn_mul_log

lemma negEnt_convex [Nonempty n] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ρ : ι → Matrix n n ℂ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) (hρ : ∀ k ∈ s, IsDensity (ρ k)) :
    negEnt (IsDensity.convex_comb s w ρ hw hsum hρ).hermitian ≤
      ∑ k ∈ s, w k * (if hk : k ∈ s then negEnt (hρ k hk).hermitian else 0) := by
  let barρ := ∑ k ∈ s, (w k : ℂ) • ρ k
  have hbar : IsDensity barρ := IsDensity.convex_comb s w ρ hw hsum hρ
  set v := hbar.hermitian.eigenvectorBasis
  set mu := hbar.hermitian.eigenvalues
  have hterm : ∀ j : n,
      mu j * Real.log (mu j) ≤
        ∑ k ∈ s, w k *
          (if hk : k ∈ s then
            ∑ i : n, ‖inner ℂ ((hρ k hk).hermitian.eigenvectorBasis i) (v j)‖ ^ 2 *
              ((hρ k hk).hermitian.eigenvalues i * Real.log ((hρ k hk).hermitian.eigenvalues i))
          else 0) := by
    intro j
    let xk : ι → ℝ := fun k =>
      if hk : k ∈ s then
        ∑ i : n, ‖inner ℂ ((hρ k hk).hermitian.eigenvectorBasis i) (v j)‖ ^ 2 *
          (hρ k hk).hermitian.eigenvalues i
      else 0
    have hmu_eq : mu j = ∑ k ∈ s, w k * xk k := by
      have h1 : (mu j : ℂ) = inner ℂ (v j) (toEucCLM barρ (v j)) := by
        rw [toEucCLM_eigenvector hbar.hermitian j, inner_smul_right,
          inner_self_eq_one_of_unit (v.orthonormal.1 j), mul_one]
      have h2 : toEucCLM barρ (v j) = ∑ k ∈ s, (w k : ℂ) • toEucCLM (ρ k) (v j) := by
        ext a
        change ((∑ k ∈ s, (w k : ℂ) • ρ k) *ᵥ (v j).ofLp) a = _
        rw [Matrix.sum_mulVec, Finset.sum_apply]
        simp [WithLp.ofLp_sum, WithLp.ofLp_smul, toEucCLM_apply, Matrix.smul_mulVec]
      rw [h2, inner_sum] at h1
      have hre := congr_arg Complex.re h1
      simp only [Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [xk, hk, ↓reduceDIte]
      rw [inner_smul_right, Complex.re_ofReal_mul]
      congr 1
      set uk := (hρ k hk).hermitian.eigenvectorBasis
      set lk := (hρ k hk).hermitian.eigenvalues
      have hexp : v j = ∑ i, inner ℂ (uk i) (v j) • uk i := (uk.sum_repr' (v j)).symm
      have hρv : toEucCLM (ρ k) (v j) = ∑ i, ((lk i : ℂ) * inner ℂ (uk i) (v j)) • uk i := by
        conv_lhs => rw [hexp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, toEucCLM_eigenvector (hρ k hk).hermitian i, smul_smul, mul_comm]
      rw [hρv, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]
      have hprod := inner_mul_inner_symm (uk i) (v j)
      rw [show ((lk i : ℂ) * inner ℂ (uk i) (v j)) * inner ℂ (v j) (uk i) =
        (lk i : ℂ) * (inner ℂ (uk i) (v j) * inner ℂ (v j) (uk i)) by ring, hprod,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    have hxk_nn : ∀ k ∈ s, 0 ≤ xk k := fun k hk => by
      simp only [xk, hk, ↓reduceDIte]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ((hρ k hk).eigs_nonneg i)
    have hj1 := xlogx_convex.map_sum_le (t := s) (w := w) (p := xk)
      (fun k hk => hw k hk) hsum (fun k hk => hxk_nn k hk)
    simp only [smul_eq_mul] at hj1
    rw [← hmu_eq] at hj1
    refine hj1.trans (Finset.sum_le_sum fun k hk => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hw k hk)
    simp only [xk, hk, ↓reduceDIte]
    set uk := (hρ k hk).hermitian.eigenvectorBasis
    set lk := (hρ k hk).hermitian.eigenvalues
    have hsum_u : ∑ i : n, ‖inner ℂ (uk i) (v j)‖ ^ 2 = 1 := by
      have h := uk.sum_sq_norm_inner_right (v j)
      rw [v.orthonormal.1 j, one_pow] at h
      exact h
    have hj2 := xlogx_convex.map_sum_le (t := (Finset.univ : Finset n))
      (w := fun i => ‖inner ℂ (uk i) (v j)‖ ^ 2) (p := lk)
      (fun _ _ => sq_nonneg _) hsum_u (fun i _ => (hρ k hk).eigs_nonneg i)
    simpa [smul_eq_mul] using hj2
  unfold negEnt
  calc ∑ j : n, mu j * Real.log (mu j)
      ≤ ∑ j : n, ∑ k ∈ s, w k *
          (if hk : k ∈ s then
            ∑ i : n, ‖inner ℂ ((hρ k hk).hermitian.eigenvectorBasis i) (v j)‖ ^ 2 *
              ((hρ k hk).hermitian.eigenvalues i * Real.log ((hρ k hk).hermitian.eigenvalues i))
          else 0) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ k ∈ s, w k * (if hk : k ∈ s then
          ∑ i : n, (hρ k hk).hermitian.eigenvalues i * Real.log ((hρ k hk).hermitian.eigenvalues i)
        else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [hk, ↓reduceDIte, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        have hcol : ∑ j : n, ‖inner ℂ ((hρ k hk).hermitian.eigenvectorBasis i) (v j)‖ ^ 2 = 1 := by
          have h := v.sum_sq_norm_inner_right ((hρ k hk).hermitian.eigenvectorBasis i)
          rw [(hρ k hk).hermitian.eigenvectorBasis.orthonormal.1 i, one_pow] at h
          refine Eq.trans ?_ h
          exact Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]
        rw [hcol, one_mul]

lemma relEntGibbs_convex [Nonempty n] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ρ : ι → Matrix n n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (β : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) (hρ : ∀ k ∈ s, IsDensity (ρ k)) :
    relEntGibbs (IsDensity.convex_comb s w ρ hw hsum hρ).hermitian hH β ≤
      ∑ k ∈ s, w k * (if hk : k ∈ s then relEntGibbs (hρ k hk).hermitian hH β else 0) := by
  have hne := negEnt_convex s w ρ hw hsum hρ
  have hlin : qExpR (∑ k ∈ s, (w k : ℂ) • ρ k) H = ∑ k ∈ s, w k * qExpR (ρ k) H := by
    unfold qExpR
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  unfold relEntGibbs
  rw [hlin]
  have hrhs : ∑ k ∈ s, w k * (if hk : k ∈ s then negEnt (hρ k hk).hermitian + β * qExpR (ρ k) H + Real.log (gibbsZ hH β) else 0) =
      (∑ k ∈ s, w k * (if hk : k ∈ s then negEnt (hρ k hk).hermitian else 0)) +
      β * (∑ k ∈ s, w k * qExpR (ρ k) H) +
      Real.log (gibbsZ hH β) := by
    have h1 : ∀ k ∈ s, w k * (if hk : k ∈ s then negEnt (hρ k hk).hermitian + β * qExpR (ρ k) H + Real.log (gibbsZ hH β) else 0) =
        (w k * (if hk : k ∈ s then negEnt (hρ k hk).hermitian else 0)) +
        β * (w k * qExpR (ρ k) H) + w k * Real.log (gibbsZ hH β) := fun k hk => by
      simp only [hk, ↓reduceDIte]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  rw [hrhs]; linarith

lemma kraus_unnorm_negEnt_le {ι : Type*} [Fintype ι] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (K : ι → Matrix n n ℂ) (hK : ∑ y, (K y)ᴴ * K y = 1) :
    ∑ y, negEnt (hρ.mul_mul_conjTranspose_same (K y)).isHermitian ≤ negEnt hρ.isHermitian := by
  set u := hρ.isHermitian.eigenvectorBasis
  set lam := hρ.isHermitian.eigenvalues
  have hK_norm : ∀ y, opNorm (K y) ≤ 1 := fun y => by
    have h1 : (1 - (K y)ᴴ * K y).PosSemidef := by
      have hdiff : 1 - (K y)ᴴ * K y = ∑ z ∈ Finset.univ.erase y, (K z)ᴴ * K z := by
        rw [← hK, sub_eq_iff_eq_add', ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      rw [hdiff]
      exact Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_conjTranspose_mul_self (K z)
    have hle := opNorm_posSemidef_le_of_le_one (Matrix.posSemidef_conjTranspose_mul_self (K y)) h1
    refine opNorm_le_of_mulVec zero_le_one fun v => ?_
    have hsq : ‖toEucCLM (K y) v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
      have h2 : ((‖toEucCLM (K y) v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v (toEucCLM ((K y)ᴴ * K y) v) := by
        rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, ← inner_toEucCLM_adjoint,
          Matrix.conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have h3 : ‖toEucCLM (K y) v‖ ^ 2 ≤ ‖inner ℂ v (toEucCLM ((K y)ᴴ * K y) v)‖ := by
        rw [← h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h4 := (norm_inner_le_norm (𝕜 := ℂ) v (toEucCLM ((K y)ᴴ * K y) v)).trans
        (mul_le_mul_of_nonneg_left (norm_mulVec_le_opNorm ((K y)ᴴ * K y) v) (norm_nonneg v))
      nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg (toEucCLM (K y) v), norm_nonneg v]
  have hterm : ∀ y j,
      let hy := (hρ.mul_mul_conjTranspose_same (K y)).isHermitian
      hy.eigenvalues j * Real.log (hy.eigenvalues j) ≤
        ∑ i, ‖inner ℂ (hy.eigenvectorBasis j) (toEucCLM (K y) (u i))‖ ^ 2 *
          (lam i * Real.log (lam i)) := by
    intro y j
    set hy := (hρ.mul_mul_conjTranspose_same (K y)).isHermitian
    set v := hy.eigenvectorBasis j
    set mu := hy.eigenvalues j
    let W : n → ℝ := fun i => ‖inner ℂ v (toEucCLM (K y) (u i))‖ ^ 2
    have hW_nn : ∀ i, 0 ≤ W i := fun _ => sq_nonneg _
    have hmu_eq : mu = ∑ i, W i * lam i := by
      have h1 : (mu : ℂ) = inner ℂ v (toEucCLM (K y * ρ * (K y)ᴴ) v) := by
        rw [toEucCLM_eigenvector hy j, inner_smul_right,
          inner_self_eq_one_of_unit (hy.eigenvectorBasis.orthonormal.1 j), mul_one]
      have h2 : inner ℂ v (toEucCLM (K y * ρ * (K y)ᴴ) v) =
          inner ℂ (toEucCLM (K y)ᴴ v) (toEucCLM ρ (toEucCLM (K y)ᴴ v)) := by
        rw [Matrix.mul_assoc, toEucCLM_mul, ContinuousLinearMap.comp_apply,
          ← inner_toEucCLM_adjoint, toEucCLM_mul, ContinuousLinearMap.comp_apply]
      rw [h2] at h1
      set w := toEucCLM (K y)ᴴ v
      have hexp : w = ∑ i, inner ℂ (u i) w • u i := (u.sum_repr' w).symm
      have hρw : toEucCLM ρ w = ∑ i, ((lam i : ℂ) * inner ℂ (u i) w) • u i := by
        conv_lhs => rw [hexp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, toEucCLM_eigenvector hρ.isHermitian i, smul_smul, mul_comm]
      rw [hρw, inner_sum] at h1
      have hre := congr_arg Complex.re h1
      simp only [Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]
      have hprod : inner ℂ (u i) w * inner ℂ w (u i) = ((‖inner ℂ w (u i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, inner_mul_inner_symm]
      have hinner : inner ℂ w (u i) = inner ℂ v (toEucCLM (K y) (u i)) :=
        inner_toEucCLM_adjoint (K y) v (u i)
      rw [show ((lam i : ℂ) * inner ℂ (u i) w) * inner ℂ w (u i) =
        (lam i : ℂ) * (inner ℂ (u i) w * inner ℂ w (u i)) by ring, hprod, hinner,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    set s := ∑ i, W i
    have hs_le : s ≤ 1 := by
      have h1 : s = ‖toEucCLM (K y)ᴴ v‖ ^ 2 := by
        have h := u.sum_sq_norm_inner_right (toEucCLM (K y)ᴴ v)
        rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [W]
        rw [← inner_toEucCLM_adjoint, norm_inner_symm]
      rw [h1]
      have hmv := norm_mulVec_le_opNorm (K y)ᴴ v
      rw [opNorm_conjTranspose, hy.eigenvectorBasis.orthonormal.1 j, mul_one] at hmv
      have hle1 : ‖toEucCLM (K y)ᴴ v‖ ≤ 1 := hmv.trans (hK_norm y)
      nlinarith [norm_nonneg (toEucCLM (K y)ᴴ v)]
    by_cases hs0 : s = 0
    · have hW0 : ∀ i, W i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hW_nn k).mp hs0 i (Finset.mem_univ i)
      have hmu0 : mu = 0 := by rw [hmu_eq]; simp [hW0]
      change mu * Real.log mu ≤ ∑ i, W i * (lam i * Real.log (lam i))
      rw [hmu0]; simp [hW0]
    · have hs_pos : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hW_nn i) (Ne.symm hs0)
      have hmu_nn : 0 ≤ mu := (hρ.mul_mul_conjTranspose_same (K y)).eigenvalues_nonneg j
      have hsum1 : ∑ i, (W i / s) = 1 := by rw [← Finset.sum_div]; exact div_self hs_pos.ne'
      have hj := xlogx_convex.map_sum_le (t := (Finset.univ : Finset n))
        (w := fun i => W i / s) (p := lam)
        (fun i _ => div_nonneg (hW_nn i) hs_pos.le) hsum1 (fun i _ => hρ.eigenvalues_nonneg i)
      simp only [smul_eq_mul] at hj
      have havg : ∑ i, W i / s * lam i = mu / s := by
        rw [hmu_eq, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [havg] at hj
      have hmul := mul_le_mul_of_nonneg_left hj hs_pos.le
      have hlhs : s * (mu / s * Real.log (mu / s)) = mu * Real.log mu - mu * Real.log s := by
        by_cases hmu0 : mu = 0
        · simp [hmu0]
        · have hmu_pos : 0 < mu := lt_of_le_of_ne hmu_nn (Ne.symm hmu0)
          rw [Real.log_div hmu_pos.ne' hs_pos.ne']
          field_simp [hs_pos.ne']
      have hrhs : s * ∑ i, W i / s * (lam i * Real.log (lam i)) =
          ∑ i, W i * (lam i * Real.log (lam i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by field_simp [hs_pos.ne']
      have hlogs : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le hs_le
      have hmul_logs : mu * Real.log s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmu_nn hlogs
      rw [hlhs, hrhs] at hmul
      linarith
  have hswap : ∑ y : ι, ∑ j : n, ∑ i : n,
      ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
        (toEucCLM (K y) (u i))‖ ^ 2 * (lam i * Real.log (lam i)) =
      ∑ i : n, (∑ y : ι, ∑ j : n,
        ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
          (toEucCLM (K y) (u i))‖ ^ 2) * (lam i * Real.log (lam i)) := by
    have hstep1 : ∀ y : ι, ∑ j : n, ∑ i : n,
        ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
          (toEucCLM (K y) (u i))‖ ^ 2 * (lam i * Real.log (lam i)) =
        ∑ i : n, ∑ j : n,
          ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
            (toEucCLM (K y) (u i))‖ ^ 2 * (lam i * Real.log (lam i)) := fun _ => Finset.sum_comm
    rw [Finset.sum_congr rfl (fun y _ => hstep1 y), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  calc ∑ y, negEnt (hρ.mul_mul_conjTranspose_same (K y)).isHermitian
      ≤ ∑ y, ∑ j, ∑ i, ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
          (toEucCLM (K y) (u i))‖ ^ 2 * (lam i * Real.log (lam i)) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => hterm y j
    _ = ∑ i, (∑ y, ∑ j, ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
          (toEucCLM (K y) (u i))‖ ^ 2) * (lam i * Real.log (lam i)) := hswap
    _ = ∑ i, lam i * Real.log (lam i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsum_y : ∑ y, ∑ j, ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
            (toEucCLM (K y) (u i))‖ ^ 2 = 1 := by
          have h1 : ∀ y, ∑ j, ‖inner ℂ ((hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis j)
              (toEucCLM (K y) (u i))‖ ^ 2 = ‖toEucCLM (K y) (u i)‖ ^ 2 := fun y =>
            (hρ.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvectorBasis.sum_sq_norm_inner_right _
          simp_rw [h1]
          apply Complex.ofReal_injective
          rw [Complex.ofReal_sum, Complex.ofReal_one]
          have h2 : ∀ y, ((‖toEucCLM (K y) (u i)‖ ^ 2 : ℝ) : ℂ) =
              inner ℂ (u i) (toEucCLM ((K y)ᴴ * K y) (u i)) := fun y => by
            rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, ← inner_toEucCLM_adjoint,
              Matrix.conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; push_cast; rfl
          simp_rw [h2, ← inner_sum]
          have hsum_clm : ∑ y, toEucCLM ((K y)ᴴ * K y) (u i) = toEucCLM (∑ y, (K y)ᴴ * K y) (u i) := by
            ext a
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            change (∑ y, (((K y)ᴴ * K y) *ᵥ (u i).ofLp) a) = ((∑ y, (K y)ᴴ * K y) *ᵥ (u i).ofLp) a
            rw [Matrix.sum_mulVec, Finset.sum_apply]
          rw [hsum_clm, hK, toEucCLM_one, ContinuousLinearMap.id_apply,
            inner_self_eq_one_of_unit (u.orthonormal.1 i)]
        rw [hsum_y, one_mul]

lemma negEnt_smul_pos {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    negEnt (hA.smul (ofReal_nonneg_complex hc.le)).isHermitian =
      c * negEnt hA.isHermitian + c * Real.log c * A.trace.re := by
  set h1 := (hA.smul (ofReal_nonneg_complex hc.le)).isHermitian
  have hchar : ((c : ℂ) • A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    have hspec : (c : ℂ) • A = Unitary.conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ))) := by
      conv_lhs => rw [hA.isHermitian.spectral_theorem, ← map_smul]
      congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots_eq : Multiset.map (RCLike.ofReal (K := ℂ) ∘ h1.eigenvalues) Finset.univ.val =
      Multiset.map (RCLike.ofReal (K := ℂ) ∘ fun i => c * hA.isHermitian.eigenvalues i) Finset.univ.val := by
    rw [← h1.roots_charpoly_eq_eigenvalues, hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Function.comp_def]; rfl
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hreal_ms : Multiset.map h1.eigenvalues Finset.univ.val =
      Multiset.map (fun i => c * hA.isHermitian.eigenvalues i) Finset.univ.val := by
    have hre := congr_arg (Multiset.map Complex.re) hroots_eq
    simp only [Multiset.map_map, Function.comp_def] at hre
    have hre1 : (fun x : n => (RCLike.ofReal (K := ℂ) (h1.eigenvalues x)).re) = h1.eigenvalues :=
      funext fun _ => rfl
    have hre2 : (fun x : n => (RCLike.ofReal (K := ℂ) (c * hA.isHermitian.eigenvalues x)).re) =
        fun i => c * hA.isHermitian.eigenvalues i := funext fun _ => rfl
    rw [hre1, hre2] at hre
    exact hre
  have hsum_eq : ∑ i, h1.eigenvalues i * Real.log (h1.eigenvalues i) =
      ∑ i, (c * hA.isHermitian.eigenvalues i) * Real.log (c * hA.isHermitian.eigenvalues i) := by
    have hmap := congr_arg (fun ms => (ms.map (fun x : ℝ => x * Real.log x)).sum) hreal_ms
    simp only [Multiset.map_map, Function.comp_def] at hmap
    exact hmap
  unfold negEnt
  rw [hsum_eq]
  have htr : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  rw [htr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_lt_of_le (hA.eigenvalues_nonneg i) with h0 | hpos
  · rw [← h0]; simp
  · rw [Real.log_mul hc.ne' hpos.ne']; ring

lemma kraus_relEntGibbs_bound [Nonempty n] {ι : Type*} [Fintype ι]
    {ρ H : Matrix n n ℂ} (hρ : IsDensity ρ) (hH : H.IsHermitian) (β : ℝ)
    (K : ι → Matrix n n ℂ) (hK : ∑ y, (K y)ᴴ * K y = 1) :
    let p : ι → ℝ := fun y => (K y * ρ * (K y)ᴴ).trace.re
    let S : Finset ι := Finset.univ.filter fun y => 0 < p y
    (∀ y, 0 ≤ p y) ∧ (∑ y, p y = 1) ∧
    (∀ y ∈ S, IsDensity (((p y)⁻¹ : ℂ) • (K y * ρ * (K y)ᴴ))) ∧
    ∑ y ∈ S, p y * (if hy : y ∈ S then
      relEntGibbs (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
        (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β
      else 0) ≤
      relEntGibbs hρ.hermitian hH β +
      β * ((∑ y, qExpR (K y * ρ * (K y)ᴴ) H) - qExpR ρ H) +
      ∑ y ∈ S, -(p y * Real.log (p y)) := by
  intro p S
  have hp_nn : ∀ y, 0 ≤ p y := fun y => by
    have hpsd := hρ.psd.mul_mul_conjTranspose_same (K y)
    have ht := hpsd.isHermitian.trace_eq_sum_eigenvalues
    dsimp only [p]; rw [ht, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i
  have hp_im : ∀ y, (K y * ρ * (K y)ᴴ).trace.im = 0 := fun y => by
    have hpsd := hρ.psd.mul_mul_conjTranspose_same (K y)
    rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => by simp
  have hp_sum : ∑ y, p y = 1 := by
    have h1 : (∑ y, (K y * ρ * (K y)ᴴ).trace) = 1 := by
      have hc : ∀ y, (K y * ρ * (K y)ᴴ).trace = (ρ * ((K y)ᴴ * K y)).trace := fun y => by
        rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      simp_rw [hc, ← Matrix.trace_sum, ← Matrix.mul_sum, hK, Matrix.mul_one, hρ.tr_one]
    have hre := congr_arg Complex.re h1
    simpa [p, Complex.re_sum] using hre
  have hS_dens : ∀ y ∈ S, IsDensity (((p y)⁻¹ : ℂ) • (K y * ρ * (K y)ᴴ)) := fun y hy => by
    have hpos : 0 < p y := (Finset.mem_filter.mp hy).2
    refine ⟨?_, ?_⟩
    · rw [show ((p y)⁻¹ : ℂ) = (((p y)⁻¹ : ℝ) : ℂ) by simp]
      exact (hρ.psd.mul_mul_conjTranspose_same (K y)).smul (ofReal_nonneg_complex (inv_nonneg.mpr hpos.le))
    · rw [Matrix.trace_smul, smul_eq_mul]
      have htr : (K y * ρ * (K y)ᴴ).trace = (p y : ℂ) :=
        Complex.ext rfl (by simp [hp_im y])
      rw [htr, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  refine ⟨hp_nn, hp_sum, hS_dens, ?_⟩
  have hzero_mat : ∀ y, p y = 0 → K y * ρ * (K y)ᴴ = 0 := fun y hy => by
    have hpsd := hρ.psd.mul_mul_conjTranspose_same (K y)
    have htr0 : (K y * ρ * (K y)ᴴ).trace = 0 := Complex.ext hy (hp_im y)
    exact hpsd.trace_eq_zero_iff.mp htr0
  have hS_sum : ∑ y ∈ S, p y = 1 := by
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hny => ?_
    exact le_antisymm (not_lt.mp fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hp_nn y)
  have hS_E : ∑ y ∈ S, p y * qExpR ((((p y)⁻¹ : ℝ) : ℂ) • (K y * ρ * (K y)ᴴ)) H =
      ∑ y, qExpR (K y * ρ * (K y)ᴴ) H := by
    have hterm : ∀ y ∈ S, p y * qExpR ((((p y)⁻¹ : ℝ) : ℂ) • (K y * ρ * (K y)ᴴ)) H =
        qExpR (K y * ρ * (K y)ᴴ) H := fun y hy => by
      have hpos : 0 < p y := (Finset.mem_filter.mp hy).2
      unfold qExpR
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      field_simp [hpos.ne']
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hny => ?_
    have h0 : p y = 0 := le_antisymm (not_lt.mp fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hp_nn y)
    simp [qExpR, hzero_mat y h0]
  have hS_negEnt : ∑ y ∈ S, p y * (if hy : y ∈ S then
      negEnt (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
        (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian)
      else 0) ≤
      negEnt hρ.hermitian + ∑ y ∈ S, -(p y * Real.log (p y)) := by
    have h1 := kraus_unnorm_negEnt_le hρ.psd K hK
    have hsplit : ∑ y ∈ S, p y * (if hy : y ∈ S then
        negEnt (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
          (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian)
        else 0) =
        (∑ y ∈ S, negEnt (hρ.psd.mul_mul_conjTranspose_same (K y)).isHermitian) +
        ∑ y ∈ S, -(p y * Real.log (p y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [hy, ↓reduceDIte]
      have hpos : 0 < p y := (Finset.mem_filter.mp hy).2
      have hsm := negEnt_smul_pos (hρ.psd.mul_mul_conjTranspose_same (K y)) (inv_pos.mpr hpos)
      rw [hsm, Real.log_inv]
      change p y * ((p y)⁻¹ * negEnt _ + (p y)⁻¹ * -Real.log (p y) * p y) = _
      field_simp [hpos.ne']
    have hzero_ent : ∑ y ∈ S, negEnt (hρ.psd.mul_mul_conjTranspose_same (K y)).isHermitian =
        ∑ y, negEnt (hρ.psd.mul_mul_conjTranspose_same (K y)).isHermitian := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hny => ?_
      have h0 : p y = 0 := le_antisymm (not_lt.mp fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hp_nn y)
      have hz := hzero_mat y h0
      unfold negEnt
      refine Finset.sum_eq_zero fun i _ => ?_
      have he0 : (hρ.psd.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvalues i = 0 :=
        congr_fun ((hρ.psd.mul_mul_conjTranspose_same (K y)).isHermitian.eigenvalues_eq_zero_iff.mpr hz) i
      simp [he0]
    rw [hsplit, hzero_ent]; linarith
  have hlhs : ∑ y ∈ S, p y * (if hy : y ∈ S then
      relEntGibbs (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
        (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β
      else 0) =
      (∑ y ∈ S, p y * (if hy : y ∈ S then
        negEnt (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
          (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian)
        else 0)) +
      β * (∑ y ∈ S, p y * qExpR ((((p y)⁻¹ : ℝ) : ℂ) • (K y * ρ * (K y)ᴴ)) H) +
      Real.log (gibbsZ hH β) := by
    have h1 : ∀ y ∈ S, p y * (if hy : y ∈ S then
        relEntGibbs (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
          (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β
        else 0) =
        (p y * (if hy : y ∈ S then
          negEnt (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
            (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian)
          else 0)) +
        β * (p y * qExpR ((((p y)⁻¹ : ℝ) : ℂ) • (K y * ρ * (K y)ᴴ)) H) +
        p y * Real.log (gibbsZ hH β) := fun y hy => by
      simp only [hy, ↓reduceDIte, relEntGibbs]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hS_sum, one_mul]
  rw [hlhs, hS_E]
  unfold relEntGibbs
  linarith

lemma binary_entropy_le_log_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    -(q * Real.log q) - (1 - q) * Real.log (1 - q) ≤ Real.log 2 := by
  have h := xlogx_convex.2 hq0 (show 0 ≤ 1 - q by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : (1 / 2 : ℝ) * q + (1 / 2) * (1 - q) = 1 / 2 := by ring
  rw [hmid, one_div, Real.log_inv] at h
  linarith

lemma matExp_proj_comp {P : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (s : ℝ) :
    matExp (((-s : ℝ) : ℂ) • (1 - P)) = P + (Real.exp (-s) : ℂ) • (1 - P) := by
  have hQ_herm : (1 - P).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := proj_comp_idemp hP2
  rw [matExp_eq_hermFuncC hQ_herm ((-s : ℝ) : ℂ)]
  have hcongr : hermFuncC hQ_herm (fun x => Complex.exp (((-s : ℝ) : ℂ) * (x : ℂ))) =
      hermFuncC hQ_herm (fun x => ((1 : ℂ) - (x : ℂ)) + (Real.exp (-s) : ℂ) * (x : ℂ)) := by
    refine hermFuncC_congr hQ_herm fun i => ?_
    rcases proj_eigs_zero_or_one hQ_herm hQ2 i with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp [Complex.ofReal_exp]
  rw [hcongr, ← hermFuncC_add, ← hermFuncC_sub, hermFuncC_one, hermFuncC_id, ← hermFuncC_smul,
    hermFuncC_id]
  abel

lemma relEnt_lower_of_proj_supp [Nonempty n] {ρ0 H P : Matrix n n ℂ}
    (hρ0 : IsDensity ρ0) (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPH : P * H = H * P) (hsupp : P * ρ0 = ρ0) {β : ℝ} (hβ : 0 < β)
    (hZP_pos : 0 < (P * gibbsMat hH β).trace.re) :
    -Real.log ((P * gibbsMat hH β).trace.re / gibbsZ hH β) ≤
      relEntGibbs hρ0.hermitian hH β := by
  set ZP := (P * gibbsMat hH β).trace.re
  have hZpos : 0 < gibbsZ hH β := gibbsZ_pos hH β
  have hQ_herm : (1 - P).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  have hcomm_HQ : H * (1 - P) = (1 - P) * H := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPH]
  have hP_comm_G : P * gibbsMat hH β = gibbsMat hH β * P :=
    (gibbsMat_commute_of_commute hH β hPH.symm).symm
  have hQ_ρ0 : qExpR ρ0 (1 - P) = 0 := by
    unfold qExpR
    have hρP : ρ0 * P = ρ0 := by
      have := congr_arg Matrix.conjTranspose hsupp
      rw [Matrix.conjTranspose_mul, hρ0.hermitian.eq, hP.eq] at this
      exact this
    rw [Matrix.mul_sub, Matrix.mul_one, hρP, sub_self, Matrix.trace_zero, Complex.zero_re]
  have hZ_split : ∀ t : ℝ,
      gibbsZ (show (H + (t : ℂ) • (1 - P)).IsHermitian from by
        unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hQ_herm.eq]; simp) β =
        ZP + Real.exp (-β * t) * ((1 - P) * gibbsMat hH β).trace.re := by
    intro t
    set hHt : (H + (t : ℂ) • (1 - P)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hQ_herm.eq]; simp
    have hcomm_exp : ((-β : ℂ) • H) * (((-β * t : ℝ) : ℂ) • (1 - P)) =
        (((-β * t : ℝ) : ℂ) • (1 - P)) * ((-β : ℂ) • H) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, mul_comm, hcomm_HQ]
    have hsplit_smul : (-β : ℂ) • (H + (t : ℂ) • (1 - P)) =
        (-β : ℂ) • H + ((-β * t : ℝ) : ℂ) • (1 - P) := by
      rw [smul_add, smul_smul, show (-β : ℂ) * (t : ℂ) = ((-β * t : ℝ) : ℂ) by push_cast; ring]
    have hQ_comm_G : (1 - P) * gibbsMat hH β = gibbsMat hH β * (1 - P) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_comm_G]
    have hexp_eq : gibbsMat hHt β =
        P * gibbsMat hH β + (Real.exp (-β * t) : ℂ) • ((1 - P) * gibbsMat hH β) := by
      rw [gibbsMat_eq_matExp hHt β, hsplit_smul, matExp_add_of_commute hcomm_exp,
        ← gibbsMat_eq_matExp hH β, show (-β * t : ℝ) = -(β * t) by ring,
        matExp_proj_comp hP hP2 (β * t), Matrix.mul_add, Matrix.mul_smul, ← hP_comm_G,
        ← hQ_comm_G, show -(β * t) = -β * t by ring]
    have htr := congr_arg (fun M : Matrix n n ℂ => M.trace.re) hexp_eq
    rw [gibbsMat_trace, Complex.ofReal_re, Matrix.trace_add, Complex.add_re,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at htr
    exact htr
  have hrel_s : ∀ s : ℝ, 0 ≤ negEnt hρ0.hermitian + β * qExpR ρ0 H +
      Real.log (ZP + Real.exp (-s) * ((1 - P) * gibbsMat hH β).trace.re) := by
    intro s
    let t : ℝ := s / β
    have hHt : (H + (t : ℂ) • (1 - P)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hQ_herm.eq]; simp
    have h0 := relEntGibbs_nonneg hρ0 hHt β
    unfold relEntGibbs at h0
    have hE0 : qExpR ρ0 (H + (t : ℂ) • (1 - P)) = qExpR ρ0 H := by
      unfold qExpR
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
      change qExpR ρ0 H + t * qExpR ρ0 (1 - P) = qExpR ρ0 H
      rw [hQ_ρ0, mul_zero, add_zero]
    rw [hE0, hZ_split t, show -β * t = -s by dsimp [t]; field_simp [hβ.ne']] at h0
    exact h0
  have hlim : Filter.Tendsto (fun s : ℝ => negEnt hρ0.hermitian + β * qExpR ρ0 H +
      Real.log (ZP + Real.exp (-s) * ((1 - P) * gibbsMat hH β).trace.re))
      Filter.atTop (nhds (negEnt hρ0.hermitian + β * qExpR ρ0 H + Real.log ZP)) := by
    refine Filter.Tendsto.const_add _ ?_
    refine (Real.continuousAt_log hZP_pos.ne').tendsto.comp ?_
    have he := (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).mul_const
      ((1 - P) * gibbsMat hH β).trace.re
    simpa using he.const_add ZP
  have hge := ge_of_tendsto hlim (Filter.Eventually.of_forall hrel_s)
  unfold relEntGibbs
  rw [Real.log_div hZP_pos.ne' hZpos.ne']
  linarith

lemma two_event_data_processing [Nonempty n] {χ H P : Matrix n n ℂ}
    (hχ : IsDensity χ) (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPH : P * H = H * P) (β : ℝ) (hβ : 0 < β) :
    let q : ℝ := qExpR χ P
    let p : ℝ := (P * gibbsMat hH β).trace.re / gibbsZ hH β
    0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ p ∧
    (0 < p → q * (-Real.log p) ≤ relEntGibbs hχ.hermitian hH β + Real.log 2) := by
  intro q p
  have hZpos : 0 < gibbsZ hH β := gibbsZ_pos hH β
  have hP_psd : P.PosSemidef := by
    rw [show P = Pᴴ * P by rw [hP.eq, hP2]]; exact Matrix.posSemidef_conjTranspose_mul_self P
  have hQ_herm : (1 - P).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := proj_comp_idemp hP2
  have hQ_psd : (1 - P).PosSemidef := by
    rw [show 1 - P = (1 - P)ᴴ * (1 - P) by rw [hQ_herm.eq, hQ2]]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hq0 : 0 ≤ q := qExpR_nonneg_of_posSemidef hχ.psd hP_psd
  have hq1 : q ≤ 1 := by
    have h1 := qExpR_nonneg_of_posSemidef hχ.psd hQ_psd
    unfold qExpR at h1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hχ.tr_one, Complex.sub_re, Complex.one_re] at h1
    change 0 ≤ 1 - q at h1; linarith
  have hp_nn : 0 ≤ p := by
    dsimp only [p]
    refine div_nonneg ?_ hZpos.le
    rw [show (P * gibbsMat hH β).trace.re = qExpR (gibbsMat hH β) P by
      unfold qExpR; rw [Matrix.trace_mul_comm]]
    exact qExpR_nonneg_of_posSemidef (gibbsMat_posSemidef hH β) hP_psd
  refine ⟨hq0, hq1, hp_nn, fun hp_pos => ?_⟩
  let K : Fin 2 → Matrix n n ℂ := fun i => if i = 0 then P else 1 - P
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hK : ∑ y : Fin 2, (K y)ᴴ * K y = 1 := by
    rw [Fin.sum_univ_two]
    simp only [K, ↓reduceIte, h10, hP.eq, hQ_herm.eq, hP2, hQ2]
    abel
  have hkr := kraus_relEntGibbs_bound hχ hH β K hK
  have htr0 : (K 0 * χ * (K 0)ᴴ).trace.re = q := by
    simp only [K, ↓reduceIte, hP.eq]
    rw [Matrix.trace_mul_cycle, hP2, Matrix.trace_mul_comm]; rfl
  have htr1 : (K 1 * χ * (K 1)ᴴ).trace.re = 1 - q := by
    simp only [K, h10, ↓reduceIte, hQ_herm.eq]
    rw [Matrix.trace_mul_cycle, hQ2, Matrix.trace_mul_comm, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_sub, hχ.tr_one, Complex.sub_re, Complex.one_re]; rfl
  have hE_eq : (∑ y : Fin 2, qExpR (K y * χ * (K y)ᴴ) H) = qExpR χ H := by
    rw [Fin.sum_univ_two]
    simp only [K, ↓reduceIte, h10, hP.eq, hQ_herm.eq]
    have h1 : qExpR (P * χ * P) H = qExpR χ (P * H) := by
      unfold qExpR
      refine congr_arg Complex.re ?_
      calc (P * χ * P * H).trace
          = (P * (χ * P * H)).trace := by simp only [Matrix.mul_assoc]
        _ = ((χ * P * H) * P).trace := Matrix.trace_mul_comm _ _
        _ = (χ * (P * (H * P))).trace := by simp only [Matrix.mul_assoc]
        _ = (χ * (P * (P * H))).trace := by rw [← hPH]
        _ = (χ * (P * P * H)).trace := by simp only [Matrix.mul_assoc]
        _ = (χ * (P * H)).trace := by rw [hP2]
    have h2 : qExpR ((1 - P) * χ * (1 - P)) H = qExpR χ ((1 - P) * H) := by
      have hQH : (1 - P) * H = H * (1 - P) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPH]
      unfold qExpR
      refine congr_arg Complex.re ?_
      calc ((1 - P) * χ * (1 - P) * H).trace
          = ((1 - P) * (χ * (1 - P) * H)).trace := by simp only [Matrix.mul_assoc]
        _ = ((χ * (1 - P) * H) * (1 - P)).trace := Matrix.trace_mul_comm _ _
        _ = (χ * ((1 - P) * (H * (1 - P)))).trace := by simp only [Matrix.mul_assoc]
        _ = (χ * ((1 - P) * ((1 - P) * H))).trace := by rw [← hQH]
        _ = (χ * ((1 - P) * (1 - P) * H)).trace := by simp only [Matrix.mul_assoc]
        _ = (χ * ((1 - P) * H)).trace := by rw [hQ2]
    rw [h1, h2]; unfold qExpR
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.add_mul]; simp
  by_cases hq_zero : q = 0
  · rw [hq_zero, zero_mul]
    linarith [relEntGibbs_nonneg hχ hH β, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    set S := Finset.univ.filter (fun y : Fin 2 => 0 < (K y * χ * (K y)ᴴ).trace.re)
    have h0_mem : (0 : Fin 2) ∈ S := by simp [S, htr0, hq_pos]
    have hSh : ∑ y ∈ S, -((K y * χ * (K y)ᴴ).trace.re * Real.log (K y * χ * (K y)ᴴ).trace.re) ≤ Real.log 2 := by
      have hsub : ∑ y ∈ S, -((K y * χ * (K y)ᴴ).trace.re * Real.log (K y * χ * (K y)ᴴ).trace.re) =
          ∑ y : Fin 2, -((K y * χ * (K y)ᴴ).trace.re * Real.log (K y * χ * (K y)ᴴ).trace.re) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hny => ?_
        have h0 : (K y * χ * (K y)ᴴ).trace.re = 0 :=
          le_antisymm (not_lt.mp fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hkr.1 y)
        simp [h0]
      rw [hsub, Fin.sum_univ_two, htr0, htr1]
      linarith [binary_entropy_le_log_two hq0 hq1]
    set ρ0 := ((((K 0 * χ * (K 0)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (K 0 * χ * (K 0)ᴴ)
    have hρ0_dens : IsDensity ρ0 := by
      have h := hkr.2.2.1 0 h0_mem
      dsimp only [ρ0]; rw [Complex.ofReal_inv]; exact h
    have hterm0_le : q * relEntGibbs hρ0_dens.hermitian hH β ≤ relEntGibbs hχ.hermitian hH β + Real.log 2 := by
      have h2 := hkr.2.2.2
      rw [hE_eq, sub_self, mul_zero, add_zero] at h2
      have hle_lhs : q * relEntGibbs hρ0_dens.hermitian hH β ≤
          ∑ y ∈ S, (K y * χ * (K y)ᴴ).trace.re *
            (if hy : y ∈ S then
              relEntGibbs (((hχ.psd.mul_mul_conjTranspose_same (K y)).smul
                (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β
            else 0) := by
        have h1 := Finset.single_le_sum (s := S) (a := (0 : Fin 2))
          (f := fun y => (K y * χ * (K y)ᴴ).trace.re *
            (if hy : y ∈ S then
              relEntGibbs (((hχ.psd.mul_mul_conjTranspose_same (K y)).smul
                (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β
            else 0))
          (fun y hy => by
            rw [dif_pos hy]
            have hd : IsDensity (((((K y * χ * (K y)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (K y * χ * (K y)ᴴ)) := by
              have h := hkr.2.2.1 y hy; rw [Complex.ofReal_inv]; exact h
            exact mul_nonneg (hkr.1 y) (relEntGibbs_nonneg hd hH β))
          h0_mem
        rw [dif_pos h0_mem] at h1
        exact (congrArg₂ (· * ·) htr0.symm rfl).trans_le h1
      have hsum_eq : (∑ y ∈ S, (K y * χ * (K y)ᴴ).trace.re *
            (if hy : y ∈ S then
              relEntGibbs (((hχ.psd.mul_mul_conjTranspose_same (K y)).smul
                (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β
            else 0)) =
          (∑ y ∈ Finset.univ.filter (fun z : Fin 2 => 0 < (K z * χ * (K z)ᴴ).trace.re),
            (K y * χ * (K y)ᴴ).trace.re *
              (@dite ℝ (y ∈ Finset.univ.filter (fun z : Fin 2 => 0 < (K z * χ * (K z)ᴴ).trace.re))
                (@Finset.decidableMem (Fin 2) (fun a b => Classical.propDecidable (a = b)) y _)
                (fun hy => relEntGibbs (((hχ.psd.mul_mul_conjTranspose_same (K y)).smul
                  (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β)
                (fun _ => 0))) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [dif_pos hy, dif_pos hy]
      have hSh' : ∑ y ∈ Finset.univ.filter (fun z : Fin 2 => 0 < (K z * χ * (K z)ᴴ).trace.re),
          -((K y * χ * (K y)ᴴ).trace.re * Real.log (K y * χ * (K y)ᴴ).trace.re) ≤ Real.log 2 := hSh
      exact (hle_lhs.trans_eq hsum_eq).trans (h2.trans (by linarith))
    have hρ0_supp : P * ρ0 = ρ0 := by
      dsimp only [ρ0, K]
      simp only [↓reduceIte, hP.eq, Matrix.mul_smul, ← Matrix.mul_assoc, hP2]
    have hZP_pos : 0 < (P * gibbsMat hH β).trace.re := (div_pos_iff_of_pos_right hZpos).mp hp_pos
    have hD_lower := relEnt_lower_of_proj_supp hρ0_dens hH hP hP2 hPH hρ0_supp hβ hZP_pos
    change -Real.log p ≤ relEntGibbs hρ0_dens.hermitian hH β at hD_lower
    have hmul := mul_le_mul_of_nonneg_left hD_lower hq0
    linarith

lemma toEucCLM_gibbsMat_eigenvector {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (j : n) :
    toEucCLM (gibbsMat hH β) (hH.eigenvectorBasis j) =
      (Real.exp (-β * hH.eigenvalues j) : ℂ) • hH.eigenvectorBasis j := by
  ext a
  exact congr_fun (hermFuncC_mulVec_eigenvectorBasis hH (fun x => (Real.exp (-β * x) : ℂ)) j) a

lemma sector_gibbs_eig_energy [Nonempty n] {H P τ : Matrix n n ℂ}
    (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPH : P * H = H * P) (β ZP : ℝ) (hZP_pos : 0 < ZP)
    (hτ : τ = ((ZP : ℂ)⁻¹ • (P * gibbsMat hH β))) (hτ_dens : IsDensity τ) (i : n) :
    let v := hτ_dens.hermitian.eigenvectorBasis i
    let lam := hτ_dens.hermitian.eigenvalues i
    lam = 0 ∨ (0 < lam ∧ lam * Real.log lam + β * lam * (inner ℂ v (toEucCLM H v)).re =
      -lam * Real.log ZP) := by
  intro v lam
  rcases eq_or_lt_of_le (hτ_dens.eigs_nonneg i) with h0 | hpos
  · exact Or.inl h0.symm
  · refine Or.inr ⟨hpos, ?_⟩
    have hP_τ : P * τ = τ := by rw [hτ, Matrix.mul_smul, ← Matrix.mul_assoc, hP2]
    have hτ_G : τ * gibbsMat hH (-β) = (ZP : ℂ)⁻¹ • P := by
      rw [hτ, Matrix.smul_mul, Matrix.mul_assoc]
      have hGG : gibbsMat hH β * gibbsMat hH (-β) = 1 := by
        unfold gibbsMat hermFunc
        rw [hermFuncC_mul, ← hermFuncC_one hH]
        exact hermFuncC_congr hH fun j => by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      rw [hGG, Matrix.mul_one]
    have hv_τ : toEucCLM τ v = (lam : ℂ) • v := toEucCLM_eigenvector hτ_dens.hermitian i
    have hv_P : toEucCLM P v = v := by
      have h1 : toEucCLM (P * τ) v = (lam : ℂ) • toEucCLM P v := by
        rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, hv_τ, map_smul]
      rw [hP_τ, hv_τ] at h1
      exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hpos.ne') h1).symm
    have hcomm_τG : τ * gibbsMat hH (-β) = gibbsMat hH (-β) * τ := by
      rw [hτ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      have hGGc : gibbsMat hH β * gibbsMat hH (-β) = gibbsMat hH (-β) * gibbsMat hH β := by
        unfold gibbsMat hermFunc; rw [hermFuncC_mul, hermFuncC_mul]
        exact hermFuncC_congr hH fun j => by ring
      have hPGc : P * gibbsMat hH (-β) = gibbsMat hH (-β) * P :=
        (gibbsMat_commute_of_commute hH (-β) hPH.symm).symm
      rw [hGGc, ← Matrix.mul_assoc, hPGc, Matrix.mul_assoc]
    have hv_G : toEucCLM (gibbsMat hH (-β)) v = ((lam * ZP)⁻¹ : ℂ) • v := by
      have h1 : toEucCLM (τ * gibbsMat hH (-β)) v = (ZP : ℂ)⁻¹ • v := by
        rw [hτ_G, toEucCLM_smul, ContinuousLinearMap.smul_apply, hv_P]
      rw [hcomm_τG, toEucCLM_mul, ContinuousLinearMap.comp_apply, hv_τ, map_smul] at h1
      have hmul := congr_arg ((lam : ℂ)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul, smul_smul] at hmul
      rw [hmul]; congr 1; rw [mul_inv, mul_comm]
    have heigG : ∀ j, toEucCLM (gibbsMat hH (-β)) (hH.eigenvectorBasis j) =
        (Real.exp (β * hH.eigenvalues j) : ℂ) • hH.eigenvectorBasis j := fun j => by
      have h := toEucCLM_gibbsMat_eigenvector hH (-β) j
      rw [neg_neg] at h
      exact h
    have hcoeff : ∀ j, inner ℂ (hH.eigenvectorBasis j) v ≠ 0 →
        Real.exp (β * hH.eigenvalues j) = (lam * ZP)⁻¹ := fun j hj => by
      have h1 : inner ℂ (hH.eigenvectorBasis j) (toEucCLM (gibbsMat hH (-β)) v) =
          inner ℂ (toEucCLM (gibbsMat hH (-β)) (hH.eigenvectorBasis j)) v := by
        rw [← inner_toEucCLM_adjoint, (gibbsMat_isHermitian hH (-β)).eq]
      rw [hv_G, heigG j, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at h1
      have hceq := mul_right_cancel₀ hj h1.symm
      have hreq := congr_arg Complex.re hceq
      rw [Complex.ofReal_re, show ((lam * ZP)⁻¹ : ℂ) = (((lam * ZP)⁻¹ : ℝ) : ℂ) by simp,
        Complex.ofReal_re] at hreq
      exact hreq
    have hexp : v = ∑ j, inner ℂ (hH.eigenvectorBasis j) v • hH.eigenvectorBasis j :=
      (hH.eigenvectorBasis.sum_repr' v).symm
    have hinner_H : (inner ℂ v (toEucCLM H v)).re =
        ∑ j, ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 * hH.eigenvalues j := by
      have h1 : inner ℂ v (toEucCLM H v) =
          ∑ j, inner ℂ v (hH.eigenvectorBasis j) *
            inner ℂ (hH.eigenvectorBasis j) (toEucCLM H v) := by
        nth_rw 1 [hexp]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_conj_symm]
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_toEucCLM_adjoint, hH.eq, toEucCLM_eigenvector hH j,
        inner_smul_left, Complex.conj_ofReal]
      have hprod := inner_mul_inner_symm (hH.eigenvectorBasis j) v
      rw [show inner ℂ v (hH.eigenvectorBasis j) *
          ((hH.eigenvalues j : ℂ) * inner ℂ (hH.eigenvectorBasis j) v) =
        (hH.eigenvalues j : ℂ) * (inner ℂ (hH.eigenvectorBasis j) v *
          inner ℂ v (hH.eigenvectorBasis j)) by ring, hprod, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_comm]
    have hβE : β * (inner ℂ v (toEucCLM H v)).re = -Real.log (lam * ZP) := by
      rw [hinner_H, Finset.mul_sum]
      have hsum_w : ∑ j, ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 = 1 := by
        have h := hH.eigenvectorBasis.sum_sq_norm_inner_right v
        rw [hτ_dens.hermitian.eigenvectorBasis.orthonormal.1 i, one_pow] at h
        exact h
      calc ∑ j, β * (‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 * hH.eigenvalues j)
          = ∑ j, ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 * (-Real.log (lam * ZP)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : inner ℂ (hH.eigenvectorBasis j) v = 0
            · simp [hj]
            · have hlog := congr_arg Real.log (hcoeff j hj)
              rw [Real.log_exp, Real.log_inv] at hlog
              rw [show β * (‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 * hH.eigenvalues j) =
                ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 * (β * hH.eigenvalues j) by ring, hlog]
        _ = -Real.log (lam * ZP) := by rw [← Finset.sum_mul, hsum_w, one_mul]
    rw [show β * lam * (inner ℂ v (toEucCLM H v)).re =
      lam * (β * (inner ℂ v (toEucCLM H v)).re) by ring, hβE,
      Real.log_mul hpos.ne' hZP_pos.ne']
    ring

lemma sector_gibbs_relEnt [Nonempty n] {H P : Matrix n n ℂ}
    (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPH : P * H = H * P) (β : ℝ)
    (hZP_pos : 0 < (P * gibbsMat hH β).trace.re) :
    let ZP := (P * gibbsMat hH β).trace.re
    let τ := ((ZP : ℂ)⁻¹ • (P * gibbsMat hH β))
    IsDensity τ ∧
    (∃ hτ : τ.IsHermitian, relEntGibbs hτ hH β = Real.log (gibbsZ hH β / ZP)) := by
  intro ZP τ
  have hP_comm_G : P * gibbsMat hH β = gibbsMat hH β * P :=
    (gibbsMat_commute_of_commute hH β hPH.symm).symm
  have hPG_herm : (P * gibbsMat hH β).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, (gibbsMat_isHermitian hH β).eq, hP.eq, hP_comm_G]
  have hPG_psd : (P * gibbsMat hH β).PosSemidef := by
    have heq : P * gibbsMat hH β = P * gibbsMat hH β * Pᴴ := by
      rw [hP.eq, Matrix.mul_assoc, ← hP_comm_G, ← Matrix.mul_assoc, hP2]
    rw [heq]
    exact (gibbsMat_posSemidef hH β).mul_mul_conjTranspose_same P
  have hPG_im : (P * gibbsMat hH β).trace.im = 0 := by
    rw [hPG_herm.trace_eq_sum_eigenvalues, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => by simp
  have hτ_psd : τ.PosSemidef := by
    dsimp only [τ]
    rw [show (ZP : ℂ)⁻¹ = ((ZP⁻¹ : ℝ) : ℂ) by simp]
    exact hPG_psd.smul (ofReal_nonneg_complex (inv_nonneg.mpr hZP_pos.le))
  have hτ_tr : τ.trace = 1 := by
    dsimp only [τ]
    rw [Matrix.trace_smul, smul_eq_mul,
      show (P * gibbsMat hH β).trace = (ZP : ℂ) from Complex.ext rfl (by simp [hPG_im]),
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZP_pos.ne')]
  have hτ_dens : IsDensity τ := ⟨hτ_psd, hτ_tr⟩
  refine ⟨hτ_dens, hτ_dens.hermitian, ?_⟩
  have hZpos : 0 < gibbsZ hH β := gibbsZ_pos hH β
  have hE_sum : qExpR τ H = ∑ i, hτ_dens.hermitian.eigenvalues i *
      (inner ℂ (hτ_dens.hermitian.eigenvectorBasis i)
        (toEucCLM H (hτ_dens.hermitian.eigenvectorBasis i))).re := by
    change (qExp τ H).re = _
    rw [qExp_eq_sum_eigs hτ_dens.hermitian H, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  have hτ_log_eq : negEnt hτ_dens.hermitian + β * qExpR τ H = -Real.log ZP := by
    unfold negEnt
    rw [hE_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ i, (hτ_dens.hermitian.eigenvalues i * Real.log (hτ_dens.hermitian.eigenvalues i) +
            β * (hτ_dens.hermitian.eigenvalues i *
              (inner ℂ (hτ_dens.hermitian.eigenvectorBasis i)
                (toEucCLM H (hτ_dens.hermitian.eigenvectorBasis i))).re))
        = ∑ i, -hτ_dens.hermitian.eigenvalues i * Real.log ZP := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases sector_gibbs_eig_energy hH hP hP2 hPH β ZP hZP_pos rfl hτ_dens i with h0 | ⟨_, heq⟩
          · simp [h0]
          · linarith
      _ = -(∑ i, hτ_dens.hermitian.eigenvalues i) * Real.log ZP := by
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      _ = -Real.log ZP := by rw [hτ_dens.sum_eigs_eq_one]; ring
  unfold relEntGibbs
  rw [hτ_log_eq, Real.log_div hZpos.ne' hZP_pos.ne']
  ring

end QuantumEntropy

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
