import Mathlib
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroAux

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

open scoped Matrix BigOperators
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

/-! ### Orthonormal matrices, `logGramDet`, and `orthProj` -/

section SubspaceGeom

variable {n : Type 0} [Fintype n] [DecidableEq n]

/-- Equivalence between `n → ℝ` and `EuclideanSpace ℝ n`. -/
def toEuc (n : Type 0) [Fintype n] : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n :=
  (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm

/-- Canonical column-orthonormal matrix whose column space is `W`. -/
def orthMat (W : Submodule ℝ (n → ℝ)) : Matrix n (Fin (Module.finrank ℝ W)) ℝ :=
  let W' : Submodule ℝ (EuclideanSpace ℝ n) := W.map (toEuc n).toLinearMap
  let eqd : Module.finrank ℝ W' = Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective (toEuc n).toLinearMap (toEuc n).injective W).symm.finrank_eq
  let b := stdOrthonormalBasis ℝ W'
  fun i j => (b (Fin.cast eqd.symm j) : EuclideanSpace ℝ n).ofLp i

lemma orthMat_transpose_mul (W : Submodule ℝ (n → ℝ)) :
    (orthMat W)ᵀ * orthMat W = 1 := by
  let W' : Submodule ℝ (EuclideanSpace ℝ n) := W.map (toEuc n).toLinearMap
  let eqd : Module.finrank ℝ W' = Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective (toEuc n).toLinearMap (toEuc n).injective W).symm.finrank_eq
  let b := stdOrthonormalBasis ℝ W'
  ext j1 j2
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ i : n, (orthMat W)ᵀ j1 i * orthMat W i j2 =
      inner ℝ (b (Fin.cast eqd.symm j1)) (b (Fin.cast eqd.symm j2)) := by
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.transpose_apply, orthMat]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  by_cases h : j1 = j2
  · subst h; simp
  · have h' : Fin.cast eqd.symm j1 ≠ Fin.cast eqd.symm j2 := fun heq =>
      h (Fin.ext (by simpa using congrArg Fin.val heq))
    simp [h, h']

lemma orthMat_injective (W : Submodule ℝ (n → ℝ)) :
    Function.Injective (orthMat W).mulVec := by
  intro x y hxy
  have := congrArg (orthMat W)ᵀ.mulVec hxy
  simpa [Matrix.mulVec_mulVec, orthMat_transpose_mul] using this

lemma orthMat_range (W : Submodule ℝ (n → ℝ)) :
    LinearMap.range (orthMat W).mulVecLin = W := by
  let W' : Submodule ℝ (EuclideanSpace ℝ n) := W.map (toEuc n).toLinearMap
  let eqd : Module.finrank ℝ W' = Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective (toEuc n).toLinearMap (toEuc n).injective W).symm.finrank_eq
  let b := stdOrthonormalBasis ℝ W'
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨c, rfl⟩
    have hmem : ∀ j : Fin (Module.finrank ℝ W), (fun i => orthMat W i j) ∈ W := by
      intro j
      have hj := (b (Fin.cast eqd.symm j)).2
      rw [Submodule.mem_map] at hj
      obtain ⟨u, hu, heq⟩ := hj
      have : u = fun i => orthMat W i j := by
        funext i
        have := congrFun (congrArg WithLp.ofLp heq) i
        exact this
      rwa [← this]
    have hvec : (orthMat W).mulVec c = ∑ j : Fin (Module.finrank ℝ W), c j • (fun i => orthMat W i j) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hvec]
    exact Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (hmem j)
  · intro hv
    have hv' : toEuc n v ∈ W' := ⟨v, hv, rfl⟩
    let w : W' := ⟨toEuc n v, hv'⟩
    refine ⟨fun j => b.repr w (Fin.cast eqd.symm j), ?_⟩
    funext i
    have hsum := congrArg (fun x : W' => (x.1 : EuclideanSpace ℝ n).ofLp i) (b.sum_repr w)
    have hsum2 : (∑ j : Fin (Module.finrank ℝ W'), b.repr w j * (b j : EuclideanSpace ℝ n).ofLp i) = v i := by
      simpa [Submodule.coe_sum, Finset.sum_apply, smul_eq_mul, w, toEuc] using hsum
    rw [← hsum2]
    simp only [Matrix.mulVec, dotProduct, orthMat]
    rw [← Equiv.sum_comp (finCongr eqd.symm)]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- `log det(Bᵀ H B)` for any column-orthonormal basis `B` of `W`. -/
def logGramDet (H : Matrix n n ℝ) (W : Submodule ℝ (n → ℝ)) : ℝ :=
  Real.log ((orthMat W)ᵀ * H * orthMat W).det

lemma logGramDet_one (W : Submodule ℝ (n → ℝ)) : logGramDet 1 W = 0 := by
  simp [logGramDet, orthMat_transpose_mul]

lemma logGramDet_bot (H : Matrix n n ℝ) : logGramDet H ⊥ = 0 := by
  have hd : Module.finrank ℝ (⊥ : Submodule ℝ (n → ℝ)) = 0 := finrank_bot ℝ (n → ℝ)
  unfold logGramDet
  have hdet : ((orthMat (⊥ : Submodule ℝ (n → ℝ)))ᵀ * H * orthMat (⊥ : Submodule ℝ (n → ℝ))).det = 1 := by
    haveI : IsEmpty (Fin (Module.finrank ℝ (⊥ : Submodule ℝ (n → ℝ)))) := by rw [hd]; infer_instance
    exact Matrix.det_isEmpty
  change Real.log ((orthMat (⊥ : Submodule ℝ (n → ℝ)))ᵀ * H * orthMat (⊥ : Submodule ℝ (n → ℝ))).det = 0
  rw [hdet, Real.log_one]

/-- Basis-independence: for ANY injective `B` with range `W`, `log det(Bᵀ H B) - log det(Bᵀ B) = logGramDet H W`. -/
lemma logGramDet_eq_of_range {k : Type 0} [Fintype k] [DecidableEq k]
    {H : Matrix n n ℝ} (hH : H.PosDef) (W : Submodule ℝ (n → ℝ))
    (B : Matrix n k ℝ) (hB_inj : Function.Injective B.mulVec)
    (hB_ran : LinearMap.range B.mulVecLin = W) :
    Real.log (Bᵀ * H * B).det - Real.log (Bᵀ * B).det = logGramDet H W := by
  let Q := orthMat W
  have hQ_ran : LinearMap.range Q.mulVecLin = W := orthMat_range W
  have hQ_inj : Function.Injective Q.mulVec := orthMat_injective W
  -- Express columns of B in terms of Q: T := Qᵀ * B satisfies Q * T = B
  let T : Matrix (Fin (Module.finrank ℝ W)) k ℝ := Qᵀ * B
  have hQT : Q * T = B := by
    ext i j
    have hcol : (fun r => B r j) ∈ LinearMap.range Q.mulVecLin := by
      rw [hQ_ran, ← hB_ran]
      exact ⟨Pi.single j 1, by funext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    obtain ⟨c, hc⟩ := hcol
    change Q.mulVec c = fun r => B r j at hc
    have hc_eq : T.mulVec (Pi.single j 1) = c := by
      have : Qᵀ.mulVec (Q.mulVec c) = c := by
        rw [Matrix.mulVec_mulVec, orthMat_transpose_mul, Matrix.one_mulVec]
      rw [← this, hc]
      simp only [T]
      rw [← Matrix.mulVec_mulVec]
      congr 1; funext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 := congrFun (congrArg Q.mulVec hc_eq) i
    rw [Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1.trans (congrFun hc i)
  have hcard : Fintype.card k = Module.finrank ℝ W := by
    have heq := (LinearEquiv.ofInjective B.mulVecLin hB_inj).finrank_eq
    rw [hB_ran, Module.finrank_pi] at heq
    exact heq
  let e : Fin (Module.finrank ℝ W) ≃ k := (finCongr hcard.symm).trans (Fintype.equivFin k).symm
  -- Reindex T to square matrix T' := T.submatrix id e
  let T' : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ := T.submatrix id e
  have hB_gram : (Bᵀ * H * B).det = (T'.det) ^ 2 * (Qᵀ * H * Q).det := by
    have hsub : (Bᵀ * H * B).submatrix e e = T'ᵀ * (Qᵀ * H * Q) * T' := by
      have hM : Bᵀ * H * B = Tᵀ * (Qᵀ * H * Q) * T := by
        rw [← hQT]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hM]
      ext a b
      simp only [Matrix.submatrix_apply, T', id_eq, Matrix.mul_apply, Matrix.transpose_apply]
    have hdet_e : ((Bᵀ * H * B).submatrix e e).det = (Bᵀ * H * B).det :=
      Matrix.det_submatrix_equiv_self e (Bᵀ * H * B)
    rw [← hdet_e, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hBB : (Bᵀ * B).det = (T'.det) ^ 2 := by
    have hsub : (Bᵀ * B).submatrix e e = T'ᵀ * T' := by
      ext a b
      simp only [Matrix.submatrix_apply, T', id_eq]
      rw [← hQT]
      have : (Q * T)ᵀ * (Q * T) = Tᵀ * T := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q,
            orthMat_transpose_mul, Matrix.one_mul]
      rw [this]
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have hdet_e : ((Bᵀ * B).submatrix e e).det = (Bᵀ * B).det :=
      Matrix.det_submatrix_equiv_self e (Bᵀ * B)
    rw [← hdet_e, hsub, Matrix.det_mul, Matrix.det_transpose, sq]
  have hBB_pos : 0 < (Bᵀ * B).det := by
    have hpd : (Bᵀ * B).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.PosDef.one (n := n) (R := ℝ)).conjTranspose_mul_mul_same hB_inj
    exact hpd.det_pos
  have hQHQ_pos : 0 < (Qᵀ * H * Q).det := by
    have hpd : (Qᵀ * H * Q).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hH.conjTranspose_mul_mul_same hQ_inj
    exact hpd.det_pos
  have hTsq_pos : 0 < (T'.det) ^ 2 := by rwa [← hBB]
  rw [hB_gram, hBB, Real.log_mul hTsq_pos.ne' hQHQ_pos.ne']
  unfold logGramDet
  ring

lemma logGramDet_top {H : Matrix n n ℝ} (hH : H.PosDef) :
    logGramDet H ⊤ = Real.log H.det := by
  have h := logGramDet_eq_of_range hH ⊤ (1 : Matrix n n ℝ)
    (by intro x y hxy; simpa using hxy)
    (by ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.one_mulVec,
          Submodule.mem_top, iff_true]; exact ⟨v, rfl⟩)
  simpa using h.symm

lemma abs_logGramDet_le {H : Matrix n n ℝ} (hH : H.PosDef) (W : Submodule ℝ (n → ℝ))
    {M : ℝ} (hM_pos : 1 ≤ M)
    (hlo : (H - M⁻¹ • (1 : Matrix n n ℝ)).PosSemidef)
    (hhi : (M • (1 : Matrix n n ℝ) - H).PosSemidef) :
    |logGramDet H W| ≤ (Module.finrank ℝ W : ℝ) * Real.log M := by
  let Q := orthMat W
  have hQ_pd : (Qᵀ * H * Q).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same (orthMat_injective W)
  have hM_gt : 0 < M := lt_of_lt_of_le zero_lt_one hM_pos
  have h1 : (M⁻¹ • (1 : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hM_gt)
  have hloQ : (Qᵀ * H * Q - M⁻¹ • (1 : Matrix _ _ ℝ)).PosSemidef := by
    have heq : Qᵀ * H * Q - M⁻¹ • 1 = Qᴴ * (H - M⁻¹ • 1) * Q := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orthMat_transpose_mul]
    rw [heq]
    exact hlo.conjTranspose_mul_mul_same Q
  have hhiQ : (M • (1 : Matrix _ _ ℝ) - Qᵀ * H * Q).PosSemidef := by
    have heq : M • 1 - Qᵀ * H * Q = Qᴴ * (M • 1 - H) * Q := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orthMat_transpose_mul]
    rw [heq]
    exact hhi.conjTranspose_mul_mul_same Q
  have hd_lo := det_le_of_posSemidef_sub h1 hloQ
  have hd_hi := det_le_of_posSemidef_sub hQ_pd hhiQ
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd_lo hd_hi
  rw [abs_le]
  unfold logGramDet
  constructor
  · have hlog := Real.log_le_log (by positivity) hd_lo
    rw [Real.log_pow, Real.log_inv] at hlog
    linarith
  · have hlog := Real.log_le_log hQ_pd.det_pos hd_hi
    rw [Real.log_pow] at hlog
    exact hlog

/-- Orthogonal projection onto `H^{1/2}(W)` in `ℝ^n`. -/
def orthProj {H : Matrix n n ℝ} (hH : H.PosDef) (W : Submodule ℝ (n → ℝ)) : Matrix n n ℝ :=
  let W' : Submodule ℝ (n → ℝ) := W.map (posDefSqrt hH).mulVecLin
  orthMat W' * (orthMat W')ᵀ

lemma orthProj_isHermitian {H : Matrix n n ℝ} (hH : H.PosDef) (W : Submodule ℝ (n → ℝ)) :
    (orthProj hH W).IsHermitian := by
  unfold orthProj Matrix.IsHermitian
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]

lemma orthProj_mul_self {H : Matrix n n ℝ} (hH : H.PosDef) (W : Submodule ℝ (n → ℝ)) :
    orthProj hH W * orthProj hH W = orthProj hH W := by
  unfold orthProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (orthMat _)ᵀ (orthMat _),
      orthMat_transpose_mul, Matrix.one_mul]

lemma orthProj_trace {H : Matrix n n ℝ} (hH : H.PosDef) (W : Submodule ℝ (n → ℝ)) :
    (orthProj hH W).trace = (Module.finrank ℝ W : ℝ) := by
  unfold orthProj
  rw [Matrix.trace_mul_comm, orthMat_transpose_mul, Matrix.trace_one, Fintype.card_fin]
  congr 1
  have hinj : Function.Injective (posDefSqrt hH).mulVecLin := by
    intro x y hxy
    have := congrArg (posDefInvSqrt hH).mulVec hxy
    simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
  exact (Submodule.equivMapOfInjective (posDefSqrt hH).mulVecLin hinj W).finrank_eq.symm

lemma orthProj_eq_of_orthonormal {H : Matrix n n ℝ} (hH : H.PosDef)
    (W : Submodule ℝ (n → ℝ)) {k : Type 0} [Fintype k] [DecidableEq k]
    (B : Matrix n k ℝ) (hB_orth : Bᵀ * B = 1)
    (hB_ran : LinearMap.range B.mulVecLin = W.map (posDefSqrt hH).mulVecLin) :
    orthProj hH W = B * Bᵀ := by
  let W' := W.map (posDefSqrt hH).mulVecLin
  let Q := orthMat W'
  -- Both Q * Qᵀ and B * Bᵀ act as identity on W' and zero on W'⊥ (since symmetric with range W')
  have hQ_ran : LinearMap.range Q.mulVecLin = W' := orthMat_range W'
  have hact : ∀ v : n → ℝ, (Q * Qᵀ).mulVec v = (B * Bᵀ).mulVec v := by
    intro v
    have hdiff_mem : ∀ w ∈ W', (Q * Qᵀ).mulVec w = w ∧ (B * Bᵀ).mulVec w = w := by
      intro w hw
      constructor
      · have hwQ : w ∈ LinearMap.range Q.mulVecLin := hQ_ran.symm ▸ hw
        obtain ⟨c, rfl⟩ := hwQ
        change (Q * Qᵀ).mulVec (Q.mulVec c) = Q.mulVec c
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Q Qᵀ Q, orthMat_transpose_mul, Matrix.mul_one]
      · have hwB : w ∈ LinearMap.range B.mulVecLin := hB_ran.symm ▸ hw
        obtain ⟨c, rfl⟩ := hwB
        change (B * Bᵀ).mulVec (B.mulVec c) = B.mulVec c
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc B Bᵀ B, hB_orth, Matrix.mul_one]
    have hdot : ∀ u : n → ℝ, dotProduct u ((Q * Qᵀ).mulVec v - (B * Bᵀ).mulVec v) = 0 := by
      intro u
      have hvQ : (Q * Qᵀ).mulVec v ∈ W' :=
        (Submodule.ext_iff.mp hQ_ran _).mp ⟨Qᵀ.mulVec v, by change Q.mulVec (Qᵀ.mulVec v) = _; rw [Matrix.mulVec_mulVec]⟩
      have huB : (B * Bᵀ).mulVec u ∈ W' :=
        (Submodule.ext_iff.mp hB_ran _).mp ⟨Bᵀ.mulVec u, by change B.mulVec (Bᵀ.mulVec u) = _; rw [Matrix.mulVec_mulVec]⟩
      have hsym : ∀ (M : Matrix n n ℝ), Mᵀ = M → ∀ x y, dotProduct x (M.mulVec y) = dotProduct (M.mulVec x) y := by
        intro M hM x y
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : M j i = M i j := congrFun (congrFun hM i) j
        rw [hji]; ring
      have heq : dotProduct u ((B * Bᵀ).mulVec v) = dotProduct u ((Q * Qᵀ).mulVec v) := by
        calc dotProduct u ((B * Bᵀ).mulVec v)
            = dotProduct ((B * Bᵀ).mulVec u) v := hsym _ (by simp [Matrix.transpose_mul]) u v
          _ = dotProduct ((Q * Qᵀ).mulVec ((B * Bᵀ).mulVec u)) v := by rw [(hdiff_mem _ huB).1]
          _ = dotProduct ((B * Bᵀ).mulVec u) ((Q * Qᵀ).mulVec v) :=
              (hsym _ (by simp [Matrix.transpose_mul]) _ _).symm
          _ = dotProduct u ((B * Bᵀ).mulVec ((Q * Qᵀ).mulVec v)) :=
              (hsym _ (by simp [Matrix.transpose_mul]) _ _).symm
          _ = dotProduct u ((Q * Qᵀ).mulVec v) := by rw [(hdiff_mem _ hvQ).2]
      rw [dotProduct_sub, heq, sub_self]
    have hself := hdot ((Q * Qᵀ).mulVec v - (B * Bᵀ).mulVec v)
    funext i
    have hsq : ((Q * Qᵀ).mulVec v i - (B * Bᵀ).mulVec v i) ^ 2 = 0 := by
      have hsum : ∑ j : n, ((Q * Qᵀ).mulVec v j - (B * Bᵀ).mulVec v j) ^ 2 = 0 := by
        simpa [dotProduct, sq] using hself
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  ext i j
  have := congrFun (hact (Pi.single j 1)) i
  change (Q * Qᵀ) i j = (B * Bᵀ) i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

set_option maxHeartbeats 4000000 in
lemma hasDerivAt_logGramDet_symExp {H Y : Matrix n n ℝ} (hH : H.PosDef) (hY : Y.IsHermitian)
    (W : Submodule ℝ (n → ℝ)) :
    HasDerivAt (fun t => logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH) W)
      (Y * orthProj hH W).trace 0 := by
  let W' := W.map (posDefSqrt hH).mulVecLin
  let B0 := orthMat W'
  let B := posDefInvSqrt hH * B0
  have hB_inj : Function.Injective B.mulVec := by
    intro x y hxy
    have h1 := congrArg (posDefSqrt hH).mulVec hxy
    simp only [B, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, posDefSqrt_mul_invSqrt,
      Matrix.one_mul] at h1
    exact orthMat_injective W' h1
  have hB_ran : LinearMap.range B.mulVecLin = W := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, B, ← Matrix.mulVec_mulVec]
    constructor
    · rintro ⟨c, rfl⟩
      have hmem : B0.mulVec c ∈ W' :=
        (Submodule.ext_iff.mp (orthMat_range W') _).mp ⟨c, rfl⟩
      obtain ⟨w, hw, heq⟩ := hmem
      have : (posDefInvSqrt hH).mulVec (B0.mulVec c) = w := by
        rw [← heq]; simp [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt]
      rwa [this]
    · intro hv
      have hmem : (posDefSqrt hH).mulVec v ∈ LinearMap.range B0.mulVecLin :=
        (orthMat_range W').symm ▸ ⟨v, hv, rfl⟩
      obtain ⟨c, hc⟩ := hmem
      change B0.mulVec c = (posDefSqrt hH).mulVec v at hc
      refine ⟨c, ?_⟩
      rw [hc]; simp [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt]
  have hfun : ∀ t : ℝ, logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH) W =
      Real.log (B0ᵀ * symExp hY t * B0).det - Real.log (Bᵀ * B).det := by
    intro t
    have hHt : (posDefSqrt hH * symExp hY t * posDefSqrt hH).PosDef := by
      have hinj : Function.Injective (posDefSqrt hH).mulVec := by
        intro x y hxy
        have := congrArg (posDefInvSqrt hH).mulVec hxy
        simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
      have hsh : (posDefSqrt hH)ᴴ = posDefSqrt hH := posDefSqrt_isHermitian hH
      have hpd := (symExp_posDef hY t).conjTranspose_mul_mul_same hinj
      rwa [hsh] at hpd
    rw [← logGramDet_eq_of_range hHt W B hB_inj hB_ran]
    congr 2
    have h1 : Bᵀ * (posDefSqrt hH * symExp hY t * posDefSqrt hH) * B = B0ᵀ * symExp hY t * B0 := by
      have hish : (posDefInvSqrt hH)ᵀ = posDefInvSqrt hH := posDefInvSqrt_isHermitian hH
      simp only [B, Matrix.transpose_mul, hish, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (posDefInvSqrt hH) (posDefSqrt hH), posDefInvSqrt_mul_sqrt, Matrix.one_mul]
      rw [← Matrix.mul_assoc (posDefSqrt hH) (posDefInvSqrt hH), posDefSqrt_mul_invSqrt, Matrix.one_mul]
    rw [h1]
  simp_rw [hfun]
  have hdet0 : (B0ᵀ * symExp hY 0 * B0) = 1 := by
    rw [symExp_zero, Matrix.mul_one, orthMat_transpose_mul]
  have hd_entry : ∀ i j, HasDerivAt (fun t => (B0ᵀ * symExp hY t * B0) i j) ((B0ᵀ * Y * B0) i j) 0 := by
    intro i j
    have hexp : ∀ t, (B0ᵀ * symExp hY t * B0) i j =
        ∑ a : n, ∑ b : n, (B0 a i * B0 b j) * symExp hY t a b := by
      intro t
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hexp]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
        (hasDerivAt_symExp_entry hY a b 0).const_mul (B0 a i * B0 b j)
    convert hsum using 1
    simp_rw [symExp_zero, Matrix.mul_one]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdet_d := hasDerivAt_det_at_one (fun t => B0ᵀ * symExp hY t * B0) (B0ᵀ * Y * B0) hdet0 hd_entry
  have hlog_d := hdet_d.log (by rw [hdet0, Matrix.det_one]; exact one_ne_zero)
  have hsub_d := hlog_d.sub_const (Real.log (Bᵀ * B).det)
  convert hsub_d using 1
  rw [hdet0, Matrix.det_one, div_one, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  unfold orthProj
  rw [Matrix.mul_assoc]

set_option maxHeartbeats 4000000 in
/-- Geodesic convexity of `t ↦ logGramDet (H^{1/2} e^{t Y} H^{1/2}) W`. -/
lemma convexOn_logGramDet_symExp {H Y : Matrix n n ℝ} (hH : H.PosDef) (hY : Y.IsHermitian)
    (W : Submodule ℝ (n → ℝ)) :
    ConvexOn ℝ Set.univ (fun t => logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH) W) := by
  let W' := W.map (posDefSqrt hH).mulVecLin
  let B0 := orthMat W'
  let B := posDefInvSqrt hH * B0
  have hB_inj : Function.Injective B.mulVec := by
    intro x y hxy
    have h1 := congrArg (posDefSqrt hH).mulVec hxy
    simp only [B, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, posDefSqrt_mul_invSqrt,
      Matrix.one_mul] at h1
    exact orthMat_injective W' h1
  have hB_ran : LinearMap.range B.mulVecLin = W := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, B, ← Matrix.mulVec_mulVec]
    constructor
    · rintro ⟨c, rfl⟩
      have hmem : B0.mulVec c ∈ W' :=
        (Submodule.ext_iff.mp (orthMat_range W') _).mp ⟨c, rfl⟩
      obtain ⟨w, hw, heq⟩ := hmem
      have : (posDefInvSqrt hH).mulVec (B0.mulVec c) = w := by
        rw [← heq]; simp [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt]
      rwa [this]
    · intro hv
      have hmem : (posDefSqrt hH).mulVec v ∈ LinearMap.range B0.mulVecLin :=
        (orthMat_range W').symm ▸ ⟨v, hv, rfl⟩
      obtain ⟨c, hc⟩ := hmem
      change B0.mulVec c = (posDefSqrt hH).mulVec v at hc
      refine ⟨c, ?_⟩
      rw [hc]; simp [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt]
  have hfun : (fun t => logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH) W) =
      fun t => Real.log (B0ᵀ * symExp hY t * B0).det + (-Real.log (Bᵀ * B).det) := by
    funext t
    have hHt : (posDefSqrt hH * symExp hY t * posDefSqrt hH).PosDef := by
      have hinj : Function.Injective (posDefSqrt hH).mulVec := by
        intro x y hxy
        have := congrArg (posDefInvSqrt hH).mulVec hxy
        simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
      have hsh : (posDefSqrt hH)ᴴ = posDefSqrt hH := posDefSqrt_isHermitian hH
      have hpd := (symExp_posDef hY t).conjTranspose_mul_mul_same hinj
      rwa [hsh] at hpd
    rw [← logGramDet_eq_of_range hHt W B hB_inj hB_ran, sub_eq_add_neg]
    congr 2
    have hish : (posDefInvSqrt hH)ᵀ = posDefInvSqrt hH := posDefInvSqrt_isHermitian hH
    simp only [B, Matrix.transpose_mul, hish, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (posDefInvSqrt hH) (posDefSqrt hH), posDefInvSqrt_mul_sqrt, Matrix.one_mul]
    rw [← Matrix.mul_assoc (posDefSqrt hH) (posDefInvSqrt hH), posDefSqrt_mul_invSqrt, Matrix.one_mul]
  rw [hfun]
  exact (convexOn_log_det_symExp hY B0 (orthMat_injective W')).add (convexOn_const _ convex_univ)

/-- Lower eigenspace of Hermitian `Y`: span of eigenvectors with eigenvalue `≤ c`. -/
def lowerEigenspace {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (c : ℝ) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ {v : n → ℝ | ∃ i : n, hY.eigenvalues i ≤ c ∧ v = fun r => hY.eigenvectorUnitary.1 r i}

/-- Sorting equivalence for eigenvalues of a real Hermitian matrix over any `Fintype n`. -/
def eigSort {Y : Matrix n n ℝ} (hY : Y.IsHermitian) : Fin (Fintype.card n) ≃ n :=
  (Tuple.sort (hY.eigenvalues ∘ (Fintype.equivFin n).symm)).trans (Fintype.equivFin n).symm

lemma monotone_eigSort {Y : Matrix n n ℝ} (hY : Y.IsHermitian) :
    Monotone (fun a : Fin (Fintype.card n) => hY.eigenvalues (eigSort hY a)) :=
  Tuple.monotone_sort (hY.eigenvalues ∘ (Fintype.equivFin n).symm)

private lemma tendsto_finset_sum_real {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (l : α → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun t => ∑ a ∈ s, f a t) Filter.atTop (nhds (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_prod_real {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (l : α → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun t => ∏ a ∈ s, f a t) Filter.atTop (nhds (∏ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_det_of_entrywise {k : Type*} [Fintype k] [DecidableEq k]
    (M : ℝ → Matrix k k ℝ) (L : Matrix k k ℝ)
    (h : ∀ i j, Filter.Tendsto (fun t => M t i j) Filter.atTop (nhds (L i j))) :
    Filter.Tendsto (fun t => (M t).det) Filter.atTop (nhds L.det) := by
  have hdet : ∀ A : Matrix k k ℝ,
      A.det = ∑ τ : Equiv.Perm k, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : k, A (τ i) i := by
    intro A
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hdet]
  exact tendsto_finset_sum_real Finset.univ _ _ fun τ _ =>
    (tendsto_finset_prod_real Finset.univ _ _ fun i _ => h (τ i) i).const_mul _

/-- Recession slope of `t ↦ log det(Bᵀ e^{t Y} B) / t` as `t → +∞` via diagonal rescaling. -/
lemma tendsto_logGramDet_div {H Y : Matrix n n ℝ} (hH : H.PosDef) (hY : Y.IsHermitian)
    (W : Submodule ℝ (n → ℝ)) :
    let U := hY.eigenvectorUnitary
    let σ := eigSort hY
    let ev := fun a : Fin (Fintype.card n) => hY.eigenvalues (σ a)
    let W' := W.map (posDefSqrt hH).mulVecLin
    let E : Fin (Fintype.card n) → Submodule ℝ (n → ℝ) := fun a => lowerEigenspace hY (ev a)
    Filter.Tendsto
      (fun t => logGramDet (posDefSqrt hH * symExp hY t * posDefSqrt hH) W / t)
      Filter.atTop
      (nhds (if hne : 0 < Fintype.card n then
        ev ⟨Fintype.card n - 1, Nat.sub_lt hne zero_lt_one⟩ * (Module.finrank ℝ W : ℝ) -
          ∑ a : Fin (Fintype.card n - 1),
            (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
              (Module.finrank ℝ ((W' ⊓ E ⟨a.1, by omega⟩ : Submodule ℝ (n → ℝ))) : ℝ)
        else 0)) := by
  intro U σ ev W' E
  by_cases hne : 0 < Fintype.card n
  · rw [dif_pos hne]
    -- Work in the eigenbasis: replace W' by W0 := W'.map Uᵀ.mulVecLin so Y becomes diagonal(ev)
    -- σ : Fin (Fintype.card n) ≃ n directly!
    let Q : Matrix n (Fin (Fintype.card n)) ℝ := fun r a => U.1 r (σ a)
    have hQTQ : Qᵀ * Q = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have := congrFun (congrFun (unitary_transpose_mul U) (σ a)) (σ b)
      simp only [Matrix.transpose_apply]
      simp only [Q]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, σ.injective.eq_iff] using this
    have hQQT : Q * Qᵀ = 1 := by
      ext r s
      rw [Matrix.mul_apply, Matrix.one_apply]
      have := congrFun (congrFun (unitary_mul_transpose U) r) s
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this]
      simp only [Matrix.transpose_apply, Q]
      exact Equiv.sum_comp σ (fun i => U.1 r i * U.1 s i)
    -- Construct a basis of W' adapted to the filtration E_0 ≤ E_1 ≤ ... ≤ E_{N-1} = ⊤
    -- Specifically, pick indices and vectors via strong induction on a
    let N := Fintype.card n
    have hev_mono : Monotone ev := monotone_eigSort hY
    have hE_eq : ∀ a : Fin N, E a =
        Submodule.span ℝ {v : n → ℝ | ∃ b : Fin N, ev b ≤ ev a ∧ v = fun r => Q r b} := by
      intro a
      unfold E lowerEigenspace
      congr 1; ext v
      simp only [Set.mem_setOf_eq, Q, ev]
      exact ⟨fun ⟨i, hi, hv⟩ => ⟨σ.symm i, by rw [Equiv.apply_symm_apply]; exact hi,
               by simp only [Equiv.apply_symm_apply]; exact hv⟩,
             fun ⟨b, hb, hv⟩ => ⟨σ b, hb, hv⟩⟩
    have hE_top : E ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ = ⊤ := by
      rw [hE_eq, eq_top_iff]
      intro v _
      have hv : v = ∑ b : Fin N, (Qᵀ.mulVec v b) • (fun r => Q r b) := by
        funext r
        have h1 : (Q * Qᵀ).mulVec v r = v r := by
          have := congrFun (congrArg (fun M : Matrix n n ℝ => M.mulVec v) hQQT) r
          rwa [Matrix.one_mulVec] at this
        rw [← h1, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hv]
      refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨b, hev_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt b.2)), rfl⟩
    -- Define subspaces F_a := W' ⊓ E_a (monotone chain ending at W')
    let F : Fin N → Submodule ℝ (n → ℝ) := fun a => W' ⊓ E a
    have hF_mono : Monotone F := fun a b hab =>
      inf_le_inf_left W' (by
        rw [hE_eq a, hE_eq b]
        exact Submodule.span_mono fun v ⟨c, hc, hv⟩ => ⟨c, hc.trans (hev_mono hab), hv⟩)
    have hF_top : F ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ = W' := by
      simp [F, hE_top]
    -- Choose complementary bases step by step: for each a, pick basis of a complement of F_{a-1} in F_a
    let prevF : Fin N → Submodule ℝ (n → ℝ) := fun a =>
      if h0 : a.1 = 0 then ⊥ else F ⟨a.1 - 1, by omega⟩
    have hprev_le : ∀ a : Fin N, prevF a ≤ F a := fun a => by
      dsimp [prevF]; split_ifs with h0
      · exact bot_le
      · exact hF_mono (Fin.le_def.mpr (Nat.sub_le a.1 1))
    -- For each a, pick a complement C_a of (prevF a).comap (F a).subtype in (F a), lifted to n → ℝ
    have hex_comp : ∀ a : Fin N, ∃ C : Submodule ℝ (n → ℝ),
        C ≤ F a ∧ Disjoint (prevF a) C ∧ prevF a ⊔ C = F a := by
      intro a
      let P : Submodule ℝ (F a) := (prevF a).comap (F a).subtype
      obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl P
      refine ⟨C0.map (F a).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hx1 hx2
        obtain ⟨⟨y, hy⟩, hyC, rfl⟩ := hx2
        have hyP : (⟨y, hy⟩ : F a) ∈ P := hx1
        have hbot := hC0.disjoint.le_bot ⟨hyP, hyC⟩
        simpa using congrArg Subtype.val hbot
      · apply le_antisymm (sup_le (hprev_le a) (Submodule.map_subtype_le _ _))
        intro x hx
        have hmem : (⟨x, hx⟩ : F a) ∈ P ⊔ C0 := by rw [hC0.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hmem
        obtain ⟨p, hp, c, hc, hpc⟩ := hmem
        rw [Submodule.mem_sup]
        exact ⟨p.1, hp, c.1, ⟨c, hc, rfl⟩, congrArg Subtype.val hpc⟩
    choose C hC_le hC_disj hC_sup using hex_comp
    -- Put together a basis indexed by Σ a : Fin N, Fin (finrank (C a))
    let idx := Σ a : Fin N, Fin (Module.finrank ℝ (C a))
    let vec : idx → (n → ℝ) := fun p => (Module.finBasis ℝ (C p.1) p.2).1
    -- Show ∑ a, finrank (C a) = finrank W' and vec is a basis of W'
    have hdim_step : ∀ a : Fin N, Module.finrank ℝ (C a) + Module.finrank ℝ (prevF a) = Module.finrank ℝ (F a) := by
      intro a
      have h := Submodule.finrank_sup_add_finrank_inf_eq (prevF a) (C a)
      rw [hC_sup a, hC_disj a |>.eq_bot, finrank_bot, add_zero] at h
      omega
    have hF_span : ∀ m : ℕ, (hm : m < N) →
        Submodule.span ℝ {v : n → ℝ | ∃ p : idx, p.1.1 ≤ m ∧ vec p = v} = F ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hp0 : prevF ⟨0, hm⟩ = ⊥ := by simp [prevF]
        have hC0 : C ⟨0, hm⟩ = F ⟨0, hm⟩ := by
          have := hC_sup ⟨0, hm⟩; rwa [hp0, bot_sup_eq] at this
        rw [← hC0]
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨⟨a, j⟩, ha, rfl⟩
          have ha0 : a = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha)
          subst ha0
          exact (Module.finBasis ℝ (C ⟨0, hm⟩) j).2
        · intro x hx
          have hrep := congrArg Subtype.val ((Module.finBasis ℝ (C ⟨0, hm⟩)).sum_repr ⟨x, hx⟩)
          rw [Submodule.coe_sum] at hrep
          dsimp only at hrep
          rw [← hrep]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨⟨⟨0, hm⟩, j⟩, le_rfl, rfl⟩
      | succ m ih =>
        intro hm
        have hm' : m < N := Nat.lt_of_succ_lt hm
        have hp : prevF ⟨m + 1, hm⟩ = F ⟨m, hm'⟩ := by simp [prevF]
        rw [← hC_sup ⟨m + 1, hm⟩, hp, ← ih hm']
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨⟨a, j⟩, ha, rfl⟩
          by_cases hlt : a.1 ≤ m
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨a, j⟩, hlt, rfl⟩)
          · have haeq : a = ⟨m + 1, hm⟩ := Fin.ext (Nat.le_antisymm ha (Nat.lt_of_not_ge hlt))
            subst haeq
            exact Submodule.mem_sup_right (Module.finBasis ℝ (C ⟨m + 1, hm⟩) j).2
        · refine sup_le (Submodule.span_mono fun _ ⟨p, hp, h⟩ => ⟨p, Nat.le_succ_of_le hp, h⟩) ?_
          intro x hx
          have hrep := congrArg Subtype.val ((Module.finBasis ℝ (C ⟨m + 1, hm⟩)).sum_repr ⟨x, hx⟩)
          rw [Submodule.coe_sum] at hrep
          dsimp only at hrep
          rw [← hrep]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨⟨⟨m + 1, hm⟩, j⟩, le_rfl, rfl⟩
    -- Prove vec is linearly independent
    have hvec_li : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- Prove by downward induction on a.1 from N-1 down to 0
      have hdown : ∀ k : ℕ, ∀ p : idx, N - k ≤ p.1.1 → c p = 0 := by
        intro k
        induction k with
        | zero =>
          intro p hp; omega
        | succ k ih =>
          intro p hp
          by_cases hgt : N - k ≤ p.1.1
          · exact ih p hgt
          · have ha_eq : p.1.1 = N - (k + 1) := by omega
            let a0 : Fin N := ⟨N - (k + 1), by omega⟩
            have hsum_top : (∑ j : Fin (Module.finrank ℝ (C a0)), c ⟨a0, j⟩ • vec ⟨a0, j⟩) +
                (∑ q ∈ Finset.univ.filter (fun q : idx => q.1.1 < a0.1), c q • vec q) = 0 := by
              rw [← hc]
              have hpart : (∑ q : idx, c q • vec q) =
                  (∑ q ∈ Finset.univ.filter (fun q : idx => q.1.1 = a0.1), c q • vec q) +
                  (∑ q ∈ Finset.univ.filter (fun q : idx => q.1.1 < a0.1), c q • vec q) := by
                have hgt0 : ∀ q : idx, a0.1 < q.1.1 → c q • vec q = 0 := fun q hq => by
                  rw [ih q (by dsimp [a0] at hq; omega), zero_smul]
                rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hq
                exact hgt0 q (by omega)
              rw [hpart]
              congr 1
              refine Finset.sum_bij (fun j _ => (⟨a0, j⟩ : idx))
                (fun j _ => by simp)
                (fun j1 _ j2 _ h => by cases h; rfl)
                (fun q hq => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  have : q.1 = a0 := Fin.ext hq
                  cases q with | mk qa qj =>
                  dsimp at this; subst this
                  exact ⟨qj, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            have hmemC : (∑ j : Fin (Module.finrank ℝ (C a0)), c ⟨a0, j⟩ • vec ⟨a0, j⟩) ∈ C a0 :=
              Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Module.finBasis ℝ (C a0) j).2
            have hmemPrev : (∑ q ∈ Finset.univ.filter (fun q : idx => q.1.1 < a0.1), c q • vec q) ∈ prevF a0 := by
              by_cases ha0 : a0.1 = 0
              · have hemp : Finset.univ.filter (fun q : idx => q.1.1 < a0.1) = ∅ :=
                  Finset.filter_eq_empty_iff.mpr fun q _ => by omega
                rw [hemp, Finset.sum_empty]; exact Submodule.zero_mem _
              · have hp_eq : prevF a0 = F ⟨a0.1 - 1, by omega⟩ := by simp [prevF, ha0]
                rw [hp_eq, ← hF_span (a0.1 - 1) (by omega)]
                refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                exact ⟨q, by omega, rfl⟩
            have hzeroC : (∑ j : Fin (Module.finrank ℝ (C a0)), c ⟨a0, j⟩ • vec ⟨a0, j⟩) = 0 := by
              have heq_neg : (∑ j : Fin (Module.finrank ℝ (C a0)), c ⟨a0, j⟩ • vec ⟨a0, j⟩) =
                  -(∑ q ∈ Finset.univ.filter (fun q : idx => q.1.1 < a0.1), c q • vec q) :=
                eq_neg_of_add_eq_zero_left hsum_top
              have hmemBoth : (∑ j : Fin (Module.finrank ℝ (C a0)), c ⟨a0, j⟩ • vec ⟨a0, j⟩) ∈ prevF a0 ⊓ C a0 :=
                ⟨heq_neg ▸ Submodule.neg_mem _ hmemPrev, hmemC⟩
              rw [(hC_disj a0).eq_bot] at hmemBoth
              exact hmemBoth
            have hlinC : (∑ j : Fin (Module.finrank ℝ (C a0)), c ⟨a0, j⟩ • Module.finBasis ℝ (C a0) j) = 0 := by
              apply Subtype.ext
              simpa [Submodule.coe_sum, vec] using hzeroC
            have hzero_all := Fintype.linearIndependent_iff.mp (Module.finBasis ℝ (C a0)).linearIndependent
              (fun j => c ⟨a0, j⟩) hlinC
            have hzero_p : ∀ q : idx, q.1 = a0 → c q = 0 := by
              rintro ⟨qa, qj⟩ hq; dsimp at hq; subst hq; exact hzero_all qj
            exact hzero_p p (Fin.ext ha_eq)
      intro p
      exact hdown N p (by omega)
    -- Build matrix B0 : Matrix n idx ℝ with columns vec p
    let B0 : Matrix n idx ℝ := fun r p => vec p r
    have hB0_inj : Function.Injective B0.mulVec := by
      intro x y hxy
      have h0 : B0.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hlin : ∑ p : idx, (x p - y p) • vec p = 0 := by
        funext r
        have := congrFun h0 r
        simpa [Matrix.mulVec, dotProduct, B0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this
      funext p
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hvec_li (fun p => x p - y p) hlin p)
    have hB0_ran : LinearMap.range B0.mulVecLin = W' := by
      rw [← hF_top, ← hF_span (N - 1) (Nat.sub_lt hne zero_lt_one)]
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      have hset : {v : n → ℝ | ∃ p : idx, p.1.1 ≤ N - 1 ∧ vec p = v} = Set.range vec := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_range]
        exact ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, by have := p.1.2; omega, hp⟩⟩
      rw [hset, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext r; simp only [Matrix.mulVec, dotProduct, B0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext r; simp only [Matrix.mulVec, dotProduct, B0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    -- Express logGramDet via B := H^{-1/2} * B0
    let B := posDefInvSqrt hH * B0
    have hB_inj : Function.Injective B.mulVec := by
      intro x y hxy
      have h1 := congrArg (posDefSqrt hH).mulVec hxy
      simp only [B, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, posDefSqrt_mul_invSqrt, Matrix.one_mul] at h1
      exact hB0_inj h1
    have hB_ran : LinearMap.range B.mulVecLin = W := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, B, ← Matrix.mulVec_mulVec]
      constructor
      · rintro ⟨c, rfl⟩
        have hmem : B0.mulVec c ∈ W' := by rw [← hB0_ran]; exact ⟨c, rfl⟩
        obtain ⟨w, hw, heq⟩ := hmem
        have : (posDefInvSqrt hH).mulVec (B0.mulVec c) = w := by
          rw [← heq]; simp [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt]
        rwa [this]
      · intro hv
        have hmem : (posDefSqrt hH).mulVec v ∈ W' := ⟨v, hv, rfl⟩
        rw [← hB0_ran] at hmem
        obtain ⟨c, hc⟩ := hmem
        change B0.mulVec c = (posDefSqrt hH).mulVec v at hc
        refine ⟨c, ?_⟩
        rw [hc]; simp [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt]
    -- Key scaling: C(t) := Qᵀ * symExp hY (t/2) * B0 * diag(e^{-t * ev p.1 / 2})
    -- Since Qᵀ * symExp hY (t/2) * Q = diag(e^{t * ev b / 2}),
    -- C(t) b p = e^{t * (ev b - ev p.1) / 2} * (Qᵀ * B0) b p
    -- Since vec p ∈ E p.1, (Qᵀ * B0) b p = 0 whenever ev b > ev p.1!
    let A0 : Matrix (Fin N) idx ℝ := Qᵀ * B0
    have hA0_zero : ∀ (b : Fin N) (p : idx), ev p.1 < ev b → A0 b p = 0 := by
      intro b p hlt
      have hpE : vec p ∈ E p.1 := (hC_le p.1 (Module.finBasis ℝ (C p.1) p.2).2).2
      rw [hE_eq p.1] at hpE
      have hcol : A0 b p = dotProduct (fun r => Q r b) (vec p) := by
        change (Qᵀ * B0) b p = dotProduct (fun r => Q r b) (vec p)
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, dotProduct, B0]
      rw [hcol]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [dotProduct_add, hx, hy])
        (fun c x _ hx => by simp [dotProduct_smul, hx]) hpE
      rintro _ ⟨b', hb', rfl⟩
      have hne_b : b ≠ b' := fun heq => by subst heq; exact lt_irrefl _ (lt_of_lt_of_le hlt hb')
      have := congrFun (congrFun hQTQ b) b'
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne_b, dotProduct] using this
    -- Limit matrix Ainf: keep only entries with ev b = ev p.1
    let Ainf : Matrix (Fin N) idx ℝ := fun b p => if ev b = ev p.1 then A0 b p else 0
    -- Prove Ainf has injective mulVec!
    have hAinf_inj : Function.Injective Ainf.mulVec := by
      intro x y hxy
      suffices h0 : ∀ c : idx → ℝ, Ainf.mulVec c = 0 → c = 0 by
        funext p; exact sub_eq_zero.mp (congrFun (h0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])) p)
      intro c hc
      -- Prove by downward induction on distinct eigenvalue levels (or index a.1 from N-1 down to 0)
      -- Even simpler: show for each a, ∑_{p : ev p.1 = ev a} c p • vec p ∈ span {vec q | ev q.1 < ev a}
      have hzero_val : ∀ v_val : ℝ, ∀ p : idx, ev p.1 = v_val → c p = 0 := by
        -- Induct on number of elements in Finset.univ with ev b ≤ v_val (or downward on k)
        intro v_val
        -- Show ∑_{p : ev p.1 = v_val} c p • vec p ∈ E_strict where E_strict = span {Q_b | ev b < v_val}
        let sV := Finset.univ.filter (fun p : idx => ev p.1 = v_val)
        let w : n → ℝ := ∑ p ∈ sV, c p • vec p
        -- Check Qᵀ * w at every b with ev b ≥ v_val is 0!
        have hQw : ∀ b : Fin N, v_val ≤ ev b → dotProduct (fun r => Q r b) w = 0 := by
          intro b hb
          have h1 : dotProduct (fun r => Q r b) w = ∑ p ∈ sV, c p * A0 b p := by
            simp only [w, dotProduct_sum, dotProduct_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun p _ => rfl
          rw [h1]
          rcases eq_or_lt_of_le hb with heq | hlt
          · have hcb := congrFun hc b
            simp only [Matrix.mulVec, dotProduct, Ainf, Pi.zero_apply] at hcb
            rw [← hcb]
            have hsum_eq : ∑ p ∈ sV, c p * A0 b p = ∑ p : idx, (if ev b = ev p.1 then A0 b p else 0) * c p := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : ev p.1 = v_val
              · simp [hp, heq, mul_comm]
              · have hne' : ev b ≠ ev p.1 := by rw [← heq]; exact Ne.symm hp
                simp [hp, hne']
            exact hsum_eq
          · refine Finset.sum_eq_zero fun p hp => ?_
            have hpv : ev p.1 = v_val := (Finset.mem_filter.mp hp).2
            rw [hA0_zero b p (by rw [hpv]; exact hlt), mul_zero]
        -- Therefore w ∈ span {Q b | ev b < v_val}!
        -- If sV is empty, trivial; else pick largest index aMax with ev aMax = v_val
        intro p0 hp0
        -- Let aMin be the smallest index with ev aMin = v_val
        by_cases hprev_ex : ∃ a : Fin N, ev a < v_val
        · -- Let aPrev be the largest index with ev aPrev < v_val
          let sLow := Finset.univ.filter (fun a : Fin N => ev a < v_val)
          have hsLow : sLow.Nonempty := by
            obtain ⟨a, ha⟩ := hprev_ex
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
          let aPrev := sLow.max' hsLow
          have haPrev_lt : ev aPrev < v_val := (Finset.mem_filter.mp (Finset.max'_mem sLow hsLow)).2
          have hw_in_E : w ∈ E aPrev := by
            rw [hE_eq aPrev]
            have hw_exp : w = ∑ b : Fin N, (dotProduct (fun r => Q r b) w) • (fun r => Q r b) := by
              funext r
              have h1 : (Q * Qᵀ).mulVec w r = w r := by
                have := congrFun (congrArg (fun M : Matrix n n ℝ => M.mulVec w) hQQT) r
                rwa [Matrix.one_mulVec] at this
              rw [← h1, ← Matrix.mulVec_mulVec]
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun b _ => mul_comm _ _
            rw [hw_exp]
            refine Submodule.sum_mem _ fun b _ => ?_
            by_cases hb : ev b < v_val
            · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ?_, rfl⟩)
              have hle : b ≤ aPrev := Finset.le_max' sLow b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
              exact hev_mono hle
            · push Not at hb
              rw [hQw b hb, zero_smul]
              exact Submodule.zero_mem _
          have hw_in_W' : w ∈ W' := Submodule.sum_mem _ fun p _ =>
            Submodule.smul_mem _ _ (hC_le p.1 (Module.finBasis ℝ (C p.1) p.2).2).1
          have hw_in_F : w ∈ F aPrev := ⟨hw_in_W', hw_in_E⟩
          rw [← hF_span aPrev.1 aPrev.2] at hw_in_F
          -- Now w is a linear combination of vec q with q.1 ≤ aPrev, AND of vec p with ev p.1 = v_val (so p.1 > aPrev)!
          rw [Submodule.mem_span_set] at hw_in_F
          obtain ⟨f, hf_supp, hf_eq⟩ := hw_in_F
          -- Write as a single linear relation on vec
          have hex_q : ∀ v ∈ f.support, ∃ q : idx, q.1.1 ≤ aPrev.1 ∧ vec q = v := by
            intro v hv; exact hf_supp hv
          choose qf hqf_le hqf_eq using hex_q
          let d : idx → ℝ := fun p =>
            (if p ∈ sV then c p else 0) -
            ∑ v ∈ f.support.attach, if qf v.1 v.2 = p then f v.1 else 0
          have hd_sum : ∑ p : idx, d p • vec p = 0 := by
            have h1 : ∑ p : idx, (if p ∈ sV then c p else 0) • vec p = w := by
              simp [w, Finset.sum_filter, ite_smul]
            have h2 : ∑ p : idx, (∑ v ∈ f.support.attach, if qf v.1 v.2 = p then f v.1 else 0) • vec p = w := by
              rw [← hf_eq, Finsupp.sum]
              simp_rw [Finset.sum_smul]
              rw [Finset.sum_comm]
              rw [← Finset.sum_attach f.support]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_eq_single (qf v.1 v.2)]
              · simp [hqf_eq v.1 v.2]
              · intro p _ hp; simp [Ne.symm hp]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp only [d, sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self]
          have hd0 := Fintype.linearIndependent_iff.mp hvec_li d hd_sum p0
          have hp0_mem : p0 ∈ sV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩
          have hp0_not : ∀ v : {x // x ∈ f.support}, qf v.1 v.2 ≠ p0 := by
            intro v heq
            have hle := hqf_le v.1 v.2
            rw [heq] at hle
            have := hev_mono (Fin.le_def.mpr hle)
            linarith [haPrev_lt, hp0]
          simp only [d, hp0_mem, if_true, hp0_not, if_false, Finset.sum_const_zero, sub_zero] at hd0
          exact hd0
        · -- No eigenvalue < v_val, so all ev b ≥ v_val, so Qᵀ * w = 0 -> w = 0!
          push Not at hprev_ex
          have hw0 : w = 0 := by
            funext r
            have h1 : (Q * Qᵀ).mulVec w r = w r := by
              have := congrFun (congrArg (fun M : Matrix n n ℝ => M.mulVec w) hQQT) r
              rwa [Matrix.one_mulVec] at this
            rw [← h1, ← Matrix.mulVec_mulVec]
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            refine Finset.sum_eq_zero fun b _ => ?_
            have hb : dotProduct (fun r' => Q r' b) w = 0 := hQw b (hprev_ex b)
            simp only [Matrix.transpose_apply]
            have : ∑ x : n, Q x b * w x = 0 := hb
            rw [this, mul_zero]
          have hd_sum : ∑ p : idx, (if p ∈ sV then c p else 0) • vec p = 0 := by
            simpa [w, Finset.sum_filter, ite_smul] using hw0
          have hd0 := Fintype.linearIndependent_iff.mp hvec_li _ hd_sum p0
          simpa [sV, hp0] using hd0
      funext p
      exact hzero_val (ev p.1) p rfl
    -- Compute the exact target sum: ∑ p : idx, ev p.1 = ev(N-1)*dim W - ∑ a, (ev(a+1) - ev a)*dim(F a)
    have hsum_ev : (∑ p : idx, ev p.1) =
        ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (Module.finrank ℝ W : ℝ) -
          ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
            (Module.finrank ℝ (F ⟨a.1, by omega⟩) : ℝ) := by
      have hcard_W : Module.finrank ℝ W' = Module.finrank ℝ W := by
        have hinj : Function.Injective (posDefSqrt hH).mulVecLin := by
          intro x y hxy
          have := congrArg (posDefInvSqrt hH).mulVec hxy
          simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
        exact (Submodule.equivMapOfInjective (posDefSqrt hH).mulVecLin hinj W).finrank_eq.symm
      rw [← hcard_W, ← hF_top]
      have hL : (∑ p : idx, ev p.1) = ∑ a : Fin N, (Module.finrank ℝ (C a) : ℝ) * ev a := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [hL]
      -- Prove telescoping identity by induction on m < N:
      have htel : ∀ m : ℕ, (hm : m < N) →
          ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.1 ≤ m), (Module.finrank ℝ (C a) : ℝ) * ev a =
          ev ⟨m, hm⟩ * (Module.finrank ℝ (F ⟨m, hm⟩) : ℝ) -
            ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m),
              (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * (Module.finrank ℝ (F ⟨a.1, by omega⟩) : ℝ) := by
        intro m
        induction m with
        | zero =>
          intro hm
          have h1 : Finset.univ.filter (fun a : Fin N => a.1 ≤ 0) = {⟨0, hm⟩} := by
            ext a; simp [Fin.ext_iff]
          have h2 : Finset.univ.filter (fun a : Fin (N - 1) => a.1 < 0) = ∅ := by
            ext a; simp
          rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, sub_zero]
          have hd0 := hdim_step ⟨0, hm⟩
          have hp0 : prevF ⟨0, hm⟩ = ⊥ := by simp [prevF]
          rw [hp0, finrank_bot, add_zero] at hd0
          rw [hd0, mul_comm]
        | succ m ih =>
          intro hm
          have hm' : m < N := Nat.lt_of_succ_lt hm
          have h1 : Finset.univ.filter (fun a : Fin N => a.1 ≤ m + 1) =
              insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun a : Fin N => a.1 ≤ m)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot1 : (⟨m + 1, hm⟩ : Fin N) ∉ Finset.univ.filter (fun a : Fin N => a.1 ≤ m) := by
            simp
          have h2 : Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot2 : (⟨m, by omega⟩ : Fin (N - 1)) ∉ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m) := by
            simp
          rw [h1, Finset.sum_insert hnot1, ih hm', h2, Finset.sum_insert hnot2]
          have hds := hdim_step ⟨m + 1, hm⟩
          have hps : prevF ⟨m + 1, hm⟩ = F ⟨m, hm'⟩ := by simp [prevF]
          rw [hps] at hds
          have hdsR : (Module.finrank ℝ (C ⟨m + 1, hm⟩) : ℝ) =
              (Module.finrank ℝ (F ⟨m + 1, hm⟩) : ℝ) - (Module.finrank ℝ (F ⟨m, hm'⟩) : ℝ) := by
            have : (Module.finrank ℝ (C ⟨m + 1, hm⟩) : ℝ) + (Module.finrank ℝ (F ⟨m, hm'⟩) : ℝ) =
                (Module.finrank ℝ (F ⟨m + 1, hm⟩) : ℝ) := by exact_mod_cast hds
            linarith
          rw [hdsR]
          ring
      have hfull := htel (N - 1) (Nat.sub_lt hne zero_lt_one)
      have hf1 : Finset.univ.filter (fun a : Fin N => a.1 ≤ N - 1) = Finset.univ := by
        ext a; simp; omega
      have hf2 : Finset.univ.filter (fun a : Fin (N - 1) => a.1 < N - 1) = Finset.univ := by
        ext a; simp [a.2]
      rw [hf1, hf2] at hfull
      exact hfull
    rw [← hsum_ev]
    -- Now prove the limit using rescaled matrix Ct(t) b p = e^{t * (ev b - ev p.1) / 2} * A0 b p!
    let Ct : ℝ → Matrix (Fin N) idx ℝ :=
      fun t b p => Real.exp (t * (ev b - ev p.1) / 2) * A0 b p
    have hdet_eq : ∀ t : ℝ, (B0ᵀ * symExp hY t * B0).det =
        Real.exp (t * ∑ p : idx, ev p.1) * ((Ct t)ᵀ * Ct t).det := by
      intro t
      let D : Matrix idx idx ℝ := Matrix.diagonal (fun p => Real.exp (t * ev p.1 / 2))
      have hfac : B0ᵀ * symExp hY t * B0 = D * ((Ct t)ᵀ * Ct t) * D := by
        have hdiag_exp : Qᵀ * symExp hY t * Q = Matrix.diagonal (fun b : Fin N => Real.exp (t * ev b)) := by
          ext a b
          have h1 : Qᵀ * U.1 * Matrix.diagonal (fun i => Real.exp (t * hY.eigenvalues i)) * (U.1ᵀ * Q) =
              Matrix.diagonal (fun c : Fin N => Real.exp (t * ev c)) := by
            have hQU : ∀ c : Fin N, ∀ i : n, (Qᵀ * U.1) c i = if σ c = i then 1 else 0 := by
              intro c i
              rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]; simp only [Q]
              have := congrFun (congrFun (unitary_transpose_mul U) (σ c)) i
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
            have hUQ : ∀ i : n, ∀ c : Fin N, (U.1ᵀ * Q) i c = if i = σ c then 1 else 0 := by
              intro i c
              rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]; simp only [Q]
              have := congrFun (congrFun (unitary_transpose_mul U) i) (σ c)
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
            ext c d
            simp only [Matrix.mul_apply, hQU, hUQ, Matrix.diagonal_apply]
            rw [Finset.sum_eq_single (σ d)]
            · rw [Finset.sum_eq_single (σ d)]
              · by_cases hcd : c = d <;> simp [hcd, σ.injective.eq_iff, ev]
              · intro i _ hi; simp [hi]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro j _ hj; simp [hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hassoc : Qᵀ * (U.1 * Matrix.diagonal (fun i => Real.exp (t * hY.eigenvalues i)) * U.1ᴴ) * Q =
              Qᵀ * U.1 * Matrix.diagonal (fun i => Real.exp (t * hY.eigenvalues i)) * (U.1ᵀ * Q) := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial]
            simp only [Matrix.mul_assoc]
          have htot : (Qᵀ * symExp hY t * Q) a b = Matrix.diagonal (fun c : Fin N => Real.exp (t * ev c)) a b := by
            change (Qᵀ * (U.1 * Matrix.diagonal (fun i => Real.exp (t * hY.eigenvalues i)) * U.1ᴴ) * Q) a b = _
            rw [hassoc, h1]
          exact htot
        have hB0_eq : B0ᵀ * symExp hY t * B0 = A0ᵀ * Matrix.diagonal (fun b : Fin N => Real.exp (t * ev b)) * A0 := by
          rw [← hdiag_exp]
          simp only [A0, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Qᵀ, hQQT, Matrix.one_mul]
          rw [← Matrix.mul_assoc Q Qᵀ, hQQT, Matrix.one_mul]
        rw [hB0_eq]
        ext p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply, Ct,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_eq_single q]
        · simp only [if_true]
          rw [Finset.sum_eq_single p]
          · simp only [if_true]
            change _ = Real.exp (t * ev p.1 / 2) * (((Ct t)ᵀ * Ct t) p q) * Real.exp (t * ev q.1 / 2)
            rw [Matrix.mul_apply]
            simp only [Matrix.transpose_apply, Ct, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single b]
            · simp only [if_true]
              have hexp_id : Real.exp (t * ev p.1 / 2) *
                  (Real.exp (t * (ev b - ev p.1) / 2) * Real.exp (t * (ev b - ev q.1) / 2)) *
                  Real.exp (t * ev q.1 / 2) = Real.exp (t * ev b) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                congr 1; ring
              calc A0 b p * Real.exp (t * ev b) * A0 b q
                  = A0 b p * (Real.exp (t * ev p.1 / 2) *
                      (Real.exp (t * (ev b - ev p.1) / 2) * Real.exp (t * (ev b - ev q.1) / 2)) *
                      Real.exp (t * ev q.1 / 2)) * A0 b q := by rw [hexp_id]
                _ = Real.exp (t * ev p.1 / 2) *
                      ((Real.exp (t * (ev b - ev p.1) / 2) * A0 b p) *
                       (Real.exp (t * (ev b - ev q.1) / 2) * A0 b q)) *
                      Real.exp (t * ev q.1 / 2) := by ring
            · intro b' _ hb'; simp [hb']
            · intro h; exact (h (Finset.mem_univ b)).elim
          · intro p' _ hp'; simp [hp'.symm]
          · intro h; exact (h (Finset.mem_univ p)).elim
        · intro q' _ hq'; simp [hq']
        · intro h; exact (h (Finset.mem_univ q)).elim
      rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hprod : (∏ p : idx, Real.exp (t * ev p.1 / 2)) * (∏ p : idx, Real.exp (t * ev p.1 / 2)) =
          Real.exp (t * ∑ p : idx, ev p.1) := by
        rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      calc (∏ p : idx, Real.exp (t * ev p.1 / 2)) * ((Ct t)ᵀ * Ct t).det * (∏ p : idx, Real.exp (t * ev p.1 / 2))
          = ((∏ p : idx, Real.exp (t * ev p.1 / 2)) * (∏ p : idx, Real.exp (t * ev p.1 / 2))) * ((Ct t)ᵀ * Ct t).det := by ring
        _ = Real.exp (t * ∑ p : idx, ev p.1) * ((Ct t)ᵀ * Ct t).det := by rw [hprod]
    -- Show Ct(t) b p → Ainf b p entrywise as t → +∞!
    have hCt_entry : ∀ (b : Fin N) (p : idx),
        Filter.Tendsto (fun t => Ct t b p) Filter.atTop (nhds (Ainf b p)) := by
      intro b p
      dsimp only [Ct, Ainf]
      rcases lt_trichotomy (ev b) (ev p.1) with hlt | heq | hgt
      · rw [if_neg hlt.ne]
        have hneg : ev b - ev p.1 < 0 := sub_neg.mpr hlt
        have harg : Filter.Tendsto (fun t : ℝ => t * (ev b - ev p.1) / 2) Filter.atTop Filter.atBot := by
          have : Filter.Tendsto (fun t : ℝ => t * ((ev b - ev p.1) / 2)) Filter.atTop Filter.atBot :=
            Filter.Tendsto.atTop_mul_const_of_neg (by linarith) Filter.tendsto_id
          simpa [mul_div_assoc] using this
        simpa using (Real.tendsto_exp_atBot.comp harg).mul_const (A0 b p)
      · simp only [if_pos heq, heq, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul]
        exact tendsto_const_nhds
      · simp only [if_neg hgt.ne', hA0_zero b p hgt, mul_zero]
        exact tendsto_const_nhds
    have hAinf_det_pos : 0 < (Ainfᵀ * Ainf).det := by
      have hpd := (Matrix.PosDef.one (n := Fin N) (R := ℝ)).conjTranspose_mul_mul_same hAinf_inj
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
      exact hpd.det_pos
    have hGram_entry : ∀ p q : idx,
        Filter.Tendsto (fun t => ((Ct t)ᵀ * Ct t) p q) Filter.atTop (nhds ((Ainfᵀ * Ainf) p q)) := by
      intro p q
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact tendsto_finset_sum_real Finset.univ (fun b t => Ct t b p * Ct t b q)
        (fun b => Ainf b p * Ainf b q) (fun b _ => (hCt_entry b p).mul (hCt_entry b q))
    have hdet_lim : Filter.Tendsto (fun t => ((Ct t)ᵀ * Ct t).det) Filter.atTop (nhds (Ainfᵀ * Ainf).det) :=
      tendsto_det_of_entrywise (fun t => (Ct t)ᵀ * Ct t) (Ainfᵀ * Ainf) hGram_entry
    have hlog_lim : Filter.Tendsto (fun t => Real.log ((Ct t)ᵀ * Ct t).det) Filter.atTop
        (nhds (Real.log (Ainfᵀ * Ainf).det)) :=
      (Real.continuousAt_log hAinf_det_pos.ne').tendsto.comp hdet_lim
    -- Combine: logGramDet / t = (∑ ev p.1) + (log det(Ctᵀ Ct) - log det(Bᵀ B)) / t → ∑ ev p.1!
    have hdiv_lim : Filter.Tendsto
        (fun t => (Real.log ((Ct t)ᵀ * Ct t).det - Real.log (Bᵀ * B).det) / t)
        Filter.atTop (nhds 0) :=
      (hlog_lim.sub tendsto_const_nhds).div_atTop Filter.tendsto_id
    have htot := tendsto_const_nhds (x := ∑ p : idx, ev p.1) |>.add hdiv_lim
    rw [add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        hdet_lim.eventually (lt_mem_nhds hAinf_det_pos)] with t ht hct_pos
    have hHt : (posDefSqrt hH * symExp hY t * posDefSqrt hH).PosDef := by
      have hinj : Function.Injective (posDefSqrt hH).mulVec := by
        intro x y hxy
        have := congrArg (posDefInvSqrt hH).mulVec hxy
        simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
      have hsh : (posDefSqrt hH)ᴴ = posDefSqrt hH := posDefSqrt_isHermitian hH
      have hpd := (symExp_posDef hY t).conjTranspose_mul_mul_same hinj
      rwa [hsh] at hpd
    have hlg := logGramDet_eq_of_range hHt W B hB_inj hB_ran
    have h1 : Bᵀ * (posDefSqrt hH * symExp hY t * posDefSqrt hH) * B = B0ᵀ * symExp hY t * B0 := by
      have hish : (posDefInvSqrt hH)ᵀ = posDefInvSqrt hH := posDefInvSqrt_isHermitian hH
      simp only [B, Matrix.transpose_mul, hish, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (posDefInvSqrt hH) (posDefSqrt hH), posDefInvSqrt_mul_sqrt, Matrix.one_mul]
      rw [← Matrix.mul_assoc (posDefSqrt hH) (posDefInvSqrt hH), posDefSqrt_mul_invSqrt, Matrix.one_mul]
    rw [← hlg, h1, hdet_eq t, Real.log_mul (Real.exp_pos _).ne' hct_pos.ne', Real.log_exp]
    field_simp [ht.ne']
    ring
  · rw [dif_neg hne]
    have h0 : Fintype.card n = 0 := Nat.eq_zero_of_not_pos hne
    haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
    have hWbot : W = ⊥ := Subsingleton.elim W ⊥
    simp [hWbot, logGramDet_bot]

end SubspaceGeom

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
