import Mathlib
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroAux
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroSubspace
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFilA

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

open scoped Matrix BigOperators
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

section KempfNess
namespace RFil
variable {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma mul_transpose_eq_one_of_transpose_mul_eq_one {k : Type 0} [Fintype k] [DecidableEq k]
    (B : Matrix k (Fin (Fintype.card k)) ℝ) (hB : Bᵀ * B = 1) : B * Bᵀ = 1 := by
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  let A : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) ℝ := fun r c => B (e.symm r) c
  have hA : Aᵀ * A = 1 := by
    ext j1 j2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (congrFun hB j1) j2
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.transpose_apply] at h ⊢
    dsimp only [A]
    rw [Equiv.sum_comp e.symm (fun i => B i j1 * B i j2)]
    exact h
  have hdet : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hAA : A * Aᵀ = 1 := by
    rw [(Matrix.inv_eq_left_inv hA).symm, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]
  ext i1 i2
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (congrFun hAA (e i1)) (e i2)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply] at h ⊢
  dsimp only [A] at h
  simp only [Equiv.symm_apply_apply, e.injective.eq_iff] at h
  exact h

private lemma posDef_dotProduct_pos {k : Type 0} [Fintype k] [DecidableEq k]
    {H : Matrix k k ℝ} (hH : H.PosDef) {v : k → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (H.mulVec v) := by
  let U := hH.isHermitian.eigenvectorUnitary.1
  let w := Uᵀ.mulVec v
  have hquad : dotProduct v (H.mulVec v) =
      ∑ j : k, hH.isHermitian.eigenvalues j * (w j * w j) := by
    have hH_eq : H = U * Matrix.diagonal hH.isHermitian.eigenvalues * Uᵀ :=
      spectral_eq_conj_diag hH.isHermitian
    conv_lhs => rw [hH_eq]
    have h1 : (U * Matrix.diagonal hH.isHermitian.eigenvalues * Uᵀ).mulVec v =
        U.mulVec ((Matrix.diagonal hH.isHermitian.eigenvalues).mulVec w) := by
      simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply]
    trans ∑ r, ∑ j, v r * U r j * (hH.isHermitian.eigenvalues j * w j)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [ite_true]; ring
      · intro l _ hl; simp [hl.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hwj : w j = ∑ r, U r j * v r := by
      simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.sum_mul]
    have hcomm : ∑ r, v r * U r j = w j := by
      rw [hwj]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hcomm]; ring
  rw [hquad]
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv
    have h1 := congrArg U.mulVec h0
    have hU1 : U * Uᵀ = 1 := unitary_mul_transpose hH.isHermitian.eigenvectorUnitary
    rw [Matrix.mulVec_zero] at h1
    dsimp only [w] at h1
    rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec] at h1
    exact h1
  obtain ⟨j0, hj0⟩ : ∃ j0, w j0 ≠ 0 := Function.ne_iff.mp hw_ne
  have hterm_pos : 0 < hH.isHermitian.eigenvalues j0 * (w j0 * w j0) :=
    mul_pos (hH.eigenvalues_pos j0) (mul_self_pos.mpr hj0)
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset k), 0 ≤ hH.isHermitian.eigenvalues j * (w j * w j) :=
    fun j _ => mul_nonneg (hH.eigenvalues_pos j).le (mul_self_nonneg _)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum hterm_nn (Finset.mem_univ j0))

private lemma diagonal_add_fun {ι : Type 0} [DecidableEq ι] (d1 d2 : ι → ℝ) :
    Matrix.diagonal d1 + Matrix.diagonal d2 = Matrix.diagonal (fun i => d1 i + d2 i) := by
  ext a b; by_cases h : a = b <;> simp [h]

private lemma posDefSqrt_posDef {k : Type 0} [Fintype k] [DecidableEq k]
    {H : Matrix k k ℝ} (hH : H.PosDef) : (posDefSqrt hH).PosDef := by
  unfold posDefSqrt
  let U : Matrix k k ℝ := hH.isHermitian.eigenvectorUnitary.1
  have hdiag : (Matrix.diagonal (fun i => Real.sqrt (hH.isHermitian.eigenvalues i))).PosDef :=
    Matrix.PosDef.diagonal fun i => Real.sqrt_pos.mpr (hH.eigenvalues_pos i)
  have hinj : Function.Injective Uᵀ.mulVec := by
    intro x y hxy
    have := congrArg U.mulVec hxy
    simpa [U, Matrix.mulVec_mulVec, unitary_mul_transpose] using this
  have hpd := hdiag.conjTranspose_mul_mul_same hinj
  have hUT : Uᵀᴴ = U := by
    change Uᵀᵀ = U
    exact Matrix.transpose_transpose U
  rw [hUT] at hpd
  exact hpd

/-- Spectral expression for `F.grad hH`: if `B` is an orthonormal basis of `ℝ^n` adapted to `H^{1/2}(F)`,
then `F.grad hH = ∑ k, F.wt k • (B_k B_kᵀ)`. -/
lemma grad_eq_sum_rankOne (F : RFil n) {H : Matrix n n ℝ} (hH : H.PosDef)
    (B : Matrix n (Fin (Fintype.card n)) ℝ) (hB_orth : Bᵀ * B = 1)
    (hB_adapt : ∀ k : Fin (Fintype.card n),
      (F.sub (F.wt k)).map (posDefSqrt hH).mulVecLin =
        Submodule.span ℝ {v : n → ℝ | ∃ j, F.wt k ≤ F.wt j ∧ (fun i => B i j) = v}) :
    F.grad hH = B * Matrix.diagonal F.wt * Bᵀ := by
  let N := Fintype.card n
  have hBBT : B * Bᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one B hB_orth
  unfold grad
  split_ifs with hne
  · -- Compute orthProj hH (F.sub (F.wt k)) = B * diagonal (fun j => if F.wt k ≤ F.wt j then 1 else 0) * Bᵀ
    have hproj : ∀ k : Fin N,
        orthProj hH (F.sub (F.wt k)) =
        B * Matrix.diagonal (fun j : Fin N => if F.wt k ≤ F.wt j then (1 : ℝ) else 0) * Bᵀ := by
      intro k
      let S := {j : Fin N // F.wt k ≤ F.wt j}
      let Bs : Matrix n S ℝ := fun i j => B i j.1
      have hBs_orth : Bsᵀ * Bs = 1 := by
        ext j1 j2
        have h := congrFun (congrFun hB_orth j1.1) j2.1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
        dsimp only [Bs]
        by_cases h12 : j1 = j2
        · subst h12; simpa using h
        · have hne : j1.1 ≠ j2.1 := fun heq => h12 (Subtype.ext heq)
          simpa [h12, hne] using h
      have hBs_ran : LinearMap.range Bs.mulVecLin = (F.sub (F.wt k)).map (posDefSqrt hH).mulVecLin := by
        rw [hB_adapt k]
        ext v
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        have hset : {v : n → ℝ | ∃ j, F.wt k ≤ F.wt j ∧ (fun i => B i j) = v} =
            Set.range (fun j : S => fun i => Bs i j) := by
          ext w
          simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Bs, S]
          exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
        rw [hset, Submodule.mem_span_range_iff_exists_fun]
        constructor
        · rintro ⟨c, rfl⟩; refine ⟨c, ?_⟩; funext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · rintro ⟨c, rfl⟩; refine ⟨c, ?_⟩; funext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [orthProj_eq_of_orthonormal hH (F.sub (F.wt k)) Bs hBs_orth hBs_ran]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      dsimp only [Bs]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun r : Fin N => F.wt k ≤ F.wt r))
          (fun _ => by simp) (fun r => B i r * B j r)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [ite_true]; split_ifs <;> ring
      · intro r' _ hr'; simp [hr']
      · intro h; exact (h (Finset.mem_univ r)).elim
    simp_rw [hproj]
    ext i j
    have h1' : F.wt ⟨0, hne⟩ • (1 : Matrix n n ℝ) =
        B * Matrix.diagonal (fun _ : Fin N => F.wt ⟨0, hne⟩) * Bᵀ := by
      have : Matrix.diagonal (fun _ : Fin N => F.wt ⟨0, hne⟩) = F.wt ⟨0, hne⟩ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBBT]
    have hpull : ∀ (s : Finset (Fin (N - 1))) (f : Fin (N - 1) → Fin N → ℝ),
        ∑ k ∈ s, B * Matrix.diagonal (f k) * Bᵀ =
        B * Matrix.diagonal (fun r => ∑ k ∈ s, f k r) * Bᵀ := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add_fun]
        congr 2; ext r1 r2
        by_cases h : r1 = r2
        · subst h; simp [Finset.sum_insert ha]
        · simp [Matrix.diagonal_apply_ne _ h]
    have hsmul_pull : ∀ k : Fin (N - 1),
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) •
          (B * Matrix.diagonal (fun r : Fin N => if F.wt ⟨k.1 + 1, by omega⟩ ≤ F.wt r then (1 : ℝ) else 0) * Bᵀ) =
        B * Matrix.diagonal (fun r : Fin N =>
          (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
            if F.wt ⟨k.1 + 1, by omega⟩ ≤ F.wt r then (1 : ℝ) else 0) * Bᵀ := by
      intro k
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      rfl
    have htot : F.wt ⟨0, hne⟩ • (1 : Matrix n n ℝ) +
        ∑ k : Fin (N - 1), (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) •
          (B * Matrix.diagonal (fun r : Fin N => if F.wt ⟨k.1 + 1, by omega⟩ ≤ F.wt r then (1 : ℝ) else 0) * Bᵀ) =
        B * Matrix.diagonal F.wt * Bᵀ := by
      rw [h1']
      simp_rw [hsmul_pull]
      rw [hpull, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add_fun]
      congr 2
      ext r1 r2
      by_cases h : r1 = r2
      · subst h
        simp only [Matrix.diagonal_apply_eq]
        -- Same telescoping identity as in deg_span_basis!
        have htel : ∀ m : ℕ, (hm : m < N) →
            F.wt ⟨0, hne⟩ + ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m),
              (F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩) = F.wt ⟨m, hm⟩ := by
          intro m
          induction m with
          | zero => intro hm; simp
          | succ m ih =>
            intro hm
            have hm' : m < N := Nat.lt_of_succ_lt hm
            have hf : Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m + 1) =
                insert ⟨m, by omega⟩ (Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m)) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              omega
            have hnot : (⟨m, by omega⟩ : Fin (N - 1)) ∉ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < m) := by simp
            rw [hf, Finset.sum_insert hnot]
            linarith [ih hm']
        have hsum_eq : ∑ a : Fin (N - 1),
            (F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩) *
              (if F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt r1 then (1 : ℝ) else 0) =
            ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) => a.1 < r1.1),
              (F.wt ⟨a.1 + 1, by omega⟩ - F.wt ⟨a.1, by omega⟩) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hak : a.1 < r1.1
          · have hle : F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt r1 := F.mono (Fin.le_def.mpr (show a.1 + 1 ≤ r1.1 by omega))
            simp [hak, hle]
          · simp only [hak, ite_false]
            by_cases hle : F.wt ⟨a.1 + 1, by omega⟩ ≤ F.wt r1
            · have hge1 : F.wt r1 ≤ F.wt ⟨a.1, by omega⟩ := F.mono (Fin.le_def.mpr (show r1.1 ≤ a.1 by omega))
              have hge2 : F.wt ⟨a.1, by omega⟩ ≤ F.wt ⟨a.1 + 1, by omega⟩ := F.mono (Fin.le_def.mpr (Nat.le_succ a.1))
              have heq : F.wt ⟨a.1 + 1, by omega⟩ = F.wt ⟨a.1, by omega⟩ := by linarith
              simp [heq]
            · simp [hle]
        rw [hsum_eq, htel r1.1 r1.2]
      · simp [Matrix.diagonal_apply_ne _ h]
    exact congrFun (congrFun htot i) j
  · have h0 : Fintype.card n = 0 := Nat.eq_zero_of_not_pos hne
    haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
    ext i; exact isEmptyElim i

/-- Existence of an orthonormal basis of `ℝ^n` adapted to `H^{1/2}(F)`. -/
lemma exists_adapted_orthMat (F : RFil n) {H : Matrix n n ℝ} (hH : H.PosDef) :
    ∃ B : Matrix n (Fin (Fintype.card n)) ℝ, Bᵀ * B = 1 ∧
      ∀ k : Fin (Fintype.card n),
        (F.sub (F.wt k)).map (posDefSqrt hH).mulVecLin =
          Submodule.span ℝ {v : n → ℝ | ∃ j, F.wt k ≤ F.wt j ∧ (fun i => B i j) = v} := by
  let N := Fintype.card n
  -- Use EuclideanSpace orthogonal complements of strictly higher weight subspaces!
  -- Group indices by distinct weight values: for each w ∈ range F.wt, let
  -- V_ge(w) := (F.sub w).map (toEuc ∘ H^{1/2}), V_gt(w) := span {H^{1/2}(F.basis j) | w < F.wt j}
  let L : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n :=
    (LinearEquiv.ofBijective (posDefSqrt hH).mulVecLin
      ⟨fun x y hxy => by
        have := congrArg (posDefInvSqrt hH).mulVec hxy
        simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this,
       fun y => ⟨(posDefInvSqrt hH).mulVec y, by
        simp [Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt]⟩⟩).trans (toEuc n)
  let Vge : ℝ → Submodule ℝ (EuclideanSpace ℝ n) := fun t =>
    (Submodule.span ℝ {v : n → ℝ | ∃ j, t ≤ F.wt j ∧ F.basis j = v}).map L.toLinearMap
  let Vgt : ℝ → Submodule ℝ (EuclideanSpace ℝ n) := fun t =>
    (Submodule.span ℝ {v : n → ℝ | ∃ j, t < F.wt j ∧ F.basis j = v}).map L.toLinearMap
  -- For each w, let C w := Vge w ⊓ (Vgt w)ᗮ
  let C : ℝ → Submodule ℝ (EuclideanSpace ℝ n) := fun w => Vge w ⊓ (Vgt w)ᗮ
  -- Distinct weight values:
  have hdim_C : ∀ w : ℝ, Module.finrank ℝ (C w) = (Finset.univ.filter (fun j : Fin N => F.wt j = w)).card := by
    intro w
    have hle : Vgt w ≤ Vge w := Submodule.map_mono (Submodule.span_mono fun _ ⟨j, hj, h⟩ => ⟨j, hj.le, h⟩)
    have hsup : Vgt w ⊔ C w = Vge w := by
      apply le_antisymm (sup_le hle inf_le_left)
      intro x hx
      let b := stdOrthonormalBasis ℝ (Vgt w)
      let p : EuclideanSpace ℝ n := ∑ i, inner ℝ (b i : EuclideanSpace ℝ n) x • (b i : EuclideanSpace ℝ n)
      have hp : p ∈ Vgt w := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
      have hxp : x - p ∈ (Vgt w)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        have hy_rep : (∑ j, (b.repr ⟨y, hy⟩).ofLp j • (b j : EuclideanSpace ℝ n)) = y := by
          have h := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h
        rw [← hy_rep, inner_sub_right, sum_inner, sum_inner]
        have hsum_eq : ∑ j, inner ℝ ((b.repr ⟨y, hy⟩).ofLp j • (b j : EuclideanSpace ℝ n)) p =
            ∑ j, inner ℝ ((b.repr ⟨y, hy⟩).ofLp j • (b j : EuclideanSpace ℝ n)) x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_left, real_inner_smul_left]
          congr 1
          dsimp only [p]
          rw [inner_sum]
          rw [Finset.sum_eq_single j]
          · rw [real_inner_smul_right]
            have h1 : inner ℝ (b j : EuclideanSpace ℝ n) (b j : EuclideanSpace ℝ n) = 1 := by
              rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal j j, if_pos rfl]
            rw [h1, mul_one]
          · intro i _ hij
            rw [real_inner_smul_right]
            have h0 : inner ℝ (b j : EuclideanSpace ℝ n) (b i : EuclideanSpace ℝ n) = 0 := by
              rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal j i, if_neg hij.symm]
            rw [h0, mul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hsum_eq, sub_self]
      rw [Submodule.mem_sup]
      exact ⟨p, hp, x - p, ⟨Submodule.sub_mem _ hx (hle hp), hxp⟩, by abel⟩
    have hinf : Vgt w ⊓ C w = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hx1, _, hx2⟩
      exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx1 hx2)
    have hfin_add := Submodule.finrank_sup_add_finrank_inf_eq (Vgt w) (C w)
    rw [hsup, hinf, finrank_bot, add_zero] at hfin_add
    have hfin_ge : Module.finrank ℝ (Vge w) = (Finset.univ.filter (fun j : Fin N => w ≤ F.wt j)).card := by
      rw [(Submodule.equivMapOfInjective L.toLinearMap L.injective _).finrank_eq.symm]
      let S := Finset.univ.filter (fun j : Fin N => w ≤ F.wt j)
      have hset : {v : n → ℝ | ∃ j, w ≤ F.wt j ∧ F.basis j = v} =
          Set.range (F.basis ∘ (fun j : S => j.1)) := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_range, Function.comp_apply, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rw [hset, finrank_span_eq_card (F.basis.linearIndependent.comp (fun j : S => j.1) Subtype.val_injective),
          Fintype.card_coe]
    have hfin_gt : Module.finrank ℝ (Vgt w) = (Finset.univ.filter (fun j : Fin N => w < F.wt j)).card := by
      rw [(Submodule.equivMapOfInjective L.toLinearMap L.injective _).finrank_eq.symm]
      let S := Finset.univ.filter (fun j : Fin N => w < F.wt j)
      have hset : {v : n → ℝ | ∃ j, w < F.wt j ∧ F.basis j = v} =
          Set.range (F.basis ∘ (fun j : S => j.1)) := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_range, Function.comp_apply, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rw [hset, finrank_span_eq_card (F.basis.linearIndependent.comp (fun j : S => j.1) Subtype.val_injective),
          Fintype.card_coe]
    have hcard_part : (Finset.univ.filter (fun j : Fin N => w ≤ F.wt j)).card =
        (Finset.univ.filter (fun j : Fin N => w < F.wt j)).card +
        (Finset.univ.filter (fun j : Fin N => F.wt j = w)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun j _ h1 h2 => by linarith)]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        rcases lt_or_eq_of_le h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2.symm
      · rintro (h | h)
        · exact h.le
        · exact h.ge
    omega
  -- For each w, pick an orthonormal basis of C w indexed by {j : Fin N // F.wt j = w}
  have hex_ob : ∀ w : ℝ, ∃ f : {j : Fin N // F.wt j = w} → EuclideanSpace ℝ n,
      Orthonormal ℝ f ∧ Submodule.span ℝ (Set.range f) = C w := by
    intro w
    let S := Finset.univ.filter (fun j : Fin N => F.wt j = w)
    let e1 : {j : Fin N // F.wt j = w} ≃ S :=
      { toFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e2 : S ≃ Fin (Module.finrank ℝ (C w)) :=
      (Fintype.equivFin S).trans (finCongr (by rw [Fintype.card_coe, hdim_C w]))
    let b := stdOrthonormalBasis ℝ (C w)
    refine ⟨fun j => (b (e2 (e1 j)) : EuclideanSpace ℝ n), ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro j1 j2
      have := orthonormal_iff_ite.mp b.orthonormal (e2 (e1 j1)) (e2 (e1 j2))
      simpa [Submodule.coe_inner, (e1.trans e2).injective.eq_iff] using this
    · apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (b (e2 (e1 j))).2
      · intro x hx
        have hrep : (∑ k, (b.repr ⟨x, hx⟩).ofLp k • (b k : EuclideanSpace ℝ n)) = x := by
          have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h
        rw [← hrep]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨(e1.trans e2).symm k, by simp⟩
  choose fC hfC_orth hfC_span using hex_ob
  -- Assemble B : Matrix n (Fin N) ℝ by setting column j to fC (F.wt j) ⟨j, rfl⟩
  let vecE : Fin N → EuclideanSpace ℝ n := fun j => fC (F.wt j) ⟨j, rfl⟩
  have hvecE_orth : Orthonormal ℝ vecE := by
    rw [orthonormal_iff_ite]
    intro j1 j2
    by_cases hw : F.wt j1 = F.wt j2
    · -- Both lie in the same C (F.wt j1)
      have h1 := orthonormal_iff_ite.mp (hfC_orth (F.wt j1)) ⟨j1, rfl⟩ ⟨j2, hw.symm⟩
      have heq : vecE j2 = fC (F.wt j1) ⟨j2, hw.symm⟩ := by
        have hcast : ∀ (w1 w2 : ℝ) (h : w1 = w2) (h1 : F.wt j2 = w1) (h2 : F.wt j2 = w2),
            fC w2 ⟨j2, h2⟩ = fC w1 ⟨j2, h1⟩ := by
          rintro w _ rfl h1 h2; rfl
        exact hcast (F.wt j1) (F.wt j2) hw hw.symm rfl
      rw [heq]
      simpa [Subtype.ext_iff] using h1
    · have hne : j1 ≠ j2 := fun h => hw (congrArg F.wt h)
      rw [if_neg hne]
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · -- vecE j2 ∈ C (F.wt j2) ≤ Vge (F.wt j2) ≤ Vgt (F.wt j1), while vecE j1 ∈ (Vgt (F.wt j1))ᗮ
        have h1 : vecE j1 ∈ (Vgt (F.wt j1))ᗮ :=
          (hfC_span (F.wt j1) ▸ Submodule.subset_span ⟨⟨j1, rfl⟩, rfl⟩ : vecE j1 ∈ C (F.wt j1)).2
        have h2 : vecE j2 ∈ Vgt (F.wt j1) := by
          have hm : vecE j2 ∈ Vge (F.wt j2) :=
            (hfC_span (F.wt j2) ▸ Submodule.subset_span ⟨⟨j2, rfl⟩, rfl⟩ : vecE j2 ∈ C (F.wt j2)).1
          dsimp only [Vge, Vgt] at hm ⊢
          exact Submodule.map_mono (Submodule.span_mono fun _ hv => by
            rcases hv with ⟨r, hr, h⟩; exact ⟨r, lt_of_lt_of_le hlt hr, h⟩) hm
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal h2 h1
      · have h2 : vecE j2 ∈ (Vgt (F.wt j2))ᗮ :=
          (hfC_span (F.wt j2) ▸ Submodule.subset_span ⟨⟨j2, rfl⟩, rfl⟩ : vecE j2 ∈ C (F.wt j2)).2
        have h1 : vecE j1 ∈ Vgt (F.wt j2) := by
          have hm : vecE j1 ∈ Vge (F.wt j1) :=
            (hfC_span (F.wt j1) ▸ Submodule.subset_span ⟨⟨j1, rfl⟩, rfl⟩ : vecE j1 ∈ C (F.wt j1)).1
          dsimp only [Vge, Vgt] at hm ⊢
          exact Submodule.map_mono (Submodule.span_mono fun _ hv => by
            rcases hv with ⟨r, hr, h⟩; exact ⟨r, lt_of_lt_of_le hgt hr, h⟩) hm
        exact Submodule.inner_right_of_mem_orthogonal h1 h2
  let B : Matrix n (Fin N) ℝ := fun i j => (vecE j).ofLp i
  refine ⟨B, ?_, ?_⟩
  · ext j1 j2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ i : n, Bᵀ j1 i * B i j2 = inner ℝ (vecE j1) (vecE j2) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.transpose_apply, B]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hvecE_orth]
  · intro k
    -- Map both sides through toEuc n (an equiv) and compare by inclusion + finrank!
    have hspan_le : Submodule.span ℝ {v : n → ℝ | ∃ j, F.wt k ≤ F.wt j ∧ (fun i => B i j) = v} ≤
        (F.sub (F.wt k)).map (posDefSqrt hH).mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hmem : vecE j ∈ Vge (F.wt k) := by
        have hm : vecE j ∈ Vge (F.wt j) :=
          (hfC_span (F.wt j) ▸ Submodule.subset_span ⟨⟨j, rfl⟩, rfl⟩ : vecE j ∈ C (F.wt j)).1
        dsimp only [Vge] at hm ⊢
        exact Submodule.map_mono (Submodule.span_mono fun _ hv => by
          rcases hv with ⟨r, hr, h⟩; exact ⟨r, hj.trans hr, h⟩) hm
      obtain ⟨v, hv, hveq⟩ := hmem
      refine ⟨v, hv, ?_⟩
      funext i
      have := congrFun (congrArg WithLp.ofLp hveq) i
      exact this
    have hfin_eq : Module.finrank ℝ (Submodule.span ℝ {v : n → ℝ | ∃ j, F.wt k ≤ F.wt j ∧ (fun i => B i j) = v}) =
        Module.finrank ℝ ((F.sub (F.wt k)).map (posDefSqrt hH).mulVecLin) := by
      let S := Finset.univ.filter (fun j : Fin N => F.wt k ≤ F.wt j)
      have hsetL : {v : n → ℝ | ∃ j, F.wt k ≤ F.wt j ∧ (fun i => B i j) = v} =
          Set.range (fun j : S => fun i => B i j.1) := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter,
          Finset.mem_univ, true_and, S]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      have hli : LinearIndependent ℝ (fun j : S => fun i => B i j.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hE : ∑ j : S, c j • vecE j.1 = 0 := by
          ext i
          have := congrFun hc i
          simpa [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        have hliE := hvecE_orth.linearIndependent.comp (fun j : S => j.1) Subtype.val_injective
        exact Fintype.linearIndependent_iff.mp hliE c hE
      rw [hsetL, finrank_span_eq_card hli, Fintype.card_coe]
      have hinj : Function.Injective (posDefSqrt hH).mulVecLin := by
        intro x y hxy
        have := congrArg (posDefInvSqrt hH).mulVec hxy
        simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
      rw [(Submodule.equivMapOfInjective (posDefSqrt hH).mulVecLin hinj _).finrank_eq.symm]
      unfold sub
      have hsetR : {v : n → ℝ | ∃ j, F.wt k ≤ F.wt j ∧ F.basis j = v} =
          Set.range (F.basis ∘ (fun j : S => j.1)) := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_range, Function.comp_apply, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rw [hsetR, finrank_span_eq_card (F.basis.linearIndependent.comp (fun j : S => j.1) Subtype.val_injective),
          Fintype.card_coe]
    exact (Submodule.eq_of_le_of_finrank_eq hspan_le hfin_eq).symm

/-- Kronecker product of two vectors `u : n → ℝ`, `v : m → ℝ`. -/
def kronVec (u : n → ℝ) (v : m → ℝ) : (n × m) → ℝ :=
  fun p => u p.1 * v p.2

/-- Tensor product of two `RFil`s on `n × m → ℝ`. -/
def tensor (F : RFil n) (G : RFil m) : RFil (n × m) :=
  let N := Fintype.card n
  let M := Fintype.card m
  let rawWt : Fin N × Fin M → ℝ := fun p => F.wt p.1 + G.wt p.2
  let eProd : Fin (Fintype.card (n × m)) ≃ Fin N × Fin M :=
    (finCongr (Fintype.card_prod n m)).trans finProdFinEquiv.symm
  let σ := Tuple.sort (rawWt ∘ eProd)
  let rawVec : Fin N × Fin M → ((n × m) → ℝ) := fun p => kronVec (F.basis p.1) (G.basis p.2)
  have hli : LinearIndependent ℝ rawVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hinner : ∀ (j : m) (a : Fin N), ∑ b : Fin M, c (a, b) * G.basis b j = 0 := by
      intro j
      have hlin1 : ∑ a : Fin N, (∑ b : Fin M, c (a, b) * G.basis b j) • F.basis a = 0 := by
        funext i
        have hi := congrFun hc (i, j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        rw [Fintype.sum_prod_type] at hi
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by simp [rawVec, kronVec]; ring
      exact Fintype.linearIndependent_iff.mp F.basis.linearIndependent _ hlin1
    intro ⟨a, b⟩
    have hlin2 : ∑ b' : Fin M, c (a, b') • G.basis b' = 0 := by
      funext j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hinner j a
    exact Fintype.linearIndependent_iff.mp G.basis.linearIndependent _ hlin2 b
  have hli_sort : LinearIndependent ℝ (rawVec ∘ eProd ∘ σ) :=
    hli.comp (eProd ∘ σ) (eProd.injective.comp σ.injective)
  let b := Module.Basis.mk hli_sort
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_sort, Fintype.card_fin, Module.finrank_pi])).ge
  ⟨b, (rawWt ∘ eProd) ∘ σ, Tuple.monotone_sort (rawWt ∘ eProd)⟩

lemma tensor_sub (F : RFil n) (G : RFil m) (t : ℝ) :
    (F.tensor G).sub t =
      Submodule.span ℝ {v : (n × m) → ℝ | ∃ a b, t ≤ F.wt a + G.wt b ∧ kronVec (F.basis a) (G.basis b) = v} := by
  unfold tensor sub
  dsimp only
  congr 1; ext v
  simp only [Set.mem_setOf_eq, Function.comp_apply, Module.Basis.coe_mk]
  let eProd : Fin (Fintype.card (n × m)) ≃ Fin (Fintype.card n) × Fin (Fintype.card m) :=
    (finCongr (Fintype.card_prod n m)).trans finProdFinEquiv.symm
  let rawWt : Fin (Fintype.card n) × Fin (Fintype.card m) → ℝ := fun p => F.wt p.1 + G.wt p.2
  let e : Fin (Fintype.card (n × m)) ≃ Fin (Fintype.card n) × Fin (Fintype.card m) :=
    (Tuple.sort (rawWt ∘ eProd)).trans eProd
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(e k).1, (e k).2, hk, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨e.symm (a, b), ?_, ?_⟩
    · simpa [e, rawWt, eProd] using hab
    · simp [e, rawWt, eProd]

/-- Kronecker product of two square matrices. -/
def kronMat (A : Matrix n n ℝ) (B : Matrix m m ℝ) : Matrix (n × m) (n × m) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

lemma kronMat_mul (A1 A2 : Matrix n n ℝ) (B1 B2 : Matrix m m ℝ) :
    kronMat A1 B1 * kronMat A2 B2 = kronMat (A1 * A2) (B1 * B2) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, kronMat, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma kronMat_transpose (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    (kronMat A B)ᵀ = kronMat Aᵀ Bᵀ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; rfl

lemma kronMat_one : kronMat (1 : Matrix n n ℝ) (1 : Matrix m m ℝ) = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [kronMat, Matrix.one_apply, h1, h2]

lemma kronMat_isHermitian {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kronMat A B).IsHermitian := by
  change (kronMat A B)ᵀ = kronMat A B
  have hAT : Aᵀ = A := hA
  have hBT : Bᵀ = B := hB
  rw [kronMat_transpose, hAT, hBT]

lemma kronMat_posDef {H1 : Matrix n n ℝ} {H2 : Matrix m m ℝ}
    (h1 : H1.PosDef) (h2 : H2.PosDef) : (kronMat H1 H2).PosDef := by
  -- Write H1 = S1ᵀ * S1, H2 = S2ᵀ * S2 where S1 = posDefSqrt h1, S2 = posDefSqrt h2
  let S := kronMat (posDefSqrt h1) (posDefSqrt h2)
  have hfac : kronMat H1 H2 = Sᴴ * S := by
    have hsh1 : (posDefSqrt h1)ᵀ = posDefSqrt h1 := posDefSqrt_isHermitian h1
    have hsh2 : (posDefSqrt h2)ᵀ = posDefSqrt h2 := posDefSqrt_isHermitian h2
    change kronMat H1 H2 = Sᵀ * S
    simp only [S, kronMat_transpose, hsh1, hsh2, kronMat_mul, posDefSqrt_mul_self]
  have hS_inj : Function.Injective S.mulVec := by
    intro x y hxy
    have hinv := congrArg (kronMat (posDefInvSqrt h1) (posDefInvSqrt h2)).mulVec hxy
    simpa [S, Matrix.mulVec_mulVec, kronMat_mul, posDefInvSqrt_mul_sqrt, kronMat_one] using hinv
  rw [hfac]
  simpa using (Matrix.PosDef.one (n := n × m) (R := ℝ)).conjTranspose_mul_mul_same hS_inj

lemma posDefSqrt_kronMat {H1 : Matrix n n ℝ} {H2 : Matrix m m ℝ}
    (h1 : H1.PosDef) (h2 : H2.PosDef) :
    posDefSqrt (kronMat_posDef h1 h2) = kronMat (posDefSqrt h1) (posDefSqrt h2) := by
  -- Both sides are PosDef with square = kronMat H1 H2!
  -- Prove uniqueness of PosDef square root via eigenvalues / PosDef of A - B on eigenvectors
  let A := posDefSqrt (kronMat_posDef h1 h2)
  let B := kronMat (posDefSqrt h1) (posDefSqrt h2)
  have hA_sq : A * A = kronMat H1 H2 := posDefSqrt_mul_self _
  have hB_sq : B * B = kronMat H1 H2 := by
    simp only [B, kronMat_mul, posDefSqrt_mul_self]
  have hA_pd : A.PosDef := posDefSqrt_posDef (kronMat_posDef h1 h2)
  have hB_pd : B.PosDef := kronMat_posDef (posDefSqrt_posDef h1) (posDefSqrt_posDef h2)
  have hAB_herm : (A - B).IsHermitian := hA_pd.isHermitian.sub hB_pd.isHermitian
  have hev0 : ∀ i, hAB_herm.eigenvalues i = 0 := by
    intro i
    let v : (n × m) → ℝ := fun r => hAB_herm.eigenvectorUnitary.1 r i
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun (unitary_transpose_mul hAB_herm.eigenvectorUnitary) i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      have hsum0 : ∑ r : n × m, hAB_herm.eigenvectorUnitary.1 r i * hAB_herm.eigenvectorUnitary.1 r i = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hr : hAB_herm.eigenvectorUnitary.1 r i = 0 := congrFun h0 r
          rw [hr, mul_zero]
      linarith
    have heig : (A - B).mulVec v = (hAB_herm.eigenvalues i) • v := by
      have hstep : (hAB_herm.eigenvectorUnitary.1 * Matrix.diagonal hAB_herm.eigenvalues *
          hAB_herm.eigenvectorUnitary.1ᴴ).mulVec v =
          (hAB_herm.eigenvectorUnitary.1 * Matrix.diagonal hAB_herm.eigenvalues).mulVec (Pi.single i 1) := by
        rw [← Matrix.mulVec_mulVec]
        refine congrArg (fun w => (hAB_herm.eigenvectorUnitary.1 * Matrix.diagonal hAB_herm.eigenvalues).mulVec w) ?_
        funext j
        have h := congrFun (congrFun (unitary_transpose_mul hAB_herm.eigenvectorUnitary) j) i
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        change (hAB_herm.eigenvectorUnitary.1ᵀ *ᵥ v) j = Pi.single (M := fun _ => ℝ) i (1 : ℝ) j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, v] at h ⊢
        simpa [eq_comm] using h
      have hspec := congrArg (fun M : Matrix (n × m) (n × m) ℝ => M.mulVec v) (spectral_eq_conj_diag hAB_herm)
      rw [hspec, hstep]
      funext r
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply, v, mul_comm]
    have hzero_mat : (A - B) * A + B * (A - B) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hA_sq, hB_sq]; abel
    have hq : dotProduct v (((A - B) * A + B * (A - B)).mulVec v) = 0 := by
      rw [hzero_mat, Matrix.zero_mulVec, dotProduct_zero]
    have hq2 : dotProduct v (((A - B) * A + B * (A - B)).mulVec v) =
        hAB_herm.eigenvalues i * (dotProduct v (A.mulVec v) + dotProduct v (B.mulVec v)) := by
      rw [Matrix.add_mulVec, dotProduct_add]
      have ht1 : dotProduct v (((A - B) * A).mulVec v) =
          hAB_herm.eigenvalues i * dotProduct v (A.mulVec v) := by
        have hsym : ∀ w : (n × m) → ℝ,
            dotProduct v ((A - B).mulVec w) = dotProduct ((A - B).mulVec v) w := by
          intro w
          have hT : (A - B)ᵀ = A - B := hAB_herm
          simp only [dotProduct, Matrix.mulVec]
          trans ∑ r, ∑ s, v r * (A - B) r s * w s
          · refine Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by
              have hrs : (A - B) r s = (A - B) s r := by
                have := congrFun (congrFun hT s) r; simpa [Matrix.transpose_apply] using this
              rw [hrs]; ring
        rw [← Matrix.mulVec_mulVec, hsym (A.mulVec v), heig, smul_dotProduct, smul_eq_mul]
      have ht2 : dotProduct v ((B * (A - B)).mulVec v) =
          hAB_herm.eigenvalues i * dotProduct v (B.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [ht1, ht2]; ring
    rw [hq2] at hq
    have hpos_sum : 0 < dotProduct v (A.mulVec v) + dotProduct v (B.mulVec v) := by
      exact add_pos (posDef_dotProduct_pos hA_pd hv_ne) (posDef_dotProduct_pos hB_pd hv_ne)
    exact (mul_eq_zero.mp hq).resolve_right hpos_sum.ne'
  have hsub0 : A - B = 0 := by
    have hdiag0 : Matrix.diagonal hAB_herm.eigenvalues = 0 := by
      ext r s; by_cases h : r = s <;> simp [h, hev0]
    rw [spectral_eq_conj_diag hAB_herm, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hsub0

/-- Key tensor identity: `G_{F ⊗ G}(H1 ⊗ H2) = G_F(H1) ⊗ I + I ⊗ G_G(H2)`. -/
lemma grad_tensor (F : RFil n) (G : RFil m)
    {H1 : Matrix n n ℝ} {H2 : Matrix m m ℝ} (h1 : H1.PosDef) (h2 : H2.PosDef) :
    (F.tensor G).grad (kronMat_posDef h1 h2) =
      kronMat (F.grad h1) 1 + kronMat 1 (G.grad h2) := by
  obtain ⟨B1, hB1_orth, hB1_ad⟩ := F.exists_adapted_orthMat h1
  obtain ⟨B2, hB2_orth, hB2_ad⟩ := G.exists_adapted_orthMat h2
  let N := Fintype.card n
  let M := Fintype.card m
  let rawWt : Fin N × Fin M → ℝ := fun p => F.wt p.1 + G.wt p.2
  let eProd : Fin (Fintype.card (n × m)) ≃ Fin N × Fin M :=
    (finCongr (Fintype.card_prod n m)).trans finProdFinEquiv.symm
  let σ := Tuple.sort (rawWt ∘ eProd)
  let e : Fin (Fintype.card (n × m)) ≃ Fin N × Fin M := σ.trans eProd
  let B : Matrix (n × m) (Fin (Fintype.card (n × m))) ℝ :=
    fun p k => B1 p.1 (e k).1 * B2 p.2 (e k).2
  have hB_orth : Bᵀ * B = 1 := by
    ext k1 k2
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hsplit : ∑ i : n, ∑ j : m, Bᵀ k1 (i, j) * B (i, j) k2 =
        (∑ i : n, B1ᵀ (e k1).1 i * B1 i (e k2).1) * (∑ j : m, B2ᵀ (e k1).2 j * B2 j (e k2).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.transpose_apply, Matrix.transpose_apply, Matrix.transpose_apply]
        dsimp only [B]; ring
    rw [hsplit]
    have h1e := congrFun (congrFun hB1_orth (e k1).1) (e k2).1
    have h2e := congrFun (congrFun hB2_orth (e k1).2) (e k2).2
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1e h2e
    rw [h1e, h2e]
    by_cases hk : k1 = k2
    · subst hk; simp
    · have hne : e k1 ≠ e k2 := fun h => hk (e.injective h)
      by_cases h1eq : (e k1).1 = (e k2).1
      · have h2ne : (e k1).2 ≠ (e k2).2 := fun h2eq => hne (Prod.ext h1eq h2eq)
        simp [hk, h1eq, h2ne]
      · simp [hk, h1eq]
  have hB_ad : ∀ k : Fin (Fintype.card (n × m)),
      ((F.tensor G).sub ((F.tensor G).wt k)).map (posDefSqrt (kronMat_posDef h1 h2)).mulVecLin =
        Submodule.span ℝ {v : (n × m) → ℝ | ∃ j, (F.tensor G).wt k ≤ (F.tensor G).wt j ∧ (fun p => B p j) = v} := by
    intro k
    rw [posDefSqrt_kronMat h1 h2, tensor_sub]
    have hwt_eq : ∀ j, (F.tensor G).wt j = F.wt (e j).1 + G.wt (e j).2 := fun _ => rfl
    have hkv_mul : ∀ (u : n → ℝ) (v : m → ℝ),
        (kronMat (posDefSqrt h1) (posDefSqrt h2)).mulVec (kronVec u v) =
          kronVec ((posDefSqrt h1).mulVec u) ((posDefSqrt h2).mulVec v) := by
      intro u v; funext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, kronMat, kronVec, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hS1 : Submodule.span ℝ {v : (n × m) → ℝ | ∃ j, (F.tensor G).wt k ≤ (F.tensor G).wt j ∧ (fun p => B p j) = v} =
        Submodule.span ℝ {v : (n × m) → ℝ | ∃ a b, (F.tensor G).wt k ≤ F.wt a + G.wt b ∧
          kronVec (fun i => B1 i a) (fun j => B2 j b) = v} := by
      congr 1; ext v; simp only [Set.mem_setOf_eq, hwt_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨(e j).1, (e j).2, hj, rfl⟩
      · rintro ⟨a, b, hab, rfl⟩; exact ⟨e.symm (a, b), by simpa using hab, by funext p; simp [B, kronVec]⟩
    rw [hS1, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      rw [Matrix.mulVecLin_apply, hkv_mul]
      have ha : (posDefSqrt h1).mulVec (F.basis a) ∈
          Submodule.span ℝ {v : n → ℝ | ∃ a', F.wt a ≤ F.wt a' ∧ (fun i => B1 i a') = v} := by
        rw [← hB1_ad a]
        exact ⟨F.basis a, Submodule.subset_span ⟨a, le_rfl, rfl⟩, rfl⟩
      have hb : (posDefSqrt h2).mulVec (G.basis b) ∈
          Submodule.span ℝ {v : m → ℝ | ∃ b', G.wt b ≤ G.wt b' ∧ (fun j => B2 j b') = v} := by
        rw [← hB2_ad b]
        exact ⟨G.basis b, Submodule.subset_span ⟨b, le_rfl, rfl⟩, rfl⟩
      -- Expand ha and hb by span_induction
      refine Submodule.span_induction ?_
        (by
          have hz : kronVec (0 : n → ℝ) ((posDefSqrt h2).mulVec (G.basis b)) = 0 := by
            funext p; simp [kronVec]
          rw [hz]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy => by
          have : kronVec (x + y) ((posDefSqrt h2).mulVec (G.basis b)) =
              kronVec x ((posDefSqrt h2).mulVec (G.basis b)) +
              kronVec y ((posDefSqrt h2).mulVec (G.basis b)) := by funext p; simp [kronVec, add_mul]
          rw [this]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by
          have : kronVec (c • x) ((posDefSqrt h2).mulVec (G.basis b)) =
              c • kronVec x ((posDefSqrt h2).mulVec (G.basis b)) := by funext p; simp [kronVec, mul_assoc]
          rw [this]; exact Submodule.smul_mem _ c hx) ha
      rintro _ ⟨a', ha', rfl⟩
      refine Submodule.span_induction ?_
        (by
          have hz : kronVec (fun i => B1 i a') (0 : m → ℝ) = 0 := by
            funext p; simp [kronVec]
          rw [hz]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy => by
          have : kronVec (fun i => B1 i a') (x + y) =
              kronVec (fun i => B1 i a') x + kronVec (fun i => B1 i a') y := by funext p; simp [kronVec, mul_add]
          rw [this]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by
          have : kronVec (fun i => B1 i a') (c • x) =
              c • kronVec (fun i => B1 i a') x := by funext p; simp [kronVec]; ring
          rw [this]; exact Submodule.smul_mem _ c hx) hb
      rintro _ ⟨b', hb', rfl⟩
      exact Submodule.subset_span ⟨a', b', by linarith, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨a, b, hab, rfl⟩
      have ha : (fun i => B1 i a) ∈ (F.sub (F.wt a)).map (posDefSqrt h1).mulVecLin := by
        rw [hB1_ad a]; exact Submodule.subset_span ⟨a, le_rfl, rfl⟩
      have hb : (fun j => B2 j b) ∈ (G.sub (G.wt b)).map (posDefSqrt h2).mulVecLin := by
        rw [hB2_ad b]; exact Submodule.subset_span ⟨b, le_rfl, rfl⟩
      obtain ⟨u, hu, hueq⟩ := ha
      obtain ⟨v, hv, hveq⟩ := hb
      rw [← hueq, ← hveq]
      change kronVec ((posDefSqrt h1).mulVec u) ((posDefSqrt h2).mulVec v) ∈ _
      rw [← hkv_mul]
      have huv : kronVec u v ∈ Submodule.span ℝ {w : (n × m) → ℝ | ∃ a' b',
          (F.tensor G).wt k ≤ F.wt a' + G.wt b' ∧ kronVec (F.basis a') (G.basis b') = w} := by
        refine Submodule.span_induction ?_
          (by
            have hz : kronVec (0 : n → ℝ) v = 0 := by funext p; simp [kronVec]
            rw [hz]; exact Submodule.zero_mem _)
          (fun x y _ _ hx hy => by
            have : kronVec (x + y) v = kronVec x v + kronVec y v := by funext p; simp [kronVec, add_mul]
            rw [this]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx => by
            have : kronVec (c • x) v = c • kronVec x v := by funext p; simp [kronVec, mul_assoc]
            rw [this]; exact Submodule.smul_mem _ c hx) hu
        rintro _ ⟨a', ha', rfl⟩
        refine Submodule.span_induction ?_
          (by
            have hz : kronVec (F.basis a') (0 : m → ℝ) = 0 := by funext p; simp [kronVec]
            rw [hz]; exact Submodule.zero_mem _)
          (fun x y _ _ hx hy => by
            have : kronVec (F.basis a') (x + y) = kronVec (F.basis a') x + kronVec (F.basis a') y := by
              funext p; simp [kronVec, mul_add]
            rw [this]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx => by
            have : kronVec (F.basis a') (c • x) = c • kronVec (F.basis a') x := by funext p; simp [kronVec]; ring
            rw [this]; exact Submodule.smul_mem _ c hx) hv
        rintro _ ⟨b', hb', rfl⟩
        exact Submodule.subset_span ⟨a', b', by linarith, rfl⟩
      have : (kronMat (posDefSqrt h1) (posDefSqrt h2)).mulVecLin (kronVec u v) ∈
          (Submodule.span ℝ {w : (n × m) → ℝ | ∃ a' b',
            (F.tensor G).wt k ≤ F.wt a' + G.wt b' ∧ kronVec (F.basis a') (G.basis b') = w}).map
            (kronMat (posDefSqrt h1) (posDefSqrt h2)).mulVecLin :=
        Submodule.mem_map_of_mem huv
      rwa [Submodule.map_span] at this
  rw [(F.tensor G).grad_eq_sum_rankOne (kronMat_posDef h1 h2) B hB_orth hB_ad,
      F.grad_eq_sum_rankOne h1 B1 hB1_orth hB1_ad,
      G.grad_eq_sum_rankOne h2 B2 hB2_orth hB2_ad]
  have hB1B1T : B1 * B1ᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one B1 hB1_orth
  have hB2B2T : B2 * B2ᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one B2 hB2_orth
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.add_apply, kronMat]
  -- Evaluate LHS by summing over k via Equiv e
  have hL : ∑ x : Fin (Fintype.card (n × m)),
      (∑ x_1 : Fin (Fintype.card (n × m)), B (i1, i2) x_1 * if x_1 = x then (F.tensor G).wt x_1 else 0) * B (j1, j2) x =
      ∑ p : Fin N × Fin M, (F.wt p.1 + G.wt p.2) * (B1 i1 p.1 * B1 j1 p.1) * (B2 i2 p.2 * B2 j2 p.2) := by
    have hinner : ∀ x : Fin (Fintype.card (n × m)),
        (∑ x_1 : Fin (Fintype.card (n × m)), B (i1, i2) x_1 * if x_1 = x then (F.tensor G).wt x_1 else 0) * B (j1, j2) x =
        ((F.tensor G).wt x) * (B1 i1 (e x).1 * B1 j1 (e x).1) * (B2 i2 (e x).2 * B2 j2 (e x).2) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [if_true, B]; ring
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ x)).elim
    simp_rw [hinner]
    exact Equiv.sum_comp e (fun p => (F.wt p.1 + G.wt p.2) * (B1 i1 p.1 * B1 j1 p.1) * (B2 i2 p.2 * B2 j2 p.2))
  have hR1 : (∑ x : Fin N, (∑ x_1 : Fin N, B1 i1 x_1 * if x_1 = x then F.wt x_1 else 0) * B1 j1 x) *
      (1 : Matrix m m ℝ) i2 j2 =
      ∑ a : Fin N, ∑ b : Fin M, F.wt a * (B1 i1 a * B1 j1 a) * (B2 i2 b * B2 j2 b) := by
    have h2 : (1 : Matrix m m ℝ) i2 j2 = ∑ b : Fin M, B2 i2 b * B2 j2 b := by
      have := congrFun (congrFun hB2B2T i2) j2
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this.symm
    rw [h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp only [ite_true]; ring
    · intro a' _ ha'; simp [ha']
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hR2 : (1 : Matrix n n ℝ) i1 j1 *
      (∑ x : Fin M, (∑ x_1 : Fin M, B2 i2 x_1 * if x_1 = x then G.wt x_1 else 0) * B2 j2 x) =
      ∑ a : Fin N, ∑ b : Fin M, G.wt b * (B1 i1 a * B1 j1 a) * (B2 i2 b * B2 j2 b) := by
    have h1' : (1 : Matrix n n ℝ) i1 j1 = ∑ a : Fin N, B1 i1 a * B1 j1 a := by
      have := congrFun (congrFun hB1B1T i1) j1
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this.symm
    rw [h1', Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [ite_true]; ring
    · intro b' _ hb'; simp [hb']
    · intro h; exact (h (Finset.mem_univ b)).elim
  rw [hL, hR1, hR2, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

end RFil

end KempfNess

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
