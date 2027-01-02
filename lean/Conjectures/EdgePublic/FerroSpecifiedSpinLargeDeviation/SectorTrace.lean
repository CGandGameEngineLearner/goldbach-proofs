import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MatrixTools
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.QuantumEntropy
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.HighBeta
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SpinOps

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix
open Conjectures.EdgePublic.FerroThermalTraceUniformBound
open Conjectures.EdgePublic.FerroThermalPressureLimits

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section SectorTrace

lemma toEucCLM_hermFuncC_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) {v : EuclideanSpace ℂ n} {μ : ℝ}
    (hv : toEucCLM A v = (μ : ℂ) • v) :
    toEucCLM (hermFuncC hA f) v = f μ • v := by
  have heig : ∀ j : n, toEucCLM (hermFuncC hA (fun x => star (f x))) (hA.eigenvectorBasis j) =
      star (f (hA.eigenvalues j)) • hA.eigenvectorBasis j := fun j => by
    ext a
    exact congr_fun (hermFuncC_mulVec_eigenvectorBasis hA (fun x => star (f x)) j) a
  have hinner : ∀ j : n, inner ℂ (hA.eigenvectorBasis j) (toEucCLM (hermFuncC hA f) v) =
      inner ℂ (hA.eigenvectorBasis j) (f μ • v) := fun j => by
    rw [← inner_toEucCLM_adjoint, hermFuncC_conjTranspose, heig j, inner_smul_left,
      ← Complex.star_def, star_star, inner_smul_right]
    by_cases h0 : inner ℂ (hA.eigenvectorBasis j) v = 0
    · simp [h0]
    · have hlam : (hA.eigenvalues j : ℂ) * inner ℂ (hA.eigenvectorBasis j) v =
          (μ : ℂ) * inner ℂ (hA.eigenvectorBasis j) v := by
        calc (hA.eigenvalues j : ℂ) * inner ℂ (hA.eigenvectorBasis j) v
            = inner ℂ ((hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j) v := by
                rw [inner_smul_left, Complex.conj_ofReal]
          _ = inner ℂ (toEucCLM A (hA.eigenvectorBasis j)) v := by rw [toEucCLM_eigenvector hA j]
          _ = inner ℂ (hA.eigenvectorBasis j) (toEucCLM A v) := by
                rw [← inner_toEucCLM_adjoint, hA.eq]
          _ = (μ : ℂ) * inner ℂ (hA.eigenvectorBasis j) v := by rw [hv, inner_smul_right]
      have hμeq : hA.eigenvalues j = μ := Complex.ofReal_injective (mul_right_cancel₀ h0 hlam)
      rw [hμeq]
  rw [(hA.eigenvectorBasis.sum_repr' (toEucCLM (hermFuncC hA f) v)).symm,
      (hA.eigenvectorBasis.sum_repr' (f μ • v)).symm]
  exact Finset.sum_congr rfl fun j _ => by rw [hinner j]

noncomputable def jVal (l p : ℕ) : ℝ := (V l : ℝ) / 2 - (p : ℝ)

noncomputable def casEig (l p : ℕ) : ℝ := jVal l p * (jVal l p + 1)

noncomputable def casBVal (l p : ℕ) : ℝ := (1 / 2 : ℝ) * (p : ℝ) * ((V l : ℝ) + 1 - (p : ℝ))

lemma casEig_inj {l p₁ p₂ : ℕ} (h1 : 2 * p₁ ≤ V l) (h2 : 2 * p₂ ≤ V l)
    (heq : casEig l p₁ = casEig l p₂) : p₁ = p₂ := by
  have hj1 : 0 ≤ jVal l p₁ := by
    unfold jVal
    have : (2 * p₁ : ℝ) ≤ (V l : ℝ) := by exact_mod_cast h1
    linarith
  have hj2 : 0 ≤ jVal l p₂ := by
    unfold jVal
    have : (2 * p₂ : ℝ) ≤ (V l : ℝ) := by exact_mod_cast h2
    linarith
  have hfac : (jVal l p₁ - jVal l p₂) * (jVal l p₁ + jVal l p₂ + 1) = 0 := by
    unfold casEig at heq; linarith
  have hpos : 0 < jVal l p₁ + jVal l p₂ + 1 := by linarith
  have hj : jVal l p₁ = jVal l p₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  unfold jVal at hj
  have hp : (p₁ : ℝ) = (p₂ : ℝ) := by linarith
  exact Nat.cast_injective hp

lemma casBVal_eq_casEig (l p : ℕ) :
    (V l : ℝ) / 2 * ((V l : ℝ) / 2 + 1) - 2 * casBVal l p = casEig l p := by
  unfold casBVal casEig jVal; ring

lemma casBVal_inj {l p₁ p₂ : ℕ} (h1 : 2 * p₁ ≤ V l) (h2 : 2 * p₂ ≤ V l)
    (heq : casBVal l p₁ = casBVal l p₂) : p₁ = p₂ :=
  casEig_inj h1 h2 (by rw [← casBVal_eq_casEig, ← casBVal_eq_casEig, heq])

noncomputable def P_sec (l p : ℕ) : Mat l :=
  hermFunc (L_sq_herm l) (fun x => if x = casEig l p then 1 else 0)

lemma P_sec_herm (l p : ℕ) : (P_sec l p).IsHermitian :=
  hermFunc_isHermitian (L_sq_herm l) _

lemma P_sec_idemp (l p : ℕ) : P_sec l p * P_sec l p = P_sec l p := by
  unfold P_sec hermFunc
  rw [hermFuncC_mul]
  refine hermFuncC_congr (L_sq_herm l) fun i => ?_
  dsimp only
  split_ifs <;> simp

lemma P_sec_psd (l p : ℕ) : (P_sec l p).PosSemidef := by
  have heq : P_sec l p = (P_sec l p)ᴴ * P_sec l p := by
    rw [(P_sec_herm l p).eq, P_sec_idemp]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma P_sec_orth {l p₁ p₂ : ℕ} (h1 : 2 * p₁ ≤ V l) (h2 : 2 * p₂ ≤ V l) (hne : p₁ ≠ p₂) :
    P_sec l p₁ * P_sec l p₂ = 0 := by
  unfold P_sec hermFunc
  rw [hermFuncC_mul]
  have hzero : hermFuncC (L_sq_herm l) (fun _ => (0 : ℂ)) = 0 := by
    unfold hermFuncC
    have hd : Matrix.diagonal (fun _ : Cfg l => (0 : ℂ)) = 0 := by
      ext η ζ; simp [Matrix.diagonal_apply]
    rw [hd, map_zero]
  rw [← hzero]
  have hne_val : casEig l p₁ ≠ casEig l p₂ := fun h => hne (casEig_inj h1 h2 h)
  refine hermFuncC_congr (L_sq_herm l) fun i => ?_
  dsimp only
  by_cases ha : (L_sq_herm l).eigenvalues i = casEig l p₁
  · simp [ha, hne_val]
  · simp [ha]

lemma P_sec_comm_H_R (l p : ℕ) : P_sec l p * H_R l = H_R l * P_sec l p :=
  hermFuncC_commute_of_commute (L_sq_herm l)
    (fun x => ((if x = casEig l p then (1 : ℝ) else 0 : ℝ) : ℂ)) (H_R_comm_L_sq l).symm

lemma P_sec_comm_L_op (l p : ℕ) (a : Fin 3) : P_sec l p * L_op l a = L_op l a * P_sec l p :=
  hermFuncC_commute_of_commute (L_sq_herm l)
    (fun x => ((if x = casEig l p then (1 : ℝ) else 0 : ℝ) : ℂ)) (L_op_comm_L_sq l a).symm

lemma P_sec_mul_L_sq (l p : ℕ) : P_sec l p * L_sq l = (casEig l p : ℂ) • P_sec l p := by
  unfold P_sec hermFunc
  nth_rw 2 [← hermFuncC_id (L_sq_herm l)]
  rw [hermFuncC_mul, hermFuncC_smul]
  refine hermFuncC_congr (L_sq_herm l) fun i => ?_
  by_cases h : (L_sq_herm l).eigenvalues i = casEig l p
  · simp [h]
  · simp [h]

lemma L_sq_mul_P_sec (l p : ℕ) : L_sq l * P_sec l p = (casEig l p : ℂ) • P_sec l p := by
  have hc := congr_arg Matrix.conjTranspose (P_sec_mul_L_sq l p)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (L_sq_herm l).eq, (P_sec_herm l p).eq] at hc
  simpa using hc

noncomputable def embedC {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (fun i => (v.ofLp i : ℂ))

lemma inner_embedC {n : Type*} [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace ℝ n) :
    inner ℂ (embedC u) (embedC v) = (inner ℝ u v : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [embedC, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, star_trivial,
    Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]

lemma norm_embedC {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : ‖embedC v‖ = ‖v‖ := by
  have h1 : (inner ℂ (embedC v) (embedC v)).re = (inner ℝ v v : ℝ) := by
    rw [inner_embedC, Complex.ofReal_re]
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h1
  change ((‖embedC v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 at h1
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h1
  nlinarith [norm_nonneg (embedC v), norm_nonneg v]

lemma toEucCLM_map_embedC {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    toEucCLM (A.map Complex.ofReal) (embedC v) = embedC (WithLp.toLp 2 (A.mulVec v.ofLp)) := by
  ext i
  change ((A.map Complex.ofReal) *ᵥ (embedC v).ofLp) i = ((A.mulVec v.ofLp) i : ℂ)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, embedC, Complex.ofReal_sum, Complex.ofReal_mul]

noncomputable def casLin (l : ℕ) :
    EuclideanSpace ℝ (univX l → Bool) →ₗ[ℝ] EuclideanSpace ℝ (univX l → Bool) where
  toFun v := WithLp.toLp 2 (casimirB (univX l) v.ofLp)
  map_add' u v := by ext η; exact congr_fun (casimirB_add (univX l) u.ofLp v.ofLp) η
  map_smul' c v := by ext η; exact congr_fun (casimirB_smul (univX l) c v.ofLp) η

noncomputable def casSub (l q : ℕ) : Submodule ℝ (EuclideanSpace ℝ (univX l → Bool)) :=
  LinearMap.ker (casLin l - casBVal l q • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (univX l → Bool)))

lemma mem_casSub_iff (l q : ℕ) (v : EuclideanSpace ℝ (univX l → Bool)) :
    v ∈ casSub l q ↔ casimirB (univX l) v.ofLp = casBVal l q • v.ofLp := by
  change (casLin l - casBVal l q • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (univX l → Bool))) v = 0 ↔ _
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h; exact congr_arg WithLp.ofLp h
  · intro h; ext η; exact congr_fun h η

lemma casSub_orth {l q₁ q₂ : ℕ} (h1 : 2 * q₁ ≤ V l) (h2 : 2 * q₂ ≤ V l) (hne : q₁ ≠ q₂)
    {u v : EuclideanSpace ℝ (univX l → Bool)} (hu : u ∈ casSub l q₁) (hv : v ∈ casSub l q₂) :
    inner ℝ u v = 0 := by
  have hsym := casimirB_symm (univX l) u.ofLp v.ofLp
  rw [(mem_casSub_iff l q₁ u).mp hu, (mem_casSub_iff l q₂ v).mp hv,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsym
  have hdot : dotProduct u.ofLp v.ofLp = inner ℝ u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  rw [hdot] at hsym
  have hne_val : casBVal l q₁ ≠ casBVal l q₂ := fun heq => hne (casBVal_inj h1 h2 heq)
  have hfac : (casBVal l q₂ - casBVal l q₁) * inner ℝ u v = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne_val.symm)

lemma card_univX (l : ℕ) : (univX l).card = V l := by
  rw [Finset.card_univ]
  exact card_ferroX l

lemma hwSub_le_casSub (l q : ℕ) : hwSub (univX l) q ≤ casSub l q := by
  intro v hv
  rw [mem_casSub_iff]
  have hcas := casimirB_eq_spin_ops (univX l) v.ofLp
  have hcomm := sPlus_sMinus_comm (univX l) v.ofLp
  have hsp0 : sPlus (univX l) v.ofLp = 0 := hv.2
  have hsz : sZ (univX l) v.ofLp = (((V l : ℝ) / 2) - (q : ℝ)) • v.ofLp := by
    simpa [card_univX] using sZ_eq_on_secSub hv.1
  have hmp0 : sMinus (univX l) (sPlus (univX l) v.ofLp) = 0 := by rw [hsp0, sMinus_zero]
  have hpm : sPlus (univX l) (sMinus (univX l) v.ofLp) = ((V l : ℝ) - 2 * (q : ℝ)) • v.ofLp := by
    rw [hmp0, sub_zero, hsz, smul_smul] at hcomm
    rw [hcomm]; congr 1; ring
  have hzz : sZ (univX l) (sZ (univX l) v.ofLp) = ((((V l : ℝ) / 2) - (q : ℝ)) ^ 2) • v.ofLp := by
    rw [hsz, sZ_smul, hsz, smul_smul]; congr 1; ring
  rw [hcas, hpm, hmp0, add_zero, hzz, card_univX]
  ext η
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, casBVal]
  ring

lemma casimirB_comm_sMinus (l : ℕ) (f : (univX l → Bool) → ℝ) :
    casimirB (univX l) (sMinus (univX l) f) = sMinus (univX l) (casimirB (univX l) f) := by
  have hterm : ∀ x y : univX l,
      (fun η => sMinus (univX l) f η - sMinus (univX l) f (η ∘ Equiv.swap x y)) =
      sMinus (univX l) (fun η => f η - f (η ∘ Equiv.swap x y)) := fun x y => by
    have hp := permMatB_swap_comm_sMinus (univX l) x y f
    have hpm : ∀ g : (univX l → Bool) → ℝ, (permMatB (univX l) (Equiv.swap x y)).mulVec g =
        fun η => g (η ∘ Equiv.swap x y) := fun g => by
      ext η; rw [permMatB_mulVec, Equiv.symm_swap]
    rw [hpm, hpm] at hp
    have hsub : (fun η => f η - f (η ∘ Equiv.swap x y)) =
        f + (-1 : ℝ) • (fun η => f (η ∘ Equiv.swap x y)) := by ext η; simp [sub_eq_add_neg]
    rw [hsub, sMinus_add, sMinus_smul, hp]
    ext η; simp [sub_eq_add_neg]
  have hsum : casimirB (univX l) f =
      (1 / 4 : ℝ) • ∑ x : univX l, ∑ y : univX l, (fun η => f η - f (η ∘ Equiv.swap x y)) := by
    ext η; simp [casimirB]
  have hsum' : casimirB (univX l) (sMinus (univX l) f) =
      (1 / 4 : ℝ) • ∑ x : univX l, ∑ y : univX l,
        (fun η => sMinus (univX l) f η - sMinus (univX l) f (η ∘ Equiv.swap x y)) := by
    ext η; simp [casimirB]
  rw [hsum, hsum', sMinus_smul, sMinus_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sMinus_sum]
  exact Finset.sum_congr rfl fun y _ => hterm x y

lemma sMinus_preserves_casSub (l q : ℕ) {v : EuclideanSpace ℝ (univX l → Bool)}
    (hv : v ∈ casSub l q) : WithLp.toLp 2 (sMinus (univX l) v.ofLp) ∈ casSub l q := by
  rw [mem_casSub_iff] at hv ⊢
  change casimirB (univX l) (sMinus (univX l) v.ofLp) = casBVal l q • sMinus (univX l) v.ofLp
  rw [casimirB_comm_sMinus, hv, sMinus_smul]

lemma casimirB_comm_permMatB (l : ℕ) (σ : Equiv.Perm (univX l)) (f : (univX l → Bool) → ℝ) :
    casimirB (univX l) ((permMatB (univX l) σ).mulVec f) =
      (permMatB (univX l) σ).mulVec (casimirB (univX l) f) := by
  ext η
  simp only [casimirB, permMatB_mulVec]
  congr 1
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  have hcomp : (η ∘ Equiv.swap x y) ∘ σ.symm = (η ∘ σ.symm) ∘ Equiv.swap (σ x) (σ y) := by
    ext z
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    by_cases hz1 : σ.symm z = x
    · have hz1' : z = σ x := by rw [← hz1, Equiv.apply_symm_apply]
      simp [hz1, hz1']
    · have hz1' : z ≠ σ x := fun h => hz1 (by rw [h, Equiv.symm_apply_apply])
      by_cases hz2 : σ.symm z = y
      · have hz2' : z = σ y := by rw [← hz2, Equiv.apply_symm_apply]
        have hyx : y ≠ x := fun h => hz1 (hz2.trans h)
        have hsyx : σ y ≠ σ x := fun h => hyx (σ.injective h)
        simp [hz1, hz1', hz2, hz2', hyx, hsyx]
      · have hz2' : z ≠ σ y := fun h => hz2 (by rw [h, Equiv.symm_apply_apply])
        simp [hz1, hz1', hz2, hz2']
  rw [hcomp]

lemma casimirB_comm_graphHB (l : ℕ) (f : (univX l → Bool) → ℝ) :
    casimirB (univX l) ((graphHB (univX l) (univEdges l)).mulVec f) =
      (graphHB (univX l) (univEdges l)).mulVec (casimirB (univX l) f) := by
  have hedge : ∀ x y : univX l,
      casimirB (univX l) ((edgeHB (univX l) x y).mulVec f) =
      (edgeHB (univX l) x y).mulVec (casimirB (univX l) f) := fun x y => by
    unfold edgeHB
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, casimirB_smul,
      show f - (permMatB (univX l) (Equiv.swap x y)).mulVec f =
        f + (-1 : ℝ) • (permMatB (univX l) (Equiv.swap x y)).mulVec f by ext; simp [sub_eq_add_neg],
      casimirB_add, casimirB_smul, casimirB_comm_permMatB]
    ext η; simp [sub_eq_add_neg]
  have hsum_cas : ∀ (s : Finset (univX l × univX l)) (g : (univX l × univX l) → (univX l → Bool) → ℝ),
      casimirB (univX l) (∑ i ∈ s, g i) = ∑ i ∈ s, casimirB (univX l) (g i) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => ext η; simp [casimirB]
    | cons a s ha ih => rw [Finset.sum_cons, casimirB_add, ih, Finset.sum_cons]
  unfold graphHB
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, hsum_cas]
  exact Finset.sum_congr rfl fun e _ => hedge e.1 e.2

lemma graphHB_preserves_casSub (l q : ℕ) {v : EuclideanSpace ℝ (univX l → Bool)}
    (hv : v ∈ casSub l q) :
    WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec v.ofLp) ∈ casSub l q := by
  rw [mem_casSub_iff] at hv ⊢
  change casimirB (univX l) ((graphHB (univX l) (univEdges l)).mulVec v.ofLp) =
    casBVal l q • (graphHB (univX l) (univEdges l)).mulVec v.ofLp
  rw [casimirB_comm_graphHB, hv, Matrix.mulVec_smul]

noncomputable def towerSub (l p q : ℕ) : Submodule ℝ (EuclideanSpace ℝ (univX l → Bool)) :=
  secSub (univX l) p ⊓ casSub l q

lemma graphHB_preserves_towerSub (l p q : ℕ) {v : EuclideanSpace ℝ (univX l → Bool)}
    (hv : v ∈ towerSub l p q) :
    WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec v.ofLp) ∈ towerSub l p q :=
  ⟨graphHB_preserves_secSub (univX l) (univEdges l) p hv.1, graphHB_preserves_casSub l q hv.2⟩

lemma secSub_orth {l p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) {u v : EuclideanSpace ℝ (univX l → Bool)}
    (hu : u ∈ secSub (univX l) p₁) (hv : v ∈ secSub (univX l) p₂) :
    inner ℝ u v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_eq_zero fun η _ => ?_
  simp only [star_trivial]
  by_cases h1 : downCount (univX l) η = p₁
  · have h2 : downCount (univX l) η ≠ p₂ := fun h2 => hne (h1.symm.trans h2)
    rw [hv η h2, zero_mul]
  · rw [hu η h1, mul_zero]

lemma subTrace_congr_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ n)}
    (h : U₁ = U₂)
    (hi1 : ∀ v ∈ U₁, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₁)
    (hi2 : ∀ v ∈ U₂, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₂) (t : ℝ) :
    subTrace H hH U₁ hi1 t = subTrace H hH U₂ hi2 t := by
  subst h; rfl

lemma subTrace_eq_of_isometry {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian)
    {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ n)}
    (hi1 : ∀ v ∈ U₁, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₁)
    (hi2 : ∀ v ∈ U₂, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₂)
    (e : U₁ ≃ₗᵢ[ℝ] U₂)
    (hcomm : ∀ u : U₁, (e (restrictMat H U₁ hi1 u)).1 = WithLp.toLp 2 (H.mulVec (e u).1.ofLp))
    (t : ℝ) :
    subTrace H hH U₂ hi2 t = subTrace H hH U₁ hi1 t := by
  have hT1 := restrictMat_isSymmetric hH U₁ hi1
  let b1 := hT1.eigenvectorBasis rfl
  let ev1 := hT1.eigenvalues rfl
  have hcard : Fintype.card (Fin (Module.finrank ℝ U₁)) = Module.finrank ℝ U₂ := by
    rw [Fintype.card_fin]
    exact e.toLinearEquiv.finrank_eq
  let vec : Fin (Module.finrank ℝ U₁) → U₂ := fun i => e (b1 i)
  have hvec_orth : Orthonormal ℝ vec := by
    constructor
    · intro i; dsimp only [vec]; rw [e.norm_map]; exact b1.orthonormal.1 i
    · intro i j hij; dsimp only [vec]; rw [e.inner_map_map]; exact b1.orthonormal.2 hij
  let b2 : OrthonormalBasis (Fin (Module.finrank ℝ U₁)) ℝ U₂ := mkONB vec hvec_orth hcard
  have hb2_pow : ∀ (k : ℕ) (u : U₁),
      ((H ^ k).mulVec (e u).1.ofLp) = (e (((restrictMat H U₁ hi1) ^ k) u)).1.ofLp := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih u]
      have hc := hcomm (((restrictMat H U₁ hi1) ^ k) u)
      have h1 := congr_arg WithLp.ofLp hc.symm
      rw [pow_succ', Module.End.mul_apply]
      exact h1
  have hpow_eq : ∀ (k : ℕ) (i : Fin (Module.finrank ℝ U₁)),
      dotProduct (b2 i).1.ofLp ((H ^ k).mulVec (b2 i).1.ofLp) = (ev1 i) ^ k := by
    intro k i
    have hb2i : b2 i = e (b1 i) := mkONB_apply vec hvec_orth hcard i
    rw [hb2i, hb2_pow k (b1 i)]
    have heigk : ((restrictMat H U₁ hi1) ^ k) (b1 i) = (ev1 i) ^ k • b1 i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hT1.apply_eigenvectorBasis rfl i,
          smul_smul]
        change (ev1 i ^ k * ev1 i) • b1 i = ev1 i ^ (k + 1) • b1 i
        rw [← pow_succ]
    rw [heigk, map_smul]
    have h1 : dotProduct (e (b1 i)).1.ofLp ((ev1 i ^ k • e (b1 i)).1.ofLp) =
        ev1 i ^ k * inner ℝ (e (b1 i)) (e (b1 i)) := by
      change dotProduct (e (b1 i)).1.ofLp ((ev1 i ^ k) • (e (b1 i)).1.ofLp) = _
      rw [dotProduct_smul, smul_eq_mul]
      refine congrArg (ev1 i ^ k * ·) ?_
      change dotProduct (e (b1 i)).1.ofLp (e (b1 i)).1.ofLp = inner ℝ (e (b1 i)).1 (e (b1 i)).1
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
    rw [h1, e.inner_map_map, real_inner_self_eq_norm_sq, b1.orthonormal.1 i, one_pow, mul_one]
  rw [subTrace_eq_tsum_basis H hH U₂ hi2 b2 t]
  unfold subTrace
  have hterm : ∀ k : ℕ, (-t) ^ k / (k.factorial : ℝ) *
      ∑ i : Fin (Module.finrank ℝ U₁), dotProduct (b2 i).1.ofLp ((H ^ k).mulVec (b2 i).1.ofLp) =
      ∑ i : Fin (Module.finrank ℝ U₁), (-t * ev1 i) ^ k / (k.factorial : ℝ) := fun k => by
    simp_rw [hpow_eq k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun i _ => Real.summable_pow_div_factorial _)]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma subTrace_finset_sup_of_orthogonal {n ι : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (s : Finset ι) (U : ι → Submodule ℝ (EuclideanSpace ℝ n))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, inner ℝ u v = 0)
    (hinv : ∀ i, ∀ v ∈ U i, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U i)
    (hinv_sup : ∀ v ∈ s.sup U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ s.sup U) (t : ℝ) :
    subTrace H hH (s.sup U) hinv_sup t =
      ∑ i ∈ s, subTrace H hH (U i) (hinv i) t := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    unfold subTrace
    have h0 : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ n)) = 0 := finrank_bot ℝ _
    rw [Finset.sum_eq_zero]
    intro i _
    exact (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim
  | cons a s ha ih =>
    have hinv_s_sup : ∀ v ∈ s.sup U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ s.sup U := by
      intro v hv
      have hsub : s.sup U ≤ Submodule.comap
          ({ toFun := fun w : EuclideanSpace ℝ n => WithLp.toLp 2 (H.mulVec w.ofLp)
             map_add' := fun x y => by ext k; simp [Matrix.mulVec_add]
             map_smul' := fun c x => by ext k; simp [Matrix.mulVec_smul] } :
            EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) (s.sup U) := by
        rw [Finset.sup_le_iff]
        intro i hi w hw
        exact Finset.le_sup (f := U) hi (hinv i w hw)
      exact hsub hv
    have horth_as : ∀ u ∈ U a, ∀ v ∈ s.sup U, inner ℝ u v = 0 := by
      intro u hu v hv
      have hle : s.sup U ≤ LinearMap.ker (innerSL ℝ u).toLinearMap := by
        rw [Finset.sup_le_iff]
        intro j hj w hw
        change inner ℝ u w = 0
        exact horth a (Finset.mem_cons_self a s) j (Finset.mem_cons_of_mem hj)
          (fun heq => ha (heq ▸ hj)) u hu w hw
      exact hle hv
    have hcons_eq : (Finset.cons a s ha).sup U = U a ⊔ s.sup U := Finset.sup_cons ha
    have hinv_join : ∀ v ∈ U a ⊔ s.sup U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U a ⊔ s.sup U := by
      rw [← hcons_eq]; exact hinv_sup
    rw [subTrace_congr_eq hH hcons_eq hinv_sup hinv_join t,
      subTrace_sup_of_orthogonal hH (U a) (s.sup U) horth_as
        (hinv a) hinv_s_sup hinv_join t,
      ih (fun i hi j hj => horth i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj)) hinv_s_sup,
      Finset.sum_cons]

lemma sPlus_sMinus_on_towerSub (l p q : ℕ) {v : EuclideanSpace ℝ (univX l → Bool)}
    (hv : v ∈ towerSub l p q) :
    sPlus (univX l) (sMinus (univX l) v.ofLp) =
      (((p : ℝ) + 1 - (q : ℝ)) * ((V l : ℝ) - (p : ℝ) - (q : ℝ))) • v.ofLp := by
  have hcas := casimirB_eq_spin_ops (univX l) v.ofLp
  have hcomm := sPlus_sMinus_comm (univX l) v.ofLp
  have hsz : sZ (univX l) v.ofLp = (((V l : ℝ) / 2) - (p : ℝ)) • v.ofLp := by
    simpa [card_univX] using sZ_eq_on_secSub hv.1
  have hzz : sZ (univX l) (sZ (univX l) v.ofLp) = ((((V l : ℝ) / 2) - (p : ℝ)) ^ 2) • v.ofLp := by
    rw [hsz, sZ_smul, hsz, smul_smul]; congr 1; ring
  have hcasv : casimirB (univX l) v.ofLp = casBVal l q • v.ofLp :=
    (mem_casSub_iff l q v).mp hv.2
  rw [hcasv, hzz, card_univX] at hcas
  rw [hsz] at hcomm
  ext η
  have hc1 := congr_fun hcas η
  have hc2 := congr_fun hcomm η
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, casBVal] at hc1 hc2 ⊢
  linarith

noncomputable def smLin (l : ℕ) :
    EuclideanSpace ℝ (univX l → Bool) →ₗ[ℝ] EuclideanSpace ℝ (univX l → Bool) where
  toFun v := WithLp.toLp 2 (sMinus (univX l) v.ofLp)
  map_add' u v := by ext η; exact congr_fun (sMinus_add (univX l) u.ofLp v.ofLp) η
  map_smul' c v := by ext η; exact congr_fun (sMinus_smul (univX l) c v.ofLp) η

lemma smLin_inner_towerSub {l p q : ℕ} {u v : EuclideanSpace ℝ (univX l → Bool)}
    (hu : u ∈ towerSub l p q) (hv : v ∈ towerSub l p q) :
    inner ℝ (smLin l u) (smLin l v) =
      (((p : ℝ) + 1 - (q : ℝ)) * ((V l : ℝ) - (p : ℝ) - (q : ℝ))) * inner ℝ u v := by
  have h1 : inner ℝ (smLin l u) (smLin l v) = dotProduct u.ofLp (sPlus (univX l) (sMinus (univX l) v.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change dotProduct (sMinus (univX l) v.ofLp) (sMinus (univX l) u.ofLp) = _
    rw [dotProduct_comm, ← dotProduct_sPlus_eq_sMinus]
  rw [h1, sPlus_sMinus_on_towerSub l p q hv, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp

lemma subTrace_map_smLin_towerSub {l p q : ℕ} (hq : q ≤ p) (hp : 2 * p < V l) (t : ℝ) :
    let U₁ := towerSub l p q
    let U₂ := U₁.map (smLin l)
    ∀ (hi2 : ∀ v ∈ U₂, WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec v.ofLp) ∈ U₂),
      subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _) U₂ hi2 t =
      subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _) U₁
        (fun _ hv => graphHB_preserves_towerSub l p q hv) t := by
  intro U₁ U₂ hi2
  set c : ℝ := ((p : ℝ) + 1 - (q : ℝ)) * ((V l : ℝ) - (p : ℝ) - (q : ℝ))
  have hc_pos : 0 < c := by
    have h1 : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hq
    have h2 : 2 * (p : ℝ) < (V l : ℝ) := by exact_mod_cast hp
    dsimp only [c]; nlinarith
  set s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc_pos.le
  have hnorm : ∀ u : U₁, ‖(s⁻¹ : ℝ) • smLin l u.1‖ = ‖u.1‖ := fun u => by
    have hsq : ‖(s⁻¹ : ℝ) • smLin l u.1‖ ^ 2 = ‖u.1‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow, hs_sq,
        ← real_inner_self_eq_norm_sq, smLin_inner_towerSub u.2 u.2, real_inner_self_eq_norm_sq]
      change c⁻¹ * (c * ‖u.1‖ ^ 2) = ‖u.1‖ ^ 2
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    nlinarith [norm_nonneg ((s⁻¹ : ℝ) • smLin l u.1), norm_nonneg u.1]
  let fLin : U₁ →ₗ[ℝ] U₂ :=
    { toFun := fun u => ⟨(s⁻¹ : ℝ) • smLin l u.1, U₂.smul_mem s⁻¹ ⟨u.1, u.2, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (by
        change (s⁻¹ : ℝ) • smLin l (u.1 + v.1) = (s⁻¹ : ℝ) • smLin l u.1 + (s⁻¹ : ℝ) • smLin l v.1
        rw [map_add, smul_add])
      map_smul' := fun r u => Subtype.ext (by
        change (s⁻¹ : ℝ) • smLin l (r • u.1) = r • ((s⁻¹ : ℝ) • smLin l u.1)
        rw [map_smul, smul_comm]) }
  have hbij : Function.Bijective fLin := by
    constructor
    · intro u v heq
      have h0 : (s⁻¹ : ℝ) • smLin l (u.1 - v.1) = 0 := by
        rw [map_sub, smul_sub, sub_eq_zero]
        exact congr_arg Subtype.val heq
      have hn : ‖u.1 - v.1‖ = 0 := by
        have h := hnorm ⟨u.1 - v.1, U₁.sub_mem u.2 v.2⟩
        rw [h0, norm_zero] at h; exact h.symm
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))
    · rintro ⟨w, u, hu, rfl⟩
      refine ⟨⟨s • u, U₁.smul_mem s hu⟩, Subtype.ext ?_⟩
      change (s⁻¹ : ℝ) • smLin l (s • u) = smLin l u
      rw [map_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  let e : U₁ ≃ₗᵢ[ℝ] U₂ :=
    { LinearEquiv.ofBijective fLin hbij with
      norm_map' := fun u => hnorm u }
  refine subTrace_eq_of_isometry (graphHB_isHermitian _ _) _ hi2 e ?_ t
  intro u
  ext η
  change ((s⁻¹ : ℝ) • smLin l (WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec u.1.ofLp))).ofLp η =
    ((graphHB (univX l) (univEdges l)).mulVec ((s⁻¹ : ℝ) • smLin l u.1).ofLp) η
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smLin, Matrix.mulVec_smul]
  congr 1
  exact congr_fun (graphHB_comm_sMinus (univX l) (univEdges l) u.1.ofLp) η

lemma secSub_succ_decomp (l p : ℕ) :
    secSub (univX l) (p + 1) = hwSub (univX l) (p + 1) ⊔ (secSub (univX l) p).map (smLin l) := by
  let U₁ := hwSub (univX l) (p + 1)
  let U₂ := (secSub (univX l) p).map (smLin l)
  have hU₁_le : U₁ ≤ secSub (univX l) (p + 1) := fun _ hv => hv.1
  have hU₂_le : U₂ ≤ secSub (univX l) (p + 1) := by
    rintro _ ⟨v, hv, rfl⟩; exact sMinus_mem_secSub hv
  refine le_antisymm ?_ (sup_le hU₁_le hU₂_le)
  intro w hw
  let w₂ : EuclideanSpace ℝ (univX l → Bool) := (Submodule.orthogonalProjection U₂ w).1
  let w₁ : EuclideanSpace ℝ (univX l → Bool) := w - w₂
  have hw₂_mem : w₂ ∈ U₂ := (Submodule.orthogonalProjection U₂ w).2
  have hw₁_sec : w₁ ∈ secSub (univX l) (p + 1) := (secSub (univX l) (p + 1)).sub_mem hw (hU₂_le hw₂_mem)
  have hw₁_ker : sPlus (univX l) w₁.ofLp = 0 := by
    have hsp_mem : WithLp.toLp 2 (sPlus (univX l) w₁.ofLp) ∈ secSub (univX l) p := sPlus_mem_secSub hw₁_sec
    have hinner0 : inner ℝ w₁ (smLin l (WithLp.toLp 2 (sPlus (univX l) w₁.ofLp))) = 0 := by
      have hor := Submodule.sub_starProjection_mem_orthogonal (K := U₂) w
      have hmem : smLin l (WithLp.toLp 2 (sPlus (univX l) w₁.ofLp)) ∈ U₂ := ⟨_, hsp_mem, rfl⟩
      rw [real_inner_comm]
      exact hor _ hmem
    have hnorm0 : ‖WithLp.toLp 2 (sPlus (univX l) w₁.ofLp)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [dotProduct_sPlus_eq_sMinus]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner0
      simp only [star_trivial] at hinner0
      exact hinner0
    have hz : WithLp.toLp 2 (sPlus (univX l) w₁.ofLp) = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (WithLp.toLp 2 (sPlus (univX l) w₁.ofLp))])
    exact congr_arg WithLp.ofLp hz
  have hsum : w = w₁ + w₂ := by simp [w₁]
  rw [hsum]
  exact Submodule.mem_sup.mpr ⟨w₁, ⟨hw₁_sec, hw₁_ker⟩, w₂, hw₂_mem, rfl⟩

lemma submodule_map_finset_sup {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (s : Finset ι) (U : ι → Submodule R M) :
    (s.sup U).map f = s.sup (fun i => (U i).map f) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sup_cons ha, Finset.sup_cons ha, Submodule.map_sup, ih]

lemma towerSub_decomp_half (l : ℕ) : ∀ p : ℕ, 2 * p ≤ V l →
    secSub (univX l) p = (Finset.range (p + 1)).sup (towerSub l p) ∧
    ∀ q ≤ p, ∀ t : ℝ,
      subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
        (towerSub l p q) (fun _ hv => graphHB_preserves_towerSub l p q hv) t =
      subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
        (hwSub (univX l) q) (fun _ hv => graphHB_preserves_hwSub _ _ q hv) t := by
  intro p
  induction p with
  | zero =>
    intro _
    have h0 : towerSub l 0 0 = secSub (univX l) 0 := by
      refine le_antisymm inf_le_left fun v hv => ⟨hv, hwSub_le_casSub l 0 ⟨hv, sPlus_mem_secSub_zero hv⟩⟩
    have hw0 : hwSub (univX l) 0 = secSub (univX l) 0 := by
      ext v; exact ⟨fun hv => hv.1, fun hv => ⟨hv, sPlus_mem_secSub_zero hv⟩⟩
    refine ⟨by simp [Finset.range_one, h0], fun q hq t => ?_⟩
    have hq0 : q = 0 := by omega
    subst hq0
    exact subTrace_congr_eq (graphHB_isHermitian _ _) (h0.trans hw0.symm) _ _ t
  | succ p ih =>
    intro hp1
    have hp : 2 * p ≤ V l := by omega
    have hplt : 2 * p < V l := by omega
    rcases ih hp with ⟨ih_sup, ih_tr⟩
    have hdecomp := secSub_succ_decomp l p
    rw [ih_sup, submodule_map_finset_sup] at hdecomp
    have hpiece_le : ∀ q ≤ p, (towerSub l p q).map (smLin l) ≤ towerSub l (p + 1) q := by
      intro q _
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨sMinus_mem_secSub hv.1, sMinus_preserves_casSub l q hv.2⟩
    have hhw_le : hwSub (univX l) (p + 1) ≤ towerSub l (p + 1) (p + 1) :=
      fun _ hv => ⟨hv.1, hwSub_le_casSub l (p + 1) hv⟩
    have hsup_eq : secSub (univX l) (p + 1) = (Finset.range (p + 2)).sup (towerSub l (p + 1)) := by
      refine le_antisymm ?_ (Finset.sup_le fun q _ => inf_le_left)
      rw [hdecomp]
      refine sup_le (hhw_le.trans (Finset.le_sup (Finset.mem_range.mpr (by omega)))) ?_
      rw [Finset.sup_le_iff]
      intro q hq
      have hqle : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      exact (hpiece_le q hqle).trans (Finset.le_sup (Finset.mem_range.mpr (by omega)))
    have hmem_decomp : ∀ (q₀ : ℕ), q₀ ≤ p + 1 →
        ∀ v ∈ towerSub l (p + 1) q₀,
        (q₀ = p + 1 → v ∈ hwSub (univX l) (p + 1)) ∧
        (q₀ ≤ p → v ∈ (towerSub l p q₀).map (smLin l)) := by
      intro q₀ hq₀ v hv
      have hv_in : v ∈ hwSub (univX l) (p + 1) ⊔
          (Finset.range (p + 1)).sup (fun q => (towerSub l p q).map (smLin l)) := by
        rw [← hdecomp]; exact hv.1
      rcases Submodule.mem_sup.mp hv_in with ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩
      have hsum_rep : ∀ (s : Finset ℕ) (U : ℕ → Submodule ℝ (EuclideanSpace ℝ (univX l → Bool))),
          ∀ w ∈ s.sup U, ∃ f : ℕ → EuclideanSpace ℝ (univX l → Bool),
            (∀ q ∈ s, f q ∈ U q) ∧ w = ∑ q ∈ s, f q := by
        intro s U
        induction s using Finset.cons_induction with
        | empty =>
          intro w hw
          simp only [Finset.sup_empty, Submodule.mem_bot] at hw
          exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp [hw]⟩
        | cons a s ha ihs =>
          intro w hw
          rw [Finset.sup_cons] at hw
          rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
          rcases ihs w₂ hw₂ with ⟨f, hf, hw₂_eq⟩
          refine ⟨fun q => if q = a then w₁ else f q, fun q hq => ?_, ?_⟩
          · rcases Finset.mem_cons.mp hq with rfl | hqs
            · simp [hw₁]
            · have hne : q ≠ a := fun h => ha (h ▸ hqs)
              simp [hne, hf q hqs]
          · rw [Finset.sum_cons, if_pos rfl, hw₂_eq]
            congr 1
            refine Finset.sum_congr rfl fun q hqs => ?_
            have hne : q ≠ a := fun h => ha (h ▸ hqs)
            simp [hne]
      rcases hsum_rep (Finset.range (p + 1)) (fun q => (towerSub l p q).map (smLin l)) v₂ hv₂ with
        ⟨f, hf, hv₂_eq⟩
      have horth_other : ∀ q ≤ p, q ≠ q₀ → inner ℝ (v - if q₀ = p + 1 then v₁ else f q₀) (f q) = 0 := by
        intro q hqp hne
        have hmem_l : v - (if q₀ = p + 1 then v₁ else f q₀) ∈ casSub l q₀ := by
          refine (casSub l q₀).sub_mem hv.2 ?_
          split_ifs with heq
          · subst heq; exact hwSub_le_casSub l (p + 1) hv₁
          · exact (hpiece_le q₀ (by omega) (hf q₀ (Finset.mem_range.mpr (by omega)))).2
        have hmem_r : f q ∈ casSub l q :=
          (hpiece_le q hqp (hf q (Finset.mem_range.mpr (by omega)))).2
        exact casSub_orth (by omega) (by omega) hne.symm hmem_l hmem_r
      have hdiff_zero : v - (if q₀ = p + 1 then v₁ else f q₀) = 0 := by
        set d := v - (if q₀ = p + 1 then v₁ else f q₀)
        have hd_mem : d ∈ casSub l q₀ := by
          refine (casSub l q₀).sub_mem hv.2 ?_
          split_ifs with heq
          · subst heq; exact hwSub_le_casSub l (p + 1) hv₁
          · exact (hpiece_le q₀ (by omega) (hf q₀ (Finset.mem_range.mpr (by omega)))).2
        have hd_eq : d = (if q₀ = p + 1 then 0 else v₁) +
            ∑ q ∈ Finset.range (p + 1), (if q = q₀ then 0 else f q) := by
          dsimp only [d]
          rw [← hv_eq, hv₂_eq]
          by_cases htop : q₀ = p + 1
          · rw [if_pos htop, if_pos htop, zero_add]
            have hsum_eq : ∑ q ∈ Finset.range (p + 1), (if q = q₀ then (0 : EuclideanSpace ℝ _) else f q) =
                ∑ q ∈ Finset.range (p + 1), f q := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hne : q ≠ q₀ := by have := Finset.mem_range.mp hq; omega
              rw [if_neg hne]
            rw [hsum_eq]; abel
          · rw [if_neg htop, if_neg htop]
            have hq₀_mem : q₀ ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
            have hsplit : ∑ q ∈ Finset.range (p + 1), f q =
                f q₀ + ∑ q ∈ Finset.range (p + 1), (if q = q₀ then (0 : EuclideanSpace ℝ _) else f q) := by
              rw [← Finset.add_sum_erase _ _ hq₀_mem, ← Finset.add_sum_erase _ _ hq₀_mem, if_pos rfl, zero_add]
              congr 1
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [if_neg (Finset.mem_erase.mp hq).1]
            rw [hsplit]; abel
        have hinner0 : inner ℝ d d = 0 := by
          nth_rw 2 [hd_eq]
          rw [inner_add_right, inner_sum]
          have h1 : inner ℝ d (if q₀ = p + 1 then 0 else v₁) = 0 := by
            split_ifs with htop
            · exact inner_zero_right d
            · exact casSub_orth (by omega) (by omega) htop hd_mem (hwSub_le_casSub l (p + 1) hv₁)
          have h2 : ∑ q ∈ Finset.range (p + 1), inner ℝ d (if q = q₀ then 0 else f q) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            split_ifs with heq
            · exact inner_zero_right d
            · exact horth_other q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) heq
          rw [h1, h2, add_zero]
        rw [real_inner_self_eq_norm_sq] at hinner0
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg d])
      have hv_id : v = if q₀ = p + 1 then v₁ else f q₀ := sub_eq_zero.mp hdiff_zero
      constructor
      · intro htop; rw [hv_id, if_pos htop]; exact hv₁
      · intro hle
        have hne : q₀ ≠ p + 1 := by omega
        rw [hv_id, if_neg hne]
        exact hf q₀ (Finset.mem_range.mpr (by omega))
    refine ⟨hsup_eq, fun q hq t => ?_⟩
    by_cases htop : q = p + 1
    · subst htop
      have heq : towerSub l (p + 1) (p + 1) = hwSub (univX l) (p + 1) :=
        le_antisymm (fun v hv => (hmem_decomp (p + 1) le_rfl v hv).1 rfl) hhw_le
      exact subTrace_congr_eq (graphHB_isHermitian _ _) heq _ _ t
    · have hqp : q ≤ p := by omega
      have heq : towerSub l (p + 1) q = (towerSub l p q).map (smLin l) :=
        le_antisymm (fun v hv => (hmem_decomp q hq v hv).2 hqp) (hpiece_le q hqp)
      have hi2 : ∀ v ∈ (towerSub l p q).map (smLin l),
          WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec v.ofLp) ∈ (towerSub l p q).map (smLin l) := by
        rw [← heq]; exact fun _ hv => graphHB_preserves_towerSub l (p + 1) q hv
      rw [subTrace_congr_eq (graphHB_isHermitian _ _) heq _ hi2 t,
        subTrace_map_smLin_towerSub hqp hplt t, ih_tr q hqp t]

noncomputable def flipIso (l : ℕ) :
    EuclideanSpace ℝ (univX l → Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (univX l → Bool) where
  toFun v := WithLp.toLp 2 (fun η => v.ofLp (fun x => !η x))
  invFun v := WithLp.toLp 2 (fun η => v.ofLp (fun x => !η x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext η; simp
  right_inv v := by ext η; simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    let φ : (univX l → Bool) ≃ (univX l → Bool) :=
      { toFun := fun η x => !η x
        invFun := fun η x => !η x
        left_inv := fun η => by ext x; simp
        right_inv := fun η => by ext x; simp }
    exact Fintype.sum_equiv φ _ _ fun _ => rfl

lemma flipIso_mem_secSub (l p : ℕ) (hp : p ≤ V l) (v : EuclideanSpace ℝ (univX l → Bool)) :
    v ∈ secSub (univX l) p ↔ flipIso l v ∈ secSub (univX l) (V l - p) := by
  have hdown : ∀ η : univX l → Bool, downCount (univX l) (fun x => !η x) = V l - downCount (univX l) η := by
    intro η
    have hadd : downCount (univX l) (fun x => !η x) + downCount (univX l) η = V l := by
      unfold downCount
      have heq : (Finset.univ.filter fun x : univX l => (!η x) = false) =
          (Finset.univ.filter fun x : univX l => ¬ η x = false) := by ext x; simp
      rw [heq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe, card_univX]
    have hle : downCount (univX l) η ≤ V l := by simpa [card_univX] using downCount_le_card (univX l) η
    omega
  constructor
  · intro hv η hη
    change v.ofLp (fun x => !η x) = 0
    refine hv _ ?_
    rw [hdown]
    have hle : downCount (univX l) η ≤ V l := by simpa [card_univX] using downCount_le_card (univX l) η
    omega
  · intro hv η hη
    have h := hv (fun x => !η x) (by
      rw [hdown]
      have hle : downCount (univX l) η ≤ V l := by simpa [card_univX] using downCount_le_card (univX l) η
      omega)
    change v.ofLp (fun x => !(!η x)) = 0 at h
    simpa using h

lemma flipIso_invol (l : ℕ) (v : EuclideanSpace ℝ (univX l → Bool)) :
    flipIso l (flipIso l v) = v := by
  ext η
  change v.ofLp (fun x => !(!η x)) = v.ofLp η
  have hη : (fun x => !(!η x)) = η := funext fun x => Bool.not_not (η x)
  rw [hη]

lemma flipIso_mem_casSub (l q : ℕ) (v : EuclideanSpace ℝ (univX l → Bool)) :
    v ∈ casSub l q ↔ flipIso l v ∈ casSub l q := by
  have hcomm : ∀ u : EuclideanSpace ℝ (univX l → Bool),
      casimirB (univX l) (flipIso l u).ofLp = fun η => casimirB (univX l) u.ofLp (fun x => !η x) := fun u => by
    ext η; rfl
  rw [mem_casSub_iff, mem_casSub_iff, hcomm]
  constructor
  · intro hv; ext η; exact congr_fun hv (fun x => !η x)
  · intro hv; ext η
    have h := congr_fun hv (fun x => !η x)
    have hη : (fun x => !(!η x)) = η := funext fun x => Bool.not_not (η x)
    have hv1 : (flipIso l v).ofLp (fun x => !η x) = v.ofLp η := by
      change v.ofLp (fun x => !(!η x)) = v.ofLp η; rw [hη]
    change casimirB (univX l) v.ofLp (fun x => !(!η x)) = casBVal l q * (flipIso l v).ofLp (fun x => !η x) at h
    rw [hη, hv1] at h
    exact h

lemma flipIso_comm_graphHB (l : ℕ) (v : EuclideanSpace ℝ (univX l → Bool)) :
    flipIso l (WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec v.ofLp)) =
      WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec (flipIso l v).ofLp) := by
  ext η
  unfold graphHB
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  change (∑ e ∈ univEdges l, (edgeHB (univX l) e.1 e.2).mulVec v.ofLp) (fun x => !η x) =
    (∑ e ∈ univEdges l, (edgeHB (univX l) e.1 e.2).mulVec (flipIso l v).ofLp) η
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold edgeHB
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
    permMatB_mulVec, Equiv.symm_swap]
  rfl

lemma towerSub_decomp_full (l : ℕ) (p : ℕ) (hp : p ≤ V l) :
    secSub (univX l) p = (Finset.range (min p (V l - p) + 1)).sup (towerSub l p) ∧
    ∀ q ≤ min p (V l - p), ∀ t : ℝ,
      subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
        (towerSub l p q) (fun _ hv => graphHB_preserves_towerSub l p q hv) t =
      subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
        (hwSub (univX l) q) (fun _ hv => graphHB_preserves_hwSub _ _ q hv) t := by
  by_cases hph : 2 * p ≤ V l
  · rw [show min p (V l - p) = p by omega]
    exact towerSub_decomp_half l p hph
  · have hcomp : 2 * (V l - p) ≤ V l := by omega
    rw [show min p (V l - p) = V l - p by omega]
    rcases towerSub_decomp_half l (V l - p) hcomp with ⟨hsup, htr⟩
    let fL : EuclideanSpace ℝ (univX l → Bool) →ₗ[ℝ] EuclideanSpace ℝ (univX l → Bool) :=
      (flipIso l).toLinearMap
    have hflip_sec : (secSub (univX l) (V l - p)).map fL = secSub (univX l) p := by
      ext v
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h := (flipIso_mem_secSub l (V l - p) (by omega) u).mp hu
        rwa [Nat.sub_sub_self hp] at h
      · intro hv
        refine ⟨flipIso l v, (flipIso_mem_secSub l p hp v).mp hv, ?_⟩
        exact flipIso_invol l v
    have hflip_tower : ∀ q, (towerSub l (V l - p) q).map fL = towerSub l p q := by
      intro q; ext v
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hs := (flipIso_mem_secSub l (V l - p) (by omega) u).mp hu.1
        rw [Nat.sub_sub_self hp] at hs
        exact ⟨hs, (flipIso_mem_casSub l q u).mp hu.2⟩
      · intro hv
        refine ⟨flipIso l v, ⟨(flipIso_mem_secSub l p hp v).mp hv.1,
          (flipIso_mem_casSub l q v).mp hv.2⟩, ?_⟩
        exact flipIso_invol l v
    constructor
    · calc secSub (univX l) p
          = (secSub (univX l) (V l - p)).map fL := hflip_sec.symm
        _ = ((Finset.range (V l - p + 1)).sup (towerSub l (V l - p))).map fL := by rw [hsup]
        _ = (Finset.range (V l - p + 1)).sup (fun q => (towerSub l (V l - p) q).map fL) :=
            submodule_map_finset_sup fL _ _
        _ = (Finset.range (V l - p + 1)).sup (towerSub l p) :=
            Finset.sup_congr rfl fun q _ => hflip_tower q
    · intro q hq t
      let e : towerSub l (V l - p) q ≃ₗᵢ[ℝ] towerSub l p q :=
        { toFun := fun u => ⟨flipIso l u.1,
            ⟨by have h := (flipIso_mem_secSub l (V l - p) (by omega) u.1).mp u.2.1
                rwa [Nat.sub_sub_self hp] at h,
             (flipIso_mem_casSub l q u.1).mp u.2.2⟩⟩
          invFun := fun u => ⟨flipIso l u.1,
            ⟨(flipIso_mem_secSub l p hp u.1).mp u.2.1,
             (flipIso_mem_casSub l q u.1).mp u.2.2⟩⟩
          map_add' := fun _ _ => Subtype.ext rfl
          map_smul' := fun _ _ => Subtype.ext rfl
          left_inv := fun u => Subtype.ext (flipIso_invol l u.1)
          right_inv := fun u => Subtype.ext (flipIso_invol l u.1)
          norm_map' := fun u => (flipIso l).norm_map u.1 }
      rw [subTrace_eq_of_isometry (graphHB_isHermitian _ _)
        (fun _ hv => graphHB_preserves_towerSub l (V l - p) q hv)
        (fun _ hv => graphHB_preserves_towerSub l p q hv) e
        (fun u => flipIso_comm_graphHB l u.1) t, htr q hq t]

lemma secSub_sup_all (l : ℕ) :
    (Finset.range (V l + 1)).sup (secSub (univX l)) = ⊤ := by
  refine le_antisymm le_top fun v _ => ?_
  have hv : v = ∑ η : univX l → Bool, v.ofLp η • singleVec η := by
    ext ζ
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      singleVec_apply]
    rw [Finset.sum_eq_single ζ]
    · simp
    · intro η _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ ζ) h
  rw [hv]
  refine Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ ?_
  have hle : downCount (univX l) η ≤ V l := by simpa [card_univX] using downCount_le_card (univX l) η
  have hmem : singleVec η ∈ secSub (univX l) (downCount (univX l) η) := fun ζ hζ => by
    have hne : ζ ≠ η := fun h => hζ (h ▸ rfl)
    simp [singleVec_apply, hne]
  exact Finset.le_sup (f := secSub (univX l)) (Finset.mem_range.mpr (by omega)) hmem

lemma casSub_sup_eq_top (l : ℕ) :
    (Finset.range (V l / 2 + 1)).sup (casSub l) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← secSub_sup_all l, Finset.sup_le_iff]
  intro p hp
  have hple : p ≤ V l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [(towerSub_decomp_full l p hple).1, Finset.sup_le_iff]
  intro q hq
  have hqle : q ≤ V l / 2 := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega
  exact inf_le_right.trans (Finset.le_sup (Finset.mem_range.mpr (by omega)))

lemma casSub_eq_sup_towerSub (l q : ℕ) (hq : 2 * q ≤ V l) :
    casSub l q = (Finset.Ico q (V l - q + 1)).sup (fun p => towerSub l p q) := by
  refine le_antisymm ?_ (Finset.sup_le fun _ _ => inf_le_right)
  intro v hv
  have htop : v ∈ (Finset.range (V l + 1)).sup (secSub (univX l)) := by
    rw [secSub_sup_all l]; trivial
  have hsum_sec : v = ∑ p ∈ Finset.range (V l + 1),
      WithLp.toLp 2 (fun η => if downCount (univX l) η = p then v.ofLp η else 0) := by
    ext η
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    have hle : downCount (univX l) η ≤ V l := by simpa [card_univX] using downCount_le_card (univX l) η
    rw [Finset.sum_eq_single (downCount (univX l) η)]
    · simp
    · intro p _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  let vp : ℕ → EuclideanSpace ℝ (univX l → Bool) := fun p =>
    WithLp.toLp 2 (fun η => if downCount (univX l) η = p then v.ofLp η else 0)
  have hvp_sec : ∀ p, vp p ∈ secSub (univX l) p := fun p η hη => by simp [vp, hη]
  have hvp_cas : ∀ p, vp p ∈ casSub l q := by
    intro p
    rw [mem_casSub_iff]
    ext η
    by_cases hη : downCount (univX l) η = p
    · have hcasv := congr_fun ((mem_casSub_iff l q v).mp hv) η
      simp only [Pi.smul_apply, smul_eq_mul] at hcasv
      change (1 / 4 : ℝ) * ∑ x : univX l, ∑ y : univX l,
          ((if downCount (univX l) η = p then v.ofLp η else 0) -
           (if downCount (univX l) (η ∘ Equiv.swap x y) = p then v.ofLp (η ∘ Equiv.swap x y) else 0)) =
        casBVal l q * (if downCount (univX l) η = p then v.ofLp η else 0)
      rw [if_pos hη, ← hcasv]
      unfold casimirB
      refine congrArg ((1 / 4 : ℝ) * ·) ?_
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [downCount_comp_swap, if_pos hη]
    · change (1 / 4 : ℝ) * ∑ x : univX l, ∑ y : univX l,
          ((if downCount (univX l) η = p then v.ofLp η else 0) -
           (if downCount (univX l) (η ∘ Equiv.swap x y) = p then v.ofLp (η ∘ Equiv.swap x y) else 0)) =
        casBVal l q * (if downCount (univX l) η = p then v.ofLp η else 0)
      rw [if_neg hη, mul_zero]
      have h0 : ∑ x : univX l, ∑ y : univX l,
          ((0 : ℝ) - if downCount (univX l) (η ∘ Equiv.swap x y) = p then v.ofLp (η ∘ Equiv.swap x y) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rw [downCount_comp_swap, if_neg hη, sub_self]
      rw [h0, mul_zero]
  have hvp_zero_out : ∀ p ≤ V l, ¬ (q ≤ p ∧ p ≤ V l - q) → vp p = 0 := by
    intro p hp hout
    have hmem : vp p ∈ (Finset.range (min p (V l - p) + 1)).sup (towerSub l p) := by
      rw [← (towerSub_decomp_full l p hp).1]; exact hvp_sec p
    have horth : inner ℝ (vp p) (vp p) = 0 := by
      have hle : (Finset.range (min p (V l - p) + 1)).sup (towerSub l p) ≤
          LinearMap.ker (innerSL ℝ (vp p)).toLinearMap := by
        rw [Finset.sup_le_iff]
        intro q' hq' w hw
        change inner ℝ (vp p) w = 0
        have hq'le : q' ≤ min p (V l - p) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq')
        have hne : q ≠ q' := by omega
        exact casSub_orth hq (by omega) hne (hvp_cas p) hw.2
      exact hle hmem
    rw [real_inner_self_eq_norm_sq] at horth
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (vp p)])
  have hv_ico : v = ∑ p ∈ Finset.Ico q (V l - q + 1), vp p := by
    rw [hsum_sec]
    symm
    refine Finset.sum_subset (fun p hp => Finset.mem_range.mpr (by
      have := Finset.mem_Ico.mp hp; omega)) fun p hp hnot => ?_
    have hple : p ≤ V l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    exact hvp_zero_out p hple (fun h => hnot (Finset.mem_Ico.mpr (by omega)))
  rw [hv_ico]
  exact Submodule.sum_mem _ fun p hp => Finset.le_sup (f := fun p => towerSub l p q) hp ⟨hvp_sec p, hvp_cas p⟩

lemma subTrace_casSub_eq_W (l q : ℕ) (hq : 2 * q ≤ V l) (t : ℝ) :
    subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
      (casSub l q) (fun _ hv => graphHB_preserves_casSub l q hv) t =
      ((V l : ℝ) - 2 * (q : ℝ) + 1) * W l t q := by
  have heq := casSub_eq_sup_towerSub l q hq
  have hinv_sup : ∀ v ∈ (Finset.Ico q (V l - q + 1)).sup (fun p => towerSub l p q),
      WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec v.ofLp) ∈
        (Finset.Ico q (V l - q + 1)).sup (fun p => towerSub l p q) := by
    rw [← heq]; exact fun _ hv => graphHB_preserves_casSub l q hv
  rw [subTrace_congr_eq (graphHB_isHermitian _ _) heq _ hinv_sup t,
    subTrace_finset_sup_of_orthogonal (graphHB_isHermitian _ _) (Finset.Ico q (V l - q + 1))
      (fun p => towerSub l p q)
      (fun p₁ _ p₂ _ hne u hu v hv => secSub_orth hne hu.1 hv.1)
      (fun p _ hv => graphHB_preserves_towerSub l p q hv) hinv_sup t]
  calc ∑ p ∈ Finset.Ico q (V l - q + 1),
          subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
            (towerSub l p q) (fun _ hv => graphHB_preserves_towerSub l p q hv) t
      = ∑ _p ∈ Finset.Ico q (V l - q + 1), W l t q := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_b := Finset.mem_Ico.mp hp
          have hq_div : q ≤ ferroV l / 2 := by rw [← V_eq_trace]; omega
          rw [(towerSub_decomp_full l p (by omega)).2 q (by omega) t,
            W_eq_press, ferroW_eq_subTrace_hwSub l t hq_div]
    _ = ((V l : ℝ) - 2 * (q : ℝ) + 1) * W l t q := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 1
          have hsub : V l - q + 1 - q = V l + 1 - 2 * q := by omega
          rw [hsub, Nat.cast_sub (by omega)]
          push_cast; ring

lemma toEucCLM_L_sq_of_casSub (l q : ℕ) {v : EuclideanSpace ℝ (univX l → Bool)}
    (hv : v ∈ casSub l q) :
    toEucCLM (L_sq l) (embedC ((univEquiv l).symm v)) =
      (casEig l q : ℂ) • embedC ((univEquiv l).symm v) := by
  set u := (univEquiv l).symm v
  have hcas_mat : toEucCLM (((1 / 4 : ℝ) : ℂ) • ∑ x : X l, ∑ y : X l, (1 - P_swap l x y)) (embedC u) =
      (casBVal l q : ℂ) • embedC u := by
    have hcas_v := (mem_casSub_iff l q v).mp hv
    ext η
    change ((((1 / 4 : ℝ) : ℂ) • ∑ x : X l, ∑ y : X l, (1 - P_swap l x y)) *ᵥ (embedC u).ofLp) η =
      (casBVal l q : ℂ) * (u.ofLp η : ℂ)
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hinner : ∀ x : X l, ((∑ y : X l, (1 - P_swap l x y)) *ᵥ (embedC u).ofLp) η =
        ∑ y : X l, ((u.ofLp η : ℂ) - (u.ofLp (η ∘ Equiv.swap x y) : ℂ)) := fun x => by
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have hsw : (P_swap l x y *ᵥ (embedC u).ofLp) η = (u.ofLp (η ∘ Equiv.swap x y) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, P_swap, P_perm]
        rw [Finset.sum_eq_single (η ∘ Equiv.swap x y)]
        · have hc : η = (η ∘ Equiv.swap x y) ∘ Equiv.swap x y := by ext z; simp
          rw [if_pos hc, one_mul]; rfl
        · intro ζ _ hne
          have hneq : η ≠ ζ ∘ Equiv.swap x y := fun h => hne (by ext z; rw [h]; simp)
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsw]; rfl
    simp_rw [hinner]
    let η' : univX l → Bool := fun x => η x.1
    have hcη := congr_fun hcas_v η'
    simp only [casimirB, Pi.smul_apply, smul_eq_mul] at hcη
    have hcast := congr_arg Complex.ofReal hcη
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub] at hcast
    have hu_eq : ∀ ζ : Cfg l, u.ofLp ζ = v.ofLp (fun x => ζ x.1) := fun _ => rfl
    rw [hu_eq η, ← hcast]
    congr 1
    let φ : X l ≃ univX l :=
      { toFun := fun x => ⟨x, Finset.mem_univ x⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv φ _ _ fun x => ?_
    refine Fintype.sum_equiv φ _ _ fun y => ?_
    rw [hu_eq (η ∘ Equiv.swap x y)]
    congr 1; congr 1; apply congr_arg v.ofLp
    ext ⟨z, hz⟩
    simp only [η', φ, Equiv.coe_fn_mk, Function.comp_apply, Equiv.swap_apply_def]
    by_cases h1 : z = x
    · subst h1; simp
    · rcases eq_or_ne z y with rfl | h2
      · simp [h1, show (⟨z, hz⟩ : univX l) ≠ ⟨x, Finset.mem_univ x⟩ from
          fun h => h1 (congr_arg Subtype.val h)]
      · have h1' : (⟨z, hz⟩ : univX l) ≠ ⟨x, Finset.mem_univ x⟩ :=
          fun h => h1 (congr_arg Subtype.val h)
        have h2' : (⟨z, hz⟩ : univX l) ≠ ⟨y, Finset.mem_univ y⟩ :=
          fun h => h2 (congr_arg Subtype.val h)
        simp [h1, h2, h1', h2']
  rw [casimir_sum_eq_L_sq, toEucCLM_smul, toEucCLM_sub, toEucCLM_smul, toEucCLM_one,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] at hcas_mat
  ext η
  have h1 := congr_arg (fun w : EuclideanSpace ℂ (Cfg l) => w.ofLp η) hcas_mat
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 ⊢
  have hce := congr_arg Complex.ofReal (casBVal_eq_casEig l q)
  push_cast at hce h1 ⊢
  linear_combination -2 * h1 + (embedC u).ofLp η * hce

lemma finrank_sum_casSub (l : ℕ) :
    ∑ q ∈ Finset.range (V l / 2 + 1), Module.finrank ℝ (casSub l q) = Fintype.card (Cfg l) := by
  have hfin : ∀ (s : Finset ℕ), (∀ q ∈ s, 2 * q ≤ V l) →
      Module.finrank ℝ ↥(s.sup (casSub l)) = ∑ q ∈ s, Module.finrank ℝ (casSub l q) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simp [finrank_bot]
    | cons a s ha ih =>
      intro hs
      rw [Finset.sup_cons ha, Finset.sum_cons]
      have hdisj : casSub l a ⊓ s.sup (casSub l) = ⊥ := by
        refine eq_bot_iff.mpr fun v ⟨hva, hvs⟩ => ?_
        have hle : s.sup (casSub l) ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
          rw [Finset.sup_le_iff]
          intro q hq w hw
          change inner ℝ v w = 0
          exact casSub_orth (hs a (Finset.mem_cons_self a s)) (hs q (Finset.mem_cons_of_mem hq))
            (fun heq => ha (heq ▸ hq)) hva hw
        have h0 : inner ℝ v v = 0 := hle hvs
        rw [real_inner_self_eq_norm_sq] at h0
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (casSub l a) (s.sup (casSub l))
      rw [hdisj, finrank_bot, add_zero] at hadd
      rw [hadd, ih (fun q hq => hs q (Finset.mem_cons_of_mem hq))]
  rw [← hfin (Finset.range (V l / 2 + 1)) (fun q hq => by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega), casSub_sup_eq_top, finrank_top]
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, card_univX, card_ferroX, V_eq_trace]

lemma sector_full_spectral_bridge (l : ℕ) (β : ℝ) :
    (∑ q ∈ Finset.range (V l / 2 + 1), P_sec l q = 1) ∧
    (∀ q, 2 * q ≤ V l →
      (P_sec l q * gibbsMat (H_R_herm l) β).trace.re = ((V l : ℝ) - 2 * (q : ℝ) + 1) * W l β q) ∧
    gibbsZ (H_R_herm l) β = Z l β := by
  let hT (q : Fin (V l / 2 + 1)) :=
    restrictMat_isSymmetric (graphHB_isHermitian (univX l) (univEdges l)) (casSub l q.val)
      (fun _ hv => graphHB_preserves_casSub l q.val hv)
  let eB (q : Fin (V l / 2 + 1)) := (hT q).eigenvectorBasis rfl
  let ev (q : Fin (V l / 2 + 1)) := (hT q).eigenvalues rfl
  let Idx := Σ q : Fin (V l / 2 + 1), Fin (Module.finrank ℝ (casSub l q.val))
  let wVec : Idx → EuclideanSpace ℂ (Cfg l) :=
    fun idx => embedC ((univEquiv l).symm (eB idx.1 idx.2).1)
  have hw_orth : Orthonormal ℂ wVec := by
    constructor
    · intro idx
      dsimp only [wVec]
      rw [norm_embedC, (univEquiv l).symm.norm_map]
      exact (eB idx.1).orthonormal.1 idx.2
    · intro i j hij
      dsimp only [wVec]
      rw [inner_embedC, (univEquiv l).symm.inner_map_map]
      by_cases hq : i.1 = j.1
      · rcases i with ⟨q₁, k₁⟩; rcases j with ⟨q₂, k₂⟩; dsimp only at hq
        subst hq
        have hk : k₁ ≠ k₂ := fun h => hij (by subst h; rfl)
        rw [show inner ℝ (eB q₁ k₁).1 (eB q₁ k₂).1 = inner ℝ (eB q₁ k₁) (eB q₁ k₂) from rfl,
          (eB q₁).orthonormal.2 hk, Complex.ofReal_zero]
      · have hqne : i.1.val ≠ j.1.val := fun h => hq (Fin.ext h)
        rw [casSub_orth (by omega) (by omega) hqne (eB i.1 i.2).2 (eB j.1 j.2).2, Complex.ofReal_zero]
  have hcard_idx : Fintype.card Idx = Module.finrank ℂ (EuclideanSpace ℂ (Cfg l)) := by
    rw [Fintype.card_sigma, finrank_euclideanSpace]
    simp_rw [Fintype.card_fin]
    rw [← Finset.sum_range (fun q => Module.finrank ℝ (casSub l q)), finrank_sum_casSub l]
  let bFull : OrthonormalBasis Idx ℂ (EuclideanSpace ℂ (Cfg l)) :=
    OrthonormalBasis.mk hw_orth (by
      have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range wVec)) =
          Module.finrank ℂ (EuclideanSpace ℂ (Cfg l)) := by
        rw [finrank_span_eq_card hw_orth.linearIndependent, hcard_idx]
      exact (Submodule.eq_top_of_finrank_eq hcard).ge)
  have hbFull_apply : ∀ idx : Idx, bFull idx = wVec idx := fun idx => by simp [bFull]
  have hw_Lsq : ∀ idx : Idx, toEucCLM (L_sq l) (wVec idx) = (casEig l idx.1.val : ℂ) • wVec idx :=
    fun idx => toEucCLM_L_sq_of_casSub l idx.1.val (eB idx.1 idx.2).2
  have hw_Psec : ∀ (p : ℕ) (hp : 2 * p ≤ V l) (idx : Idx),
      toEucCLM (P_sec l p) (wVec idx) = if idx.1.val = p then wVec idx else 0 := by
    intro p hp idx
    have h1 := toEucCLM_hermFuncC_of_eigenvector (L_sq_herm l)
      (fun x => ((if x = casEig l p then (1 : ℝ) else 0 : ℝ) : ℂ)) (hw_Lsq idx)
    change toEucCLM (P_sec l p) (wVec idx) = _ at h1
    rw [h1]
    by_cases heq : idx.1.val = p
    · rw [if_pos heq, heq, if_pos rfl, Complex.ofReal_one, one_smul]
    · have hne : casEig l idx.1.val ≠ casEig l p := fun h => heq (casEig_inj (by omega) hp h)
      rw [if_neg heq, if_neg hne, Complex.ofReal_zero, zero_smul]
  have hw_HR : ∀ idx : Idx, toEucCLM (H_R l) (wVec idx) = (ev idx.1 idx.2 : ℂ) • wVec idx := by
    intro idx
    dsimp only [wVec]
    rw [H_R_eq_map, toEucCLM_map_embedC]
    have h1 : WithLp.toLp 2 ((hamH l).mulVec ((univEquiv l).symm (eB idx.1 idx.2).1).ofLp) =
        (univEquiv l).symm (WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec (eB idx.1 idx.2).1.ofLp)) := by
      apply (univEquiv l).injective
      rw [hamH_eq_graphHB_apply, (univEquiv l).apply_symm_apply, (univEquiv l).apply_symm_apply]
    have h2 : WithLp.toLp 2 ((graphHB (univX l) (univEdges l)).mulVec (eB idx.1 idx.2).1.ofLp) =
        ev idx.1 idx.2 • (eB idx.1 idx.2).1 :=
      congr_arg Subtype.val ((hT idx.1).apply_eigenvectorBasis rfl idx.2)
    rw [h1, h2, map_smul]
    ext η; simp [embedC]
  have hw_gibbs : ∀ idx : Idx,
      toEucCLM (gibbsMat (H_R_herm l) β) (wVec idx) =
        (Real.exp (-β * ev idx.1 idx.2) : ℂ) • wVec idx := fun idx =>
    toEucCLM_hermFuncC_of_eigenvector (H_R_herm l) (fun x => (Real.exp (-β * x) : ℂ)) (hw_HR idx)
  have hsum_P : ∑ q ∈ Finset.range (V l / 2 + 1), P_sec l q = 1 := by
    apply toEucCLM_injective
    rw [toEucCLM_sum, toEucCLM_one]
    apply ContinuousLinearMap.ext
    intro v
    have hstep : ∀ idx : Idx,
        (∑ q ∈ Finset.range (V l / 2 + 1), toEucCLM (P_sec l q)) (wVec idx) = wVec idx := fun idx => by
      rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single idx.1.val]
      · rw [hw_Psec idx.1.val (by omega) idx, if_pos rfl]
      · intro q hq hne
        have hqle : 2 * q ≤ V l := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega
        rw [hw_Psec q hqle idx, if_neg hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr idx.1.isLt) h
    rw [ContinuousLinearMap.id_apply]
    conv_lhs => rw [(bFull.sum_repr' v).symm]
    rw [map_sum]
    conv_rhs => rw [(bFull.sum_repr' v).symm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, hbFull_apply, hstep idx]
  have htr_sec : ∀ q, 2 * q ≤ V l →
      (P_sec l q * gibbsMat (H_R_herm l) β).trace.re = ((V l : ℝ) - 2 * (q : ℝ) + 1) * W l β q := by
    intro q hq
    let eIdx : Cfg l ≃ Idx := Fintype.equivOfCardEq (by
      rw [hcard_idx, finrank_euclideanSpace])
    let bFull' : OrthonormalBasis (Cfg l) ℂ (EuclideanSpace ℂ (Cfg l)) := bFull.reindex eIdx.symm
    rw [trace_eq_sum_inner_basis _ bFull', Complex.re_sum]
    have hreidx : ∑ η : Cfg l, (inner ℂ (bFull' η)
        (toEucCLM (P_sec l q * gibbsMat (H_R_herm l) β) (bFull' η))).re =
        ∑ idx : Idx, (inner ℂ (bFull idx)
        (toEucCLM (P_sec l q * gibbsMat (H_R_herm l) β) (bFull idx))).re :=
      Fintype.sum_equiv eIdx _ _ fun η => by
        simp only [bFull', OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hreidx]
    have hterm : ∀ idx : Idx,
        (inner ℂ (bFull idx) (toEucCLM (P_sec l q * gibbsMat (H_R_herm l) β) (bFull idx))).re =
        if idx.1.val = q then Real.exp (-β * ev idx.1 idx.2) else 0 := fun idx => by
      rw [hbFull_apply, toEucCLM_mul, ContinuousLinearMap.comp_apply, hw_gibbs idx, map_smul,
        hw_Psec q hq idx]
      by_cases heq : idx.1.val = q
      · rw [if_pos heq, if_pos heq, inner_smul_right]
        have hunit : inner ℂ (wVec idx) (wVec idx) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hw_orth.1 idx]; simp
        rw [hunit, mul_one, Complex.ofReal_re]
      · rw [if_neg heq, if_neg heq, smul_zero, inner_zero_right, Complex.zero_re]
    simp_rw [hterm]
    rw [Fintype.sum_sigma]
    let qFin : Fin (V l / 2 + 1) := ⟨q, by omega⟩
    rw [Finset.sum_eq_single qFin]
    · simp only [qFin, ↓reduceIte]
      exact subTrace_casSub_eq_W l q hq β
    · intro q' _ hne
      have hnv : q'.val ≠ q := fun h => hne (Fin.ext h)
      simp [hnv]
    · intro h; exact absurd (Finset.mem_univ qFin) h
  have hZ : gibbsZ (H_R_herm l) β = Z l β := by
    have h1 : gibbsZ (H_R_herm l) β = (1 * gibbsMat (H_R_herm l) β).trace.re := by
      rw [Matrix.one_mul, gibbsMat_trace, Complex.ofReal_re]
    rw [h1, ← hsum_P, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hsum_eq : ∑ q ∈ Finset.range (V l / 2 + 1), (P_sec l q * gibbsMat (H_R_herm l) β).trace.re =
        ∑ q ∈ Finset.range (V l / 2 + 1), ((V l : ℝ) - 2 * (q : ℝ) + 1) * W l β q :=
      Finset.sum_congr rfl fun q hq => htr_sec q (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega)
    rw [hsum_eq, Z_eq_trace, ferroZ_eq_sum_ferroW]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [W_eq_press, V_eq_trace]
  exact ⟨hsum_P, htr_sec, hZ⟩

lemma sum_P_sec_eq_one (l : ℕ) : ∑ q ∈ Finset.range (V l / 2 + 1), P_sec l q = 1 :=
  (sector_full_spectral_bridge l 0).1

lemma sector_trace_eq (l : ℕ) (β : ℝ) {q : ℕ} (hq : 2 * q ≤ V l) :
    (P_sec l q * gibbsMat (H_R_herm l) β).trace.re = ((V l : ℝ) - 2 * (q : ℝ) + 1) * W l β q :=
  (sector_full_spectral_bridge l β).2.1 q hq

lemma gibbsZ_H_R (l : ℕ) (β : ℝ) : gibbsZ (H_R_herm l) β = Z l β :=
  (sector_full_spectral_bridge l β).2.2

lemma sector_Z_pos (l : ℕ) (β : ℝ) (hβ : 0 < β) {q : ℕ} (hq : 2 * q ≤ V l) :
    0 < (P_sec l q * gibbsMat (H_R_herm l) β).trace.re := by
  rw [sector_trace_eq l β hq]
  have h1 : 0 < (V l : ℝ) - 2 * (q : ℝ) + 1 := by
    have : 2 * (q : ℝ) ≤ (V l : ℝ) := by exact_mod_cast hq
    linarith
  have hW : 0 < W l β q := by
    have hge := W_ge_exp_neg_E₀ l β hq
    exact lt_of_lt_of_le (Real.exp_pos _) hge
  exact mul_pos h1 hW

noncomputable def tau_sec (l : ℕ) (β : ℝ) (q : ℕ) : Mat l :=
  (((P_sec l q * gibbsMat (H_R_herm l) β).trace.re : ℂ)⁻¹) •
    (P_sec l q * gibbsMat (H_R_herm l) β)

lemma tau_sec_dens (l : ℕ) (β : ℝ) (hβ : 0 < β) {q : ℕ} (hq : 2 * q ≤ V l) :
    IsDensity (tau_sec l β q) :=
  (sector_gibbs_relEnt (H_R_herm l) (P_sec_herm l q) (P_sec_idemp l q)
    (P_sec_comm_H_R l q) β (sector_Z_pos l β hβ hq)).1

lemma tau_sec_relEnt (l : ℕ) (β : ℝ) (hβ : 0 < β) {q : ℕ} (hq : 2 * q ≤ V l) :
    relEntGibbs (tau_sec_dens l β hβ hq).hermitian (H_R_herm l) β = -Real.log (pr l β q) := by
  have hsr := (sector_gibbs_relEnt (H_R_herm l) (P_sec_herm l q) (P_sec_idemp l q)
    (P_sec_comm_H_R l q) β (sector_Z_pos l β hβ hq)).2
  rcases hsr with ⟨hτ, heq⟩
  have hZpos : 0 < Z l β := by rw [← gibbsZ_H_R]; exact gibbsZ_pos (H_R_herm l) β
  have hZPpos : 0 < ((V l : ℝ) - 2 * (q : ℝ) + 1) * W l β q := by
    rw [← sector_trace_eq l β hq]; exact sector_Z_pos l β hβ hq
  calc relEntGibbs (tau_sec_dens l β hβ hq).hermitian (H_R_herm l) β
      = relEntGibbs hτ (H_R_herm l) β := rfl
    _ = Real.log (gibbsZ (H_R_herm l) β / (P_sec l q * gibbsMat (H_R_herm l) β).trace.re) := heq
    _ = Real.log (Z l β / (((V l : ℝ) - 2 * (q : ℝ) + 1) * W l β q)) := by
          rw [gibbsZ_H_R, sector_trace_eq l β hq]
    _ = -Real.log (pr l β q) := by
          unfold pr
          rw [Real.log_div hZpos.ne' hZPpos.ne', Real.log_div hZPpos.ne' hZpos.ne']
          ring

lemma tau_sec_supp (l : ℕ) (β : ℝ) (q : ℕ) :
    P_sec l q * tau_sec l β q = tau_sec l β q := by
  unfold tau_sec
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, P_sec_idemp]

lemma tau_sec_L_sq (l : ℕ) (β : ℝ) (hβ : 0 < β) {q : ℕ} (hq : 2 * q ≤ V l) :
    qExpR (tau_sec l β q) (L_sq l) = casEig l q := by
  unfold qExpR
  rw [← tau_sec_supp l β q, Matrix.mul_assoc]
  have hcomm : tau_sec l β q * L_sq l = L_sq l * tau_sec l β q := by
    unfold tau_sec
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      gibbsMat_commute_of_commute (H_R_herm l) β (H_R_comm_L_sq l),
      ← Matrix.mul_assoc, P_sec_mul_L_sq, ← Matrix.mul_assoc, L_sq_mul_P_sec]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, L_sq_mul_P_sec,
    Matrix.smul_mul, tau_sec_supp, Matrix.trace_smul, (tau_sec_dens l β hβ hq).tr_one,
    smul_eq_mul, mul_one, Complex.ofReal_re]

lemma tau_sec_comm_L_op (l : ℕ) (β : ℝ) (q : ℕ) (a : Fin 3) :
    tau_sec l β q * L_op l a = L_op l a * tau_sec l β q := by
  unfold tau_sec
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    gibbsMat_commute_of_commute (H_R_herm l) β (H_R_comm_L_op l a),
    ← Matrix.mul_assoc, P_sec_comm_L_op, Matrix.mul_assoc]

lemma tau_sec_comm_H_R (l : ℕ) (β : ℝ) (q : ℕ) :
    tau_sec l β q * H_R l = H_R l * tau_sec l β q := by
  unfold tau_sec
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    gibbsMat_commute_of_commute (H_R_herm l) β rfl,
    ← Matrix.mul_assoc, P_sec_comm_H_R, Matrix.mul_assoc]

lemma gibbs_energy_uniform_bound (l : ℕ) {β : ℝ} (hβ : 2 ≤ β)
    {τ : Mat l} (hτ : IsDensity τ) :
    qExpR τ (H_R l) / (V l : ℝ) ≤
      (2 / (β * (V l : ℝ))) * relEntGibbs hτ.hermitian (H_R_herm l) β +
      (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * ferroC) * β ^ (-(5 : ℝ) / 2) := by
  have hβpos : 0 < β := by linarith
  have hβhalf : 1 ≤ β / 2 := by linarith
  have hVpos : 0 < (V l : ℝ) := by unfold V; positivity
  have hgb := gibbs_energy_bound hτ (H_R_herm l) β
  have hZ1_le : gibbsZ (H_R_herm l) (β / 2) ≤
      ((V l : ℝ) + 1) * Real.exp (ferroC * (V l : ℝ) * (β / 2) ^ (-(3 : ℝ) / 2)) := by
    rw [gibbsZ_H_R, Z_eq_trace]
    exact ferroZ_le_uniform_bound l hβhalf
  have hZ2_ge : (V l : ℝ) + 1 ≤ gibbsZ (H_R_herm l) β := by
    rw [gibbsZ_H_R, Z_eq_trace]
    exact ferroZ_ge_ground_mult l (by linarith)
  have hV1pos : 0 < (V l : ℝ) + 1 := by linarith
  have hZ2pos : 0 < gibbsZ (H_R_herm l) β := gibbsZ_pos (H_R_herm l) β
  have hZ1pos : 0 < gibbsZ (H_R_herm l) (β / 2) := gibbsZ_pos (H_R_herm l) (β / 2)
  have hratio : gibbsZ (H_R_herm l) (β / 2) / gibbsZ (H_R_herm l) β ≤
      Real.exp (ferroC * (V l : ℝ) * (β / 2) ^ (-(3 : ℝ) / 2)) := by
    rw [div_le_iff₀ hZ2pos]
    calc gibbsZ (H_R_herm l) (β / 2)
        ≤ ((V l : ℝ) + 1) * Real.exp (ferroC * (V l : ℝ) * (β / 2) ^ (-(3 : ℝ) / 2)) := hZ1_le
      _ ≤ gibbsZ (H_R_herm l) β * Real.exp (ferroC * (V l : ℝ) * (β / 2) ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hZ2_ge (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  have hlog : Real.log (gibbsZ (H_R_herm l) (β / 2) / gibbsZ (H_R_herm l) β) ≤
      ferroC * (V l : ℝ) * (β / 2) ^ (-(3 : ℝ) / 2) := by
    calc Real.log (gibbsZ (H_R_herm l) (β / 2) / gibbsZ (H_R_herm l) β)
        ≤ Real.log (Real.exp (ferroC * (V l : ℝ) * (β / 2) ^ (-(3 : ℝ) / 2))) :=
          Real.log_le_log (div_pos hZ1pos hZ2pos) hratio
      _ = _ := Real.log_exp _
  have hpow_half : (β / 2) ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2) := by
    rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 2),
      show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have hpow_52 : β ^ (-(3 : ℝ) / 2) / β = β ^ (-(5 : ℝ) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβpos]
    congr 1; norm_num
  have hcomb : (β / 2) * qExpR τ (H_R l) ≤
      relEntGibbs hτ.hermitian (H_R_herm l) β +
      ferroC * (V l : ℝ) * ((2 : ℝ) ^ ((3 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2)) := by
    rw [Real.log_div hZ1pos.ne' hZ2pos.ne'] at hlog
    rw [← hpow_half]
    linarith
  have hden : 0 < (β / 2) * (V l : ℝ) := by positivity
  rw [show qExpR τ (H_R l) / (V l : ℝ) = ((β / 2) * qExpR τ (H_R l)) / ((β / 2) * (V l : ℝ)) by
    field_simp [hβpos.ne', hVpos.ne']]
  calc ((β / 2) * qExpR τ (H_R l)) / ((β / 2) * (V l : ℝ))
      ≤ (relEntGibbs hτ.hermitian (H_R_herm l) β +
          ferroC * (V l : ℝ) * ((2 : ℝ) ^ ((3 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2))) /
          ((β / 2) * (V l : ℝ)) := div_le_div_of_nonneg_right hcomb hden.le
    _ = (2 / (β * (V l : ℝ))) * relEntGibbs hτ.hermitian (H_R_herm l) β +
        (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * ferroC) * (β ^ (-(3 : ℝ) / 2) / β) := by
          field_simp [hβpos.ne', hVpos.ne']
    _ = _ := by rw [hpow_52]

end SectorTrace

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
