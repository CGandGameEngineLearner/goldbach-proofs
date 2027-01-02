import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.FejerDrift
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.BlockGeom
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SectorTrace
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.TwistBounds
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.DiscreteFourier

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators Matrix ComplexOrder

structure Ensemble (l : ℕ) (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  state : Ω → Mat l
  prob_nn : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω : Ω, prob ω = 1
  state_dens : ∀ ω, IsDensity (state ω)

noncomputable def Ensemble.singleton (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) : Ensemble l Unit where
  prob := fun _ => 1
  state := fun _ => τ
  prob_nn := fun _ => zero_le_one
  prob_sum := by simp
  state_dens := fun _ => hτ

noncomputable def Ensemble.avgState {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) : Mat l :=
  ∑ ω : Ω, (E.prob ω : ℂ) • E.state ω

lemma Ensemble.avgState_dens {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) :
    IsDensity E.avgState :=
  IsDensity.convex_comb Finset.univ E.prob E.state (fun ω _ => E.prob_nn ω) E.prob_sum
    (fun ω _ => E.state_dens ω)

noncomputable def Ensemble.avgExpR {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) (A : Mat l) : ℝ :=
  ∑ ω : Ω, E.prob ω * qExpR (E.state ω) A

lemma Ensemble.avgExpR_eq_qExpR_avgState {l : ℕ} {Ω : Type*} [Fintype Ω]
    (E : Ensemble l Ω) (A : Mat l) :
    E.avgExpR A = qExpR E.avgState A := by
  unfold Ensemble.avgExpR Ensemble.avgState qExpR
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

noncomputable def Ensemble.avgRelEnt {l : ℕ} {Ω : Type*} [Fintype Ω]
    (E : Ensemble l Ω) (β : ℝ) : ℝ :=
  ∑ ω : Ω, E.prob ω * relEntGibbs (E.state_dens ω).hermitian (H_R_herm l) β

lemma Ensemble.avgRelEnt_nonneg {l : ℕ} {Ω : Type*} [Fintype Ω]
    (E : Ensemble l Ω) (β : ℝ) : 0 ≤ E.avgRelEnt β :=
  Finset.sum_nonneg fun ω _ =>
    mul_nonneg (E.prob_nn ω) (relEntGibbs_nonneg (E.state_dens ω) (H_R_herm l) β)

noncomputable def measProb (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (τ : Mat l)
    (k : Fin (8 * M + 1)) : ℝ :=
  (fejerL l w a M k * τ * (fejerL l w a M k)ᴴ).trace.re

noncomputable def measPost (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (τ : Mat l)
    (k : Fin (8 * M + 1)) : Mat l :=
  if 0 < measProb l w a M τ k then
    ((measProb l w a M τ k : ℂ)⁻¹) • (fejerL l w a M k * τ * (fejerL l w a M k)ᴴ)
  else τ

lemma measProb_nonneg (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (k : Fin (8 * M + 1)) : 0 ≤ measProb l w a M τ k :=
  (kraus_relEntGibbs_bound hτ (H_R_herm l) 1 (fejerL l w a M) (fejerL_sq_sum l w a M)).1 k

lemma measProb_sum (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) {τ : Mat l} (hτ : IsDensity τ) :
    ∑ k : Fin (8 * M + 1), measProb l w a M τ k = 1 :=
  (kraus_relEntGibbs_bound hτ (H_R_herm l) 1 (fejerL l w a M) (fejerL_sq_sum l w a M)).2.1

lemma measPost_dens (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (k : Fin (8 * M + 1)) : IsDensity (measPost l w a M τ k) := by
  unfold measPost
  by_cases hp : 0 < measProb l w a M τ k
  · rw [if_pos hp]
    have hmem : k ∈ Finset.univ.filter fun y => 0 < measProb l w a M τ y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩
    exact (kraus_relEntGibbs_bound hτ (H_R_herm l) 1 (fejerL l w a M)
      (fejerL_sq_sum l w a M)).2.2.1 k hmem
  · rw [if_neg hp]; exact hτ

lemma measProb_zero_mat (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {k : Fin (8 * M + 1)} (h0 : measProb l w a M τ k = 0) :
    fejerL l w a M k * τ * (fejerL l w a M k)ᴴ = 0 := by
  have hpsd := hτ.psd.mul_mul_conjTranspose_same (fejerL l w a M k)
  have him : (fejerL l w a M k * τ * (fejerL l w a M k)ᴴ).trace.im = 0 := by
    rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => by simp
  exact hpsd.trace_eq_zero_iff.mp (Complex.ext h0 him)

lemma measProb_mul_qExpR_post (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) {τ : Mat l}
    (hτ : IsDensity τ) (k : Fin (8 * M + 1)) (A : Mat l) :
    measProb l w a M τ k * qExpR (measPost l w a M τ k) A =
      qExpR (fejerL l w a M k * τ * (fejerL l w a M k)ᴴ) A := by
  unfold measPost
  by_cases hp : 0 < measProb l w a M τ k
  · rw [if_pos hp]
    unfold qExpR
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show ((measProb l w a M τ k : ℂ)⁻¹) = (((measProb l w a M τ k)⁻¹ : ℝ) : ℂ) by simp,
      Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  · rw [if_neg hp]
    have h0 : measProb l w a M τ k = 0 :=
      le_antisymm (not_lt.mp hp) (measProb_nonneg l w a M hτ k)
    rw [h0, zero_mul, measProb_zero_mat l w a M hτ h0]
    simp [qExpR]

noncomputable def measStep {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) : Ensemble l (Ω × Fin (8 * M + 1)) where
  prob := fun ωk => E.prob ωk.1 * measProb l w a M (E.state ωk.1) ωk.2
  state := fun ωk => measPost l w a M (E.state ωk.1) ωk.2
  prob_nn := fun ωk => mul_nonneg (E.prob_nn ωk.1) (measProb_nonneg l w a M (E.state_dens ωk.1) ωk.2)
  prob_sum := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ ω : Ω, ∑ k : Fin (8 * M + 1), E.prob ω * measProb l w a M (E.state ω) k = E.prob ω := fun ω => by
      rw [← Finset.mul_sum, measProb_sum l w a M (E.state_dens ω), mul_one]
    simp_rw [h1]
    exact E.prob_sum
  state_dens := fun ωk => measPost_dens l w a M (E.state_dens ωk.1) ωk.2

lemma measStep_marginal {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) (ω : Ω) :
    ∑ k : Fin (8 * M + 1), (measStep E w a M).prob (ω, k) = E.prob ω := by
  dsimp only [measStep]
  rw [← Finset.mul_sum, measProb_sum l w a M (E.state_dens ω), mul_one]

lemma measStep_cond_expR {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) (ω : Ω) (A : Mat l) :
    ∑ k : Fin (8 * M + 1), (measStep E w a M).prob (ω, k) * qExpR ((measStep E w a M).state (ω, k)) A =
      E.prob ω * qExpR (E.state ω) (fejerForget l w a M A) := by
  dsimp only [measStep]
  have h1 : ∀ k : Fin (8 * M + 1),
      E.prob ω * measProb l w a M (E.state ω) k * qExpR (measPost l w a M (E.state ω) k) A =
      E.prob ω * qExpR (fejerL l w a M k * E.state ω * (fejerL l w a M k)ᴴ) A := fun k => by
    rw [mul_assoc, measProb_mul_qExpR_post l w a M (E.state_dens ω) k A]
  simp_rw [h1, ← Finset.mul_sum, ← qExpR_fejerForget_eq_sum_kraus]

lemma measStep_avgExpR {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) (A : Mat l) :
    (measStep E w a M).avgExpR A = E.avgExpR (fejerForget l w a M A) := by
  unfold Ensemble.avgExpR
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun ω _ => measStep_cond_expR E w a M ω A

private lemma trace_L_rho_L_sq {n : Type*} [Fintype n] [DecidableEq n]
    (L ρ D : Matrix n n ℂ) :
    (L * ρ * L * (D * D)).trace = (ρ * (L * D * D * L)).trace := by
  calc (L * ρ * L * (D * D)).trace
      = (L * (ρ * (L * (D * D)))).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * (L * (D * D)) * L).trace := Matrix.trace_mul_comm _ _
    _ = (ρ * (L * D * D * L)).trace := by simp only [Matrix.mul_assoc]

private lemma kraus_relEntGibbs_shannon_step {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ι : Type*} [Fintype ι] {ρ H : Matrix n n ℂ} (hρ : IsDensity ρ) (hH : H.IsHermitian) (β : ℝ)
    (K : ι → Matrix n n ℂ) (hK : ∑ y, (K y)ᴴ * K y = 1)
    (p : ι → ℝ) (hp : ∀ y, p y = (K y * ρ * (K y)ᴴ).trace.re)
    (post : ι → Matrix n n ℂ) (hpost_d : ∀ y, IsDensity (post y))
    (hpost_eq : ∀ y, 0 < p y → post y = ((p y : ℂ)⁻¹) • (K y * ρ * (K y)ᴴ)) :
    ∑ y, p y * relEntGibbs (hpost_d y).hermitian hH β ≤
      relEntGibbs hρ.hermitian hH β +
      β * ((∑ y, qExpR (K y * ρ * (K y)ᴴ) H) - qExpR ρ H) +
      (-(∑ y, p y * Real.log (p y))) := by
  have hpeq : p = fun y => (K y * ρ * (K y)ᴴ).trace.re := funext hp
  subst hpeq
  have hkb := kraus_relEntGibbs_bound hρ hH β K hK
  set p : ι → ℝ := fun y => (K y * ρ * (K y)ᴴ).trace.re
  set S : Finset ι := Finset.univ.filter fun y => 0 < p y
  have hlhs_eq : ∑ y, p y * relEntGibbs (hpost_d y).hermitian hH β =
      ∑ y ∈ S, p y * (if hy : y ∈ S then
        relEntGibbs (((hρ.psd.mul_mul_conjTranspose_same (K y)).smul
          (ofReal_nonneg_complex (inv_nonneg.mpr (Finset.mem_filter.mp hy).2.le))).isHermitian) hH β
        else 0) := by
    have hsub : ∑ y, p y * relEntGibbs (hpost_d y).hermitian hH β =
        ∑ y ∈ S, p y * relEntGibbs (hpost_d y).hermitian hH β := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
      have h0 : p y = 0 := le_antisymm
        (not_lt.mp fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hkb.1 y)
      rw [h0, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [dif_pos hy]
    refine congrArg (p y * ·) ?_
    have hpos : 0 < p y := (Finset.mem_filter.mp hy).2
    have hmat : post y = (((p y)⁻¹ : ℝ) : ℂ) • (K y * ρ * (K y)ᴴ) := by
      rw [hpost_eq y hpos, Complex.ofReal_inv]
    have hrel_congr : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian), A = B →
        relEntGibbs hA hH β = relEntGibbs hB hH β := fun _ _ heq => by subst heq; rfl
    exact hrel_congr _ _ hmat
  have hsh_eq : ∑ y ∈ S, -(p y * Real.log (p y)) = -(∑ y, p y * Real.log (p y)) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
    have h0 : p y = 0 := le_antisymm
      (not_lt.mp fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hkb.1 y)
    rw [h0, zero_mul]
  rw [hlhs_eq, ← hsh_eq]
  exact hkb.2.2.2

lemma measStep_accuracy {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (hw : ∑ x : X l, |w x| ≤ 1) (a : Fin 3) {M : ℕ} (hM : 1 ≤ M) :
    ∑ ωk : Ω × Fin (8 * M + 1), (measStep E w a M).prob ωk *
      qExpR ((measStep E w a M).state ωk)
        ((F_op l w a - (yGrid M ωk.2 : ℂ) • 1) * (F_op l w a - (yGrid M ωk.2 : ℂ) • 1)) ≤
      48 / (M : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hω : ∀ ω : Ω,
      ∑ k : Fin (8 * M + 1), (measStep E w a M).prob (ω, k) *
        qExpR ((measStep E w a M).state (ω, k))
          ((F_op l w a - (yGrid M k : ℂ) • 1) * (F_op l w a - (yGrid M k : ℂ) • 1)) ≤
        E.prob ω * (48 / (M : ℝ) ^ 2) := fun ω => by
    dsimp only [measStep]
    have hterm : ∀ k : Fin (8 * M + 1),
        E.prob ω * measProb l w a M (E.state ω) k *
          qExpR (measPost l w a M (E.state ω) k)
            ((F_op l w a - (yGrid M k : ℂ) • 1) * (F_op l w a - (yGrid M k : ℂ) • 1)) =
        E.prob ω * qExpR (E.state ω)
          (fejerL l w a M k * (F_op l w a - (yGrid M k : ℂ) • 1) *
            (F_op l w a - (yGrid M k : ℂ) • 1) * fejerL l w a M k) := fun k => by
      rw [mul_assoc, measProb_mul_qExpR_post l w a M (E.state_dens ω) k]
      refine congrArg (E.prob ω * ·) ?_
      unfold qExpR
      refine congrArg Complex.re ?_
      rw [(fejerL_herm l w a M k).eq]
      exact trace_L_rho_L_sq (fejerL l w a M k) (E.state ω) (F_op l w a - (yGrid M k : ℂ) • 1)
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fejer_accuracy l (E.state_dens ω) w hw a hM) (E.prob_nn ω)
  refine (Finset.sum_le_sum fun ω _ => hω ω).trans ?_
  rw [← Finset.sum_mul, E.prob_sum, one_mul]

lemma measStep_relEnt_shannon {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) (β : ℝ) :
    (measStep E w a M).avgRelEnt β ≤
      E.avgRelEnt β + β * E.avgExpR (fejerForget l w a M (H_R l) - H_R l) +
        ∑ ω : Ω, E.prob ω * (-(∑ k : Fin (8 * M + 1),
          measProb l w a M (E.state ω) k * Real.log (measProb l w a M (E.state ω) k))) := by
  unfold Ensemble.avgRelEnt
  rw [Fintype.sum_prod_type]
  have hω : ∀ ω : Ω,
      ∑ k : Fin (8 * M + 1), (measStep E w a M).prob (ω, k) *
        relEntGibbs ((measStep E w a M).state_dens (ω, k)).hermitian (H_R_herm l) β ≤
      E.prob ω * relEntGibbs (E.state_dens ω).hermitian (H_R_herm l) β +
      β * (E.prob ω * qExpR (E.state ω) (fejerForget l w a M (H_R l) - H_R l)) +
      E.prob ω * (-(∑ k : Fin (8 * M + 1),
        measProb l w a M (E.state ω) k * Real.log (measProb l w a M (E.state ω) k))) := fun ω => by
    have hstep := kraus_relEntGibbs_shannon_step (E.state_dens ω) (H_R_herm l) β
      (fejerL l w a M) (fejerL_sq_sum l w a M)
      (measProb l w a M (E.state ω)) (fun _ => rfl)
      (measPost l w a M (E.state ω)) (measPost_dens l w a M (E.state_dens ω))
      (fun k hk => by unfold measPost; rw [if_pos hk])
    have hE_eq : (∑ k : Fin (8 * M + 1),
          qExpR (fejerL l w a M k * E.state ω * (fejerL l w a M k)ᴴ) (H_R l)) -
        qExpR (E.state ω) (H_R l) =
        qExpR (E.state ω) (fejerForget l w a M (H_R l) - H_R l) := by
      rw [← qExpR_fejerForget_eq_sum_kraus]
      unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hE_eq] at hstep
    have hlhs : ∑ k : Fin (8 * M + 1), (measStep E w a M).prob (ω, k) *
        relEntGibbs ((measStep E w a M).state_dens (ω, k)).hermitian (H_R_herm l) β =
        E.prob ω * ∑ k : Fin (8 * M + 1), measProb l w a M (E.state ω) k *
          relEntGibbs (measPost_dens l w a M (E.state_dens ω) k).hermitian (H_R_herm l) β := by
      dsimp only [measStep]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [hlhs]
    have hmul := mul_le_mul_of_nonneg_left hstep (E.prob_nn ω)
    linarith
  refine (Finset.sum_le_sum fun ω _ => hω ω).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma measStep_relEnt_uncond {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) (M : ℕ) (β : ℝ) :
    (measStep E w a M).avgRelEnt β ≤
      E.avgRelEnt β + β * E.avgExpR (fejerForget l w a M (H_R l) - H_R l) +
        Real.log ((8 * M + 1 : ℕ) : ℝ) := by
  refine (measStep_relEnt_shannon E w a M β).trans ?_
  have hsh : ∑ ω : Ω, E.prob ω * (-(∑ k : Fin (8 * M + 1),
      measProb l w a M (E.state ω) k * Real.log (measProb l w a M (E.state ω) k))) ≤
      Real.log ((8 * M + 1 : ℕ) : ℝ) := by
    have h1 : ∀ ω : Ω, E.prob ω * (-(∑ k : Fin (8 * M + 1),
        measProb l w a M (E.state ω) k * Real.log (measProb l w a M (E.state ω) k))) ≤
        E.prob ω * Real.log ((8 * M + 1 : ℕ) : ℝ) := fun ω => by
      refine mul_le_mul_of_nonneg_left ?_ (E.prob_nn ω)
      have hb := shannon_le_log_card (measProb l w a M (E.state ω))
        (measProb_nonneg l w a M (E.state_dens ω)) (measProb_sum l w a M (E.state_dens ω))
      simpa [Fintype.card_fin] using hb
    refine (Finset.sum_le_sum fun ω _ => h1 ω).trans ?_
    rw [← Finset.sum_mul, E.prob_sum, one_mul]
  linarith

lemma measStep_relEnt_pred {l : ℕ} {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) {M : ℕ} (hM : 1 ≤ M) (β : ℝ) (pred : Ω → ℝ) :
    (measStep E w a M).avgRelEnt β ≤
      E.avgRelEnt β + β * E.avgExpR (fejerForget l w a M (H_R l) - H_R l) +
        Real.log 10 + (M : ℝ) ^ 2 * ∑ ωk : Ω × Fin (8 * M + 1),
          (measStep E w a M).prob ωk * (yGrid M ωk.2 - pred ωk.1) ^ 2 := by
  refine (measStep_relEnt_shannon E w a M β).trans ?_
  have hsh : ∑ ω : Ω, E.prob ω * (-(∑ k : Fin (8 * M + 1),
      measProb l w a M (E.state ω) k * Real.log (measProb l w a M (E.state ω) k))) ≤
      Real.log 10 + (M : ℝ) ^ 2 * ∑ ωk : Ω × Fin (8 * M + 1),
        (measStep E w a M).prob ωk * (yGrid M ωk.2 - pred ωk.1) ^ 2 := by
    have h1 : ∀ ω : Ω, E.prob ω * (-(∑ k : Fin (8 * M + 1),
        measProb l w a M (E.state ω) k * Real.log (measProb l w a M (E.state ω) k))) ≤
        E.prob ω * Real.log 10 + (M : ℝ) ^ 2 * ∑ k : Fin (8 * M + 1),
          (measStep E w a M).prob (ω, k) * (yGrid M k - pred ω) ^ 2 := fun ω => by
      have hb := shannon_le_pred hM (pred ω) (measProb l w a M (E.state ω))
        (measProb_nonneg l w a M (E.state_dens ω)) (measProb_sum l w a M (E.state_dens ω))
      have hm := mul_le_mul_of_nonneg_left hb (E.prob_nn ω)
      have heq : E.prob ω * ((M : ℝ) ^ 2 * ∑ k : Fin (8 * M + 1),
          measProb l w a M (E.state ω) k * (yGrid M k - pred ω) ^ 2) =
          (M : ℝ) ^ 2 * ∑ k : Fin (8 * M + 1),
            (measStep E w a M).prob (ω, k) * (yGrid M k - pred ω) ^ 2 := by
        dsimp only [measStep]
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    refine (Finset.sum_le_sum fun ω _ => h1 ω).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, E.prob_sum, one_mul, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
  linarith

def SeqRec (M : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin (8 * M + 1) × SeqRec M n

instance instFintypeSeqRec (M : ℕ) : ∀ n : ℕ, Fintype (SeqRec M n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI := instFintypeSeqRec M n
    inferInstanceAs (Fintype (Fin (8 * M + 1) × SeqRec M n))

instance instNonemptySeqRec (M : ℕ) : ∀ n : ℕ, Nonempty (SeqRec M n)
  | 0 => ⟨PUnit.unit⟩
  | n + 1 =>
    letI := instNonemptySeqRec M n
    ⟨(⟨0, by omega⟩, Classical.arbitrary _)⟩

instance instUniqueSeqRecZero (M : ℕ) : Unique (SeqRec M 0) :=
  inferInstanceAs (Unique PUnit)

lemma sum_seqRec_zero {M : ℕ} {α : Type*} [AddCommMonoid α] (f : SeqRec M 0 → α) :
    ∑ r : SeqRec M 0, f r = f PUnit.unit :=
  Fintype.sum_unique f

lemma sum_seqRec_nil {M : ℕ} {β : Type*} {α : Type*} [AddCommMonoid α]
    (f : SeqRec M ([] : List β).length → α) :
    ∑ r : SeqRec M ([] : List β).length, f r = f PUnit.unit :=
  sum_seqRec_zero f

def readRec {M : ℕ} : ∀ {n : ℕ}, SeqRec M n → Fin n → Fin (8 * M + 1)
  | 0, _, i => Fin.elim0 i
  | _ + 1, (k, r), i => Fin.cases k (fun j => readRec r j) i

noncomputable def applyList {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ) :
    ∀ (L : List ((X l → ℝ) × Fin 3)), Ensemble l Ω → Ensemble l (Ω × SeqRec M L.length)
  | [], E =>
    { prob := fun ωu => E.prob ωu.1
      state := fun ωu => E.state ωu.1
      prob_nn := fun ωu => E.prob_nn ωu.1
      prob_sum := by rw [Fintype.sum_prod_type]; simp_rw [sum_seqRec_nil]; exact E.prob_sum
      state_dens := fun ωu => E.state_dens ωu.1 }
  | wa :: L', E =>
    let E1 := measStep E wa.1 wa.2 M
    let E2 := applyList M L' E1
    { prob := fun ωkr => E2.prob ((ωkr.1, ωkr.2.1), ωkr.2.2)
      state := fun ωkr => E2.state ((ωkr.1, ωkr.2.1), ωkr.2.2)
      prob_nn := fun ωkr => E2.prob_nn _
      prob_sum := by
        let e : (Ω × (Fin (8 * M + 1) × SeqRec M L'.length)) ≃
            ((Ω × Fin (8 * M + 1)) × SeqRec M L'.length) :=
          (Equiv.prodAssoc Ω (Fin (8 * M + 1)) (SeqRec M L'.length)).symm
        exact (Equiv.sum_comp e E2.prob).trans E2.prob_sum
      state_dens := fun ωkr => E2.state_dens _ }

lemma applyList_marginal {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ) :
    ∀ (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω) (ω : Ω),
      ∑ r : SeqRec M L.length, (applyList M L E).prob (ω, r) = E.prob ω
  | [], E, ω => by dsimp only [applyList]; exact sum_seqRec_nil _
  | wa :: L', E, ω => by
    change ∑ kr : Fin (8 * M + 1) × SeqRec M L'.length,
        (applyList M L' (measStep E wa.1 wa.2 M)).prob ((ω, kr.1), kr.2) = E.prob ω
    rw [Fintype.sum_prod_type]
    simp_rw [applyList_marginal M L' (measStep E wa.1 wa.2 M)]
    exact measStep_marginal E wa.1 wa.2 M ω

lemma applyList_cond_supp_drift {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ)
    {S : Finset (X l)} :
    ∀ (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω) (ω : Ω) (A : Mat l),
      IsSupportedOn l S A →
      |∑ r : SeqRec M L.length, (applyList M L E).prob (ω, r) *
          qExpR ((applyList M L E).state (ω, r)) A -
        E.prob ω * qExpR (E.state ω) A| ≤
        E.prob ω * (2 * (4 : ℝ) ^ S.card * (M : ℝ) ^ 2 * opNorm A *
          (L.map (fun wa => (∑ x ∈ S, |wa.1 x|) ^ 2)).sum)
  | [], E, ω, A, _ => by dsimp only [applyList]; rw [sum_seqRec_nil]; simp
  | wa :: L', E, ω, A, hA => by
    set E1 := measStep E wa.1 wa.2 M
    have hsum_eq : ∑ r : SeqRec M (wa :: L').length,
        (applyList M (wa :: L') E).prob (ω, r) * qExpR ((applyList M (wa :: L') E).state (ω, r)) A =
        ∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') * qExpR ((applyList M L' E1).state ((ω, k), r')) A := by
      change ∑ kr : Fin (8 * M + 1) × SeqRec M L'.length,
        (applyList M L' E1).prob ((ω, kr.1), kr.2) * qExpR ((applyList M L' E1).state ((ω, kr.1), kr.2)) A = _
      exact Fintype.sum_prod_type _
    rw [hsum_eq]
    have hmid := measStep_cond_expR E wa.1 wa.2 M ω A
    have hstep1 : |∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
        (applyList M L' E1).prob ((ω, k), r') * qExpR ((applyList M L' E1).state ((ω, k), r')) A -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) A| ≤
        E.prob ω * (2 * (4 : ℝ) ^ S.card * (M : ℝ) ^ 2 * opNorm A *
          (L'.map (fun wa => (∑ x ∈ S, |wa.1 x|) ^ 2)).sum) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => applyList_cond_supp_drift M L' E1 (ω, k) A hA).trans ?_
      rw [← Finset.sum_mul, measStep_marginal E wa.1 wa.2 M ω]
    have hstep0 : |∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) A -
        E.prob ω * qExpR (E.state ω) A| ≤
        E.prob ω * (2 * (4 : ℝ) ^ S.card * (M : ℝ) ^ 2 * opNorm A *
          (∑ x ∈ S, |wa.1 x|) ^ 2) := by
      rw [hmid, ← mul_sub, abs_mul, abs_of_nonneg (E.prob_nn ω)]
      refine mul_le_mul_of_nonneg_left ?_ (E.prob_nn ω)
      have hqsub : qExpR (E.state ω) (fejerForget l wa.1 wa.2 M A) - qExpR (E.state ω) A =
          qExpR (E.state ω) (fejerForget l wa.1 wa.2 M A - A) := by
        unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [hqsub]
      refine (abs_qExpR_le_opNorm (E.state_dens ω) _).trans ?_
      exact (fejerForget_drift_supp wa.1 wa.2 M hA).trans_eq (by ring)
    have htri := abs_add_le
      ((∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') * qExpR ((applyList M L' E1).state ((ω, k), r')) A) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) A)
      ((∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) A) -
        E.prob ω * qExpR (E.state ω) A)
    have hcomb : ((∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') * qExpR ((applyList M L' E1).state ((ω, k), r')) A) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) A) +
      ((∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) A) -
        E.prob ω * qExpR (E.state ω) A) =
      (∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') * qExpR ((applyList M L' E1).state ((ω, k), r')) A) -
        E.prob ω * qExpR (E.state ω) A := by ring
    rw [hcomb] at htri
    simp only [List.map_cons, List.sum_cons]
    linarith

lemma applyList_avg_supp_drift {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ)
    {S : Finset (X l)} (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω)
    {A : Mat l} (hA : IsSupportedOn l S A) :
    |(applyList M L E).avgExpR A - E.avgExpR A| ≤
      2 * (4 : ℝ) ^ S.card * (M : ℝ) ^ 2 * opNorm A *
        (L.map (fun wa => (∑ x ∈ S, |wa.1 x|) ^ 2)).sum := by
  unfold Ensemble.avgExpR
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun ω _ => applyList_cond_supp_drift M L E ω A hA).trans ?_
  rw [← Finset.sum_mul, E.prob_sum, one_mul]

lemma applyList_cond_h_bond_drift {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ)
    {x y : X l} (hxy : x ≠ y) :
    ∀ (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω) (ω : Ω),
      |∑ r : SeqRec M L.length, (applyList M L E).prob (ω, r) *
          qExpR ((applyList M L E).state (ω, r)) (h_bond l x y) -
        E.prob ω * qExpR (E.state ω) (h_bond l x y)| ≤
        E.prob ω * ((M : ℝ) ^ 2 * (L.map (fun wa => (wa.1 x - wa.1 y) ^ 2)).sum)
  | [], E, ω => by dsimp only [applyList]; rw [sum_seqRec_nil]; simp
  | wa :: L', E, ω => by
    set E1 := measStep E wa.1 wa.2 M
    have hsum_eq : ∑ r : SeqRec M (wa :: L').length,
        (applyList M (wa :: L') E).prob (ω, r) *
          qExpR ((applyList M (wa :: L') E).state (ω, r)) (h_bond l x y) =
        ∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (h_bond l x y) := by
      change ∑ kr : Fin (8 * M + 1) × SeqRec M L'.length,
        (applyList M L' E1).prob ((ω, kr.1), kr.2) *
          qExpR ((applyList M L' E1).state ((ω, kr.1), kr.2)) (h_bond l x y) = _
      exact Fintype.sum_prod_type _
    rw [hsum_eq]
    have hmid := measStep_cond_expR E wa.1 wa.2 M ω (h_bond l x y)
    have hstep1 : |∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
        (applyList M L' E1).prob ((ω, k), r') *
          qExpR ((applyList M L' E1).state ((ω, k), r')) (h_bond l x y) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (h_bond l x y)| ≤
        E.prob ω * ((M : ℝ) ^ 2 * (L'.map (fun wa => (wa.1 x - wa.1 y) ^ 2)).sum) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => applyList_cond_h_bond_drift M hxy L' E1 (ω, k)).trans ?_
      rw [← Finset.sum_mul, measStep_marginal E wa.1 wa.2 M ω]
    have hstep0 : |∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (h_bond l x y) -
        E.prob ω * qExpR (E.state ω) (h_bond l x y)| ≤
        E.prob ω * ((M : ℝ) ^ 2 * (wa.1 x - wa.1 y) ^ 2) := by
      rw [hmid, ← mul_sub, abs_mul, abs_of_nonneg (E.prob_nn ω)]
      refine mul_le_mul_of_nonneg_left ?_ (E.prob_nn ω)
      have hqsub : qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (h_bond l x y)) -
          qExpR (E.state ω) (h_bond l x y) =
          qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (h_bond l x y) - h_bond l x y) := by
        unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [hqsub]
      exact (abs_qExpR_le_opNorm (E.state_dens ω) _).trans (fejerForget_h_bond_drift l wa.1 wa.2 M hxy)
    have htri := abs_add_le
      ((∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (h_bond l x y)) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (h_bond l x y))
      ((∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (h_bond l x y)) -
        E.prob ω * qExpR (E.state ω) (h_bond l x y))
    have hcomb : ((∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (h_bond l x y)) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (h_bond l x y)) +
      ((∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (h_bond l x y)) -
        E.prob ω * qExpR (E.state ω) (h_bond l x y)) =
      (∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (h_bond l x y)) -
        E.prob ω * qExpR (E.state ω) (h_bond l x y) := by ring
    rw [hcomb] at htri
    simp only [List.map_cons, List.sum_cons]
    linarith

lemma Ensemble.avgExpR_H_R_eq_sum {l : ℕ} {Ω : Type*} [Fintype Ω] (F : Ensemble l Ω) :
    F.avgExpR (H_R l) = ∑ e : E l, F.avgExpR (h_bond l e.1 (tip e)) := by
  unfold Ensemble.avgExpR
  simp_rw [qExpR_H_R_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma applyList_H_R_drift {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ)
    (L : List ((X l → ℝ) × Fin 3)) (Ens : Ensemble l Ω) :
    |(applyList M L Ens).avgExpR (H_R l) - Ens.avgExpR (H_R l)| ≤
      (M : ℝ) ^ 2 * ∑ e : E l, (L.map (fun wa => (wa.1 e.1 - wa.1 (tip e)) ^ 2)).sum := by
  rw [Ensemble.avgExpR_H_R_eq_sum, Ensemble.avgExpR_H_R_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  unfold Ensemble.avgExpR
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun ω _ => applyList_cond_h_bond_drift M (site_ne_tip e) L Ens ω).trans ?_
  rw [← Finset.sum_mul, Ens.prob_sum, one_mul]

lemma applyList_relEnt_uncond {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ) (β : ℝ) :
    ∀ (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω),
      (applyList M L E).avgRelEnt β ≤
        E.avgRelEnt β + β * ((applyList M L E).avgExpR (H_R l) - E.avgExpR (H_R l)) +
          (L.length : ℝ) * Real.log ((8 * M + 1 : ℕ) : ℝ)
  | [], E => by
    have h1 : (applyList M [] E).avgRelEnt β = E.avgRelEnt β := by
      unfold Ensemble.avgRelEnt; rw [Fintype.sum_prod_type]; simp_rw [sum_seqRec_nil]; rfl
    have h2 : (applyList M [] E).avgExpR (H_R l) = E.avgExpR (H_R l) := by
      unfold Ensemble.avgExpR; rw [Fintype.sum_prod_type]; simp_rw [sum_seqRec_nil]; rfl
    rw [h1, h2]; simp
  | wa :: L', E => by
    set E1 := measStep E wa.1 wa.2 M
    have he_re : (applyList M (wa :: L') E).avgRelEnt β = (applyList M L' E1).avgRelEnt β := by
      unfold Ensemble.avgRelEnt
      let e : (Ω × (Fin (8 * M + 1) × SeqRec M L'.length)) ≃
          ((Ω × Fin (8 * M + 1)) × SeqRec M L'.length) :=
        (Equiv.prodAssoc Ω (Fin (8 * M + 1)) (SeqRec M L'.length)).symm
      exact Equiv.sum_comp e (fun p => (applyList M L' E1).prob p *
        relEntGibbs ((applyList M L' E1).state_dens p).hermitian (H_R_herm l) β)
    have he_en : (applyList M (wa :: L') E).avgExpR (H_R l) = (applyList M L' E1).avgExpR (H_R l) := by
      unfold Ensemble.avgExpR
      let e : (Ω × (Fin (8 * M + 1) × SeqRec M L'.length)) ≃
          ((Ω × Fin (8 * M + 1)) × SeqRec M L'.length) :=
        (Equiv.prodAssoc Ω (Fin (8 * M + 1)) (SeqRec M L'.length)).symm
      exact Equiv.sum_comp e (fun p => (applyList M L' E1).prob p *
        qExpR ((applyList M L' E1).state p) (H_R l))
    rw [he_re, he_en]
    have ih := applyList_relEnt_uncond M β L' E1
    have h0 : E1.avgRelEnt β ≤ E.avgRelEnt β + β * E.avgExpR (fejerForget l wa.1 wa.2 M (H_R l) - H_R l) +
        Real.log ((8 * M + 1 : ℕ) : ℝ) := measStep_relEnt_uncond E wa.1 wa.2 M β
    have hdiff : E.avgExpR (fejerForget l wa.1 wa.2 M (H_R l) - H_R l) =
        E1.avgExpR (H_R l) - E.avgExpR (H_R l) := by
      rw [measStep_avgExpR]
      unfold Ensemble.avgExpR
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_sub]
      congr 1; unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hdiff] at h0
    have hlen : ((wa :: L').length : ℝ) = (L'.length : ℝ) + 1 := by simp
    rw [hlen]
    have halg1 : β * ((applyList M L' E1).avgExpR (H_R l) - E1.avgExpR (H_R l)) +
        β * (E1.avgExpR (H_R l) - E.avgExpR (H_R l)) =
        β * ((applyList M L' E1).avgExpR (H_R l) - E.avgExpR (H_R l)) := by ring
    have halg2 : ((L'.length : ℝ) + 1) * Real.log ((8 * M + 1 : ℕ) : ℝ) =
        (L'.length : ℝ) * Real.log ((8 * M + 1 : ℕ) : ℝ) + Real.log ((8 * M + 1 : ℕ) : ℝ) := by ring
    linarith

lemma applyList_relEnt_pred {l : ℕ} {Ω : Type*} [Fintype Ω] {M : ℕ} (hM : 1 ≤ M) (β : ℝ) :
    ∀ (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω) (pred : Fin L.length → Ω → ℝ),
      (applyList M L E).avgRelEnt β ≤
        E.avgRelEnt β + β * ((applyList M L E).avgExpR (H_R l) - E.avgExpR (H_R l)) +
          (L.length : ℝ) * Real.log 10 +
          (M : ℝ) ^ 2 * ∑ i : Fin L.length, ∑ ωr : Ω × SeqRec M L.length,
            (applyList M L E).prob ωr * (yGrid M (readRec ωr.2 i) - pred i ωr.1) ^ 2
  | [], E, _ => by
    have h1 : (applyList M [] E).avgRelEnt β = E.avgRelEnt β := by
      unfold Ensemble.avgRelEnt; rw [Fintype.sum_prod_type]; simp_rw [sum_seqRec_nil]; rfl
    have h2 : (applyList M [] E).avgExpR (H_R l) = E.avgExpR (H_R l) := by
      unfold Ensemble.avgExpR; rw [Fintype.sum_prod_type]; simp_rw [sum_seqRec_nil]; rfl
    rw [h1, h2]; simp
  | wa :: L', E, pred => by
    set E1 := measStep E wa.1 wa.2 M
    let e : (Ω × (Fin (8 * M + 1) × SeqRec M L'.length)) ≃
        ((Ω × Fin (8 * M + 1)) × SeqRec M L'.length) :=
      (Equiv.prodAssoc Ω (Fin (8 * M + 1)) (SeqRec M L'.length)).symm
    have he_re : (applyList M (wa :: L') E).avgRelEnt β = (applyList M L' E1).avgRelEnt β :=
      Equiv.sum_comp e (fun p => (applyList M L' E1).prob p *
        relEntGibbs ((applyList M L' E1).state_dens p).hermitian (H_R_herm l) β)
    have he_en : (applyList M (wa :: L') E).avgExpR (H_R l) = (applyList M L' E1).avgExpR (H_R l) :=
      Equiv.sum_comp e (fun p => (applyList M L' E1).prob p *
        qExpR ((applyList M L' E1).state p) (H_R l))
    rw [he_re, he_en]
    have ih := applyList_relEnt_pred hM β L' E1 (fun j ωk => pred j.succ ωk.1)
    have h0 : E1.avgRelEnt β ≤ E.avgRelEnt β + β * E.avgExpR (fejerForget l wa.1 wa.2 M (H_R l) - H_R l) +
        Real.log 10 + (M : ℝ) ^ 2 * ∑ ωk : Ω × Fin (8 * M + 1),
          E1.prob ωk * (yGrid M ωk.2 - pred 0 ωk.1) ^ 2 :=
      measStep_relEnt_pred E wa.1 wa.2 hM β (fun ω => pred 0 ω)
    have hdiff : E.avgExpR (fejerForget l wa.1 wa.2 M (H_R l) - H_R l) =
        E1.avgExpR (H_R l) - E.avgExpR (H_R l) := by
      rw [measStep_avgExpR]
      unfold Ensemble.avgExpR
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_sub]
      congr 1; unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hdiff] at h0
    have hsum_split : ∑ i : Fin (wa :: L').length, ∑ ωr : Ω × SeqRec M (wa :: L').length,
        (applyList M (wa :: L') E).prob ωr * (yGrid M (readRec ωr.2 i) - pred i ωr.1) ^ 2 =
        (∑ ωk : Ω × Fin (8 * M + 1), E1.prob ωk * (yGrid M ωk.2 - pred 0 ωk.1) ^ 2) +
        ∑ j : Fin L'.length, ∑ ωkr : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length,
          (applyList M L' E1).prob ωkr * (yGrid M (readRec ωkr.2 j) - pred j.succ ωkr.1.1) ^ 2 := by
      change ∑ i : Fin (L'.length + 1), ∑ ωr : Ω × SeqRec M (L'.length + 1),
        (applyList M (wa :: L') E).prob ωr * (yGrid M (readRec ωr.2 i) - pred i ωr.1) ^ 2 = _
      rw [Fin.sum_univ_succ]
      congr 1
      · change ∑ ωkr : Ω × (Fin (8 * M + 1) × SeqRec M L'.length),
            (applyList M L' E1).prob ((ωkr.1, ωkr.2.1), ωkr.2.2) *
              (yGrid M ωkr.2.1 - pred 0 ωkr.1) ^ 2 = _
        trans ∑ p : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length,
            (applyList M L' E1).prob p * (yGrid M p.1.2 - pred 0 p.1.1) ^ 2
        · exact Equiv.sum_comp e (fun p : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length =>
            (applyList M L' E1).prob p * (yGrid M p.1.2 - pred 0 p.1.1) ^ 2)
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ωk _ => ?_
          dsimp only
          rw [← Finset.sum_mul, applyList_marginal M L' E1 ωk]
      · refine Finset.sum_congr rfl fun j _ => ?_
        exact Equiv.sum_comp e (fun p : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length =>
          (applyList M L' E1).prob p * (yGrid M (readRec p.2 j) - pred j.succ p.1.1) ^ 2)
    rw [hsum_split]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have halg1 : β * ((applyList M L' E1).avgExpR (H_R l) - E1.avgExpR (H_R l)) +
        β * (E1.avgExpR (H_R l) - E.avgExpR (H_R l)) =
        β * ((applyList M L' E1).avgExpR (H_R l) - E.avgExpR (H_R l)) := by ring
    have halg2 : ((L'.length : ℝ) + 1) * Real.log 10 = (L'.length : ℝ) * Real.log 10 + Real.log 10 := by ring
    have halg3 : (M : ℝ) ^ 2 *
        ((∑ ωk : Ω × Fin (8 * M + 1), E1.prob ωk * (yGrid M ωk.2 - pred 0 ωk.1) ^ 2) +
          ∑ j : Fin L'.length, ∑ ωkr : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length,
            (applyList M L' E1).prob ωkr * (yGrid M (readRec ωkr.2 j) - pred j.succ ωkr.1.1) ^ 2) =
        (M : ℝ) ^ 2 * (∑ ωk : Ω × Fin (8 * M + 1), E1.prob ωk * (yGrid M ωk.2 - pred 0 ωk.1) ^ 2) +
        (M : ℝ) ^ 2 * (∑ j : Fin L'.length, ∑ ωkr : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length,
            (applyList M L' E1).prob ωkr * (yGrid M (readRec ωkr.2 j) - pred j.succ ωkr.1.1) ^ 2) := by ring
    linarith

private lemma Ensemble.avgExpR_F_sub_sq {l : ℕ} {Ω : Type*} [Fintype Ω] (F : Ensemble l Ω)
    (w : X l → ℝ) (a : Fin 3) (y : ℝ) :
    F.avgExpR ((F_op l w a - (y : ℂ) • 1) * (F_op l w a - (y : ℂ) • 1)) =
      (∑ x : X l, ∑ z : X l, (w x * w z) * F.avgExpR (sigma l x a * sigma l z a)) -
      (∑ x : X l, (2 * y * w x) * F.avgExpR (sigma l x a)) + y ^ 2 := by
  have hexp : (F_op l w a - (y : ℂ) • 1) * (F_op l w a - (y : ℂ) • 1) =
      (∑ x : X l, ∑ z : X l, ((w x * w z : ℝ) : ℂ) • (sigma l x a * sigma l z a)) -
      (∑ x : X l, ((2 * y * w x : ℝ) : ℂ) • sigma l x a) + ((y ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    have hF2 : F_op l w a * F_op l w a =
        ∑ x : X l, ∑ z : X l, ((w x * w z : ℝ) : ℂ) • (sigma l x a * sigma l z a) := by
      unfold F_op
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    rw [hF2]
    unfold F_op
    ext η ζ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.one_apply, smul_eq_mul]
    have h2 : ∑ x : X l, ((2 * y * w x : ℝ) : ℂ) * sigma l x a η ζ =
        (y : ℂ) * ∑ x : X l, (w x : ℂ) * sigma l x a η ζ +
        (y : ℂ) * ∑ x : X l, (w x : ℂ) * sigma l x a η ζ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by push_cast; ring
    rw [h2]; push_cast; ring
  rw [hexp, Ensemble.avgExpR_eq_qExpR_avgState]
  have h1 : qExpR F.avgState ((((y ^ 2 : ℝ) : ℂ) • (1 : Mat l))) = y ^ 2 := by
    unfold qExpR; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      F.avgState_dens.tr_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hq_add : ∀ A B : Mat l, qExpR F.avgState (A + B) = qExpR F.avgState A + qExpR F.avgState B :=
    fun A B => by unfold qExpR; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have hq_sub : ∀ A B : Mat l, qExpR F.avgState (A - B) = qExpR F.avgState A - qExpR F.avgState B :=
    fun A B => by unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [hq_add, hq_sub, h1, qExpR_sum, qExpR_sum]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [qExpR_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [qExpR_smul_real, Ensemble.avgExpR_eq_qExpR_avgState]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [qExpR_smul_real, Ensemble.avgExpR_eq_qExpR_avgState]

lemma applyList_F_sq_drift {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ)
    (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω)
    (w : X l → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : X l, w x = 1)
    (a : Fin 3) (y : ℝ) (hy : |y| ≤ 4) (W_ov : ℝ)
    (hWov : ∀ x : X l, (L.map (fun wa => wa.1 x ^ 2)).sum ≤ W_ov) :
    |(applyList M L E).avgExpR ((F_op l w a - (y : ℂ) • 1) * (F_op l w a - (y : ℂ) • 1)) -
      E.avgExpR ((F_op l w a - (y : ℂ) • 1) * (F_op l w a - (y : ℂ) • 1))| ≤
      192 * (M : ℝ) ^ 2 * W_ov := by
  rw [Ensemble.avgExpR_F_sub_sq, Ensemble.avgExpR_F_sub_sq]
  have hsub_eq :
      ((∑ x : X l, ∑ z : X l, (w x * w z) * (applyList M L E).avgExpR (sigma l x a * sigma l z a)) -
        (∑ x : X l, (2 * y * w x) * (applyList M L E).avgExpR (sigma l x a)) + y ^ 2) -
      ((∑ x : X l, ∑ z : X l, (w x * w z) * E.avgExpR (sigma l x a * sigma l z a)) -
        (∑ x : X l, (2 * y * w x) * E.avgExpR (sigma l x a)) + y ^ 2) =
      (∑ x : X l, ∑ z : X l, (w x * w z) *
        ((applyList M L E).avgExpR (sigma l x a * sigma l z a) - E.avgExpR (sigma l x a * sigma l z a))) -
      (∑ x : X l, (2 * y * w x) *
        ((applyList M L E).avgExpR (sigma l x a) - E.avgExpR (sigma l x a))) := by
    have hA : (∑ x : X l, ∑ z : X l, (w x * w z) * (applyList M L E).avgExpR (sigma l x a * sigma l z a)) -
        (∑ x : X l, ∑ z : X l, (w x * w z) * E.avgExpR (sigma l x a * sigma l z a)) =
        ∑ x : X l, ∑ z : X l, (w x * w z) *
          ((applyList M L E).avgExpR (sigma l x a * sigma l z a) - E.avgExpR (sigma l x a * sigma l z a)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hB : (∑ x : X l, (2 * y * w x) * (applyList M L E).avgExpR (sigma l x a)) -
        (∑ x : X l, (2 * y * w x) * E.avgExpR (sigma l x a)) =
        ∑ x : X l, (2 * y * w x) *
          ((applyList M L E).avgExpR (sigma l x a) - E.avgExpR (sigma l x a)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  rw [hsub_eq]
  have htri := abs_sub
    (∑ x : X l, ∑ z : X l, (w x * w z) *
      ((applyList M L E).avgExpR (sigma l x a * sigma l z a) - E.avgExpR (sigma l x a * sigma l z a)))
    (∑ x : X l, (2 * y * w x) *
      ((applyList M L E).avgExpR (sigma l x a) - E.avgExpR (sigma l x a)))
  have hterm1 : |∑ x : X l, ∑ z : X l, (w x * w z) *
      ((applyList M L E).avgExpR (sigma l x a * sigma l z a) - E.avgExpR (sigma l x a * sigma l z a))| ≤
      128 * (M : ℝ) ^ 2 * W_ov := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hxz : ∀ x z : X l, |(w x * w z) *
        ((applyList M L E).avgExpR (sigma l x a * sigma l z a) - E.avgExpR (sigma l x a * sigma l z a))| ≤
        64 * (M : ℝ) ^ 2 * (w x * w z * (W_ov + W_ov)) := fun x z => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn x) (hw_nn z))]
      have hsupp : IsSupportedOn l {x, z} (sigma l x a * sigma l z a) := by
        have hm := isSupportedOn_mul (isSupportedOn_sigma l x a) (isSupportedOn_sigma l z a)
        rwa [show ({x} : Finset (X l)) ∪ {z} = {x, z} by ext u; simp] at hm
      have hd := applyList_avg_supp_drift M L E hsupp
      have hcard : ({x, z} : Finset (X l)).card ≤ 2 := Finset.card_le_two
      have h4le : (4 : ℝ) ^ ({x, z} : Finset (X l)).card ≤ 16 := by
        calc (4 : ℝ) ^ ({x, z} : Finset (X l)).card ≤ (4 : ℝ) ^ 2 :=
              pow_le_pow_right₀ (by norm_num) hcard
          _ = 16 := by norm_num
      have hop : opNorm (sigma l x a * sigma l z a) ≤ 1 := by
        refine (opNorm_mul_le _ _).trans ?_
        nlinarith [sigma_opNorm_le l x a, sigma_opNorm_le l z a, opNorm_nonneg (sigma l z a)]
      have hlsum : (L.map (fun wa => (∑ u ∈ ({x, z} : Finset (X l)), |wa.1 u|) ^ 2)).sum ≤
          2 * (W_ov + W_ov) := by
        have hstep : ∀ wa : (X l → ℝ) × Fin 3,
            (∑ u ∈ ({x, z} : Finset (X l)), |wa.1 u|) ^ 2 ≤ 2 * (wa.1 x ^ 2 + wa.1 z ^ 2) := fun wa => by
          by_cases h : x = z
          · subst h; simp only [Finset.pair_eq_singleton, Finset.sum_singleton, sq_abs]
            nlinarith [sq_nonneg (wa.1 x)]
          · rw [Finset.sum_pair h]
            nlinarith [sq_nonneg (|wa.1 x| - |wa.1 z|), sq_abs (wa.1 x), sq_abs (wa.1 z)]
        have hsum_le : (L.map (fun wa => (∑ u ∈ ({x, z} : Finset (X l)), |wa.1 u|) ^ 2)).sum ≤
            (L.map (fun wa => 2 * (wa.1 x ^ 2 + wa.1 z ^ 2))).sum := by
          clear hsupp hd hcard h4le hop htri hsub_eq hWov
          induction L with
          | nil => simp
          | cons wa L' ih =>
            simp only [List.map_cons, List.sum_cons]
            linarith [hstep wa]
        have hsum_split : (L.map (fun wa => 2 * (wa.1 x ^ 2 + wa.1 z ^ 2))).sum =
            2 * ((L.map (fun wa => wa.1 x ^ 2)).sum + (L.map (fun wa => wa.1 z ^ 2)).sum) := by
          clear hsupp hd hcard h4le hop htri hsub_eq hstep hsum_le hWov
          induction L with
          | nil => simp
          | cons wa L' ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        linarith [hsum_le, hsum_split, hWov x, hWov z]
      have hWov_nn : 0 ≤ W_ov := le_trans (by
        clear hsupp hd hcard h4le hop hlsum hWov htri hsub_eq
        induction L with
        | nil => simp
        | cons wa L' ih => simp only [List.map_cons, List.sum_cons]; linarith [sq_nonneg (wa.1 x)]) (hWov x)
      have hcoef : 2 * (4 : ℝ) ^ ({x, z} : Finset (X l)).card * (M : ℝ) ^ 2 *
          opNorm (sigma l x a * sigma l z a) ≤ 32 * (M : ℝ) ^ 2 := by
        have h1 : 2 * (4 : ℝ) ^ ({x, z} : Finset (X l)).card * (M : ℝ) ^ 2 ≤ 32 * (M : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (M : ℝ)]
        have h2 : 0 ≤ 32 * (M : ℝ) ^ 2 := by positivity
        nlinarith [h1, hop, opNorm_nonneg (sigma l x a * sigma l z a),
          show 0 ≤ 2 * (4 : ℝ) ^ ({x, z} : Finset (X l)).card * (M : ℝ) ^ 2 by positivity]
      have hsum_nn : 0 ≤ (L.map (fun wa => (∑ u ∈ ({x, z} : Finset (X l)), |wa.1 u|) ^ 2)).sum := by
        clear hsupp hd hcard h4le hop hlsum hcoef hWov htri hsub_eq
        induction L with
        | nil => simp
        | cons wa L' ih => simp only [List.map_cons, List.sum_cons]; linarith [sq_nonneg (∑ u ∈ ({x, z} : Finset (X l)), |wa.1 u|)]
      have hprod : 2 * (4 : ℝ) ^ ({x, z} : Finset (X l)).card * (M : ℝ) ^ 2 *
          opNorm (sigma l x a * sigma l z a) *
          (L.map (fun wa => (∑ u ∈ ({x, z} : Finset (X l)), |wa.1 u|) ^ 2)).sum ≤
          32 * (M : ℝ) ^ 2 * (2 * (W_ov + W_ov)) :=
        mul_le_mul hcoef hlsum hsum_nn (by positivity)
      have hd' : |(applyList M L E).avgExpR (sigma l x a * sigma l z a) -
          E.avgExpR (sigma l x a * sigma l z a)| ≤ 64 * (M : ℝ) ^ 2 * (W_ov + W_ov) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hd' (mul_nonneg (hw_nn x) (hw_nn z))
      linarith
    refine (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun z _ => hxz x z)).trans ?_
    trans ∑ x : X l, ∑ z : X l, (64 * (M : ℝ) ^ 2 * (W_ov + W_ov)) * (w x * w z)
    · exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => le_of_eq (by ring)
    · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hw_sum]
      rw [mul_one]; linarith
  have hterm2 : |∑ x : X l, (2 * y * w x) *
      ((applyList M L E).avgExpR (sigma l x a) - E.avgExpR (sigma l x a))| ≤
      64 * (M : ℝ) ^ 2 * W_ov := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hx : ∀ x : X l, |(2 * y * w x) *
        ((applyList M L E).avgExpR (sigma l x a) - E.avgExpR (sigma l x a))| ≤
        64 * (M : ℝ) ^ 2 * W_ov * w x := fun x => by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (hw_nn x)]
      have hd := applyList_avg_supp_drift M L E (isSupportedOn_sigma l x a)
      simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, sq_abs] at hd
      have h1 : 2 * (4 : ℝ) * (M : ℝ) ^ 2 * opNorm (sigma l x a) ≤ 8 * (M : ℝ) ^ 2 := by
        have hop := sigma_opNorm_le l x a
        nlinarith [sq_nonneg (M : ℝ), opNorm_nonneg (sigma l x a)]
      have hls_nn : 0 ≤ (L.map (fun wa => wa.1 x ^ 2)).sum := by
        clear hd h1 hWov hterm1 htri hsub_eq
        induction L with
        | nil => simp
        | cons wa L' ih => simp only [List.map_cons, List.sum_cons]; linarith [sq_nonneg (wa.1 x)]
      have hd' : |(applyList M L E).avgExpR (sigma l x a) - E.avgExpR (sigma l x a)| ≤
          8 * (M : ℝ) ^ 2 * W_ov :=
        hd.trans (mul_le_mul h1 (hWov x) hls_nn (by positivity))
      have h2y : 2 * |y| ≤ 8 := by linarith
      have hprod : 2 * |y| * |(applyList M L E).avgExpR (sigma l x a) - E.avgExpR (sigma l x a)| ≤
          8 * (8 * (M : ℝ) ^ 2 * W_ov) :=
        mul_le_mul h2y hd' (abs_nonneg _) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hprod (hw_nn x)
      linarith
    refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
    rw [← Finset.mul_sum, hw_sum, mul_one]
  linarith

private lemma applyList_cond_eq_singleton_u0 {l : ℕ} (M : ℕ) :
    ∀ (L0 : List ((X l → ℝ) × Fin 3)) {Ω0 : Type} [Fintype Ω0]
      (F0 : Ensemble l Ω0) (ω0 : Ω0) (A : Mat l),
      ∑ r : SeqRec M L0.length, (applyList M L0 F0).prob (ω0, r) *
        qExpR ((applyList M L0 F0).state (ω0, r)) A =
      F0.prob ω0 * (applyList M L0 (Ensemble.singleton l (F0.state_dens ω0))).avgExpR A
  | [], _, _, F0, ω0, A => by
    unfold Ensemble.avgExpR
    rw [sum_seqRec_nil, Fintype.sum_prod_type]
    simp_rw [sum_seqRec_nil]
    rw [Fintype.sum_unique]
    dsimp only [applyList, Ensemble.singleton]
    ring
  | wb :: L1, _, _, F0, ω0, A => by
    change ∑ kr : Fin (8 * M + 1) × SeqRec M L1.length,
        (applyList M L1 (measStep F0 wb.1 wb.2 M)).prob ((ω0, kr.1), kr.2) *
          qExpR ((applyList M L1 (measStep F0 wb.1 wb.2 M)).state ((ω0, kr.1), kr.2)) A = _
    rw [Fintype.sum_prod_type]
    simp_rw [applyList_cond_eq_singleton_u0 M L1 (measStep F0 wb.1 wb.2 M)]
    have hsing_rhs : F0.prob ω0 * (applyList M (wb :: L1)
        (Ensemble.singleton l (F0.state_dens ω0))).avgExpR A =
        F0.prob ω0 * ∑ k : Fin (8 * M + 1),
          measProb l wb.1 wb.2 M (F0.state ω0) k *
            (applyList M L1 (Ensemble.singleton l
              (measPost_dens l wb.1 wb.2 M (F0.state_dens ω0) k))).avgExpR A := by
      congr 1
      unfold Ensemble.avgExpR
      rw [Fintype.sum_prod_type, Fintype.sum_unique]
      change ∑ kr : Fin (8 * M + 1) × SeqRec M L1.length,
          (applyList M L1 (measStep (Ensemble.singleton l (F0.state_dens ω0)) wb.1 wb.2 M)).prob
            (((), kr.1), kr.2) *
          qExpR ((applyList M L1 (measStep (Ensemble.singleton l (F0.state_dens ω0)) wb.1 wb.2 M)).state
            (((), kr.1), kr.2)) A = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [applyList_cond_eq_singleton_u0 M L1 (measStep (Ensemble.singleton l (F0.state_dens ω0)) wb.1 wb.2 M) ((), k) A]
      dsimp only [measStep, Ensemble.singleton]
      rw [one_mul]; rfl
    rw [hsing_rhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [measStep]
    rw [mul_assoc]

private lemma applyList_singleton_cons {l : ℕ} (M : ℕ)
    (wb : (X l → ℝ) × Fin 3) (L1 : List ((X l → ℝ) × Fin 3))
    {τ : Mat l} (hτ : IsDensity τ) (A : Mat l) :
    (applyList M (wb :: L1) (Ensemble.singleton l hτ)).avgExpR A =
      ∑ k : Fin (8 * M + 1), measProb l wb.1 wb.2 M τ k *
        (applyList M L1 (Ensemble.singleton l (measPost_dens l wb.1 wb.2 M hτ k))).avgExpR A := by
  unfold Ensemble.avgExpR
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ kr : Fin (8 * M + 1) × SeqRec M L1.length,
      (applyList M L1 (measStep (Ensemble.singleton l hτ) wb.1 wb.2 M)).prob
        (((), kr.1), kr.2) *
      qExpR ((applyList M L1 (measStep (Ensemble.singleton l hτ) wb.1 wb.2 M)).state
        (((), kr.1), kr.2)) A = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [applyList_cond_eq_singleton_u0 M L1 (measStep (Ensemble.singleton l hτ) wb.1 wb.2 M) ((), k) A]
  dsimp only [measStep, Ensemble.singleton]
  rw [one_mul]; rfl

private lemma applyList_cond_eq_singleton {l : ℕ} (M : ℕ) :
    ∀ (L0 : List ((X l → ℝ) × Fin 3)) {Ω0 : Type*} [Fintype Ω0]
      (F0 : Ensemble l Ω0) (ω0 : Ω0) (A : Mat l),
      ∑ r : SeqRec M L0.length, (applyList M L0 F0).prob (ω0, r) *
        qExpR ((applyList M L0 F0).state (ω0, r)) A =
      F0.prob ω0 * (applyList M L0 (Ensemble.singleton l (F0.state_dens ω0))).avgExpR A
  | [], _, _, F0, ω0, A => by
    unfold Ensemble.avgExpR
    rw [sum_seqRec_nil, Fintype.sum_prod_type]
    simp_rw [sum_seqRec_nil]
    rw [Fintype.sum_unique]
    dsimp only [applyList, Ensemble.singleton]
    ring
  | wb :: L1, _, _, F0, ω0, A => by
    change ∑ kr : Fin (8 * M + 1) × SeqRec M L1.length,
        (applyList M L1 (measStep F0 wb.1 wb.2 M)).prob ((ω0, kr.1), kr.2) *
          qExpR ((applyList M L1 (measStep F0 wb.1 wb.2 M)).state ((ω0, kr.1), kr.2)) A = _
    rw [Fintype.sum_prod_type]
    simp_rw [applyList_cond_eq_singleton M L1 (measStep F0 wb.1 wb.2 M)]
    rw [applyList_singleton_cons M wb L1 (F0.state_dens ω0) A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [measStep]
    rw [mul_assoc]

lemma applyList_read_accuracy {l : ℕ} {Ω : Type*} [Fintype Ω] {M : ℕ} (hM : 1 ≤ M) :
    ∀ (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω) (i : Fin L.length)
      (W_ov : ℝ),
      (∀ x : X l, 0 ≤ (L.get i).1 x) →
      (∑ x : X l, (L.get i).1 x = 1) →
      (∀ x : X l, (L.map (fun wa => wa.1 x ^ 2)).sum ≤ W_ov) →
      ∑ ωr : Ω × SeqRec M L.length, (applyList M L E).prob ωr *
        qExpR ((applyList M L E).state ωr)
          ((F_op l (L.get i).1 (L.get i).2 - (yGrid M (readRec ωr.2 i) : ℂ) • 1) *
           (F_op l (L.get i).1 (L.get i).2 - (yGrid M (readRec ωr.2 i) : ℂ) • 1)) ≤
        48 / (M : ℝ) ^ 2 + 192 * (M : ℝ) ^ 2 * W_ov
  | [], _, i, _, _, _, _ => Fin.elim0 i
  | wa :: L', E, i, W_ov, hw_nn, hw_sum, hWov => by
    set E1 := measStep E wa.1 wa.2 M
    let e : (Ω × (Fin (8 * M + 1) × SeqRec M L'.length)) ≃
        ((Ω × Fin (8 * M + 1)) × SeqRec M L'.length) :=
      (Equiv.prodAssoc Ω (Fin (8 * M + 1)) (SeqRec M L'.length)).symm
    revert hw_nn hw_sum
    refine Fin.cases ?_ ?_ i
    · intro hw_nn hw_sum
      have hwa_nn : ∀ x : X l, 0 ≤ wa.1 x := fun x => hw_nn x
      have hwa_sum : ∑ x : X l, wa.1 x = 1 := hw_sum
      have hwa_abs : ∑ x : X l, |wa.1 x| ≤ 1 := by
        have : ∑ x : X l, |wa.1 x| = ∑ x : X l, wa.1 x :=
          Finset.sum_congr rfl fun x _ => abs_of_nonneg (hwa_nn x)
        linarith
      have hWov' : ∀ x : X l, (L'.map (fun wb => wb.1 x ^ 2)).sum ≤ W_ov := fun x => by
        have h := hWov x; simp only [List.map_cons, List.sum_cons] at h
        linarith [sq_nonneg (wa.1 x)]
      have hrew : ∑ ωr : Ω × SeqRec M (wa :: L').length,
          (applyList M (wa :: L') E).prob ωr *
            qExpR ((applyList M (wa :: L') E).state ωr)
              ((F_op l wa.1 wa.2 - (yGrid M (readRec ωr.2 0) : ℂ) • 1) *
               (F_op l wa.1 wa.2 - (yGrid M (readRec ωr.2 0) : ℂ) • 1)) =
          ∑ ωk : Ω × Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
            (applyList M L' E1).prob (ωk, r') *
              qExpR ((applyList M L' E1).state (ωk, r'))
                ((F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1) *
                 (F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1)) := by
        change ∑ ωkr : Ω × (Fin (8 * M + 1) × SeqRec M L'.length),
          (applyList M L' E1).prob ((ωkr.1, ωkr.2.1), ωkr.2.2) *
            qExpR ((applyList M L' E1).state ((ωkr.1, ωkr.2.1), ωkr.2.2))
              ((F_op l wa.1 wa.2 - (yGrid M ωkr.2.1 : ℂ) • 1) *
               (F_op l wa.1 wa.2 - (yGrid M ωkr.2.1 : ℂ) • 1)) = _
        exact (Equiv.sum_comp e (fun p : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length =>
          (applyList M L' E1).prob p *
            qExpR ((applyList M L' E1).state p)
              ((F_op l wa.1 wa.2 - (yGrid M p.1.2 : ℂ) • 1) *
               (F_op l wa.1 wa.2 - (yGrid M p.1.2 : ℂ) • 1)))).trans (Fintype.sum_prod_type _)
      change ∑ ωr : Ω × SeqRec M (wa :: L').length,
          (applyList M (wa :: L') E).prob ωr *
            qExpR ((applyList M (wa :: L') E).state ωr)
              ((F_op l wa.1 wa.2 - (yGrid M (readRec ωr.2 0) : ℂ) • 1) *
               (F_op l wa.1 wa.2 - (yGrid M (readRec ωr.2 0) : ℂ) • 1)) ≤ _
      rw [hrew]
      have hterm : ∀ ωk : Ω × Fin (8 * M + 1),
          ∑ r' : SeqRec M L'.length,
            (applyList M L' E1).prob (ωk, r') *
              qExpR ((applyList M L' E1).state (ωk, r'))
                ((F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1) *
                 (F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1)) ≤
          E1.prob ωk * qExpR (E1.state ωk)
              ((F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1) *
               (F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1)) +
            E1.prob ωk * (192 * (M : ℝ) ^ 2 * W_ov) := fun ωk => by
        let Eω := Ensemble.singleton l (E1.state_dens ωk)
        have hy4 : |yGrid M ωk.2| ≤ 4 := (abs_yGrid_le_pi M ωk.2).trans Real.pi_lt_four.le
        have hdrift := applyList_F_sq_drift M L' Eω wa.1 hwa_nn hwa_sum wa.2 (yGrid M ωk.2) hy4 W_ov hWov'
        rw [applyList_cond_eq_singleton M L' E1 ωk
          ((F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1) * (F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1))]
        have hsing0 : Eω.avgExpR ((F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1) *
            (F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1)) =
            qExpR (E1.state ωk) ((F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1) *
              (F_op l wa.1 wa.2 - (yGrid M ωk.2 : ℂ) • 1)) := by
          simp [Eω, Ensemble.avgExpR, Ensemble.singleton]
        rw [hsing0] at hdrift
        have hle := (le_abs_self _).trans hdrift
        have hm := mul_le_mul_of_nonneg_left hle (E1.prob_nn ωk)
        linarith
      refine (Finset.sum_le_sum fun ωk _ => hterm ωk).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, E1.prob_sum, one_mul]
      linarith [measStep_accuracy E wa.1 hwa_abs wa.2 hM]
    · intro j hw_nn hw_sum
      have hWov' : ∀ x : X l, (L'.map (fun wb => wb.1 x ^ 2)).sum ≤ W_ov := fun x => by
        have h := hWov x; simp only [List.map_cons, List.sum_cons] at h
        linarith [sq_nonneg (wa.1 x)]
      have ih := applyList_read_accuracy hM L' E1 j W_ov hw_nn hw_sum hWov'
      have heq : ∑ ωr : Ω × SeqRec M (wa :: L').length,
          (applyList M (wa :: L') E).prob ωr *
            qExpR ((applyList M (wa :: L') E).state ωr)
              ((F_op l (L'.get j).1 (L'.get j).2 - (yGrid M (readRec ωr.2 j.succ) : ℂ) • 1) *
               (F_op l (L'.get j).1 (L'.get j).2 - (yGrid M (readRec ωr.2 j.succ) : ℂ) • 1)) =
          ∑ ωkr : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length,
            (applyList M L' E1).prob ωkr *
              qExpR ((applyList M L' E1).state ωkr)
                ((F_op l (L'.get j).1 (L'.get j).2 - (yGrid M (readRec ωkr.2 j) : ℂ) • 1) *
                 (F_op l (L'.get j).1 (L'.get j).2 - (yGrid M (readRec ωkr.2 j) : ℂ) • 1)) :=
        Equiv.sum_comp e (fun p : (Ω × Fin (8 * M + 1)) × SeqRec M L'.length =>
          (applyList M L' E1).prob p *
            qExpR ((applyList M L' E1).state p)
              ((F_op l (L'.get j).1 (L'.get j).2 - (yGrid M (readRec p.2 j) : ℂ) • 1) *
               (F_op l (L'.get j).1 (L'.get j).2 - (yGrid M (readRec p.2 j) : ℂ) • 1)))
      exact heq.le.trans ih

lemma applyList_cond_J_bond_drift {l : ℕ} {Ω : Type*} [Fintype Ω] (M : ℕ)
    {x y : X l} (hxy : x ≠ y) (c : Fin 3) (W G : ℝ) (hW : 0 ≤ W) (hG : 0 ≤ G) :
    ∀ (L : List ((X l → ℝ) × Fin 3)) (E : Ensemble l Ω) (ω : Ω),
      (∀ wa ∈ L, |wa.1 x| ≤ W ∧ |wa.1 y| ≤ W ∧ |wa.1 x - wa.1 y| ≤ G) →
      |∑ r : SeqRec M L.length, (applyList M L E).prob (ω, r) *
          qExpR ((applyList M L E).state (ω, r)) (J_bond l x y c) -
        E.prob ω * qExpR (E.state ω) (J_bond l x y c)| ≤
      E.prob ω *
        (((L.filter (fun wa => decide (wa.1 x ≠ 0 ∨ wa.1 y ≠ 0))).length : ℝ) *
          (128 * (M : ℝ) ^ 2 * W ^ 2 *
            Real.sqrt (qExpR (E.state ω) (h_bond l x y) +
              ((L.filter (fun wa => decide (wa.1 x ≠ 0 ∨ wa.1 y ≠ 0))).length : ℝ) * (M : ℝ) ^ 2 * G ^ 2) +
           64 * (M : ℝ) ^ 2 * W * G))
  | [], E, ω, _ => by dsimp only [applyList]; rw [sum_seqRec_nil]; simp
  | wa :: L', E, ω, hL => by
    set E1 := measStep E wa.1 wa.2 M
    have hwa_bd := hL wa (List.mem_cons_self ..)
    have hL'_bd : ∀ wb ∈ L', |wb.1 x| ≤ W ∧ |wb.1 y| ≤ W ∧ |wb.1 x - wb.1 y| ≤ G :=
      fun wb hwb => hL wb (List.mem_cons_of_mem wa hwb)
    set K' : ℕ := (L'.filter (fun wb => decide (wb.1 x ≠ 0 ∨ wb.1 y ≠ 0))).length
    set K : ℕ := ((wa :: L').filter (fun wb => decide (wb.1 x ≠ 0 ∨ wb.1 y ≠ 0))).length
    have hsum_eq : ∑ r : SeqRec M (wa :: L').length,
        (applyList M (wa :: L') E).prob (ω, r) *
          qExpR ((applyList M (wa :: L') E).state (ω, r)) (J_bond l x y c) =
        ∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (J_bond l x y c) := by
      change ∑ kr : Fin (8 * M + 1) × SeqRec M L'.length,
        (applyList M L' E1).prob ((ω, kr.1), kr.2) *
          qExpR ((applyList M L' E1).state ((ω, kr.1), kr.2)) (J_bond l x y c) = _
      exact Fintype.sum_prod_type _
    rw [hsum_eq]
    have hmid := measStep_cond_expR E wa.1 wa.2 M ω (J_bond l x y c)
    have hstep1 : |∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
        (applyList M L' E1).prob ((ω, k), r') *
          qExpR ((applyList M L' E1).state ((ω, k), r')) (J_bond l x y c) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (J_bond l x y c)| ≤
        E.prob ω * ((K' : ℝ) *
          (128 * (M : ℝ) ^ 2 * W ^ 2 *
            Real.sqrt (qExpR (E.state ω) (h_bond l x y) +
              (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) +
           64 * (M : ℝ) ^ 2 * W * G)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => applyList_cond_J_bond_drift M hxy c W G hW hG L' E1 (ω, k) hL'_bd).trans ?_
      have hconc : ∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
          Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2) ≤
          E.prob ω * Real.sqrt (qExpR (E.state ω) (h_bond l x y) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) := by
        have hcs : (∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
            Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) ^ 2 ≤
            (∑ k : Fin (8 * M + 1), E1.prob (ω, k)) *
            (∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
              (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (8 * M + 1)))
            (fun k => Real.sqrt (E1.prob (ω, k)))
            (fun k => Real.sqrt (E1.prob (ω, k)) *
              Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2))
          have hl : ∀ k : Fin (8 * M + 1),
              Real.sqrt (E1.prob (ω, k)) * (Real.sqrt (E1.prob (ω, k)) *
                Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) =
              E1.prob (ω, k) *
                Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2) := fun k => by
            rw [← mul_assoc, Real.mul_self_sqrt (E1.prob_nn (ω, k))]
          have hr1 : ∀ k : Fin (8 * M + 1), Real.sqrt (E1.prob (ω, k)) ^ 2 = E1.prob (ω, k) := fun k =>
            Real.sq_sqrt (E1.prob_nn (ω, k))
          have hr2 : ∀ k : Fin (8 * M + 1),
              (Real.sqrt (E1.prob (ω, k)) *
                Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) ^ 2 =
              E1.prob (ω, k) *
                (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2) := fun k => by
            rw [mul_pow, Real.sq_sqrt (E1.prob_nn (ω, k)),
              Real.sq_sqrt (by linarith [qExpR_h_bond_nonneg (E1.state_dens (ω, k)) x y,
                show (0 : ℝ) ≤ (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2 by positivity])]
          simp_rw [hl, hr1, hr2] at h1
          exact h1
        have hsum_h : ∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
            (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2) ≤
            E.prob ω * (qExpR (E.state ω) (h_bond l x y) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) := by
          have hE1_marg : ∑ k : Fin (8 * M + 1), E1.prob (ω, k) = E.prob ω :=
            measStep_marginal E wa.1 wa.2 M ω
          have hE1_exp : ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (h_bond l x y) =
              E.prob ω * qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (h_bond l x y)) :=
            measStep_cond_expR E wa.1 wa.2 M ω (h_bond l x y)
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hE1_marg, hE1_exp]
          have hdiff : qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (h_bond l x y)) -
              qExpR (E.state ω) (h_bond l x y) ≤ ((K : ℝ) - (K' : ℝ)) * (M : ℝ) ^ 2 * G ^ 2 := by
            by_cases hact : wa.1 x ≠ 0 ∨ wa.1 y ≠ 0
            · have hKeq : K = K' + 1 := by
                dsimp only [K, K']; rw [List.filter_cons_of_pos (by simpa using hact)]; simp
              have hqsub : qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (h_bond l x y)) -
                  qExpR (E.state ω) (h_bond l x y) =
                  qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (h_bond l x y) - h_bond l x y) := by
                unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
              rw [hqsub]
              refine ((le_abs_self _).trans (abs_qExpR_le_opNorm (E.state_dens ω) _)).trans ?_
              refine (fejerForget_h_bond_drift l wa.1 wa.2 M hxy).trans ?_
              have hg2 : (wa.1 x - wa.1 y) ^ 2 ≤ G ^ 2 := by
                rw [← sq_abs (wa.1 x - wa.1 y)]; nlinarith [hwa_bd.2.2, abs_nonneg (wa.1 x - wa.1 y)]
              have hKK : ((K : ℝ) - (K' : ℝ)) = 1 := by rw [hKeq]; push_cast; ring
              rw [hKK, one_mul]
              exact mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
            · simp only [not_or, not_ne_iff] at hact
              have hKeq : K = K' := by
                dsimp only [K, K']
                rw [List.filter_cons_of_neg (by simp [hact.1, hact.2])]
              have hdisj : fejerForget l wa.1 wa.2 M (h_bond l x y) = h_bond l x y := by
                refine fejerForget_eq_self_of_disjoint wa.1 wa.2 M (isSupportedOn_h_bond l x y) ?_
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hact.1
                · rw [Finset.mem_singleton.mp hz']; exact hact.2
              rw [hdisj, sub_self, hKeq, sub_self, zero_mul, zero_mul]
          have hmul := mul_le_mul_of_nonneg_left hdiff (E.prob_nn ω)
          linarith
        rw [measStep_marginal E wa.1 wa.2 M ω] at hcs
        have hsq_le : (∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
            Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) ^ 2 ≤
            (E.prob ω * Real.sqrt (qExpR (E.state ω) (h_bond l x y) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith [qExpR_h_bond_nonneg (E.state_dens ω) x y,
            show (0 : ℝ) ≤ (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2 by positivity])]
          exact hcs.trans (by
            have hm := mul_le_mul_of_nonneg_left hsum_h (E.prob_nn ω)
            linarith)
        have hl_nn : 0 ≤ ∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
            Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (E1.prob_nn (ω, k)) (Real.sqrt_nonneg _)
        have hr_nn : 0 ≤ E.prob ω * Real.sqrt (qExpR (E.state ω) (h_bond l x y) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) :=
          mul_nonneg (E.prob_nn ω) (Real.sqrt_nonneg _)
        nlinarith
      have hre : ∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
          ((K' : ℝ) * (128 * (M : ℝ) ^ 2 * W ^ 2 *
            Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2) +
            64 * (M : ℝ) ^ 2 * W * G)) =
          (K' : ℝ) * (128 * (M : ℝ) ^ 2 * W ^ 2) *
            (∑ k : Fin (8 * M + 1), E1.prob (ω, k) *
              Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) +
          E.prob ω * ((K' : ℝ) * (64 * (M : ℝ) ^ 2 * W * G)) := by
        have h1 : ∀ k : Fin (8 * M + 1), E1.prob (ω, k) *
            ((K' : ℝ) * (128 * (M : ℝ) ^ 2 * W ^ 2 *
              Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2) +
              64 * (M : ℝ) ^ 2 * W * G)) =
            ((K' : ℝ) * (128 * (M : ℝ) ^ 2 * W ^ 2)) * (E1.prob (ω, k) *
              Real.sqrt (qExpR (E1.state (ω, k)) (h_bond l x y) + (K' : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) +
            E1.prob (ω, k) * ((K' : ℝ) * (64 * (M : ℝ) ^ 2 * W * G)) := fun k => by ring
        have hE1_marg2 : ∑ k : Fin (8 * M + 1), E1.prob (ω, k) = E.prob ω :=
          measStep_marginal E wa.1 wa.2 M ω
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hE1_marg2]
      rw [hre]
      have hm := mul_le_mul_of_nonneg_left hconc (by positivity : (0 : ℝ) ≤ (K' : ℝ) * (128 * (M : ℝ) ^ 2 * W ^ 2))
      linarith
    have hstep0 : |∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (J_bond l x y c) -
        E.prob ω * qExpR (E.state ω) (J_bond l x y c)| ≤
        E.prob ω * (((K : ℝ) - (K' : ℝ)) *
          (128 * (M : ℝ) ^ 2 * W ^ 2 *
            Real.sqrt (qExpR (E.state ω) (h_bond l x y) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) +
           64 * (M : ℝ) ^ 2 * W * G)) := by
      rw [hmid, ← mul_sub, abs_mul, abs_of_nonneg (E.prob_nn ω)]
      refine mul_le_mul_of_nonneg_left ?_ (E.prob_nn ω)
      by_cases hact : wa.1 x ≠ 0 ∨ wa.1 y ≠ 0
      · have hKeq : K = K' + 1 := by
          dsimp only [K, K']; rw [List.filter_cons_of_pos (by simpa using hact)]; simp
        have hKK : ((K : ℝ) - (K' : ℝ)) = 1 := by rw [hKeq]; push_cast; ring
        rw [hKK, one_mul]
        have hqsub : qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (J_bond l x y c)) -
            qExpR (E.state ω) (J_bond l x y c) =
            qExpR (E.state ω) (fejerForget l wa.1 wa.2 M (J_bond l x y c) - J_bond l x y c) := by
          unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
        rw [hqsub]
        refine (fejerForget_J_bond_drift l (E.state_dens ω) wa.1 wa.2 M hxy c).trans ?_
        have hmaxW : max |wa.1 x| |wa.1 y| ≤ W := max_le hwa_bd.1 hwa_bd.2.1
        have hmax_nn : 0 ≤ max |wa.1 x| |wa.1 y| := le_trans (abs_nonneg _) (le_max_left _ _)
        have hsqW : (max |wa.1 x| |wa.1 y|) ^ 2 ≤ W ^ 2 := by nlinarith
        have hsqrt_le : Real.sqrt (qExpR (E.state ω) (h_bond l x y)) ≤
            Real.sqrt (qExpR (E.state ω) (h_bond l x y) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2 by positivity])
        have ht1 : 128 * (M : ℝ) ^ 2 * (max |wa.1 x| |wa.1 y|) ^ 2 *
            Real.sqrt (qExpR (E.state ω) (h_bond l x y)) ≤
            128 * (M : ℝ) ^ 2 * W ^ 2 *
            Real.sqrt (qExpR (E.state ω) (h_bond l x y) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqW (by positivity)) hsqrt_le
            (Real.sqrt_nonneg _) (by positivity)
        have ht2 : 64 * (M : ℝ) ^ 2 * max |wa.1 x| |wa.1 y| * |wa.1 x - wa.1 y| ≤
            64 * (M : ℝ) ^ 2 * W * G :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmaxW (by positivity)) hwa_bd.2.2
            (abs_nonneg _) (by positivity)
        linarith
      · simp only [not_or, not_ne_iff] at hact
        have hKeq : K = K' := by
          dsimp only [K, K']
          rw [List.filter_cons_of_neg (by simp [hact.1, hact.2])]
        have hdisj : fejerForget l wa.1 wa.2 M (J_bond l x y c) = J_bond l x y c := by
          refine fejerForget_eq_self_of_disjoint wa.1 wa.2 M (isSupportedOn_J_bond l hxy c) ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hact.1
          · rw [Finset.mem_singleton.mp hz']; exact hact.2
        rw [hdisj, sub_self, abs_zero, hKeq, sub_self, zero_mul]
    have htri := abs_add_le
      ((∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (J_bond l x y c)) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (J_bond l x y c))
      ((∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (J_bond l x y c)) -
        E.prob ω * qExpR (E.state ω) (J_bond l x y c))
    have hcomb : ((∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (J_bond l x y c)) -
        ∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (J_bond l x y c)) +
      ((∑ k : Fin (8 * M + 1), E1.prob (ω, k) * qExpR (E1.state (ω, k)) (J_bond l x y c)) -
        E.prob ω * qExpR (E.state ω) (J_bond l x y c)) =
      (∑ k : Fin (8 * M + 1), ∑ r' : SeqRec M L'.length,
          (applyList M L' E1).prob ((ω, k), r') *
            qExpR ((applyList M L' E1).state ((ω, k), r')) (J_bond l x y c)) -
        E.prob ω * qExpR (E.state ω) (J_bond l x y c) := by ring
    rw [hcomb] at htri
    linarith

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
