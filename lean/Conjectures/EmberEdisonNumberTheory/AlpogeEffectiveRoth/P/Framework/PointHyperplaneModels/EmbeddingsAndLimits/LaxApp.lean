module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.ResidueDistinct
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K)

omit [Infinite K] in
theorem appLeZIdentity {M' : FiniteMassSubmoduleSystem.{0} K} (π : AppSubMatrixAppData M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((roundedTruncation R x).step a) ≤ (roundedTruncation R y).step a := by
  simp only [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  exacts [le_top, h _, (π.appEqBot Unit).le]

theorem appLeStep_2 {M' : FiniteMassSubmoduleSystem.{0} K} (π : AppSubMatrixAppData M M') (Λ : Frobenius K) (z' : OnePoint K → OneCoordFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((frobeniusFiber Λ N z s f).step a) ≤ (frobeniusFiber Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.starPos f).ne'
  rw [frobeniusFiber, frobeniusFiber, L2Filtration.stepBoundInProof (inv_ne_zero hQ), L2Filtration.stepBoundInProof (inv_ne_zero hQ)]
  refine π.appLeStep (frobeniusData Λ N z f) (frobeniusData Λ N z' f) rfl (fun v b => ?_) (valueNeZero_4 _) _
  refine appLeZIdentity π (fun c => ?_) _ b
  rw [L2Filtration.stepBoundInProof hQ, L2Filtration.stepBoundInProof hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, Frobenius.sIdentity_5]

theorem lax {M' : FiniteMassSubmoduleSystem.{0} K} (π : AppSubMatrixAppData M M') (z' : OnePoint K → OneCoordFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((frobeniusLimit p N z s).step a) ≤ (frobeniusLimit p N z' s).step a :=
  L2Filtration.stepBoundInProof_29 (π.app Unit).mono (fun _ _ h => π.evalBoundInProof h) (tendstoAtTop_5 p N z s) (tendstoAtTop_5 p N z' s)
    (appLeStep_2 N z s π _ z' hz) a

theorem matrixBound_63 (V : OneCoordFiltration M) : ∑ v ∈ N, conePairing V (z v) ≤ conePairing V (frobeniusLimit p N z s) := by
  simpa only [matrixIdentity V] using matrixBound_6 p N z s V

theorem botLeIdentity (A : OneCoordSub M) (hA : conePairing (L2Filtration.ofLatticeElement A) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement A) (z v)) :
    frobeniusLimit p N (fun v => constantCoeffMemRange A ⊥ bot_le (z v)) s = constantCoeffMemRange A ⊥ bot_le (frobeniusLimit p N z s) := by
  obtain ⟨π, hπ⟩ := subIdentity_56 A
  refine L2Filtration.xEqY_5 (fun a => ?_) ?_
  · have := lax p N (fun v => constantCoeffMemRange A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [stepEqFinrankBound, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := surjectiveFinrankBound A ⊥ bot_le Unit ((frobeniusLimit p N (fun v => constantCoeffMemRange A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, uIdentity] at this
    rw [← hT, ← finrankBoundIdentity_12]
    exact (finrankBound A ⊥ bot_le Unit).mono this
  · simpa only [sumIdentity_12, matrixIdentity_347, L2Filtration.botEqZero, matrixEqZero_2, sub_zero] using hA

theorem stepBoundInProof_31 {M' : FiniteMassSubmoduleSystem.{0} K} {J : Type} (A : J → OneCoordSub M) (ρ : ∀ j, AppSubMatrixAppData (sNeMass (A j) ⊥ bot_le) M')
    (grImpl : OneCoordSub M → OneCoordSub M') (hgr : ∀ S H, grImpl S ≤ H ↔ ∀ j, (ρ j).app Unit (finrankBound (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, conePairing (L2Filtration.ofLatticeElement (A j)) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement (A j)) (z v))
    (z' : OnePoint K → OneCoordFiltration M') (hz : ∀ v a, (z' v).step a = grImpl ((z v).step a)) (a : ℝ) :
    grImpl ((frobeniusLimit p N z s).step a) ≤ (frobeniusLimit p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← stepEqFinrankBound, ← botLeIdentity p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem cardInProof_58 {R : ℝ} (hz : ∀ v ∈ N, (z v).LowStepFtopData R) : (frobeniusLimit p N z s).LowStepFtopData (N.card * R) := by
  have const : ∀ c : ℝ, frobeniusLimit p N (fun _ => (L2Filtration.const c : OneCoordFiltration M)) s = L2Filtration.const (N.card * c) := fun c => by
    have := natAbsIdentity_7 p N (fun _ => (0 : OneCoordFiltration M)) s fun _ => c
    simpa only [valueEqZero_45, L2Filtration.natAbsEqConst, Finset.sum_const, nsmul_eq_mul] using this
  refine L2Filtration.constIff.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact stepBoundInProof_9 p N _ _ s (fun v hvImpl => (L2Filtration.constIff.1 (hz v hvImpl)).1) a
  · rw [← const]
    exact stepBoundInProof_9 p N _ _ s (fun v hvImpl => (L2Filtration.constIff.1 (hz v hvImpl)).2) a

theorem distLeCard_14 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).LowStepFtopData R) (O : OneCoordSub M) :
    dist (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N z s)) (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, radius (z v)) * √(FiniteMassSubmoduleSystem.rank O) := by
  obtain ⟨π, hπ⟩ := appEqFinrankBound O
  have le := lax p N z s π (fun v => constantCoeffMemRange ⊤ O le_top (z v)) fun v _ a => by rw [hπ, stepEqFinrankBound]
  rw [hπ] at le
  refine (L2Filtration.distLeMul_38 (lowInProof_6 _ _ _ (cardInProof_58 p N z s hz))
    (cardInProof_58 p N _ s fun v hvImpl => lowInProof_6 _ _ _ (hz v hvImpl)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hEventuallyMemIdentity : radius (L2Filtration.ofLatticeElement O) = √(FiniteMassSubmoduleSystem.rank O) := by
    rw [← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.powIdentity_5, Real.sqrt_sq (valueNonneg _)]
  have h₁ : conePairing (L2Filtration.ofLatticeElement O) (frobeniusLimit p N z s) ≤ √(FiniteMassSubmoduleSystem.rank O) * ∑ v ∈ N, radius (z v) :=
    (le_abs_self _).trans ((matrixLeMul _ _).trans
      (hEventuallyMemIdentity ▸ mul_le_mul_of_nonneg_left (sumBound_5 p N z s) (valueNonneg _)))
  have h₂ : -∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement O) (z v) ≤ √(FiniteMassSubmoduleSystem.rank O) * ∑ v ∈ N, radius (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (hEventuallyMemIdentity ▸ matrixLeMul _ _)
  simp only [sumIdentity_12, matrixIdentity_347, L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem distBound_29 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).truncate A) < ε := by
  have := tendsto_finsetSum N fun v _ => L2Filtration.tendstoGtDist_2 (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory
