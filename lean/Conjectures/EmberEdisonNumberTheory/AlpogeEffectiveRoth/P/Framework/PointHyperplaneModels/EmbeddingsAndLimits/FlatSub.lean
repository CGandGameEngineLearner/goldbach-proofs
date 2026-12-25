module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Indep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.FlatMap
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem mulEqSubmodule_2 {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (arithmeticAction W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨arithmeticAction W s x, trivial, funext fun i => ?_⟩
    rw [arithmeticActionIdentity_4, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [arithmeticActionEqSum, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show arithmeticAction W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [arithmeticActionEqSum, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem iffAndCongrSwap {M : SubmoduleSystem.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.submoduleSystemIff (Sub.submoduleSystemIffArithmeticAction.trans ?_)
  rw [arithmeticActionIdentity_10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.submoduleSystemIff

variable {M : FiniteMassSubmoduleSystem.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def matrixInProof_679 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem arithmeticActionIdentity_131 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => arithmeticAction M.W (matrixInProof_679 ι t) z ((i, q.1), q.2)) = arithmeticAction M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [arithmeticActionEqSum, matrixInProof_679, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem arithmeticActionMembership {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem flatEqSub_2 (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((subInProof_116 κ A).rectProd T) = (Sub.pi fun _ : ρ => A).map (matrixInProof_679 ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, arithmeticAction M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, flatIff, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => flatIffElim.trans (iffAndCongrSwap.trans ⟨fun ⟨col, mvPolynomialIffEval⟩ => ?_, ?_⟩)
  · refine ⟨fun q => arithmeticAction M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.submoduleSystemIff.2 fun j => ?_, funext fun q => ?_⟩
    · exact arithmeticActionMembership (s j) fun m => iffFlatIffSub.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (mvPolynomialIffEval q.1.1)
      refine (congrFun (arithmeticActionIdentity_131 t _ q.1.1) (q.1.2, q.2)).trans ?_
      change arithmeticAction M.W t (arithmeticAction M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, arithmeticActionIdentity_4 s, h, arithmeticActionEqEval, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => iffFlatIffSub.2 fun k => ?_, fun i => (row _).2 ⟨_, (arithmeticActionIdentity_131 t z i).symm⟩⟩
    rw [show (fun i => arithmeticAction M.W (matrixInProof_679 ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (arithmeticActionIdentity_131 t z i) (m, k)]
    exact arithmeticActionMembership _ (Sub.submoduleSystemIff.1 hz)

theorem subProductSubmodules_3 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    rank (M := M) (Sub.pi fun _ : ρ => A) = Fintype.card ρ * rank A := by
  simp [submoduleSystemEqSum]

theorem submoduleSystemIdentity_12 (t : Matrix μ ι K) (h : ∀ x, arithmeticAction M.W t x = 0 → x = 0) (A : M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  have ker : A ⊓ Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [rank_eq_rank_map_add_rank_inf_ker t A, ker, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem flatSingleIdentity (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    rank (M := M) (flat ((subInProof_116 κ A).rectProd T)) = Fintype.card ρ * rank A := by
  rw [flatEqSub_2 h A hT, submoduleSystemIdentity_12, subProductSubmodules_3]
  refine fun z hz => funext fun q => ?_
  have e : arithmeticAction M.W t (fun j => z (q.1, j)) = 0 := by rw [← arithmeticActionIdentity_131, hz]; rfl
  have := congrArg (arithmeticAction M.W s) e
  rw [arithmeticActionIdentity_4, h, arithmeticActionEqEval, map_zero] at this
  exact congrFun this q.2

theorem subCard_3 (h : s * t = 1) : rank (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.mass := by
  rw [submoduleSystemIdentity_12, rank_top_eq_card_mul_mass]
  intro x hx
  rw [← arithmeticActionEqEval (R := K) x, ← h, arithmeticActionIdentity, hx, map_zero]

def finsuppEqAdd (M : FiniteMassSubmoduleSystem.{0} K) : FiniteMassSubmoduleSystem.{0} K := (M.existsSubalgebraAlgebraicIndependent (Fin 2)).tendstoDistinct (1 / 2) (by norm_num)

theorem flatInProof_5 (A : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent (Fin 2)).Sub ι) : rank (M := finsuppEqAdd M) A = rank (M := M) (flat A) / 2 := by
  refine (tendstoDistinctENNReal (M.existsSubalgebraAlgebraicIndependent (Fin 2)) _ _ A).trans ?_
  rw [flatRel]
  push_cast
  ring

def zMod_33 (M : FiniteMassSubmoduleSystem.{0} K) : M.toSubmoduleSystem.Hom (finsuppEqAdd M).toSubmoduleSystem := appToFun M.toSubmoduleSystem (Fin 2)

theorem zModApp (A : M.Sub ι) : rank (M := finsuppEqAdd M) ((zMod_33 M).app ι A) = rank A := by
  refine (flatInProof_5 (subInProof_116 (Fin 2) A)).trans ?_
  rw [flatEqSub, subProductSubmodules_3]
  simp

theorem indepRange (hM : M.mass = 1) {𝒰 : Set ((finsuppEqAdd M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.DerivationIntermediateFieldCondition (f.compLeft (Fin 2))) :
    Indep (Set.range ((zMod_33 M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := submoduleSystemEqB (zMod_33 M)
    (𝒱 := Set.univ) (𝒰 := Set.range ((zMod_33 M).app Unit))
    (fun _ ⟨V, e⟩ => ⟨V, Set.mem_univ _, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := mulEqSubmodule_2 (flat (M := M.toSubmoduleSystem) (κ := Fin 2) T).1
    fun f x hx => hT.intermediateFieldAlgebraicNumbers (h f) _ hx
  have e' : flat (M := M.toSubmoduleSystem) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [zModApp, flatInProof_5 T, e', subCard_3 hst, hM]
  refine (flatInProof_5 ((subInProof_116 (Fin 2) A).rectProd T)).trans ?_
  rw [flatSingleIdentity hst A e']
  ring
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
