module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.SubmoduleZModCondition_7
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem submoduleSystemEqElim (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : FiniteMassSubmoduleSystem.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → SubmoduleSystem.Sub.isUnitGtElim v (fun k => (a k).elim ⊤ (subInProof_78 y)) =
        columnSpan v' fun k => (a' k).elim ⊤ (subInProof_78 fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := subEqSubmoduleSystem_3.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← submoduleSystemIdentity_5]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, subInProof_78, hy x hx, L2Filtration.stepEqBot]
    · simp only [hx, hb, hb.not_ge, subInProof_78, hy x hx, L2Filtration.stepEqBot, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, SubmoduleSystem.Sub.columnImage,
        SubmoduleSystem.Sub.subEqBot_2]
      exact (SubmoduleSystem.Sub.matrixEqBot _).symm
  · simp [hx, subInProof_78]

theorem tendstoGt_22 {I : Type*} (l : Filter I) (M : I → FiniteMassSubmoduleSystem.{u} ℚ) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteMassSubmoduleSystem.{u} ℚ) (hN : N.mass = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (sumLeMul : ∀ a, ¬Z a → ∀ b, (z a).rankMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      GaussianRealCondition v → Tendsto (fun i => jd v (fun k => y i (a k)) β) l (𝓝 (jd v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (SubmoduleSystem.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (subInProof_78 (y i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (SubmoduleSystem.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (subInProof_78 z)))) := by
  obtain ⟨v', a', e⟩ := submoduleSystemEqElim.{u} Z v a
  rw [e N z hz]
  refine (tendstoGtElim (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => sumLeMul a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : FiniteMassSubmoduleSystem.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem integralCongrAeOfForallGt {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{u} K} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun k => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (y k)) β = jd v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, submoduleSystemIdentity_5, SubmoduleSystem.Sub.isUnitGtElim, FiniteMassSubmoduleSystem.coneEqApp, ← φ.appIdentity_6, ← φ.appEqSup, hφ ρ]

end ArithmeticProofFramework.SubmoduleZModCondition_7
