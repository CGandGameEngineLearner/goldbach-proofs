import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeStageCoherence
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

/-! # 相对坍塌的共尾并保持全公式真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Relative
universe u
variable {M : Structure.{u}} {Z : M.Models ZF} {ω B T Δ S : M.Domain}

/-- 将实际坍塌层的一个元素送入同一种子的 Jensen 并类。 -/
noncomputable def SharpSeedCodeStage_m.intoSeedClass_m {a : M.Domain} (stage : (SharpSeedCodeStage_m Z ω B T Δ S) a)
    (x : ((fun (a : M.Domain) (stage : (SharpSeedCodeStage_m Z ω B T Δ S) a) => rt_model_l stage.U stage.nonempty) a stage).Domain) : (la_model_l S (ZF.models_kpi_l Z)).Domain :=
  ⟨x.val, stage.height, stage.U, ⟨stage.layer.height, stage.layer.level⟩, x.property⟩

private theoremₛ sharp_seed_code_cover_above_l (stages : (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a})) → (SharpSeedCodeStage_m Z ω B T Δ S) a.val)
    (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a})) (x : (la_model_l S (ZF.models_kpi_l Z)).Domain) : ∃ b : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a}), M.MemberSubset a.val b.val ∧ M.mem x.val (stages b).U := by
  obtain ⟨δ, Y, ⟨oδ, lev⟩, hx⟩ := x.property
  have upper : ∃ b : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a}), M.mem a.val b.val ∧ M.mem δ b.val := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) a.property.1.1 oδ with eq | ad | da
    · obtain ⟨b, card, ab⟩ := ZF.exists_cardinalAbove Z (kp_pair_l (ZF.modelsKP Z)) a.property.1.1
      exact ⟨⟨b, card, card.1.transitive a.val ab ω a.property.2⟩, ab, eq ▸ ab⟩
    · obtain ⟨b, card, db⟩ := ZF.exists_cardinalAbove Z (kp_pair_l (ZF.modelsKP Z)) oδ
      have ab := card.1.transitive δ db a.val ad
      exact ⟨⟨b, card, card.1.transitive a.val ab ω a.property.2⟩, ab, db⟩
    · obtain ⟨b, card, ab⟩ := ZF.exists_cardinalAbove Z (kp_pair_l (ZF.modelsKP Z)) a.property.1.1
      exact ⟨⟨b, card, card.1.transitive a.val ab ω a.property.2⟩, ab, card.1.transitive a.val ab δ da⟩
  obtain ⟨b, ab, db⟩ := upper
  let stage := stages b
  have inside := (stage.layer.cut δ).mpr ⟨stage.covers δ db, oδ⟩
  have levelIn : M.mem Y stage.U := ja_mem_l S (ZF.models_kpi_l Z) inside lev stage.layer.level
  exact ⟨b, b.property.1.1.transitive a.val ab, stage.layer.target_transitive Y levelIn x.val hx⟩

/-- 每个量词见证都进入某个包含源层的原坍塌，沿两阶段间的实际初等包含回读。 -/
theoremₛ sharp_seed_code_union_elementary_l (transSeed : M.TransitiveSet S)
    (stages : (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a})) → (SharpSeedCodeStage_m Z ω B T Δ S) a.val)
    (includeStage : ∀ (a b : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a})), M.MemberSubset a.val b.val →
      ∃ e : ((fun (a : M.Domain) (stage : (SharpSeedCodeStage_m Z ω B T Δ S) a) => rt_model_l stage.U stage.nonempty) a.val (stages a)).Domain → ((fun (a : M.Domain) (stage : (SharpSeedCodeStage_m Z ω B T Δ S) a) => rt_model_l stage.U stage.nonempty) b.val (stages b)).Domain,
        Pe_d e ∧ ∀ x, (e x).val = x.val)
    {n : Nat} (φ : Formula 1 n) :
    φ.FreeClosed → ∀ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a})) (ρ : Env ((fun (a : M.Domain) (stage : (SharpSeedCodeStage_m Z ω B T Δ S) a) => rt_model_l stage.U stage.nonempty) a.val (stages a)) n),
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (stages a).intoSeedClass_m ρ) φ := by
  induction φ with
  | falsum => intro _ a ρ; exact Iff.rfl
  | truth => intro _ a ρ; exact Iff.rfl
  | mem s t =>
    intro _ a ρ
    exact (rt_model_delta_l (stages a).layer.target_transitive (stages a).nonempty (.mem s t) ρ).trans
      ((la_model_delta_l S (ZF.models_kpi_l Z) transSeed (.mem s t) (image_env_l (stages a).intoSeedClass_m ρ)).symm)
  | atom r hr ts =>
    intro _ a ρ
    exact (rt_model_delta_l (stages a).layer.target_transitive (stages a).nonempty (.atom r hr ts) ρ).trans
      ((la_model_delta_l S (ZF.models_kpi_l Z) transSeed (.atom r hr ts) (image_env_l (stages a).intoSeedClass_m ρ)).symm)
  | neg φ ih =>
    intro closed a ρ
    simpa only [Formula.satisfies_neg_iff] using not_congr (ih closed a ρ)
  | conj φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_conj_iff] using and_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | disj φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_disj_iff] using or_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | imp φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_imp_iff] using imp_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | iff φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_iff_iff] using iff_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | existsE φ ih =>
    intro closed a ρ
    rw [Formula.satisfies_exists_iff, Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(stages a).intoSeedClass_m x, ?_⟩
      simpa only [image_env_push_l] using (ih closed a (ρ.push x)).mp hx
    · rintro ⟨x, hx⟩
      obtain ⟨b, sub, live⟩ := sharp_seed_code_cover_above_l stages a x
      obtain ⟨e, elem, values⟩ := includeStage a b sub
      let η := image_env_l e ρ
      let y : ((fun (a : M.Domain) (stage : (SharpSeedCodeStage_m Z ω B T Δ S) a) => rt_model_l stage.U stage.nonempty) b.val (stages b)).Domain := ⟨x.val, live⟩
      have align : (image_env_l (stages b).intoSeedClass_m (η.push y)).bound =
          ((image_env_l (stages a).intoSeedClass_m ρ).push x).bound :=
        funext (Fin.cases (Subtype.ext rfl) (fun k => Subtype.ext (values (ρ.bound k))))
      have hy := (ih closed b (η.push y)).mpr ((Formula.closed_env_l φ closed align).mpr hx)
      have stageTruth := (Formula.satisfies_exists_iff η φ).mpr ⟨y, hy⟩
      exact (Formula.satisfies_exists_iff ρ φ).mp ((elem (.existsE φ) closed ρ).mpr stageTruth)
  | forallE φ ih =>
    intro closed a ρ
    rw [Formula.satisfies_forall_iff, Formula.satisfies_forall_iff]
    constructor
    · intro h x
      obtain ⟨b, sub, live⟩ := sharp_seed_code_cover_above_l stages a x
      obtain ⟨e, elem, values⟩ := includeStage a b sub
      let η := image_env_l e ρ
      let y : ((fun (a : M.Domain) (stage : (SharpSeedCodeStage_m Z ω B T Δ S) a) => rt_model_l stage.U stage.nonempty) b.val (stages b)).Domain := ⟨x.val, live⟩
      have stageTruth := (elem (.forallE φ) closed ρ).mp ((Formula.satisfies_forall_iff ρ φ).mpr h)
      have hy := (Formula.satisfies_forall_iff η φ).mp stageTruth y
      have align : (image_env_l (stages b).intoSeedClass_m (η.push y)).bound =
          ((image_env_l (stages a).intoSeedClass_m ρ).push x).bound :=
        funext (Fin.cases (Subtype.ext rfl) (fun k => Subtype.ext (values (ρ.bound k))))
      exact (Formula.closed_env_l φ closed align).mp ((ih closed b (η.push y)).mp hy)
    · intro h x
      apply (ih closed a (ρ.push x)).mpr
      simpa only [image_env_push_l] using h ((stages a).intoSeedClass_m x)

end YesMetaZFC.SetTheory.InnerModel
