import YesMetaZFC.SetTheory.Collapse.RelationRank
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Levy
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 有界的内部良基性检验与秩证书 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 给定一个候选子集，非空性、子集条件及无前驱检验都只需有界量词。 -/
set_predicate wf_min0_d / wf_min0_m (X R Y) in M satisfies wf_min0_read_l :=
  ⟪Y ⊆ X → (∃ a ∈ Y, a ∈ Y) → ∃ a' ∈ Y, ∀ b ∈ Y, ¬ rd_entry0_sat_l(b,a',R)⟫

theoremₛ wf_min0_delta_l {n} (X R Y : Term n) : (wf_min0_m X R Y).IsDelta0 := by
  refine .imp (.atom ..) (.imp (.existsMem _ (.mem ..)) ?_)
  exact .existsMem _ (.forallMem _ (.neg (rd_entry0_delta_l ..)))

/-- 只在候选子集上作一个无界全称量化。 -/
noncomputable def wf_rel_pi_m {n} (X R : Term n) : Formula 1 n :=
  .forallE (wf_min0_m X.weaken R.weaken .newest)

theoremₛ wf_rel_pi_l {n} (X R : Term n) : (wf_rel_pi_m X R).IsPi1 :=
  .forallE (.lift (.base (wf_min0_delta_l ..)))

theoremₛ wf_rel_pi_sat_l (hE : Extensional M) {n} (ρ : Env M n) (X R : Term n) :
    Formula.satisfies ρ (wf_rel_pi_m X R) ↔ Wf_rel_d (X.eval ρ) (R.eval ρ) := by
  simp only [wf_rel_pi_m, Formula.satisfies_forall_iff, wf_min0_read_l hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest, wf_min0_d]
  exact ⟨fun h Y sub ne => h Y sub (ne.imp fun _ hy => ⟨hy, hy⟩),
    fun h Y sub ne => h Y sub (ne.imp fun _ hy => hy.1)⟩

variable (K : M.Models KP) in
/-- 实际函数图在原载体的每一条边上严格降秩。 -/
set_predicate Wf_rank0_d / wf_rank0_m (X R α F) in M using K, K.1 :=
  ⟪KP.ord0_sat_l(α) ∧ Fn0_d(X,α,F) ∧
    ∀ b ∈ X, ∀ a ∈ X, ∀ β ∈ α, ∀ γ ∈ α, rd_entry0_sat_l(b,a,R) →
      rd_entry0_sat_l(b,β,F) → rd_entry0_sat_l(a,γ,F) → β ∈ γ⟫

theoremₛ wf_rank0_delta_l {n} (X R α F : Term n) : (wf_rank0_m X R α F).IsDelta0 := by
  refine .conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..) ?_)
  iterate 4 apply Formula.IsDelta0.forallMem
  exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))

/-- `wr_exists_l` produces the certificate, and internal membership on the
    same rank bound pulls well-foundedness back along the actual graph. -/
theoremₛ wf_rank_exists_iff_l (Z : M.Models ZF) (X R : M.Domain) :
    Wf_rel_d X R ↔ ∃ α F, Wf_rank0_d X R α F := by
  let K := ZF.modelsKP Z
  constructor
  · intro hw
    obtain_dep ⟨α, F, ord, fn, _, rank⟩ := wr_exists_l (kp_pair_l K) Z hw
    refine ⟨α, F, ord, fn0_of_function_l K fn, ?_⟩
    intro b hb a _ β _ γ _ ba bβ aγ
    exact ((rank.2.2 a γ aγ).2 β).mpr ⟨b, β, hb, ba, bβ, Or.inl rfl⟩
  · rintro ⟨α, F, _, fn, drop⟩
    obtain_dep ⟨S, hw, read⟩ := wf_membership_l Z α
    apply wf_of_map_l Z hw fn
    intro b a β γ ba bβ aγ
    obtain ⟨hb, hβ⟩ := fn.bound_l bβ
    obtain ⟨ha, hγ⟩ := fn.bound_l aγ
    exact (read β γ).mpr ⟨hβ, hγ, drop b hb a ha β hβ γ hγ ba bβ aγ⟩

/-- 在 ZF 中同一个良基关系还有存在实际秩图的 Σ₁ 读法。 -/
noncomputable def wf_rank_sigma_m {n} (X R : Term n) : Formula 1 n :=
  .existsE (.existsE (wf_rank0_m X.weaken.weaken R.weaken.weaken (.bound 1) .newest))

theoremₛ wf_rank_sigma_l {n} (X R : Term n) : (wf_rank_sigma_m X R).IsSigma1 :=
  .existsE (.existsE (.lift (.base (wf_rank0_delta_l ..))))

theoremₛ wf_rank_sigma_sat_l (Z : M.Models ZF) {n} (ρ : Env M n) (X R : Term n) :
    Formula.satisfies ρ (wf_rank_sigma_m X R) ↔ Wf_rel_d (X.eval ρ) (R.eval ρ) := by
  simp only [wf_rank_sigma_m, Formula.satisfies_exists_iff, wf_rank0_sat_l (ZF.modelsKP Z),
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest,
    Term.eval_bound_one_push, Term.eval_bound_zero_push]
  exact (wf_rank_exists_iff_l Z _ _).symm

end YesMetaZFC.SetTheory
