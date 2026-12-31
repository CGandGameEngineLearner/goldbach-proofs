import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableBadTreeSimultaneousRealization
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestReflection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize

/-! # 实际查询行的有符号测度真值

在原来的有限支撑分量上读取 `E_π`。有符号真值表的两侧分别由目标求值决定；
没有假设所有公式为真，也没有在全部赋值上另设一个可数完备测度。有限支撑
之间的测度运输使用扩展器协调律的实际逆像集。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原有限支撑的派生测度分量上，目标 `Δ0` 求值决定正负真值集哪一个为测度一。 -/
theoremₛ js_cover_countable_derived_measure_signed_delta_l
    {ω N V V₀ P P' π K L n D D' a U : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (power : M.IsPowerSetOf V V₀)
    (imageD : Rd_entry_d D D' π)
    (hvalue : Es_value_d (kp_pair_l (ZF.modelsKP Z)) π K L a U) (ha : Fn0_d n L a)
    (hD : ∀ s, M.mem s D ↔ Fn0_d n K s) (haD' : M.mem a D')
    {m : Nat} (φ : Delta0UnarySchema m) (ρ η : Env M m)
    (params : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) π) :
    ∃ A A' B B', Rd_entry_d A A' π ∧ Rd_entry_d B B' π ∧
      (∀ s, M.mem s A ↔ M.mem s D ∧ φ.toUnarySchema.denote ρ s) ∧
      (∀ s, M.mem s A' ↔ M.mem s D' ∧ φ.toUnarySchema.denote η s) ∧
      (∀ s, M.mem s B ↔ M.mem s D ∧ ¬ φ.toUnarySchema.denote ρ s) ∧
      (∀ s, M.mem s B' ↔ M.mem s D' ∧ ¬ φ.toUnarySchema.denote η s) ∧
      (φ.toUnarySchema.denote η a → M.mem A U) ∧
      (¬ φ.toUnarySchema.denote η a → M.mem B U) := by
  obtain_dep ⟨n₀, D₀, ha₀, hD₀, hSeed⟩ := hvalue
  have hn₀ : n₀ = n := ha₀.domain_eq_l Z.1 ha
  subst n₀
  have hD₀eq : D₀ = D :=
    Z.1.eq_of_same_members D₀ D fun s => (hD₀ s).trans (hD s).symm
  subst D₀
  let ψ : Delta0UnarySchema m := { code := .neg φ.code, delta0 := .neg φ.delta0 }
  have neg (r : Env M m) (s : M.Domain) :
      ψ.toUnarySchema.denote r s ↔ ¬ φ.toUnarySchema.denote r s := by
    rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
    exact Formula.satisfies_neg_iff ..
  obtain_dep ⟨A, A', edgeA, readA, readA'⟩ :=
    js_cover_countable_separate_l Z hw tN tV emb power imageD φ ρ η params
  obtain_dep ⟨B, B', edgeB, readB, readB'⟩ :=
    js_cover_countable_separate_l Z hw tN tV emb power imageD ψ ρ η params
  have subA : M.MemberSubset A D := fun s hs => ((readA s).mp hs).1
  have subB : M.MemberSubset B D := fun s hs => ((readB s).mp hs).1
  have positive (truth : φ.toUnarySchema.denote η a) : M.mem A U :=
    (hSeed A).mpr ⟨subA, A', edgeA, (readA' a).mpr ⟨haD', truth⟩⟩
  have negative (truth : ¬ φ.toUnarySchema.denote η a) : M.mem B U :=
    (hSeed B).mpr ⟨subB, B', edgeB, (readB' a).mpr ⟨haD', (neg η a).mpr truth⟩⟩
  exact ⟨A, A', B, B', edgeA, edgeB, readA, readA', readB, readB', positive, negative⟩

/-- 原生 Łoś 行定理把实际目标满足读回同一原查询的正负迹；正确的一侧属于原支撑的 `E_π` 分量。 -/
theoremₛ js_cover_countable_derived_measure_signed_los_row_l
    {ω c X R D E o G p C T A z env e W Compat r PosTrace NegTrace
      U π seed n L K Y Pred Pred' D' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X Pred Y Pred' π)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (uniform : Sc_uniform_d (kp_pair_l (ZF.modelsKP Z)) ω X R D)
    (hDX : M.mem D X) (closed : Rd_closed_d X)
    (imageD : Rd_entry_d D D' π) (hseedD' : M.mem seed D')
    (posIn : M.mem PosTrace X) (negIn : M.mem NegTrace X)
    (hvalue : Es_value_d (kp_pair_l (ZF.modelsKP Z)) π K L seed U) (ha : Fn0_d n L seed)
    (hD : ∀ s, M.mem s D ↔ Fn0_d n K s)
    (hG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d D X g)
    (hModel : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R o G p C T)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (hA : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω A)
    (henv : M.mem env E) (he : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω C)
    (hv : Rs_eval_d (kp_pair_l (ZF.modelsKP Z)) ω D X R p env e) (hz : M.mem z A)
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v, M.mem v D →
      ∃ f, M.mem f E ∧ Jcf_candidate_env_d W Compat r v f)
    (candidateUnique : ∀ v f g, Jcf_candidate_env_d W Compat r v f →
      Jcf_candidate_env_d W Compat r v g → f = g)
    (posRead : ∀ v, M.mem v PosTrace ↔ M.mem v D ∧
      ∃ f, Jcf_candidate_env_d W Compat r v f ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f)
    (negRead : ∀ v, M.mem v NegTrace ↔ M.mem v D ∧
      ∃ f, Jcf_candidate_env_d W Compat r v f ∧ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f)
    (queryRead : ∀ v f, M.mem v D →
      (Jcf_candidate_env_d W Compat r v f ↔ Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env f v)) :
    (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e → M.mem PosTrace U) ∧
    (¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e → M.mem NegTrace U) := by
  obtain_dep ⟨n₀, D₀, ha₀, hD₀, hSeed⟩ := hvalue
  have hn₀ : n₀ = n := ha₀.domain_eq_l Z.1 ha
  subst n₀
  have hD₀eq : D₀ = D :=
    Z.1.eq_of_same_members D₀ D fun s => (hD₀ s).trans (hD s).symm
  subst D₀
  obtain_dep ⟨P, hP, field⟩ := FilterZF.source_field_exists_l (ZF.modelsKP Z) closed hDX
  have inSource : M.MemberSubset P X := fun T hT => ((hP T).mp hT).1
  obtain_dep ⟨U₀, measure, ultra⟩ :=
    ed_trace_ultrafilter_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb hX hY field inSource imageD hseedD'
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π X Y := by
    obtain_dep ⟨_, _, _, _, _, _, edge⟩ := emb
    exact edge.1.1
  have same : U₀ = U := by
    apply Z.1.eq_of_same_members U₀ U
    intro A
    exact (measure A).trans ((and_congr_left fun image =>
      ⟨fun h => ((hP A).mp h).2, fun h => by
        obtain_dep ⟨A', edge, _⟩ := image
        exact (hP A).mpr ⟨map.input_mem_of_pairMember edge, h⟩⟩).trans (hSeed A).symm)
  have hRel : FilterZF.Rel_ultra_d D P U := same ▸ ultra
  have los := rs_satisfies_l Z hω hX hm theory uniform hDX hP hRel hG hModel hE
    hA henv he hv hz
  have subPos : M.MemberSubset PosTrace D := fun v hv => ((posRead v).mp hv).1
  have subNeg : M.MemberSubset NegTrace D := fun v hv => ((negRead v).mp hv).1
  have posMem : M.mem PosTrace P := (hP PosTrace).mpr ⟨posIn, subPos⟩
  have negMem : M.mem NegTrace P := (hP NegTrace).mpr ⟨negIn, subNeg⟩
  have comp : ∀ v, M.mem v NegTrace ↔ M.mem v D ∧ ¬ M.mem v PosTrace := by
    intro v
    constructor
    · intro hv
      obtain_dep ⟨hvD, f, henv, hnot⟩ := (negRead v).mp hv
      refine ⟨hvD, ?_⟩
      intro hp
      obtain_dep ⟨_, g, hg, hsat⟩ := (posRead v).mp hp
      have same := candidateUnique v f g henv hg
      subst g
      exact hnot hsat
    · rintro ⟨hvD, hp⟩
      obtain_dep ⟨f, _, henv⟩ := candidateTotal v hvD
      by_cases hsat : Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f
      · exact (hp ((posRead v).mpr ⟨hvD, f, henv, hsat⟩)).elim
      · exact (negRead v).mpr ⟨hvD, f, henv, hsat⟩
  have positive (truth : Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e) : M.mem PosTrace U := by
    obtain_dep ⟨B, hB, hall⟩ := los.mp truth
    apply hRel.upward B PosTrace hB posMem
    intro v hvB
    have hvD := hRel.base.bounds B hB v hvB
    obtain_dep ⟨f, _, hassign, hsat⟩ := hall v hvB
    exact (posRead v).mpr ⟨hvD, f, (queryRead v f hvD).mpr hassign, hsat⟩
  have negative (truth : ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e) : M.mem NegTrace U := by
    have notPos : ¬ M.mem PosTrace U := by
      intro hpos
      apply truth
      apply los.mpr
      refine ⟨PosTrace, hpos, ?_⟩
      intro v hvP
      have hvD := subPos v hvP
      obtain_dep ⟨f, candidate, hsat⟩ := ((posRead v).mp hvP).2
      have hfE : M.mem f E := by
        obtain_dep ⟨_, _, _, edge⟩ := candidate
        exact (compatible.bound_l edge).2
      exact ⟨f, hfE, (queryRead v f hvD).mp candidate, hsat⟩
    exact (hRel.complement_l posMem negMem comp).mpr notPos
  exact ⟨positive, negative⟩

/-- 协调律给出局部测度之间的实际逆像：小支撑上的测度一测试拉回大支撑后仍为测度一。 -/
theoremₛ js_cover_countable_derived_measure_pullback_l
    {ω K L F m n q a b U V A : M.Domain}
    (hc : Es_coherent_d (kp_pair_l (ZF.modelsKP Z)) ω K L F)
    (hm : M.mem m ω) (hn : M.mem n ω) (hq : Fn0_d m n q)
    (ha : Fn0_d n L a) (hab : Cp0_d m n L q a b)
    (haV : Rd_entry_d a V F) (hbU : Rd_entry_d b U F)
    (hA : ∀ s, M.mem s A → Fn0_d m K s) (hAU : M.mem A U) :
    ∃ Z, Es_pull_d m n K q A Z ∧ M.mem Z V ∧
      ∀ s, M.mem s Z ↔ Fn0_d n K s ∧ ∃ t, M.mem t A ∧ Cp0_d m n K q s t := by
  obtain_dep ⟨Z, hZ, hmeas⟩ := hc m n q a b U V A hm hn hq ha hab haV hbU hA
  exact ⟨Z, hZ, hmeas.mpr hAU, hZ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
