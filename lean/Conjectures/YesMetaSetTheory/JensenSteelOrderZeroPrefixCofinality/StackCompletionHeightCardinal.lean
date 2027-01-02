import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Card.OrdinalCardinality
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # Jensen–Steel 4.14 的内部基数性

若完备模型把栈高压到较小基数，则同一模型的幂集计算给出
原栈的下一宏层也遗漏的有界序数子集。在原谓词的 Jensen 层级中
选出首次出现这类集合的宏后继，其前驱严格延伸原栈。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

private theoremₛ js_jensen_new_bounded_subset_of_noncardinal_l
    (Z : M.Models ZF) {ω E b s U V δ : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (succ : M.SuccessorOf s b)
    (stack : Ja_value_d E b U) (next : Ja_value_d E s V)
    (oδ : M.IsOrdinal δ) (height : Ra_height_d δ U) (ωδ : M.mem ω δ)
    (collapse : ¬ M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) δ) :
    ∃ κ D, M.mem κ δ ∧ M.MemberSubset D κ ∧ ¬ M.mem D V := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have ow := hw.isOrdinal k
  have os := KP.successor_isOrdinal k ob succ
  obtain_dep ⟨η, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob
  have cut := ja_height_l Z hw ob mul stack
  have same : η = δ :=
    Z.1.eq_of_same_members η δ fun x => (cut x).trans (height x).symm
  obtain_dep ⟨ℓ, sum, _⟩ := ZF.ordinalAddition_existsUnique Z I δ ow
  have product : M.IsOrdinalMultiplication I ℓ ω s :=
    (ZF.ordinalMultiplication_successor_iff Z I ow ob succ).mpr
      ⟨δ, same ▸ mul, sum⟩
  have nextHeight := ja_height_l Z hw os product next
  obtain_dep ⟨κ, card, _⟩ := ZF.ordinalCardinal_existsUnique Z I oδ
  have κδ : M.mem κ δ := by
    rcases KP.ordinal_trichotomy_l k card.1.1 oδ with same | below | above
    · exact (collapse (same ▸ card.1)).elim
    · exact below
    · exact (card.1.2 δ above (card.2.symm Z I)).elim
  obtain ⟨f, bij⟩ := card.2.symm Z I
  have smallω : M.CardinalLessOrEqual I ω κ := by
    obtain ⟨g, inj⟩ := ZF.exists_inclusionInjection Z I (oδ.transitive ω ωδ)
    exact ZF.exists_compositionInjection Z I inj bij.1
  have inf : M.IsInfiniteCardinal I ω κ := ⟨card.1, smallω⟩
  have smallHeight := ZF.oa_omega_size_l Z I hw inf ⟨f, bij.1⟩ sum
  obtain_dep ⟨g, small⟩ :=
    ja_cardinal_bound_by_height_l Z hw os next nextHeight inf smallHeight
  obtain ⟨P, powers, cantor⟩ := ZF.exists_powerSet_cardinalLess Z I κ
  refine ⟨κ, ?_⟩
  apply Classical.byContradiction
  intro noOmission
  have all : M.MemberSubset P V := by
    intro D dP
    exact Classical.byContradiction fun missing => noOmission ⟨D, κδ, (powers D).mp dP, missing⟩
  obtain ⟨j, inc⟩ := ZF.exists_inclusionInjection Z I all
  exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I cantor.1
    (ZF.exists_compositionInjection Z I inc small))

section Completion

variable (Z : M.Models ZF) {E : M.Domain}

/-- 完备模型中的非基数性在同一模型中产生一个连原栈的下一宏层也遗漏的低子集。 -/
theoremₛ js_stack_completion_new_bounded_subset_l
    {ω b U δ : M.Domain} (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (stack : Ja_value_d E b U) (oδ : M.IsOrdinal δ) (height : Ra_height_d δ U)
    (ωδ : M.mem ω δ)
    (collapse : ¬ (ja_model_l Z E).IsCardinal (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) ⟨δ, ja_member_ordinal_l Z E oδ⟩) :
    ∃ s V κ D, M.SuccessorOf s b ∧ Ja_value_d E s V ∧
      M.mem κ δ ∧ M.MemberSubset D κ ∧ Ja_member_d E D ∧ ¬ M.mem D V := by
  let ZN := ja_model_zf_l Z E
  let k := ZF.modelsKP Z
  let kN := ZF.modelsKP ZN
  let e : (ja_model_l Z E).Domain → M.Domain := Subtype.val
  have injective : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full : ∀ a y, M.mem y (e a) ↔ ∃ x, (ja_model_l Z E).mem x a ∧ e x = y := ja_full_l Z E
  have ordinal {a : (ja_model_l Z E).Domain} : (ja_model_l Z E).IsOrdinal a ↔ M.IsOrdinal (e a) :=
    KP.kp_ord_image_l kN k e injective full
  obtain_dep ⟨A, aN, _, sameLevels⟩ := ja_union_trace_l Z E
  let a : (ja_model_l Z E).Domain := ⟨A, aN⟩
  let index : (ja_model_l Z E).Domain := ⟨b, ja_member_ordinal_l Z E ob⟩
  let bound : (ja_model_l Z E).Domain := ⟨δ, ja_member_ordinal_l Z E oδ⟩
  have obN : (ja_model_l Z E).IsOrdinal index := ordinal.mpr ob
  have oδN : (ja_model_l Z E).IsOrdinal bound := ordinal.mpr oδ
  obtain_dep ⟨B, original⟩ := ja_value_exists_l (ZF.models_kpi_l ZN) a index
  have same : e B = U :=
    ja_value_unique_l (ZF.models_kpi_l Z) (original.image_l e injective full)
      ((sameLevels b U ob).mp stack)
  have exactHeight : Ra_height_d bound B := by
    intro x
    change M.mem (e x) δ ↔ M.mem (e x) (e B) ∧ (ja_model_l Z E).IsOrdinal x
    rw [same]
    exact (height (e x)).trans (and_congr_right fun _ => ordinal.symm)
  obtain_dep ⟨s, os, succ⟩ := KP.ordinal_successor_l kN obN
  obtain_dep ⟨V, next⟩ := ja_value_exists_l (ZF.models_kpi_l ZN) a s
  have nextLevel : Ja_value_d E (e s) (e V) :=
    (sameLevels (e s) (e V) (ordinal.mp os)).mpr (next.image_l e injective full)
  have outerSucc : M.SuccessorOf (e s) b := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (full s x).mp hx
      rcases (succ y).mp hy with yb | equal
      · exact .inl yb
      · have eq := ZN.1.eq_of_same_members y index equal
        subst y
        exact .inr (fun _ => Iff.rfl)
    · rintro (xb | equal)
      · obtain ⟨y, yb, rfl⟩ := (full index x).mp xb
        exact (succ y).mpr (.inl yb)
      · have eq := Z.1.eq_of_same_members x b equal
        have inside : M.mem b (e s) := succ.predecessor_mem
        exact eq.symm ▸ inside
  obtain_dep ⟨w, hwN, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l ZN)
  have sameOmega := KP.kp_omega_image_eq_l kN k e injective full hwN hw
  have below : (ja_model_l Z E).mem w bound := by
    change M.mem (e w) δ
    exact sameOmega.symm ▸ ωδ
  obtain_dep ⟨κ, D, κδ, sub, missing⟩ := js_jensen_new_bounded_subset_of_noncardinal_l ZN
    hwN obN succ original next oδN exactHeight below collapse
  exact ⟨e s, e V, e κ, e D, outerSucc, nextLevel, κδ,
    KP.kp_sub_image_l e full sub, D.property, missing⟩

variable (k : M.Models KP) in
private set_predicate Js_completion_birth_d / js_completion_birth_m (E δ V a) in M using k :=
  ⟪∃ X Y, Ja_value_d(E, a, X) ∧ ja_step_sat_l(E, X, Y) ∧
    ∃ κ ∈ δ, ∃ D ∈ Y, D ⊆ κ ∧ D ∉ V⟫

include Z in
/-- 从一个给定层遗漏的低子集选出首个宏后继。前驱中的低子集均已在给定层中。 -/
theoremₛ js_stack_completion_first_bounded_omission_l
    {s V δ κ D : M.Domain} (os : M.IsOrdinal s) (base : Ja_value_d E s V)
    (κδ : M.mem κ δ) (dκ : M.MemberSubset D κ)
    (member : Ja_member_d E D) (missing : ¬ M.mem D V) :
    ∃ a X Y, M.IsOrdinal a ∧ M.MemberSubset s a ∧ Ja_value_d E a X ∧ Ja_step_d E X Y ∧
      (∀ {ν S}, M.mem ν δ → M.MemberSubset S ν → M.mem S X → M.mem S V) ∧
      ∃ ν S, M.mem ν δ ∧ M.MemberSubset S ν ∧ M.mem S Y ∧ ¬ M.mem S V := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨c, C, oc, hC, dc⟩ := member
  obtain_dep ⟨i, ic, B, hB, A, step, da⟩ := (ja_value_equation_l K hC D).mp dc
  let φ : UnarySchema 3 :=
    ⟨closedₛ js_completion_birth_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases E (Fin.cases δ (fun _ => V)), fun _ => E⟩
  have read a : φ.denote ρ a ↔ Js_completion_birth_d E δ V a :=
    readₛ js_completion_birth_sat_l k ..
  obtain_dep ⟨a, oa, first, minimal⟩ := ZF.ordinal_min_l Z φ ρ (oc.mem ic)
    ((read i).mpr ⟨B, A, hB, step, κ, κδ, D, da, dκ, missing⟩)
  obtain_dep ⟨X, Y, level, next, ν, νδ, S, sy, sν, out⟩ := (read a).mp first
  have above : M.MemberSubset s a := by
    rcases KP.ordinal_trichotomy_l k os oa with rfl | lt | gt
    · exact fun _ hx => hx
    · exact oa.transitive s lt
    · exact (out ((ja_value_equation_l K base S).mpr ⟨a, gt, X, level, Y, next, sy⟩)).elim
  refine ⟨a, X, Y, oa, above, level, next, ?_, ν, S, νδ, sν, sy, out⟩
  intro η T ηδ tη tx
  apply Classical.byContradiction
  intro absent
  obtain_dep ⟨j, ja, B', hB', A', move, ta⟩ := (ja_value_equation_l K level T).mp tx
  exact minimal j ja ((read j).mpr ⟨B', A', hB', move, η, ηδ, T, ta, tη, absent⟩)

/-- 在严格延伸原栈的宏后继上回收低序数子集，即得 4.14 的内部基数性。 -/
theoremₛ js_stack_completion_height_cardinal_l
    {ω b U δ : M.Domain} (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (stack : Ja_value_d E b U) (oδ : M.IsOrdinal δ) (height : Ra_height_d δ U)
    (ωδ : M.mem ω δ)
    (returnBounded : ∀ {a X Y κ D}, M.IsOrdinal a → M.mem b a →
      Ja_value_d E a X → Ja_step_d E X Y → M.mem κ δ → M.mem κ X →
      M.MemberSubset D κ → M.mem D Y → M.mem D X) :
    (ja_model_l Z E).IsCardinal (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) ⟨δ, ja_member_ordinal_l Z E oδ⟩ := by
  apply Classical.byContradiction
  intro collapse
  obtain_dep ⟨s, V, κ, D, succ, base, κδ, sub, member, missing⟩ :=
    js_stack_completion_new_bounded_subset_l Z hw ob stack oδ height ωδ collapse
  have os := KP.successor_isOrdinal (ZF.modelsKP Z) ob succ
  obtain_dep ⟨a, X, Y, oa, above, level, step, old, ν, S, νδ, low, sy, out⟩ :=
    js_stack_completion_first_bounded_omission_l Z os base κδ sub member missing
  have ba := above b succ.predecessor_mem
  have νU := ((height ν).mp νδ).1
  have νX := ja_value_mono_l (ZF.models_kpi_l Z) (oa.transitive b ba) stack level ν νU
  exact out (old νδ low (returnBounded oa ba level step νδ νX low sy))

end Completion

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
