import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverCountableMeasureRows
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.CollectionChoice

/-! # §5.22 的测度原子记录及见证表

原子记录依次存三条代表的长度、支撑、源与目标的定义域对、代表图对、
以及四个读值集合界的源与目标对。见证记录存共同有限支撑及三条重排、
测试定义域、原测试和它的像。所有成员检验都在实际的定义域或集合界中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 已枚举的普通函数原子。原记录含三条有限支撑和分离公式的参数像。 -/
structure Js_countable_measure_atom_d (ω L π : M.Domain) (v : Fin 26 → M.Domain) : Prop where
  length₀ : M.mem (v 0) ω
  length₁ : M.mem (v 1) ω
  length₂ : M.mem (v 2) ω
  support₀ : Fn0_d (v 0) L (v 3)
  support₁ : Fn0_d (v 1) L (v 4)
  support₂ : Fn0_d (v 2) L (v 5)
  domain₀ : Rd_entry_d (v 6) (v 7) π
  domain₁ : Rd_entry_d (v 8) (v 9) π
  domain₂ : Rd_entry_d (v 10) (v 11) π
  function₀ : Rd_entry_d (v 12) (v 13) π
  function₁ : Rd_entry_d (v 14) (v 15) π
  function₂ : Rd_entry_d (v 16) (v 17) π
  source₀ : Fn0_d (v 6) (v 18) (v 12)
  source₁ : Fn0_d (v 8) (v 20) (v 14)
  source₂ : Fn0_d (v 10) (v 22) (v 16)
  support_bound : Rd_entry_d (v 18) (v 19) π
  family_bound : Rd_entry_d (v 20) (v 21) π
  subset_bound : Rd_entry_d (v 22) (v 23) π
  component_bound : Rd_entry_d (v 24) (v 25) π

private set_predicate Jct_candidate_d / jct_candidate_m
    (n c q₀ q₁ q₂ D T T' m₀ m₁ m₂ a₀ a₁ a₂ D₀ D₀' D₁ D₁' D₂ D₂'
      h₀ h₀' h₁ h₁' h₂ h₂' A A' B B' C C' U U' ω L K K' π) in M :=
  ⟪n ∈ ω ∧ Fn0_d(n, L, c) ∧
    Fn0_d(m₀, n, q₀) ∧ Cp0_d(m₀, n, L, q₀, c, a₀) ∧
    Fn0_d(m₁, n, q₁) ∧ Cp0_d(m₁, n, L, q₁, c, a₁) ∧
    Fn0_d(m₂, n, q₂) ∧ Cp0_d(m₂, n, L, q₂, c, a₂) ∧
    Ep_space_d(K, n, D) ∧ rd_entry0_sat_l(T, T', π) ∧ c ∈ T' ∧ (∀ s ∈ T, s ∈ D) ∧
    (∀ s ∈ D, s ∈ T ↔ (Jcm_point_d(K, n, m₀, m₁, m₂, q₀, q₁, q₂, D₀, D₁, D₂, h₀, h₁, h₂, A, B, C, U, s) ↔
      Jcm_point_d(K', n, m₀, m₁, m₂, q₀, q₁, q₂, D₀', D₁', D₂', h₀', h₁', h₂', A', B', C', U', c)))⟫

/-- 见证的第 1、6、7 槽是共同支撑、原测试和它的像。 -/
noncomputable def Js_countable_measure_record_d (ω L K K' π : M.Domain)
    (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain) : Prop :=
  Jct_candidate_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
    (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21)
    (v 22) (v 23) (v 24) (v 25) ω L K K' π

/-- 在原子记录所指定的上侧图上，以共同支撑直接读出命题的真值。 -/
noncomputable def Js_countable_measure_upper_d (K' : M.Domain)
    (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain) : Prop :=
  Jcm_point_d K' (w 0) (v 0) (v 1) (v 2) (w 2) (w 3) (w 4)
    (v 7) (v 9) (v 11) (v 13) (v 15) (v 17) (v 19) (v 21) (v 23) (v 25) (w 1)

/-- 用于根图读回的全局成员方程。记录内部只需在实际有限幂上分离。 -/
theoremₛ Js_countable_measure_record_d.test_l {ω L K K' π : M.Domain}
    {v : Fin 26 → M.Domain} {w : Fin 8 → M.Domain}
    (h : Js_countable_measure_record_d ω L K K' π v w) :
    ∀ s, M.mem s (w 6) ↔ M.mem s (w 5) ∧
      (Jcm_point_d K (w 0) (v 0) (v 1) (v 2) (w 2) (w 3) (w 4)
        (v 6) (v 8) (v 10) (v 12) (v 14) (v 16) (v 18) (v 20) (v 22) (v 24) s ↔
       Js_countable_measure_upper_d K' v w) := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, sub, test⟩ := h
  intro s
  exact ⟨fun hs => ⟨sub s hs, (test s (sub s hs)).mp hs⟩, fun ⟨hs, yes⟩ => (test s hs).mpr yes⟩

/-- 见证列无需预先选好。每条原子行由实际有限并集、秩后继分离及同一反射图给出。 -/
theoremₛ js_cover_countable_measure_record_exists_l
    {ω N V V₀ δ P P' π L K K' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    {v : Fin 26 → M.Domain} (atom : Js_countable_measure_atom_d ω L π v) :
    ∃ w : Fin 8 → M.Domain, Js_countable_measure_record_d ω L K K' π v w := by
  obtain_dep ⟨n, c, q₀, q₁, q₂, D, T, T', hn, hc, f₀, p₀, f₁, p₁, f₂, p₂, space, edge, hit, read⟩ :=
    js_cover_countable_first_measure_row_l Z hw tN tV emb rud rank limit power ωL low upper fixedω fixed
      imageK spaces atom.length₀ atom.length₁ atom.length₂ atom.support₀ atom.support₁ atom.support₂
      atom.domain₀ atom.domain₁ atom.domain₂ atom.function₀ atom.function₁ atom.function₂
      atom.support_bound atom.family_bound atom.subset_bound atom.component_bound
  let w : Fin 8 → M.Domain := fun i => [n, c, q₀, q₁, q₂, D, T, T'].get i
  exact ⟨w, hn, fn0_of_function_l (ZF.modelsKP Z) hc.1, f₀, p₀, f₁, p₁, f₂, p₂, space, edge, hit,
    fun s hs => ((read s).mp hs).1, fun s hs => (read s).trans ⟨And.right, fun yes => ⟨hs, yes⟩⟩⟩

private noncomputable def jct_record_body_m : Formula 1 41 :=
  let witness (i : Fin 8) : Term 41 := .bound ((i.castAdd 26).castAdd 7)
  let atom (i : Fin 26) : Term 41 := .bound ((Fin.natAdd 8 i).castAdd 7)
  let p (i : Fin 5) : Term 41 := .bound (Fin.natAdd 34 (Fin.natAdd 2 i))
  .conj (rt_tuple_m witness (.bound (Fin.natAdd 34 (0 : Fin 7))))
    (.conj (rt_tuple_m atom (.bound (Fin.natAdd 34 (1 : Fin 7))))
      (jct_candidate_m (witness 0) (witness 1) (witness 2) (witness 3)
        (witness 4) (witness 5) (witness 6) (witness 7)
        (atom 0) (atom 1) (atom 2) (atom 3) (atom 4) (atom 5) (atom 6) (atom 7)
        (atom 8) (atom 9) (atom 10) (atom 11) (atom 12) (atom 13) (atom 14) (atom 15)
        (atom 16) (atom 17) (atom 18) (atom 19) (atom 20) (atom 21) (atom 22) (atom 23)
        (atom 24) (atom 25) (p 0) (p 1) (p 2) (p 3) (p 4)))

private theoremₛ jct_record_body_closed_l : jct_record_body_m.FreeClosed := by
  unfold jct_record_body_m
  refine ⟨Internal.rt_tuple_closed_l (d := 41) (n := 7) _ _ (fun _ => rfl) rfl,
    Internal.rt_tuple_closed_l (d := 41) (n := 25) _ _ (fun _ => rfl) rfl, ?_⟩
  apply jct_candidate_m_freeClosed <;> rfl

private def jct_parameters_d (ω L K K' π : M.Domain) : Env M 5 :=
  ⟨fun i => [ω, L, K, K', π].get i, fun _ => ω⟩

include Z in
private theoremₛ jct_record_body_read_l {ω L K K' π p W : M.Domain}
    (v : Fin 34 → M.Domain) :
    let ρ : Env M 7 := ((jct_parameters_d ω L K K' π).push p).push W
    Formula.satisfies (⟨Fin.addCases (m := 34) (n := 7) (motive := fun _ => M.Domain)
      v ρ.bound, ρ.free⟩ : Env M 41) jct_record_body_m ↔
      Rt_tuple_d (fun i : Fin 8 => v (i.castAdd 26)) W ∧
      Rt_tuple_d (fun i : Fin 26 => v (Fin.natAdd 8 i)) p ∧
      Js_countable_measure_record_d ω L K K' π (fun i => v (Fin.natAdd 8 i)) (fun i => v (i.castAdd 26)) := by
  simp only [jct_record_body_m, Formula.satisfies_conj_iff, rt_tuple_sat_l Z.1, jct_candidate_sat_l Z.1,
    Definitional.Term.eval, Fin.addCases_left, Fin.addCases_right, Js_countable_measure_record_d] <;> rfl

/-- 在背景中对真实原子集合收集见证，返回实际单值图。每个编号指向可核查的正或负测试。 -/
theoremₛ js_cover_countable_measure_record_table_l (CM : M.Models ZFC)
    {ω N V V₀ δ P P' π L K K' Atoms : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (atoms : ∀ p, M.mem p Atoms → ∃ v, Rt_tuple_d v p ∧ Js_countable_measure_atom_d ω L π v) :
    ∃ Pool F, Fn0_d Atoms Pool F ∧ ∀ p W, Rd_entry_d p W F →
      ∀ v : Fin 26 → M.Domain, Rt_tuple_d v p → ∃ w : Fin 8 → M.Domain,
        Rt_tuple_d w W ∧ Js_countable_measure_record_d ω L K K' π v w := by
  let ρ := jct_parameters_d ω L K K' π
  let q : Formula 1 7 := rb_exists_m (d := 7) (n := 34) jct_record_body_m
  have cq : q.FreeClosed :=
    (rb_exists_closed_l (d := 7) (n := 34) jct_record_body_m).mpr jct_record_body_closed_l
  let schema : BinarySchema 5 := { code := closedₛ[cq] q }
  have sat p W : schema.denote ρ p W ↔ ∃ (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain),
      Rt_tuple_d v p ∧ Rt_tuple_d w W ∧ Js_countable_measure_record_d ω L K K' π v w := by
    refine (BinarySchema.read_open q cq ρ p W).trans
      ((rb_exists_sat_l (n := 34) ((ρ.push p).push W) jct_record_body_m).trans ?_)
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨cw, cv, h⟩ := (jct_record_body_read_l Z (ω := ω) (L := L) (K := K) (K' := K') (π := π)
        (p := p) (W := W) a).mp ha
      exact ⟨fun i => a (Fin.natAdd 8 i), fun i => a (i.castAdd 26), cv, cw, h⟩
    · rintro ⟨v, w, cv, cw, h⟩
      let a : Fin 34 → M.Domain := Fin.addCases (m := 8) (n := 26) (motive := fun _ => M.Domain) w v
      refine ⟨a, (jct_record_body_read_l Z (ω := ω) (L := L) (K := K) (K' := K') (π := π)
        (p := p) (W := W) a).mpr ?_⟩
      simpa only [a, Fin.addCases_left, Fin.addCases_right] using And.intro cw (And.intro cv h)
  obtain_dep ⟨Pool, F, fF, read⟩ := ZFC.collect_choice_l (kp_pair_l (ZF.modelsKP Z)) CM schema ρ Atoms (by
    intro p hp
    obtain_dep ⟨v, cv, atom⟩ := atoms p hp
    obtain_dep ⟨w, layout⟩ := js_cover_countable_measure_record_exists_l Z hw tN tV emb rud rank limit power
      ωL low upper fixedω fixed imageK spaces atom
    obtain_dep ⟨W, cw⟩ := rt_tuple_exists_l (ZF.modelsKP Z) w
    exact ⟨W, (sat p W).mpr ⟨v, w, cv, cw, layout⟩⟩)
  refine ⟨Pool, F, fn0_of_function_l (ZF.modelsKP Z) fF, fun p W edge v cv => ?_⟩
  obtain_dep ⟨v', w, cv', cw, row⟩ := (sat p W).mp (read p W edge)
  have eq := rt_tuple_inj_l cv' cv
  exact ⟨w, cw, eq ▸ row⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
