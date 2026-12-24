import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderBlockCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyCoherence.TopExtenderSuccessorCoherence

/-! # 同一原顶迭代的后继复制图唯一 -/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一份后继超幂呈示使用起点的原施加记录，坍塌到指定的传递节点。 -/
def Nd_top_copy_presentation_d {ω : M.Domain} (a : Nd_top_class_stage_d Z ω)
    (P L F q e : M.Domain) : Prop :=
  It_payload_d a.move a.critical L F ∧
  ∃ J O U A p T V B S, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω a.critical L a.carrier a.relation F J O U A p T V ∧
    Di_limit_d A p T V q B S ∧ Wc_iso_d B S P e

/-- 后继递归行通过原超幂的实际代表值读取前一复制图。 -/
def Nd_top_successor_copy_row_d {ω : M.Domain}
    (a b a₁ b₁ : Nd_top_class_stage_d Z ω) (σ t : M.Domain) : Prop :=
  ∃ L L' F F' q e q' e',
    Nd_top_copy_presentation_d Z a a₁.carrier L F q e ∧
    Nd_top_copy_presentation_d Z b b₁.carrier L' F' q' e' ∧
    Nd_top_copy_values_d σ q e q' e' t

/-- 两次后继递归可以采用不同的原超幂呈示。共同较长前缀读取两端的
    同一原扩张子和原后继箭头，使两张逐代表复制图相等。 -/
theoremₛ Nd_top_prefix_family_d.successor_copy_row_unique_l
    {ω c₀ : M.Domain} (history : Nd_top_prefix_family_d Z ω c₀) (i k i₁ k₁ : {i : M.Domain // M.IsOrdinal i})
    (si : M.SuccessorOf i₁.val i.val) (sk : M.SuccessorOf k₁.val k.val)
    {σ t t' : M.Domain} (copy : Nd_top_payload_copy_d Z (history.stage i) (history.stage k) σ)
    (f : Fn0_d (history.stage i₁).carrier (history.stage k₁).carrier t)
    (f' : Fn0_d (history.stage i₁).carrier (history.stage k₁).carrier t')
    (row : Nd_top_successor_copy_row_d Z (history.stage i) (history.stage k)
      (history.stage i₁) (history.stage k₁) σ t)
    (row' : Nd_top_successor_copy_row_d Z (history.stage i) (history.stage k)
      (history.stage i₁) (history.stage k₁) σ t') :
    t = t' := by
  have common : ∃ j : {i : M.Domain // M.IsOrdinal i},
      (i₁.val = j.val ∨ M.mem i₁.val j.val) ∧ (k₁.val = j.val ∨ M.mem k₁.val j.val) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) i₁.property k₁.property with eq | lt | gt
    · exact ⟨k₁, Or.inl eq, Or.inl rfl⟩
    · exact ⟨k₁, Or.inr lt, Or.inl rfl⟩
    · exact ⟨i₁, Or.inl rfl, Or.inr gt⟩
  obtain ⟨j, ij, kj⟩ := common
  obtain_dep ⟨α, _, Q, G, E, C, _, _, _, _, hα, lim, old, _, _, _, stages, edges⟩ := history.boundedPrefix j
  have hi₁ : M.mem i₁.val α := ij.elim
    (fun eq => eq.symm ▸ hα) (lim.1.transitive j.val hα i₁.val)
  have hk₁ : M.mem k₁.val α := kj.elim
    (fun eq => eq.symm ▸ hα) (lim.1.transitive j.val hα k₁.val)
  have hi := lim.1.transitive i₁.val hi₁ i.val si.predecessor_mem
  have hk := lim.1.transitive k₁.val hk₁ k.val sk.predecessor_mem
  obtain ⟨ic, ia, ip⟩ := stages i hi
  obtain ⟨kc, ka, kp⟩ := stages k hk
  obtain ⟨ic₁, _, _⟩ := stages i₁ hi₁
  obtain ⟨kc₁, _, _⟩ := stages k₁ hk₁
  obtain_dep ⟨a, aEdge, _⟩ := history.edge_cut_l Z i i₁ (Or.inr si.predecessor_mem)
  obtain_dep ⟨b, bEdge, _⟩ := history.edge_cut_l Z k k₁ (Or.inr sk.predecessor_mem)
  have left := (edges i.val i₁.val a hi₁).mpr aEdge
  have right := (edges k.val k₁.val b hk₁).mpr bEdge
  obtain_dep ⟨L, L', F, F', pay, pay', length, measure⟩ := copy.payload
  have images p p' L₀ L₁ F₀ F₁ (h₀ : Rd_entry_d i.val p E) (h₁ : Rd_entry_d k.val p' E)
      (v₀ : It_payload_d p (history.stage i).critical L₀ F₀)
      (v₁ : It_payload_d p' (history.stage k).critical L₁ F₁) :
      Rd_entry_d L₀ L₁ σ ∧ Rd_entry_d F₀ F₁ σ := by
    have ep := old.tree.move_function.2 i.val p (history.stage i).move h₀ ip
    have ep' := old.tree.move_function.2 k.val p' (history.stage k).move h₁ kp
    subst p p'
    obtain ⟨_, eL, eF⟩ := v₀.unique_l pay
    obtain ⟨_, eL', eF'⟩ := v₁.unique_l pay'
    subst L₀ L₁ F₀ F₁
    exact ⟨length, measure⟩
  obtain_dep ⟨L₀, L₁, F₀, F₁, p, p', t₀, pRow, pRow', payload, payload', _, _, _, solve⟩ :=
    old.successor_copy_coherent_l Z si sk left right ia ka ic kc ic₁ kc₁
      (history.stage i).model (history.stage k).model
      (history.stage i₁).model (history.stage k₁).model copy.map copy.critical images
  have ep := old.tree.move_function.2 i.val p (history.stage i).move pRow ip
  have ep' := old.tree.move_function.2 k.val p' (history.stage k).move pRow' kp
  subst p p'
  have unique (v : M.Domain)
      (fn : Fn0_d (history.stage i₁).carrier (history.stage k₁).carrier v)
      (rule : Nd_top_successor_copy_row_d Z (history.stage i) (history.stage k)
        (history.stage i₁) (history.stage k₁) σ v) : v = t₀ := by
    obtain_dep ⟨L₂, L₃, F₂, F₃, q, e, q', e', src, dst, values⟩ := rule
    obtain_dep ⟨pSrc, J, O, U, A, a, T, V, B, S, system, limit, collapse⟩ := src
    obtain_dep ⟨pDst, J', O', U', A', a', T', V', B', S', system', limit', collapse'⟩ := dst
    obtain ⟨_, eL, eF⟩ := pSrc.unique_l payload
    obtain ⟨_, eL', eF'⟩ := pDst.unique_l payload'
    subst L₂ L₃ F₂ F₃
    exact (solve J O U A a T V q B S e J' O' U' A' a' T' V' q' B' S' e'
      system limit collapse system' limit' collapse').2 v fn values
  exact (unique t f row).trans (unique t' f' row').symm

end YesMetaZFC.SetTheory.LargeCardinal
