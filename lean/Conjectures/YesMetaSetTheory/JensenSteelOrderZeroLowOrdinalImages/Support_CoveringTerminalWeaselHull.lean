import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.Collapse.Mostowski
import YesMetaZFC.SetTheory.FinitaryHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickFilter
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 短坍塌捕获所用的带参数厚壳

保留原带参数厚壳定义及其有限参数回收引理。两条声明供同一个短因子
值域上的覆盖段捕获使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 定义 4.26 的带参数形式，应用于定理 3.1 的首后继。 -/
noncomputable def Js_weasel_parameter_hull_d
    (ω Y θ τ allowed labels eval μ z : M.Domain) : Prop :=
  ∀ Γ A H, Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ allowed Γ →
    (∀ x, M.mem x A ↔ M.mem x Γ ∨ M.mem x μ ∨ M.mem x z) →
    Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y labels eval A H →
    ∃ C f, M.TransitiveSet C ∧ Mc_iso_d H C f ∧
      ∀ B, M.mem B Y → M.MemberSubset B μ → M.mem B C

theoremₛ js_weasel_finite_parameter_range_l
    {ω c d N R Y S σ v z : M.Domain}
    (hω : M.IsOmega ω) (tN : M.TransitiveSet N) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N Y σ) (ωY : M.mem ω Y)
    (pair : ∀ a b, M.mem a Y → M.mem b Y → ∃ p, M.mem p Y ∧ Pair_d M p a b)
    (union : ∀ a, M.mem a Y → ∃ p, M.mem p Y ∧ M.IsUnionOf p a)
    (fixed : ∀ i, M.mem i ω → Rd_entry_d i i σ)
    (parameter : Rd_entry_d v z σ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω z) :
    ∀ y, M.mem y z → ∃ x, Rd_entry_d x y σ := by
  intro y hy
  classical
  obtain_dep ⟨n, hn, f, inj⟩ := finite
  obtainₛ e, enum, graph := ⟪i ∈ n ↦ x ∈ z |
    Rd_entry_d(x, i, f) ∨ ((∀ a ∈ z, ¬ Rd_entry_d(a, i, f)) ∧ x = y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i _
    by_cases existsEntry : ∃ x, M.mem x z ∧ Rd_entry_d x i f
    · obtain ⟨x, _, edge⟩ := existsEntry
      exact ⟨x, Or.inl edge⟩
    · exact ⟨y, Or.inr ⟨fun a ha edge => existsEntry ⟨a, ha, edge⟩, rfl⟩⟩
  case unique =>
    intro i _ a b ha hb
    rcases ha with edgeA | ⟨noneA, eqA⟩ <;> rcases hb with edgeB | ⟨noneB, eqB⟩
    · exact inj.2 a b i edgeA edgeB
    · exact (noneB a (inj.1.input_mem_of_pairMember edgeA) edgeA).elim
    · exact (noneA b (inj.1.input_mem_of_pairMember edgeB) edgeB).elim
    · exact eqA.trans eqB.symm
  case bound =>
    intro _ x _ hx
    exact hx.elim (fun edge => inj.1.input_mem_of_pairMember edge) (fun h => h.2.symm ▸ hy)
  have onto x (hx : M.mem x z) : ∃ i, M.mem i n ∧ Rd_entry_d i x e := by
    obtain_dep ⟨i, hi, xi⟩ := inj.1.2.2 x hx
    exact ⟨i, hi, (graph i x).mpr ⟨hi, Or.inl xi⟩⟩
  have fn := fn0_of_function_l (ZF.modelsKP Z) enum
  have eY := sc_finite_function_l (ZF.modelsKP Z) hω tY pair union ωY
    (tY z (arrow.1.1.output_mem_of_pairMember parameter)) hn fn
  let φ : Formula 1 3 := .conj (fn0_m (.bound 1) (.bound 2) .newest)
    (Formula.forallMem (.bound 2)
      (Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2))))
  have φclosed : φ.FreeClosed := by
    simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]
  have φdelta : φ.IsDelta0 :=
    .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
  let env (A : M.Domain) : Env M 2 := ⟨Fin.cases n (fun _ => A), fun _ => A⟩
  have read A g : Formula.satisfies ((env A).push g) φ ↔
      Fn0_d n A g ∧ ∀ a, M.mem a A → ∃ i, M.mem i n ∧ Rd_entry_d i a g := by
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, fn0_sat_l Z.1, rd_entry0_sat_l Z.1] <;> rfl
  have nFixed := fixed n hn
  have relation : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) ((env v).bound i) ((env z).bound i) σ :=
    Fin.cases nFixed (fun _ => parameter)
  have reflect := arrow.forall_delta_l Z hω tN tY source target (.neg φ)
    φclosed (.neg φdelta) (env v) (env z) relation
  have existsSource : ∃ g, M.mem g N ∧ Formula.satisfies ((env v).push g) φ := by
    refine Classical.byContradiction fun absent => ?_
    have failed g (hg : M.mem g N) : Formula.satisfies ((env v).push g) (.neg φ) :=
      (Formula.satisfies_neg_iff ..).mpr (fun h => absent ⟨g, hg, h⟩)
    exact (Formula.satisfies_neg_iff ..).mp (reflect.mp failed e eY) ((read z e).mpr ⟨fn, onto⟩)
  obtain_dep ⟨g, hg, sourceEnum⟩ := existsSource
  obtain_dep ⟨g', _, gg'⟩ := arrow.1.1.2.2 g hg
  have transport := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tN tY source target arrow φ φclosed φdelta
    ((env v).push g) ((env z).push g') (Fin.cases gg' relation)
  obtain_dep ⟨targetFn, targetOnto⟩ := (read z g').mp (transport.mp sourceEnum)
  obtain_dep ⟨i, hi, iy⟩ := targetOnto y hy
  obtain_dep ⟨x, hx, ix⟩ := ((read v g).mp sourceEnum).1.2.1 i hi
  obtain_dep ⟨x', _, xx'⟩ := arrow.1.1.2.2 x (tN v (arrow.1.1.input_mem_of_pairMember parameter) x hx)
  have index := fixed i (hω.transitive (ZF.modelsKP Z) n hn i hi)
  have ix' := (arrow.entry_l Z hω tN tY source target index xx' gg').mp ix
  have eq := (fn0_function_l (ZF.modelsKP Z) targetFn).1.2 i x' y ix' iy
  exact ⟨x, eq ▸ xx'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
