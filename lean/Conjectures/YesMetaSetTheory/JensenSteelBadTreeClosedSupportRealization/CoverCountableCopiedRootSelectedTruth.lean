import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverCountableCopiedRootTable

/-! # §5.22 复制根表的所选真值行

第 63 轮的统一表覆盖全部实际普通代表行 `RepR × D` 与坐标 `ω`。坏树见证
只选择其中可数多行；本文件把这张真实选择表限制到统一表，先得到内部所选
根对象图，再沿原根图得到单一内部选值图。该选值图同时充当正度有限支撑
构造的枚举行，因而不再要求调用者另给 `rootEnum`。整个构造不枚举 `D`。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jcrs_selected_value_d / jcrs_selected_value_m
    (W WI Roots Selected i x) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ q ∈ WI, ∃ w ∈ W, rd_entry0_sat_l(i, w, Selected) ∧
    kpair0_sat_l(q, w, i) ∧ rd_entry0_sat_l(q, x, Roots)⟫

private theoremₛ jcrs_selected_value_delta_l {d}
    (W WI Roots Selected i x : Term d) :
    (jcrs_selected_value_m W WI Roots Selected i x).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (?_))
  exact .conj (rd_entry0_delta_l ..)
    (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

/-- 从统一复制根表与实际选择行构造单一内部所选根对象图，并沿原根图得到
所选值图。`Selected` 是坏树见证已经给出的真实可数选择表；本定理不要求
`D` 可数，也不引入任何替代枚举。 -/
theoremₛ js_countable_copied_root_selected_values_l
    {ω κ Ksrc C' R' c' V L X RepR D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u W WI Roots J Selected : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (hX : M.mem X C') (hW : M.mem W C') (hWI : M.mem WI C')
    (hRoots : M.mem Roots C') (hJ : M.mem J C') (hV : M.mem V C')
    (hSelected : M.mem Selected C')
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W RepR D)
    (productWI : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) WI W ω)
    (roots : Fn0_d WI X Roots)
    (rootsRead : ∀ q x, Rd_entry_d q x Roots ↔ M.mem q WI ∧
      Jcrt_copied_table_choice_d W RepR ω V L X f D S C U Params P Proj
        A Len RowParams PA PB PG PJ u q x)
    (rootGraph : Fn0_d X V J)
    (selectedRows : Fn0_d ω W Selected) :
    ∃ SelectedRoots RootValues, M.mem SelectedRoots C' ∧ M.mem RootValues C' ∧
      Fn0_d ω X SelectedRoots ∧ Fn0_d ω V RootValues ∧
      (∀ i x, Rd_entry_d i x SelectedRoots ↔ M.mem i ω ∧
        ∃ w, M.mem w W ∧ Rd_entry_d i w Selected ∧
          ∃ r s, M.mem r RepR ∧ M.mem s D ∧ KPair_d M w r s ∧
            Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
              A Len RowParams PA PB PG PJ u r i x) ∧
      (∀ i x, Rd_entry_d i x RootValues ↔
        ∃ r, M.mem r X ∧ Rd_entry_d i r SelectedRoots ∧ Rd_entry_d r x J) := by
  classical
  let ρ : Env M 4 :=
    ⟨Fin.cases Selected (Fin.cases Roots (Fin.cases WI (fun _ => W))), fun _ => W⟩
  let φ : BinarySchema 4 := {
    code := closedₛ jcrs_selected_value_m (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read (i x : M.Domain) : φ.denote ρ i x ↔
      ∃ q, M.mem q WI ∧ ∃ w, M.mem w W ∧
        Rd_entry_d i w Selected ∧ KPair_d M q w i ∧ Rd_entry_d q x Roots := by
    simp only [φ, schema_eval, jcrs_selected_value_sat_l Z.1]
    rfl
  have total : ∀ i, M.mem i ω → ∃ x, M.mem x X ∧ φ.denote ρ i x := by
    intro i hi
    obtain_dep ⟨w, hw, hiw⟩ := selectedRows.2.1 i hi
    obtain_dep ⟨q, hqwi⟩ := (kp_pair_l (ZF.modelsKP Z)).total w i
    have hqWI : M.mem q WI := (productWI q).mpr ⟨w, hw, i, hi, hqwi⟩
    obtain_dep ⟨x, hx, hqx⟩ := roots.2.1 q hqWI
    exact ⟨x, hx, (read i x).mpr ⟨q, hqWI, w, hw, hiw, hqwi, hqx⟩⟩
  have unique : ∀ i x y, φ.denote ρ i x → φ.denote ρ i y → x = y := by
    intro i x y hx hy
    obtain_dep ⟨q, _, w, _, hiw, hqwi, hqx⟩ := (read i x).mp hx
    obtain_dep ⟨q', _, w', _, hiw', hqwi', hq'y⟩ := (read i y).mp hy
    have sameW : w' = w := (fn0_function_l (ZF.modelsKP Z) selectedRows).1.2 i w' w hiw' hiw
    subst w'
    have sameQ : q' = q := kpair_unique_l M Z.1 hqwi' hqwi
    subst q'
    exact (fn0_function_l (ZF.modelsKP Z) roots).1.2 q x y hqx hq'y
  obtain_dep ⟨SelectedRoots, hSelectedRoots, selectedRoots, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jcrs_selected_value_delta_l ..)
      ρ (Fin.cases hSelected (Fin.cases hRoots (Fin.cases hWI (fun _ => hW))))
      target.omega_mem hX total
  have selectedRead (i x : M.Domain) : Rd_entry_d i x SelectedRoots ↔
      M.mem i ω ∧ ∃ w, M.mem w W ∧ Rd_entry_d i w Selected ∧
        ∃ r s, M.mem r RepR ∧ M.mem s D ∧ KPair_d M w r s ∧
          Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
            A Len RowParams PA PB PG PJ u r i x := by
    constructor
    · intro hix
      obtain_dep ⟨q, _, w, _, hiw, hqwi, hqx⟩ := (read i x).mp (spec i x hix)
      obtain_dep ⟨_, w₀, hw₀, i₀, hi₀, r, hr, s, hs, hwrs, hqwi₀, hchoice⟩ :=
        (rootsRead q x).mp hqx
      obtain_dep ⟨sameW, sameI⟩ := kpair_injective_l M hqwi₀ hqwi
      subst w
      subst i₀
      exact ⟨hi₀, w₀, hw₀, hiw, r, s, hr, hs, hwrs, hchoice⟩
    · rintro ⟨hi, w, hw, hiw, r, s, hr, hs, hwrs, hchoice⟩
      obtain_dep ⟨q, hqwi⟩ := (kp_pair_l (ZF.modelsKP Z)).total w i
      have hqWI : M.mem q WI := (productWI q).mpr ⟨w, hw, i, hi, hqwi⟩
      have hqx : Rd_entry_d q x Roots := (rootsRead q x).mpr ⟨hqWI,
        w, hw, i, hi, r, hr, s, hs, hwrs, hqwi, hchoice⟩
      have htruth : φ.denote ρ i x :=
        (read i x).mpr ⟨q, hqWI, w, hw, hiw, hqwi, hqx⟩
      obtain_dep ⟨x', _, hix'⟩ := selectedRoots.2.1 i hi
      have htruth' : φ.denote ρ i x' := spec i x' hix'
      have sameX : x' = x := unique i x' x htruth' htruth
      subst x'
      exact hix'
  obtain_dep ⟨RootValues, hRootValues, rootValues, rootRead⟩ :=
    js_countable_root_value_table_l Z target mc' hX hSelectedRoots hJ hV
      selectedRoots rootGraph
  exact ⟨SelectedRoots, RootValues, hSelectedRoots, hRootValues,
    selectedRoots, rootValues, selectedRead, rootRead⟩

/-- 用统一表的真实所选值图替换正度有限支撑构造中的 `rootEnum`。

`SelectedRoots` 是所选根对象图，`RootValues` 是它沿原根图得到的选值图。
正度支撑关系直接以 `RootValues` 为枚举行，所以最终界包含的是坏树见证
实际选中的根值，而不是另一个外部枚举中的值。 -/
theoremₛ js_countable_copied_root_selected_component_support_l
    {ω κ Ksrc C' R' c' V L X RepR D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u W WI Roots J CompR FamilySpace Coords Families
      Supports A' PairPool Cand₀ Selected : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (hω : M.IsOmega ω) (ωL : M.MemberSubset ω L)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (supportRows : Fn0_d ω S Supports)
    (hL : M.mem L C') (hS : M.mem S C') (hV : M.mem V C')
    (hA' : M.mem A' C') (hCand₀ : M.mem Cand₀ C') (hX : M.mem X C')
    (hW : M.mem W C') (hWI : M.mem WI C') (hRoots : M.mem Roots C')
    (hJ : M.mem J C') (hCompR : M.mem CompR C')
    (hFamilySpace : M.mem FamilySpace C') (hCoords : M.mem Coords C')
    (hFamilies : M.mem Families C') (hSelected : M.mem Selected C')
    (hVC : M.MemberSubset V C')
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W RepR D)
    (productWI : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) WI W ω)
    (roots : Fn0_d WI X Roots)
    (rootsRead : ∀ q x, Rd_entry_d q x Roots ↔ M.mem q WI ∧
      Jcrt_copied_table_choice_d W RepR ω V L X f D S C U Params P Proj
        A Len RowParams PA PB PG PJ u q x)
    (rootGraph : Fn0_d X V J)
    (selectedRows : Fn0_d ω W Selected)
    (familyCoords : Fn0_d ω CompR Coords)
    (familyGraphs : Fn0_d ω FamilySpace Families)
    (familyFunctions : ∀ i F, Rd_entry_d i F Families → Fn0_d CompR V F)
    (measure : ∀ i w r a F x y,
      Rd_entry_d i w Selected →
      (∃ r₀ s₀, M.mem r₀ RepR ∧ M.mem s₀ D ∧ KPair_d M w r₀ s₀ ∧
        Jcrp_copied_root_choice_d ω V L X f s₀ D S C U Params P Proj
          A Len RowParams PA PB PG PJ u r₀ i r) →
      Rd_entry_d r x J → Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem x y)
    (mark : ∀ i a F y,
      Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem y A')
    (power : M.IsPowerSetOf Cand₀ PairPool)
    (pool : ∀ a b, M.mem a ω → M.mem b V → ∀ p,
      KPair_d M p a b → M.mem p PairPool) :
    ∃ SelectedRoots RootValues supportRel Bound,
      M.mem SelectedRoots C' ∧ M.mem RootValues C' ∧
      M.mem supportRel C' ∧ M.mem Bound C' ∧
      Fn0_d ω X SelectedRoots ∧ Fn0_d ω V RootValues ∧
      (∀ i x, Rd_entry_d i x SelectedRoots ↔ M.mem i ω ∧
        ∃ w, M.mem w W ∧ Rd_entry_d i w Selected ∧
          ∃ r s, M.mem r RepR ∧ M.mem s D ∧ KPair_d M w r s ∧
            Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
              A Len RowParams PA PB PG PJ u r i x) ∧
      (∀ i x, Rd_entry_d i x RootValues ↔
        ∃ r, M.mem r X ∧ Rd_entry_d i r SelectedRoots ∧ Rd_entry_d r x J) ∧
      (∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel) ∧
      (∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
        ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
          Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x RootValues ∧
          M.mem x y ∧ M.mem y A') ∧
      (∀ i x, M.mem i ω → Rd_entry_d i x RootValues →
        M.mem x Bound ∧ ∃ y, M.mem y Bound ∧ M.mem x y ∧ M.mem y A') := by
  obtain_dep ⟨SelectedRoots, RootValues, hSelectedRoots, hRootValues,
      selectedRoots, rootValues, selectedRead, rootRead⟩ :=
    js_countable_copied_root_selected_values_l Z target mc' hX hW hWI hRoots hJ hV
      hSelected product productWI roots rootsRead rootGraph selectedRows
  have measureSelected : ∀ i r a F x y,
      Rd_entry_d i r SelectedRoots → Rd_entry_d r x J →
      Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem x y := by
    intro i r a F x y hir hrx hia hiF hay
    obtain_dep ⟨w, _, hiw, r₀, s₀, hr₀, hs₀, hwr₀, hchoice⟩ :=
      ((selectedRead i r).mp hir).2
    exact measure i w r a F x y hiw ⟨r₀, s₀, hr₀, hs₀, hwr₀, hchoice⟩
      hrx hia hiF hay
  have rootEnumSelected : ∀ i r x,
      Rd_entry_d i r SelectedRoots → Rd_entry_d r x J → Rd_entry_d i x RootValues := by
    intro i r x hir hrx
    exact (rootRead i x).mpr ⟨r, (selectedRoots.bound_l hir).2, hir, hrx⟩
  obtain_dep ⟨supportRel, Bound, hRel, hBound, total, witness, bounded⟩ :=
    positive_root_component_support_relation_l Z target mc' hω ωL supports supportRows
      hL hS hV hA' hCand₀ hX hSelectedRoots hJ hCompR hFamilySpace hCoords hFamilies hVC
      selectedRoots rootGraph familyCoords familyGraphs familyFunctions measureSelected mark
      rootValues rootEnumSelected power pool
  exact ⟨SelectedRoots, RootValues, supportRel, Bound,
    hSelectedRoots, hRootValues, hRel, hBound, selectedRoots, rootValues,
    selectedRead, rootRead, total, witness, bounded⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
