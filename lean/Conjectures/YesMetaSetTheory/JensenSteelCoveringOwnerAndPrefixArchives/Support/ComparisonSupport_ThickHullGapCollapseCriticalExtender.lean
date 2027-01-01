import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullCollapse
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapClosurePointProduction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 4.31 厚壳坍塌的实际临界点

本模块从实际厚壳而非从一个预设的临界点出发。规范坍塌保留所有低于 ν 的
序数；ν 的遗漏使逆坍塌的实际像严格大于 ν。厚壳交中某个实际序数上界
把该像压回这个上界。最后把历史在 ν₁ = ν + 1 处的真实遗漏点送入同一证明。

这里只生产局部比较映射、其临界点及像的上界。扩张子测度、与 W 上扩张子
序列的相干性以及初始段的类型分析仍是后续论文步骤。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际 Skolem 闭厚壳的规范逆坍塌具有临界点 ν。ν 的遗漏排除不动点；
    壳内一个实际序数上界同时成为 ν 的像的上界。 -/
theoremₛ js_thick_hull_inverse_collapse_critical_l
    {ω X T K c R p C S T₀ D₀ K₀ seed hull ν : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K)
    (hHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K seed hull)
    (hν : M.IsOrdinal ν)
    (lower : ∀ α, M.mem α ν → M.mem α hull)
    (miss : ¬ M.mem ν hull)
    (upper : ∃ b, M.mem b hull ∧ M.IsOrdinal b ∧ (ν = b ∨ M.mem ν b)) :
    ∃ B F j e R' image,
      M.TransitiveSet B ∧ Mc_iso_d hull B F ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B hull ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e c B X j ∧
      Rd_entry_d ν image j ∧ M.mem ν image ∧
      (∀ α, M.mem α ν → Rd_entry_d α α j) ∧
      (∀ θ, M.IsOrdinal θ → M.mem θ hull →
        (ν = θ ∨ M.mem ν θ) → (image = θ ∨ M.mem image θ)) ∧
      (∀ b, M.mem b hull → M.IsOrdinal b →
        (ν = b ∨ M.mem ν b) → (image = b ∨ M.mem image b)) ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j ν image ∧
      ∀ B' F', M.TransitiveSet B' → Mc_iso_d hull B' F' → (B = B' ∧ F = F') := by
  let kp := ZF.modelsKP Z
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ hull := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hHull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨d, V, hullElementary, elementary⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP Z)) Z hω source.1 skolem.codes hHull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z hω source.1 reduct)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP Z)) hHull.2.1 reduct)
  obtain_dep ⟨B, F, j, e, R', transB, collapse, inv, entries, target, map⟩ :=
    selem_collapse_l Z hω trans source hullElementary elementary
  have fixedF : ∀ α, M.mem α ν → Rd_entry_d α α F := by
    intro α hα
    obtain_dep ⟨β, _, Fαβ⟩ := collapse.function.2.1 α (lower α hα)
    have hαβ : α = β := mc_fixed_transitive_l (ZF.models_kpi_l Z)
      hν.transitive lower hα
      (collapse.toMc_map_d.canonical_l (ZF.models_kpi_l Z) transB Fαβ)
    exact hαβ.symm ▸ Fαβ
  have fixedJ : ∀ α, M.mem α ν → Rd_entry_d α α j := by
    intro α hα
    exact (entries α α).mpr (fixedF α hα)
  obtain_dep ⟨b, hbH, hbOrd, hνb⟩ := upper
  have hbX : M.mem b X := hHull.2.1 b hbH
  have νX : M.mem ν X := by
    rcases hνb with hνbEq | hνbMem
    · exact hνbEq ▸ hbX
    · exact trans b hbX ν hνbMem
  obtain_dep ⟨β, hβB, Fbβ⟩ := collapse.function.2.1 b hbH
  have memMap x y a d (ha : Rd_entry_d x a j) (hd : Rd_entry_d y d j) :
      M.mem x y ↔ M.mem a d :=
    (collapse.member a d x y ((entries a x).mp ha) ((entries d y).mp hd)).symm
  have hβOrd : M.IsOrdinal β :=
    mem_embedding_ordinal_l kp transB inv.1 memMap ((entries b β).mpr Fbβ) hbOrd
  have hνβ : M.MemberSubset ν β := by
    intro α hαν
    have hαb : M.mem α b := by
      rcases hνb with hνbEq | hνbMem
      · exact hνbEq ▸ hαν
      · exact hbOrd.transitive ν hνbMem α hαν
    exact (collapse.member α b α β (fixedF α hαν) Fbβ).mp hαb
  have hνB : M.mem ν B := by
    rcases KP.ordinal_trichotomy_l kp hν hβOrd with hνβEq | hνβMem | hβν
    · exact hνβEq ▸ hβB
    · exact transB β hβB ν hνβMem
    · have hβfix := fixedF β hβν
      have hbβ : b = β := inv.1.1.1.2 β b β ((entries b β).mpr Fbβ) ((entries β β).mpr hβfix)
      rcases hνb with hνbEq | hνbMem
      · have hνβ : ν = β := hνbEq.trans hbβ
        exact (KP.mem_irrefl_d kp β (hνβ ▸ hβν)).elim
      · exact (KP.mem_irrefl_d kp ν
          (hν.transitive β hβν ν (hbβ ▸ hνbMem))).elim
  obtain_dep ⟨image, imageB, hνimage⟩ := inv.1.1.2.2 ν hνB
  have hFimage : Rd_entry_d image ν F := (entries image ν).mp hνimage
  have himageOrd : M.IsOrdinal image := Smap_d.ordinal_l Z hω transB trans target source map hνimage hν
  have hνimageLt : M.mem ν image := by
    rcases KP.ordinal_trichotomy_l kp hν himageOrd with hνimageEq | hνimageMem | himageν
    · have hνH : M.mem ν hull := (collapse.function.bound_l (hνimageEq.symm ▸ hFimage)).1
      exact (miss hνH).elim
    · exact hνimageMem
    · have himageEq : image = ν := (fn0_function_l kp collapse.function).1.2 image image ν (fixedF image himageν) hFimage
      exact (KP.mem_irrefl_d kp ν (himageEq ▸ himageν)).elim
  have least : ∀ θ, M.IsOrdinal θ → M.mem θ hull →
      (ν = θ ∨ M.mem ν θ) → (image = θ ∨ M.mem image θ) := by
    intro θ hθ hθH hνθ
    rcases KP.ordinal_trichotomy_l kp himageOrd hθ with himageθ | himageθMem | hθimage
    · exact Or.inl himageθ
    · exact Or.inr himageθMem
    · obtain_dep ⟨γ, _, Fθγ⟩ := collapse.function.2.1 θ hθH
      have hγν : M.mem γ ν :=
        (collapse.member θ image γ ν Fθγ hFimage).mp hθimage
      have hθγ : θ = γ :=
        inv.1.1.1.2 γ θ γ ((entries θ γ).mpr Fθγ) (fixedJ γ hγν)
      rcases hνθ with hνθEq | hνθMem
      · have hνγ : ν = γ := hνθEq.trans hθγ
        exact (KP.mem_irrefl_d kp γ (hνγ ▸ hγν)).elim
      · exact (KP.mem_irrefl_d kp ν
          (hν.transitive γ hγν ν (hθγ ▸ hνθMem))).elim
  have moves : ν ≠ image := fun eq => KP.mem_irrefl_d kp ν (eq.symm ▸ hνimageLt)
  refine_pack ⟨B, F, j, e, R', image, transB, collapse, inv, entries, target, map,
    hνimage, hνimageLt, fixedJ, least, ?_, ?_, ?_⟩
  · intro θ hθH hθ hνθ
    exact least θ hθ hθH hνθ
  · exact ⟨hν, νX, himageOrd, hνimage, moves, fixedJ⟩
  · intro B' F' transB' other
    exact mc_map_unique_l (ZF.models_kpi_l Z) collapse.toMc_map_d other.toMc_map_d transB transB'

/-- 4.31 闭合点生产器的直接消费者。ν₁ 处的真实历史遗漏点位于实际
    ν ∪ Γ_{ν₁} 厚壳中，并给出临界点像的非平凡上界。 -/
theoremₛ js_thick_gap_successor_hull_collapse_critical_l
    {ω Ω δ τ X allowed T K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U c R p C S T₀ D₀ K₀ A seed hull : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP Z)) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (trans : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K)
    (hA : Rd_entry_d ν₁ A G)
    (hseed : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hhull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K seed hull)
    (miss : ¬ M.mem ν hull) :
    ∃ B F j e R' b image,
      M.TransitiveSet B ∧ Mc_iso_d hull B F ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B hull ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e c B X j ∧
      Rd_entry_d ν image j ∧ M.mem ν image ∧
      (∀ α, M.mem α ν → Rd_entry_d α α j) ∧
      (image = b ∨ M.mem image b) ∧ M.mem ν b ∧ M.mem b hull ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j ν image ∧
      ∀ B' F', M.TransitiveSet B' → Mc_iso_d hull B' F' → (B = B' ∧ F = F') := by
  let kp := ZF.modelsKP Z
  have hνν₁ : M.mem ν ν₁ := hν₁.predecessor_mem
  have hν₁ν₂ : M.mem ν₁ ν₂ := hν₂.predecessor_mem
  have lower : ∀ α, M.mem α ν → M.mem α hull := by
    intro α hαν
    exact hhull.1 α ((hseed α).mpr (Or.inl hαν))
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ hν₁ν₂
  obtain_dep ⟨b, _, hb⟩ := history.gaps.2.1 ν₁ hν₁ν₂
  have hbOrd : M.IsOrdinal b := hΩ.mem (history.firstGaps ν₁ J b hJ hb).1
  have hbJ : M.mem b J := (history.firstGaps ν₁ J b hJ hb).2.1
  have hullA : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A J := history.oldHulls ν₁ A J hA hJ
  have hJhull : M.MemberSubset J hull :=
    hullA.2.2.2 hull (fun x hx => hhull.1 x ((hseed x).mpr (Or.inr hx))) hhull.2.2.1
  have hbH : M.mem b hull := hJhull b hbJ
  let P : M.Domain → Prop := fun i => ∀ c, Rd_entry_d i c B → ¬ M.mem c i
  have bad : ∃ S, ∀ i, M.mem i S ↔ M.mem i ν₁ ∧ ¬ P i := by
    obtainₛ S, readS := ⟪i ∈ ν₁ | ∃ c ∈ i, rd_entry0_sat_l(i, c, B)⟫ using (kp_pair_l (ZF.modelsKP Z))
    refine ⟨S, fun i => ?_⟩
    constructor
    · intro hi
      obtain_dep ⟨hiν, c, hci, hrow⟩ := (readS i).mp hi
      exact ⟨hiν, fun h => h c hrow hci⟩
    · rintro ⟨hiν, hbad⟩
      refine (readS i).mpr ⟨hiν, ?_⟩
      classical
      apply Classical.byContradiction
      intro hn
      exact hbad (fun c hrow hci => hn ⟨c, hci, hrow⟩)
  have above : P ν₁ := by
    apply hν₁Ordinal.induction P bad
    intro i _oi earlier c hc ci
    have hi := (fn0_function_l kp history.gaps).input_mem_of_pairMember hc
    have hcLength := history.lengthOrdinal.transitive i hi c ci
    obtain_dep ⟨d, _, hd⟩ := history.gaps.2.1 c hcLength
    exact earlier c ci d hd (history.increasing c i d c ci hd hc)
  have hνbStrict : M.mem ν b := by
    rcases KP.ordinal_trichotomy_l kp hν₁Ordinal hbOrd with eq | ν₁b | bν₁
    · exact eq ▸ hνν₁
    · exact hbOrd.transitive ν₁ ν₁b ν hνν₁
    · exact (above b hb bν₁).elim
  obtain_dep ⟨B, F, j, e, R', image, transB, collapse, inv, entries, target, map,
    hνimage, hνimageLt, fixedJ, _least, bound, _critical, unique⟩ :=
    js_thick_hull_inverse_collapse_critical_l Z hω trans source skolem labels rows
      hhull hν.1 lower miss ⟨b, hbH, hbOrd, Or.inr hνbStrict⟩
  exact_pack ⟨B, F, j, e, R', b, image, transB, collapse, inv, entries, target, map,
    hνimage, hνimageLt, fixedJ, bound b hbH hbOrd (Or.inr hνbStrict), hνbStrict, hbH, _critical, unique⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
