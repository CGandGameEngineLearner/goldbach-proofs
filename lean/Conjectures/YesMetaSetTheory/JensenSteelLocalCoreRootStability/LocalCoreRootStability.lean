import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxPrefixStabilityMeasure
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # Jensen–Steel 6.1 中两根 phalanx 的稳定性检查

保留 W 的原内部共尾图。背景共尾数界住其定义域，故内部后继基数
严格大于原交换点。由原模型表和交换点表读取 4.8 使用的两条根条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一个 W 内共尾图在背景中也是共尾图，因此 `cf^V(μ) ≤ cf^W(μ)`。 -/
theoremₛ Js_internal_cofinality_d.ambient_lower_l {W η μ τ : M.Domain}
    (inside : Js_internal_cofinality_d W η μ) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ) :
    τ = η ∨ M.mem τ η := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ambient.isCardinal.1 inside.ordinal with eq | lt | short
  · exact Or.inl eq
  · exact Or.inr lt
  · obtain_dep ⟨f, _, cofinal⟩ := inside.cofinal
    have fn := fn0_function_l (ZF.modelsKP Z) cofinal.1
    obtain_dep ⟨A, values⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) fn.1 fn.2.1
    obtain_dep ⟨b, bμ, bound⟩ := (ambient.range_bounded_of_domain_mem Z (kp_pair_l (ZF.modelsKP Z)) short fn values).exists_bound
    obtain_dep ⟨i, _, y, _, iy, by'⟩ := cofinal.2 b bμ
    rcases bound y ((values y).mpr ⟨i, iy⟩) with eq | yb
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b (eq ▸ by')).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b ((inside.limit.1.mem bμ).transitive y yb b by')).elim

/-- 两个最大基数见证若不同，较小者的原编号会在 W 内给出反例。 -/
theoremₛ Js_phalanx_largest_cardinal_d.unique_l {ω κ K W R μ γ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R)
    (largest : Js_phalanx_largest_cardinal_d Z W μ) (other : Js_phalanx_largest_cardinal_d Z W γ) :
    μ = γ := by
  have impossible {a b : M.Domain} (low : Js_phalanx_largest_cardinal_d Z W a)
      (high : Js_phalanx_largest_cardinal_d Z W b) (ab : M.mem a b) : False := by
    obtain_dep ⟨f, fW, index⟩ := low.2.2.2 b high.2.1 high.1
    obtain_dep ⟨c, model⟩ := source.code
    obtain_dep ⟨g, gW, inj⟩ :=
      index.restrict_l Z source.omega source.transitive model source.theory high.2.1 low.2.1 fW
    exact js_phalanx_no_small_injection_l Z source high.1 high.2.1 high.2.2.1 a ab g gW inj
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) largest.1 other.1 with eq | lt | gt
  · exact eq
  · exact (impossible largest other lt).elim
  · exact (impossible other largest gt).elim

/-- 当原交换点至多为背景共尾数时，内部后继基数的稳定性前件不能成立。 -/
theoremₛ js_local_core_exchange_below_cf_successor_l {W η μ τ δ α : M.Domain}
    (inside : Js_internal_cofinality_d W η μ) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (next : Js_internal_cardinal_successor_d Z W η δ) (ατ : α = τ ∨ M.mem α τ) :
    ¬ (δ = α ∨ M.mem δ α) := by
  intro δα
  obtain_dep ⟨_, _, _, _, card⟩ := next
  have ηδ : M.mem η δ := card.2.1
  have oτ := ambient.isCardinal.1
  have oα : M.IsOrdinal α := ατ.elim (fun eq => eq.symm ▸ oτ) oτ.mem
  have ηα : M.mem η α := δα.elim (fun eq => eq ▸ ηδ) (oα.transitive δ · η ηδ)
  have ητ : M.mem η τ := ατ.elim (fun eq => eq ▸ ηα) (oτ.transitive α · η ηα)
  rcases inside.ambient_lower_l Z ambient with eq | τη
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) η (eq ▸ ητ)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) τ (oτ.transitive η ητ τ τη)

/-- 6.1 在原 `Q` 和 `L` 上产生 4.8 的 `rootsHeight` 与 `rootsMeasure`。
    早根是 W，末根是小鼠 P。原交换点的上界排除跨根条款 (2) 的前件。 -/
theoremₛ js_local_core_phalanx_root_inputs_l
    {ω Ω K μ τ α W R P S w p zero one β T Q G E A Degrees N L D : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (empty : ∀ i, ¬ M.mem i zero) (nextRoot : M.SuccessorOf one zero)
    (wRow : Rd_entry_d zero w Q) (pRow : Rd_entry_d one p Q)
    (wCode : KPair_d M w W R) (pCode : KPair_d M p P S)
    (exchange : Rd_entry_d zero α L) (ατ : α = τ ∨ M.mem α τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K W R) (largest : Js_phalanx_largest_cardinal_d Z W μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ) (height : Ra_height_d Ω W) (cardΩ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (pTrans : M.TransitiveSet P) (smallP : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ν) :
    (∀ i c X R, (M.mem i one ∨ i = one) → Rd_entry_d i c Q →
      KPair_d M c X R → ¬ M.mem Ω X) ∧
    (∀ {i j b d X R Y S γ κ δ cut U}, M.mem i j → (j = one ∨ M.mem j one) →
      Rd_entry_d i b Q → Rd_entry_d j d Q → KPair_d M b X R → KPair_d M d Y S →
      Ra_height_d Ω X → Js_phalanx_largest_cardinal_d Z X γ → Js_internal_cofinality_d X κ γ →
      Js_internal_cardinal_successor_d Z X κ δ → Rd_entry_d i cut L →
      (δ = cut ∨ M.mem δ cut) → ¬ Js_phalanx_normal_measure_d Y κ U) := by
  have first {i : M.Domain} (hi : M.mem i one) : i = zero := by
    rcases (nextRoot i).mp hi with iz | eq
    · exact (empty i iz).elim
    · exact Z.1.eq_of_same_members i zero eq
  have leftCarrier {i c X V : M.Domain} (hi : M.mem i one) (row : Rd_entry_d i c Q)
      (code : KPair_d M c X V) : X = W := by
    have same := tree.models.2 zero c w (first hi ▸ row) wRow
    exact (kpair_injective_l M (same ▸ code) wCode).1
  refine ⟨?_, ?_⟩
  · intro i c X V root row code ΩX
    rcases root with hi | eq
    · have ΩW : M.mem Ω W := leftCarrier hi row code ▸ ΩX
      exact KP.mem_irrefl_d (ZF.modelsKP Z) Ω ((height Ω).mpr ⟨ΩW, cardΩ.1⟩)
    · subst i
      have same := tree.models.2 one c p row pRow
      have XP := (kpair_injective_l M (same ▸ code) pCode).1
      have ΩP : M.mem Ω P := XP ▸ ΩX
      obtain_dep ⟨ν, νΩ, size⟩ := smallP
      obtain_dep ⟨f, inj⟩ := size
      obtain_dep ⟨g, incl⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (pTrans Ω ΩP)
      exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z cardΩ νΩ (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) incl inj)
  · intro i j b d X V Y S γ κ δ cut U ij jRoot iRow _ iCode _ _ candidate cofinal next cutRow bound _
    have iRoot : M.mem i one := jRoot.elim (fun eq => eq ▸ ij) (fun hj => (empty i (first hj ▸ ij)).elim)
    have XW := leftCarrier iRoot iRow iCode
    subst X
    have μγ := largest.unique_l Z source candidate
    have cutα := tree.lambdas.2 zero cut α (first iRoot ▸ cutRow) exchange
    exact js_local_core_exchange_below_cf_successor_l Z (μγ.symm ▸ cofinal) ambient next ατ (cutα ▸ bound)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
