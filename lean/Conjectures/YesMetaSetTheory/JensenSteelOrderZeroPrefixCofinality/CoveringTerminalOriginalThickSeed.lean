import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortHullCapture
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorMiniUniverse
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceAmbientCofinality
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickClubCofinality
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationRange
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraCertificate

/-! # 原首后继的厚种子

沿原长超幂的序数限制取共尾度切片的像，再与目标栈的允许厚见证取交。
实际的厚种子随原比较的长短代表交给覆盖段捕获定理。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

section Seed

variable (Z : M.Models ZF)

/-- 原超幂代表给出在目标全高中共尾的实际序数限制。 -/
private theoremₛ js_cover_original_ordinal_restriction_l
    {ω ν K X R c L F Y S d j E α height : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (family : Em_source_d ω ν L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν L F c d j)
    (oα : M.IsOrdinal α) (rootLevel : Ja_value_d E α X)
    (targetHeight : Ra_height_d height Y) (targetLimit : M.IsLimitOrdinal height) :
    ∃ δ g, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) g δ height ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) g j δ := by
  have arrow := actual.elementary_l Z rootModel.1 target.1
  have targetTransitive := actual.transitive_l Z target.1
  obtain_dep ⟨δ, oδ, rootHeight⟩ := KP.ordinal_part_l (ZF.modelsKP Z) root.transitive
  have inside : M.MemberSubset δ X := fun x hx => ((rootHeight x).mp hx).1
  obtain_dep ⟨g, restriction⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) j δ
  have broad := restriction.isSetFunctionFromTo arrow.1.1 inside
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g δ height := by
    refine ⟨broad.1, broad.2.1, ?_⟩
    intro x hx
    obtain_dep ⟨y, hy, xy⟩ := broad.2.2 x hx
    have oy := arrow.ordinal_l Z root.omega root.transitive targetTransitive rootModel target
      ((restriction.2 x y).mp xy).2 (oδ.mem hx)
    exact ⟨y, (targetHeight y).mpr ⟨hy, oy⟩, xy⟩
  have values : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) g δ :=
    ⟨⟨oδ, fn.1, fn.2.1⟩, fun _ _ _ xy =>
      targetLimit.1.mem (fn.output_mem_of_pairMember xy)⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) g δ :=
    ⟨values, fun x _ y _ xy a b xa yb =>
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega rootModel target arrow
        ((restriction.2 x a).mp xa).2 ((restriction.2 y b).mp yb).2).mp xy⟩
  obtainₛ Rg, range := ⟪ranₛ(g)⟫ using (kp_pair_l (ZF.modelsKP Z)) via fn
  have union : M.IsUnionOf height Rg := by
    intro y
    constructor
    · intro hy
      obtain ⟨hyY, oy⟩ := (targetHeight y).mp hy
      obtain_dep ⟨x, z, hxX, ox, xz, yz⟩ :=
        js_jensen_ultrapower_ordinal_image_cofinal_l Z root rootModel target family actual
          oα rootLevel y hyY oy
      have hx := (rootHeight x).mpr ⟨hxX, ox⟩
      exact ⟨z, (range z).mpr ⟨x, (restriction.2 x z).mpr ⟨hx, xz⟩⟩, yz⟩
    · rintro ⟨z, hz, yz⟩
      obtain_dep ⟨x, xz⟩ := (range z).mp hz
      exact targetLimit.1.transitive z (fn.output_mem_of_pairMember xz) y yz
  exact ⟨δ, g, ⟨targetLimit, increasing, ⟨targetLimit.1, values, Rg, range, union⟩,
    fun _ _ _ xy => fn.output_mem_of_pairMember xy⟩, restriction⟩

/-- 将原图的像与目标允许见证取 τ-闭无界交。 -/
private theoremₛ js_cover_seed_intersection_l
    {ω height χ τ D C : M.Domain}
    (hω : M.IsOmega ω) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) χ height)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ) (ωsmall : M.mem ω χ) (τsmall : M.mem τ χ)
    (leftClub : Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) height τ D) (rightClub : Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) height τ C) :
    ∃ Γ, Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) height τ Γ ∧ M.MemberSubset Γ D ∧ M.MemberSubset Γ C := by
  obtainₛ P, power := ⟪𝒫(height)⟫
  obtain ⟨zero, empty, zeroMem⟩ := hω.1.1
  obtain ⟨one, successor, oneMem⟩ := hω.1.2 zero zeroMem
  have oneNeZero : one ≠ zero := fun eq => empty zero (eq ▸ successor.predecessor_mem)
  obtainₛ G, function, edge := ⟪i ∈ ω ↦ A ∈ P |
    (i = zero ∧ A = D) ∨ (i ≠ zero ∧ A = C)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i _
    by_cases eq : i = zero
    · exact ⟨D, Or.inl ⟨eq, rfl⟩⟩
    · exact ⟨C, Or.inr ⟨eq, rfl⟩⟩
  case unique =>
    intro i _ A B leftRow rightRow
    rcases leftRow with ⟨iz, rfl⟩ | ⟨inz, rfl⟩
    · exact rightRow.elim (fun h => h.2.symm) (fun h => (h.1 iz).elim)
    · exact rightRow.elim (fun h => (inz h.1).elim) (fun h => h.2.symm)
  case bound =>
    intro i A _ row
    exact row.elim (fun h => h.2.symm ▸ (power D).mpr leftClub.1)
      (fun h => h.2.symm ▸ (power C).mpr rightClub.1)
  have rows i A (iA : Rd_entry_d i A G) : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) height τ height A := by
    rcases ((edge i A).mp iA).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨leftClub, leftClub.1⟩
    · exact ⟨rightClub, rightClub.1⟩
  obtain_dep ⟨Γ, strong, read⟩ := js_strong_thick_intersection_l (kp_pair_l (ZF.modelsKP Z)) Z hω cf regular
    ωsmall τsmall ωsmall (fn0_of_function_l (ZF.modelsKP Z) function) ⟨zero, zeroMem⟩ rows
  have zeroD := (edge zero D).mpr ⟨zeroMem, Or.inl ⟨rfl, rfl⟩⟩
  have oneC := (edge one C).mpr ⟨oneMem, Or.inr ⟨oneNeZero, rfl⟩⟩
  exact ⟨Γ, strong.1, fun η hη => ((read η).mp hη).2 zero D zeroD,
    fun η hη => ((read η).mp hη).2 one C oneC⟩

/-- 原比较首个活动后继有一个实际厚种子，种子的每个成员带有原图 `j` 的原像。 -/
theoremₛ js_cover_original_thick_seed_l
    {ω ν K X R c L F Y S d j ν' E α height χ τ allowed : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (family : Em_source_d ω ν L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν L F c d j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j ν ν') (criticalSmall : M.mem ν τ)
    (oα : M.IsOrdinal α) (rootLevel : Ja_value_d E α X)
    (targetHeight : Ra_height_d height Y) (targetCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) χ height)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ) (ωsmall : M.mem ω χ) (τsmall : M.mem τ χ)
    (targetThick : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed Y) :
    ∃ Γ, Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed Γ ∧
      ∀ y, M.mem y Γ → ∃ x, Rd_entry_d x y j := by
  have avoid : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ ν := by
    intro cf
    obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
    rcases cf.minimal (seq.isLimitOrdinal.hasCofinalOrdinalSequence_self Z (kp_pair_l (ZF.modelsKP Z))) with eq | below
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) ν (eq ▸ criticalSmall)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) ν (critical.ordinal.transitive τ below ν criticalSmall)
  obtain_dep ⟨_, targetSeq⟩ := targetCf.hasCofinalSequence
  obtain_dep ⟨δ, g, ordinalMap, restriction⟩ :=
    js_cover_original_ordinal_restriction_l Z root rootModel target family actual oα rootLevel
      targetHeight targetSeq.isLimitOrdinal
  have sourceLimit := ordinalMap.length_isLimitOrdinal Z
  obtain_dep ⟨χ₀, sourceCf₀⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z sourceLimit
  have nond : M.IsCofinalNondecreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) g δ height :=
    ⟨ordinalMap.isLimitOrdinal,
      ⟨ordinalMap.isIncreasing.1, fun x hx y hy xy a b xa yb =>
        Or.inr (ordinalMap.isIncreasing.2 x hx y hy xy a b xa yb)⟩,
      ordinalMap.isLimit, fun x hx y xy => ordinalMap.value_mem hx xy⟩
  have sourceCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) χ δ :=
    (nond.cofinality_eq_lengthCofinality Z (kp_pair_l (ZF.modelsKP Z)) sourceCf₀ targetCf) ▸ sourceCf₀
  obtain_dep ⟨T, trace, unbounded, closed⟩ :=
    tau_club_cofinality_trace_l (kp_pair_l (ZF.modelsKP Z)) Z sourceCf regular τsmall (oc_self_club_l sourceLimit)
  have traceClub : Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) δ τ T :=
    ⟨fun a ha => ((trace a).mp ha).1, unbounded, closed⟩
  have arrow := actual.elementary_l Z rootModel.1 target.1
  have continuous a b (ha : M.mem a T) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a)
      (ab : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b g) :
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z g ∧ M.mem y z := by
    have aj := ((restriction.2 a b).mp ab).2
    have aX := arrow.1.1.input_mem_of_pairMember aj
    obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
    intro y hy
    obtain_dep ⟨x, z, xa, xz, yz⟩ := js_source_ultrapower_continuous_of_ambient_cofinality_l Z
      root rootModel target family actual critical aX seq.isLimitOrdinal aj cf avoid y hy
    have xδ := sourceLimit.1.transitive a (traceClub.1 a ha) x xa
    exact ⟨x, z, xa, (restriction.2 x z).mpr ⟨xδ, xz⟩, yz⟩
  obtain_dep ⟨D, imageClub, image⟩ := js_tau_club_image_l (kp_pair_l (ZF.modelsKP Z)) Z ordinalMap traceClub continuous
  obtain_dep ⟨_, C, targetStrong, targetSubset⟩ := targetThick
  obtain_dep ⟨Γ, club, intoImage, intoTarget⟩ := js_cover_seed_intersection_l Z root.omega
    targetCf regular ωsmall τsmall imageClub targetStrong.1
  have allowedΓ : M.MemberSubset Γ allowed := fun y hy => targetStrong.2 y (intoTarget y hy)
  have inside : M.MemberSubset Γ Y := fun y hy => targetSubset y (intoTarget y hy)
  refine ⟨Γ, ⟨inside, Γ, ⟨club, allowedΓ⟩, fun _ h => h⟩, ?_⟩
  intro y hy
  obtain_dep ⟨_, x, _, xy⟩ := (image y).mp (intoImage y hy)
  exact ⟨x, ((restriction.2 x y).mp xy).2⟩

end Seed

section Capture

variable (zfc : M.Models ZFC)

/-- 在覆盖基数的后继基数处构造同一原图中的厚种子，并用于指定短壳捕获。 -/
theoremₛ js_cover_short_hull_capture_of_original_seed_l
    {ω ν K X R c L F B F₀ H J O U₀ A p T V₀ q C W b Y S d e i j
      J₀ O₀ U₁ A₀ p₀ T₀ V₁ q₀ C₀ W₀ b₀ N S₀ d₀ e₀ i₀ j₀
      θ μ n a f z height τ allowed tip K' pc pd P Q U V α β γ δ G H' eval
      ν' E α₀ χ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ν K X R) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c X R)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (oL : M.IsOrdinal L)
    (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ k, Rd_entry_d k x a))
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) F₀ F H)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ν L X R F J O U₀ A p T V₀)
    (limit : Di_limit_d A p T V₀ q C W) (quotient : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) b C W)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) d Y S) (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω b d C Y e)
    (oldCollapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) e C Y)
    (constantMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) i X C) (constants : Ep_constants_d X q i)
    (longArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) j X Y) (longComp : It_comp_d i e j)
    (short : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ν B X R F₀ J₀ O₀ U₁ A₀ p₀ T₀ V₁)
    (shortLimit : Di_limit_d A₀ p₀ T₀ V₁ q₀ C₀ W₀)
    (shortQuotient : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) b₀ C₀ W₀)
    (shortTarget : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) d₀ N S₀) (shortCollapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω b₀ d₀ C₀ N e₀)
    (shortBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) e₀ C₀ N)
    (shortConstants : Ep_constants_d X q₀ i₀)
    (shortArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) j₀ X N) (shortComp : It_comp_d i₀ e₀ j₀)
    (targetSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ω K' Y S) (μY : M.mem μ Y)
    (ha : Fn0_d n L a) (parameter : Ep_value_d q e a f z) (finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω z)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) X j ν ν') (νμ : M.mem ν μ)
    (muInfinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω μ) (tauSucc : M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ μ)
    (oα₀ : M.IsOrdinal α₀) (rootLevel : Ja_value_d E α₀ X)
    (targetHeight : Ra_height_d height Y) (targetCf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) χ height)
    (τsmall : M.mem τ χ) (targetThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) Y height τ allowed Y)
    (oα : M.IsOrdinal α) (sourceLevel : Ja_value_d P α N)
    (oβ : M.IsOrdinal β) (targetLevel : Ja_value_d Q β Y)
    (oγ : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d P γ N G)
    (oδ : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Q δ Y H')
    (sourcePred : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) pc N P U) (targetPred : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) pd Y Q V)
    (originalCuts : ∀ {a f x y b g P₀ Q₀},
      Ep_value_d q₀ e₀ a f x → Ep_value_d q e a f y →
      Ep_value_d q₀ e₀ b g P₀ → Ep_value_d q e b g Q₀ →
      Ra_cut_d P x P₀ → Ra_cut_d Q y Q₀)
    (originalEval : ∀ q x, Rd_entry_d q x eval ↔ Ra_sw_eval_d (ZF.modelsKP (ZFC.models_zf_l zfc)) ω Q Y H' q x)
    (hullAt : Js_weasel_parameter_hull_d (ZFC.models_zf_l zfc) ω Y height τ allowed ω eval μ z)
    (rootPower : ∀ B, M.mem B X → M.MemberSubset B μ → M.mem B tip)
    (firstPower : ∀ B, M.mem B tip → M.MemberSubset B μ → M.mem B Y) :
    ∃ σ ran v, Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω d₀ d N Y σ ∧ It_comp_d j₀ σ j ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ran σ ∧ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) Y height τ allowed ran ∧
      (∀ x, M.mem x θ → Rd_entry_d x x σ) ∧
      Ep_value_d q₀ e₀ a f v ∧ Rd_entry_d v z σ ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω Y ω eval ran ran ∧
      ∀ A, M.MemberSubset A μ → (M.mem A N ↔ M.mem A Y) ∧
        (M.mem A X → M.mem A N ∧ Rd_entry_d A A σ) := by
  have actual := it_ultra_of_certificate_l zfc root family coherent rootModel target
    full limit quotient oldCollapse bij (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l zfc)) constantMap) constants longComp
  have regular := ZFC.cardinal_succ_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) zfc root.omega muInfinite tauSucc
  have ντ := tauSucc.1.1.transitive μ tauSucc.2.1 ν νμ
  have ωμ := (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) root.omega).eq_or_mem_of_cardinalLessOrEqual (ZFC.models_zf_l zfc) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc)))
    muInfinite.1 muInfinite.2
  have ωτ : M.mem ω τ := ωμ.elim (fun eq => eq.symm ▸ tauSucc.2.1)
    (fun hm => tauSucc.1.1.transitive μ tauSucc.2.1 ω hm)
  have ωsmall := targetCf.isCardinal.1.transitive τ τsmall ω ωτ
  obtain_dep ⟨Γ, thick, image⟩ := js_cover_original_thick_seed_l (ZFC.models_zf_l zfc) root rootModel target
    family actual critical ντ oα₀ rootLevel targetHeight targetCf regular ωsmall τsmall targetThick
  exact js_cover_short_hull_capture_from_comparison_l (ZFC.models_zf_l zfc) root rootModel family coherent atoms normal
    critical.ordinal oL muInfinite.1.1 succ cut supports restriction full limit quotient target
    collapse oldCollapse bij
    constantMap constants longArrow longComp short shortLimit shortQuotient shortTarget shortCollapse
    shortBij shortConstants shortArrow shortComp targetSource μY ha parameter finite thick image
    oα sourceLevel oβ targetLevel oγ sourceOrder oδ targetOrder sourcePred targetPred originalCuts
    originalEval hullAt rootPower firstPower

end Capture

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
