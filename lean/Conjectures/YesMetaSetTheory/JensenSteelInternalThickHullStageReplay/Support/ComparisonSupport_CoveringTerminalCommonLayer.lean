import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalCommonPower
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFinite
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate

/-! # 由反坍塌共同截点排除终端集合预鼠 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 反坍塌图的原值域在 `lam` 中共尾时，`π″lamBar` 的并就是 `lam`。
    `imageRows` 与 `union` 读取同一个实际截面及其并。 -/
theoremₛ js_cover_terminal_reflection_cut_l
    {ω N V A D π ran image lamBar lam cut : M.Domain}
    (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (reflect : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V D π) (oLam : M.IsOrdinal lam)
    (atLam : Rd_entry_d lamBar lam π) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ b, M.mem b ran ∧ M.mem b lam ∧ M.mem x b)
    (imageRows : ∀ b, M.mem b image ↔ ∃ a, M.mem a lamBar ∧ Rd_entry_d a b π)
    (union : M.IsUnionOf cut image) : cut = lam := by
  apply Z.1.eq_of_same_members cut lam
  intro x
  constructor
  · intro hx
    obtain ⟨b, bImage, xb⟩ := (union x).mp hx
    obtain ⟨a, aBar, ab⟩ := (imageRows b).mp bImage
    have bLam := (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hw reflect tn tv ab atLam).mp aBar
    exact oLam.transitive b bLam x xb
  · intro hx
    obtain ⟨b, bRan, bLam, xb⟩ := cofinal x hx
    obtain ⟨a, ab⟩ := (range b).mp bRan
    have aBar := (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hw reflect tn tv ab atLam).mpr bLam
    exact (union x).mpr ⟨b, (imageRows b).mpr ⟨a, aBar, ab⟩, xb⟩

/-- 把同一反坍塌截点的共同层接到有限度末端比较。用共同层中的平方编号
    传递实际名字关系，并以从 `W` 下降到 `S` 的幂集包含排除对角集。 -/
theoremₛ js_cover_terminal_finite_common_layer_l
    {ω κ K W R S H Y P d A f j E F G μ ν η τ B lam cut N V U D π ran image lamBar : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (limκ : M.IsLimitOrdinal κ)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V) (reflect : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N U V D π)
    (atLam : Rd_entry_d lamBar lam π) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ y, M.mem y ran ∧ M.mem y lam ∧ M.mem x y)
    (imageRows : ∀ y, M.mem y image ↔ ∃ x, M.mem x lamBar ∧ Rd_entry_d x y π)
    (union : M.IsUnionOf cut image)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W) (accW : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (levelS : Ja_value_d F ν S)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y) (accY : Ra_acceptable_d (ZF.modelsKP Z) G η)
    (τW : M.mem τ μ) (τS : M.MemberSubset τ ν) (τY : M.MemberSubset τ η)
    (sharedW : Ja_value_d E τ B) (sharedS : Ja_value_d F τ B) (sharedY : Ja_value_d G τ B)
    (height : Ra_height_d cut B)
    (targetLarge : M.mem τ η → ∀ g, M.mem g Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g cut κ)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P) (inside : M.MemberSubset H Y)
    (hA : M.mem A Y) (names : M.MemberSubset A κ) (present : Fn0_d A S f)
    (onto : ∀ x, M.mem x S → ∃ a, M.mem a A ∧ Rd_entry_d a x f)
    (comparison : Fn0_d S H j) (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (preserves : ∀ x y u v, Rd_entry_d x u j → Rd_entry_d y v j → (M.mem x y ↔ M.mem u v))
    {ne : Nonempty {z // M.mem z Y}} {p : Nat}
    (evaluation : BinarySchema p) (ρ : Env (rt_model_l Y ne) p)
    (transport : ∀ (a u : (rt_model_l Y ne).Domain) x, Rd_entry_d a.val a.val j →
      Rd_entry_d a.val x f → Rd_entry_d x u.val j → evaluation.denote ρ a u)
    (single : ∀ (a u v : (rt_model_l Y ne).Domain), evaluation.denote ρ a u →
      evaluation.denote ρ a v → u = v) : False := by
  have oLam := (js_phalanx_internal_successor_numbering_l Z root next).1
  have cutEq := js_cover_terminal_reflection_cut_l Z root.omega tn tv reflect oLam
    atLam range cofinal imageRows union
  subst cut
  obtain_dep ⟨hκY, fromY, toS, T, q, qW, qY, square, number⟩ :=
    js_cover_terminal_common_power_l Z root limκ next oμ levelW accW levelS oη levelY accY
      τW τS τY sharedW sharedS sharedY height targetLarge
  have diag := js_cover_terminal_finite_l Z (T := T) root (ja_value_trans_l (ZF.models_kpi_l Z) levelY) owner theory hκY inside
    hA names (ja_value_trans_l (ZF.models_kpi_l Z) levelS) present onto comparison fixed preserves qW qY square number
    fromY evaluation ρ transport single
  obtain ⟨C, cW, cκ, notS⟩ := diag.2.2
  exact notS (toS C cW cκ)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
