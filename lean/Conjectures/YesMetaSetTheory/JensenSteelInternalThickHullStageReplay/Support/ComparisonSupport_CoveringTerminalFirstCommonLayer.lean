import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFirstPresentation
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalCommonLayer

/-! # 共同层排除第一约化末端集合预鼠

把第一约化的实际有限名字搬到原比较终点，使用同一共同层给出的序数
编号构造满射，再把实际名字图交给终端集合预鼠的对角论证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Jensen–Steel 定理 3.1 的集合预鼠分支，第一约化情形。
    原终点载体需要包含原谓词迹的可分离共同求值层。 -/
theoremₛ js_cover_terminal_first_common_layer_l
    {ω κ K W R S H Y P d j E F G μ ν η τ B lam cut N V U D π ran image lamBar
      A' C c A₀ d₀ B₀ ρ p p' seedSet γ O : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (limκ : M.IsLimitOrdinal κ)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V) (reflect : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N U V D π)
    (atLam : Rd_entry_d lamBar lam π) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ y, M.mem y ran ∧ M.mem y lam ∧ M.mem x y)
    (imageRows : ∀ y, M.mem y image ↔ ∃ x, M.mem x lamBar ∧ Rd_entry_d x y π)
    (union : M.IsUnionOf cut image)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W) (accW : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (oν : M.IsOrdinal ν) (levelS : Ja_value_d F ν S)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y) (accY : Ra_acceptable_d (ZF.modelsKP Z) G η)
    (τW : M.mem τ μ) (τS : M.MemberSubset τ ν) (τY : M.MemberSubset τ η)
    (sharedW : Ja_value_d E τ B) (sharedS : Ja_value_d F τ B) (sharedY : Ja_value_d G τ B)
    (height : Ra_height_d cut B)
    (targetLarge : M.mem τ η → ∀ g, M.mem g Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g cut κ)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (hHY : M.mem H Y) (hCY : M.mem C Y)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S A' A₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ H C B₀)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c A₀ d₀ B₀ j sx.1 sy.1)
    (th : M.TransitiveSet H) (cl : Rd_closed_d H)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (same : ∀ y, M.mem y S → (M.mem y F ↔ M.mem y A'))
    (std : Ra_p1_d (ZF.modelsKP Z) ω c S ρ p)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d F γ S O)
    (seed : ∀ y, M.mem y seedSet ↔ M.mem y ρ ∨ y = p)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω F S O seedSet S) (low : M.MemberSubset ρ κ)
    (parameter : Rd_entry_d p p' j) : False := by
  have hw := root.omega
  obtain_dep ⟨oLam, kLam, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z root next
  have cutEq := js_cover_terminal_reflection_cut_l Z hw tn tv reflect oLam atLam range cofinal imageRows union
  subst cut
  have κB := ((height κ).mp kLam).1
  have tY := ja_value_trans_l (ZF.models_kpi_l Z) levelY
  have BY := ja_value_mono_l (ZF.models_kpi_l Z) τY sharedY levelY
  obtain_dep ⟨X, J, xB, jB, sq, inj⟩ := ja_square_into_l Z hw (oμ.mem τW) sharedY limκ κB
  have ρS : M.MemberSubset ρ S := fun a ha => map.inject.1.input_mem_of_pairMember (fixed a (low a ha))
  obtain_dep ⟨_, _, _, _, _, reduct, _⟩ := std.reduct_l Z hw oν levelS ρS
  obtain_dep ⟨A, f, g, gY, aY, names, present, onto, arrows, single⟩ :=
    js_cover_terminal_first_presentation_l Z hw limκ sx sy map th cl fixed oν levelS
      same std.1 reduct og ord seed hull low parameter tY owner theory hHY hCY
      (BY κ κB) (BY X xB) (BY J jB) sq inj
  have ts := ja_value_trans_l (ZF.models_kpi_l Z) levelS
  have preserves x y u v (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) : M.mem x y ↔ M.mem u v := by
    let env (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    have closed : (.mem (.bound 0) (.bound 1) : Formula 1 2).FreeClosed := by
      change (Definitional.Term.bound (0 : Fin 2)).freeSupport = [] ∧
        (Definitional.Term.bound (1 : Fin 2)).freeSupport = []
      exact ⟨rfl, rfl⟩
    exact spred_s1_delta_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx sy map ts th (p := .mem (.bound 0) (.bound 1))
      (.mem ..) closed (env x y) (env u v) (Fin.cases xu (fun _ => yv))
  let ne : Nonempty {x // M.mem x Y} := ⟨⟨H, hHY⟩⟩
  let M₀ := rt_model_l Y ne
  let evalFormula : Formula 1 3 := rd_entry0_m (.bound 1) .newest (.bound 2)
  have evalClosed : evalFormula.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  have evalDelta : Formula.IsDelta0 evalFormula := rd_entry0_delta_l ..
  let evaluation : BinarySchema 1 := { code := closedₛ[evalClosed] evalFormula }
  let ρ₀ : Env M₀ 1 := ⟨fun _ => ⟨g, gY⟩, fun _ => ⟨g, gY⟩⟩
  have sat (a u : M₀.Domain) : evaluation.denote ρ₀ a u ↔ Rd_entry_d a.val u.val g := by
    let ξ := (ρ₀.push a).push u
    exact (BinarySchema.read_open evalFormula evalClosed ρ₀ a u).trans
      ((rt_model_delta_l tY ne evalDelta ξ).trans
        (rd_entry0_sat_l Z.1 (image_env_l Subtype.val ξ) (.bound 1) .newest (.bound 2)))
  exact js_cover_terminal_finite_common_layer_l Z root limκ next tn tv reflect atLam range cofinal
    imageRows union oμ levelW accW levelS oη levelY accY τW τS τY sharedW sharedS sharedY height
    targetLarge owner theory (tY H hHY) aY names present onto (fn0_of_function_l (ZF.modelsKP Z) map.inject.1)
    fixed preserves evaluation ρ₀ (fun a u x _ ax xu => (sat a u).mpr (arrows a.val x u.val ax xu))
    (fun a u v au av => Subtype.ext (single a.val u.val v.val ((sat a u).mp au) ((sat a v).mp av)))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
