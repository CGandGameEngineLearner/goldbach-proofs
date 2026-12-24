import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceComparison
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # Jensen–Steel 4.9(b) 中同一环境壳的两条限制图

在大环境中生成候选的有界 Jensen 历史。沿同一环境逆坍塌反射历史的存在，
在传递壳中恢复原层值和序数高度。由共同序列的截面认出两个壳内层，
再把载体、被动序列和主动顶行的比较搬回原环境。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Stacking
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_stack_pull_history_l
    {ω H U c d R S j P₀ a₀ X₀ P a X : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    (closed : Rd_closed_d U) (oa : M.IsOrdinal a) (level : Ja_value_d P a X)
    (pp : Rd_entry_d P₀ P j) (aa : Rd_entry_d a₀ a j) (xx : Rd_entry_d X₀ X j) :
    ∃ F, M.mem F H ∧ Ra_history_d P₀ a₀ X₀ F := by
  let ψ : Formula 1 4 := ra_history_m (.bound 3) (.bound 2) (.bound 1) .newest
  let φ : Formula 1 3 := .existsE ψ
  let env {V : M.Domain} (ne : Nonempty {x : M.Domain // M.mem x V})
      (P a X : (rt_model_l V ne).Domain) : Env (rt_model_l V ne) 3 :=
    ⟨Fin.cases X (Fin.cases a (fun _ => P)), fun _ => X⟩
  have read {V : M.Domain} (tr : M.TransitiveSet V)
      (ne : Nonempty {x : M.Domain // M.mem x V}) (P a X : (rt_model_l V ne).Domain) :
      Formula.satisfies (env ne P a X) φ ↔ ∃ F, M.mem F V ∧ Ra_history_d P.val a.val X.val F := by
    have body (F : (rt_model_l V ne).Domain) :
        Formula.satisfies ((env ne P a X).push F) ψ ↔ Ra_history_d P.val a.val X.val F.val :=
      (rt_model_delta_l tr ne (φ := ψ) (ra_history_delta_l ..) ((env ne P a X).push F)).trans
        (ra_history_sat_l (ZF.modelsKP Z) _ _ _ _ _)
    simp only [φ, Formula.satisfies_exists_iff, body]
    exact ⟨fun ⟨F, hF⟩ => ⟨F.val, F.property, hF⟩,
      fun ⟨F, fV, hF⟩ => ⟨⟨F, fV⟩, hF⟩⟩
  let x₀ : {x : M.Domain // M.mem x H} := ⟨X₀, map.1.1.input_mem_of_pairMember xx⟩
  let x₁ : {x : M.Domain // M.mem x U} := ⟨X, map.1.1.output_mem_of_pairMember xx⟩
  let nh : Nonempty {x : M.Domain // M.mem x H} := ⟨x₀⟩
  let nu : Nonempty {x : M.Domain // M.mem x U} := ⟨x₁⟩
  let p₀ : (rt_model_l H nh).Domain := ⟨P₀, map.1.1.input_mem_of_pairMember pp⟩
  let p₁ : (rt_model_l U nu).Domain := ⟨P, map.1.1.output_mem_of_pairMember pp⟩
  let i₀ : (rt_model_l H nh).Domain := ⟨a₀, map.1.1.input_mem_of_pairMember aa⟩
  let i₁ : (rt_model_l U nu).Domain := ⟨a, map.1.1.output_mem_of_pairMember aa⟩
  let ρ := env nh p₀ i₀ x₀
  let η := env nu p₁ i₁ x₁
  have move := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 dst.1 map φ
    (show φ.FreeClosed from ra_history_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    ⟨ρ.bound, ρ.free⟩ ⟨η.bound, η.free⟩ (Fin.cases xx (Fin.cases aa (fun _ => pp)))
  obtain_dep ⟨F, fU, hist⟩ := ra_history_local_l Z oa level x₁.property tu
    (closed.with_pred_l (ZF.modelsKP Z) p₁.property)
  exact (read th nh p₀ i₀ x₀).mp ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src nh φ ρ).mpr
    (move.mpr ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) dst nu φ η).mp ((read tu nu p₁ i₁ x₁).mpr ⟨F, fU, hist⟩))))

variable (h : M.Models KP) in
private set_predicate Js_stack_bounded_height_d / js_stack_bounded_height_m (η X) in M using h :=
  ⟪KP.ord0_sat_l(η) ∧ (∀ x ∈ η, x ∈ X ∧ KP.ord0_sat_l(x)) ∧
    (∀ x ∈ X, KP.ord0_sat_l(x) → x ∈ η)⟫

private theoremₛ js_stack_height_read_l (h : M.Models KP) {n}
    (ρ : Env M n) (η X : Term n) :
    Formula.satisfies ρ (js_stack_bounded_height_m η X) ↔
      M.IsOrdinal (η.eval ρ) ∧ Ra_height_d (η.eval ρ) (X.eval ρ) := by
  rw [js_stack_bounded_height_sat_l h, Js_stack_bounded_height_d, Ra_height_d]
  exact ⟨fun h => ⟨h.1, fun x => ⟨h.2.1 x, fun hx => h.2.2 x hx.1 hx.2⟩⟩,
    fun h => ⟨h.1, fun x => (h.2 x).mp, fun x hx ox => (h.2 x).mpr ⟨hx, ox⟩⟩⟩

private theoremₛ js_stack_pull_height_l {ω H U c d R S j η₀ X₀ η X : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    (ee : Rd_entry_d η₀ η j) (xx : Rd_entry_d X₀ X j)
    (oη : M.IsOrdinal η) (ht : Ra_height_d η X) :
    M.IsOrdinal η₀ ∧ Ra_height_d η₀ X₀ := by
  let env (η X : M.Domain) : Env M 2 := ⟨Fin.cases X (fun _ => η), fun _ => X⟩
  let φ : Formula 1 2 := js_stack_bounded_height_m (.bound 1) .newest
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu src dst map φ
    (js_stack_bounded_height_m_freeClosed _ _ rfl rfl)
    (show φ.IsDelta0 from .conj (KP.ord0_delta_l _)
      (.conj (.forallMem _ (.conj (.mem _ _) (KP.ord0_delta_l _)))
        (.forallMem _ (.imp (KP.ord0_delta_l _) (.mem _ _)))))
    (env η₀ X₀) (env η X) (Fin.cases xx (fun _ => ee))
  exact (js_stack_height_read_l (ZF.modelsKP Z) (env η₀ X₀) (.bound 1) .newest).mp
    (transfer.mpr ((js_stack_height_read_l (ZF.modelsKP Z) (env η X) (.bound 1) .newest).mpr ⟨oη, ht⟩))

private theoremₛ js_stack_pull_candidate_l
    {ω H U c d R S j E P₀ a₀ X₀ η₀ P a X η : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    (closed : Rd_closed_d U) (oa : M.IsOrdinal a) (level : Ja_value_d P a X)
    (oη : M.IsOrdinal η) (height : Ra_height_d η X)
    (pp : Rd_entry_d P₀ P j) (aa : Rd_entry_d a₀ a j) (xx : Rd_entry_d X₀ X j)
    (hh : Rd_entry_d η₀ η j) (indexed : Je_seq_indexed_d E)
    (cut : Je_seq_passive_cut_d E η₀ P₀) :
    ∃ F f, M.mem F H ∧ Ra_history_d E a₀ X₀ F ∧ M.IsOrdinal η₀ ∧ Ra_height_d η₀ X₀ ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X₀ X ∧
      (∀ x y, Rd_entry_d x y f ↔ M.mem x X₀ ∧ Rd_entry_d x y j) ∧
      (∀ x y, Rd_entry_d x y f → (M.mem x E ↔ M.mem y P)) := by
  obtain_dep ⟨F, fH, hist⟩ := js_stack_pull_history_l Z hw th tu src dst map closed oa level pp aa xx
  have predLevel := (ra_history_sound_l Z hist).1
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) predLevel
  obtain ⟨ords, ht⟩ := js_stack_pull_height_l Z hw th tu src dst map hh xx oη height
  have agree x (hx : M.mem x X₀) : M.mem x P₀ ↔ M.mem x E := by
    refine ⟨fun hp => ((cut x).mp hp).1, ?_⟩
    intro he
    obtain_dep ⟨i, κ, G, oi, code⟩ := indexed x he
    obtain_dep ⟨q, hq, xq⟩ := code
    have hi := (ht i).mpr ⟨(xq.mem_l M tx hx).1, oi⟩
    exact (cut x).mpr ⟨he, i, hi, κ, G, q, hq, xq⟩
  obtainₛ f, fn, edges := ⟪x ∈ X₀ ↦ y ∈ X | Rd_entry_d(x, y, j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (th X₀ (map.1.1.input_mem_of_pairMember xx) x hx)
    exact ⟨y, xy⟩
  case unique =>
    exact fun x _ y z hy hz => map.1.1.1.2 x y z hy hz
  case bound =>
    exact fun _ _ hx xy => (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy xx).mp hx
  refine ⟨F, f, fH, ra_history_congr_l Z hist agree, ords, ht,
    ⟨fn, ?_⟩, edges, ?_⟩
  · intro x x' y xy x'y
    exact map.1.2 x x' y ((edges x y).mp xy).2 ((edges x' y).mp x'y).2
  · intro x y xy
    obtain ⟨hx, hj⟩ := (edges x y).mp xy
    exact (agree x hx).symm.trans (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst hj pp)

/-- 同一个环境逆坍塌的两条限制图由原边生成。壳内两层的宏观历史及高度
    从原模型反射，沿共同序列读取被动部分和主动顶项的比较。 -/
theoremₛ js_stack_compare_sequence_through_history_l
    {ω H U c d R S j E w W a₀ b₀ a b X₀ Y₀ η₀ ζ₀ P₀ Q₀ A₀ B₀ X Y η ζ P Q A B : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    (closed : Rd_closed_d U) (indexed : Je_seq_indexed_d E) (base : Ja_value_d E w W)
    (aw : M.mem a₀ w) (bw : M.mem b₀ w) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (lx : Ja_value_d P a X) (ly : Ja_value_d Q b Y)
    (oe : M.IsOrdinal η) (oz : M.IsOrdinal ζ) (hx : Ra_height_d η X) (hy : Ra_height_d ζ Y)
    (xp : Je_seq_passive_cut_d E η₀ P₀) (yp : Je_seq_passive_cut_d E ζ₀ Q₀)
    (xt : Js_stack_top_rows_d E η₀ A₀) (yt : Js_stack_top_rows_d E ζ₀ B₀)
    (ai : Rd_entry_d a₀ a j) (bi : Rd_entry_d b₀ b j)
    (xx : Rd_entry_d X₀ X j) (yy : Rd_entry_d Y₀ Y j)
    (he : Rd_entry_d η₀ η j) (hz : Rd_entry_d ζ₀ ζ j)
    (pp : Rd_entry_d P₀ P j) (qq : Rd_entry_d Q₀ Q j)
    (aa : Rd_entry_d A₀ A j) (bb : Rd_entry_d B₀ B j) :
    ∃ F G f g, M.mem F H ∧ M.mem G H ∧ Ra_history_d E a₀ X₀ F ∧ Ra_history_d E b₀ Y₀ G ∧
      M.mem X₀ W ∧ M.mem Y₀ W ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X₀ X ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g Y₀ Y ∧
      (∀ x y, Rd_entry_d x y f ↔ M.mem x X₀ ∧ Rd_entry_d x y j) ∧
      (∀ x y, Rd_entry_d x y g ↔ M.mem x Y₀ ∧ Rd_entry_d x y j) ∧
      (∀ x y, Rd_entry_d x y f → (M.mem x E ↔ M.mem y P)) ∧
      (∀ x y, Rd_entry_d x y g → (M.mem x E ↔ M.mem y Q)) ∧
      Js_stack_sequence_comparison_d X η P A Y ζ Q B := by
  obtain_dep ⟨F, f, fH, histX, oe₀, hx₀, fn, fEdges, fPred⟩ :=
    js_stack_pull_candidate_l Z hw th tu src dst map closed oa lx oe hx pp ai xx he indexed xp
  obtain_dep ⟨G, g, gH, histY, oz₀, hy₀, gn, gEdges, gPred⟩ :=
    js_stack_pull_candidate_l Z hw th tu src dst map closed ob ly oz hy qq bi yy hz indexed yp
  have xLevel := (ra_history_sound_l Z histX).1
  have yLevel := (ra_history_sound_l Z histY).1
  have comparison := js_stack_compare_sequence_collapse_l Z hw th tu src dst map histX.1 histY.1
    oe₀ oz₀ xLevel yLevel hx₀ hy₀ xp yp xt yt xx yy he hz pp qq aa bb
  exact ⟨F, G, f, g, fH, gH, histX, histY, ja_value_mem_l (ZF.models_kpi_l Z) aw xLevel base,
    ja_value_mem_l (ZF.models_kpi_l Z) bw yLevel base, fn, gn, fEdges, gEdges, fPred, gPred, comparison⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
