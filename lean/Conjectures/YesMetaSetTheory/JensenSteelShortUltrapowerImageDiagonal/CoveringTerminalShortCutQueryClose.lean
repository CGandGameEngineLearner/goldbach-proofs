import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortActualRepresentatives
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortCodeDiagonal
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortQueryRead

/-! # 在原短扩张子码的下段作对角化

全支撑超幂的临界点像 `δ` 可以低于原覆盖基数 `μ`。实际代表与序数行在 `δ`
上编号。查询候选、平方配对和从拥有者回传的集合仍使用原代码域 `μ`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (AM : M.Models ZFC)

/-- 用原码读取 `δ` 以下的查询，并在实际临界点像上闭合对角。 -/
theoremₛ js_cover_short_query_close_at_image_l
    {ω ν K X R μ Kμ Rμ δ κO KO O RO B F F₀ J O₀ U₀ A₀ p t V q P₀ Q₀ c d N S e
      i₀ j₀ H A G T D number C P qSquare repIndex ordinalRows powerν : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (cover : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω μ Kμ X Rμ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (family : Em_source_d ω ν B X F₀) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p t V) (limit : Di_limit_d A₀ p t V q P₀ Q₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P₀ Q₀) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P₀ N e) (trans : M.TransitiveSet N) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P₀ N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (image : Rd_entry_d ν δ j₀) (oμ : M.IsOrdinal μ) (hδμ : M.mem δ μ) (hωδ : M.MemberSubset ω δ)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν)
    (boundedPool : ∀ n E f, M.mem n ω → Ep_space_d ν n E → M.mem f X → Fn0_d E powerν f → M.mem f G)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H) (tests : Source_d X K T)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D H T) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) number D μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ z row s U, M.mem z D ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
        Rd_entry_d row U F ∧ M.mem s U ∧ Rd_entry_d z i number)
    (nodes : ∀ u, M.mem u A ↔ ∃ a f n E, M.mem a J ∧ M.mem f G ∧ KPair_d M u a f ∧
      M.mem n ω ∧ Fn0_d n B a ∧ Ep_space_d ν n E ∧ Fn0_d E powerν f)
    (repNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) repIndex A δ)
    (ordinalFunction : Fn0_d δ A ordinalRows)
    (ordinalValue : ∀ x w, Rd_entry_d x w ordinalRows →
      ∃ b g, KPair_d M w b g ∧ Ep_value_d q e b g x)
    (hμO : M.mem μ O) (hνO : M.mem ν O) (hKO : M.mem K O)
    (hBO : M.mem B O) (hJO : M.mem J O) (hAO : M.mem A O) (hGO : M.mem G O) (hTO : M.mem T O)
    (hDO : M.mem D O) (hnumberO : M.mem number O) (hrepO : M.mem repIndex O) (hordinalO : M.mem ordinalRows O)
    (hPO : M.mem P O) (hqO : M.mem qSquare O) (hPX : M.mem P X) (hqX : M.mem qSquare X) (hCX : M.mem C X)
    (productP : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) P μ μ) (squareNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) qSquare P μ)
    (returnPower : ∀ U, M.mem U O → M.MemberSubset U μ → M.mem U X)
    (capture : ∀ U, M.mem U X → M.MemberSubset U μ → M.mem U N) : False := by
  have cut : M.MemberSubset δ μ := oμ.transitive δ hδμ
  have hδX := cover.transitive μ cover.cardinal_mem δ hδμ
  obtain_dep ⟨_, coverModel⟩ := cover.code
  obtain_dep ⟨_, cutSource⟩ := cover.rebase_l hδX hωδ
    (sc_ordinal_small_l (ZFC.models_zf_l AM) cover.omega cover.transitive coverModel cover.theory hδX (oμ.mem hδμ))
  obtain_dep ⟨L₀, R₀, Q, hQX, bounds, memberGraph, rows⟩ := js_cover_short_query_table_l (ZFC.models_zf_l AM) cover owner
    hμO hνO hKO hBO hJO hAO hGO hTO hDO hnumberO hPO hqO hPX hqX hrepO hordinalO
    productP squareNumber returnPower
  have captureCut U (hUX : M.mem U X) (sub : M.MemberSubset U δ) : M.mem U N :=
    capture U hUX (fun x hx => cut x (sub x hx))
  apply js_cover_short_query_diagonal_l (ZFC.models_zf_l AM) cutSource hPX hQX hCX captureCut
  intro U hUN subU
  obtain_dep ⟨n, a, E, f, hn, haJ, ha, space, hfX, fnF, valueU⟩ :=
    js_cover_short_actual_bounded_repr_l AM root family coherent system limit model target collapse
      trans bij constants comp image (fun _ hx => hx) hpower power hUN subU
  have hfG := boundedPool n E f hn space hfX fnF
  obtain_dep ⟨v, pairV⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))).total a f
  have hvA := (nodes v).mpr ⟨a, f, n, E, haJ, hfG, pairV, hn, ha, space, fnF⟩
  obtain_dep ⟨i, hi, hvi⟩ := repNumber.1.2.2 v hvA
  refine ⟨i, hi, fun x hx => ?_⟩
  obtain_dep ⟨w, hwA, hxw⟩ := ordinalFunction.2.1 x hx
  obtain_dep ⟨b, g, _, _, hbJ, hgG, pairW, _, _, _, _⟩ := (nodes w).mp hwA
  obtain_dep ⟨b', g', pairW', valueX⟩ := ordinalValue x w hxw
  obtain ⟨eb, eg⟩ := kpair_injective_l M pairW' pairW
  subst b' g'
  have read := js_cover_short_candidate_read_l (ZFC.models_zf_l AM) root family system limit model target collapse
    supports restriction tests product index decode (bounds g hgG) (bounds f hfG) memberGraph valueX valueU
  constructor
  · intro hxU
    obtain_dep ⟨r, hrC, candidate⟩ := read.mp hxU
    obtain_dep ⟨s, pair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))).total i x
    have hiμ := cut i hi
    have hxμ := cut x hx
    have hsP := (productP s).mpr ⟨i, hiμ, x, hxμ, pair⟩
    exact ⟨s, hsP, pair, r, hrC, (rows s r).mpr ⟨hsP, ((decode r).mp hrC).1,
      i, hiμ, x, hxμ, v, hvA, w, hwA, pair, hvi, hxw,
      a, haJ, f, hfG, b, hbJ, g, hgG, pairV, pairW, candidate⟩⟩
  · rintro ⟨s, _, pair, r, hrC, hsr⟩
    obtain_dep ⟨_, _, i', _, x', _, v', _, w', _, pair', hvi', hxw',
      a', _, f', _, b', _, g', _, pairV', pairW', candidate⟩ := (rows s r).mp hsr
    obtain ⟨ei, ex⟩ := kpair_injective_l M pair' pair
    subst i' x'
    have ev := repNumber.2 v' v i hvi' hvi
    have ew := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) ordinalFunction).1.2 x w' w hxw' hxw
    subst v' w'
    obtain ⟨ea, ef⟩ := kpair_injective_l M pairV' pairV
    obtain ⟨eb, eg⟩ := kpair_injective_l M pairW' pairW
    subst a' f' b' g'
    exact read.mpr ⟨r, hrC, candidate⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
