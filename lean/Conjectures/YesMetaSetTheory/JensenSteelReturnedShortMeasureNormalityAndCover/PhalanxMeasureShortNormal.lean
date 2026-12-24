import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortFamily
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortPressDown
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureUltrapowerNormal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NormalSource

/-! # 回返测度的原短分量族正规

用原测试的逆像压低实际复合图。在原支撑后追加取得的常值坐标，
再由同一分量图的成员等式验证扩充支撑上的实际大集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一个 `U` 产生的实际分量图满足所属节点的回归扩充条件。 -/
theoremₛ js_measure_short_family_normal_l {ω κ K X R L U P T B C : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (measure : Js_phalanx_normal_measure_d X κ U)
    (lim : M.IsLimitOrdinal κ) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hP : M.mem P X) (power : Source_d X κ P)
    (hT : M.mem T X) (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ T)
    (hB : M.mem B X) (powers : Source_d X T B) (hC : M.mem C X) (families : Source_d X B C) :
    ∃ F, M.mem F X ∧ Em_source_d ω κ L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F ∧
      En_source_d ω κ L X F := by
  obtain_dep ⟨F, hF, family, rows⟩ := js_measure_short_family_l Z source measure hL succ
    hP power hT finite hB powers hC families
  obtain_dep ⟨ultra, press, tails⟩ := js_phalanx_short_ultrapower_normal_l Z source (X := X) (fun _ h => h)
    lim hP power measure
  obtain_dep ⟨S, hS, supports⟩ := (source.sequences_l (ZF.modelsKP Z)).1 L hL
  obtain_dep ⟨c, model⟩ := source.code
  have hκ := source.cardinal_mem
  refine ⟨F, hF, family, js_measure_short_coherence_l Z source hκ hL succ rows, ?_⟩
  intro n a Ua D f i α A hn fa haU space hfX ff ia hA regressive
  have haX := source.transitive S hS a ((supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fa⟩)
  obtain_dep ⟨hAX, _, J, hJ, preimage⟩ := (rows n a Ua D hn fa haU space A).mp hA
  obtain_dep ⟨β, W, hβ, hβα, hW, hit⟩ := js_measure_short_press_down_l Z source lim.1
    hL succ hn haX fa space hfX ff ia regressive hJ preimage ultra press tails
  have βL := (succ β).mpr (.inl hβ)
  obtain_dep ⟨m, b, hm, fb, m', n', endb⟩ := ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega hn
    (fn0_function_l (ZF.modelsKP Z) fa) βL
  have em := endb.source.2.2.2.eq Z.1 fb.2.1
  subst m'
  have en := endb.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fa).2.1
  subst n'
  have ab : M.MemberSubset a b := Fseq_end_d.subset_l (kp_pair_l (ZF.modelsKP Z)) ⟨m, n, endb⟩
  have nb : Rd_entry_d n β b := endb.last_value
  have fb₀ := fn0_of_function_l (ZF.modelsKP Z) fb
  have hbX := source.transitive S hS b ((supports b).mpr ⟨m, hm, fb⟩)
  obtain_dep ⟨V, hbV⟩ := family.total m b hm fb₀
  obtain_dep ⟨E, hEX, hE⟩ := source.space_l Z hm
  let ρ : Env M 4 := ⟨Fin.cases f (Fin.cases A (Fin.cases κ (fun _ => n))), fun _ => n⟩
  let φ : UnarySchema 4 := { code := closedₛ en_graph_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨G, hGX, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory
    φ (by simp only [schema_read, φ]; exact en_graph_delta_l ..) ρ
    (Fin.cases hfX (Fin.cases hAX (Fin.cases hκ (fun _ => source.transitive ω source.omega_mem n hn)))) hEX
  have read s : M.mem s G ↔ M.mem s E ∧ En_graph_d n κ A f s :=
    (spec s).trans (and_congr_right fun _ => readₛ en_graph_sat_l Z.1 ..)
  obtain_dep ⟨p, hp, fp, graph⟩ := js_measure_short_coordinates_l Z source hκ hL succ hm hbX fb₀ hEX hE
  obtain_dep ⟨Q, hQ, pb⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory hκ hp hGX
  have qκ : M.MemberSubset Q κ := fun x hx => ((pb x).mp hx).1
  have preimageQ : Js_measure_preimage_d κ L m b G Q := by
    refine ⟨qκ, fun x hx => (pb x).trans ((and_iff_right hx).trans ?_)⟩
    exact exists_congr fun s => and_congr_right fun _ => (graph x s).trans (and_iff_right hx)
  have incl : M.MemberSubset W Q := by
    intro x hx
    have hxκ := ultra.base.bounds W hW x hx
    obtain_dep ⟨r, hrE, xr⟩ := fp.2.1 x hxκ
    obtain ⟨_, _, patch⟩ := (graph x r).mp xr
    obtain_dep ⟨s, hsA, fs, patchOld, sβ⟩ := hit x hx
    have sr := js_measure_patch_prefix_l Z fa fs ab
      (fun j hj => (endb.length_successor j).mpr (.inl hj)) patchOld patch
    have nβ : Rd_entry_d n β r := by
      rcases patch n endb.length_successor.predecessor_mem β βL nb with same | low
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (same.1 ▸ hβ)).elim
      · exact low.2
    exact (pb x).mpr ⟨hxκ, r, (read r).mpr ⟨hrE, s, hsA, sr, β, hβ, sβ, nβ⟩, xr⟩
  have hGU : M.mem G V := (rows m b V E hm fb₀ hbV hE G).mpr
    ⟨hGX, fun s hs => ((read s).mp hs).1, Q, ultra.upward W Q hW hQ qκ incl, preimageQ⟩
  exact ⟨m, b, V, β, G, hm, endb.length_successor, fb₀, ab, nb, hβα, hbV, hGU,
    fun s hs => ((read s).mp hs).2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
