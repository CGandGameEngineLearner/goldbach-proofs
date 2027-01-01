import Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureTestsAndCover.PhalanxMeasureHereditaryCover
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureUltrapowerNormal
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism
import YesMetaZFC.Model.SetTheory.Embedding.Range

/-! # 回返测度的原短超幂覆盖

《Measures in Mice》2.10。原 Jensen 序列谓词和施加的测度分别给出。
从原商投影与原坍塌复合出常值图，固定每个有限 `κ` 列，再分离该列空间
与常值像的交集。可接受性把原鼠中的 `κ` 子集送入同一短源。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际商和坍塌固定有限 `κ` 列，从而保留原源的有限幂子集。
    每个旧 `κ` 子集还取得同一个商和坍塌中的实际代表。 -/
theoremₛ js_phalanx_short_ultrapower_cover_l
    {ω κ K X R J Y S U c G p C T F : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (ord : M.IsOrdinal κ) (closed : Rd_closed_d X)
    (ultra : Sf_ultra_d X κ U) (press : Dj_press_down_d X κ U)
    (tails : ∀ β, M.mem β κ → ∃ V, M.mem V U ∧ ∀ i, M.mem i V → M.mem β i)
    (raw : Dj_raw_d κ X U R c G p C T) (collapse : Wc_iso_d C T Y F) :
    Ea_subset_d ω κ X Y ∧ ∀ A, M.mem A X → M.MemberSubset A κ →
      ∃ f B, M.mem f X ∧ Fn0_d κ X f ∧ Rd_entry_d f B p ∧ Rd_entry_d B A F := by
  obtain_dep ⟨a, hx⟩ := source.code
  obtain_dep ⟨b, hy⟩ := target.code
  have model := (rp_model0_iff_l (ZF.modelsKP Z)).mp raw.2.2.2
  have repr := raw.2.2.1
  obtain_dep ⟨P, V, power, relative, _, restricted⟩ := rs_restrict_model_l Z
    source.omega source.transitive hx source.theory source.cardinal_mem ultra repr model
  have uniform := Sc_collection_d.uniform_l (kp_pair_l (ZF.modelsKP Z)) source.collection source.cardinal_small
  obtain_dep ⟨k, constant, read⟩ := rs_constant_embedding_l Z source.omega source.transitive
    hx source.theory uniform source.cardinal_mem power relative repr restricted
  have iso := smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega model.code hy.1 (collapse.bijection_l (ZF.modelsKP Z))
    (fun q r v w qv rw => by
      have vq := collapse.function.bound_l qv
      have wr := collapse.function.bound_l rw
      exact (collapse.member q vq.1 r wr.1 v vq.2 w wr.2 qv rw).trans
        ((hy.2 v w).trans ((and_iff_right vq.2).trans (and_iff_right wr.2))).symm)
  obtain_dep ⟨j, map, compose⟩ := smap_comp_kp_l (ZF.modelsKP Z) constant iso
  have fixed β (hβ : M.mem β κ) : Rd_entry_d β β j := by
    obtain_dep ⟨z, _, edge⟩ := map.1.1.2.2 β (source.transitive κ source.cardinal_mem β hβ)
    obtain_dep ⟨B, front, back⟩ := (compose β z).mp edge
    obtain_dep ⟨_, f, _, value, fB⟩ := (read β B).mp front
    have same := dj_fixed_below_l Z ord source.transitive closed source.cardinal_mem
      ultra press tails raw.2.1 repr model collapse β hβ B z ⟨f, fB, value⟩ back
    exact same.symm ▸ edge
  have covered : Ea_subset_d ω κ X Y := by
    intro n D A hn space sub hAX
    have hDX := source.space_mem_l Z hn space
    have hDY := target.space_mem_l Z hn space
    have finite s (hs : M.mem s D) : Rd_entry_d s s j := by
      have fn := (space s).mp hs
      exact map.fixed_function_l Z source.omega source.transitive collapse.transitive hx hy
        (fixed n (source.below n hn))
        (fun i hi => fixed i (source.below i (source.omega.transitive (ZF.modelsKP Z) n hn i hi)))
        source.cardinal_mem (source.transitive D hDX s hs) fn
        (fun i v entry => fixed v (fn.bound_l entry).2)
    obtain_dep ⟨B, hBY, hAB⟩ := map.1.1.2.2 A hAX
    let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
    let φ : UnarySchema 1 := { code := .mem 0 1 }
    have sat s : φ.denote ρ s ↔ M.mem s B := by
      simp only [φ, schema_eval, Formula.satisfies_mem_iff]; rfl
    obtain_dep ⟨W, hWY, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega collapse.transitive
      hy target.theory φ (.mem ..) ρ (fun _ => hBY) hDY
    have same : W = A := Z.1.eq_of_same_members W A (fun s => by
      rw [spec s, sat s]
      constructor
      · rintro ⟨hs, hsB⟩
        exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega hx hy (finite s hs) hAB).mpr hsB
      · intro hsA
        have hs := sub s hsA
        exact ⟨hs, (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega hx hy (finite s hs) hAB).mp hsA⟩)
    exact same ▸ hWY
  refine ⟨covered, fun A hAX sub => ?_⟩
  have hAY := covered.set_l Z source target hAX sub
  obtain_dep ⟨B, hBC, hBA⟩ := collapse.onto A hAY
  obtain_dep ⟨f, hf⟩ := (model.map.range B).mp hBC
  obtain ⟨hfX, fn⟩ := (repr f).mp (model.map.projection.input_mem_of_pairMember hf)
  exact ⟨f, B, hfX, fn, hf, hBA⟩

/-- 可接受性把原鼠的 `κ` 子集送进 `κ⁺` 高的短源。原测度在该源上的
    同一个商坍塌覆盖原鼠内部的 `H_ν`，并给出各 `κ` 子集的代表。 -/
theoremₛ js_phalanx_returned_measure_hereditary_l
    {ω κ ν A α β K N R J X S L Y T H U c G p C Q F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X S)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L Y T)
    (oα : M.IsOrdinal α) (full : Ja_value_d A α N) (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (hβ : M.mem β α) (short : Ja_value_d A β X) (height : Ra_height_d ν X)
    (oν : M.IsOrdinal ν) (κν : M.mem κ ν) (νN : M.mem ν N) (lim : M.IsLimitOrdinal κ)
    (cardinal : ∀ ζ f, M.mem ζ ν → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ν)
    (smallOrdinal : ∀ μ, M.mem μ ν → ∃ q, M.mem q N ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q μ κ)
    (HN : M.mem H N)
    (hereditary : let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, owner.cardinal_mem⟩⟩
      H_d (rt_pair_l owner.transitive ne Z.1 (owner.algebra_l (ZF.modelsKP Z)).pair) ⟨ν, νN⟩ ⟨H, HN⟩)
    (measure : Js_phalanx_normal_measure_d N κ U)
    (raw : Dj_raw_d κ X U S c G p C Q) (collapse : Wc_iso_d C Q Y F) :
    M.MemberSubset H Y ∧ ∀ B, M.mem B N → M.MemberSubset B κ →
      ∃ f q, M.mem f X ∧ Fn0_d κ X f ∧ Rd_entry_d f q p ∧ Rd_entry_d q B F := by
  let Kpi := ZF.models_kpi_l Z
  have ord := oν.mem κν
  have included := ja_value_mono_l Kpi (oα.transitive β hβ) short full
  have large := js_phalanx_no_small_injection_l Z owner oν νN cardinal κ κν
  have capture B (hBN : M.mem B N) (sub : M.MemberSubset B κ) : M.mem B X :=
    ra_acceptable_initial_subset_l Z oα full acc hβ short ord source.cardinal_mem νN
      (fun x hx => ((height x).mp hx).1) large hBN sub
  obtain_dep ⟨a, model⟩ := owner.code
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  let φ : UnarySchema 1 := { code := closedₛ Formula.subset .newest (.bound 1) }
  have sat B : φ.denote ρ B ↔ M.MemberSubset B κ := by
    simp only [φ, schema_eval, Formula.satisfies_subset_iff]; rfl
  obtain_dep ⟨P, hP, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive model owner.theory
    φ (by simp only [schema_read, φ]; exact .atom ..) ρ (fun _ => owner.cardinal_mem)
    (ja_value_mem_l Kpi hβ short full)
  have power : Source_d N κ P := fun B => (spec B).trans
    ((and_congr_right fun _ => sat B).trans ⟨fun ⟨hBX, sub⟩ => ⟨included B hBX, sub⟩,
      fun ⟨hBN, sub⟩ => ⟨capture B hBN sub, sub⟩⟩)
  obtain ⟨ultra, press, tails⟩ := js_phalanx_short_ultrapower_normal_l Z owner included lim hP power measure
  have closed := (ja_value_closed_l Kpi (oα.mem hβ) short).1
  obtain ⟨shortCover, representatives⟩ := js_phalanx_short_ultrapower_cover_l Z source target
    ord closed ultra press tails raw collapse
  have forward := ea_subset_cover_l Z owner source ord capture
    (fun _ _ B _ _ _ hBX => included B hBX)
  refine ⟨js_phalanx_hereditary_cover_l Z owner target (forward.trans_l shortCover) ord νN
    smallOrdinal ?_, fun B hBN sub => representatives B (capture B hBN sub) sub⟩
  intro x hx
  let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, owner.cardinal_mem⟩⟩
  let W := rt_model_l N ne
  let a : W.Domain := ⟨x, owner.transitive H HN x hx⟩
  obtain_dep ⟨B, μ, tc, hμ, small⟩ := (hereditary a).mp hx
  obtain ⟨f, inj⟩ := small
  have trans : M.TransitiveSet B.val := by
    intro y hy z hz
    let b : W.Domain := ⟨y, owner.transitive B.val B.property y hy⟩
    let d : W.Domain := ⟨z, owner.transitive y b.property z hz⟩
    exact tc.1 b hy d hz
  exact ⟨B.val, μ.val, f.val, trans, tc.2.1, B.property, hμ, f.property,
    (rt_injection_l owner.transitive ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) (owner.algebra_l (ZF.modelsKP Z)).pair f B μ).mp inj⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
