import YesMetaZFC.SetTheory.CumulativeRelativeClosure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoveringTerminalShortGraphCodes
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value

/-! # 原有界代表和序数行的严格段编号

实际支撑列和其函数的相对幂集码共同确定每个节点。在拥有者中用 δ 的有限列编号
组合两个坐标。序数行从同一超幂求值图逆向选取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_short_support_index_image_l
    {ω κO KO O RO B J δ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κO KO O RO) (oδ : M.IsOrdinal δ)
    (hωδ : M.MemberSubset ω δ) (hBO : M.mem B O) (hδO : M.mem δ O)
    (below : M.MemberSubset B δ) (indices : ∀ a, M.mem a J ↔ Ei_d ω B a) :
    ∃ index, M.mem index O ∧ Sc_index_d δ J index := by
  obtain_dep ⟨_, model⟩ := owner.code
  obtain_dep ⟨H, hHO, supports⟩ := (owner.sequences_l (ZF.modelsKP Z)).1 B hBO
  obtain_dep ⟨i, hiO, idFn, diagonal⟩ :=
    sc_identity_l Z owner.omega owner.transitive model owner.theory hBO
  have base : Sc_index_d δ B i := Sc_index_d.of_injection_l (ZF.modelsKP Z) oδ
    ⟨fn0_function_l (ZF.modelsKP Z) (idFn.mono_target_l below), fun x y z hx hy =>
      ((diagonal x z).mp hx).2.trans ((diagonal y z).mp hy).2.symm⟩
  obtain_dep ⟨index, hindexO, number⟩ :=
    (owner.sequences_l (ZF.modelsKP Z)).2 B H δ i hBO hHO hδO hiO supports hωδ base
  exact ⟨index, hindexO, number.mono_l fun a ha => by
    obtain_dep ⟨n, hn, fn, _⟩ := (indices a).mp ha
    exact (supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fn⟩⟩

private set_predicate Js_short_image_number_d / js_short_image_number_m
    (J G powerν P codes number w i) in M :=
  ⟪∃ a ∈ J, ∃ f ∈ G, ∃ U ∈ powerν, ∃ p ∈ P,
    kpair0_sat_l(w, a, f) ∧ rd_entry0_sat_l(f, U, codes) ∧
      kpair0_sat_l(p, a, U) ∧ rd_entry0_sat_l(p, i, number)⟫

private theoremₛ js_short_image_number_delta_l {k} (J G powerν P codes number w i : Term k) :
    (js_short_image_number_m J G powerν P codes number w i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))))

private theoremₛ js_cover_short_image_number_select_l
    {ω ν κO KO O RO B J G powerν A δ P codes number : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κO KO O RO)
    (hAO : M.mem A O) (hδO : M.mem δ O) (hJO : M.mem J O) (hGO : M.mem G O)
    (hpowerO : M.mem powerν O) (hPO : M.mem P O) (hcodesO : M.mem codes O) (hnumberO : M.mem number O)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P J powerν) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) number P δ)
    (codesFn : Fn0_d G powerν codes)
    (kernel : ∀ n D f g U, M.mem n ω → Ep_space_d ν n D → Fn0_d D powerν f → Fn0_d D powerν g →
      Rd_entry_d f U codes → Rd_entry_d g U codes → f = g)
    (nodes : ∀ w, M.mem w A ↔ ∃ a f n D, M.mem a J ∧ M.mem f G ∧ KPair_d M w a f ∧
      M.mem n ω ∧ Fn0_d n B a ∧ Ep_space_d ν n D ∧ Fn0_d D powerν f) :
    ∃ repIndex, M.mem repIndex O ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) repIndex A δ := by
  obtain_dep ⟨_, model⟩ := owner.code
  let ρ : Env M 6 := ⟨Fin.cases number (Fin.cases codes (Fin.cases P (Fin.cases powerν
    (Fin.cases G (fun _ => J))))), fun _ => J⟩
  let φ : BinarySchema 6 := { code := closedₛ (js_short_image_number_m (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat w i : φ.denote ρ w i ↔ Js_short_image_number_d J G powerν P codes number w i :=
    readₛ js_short_image_number_sat_l Z.1 ..
  obtain_dep ⟨repIndex, hrepO, fn, selected⟩ := sc_uniform_source_l Z owner.omega owner.transitive
    model owner.theory φ (by
      simp only [schema_read, φ]
      exact js_short_image_number_delta_l ..)
    ρ (Fin.cases hnumberO (Fin.cases hcodesO (Fin.cases hPO (Fin.cases hpowerO (Fin.cases hGO (fun _ => hJO))))))
    hAO hδO (fun w hw => by
      obtain_dep ⟨a, f, _, _, ha, hf, pair, _, _, _, _⟩ := (nodes w).mp hw
      obtain_dep ⟨U, hU, entry⟩ := codesFn.2.1 f hf
      obtain_dep ⟨p, pairP⟩ := (kp_pair_l (ZF.modelsKP Z)).total a U
      have hp := (product p).mpr ⟨a, ha, U, hU, pairP⟩
      obtain_dep ⟨i, hi, hpi⟩ := index.1.2.2 p hp
      exact ⟨i, hi, (sat w i).mpr ⟨a, ha, f, hf, U, hU, p, hp, pair, entry, pairP, hpi⟩⟩)
  refine ⟨repIndex, hrepO, fn0_function_l (ZF.modelsKP Z) fn, ?_⟩
  intro w w' i hwi hw'i
  obtain_dep ⟨a, _, f, _, U, _, p, _, pair, hfU, pairP, hpi⟩ := (sat w i).mp (selected w i hwi)
  obtain_dep ⟨b, _, g, _, V, _, p', _, pair', hgV, pairP', hp'i⟩ := (sat w' i).mp (selected w' i hw'i)
  have ep := index.2 p' p i hp'i hpi
  subst p'
  obtain ⟨eb, eV⟩ := kpair_injective_l M pairP' pairP
  subst b V
  obtain_dep ⟨a₀, f₀, n, D, _, _, pair₀, hn, ha, space, ff⟩ :=
    (nodes w).mp (fn.bound_l hwi).1
  obtain_dep ⟨a₁, f₁, n', D', _, _, pair₁, _, ha', space', fg⟩ :=
    (nodes w').mp (fn.bound_l hw'i).1
  obtain ⟨ea₀, ef₀⟩ := kpair_injective_l M pair₀ pair
  obtain ⟨ea₁, ef₁⟩ := kpair_injective_l M pair₁ pair'
  subst a₀ f₀ a₁ f₁
  have en := ha'.domain_eq_l Z.1 ha
  subst n'
  have eD := Z.1.eq_of_same_members D' D fun s => (space' s).trans (space s).symm
  subst D'
  have eg := kernel n D g f U hn space fg ff hgV hfU
  subst g
  exact kpair_unique_l M Z.1 pair pair'

/-- Number every actual bounded node using the original root's incidence codes
    and the owner's finite-sequence numbering at the actual image ordinal. -/
theoremₛ js_cover_short_representative_numbering_at_image_l
    {ω ν K X R κO KO O RO B J G powerν A δ α U powerIndex : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κO KO O RO)
    (oν : M.IsOrdinal ν) (oδ : M.IsOrdinal δ)
    (hωδ : M.MemberSubset ω δ) (below : M.MemberSubset B δ)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U) (limitRank : M.IsLimitOrdinal α)
    (hGU : M.mem G U) (hpowerU : M.mem powerν U) (power : Source_d X ν powerν)
    (hBO : M.mem B O) (hJO : M.mem J O) (hAO : M.mem A O) (hδO : M.mem δ O)
    (indices : ∀ a, M.mem a J ↔ Ei_d ω B a)
    (hpowerIndexO : M.mem powerIndex O) (powerNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) powerIndex powerν δ)
    (nodes : ∀ w, M.mem w A ↔ ∃ a f n D, M.mem a J ∧ M.mem f G ∧ KPair_d M w a f ∧
      M.mem n ω ∧ Fn0_d n B a ∧ Ep_space_d ν n D ∧ Fn0_d D powerν f) :
    ∃ repIndex, M.mem repIndex O ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) repIndex A δ := by
  have hGO := owner.transitive U hUO G hGU
  have hpowerO := owner.transitive U hUO powerν hpowerU
  obtain_dep ⟨codes, hcodesX, codesFn, kernel⟩ := js_cover_short_graph_codes_l Z root oν
    (root.transitive U hUX powerν hpowerU) power (root.transitive U hUX G hGU)
  have hcodesU := rank.relation_mem_l root.transitive hUX limitRank hGU hpowerU hcodesX codesFn.1
  have hcodesO := owner.transitive U hUO codes hcodesU
  obtain_dep ⟨supportIndex, hsupportO, supportNumber⟩ :=
    js_cover_short_support_index_image_l Z owner oδ hωδ hBO hδO below indices
  obtain_dep ⟨_, model⟩ := owner.code
  obtain_dep ⟨_, wide⟩ := owner.rebase_l hδO hωδ
    (sc_ordinal_small_l Z owner.omega owner.transitive model owner.theory hδO oδ)
  obtain_dep ⟨P, hPO, product⟩ := (owner.algebra_l (ZF.modelsKP Z)).product J powerν hJO hpowerO
  obtain_dep ⟨number, hnumberO, index⟩ := ep_product_index_l Z wide hJO hpowerO hPO product
    hsupportO hpowerIndexO supportNumber (Sc_index_d.of_injection_l (ZF.modelsKP Z) oδ powerNumber)
  exact js_cover_short_image_number_select_l Z owner hAO hδO hJO hGO hpowerO hPO hcodesO hnumberO
    product index codesFn kernel nodes

/-- Select a row for every image ordinal from the actual owner evaluation graph. -/
theoremₛ js_cover_short_image_ordinal_rows_l
    {ω κO KO O RO δ A V eval q e : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κO KO O RO) (hδO : M.mem δ O) (hAO : M.mem A O) (hevalO : M.mem eval O)
    (ordinals : M.MemberSubset δ V)
    (onto : ∀ y, M.mem y V → ∃ w, M.mem w A ∧ Rd_entry_d w y eval)
    (evaluated : ∀ w y, Rd_entry_d w y eval ↔ M.mem w A ∧
      ∃ a f, KPair_d M w a f ∧ Ep_value_d q e a f y) :
    ∃ rows, M.mem rows O ∧ Fn0_d δ A rows ∧
      ∀ x w, Rd_entry_d x w rows → ∃ a f, KPair_d M w a f ∧ Ep_value_d q e a f x := by
  obtain_dep ⟨_, model⟩ := owner.code
  let ρ : Env M 1 := ⟨fun _ => eval, fun _ => eval⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  have sat x w : φ.denote ρ x w ↔ Rd_entry_d w x eval := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨rows, hrowsO, fn, selected⟩ := sc_uniform_source_l Z owner.omega owner.transitive
    model owner.theory φ (by
      simp only [schema_read, φ]
      exact rd_entry0_delta_l ..) ρ (fun _ => hevalO) hδO hAO (fun x hx => by
        obtain_dep ⟨w, hw, entry⟩ := onto x (ordinals x hx)
        exact ⟨w, hw, (sat x w).mpr entry⟩)
  exact ⟨rows, hrowsO, fn, fun x w entry => ((evaluated w x).mp ((sat x w).mp (selected x w entry))).2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
