import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalNumberingFromSoundProjection
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CoveringTerminalFixedCutNumberingTransport
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNameTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 末端规范编号的最小见证与求值搬运 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 保留生成壳对实际项关系的覆盖。项证书的构造使用原层内的闭壳和有限记录。 -/
private theoremₛ js_cover_sound_term_total_l
    {ω κ A S L p Q q T : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (κS : M.mem κ S)
    (pair : Ra_pairing_d (ZF.modelsKP Z) κ Q q) (tr : M.TransitiveSet S) (cl : Rd_closed_d S)
    (pS : M.mem p S) (seed : ∀ x, M.mem x T → M.mem x κ ∨ x = κ ∨ x = p)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A S L T S) (x : M.Domain) (hx : M.mem x S) :
    ∃ a, Ra_term_d (ZF.modelsKP Z) κ A L p Q q S a x := by
  obtainₛ U, read := ⟪y ∈ S | ∃ a, Ra_term_d(κ, A, L, p, Q, q, S, a, y)⟫
  have inside : M.MemberSubset U S := fun y hy => ((read y).mp hy).1
  have name y hy := ((read y).mp hy).2
  have nat := hw.subset_limitOrdinal (ZF.modelsKP Z) lim
  have low := tr κ κS
  have start {y} (hy : M.mem y S) (base : M.mem y κ ∨ y = κ ∨ y = p) : M.mem y U :=
    (read y).mpr ⟨hy, ra_term_leaf_l Z hw nat low cl pair tr κS pS base⟩
  have nU : M.MemberSubset ω U := fun n hn => start (low n (nat n hn)) (.inl (nat n hn))
  have rud : Rd_closed_d U := by
    intro r a b c ha hb hc y val
    obtain_dep ⟨t, tag⟩ := num_exists_l (ZF.modelsKP Z) (pc_tag_l r)
    have hy := cl r a b c (inside _ ha) (inside _ hb) (inside _ hc) y val
    exact (read y).mpr ⟨hy, ra_term_node_l Z hw nat low cl pair (nat t (num_mem_l Z.1 hw tag)) hy
      (name a ha) (name b hb) (name c hc) (.inr ⟨r, rd_menu_mem_l r, tag, val⟩)⟩
  apply name x
  apply hull.2.2 U (fun y hy => start (hull.1 y hy) (seed y hy)) _ x hx
  refine ⟨inside, ?_⟩
  intro a ha f n F r code i hi b hb s fn y hy val
  have fU := rd_sformula_mem_l Z hw rud nU code.1
  have sU := rd_finite_seq_mem_l Z hw rud ha hb fn
  obtain_dep ⟨t, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total a f
  have tU := rud .opair a f a ha fU ha t (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨o, zero⟩ := hw.1.1
  exact (read y).mpr ⟨hy, ra_term_node_l Z hw nat low cl pair (nat o zero.2) hy
    (name t tU) (name i (nU i hi)) (name s sU)
    (.inl ⟨zero.1, a, inside a ha, f, inside f fU, tag, (ra_sw_val0_iff_l (ZF.modelsKP Z)).mpr val⟩)⟩

/-- 细化原编号构造。平方及编号的择小序从原比较载体产生，使用同一个项公式
    与层内最小见证分离，返回的 `h` 同时具有原单射性质和逐行最小等价。 -/
theoremₛ js_cover_terminal_original_least_term_numbering_l
    {ω κ A S α c V ρ p r b B : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (κS : M.mem κ S)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (sound : Js_terminal_sound_projection_d Z ω κ A α S c V ρ p r)
    (ob : M.IsOrdinal b) (top : Ja_value_d A b B) (sB : M.mem S B) :
    ∃ D γ L Q q E h, Ra_cut_d A S D ∧ M.IsOrdinal γ ∧ Ra_order_value_d D γ S L ∧
      Ra_pairing_d (ZF.modelsKP Z) κ Q q ∧ M.mem Q S ∧ M.mem q S ∧ M.mem E S ∧
      M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) E κ ∧ M.mem h B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ ∧
      ∀ a x, Rd_entry_d x a h ↔ M.mem x S ∧ Rw_fiber_min_d (Ra_term_d (ZF.modelsKP Z) κ D L p Q q S) κ E a x := by
  obtain_dep ⟨D, γ, L, T, cut, og, order, seed, hull⟩ := sound.generated
  have ts := ja_value_trans_l (ZF.models_kpi_l Z) level
  have tb := ja_value_trans_l (ZF.models_kpi_l Z) top
  have closed := ja_value_closed_l (ZF.models_kpi_l Z) ob top
  have dB := closed.2 S sB D cut
  have lB := order.mem_l (ZF.models_kpi_l Z) closed.1 tb dB sB og
  have κB := tb S sB κ κS
  obtain_dep ⟨Q, q, qS, pairS, square, inj⟩ := ja_square_into_l Z hw oa level lim κS
  obtain_dep ⟨E, eS, wo⟩ := ja_bounded_order_l Z oa level κS
  have pair : Ra_pairing_d (ZF.modelsKP Z) κ Q q := ⟨square, inj⟩
  have base y (hy : M.mem y T) : M.mem y κ ∨ y = κ ∨ y = p :=
    ((seed y).mp hy).elim (fun hr => (sound.generated_bound y hr).imp_right Or.inl) (fun hp => .inr (.inr hp))
  have total := js_cover_sound_term_total_l Z hw lim κS pair ts (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
    sound.parameter_mem base hull
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ ra_term_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ ra_term_delta_l .. }
  let η : Env M 7 := ⟨fun i => [κ,D,L,p,Q,q,S].get i, fun _ => S⟩
  have sat a x : φ.toBinarySchema.denote η a x ↔ Ra_term_d (ZF.modelsKP Z) κ D L p Q q S a x :=
    readₛ ra_term_sat_l (ZF.modelsKP Z) ..
  have params : ∀ i, M.mem (η.bound i) B := Fin.cases κB (Fin.cases dB (Fin.cases lB
    (Fin.cases (tb S sB p sound.parameter_mem) (Fin.cases (tb S sB Q qS)
      (Fin.cases (tb S sB q pairS) (Fin.cases sB (fun i => i.elim0)))))))
  obtain_dep ⟨h, hB, fn, least⟩ := ja_bounded_choice_l Z ob top sB κB (tb S sB E eS) wo φ η params
    (fun x hx => (total x hx).imp (fun a hit => ⟨hit.1, (sat a x).mpr hit⟩))
  have read a x : Rd_entry_d x a h ↔ M.mem x S ∧ Rw_fiber_min_d (Ra_term_d (ZF.modelsKP Z) κ D L p Q q S) κ E a x :=
    (least x a).trans (and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (sat a x) (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => not_congr (sat j x)))
  have termOrder := (ra_order_coherence_l (ZF.models_kpi_l Z) og order).2.1
  have number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ := ⟨fn0_function_l (ZF.modelsKP Z) fn, fun x y a xa ya =>
    ((read a x).mp xa).2.2.1.unique_l Z pair termOrder ((read a y).mp ya).2.2.1⟩
  exact ⟨D, γ, L, Q, q, E, h, cut, og, order, pair, qS, pairS, eS, wo, hB, number, read⟩

/-- 源中的有界项表一旦读出原证书，就能交给第 121 轮搬运。新增的两个
    公式参数正是原层内的 κ 和择小序。 -/
theoremₛ js_cover_terminal_fixed_cut_numbering_of_bounded_witness_l
    {ω κ S H B C c d V R j h E Y z P W : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (κS : M.mem κ S) (eS : M.mem E S) (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ)
    (test : M.Domain → M.Domain → Prop)
    (least : ∀ a x, Rd_entry_d x a h ↔ M.mem x S ∧ Rw_fiber_min_d test κ E a x)
    (φ : Delta0BinarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) S)
    (read : ∀ a x, M.mem a κ → M.mem x S → (φ.toBinarySchema.denote ρ a x ↔ test a x))
    (tY : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (κY : M.mem κ Y) (hHY : M.mem H Y)
    (cover : ∀ A, M.mem A Y → M.MemberSubset A κ → M.mem A W) :
    ∃ A g, M.mem A Y ∧ M.mem A W ∧ M.MemberSubset A κ ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h ∧
      M.mem g Y ∧ Fn0_d A H g ∧
      ∀ a u, Rd_entry_d a u g ↔ ∃ x, Rd_entry_d x a h ∧ Rd_entry_d x u j := by
  have source a x (ha : M.mem a κ) (hx : M.mem x S) :
      (rw_fiber_min_s φ).toBinarySchema.denote ((ρ.push E).push κ) a x ↔ Rd_entry_d x a h :=
    (rw_fiber_min_sat_l (ZF.modelsKP Z) φ ρ κ E a x).trans
      ((and_congr_right fun _ => and_congr (read a x ha hx) (forall_congr' fun b =>
        imp_congr_right fun hb => imp_congr_right fun _ => not_congr (read b x hb hx))).trans
        ((and_iff_right hx).symm.trans (least a x).symm))
  exact js_cover_terminal_fixed_cut_numbering_transport_l Z hw ts th sx sy map fixed number
    (rw_fiber_min_s φ) ((ρ.push E).push κ) (Fin.cases κS (Fin.cases eS params)) source
    tY owner theory κY hHY cover

/-- 原值的唯一性排除目标层的第二个取值。此处比较的是未择小的项。 -/
private theoremₛ js_cover_terminal_witness_image_l
    {S H B C c d V R j : M.Domain} {n : Nat}
    (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (φ : Formula 1 (n+1)) (closed : φ.FreeClosed) (sigma : Pr_sigma1_d φ)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) n)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1) n)
    (images : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j)
    (single : ∀ x y, Formula.satisfies (ρ.push x) φ → Formula.satisfies (ρ.push y) φ → x = y)
    (u : {z // M.mem z H}) : Formula.satisfies (η.push u) φ ↔
      ∃ x : {z // M.mem z S}, Rd_entry_d x.val u.val j ∧ Formula.satisfies (ρ.push x) φ := by
  let slots : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun i => i.succ.succ)
  let value := φ.rename slots
  have cv : value.FreeClosed := (Definitional.Formula.freeClosed_rename ..).mpr closed
  have sv : Pr_sigma1_d value := sigma.bind_l (fun i => .bound (slots i))
  let eq : Formula 1 (n+2) := Formula.extensionalEq .newest (.bound 1)
  let unequal := pr_base_m (.neg eq)
  have ce : eq.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩
  have de : eq.IsDelta0 := .atom ..
  obtain ⟨bad, sb, cb, guard⟩ := pr_s1_guard_l (.pure (.neg de)) (pr_base_closed_l _ ce) sv cv
  have badRead {X A e P : M.Domain} (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e X A P) (tr : M.TransitiveSet X)
      (σ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := P) hs.1.2.1) n) (x y : {z // M.mem z X}) :
      Formula.satisfies ((σ.push x).push y) bad ↔ y ≠ x ∧ Formula.satisfies (σ.push y) φ := by
    let τ := (σ.push x).push y
    have eval : Formula.satisfies τ value ↔ Formula.satisfies (σ.push y) φ :=
      (Formula.satisfies_rename τ slots φ).trans
        (Formula.closed_env_l φ closed (funext (Fin.cases rfl (fun _ => rfl))))
    let ξ := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) τ
    have eqRead : Formula.satisfies ξ eq ↔ y.val = x.val :=
      Formula.satisfies_extensionalEq_iff_eq Z.1 ξ .newest (.bound 1)
    have deny : Formula.satisfies τ unequal ↔ y ≠ x :=
      (pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs tr τ (.neg eq) (.neg de)).trans
        ((Formula.satisfies_neg_iff ξ eq).trans
          (not_congr (eqRead.trans ⟨Subtype.ext, congrArg Subtype.val⟩)))
    exact (guard τ).trans (and_congr deny eval)
  have keep {x : {z // M.mem z S}} {y : {z // M.mem z H}} (xy : Rd_entry_d x.val y.val j) :=
    map.source φ closed sigma (ρ.push x) (η.push y) (Fin.cases xy images)
  refine ⟨?_, fun ⟨x, xu, hs⟩ => (keep (x := x) (y := u) xu).mp hs⟩
  intro hu
  obtain_dep ⟨x, hx⟩ := (Formula.satisfies_exists_iff ..).mp
    ((map.source (.existsE φ) closed (.existsE sigma) ρ η images).mpr
      ((Formula.satisfies_exists_iff ..).mpr ⟨u, hu⟩))
  obtain_dep ⟨v, hv, xv⟩ := map.inject.1.2.2 x.val x.property
  let y : {z // M.mem z H} := ⟨v, hv⟩
  have eq : u = y := by
    apply Classical.byContradiction
    intro ne
    have witness : Formula.satisfies (η.push y) (.existsE bad) :=
      (Formula.satisfies_exists_iff ..).mpr ⟨u, (badRead sy th η y u).mpr ⟨ne, hu⟩⟩
    obtain_dep ⟨w, hw⟩ := (Formula.satisfies_exists_iff ..).mp
      ((map.source (.existsE bad) cb (.existsE sb) (ρ.push x) (η.push y) (Fin.cases xv images)).mpr witness)
    have disagree := (badRead sx ts ρ x w).mp hw
    exact disagree.1 (single w x disagree.2 hx)
  have xy : Rd_entry_d x.val y.val j := xv
  exact ⟨x, eq.symm ▸ xy, hx⟩

/-- 在比较终点分离原编号的实际逆图。较低层输入只读未择小的求值，目标的
    最小性仍在原 κ 中判定，因此 `j(κ)` 可以移动。 -/
theoremₛ js_cover_terminal_numbering_transport_of_witness_l
    {ω κ S H B C c d V R j h E Y z P W : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (eS : M.mem E S) (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ)
    (test : M.Domain → M.Domain → Prop)
    (least : ∀ a x, Rd_entry_d x a h ↔ M.mem x S ∧ Rw_fiber_min_d test κ E a x)
    (single : ∀ a x y, M.mem a κ → M.mem x S → M.mem y S → test a x → test a y → x = y)
    (φ : Formula 1 (n+2)) (closed : φ.FreeClosed) (sigma : Pr_sigma1_d φ)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) n)
    (read : ∀ (a x : {u // M.mem u S}), M.mem a.val κ →
      (Formula.satisfies ((ρ.push a).push x) φ ↔ test a.val x.val))
    (tY : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (κY : M.mem κ Y) (hHY : M.mem H Y) (cY : M.mem C Y)
    (cover : ∀ A, M.mem A Y → M.MemberSubset A κ → M.mem A W) :
    ∃ A g, M.mem A Y ∧ M.mem A W ∧ M.MemberSubset A κ ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h ∧
      M.mem g Y ∧ Fn0_d A H g ∧
      ∀ a u, Rd_entry_d a u g ↔ ∃ x, Rd_entry_d x a h ∧ Rd_entry_d x u j := by
  obtain ⟨v, hv⟩ := sy.1.2.1
  have image (i : Fin n) : ∃ u, M.mem u H ∧ Rd_entry_d (ρ.bound i).val u j :=
    map.inject.1.2.2 (ρ.bound i).val (ρ.bound i).property
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1) n :=
    ⟨fun i => ⟨Classical.choose (image i), (Classical.choose_spec (image i)).1⟩, fun _ => ⟨v, hv⟩⟩
  have images (i : Fin n) : Rd_entry_d (ρ.bound i).val (η.bound i).val j := (Classical.choose_spec (image i)).2
  obtain_dep ⟨E', eH, ee⟩ := map.inject.1.2.2 E eS
  let ξ : Env M (n+2) := ⟨Fin.cases H (Fin.cases C (fun i => (η.bound i).val)), fun _ => H⟩
  let slots : Fin (n+2) → Term (n+2+2) :=
    Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound i.succ.succ.succ.succ))
  obtain ⟨q, cq, dq, eval⟩ := js_cover_sigma_bounded_l (ZF.modelsKP Z) sy th sigma closed
    (.bound 2) (.bound 3) slots rfl rfl (fun i => Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i)
  let raw : Delta0BinarySchema (n+2) := {
    code := Definitional.ClosedFormula.of_open q cq
    delta0 := dq.of_open_l cq }
  have rawImage {a u : M.Domain} (ha : M.mem a κ) (hu : M.mem u H) :
      raw.toBinarySchema.denote ξ a u ↔ ∃ x, Rd_entry_d x u j ∧ test a x := by
    let aa : {z // M.mem z S} := ⟨a, map.inject.1.input_mem_of_pairMember (fixed a ha)⟩
    let bb : {z // M.mem z H} := ⟨a, map.inject.1.output_mem_of_pairMember (fixed a ha)⟩
    let uu : {z // M.mem z H} := ⟨u, hu⟩
    have unique (x y : {z // M.mem z S}) (hx : Formula.satisfies ((ρ.push aa).push x) φ)
        (hy : Formula.satisfies ((ρ.push aa).push y) φ) : x = y :=
      Subtype.ext (single a x.val y.val ha x.property y.property ((read aa x ha).mp hx) ((read aa y ha).mp hy))
    have same : raw.toBinarySchema.denote ξ a u ↔ Formula.satisfies ((η.push bb).push uu) φ :=
      (BinarySchema.read_open q cq ξ a u).trans
        (eval ((ξ.push a).push u) rfl rfl ((η.push bb).push uu)
          (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
    exact same.trans ((js_cover_terminal_witness_image_l Z ts th sx sy map φ closed sigma
      (ρ.push aa) (η.push bb) (Fin.cases (fixed a ha) images) unique uu).trans
        ⟨fun ⟨x, xu, hx⟩ => ⟨x.val, xu, (read aa x ha).mp hx⟩,
          fun ⟨x, xu, hx⟩ => ⟨⟨x, map.inject.1.input_mem_of_pairMember xu⟩, xu, (read aa _ ha).mpr hx⟩⟩)
  have atImage {a x u : M.Domain} (ha : M.mem a κ) (xu : Rd_entry_d x u j) :
      raw.toBinarySchema.denote ξ a u ↔ test a x :=
    (rawImage ha (map.inject.1.output_mem_of_pairMember xu)).trans
      ⟨fun ⟨y, yu, hy⟩ => map.inject.2 y x u yu xu ▸ hy, fun hx => ⟨x, xu, hx⟩⟩
  have keepLeast {a x u : M.Domain} (ha : M.mem a κ) (xu : Rd_entry_d x u j) :
      Rw_fiber_min_d (raw.toBinarySchema.denote ξ) κ E' a u ↔ Rw_fiber_min_d test κ E a x := by
    exact and_congr_right fun _ => and_congr (atImage ha xu) (forall_congr' fun b =>
      imp_congr_right fun hb => imp_congr
        ((map.s0_l (kp_pair_l (ZF.modelsKP Z))).entry_l (ZF.modelsKP Z) sx sy ts th (fixed b hb) (fixed a ha) ee).symm (not_congr (atImage hb xu)))
  have params : ∀ i, M.mem (ξ.bound i) Y := Fin.cases hHY (Fin.cases cY
    (fun i => tY H hHY _ (η.bound i).property))
  obtain_dep ⟨g, gY, relation, rows⟩ := sc_relation_source_l Z hw tY owner theory
    (rw_fiber_min_s raw).toBinarySchema (rw_fiber_min_s raw).delta0 ((ξ.push E').push κ)
    (Fin.cases κY (Fin.cases (tY H hHY E' eH) params)) κY hHY
  have values a u : Rd_entry_d a u g ↔ M.mem a κ ∧ M.mem u H ∧
      Rw_fiber_min_d (raw.toBinarySchema.denote ξ) κ E' a u :=
    (rows a u).trans (and_congr_right fun _ => and_congr_right fun _ => rw_fiber_min_sat_l (ZF.modelsKP Z) raw ξ κ E' a u)
  have graph a u : Rd_entry_d a u g ↔ ∃ x, Rd_entry_d x a h ∧ Rd_entry_d x u j := by
    constructor
    · intro au
      obtain ⟨ha, hu, min⟩ := (values a u).mp au
      obtain_dep ⟨x, xu, _⟩ := (rawImage ha hu).mp min.2.1
      exact ⟨x, (least a x).mpr ⟨map.inject.1.input_mem_of_pairMember xu, (keepLeast ha xu).mp min⟩, xu⟩
    · rintro ⟨x, xa, xu⟩
      have ha := number.1.output_mem_of_pairMember xa
      exact (values a u).mpr ⟨ha, map.inject.1.output_mem_of_pairMember xu,
        (keepLeast ha xu).mpr ((least a x).mp xa).2⟩
  let dom : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)) }
  let τ : Env M 2 := ⟨Fin.cases H (fun _ => g), fun _ => κ⟩
  have domRead a : dom.denote τ a ↔ ∃ u, M.mem u H ∧ Rd_entry_d a u g := by
    simp only [dom, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨A, aY, desc⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw tY owner theory dom
    (by simp only [dom, schema_read]; exact .existsMem _ (rd_entry0_delta_l ..))
    τ (Fin.cases hHY (fun _ => gY)) κY
  have domain a : M.mem a A ↔ M.mem a κ ∧ ∃ u, M.mem u H ∧ Rd_entry_d a u g :=
    (desc a).trans (and_congr_right fun _ => domRead a)
  have bound : M.MemberSubset A κ := fun a ha => ((domain a).mp ha).1
  have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h := by
    intro a
    constructor
    · intro ha
      obtain_dep ⟨_, u, _, au⟩ := (domain a).mp ha
      obtain_dep ⟨x, xa, _⟩ := (graph a u).mp au
      exact ⟨x, xa⟩
    · rintro ⟨x, xa⟩
      obtain_dep ⟨u, hu, xu⟩ := map.inject.1.2.2 x (number.1.input_mem_of_pairMember xa)
      exact (domain a).mpr ⟨number.1.output_mem_of_pairMember xa, u, hu, (graph a u).mpr ⟨x, xa, xu⟩⟩
  refine ⟨A, g, aY, cover A aY bound, bound, range, gY, ⟨?_, ?_, ?_⟩, graph⟩
  · intro p hp
    obtain_dep ⟨a, u, pair⟩ := relation p hp
    have au : Rd_entry_d a u g := ⟨p, pair, hp⟩
    obtain ⟨ha, hu, _⟩ := (values a u).mp au
    exact ⟨a, (domain a).mpr ⟨ha, u, hu, au⟩, u, hu, pair⟩
  · intro a ha
    exact ((domain a).mp ha).2
  · intro a _ u _ v _ au av
    obtain_dep ⟨x, xa, xu⟩ := (graph a u).mp au
    obtain_dep ⟨y, ya, yv⟩ := (graph a v).mp av
    have eq : y = x := number.2 y x a ya xa
    exact map.inject.1.1.2 x u v xu (eq ▸ yv)

/-- 把同一个 `h` 的逆图及实际目标求值交给第 121 轮所用的末端对角消费者。 -/
theoremₛ js_cover_terminal_finite_of_original_term_witness_l
    {ω κ K W RW S H B C c d V R j h E Y z P T q D γ L U v p : M.Domain} {n : Nat}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W RW)
    (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (og : M.IsOrdinal γ) (termOrder : Ra_order_value_d D γ S L) (pair : Ra_pairing_d (ZF.modelsKP Z) κ U v)
    (eS : M.mem E S) (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ)
    (least : ∀ a x, Rd_entry_d x a h ↔ M.mem x S ∧
      Rw_fiber_min_d (Ra_term_d (ZF.modelsKP Z) κ D L p U v S) κ E a x)
    (φ : Formula 1 (n+2)) (closed : φ.FreeClosed) (sigma : Pr_sigma1_d φ)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) n)
    (read : ∀ (a x : {u // M.mem u S}), M.mem a.val κ →
      (Formula.satisfies ((ρ.push a).push x) φ ↔ Ra_term_d (ZF.modelsKP Z) κ D L p U v S a.val x.val))
    (tY : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (κY : M.mem κ Y) (hHY : M.mem H Y) (cY : M.mem C Y)
    (qW : M.mem q W) (qY : M.mem q Y) (square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ)
    (pairNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ)
    (cover : ∀ A, M.mem A Y → M.MemberSubset A κ → M.mem A W) :
    ∃ A f, M.mem A W ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h ∧ M.mem S W ∧ M.mem f W ∧
      (∀ a x, Rd_entry_d a x f ↔ Rd_entry_d x a h) ∧
      ∃ D₀, M.mem D₀ W ∧ M.MemberSubset D₀ κ ∧ ¬ M.mem D₀ S := by
  have wellorder := (ra_order_coherence_l (ZF.models_kpi_l Z) og termOrder).2.1
  obtain_dep ⟨A, g, aY, aW, names, range, gY, target, rows⟩ :=
    js_cover_terminal_numbering_transport_of_witness_l Z root.omega ts th sx sy map fixed eS number
      (Ra_term_d (ZF.modelsKP Z) κ D L p U v S) least
      (fun _ _ _ _ _ _ left right => left.unique_l Z pair wellorder right)
      φ closed sigma ρ read tY owner theory κY hHY cY cover
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S A := by
    refine ⟨⟨⟨number.1.1, number.1.2.1, ?_⟩, number.2⟩, ?_⟩
    · intro x hx
      obtain_dep ⟨a, _, xa⟩ := number.1.2.2 x hx
      exact ⟨a, (range a).mpr ⟨x, xa⟩, xa⟩
    · intro a ha
      obtain_dep ⟨x, xa⟩ := (range a).mp ha
      exact ⟨x, number.1.input_mem_of_pairMember xa, xa⟩
  obtainₛ f, inverse, graph := ⟪invₛ(h)⟫ via bij
  let ne : Nonempty {x // M.mem x Y} := ⟨⟨H, hHY⟩⟩
  let N := rt_model_l Y ne
  let value : Formula 1 3 := rd_entry0_m (.bound 1) .newest (.bound 2)
  have valueClosed : value.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  have valueDelta : value.IsDelta0 := rd_entry0_delta_l ..
  let evaluation : BinarySchema 1 := { code := closedₛ[valueClosed] value }
  let σ : Env N 1 := ⟨fun _ => ⟨g, gY⟩, fun _ => ⟨g, gY⟩⟩
  have sat (a u : N.Domain) : evaluation.denote σ a u ↔ Rd_entry_d a.val u.val g := by
    let ξ := (σ.push a).push u
    exact (BinarySchema.read_open value valueClosed σ a u).trans
      ((rt_model_delta_l tY ne valueDelta ξ).trans
        (rd_entry0_sat_l Z.1 (image_env_l Subtype.val ξ) (.bound 1) .newest (.bound 2)))
  have keep x y u v (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) : M.mem x y ↔ M.mem u v :=
    (map.s0_l (kp_pair_l (ZF.modelsKP Z))).mem_l (ZF.modelsKP Z) sx sy xu yv
  have gFunction := fn0_function_l (ZF.modelsKP Z) target
  obtain ⟨sW, fW, diagonal⟩ := js_cover_terminal_finite_l Z root tY owner theory κY (tY H hHY)
    aY names ts (fn0_of_function_l (ZF.modelsKP Z) inverse.1.1) inverse.2 (fn0_of_function_l (ZF.modelsKP Z) map.inject.1)
    fixed keep qW qY square pairNumber cover evaluation σ
    (fun a u x _ ax xu => (sat a u).mpr ((rows a.val u.val).mpr ⟨x, (graph a.val x).mp ax, xu⟩))
    (fun a u v au av => Subtype.ext (gFunction.1.2 a.val u.val v.val ((sat a u).mp au) ((sat a v).mp av)))
  exact ⟨A, f, aW, range, sW, fW, graph, diagonal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
