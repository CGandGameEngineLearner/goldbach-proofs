import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalSelection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderSegment
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.JensenNameSupport_PredicateNameLanguage
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction


/-! # 4.31 同一内部程序中的原标签规范择小守卫 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {A α γ X L c R x y : M.Domain}

include Z

/-!
The archived order modules provide all local order and segment lemmas used below.
This copy keeps the small definability bridge here so the release unit does not
depend on the unarchived aggregate `PredicateOrderDefinition` module.
-/

theoremₛ release_ja_order_read_l
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (yx : M.mem y X) :
    Rd_entry_d x y L ↔ ∃ T, M.mem T X ∧ ∃ D, M.mem D X ∧
      (∃ u, M.IsOrdinal u ∧ Ra_order_value_d A u T D) ∧ M.mem y T ∧ M.mem x T ∧ Rd_entry_d x y D := by
  let K := ZF.models_kpi_l Z
  constructor
  · intro xy
    obtain_dep ⟨u,T,tx,D,ou,lt,yt⟩ := ja_order_cover_l Z oa lx yx
    obtain_dep ⟨_,p,_,_,cert⟩ := (ja_order_seg_cert_l Z oa lx tx (fun _ _ => Iff.rfl)).mpr ⟨u,ou,lt⟩
    have dx := (cert.2.2.1.mem_l M (ja_value_trans_l K lx) p.property).2
    exact ⟨T,tx,D,dx,⟨u,ou,lt⟩,yt,((ra_order_inside_l K ou og lt ord tx).2 x y yt).mp xy⟩
  · rintro ⟨T,tx,D,_,⟨u,ou,lt⟩,yt,xy⟩
    exact ((ra_order_inside_l K ou og lt ord tx).2 x y yt).mpr xy

theoremₛ release_ra_idf_entry_l {b : Idf_base_m (kp_pair_l (ZF.modelsKP Z))} (tr : M.TransitiveSet b.X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c b.X A b.R) {d} (i j f : Fin d) :
    b.defines (fun v => Rd_entry_d (v i) (v j) (v f)) :=
  ra_idf_delta_l Z tr hs (rd_entry0_m (.bound i) (.bound j) (.bound f))
    (by simp -implicitDefEqProofs) (rd_entry0_delta_l ..)
    (fun ρ => rd_entry0_sat_l Z.1 ρ (.bound i) (.bound j) (.bound f))

theoremₛ release_ra_idf_order_l {b : Idf_base_m (kp_pair_l (ZF.modelsKP Z))} (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α b.X) (og : M.IsOrdinal γ)
    (ord : Ra_order_value_d A γ b.X L) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c b.X A b.R) :
    b.defines (fun v : Fin 2 → M.Domain => Rd_entry_d (v 0) (v 1) L) := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lx
  have seg : b.defines (fun v : Fin 2 → M.Domain =>
      ∃ u, M.IsOrdinal u ∧ Ra_order_value_d A u (v 0) (v 1)) :=
    ra_idf_template_l Z hs pr_order_seg_m pr_order_seg_closed_l
      (pr_order_seg_read_l Z oa lx hs (fun _ _ => Iff.rfl))
  have segment : b.defines (fun v : Fin 4 → M.Domain =>
      ∃ u, M.IsOrdinal u ∧ Ra_order_value_d A u (v 1) (v 0)) :=
    seg.rename_l (Fin.cases 1 (fun _ => 0))
  have inside := ra_idf_mem_l Z (b := b) tr hs (3 : Fin 4) 1
  have left := ra_idf_mem_l Z (b := b) tr hs (2 : Fin 4) 1
  have edge := release_ra_idf_entry_l Z (b := b) tr hs (2 : Fin 4) 3 0
  have body := segment.and_l Z (inside.and_l Z (left.and_l Z edge))
  exact ((body.ex_l Z).ex_l Z).congr_l fun _ h =>
    (release_ja_order_read_l Z oa lx og ord (h 1)).symm

private def gapProgramWitness
    (X R E n F r j f x : M.Domain) : Prop :=
  ∃ g, Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f j x g ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n r g

private theoremₛ gapProgramWitness_prefix_l
    {ω X R E n F r m G k j f x : M.Domain}
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (root : M.mem r n)
    (extension : Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k) :
    gapProgramWitness Z X R E n F r j f x ↔ gapProgramWitness Z X R E m G r j f x :=
  exists_congr fun h => and_congr Iff.rfl (extension.sat_l (kp_pair_l (ZF.modelsKP Z)) Z program root X R E h)

/-- 量化同一见证槽，同时在另一槽保留候选值。 -/
private theoremₛ js_gap_sfm_exists_with_order_test_l
    {ω X R E n F raw test j output : M.Domain} (hω : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (rawRoot : M.mem raw n) (testRoot : M.mem test n)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (jω : M.mem j ω) (different : output ≠ j) (Q : M.Domain → M.Domain → Prop)
    (readTest : ∀ h z x, M.mem h E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) j z h → M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x h →
      (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n test h ↔ Q z x)) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f x, M.mem f E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔
          ∃ z, M.mem z X ∧ gapProgramWitness Z X R E n F raw j f z ∧ Q z x) := by
  obtain_dep ⟨l, H, s, both, readBoth⟩ := sfm_and_l (kp_pair_l (ZF.modelsKP Z)) Z hω program rawRoot testRoot
  obtain_dep ⟨m, G, k, existsBuild, readSome⟩ := sfm_ex_l (kp_pair_l (ZF.modelsKP Z)) Z hω both.program jω both.root
  refine ⟨m, G, k, both.comp (kp_pair_l (ZF.modelsKP Z)) existsBuild, fun f x fE xRow => (readSome X R E f fE).trans ?_⟩
  have read {z h : M.Domain} (hz : M.mem z X) (update : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f j z h) :
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E H l s h ↔ Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n raw h ∧ Q z x := by
    have hE := (space h).mpr (update.function_l (kp_pair_l (ZF.modelsKP Z)) ((space f).mp fE) jω hz)
    exact (readBoth X R E h hE).trans (and_congr Iff.rfl
      (readTest h z x hE ((update.2 j z).mpr (Or.inl ⟨rfl, rfl⟩))
        ((update.2 output x).mpr (Or.inr ⟨different, xRow⟩))))
  constructor
  · rintro ⟨z, h, hz, update, truth⟩
    obtain ⟨witness, test⟩ := (read hz update).mp truth
    exact ⟨z, hz, ⟨h, update, witness⟩, test⟩
  · rintro ⟨z, hz, ⟨h, update, witness⟩, test⟩
    exact ⟨z, h, hz, update, (read hz update).mpr ⟨witness, test⟩⟩

/-- 编译有见证的分支。两个存在量词调用同一个原标签根。 -/
private theoremₛ js_gap_sfm_ordered_real_l
    {ω X R E L n F raw cmp j output : M.Domain} (hω : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (rawRoot : M.mem raw n) (cmpRoot : M.mem cmp n)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (jω : M.mem j ω) (outputω : M.mem output ω)
    (different : output ≠ j)
    (compare : ∀ h z x, M.mem h E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) j z h → M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x h →
      (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n cmp h ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L)) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f x, M.mem f E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔ gapProgramWitness Z X R E n F raw j f x ∧
          ¬ ∃ z, M.mem z X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L ∧ gapProgramWitness Z X R E n F raw j f z) := by
  obtain_dep ⟨n₁, G₁, equal, readEq⟩ := sfm_eq_l (kp_pair_l (ZF.modelsKP Z)) Z hω program jω outputω
  obtain_dep ⟨n₂, G₂, cand, candidate, readCandidate⟩ :=
    js_gap_sfm_exists_with_order_test_l Z hω equal.program (equal.span raw rawRoot) equal.root
      space jω different Eq (fun h z x hE zj ox => readEq X R E h z x space hE zj ox)
  have pref := equal.comp (kp_pair_l (ZF.modelsKP Z)) candidate
  obtain_dep ⟨n₃, G₃, prior, earlier, readEarlier⟩ :=
    js_gap_sfm_exists_with_order_test_l Z hω candidate.program (pref.span raw rawRoot)
      (pref.span cmp cmpRoot) space jω different (fun z x => M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L)
      (fun h z x hE zj ox => (pref.sat_l (kp_pair_l (ZF.modelsKP Z)) Z program cmpRoot X R E h).symm.trans
        (compare h z x hE zj ox))
  obtain_dep ⟨n₄, G₄, none, noEarlier, readNone⟩ :=
    sfm_neg_l (kp_pair_l (ZF.modelsKP Z)) Z hω earlier.program earlier.root
  have keepCandidate := earlier.comp (kp_pair_l (ZF.modelsKP Z)) noEarlier
  obtain_dep ⟨m, G, k, both, readBoth⟩ := sfm_and_l (kp_pair_l (ZF.modelsKP Z)) Z hω noEarlier.program
    (keepCandidate.span cand candidate.root) noEarlier.root
  refine ⟨m, G, k, (pref.comp (kp_pair_l (ZF.modelsKP Z)) keepCandidate).comp (kp_pair_l (ZF.modelsKP Z)) both, fun f x fE ox => ?_⟩
  have candidateRead : Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G₂ n₂ cand f ↔ gapProgramWitness Z X R E n F raw j f x := by
    refine (readCandidate f x fE ox).trans ⟨?_, ?_⟩
    · rintro ⟨z, _, hit, rfl⟩
      exact (gapProgramWitness_prefix_l Z program rawRoot equal).mpr hit
    · intro hit
      exact ⟨x, ((space f).mp fE).output_mem_of_pairMember ox,
        (gapProgramWitness_prefix_l Z program rawRoot equal).mp hit, rfl⟩
  have earlierRead : Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G₃ n₃ prior f ↔
      ∃ z, M.mem z X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L ∧ gapProgramWitness Z X R E n F raw j f z := by
    refine (readEarlier f x fE ox).trans ?_
    exact exists_congr fun z => and_congr_right (fun _ =>
      and_comm.trans (and_congr Iff.rfl (gapProgramWitness_prefix_l Z program rawRoot pref).symm))
  exact (readBoth X R E f fE).trans (and_congr
    ((keepCandidate.sat_l (kp_pair_l (ZF.modelsKP Z)) Z candidate.program candidate.root X R E f).symm.trans candidateRead)
    ((readNone X R E f fE).trans (not_congr earlierRead)))

/-- 无见证的分支只用原标签的存在闭包及基点等式。 -/
private theoremₛ js_gap_sfm_ordered_default_l
    {ω X R E n F raw j output pointSlot : M.Domain} (hω : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (rawRoot : M.mem raw n)
    (jω : M.mem j ω) (outputω : M.mem output ω) (pointω : M.mem pointSlot ω) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f x point, M.mem f E → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X →
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x f → M.PairMember (kp_pair_l (ZF.modelsKP Z)) pointSlot point f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔
          (¬ ∃ z, M.mem z X ∧ gapProgramWitness Z X R E n F raw j f z) ∧ x = point) := by
  obtain_dep ⟨n₁, G₁, existRoot, ex, readSome⟩ := sfm_ex_l (kp_pair_l (ZF.modelsKP Z)) Z hω program jω rawRoot
  obtain_dep ⟨n₂, G₂, none, neg, readNone⟩ := sfm_neg_l (kp_pair_l (ZF.modelsKP Z)) Z hω ex.program ex.root
  obtain_dep ⟨n₃, G₃, eq, readEq⟩ := sfm_eq_l (kp_pair_l (ZF.modelsKP Z)) Z hω neg.program outputω pointω
  obtain_dep ⟨m, G, k, both, readBoth⟩ := sfm_and_l (kp_pair_l (ZF.modelsKP Z)) Z hω eq.program
    (eq.span none neg.root) eq.root
  refine ⟨m, G, k, ((ex.comp (kp_pair_l (ZF.modelsKP Z)) neg).comp (kp_pair_l (ZF.modelsKP Z)) eq).comp (kp_pair_l (ZF.modelsKP Z)) both, fun f x point fE space ox pf => ?_⟩
  have someRead : Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G₁ n₁ existRoot f ↔
      ∃ z, M.mem z X ∧ gapProgramWitness Z X R E n F raw j f z := by
    exact (readSome X R E f fE).trans
      ⟨fun ⟨z, h, hz, upd, hit⟩ => ⟨z, hz, h, upd, hit⟩,
        fun ⟨z, hz, h, upd, hit⟩ => ⟨z, h, hz, upd, hit⟩⟩
  exact (readBoth X R E f fE).trans (and_congr
    ((eq.sat_l (kp_pair_l (ZF.modelsKP Z)) Z neg.program neg.root X R E f).symm.trans
      ((readNone X R E f fE).trans (not_congr someRead)))
    (readEq X R E f x point space fE ox pf))

/-- 守卫的每一支在同一程序、同一载体和同一赋值空间中读取。 -/
private theoremₛ js_gap_sfm_ordered_choice_l
    {ω X R E L n F raw cmp j output pointSlot : M.Domain} (hω : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (rawRoot : M.mem raw n) (cmpRoot : M.mem cmp n)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (jω : M.mem j ω) (outputω : M.mem output ω) (pointω : M.mem pointSlot ω)
    (different : output ≠ j)
    (compare : ∀ h z x, M.mem h E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) j z h → M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x h →
      (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n cmp h ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L)) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f x point, M.mem f E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x f → M.PairMember (kp_pair_l (ZF.modelsKP Z)) pointSlot point f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔
          (gapProgramWitness Z X R E n F raw j f x ∧
            ¬ ∃ z, M.mem z X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L ∧ gapProgramWitness Z X R E n F raw j f z) ∨
          ((¬ ∃ z, M.mem z X ∧ gapProgramWitness Z X R E n F raw j f z) ∧ x = point)) := by
  obtain_dep ⟨n₁, G₁, hit, actual, readActual⟩ :=
    js_gap_sfm_ordered_real_l Z hω program rawRoot cmpRoot space jω outputω different compare
  obtain_dep ⟨n₂, G₂, miss, fallback, readDefault⟩ :=
    js_gap_sfm_ordered_default_l Z hω actual.program (actual.span raw rawRoot) jω outputω pointω
  obtain_dep ⟨m, G, k, choice, readChoice⟩ := sfm_or_l (kp_pair_l (ZF.modelsKP Z)) Z hω fallback.program
    (fallback.span hit actual.root) fallback.root
  refine ⟨m, G, k, (actual.comp (kp_pair_l (ZF.modelsKP Z)) fallback).comp (kp_pair_l (ZF.modelsKP Z)) choice, fun f x point fE ox pf => ?_⟩
  have absent :
      (¬ ∃ z, M.mem z X ∧ gapProgramWitness Z X R E n₁ G₁ raw j f z) ↔
      ¬ ∃ z, M.mem z X ∧ gapProgramWitness Z X R E n F raw j f z :=
    not_congr (exists_congr fun z =>
      and_congr Iff.rfl (gapProgramWitness_prefix_l Z program rawRoot actual).symm)
  exact (readChoice X R E f fE).trans (or_congr
    ((fallback.sat_l (kp_pair_l (ZF.modelsKP Z)) Z actual.program actual.root X R E f).symm.trans (readActual f x fE ox))
    ((readDefault f x point fE space ox pf).trans (and_congr absent Iff.rfl)))

/-- Jensen 原比较来自有序微层。编译后原标签仍保有原行号和原根。 -/
theoremₛ js_gap_append_jensen_comparison_l
    {ω source X R E A α γ L n F r j output cap : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) source X A R)
    (levelOrdinal : M.IsOrdinal α) (level : Ja_value_d A α X)
    (orderOrdinal : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (root : M.mem r n)
    (capω : M.mem cap ω) (jCap : M.mem j cap) (outCap : M.mem output cap) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f z x, M.mem f E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) j z f → M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L) := by
  obtain_dep ⟨next, succ, nextω⟩ := hω.1.2 cap capω
  obtain_dep ⟨bound, succ', boundω⟩ := hω.1.2 next nextω
  have new : ∀ {a b : M.Domain}, M.mem a b → a ≠ b :=
    fun {a b} h eq => KP.mem_irrefl_d (ZF.modelsKP Z) b (eq ▸ h)
  let base : Idf_base_m (kp_pair_l (ZF.modelsKP Z)) :=
    ⟨ω, X, R, E, n, F, r, cap, next, hω, space, program, root, capω, nextω, new succ.predecessor_mem⟩
  let v : Fin 2 → M.Domain := Fin.cases j (fun _ => output)
  have slot {q : M.Domain} (hq : M.mem q cap) : M.mem q bound ∧ q ≠ cap ∧ q ≠ next := by
    have nextMem := (succ q).mpr (Or.inl hq)
    exact ⟨(succ' q).mpr (Or.inl nextMem), new hq, new nextMem⟩
  have slots : base.slots bound v :=
    ⟨boundω, (succ' cap).mpr (Or.inl succ.predecessor_mem), succ'.predecessor_mem,
      Fin.cases (slot jCap) (fun _ => slot outCap)⟩
  have test : base.defines (fun a : Fin 2 → M.Domain => Rd_entry_d (a 0) (a 1) L) :=
    release_ra_idf_order_l Z (b := base) levelOrdinal level orderOrdinal order model
  obtain_dep ⟨m, G, k, spec, read⟩ := test base.start_l slots
  refine ⟨m, G, k, spec, fun f z x fE zj ox => ?_⟩
  let values : Fin 2 → M.Domain := Fin.cases z (fun _ => x)
  have rows : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v i) (values i) f := Fin.cases zj (fun _ => ox)
  exact read f fE values rows

/-- 从同一原标签和规范序生产可提交给旧壳反射的择小根。 -/
theoremₛ js_gap_append_jensen_ordered_choice_l
    {ω source X R A α γ L E n F r j output pointSlot cap : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) source X A R)
    (levelOrdinal : M.IsOrdinal α) (level : Ja_value_d A α X)
    (orderOrdinal : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (root : M.mem r n)
    (capω : M.mem cap ω) (jCap : M.mem j cap) (outCap : M.mem output cap)
    (pointω : M.mem pointSlot ω) (different : output ≠ j) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ a', (kp_pair_l (ZF.modelsKP Z)).Codes a' F r → ∀ f x point, M.mem f E →
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x f → M.PairMember (kp_pair_l (ZF.modelsKP Z)) pointSlot point f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔ Js_gap_renamed_ordered_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source X point L a' j f x) := by
  obtain_dep ⟨l, H, t, comparison, compare⟩ := js_gap_append_jensen_comparison_l Z
    hω model levelOrdinal level orderOrdinal order space program root capω jCap outCap
  have jω := hω.transitive (ZF.modelsKP Z) cap capω j jCap
  have outputω := hω.transitive (ZF.modelsKP Z) cap capω output outCap
  obtain_dep ⟨m, G, k, chosen, read⟩ := js_gap_sfm_ordered_choice_l Z hω
    comparison.program (comparison.span r root) comparison.root space jω outputω pointω different compare
  refine ⟨m, G, k, comparison.comp (kp_pair_l (ZF.modelsKP Z)) chosen, fun a' pair f x point fE ox pf => ?_⟩
  have renamed : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' n F r := ⟨pair, program, root⟩
  have witness (y : M.Domain) :
      gapProgramWitness Z X R E l H r j f y ↔ Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j f y :=
    exists_congr fun g => and_congr Iff.rfl
      ((comparison.sat_l (kp_pair_l (ZF.modelsKP Z)) Z program root X R E g).symm.trans
        (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model.1 renamed space).symm)
  have prior :
      (¬ ∃ z, M.mem z X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L ∧ gapProgramWitness Z X R E l H r j f z) ↔
      ¬ ∃ z, M.mem z X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z x L ∧ Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j f z :=
    not_congr (exists_congr fun z => and_congr Iff.rfl (and_congr Iff.rfl (witness z)))
  have absent :
      (¬ ∃ z, M.mem z X ∧ gapProgramWitness Z X R E l H r j f z) ↔
      ¬ ∃ z, M.mem z X ∧ Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j f z :=
    not_congr (exists_congr fun z => and_congr Iff.rfl (witness z))
  exact (read f x point fE ox pf).trans
    (or_congr (and_congr (witness x) prior) (and_congr absent Iff.rfl))

/-- 根打包成实际内部公式码后可直接提交旧壳反射。 -/
theoremₛ js_gap_jensen_ordered_choice_code_l
    {ω source X R A α γ L a' n F r j output pointSlot cap : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) source X A R)
    (levelOrdinal : M.IsOrdinal α) (level : Ja_value_d A α X)
    (orderOrdinal : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (renamed : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' n F r)
    (capω : M.mem cap ω) (jCap : M.mem j cap) (outCap : M.mem output cap)
    (pointω : M.mem pointSlot ω) (different : output ≠ j) :
    ∃ code m G k, Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω code m G k ∧ Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f x point, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω X →
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) output x f → M.PairMember (kp_pair_l (ZF.modelsKP Z)) pointSlot point f →
        (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω source code f ↔ Js_gap_renamed_ordered_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source X point L a' j f x) := by
  obtainₛ E, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨m, G, k, built, read⟩ :=
    js_gap_append_jensen_ordered_choice_l Z hω model levelOrdinal level orderOrdinal order
      space renamed.2.1 renamed.2.2 capω jCap outCap pointω different
  obtain_dep ⟨code, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total G k
  have compiled : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω code m G k := ⟨pair, built.program, built.root⟩
  refine ⟨code, m, G, k, compiled, built, fun f x point fn ox pf => ?_⟩
  exact (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model.1 compiled space).trans
    (read a' renamed.1 f x point ((space f).mpr fn) ox pf)

/-- 在原 Jensen 谓词语言中给根值附加两条实际隶属界。 -/
theoremₛ js_gap_append_predicate_bounds_l
    {ω source X R A E n F r lo out hi cap : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) source X A R)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (root : M.mem r n)
    (capω : M.mem cap ω) (loCap : M.mem lo cap) (outCap : M.mem out cap) (hiCap : M.mem hi cap) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f lower y upper, M.mem f E → M.PairMember (kp_pair_l (ZF.modelsKP Z)) lo lower f →
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) out y f → M.PairMember (kp_pair_l (ZF.modelsKP Z)) hi upper f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔ Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n r f ∧ M.mem lower y ∧ M.mem y upper) := by
  let p : Formula 1 3 := .conj (pr_mem_m (.bound 0) (.bound 1)) (pr_mem_m (.bound 1) (.bound 2))
  have closed : p.FreeClosed := ⟨pr_mem_closed_l _ _ rfl rfl, pr_mem_closed_l _ _ rfl rfl⟩
  let vars : Fin 3 → M.Domain := Fin.cases lo (Fin.cases out (fun _ => hi))
  have varsCap : ∀ i, M.mem (vars i) cap := Fin.cases loCap (Fin.cases outCap (fun _ => hiCap))
  obtain_dep ⟨l, H, t, bounds, compile⟩ := sfm_template_l (kp_pair_l (ZF.modelsKP Z)) Z hω program p closed vars capω varsCap
  obtain_dep ⟨m, G, k, both, readBoth⟩ := sfm_and_l (kp_pair_l (ZF.modelsKP Z)) Z hω bounds.program (bounds.span r root) bounds.root
  refine ⟨m, G, k, bounds.comp (kp_pair_l (ZF.modelsKP Z)) both, fun f lower y upper fE loRow yRow hiRow => ?_⟩
  have fn := (space f).mp fE
  let LX := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  let lower₀ : LX.Domain := ⟨lower, fn.output_mem_of_pairMember loRow⟩
  let y₀ : LX.Domain := ⟨y, fn.output_mem_of_pairMember yRow⟩
  let upper₀ : LX.Domain := ⟨upper, fn.output_mem_of_pairMember hiRow⟩
  let ρ : Env LX 3 := ⟨Fin.cases lower₀ (Fin.cases y₀ (fun _ => upper₀)), fun _ => lower₀⟩
  have rows : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (vars i) (ρ.bound i).val f :=
    Fin.cases loRow (Fin.cases yRow (fun _ => hiRow))
  have hBounds : Formula.satisfies ρ p ↔ M.mem lower y ∧ M.mem y upper :=
    (Formula.satisfies_conj_iff ..).trans (and_congr
      (pr_mem_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) model ρ (.bound 0) (.bound 1))
      (pr_mem_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) model ρ (.bound 1) (.bound 2)))
  exact (readBoth X R E f fE).trans (and_congr (bounds.sat_l (kp_pair_l (ZF.modelsKP Z)) Z program root X R E f).symm
    ((compile X R model.1.2.1 E space f fE ρ rows).trans hBounds))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
