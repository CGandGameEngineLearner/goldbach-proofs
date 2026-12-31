import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # 坍缩 weasel 的厚壳序数迹

Jensen–Steel 引理 4.31。细化原强厚种子后，在同一壳中取较高的种子序数。
把它的实际内部编号图反射到细壳。原壳读出待比较序数的编号，最大基数以下
的迹等式把编号送入细壳，最后用同一图的单射性读回原序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_thick_elementary_l
    {ω X T K c R p C S T₀ D₀ K₀ H : M.Domain}
    (hω : M.IsOmega ω) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K)
    (inside : M.MemberSubset H X) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T K H) :
    ∃ d V, Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H V ∧ Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d := by
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ H := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact closed x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  exact selem_of_skolem_l (kp_pair_l (ZF.modelsKP Z)) Z hω model.1 skolem.codes inside
    (skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z hω model.1 reduct) (skolem.closed_l (kp_pair_l (ZF.modelsKP Z)) inside reduct)

/-- 原最大基数的无参数定义沿原隶属初等子结构反射。 -/
private theoremₛ js_thick_largest_cardinal_mem_l
    {ω κ J X R c H S d γ : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H S) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d) :
    M.mem γ H := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1
  obtain_dep ⟨p, pH⟩ := sub.target.2.1
  let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨γ, largest.2.1⟩⟩
  let η : Env N 0 := ⟨Fin.elim0, fun _ => ⟨p, pH⟩⟩
  let φ : UnarySchema 0 := {
    code := closedₛ .conj (KP.ord0_m .newest)
      (.conj (Formula.forallMem .newest (.forallE (.neg (sh_bijection_m .newest (.bound 1) (.bound 2)))))
        (.forallE (.imp (KP.ord0_m .newest)
          (.existsE (sc_index_m (.bound 2) (.bound 1) .newest))))) }
  have ord {n} (env : Env L n) (a : Term n) :
      Formula.satisfies env (KP.ord0_m a) ↔ M.IsOrdinal (a.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive (KP.ord0_delta_l a) env).trans (KP.ord0_sat_l (ZF.modelsKP Z) ..)
  have bij {n} (env : Env L n) (f a b : Term n) :
      Formula.satisfies env (sh_bijection_m f a b) ↔
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) (f.eval env).val (a.eval env).val (b.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive (sh_bijection_delta_l f a b) env).trans
        (sh_bijection_sat_l (ZF.modelsKP Z) ..)
  have index {n} (env : Env L n) (b a f : Term n) :
      Formula.satisfies env (sc_index_m b a f) ↔ Sc_index_d (b.eval env).val (a.eval env).val (f.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive (sc_index_delta_l b a f) env).trans
        (sc_index_sat_l (ZF.modelsKP Z) ..)
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
    smem_member_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 a b
  have read (b : L.Domain) : φ.denote ρ b ↔ Js_phalanx_largest_cardinal_d Z X b.val := by
    apply (UnarySchema.read_open _ _ ρ b).trans
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff, ord, bij, index,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, mem]
    change (M.IsOrdinal b.val ∧
      (∀ a : L.Domain, M.mem a.val b.val → ∀ f : L.Domain,
        ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val a.val b.val) ∧
      (∀ a : L.Domain, M.IsOrdinal a.val → ∃ f : L.Domain, Sc_index_d b.val a.val f.val)) ↔ _
    constructor
    · rintro ⟨ordinal, noBijection, bounds⟩
      refine ⟨ordinal, b.property, ?_, ?_⟩
      · intro a f ab fX
        exact noBijection ⟨a, src.transitive b.val b.property a ab⟩ ab ⟨f, fX⟩
      · intro a aX oa
        obtain_dep ⟨f, hf⟩ := bounds ⟨a, aX⟩ oa
        exact ⟨f.val, f.property, hf⟩
    · intro largest'
      refine ⟨largest'.1, fun a ab f => largest'.2.2.1 a.val f.val ab f.property, ?_⟩
      intro a oa
      obtain_dep ⟨f, fX, hf⟩ := largest'.2.2.2 a.val a.property oa
      exact ⟨⟨f, fX⟩, hf⟩
  obtain_dep ⟨b, hb⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega sub elem φ ρ η (fun i => Fin.elim0 i)
    ⟨⟨γ, largest.2.1⟩, (read _).mpr largest⟩
  have other := (read ⟨b.val, sub.subset b.val b.property⟩).mp hb
  exact (largest.unique_l Z src other).symm ▸ b.property

/-- 用全初等性把有界原公式的见证送回实际壳，返回大模型所见的原真值。 -/
private theoremₛ js_thick_delta_witness_l
    {ω X R c H S d : M.Domain} (hω : M.IsOmega ω)
    (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H S) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d) {n : Nat}
    (φ : Delta0UnarySchema n) (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1) n)
    {x : M.Domain} (xX : M.mem x X)
    (truth : φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) x) :
    ∃ y, M.mem y H ∧ φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) y := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let η := image_env_l lift ρ
  have read (v : L.Domain) : φ.toUnarySchema.denote η v ↔
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) v.val := by
    apply (UnarySchema.denote_iff _ η v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model tr φ.delta0 (η.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨v, hv⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z hω sub elem φ.toUnarySchema η ρ (fun _ => rfl)
    ⟨⟨x, xX⟩, (read _).mpr truth⟩
  exact ⟨v.val, v.property, (read _).mp hv⟩

/-- 对同一原编号图，先在原壳取编号，再在细壳用该编号读回原集合。 -/
private theoremₛ js_thick_index_readback_l
    {ω X R c H S d N T e γ a f x : M.Domain} (hω : M.IsOmega ω)
    (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (coarse : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H S) (coarseElem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (fine : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c e X R N T) (fineElem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c e)
    (NH : M.MemberSubset N H) (γN : M.mem γ N) (aN : M.mem a N) (fN : M.mem f N)
    (xH : M.mem x H) (xa : M.mem x a) (index : Sc_index_d γ a f)
    (trace : ∀ i, M.mem i γ → M.mem i H → M.mem i N) :
    M.mem x N := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) coarse.target.2.1
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) fine.target.2.1
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 1)) (rd_entry0_m (.bound 2) .newest (.bound 3))
    delta0 := deltaₛ .conj (.mem _ _) (rd_entry0_delta_l ..) }
  let ρ : Env L 3 := ⟨Fin.cases ⟨γ, NH γ γN⟩
    (Fin.cases ⟨x, xH⟩ (fun _ => ⟨f, NH f fN⟩)), fun _ => ⟨x, xH⟩⟩
  have read i : φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) i ↔
      M.mem i γ ∧ Rd_entry_d x i f := by
    apply (UnarySchema.read_open _ _ _ i).trans
    exact (Formula.satisfies_conj_iff ..).trans
      (and_congr (Formula.satisfies_mem_iff ..) (rd_entry0_sat_l Z.1 ..))
  obtain_dep ⟨j, jγ, xj⟩ := index.total x xa
  have jX := tr γ (fine.subset γ γN) j jγ
  obtain_dep ⟨i, iH, hi⟩ := js_thick_delta_witness_l Z hω tr model coarse coarseElem φ ρ jX
    ((read j).mpr ⟨jγ, xj⟩)
  obtain_dep ⟨iγ, xi⟩ := (read i).mp hi
  have iN := trace i iγ iH
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 1)) (rd_entry0_m .newest (.bound 2) (.bound 3))
    delta0 := deltaₛ .conj (.mem _ _) (rd_entry0_delta_l ..) }
  let η : Env P 3 := ⟨Fin.cases ⟨a, aN⟩ (Fin.cases ⟨i, iN⟩ (fun _ => ⟨f, fN⟩)), fun _ => ⟨a, aN⟩⟩
  have readInverse y : ψ.toUnarySchema.denote (image_env_l (N := M) Subtype.val η) y ↔
      M.mem y a ∧ Rd_entry_d y i f := by
    apply (UnarySchema.read_open _ _ _ y).trans
    exact (Formula.satisfies_conj_iff ..).trans
      (and_congr (Formula.satisfies_mem_iff ..) (rd_entry0_sat_l Z.1 ..))
  obtain_dep ⟨y, yN, hy⟩ := js_thick_delta_witness_l Z hω tr model fine fineElem ψ η (coarse.subset x xH)
    ((readInverse x).mpr ⟨xa, xi⟩)
  obtain_dep ⟨ya, yi⟩ := (readInverse y).mp hy
  exact (index.injective y ya x xa i iγ yi xi) ▸ yN

/-- 在细壳中反射高于待比较点的原种子序数的内部编号。 -/
private theoremₛ js_thick_reflect_index_l
    {ω X R c N T e γ a : M.Domain} (hω : M.IsOmega ω)
    (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (fine : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c e X R N T) (fineElem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c e)
    (γN : M.mem γ N) (aN : M.mem a N)
    (given : ∃ f, M.mem f X ∧ Sc_index_d γ a f) :
    ∃ f, M.mem f N ∧ Sc_index_d γ a f := by
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) fine.target.2.1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ sc_index_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ sc_index_delta_l .. }
  let ρ : Env P 2 := ⟨Fin.cases ⟨γ, γN⟩ (fun _ => ⟨a, aN⟩), fun _ => ⟨a, aN⟩⟩
  have read f : φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) f ↔
      Sc_index_d γ a f := by
    apply (UnarySchema.read_open _ _ _ f).trans
    exact sc_index_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨f, fX, idx⟩ := given
  obtain_dep ⟨g, gN, hg⟩ := js_thick_delta_witness_l Z hω tr model fine fineElem φ ρ fX ((read f).mpr idx)
  exact ⟨g, gN, (read g).mp hg⟩

section Collapsing

variable (V : M.Models ZFC)

/-- 坍缩 weasel 的同一个强厚细化给出 Def^W 在整个原高度上的序数迹。
    原最大基数与所有编号均由实际 W 读取。 -/
theoremₛ js_thick_collapsing_trace_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q Γ H, (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧
      ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q) := by
  have ΩX : M.MemberSubset Ω X := fun x hx => ((height x).mp hx).1
  have γΩ := (height γ).mpr ⟨largest.2.1, largest.1⟩
  obtain_dep ⟨U, Q, Γ, H, spec, definition, _, strong, Γbase, hull, trace⟩ :=
    js_thick_hull_trace_l V hω regularΩ regularτ ωΩ τΩ (fun _ h => h) ΩX top baseThick γΩ
      (src.transitive γ largest.2.1) graph
  obtain_dep ⟨F, specF, filter, _, _⟩ :=
    js_thick_filter_exists_l V hω regularΩ regularτ ωΩ τΩ (fun _ h => h) ΩX top
  have equal := V.1.eq_of_same_members F U (fun A => (specF A).trans (spec A).symm)
  subst F
  have ΓU : M.mem Γ U := (spec Γ).mpr ⟨fun x hx => ΩX x (strong.1.1 x hx), Γ, strong, fun _ h => h⟩
  obtain_dep ⟨d, S', coarse, coarseElem⟩ :=
    js_thick_elementary_l (ZFC.models_zf_l V) hω model skolem labels rows hull.2.1 hull.2.2.1
  refine ⟨U, Q, Γ, H, spec, definition, strong, Γbase, hull, ?_⟩
  intro x xΩ
  refine ⟨?_, fun xQ => ((definition x).mp xQ).2 Γ ΓU H hull⟩
  intro xH
  refine (definition x).mpr ⟨ΩX x xΩ, ?_⟩
  intro A AU H' hull'
  obtain_dep ⟨B, BU, BΓ, BA⟩ := filter.2.2.2 Γ A ΓU AU
  obtain_dep ⟨_, Λ, Λstrong, ΛB⟩ := (spec B).mp BU
  have ΛX : M.MemberSubset Λ X := fun y hy => ΩX y (Λstrong.1.1 y hy)
  have ΛU : M.mem Λ U := (spec Λ).mpr ⟨ΛX, Λ, Λstrong, fun _ h => h⟩
  obtain_dep ⟨_, _, N, _, _, _, _, _, smallHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph ΛX
  have NH : M.MemberSubset N H :=
    smallHull.2.2.2 H (fun y hy => hull.1 y (BΓ y (ΛB y hy))) hull.2.2.1
  have NH' : M.MemberSubset N H' :=
    smallHull.2.2.2 H' (fun y hy => hull'.1 y (BA y (ΛB y hy))) hull'.2.2.1
  obtain_dep ⟨e, T', fine, fineElem⟩ :=
    js_thick_elementary_l (ZFC.models_zf_l V) hω model skolem labels rows smallHull.2.1 smallHull.2.2.1
  have γN := js_thick_largest_cardinal_mem_l (ZFC.models_zf_l V) src model largest fine fineElem
  obtain_dep ⟨a, aΛ, xa⟩ := Λstrong.1.2.1 x xΩ
  have aN := smallHull.1 a aΛ
  obtain_dep ⟨f, fN, idx⟩ := js_thick_reflect_index_l (ZFC.models_zf_l V) hω src.transitive model fine fineElem γN aN
    (largest.2.2.2 a (ΛX a aΛ) (regularΩ.isCardinal.1.mem (Λstrong.1.1 a aΛ)))
  have xN := js_thick_index_readback_l (ZFC.models_zf_l V) hω src.transitive model coarse coarseElem fine fineElem
    NH γN aN fN xH xa idx (fun i iγ iH => ((definition i).mp ((trace i iγ).mp iH)).2 Λ ΛU N smallHull)
  exact NH' x xN

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
