import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullFullCapture

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Reflection

variable (Z : M.Models ZF)

theoremₛ js_thick_hull_identity_enumeration_l
    {ω κ J X R c N T e γ : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c e X R N T) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c e)
    (γN : M.mem γ N) :
    ∃ f, M.mem f N ∧ Fn0_d γ γ f ∧
      ∀ x y, Rd_entry_d x y f ↔ M.mem x γ ∧ x = y := by
  obtain_dep ⟨f, fX, fn, identityRows⟩ :=
    sc_identity_l Z src.omega src.transitive model src.theory (sub.subset γ γN)
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) sub.target.2.1
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .conj (fn0_m (.bound 1) (.bound 1) .newest)
      (Formula.forallMem (.bound 1) (rd_entry0_m .newest .newest (.bound 1)))
    delta0 := deltaₛ .conj (fn0_delta_l ..)
      (.forallMem _ (rd_entry0_delta_l ..)) }
  let ρ : Env P 1 := ⟨fun _ => ⟨γ, γN⟩, fun _ => ⟨γ, γN⟩⟩
  have read (g : M.Domain) : φ.toUnarySchema.denote
      (image_env_l (N := M) Subtype.val ρ) g ↔
      Fn0_d γ γ g ∧ ∀ x, M.mem x γ → Rd_entry_d x x g := by
    apply (UnarySchema.read_open _ _ (image_env_l (N := M) Subtype.val ρ) g).trans
    simp only [schema_eval, Formula.satisfies_conj_iff, fn0_sat_l Z.1,
      Formula.satisfies_forallMem_iff, rd_entry0_sat_l Z.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push]
    rfl
  have truth : φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) f :=
    (read f).mpr ⟨fn, fun x hx => (identityRows x x).mpr ⟨hx, rfl⟩⟩
  let lift (v : P.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let η := image_env_l lift ρ
  have readLift (v : L.Domain) : φ.toUnarySchema.denote η v ↔
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) v.val := by
    apply (UnarySchema.denote_iff _ η v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive φ.delta0 (η.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed
        (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨g, hg⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega sub elem φ.toUnarySchema η ρ
    (fun _ => rfl) ⟨⟨f, fX⟩, (readLift _).mpr truth⟩
  have spec := (read g.val).mp ((readLift _).mp hg)
  refine ⟨g.val, g.property, spec.1, ?_⟩
  intro x y
  constructor
  · intro hxy
    have hx : M.mem x γ := (spec.1.bound_l hxy).1
    have yx : y = x := (fn0_function_l (ZF.modelsKP Z) spec.1).1.2 x y x hxy (spec.2 x hx)
    exact ⟨hx, yx.symm⟩
  · rintro ⟨hx, rfl⟩
    exact spec.2 x hx

end Reflection

section Collapsing

variable (V : M.Models ZFC)

theoremₛ js_thick_collapsing_index_cover_below_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U : M.Domain) (spec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A)
    (H ξ A : M.Domain) (ξH : M.mem ξ H) (ξγ : M.mem ξ γ) (AU : M.mem A U) :
    ∃ H' f, Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H' ∧ M.mem f H' ∧ Fn0_d γ X f ∧
      ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f := by
  have ΩX : M.MemberSubset Ω X := fun x hx => ((height x).mp hx).1
  have AX : M.MemberSubset A X := ((spec A).mp AU).1
  obtain_dep ⟨_, _, H', _, _, _, _, _, hull'⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph AX
  obtain_dep ⟨F, specF, filter, _, _⟩ :=
    js_thick_filter_exists_l V hω regularΩ regularτ ωΩ τΩ (fun _ h => h) ΩX top
  have equal := V.1.eq_of_same_members F U (fun B => (specF B).trans (spec B).symm)
  subst F
  have XU : M.mem X U := (spec X).mpr top
  obtain_dep ⟨B, BU, _, BA⟩ := filter.2.2.2 X A XU AU
  obtain_dep ⟨_, Λ, Λstrong, ΛB⟩ := (spec B).mp BU
  have ΛA : M.MemberSubset Λ A := fun x hx => BA x (ΛB x hx)
  have ΛX : M.MemberSubset Λ X := fun x hx => ΩX x (Λstrong.1.1 x hx)
  obtain_dep ⟨_, _, N, _, _, _, _, _, smallHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph ΛX
  have NH' : M.MemberSubset N H' :=
    smallHull.2.2.2 H' (fun x hx => hull'.1 x (ΛA x hx)) hull'.2.2.1
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ N := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact smallHull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨e, T', fine, fineElem⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes smallHull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reduct)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) smallHull.2.1 reduct)
  have γN : M.mem γ N := by
    let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) fine.source.2.1
    let P := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := T') fine.target.2.1
    obtain_dep ⟨q, qN⟩ := fine.target.2.1
    let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨γ, largest.2.1⟩⟩
    let η : Env P 0 := ⟨Fin.elim0, fun _ => ⟨q, qN⟩⟩
    let φ : UnarySchema 0 := {
      code := closedₛ .conj (KP.ord0_m .newest)
        (.conj (Formula.forallMem .newest
          (.forallE (.neg (sh_bijection_m .newest (.bound 1) (.bound 2)))))
          (.forallE (.imp (KP.ord0_m .newest)
            (.existsE (sc_index_m (.bound 2) (.bound 1) .newest))))) }
    have ord {n} (env : Env L n) (a : Term n) :
        Formula.satisfies env (KP.ord0_m a) ↔ M.IsOrdinal (a.eval env).val := by
      simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
        (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive (KP.ord0_delta_l a) env).trans
          (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..)
    have bij {n} (env : Env L n) (f a b : Term n) :
        Formula.satisfies env (sh_bijection_m f a b) ↔
          M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (f.eval env).val (a.eval env).val (b.eval env).val := by
      simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
        (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive (sh_bijection_delta_l f a b) env).trans
          (sh_bijection_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..)
    have index {n} (env : Env L n) (b a f : Term n) :
        Formula.satisfies env (sc_index_m b a f) ↔
          Sc_index_d (b.eval env).val (a.eval env).val (f.eval env).val := by
      simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
        (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive (sc_index_delta_l b a f) env).trans
          (sc_index_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..)
    have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
      smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model.1 model.2 a b
    have read (b : L.Domain) : φ.denote ρ b ↔
        Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X b.val := by
      apply (UnarySchema.read_open _ _ ρ b).trans
      simp only [Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
        Formula.satisfies_forall_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_imp_iff, Formula.satisfies_exists_iff, ord, bij, index,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, mem]
      change (M.IsOrdinal b.val ∧
        (∀ a : L.Domain, M.mem a.val b.val → ∀ f : L.Domain,
          ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f.val a.val b.val) ∧
        (∀ a : L.Domain, M.IsOrdinal a.val →
          ∃ f : L.Domain, Sc_index_d b.val a.val f.val)) ↔ _
      constructor
      · rintro ⟨ordinal, noBijection, bounds⟩
        refine ⟨ordinal, b.property, ?_, ?_⟩
        · intro a f ab fX
          exact noBijection ⟨a, src.transitive b.val b.property a ab⟩ ab ⟨f, fX⟩
        · intro a aX oa
          obtain_dep ⟨f, hf⟩ := bounds ⟨a, aX⟩ oa
          exact ⟨f.val, f.property, hf⟩
      · intro largest'
        refine ⟨largest'.1, fun a ab f =>
          largest'.2.2.1 a.val f.val ab f.property, ?_⟩
        intro a oa
        obtain_dep ⟨f, fX, hf⟩ := largest'.2.2.2 a.val a.property oa
        exact ⟨⟨f, fX⟩, hf⟩
    obtain_dep ⟨b, hb⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) src.omega fine fineElem φ ρ η
      (fun i => Fin.elim0 i) ⟨⟨γ, largest.2.1⟩, (read _).mpr largest⟩
    have other := (read ⟨b.val, fine.subset b.val b.property⟩).mp hb
    exact (largest.unique_l (ZFC.models_zf_l V) src other).symm ▸ b.property
  obtain_dep ⟨f, fN, fn, frows⟩ :=
    js_thick_hull_identity_enumeration_l (ZFC.models_zf_l V) src model fine fineElem γN
  have γX : M.MemberSubset γ X := src.transitive γ largest.2.1
  have fnX : Fn0_d γ X f := fn.mono_target_l γX
  exact ⟨H', f, hull', NH' f fN, fnX, ξ, ξH, ξγ, (frows ξ ξ).mpr ⟨ξγ, rfl⟩⟩

theoremₛ js_thick_collapsing_index_cover_below_mem_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ H : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q : M.Domain) (spec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (ξ A H' : M.Domain) (ξH : M.mem ξ H) (ξγ : M.mem ξ γ) (AU : M.mem A U)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H') :
    M.mem ξ H' := by
  obtain_dep ⟨H'', f, hull'', fH'', fn, μ, μH, μγ, hμξ⟩ :=
    js_thick_collapsing_index_cover_below_l V hω regularΩ regularτ ωΩ τΩ height top
      src largest model graph skolem labels rows U spec H ξ A ξH ξγ AU
  have γΩ : M.mem γ Ω := (height γ).mpr ⟨largest.2.1, largest.1⟩
  have μΩ : M.mem μ Ω := regularΩ.isCardinal.1.transitive γ γΩ μ μγ
  have μQ : M.mem μ Q := (trace μ μΩ).mp μH
  have μH' : M.mem μ H' := ((definition μ).mp μQ).2 A AU H' hull'
  have sameHull : H'' = H' := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 hull'' hull'
  have fH' : M.mem f H' := sameHull ▸ fH''
  have ξX : M.mem ξ X := src.transitive γ largest.2.1 ξ ξγ
  exact js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω src.transitive model skolem labels rows hull'
    fH' μH' ξX hμξ
    (fun y z hy hz => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fn).1.2 μ y z hy hz)

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
