import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullFullCapture

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Collapsing

variable (V : M.Models ZFC)

private theoremₛ js_thick_bounded_largest_cardinal_mem_hull_l
    {ω X T K A H c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H) :
    M.mem γ H := by
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ H := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨d, SH, subH, elemH⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes hull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reduct)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1 reduct)
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) subH.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := SH) subH.target.2.1
  obtain_dep ⟨q, qH⟩ := subH.target.2.1
  let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨γ, largest.2.1⟩⟩
  let η : Env N 0 := ⟨Fin.elim0, fun _ => ⟨q, qH⟩⟩
  let φ : UnarySchema 0 := {
    code := closedₛ .conj (KP.ord0_m .newest)
      (.conj (Formula.forallMem .newest (.forallE (.neg (sh_bijection_m .newest (.bound 1) (.bound 2)))))
        (.forallE (.imp (KP.ord0_m .newest)
          (.existsE (sc_index_m (.bound 2) (.bound 1) .newest))))) }
  have ord {n} (env : Env L n) (a : Term n) :
      Formula.satisfies env (KP.ord0_m a) ↔ M.IsOrdinal (a.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive (KP.ord0_delta_l a) env).trans (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..)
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
  have read (b : L.Domain) : φ.denote ρ b ↔ Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X b.val := by
    apply (UnarySchema.read_open _ _ ρ b).trans
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_neg_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_exists_iff, ord, bij, index, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push, mem]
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
  obtain_dep ⟨b, hb⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) src.omega subH elemH φ ρ η
    (fun i => Fin.elim0 i) ⟨⟨γ, largest.2.1⟩, (read _).mpr largest⟩
  have other := (read ⟨b.val, subH.subset b.val b.property⟩).mp hb
  exact (largest.unique_l (ZFC.models_zf_l V) src other).symm ▸ b.property

private theoremₛ js_thick_bounded_delta_witness_l
    {ω X c R H R' d κ J : M.Domain}
    (hω : M.IsOmega ω)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c d X R H R') (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d)
    {n : Nat} (φ : Delta0UnarySchema n)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R') sub.target.2.1) n)
    {x : M.Domain} (xX : M.mem x X)
    (truth : φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) x) :
    ∃ y, M.mem y H ∧
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) y := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R') sub.target.2.1
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let η := image_env_l lift ρ
  have read (v : L.Domain) : φ.toUnarySchema.denote η v ↔
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) v.val := by
    apply (UnarySchema.denote_iff _ η v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive φ.delta0 (η.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed
        (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨v, hv⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elem φ.toUnarySchema η ρ
    (fun _ => rfl) ⟨⟨x, xX⟩, (read _).mpr truth⟩
  exact ⟨v.val, v.property, (read _).mp hv⟩

private theoremₛ js_thick_bounded_enumerator_mem_l
    {ω X c R H R' d κ J B γ f : M.Domain}
    (hω : M.IsOmega ω)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c d X R H R') (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d)
    (γH : M.mem γ H) (BH : M.mem B H)
    (fX : M.mem f X) (fFn : Fn0_d γ B f)
    (onto : ∀ b, M.mem b B → ∃ μ, M.mem μ γ ∧ Rd_entry_d μ b f) :
    ∃ g, M.mem g H ∧ Fn0_d γ B g ∧
      ∀ b, M.mem b B → ∃ μ, M.mem μ γ ∧ Rd_entry_d μ b g := by
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R') sub.target.2.1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ (.conj (fn0_m (.bound 1) (.bound 2) .newest)
      (Formula.forallMem (.bound 2)
        (Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)))))
    delta0 := deltaₛ .conj (fn0_delta_l ..)
      (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) }
  let ρ : Env P 2 :=
    ⟨Fin.cases ⟨γ, γH⟩ (fun _ => ⟨B, BH⟩), fun _ => ⟨B, BH⟩⟩
  have read (g : M.Domain) : φ.toUnarySchema.denote
      (image_env_l (N := M) Subtype.val ρ) g ↔
      Fn0_d γ B g ∧ ∀ b, M.mem b B → ∃ μ, M.mem μ γ ∧ Rd_entry_d μ b g := by
    apply (UnarySchema.read_open _ _ _ g).trans
    simp only [schema_eval, Formula.satisfies_conj_iff, fn0_sat_l (ZFC.models_zf_l V).1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      rd_entry0_sat_l (ZFC.models_zf_l V).1, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push]
    rfl
  obtain_dep ⟨g, gH, hg⟩ := js_thick_bounded_delta_witness_l V hω src model sub elem φ ρ
    fX ((read f).mpr ⟨fFn, onto⟩)
  exact ⟨g, gH, (read g).mp hg⟩

theoremₛ js_thick_collapsing_bounded_index_cover_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Γ H : M.Domain) (spec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (boundedSegment : ∀ (A Λ N : M.Domain),
      M.mem A U → M.mem Λ U → M.MemberSubset Λ Γ → M.MemberSubset Λ A →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Λ N →
      ∀ ξ, M.mem ξ H →
        ∃ B f, M.mem B N ∧ M.mem ξ B ∧ M.mem f X ∧ Fn0_d γ B f ∧
          ∀ b, M.mem b B → ∃ μ, M.mem μ γ ∧ Rd_entry_d μ b f)
    (ξ : M.Domain) (ξH : M.mem ξ H) (A : M.Domain) (AU : M.mem A U) :
    ∃ H' f, Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H' ∧ M.mem f H' ∧ Fn0_d γ X f ∧
      ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f := by
  have ΩX : M.MemberSubset Ω X := fun x hx => ((height x).mp hx).1
  have ΓU : M.mem Γ U := (spec Γ).mpr
    ⟨fun x hx => ΩX x (strong.1.1 x hx), Γ, strong, fun _ hx => hx⟩
  have AX : M.MemberSubset A X := ((spec A).mp AU).1
  obtain_dep ⟨_, _, H', _, _, _, _, _, hull'⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph AX
  obtain_dep ⟨F, specF, filter, _, _⟩ :=
    js_thick_filter_exists_l V hω regularΩ regularτ ωΩ τΩ (fun _ h => h) ΩX top
  have equal := V.1.eq_of_same_members F U (fun B => (specF B).trans (spec B).symm)
  subst F
  obtain_dep ⟨C, CU, CΓ, CA⟩ := filter.2.2.2 Γ A ΓU AU
  obtain_dep ⟨_, Λ, Λstrong, ΛC⟩ := (spec C).mp CU
  have ΛΓ : M.MemberSubset Λ Γ := fun x hx => CΓ x (ΛC x hx)
  have ΛA : M.MemberSubset Λ A := fun x hx => CA x (ΛC x hx)
  have ΛX : M.MemberSubset Λ X := fun x hx => ΩX x (Λstrong.1.1 x hx)
  have ΛU : M.mem Λ U := (spec Λ).mpr ⟨ΛX, Λ, Λstrong, fun _ hx => hx⟩
  obtain_dep ⟨_, _, N, _, _, _, _, _, hullN⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph ΛX
  have NH : M.MemberSubset N H :=
    hullN.2.2.2 H (fun x hx => hull.1 x (ΛΓ x hx)) hull.2.2.1
  have NH' : M.MemberSubset N H' :=
    hullN.2.2.2 H' (fun x hx => hull'.1 x (ΛA x hx)) hull'.2.2.1
  obtain_dep ⟨B, f₀, BN, ξB, f₀X, f₀Fn, onto⟩ :=
    boundedSegment A Λ N AU ΛU ΛΓ ΛA hullN ξ ξH
  have reductN : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ N := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hullN.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨dN, SN, subN, elemN⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes hullN.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reductN)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullN.2.1 reductN)
  have γN : M.mem γ N :=
    js_thick_bounded_largest_cardinal_mem_hull_l V hω src largest model skolem labels rows hullN
  obtain_dep ⟨f, fN, fFn, fOnto⟩ :=
    js_thick_bounded_enumerator_mem_l V hω src model subN elemN γN BN f₀X f₀Fn onto
  have fH : M.mem f H := NH f fN
  have fH' : M.mem f H' := NH' f fN
  have BX : M.mem B X := hullN.2.1 B BN
  have fFnX : Fn0_d γ X f := fFn.mono_target_l (src.transitive B BX)
  obtain_dep ⟨μ₀, μ₀γ, hμ₀ξ⟩ := fOnto ξ ξB
  have γH : M.mem γ H :=
    js_thick_bounded_largest_cardinal_mem_hull_l V hω src largest model skolem labels rows hull
  have reductH : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ H := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨dH, SH, subH, elemH⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes hull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reductH)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1 reductH)
  let preφ : Delta0UnarySchema 3 := {
    code := closedₛ (.conj (.mem .newest (.bound 1))
      (rd_entry0_m .newest (.bound 2) (.bound 3)))
    delta0 := deltaₛ .conj (.mem _ _) (rd_entry0_delta_l ..) }
  let ρH : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := SH) subH.target.2.1) 3 :=
    ⟨Fin.cases ⟨γ, γH⟩ (Fin.cases ⟨ξ, ξH⟩ (fun _ => ⟨f, fH⟩)),
      fun _ => ⟨f, fH⟩⟩
  have readμ (x : M.Domain) : preφ.toUnarySchema.denote
      (image_env_l (N := M) Subtype.val ρH) x ↔
      M.mem x γ ∧ Rd_entry_d x ξ f := by
    apply (UnarySchema.read_open _ _ _ x).trans
    exact (Formula.satisfies_conj_iff ..).trans
      (and_congr (Formula.satisfies_mem_iff ..) (rd_entry0_sat_l (ZFC.models_zf_l V).1 ..))
  obtain_dep ⟨μH, hμH⟩ := js_thick_bounded_delta_witness_l V hω src model subH elemH preφ ρH
    (src.transitive γ largest.2.1 μ₀ μ₀γ) ((readμ μ₀).mpr ⟨μ₀γ, hμ₀ξ⟩)
  have hμ := (readμ μH).mp hμH.2
  obtain_dep ⟨μ', μ'H, μ'γ, hμ'ξ, _⟩ :=
    js_thick_least_preimage_l (ZFC.models_zf_l V) largest.1 ⟨μH, hμH.1, hμ.1, hμ.2⟩
  exact ⟨H', f, hull', fH', fFnX, μ', μ'H, μ'γ, hμ'ξ⟩

theoremₛ js_thick_collapsing_bounded_segment_readback_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q Γ H : M.Domain)
    (spec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (boundedSegment : ∀ (A Λ N : M.Domain),
      M.mem A U → M.mem Λ U → M.MemberSubset Λ Γ → M.MemberSubset Λ A →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Λ N →
      ∀ ξ, M.mem ξ H →
        ∃ B f, M.mem B N ∧ M.mem ξ B ∧ M.mem f X ∧ Fn0_d γ B f ∧
          ∀ b, M.mem b B → ∃ μ, M.mem μ γ ∧ Rd_entry_d μ b f)
    (ξ : M.Domain) (ξH : M.mem ξ H) (A H' : M.Domain) (AU : M.mem A U)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H') :
    M.mem ξ H' := by
  obtain_dep ⟨H'', f, hull'', fH'', fFn, μ, μH, μγ, hμξ⟩ :=
    js_thick_collapsing_bounded_index_cover_l V hω regularΩ regularτ ωΩ τΩ height top
      src largest model graph skolem labels rows U Γ H spec hull strong boundedSegment ξ ξH A AU
  have γΩ : M.mem γ Ω := (height γ).mpr ⟨largest.2.1, largest.1⟩
  have μΩ : M.mem μ Ω := regularΩ.isCardinal.1.transitive γ γΩ μ μγ
  have μQ : M.mem μ Q := (trace μ μΩ).mp μH
  have μH' : M.mem μ H' := ((definition μ).mp μQ).2 A AU H' hull'
  have sameHull : H'' = H' := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 hull'' hull'
  have fH' : M.mem f H' := sameHull ▸ fH''
  have ξX : M.mem ξ X := hull.2.1 ξ ξH
  exact js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω src.transitive model skolem labels rows hull'
    fH' μH' ξX hμξ
    (fun y z hy hz => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fFn).1.2 μ y z hy hz)

theoremₛ js_thick_collapsing_defining_hull_of_bounded_segments_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (boundedSegment : ∀ (U Q Γ H : M.Domain),
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) →
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H →
      ∀ (A Λ N : M.Domain),
        M.mem A U → M.mem Λ U → M.MemberSubset Λ Γ → M.MemberSubset Λ A →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Λ N →
        ∀ ξ, M.mem ξ H →
          ∃ B f, M.mem B N ∧ M.mem ξ B ∧ M.mem f X ∧ Fn0_d γ B f ∧
            ∀ b, M.mem b B → ∃ μ, M.mem μ γ ∧ Rd_entry_d μ b f) :
    ∃ U Q Γ H B F j e R',
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧ (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      (∀ B' F', M.TransitiveSet B' → Mc_iso_d Q B' F' → (B = B' ∧ F = F')) ∧
      H = Q := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique⟩ :=
    js_thick_collapsing_height_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src largest
      model graph skolem labels rows
  have ΩX : M.MemberSubset Ω X := fun x hx => ((height x).mp hx).1
  have ΓU : M.mem Γ U := (spec Γ).mpr
    ⟨fun x hx => ΩX x (strong.1.1 x hx), Γ, strong, fun _ hx => hx⟩
  have HsubQ : M.MemberSubset H Q := by
    intro ξ ξH
    refine (definition ξ).mpr ⟨hull.2.1 ξ ξH, ?_⟩
    intro A AU H' hull'
    exact js_thick_collapsing_bounded_segment_readback_l V hω regularΩ regularτ ωΩ τΩ
      height top src largest model graph skolem labels rows U Q Γ H spec definition hull strong
      trace (boundedSegment U Q Γ H spec strong hull) ξ ξH A H' AU hull'
  have QsubH : M.MemberSubset Q H := by
    intro x hx
    exact ((definition x).mp hx).2 Γ ΓU H hull
  have HQ : H = Q := V.1.eq_of_same_members H Q (fun x => ⟨HsubQ x, QsubH x⟩)
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HQ⟩

theoremₛ js_thick_collapsing_defining_hull_contains_ordinals_of_bounded_segments_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (boundedSegment : ∀ (U Q Γ H : M.Domain),
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) →
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H →
      ∀ (A Λ N : M.Domain),
        M.mem A U → M.mem Λ U → M.MemberSubset Λ Γ → M.MemberSubset Λ A →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Λ N →
        ∀ ξ, M.mem ξ H →
          ∃ B f, M.mem B N ∧ M.mem ξ B ∧ M.mem f X ∧ Fn0_d γ B f ∧
            ∀ b, M.mem b B → ∃ μ, M.mem μ γ ∧ Rd_entry_d μ b f) :
    ∃ U Q B F, (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧ ∀ x, M.mem x Ω → M.mem x B := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HQ⟩ :=
    js_thick_collapsing_defining_hull_of_bounded_segments_l V hω regularΩ regularτ ωΩ τΩ
      height top baseThick src largest model graph skolem labels rows boundedSegment
  exact ⟨U, Q, B, F, definition, trB, collapse, fun x xΩ => ((heightB x).mp xΩ).1⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
