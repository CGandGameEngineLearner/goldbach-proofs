import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationCandidateImageCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ js_stack_candidate_membership_extensional_l
    {idx P q b C W a D Xc X U R c CC TC g : M.Domain}
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (inside : M.MemberSubset Xc X)
    (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R)
      (CC := CC) (TC := TC) (g := g)) :
    Wc_ext_d CC TC := by
  obtain_dep ⟨V, Gc, cC, pC, hV, _agree, hGc, rpModel, _inj, _graphRead,
    _model, _preserve⟩ := witness
  have closed : Rd_closed_d Xc :=
    (ja_value_closed_l (ZF.models_kpi_l Z) oidx level).1
  have trXc : M.TransitiveSet Xc := ja_value_trans_l (ZF.models_kpi_l Z) level
  have entry (x y R : M.Domain) : Rd_entry_d x y R ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y R := by
    let ρ : Env M 3 := ⟨fun i => [x, y, R].get i, fun _ => x⟩
    exact (rd_entry_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      (Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP Z)) ρ (.bound 0) (.bound 1) (.bound 2))
  intro B hB B' hB' hcolumns
  obtain_dep ⟨f, hfp⟩ := (rpModel.map.range B).mp hB
  have hfB : M.mem f B := rpModel.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hfp
  have hfG : M.mem f Gc := rpModel.map.member_family_l (kp_pair_l (ZF.modelsKP Z)) hB hfB
  have hfX : M.mem f Xc := ((hGc f).mp hfG).1
  have hf : Fn0_d D Xc f := ((hGc f).mp hfG).2
  obtain_dep ⟨k, hkp⟩ := (rpModel.map.range B').mp hB'
  have hkB' : M.mem k B' := rpModel.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hkp
  have hkG : M.mem k Gc := rpModel.map.member_family_l (kp_pair_l (ZF.modelsKP Z)) hB' hkB'
  have hkX : M.mem k Xc := ((hGc k).mp hkG).1
  have hk : Fn0_d D Xc k := ((hGc k).mp hkG).2
  apply (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base rpModel.map hfp hkp).mpr
  apply Classical.byContradiction
  intro hne
  obtain_dep ⟨E, hEX, hED, hE⟩ :=
    js_stack_candidate_equalizer_l Z closed hfX hkX hf hk
  obtain_dep ⟨N, hN⟩ := rd_fun_exists_l (ZF.modelsKP Z) .diff D E D
  have hNX : M.mem N Xc := closed .diff D E D hD hEX hD N hN
  have n_mem (i : M.Domain) : M.mem i N ↔ M.mem i D ∧ ¬ M.mem i E := hN i
  have hNV : M.mem N V := by
    rcases hV.decides E N hEX hED hNX n_mem with hEV | hNV
    · exact (hne ⟨E, hEV, fun i hi => (hE i).mp hi⟩).elim
    · exact hNV
  obtain_dep ⟨Bf, hBf⟩ := rd_fun_exists_l (ZF.modelsKP Z) .range f f f
  have hBfX : M.mem Bf Xc := closed .range f f f hfX hfX hfX Bf hBf
  obtain_dep ⟨Bk, hBk⟩ := rd_fun_exists_l (ZF.modelsKP Z) .range k k k
  have hBkX : M.mem Bk Xc := closed .range k k k hkX hkX hkX Bk hBk
  obtain_dep ⟨Tf, hTfX, hTfTr, hBfTf⟩ := ja_transitive_enclosure_l Z level hBfX
  obtain_dep ⟨Tk, hTkX, hTkTr, hBkTk⟩ := ja_transitive_enclosure_l Z level hBkX
  obtain_dep ⟨T, hTX, hTTr, _hTfSub, hTList⟩ :=
    rd_finite_enclosed_l (ZF.modelsKP Z) closed hTfX hTfTr [Bf, Bk] (by
      intro A hA
      rcases List.mem_cons.mp hA with h | h
      · subst A
        exact ⟨Tf, hTfX, hTfTr, hBfTf⟩
      · have hAk : A = Bk := List.mem_singleton.mp h
        subst A
        exact ⟨Tk, hTkX, hTkTr, hBkTk⟩)
  have hBfT : M.mem Bf T := hTList Bf (List.mem_cons_self ..)
  have hBkT : M.mem Bk T :=
    hTList Bk (List.mem_cons_of_mem Bf (List.mem_cons_self ..))
  have tInCandidate := trXc T hTX
  have f_value_mem {i a : M.Domain} (hia : Rd_entry_d i a f) : M.mem a T :=
    hTTr Bf hBfT a ((hBf a).mpr ⟨i, hia⟩)
  have k_value_mem {i a : M.Domain} (hia : Rd_entry_d i a k) : M.mem a T :=
    hTTr Bk hBkT a ((hBk a).mpr ⟨i, hia⟩)
  let env : Env M 4 :=
    ⟨Fin.cases f (Fin.cases k (Fin.cases T (fun _ => E))), fun _ => Xc⟩
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 3))
        (.disj
          (.conj (.mem (.bound 1) (.bound 6))
            (Formula.extensionalEq (.bound 2) .newest))
          (.conj (.neg (.mem (.bound 1) (.bound 6)))
            (.disj
              (.conj (.mem (.bound 2) .newest)
                (.neg (Formula.existsMem (.bound 5)
                  (.conj (rd_entry0_m (.bound 2) .newest (.bound 5))
                    (.mem (.bound 3) .newest)))))
              (.conj (.neg (.mem (.bound 2) .newest))
                (Formula.existsMem (.bound 5)
                  (.conj (rd_entry0_m (.bound 2) .newest (.bound 5))
                    (.mem (.bound 3) .newest))))))))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..)
      (.disj
        (.conj (.mem ..) (.atom ..))
        (.conj (.neg (.mem ..))
          (.disj
            (.conj (.mem ..) (.neg (.existsMem _
              (.conj (rd_entry0_delta_l ..) (.mem ..)))))
            (.conj (.neg (.mem ..)) (.existsMem _
              (.conj (rd_entry0_delta_l ..) (.mem ..)))))))) }
  have schemaRead (x i : M.Domain) : φ.toBinarySchema.denote env x i ↔
      ∃ a, M.mem a T ∧ Rd_entry_d i a f ∧
        ((M.mem i E ∧ x = a) ∨
          (¬ M.mem i E ∧
            ((M.mem x a ∧ ¬ ∃ b, M.mem b T ∧ Rd_entry_d i b k ∧ M.mem x b) ∨
              (¬ M.mem x a ∧ ∃ b, M.mem b T ∧ Rd_entry_d i b k ∧ M.mem x b)))) := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have total (i : M.Domain) (hi : M.mem i D) :
      ∃ x, M.mem x T ∧ φ.toBinarySchema.denote env x i := by
    obtain_dep ⟨a, haX, hia⟩ := hf.2.1 i hi
    obtain_dep ⟨b, hbX, hib⟩ := hk.2.1 i hi
    have haT : M.mem a T := f_value_mem hia
    have hbT : M.mem b T := k_value_mem hib
    by_cases hiE : M.mem i E
    · exact ⟨a, haT, (schemaRead a i).mpr ⟨a, haT, hia, Or.inl ⟨hiE, rfl⟩⟩⟩
    · by_cases hleft : ∃ x, M.mem x a ∧ ¬ M.mem x b
      · obtain_dep ⟨x, hxa, hxb⟩ := hleft
        have hxT : M.mem x T := hTTr a haT x hxa
        refine ⟨x, hxT, (schemaRead x i).mpr ⟨a, haT, hia, Or.inr ⟨hiE, Or.inl ⟨hxa, ?_⟩⟩⟩⟩
        rintro ⟨b₀, hb₀T, hib₀, hxb₀⟩
        have hb₀b : b₀ = b := hk.2.2 i hi b₀ (tInCandidate b₀ hb₀T) b hbX hib₀ hib
        exact hxb (hb₀b ▸ hxb₀)
      · have ha_sub_b : ∀ x, M.mem x a → M.mem x b := by
          intro x hxa
          apply Classical.byContradiction
          intro hxb
          exact hleft ⟨x, hxa, hxb⟩
        have hright : ∃ x, M.mem x b ∧ ¬ M.mem x a := by
          apply Classical.byContradiction
          intro hnone
          apply hiE
          apply (hE i).mpr
          refine ⟨a, haX, hia, ?_⟩
          have hab : a = b := Z.1.eq_of_same_members a b (fun x => by
            constructor
            · exact ha_sub_b x
            · intro hxb
              apply Classical.byContradiction
              intro hxa
              exact hnone ⟨x, hxb, hxa⟩)
          exact hab.symm ▸ hib
        obtain_dep ⟨x, hxb, hxa⟩ := hright
        have hxT : M.mem x T := hTTr b hbT x hxb
        exact ⟨x, hxT, (schemaRead x i).mpr
          ⟨a, haT, hia, Or.inr ⟨hiE, Or.inr ⟨hxa, b, hbT, hib, hxb⟩⟩⟩⟩
  obtain_dep ⟨h, hhX, hh, hselect⟩ :=
    ja_uniform_l Z oidx level hD hTX φ env
      (Fin.cases hfX (Fin.cases hkX (Fin.cases hTX (fun _ => hEX)))) total
  have hhG : M.mem h Gc := (hGc h).mpr ⟨hhX, hh.mono_target_l (trXc T hTX)⟩
  obtain_dep ⟨C₀, hC₀, hhC₀proj⟩ := rpModel.map.projection.2.2 h hhG
  have hfp' : M.PairMember (kp_pair_l (ZF.modelsKP Z)) f B pC := rpModel.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB hfB
  have hkp' : M.PairMember (kp_pair_l (ZF.modelsKP Z)) k B' pC := rpModel.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB' hkB'
  have hcolumns' : ∀ z, M.mem z CC →
      (M.PairMember (kp_pair_l (ZF.modelsKP Z)) z B TC ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) z B' TC) := by
    intro z hz
    exact (entry z B TC).symm.trans ((hcolumns z hz).trans (entry z B' TC))
  have relEq : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R h f ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R h k :=
    (rpModel.relation h f C₀ B hhC₀proj hfp').symm.trans
      ((hcolumns' C₀ hC₀).trans (rpModel.relation h k C₀ B' hhC₀proj hkp'))
  have selectSpec (i x : M.Domain) (hiN : M.mem i N) (hxh : Rd_entry_d i x h) :
      (∃ a, M.mem a T ∧ Rd_entry_d i a f ∧ M.mem x a ∧
        ¬ ∃ b, M.mem b T ∧ Rd_entry_d i b k ∧ M.mem x b) ∨
      (∃ a, M.mem a T ∧ Rd_entry_d i a f ∧ ¬ M.mem x a ∧
        ∃ b, M.mem b T ∧ Rd_entry_d i b k ∧ M.mem x b) := by
    have hiE : ¬ M.mem i E := fun hi => ((n_mem i).mp hiN).2 hi
    obtain_dep ⟨a, haT, hia, hcases⟩ := (schemaRead x i).mp (hselect i x hxh)
    rcases hcases with ⟨hiE', _⟩ | ⟨_, hsym⟩
    · exact (hiE hiE').elim
    · exact hsym.elim (fun h => Or.inl ⟨a, haT, hia, h⟩) (fun h => Or.inr ⟨a, haT, hia, h⟩)
  let envA : Env M 3 := ⟨Fin.cases h (Fin.cases f (fun _ => T)), fun _ => Xc⟩
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 3))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
          (.mem (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  have readA (i : M.Domain) : ψ.toUnarySchema.denote envA i ↔
      ∃ x, M.mem x T ∧ ∃ a, M.mem a T ∧
        Rd_entry_d i x h ∧ Rd_entry_d i a f ∧ M.mem x a := by
    simp only [schema_eval, ψ, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨A, hAX, hA⟩ := ja_separation_l Z oidx level hD ψ envA
    (Fin.cases hhX (Fin.cases hfX (fun _ => hTX)))
  have a_spec (i : M.Domain) : M.mem i A ↔ M.mem i D ∧
      ∃ x, M.mem x T ∧ ∃ a, M.mem a T ∧
        Rd_entry_d i x h ∧ Rd_entry_d i a f ∧ M.mem x a :=
    (hA i).trans (and_congr_right fun _ => readA i)
  have hAD : M.MemberSubset A D := fun i hi => ((a_spec i).mp hi).1
  have hAf : M.mem A V ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R h f := by
    constructor
    · intro hAV
      refine ⟨A, hAV, ?_⟩
      intro i hi
      obtain_dep ⟨hiD, x, hxT, a, haT, ixh, iaf, hxa⟩ := (a_spec i).mp hi
      exact ⟨x, tInCandidate x hxT, a, (hf.bound_l iaf).2, ixh, iaf,
        (sourceCode.2 x a).mpr
          ⟨inside x (tInCandidate x hxT), inside a (hf.bound_l iaf).2, hxa⟩⟩
    · rintro ⟨S, hVS, hS⟩
      apply hV.upward S A hVS hAX hAD
      intro i hi
      have hiD := hV.base.bounds S hVS i hi
      obtain_dep ⟨x, _hxX, a, _haX, ixh, iaf, hxaR⟩ := hS i hi
      exact (a_spec i).mpr ⟨hiD, x, (hh.bound_l ixh).2, a, f_value_mem iaf,
        ixh, iaf, ((sourceCode.2 x a).mp hxaR).2.2⟩
  obtain_dep ⟨Bcomp, hBcomp⟩ := rd_fun_exists_l (ZF.modelsKP Z) .diff D A D
  have hBcompX : M.mem Bcomp Xc := closed .diff D A D hD hAX hD Bcomp hBcomp
  have b_mem (i : M.Domain) : M.mem i Bcomp ↔ M.mem i D ∧ ¬ M.mem i A := hBcomp i
  rcases hV.decides A Bcomp hAX hAD hBcompX b_mem with hAV | hBV
  · have hRf : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R h f := hAf.mp hAV
    have hRk : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R h k := relEq.mp hRf
    obtain_dep ⟨S, hVS, hS⟩ := hRk
    obtain_dep ⟨C₁, hVC₁, hC₁A, hC₁S⟩ := hV.base.meet A S hAV hVS
    obtain_dep ⟨C₂, hVC₂, hC₂C₁, hC₂N⟩ := hV.base.meet C₁ N hVC₁ hNV
    have point (i : M.Domain) (hi : M.mem i C₂) : False := by
      have hiC₁ := hC₂C₁ i hi
      have hiA := hC₁A i hiC₁
      have hiS := hC₁S i hiC₁
      have hiN := hC₂N i hi
      have hiD := ((n_mem i).mp hiN).1
      obtain_dep ⟨_hiD, x, hxT, a, haT, ixh, iaf, hxa⟩ := (a_spec i).mp hiA
      obtain_dep ⟨y, _hyX, b, _hbX, iyh, ibk, hybR⟩ := hS i hiS
      have hyT : M.mem y T := (hh.bound_l iyh).2
      have hbT : M.mem b T := k_value_mem ibk
      have hxy : x = y := hh.2.2 i hiD x hxT y hyT ixh iyh
      have hyb : M.mem y b := ((sourceCode.2 y b).mp hybR).2.2
      subst y
      rcases selectSpec i x hiN ixh with hleft | hright
      · obtain_dep ⟨a', _haT', _iaf', _hxa', hno⟩ := hleft
        exact hno ⟨b, hbT, ibk, hyb⟩
      · obtain_dep ⟨a', haT', iaf', hxa', _⟩ := hright
        have haa' : a' = a := hf.2.2 i hiD a' (tInCandidate a' haT') a (tInCandidate a haT) iaf' iaf
        exact hxa' (haa'.symm ▸ hxa)
    obtain_dep ⟨i, hi⟩ := hV.proper C₂ hVC₂
    exact point i hi
  · obtain_dep ⟨C₁, hVC₁, hC₁N, hC₁B⟩ := hV.base.meet N Bcomp hNV hBV
    have hRk : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R h k := by
      refine ⟨C₁, hVC₁, ?_⟩
      intro i hi
      have hiN := hC₁N i hi
      have hiB := hC₁B i hi
      have hiD := ((n_mem i).mp hiN).1
      have hiNotA : ¬ M.mem i A := fun hiA => ((b_mem i).mp hiB).2 hiA
      obtain_dep ⟨x, hxT, ixh⟩ := hh.2.1 i hiD
      rcases selectSpec i x hiN ixh with hleft | hright
      · obtain_dep ⟨a, haT, iaf, hxa, _⟩ := hleft
        exact (hiNotA ((a_spec i).mpr ⟨hiD, x, hxT, a, haT, ixh, iaf, hxa⟩)).elim
      · obtain_dep ⟨a, _haT, _iaf, _hxa, b, hbT, ibk, hxb⟩ := hright
        exact ⟨x, tInCandidate x hxT, b, (hk.bound_l ibk).2, ixh, ibk,
          (sourceCode.2 x b).mpr
            ⟨inside x (tInCandidate x hxT), inside b (hk.bound_l ibk).2, hxb⟩⟩
    have hRf : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R h f := relEq.mpr hRk
    have hAV : M.mem A V := hAf.mpr hRf
    obtain_dep ⟨C₂, hVC₂, hC₂A, hC₂B⟩ := hV.base.meet A Bcomp hAV hBV
    obtain_dep ⟨i, hi⟩ := hV.proper C₂ hVC₂
    exact ((b_mem i).mp (hC₂B i hi)).2 (hC₂A i hi)

include Z in
theoremₛ js_stack_candidate_image_collapse_extensional_l
    {idx P q b C W a D Xc X U R c : M.Domain}
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (inside : M.MemberSubset Xc X)
    (hD : M.mem D Xc)
    (graph : Js_stack_candidate_membership_graph_d Z (q := q) (b := b)
      (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R))
    (wf : Wf_rel_d C W) :
    ∃ CC TC g Img S Y h inv σ α F,
      Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC) (W := W)
        (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv) (σ := σ)
        (α := α) (F := F) := by
  exact js_stack_candidate_image_collapse_l Z graph
    (fun CC TC g witness =>
      js_stack_candidate_membership_extensional_l Z oidx level sourceCode inside hD witness)
    wf

include Z in
theoremₛ js_stack_candidate_factor_images_compare_extensional_l
    {idx P q b C W a D Xc X U R c E H : M.Domain}
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (inside : M.MemberSubset Xc X)
    (hD : M.mem D Xc)
    (graph : Js_stack_candidate_membership_graph_d Z (q := q) (b := b)
      (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R))
    (wf : Wf_rel_d C W)
    (left : Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := E))
    (right : Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := H)) :
    ∃ CC TC g Img S Y h inv σ α F B B' x y,
      Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC) (W := W)
        (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv) (σ := σ)
        (α := α) (F := F) ∧
      M.mem B CC ∧ M.mem B' CC ∧
      Rd_entry_d B E g ∧ Rd_entry_d B' H g ∧
      M.mem x Y ∧ M.mem y Y ∧
      Rd_entry_d x B inv ∧ Rd_entry_d y B' inv ∧
      Rd_entry_d x E σ ∧ Rd_entry_d y H σ ∧
      (M.mem x y ↔ Rd_entry_d B B' TC) ∧
      (M.mem x y ↔ Rd_entry_d E H W) := by
  exact js_stack_candidate_factor_images_compare_l Z graph
    (fun CC TC g witness =>
      js_stack_candidate_membership_extensional_l Z oidx level sourceCode inside hD witness)
    wf left right

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
