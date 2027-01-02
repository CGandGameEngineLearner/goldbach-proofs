import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CollapsingOrderZeroOmegaPrefix
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability
import YesMetaZFC.Model.SetTheory.Source.Presentation
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.Support_PredicateFiniteNumber


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Collapse a small subset of an ordinal along its inherited membership
relation in the full target. -/
private theoremₛ js_order_zero_collapse_index_domain_l
    {ω Y S d a D : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet Y) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y S) (collapse : Sc_collapse_d (kp_pair_l (ZF.modelsKP Z)) Y S)
    (oa : M.IsOrdinal a) (dY : M.mem D Y) (sub : M.MemberSubset D a)
    (small : Sc_small_d Y D) :
    ∃ θ e, M.mem θ Y ∧ M.mem e Y ∧ M.IsOrdinal θ ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D θ ∧
      ∀ {i k x y}, Rd_entry_d i x e → Rd_entry_d k y e → (M.mem i k ↔ M.mem x y) := by
  let φ : BinarySchema 0 := { code := closedₛ .mem (.bound 1) .newest }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => D⟩
  obtain_dep ⟨P, PY, _, relation⟩ := sc_relation_source_l Z hw tr model theory φ (by
    simp only [schema_read, φ]
    exact .mem ..) ρ (fun i => Fin.elim0 i) dY dY
  have sat i k : φ.denote ρ i k ↔ M.mem i k := by
    simp only [φ, schema_eval, Formula.satisfies_mem_iff] <;> rfl
  have order {i k : M.Domain} (iD : M.mem i D) (kD : M.mem k D) :
      Rd_entry_d i k P ↔ M.mem i k :=
    ⟨fun ik => (sat i k).mp ((relation i k).mp ik).2.2,
      fun ik => (relation i k).mpr ⟨iD, kD, (sat i k).mpr ik⟩⟩
  have wf : Wf_rel_d D P := by
    intro H HD nonempty
    obtain_dep ⟨x, xH, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    exact ⟨x, xH, fun y yH yx => minimal y yH ((order (HD y yH) (HD x xH)).mp yx)⟩
  have ext : Wc_ext_d D P := by
    intro i iD k kD same
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oa.mem (sub i iD)) (oa.mem (sub k kD)) with eq | ik | ki
    · exact eq
    · have ii := (same i iD).mpr ((order iD kD).mpr ik)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((order iD iD).mp ii)).elim
    · have kk := (same k kD).mp ((order kD iD).mpr ki)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) k ((order kD kD).mp kk)).elim
  obtain_dep ⟨θ, e, θY, eY, iso⟩ := collapse.collapse_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) tr model dY PY small wf ext
  have member {i k x y : M.Domain} (ix : Rd_entry_d i x e) (ky : Rd_entry_d k y e) :
      M.mem i k ↔ M.mem x y := by
    obtain ⟨iD, xθ⟩ := iso.function.bound_l ix
    obtain ⟨kD, yθ⟩ := iso.function.bound_l ky
    exact (order iD kD).symm.trans (iso.member i iD k kD x xθ y yθ ix ky)
  have compare x (xθ : M.mem x θ) y (yθ : M.mem y θ) :
      M.SameMembers x y ∨ M.mem x y ∨ M.mem y x := by
    obtain_dep ⟨i, iD, ix⟩ := iso.onto x xθ
    obtain_dep ⟨k, kD, ky⟩ := iso.onto y yθ
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oa.mem (sub i iD)) (oa.mem (sub k kD)) with eq | ik | ki
    · subst k
      have eq := (fn0_function_l (ZF.modelsKP Z) iso.function).1.2 i x y ix ky
      subst y
      exact Or.inl fun _ => Iff.rfl
    · exact Or.inr (Or.inl ((member ix ky).mp ik))
    · exact Or.inr (Or.inr ((member ky ix).mp ki))
  have transitive x (xθ : M.mem x θ) y (yθ : M.mem y θ) z (zθ : M.mem z θ)
      (xy : M.mem x y) (yz : M.mem y z) : M.mem x z := by
    obtain_dep ⟨i, _, ix⟩ := iso.onto x xθ
    obtain_dep ⟨k, _, ky⟩ := iso.onto y yθ
    obtain_dep ⟨l, lD, lz⟩ := iso.onto z zθ
    exact (member ix lz).mp ((oa.mem (sub l lD)).transitive k ((member ky lz).mpr yz)
      i ((member ix ky).mpr xy))
  have oθ : M.IsOrdinal θ := by
    refine ⟨iso.transitive, ⟨⟨fun x _ => KP.mem_irrefl_d (ZF.modelsKP Z) x, transitive, compare⟩, ?_⟩⟩
    intro C Cθ nonempty
    obtain_dep ⟨x, xC, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    refine ⟨x, xC, fun y yC => ?_⟩
    rcases compare x (Cθ x xC) y (Cθ y yC) with same | xy | yx
    · exact Or.inl same
    · exact Or.inr xy
    · exact (minimal y yC yx).elim
  exact ⟨θ, e, θY, eY, oθ, iso.bijection_l (ZF.modelsKP Z), member⟩

private set_predicate Js_order_zero_image_rank_d / js_order_zero_image_rank_m (a j e s) in M :=
  ⟪s ∈ a → (∀ i t, rd_entry0_sat_l(s, i, j) → rd_entry0_sat_l(i, t, e) → s ⊆ t)⟫

/-- The indices in the image numbering whose labels lie below `γ` include
every image of an old index. Their order type bounds the old domain. -/
private theoremₛ js_order_zero_image_numbering_l
    {ω μ K K' X R Y S c d j γ Γ a f E α : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (oα : M.IsOrdinal α) (full : Ja_value_d E α Y) (image : Rd_entry_d γ Γ j)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ)
    (aX : M.mem a X) (oa : M.IsOrdinal a) (fX : M.mem f X) (idx : Sc_index_d γ a f) :
    ∃ g, M.mem g Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g a γ := by
  have hw := owner.omega
  have trX := owner.transitive
  have trY := target.transitive
  obtain_dep ⟨a', a'Y, aImage⟩ := map.1.1.2.2 a aX
  obtain_dep ⟨f', f'Y, fImage⟩ := map.1.1.2.2 f fX
  have oa' := map.ordinal_l Z hw trX trY mx my aImage oa
  have γΓ := map.ordinal_le_l Z hw trX trY mx my image idx.ordinal
  have γX := map.1.1.input_mem_of_pairMember image
  have γY := map.ordinal_mem_l Z hw trX trY mx my γX idx.ordinal
  let ρ : Env M 3 := ⟨Fin.cases γ (Fin.cases a (fun _ => f)), fun _ => f⟩
  let σ : Env M 3 := ⟨Fin.cases Γ (Fin.cases a' (fun _ => f')), fun _ => f'⟩
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trX trY mx my map (n := 3)
    (sc_index_m (.bound 0) (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs)
    (sc_index_delta_l ..) ρ σ (Fin.cases image (Fin.cases aImage (fun _ => fImage)))
  have upper : Sc_index_d Γ a' f' := (sc_index_sat_l (ZF.modelsKP Z) σ (.bound 0) (.bound 1) (.bound 2)).mp
    (moved.mp ((sc_index_sat_l (ZF.modelsKP Z) ρ (.bound 0) (.bound 1) (.bound 2)).mpr idx))
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases γ (fun _ => f'), fun _ => f'⟩
  have sat i : φ.toUnarySchema.denote η i ↔ ∃ v, M.mem v γ ∧ Rd_entry_d i v f' := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D, dY, read⟩ := ja_separation_l Z oα full a'Y φ η (Fin.cases γY (fun _ => f'Y))
  have domain i : M.mem i D ↔ M.mem i a' ∧ ∃ v, M.mem v γ ∧ Rd_entry_d i v f' :=
    (read i).trans (and_congr_right fun _ => sat i)
  have sub : M.MemberSubset D a' := fun i iD => ((domain i).mp iD).1
  have numbered : Sc_index_d γ D f' :=
    ⟨idx.ordinal, fun i iD => ((domain i).mp iD).2,
      fun i iD u uγ v vγ => upper.functional i (sub i iD) u (γΓ u uγ) v (γΓ v vγ),
      fun i iD k kD v vγ => upper.injective i (sub i iD) k (sub k kD) v (γΓ v vγ)⟩
  obtain_dep ⟨θ, e, θY, eY, oθ, bij, order⟩ :=
    js_order_zero_collapse_index_domain_l Z hw trY my target.theory target.collapse oa' dY sub
      ⟨γ, f', γY, f'Y, numbered⟩
  have point s (sa : M.mem s a) : ∃ i t, M.mem t θ ∧ Rd_entry_d s i j ∧ Rd_entry_d i t e := by
    obtain_dep ⟨v, vγ, sv⟩ := idx.total s sa
    obtain_dep ⟨i, _, si⟩ := map.1.1.2.2 s (trX a aX s sa)
    obtain_dep ⟨u, _, vu⟩ := map.1.1.2.2 v (trX γ γX v vγ)
    have ia' := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx my map si aImage).mp sa
    have iu := (map.entry_l Z hw trX trY mx my si vu fImage).mp sv
    have iD := (domain i).mpr ⟨ia', u, lowImages v u vγ vu, iu⟩
    obtain_dep ⟨t, tθ, it⟩ := bij.1.1.2.2 i iD
    exact ⟨i, t, tθ, si, it⟩
  let ψ : UnarySchema 3 := {
    code := closedₛ js_order_zero_image_rank_m (.bound 1) (.bound 2) (.bound 3) .newest }
  let ξ : Env M 3 := ⟨Fin.cases a (Fin.cases j (fun _ => e)), fun _ => e⟩
  have rankSat s : ψ.denote ξ s ↔ Js_order_zero_image_rank_d a j e s :=
    readₛ js_order_zero_image_rank_sat_l Z.1 ..
  have step s (ih : ∀ p, M.mem p s → ψ.denote ξ p) : ψ.denote ξ s := by
    apply (rankSat s).mpr
    intro sa i t si it p ps
    have pa := oa.transitive s sa p ps
    obtain_dep ⟨k, r, _, pk, kr⟩ := point p pa
    have ki := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx my map pk si).mp ps
    have rt := (order kr it).mp ki
    have bound := (rankSat p).mp (ih p ps) pa k r pk kr
    exact ordinal_down_l (ZF.modelsKP Z) (oa.mem pa) (oθ.mem (bij.1.1.output_mem_of_pairMember it)) bound rt
  have aθ : M.MemberSubset a θ := by
    intro s sa
    obtain_dep ⟨i, t, tθ, si, it⟩ := point s sa
    have bound := (rankSat s).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) ψ ξ step s) sa i t si it
    exact ordinal_down_l (ZF.modelsKP Z) (oa.mem sa) oθ bound tθ
  obtain_dep ⟨inverse, inverseY, reverse, _⟩ := ja_inverse_bij_l Z oα full dY θY eY bij
  obtain_dep ⟨g, gY, inj⟩ := numbered.restrict_l Z hw trY my target.theory dY γY f'Y
  obtain_dep ⟨h, hY, composite⟩ := ja_comp_inj_l Z oα full θY dY γY inverseY gY reverse.1 inj
  have aY := map.ordinal_mem_l Z hw trX trY mx my aX oa
  exact ja_restrict_injection_l Z oα full hY aY γY composite aθ

/-- Every ordinal of the Ω-cut has an internal numbering by `γ`. The
source and cut have the same ordinals, and acceptability returns the
bounded graph constructed in the full target to the actual cut. -/
theoremₛ js_order_zero_omega_prefix_ordinal_numbering_l
    {ω Ω μ K K' X R Y S c d j γ Γ E α b B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω)
    (oα : M.IsOrdinal α) (full : Ja_value_d E α Y) (acc : Ra_acceptable_d (ZF.modelsKP Z) E α)
    (ΩY : M.mem Ω Y) (ba : M.mem b α) (level : Ja_value_d E b B) (height : Ra_height_d Ω B)
    (sourceHeight : Ra_height_d Ω X) (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (γΩ : M.mem γ Ω) (image : Rd_entry_d γ Γ j)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ) :
    ∀ a, M.mem a B → M.IsOrdinal a → ∃ g, M.mem g B ∧ Sc_index_d γ a g := by
  classical
  intro a aB oa
  have γB := ((height γ).mp γΩ).1
  by_cases γa : M.mem γ a
  · have aΩ := (height a).mpr ⟨aB, oa⟩
    have aX := ((sourceHeight a).mp aΩ).1
    obtain_dep ⟨f, fX, idx⟩ := largest.2.2.2 a aX oa
    obtain_dep ⟨g, gY, inj⟩ := js_order_zero_image_numbering_l Z owner target mx my map
      oα full image lowImages aX oa fX idx
    obtain_dep ⟨ℓ, _, limit, aℓ, ℓΩ, _⟩ :=
      ZF.oa_omega_bound_l Z (kp_pair_l (ZF.modelsKP Z)) owner.omega reg.isLimitOrdinal reg ωΩ aΩ
    have bounded : Ra_bounded_d ℓ g := Or.inr fun p pg => by
      obtain_dep ⟨x, xa, y, yγ, pair⟩ := (fn0_of_function_l (ZF.modelsKP Z) inj.1).1 p pg
      exact ⟨x, limit.1.transitive a aℓ x xa, y,
        limit.1.transitive a aℓ y (oa.transitive γ γa y yγ), pair⟩
    have gB := js_order_zero_omega_prefix_graph_l Z owner.omega reg.isCardinal oα full acc ΩY
      ba level height ℓΩ limit gY bounded
    exact ⟨g, gB, Sc_index_d.of_injection_l (ZF.modelsKP Z) largest.1 inj⟩
  · have sub : M.MemberSubset a γ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa largest.1 with eq | low | high
      · exact fun x h => eq ▸ h
      · exact largest.1.transitive a low
      · exact (γa high).elim
    obtain_dep ⟨g, gB, inj, _⟩ := ja_inclusion_l Z (oα.mem ba) level aB γB sub
    exact ⟨g, gB, Sc_index_d.of_injection_l (ZF.modelsKP Z) largest.1 inj⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
