import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CollapsingOrderZeroOmegaPrefixTotalRow
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_order_zero_index_order_d / js_order_zero_index_order_m (a f u v) in M :=
  ⟪∃ i ∈ a, ∃ k ∈ a, rd_entry0_sat_l(i, u, f) ∧ rd_entry0_sat_l(k, v, f) ∧ i ∈ k⟫

private theoremₛ js_order_zero_index_order_delta_l {n : Nat} (a f u v : Term n) :
    (js_order_zero_index_order_m a f u v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.mem ..))))

/-- The ordinal coordinates of the low labels give a small well-order in
the full target. Collapse that exact relation there. -/
private theoremₛ js_order_zero_bounded_index_order_l
    {ω c Y S E α γ a Γ f : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet Y) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y S) (collapse : Sc_collapse_d (kp_pair_l (ZF.modelsKP Z)) Y S)
    (oα : M.IsOrdinal α) (full : Ja_value_d E α Y)
    (γY : M.mem γ Y) (oγ : M.IsOrdinal γ) (aY : M.mem a Y) (oa : M.IsOrdinal a)
    (fY : M.mem f Y) (idx : Sc_index_d Γ a f) (γΓ : M.MemberSubset γ Γ) :
    ∃ D P θ e, M.mem D Y ∧ M.mem θ Y ∧ M.mem e Y ∧ M.IsOrdinal θ ∧ Wc_iso_d D P θ e ∧
      (∀ u, M.mem u D ↔ M.mem u γ ∧ ∃ i, M.mem i a ∧ Rd_entry_d i u f) ∧
      ∀ {u v i k}, M.mem u D → M.mem v D → M.mem i a → M.mem k a →
        Rd_entry_d i u f → Rd_entry_d k v f → (Rd_entry_d u v P ↔ M.mem i k) := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => f), fun _ => f⟩
  have domainSat u : φ.toUnarySchema.denote ρ u ↔ ∃ i, M.mem i a ∧ Rd_entry_d i u f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D, DY, domain⟩ := ja_separation_l Z oα full γY φ ρ
    (Fin.cases aY (fun _ => fY))
  have domainRead u : M.mem u D ↔ M.mem u γ ∧ ∃ i, M.mem i a ∧ Rd_entry_d i u f :=
    (domain u).trans (and_congr_right fun _ => domainSat u)
  have sub : M.MemberSubset D γ := fun u uD => ((domainRead u).mp uD).1
  have position u (uD : M.mem u D) : ∃ i, M.mem i a ∧ Rd_entry_d i u f :=
    ((domainRead u).mp uD).2
  obtain_dep ⟨g, gY, inj, _⟩ := ja_inclusion_l Z oα full DY γY sub
  have small : Sc_small_d Y D := ⟨γ, g, γY, gY, Sc_index_d.of_injection_l (ZF.modelsKP Z) oγ inj⟩
  let ψ : BinarySchema 2 := {
    code := closedₛ js_order_zero_index_order_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have relationSat u v : ψ.denote ρ u v ↔ Js_order_zero_index_order_d a f u v :=
    readₛ js_order_zero_index_order_sat_l Z.1 ..
  obtain_dep ⟨P, PY, _, relation⟩ := sc_relation_source_l Z hw tr model theory ψ
    (by
      simp only [schema_read, ψ]
      exact js_order_zero_index_order_delta_l ..)
    ρ (Fin.cases aY (fun _ => fY)) DY DY
  have order {u v i k : M.Domain} (uD : M.mem u D) (vD : M.mem v D)
      (ia : M.mem i a) (ka : M.mem k a) (iu : Rd_entry_d i u f) (kv : Rd_entry_d k v f) :
      Rd_entry_d u v P ↔ M.mem i k := by
    constructor
    · intro uv
      obtain_dep ⟨i', i'a, k', k'a, i'u, k'v, ik⟩ := (relationSat u v).mp ((relation u v).mp uv).2.2
      have ie := idx.injective i' i'a i ia u (γΓ u (sub u uD)) i'u iu
      have ke := idx.injective k' k'a k ka v (γΓ v (sub v vD)) k'v kv
      exact ie ▸ ke ▸ ik
    · intro ik
      exact (relation u v).mpr ⟨uD, vD, (relationSat u v).mpr ⟨i, ia, k, ka, iu, kv, ik⟩⟩
  have irrefl u (uD : M.mem u D) : ¬ Rd_entry_d u u P := by
    obtain_dep ⟨i, ia, iu⟩ := position u uD
    exact fun uu => KP.mem_irrefl_d (ZF.modelsKP Z) i ((order uD uD ia ia iu iu).mp uu)
  have compare u v (uD : M.mem u D) (vD : M.mem v D) :
      u = v ∨ Rd_entry_d u v P ∨ Rd_entry_d v u P := by
    obtain_dep ⟨i, ia, iu⟩ := position u uD
    obtain_dep ⟨k, ka, kv⟩ := position v vD
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oa.mem ia) (oa.mem ka) with eq | ik | ki
    · subst k
      exact Or.inl (idx.functional i ia u (γΓ u (sub u uD)) v (γΓ v (sub v vD)) iu kv)
    · exact Or.inr (Or.inl ((order uD vD ia ka iu kv).mpr ik))
    · exact Or.inr (Or.inr ((order vD uD ka ia kv iu).mpr ki))
  have wf : Wf_rel_d D P := by
    intro B BD ⟨v, vB⟩
    let χ : UnarySchema 2 := {
      code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)) }
    let σ : Env M 2 := ⟨Fin.cases B (fun _ => f), fun _ => f⟩
    have preimage i : χ.denote σ i ↔ ∃ u, M.mem u B ∧ Rd_entry_d i u f := by
      simp only [χ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨C, coord⟩ := ZF.separation_exists_d Z χ σ a
    have coordRead i : M.mem i C ↔ M.mem i a ∧ ∃ u, M.mem u B ∧ Rd_entry_d i u f :=
      (coord i).trans (and_congr_right fun _ => preimage i)
    obtain_dep ⟨k, ka, kv⟩ := position v (BD v vB)
    obtain_dep ⟨i, iC, least⟩ := oa.least_eq_l Z.1 (fun s sC => ((coordRead s).mp sC).1)
      ⟨k, (coordRead k).mpr ⟨ka, v, vB, kv⟩⟩
    obtain_dep ⟨ia, u, uB, iu⟩ := (coordRead i).mp iC
    refine ⟨u, uB, fun w wB wu => ?_⟩
    obtain_dep ⟨l, la, lw⟩ := position w (BD w wB)
    have li := (order (BD w wB) (BD u uB) la ia lw iu).mp wu
    rcases least l ((coordRead l).mpr ⟨la, w, wB, lw⟩) with eq | il
    · subst l
      exact KP.mem_irrefl_d (ZF.modelsKP Z) i li
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((oa.mem ia).transitive l li i il)
  have ext : Wc_ext_d D P := by
    intro u uD v vD eqPred
    rcases compare u v uD vD with eq | uv | vu
    · exact eq
    · exact (irrefl u uD ((eqPred u uD).mpr uv)).elim
    · exact (irrefl v vD ((eqPred v vD).mp vu)).elim
  obtain_dep ⟨θ, e, θY, eY, iso⟩ := collapse.collapse_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) tr model DY PY small wf ext
  have member {u v x y : M.Domain} (ux : Rd_entry_d u x e) (vy : Rd_entry_d v y e) :
      Rd_entry_d u v P ↔ M.mem x y :=
    iso.member u (iso.function.bound_l ux).1 v (iso.function.bound_l vy).1
      x (iso.function.bound_l ux).2 y (iso.function.bound_l vy).2 ux vy
  have compareθ x y (xθ : M.mem x θ) (yθ : M.mem y θ) : x = y ∨ M.mem x y ∨ M.mem y x := by
    obtain_dep ⟨u, uD, ux⟩ := iso.onto x xθ
    obtain_dep ⟨v, vD, vy⟩ := iso.onto y yθ
    rcases compare u v uD vD with eq | uv | vu
    · subst v
      exact Or.inl ((fn0_function_l (ZF.modelsKP Z) iso.function).1.2 u x y ux vy)
    · exact Or.inr (Or.inl ((member ux vy).mp uv))
    · exact Or.inr (Or.inr ((member vy ux).mp vu))
  have transθ x (xθ : M.mem x θ) y (yθ : M.mem y θ) z (zθ : M.mem z θ)
      (xy : M.mem x y) (yz : M.mem y z) : M.mem x z := by
    obtain_dep ⟨u, uD, ux⟩ := iso.onto x xθ
    obtain_dep ⟨v, vD, vy⟩ := iso.onto y yθ
    obtain_dep ⟨w, wD, wz⟩ := iso.onto z zθ
    obtain_dep ⟨i, ia, iu⟩ := position u uD
    obtain_dep ⟨k, ka, kv⟩ := position v vD
    obtain_dep ⟨l, la, lw⟩ := position w wD
    have ik := (order uD vD ia ka iu kv).mp ((member ux vy).mpr xy)
    have kl := (order vD wD ka la kv lw).mp ((member vy wz).mpr yz)
    exact (member ux wz).mp ((order uD wD ia la iu lw).mpr ((oa.mem la).transitive k kl i ik))
  have compareMembers x (xθ : M.mem x θ) y (yθ : M.mem y θ) :
      M.SameMembers x y ∨ M.mem x y ∨ M.mem y x :=
    (compareθ x y xθ yθ).imp_left (fun (eq : x = y) => by
      subst y
      exact fun _ => Iff.rfl)
  have oθ : M.IsOrdinal θ := by
    refine ⟨iso.transitive, ⟨⟨fun x _ => KP.mem_irrefl_d (ZF.modelsKP Z) x, transθ, compareMembers⟩, ?_⟩⟩
    intro C Cθ nonempty
    obtain_dep ⟨x, xC, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    refine ⟨x, xC, fun y yC => ?_⟩
    rcases compareMembers x (Cθ x xC) y (Cθ y yC) with same | xy | yx
    · exact Or.inl same
    · exact Or.inr xy
    · exact (minimal y yC yx).elim
  exact ⟨D, P, θ, e, DY, θY, eY, oθ, iso, domainRead, order⟩

private set_predicate Js_order_zero_index_rank_bound_d / js_order_zero_index_rank_bound_m
    (a j f e s) in M :=
  ⟪s ∈ a → (∀ i u t, rd_entry0_sat_l(s, i, j) → rd_entry0_sat_l(i, u, f) →
    rd_entry0_sat_l(u, t, e) → s ⊆ t)⟫

/-- Every original coordinate has a low label in the upper image of the
original graph. The rank of that label bounds the original coordinate. -/
private theoremₛ js_order_zero_index_in_full_target_l
    {ω μ K K' X R Y S c d j γ Γ a f E α : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (oα : M.IsOrdinal α) (full : Ja_value_d E α Y)
    (image : Rd_entry_d γ Γ j)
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
  have γY := map.ordinal_mem_l Z hw trX trY mx my
    (map.1.1.input_mem_of_pairMember image) idx.ordinal
  let ρ : Env M 3 := ⟨Fin.cases γ (Fin.cases a (fun _ => f)), fun _ => f⟩
  let σ : Env M 3 := ⟨Fin.cases Γ (Fin.cases a' (fun _ => f')), fun _ => f'⟩
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trX trY mx my map (n := 3)
    (sc_index_m (.bound 0) (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs)
    (sc_index_delta_l ..) ρ σ (Fin.cases image (Fin.cases aImage (fun _ => fImage)))
  have upper : Sc_index_d Γ a' f' := (sc_index_sat_l (ZF.modelsKP Z) σ (.bound 0) (.bound 1) (.bound 2)).mp
    (moved.mp ((sc_index_sat_l (ZF.modelsKP Z) ρ (.bound 0) (.bound 1) (.bound 2)).mpr idx))
  obtain_dep ⟨D, P, θ, e, DY, θY, eY, oθ, iso, domain, order⟩ :=
    js_order_zero_bounded_index_order_l Z hw trY my target.theory target.collapse oα full
      γY idx.ordinal a'Y oa' f'Y upper γΓ
  have point s (sa : M.mem s a) : ∃ i u t, M.mem i a' ∧ M.mem u D ∧ M.mem t θ ∧
      Rd_entry_d s i j ∧ Rd_entry_d i u f' ∧ Rd_entry_d u t e := by
    obtain_dep ⟨v, vγ, sv⟩ := idx.total s sa
    obtain_dep ⟨i, _, si⟩ := map.1.1.2.2 s (trX a aX s sa)
    obtain_dep ⟨u, _, vu⟩ := map.1.1.2.2 v
      (trX γ (map.1.1.input_mem_of_pairMember image) v vγ)
    have ia' := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx my map si aImage).mp sa
    have iu := (map.entry_l Z hw trX trY mx my si vu fImage).mp sv
    have uD := (domain u).mpr ⟨lowImages v u vγ vu, i, ia', iu⟩
    obtain_dep ⟨t, tθ, ut⟩ := iso.function.2.1 u uD
    exact ⟨i, u, t, ia', uD, tθ, si, iu, ut⟩
  let φ : UnarySchema 4 := {
    code := closedₛ js_order_zero_index_rank_bound_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let η : Env M 4 := ⟨fun n => [a, j, f', e].get n, fun _ => e⟩
  have sat s : φ.denote η s ↔ Js_order_zero_index_rank_bound_d a j f' e s :=
    readₛ js_order_zero_index_rank_bound_sat_l Z.1 ..
  have step s (ih : ∀ p, M.mem p s → φ.denote η p) : φ.denote η s := by
    apply (sat s).mpr
    intro sa i u t si iu ut p ps
    have pa := oa.transitive s sa p ps
    obtain_dep ⟨k, v, r, ka', vD, _, pk, kv, vr⟩ := point p pa
    have ia' := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx my map si aImage).mp sa
    have ki := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx my map pk si).mp ps
    obtain ⟨uD, tθ⟩ := iso.function.bound_l ut
    have vu := (order vD uD ka' ia' kv iu).mpr ki
    have rt := (iso.member v vD u uD r (iso.function.bound_l vr).2 t tθ vr ut).mp vu
    have sub := (sat p).mp (ih p ps) pa k v r pk kv vr
    exact ordinal_down_l (ZF.modelsKP Z) (oa.mem pa) (oθ.mem tθ) sub rt
  have aθ : M.MemberSubset a θ := by
    intro s sa
    obtain_dep ⟨i, u, t, _, _, tθ, si, iu, ut⟩ := point s sa
    have sub := (sat s).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ η step s) sa i u t si iu ut
    exact ordinal_down_l (ZF.modelsKP Z) (oa.mem sa) oθ sub tθ
  obtain_dep ⟨inverse, inverseY, bij, _⟩ := ja_inverse_bij_l Z oα full DY θY eY (iso.bijection_l (ZF.modelsKP Z))
  have idx' : Sc_index_d γ a inverse := by
    have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) inverse θ γ :=
      ⟨bij.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun u uD => ((domain u).mp uD).1), bij.1.2⟩
    exact (Sc_index_d.of_injection_l (ZF.modelsKP Z) idx.ordinal inj).mono_l aθ
  have aY := map.ordinal_mem_l Z hw trX trY mx my aX oa
  exact idx'.restrict_l Z hw trY my target.theory aY γY inverseY

/-- The old largest cardinal remains largest in the actual passive cut.
For each ordinal above it, build the injection in the full ultrapower
and return its bounded graph by acceptability. -/
theoremₛ js_order_zero_omega_prefix_largest_cardinal_l
    {ω Ω μ K K' X R Y S c d Lext Fext j γ Γ E α b B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ Lext Fext c d j)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω)
    (oα : M.IsOrdinal α) (full : Ja_value_d E α Y) (acc : Ra_acceptable_d (ZF.modelsKP Z) E α)
    (ΩY : M.mem Ω Y) (ba : M.mem b α) (level : Ja_value_d E b B) (height : Ra_height_d Ω B)
    (largest : Js_phalanx_largest_cardinal_d Z X γ) (γΩ : M.mem γ Ω) (image : Rd_entry_d γ Γ j)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ)
    (retained : M.MemberSubset B X) : Js_phalanx_largest_cardinal_d Z B γ := by
  classical
  have γB := ((height γ).mp γΩ).1
  refine ⟨largest.1, γB, fun a f aγ fB => largest.2.2.1 a f aγ (retained f fB), ?_⟩
  intro a aB oa
  by_cases γa : M.mem γ a
  · have aX := retained a aB
    obtain_dep ⟨f, fX, idx⟩ := largest.2.2.2 a aX oa
    obtain_dep ⟨g, gY, inj⟩ := js_order_zero_index_in_full_target_l Z owner target mx my
      (actual.elementary_l Z mx.1 my.1) oα full image lowImages aX oa fX idx
    have aΩ := (height a).mpr ⟨aB, oa⟩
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

/-- The same cut retains the old largest cardinal and satisfies the
cofinality and sequence-stability clauses on its registered row. -/
theoremₛ js_order_zero_omega_prefix_stabilizes_l
    {ω Ω μ K K' Kcut X R U Y S E₀ E₁ A B Rcut j k β α b P
      c d Lext Fext γ Γ τ a ξ T Q G E Applied Degrees N L D Seq i ccut : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hU : M.mem U X) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y) (indexed : Je_seq_indexed_d E₁)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α) (ΩY : M.mem Ω Y)
    (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (cut : Je_seq_passive_cut_d E₁ Ω A)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (hP : M.mem P X) (power : FilterZF.Source_d X μ P)
    (orderZero : Js_order_zero_mitchell_zero_d Z cert)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ Lext Fext c d j) (image : Rd_entry_d γ Γ j)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (γΩ : M.mem γ Ω)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ)
    (retained : M.MemberSubset B X) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ γ)
    (cutSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kcut B Rcut)
    (tree : Js_phalanx_tables_d Z a ξ T Q G E Applied Degrees N L D)
    (sequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (iRow : Rd_entry_d i ccut Q) (code : KPair_d M ccut B Rcut) (seqRow : Rd_entry_d i A Seq) :
    Js_phalanx_largest_cardinal_d Z B γ ∧ Js_internal_cofinality_d B μ γ ∧
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ ∧ Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq i := by
  have largestCut := js_order_zero_omega_prefix_largest_cardinal_l Z owner target mx my actual
    reg ωΩ oα full acc ΩY ba level height largest γΩ image lowImages retained
  exact ⟨largestCut, js_order_zero_omega_prefix_stable_at_l Z owner cert collapse realizer emb crit hU
    target oβ sourceLevel oα full indexed reg.isCardinal acc ΩY ba level height cut sourceGeometry
    hP power orderZero mx my actual image inside μγ γΩ lowImages retained ambient cutSource
    largestCut tree sequences iRow code seqRow⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
