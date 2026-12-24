import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeClassInverse

/-! # 既有长商中种子名字的原值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Relative
universe u
variable {M : Structure.{u}} {Z : M.Models ZF}

/-- 在已经构造的阶段中，种子本身和它的每个名字均取原集合值。
    若某个项在名字之下，同一有限赋值把这个项识别为该名字的一个成员。
    归纳沿原传递种子进行，使用阶段携带的同一坍塌。 -/
theoremₛ SharpSeedCodeStage_m.literal_seed_name_l
    {ω α κ B T Δ S c X R C E D W H θ e J Cf Qf S₀ Pf Tf A Ff : M.Domain}
    (stage : SharpSeedCodeStage_m Z ω B T Δ S α)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C E T D W)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (ord : M.IsOrdinal κ)
    (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ Pf Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e θ)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))
    (transSeed : M.TransitiveSet S)
    (seed : ∀ x, x = S ∨ M.mem x S → M.mem x B) :
    ∀ x, (x = S ∨ M.mem x S) → ∀ hxB : M.mem x B,
      (stage.termInClass_m (.gen (.inl ⟨x, hxB⟩))).val = x := by
  let cn (b : (fun X : M.Domain => {x // M.mem x X}) B) : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T := .gen (.inl b)
  let base := cn ⟨S, seed S (Or.inl rfl)⟩
  let Eval := bl_finite_source_l Z src tr weak BX HX hw stage.indexOrdinal ord κX cap
    ind family bp cover en inc witness base
  let Q := stage.quotient
  let Source := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  have namedValue (p : (fun X : M.Domain => {x // M.mem x X}) α → Source.Domain) (b : (fun X : M.Domain => {x // M.mem x X}) B) :
      (Eval.value p (cn b)).val = b.val :=
    bl_value_spec_l Z src weak BX hw p (cn b)
  have evalMember {p : (fun X : M.Domain => {x // M.mem x X}) α → Source.Domain} {s t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T}
      (hp : Eval.valid [s, t] p) :
      Q.model.mem (Q.term s) (Q.term t) ↔
        M.mem (Eval.value p s).val (Eval.value p t).val :=
    (Q.mem_iff s t).trans ((Eval.mem_iff s t hp).trans (smem_member_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 _ _))
  have namedMember (b d : (fun X : M.Domain => {x // M.mem x X}) B) :
      Q.model.mem (Q.term (cn b)) (Q.term (cn d)) ↔ M.mem b.val d.val := by
    obtain ⟨p, hp⟩ := Eval.place [cn b, cn d]
    simpa only [namedValue] using evalMember hp
  have replaceName {p : (fun X : M.Domain => {x // M.mem x X}) α → Source.Domain} {t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T} {b d : (fun X : M.Domain => {x // M.mem x X}) B}
      (hp : Eval.valid [t, cn b] p) : Eval.valid [t, cn d] p := by
    have sub (i : (fun X : M.Domain => {x // M.mem x X}) α) (hi : i ∈ bl_support_l Z [t, cn d]) :
        i ∈ bl_support_l Z [t, cn b] := by
      obtain ⟨s, hs, support⟩ := (bl_support_iff_l Z).mp hi
      rcases (show s = t ∨ s = cn d from by simpa using hs) with same | name
      · exact (bl_support_iff_l Z).mpr ⟨s, List.mem_cons.mpr (Or.inl same), support⟩
      · simp [name, cn, Wt_term_m.ord_support] at support
    have old : Bl_finite_place_d Z Subtype.val H [t, cn b] p := hp
    change Bl_finite_place_d Z Subtype.val H [t, cn d] p
    exact ⟨fun i hi => old.1 i (sub i hi), fun i j hi hj ij => old.2 i j (sub i hi) (sub j hj) ij⟩
  have belowName (b : (fun X : M.Domain => {x // M.mem x X}) B) (inside : M.MemberSubset b.val B) (v : Q.model.Domain) :
      Q.model.mem v (Q.term (cn b)) →
        ∃ d : (fun X : M.Domain => {x // M.mem x X}) B, M.mem d.val b.val ∧ v = Q.term (cn d) := by
    obtain ⟨t, rfl⟩ := Q.onto v
    intro ht
    obtain ⟨p, hp⟩ := Eval.place [t, cn b]
    have value : M.mem (Eval.value p t).val b.val :=
      namedValue p b ▸ (evalMember hp).mp ht
    let d : (fun X : M.Domain => {x // M.mem x X}) B := ⟨(Eval.value p t).val, inside _ value⟩
    have same : Eval.value p t = Eval.value p (cn d) := Subtype.ext (namedValue p d).symm
    exact ⟨d, value, (Q.eq_iff _ _).mpr
      ((Eval.eq_iff t (cn d) (replaceName hp)).mpr same)⟩
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx hxB
    let b : (fun X : M.Domain => {x // M.mem x X}) B := ⟨x, hxB⟩
    have within (y : M.Domain) (hy : M.mem y x) : y = S ∨ M.mem y S :=
      Or.inr (hx.elim (fun same => same ▸ hy) (fun inside => transSeed x inside y hy))
    change (stage.collapse (Q.term (cn b))).val = x
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      let val := stage.collapse (Q.term (cn b))
      let yU : (rt_model_l stage.U stage.nonempty).Domain :=
        ⟨y, stage.layer.target_transitive val.val val.property y hy⟩
      obtain ⟨v, vy⟩ := stage.onto yU
      have value : (stage.collapse v).val = y := congrArg Subtype.val vy
      have hit : Q.model.mem v (Q.term (cn b)) :=
        (stage.member _ _).mpr (value.symm ▸ hy)
      obtain ⟨d, dy, rep⟩ := belowName b (fun a ha => seed a (within a ha)) v hit
      have same : y = d.val := value.symm.trans
        ((congrArg (fun q => (stage.collapse q).val) rep).trans
          (ih d.val dy (within d.val dy) d.property))
      exact same.symm ▸ dy
    · intro hy
      let d : (fun X : M.Domain => {x // M.mem x X}) B := ⟨y, seed y (within y hy)⟩
      have value := (stage.member _ _).mp ((namedMember d b).mpr hy)
      exact ih y hy (within y hy) d.property ▸ value

end YesMetaZFC.SetTheory.InnerModel
