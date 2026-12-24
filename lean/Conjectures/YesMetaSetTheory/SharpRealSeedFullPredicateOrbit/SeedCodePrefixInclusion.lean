import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.SeedCodeLiteralName
import Conjectures.YesMetaSetTheory.SharpRealSeedFullPredicateOrbit.SeedCodeRelativeFixation

/-! # 相对原码的前缀在实际坍塌上给出初等包含 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Relative
universe u
variable {M : Structure.{u}} {Z : M.Models ZF}

private theoremₛ sharp_seed_code_prefix_inclusion_l {ω B T Δ S α β : M.Domain}
    (wf : WellFounded M.mem)
    (left : SharpSeedCodeStage_m Z ω B T Δ S α)
    (right : SharpSeedCodeStage_m Z ω B T Δ S β)
    (sub : M.MemberSubset α β)
    (f : left.quotient.model.Domain → right.quotient.model.Domain) (fe : Pe_d f)
    (rename : ∀ t, f (left.quotient.term t) =
      right.quotient.term (bl_rename_m Z (fun i : (fun X : M.Domain => {x // M.mem x X}) α => ⟨i.val, sub i.val i.property⟩) t))
    (seed : ∀ x, x = S ∨ M.mem x S → M.mem x B)
    (leftName : ∀ x (hx : x = S ∨ M.mem x S),
      (left.termInClass_m (.gen (.inl ⟨x, seed x hx⟩))).val = x)
    (rightName : ∀ x (hx : x = S ∨ M.mem x S),
      (right.termInClass_m (.gen (.inl ⟨x, seed x hx⟩))).val = x) :
    ∃ e : (rt_model_l left.U left.nonempty).Domain → (rt_model_l right.U right.nonempty).Domain,
      Pe_d e ∧ ∀ x, (e x).val = x.val := by
  let A := rt_model_l left.U left.nonempty
  let V := rt_model_l right.U right.nonempty
  let back (x : A.Domain) := Classical.choose (left.onto x)
  have backRead (x : A.Domain) : left.collapse (back x) = x := Classical.choose_spec (left.onto x)
  let e (x : A.Domain) : V.Domain := right.collapse (f (back x))
  have elementary : Pe_d e := by
    intro n φ closed ρ
    let η := image_env_l back ρ
    have source := (formula_image_l left.collapse left.onto left.member φ η).trans
      (Formula.closed_env_l φ closed (ρ := image_env_l left.collapse η) (η := ρ)
        (funext fun i => backRead (ρ.bound i)))
    exact source.symm.trans ((fe φ closed η).trans
      (formula_image_l right.collapse right.onto right.member φ (image_env_l f η)))
  have factor (q : left.quotient.model.Domain) : e (left.collapse q) = right.collapse (f q) := by
    let t := back (left.collapse q)
    let ρ : Env left.quotient.model 2 := ⟨Fin.cases t (fun _ => q), fun _ => q⟩
    let φ : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
    have closed : φ.FreeClosed := (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩
    have source := (Formula.satisfies_extensionalEq_iff_eq
      (rt_model_ext_l Z.1 left.layer.target_transitive left.nonempty)
      (image_env_l left.collapse ρ) .newest (.bound 1)).mpr (backRead (left.collapse q))
    have truth := (fe φ closed ρ).mp ((formula_image_l left.collapse left.onto left.member φ ρ).mpr source)
    have image := (formula_image_l right.collapse right.onto right.member φ (image_env_l f ρ)).mp truth
    exact (Formula.satisfies_extensionalEq_iff_eq
      (rt_model_ext_l Z.1 right.layer.target_transitive right.nonempty)
      (image_env_l right.collapse (image_env_l f ρ)) .newest (.bound 1)).mp image
  have seedIn : M.mem S left.U := left.layer.graph.input_mem_of_pairMember left.layer.seed
  have seedFixed (x : A.Domain) (hx : x.val = S ∨ M.mem x.val S) : (e x).val = x.val := by
    let name : (fun X : M.Domain => {x // M.mem x X}) B := ⟨x.val, seed x.val hx⟩
    let q := left.quotient.term (.gen (.inl name))
    have ours : left.collapse q = x := Subtype.ext (leftName x.val hx)
    have theirs : f q = right.quotient.term (.gen (.inl name)) := rename (.gen (.inl name))
    exact (congrArg (fun y => (e y).val) ours.symm).trans
      ((congrArg Subtype.val ((factor q).trans (congrArg right.collapse theirs))).trans (rightName x.val hx))
  let incl (i : (fun X : M.Domain => {x // M.mem x X}) α) : (fun X : M.Domain => {x // M.mem x X}) β := ⟨i.val, sub i.val i.property⟩
  have capture (i : (fun X : M.Domain => {x // M.mem x X}) α) (lim : M.IsLimitOrdinal i.val) (y : M.Domain)
      (low : M.mem y (right.collapse (right.quotient.term (.gen (.inr (incl i))))).val) :
      ∃ t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B β T, Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) α t ∧ (right.collapse (right.quotient.term t)).val = y := by
    let cut := right.collapse (right.quotient.term (.gen (.inr (incl i))))
    obtain ⟨r, hr⟩ := right.onto ⟨y, right.layer.target_transitive cut.val cut.property y low⟩
    obtain ⟨s, rfl⟩ := right.quotient.onto r
    have value : (right.collapse (right.quotient.term s)).val = y := congrArg Subtype.val hr
    have below : right.quotient.model.mem (right.quotient.term s)
        (right.quotient.term (.gen (.inr (incl i)))) :=
      (right.member _ _).mpr (show M.mem (right.collapse (right.quotient.term s)).val cut.val from value.symm ▸ low)
    obtain ⟨t, support, eq⟩ := right.shorten (incl i) lim s below
    exact ⟨t, fun j hj => left.indexOrdinal.transitive i.val i.property j.val (support j hj),
      (congrArg (fun r => (right.collapse r).val) eq).trans value⟩
  have ordinalFixed (x : A.Domain) (ox : M.IsOrdinal x.val) : (e x).val = x.val := by
    obtain ⟨r, xr⟩ := left.generatorCofinal x.val x.property ox
    obtain ⟨i, ri, lim⟩ := left.laterLimit r
    obtain ⟨_, agrees⟩ := sharp_em_prefix_fixed_cut_l Z left.quotient right.quotient
      left.collapse right.collapse sub wf left.layer.target_transitive left.onto
      left.member right.member f fe rename i (right.generatorOrdinal (incl i)).transitive (capture i lim)
    have below : left.quotient.model.mem (back x) (left.quotient.term (.gen (.inr i))) := by
      apply (left.member _ _).mpr
      rw [backRead x]
      exact (left.generatorOrdinal i).transitive _ (left.generatorIncreasing r i ri) _ xr
    exact (agrees _ below).trans (congrArg Subtype.val (backRead x))
  exact ⟨e, elementary, sharp_seed_relative_fixed_l Z wf left.layer.target_transitive
    right.layer.target_transitive left.layer.target_zf e elementary seedIn left.layer.level
    left.layer.height left.layer.cut seedFixed ordinalFixed⟩

/-- 两个长度上的原项商由同一个蓝图伸展。固定相对种子和旧序数使其坍塌上的映射逐点等于包含。 -/
theoremₛ sharp_seed_measured_stage_prefix_l
    {ω θ κ α β B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff Δ seedSet : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D L) (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
    (ord : M.IsOrdinal κ) (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))
    (transSeed : M.TransitiveSet seedSet)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (left : SharpSeedCodeStage_m Z ω B T Δ seedSet α)
    (right : SharpSeedCodeStage_m Z ω B T Δ seedSet β) (sub : M.MemberSubset α β) :
    ∃ e : (rt_model_l left.U left.nonempty).Domain → (rt_model_l right.U right.nonempty).Domain,
      Pe_d e ∧ ∀ x, (e x).val = x.val := by
  let base (γ : M.Domain) : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B γ T := .gen (.inl ⟨seedSet, seed seedSet (Or.inl rfl)⟩)
  obtain ⟨f, _, elem, rename⟩ := bl_stretch_elementary_l Z src tr weak BX hw left.indexOrdinal
    right.indexOrdinal ord κX HX cap ind family bp cover en inc witness (base α) (base β)
    left.quotient right.quotient (fun i : (fun X : M.Domain => {x // M.mem x X}) α => ⟨i.val, sub i.val i.property⟩) (fun _ _ h => h)
  exact sharp_seed_code_prefix_inclusion_l wf left right sub f elem rename seed
    (fun x hx => left.literal_seed_name_l hw wf src tr weak BX HX ord κX cap family bp ind
      cover en inc witness transSeed seed x hx (seed x hx))
    (fun x hx => right.literal_seed_name_l hw wf src tr weak BX HX ord κX cap family bp ind
      cover en inc witness transSeed seed x hx (seed x hx))

end YesMetaZFC.SetTheory.InnerModel
