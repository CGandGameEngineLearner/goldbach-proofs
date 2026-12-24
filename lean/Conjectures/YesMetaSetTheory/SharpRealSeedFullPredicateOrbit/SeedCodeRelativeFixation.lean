import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTransitiveKP
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # 固定种子与序数的相对 Jensen 层嵌入 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

private theoremₛ sharp_seed_rud_fixed_l {U V : M.Domain}
    {nu : Nonempty {x // M.mem x U}} {nv : Nonempty {x // M.mem x V}}
    (trU : M.TransitiveSet U) (trV : M.TransitiveSet V)
    (e : (rt_model_l U nu).Domain → (rt_model_l V nv).Domain) (ee : Pe_d e)
    (k : Rd_sym) (a b c x : (rt_model_l U nu).Domain)
    (fa : (e a).val = a.val) (fb : (e b).val = b.val) (fc : (e c).val = c.val)
    (value : Rd_fun_d k a.val b.val c.val x.val) : (e x).val = x.val := by
  let ρ : Env (rt_model_l U nu) 4 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => x))), fun _ => a⟩
  let φ := rd_graph_m k (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed := rd_graph_closed_l k _ _ _ _ rfl rfl rfl rfl
  have delta : φ.IsDelta0 := rd_graph_delta_l ..
  have source : Formula.satisfies ρ φ :=
    (rt_model_delta_l trU nu delta ρ).mpr
      ((rd_graph_sat_l (ZF.modelsKP Z) _ k .newest (.bound 1) (.bound 2) (.bound 3)).mpr value)
  have target := (rt_model_delta_l trV nv delta (image_env_l e ρ)).mp ((ee φ closed ρ).mp source)
  have image : Rd_fun_d k (e a).val (e b).val (e c).val (e x).val :=
    (rd_graph_sat_l (ZF.modelsKP Z) _ k .newest (.bound 1) (.bound 2) (.bound 3)).mp target
  rw [fa, fb, fc] at image
  exact rd_fun_unique_l Z.1 image value

/-- 原 rud 迭代在外部成员良基性下保留任意对这些运算封闭的性质。 -/
private theoremₛ sharp_seed_rud_induction_l (wf : WellFounded M.mem)
    (P : M.Domain → Prop)
    (rud : ∀ k a b c x, P a → P b → P c → Rd_fun_d k a b c x → P x)
    {A U : M.Domain} (basis : ∀ x, M.mem x A → P x) (cl : Rd_closure_d A U) :
    ∀ x, M.mem x U → P x := by
  have iter (n : M.Domain) :
      ∀ V, Rd_iter_d A n V → ∀ x, M.mem x V → P x := by
    induction n using wf.induction with
    | h n ih =>
      intro V hV x hx
      obtain_dep ⟨B, step, read⟩ := rd_iter_equation_l (ZF.models_kpi_l Z) hV
      have inBasis (y : M.Domain) (hy : M.mem y B) : P y := by
        rcases (read y).mp hy with init | ⟨m, mn, W, hW, yW⟩
        · exact basis y init
        · exact ih m mn W hW y yW
      rcases (step x).mp hx with base | ⟨k, a, b, c, ha, hb, hc, val⟩
      · exact inBasis x base
      · exact rud k a b c x (inBasis a ha) (inBasis b hb) (inBasis c hc) val
  obtain ⟨ω, _, hω⟩ := cl
  exact iter ω U hω

/-- 实际相对层的初等嵌入固定原种子、种子成员和源序数时，逐点固定整个源层。 -/
theoremₛ sharp_seed_relative_fixed_l {S U V δ : M.Domain}
    {nu : Nonempty {x // M.mem x U}} {nv : Nonempty {x // M.mem x V}}
    (wf : WellFounded M.mem) (trU : M.TransitiveSet U) (trV : M.TransitiveSet V)
    (zU : (rt_model_l U nu).Models ZF)
    (e : (rt_model_l U nu).Domain → (rt_model_l V nv).Domain) (ee : Pe_d e)
    (seedIn : M.mem S U) (level : Ja_value_d S δ U) (oδ : M.IsOrdinal δ)
    (cut : ∀ x, M.mem x δ ↔ M.mem x U ∧ M.IsOrdinal x)
    (seedFixed : ∀ x : (rt_model_l U nu).Domain, x.val = S ∨ M.mem x.val S → (e x).val = x.val)
    (ordinalFixed : ∀ x : (rt_model_l U nu).Domain, M.IsOrdinal x.val → (e x).val = x.val) :
    ∀ x : (rt_model_l U nu).Domain, (e x).val = x.val := by
  let A := rt_model_l U nu
  let B := rt_model_l V nv
  let P (x : M.Domain) : Prop := ∃ hx : M.mem x U, (e ⟨x, hx⟩).val = x
  have base (x : M.Domain) (hx : M.mem x S) : P x := by
    let v : A.Domain := ⟨x, trU S seedIn x hx⟩
    exact ⟨v.property, seedFixed v (Or.inr hx)⟩
  have closed := rt_rd_closed_l trU nu (ZF.modelsKP zU) (ZF.modelsKP Z)
  have rud (k : Rd_sym) (a b c x : M.Domain)
      (ha : P a) (hb : P b) (hc : P c) (val : Rd_fun_d k a b c x) : P x := by
    obtain ⟨au, fa⟩ := ha
    obtain ⟨bu, fb⟩ := hb
    obtain ⟨cu, fc⟩ := hc
    have xu := closed k a b c au bu cu x val
    exact ⟨xu, sharp_seed_rud_fixed_l Z trU trV e ee k ⟨a, au⟩ ⟨b, bu⟩ ⟨c, cu⟩ ⟨x, xu⟩ fa fb fc val⟩
  have lowerLayer {a W : M.Domain} (ha : M.mem a δ) (lev : Ja_value_d S a W) : P W := by
    let s : A.Domain := ⟨S, seedIn⟩
    let i : A.Domain := ⟨a, ((cut a).mp ha).1⟩
    obtain ⟨w, hw⟩ := ja_value_exists_l (M := A) s (ZF.models_kpi_l zU) i
    let ρ : Env A 3 := ⟨Fin.cases s (Fin.cases i (fun _ => w)), fun _ => s⟩
    let φ := ja_value_m (.newest : Term 3) (.bound 1) (.bound 2)
    have source : Formula.satisfies ρ φ := (ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr hw
    have target := (ee φ (ja_value_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp source
    have image : Ja_value_d (M := B) (e s) (e i) (e w) :=
      (ja_value_sat_l (image_env_l e ρ) .newest (.bound 1) (.bound 2)).mp target
    have ambient := ja_value_image_l (M := B) (N := M) Subtype.val
      (fun _ _ eq => Subtype.ext eq) (rt_model_full_l trV nv) image
    have fs : (e s).val = S := seedFixed s (Or.inl rfl)
    have fi : (e i).val = a := ordinalFixed i ((cut a).mp ha).2
    rw [fs, fi] at ambient
    have equal := ja_value_unique_l S (ZF.models_kpi_l Z) ambient lev
    have sourceAmbient := ja_value_image_l (M := A) (N := M) Subtype.val
      (fun _ _ eq => Subtype.ext eq) (rt_model_full_l trU nu) hw
    have wEq : w.val = W := ja_value_unique_l S (ZF.models_kpi_l Z) sourceAmbient lev
    have agrees : (e w).val = w.val := equal.trans wEq.symm
    exact wEq ▸ (show P w.val from ⟨w.property, agrees⟩)
  have aux (a : M.Domain) : M.MemberSubset a δ →
      ∀ Y, Ja_value_d S a Y → ∀ x, M.mem x Y → P x := by
    induction a using wf.induction with
    | h a ih =>
      intro sub Y hY x hx
      rcases (ja_equation_l S (ZF.models_kpi_l Z) hY x).mp hx with inS | ⟨b, ba, W, hW, T, step, xt⟩
      · exact base x inS
      · obtain ⟨D, next, hull⟩ := step
        have bδ := sub b ba
        have basis (y : M.Domain) (hy : M.mem y D) : P y := by
          rcases (next y).mp hy with yw | eq
          · exact ih b ba (oδ.transitive b bδ) W hW y yw
          · exact (Z.1.eq_of_same_members y W eq).symm ▸ lowerLayer bδ hW
        exact sharp_seed_rud_induction_l Z wf P rud basis hull x xt
  intro x
  obtain ⟨_, h⟩ := aux δ (fun _ h => h) U level x.val x.property
  exact h

end YesMetaZFC.SetTheory.InnerModel.Relative
