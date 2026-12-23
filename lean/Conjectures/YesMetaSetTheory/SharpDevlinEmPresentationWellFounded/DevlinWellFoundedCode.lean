import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.BlueprintQuotientPresentation
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.BlueprintTermRows
import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.RelationRankCertificate
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorGraph

/-! # Devlin V.3.1 的原蓝图呈示与内部良基性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 为生成元保留字面序数。剩余点用首坐标为 `θ` 的有序对命名，
    再由实际双射搬运给定的关系图。 -/
private theoremₛ sharp_reindex_relation_l {θ U E P : M.Domain}
    (ord : M.IsOrdinal θ) (nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U))
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ U) (inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) E) :
    ∃ X R c n, Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) n U X ∧
      (∀ i x, Rd_entry_d i x E → Rd_entry_d x i n) ∧
      ∀ a b x y, Rd_entry_d a x n → Rd_entry_d b y n →
        (Rd_entry_d x y R ↔ Rd_entry_d a b P) := by
  classical
  obtainₛ single, hsingle := ⟪{θ}⟫
  obtainₛ tags, htags := ⟪single ×ₖ U⟫
  obtainₛ Y, hY := ⟪θ ∪ tags⟫
  have outside {x y : M.Domain} (tag : KPair_d M y θ x) : ¬ M.mem y θ := fun hy =>
    KP.mem_irrefl_d (ZF.modelsKP Z) θ (KPair_d.mem_l M tag ord.transitive hy).1
  obtainₛ n, fn, names := ⟪x ∈ U ↦ y ∈ Y | Rd_entry_d(y,x,E) ∨
    ((¬ ∃ i, Rd_entry_d(i,x,E)) ∧ KPair_d(y,θ,x))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x _
    by_cases h : ∃ i, Rd_entry_d i x E
    · obtain ⟨i, ix⟩ := h
      exact ⟨i, Or.inl ix⟩
    · obtain_dep ⟨y, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total θ x
      exact ⟨y, Or.inr ⟨h, tag⟩⟩
  case unique =>
    intro x _ y y' hy hy'
    rcases hy with yx | ⟨missing, tag⟩ <;> rcases hy' with y'x | ⟨missing', tag'⟩
    · exact inj y y' x yx y'x
    · exact (missing' ⟨y, yx⟩).elim
    · exact (missing ⟨y', y'x⟩).elim
    · exact kpair_unique_l M Z.1 tag tag'
  case bound =>
    intro x y hx hy
    rcases hy with yx | ⟨_, tag⟩
    · exact (hY y).mpr (Or.inl (en.input_mem_of_pairMember yx))
    · exact (hY y).mpr (Or.inr ((htags y).mpr ⟨θ, (hsingle θ).mpr rfl, x, hx, tag⟩))
  obtainₛ X, range := ⟪ranₛ(n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have reindex : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) n U X :=
    ⟨fn.1, fn.2.1, fun x hx => (fn.2.2 x hx).imp fun y hy =>
      ⟨(range y).mpr ⟨x, hy.2⟩, hy.2⟩⟩
  have reindexInj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) n := by
    intro x x' y xy x'y
    rcases ((names x y).mp xy).2 with yx | ⟨_, tag⟩ <;>
      rcases ((names x' y).mp x'y).2 with yx' | ⟨_, tag'⟩
    · exact en.1.2 y x x' yx yx'
    · exact (outside tag' (en.input_mem_of_pairMember yx)).elim
    · exact (outside tag (en.input_mem_of_pairMember yx')).elim
    · exact (kpair_injective_l M tag tag').2
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) n U X :=
    ⟨⟨reindex, reindexInj⟩, fun y hy => ((range y).mp hy).imp fun x xy =>
      ⟨reindex.input_mem_of_pairMember xy, xy⟩⟩
  obtain_dep ⟨R, transport⟩ := qt_relation_exists_l Z (R := P) (fn0_of_function_l (ZF.modelsKP Z) reindex)
  obtain_dep ⟨c, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total X R
  obtain ⟨a⟩ := nu
  obtain_dep ⟨x, hx, _⟩ := reindex.2.2 a.val a.property
  have code : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R :=
    ⟨pair, ⟨x, hx⟩, transport.pairs, fun x y xy => by
      obtain_dep ⟨a, b, ax, by₀, _⟩ := (transport.entries x y).mp xy
      exact ⟨reindex.output_mem_of_pairMember ax, reindex.output_mem_of_pairMember by₀⟩⟩
  refine ⟨X, R, c, n, code, bij,
    fun i a ia => (names a i).mpr ⟨en.output_mem_of_pairMember ia, Or.inl ia⟩, ?_⟩
  intro a b x y ax by₀
  constructor
  · intro xy
    obtain_dep ⟨a', b', a'x, b'y, ab⟩ := (transport.entries x y).mp xy
    exact reindexInj a' a x a'x ax ▸ reindexInj b' b y b'y by₀ ▸ ab
  · intro ab
    exact (transport.entries x y).mpr ⟨a, b, ax, by₀, ab⟩

include Z in
/-- The subset formula and the rank formula on the coded structure both
    read the well-foundedness of the original rows along the given graph. -/
theoremₛ sharp_em_coded_well_founded_l {F MemRows X R g : M.Domain}
    (fn : Fn0_d F X g) (onto : ∀ x, M.mem x X → ∃ a, Rd_entry_d a x g)
    (edges : ∀ a b x y, Rd_entry_d a x g → Rd_entry_d b y g →
      (Rd_entry_d x y R ↔ Rd_entry_d a b MemRows))
    {n} (ρ : Env M n) (x r : Term n) (hx : x.eval ρ = X) (hr : r.eval ρ = R) :
    (Formula.satisfies ρ (wf_rel_pi_m x r) ↔ Wf_rel_d F MemRows) ∧
    (Formula.satisfies ρ (wf_rank_sigma_m x r) ↔ Wf_rel_d F MemRows) ∧
    ((∃ α f, Wf_rank0_d X R α f) ↔ Wf_rel_d F MemRows) := by
  have same := wf_quotient_l Z fn onto edges
  refine ⟨(wf_rel_pi_sat_l Z.1 ρ x r).trans ?_, (wf_rank_sigma_sat_l Z ρ x r).trans ?_,
    (wf_rank_exists_iff_l Z X R).symm.trans same⟩
  all_goals simpa only [hx, hr] using same

/-- The original term quotient can be presented with literal ordinal names
    even if the original membership rows fail internal well-foundedness.
    The very same rows determine the well-foundedness test on the new carrier. -/
theoremₛ sharp_em_standardized_candidate_l
    {ω θ B T Δ o p B₀ A W F Eq MemRows c₀ X₀ C₀ S₀ D K₀ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal θ)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B C₀ S₀ T D K₀)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ))
    (row : (fun X : M.Domain => {x // M.mem x X}) F → Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T → Prop)
    (rows : Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ A W F Eq MemRows row)
    (nameOrder : ∀ i k : (fun X : M.Domain => {x // M.mem x X}) θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k)))) :
    ∃ X R c g, ∃ repr : qM.model.Domain → (fun X : M.Domain => {x // M.mem x X}) X,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ (Function.Injective repr ∧ Function.Surjective repr) ∧
      (∀ x y, qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R) ∧
      (∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
      Fn0_d F X g ∧ (∀ a s, row a s → Rd_entry_d a.val (repr (qM.term s)).val g) ∧
      (∀ a b x y, Rd_entry_d a x g → Rd_entry_d b y g →
        (Rd_entry_d x y R ↔ Rd_entry_d a b MemRows)) ∧
      (Wf_rel_d X R ↔ Wf_rel_d F MemRows) ∧
      (∀ {n} (ρ : Env M n) (x r : Term n), x.eval ρ = X → r.eval ρ = R →
        (Formula.satisfies ρ (wf_rel_pi_m x r) ↔ Wf_rel_d F MemRows) ∧
        (Formula.satisfies ρ (wf_rank_sigma_m x r) ↔ Wf_rel_d F MemRows) ∧
        ((∃ α f, Wf_rank0_d X R α f) ↔ Wf_rel_d F MemRows)) := by
  let gen (i : (fun X : M.Domain => {x // M.mem x X}) θ) := qM.term (.gen (.inr i))
  obtain_dep ⟨q, C, S, _, quot, _, edges, j, bij, mem, reads⟩ :=
    qM.internal_quotient_relation_l Z row rows.decode rows.encode rows.eq_bound rows.read_eq rows.read_mem
  have nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) C) := qM.model.nonempty.elim fun x => ⟨j x⟩
  obtain_dep ⟨E, H, en, _, into, genRead⟩ :=
    sharp_em_generator_graph_l Z hw weak rows.base rows.alphabet rows.words rows.terms quot.function qM
      (nu := nu) j (fun a l w s ha pair code => reads ⟨a, ha⟩ s (rows.read_code a l w s ha pair code))
  have inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) E := by
    intro i k x ix kx
    obtain_dep ⟨hi, ix'⟩ := (genRead i x).mp ix
    obtain_dep ⟨hk, kx'⟩ := (genRead k x).mp kx
    let a : (fun X : M.Domain => {x // M.mem x X}) θ := ⟨i, hi⟩
    let b : (fun X : M.Domain => {x // M.mem x X}) θ := ⟨k, hk⟩
    have eqTerm : gen a = gen b := bij.1 (Subtype.ext (ix'.trans kx'.symm))
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord.mem hi) (ord.mem hk) with eq | lt | gt
    · exact eq
    · have edge : qM.model.mem (gen a) (gen b) := (nameOrder a b).mp lt
      rw [eqTerm] at edge
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) k ((nameOrder b b).mpr edge)).elim
    · have edge : qM.model.mem (gen b) (gen a) := (nameOrder b a).mp gt
      rw [eqTerm] at edge
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) k ((nameOrder b b).mpr edge)).elim
  obtain_dep ⟨X, R, c, nameGraph, source, nameBijection, named, transported⟩ :=
    sharp_reindex_relation_l Z (P := S) ord nu (en.mono_target_l (kp_pair_l (ZF.modelsKP Z)) into) inj
  let fn := nameBijection.1.1
  have total (x : qM.model.Domain) : ∃ y : (fun X : M.Domain => {x // M.mem x X}) X, Rd_entry_d (j x).val y.val nameGraph := by
    obtain_dep ⟨y, hy, xy⟩ := fn.2.2 (j x).val (j x).property
    exact ⟨⟨y, hy⟩, xy⟩
  obtain ⟨repr, reprRead⟩ := Classical.axiomOfChoice total
  have reprInj : Function.Injective repr := by
    intro x y same
    apply bij.1
    exact Subtype.ext (nameBijection.1.2 _ _ _ (reprRead x) (same.symm ▸ reprRead y))
  have reprOnto : Function.Surjective repr := by
    intro y
    obtain_dep ⟨a, ha, ay⟩ := nameBijection.2 y.val y.property
    obtain ⟨x, hx⟩ := bij.2 ⟨a, ha⟩
    have valEq : (j x).val = a := congrArg Subtype.val hx
    exact ⟨x, Subtype.ext (fn.1.2 _ _ _ (reprRead x) (valEq.symm ▸ ay))⟩
  have reprMem (x y : qM.model.Domain) :
      qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R :=
    (mem x y).trans (transported _ _ _ _ (reprRead x) (reprRead y)).symm
  have nameRead (i : (fun X : M.Domain => {x // M.mem x X}) θ) : (repr (gen i)).val = i.val := by
    have entry : Rd_entry_d i.val (j (gen i)).val E := (genRead _ _).mpr ⟨i.property, rfl⟩
    exact fn.1.2 _ _ _ (reprRead (gen i)) (named _ _ entry)
  obtainₛ g, gf, comp := ⟪nameGraph ∘ q⟫ via (fn0_function_l (ZF.modelsKP Z) quot.function), fn
  have gOnto x (hx : M.mem x X) : ∃ a, Rd_entry_d a x g := by
    obtain_dep ⟨v, hv, vx⟩ := nameBijection.2 x hx
    obtain ⟨a, av⟩ := (quot.range v).mp hv
    exact ⟨a, (comp a x).mpr ⟨(quot.function.bound_l av).1, v, av, vx⟩⟩
  have gEdges a b x y (ax : Rd_entry_d a x g) (by₀ : Rd_entry_d b y g) :
      Rd_entry_d x y R ↔ Rd_entry_d a b MemRows := by
    obtain_dep ⟨_, v, av, vx⟩ := (comp a x).mp ax
    obtain_dep ⟨_, w, bw, wy⟩ := (comp b y).mp by₀
    exact (transported v w x y vx wy).trans (edges a b v w av bw)
  have gfn := fn0_of_function_l (ZF.modelsKP Z) gf
  refine ⟨X, R, c, g, repr, source, ⟨reprInj, reprOnto⟩, reprMem, nameRead,
    gfn, ?_, gEdges, wf_quotient_l Z gfn gOnto gEdges,
    fun ρ x r hx hr => sharp_em_coded_well_founded_l Z gfn gOnto gEdges ρ x r hx hr⟩
  intro a s hs
  exact (comp _ _).mpr ⟨a.property, (j (qM.term s)).val, reads a s hs, reprRead (qM.term s)⟩

end YesMetaZFC.SetTheory.InnerModel
