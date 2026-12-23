import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientRelation

/-! # 原项行的实际商呈示 -/

namespace YesMetaZFC.SetTheory.Internal
open InnerModel
universe u
variable {M : Structure.{u}}

/-- 由双向覆盖的原项行构造实际商，保留逐边读回与原宿主商的对应。
    此处允许关系不良基，也不要求宿主商外延。 -/
theoremₛ Bl_model_m.internal_quotient_relation_l (Z : M.Models ZF)
    {Γ : Type u} {atom : Bool → Γ → Γ → Prop} (Q : Bl_model_m atom)
    {F E R : M.Domain} (row : (fun X : M.Domain => {x // M.mem x X}) F → Γ → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (eq_bound : ∀ a b, Rd_entry_d a b E → M.mem a F ∧ M.mem b F)
    (read_eq : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val E ↔ atom false s t))
    (read_mem : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val R ↔ atom true s t)) :
    ∃ q C S, Qt_equiv_d F E ∧ Qt_map_d F E q C ∧ Qt_relation_d R q S ∧
      (∀ a b c d, Rd_entry_d a c q → Rd_entry_d b d q →
        (Rd_entry_d c d S ↔ Rd_entry_d a b R)) ∧
      ∃ j : Q.model.Domain → (fun X : M.Domain => {x // M.mem x X}) C,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, Q.model.mem x y ↔ Rd_entry_d (j x).val (j y).val S) ∧
        ∀ a s, row a s → Rd_entry_d a.val (j (Q.term s)).val q := by
  let chart (a : (fun X : M.Domain => {x // M.mem x X}) F) (x : Q.model.Domain) := ∃ s, row a s ∧ Q.term s = x
  have total (a : (fun X : M.Domain => {x // M.mem x X}) F) : ∃ x, chart a x := by
    obtain ⟨s, hs⟩ := decode a
    exact ⟨Q.term s, s, hs, rfl⟩
  have onto (x : Q.model.Domain) : ∃ a, chart a x := by
    obtain ⟨s, rfl⟩ := Q.onto x
    exact (encode s).imp fun a ha => ⟨s, ha, rfl⟩
  have eq_iff {a b : (fun X : M.Domain => {x // M.mem x X}) F} {x y} (ha : chart a x) (hb : chart b y) :
      Rd_entry_d a.val b.val E ↔ x = y := by
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    exact (read_eq hs ht).trans (Q.eq_iff s t).symm
  have mem_iff {a b : (fun X : M.Domain => {x // M.mem x X}) F} {x y} (ha : chart a x) (hb : chart b y) :
      Rd_entry_d a.val b.val R ↔ Q.model.mem x y := by
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    exact (read_mem hs ht).trans (Q.mem_iff s t).symm
  have equiv : Qt_equiv_d F E := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨x, hx⟩ := total ⟨a, ha⟩
      exact (eq_iff hx hx).mpr rfl
    · intro a b ab
      obtain ⟨ha, hb⟩ := eq_bound a b ab
      obtain ⟨x, hx⟩ := total ⟨a, ha⟩
      obtain ⟨y, hy⟩ := total ⟨b, hb⟩
      exact (eq_iff hy hx).mpr ((eq_iff hx hy).mp ab).symm
    · intro a b c ab bc
      obtain ⟨ha, hb⟩ := eq_bound a b ab
      have hc := (eq_bound b c bc).2
      obtain ⟨x, hx⟩ := total ⟨a, ha⟩
      obtain ⟨y, hy⟩ := total ⟨b, hb⟩
      obtain ⟨z, hz⟩ := total ⟨c, hc⟩
      exact (eq_iff hx hz).mpr (((eq_iff hx hy).mp ab).trans ((eq_iff hy hz).mp bc))
  obtain_dep ⟨q, C, quot⟩ := qt_map_exists_l Z F E
  obtain_dep ⟨S, rel⟩ := qt_relation_exists_l Z (R := R) quot.function
  have edges a b c d (ac : Rd_entry_d a c q) (bd : Rd_entry_d b d q) :
      Rd_entry_d c d S ↔ Rd_entry_d a b R := by
    constructor
    · intro cd
      obtain_dep ⟨a', b', a'c, b'd, a'b'⟩ := (rel.entries c d).mp cd
      obtain ⟨x, hx⟩ := total ⟨a, (quot.function.bound_l ac).1⟩
      obtain ⟨y, hy⟩ := total ⟨b, (quot.function.bound_l bd).1⟩
      obtain ⟨x', hx'⟩ := total ⟨a', (quot.function.bound_l a'c).1⟩
      obtain ⟨y', hy'⟩ := total ⟨b', (quot.function.bound_l b'd).1⟩
      have ex := (eq_iff hx hx').mp ((quot.kernel_l Z.1 equiv ac a'c).mp rfl)
      have ey := (eq_iff hy hy').mp ((quot.kernel_l Z.1 equiv bd b'd).mp rfl)
      exact (mem_iff hx hy).mpr (ex.symm ▸ ey.symm ▸ (mem_iff hx' hy').mp a'b')
    · intro ab
      exact (rel.entries c d).mpr ⟨a, b, ac, bd, ab⟩
  let J (x : Q.model.Domain) (c : (fun X : M.Domain => {x // M.mem x X}) C) :=
    ∃ a : (fun X : M.Domain => {x // M.mem x X}) F, chart a x ∧ Rd_entry_d a.val c.val q
  have left (x : Q.model.Domain) : ∃ c, J x c := by
    obtain ⟨a, ax⟩ := onto x
    obtain_dep ⟨c, hc, ac⟩ := quot.function.2.1 a.val a.property
    exact ⟨⟨c, hc⟩, a, ax, ac⟩
  have right (c : (fun X : M.Domain => {x // M.mem x X}) C) : ∃ x, J x c := by
    obtain ⟨a, ac⟩ := (quot.range c.val).mp c.property
    let a₀ : (fun X : M.Domain => {x // M.mem x X}) F := ⟨a, (quot.function.bound_l ac).1⟩
    exact (total a₀).imp fun x ax => ⟨a₀, ax, ac⟩
  have single {x : Q.model.Domain} {c d : (fun X : M.Domain => {x // M.mem x X}) C} (xc : J x c) (xd : J x d) : c = d := by
    obtain ⟨a, ax, ac⟩ := xc
    obtain ⟨b, bx, bd⟩ := xd
    exact Subtype.ext ((quot.kernel_l Z.1 equiv ac bd).mpr ((eq_iff ax bx).mpr rfl))
  have injective {x y : Q.model.Domain} {c : (fun X : M.Domain => {x // M.mem x X}) C} (xc : J x c) (yc : J y c) : x = y := by
    obtain ⟨a, ax, ac⟩ := xc
    obtain ⟨b, by₀, bc⟩ := yc
    exact (eq_iff ax by₀).mp ((quot.kernel_l Z.1 equiv ac bc).mp rfl)
  let j (x : Q.model.Domain) := Classical.choose (left x)
  have jRead (x : Q.model.Domain) : J x (j x) := Classical.choose_spec (left x)
  refine ⟨q, C, S, equiv, quot, rel, edges, j, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y eq
    exact injective (jRead x) (eq.symm ▸ jRead y)
  · intro c
    obtain ⟨x, xc⟩ := right c
    exact ⟨x, single (jRead x) xc⟩
  · intro x y
    obtain ⟨a, ax, ac⟩ := jRead x
    obtain ⟨b, by₀, bd⟩ := jRead y
    exact (mem_iff ax by₀).symm.trans (edges a.val b.val (j x).val (j y).val ac bd).symm
  · intro a s hs
    obtain_dep ⟨c, hc, ac⟩ := quot.function.2.1 a.val a.property
    have sc : J (Q.term s) ⟨c, hc⟩ := ⟨a, ⟨s, hs, rfl⟩, ac⟩
    exact (congrArg Subtype.val (single sc (jRead (Q.term s)))) ▸ ac

end YesMetaZFC.SetTheory.Internal
