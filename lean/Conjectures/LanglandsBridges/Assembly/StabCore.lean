import Conjectures.LanglandsBridges.Assembly.ConjugateFiber
import Conjectures.LanglandsBridges.Assembly.TorsionHaar
namespace V1Assembly.TraceRoute
open MeasureTheory
variable {N M : Type} [Group N] [Group M]

theorem orderLift (e : N →* M) (inj : Function.Injective e) (p : ℕ) (hp : 0 < p)
    (pow : ∀ x : N, ∃ k : ℕ, e x ^ (p^k) = 1) (x : N) : IsOfFinOrder x := by
  obtain ⟨k,hk⟩ := pow x
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p^k,pow_pos hp _,inj (by rw [map_pow,hk,map_one])⟩

theorem subgroupOrder (tor : ∀ x : N, IsOfFinOrder x) (H : Subgroup N) (x : ↥H) :
    IsOfFinOrder x := by
  obtain ⟨k,hk,hx⟩ := (tor x.val).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Subtype.ext hx⟩

theorem rangeOrder (tor : ∀ x : N, IsOfFinOrder x) (φ : N →* M) (x : ↥φ.range) :
    IsOfFinOrder x := by
  obtain ⟨y,hy⟩ := x.property
  obtain ⟨k,hk,hx⟩ := (tor y).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Subtype.ext ?_⟩
  change x.val ^ k = 1
  rw [← hy,← map_pow,hx,map_one]

theorem compactSlice [TopologicalSpace N] (H Λ J : Subgroup N)
    (hc : IsClosed (H : Set N)) (op : IsOpen (J : Set N)) (cp : IsCompact (J : Set N))
    (dis : Λ ⊓ J = ⊥) :
    IsOpen (J.comap H.subtype : Set H) ∧ IsCompact (J.comap H.subtype : Set H) ∧
    Λ.comap H.subtype ⊓ J.comap H.subtype = ⊥ := by
  refine ⟨op.preimage continuous_subtype_val,hc.isClosedEmbedding_subtypeVal.isCompact_preimage cp,?_⟩
  apply eq_bot_iff.mpr
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  exact Subgroup.mem_bot.mp (show x.val ∈ (⊥ : Subgroup N) from dis ▸ (show x.val ∈ Λ ⊓ J from hx))
#print axioms compactSlice
#print axioms orderLift
end V1Assembly.TraceRoute
