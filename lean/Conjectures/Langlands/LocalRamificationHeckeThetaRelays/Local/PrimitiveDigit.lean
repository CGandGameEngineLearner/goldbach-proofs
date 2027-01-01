import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Uniformizer
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IndexValuation

namespace LanglandsBCKit.LocalInterfaces

/-! Choose a lift of a multiplicative generator of the residue field.
Changing it by one uniformizer if necessary makes its difference with
its residue cardinality power a uniformizer. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel IsLocalRing
variable {E : Type*} [Field E] [TopologicalSpace E] [ValuativeRel E]
  [IsNonarchimedeanLocalField E]

def difference (x : integers E) : integers E := x - x ^ residueSize E

theorem adjust (x : integers E) :
    ∃ z : integers E, residue (integers E) z = residue (integers E) x ∧
      valuation E (difference z) = uniformizer E := by
  by_cases he : valuation E (difference x) = uniformizer E
  · exact ⟨x,rfl,he⟩
  have hx : valuation E (difference x) < uniformizer E :=
    lt_of_le_of_ne (residuePower (x : E) x.property) he
  obtain ⟨a,ha⟩ := valuation_surjective (uniformizer E)
  let t : integers E := ⟨a,ha.le.trans uniformizer_lt_one.le⟩
  have ht : valuation E t = uniformizer E := ha
  have hz : residue (integers E) t = 0 := (residueZero E t).mpr (ht.trans_lt uniformizer_lt_one)
  refine ⟨x+t, by rw [map_add,hz,add_zero],?_⟩
  have hs : valuation E (((x+t : integers E) : E) - x) = uniformizer E := by
    rw [Subring.coe_add,add_sub_cancel_left,ht]
  have hc := (contracts (x+t) x hs.le).trans_lt (show uniformizer E *
      valuation E (((x+t : integers E) : E) - x) < uniformizer E by
        rw [hs]
        exact mul_lt_of_lt_one_left uniformizer_pos uniformizer_lt_one)
  have hq : valuation E ((difference (x+t) : E) - t) < uniformizer E := by
    rw [show (difference (x+t) : E) - t = (difference x : E) -
        (((x+t : integers E) : E) ^ residueSize E - (x : E) ^ residueSize E) by
          change ((x : E) + t - ((x : E) + t) ^ residueSize E) - t =
            ((x : E) - (x : E) ^ residueSize E) -
              (((x : E) + t) ^ residueSize E - (x : E) ^ residueSize E)
          ring]
    exact ((valuation E).map_sub _ _).trans_lt (max_lt hx hc)
  exact ((valuation E).map_eq_of_sub_lt (hq.trans_eq ht.symm)).trans ht

theorem primitiveDigit (E : Type*) [Field E] [TopologicalSpace E] [ValuativeRel E]
    [IsNonarchimedeanLocalField E] :
    ∃ z : integers E, valuation E (difference z) = uniformizer E ∧
      ∀ a : (residueField E)ˣ, ∃ n : ℕ, residue (integers E) (z ^ n) = a.val := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (residueField E)ˣ)
  obtain ⟨x,hx⟩ := residue_surjective g.val
  obtain ⟨z,hz,he⟩ := adjust x
  refine ⟨z,he,fun a => ?_⟩
  obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg a)
  exact ⟨n,by rw [map_pow,hz,hx,← hn]; simp⟩

variable {R : Type*} [CommRing R] [Algebra R (integers E)]
  {z : integers E} (hz : valuation E (difference z) = uniformizer E)
  (res : ∀ a : (residueField E)ˣ, ∃ n : ℕ, residue (integers E) (z ^ n) = a.val)
  (S : Subalgebra R (integers E)) (hs : z ∈ S)
include hz res hs

theorem digit (y : integers E) : ∃ u ∈ S, ∃ v, y = u + difference z * v := by
  have step : ∃ u ∈ S, residue (integers E) u = residue (integers E) y := by
    by_cases hy : residue (integers E) y = 0
    · exact ⟨0,S.zero_mem, by rw [map_zero,hy]⟩
    obtain ⟨n,hn⟩ := res (Units.mk0 _ hy)
    exact ⟨z ^ n,S.pow_mem hs n,hn⟩
  obtain ⟨u,hu,e⟩ := step
  have hv : y-u ∈ maximalIdeal (integers E) :=
    (residue_eq_zero_iff _).mp (by rw [map_sub,e,sub_self])
  rw [generatorIdeal hz,Ideal.mem_span_singleton] at hv
  obtain ⟨v,hv⟩ := hv
  exact ⟨u,hu,v,by rw [← hv,add_sub_cancel]⟩

theorem expansion (n : ℕ) (y : integers E) :
    ∃ u ∈ S, ∃ v, y = u + difference z ^ n * v := by
  induction n generalizing y with
  | zero => exact ⟨0,S.zero_mem,y,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,v,hv⟩ := digit hz res S hs y
    obtain ⟨w,hw,r,hr⟩ := ih v
    have hm : difference z ∈ S := S.sub_mem hs (S.pow_mem hs _)
    exact ⟨_,S.add_mem hu (S.mul_mem hm hw),r,by rw [hv,hr,pow_succ']; ring⟩

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
