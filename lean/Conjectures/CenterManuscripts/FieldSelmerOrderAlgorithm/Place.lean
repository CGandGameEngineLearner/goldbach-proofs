import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal
namespace Places

variable {F : Type} [Field F] [NumberField F]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
lemma bounded (v : Valuation F Γ) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A:=v.integer))
  rw [← ha];exact (Valuation.integer.integers v).map_le_one a

def prime (v : Valuation F Γ) : Ideal (𝓞 F) where
  toAddSubmonoid := ⟨⟨{x | v (x:F) < 1},
    fun {x y} hx hy => (v.map_add _ _).trans_lt (max_lt hx hy)⟩,
    by change v 0 < 1;rw [map_zero];exact zero_lt_one⟩
  smul_mem' := by
    intro x y hy
    change v ((x:F) * y) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (bounded v x.property)).trans_lt hy

lemma prime_isPrime (v : Valuation F Γ) : (prime v).IsPrime := by
  constructor
  · intro h
    have h1 : (1 : 𝓞 F) ∈ prime v := h.symm ▸ Submodule.mem_top
    change v 1 < 1 at h1;simpa using h1
  intro x y h
  change v ((x:F)*y) < 1 at h
  rw [map_mul] at h
  by_contra! e
  exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))

lemma compare {v : Valuation F Γ} {w : Place F} (hw : prime v = w.asIdeal) (x : F) :
    v x < 1 ↔ w.valuation F x < 1 := by
  have mem (z : 𝓞 F) : v (z:F) < 1 ↔ z ∈ w.asIdeal := by rw [← hw];rfl
  have basic (z : F) (hz : w.valuation F z ≤ 1) :
      v z ≤ 1 ∧ (v z < 1 ↔ w.valuation F z < 1) := by
    obtain ⟨n,d,he⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
    have d1 : v (algebraMap (𝓞 F) F d.val) = 1 :=
      (bounded v d.val.property).antisymm (le_of_not_gt fun h => d.property ((mem _).mp h))
    have d2 : w.valuation F (algebraMap (𝓞 F) F d.val) = 1 :=
      (w.valuation_eq_one_iff_notMem).mpr d.property
    have g := congrArg v he
    have k := congrArg (w.valuation F) he
    rw [map_mul,d1,mul_one] at g
    rw [map_mul,d2,mul_one] at k
    rw [g,k]
    exact ⟨bounded v n.property,(mem n).trans (w.valuation_lt_one_iff_mem n).symm⟩
  by_cases h : w.valuation F x ≤ 1
  · exact (basic x h).2
  have h' : 1 < w.valuation F x := not_le.mp h
  have he : x ≠ 0 := by intro e;rw [e,map_zero] at h';exact not_lt_of_ge zero_le h'
  have hn : w.valuation F x⁻¹ ≤ 1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ h').le
  have ha := (basic _ hn).1
  exact iff_of_false (fun e => (show v x * v x⁻¹ < 1 from
    (mul_le_of_le_one_right zero_le ha).trans_lt e).ne (by rw [← map_mul,mul_inv_cancel₀ he,map_one]))
    (not_lt.mpr h'.le)

lemma le_iff {v : Valuation F Γ} {w : Place F} (hw : prime v = w.asIdeal) (x : F) :
    v x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  by_cases h : x=0
  · simp [h]
  have g := compare hw x⁻¹
  rw [map_inv₀,map_inv₀,inv_lt_one₀ (v.pos_iff.mpr h),
    inv_lt_one₀ ((w.valuation F).pos_iff.mpr h)] at g
  exact not_lt.symm.trans ((not_congr g).trans not_lt)

end Places

end
end SelOrder
