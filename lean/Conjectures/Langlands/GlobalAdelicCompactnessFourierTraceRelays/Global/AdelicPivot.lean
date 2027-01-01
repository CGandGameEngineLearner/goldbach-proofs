import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicCompactness

namespace LanglandsBCKit.GlobalInterfaces

/-! A unimodular pair over the adele ring admits a unit pivot. At
finite places use the larger valuation in the multiplicative convention.
This gives an integral multiplier even at the exceptional places. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing

section Valuation

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {a b x y : F}

def chooseAdd (a b : F) := if v a < v b then (1 : F) else 0

theorem chooseMax (a b : F) : v (a + chooseAdd v a b * b) = max (v a) (v b) := by
  by_cases h : v a < v b
  · rw [chooseAdd, ite_eq_left h, one_mul, v.map_add_eq_of_lt_right h, max_eq_right h.le]
  · rw [chooseAdd, ite_eq_right h, zero_mul, add_zero, max_eq_left (le_of_not_gt h)]

theorem chooseNonzero (h : a * x + b * y = 1) : a + chooseAdd v a b * b ≠ 0 := by
  rw [← v.pos_iff, chooseMax, lt_max_iff]
  by_cases ha : a = 0
  · right
    apply v.pos_iff.mpr
    intro hb
    rw [ha, hb, zero_mul, zero_mul, add_zero] at h
    exact zero_ne_one h
  · exact .inl (v.pos_iff.mpr ha)

theorem chooseUnit (h : a * x + b * y = 1) (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hx : v x ≤ 1) (hy : v y ≤ 1) : v (a + chooseAdd v a b * b) = 1 := by
  rw [chooseMax]
  apply le_antisymm (max_le ha hb)
  rw [← v.map_one, ← h]
  refine (v.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hx zero_le).trans_eq (mul_one _)
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy zero_le).trans_eq (mul_one _)

end Valuation

variable (K : Type*) [Field K] [NumberField K]

theorem pivot (a b x y : 𝔸[K]) (h : a * x + b * y = 1) :
    ∃ t : 𝔸[K], IsUnit (a + t * b) := by
  classical
  let inf : K∞ := fun v => if a.1 v = 0 then 1 else 0
  let fin : 𝔸ᶠ[K] := ⟨fun v => chooseAdd Valued.v (a.2 v) (b.2 v),
    Eventually.of_forall fun v => by
      dsimp only [chooseAdd]
      split
      · exact (v.adicCompletionIntegers K).one_mem
      · exact (v.adicCompletionIntegers K).zero_mem⟩
  have localEq (v : HeightOneSpectrum (𝓞 K)) :
      a.2 v * x.2 v + b.2 v * y.2 v = 1 := congrArg (fun z : 𝔸[K] => z.2 v) h
  refine ⟨(inf, fin), AdeleRing.isUnit_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro v
    change a.1 v + (if a.1 v = 0 then 1 else 0) * b.1 v ≠ 0
    have e : a.1 v * x.1 v + b.1 v * y.1 v = 1 := congrArg (fun z : 𝔸[K] => z.1 v) h
    by_cases ha : a.1 v = 0
    · rw [ha, zero_mul, zero_add] at e
      simpa [ha] using left_ne_zero_of_mul_eq_one e
    · simp [ha]
  · exact fun v => chooseNonzero Valued.v (localEq v)
  · filter_upwards [a.2.2, b.2.2, x.2.2, y.2.2] with v ha hb hx hy
    exact chooseUnit Valued.v (localEq v) ha hb hx hy

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
