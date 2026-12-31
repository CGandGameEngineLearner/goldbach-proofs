import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Pole

namespace LanglandsBCKit.GlobalInterfaces

/-! Only one test needs a local factor with nonzero limit. A nonzero
residue may be detected by a different test. This avoids imposing a
nonvanishing hypothesis on every local zeta integral. -/

noncomputable section
namespace LanglandsBCGlobal.Pole

open Filter Topology

variable {T : Type*} {L : ℂ → ℂ} {r : T → ℂ}

theorem approach : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (Complex.continuous_ofReal.continuousWithinAt
    (s := Set.Ioi 1) (x := 1)).tendsto, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact show (t : ℂ) ≠ 1 by exact_mod_cast (ne_of_gt (show 1 < t from ht))

structure Limits (L : ℂ → ℂ) (r : T → ℂ) (factor : T → ℝ → ℂ) (value : T → ℂ) : Prop where
  continuation : MeromorphicAt L 1
  limit : ∀ t, Tendsto (factor t) (𝓝[>] 1) (𝓝 (value t))
  unit : ∃ t, value t ≠ 0
  regularized : ∀ t, Tendsto (fun s : ℝ => ((s : ℂ) - 1) * (L s * factor t s))
    (𝓝[>] 1) (𝓝 (r t))

def Family (L : ℂ → ℂ) (r : T → ℂ) :=
  {z : (T → ℝ → ℂ) × (T → ℂ) // Limits L r z.1 z.2}

namespace Family

variable (P : Family L r)

abbrev factor : T → ℝ → ℂ := P.1.1
abbrev value : T → ℂ := P.1.2

include P in
theorem continuation : MeromorphicAt L 1 := P.2.continuation

theorem limit (t : T) : Tendsto (P.factor t) (𝓝[>] 1) (𝓝 (P.value t)) := P.2.limit t

theorem unit : ∃ t, P.value t ≠ 0 := P.2.unit

theorem regularized (t : T) : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * (L s * P.factor t s))
    (𝓝[>] 1) (𝓝 (r t)) := P.2.regularized t

theorem proportional (t u : T) : r t * P.value u = r u * P.value t := by
  apply tendsto_nhds_unique ((P.regularized t).mul (P.limit u))
  apply ((P.regularized u).mul (P.limit t)).congr'
  exact Eventually.of_forall fun s => by
    simp only [mul_assoc, mul_comm (P.factor u s) (P.factor t s)]

include P in
theorem detect : Simple L ↔ ∃ t, r t ≠ 0 := by
  obtain ⟨u, hu⟩ := P.unit
  rw [simpleIff P.continuation approach (P.limit u) hu (P.regularized u)]
  refine ⟨fun h => ⟨u, h⟩, ?_⟩
  rintro ⟨t, ht⟩ h
  have e := P.proportional t u
  rw [h, zero_mul] at e
  exact mul_ne_zero ht hu e

include P in
theorem atMostSimple : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  obtain ⟨u, hu⟩ := P.unit
  have h : Tendsto (fun s : ℝ => (L * step) s) (𝓝[>] 1) (𝓝 (r u / P.value u)) := by
    apply ((P.regularized u).div (P.limit u) hu).congr'
    filter_upwards [(P.limit u).eventually (isOpen_ne.mem_nhds hu)] with s hs
    change ((s : ℂ) - 1) * (L s * P.factor u s) / P.factor u s = L s * ((s : ℂ) - 1)
    rw [← mul_assoc, mul_div_cancel_right₀ _ hs, mul_comm]
  have hn := nonnegativeOfLimit (L := L * step) approach h
  rw [meromorphicOrderAt_mul P.continuation stepAnalytic.meromorphicAt, stepOrder] at hn
  apply (WithTop.add_le_add_iff_right (by simp : (1 : WithTop ℤ) ≠ ⊤)).mp
  convert hn using 1
  rw [← WithTop.coe_one, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]

end Family
end LanglandsBCGlobal.Pole
end

end LanglandsBCKit.GlobalInterfaces
