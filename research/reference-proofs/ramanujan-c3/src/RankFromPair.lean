import RootReflection
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

namespace Pair
variable (p : Pair T a)

theorem diagonal_mul (z w : Kˣ) : p.diagonal (z*w) = p.diagonal z * p.diagonal w := by
  apply T.injective
  rw [map_mul,p.diagonal_spec,p.diagonal_spec,p.diagonal_spec,← map_mul]
  congr 1
  apply mul_right_cancel (b := flip 1)
  rw [mul_assoc,scale_flip,scale_flip,scale_flip,mul_one,mul_one]

include p in
theorem realizes : ∃ w ∈ J, ∃ f : SplitPoints r K → SplitPoints r K,
      (∀ t, w * T.t t * w⁻¹ = T.t (f t)) ∧ (∀ t, wtEval a (f t) = (wtEval a t)⁻¹) ∧
      (∀ t, wtEval a t = 1 → f t = t) := by
  refine ⟨p.ρ (flip 1),p.flip_inside 1,fun t => t / p.diagonal (wtEval a t),p.reflect,?_,?_⟩
  · intro t
    have h (x y : SplitPoints r K) : wtEval a (x/y) = wtEval a x / wtEval a y := by
      simp [wtEval,div_zpow,Finset.prod_div_distrib]
    rw [h,p.diagonal_weight]
    rw [pow_two,div_eq_mul_inv,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  · intro t h
    simp only [h,p.diagonal_one,div_one]
end Pair

def RootPairs : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (m d : ℕ)
    (A : Subgroup (GLPoints m k)), GeomReductive A → ∀ (S : TorusChart d A) (b : Weight d),
    Positive S A b → Nonempty (Pair S b)

theorem rank_one (h : RootPairs) : WeylLift.RankOne := by
  intro k _ _ m d A hr S b hb
  obtain ⟨p⟩ := h k m d A hr S b hb
  exact p.realizes
