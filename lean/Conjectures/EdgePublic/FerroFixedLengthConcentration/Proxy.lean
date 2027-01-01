import Conjectures.EdgePublic.FerroFixedLengthConcentration.Price
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Pattern

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical
variable {l D : ℕ}

def localMean (s : ℝ) (k : ℕ) (u : Spins l D) (x : X l) :=
  mix (chance s u) (fun b => long k (sorted b) x)

lemma local_bound {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (u : Spins l D) (x : X l) :
    |localMean s k u x| ≤ 1 := by
  unfold localMean
  exact mix_bound (chance_unit hs u) (fun b => by unfold long; split <;> simp)

lemma finite_window (D k : ℕ) :
    ∃ B : Finset Z, ∀ (l : ℕ) (s : ℝ) (u v : Spins l D) (x : X l),
      (∀ i : T D, ∀ z ∈ B, u i (x + md l z) = v i (x + md l z)) →
      localMean s k u x = localMean s k v x := by
  obtain ⟨B,hB⟩ := sorted_local D k
  refine ⟨halo B,fun l s u v x h => ?_⟩
  exact window_local B x s (fun b => long k (sorted b) x) (hB l x) u v h

lemma price_local (s : ℝ) (k : ℕ) (a : X l → ℝ) (u : Spins l D) :
    mix (chance s u) (fun b => score k a (sorted b)) = ∑ x, a x * localMean s k u x := by
  simp only [localMean,mix,score,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end FTOD.FLC
