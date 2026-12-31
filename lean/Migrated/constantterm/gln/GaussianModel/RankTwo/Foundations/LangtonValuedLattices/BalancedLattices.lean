-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {M J Y : K.Mod ι} {R : K.Sub ι} {A : P → K.Sub ι} {m : P → ℝ}
  {k θ Θ η η' Λ : ℝ}

namespace Weight

variable (w : Weight P)

theorem lengthDeficit_vanish_le (Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (o : θ ≤ Θ) (h : ∀ z, m z ≤ Θ) (p : 0 < θ := by positivity)
    (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) : w.lengthDeficit Λ M (vanish M A m) ≤ Θ * w.deficitAt θ Λ M A := by
  have := p.trans_le o
  grw [← w.deficitAt_anti o Λ M A, w.mul_deficitAt Θ Λ M A]
  exact w.lengthDeficit_mono le_rfl fun z => vanish_le_vanish (h z)

theorem mul_exponent_le (Λ : ℝ) (A : P → K.Sub ι) (o : θ ≤ Θ) (i : twist Θ M ≤ J) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : Λ * w.lenShare (fun z => J ⊔ sub (A z)) M ≤ len M J + Θ * w.deficitAt θ Λ M A :=
  sub_le_iff_le_add'.1 ((w.gain_le Λ A i).trans (w.lengthDeficit_vanish_le Λ M A o fun _ => le_rfl))

variable {w}

theorem balanced_iff (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within) :
    w.Balanced θ η Λ M A ↔ w.deficitAt θ Λ M A ≤ η * (Λ * w.share A (span M)) := by
  rw [Balanced, w.deficitAt_eq θ Λ M A]; constructor <;> intro <;> linarith

theorem Balanced.mono (h : w.Balanced θ η Λ M A) (o : θ ≤ Θ) (e : η ≤ η') (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : w.Balanced Θ η' Λ M A := by
  have := w.share_nonneg A (span M)
  grw [Balanced, ← e, ← w.hullAt_mono o (le_refl Λ) M A]; exact h

@[simp] theorem balanced_twist : w.Balanced θ η Λ (twist k M) A ↔ w.Balanced θ η Λ M A := by simp [Balanced]

@[simp] theorem balanced_move {g} : w.Balanced θ η Λ (move g M) (fun z => perm g (A z)) ↔ w.Balanced θ η Λ M A := by simp [Balanced]

end Weight
end RankTwoForms
