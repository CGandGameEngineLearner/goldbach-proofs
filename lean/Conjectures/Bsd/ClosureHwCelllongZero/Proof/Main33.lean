import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Corr33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroPrime33

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedEc (Env)
open Conjectures.Bsd.SeedTests.Window Finset

variable {ι : Type*} (P : Palette) (a : ι → Style) (M : ℕ) (f : Vertex P ι → ℝ)
  (s : Finset ι) (x m : ι → ℝ) (σ : ι → Bool) (t : ℝ) (S : Set Nat.Primes)

lemma signed_pair33 (p : ι × ι) :
    signed m σ (front x p) * signed m σ (back x p) =
      m p.1 * m p.2 * mark true (σ p.1) (σ p.2) := by
  by_cases h : x p.1 < x p.2 <;> cases h₁ : σ p.1 <;> cases h₂ : σ p.2 <;>
    simp [signed,front,back,h,h₁,h₂,mark] <;> ring

lemma main_eq33 (e : Env) (n : ℕ) :
    arithmetic P a M s x m σ t S e.θ e.flip f n =
      ∑ p ∈ s.offDiag, FlipHarm.Conductor.ZeroSquare.main e n S
        (x (back x p)-x (front x p)) (signal P a M f x m σ (front x p) (back x p)) := by
  unfold arithmetic
  refine sum_congr rfl fun p _ => ?_
  unfold present FlipHarm.Conductor.ZeroSquare.main
  refine sum_congr rfl fun q _ => ?_
  rw [signal,signed_pair33,corr_shift P a M f (front x p) (back x p) x t q]
  unfold localMass
  ring

lemma signal_window33 (i j : ι) (ξ : ℝ) (h : 1 < |x j - x i - ξ|) :
    signal P a M f x m σ i j ξ = 0 := by
  have hw : width = 1/10 := rfl
  have hh : ξ - (x j - x i) < -width ∨ width < ξ - (x j - x i) := by
    by_contra! hbad
    exact h.not_ge (abs_le.mpr ⟨by linarith [hbad.1,hbad.2],by linarith [hbad.1,hbad.2]⟩)
  rw [signal,corr_zero P a M f i j hh,mul_zero]

end ShortPhase.TileLift
end
