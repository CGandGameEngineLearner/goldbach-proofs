import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroFamily33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroJoint32

noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open Filter Topology MeasureTheory Finset
open scoped ContDiff ComplexConjugate
open GaussianFoundations.Zeros
open Conjectures.Bsd.SeedEc (Env)

variable {e : Env} (H : Family e) {n : ℕ}

/-- Physical-side action of the odd trace. The pole term vanishes. -/
def action (n : ℕ) (φ : ℝ → ℝ) : ℝ :=
  (∫ ξ, (φ ξ:ℂ) * H.a n ξ ∂primeMeasure).re

theorem smooth (hn : Odd n) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Set.Ioi 0) :
    HasSum (fun γ => (H.z n γ:ℝ) * (tilde φ γ).re) (-action H n φ) := by
  have h := Complex.hasSum_re ((H.obeys n hn).eq hφ hk hs)
  simpa [action,Complex.mul_re] using h

/-- A positive-distance correlation may have corners. It suffices to smooth
the physical test and retain a uniform quadratic estimate on its transform. -/
theorem closed (hn : Odd n) (φ : ℕ → ℝ → ℝ) (W : ℝ → ℝ) {L : ℝ}
    (test : ∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧
      tsupport (φ k) ⊆ Set.Ioi 0)
    (conv : ∀ γ, Tendsto (fun k => (tilde (φ k) γ).re) atTop (𝓝 (W γ)))
    (dom : ∃ D : ℝ, ∀ k γ, |(tilde (φ k) γ).re| ≤ D/(1+γ^2))
    (limit : Tendsto (fun k => action H n (φ k)) atTop (𝓝 L)) :
    HasSum (fun γ => (H.z n γ:ℝ) * W γ) (-L) := by
  obtain ⟨D,hD⟩ := dom
  let f (k : ℕ) (γ : ℝ) := (H.z n γ:ℝ) * (tilde (φ k) γ).re
  let g (γ : ℝ) := (H.z n γ:ℝ) * W γ
  let b (γ : ℝ) := (H.z n γ:ℝ) / (1+γ^2) * D
  have hb : Summable b := (H.obeys n hn).summable.mul_right D
  have hfg (γ : ℝ) : Tendsto (fun k => f k γ) atTop (𝓝 (g γ)) :=
    (conv γ).const_mul _
  have hf (k : ℕ) (γ : ℝ) : ‖f k γ‖ ≤ b γ := by
    unfold f b
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hD k γ) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hg : Summable g :=
    hb.of_norm_bounded fun γ => le_of_tendsto (hfg γ).norm (Eventually.of_forall fun k => hf k γ)
  have lim := tendsto_tsum_of_dominated_convergence hb hfg (Eventually.of_forall hf)
  have he (k : ℕ) : ∑' γ, f k γ = -action H n (φ k) :=
    (smooth H hn (test k).1 (test k).2.1 (test k).2.2).tsum_eq
  have eq : ∑' γ, g γ = -L :=
    tendsto_nhds_unique lim (limit.neg.congr (fun k => (he k).symm))
  exact eq ▸ hg.hasSum

/-- A correlation's real transform is invariant under reversal. -/
lemma reverse (u v : ℂ) : (u * conj v).re = (v * conj u).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

variable {α : Type*} (b : Finset α) (F : α → ℝ → ℂ)

def Matches (x y : ℝ → ℂ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ φ : ℕ → ℝ → ℝ,
    (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ Set.Ioi 0) ∧
    (∀ γ, Tendsto (fun k => (tilde (φ k) γ).re) atTop (𝓝 (x γ * conj (y γ)).re)) ∧
    (∃ D : ℝ, ∀ k γ, |(tilde (φ k) γ).re| ≤ D/(1+γ^2)) ∧
    Tendsto (fun k => action H n (φ k)) atTop (𝓝 L)

theorem physical (hn : Odd n) (A : α → α → ℝ)
    (matchPair : ∀ p ∈ b.offDiag, Matches H (F p.1) (F p.2) (A p.1 p.2) n)
    {E L : ℝ} (account : (∑ p ∈ b.offDiag, A p.1 p.2) = L - E) :
    HasSum (fun γ => (H.z n γ:ℝ) * cross b F γ) (E - L) := by
  have pair (p : α × α) (hp : p ∈ b.offDiag) :
      HasSum (fun γ => (H.z n γ:ℝ) * (F p.1 γ * conj (F p.2 γ)).re) (-A p.1 p.2) := by
    obtain ⟨φ,ht,hc,hd,hl⟩ := matchPair p hp
    exact closed H hn φ _ ht hc hd hl
  have h := hasSum_sum (s := b.offDiag) pair
  rw [sum_neg_distrib,account,neg_sub] at h
  simpa only [cross,mul_sum] using h

end FlipHarm.Conductor.ZeroSquare
end
