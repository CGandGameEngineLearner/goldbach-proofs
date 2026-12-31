import Conjectures.EdgePublic.TothHiddenClockThreshold.InsSelect
import Conjectures.EdgePublic.TothHiddenClockThreshold.InsFixed
namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

theorem insertion {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => num (N l) (e l) (t l) w u A))
    (hp : ∀ l, Usha409.countLaw β ρ (num (N l) (e l) (t l)))
    (havg : ∀ l (F : Perm (X d l) → ℝ),
      (∫ w, F (endp (N l) (e l) w) ∂ρ) = avg d l β F)
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop)
    (k : ℕ → ℕ) (u : ∀ l, Fin (k l) → E d l) (A : ∀ l, Fin (k l) → Set ℝ)
    (hA : ∀ l i, MeasurableSet (A l i))
    (g : ℕ → W → ℝ) (hg : ∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1)
    (hvis : ∀ l w v, (∀ i,
      num (N l) (e l) (t l) w (u l i) (A l i \ B l (u l i)) =
      num (N l) (e l) (t l) v (u l i) (A l i \ B l (u l i))) → g l w = g l v) :
    ∃ (D : ∀ l, E d l → ℝ) (b δ : ℕ → ℝ) (S : ∀ l, W → Perm (X d l)),
      Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ l i, 0 ≤ D l i ∧ D l i ≤ b l) ∧
      (∀ l, ∑ i, D l i = 1) ∧
      (∀ l w, ranks d l (S l w) = ranks d l (endp (N l) (e l) w)) ∧
      (∀ l (F : Perm (X d l) → ℝ), Measurable (fun w => F (S l w)) ∧
        (∫ w, F (S l w) ∂ρ) = avg d l β F) ∧
      ∀ l (F : Perm (X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
        |(∫ w, g l w * F (S l w) ∂ρ) -
         (∫ w, g l w * (∑ i, D l i * F (S l w * step d l i)) ∂ρ)| ≤ δ l
    := by
  refine ins_select hd hβ N e t ht hm havg B hB hv g hg ?_
  intro l s r H hs hr hs' hH hH'
  exact ins_fixed hd hβ (N l) (e l) (t l) (ht l) (hm l) (hp l) (havg l)
    (B l) (hB l) (k l) (u l) (A l) (hA l) (g l) (hg l) (hvis l)
    hs hr hs' hH hH'

end
end Hide801
