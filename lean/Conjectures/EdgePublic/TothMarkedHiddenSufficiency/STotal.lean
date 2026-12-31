import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SCover
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SSingle

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}
open Hide801
set_option maxHeartbeats 450000 in
lemma transfer {d : ℕ} (hd : 3 ≤ d) {β η : ℝ} (hβ : 0 < β) (hh : HitSmall d β)
    (mix : MixClaim d β η)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => num (N l) (e l) (t l) w u A))
    (hp : ∀ l, Usha409.countLaw β ρ (num (N l) (e l) (t l)))
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop)
    {r m : ℕ} (root : ∀ l, Fin r → X d l) (hr : ∀ᶠ l in atTop, Function.Injective (root l))
    {cut : ℕ → ℕ} {a b : Fin m → Fin r} (τ : Perm (Fin m))
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {I : ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Tendsto cut atTop atTop) (hcv : Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0))
    (hf : Continuous (Function.uncurry f)) (hf' : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) (hR : REst m η f I)
    {k : ℕ → ℕ} (u : ∀ l, Fin (k l) → E d l) (A : ∀ l, Fin (k l) → Set ℝ)
    (hA : ∀ l i, MeasurableSet (A l i)) (g : ℕ → W → ℝ) (hg : ∀ l, TestBound (g l))
    (hvis : ∀ l w v, (∀ i,
        num (N l) (e l) (t l) w (u l i) (A l i \ B l (u l i)) =
        num (N l) (e l) (t l) v (u l i) (A l i \ B l (u l i))) →
        J (root l) (cut l) (endp (N l) (e l) w) = J (root l) (cut l) (endp (N l) (e l) v) →
        g l w = g l v) :
    Tendsto (fun l => ∫ w, g l w *
      err (root l) (cut l) a b τ f I (endp (N l) (e l) w) ∂ρ) atTop (𝓝 0) := by
  obtain ⟨D,z,δ,S,P,hz,hδ,hD,hn,he,hs,hp',ht',hsh⟩ :=
    markedInsertion hd hβ N e t ht hm hp B hB hv root
  let Q (l) := endp (N l) (e l)
  have hq (l) : Law β ρ (Q l) := rawLaw (by omega) hβ _ _ _ (ht l) (hm l) (hp l)
  let R (l) (w : W) (i : Fin (k l)) := num (N l) (e l) (t l) w (u l i) (A l i \ B l (u l i))
  have hmR (l) : Measurable (R l) :=
    Measurable.of_eval fun i => hm l _ _ ((hA l i).diff (hB _ _).1)
  refine cover_limit (fun l v => err v (cut l) a b τ f I) hs hq hg he hp' ht' ?_
    (fun l => econj (root l) (cut l) a b τ f I) hr ?_
  · intro l v σ
    simpa only [obs,one_mul] using
      (obs_le (root:=v) (s:=cut l) (a:=a) (b:=b) (τ:=τ) (g:=fun _ => 1)
        hf' hI (by simp) σ)
  intro v hi
  refine tag_limit (root:=root) (τ:=τ) hh mix ha hb hc hcv hf hf' hI hR hs hg hz hδ hD hn
    he hp' R hmR (fun l w y h => hvis l w y (congrFun h)) ?_ v hi
  intro l h hh' hhg H hH
  exact hsh l (k l) (u l) (A l) (hA l) h hh' (fun w y hw => hhg _ _ (funext hw)) H hH

end
end Mask847
