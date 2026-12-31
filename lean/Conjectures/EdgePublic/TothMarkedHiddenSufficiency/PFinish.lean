import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RPairLimit
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.KLift
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PPhysH

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}



open Hide801

theorem mid_limit {d r m : ℕ} (hd : 3 ≤ d) {β M P c : ℝ} (hβ : 0 ≤ β)
    (hh : HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : Tendsto a atTop atTop) (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hR : ∀ᶠ l in atTop, 8 ≤ R l) (hfit : ∀ᶠ l in atTop, 1 + (a l+1) * K l < R l)
    (hball : Tendsto (fun l => hopLoss d (R l) (K l) β) atTop (𝓝 0))
    {W : ℕ → ℝ} (hw : Tendsto (fun l => ((4*R l+1:ℕ):ℝ)^d * W l) atTop (𝓝 0))
    (hW : ∀ l, 0 ≤ W l) {D : ∀ l, E d l → ℝ} (hD : ∀ l, Prob (D l))
    (hDW : ∀ l e, D l e ≤ W l)
    (root : ∀ l, Fin r → X d l) (u v : Fin m → Fin r) (γ : Perm (Fin m))
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {I : ℝ} (hc : Continuous (Function.uncurry f))
    (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) (h : ℕ) :
    let F := fun l => err (root l) (a l) u v γ f I
    Tendsto (fun l => avg d l β (fun σ => (halfPhys (D l) h (F l) σ)^2) -
      halfCut β (a l) (D l) h (F l)) atTop (𝓝 0) := by
  intro F
  apply mix_diff_limit β a hD h F
  intro i j
  exact r_pair_limit hd hβ hh sp ha ha' hR hfit hball hw hW
    (root:=root) (F:=F) (fun l σ => p_err_two hf hI (root l) u v γ σ)
    (i:=i) (j:=j) (h:=i+j) rfl (Klift_all rfl root a R u v γ hc hf hI)
    (D:=fun l _ => D l) (fun l _ => hD l) (fun l _ => hDW l)

end
end Mask847
