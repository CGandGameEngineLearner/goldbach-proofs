import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Window
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Pois
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Mark

noncomputable section
open TothPTL MeasureTheory
open Classical
namespace Loop8

lemma match_visits {d : ℕ} {D : Set (Y d)} {β : ℝ} (S : Finset (Lat d))
    (hS : ∀ x, x ∈ S ↔ HeatSpace.shrink β x ∈ D) (a : ℕ × (ℚ → Lat d)) :
    TothPTL.hitsB S a = LoopObs.visits D a.1 (fun q => HeatSpace.shrink β (a.2 q)) := by
  unfold hitsB LoopObs.visits
  exact congrArg Finset.card (Finset.filter_congr fun i _ => hS (a.2 i))

private lemma obs_clip {d : ℕ} (D : Set (Y d)) (F : ℕ → Paths d → ℝ)
    (k : ℕ) (p : Paths d) :
    LoopObs.obs D (mark F) k (LoopObs.clamped k p) = LoopObs.obs D (mark F) k p := by
  have hv : LoopObs.visits D k (LoopObs.clamped k p) = LoopObs.visits D k p := by
    unfold LoopObs.visits
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    have he : (i:ℚ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    simp only [LoopObs.clamped,max_eq_right (Nat.cast_nonneg _),min_eq_right he]
  unfold LoopObs.obs mark
  rw [hv]
  unfold LoopObs.clamped
  rw [score_clip]

private lemma obs_dose {d : ℕ} {D : Set (Y d)} {β : ℝ} (S : Finset (Lat d))
    (hS : ∀ x, x ∈ S ↔ HeatSpace.shrink β x ∈ D) (F : ℕ → Paths d → ℝ)
    (R : RWData d) (x : Lat d) (ξ : R.Ξ) (n : ℕ) :
    PTLStep.dose R β S (fun a => PTLStep.loss (label F β a)) x n ξ =
    if LoopMix.jumpAt R.N x ξ ((↑(n+1:ℕ):ℝ)*β) = x then
      LoopObs.obs D (mark F) (n+1)
        (fun q => HeatSpace.shrink β (LoopMix.jumpAt R.N x ξ ((q:ℝ)*β))) else 0 := by
  let p := fun q : ℚ => HeatSpace.shrink β (LoopMix.jumpAt R.N x ξ ((q:ℝ)*β))
  have he : (fun q => HeatSpace.shrink β ((recYR R β ξ x (n+1)).2 q)) =
      LoopObs.clamped (n+1) p := by
    funext q
    simp only [LoopObs.clamped,p,recYR,Rat.cast_min,Rat.cast_max,Rat.cast_natCast,Rat.cast_zero]
    rfl
  have hret : LoopMix.jumpAt R.N x ξ ((↑(n+1:ℕ):ℝ)*β) =
      rwPos R x ξ (((n:ℝ)+1)*β) := by rw [Nat.cast_add,Nat.cast_one]; rfl
  rw [PTLStep.dose,hret,match_visits S hS]
  split_ifs
  · change LoopObs.obs D (mark F) (n+1)
      (fun q => HeatSpace.shrink β ((recYR R β ξ x (n+1)).2 q)) = _
    rw [he]
    exact obs_clip D F (n+1) p
  · exact rfl

theorem transpose_walk {d : ℕ} (hd : 3 ≤ d) {D : Set (Y d)}
    (F : ℕ → Paths d → ℝ) (hF : ∀ k, Measurable (F k))
    (hr : ∀ k p, F k p ∈ Set.Icc (0:ℝ) 1) {β : ℝ} (hβ : 1 ≤ β)
    (R : RWData d) (S : Finset (Lat d)) (hS : ∀ x, x ∈ S ↔ HeatSpace.shrink β x ∈ D) :
    PTLStep.walk R β S (fun a => PTLStep.loss (label F β a)) =
    ∑' n : ℕ, LoopMix.lattice D (mark F) (n+1) β R.ν R.N := by
  have hm : Measurable (fun a => PTLStep.loss (label F β a)) :=
    measurable_const.sub (label_meas F hF β).neg.exp
  have hp (a : ℕ × (ℚ → Lat d)) : PTLStep.loss (label F β a) ∈ Set.Icc (0:ℝ) 1 :=
    PTLStep.loss_bounds (score_mem F a.1 (hr a.1) _).1
  unfold PTLStep.walk
  rw [← Summable.tsum_finsetSum fun x _ => PTLStep.dose_summ hd hβ R S hm hp x]
  refine tsum_congr fun n => ?_
  rw [LoopMix.lattice,tsum_eq_sum (s := S) (fun x hx => ite_eq_right (mt (hS x).mpr hx))]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [ite_eq_left ((hS x).mp hx)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => obs_dose S hS F R x ξ n)

end Loop8
end
