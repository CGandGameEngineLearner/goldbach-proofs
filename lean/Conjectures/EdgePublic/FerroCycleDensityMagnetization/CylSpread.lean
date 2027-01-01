import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylSites
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylEngine

noncomputable section
namespace FTOD.CD
open Filter Finset Equiv Clock
open scoped Classical Topology

variable {ι : Type} {l : ℕ} {β : ℝ}

def actTuple (e : Link) (y : ι → Z) : ι → Z := swap e.1 (nextZ e) ∘ y

private lemma expand_deriv (β : ℝ) (f : (ι → X l) → ℝ) (y : ι → Z) (p : List (Z × Z))
    (t : ℝ) :
    deriv (flow β f y p) t =
      ∑ e : Edge l, (bridge β (fun x a =>
        f (x ∘ (tau l e ∘ md l ∘ y)) * weight 0 (a*x*(tau l e*perm l p))) t -
        bridge β (fun x a =>
        f (x ∘ md l ∘ y) * weight 0 (a*x*(perm l p*tau l e))) t) := by
  rw [flow,(bridge_deriv _ _ _).deriv]
  refine sum_congr rfl fun e _ => congrArg₂ (· - ·) ?_ ?_
  · refine congrArg (fun K => bridge β K t) (funext fun x => funext fun a => ?_)
    simp only [mul_assoc]
    rfl
  · refine congrArg (fun K => bridge β K t) (funext fun x => funext fun a => ?_)
    rw [mul_assoc (tau l e) a,mul_assoc (tau l e) (a*x),rotate (tau l e),mul_assoc]

variable [Fintype ι]

theorem local_flow (β : ℝ) (y : ι → Z) (p : List (Z × Z)) :
    ∀ᶠ l in atTop, ∀ f : (ι → X l) → ℝ,
      deriv (flow β f y p) = fun t => ∑ e ∈ links y p,
        (flow β f (actTuple e y) (stepPair e::p) t -
          flow β f y (p ++ [stepPair e]) t) := by
  filter_upwards [cloud_inj (sites y p),
    (links y p).eventually_all.mpr (fun e _ => act_md e y)] with l hinj hact f
  ext t
  change Set.InjOn (track l) (links y p) at hinj
  rw [expand_deriv,← sum_subset (subset_univ ((links y p).image (track l))) (by
    intro e _ he
    obtain ⟨h1,h2⟩ := miss_both y p he
    simp only [h1,h2,sub_self]),sum_image hinj]
  refine sum_congr rfl fun e he => ?_
  have hpre : perm l (stepPair e::p) = tau l (track l e)*perm l p := by
    simp [perm,stepPair,tau_track]
  have hpost : perm l (p ++ [stepPair e]) = perm l p*tau l (track l e) := by
    simp [perm,stepPair,tau_track]
  simp only [flow,hpre,hpost,hact e he,actTuple]

theorem flow_iter (β : ℝ) (y : ι → Z) (p : List (Z × Z)) (n : ℕ) :
    ∀ᶠ l in atTop, ∀ (f : (ι → X l) → ℝ) (t : ℝ),
      iteratedDeriv (n+1) (flow β f y p) t = ∑ e ∈ links y p,
        (iteratedDeriv n (flow β f (actTuple e y) (stepPair e::p)) t -
          iteratedDeriv n (flow β f y (p ++ [stepPair e])) t) := by
  filter_upwards [local_flow β y p] with l hl f t
  rw [iteratedDeriv_succ',hl,iteratedDeriv_fun_sum]
  · exact sum_congr rfl fun e _ => iteratedDeriv_sub
      (bridge_smooth _ _ _).contDiffAt (bridge_smooth _ _ _).contDiffAt
  · exact fun _ _ => ((bridge_smooth _ _ _).sub (bridge_smooth _ _ _)).contDiffAt

def cylCost (d j n : ℕ) : ℝ :=
  (2:ℝ)^j * 48^n * ((d+j+n).factorial : ℝ) / (d+j).factorial

private lemma cost_step (d j n : ℕ) : cylCost d j (n+1) =
    (12 * ((d:ℝ)+j+1)) * (cylCost d (j+1) n + cylCost d (j+1) n) := by
  rw [cylCost,cylCost,show d+(j+1)+n = d+j+(n+1) by omega,
    ← Nat.add_assoc d j 1,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_add,pow_succ,pow_succ]
  field_simp
  ring

theorem flow_iter_bound (hb : 0 < β) (y : ι → Z) (p : List (Z × Z)) (n : ℕ) :
    ∀ᶠ l in atTop, ∀ f : (ι → X l) → ℝ, (∀ v, |f v| ≤ 1) → ∀ t ∈ Set.Icc 0 (β/2),
      |iteratedDeriv n (flow β f y p) t| ≤ cylCost (Fintype.card ι) p.length n := by
  induction n generalizing y p with
  | zero =>
    refine Eventually.of_forall fun l f hf t ht => ?_
    rw [iteratedDeriv_zero,cylCost,Nat.add_zero,pow_zero,mul_one,
      mul_div_cancel_right₀ _ (by positivity)]
    exact flow_bound hb ht hf y p
  | succ n ih =>
    filter_upwards [flow_iter β y p n,
      (links y p).eventually_all.mpr (fun e _ => ih (actTuple e y) (stepPair e::p)),
      (links y p).eventually_all.mpr (fun e _ => ih y (p ++ [stepPair e]))]
      with l h h₁ h₂ f hf t ht
    let c := cylCost (Fintype.card ι) (p.length+1) n
    have hc : 0 ≤ c := by unfold c cylCost; positivity
    rw [h f t,cost_step]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g:=fun _ => c+c) fun e he => ?_).trans ?_
    · apply (abs_sub _ _).trans
      apply add_le_add
      · exact h₁ e he f hf t ht
      · simpa only [List.length_append,List.length_cons,List.length_nil] using h₂ e he f hf t ht
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast links_card y p) (add_nonneg hc hc)

theorem flow_iter_limit (β t : ℝ) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (f : ∀ l, (ι → X (v l)) → ℝ)
    (h : ∀ (y : ι → Z) (p : List (Z × Z)), ∃ a : ℝ,
      Tendsto (fun l => flow β (f l) y p t) atTop (𝓝 a))
    (y : ι → Z) (p : List (Z × Z)) (n : ℕ) :
    ∃ a : ℝ, Tendsto (fun l => iteratedDeriv n (flow β (f l) y p) t) atTop (𝓝 a) := by
  induction n generalizing y p with
  | zero => simpa only [iteratedDeriv_zero] using h y p
  | succ n ih =>
    choose a ha using ih
    refine ⟨∑ e ∈ links y p, (a (actTuple e y) (stepPair e::p) - a y (p ++ [stepPair e])), ?_⟩
    refine (tendsto_finsetSum (links y p) (fun e _ =>
      (ha (actTuple e y) (stepPair e::p)).sub (ha y (p ++ [stepPair e])))).congr' ?_
    filter_upwards [hv.eventually (flow_iter β y p n)] with l hl
    exact (hl (f l) t).symm

end FTOD.CD
