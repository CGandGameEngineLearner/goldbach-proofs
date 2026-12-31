import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Diffuse

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

variable {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {S : W → Perm (X d l)} {g : W → ℝ} {D : E d l → ℝ}

def Law (β : ℝ) (ρ : Measure W) (S : W → Perm (X d l)) : Prop :=
  ∀ F : Perm (X d l) → ℝ, Measurable (fun w => F (S w)) ∧
    (∫ w, F (S w) ∂ρ) = avg d l β F

def weigh (ρ : Measure W) (S : W → Perm (X d l)) (g : W → ℝ) (F : Perm (X d l) → ℝ) :=
  ∫ w, g w * F (S w) ∂ρ

def TestBound (g : W → ℝ) := Measurable g ∧ ∀ w, |g w| ≤ 1

def Shift (ρ : Measure W) (S : W → Perm (X d l)) (g : W → ℝ) (D : E d l → ℝ)
    (δ : ℝ) :=
  ∀ F : Perm (X d l) → ℝ, (∀ σ, |F σ| ≤ 1) →
    |weigh ρ S g F - weigh ρ S g (fun σ => ∑ i, D i * F (σ * step d l i))| ≤ δ

lemma test_mul {F : Perm (X d l) → ℝ} (hg : TestBound g)
    (h : ∀ σ, |F σ| ≤ 1) (w : W) : |g w * F (S w)| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2 _)).trans (h _)

lemma test_int (hs : Law β ρ S) (hg : TestBound g) {F : Perm (X d l) → ℝ}
    (h : ∀ σ, |F σ| ≤ 1) : Integrable (fun w => g w * F (S w)) ρ :=
  Integrable.of_bound (hg.1.mul (hs F).1).aestronglyMeasurable 1
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (test_mul hg h w))

lemma weigh_le {F : Perm (X d l) → ℝ} (hg : TestBound g)
    (h : ∀ σ, |F σ| ≤ 1) : |weigh ρ S g F| ≤ 1 := by
  unfold weigh
  rw [← Real.norm_eq_abs]
  have hpt : ∀ᵐ w ∂ρ, ‖g w * F (S w)‖ ≤ 1 :=
    ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (test_mul hg h w)
  simpa using norm_integral_le_of_norm_le_const hpt

lemma weigh_sub (hs : Law β ρ S) (hg : TestBound g) {F G : Perm (X d l) → ℝ}
    (hF : ∀ σ, |F σ| ≤ 1) (hG : ∀ σ, |G σ| ≤ 1) :
    weigh ρ S g (fun σ => F σ - G σ) = weigh ρ S g F - weigh ρ S g G := by
  simp only [weigh,mul_sub]
  exact integral_sub (test_int hs hg hF) (test_int hs hg hG)

lemma weigh_cs (hβ : 0 ≤ β) (hs : Law β ρ S) (hg : TestBound g)
    (F : Perm (X d l) → ℝ) (hF : ∀ σ, |F σ| ≤ 2) :
    |weigh ρ S g F| ≤ Real.sqrt (avg d l β (fun σ => F σ ^ 2)) := by
  have hi : Integrable (fun w => |F (S w)|) ρ :=
    Integrable.of_bound (hs F).1.abs.aestronglyMeasurable 2 (ae_of_all _ fun w => by
      simpa [Real.norm_eq_abs] using hF (S w))
  have h : |weigh ρ S g F| ≤ ∫ w, |F (S w)| ∂ρ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hi (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg.2 _))
  refine h.trans ?_
  rw [(hs (fun σ => |F σ|)).2]
  have hcs := avg_cs_sq d l hβ (fun σ => |F σ|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, avg_const] at hcs
  exact Real.le_sqrt_of_sq_le hcs

lemma weigh_diff (hβ : 0 ≤ β) (hs : Law β ρ S) (hg : TestBound g)
    {F G : Perm (X d l) → ℝ} (hF : ∀ σ, |F σ| ≤ 1) (hG : ∀ σ, |G σ| ≤ 1) :
    |weigh ρ S g F - weigh ρ S g G| ≤ Real.sqrt (avg d l β (fun σ => (F σ - G σ)^2)) := by
  rw [← weigh_sub hs hg hF hG]
  exact weigh_cs hβ hs hg _ fun σ => (abs_sub _ _).trans
    ((add_le_add (hF _) (hG _)).trans (by norm_num))

omit [IsProbabilityMeasure ρ] in
lemma iterate_shift {δ : ℝ} (hi : Shift ρ S g D δ) (hp : Prob D)
    {f : (ℕ → ℝ) → ℝ} (hf : bl f) (n : ℕ) :
    |weigh ρ S g (fun σ => f (ranks d l σ)) - weigh ρ S g (walk D n f)| ≤ n * δ := by
  induction n with
  | zero => simp only [show walk D 0 f = _ from funext (walk_zero D f),sub_self,abs_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    have h : |weigh ρ S g (walk D n f) - weigh ρ S g (walk D (n+1) f)| ≤ δ := by
      rw [show walk D (n+1) f = _ from funext (walk_succ D n f)]
      exact hi _ (walk_le hp hf.1 n)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih h)

end
end Hide801
