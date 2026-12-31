import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Walk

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

variable {W ε B : ℝ} {R : ℕ} {P Q : E d l → ℝ} {f : (ℕ → ℝ) → ℝ}

lemma sep_weighted {p : Fin n → E d l → ℝ} (hp : ∀ i, Prob (p i))
    (hW : 0 ≤ W) (hw : ∀ i u, p i u ≤ W) (hB : |B| ≤ 1)
    (he : 0 ≤ ε) (A : (Fin n → E d l) → ℝ) (ha : ∀ e, |A e| ≤ 1)
    (hs : ∀ e, PairSep d l R n e → |A e - B| ≤ ε) :
    |(∑ e, wt p e * A e) - B| ≤ ε + 2 * thin d n R W := by
  have hprob := prob_wt hp
  have hpt (e) : |A e - B| ≤ ε + 2*(if PairSep d l R n e then (0:ℝ) else 1) := by
    split
    · simpa using hs e (by assumption)
    · refine (abs_sub _ _).trans ((add_le_add (ha e) hB).trans ?_)
      linarith only [he]
  have hEq : (∑ e, wt p e * A e) - B = ∑ e, wt p e * (A e - B) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hprob.2,one_mul]
  rw [hEq]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun e _ => (abs_mul _ _).trans_le ((congrArg
    (fun z => z * |A e - B|) (abs_of_nonneg (hprob.1 e))).trans_le
      (mul_le_mul_of_nonneg_left (hpt e) (hprob.1 e)))).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hprob.2,one_mul,mul_left_comm _ (2:ℝ),← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bad_le hp hW hw) (by norm_num))

def PairOK (d l : ℕ) (β : ℝ) (n R : ℕ) (f : (ℕ → ℝ) → ℝ) (B ε : ℝ) :=
  ∀ x y : Fin n → E d l, PairSep d l R (n+n) (Fin.append x y) →
    |avg d l β (fun σ => f (ranks d l (σ * net d l n x)) *
      f (ranks d l (σ * net d l n y))) - B| ≤ ε

lemma walk_pair (hβ : 0 ≤ β) (hW : 0 ≤ W) (hp : Prob P) (hq : Prob Q)
    (hw : ∀ e, P e ≤ W) (hv : ∀ e, Q e ≤ W)
    (hB : |B| ≤ 1) (he : 0 ≤ ε) (hf : ∀ x, |f x| ≤ 1)
    (hs : PairOK d l β n R f B ε) :
    |avg d l β (fun σ => walk P n f σ * walk Q n f σ) - B| ≤
      ε + 2 * thin d (n+n) R W := by
  let p := Fin.append (fun _ : Fin n => P) (fun _ : Fin n => Q)
  have pp (i) : Prob (p i) ∧ ∀ e, p i e ≤ W := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [p,Fin.append_left] using And.intro hp hw
    · simpa only [p,Fin.append_right] using And.intro hq hv
  rw [avg_walk_mul]
  apply sep_weighted (p:=p) (fun i => (pp i).1) hW (fun i => (pp i).2) hB he
  · intro e
    refine (avg_abs_le _ _ hβ _).trans (avg_le_const _ _ _ _ hβ _ fun σ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf _)
  · intro e
    obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv (α:=E d l) n n).surjective e
    intro hh
    simp only [Fin.appendEquiv_apply,Function.comp_def,Fin.append_left,Fin.append_right]
    exact hs x y hh

lemma walk_sq (hβ : 0 ≤ β) (hW : 0 ≤ W) (hp : Prob P) (hq : Prob Q)
    (hw : ∀ e, P e ≤ W) (hv : ∀ e, Q e ≤ W)
    (hB : |B| ≤ 1) (he : 0 ≤ ε) (hf : ∀ x, |f x| ≤ 1)
    (hs : PairOK d l β n R f B ε) :
    avg d l β (fun σ => (walk P n f σ - walk Q n f σ)^2) ≤
      4*(ε + 2 * thin d (n+n) R W) := by
  have h₁ := (abs_le.mp (walk_pair hβ hW hp hp hw hw hB he hf hs)).2
  have h₂ := (abs_le.mp (walk_pair hβ hW hp hq hw hv hB he hf hs)).1
  have h₃ := (abs_le.mp (walk_pair hβ hW hq hq hv hv hB he hf hs)).2
  have h (x y : ℝ) : (x-y)^2 = x*x - 2*(x*y) + y*y := by ring
  simp only [h,avg_add,avg_sub,avg_mul_const]
  linarith only [h₁,h₂,h₃]

end
end Hide801
