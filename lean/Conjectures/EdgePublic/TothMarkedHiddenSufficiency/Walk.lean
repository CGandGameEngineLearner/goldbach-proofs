import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Overlap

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

variable {P Q : E d l → ℝ} {f : (ℕ → ℝ) → ℝ}

def walk (P : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :=
  ∑ e, wt (fun _ : Fin n => P) e * f (ranks d l (σ * net d l n e))

lemma walk_le (hp : Prob P) (hf : ∀ x, |f x| ≤ 1) (n : ℕ) (σ : Perm (X d l)) :
    |walk P n f σ| ≤ 1 := prob_abs_le (prob_wt (fun _ => hp)) _ fun _ => hf _

lemma walk_zero (P : E d l → ℝ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :
    walk P 0 f σ = f (ranks d l σ) := by
  simp [walk,wt,net]

lemma walk_succ (P : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :
    walk P (n+1) f σ = ∑ e, P e * walk P n f (σ * step d l e) := by
  unfold walk
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E d l)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change wt _ (Fin.cons e v) * f (ranks d l (σ * net d l (n+1) (Fin.cons e v))) = _
  have hnet : net d l (n+1) (Fin.cons e v) = step d l e * net d l n v := by
    simp [net,List.finRange_succ,Function.comp_def]
  unfold wt
  rw [hnet, ← mul_assoc σ, Fin.prod_univ_succ, Fin.cons_zero, mul_assoc]
  simp only [Fin.cons_succ]

def flat (d l : ℕ) (_ : E d l) : ℝ := 1 / (Fintype.card (E d l):ℝ)

lemma flat_prob (hd : 3 ≤ d) (l : ℕ) : Prob (flat d l) := by
  have hp : 0 < Fintype.card (E d l) := by
    rw [card_E]
    exact Nat.mul_pos (by omega) (V_pos d l)
  refine ⟨fun _ => by unfold flat; positivity,?_⟩
  simp only [flat,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma walk_flat (d l n : ℕ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :
    walk (flat d l) n f σ = edgeAvg d l n (fun e => f (ranks d l (σ * net d l n e))) := by
  unfold edgeAvg walk wt flat
  simp only [prod_const,card_univ,Fintype.card_fin,one_div,inv_pow,← mul_sum]

lemma avg_walk_mul (β : ℝ) (P Q : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) :
    avg d l β (fun σ => walk P n f σ * walk Q n f σ) =
      ∑ e : Fin (n+n) → E d l,
        wt (Fin.append (fun _ : Fin n => P) (fun _ : Fin n => Q)) e *
        avg d l β (fun σ =>
          f (ranks d l (σ * net d l n (e ∘ Fin.castAdd n))) *
          f (ranks d l (σ * net d l n (e ∘ Fin.natAdd n)))) := by
  rw [← (Fin.appendEquiv (α:=E d l) n n).sum_comp,Fintype.sum_prod_type]
  let A := fun (e : Fin n → E d l) σ => f (ranks d l (σ * net d l n e))
  have hg (σ : Perm (X d l)) : walk P n f σ * walk Q n f σ =
      ∑ x, ∑ y, (wt (fun _ => P) x * wt (fun _ => Q) y) * (A x σ * A y σ) := by
    unfold walk
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp only [hg, avg_sum, avg_mul_const]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have h (x y : Fin n → E d l) :
      wt (Fin.append (fun _ : Fin n => P) (fun _ : Fin n => Q)) (Fin.append x y) =
        wt (fun _ => P) x * wt (fun _ => Q) y := by
    unfold wt
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  change _ = wt _ (Fin.append x y) * _
  rw [h]
  simp only [Fin.appendEquiv_apply,Function.comp_def,Fin.append_left,Fin.append_right,A]

end
end Hide801
