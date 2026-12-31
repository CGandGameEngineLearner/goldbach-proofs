import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.IShift
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup5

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
abbrev Code (r s : ℕ) := Fin r → Fin r → Fin (s+1)
def unpack {s : ℕ} (z : Code r s) (i j : Fin r) : ℕ := (z i j).val
def code (v : Fin r → X d l) (s : ℕ) (σ : Perm (X d l)) : Code r s :=
  fun i j => ⟨J v s σ i j,by unfold J; split <;> simp_all⟩

lemma dconj (P σ : Perm (X d l)) (x : X d l) (n : ℕ) :
    d0 (P * σ * P⁻¹) (P x) n = P (d0 σ x n) := iterate_perm_conj P σ n x

lemma gconj (v : Fin r → X d l) (P σ : Perm (X d l)) (i : Fin r) :
    gap (P ∘ v) (P * σ * P⁻¹) i = gap v σ i := by
  simp only [gap,Function.comp_apply,dconj,P.injective.eq_iff]

lemma jconj (v : Fin r → X d l) (s : ℕ) (P σ : Perm (X d l)) :
    J (P ∘ v) s (P * σ * P⁻¹) = J v s σ := by
  funext i j
  simp only [J,ends,Function.comp_apply,gconj,dconj,P.injective.eq_iff]
  congr 1

lemma rconj (v : Fin r → X d l) (P σ : Perm (X d l)) :
    residual (P ∘ v) (P * σ * P⁻¹) = residual v σ := by
  funext n
  unfold Mark783.residual
  have he (k : ℕ) :
      (∑ x : X d l, if k ≤ len d l (P * σ * P⁻¹) x ∧
        (∀ j : Fin r, ∀ u : Fin (V d l), d0 (P * σ * P⁻¹) x u.val ≠ (P ∘ v) j)
        then (1:ℝ)/len d l (P * σ * P⁻¹) x else 0) =
      (∑ x : X d l, if k ≤ len d l σ x ∧
        (∀ j : Fin r, ∀ u : Fin (V d l), d0 σ x u.val ≠ v j)
        then (1:ℝ)/len d l σ x else 0) := by
    symm
    apply Fintype.sum_equiv P
    intro x
    simp only [len_conj,Function.comp_apply,dconj,ne_eq,P.injective.eq_iff]
  simp only [he]

lemma econj (v : Fin r → X d l) (s : ℕ) (a b : Fin m → Fin r) (τ : Perm (Fin m))
    (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (I : ℝ) (P σ : Perm (X d l)) :
    err (P ∘ v) s a b τ f I (P * σ * P⁻¹) = err v s a b τ f I σ := by
  simp only [err,event,ends,Function.comp_apply,rconj,jconj,gconj,dconj,P.injective.eq_iff]
  congr 3

lemma jstep (v : Fin r → X d l) (s : ℕ) (σ : Perm (X d l)) (z : E d l)
    (h : ∀ i t, t ≤ s → edgeTouches (d0 σ (v i) t) z = false) :
    code v s (σ * step d l z) = code v s σ := by
  have he (i : Fin r) (t : ℕ) (ht : t ≤ s) :
      d0 (σ * step d l z) (v i) t = d0 σ (v i) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [d0_add,d0_add σ (v i),ih (by omega)]
      change σ (step d l z (d0 σ (v i) t)) = σ (d0 σ (v i) t)
      rw [step_apply_of_not_touches (h i t (by omega))]
  have hh (i) : gap v (σ * step d l z) i ≤ s ↔ gap v σ i ≤ s :=
    ⟨fun hi => (gap_agree i (fun t ht => (he i t ht).symm) hi).trans_le hi,
      fun hi => (gap_agree i (he i) hi).trans_le hi⟩
  funext i j
  apply Fin.ext
  change J v s (σ * step d l z) i j = J v s σ i j
  unfold J ends
  simp only [hh]
  by_cases hi : gap v σ i ≤ s
  · rw [gap_agree i (he i) hi,he i _ hi]
    congr 1
  · simp [hi]

lemma jcard (v : Fin r → X d l) (s : ℕ) (σ : Perm (X d l)) :
    (univ.filter (fun z : E d l => code v s (σ * step d l z) ≠ code v s σ)).card ≤
      (r * (s+1)) * (2*d) := by
  let B (p : Fin r × Fin (s+1)) :=
    univ.filter (fun z : E d l => edgeTouches (d0 σ (v p.1) p.2) z = true)
  refine (card_le_card (t := univ.biUnion B) ?_).trans (card_biUnion_le.trans ?_)
  · intro z hz
    by_contra hn
    apply (mem_filter.mp hz).2
    apply jstep
    intro i t ht
    by_contra! hh
    exact hn (mem_biUnion.mpr ⟨(i,⟨t,by omega⟩),mem_univ _,mem_filter.mpr ⟨mem_univ _,by simpa using hh⟩⟩)
  · exact (sum_le_sum (fun p _ => card_edgeTouches_le (d0 σ (v p.1) p.2.val))).trans_eq (by simp)

end
end Mask847
