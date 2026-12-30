import Conjectures.EdgePublic.TothMarkedLongGaps.Weight
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorCard

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

def branchPay {root : Fin r → X d l}
    {a b : Fin m → Fin r} (τ : Perm (Fin m))
    (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ)
    (σ : Perm (X d l)) :=
  if ∀ i, ends root σ (a i) (b (τ i)) then
    f (fun i => (gap root σ (a i):ℝ)/V d l) (residual root σ) else 0

lemma encoded_err {root : Fin r → X d l} {a b : Fin m → Fin r}
    {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T)
    (h : Safe root cut σ T) (he : event root cut a b σ) (τ : Perm (Fin m))
    (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (ideal : ℝ)
    (start stop : Fin m → Fin k) (hs : Function.Injective start) (ht : Function.Injective stop)
    (hr : Set.range start = Set.range stop)
    (hcard : Fintype.card (BData (U start) m) = (m + Fintype.card (U start)).factorial)
    (hh : ∀ (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c))),
      let π := encode start stop hs ht hr c γ o ρ
      let σ' := rejoin σ T hT π
      (∀ i, ends root σ' (a i) (b (τ i))) ↔ γ = τ) :
    unifK k (fun π => err root cut a b τ f ideal (σ * liftPerm T hT π)) =
    (1 / ((m + Fintype.card (U start)).factorial:ℝ)) *
      (∑ c : U start → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Perm (Fin (N c)),
        let σ' := rejoin σ T hT (encode start stop hs ht hr c τ o ρ)
        f (fun i => (gap root σ' (a i):ℝ)/V d l) (residual root σ')) - ideal := by
  let A (π : Perm (Fin k)) := branchPay (root:=root) (a:=a) (b:=b) τ f (rejoin σ T hT π)
  have eq : unifK k (fun π => err root cut a b τ f ideal (σ * liftPerm T hT π)) =
      unifK k A - ideal := by
    rw [← unifK_mul_left k (segPerm σ T hT)⁻¹]
    have hpt (π : Perm (Fin k)) :
        err root cut a b τ f ideal (rejoin σ T hT π) = A π - ideal := by
      unfold err
      exact ite_eq_left ((safe_event hT h a b ((segPerm σ T hT)⁻¹ * π)).mpr he)
    change unifK k (fun π => err root cut a b τ f ideal (rejoin σ T hT π)) = _
    simp_rw [hpt]
    rw [unifK_sub, unifK_const]
  rw [eq,unif_encode start stop hs ht hr hcard A]
  apply congrArg (fun z : ℝ => 1 / ((m+Fintype.card (U start)).factorial:ℝ) * z - ideal)
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single τ]
  · apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro ρ _
    exact ite_eq_left ((hh c τ o ρ).mpr rfl)
  · intro γ _ hγ
    apply sum_eq_zero
    intro o _
    apply sum_eq_zero
    intro ρ _
    exact ite_eq_right (fun hx => hγ ((hh c γ o ρ).mp hx))
  · simp

end
end Mark783
