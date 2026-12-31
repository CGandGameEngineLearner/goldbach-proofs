import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup7
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup4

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

lemma card_shift {α : Type} {s t : Fintype α} {n : ℕ}
    (h : @Fintype.card α s = n) : @Fintype.card α t = n := by
  rw [Subsingleton.elim t s]
  exact h

def manyAvg {ι : Type} [Fintype ι] {m : ℕ}
    (F : ∀ c : ι → Fin (m+1), BOrd c → Perm (Fin (N c)) → ℝ) :=
  (1 / ((m+Fintype.card ι).factorial:ℝ)) *
    (∑ c : ι → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Perm (Fin (N c)), F c o ρ)

lemma sum_shift {α : Type} {s t : Fintype α} {f g : α → ℝ}
    (h : ∀ x, f x = g x) :
    (∑ x ∈ @Finset.univ α s, f x) = ∑ x ∈ @Finset.univ α t, g x := by
  rw [Subsingleton.elim t s]
  exact sum_congr rfl fun x _ => h x

lemma many_special {start : Fin m → Fin k}
    (F : ∀ c : U start → Fin (m+1), BOrd c → Perm (Fin (N c)) → ℝ) :
    (1 / ((m+Fintype.card (U start)).factorial:ℝ)) *
      (∑ c : U start → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Perm (Fin (N c)), F c o ρ) =
    manyAvg F := by
  unfold manyAvg
  apply congrArg ((1 / ((m+Fintype.card (U start)).factorial:ℝ)) * ·)
  apply sum_shift
  intro c
  apply sum_shift
  intro o
  rfl

end
end Mark783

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

lemma final_bound {x y ε L M z u a b : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (ha : a ≤ M*z + b) {w : ℝ} (hw : w ≤ z) (he : x = y)
    (hy : |y| ≤ 2*ε+L*(2*z+u+a+(M+10)*w)) :
    |x| ≤ 2*ε+L*((2*M+12)*z+u+b) := by
  rw [he]
  refine hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hL))
  linarith only [ha, mul_le_mul_of_nonneg_left hw (show 0 ≤ M+10 by positivity)]

theorem safe_unif {d l r m k : ℕ}
    {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {S P : Θ → ℕ → ℝ} (hU : Measurable S) (hP : Measurable P)
    (hu : ∀ θ i, 0 < S θ i ∧ S θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, S θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = S θ (e i) * ∏ j ∈ Finset.range (e i), (1-S θ j))
    {η : ℝ} (hη : 0 ≤ η) (ht : η ≤ 1)
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1)
    {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) (hm : ModTest f ε L)
    {root : Fin r → X d l} (hroot : Function.Injective root)
    {a b : Fin m → Fin r} (ha : Function.Injective a) (hb' : Function.Injective b)
    {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T)
    (h : Safe root cut σ T) (he : event root cut a b σ) (τ : Perm (Fin m)) :
    let ideal := (∫ r, ∫ θ, f (fun i => η*q r i.castSucc)
          (fun j => η*q r (Fin.last m)*P θ j) ∂ν ∂κ) / (m.factorial:ℝ)
    |unifK k (fun π => err root cut a b τ f ideal (σ * liftPerm T hT π))| ≤
      2*ε + L * ((2*(m:ℝ)+12) * Real.sqrt (∑ j, (segWeight σ T hT j)^2) +
        maxUncut σ T + |cutMass σ T hT - η|) := by
  intro ideal
  obtain ⟨start,stop,hs',ht',hr,H⟩ := geom hroot ha hb' hT h he
  have card := colorCard (U start) hq hs hM
  have eenc := encoded_err hT h he τ f ideal start stop hs' ht' hr (card_shift card)
     (fun c γ o ρ => (H c γ o ρ).1 τ)
  let w := fun i : U start => segWeight σ T hT i.val
  let Z := Real.sqrt (∑ i, (segWeight σ T hT i)^2)
  let p (c : U start → Fin (m+1)) (o : BOrd c) (ρ : Perm (Fin (N c))) :=
    rejoin σ T hT (encode start stop hs' ht' hr c τ o ρ)
  let x (c : U start → Fin (m+1)) (o : BOrd c) (ρ : Perm (Fin (N c))) (i : Fin m) :=
    (gap root (p c o ρ) (a i) : ℝ) / V d l
  let y (c : U start → Fin (m+1)) (o : BOrd c) (ρ : Perm (Fin (N c))) :=
    residual root (p c o ρ)
  obtain ⟨hw,hw1,hw2,hw3⟩ := weight_data σ T hT hs' η
  have hfX (c : U start → Fin (m+1)) (o : BOrd c) (ρ : Perm (Fin (N c))) (i : Fin m) :
      x c o ρ i ∈ Set.Icc (0:ℝ) 1 := gap_mem root (p c o ρ) (a i)
  have hfY (c : U start → Fin (m+1)) (o : BOrd c) (ρ : Perm (Fin (N c))) (j : ℕ) :
      y c o ρ j ∈ Set.Icc (0:ℝ) 1 := residual_mem root (p c o ρ) j
  have hest := colorEstimate (ι:=U start) (m:=m) (κ:=κ) (q:=q) (ν:=ν) (P:=P) (η:=η) (f:=f) (ε:=ε) (L:=L) (B:=2*Z) (R:=maxUncut σ T) hq hs hM hU hP hu hlaw hp hη ht hf hb hε hL hm w hw hw1
    (show 0 ≤ 2*Z from mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (by unfold maxUncut; positivity) x y hfX hfY
    (fun c o ρ => (H c τ o ρ).2.1) (fun c o ρ => (H c τ o ρ).2.2)
  have ee : unifK k (fun π => err root cut a b τ f ideal (σ * liftPerm T hT π)) =
      manyAvg (fun (c : U start → Fin (m+1)) o ρ => f (x c o ρ) (y c o ρ)) - ideal :=
    eenc.trans (congrArg (· - ideal)
      (many_special (start:=start) (fun c o ρ => f (x c o ρ) (y c o ρ))))
  exact final_bound hL (Nat.cast_nonneg (α:=ℝ) m) hw2 hw3 ee hest

end
end Mark783
