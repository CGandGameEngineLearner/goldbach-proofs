import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PMove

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




open History726 Hide801
open Equiv (swap)
variable {h a s n R : ℕ} {root : Fin r → X d l} {z : X d l} {t : BoxInj d l p k}
  {e : Fin h → E d l} {w : Fin n → E d l} {i : Fin h} {M : List (Fin h)}

lemma p_tail (hg : GoodH d l p k R a h z t e n w) (hi : i ∉ M) :
    steps e (i :: M) = steps e M * step d l (e i) := by
  change step d l (e i) * steps e M = _
  rw [step_eq_swap_ends]
  apply p_comm
  · apply steps_fix
    intro j hj
    obtain ⟨h₁,h₂,_⟩ := hg.2.2.1 i j (by rintro rfl; contradiction) 0 (Nat.zero_le _)
    exact ⟨h₁,h₂⟩
  · apply steps_fix
    intro j hj
    exact (hg.2.2.1 i j (by rintro rfl; contradiction) 0 (Nat.zero_le _)).2.2

lemma p_remove (hg : GoodH d l p k R a h z t e n w)
    (hguard : PGuard root e a s (net d l n w) (shiftedCut t z) (shiftedCut_injective t z))
    (hi : i ∉ M) (hne : ¬ isEffEdge d l a (net d l n w) (e i)) (π : Perm (Fin k)) :
    let α := net d l n w * liftPerm _ (shiftedCut_injective t z) π
    PClose root (α * steps e (i :: M)) (α * steps e M) ((a:ℝ) / V d l) := by
  intro α
  rw [p_tail hg hi,← mul_assoc]
  apply p_ineff hne
  · rintro x (hx|hx) v j hj
    · simpa only [hx,sep_F] using hguard.2.1 v (sepIdx i false) j hj
    · simpa only [hx,sep_T] using hguard.2.1 v (sepIdx i true) j hj
  · intro x hx j hj
    apply p_walk
    intro u hu
    constructor
    · apply steps_fix
      intro b hb
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hg.2.2.1 i b (by rintro rfl; contradiction) u (hu.le.trans hj)
      rcases hx with rfl|rfl
      · exact ⟨h₁,h₂⟩
      · exact ⟨h₃,h₄⟩
    · rintro ⟨b,hb⟩
      obtain ⟨h₁,h₂⟩ := hg.2.1 i u (hu.le.trans hj) b
      rcases hx with rfl|rfl
      · exact h₁ hb.symm
      · exact h₂ hb.symm

lemma p_relocate (hg : GoodH d l p k R a h z t e n w)
    (hguard : PGuard root e a s (net d l n w) (shiftedCut t z) (shiftedCut_injective t z))
    (hi : i ∉ M) {x y : Fin k}
    (hx : (e i).1 ∈ inArc (net d l n w) _ (shiftedCut_injective t z) x)
    (hy : edgeEnd2 (e i) ∈ inArc (net d l n w) _ (shiftedCut_injective t z) y)
    (π : Perm (Fin k)) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    PClose root (σ * liftPerm T hT π * steps e (i :: M))
      (σ * liftPerm T hT (π * swap x y) * steps e M) (2 * size σ T hT) := by
  intro σ T hT
  rw [p_tail hg hi,← mul_assoc,step_eq_swap_ends]
  have hf (j : Fin k)
      (hj : (e i).1 ∈ inArc σ T hT j ∨ edgeEnd2 (e i) ∈ inArc σ T hT j) :
      ∀ b ∈ inArc σ T hT j, steps e M b = b := by
    intro b hb
    apply steps_fix
    intro u hu
    have nh := hg.2.2.2.2 i u (by rintro rfl; contradiction) j
    exact ⟨fun he => nh ⟨hj,.inl (he ▸ hb)⟩,fun he => nh ⟨hj,.inr (he ▸ hb)⟩⟩
  exact p_move π hx hy (hf x (.inl hx)) (hf y (.inr hy))
    (fun ⟨v,hv⟩ => hguard.1 v x ⟨i,.inl hx⟩ hv)
    (fun ⟨v,hv⟩ => hguard.1 v y ⟨i,.inr hy⟩ hv)

lemma p_peel (hg : GoodH d l p k R a h z t e n w)
    (hguard : PGuard root e a s (net d l n w) (shiftedCut t z) (shiftedCut_injective t z))
    {P : Fin h → Bool} (hP : ∀ i, P i = true ↔ isEffEdge d l a (net d l n w) (e i))
    {x y : Fin h → Fin k}
    (hx : ∀ i, P i = true → (e i).1 ∈ inArc (net d l n w) _ (shiftedCut_injective t z) (x i))
    (hy : ∀ i, P i = true → edgeEnd2 (e i) ∈ inArc (net d l n w) _ (shiftedCut_injective t z) (y i))
    (hd : M.Nodup) (π : Perm (Fin k)) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let ρ := ((M.filter P).map fun i => swap (x i) (y i)).prod
    PClose root (σ * liftPerm T hT π * steps e M)
      (σ * liftPerm T hT (π * ρ)) (4 * (M.length:ℝ) * (size σ T hT + (a:ℝ) / V d l)) := by
  intro σ T hT
  have hs : 0 ≤ size σ T hT := Real.sqrt_nonneg _
  have ha : 0 ≤ (a:ℝ) / V d l := by positivity
  induction M generalizing π with
  | nil =>
    simpa [steps] using PClose.ident root (σ * liftPerm T hT π)
  | cons i M ih =>
    obtain ⟨hi,hM⟩ := List.nodup_cons.mp hd
    simp only [List.filter_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases hb : P i = true
    · simp only [hb,↓reduceIte,List.map_cons,List.prod_cons,← mul_assoc π]
      exact ((p_relocate hg hguard hi (hx i hb) (hy i hb) π).chain
        (ih hM (π * swap (x i) (y i)))).mono (by dsimp only [σ,T,hT] at *; linarith)
    · simp only [hb]
      exact ((p_remove hg hguard hi (fun hh => hb ((hP i).mpr hh)) π).chain
        (ih hM π)).mono (by linarith)

end
end Mask847
