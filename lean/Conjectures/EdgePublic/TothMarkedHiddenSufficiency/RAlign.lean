import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RFirst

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

variable {σ : Perm (X d l)} {S : Fin p → X d l} {T : Fin k → X d l} {x y z : X d l}
  {i j : Fin k} {n a b : ℕ} {hT : Function.Injective T}

lemma Trace.tail (h : Trace σ S x z a) (e : d0 σ x b = y) (le : b ≤ a) :
    Trace σ S y z (a-b) := by
  refine ⟨by rw [← e,← d0_add,Nat.add_sub_of_le le,h.1],?_⟩
  intro t ht
  rw [← e,← d0_add]
  exact h.2 _ (by omega)

lemma Trace.pass_of_ne (ι : Fin p ↪ Fin k) (hn : Trace σ (T ∘ ι) x y n)
    (hx : Trace σ T x (T i) a) (hy : Trace σ T y (T j) b)
    (hT : Function.Injective T) (hne : i ≠ j) : Pass σ (T ∘ ι) (T i) (T j) := by
  have hl : a < n := lt_of_not_ge fun h => hne ((hx.tail hn.1 h).index hy hT)
  exact (hn.cat (hy.restrict ι)).portion hx.1 (by omega)

lemma Reached.full {ι : Fin p ↪ Fin k} (h : Reached σ (T ∘ ι) x) : Reached σ T x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨ι a,ha⟩

lemma aligned_reached {hT' : Function.Injective S} (h : Aligned σ S hT' x y) :
    Reached σ S x ∧ Reached σ S y := by
  obtain ⟨i,hi,hj⟩ := h
  exact ⟨(mem_reached _).mpr ⟨i,hi⟩,(mem_reached _).mpr ⟨i,hj⟩⟩

lemma aligned_pass (ι : Fin p ↪ Fin k) (hx : x ∈ inArc σ T hT i) (hy : y ∈ inArc σ T hT j)
    (hne : i ≠ j) (h : Aligned σ (T ∘ ι) (hT.comp ι.injective) x y) :
    Pass σ (T ∘ ι) (T i) (T j) ∨ Pass σ (T ∘ ι) (T j) (T i) := by
  obtain ⟨a,ha⟩ := arc_trace hx
  obtain ⟨b,hb⟩ := arc_trace hy
  obtain ⟨c,hcx,hcy⟩ := h
  obtain ⟨u,hu⟩ := arc_trace hcx
  obtain ⟨v,hv⟩ := arc_trace hcy
  rcases le_total v u with e|e
  · exact Or.inl ((hu.prev hv e).pass_of_ne ι ha hb hT hne)
  · exact Or.inr ((hv.prev hu e).pass_of_ne ι hb ha hT hne.symm)

lemma aligned_bound (hp : 1 ≤ p) (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) (x y : X d l) :
    unifK k (fun π => Sign (Aligned (σ * liftPerm T hT π) (T ∘ ι) (hT.comp ι.injective) x y)) ≤
      Sign (Aligned σ T hT x y) + 2 / p := by
  let A (π : Perm (Fin k)) := Aligned (σ * liftPerm T hT π) (T ∘ ι) (hT.comp ι.injective) x y
  by_cases he : ∃ π, A π
  · obtain ⟨π,hπ⟩ := he
    obtain ⟨hx,hy⟩ := aligned_reached hπ
    obtain ⟨i,hi⟩ := (mem_reached hT).mp ((lift_reached hT π).mp hx.full)
    obtain ⟨j,hj⟩ := (mem_reached hT).mp ((lift_reached hT π).mp hy.full)
    by_cases e : i = j
    · subst j
      rw [sign_yes (show Aligned σ T hT x y from ⟨i,hi,hj⟩)]
      refine (unifK_mono (g:=fun _ => 1) ?_).trans ?_
      · intro q; unfold Sign; split <;> norm_num
      rw [unifK_const]; exact le_add_of_nonneg_right (by positivity)
    let P (i j : Fin k) (q : Perm (Fin k)) :=
      Pass (σ * liftPerm T hT q) (T ∘ ι) (T i) (T j)
    have hb (q : Perm (Fin k)) : Sign (A q) ≤ Sign (P i j q) + Sign (P j i q) := by
      by_cases hq : A q
      · rcases aligned_pass ι ((lift_arc_iff q).mpr hi) ((lift_arc_iff q).mpr hj) e hq with h|h
        · rw [sign_yes hq,sign_yes (show P i j q from h)]
          exact le_add_of_nonneg_right (sign_nn _)
        · rw [sign_yes hq,sign_yes (show P j i q from h)]
          exact le_add_of_nonneg_left (sign_nn _)
      rw [sign_no hq]; exact add_nonneg (sign_nn _) (sign_nn _)
    refine (unifK_mono hb).trans ?_
    rw [unifK_add]
    refine (add_le_add (pass_bound hp σ hT ι i (T j)) (pass_bound hp σ hT ι j (T i))).trans ?_
    rw [← add_div,show (1:ℝ)+1=2 by norm_num]; exact le_add_of_nonneg_left (sign_nn _)
  push Not at he
  change unifK k (fun π => Sign (A π)) ≤ _
  simp only [sign_no (he _),unifK_const]
  exact add_nonneg (sign_nn _) (by positivity)

end
end Mask847
