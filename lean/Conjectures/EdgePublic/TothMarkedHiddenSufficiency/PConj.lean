import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PSlide
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PError
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup1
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
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}



-- imports PConj
lemma p_nmarked {d l r k : ℕ} (root : Fin r → X d l) (σ : Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) :
    (Finset.univ.filter (Marked root σ T hT)).card ≤ r := by
  let s := Finset.univ.filter (Marked root σ T hT)
  have h : ∀ j : ↥s, ∃ i, root i ∈ inArc σ T hT j.val :=
    fun j => (mem_filter.mp j.property).2
  choose f hf using h
  have hfi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (inArc_disjoint σ T hT hn) (hf i) (hij.symm ▸ hf j)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ hfi

open Equiv (swap)

lemma rejoin_swap (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (π : Perm (Fin k)) (x y : Fin k) :
    rejoin σ T hT (π * swap x y) = rejoin σ T hT π * swap (T x) (T y) := by
  unfold rejoin
  rw [← mul_assoc, liftPerm_mul hT _ (swap x y),liftPerm_swap,mul_assoc]

lemma p_rejoin {root : Fin r → X d l} {σ : Perm (X d l)}
    {T : Fin k → X d l} (hT : Function.Injective T)
    {x y : Fin k} (hx : ¬ Marked root σ T hT x) (hy : ¬ Marked root σ T hT y)
    (π : Perm (Fin k)) :
    PClose root (rejoin σ T hT (swap x y * π)) (rejoin σ T hT (π * swap x y))
      (2 * size σ T hT) := by
  have clear (a : Fin k) (ha : ¬ Marked root σ T hT a) :
      Clear root (rejoin σ T hT π) (T (π⁻¹ a)) (T a) (inLen σ T hT a) := by
    simpa using (clear_arc (π:=π) (j:=π⁻¹ a) (root:=root) (σ:=σ) (hT:=hT) (by simpa))
  have cx := clear x hx
  have cy := clear y hy
  have H := slide_both (rejoin σ T hT π) (T (π⁻¹ x)) (T (π⁻¹ y))
    (inLen σ T hT x) (inLen σ T hT y) (root:=root)
    (fun i j hj hj' => cx.2 j hj hj' i) (fun i j hj hj' => cy.2 j hj hj' i)
  rw [cx.1,cy.1] at H
  rw [Equiv.swap_mul_eq_mul_swap,rejoin_swap,rejoin_swap,two_mul]
  exact H.mono (add_le_add (seg_sqrt σ T hT x) (seg_sqrt σ T hT y))

lemma p_conj {d l r k m s : ℕ} {root : Fin r → X d l} {σ : Perm (X d l)}
    {T : Fin k → X d l} (hT : Function.Injective T) (hs : Safe root s σ T)
    (u v : Fin m → Fin r) (γ : Perm (Fin m)) {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (I : ℝ) {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) (hmod : ModTest f ε L)
    {x y : Fin k} (hx : ¬ Marked root σ T hT x) (hy : ¬ Marked root σ T hT y)
    (π : Perm (Fin k)) :
    let S := segPerm σ T hT
    let F := fun π => err root s u v γ f I (σ * liftPerm T hT (S⁻¹ * π))
    |F (Equiv.swap x y * π * Equiv.swap x y) - F π| ≤ ε + L * (2 * size σ T hT) := by
  have H := p_rejoin hT hx hy (π * swap x y)
  rw [← mul_assoc, Equiv.mul_swap_mul_self x y π] at H
  exact H.diff (by unfold size; positivity)
    ((safe_event hT hs u v _).trans (safe_event hT hs u v _).symm) γ I hε hL hmod

end
end Mask847
