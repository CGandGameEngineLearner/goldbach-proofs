import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PPeel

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




/-
Adapted indexing argument from WindowCouplingPrep.lean by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: estimate the marked observable via a pathwise transport of both
active and inactive physical transpositions, preserving the short trajectories.
-/

open History726 Hide801

lemma PGuard.restrict {a s h j : ℕ} {root : Fin r → X d l} {σ : Perm (X d l)}
    {T : Fin k → X d l} {hT : Function.Injective T} {e : Fin h → E d l}
    (hg : PGuard root e a s σ T hT) (ι : Fin j → Fin h) :
    PGuard root (e ∘ ι) a s σ T hT := by
  refine ⟨?_,?_,?_⟩
  · rintro i x ⟨v,hv⟩
    exact hg.1 i x ⟨ι v,hv⟩
  · intro i u v hv
    obtain ⟨b,c,rfl⟩ := sep_cases u
    cases c
    · simpa only [sep_F,Function.comp_apply] using hg.2.1 i (sepIdx (ι b) false) v hv
    · simpa only [sep_T,Function.comp_apply] using hg.2.1 i (sepIdx (ι b) true) v hv
  · intro i u v hv
    obtain ⟨b,c,rfl⟩ := sep_cases u
    cases c
    · simpa only [sep_F,Function.comp_apply] using hg.2.2 i (sepIdx (ι b) false) v hv
    · simpa only [sep_T,Function.comp_apply] using hg.2.2 i (sepIdx (ι b) true) v hv

lemma PGuard.event_iff {a s h : ℕ} {root : Fin r → X d l} {σ : Perm (X d l)}
    {T : Fin k → X d l} {hT : Function.Injective T} {e : Fin h → E d l}
    (hg : PGuard root e a s σ T hT) (hs : Safe root s σ T)
    (u v : Fin m → Fin r) (π ρ : Perm (Fin k)) :
    event root s u v (σ * liftPerm T hT π * net d l h e) ↔
      event root s u v (σ * liftPerm T hT ρ) := by
  refine Iff.trans (p_event_iff ?_) (safe_event hT hs u v ρ).symm
  intro i n hn
  apply p_walk
  intro j hj
  have hn' := hj.le.trans hn
  refine ⟨steps_fix (M:=List.finRange h) ?_,hs.1 i _ hn'⟩
  intro b _
  exact ⟨by simpa only [sep_F] using hg.2.2 i (sepIdx b false) j hn',
    by simpa only [sep_T] using hg.2.2 i (sepIdx b true) j hn'⟩

theorem p_single {d l r m k p h n R a s : ℕ}
    (hk : 1 ≤ k) (_hR : 8 ≤ R) {z : X d l} {t : BoxInj d l p k}
    {e : Fin h → E d l} {w : Fin n → E d l} (_hsep : PairSep d l R h e)
    (hgood : GoodH d l p k R a h z t e n w)
    {root : Fin r → X d l}
    (hguard : PGuard root e a s (net d l n w) (shiftedCut t z) (shiftedCut_injective t z))
    (hsafe : Safe root s (net d l n w) (shiftedCut t z))
    (u v : Fin m → Fin r) (γ : Perm (Fin m))
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    {I ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) (hmod : ModTest f ε L) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let F := err root s u v γ f I
    let F' := fun π => F (σ * liftPerm T hT π)
    let N := ballEffCount d l R a h e n w
    ∃ x y : Fin N → Fin k, Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i ≠ y j) ∧
      (∀ i, owned σ T hT e (x i) ∧ owned σ T hT e (y i)) ∧
      ∀ π, |F ((σ * liftPerm T hT π) * net d l h e) - F' (π * sw x y)| ≤
        ε + L * (4 * (h:ℝ) * (size σ T hT + (a:ℝ) / V d l)) := by
  intro σ T hT F F' N
  let P (i : Fin h) : Bool :=
    decide (isEffBallList d l a (e i) (subseqIn (edgeBall d l R (e i).1) n w))
  have hP (i : Fin h) : P i = true ↔ isEffEdge d l a σ (e i) :=
    decide_eq_true_iff.trans (hgood.1 i).symm
  have he (i : Fin h) : ∃ x y : Fin k, P i = true →
      (e i).1 ∈ inArc σ T hT x ∧ edgeEnd2 (e i) ∈ inArc σ T hT y := by
    by_cases hi : P i = true
    · obtain ⟨⟨x,hx⟩,⟨y,hy⟩,_⟩ := hgood.2.2.2.1 i ((hP i).mp hi)
      exact ⟨x,y,fun _ => ⟨hx,hy⟩⟩
    exact ⟨⟨0,hk⟩,⟨0,hk⟩,fun hh => (hi hh).elim⟩
  choose x y hxy using he
  let Ls := (List.finRange h).filter P
  have hnd : Ls.Nodup := (List.nodup_finRange h).filter _
  have hlen : Ls.length = N := by
    rw [← List.toFinset_card_of_nodup hnd]
    unfold N ballEffCount
    congr 1
    ext i
    simp [Ls,P]
  let idx (i : Fin N) : Fin h := Ls.get (i.cast hlen.symm)
  have hi : Function.Injective idx := fun i j hij => by
    have hh := List.nodup_iff_injective_get.mp hnd hij
    exact Fin.ext (by simpa using congrArg Fin.val hh)
  have hidx (i : Fin N) : P (idx i) = true :=
    (List.mem_filter.mp (List.get_mem Ls (i.cast hlen.symm))).2
  let Xs := x ∘ idx
  let Ys := y ∘ idx
  have hx (i : Fin N) : (e (idx i)).1 ∈ inArc σ T hT (Xs i) := (hxy _ (hidx i)).1
  have hy (i : Fin N) : edgeEnd2 (e (idx i)) ∈ inArc σ T hT (Ys i) := (hxy _ (hidx i)).2
  refine ⟨Xs,Ys,?_,?_,?_,fun i => ⟨⟨idx i,.inl (hx i)⟩,⟨idx i,.inr (hy i)⟩⟩,?_⟩
  · intro i j heq
    by_contra hn
    exact hgood.2.2.2.2 _ _ (hi.ne hn) (Xs i) ⟨.inl (hx i),.inl (heq ▸ hx j)⟩
  · intro i j heq
    by_contra hn
    exact hgood.2.2.2.2 _ _ (hi.ne hn) (Ys i) ⟨.inr (hy i),.inr (heq ▸ hy j)⟩
  · intro i j heq
    by_cases hn : i = j
    · subst j
      exact (hgood.2.2.2.1 _ ((hP _).mp (hidx i))).2.2 (Xs i) ⟨hx i,heq ▸ hy i⟩
    exact hgood.2.2.2.2 _ _ (hi.ne hn) (Xs i) ⟨.inl (hx i),.inr (heq ▸ hy j)⟩
  intro π
  have hl : Ls = (List.finRange N).map idx := by
    apply List.ext_get (by simp [hlen])
    intro i h₁ h₂
    simp [idx]
  have hp : (Ls.map fun i => Equiv.swap (x i) (y i)).prod = sw Xs Ys := by
    rw [hl,List.map_map]
    rfl
  have hc := p_peel hgood hguard hP (x:=x) (y:=y)
    (fun i h => (hxy i h).1) (fun i h => (hxy i h).2) (List.nodup_finRange h) π
  dsimp only at hc
  rw [hp,List.length_finRange] at hc
  exact hc.diff (by unfold size; positivity) (hguard.event_iff hsafe u v π _) γ I hε hL hmod

end
end Mask847
