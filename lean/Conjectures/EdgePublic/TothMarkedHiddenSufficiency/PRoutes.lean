import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup1
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup6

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




variable {σ τ : Perm (X d l)} {S : Finset (X d l)} {x y : X d l}

def leg (σ : Perm (X d l)) (x y : X d l) (A : X d l → Prop) : Prop :=
  ∃ n : ℕ, 0 < n ∧ d0 σ x n = y ∧ ∀ j, 0 < j → j < n → A (d0 σ x j)

def route (S : Finset (X d l)) (σ τ : Perm (X d l)) : Prop :=
  ∀ x ∉ S, ∃ y ∉ S, leg σ x y (· ∈ S) ∧ leg τ x y (· ∈ S)

lemma route.symm (h : route S σ τ) : route S τ σ := by
  intro x hx
  obtain ⟨y,hy,ha,hb⟩ := h _ hx
  exact ⟨y,hy,hb,ha⟩

lemma leg_one {A : X d l → Prop} (he : σ x = y) : leg σ x y A :=
  ⟨1,one_pos,he,fun j h h' => by omega⟩

lemma leg.cat {z : X d l} {A : X d l → Prop}
    (h : leg σ x y A) (ha : A y) (h' : leg σ y z A) : leg σ x z A := by
  obtain ⟨n,hn,he,hb⟩ := h
  obtain ⟨m,hm,hf,hc⟩ := h'
  refine ⟨n+m,by omega,by rw [d0_add,he,hf],?_⟩
  intro j hj hj'
  rcases lt_trichotomy j n with hl|hl|hl
  · exact hb _ hj hl
  · rwa [hl,he]
  · rw [show j = n+(j-n) by omega,d0_add,he]
    exact hc _ (by omega) (by omega)

lemma route.transfer (h : route S σ τ) (hx : x ∉ S) (hy : y ∉ S)
    {A : X d l → Prop} (ha : ∀ z ∈ S, A z) (he : leg σ x y A) : leg τ x y A := by
  obtain ⟨n,hn,he,hb⟩ := he
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨z,hz,⟨m,hm,hmz,hm'⟩,⟨p,hp,hpz,hp'⟩⟩ := h x hx
    have hmA : leg τ x z A := ⟨p,hp,hpz,fun i hi hi' => ha _ (hp' i hi hi')⟩
    rcases lt_trichotomy m n with hl|hl|hl
    · have hAz : A z := hmz ▸ hb _ hm hl
      apply hmA.cat hAz
      refine ih (n-m) (by omega) hz (by omega) ?_ ?_
      · rw [← hmz,← d0_add,show m+(n-m)=n by omega,he]
      · intro i hi hi'
        rw [← hmz,← d0_add]
        exact hb _ (by omega) (by omega)
    · rw [← hmz,hl,he] at hmA
      exact hmA
    · exact False.elim (hy (he ▸ hm' n hn hl))

lemma route.cycle (h : route S σ τ) (hx : x ∉ S) (hy : y ∉ S) :
    y ∈ cycleFinset σ x → y ∈ cycleFinset τ x := by
  intro hh
  obtain ⟨n,hn⟩ := (mem_cycleFinset_iff_exists_iterate σ x y).mp hh
  by_cases hn' : n = 0
  · subst n
    exact hn ▸ self_mem_cycleFinset τ x
  have H : leg σ x y (fun _ => True) := ⟨n,Nat.pos_of_ne_zero hn',hn,by simp⟩
  obtain ⟨m,_,hm,_⟩ := h.transfer hx hy (by simp) H
  exact (mem_cycleFinset_iff_exists_iterate τ x y).mpr ⟨m,hm⟩

lemma route.erase (h : route S σ τ) (hx : x ∉ S) :
    cycleFinset σ x \ S = cycleFinset τ x \ S := by
  apply Finset.ext; intro y
  simp only [Finset.mem_sdiff]
  exact ⟨fun hy => ⟨h.cycle hx hy.2 hy.1,hy.2⟩,fun hy => ⟨h.symm.cycle hx hy.2 hy.1,hy.2⟩⟩

lemma route.card (h : route S σ τ) (hx : x ∉ S) :
    (cycleFinset σ x).card ≤ (cycleFinset τ x).card + S.card := by
  calc
    _ ≤ ((cycleFinset σ x \ S) ∪ S).card := card_le_card fun _ hy => by simp [hy]
    _ ≤ _ := by
      rw [h.erase hx]
      exact (card_union_le _ _).trans
        (Nat.add_le_add_right (card_le_card sdiff_subset) _)

end
end Mask847
