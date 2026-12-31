import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PGuard
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RAlign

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
variable {h a R K n : ℕ}

variable {σ : Perm (X d l)} {T : Fin k → X d l} {root : Fin r → X d l}
  {e : Fin h → E d l}

private lemma same_kind {A : Fin m → X d l} (P : Fin m → Prop) (hs : Safe A a σ T)
    (hcross : ∀ i j t, t ≤ a → d0 σ (A i) t = A j → (P i ↔ P j))
    {i j : Fin m} {b : ℕ} (hq : Trace σ T (A i) (A j) b) : P i ↔ P j := by
  induction b using Nat.strong_induction_on generalizing i with
  | ind b ih =>
    by_cases hb : b = 0
    · exact hcross i j b (by omega) hq.1
    obtain ⟨hp,_,⟨v,hv⟩,hm⟩ := gap_spec A σ i
    have hg : gap A σ i ≤ b := le_of_not_gt fun hn => hm b (by omega) hn j hq.1
    have ha : gap A σ i ≤ a := by
      by_contra! hlong
      obtain ⟨t,ht,hit⟩ := hs.2 i hlong
      exact hq.2 t (ht.trans_le hg) hit
    exact (hcross i v _ ha hv).trans (ih (b - gap A σ i) (by omega) (hq.tail hv hg))

private lemma safe_part {A : Fin m → X d l} {B : Fin n → X d l}
    (g : Fin n → Fin m) (he : ∀ i, A (g i) = B i) (hs : Safe A a σ T)
    (hc : ∀ i j t, t ≤ a → d0 σ (B i) t = A j → ∃ u, d0 σ (B i) t = B u) :
    Safe B a σ T := by
  refine ⟨fun i t ht => by rw [← he]; exact hs.1 _ _ ht, ?_⟩
  intro i hi
  obtain ⟨hp,_,⟨v,hv⟩,hm⟩ := gap_spec A σ (g i)
  obtain ⟨hp',_,⟨w,hw⟩,hm'⟩ := gap_spec B σ i
  rw [he] at hv hm
  have hle : gap A σ (g i) ≤ gap B σ i :=
    le_of_not_gt fun hh => hm _ hp' hh (g w) (hw.trans (he w).symm)
  have ha : a < gap A σ (g i) := by
    by_contra! hh
    obtain ⟨u,hu⟩ := hc i v _ hh hv
    exact hm' _ hp (hh.trans_lt hi) u hu
  obtain ⟨t,ht,hit⟩ := hs.2 (g i) ha
  rw [he] at hit
  exact ⟨t,ht.trans_le hle,hit⟩

lemma guards_of_safe (hT : Function.Injective T)
    (hs : Safe (Fin.append root (sepRoot e)) a σ T)
    (h₁ : ∀ i u b, b ≤ a → d0 σ (sepRoot e u) b ≠ root i)
    (h₂ : ∀ i u b, b ≤ a → d0 σ (root i) b ≠ sepRoot e u) :
    Safe root a σ T ∧ Safe (sepRoot e) a σ T ∧ PGuard root e a a σ T hT := by
  refine ⟨safe_part (Fin.castAdd _) (Fin.append_left root (sepRoot e)) hs ?_,
    safe_part (Fin.natAdd _) (Fin.append_right root (sepRoot e)) hs ?_, ?_,h₁,h₂⟩
  · intro i j t ht hx
    cases j using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] at hx
    · exact ⟨_,hx⟩
    · exact (h₂ i _ _ ht hx).elim
  · intro i j t ht hx
    cases j using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] at hx
    · exact (h₁ _ i _ ht hx).elim
    · exact ⟨_,hx⟩
  intro i x ho hmem
  obtain ⟨j,hj⟩ := ho
  obtain ⟨u,hu⟩ : ∃ u, sepRoot e u ∈ inArc σ T hT x := by
    rcases hj with hj|hj
    · exact ⟨sepIdx j false,by simpa using hj⟩
    · exact ⟨sepIdx j true,by simpa using hj⟩
  let A := Fin.append root (sepRoot e)
  let P : Fin (r + sepN h) → Prop := fun i => i.val < r
  have cross : ∀ i j t, t ≤ a → d0 σ (A i) t = A j → (P i ↔ P j) := by
    intro i j t ht he
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [A,Fin.append_left,Fin.append_right] at he
    · simp [P]
    · exact (h₂ _ _ _ ht he).elim
    · exact (h₁ _ _ _ ht he).elim
    · simp [P]
  have hmi : A (Fin.castAdd (sepN h) i) ∈ inArc σ T hT x := by simpa [A] using hmem
  have hmu : A (Fin.natAdd r u) ∈ inArc σ T hT x := by simpa [A] using hu
  obtain ⟨b,hb⟩ := arc_trace hmi
  obtain ⟨c,hc⟩ := arc_trace hmu
  have bad : P (Fin.castAdd (sepN h) i) ↔ P (Fin.natAdd r u) := by
    rcases le_total c b with h|h
    · exact same_kind P hs cross (hb.prev hc h)
    · exact (same_kind P hs cross (hc.prev hb h)).symm
  simp [P] at bad

def RFar (root : Fin r → X d l) (R : ℕ) (e : Fin h → E d l) : Prop :=
  ∀ i j, 2*R < torusDist d (l+3) (e i).1 (root j)

def extE (hd : 3 ≤ d) (root : Fin r → X d l) (e : Fin h → E d l) : Fin (h+r) → E d l :=
  Fin.append e (fun j => (root j, ⟨0, by omega⟩))

lemma guards {hd : 3 ≤ d} {z : X d l} {t : BoxInj d l p k} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hf : RFar root R e) (hfit : 1 + (a+1)*K < R)
    (hc : HopClear R K (extE hd root e) n w)
    (hs : Safe (Fin.append root (sepRoot e)) a (net d l n w) (shiftedCut t z)) :
    GoodH d l p k R a h z t e n w ∧ Safe root a (net d l n w) (shiftedCut t z) ∧
    PGuard root e a a (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) := by
  have hc' : HopClear R K e n w := by
    intro i x hx
    exact hc (Fin.castAdd r i) x (by simpa [extE] using hx)
  have h₁ (i : Fin r) (u : Fin (sepN h)) (b : ℕ) (hba : b ≤ a) :
      d0 (net d l n w) (sepRoot e u) b ≠ root i := by
    intro he
    have hh := hop_short hfit hc' (sepOwner u) _ (sep_dist e u) hba
    unfold d0 at he
    rw [he] at hh
    have := hf (sepOwner u) i
    omega
  have h₂ (i : Fin r) (u : Fin (sepN h)) (b : ℕ) (hba : b ≤ a) :
      d0 (net d l n w) (root i) b ≠ sepRoot e u := by
    intro he
    have hh := hop_short hfit hc (Fin.natAdd h i) (root i)
      (by simp [extE,torusDist,zmodDist]) hba
    unfold d0 at he
    simp only [extE,Fin.append_right,he] at hh
    rw [torusDist_symm] at hh
    have ht := torusDist_triangle d (l+3) (e (sepOwner u)).1 (sepRoot e u) (root i)
    have := hf (sepOwner u) i
    have hu := sep_dist e u
    omega
  obtain ⟨h₃,h₄,h₅⟩ := guards_of_safe (shiftedCut_injective t z) hs h₁ h₂
  exact ⟨sep_good hsep hfit hc' h₄,h₃,h₅⟩

end
end Mask847
