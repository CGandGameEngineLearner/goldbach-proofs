import Conjectures.EdgePublic.TothMarkedLongGaps.Ports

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

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ} {π : Perm (Fin k)}

def rejoin (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (π : Perm (Fin k)) := σ * liftPerm T hT ((segPerm σ T hT)⁻¹ * π)

lemma lift_point (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (π : Perm (Fin k)) (j : Fin k) {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ inLen σ T hT (π j)) :
    d0 (rejoin σ T hT π) (T j) t = point σ T hT (π j) t := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      change σ (liftPerm T hT ((segPerm σ T hT)⁻¹ * π) (T j)) =
        σ (T ((segPerm σ T hT)⁻¹ (π j)))
      rw [liftPerm_apply_mem]
      rfl
    | succ t =>
      rw [d0_add, ih (by omega) (by omega), ← point_step (π j) (t+1) 1]
      change σ (liftPerm T hT ((segPerm σ T hT)⁻¹ * π) _) = σ _
      rw [liftPerm_apply_not_mem hT _ (fun i hi =>
        point_not_cut (hT:=hT) (σ:=σ) (π j) (t+1) (by omega) (by omega) ⟨i,hi⟩)]

def Clear (root : Fin r → X d l) (σ : Perm (X d l))
    (x y : X d l) (s : ℕ) : Prop :=
  d0 σ x s = y ∧ ∀ t, 0 < t → t ≤ s → ∀ i, d0 σ x t ≠ root i

lemma Clear.comp {x y z : X d l} {s t : ℕ}
    (h : Clear root σ x y s) (g : Clear root σ y z t) : Clear root σ x z (s+t) := by
  constructor
  · rw [d0_add,h.1,g.1]
  intro u hu hu' i
  by_cases hh : u ≤ s
  · exact h.2 u hu hh i
  · rw [show u = s + (u-s) by omega, d0_add, h.1]
    exact g.2 _ (by omega) (by omega) i

lemma Clear.gap_eq {i j : Fin r} {y : X d l} {s t : ℕ}
    (h : Clear root σ (root i) y s) (ht : 1 ≤ t)
    (hy : d0 σ y t = root j)
    (hz : ∀ v, 0 < v → v < t → ∀ a, d0 σ y v ≠ root a) :
    gap root σ i = s + t ∧ ends root σ i j := by
  have he : d0 σ (root i) (s+t) = root j := by rw [d0_add,h.1,hy]
  have ha : ∀ w, 0 < w → w < s+t → ∀ a, d0 σ (root i) w ≠ root a := by
    intro w hw hw' a
    by_cases hh : w ≤ s
    · exact h.2 w hw hh a
    · rw [show w = s+(w-s) by omega,d0_add,h.1]
      exact hz _ (by omega) (by omega) a
  have hgap : gap root σ i = s+t := by
    obtain ⟨hp,_,⟨v,hv⟩,hn⟩ := gap_spec root σ i
    rcases lt_trichotomy (gap root σ i) (s+t) with hs|hs|hs
    · exact (ha _ hp hs v hv).elim
    · exact hs
    · exact (hn _ (by omega) hs j he).elim
  exact ⟨hgap, (congrArg (d0 σ (root i)) hgap).trans he⟩

lemma clear_first (h : Safe root cut σ T) {i : Fin r} {j : Fin k}
    (hi : cut < gap root σ i) (hx : root i ∈ inArc σ T hT j)
    (π : Perm (Fin k)) :
    ∃ t : ℕ, t ≤ inLen σ T hT j ∧ Clear root (rejoin σ T hT π) (root i) (T j) t := by
  obtain ⟨s,hs,hx⟩ := mem_image.mp hx
  obtain ⟨hs,hu⟩ := mem_Icc.mp hs
  change point σ T hT j s = root i at hx
  let t := inLen σ T hT j - s
  have ht : t < gap root σ i := long_last h hi hs hu hx
  have hd (u : ℕ) (hup : u ≤ t) : d0 (rejoin σ T hT π) (root i) u = d0 σ (root i) u := by
    apply lifted_until
    intro v hv
    rw [← hx,point_step]
    exact point_not_cut _ _ (by omega) (by unfold t at hup; omega)
  refine ⟨t,Nat.sub_le _ _,?_,?_⟩
  · rw [hd _ le_rfl, ← hx]
    exact point_to_end hu
  · intro u hp hv
    rw [hd _ hv]
    exact (gap_spec root σ i).2.2.2 _ hp (lt_of_le_of_lt hv ht)

lemma clear_last {i a : Fin r} {j : Fin k} {s : ℕ}
    (hh : Clear root (rejoin σ T hT π) (root i) (T j) s)
    (hf : FirstIn root σ T hT (π j) a) :
    ∃ t : ℕ, t ≤ inLen σ T hT (π j) ∧
      gap root (rejoin σ T hT π) i = s+t ∧ ends root (rejoin σ T hT π) i a := by
  obtain ⟨t,ht,hu,hx,hm⟩ := hf
  refine ⟨t,hu,hh.gap_eq ht ((lift_point σ T hT π j ht hu).trans hx) ?_⟩
  intro v hv hv' x he
  rw [lift_point σ T hT π j hv (hv'.le.trans hu)] at he
  exact (not_le_of_gt hv') (hm v (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hv,hv'.le.trans hu⟩,x,he⟩))

lemma clear_arc {j : Fin k} (hj : ¬ Marked root σ T hT (π j)) :
    Clear root (rejoin σ T hT π) (T j) (T (π j)) (inLen σ T hT (π j)) := by
  refine ⟨(lift_point σ T hT π j (inLen_pos σ T hT _) le_rfl).trans (point_last _),?_⟩
  intro t ht hu i hi
  rw [lift_point σ T hT π j ht hu] at hi
  exact hj ⟨i, hi ▸ point_mem ht hu⟩

lemma clear_chain {n : ℕ} (a : Fin n → Fin k) (x : Fin k)
    (ha : ∀ i, (π : Fin k → Fin k)^[i.val+1] x = a i)
    (hn : ∀ i, ¬ Marked root σ T hT (a i)) :
    Clear root (rejoin σ T hT π) (T x) (T ((π : Fin k → Fin k)^[n] x))
      (∑ i, inLen σ T hT (a i)) := by
  induction n generalizing x with
  | zero =>
    rw [Fintype.sum_empty]
    exact ⟨rfl,by intros; omega⟩
  | succ n ih =>
    have h0 : π x = a 0 := ha 0
    rw [Fin.sum_univ_succ, ← h0, Function.iterate_succ_apply]
    refine (clear_arc (j:=x) (π:=π) (by rw [h0]; exact hn 0)).comp ?_
    apply ih (fun i => a i.succ) (π x) _ (fun i => hn i.succ)
    intro i
    rw [← Function.iterate_succ_apply]
    exact ha i.succ

end
end Mark783
