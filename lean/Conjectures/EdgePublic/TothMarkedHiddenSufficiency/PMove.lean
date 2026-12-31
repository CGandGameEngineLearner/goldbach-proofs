import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PIneff
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PConj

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
variable {h a s : ℕ} {root : Fin r → X d l} {σ β : Perm (X d l)}
  {T : Fin k → X d l} {hT : Function.Injective T} {e : Fin h → E d l}

def steps (e : Fin h → E d l) (M : List (Fin h)) : Perm (X d l) :=
  (M.map (fun j => step d l (e j))).prod

lemma steps_fix {x : X d l} {M : List (Fin h)}
    (hh : ∀ i ∈ M, x ≠ (e i).1 ∧ x ≠ edgeEnd2 (e i)) :
    steps e M x = x := by
  unfold steps
  induction M with
  | nil => rfl
  | cons i M ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,
        ih (fun j hj => hh j (List.mem_cons_of_mem i hj)),step_eq_swap_ends]
    exact Equiv.swap_apply_of_ne_of_ne (hh i List.mem_cons_self).1 (hh i List.mem_cons_self).2

lemma p_comm {x y : X d l} (hx : β x = x) (hy : β y = y) :
    swap x y * β = β * swap x y := by
  rw [Equiv.mul_swap_eq_swap_mul,hx,hy]

lemma p_walk (π : Perm (Fin k)) {x : X d l} {n : ℕ}
    (hh : ∀ j, j < n → β (d0 σ x j) = d0 σ x j ∧ d0 σ x j ∉ Set.range T) :
    d0 (σ * liftPerm T hT π * β) x n = d0 σ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [d0_add,d0_add σ,ih (fun j hj => hh j (by omega))]
    obtain ⟨h₁,h₂⟩ := hh n (by omega)
    change σ (liftPerm T hT π (β (d0 σ x n))) = σ (d0 σ x n)
    rw [h₁,liftPerm_apply_not_mem hT π (fun i hi => h₂ ⟨i,hi⟩)]

lemma p_clear (π : Perm (Fin k)) {x : X d l} {j : Fin k} (hx : x ∈ inArc σ T hT j)
    (hf : ∀ z ∈ inArc σ T hT j, β z = z) (hm : ¬ Marked root σ T hT j) :
    ∃ n, n ≤ inLen σ T hT j ∧ Clear root (σ * liftPerm T hT π * β) x (T j) n := by
  obtain ⟨u,hu,he⟩ := mem_image.mp hx
  obtain ⟨hp,hu⟩ := mem_Icc.mp hu
  change point σ T hT j u = x at he
  subst x
  have hw (t : ℕ) (ht : t ≤ inLen σ T hT j - u) :
      d0 (σ * liftPerm T hT π * β) (point σ T hT j u) t = point σ T hT j (u+t) := by
    rw [← point_step]
    apply p_walk
    intro z hz
    rw [point_step]
    exact ⟨hf _ (point_mem (by omega) (by omega)),point_not_cut _ _ (by omega) (by omega)⟩
  refine ⟨inLen σ T hT j - u,Nat.sub_le _ _,?_,?_⟩
  · rw [hw _ le_rfl,Nat.add_sub_of_le hu,point_last]
  intro t ht ht' i hi
  rw [hw _ ht'] at hi
  exact hm ⟨i,hi ▸ point_mem (by omega) (by omega)⟩

lemma p_move (π : Perm (Fin k)) {x y : X d l} {i j : Fin k}
    (hx : x ∈ inArc σ T hT i) (hy : y ∈ inArc σ T hT j)
    (hf : ∀ z ∈ inArc σ T hT i, β z = z) (hg : ∀ z ∈ inArc σ T hT j, β z = z)
    (hm : ¬ Marked root σ T hT i) (hn : ¬ Marked root σ T hT j) :
    PClose root (σ * liftPerm T hT π * β * swap x y)
      (σ * liftPerm T hT (π * swap i j) * β) (2 * size σ T hT) := by
  obtain ⟨n,hni,cx⟩ := p_clear π hx hf hm
  obtain ⟨m,hmj,cy⟩ := p_clear π hy hg hn
  have H := slide_both (σ * liftPerm T hT π * β) x y n m (root:=root)
    (fun v t ht hu => cx.2 t ht hu v) (fun v t ht hu => cy.2 t ht hu v)
  have hit (j : Fin k) : T j ∈ inArc σ T hT j := by
    rw [← point_last (σ:=σ) (hT:=hT) j]
    exact point_mem (inLen_pos _ _ _ _) le_rfl
  rw [cx.1,cy.1,mul_assoc _ β (swap (T i) (T j)),← p_comm (hf _ (hit i)) (hg _ (hit j)),← mul_assoc _ (swap (T i) (T j)) β] at H
  rw [liftPerm_mul,liftPerm_swap,← mul_assoc,two_mul]
  exact H.mono (add_le_add
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hni) (by positivity)).trans (seg_sqrt σ T hT i))
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hmj) (by positivity)).trans (seg_sqrt σ T hT j)))

end
end Mask847
