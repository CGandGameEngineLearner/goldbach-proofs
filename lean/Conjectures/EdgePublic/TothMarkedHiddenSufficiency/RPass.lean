import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup1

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


def Sign (P : Prop) : ℝ := if P then 1 else 0

lemma sign_nn (P : Prop) : 0 ≤ Sign P := by unfold Sign; split <;> norm_num
lemma sign_yes {P : Prop} (h : P) : Sign P = 1 := ite_eq_left h
lemma sign_no {P : Prop} (h : ¬P) : Sign P = 0 := ite_eq_right h
lemma sign_mono {P Q : Prop} (h : P → Q) : Sign P ≤ Sign Q := by
  by_cases hp : P
  · rw [sign_yes hp, sign_yes (h hp)]
  rw [sign_no hp]; exact sign_nn _

def Pass (σ : Perm (X d l)) (S : Fin p → X d l) (x y : X d l) : Prop :=
  ∃ n : ℕ, 0 < n ∧ d0 σ x n = y ∧ ∀ t, 0 < t → t < n → d0 σ x t ∉ Set.range S

variable {σ : Perm (X d l)} {S : Fin p → X d l} {T : Fin k → X d l} {x y : X d l}

lemma pass_unique {i j : Fin p} (hS : Function.Injective S)
    (h : Pass σ S (S i) y) (g : Pass σ S (S j) y) : i = j := by
  obtain ⟨a,ha,ea,na⟩ := h
  obtain ⟨b,hb,eb,nb⟩ := g
  have e := ea.trans eb.symm
  rcases lt_trichotomy a b with hl|hl|hl
  · apply (nb (b-a) (by omega) (by omega) ⟨i,?_⟩).elim
    apply σ.injective.iterate a
    change d0 σ (S i) a = d0 σ (d0 σ (S j) (b-a)) a
    rw [← d0_add, Nat.sub_add_cancel hl.le, e]
  · subst b
    exact hS (σ.injective.iterate a e)
  · apply (na (a-b) (by omega) (by omega) ⟨j,?_⟩).elim
    apply σ.injective.iterate b
    change d0 σ (S j) b = d0 σ (d0 σ (S i) (a-b)) b
    rw [← d0_add, Nat.sub_add_cancel hl.le, e]

lemma pass_swap (i : Fin p) (h : Pass σ S x y) :
    Pass (σ * Equiv.swap x (S i)) S (S i) y := by
  let n := Nat.find h
  obtain ⟨hp,he,hn⟩ := Nat.find_spec h
  have hx (t : ℕ) (ht : 0 < t) (hl : t < n) : d0 σ x t ≠ x := by
    intro eq
    apply Nat.find_min h (show n-t < Nat.find h from Nat.sub_lt hp ht)
    refine ⟨by omega,?_,?_⟩
    · rw [← eq,← d0_add,Nat.add_sub_of_le hl.le]
      exact he
    · intro a ap al
      rw [← eq,← d0_add]
      exact hn _ (by omega) (by omega)
  have hpath (t : ℕ) (ht : 0 < t) (hl : t ≤ n) :
      d0 (σ * Equiv.swap x (S i)) (S i) t = d0 σ x t := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [d0_add,d0_add σ x]
      change σ (Equiv.swap x (S i) _) = σ _
      by_cases h0 : t = 0
      · subst t
        change σ (Equiv.swap x (S i) (S i)) = σ x
        rw [Equiv.swap_apply_right]
      rw [ih (by omega) (by omega),Equiv.swap_apply_of_ne_of_ne (hx t (by omega) hl)]
      exact fun he => hn t (by omega) hl ⟨i,he.symm⟩
  refine ⟨n,hp,(hpath n hp le_rfl).trans he,?_⟩
  intro t ht hl
  rw [hpath _ ht hl.le]
  exact hn t ht hl

lemma pass_sum (hS : Function.Injective S) (σ : Perm (X d l)) (y : X d l) :
    (∑ i, Sign (Pass σ S (S i) y)) ≤ 1 := by
  by_cases h : ∃ i, Pass σ S (S i) y
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single j,sign_yes hj]
    · intro i _ hn; exact sign_no (fun h => hn (pass_unique hS h hj))
    · simp
  push Not at h
  simp [sign_no (h _)]

lemma pass_bound (hp : 1 ≤ p) (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) (j : Fin k) (y : X d l) :
    unifK k (fun π => Sign (Pass (σ * liftPerm T hT π) (T ∘ ι) (T j) y)) ≤ 1 / p := by
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr hp
  rw [le_div_iff₀ pp,mul_comm]
  let F (π : Perm (Fin k)) (i : Fin p) := Sign (Pass (σ * liftPerm T hT π) (T ∘ ι) (T (ι i)) y)
  have h (i : Fin p) :
      unifK k (fun π => Sign (Pass (σ * liftPerm T hT π) (T ∘ ι) (T j) y)) ≤
      unifK k (fun π => F π i) := by
    rw [← unifK_mul_right k (Equiv.swap j (ι i)) (fun π => F π i)]
    refine unifK_mono fun π => sign_mono ?_
    rw [liftPerm_mul,liftPerm_swap,← mul_assoc]
    exact pass_swap i
  have b := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← unifK_sum] at b
  exact b.trans ((unifK_mono fun π => pass_sum (hT.comp ι.injective) (σ * liftPerm T hT π) y).trans
    (unifK_const k 1).le)

end
end Mask847
