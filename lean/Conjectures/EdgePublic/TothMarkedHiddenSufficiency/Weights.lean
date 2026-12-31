import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsBase

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

variable {Y : Type} [Fintype Y]

def Prob (p : Y → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

def wt (p : Fin n → Y → ℝ) (x : Fin n → Y) := ∏ i, p i (x i)

lemma prob_wt {p : Fin n → Y → ℝ} (hp : ∀ i, Prob (p i)) : Prob (wt p) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hp i).1 _,?_⟩
  unfold wt
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (hp i).2

lemma prob_le {p : Y → ℝ} (hp : Prob p) (f : Y → ℝ) {b : ℝ} (h : ∀ y, f y ≤ b) :
    ∑ y, p y * f y ≤ b := by
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (hp.1 y))).trans_eq ?_
  rw [← sum_mul,hp.2,one_mul]

lemma prob_abs_le {p : Y → ℝ} (hp : Prob p) (f : Y → ℝ) {b : ℝ} (h : ∀ y, |f y| ≤ b) :
    |∑ y, p y * f y| ≤ b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (prob_le hp (fun y => |f y|) h))
  exact sum_le_sum fun y _ => by rw [abs_mul, abs_of_nonneg (hp.1 _)]

def exch (i : Fin n) : (Y × (Fin n → Y)) ≃ (Y × (Fin n → Y)) :=
  ⟨(fun p => (p.2 i, Function.update p.2 i p.1)),
   (fun p => (p.2 i, Function.update p.2 i p.1)),
   by rintro ⟨y,x⟩; simp, by rintro ⟨y,x⟩; simp⟩

omit [Fintype Y] in
lemma wt_swap (p : Fin n → Y → ℝ) (i : Fin n) (x : Fin n → Y) (y : Y) :
    p i (x i) * wt p (Function.update x i y) = p i y * wt p x := by
  unfold wt
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => p j (x j)) (mem_univ i),
    Function.update_self, mul_left_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma wt_pair_le {p : Fin n → Y → ℝ} (hp : ∀ i, Prob (p i)) {i j : Fin n} (hij : i ≠ j)
    (F : Y → Y → ℝ) {b : ℝ} (h : ∀ y, (∑ z, p i z * F z y) ≤ b) :
    ∑ x, wt p x * F (x i) (x j) ≤ b := by
  let A (a : Y × (Fin n → Y)) := (p i a.1 * wt p a.2) * F (a.2 i) (a.2 j)
  have he : ∀ y x, A (exch i (y,x)) = wt p x * (p i y * F y (x j)) := by
    intro y x
    change p i (x i) * wt p (Function.update x i y) *
      F (Function.update x i y i) (Function.update x i y j) = _
    rw [wt_swap, Function.update_self, Function.update_of_ne hij.symm, mul_comm (p i y), mul_assoc]
  have hh := (exch i).sum_comp A
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  simp only [he] at hh
  unfold A at hh
  rw [sum_comm, sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Fin n → Y)))] at hh
  simp only [← mul_sum, mul_assoc, ← sum_mul, (hp i).2, one_mul] at hh
  rw [← hh]
  exact prob_le (prob_wt hp) _ fun x => h (x j)

end
end Hide801
