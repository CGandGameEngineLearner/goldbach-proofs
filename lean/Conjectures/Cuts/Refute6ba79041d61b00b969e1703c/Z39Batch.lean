import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z37Factor
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z38PrimaryNorm

section PartBatch
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

def leverage (m : ℕ) := 9 * radius m
def shadow (n : ℕ) := Real.exp (-0.60 * Real.log n)
def light (n : ℕ) := Real.exp (-0.40 * Real.log n)
lemma shadow_pos (n : ℕ) : 0 < shadow n := Real.exp_pos _
lemma light_pos (n : ℕ) : 0 < light n := Real.exp_pos _
lemma shadow_le (n : ℕ) : shadow n ≤ light n :=
  Real.exp_le_exp.mpr (by linarith [Real.log_natCast_nonneg n])
lemma leverage_pos (m : ℕ) : 0 < leverage m := mul_pos (by norm_num) (radius_pos m)
lemma leverage_le {m : ℕ} (hm : 10^34 ≤ (m:ℝ)) : leverage m ≤ 1 := by
  unfold leverage;linarith [radius_small hm]
lemma leverage_save {m n : ℕ} (h : Placed m n) : leverage m ^ 2 ≤ light n := by
  have hh : (9:ℝ)^2 ≤ Real.exp (0.01*m) :=
    (by linarith [h.size] : 9^2 ≤ 0.01*(m:ℝ)+1).trans (Real.add_one_le_exp _)
  rw [leverage,radius_eq,mul_pow,←Real.exp_nat_mul,light]
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp,thetaA,chip,Nat.cast_ofNat]
  linarith [h.right,top_small m,Nat.cast_nonneg (α:=ℝ) m]

namespace Lot
variable {m : ℕ} (a : Lot m)
lemma placed (i : a.key) : Placed m (a.num i) :=
  ⟨a.size,(a.localize i).1,(a.localize i).2⟩
lemma light_cost : ∑ i, a.q i * light (a.num i) ≤ rent m := by
  have h (i : a.key) : light (a.num i) ≤ Real.exp (-0.4*m) :=
    Real.exp_le_exp.mpr (by linarith [(a.localize i).1])
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (a.prob i).1).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right a.weight (Real.exp_pos _).le).trans
  rw [←Real.exp_add,rent,Real.exp_le_exp,fat];linarith [Nat.cast_nonneg (α:=ℝ) m]
lemma shadow_cost (n : ℕ) :
    ∑ i, (if a.num i = n then a.q i else 0) ≤ shadow n * rent m := by
  by_cases he : ∃ i, a.num i = n
  · obtain ⟨i,rfl⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [ite_eq_left rfl]
      apply (a.prob i).2.trans
      rw [shadow,rent,←Real.exp_add,Real.exp_le_exp,fat]
      linarith [(a.localize i).2,top_small m,Nat.cast_nonneg (α:=ℝ) m]
    · exact fun j _ hj => ite_eq_right (fun h => hj (a.inj h))
  push Not at he
  simp only [he,↓reduceIte,sum_const_zero]
  exact mul_nonneg (shadow_pos _).le (rent_pos _).le
end Lot

structure Batch where
  idx : Type
  [fin : Fintype idx]
  grade : idx → ℕ
  lot : ∀ j, Lot (grade j)
  charge : ∑ j, rent (grade j) ≤ dust
instance (a : Batch) : Fintype a.idx := a.fin

namespace Batch
variable (a : Batch)
abbrev key := Σ j : a.idx, (a.lot j).key
def d (i : a.key) := a.grade i.1
def n (i : a.key) := (a.lot i.1).num i.2
def q (i : a.key) := (a.lot i.1).q i.2
def w (i : a.key) := leverage (a.d i)
lemma placed (i : a.key) : Placed (a.d i) (a.n i) := (a.lot i.1).placed i.2
lemma prob (i : a.key) : 0 ≤ a.q i ∧ a.q i ≤ 1 := (a.lot i.1).prob01 i.2
lemma venue_ok (i : a.key) : venue (a.n i) := (a.lot i.1).allowed i.2
lemma weight (i : a.key) : 0 ≤ a.w i ∧ a.w i ≤ 1 :=
  ⟨(leverage_pos _).le,leverage_le (a.placed i).size⟩
lemma affordable : ∑ i, a.q i * light (a.n i) ≤ dust := by
  rw [Fintype.sum_sigma]
  exact (sum_le_sum fun j _ => (a.lot j).light_cost).trans a.charge
lemma cheap : ∑ i, a.q i * (a.w i)^2 ≤ dust :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (leverage_save (a.placed i)) (a.prob i).1).trans
    a.affordable
lemma rare (n : ℕ) :
    ∑ i, (if a.n i = n then a.q i else 0) ≤ shadow n := by
  rw [Fintype.sum_sigma]
  apply (sum_le_sum fun j _ => (a.lot j).shadow_cost n).trans
  rw [←mul_sum]
  exact mul_le_of_le_one_right (shadow_pos _).le (a.charge.trans (by norm_num [dust]))
end Batch
end Shape
end
end PartBatch

section PartRandomP
noncomputable section
namespace Shape
open Finset PowerSeries BH04
open scoped Classical

namespace Batch
variable (a : Batch)
def linear := ∑ i, leadP (a.d i) (a.n i) (a.q i)
def tint := ∑ i, tintP (a.d i) (a.n i) (a.q i)
def entry (i : a.key) := drawP (a.d i) (a.n i) (a.q i)
def picks (ω : a.key → Bool) := ∏ i, takeP (a.d i) (a.n i) (ω i)
def randomP (ω : a.key → Bool) := ∏ i, (1 + scalar (etaE a.q i ω) * a.entry i)

lemma tint_clear : constantCoeff a.tint = 0 := by
  rw [tint,map_sum];exact sum_eq_zero fun i _ => (a.placed i).zero_tint _
lemma tint_norm : Limited thetaA dust a.tint := by
  apply (Limited.sum univ _ _ fun i _ => (a.placed i).tint_norm (a.prob i)).mono
  apply le_trans _ a.cheap
  refine sum_le_sum fun i _ => ?_
  unfold w leverage
  linarith only [mul_nonneg (sq_nonneg (radius (a.d i))) (a.prob i).1]
lemma tint_pay : Limited thetaA 3 (ex a.tint) := (a.tint_norm.ex a.tint_clear).mono exp_dust
lemma entry_norm (i : a.key) : Limited thetaA (a.w i) (a.entry i) :=
  (a.placed i).draw_norm (a.prob i)
theorem picks_eq (ω : a.key → Bool) :
    a.picks ω = ex a.linear * ex a.tint * a.randomP ω := by
  rw [linear,tint,randomP,ex_sum _ _ (fun i _ => (a.placed i).lead_zero _),
    ex_sum _ _ (fun i _ => (a.placed i).zero_tint _),←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => (a.placed i).ticket_eq _ _

def partialP (P : PS) (J : Finset a.key) := (∏ i ∈ J, a.entry i) * P
lemma partial_cost {P : PS} {D : ℝ} (h : Accurate D P) (J : Finset a.key) :
    Accurate ((∏ i ∈ J, a.w i)*D) (a.partialP P J) :=
  h.mul (Limited.prod _ _ _ (fun i _ => a.entry_norm i))

lemma expansion (ω : a.key → Bool) (P : PS) :
    a.randomP ω * P = ∑ J : Finset a.key, scalar (∏ i ∈ J, etaE a.q i ω) * a.partialP P J := by
  have hp (J : Finset a.key) : ∏ i ∈ J, scalar (etaE a.q i ω) = scalar (∏ i ∈ J, etaE a.q i ω) := by
    induction J using Finset.induction_on with
    | empty => rw [prod_empty,prod_empty,scalar_one]
    | @insert i J hi ih => rw [prod_insert hi,prod_insert hi,ih,scalar_mul]
  rw [randomP,prod_one_add,powerset_univ,sum_mul]
  exact sum_congr rfl fun J _ => by rw [prod_mul_distrib,hp,mul_assoc];rfl
end Batch

namespace Plan
variable (a : Plan)
def batch (B M : ℕ) : Batch where
  idx := Fin B × Fin M
  grade := fun p => age (a.block p.1.val).K (p.2.val+1)
  lot := fun p => (a.block p.1.val).h.issue (Nat.succ_pos p.2.val)
  charge := by
    rw [Fintype.sum_prod_type]
    apply (sum_le_sum fun i _ => stage_rent (a.block i.val).h M).trans
    rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun i => rent (tick (a.block i).K))]
    have hh := a.rent_sum B
    unfold Block.d at hh
    linarith [dust_pos]

lemma batch_linear (B M : ℕ) : (a.batch B M).linear = a.tune B M := by
  rw [Batch.linear,Fintype.sum_sigma]
  change (∑ p : Fin B × Fin M, ∑ i : ((a.block p.1.val).h.issue (Nat.succ_pos p.2.val)).key,
      leadP (age (a.block p.1.val).K (p.2.val+1))
        (((a.block p.1.val).h.issue (Nat.succ_pos p.2.val)).num i)
        (((a.block p.1.val).h.issue (Nat.succ_pos p.2.val)).q i)) = _
  rw [Fintype.sum_prod_type,tune,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [Lot.signal,mon_sum];rfl

def seed (B M : ℕ) := ex (a.batch B M).tint * a.medium B M
def harvest (B M : ℕ) (ω : (a.batch B M).key → Bool) :=
  a.trueBase B * (a.batch B M).picks ω

lemma seed_count (hRH : RiemannHypothesis) (B M : ℕ) :
    Accurate (3*(3*firstCost)) (a.seed B M) :=
  (a.medium_count hRH B M).mul (a.batch B M).tint_pay
theorem harvest_same (hRH : RiemannHypothesis) (B : ℕ) {M : ℕ} (hM : 2 ≤ M)
    (ω : (a.batch B M).key → Bool) :
    Same M (a.harvest B M ω) ((a.batch B M).randomP ω * a.seed B M) := by
  rw [harvest,Batch.picks_eq,batch_linear,seed]
  apply Same.trans _ ((Same.refl _ _).mul ((Same.refl _ _).mul (a.medium_same hRH B hM)))
  apply Same.of_eq;ring
end Plan
end Shape
end
end PartRandomP
