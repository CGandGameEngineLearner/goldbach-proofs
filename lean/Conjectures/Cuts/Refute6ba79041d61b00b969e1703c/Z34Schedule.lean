import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z33CloudBound

section PartSchedule
noncomputable section
namespace Shape
open Finset Filter
open scoped Classical Topology

def allowance (k : ℕ) := (1/2:ℝ)^k
def stipend (k : ℕ) := dust/256 * allowance k
lemma allowance_pos (k : ℕ) : 0 < allowance k := by unfold allowance;positivity
lemma stipend_pos (k : ℕ) : 0 < stipend k := mul_pos (by have := dust_pos;positivity) (allowance_pos k)
lemma allowance_sum (s : Finset ℕ) : ∑ k ∈ s, allowance k ≤ 2 := by
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1:ℝ)/2 < 1 := by norm_num
  exact ((summable_geometric_of_lt_one h0 h1).sum_le_tsum s
    (fun k _ => pow_nonneg h0 _)).trans_eq ((tsum_geometric_of_lt_one h0 h1).trans (by norm_num))
lemma stipend_sum (s : Finset ℕ) : ∑ k ∈ s, stipend k ≤ dust/128 := by
  unfold stipend
  rw [←mul_sum]
  have := dust_pos
  exact (mul_le_mul_of_nonneg_left (allowance_sum s) (by positivity : 0 ≤ dust/256)).trans_eq (by ring)

structure Block (k : ℕ) where
  K : ℕ
  ω : Pick K
  h : Stage k ω

abbrev Block.d {k : ℕ} (b : Block k) := tick b.K

structure Plan where
  block : ∀ k, Block k
  gaps : ∀ k, (block k).d+12 ≤ (block (k+1)).d
  charges : ∀ k, (∏ i ∈ range k, (block i).h.oldFee)*callCost (block k).d ≤ allowance k
  rents : ∀ k, rent (block k).d ≤ stipend k

lemma tick_event : Tendsto tick atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [head_event.eventually (eventually_ge_atTop ((n+1:ℕ):ℝ))] with K hk
  have := Nat.le_floor hk
  unfold tick;omega

lemma call_event (c : ℝ) :
    Tendsto (fun K => c * callCost (tick K)) atTop (𝓝 0) := by
  simpa only [callCost,mul_zero,Function.comp_apply] using
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (disc_pos callRate).le (disc_lt call_pos)).comp
      tick_event).const_mul (cloudCost * reservoir callRate ^ 2)).const_mul c

lemma rent_event : Tendsto (fun K => rent (tick K)) atTop (𝓝 0) := by
  have he (m : ℕ) : rent m = disc fat ^ m := by
    rw [rent,disc,←Real.exp_nat_mul,mul_comm]
  simp_rw [he]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (disc_pos fat).le (disc_lt fat_pos)).comp tick_event

namespace Plan
variable (hRH : RiemannHypothesis)
include hRH in
lemma next_exists (k : ℕ) (s : ℕ × ℝ) :
    ∃ b : Block k, s.1+12 ≤ b.d ∧ s.2 * callCost b.d ≤ allowance k ∧ rent b.d ≤ stipend k := by
  obtain ⟨K,⟨ω,hω⟩,ht,hc,hr⟩ := ((stage_event hRH k).and ((tick_event.eventually
    (eventually_ge_atTop (s.1+12))).and (((call_event s.2).eventually (ge_mem_nhds
    (allowance_pos k))).and (rent_event.eventually (ge_mem_nhds (stipend_pos k)))))).exists
  exact ⟨⟨K,ω,hω⟩,ht,hc,hr⟩
def pick (k : ℕ) (s : ℕ × ℝ) : Block k := Classical.choose (next_exists hRH k s)
def run : ℕ → ℕ × ℝ
  | 0 => (0,1)
  | k+1 => let s := run k
           let b := pick hRH k s
           (b.d,s.2*b.h.oldFee)
def choose (k : ℕ) := pick hRH k (run hRH k)

lemma run_next (k : ℕ) :
    run hRH (k+1) = ((choose hRH k).d,(run hRH k).2*(choose hRH k).h.oldFee) := by
  rw [run];rfl
lemma run_cost (k : ℕ) : (run hRH k).2 = ∏ i ∈ range k, (choose hRH i).h.oldFee := by
  induction k with
  | zero => rw [run,range_zero,prod_empty]
  | succ k ih => rw [prod_range_succ,run_next];dsimp only;rw [ih]

def build : Plan where
  block := choose hRH
  gaps := fun k => by
    have h : (run hRH (k+1)).1 + 12 ≤ (choose hRH (k+1)).d :=
      (Classical.choose_spec (next_exists hRH _ _)).1
    rw [run_next] at h;exact h
  charges := fun k => by
    rw [←run_cost]
    exact (Classical.choose_spec (next_exists hRH _ _)).2.1
  rents := fun k => (Classical.choose_spec (next_exists hRH _ _)).2.2
end Plan
end Shape
end
end PartSchedule

section PartGrowing
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

def firstCost := cloudCost + 2
lemma firstCost_pos : 0 < firstCost := by unfold firstCost;linarith [cloudCost_pos]

namespace Plan
variable (a : Plan) {P : PS}
def body (B : ℕ) := ∏ k ∈ range B, (a.block k).h.primary
def fees (B : ℕ) := ∏ k ∈ range B, (a.block k).h.oldFee
lemma body_lim (B : ℕ) : Limited thetaA (a.fees B) (a.body B) :=
  Limited.prod _ _ _ fun i _ => (a.block i).h.old

lemma accumulation (hRH : RiemannHypothesis) (q : Cloud P) (B : ℕ) :
    Accurate (cloudCost + ∑ i ∈ range B, allowance i) (a.body B * P) := by
  induction B with
  | zero => simpa [body] using q.accurate
  | succ B ih =>
    have hi := (((a.block B).h.increment hRH q).mul (a.body_lim B)).mono (a.charges B)
    have he : a.body (B+1)*P = a.body B*P + a.body B * (((a.block B).h.primary-1)*P) := by
      unfold body;rw [prod_range_succ];ring
    rw [he,sum_range_succ,←add_assoc]
    exact ih.add hi

lemma count (hRH : RiemannHypothesis) (q : Cloud P) (B : ℕ) :
    Accurate firstCost (a.body B * P) :=
  (a.accumulation hRH q B).mono (add_le_add le_rfl (allowance_sum _))

lemma rent_sum (B : ℕ) : ∑ k ∈ range B, rent (a.block k).d ≤ dust/128 :=
  (sum_le_sum fun k _ => a.rents k).trans (stipend_sum _)
lemma strict : StrictMono fun k => (a.block k).d :=
  strictMono_nat_of_lt_succ fun k => by linarith [a.gaps k]
lemma gap {k l : ℕ} (h : k < l) : (a.block k).d + 12 ≤ (a.block l).d :=
  (a.gaps k).trans (a.strict.monotone h)
end Plan

lemma rent_pow (K j : ℕ) : rent (age K j) = rent (tick K)^j := by
  rw [age,rent,rent,Nat.cast_mul,←Real.exp_nat_mul];congr 1;ring
lemma rent_small {m : ℕ} (hm : 10^34 ≤ (m:ℝ)) : rent m ≤ 1/2 := by
  have h : 2 ≤ Real.exp (fat*m) := (by unfold fat;linarith : 2 ≤ fat*(m:ℝ)+1).trans (Real.add_one_le_exp _)
  rw [rent,neg_mul,Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

lemma geom_half {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) (M : ℕ) :
    ∑ i : Fin M, r^(i.val+1) ≤ 2*r := by
  rw [Fin.sum_univ_eq_sum_range fun i => r^(i+1)]
  simp_rw [pow_succ,←sum_mul]
  apply mul_le_mul_of_nonneg_right _ hr
  exact (sum_le_sum fun k _ => pow_le_pow_left₀ hr hu k).trans (allowance_sum _)

lemma stage_rent {K k : ℕ} {ω : Pick K} (h : Stage k ω) (M : ℕ) :
    ∑ i : Fin M, rent (age K (i.val+1)) ≤ 2*rent (tick K) := by
  simp_rw [rent_pow];exact geom_half (rent_pos _).le (rent_small h.toScale.huge) _
end Shape
end
end PartGrowing
