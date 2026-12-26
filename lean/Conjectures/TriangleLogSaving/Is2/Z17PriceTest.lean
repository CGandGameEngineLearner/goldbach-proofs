import Conjectures.TriangleLogSaving.Is2.Z16Margins
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z42Rounded
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z43LocalAF

section PartPriceTest
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K p M : ℕ} {P : PS} {C : ℝ}

lemma scaled_test (a : Batch) (h : Accurate (C*scaleB) P) (hC : 0 < C) (M : ℕ)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) (b : Bool) (n : ℕ) :
    High a.q (2/safety * summand n) (fun ω =>
      ‖probePS M (a.randomP ω * P) (screen b (n+1))‖ ≤ C*finalCost p * ((n+1:ℕ):ℝ)^thetaB) := by
  have hh := a.probe_high h M (screen_reads b (Nat.succ_pos n)) (screenS_nonneg (Nat.succ_pos n))
    hp (mul_pos hC (stake_pos p (n+1)))
  rw [mul_assoc C scaleB,mul_assoc C,mul_div_mul_left _ _ hC.ne'] at hh
  refine (hh.weaken (stake_tail hp hc n)).map ?_
  intro ω hw
  exact hw.trans (by linarith only [mul_le_mul_of_nonneg_left (stake_upper p (Nat.succ_pos n)) hC.le])

lemma scaled_all (a : Batch) (h : Accurate (C*scaleB) P) (hC : 0 < C) (M : ℕ)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    High a.q (1/10) (fun ω => Checked (C*finalCost p) M (a.randomP ω * P)) := by
  have hu (b : Bool) := high_all a.prob (summand_sum.hasSum.mul_left (2/safety))
    (scaled_test a h hC M hp hc b)
  refine ((hu true).both (hu false)).weaken ?_ |>.map ?_
  · change (2/safety*riskSum + 2/safety*riskSum) ≤ 1/10
    have hs := safety_pos
    field_simp
    unfold safety
    linarith [riskSum_pos]
  · intro ω hh b m hm
    rcases m with _|n
    · omega
    cases b
    · exact hh.2 n
    · exact hh.1 n

namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}
lemma Good.output_high (h : a.Good M ω) (hs : callCost (tick K) ≤ 2)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    High (h.toPanel.bank M).q (1/10) (fun v =>
      Checked (reserveCost K * finalCost p) M (h.toPanel.output M v)) :=
  (scaled_all _ (h.final_count hs) (reserveCost_pos K) M hp hc).map fun v hh =>
    hh.congr (h.toPanel.output_same h.exactRows h.price v)
end ArrayP
end Extend
end
end PartPriceTest

section PartSupply
noncomputable section
namespace Extend
open Shape Quarter Finset PowerSeries BH04
open scoped Classical
variable {K M : ℕ}

def yieldRate := 1/2 + 3/4*chip
def supply (K : ℕ) := Real.exp (yieldRate*blockL K)
def supplyGate := 3/(pulseWave 0 0).re * (4/chip)
lemma supply_pos (K : ℕ) : 0 < supply K := Real.exp_pos _
lemma Strong.yield_bound (_h : Strong K) (hg : supplyGate ≤ blockL K) :
    3*supply K ≤ sizeW K*(pulseWave 0 0).re := by
  have hv := pulse_mass_pos
  have hp := chip_pos
  have hh : 3/(pulseWave 0 0).re ≤ chip/4*blockL K := by
    unfold supplyGate at hg
    field_simp at hg ⊢
    linarith
  have hu := (div_le_iff₀ hv).mp (hh.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)))
  apply (mul_le_mul_of_nonneg_right hu (supply_pos K).le).trans_eq
  rw [mul_right_comm,supply,sizeW,←Real.exp_add,yieldRate,alpha];congr 2;ring

lemma layer_mass (K : ℕ) : (layer K 1 0).re = sizeW K * (pulseWave 0 0).re := by
  simp [layer,seed,Shape.val,pulse_eq,atom,osc,Complex.mul_re]

namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}

lemma Good.taken_one (h : a.Good M ω) (hm : 1 ≤ M) (hg : supplyGate ≤ blockL K) :
    supply K ≤ a.taken ω 1 := by
  have hh := h.calm.hit_count (by decide : 1 ≤ 1)
  have hd := a.scale.deposit_diff h.env.rh (by decide : 1 ≤ 1) 0
  rw [h.exactRows.avg_eq h.price le_rfl hm] at hd
  have ht := (Complex.abs_re_le_norm _).trans hd
  rw [Complex.sub_re,Complex.ofReal_re,layer_mass] at ht
  have hv := a.scale.yield_bound hg
  have hq : Real.exp (3*chip*ledge K 1)*growth 0 ≤ supply K := by
    simp only [growth,abs_zero,add_zero,Real.log_one,mul_one,ledge,Nat.cast_one,one_mul]
    rw [supply,Real.exp_le_exp,yieldRate,chip];linarith [a.scale.vast]
  have hu : sigmaB K 1 ≤ supply K := by
    rw [sigmaB,supply,Real.exp_le_exp,ledge,Nat.cast_one,yieldRate,chip];linarith [a.scale.vast]
  linarith [(abs_le.mp hh).2,(abs_le.mp ht).1]
end ArrayP
end Extend
end
end PartSupply

section PartStore
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K M : ℕ}

def windowCount (K : ℕ) (s : Finset ℕ) := s ∩ yard K 1
def increase (n : ℕ) := if n.Prime then (0:ℝ) else light n
lemma increase_nn (n : ℕ) : 0 ≤ increase n := by unfold increase;split;exact le_rfl;exact (light_pos _).le

namespace ArrayP
variable (a : ArrayP K)
def store (ω : a.Toss) := (a.keep ω).image a.p
lemma store_info (ω : a.Toss) {n : ℕ} (hn : n ∈ a.store ω) :
    eligible n ∧ (tick K:ℝ) ≤ Real.log n ∧ n.Prime := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  have hh := a.mark i
  exact ⟨Shape.venue_ok hh.start (Or.inl (a.prime i)),
    le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (a.pos i))) hh.left,a.prime i⟩
lemma store_zero (ω : a.Toss) : ∑ n ∈ a.store ω, increase n = 0 :=
  sum_eq_zero fun _ hi => ite_eq_left (a.store_info ω hi).2.2
lemma store_real (ω : a.Toss) : Realizes (a.keptEuler ω) (changes (a.store ω)) := by
  rw [changes,store,prod_image (a.inj_keep ω)]
  exact Realizes.prod _ _ _ fun i _ => (a.mark i).realize
lemma store_bound (ω : a.Toss) :
    a.taken ω 1 ≤ (windowCount K (a.store ω)).card := by
  let s := (a.row 1).filter fun i => ω i = true
  have he : a.taken ω 1 = (s.card:ℝ) := by
    simp [taken,s,←sum_filter]
  rw [he]
  apply Nat.cast_le.mpr
  have hs : s ⊆ a.keep ω := fun i hi =>
    a.keep_one ω (a.in_row.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  exact card_le_card_of_injOn a.p (fun i hi =>
    mem_inter.mpr ⟨mem_image_of_mem _ (hs hi),a.row_prime (mem_filter.mp hi).1⟩)
    (fun i hi j hj e => a.inj_keep ω (hs hi) (hs hj) e)

lemma shadow_row (ω : a.Toss) (hc : a.Calm ω) (j : ℕ) :
    (∑ i ∈ a.row j, shadow (a.p i)*bit (ω i)) ≤ 50*skim K j*ceilingQ K j := by
  have hs (i) (hi : i ∈ a.row j) : shadow (a.p i) ≤ skim K j := by
    rw [←a.in_row.mp hi,Shape.shadow,skim,Real.exp_le_exp]
    linarith [(a.window i).1]
  apply (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hs i hi) (bit_nonneg (ω i))).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (hc.taken j) (skim_pos K j).le).trans
  linarith only [mul_pos (skim_pos K j) (ceilingQ_pos K j)]

variable {a} {ω : a.Toss}
lemma Good.store_cost (h : a.Good M ω) : (∑ n ∈ a.store ω, shadow n) ≤ dust := by
  rw [store,sum_image (a.inj_keep ω)]
  apply (sum_le_sum_of_subset_of_nonneg (a.keep_sub ω) (fun i _ _ => (shadow_pos (a.p i)).le)).trans
  rw [voted,sum_filter]
  apply le_trans _ (h.exactRows.small_sum (fun j _ => a.shadow_row ω h.calm j))
  exact sum_le_sum fun i _ => by cases hh : ω i <;> simp [hh,bit]
end ArrayP
end Extend
end
end PartStore

section PartExtra
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K M p : ℕ} {a : ArrayP K} {ω : a.Toss}

def lightLoad (b : Batch) (v : b.key → Bool) := ∑ i, light (b.n i)*bit (v i)
lemma light_high (b : Batch) : High b.q (100*dust) (fun v => lightLoad b v ≤ 1/100) := by
  apply mostly_small b.prob (fun v => sum_nonneg fun i _ =>
    mul_nonneg (light_pos _).le (bit_nonneg _))
  rw [probE_sum _ _ (fun i v => light (b.n i)*bit (v i))]
  apply le_trans _ b.affordable
  exact sum_le_sum fun i _ => by rw [probE_const_mul,bit_expect,mul_comm]
lemma light_eq (b : Batch) {v : b.key → Bool} (hu : b.Unique v) :
    (∑ n ∈ b.extra v, light n) = lightLoad b v := by
  rw [Batch.extra,sum_image (b.inj_voted hu),voted,sum_filter,lightLoad]
  exact sum_congr rfl fun i _ => by cases h : v i <;> simp [bit,h]

namespace ArrayP
namespace Panel
def collect (h : a.Panel ω) (M : ℕ) (v : (h.bank M).key → Bool) :=
  a.store ω ∪ (h.bank M).extra v
structure Result (h : a.Panel ω) (p M : ℕ) (v : (h.bank M).key → Bool) : Prop where
  checked : Checked (reserveCost K * finalCost p) M (h.output M v)
  unique : (h.bank M).Unique v
  avoid : (h.bank M).Avoid (a.store ω) v
  cheap : lightLoad (h.bank M) v ≤ 1/100
variable {h : a.Panel ω} {v : (h.bank M).key → Bool}
lemma extra_info {n : ℕ} (hn : n ∈ (h.bank M).extra v) :
    eligible n ∧ (tick K:ℝ) ≤ Real.log n := by
  refine ⟨(h.bank M).extra_ok hn,?_⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  apply le_trans _ ((h.bank M).placed i).left
  change (tick K:ℝ) ≤ ↑(age K (i.1.val+1))
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
lemma collect_info {n : ℕ} (hn : n ∈ h.collect M v) :
    eligible n ∧ (tick K:ℝ) ≤ Real.log n := by
  rcases mem_union.mp hn with hi|hi
  · have hh := a.store_info ω hi;exact ⟨hh.1,hh.2.1⟩
  exact extra_info hi
lemma Result.candidates (hv : h.Result p M v) :
    ∑ n ∈ (h.bank M).extra v, light n ≤ 1/100 := by
  rw [light_eq _ hv.unique];exact hv.cheap
lemma Result.increase_cost (hv : h.Result p M v) :
    ∑ n ∈ h.collect M v, increase n ≤ 1/100 := by
  rw [collect,sum_union ((h.bank M).extra_disj hv.avoid),a.store_zero,zero_add]
  exact (sum_le_sum (fun i _ => show increase i ≤ light i by
    unfold increase;split;exact (light_pos _).le;exact le_rfl)).trans hv.candidates
lemma Result.shadow_cost (hv : h.Result p M v) (hs : ∑ n ∈ a.store ω, shadow n ≤ dust) :
    ∑ n ∈ h.collect M v, shadow n ≤ 1/50 := by
  rw [collect,sum_union ((h.bank M).extra_disj hv.avoid)]
  exact (add_le_add hs ((sum_le_sum fun n _ => shadow_le n).trans hv.candidates)).trans
    (by norm_num [dust])
lemma Result.real (hv : h.Result p M v) : Realizes (h.output M v) (changes (h.collect M v)) := by
  rw [output,changes,collect,prod_union ((h.bank M).extra_disj hv.avoid)]
  exact Realizes.mul (a.store_real ω)
    (realize_selected v (h.bank M).placed ((h.bank M).inj_voted hv.unique))
end Panel

theorem Good.draw (h : a.Good M ω) (hs : callCost (tick K) ≤ 2) (hp : 1 ≤ p)
    (hc : 1 ≤ (p:ℝ)*chip) : ∃ v, h.toPanel.Result p M v := by
  have ha := ((h.toPanel.bank M).avoid_high (a.store ω)).weaken h.store_cost
  have hh := (((h.output_high hs hp hc).both (h.toPanel.bank M).unique_high).both ha).both
    (light_high (h.toPanel.bank M))
  obtain ⟨v,⟨⟨ht,hu⟩,hv⟩,hw⟩ := hh.exists (by norm_num [dust])
  exact ⟨v,ht,hu,hv,hw⟩
end ArrayP
end Extend
end
end PartExtra

section PartFinite
noncomputable section
namespace Extend
open Shape Quarter Finset BH04 Filter
open scoped Classical Topology

def capital (K : ℕ) := Real.exp (0.27*blockL K)
lemma capital_pos (K : ℕ) : 0 < capital K := Real.exp_pos _
structure Ready (K : ℕ) : Prop extends Fit K where
  gridding : 4*(∑' i, summand i) ≤ blockL K
  funded : supplyGate ≤ blockL K
  cheap : callCost (tick K) ≤ 2
  scaleCost : ∃ p : ℕ, 1 ≤ p ∧ 1 ≤ (p:ℝ)*chip ∧ reserveCost K*finalCost p ≤ capital K

lemma ready_event (hRH : RiemannHypothesis) : ∀ᶠ K in atTop, Ready K := by
  obtain ⟨p,hp,hc⟩ := p_exists
  filter_upwards [fit_event hRH,head_event.eventually (eventually_ge_atTop (4*(∑' i, summand i))),
    head_event.eventually (eventually_ge_atTop supplyGate),
    (call_event 1).eventually (ge_mem_nhds (show (0:ℝ)<2 by norm_num)),
    head_event.eventually (eventually_ge_atTop (100*finalCost p))] with K h hg hf ht hu
  refine ⟨h,hg,hf,by simpa using ht,p,hp,hc,?_⟩
  have hh : finalCost p ≤ Real.exp (0.01*blockL K) :=
    (by linarith : finalCost p ≤ 0.01*blockL K+1).trans (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_left hh (reserveCost_pos K).le).trans_eq
  rw [reserveCost,capital,←Real.exp_add];congr 1;ring

structure Trial (K M : ℕ) (s : Finset ℕ) : Prop where
  info : ∀ n ∈ s, eligible n ∧ (tick K:ℝ) ≤ Real.log n
  first : supply K ≤ (windowCount K s).card
  decay : (∑ n ∈ s, shadow n) ≤ 1/50
  added : (∑ n ∈ s, increase n) ≤ 1/100
  counts : ∀ b : Bool, ∀ m : ℕ, 1 ≤ m → m ≤ M →
    |scanAF b (changes s) m| ≤ capital K*(m:ℝ)^thetaB

variable {K M : ℕ}
lemma finite_good (hr : Ready K) (hm : 1 ≤ M) : ∃ s, Trial K M s := by
  let a := table hr.toStrong M
  obtain ⟨ω,hg⟩ := ArrayP.good_exists (table_exact hr.toStrong M) (table_priced hr.toStrong M)
    hr.toFit hr.gridding
  obtain ⟨p,hp,hc,hb⟩ := hr.scaleCost
  obtain ⟨v,hv⟩ := hg.draw hr.cheap hp hc
  refine ⟨hg.toPanel.collect M v,fun _ hn => ArrayP.Panel.collect_info hn,?_,
    hv.shadow_cost hg.store_cost,hv.increase_cost,?_⟩
  · apply ((hg.taken_one hm hr.funded).trans (a.store_bound ω)).trans
    apply Nat.cast_le.mpr
    exact card_le_card (inter_subset_inter_right subset_union_left)
  intro b m hh hl
  exact (hv.real.tracks.bound hv.checked b hh hl).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
end Extend
end
end PartFinite

section PartInfinite
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K M N n : ℕ} {s : Finset ℕ} {R : ℕ → Bool}
def early (K : ℕ) (R : ℕ → Bool) := (yard K 1).filter fun n => R n = true
structure Stack (K : ℕ) (R : ℕ → Bool) : Prop where
  ready : Ready K
  info : ∀ n, R n = true → eligible n ∧ (tick K:ℝ) ≤ Real.log n
  first : supply K ≤ (early K R).card
  decay : ∀ N, ∑ n ∈ sectionAt R N, shadow n ≤ 1/50
  added : ∀ N, ∑ n ∈ sectionAt R N, increase n ≤ 1/100
  test : tested (capital K) (quotient R)
lemma yard_upper (hn : n ∈ yard K 1) : (n:ℝ) ≤ Real.exp (blockL K+1) := by
  simpa [ceilL] using (in_zone.mp (in_yard.mp hn).1).2
lemma yard_lower (hn : n ∈ yard K 1) : Real.exp (blockL K) ≤ n := by
  simpa [ledge] using (in_zone.mp (in_yard.mp hn).1).1
lemma Trial.extract (h : Trial K M s) (he : ∀ n ≤ N, n ∈ s ↔ R n = true) :
    ((∑ n ∈ sectionAt R N, shadow n) ≤ 1/50 ∧ (∑ n ∈ sectionAt R N, increase n) ≤ 1/100) ∧
      Agree N (changes s) (quotient R) := by
  have hh : sectionAt R N ⊆ s := fun i hi =>
    (he i (mem_section.mp hi).2.1).mpr (mem_section.mp hi).2.2
  have hl (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide : 2 ≤ 10) (h.info i hi).1.1
  exact ⟨⟨(sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => (shadow_pos i).le)).trans h.decay,
    (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => increase_nn i)).trans h.added⟩,
    (changes_subset hh hl (fun i hi hu => mem_section.mpr ⟨hl i hi,hu,(he i hu).mp hi⟩)).trans
      (local_quotient R N)⟩

theorem stack_exists (h : Ready K) : ∃ R, Stack K R := by
  choose s hs using (fun B => finite_good h (Nat.succ_pos B))
  obtain ⟨R,hr⟩ := diagonal s
  refine ⟨R,h,?_,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨B,_,he⟩ := hr n
    exact (hs B).info n ((he n le_rfl).mpr hn)
  · obtain ⟨B,_,he⟩ := hr ⌊Real.exp (blockL K+1)⌋₊
    apply (hs B).first.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hu,hv⟩ := mem_inter.mp hn
    exact mem_filter.mpr ⟨hv,(he n (Nat.le_floor (yard_upper hv))).mp hu⟩
  · intro N
    obtain ⟨B,_,he⟩ := hr N
    exact ((hs B).extract he).1.1
  · intro N
    obtain ⟨B,_,he⟩ := hr N
    exact ((hs B).extract he).1.2
  · intro b m hm
    obtain ⟨B,hB,he⟩ := hr m
    rw [←((hs B).extract he).2.scan b le_rfl]
    exact (hs B).counts b m hm (by omega)
namespace Stack
variable (h : Stack K R)
include h
lemma valid (n : ℕ) (hn : R n = true) : eligible n := (h.info n hn).1
lemma small_one (M : ℕ) : massOne M (quotient R) ≤ 1.1 := by
  have hh : massOne M (quotient R) = massOne M (changes (sectionAt R M)) :=
    sum_congr rfl fun n hn => by rw [local_quotient R M n (mem_Icc.mp hn).2]
  rw [hh]
  apply (mass_product M _ (fun n hn => (mem_section.mp hn).1)).trans
  apply (Real.exp_le_exp.mpr (show 2 * ∑ n ∈ sectionAt R M, shadow n ≤ 0.04 by
    linarith [h.decay M])).trans
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
lemma summable : Summable (fun i : ℕ => |quotient R i| / i) := summable_mass_one h.small_one
end Stack
end Extend
end
end PartInfinite
