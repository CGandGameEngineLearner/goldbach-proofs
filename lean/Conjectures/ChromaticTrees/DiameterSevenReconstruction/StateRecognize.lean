import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroIncRecover

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateObstruction
/-!
# The final degree obstruction when a centre could be replaced

A zero child with row {1} contributes an edge with both endpoints
of original degree two. Such an edge is impossible if both opposite
centres have degree at least three and no terminal under a child
has label one. Direct terminals at the centres do not affect this
test, nor do any of the original leaf edges.
-/

noncomputable section
namespace D7.State
open D7.Trunk

lemma in_sum_map {α β : Type} (s : Multiset α) (f : α → Multiset β) (p : β) :
    p ∈ (s.map f).sum ↔ ∃ a ∈ s, p ∈ f a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add,ih]
    simp

lemma ends_one (a b : ℕ) : (1,1) = ends a b ↔ a=1 ∧ b=1 := by
  by_cases h : a ≤ b <;> simp [ends,h,eq_comm,and_comm]

lemma under_star (v : Trunk.Star) : (1,1) ∉ under 1 v := by
  change (1,1) ∉ (v.map fun _ : Unit => ends v.card 0 ::ₘ (0 : EdgeList)).sum
  rw [in_sum_map]
  simp [ends_one]

lemma under_limb (b : Limb) :
    (1,1) ∈ under 2 b ↔ b.card=1 ∧ 1 ∈ row b := by
  change (1,1) ∈ (b.map fun a : Trunk.Star => ends b.card a.card ::ₘ under 1 a).sum ↔ _
  rw [in_sum_map]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨hb,hc⟩ := (ends_one _ _).mp ((Multiset.mem_cons.mp e).resolve_right (under_star a))
    refine ⟨hb,Multiset.mem_map.mpr ⟨a,Multiset.mem_filter.mpr ⟨ha,?_⟩,hc⟩⟩
    exact Multiset.card_pos.mp (by omega)
  rintro ⟨h,he⟩
  obtain ⟨a,ha,hc⟩ := Multiset.mem_map.mp he
  exact ⟨a,(Multiset.mem_filter.mp ha).1,
    Multiset.mem_cons.mpr (.inl ((ends_one _ _).mpr ⟨h,hc⟩))⟩

lemma within_one (s : Side) : (1,1) ∈ within (n:=2) s ↔
    ∃ b ∈ s, (s.card=1 ∧ b.card=1) ∨ (b.card=1 ∧ 1 ∈ row b) := by
  change (1,1) ∈ (s.map fun b : Limb => ends s.card b.card ::ₘ under 2 b).sum ↔ _
  simp only [in_sum_map,Multiset.mem_cons,ends_one,under_limb]

lemma witness_one {s : Side} (h : ({1}:Row) ∈ zeroRows s) :
    (1,1) ∈ within (n:=2) s := by
  obtain ⟨b,hb,hr⟩ := Multiset.mem_map.mp h
  obtain ⟨hc,hl⟩ := Multiset.mem_filter.mp hb
  refine (within_one s).mpr ⟨b,(Multiset.mem_filter.mp hc).1,.inr ⟨?_,?_⟩⟩
  · rw [←total_size,hl,hr,Multiset.card_singleton,zero_add]
  rw [hr]; simp

lemma avoid_one {s : Side} (hs : s.card ≠ 1) (he : 1 ∉ tips s) :
    (1,1) ∉ within (n:=2) s := by
  intro h
  obtain ⟨b,hb,hp⟩ := (within_one s).mp h
  rcases hp with ⟨hc,_⟩|⟨_,hr⟩
  · exact hs hc
  exact he ((in_sum_map s row 1).mpr ⟨b,hb,hr⟩)

theorem final_obstruction {s t u w : Side} (m : Match s t u w)
    (h : ({1}:Row) ∈ zeroRows s + zeroRows t)
    (hu : u.card ≠ 1) (hw : w.card ≠ 1) (he : 1 ∉ tips u + tips w) : False := by
  have hm : (1,1) ∈ degreePairs (n:=2) s t := by
    apply Multiset.mem_cons_of_mem
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp witness_one witness_one)
  rw [degree_pairs_eq m.cuts] at hm
  change (1,1) ∈ ends u.card w.card ::ₘ (within (n:=2) u + within (n:=2) w) at hm
  rw [Multiset.mem_cons,ends_one,Multiset.mem_add] at hm
  rw [Multiset.mem_add,not_or] at he
  rcases hm with ⟨e,_⟩|e|e
  · exact hu e
  · exact avoid_one hu he.1 e
  exact avoid_one hw he.2 e

end D7.State
end

-- Original module D7.StateJet
/-!
# The first variation in x at v = x

At x = ε with ε² = 0, write y and z as constants and
g as g₀(1+ε). The cut comparison extends to this ring directly:
the original leaf factor is a unit whenever 1+g₀ is nonzero.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def fixed (u : ℚ) : Jet := flow u 0
def tick : Jet := DualNumber.eps

lemma tick_fst : tick.fst = 0 := rfl
lemma tick_snd : tick.snd = 1 := rfl
lemma fixed_fst (a : ℚ) : (fixed a).fst = a := rfl
lemma fixed_snd (a : ℚ) : (fixed a).snd = 0 := mul_zero _
lemma fixed_one : fixed 1 = 1 := flow_one

lemma fixed_mul (a b : ℚ) : fixed a * fixed b = fixed (a*b) := by
  rw [fixed,fixed,flow_mul,zero_add,fixed]

lemma fixed_pow (a : ℚ) (i : ℕ) : fixed a ^ i = fixed (a^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,fixed_one]
  | succ i ih => rw [pow_succ,ih,fixed_mul,pow_succ]

lemma fixed_add (a b : ℚ) : fixed a + fixed b = fixed (a+b) := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [TrivSqZeroExt.snd_add,fixed_snd,fixed_snd,fixed_snd,add_zero]

lemma tick_times (p : Jet) : tick * p = tick * fixed p.fst := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [DualNumber.snd_mul,DualNumber.snd_mul,tick_fst,zero_mul,zero_mul,fixed_fst]

lemma tick_increment {u : ℚ} (hu : u ≠ 0) (a : ℚ) (p : Jet) :
    flow u a + tick * p = flow u (a+p.fst/u) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,tick_fst,zero_mul,add_zero,flow_fst,flow_fst]
  rw [TrivSqZeroExt.snd_add,DualNumber.snd_mul,tick_fst,tick_snd,flow_snd,flow_snd]
  field_simp
  ring

lemma flow_mix {u v : ℚ} (h : u+v ≠ 0) (a b : ℚ) :
    flow u a + flow v b = flow (u+v) ((u*a+v*b)/(u+v)) := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [TrivSqZeroExt.snd_add,flow_snd,flow_snd,flow_snd,mul_div_cancel₀ _ h]

lemma flow_prod {α : Type} (s : Multiset α) (f g : α → ℚ) :
    (s.map fun i => flow (f i) (g i)).prod =
      flow (s.map f).prod (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [flow_one]
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,flow_mul,Multiset.map_cons,
      Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons]

lemma first_prod {α : Type} (s : Multiset α) (f : α → Jet) :
    (s.map f).prod.fst = (s.map fun i => (f i).fst).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,TrivSqZeroExt.fst_mul,ih,
      Multiset.map_cons,Multiset.prod_cons]

lemma flow_cancel {p q r : Jet} (hp : p.fst ≠ 0) (he : p*q=p*r) : q=r := by
  have e := congrArg TrivSqZeroExt.fst he
  rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_mul] at e
  have he' := mul_left_cancel₀ hp e
  refine TrivSqZeroExt.ext he' ?_
  have h := congrArg TrivSqZeroExt.snd he
  rw [DualNumber.snd_mul,DualNumber.snd_mul,he'] at h
  exact mul_left_cancel₀ hp (add_right_cancel h)

def perturbed (y z g : ℚ) (s t : Side) :=
  scaledCore (n:=2) tick tick (fixed y) (fixed z) (flow g 1) s t

theorem perturbed_eq {s t u w : Side} (m : Match s t u w) (y z g : ℚ)
    (hg : 0 < g) (h : y+g = z*(1+g)) : perturbed y z g s t = perturbed y z g u w := by
  have he : fixed y * (1+tick) + flow g 1 = fixed z * (1+tick+flow g 1) := by
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_one,
        tick_fst,flow_fst,fixed_fst,add_zero,mul_one,h]
    simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul,TrivSqZeroExt.snd_one,
      fixed_snd,fixed_fst,tick_snd,flow_snd,zero_mul,mul_one,zero_add,add_zero,h]
  have e := congrArg (evaluate (vertex tick (fixed y) (flow g 1))
    (extra tick tick (fixed y) (flow g 1))) m.cuts
  have hc := leaves_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts
  rw [three_states _ _ _ _ _ he (n:=2) s t,three_states _ _ _ _ _ he (n:=2) u w,hc] at e
  refine flow_cancel ?_ e
  have hpow (p : Jet) (k : ℕ) : (p^k).fst = p.fst^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,TrivSqZeroExt.fst_mul,ih,pow_succ]
  rw [hpow,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_one,tick_fst,flow_fst]
  positivity

end D7.State
end

-- Original module D7.StateLocal
/-!
# Local contributions to the first variation

A zero vertex of weight d changes the contribution of a selected
positive neighbour by ratio(d)/y. Its own variation is bias(d).
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def labelsAt (z : ℚ) (c : Row) := (c.map fun i => z^i).sum
def normal (y g : ℚ) (d : ℕ) := 1+g*y^d
def ratio (y g : ℚ) (d : ℕ) := (y+g*y^d)/normal y g d
def bias (y g : ℚ) (d : ℕ) := (1+g)*y^d/normal y g d

def litScore (y z : ℚ) (a : Tag) := labelsAt z a.2 + y^a.2.card*z^a.1
def darkScore (c : Row) := bias y g c.card + ratio y g c.card * labelsAt z c / y

lemma normal_pos {y g : ℚ} (hy : 0 < y) (hg : 0 < g) (d : ℕ) : 0 < normal y g d := by
  unfold normal
  positivity

lemma terminal_jet (c : Row) : terminalProd tick (fixed z) c = flow 1 (labelsAt z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,labelsAt,flow_one]
  | cons i c ih =>
    have h : 1 + tick * fixed z ^ i = flow 1 (z^i) := by
      rw [←flow_one,tick_increment one_ne_zero,fixed_pow,fixed_fst,zero_add,div_one]
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,h,ih,flow_mul,one_mul]
    simp [labelsAt]

lemma star_jet (hy : 0 < y) (c : Row) :
    starProd tick (fixed y) (fixed z) c = flow (y^c.card) (labelsAt z c / y) := by
  induction c using Multiset.induction_on with
  | empty => simp [starProd,labelsAt,flow_one]
  | cons i c ih =>
    have h : fixed y + tick * fixed z ^ i = flow y (z^i/y) := by
      rw [fixed,tick_increment hy.ne',fixed_pow,fixed_fst,zero_add]
    rw [starProd,Multiset.map_cons,Multiset.prod_cons,←starProd,h,ih,
      flow_mul,Multiset.card_cons,pow_succ']
    simp [labelsAt,add_div]

lemma lit_jet (a : Tag) :
    litTerm tick tick (fixed y) (fixed z) tick a = flow 1 (litScore y z a) := by
  rw [litTerm,terminal_jet,fixed_pow,fixed_pow,
    mul_assoc tick, mul_assoc tick, tick_increment one_ne_zero]
  simp [TrivSqZeroExt.fst_mul,flow_fst,fixed_fst,litScore]

lemma dark_jet (hy : 0 < y) (hg : 0 < g) (c : Row) :
    darkTerm tick tick (fixed y) (fixed z) (flow g 1) 1 tick c =
      flow (normal y g c.card) (darkScore y z g c) := by
  rw [darkTerm,one_mul,terminal_jet,fixed_pow,mul_assoc tick,
    tick_increment one_ne_zero,star_jet y z hy,flow_mul,
    flow_mix (normal_pos hy hg c.card).ne']
  simp only [TrivSqZeroExt.fst_mul,flow_fst,fixed_fst,mul_one,div_one]
  unfold darkScore ratio bias normal
  congr 1
  have h : 1+g*y^c.card ≠ 0 := (normal_pos hy hg _).ne'
  field_simp
  ring

lemma dark_selected (hy : 0 < y) (hg : 0 < g) (c : Row) :
    (darkTerm tick tick (fixed y) (fixed z) (flow g 1) (fixed y) tick c).fst =
      normal y g c.card * ratio y g c.card := by
  rw [darkTerm,terminal_jet,star_jet y z hy,fixed_pow]
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,fixed_fst,tick_fst,flow_fst,
    zero_mul,add_zero,mul_one,ratio,mul_div_cancel₀ _ (normal_pos hy hg _).ne']

end D7.State
end

-- Original module D7.StateOrdinary
/-!
# The ordinary states of a centre at first order

With x = v = ε each positive child contributes the sum of the
variations of its terminals and of its own selection. A zero child
contributes the value in StateLocal, with a nonzero constant factor.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def denoms (y g : ℚ) (s : Row) := (s.map (normal y g)).prod
def ratios (y g : ℚ) (s : Row) := (s.map (ratio y g)).prod
def costs (s : Side) :=
  labelsAt z (direct s) + ((positive s).map (litScore y z)).sum +
    ((zeroRows s).map (darkScore y z g)).sum

def choiceWeight (s : Side) :=
  y^effective s * z^Trunk.leaves s * ratios y g (widths s)

def varied (s : Side) := upperThree tick tick (fixed y) (fixed z) (flow g 1) s

lemma denoms_pos {y g : ℚ} (hy : 0 < y) (hg : 0 < g) (s : Row) :
    0 < denoms y g s := by
  induction s using Multiset.induction_on with
  | empty => simp [denoms]
  | cons d s ih =>
    rw [denoms,Multiset.map_cons,Multiset.prod_cons,←denoms]
    exact mul_pos (normal_pos hy hg _) ih

lemma varied_zero (hy : 0 < y) (hg : 0 < g) (s : Side) :
    varied y z g s 0 = flow (denoms y g (widths s)) (costs y z g s) := by
  rw [varied,(upper_states _ _ _ _ _ s).1,leftState,ordinaryTerm,terminal_jet]
  have e := funext (lit_jet y z)
  have h := funext (dark_jet y z g hy hg)
  rw [e,h,flow_prod,flow_prod,flow_mul,flow_mul,Multiset.map_const',
    Multiset.prod_replicate,one_pow,one_mul,one_mul,costs,denoms,widths,Multiset.map_map]
  rfl

lemma varied_one (hy : 0 < y) (hg : 0 < g) (s : Side) :
    (varied y z g s 1).fst = denoms y g (widths s) * choiceWeight y z g s := by
  rw [varied,(upper_states _ _ _ _ _ s).2,rightState,ordinaryTerm,terminal_jet,
    fixed_pow,fixed_pow]
  simp only [TrivSqZeroExt.fst_mul,fixed_fst,flow_fst,first_prod,
    lit_jet,dark_selected y z g hy hg,Multiset.map_const',Multiset.prod_replicate,one_pow,
    Multiset.prod_map_mul,choiceWeight,denoms,ratios,widths,Multiset.map_map,Function.comp_def]
  ring

def positiveContribution (s : Side) :=
  costs y z g s + choiceWeight y z g s

lemma varied_positive (hy : 0 < y) (hg : 0 < g) (s : Side) :
    varied y z g s 0 + tick * varied y z g s 1 =
      flow (denoms y g (widths s)) (positiveContribution y z g s) := by
  rw [varied_zero y z g hy hg,tick_increment (denoms_pos hy hg _).ne',
    varied_one y z g hy hg,mul_div_cancel_left₀ _ (denoms_pos hy hg _).ne',positiveContribution]

lemma denoms_add (c d : Row) : denoms y g (c+d) = denoms y g c * denoms y g d := by
  simp [denoms]

lemma ratios_add (c d : Row) : ratios y g (c+d) = ratios y g c * ratios y g d := by
  simp [ratios]

lemma positive_variation (hy : 0 < y) (hg : 0 < g) {s t : Side}
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    perturbed y z g s t = flow (y * denoms y g (widths s + widths t))
      (positiveContribution y z g s + positiveContribution y z g t) := by
  have a : varied y z g s 2 = 0 := no_third _ _ _ _ _ hs
  have b : varied y z g t 2 = 0 := no_third _ _ _ _ _ ht
  change joined tick tick (fixed y) (flow g 1) (varied y z g s) (varied y z g t) = _
  calc
    _ = fixed y * ((varied y z g s 0 + tick * varied y z g s 1) *
        (varied y z g t 0 + tick * varied y z g t 1)) := by
          simp only [joined,Fin.sum_univ_three,vertex,transfer,a,b]
          simp
          ring
    _ = _ := by
      rw [varied_positive y z g hy hg,varied_positive y z g hy hg,fixed,flow_mul,flow_mul,
        zero_add,denoms_add]

end D7.State
end

-- Original module D7.StateStarInput
/-!
# A zero centre with no zero neighbours

In the third state the positive neighbours of the centre lose a
factor y on selection. A terminal below a positive child keeps
its weight, because it is not adjacent to that centre.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def starLit (y z : ℚ) (a : Tag) := labelsAt z a.2 + y^a.2.card*z^a.1/y
def thirdCost (y z : ℚ) (s : Side) :=
  labelsAt z (direct s) / y + ((positive s).map (starLit y z)).sum

lemma bright_neighbours {s : Side} (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    ∀ b ∈ s, Trunk.label b ≠ 0 := by
  intro b hb h
  have hn : b ≠ 0 := fun e => Multiset.count_eq_zero.mp hs (e ▸ hb)
  have hr : row b ≠ 0 := by
    intro e
    apply hn
    rw [simple_eq e,h,Multiset.replicate_zero]
  have hm : (row b).card ∈ widths s :=
    Multiset.mem_map.mpr ⟨row b,Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hb,hr⟩,h⟩,rfl⟩,rfl⟩
  rw [hw] at hm
  exact Multiset.notMem_zero _ hm

lemma star_child (hy : 0 < y) {b : Limb} (h : Trunk.label b ≠ 0) :
    message tick tick (fixed y) (fixed z) (flow g 1) 2 b 2 =
      flow y (starLit y z (tag b)) := by
  have hn : b ≠ 0 := by rintro rfl; exact h (by simp [Trunk.label])
  obtain ⟨a,c,d⟩ := three_below tick tick (fixed y) (fixed z) (flow g 1) b
  rw [three_limb _ _ _ _ _ hn]
  simp only [transfer,Matrix.cons_val_two]
  change fixed y * lowThree tick tick (fixed y) (fixed z) (flow g 1) b 0 +
    tick * lowThree tick tick (fixed y) (fixed z) (flow g 1) b 1 - _ = _
  rw [a,c,d,zero_pow h,zero_mul,mul_zero,sub_zero,terminal_jet,fixed_pow,fixed_pow,
    fixed,flow_mul,mul_one,zero_add,tick_increment hy.ne']
  simp [TrivSqZeroExt.fst_mul,fixed_fst,flow_fst,starLit,tag]

lemma star_cost_cons {b : Limb} (h : Trunk.label b ≠ 0) (s : Side) :
    thirdCost y z (b ::ₘ s) = starLit y z (tag b) + thirdCost y z s := by
  have hn : b ≠ 0 := by rintro rfl; exact h (by simp [Trunk.label])
  by_cases e : row b=0
  · simp [thirdCost,direct,active,labelsAt,positive,children,starLit,tag,hn,e]
    ring
  simp [thirdCost,direct,active,positive,children,h,hn,e,add_left_comm]

lemma star_input (hy : 0 < y) {s : Side} (h : ∀ b ∈ s, Trunk.label b ≠ 0) :
    varied y z g s 2 = flow (y^degree s) (thirdCost y z s) := by
  unfold varied
  induction s using Multiset.induction_on with
  | empty =>
    simp [upperThree,thirdCost,degree,active,direct,positive,children,labelsAt,flow_one]
  | cons b s ih =>
    have hb := h b (Multiset.mem_cons_self _ _)
    have hn : b ≠ 0 := by rintro rfl; exact hb (by simp [Trunk.label])
    have hd : degree (b ::ₘ s) = degree s+1 := by simp [degree,active,hn]
    rw [upper_cons,star_child y z g hy hb,ih (fun c hc => h c (Multiset.mem_cons_of_mem hc)),
      flow_mul,star_cost_cons y z hb,hd,pow_succ']

lemma varied_no_dark (hy : 0 < y) (hg : 0 < g) {s : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    varied y z g s 0 + tick * varied y z g s 1 =
      flow 1 (costs y z g s + y^degree s) := by
  have he : effective s = degree s := by
    rw [effective,direct_total,hw,Multiset.card_zero]
    omega
  rw [varied_positive y z g hy hg,positiveContribution,choiceWeight,hs,he,hw]
  simp [ratios,denoms]

end D7.State
end

-- Original module D7.StateRival
/-!
# The first variation with one zero centre

The opposite positive centre is adjacent to the zero centre as well
as to its own zero children. Its selection receives the same factor
ratio/y as any other positive neighbour.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def zeroContribution (s : Side) :=
  bias y g (degree s) +
    (costs y z g s + g*y^degree s * thirdCost y z s) / normal y g (degree s)

def oppositeContribution (s t : Side) :=
  costs y z g t + ratio y g (degree s) * choiceWeight y z g t / y

lemma zero_input (hy : 0 < y) (hg : 0 < g) {s : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    varied y z g s 0 + tick * varied y z g s 1 + flow g 1 * varied y z g s 2 =
      flow (normal y g (degree s)) (zeroContribution y z g s) := by
  rw [varied_no_dark y z g hy hg hs hw,star_input y z g hy (bright_neighbours hs hw),
    flow_mul,flow_mix (normal_pos hy hg _).ne',zeroContribution,bias,normal]
  congr 1
  rw [←add_div]
  ring_nf

lemma zero_other (hy : 0 < y) (hg : 0 < g) {s : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    (fixed y * (varied y z g s 0 + tick * varied y z g s 1) + flow g 1 * varied y z g s 2).fst =
      y + g*y^degree s := by
  rw [varied_no_dark y z g hy hg hs hw,star_input y z g hy (bright_neighbours hs hw)]
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,flow_fst,fixed_fst,mul_one]

lemma central_jet (u v : Vector3 Jet) (h : v 2 = 0) :
    joined tick tick (fixed y) (flow g 1) u v =
      fixed y * ((u 0 + tick * u 1 + flow g 1 * u 2) * v 0) +
      tick * ((fixed y * (u 0 + tick * u 1) + flow g 1 * u 2) * v 1) := by
  simp [joined,vertex,transfer,Fin.sum_univ_three,h]
  ring

theorem zero_variation (hy : 0 < y) (hg : 0 < g) {s t : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) (ht : Trunk.leaves t ≠ 0) :
    perturbed y z g s t =
      flow (y * denoms y g (degree s ::ₘ widths t))
        (zeroContribution y z g s + oppositeContribution y z g s t) := by
  have h : varied y z g t 2 = 0 := no_third _ _ _ _ _ ht
  change joined tick tick (fixed y) (flow g 1) (varied y z g s) (varied y z g t) = _
  have hp := normal_pos hy hg (degree s)
  have hq := denoms_pos hy hg (widths t)
  rw [central_jet y g _ _ h,zero_input y z g hy hg hs hw,varied_zero y z g hy hg,
    fixed,flow_mul,flow_mul,zero_add,tick_increment (mul_pos hy (mul_pos hp hq)).ne',
    TrivSqZeroExt.fst_mul,←fixed,zero_other y z g hy hg hs hw,varied_one y z g hy hg,
    oppositeContribution,ratio]
  have e : denoms y g (degree s ::ₘ widths t) =
      normal y g (degree s) * denoms y g (widths t) := by simp [denoms]
  rw [e]
  congr 1
  field_simp
  ring

lemma independent_weights {s t u w : Side} (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0) :
    widths s + widths t = degree u ::ₘ widths w := by
  have h := m.weights
  rw [config_pool,config_pool] at h
  simpa [zside,zhead,hs,ht,hu,hd,hw,Multiset.singleton_add] using h

theorem variation_eq {s t u w : Side} (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0)
    (hy : 0 < y) (hg : 0 < g) (he : y+g=z*(1+g)) :
    positiveContribution y z g s + positiveContribution y z g t =
      zeroContribution y z g u + oppositeContribution y z g u w := by
  have eq := perturbed_eq m y z g hg he
  rw [positive_variation y z g hy hg hs ht,zero_variation y z g hy hg hu hd hw] at eq
  exact flow_inj (mul_pos hy (denoms_pos hy hg _)) eq

end D7.State
end

-- Original module D7.StateAlternative
/-!
# The only possible change of centre status

Count the nonsingleton components in the positive forest. A pair of
positive centres contributes exactly one such component. If one
centre becomes zero, its children give disjoint nontrivial stars.
The other centre is then isolated, and the first tree has no positive
children. No diameter calculation for a component is required.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def large (n : ℕ) : ℕ := if 1 < n then 1 else 0
def nonsingletons (s : Multiset Zero.Component) := (s.map fun c => large c.order).sum

lemma nontrivial_add (s t : Multiset Zero.Component) :
    nonsingletons (s+t) = nonsingletons s + nonsingletons t := by simp [nonsingletons]

lemma nontrivial_singles (s : Side) : nonsingletons (Zero.singletonParts s) = 0 := by
  simp [nonsingletons,Zero.singletonParts,Zero.singletonPart,large]

lemma nontrivial_stars (s : Side) :
    nonsingletons ((Zero.posStars s).map Zero.starPart) = (positive s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [nonsingletons,Zero.posStars,positive,children]
  | cons b s ih =>
    rw [Zero.posStars_cons]
    by_cases h : Trunk.label b=0
    · rw [ite_eq_left h,ih]
      by_cases hr : row b = 0 <;> simp [positive,children,h,hr]
    rw [ite_eq_right h,Multiset.map_cons,nonsingletons,Multiset.map_cons,Multiset.sum_cons,
      ←nonsingletons,ih]
    have e : (Zero.starPart (Trunk.star (row b).card)).order = 1+(row b).card := by
      simp [Zero.starPart,Zero.starOrder,Trunk.star]
    rw [e]
    by_cases hr : row b=0
    · simp [positive,children,hr,large]
    have hp := Multiset.card_pos.mpr hr
    simp [positive,children,hr,h,large,hp,add_comm]

lemma one_component {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    nonsingletons (Zero.positiveParts s t) = 1 := by
  have h : 1 < Zero.rootOrder s + Zero.rootOrder t := by
    have := (Zero.tree_root s).pos
    have := (Zero.tree_root t).pos
    omega
  rw [Zero.positiveParts,ite_eq_right hs,ite_eq_right ht,nontrivial_add,nontrivial_add,
    nontrivial_singles,nontrivial_singles]
  simp [nonsingletons,Zero.pairPart,large,h]

lemma split_components {u : Side} (w : Side) (hu : Trunk.leaves u = 0) :
    nonsingletons (Zero.positiveParts u w) =
      (positive u).card + large (Zero.rootOrder w) := by
  rw [Zero.positiveParts,ite_eq_left hu,Zero.apart,nontrivial_add,nontrivial_stars]
  have h : nonsingletons (Zero.rootPart w ::ₘ Zero.singletonParts w) =
      large (Zero.rootOrder w) + nonsingletons (Zero.singletonParts w) := by
    simp [nonsingletons,Zero.rootPart]
  rw [h,nontrivial_singles,add_zero]

structure Alternative (s t u w : Side) (j : Tag) : Prop where
  compare : Match s t u w
  left : Trunk.leaves s ≠ 0
  right : Trunk.leaves t ≠ 0
  gone : Trunk.leaves u = 0
  free : widths u = 0
  kept : Trunk.leaves w ≠ 0
  first : positive s = 0
  second : positive t = 0
  single : positive u = {j}
  lone : effective w = 0

variable {s t u w : Side}

lemma alternative_of_match (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0) :
    ∃ j, Alternative s t u w j := by
  have h := Zero.recover_components m (.inl ⟨hs,ht⟩) (.inr (.inl ⟨hu,hd,hw⟩))
  have hc := congrArg (fun z => (z.map fun p => large p.1).sum) h
  simp only [Multiset.map_map] at hc
  change nonsingletons (Zero.positiveParts s t) = nonsingletons (Zero.positiveParts u w) at hc
  rw [one_component hs ht,split_components w hu] at hc
  have hp := Multiset.card_pos.mpr m.left'
  rw [zero_child_count,hd,Multiset.card_zero] at hp
  have hn : (positive u).card=1 := by omega
  have hr : ¬1 < Zero.rootOrder w := by
    intro hl
    rw [large,ite_eq_left hl] at hc
    omega
  rw [Zero.root_order] at hr
  obtain ⟨a,b⟩ := Zero.no_posStars (s:=w) (by omega)
  have cnt := m.count
  rw [allChildren,allChildren,Multiset.card_add,Multiset.card_add,child_profile,child_profile,
    child_profile,child_profile,a,hd,Multiset.card_zero,Multiset.card_zero] at cnt
  have widthsEq := congrArg Multiset.card (independent_weights m hs ht hu hd hw)
  rw [Multiset.card_add,Multiset.card_cons] at widthsEq
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp hn
  refine ⟨j,m,hs,ht,hu,hd,hw,Multiset.card_eq_zero.mp (by omega),
    Multiset.card_eq_zero.mp (by omega),hj,?_⟩
  simp [effective,a,b]

end D7.State
end

-- Original module D7.StateAlternativeData
/-!
# Bookkeeping in the alternative configuration

The replacement child has one more terminal than the combined direct
terminal lists of the first tree. This follows from the zero weights
and the total terminal count. The total leaf labels are also fixed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side} {j : Tag}

lemma width_empty {s : Side} (h : widths s = 0) : zeroRows s = 0 :=
  Multiset.map_eq_zero.mp h

lemma tip_split (s : Side) :
    tips s = (zeroRows s).sum + ((positive s).map Prod.snd).sum := by
  rw [tips_eq,←split_children,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
  simp

lemma child_leaf_sum (s : Side) :
    (((childData s).map childType).map Prod.snd).sum = ((positive s).map Prod.fst).sum := by
  rw [←split_children,Multiset.map_add,Multiset.map_add,Multiset.sum_add]
  simp [Multiset.map_map,Function.comp_def,childType,Multiset.map_const']

lemma dark_total (s : Side) : darkCount s = (widths s).sum := rfl

lemma dark_size (s : Side) : (zeroRows s).sum.card = (widths s).sum := by
  unfold widths
  generalize zeroRows s = c
  induction c using Multiset.induction_on with
  | empty => simp
  | cons b c ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Multiset.card_add,ih]

lemma Alternative.widths_eq (h : Alternative s t u w j) :
    widths s + widths t = degree u ::ₘ widths w :=
  independent_weights h.compare h.left h.right h.gone h.free h.kept

lemma Alternative.degree_eq (h : Alternative s t u w j) :
    degree u = (direct u).card + 1 := by
  rw [direct_total,h.free,h.single,Multiset.card_singleton,Multiset.card_zero]
  omega

lemma Alternative.tip_eq (h : Alternative s t u w j) :
    direct s + (zeroRows s).sum + (direct t + (zeroRows t).sum) =
      direct u + j.2 + (zeroRows w).sum := by
  obtain ⟨d,p⟩ := bare_parts h.lone
  have e := h.compare.tips
  simp only [terminals,tip_split,h.first,h.second,h.single,width_empty h.free,d,p,
    Multiset.map_zero,Multiset.sum_zero,zero_add,add_zero,Multiset.map_singleton,
    Multiset.sum_singleton] at e
  exact e

lemma Alternative.size (h : Alternative s t u w j) :
    j.2.card = (direct s).card + (direct t).card + 1 := by
  have hc := congrArg Multiset.card h.tip_eq
  simp only [Multiset.card_add,dark_size] at hc
  have he := congrArg Multiset.sum h.widths_eq
  rw [Multiset.sum_add,Multiset.sum_cons,h.degree_eq] at he
  omega

lemma Alternative.labels (h : Alternative s t u w j) :
    Trunk.leaves s + Trunk.leaves t = Trunk.leaves w + j.1 := by
  have e := congrArg (fun k => (k.map Prod.snd).sum) h.compare.interior
  simp only [inner,centres,allChildren,Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,
    Multiset.sum_singleton,child_leaf_sum,centreType,h.gone,h.first,h.second,h.single,
    (bare_parts h.lone).2,Multiset.map_zero,Multiset.sum_zero,add_zero,zero_add] at e
  exact e

lemma Alternative.terminal_sum (h : Alternative s t u w j) :
    (direct s).sum + (zeroRows s).sum.sum + ((direct t).sum + (zeroRows t).sum.sum) =
      (direct u).sum + j.2.sum + (zeroRows w).sum.sum := by
  simpa only [Multiset.sum_add] using congrArg Multiset.sum h.tip_eq

lemma Alternative.counts (h : Alternative s t u w j) :
    (widths s).sum + (widths t).sum = degree u + (widths w).sum := by
  simpa only [Multiset.sum_add,Multiset.sum_cons] using congrArg Multiset.sum h.widths_eq

lemma Alternative.count_pos (h : Alternative s t u w j) : 0 < (widths s).card := by
  have e := Multiset.card_pos.mpr h.compare.left
  rw [zero_child_count,h.first,Multiset.card_zero,add_zero] at e
  exact e

end D7.State
end

-- Original module D7.StateVariation
/-!
# Removing the common variation of the zero vertices

Multiply the normalized first variation by y. Each positive terminal
under a zero vertex of weight p contributes ratio(p) times its label
monomial. The additive sum of the biases is common by the known
multiset of zero weights.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def darkTotal (z : ℚ) (r : ℕ → ℚ) (s : Side) :=
  ((zeroRows s).map fun c => r c.card * labelsAt z c).sum

def positiveLine (y z : ℚ) (r : ℕ → ℚ) (s : Side) :=
  y * labelsAt z (direct s) + darkTotal z r s +
    y^((direct s).card+1) * z^Trunk.leaves s * ((widths s).map r).prod

def alternativeLine (y z : ℚ) (r : ℕ → ℚ) (u w : Side) (j : Tag) :=
  y * labelsAt z j.2 + darkTotal z r w +
    r (degree u) * (labelsAt z (direct u) + y^j.2.card*z^j.1) +
    z^Trunk.leaves w * (r (degree u) * ((widths w).map r).prod)

def biases (y g : ℚ) (s : Row) := (s.map (bias y g)).sum

lemma bias_split (hy : 0 < y) (s : Side) :
    y * ((zeroRows s).map (darkScore y z g)).sum =
      y * biases y g (widths s) + darkTotal z (ratio y g) s := by
  rw [darkTotal,biases,widths,Multiset.map_map,←Multiset.sum_map_mul_left,
    ←Multiset.sum_map_mul_left,←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  simp only [darkScore,Function.comp_def]
  field_simp

lemma read_positive (hy : 0 < y) {s : Side} (h : positive s = 0) :
    y * positiveContribution y z g s =
      y * biases y g (widths s) + positiveLine y z (ratio y g) s := by
  rw [positiveContribution,costs,choiceWeight,positiveLine,effective,h,
    Multiset.map_zero,Multiset.sum_zero,Multiset.card_zero,add_zero,add_zero,
    mul_add,mul_add,bias_split y z g hy,ratios,pow_succ]
  ring

variable {s t u w : Side} {j : Tag}

lemma read_zero (hy : 0 < y) (hg : 0 < g) (h : Alternative s t u w j) :
    y * zeroContribution y z g u =
      y * bias y g (degree u) + y * labelsAt z j.2 +
      ratio y g (degree u) * (labelsAt z (direct u) + y^j.2.card*z^j.1) := by
  rw [zeroContribution,costs,thirdCost,h.single,width_empty h.free,
    Multiset.map_zero,Multiset.sum_zero,Multiset.map_singleton,Multiset.sum_singleton,
    Multiset.map_singleton,Multiset.sum_singleton,litScore,starLit,ratio]
  have hp := normal_pos hy hg (degree u)
  unfold normal at hp ⊢
  field_simp
  ring

lemma read_other (hy : 0 < y) (h : Alternative s t u w j) :
    y * oppositeContribution y z g u w =
      y * biases y g (widths w) + darkTotal z (ratio y g) w +
      z^Trunk.leaves w * (ratio y g (degree u) * ((widths w).map (ratio y g)).prod) := by
  obtain ⟨d,p⟩ := bare_parts h.lone
  rw [oppositeContribution,costs,choiceWeight,d,p,Multiset.map_zero,Multiset.sum_zero,
    h.lone,pow_zero,one_mul,show labelsAt z 0 = 0 by simp [labelsAt],
    zero_add,zero_add,mul_add,bias_split y z g hy,ratios]
  field_simp

theorem first_variation (h : Alternative s t u w j)
    (hy : 0 < y) (hg : 0 < g) (he : y+g=z*(1+g)) :
    positiveLine y z (ratio y g) s + positiveLine y z (ratio y g) t =
      alternativeLine y z (ratio y g) u w j := by
  have e := congrArg (y * ·) (variation_eq y z g h.compare h.left h.right h.gone h.free
    h.kept hy hg he)
  simp only [mul_add,read_positive y z g hy h.first,read_positive y z g hy h.second,
    read_zero y z g hy hg h,read_other y z g hy h] at e
  have eq := congrArg (biases y g) h.widths_eq
  rw [biases,biases,Multiset.map_add,Multiset.sum_add,Multiset.map_cons,Multiset.sum_cons] at eq
  unfold alternativeLine
  unfold biases at e
  linear_combination e - y*eq

end D7.State
end

-- Original module D7.StateTangent
/-!
# Rational variations at the forced-zero limit

Write g = 1/t and z = (1+yt)/(1+t). The value at t=0 and the
linear coefficient divided by y-1 can be read without substituting
at any pole. The certificates below consist of two ordinary
polynomials, with a denominator nonzero at zero.
-/

noncomputable section
namespace D7.State
open Polynomial

def tangent (y : ℚ) (f : ℚ → ℚ) (a d : ℚ) : Prop :=
  ∃ P Q : ℚ[X], eval 0 Q ≠ 0 ∧
    (∀ t : ℚ, 0 < t → f t * eval t Q = eval t P) ∧
    eval 0 P = a * eval 0 Q ∧
    P.coeff 1 = a * Q.coeff 1 + (y-1)*d*eval 0 Q

variable {y : ℚ} {f g : ℚ → ℚ} {a b d e : ℚ}

lemma tangent.unique (hf : tangent y f a d) (hg : tangent y g b e)
    (hy : 1 < y) (h : ∀ t, 0 < t → f t = g t) : a = b ∧ d = e := by
  obtain ⟨P,Q,hQ,hP,h₀,h₁⟩ := hf
  obtain ⟨U,V,hV,hU,k₀,k₁⟩ := hg
  have eq : P*V = U*Q := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro t ht
    change eval t _ = eval t _
    rw [eval_mul,eval_mul,←hP t ht,←hU t ht,h t ht]
    ring
  have ev := congrArg (eval 0) eq
  rw [eval_mul,eval_mul,h₀,k₀,mul_assoc,mul_assoc,mul_comm (eval 0 V)] at ev
  have same := mul_right_cancel₀ (mul_ne_zero hQ hV) ev
  subst b
  refine ⟨rfl,?_⟩
  have ec := congrArg (fun p : ℚ[X] => p.coeff 1) eq
  change (P*V).coeff 1 = (U*Q).coeff 1 at ec
  rw [linear_product,linear_product,h₀,k₀,h₁,k₁] at ec
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hy.ne') (mul_ne_zero hQ hV))
  linear_combination ec

lemma tangent.add (hf : tangent y f a d) (hg : tangent y g b e) :
    tangent y (fun t => f t + g t) (a+b) (d+e) := by
  obtain ⟨P,Q,hQ,hP,h₀,h₁⟩ := hf
  obtain ⟨U,V,hV,hU,k₀,k₁⟩ := hg
  refine ⟨P*V+U*Q,Q*V,?_,?_,?_,?_⟩
  · rw [eval_mul]; exact mul_ne_zero hQ hV
  · intro t ht
    rw [eval_add,eval_mul,eval_mul,eval_mul,←hP t ht,←hU t ht]
    ring
  · rw [eval_add,eval_mul,eval_mul,eval_mul,h₀,k₀]
    ring
  rw [coeff_add,linear_product,linear_product,linear_product,eval_mul,h₀,k₀,h₁,k₁]
  ring

lemma tangent.mul (hf : tangent y f a d) (hg : tangent y g b e) :
    tangent y (fun t => f t * g t) (a*b) (d*b+a*e) := by
  obtain ⟨P,Q,hQ,hP,h₀,h₁⟩ := hf
  obtain ⟨U,V,hV,hU,k₀,k₁⟩ := hg
  refine ⟨P*U,Q*V,?_,?_,?_,?_⟩
  · rw [eval_mul]; exact mul_ne_zero hQ hV
  · intro t ht
    rw [eval_mul,eval_mul,←hP t ht,←hU t ht]
    ring
  · rw [eval_mul,eval_mul,h₀,k₀]
    ring
  rw [linear_product,linear_product,eval_mul,h₀,k₀,h₁,k₁]
  ring

lemma tangent.constant (y a : ℚ) : tangent y (fun _ => a) a 0 :=
  ⟨C a,1,by simp,by simp,by simp,by simp [coeff_one]⟩

lemma tangent.scale (a : ℚ) (hg : tangent y g b e) :
    tangent y (fun t => a*g t) (a*b) (a*e) := by
  simpa only [zero_mul,zero_add] using (tangent.constant y a).mul hg

lemma tangent.power (hf : tangent y f 1 d) (n : ℕ) :
    tangent y (fun t => f t ^ n) 1 (n*d) := by
  induction n with
  | zero => simpa using tangent.constant y 1
  | succ n ih =>
    simpa only [pow_succ,one_mul,mul_one,Nat.cast_succ,add_mul] using ih.mul hf

lemma tangent.multisum {α : Type} {f : ℚ → α → ℚ} {a d : α → ℚ}
    (s : Multiset α) (h : ∀ i ∈ s, tangent y (fun t => f t i) (a i) (d i)) :
    tangent y (fun t => (s.map (f t)).sum) (s.map a).sum (s.map d).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using tangent.constant y 0
  | cons i s ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons] using
      (h i (Multiset.mem_cons_self _ _)).add (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma tangent.multiprod {α : Type} {f : ℚ → α → ℚ} {d : α → ℚ}
    (s : Multiset α) (h : ∀ i ∈ s, tangent y (fun t => f t i) 1 (d i)) :
    tangent y (fun t => (s.map (f t)).prod) 1 (s.map d).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using tangent.constant y 1
  | cons i s ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,mul_one,one_mul] using
      (h i (Multiset.mem_cons_self _ _)).mul (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

end D7.State
end

-- Original module D7.StateDrift
/-!
# Values and slopes for a single zero neighbourhood

The parameter z has normalized slope 1. The factor at a zero
vertex of weight d has normalized slope (1/y)^d. Thus the first
variation keeps only the sums of the terminal labels and simple
power sums of the zero weights.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def follow (y t : ℚ) := (1+y*t)/(1+t)
def shiftRatio (y t : ℚ) := ratio y t⁻¹
def weightSeries (x : ℚ) (l : Row) := (l.map fun d => x^d).sum
def markedSeries (x : ℚ) (l : Row) := (l.map fun d : ℕ => (d:ℚ)*x^d).sum

variable {y : ℚ}

lemma follow_eq (y : ℚ) {t : ℚ} (ht : 0 < t) : y+t⁻¹ = follow y t * (1+t⁻¹) := by
  have h : 1+t ≠ 0 := by positivity
  unfold follow
  field_simp
  ring

lemma follow_tangent (y : ℚ) : tangent y (follow y) 1 1 := by
  refine ⟨1+C y*X,1+X,by simp,?_,by simp,?_⟩
  · intro t ht
    have h : 1+t ≠ 0 := by positivity
    simp [follow,eval_mul,div_mul_cancel₀ _ h]
  simp [coeff_one]

lemma shift_tangent (hy : 0 < y) (d : ℕ) :
    tangent y (fun t => shiftRatio y t d) 1 (y⁻¹^d) := by
  refine ⟨C y*X+C (y^d),X+C (y^d),by simp [(pow_pos hy d).ne'],?_,by simp,?_⟩
  · intro t ht
    have hn := normal_pos hy (inv_pos.mpr ht) d
    unfold normal at hn
    simp only [shiftRatio,ratio,normal,eval_add,eval_X,eval_C,eval_mul]
    field_simp
  simp [inv_pow]
  have h := (pow_pos hy d).ne'
  field_simp
  ring

lemma labels_tangent (y : ℚ) (c : Row) :
    tangent y (fun t => labelsAt (follow y t) c) c.card c.sum := by
  have h := tangent.multisum (y:=y) (f:=fun t i => follow y t ^ i)
    (a:=fun _ => 1) (d:=fun i : ℕ => (i:ℚ)) c
    (fun i _ => by simpa using (follow_tangent y).power i)
  simpa [labelsAt,Multiset.map_const',←Nat.cast_multiset_sum] using h

lemma width_tangent (hy : 0 < y) (l : Row) :
    tangent y (fun t => (l.map (shiftRatio y t)).prod) 1 (weightSeries y⁻¹ l) :=
  tangent.multiprod (f:=shiftRatio y) (d:=fun i => y⁻¹^i) l (fun i _ => shift_tangent hy i)

lemma dark_tangent (hy : 0 < y) (s : Side) :
    tangent y (fun t => darkTotal (follow y t) (shiftRatio y t) s)
      (widths s).sum (markedSeries y⁻¹ (widths s) + ((zeroRows s).sum.sum:ℚ)) := by
  have h := tangent.multisum (y:=y)
    (f:=fun t c => shiftRatio y t c.card * labelsAt (follow y t) c)
    (a:=fun c : Row => (c.card:ℚ)) (d:=fun c => (c.card:ℚ) * y⁻¹^c.card + c.sum)
    (zeroRows s) (fun c _ => by
      simpa only [one_mul,mul_comm (y⁻¹^c.card)] using
        (shift_tangent hy c.card).mul (labels_tangent y c))
  have e : ((zeroRows s).map fun c => (c.sum:ℚ)).sum = ((zeroRows s).sum.sum:ℚ) := by
    generalize zeroRows s = l
    induction l using Multiset.induction_on with
    | empty => simp
    | cons c l ih => rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,
        Multiset.sum_add,Nat.cast_add]
  rw [Multiset.sum_map_add,e] at h
  rw [markedSeries,Nat.cast_multiset_sum,widths,Multiset.map_map,Multiset.map_map]
  exact h

end D7.State
end

-- Original module D7.StateBalance
/-!
# A value equation and a slope equation for a replacement

Both identities follow from the full cut table. The slope is taken
after cancelling the common zero-vertex terms. It records the effect
of a zero vertex on each adjacent positive vertex.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def regularValue (y : ℚ) (s : Side) : ℚ :=
  y * (direct s).card + (widths s).sum + y^((direct s).card+1)

def regularSlope (y : ℚ) (s : Side) : ℚ :=
  y * (direct s).sum + (markedSeries y⁻¹ (widths s) + (zeroRows s).sum.sum) +
    y^((direct s).card+1) * (Trunk.leaves s + weightSeries y⁻¹ (widths s))

def rivalValue (y : ℚ) (u w : Side) (j : Tag) : ℚ :=
  y * j.2.card + (widths w).sum + ((direct u).card + y^j.2.card) + 1

def rivalSlope (y : ℚ) (u w : Side) (j : Tag) : ℚ :=
  y * j.2.sum + (markedSeries y⁻¹ (widths w) + (zeroRows w).sum.sum) +
    (y⁻¹^degree u * ((direct u).card + y^j.2.card) + ((direct u).sum + y^j.2.card*j.1)) +
    (Trunk.leaves w + (y⁻¹^degree u + weightSeries y⁻¹ (widths w)))

variable {y : ℚ} {s t u w : Side} {j : Tag}

lemma regular_tangent (hy : 0 < y) (s : Side) :
    tangent y (fun r => positiveLine y (follow y r) (shiftRatio y r) s)
      (regularValue y s) (regularSlope y s) := by
  have e := ((labels_tangent y (direct s)).scale y).add (dark_tangent hy s)
  have f := (((follow_tangent y).power (Trunk.leaves s)).scale (y^((direct s).card+1))).mul
    (width_tangent hy (widths s))
  simpa only [positiveLine,regularValue,regularSlope,mul_one,mul_add] using e.add f

lemma rival_tangent (hy : 0 < y) (u w : Side) (j : Tag) :
    tangent y (fun r => alternativeLine y (follow y r) (shiftRatio y r) u w j)
      (rivalValue y u w j) (rivalSlope y u w j) := by
  have e := ((labels_tangent y j.2).scale y).add (dark_tangent hy w)
  have f := (shift_tangent hy (degree u)).mul
    ((labels_tangent y (direct u)).add (((follow_tangent y).power j.1).scale (y^j.2.card)))
  have k := ((follow_tangent y).power (Trunk.leaves w)).mul
    ((shift_tangent hy (degree u)).mul (width_tangent hy (widths w)))
  simpa only [alternativeLine,rivalValue,rivalSlope,mul_one,one_mul] using (e.add f).add k

theorem comparison_slopes (h : Alternative s t u w j) (hy : 1 < y) :
    regularValue y s + regularValue y t = rivalValue y u w j ∧
    regularSlope y s + regularSlope y t = rivalSlope y u w j := by
  have hy' := zero_lt_one.trans hy
  apply tangent.unique ((regular_tangent hy' s).add (regular_tangent hy' t))
    (rival_tangent hy' u w j) hy
  intro r hr
  exact first_variation y (follow y r) r⁻¹ h hy' (inv_pos.mpr hr) (follow_eq y hr)

theorem one_direct_empty (h : Alternative s t u w j) : direct s = 0 ∨ direct t = 0 := by
  have v := (comparison_slopes h (one_lt_two (α:=ℚ))).1
  have g := congrArg (Nat.cast (R:=ℚ)) h.counts
  simp only [h.degree_eq,Nat.cast_add,Nat.cast_one] at g
  simp only [regularValue,rivalValue,h.size,Nat.cast_add,Nat.cast_one,pow_succ,pow_add] at v
  have e : ((2:ℚ)^(direct s).card-1) * (2^(direct t).card-1) = 0 := by
    linear_combination (g-v)/2
  have he {c : Row} (hv : (2:ℚ)^c.card-1=0) : c=0 := by
    by_contra hc
    exact (one_lt_pow₀ (one_lt_two (α:=ℚ)) (Multiset.card_pos.mpr hc).ne').ne'
      (sub_eq_zero.mp hv)
  exact (mul_eq_zero.mp e).imp he he

end D7.State
end

-- Original module D7.StateLaw
/-!
# A single polynomial obstruction to a replacement

Set X = 1/y in the normalized slope relation. Subtract the known
terminal totals and the marked zero weights. The two remaining
power sums record only the numbers of zero children of each size.
The evaluations at X = 0 and X = 1 suffice.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side} {j : Tag} {y : ℚ}

lemma weight_balance (h : Alternative s t u w j) (x : ℚ) :
    weightSeries x (widths s) + weightSeries x (widths t) =
      x^Trunk.degree u + weightSeries x (widths w) := by
  have e := congrArg (weightSeries x) h.widths_eq
  simpa [weightSeries] using e

lemma mark_balance (h : Alternative s t u w j) (x : ℚ) :
    markedSeries x (widths s) + markedSeries x (widths t) =
      (Trunk.degree u:ℚ)*x^Trunk.degree u + markedSeries x (widths w) := by
  have e := congrArg (markedSeries x) h.widths_eq
  simpa [markedSeries] using e

def labelGap (s t : Side) (j : Tag) : ℚ :=
  (Trunk.leaves s:ℚ) + (direct t).sum - j.2.sum

def headGap (t : Side) (j : Tag) : ℚ := (Trunk.leaves t:ℚ) - j.1

lemma slope_balance (h : Alternative s t u w j) (ha : direct s = 0) (hy : 1 < y) :
    (y^((direct t).card+1) - 1) *
        (headGap t j + weightSeries y⁻¹ (widths t) - y⁻¹^Trunk.degree u) +
      (y-1)*(labelGap s t j + weightSeries y⁻¹ (widths s)) = 0 := by
  have e := (comparison_slopes h hy).2
  have a := congrArg (Nat.cast (R:=ℚ)) h.terminal_sum
  have b := congrArg (Nat.cast (R:=ℚ)) h.labels
  have c := congrArg (Nat.cast (R:=ℚ)) h.degree_eq
  simp only [ha,Multiset.sum_zero,Nat.cast_add,Nat.cast_zero,Nat.cast_one] at a b c
  simp only [regularSlope,rivalSlope,h.size,ha,Multiset.card_zero,Multiset.sum_zero,
    Nat.cast_zero,zero_add,pow_one] at e
  unfold headGap labelGap
  linear_combination e - a - b - mark_balance h y⁻¹ - weight_balance h y⁻¹ - (y⁻¹^Trunk.degree u)*c

def weightPolynomial (l : Row) : ℚ[X] := (l.map fun d => X^d).sum

lemma weight_eval (l : Row) (x : ℚ) : eval x (weightPolynomial l) = weightSeries x l := by
  induction l using Multiset.induction_on with
  | empty => simp [weightPolynomial,weightSeries]
  | cons d l ih =>
    rw [weightPolynomial,Multiset.map_cons,Multiset.sum_cons,eval_add,eval_pow,eval_X,
      ←weightPolynomial,ih]
    simp [weightSeries]

lemma weight_one (l : Row) : eval 1 (weightPolynomial l) = l.card := by
  simp [weight_eval,weightSeries,Multiset.map_const']

lemma weight_zero (s : Side) : eval 0 (weightPolynomial (widths s)) = 0 := by
  rw [weight_eval,weightSeries]
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp ha
  exact zero_pow (widths_positive s d hd).ne'

def balancePolynomial (s t u : Side) (j : Tag) : ℚ[X] :=
  (∑ i ∈ Finset.range ((direct t).card+1), X^i) *
    (C (headGap t j) + weightPolynomial (widths t) - X^Trunk.degree u) +
  X^(direct t).card * (C (labelGap s t j) + weightPolynomial (widths s))

end D7.State
end

-- Original module D7.StateGap
/-!
# A necessary strict inequality for the replacement child

At X = 0 all positive zero weights disappear. At X = 1 they count
the children. Together the two evaluations force the direct list on
the second side to be nonempty and force a strict increase in the
sum of its terminal labels after replacement.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma normalize_balance {x : ℚ} (hx : 0 < x) (h1 : x < 1) (n : ℕ) (a b : ℚ)
    (h : (x⁻¹^(n+1)-1)*a + (x⁻¹-1)*b=0) :
    (∑ i ∈ Finset.range (n+1), x^i)*a + x^n*b=0 := by
  have e : x^(n+1) * (x⁻¹^(n+1)-1) = 1-x^(n+1) := by
    rw [mul_sub,inv_pow,mul_inv_cancel₀ (pow_pos hx _).ne',mul_one]
  have f : x^(n+1)*(x⁻¹-1) = (1-x)*x^n := by
    rw [pow_succ]
    field_simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr h1.ne')
  rw [mul_add,←mul_assoc,mul_neg_geom_sum,←e,←mul_assoc (1-x),←f,mul_zero]
  linear_combination x^(n+1)*h

variable {s t u w : Side} {j : Tag}

lemma balance_zero (h : Alternative s t u w j) (ha : direct s = 0) :
    balancePolynomial s t u j = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (0:ℚ)<1 from zero_lt_one)).mono
  intro x hx
  have he := slope_balance h ha (one_lt_inv_iff₀.mpr hx)
  simp only [inv_inv] at he
  change eval x _ = eval x _
  simp only [balancePolynomial,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    eval_mul,eval_finsetSum,weight_eval,eval_zero]
  exact normalize_balance hx.1 hx.2 _ _ _ he

lemma at_infinity (h : Alternative s t u w j) (ha : direct s = 0) :
    headGap t j + (0:ℚ)^(direct t).card * labelGap s t j = 0 := by
  have e := congrArg (eval 0) (balance_zero h ha)
  have hp : Trunk.degree u ≠ 0 := by rw [h.degree_eq]; omega
  simp only [balancePolynomial,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    eval_mul,eval_finsetSum,weight_zero,eval_zero,zero_pow hp,sub_zero,add_zero] at e
  rw [Finset.sum_range_succ'] at e
  simpa using e

lemma at_one (h : Alternative s t u w j) (ha : direct s = 0) :
    ((direct t).card+1:ℚ) * (headGap t j + (widths t).card - 1) +
      (labelGap s t j + (widths s).card) = 0 := by
  have e := congrArg (eval 1) (balance_zero h ha)
  simp only [balancePolynomial,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    eval_mul,eval_finsetSum,weight_one,eval_zero,one_pow,one_mul] at e
  simpa using e

theorem replacement_gap (h : Alternative s t u w j) (ha : direct s = 0) :
    0 < (direct t).card ∧ headGap t j = 0 ∧ labelGap s t j < 0 := by
  have hp : 0 < ((widths s).card:ℚ) := Nat.cast_pos.mpr h.count_pos
  have hq : 1 ≤ ((widths t).card:ℚ) := by
    have he := Multiset.card_pos.mpr h.compare.right
    rw [zero_child_count,h.second,Multiset.card_zero,add_zero] at he
    exact_mod_cast he
  have hi := at_infinity h ha
  have e := at_one h ha
  have hn : (direct t).card ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hi
    rw [hz,Nat.cast_zero] at e
    linarith
  rw [zero_pow hn,zero_mul,add_zero] at hi
  refine ⟨Nat.pos_of_ne_zero hn,hi,?_⟩
  rw [hi,zero_add] at e
  have hnonneg := mul_nonneg (show 0 ≤ ((direct t).card+1:ℚ) by positivity) (sub_nonneg.mpr hq)
  linarith

end D7.State
end

-- Original module D7.StateThird
/-!
# The third state of a possible replacement centre

The zero centre has precisely one positive child and no zero children.
Its direct terminals contribute the ordinary third-state factors. The
positive child contributes one row of the indicated terminal degree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z g : K)

def thirdChild (x v y z : K) (j : Tag) :=
  y * terminalProd x z j.2 + x * y^j.2.card * z^j.1 * terminalProd v z j.2

lemma third_message {b : Limb} (h : Trunk.label b ≠ 0) :
    message x v y z g 2 b 2 = thirdChild x v y z (tag b) := by
  have hn : b ≠ 0 := by rintro rfl; exact h (by simp [Trunk.label])
  obtain ⟨a,c,d⟩ := three_below x v y z g b
  rw [three_limb x v y z g hn]
  simp [transfer,a,c,d,zero_pow h,thirdChild,tag]
  ring

lemma third_input {s : Side} (h : ∀ b ∈ s, Trunk.label b ≠ 0) :
    upperThree x v y z g s 2 =
      starProd x y z (direct s) * ((positive s).map (thirdChild x v y z)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [upperThree,starProd,direct,active,positive,children]
  | cons b s ih =>
    have hb := h b (Multiset.mem_cons_self _ _)
    have hn : b ≠ 0 := by rintro rfl; exact hb (by simp [Trunk.label])
    rw [upper_cons,third_message x v y z g hb,ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))]
    by_cases he : row b=0
    · simp [direct,active,positive,children,he,hn,thirdChild,tag,terminalProd,starProd,mul_assoc]
    simp [direct,active,positive,children,he,hn,hb,mul_left_comm]

def extraTree (u w : Side) :=
  twoJoin x v y (leftState x v y z g u) (rightState x v y z g u)
      (leftState x v y z g w) (rightState x v y z g w) +
    g * upperThree x v y z g u 2 * (y * leftState x v y z g w + x * rightState x v y z g w)

lemma extra_formula {u w : Side} (hw : Trunk.leaves w ≠ 0) :
    scaledCore (n:=2) x v y z g u w = extraTree x v y z g u w := by
  change joined x v y g (upperThree x v y z g u) (upperThree x v y z g w) = _
  simp [joined,Fin.sum_univ_three,vertex,transfer,twoJoin,extraTree,
    (upper_states x v y z g u).1,(upper_states x v y z g u).2,
    (upper_states x v y z g w).1,(upper_states x v y z g w).2,no_third x v y z g hw]
  ring

open Polynomial
variable {s t u w : Side} {j : Tag} (a b r : ℚ)

def reducedThird (j : Tag) :=
  C r * shrunk a j.2 + pulse a * (C r)^j.2.card * (1+X)^j.1 * shrunk b j.2

lemma third_reduce (j : Tag) :
    thirdChild (pulse a) (pulse b) (C r) (1+X) j = X^j.2.card * reducedThird a b r j := by
  rw [thirdChild,shrink,shrink,reducedThird]
  ring

lemma alternative_third (h : Alternative s t u w j) :
    upperThree (pulse a) (pulse b) (C r) (1+X) (shiftG a b r) u 2 =
      X^j.2.card * (starProd (pulse a) (C r) (1+X) (direct u) * reducedThird a b r j) := by
  rw [third_input _ _ _ _ _ (bright_neighbours h.gone h.free),h.single,
    Multiset.map_singleton,Multiset.prod_singleton,third_reduce]
  ring

lemma third_constant (h : Alternative s t u w j) (ha : direct s = 0) :
    eval 0 (reducedThird a b r j) =
      r * (residue a j.2 - r^(direct t).card * residue b j.2) := by
  simp only [reducedThird,eval_add,eval_mul,eval_pow,eval_C,eval_one,eval_X,
    shrunk_zero,pulse,eval_sub,h.size,ha,Multiset.card_zero,zero_add,add_zero,one_pow,pow_succ]
  ring

end D7.State
end

-- Original module D7.StateRivalLeading
/-!
# Leading coefficient at the zero centre

Both ordinary states of the zero centre contribute zero at the
candidate degree, since the opposite centre has effective degree
zero. The third state gives the surviving row difference.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side} {j : Tag} (a b y : ℚ)

lemma bare_lit (h : effective w=0) : litCount w = 0 := by
  obtain ⟨d,p⟩ := bare_parts h
  simp [litCount,d,p]

lemma bare_scale (h : effective w=0) : sideScale a b y w = darkScale a b y w := by
  simp [sideScale,litScale,(bare_parts h).2]

lemma bare_value (h : effective w=0) :
    eval 0 (unselected a b y w) = darkScale a b y w ∧
    eval 0 (selected a b y w) = darkScale a b y w := by
  rw [unselected_zero,selected_zero,bare_scale a b y h,(bare_parts h).1,h]
  simp [residue]

lemma ordinary_vanish (h : effective w=0) (u : Side) :
    eval 0 (treePulse a b y u w) = 0 := by
  have e : centreFactor a b y w = 0 := by simp [centreFactor,h,(bare_parts h).1,residue]
  rw [treePulse_zero,e,mul_zero]

lemma lit_replacement (h : Alternative s t u w j) :
    litCount u = (direct u).card + j.2.card := by
  simp [litCount,h.single]

lemma scale_replacement (h : Alternative s t u w j) :
    darkScale a b y s * darkScale a b y t =
      (y*b-a) * (y-1)^((direct u).card+1) * darkScale a b y w := by
  have e := congrArg Multiset.card h.widths_eq
  rw [Multiset.card_add,Multiset.card_cons] at e
  simp only [darkScale,dark_total,←zero_widths]
  rw [mul_mul_mul_comm,←pow_add,←pow_add,e,h.counts,h.degree_eq,pow_add,pow_succ]
  ring

def alternatePulse (u w : Side) (j : Tag) :=
  X^(direct u).card * (C y * treePulse a b y u w) +
    shiftG a b y * (starProd (pulse a) (C y) (1+X) (direct u) * reducedThird a b y j) *
      (C y * unselected a b y w + pulse a * selected a b y w)

lemma alternative_reduce (h : Alternative s t u w j) :
    deformation a b y u w = X^j.2.card * alternatePulse a b y u w j := by
  rw [deformation,extra_formula _ _ _ _ _ h.kept,extraTree,alternative_third a b y h,
    unselected_reduce,selected_reduce,unselected_reduce,selected_reduce,lit_replacement h,
    bare_lit h.lone,pow_zero,one_mul,one_mul,pow_add,alternatePulse,twoJoin,treePulse,
    centrePulse,centrePulse]
  ring

theorem alternative_leading (h : Alternative s t u w j) (ha : direct s = 0) :
    (deformation a b y u w).coeff j.2.card =
      y * (darkScale a b y s * darkScale a b y t) *
        (residue a j.2 - y^(direct t).card * residue b j.2) := by
  obtain ⟨a₀,a₁⟩ := bare_value a b y h.lone
  rw [alternative_reduce a b y h,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_eval_zero,alternatePulse,eval_add,eval_mul,eval_mul (p:=C y),
    ordinary_vanish a b y h.lone,mul_zero,mul_zero,zero_add,scale_replacement a b y h]
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_one,a₀,a₁,shiftG,
    star_at_zero,third_constant a b y h ha,pow_succ]
  rw [pulse,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  ring

lemma first_lit_count (h : Alternative s t u w j) (ha : direct s=0) :
    litCount s + litCount t + 1 = j.2.card := by
  simp [litCount,h.size,h.first,h.second,ha]

lemma first_effective (h : Alternative s t u w j) (ha : direct s=0) :
    effective s=0 ∧ effective t=(direct t).card := by
  simp [effective,h.first,h.second,ha]

theorem rival_identity (h : Alternative s t u w j) (ha : direct s=0)
    (hy : y ≠ 0) (hy' : y ≠ 1) (hg : y*b-a ≠ 0) :
    nextFactor a b y s t =
      (y*b-a) * (residue a j.2 - y^(direct t).card * residue b j.2) := by
  have hp (r : Side) : darkScale a b y r ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ (sub_ne_zero.mpr hy'))
  have e := next_coefficient a b y h.left h.right (first_effective h ha).1
  rw [first_lit_count h ha,deformation_eq a b y h.compare,alternative_leading a b y h ha,
    sideScale,litScale,h.second,Multiset.map_zero,Multiset.prod_zero,one_mul] at e
  apply mul_left_cancel₀ (mul_ne_zero hy (mul_ne_zero (hp s) (hp t)))
  linear_combination -e

end D7.State
end

-- Original module D7.StateSqueeze
/-!
# The second computation of the terminal gap

In the rival identity set y = 2 and b = 0. After clearing yb-a,
the coefficient of a^(q+1) is the difference of the two sums of
terminal labels, corrected by the number of singleton zero children.
It gives the opposite sign to the forced-zero variation.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def terminalPolynomial (c : Row) : ℚ[X] :=
  ((c.map Nat.cast).map fun a : ℚ => X-C a).prod

lemma terminal_eval (c : Row) (a : ℚ) : eval a (terminalPolynomial c) = residue a c := by
  simp [terminalPolynomial,eval_multiset_prod,Multiset.map_map,residue]

lemma terminal_degree (c : Row) : (terminalPolynomial c).natDegree = c.card := by
  rw [terminalPolynomial,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma terminal_top (c : Row) : (terminalPolynomial c).coeff c.card = 1 := by
  have hm : (terminalPolynomial c).Monic := monic_multisetProd_X_sub_C _
  rw [←terminal_degree,hm.coeff_natDegree]

lemma terminal_second {c : Row} (h : 0 < c.card) :
    (terminalPolynomial c).coeff (c.card-1) = -(c.sum:ℚ) := by
  have he := multiset_prod_X_sub_C_coeff_card_pred (c.map (Nat.cast : ℕ → ℚ))
    (by rw [Multiset.card_map]; omega)
  rw [Multiset.card_map,←Nat.cast_multiset_sum] at he
  exact he

def correctionPoly (p q : Row) (c l r m : ℚ) : ℚ[X] :=
  X*terminalPolynomial q - X*(X*terminalPolynomial p) +
    C c*(X*terminalPolynomial p) - C l*terminalPolynomial p -
    C (c*r+m)*X + C (l*r)

lemma correction_coeff {p q : Row} (hp : 0 < p.card) (hq : q.card=p.card+1)
    (c l r m : ℚ) :
    (correctionPoly p q c l r m).coeff (p.card+1) = -(q.sum:ℚ) + p.sum + c := by
  have h1 := terminal_second (c:=q) (by omega)
  rw [hq,Nat.add_sub_cancel] at h1
  have h2 : (X*terminalPolynomial p).coeff p.card = -(p.sum:ℚ) := by
    rw [←terminal_second hp]
    exact (show (X*terminalPolynomial p).coeff p.card =
        (terminalPolynomial p).coeff (p.card-1) from by
      have e := coeff_X_mul (terminalPolynomial p) (p.card-1)
      rwa [Nat.sub_add_cancel hp] at e)
  have h3 := coeff_eq_zero_of_natDegree_lt (p:=terminalPolynomial p)
    (n:=p.card+1) (by rw [terminal_degree]; omega)
  have hn : p.card+1 ≠ 1 := by omega
  simp only [correctionPoly,coeff_add,coeff_sub,coeff_X_mul,coeff_C_mul,h1,h2,h3,
    terminal_top,coeff_X,coeff_C,ite_eq_right hn.symm,ite_eq_right (Nat.succ_ne_zero _)]
  ring

variable {s t u w : Side} {j : Tag}

def resident (s : Side) : ℚ := Trunk.leaves s - ((singleRows s).card:ℚ)

lemma correction_zero (h : Alternative s t u w j) (ha : direct s=0) :
    correctionPoly (direct t) j.2 (resident s) (singleLabels s)
      (2^(direct t).card * residue 0 (direct t)) (2^(direct t).card * residue 0 j.2) = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro a ha'
  change 0 < a at ha'
  change eval a _ = eval a _
  have e := rival_identity a 0 2 h ha (by norm_num) (by norm_num) (by simp [ha'.ne'])
  rw [nextFactor,(first_effective h ha).2] at e
  unfold numerator correction at e
  simp only [correctionPoly,resident,eval_add,eval_sub,eval_mul,eval_X,eval_C,
    terminal_eval,eval_zero]
  linear_combination e

theorem replacement_impossible (h : Alternative s t u w j) (ha : direct s=0) : False := by
  obtain ⟨hp,_,hlt⟩ := replacement_gap h ha
  have hq := h.size
  rw [ha,Multiset.card_zero,zero_add] at hq
  have e := correction_coeff hp hq (resident s) (singleLabels s)
    (2^(direct t).card * residue 0 (direct t)) (2^(direct t).card * residue 0 j.2)
  rw [correction_zero h ha,coeff_zero] at e
  unfold resident at e
  unfold labelGap at hlt
  linarith [Nat.cast_nonneg (α:=ℚ) (singleRows s).card]

end D7.State
end

-- Original module D7.StateRecognize
/-!
# Recognizing positive centres, from the original cut comparison

The mixed first variation forces a strict increase of the terminal
label sum if a positive child replaces a centre. The first surviving
coefficient at a vanished centre factor rules this out. This argument
does not require a separate analysis of the two final small cases.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side} {j : Tag}

lemma alternative_flip (h : Alternative s t u w j) : Alternative t s u w j :=
  ⟨Zero.exchange_left h.compare,h.right,h.left,h.gone,h.free,h.kept,
    h.second,h.first,h.single,h.lone⟩

theorem no_replacement (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0) : False := by
  obtain ⟨j,h⟩ := alternative_of_match m hs ht hu hd hw
  rcases one_direct_empty h with h₁|h₂
  · exact replacement_impossible h h₁
  exact replacement_impossible (alternative_flip h) h₂

lemma both_positive (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    Trunk.leaves u ≠ 0 ∧ Trunk.leaves w ≠ 0 := by
  have h := (Zero.free_iff s t).mp (.inl ⟨hs,ht⟩)
  rw [m.nu_eq] at h
  rcases (Zero.free_iff u w).mpr h with h|⟨hu,hd,hw⟩|⟨hw,hd,hu⟩
  · exact h
  · exact (no_replacement m hs ht hu hd hw).elim
  exact (no_replacement (Zero.exchange_right m) hs ht hw hd hu).elim

theorem recognize (m : Match s t u w) :
    (Trunk.leaves s ≠ 0 ∧ Trunk.leaves t ≠ 0) ↔
    (Trunk.leaves u ≠ 0 ∧ Trunk.leaves w ≠ 0) :=
  ⟨fun h => both_positive m h.1 h.2,fun h => both_positive m.symm h.1 h.2⟩

theorem bare_iff (m : Match s t u w) : Zero.BarePair s t ↔ Zero.BarePair u w := by
  rcases nu_cases s t with h|h|h
  · have e := m.nu_eq.symm.trans h
    have a := ((nu_zero s t).mp h).1
    have b := ((nu_zero u w).mp e).1
    exact iff_of_false (fun c => a.elim (· c.1) (· c.2)) (fun c => b.elim (· c.1) (· c.2))
  · exact Zero.star_centre_count m h
  obtain ⟨a,b,c,d⟩ := m.both_bare h
  exact iff_of_true ⟨a,b⟩ ⟨c,d⟩

def sameStatus (s u : Side) : Prop := Trunk.leaves s = 0 ↔ Trunk.leaves u = 0

theorem centre_status (m : Match s t u w) :
    sameStatus s u ∧ sameStatus t w ∨ sameStatus s w ∧ sameStatus t u := by
  have a := recognize m
  have b := bare_iff m
  unfold Zero.BarePair at b
  unfold sameStatus
  simp only [ne_eq] at a
  tauto

end D7.State
end
