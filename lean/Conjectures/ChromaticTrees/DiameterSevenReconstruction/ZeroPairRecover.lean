import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroPairDirect

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroPairShift
/-!
# The transverse response at an isolated zero centre

Use y = z^m and perturb v = x(1+ε), retaining the parameter g required
by the exact palette. Every incident branch has a positive root. Its
ordinary entries have denominator 1 + xz^i and its third entry has
denominator y + xz^i, where i encodes the root type.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable (x z : ℚ) (m : ℕ)

def weightRate (w : ℚ) (k : Kind) :=
  x*z^encodeType m k / (w+x*z^encodeType m k)

def responseSum (w : ℚ) (l : TypedTable) :=
  (l.map fun e => weightRate x z m w e.1 * chance x z e.2).sum

def sideResponseSum (w : ℚ) (s : Trunk.Side) :=
  responseSum x z m w (Deck.edges (Deck.bright s))

def massOfTypes (w : ℚ) (s : Trunk.Side) :=
  ((neighbours s).map fun k => w+x*z^encodeType m k).prod

def rootShares (s : Trunk.Side) := ((neighbours s).map (weightRate x z m 1)).sum

def childMass (s : Trunk.Side) :=
  ((Deck.bright s).map fun j => terminalProd x z j.2).prod

def shiftedResponse (w : ℚ) (j : Tag) := weightRate x z m w (childType j) * chanceSum x z j.2

def weightedTerm (w : ℚ) (j : Tag) :=
  (w+x*z^encodeType m (childType j))*terminalProd x z j.2

lemma response_add (w : ℚ) (l k : TypedTable) :
    responseSum x z m w (l+k) = responseSum x z m w l + responseSum x z m w k :=
  by simp [responseSum]

lemma response_by_branch (w : ℚ) (A : Deck.Bag) :
    responseSum x z m w (Deck.edges A) = (A.map (shiftedResponse x z m w)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [responseSum,Deck.edges]
  | cons j A ih =>
    rw [←Multiset.singleton_add,Deck.edges_add,response_add,ih,Multiset.map_add,
      Multiset.sum_add]
    simp [responseSum,Deck.edges,shiftedResponse,chanceSum,Multiset.map_map,
      Multiset.sum_map_mul_left]

lemma mass_by_branch (w : ℚ) (s : Trunk.Side) :
    ((Deck.bright s).map (weightedTerm x z m w)).prod = massOfTypes x z m w s * childMass x z s := by
  rw [massOfTypes,←Deck.bright_types,Multiset.map_map,childMass]
  unfold weightedTerm
  rw [Multiset.prod_map_mul]
  rfl

lemma root_by_branch (s : Trunk.Side) :
    ((Deck.bright s).map (branchChance x z m)).sum = rootShares x z m s := by
  rw [rootShares,←Deck.bright_types,Multiset.map_map]
  rfl

lemma terminal_positive (hx : 0<x) (hz : 0<z) (c : Row) :
    0 < terminalProd x z c := rational_prod_pos _ _ (by intros;positivity)

lemma third_branch_shift (hx : 0 < x) (hz : 0 < z) (j : Tag) :
    thirdChild (fixed x) (flow x 1) (fixed (z^m)) (fixed z) j =
      flow (weightedTerm x z m (z^m) j) (shiftedResponse x z m (z^m) j) := by
  have h : (z^m)^j.2.card*z^j.1=z^encodeType m (childType j) := encode_power z m (childType j)
  have h0 := terminal_positive x z hx hz j.2
  have ne : z^m + x*z^encodeType m (childType j) ≠ 0 := by positivity
  rw [thirdChild,terminal_fixed,terminal_shift hx hz,fixed_pow,fixed_pow,
    mul_assoc (fixed x),fixed_mul,h,fixed,fixed,fixed,flow_mul,flow_mul,flow_mul,zero_add,zero_add]
  rw [flow_mix (by positivity),weightedTerm,shiftedResponse,weightRate]
  have d : z^m * terminalProd x z j.2 + x*z^encodeType m (childType j)*terminalProd x z j.2 =
      (z^m+x*z^encodeType m (childType j))*terminalProd x z j.2 := by ring
  rw [d]
  congr 1
  field_simp
  ring

lemma ordinary_branch_shift (hx : 0 < x) (hz : 0 < z) (j : Tag) (p : ℚ) :
    litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x p) j =
      flow (weightedTerm x z m 1 j)
        (shiftedResponse x z m 1 j + branchChance x z m j*p) := branch_shift m hx hz j p

end D7.Zero
end

-- Original module D7.ZeroPairHalf
/-!
# The three transverse entries of a half with no zero child

Factor a common terminal product and a common ordinary slope from all
three entries. Only the third entry then contains the difference of the
two terminal edge responses.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable (x z : ℚ) (m : ℕ)

def scoreGap (s : Trunk.Side) := sideResponseSum x z m (z^m) s - sideResponseSum x z m 1 s

def halfScale (s : Trunk.Side) := flow (childMass x z s) (sideResponseSum x z m 1 s)

def halfEntries (s : Trunk.Side) : Vector3 Jet :=
  ![fixed (massOfTypes x z m 1 s),
    flow ((z^m)^degree s * massOfTypes x z m 1 s) (rootShares x z m s),
    flow (massOfTypes x z m (z^m) s) (scoreGap x z m s)]

def ordinaryShift (p : ℚ) (s : Trunk.Side) :=
  ((Deck.bright s).map (litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x p))).prod

def thirdShift (s : Trunk.Side) :=
  ((Deck.bright s).map (thirdChild (fixed x) (flow x 1) (fixed (z^m)) (fixed z))).prod

lemma ordinary_shift (hx : 0<x) (hz : 0<z) (p : ℚ) (s : Trunk.Side) :
    ordinaryShift x z m p s =
      flow (massOfTypes x z m 1 s * childMass x z s)
        (sideResponseSum x z m 1 s + rootShares x z m s * p) := by
  rw [ordinaryShift,funext (fun j => ordinary_branch_shift x z m hx hz j p),flow_prod,
    mass_by_branch,Multiset.sum_map_add,Multiset.sum_map_mul_right,root_by_branch,
    sideResponseSum,response_by_branch]

lemma third_shift (hx : 0<x) (hz : 0<z) (s : Trunk.Side) :
    thirdShift x z m s =
      flow (massOfTypes x z m (z^m) s * childMass x z s) (sideResponseSum x z m (z^m) s) := by
  rw [thirdShift,funext (third_branch_shift x z m hx hz),flow_prod,mass_by_branch,
    sideResponseSum,response_by_branch]

variable {s : Trunk.Side}

lemma all_bright (h : Seat.Isolated s) : ∀ b ∈ s, Trunk.label b ≠ 0 :=
  bright_neighbours h.1 (by simp [widths,h.2])

lemma bright_complete (h : Seat.Isolated s) : Deck.bright s = s.map tag :=
  congrArg (Multiset.map tag) (Multiset.filter_eq_self.mpr (all_bright h))

lemma all_active (h : Seat.Isolated s) : Trunk.degree s=s.card :=
  Pure.card_full h.1

lemma shifted_inputs (g : Jet) (h : Seat.Isolated s) :
    let U := upperThree (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s
    U 0 = ordinaryShift x z m 0 s ∧
    U 1 = fixed ((z^m)^Trunk.degree s) * ordinaryShift x z m 1 s ∧
    U 2 = thirdShift x z m s := by
  simp only [ordinaryShift,thirdShift,bright_complete h,Multiset.map_map,upperThree]
  have e : s.map (fun b => message (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g 2 b 1) =
      s.map (fun b => fixed (z^m) *
        litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x 1) (tag b)) :=
    Multiset.map_congr rfl (fun b hb => (lit_limb _ _ _ _ _ (all_bright h b hb)).2)
  refine ⟨congrArg Multiset.prod (Multiset.map_congr rfl
    (fun b hb => (lit_limb _ _ _ _ _ (all_bright h b hb)).1)),?_,
    congrArg Multiset.prod (Multiset.map_congr rfl
      (fun b hb => third_message _ _ _ _ _ (all_bright h b hb)))⟩
  refine (congrArg Multiset.prod e).trans ?_
  rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,fixed_pow,
    all_active h]
  rfl

lemma scaled_entries (hx : 0<x) (hz : 0<z) (g : Jet) (h : Seat.Isolated s) :
    upperThree (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s =
      fun i => halfScale x z m s * halfEntries x z m s i := by
  obtain ⟨a,b,c⟩ := shifted_inputs x z m g h
  funext i
  rcases states i with rfl|rfl|rfl
  · rw [a,ordinary_shift x z m hx hz]
    simp [halfScale,halfEntries,fixed,flow_mul,mul_comm]
  · rw [b,ordinary_shift x z m hx hz]
    simp [halfScale,halfEntries,fixed,flow_mul,mul_comm,mul_left_comm,add_comm]
  rw [c,third_shift x z m hx hz]
  simp [halfScale,halfEntries,scoreGap,flow_mul,mul_comm]

end D7.Zero
end

-- Original module D7.ZeroPairJoin
/-!
# Separating the two side slopes

The pooled table fixes the sum of the two responses in each state.
The difference of the transverse variations is therefore the change
on one side times the difference of its two conditional weights.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable (x z : ℚ) (m : ℕ)

def variedG : Jet :=
  transverse ((C (z^m)*(1+C x*(1+X))-C z*(1+C x))*C ((z-1)⁻¹))

def variedPair (g : Jet) (s t : Trunk.Side) :=
  joined (fixed x) (flow x 1) (fixed (z^m)) g (halfEntries x z m s) (halfEntries x z m t)

def weightGap (s t : Trunk.Side) :=
  massOfTypes x z m (z^m) s * (z^m + x*(z^m)^degree t) * massOfTypes x z m 1 t -
  massOfTypes x z m (z^m) t * (z^m + x*(z^m)^degree s) * massOfTypes x z m 1 s

variable {s t u v : Trunk.Side}

lemma actual_varied (e : Trunk.Match s t u v) (hz : z≠1) :
    scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (variedG x z m) s t =
    scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (variedG x z m) u v := by
  let g := (C (z^m)*(1+C x*(1+X))-C z*(1+C x))*C ((z-1)⁻¹)
  have he : C (z^m)*(1+C x*(1+X))+g = C z*(1+C x+g) := by
    have h := congrArg (C : ℚ →+* R) (mul_inv_cancel₀ (sub_ne_zero.mpr hz))
    rw [map_mul,map_sub,map_one] at h
    unfold g
    linear_combination -(C (z^m)*(1+C x*(1+X))-C z*(1+C x))*h
  have k := congrArg transverse (e.core _ _ _ _ _ he)
  rw [map_scaledCore transverse _ _ _ _ g (n:=2) s t,
    map_scaledCore transverse _ _ _ _ g (n:=2) u v,transverse_C,transverse_C,transverse_C,
    transverse_v] at k
  exact k

lemma entries_product (hx : 0<x) (hz : 0<z) (g : Jet)
    (a : Seat.Isolated s) (b : Seat.Isolated t) :
    scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s t =
      (halfScale x z m s * halfScale x z m t) * variedPair x z m g s t := by
  change joined _ _ _ _ (upperThree _ _ _ _ _ s) (upperThree _ _ _ _ _ t) = _
  rw [scaled_entries x z m hx hz g a,scaled_entries x z m hx hz g b,variedPair,joined,joined,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [transfer_scale]
  ring

lemma joint_mass (s t : Trunk.Side) :
    childMass x z s * childMass x z t =
      terminalProd x z ((Deck.edges (Deck.bright s + Deck.bright t)).map Prod.snd) := by
  rw [record_tips,childMass,childMass,←packet_terminals,Multiset.map_add,Multiset.prod_add]

lemma joint_response (h : BrightGood s t u v) (w : ℚ) :
    sideResponseSum x z m w s + sideResponseSum x z m w t =
    sideResponseSum x z m w u + sideResponseSum x z m w v := by
  rw [sideResponseSum,sideResponseSum,sideResponseSum,sideResponseSum,
    ←response_add,←response_add,←Deck.edges_add,←Deck.edges_add,h.2]

lemma joint_scale (h : BrightGood s t u v) :
    halfScale x z m s * halfScale x z m t = halfScale x z m u * halfScale x z m v := by
  rw [halfScale,halfScale,halfScale,halfScale,flow_mul,flow_mul,
    joint_response x z m h,joint_mass,joint_mass,h.2]

lemma varied_pair_eq (hx : 0<x) (hz : 0<z) (hn : z≠1) (e : EdgePair s t u v)
    (h : BrightGood s t u v) :
    variedPair x z m (variedG x z m) s t = variedPair x z m (variedG x z m) u v := by
  have k := actual_varied x z m e.compare hn
  rw [entries_product x z m hx hz _ ⟨e.left.1,width_empty e.free⟩ ⟨e.left.2,width_empty e.other⟩,
    entries_product x z m hx hz _ ⟨e.right.1,width_empty e.free'⟩ ⟨e.right.2,width_empty e.other'⟩,
    joint_scale x z m h] at k
  have p (a : Trunk.Side) : 0<childMass x z a :=
    rational_prod_pos _ _ (fun _ _ => terminal_positive x z hx hz _)
  apply flow_cancel _ k
  rw [TrivSqZeroExt.fst_mul,halfScale,halfScale,flow_fst,flow_fst]
  exact mul_ne_zero (p u).ne' (p v).ne'

end D7.Zero
end

-- Original module D7.ZeroPairGap
/-!
# The transverse slope equation at unequal centre degrees

Only the derivatives of the two third entries change. The derivative
of the parameter g cancels, since the constant entries were already
matched by the neighbour type lists.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def openJet (a b c r d : ℚ) : Vector3 Jet := ![fixed a,flow b r,flow c d]

def joinJet (x y : ℚ) (g : Jet) (a b c r d e f k l h : ℚ) :=
  joined (fixed x) (flow x 1) (fixed y) g (openJet a b c r d) (openJet e f k l h)

lemma join_difference (x y : ℚ) (g : Jet) (a b c r d e f k l h d' h' : ℚ)
    (eq : d+h=d'+h')
    (he : joinJet x y g a b c r d e f k l h = joinJet x y g a b c r d' e f k l h') :
    g.fst * (c*(y*e+x*f)-k*(y*a+x*b)) * (d-d') = 0 := by
  have q := congrArg TrivSqZeroExt.snd he
  simp [joinJet,openJet,joined,vertex,transfer,Fin.sum_univ_three,fixed_fst,fixed_snd,
    flow_fst,flow_snd] at q
  linear_combination q-g.fst*(k*(y*a+x*b)-(y+x)*c*k)*eq

lemma varied_constant (x z : ℚ) (m : ℕ) :
    (variedG x z m).fst = (z^m-z)*(1+x)*(z-1)⁻¹ := by
  rw [variedG,D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_mul,D7.HomRules.map_mul,
    D7.HomRules.map_add,D7.HomRules.map_add,transverse_C,transverse_C,transverse_C,transverse_C,transverse_v]
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_one,D7.HomRules.map_one,fixed_fst,flow_fst]
  ring

lemma entries_as_open (x z : ℚ) (m : ℕ) (s : Trunk.Side) :
    halfEntries x z m s = openJet (massOfTypes x z m 1 s)
      ((z^m)^degree s*massOfTypes x z m 1 s) (massOfTypes x z m (z^m) s)
      (rootShares x z m s) (scoreGap x z m s) := rfl

variable {s t u v : Trunk.Side} (x z : ℚ) (m : ℕ)

lemma score_gap_eq (hx : 0<x) (hz : 0<z) (hn : z≠1) (hy : z^m ≠ z)
    (e : EdgePair s t u v) (o : Oriented s t u v) :
    weightGap x z m s t * (scoreGap x z m s-scoreGap x z m u) = 0 := by
  have h := o.good e.compare
  have k := varied_pair_eq x z m hx hz hn e h
  have d : scoreGap x z m s + scoreGap x z m t = scoreGap x z m u + scoreGap x z m v := by
    simp only [scoreGap]
    linear_combination joint_response x z m h (z^m)-joint_response x z m h 1
  have hn' : (variedG x z m).fst ≠ 0 := by
    rw [varied_constant]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hy) (by positivity))
      (inv_ne_zero (sub_ne_zero.mpr hn))
  simp only [variedPair,entries_as_open,massOfTypes,rootShares,←o.first.1,←o.second.1,
    ←o.headA,←o.headB] at k
  have q := join_difference x (z^m) (variedG x z m)
    (massOfTypes x z m 1 s) ((z^m)^degree s * massOfTypes x z m 1 s)
    (massOfTypes x z m (z^m) s) (rootShares x z m s) _
    (massOfTypes x z m 1 t) ((z^m)^degree t * massOfTypes x z m 1 t)
    (massOfTypes x z m (z^m) t) (rootShares x z m t) _ _ _ d k
  rw [mul_assoc] at q
  have f := (mul_eq_zero.mp q).resolve_left hn'
  unfold weightGap
  linear_combination f

end D7.Zero
end

-- Original module D7.ZeroPairRegular
/-!
# Cancelling the unequal coefficient at all positive x

A weighted polynomial identity on the positive rational axis can be
divided by any weight with nonzero constant after clearing denominators.
The conclusion includes isolated positive zeros of that weight.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def OnRay (f : ℚ → ℚ) : Prop :=
  ∃ p q : R, ∀ x : ℚ, 0 ≤ x → eval x q ≠ 0 ∧ eval x p = f x * eval x q

lemma const_ray (c : ℚ) : OnRay (fun _ => c) := ⟨C c,1,fun x _ => by simp⟩

lemma variable_ray : OnRay (fun x => x) := ⟨X,1,fun x _ => by simp⟩

variable {f g : ℚ → ℚ}

lemma OnRay.add (a : OnRay f) (b : OnRay g) : OnRay (fun x => f x+g x) := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  refine ⟨p*s+r*q,q*s,fun x hx => ?_⟩
  obtain ⟨l,u⟩ := h x hx
  obtain ⟨m,v⟩ := k x hx
  rw [eval_mul,eval_add,eval_mul,eval_mul,u,v]
  exact ⟨mul_ne_zero l m,by ring⟩

lemma OnRay.mul (a : OnRay f) (b : OnRay g) : OnRay (fun x => f x*g x) := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  refine ⟨p*r,q*s,fun x hx => ?_⟩
  obtain ⟨l,u⟩ := h x hx
  obtain ⟨m,v⟩ := k x hx
  rw [eval_mul,eval_mul,u,v]
  exact ⟨mul_ne_zero l m,by ring⟩

lemma OnRay.sub (a : OnRay f) (b : OnRay g) : OnRay (fun x => f x-g x) := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using a.add ((const_ray (-1)).mul b)

lemma OnRay.sum {α : Type} (l : Multiset α) {F : ℚ → α → ℚ}
    (h : ∀ i, OnRay (fun x => F x i)) : OnRay (fun x => (l.map (F x)).sum) := by
  induction l using Multiset.induction_on with
  | empty => simpa using const_ray 0
  | cons i l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h i).add ih

lemma OnRay.prod {α : Type} (l : Multiset α) {F : ℚ → α → ℚ}
    (h : ∀ i, OnRay (fun x => F x i)) : OnRay (fun x => (l.map (F x)).prod) := by
  induction l using Multiset.induction_on with
  | empty => simpa using const_ray 1
  | cons i l ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (h i).mul ih

theorem cancel_on_ray (a : OnRay f) (b : OnRay g) (h0 : f 0 ≠ 0)
    (e : ∀ x : ℚ, 0<x → f x * g x=0) : ∀ x : ℚ, 0<x → g x=0 := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  have hp : p ≠ 0 := by
    intro he
    obtain ⟨l,u⟩ := h 0 le_rfl
    rw [he,eval_zero] at u
    exact (mul_ne_zero h0 l) u.symm
  have he : p*r=0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0<x at hx
    change eval x _=eval x _
    rw [eval_mul,(h x hx.le).2,(k x hx.le).2,mul_mul_mul_comm,e x hx,zero_mul,eval_zero]
  have hr := (mul_eq_zero.mp he).resolve_left hp
  intro x hx
  obtain ⟨l,u⟩ := k x hx.le
  rw [hr,eval_zero] at u
  exact (mul_eq_zero.mp u.symm).resolve_right l

lemma simple_rate_ray {w z : ℚ} (hw : 0<w) (hz : 0<z) (i : ℕ) :
    OnRay (fun x => x*z^i/(w+x*z^i)) := by
  refine ⟨X*C (z^i),C w+X*C (z^i),fun x hx => ?_⟩
  rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
  have hn : w+x*z^i ≠ 0 := by positivity
  exact ⟨hn,(div_mul_cancel₀ _ hn).symm⟩

lemma scores_ray {w z : ℚ} (hw : 0<w) (hz : 0<z) (m : ℕ) (l : TypedTable) :
    OnRay (fun x => responseSum x z m w l) := by
  apply OnRay.sum
  intro i
  exact (simple_rate_ray hw hz (encodeType m i.1)).mul (simple_rate_ray one_pos hz i.2)

lemma gap_ray {z : ℚ} (hz : 0<z) (m : ℕ) (s : Trunk.Side) :
    OnRay (fun x => scoreGap x z m s) :=
  (scores_ray (pow_pos hz _) hz m _).sub (scores_ray one_pos hz m _)

lemma masses_ray (z w : ℚ) (m : ℕ) (s : Trunk.Side) :
    OnRay (fun x => massOfTypes x z m w s) := by
  apply OnRay.prod
  intro k
  exact (const_ray _).add (variable_ray.mul (const_ray _))

lemma weight_ray (z : ℚ) (m : ℕ) (s t : Trunk.Side) :
    OnRay (fun x => weightGap x z m s t) := by
  have e (s t : Trunk.Side) :=
    ((masses_ray z (z^m) m s).mul
      ((const_ray (z^m)).add (variable_ray.mul (const_ray ((z^m)^degree t))))).mul
        (masses_ray z 1 m t)
  exact (e s t).sub (e t s)

end D7.Zero
end

-- Original module D7.ZeroPairDecode
/-!
# Reading the difference of the two encoded edge tables

Changing the third denominator from 1 to z^m lowers exactly one
parent degree. Both tables use the same low terminal label. For m
larger than all labels the high endpoints are read without ambiguity.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} {x z : ℚ} {m : ℕ}

lemma mass_at_zero (z w : ℚ) (m : ℕ) (hs : widths s=0) :
    massOfTypes 0 z m w s = w^degree s := by
  simp [massOfTypes,Multiset.map_const',neighbours_card,hs]

lemma weight_at_zero (hz : 0<z) (hn : z≠1) (hm : 1<m)
    (a : EdgePair s t u v) (d : degree s≠degree t) :
    weightGap 0 z m s t ≠ 0 := by
  have h : z^m≠1 := fun e => (show m≠0 by omega)
    (pow_right_injective₀ hz hn (e.trans (pow_zero _).symm))
  simp only [weightGap,mass_at_zero _ _ _ a.free,mass_at_zero _ _ _ a.other,
    one_pow,zero_mul,add_zero,mul_one,sub_ne_zero]
  exact fun e => d (pow_right_injective₀ (pow_pos hz _) h (mul_right_cancel₀ (pow_pos hz _).ne' e))

theorem separate_gap (hx : 0<x) (hz : 0<z) (hm : 1<m)
    (a : EdgePair s t u v) (o : Oriented s t u v) (d : degree s≠degree t) :
    scoreGap x z m s = scoreGap x z m u := by
  by_cases hn : z=1
  · simp [scoreGap,hn]
  have hy : z^m≠z := fun e => hm.ne' (pow_right_injective₀ hz hn (e.trans (pow_one _).symm))
  apply sub_eq_zero.mp
  exact cancel_on_ray (weight_ray z m s t) ((gap_ray hz m s).sub (gap_ray hz m u))
    (weight_at_zero hz hn hm a d) (fun b hb => score_gap_eq b z m hb hz hn hy a o) x hx

def encodeEdge (m : ℕ) (e : Kind × ℕ) := ends (encodeType m e.1) e.2
def lowerEdge (m : ℕ) (e : Kind × ℕ) := ends (encodeType m e.1-m) e.2
def Packed (m : ℕ) (l : TypedTable) : Prop :=
  ∀ e ∈ l, 0<e.1.1 ∧ e.1.2<m ∧ e.2<m

lemma parent_large {k : Kind} (h : 0<k.1) (m : ℕ) : m ≤ encodeType m k :=
  (Nat.le_mul_of_pos_right m h).trans (Nat.le_add_right _ _)

lemma lower_rate (x : ℚ) (hz : 0<z) {k : Kind} (h : 0<k.1) (m : ℕ) :
    weightRate x z m (z^m) k = chance x z (encodeType m k-m) := by
  have hp : z^encodeType m k = z^m*z^(encodeType m k-m) := by
    rw [←pow_add,Nat.add_sub_of_le (parent_large h m)]
  rw [weightRate,chance,hp,mul_left_comm x,
    show z^m+z^m*(x*z^(encodeType m k-m)) = z^m*(1+x*z^(encodeType m k-m)) by ring]
  exact mul_div_mul_left _ _ (pow_pos hz _).ne'

lemma raised_score (x z : ℚ) (m : ℕ) (l : TypedTable) :
    responseSum x z m 1 l = edgeSum x z (l.map (encodeEdge m)) := by
  simp only [responseSum,edgeSum,Multiset.map_map,Function.comp_def,encodeEdge,ends_score]
  rfl

lemma lowered_score (x : ℚ) (hz : 0<z) {l : TypedTable} (h : Packed m l) :
    responseSum x z m (z^m) l = edgeSum x z (l.map (lowerEdge m)) := by
  rw [edgeSum,Multiset.map_map,responseSum]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro e he
  rw [Function.comp_apply,lowerEdge,ends_score,lower_rate x hz (h _ he).1]

lemma packed_congr {l k : TypedTable} (hl : Packed m l) (hk : Packed m k)
    (h : ∀ x z : ℚ, 0<x → 0<z →
      responseSum x z m (z^m) l - responseSum x z m 1 l =
      responseSum x z m (z^m) k - responseSum x z m 1 k) :
    l.map (encodeEdge m) + k.map (lowerEdge m) =
      k.map (encodeEdge m) + l.map (lowerEdge m) := by
  have good (a b : TypedTable) : ordered (a.map (encodeEdge m) + b.map (lowerEdge m)) := by
    intro p hp
    rcases Multiset.mem_add.mp hp with he|he
    · obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp he
      exact ends_le _ _
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp he
    exact ends_le _ _
  apply edgeSum_injective (good _ _) (good _ _)
  intro x z hx hz
  have e := h x z hx hz
  rw [lowered_score _ hz hl,lowered_score _ hz hk,raised_score,raised_score] at e
  rw [edgeSum_add,edgeSum_add]
  linear_combination -e

end D7.Zero
end

-- Original module D7.ZeroPairDescend
/-!
# Descent on the encoded parent degree

Every lowered edge has strictly smaller maximum endpoint than the
corresponding high edge. The largest remaining high edge therefore
has the same multiplicity in both tables. Removing it also removes
its lower image and yields equality by induction.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

lemma strict_image_eq {α : Type} [DecidableEq α] (h : α → ℕ) (f : α → α)
    {l k : Multiset α} (low : ∀ a ∈ l+k, h (f a)<h a)
    (e : l+k.map f=k+l.map f) : l=k := by
  induction l using Multiset.strongInductionOn generalizing k with
  | _ l ih =>
    by_cases hen : l+k=0
    · have r := congrArg Multiset.card hen
      rw [Multiset.card_add,Multiset.card_zero] at r
      rw [Multiset.card_eq_zero.mp (show l.card=0 by omega),
        Multiset.card_eq_zero.mp (show k.card=0 by omega)]
    obtain ⟨a,ha,top⟩ := Multiset.exists_max_image h hen
    have hn : a ∉ l.map f + k.map f := by
      rw [←Multiset.map_add]
      intro hm
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hm
      exact (low b hb).not_ge (top b hb)
    rw [Multiset.mem_add,not_or] at hn
    have c := congrArg (Multiset.count a) e
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr hn.1,
      Multiset.count_eq_zero.mpr hn.2,add_zero,add_zero] at c
    have both : a ∈ l ∧ a ∈ k := by
      rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,c,or_self] at ha
      rw [←Multiset.count_pos,←Multiset.count_pos,c,and_self]
      exact ha
    obtain ⟨l',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem both.2
    simp only [Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,
      Multiset.cons_inj_right] at e
    rw [Multiset.cons_add,Multiset.add_cons] at low
    refine congrArg (a ::ₘ ·) (ih l' (Multiset.lt_cons_self _ _) ?_ e)
    exact fun b hb => low b (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hb))

def parentDown (m : ℕ) (e : Ends) := ends (e.2-m) e.1

def unpackEdge (m : ℕ) (e : Ends) : Kind × ℕ := ((e.2 / m, e.2 % m),e.1)

variable {m : ℕ} {l k : TypedTable}

lemma packed_high (hl : Packed m l) {e : Kind × ℕ} (he : e ∈ l) :
    encodeEdge m e = (e.2,encodeType m e.1) := by
  have ht := (hl e he).2.2.trans_le (parent_large (hl e he).1 m)
  simp [encodeEdge,ends,ht.not_ge]

lemma packed_low (hl : Packed m l) {e : Kind × ℕ} (he : e ∈ l) :
    (parentDown m (encodeEdge m e)).2 < (encodeEdge m e).2 := by
  have hh := (hl e he).2.2
  have hp := parent_large (hl e he).1 m
  rw [packed_high hl he,parentDown,ends]
  split <;> simp only <;> omega

lemma pack_split (hl : Packed m l) :
    (l.map (encodeEdge m)).map (parentDown m) = l.map (lowerEdge m) := by
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e he
  rw [Function.comp_apply,packed_high hl he]
  rfl

lemma unpack_table (hl : Packed m l) : (l.map (encodeEdge m)).map (unpackEdge m) = l := by
  rw [Multiset.map_map]
  refine Eq.trans ?_ (Multiset.map_id _)
  apply Multiset.map_congr rfl
  intro e he
  have h := (hl e he).2.1
  have hm : 0<m := by omega
  rw [Function.comp_apply,packed_high hl he,unpackEdge,encodeType]
  simp only [add_comm (m*_),Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt h,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,id_eq,Prod.mk.eta]

theorem packed_injective (hl : Packed m l) (hk : Packed m k)
    (e : l.map (encodeEdge m) + k.map (lowerEdge m) =
      k.map (encodeEdge m) + l.map (lowerEdge m)) : l=k := by
  rw [←pack_split hk,←pack_split hl] at e
  have h : ∀ a ∈ l.map (encodeEdge m) + k.map (encodeEdge m), (parentDown m a).2 < a.2 := by
    intro a ha
    rcases Multiset.mem_add.mp ha with ha|ha
    · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      exact packed_low hl hb
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    exact packed_low hk hb
  have q := strict_image_eq Prod.snd (parentDown m) h e
  rw [←unpack_table hl,←unpack_table hk,q]

end D7.Zero
end

-- Original module D7.ZeroPairRecover
/-!
# Completion for two isolated zero centres

Choose a common integer packing all terminal and parent labels. The
transverse equation recovers the lower side's edge table when the two
degrees differ. Equal degrees use the symmetric splitting argument.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma valid_bright_table (s : Trunk.Side) : ValidTable (Deck.edges (Deck.bright s)) := by
  intro a ha
  obtain ⟨j,hj,h⟩ := Multiset.mem_bind.mp ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hj
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨Multiset.card_pos.mpr (Multiset.ne_zero_iff_exists_mem.mpr ⟨i,hi⟩),row_pos b i hi⟩

lemma packing_exists {l k : TypedTable} (hl : ValidTable l) (hk : ValidTable k) :
    ∃ m : ℕ, 1<m ∧ Packed m l ∧ Packed m k := by
  let f : Kind × ℕ → ℕ := fun x => x.1.2+x.2
  let m := ((l+k).map f).sum+2
  have bound (i : Kind × ℕ) (hi : i ∈ l+k) : i.1.2 < m ∧ i.2 < m := by
    have h : i.1.2+i.2 ≤ ((l+k).map f).sum :=
      Multiset.le_sum_of_mem (show f i ∈ (l+k).map f from Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
    unfold m
    omega
  exact ⟨m,by unfold m;omega,
    fun i hi => ⟨(hl i hi).1,bound i (Multiset.mem_add.mpr (.inl hi))⟩,
    fun i hi => ⟨(hk i hi).1,bound i (Multiset.mem_add.mpr (.inr hi))⟩⟩

theorem separated_table (e : EdgePair s t u v) (o : Oriented s t u v) (d : degree s≠degree t) :
    Deck.edges (Deck.bright s) = Deck.edges (Deck.bright u) := by
  obtain ⟨m,hm,a,b⟩ := packing_exists (valid_bright_table s) (valid_bright_table u)
  apply packed_injective a b
  apply packed_congr a b
  intro x z hx hz
  exact separate_gap hx hz hm e o d

theorem EdgePair.side_good (e : EdgePair s t u v) (d : degree s<degree t) :
    Deck.Good (Deck.bright s) (Deck.bright u) := by
  have o := e.ordered d
  exact ⟨by rw [Deck.bright_types,Deck.bright_types,o.first.1],
    separated_table e o d.ne⟩

theorem EdgePair.small_first (e : EdgePair s t u v) (d : degree s<degree t) :
    allChildren s t=allChildren u v :=
  empty_finish e (e.ordered d) (fun _ => e.side_good d)

theorem EdgePair.recover (e : EdgePair s t u v) : allChildren s t=allChildren u v := by
  rcases lt_trichotomy (degree s) (degree t) with h|h|h
  · exact e.small_first h
  · exact e.equal_degree h
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact e.flip.small_first h

theorem bare_edge_children (m : Trunk.Match s t u v) (a : BarePair s t)
    (hs : widths s=0) (ht : widths t=0) : allChildren s t=allChildren u v := by
  have n : nu s t=1 := by rw [nu,bare_edge_case a hs ht,matching]
  have b : BareMatch s t u v := ⟨m,a,(star_centre_count m n).mp a⟩
  rcases b.orient_edge hs ht with e|e
  · exact e.recover
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact e.recover

theorem bare_one_children (m : Trunk.Match s t u v) (a : BarePair s t) (n : nu s t=1) :
    allChildren s t=allChildren u v := by
  by_cases h : widths s≠0 ∨ widths t≠0
  · exact bare_star_children m a n h
  push Not at h
  exact bare_edge_children m a h.1 h.2

open SimpleGraph
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem bare_one_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (p : Geometry.Presentation G 2) (a : BarePair p.s p.t)
    (n : nu p.s p.t=1) : Nonempty (G ≃g H) := by
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact bare_one_children (observations hg hh hd e p q) a n

end D7.Zero
end
