import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroEdgeInputs

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroSoloMass
/-!
# Reading the leading mass without knowing the allocation of the roots

The comparison used below covers the singleton boundary after subtracting
its extra terms. It also permits one empty multiset of zero children.
Matching the total number of zero children and the positive root labels suffices; the
two centre weights need not yet be paired.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

structure MassPair (s t u v : Trunk.Side) : Prop where
  compare : Trunk.Match s t u v
  count : (zeroRows s).card + (zeroRows t).card = (zeroRows u).card + (zeroRows v).card
  roots : (positive s+positive t).map childType=(positive u+positive v).map childType
  mass : ∀ x z a : ℚ, x ≠ 0 → (z-1)*a=1+x → testMass x z a s t = testMass x z a u v

variable {s t u v : Trunk.Side}

lemma MassPair.scale (e : MassPair s t u v) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have h := e.count
  have k := congrArg Multiset.card e.compare.tips
  simp only [Multiset.card_add] at k
  unfold scaleCode
  rw [mul_mul_mul_comm,mul_mul_mul_comm (d^(zeroRows u).card),←pow_add,←pow_add,
    ←pow_add,←pow_add,h]
  congr 2
  omega

lemma MassPair.root_code (e : MassPair s t u v) (z : ℚ) :
    rootCode z s * rootCode z t = rootCode z u * rootCode z v := by
  have k := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) e.roots
  simpa only [rootCode,Multiset.map_add,Multiset.prod_add,Multiset.map_map,Function.comp_def,
    childType] using k

lemma MassPair.coupled (e : MassPair s t u v) (hs : positive s ≠ 0) (hu : positive u ≠ 0)
    (ht : Passive t) (hv : Passive v) : coupledCode s t = coupledCode u v := by
  apply positive_ext
  intro d b hd hb
  have h0 := zero_lt_one.trans hb
  have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have hn : 0 < rootCode (1+d) s := rational_prod_pos _ _ (by intros;positivity)
  have hr := e.root_code (1+d)
  simp only [rootCode,ht.empty,hv.empty,Multiset.map_zero,Multiset.prod_zero,mul_one] at hr
  change rootCode (1+d) s = rootCode (1+d) u at hr
  apply mul_left_cancel₀ hn.ne'
  rw [coupled_sample h0 hd hs ht,hr,coupled_sample h0 hd hu hv,
    e.scale,e.mass _ _ _ (inv_ne_zero h0.ne') he]

theorem MassPair.corrected (e : MassPair s t u v) (hs : positive s ≠ 0) (hu : positive u ≠ 0)
    (ht : Passive t) (hv : Passive v) (hw : widths s + widths t = widths u + widths v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v ∧ direct t=direct v ∧
      packetLabels s=packetLabels u := by
  obtain ⟨ha,hp,he⟩ := active_extracted ht hv (e.coupled hs hu ht hv)
  have ha' : widths s = widths u := congrArg (Multiset.map Multiset.card) ha
  rw [ha'] at hw
  have hw' := add_left_cancel hw
  have hm := congrArg Multiset.card e.compare.tips
  simp only [Multiset.card_add,terminal_exponent,hp,ha,labels_passive ht.empty,
    labels_passive hv.empty] at hm
  have hl : rowTotal (zeroRows t) = rowTotal (zeroRows v) := congrArg Multiset.sum hw'
  obtain ⟨hz,hk⟩ := passive_extracted he hw' (by omega)
  exact ⟨ha,hz,hk,hp⟩

lemma active_joint (s t : Trunk.Side) : activePart s * activePart t = codeTerms s t := by
  rw [activePart,activePart,rowPack,rowPack,codeTerms,crests,crests,crests,Multiset.map_add,
    Multiset.prod_add,powers,powers,powers,Multiset.map_add,RowRec.product_add,mul_mul_mul_comm]

lemma clean_sample {b d : ℚ} (hb : 0 < b) (hd : 0 < d) (h : CleanPair s t) :
    b⁻¹ * (rootCode (1+d) s * rootCode (1+d) t) * atPair d b (codeTerms s t) =
      (scaleCode d b s * scaleCode d b t) * testMass b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [←active_joint,D7.HomRules.map_mul,mul_assoc,mul_mul_mul_comm (rootCode _ s),
    selected_scale hb hd,selected_scale hb hd,testMass,h.1 _,h.2 _]
  ring

theorem MassPair.clean_rows (e : MassPair s t u v) (a : CleanPair s t) (b : CleanPair u v) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  have H : codeTerms s t = codeTerms u v := by
    apply positive_ext
    intro d w hd hw
    have h0 := zero_lt_one.trans hw
    have he : (1+d-1)*((1+w⁻¹)/d) = 1+w⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    apply mul_left_cancel₀ (mul_pos (inv_pos.mpr h0) (mul_pos (hn s) (hn t))).ne'
    rw [clean_sample h0 hd a,e.root_code,clean_sample h0 hd b,
      e.scale,e.mass _ _ _ (inv_ne_zero h0.ne') he]
  unfold codeTerms at H
  exact le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm)

end D7.Zero
end

-- Original module D7.ZeroSoloLayout
/-!
# Finding the only positive child

The centre carrying this child is recognizable when the zero-child
counts differ. If an alternative orientation is possible, the matched
branching hints show that the centre degrees coincide. The edge table
can then be read without that orientation and determines the child's
entire row, including the case of a single terminal.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure Solo (s t : Trunk.Side) : Prop where
  one : (positive s).card = 1
  other : positive t=0

variable {s t u v : Trunk.Side}

lemma Solo.count (h : Solo s t) : countBright s t = 1 := by
  simp [countBright,h.one,h.other]

lemma Solo.active (h : Solo s t) : positive s ≠ 0 :=
  Multiset.card_pos.mp (by rw [h.one];omega)

lemma solo_cases (h : countBright s t=1) : Solo s t ∨ Solo t s := by
  unfold countBright at h
  by_cases e : (positive s).card=1
  · exact .inl ⟨e,Multiset.card_eq_zero.mp (by omega)⟩
  exact .inr ⟨by omega,Multiset.card_eq_zero.mp (by omega)⟩

lemma Solo.branching (h : Solo s t) (hw : widths s ≠ 0) : 2 ≤ (children s).card := by
  have hp := Multiset.card_pos.mpr hw
  rw [zero_child_count,h.one]
  omega

lemma Solo.types (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (hc : centres s t=centres u v) : (positive s).map childType=(positive u).map childType := by
  simpa only [a.other,b.other,add_zero] using m.positive_types hc

lemma Solo.placement (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) : EdgePlacement s t u v := by
  refine ⟨e.centres.1,e.centres.2,.inr ?_⟩
  rw [child_kinds_split,child_kinds_split,child_kinds_split,child_kinds_split,e.sizesA,e.sizesB,
    a.types b m (aligned_centres e),a.other,b.other]
  exact ⟨rfl,rfl⟩

lemma Solo.cross_counts (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) :
    (widths s).card = (widths t).card ∧ State.matchedSide s u ∧ State.matchedSide t v := by
  have f : (children s).card ≠ (children v).card := by
    rw [zero_child_count,zero_child_count,a.one,b.other,Multiset.card_zero,e.sizesA]
    omega
  obtain ⟨l,r⟩ := (State.branching_centres m).resolve_right (fun h => f h.1.1)
  refine ⟨?_,l,r⟩
  have k := l.1
  rw [zero_child_count,zero_child_count,a.one,b.one,←e.sizesB] at k
  omega

lemma Solo.cross_degree (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) (hw : widths s ≠ 0) :
    degree s = degree t := by
  have h := (a.cross_counts b m e).2.1
  rw [e.headB,degree_eq,degree_eq,h.1,h.2 (a.branching hw)]

lemma edges_without_empty (A : Deck.Bag) :
    Deck.edges (A.filter fun a => a.2 ≠ 0) = Deck.edges A := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons a A ih =>
    by_cases ha : a.2=0 <;> simp [ha,Deck.edges] at ih ⊢ <;> exact ih

lemma bright_edges (s : Trunk.Side) : Deck.edges (Deck.bright s) = Deck.edges (positive s) := by
  rw [←real_children,edges_without_empty]

lemma only_child {a b : Tag} (h : childType a = childType b)
    (e : Deck.edges {a} = Deck.edges {b}) : a=b := by
  refine Prod.ext (congrArg Prod.snd h) ?_
  have k := congrArg (Multiset.map Prod.snd) e
  simpa [Deck.edges,Multiset.map_map] using k

lemma Solo.read (a : Solo s t) (b : Solo u v)
    (hk : (positive s).map childType=(positive u).map childType)
    (he : Deck.edges (Deck.bright s + Deck.bright t) =
      Deck.edges (Deck.bright u + Deck.bright v)) : positive s=positive u := by
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp a.one
  obtain ⟨k,hl⟩ := Multiset.card_eq_one.mp b.one
  rw [Deck.edges_add,Deck.edges_add,bright_edges,bright_edges,bright_edges,bright_edges,
    a.other,b.other,hj,hl] at he
  rw [hj,hl,Multiset.map_singleton,Multiset.map_singleton] at hk
  rw [hj,hl,only_child (Multiset.singleton_inj.mp hk) (add_right_cancel he)]

lemma Solo.equal (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) : positive s=positive u :=
  a.read b (a.types b m (aligned_centres e))
    (positive_edges m (a.placement b m e) e.left e.right)

lemma Solo.cross_equal (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) (hw : widths s ≠ 0) : positive s=positive u := by
  have hc : centreType s=centreType t :=
    Prod.ext (a.cross_degree b m e hw) (e.left.1.trans e.left.2.symm)
  have h : EdgePlacement s t v u := ⟨e.centres.1,e.centres.2,.inl hc⟩
  have he := positive_edges (exchange_right m) h e.left e.right
  rw [add_comm (Deck.bright v)] at he
  have hk := aligned_centres e
  rw [centres,centres,add_comm ({centreType v} : Multiset Kind),←centres,←centres] at hk
  exact a.read b (a.types b m hk) he

end D7.Zero
end

-- Original module D7.ZeroSoloCounts
/-!
# Information preserved when orienting by the only positive child

Align by this child, even if this crosses the original zero forest
orientation. Both numbers of zero children and both numbers of direct
terminals remain aligned, and the reversed leading values are equal.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

structure SoloMatch (s t u v : Trunk.Side) : Prop where
  compare : Trunk.Match s t u v
  lhs : Solo s t
  rhs : Solo u v
  first : BarePair s t
  second : BarePair u v
  child : positive s=positive u
  width : widths s + widths t = widths u + widths v
  darkA : (zeroRows s).card = (zeroRows u).card
  darkB : (zeroRows t).card = (zeroRows v).card
  directA : (direct s).card = (direct u).card
  directB : (direct t).card = (direct v).card
  high : ∀ x z a : ℚ, (z-1)*a=1+x → barPair x z a 0 s t = barPair x z a 0 u v

variable {s t u v : Trunk.Side}

lemma bar_swap (x z a : ℚ) (s t : Trunk.Side) :
    barPair x z a 0 s t = barPair x z a 0 t s := by
  unfold barPair
  rw [add_comm (effective s) (positive t).card, add_comm (positive s).card (effective t),add_comm (positive s).card (positive t).card]
  ring

lemma solo_counts (hd : degree s = degree u) (hw : (widths s).card=(widths u).card)
    (hp : (positive s).card=(positive u).card) :
    (direct s).card=(direct u).card := by
  rw [direct_total,direct_total,hw,hp] at hd
  exact add_left_cancel hd

lemma Solo.aligned_match (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) : SoloMatch s t u v := by
  have l := congrArg Multiset.card e.sizesA
  have r := congrArg Multiset.card e.sizesB
  refine ⟨m,a,b,e.left,e.right,a.equal b m e,congrArg₂ (·+·) e.sizesA e.sizesB,?_,?_,
    solo_counts e.headA l (a.one.trans b.one.symm),
    solo_counts e.headB r (by rw [a.other,b.other]),?_⟩
  · rwa [zero_widths,zero_widths] at l
  · rwa [zero_widths,zero_widths] at r
  exact high_bare m e (by rw [a.count];omega)

lemma Solo.cross_match (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) (hw : widths s ≠ 0) : SoloMatch s t u v := by
  have k := (a.cross_counts b m e).1
  have l := k.trans (congrArg Multiset.card e.sizesB)
  have r := k.symm.trans (congrArg Multiset.card e.sizesA)
  have f := a.cross_degree b m e hw
  refine ⟨m,a,b,e.left,e.right.symm,a.cross_equal b m e hw,?_,?_,?_,
    solo_counts (f.trans e.headB) l (a.one.trans b.one.symm),
    solo_counts (f.symm.trans e.headA) r (by rw [a.other,b.other]),?_⟩
  · rw [e.sizesA,e.sizesB,add_comm]
  · rwa [zero_widths,zero_widths] at l
  · rwa [zero_widths,zero_widths] at r
  intro x z w ha
  exact (high_bare (exchange_right m) e (by rw [a.count];omega) _ _ _ ha).trans
    (bar_swap _ _ _ _ _)

theorem solo_match (m : Trunk.Match s t u v) (n : nu s t=2) (a : Solo s t) (b : Solo u v) :
    SoloMatch s t u v := by
  rcases align_from_double m n with e|e
  · exact a.aligned_match b m e
  exact a.cross_match b m e ((nu_two s t).mp n).2.2.1

end D7.Zero
end

-- Original module D7.ZeroSoloExtra
/-!
# The three extra terms with only one positive child

The two ordinary-to-third products that were previously below the
cutoff can now survive, as can the third-to-third product. Their
values need only the positive row and the known side counts.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable (x z a : ℚ)

def rareEntry (s : Trunk.Side) := (0:ℚ)^(direct s).card * revZero x z a 0 s

def rarePart (s t : Trunk.Side) := a *
  (rareEntry x z a s * reversedThird x z 0 t +
    reversedThird x z 0 s * rareEntry x z a t -
      reversedThird x z 0 s * reversedThird x z 0 t)

lemma third_shape (s : Trunk.Side) :
    reversedThird x z 0 s = ((positive s).map (topLit x z 0)).prod * (-1:ℚ)^(zeroRows s).card := by
  have e : (zeroRows s).map (topDark x z 0) = (zeroRows s).map (fun _ => (-1:ℚ)) := by
    apply Multiset.map_congr rfl
    intro c hc
    simp [topDark,zero_pow (zero_size hc).ne',terminalProd,Multiset.map_const']
  simp [reversedThird,e,terminalProd,Multiset.map_const']

lemma rare_shape (s : Trunk.Side) :
    rareEntry x z a s = (0:ℚ)^(direct s).card *
      (((positive s).map (flippedLit x z 0)).prod * a^(zeroRows s).card) := by
  have h : flippedDark x z a 0 0 = fun _ => a := by
    funext c
    simp [flippedDark,terminalProd,Multiset.map_const']
  by_cases hd : direct s=0
  · simp [rareEntry,revZero,flippedBase,h,hd,terminalProd,Multiset.map_const']
  rw [rareEntry,zero_pow (mt Multiset.card_eq_zero.mp hd),zero_mul,zero_mul]

variable {s t u v : Trunk.Side}

lemma rare_equal (e : SoloMatch s t u v) : rarePart x z a s t = rarePart x z a u v := by
  simp only [rarePart,rare_shape,third_shape,e.darkA,e.darkB,e.directA,e.directB,e.child,
    e.lhs.other,e.rhs.other]

lemma rare_limit (h : Solo s t) (hs : BarePair s t) :
    barPair x z a 0 s t = x^2 * testMass x z a s t + rarePart x z a s t := by
  have l : effective s+(positive t).card-1=(direct s).card := by
    simp [effective,h.one,h.other]
  have r : (positive s).card+effective t-1=(direct t).card := by
    rw [effective,h.one,h.other,Multiset.card_zero]
    omega
  have hs' : effective s ≠ 0 := by simp [effective,h.one]
  have ht' : (positive t).card = 0 := by simp [h.other]
  have q := sum_adjustment x z a t
  rw [ht',pow_zero,mul_one] at q
  rw [barPair,l,r,h.one,ht',add_zero,Nat.sub_self,pow_zero,pow_one,zero_mul,add_zero,
    zero_mul,add_zero,one_mul,one_mul,flip_limit _ _ _ hs.1,flip_limit _ _ _ hs.2,
    ite_eq_right hs',zero_add,rarePart,rareEntry,rareEntry,testMass,clean_lit h.active _,
    ←q,selected_factor,selected_factor,h.one,ht',pow_zero,pow_one]
  ring

theorem SoloMatch.mass_pair (e : SoloMatch s t u v) : MassPair s t u v := by
  refine ⟨e.compare,congrArg₂ (·+·) e.darkA e.darkB,by rw [e.child,e.lhs.other,e.rhs.other],?_⟩
  intro x z a hx ha
  have h := e.high x z a ha
  rw [rare_limit _ _ _ e.lhs e.first,rare_limit _ _ _ e.rhs e.second,rare_equal _ _ _ e] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hx) (add_right_cancel h)

end D7.Zero
end

-- Original module D7.ZeroSoloRecover
/-!
# Complete recovery with exactly one positive child

After subtraction of the additional leading terms, the passive half
is either detected or has no direct terminals and only one zero child.
Both alternatives determine the full zero-row pool. The positive child
was already read from the typed edge table.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma solitary_clean (a : positive t=0) (h : (zeroRows t).card=1) (r : direct t=0) :
    CleanSide t := by
  intro x
  simp [adjustment,a,State.effective,r,h]

theorem SoloMatch.rows (e : SoloMatch s t u v) (h : widths t ≠ 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  have ht := Multiset.card_pos.mpr h
  rw [zero_widths] at ht
  have he : direct t=0 ↔ direct v=0 := by
    rw [←Multiset.card_eq_zero,←Multiset.card_eq_zero,e.directB]
  by_cases nt : 1 < (zeroRows t).card ∨ direct t ≠ 0
  · have nv : 1 < (zeroRows v).card ∨ direct v ≠ 0 := by
      exact nt.imp (fun h => h.trans_eq e.darkB) (mt he.mpr)
    obtain ⟨l,r,_⟩ := e.mass_pair.corrected e.lhs.active e.rhs.active
      ⟨e.lhs.other,ht,nt⟩ ⟨e.rhs.other,ht.trans_eq e.darkB,nv⟩ e.width
    rw [l,r]
  have hd : direct t=0 := not_not.mp (fun hn => nt (.inr hn))
  have hs : (zeroRows t).card=1 := by omega
  exact e.mass_pair.clean_rows ⟨clean_lit e.lhs.active,solitary_clean e.lhs.other hs hd⟩
    ⟨clean_lit e.rhs.active,solitary_clean e.rhs.other (e.darkB.symm.trans hs) (he.mp hd)⟩

theorem SoloMatch.children_eq (e : SoloMatch s t u v) (h : widths t ≠ 0) :
    allChildren s t = allChildren u v :=
  Trunk.combine (e.rows h) (by rw [e.child,e.lhs.other,e.rhs.other])

theorem Solo.recover (h : Solo s t) (m : Trunk.Match s t u v) (n : nu s t=2) :
    allChildren s t=allChildren u v := by
  have k := (nu_two s t).mp n
  have j := (bright_count m n).symm.trans h.count
  rcases solo_cases j with l|r
  · exact (solo_match m n h l).children_eq k.2.2.2
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact (solo_match (exchange_right m) n h r).children_eq k.2.2.2

theorem solo_children (m : Trunk.Match s t u v) (n : nu s t=2) (h : countBright s t=1) :
    allChildren s t=allChildren u v := by
  rcases solo_cases h with a|b
  · exact a.recover m n
  rw [show allChildren s t=allChildren t s from add_comm _ _]
  exact b.recover (exchange_left m) ((exchange_left m).nu_eq.trans (m.nu_eq.symm.trans n))

theorem solo_alignment (m : Trunk.Match s t u v) (n : nu s t=2) (h : countBright s t=1) :
    s=u ∧ t=v ∨ s=v ∧ t=u := m.alignment (solo_children m n h)

theorem mixed_all_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 0 < countBright s t) :
    MixedTotals s t u v := by
  by_cases k : 2 ≤ countBright s t
  · exact mixed_totals m n k
  rcases solo_alignment m n (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  exact ⟨add_comm _ _,add_comm _ _⟩

theorem mixed_all_good (m : Trunk.Match s t u v) (n : nu s t=2) (h : 0 < countBright s t) :
    BrightGood s t u v := by
  by_cases k : 2 ≤ countBright s t
  · exact mixed_good m n k
  rcases solo_alignment m n (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  rw [BrightGood,add_comm (Deck.bright s)]
  exact ⟨rfl,rfl⟩

end D7.Zero
end

-- Original module D7.ZeroBareMass
/-!
# The highest coefficient before recognizing either centre weight

At two zero centres one may remove exactly the zero-labelled types
from the interior table. This fixes the list of all positive child
types and the total count of zero children. The proof applies to a
single star as well as a double star.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

structure BareMatch (s t u v : Trunk.Side) : Prop where
  compare : Trunk.Match s t u v
  first : BarePair s t
  second : BarePair u v

variable {s t u v : Trunk.Side}

lemma bare_interior {s t : Trunk.Side} (a : BarePair s t) :
    ((inner s t).filter fun p => p.2 ≠ 0) = (positive s+positive t).map childType := by
  rw [inner,Multiset.filter_add,allChildren,Multiset.map_add,Multiset.filter_add,
    Trunk.positive_types,Trunk.positive_types,Multiset.map_add]
  simp [centres,centreType,a.1,a.2]

lemma BareMatch.roots (m : BareMatch s t u v) :
    (positive s+positive t).map childType=(positive u+positive v).map childType := by
  rw [←bare_interior m.first,←bare_interior m.second,m.compare.interior]

lemma BareMatch.count (m : BareMatch s t u v) : countBright s t = countBright u v := by
  simpa only [countBright,Multiset.card_map,Multiset.card_add] using congrArg Multiset.card m.roots

lemma BareMatch.dark (m : BareMatch s t u v) :
    (zeroRows s).card+(zeroRows t).card = (zeroRows u).card+(zeroRows v).card := by
  have e := m.compare.count
  have h := m.count
  simp only [allChildren,Multiset.card_add,child_profile,zero_widths] at e
  unfold countBright at h
  omega

lemma BareMatch.flip (m : BareMatch s t u v) : BareMatch t s v u :=
  ⟨exchange_left (exchange_right m.compare),m.first.symm,m.second.symm⟩

lemma BareMatch.symm (m : BareMatch s t u v) : BareMatch u v s t :=
  ⟨m.compare.symm,m.second,m.first⟩

lemma BareMatch.reversed (m : BareMatch s t u v) (h : 0 < countBright s t)
    (x z a r : ℚ) (ha : (z-1)*a=1+x) (hr : r ≠ 0) :
    barPair x z (a*(1-z*r)) r s t = barPair x z (a*(1-z*r)) r u v := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have k := m.compare.core x x r⁻¹ z g he
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  apply mul_left_cancel₀ hr
  rw [←hg,bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) m.first h,
    bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) m.second (h.trans_eq m.count),
    exponent_total m.compare,k]

lemma BareMatch.high (m : BareMatch s t u v) (h : 0 < countBright s t)
    (x z a : ℚ) (ha : (z-1)*a=1+x) :
    barPair x z a 0 s t = barPair x z a 0 u v := by
  have k : barPair (C x) (C z) (C a*(1-C z*X)) X s t =
      barPair (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [pair_evaluation,pair_evaluation]
    exact m.reversed h _ _ _ _ ha hr.ne'
  simpa only [pair_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

lemma BareMatch.mass_pair (m : BareMatch s t u v) (h : 2 ≤ countBright s t) :
    MassPair s t u v := by
  refine ⟨m.compare,m.dark,m.roots,?_⟩
  intro x z a hx ha
  have k := m.high (by omega) x z a ha
  rw [mass_limit _ _ _ m.first h,mass_limit _ _ _ m.second (h.trans_eq m.count),m.count] at k
  exact mul_left_cancel₀ (pow_ne_zero _ hx) k

lemma BareMatch.clean (m : BareMatch s t u v) (h : 2 ≤ countBright s t) (a : CleanPair s t) :
    CleanPair u v := by
  have k : sampleMass s t = sampleMass u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0 < x at hx
    change eval x _ = eval x _
    rw [mass_sample,mass_sample]
    exact (m.mass_pair h).mass _ _ _ hx.ne' (by ring)
  have q := congrArg (eval 0) k
  simp only [mass_sample,add_zero,mul_one] at q
  apply clean_converse (h.trans_eq m.count)
  rw [←q,testMass,a.1 _,a.2 _]
  ring

end D7.Zero
end

-- Original module D7.ZeroBareStar
/-!
# Recognizing the distinguished leaf of a single zero star

The centre of the star is written first. The other centre must have a
positive child. In the clean case the zero rows are read before deciding
which leaf is a centre. With a correction, the opposite terminal list
determines the missing width sum and hence the distinguished weight.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure BareStar (s t u v : Trunk.Side) : Prop extends BareMatch s t u v where
  long : widths s ≠ 0
  short : widths t = 0
  long' : widths u ≠ 0
  short' : widths v = 0
  head : degree s=degree u
  spokes : degree t ::ₘ widths s = degree v ::ₘ widths u

variable {s t u v : Trunk.Side}

lemma empty_width_lit (h : Alive s) (e : widths s=0) : positive s ≠ 0 := by
  have k := Multiset.card_pos.mpr h
  rw [zero_child_count,e,Multiset.card_zero,zero_add] at k
  exact Multiset.card_pos.mp k

lemma bare_star_case (a : BarePair s t) (hs : widths s≠0) (ht : widths t=0) :
    configuration s t = .single 0 (degree s) (degree t ::ₘ widths s) := by
  simp [configuration,a.1,a.2,twoHeads,hs,ht]

lemma BareMatch.star (m : BareMatch s t u v) (hs : widths s≠0) (ht : widths t=0)
    (hu : widths u≠0) (hv : widths v=0) : BareStar s t u v := by
  have h := m.compare.weighted
  rw [bare_star_case m.first hs ht,bare_star_case m.second hu hv,same] at h
  rcases h.2 with ⟨a,b⟩|⟨a,_⟩
  · exact ⟨m,hs,ht,hu,hv,a,b⟩
  have k := congrArg Multiset.card a
  rw [Multiset.card_cons,Multiset.card_singleton] at k
  exact (hs (Multiset.card_eq_zero.mp (by omega))).elim

lemma BareMatch.orient_star (m : BareMatch s t u v) (hs : widths s≠0) (ht : widths t=0) :
    BareStar s t u v ∨ BareStar s t v u := by
  have n : nu s t=1 := by rw [nu,bare_star_case m.first hs ht,matching]
  have n' := m.compare.nu_eq.symm.trans n
  have h : (widths s).card+(widths t).card=(widths u).card+(widths v).card := by
    simpa only [zero_widths] using m.dark
  rw [ht,Multiset.card_zero,add_zero] at h
  by_cases hu : widths u=0
  · have hv : widths v≠0 := by
      intro hv
      rw [hu,hv,Multiset.card_zero,add_zero] at h
      exact hs (Multiset.card_eq_zero.mp h)
    have k : BareMatch s t v u := ⟨exchange_right m.compare,m.first,m.second.symm⟩
    exact .inr (k.star hs ht hv hu)
  have hv : widths v=0 := by
    by_contra hv
    have h2 := (nu_two u v).mpr ⟨m.second.1,m.second.2,hu,hv⟩
    omega
  exact .inl (m.star hs ht hu hv)

lemma BareStar.counts (m : BareStar s t u v) :
    (widths s).card = (widths u).card := by
  have k := congrArg Multiset.card m.spokes
  rw [Multiset.card_cons,Multiset.card_cons] at k
  omega

lemma BareStar.align_of_weight (m : BareStar s t u v) (h : degree t=degree v) :
    Aligned s t u v := by
  have k := m.spokes
  rw [h,Multiset.cons_inj_right] at k
  exact ⟨m.first,m.second,m.head,h,k,m.short.trans m.short'.symm⟩

lemma BareStar.align_of_row (m : BareStar s t u v) (h : zeroRows s=zeroRows u) :
    Aligned s t u v := by
  have k := m.spokes
  rw [widths,widths,h,←Multiset.singleton_add,←Multiset.singleton_add] at k
  exact m.align_of_weight (Multiset.singleton_inj.mp (add_right_cancel k))

lemma BareStar.opp (m : BareStar s t u v) : positive t ≠ 0 ∧ positive v ≠ 0 :=
  ⟨empty_width_lit m.compare.right m.short,empty_width_lit m.compare.right' m.short'⟩

lemma BareStar.passive_direct (m : BareStar s t u v) (hs : positive s=0) (hu : positive u=0) :
    (direct s).card=(direct u).card := solo_counts m.head m.counts (by rw [hs,hu])

lemma BareStar.weight_from_packets (m : BareStar s t u v) (hs : positive s=0)
    (hu : positive u=0) (h : packetLabels t=packetLabels v) : degree t=degree v := by
  have hm := congrArg Multiset.card m.compare.tips
  simp only [Multiset.card_add,terminal_exponent,labels_passive hs,labels_passive hu,
    m.passive_direct hs hu,State.width_empty m.short,State.width_empty m.short',h] at hm
  have hd : (widths s).sum=(widths u).sum := by
    change rowTotal (zeroRows s)=rowTotal (zeroRows u)
    omega
  have k := congrArg Multiset.sum m.spokes
  rw [Multiset.sum_cons,Multiset.sum_cons,hd] at k
  exact add_right_cancel k

theorem BareStar.rows (m : BareStar s t u v) (h : 2 ≤ countBright s t) : zeroRows s=zeroRows u := by
  by_cases hs : CleanSide s
  · have l : CleanPair s t := ⟨hs,clean_lit m.opp.1⟩
    have eq := (m.mass_pair h).clean_rows l (m.clean h l)
    simpa only [State.width_empty m.short,State.width_empty m.short',add_zero] using eq
  have hu : ¬CleanSide u := by
    intro k
    exact hs (m.symm.clean (h.trans_eq m.count) ⟨k,clean_lit m.opp.2⟩).1
  have ps := unclean_passive m.long hs
  have pu := unclean_passive m.long' hu
  have ht : 2 ≤ countBright t s := by rwa [countBright,add_comm]
  have c := m.flip.mass_pair ht
  have he := c.coupled m.opp.1 m.opp.2 ps pu
  obtain ⟨_,hp,_⟩ := active_extracted ps pu he
  have e := m.align_of_weight (m.weight_from_packets ps.empty pu.empty hp)
  exact (c.corrected m.opp.1 m.opp.2 ps pu (congrArg₂ (·+·) e.sizesB e.sizesA)).2.1

end D7.Zero
end

-- Original module D7.ZeroBareColumns
/-!
# Two polynomials for a star with a distinguished leaf

The inner indeterminate is Y and the outer one is Z. Removing the
factor (1-Y)/(Z-1) at each child leaves two linear polynomials in Z,
with the same nonzero leading coefficient. At Y=1 one distinguishes
the two products by evaluating at Z=1.
-/

noncomputable section
open Polynomial
namespace D7.Zero

def geometric (p : ℕ) : R := ∑ i ∈ Finset.range p, X^i

lemma geometric_identity (p : ℕ) : (1-X)*geometric p = 1-X^p := mul_neg_geom_sum _ _

lemma geometric_one (p : ℕ) : eval 1 (geometric p) = (p:ℚ) := by
  simp [geometric,eval_finsetSum,eval_pow]

lemma geometric_ne {p : ℕ} (hp : 0 < p) : geometric p ≠ 0 := by
  intro e
  have h := geometric_one p
  rw [e,eval_zero] at h
  exact (Nat.cast_ne_zero.mpr hp.ne') h.symm

def reducedColumn (w : R) (p : ℕ) : B := X*C (geometric p) - C (geometric p + w * X^p)

def reducedProduct (w : R) (M : Weights) : B := (M.map (reducedColumn w)).prod

def geometricProduct (M : Weights) : R := (M.map geometric).prod

lemma reduced_cons (w : R) (p : ℕ) (M : Weights) :
    reducedProduct w (p ::ₘ M) = reducedColumn w p * reducedProduct w M := by
  simp [reducedProduct]

lemma geometric_product_cons (p : ℕ) (M : Weights) :
    geometricProduct (p ::ₘ M) = geometric p * geometricProduct M := by
  simp [geometricProduct]

lemma geometric_product_ne {M : Weights} (h : Positive M) : geometricProduct M ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro k
  obtain ⟨p,hp,he⟩ := Multiset.mem_map.mp k
  exact geometric_ne (h p hp) he

lemma reduced_column_top (w : R) {p : ℕ} (hp : 0 < p) :
    (reducedColumn w p).natDegree = 1 ∧ (reducedColumn w p).leadingCoeff = geometric p := by
  have hn : (X*C (geometric p) : B).natDegree = 1 := by
    rw [natDegree_mul_C (geometric_ne hp),natDegree_X]
  have lt : (C (geometric p + w * X^p) : B).natDegree < (X*C (geometric p) : B).natDegree := by
    rw [natDegree_C,hn];omega
  rw [reducedColumn,natDegree_sub_eq_left_of_natDegree_lt lt,hn,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree lt),leadingCoeff_mul,
    leadingCoeff_X,leadingCoeff_C,one_mul]
  exact ⟨rfl,rfl⟩

lemma reduced_top (w : R) {M : Weights} (h : Positive M) :
    (reducedProduct w M).natDegree = M.card ∧
      (reducedProduct w M).leadingCoeff = geometricProduct M := by
  induction M using Multiset.induction_on with
  | empty => simp [reducedProduct,geometricProduct]
  | cons p M ih =>
    have hp := h p (Multiset.mem_cons_self ..)
    have ht : Positive M := fun i hi => h i (Multiset.mem_cons_of_mem hi)
    obtain ⟨a,b⟩ := reduced_column_top w hp
    obtain ⟨c,d⟩ := ih ht
    have he : reducedColumn w p ≠ 0 := by
      rw [←leadingCoeff_ne_zero,b];exact geometric_ne hp
    have hf : reducedProduct w M ≠ 0 := by
      rw [←leadingCoeff_ne_zero,d];exact geometric_product_ne ht
    rw [reduced_cons,geometric_product_cons,natDegree_mul he hf,leadingCoeff_mul,
      a,b,c,d,Multiset.card_cons,add_comm]
    exact ⟨rfl,rfl⟩

lemma reduced_ne (w : R) {M : Weights} (h : Positive M) : reducedProduct w M ≠ 0 := by
  rw [←leadingCoeff_ne_zero,(reduced_top w h).2]
  exact geometric_product_ne h

def unitY : B →+* R := mapRingHom (evalRingHom 1)

lemma unitY_C (a : R) : unitY (C a) = C (eval 1 a) := map_C _

lemma unitY_X : unitY X = X := map_X _

lemma unitY_coefficient (p : B) (j : ℕ) : (unitY p).coeff j = eval 1 (p.coeff j) :=
  coeff_map _ _

lemma unitY_column (w : R) (p : ℕ) :
    eval 1 (unitY (reducedColumn w p)) = -eval 1 w := by
  rw [reducedColumn,D7.HomRules.map_sub,D7.HomRules.map_mul,unitY_X,unitY_C,unitY_C,
    eval_sub,eval_mul,eval_X,eval_C,eval_C,eval_add,eval_mul,eval_X_pow,one_pow]
  ring

lemma unitY_product (w : R) (M : Weights) :
    eval 1 (unitY (reducedProduct w M)) = (-eval 1 w)^M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [reducedProduct]
  | cons p M ih =>
    rw [reduced_cons,D7.HomRules.map_mul,eval_mul,unitY_column,ih,Multiset.card_cons,pow_succ']

end D7.Zero
end

-- Original module D7.ZeroBareObstruction
/-!
# A degree obstruction to changing the combined direct terminal list

After clearing the zero-child factors the incidence identity reads
A D = B E. Here D is a polynomial in Z alone and E is the change
at the distinguished leaf. At Y = 1, A vanishes and B does not.
Taking leading coefficients in Z and cancelling one factor 1-Y
then proves that D vanishes whenever the centre weights differ.
-/

noncomputable section
open Polynomial
namespace D7.Zero

def centreColumn (d b : ℕ) (M : Weights) :=
  C ((X:R)^d * (1-X^b)) * reducedProduct 0 M

def differenceColumn (d b : ℕ) (M : Weights) :=
  C ((X:R)^d) * reducedProduct 0 M - C ((X:R)^b) * reducedProduct 1 M

variable {M : Weights} {d b : ℕ}

lemma centre_column_top (d b : ℕ) (h : Positive M) :
    (centreColumn d b M).leadingCoeff = X^d * (1-X^b) * geometricProduct M := by
  rw [centreColumn,leadingCoeff_mul,leadingCoeff_C,(reduced_top 0 h).2]

lemma difference_column_top (h : Positive M) (hne : d ≠ b) :
    (differenceColumn d b M).leadingCoeff = (X^d-X^b) * geometricProduct M := by
  have hx (j : ℕ) : (X:R)^j ≠ 0 := pow_ne_zero _ X_ne_zero
  have hd : (C ((X:R)^d)*reducedProduct 0 M).degree =
      (C ((X:R)^b)*reducedProduct 1 M).degree := by
    rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (hx _)) (reduced_ne 0 h)),
      degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (hx _)) (reduced_ne 1 h)),
      natDegree_C_mul (hx _),natDegree_C_mul (hx _),(reduced_top 0 h).1,(reduced_top 1 h).1]
  have hl : (C ((X:R)^d)*reducedProduct 0 M).leadingCoeff ≠
      (C ((X:R)^b)*reducedProduct 1 M).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
      (reduced_top 0 h).2,(reduced_top 1 h).2]
    exact fun e => hne (power_inj (mul_right_cancel₀ (geometric_product_ne h) e))
  rw [differenceColumn,leadingCoeff_sub_of_degree_eq hd hl,leadingCoeff_mul,leadingCoeff_mul,
    leadingCoeff_C,leadingCoeff_C,(reduced_top 0 h).2,(reduced_top 1 h).2,sub_mul]

lemma centre_column_one (d b : ℕ) (M : Weights) :
    unitY (centreColumn d b M) = 0 := by
  rw [centreColumn,D7.HomRules.map_mul,unitY_C,eval_mul,eval_sub,eval_X_pow,eval_X_pow,eval_one,
    one_pow,one_pow,sub_self,mul_zero,D7.HomRules.map_zero,zero_mul]

lemma difference_column_one (d b : ℕ) (h : M ≠ 0) :
    unitY (differenceColumn d b M) ≠ 0 := by
  intro e
  have k := congrArg (eval 1) e
  rw [differenceColumn,D7.HomRules.map_sub,D7.HomRules.map_mul,D7.HomRules.map_mul,unitY_C,unitY_C,
    eval_sub,eval_mul,eval_mul,eval_C,eval_C,unitY_product,unitY_product,eval_X_pow,eval_X_pow,
    eval_zero,eval_one,one_pow,one_pow,neg_zero,
    zero_pow (mt Multiset.card_eq_zero.mp h),one_mul,one_mul,zero_sub,neg_eq_zero] at k
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) k

lemma column_difference_identity (d b : ℕ) :
    (X:R)^d-X^b=(1-X)*(geometric b-geometric d) := by
  rw [mul_sub,geometric_identity,geometric_identity]
  ring

lemma reduced_top_test {δ E : R} (hb : 0 < b) (he : eval 1 E=0)
    (k : (X^d*(1-X^b))*δ = (X^d-X^b)*E) : eval 1 δ = 0 := by
  rw [←geometric_identity,column_difference_identity,mul_left_comm,mul_assoc,
    mul_assoc (1-X)] at k
  have hn : (1-X:R) ≠ 0 := by simpa [onPoly] using on_ne ℚ (by decide : 0 < 1)
  have eq := mul_left_cancel₀ hn k
  have r := congrArg (eval 1) eq
  simp only [eval_mul,eval_X_pow,one_pow,one_mul,geometric_one,he,mul_zero] at r
  exact (mul_eq_zero.mp r).resolve_left (Nat.cast_ne_zero.mpr hb.ne')

theorem reduced_no_change (h : Positive M) (hm : M≠0) (hb : 0<b) (hne : d≠b)
    {δ : R} {E : B}
    (e : centreColumn d b M * δ.map C = differenceColumn d b M * E) : δ=0 := by
  have he := congrArg unitY e
  rw [D7.HomRules.map_mul,D7.HomRules.map_mul,centre_column_one,zero_mul] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (difference_column_one _ _ hm)
  have he0 : eval 1 E.leadingCoeff = 0 := by
    rw [←coeff_natDegree,←unitY_coefficient,hz,coeff_zero]
  have hl := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_mul,centre_column_top _ _ h,
    difference_column_top h hne,mul_right_comm,mul_right_comm (_-_:R)] at hl
  have hc := reduced_top_test hb he0 (mul_right_cancel₀ (geometric_product_ne h) hl)
  rw [leadingCoeff_map,eval_C,leadingCoeff_eq_zero] at hc
  exact hc

end D7.Zero
end

-- Original module D7.ZeroBareLift
/-!
# Lifting the cleared columns into the field of the incidence identity

Here the roles of the two formal variables are exchanged: Z is the
outer indeterminate, so the polynomial degree used for the obstruction
is the degree in the original leaf-label variable.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def starEmbed : B →+* JointField := (embedY LabelField).comp (mapRingHom (embedY ℚ))

def starY := starEmbed (C X)
def starZ := starEmbed X
def starA := (starY-starZ)/(starZ-1)
def peelColumn := (1-starY)/(starZ-1)

lemma star_embed_inj : Function.Injective starEmbed :=
  (embedY_inj LabelField).comp (Polynomial.map_injective _ (embedY_inj ℚ))

lemma star_embed_ne {p : B} (h : p ≠ 0) : starEmbed p ≠ 0 := by
  rw [←D7.HomRules.map_zero starEmbed]
  exact star_embed_inj.ne h

lemma star_Y_nonzero : starY ≠ 0 := star_embed_ne (C_ne_zero.mpr X_ne_zero)

lemma star_Y_ne : starY ≠ 1 := by
  rw [starY,←D7.HomRules.map_one starEmbed]
  apply star_embed_inj.ne
  intro e
  have k := C_injective (e.trans (map_one (C : R →+* B)).symm)
  simpa using congrArg natDegree k

lemma star_Z_ne : starZ ≠ 1 := by
  rw [starZ,←D7.HomRules.map_one starEmbed]
  apply star_embed_inj.ne
  intro e
  simpa using congrArg natDegree e

lemma star_distinct : starY ≠ starZ := by
  apply star_embed_inj.ne
  intro e
  simpa using congrArg natDegree e

lemma star_a_ne : starA ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr star_distinct) (sub_ne_zero.mpr star_Z_ne)

lemma peel_column_ne : peelColumn ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr star_Y_ne.symm) (sub_ne_zero.mpr star_Z_ne)

lemma star_condition : starY+starA=starZ*(1+starA) := by
  have h := sub_ne_zero.mpr star_Z_ne
  unfold starA
  field_simp
  ring

lemma star_column_0 (p : ℕ) :
    onFactor starY p = peelColumn * starEmbed (reducedColumn 0 p) := by
  have k : (1-starY)*starEmbed (C (geometric p)) = 1-starY^p := by
    have e := congrArg (starEmbed.comp (C : R →+* B)) (geometric_identity p)
    simpa only [RingHom.comp_apply,D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_one,
      D7.HomRules.map_pow,starY] using e
  rw [onFactor,←k,reducedColumn,zero_mul,add_zero,D7.HomRules.map_sub,D7.HomRules.map_mul,
    ←starZ,peelColumn]
  have h := sub_ne_zero.mpr star_Z_ne
  field_simp

lemma star_column_1 (p : ℕ) :
    offFactor starY starA p = peelColumn * starEmbed (reducedColumn 1 p) := by
  have e : reducedColumn 1 p = reducedColumn 0 p - C ((X:R)^p) := by
    simp [reducedColumn,sub_add_eq_sub_sub]
  have k : 1+starA = -peelColumn := by
    have hn := sub_ne_zero.mpr star_Z_ne
    unfold starA peelColumn
    field_simp
    ring
  rw [e,D7.HomRules.map_sub,mul_sub,←star_column_0,D7.HomRules.map_pow,D7.HomRules.map_pow,←starY,
    onFactor,offFactor]
  linear_combination starY^p*k

lemma star_regular : RegularShares starY starA := by
  intro p hp
  rw [star_column_1,star_column_0]
  have hn (w : R) : reducedColumn w p ≠ 0 := by
    rw [←leadingCoeff_ne_zero,(reduced_column_top w hp).2]
    exact geometric_ne hp
  exact ⟨mul_ne_zero peel_column_ne (star_embed_ne (hn 1)),
    mul_ne_zero peel_column_ne (star_embed_ne (hn 0))⟩

lemma star_products (M : Weights) :
    offWeight starY starA M = peelColumn^M.card * starEmbed (reducedProduct 1 M) ∧
      (M.map (onFactor starY)).prod = peelColumn^M.card * starEmbed (reducedProduct 0 M) := by
  induction M using Multiset.induction_on with
  | empty => simp [offWeight,reducedProduct]
  | cons p M ih =>
    rw [offWeight,Multiset.map_cons,Multiset.prod_cons,←offWeight,ih.1,
      Multiset.map_cons,Multiset.prod_cons,ih.2,star_column_1,star_column_0,reduced_cons,
      reduced_cons,D7.HomRules.map_mul,D7.HomRules.map_mul,Multiset.card_cons,pow_succ']
    constructor <;> ring

end D7.Zero
end

-- Original module D7.ZeroBareEquation
/-!
# The star comparison with the actual terminal lists

At fixed zero rows only the two centre terms can change in the first
variation. Their sum is the change of the direct terminal list because
the positive child types are known in aggregate. This gives the cleared
two-variable equation with no prescribed assignment of the positive roots.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma observed_centres {K : Type} [Field K] (y z a : K) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a=z*(1+a)) (reg : RegularShares y a) :
    centreW y a s t * (centreSum y z s - centreSum y z u) +
      centreW y a t s * (centreSum y z t - centreSum y z v) = 0 := by
  have k := first_variation y z a m e hy hy' h reg
  obtain ⟨x,l,r⟩ := weights_align y a e
  have hu : childW y a s t = childW y a u v := by
    funext p
    rw [childW,childW,x,l]
  have hv : childW y a t s = childW y a v u := by
    funext p
    rw [childW,childW,totalW_swap y a t s,x,totalW_swap y a u v,r]
  unfold incidenceSum rowWeight at k
  rw [le,ri,hu,hv,l,r] at k
  rw [l,r]
  linear_combination k

def neighbourColumn (l : Multiset Kind) : B :=
  (l.map fun k => C ((X:R)^k.1) * X^k.2).sum

def labelColumn (c : Row) := RowRec.form RowRec.curve c

lemma neighbour_embedding (s : Trunk.Side) :
    centreSum starY starZ s = starEmbed (neighbourColumn (neighbours s)) := by
  rw [centre_value]
  simp [typeValue,starY,starZ,neighbourColumn,map_multiset_sum]

lemma neighbour_column_add (l k : Multiset Kind) :
    neighbourColumn (l+k) = neighbourColumn l + neighbourColumn k := by simp [neighbourColumn]

lemma column_terminals (c : Row) :
    neighbourColumn (c.map tipType) = (labelColumn c).map C := by
  induction c using Multiset.induction_on with
  | empty => simp [neighbourColumn,labelColumn,RowRec.form]
  | cons i c ih =>
    rw [Multiset.map_cons,neighbourColumn,Multiset.map_cons,Multiset.sum_cons,←neighbourColumn,ih]
    simp [labelColumn,RowRec.form,tipType,RowRec.curve]

lemma terminal_change (m : Trunk.Match s t u v) (e : Aligned s t u v) :
    (neighbourColumn (neighbours s)-neighbourColumn (neighbours u)) +
    (neighbourColumn (neighbours t)-neighbourColumn (neighbours v)) =
    (labelColumn (direct s+direct t)-labelColumn (direct u+direct v)).map C := by
  have h := m.positive_types (aligned_centres e)
  rw [Multiset.map_add,Multiset.map_add] at h
  rw [neighbours_parts,neighbours_parts,neighbours_parts,neighbours_parts,
    sub_add_sub_comm,←neighbour_column_add,←neighbour_column_add, add_add_add_comm,add_add_add_comm (b:=(positive u).map childType),
    h,neighbour_column_add,neighbour_column_add (l:=(direct u).map tipType+_), add_sub_add_right_eq_sub,←Multiset.map_add,←Multiset.map_add,column_terminals,
    column_terminals,Polynomial.map_sub]

lemma main_column (ht : widths t=0) :
    centreW starY starA s t =
      (starA * peelColumn^(widths s).card) *
        starEmbed (centreColumn (degree s) (degree t) (widths s)) := by
  rw [centreW,chosen,plain,chosen,ht,onWeight,onWeight,(star_products (widths s)).2]
  simp only [offWeight,Multiset.map_zero,Multiset.prod_zero,mul_one,centreColumn,
    D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_one,D7.HomRules.map_pow,starY]
  ring

lemma second_column (ht : widths t=0) :
    centreW starY starA s t - centreW starY starA t s =
      (starA * peelColumn^(widths s).card) *
        starEmbed (differenceColumn (degree s) (degree t) (widths s)) := by
  rw [centre_difference,chosen,plain,chosen,plain,ht,onWeight,onWeight,(star_products (widths s)).2,(star_products (widths s)).1]
  simp only [offWeight,Multiset.map_zero,Multiset.prod_zero,mul_one,differenceColumn,
    D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_pow,starY]
  ring

theorem star_observed (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v) (ht : widths t=0) :
    centreColumn (degree s) (degree t) (widths s) *
      (labelColumn (direct s+direct t)-labelColumn (direct u+direct v)).map C =
    differenceColumn (degree s) (degree t) (widths s) *
      (neighbourColumn (neighbours t)-neighbourColumn (neighbours v)) := by
  have h := observed_centres starY starZ starA m e le ri star_Y_nonzero star_Y_ne
    star_condition star_regular
  apply star_embed_inj
  apply mul_left_cancel₀ (mul_ne_zero star_a_ne (pow_ne_zero (widths s).card peel_column_ne))
  rw [←terminal_change m e,D7.HomRules.map_mul,D7.HomRules.map_mul,←mul_assoc,←mul_assoc,
    ←main_column ht,←second_column ht,D7.HomRules.map_add,D7.HomRules.map_sub,D7.HomRules.map_sub,
    ←neighbour_embedding,←neighbour_embedding,←neighbour_embedding,←neighbour_embedding]
  linear_combination h

end D7.Zero
end

-- Original module D7.ZeroBareInputs
/-!
# Direct labels and split neighbour types on a single zero star

Unequal centre weights use the polynomial obstruction. Equal weights
require no assignment for the edge calculation; removing the terminal
labels below all children leaves the combined direct terminal list.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma record_tips (l : Deck.Bag) : (Deck.edges l).map Prod.snd = (l.map Prod.snd).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [Deck.edges]
  | cons a l ih =>
    rw [←Multiset.singleton_add,Deck.edges_add,Multiset.map_add,ih,
      Multiset.map_add,Multiset.sum_add]
    simp [Deck.edges,Multiset.map_map]

lemma direct_from_edges (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : EdgePlacement s t u v) (rows : zeroRows s+zeroRows t=zeroRows u+zeroRows v) :
    direct s + direct t = direct u + direct v := by
  have p := positive_edges m h e.left e.right
  rw [Deck.edges_add,Deck.edges_add,bright_edges,bright_edges,bright_edges,bright_edges] at p
  have q := congrArg (Multiset.map Prod.snd) p
  simp only [Multiset.map_add,record_tips] at q
  have z := congrArg Multiset.sum rows
  rw [Multiset.sum_add,Multiset.sum_add] at z
  have k := m.tips
  simp only [terminals,State.tip_split] at k
  rw [add_add_add_comm,add_add_add_comm (a:=(zeroRows s).sum), add_add_add_comm (a:=direct u),add_add_add_comm (a:=(zeroRows u).sum),z,q] at k
  exact add_right_cancel k

lemma same_heads_place (e : Aligned s t u v) (h : degree s=degree t) :
    EdgePlacement s t u v :=
  ⟨e.centres.1,e.centres.2,.inl (Prod.ext h (e.left.1.trans e.left.2.symm))⟩

lemma direct_by_weights (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hs : widths s ≠ 0) (ht : widths t=0) :
    direct s + direct t=direct u + direct v := by
  by_cases hd : degree s=degree t
  · exact direct_from_edges m e (same_heads_place e hd) (congrArg₂ (·+·) le ri)
  have eq := star_observed m e le ri ht
  have h := reduced_no_change (widths_positive s) hs (centre_positive m.right) hd eq
  exact RowRec.curve_injective (sub_eq_zero.mp h)

lemma bare_star_neighbours (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hs : widths s ≠ 0) (ht : widths t=0) : SideData s u ∧ SideData t v := by
  have h : MixedTotals s t u v := ⟨congrArg₂ (·+·) le ri,direct_by_weights m e le ri hs ht⟩
  have hd : DistinctSides s t := .inr (fun he => hs (he.trans ht))
  exact split_asymmetric m e hd h.combined (h.neighbours_eq m e)

lemma BareStar.oriented (m : BareStar s t u v) (h : 2 ≤ countBright s t) :
    Oriented s t u v := by
  have le := m.rows h
  have ri : zeroRows t=zeroRows v := (State.width_empty m.short).trans (State.width_empty m.short').symm
  have e := m.align_of_row le
  obtain ⟨a,b⟩ := bare_star_neighbours m.compare e le ri m.long m.short
  exact ⟨e,congrArg₂ (·+·) le ri,a,b⟩

end D7.Zero
end
