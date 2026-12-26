import Conjectures.TriangleLogSaving.Ol02.Directions

/- Any two coordinates can be avoided by some nonzero direction.
   Apply this twice to find two directions of weight at most two.
   Minimizing the sum of the first endpoints lets us use the last
   endpoints as pivots. A direction avoiding both has at most three
   coordinates. -/
namespace Trip
open Finset Slice OE Paired

open scoped symmDiff
structure Kernel (U : ℕ → ℕ) (h : ℕ) : Prop where
  profile : Profile U
  lim : (trail U).card ≤ 5
  single : PairFree U
  pos : 0 < h
  zero : ZeroAt U h

def Dir (h t : ℕ) := 0 < t ∧ t < 16 ∧ t < t ^^^ h

variable {U : ℕ → ℕ} {h t u v w : ℕ} {A B : Finset ℕ}

lemma equal_sets (p : Kernel U h) (ht : t < 16) (hu : u < 16)
    (e : yt U t = yt U u) : t = u ∨ t ^^^ u = h := by
  by_cases b : t = u
  · exact Or.inl b
  have hp : 0 < t ^^^ u := Nat.pos_of_ne_zero (by rwa [Ne,Nat.xor_eq_zero_iff])
  have f : ZeroAt U (t ^^^ u) :=
    ⟨Nat.xor_lt_two_pow (n:=4) ht hu,by rw [sym p.profile ht hu,symmDiff_eq_empty];exact e⟩
  exact Or.inr (p.single _ _ f p.zero hp p.pos)

lemma orientation (e : t ^^^ u = h) (ht : t < t ^^^ h ↔ u < u ^^^ h) : t = u := by
  rw [← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_comm u (t ^^^ u),
    Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at ht
  omega

lemma dir_ne (p : Kernel U h) (ht : Dir h t) : yt U t ≠ ∅ := by
  intro he
  have e := p.single t h ⟨ht.2.1,he⟩ p.zero ht.1 p.pos
  have f := ht.2.2
  rw [e,Nat.xor_self] at f
  omega

lemma dir_eq (p : Kernel U h) (ht : Dir h t) (hu : Dir h u)
    (e : yt U t = yt U u) : t = u := by
  rcases equal_sets p ht.2.1 hu.2.1 e with he|he
  · exact he
  exact orientation he (iff_of_true ht.2.2 hu.2.2)

lemma make_dir (p : Kernel U h) (ht : t < 16) (he : yt U t ≠ ∅) :
    ∃ u, Dir h u ∧ yt U u = yt U t := by
  have pos {i} (f : yt U i ≠ ∅) : 0 < i :=
    Nat.pos_of_ne_zero (by intro a;subst i;exact f (origin p.profile).2)
  have hs := slide p.profile ht p.zero
  by_cases e : t < t ^^^ h
  · exact ⟨t,⟨pos he,ht,e⟩,rfl⟩
  have n : t ≠ t ^^^ h := by
    intro b
    have f := congrArg (t ^^^ ·) b
    rw [Nat.xor_self,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at f
    exact p.pos.ne f
  exact ⟨t ^^^ h,⟨pos (i:=t ^^^ h) (by rw [hs];exact he),Nat.xor_lt_two_pow (n:=4) ht p.zero.1,
    by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero];exact lt_of_le_of_ne (le_of_not_gt e) n.symm⟩,hs⟩

lemma avoid (p : Kernel U h) (ha : A.card ≤ 2) :
    ∃ t, Dir h t ∧ ∀ x ∈ A, x ∉ yt U t := by
  let f (i : ℕ) := (yt U i ∩ A,decide (i < i ^^^ h))
  have c : (A.powerset ×ˢ (univ : Finset Bool)).card < (range 16).card := by
    rw [card_product,card_powerset,card_univ,Fintype.card_bool,card_range]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) ha)) (by decide)
  obtain ⟨i,hi,j,hj,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to c (f:=f)
    (fun i _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_univ _⟩)
  have hc : yt U i ∩ A = yt U j ∩ A := congrArg Prod.fst e
  have hd : i < i ^^^ h ↔ j < j ^^^ h := by
    have a : decide (i < i ^^^ h) = decide (j < j ^^^ h) := congrArg Prod.snd e
    simpa using congrArg (· = true) a
  have he : yt U i ≠ yt U j := by
    intro eq
    exact ne (orientation ((equal_sets p (mem_range.mp hi) (mem_range.mp hj) eq).resolve_left ne) hd)
  have hit := mem_range.mp hi
  have hjt := mem_range.mp hj
  have hu : yt U (i ^^^ j) ≠ ∅ := by
    rw [sym p.profile hit hjt,Ne,symmDiff_eq_empty];exact he
  obtain ⟨t,ht,eq⟩ := make_dir p (Nat.xor_lt_two_pow (n:=4) hit hjt) hu
  refine ⟨t,ht,?_⟩
  intro x hx
  have eqv : x ∈ yt U i ↔ x ∈ yt U j := by
    simpa [hx] using congrArg (fun s => x ∈ s) hc
  rw [eq,sym p.profile hit hjt,mem_symmDiff]
  intro b
  rcases b with v | v
  · exact v.2 (eqv.mp v.1)
  exact v.2 (eqv.mpr v.1)

end Trip

namespace Trip
open Finset Slice OE Paired

open scoped symmDiff
variable {U : ℕ → ℕ} {h t u v w : ℕ}

lemma sum_sizes (A B : Finset ℕ) :
    A.card + B.card + (A ∆ B).card = 2*(A ∪ B).card := by
  have e := card_union_add_card_inter A B
  have f : (A ∆ B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact card_sdiff_add_card_eq_card inf_le_sup
  omega

lemma bound_minus (p : Kernel U h) (ht : t < 16) (hu : u < 16)
    (hw : w ∈ trail U) (hx : w ∉ yt U t) (hy : w ∉ yt U u) :
    (yt U t).card + (yt U u).card + (yt U (t ^^^ u)).card ≤ 8 := by
  have e : yt U t ∪ yt U u ⊆ (trail U).erase w := by
    intro x h
    apply mem_erase.mpr
    refine ⟨fun he => ?_,union_subset (subset_trail ht) (subset_trail hu) h⟩
    subst x
    exact (mem_union.mp h).elim hx hy
  have r := card_le_card e
  rw [card_erase_of_mem hw] at r
  rw [sym p.profile ht hu,sum_sizes]
  have := p.lim
  omega

lemma away (p : Kernel U h) (hw : w ∈ trail U) :
    ∃ t, Dir h t ∧ (yt U t).card ≤ 2 ∧ w ∉ yt U t := by
  obtain ⟨i,hi,hm⟩ := avoid p (show ({w} : Finset ℕ).card ≤ 2 by simp)
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (dir_ne p hi)
  obtain ⟨j,hj,hn⟩ := avoid p (show ({w,z} : Finset ℕ).card ≤ 2 by
    exact (card_insert_le w {z}).trans (by simp))
  have h1 := hm w (mem_singleton_self _)
  have h2 := hn w (mem_insert_self ..)
  have h3 := hn z (mem_insert_of_mem (mem_singleton_self _))
  by_cases i2 : (yt U i).card ≤ 2
  · exact ⟨i,hi,i2,h1⟩
  by_cases j2 : (yt U j).card ≤ 2
  · exact ⟨j,hj,j2,h2⟩
  have n : yt U i ≠ yt U j := by intro eq;rw [eq] at hz;exact h3 hz
  have e := sym p.profile hi.2.1 hj.2.1
  have he : yt U (i ^^^ j) ≠ ∅ := by rw [e,Ne,symmDiff_eq_empty];exact n
  obtain ⟨t,ht,h⟩ := make_dir p (Nat.xor_lt_two_pow (n:=4) hi.2.1 hj.2.1) he
  refine ⟨t,ht,?_,?_⟩
  · have r := bound_minus p hi.2.1 hj.2.1 hw h1 h2
    rw [h];omega
  rw [h,e,mem_symmDiff]
  exact fun b => b.elim (fun f => h1 f.1) (fun f => h2 f.1)

lemma two_short (p : Kernel U h) (hl : 3 ≤ (trail U).card) :
    ∃ t u, Dir h t ∧ Dir h u ∧ t ≠ u ∧ (yt U t).card ≤ 2 ∧ (yt U u).card ≤ 2 := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (trail U).card by omega)
  obtain ⟨t,ht,ct,_⟩ := away p hv
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr (dir_ne p ht)
  obtain ⟨u,hu,cu,he⟩ := away p (subset_trail ht.2.1 hw)
  exact ⟨t,u,ht,hu,by intro e;subst u;exact he hw,ct,cu⟩

end Trip

namespace Trip
open Finset Slice OE Paired

def includes (s : Seed) :=
  (List.range 16).all fun t => t == 0 || decide (t ^^^ s.1 ≤ t) ||
    (s.2.2.map Prod.fst).contains t
def coversAll (ps : List Pack) :=
  (List.range' 1 15).all fun h => (List.range' 1 15).all fun q =>
    wgt q != wgt h || ps.any fun p => p.1.1 == h && p.1.2.1 == q

def Ready (ps : List Pack) :=
  coversAll ps = true ∧ ps.all (fun p => includes p.1) = true ∧
  verifiedBatch (ps.map Prod.fst) = true ∧ ps.all combined = true ∧
  allMiddle (others ps) ∧ allSingle (others ps)

structure Scene (U : ℕ → ℕ) (s : Seed) (l : List Tandem) : Prop where
  k : Kernel U s.1
  hl : Label U s.1 s.2.1
  hq : 0 < s.2.1
  all : includes s = true
  first : verifiedSeed (panel twoGrid 1333) s = true
  graph : combined (s,l) = true
  extra : ∃ e, allMiddle e ∧ allSingle e ∧ ∀ r b, (r,b) ∈ l → (s.1,s.2.1,r,b) ∈ e

def laneDir (s : Seed) (i : ℕ) := left (code s i)
def Point (U : ℕ → ℕ) (s : Seed) (i : ℕ) :=
  Exact U s i ∧ Dir s.1 (laneDir s i)

variable {U : ℕ → ℕ} {s : Seed} {l : List Tandem} {h q i j k t : ℕ} {ps : List Pack}

lemma setup (p : Kernel U h) (r : Ready ps) : ∃ s l, Scene U s l := by
  obtain ⟨q,hq⟩ := single p.profile p.zero
  have hp : 0 < q := by
    by_contra! he
    have eq := hq.2.2
    rw [show q = 0 by omega,show lab 0 = 0 by decide +kernel,← p.profile.zero] at eq
    exact p.pos.ne' (p.profile.inj _ hq.1 _ (by decide) eq)
  have hh : h ∈ List.range' 1 15 := List.mem_range'_1.mpr ⟨p.pos,hq.1⟩
  have hq' : q ∈ List.range' 1 15 := List.mem_range'_1.mpr ⟨hp,hq.2.1⟩
  have b := List.all_eq_true.mp (List.all_eq_true.mp r.1 h hh) q hq'
  simp only [weights p.profile hq,bne_self_eq_false,Bool.false_or,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at b
  obtain ⟨⟨s,l⟩,e,rfl,rfl⟩ := b
  refine ⟨s,l,p,hq,hp,List.all_eq_true.mp r.2.1 _ e,?_,List.all_eq_true.mp r.2.2.2.1 _ e,
    others ps,r.2.2.2.2.1,r.2.2.2.2.2,?_⟩
  · exact List.all_eq_true.mp r.2.2.1 s (List.mem_map.mpr ⟨_,e,rfl⟩)
  intro a b hb
  exact List.mem_flatMap.mpr ⟨_,e,List.mem_map.mpr ⟨_,hb,rfl⟩⟩

lemma addr (c : Scene U s l) (hi : Point U s i) :
    laneDir s i = (pieceAt (nodes s) i).1 :=
  (ticket_ok (ticket_part c.graph) hi.1.1.1).1

lemma point_for (c : Scene U s l) (ht : Dir s.1 t) (hb : (yt U t).card ≤ 2) :
    ∃ i, Point U s i ∧ laneDir s i = t := by
  have h := List.all_eq_true.mp c.all t (List.mem_range.mpr ht.2.1)
  simp only [beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  obtain ⟨⟨t',a⟩,ha,he⟩ := List.mem_map.mp (h.resolve_left
    (not_or.mpr ⟨ht.1.ne',not_le.mpr ht.2.2⟩))
  change t' = t at he
  subst t'
  have f : 1 ≤ (yt U t).card := card_pos.mpr (nonempty_iff_ne_empty.mpr (dir_ne c.k ht))
  obtain ⟨i,hi,he⟩ := nodeAt c.k.profile c.first c.hl ha ht.2.1 f hb
  have d : laneDir s i = t := ((ticket_ok (ticket_part c.graph) hi.1.1).1).trans he
  exact ⟨i,⟨hi,by rw [d];exact ht⟩,d⟩

lemma located_point (c : Scene U s l) (hi : Point U s i) : Located U (code s i) :=
  locate (ticket_part c.graph) hi.1

lemma graph_edge (c : Scene U s l) (hi : Point U s i) (hj : Point U s j)
    (lt : laneDir s i < laneDir s j) :
    seen (table s) (((nodes s).length+1)*i+j) := by
  have m := m_part c.graph
  rw [addr c hi,addr c hj] at lt
  exact arc c.k.profile c.hl (by unfold Tight.W;omega) hi.1.1 hj.1.1 lt

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {s : Seed} {l : List Tandem} {i j k : ℕ}

def apart (h x : ℕ) := x ≠ 0 ∧ x ≠ h

lemma triangle_inside (c : Scene U s l) (hi : Point U s i)
    (hj : Point U s j) (hk : Point U s k)
    (x : laneDir s i < laneDir s j) (y : laneDir s j < laneDir s k)
    (hn : apart s.1 (laneDir s i ^^^ laneDir s j ^^^ laneDir s k)) : named U := by
  let m := (nodes s).length+1
  have f := graph_edge c hi hk (x.trans y)
  have g := graph_edge c hj hk y
  have b := (unpack_check c.graph hi.1.1.1 hj.1.1.1 (graph_edge c hi hj x)).1
  have hj' := hj.1.1.1
  have hk' := hk.1.1.1
  change tri s (table s) m (m*i+j) = true at b
  have hx : (m*i+j)/m = i := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by unfold m;omega),
      Nat.div_eq_of_lt (by unfold m;omega),zero_add]
  have hy : (m*i+j) % m = j := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold m;omega)]
  rw [tri,hx,hy] at b
  have h := seen_and.mpr ⟨row_seen (Nat.lt_succ_of_lt hk') f,row_seen (Nat.lt_succ_of_lt hk') g⟩
  have ht := m_part c.graph
  have w := walk_good ((Bool.or_eq_true_iff.mp b).resolve_left (nonzero_seen h))
    (show k < 2^10 by omega) h
  rw [zero_add] at w
  have hp := (Bool.or_eq_true_iff.mp w).resolve_right
    (by rw [decide_eq_true_eq];exact not_lt.mpr (cap_three c.k.lim hi.1 hj.1 hk.1))
  rw [addr c hi,addr c hj,addr c hk] at hn
  exact permitted c.k.profile c.hl hi.1.1.2 hj.1.1.2 hk.1.1.2 hn.1 hn.2 hp

lemma triangle_any (c : Scene U s l) (hi : Point U s i)
    (hj : Point U s j) (hk : Point U s k)
    (x : laneDir s i < laneDir s j) (y : laneDir s i ≠ laneDir s k) (z : laneDir s j ≠ laneDir s k)
    (hn : apart s.1 (laneDir s i ^^^ laneDir s j ^^^ laneDir s k)) : named U := by
  by_cases e : laneDir s j < laneDir s k
  · exact triangle_inside c hi hj hk x e hn
  have w := lt_of_le_of_ne (le_of_not_gt e) z.symm
  rcases lt_or_gt_of_ne y with a | a
  · apply triangle_inside c hi hk hj a w
    rw [Nat.xor_assoc,Nat.xor_comm (laneDir s k),← Nat.xor_assoc];exact hn
  apply triangle_inside c hk hi hj a x
  rw [Nat.xor_assoc,Nat.xor_comm];exact hn

end Trip

namespace Trip
open Finset Slice OE Paired

open scoped symmDiff
variable {U : ℕ → ℕ} {s : Seed} {l : List Tandem} {i j k r b x : ℕ}

def totalCost (s : Seed) (i j : ℕ) := start (code s i) + start (code s j)
def Best (U : ℕ → ℕ) (s : Seed) (i j : ℕ) := ∀ i' j', Point U s i' → Point U s j' →
  laneDir s i' ≠ laneDir s j' → totalCost s i j ≤ totalCost s i' j'

lemma best_swap (e : Best U s i j) : Best U s j i := by
  intro a b ha hb hn
  rw [totalCost,Nat.add_comm]
  exact e _ _ ha hb hn

lemma cheapest (c : Scene U s l) (low : 3 ≤ (trail U).card) :
    ∃ i j, Point U s i ∧ Point U s j ∧ laneDir s i < laneDir s j ∧ Best U s i j := by
  classical
  obtain ⟨t,u,ht,hu,ne,ct,cu⟩ := two_short c.k low
  obtain ⟨a,ha,h1⟩ := point_for c ht ct
  obtain ⟨b,hb,h2⟩ := point_for c hu cu
  let q (n : ℕ) := ∃ i j, Point U s i ∧ Point U s j ∧ laneDir s i ≠ laneDir s j ∧
    totalCost s i j = n
  have hyp : ∃ n, q n := ⟨_,a,b,ha,hb,by rw [h1,h2];exact ne,rfl⟩
  obtain ⟨i,j,hi,hj,hne,he⟩ := Nat.find_spec hyp
  have m : Best U s i j := by
    intro f g hf hg n
    rw [he]
    exact Nat.find_min' hyp ⟨_,_,hf,hg,n,rfl⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,hi,hj,h,m⟩
  exact ⟨j,i,hj,hi,h,best_swap m⟩

lemma mem_area : x ∈ area r ↔ (x = start r ∨ x = endAt r) ∧ 2 ≤ x := by
  simp only [area,shown,mem_filter,mem_insert,mem_singleton];omega

lemma end_in (hr : Located U r) : endAt r ∈ area r :=
  mem_area.mpr ⟨Or.inr rfl,hr.lo.trans_lt hr.mid⟩

lemma contained (hr : Located U r) (hb : Located U b) (hh : start r ≤ start b)
    (hv : validEnds r b ≠ true) (hne : area r ≠ area b) :
    start r < start b ∧ endAt r ∈ area b ∧
    ∃ y, area r ∆ area b ⊆ {start r,y} := by
  have l := hr.lo
  have i := hr.mid
  have j := hb.mid
  have fb : endAt r = endAt b ∨ endAt r = start b := by
    by_contra h
    apply hv
    simp only [validEnds,Bool.and_eq_true,bne_iff_ne]
    omega
  have hs : start r < start b := by
    by_contra! g
    apply hne
    have u : start r = start b := by omega
    have e : endAt r = endAt b := by omega
    rw [area,area,u,e]
  refine ⟨hs,mem_area.mpr ⟨by omega,by omega⟩,?_⟩
  by_cases e : endAt r = endAt b
  · refine ⟨start b,?_⟩
    intro v
    simp only [mem_symmDiff,mem_area,mem_insert,mem_singleton];omega
  refine ⟨endAt b,?_⟩
  intro v
  simp only [mem_symmDiff,mem_area,mem_insert,mem_singleton];omega

end Trip

namespace Trip
open Finset Slice OE Paired

open scoped symmDiff
variable {U : ℕ → ℕ} {s : Seed} {l : List Tandem} {i j k r b x : ℕ}

lemma smaller (hr : Located U r) (hc : area r ⊆ {b,x}) (hb : 1 ≤ b) :
    start r ≤ b := by
  by_contra! m
  have t := hc (end_in hr)
  have u := hc (mem_area.mpr (show (start r = start r ∨ start r = endAt r) ∧ 2 ≤ start r
    from ⟨Or.inl rfl,by omega⟩))
  have e := hr.mid
  simp only [mem_insert,mem_singleton] at t u
  omega

lemma best_direct (c : Scene U s l) (hi : Point U s i) (hj : Point U s j)
    (ne : laneDir s i ≠ laneDir s j) (m : Best U s i j)
    (hh : start (code s i) ≤ start (code s j)) : validEnds (code s i) (code s j) = true := by
  let r := code s i
  let b := code s j
  have hr : Located U r := located_point c hi
  have hb : Located U b := located_point c hj
  have hn : area r ≠ area b := by
    intro e
    exact ne (dir_eq c.k hi.2 hj.2 (hr.supp.trans (e.trans hb.supp.symm)))
  by_contra bad
  obtain ⟨hl,hy,x,hx⟩ := contained hr hb hh bad hn
  have eq : yt U (left r ^^^ left b) = area r ∆ area b := by
    rw [sym c.k.profile hr.small hb.small,hr.supp,hb.supp]
  have hh' : yt U (left r ^^^ left b) ≠ ∅ := by rw [eq,Ne,symmDiff_eq_empty];exact hn
  obtain ⟨u,hu,e⟩ := make_dir c.k (Nat.xor_lt_two_pow (n:=4) hr.small hb.small) hh'
  have e' := e.trans eq
  have hle : yt U u ⊆ {start r,x} := by rw [e'];exact hx
  obtain ⟨k,hk,he⟩ := point_for c hu ((card_le_card hle).trans
    ((card_insert_le _ _).trans (by simp)))
  have hn' : laneDir s i ≠ laneDir s k := by
    rw [he];intro f
    have hf : endAt r ∈ yt U (laneDir s i) := hr.supp.symm ▸ end_in hr
    rw [f,e',mem_symmDiff] at hf
    exact hf.elim (fun a => a.2 hy) (fun a => a.2 (end_in hr))
  have hc := located_point c hk
  have e'' : yt U u = area (code s k) := by rw [← he];exact hc.supp
  rw [e''] at hle
  have h1 := smaller hc hle hr.lo
  have h2 := Nat.le_of_add_le_add_left (m i k hi hk hn')
  exact (not_lt.mpr h2) (h1.trans_lt hl)

lemma best_ends (c : Scene U s l) (hi : Point U s i) (hj : Point U s j)
    (ne : laneDir s i ≠ laneDir s j) (m : Best U s i j) :
    validEnds (code s i) (code s j) = true := by
  rcases le_total (start (code s i)) (start (code s j)) with a|a
  · exact best_direct c hi hj ne m a
  have f := best_direct c hj hi ne.symm (best_swap m) a
  simp only [validEnds,Bool.and_eq_true,bne_iff_ne] at f ⊢
  exact ⟨⟨f.1.1.symm,f.2.symm⟩,f.1.2.symm⟩

end Trip

namespace Trip
open Finset Slice OE Paired

open scoped symmDiff
variable {U : ℕ → ℕ} {h r b x g i j t u : ℕ}

structure Outer (U : ℕ → ℕ) (h r b g : ℕ) : Prop where
  valid : validEnds r b = true
  dir : Dir h g
  first : endAt r ∉ yt U g
  second : endAt b ∉ yt U g

lemma outer_swap (o : Outer U h r b g) : Outer U h b r g := by
  refine ⟨?_,o.dir,o.second,o.first⟩
  have e := o.valid
  simp only [validEnds,Bool.and_eq_true,bne_iff_ne] at e ⊢
  exact ⟨⟨e.1.1.symm,e.2.symm⟩,e.1.2.symm⟩

lemma pick_outer (p : Kernel U h) (e : validEnds r b = true) : ∃ g, Outer U h r b g := by
  obtain ⟨g,hg,f⟩ := avoid p (show ({endAt r,endAt b} : Finset ℕ).card ≤ 2 by
    exact (card_insert_le _ _).trans (by simp))
  exact ⟨g,e,hg,f _ (mem_insert_self ..),f _ (mem_insert_of_mem (mem_singleton_self _))⟩

lemma endpoint_mem (hr : Located U r) : endAt r ∈ yt U (left r) := by
  rw [hr.supp];exact end_in hr

lemma endpoint_trail (hr : Located U r) : endAt r ∈ trail U :=
  subset_trail hr.small (endpoint_mem hr)

lemma first_diff (o : Outer U h r b g) (hr : Located U r) : left r ≠ g := by
  intro f
  have e := endpoint_mem hr
  rw [f] at e
  exact o.first e

lemma valid_info (o : Outer U h r b g) :
    (endAt r ≠ endAt b ∧ start r ≠ endAt b) ∧ endAt r ≠ start b := by
  simpa only [validEnds,Bool.and_eq_true,bne_iff_ne] using o.valid

lemma outer_diff (p : Kernel U h) (o : Outer U h r b g) (hr : Located U r) (hb : Located U b) :
    g ≠ left r ^^^ left b ∧ g ≠ left r ^^^ left b ^^^ h := by
  have n : endAt r ∉ area b := by
    have e := valid_info o
    rw [mem_area];exact fun a => a.1.elim e.2 e.1.1
  have hm : endAt r ∈ yt U (left r ^^^ left b) := by
    rw [sym p.profile hr.small hb.small,hb.supp,mem_symmDiff]
    exact Or.inl ⟨endpoint_mem hr,n⟩
  exact ⟨fun e => o.first (by rw [e];exact hm),fun e => o.first (by
    rw [e,slide p.profile (Nat.xor_lt_two_pow (n:=4) hr.small hb.small) p.zero];exact hm)⟩

lemma probed (p : Kernel U h) (o : Outer U h r b g) (hr : Located U r) (hb : Located U b) :
    g ∈ probes h (left r) (left b) := by
  have e := outer_diff p o hr hb
  simp only [probes,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  exact ⟨o.dir.2.1,⟨⟨⟨⟨o.dir.2.2,o.dir.1.ne'⟩,(first_diff o hr).symm⟩,
    (first_diff (outer_swap o) hb).symm⟩,e.1⟩,e.2⟩

lemma outer_apart (p : Kernel U h) (o : Outer U h r b g) (hr : Located U r) (hb : Located U b) :
    apart h (left r ^^^ left b ^^^ g) := by
  have ne := outer_diff p o hr hb
  refine ⟨by rw [Ne,Nat.xor_eq_zero_iff];exact ne.1.symm,?_⟩
  intro e
  apply ne.2
  rw [← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {h r b x g i j k : ℕ}

lemma occupy (p : Kernel U h) (o : Outer U h r b g) (hr : Located U r) (hb : Located U b) :
    (yt U g).card ≤ 3 ∧
    ((yt U g).card = 3 → 2 ≤ start r → start r ∈ yt U g) := by
  have f := valid_info o
  have u : insert (endAt r) (insert (endAt b) (yt U g)) ⊆ trail U :=
    insert_subset (endpoint_trail hr) (insert_subset (endpoint_trail hb)
      (subset_trail o.dir.2.1))
  have n : endAt r ∉ insert (endAt b) (yt U g) :=
    fun he => (mem_insert.mp he).elim f.1.1 o.first
  have e : (insert (endAt r) (insert (endAt b) (yt U g))).card = (yt U g).card+2 := by
    rw [card_insert_of_notMem n,card_insert_of_notMem o.second]
  have a := p.lim
  have d := card_le_card u
  rw [e] at d
  refine ⟨by omega,?_⟩
  intro hs hi
  have t : start r ∈ trail U := by
    apply subset_trail hr.small
    rw [← show yt U (left r) = edges (U (left r)) from rfl,hr.supp,mem_area]
    exact ⟨Or.inl rfl,hi⟩
  rw [← eq_of_subset_of_card_le u (by rw [e];omega)] at t
  exact (mem_insert.mp ((mem_insert.mp t).resolve_left hr.mid.ne)).resolve_left f.1.2

lemma triple_decode (p : Profile U) (hg : g < 16) (e : (yt U g).card = 3)
    (he : yt U g = {i,j,k}) :
    tag i ^^^ tag j = tag k ∧ ∃ a, Track U (liftX i ^^^ liftX j ^^^ liftX k) g a := by
  have hh : [i,j,k].toFinset = yt U g := by rw [he];simp
  have hn : [i,j,k].Nodup := by
    apply Multiset.coe_nodup.mp
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change [i,j,k].toFinset.card = 3
    rw [hh,e]
  obtain ⟨f,a,ha,h⟩ := decode p hg hn hh
  simp only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,← Nat.xor_assoc,
    Nat.xor_eq_zero_iff] at f h
  exact ⟨f,a,hg,ha,h⟩

lemma pick_third {A : Finset ℕ} (e : A.card = 3) (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j) :
    ∃ k ∈ A, A = {i,j,k} := by
  have u := mem_erase.mpr (show j ≠ i ∧ j ∈ A from ⟨ne.symm,hj⟩)
  have e' : ((A.erase i).erase j).card = 1 := by
    rw [card_erase_of_mem u,card_erase_of_mem hi,e]
  obtain ⟨k,h⟩ := card_eq_one.mp e'
  have e'' : A = {i,j,k} := by
    rw [← h,insert_erase u,insert_erase hi]
  exact ⟨k,by rw [e''];simp,e''⟩

lemma pick_pair {A : Finset ℕ} (e : A.card = 3) (hi : i ∈ A) :
    ∃ j k, j < k ∧ k ∈ A ∧ A = {i,j,k} := by
  have e' : (A.erase i).card = 2 := by rw [card_erase_of_mem hi,e]
  obtain ⟨j,k,ne,h⟩ := card_eq_two.mp e'
  have e'' : A = {i,j,k} := by rw [← h,insert_erase hi]
  rcases lt_or_gt_of_ne ne with a|a
  · exact ⟨j,k,a,by rw [e''];simp,e''⟩
  exact ⟨k,j,a,by rw [e''];simp,by rw [e'',pair_comm j k]⟩

lemma upper {v : ℕ} (_hv : v < 16) (hi : i ∈ yt U v) : i < 171 :=
  (mem_Ico.mp (mem_filter.mp (show i ∈ edges (U v) from hi)).1).2

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {h q r b g i j k : ℕ} {s : Seed} {l : List Tandem}

lemma rare_end {e : List Extra} (p : Kernel U h) (hl : Label U h q)
    (hr : Located U r) (hb : Located U b) (o : Outer U h r b g)
    (hc : (yt U g).card = 3) (hm : allMiddle e) (hd : allSingle e)
    (he : (h,q,r,b) ∈ e) : named U := by
  have hg := probed p o hr hb
  have ht := o.dir.2.1
  by_cases hi : start r = 1
  · have y : useSingle (h,q,r,b) = true := by simp [useSingle,hi]
    let d := (yt U g).sort (· ≤ ·)
    have f : d.toFinset = yt U g := sort_toFinset .. 
    have lh : d.length = 3 := (length_sort _).trans hc
    have ho : d.SortedLT := sortedLT_sort _
    obtain ⟨i,j,k,eq⟩ := List.length_eq_three.mp lh
    rw [eq] at f ho
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at f
    have kk := upper ht (show k ∈ yt U g by rw [← f];simp)
    obtain ⟨hz,a,ha⟩ := triple_decode p.profile ht hc f.symm
    have check := List.all_eq_true.mp (hd (tag k) (Nat.mod_lt _ (by decide))) _
      (List.mem_filter.mpr ⟨he,y⟩)
    simp at ho
    exact single_end p.profile hl hr hb hg ho.1.1 ho.2.1 kk hz ha check
  have hi' : 2 ≤ start r := by have := hr.lo;omega
  obtain ⟨j,k,hj,hk,f⟩ := pick_pair hc ((occupy p o hr hb).2 hc hi')
  obtain ⟨hz,a,ha⟩ := triple_decode p.profile ht hc f
  have hz' : tag (start r) = tag j ^^^ tag k := by rw [← hz];rw [Nat.xor_comm (tag j),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  exact mid_end p.profile hl hr hb hi' hj (upper ht hk) hz' hg ha hm he

lemma split_end (c : Scene U s l) (hi : Point U s i) (hj : Point U s j)
    (lt : laneDir s i < laneDir s j) (o : Outer U s.1 (code s i) (code s j) g)
    (hc : (yt U g).card = 3) : named U := by
  have f := graph_edge c hi hj lt
  have hr := located_point c hi
  have hb := located_point c hj
  by_cases hs : separate (code s i) (code s j) = true
  · have e := hs
    simp only [separate,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at e
    have h1 := (occupy c.k o hr hb).2 hc e.1.1.1.1.1
    have h2 := (occupy c.k (outer_swap o) hb hr).2 hc e.1.1.1.1.2
    obtain ⟨k,hk,he⟩ := pick_third hc h1 h2 e.1.1.1.2
    obtain ⟨hz,a,ha⟩ := triple_decode c.k.profile o.dir.2.1 hc he
    exact (wide_end c.k.profile c.hl c.hq c.graph hi.1 hj.1 f hs (probed c.k o hr hb)
      (upper o.dir.2.1 hk) hz ha).elim
  have he := (unpack_check c.graph hi.1.1.1 hj.1.1.1 f).2.2
  simp only [route,o.valid,Bool.not_true,Bool.false_or,hs,
    List.contains_iff_mem] at he
  obtain ⟨e,hm,hd,hex⟩ := c.extra
  unfold orderTwo at he
  split at he
  · exact rare_end c.k c.hl hb hr (outer_swap o) hc hm hd (hex _ _ he)
  exact rare_end c.k c.hl hr hb o hc hm hd (hex _ _ he)

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {s : Seed} {l : List Tandem} {ps : List Pack}

lemma solve_three (c : Scene U s l) (hl : 3 ≤ (trail U).card) : named U := by
  obtain ⟨i,j,hi,hj,lt,m⟩ := cheapest c hl
  obtain ⟨g,o⟩ := pick_outer c.k (best_ends c hi hj lt.ne m)
  have hr := located_point c hi
  have hb := located_point c hj
  have h := (occupy c.k o hr hb).1
  by_cases b : (yt U g).card ≤ 2
  · obtain ⟨k,hk,he⟩ := point_for c o.dir b
    apply triangle_any c hi hj hk lt
    · rw [he];exact first_diff o hr
    · rw [he];exact first_diff (outer_swap o) hb
    rw [he];exact outer_apart c.k o hr hb
  exact split_end c hi hj lt o (by omega)

def Full (U : ℕ → ℕ) := ∀ i, ZeroAt U i → i = 0

lemma rank_three (c : Ready ps) (p : Profile U) (hl : 3 ≤ (trail U).card)
    (hu : (trail U).card ≤ 5) (hp : PairFree U) (ne : ¬Full U) : named U := by
  unfold Full at ne
  push Not at ne
  obtain ⟨h,f,e⟩ := ne
  have K : Kernel U h := ⟨p,hu,hp,Nat.pos_of_ne_zero e,f⟩
  obtain ⟨s,l,sc⟩ := setup K c
  exact solve_three sc hl

def lastCases := ∀ U, Profile U → 3 ≤ (trail U).card →
    (trail U).card ≤ 5 → Full U → named U

end Trip

namespace Trip
open Finset Slice OE Paired

def inspectMiddle (z : ℕ) (e : Extra) :=
  middleCheck z (layout z) e.1 e.2.1 e.2.2.1 e.2.2.2
def atClass (l : List Extra) (z : ℕ) := l.filter (usePair z)

lemma middle_all {z : ℕ} {l : List Extra}
    (h : (atClass l z).all (inspectMiddle z) = true) : midCheck l z = true := h

lemma split_test {α : Type} (n : ℕ) {x : List α} {f : α → Bool}
    (h : (x.take n).all f = true) (t : (x.drop n).all f = true) :
    x.all f = true := by
  have b : (x.take n ++ x.drop n).all f = true := by rw [List.all_append,h,t];rfl
  rwa [List.take_append_drop] at b

lemma all_of_head {α : Type} {a : α} {x : List α} {f : α → Bool}
    (h : f a = true) (t : x.all f = true) : (a::x).all f = true := by
  rw [List.all_cons,h,t];rfl

lemma seal_append {x y : List Seed} (h : verifiedBatch x = true) (t : verifiedBatch y = true) :
    verifiedBatch (x++y) = true := by
  unfold verifiedBatch at *
  rw [List.all_append,h,t];rfl

end Trip
