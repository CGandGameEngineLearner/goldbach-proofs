import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Propagation
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.LocalReadings
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.FourPlan
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.RowControl

/- Blocked -/
section

/- A local representative has to fit inside a wide face if both sides
   split the same pair at a residual gap. The representative's pivot
   can therefore rule out the residual. -/

open Finset BalancedCuts

namespace TapeRigidity.JD04.Wide

variable {f : ℕ → ℕ} {L W U X : Block} {H : Family} {i j p : ℕ}

private lemma faceWide (g : State f L H) (u : U ∈ H)
    (wide : ∀ q ∈ par, ¬ U ⊆ row q) (h : X = U ∨ X = pts \ U) :
    ∀ q ∈ par, ¬ X ⊆ row q := by
  rcases h with rfl|rfl
  · exact wide
  intro q hq s
  have c := card_le_card s
  have w := g.short _ u
  have n := card_sdiff_add_card_eq_card (mem_powerset.mp (g.dom u))
  have b := (sizes.1 _ hq).2
  rw [pcard] at n
  omega

private lemma spare {A : Block} (small : A.card ≤ 85) (z : ℕ) :
    ∃ t ∈ pts, t ≠ z ∧ t ∉ A := by
  have n : ¬ pts ⊆ insert z A := by
    intro e
    have h := card_le_card e
    rw [pcard] at h
    have := card_insert_le z A
    omega
  obtain ⟨t,td,nt⟩ := not_subset.mp n
  exact ⟨t,td,by simpa [not_or] using nt⟩

private lemma otherRoute (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pj : j ∈ pairs) :
    ∃ r ∈ carrierRows L, row r ∈ H ∧ row (mate j) ⊆ row r ∧
      row r ⊆ row (owner (mate j)) := by
  have m := mateP pj
  have c := child (pair_kid m)
  by_cases h : owner (mate j) ∈ L
  · have a : mate j ∈ wideKids L := mem_wideKids.mpr ⟨pair_kid m,h⟩
    exact ⟨mate j,mem_union_right _ a,g.ret _ (kids_rows (pair_kid m)) (wideKid_kept su a),
      Subset.refl _,inside c⟩
  · have hr := mem_sdiff.mpr ⟨own (mate j),h⟩
    exact ⟨owner (mate j),mem_union_left _ hr,g.ret _ (par_rows (own _)) h,inside c,Subset.refl _⟩

theorem blocked_gap (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ q ∈ par, ¬ U ⊆ row q) (side : X = U ∨ X = pts \ U)
    (pi : i ∈ pairs) (pj : j ∈ pairs) (keep : j ∉ L) (eo : owner i = owner j)
    (w : W ∈ H) (loc : Local (owner i) W) (wi : pivot i ∈ W)
    (splitW : W ∩ row j = {pivot j}) (x : pivot j ∈ X)
    (noPiv : pivot i ∉ X) (noTip : tip j ∉ X) :
    ∃ r ∈ carrierRows L, pivot j ∈ row r ∧ row r ⊆ X := by
  have m := mateP pj
  obtain ⟨r,hr,rh,mr,ro⟩ := otherRoute g su pj
  have jr : ({pivot j,tip j} : Block) ∈ H := by
    rw [← pair_row pj]
    exact g.ret _ (kids_rows (pair_kid pj)) keep
  have xw : pivot j ∈ W := (mem_inter.mp (show pivot j ∈ W ∩ row j by simp [splitW])).1
  have xm : pivot j ∈ row (mate j) := by rw [← pivot_mate pj]; exact (in_pair m).1
  have xr := mr xm
  have xt := gap_tip (baseP pj) pj
  have zW : tip j ∉ W := fun e => xt (mem_singleton.mp
    (splitW ▸ mem_inter.mpr ⟨e,(in_pair pj).2⟩ : tip j ∈ ({pivot j} : Block))).symm
  have zR : tip j ∉ row r := fun e => xt
    (transversal (pair_kid pj) (own _) (own_ne pj) (in_pair pj).1 (ro xr) (in_pair pj).2 (ro e))
  have qm : owner i ≠ owner (mate j) := eo ▸ own_ne pj
  have req : ¬ row r ⊆ W := by
    intro e
    have y := (in_pair m).2
    exact gap_tip (baseP pj) m
      (transversal (pair_kid m) (own i) qm.symm xm (loc.1 xw) y (loc.1 (e (mr y))))
  have wr : ¬ W ⊆ row r := fun e => qm (loc.2 _ (own _) (e.trans ro)).symm
  have xwide := faceWide g u wide side
  have xno : ¬ X ⊆ row r := fun e => xwide _ (own _) (e.trans ro)
  have xf : face pts U (pivot j) = X := by
    rcases side with rfl|rfl
    · exact ite_eq_left x
    · exact ite_eq_right (mem_sdiff.mp x).2
  have wf : face pts W (pivot j) = W := ite_eq_left xw
  have rf : face pts (row r) (pivot j) = row r := ite_eq_left xr
  by_cases inX : row r ⊆ X
  · exact ⟨r,hr,xr,inX⟩
  have nest : W ⊆ X ∨ X ⊆ W := by
    have e := face_chain g.dom g.free rh w u jr
    rw [rf,wf,xf] at e
    exact e zR zW noTip (spare (g.short _ rh) _) (spare (g.short _ w) _)
      ⟨_,gp (baseP pi),gap_tip (baseP pi) pj,noPiv⟩ req wr inX xno
  rcases nest with e|e
  · exact (noPiv (e wi)).elim
  · exact (xwide _ (own _) (e.trans loc.1)).elim

end TapeRigidity.JD04.Wide

end

/- BlockScreen -/
section

/- When a local representative splits a pair at a possible residual
   gap, its pivot and the opposite tip cannot both be absent unless
   some whole carrier row covers the gap. Removing this gap can leave
   the wide cut with zero reading, precluded by the local rank cost. -/
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Scan
open FourPlan Wide Matching

def blockSide (i j : ℕ) (s : Bool) : ℕ :=
  ban i s (pivot j) &&& ban i s (tip (other j)) &&&
    invert (risk missing i s ||| clash (leftAt i s) ((List.range 28).erase (near j)))

def block (i j : ℕ) : ℕ := blockSide i j false ||| blockSide i j true

variable {f : ℕ → ℕ} {L U V X : Block} {H : Family}
  {p q r i j k : ℕ} {s : Bool} {F : ℕ → ℕ}

lemma whole_possible (l : Lane L k) (clear : Clear k F X)
    (h : r ∈ carrierRows L) (a : row r ⊆ X) : r ∈ possible k F := by
  have rr : r ∈ rows := (mem_carrierRows.mp h).elim
    (fun m => par_rows m.1) (fun m => kids_rows m.1)
  refine mem_filter.mpr ⟨rr,?_⟩
  rw [allowed,Nat.testBit_and,Bool.and_eq_true,l.live _ rr,l.neg,joinAt]
  refine ⟨h,?_⟩
  rintro ⟨y,hy,ey⟩
  exact clear _ (a (row_targets rr ▸ List.mem_toFinset.mpr hy)) ey

lemma block_small (l : Lane L k) (e : (blockSide i j s).testBit k = true) :
    ((restGaps L k i s).erase (near j)).card ≤ 1 := by
  rw [blockSide,Nat.testBit_and,Bool.and_eq_true,l.neg,Nat.testBit_or,Bool.or_eq_true] at e
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨np,hp⟩ := mem_erase.mp hp
  obtain ⟨nq,hq⟩ := mem_erase.mp hq
  obtain ⟨sp,mp⟩ := mem_filter.mp hp
  obtain ⟨sq,mq⟩ := mem_filter.mp hq
  by_contra ne
  apply e.2
  exact .inr (clashAt ((List.mem_erase_of_ne np).mpr
      (List.mem_range.mpr (mem_range.mp (mem_inter.mp sp).1)))
    ((List.mem_erase_of_ne nq).mpr (List.mem_range.mpr (mem_range.mp (mem_inter.mp sq).1)))
    ne mp mq)

lemma block_row (g : State f L H) (c : Core f L) (l : Lane L k)
    (u : Tagged L H i s V) (b : j ∈ broken L) (a : Active L H j U)
    (e : (blockSide i j s).testBit k = true)
    (x : gap (near j) ∈ face pts V (pivot i)) :
    ∃ r ∈ carrierRows L, gap (near j) ∈ row r ∧ row r ⊆ face pts V (pivot i) := by
  rw [blockSide,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true] at e
  obtain ⟨w,_,loc,wj,_,act⟩ := a
  have pj := broken_pair b
  obtain ⟨pk,eo,_⟩ := otherData pj
  have hit := (Matching.split pj rfl act loc).1
  have clear := u.clear g c.su l
  exact blocked_gap g c.su u.mem u.wide (face_eq V (pivot i)) pj pk
    (otherKept c.su b) eo.symm w loc wj hit x (fun h => clear _ h e.1.1)
    (fun h => clear _ h e.1.2)

lemma block_zero (g : State f L H) (c : Core f L) (l : Lane L k) (m : Miss L H i)
    (u : Tagged L H i s V) (b : j ∈ broken L) (a : Active L H j U)
    (e : (blockSide i j s).testBit k = true) : GapZero L V := by
  have side := face_eq V (pivot i)
  have pi := broken_pair m.1
  have good : ¬ (risk missing i s).testBit k = true := by
    rw [blockSide,Nat.testBit_and,Bool.and_eq_true,l.neg,Nat.testBit_or,Bool.or_eq_true] at e
    exact fun h => e.2 (.inl h)
  have clear := u.clear g c.su l
  obtain ⟨_,onX,_⟩ := side_data g c.su u.mem u.wide side
  have dj : Set.PairwiseDisjoint (↑(possible k (ban i s)) : Set ℕ) row :=
    errors_disjoint good
  let B := (restGaps L k i s).erase (near j)
  have sub : B ⊆ par ∩ L := (erase_subset _ _).trans (filter_subset _ _)
  suffices cover : ∀ x ∈ face pts V (pivot i), (∃ p ∈ B, x = gap p) ∨
      ∃ r ∈ possible k (ban i s), r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ face pts V (pivot i) by
    obtain ⟨J,T,d,h⟩ := makeDecompWithin side dj sub cover
    have z := d.noGap g c.su c.br u.mem ((card_le_card h).trans (block_small l e))
    exact d.gapZero c.su (mem_powerset.mp (g.dom u.mem)) (.inl z)
  intro x hx
  rcases errors_cover l onX clear good x hx with ⟨p,hp,rfl⟩|t
  · by_cases q : p = near j
    · subst p
      obtain ⟨r,hr,t,w⟩ := block_row g c l u b a e hx
      exact .inr ⟨r,whole_possible l clear hr w,hr,t,w⟩
    by_cases t : (anchor i s).testBit (gap p) = true
    · have w := anchorPar pi s
      have z := m.keep c.su
      have h := anchorKept z.1 z.2 s
      have ac : anchorIndex i s ∈ carrierRows L := mem_carrierRows.mpr (.inl ⟨w,h⟩)
      have pos := u.pos
      rw [anchorRow pi] at pos
      have y : gap p ∈ row (anchorIndex i s) := List.mem_toFinset.mpr ((from_bits ..).mp t)
      exact .inr ⟨_,whole_possible l clear ac pos,ac,y,pos⟩
    · refine .inl ⟨p,mem_erase.mpr ⟨q,mem_filter.mpr ⟨hp,?_⟩⟩,rfl⟩
      rw [leftAt,Nat.testBit_and,Bool.and_eq_true,l.code _ (mem_inter.mp hp).1,
        l.neg,Nat.testBit_or,Bool.or_eq_true,l.positive]
      exact ⟨hp,fun z => z.elim (clear _ hx) t⟩
  · exact .inr t

theorem block_impossible (g : State f L H) (c : Core f L) (l : Lane L k)
    (m : Miss L H i) (b : j ∈ broken L) (a : Active L H j U) (t : LocalCost L H) :
    ¬ (block i j).testBit k = true := by
  obtain ⟨_,_,x,y,_⟩ := m.tags g c.su
  rw [block,Nat.testBit_or,Bool.or_eq_true]
  rintro (e|e)
  · exact t.notZero g c x.mem x.fresh x.wide (block_zero g c l m x b a e)
  · exact t.notZero g c y.mem y.fresh y.wide (block_zero g c l m y b a e)

end TapeRigidity.JD04.Scan
end

end

/- Numbers -/
section

/- Each of the seven choices is numbered in a block of 56,
   indexed by the first missing arm. -/
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan

def choice (K : Block) (n : ℕ) : Alt :=
  let i := n % 56 + 28
  match n / 56 with
  | 0 => singleFree i
  | 1 => twinFree i i
  | 2 => twinFree i (mate i)
  | 3 => singleWeak i
  | 4 => cleanWeak K i
  | 5 => twinWeak i
  | _ => carried K i

def atoms (n : ℕ) : List ℕ :=
  let i := n % 56 + 28
  match n / 56 with
  | 1 | 2 | 5 => [i,mate i]
  | _ => [i]

lemma atoms_eq (K : Block) (n : ℕ) : (atoms n).toFinset = (choice K n).arms := by
  unfold choice atoms
  dsimp only
  generalize n / 56 = k
  rcases k with _|(_|(_|(_|(_|(_|k))))) <;> simp [Alt.arms,singleFree,twinFree,singleWeak,cleanWeak,twinWeak,carried]

lemma atoms_len (K : Block) (n : ℕ) : (atoms n).length = ((choice K n).arms).card := by
  have pi : n % 56+28 ∈ pairs := by
    simp [pairs]
    omega
  have ne : n % 56+28 ≠ mate (n % 56+28) := fun e => own_ne pi (congrArg owner e)
  rw [← atoms_eq]
  unfold atoms
  dsimp only
  split <;> simp [ne]

end TapeRigidity.JD04.Scan
end

end

/- StripeSpan -/
section

/- The binary span of a short list of rows. Dropping one pivot and
   clearing its coordinate in the other rows preserves every vector
   whose bit in that coordinate was already zero. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe


inductive Span (vs : List ℕ) : ℕ → Prop where
  | zero : Span vs 0
  | mem {v} : v ∈ vs → Span vs v
  | add {v w} : Span vs v → Span vs w → Span vs (v ^^^ w)

lemma xor_swap (a b c : ℕ) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc,Nat.xor_comm b c,← Nat.xor_assoc]

lemma xor_pair (a b c : ℕ) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
  rw [← Nat.xor_assoc,xor_swap a c b,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

lemma Span.cons {g v : ℕ} {vs : List ℕ} (h : Span vs v) : Span (g :: vs) v := by
  induction h with
  | zero => exact .zero
  | mem h => exact .mem (List.mem_cons_of_mem _ h)
  | add _ _ ha hb => exact .add ha hb

lemma Span.split {g v : ℕ} {vs : List ℕ} (h : Span (g :: vs) v) :
    Span vs v ∨ Span vs (v ^^^ g) := by
  induction h with
  | zero => exact Or.inl .zero
  | mem h =>
    rcases List.mem_cons.mp h with rfl | h
    · rw [Nat.xor_self]
      exact Or.inr .zero
    exact Or.inl (.mem h)
  | @add a b _ _ ha hb =>
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (.add ha hb)
    · rw [Nat.xor_assoc]
      exact Or.inr (.add ha hb)
    · rw [xor_swap a b g]
      exact Or.inr (.add ha hb)
    · exact Or.inl (xor_pair a b g ▸ Span.add ha hb)

lemma Span.empty {v : ℕ} (h : Span [] v) : v = 0 := by
  induction h with
  | zero => rfl
  | mem h => simp at h
  | add _ _ ha hb => simp [ha,hb]

def strip (k p n : ℕ) := if (n &&& k) == 0 then n else n ^^^ p
def red (k p : ℕ) : List ℕ → List ℕ
  | [] => []
  | n :: ns => strip k p n :: red k p ns

def sweep (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | n :: ns => if (n &&& k) == 0 then n :: sweep k ns else red k n ns


lemma mask_test (k n : ℕ) : ((n &&& 2^k) == 0) = !n.testBit k := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.not_eq_true']
  constructor
  · intro h
    have := congrArg (fun a : ℕ => a.testBit k) h
    simpa using this
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : k = i
  · subst i
    simp [h]
  simp [e]

lemma strip_ap (p k n : ℕ) :
    strip (2^k) p n = if n.testBit k then n ^^^ p else n := by
  rw [strip,mask_test]
  cases n.testBit k <;> rfl

lemma strip_add (p k a b : ℕ) :
    strip (2^k) p (a ^^^ b) = strip (2^k) p a ^^^ strip (2^k) p b := by
  simp only [strip_ap,Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k
  · rfl
  · exact Nat.xor_assoc _ _ _
  · exact xor_swap _ _ _
  · exact (xor_pair _ _ _).symm

lemma red_mem {g k p : ℕ} {vs : List ℕ} (h : g ∈ vs) :
    strip k p g ∈ red k p vs := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    rw [red]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

lemma pivot (k : ℕ) (vs : List ℕ) :
    ∃ p, ∀ g ∈ vs, Span (sweep k vs) (strip k p g) := by
  induction vs with
  | nil => exact ⟨0,by simp⟩
  | cons v vs ih =>
    rw [sweep]
    by_cases h : ((v &&& k) == 0) = true
    · rw [ite_eq_left h]
      obtain ⟨p,hp⟩ := ih
      refine ⟨p,?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [strip,ite_eq_left h]
        exact .mem (List.mem_cons_self ..)
      exact (hp g hg).cons
    rw [ite_eq_right h]
    refine ⟨v,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [strip,ite_eq_right h,Nat.xor_self]
      exact .zero
    exact .mem (red_mem hg)

lemma Span.sweep {vs : List ℕ} {n : ℕ} (h : Span vs n) {k : ℕ}
    (hk : n.testBit k = false) : Span (Stripe.sweep (2^k) vs) n := by
  obtain ⟨p,hp⟩ := pivot (2^k) vs
  have e (u : ℕ) (hu : Span vs u) : Span (Stripe.sweep (2^k) vs) (strip (2^k) p u) := by
    induction hu with
    | zero => rw [strip_ap];simp;exact .zero
    | mem h => exact hp _ h
    | add _ _ ha hb => rw [strip_add];exact .add ha hb
  simpa [strip_ap,hk] using e n h

def search (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], a => f a
  | g :: gs, a => search f gs a || search f gs (a ^^^ g)


lemma found {f : ℕ → Bool} {vs : List ℕ} {a b : ℕ} (h : Span vs (a ^^^ b))
    (e : f a = true) : search f vs b = true := by
  induction vs generalizing b with
  | nil =>
    have ha : a = b := by
      have hb := congrArg (fun v => v ^^^ b) h.empty
      simpa [Nat.xor_assoc] using hb
    subst b
    exact e
  | cons g vs ih =>
    rw [search,Bool.or_eq_true]
    rcases h.split with h | h
    · exact Or.inl (ih h)
    rw [Nat.xor_assoc] at h
    exact Or.inr (ih h)

lemma Span.find {f : ℕ → Bool} {vs : List ℕ} {a : ℕ}
    (h : Span vs a) (e : f a = true) : search f vs 0 = true :=
  found (by simpa using h) e

end TapeRigidity.JD04.Stripe
end

end

/- StripeColors -/
section

/- Both parity colors of the frozen endpoint labels survive any
   relabelling of the point set, including their intersection count. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe

open JG11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma stripe_sizes : (RGTwo.stripe 0).card = 86 ∧ (RGTwo.stripe 1).card = 80 ∧
    (RGTwo.stripe 0 ∩ RGTwo.stripe 1).card = 43 := by
  decide +kernel

def colored (f : ℕ → ℕ) (k : ℕ) := pts.filter fun x => f x ∈ RGTwo.stripe k

variable {f : ℕ → ℕ} {L : Block} {H : Family}

lemma color_image (g : State f L H) (k : ℕ) :
    (colored f k).image f = RGTwo.stripe k := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  · intro hx
    have hp := RGTwo.stripeSub k hx
    rw [← g.image] at hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩

lemma color_card (g : State f L H) (k : ℕ) :
    (colored f k).card = (RGTwo.stripe k).card :=
  (card_image_of_injOn (g.inj.mono (show colored f k ⊆ pts from filter_subset _ _))).symm.trans
    (congrArg card (color_image g k))

lemma color_both (g : State f L H) :
    (colored f 0 ∩ colored f 1).card = 43 := by
  have h : (colored f 0 ∩ colored f 1).image f =
      (colored f 0).image f ∩ (colored f 1).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem f (mem_inter.mp hy).1,
        mem_image_of_mem f (mem_inter.mp hy).2⟩
    · intro hx
      obtain ⟨h0,h1⟩ := mem_inter.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h0
      obtain ⟨b,hb,hba⟩ := mem_image.mp h1
      have e := g.inj (mem_filter.mp hb).1 (mem_filter.mp ha).1 hba
      subst b
      exact mem_image_of_mem f (mem_inter.mpr ⟨ha,hb⟩)
  rw [← card_image_of_injOn (g.inj.mono (show colored f 0 ∩ colored f 1 ⊆ pts from
    inter_subset_left.trans (filter_subset _ _)))]
  rw [color_image g,color_image g] at h
  exact (congrArg card h).trans stripe_sizes.2.2

def Admissible (L X : Block) : Prop :=
  X ⊆ pts ∧ (X.card : K) = 0 ∧ ∀ i ∈ rows, i ∉ L → ((X ∩ row i).card : K) = 0

lemma color_admissible (g : State f L H) (k : ℕ) :
    Admissible L (colored f k) := by
  refine ⟨filter_subset _ _,?_,?_⟩
  · rw [color_card g, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (RGTwo.stripeEven k)
  · intro i hi h
    have e := congrFun (g.laws _ (g.ret _ hi h)) k
    have e' : (∑ x ∈ row i, label f x k) = 0 :=
      (Finset.sum_apply k (row i) (fun x => label f x)).symm.trans e
    have h0 : (∑ x ∈ row i, if f x ∈ RGTwo.stripe k then (1 : K) else 0) = 0 := e'
    rw [sum_boole] at h0
    have hi' : colored f k ∩ row i = (row i).filter (fun x => f x ∈ RGTwo.stripe k) := by
      ext x
      simp only [colored,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨rowSub hi h.1,h.2⟩,h.1⟩⟩
    rwa [hi']


end TapeRigidity.JD04.Stripe
end

end

/- StripeLinear -/
section

/- Scalar binary colors. The top six coordinates of each code enforce
   the five incidence dependencies and the total parity constraint.
   Column checks below certify the exact reconstruction of a point
   subset up to the bit string 'rootWord'. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe


def rootWord : ℕ := 0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860

def code (i : ℕ) : ℕ := ([
  0x8000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000000000,
  0x40000000000000000000000000000000000000000000,
  0x17a82900220000dd80c5842fb815a21640ae6254c481f,
  0x119143005c018203d0052630f450c611088d8244518e3,
  0x80000000000000000000000000000000000000000000,
  0x1392a294c00022540850488e044021c4c28a0d4c4a62,
  0x1b8e83102e00004ba04501217a0142044e2782c150d07,
  0xe3cba610008023c60452c2b8290621a4e8e2285c796c,
  0x1f24a9a17e09007d20c1b20b6a0502040e83e2019c10e,
  0x82f0e214c09022660c1c0088ac1c21206a2621524160,
  0x153faa236601005300c6a42a2811600c068f42531080a,
  0xd0ce2053e0980556045804a2e5186094a824289d514a,
  0x133329002e29026d00450601e8148a14082a8274c4866,
  0x133a53210a40804b0000202924d4d6034a8521d101806,
  0x101d11203c88024240000008008762120480241105060,
  0xa8cfa006108002ca0858621da4844080aacc85454905,
  0x6847a21aa0900788040000b18656615482232918000d,
  0x11a8b21700d022100848620e144a0000cbcc05580802,
  0xa9c592110110028e080a621d211610d42cdc09480945,
  0x68dfb211600885c8055a623d84044050baf8214d080d,
  0x12ac2b000c011228c02020095041c21c5c8120d010065,
  0xfbb82217801223de1c5820b7ad4821e2c22e2454416f,
  0x41e8021520942564240200a00d1c01a8e81229514068,
  0x11a74a00300b8001c4452620fcc1a42740ab8284c1843,
  0x193c4a001001812128c0a200ee10244508abc24591102,
  0x5a1f20052008673c00d042ab081049b440c20d44086b,
  0x1ab869002a00804c20c584298e1187044e8e62c5c5904,
  0x8bf4b0002098047e0452428be41cc09488f22c4c5903,
  0xc1ee3000c0180382000222b4605360d0ca5a0011190c,
  0x51c71014e0882454085a628e482461b0c2de054c4862,
  0x1c8239213a0080f2a0450626d649001b4a8e8204c1919,
  0x1581e221040180139085801a3424c40002206241d108b,
  0x1b1009000600026b40c4a009294580104e2362c090066,
  0xa300a083801000820800481c01022000208801480b04,
  0xea02a314408021ce0c5a50bcac4201e4eaae2845456d,
  0x1e1790613809021a60052e2bea05001c420ca0d4d396c,
  0x170dc1a15c00803f0044300a2c90460f068322415d00e,
  0xbab2d216c09022be001662b7245e218422da09130967,
  0x138d81023c08002d8086a62d7000621a468dc08214807,
  0x122621240e09026800c522594800021444238288d0024,
  0x1998690100288023a04522687e940c030a27a26151143,
  0x1681da211a498278c08086abd494961b0e8ce1040106d,
  0x53b5120108080510005012224d2c40702240440d480a,
  0x1f9421217108821be0450e2bf6d9821f408eaad4c096f,
  0xa329900e009820c60c594298ea4400e028e7215c5964,
  0xa3aea214a0d82482080e20947c1c6030cb1e04151104,
  0x180172212811000060c680000a858303484242c080140,
  0x13ac1a2134080a29c01da209741060180f21a040c5067,
  0x7af83215001123dc0f0a623b8d0001e1c2fc2158086f,
  0x1a9409002609226ae1a5800912c080166aa0608450165,
  0x113f4b214001c02303c0820864108405c880e20511002,
  0x613e3216c0a801e4685842b8455a62d460860444584c,
  0x1b3821215a08014b6c80a209e25522400889e05500146,
  0x113c1a213801042308cda428ac44a2840c2f625541802,
  0x1e3b80216c01003eb08584239201420c062c42455490d,
  0x120920217401022d600500092054201c4e2020c044066,
  0x7aea9216a0802574080a42ab0c5621a008d60450486b,
  0x52b2a003801002600400200689562060c82825114002,
  0xd8141000009809fa040062efe80e61d48aea2140591b,
  0x61560007c01820e50c580130cd4e61b4c0240c0450ec,
  0x91a0221780900a300858628e004a00000ace085c0802,
  0x1c98880836000154a085068a129180060ca0201054b09,
  0x1b0e90105e08044d2000012166d062020ea5804105d06,
  0xdb2e9614a088a75e0c00c22b241e41d048f42548796b,
  0x8a709802c001202e08190005250c2100480401098161,
  0x2b547002600a26ec084e00194d404134c8140c065065,
  0x169583236809421ac046262b5054a21c0ead82068086d,
  0xeafc324440b803ee040a663ded5240b0a0be21d8594d,
  0x1139ab2158240227400520282015aa044aa520e1d4002,
  0x139e63003051002fc045022178d4300a4686838044847,
  0x1a91732010a88068a000222156d2240f4425848104105,
  0x7a84a216749005f80858423b899a4064c8c48844480f,
  0x7851a00d889807f80c5a62bfc60421c408ff2d44180f,
  0x10bc61000905822280818208555046050c30e051d1001,
  0x18088221e2180240204000000a0005090042020080120,
  0x112f7a024801882700d5242828c5c60707af4211c0802,
  0x50b89041c0910330065842ae890c202140e42445080a,
  0x1b3921082408222b61c020016ad0c01a2403824480166,
  0x1ab643315001c00ea20020015e85240bc602800595105,
  0x1a832b402003000ae4c0820152c0002a4407c28190145,
  0x1aae008024080328e884842912d4005a4c8460c040965,
  0x16ae9d212409043c80c8a00b9cc5a08a42a362d59500d,
  0xc32c22140098214e045260aded4a4170e0ba215d5969,
  0x158688216e0100768085a622d095a20a420dc0c454809,
  0xe8ca00030000230e0400622dad18016468f82d490969,
  0x13a8c1002008823bc0c5a20374d0241b4223c2d1c106f,
  0x1c9621000c0902b0e045200e1ad0e00440032241d0179,
  0x122449006008800a104402194c94e40f4082a09101084,
  0x171380003408001f2045000b2a84c00e02022050d410e,
  0x1a9b0a086e01024ce080068992c4021e4288209494b65,
  0x120283103a0102684085870180d5621246294084c0464,
  0x159590405c09001380052e2af854c0040c2ca015d380b,
  0x168383a152090278c041362bd84440140a0fa2151886d,
  0x500c7217208827740c4e42a2c51061d022f6240f586a,
  0x141ee3021c0980360046262a4c950603402f82c295808,
  0x1d20aa2462010273208522426290e01a0e01a018d012a,
  0x15aca9000e200051c0c0802a38446a0c022662618000b,
  0x1d1cf200704882316000040aa60414154c0821948116a,
  0x16b7ba202a800218c085842390136210062c4445c586d,
  0x110d98007b01804100c58620e448220d082eca44c1802,
  0x112cba00ca0182414085a20064b5420e0a21d040c1062,
  0x5116a216a058073404402026d1026190e3682109106a,
  0x1aa03a211010800ae0c5a201de94250a0a6bc25541145,
  0x61bd0005409883e0015a62bc050840943ada0d5c080c,
  0x8a9620022099042a0e080005e04440914a2420001101,
  0x1390200002002069814020013804c0006ca3028490007,
  0x171282002e01401b0245000b2000a2008ca02285d000e,
  0xf1aa8003803023f2440220b6a90c23e0e87a2018412e,
  0x1f95e8000e00817da8450003be902643040a02454510f,
  0xe9af3004600845ea0cda62bda50e4854a0fe294c490d,
  0x626c0216e01807e8005a42394812603062d4045d580d,
  0x32463003208806800000629848564070e0c204411804,
  0xd62000e08824a40808621c4d446130a8cc05505864,
  0x1c9e632152018046a080a0081680240f00a1600005101,
  0x1ca4002144080292e001020e5251a2060420a0d110179,
  0xda488211a090271f085843ab2c4a21e0cac6294409eb,
  0x90162217e098265404000002c50261d4ea222d195062,
  0x110b2948090004008006808014c20c0ea8005594a00,
  0x2a5e0304e09806880050321148006070ca50040d1c05,
  0x1735f1405008821b4080ac23ac048615048c40451286e,
  0x1a9b89a16809022ee0043621d254421846ad80844c965,
  0x63904000608025a40444623485420000c2e8200e086c,
  0x1b7492374008207c04304283cc0e413068e021245863,
  0x2aa202472080048c005a46190d420024e0d60cd40845,
  0x143de3217c2180324005060ac4510e054208a0e451808,
  0x535fb21264180710000202224c1740f4e0501900180a,
  0x1707d92018808279408580032493461b4e204480c406e,
  0x16bc18211d09803e8045220354c9820b42238ad5d500d,
  0x17003221ae08827f4040262bec21a204088fb2150586e,
  0x1c874a000a0c8072e0c180021f14661d04924250d1169,
  0x182e11006010802260c0a2004e84c50604c3c21181140,
  0x15a9e82162090a55c050a2027c416018472382d18106b,
  0x8bf0b001c081224e0e580005ac0a21210024211c4161,
  0x16a1a9002e01207c81450423981062046c2e02c1c480d,
  0x181709002c094202620500080ac5c216c6022014c0160,
  0x1b344b216c02820d244500092e95c63b4a8622d1c5126,
  0x19b5012156000365e88584283250e0584a0460c154963,
  0x1d18d121080186356088a622e2012695488dc0848496a,
  0x91303215e010261a0858620f280a21a0c0cc055c0963,
  0x19960003a08804080c084009c04e6094e8a42d401001,
  0xa3712212e01026660c5a4288a0102184eaf62d545960,
  0x172023217209006d004002096801a0044202a28014006,
  0x1204a1217401008c00c0a2054884a21804a3c28194014,
  0xc076a005808801270c08632cec4e617428ec0c5819e8,
  0x16b08a0038010218e040242b9ac0021b4e8f22849096d,
  0x1fbea9297a09025de045a2a33a45c2180e074201d436f,
  0x10abeb10060980408080a3201494040b4484409011c01,
  0x1cb5f94042008276e0002c2a9e91261b02ac204416969,
  0x1d088a800600005120c190022a04a00c4e2242900810a,
  0x28f25002c08022ec0014209d055c2184280a09434065,
  0x497aa023e080072800620029094e20e02a1204690009,
  0x15a8c3052e018057c0800462b4d5660d000c204d1584b,
  0x110172212e2082610040022068500e190ea6827190062,
  0x2865b004049800e808004019441d4090608410515005,
  0x19b8102014890247e0400620ba026010080e864581963,
  0x78412005509801b80c5a623f4dd000f0c8fca044180f,
  0x91eb100d800822360002628eea16206088fb04591962,
  0x9288100220c024120010200635080080e30805050102,
  0x1b3b30005c18822b20450429aed4e71a044e2204c1926,
  0x628f8212c09883e00d0220348c1e60b0d83c2011000c,
  0x4928b2160081216c065242ad8c02016122f2255c4869,
  0x635e2002201a27c4100042b84d46413688c20d10586c,
  0x19b8020022094043a20022007a01c008c8a3804400103,
  0xd960a21780b0213a445242aba9002364c2b22955092b,
  0x15be9b2128098335c885820af494a25340a8e0c45506b,
  0xa3d592120008428208882014214048d4c80c0c080104,
  0xc2fe20038008230e04524229ed186174aaf0284d1969,
  0x53e9b00500102324080842a80150014062c605490868,
  0x180e42001008802c2085a001060024090621400055104,
  0x1997aa0030080211e0050622f24540140c0c8015c096b,
  0x15932a0014000293c0c0a626f8c0c2004c0fc2550087b,
  0x1732a0007c09001d10c5a43b2885620e4a2f6090d488e,
  0xb8023214e08026d80402629f801c214408fa29414827
  ] : List ℕ).getD i 0

def words (l : List ℕ) := rootWord ::
  sweep (2^176) (sweep (2^175) (sweep (2^174) (sweep (2^173) (sweep (2^172) (sweep (2^171) (l.map code))))))


open JG11

def mix (v : ℕ → ℕ) (l : List ℕ) := l.foldr (fun i w => v i ^^^ w) 0

def symbol (x : ℕ) :=
  JG11.unit x ^^^ (if x = 170 then rootWord else 0) ^^^ 2^176

def encoded (x : ℕ) :=
  mix (fun i => if (column x).testBit i then code i else 0) (List.range 175)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
lemma encode_checked : ∀ x ∈ pts, encoded x = symbol x := by decide +kernel

lemma mix_span {vs : List ℕ} {v : ℕ → ℕ} {l : List ℕ} (h : ∀ i ∈ l, Span vs (v i)) :
    Span vs (mix v l) := by
  induction l with
  | nil => exact .zero
  | cons i l ih =>
    exact .add (h _ (List.mem_cons_self ..)) (ih fun _ hm => h _ (List.mem_cons_of_mem _ hm))

lemma mix_digit (v : ℕ → ℕ) (k : ℕ) {l : List ℕ} (h : l.Nodup) :
    dig (mix v l) k = ∑ i ∈ l.toFinset, dig (v i) k := by
  induction l with
  | nil => simp [mix,digit_zero]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa using hi)]
    change dig (v i ^^^ mix v l) k = _
    rw [digit_xor,ih hl]

lemma dig_ext {a b : ℕ} (h : ∀ i, dig a i = dig b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := h i
  unfold dig at e
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma column_sum {x : ℕ} (hx : x ∈ pts) (k : ℕ) :
    (∑ i ∈ rows, if x ∈ row i then dig (code i) k else 0) = dig (symbol x) k := by
  rw [← encode_checked x hx,encoded,mix_digit _ _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro i hi
  simp only [original hi,mem_filter,and_iff_right hx,← col_mem]
  split <;> simp [digit_zero]

def pack (X : Block) : ℕ := bitmap X.toList

lemma pack_spec (X : Block) (i : ℕ) : (pack X).testBit i = true ↔ i ∈ X := by
  rw [pack,from_bits,Finset.mem_toList]

def adjust (X : Block) : ℕ := if 170 ∈ X then rootWord else 0

lemma point_sum {L X : Block} (h : Admissible L X) (k : ℕ) :
    (∑ x ∈ X, dig (symbol x) k) = dig (pack X ^^^ adjust X) k := by
  simp only [symbol,digit_xor,digit_unit,sum_add_distrib,sum_const,nsmul_eq_mul,
    h.2.1,zero_mul,add_zero]
  have a : (∑ x ∈ X, if x = k then (1:K) else 0) = dig (pack X) k := by
    simp [dig,pack_spec]
  have b : (∑ x ∈ X, dig (if x = 170 then rootWord else 0) k) = dig (adjust X) k := by
    have e (x : ℕ) : dig (if x = 170 then rootWord else 0) k =
        if x = 170 then dig rootWord k else 0 := by split <;> simp [digit_zero]
    simp only [e,sum_ite_eq',adjust]
    split <;> simp [digit_zero]
  rw [a,b]

def takeRow (X : Block) (i : ℕ) : ℕ :=
  if ((X ∩ row i).card : K) = 0 then 0 else code i

lemma row_read (X : Block) (k i : ℕ) :
    dig (takeRow X i) k = ∑ x ∈ X, if x ∈ row i then dig (code i) k else 0 := by
  have e : X.filter (· ∈ row i) = X ∩ row i := by ext; simp
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,takeRow]
  split
  next h => rw [h,zero_mul,digit_zero]
  next h => rw [(by decide : ∀ a : K, a ≠ 0 → a = 1) _ h,one_mul]

lemma rewrite_word {L X : Block} (h : Admissible L X) :
    mix (takeRow X) (List.range 175) = pack X ^^^ adjust X := by
  apply dig_ext
  intro k
  rw [mix_digit _ _ List.nodup_range,List.toFinset_range]
  simp only [row_read]
  rw [sum_comm,← point_sum h k]
  exact sum_congr rfl (fun x hx => column_sum (h.1 hx) k)

lemma pre_span {L X : Block} {l : List ℕ} (h : Admissible L X)
    (e : l.toFinset = L) : Span (l.map code) (pack X ^^^ adjust X) := by
  rw [← rewrite_word h]
  apply mix_span
  intro i hi
  have hm := List.mem_range.mp hi
  rw [takeRow]
  split
  · exact .zero
  next hn =>
    have hd : i ∈ L := by_contra fun hd => hn (h.2.2 i (mem_range.mpr hm) hd)
    rw [← e,List.mem_toFinset] at hd
    exact .mem (List.mem_map_of_mem hd)

lemma adjusted_lt {L X : Block} (h : Admissible L X) {k : ℕ} (hk : 171 ≤ k) :
    (pack X ^^^ adjust X).testBit k = false := by
  have a : k ∉ X := fun e => (mem_range.mp (h.1 e)).not_ge hk
  have b : (pack X).testBit k = false := by
    cases e : (pack X).testBit k
    · rfl
    exact False.elim (a ((pack_spec X k).mp e))
  have c : rootWord.testBit k = false := Nat.testBit_lt_two_pow
    ((show rootWord < 2^171 by decide +kernel).trans_le (Nat.pow_le_pow_right (by decide) hk))
  rw [Nat.testBit_xor,b,adjust]
  split <;> simp [c]

lemma pack_span {L X : Block} {l : List ℕ} (h : Admissible L X)
    (e : l.toFinset = L) : Span (words l) (pack X) := by
  have a := pre_span h e
  have b := a.sweep (adjusted_lt h (k := 171) (by decide))
  have c := b.sweep (adjusted_lt h (k := 172) (by decide))
  have d := c.sweep (adjusted_lt h (k := 173) (by decide))
  have u := d.sweep (adjusted_lt h (k := 174) (by decide))
  have v := u.sweep (adjusted_lt h (k := 175) (by decide))
  have w : Span (words l) (pack X ^^^ adjust X) :=
    (v.sweep (adjusted_lt h (k := 176) (by decide))).cons
  have z : Span (words l) (adjust X) := by
    unfold adjust
    split
    · exact .mem (List.mem_cons_self ..)
    exact .zero
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using Span.add w z

end TapeRigidity.JD04.Stripe
end

end
