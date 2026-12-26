import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Certified
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.FourPlan
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Graph

/- Initial -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


lemma invBit (h : n < 392) (d : ℕ) :
    (invert d).testBit n = true ↔ ¬ d.testBit n = true := by
  rw [invert,Nat.testBit_xor,total,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show n < 24129 by omega)]
  cases d.testBit n <;> decide

lemma fee_on (h : n < 392) (hp : p ∈ par) (K : Block) :
    (paid p).testBit n = true ↔ p ∈ (choice K n).weak := by
  rw [paid,(ink_valid _ (mem_range.mpr h)).2.2.2.2 p hp |>.2.1,
    ← fees_eq ∅,← fees_eq K]

lemma occupied_on (h : n < 392) (hp : p ∈ par) (K : Block) :
    (occupied p).testBit n = true ↔ p ∈ (choice K n).occ := by
  rw [occupied,(ink_valid _ (mem_range.mpr h)).2.2.2.2 p hp |>.1,
    ← places_eq ∅,← places_eq K]

lemma accept_on (h : n < 392) (hp : p ∈ par) :
    (accepts p).testBit n = true ↔ p ∈ (choice ∅ n).hosts :=
  ((ink_valid _ (mem_range.mpr h)).2.2.2.2 p hp).2.2

lemma budget_on (h : n < 392) (ep : P.toFinset = K) (sub : K ⊆ par)
    (w : (choice K n).weak ⊆ K) : (budget P).testBit n = true := by
  have u := ink_valid _ (mem_range.mpr h)
  have z : (choice ∅ n).weak = (choice K n).weak := by rw [← fees_eq ∅,← fees_eq K]
  have mem : ∀ x ∈ (choice K n).weak, x ∈ P :=
    fun _ ex => List.mem_toFinset.mp (ep.symm ▸ w ex)
  rw [budget,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_and,Bool.and_eq_true,joinAt,u.2.1,u.2.2.1,z]
  by_cases b : (choice K n).weak = ∅
  · exact .inl (.inl b)
  by_cases v : (choice K n).weak.card ≤ 1
  · obtain ⟨p,fp⟩ := nonempty_iff_ne_empty.mpr b
    exact .inl (.inr ⟨v,p,mem p fp,(fee_on h (sub (w fp)) K).mpr fp⟩)
  obtain ⟨p,a,q,c,ne⟩ := one_lt_card.mp (lt_of_not_ge v)
  exact .inr (clashAt (mem p a) (mem q c) ne
    ((fee_on h (sub (w a)) K).mpr a) ((fee_on h (sub (w c)) K).mpr c))

lemma broad_on (h : n < 392) (ep : P.toFinset = K) (sub : K ⊆ par)
    (w : Shape K (choice K n)) : (broad P).testBit n = true := by
  have u := ink_valid _ (mem_range.mpr h)
  rw [broad,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,
    invBit h,joinAt,u.1,← (shape_eq K n).1,← first_eq K]
  refine ⟨⟨w.2.1,?_⟩,budget_on h ep sub w.2.2.2.1⟩
  rintro ⟨p,hp,mp⟩
  have t : p ∈ K := ep ▸ List.mem_toFinset.mpr hp
  exact disjoint_left.mp w.2.2.1 ((occupied_on h (sub t) K).mp mp) t

lemma flex_on (h : n < 392) (ep : P.toFinset = K) (sub : K ⊆ par)
    (ex : K.Nonempty) (nf : (choice K n).free = false) (all : (choice K n).hosts = par) :
    (flexible P).testBit n = true := by
  rw [flexible,Nat.testBit_and,Bool.and_eq_true,joinAt,invBit h,Nat.testBit_two_pow_sub_one]
  refine ⟨?_,fun q => Bool.false_ne_true (nf.symm.trans ((shape_eq K n).2.2.2.1.mpr (of_decide_eq_true q)))⟩
  rcases host_rule K n with e|⟨e,_,p⟩
  · obtain ⟨p,hp⟩ := ex
    exact ⟨p,List.mem_toFinset.mp (ep.symm ▸ hp),(accept_on h (sub hp)).mpr
      (by rw [← e,all];exact sub hp)⟩
  · exact ⟨_,List.mem_toFinset.mp (ep.symm ▸ p),(accept_on h (sub p)).mpr (by rw [e];simp)⟩

lemma nonflex_on (h : n < 392) (ep : P.toFinset = K) (sub : K ⊆ par)
    (ex : K.Nonempty) (nf : (choice K n).free = false) (x : ¬ (flexible P).testBit n = true) :
    (choice K n).hosts = {qIndex n} :=
  (unrestricted K n nf (fun all => x (flex_on h ep sub ex nf all))).2

lemma meet_on (h : n < 392) (ep : P.toFinset = K) (sub : K ⊆ par)
    (_ex : K.Nonempty) (hp : p ∈ par) (a : p ∈ (choice K n).hosts) :
    (flexible P ||| accepts p).testBit n = true := by
  rw [Nat.testBit_or,Bool.or_eq_true,accept_on h hp]
  rcases host_rule K n with e|⟨e,f,q⟩
  · exact .inr (e ▸ a)
  left
  rw [flexible,Nat.testBit_and,Bool.and_eq_true,joinAt,invBit h,Nat.testBit_two_pow_sub_one]
  refine ⟨⟨_,List.mem_toFinset.mp (ep.symm ▸ q),(accept_on h (sub q)).mpr (by rw [e];simp)⟩,?_⟩
  intro l
  have t : n < 168 := of_decide_eq_true l
  have : (choice K n).hosts = (choice ∅ n).hosts := by
    unfold choice
    dsimp only
    generalize y : n / 56 = i
    have o : i ≤ 2 := by omega
    interval_cases i <;> rfl
  have z : par = {qIndex n} := f.symm.trans (this.trans e)
  have w := congrArg Finset.card z
  rw [npar,card_singleton] at w
  omega

end Scan

end TapeRigidity.JD04
end

end

/- Slots -/
section

/- A branch with no carriers pays for each remaining arm using a
   distinct missing parent, with at most one further free arm.
   Only parent fees represented in the current mask are available. -/
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Scan
open FourPlan Wide

def tick (B d : ℕ) := if Nat.beq (Nat.land B d) 0 then 0 else 1
def feeSlots (P : List ℕ) (B : ℕ) := match P with
  | [a,b,c,d] =>
    Nat.add (tick B (2^168-1)) (Nat.add (tick B (paid a)) (Nat.add
      (tick B (paid b)) (Nat.add (tick B (paid c)) (tick B (paid d)))))
  | _ => 6

def roll (P : List ℕ) (B r : ℕ) :=
  let z := feeSlots P B
  let d := Nat.land B (stage r)
  if Nat.ble r z then d else Nat.land d (((2^56)-1) <<< 336)

variable {f : ℕ → ℕ} {L K R : Block} {H : Family} {S : Finset Alt}
  {P : List ℕ} {B d r n : ℕ}

lemma tick_one (x : B.testBit n = true) (y : d.testBit n = true) :
    tick B d = 1 := by
  have ne : B &&& d ≠ 0 := by
    intro e
    have z : (B &&& d).testBit n = true := by rw [Nat.testBit_and,x,y];rfl
    simp [e] at z
  exact ite_eq_right (fun t => ne (Nat.eq_of_beq_eq_true t))

lemma slots_sum (c : Core f L) (ep : P.toFinset = par ∩ L) (np : P.length = 4) :
    feeSlots P B = tick B (2^168-1) + ∑ p ∈ par ∩ L, tick B (paid p) := by
  have nd : P.Nodup := by
    have h : P.toFinset.card = P.length := by rw [ep,c.m,np]
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (P : Multiset ℕ))).mp h
  rw [← ep]
  rcases P with _|⟨a,_|⟨b,_|⟨p,_|⟨q,_|⟨y,P⟩⟩⟩⟩⟩ <;> simp at np
  obtain ⟨ha,h⟩ := List.nodup_cons.mp nd
  obtain ⟨hb,h⟩ := List.nodup_cons.mp h
  obtain ⟨hp,_⟩ := List.nodup_cons.mp h
  rw [List.toFinset_cons,sum_insert (by simpa using ha),List.toFinset_cons,
    sum_insert (by simpa using hb),List.toFinset_cons,sum_insert (by simpa using hp)]
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton]
  rfl

lemma free_count (s : Plan L H S)
    (mem : ∀ j ∈ R, j < 392 ∧ choice (par ∩ L) j ∈ S)
    (inj : Set.InjOn (choice (par ∩ L)) (↑R : Set ℕ)) :
    (R.filter fun j => j < 168).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ri,fi⟩ := mem_filter.mp hi
  obtain ⟨rj,fj⟩ := mem_filter.mp hj
  apply inj ri rj
  exact card_le_one.mp s.free _
    (mem_filter.mpr ⟨(mem _ ri).2,(shape_eq (par ∩ L) i).2.2.2.1.mpr fi⟩) _
    (mem_filter.mpr ⟨(mem _ rj).2,(shape_eq (par ∩ L) j).2.2.2.1.mpr fj⟩)

lemma free_bound (sm : (R.filter fun j => j < 168).card ≤ 1)
    (on : ∀ j ∈ R, B.testBit j = true) :
    ∑ j ∈ R, (if j < 168 then 1 else 0) ≤ tick B (2^168-1) := by
  rw [← card_filter]
  by_cases e : (R.filter fun j => j < 168).Nonempty
  · obtain ⟨j,hj⟩ := e
    obtain ⟨m,t⟩ := mem_filter.mp hj
    rw [tick_one (on _ m) (by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true t)]
    exact sm
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    exact Nat.zero_le _

lemma weak_bound (s : Plan L H S)
    (mem : ∀ j ∈ R, j < 392 ∧ choice (par ∩ L) j ∈ S)
    (inj : Set.InjOn (choice (par ∩ L)) (↑R : Set ℕ))
    (on : ∀ j ∈ R, B.testBit j = true) :
    ∑ j ∈ R, (choice (par ∩ L) j).weak.card ≤ ∑ p ∈ par ∩ L, tick B (paid p) := by
  let w := fun j => (choice (par ∩ L) j).weak
  have dj : Set.PairwiseDisjoint (↑R : Set ℕ) w := by
    intro i hi j hj ne
    exact s.gaps _ (mem _ hi).2 _ (mem _ hj).2 (fun e => ne (inj hi hj e))
  have sub : R.biUnion w ⊆ par ∩ L := by
    intro p hp
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp hp
    exact (s.valid _ (mem _ hj).2).shape.2.2.2.1 m
  have one (p : ℕ) (hp : p ∈ R.biUnion w) : tick B (paid p) = 1 := by
    have pp := (mem_inter.mp (sub hp)).1
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp hp
    exact tick_one (on j hj) ((fee_on (mem _ hj).1 pp (par ∩ L)).mpr m)
  change ∑ j ∈ R, (w j).card ≤ _
  rw [← card_biUnion dj]
  have a : ∑ p ∈ R.biUnion w, tick B (paid p) = (R.biUnion w).card := by
    rw [sum_congr rfl one]
    simp
  rw [← a]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

lemma unit_bounds : ∀ j ∈ range 392,
    (atoms j).length ≤ 2 ∧ (j < 56 → (atoms j).length = 1) ∧
    (j < 336 → (atoms j).length ≤ (if j < 168 then 1 else 0) + (fees j).toFinset.card) := by
  decide +kernel

lemma stage_on (sm : (R.filter fun j => j < 168).card ≤ 1)
    (hn : n < 392) (cnt : (∑ j ∈ R, (atoms j).length) = r)
    (top : n ∈ R) (mx : ∀ j ∈ R, j ≤ n) : (stage r).testBit n = true := by
  have a : (atoms n).length ≤ r := by
    rw [← cnt]
    exact single_le_sum (f := fun j => (atoms j).length) (fun _ _ => Nat.zero_le _) top
  have free (u : n < 168) : (atoms n).length = r := by
    have eq : R = {n} := by
      ext j
      rw [mem_singleton]
      exact ⟨fun hj => card_le_one.mp sm j
        (mem_filter.mpr ⟨hj,lt_of_le_of_lt (mx _ hj) u⟩) n (mem_filter.mpr ⟨top,u⟩),
        fun e => e.symm ▸ top⟩
    rwa [eq,sum_singleton] at cnt
  have pos : 0 < (atoms n).length := by
    unfold atoms
    dsimp only
    split <;> simp
  obtain ⟨le,lo,_⟩ := unit_bounds _ (mem_range.mpr hn)
  unfold stage
  split
  · rw [invBit hn,(ink_valid n (mem_range.mpr hn)).2.2.2.1]
    omega
  · rw [invBit hn]
    split
    · rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      intro h
      have := free (by omega)
      have := lo h
      omega
    · rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      intro h
      have := free h
      omega

theorem selectable (s : Plan L H S) (c : Core f L)
    (ep : P.toFinset = par ∩ L) (np : P.length = 4) {R : Block} {B r n : ℕ}
    (mem : ∀ j ∈ R, j < 392 ∧ choice (par ∩ L) j ∈ S)
    (inj : Set.InjOn (choice (par ∩ L)) (↑R : Set ℕ))
    (on : ∀ j ∈ R, B.testBit j = true) (cnt : (∑ j ∈ R, (atoms j).length) = r)
    (top : n ∈ R) (mx : ∀ j ∈ R, j ≤ n) : (roll P B r).testBit n = true := by
  have sm := free_count s mem inj
  have hn := (mem _ top).1
  have d : (B &&& stage r).testBit n = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨on _ top,stage_on sm hn cnt top mx⟩
  unfold roll
  dsimp only
  split
  · exact d
  next h =>
    have large : 336 ≤ n := by
      by_contra! lt
      have bound : r ≤ feeSlots P B := by
        rw [slots_sum c ep np,← cnt]
        refine le_trans ?_ (Nat.add_le_add (free_bound sm on) (weak_bound s mem inj on))
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro j hj
        rw [← fees_eq (par ∩ L)]
        exact (unit_bounds j (mem_range.mpr (mem _ hj).1)).2.2 (lt_of_le_of_lt (mx _ hj) lt)
      exact h (Nat.ble_eq_true_of_le bound)
    change ((B &&& stage r) &&& (((2^56)-1) <<< 336)).testBit n = true
    rw [Nat.testBit_and,d,Nat.testBit_shiftLeft,decide_eq_true large,
      Nat.testBit_two_pow_sub_one,decide_eq_true (show n-336 < 56 by omega)]
    rfl

end TapeRigidity.JD04.Scan
end

end

/- HighPair -/
section

/- Two cuts with zero reading on the missing-parent reserve must
   coincide. A common negative point fixes their relative orientation.
   Each anchor then has to be the other's extra parent. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide
open FourPlan

variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {p q i j k : ℕ}
  {s t : Bool} {D : ℕ → ℕ → ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
lemma reciprocal :
    ∀ i ∈ pairs, ∀ j ∈ pairs, i < j → apart i j →
      ∀ s t : Bool, anchorIndex j t = extraRow i s → anchorIndex i s = extraRow j t →
        i = 75 ∧ j = 82 := by decide +kernel

lemma probe4_mem (q : ℕ) : probe4 q ∈ pts := by
  rw [pts,mem_range]
  unfold probe4
  split_ifs <;> decide

lemma Miss.live4At (a : Miss L H i) (c : Core f L) (l : Lane L k)
    (hi : 3654 ≤ k) (qi : owner (mate i) ∈ L) : (live4 i).testBit k = true := by
  obtain ⟨b,p⟩ := a.keep c.su
  rw [live4,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,
    l.code _ (own _),l.neg,l.neg,Nat.testBit_or,Bool.or_eq_true,
    l.code _ (baseP (broken_pair a.1)),l.code _ (own _),low,Nat.testBit_two_pow_sub_one]
  exact ⟨⟨mem_inter.mpr ⟨own _,qi⟩,fun h => h.elim
    (fun x => b (mem_inter.mp x).2) (fun x => p (mem_inter.mp x).2)⟩,
    fun h => hi.not_gt (of_decide_eq_true h)⟩

structure QuietSide (L : Block) (H : Family) (k i : ℕ) (s : Bool) (U : Block) : Prop extends
    Tagged L H i s U where
  active : (zeroSide i s).testBit k = true
  quiet : GapZero L U

lemma Miss.pickQuiet (a : Miss L H i) (g : State f L H) (c : Core f L) (l : Lane L k)
    (hi : 3654 ≤ k) (qi : owner (mate i) ∈ L) (ni : ¬ (bothHazard i).testBit k = true)
    (vi : Verified D i) :
    (owesZero D i).testBit k = true ∧ ∃ s U, QuietSide L H k i s U := by
  have h := a.hazards g c l vi
  have z := a.live4At c l hi qi
  constructor
  · rw [owesZero,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,l.neg,
      vi 35 (by decide)]
    exact ⟨⟨z,h.1⟩,ni⟩
  obtain ⟨U,V,u,v,_⟩ := a.tags g c.su
  have hj := h.1
  rw [vi 34 (by decide),show dataAt i 34 = anyHazard i by rfl,anyHazard,
    Nat.testBit_or,Bool.or_eq_true] at hj
  rw [bothHazard,Nat.testBit_and,Bool.and_eq_true] at ni
  by_cases b : (hazard i false).testBit k = true
  · have n := fun e => ni ⟨b,e⟩
    refine ⟨true,V,v,?_,v.zero g c a l n⟩
    rw [zeroSide,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,l.neg]
    exact ⟨⟨z,b⟩,n⟩
  · refine ⟨false,U,u,?_,u.zero g c a l b⟩
    rw [zeroSide,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,l.neg]
    exact ⟨⟨z,hj.resolve_left b⟩,b⟩

lemma QuietSide.unique (a : QuietSide L H k i s U) (l : Lane L k) :
    ¬ (zeroSide i (!s)).testBit k = true := by
  have h := a.active
  simp only [zeroSide,Nat.testBit_and,Bool.and_eq_true,l.neg] at h ⊢
  exact fun m => m.2 h.1.2

lemma QuietSide.outside (a : QuietSide L H k i s U) (g : State f L H) (c : Core f L)
    (l : Lane L k) (v : ProbeVerified D i) (hq : q < 4)
    (bit : (D i (36+q)).testBit k = true) :
    probe4 q ∉ face pts U (pivot i) := by
  have w := a.unique l
  rw [v.1 q (mem_range.mpr hq),zeroProbe] at bit
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at bit
  have z : (ban i s (probe4 q)).testBit k = true := by
    cases s
    · exact (bit.resolve_right (fun m => w m.1)).2
    · exact (bit.resolve_left (fun m => w m.1)).2
  exact fun x => a.toTagged.clear g c.su l _ x z

lemma QuietSide.extra (a : QuietSide L H k i s U) (g : State f L H) (c : Core f L)
    (l : Lane L k) (v : ProbeVerified D i) (hp : p ∈ par) (kp : p ∉ L)
    (bp : p ≠ base i) (op : p ≠ owner i) (sub : row p ⊆ face pts U (pivot i)) :
    p = extraRow i s := by
  by_contra no
  have bit : (badSide i s).testBit k = true := by
    rw [badSide,Nat.testBit_and,Bool.and_eq_true,joinAt]
    refine ⟨a.active,p,List.mem_range.mpr (mem_range.mp hp),?_⟩
    rw [otherAllowed,ite_eq_right (by simp [bp,op,no]),l.neg,Nat.testBit_or,Bool.or_eq_true,
      l.code _ hp,joinAt]
    rintro m
    rcases m with m|⟨x,hx,e⟩
    · exact kp (mem_inter.mp m).2
    · exact a.toTagged.clear g c.su l x (sub (List.mem_toFinset.mpr hx)) e
  have z : (badRows i).testBit k = true := by
    rw [badRows,Nat.testBit_or,Bool.or_eq_true]
    cases s
    · exact .inl bit
    · exact .inr bit
  rw [v.2] at z
  simp at z

lemma QuietSide.neighbor (a : QuietSide L H k i s U) (b : QuietSide L H k j t U)
    (g : State f L H) (c : Core f L) (l : Lane L k) (v : ProbeVerified D i)
    (jmiss : Miss L H j) (apartIJ : apart i j)
    (e : face pts U (pivot i) = face pts U (pivot j)) :
    anchorIndex j t = extraRow i s := by
  have pj := broken_pair jmiss.1
  obtain ⟨kb,kp⟩ := jmiss.keep c.su
  have sub := b.pos
  rw [anchorRow pj,← e] at sub
  refine a.extra g c l v (anchorPar pj t) (anchorKept kb kp t) ?_ ?_ sub
  · cases t
    · exact apartIJ.2.2.2.symm
    · exact apartIJ.2.2.1.symm
  · cases t
    · exact apartIJ.2.1.symm
    · exact apartIJ.1.symm

lemma QuietSide.align (a : QuietSide L H k i s U) (b : QuietSide L H k j t U)
    (g : State f L H) (c : Core f L) (l : Lane L k)
    (pi : ProbeVerified D i) (pj : ProbeVerified D j)
    (h : (sharedProbe D i j).testBit k = true) :
    face pts U (pivot i) = face pts U (pivot j) := by
  rw [sharedProbe,joinAt] at h
  obtain ⟨q,hq,x⟩ := h
  rw [Nat.testBit_and,Bool.and_eq_true] at x
  have m := a.outside g c l pi (List.mem_range.mp hq) x.1
  have n := b.outside g c l pj (List.mem_range.mp hq) x.2
  rcases face_eq U (pivot i) with e|e <;> rcases face_eq U (pivot j) with d|d
  · exact e.trans d.symm
  · rw [e] at m
    rw [d] at n
    exact (n (mem_sdiff.mpr ⟨probe4_mem q,m⟩)).elim
  · rw [e] at m
    rw [d] at n
    exact (m (mem_sdiff.mpr ⟨probe4_mem q,n⟩)).elim
  · exact e.trans d.symm

lemma Miss.exceptional_lt (a : Miss L H i) (b : Miss L H j) (g : State f L H)
    (c : Core f L) (l : Lane L k) (hi : 3654 ≤ k) (lt : i < j)
    (qi : owner (mate i) ∈ L) (qj : owner (mate j) ∈ L)
    (ni : ¬ (bothHazard i).testBit k = true) (nj : ¬ (bothHazard j).testBit k = true)
    (vi : Verified D i) (vj : Verified D j)
    (pi : ProbeVerified D i) (pj : ProbeVerified D j)
    (ok : ProbePairs D) : i = 75 ∧ j = 82 := by
  have ap : apart i j := a.separate b c.su lt.ne
  have bp : apart j i := b.separate a c.su lt.ne'
  have li := broken_pair a.1
  have lj := broken_pair b.1
  obtain ⟨ei,s,U,u⟩ := a.pickQuiet g c l hi qi ni vi
  obtain ⟨ej,t,V,v⟩ := b.pickQuiet g c l hi qj nj vj
  have eq := uniqueGapModulo (Z := ∅) g c.m.le (by simp) (by simp) u.mem v.mem u.fresh v.fresh
    (notMem_empty _) (notMem_empty _) (.inr (fun d gd _ => u.quiet d gd))
    (.inr (fun d gd _ => v.quiet d gd))
  subst V
  by_contra no
  have h : (sharedProbe D i j).testBit k = true := by
    by_contra bad
    have impossible : (owesZero D i &&& owesZero D j &&& invert (sharedProbe D i j)).testBit k = true := by
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,l.neg]
      exact ⟨⟨ei,ej⟩,bad⟩
    rw [ok i li j lj lt ap.1 ap.2.1 ap.2.2.1 ap.2.2.2 no] at impossible
    simp at impossible
  have e := u.align v g c l pi pj h
  exact no (reciprocal i li j lj lt ap s t (u.neighbor v g c l pi b ap e)
    (v.neighbor u g c l pj a bp e.symm))

theorem Miss.onlyExceptional (a : Miss L H i) (b : Miss L H j) (g : State f L H)
    (c : Core f L) (l : Lane L k) (hi : 3654 ≤ k) (ne : i ≠ j)
    (qi : owner (mate i) ∈ L) (qj : owner (mate j) ∈ L)
    (ni : ¬ (bothHazard i).testBit k = true) (nj : ¬ (bothHazard j).testBit k = true)
    (vi : Verified D i) (vj : Verified D j)
    (pi : ProbeVerified D i) (pj : ProbeVerified D j)
    (ok : ProbePairs D) : (i = 75 ∧ j = 82) ∨ (i = 82 ∧ j = 75) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact .inl (a.exceptional_lt b g c l hi h qi qj ni nj vi vj pi pj ok)
  · exact .inr (b.exceptional_lt a g c l hi h qj qi nj ni vj vi pj pi ok).symm

end TapeRigidity.JD04.Wide
end

end

/- Options -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


variable {M : ℕ → ℕ → ℕ} {t : Bool}

structure Setting (f : ℕ → ℕ) (L : Block) (H : Family) (S : Finset Alt)
    (M : ℕ → ℕ → ℕ) (k : ℕ) : Prop where
  g : State f L H
  c : Core f L
  s : Plan L H S
  l : Lane L k
  large : 3654 ≤ k
  cert : ∀ i ∈ pairs, Certified M i
  probes : ProbePairs M

lemma column_eq (l : Lane L k) : (column k).toFinset = par ∩ L := by
  ext p
  rw [column,List.mem_toFinset,List.mem_filter,List.mem_range]
  constructor
  · exact fun h => (l.code p (mem_range.mpr h.1)).mp h.2
  · intro h
    have r := (mem_inter.mp h).1
    exact ⟨mem_range.mp r,(l.code p r).mpr h⟩

lemma column_len (l : Lane L k) (c : Core f L) : (column k).length = 4 := by
  have nd : (column k).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd,column_eq l,c.m]

lemma nonvoid (c : Core f L) : (par ∩ L).Nonempty :=
  card_pos.mp (by rw [c.m];decide)

lemma first_of_last (h : n < 392) (u : 336 ≤ n) : first n + 308 = n := by
  unfold first
  omega

lemma carrier_info (h : n < 392) (u : 336 ≤ n) (K : Block) :
    choice K n = carried K (first n) := by
  simp [choice,first,show n / 56 = 6 by omega]

def key (S : Finset Alt) (K : Block) (n : ℕ) :=
  n < 392 ∧ choice K n ∈ S

lemma key.valid (v : key S (par ∩ L) n) (s : Plan L H S) :
    Valid L H (choice (par ∩ L) n) := s.valid _ v.2

lemma key.failed (v : key S (par ∩ L) n) (s : Plan L H S) (u : 336 ≤ n) :
    Miss L H (first n) := by
  rw [← first_eq (par ∩ L)]
  exact (v.valid s).failed ((shape_eq (par ∩ L) n).2.2.2.2.mpr u)

lemma key.missing (v : key S (par ∩ L) n) (s : Plan L H S)
    (u : 336 ≤ n) (no : ¬ LocalCost L H) : owner (mate (first n)) ∈ L := by
  by_contra e
  apply no
  apply s.localCost v.2
  right
  rw [carrier_info v.1 u]
  have neq : owner (mate (first n)) ∉ par ∩ L := fun a => e (mem_inter.mp a).2
  change mateHosts (par ∩ L) (first n) ≠ par
  rw [mateHosts,ite_eq_right neq]
  intro x
  have := congrArg Finset.card x
  rw [npar,card_singleton] at this
  omega

lemma carrier_bit (h : n < 392) (u : 336 ≤ n) :
    (carriers M k t).testBit n = true ↔
      (M (first n) (if t then 35 else 34)).testBit k = true := by
  rw [carriers,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one,joinAt]
  constructor
  · rintro (q|⟨j,hj,q⟩)
    · exact (u.not_gt (of_decide_eq_true q)).elim
    by_cases a : (M (28+j) (if t then 35 else 34)).testBit k = true
    · rw [ite_eq_left a,Nat.one_shiftLeft,Nat.testBit_two_pow] at q
      have := of_decide_eq_true q
      have e : first n = 28+j := by have := first_of_last h u;omega
      rw [e]
      exact a
    · rw [ite_eq_right a] at q
      simp at q
  · intro a
    refine .inr ⟨n-336,List.mem_range.mpr (by omega),?_⟩
    have e : 28 + (n - 336) = first n := by have := first_of_last h u;omega
    rw [e,ite_eq_left a,Nat.one_shiftLeft,Nat.testBit_two_pow]
    exact decide_eq_true (by omega)

lemma seeds_on (w : Setting f L H S M k) (v : key S (par ∩ L) n)
    (cost : t = true ↔ LocalCost L H) :
    (seeds M k (column k) t).testBit n = true := by
  have va := v.valid w.s
  have b := broad_on v.1 (column_eq w.l) inter_subset_left va.shape
  have y : (carriers M k t).testBit n = true := by
    by_cases h : 336 ≤ n
    · rw [carrier_bit v.1 h]
      have m := v.failed w.s h
      have z := m.hazards w.g w.c w.l (w.cert _ (broken_pair m.1)).1
      cases t
      · exact z.1
      · exact z.2 (cost.mp rfl)
    · rw [carriers,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one]
      exact .inl (decide_eq_true (by omega))
  unfold seeds
  split
  · rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨b,y⟩
  next t0 =>
    have h : ¬ ((choice (par ∩ L) n).free = true ∨ (choice (par ∩ L) n).hosts ≠ par) :=
      fun a => t0 (cost.mpr (va.localCost a))
    push Not at h
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨b,y⟩,flex_on v.1 (column_eq w.l) inter_subset_left (nonvoid w.c)
      (by simpa using h.1) h.2⟩

lemma prime_on (v : key S (par ∩ L) n) (w : key S (par ∩ L) m)
    (s : Plan L H S) (ne : choice (par ∩ L) n ≠ choice (par ∩ L) m) (lt : m < n) :
    (prior n).testBit m = true := by
  rw [prior,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,invBit w.1,
    Nat.testBit_or,Bool.or_eq_true,joinAt,joinAt]
  refine ⟨decide_eq_true lt,?_⟩
  rintro (⟨p,hp,o⟩|⟨p,hp,o⟩)
  · exact disjoint_left.mp (s.separate _ v.2 _ w.2 ne)
      (places_eq (par ∩ L) n ▸ List.mem_toFinset.mpr hp)
      ((occupied_on w.1 (places_par n p hp) _).mp o)
  · exact disjoint_left.mp (s.gaps _ v.2 _ w.2 ne)
      (fees_eq (par ∩ L) n ▸ List.mem_toFinset.mpr hp)
      ((fee_on w.1 (fees_par n p hp) _).mp o)

lemma step_on (ctx : Setting f L H S M k) (v : key S (par ∩ L) n)
    (w : key S (par ∩ L) m) (ne : choice (par ∩ L) n ≠ choice (par ∩ L) m) (lt : m < n) :
    (further (flexible (column k)) n).testBit m = true := by
  have pr := prime_on v w ctx.s ne lt
  rw [further]
  split
  · exact pr
  next no =>
    have nf : (choice (par ∩ L) n).free = false := by
      apply Bool.eq_false_iff.mpr
      intro z
      have q := (shape_eq (par ∩ L) n).2.2.2.1.mp z
      have t := (shape_eq (par ∩ L) m).2.2.2.1.mpr (lt.trans q)
      exact ne (card_le_one.mp ctx.s.free _ (mem_filter.mpr ⟨v.2,z⟩) _ (mem_filter.mpr ⟨w.2,t⟩))
    have d := nonflex_on v.1 (column_eq ctx.l) inter_subset_left (nonvoid ctx.c) nf no
    obtain ⟨p,hp,u⟩ := ctx.s.host
    have e : p = qIndex n := mem_singleton.mp (d ▸ u _ v.2)
    rw [Nat.testBit_and,Bool.and_eq_true,← e]
    exact ⟨pr,meet_on w.1 (column_eq ctx.l) inter_subset_left (nonvoid ctx.c) hp (u _ w.2)⟩

end Scan

end TapeRigidity.JD04
end

end

/- Walk -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}

def fastNat {α : Sort _} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun j _ => f j) (Nat.add 1 n)

def lowCode (v : ℕ) :=
  let u := v ^^^ (v &&& (v-1))
  (0x345a535698fe6cfd6a000804e9b97dfca36aae0008220d849e479c53cc05b7fc0d48766b2c9726b003a506c321566c4df2841c900b9cca6a11c308f0b95e8039a083952aa0ee236bdbd67245d2acd89800075d411421e988f921afeb494b1899c16728bca108b24b6818009d5165516a8dca3a2a3133c7a002eadabf4d80ac1cf5782c9c74e4535b5521b3c2f448f06c50ee0cd5a2ba4b6b5dd05593f369bd337e001c43c0075a6c245542e00f78662801f4a0221cd8008ad8812af6b20004f4a70bb6d17b29275e77884851190c2515db63506a1c00179de0a8c31959f62e8fa9002e72f8f31c570f31801a1341f3f0004d2f2896e81b011a9c5a811d5626a7430ab0de8302a511b1dd75ca385388add235525c38103cbe17c9312d99e28a6c8028915b88a59c005ad315f569338ed81a5e3be84cc56daa813e375f4e0004d152ff850027ce4070fbd40149765e9397709c2cac344305b02303e23b0f2e6343801337d931428022964e86960b74131aae0dc43224b03dee92b2a24011414002975571065dccbb4cf6f80029e113c067a522f376850cc2a2f46cb61b32259fcb0686e4646d210724511130055030ca9e0030605a3dd4642e964c4fc678c4812112a9b240004ba0b660668fc459003161962002320040000 >>> (9 * (u % 419))) % 512

def iterate (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => v == 0
  | n+1, v =>
    if v = 0 then true else
    fastNat (lowCode v) fun a => f a && fastNat (v ^^^ (1 <<< a)) (iterate f n)


def units (n : ℕ) := Nat.add 1 (Nat.land 1 (Nat.shiftRight (ink 3) n))

def walkQ (finish : List ℕ → Bool) (flex : ℕ) (P : List ℕ)
    (deny : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, r, _, A => (r == 0) && finish A
  | z+1, r, B, A =>
    if r = 0 then finish A else
    fastNat (roll P B r) fun E => iterate (fun n =>
      fastNat (Nat.sub r (units n)) fun r2 =>
      if Nat.beq r2 0 then finish (n :: A)
      else fastNat (Nat.land (Nat.land B (further flex n)) (if Nat.ble 336 n then deny n else allCodes))
        fun B2 => walkQ finish flex P deny z r2 B2 (n :: A)) 392 E


lemma fastNat_eq {α : Sort _} (n : ℕ) (f : ℕ → α) : fastNat n f = f n := by
  rw [fastNat,show Nat.add 1 n = n + 1 from Nat.add_comm 1 n]

lemma iterate_sound {u : ℕ → Bool} {z V n : ℕ}
    (h : iterate u z V = true) (hn : V.testBit n = true) : u n = true := by
  induction z generalizing V with
  | zero =>
    have e : V = 0 := by simpa [iterate] using h
    simp [e] at hn
  | succ z ih =>
    have e : V ≠ 0 := by intro a;simp [a] at hn
    rw [iterate,ite_eq_right e,fastNat_eq,Bool.and_eq_true,fastNat_eq] at h
    by_cases a : lowCode V = n
    · exact a ▸ h.1
    · apply ih h.2
      rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,hn]
      simp [a]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma units_eq : ∀ n ∈ range 392, units n = (atoms n).length := by decide +kernel


end Scan

end TapeRigidity.JD04
end

end
