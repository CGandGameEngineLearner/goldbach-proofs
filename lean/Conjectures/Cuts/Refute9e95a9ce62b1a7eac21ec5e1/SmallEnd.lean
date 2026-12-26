import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.FourPlan
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Graph
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.ScalarCover
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Archive

/- Tables -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide

def BadCase (L : Block) (H : Family) (x : Block × Block) :=
  par ∩ L = x.1 ∧ failures L H = x.2 ∧ (x.2.card = 3 → FreeWide L H)

def tables3 : List (Block × Block) := [
  ({0,1,5},{70,77}),
  ({0,1,15},{50,70}),
  ({0,8,20},{35,83}),
  ({0,8,20},{43,83}),
  ({0,13,19},{62,63}),
  ({0,20,21},{43,83}),
  ({1,6,17},{71,78}),
  ({1,7,20},{36,83}),
  ({1,7,20},{56,64}),
  ({1,7,20},{56,83}),
  ({1,7,27},{36,48}),
  ({2,3,8},{37,76}),
  ({2,3,8},{76,81}),
  ({2,7,8},{37,82}),
  ({2,7,8},{45,82}),
  ({2,7,20},{56,83}),
  ({2,8,20},{37,83}),
  ({2,8,21},{37,42}),
  ({2,8,22},{37,74}),
  ({2,8,22},{37,76}),
  ({3,4,8},{76,82}),
  ({3,5,6},{48,82}),
  ({3,5,6},{77,82}),
  ({3,5,14},{75,82}),
  ({3,8,9},{38,76}),
  ({3,8,18},{53,66}),
  ({3,9,15},{58,66}),
  ({3,9,22},{38,43}),
  ({4,5,6},{47,48}),
  ({4,5,6},{47,77}),
  ({5,6,14},{48,83}),
  ({5,6,14},{77,83}),
  ({5,6,18},{47,48}),
  ({5,6,18},{47,77}),
  ({5,11,12},{74,81}),
  ({5,11,23},{40,74}),
  ({5,20,21},{35,55}),
  ({5,20,21},{35,83}),
  ({5,20,21},{63,83}),
  ({6,12,18},{61,69}),
  ({7,8,20},{56,83}),
  ({7,15,20},{56,83}),
  ({7,20,23},{56,83}),
  ({8,20,21},{57,83}),
  ({10,20,21},{79,83}),
  ({15,20,21},{56,83}),
  ({19,20,21},{62,83}),
  ({20,21,24},{79,83}),
  ({0,1,5},{43,70,77}),
  ({0,1,5},{70,77,79}),
  ({0,1,5},{70,77,83}),
  ({0,1,15},{35,50,70}),
  ({0,1,15},{40,50,70}),
  ({0,1,15},{50,63,70}),
  ({0,1,15},{50,68,70}),
  ({0,1,15},{50,70,79}),
  ({0,8,20},{30,35,83}),
  ({0,8,20},{34,43,83}),
  ({0,8,20},{35,72,83}),
  ({0,8,20},{35,73,83}),
  ({0,8,20},{35,77,83}),
  ({0,8,20},{43,57,83}),
  ({0,8,20},{43,62,83}),
  ({0,8,20},{43,72,83}),
  ({0,8,20},{43,77,83}),
  ({0,13,19},{62,63,72}),
  ({0,13,19},{62,63,81}),
  ({0,20,21},{34,43,83}),
  ({0,20,21},{40,43,83}),
  ({0,20,21},{43,57,83}),
  ({0,20,21},{43,62,83}),
  ({0,20,21},{43,68,83}),
  ({0,20,21},{43,72,83}),
  ({1,6,17},{71,77,78}),
  ({1,7,8},{75,77,82}),
  ({1,7,20},{36,65,83}),
  ({1,7,20},{36,77,83}),
  ({1,7,20},{36,82,83}),
  ({1,7,20},{44,56,83}),
  ({1,7,20},{56,64,65}),
  ({1,7,20},{56,64,77}),
  ({1,7,20},{56,64,82}),
  ({1,7,20},{56,65,83}),
  ({1,7,20},{56,77,83}),
  ({1,7,20},{56,80,83}),
  ({1,7,20},{56,82,83}),
  ({1,7,27},{36,48,82}),
  ({2,3,8},{29,76,81}),
  ({2,3,8},{37,76,77}),
  ({2,3,8},{37,76,79}),
  ({2,3,8},{37,76,83}),
  ({2,3,8},{57,76,81}),
  ({2,3,8},{76,77,81}),
  ({2,3,8},{76,79,81}),
  ({2,3,8},{76,81,83}),
  ({2,7,8},{29,45,82}),
  ({2,7,8},{32,37,82}),
  ({2,7,8},{37,56,82}),
  ({2,7,8},{37,74,82}),
  ({2,7,8},{37,75,82}),
  ({2,7,8},{37,76,82}),
  ({2,7,8},{37,77,82}),
  ({2,7,8},{45,56,82}),
  ({2,7,8},{45,57,82}),
  ({2,7,8},{45,59,82}),
  ({2,7,8},{45,74,82}),
  ({2,7,8},{45,76,82}),
  ({2,7,8},{45,77,82}),
  ({2,7,20},{56,65,83}),
  ({2,7,20},{56,77,83}),
  ({2,7,20},{56,82,83}),
  ({2,8,20},{37,56,83}),
  ({2,8,20},{37,74,83}),
  ({2,8,20},{37,77,83}),
  ({2,8,21},{37,42,74}),
  ({2,8,21},{37,42,76}),
  ({2,8,22},{37,41,74}),
  ({2,8,22},{37,41,76}),
  ({2,8,22},{37,42,74}),
  ({2,8,22},{37,42,76}),
  ({2,8,22},{37,69,74}),
  ({2,8,22},{37,69,76}),
  ({2,8,22},{37,74,77}),
  ({2,8,22},{37,76,77}),
  ({3,4,8},{75,76,82}),
  ({3,4,8},{76,77,82}),
  ({3,4,8},{76,81,82}),
  ({3,4,8},{76,82,83}),
  ({3,5,6},{28,77,82}),
  ({3,5,6},{47,48,82}),
  ({3,5,6},{47,77,82}),
  ({3,5,6},{48,70,82}),
  ({3,5,6},{48,75,82}),
  ({3,5,6},{48,82,83}),
  ({3,5,6},{70,77,82}),
  ({3,5,6},{75,77,82}),
  ({3,5,6},{76,77,82}),
  ({3,5,6},{77,82,83}),
  ({3,5,14},{75,82,83}),
  ({3,8,9},{38,57,76}),
  ({3,8,9},{38,75,76}),
  ({3,8,9},{38,76,77}),
  ({3,8,9},{38,76,78}),
  ({3,8,9},{38,76,83}),
  ({3,8,18},{32,53,66}),
  ({3,8,18},{37,53,66}),
  ({3,8,18},{40,53,66}),
  ({3,8,18},{47,53,66}),
  ({3,8,18},{53,57,66}),
  ({3,8,18},{53,62,66}),
  ({3,8,18},{53,66,67}),
  ({3,8,18},{53,66,71}),
  ({3,8,18},{53,66,73}),
  ({3,8,18},{53,66,75}),
  ({3,8,18},{53,66,77}),
  ({3,8,18},{53,66,83}),
  ({3,9,15},{58,66,67}),
  ({3,9,15},{58,66,75}),
  ({3,9,15},{58,66,77}),
  ({3,9,15},{58,66,79}),
  ({3,9,22},{38,43,75}),
  ({3,9,22},{38,43,77}),
  ({4,5,6},{28,47,77}),
  ({4,5,6},{47,48,82}),
  ({4,5,6},{47,76,77}),
  ({4,5,6},{47,77,82}),
  ({5,6,14},{28,77,83}),
  ({5,6,14},{48,50,83}),
  ({5,6,14},{48,58,83}),
  ({5,6,14},{48,65,83}),
  ({5,6,14},{48,75,82}),
  ({5,6,14},{48,75,83}),
  ({5,6,14},{48,82,83}),
  ({5,6,14},{58,77,83}),
  ({5,6,14},{71,77,83}),
  ({5,6,14},{75,77,82}),
  ({5,6,14},{75,77,83}),
  ({5,6,14},{75,82,83}),
  ({5,6,14},{76,77,83}),
  ({5,6,14},{77,82,83}),
  ({5,6,18},{28,47,77}),
  ({5,6,18},{47,48,82}),
  ({5,6,18},{47,77,82}),
  ({5,11,12},{30,74,81}),
  ({5,11,12},{32,74,81}),
  ({5,11,12},{51,74,81}),
  ({5,11,12},{52,74,81}),
  ({5,11,12},{58,74,81}),
  ({5,11,12},{60,74,81}),
  ({5,11,12},{62,74,81}),
  ({5,11,12},{63,74,81}),
  ({5,11,12},{70,74,81}),
  ({5,11,12},{74,75,81}),
  ({5,11,12},{74,79,81}),
  ({5,11,14},{40,75,82}),
  ({5,11,23},{40,70,74}),
  ({5,11,23},{40,74,78}),
  ({5,11,23},{40,74,81}),
  ({5,20,21},{34,63,83}),
  ({5,20,21},{35,40,55}),
  ({5,20,21},{35,40,83}),
  ({5,20,21},{35,54,83}),
  ({5,20,21},{35,55,68}),
  ({5,20,21},{35,55,70}),
  ({5,20,21},{35,55,72}),
  ({5,20,21},{35,68,83}),
  ({5,20,21},{35,70,83}),
  ({5,20,21},{35,72,83}),
  ({5,20,21},{35,82,83}),
  ({5,20,21},{40,63,83}),
  ({5,20,21},{57,63,83}),
  ({5,20,21},{62,63,83}),
  ({5,20,21},{63,68,83}),
  ({5,20,21},{63,70,83}),
  ({5,20,21},{63,72,83}),
  ({6,12,18},{61,69,71}),
  ({6,12,18},{61,69,82}),
  ({7,8,20},{56,59,83}),
  ({7,8,20},{56,65,83}),
  ({7,8,20},{56,77,83}),
  ({7,8,20},{56,82,83}),
  ({7,15,20},{34,56,83}),
  ({7,15,20},{56,57,83}),
  ({7,15,20},{56,62,83}),
  ({7,15,20},{56,65,83}),
  ({7,15,20},{56,77,83}),
  ({7,15,20},{56,82,83}),
  ({7,20,23},{56,65,83}),
  ({7,20,23},{56,77,83}),
  ({7,20,23},{56,78,83}),
  ({7,20,23},{56,82,83}),
  ({8,14,22},{75,77,82}),
  ({8,20,21},{42,57,83}),
  ({8,20,21},{43,57,83}),
  ({8,20,21},{56,57,83}),
  ({8,20,21},{57,63,83}),
  ({8,20,21},{57,70,83}),
  ({8,20,21},{57,72,83}),
  ({8,20,21},{57,79,83}),
  ({10,20,21},{34,79,83}),
  ({10,20,21},{56,79,83}),
  ({10,20,21},{57,79,83}),
  ({10,20,21},{62,79,83}),
  ({10,20,21},{72,79,83}),
  ({10,20,21},{78,79,83}),
  ({15,20,21},{34,56,83}),
  ({15,20,21},{35,56,83}),
  ({15,20,21},{56,57,83}),
  ({15,20,21},{56,62,83}),
  ({15,20,21},{56,63,83}),
  ({15,20,21},{56,72,83}),
  ({15,20,21},{56,79,83}),
  ({19,20,21},{43,62,83}),
  ({19,20,21},{56,62,83}),
  ({19,20,21},{62,63,83}),
  ({19,20,21},{62,72,83}),
  ({19,20,21},{62,79,83}),
  ({20,21,24},{34,79,83}),
  ({20,21,24},{56,79,83}),
  ({20,21,24},{57,79,83}),
  ({20,21,24},{62,79,83}),
  ({20,21,24},{72,79,83})]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem tables3_size : ∀ x ∈ tables3, x.1.card = 3 ∧ (x.2.card = 2 ∨ x.2.card = 3) := by
  decide +kernel

end Wide

end TapeRigidity.JD04
end

end

/- IndexPack -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

abbrev Record := ℕ × ℕ × ℕ × ℕ × ℕ

def recordCase (t : Record) : Block × Block :=
  ({t.1,t.2.1,t.2.2.1},{t.2.2.2.1,t.2.2.2.2})

def indexList : List Record := [
  (0,1,5,70,77),
  (0,1,15,50,70),
  (0,8,20,35,83),
  (0,8,20,43,83),
  (0,13,19,62,63),
  (0,20,21,43,83),
  (1,6,17,71,78),
  (1,7,20,36,83),
  (1,7,20,56,64),
  (1,7,20,56,83),
  (1,7,27,36,48),
  (2,3,8,37,76),
  (2,3,8,76,81),
  (2,7,8,37,82),
  (2,7,8,45,82),
  (2,7,20,56,83),
  (2,8,20,37,83),
  (2,8,21,37,42),
  (2,8,22,37,74),
  (2,8,22,37,76),
  (3,4,8,76,82),
  (3,5,6,48,82),
  (3,5,6,77,82),
  (3,5,14,75,82),
  (3,8,9,38,76),
  (3,8,18,53,66),
  (3,9,15,58,66),
  (3,9,22,38,43),
  (4,5,6,47,48),
  (4,5,6,47,77),
  (5,6,14,48,83),
  (5,6,14,77,83),
  (5,6,18,47,48),
  (5,6,18,47,77),
  (5,11,12,74,81),
  (5,11,23,40,74),
  (5,20,21,35,55),
  (5,20,21,35,83),
  (5,20,21,63,83),
  (6,12,18,61,69),
  (7,8,20,56,83),
  (7,15,20,56,83),
  (7,20,23,56,83),
  (8,20,21,57,83),
  (10,20,21,79,83),
  (15,20,21,56,83),
  (19,20,21,62,83),
  (20,21,24,79,83)]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
lemma validIndex : ∀ t ∈ indexList, recordCase t ∈ tables3 := by decide +kernel

def cube (a b c : ℕ) := missing a &&& missing b &&& missing c

def lookup (i j : ℕ) : List Record → ℕ
  | [] => 0
  | t :: l =>
    if (t.2.2.2.1 = i ∧ t.2.2.2.2 = j) ∨ (t.2.2.2.1 = j ∧ t.2.2.2.2 = i)
    then cube t.1 t.2.1 t.2.2.1 ||| lookup i j l
    else lookup i j l

def exceptional (i : ℕ) :=
  if i = 37 ∨ i = 42 ∨ i = 74 then cube 2 8 22 else 0

def tris (E : ℕ → ℕ → ℕ) (i j : ℕ) :=
  if E i j = 0 then 0 else
    E i j &&& join (fun x => E i x &&& E j x) (List.range 56 |>.map (28 + ·))

def validEdges (D : ℕ → ℕ → ℕ) (i j : ℕ) : Bool :=
  (coldPair D i j &&& invert (lookup i j indexList) == 0) &&
  (tris (coldPair D) i j == 0) &&
  (tris (edge D) i j &&& invert (exceptional i) == 0)

lemma cube_sub {a b c : ℕ} (l : Lane L k)
    (u : (cube a b c).testBit k = true) (sub : ({a,b,c} : Block) ⊆ par) :
    ({a,b,c} : Block) ⊆ par ∩ L := by
  rw [cube,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true] at u
  simp only [insert_subset_iff,singleton_subset_iff] at sub ⊢
  exact ⟨(l.code _ sub.1).mp u.1.1,(l.code _ sub.2.1).mp u.1.2,(l.code _ sub.2.2).mp u.2⟩

lemma table_sub : ∀ t ∈ indexList, (recordCase t).1 ⊆ par := by decide +kernel

lemma lookup_sound {l : List Record} (s : l ⊆ indexList) (b : Lane L k)
    (m : (par ∩ L).card ≤ 3) (r : (lookup i j l).testBit k = true) :
    (par ∩ L,({i,j} : Block)) ∈ tables3 := by
  induction l with
  | nil => simp [lookup] at r
  | cons t l ih =>
    rw [lookup] at r
    have next := ih (List.Subset.trans (List.subset_cons_of_subset t (List.Subset.refl _)) s)
    split at r
    next h =>
      rw [Nat.testBit_or,Bool.or_eq_true] at r
      rcases r with hit|u
      · have z := s (List.mem_cons_self ..)
        have good := validIndex t z
        have sub : (recordCase t).1 ⊆ par ∩ L := cube_sub b hit (table_sub t z)
        have eq := eq_of_subset_of_card_le sub (m.trans (tables3_size _ good).1.ge)
        have d : (recordCase t).2 = {i,j} := by
          rcases h with h|h <;> simp [recordCase,h.1,h.2,pair_comm]
        rwa [← eq,← d,Prod.mk.eta]
      · exact next u
    next => exact next r

lemma trisAt {E : ℕ → ℕ → ℕ} (pr : r ∈ pairs)
    (a : (E i j).testBit k = true) (c : (E i r).testBit k = true)
    (d : (E j r).testBit k = true) : (tris E i j).testBit k = true := by
  have ne : E i j ≠ 0 := by
    intro h
    simp [h] at a
  rw [tris,ite_eq_right ne,Nat.testBit_and,Bool.and_eq_true,joinAt]
  refine ⟨a,r,?_,?_⟩
  · have h := mem_Ico.mp pr
    exact List.mem_map.mpr ⟨r-28,List.mem_range.mpr (by omega),by omega⟩
  · rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨c,d⟩

lemma peel (l : Lane L k) {v w : ℕ} (h : v &&& invert w = 0)
    (p : v.testBit k = true) : w.testBit k = true := by
  by_contra n
  have t : (v &&& invert w).testBit k = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,l.neg]
    exact ⟨p,n⟩
  simp [h] at t

end Wide

end TapeRigidity.JD04
end

end

/- Exhaust -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}


structure Complete (D : ℕ → ℕ → ℕ) : Prop where
  rows : ∀ i ∈ pairs, Correct D i
  edges : ∀ i ∈ pairs, ∀ j ∈ pairs, validEdges D i j = true

variable {D : ℕ → ℕ → ℕ}

lemma Complete.info (c : Complete D) (mi : Miss L H i) (mj : Miss L H j) :
    (coldPair D i j &&& invert (lookup i j indexList) = 0 ∧
      tris (coldPair D) i j = 0) ∧
      tris (edge D) i j &&& invert (exceptional i) = 0 := by
  simpa only [validEdges,Bool.and_eq_true,beq_iff_eq] using
    c.edges _ (broken_pair mi.1) _ (broken_pair mj.1)

lemma Complete.pair (c : Complete D) (b : SmallBand f L H k) (w : ¬ FreeWide L H)
    (mi : Miss L H i) (mj : Miss L H j) (ne : i ≠ j) :
    (coldPair D i j).testBit k = true :=
  mi.coldEdge mj ne b w (c.rows _ (broken_pair mi.1)) (c.rows _ (broken_pair mj.1))

lemma Complete.coldBound (c : Complete D) (b : SmallBand f L H k) (w : ¬ FreeWide L H) :
    (failures L H).card ≤ 2 := by
  by_contra! a
  obtain ⟨i,hi,j,hj,r,hr,ij,ir,jr⟩ := two_lt_card.mp a
  have mi := mem_failures.mp hi
  have mj := mem_failures.mp hj
  have mr := mem_failures.mp hr
  have h := trisAt (broken_pair mr.1) (c.pair b w mi mj ij)
    (c.pair b w mi mr ir) (c.pair b w mj mr jr)
  simp [(c.info mi mj).1.2] at h

lemma Complete.hotBound (c : Complete D) (b : SmallBand f L H k) (w : FreeWide L H)
    (mi : Miss L H i) (mj : Miss L H j) (mr : Miss L H r)
    (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) :
    i ∈ ({37,42,74} : Block) ∧ par ∩ L = {2,8,22} := by
  have ci := c.rows _ (broken_pair mi.1)
  have cj := c.rows _ (broken_pair mj.1)
  have cr := c.rows _ (broken_pair mr.1)
  have h := trisAt (broken_pair mr.1) (mi.edgeAt mj ij b w ci cj)
    (mi.edgeAt mr ir b w ci cr) (mj.edgeAt mr jr b w cj cr)
  have e := peel b.index (c.info mi mj).2 h
  rw [exceptional] at e
  split at e
  next q =>
    have d := cube_sub b.index e (by decide)
    have size : ({2,8,22} : Block).card = 3 := by decide
    exact ⟨by simpa using q,(eq_of_subset_of_card_le d (b.hi.trans size.ge)).symm⟩
  next => simp at e

lemma Complete.reduction (c : Complete D) (g : State f L H)
    (lo : 2 ≤ (par ∩ L).card) (hi : (par ∩ L).card ≤ 3) :
    ∃ x ∈ tables3, BadCase L H x := by
  obtain ⟨_,su,_,br,_,_⟩ := manySplit g lo
  obtain ⟨k,l,two,three,_⟩ := indexOf lo (by omega)
  have b : SmallBand f L H k := ⟨g,su,br,l,lo,hi,by omega,two⟩
  obtain ⟨a,d⟩ := count_failures g lo
  by_cases w : FreeWide L H
  · have n := d w
    have count : 3 ≤ (failures L H).card := by omega
    have h : ∀ i ∈ failures L H, i ∈ ({37,42,74} : Block) ∧ par ∩ L = {2,8,22} := by
      intro i ei
      have size := card_erase_of_mem ei
      obtain ⟨j,ej,r,er,jr⟩ := one_lt_card.mp (show 1 < ((failures L H).erase i).card by omega)
      obtain ⟨ji,mj⟩ := mem_erase.mp ej
      obtain ⟨ri,mr⟩ := mem_erase.mp er
      exact c.hotBound b w (mem_failures.mp ei) (mem_failures.mp mj) (mem_failures.mp mr)
        ji.symm ri.symm jr
    have exactF := eq_of_subset_of_card_le (show failures L H ⊆ ({37,42,74} : Block)
      from fun i u => (h i u).1) ((show ({37,42,74} : Block).card ≤ 3 by decide).trans count)
    have mem : (({2,8,22},{37,42,74}) : Block × Block) ∈ tables3 := by decide +kernel
    exact ⟨_,mem,(h 37 (by rw [exactF];decide)).2,exactF,fun _ => w⟩
  · have m := c.coldBound b w
    obtain ⟨i,j,ne,h⟩ := card_eq_two.mp (show (failures L H).card = 2 by omega)
    have mi : Miss L H i := mem_failures.mp (by rw [h];simp)
    have mj : Miss L H j := mem_failures.mp (by rw [h];simp)
    have e := peel b.index (c.info mi mj).1.1 (c.pair b w mi mj ne)
    have u := lookup_sound (List.Subset.refl _) l hi e
    refine ⟨_,u,rfl,h,?_⟩
    change ({i,j} : Block).card = 3 → _
    rw [← h]
    exact fun z => by omega

end Wide

end TapeRigidity.JD04
end

end

/- RegTriples -/
section

/- With three missing parents, at most one further exceptional owner
   is possible. Two retained mate owners therefore supply a regular
   local cut. The two small configurations below use only the locations
   of the cuts that must split each missing gap. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Wide

variable {f : ℕ → ℕ} {L T F U V W : Block} {H : Family} {i j p q : ℕ}

lemma twoRetained (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : F ⊆ broken L) (sing : ∀ i ∈ F, mate i ∉ L)
    (bad : ∀ i ∈ F, ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (m : (par ∩ L).card = 3)
    (ex : ∃ i ∈ F, ∃ j ∈ F, owner (mate i) ∉ L ∧ owner (mate j) ∉ L ∧
      owner (mate i) ≠ owner (mate j))
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ p ∈ par, ¬ W ⊆ row p)
    (ctrl : Controlled L W) : False := by
  obtain ⟨i,hi,j,hj,ni,nj,ne⟩ := ex
  rcases Reg.regularOwner g m.ge nj ni ne with h|h
  · exact Reg.noWide g su br (sub hj) (sing _ hj) nj h (bad _ hj) w nw wide ctrl
  · exact Reg.noWide g su br (sub hi) (sing _ hi) ni h (bad _ hi) w nw wide ctrl

lemma twoFailures (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : F ⊆ failures L H) (m : (par ∩ L).card = 3)
    (ex : ∃ i ∈ F, ∃ j ∈ F, owner (mate i) ∉ L ∧ owner (mate j) ∉ L ∧
      owner (mate i) ≠ owner (mate j))
    (fw : FreeWide L H) : False := by
  obtain ⟨W,w,nw,wide,ctrl⟩ := fw
  exact twoRetained g su br (sub.trans failures_sub)
    (fun _ h => (mem_failures.mp (sub h)).2.1)
    (fun _ h => (mem_failures.mp (sub h)).2.2) m ex w nw wide ctrl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma nearTable : ∀ i ∈ pairs,
    (Matching.near i = 8 → i = 52 ∨ i = 72) ∧
    (Matching.near i = 20 → i = 43 ∨ i = 56) ∧
    (Matching.near i = 21 → i = 37 ∨ i = 78) ∧
    (Matching.near i = 22 → i = 38 ∨ i = 79) := by decide +kernel

lemma no_2822 (e : par ∩ L = {2,8,22}) (b74 : 74 ∈ broken L)
    (sub : T ⊆ broken L) (sup : ∀ p ∈ par ∩ L, Matching.Supplies L T H p) : False := by
  have l2 : 2 ∈ L := (mem_inter.mp (show 2 ∈ par ∩ L by rw [e];decide)).2
  obtain ⟨i,hi,ei,_⟩ := sup 8 (by rw [e]; decide)
  obtain ⟨j,hj,ej,_⟩ := sup 22 (by rw [e]; decide)
  have bi := sub hi
  have bj := sub hj
  rcases (nearTable _ (broken_pair bi)).1 ei with rfl|rfl
  · rcases (nearTable _ (broken_pair bj)).2.2.2 ej with rfl|rfl
    · exact intact (broken_base bj) ((show base 38 = 2 by decide).symm ▸ l2)
    · exact untouched (broken_base bi) (show owner 79 = base 52 by decide) (broken_lost bj)
  · exact untouched (broken_base b74) (show owner 72 = base 74 by decide) (broken_lost bi)

lemma oneTouched (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (a : Miss L H i) (b : Miss L H j)
    (ne : owner (mate i) ≠ owner (mate j)) :
    owner (mate i) ∈ touched L ∨ owner (mate j) ∈ touched L := by
  by_contra! none
  have ci : owner (mate i) ∈ clean L := mem_sdiff.mpr ⟨own _,none.1⟩
  have cj : owner (mate j) ∈ clean L := mem_sdiff.mpr ⟨own _,none.2⟩
  obtain ⟨U,u,nu,lu,cu⟩ := Reg.extra g su br a.1 a.2.1 (intact ci)
    (fun _ l h => (untouched ci h l).elim) a.2.2
  obtain ⟨V,v,nv,lv,cv⟩ := Reg.extra g su br b.1 b.2.1 (intact cj)
    (fun _ l h => (untouched cj h l).elim) b.2.2
  exact ne (Reg.unique g u nu lu cu v nv lv cv (own _))

set_option maxRecDepth 4096 in
lemma eleven : ∀ a ∈ ({24,16} : Block), ∀ b ∈ ({15,0} : Block), ∀ c ∈ ({7,19} : Block),
    ({a,b,c,1,8,12,18,20,21,22,27} : Block).card = 11 := by decide +kernel

lemma clean_82021 (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (e : par ∩ L = {8,20,21}) (a : Miss L H 57) (b : Miss L H 83)
    (sub : T ⊆ broken L) (sup : ∀ p ∈ par ∩ L, Matching.Supplies L T H p) :
    base 77 ∈ clean L ∨ base 76 ∈ clean L := by
  obtain ⟨i,hi,ei,_⟩ := sup 8 (by rw [e]; decide)
  obtain ⟨j,hj,ej,_⟩ := sup 20 (by rw [e]; decide)
  obtain ⟨k,hk,ek,_⟩ := sup 21 (by rw [e]; decide)
  have bi := sub hi
  have bj := sub hj
  have bk := sub hk
  have h1 : 1 ∈ touched L := by
    rw [← show owner 57 = 1 by decide]
    exact mem_image_of_mem owner (broken_lost a.1)
  have h27 : 27 ∈ touched L := by
    rw [← show owner 83 = 27 by decide]
    exact mem_image_of_mem owner (broken_lost b.1)
  have h22 : 22 ∈ touched L := by
    rcases (nearTable _ (broken_pair bk)).2.2.1 ek with rfl|rfl
    · exact (untouched (broken_base bk) (show owner 57 = base 37 by decide)
        (broken_lost a.1)).elim
    · rw [← show owner 78 = 22 by decide]
      exact mem_image_of_mem owner (broken_lost bk)
  have a8 : owner i ∈ ({24,16} : Block) := by
    rcases (nearTable _ (broken_pair bi)).1 ei with rfl|rfl <;> decide
  have a20 : owner j ∈ ({15,0} : Block) := by
    rcases (nearTable _ (broken_pair bj)).2.1 ej with rfl|rfl <;> decide
  have q := oneTouched g su br a b (by decide)
  have qc : ∃ c ∈ ({7,19} : Block), c ∈ touched L := by
    rcases q with m|m
    · exact ⟨owner (mate 57),by decide,m⟩
    · exact ⟨owner (mate 83),by decide,m⟩
  obtain ⟨c,hc,ct⟩ := qc
  have lost {s} (h : s ∈ ({8,20,21} : Block)) : s ∈ touched L := by
    obtain ⟨hp,l⟩ := mem_inter.mp (e.symm ▸ h : s ∈ par ∩ L)
    exact mem_image.mpr ⟨s,l,own_par hp⟩
  rw [show base 77 = 12 by decide,show base 76 = 18 by decide]
  by_contra! no
  have h12 : 12 ∈ touched L := by
    by_contra n
    exact no.1 (mem_sdiff.mpr ⟨by decide,n⟩)
  have h18 : 18 ∈ touched L := by
    by_contra n
    exact no.2 (mem_sdiff.mpr ⟨by decide,n⟩)
  have many : ({owner i,owner j,c,1,8,12,18,20,21,22,27} : Block) ⊆ touched L := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image_of_mem owner (broken_lost bi),mem_image_of_mem owner (broken_lost bj),ct,h1,
      lost (by decide),h12,h18,lost (by decide),lost (by decide),h22,h27⟩
  have n := (card_le_card many).trans (card_image_le.trans g.ten)
  rw [eleven _ a8 _ a20 _ hc] at n
  omega

end TapeRigidity.JD04.Wide
end

end

/- SupplyTables -/
section

/- At the critical failure counts the local cuts use every gap.
   Three failures additionally force a controlled wide cut. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Wide

variable {f : ℕ → ℕ} {L : Block} {H : Family} {x : Block × Block}

lemma suppliesAll (g : State f L H) (lo : 2 ≤ (par ∩ L).card)
    (tight : (par ∩ L).card + (failures L H).card ≤ 5 ∨
      (par ∩ L).card + (failures L H).card ≤ 6 ∧ FreeWide L H) :
    ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p := by
  obtain ⟨_,su,_,br,_,many⟩ := manySplit g lo
  have c := card_sdiff_add_card_eq_card (failures_sub (L := L) (H := H))
  have closed : ∀ i ∈ broken L \ failures L H, mate i ∈ L → mate i ∈ broken L \ failures L H := by
    intro i hi lm
    have bi := (mem_sdiff.mp hi).1
    refine mem_sdiff.mpr ⟨Hybrid.mateBroken bi lm,?_⟩
    intro h
    apply (mem_failures.mp h).2.1
    rw [mate2 (broken_pair bi)]
    exact broken_lost bi
  intro p hp
  obtain ⟨pm,lp⟩ := mem_inter.mp hp
  rcases tight with k|⟨k,W,w,nw,wide,ctrl⟩
  · exact Matching.regular g su br sdiff_subset local_of_rest closed (by omega) pm lp
  · exact Matching.withWide g su br sdiff_subset local_of_rest closed (by omega) w nw wide ctrl pm lp

lemma tableSupplies (g : State f L H) (hx : x ∈ tables3) (bad : BadCase L H x) :
    ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p := by
  obtain ⟨p,f,c⟩ := bad
  obtain ⟨m,b⟩ := tables3_size _ hx
  apply suppliesAll g
  · rw [p,m]
    decide
  rw [p,m,f]
  rcases b with b|b
  · exact .inl (by omega)
  · exact .inr ⟨by omega,c b⟩

lemma matchPair (g : State f L H) (mem : x ∈ tables3) (bad : BadCase L H x)
    (_pair : x.2.card = 2) :
    ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p :=
  tableSupplies g mem bad

lemma uncontrolledPair (g : State f L H) (mem : x ∈ tables3) (bad : BadCase L H x)
    (pair : x.2.card = 2) :
    ∀ U ∈ H, Fresh L U → (∀ p ∈ par, ¬ U ⊆ row p) → ¬ Controlled L U := by
  obtain ⟨p,f,_⟩ := bad
  have m := (tables3_size _ mem).1
  intro U u nu wide ctrl
  have lo : 2 ≤ (par ∩ L).card := by rw [p,m];decide
  have h := (count_failures g lo).2 ⟨U,u,nu,wide,ctrl⟩
  rw [p,m,f,pair] at h
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
lemma tripleTest : ∀ y ∈ tables3, y.2.card = 3 →
    (y.1 = {2,8,22} ∧ 74 ∈ y.2) ∨
    ∃ i ∈ y.2, ∃ j ∈ y.2, owner (mate i) ∉ y.1 ∧ owner (mate j) ∉ y.1 ∧
      owner (mate i) ≠ owner (mate j) := by decide +kernel

lemma noTriple (g : State f L H) (mem : x ∈ tables3) (bad : BadCase L H x)
    (triple : x.2.card = 3) : False := by
  have m : (par ∩ L).card = 3 := by rw [bad.1];exact (tables3_size _ mem).1
  have lo : 2 ≤ (par ∩ L).card := by omega
  obtain ⟨_,su,_,br,_⟩ := manySplit g lo
  have sub : x.2 ⊆ failures L H := bad.2.1.symm.subset
  rcases tripleTest _ mem triple with ⟨e,h⟩|⟨i,hi,j,hj,ni,nj,n⟩
  · exact no_2822 (bad.1.trans e) (failures_sub (sub h)) sdiff_subset (tableSupplies g mem bad)
  · apply twoFailures g su br sub m _ (bad.2.2 triple)
    refine ⟨i,hi,j,hj,?_,?_,n⟩
    · exact fun h => ni (bad.1 ▸ mem_inter.mpr ⟨own _,h⟩)
    · exact fun h => nj (bad.1 ▸ mem_inter.mpr ⟨own _,h⟩)

end TapeRigidity.JD04.Wide
end

end

/- ScalarCases -/
section

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide

namespace Scalar

def ordinaryCases : List ((Block × Block) × Script) := [
  (({0,1,5},{70,77}),⟨70,true,29,∅,[[21,25],[]]⟩),
  (({0,1,15},{50,70}),⟨70,false,28,∅,[[5,22],[23]]⟩),
  (({0,8,20},{35,83}),⟨35,false,28,∅,[[23],[13,24]]⟩),
  (({0,8,20},{43,83}),⟨43,false,36,∅,[[14,21,24]]⟩),
  (({0,13,19},{62,63}),⟨63,false,69,∅,[[8,12,22]]⟩),
  (({0,20,21},{43,83}),⟨43,false,48,∅,[[14,24]]⟩),
  (({1,6,17},{71,78}),⟨71,true,73,∅,[[22],[]]⟩),
  (({1,7,20},{36,83}),⟨83,true,63,∅,[[10,13,24],[]]⟩),
  (({1,7,20},{56,64}),⟨64,false,63,∅,[[9,13,23]]⟩),
  (({1,7,20},{56,83}),⟨56,false,76,∅,[[12,19,22],[]]⟩),
  (({1,7,27},{36,48}),⟨48,false,35,∅,[[15,22,26],[]]⟩),
  (({2,3,8},{37,76}),⟨76,false,31,∅,[[7,25],[22]]⟩),
  (({2,3,8},{76,81}),⟨76,false,31,∅,[[7,25],[22]]⟩),
  (({2,7,8},{37,82}),⟨82,true,63,∅,[[5,9,16,23]]⟩),
  (({2,7,8},{45,82}),⟨45,false,36,∅,[[5,12,16,19,23]]⟩),
  (({2,7,20},{56,83}),⟨56,false,76,∅,[[12,19,22],[]]⟩),
  (({2,8,20},{37,83}),⟨83,true,64,∅,[[13,24],[9]]⟩),
  (({2,8,21},{37,42}),⟨42,false,36,∅,[[16,23,27],[]]⟩),
  (({2,8,22},{37,76}),⟨76,true,64,∅,[[13,24],[9]]⟩),
  (({3,4,8},{76,82}),⟨76,true,64,∅,[[6,13,24]]⟩),
  (({3,5,6},{48,82}),⟨48,true,33,∅,[[24,27],[23]]⟩),
  (({3,5,6},{77,82}),⟨77,true,34,∅,[[0,7,11,25]]⟩),
  (({3,5,14},{75,82}),⟨75,true,70,∅,[[23,26],[]]⟩),
  (({3,8,9},{38,76}),⟨76,true,64,∅,[[10,13,17,24]]⟩),
  (({3,8,18},{53,66}),⟨53,true,31,∅,[[1,15,22],[21]]⟩),
  (({3,9,15},{58,66}),⟨66,false,65,∅,[[8,11,25]]⟩),
  (({3,9,22},{38,43}),⟨43,false,37,∅,[[0,24],[]]⟩),
  (({4,5,6},{47,48}),⟨47,true,34,∅,[[12,23,26],[]]⟩),
  (({4,5,6},{47,77}),⟨77,true,34,∅,[[0,7,11,25]]⟩),
  (({5,6,14},{48,83}),⟨48,true,33,∅,[[13,24,27],[9]]⟩),
  (({5,6,14},{77,83}),⟨77,true,34,∅,[[7,18,25],[]]⟩),
  (({5,6,18},{47,48}),⟨47,false,33,∅,[[4,7,21,25]]⟩),
  (({5,6,18},{47,77}),⟨77,true,34,∅,[[0,7,25]]⟩),
  (({5,11,12},{74,81}),⟨74,false,39,∅,[[19,23,26],[20]]⟩),
  (({5,11,23},{40,74}),⟨74,true,33,∅,[[4,22,25],[]]⟩),
  (({5,20,21},{35,55}),⟨35,false,33,∅,[[9,13,48,27]]⟩),
  (({5,20,21},{35,83}),⟨35,false,33,∅,[[9,13,48,27]]⟩),
  (({5,20,21},{63,83}),⟨63,true,48,∅,[[0,161,25],[]]⟩),
  (({6,12,18},{61,69}),⟨69,false,68,∅,[[0,4,7,21]]⟩),
  (({7,8,20},{56,83}),⟨56,false,76,∅,[[12,19,22],[23]]⟩),
  (({7,15,20},{56,83}),⟨56,false,76,∅,[[12,19,22],[]]⟩),
  (({7,20,23},{56,83}),⟨56,true,79,∅,[[11,18,21]]⟩),
  (({10,20,21},{79,83}),⟨79,false,48,∅,[[14,24],[]]⟩),
  (({15,20,21},{56,83}),⟨56,false,76,∅,[[1,12],[]]⟩),
  (({19,20,21},{62,83}),⟨62,false,75,∅,[[11,14,18],[]]⟩),
  (({20,21,24},{79,83}),⟨79,false,48,∅,[[14,17],[]]⟩)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem ordinary_check : ∀ z ∈ ordinaryCases, valid z.1.1 z.1.2 z.2 ∧ z.2.free = ∅ := by
  decide +kernel

def arm77 : Script := ⟨57,false,77,{20},[[13,23],[]]⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem arm77_check : valid {8,20,21} {57,83} arm77 := by decide +kernel

def arm76 : Script := ⟨83,false,76,{8},[[0,7,14,25]]⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem arm76_check : valid {8,20,21} {57,83} arm76 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
lemma classify : ∀ x ∈ tables3, x.2.card = 2 →
    (x.1 = {2,8,22} ∧ 74 ∈ x.2) ∨ (x.1 = {8,20,21} ∧ x.2 = {57,83}) ∨
    ∃ z ∈ ordinaryCases, z.1 = x := by decide +kernel

end Scalar

variable {f : ℕ → ℕ} {L : Block} {H : Family}

theorem finalThree (g : State f L H) (q : ∃ x ∈ tables3, BadCase L H x) : False := by
  obtain ⟨x,mem,bad⟩ := q
  obtain ⟨m,pair|triple⟩ := tables3_size x mem
  case inr => exact noTriple g mem bad triple
  have lo : 2 ≤ (par ∩ L).card := by rw [bad.1,m];decide
  obtain ⟨_,su,_,br,_⟩ := manySplit g lo
  have sup := matchPair g mem bad pair
  have no : ¬ FreeWide L H := by
    rintro ⟨U,u,n,w,c⟩
    exact uncontrolledPair g mem bad pair _ u n w c
  have sub : x.2 ⊆ failures L H := bad.2.1.symm.subset
  rcases Scalar.classify _ mem pair with ⟨k,h⟩|⟨k,r⟩|⟨z,h,e⟩
  · exact no_2822 (bad.1.trans k) (failures_sub (sub h)) sdiff_subset sup
  · have ek := bad.1.trans k
    have ef := bad.2.1.trans r
    have a : Miss L H 57 := mem_failures.mp (by rw [ef];decide)
    have b : Miss L H 83 := mem_failures.mp (by rw [ef];decide)
    rcases clean_82021 g su br ek a b sdiff_subset sup with t|t
    · exact no (Scalar.checked g su br ek ef sup Scalar.arm77_check (fun _ => t))
    · exact no (Scalar.checked g su br ek ef sup Scalar.arm76_check (fun _ => t))
  · obtain ⟨valid,em⟩ := Scalar.ordinary_check _ h
    subst x
    apply no
    refine Scalar.checked g su br bad.1 bad.2.1 sup valid ?_
    rw [em]
    simp

end TapeRigidity.JD04.Wide
end

end

/- SmallEnd -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 120000000 in
theorem archive_check : ∀ i ∈ pairs, ∀ j ∈ pairs, validEdges archive i j = true := by
  decide +kernel

theorem smallBandFalse (g : State f L H)
    (lo : 2 ≤ (par ∩ L).card) (hi : (par ∩ L).card ≤ 3) : False := by
  have c : Complete archive := ⟨archive_eq,archive_check⟩
  exact finalThree g (c.reduction g lo hi)

end Wide

end TapeRigidity.JD04
end

end
