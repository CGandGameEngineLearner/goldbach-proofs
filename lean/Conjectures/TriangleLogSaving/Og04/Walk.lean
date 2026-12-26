import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.Certified
import Conjectures.TriangleLogSaving.Og04.FourPlan
import Conjectures.TriangleLogSaving.Og04.Graph

/- Specialization of JD04, Walk (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide
open FourPlan
variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {p q i j k : ℕ}
  {s t : Bool} {D : ℕ → ℕ → ℕ}

lemma Miss.pickQuiet_tests (a : Miss L H i) (g : TestState f L H) (c : Core f L) (l : Lane L k)
    (hi : 3654 ≤ k) (qi : owner (mate i) ∈ L) (ni : ¬ (bothHazard i).testBit k = true)
    (vi : Verified D i) :
    (owesZero D i).testBit k = true ∧ ∃ s U, QuietSide L H k i s U := by
  have h := a.hazards_tests g c l vi
  have z := a.live4At c l hi qi
  constructor
  · rw [owesZero,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,l.neg,
      vi 35 (by decide)]
    exact ⟨⟨z,h.1⟩,ni⟩
  obtain ⟨U,V,u,v,_⟩ := a.tags_tests g c.su
  have hj := h.1
  rw [vi 34 (by decide),show dataAt i 34 = anyHazard i by rfl,anyHazard,
    Nat.testBit_or,Bool.or_eq_true] at hj
  rw [bothHazard,Nat.testBit_and,Bool.and_eq_true] at ni
  by_cases b : (hazard i false).testBit k = true
  · have n := fun e => ni ⟨b,e⟩
    refine ⟨true,V,v,?_,v.zero_tests g c a l n⟩
    rw [zeroSide,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,l.neg]
    exact ⟨⟨z,b⟩,n⟩
  · refine ⟨false,U,u,?_,u.zero_tests g c a l b⟩
    rw [zeroSide,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,l.neg]
    exact ⟨⟨z,hj.resolve_left b⟩,b⟩

lemma QuietSide.outside_tests (a : QuietSide L H k i s U) (g : TestState f L H) (c : Core f L)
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
  exact fun x => a.toTagged.clear_tests g c.su l _ x z

lemma QuietSide.extra_tests (a : QuietSide L H k i s U) (g : TestState f L H) (c : Core f L)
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
    · exact a.toTagged.clear_tests g c.su l x (sub (List.mem_toFinset.mpr hx)) e
  have z : (badRows i).testBit k = true := by
    rw [badRows,Nat.testBit_or,Bool.or_eq_true]
    cases s
    · exact .inl bit
    · exact .inr bit
  rw [v.2] at z
  simp at z

lemma QuietSide.neighbor_tests (a : QuietSide L H k i s U) (b : QuietSide L H k j t U)
    (g : TestState f L H) (c : Core f L) (l : Lane L k) (v : ProbeVerified D i)
    (jmiss : Miss L H j) (apartIJ : apart i j)
    (e : face pts U (pivot i) = face pts U (pivot j)) :
    anchorIndex j t = extraRow i s := by
  have pj := broken_pair jmiss.1
  obtain ⟨kb,kp⟩ := jmiss.keep c.su
  have sub := b.pos
  rw [anchorRow pj,← e] at sub
  refine a.extra_tests g c l v (anchorPar pj t) (anchorKept kb kp t) ?_ ?_ sub
  · cases t
    · exact apartIJ.2.2.2.symm
    · exact apartIJ.2.2.1.symm
  · cases t
    · exact apartIJ.2.1.symm
    · exact apartIJ.1.symm

lemma QuietSide.align_tests (a : QuietSide L H k i s U) (b : QuietSide L H k j t U)
    (g : TestState f L H) (c : Core f L) (l : Lane L k)
    (pi : ProbeVerified D i) (pj : ProbeVerified D j)
    (h : (sharedProbe D i j).testBit k = true) :
    face pts U (pivot i) = face pts U (pivot j) := by
  rw [sharedProbe,joinAt] at h
  obtain ⟨q,hq,x⟩ := h
  rw [Nat.testBit_and,Bool.and_eq_true] at x
  have m := a.outside_tests g c l pi (List.mem_range.mp hq) x.1
  have n := b.outside_tests g c l pj (List.mem_range.mp hq) x.2
  rcases face_eq U (pivot i) with e|e <;> rcases face_eq U (pivot j) with d|d
  · exact e.trans d.symm
  · rw [e] at m
    rw [d] at n
    exact (n (mem_sdiff.mpr ⟨probe4_mem q,m⟩)).elim
  · rw [e] at m
    rw [d] at n
    exact (m (mem_sdiff.mpr ⟨probe4_mem q,n⟩)).elim
  · exact e.trans d.symm

lemma Miss.exceptional_lt_tests (a : Miss L H i) (b : Miss L H j) (g : TestState f L H)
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
  obtain ⟨ei,s,U,u⟩ := a.pickQuiet_tests g c l hi qi ni vi
  obtain ⟨ej,t,V,v⟩ := b.pickQuiet_tests g c l hi qj nj vj
  have eq := uniqueGapModulo_tests (Z := ∅) g c.m.le (by simp) (by simp) u.mem v.mem u.fresh v.fresh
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
  have e := u.align_tests v g c l pi pj h
  exact no (reciprocal i li j lj lt ap s t (u.neighbor_tests v g c l pi b ap e)
    (v.neighbor_tests u g c l pj a bp e.symm))

end TapeRigidity.JD04.Wide
end
end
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

structure TestSetting (f : ℕ → ℕ) (L : Block) (H : Family) (S : Finset Alt)
    (M : ℕ → ℕ → ℕ) (k : ℕ) : Prop where
  g : TestState f L H
  c : Core f L
  s : Plan L H S
  l : Lane L k
  large : 3654 ≤ k
  cert : ∀ i ∈ pairs, Certified M i
  probes : ProbePairs M

lemma seeds_on_tests (w : TestSetting f L H S M k) (v : key S (par ∩ L) n)
    (cost : t = true ↔ LocalCost L H) :
    (seeds M k (column k) t).testBit n = true := by
  have va := v.valid w.s
  have b := broad_on v.1 (column_eq w.l) inter_subset_left va.shape
  have y : (carriers M k t).testBit n = true := by
    by_cases h : 336 ≤ n
    · rw [carrier_bit v.1 h]
      have m := v.failed w.s h
      have z := m.hazards_tests w.g w.c w.l (w.cert _ (broken_pair m.1)).1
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

lemma step_on_tests (ctx : TestSetting f L H S M k) (v : key S (par ∩ L) n)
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
