import Mathlib
import Conjectures.SampleCompression.LocalTraceThreshold.Decoder

namespace PairMarks

open Finset
open scoped Classical

variable {R X : Type} {A B C : Set R}

/-- A certificate for the third literal whenever a row matches the triple. -/
private def Ready (A B C : Set R) : Prop :=
  (∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C) → Safe A B C

private theorem Ready.swap (p : Ready A B C) : Ready B A C := by
  rintro ⟨r,b,a,c⟩
  exact (p ⟨r,a,b,c⟩).swap

private theorem Ready.forced (sub : A ∩ B ⊆ C) : Ready A B C := by
  intro meet
  refine ⟨⟨meet,fun _ _ _ h => ⟨h.1,sub h⟩,
    fun _ _ _ h => ⟨h.1,sub ⟨h.2,h.1⟩⟩⟩,?_⟩
  intro seven
  obtain ⟨r,a,b,c⟩ := seven.1.row110
  exact c (sub ⟨a,b⟩)

/-- If two keys fail on a triangle, the third forces the remaining bit.
The two seven-word exceptions cannot occur on the same face. -/
private theorem two_failures (p : ¬ Ready A B C) (q : ¬ Ready A C B) :
    B ∩ C ⊆ A := by
  by_contra missing
  apply p
  intro meet
  refine ⟨⟨meet,fun _ sub => (q (.forced fun _ h => (sub h).2)).elim,
    fun _ sub => (missing fun _ h => (sub h).2).elim⟩,?_⟩
  intro s
  apply q
  intro meet'
  refine ⟨⟨meet',fun _ sub => (p (.forced fun _ h => (sub h).2)).elim,
    fun _ sub => (missing fun _ h => (sub ⟨h.2,h.1⟩).2).elim⟩,?_⟩
  intro t
  obtain ⟨r,a,b,c⟩ := s.1.row010
  exact t.1.opposite a c b

/-- A pair passing both of its faces exists for any four supports.
The proof only uses forced bits and the implication from two failures. -/
private theorem ready_four (F : X → Set R) (S : Finset X) (four : S.card = 4) :
    ∃ i j k l, S = {i,j,k,l} ∧ Ready (F i) (F j) (F k) ∧ Ready (F i) (F j) (F l) := by
  by_contra no
  have bad (a b c d : X) (e : S = {a,b,c,d}) :
      Ready (F a) (F b) (F c) → ¬ Ready (F a) (F b) (F d) :=
    fun p q => no ⟨a,b,c,d,e,p,q⟩
  -- If ab forces c, the opposite pair cd must pass at a (and by symmetry at b).
  have across (a b c d : X) (e : S = {a,b,c,d}) (m : F a ∩ F b ⊆ F c) :
      Ready (F c) (F d) (F a) := by
    have ab := bad a b c d e (.forced m)
    have adb : Ready (F a) (F d) (F b) := by
      by_contra lost
      have bd := two_failures ab lost
      exact bad b d a c (by simpa only [← insert_empty, insert_comm] using e)
        (.forced bd) (.forced fun _ h => m ⟨bd h,h.1⟩)
    have ad := bad a d b c (by simpa only [← insert_empty, insert_comm] using e) adb
    by_contra lost
    have ac := two_failures (A := F d) (B := F a) (C := F c)
      (fun h => ad h.swap) (fun h => lost h.swap)
    exact ab (.forced fun _ h => ac ⟨h.1,m h⟩)
  -- Two failures on a face would therefore solve both faces of the opposite pair.
  have rotate (a b c d : X) (e : S = {a,b,c,d}) (p : ¬ Ready (F a) (F b) (F c)) :
      Ready (F a) (F c) (F b) := by
    by_contra q
    exact bad a d b c (by simpa only [← insert_empty, insert_comm] using e)
      (across b c a d (by simpa only [← insert_empty, insert_comm] using e) (two_failures p q))
      (across c b a d (by simpa only [← insert_empty, insert_comm] using e) (two_failures q p))
  -- A single failure propagates to two faces, certifying the opposite pair.
  have impossible (a b c d : X) (e : S = {a,b,c,d}) (p : ¬ Ready (F a) (F b) (F c)) :
      False := by
    have ac := bad a c b d (by simpa only [← insert_empty, insert_comm] using e)
      (rotate a b c d e p)
    have bc := bad b c a d (by simpa only [← insert_empty, insert_comm] using e)
      (rotate b a c d (by simpa only [← insert_empty, insert_comm] using e) (fun h => p h.swap))
    exact bad c d a b (by simpa only [← insert_empty, insert_comm] using e)
      (rotate c a d b (by simpa only [← insert_empty, insert_comm] using e) (fun h => ac h.swap))
      (rotate c b d a (by simpa only [← insert_empty, insert_comm] using e) (fun h => bc h.swap))
  obtain ⟨a,b,c,d,_,_,_,_,_,_,e⟩ := card_eq_four.mp four
  exact impossible a b c d e fun p =>
    impossible a b d c (by simpa only [← insert_empty, insert_comm] using e) (bad a b c d e p)

theorem uniform_full_four {H : Set (X → Bool)} (vc : DimensionTwo H)
    (S : Finset X) (h : X → Bool) (four : S.card = 4)
    (clique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Adj H i j)
    (fits : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (h i,h j,h k) ∈ Views H i j k) :
    Hit universal H S h := by
  let F : X → Set H := fun i => supp H (i,h i)
  obtain ⟨i,j,k,l,e,rk,rl⟩ := ready_four F S four
  have ne : i ≠ j := by
    rintro rfl
    rw [e,insert_idem] at four
    exact Nat.not_succ_le_self 3 (four.symm.le.trans card_le_three)
  have hi : i ∈ S := by simp [e]
  have hj : j ∈ S := by simp [e]
  have apart {a b : X} (adj : Adj H a b) : ¬ F a ⊆ F b := by
    obtain ⟨r,hr,ra,rb⟩ := adj (h a) (!(h b))
    intro sub
    have eq : r b = h b := sub (a := ⟨r,hr⟩) ra
    simp [rb] at eq
  have adj := clique i hi j hj ne
  have edge : Edge (F i) (F j) := by
    obtain ⟨r,hr,ri,rj⟩ := adj (!(h i)) (!(h j))
    exact ⟨fun eq => apart adj eq.subset,⟨r,hr⟩,
      show r i ≠ h i by simp [ri],show r j ≠ h j by simp [rj]⟩
  refine ⟨i,hi,j,hj,ne,?_⟩
  intro t ht
  obtain ⟨r,hr,eq⟩ := fits i hi j hj t ht
  simp only [Prod.mk.injEq] at eq
  have ready : Ready (F i) (F j) (F t) := by
    rw [e] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact .forced Set.inter_subset_left
    · exact .forced Set.inter_subset_right
    · exact rk
    · exact rl
  have good := ready ⟨⟨r,hr⟩,eq⟩
  exact universal_reads vc (x := (i,h i)) (y := (j,h j)) (ρ := ⟨r,hr⟩)
    eq.1 eq.2.1 t (h t) (.regular (apart adj) (apart (clique j hj i hi ne.symm)) edge good)

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} {S : Finset X}

theorem Adj.apart {a b : X} (adj : Adj H a b) : a ≠ b := by
  obtain ⟨h,_,ha,hb⟩ := adj true false
  rintro rfl
  simp [ha] at hb

theorem Adj.rev {a b : X} (adj : Adj H a b) : Adj H b a := by
  intro u v
  obtain ⟨h,hh,hv,hu⟩ := adj v u
  exact ⟨h,hh,hu,hv⟩

private theorem full_of_four {a b c d : X} (f : Four H a b c d)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (size : S.card ≤ 4) :
    S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Adj H i j := by
  obtain ⟨ab,ac,bc,da,db,dc⟩ := f
  have eq : ({a,b,c,d} : Finset X).card = 4 := by
    simp [ab.apart,ac.apart,bc.apart,da.apart.symm,db.apart.symm,dc.apart.symm]
  have bound : ({a,b,c,d} : Finset X) ⊆ S :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have cover := eq_of_subset_of_card_le bound (size.trans eq.ge)
  rw [← cover]
  refine ⟨eq,?_⟩
  intro i hi j hj ne
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | assumption | apply Adj.rev; assumption

def restriction (H : Set (X → Bool)) (S : Finset X) : Set (↥S → Bool) :=
  {g | ∃ f ∈ H, (fun i : ↥S => f i.val) = g}

theorem restricted_views (i j k : ↥S) :
    Views (restriction H S) i j k = Views H i.val j.val k.val := by
  ext t
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,e⟩
    exact ⟨f,hf,e⟩
  · rintro ⟨f,hf,e⟩
    exact ⟨_,⟨f,hf,rfl⟩,e⟩

theorem restricted_adj {i j : ↥S} (hit : Adj (restriction H S) i j) : Adj H i.val j.val := by
  intro x y
  obtain ⟨_,⟨f,hf,rfl⟩,a,b⟩ := hit x y
  exact ⟨f,hf,a,b⟩

/-- A family may shatter many triples elsewhere. Only the columns being
decoded must avoid giving the entire binary cube. -/
theorem dimension_of_gaps (miss : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, Views H i j k ≠ Set.univ) :
    DimensionTwo (restriction H S) := by
  intro U sh
  by_contra! more
  have three : 3 ≤ U.card := more
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq three
  obtain ⟨u,v,w,uv,uw,vw,rfl⟩ := card_eq_three.mp card
  apply miss _ u.property _ v.property _ w.property
  rw [← restricted_views]
  apply Set.eq_univ_of_forall
  rintro ⟨a,b,c⟩
  obtain ⟨g,hg,t⟩ := sh fun x => if x = u then a else if x = v then b else c
  exact ⟨g,hg, Prod.ext (by simpa using t u (sub (by simp)))
    (Prod.ext (by simpa [uv.symm] using t v (sub (by simp)))
      (by simpa [uw.symm,vw.symm] using t w (sub (by simp))))⟩

/-- All the conditions concern the sites in the sample. There need be
no bound on the VC dimension outside it and no global realizing row. -/
def LocalThreshold (d : TraceRule) : Prop :=
  ∀ (X : Type) (H : Set (X → Bool)) (S : Finset X) (h : X → Bool), 2 ≤ S.card →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      (h i,h j,h k) ∈ Views H i j k ∧ Views H i j k ≠ Set.univ) →
    (S.card ≤ 4 ∨ ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      Four H i j k l → (Views H i j k).ncard ≤ 6) →
    Hit d H S h

theorem universal_threshold : LocalThreshold universal := by
  intro X H S h size traces condition
  let R := restriction H S
  let g : ↥S → Bool := fun i => h i.val
  let D : Finset ↥S := univ
  have card : D.card = S.card := by simp [D]
  have vc : DimensionTwo R := dimension_of_gaps
    (fun i a j b k c => (traces i a j b k c).2)
  have fits : ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D,
      (g i,g j,g k) ∈ Views R i j k := by
    intro i _ j _ k _
    rw [show R = restriction H S from rfl, restricted_views]
    exact (traces _ i.property _ j.property _ k.property).1
  suffices hit : Hit universal R D g by
    obtain ⟨i,_,j,_,ne,win⟩ := hit
    refine ⟨i.val,i.property,j.val,j.property,fun eq => ne (Subtype.ext eq),?_⟩
    exact fun k hk => by
      simpa only [R, g, restricted_views] using win ⟨k,hk⟩ (mem_univ _)
  by_cases sparse : ∀ i j k l : ↥S, Four R i j k l → (Views R i j k).ncard ≤ 6
  · exact uniform_of_sparse_faces vc sparse D g (by rwa [card]) fits
  push Not at sparse
  obtain ⟨i,j,k,l,f,rich⟩ := sparse
  rcases condition with small | no
  · obtain ⟨eq,complete⟩ := full_of_four f (S := D) (mem_univ _) (mem_univ _)
      (mem_univ _) (mem_univ _) (card.le.trans small)
    exact uniform_full_four vc D g eq complete fits
  · obtain ⟨a,b,c,e,m,n⟩ := f
    have bound := no _ i.property _ j.property _ k.property _ l.property
      ⟨restricted_adj a,restricted_adj b,restricted_adj c,
        restricted_adj e,restricted_adj m,restricted_adj n⟩
    rw [show R = restriction H S from rfl, restricted_views] at rich
    exact (not_lt.mpr bound rich).elim

end PairMarks
