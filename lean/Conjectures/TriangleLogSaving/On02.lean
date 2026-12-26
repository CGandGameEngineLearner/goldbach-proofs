import Mathlib
import Conjectures.TriangleLogSaving.Of04.Counter

/- Use the OF05 collision catalogue and the OF04 active-edge test.
   Each essential old row has a small witness which fails at this row
   only. For sufficiency, row 27 is dominated by row 177. Failure at
   104 forces failure at one of four other rows for up to three cuts. -/

namespace DeletionTest
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

abbrev Added := Finset (Finset ℕ)
def active (t : Bool) := cutsS.filter (fun C => injS (domain t) (insert C oldS))
def failed (t : Bool) (H : Added) := I.filter (fun e => ¬ injS (domain t) (oldS.erase (R e) ∪ H))
def base : Finset ℕ := {4,8,14,35,48,57,72,86,91,118,131,157,164,172,177}
def testJ (t : Bool) := ∀ k : ℕ, 2 ≤ k → ∀ J ∈ I.powerset,
  (∀ H ∈ (active t).powerset, 2 ≤ H.card → H.card ≤ k →
    Disjoint J (failed t H) → works t H) ↔
  base ⊆ J ∧ (4 ≤ k → 104 ∈ J)

def pat (i : ℕ) := patterns[i]?.getD ⟨0,[],0,0,[],[]⟩
def idx := range 20
theorem valid {i : ℕ} (hi : i ∈ idx) : pat i ∈ patterns := by
  have n : i < patterns.length := by rw [show patterns.length = 20 by decide +kernel]; exact mem_range.mp hi
  rw [pat,List.getElem?_eq_getElem n]
  exact List.getElem_mem _
theorem findPat {p : Pattern} (hp : p ∈ patterns) : ∃ i ∈ idx, pat i = p := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hp
  have n := (List.getElem?_eq_some_iff.mp h).choose
  rw [show patterns.length = 20 by decide +kernel] at n
  exact ⟨i,mem_range.mpr n,by rw [pat,h]; rfl⟩

variable {t : Bool} {H : Added} {e : ℕ}

theorem member {C : Finset ℕ} : C ∈ active t ↔ One t C := mem_filter

theorem increase {c : Edge} (hc : c ∈ candidates t) : c ∈ candidates true := by
  rw [in_list] at hc ⊢
  simp only [allow,Bool.and_eq_true] at hc ⊢
  exact ⟨hc.1,hc.2.1,hc.2.2.1,rfl⟩

theorem clear (ha : H ⊆ active t) (hc : 2 ≤ H.card) :
    works t H ↔ ∀ e ∈ I, e ∉ failed t H := by
  have free (C : Finset ℕ) (h : C ∈ H) : C ∉ oldS := new_cut (member.mp (ha h)).1
  have er {e : ℕ} (he : e ∈ I) : (oldS ∪ H).erase (R e) = oldS.erase (R e) ∪ H := by
    have nn : R e ∉ H := fun g => free _ g (mem_image_of_mem R he)
    ext C
    simp only [mem_erase,mem_union]
    have ne : C ∈ H → C ≠ R e := fun g h => nn (h ▸ g)
    constructor
    · rintro ⟨a,b|b⟩
      · exact .inl ⟨a,b⟩
      · exact .inr b
    · rintro (⟨a,b⟩|b)
      · exact ⟨a,.inl b⟩
      · exact ⟨ne b,.inr b⟩
  constructor
  · intro w e he hf
    have q := w (R e) (mem_union_left _ (mem_image_of_mem R he))
    rw [er he] at q
    exact (mem_filter.mp hf).2 q
  intro w C h
  rcases mem_union.mp h with old|new
  · obtain ⟨e,he,rfl⟩ := mem_image.mp old
    rw [er he]
    exact by_contra fun n => w e he (mem_filter.mpr ⟨he,n⟩)
  obtain ⟨A,u,B,v,ne⟩ := one_lt_card.mp hc
  have ex : ∃ X ∈ H, X ≠ C := by
    by_cases a : A = C
    · exact ⟨B,v,by rw [← a]; exact ne.symm⟩
    · exact ⟨A,u,a⟩
  obtain ⟨X,hx,hn⟩ := ex
  intro w v hw hv hs
  apply (member.mp (ha hx)).2 w v hw hv
  intro U hu
  apply hs
  rcases mem_insert.mp hu with rfl|hu
  · exact mem_erase.mpr ⟨hn,mem_union_right _ hx⟩
  · exact mem_erase.mpr ⟨fun hh => free C new (hh ▸ hu),mem_union_left _ hu⟩

def missed (p : Pattern) (H : Added) :=
  ∀ c : Edge, Basic c → pairSet c ∈ H → passes p c.1 c.2 ≠ true

theorem detect (ha : H ⊆ active t) (hc : H.Nonempty) (hf : e ∈ failed t H) :
    ∃ i ∈ idx, (pat i).er = e ∧ missed (pat i) H := by
  obtain ⟨he,h⟩ := mem_filter.mp hf
  unfold injS at h
  push Not at h
  obtain ⟨w,v,hw,hv,a,hn⟩ := h
  have hs : RowsAgree e w v := by
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    rw [← readout,← readout]
    exact a _ (mem_union_left _ (mem_erase.mpr
      ⟨fun q => ne (OA07Frame.distinct m he q),mem_image_of_mem R m⟩))
  obtain ⟨p,hp,ee,b,f⟩ := match_pattern he (toGood hw) (toGood hv) hn hs
  obtain ⟨i,hi,rfl⟩ := findPat hp
  refine ⟨i,hi,ee.resolve_right ?_,?_⟩
  · intro top
    obtain ⟨C,m⟩ := hc
    apply hn
    apply (member.mp (ha m)).2 w v hw hv
    intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact a _ (mem_union_right _ m)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    rw [linS,linS,readout,readout]
    rw [top] at b
    exact b j (mem_erase.mpr ⟨by have : j < 179 := mem_range.mp hj; omega,hj⟩)
  · intro c g u hpass
    exact rules_out hp g.1 g.2.1 g.2.2.ne hpass (toGood hw) (toGood hv) hn b f
      (a _ (mem_union_right _ u))

theorem collision (he : e ∈ I) {w v : ℕ → ℝ}
    (hw : domain t w) (hv : domain t v) (n : ¬ eqDS w v)
    (b : RowsAgree e w v) (a : ∀ C ∈ H, equalSq w v C) : e ∈ failed t H := by
  refine mem_filter.mpr ⟨he,fun inj => n (inj w v hw hv ?_)⟩
  intro U hu
  rcases mem_union.mp hu with hu|hu
  · obtain ⟨ne,g⟩ := mem_erase.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp g
    rw [linS,linS,readout,readout]
    exact b j (mem_erase.mpr ⟨fun q => ne (congrArg R q),hj⟩)
  · exact a _ hu

end
end DeletionTest

namespace DeletionTest
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def mass27 : ℕ := 0x800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001181c5b8001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180a188001180880800118001180a188001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011808d58001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011

def tests : List (ℕ × List Edge × ℕ) := [
  (14,[(83,133),(50,55)],0x8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f80b2c8008f8008f8008f8008f857b38008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f802cb8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f802cb),
  (12,[(83,133),(112,139)],0x8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f855778008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f89abb8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f84ada8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8480f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f8008f),
  (15,[(53,62),(77,113)],0x8025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025696ebe80256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025695762802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025680256802568025694708802568025680256802568025680256802568025680256802568025680256),
  (4,[(90,145),(26,53)],0x801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2944de801f2803e4801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2),
  (19,[(76,81),(81,90)],0x8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c841d08006c8006c8006c8006c8006c83f488006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c83cc08006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c8006c),
  (11,[(150,164),(77,125)],0x80083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083850578008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083845158008380083800838008380083800838008380083848aa80083800838008380083800838008380083800838008380083800838008380083800838008380083800838008380083),
  (13,[(76,94),(76,144)],0x80010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080940800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010807d08001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010800108001080010808f080010800108001080010800108001080010),
  (8,[(76,90),(76,95)],0x8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8055f8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b805808000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b805b78000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b),
  (5,[(85,144),(87,133)],0x8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c807b08000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c800248000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c),
  (18,[(75,140),(76,108)],0x80002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028012c80002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028002c800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800028000280002800148000280002800028000280002800028000280002),
  (6,[(75,91),(82,91)],0x800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025817b4800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258006f800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025800258002580025),
  (16,[(80,150),(98,108)],0x8003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003081f2080030800908003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030800308003080030),
  (7,[(104,147),(104,153)],0x8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c81c888002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c8002c),
  (17,[(152,167),(135,145)],0x802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802919838780291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291957e68029180291802919794380291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291802918029180291),
  (9,[(76,153),(89,112)],0x8001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118084d800118001180011800118001180011800118001180011800118001180011800118001180011809e580011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011812548001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011808d58001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011800118001180011),
  (3,[(44,56),(26,44),(29,44),(7,53)],0x801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2803e4801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2801f2946d0801f2803e4801f2801f2801f2801f2801f2)]

def four : Finset ℕ := {6,11,16,18}
def weak (i : ℕ) (c : Edge) := !passes (pat i) c.1 c.2
def exception (c : Edge) := four.filter fun j => flat (pat j) c ≠ true
def validEdge (c : Edge) :=
  decide (c.1 < 171) && decide (c.2 < 171) && allow false c
def collection (s : List Edge) : Added := (s.map pairSet).toFinset
def certify (i : ℕ) (l : List Edge) (m : ℕ) :=
  decide (i < 20) && decide ((pat i).er < 179) &&
  l.all validEdge && correct true (pat i) m &&
  l.all (fun c => flat (pat i) c || fits m c) &&
  (List.range 20).all (fun j => (pat j).er == (pat i).er ||
    l.any (fun c => passes (pat j) c.1 c.2)) &&
  ((collection l).card == if (pat i).er == 104 then 4 else 2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem docs : tests.all (fun a => certify a.1 a.2.1 a.2.2) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem every : ∀ e ∈ insert 104 base,
    (tests.any (fun a => (pat a.1).er == e)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem classification : ∀ i ∈ idx,
    (pat i).er ∈ base ∨ (pat i).er = 179 ∨ i = 10 ∨ i = 3 := by decide +kernel

theorem specialIndex : ∀ i ∈ four, i ∈ idx ∧ (pat i).er ∈ base := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem at27 : correct true (pat 9) mass27 = true ∧
    (candidates true).all (fun c => passes (pat 10) c.1 c.2 ||
      (flat (pat 9) c || fits mass27 c)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem at104 : (candidates true).all (fun c =>
    passes (pat 3) c.1 c.2 || decide ((exception c).card ≤ 1)) = true := by decide +kernel

end
end DeletionTest

namespace DeletionTest
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

variable {t : Bool} {H : Added}

theorem shadow (h : H ⊆ active t) (x : missed (pat 10) H) : 177 ∈ failed t H := by
  change (pat 9).er ∈ failed t H
  obtain ⟨w,v,hw,hv,n,b,a⟩ := from_mass (valid (i:=9) (by decide)) at27.1
  refine collision (by decide +kernel) (positive hw) (positive hv) n b ?_
  intro C hC
  obtain ⟨c,hc,rfl⟩ := from_cut (member.mp (h hC))
  have f := List.all_eq_true.mp at27.2 c (increase hc)
  simp only [Bool.or_eq_true] at f
  exact a c (basic hc) (f.resolve_left (x c (basic hc) hC))

theorem four_way (h : H ⊆ active t) (x : missed (pat 3) H) (s : H.card ≤ 3) :
    ∃ e ∈ base, e ∈ failed t H := by
  have a : ∀ C : ↥H, ∃ c ∈ candidates t, pairSet c = C.val :=
    fun C => from_cut (member.mp (h C.property))
  choose f hf he using a
  let veto := fun C : ↥H => exception (f C)
  have oneVeto (C : ↥H) (_ : C ∈ H.attach) : (veto C).card ≤ 1 := by
    have u := List.all_eq_true.mp at104 _ (increase (hf C))
    rw [Bool.or_eq_true,decide_eq_true_eq] at u
    exact u.resolve_left (x _ (basic (hf C)) (by rw [he]; exact C.property))
  have small : (H.attach.biUnion veto).card < four.card := by
    have q := card_biUnion_le_card_mul H.attach veto 1 oneVeto
    rw [card_attach,mul_one] at q
    exact q.trans_lt (s.trans_lt (by decide))
  obtain ⟨j,hj,ex⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨g,l⟩ := specialIndex j hj
  have p := valid g
  obtain ⟨_,_,w,v,hw,hv,hn,hs,ha,_⟩ := OF01Proof.pos_witness_of_mem_P20 (index_ok p)
  obtain ⟨r,_,hr⟩ := scaled p hn ha
  have sub : base ⊆ I := by decide
  refine ⟨_,l,collision (sub l) (positive hw) (positive hv) hn hs ?_⟩
  intro C hC
  let u : ↥H := ⟨C,hC⟩
  change equalSq w v u.val
  rw [← he u]
  apply flat_eq p hr (basic (hf u))
  by_contra no
  exact ex (mem_biUnion.mpr ⟨u,mem_attach _ _,mem_filter.mpr ⟨hj,no⟩⟩)

theorem enough {k : ℕ} {J : Finset ℕ} (a : H ⊆ active t) (h2 : 2 ≤ H.card)
    (hlim : H.card ≤ k) (d : Disjoint J (failed t H)) (hJ : base ⊆ J)
    (h104 : 4 ≤ k → 104 ∈ J) : works t H := by
  apply (clear a h2).mpr
  intro e hE ef
  obtain ⟨i,hi,rfl,m⟩ := detect a (card_pos.mp (by omega)) ef
  have exclude {r : ℕ} (q : r ∈ base) : r ∉ failed t H := disjoint_left.mp d (hJ q)
  rcases classification i hi with o|o|rfl|rfl
  · exact exclude o ef
  · have lt : (pat i).er < 179 := mem_range.mp hE
    omega
  · exact exclude (r:=177) (by decide) (shadow a m)
  · by_cases hk : 4 ≤ k
    · exact disjoint_left.mp d (h104 hk) ef
    obtain ⟨r,hr,g⟩ := four_way a m (by omega)
    exact exclude hr g

end
end DeletionTest

namespace DeletionTest
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

theorem fromValid {c : Edge} (h : validEdge c) (t : Bool) : c ∈ candidates t := by
  simp only [validEdge,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [in_list]
  exact ⟨mem_range.mpr h.1.1,mem_range.mpr h.1.2,by
    cases t
    · exact h.2
    · exact (in_list.mp (increase (t:=false) (in_list.mpr
        ⟨mem_range.mpr h.1.1,mem_range.mpr h.1.2,h.2⟩))).2.2⟩

theorem mass_fail {i m : ℕ} {H : Added} (hi : i ∈ idx)
    (he : (pat i).er ∈ I) (hm : correct true (pat i) m)
    (h : ∀ C ∈ H, ∃ c : Edge, pairSet c = C ∧ Basic c ∧
      (flat (pat i) c = true ∨ fits m c = true)) (t : Bool) :
    (pat i).er ∈ failed t H := by
  obtain ⟨w,v,hw,hv,n,b,a⟩ := from_mass (valid hi) hm
  refine collision he (positive hw) (positive hv) n b ?_
  intro C hC
  obtain ⟨c,rfl,g,k⟩ := h C hC
  exact a c g k

set_option maxHeartbeats 2000000 in
theorem exampleOf (t : Bool) {i : ℕ} {l : List Edge} {m : ℕ} (x : certify i l m = true) :
    ∃ H ⊆ active t, H.card = (if (pat i).er = 104 then 4 else 2) ∧ failed t H = {(pat i).er} := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,List.mem_range,beq_iff_eq] at x
  obtain ⟨⟨⟨⟨⟨⟨hi,hI⟩,hl⟩,hm⟩,cover⟩,kills⟩,size⟩ := x
  have sub : collection l ⊆ active t := by
    intro C hC
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
    exact member.mpr (one (fromValid (hl c hc) t))
  have z : (pat i).er ∈ failed t (collection l) := by
    refine mass_fail (mem_range.mpr hi) (mem_range.mpr hI) hm ?_ _
    intro C hC
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
    exact ⟨c,rfl,basic (fromValid (hl c hc) t),cover c hc⟩
  have n : (collection l).Nonempty := card_pos.mp (by rw [size]; split <;> decide)
  refine ⟨collection l,sub,size,Subset.antisymm ?_ (singleton_subset_iff.mpr z)⟩
  intro e he
  obtain ⟨j,hj,rfl,miss⟩ := detect sub n he
  rcases kills j (mem_range.mp hj) with same|⟨c,hc,pass⟩
  · exact mem_singleton.mpr same
  · exact (miss c (basic (fromValid (hl c hc) t))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)) pass).elim

theorem examples (t : Bool) {e : ℕ} (he : e ∈ insert 104 base) :
    ∃ H ⊆ active t, H.card = (if e = 104 then 4 else 2) ∧ failed t H = {e} := by
  obtain ⟨⟨i,l,m⟩,hh,h⟩ := List.any_eq_true.mp (every e he)
  have ie : (pat i).er = e := beq_iff_eq.mp h
  subst e
  have x : certify i l m = true := List.all_eq_true.mp docs (i,l,m) hh
  exact exampleOf t x

theorem needed {t : Bool} {k e : ℕ} {J : Finset ℕ}
    (useJ : ∀ H ∈ (active t).powerset, 2 ≤ H.card → H.card ≤ k →
      Disjoint J (failed t H) → works t H)
    (he : e ∈ insert 104 base) (lim : (if e = 104 then 4 else 2) ≤ k) : e ∈ J := by
  obtain ⟨H,a,sz,f⟩ := examples t he
  have h : 2 ≤ H.card := by rw [sz]; split <;> decide
  have hf : e ∈ failed t H := by simp [f]
  by_contra n
  have g := useJ H (mem_powerset.mpr a) h (sz.le.trans lim) (by rwa [f,disjoint_singleton_right])
  exact (clear a h).mp g e (mem_filter.mp hf).1 hf

end
end DeletionTest

namespace DeletionTest
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical

theorem solved (t : Bool) : testJ t := by
  intro k hk J _
  constructor
  · intro hj
    refine ⟨fun e he => needed hj (mem_insert_of_mem he) ?_,fun h => needed hj (mem_insert_self ..) ?_⟩
    · have ne : e ≠ 104 := fun h => (by decide : 104 ∉ base) (h ▸ he)
      rw [ite_eq_right ne]
      exact hk
    · simpa using h
  · rintro ⟨b,l⟩ H h a c d
    exact enough (mem_powerset.mp h) a c d b l
end DeletionTest

-- Frozen statement conversion adapted from OF04.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Conjectures.TriangleLogSaving.On02 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
let works := fun p (H : Finset (Finset ℕ)) =>
  ∀ E ∈ old ∪ H, inj p ((old ∪ H).erase E)
let active := fun p => cuts.filter fun C => inj p (insert C old)
let fails := fun p (H : Finset (Finset ℕ)) =>
  I.filter fun e => ¬ inj p ((old.erase (r e)) ∪ H)
let baseJ : Finset ℕ := {4,8,14,35,48,57,72,86,91,118,131,157,164,172,177}
let test := fun p => ∀ k : ℕ, 2 ≤ k → ∀ J ∈ I.powerset,
  (∀ H ∈ (active p).powerset, 2 ≤ H.card → H.card ≤ k →
    Disjoint J (fails p H) → works p H) ↔
  baseJ ⊆ J ∧ (4 ≤ k → 104 ∈ J)
test pos ∧ test good) := by
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' inj' works' active' fails' baseJ' test'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OF02Frame.ASet := by
    ext x; simp only [A', OF02Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OF02Frame.BSet := by
    ext x; simp only [B', OF02Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hrow : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := fun i hi => by
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hold : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrow i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrow i hi⟩
  have henc : ∀ U, enc' U ↔ OF02Frame.encS U := by
    intro U
    dsimp only [enc', OF02Frame.encS]
    exact and_congr
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hA]))))
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hB]))))
  have hcuts : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    refine and_congr Iff.rfl (and_congr (henc C) (by rw [hold]))
  have hlin : ∀ U w, lin' U w = OF02Frame.linS U w := by
    intro U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hpos_eq : ∀ w, pos' w ↔ OF04.domain true w := fun _ => Iff.rfl
  have hgood_eq : ∀ w, good' w ↔ OF04.domain false w := by
    intro w
    change good' w ↔ OF02Frame.goodS w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]
  have hinj : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      ∀ H, inj' p H ↔ OF02Frame.injS (OF04.domain t) H := by
    intro t p hp H
    constructor
    · intro h w v hw hv hsq
      exact h w v ((hp w).mpr hw) ((hp v).mpr hv) fun C hC => by
        rw [hlin, hlin]; exact hsq C hC
    · intro h w v hw hv hsq
      exact h w v ((hp w).mp hw) ((hp v).mp hv) fun C hC => by
        rw [← hlin, ← hlin]; exact hsq C hC
  have hworks : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      ∀ H, works' p H ↔ OF04.works t H := by
    intro t p hp H
    dsimp only [works', OF04.works]
    constructor
    · intro h E hE
      have hi := (hinj t p hp _).mp (h E (by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [hold]))
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
    · intro h E hE
      have hE' : E ∈ OF02Frame.oldS ∪ H := by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [← hold]
      have hi := (hinj t p hp _).mpr (h E hE')
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
  have hb : baseJ' = DeletionTest.base := by
    ext u
    simp only [baseJ', DeletionTest.base, Finset.mem_insert, Finset.mem_singleton]
  have done (t : Bool) (p : (ℕ → ℝ) → Prop) (hp : ∀ w, p w ↔ OF04.domain t w) :
      test' p := by
    have ac : active' p = DeletionTest.active t := by
      ext C
      rw [DeletionTest.member]
      dsimp only [active',OF04.One]
      rw [@Finset.mem_filter, hcuts, hinj t p hp]
      refine and_congr_right fun _ => ?_
      apply iff_of_eq
      apply congrArg (OF02Frame.injS (OF04.domain t))
      ext U
      rw [@Finset.mem_insert, @Finset.mem_insert, hold]
    have fa (H : DeletionTest.Added) : fails' p H = DeletionTest.failed t H := by
      ext e
      dsimp only [fails', DeletionTest.failed]
      rw [@Finset.mem_filter, @Finset.mem_filter, hinj t p hp]
      refine and_congr_right fun he => ?_
      apply not_congr
      have q := hrow e he
      apply iff_of_eq
      apply congrArg (OF02Frame.injS (OF04.domain t))
      ext U
      rw [@Finset.mem_union, @Finset.mem_union, @Finset.mem_erase, @Finset.mem_erase,hold,q]
    intro k hk J hJ
    have q := DeletionTest.solved t k hk J hJ
    simp only [ac,fa,hworks t p hp,hb]
    exact q
  exact ⟨done true pos' hpos_eq,done false good' hgood_eq⟩
