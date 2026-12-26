import Conjectures.TriangleLogSaving.On05.Slot
import Conjectures.TriangleLogSaving.Of03.Fast

namespace ON05
open Finset OA07Frame OF04 OF05 OF03

def shared : List Slot :=
  [(0,88,0),(1,111,0),(7,128,0),(15,100,0),(19,84,0),(16,52,0),(17,106,0),
   (11,0,0),(1,74,0),(13,128,0),(8,112,0),(5,113,0),(1,121,0),(1,129,0),
   (12,112,0),(6,113,0),(9,129,0)]

/-- Count the 17 ordinary conflicts twice. Five more positions suffice
    for pattern 18, where not all cuts through 141 conflict. -/
def slots : List Slot :=
  shared ++ shared ++ [(18,141,142),(18,141,151),(18,164,0),(18,142,141),(18,151,141)]

def extra (t : Bool) : List Edge :=
  [(76,88),(76,111),(80,128),(100,112),(84,146),(80,150),(106,112),
   (150,164),(74,91),(76,94),(121,143),(129,146),(85,144),(112,139),(75,91),
   (76,153),(76,90)] ++ (if t then [(142,164),(76,141)] else [(141,151),(141,142)])

abbrev Masks := (ℕ × ℕ) × (ℕ × ℕ)

def blank (z : Masks) : Bool := z == ((0,0),(0,0))

def checkOne (x : Edge) (z : Masks) : Bool :=
  blank z || decide (2 ≤ (slots.filter fun q => hit q x z.1.1 z.1.2 z.2.1).length)

def scan (t : Bool) : ℕ × Bool :=
  let es := edgeBoth t
  ((es.filter fun p => blank p.2).length, es.all fun p => checkOne p.1 p.2)

def freeCount (t : Bool) : ℕ := if t then 401 else 399

def both (t : Bool) (x : Edge) := (profile t true x, profile t false x)

def clearEdge (t : Bool) (x : Edge) := blank (both t x)

def agrees (t : Bool) (x y : Edge) := test t (apart x y) x y

def extraTest (t : Bool) : Bool :=
  (extra t).all fun x =>
    decide (x.1 < 171) && decide (x.2 < 171) && allow t x && !clearEdge t x &&
      (extra t).all fun y => x == y || agrees t x y

def pool (t : Bool) := (candidates t).toFinset
def core (t : Bool) := (pool t).filter fun x => clearEdge t x = true

private lemma profile_eq (t : Bool) :
    edgeBoth t = (candidates t).map fun x => (x,both t x) := by
  simp only [edgeBoth,preProfBoth_eq,both,profile]

theorem interpret (t : Bool) (h : scan t = (freeCount t,true)) :
    (core t).card = freeCount t ∧
      ∀ x ∈ pool t, clearEdge t x = false → 2 ≤ (slots.filter fun q => takes t q x).length := by
  rw [scan,profile_eq] at h
  obtain ⟨size,check⟩ := Prod.mk.inj h
  constructor
  · rw [core,pool,← List.toFinset_filter,
      List.toFinset_card_of_nodup ((candidates_nodup t).filter _)]
    rw [List.filter_map,List.length_map] at size
    exact size
  · intro x hx hn
    have e := List.all_eq_true.mp check (x,both t x)
      (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩)
    change checkOne x (both t x) = true at e
    rw [checkOne,Bool.or_eq_true,decide_eq_true_eq] at e
    exact e.resolve_left (Bool.eq_false_iff.mp hn)

theorem universal {t : Bool} {x : Edge} (hx : x ∈ core t) (y : Edge) :
    agrees t x y = true ∧ agrees t y x = true := by
  have hs := (mem_filter.mp hx).2
  simp only [clearEdge,blank,beq_iff_eq,both,Prod.mk.injEq] at hs
  have h (s : Bool) : profile t s x = (0,0) := by
    cases s
    · exact hs.2
    · exact hs.1
  simp [agrees,test,h,compatible]

end ON05
