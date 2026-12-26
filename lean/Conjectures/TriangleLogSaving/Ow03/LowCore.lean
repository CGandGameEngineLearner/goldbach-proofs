import Conjectures.TriangleLogSaving.Ow03.Lists
import Conjectures.TriangleLogSaving.Ow03.Probes
import Conjectures.TriangleLogSaving.Ow03.FastPack
import Conjectures.TriangleLogSaving.Ow03.Sound
namespace OW03.Low
open PairErasure Finset

/- Eliminate the first coordinate before testing the packed determinant.
   The coefficients for a pair of repairs are reused for every third
   repair, and the shifted final reading deals with the off-family rows. -/
def line (i b : ℕ) : ℤ := base i * fastPack b - (fastR b i) * pack base
def out (i b : ℕ) : ℤ := line i b + base i * pack p
def cross (i j k b c : ℕ) : ℤ := det3 base (fastR b) (fastR c) i j k
def mark (i j k b c d : ℕ) : ℕ :=
  flags (cross i j k b c * out i d - cross i j k b d * line i c +
         cross i j k c d * line i b)

def ids : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
  22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]

def cell (t : Trio) (b c d : ℕ) : Bool :=
  !good b c d || mark t.1 t.2.1 t.2.2 b c d == tags t.1 t.2.1 t.2.2

def row (t : Trio) (b : ℕ) : Bool :=
  (ids.drop (b+1)).all fun c => (ids.drop (c+1)).all (cell t b c)

def complete (t : Trio) : Bool := ids.all (row t)

lemma tested {t : Trio} (h : complete t = true) {b c d : ℕ}
    (bc : b < c) (cd : c < d) (hd : d < 42) (good' : good b c d = true) :
    mark t.1 t.2.1 t.2.2 b c d = tags t.1 t.2.1 t.2.2 := by
  have list_eq : ids = List.range 42 := by decide +kernel
  have mem (j i : ℕ) (h1 : i < j) (h2 : j < 42) :
      j ∈ ids.drop (i+1) := by
    rw [list_eq, List.mem_iff_getElem]
    refine ⟨j-(i+1),by simp; omega,?_⟩
    rw [List.getElem_drop, List.getElem_range]
    omega
  have bmem : b ∈ ids := by rw [list_eq,List.mem_range]; omega
  have h1 := List.all_eq_true.mp h b bmem
  have h2 := List.all_eq_true.mp h1 c (mem c b bc (cd.trans hd))
  have h3 := List.all_eq_true.mp h2 d (mem d c cd hd)
  simpa only [cell, good', Bool.not_true, Bool.false_or, beq_iff_eq] using h3

end OW03.Low
