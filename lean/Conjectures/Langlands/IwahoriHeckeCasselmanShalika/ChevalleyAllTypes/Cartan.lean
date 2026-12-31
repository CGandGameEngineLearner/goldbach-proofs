import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.Reflection
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.E8RootSystem
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.E7RootSystem

namespace LanglandsGroups.ChevalleyAllTypes.Coords

/-- Rows are roots, columns coroots. -/
def cartan (xs : List ℕ) : List (List ℤ) :=
  xs.map fun x => xs.map fun y => 2 * dot x y / (norm y : ℤ)

def gBase := [0x88888879,0x88888996]
def fBase := [0x888886a8,0x88886a88,0x8888a888,0x88887779]
def eBase := [0x97777779,0x888888aa,0x888888a6,0x88888a68,0x8888a688,0x888a6888,
  0x88a68888,0x8a688888]

theorem cartanG : gBase ⊆ g2 ∧ cartan gBase = [[2,-1],[-3,2]] := by decide +kernel
theorem cartanF : fBase ⊆ f4 ∧ cartan fBase =
    [[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]] := by decide +kernel

theorem cartanE6 : eBase.take 6 ⊆ e6 ∧ cartan (eBase.take 6) = [
    [2,0,-1,0,0,0],
    [0,2,0,-1,0,0],
    [-1,0,2,-1,0,0],
    [0,-1,-1,2,-1,0],
    [0,0,0,-1,2,-1],
    [0,0,0,0,-1,2]] := by decide +kernel

theorem cartanE7 : eBase.take 7 ⊆ e7 ∧ cartan (eBase.take 7) = [
    [2,0,-1,0,0,0,0],
    [0,2,0,-1,0,0,0],
    [-1,0,2,-1,0,0,0],
    [0,-1,-1,2,-1,0,0],
    [0,0,0,-1,2,-1,0],
    [0,0,0,0,-1,2,-1],
    [0,0,0,0,0,-1,2]] := by decide +kernel

theorem cartanE8 : eBase.take 8 ⊆ e8 ∧ cartan (eBase.take 8) = [
    [2,0,-1,0,0,0,0,0],
    [0,2,0,-1,0,0,0,0],
    [-1,0,2,-1,0,0,0,0],
    [0,-1,-1,2,-1,0,0,0],
    [0,0,0,-1,2,-1,0,0],
    [0,0,0,0,-1,2,-1,0],
    [0,0,0,0,0,-1,2,-1],
    [0,0,0,0,0,0,-1,2]] := by decide +kernel

/-- The pairwise Hadamard blocks have HᵀH=2I. Rescale long roots by 1/2
before applying H, giving an isomorphism from the coroot system. -/
def dualF (x : ℕ) : ℕ :=
  let a := coord x 0
  let b := coord x 1
  let c := coord x 2
  let d := coord x 3
  let k : ℤ := if norm x = 8 then 2 else 1
  (0x88888888 + (a+b)/k + 16*((a-b)/k) + 256*((c+d)/k) + 4096*((c-d)/k)).toNat

theorem f4_dual : f4.all (fun x =>
    f4.contains (dualF x) && dualF (dualF x) == x &&
      norm (dualF x) + norm x == 12) = true := by decide +kernel

def lattice (x : ℕ) : Bool :=
  eight (fun i => digit x i % 2 == digit x 0 % 2) &&
    (digit x 0 + digit x 1 + digit x 2 + digit x 3 + digit x 4 + digit x 5 +
      digit x 6 + digit x 7) % 4 == 0

set_option maxRecDepth 4000 in
theorem e8_lattice : e8.all lattice = true ∧ e8.countP (fun x => digit x 0 % 2 == 0) = 112 ∧
    e8.countP (fun x => digit x 0 % 2 == 1) = 128 := by decide +kernel

/-- Euclidean dot products in the doubled lattice are four times the usual ones. -/
theorem e8_degrees {x : ℕ} (hx : x ∈ e8) :
    norm x = 8 ∧ row e8 x 520 = 1 ∧ row e8 x 516 = 56 ∧
      row e8 x 512 = 126 ∧ row e8 x 508 = 56 ∧ row e8 x 504 = 1 := by
  have e := List.all_eq_true.mp e8_geometry.2.2.1 x hx
  simp only [stats,Bool.and_eq_true,beq_iff_eq] at e
  exact ⟨e.1.1.1.1.1,e.1.1.1.1.2,e.1.1.1.2,e.1.1.2,e.1.2,e.2⟩

end LanglandsGroups.ChevalleyAllTypes.Coords
