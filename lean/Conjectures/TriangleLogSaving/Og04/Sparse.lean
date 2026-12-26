import Conjectures.TriangleLogSaving.Og04.Witness

/- We use the separation argument from carl-joseph-lee, WeightedRowLoss.
   The only nonpositive tests in that argument are two explicit atoms. -/
open Finset BalancedCuts
namespace OGWitness

def Sparse (D : Block) (H : Family) : Prop :=
  ∀ E ∈ H, ∀ w v : Signal, TestPair D w v →
    (∀ U ∈ H.erase E, read D U w ^ 2 = read D U v ^ 2) → ∀ i ∈ D, w i = v i

variable {D : Block} {H : Family}

lemma Sparse.strict (h : Sparse D H) (_size : 3 ≤ D.card) : Strict D H :=
  fun E he w v pos => h E he w v (.inl ⟨fun i hi => (pos i hi).1, fun i hi => (pos i hi).2⟩)

lemma atom_eq {x y z : ℕ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (c : ℝ) :
    atom x y z c = unitAt x c + unitAt y (4-c) + unitAt z 1 := by
  funext i
  by_cases ix : i = x
  · simp [atom, unitAt, ix, xy, xz]
  by_cases iy : i = y
  · simp [atom, unitAt, iy, xy.symm, yz]
  simp [atom, unitAt, ix, iy]

lemma Sparse.separate (h : Sparse D H) {E : Block} (he : E ∈ H) {x y z : ℕ}
    (xd : x ∈ D) (yd : y ∈ D) (zd : z ∈ D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ U ∈ H.erase E, ((x ∈ U ∧ y ∉ U ∧ z ∉ U) ∨ (x ∉ U ∧ y ∈ U ∧ z ∈ U)) := by
  by_contra! no
  have same : ∀ U ∈ H.erase E,
      read D U (atom x y z 1) ^ 2 = read D U (atom x y z 2) ^ 2 := by
    intro U hu
    have miss := no U hu
    simp only [atom_eq xy xz yz, read_add, pulse xd, pulse yd, pulse zd]
    by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> by_cases c : z ∈ U <;>
      simp [a,b,c] at miss <;> norm_num [a,b,c]
  have hh := h E he _ _ (.inr ⟨x,xd,y,yd,z,zd,xy,xz,yz,rfl,rfl⟩) same x xd
  norm_num [atom] at hh

end OGWitness
