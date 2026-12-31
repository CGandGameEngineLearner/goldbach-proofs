import Mathlib

noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ : Type} [Field k] [Fintype σ] [DecidableEq σ]

def pd (p : MvPolynomial σ k) (x v : σ → k) : k :=
  ∑ i, eval x (pderiv i p) * v i

def Van (S : Set (σ → k)) (p : MvPolynomial σ k) := ∀ x ∈ S, eval x p = 0

def Zcl (S : Set (σ → k)) (x : σ → k) := ∀ p, Van S p → eval x p = 0

def Tang (S : Set (σ → k)) (x v : σ → k) := ∀ p, Van S p → pd p x v = 0

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev IX (n : ℕ) := Fin n × Fin n
abbrev TX (n m : ℕ) := Fin m × Fin n × Fin n
variable {n m : ℕ}
def mat (A : Mat k n) (i : IX n) := A i.1 i.2
def tup (A : Fin m → Mat k n) (i : TX n m) := A i.1 i.2.1 i.2.2
def conjT (g : (Mat k n)ˣ) (A : Fin m → Mat k n) (i : Fin m) :=
  g.val * A i * (↑(g⁻¹) : Mat k n)
def orb (H : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n) : Set (TX n m → k) :=
  Set.range fun g : H => tup (conjT g.val A)

def pts (H : Subgroup (Mat k n)ˣ) : Set (IX n → k) :=
  Set.range fun g : H => mat g.val.val

def alg (H : Subgroup (Mat k n)ˣ) : Submodule k (Mat k n) :=
  ⟨⟨⟨{X | Tang (pts H) (mat 1) (mat X)}, by
    intro X Y h g p hp
    have h1 : pd p (mat 1) (mat X) = 0 := h p hp
    have h2 : pd p (mat 1) (mat Y) = 0 := g p hp
    unfold pd at *
    simpa [mat, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) h1 h2⟩, by intro p _; simp [pd, mat]⟩, by
    intro a X h p hp
    have h1 : pd p (mat 1) (mat X) = 0 := h p hp
    unfold pd at *
    simpa [mat, Finset.mul_sum, mul_left_comm, mul_assoc] using congrArg (a * ·) h1⟩
end ODesc
