import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Window

noncomputable section
namespace FTOD.EndWindow
open Finset Equiv Matrix
open scoped Classical

variable {l : ℕ}

structure Expansion (B G : Finset (X l)) (q : ℕ) (C : ℝ) (N : ℕ) where
  K : Type
  terms : ↥G → Finset K
  perm : ↥G → K → Perm (X l)
  coeff : ↥G → K → ℝ
  inside : ↥G → Finset (Patch.Bonds l)
  sub : ∀ j, inside j ⊆ Patch.touch (Axis.slide B j.val)
  sep : ∀ j k, j ≠ k → Disjoint (inside j) (Patch.touch (Axis.slide B k.val))
  move : ∀ j, ∀ e ∈ inside j, ∀ d ∉ Patch.touch (Axis.slide B j.val),
    Commute (tau l e) (tau l d)
  expand : ∀ j, D B q j.val = ∑ i ∈ terms j, coeff j i • FSM.T (perm j i)
  bd : ∀ j, ∑ i ∈ terms j, |coeff j i| ≤ C
  word : ∀ j, ∀ i ∈ terms j, ∃ n : ℕ, n ≤ N ∧
    ∃ p : Fin n → ↥(inside j), FSM.net (fun e : inside j => tau l e.val) p = perm j i

def envelope (t C : ℝ) (N : ℕ) := C * ∑ n ∈ range (N+1), (n.factorial:ℝ) / t^n

def entryWeight (l : ℕ) (β t a : ℝ) (k : ℕ) (x : Perm (X l)) :=
  ∑ y, FSM.ww (tau l) (β/2-t) y * marked univ (-a) k (y * x)

def singleTerm {B G : Finset (X l)} {q N : ℕ} {C : ℝ} (P : Expansion B G q C N)
    (β t a : ℝ) (k : ℕ) (j : ↥G) :=
  FSM.totf (fun e : ↥(free B G {j}) => tau l e.val) t
    (fun x => ∑ i ∈ P.terms j, P.coeff j i * entryWeight l β t a k (x * P.perm j i))

end FTOD.EndWindow
