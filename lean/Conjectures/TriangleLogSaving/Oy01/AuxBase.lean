import Conjectures.TriangleLogSaving.Ou01
namespace OWaux
open Finset PairErasure
open scoped Classical
noncomputable section
abbrev Cuts := Finset (Finset ℕ)
def eqD (w v : ℕ → ℝ) := ∀ x ∈ D, w x = v x
def same (S : Cuts) (w v : ℕ → ℝ) := ∀ C ∈ S, (obs C w)^2 = (obs C v)^2
def diff (S : Cuts) (w v : ℕ → ℝ) := S.filter fun C => obs C w ≠ obs C v
def exactSet (S F : Cuts) := ∃ w v, Pos w ∧ Pos v ∧ ¬ eqD w v ∧ same S w v ∧ diff S w v = F
def modes (S : Cuts) (n : ℕ) := (S.powersetCard n).filter (exactSet S)
def balanced (F : Cuts) := ∃ m, Pos m ∧ ∀ U ∈ F, obs U m = 0
def exactDir (F : Cuts) := ∃ d : ℕ → ℝ, ∀ i ∈ I, lin d i ≠ 0 ↔ row i ∈ F
end
end OWaux
