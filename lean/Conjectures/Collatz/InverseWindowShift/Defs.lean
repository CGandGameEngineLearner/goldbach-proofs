import Conjectures.Collatz.InverseWindowShift.Radius.Layer

namespace IWIN
open Branch26 Finset IRAD

def pool (n y : ℕ) := (Ico (2^n) (2^(n+1))).filter fun x => X n x = y

def win (m a : ℕ) (S : Finset ℕ) := S.filter fun x => a ≤ x ∧ x < a + 2^m

def sep {p : ℕ} (m : ℕ) (a : Fin p → ℕ) :=
  ∀ i j : Fin p, i < j → a i + 2^m ≤ a j

noncomputable def mass (l k : ℕ) : ℝ := (l.choose k : ℝ) / (q k : ℝ)
end IWIN
