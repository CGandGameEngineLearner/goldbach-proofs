import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup027

-- First
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

open Sound

open ErdosStraus.PrimeEstimates.Mertens

lemma msmall (N : ℕ) : small N = primesUpTo N := by
  ext p
  rw [mem_small,mem_primesUpTo]

lemma first_twice : ∀ᶠ N : ℕ in atTop,
    ∑ p ∈ small N, Real.log p / p ≤ 2*Real.log N := by
  obtain ⟨C,_,h⟩ := mertensFirst
  have hN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hN.eventually_ge_atTop C] with N hn hc
  have hh := (abs_le.mp (h N (by exact_mod_cast hn))).2
  rw [Nat.floor_natCast,← msmall] at hh
  linarith
end Sift

end DM
end
