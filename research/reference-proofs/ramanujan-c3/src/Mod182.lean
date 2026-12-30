import Nil182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

variable (I : Ideal R) (φ : Polynomial k →+* R) (h : φ Polynomial.X ∈ I)
def reduce (n : ℕ) := (Ideal.Quotient.mk (I^n)).comp φ

include h in
theorem nilpotent_mod (n : ℕ) : reduce I φ n Polynomial.X ^ n = 0 := by
  rw [reduce,RingHom.comp_apply,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow h _

def residueEval (h : φ Polynomial.X ∈ I) (n : ℕ) :=
  nilEval (reduce I φ n) (nilpotent_mod I φ h n)

include h in
theorem compatibility {m n : ℕ} (hm : m ≤ n) :
    (Ideal.Quotient.factorPow I hm).comp (residueEval I φ h n) = residueEval I φ h m := by
  apply RingHom.ext
  intro x
  change reduce I φ m (x.trunc n) = reduce I φ m (x.trunc m)
  rw [← truncated _ (nilpotent_mod I φ h m) (x.trunc n),trunc_trunc_of_le x hm]

def adicEval [IsAdicComplete I R] (h : φ Polynomial.X ∈ I) :=
  IsAdicComplete.liftRingHom I (residueEval I φ h) (fun e => compatibility I φ h e)
#print axioms adicEval
