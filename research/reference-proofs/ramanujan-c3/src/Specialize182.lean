import Mod182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

theorem extend_poly (I : Ideal R) [IsAdicComplete I R] (φ : Polynomial k →+* R)
    (h : φ Polynomial.X ∈ I) (p : Polynomial k) :
    adicEval I φ h p = φ p := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  rw [SModEq.sub_mem,Ideal.smul_top_eq_map]
  simp only [Algebra.algebraMap_self,Ideal.map_id]
  apply (Ideal.Quotient.eq (I := I^n)).mp
  rw [adicEval,IsAdicComplete.mk_liftRingHom]
  exact truncated _ (nilpotent_mod I φ h n) p

variable (I : Ideal R) [IsAdicComplete I R] (j : k →+* R) (u : R) (hu : u ∈ I)
def develop (hu : u ∈ I) : PowerSeries k →+* R :=
  adicEval I (Polynomial.eval₂RingHom j u) (by simpa using hu)

theorem develop_X : develop I j u hu X = u := by
  rw [← Polynomial.coe_X,develop,extend_poly]
  simp

theorem develop_C (a : k) : develop I j u hu (C a) = j a := by
  rw [← Polynomial.coe_C,develop,extend_poly]
  simp
#print axioms develop_C
#print axioms develop_X
