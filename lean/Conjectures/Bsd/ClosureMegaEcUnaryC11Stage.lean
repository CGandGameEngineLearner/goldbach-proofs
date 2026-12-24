import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp

open Conjectures.Bsd.MegaEcMrp.C11EC
open scoped Matrix

theorem Conjectures.Bsd.ClosureMegaEcUnaryC11Stage : (∀ [Conjectures.Bsd.MegaEcMrp.Curve.RR] [Conjectures.Bsd.MegaEcMrp.UnaryCover] [Conjectures.Bsd.MegaEcMrp.UnaryStable], Conjectures.Bsd.MegaEcMrp.C11EC.StageAPI) := by
  intro _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro I _ s t p q c hn hp hq
    exact ⟨hp,hq,hn⟩
  · intro I _ s t
    change (s.D + s.Aᵀ * t.T * s.A)ᵀ = s.D + s.Aᵀ * t.T * s.A
    have hD : s.Dᵀ=s.D := s.symm
    have hT : t.Tᵀ=t.T := t.symm
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,hD,hT,Matrix.mul_assoc]
  · intro I _ s t u
    simp only [qval,Label.B,Matrix.add_mulVec,dotProduct_add]
    congr 1
    rw [Matrix.mul_assoc,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,←Matrix.mulVec_mulVec]
