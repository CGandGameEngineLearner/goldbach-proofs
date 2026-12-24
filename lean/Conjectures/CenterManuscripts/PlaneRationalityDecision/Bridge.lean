import Mathlib
import Conjectures.CenterManuscripts.PlaneRationalityDecision.Normalize
import Conjectures.CenterManuscripts.PlaneRationalityDecision.Constraints

/- SPDX-License-Identifier: Apache-2.0
   Transfer along the purely transcendental subfield of the auxiliary cubic. -/
open Conjectures.CenterManuscripts.PlaneHighAux
open Polynomial IntermediateField WeierstrassCurve
open scoped Polynomial.Bivariate
noncomputable section
namespace RatPlaneA

variable (E : Affine K)
def embed : F →ₐ[K] E.FunctionField :=
  (K⟮U E⟯).val.comp (RatFunc.algEquivOfTranscendental (U E) (trU E)).toAlgHom

theorem on_poly (p : K[X]) :
    embed E (algebraMap K[X] F p) = aeval (U E) p := by
  change (K⟮U E⟯).val (RatFunc.algEquivOfTranscendental (U E) (trU E)
    (algebraMap K[X] (RatFunc K) p)) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algHom_apply]
  rfl

def func (r : FracData K) : F :=
  algebraMap K[X] F r.p / algebraMap K[X] F r.d

theorem val_eq (r : FracData K) (hr : r.q = 0) :
    r.value E = embed E (func r) := by
  rw [FracData.value, hr, map_zero, zero_mul, add_zero, func, map_div₀, on_poly, on_poly]

theorem nonconst (r : FracData K) (hr : r.q = 0) (hd : r.d ≠ 0) :
    r.varying ↔ ¬ IsAlgebraic K (func r) := by
  rw [r.varying_iff (curve 1 1) hd, val_eq _ _ hr,
    isAlgebraic_algHom_iff _ (embed _).injective]

theorem relatesE (x y : E.FunctionField) (l : Input) :
    aevalAeval x y (bi K l) = MvPolynomial.aeval ![x,y] (sparse l) := by
  have h := bi_at (K := K) ![x,y] l
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom] at h
  rw [MvPolynomial.aeval_eq_eval₂Hom, Subsingleton.elim (algebraMap ℤ E.FunctionField)
    ((algebraMap K E.FunctionField).comp (Int.castRingHom K))]
  exact h

theorem on_input (l : Input) (r s : FracData K) (hr : r.q = 0) (hs : s.q = 0) :
    MvPolynomial.aeval ![r.value E,s.value E] (sparse l) = 0 ↔
      aevalAeval (func r) (func s) (bi K l) = 0 := by
  rw [val_eq E r hr,val_eq E s hs,← relatesE,rel_move]
  exact map_eq_zero_iff (embed E) (embed E).injective

def frac (x : F) : FracData K := ⟨x.num,0,x.denom⟩

theorem func_frac (x : F) : func (frac x) = x := RatFunc.num_div_denom x

theorem sized (l : Input) (x : F) (h : max x.num.natDegree x.denom.natDegree ≤ weight l) :
    small (bound l) (frac x) := by
  simp only [small,frac,bound,natDegree_zero]
  omega

theorem criterion (l : Input) (ha : absolute l) : narrow l ↔ parametric l := by
  constructor
  · rintro ⟨a,b,r,s,_,_,hr,hs,ht,hz⟩
    obtain ⟨_,hd,hf,hv⟩ := ht
    rw [nonconst r hr hd,nonconst s hs hf] at hv
    exact ⟨func r,func s,(relatesF (func r) (func s) l).symm.trans
      ((on_input _ l r s hr hs).mp hz),fun e => hv.elim (· e.1) (· e.2)⟩
  · intro h
    obtain ⟨x,y,hz,hv,hg⟩ := normalized l h
    have hp : bi K l ≠ 0 := by
      intro e
      have hne : Irreducible (MvPolynomial.map (Int.castRingHom K) (sparse l)) := ha
      exact hne.ne_zero (by rw [← bi_image,e,map_zero])
    have hx := (coord x y hg _ hp hz).trans (bi_deg K l).1
    have hy := (coord y x (fun L h₁ h₂ => hg L h₂ h₁) _
      (mt (map_eq_zero_iff _ Bivariate.swap.injective).mp hp)
      ((Bivariate.aevalAeval_swap _ _ _).trans hz)).trans (bi_deg K l).2
    refine ⟨1,1,frac x,frac y,sized l x hx,sized l y hy,rfl,rfl,
      ⟨?_,RatFunc.denom_ne_zero x,RatFunc.denom_ne_zero y,?_⟩,?_⟩
    · rw [Code.delta_short]
      norm_num
    · rw [nonconst _ rfl (RatFunc.denom_ne_zero x),nonconst _ rfl (RatFunc.denom_ne_zero y),
        func_frac,func_frac]
      exact not_and_or.mp hv
    · rw [on_input _ _ _ _ rfl rfl,func_frac,func_frac]
      exact hz

end RatPlaneA
