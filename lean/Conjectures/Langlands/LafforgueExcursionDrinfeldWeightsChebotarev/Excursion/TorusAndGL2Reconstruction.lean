
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Scalar
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Split
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.MatrixSemisimple


noncomputable section
namespace LFInfra.Excursion
variable {K G : Type*} [Field K] [Group G]
open Matrix

namespace Pseudo2.Split
variable {P : Pseudo2 K G} (s : Split P)

/-- The two off-diagonal coordinates, normalized at a nonzero pivot if one exists. -/
structure Factors (s : Split P) where
  x : G → K
  y : G → K
  pair : ∀ g h, x g * y h = s.c g h
  xmul : ∀ g h, x (g*h) = s.a g * x h + x g * s.b h
  ymul : ∀ g h, y (g*h) = y g * s.a h + s.b g * y h
  balanced : (∀ g, x g = 0 ∧ y g = 0) ∨ ∃ g h, x g ≠ 0 ∧ y h ≠ 0

def diagonal (h : ∀ g k, s.c g k = 0) : s.Factors where
  x _ := 0
  y _ := 0
  pair g k := by simp [h]
  xmul _ _ := by simp
  ymul _ _ := by simp
  balanced := .inl fun _ => ⟨rfl,rfl⟩

def pivot [CharZero K] (i j : G) (h : s.c i j ≠ 0) : s.Factors where
  x g := s.c g j
  y k := s.c i k / s.c i j
  pair g k := by rw [← mul_div_assoc, s.rankOne, mul_div_cancel_right₀ _ h]
  xmul g k := by rw [s.left, mul_comm (s.b k)]
  ymul g k := by rw [s.right]; ring
  balanced := .inr ⟨i,j,h,div_ne_zero h h⟩

def factor [CharZero K] : s.Factors := by
  classical
  by_cases h : ∀ g k, s.c g k = 0
  · exact s.diagonal h
  · push Not at h
    exact s.pivot _ _ h.choose_spec.choose_spec

namespace Factors
variable {s} (F : s.Factors)

lemma vanish (g : G) (h : ∀ k, s.c g k = 0 ∧ s.c k g = 0) :
    F.x g = 0 ∧ F.y g = 0 := by
  rcases F.balanced with H | ⟨i,j,hi,hj⟩
  · exact H g
  exact ⟨(mul_eq_zero.mp ((F.pair g j).trans (h j).1)).resolve_right hj,
    (mul_eq_zero.mp ((F.pair i g).trans (h i).2)).resolve_left hi⟩

def rep : G →* Mat2 K where
  toFun g := !![s.a g,F.x g;F.y g,s.b g]
  map_one' := by
    have h := F.vanish 1 (fun k => by simp [c, s.a_one])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, b, s.a_one, P.one]
    ring
  map_mul' g k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [F.pair, c]; ring
    · rw [F.xmul]
    · rw [F.ymul]
    · rw [mul_comm (F.y g), F.pair, s.swap]; ring

lemma trace (g : G) : (F.rep g).trace = P.t g := by
  simp [rep, Matrix.trace, Fin.sum_univ_two, b]

variable [CharZero K]

lemma determinant (g : G) : (F.rep g).det = P.d g := by
  simpa [rep, det_fin_two, F.pair] using s.prod_det g

lemma regular : F.rep s.u = !![s.l,0;0,s.m] := by
  have h := F.vanish s.u s.cu
  simp [rep, h, s.a_u, b, s.tr]

lemma semisimple : (linearRep F.rep).IsSemisimpleRepresentation := by
  apply MatrixCriterion.semisimple F.regular s.ne
  intro g i j
  fin_cases i <;> fin_cases j
  · exact fun h => ⟨g,h⟩
  · change F.x g ≠ 0 → ∃ k, F.y k ≠ 0
    rcases F.balanced with H | ⟨a,b,_,hb⟩
    · exact fun h => (h (H g).1).elim
    · exact fun _ => ⟨b,hb⟩
  · change F.y g ≠ 0 → ∃ k, F.x k ≠ 0
    rcases F.balanced with H | ⟨a,b,ha,_⟩
    · exact fun h => (h (H g).2).elim
    · exact fun _ => ⟨a,ha⟩
  · exact fun h => ⟨g,h⟩

end Factors

variable [CharZero K]

def reconstruct : G →* (Mat2 K)ˣ := s.factor.rep.toHomUnits

theorem reconstruction :
    (∀ g, (s.reconstruct g).val.trace = P.t g ∧ (s.reconstruct g).val.det = P.d g) ∧
    (linearRep ((Units.coeHom (Mat2 K)).comp s.reconstruct)).IsSemisimpleRepresentation :=
  ⟨fun g => ⟨s.factor.trace g, s.factor.determinant g⟩, s.factor.semisimple⟩

end Pseudo2.Split
end LFInfra.Excursion
