import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagMatrixDescent
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHullClosure
namespace LiuGlobalTransfer.Parabolic.Hull
open ICv MvPolynomial
set_option maxHeartbeats 5000000
variable {n m : ℕ} {B F : Type} [Field B] [Field F] [Algebra F B]
def SepPoly (F : Type) [Field F] [Algebra F B] (f : Poly n B) := ∀ i, IsSeparable F (f.coeff i)
theorem sepLift (f : Poly n B) (h : SepPoly F f) :
    ∃ a : Poly n (separableClosure F B), MvPolynomial.map (algebraMap (separableClosure F B) B) a = f := by
  let c := fun i => (⟨f.coeff i,mem_separableClosure_iff.mpr (h i)⟩ : separableClosure F B)
  refine ⟨∑ i ∈ f.support, monomial i (c i),?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (MvPolynomial.as_sum f).symm

theorem sepBind (v : Z (Fin m) → Poly n B) (hv : ∀ i, SepPoly F (v i))
    (f : Poly m B) (hf : SepPoly F f) : SepPoly F (bind₁ v f) := by
  choose w hw using fun i => sepLift _ (hv i)
  obtain ⟨a,ha⟩ := sepLift _ hf
  have e := map_bind₁ (algebraMap (separableClosure F B) B) w a
  simp_rw [hw,ha] at e
  intro i
  rw [← e,coeff_map]
  exact mem_separableClosure_iff.mp ((bind₁ w a).coeff i).property

def Charts (F : Type) [Field F] [Algebra F B] {H : Subgroup (U n B)} {G : Subgroup (U m B)}
    (e : H ≃* G) := ∀ i, ∃ f : Poly n B, SepPoly F f ∧ ∀ x : H, eval (coord x.val) f = coord (e x).val i

theorem pullback {H : Subgroup (U n B)} {G : Subgroup (U m B)}
    {e : H ≃* G} (h : Charts F e) :
    ∃ r : Poly m B →+* Poly n B, (∀ f, SepPoly F f → SepPoly F (r f)) ∧
      ∀ f, ∀ x : H, eval (coord x.val) (r f) = eval (coord (e x).val) f := by
  choose v hv he using h
  refine ⟨(bind₁ v).toRingHom,sepBind v hv,?_⟩
  intro f x
  change eval _ (bind₁ v f) = _
  induction f using MvPolynomial.induction_on with
  | C a => rw [bind₁_C_right,eval_C,eval_C]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i ha => rw [map_mul,map_mul,map_mul,ha,bind₁_X_right,he,eval_X]
#print axioms sepBind
#print axioms pullback
end LiuGlobalTransfer.Parabolic.Hull
