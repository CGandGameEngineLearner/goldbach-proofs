import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspSupportDescent
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspMeasuredIntrinsic
namespace LiuGlobalTransfer.Parabolic
open ICv MvPolynomial
set_option maxHeartbeats 4000000
variable {I B F : Type} [Fintype I] [DecidableEq I] [Field F] [Field B] [Algebra F B]
theorem frobeniusSeparable (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p]
    (x : B) (hx : frobenius B p x = x) : IsSeparable F x := by
  by_cases h : x = 0
  · rw [h]; apply (Polynomial.separable_X (R:=F)).of_dvd; exact minpoly.dvd F _ (Polynomial.aeval_X _)
  have hp := (Fact.out : p.Prime).one_lt
  have hn : ¬ p ∣ p - 1 := fun q => by have := Nat.le_of_dvd (by omega : 0 < p-1) q; omega
  apply (Polynomial.separable_X_pow_sub_C' p (p-1) (1:F) hn one_ne_zero).of_dvd
  apply minpoly.dvd
  rw [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_one,sub_eq_zero]
  apply mul_right_cancel₀ h
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),one_mul]
  exact hx

theorem primeEquations [IsAlgClosed B] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p]
    {S : Set (MvPolynomial (Z I) ℤ)} {G₀ : Subgroup (G I B)}
    (eq : ∀ x, x ∈ G₀ ↔ good S x)
    (f : MvPolynomial (Z I) B) (hf : ∀ x ∈ G₀, eval (coord x) f = 0) :
    f ∈ Ideal.span {q : MvPolynomial (Z I) B |
      (∀ x ∈ G₀, eval (coord x) q = 0) ∧ ∀ i, IsSeparable F (q.coeff i)} := by
  let T := coord '' (G₀ : Set (G I B))
  have van (q : MvPolynomial (Z I) B) :
      (∀ a ∈ T, eval a q = 0) ↔ (∀ x ∈ G₀, eval (coord x) q = 0) :=
    ⟨fun h x hx => h _ ⟨x,hx,rfl⟩,by rintro h _ ⟨x,hx,rfl⟩; exact h x hx⟩
  have stable (q : MvPolynomial (Z I) B) (h : ∀ a ∈ T, eval a q = 0) :
      ∀ a ∈ T, eval a (MvPolynomial.map (frobenius B p) q) = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    let e := (frobeniusEquiv B p).symm.toRingHom
    let y := mp e x
    have hy : y ∈ G₀ := (eq y).mpr (go e ((eq x).mp hx))
    have c : (frobenius B p) ∘ coord y = coord x := by
      funext i
      have v : coord y i = e (coord x i) := by unfold coord; split <;> rfl
      rw [Function.comp_apply,v]
      exact (frobeniusEquiv B p).apply_symm_apply _
    rw [← c,← MvPolynomial.map_eval,(van q).mp h y hy,map_zero]
  have key := supportDescent T (frobenius B p) stable (IsSeparable F)
    (frobeniusSeparable p) f ((van f).mpr hf)
  simp_rw [van] at key
  exact key
#print axioms primeEquations
end LiuGlobalTransfer.Parabolic
