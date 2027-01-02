import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeStableRoute
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHullClosure
namespace LiuGlobalTransfer.Prime
open ICv MvPolynomial Parabolic.Hull
set_option maxHeartbeats 5000000
variable {n : ℕ} {B : Type} [Field B]
def Path (a : Bˣ → U n B) := a 1 = 1 ∧ ∀ i : Z (Fin n),
    ∃ (d : ℕ) (f : Polynomial ℤ), ∀ t : Bˣ,
      t.val ^ d * coord (a t) i = f.eval₂ (Int.castRingHom B) t.val

def Laurent (a : Bˣ → B) := ∃ (d : ℕ) (f : Polynomial B), ∀ t : Bˣ,
    t.val ^ d * a t = f.eval t.val

theorem Laurent.add {a b : Bˣ → B} (ha : Laurent a) (hb : Laurent b) :
    Laurent (fun t => a t + b t) := by
  obtain ⟨d,f,hf⟩ := ha
  obtain ⟨e,g,hg⟩ := hb
  refine ⟨d+e,Polynomial.X^e*f + Polynomial.X^d*g,fun t => ?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    ← hf,← hg,pow_add]
  ring
theorem Laurent.mul {a b : Bˣ → B} (ha : Laurent a) (hb : Laurent b) :
    Laurent (fun t => a t * b t) := by
  obtain ⟨d,f,hf⟩ := ha
  obtain ⟨e,g,hg⟩ := hb
  refine ⟨d+e,f*g,fun t => ?_⟩
  simp only [Polynomial.eval_mul,← hf,← hg,pow_add]
  ring
theorem Path.regular {a : Bˣ → U n B} (h : Path a) (f : Poly n B) :
    Laurent (fun t => eval (coord (a t)) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,Polynomial.C c,fun t => by simp⟩
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X]
    apply hf.mul
    obtain ⟨d,p,hp⟩ := h.2 i
    exact ⟨d,p.map (Int.castRingHom B),fun t => by rw [Polynomial.eval_map,hp]⟩
theorem Path.irreducible [Infinite B] {a : Bˣ → U n B} (h : Path a) :
    Irr (Set.range a) := by
  intro f g fg
  obtain ⟨d,p,hp⟩ := h.regular f
  obtain ⟨e,q,hq⟩ := h.regular g
  have z : Polynomial.X * (p*q) = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases hx : x = 0
    · rw [hx,zero_mul]
    let t := Units.mk0 x hx
    have eq := fg (a t) ⟨t,rfl⟩
    rw [map_mul] at eq
    change t.val * (p*q).eval t.val = 0
    rw [Polynomial.eval_mul,← hp,← hq]
    rcases mul_eq_zero.mp eq with z|z <;> simp [z]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left Polynomial.X_ne_zero) with z|z
  · left
    rintro _ ⟨t,rfl⟩
    exact (mul_eq_zero.mp ((hp t).trans (by rw [z,Polynomial.eval_zero]))).resolve_left
      (pow_ne_zero _ t.ne_zero)
  · right
    rintro _ ⟨t,rfl⟩
    exact (mul_eq_zero.mp ((hq t).trans (by rw [z,Polynomial.eval_zero]))).resolve_left
      (pow_ne_zero _ t.ne_zero)
#print axioms Path.irreducible
end LiuGlobalTransfer.Prime
