import Mathlib

/-!
The pairing polynomial `B(u, v) = (u + v)^2 + u`, its iteration to k-tuples, and a
primitive recursive left inverse of the iteration.
-/

namespace QUR

/-- The pairing polynomial on natural numbers. -/
def bn (u v : ℕ) : ℕ := (u + v) ^ 2 + u

/-- First coordinate of the inverse of `bn`. -/
def bfst (p : ℕ) : ℕ := (Nat.unpair p).1

/-- Second coordinate of the inverse of `bn`. -/
def bsnd (p : ℕ) : ℕ := (Nat.unpair p).2 - (Nat.unpair p).1

lemma bn_zero_eq (u : ℕ) : bn u 0 = Nat.pair u 0 := by
  rw [Nat.pair, if_neg (Nat.not_lt_zero u), bn]
  ring

lemma bn_pos_eq (u v : ℕ) (hv : 0 < v) : bn u v = Nat.pair u (u + v) := by
  rw [Nat.pair, if_pos (by omega), bn]
  ring

@[simp] lemma bfst_bn (u v : ℕ) : bfst (bn u v) = u := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [bfst, bn_zero_eq, Nat.unpair_pair]
  · rw [bfst, bn_pos_eq u v hv, Nat.unpair_pair]

@[simp] lemma bsnd_bn (u v : ℕ) : bsnd (bn u v) = v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [bsnd, bn_zero_eq, Nat.unpair_pair]
    simp
  · rw [bsnd, bn_pos_eq u v hv, Nat.unpair_pair]
    simp

lemma bfst_primrec : Primrec bfst := Primrec.fst.comp Primrec.unpair

lemma bsnd_primrec : Primrec bsnd :=
  Primrec.nat_sub.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair)

/-- Iterated pairing of a k-tuple. -/
def pn : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, n => bn (n 0) (pn k (Fin.tail n))

/-- Left inverse of `pn`. -/
def dec : (k : ℕ) → ℕ → Fin k → ℕ
  | 0, _ => Fin.elim0
  | k + 1, e => Fin.cons (bfst e) (dec k (bsnd e))

lemma dec_pn : ∀ (k : ℕ) (n : Fin k → ℕ), dec k (pn k n) = n
  | 0, n => funext fun i => Fin.elim0 i
  | k + 1, n => by
    simp only [dec, pn, bfst_bn, bsnd_bn, dec_pn k]
    exact Fin.cons_self_tail n

lemma dec_apply_primrec : ∀ (k : ℕ) (i : Fin k), Primrec fun e => dec k e i
  | 0, i => Fin.elim0 i
  | k + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [dec] using bfst_primrec
    · have h := (dec_apply_primrec k j).comp bsnd_primrec
      simpa [dec] using h

lemma dec_primrec (k : ℕ) : Primrec (dec k) := by
  have h1 : Primrec₂ (fun (i : Fin k) (e : ℕ) => dec k e i) :=
    Primrec.fin_curry₁.2 (dec_apply_primrec k)
  have h2 : Primrec fun p : ℕ × Fin k => dec k p.1 p.2 := h1.comp Primrec.snd Primrec.fst
  exact Primrec.fin_curry.2 h2

/-- The pairing polynomial on integer polynomials. -/
noncomputable def bp {σ : Type} (a b : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := (a + b) ^ 2 + a

/-- Iterated pairing as an integer polynomial. -/
noncomputable def pp : (k : ℕ) → MvPolynomial (Fin k) ℤ
  | 0 => 0
  | k + 1 => bp (MvPolynomial.X 0) (MvPolynomial.rename Fin.succ (pp k))

lemma eval_pp : ∀ (k : ℕ) (n : Fin k → ℕ),
    MvPolynomial.eval (fun i => (n i : ℤ)) (pp k) = (pn k n : ℤ)
  | 0, n => by simp [pp, pn]
  | k + 1, n => by
    have h := eval_pp k (Fin.tail n)
    simp only [pp, pn, bp, bn, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    have e : ((fun i => (n i : ℤ)) ∘ Fin.succ) = fun i => ((Fin.tail n i : ℕ) : ℤ) := rfl
    rw [e, h]
    push_cast
    ring

/-- Evaluating an integer polynomial at integers inside `ℚ`. -/
lemma eval₂Hom_intCast {k : ℕ} (G : MvPolynomial (Fin k) ℤ) (n : Fin k → ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℚ) (fun i => (n i : ℚ)) G =
      ((MvPolynomial.eval n G : ℤ) : ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Int.cast_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Int.cast_mul, hp]

end QUR
