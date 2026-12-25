import Mathlib
import Conjectures.CenterManuscripts.PunctureConstantDescent.Core

namespace PunctureDensity

open MvPolynomial

variable {F σ τ : Type} [Field F]

/-- Clear one common denominator for an arbitrary polynomial test on a rational image. -/
lemma clear (D : MvPolynomial σ F) (N : τ → MvPolynomial σ F) (g : MvPolynomial τ F) :
    ∃ (n : ℕ) (q : MvPolynomial σ F), ∀ (w : σ → F) (p : τ → F),
      (∀ i, eval w (N i) = eval w D * p i) → eval w q = eval w D ^ n * eval p g := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add f g hf hg =>
    obtain ⟨n,q,hq⟩ := hf
    obtain ⟨m,r,hr⟩ := hg
    refine ⟨n + m, D ^ m * q + D ^ n * r, ?_⟩
    intro w p h
    simp only [map_add, map_mul, map_pow, hq w p h, hr w p h, pow_add]
    ring
  | mul_X f i hf =>
    obtain ⟨n,q,hq⟩ := hf
    refine ⟨n+1, q * N i, ?_⟩
    intro w p h
    rw [map_mul, hq w p h, h i, pow_succ, map_mul, eval_X]
    ring

/-- A product of infinite sets suffices to detect vanishing on a rational image. -/
theorem grid (D : MvPolynomial σ F) (N : τ → MvPolynomial σ F)
    (S : σ → Set F) (hS : ∀ i, (S i).Infinite) (g : MvPolynomial τ F)
    (h : ∀ w ∈ Set.pi Set.univ S, ∃ p : τ → F, eval p g = 0 ∧
      ∀ i, eval w (N i) = eval w D * p i) (w : σ → F) (p : τ → F)
    (hne : eval w D ≠ 0) (hp : ∀ i, eval w (N i) = eval w D * p i) :
    eval p g = 0 := by
  obtain ⟨n, q, hq⟩ := clear D N g
  have hzero : q = 0 := by
    apply MvPolynomial.funext_set S hS
    intro x hx
    obtain ⟨y, hy, hy'⟩ := h x hx
    rw [hq x y hy', hy, mul_zero, map_zero]
  have hh := hq w p hp
  rw [hzero, map_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hne)

open Punc

lemma directions (K : Type) [Field K] {m : ℕ} (hm : 0 < m)
    {a : RatFunc K} (ha : a ≠ 0) :
    (Set.range fun n : ℕ => a * (1 - (RatFunc.X : RatFunc K) ^ m) ^ n).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j h
  have he : ((1 - Polynomial.X ^ m : Polynomial K) ^ i) = (1 - Polynomial.X ^ m) ^ j := by
    apply RatFunc.algebraMap_injective
    simp only [map_pow, map_sub, map_one, RatFunc.algebraMap_X]
    exact mul_left_cancel₀ ha h
  have hd : (1 - Polynomial.X ^ m : Polynomial K).natDegree = m := by
    rw [← Polynomial.natDegree_neg, neg_sub, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hn := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hd] at hn
  exact Nat.mul_right_cancel hm hn

theorem surface (a b c : F) (hc : c ≠ 0) (S : Fin 2 → Set F)
    (hS : ∀ i, (S i).Infinite) (g : MvPolynomial (Fin 3) F)
    (h : ∀ w ∈ Set.pi Set.univ S, ∃ p : Fin 3 → F, eval p g = 0 ∧
      p 1 * p 0 * (a - b * p 0 + c * p 2) = 1 ∧
      a - b * p 0 + c * p 2 = w 0 ∧ p 0 = w 1)
    (p : Fin 3 → F) (hp : p 1 * p 0 * (a - b * p 0 + c * p 2) = 1) :
    eval p g = 0 := by
  let D : MvPolynomial (Fin 2) F := X 0 * X 1
  let N : Fin 3 → MvPolynomial (Fin 2) F :=
    ![D * X 1, 1, D * C c⁻¹ * (X 0 - C a + C b * X 1)]
  have liftPt (w : Fin 2 → F) (q : Fin 3 → F)
      (hq : q 1 * q 0 * (a - b * q 0 + c * q 2) = 1)
      (hu : a - b * q 0 + c * q 2 = w 0) (hv : q 0 = w 1) :
      ∀ i, eval w (N i) = eval w D * q i := by
    intro i
    fin_cases i <;> simp [N, D, ← hu, ← hv]
    · linear_combination -hq
    · field_simp
      ring
  refine grid D N S hS g ?_ ![a - b * p 0 + c * p 2, p 0] p ?_ (liftPt _ _ hp rfl rfl)
  · intro w hw
    obtain ⟨q,hg,hq,hu,hv⟩ := h w hw
    exact ⟨q,hg,liftPt _ _ hq hu hv⟩
  · have hne : (a - b * p 0 + c * p 2) * p 0 ≠ 0 := by
      intro he
      have := calc
        (1 : F) = _ := hp.symm
        _ = p 1 * ((a - b * p 0 + c * p 2) * p 0) := by ring
        _ = 0 := by rw [he, mul_zero]
      exact one_ne_zero this
    simpa [D] using hne

end PunctureDensity

open Punc PunctureDensity


theorem Conjectures.CenterManuscripts.PunctureDenseSolutions : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ (B : Finset ℕ) (c : Polynomial ℤ) (m k r : ℕ), B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ Odd p) ∧ 0 < m ∧ 0 < k ∧ 0 < r ∧ let T := (RatFunc.X : RatFunc ℚ); let L := Algebra.adjoin ℤ (({T} : Set (RatFunc ℚ)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' (B : Set ℕ)); let sol := fun (e : ℕ) (x y z : RatFunc ℚ) => x*y*(Polynomial.aeval T c + e*T^m-T^k*x+T^(2*r)*z) = 1; ∀ e : ℕ, let Z := fun p : Fin 3 → RatFunc ℚ => sol e (p 0) (p 1) (p 2); (W e ↔ ∃ p, Z p ∧ ∀ i, p i ∈ L) ∧ ∀ g : MvPolynomial (Fin 3) (RatFunc ℚ), W e → (∀ p, Z p → (∀ i, p i ∈ L) → MvPolynomial.eval p g = 0) → ∀ p, Z p → MvPolynomial.eval p g = 0) := by
  intro W hW
  obtain ⟨G⟩ := build_primeGrid hW.1 3 le_rfl
  let B := insert G.pStar G.Bsmall
  refine ⟨B, G.cPoly + Polynomial.X ^ G.k, G.m, G.k, G.r, ⟨G.pStar, Finset.mem_insert_self ..⟩,
    ?_, G.hm_pos, G.hk_pos, G.hr_pos, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact G.hpStar_prime
    · exact G.hB_prime p hp
  intro T L sol e Z
  let a := Polynomial.aeval T (G.cPoly + Polynomial.X ^ G.k) + e * T ^ G.m
  let b := T ^ G.k
  let c := T ^ (2 * G.r)
  let Q := fun x z => a - b * x + c * z
  have tail (x z : RatFunc ℚ) :
      Polynomial.aeval T G.cPoly + e * T ^ G.m +
        (∑ i : Fin 1, T ^ (shiftK G.k (i.val + 1)) * (1-x)) + T ^ (2 * G.r) * z = Q x z := by
    simp [Q, a, b, c, shiftK]
    ring
  have point (p : Fin 3 → RatFunc ℚ) : Z p ↔ p 1 * p 0 * Q (p 0) (p 2) = 1 := by
    rw [mul_comm (p 1)]
  have realize (hw : W e) :
      ∃ v : Fin 2 → RatFunc ℚ, (∀ i, v i ≠ 0) ∧ ∀ n : Fin 2 → ℕ,
        ∃ p : Fin 3 → RatFunc ℚ, Z p ∧ (∀ i, p i ∈ L) ∧
          Q (p 0) (p 2) = v 0 * (1 - T ^ G.pStar) ^ n 0 ∧
          p 0 = v 1 * (1 - T ^ G.pStar) ^ n 1 := by
    obtain ⟨v, _, h⟩ := core_backward G ℚ (t := 1) le_rfl le_rfl hw
    refine ⟨v, ?_, ?_⟩
    · obtain ⟨z, _, _, _, hz, he⟩ := h 0
      unfold solArity at hz
      rw [he, Fin.prod_univ_one] at hz
      intro i hi
      fin_cases i
      · change v 0 = 0 at hi
        simp [hi] at hz
      · change v 1 = 0 at hi
        simp [show (0 : Fin 1).succ = 1 by rfl, hi] at hz
    · intro n
      let w := fun i => v i * (1 - T ^ G.pStar) ^ n i
      obtain ⟨z, hx, hy, hzl, hs, he⟩ := h (fun i => n i)
      simp only [zpow_natCast] at hx hy hs he
      let y := (∏ i, w i)⁻¹
      refine ⟨![w 1, y, z], (point _).mpr ?_, ?_, ?_, rfl⟩
      · change y * (∏ i : Fin 1, w i.succ) * (Polynomial.aeval T G.cPoly + e * T ^ G.m +
          (∑ i : Fin 1, T ^ (shiftK G.k (i.val + 1)) * (1 - w i.succ)) + T ^ (2 * G.r) * z) = 1 at hs
        rw [Fin.prod_univ_one, Fin.sum_univ_one] at hs
        change y * w 1 * Q (w 1) z = 1
        rw [← tail, Fin.sum_univ_one]
        exact hs
      · intro i
        fin_cases i
        · exact hx 0
        · exact hy
        · exact hzl
      · change Q (w 1) z = w 0
        rw [← tail, Fin.sum_univ_one]
        rw [Fin.sum_univ_one] at he
        exact he
  constructor
  · constructor
    · intro hw
      obtain ⟨v, _, h⟩ := realize hw
      obtain ⟨p,hp,hl,_⟩ := h 0
      exact ⟨p,hp,hl⟩
    · rintro ⟨p,hp,hl⟩
      have inc : (L : Set (RatFunc ℚ)) ⊆ (Dring ℚ ((B : Set ℕ) ∪ ∅) : Set _) := by
        rw [Set.union_empty]
        exact Lring_le_Dring ℚ _
      refine (core_forward_and_descent G G.hk_ge4 ∅ (by simp) (t := 1) le_rfl le_rfl e
        (x := fun _ => p 0) (y := p 1) (z := p 2)
        (fun _ => inc (hl 0)) (inc (hl 1)) (inc (hl 2)) ?_).1
      unfold solArity
      rw [Fin.prod_univ_one]
      exact (tail (p 0) (p 2)) ▸ ((point p).mp hp)
  · intro g hw hv p hp
    obtain ⟨v,hn,h⟩ := realize hw
    let S := fun i => Set.range fun n : ℕ => v i * (1 - T ^ G.pStar) ^ n
    refine surface a b c (pow_ne_zero _ RatFunc.X_ne_zero) S
      (fun i => directions ℚ G.hpStar_prime.1.pos (hn i)) g ?_ p ((point p).mp hp)
    intro w hw'
    have mem (i : Fin 2) : ∃ n : ℕ, v i * (1 - T ^ G.pStar) ^ n = w i :=
      hw' i (Set.mem_univ i)
    choose n he using mem
    obtain ⟨q,hq,hl,hs,ht⟩ := h n
    exact ⟨q,hv q hq hl,(point q).mp hq,hs.trans (he 0),ht.trans (he 1)⟩
