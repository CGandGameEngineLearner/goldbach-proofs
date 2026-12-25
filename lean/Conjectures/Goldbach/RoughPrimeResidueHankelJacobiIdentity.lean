import Mathlib

namespace CharacterSplit

open Finset
open scoped Classical

variable {N : ℕ} [NeZero N]

lemma orth {a : ZMod N} (ha : IsUnit a) (b : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, χ b * starRingEnd ℂ (χ a)) =
      if b = a then (N.totient:ℂ) else 0 := by
  simp only [eq_comm (a := b)]
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
  have h : Ring.inverse a = a⁻¹ := by
    exact ha.mul_left_inj.mp ((Ring.inverse_mul_cancel _ ha).trans (ZMod.inv_mul_of_unit _ ha).symm)
  apply sum_congr rfl
  intro χ _
  change χ b * star (χ a) = _
  rw [mul_comm, MulChar.star_apply', MulChar.inv_apply, h]

end CharacterSplit

namespace Hankel
open Finset
open scoped ComplexConjugate

/-- The transform has orthogonal columns up to one constant correlation term. -/
private lemma gram {α β : Type*} [DecidableEq β] (U : Finset α) (S : Finset β)
    (A : α → β → ℂ) (v : β → ℂ) (d e : ℝ)
    (g : ∀ i ∈ S, ∀ j ∈ S, (∑ x ∈ U, A x i * conj (A x j)) =
      (if i=j then (d:ℂ) else 0) - e) :
    ∑ x ∈ U, ‖∑ i ∈ S, A x i * v i‖^2 =
    d * (∑ i ∈ S, ‖v i‖^2) - e * ‖∑ i ∈ S, v i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_mul,Complex.sq_norm,
    ←Complex.mul_conj,map_sum,map_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have pair (j : β) (hj : j ∈ S) :
      (∑ x ∈ U, A x i*v i*(conj (A x j)*conj (v j))) =
        (if i=j then (d:ℂ) * (v i * conj (v i)) else 0) -
        (e:ℂ) * (v i * conj (v j)) := by
    calc
      _ = (∑ x ∈ U, A x i * conj (A x j)) * (v i*conj (v j)) := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [g i hi j hj];split <;> simp_all only [zero_mul,sub_mul]
  rw [sum_congr rfl pair,sum_sub_distrib]
  simp [hi]

variable {q : ℕ} [Fact q.Prime]

/-- Collapse a Hankel form to a single convolution, allowing any kernel. -/
private lemma collapse (f K : ZMod q → ℂ) :
    (∑ a, ∑ b, f a*f b*K (a+b)) =
      ∑ s, K s * ∑ a, f a*f (s-a) := by
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun s a => K s*(f a*f (s-a)))]
  refine sum_congr rfl fun a _ => ?_
  rw [←Equiv.sum_comp (Equiv.addLeft a) (fun s => K s*(f a*f (s-a)))]
  refine sum_congr rfl fun b _ => ?_
  simp [mul_comm]

private lemma translate (χ : DirichletCharacter ℂ q) (ne : χ ≠ 1) (i j : ZMod q) :
    (∑ x, χ (x+i) * conj (χ (x+j))) = (if i=j then ((q:ℝ):ℂ) else 0) - 1 := by
  have inv (x : ZMod q) : conj (χ x) = χ (x⁻¹) := by
    change star (χ x) = _
    rw [MulChar.star_apply',MulChar.inv_apply]
    simp
  have e (x : ZMod q) :
      χ (x+i) * conj (χ (x+j)) =
      χ (1+(i-j)*(x+j)⁻¹) - (if x = -j then 1 else 0) := by
    by_cases u : x = -j
    · subst x
      simp [MulChar.map_nonunit χ (not_isUnit_zero (M₀:=ZMod q))]
    rw [ite_eq_right u,sub_zero,inv,←map_mul]
    have nz : x+j ≠ 0 := fun e => u (eq_neg_of_add_eq_zero_left e)
    congr 1
    rw [show x+i = (x+j)+(i-j) by ring,add_mul,mul_inv_cancel₀ nz]
  simp_rw [e]
  rw [sum_sub_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true,Complex.ofReal_natCast]
  split
  next eq =>
    subst j
    simp [ZMod.card]
  next neq =>
    let E := ((Equiv.addRight j).trans (Equiv.inv (ZMod q))).trans
      ((Equiv.mulLeft₀ (i-j) (sub_ne_zero.mpr neq)).trans (Equiv.addLeft 1))
    have z : (∑ x, χ (1+(i-j)*(x+j)⁻¹)) = 0 :=
      (Equiv.sum_comp E χ).trans (MulChar.sum_eq_zero_of_ne_one ne)
    rw [z]

end Hankel

open Finset Hankel
open scoped ComplexConjugate



theorem Conjectures.Goldbach.RoughPrimeResidueHankelJacobiIdentity : (by
  classical
  exact
    ∀ (q : ℕ) [Fact (Nat.Prime q)], 3 ≤ q →
      ∀ (f : ZMod q → ℂ), f 0 = 0 →
        let eq : ZMod q → ℂ :=
          fun x => Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ))
        let fhat : ZMod q → ℂ :=
          fun a => ∑ r : ZMod q, f r * eq (a * r)
        let conv : ZMod q → ℂ :=
          fun s => ∑ r : ZMod q, f r * f (s - r)
        let Hψ : DirichletCharacter ℂ q → ZMod q → ZMod q → ℂ :=
          fun ψ r₁ r₂ => ψ (r₁ + r₂)
        ((∑ a : ZMod q, ‖fhat a‖ ^ 4) =
          (q : ℝ) * ∑ s : ZMod q, ‖conv s‖ ^ 2) ∧
        ((1 / ((q - 1 : ℕ) : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ ≠ 1),
              ‖∑ r₁ : ZMod q, ∑ r₂ : ZMod q, f r₁ * f r₂ * Hψ ψ r₁ r₂‖ ^ 2 =
          (∑ s ∈ (Finset.univ : Finset (ZMod q)).filter (fun s => s ≠ 0), ‖conv s‖ ^ 2) -
            (1 / ((q - 1 : ℕ) : ℝ)) *
              ‖∑ s ∈ (Finset.univ : Finset (ZMod q)).filter (fun s => s ≠ 0), conv s‖ ^ 2) ∧
        (∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 →
          (∀ v : ZMod q → ℂ,
            (∑ r₁ : ZMod q, ‖∑ r₂ : ZMod q, Hψ ψ r₁ r₂ * v r₂‖ ^ 2) =
              (q : ℝ) * (∑ r₂ : ZMod q, ‖v r₂‖ ^ 2) - ‖∑ r₂ : ZMod q, v r₂‖ ^ 2) ∧
          (∑ r₁ : ZMod q, ‖∑ r₂ : ZMod q, Hψ ψ r₁ r₂ * f r₂‖ ^ 2) ≤
            (q : ℝ) * ∑ r₂ : ZMod q, ‖f r₂‖ ^ 2 ∧
          ‖∑ r₁ : ZMod q, ∑ r₂ : ZMod q, f r₁ * f r₂ * Hψ ψ r₁ r₂‖ ≤
            Real.sqrt (q : ℝ) * ∑ r : ZMod q, ‖f r‖ ^ 2)) := by
  classical
  intro q _ hq f _ phase F C H
  have hp : q.Prime := Fact.out
  have pn : 0 < ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  have wt (χ : DirichletCharacter ℂ q) :
      (∑ a, ∑ b, f a*f b*H χ a b) = ∑ s, χ s*C s := collapse f χ
  refine ⟨?_,?_,?_⟩
  · let L : ZMod q → ZMod q → ℂ := fun x s => ZMod.stdAddChar (x*s)
    have coef (x : ZMod q) : F x ^ 2 = ∑ s, L x s * C s := by
      rw [←collapse f (L x),sq]
      have ph (s) : phase s = ZMod.stdAddChar s := by
        simpa [phase] using (ZMod.stdAddChar_coe (N:=q) (s.val:ℤ)).symm
      simp only [F,ph,L,mul_add,AddChar.map_add_eq_mul,sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have g := gram univ univ L C (q:ℝ) 0 (by
      intro i _ j _
      have t (x : ZMod q) : L x i * conj (L x j) = ZMod.stdAddChar (x*(i-j)) := by
        dsimp only [L]
        rw [← AddChar.map_neg_eq_conj,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
      simp_rw [t]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
      simp [ZMod.card,sub_eq_zero])
    simp only [zero_mul,sub_zero] at g
    rw [←g]
    exact sum_congr rfl fun x _ => by rw [←coef,norm_pow,←pow_mul]
  · let S := univ.filter (fun x : ZMod q => x ≠ 0)
    let U := univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)
    have g := gram U S (fun χ i => χ i) C ((q-1:ℕ):ℝ) 1 (by
      intro i hi j hj
      have a := isUnit_iff_ne_zero.mpr (mem_filter.mp hi).2
      have b := isUnit_iff_ne_zero.mpr (mem_filter.mp hj).2
      have u : U = univ.erase 1 := by ext; simp [U]
      rw [u,sum_erase_eq_sub (mem_univ _),CharacterSplit.orth b,Nat.totient_prime hp,
        MulChar.one_apply a,MulChar.one_apply b]
      simp)
    have wt' (χ : DirichletCharacter ℂ q) :
        (∑ a, ∑ b, f a*f b*H χ a b) = ∑ s ∈ S, χ s*C s := by
      rw [wt]
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro s hs no
      simp [S] at no
      subst s
      rw [MulChar.map_nonunit χ (not_isUnit_zero (M₀:=ZMod q)),zero_mul]
    simp_rw [wt']
    rw [g,one_mul,mul_sub,one_div,←mul_assoc,inv_mul_cancel₀ pn.ne',one_mul]
  intro χ hχ
  let T := fun v : ZMod q → ℂ => fun a => ∑ b, H χ a b*v b
  have eq (v : ZMod q → ℂ) :
      (∑ a, ‖T v a‖^2) = q*(∑ b, ‖v b‖^2) - ‖∑ b, v b‖^2 := by
    simpa only [one_mul] using gram univ univ (H χ) v (q:ℝ) 1
      (fun i _ j _ => by simpa only [Complex.ofReal_one] using translate χ hχ i j)
  have le := (eq f).trans_le (sub_le_self _ (sq_nonneg _))
  refine ⟨eq,le,?_⟩
  have e : (∑ a, ∑ b, f a*f b*H χ a b) = ∑ a, f a*T f a := by
    simp only [T,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖f i‖) (fun i => ‖T f i‖)).trans
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg _)).trans
  rw [Real.sqrt_mul (by positivity),mul_left_comm,Real.mul_self_sqrt (by positivity)]
