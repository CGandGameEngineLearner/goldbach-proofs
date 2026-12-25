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

open scoped ComplexConjugate

/-- Reflection correlation of an arbitrary finite real superposition. -/
private lemma reflect {ι : Type*} (S : Finset ι) (x : ι → ZMod N) (a : ι → ℝ)
    (h : ∀ i ∈ S, IsUnit (x i)) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * ((‖∑ i ∈ S, (a i : ℂ)*χ (x i)‖^2:ℝ):ℂ)) =
    (N.totient:ℂ) * ∑ i ∈ S, ∑ j ∈ S,
      if x i + x j = 0 then (a i:ℂ) * (a j:ℂ) else 0 := by
  simp only [Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,Complex.conj_ofReal]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have e := orth (h j hj) ((-1)*x i)
  rw [show (-1)*x i = -x i by ring] at e
  have eq : -x i = x j ↔ x i+x j = 0 := by rw [neg_eq_iff_add_eq_zero]
  simp only [eq] at e
  calc
    _ = ((a i:ℂ)*a j) * (∑ χ : DirichletCharacter ℂ N, χ (-x i)*conj (χ (x j))) := by
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [show -x i = -1*x i by ring,map_mul]
      ring
    _ = _ := by rw [e];split <;> ring

private lemma half {q : ℕ} [Fact q.Prime] {I : Finset ℕ}
    (h : I ⊆ Icc 1 ((q-1)/2)) {i : ℕ} (hi : i ∈ I) : IsUnit (i : ZMod q) := by
  obtain ⟨p,u⟩ := mem_Icc.mp (h hi)
  rw [isUnit_iff_ne_zero,Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt p (by omega)

private lemma vanishes {q : ℕ} [Fact q.Prime] {I : Finset ℕ} (a : ℕ → ℝ)
    (h : I ⊆ Icc 1 ((q-1)/2)) :
    (∑ χ : DirichletCharacter ℂ q, χ (-1) * ((‖∑ i ∈ I, (a i:ℂ)*χ (i:ZMod q)‖ ^ 2:ℝ):ℂ)) = 0 := by
  rw [reflect I (fun i => (i:ZMod q)) a (fun _ hi => half h hi)]
  suffices z : (∑ i ∈ I, ∑ j ∈ I, if (i:ZMod q)+j = 0 then (a i:ℂ) * a j else 0) = 0
    by rw [z,mul_zero]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ite_eq_right ?_
  obtain ⟨p,u⟩ := mem_Icc.mp (h hi)
  obtain ⟨r,v⟩ := mem_Icc.mp (h hj)
  rw [←Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

end CharacterSplit

open CharacterSplit Finset
open scoped ComplexConjugate



theorem Conjectures.Goldbach.RoughCharacterParityIsometryCovariance : (by
  classical
  exact
    ∀ (q : ℕ), Nat.Prime q → 3 ≤ q →
      ∀ (I J : Finset ℕ),
        I ⊆ Finset.Icc 1 ((q - 1) / 2) →
        J ⊆ Finset.Icc 1 ((q - 1) / 2) →
      ∀ (a b : ℕ → ℝ),
        let A : DirichletCharacter ℂ q → ℂ :=
          fun χ => ∑ m ∈ I, (a m : ℂ) * χ (m : ZMod q)
        let B : DirichletCharacter ℂ q → ℂ :=
          fun χ => ∑ n ∈ J, (b n : ℂ) * χ (n : ZMod q)
        let na2 : ℝ := ∑ m ∈ I, (a m) ^ 2
        let nb2 : ℝ := ∑ n ∈ J, (b n) ^ 2
        ((∑ χ : DirichletCharacter ℂ q, χ (-1) * ((‖A χ‖ ^ 2 : ℝ) : ℂ)) = 0 ∧
         (∑ χ : DirichletCharacter ℂ q, χ (-1) * ((‖B χ‖ ^ 2 : ℝ) : ℂ)) = 0) ∧
        (((∑ m₁ ∈ I, ∑ m₂ ∈ I, ∑ n₁ ∈ J, ∑ n₂ ∈ J,
            if ((m₁ * n₁ + m₂ * n₂ : ℕ) : ZMod q) = 0 then
              a m₁ * a m₂ * b n₁ * b n₂
            else 0 : ℝ) : ℂ) =
          (1 / ((q - 1 : ℕ) : ℂ)) *
            ∑ χ : DirichletCharacter ℂ q,
              χ (-1) * (((‖A χ‖ ^ 2 - na2) * (‖B χ‖ ^ 2 - nb2) : ℝ) : ℂ)) ∧
        (∀ χq : DirichletCharacter ℂ q,
          (∀ x : ZMod q, χq x = star (χq x)) →
          χq (-1) = -1 →
          ∀ m₁ ∈ I, ∀ m₂ ∈ I,
            (∑ n₁ ∈ J, ∑ n₂ ∈ J,
              if ((m₁ * n₁ + m₂ * n₂ : ℕ) : ZMod q) = 0 then
                χq (n₁ : ZMod q) * χq (n₂ : ZMod q)
              else 0) =
            -(χq (m₁ : ZMod q) * χq (m₂ : ZMod q)) *
              ((∑ n₁ ∈ J, ∑ n₂ ∈ J,
                if ((m₁ * n₁ + m₂ * n₂ : ℕ) : ZMod q) = 0 then (1 : ℝ) else 0 : ℝ) : ℂ))) := by
  classical
  intro q pq hq I J hI hJ a b A B ca cb
  letI : Fact q.Prime := ⟨pq⟩
  have a0 := vanishes a hI
  have b0 := vanishes b hJ
  refine ⟨⟨a0,b0⟩,?_,?_⟩
  · let X : ℕ × ℕ → ZMod q := fun p => (p.1:ZMod q)*p.2
    let w : ℕ × ℕ → ℝ := fun p => a p.1*b p.2
    have hx (p : ℕ × ℕ) (hp : p ∈ I ×ˢ J) : IsUnit (X p) :=
      (half hI (mem_product.mp hp).1).mul (half hJ (mem_product.mp hp).2)
    have h := reflect (I ×ˢ J) X w hx
    have tr (χ : DirichletCharacter ℂ q) :
        (∑ p ∈ I ×ˢ J, (w p:ℂ)*χ (X p)) = A χ * B χ := by
      simp only [A,B,w,X,sum_product,sum_mul,Complex.ofReal_mul,map_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have nz : (-1 : ZMod q) ≠ 1 := by
      intro e
      have u : ((2:ℕ) : ZMod q) = 0 := by
        rw [show (2:ℕ) = 1+1 by decide,Nat.cast_add,Nat.cast_one,←neg_eq_iff_add_eq_zero]
        exact e
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < q) ((ZMod.natCast_eq_zero_iff _ _).mp u)
    have s0 := orth (isUnit_one (M:=ZMod q)) (-1)
    simp only [map_one,mul_one,ite_eq_right nz] at s0
    have ce :
        (∑ χ : DirichletCharacter ℂ q, χ (-1) *
          (((‖A χ‖^2 - ca)*(‖B χ‖^2 - cb):ℝ):ℂ)) =
        ∑ χ : DirichletCharacter ℂ q, χ (-1)*((‖A χ * B χ‖^2:ℝ):ℂ) := by
      change (∑ χ : DirichletCharacter ℂ q, χ (-1) * ((‖A χ‖^2:ℝ):ℂ)) = 0 at a0
      change (∑ χ : DirichletCharacter ℂ q, χ (-1) * ((‖B χ‖^2:ℝ):ℂ)) = 0 at b0
      rw [← sub_zero (∑ χ : DirichletCharacter ℂ q, χ (-1)*((‖A χ * B χ‖^2:ℝ):ℂ))]
      have corr :
          (∑ χ : DirichletCharacter ℂ q, χ (-1) * ((‖A χ‖^2:ℝ):ℂ)) * cb +
          (∑ χ : DirichletCharacter ℂ q, χ (-1) * ((‖B χ‖^2:ℝ):ℂ)) * ca -
          (∑ χ : DirichletCharacter ℂ q, χ (-1)) * ca * cb = 0 := by rw [a0,b0,s0];ring
      conv_rhs => rhs; rw [← corr]
      simp only [sum_mul,←sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun χ _ => ?_
      simp only [Complex.ofReal_mul,Complex.ofReal_sub,norm_mul,mul_pow]
      ring
    simp_rw [tr] at h
    have nn : ((q-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show q-1 ≠ 0 by omega)
    rw [ce,h,Nat.totient_prime pq,←mul_assoc,one_div,inv_mul_cancel₀ nn,one_mul]
    simp only [sum_product,X,w,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
      Complex.ofReal_mul,Nat.cast_add,Nat.cast_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    split <;> ring
  intro χ hr odd m hm m' hm'
  have sq {x : ZMod q} (h : IsUnit x) : χ x * χ x = 1 := by
    obtain ⟨u,rfl⟩ := h
    have eq : χ u = conj (χ u) := hr _
    conv_lhs => rhs; rw [eq]
    rw [Complex.mul_conj,←Complex.sq_norm,χ.unit_norm_eq_one]
    norm_num
  simp only [Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun n hn => sum_congr rfl fun n' hn' => ?_
  split
  next e =>
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at e
    have eq := congrArg χ (eq_neg_of_add_eq_zero_left e)
    rw [show -((m':ZMod q)*n') = -1*((m':ZMod q)*n') by ring,map_mul,map_mul,map_mul,odd] at eq
    rw [Complex.ofReal_one,mul_one]
    calc
      _ = χ m * (χ m * χ n) * χ n' := by rw [←mul_assoc,sq (half hI hm),one_mul]
      _ = _ := by rw [eq];linear_combination -χ m * χ m' * sq (half hJ hn')
  · simp
