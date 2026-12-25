import Conjectures.Goldbach.DswBreachCut.Reflection.Closure02
import Conjectures.Goldbach.DswBreachCut.Reflection.Closure04
import Conjectures.Goldbach.DswBreachCut.Reflection.Final03
import Conjectures.Goldbach.DswBreachCut.Reflection.AnalyticCore
import Conjectures.Goldbach.DswBreachCut.Cusp.Selberg
import Conjectures.Goldbach.DswBreachCut.Cusp.Dispersion
import Conjectures.Goldbach.DswBreachCut.Cusp.Gram

-- Adapted from the verified proof by xiao-qiu-qiu, 4f319140d5.
-- Namespace and module paths changed for the progression bound.
-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.CompositeWeil
namespace BreachPort
section
/- Polynomial representatives and exact lowering of the common factor.
   We use the residue character and modular inverse of Changlong Du's Closure04. -/

namespace FruitG1.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
lemma eq_of_dvd_diff {M : F[X]} (hM : M.Monic) {u v : V F M.natDegree}
    (h : M ∣ u.val - v.val) : u = v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hne
  have hle := Polynomial.degree_le_of_dvd h hne
  rw [degree_eq_natDegree hM.ne_zero] at hle
  exact (not_lt_of_ge hle) ((degree_sub_le _ _).trans_lt
    (max_lt (Polynomial.mem_degreeLT.mp u.2) (Polynomial.mem_degreeLT.mp v.2)))

omit [Fintype F] in
private lemma digit_mem {A B : F[X]} (hA : A.Monic) (hB : B.Monic)
    (u : V F A.natDegree) (v : V F B.natDegree) :
    u.val + A * v.val ∈ V F (A*B).natDegree := by
  rw [hA.natDegree_mul hB]
  apply Polynomial.mem_degreeLT.mpr
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (Polynomial.mem_degreeLT.mp u.2).trans_le
      (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
  · by_cases hz : v.val = 0
    · simp [hz]
    have hv := Polynomial.mem_degreeLT.mp v.2
    rw [degree_eq_natDegree hz, Nat.cast_lt] at hv
    rw [degree_eq_natDegree (mul_ne_zero hA.ne_zero hz),
      natDegree_mul hA.ne_zero hz, Nat.cast_lt]
    omega

/-- Split a complete sum into lower digits modulo A and upper digits modulo B. -/
theorem sum_digits {A B : F[X]} (hA : A.Monic) (hB : B.Monic) (f : F[X] → ℂ) :
    (∑ x : V F (A*B).natDegree, f x.val) =
      ∑ u : V F A.natDegree, ∑ v : V F B.natDegree, f (u.val + A * v.val) := by
  let lift : V F A.natDegree × V F B.natDegree → V F (A*B).natDegree :=
    fun p => ⟨p.1.val + A * p.2.val, digit_mem hA hB p.1 p.2⟩
  have hi : Function.Injective lift := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ he
    have h : u.val + A * v.val = u'.val + A * v'.val := congrArg Subtype.val he
    have hu : u = u' := eq_of_dvd_diff hA ⟨v'.val - v.val, by linear_combination h⟩
    subst u'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hA.ne_zero (add_left_cancel h)))
  have hb : Function.Bijective lift := by
    refine (Fintype.bijective_iff_injective_and_card lift).mpr ⟨hi, ?_⟩
    rw [Fintype.card_prod, card_V, card_V, card_V, hA.natDegree_mul hB, pow_add]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.ofBijective lift hb) _ _ (fun _ => rfl)).symm

omit [Fintype F] in
lemma cancel_char (ψ : AddChar F ℂ) {D M : F[X]} (hD : D.Monic) (hM : M.Monic)
    (x : F[X]) : residueChar F ψ (D*M) (D*x) = residueChar F ψ M x := by
  unfold residueChar
  rw [residueCoeff_eq_laurent_atInfinity F (hD.mul hM),
    residueCoeff_eq_laurent_atInfinity F hM, map_mul, map_mul,
    mul_div_mul_left _ _ (atInfinity_ne_zero' hD.ne_zero)]

omit [Fintype F] in
lemma coprime_digit {A B : F[X]} (hs : ∀ x : F[X], IsCoprime x A → IsCoprime x B)
    (u v : F[X]) : IsCoprime (u + A*v) (A*B) ↔ IsCoprime u A := by
  constructor
  · intro h
    obtain ⟨s,t,hst⟩ := h.of_mul_right_left
    exact ⟨s, t+s*v, by linear_combination hst⟩
  · rintro ⟨s,t,hst⟩
    have h' : IsCoprime (u + A*v) A := ⟨s, t-s*v, by linear_combination hst⟩
    exact h'.mul_right (hs _ h')

/-- Remove D when every prime divisor of D still divides M. -/
theorem cancel_common (ψ : AddChar F ℂ) {D M : F[X]} (hD : D.Monic) (hM : M.Monic)
    (hs : ∀ x : F[X], IsCoprime x M → IsCoprime x D) (a b : F[X]) :
    polyKloostermanSum ψ (D * M) (D * a) (D * b) =
      (Fintype.card F : ℂ) ^ D.natDegree * polyKloostermanSum ψ M a b := by
  rw [mul_comm D M]
  unfold polyKloostermanSum
  rw [sum_filter, sum_filter]
  rw [sum_digits hM hD (fun x => if IsCoprime x (M*D) then
      residueChar F ψ (M*D) (D*a*x + D*b*polyModInv (M*D) x) else 0), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have he (v : V F D.natDegree) :
      (if IsCoprime (u.val + M*v.val) (M*D) then
          residueChar F ψ (M*D) (D*a*(u.val + M*v.val) +
            D*b*polyModInv (M*D) (u.val + M*v.val)) else 0) =
      (if IsCoprime u.val M then residueChar F ψ M
        (a*u.val + b*polyModInv M u.val) else 0) := by
    by_cases hu : IsCoprime u.val M
    · have hx := (coprime_digit hs u.val v.val).mpr hu
      rw [ite_eq_left hx, ite_eq_left hu]
      let i := polyModInv (M*D) (u.val + M*v.val)
      have hi : M ∣ i - polyModInv M u.val := by
        apply dvd_sub_polyModInv_of_mul_sub_one hu
        have hx' : M ∣ (u.val + M*v.val)*i - 1 :=
          (dvd_mul_right M D).trans (dvd_mul_polyModInv_sub_one hx)
        rw [show u.val*i - 1 = ((u.val + M*v.val)*i - 1) - M*(v.val*i) by ring]
        exact dvd_sub hx' (dvd_mul_right _ _)
      have hch := cancel_char ψ hD hM (a*u.val + b*polyModInv M u.val)
      rw [mul_comm D M] at hch
      refine Eq.trans (residueChar_eq_of_dvd_sub ψ (hM.mul hD) ?_) hch
      obtain ⟨w, hw⟩ := hi
      exact ⟨a*v.val + b*w, by dsimp only [i] at hw; linear_combination D*b*hw⟩
    · rw [ite_eq_right (mt (coprime_digit hs u.val v.val).mp hu), ite_eq_right hu]
  rw [sum_congr rfl (fun v _ => he v), sum_const, card_univ, card_V, nsmul_eq_mul, Nat.cast_pow]

/-- Retaining a positive power of P gives the exact common-power reduction. -/
theorem cancel_prime_pow (ψ : AddChar F ℂ) {P : F[X]} (hP : P.Monic)
    (j k : ℕ) (hk : 0 < k) (a b : F[X]) :
    polyKloostermanSum ψ (P ^ (j+k)) (P^j * a) (P^j * b) =
      (Fintype.card F : ℂ) ^ (P^j).natDegree * polyKloostermanSum ψ (P^k) a b := by
  rw [pow_add]
  apply cancel_common ψ (hP.pow j) (hP.pow k)
  intro x hx
  exact ((IsCoprime.pow_right_iff hk).mp hx).pow_right


end
end FruitG1.CompositeWeil
end

section
/- A complete square by differencing in the additive box. The orthogonality
   formula is OddTwin.Char3ReflectionEngine.sum_V_residueChar_eq_ite. -/

namespace FruitG1.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

open OddTwin.Char3ReflectionEngine

variable {ψ : AddChar F ℂ} {A D : F[X]}

set_option maxHeartbeats 1200000 in
lemma norm_quadratic (hψ : ψ ≠ 1) (hD : D.Monic) (c E : F[X])
    (he : IsCoprime (2 * E) D) :
    ‖∑ u : V F D.natDegree, residueChar F ψ D (c * u.val + E * u.val^2)‖ =
      Real.sqrt ((Fintype.card F : ℝ)^D.natDegree) := by
  let f := fun x : V F D.natDegree => residueChar F ψ D (c * x.val + E * x.val^2)
  have hcorr (z : V F D.natDegree) :
      (∑ y : V F D.natDegree, f (y+z) * conj (f y)) =
        if z = 0 then (Fintype.card F : ℂ)^D.natDegree else 0 := by
    have hterm (y : V F D.natDegree) : f (y+z) * conj (f y) =
        f z * residueChar F ψ D (y.val * (2*E*z.val)) := by
      unfold f
      rw [conj_residueChar, ← residueChar_add, ← residueChar_add]
      congr 1
      rw [Submodule.coe_add]
      ring
    rw [sum_congr rfl (fun y _ => hterm y), ← mul_sum,
      sum_V_residueChar_eq_ite ψ hψ ⟨hD, rfl⟩]
    by_cases hz : z = 0
    · subst z
      simp [f, residueChar_zero]
    · have hnd : ¬ D ∣ 2*E*z.val := by
        intro hd
        exact hz (eq_of_dvd_diff hD (by simpa using he.symm.dvd_of_dvd_mul_left hd))
      rw [ite_eq_right hnd, ite_eq_right hz, mul_zero]
  have hs : (∑ x, f x) * conj (∑ y, f y) = (Fintype.card F : ℂ)^D.natDegree := by
    calc
      _ = ∑ y, ∑ z, f (y+z) * conj (f y) := by
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_mul]
        exact (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl).symm
      _ = _ := by
        rw [sum_comm]
        simp_rw [hcorr]
        simp
  rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.ofReal_inj] at hs
  change ‖∑ x, f x‖ = _
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

def innerSum (ψ : AddChar F ℂ) (A D L E : F[X]) : ℂ :=
  ∑ v : V F (A*D).natDegree, residueChar F ψ (A*D) (L*v.val + A*E*v.val^2)

/-- The upper digits impose A ∣ L. The lower digits only see a quadratic modulo D. -/
lemma inner_split (hψ : ψ ≠ 1) (hA : A.Monic) (hD : D.Monic) (L E : F[X]) :
    innerSum ψ A D L E =
      (if A ∣ L then (Fintype.card F : ℂ)^A.natDegree else 0) *
      ∑ y : V F D.natDegree, residueChar F ψ (A*D) (L*y.val + A*E*y.val^2) := by
  unfold innerSum
  rw [mul_comm A D, sum_digits hD hA
    (fun v => residueChar F ψ (D*A) (L*v + A*E*v^2)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_V_residueChar_eq_ite ψ hψ (show A ∈ M F A.natDegree from ⟨hA, rfl⟩) L,
    sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [← cancel_char ψ hD hA (z.val * L), ← residueChar_add]
  apply OddTwin.Char3Prop26Closure.residueChar_eq_of_dvd_sub ψ (hD.mul hA)
  exact ⟨E*z.val*(2*y.val + D*z.val), by ring⟩

lemma inner_zero (hψ : ψ ≠ 1) (hA : A.Monic) (hD : D.Monic) {L : F[X]}
    (hL : ¬ A ∣ L) (E : F[X]) : innerSum ψ A D L E = 0 := by
  rw [inner_split hψ hA hD, ite_eq_right hL, zero_mul]

lemma norm_inner (hψ : ψ ≠ 1) (hA : A.Monic) (hD : D.Monic) {L E : F[X]}
    (hL : A ∣ L) (he : IsCoprime (2*E) D) :
    ‖innerSum ψ A D L E‖ = Real.sqrt ((Fintype.card F : ℝ)^(A*(A*D)).natDegree) := by
  rw [inner_split hψ hA hD, ite_eq_left hL]
  obtain ⟨c, rfl⟩ := hL
  have hh (y : V F D.natDegree) :
      residueChar F ψ (A*D) (A*c*y.val + A*E*y.val^2) =
      residueChar F ψ D (c*y.val + E*y.val^2) := by
    rw [mul_assoc A c, mul_assoc A E, ← mul_add, cancel_char ψ hA hD]
  rw [sum_congr rfl (fun y _ => hh y), norm_mul, norm_pow, Complex.norm_natCast,
    norm_quadratic hψ hD c E he, hA.natDegree_mul (hA.mul hD), hA.natDegree_mul hD,
    ← add_assoc, ← two_mul, pow_add, mul_comm 2, pow_mul, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

end
end FruitG1.CompositeWeil
end

section
/- For M = A * (A * D), D dividing A, the cubic remainder vanishes modulo M.
   The cases D = 1 and D = P cover even and odd exponents together. -/

namespace FruitG1.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

open OddTwin.Char3ReflectionEngine (residueChar_add)

variable {ψ : AddChar F ℂ} {P A D a b x : F[X]}

omit [Fintype F] in
private lemma inverse_expansion {z : F[X]} (hd : D ∣ A) (hx : IsCoprime x (A*(A*D)))
    (hz : IsCoprime (x+A*z) (A*(A*D))) :
    let i := polyModInv (A*(A*D)) x
    A*(A*D) ∣ (i - A*z*i^2 + (A*z)^2*i^3) - polyModInv (A*(A*D)) (x+A*z) := by
  intro i
  apply dvd_sub_polyModInv_of_mul_sub_one hz
  have hi : A*(A*D) ∣ x*i - 1 := dvd_mul_polyModInv_sub_one hx
  have hc : A*(A*D) ∣ (A*z*i)^3 := by
    obtain ⟨d, h⟩ := hd
    refine ⟨d*z^3*i^3, ?_⟩
    conv_rhs => rw [show A * (A*D) * (d*z^3*i^3) = A^2 * (D*d) * z^3*i^3 by ring, ← h]
    ring
  rw [show (x + A*z)*(i - A*z*i^2 + (A*z)^2*i^3) - 1 =
    (x*i-1)*(1 - A*z*i + (A*z*i)^2) + (A*z*i)^3 by ring]
  exact dvd_add (dvd_mul_of_dvd_left hi _) hc

omit [Fintype F] in
set_option maxHeartbeats 1200000 in
private lemma phase_split (ψ : AddChar F ℂ) (hd : D ∣ A)
    (hA : A.Monic) (hD : D.Monic) (hx : IsCoprime x (A*(A*D)))
    (a b z : F[X]) (hz : IsCoprime (x+A*z) (A*(A*D))) :
    let M := A*(A*D)
    let i := polyModInv M x
    residueChar F ψ M (a*(x+A*z) + b*polyModInv M (x+A*z)) =
      residueChar F ψ M (a*x + b*i) *
      residueChar F ψ (A*D) ((a-b*i^2)*z + A*(b*i^3)*z^2) := by
  intro M i
  rw [← cancel_char ψ hA (hA.mul hD), ← residueChar_add]
  symm
  apply residueChar_eq_of_dvd_sub ψ (hA.mul (hA.mul hD))
  have hinv : M ∣ (i - A*z*i^2 + (A*z)^2*i^3) - polyModInv M (x+A*z) :=
    inverse_expansion hd hx hz
  convert dvd_mul_of_dvd_right hinv b using 1
  ring

def row (ψ : AddChar F ℂ) (A D a b x : F[X]) : ℂ :=
  let M := A*(A*D)
  let i := polyModInv M x
  residueChar F ψ M (a*x + b*i) * innerSum ψ A D (a-b*i^2) (b*i^3)

lemma split_rows (ψ : AddChar F ℂ) (hd : D ∣ A) (hA : A.Monic) (hD : D.Monic)
    (a b : F[X]) :
    polyKloostermanSum ψ (A*(A*D)) a b =
      ∑ x ∈ (univ : Finset (V F A.natDegree)).filter (fun x => IsCoprime x.val A),
        row ψ A D a b x.val := by
  have hs (x : F[X]) (hx : IsCoprime x A) : IsCoprime x (A*D) :=
    hx.mul_right (hx.of_isCoprime_of_dvd_right hd)
  unfold polyKloostermanSum
  rw [sum_filter, sum_filter, sum_digits hA (hA.mul hD)
    (fun x => if IsCoprime x (A*(A*D)) then
      residueChar F ψ (A*(A*D)) (a*x + b*polyModInv (A*(A*D)) x) else 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : IsCoprime x.val A
  · rw [ite_eq_left hx]
    dsimp only [row, innerSum]
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have hz := (coprime_digit hs x.val z.val).mpr hx
    rw [ite_eq_left hz]
    exact phase_split ψ hd hA hD (hx.mul_right (hs _ hx)) a b z.val hz
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun z _ => ite_eq_right (mt (coprime_digit hs x.val z.val).mp hx)

omit [Fintype F] in
private lemma stationarity {i : F[X]} (hi : A ∣ x*i-1) (hL : A ∣ a-b*i^2) :
    A ∣ a*x^2-b := by
  rw [show a*x^2-b = (a-b*i^2)*x^2 + b*(x*i+1)*(x*i-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_right hi _)

omit [Fintype F] in
private lemma primitive_root (hP : Irreducible P) (hp : ¬ (P ∣ a ∧ P ∣ b))
    (hx : IsCoprime x P) (hr : P ∣ a*x^2-b) :
    IsCoprime P a ∧ IsCoprime P b := by
  have ha : ¬ P ∣ a := by
    intro h
    apply hp
    refine ⟨h, ?_⟩
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := hr
    exact ⟨u*x^2-v, by linear_combination x^2*hu - hv⟩
  refine ⟨hP.coprime_iff_not_dvd.mpr ha, hP.coprime_iff_not_dvd.mpr ?_⟩
  intro hb
  have h : P ∣ a*x^2 := by simpa using dvd_add hr hb
  exact ha ((hx.symm.pow_right : IsCoprime P (x^2)).dvd_of_dvd_mul_right h)

private lemma two_unit (ho : Odd (Fintype.card F)) (A : F[X]) :
    IsCoprime A 2 := by
  have h2 : (2 : F) ≠ 0 := by
    apply Ring.two_ne_zero
    intro he
    have hd := (FiniteField.even_card_iff_char_two (F := F)).mp he
    have ho' := Nat.odd_iff.mp ho
    omega
  have hu : IsUnit (2 : F[X]) := by
    simpa only [map_ofNat] using (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2))
  obtain ⟨v,hv⟩ := hu
  exact ⟨0, ↑(v⁻¹), by rw [zero_mul, zero_add, ← hv, Units.inv_mul]⟩

omit [Fintype F] in
private lemma pair_of_roots {k : ℕ} (hP : Irreducible P)
    (h2 : IsCoprime P 2) {x y : F[X]} (hy : IsCoprime y P)
    (ha : IsCoprime P a) (hx' : P^k ∣ a*x^2-b) (hy' : P^k ∣ a*y^2-b) :
    P^k ∣ x-y ∨ P^k ∣ x+y := by
  have hd : P^k ∣ a*((x-y)*(x+y)) := by
    convert dvd_sub hx' hy' using 1
    ring
  have hd' := (ha.pow_left : IsCoprime (P^k) a).dvd_of_dvd_mul_left hd
  by_cases hn : P ∣ x-y
  · have hn' : ¬ P ∣ x+y := by
      intro h
      have hh : P ∣ 2*y := by
        convert dvd_sub h hn using 1
        ring
      exact hP.not_isUnit ((h2.mul_right hy.symm).isUnit_of_dvd' (dvd_refl P) hh)
    exact Or.inl ((hP.coprime_iff_not_dvd.mpr hn').pow_left.dvd_of_dvd_mul_right hd')
  · exact Or.inr ((hP.coprime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_left hd')

private lemma root_count (ho : Odd (Fintype.card F)) (hP : Irreducible P) (hPm : P.Monic)
    {k : ℕ} (hk : 0 < k) (hp : ¬ (P ∣ a ∧ P ∣ b))
    (S : Finset (V F (P^k).natDegree))
    (hc : ∀ x ∈ S, IsCoprime x.val (P^k)) (hr : ∀ x ∈ S, P^k ∣ a*x.val^2-b) :
    S.card ≤ 2 := by
  by_cases h : S.Nonempty
  · obtain ⟨y, hy⟩ := h
    have hyP := (IsCoprime.pow_right_iff hk).mp (hc y hy)
    have ha := (primitive_root hP hp hyP ((dvd_pow_self P hk.ne').trans (hr y hy))).1
    have hs : S ⊆ {y, -y} := by
      intro x hx
      rw [mem_insert, mem_singleton]
      rcases pair_of_roots hP (two_unit ho P) hyP ha (hr x hx) (hr y hy) with hxy | hxy
      · exact Or.inl (eq_of_dvd_diff (hPm.pow k) hxy)
      · exact Or.inr (eq_of_dvd_diff (hPm.pow k) (by simpa using hxy))
    exact (card_le_card hs).trans (card_insert_le y {-y})
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega

set_option maxHeartbeats 1600000 in
lemma primitive_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hP : Irreducible P) (hPm : P.Monic) {k : ℕ} (hk : 0 < k)
    (hD : D.Monic) (hd : D ∣ P^k) (hp : ¬ (P ∣ a ∧ P ∣ b)) :
    ‖polyKloostermanSum ψ (P^k*(P^k*D)) a b‖ ≤
      2 * Real.sqrt ((Fintype.card F : ℝ)^(P^k*(P^k*D)).natDegree) := by
  let A := P^k
  have hA : A.Monic := hPm.pow k
  let M := A*(A*D)
  let i (x : F[X]) := polyModInv M x
  let S := (univ : Finset (V F A.natDegree)).filter fun x => IsCoprime x.val A
  let T := S.filter fun x => A ∣ a-b*(i x.val)^2
  have hc (x : V F A.natDegree) (hx : x ∈ T) : IsCoprime x.val A :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have hi (x : V F A.natDegree) (hx : x ∈ T) : A ∣ x.val*i x.val - 1 := by
    have hu := hc x hx
    have hM : IsCoprime x.val M :=
      hu.mul_right (hu.mul_right (hu.of_isCoprime_of_dvd_right hd))
    exact (dvd_mul_right A (A*D)).trans (dvd_mul_polyModInv_sub_one hM)
  have hr (x : V F A.natDegree) (hx : x ∈ T) : A ∣ a*x.val^2-b :=
    stationarity (hi x hx) (mem_filter.mp hx).2
  have hcard : T.card ≤ 2 := root_count ho hP hPm hk hp T hc hr
  have hrow (x : V F A.natDegree) (hx : x ∈ T) :
      ‖row ψ A D a b x.val‖ = Real.sqrt ((Fintype.card F : ℝ)^M.natDegree) := by
    have hxP := (IsCoprime.pow_right_iff hk).mp (hc x hx)
    have hb := (primitive_root hP hp hxP ((dvd_pow_self P hk.ne').trans (hr x hx))).2
    have hiA : IsCoprime (i x.val) A := by
      obtain ⟨w, hw⟩ := hi x hx
      exact ⟨x.val, -w, by linear_combination hw⟩
    have he : IsCoprime (2*(b*(i x.val)^3)) D :=
      ((two_unit ho A).mul_right (hb.pow_left.mul_right hiA.symm.pow_right)).symm.of_isCoprime_of_dvd_right hd
    change ‖residueChar F ψ M (a*x.val + b*i x.val) *
      innerSum ψ A D (a-b*(i x.val)^2) (b*(i x.val)^3)‖ = _
    rw [norm_mul, norm_inner hψ hA hD (mem_filter.mp hx).2 he]
    unfold residueChar
    rw [norm_addChar_eq_one, one_mul]
  rw [split_rows ψ hd hA hD]
  have hsum : (∑ x ∈ S, row ψ A D a b x.val) = ∑ x ∈ T, row ψ A D a b x.val := by
    symm
    refine sum_subset (filter_subset _ _) fun x hx hn => ?_
    have hL : ¬ A ∣ a-b*(i x.val)^2 := fun h => hn (mem_filter.mpr ⟨hx, h⟩)
    dsimp only [row]
    rw [inner_zero hψ hA hD hL, mul_zero]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)

end
end FruitG1.CompositeWeil
end

section
/- The coprime splitting uses OddTwin.Char3Prop26Closure in the Goldbach library.
   In the induction it suffices that the two local common divisors have coprime
   product dividing the global common divisor. -/

namespace FruitG1.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

variable {ψ : AddChar F ℂ} {P A B u v a b : F[X]}

private def sizeRoot (M : F[X]) : ℝ := Real.sqrt ((Fintype.card F : ℝ)^M.natDegree)

private def common (M a b : F[X]) := EuclideanDomain.gcd M (EuclideanDomain.gcd a b)

private lemma root_ge (M : F[X]) : 1 ≤ sizeRoot M :=
  Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F)))

private lemma root_pos (M : F[X]) : 0 < sizeRoot M := zero_lt_one.trans_le (root_ge M)

private lemma root_mul (hA : A ≠ 0) (hB : B ≠ 0) :
    sizeRoot (A*B) = sizeRoot A * sizeRoot B := by
  unfold sizeRoot
  rw [natDegree_mul hA hB, pow_add, Real.sqrt_mul (by positivity)]

private lemma root_dvd (h : A ∣ B) (hB : B ≠ 0) : sizeRoot A ≤ sizeRoot B :=
  Real.sqrt_le_sqrt (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := F))
    (natDegree_le_of_dvd h hB))

omit [Fintype F] in
private lemma common_ne (hA : A ≠ 0) (a b : F[X]) : common A a b ≠ 0 :=
  fun hz => hA (zero_dvd_iff.mp (hz ▸ (EuclideanDomain.gcd_dvd_left A (EuclideanDomain.gcd a b))))

omit [Fintype F] in
private lemma common_dvd (A a b : F[X]) :
    common A a b ∣ A ∧ common A a b ∣ a ∧ common A a b ∣ b :=
  ⟨EuclideanDomain.gcd_dvd_left _ _,
    (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left a b),
    (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right a b)⟩

omit [Fintype F] in
private lemma divides_common {d : F[X]} (hA : d ∣ A) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ common A a b := EuclideanDomain.dvd_gcd hA (EuclideanDomain.dvd_gcd ha hb)

private lemma lower_common (hP : P.Monic) (hA : A.Monic) (a b : F[X]) :
    sizeRoot P * sizeRoot (common A a b) ≤ sizeRoot (common (P*A) (P*a) (P*b)) := by
  rw [← root_mul hP.ne_zero (common_ne hA.ne_zero a b)]
  obtain ⟨hd, ha, hb⟩ := common_dvd A a b
  exact root_dvd (divides_common (mul_dvd_mul_left P hd) (mul_dvd_mul_left P ha)
    (mul_dvd_mul_left P hb)) (common_ne (hP.mul hA).ne_zero _ _)

private lemma lower_step (ψ : AddChar F ℂ) (hP : P.Monic) (hA : A.Monic)
    (hp : ∀ x, IsCoprime x A → IsCoprime x P)
    (h : ‖polyKloostermanSum ψ A a b‖ ≤ 2 * sizeRoot A * sizeRoot (common A a b)) :
    ‖polyKloostermanSum ψ (P*A) (P*a) (P*b)‖ ≤
      2 * sizeRoot (P*A) * sizeRoot (common (P*A) (P*a) (P*b)) := by
  rw [cancel_common ψ hP hA hp, norm_mul, norm_pow, Complex.norm_natCast,
    root_mul hP.ne_zero hA.ne_zero]
  have hs : (Fintype.card F : ℝ)^P.natDegree = sizeRoot P * sizeRoot P :=
    (Real.mul_self_sqrt (by positivity)).symm
  calc
    _ ≤ (Fintype.card F : ℝ)^P.natDegree * (2 * sizeRoot A * sizeRoot (common A a b)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * (sizeRoot P * sizeRoot A) * (sizeRoot P * sizeRoot (common A a b)) := by
      rw [hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower_common hP hA a b)
      (mul_nonneg (by norm_num) (mul_nonneg (root_pos _).le (root_pos _).le))

private lemma local_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hP : P.Monic) (hi : Irreducible P) (j : ℕ) (a b : F[X]) :
    ‖polyKloostermanSum ψ (P^(j+1)) a b‖ ≤
      2 * sizeRoot (P^(j+1)) * sizeRoot (common (P^(j+1)) a b) := by
  induction j generalizing a b with
  | zero =>
    rw [zero_add, pow_one]
    exact norm_polyKloostermanSum_irreducible_le hP hi hψ a b
  | succ j ih =>
    by_cases hp : P ∣ a ∧ P ∣ b
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hp
      rw [pow_succ']
      exact lower_step ψ hP (hP.pow (j+1)) (fun _ hx =>
        (IsCoprime.pow_right_iff (Nat.succ_pos j)).mp hx) (ih a b)
    · have hprim : ‖polyKloostermanSum ψ (P^(j+1+1)) a b‖ ≤
          2 * sizeRoot (P^(j+1+1)) := by
        let k := (j+2)/2
        let d := (j+2) - (k+k)
        have hk : 0 < k := by unfold k; omega
        have hd : d ≤ k := by dsimp only [d, k]; omega
        have heq : P^(j+1+1) = P^k * (P^k * P^d) := by
          rw [← pow_add, ← pow_add, show j+1+1 = k+(k+d) by dsimp only [d, k]; omega]
        rw [heq]
        exact primitive_bound ho hψ hi hP hk (hP.pow d) (pow_dvd_pow P hd) hp
      exact hprim.trans (le_mul_of_one_le_right
        (mul_nonneg (by norm_num) (root_pos _).le) (root_ge _))

omit [Fintype F] in
private lemma local_divisibility (hu : IsCoprime A u) (a b : F[X]) :
    common A (u*a) (u*b) ∣ A ∧ common A (u*a) (u*b) ∣ a ∧ common A (u*a) (u*b) ∣ b := by
  obtain ⟨h, h₁, h₂⟩ := common_dvd A (u*a) (u*b)
  have hc := hu.of_isCoprime_of_dvd_left h
  exact ⟨h, hc.dvd_of_dvd_mul_left h₁, hc.dvd_of_dvd_mul_left h₂⟩

private lemma crt_common (hA : A.Monic) (hB : B.Monic)
    (hbez : u*B + v*A = 1) (a b : F[X]) :
    sizeRoot (common A (u*a) (u*b)) * sizeRoot (common B (v*a) (v*b)) ≤
      sizeRoot (common (A*B) a b) := by
  have hu : IsCoprime A u := ⟨v, B, by linear_combination hbez⟩
  have hv : IsCoprime B v := ⟨u, A, by linear_combination hbez⟩
  have hab : IsCoprime A B := ⟨v, u, by linear_combination hbez⟩
  obtain ⟨h₁, ha, hb⟩ := local_divisibility hu a b
  obtain ⟨h₂, ha', hb'⟩ := local_divisibility hv a b
  have hc := (hab.of_isCoprime_of_dvd_left h₁).of_isCoprime_of_dvd_right h₂
  rw [← root_mul (common_ne hA.ne_zero _ _) (common_ne hB.ne_zero _ _)]
  exact root_dvd (divides_common (mul_dvd_mul h₁ h₂) (hc.mul_dvd ha ha') (hc.mul_dvd hb hb'))
    (common_ne (hA.mul hB).ne_zero _ _)

private lemma combine_crt {k : ℕ} (hA : A.Monic) (hB : B.Monic) (hbez : u*B + v*A = 1)
    (h₁ : ‖polyKloostermanSum ψ A (u*a) (u*b)‖ ≤
      2 * sizeRoot A * sizeRoot (common A (u*a) (u*b)))
    (h₂ : ‖polyKloostermanSum ψ B (v*a) (v*b)‖ ≤
      2^k * sizeRoot B * sizeRoot (common B (v*a) (v*b))) :
    ‖polyKloostermanSum ψ (A*B) a b‖ ≤
      2^(k+1) * sizeRoot (A*B) * sizeRoot (common (A*B) a b) := by
  rw [polyKloostermanSum_mul_of_coprime ψ hA hB hbez, norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  calc
    _ = 2^(k+1) * sizeRoot (A*B) *
        (sizeRoot (common A (u*a) (u*b)) * sizeRoot (common B (v*a) (v*b))) := by
      rw [pow_succ, root_mul hA.ne_zero hB.ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (crt_common hA hB hbez a b)
      (mul_nonneg (by positivity) (root_pos _).le)

omit [Fintype F] in
private lemma card_split (hP : P.Monic) (hi : Irreducible P) (hB : B.Monic)
    (hn : ¬ P ∣ B) (j : ℕ) :
    (AsymmetricRough.factorSet (P^(j+1) * B)).card = (AsymmetricRough.factorSet B).card + 1 := by
  have he : AsymmetricRough.factorSet (P^(j+1)*B) = insert P (AsymmetricRough.factorSet B) := by
    ext p
    rw [AsymmetricRough.mem_factorSet ((hP.pow _).mul hB).ne_zero, mem_insert,
      AsymmetricRough.mem_factorSet hB.ne_zero]
    constructor
    · rintro ⟨hpi, hpm, hd⟩
      rcases hpi.prime.dvd_or_dvd hd with h | h
      · exact Or.inl (eq_of_monic_of_associated hpm hP
          (hpi.associated_of_dvd hi (hpi.prime.dvd_of_dvd_pow h)))
      · exact Or.inr ⟨hpi, hpm, h⟩
    · rintro (rfl | ⟨hpi, hpm, hd⟩)
      · exact ⟨hi, hP, dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _⟩
      · exact ⟨hpi, hpm, dvd_mul_of_dvd_right hd _⟩
  rw [he, card_insert_of_notMem]
  exact fun h => hn ((AsymmetricRough.mem_factorSet hB.ne_zero).mp h).2.2

/-- The Weil bound for every monic modulus over an odd finite field. -/
theorem bound {F : Type} [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {M : F[X]} (hMm : M.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F[X]) :
    ‖polyKloostermanSum ψ M a b‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet M).card *
        Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^
          (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) := by
  suffices hall : ∀ k : ℕ, ∀ M : F[X], M.Monic → (AsymmetricRough.factorSet M).card = k →
      ∀ a b : F[X], ‖polyKloostermanSum ψ M a b‖ ≤
        2^k * sizeRoot M * sizeRoot (common M a b) from hall _ M hMm rfl a b
  intro k
  induction k with
  | zero =>
    intro N hN hn a b
    have h1 : N = 1 := by
      have hs := card_eq_zero.mp hn
      have h := eq_prod_prime_pow_of_subset (S := ∅) (fun _ hx => (notMem_empty _ hx).elim)
        hN (by rw [hs])
      simpa using h.symm
    subst N
    rw [polyKloostermanSum_one, norm_one, pow_zero, one_mul]
    exact one_le_mul_of_one_le_of_one_le (root_ge _) (root_ge _)
  | succ k ih =>
    intro N hN hn a b
    obtain ⟨P,hp⟩ := card_pos.mp (show 0 < (AsymmetricRough.factorSet N).card by omega)
    obtain ⟨hi, hP, hd⟩ := (AsymmetricRough.mem_factorSet hN.ne_zero).mp hp
    obtain ⟨j, B, hnd, rfl⟩ := WfDvdMonoid.max_power_factor hN.ne_zero hi
    cases j with
    | zero => exact (hnd (by simpa using hd)).elim
    | succ j =>
      have hB := (hP.pow (j+1)).of_mul_monic_left hN
      rw [card_split hP hi hB hnd j] at hn
      have hcop : IsCoprime B (P^(j+1)) := (hi.coprime_iff_not_dvd.mpr hnd).symm.pow_right
      obtain ⟨u,v,hbez⟩ := hcop
      exact combine_crt (hP.pow (j+1)) hB hbez (local_bound ho hψ hP hi j (u*a) (u*b))
        (ih B hB (Nat.succ.inj hn) (v*a) (v*b))

end
end FruitG1.CompositeWeil
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Horizontal
namespace BreachPort
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open FruitG1.Selberg

noncomputable section
namespace FruitG1.Horizontal

variable {ι κ : Type*}

lemma sum_on_fibers_le [DecidableEq κ] (S : Finset ι) (T : Finset κ) (p : ι → κ) (g : κ → ℝ)
    (hmap : ∀ i ∈ S, p i ∈ T) (hg : ∀ t ∈ T, 0 ≤ g t)
    {D : ℝ} (hD : ∀ t ∈ T, ((S.filter fun i => p i = t).card : ℝ) ≤ D) :
    ∑ i ∈ S, g (p i) ≤ D * ∑ t ∈ T, g t := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine sum_le_sum fun t ht => ?_
  calc
    _ = ∑ _i ∈ S.filter (fun i => p i = t), g t :=
      sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2
    _ ≤ D * g t := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hD t ht) (hg t ht)

lemma cauchy_card (S : Finset ι) (w : ι → ℝ) :
    (∑ x ∈ S, w x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, w x ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w

variable {F : Type*} [Field F] [Fintype F] {N : F[X]} {ψ : AddChar F ℂ}

def fourierSum (ψ : AddChar F ℂ) (N : F[X]) (S : Finset ι)
    (g : ι → F[X]) (f : ι → ℂ) (a : F[X]) : ℂ :=
  ∑ x ∈ S, f x * residueChar F ψ N (a * g x)

omit [Fintype F] in
lemma fourierSum_congr (hm : N.Monic) (S : Finset ι) (g : ι → F[X])
    (f : ι → ℂ) {a b : F[X]} (hab : N ∣ a - b) :
    fourierSum ψ N S g f a = fourierSum ψ N S g f b := by
  refine sum_congr rfl fun x _ => congrArg (f x * ·) (residueChar_eq_of_dvd_sub ψ hm ?_)
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left hab _

theorem parseval (hm : N.Monic) (hψ : ψ ≠ 1) (w : V F N.natDegree → ℂ) :
    (∑ a : V F N.natDegree, ‖∑ u : V F N.natDegree,
        w u * residueChar F ψ N (a.val * u.val)‖ ^ 2) =
      (Fintype.card F : ℝ) ^ N.natDegree * ∑ u, ‖w u‖ ^ 2 := by
  have hexpand (a : V F N.natDegree) :
      ((‖∑ u : V F N.natDegree, w u * residueChar F ψ N (a.val * u.val)‖ ^ 2 : ℝ) : ℂ) =
        ∑ u, ∑ v, w u * conj (w v) * residueChar F ψ N (a.val * (u.val - v.val)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [map_mul, conj_residueChar, mul_mul_mul_comm, ← residueChar_add, mul_sub, sub_eq_add_neg]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp_rw [hexpand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, sum_eq_single u]
  · rw [← mul_sum, sum_V_residueChar_eq_ite ψ hψ ⟨hm, rfl⟩, sub_self, ite_eq_left (dvd_zero _),
      mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  · intro v _ hv
    have hne : ¬ N ∣ u.val - v.val := fun h => hv (eq_of_mod hm h).symm
    rw [← mul_sum, sum_V_residueChar_eq_ite ψ hψ ⟨hm, rfl⟩, ite_eq_right hne, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

theorem complete_energy (hm : N.Monic) (hψ : ψ ≠ 1)
    (S : Finset ι) (g : ι → F[X]) (f : ι → ℂ) :
    (∑ a : V F N.natDegree, ‖fourierSum ψ N S g f a.val‖ ^ 2) =
      (Fintype.card F : ℝ) ^ N.natDegree *
        ∑ u : V F N.natDegree, ‖∑ x ∈ S.filter (fun x => rep hm (g x) = u), f x‖ ^ 2 := by
  rw [← parseval hm hψ]
  refine sum_congr rfl fun a _ => ?_
  have hmap : ∀ x ∈ S, rep hm (g x) ∈ (univ : Finset (V F N.natDegree)) :=
    fun _ _ => mem_univ _
  unfold fourierSum
  rw [← sum_fiberwise_of_maps_to hmap]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x hx => congrArg (f x * ·) ?_
  symm
  apply residueChar_eq_of_dvd_sub ψ hm
  rw [← mul_sub, ← (mem_filter.mp hx).2]
  exact dvd_mul_of_dvd_right (rep_mod hm (g x)) _

theorem complete_energy_le (hm : N.Monic) (hψ : ψ ≠ 1)
    (S : Finset ι) (g : ι → F[X]) (f : ι → ℂ) {D : ℝ}
    (hD : ∀ x ∈ S, ((S.filter fun y => N ∣ g x - g y).card : ℝ) ≤ D)
    (hD0 : 0 ≤ D) :
    (∑ a : V F N.natDegree, ‖fourierSum ψ N S g f a.val‖ ^ 2) ≤
      (Fintype.card F : ℝ) ^ N.natDegree * (D * ∑ x ∈ S, ‖f x‖ ^ 2) := by
  have hmap : ∀ x ∈ S, rep hm (g x) ∈ (univ : Finset (V F N.natDegree)) :=
    fun _ _ => mem_univ _
  rw [complete_energy hm hψ, ← sum_fiberwise_of_maps_to hmap (fun x => ‖f x‖ ^ 2), mul_sum _ _ D]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by positivity)
  let T := S.filter fun x => rep hm (g x) = u
  have hcard : (T.card : ℝ) ≤ D := by
    rcases T.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simpa [he] using hD0
    refine le_trans ?_ (hD x (mem_filter.mp hx).1)
    apply Nat.cast_le.mpr
    refine card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
    have heq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have h := rep_mod hm (g x)
    rw [heq] at h
    simpa only [sub_sub_sub_cancel_left] using dvd_sub (rep_mod hm (g y)) h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T f) 2).trans
    ((cauchy_card T (fun x => ‖f x‖)).trans
      (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)))

end FruitG1.Horizontal
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Selberg

noncomputable section
namespace FruitG1.Horizontal

variable {F : Type*} [Field F] {N R D E : F[X]}

/-- Degree of the largest monic B such that the square of B divides N. -/
def squareDegree (N : F[X]) : ℕ :=
  ((monicDivisors N).filter fun B => B ^ 2 ∣ N).sup Polynomial.natDegree

lemma le_squareDegree (hn : N ≠ 0) (hd : D.Monic) (hs : D ^ 2 ∣ N) :
    D.natDegree ≤ squareDegree N := by
  have hdiv : D ∣ N := (dvd_pow_self D (by decide : 2 ≠ 0)).trans hs
  exact Finset.le_sup (f := Polynomial.natDegree)
    (mem_filter.mpr ⟨(mem_monicDivisors_iff hn).mpr ⟨hd,hdiv⟩,hs⟩)

lemma squareDegree_spec (hn : N ≠ 0) :
    ∃ B : F[X], B.Monic ∧ B ^ 2 ∣ N ∧ B.natDegree = squareDegree N := by
  let S := (monicDivisors N).filter fun B => B ^ 2 ∣ N
  have hone : (1 : F[X]) ∈ S := mem_filter.mpr
    ⟨(mem_monicDivisors_iff hn).mpr ⟨monic_one, one_dvd _⟩, by simp⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image S Polynomial.natDegree ⟨1,hone⟩
  obtain ⟨hdiv,hs⟩ := mem_filter.mp hB
  have hb := ((mem_monicDivisors_iff hn).mp hdiv).1
  exact ⟨B,hb,hs,le_antisymm (le_squareDegree hn hb hs) (Finset.sup_le hmax)⟩

/-- Remove the common divisor with the first factor of a product congruence. -/
lemma strip_content (hm : N.Monic) {u v : F[X]} (h : N ∣ u * v) :
    N / content N u ∣ v := by
  obtain ⟨hc,_,a,b,hbez⟩ := content_spec hm u
  have hcm := ((mem_monicDivisors_iff hm.ne_zero).mp hc).1
  have hv : N ∣ content N u * v := by
    rw [hbez, add_mul, mul_assoc, mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right h a) (dvd_mul_of_dvd_right (dvd_mul_right N v) b)
  apply (mul_dvd_mul_iff_left hcm.ne_zero).mp
  rw [(div_monic_of_mem_monicDivisors hm hc).2.1]
  exact hv

def reciprocalSum (N x : F[X]) : F[X] := x + polyModInv N x

lemma quadratic_dvd {x y h : F[X]} (hx : IsCoprime x N) (hy : IsCoprime y N)
    (hc : N ∣ h * (reciprocalSum N x - reciprocalSum N y)) :
    N ∣ h * ((x - y) * (y - polyModInv N x)) := by
  obtain ⟨a,ha⟩ := dvd_mul_polyModInv_sub_one hx
  obtain ⟨b,hb⟩ := dvd_mul_polyModInv_sub_one hy
  obtain ⟨c,hc⟩ := hc
  unfold reciprocalSum at hc
  exact ⟨y*c + h*(b-a), by linear_combination y * hc + h * hb - h * ha⟩

-- In a fixed factorization R = D E, two solutions agree modulo R / gcd(D,E).
lemma simultaneous_dvd (he : E.Monic) (hde : D * E = R)
    {t : F[X]} (hD : D ∣ t) (hE : E ∣ t) :
    R / content E D ∣ t := by
  obtain ⟨hg,_,u,v,hbez⟩ := content_spec he D
  obtain ⟨hgm,hge⟩ := (mem_monicDivisors_iff he.ne_zero).mp hg
  have hgr : content E D ∣ R := hge.trans ((dvd_mul_left E D).trans (dvd_of_eq hde))
  apply (mul_dvd_mul_iff_left hgm.ne_zero).mp
  rw [EuclideanDomain.mul_div_cancel' hgm.ne_zero hgr, hbez, ← hde]
  obtain ⟨a,ha⟩ := hD
  obtain ⟨b,hb⟩ := hE
  exact ⟨u*b+v*a, by linear_combination u * D * hb + v * E * ha⟩

variable [Fintype F]

def xi (h N : F[X]) : ℝ :=
  Real.sqrt ((Fintype.card F : ℝ) ^ (content N h).natDegree *
    (Fintype.card F : ℝ) ^ squareDegree N)

lemma xi_nonneg (h N : F[X]) : 0 ≤ xi h N := Real.sqrt_nonneg _

lemma xi_sq (h N : F[X]) : xi h N ^ 2 =
    (Fintype.card F : ℝ) ^ (content N h).natDegree * (Fintype.card F : ℝ) ^ squareDegree N :=
  Real.sq_sqrt (by positivity)

def unitResidues (N : F[X]) : Finset (V F N.natDegree) :=
  univ.filter fun x => IsCoprime x.val N

private lemma card_quadratic_block (hm : N.Monic) {H : F[X]} (hh : H.Monic)
    (hr : R.Monic) (hn : H * R = N) (x z : F[X]) (T : Finset (V F N.natDegree))
    (hT : ∀ y ∈ T, R ∣ (x - y.val) * (y.val - z) ∧ content R (x - y.val) = D) :
    T.card ≤ Fintype.card F ^ (H.natDegree + squareDegree N) := by
  rcases T.eq_empty_or_nonempty with hempty | ⟨y₀,hy₀⟩
  · rw [hempty, card_empty]
    exact Nat.zero_le _
  have hd := (content_spec hr (x - y₀.val)).1
  rw [(hT y₀ hy₀).2] at hd
  let E := R / D
  obtain ⟨he,hde,_⟩ := div_monic_of_mem_monicDivisors hr hd
  let G := content E D
  obtain ⟨hg,hgd,_⟩ := content_spec he D
  obtain ⟨hgm,hge⟩ := (mem_monicDivisors_iff he.ne_zero).mp hg
  have hrn : R ∣ N := by rw [← hn]; exact dvd_mul_left R H
  have hg2 : G ^ 2 ∣ N := by
    rw [sq]
    exact (mul_dvd_mul hgd hge).trans ((dvd_of_eq hde).trans hrn)
  have hgr : G ∣ R := hge.trans ((dvd_mul_left E D).trans (dvd_of_eq hde))
  obtain ⟨hl,hgl,_⟩ := div_monic_of_mem_monicDivisors hr
    ((mem_monicDivisors_iff hr.ne_zero).mpr ⟨hgm,hgr⟩)
  have hdeg₁ := congrArg natDegree hn
  have hdeg₂ := congrArg natDegree hgl
  rw [hh.natDegree_mul hr] at hdeg₁
  rw [hgm.natDegree_mul hl] at hdeg₂
  have hdeg : N.natDegree - (R/G).natDegree ≤ H.natDegree + squareDegree N := by
    have hgdeg := le_squareDegree hm.ne_zero hgm hg2
    dsimp only [G, E]
    omega
  have hsplit (y : V F N.natDegree) (hy : y ∈ T) : D ∣ x - y.val ∧ E ∣ y.val - z := by
    obtain ⟨hc,heq⟩ := hT y hy
    exact ⟨heq ▸ (content_spec hr (x - y.val)).2.1, by
      dsimp only [E]
      rw [← heq]
      exact strip_content hr hc⟩
  refine le_trans ?_ ((card_V_dvd_sub_le hl.ne_zero y₀.val N.natDegree).trans
    (Nat.pow_le_pow_right Fintype.card_pos hdeg))
  refine card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, ?_⟩
  obtain ⟨hdy,hey⟩ := hsplit y hy
  obtain ⟨hd₀,he₀⟩ := hsplit y₀ hy₀
  exact simultaneous_dvd he hde
    (by simpa only [sub_sub_sub_cancel_left] using dvd_sub hd₀ hdy)
    (by simpa only [sub_sub_sub_cancel_right] using dvd_sub hey he₀)

set_option maxHeartbeats 1000000 in
/-- Quadratic collisions cost at most the divisor count times the common
factor and the square root of the largest square divisor. -/
theorem collision_card_le (hm : N.Monic) (h : F[X]) {x : V F N.natDegree}
    (hx : x ∈ unitResidues N) :
    (((unitResidues N).filter fun y =>
      N ∣ h * (reciprocalSum N x.val - reciprocalSum N y.val)).card : ℝ) ≤
        ((monicDivisors N).card : ℝ) * xi h N ^ 2 := by
  let H := content N h
  let R := N / H
  have hc := (content_spec hm h).1
  have hh : H.Monic := ((mem_monicDivisors_iff hm.ne_zero).mp hc).1
  obtain ⟨hr,hn,_⟩ := div_monic_of_mem_monicDivisors hm hc
  let T := (unitResidues N).filter fun y =>
    N ∣ h * (reciprocalSum N x.val - reciprocalSum N y.val)
  let p (y : V F N.natDegree) := content R (x.val - y.val)
  have hmap : ∀ y ∈ T, p y ∈ monicDivisors N := by
    intro y _
    obtain ⟨hd,hdr⟩ := (mem_monicDivisors_iff hr.ne_zero).mp (content_spec hr (x.val - y.val)).1
    exact (mem_monicDivisors_iff hm.ne_zero).mpr
      ⟨hd,hdr.trans ((dvd_mul_left R H).trans (dvd_of_eq hn))⟩
  have hcard : T.card ≤ (monicDivisors N).card * Fintype.card F ^ (H.natDegree + squareDegree N) := by
    calc
      T.card = ∑ _y ∈ T, (1 : ℕ) := by simp
      _ = ∑ D ∈ monicDivisors N, (T.filter fun y => p y = D).card := by
        rw [← sum_fiberwise_of_maps_to hmap]
        simp
      _ ≤ ∑ _D ∈ monicDivisors N, Fintype.card F ^ (H.natDegree + squareDegree N) := by
        refine sum_le_sum fun D _ => card_quadratic_block (D := D) hm hh hr hn x.val
          (polyModInv N x.val) _ ?_
        intro y hy
        obtain ⟨hyT,heq⟩ := mem_filter.mp hy
        obtain ⟨hyU,hcol⟩ := mem_filter.mp hyT
        exact ⟨strip_content hm (quadratic_dvd (mem_filter.mp hx).2 (mem_filter.mp hyU).2 hcol),heq⟩
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [xi_sq, ← pow_add, ← Nat.cast_pow, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hcard

end FruitG1.Horizontal
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Selberg

noncomputable section
namespace FruitG1.Horizontal

open Conjectures.Goldbach.DswProp26Analytic

variable {F : Type*} [Field F] [Fintype F] {h : F[X]}

lemma multiple_mass (d : ℕ) {D : F[X]} (hd : D.Monic) :
    (∑ N : M F d, if D ∣ N.val then (Fintype.card F : ℝ) ^ D.natDegree else 0) ≤
      (Fintype.card F : ℝ) ^ d := by
  by_cases hle : D.natDegree ≤ d
  · rw [← sum_filter, sum_const, nsmul_eq_mul, card_M_dvd_eq hd hle,
      Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hle]
  · have hno (N : M F d) : ¬ D ∣ N.val := by
      intro hdiv
      exact hle ((natDegree_le_of_dvd hdiv N.property.1.ne_zero).trans_eq N.property.2)
    simp only [hno, ite_false, sum_const_zero]
    positivity

theorem content_mass_le (hh : h ≠ 0) (d : ℕ) :
    (∑ N : M F d, (Fintype.card F : ℝ) ^ (content N.val h).natDegree) ≤
      ((monicDivisors h).card : ℝ) * (Fintype.card F : ℝ) ^ d := by
  let q : ℝ := Fintype.card F
  calc
    _ ≤ ∑ N : M F d, ∑ D ∈ monicDivisors h, if D ∣ N.val then q ^ D.natDegree else 0 := by
      refine sum_le_sum fun N _ => ?_
      obtain ⟨hc,hch,_⟩ := content_spec N.property.1 h
      obtain ⟨hcm,hcn⟩ := (mem_monicDivisors_iff N.property.1.ne_zero).mp hc
      have hmem := (mem_monicDivisors_iff hh).mpr ⟨hcm,hch⟩
      refine le_trans ?_
        (single_le_sum (f := fun D : F[X] => if D ∣ N.val then q ^ D.natDegree else 0)
          (fun _ _ => by split <;> positivity) hmem)
      exact (ite_eq_left hcn).symm.le
    _ ≤ ∑ _D ∈ monicDivisors h, q ^ d := by
      rw [sum_comm]
      exact sum_le_sum fun D hD => multiple_mass d ((mem_monicDivisors_iff hh).mp hD).1
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma square_mass_at_degree (F : Type*) [Field F] [Fintype F] (d b : ℕ) :
    (∑ N : M F d, ∑ B : M F b,
        if B.val ^ 2 ∣ N.val then (Fintype.card F : ℝ) ^ b else 0) ≤
      (Fintype.card F : ℝ) ^ d := by
  let q : ℝ := Fintype.card F
  have hpos : 0 < q := by dsimp only [q]; positivity
  apply le_of_mul_le_mul_left _ (pow_pos hpos b)
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _B : M F b, q ^ d := by
      refine sum_le_sum fun B _ => ?_
      have h := multiple_mass d (B.property.1.pow 2)
      rw [natDegree_pow, B.property.2, two_mul, pow_add] at h
      simpa only [mul_sum, mul_ite, mul_zero, q] using h
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, card_M, Nat.cast_pow]

theorem square_mass_le (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (∑ N : M F d, (Fintype.card F : ℝ) ^ squareDegree N.val) ≤
      (↑(d / 2 + 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ d := by
  let q : ℝ := Fintype.card F
  calc
    _ ≤ ∑ N : M F d, ∑ b ∈ range (d / 2 + 1), ∑ B : M F b,
        if B.val ^ 2 ∣ N.val then q ^ b else 0 := by
      refine sum_le_sum fun N _ => ?_
      obtain ⟨P,hp,hp2,hdeg⟩ := squareDegree_spec N.property.1.ne_zero
      have hle := natDegree_le_of_dvd hp2 N.property.1.ne_zero
      rw [natDegree_pow, N.property.2] at hle
      have hmem : P.natDegree ∈ range (d / 2 + 1) := mem_range.mpr (by omega)
      rw [← hdeg]
      refine le_trans ?_ (single_le_sum (f := fun b => ∑ B : M F b,
          if B.val ^ 2 ∣ N.val then q ^ b else 0)
        (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity) hmem)
      have hB : (⟨P,hp,rfl⟩ : M F P.natDegree) ∈ univ := mem_univ _
      refine le_trans ?_ (single_le_sum (f := fun B : M F P.natDegree =>
        if B.val ^ 2 ∣ N.val then q ^ P.natDegree else 0)
        (fun _ _ => by split <;> positivity) hB)
      exact (ite_eq_left hp2).symm.le
    _ ≤ ∑ _b ∈ range (d / 2 + 1), q ^ d := by
      rw [sum_comm]
      exact sum_le_sum fun b _ => square_mass_at_degree F d b
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]

theorem xi_sum_le (hh : h ≠ 0) (d : ℕ) :
    (∑ N : M F d, xi h N.val) ≤ (Fintype.card F : ℝ) ^ d *
      Real.sqrt (((monicDivisors h).card : ℝ) * ↑(d / 2 + 1 : ℕ)) := by
  let q : ℝ := Fintype.card F
  let c (N : M F d) := q ^ (content N.val h).natDegree
  let s (N : M F d) := q ^ squareDegree N.val
  have hc (N : M F d) : 0 ≤ c N := by dsimp [c, q]; positivity
  have hs (N : M F d) : 0 ≤ s N := by dsimp [s, q]; positivity
  have he (N : M F d) : xi h N.val = Real.sqrt (c N) * Real.sqrt (s N) :=
    Real.sqrt_mul (hc N) (s N)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun N => Real.sqrt (c N)) (fun N => Real.sqrt (s N))
  simp_rw [show ∀ N, Real.sqrt (c N) ^ 2 = c N from fun N => Real.sq_sqrt (hc N),
    show ∀ N, Real.sqrt (s N) ^ 2 = s N from fun N => Real.sq_sqrt (hs N)] at hcs
  rw [← Real.sqrt_sq (sum_nonneg fun N _ => xi_nonneg h N.val)]
  simp_rw [he]
  refine (Real.sqrt_le_sqrt (hcs.trans (mul_le_mul (content_mass_le hh d) (square_mass_le F d)
    (sum_nonneg fun N _ => hs N) (by positivity)))).trans_eq ?_
  rw [show ((monicDivisors h).card : ℝ) * (Fintype.card F : ℝ) ^ d *
      (↑(d / 2 + 1 : ℕ) * (Fintype.card F : ℝ) ^ d) =
      ((Fintype.card F : ℝ) ^ d) ^ 2 * (((monicDivisors h).card : ℝ) * ↑(d / 2 + 1 : ℕ)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

def divisorMax (F : Type*) [Field F] [Fintype F] (d : ℕ) : ℕ :=
  (univ : Finset (M F d)).sup fun N => (monicDivisors N.val).card

lemma le_divisorMax {N : F[X]} {d : ℕ} (hn : N ∈ M F d) :
    (monicDivisors N).card ≤ divisorMax F d :=
  Finset.le_sup (f := fun P : M F d => (monicDivisors P.val).card) (mem_univ ⟨N,hn⟩)

theorem divisorMax_le {d : ℕ} {C : ℝ}
    (hC : ∀ N : M F d, ((monicDivisors N.val).card : ℝ) ≤ C) :
    (divisorMax F d : ℝ) ≤ C := by
  have hne : (univ : Finset (M F d)).Nonempty :=
    ⟨⟨X ^ d, monic_X_pow d, natDegree_X_pow d⟩,mem_univ _⟩
  obtain ⟨N,_,hN⟩ := exists_max_image _ (fun P : M F d => (monicDivisors P.val).card) hne
  exact (Nat.cast_le.mpr (show divisorMax F d ≤ (monicDivisors N.val).card
    from Finset.sup_le hN)).trans (hC N)

theorem sum_products_le (a k : ℕ) (g : F[X] → ℝ) (hg : ∀ N : M F (a + k), 0 ≤ g N.val) :
    (∑ A : M F a, ∑ s : M F k, g (A.val * s.val)) ≤
      (divisorMax F (a + k) : ℝ) * ∑ N : M F (a + k), g N.val := by
  let p (t : M F a × M F k) : M F (a + k) :=
    ⟨t.1.val * t.2.val, t.1.property.1.mul t.2.property.1, by
      rw [t.1.property.1.natDegree_mul t.2.property.1, t.1.property.2, t.2.property.2]⟩
  have hcard (N : M F (a + k)) :
      (univ.filter fun t => p t = N).card ≤ divisorMax F (a + k) := by
    refine le_trans ?_ (le_divisorMax N.property)
    refine card_le_card_of_injOn (fun t => t.1.val) ?_ ?_
    · intro t ht
      have htN : p t = N := (mem_filter.mp ht).2
      have he : t.1.val * t.2.val = N.val := congrArg Subtype.val htN
      exact (mem_monicDivisors_iff N.property.1.ne_zero).mpr ⟨t.1.property.1, t.2.val, he.symm⟩
    · intro t ht u hu he
      have heq : t.1.val * t.2.val = u.1.val * u.2.val :=
        congrArg Subtype.val ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
      have hA : t.1.val = u.1.val := he
      rw [hA] at heq
      exact Prod.ext (Subtype.ext hA) (Subtype.ext (mul_left_cancel₀ u.1.property.1.ne_zero heq))
  rw [← Fintype.sum_prod_type' (fun A : M F a => fun s : M F k => g (A.val * s.val))]
  exact sum_on_fibers_le univ univ p (fun N => g N.val) (fun _ _ => mem_univ _)
    (fun N _ => hg N) (fun N _ => Nat.cast_le.mpr (hcard N))

theorem xi_sum_products_le (hh : h ≠ 0) (a k : ℕ) :
    (∑ A : M F a, ∑ s : M F k, xi h (A.val * s.val)) ≤
      (divisorMax F (a + k) : ℝ) * ((Fintype.card F : ℝ) ^ (a + k) *
        Real.sqrt (((monicDivisors h).card : ℝ) * ↑((a + k) / 2 + 1 : ℕ))) :=
  (sum_products_le a k (xi h) (fun _ => xi_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left (xi_sum_le hh (a + k)) (by positivity))

end FruitG1.Horizontal
end
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.RightBound
namespace BreachPort
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU
open FruitG1.Cusp

noncomputable section
namespace FruitG1.RightBound

variable {F : Type} [Field F] [Fintype F]

abbrev Mat (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) F[X]

abbrev Count (F : Type) [Field F] := Mat F → F → F → ℕ

def head (g : ℕ) (a c : F[X]) (s : RatFunc F) (z : F) : Prop :=
  qsm ((algebraMap F[X] (RatFunc F) X)^(g+1) *
    ((algebraMap F[X] (RatFunc F) a - s) / algebraMap F[X] (RatFunc F) c) -
    algebraMap F[X] (RatFunc F) (C z))

def valid (h L : F[X]) (M : Mat F) : Prop := M.det = h^2 ∧ L ∣ M 1 0

def term (ψ : AddChar F ℂ) (N : Count F) (M : Mat F) : ℂ :=
  ∑ z : F, ∑ z' : F, (N M z z' : ℂ) * ψ z * ψ (-z')

structure Expansion (ψ : AddChar F ℂ) (L h : F[X]) (g k : ℕ)
    (N : Count F) (S : Finset (Mat F)) : Prop where
  mem : ∀ M ∈ S, valid h L M
  cover : ∀ M, valid h L M → ∀ z z', N M z z' ≠ 0 → M ∈ S
  gram : rightGram ψ L h g k =
    ∑ M ∈ S, ∑ D ∈ monicDivisors h,
      if ∀ i j, D ∣ M i j then (Fintype.card F : ℂ)^D.natDegree * term ψ N M else 0
  bottom : ∀ M ∈ S, ∀ z z', N M z z' ≠ 0 → (M 1 0).natDegree < h.natDegree + k + (g+1)
  zero : ∀ M ∈ S, M 1 0 = 0 → ∀ z z', N M z z' ≠ 0 →
    (M 0 1).natDegree ≤ h.natDegree ∧ N M z z' ≤ (Fintype.card F)^k
  pieces : ∀ (c : F[X]) (i : ℕ), c ≠ 0 → L ∣ c → 0 < i →
    i + c.natDegree = h.natDegree + k + (g+1) →
    ∃ A B : (Fin (i-k) → F) → RatFunc F,
    ∀ M, valid h L M → M 1 0 = c → ∀ z z',
      N M z z' = (Fintype.card F)^(min i k) *
        ((Finset.univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (M 0 0) c (A t) z ∧ head g (M 1 1) c (B t) (-z'))).card

end FruitG1.RightBound
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin CGU OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Selberg

noncomputable section
namespace FruitG1.RightBound

variable {F : Type} [Field F]

/- The head condition is taken relative to one solution. Translation by a
   complete residue then determines both the lift and its last digit.
   The rational-function degree argument follows CGU.ed_sm_iff. -/

section Heads

private lemma small_fraction {M : F[X]} (hm : M ≠ 0) (a : F[X]) :
    qsm (algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) M) ↔
      a ∈ degreeLT F M.natDegree := by
  rw [mem_degreeLT]
  by_cases ha : a = 0
  · simp [ha, qsm]
  have h₁ := ed_rat_ne a ha
  have h₂ := ed_rat_ne M hm
  rw [qsm, RatFunc.intDegree_div h₁ h₂, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, degree_eq_natDegree ha, or_iff_right (div_ne_zero h₁ h₂),
    sub_neg]
  exact_mod_cast Iff.rfl

private lemma top_bit {M : F[X]} (hm : M.Monic) (hn : 0 < M.natDegree)
    (a : F[X]) (z : F) :
    X*a - C z*M ∈ degreeLT F M.natDegree ↔
      a ∈ degreeLT F M.natDegree ∧ z = residueCoeff F M a := by
  have eq : (X*a - C z*M).coeff M.natDegree = a.coeff (M.natDegree-1) - z := by
    rw [coeff_sub, coeff_C_mul, hm.coeff_natDegree, mul_one]
    congr 1
    exact (show (X*a).coeff M.natDegree = a.coeff (M.natDegree-1) by
      simpa only [Nat.sub_add_cancel hn] using coeff_X_mul a (M.natDegree-1))
  have high (i : ℕ) (hi : M.natDegree ≤ i) :
      (X*a-C z*M).coeff (i+1) = a.coeff i := by
    rw [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (show M.natDegree < i+1 by omega), mul_zero, sub_zero]
  have res (ha : a ∈ degreeLT F M.natDegree) :
      residueCoeff F M a = a.coeff (M.natDegree-1) := by
    rw [residueCoeff, (modByMonic_eq_self_iff hm).mpr (by
      rw [degree_eq_natDegree hm.ne_zero]
      exact mem_degreeLT.mp ha)]
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  constructor
  · intro h
    have ha : a ∈ degreeLT F M.natDegree := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      exact fun i hi => (high i hi).symm.trans (h _ (by omega))
    exact ⟨ha, (sub_eq_zero.mp (eq.symm.trans (h _ le_rfl))).symm.trans (res ha).symm⟩
  · rintro ⟨ha,hz⟩ i hi
    rcases hi.eq_or_lt with rfl | h
    · rw [eq, hz, res ha, sub_self]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [high _ (by omega)]
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at ha
      exact ha j (by omega)

private lemma shift_window {M : F[X]} {g : ℕ} (hg : g ≤ M.natDegree) (a : F[X]) :
    X^g * a ∈ degreeLT F M.natDegree ↔ a ∈ degreeLT F (M.natDegree-g) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [mem_degreeLT, mem_degreeLT, mul_comm, ← natDegree_lt_iff_degree_lt
    (mul_ne_zero ha (pow_ne_zero g X_ne_zero)), ← natDegree_lt_iff_degree_lt ha,
    natDegree_mul_X_pow _ ha]
  omega

set_option maxHeartbeats 800000 in
lemma relative_head {E M : F[X]} {g : ℕ} (he : E ≠ 0) (hm : M.Monic)
    (hg : g < M.natDegree) {s : RatFunc F} {a₀ : F[X]} {z₀ : F}
    (h₀ : head g (E*a₀) (E*M) s z₀) (a : F[X]) (z : F) :
    head g (E*a) (E*M) s z ↔
      a-a₀ ∈ degreeLT F (M.natDegree-g) ∧
        z-z₀ = residueCoeff F M (X^g * (a-a₀)) := by
  let ι := algebraMap F[X] (RatFunc F)
  let f := fun (p : F[X]) (u : F) =>
    (ι X)^(g+1) * ((ι (E*p) - s) / ι (E*M)) - ι (C u)
  have ht : qsm (f a₀ z₀) := h₀
  have diff : f a z - f a₀ z₀ =
      ι (X*(X^g*(a-a₀))-C (z-z₀)*M) / ι M := by
    have hE : ι E ≠ 0 := ed_rat_ne _ he
    have hM : ι M ≠ 0 := ed_rat_ne _ hm.ne_zero
    simp only [f, map_mul, map_pow, map_sub, pow_succ]
    field_simp
    ring
  change qsm (f a z) ↔ _
  rw [show qsm (f a z) ↔ qsm (f a z - f a₀ z₀) from
    ⟨fun h => qsm_sub h ht, fun h => by simpa using qsm_add h ht⟩,
    diff, small_fraction hm.ne_zero, top_bit hm (by omega), shift_window hg.le]

end Heads

/- For a fixed nonzero lower-left entry, the first g digits are imposed by
   complete orthogonality. The two monic frequency masses absorb the two
   common divisors even when the determinant is not a unit. -/

section Fourier

open OddTwin.Char3Prop26Final
variable [Fintype F] {ψ : AddChar F ℂ} {m : F[X]} {g : ℕ}

def digitWeight (ψ : AddChar F ℂ) (m : F[X]) (g : ℕ) (x : F[X]) : ℂ :=
  if x ∈ V F (m.natDegree-g) then residueChar F ψ m (X^g*x) else 0

def window (ψ : AddChar F ℂ) (m H : F[X]) (g : ℕ) (r s : F[X]) : ℂ :=
  ∑ y : V F m.natDegree, ∑ x : V F m.natDegree,
    if m ∣ x.val*y.val-H then
      digitWeight ψ m g (x.val-r) * digitWeight ψ m g (y.val-s)
    else 0

lemma digit_fourier (hψ : ψ ≠ 1) (hm : m.Monic) (hg : g ≤ m.natDegree)
    {x : F[X]} (hx : x ∈ V F m.natDegree) :
    (Fintype.card F : ℂ)^g * digitWeight ψ m g x =
      ∑ A : M F g, residueChar F ψ m (A.val*x) := by
  rw [← Equiv.sum_comp (show (V F g) ≃ (M F g) from (monicEquivDegreeLT g).symm)]
  change _ = ∑ u : V F g, residueChar F ψ m ((X^g+u.val)*x)
  have he (u : V F g) : residueChar F ψ m ((X^g+u.val)*x) =
      residueChar F ψ m (x*u.val) * residueChar F ψ m (X^g*x) := by
    rw [← residueChar_add]
    congr 1
    ring
  simp_rw [he]
  rw [← sum_mul, sum_V_residueChar_mul_eq_ite hg hψ hm rfl,
    (modByMonic_eq_self_iff hm).mpr (by rw [degree_eq_natDegree hm.ne_zero]
                                        exact mem_degreeLT.mp hx), digitWeight]
  split <;> simp

lemma window_fourier (hψ : ψ ≠ 1) (hm : m.Monic) (hg : g ≤ m.natDegree)
    (H : F[X]) (r s : V F m.natDegree) :
    ((Fintype.card F : ℂ)^g)^2 * window ψ m H g r.val s.val =
      ∑ B : M F g, ∑ A : M F g, residueChar F ψ m (-(A.val*r.val+B.val*s.val)) *
        determinant ψ m H A.val B.val := by
  unfold window determinant
  simp only [mul_sum]
  conv_rhs =>
    enter [2, B]
    rw [sum_comm]
  rw [sum_comm (f := fun B : M F g => fun y : V F m.natDegree =>
    ∑ A : M F g, ∑ x : V F m.natDegree, residueChar F ψ m (-(A.val*r.val+B.val*s.val)) *
      if m ∣ x.val*y.val-H then residueChar F ψ m (A.val*x.val+B.val*y.val) else 0)]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs =>
    enter [2, B]
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (M F g))) (t := (univ : Finset (V F m.natDegree)))]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : m ∣ x.val*y.val-H
  · simp only [ite_eq_left h]
    rw [sq, mul_mul_mul_comm, digit_fourier hψ hm hg ((V F _).sub_mem x.property r.property),
      digit_fourier hψ hm hg ((V F _).sub_mem y.property s.property), mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [← residueChar_add, ← residueChar_add]
    congr 1
    ring
  · simp [h]

private def mass (m a : F[X]) : ℝ := (Fintype.card F : ℝ)^(content a m).natDegree

private lemma mass_le {p a : F[X]} (ha : a.Monic) (hd : p ∣ a) (he : p ∣ m) :
    (Fintype.card F : ℝ)^p.natDegree ≤ mass m a := by
  obtain ⟨hm,_,u,v,eq⟩ := content_spec ha m
  have hc := ((mem_monicDivisors_iff ha.ne_zero).mp hm).1
  have hp : p ∣ content a m := eq.symm ▸
    (dvd_add (dvd_mul_of_dvd_right he u) (dvd_mul_of_dvd_right hd v))
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    (natDegree_le_of_dvd hp hc.ne_zero)

private lemma norm_det (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hm : m.Monic) {T : ℝ} (ht : ∀ d : F[X], d ∣ m → ((monicDivisors d).card:ℝ) ≤ T)
    (H : F[X]) (A B : M F g) :
    ‖determinant ψ m H A.val B.val‖ ≤
      T^2 * Real.sqrt ((Fintype.card F:ℝ)^m.natDegree) * (mass m A.val * mass m B.val) := by
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have ht₀ : 0 ≤ T := le_trans (by positivity) (ht m dvd_rfl)
  have hA : 0 ≤ mass m A.val := by unfold mass; positivity
  have hB : 0 ≤ mass m B.val := by unfold mass; positivity
  let S := (monicDivisors m).filter (fun D => D ∣ H ∧ D ∣ A.val)
  have hs : (S.card:ℝ) ≤ T :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (ht m dvd_rfl)
  rw [determinant_expand hm hψ]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _D ∈ S,
      mass m A.val * (T * Real.sqrt (q^m.natDegree) * mass m B.val)) ?_ ?_)
  · refine sum_le_sum fun D hd => ?_
    obtain ⟨hd',_,hda⟩ := mem_filter.mp hd
    obtain ⟨hr,heq,_⟩ := div_monic_of_mem_monicDivisors hm hd'
    have hdv := ((mem_monicDivisors_iff hm.ne_zero).mp hd').2
    have hrm : m/D ∣ m := ⟨D,by rw [mul_comm]; exact heq.symm⟩
    let G := EuclideanDomain.gcd (m/D) (EuclideanDomain.gcd B.val (A.val/D*(H/D)))
    have hgb : G ∣ B.val :=
      (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
    have hgm : G ∣ m := (EuclideanDomain.gcd_dvd_left _ _).trans hrm
    have hg : Real.sqrt (q^G.natDegree) ≤ mass m B.val :=
      (Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ hq))).trans (mass_le B.property.1 hgb hgm)
    have hf : (2:ℝ)^(AsymmetricRough.factorSet (m/D)).card ≤ T := by
      refine le_trans ?_ (ht (m/D) hrm)
      exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors hr.ne_zero
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul (mass_le A.property.1 hda hdv)
      ((CompositeWeil.bound ho hr hψ _ _).trans ?_) (norm_nonneg _) hA
    exact mul_le_mul (mul_le_mul hf
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ hq (natDegree_le_of_dvd hrm hm.ne_zero)))
      (Real.sqrt_nonneg _) ht₀) hg (Real.sqrt_nonneg _) (by positivity)
  · rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by dsimp [q]; ring)

theorem norm_window (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (hm : m.Monic)
    (hg : g ≤ m.natDegree) {T : ℝ}
    (ht : ∀ d : F[X], d ∣ m → ((monicDivisors d).card:ℝ) ≤ T)
    (H : F[X]) (r s : V F m.natDegree) :
    ‖window ψ m H g r.val s.val‖ ≤ T^4 * Real.sqrt ((Fintype.card F:ℝ)^m.natDegree) := by
  have hT : 0 ≤ T := le_trans (by positivity) (ht m dvd_rfl)
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hm₁ : (∑ A : M F g, mass m A.val) ≤ T*q^g :=
    (Horizontal.content_mass_le hm.ne_zero g).trans
      (mul_le_mul_of_nonneg_right (ht m dvd_rfl) (by positivity))
  have hm₂ : 0 ≤ ∑ A : M F g, mass m A.val :=
    sum_nonneg fun _ _ => by unfold mass; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (q^g)^2 by positivity)
  rw [show (q^g)^2 = ‖((Fintype.card F:ℂ)^g)^2‖ by
        rw [norm_pow,norm_pow,Complex.norm_natCast], ← norm_mul, window_fourier hψ hm hg]
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ B : M F g, ∑ A : M F g, T^2 * Real.sqrt (q^m.natDegree) *
      (mass m A.val * mass m B.val)) ?_ ?_)
  · refine sum_le_sum fun B _ => (norm_sum_le _ _).trans (sum_le_sum fun A _ => ?_)
    rw [norm_mul, show ‖residueChar F ψ m (-(A.val*r.val+B.val*s.val))‖ = 1 from
      norm_addChar_eq_one _ _, one_mul]
    exact norm_det ho hψ hm ht H A B
  · simp_rw [← mul_sum, ← sum_mul]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_self_le_mul_self hm₂ hm₁)
      (show 0 ≤ T^2 * Real.sqrt (q^m.natDegree) by positivity)).trans_eq ?_
    rw [norm_pow, norm_pow, Complex.norm_natCast]
    dsimp [q]
    ring

end Fourier

/- The zero lower-left entry is counted by a divisor, its leading
   coefficient, and a short polynomial. Other entries are grouped by degree. -/

section Counts

lemma recover_leading {a : F[X]} (ha : a ≠ 0) : C a.leadingCoeff * normalize a = a := by
  rw [HighRatio.normalized ha, HighRatio.leadUnit, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr ha), map_one, one_mul]

lemma short_quot {a D : F[X]} {d : ℕ} (hd : D ≠ 0) (ha : D ∣ a) (hle : a.natDegree ≤ d) :
    a / D ∈ V F (d-D.natDegree+1) := by
  by_cases h : a/D = 0
  · simp [h]
  have ht := natDegree_mul hd h
  rw [EuclideanDomain.mul_div_cancel' hd ha] at ht
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt h]
  omega

lemma div_code {a b D : F[X]} {d : ℕ} (hd : D ≠ 0)
    (ha : D ∣ a) (hb : D ∣ b) (h₁ : a.natDegree ≤ d) (h₂ : b.natDegree ≤ d)
    (he : toV (d-D.natDegree+1) (a/D) = toV (d-D.natDegree+1) (b/D)) : a = b := by
  have h : a/D = b/D :=
    (mkV_toV _ _ (short_quot hd ha h₁)).symm.trans
      ((congrArg (mkV _) he).trans (mkV_toV _ _ (short_quot hd hb h₂)))
  exact (EuclideanDomain.mul_div_cancel' hd ha).symm.trans
    ((congrArg (D*·) h).trans (EuclideanDomain.mul_div_cancel' hd hb))

variable [Fintype F]

lemma multiples_count {P : F[X]} {l : ℕ} (hp : P ≠ 0)
    (S : Finset F[X]) (hs : ∀ c ∈ S, P ∣ c ∧ c.natDegree ≤ l) :
    S.card ≤ (Fintype.card F)^(l-P.natDegree+1) := by
  have h : S.card ≤ (univ : Finset (Fin (l-P.natDegree+1) → F)).card := by
    refine card_le_card_of_injOn (fun c => toV (l-P.natDegree+1) (c/P))
      (fun _ _ => mem_univ _) ?_
    exact fun a ha b hb he =>
      div_code hp (hs _ ha).1 (hs _ hb).1 (hs _ ha).2 (hs _ hb).2 he
  rwa [card_univ, Fintype.card_fun, Fintype.card_fin] at h

lemma triangular_count {h D : F[X]} (hh : h ≠ 0) (hd : D ≠ 0)
    (S : Finset (Mat F)) (hs : ∀ K ∈ S,
      K.det = h^2 ∧ K 1 0 = 0 ∧ D ∣ K 0 1 ∧ (K 0 1).natDegree ≤ h.natDegree) :
    S.card ≤ (monicDivisors (h^2)).card * (Fintype.card F * (Fintype.card F)^
      (h.natDegree-D.natDegree+1)) := by
  let d := h.natDegree-D.natDegree+1
  have hdet (K : Mat F) (hk : K ∈ S) : K 0 0 * K 1 1 = h^2 := by
    have ht := (hs K hk).1
    rwa [Matrix.det_fin_two,(hs K hk).2.1,mul_zero, sub_zero] at ht
  have hn (K : Mat F) (hk : K ∈ S) : K 0 0 ≠ 0 := by
    intro hz
    exact (pow_ne_zero 2 hh) ((hdet K hk).symm.trans (by rw [hz,zero_mul]))
  let T := monicDivisors (h^2) ×ˢ ((univ : Finset F) ×ˢ (univ : Finset (Fin d → F)))
  have hc : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun K =>
      (normalize (K 0 0), (K 0 0).leadingCoeff, toV d (K 0 1 / D))) ?_ ?_
    · intro K hk
      refine mem_product.mpr ⟨(mem_monicDivisors_iff (pow_ne_zero 2 hh)).mpr
        ⟨monic_normalize (hn K hk),?_⟩,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
      exact (normalize_associated _).dvd.trans ⟨K 1 1,(hdet K hk).symm⟩
    · intro K hk J hj he
      obtain ⟨h₀,h'⟩ := Prod.mk.inj he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h'
      have ha : K 0 0 = J 0 0 := by
        calc
          _ = C (K 0 0).leadingCoeff * normalize (K 0 0) := (recover_leading (hn K hk)).symm
          _ = _ := by rw [h₁,h₀,recover_leading (hn J hj)]
      have hb := div_code hd (hs K hk).2.2.1 (hs J hj).2.2.1
        (hs K hk).2.2.2 (hs J hj).2.2.2 h₂
      have heq : K 1 1 = J 1 1 := by
        apply mul_left_cancel₀ (hn K hk)
        exact (hdet K hk).trans (by rw [ha,hdet J hj])
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j
      · exact ha
      · exact hb
      · exact (hs K hk).2.1.trans (hs J hj).2.1.symm
      · exact heq
  simpa only [T,d,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hc

def stratum (S : Finset (Mat F)) (N : Count F) (D : F[X]) : Finset (Mat F) :=
  S.filter fun K => (∀ i j, D ∣ K i j) ∧ ∃ z z', N K z z' ≠ 0

def lower (S : Finset (Mat F)) (c : F[X]) : Finset (Mat F) :=
  S.filter fun K => K 1 0 = c

variable {ψ : AddChar F ℂ} {L h : F[X]} {g k : ℕ} {N : Count F} {S : Finset (Mat F)}

lemma expand (ex : Expansion ψ L h g k N S) :
    Cusp.rightGram ψ L h g k =
      ∑ D ∈ monicDivisors h, (Fintype.card F:ℂ)^D.natDegree *
        ∑ K ∈ stratum S N D, term ψ N K := by
  rw [ex.gram,sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [stratum,sum_filter,mul_sum]
  refine sum_congr rfl fun K _ => ?_
  by_cases hx : ∃ z z', N K z z' ≠ 0
  · by_cases hd : ∀ i j, D ∣ K i j <;> simp [hd,hx]
  · push Not at hx
    simp [term,hx]

lemma zero_count (ex : Expansion ψ L h g k N S) (hh : h ≠ 0)
    {D : F[X]} (hd : D ≠ 0) :
    ‖∑ K ∈ lower (stratum S N D) 0, term ψ N K‖ ≤
      (((monicDivisors (h^2)).card:ℝ) * ((Fintype.card F:ℝ) * (Fintype.card F:ℝ)^
        (h.natDegree-D.natDegree+1))) *
      ((Fintype.card F:ℝ)*((Fintype.card F:ℝ)*(Fintype.card F:ℝ)^k)) := by
  let T := lower (stratum S N D) 0
  have hc := triangular_count hh hd T (by
    intro K hk
    obtain ⟨hs,hk₀⟩ := mem_filter.mp hk
    obtain ⟨hS,hD,z,z',hz⟩ := mem_filter.mp hs
    exact ⟨(ex.mem K hS).1,hk₀,hD 0 1,(ex.zero K hS hk₀ z z' hz).1⟩)
  refine (Dispersion.sum_tame T (term ψ N) _ ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  intro K hk
  obtain ⟨hs,hk₀⟩ := mem_filter.mp hk
  have hS := (mem_filter.mp hs).1
  unfold term
  have hsum (f : F → ℂ) (R : ℝ) (hR : ∀ z, ‖f z‖ ≤ R) :
      ‖∑ z, f z‖ ≤ (Fintype.card F:ℝ)*R := by
    simpa only [card_univ] using Dispersion.sum_tame univ f R (fun z _ => hR z)
  refine hsum _ _ fun z => hsum _ _ fun z' => ?_
  rw [norm_mul,norm_mul,norm_addChar_eq_one,norm_addChar_eq_one,mul_one,mul_one,
    Complex.norm_natCast]
  by_cases hn : N K z z' = 0
  · rw [hn, Nat.cast_zero]
    positivity
  · exact_mod_cast (ex.zero K hS hk₀ z z' hn).2

end Counts

/- A representative already counted in the cell supplies the origin for
   each digit window. Relative to these two origins the determinant
   condition is the full congruence, including nonunits. -/

section Residues

variable {m E H : F[X]} {g : ℕ}

private def shift {l : ℕ} (a : F[X]) (r x : V F l) := a+(x.val-r.val)

private lemma shift_mod (hm : m.Monic) (a : F[X]) (x : V F m.natDegree) :
    m ∣ shift a (rep hm a) x - x.val := by
  unfold shift
  rw [show a + (x.val - (rep hm a).val) - x.val = a - (rep hm a).val by ring]
  exact dvd_sub_comm.mp (rep_mod hm a)

private lemma shift_unique (he : E ≠ 0) (hm : m.Monic) (hg : g < m.natDegree)
    {s : RatFunc F} {a a₀ : F[X]} {z z₀ : F}
    (h₀ : head g (E*a₀) (E*m) s z₀) (ha : head g (E*a) (E*m) s z) :
    let x := rep hm a
    let r := rep hm a₀
    x.val-r.val ∈ V F (m.natDegree-g) ∧
    a = shift a₀ r x ∧ z = z₀ + residueCoeff F m (X^g*(x.val-r.val)) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := (relative_head he hm hg h₀ a z).mp ha
  have hv : a-a₀ ∈ degreeLT F m.natDegree :=
    LT_mono (Nat.sub_le _ _) h₁
  have eq : (rep hm a).val - (rep hm a₀).val = a-a₀ := by
    let x : V F m.natDegree := ⟨_,(V F _).sub_mem (rep hm a).property (rep hm a₀).property⟩
    have h : x = (⟨a-a₀,hv⟩ : V F m.natDegree) := by
      apply eq_of_mod hm
      change m ∣ (rep hm a).val - (rep hm a₀).val - (a-a₀)
      rw [sub_sub_sub_comm]
      exact dvd_sub (rep_mod hm _) (rep_mod hm _)
    exact congrArg Subtype.val h
  unfold shift
  rw [eq]
  exact ⟨h₁,by ring, by linear_combination h₂⟩

private lemma det_iff (he : E ≠ 0) (a b d : F[X]) :
    (!![E*a,E*b; E*m,E*d] : Mat F).det = (E*H)^2 ↔ a*d-H^2 = m*b := by
  rw [Matrix.det_fin_two_of, show E*a*(E*d) - E*b*(E*m) = E^2*(a*d-m*b) by ring,
    mul_pow, mul_right_inj' (pow_ne_zero 2 he)]
  constructor <;> intro h <;> linear_combination h

private lemma det_mod {a d x y : F[X]} (ha : m ∣ a-x) (hd : m ∣ d-y) :
    m ∣ a*d-H^2 ↔ m ∣ x*y-H^2 := by
  have h : m ∣ a*d-H^2-(x*y-H^2) := by
    rw [show a*d-H^2-(x*y-H^2) = (a-x)*d+x*(d-y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hd _)
  exact ⟨fun h₁ => (dvd_sub_right h₁).mp h,fun h₁ => (dvd_sub_left h₁).mp h⟩

def matchHeads (g : ℕ) (c : F[X]) (A B : RatFunc F) (t : Mat F × F × F) : Prop :=
  head g (t.1 0 0) c A t.2.1 ∧ head g (t.1 1 1) c B (-t.2.2)

def fiberCond (E m H : F[X]) (g : ℕ) (A B : RatFunc F) (t : Mat F × F × F) : Prop :=
  t.1.det = (E*H)^2 ∧ t.1 1 0 = E*m ∧ (∀ i j, E ∣ t.1 i j) ∧ matchHeads g (E*m) A B t

private lemma unpack {A B : RatFunc F} {t : Mat F × F × F}
    (he : E ≠ 0) (h : fiberCond E m H g A B t) :
    ∃ a b d : F[X], t.1 = !![E*a,E*b; E*m,E*d] ∧ a*d-H^2 = m*b ∧
      head g (E*a) (E*m) A t.2.1 ∧ head g (E*d) (E*m) B (-t.2.2) := by
  obtain ⟨ht,hc,hd,ha,hb⟩ := h
  obtain ⟨a,ea⟩ := hd 0 0
  obtain ⟨b,eb⟩ := hd 0 1
  obtain ⟨d,ed⟩ := hd 1 1
  have eq : t.1 = !![E*a,E*b; E*m,E*d] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact ea
    · exact eb
    · exact hc
    · exact ed
  exact ⟨a,b,d,eq,(det_iff (m := m) (H := H) he a b d).mp (eq ▸ ht),ea ▸ ha,ed ▸ hb⟩

private def entry (E m H a d : F[X]) : Mat F :=
  !![E*a,E*((a*d-H^2)/m); E*m,E*d]

private lemma entry_mem (he : E ≠ 0) (hm : m.Monic)
    {a d : F[X]} {A B : RatFunc F} {z w : F}
    (hd : m ∣ a*d-H^2) (ha : head g (E*a) (E*m) A z)
    (hb : head g (E*d) (E*m) B w) :
    fiberCond E m H g A B (entry E m H a d,z,-w) := by
  refine ⟨(det_iff (m := m) (H := H) he a _ d).mpr
    (EuclideanDomain.mul_div_cancel' hm.ne_zero hd).symm,
    rfl,?_,ha,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> exact dvd_mul_right _ _
  · change head g (E*d) (E*m) B (- -w)
    rwa [neg_neg]

private lemma entry_inj (he : E ≠ 0) {a b c d : F[X]}
    (h : entry E m H a b = entry E m H c d) : a = c ∧ b = d := by
  exact ⟨mul_left_cancel₀ he (congrArg (fun t : Mat F => t 0 0) h),
    mul_left_cancel₀ he (congrArg (fun t : Mat F => t 1 1) h)⟩

variable [Fintype F]

set_option maxHeartbeats 1600000 in
private lemma fiber_sum (ψ : AddChar F ℂ) (he : E ≠ 0) (hm : m.Monic)
    (hg : g < m.natDegree) (A B : RatFunc F)
    (S : Finset (Mat F × F × F)) (hs : ∀ t, t ∈ S ↔ fiberCond E m H g A B t)
    {a₀ d₀ : F[X]} {z₀ w₀ : F}
    (ha : head g (E*a₀) (E*m) A z₀) (hd : head g (E*d₀) (E*m) B w₀) :
    ψ z₀ * ψ w₀ * window ψ m (H^2) g (rep hm a₀).val (rep hm d₀).val =
      ∑ t ∈ S, ψ t.2.1 * ψ (-t.2.2) := by
  let r := rep hm a₀
  let s := rep hm d₀
  let a := shift a₀ r
  let d := shift d₀ s
  let z := fun x : V F m.natDegree => z₀ + residueCoeff F m (X^g*(x.val-r.val))
  let w := fun y : V F m.natDegree => w₀ + residueCoeff F m (X^g*(y.val-s.val))
  let good := fun p : V F m.natDegree × V F m.natDegree =>
    m ∣ p.2.val*p.1.val-H^2 ∧ p.2.val-r.val ∈ V F (m.natDegree-g) ∧
      p.1.val-s.val ∈ V F (m.natDegree-g)
  let T := (univ : Finset (V F m.natDegree × V F m.natDegree)).filter good
  have hsum : window ψ m (H^2) g r.val s.val =
      ∑ p ∈ T, residueChar F ψ m (X^g*(p.2.val-r.val)) *
        residueChar F ψ m (X^g*(p.1.val-s.val)) := by
    unfold T
    rw [sum_filter, Fintype.sum_prod_type]
    unfold window
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    dsimp only [good]
    by_cases h : m ∣ x.val*y.val-H^2 <;>
      by_cases hx : x.val-r.val ∈ V F (m.natDegree-g) <;>
      by_cases hy : y.val-s.val ∈ V F (m.natDegree-g) <;>
      simp [digitWeight,h,hx,hy]
  rw [hsum, mul_sum]
  let mapPair := fun p : V F m.natDegree × V F m.natDegree =>
    (entry E m H (a p.2) (d p.1), z p.2, -w p.1)
  refine sum_bij (fun p _ => mapPair p) ?_ ?_ ?_ ?_
  · rintro ⟨y,x⟩ h
    obtain ⟨hxy,hx,hy⟩ := (mem_filter.mp h).2
    apply (hs _).mpr
    refine entry_mem he hm ((det_mod (shift_mod hm a₀ x) (shift_mod hm d₀ y)).mpr hxy) ?_ ?_
    · apply (relative_head he hm hg ha _ _).mpr
      simpa [a,shift,z,r] using hx
    · apply (relative_head he hm hg hd _ _).mpr
      simpa [d,shift,w,s] using hy
  · rintro ⟨y,x⟩ _ ⟨y',x'⟩ _ h
    have hj : entry E m H (a x) (d y) = entry E m H (a x') (d y') := congrArg Prod.fst h
    obtain ⟨ha',hd'⟩ := entry_inj he hj
    dsimp only [a,d,shift] at ha' hd'
    apply Prod.ext
    · exact Subtype.ext (sub_left_inj.mp (add_left_cancel hd'))
    · exact Subtype.ext (sub_left_inj.mp (add_left_cancel ha'))
  · rintro ⟨K,z₁,w₁⟩ hK
    obtain ⟨a₁,b₁,d₁,hmat,heq,ha₁,hd₁⟩ := unpack he ((hs _).mp hK)
    obtain ⟨hx,ex,ez⟩ := shift_unique he hm hg ha ha₁
    obtain ⟨hy,ey,ew⟩ := shift_unique he hm hg hd hd₁
    refine ⟨(rep hm d₁,rep hm a₁),mem_filter.mpr ⟨mem_univ _,?_,hx,hy⟩,?_⟩
    · exact (det_mod (H := H) (rep_mod hm a₁) (rep_mod hm d₁)).mpr ⟨b₁,heq⟩
    · change (entry E m H (shift a₀ r (rep hm a₁)) (shift d₀ s (rep hm d₁)),
          z (rep hm a₁), -w (rep hm d₁)) = (K,z₁,w₁)
      change K = _ at hmat
      change z₁ = z (rep hm a₁) at ez
      change -w₁ = w (rep hm d₁) at ew
      rw [← ex,← ey,←ez,←ew,neg_neg,hmat,entry,heq,mul_div_cancel_left₀ _ hm.ne_zero]
  · rintro ⟨y,x⟩ _
    change _ = ψ (z x) * ψ (- -w y)
    rw [neg_neg]
    simp only [z,w,ψ.map_add_eq_mul,residueChar]
    ring

lemma norm_fiber (ho : Odd (Fintype.card F)) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (he : E ≠ 0) (hm : m.Monic) (hg : g < m.natDegree)
    {T : ℝ} (ht : ∀ d : F[X], d ∣ m → ((monicDivisors d).card:ℝ) ≤ T)
    (H : F[X]) (A B : RatFunc F) (S : Finset (Mat F × F × F))
    (hs : ∀ t, t ∈ S ↔ fiberCond E m H g A B t) :
    ‖∑ t ∈ S, ψ t.2.1 * ψ (-t.2.2)‖ ≤ T^4 * Real.sqrt ((Fintype.card F:ℝ)^m.natDegree) := by
  rcases S.eq_empty_or_nonempty with h|⟨t,h⟩
  · rw [h,sum_empty,norm_zero]
    positivity
  obtain ⟨a,b,d,_,_,ha,hb⟩ := unpack he ((hs _).mp h)
  rw [← fiber_sum ψ he hm hg A B S hs ha hb, norm_mul,norm_mul,
    norm_addChar_eq_one,norm_addChar_eq_one,one_mul,one_mul]
  exact norm_window ho hψ hm hg.le ht _ _ _

end Residues

/- The content divisor is combined with the leading unit of the reduced
   lower-left entry before passing to the monic modulus. -/

section Cells

variable [Fintype F] {L h c D : F[X]} {ψ : AddChar F ℂ} {g k : ℕ}
    {N : Count F} {S : Finset (Mat F)}

private def cellSet (T : Finset (Mat F)) (g : ℕ) (c : F[X]) (A B : RatFunc F) :
    Finset (Mat F × F × F) :=
  (T ×ˢ (univ : Finset (F × F))).filter (matchHeads g c A B)

private lemma term_split {i : ℕ} (A B : (Fin (i-k) → F) → RatFunc F)
    (T : Finset (Mat F))
    (ht : ∀ K ∈ T, ∀ z z',
      N K z z' = (Fintype.card F)^(min i k) *
        ((univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (K 0 0) c (A t) z ∧ head g (K 1 1) c (B t) (-z'))).card) :
    ∑ K ∈ T, term ψ N K =
      (Fintype.card F:ℂ)^(min i k) *
        ∑ t : Fin (i-k) → F, ∑ p ∈ cellSet T g c (A t) (B t), ψ p.2.1 * ψ (-p.2.2) := by
  simp only [cellSet, sum_filter, sum_product, Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset (Fin (i-k) → F))),mul_sum]
  refine sum_congr rfl fun K hk => ?_
  rw [sum_comm,mul_sum,term]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  calc
    _ = (Fintype.card F:ℂ)^(min i k) *
        (∑ _t ∈ (univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (K 0 0) c (A t) z ∧ head g (K 1 1) c (B t) (-z')), ψ z * ψ (-z')) := by
      rw [sum_const,nsmul_eq_mul,ht K hk,Nat.cast_mul,Nat.cast_pow]
      ring
    _ = _ := by
      rewrite [sum_filter]
      apply congrArg ((Fintype.card F:ℂ)^(min i k) * ·)
      refine sum_congr rfl fun t _ => ?_
      by_cases ha : head g (K 0 0) c (A t) z <;>
        by_cases hb : head g (K 1 1) c (B t) (-z') <;> simp [matchHeads,ha,hb]

omit [Fintype F] in
private lemma normalize_lower (hc : c ≠ 0) (hd : D ∣ c) :
    ∃ E m : F[X], c = E*m ∧ Associated E D ∧ E ≠ 0 ∧ m.Monic ∧
      D.natDegree + m.natDegree = c.natDegree := by
  obtain ⟨u,hu⟩ := hd
  have hu₀ : u ≠ 0 := fun hz => hc (hu.trans (by rw [hz,mul_zero]))
  have hD : D ≠ 0 := fun hz => hc (hu.trans (by rw [hz,zero_mul]))
  have hunit : IsUnit (C u.leadingCoeff) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hu₀))
  refine ⟨D*C u.leadingCoeff,normalize u,?_,?_,mul_ne_zero hD hunit.ne_zero,
    monic_normalize hu₀,?_⟩
  · rw [mul_assoc,recover_leading hu₀,hu]
  · exact (show Associated D (D*C u.leadingCoeff) from ⟨hunit.unit,rfl⟩).symm
  · rw [natDegree_normalize,hu,natDegree_mul hD hu₀]

private lemma live {i : ℕ} {A B : (Fin (i-k) → F) → RatFunc F}
    (ex : Expansion ψ L h g k N S)
    (hs : ∀ K, valid h L K → K 1 0 = c → ∀ z z',
      N K z z' = (Fintype.card F)^(min i k) *
        ((univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (K 0 0) c (A t) z ∧ head g (K 1 1) c (B t) (-z'))).card)
    (hl : L ∣ c) {E m H : F[X]} (he : Associated E D) (hc : c = E*m) (hh : h = E*H)
    (t : Fin (i-k) → F) (p : Mat F × F × F) :
    p ∈ cellSet (lower (stratum S N D) c) g c (A t) (B t) ↔
      fiberCond E m H g (A t) (B t) p := by
  rw [cellSet,mem_filter,mem_product,lower,mem_filter,stratum,mem_filter,
    fiberCond,← hh,← hc]
  constructor
  · rintro ⟨⟨⟨⟨hm,hd,_⟩,hc'⟩,_⟩,hp⟩
    exact ⟨(ex.mem _ hm).1,hc',fun u v => he.dvd_iff_dvd_left.mpr (hd u v),hp⟩
  · rintro ⟨hdet,hc',hd,hp⟩
    have hv : valid h L p.1 := ⟨hdet,by rw [hc']; exact hl⟩
    have hn : N p.1 p.2.1 p.2.2 ≠ 0 := by
      rw [hs _ hv hc']
      exact mul_ne_zero (pow_ne_zero _ Fintype.card_ne_zero)
        (card_ne_zero.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)
    exact ⟨⟨⟨⟨ex.cover _ hv _ _ hn,fun u v => he.dvd_iff_dvd_left.mp (hd u v),
      p.2.1,p.2.2,hn⟩,hc'⟩,mem_univ _⟩,hp⟩

lemma norm_lower (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (ex : Expansion ψ L h g k N S) (hl : IsCoprime L h)
    (hg : g < L.natDegree) (hd : D ∣ h) (hc : c ≠ 0) (hlc : L ∣ c)
    (hdc : D ∣ c) {i : ℕ} (hi : 0 < i) (heq : i+c.natDegree = h.natDegree+k+(g+1))
    {T : ℝ} (ht : ∀ d : F[X], d ≠ 0 → d.natDegree ≤ c.natDegree →
      ((monicDivisors d).card:ℝ) ≤ T) :
    ‖∑ K ∈ lower (stratum S N D) c, term ψ N K‖ ≤
      (Fintype.card F:ℝ)^i * (T^4 * Real.sqrt ((Fintype.card F:ℝ)^(c.natDegree-D.natDegree))) := by
  obtain ⟨E,m,hc',he,hE,hm,hdeg⟩ := normalize_lower hc hdc
  have heh := he.dvd_iff_dvd_left.mpr hd
  have hlm : L ∣ m := (hl.of_isCoprime_of_dvd_right heh).dvd_of_dvd_mul_left
    (hc' ▸ hlc)
  obtain ⟨H,hH⟩ := heh
  have hgm := lt_of_lt_of_le hg (natDegree_le_of_dvd hlm hm.ne_zero)
  obtain ⟨A,B,hAB⟩ := ex.pieces c i hc hlc hi heq
  have hsum := term_split (ψ := ψ) (N := N) (g := g) (c := c) (i := i) (k := k)
    A B (lower (stratum S N D) c) (fun K hK =>
      hAB K (ex.mem K (mem_filter.mp (mem_filter.mp hK).1).1) (mem_filter.mp hK).2)
  have hbound (d : F[X]) (hdm : d ∣ m) : ((monicDivisors d).card:ℝ) ≤ T := by
    have hn : d ≠ 0 := fun hz => hm.ne_zero (zero_dvd_iff.mp (hz ▸ hdm))
    exact ht _ hn ((natDegree_le_of_dvd hdm hm.ne_zero).trans (by omega))
  rw [hsum,norm_mul,norm_pow,Complex.norm_natCast,
    show c.natDegree-D.natDegree = m.natDegree by omega]
  have hcard : (univ : Finset (Fin (i-k) → F)).card = (Fintype.card F)^(i-k) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (Dispersion.sum_tame _ _ _ (fun t _ =>
    norm_fiber ho hψ hE hm hgm hbound H (A t) (B t) _
      (live (i := i) (A := A) (B := B) ex hAB hlc he hc' hH t))) (by positivity)).trans_eq ?_
  rw [hcard,Nat.cast_pow,← mul_assoc,← pow_add,show min i k + (i-k) = i by omega]

end Cells

/- Sum (15) over a degree layer, the degrees, and the Hermite divisors.
   All exponent comparisons use real powers, with explicit finite losses. -/

section Degrees

open Collapse Filter

private lemma degree_power {q e : ℝ} (hq : 1 < q) (he : 1 ≤ e)
    {l d n g i r : ℕ} (hr : r+d ≤ l) (hi : i+l = n+g+1) (hp : 0 < i) :
    q^(l-(r+d)+1) * (q^d * (q^i * ((q^e)^4 * Real.sqrt (q^(l-d))))) ≤
      q^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-r)+6*e) := by
  have hq₀ := zero_lt_one.trans hq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q (l-d), ← Real.rpow_mul hq₀.le,
    ← Real.rpow_mul_natCast hq₀.le, ← Real.rpow_natCast q i, ← Real.rpow_natCast q d,
    ← Real.rpow_natCast q (l-(r+d)+1), ← Real.rpow_add hq₀, ← Real.rpow_add hq₀,
    ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [Nat.cast_add,Nat.cast_sub hr,Nat.cast_sub (show d ≤ l by omega)]
  push_cast
  have hh : (i:ℝ) + l = n + (g:ℝ) + 1 := by exact_mod_cast hi
  linarith only [hh,he,Nat.cast_nonneg (α := ℝ) d,(show 1 ≤ (i:ℝ) by exact_mod_cast (show 1 ≤ i from hp)),
    le_max_right (0:ℝ) (((n:ℝ)+3*g)/2-r)]

private lemma triangle_power {q e t u : ℝ} (hq : 1 < q) (he : 1 ≤ e)
    (hu : u ≤ q^e) (ht : 0 ≤ t) {d m k : ℕ} (hd : d ≤ m) :
    q^d * (u*(q*q^(m-d+1)) * (q*(q*q^k))) ≤ q^((((m+k:ℕ):ℝ))+t+8*e) := by
  have hq₀ := zero_lt_one.trans hq
  apply le_trans (b := q^d * (q^e*(q*q^(m-d+1)) * (q*(q*q^k))))
  · gcongr
  rw [show q*(q*q^k) = q^(k+2) by ring,show q*q^(m-d+1) = q^((m-d+1)+1) by ring,
    ← Real.rpow_natCast q (k+2),← Real.rpow_natCast q (m-d+1+1),← Real.rpow_natCast q d,
    ← Real.rpow_add hq₀,← Real.rpow_add hq₀,← Real.rpow_add hq₀]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  simp only [Nat.cast_add,Nat.cast_sub hd,Nat.cast_one,Nat.cast_ofNat]
  linarith

variable [Fintype F] {ψ : AddChar F ℂ} {S : Finset (Mat F)} {N : Count F}
    {L h D : F[X]} {n g k B : ℕ} {e : ℝ}

private lemma tau (b : Budget F n e B) {a : F[X]} (ha : a ≠ 0) (hle : a.natDegree ≤ 20*n) :
    ((monicDivisors a).card:ℝ) ≤ (Fintype.card F:ℝ)^e :=
  (Nat.cast_le.mpr (b.loss a ha hle)).trans b.bound

private def entries (S : Finset (Mat F)) : Finset F[X] :=
  (S.image (fun K => K 1 0)).erase 0

private lemma members (c : F[X]) (hc : c ∈ entries (stratum S N D))
    (ex : Expansion ψ L h g k N S) (hcop : IsCoprime L h) (hd : D ∣ h) :
    c ≠ 0 ∧ L*D ∣ c ∧ c.natDegree ≤ h.natDegree+k+g := by
  obtain ⟨hc₀,hm⟩ := mem_erase.mp hc
  obtain ⟨K,hK,rfl⟩ := mem_image.mp hm
  obtain ⟨hKS,hD,z,z',hz⟩ := mem_filter.mp hK
  have hb := ex.bottom K hKS z z' hz
  exact ⟨hc₀,(hcop.of_isCoprime_of_dvd_right hd).mul_dvd (ex.mem K hKS).2 (hD 1 0),by omega⟩

private lemma split_lower (ψ : AddChar F ℂ) (N : Count F) (S : Finset (Mat F)) :
    ∑ K ∈ S, term ψ N K =
      (∑ K ∈ lower S 0, term ψ N K) +
      ∑ c ∈ entries S, ∑ K ∈ lower S c, term ψ N K := by
  have hm : ∀ K ∈ S, K 1 0 ∈ insert 0 (entries S) := by
    intro K hk
    by_cases h : K 1 0 = 0
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_image_of_mem _ hk⟩))
  unfold lower
  rw [← sum_fiberwise_of_maps_to (g := fun K : Mat F => K 1 0) hm,
    sum_insert (show (0 : F[X]) ∉ entries S from notMem_erase _ _)]

private lemma degree_sum (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (ex : Expansion ψ L h g k N S) (hl : L.Monic) (hcop : IsCoprime L h)
    (hn : h.natDegree+k=n) (hg : g ≤ n) (hr : g < L.natDegree)
    (hd : D.Monic) (hdh : D ∣ h) (b : Budget F n e B) (l : ℕ) :
    ‖∑ c ∈ (entries (stratum S N D)).filter (fun c => c.natDegree = l),
      (Fintype.card F:ℂ)^D.natDegree * ∑ K ∈ lower (stratum S N D) c, term ψ N K‖ ≤
      (Fintype.card F:ℝ)^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-L.natDegree)+6*e) := by
  let T := (entries (stratum S N D)).filter (fun c => c.natDegree = l)
  let i := n+g+1-l
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq₀ := zero_lt_one.trans hq
  have hs (c : F[X]) (hc : c ∈ T) :
      c ≠ 0 ∧ L*D ∣ c ∧ c.natDegree = l ∧ l ≤ n+g := by
    obtain ⟨ht,hl'⟩ := mem_filter.mp hc
    obtain ⟨hc',hld,hb⟩ := members c ht ex hcop hdh
    exact ⟨hc',hld,hl',by omega⟩
  rcases T.eq_empty_or_nonempty with ht|⟨c₀,hc₀⟩
  · rw [show (entries (stratum S N D)).filter (fun c => c.natDegree = l) = ∅ from ht,
      sum_empty,norm_zero]
    positivity
  obtain ⟨h₀,hd₀,he₀,hl₀⟩ := hs _ hc₀
  have hld : L.natDegree+D.natDegree ≤ l := by
    rw [← hl.natDegree_mul hd,← he₀]
    exact natDegree_le_of_dvd hd₀ h₀
  have hcard := multiples_count (l := l) (hl.mul hd).ne_zero T
    (fun c hc => ⟨(hs _ hc).2.1,(hs _ hc).2.2.1.le⟩)
  rw [hl.natDegree_mul hd] at hcard
  have hi : 0 < i := by unfold i; omega
  refine (Dispersion.sum_tame T _ (q^D.natDegree *
    (q^i * ((q^e)^4 * Real.sqrt (q^(l-D.natDegree))))) ?_).trans ?_
  · intro c hc
    obtain ⟨hc',hdc,hcl,_⟩ := hs c hc
    rw [norm_mul,norm_pow,Complex.norm_natCast,← hcl]
    refine mul_le_mul_of_nonneg_left (norm_lower ho hψ ex hcop hr hdh hc'
      ((dvd_mul_right L D).trans hdc) ((dvd_mul_left D L).trans hdc) hi
      (by unfold i; omega) (T := q^e) (fun a ha hdeg => tau b ha (by omega))) (by positivity)
  · have ch : (T.card:ℝ) ≤ q^(l-(L.natDegree+D.natDegree)+1) := by
      dsimp [q]
      exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right ch (by positivity)).trans
      (degree_power hq b.unit hld (by unfold i; omega) hi)

set_option maxHeartbeats 1000000 in
private lemma layer_sum (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (ex : Expansion ψ L h g k N S) (hl : L.Monic) (hh : h ≠ 0) (hcop : IsCoprime L h)
    (hn : h.natDegree+k=n) (hg : g ≤ n) (hr : g < L.natDegree)
    (hd : D.Monic) (hdh : D ∣ h) (b : Budget F n e B) :
    ‖(Fintype.card F:ℂ)^D.natDegree * ∑ K ∈ stratum S N D, term ψ N K‖ ≤
      (Fintype.card F:ℝ)^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-L.natDegree)+9*e) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  let t := max 0 (((n:ℝ)+3*g)/2-L.natDegree)
  rw [split_lower,mul_add]
  have hz :
      ‖(Fintype.card F:ℂ)^D.natDegree * ∑ K ∈ lower (stratum S N D) 0, term ψ N K‖ ≤
        q^((n:ℝ)+t+8*e) := by
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    have hdg := natDegree_le_of_dvd hdh hh
    have hdeg : (h^2).natDegree ≤ 20*n := by rw [natDegree_pow]; omega
    refine (mul_le_mul_of_nonneg_left (zero_count ex hh hd.ne_zero) (by positivity)).trans ?_
    simpa only [hn] using triangle_power hq b.unit (tau b (pow_ne_zero 2 hh) hdeg)
      (show 0 ≤ t from le_max_left _ _) (k := k) hdg
  have hpos :
      ‖(Fintype.card F:ℂ)^D.natDegree *
        ∑ c ∈ entries (stratum S N D), ∑ K ∈ lower (stratum S N D) c, term ψ N K‖ ≤
        q^((n:ℝ)+t+8*e) := by
    have hmap : ∀ c ∈ entries (stratum S N D), c.natDegree ∈ range (n+g+1) := by
      intro c hc
      have := (members c hc ex hcop hdh).2.2
      exact mem_range.mpr (by omega)
    rw [mul_sum, ← sum_fiberwise_of_maps_to (g := fun c : F[X] => c.natDegree) hmap]
    have hc : ((range (n+g+1)).card:ℝ) ≤ q^e*q^e := by
      rw [card_range]
      have hl : (↑(n+g+1) : ℝ) ≤ 3*q^e := by
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
        have hg' : (g:ℝ) ≤ n := by exact_mod_cast hg
        change (n:ℝ) + g + 1 ≤ 3*(Fintype.card F:ℝ)^e
        linarith only [hg',b.count,b.constant]
      exact hl.trans (mul_le_mul_of_nonneg_right b.constant (by positivity))
    refine (Dispersion.sum_tame _ _ _ (fun l _ => degree_sum ho hψ ex hl hcop hn hg hr hd hdh b l)).trans
      ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
    change q^e * q^e * q^((n:ℝ)+t+6*e) = _
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    ring
  refine (norm_add_le _ _).trans ((add_le_add hz hpos).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right ((show (2:ℝ) ≤ 3 by norm_num).trans b.constant)
    (by positivity)).trans_eq ?_
  change q^e * q^((n:ℝ)+t+8*e) = q^((n:ℝ)+t+9*e)
  rw [← Real.rpow_add hp]
  congr 1
  ring

theorem estimate (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (L h : F[X]) (g k : ℕ), L.Monic → h ≠ 0 →
      IsCoprime L h → h.natDegree + k = n → g ≤ n → 2*g+1 ≤ L.natDegree →
      ∀ (N : Count F) (S : Finset (Mat F)), Expansion ψ L h g k N S →
      ‖Cusp.rightGram ψ L h g k‖ ≤ (Fintype.card F : ℝ) ^
        ((n:ℝ) + max 0 (((n:ℝ) + 3*g)/2 - L.natDegree) + e*n) := by
  filter_upwards [eventually_budget F (by positivity : 0 < e/10)] with n hb
  obtain ⟨B,b⟩ := hb
  intro L h g k hl hh hc hn hg hr N S ex
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [expand ex]
  refine (Dispersion.sum_tame (monicDivisors h) _
    ((Fintype.card F:ℝ)^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-L.natDegree)+9*(e/10*n)))
    (fun D hd => ?_)).trans
    ((mul_le_mul_of_nonneg_right (tau b hh (by omega)) (by positivity)).trans_eq ?_)
  · obtain ⟨hd',hdh⟩ := (mem_monicDivisors_iff hh).mp hd
    exact layer_sum ho hψ ex hl hh hc hn hg (by omega) hd' hdh b
  · rw [← Real.rpow_add hp]
    congr 1
    ring

end Degrees
end FruitG1.RightBound
end
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.RowLattice
namespace BreachPort
section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1.RowLattice

variable {F : Type} [Field F]

def herm (h : F[X]) (e : Rt h) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![mkM _ e.val.2.1, mkV _ e.val.2.2; 0, h / mkM _ e.val.2.1]

def orbit (L h : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    Set (Rt h × Rt h × Matrix (Fin 2) (Fin 2) F[X]) :=
  {t | t.2.2.det = 1 ∧ L ∣ t.2.2 1 0 ∧
    (herm h t.1).adjugate * t.2.2 * herm h t.2.1 = B}

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

def diag (h : F[X]) (e : Rt h) := mkM _ e.val.2.1

def rem (h : F[X]) (e : Rt h) := mkV _ e.val.2.2

lemma data (hh : h ≠ 0) (e : Rt h) :
    (diag h e).Monic ∧ diag h e * (h / diag h e) = h ∧
      h / diag h e ≠ 0 ∧ rem h e ∈ degreeLT F (h / diag h e).natDegree :=
  e_props h hh e

lemma encode (hh : h ≠ 0) {a b : F[X]} (ha : a.Monic) (hd : a ∣ h)
    (hb : b ∈ degreeLT F (h/a).natDegree) :
    ∃ e : Rt h, diag h e = a ∧ rem h e = b := by
  have hr := Nat.lt_succ_of_le (natDegree_le_of_dvd hd hh)
  have he := mkM_toV _ a (monic_sub_LT a ha)
  have hmul : a * (h/a) = h := EuclideanDomain.mul_div_cancel' ha.ne_zero hd
  have hn : h/a ≠ 0 := fun hz => hh (by rw [← hmul,hz,mul_zero])
  have hl : (h/a).natDegree = h.natDegree - a.natDegree := by
    have ht := natDegree_mul ha.ne_zero hn
    rw [hmul] at ht
    omega
  let e : Rt h := ⟨⟨⟨a.natDegree,hr⟩,toV a.natDegree a,toV (h.natDegree-a.natDegree) b⟩,
    by change mkM _ (toV a.natDegree a) ∣ h; rwa [he]⟩
  exact ⟨e,he,mkV_toV _ b (by rw [← hl]; exact hb)⟩

theorem herm_det (hh : h ≠ 0) (e : Rt h) : (herm h e).det = h := by
  rw [herm,Matrix.det_fin_two_of,mul_zero,sub_zero]
  exact (data hh e).2.1

theorem herm_map (h : F[X]) (e : Rt h) :
    (herm h e).map (algebraMap F[X] (RatFunc F)) = Bt h e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm,Bt]

theorem lower_left (h : F[X]) (e' e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]) :
    ((herm h e').adjugate * g * herm h e) 1 0 = diag h e' * g 1 0 * diag h e := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [herm,diag,Matrix.adjugate_fin_two]

theorem orbit_spec (hh : h ≠ 0) {t : Rt h × Rt h × Matrix (Fin 2) (Fin 2) F[X]}
    (ht : t ∈ orbit L h B) : B.det = h^2 ∧ L ∣ B 1 0 := by
  obtain ⟨hg,hd,he⟩ := ht
  rw [← he,lower_left,Matrix.det_mul,Matrix.det_mul,Matrix.det_adjugate,hg,
    herm_det hh,herm_det hh]
  exact ⟨by simp [sq],dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _⟩

lemma smul_cancel (hh : h ≠ 0) {M N : Matrix (Fin 2) (Fin 2) F[X]}
    (he : h • M = h • N) : M = N := by
  refine Matrix.ext fun i j => ?_
  exact mul_left_cancel₀ hh (congrFun (congrFun he i) j)

lemma orbit_mul (hh : h ≠ 0) {t : Rt h × Rt h × Matrix (Fin 2) (Fin 2) F[X]}
    (ht : t ∈ orbit L h B) :
    herm h t.1 * B = h • (t.2.2 * herm h t.2.1) := by
  rw [← ht.2.2,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_adjugate,herm_det hh,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul]

lemma orbit_inj (hh : h ≠ 0) (L : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    Set.InjOn Prod.fst (orbit L h B) := by
  intro t ht u hu he
  have ht' := orbit_mul hh ht
  rw [he,orbit_mul hh hu] at ht'
  have hprod := (smul_cancel hh ht').symm
  have hs (g : Matrix (Fin 2) (Fin 2) F[X]) : g.adjugate.adjugate = g := by
    simp [Matrix.adjugate_adjugate']
  have huq := herm_unique t.2.2.adjugate u.2.2.adjugate
    (diag h t.2.1) (rem h t.2.1) (h / diag h t.2.1)
    (diag h u.2.1) (rem h u.2.1) (h / diag h u.2.1)
    (by rw [Matrix.det_adjugate,ht.1,one_pow]) (by rw [Matrix.det_adjugate,hu.1,one_pow])
    (data hh _).1 (data hh _).1 (data hh _).2.2.1
    (data hh _).2.2.2 (data hh _).2.2.2 (by rw [hs,hs]; exact hprod)
  have hg := congrArg Matrix.adjugate huq.1
  rw [hs,hs] at hg
  exact Prod.ext he (Prod.ext (e_ext h _ _ huq.2.1 huq.2.2) hg)

theorem orbit_finite [Fintype F] (hh : h ≠ 0) (L : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    (orbit L h B).Finite :=
  Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) (orbit_inj hh L B) (Set.finite_univ)

end FruitG1.RowLattice
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1.RowLattice

variable {F : Type} [Field F]

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

/-- A row shear makes the lower left entry nonzero, including for triangular input. -/
lemma shear (hh : h ≠ 0) (hb : B.det = h) :
    ∃ U : Matrix (Fin 2) (Fin 2) F[X], U.det = 1 ∧ (U * B) 1 0 ≠ 0 := by
  by_cases hz : B 1 0 = 0
  · rw [Matrix.det_fin_two,hz,mul_zero,sub_zero] at hb
    have ht : B 0 0 ≠ 0 := fun he => hh (by rw [← hb,he,zero_mul])
    refine ⟨!![1,0;1,1],by simp [Matrix.det_fin_two_of],?_⟩
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change 1 * B 0 0 + 1 * B 1 0 ≠ 0
    rwa [hz,mul_zero,add_zero,one_mul]
  · exact ⟨1,Matrix.det_one,by rwa [Matrix.one_mul]⟩

lemma decompose_aux (hh : h ≠ 0) (hb : B.det = h) (hc : B 1 0 ≠ 0) :
    ∃ (e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]), g.det = 1 ∧ g * herm h e = B := by
  have hd : -B 1 0 ∣ B 1 1 * B 0 0 - h := by
    rw [← hb,Matrix.det_fin_two]
    exact ⟨-B 0 1,by ring⟩
  obtain ⟨g,a,b,ha,hdv,hr,hg,_,h₀,h₁,h₂⟩ :=
    herm_exists 1 h (-B 1 0) (B 1 1) (B 0 0) hh (neg_ne_zero.mpr hc)
      (one_dvd _) isCoprime_one_left hd
  rw [neg_neg] at h₁
  obtain ⟨e,he,hr'⟩ := encode hh ha hdv hr
  have heq : herm h e = !![a,b;0,h/a] := by
    change !![diag h e,rem h e;0,h/diag h e] = _
    rw [he,hr']
  have hg' : g.adjugate.det = 1 := by rw [Matrix.det_adjugate,hg,one_pow]
  refine ⟨e,g.adjugate,hg',?_⟩
  have he' : (g.adjugate * herm h e).det = B.det := by
    rw [Matrix.det_mul,hg',herm_det hh,hb,one_mul]
  rw [heq,Matrix.det_fin_two,Matrix.det_fin_two,h₀,h₁,h₂] at he'
  have h₃ := mul_right_cancel₀ hc (sub_right_inj.mp he')
  rw [heq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h₃
  · exact h₁
  · exact h₂

theorem decompose (hh : h ≠ 0) (hb : B.det = h) :
    ∃ (e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]), g.det = 1 ∧ g * herm h e = B := by
  obtain ⟨U,hu,hc⟩ := shear hh hb
  have ht : (U*B).det = h := by rw [Matrix.det_mul,hu,one_mul,hb]
  obtain ⟨e,g,hg,he⟩ := decompose_aux hh ht hc
  refine ⟨e,U.adjugate * g,by rw [Matrix.det_mul,Matrix.det_adjugate,hu,hg,one_pow,mul_one],?_⟩
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,Matrix.adjugate_mul,hu,one_smul,Matrix.one_mul]

def fits (h : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) (e : Rt h) : Prop :=
  ∀ i j, h ∣ (herm h e * B) i j

lemma of_fits (hh : h ≠ 0) (hc : IsCoprime L h) (hb : B.det = h^2) (hl : L ∣ B 1 0)
    {e' : Rt h} (hfit : fits h B e') :
    ∃ (e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]), (e',e,g) ∈ orbit L h B := by
  unfold fits at hfit
  choose f hf using hfit
  let N : Matrix (Fin 2) (Fin 2) F[X] := Matrix.of f
  have hs : herm h e' * B = h • N := by
    refine Matrix.ext fun i j => ?_
    exact hf i j
  have hn : N.det = h := by
    have hd := congrArg Matrix.det hs
    rw [Matrix.det_mul,herm_det hh,hb,Matrix.det_smul,Fintype.card_fin,mul_comm h] at hd
    exact mul_left_cancel₀ (pow_ne_zero 2 hh) hd.symm
  obtain ⟨e,g,hg,he⟩ := decompose hh hn
  have heq : (herm h e').adjugate * g * herm h e = B := by
    apply smul_cancel hh
    rw [Matrix.mul_assoc,he,← Matrix.mul_smul,← hs,← Matrix.mul_assoc,
      Matrix.adjugate_mul,herm_det hh,Matrix.smul_mul,Matrix.one_mul]
  refine ⟨e,g,hg,?_,heq⟩
  rw [← heq,lower_left] at hl
  exact (hc.of_isCoprime_of_dvd_right e'.property).dvd_of_dvd_mul_left
    ((hc.of_isCoprime_of_dvd_right e.property).dvd_of_dvd_mul_right hl)

theorem card_fits (hh : h ≠ 0) (hc : IsCoprime L h) (hb : B.det = h^2) (hl : L ∣ B 1 0) :
    Nat.card (orbit L h B) = Nat.card {e : Rt h // fits h B e} := by
  let f : orbit L h B → {e : Rt h // fits h B e} := fun t => ⟨t.val.1,by
    intro i j
    rw [orbit_mul hh t.property]
    exact dvd_mul_right _ _⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · exact fun t u he => Subtype.ext (orbit_inj hh L B t.property u.property
      (congrArg Subtype.val he))
  · intro e'
    obtain ⟨e,g,ht⟩ := of_fits hh hc hb hl e'.property
    exact ⟨⟨(e'.val,e,g),ht⟩,rfl⟩

end FruitG1.RowLattice
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1.RowLattice

variable {F : Type} [Field F]

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

/-- Divide the determinant root and the lower row by their joint monic gcd. -/
structure Bottom (h : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) where
  A : F[X]
  H : F[X]
  c : Fin 2 → F[X]
  monic : A.Monic
  scale : h = A * H
  row : ∀ j, B 1 j = A * c j
  prim : ∃ t x y : F[X], H*t + c 0*x + c 1*y = 1

lemma make_bottom (hh : h ≠ 0) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    Nonempty (Bottom h B) := by
  let G := gcd (B 1 0) (B 1 1)
  let A := gcd h G
  have hd : A ∣ h := gcd_dvd_left _ _
  have hn : A ≠ 0 := ne_zero_of_dvd_ne_zero hh hd
  have hm : A.Monic := by
    unfold A
    rw [← normalize_gcd h G]
    exact monic_normalize hn
  have hd' : ∀ j, A ∣ B 1 j := by
    intro j
    apply (gcd_dvd_right h G).trans
    fin_cases j
    · exact gcd_dvd_left _ _
    · exact gcd_dvd_right _ _
  obtain ⟨H,he⟩ := hd
  choose c hc using hd'
  refine ⟨A,H,c,hm,he,hc,?_⟩
  obtain ⟨x,y,hxy⟩ := exists_gcd_eq_mul_add_mul (B 1 0) (B 1 1)
  obtain ⟨t,w,htw⟩ := exists_gcd_eq_mul_add_mul h G
  change G = _ at hxy
  change A = _ at htw
  refine ⟨t,x*w,y*w,?_⟩
  apply mul_left_cancel₀ hn
  linear_combination -htw - w*hxy - t*he - x*w*hc 0 - y*w*hc 1

namespace Bottom

variable (p : Bottom h B) {D a : F[X]} {e : Rt h}

lemma nonzero (hh : h ≠ 0) : p.H ≠ 0 := fun hz => hh (by rw [p.scale,hz,mul_zero])

lemma divides (hd : D ∣ h) (hb : ∀ j, D ∣ B 1 j) : D ∣ p.A := by
  obtain ⟨t,x,y,he⟩ := p.prim
  have heq : p.A = h*t + B 1 0*x + B 1 1*y := by
    conv_rhs => rw [p.scale,p.row 0,p.row 1]
    linear_combination -p.A * he
  rw [heq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hd t) (dvd_mul_of_dvd_left (hb 0) x))
    (dvd_mul_of_dvd_left (hb 1) y)

lemma diag_dvd (hh : h ≠ 0) (he : fits h B e) : diag h e ∣ p.A := by
  apply p.divides (show diag h e ∣ h from e.property)
  intro j
  have h₁ : h ∣ h / diag h e * B 1 j := by
    have := he 1 j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at this
    change h ∣ 0 * B 0 j + h / diag h e * B 1 j at this
    rwa [zero_mul,zero_add] at this
  apply (mul_dvd_mul_iff_left (data hh e).2.2.1).mp
  rw [mul_comm _ (diag h e),(data hh e).2.1]
  exact h₁

/-- The lower row is automatic. The upper row gives two simultaneous congruences. -/
lemma fits_iff (hh : h ≠ 0) (hd : diag h e * D = p.A) :
    fits h B e ↔ ∀ j, D * p.H ∣ B 0 j + D * rem h e * p.c j := by
  have ha := (data hh e).1.ne_zero
  have ht : diag h e * (D*p.H) = h := by rw [← mul_assoc,hd,← p.scale]
  have heq (j : Fin 2) : (herm h e * B) 0 j =
      diag h e * (B 0 j + D * rem h e * p.c j) := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,p.row j,← hd]
    change diag h e * B 0 j + rem h e * (diag h e * D * p.c j) = _
    ring
  constructor
  · intro hf j
    apply (mul_dvd_mul_iff_left ha).mp
    rw [ht,← heq]
    exact hf 0 j
  · intro hf i j
    fin_cases i
    · change h ∣ (herm h e * B) 0 j
      rw [heq]
      have hx := (mul_dvd_mul_iff_left ha).mpr (hf j)
      rw [ht] at hx
      exact hx
    · change h ∣ (herm h e * B) 1 j
      rw [Matrix.mul_apply,Fin.sum_univ_two,p.row j,← hd]
      change h ∣ 0 * B 0 j + (h / diag h e) * (diag h e * D * p.c j)
      refine ⟨D * p.c j,?_⟩
      linear_combination D * p.c j * (data hh e).2.1

def label (e : Rt h) : F[X] := p.A / diag h e

lemma label_mul (hh : h ≠ 0) (he : fits h B e) : diag h e * p.label e = p.A :=
  EuclideanDomain.mul_div_cancel' (data hh e).1.ne_zero (p.diag_dvd hh he)

lemma label_mem (hh : h ≠ 0) (he : fits h B e) :
    p.label e ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j) := by
  have hd := p.label_mul hh he
  have hm : (p.label e).Monic := (data hh e).1.of_mul_monic_left (hd.symm ▸ p.monic)
  have ht : p.label e ∣ p.A := ⟨diag h e,by rw [mul_comm,hd]⟩
  refine mem_filter.mpr ⟨(mem_monicDivisors_iff hh).mpr ⟨hm,ht.trans ⟨p.H,p.scale⟩⟩,?_⟩
  intro i j
  fin_cases i
  · have hx := (dvd_mul_right (p.label e) p.H).trans ((p.fits_iff hh hd).mp he j)
    have ht' : p.label e ∣ p.label e * rem h e * p.c j :=
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (dvd_add_left ht').mp hx
  · exact ht.trans ⟨p.c j,p.row j⟩

/-- After cancelling D the determinant implies compatibility. The primitive
lower row makes the resulting residue class modulo H unique. -/
lemma residue (hh : h ≠ 0) (hb : B.det = h^2) (hd : D ≠ 0)
    (ha : a * D = p.A) (ht : ∀ j, D ∣ B 0 j) :
    ∃ r ∈ degreeLT F p.H.natDegree, ∀ b : F[X],
      (∀ j, D * p.H ∣ B 0 j + D * b * p.c j) ↔ p.H ∣ b-r := by
  obtain ⟨t,x,y,hprim⟩ := p.prim
  choose u hu using ht
  have hdet : u 0 * p.c 1 - u 1 * p.c 0 = p.H * (a*p.H) := by
    apply mul_left_cancel₀ (mul_ne_zero hd p.monic.ne_zero)
    rw [Matrix.det_fin_two,hu 0,hu 1,p.row 0,p.row 1] at hb
    conv_rhs at hb => rw [p.scale]
    linear_combination hb - p.A*p.H^2*ha
  let z := -(u 0*x + u 1*y)
  have hz (j : Fin 2) : p.H ∣ u j + z*p.c j := by
    fin_cases j
    · refine ⟨u 0*t + a*p.H*y,?_⟩
      change u 0 + z * p.c 0 = _
      unfold z
      linear_combination -(u 0)*hprim + y*hdet
    · refine ⟨u 1*t - a*p.H*x,?_⟩
      change u 1 + z * p.c 1 = _
      unfold z
      linear_combination -(u 1)*hprim - x*hdet
  have heq (b : F[X]) :
      (∀ j, D * p.H ∣ B 0 j + D * b * p.c j) ↔ p.H ∣ b-z := by
    have hs (j : Fin 2) :
        D * p.H ∣ B 0 j + D * b * p.c j ↔ p.H ∣ u j + b*p.c j := by
      rw [hu j,mul_assoc,← mul_add,mul_dvd_mul_iff_left hd]
    simp only [hs]
    constructor
    · intro hf
      have hx := dvd_add (dvd_add (dvd_mul_of_dvd_left (hf 0) x)
        (dvd_mul_of_dvd_left (hf 1) y)) (dvd_mul_right p.H (b*t))
      convert hx using 1
      unfold z
      linear_combination -b*hprim
    · intro hf j
      convert dvd_add (hz j) (dvd_mul_of_dvd_left hf (p.c j)) using 1
      ring
  refine ⟨z % p.H,?_,?_⟩
  · rw [mem_degreeLT,← degree_eq_natDegree (p.nonzero hh)]
    exact EuclideanDomain.mod_lt _ (p.nonzero hh)
  · intro b
    have hm : p.H ∣ z - z % p.H :=
      ⟨z / p.H,sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod z p.H).symm⟩
    rw [heq,show b - z % p.H = b-z+(z-z % p.H) by ring,dvd_add_left hm]

end Bottom

end FruitG1.RowLattice
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1.RowLattice

variable {F : Type} [Field F]

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

lemma reps {H D r : F[X]} (hn : H ≠ 0) (hr : r ∈ V F H.natDegree)
    (b : F[X]) :
    b ∈ V F (H.natDegree + D.natDegree) ∧ H ∣ b-r ↔
      ∃ x : V F D.natDegree, b = r + H*x.val := by
  have hr' : r ∈ V F (H.natDegree + D.natDegree) := LT_mono (Nat.le_add_right _ _) hr
  constructor
  · rintro ⟨hb,x,hx⟩
    have hs := (V F _).sub_mem hb hr'
    rw [hx] at hs
    have ht : x ∈ V F D.natDegree := by
      by_cases hx₀ : x = 0
      · rw [hx₀]
        exact Submodule.zero_mem _
      rw [mem_degreeLT,degree_eq_natDegree (mul_ne_zero hn hx₀),natDegree_mul hn hx₀,
        Nat.cast_lt] at hs
      rw [mem_degreeLT,degree_eq_natDegree hx₀,Nat.cast_lt]
      omega
    exact ⟨⟨x,ht⟩,sub_eq_iff_eq_add'.mp hx⟩
  · rintro ⟨x,rfl⟩
    have hm : H ∈ V F (H.natDegree+1) := by
      rw [mem_degreeLT,degree_eq_natDegree hn,Nat.cast_lt]
      omega
    exact ⟨(V F _).add_mem hr' (mul_mem_LT _ _ _ _ hm x.property),
      by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩

variable [Fintype F]

namespace Bottom

variable (p : Bottom h B)

set_option maxHeartbeats 1200000 in
/-- In the fiber marked D the upper right entry runs through a single
residue class modulo H inside the box of degree strictly below deg (H D). -/
theorem fiber_card (hh : h ≠ 0) (hb : B.det = h^2)
    {D : F[X]} (hD : D ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j)) :
    (((univ : Finset (Rt h)).filter (fits h B)).filter (fun e => p.label e = D)).card =
      Fintype.card F ^ D.natDegree := by
  obtain ⟨hd,ht⟩ := mem_filter.mp hD
  obtain ⟨hm,hdiv⟩ := (mem_monicDivisors_iff hh).mp hd
  obtain ⟨a,ha⟩ := p.divides hdiv (ht 1)
  have he : a * D = p.A := by rw [mul_comm,← ha]
  have ham : a.Monic := hm.of_mul_monic_right (by rw [he]; exact p.monic)
  have hh' : a * (p.H * D) = h := by rw [mul_comm p.H,← mul_assoc,he,← p.scale]
  have had : a ∣ h := ⟨_,hh'.symm⟩
  have hdeg : (h / a).natDegree = p.H.natDegree + D.natDegree := by
    have heq : h / a = p.H*D := mul_left_cancel₀ ham.ne_zero
      ((EuclideanDomain.mul_div_cancel' ham.ne_zero had).trans hh'.symm)
    rw [heq,natDegree_mul (p.nonzero hh) hm.ne_zero]
  obtain ⟨r,hr,hres⟩ := p.residue hh hb hm.ne_zero he (ht 0)
  have enc (x : V F D.natDegree) :
      ∃ e : Rt h, diag h e = a ∧ rem h e = r + p.H*x.val := by
    refine encode hh ham had ?_
    rw [hdeg]
    exact ((reps (D := D) (p.nonzero hh) hr _).mpr ⟨x,rfl⟩).1
  choose f hf₁ hf₂ using enc
  rw [← card_V F D.natDegree,← card_univ]
  symm
  refine card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x _
    have hd' : diag h (f x) * D = p.A := by rw [hf₁,he]
    have hf : fits h B (f x) := by
      rw [p.fits_iff hh hd',hres,hf₂,add_sub_cancel_left]
      exact dvd_mul_right _ _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,?_⟩
    exact mul_left_cancel₀ (data hh _).1.ne_zero ((p.label_mul hh hf).trans hd'.symm)
  · intro x _ y _ hxy
    have heq := congrArg (rem h) hxy
    rw [hf₂,hf₂] at heq
    exact Subtype.ext (mul_left_cancel₀ (p.nonzero hh) (add_left_cancel heq))
  · intro e he'
    obtain ⟨ht',hl⟩ := mem_filter.mp he'
    have hf := (mem_filter.mp ht').2
    have hd' := p.label_mul hh hf
    rw [hl] at hd'
    have ha' : diag h e = a := mul_right_cancel₀ hm.ne_zero (hd'.trans he.symm)
    have hr' := (data hh e).2.2.2
    rw [ha',hdeg] at hr'
    have hx := (hres _).mp ((p.fits_iff hh hd').mp hf)
    obtain ⟨x,hx⟩ := (reps (D := D) (p.nonzero hh) hr _).mp ⟨hr',hx⟩
    exact ⟨x,mem_univ _,e_ext h _ _ ((hf₁ x).trans ha'.symm) ((hf₂ x).trans hx.symm)⟩

end Bottom

theorem orbit_card (hh : h ≠ 0) (_hL : L.Monic) (hc : IsCoprime L h)
    (hb : B.det = h^2) (hl : L ∣ B 1 0) :
    Nat.card (orbit L h B) =
      ∑ D ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j),
        Fintype.card F ^ D.natDegree := by
  obtain ⟨p⟩ := make_bottom hh B
  rw [card_fits hh hc hb hl,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hmap : ∀ e ∈ (univ : Finset (Rt h)).filter (fits h B),
      p.label e ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j) :=
    fun e he => p.label_mem hh (mem_filter.mp he).2
  have hsum := sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hsum
  exact hsum.symm.trans (sum_congr rfl fun _ hD => p.fiber_card hh hb hD)

theorem orbit_weight (hh : h ≠ 0) (hL : L.Monic) (hc : IsCoprime L h)
    (hb : B.det = h^2) (hl : L ∣ B 1 0) (w : ℂ) :
    (Nat.card (orbit L h B) : ℂ) * w =
      ∑ D ∈ monicDivisors h,
        if ∀ i j, D ∣ B i j then (Fintype.card F : ℂ)^D.natDegree * w else 0 := by
  rw [orbit_card hh hL hc hb hl,Nat.cast_sum,sum_mul,sum_filter]
  simp only [Nat.cast_pow]

end FruitG1.RowLattice
end
end
end BreachPort
