import Mathlib

/- The reciprocal factor and formal derivative identities are adapted from
Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesSpectralPart1,
FqMonicThree.TrueL. Here the coefficient relation is independent of the base curve. -/
open Polynomial
open scoped Classical
namespace SunLow.Newton

private noncomputable def linearZero (z:ℂ) : ℂ[X] := 1-Polynomial.C z*Polynomial.X
private noncomputable def polyProd (s:Multiset ℂ) : ℂ[X] := (s.map linearZero).prod
private noncomputable def geom (z:ℂ) : PowerSeries ℂ := PowerSeries.mk (fun n=>z^(n+1))
private noncomputable def poles (s:Multiset ℂ) : PowerSeries ℂ := (s.map geom).sum

private theorem reverse_lin (s:Multiset ℂ) :
    ((s.map (fun z:ℂ=>(X-C z))).prod).reverse=polyProd s := by
  induction s using Multiset.induction with
  | empty => simp [polyProd,reverse]
  | cons a s ih =>
    have ha : (X-C a).reverse=linearZero a := by
      rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one];rfl
    simp only [Multiset.map_cons,Multiset.prod_cons,reverse_mul_of_domain,ha,ih,polyProd]

theorem factor_reciprocal (P:ℂ[X]) (hp:P.coeff 0=1) :
    P=polyProd P.reverse.roots := by
  have htr:P.natTrailingDegree=0 := natTrailingDegree_eq_zero.mpr (Or.inr (hp ▸ one_ne_zero))
  have hd:P.reverse.natDegree=P.natDegree := by rw [reverse_natDegree,htr,Nat.sub_zero]
  have hm:P.reverse.Monic := by
    rw [Monic,reverse_leadingCoeff,trailingCoeff,htr,hp]
  have he: P.reverse.reverse=P := by
    change P.reverse.reflect P.reverse.natDegree=P
    rw [hd]; exact reflect_reflect
  have hf:=(IsAlgClosed.splits P.reverse).eq_prod_roots_of_monic hm
  exact he.symm.trans ((congrArg Polynomial.reverse hf).trans (reverse_lin _))

private theorem geom_identity (z:ℂ) :
    ((linearZero z : ℂ[X]):PowerSeries ℂ) * geom z=PowerSeries.C z := by
  unfold linearZero
  simp only [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_X,sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n;cases n with
  | zero => simp [geom]
  | succ n =>
    rw [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
    simp [geom,PowerSeries.coeff_mk,pow_succ,mul_comm]

private theorem deriv_factors (s:Multiset ℂ) :
    PowerSeries.derivative ((polyProd s:ℂ[X]):PowerSeries ℂ)=
      -(poles s)*((polyProd s:ℂ[X]):PowerSeries ℂ) := by
  induction s using Multiset.induction with
  | empty => simp [polyProd,poles]
  | cons a s ih =>
    have ha : PowerSeries.derivative ((linearZero a:ℂ[X]):PowerSeries ℂ)= -PowerSeries.C a := by
      rw [PowerSeries.derivative_coe]
      simp [linearZero]
    have hp : polyProd (a::ₘ s)=linearZero a*polyProd s := by simp [polyProd]
    have hsum:poles (a::ₘ s)=geom a+poles s := by simp [poles]
    rw [hp,hsum,Polynomial.coe_mul,Derivation.leibniz,ha,ih,smul_eq_mul,smul_eq_mul,←geom_identity a]
    ring

private theorem poles_coeff (s:Multiset ℂ) (n:ℕ) :
    PowerSeries.coeff n (poles s) = (s.map (fun a=>a^(n+1))).sum := by
  induction s using Multiset.induction with
  | empty => simp [poles]
  | cons a s ih =>
    have h : poles (a::ₘ s)=geom a+poles s := by simp [poles]
    rw [h,map_add,ih];simp [geom,PowerSeries.coeff_mk]


noncomputable def truncated (B : ℕ) (A : ℕ → ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range (B+1), monomial i (A i)

lemma coeff_truncated {B : ℕ} {A : ℕ → ℂ} (ha : ∀ n, B < n → A n = 0) (n : ℕ) :
    (truncated B A).coeff n = A n := by
  unfold truncated
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq',Finset.mem_range]
  split
  · rfl
  · exact (ha n (by omega)).symm

theorem power_sums {A T : ℕ → ℂ} {B : ℕ}
    (h0 : A 0 = 1) (ha : ∀ n, B < n → A n = 0)
    (hrec : ∀ n : ℕ, (n+1:ℕ) * A (n+1) =
      ∑ i ∈ Finset.range (n+1), T (i+1) * A (n-i)) :
    ∃ s : Multiset ℂ, s.card ≤ B ∧ ∀ n : ℕ, 0 < n → T n = -(s.map (fun a => a^n)).sum := by
  let P := truncated B A
  have hcoeff (n : ℕ) : P.coeff n = A n := coeff_truncated ha n
  have hd : P.natDegree ≤ B := natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
    (hcoeff n).trans (ha n hn)
  have hp : P.coeff 0 = 1 := (hcoeff 0).trans h0
  let s := P.reverse.roots
  refine ⟨s, (card_roots' _).trans ((reverse_natDegree_le _).trans hd),?_⟩
  let L : PowerSeries ℂ := P
  let Z : PowerSeries ℂ := PowerSeries.mk (fun n => T (n+1))
  have hl : P = polyProd s := factor_reciprocal P hp
  have hn : L ≠ 0 := by
    intro he
    have hm : PowerSeries.coeff 0 L = 1 := (Polynomial.coeff_coe P 0).trans hp
    rw [he,map_zero] at hm
    exact zero_ne_one hm
  have hdiff : PowerSeries.derivative L = Z*L := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_derivative,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [L,Z,PowerSeries.coeff_mk,Polynomial.coeff_coe,hcoeff]
    rw [mul_comm]
    simpa only [Nat.cast_add,Nat.cast_one] using hrec n
  have hdiff' : PowerSeries.derivative L = -(poles s)*L := by
    change PowerSeries.derivative (↑P:PowerSeries ℂ) = -(poles s)*↑P
    rw [hl]
    exact deriv_factors s
  have hid : Z = -(poles s) := mul_right_cancel₀ hn (hdiff.symm.trans hdiff')
  intro n hn'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  simpa only [Z,PowerSeries.coeff_mk,map_neg,poles_coeff] using
    congrArg (PowerSeries.coeff (R:=ℂ) m) hid

end SunLow.Newton
