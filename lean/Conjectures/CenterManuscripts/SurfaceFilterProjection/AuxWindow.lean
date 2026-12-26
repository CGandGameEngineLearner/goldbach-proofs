import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxAltInterface

namespace SFD.Alt
noncomputable section
open Polynomial
open Matrix Finset
variable {K : Type*} [Field K]

abbrev I := Fin 3
abbrev Mat (R : Type*) := Matrix I I R

variable {R : Type*} [CommRing R]
def binom (K R : Type*) [Field K] [CommRing R] [Algebra K R] (d : ℕ) : R[X] :=
  C (algebraMap K R (d.factorial:K)⁻¹) * descPochhammer (R) d

def windowR (K : Type*) [Field K] [Algebra K R] (m : ℕ) (A N B : Mat R) : Mat R[X] := Matrix.of fun i j =>
  ∑ d ∈ range m, C ((A*N^d*B) i j) * binom K R d

variable [Algebra K R]
lemma binom_zero : binom K R 0 = 1 := by simp [binom]
lemma binom_one : binom K R 1 = X := by simp [binom]

lemma binom_eval [CharZero K] (n d : ℕ) : (binom K R d).eval (n:R) = (n.choose d:R) := by
  have hd : (d.factorial:K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  rw [binom,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc]
  rw [← map_natCast (algebraMap K R) d.factorial,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul]

lemma windowR_degree [IsDomain R] (m : ℕ) (A N B : Mat R) (i j : I) :
    (windowR K m A N B i j).natDegree ≤ m-1 := by
  simp only [windowR,Matrix.of_apply]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
    ((descPochhammer_natDegree _ _).le.trans (by have := mem_range.mp hd;omega)))

variable {F : R} {A N B : Mat R} {m : ℕ}
omit [Algebra K R] in
lemma pow_div (hn : ∀ i j, F ∣ N i j) (d : ℕ) : ∀ i j, F^d ∣ (N^d) i j := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro i j
    rw [pow_succ,pow_succ,Matrix.mul_apply]
    exact Finset.dvd_sum (fun k _ => mul_dvd_mul (ih i k) (hn k j))

omit [Algebra K R] in
lemma window_div (hn : ∀ i j, F ∣ N i j) (d : ℕ) : ∀ i j, F^d ∣ (A*N^d*B) i j := by
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum (fun k _ => Dvd.dvd.mul_right ?_ _)
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum (fun l _ => (pow_div hn d l k).mul_left _)

omit [Algebra K R] in
lemma pow_formula (A N B : Mat R) (n : ℕ) (i j : I) :
    (A*(N+1)^n*B) i j = ∑ d ∈ range (n+1), (A*N^d*B) i j * (n.choose d:R) := by
  rw [(Commute.one_right N).add_pow n,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro d hd
  rw [one_pow,mul_one,← mul_assoc,mul_assoc,Nat.cast_comm _ B,← mul_assoc,← Nat.cast_comm _ (A*N^d*B),← nsmul_eq_mul]
  simp only [Matrix.smul_apply,nsmul_eq_mul,mul_comm]

omit [Algebra K R] in
lemma sum_congr_mod {M N : ℕ} {f : ℕ → R}
    (hM : ∀ d, M ≤ d → F ∣ f d) (hN : ∀ d, N ≤ d → F ∣ f d) :
    F ∣ (∑ d ∈ range M, f d) - ∑ d ∈ range N, f d := by
  let J := Ideal.span ({F} : Set R)
  have aux {m : ℕ} (h : ∀ d, m ≤ d → F ∣ f d) (hle : m ≤ M+N) :
      (Ideal.Quotient.mk J) (∑ d ∈ range m, f d) =
      (Ideal.Quotient.mk J) (∑ d ∈ range (M+N), f d) := by
    rw [map_sum,map_sum]
    refine Finset.sum_subset (range_mono hle) ?_
    intro d _ hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (h d (by simp only [mem_range] at hd;omega)))
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    ((aux hM (by omega)).trans (aux hN (by omega)).symm))

lemma windowR_eval [CharZero K] (hn : ∀ i j, F ∣ N i j) (m n : ℕ) (A B : Mat R) (i j : I) :
    F^m ∣ (windowR K m A N B i j).eval (n:R) - (A*(N+1)^n*B) i j := by
  simp only [windowR,Matrix.of_apply,eval_finsetSum,eval_mul,eval_C,binom_eval,pow_formula]
  refine sum_congr_mod ?_ ?_
  · intro d hd
    exact ((pow_dvd_pow _ hd).trans (window_div (A:=A) (B:=B) hn d i j)).mul_right _
  intro d hd
  simp [Nat.choose_eq_zero_of_lt (show n < d by omega)]

abbrev window (m : ℕ) (A N B : Mat K[X]) : Mat K[X][X] := windowR K m A N B
lemma window_degree (m : ℕ) (A N B : Mat K[X]) (i j : I) :
    (window m A N B i j).natDegree ≤ m-1 := windowR_degree _ _ _ _ _ _

end
end SFD.Alt
