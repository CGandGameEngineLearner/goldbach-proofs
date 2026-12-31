import Conjectures.TriangleLogSaving.Eg05.LabelSum

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform
open Fourier

structure Source (M W C k : ℕ) (U D : Finset ℕ) : Prop where
  kp : 0 < k
  small : ∀ b ∈ D, 0 < b ∧ b ≤ M^6
  prime : ∀ a ∈ U, Nat.Prime a
  range : RangeOf M W C U
  rough : ∃ R : ℕ, W^C ≤ R ∧ ∀ a ∈ U, Rough D (2*M^3/a/k) R

variable {M W N k a R C : ℕ} [NeZero N] {D U : Finset ℕ}

lemma local_sum (hk : 0 < k) (hd : ∀ b ∈ D, 0 < b) (a M W : ℕ) (t : ZMod N) :
    ∑ b ∈ range (2*M^3/a+1), rest M W k D b * character t ((a:ZMod N)*b) =
      (∑ m ∈ D, fluct (2*M^3/a/k) ((k:ZMod N)*(a:ZMod N)*t) m)/(W:ℂ)^5 := by
  rw [←sum_gap hk hd (2*M^3/a) t a,sum_div]
  refine sum_congr rfl fun b hb => ?_
  have hu := (Nat.lt_succ_iff.mp (mem_range.mp hb)).trans (Nat.div_le_self _ _)
  rw [rest,ite_eq_left hu,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    div_mul_eq_mul_div]

lemma local_bound (hk : 0 < k) (ha : 0 < a)
    (h : Rough D (2*M^3/a/k) R) (W : ℕ) (t : ZMod N) :
    ‖∑ b ∈ range (2*M^3/a+1), rest M W k D b * character t ((a:ZMod N)*b)‖*R ≤
      (13*(↑(2*M^3:ℕ):ℝ)/(W:ℝ)^5)*(a:ℝ)⁻¹ := by
  rw [local_sum hk (fun _ hb => h.bpos hb),norm_div,norm_pow,Complex.norm_natCast,
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (h.cancel _).trans
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc]
  have he := (Nat.mul_le_mul_right a (Nat.div_le_self (2*M^3/a) k)).trans
    (Nat.div_mul_le_self (2*M^3) a)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

lemma Source.lower_fourier (s : Source M W C k U D) (h : Span M W)
    (hc : 1 ≤ C) (hn : N = 8*M^3) (t : ZMod N) :
    ‖coeff (restrict N (err M W k U D)) t‖ ≤ ((W:ℝ)^C)⁻¹ := by
  have hw : 100 ≤ (W:ℝ) := by exact_mod_cast h.wide
  have hw0 : 0 < (W:ℝ) := by linarith
  have hp : 0 < M^3 := pow_pos h.mpos _
  obtain ⟨R,hr,hro⟩ := s.rough
  let g := restrict N (err M W k U D)
  have he : FactorSum (2*M^3) U g (rest M W k D) :=
    err_factored h s.small s.prime k
  have ht : ∀ a ∈ U, 0 < a ∧ a ≤ M^6 := fun a ha => ⟨(s.prime a ha).pos,
    ((Nat.le_pow hc).trans (s.range a ha).2).trans (Nat.le_pow (by decide))⟩
  rw [coeff,Fintype.expect_eq_sum_div_card,ZMod.card,he.total (by omega),
    norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast NeZero.pos N)]
  apply (norm_sum_le ..).trans
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (show (W:ℝ)^C ≤ R by exact_mod_cast hr) (by positivity)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun a ha => local_bound s.kp (s.prime a ha).pos (hro a ha) W t)).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (mass_small h ht) (by positivity)).trans
  rw [hn]
  push_cast
  have hm : 0 < (M:ℝ) := by exact_mod_cast h.mpos
  field_simp
  have hl := pow_le_pow_right₀ (show (1:ℝ) ≤ W by linarith) (show 1 ≤ 3 by decide)
  rw [pow_one] at hl
  linarith

end EG05.Uniform
end
