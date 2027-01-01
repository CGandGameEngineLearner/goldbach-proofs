import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Counting
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card

namespace GlobalSeries
open AdelicHN IsDedekindDomain
open scoped WithZero
noncomputable section

def Codes (q d m n : ℕ) := Fin m → Fin (m + m) → Fin (q ^ (d * (n+1)))

instance (q d m n : ℕ) : Fintype (Codes q d m n) := by unfold Codes; infer_instance

lemma code_count (q d m n : ℕ) :
    Fintype.card (Codes q d m n) = q ^ (d * (n + 1) * (m + m) * m) := by
  unfold Codes
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    pow_mul q (d * (n+1) * (m+m)),pow_mul q (d * (n+1))]

theorem shells {q d m : ℕ} (hq : 1 < q) (hd : 0 < d) (hm : 0 < m)
    (C : ℝ) (hC : 0 ≤ C) (σ : ℝ) (hs : (m : ℝ) < σ) :
    Summable (fun i : Σ n : ℕ, Codes q d m n =>
      C * (q : ℝ) ^ (-(2 * (d : ℝ) * m * σ) * (i.1 : ℝ))) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [summable_sigma_of_nonneg (fun _ => mul_nonneg hC (Real.rpow_nonneg hq0.le _))]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  let b := 2 * (d : ℝ) * m * ((m : ℝ) - σ)
  have hb : b < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hd') hm') (sub_neg.mpr hs)
  have h := summable_geometric_of_lt_one (Real.rpow_nonneg hq0.le b)
    (Real.rpow_lt_one_of_one_lt_of_neg hq' hb)
  apply (h.mul_left (C * (q : ℝ) ^ (2 * (d : ℝ) * m * m))).congr
  intro n
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,code_count,nsmul_eq_mul,Nat.cast_pow,
    ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast,mul_assoc C,
    ← Real.rpow_add hq0, mul_left_comm _ C, ← Real.rpow_add hq0]
  congr 2
  unfold b
  push_cast
  ring

theorem shell_test {I : Type} {q d m : ℕ} (hq : 1 < q) (hd : 0 < d) (hm : 0 < m)
    {C : ℝ} (hC : 0 ≤ C) {σ : ℝ} (hs : (m : ℝ) < σ)
    (a : I → ℂ) (e : Function.support a → Σ n : ℕ, Codes q d m n) (hi : Function.Injective e)
    (h : ∀ i, ‖a i.val‖ ≤ C * (q : ℝ) ^ (-(2 * (d : ℝ) * m * σ) * ((e i).1 : ℝ))) :
    Summable a := by
  have hu : Summable (fun i : Function.support a => a i.val) :=
    Summable.of_norm_bounded ((shells hq hd hm C hC σ hs).comp_injective hi) h
  have hv := (summable_subtype_iff_indicator (s := Function.support a) (f := a)).mp hu
  exact hv.congr (fun i => by
    by_cases hi' : i ∈ Function.support a
    · rw [Set.indicator_of_mem hi']
    · rw [Set.indicator_of_notMem hi']
      exact (not_not.mp hi').symm)

theorem norm_twist {q : ℕ} (hq : 1 < q) (m : ℕ) (s : ℂ) (x : ℂ) (v : ℤ) :
    ‖(((q : ℝ) ^ v : ℝ) : ℂ) ^ (s + ((m : ℂ) / 2)) * x‖ =
      (q : ℝ) ^ ((v : ℝ) * (s.re + (m : ℝ) / 2)) * ‖x‖ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_one.trans hq
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos hq' _),
    Real.rpow_intCast_mul hq'.le]
  simp

lemma compare_term {q m d : ℕ} (hq : 1 < q) {s : ℂ} (hs : (m : ℝ) / 2 < s.re)
    {x : ℂ} {v V : ℤ} {n : ℕ} (hv : v ≤ V - 2 * (d : ℤ) * m * n)
    {B : ℝ} (hB : ‖x‖ ≤ B) :
    ‖(((q : ℝ) ^ v : ℝ) : ℂ) ^ (s + ((m : ℂ) / 2)) * x‖ ≤
      ((q : ℝ) ^ ((V : ℝ) * (s.re + (m : ℝ) / 2)) * B) *
        (q : ℝ) ^ (-(2 * (d : ℝ) * m * (s.re + (m : ℝ) / 2)) * (n : ℝ)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq'
  rw [norm_twist hq, mul_right_comm _ B,← Real.rpow_add hq0]
  apply mul_le_mul _ hB (norm_nonneg _) (Real.rpow_nonneg hq0.le _)
  apply Real.rpow_le_rpow_of_exponent_le hq'.le
  have hh : (v : ℝ) ≤ (V : ℝ) - 2 * (d : ℝ) * m * n := by exact_mod_cast hv
  apply (mul_le_mul_of_nonneg_right hh (by linarith [Nat.cast_nonneg (α := ℝ) m] :
    0 ≤ s.re + (m : ℝ) / 2)).trans
  exact le_of_eq (by ring)

end
end GlobalSeries
