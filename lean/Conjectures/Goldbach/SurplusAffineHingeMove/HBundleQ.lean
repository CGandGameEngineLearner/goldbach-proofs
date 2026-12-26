import Conjectures.Goldbach.SurplusAffineHingeMove.HElementary
import Conjectures.Goldbach.SurplusAffineHingeMove.HBundleDefs
import Conjectures.Goldbach.SurplusAffineHingeMove.HSupport
namespace NianAffineMove.HS
open Finset
open scoped Classical
noncomputable section

def price (C : ℝ) (N g : ℕ) : ℝ :=
  C * oddEuler N * oddEuler g * ((N:ℝ)/g) / (Real.log N)^2

lemma price_nn {C : ℝ} (hC : 0 < C) (N g : ℕ) : 0 ≤ price C N g := by
  have := oddEuler_positive N
  have := oddEuler_positive g
  unfold price
  positivity

def BillLimit : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (N g r s : ℕ) (T : Finset ℕ), 2 ≤ N → Even N → 1 ≤ g → 1 ≤ r → 1 ≤ s →
  (∀ q ∈ T, q.Prime ∧ 1 ≤ 8*(s:ℝ)*u N q) →
    ((T.filter (fun q => q*r ∈ support N g)).card:ℝ) ≤
      price C N g * ((s:ℝ)^2 * (oddEuler r/(r:ℝ)))

lemma bill_limit (S : HSieveLaw) : BillLimit := by
  obtain ⟨C,hC,h⟩ := S
  refine ⟨64*C,by positivity,?_⟩
  intro N g r s T hN he hg hr hs ht
  have hn : 0 < N := by omega
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  let T' := T.filter (fun q => q*r ∈ support N g)
  let Q := (N:ℝ) / ((g*r:ℕ):ℝ)
  have hr' := oddEuler_positive r
  have hg' := oddEuler_positive g
  have hn' := oddEuler_positive N
  have hQ0 : 0 < Q := by unfold Q; positivity
  have hq (q : ℕ) (hq : q ∈ T') :
      q.Prime ∧ (q:ℝ) ≤ Q ∧ ∀ p : ℕ, p.Prime → p ∣ N-(g*r)*q → N < p^3 := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hq
    obtain ⟨_,h₂,_,h₃⟩ := mem_filter.mp h₁
    rw [show g*r*q = g*(q*r) by ring]
    refine ⟨(ht q h₀).1,?_,h₃⟩
    unfold Q
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show q*(g*r) ≤ N by rw [show q*(g*r) = g*(q*r) by ring]; exact h₂.le)
  rcases T'.eq_empty_or_nonempty with hem|hne
  · change (T'.card:ℝ) ≤ _
    rw [hem,card_empty,Nat.cast_zero]
    exact mul_nonneg (price_nn (by positivity) N g) (by positivity)
  obtain ⟨q,hqt⟩ := hne
  obtain ⟨hqp,hq',_⟩ := hq q hqt
  have hQ : 1 ≤ Q := le_trans (by exact_mod_cast hqp.one_le) hq'
  have hg1 : 1 ≤ g*r := Nat.mul_pos hg hr
  have hQ' : Q ≤ (N:ℝ) :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hg1)
  have hx := h N (g*r) Q T' hN he hg1 hQ hQ' hq
  have hlog : 0 < Real.log (2*Q) := Real.log_pos (by linarith)
  have hu := (ht q (mem_filter.mp hqt).1).2
  unfold u at hu
  rw [← mul_div_assoc,le_div_iff₀ hL,one_mul] at hu
  have hhq := Real.log_le_log (Nat.cast_pos.mpr hqp.pos : (0:ℝ)<q)
    (show (q:ℝ) ≤ 2*Q by linarith)
  have hv := hu.trans (mul_le_mul_of_nonneg_left hhq (by positivity))
  have hcost : 1 / (Real.log (2*Q))^2 ≤ 64*(s:ℝ)^2 / (Real.log N)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (pow_le_pow_left₀ hL.le hv 2).trans_eq (by ring)
  apply hx.trans
  rw [div_eq_mul_one_div]
  calc
    _ ≤ C * oddEuler N * (oddEuler g * oddEuler r) * Q *
          (64*(s:ℝ)^2 / (Real.log N)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (oddEuler_mul g r) (by positivity)) hQ0.le) hcost
        (by positivity) (by positivity)
    _ = _ := by
      unfold price Q
      rw [Nat.cast_mul]
      field_simp

lemma fibre (U T : Finset ℕ) (r : ℕ) (v : ℝ) :
    (∑ m ∈ U, ∑ _q ∈ T.filter (fun q => q*r=m), v) =
      ((T.filter (fun q => q*r ∈ U)).card:ℝ)*v := by
  simp only [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq,← sum_filter, sum_const,nsmul_eq_mul]

end
end NianAffineMove.HS
