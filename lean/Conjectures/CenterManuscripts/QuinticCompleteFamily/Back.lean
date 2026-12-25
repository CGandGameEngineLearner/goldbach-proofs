import Mathlib
import Conjectures.CenterManuscripts.QuinticNormalParameter
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Pts

/-! The backward direction: a point of A' on the curve with parameter e gives a solution of
the quadratic system with first coordinate e. -/

open Polynomial

namespace QCF
noncomputable section

theorem low_of_good (P : ℚ[X]) {N : ℕ} (hN : N ≤ 3) (g : ℚ) (v : ℚ[X]) (hN2 : N ≤ 2) :
    prj P hN (mkN P 3 (C g + P ^ 2 * v)) = mkN P N (C g) := by
  rw [prj_mk, mkN_eq_iff]
  exact ⟨P ^ (2 - N) * v, by
    rw [add_sub_cancel_left, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN2]⟩

theorem back (k : ℕ) (Qs : List (MvPolynomial (Fin (k + 1)) ℤ))
    (hQ : ∀ q ∈ Qs, q.totalDegree ≤ 2) (e : ℕ) (xb yb : BB (k + 1))
    (hx : xb ∈ Ap Qs) (hy : yb ∈ Ap Qs) (hq : qq e (io (k + 1) xb) (io (k + 1) yb)) :
    ∃ n : Fin (k + 1) → ℤ, n 0 = (e : ℤ) ∧ ∀ q ∈ Qs, MvPolynomial.eval n q = 0 := by
  haveI := isDomainAway (FA (k + 1)) (FA_ne (k + 1))
  haveI := charZeroAway (FA (k + 1)) (FA_ne (k + 1))
  haveI := intClosedAway (FA (k + 1)) (FA_ne (k + 1))
  have hres := qq_res (k + 1) e xb yb hq
  obtain ⟨u, ⟨hf, hg, hdvd, h17⟩, -⟩ := Conjectures.CenterManuscripts.QuinticNormalParameter
    (BB (k + 1)) (not_unit_17 (FA (k + 1)) (FA_prim (k + 1))) e xb yb hres
  have hux : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2) * (1 + 17 * (e : BB (k + 1)) * (u - 1)) := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hg
    linear_combination -hg
  have huy : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hf
    linear_combination -hf
  obtain ⟨v, hv⟩ := hdvd
  obtain ⟨s, hs, a, ha, kk, n, hu⟩ := divisor_four (k + 1) u v hv.symm
  obtain ⟨γ, w1, w2, -, -, -, hyl, hyj⟩ := hy
  have hyL : rL (k + 1) 2 yb = mkN (Jl (k + 1)) 2 (C γ) := by
    rw [← prj_rho _ _ _ (by norm_num : 2 ≤ 3), hyl, low_of_good _ _ _ _ le_rfl]
  have hyJ : rJ (k + 1) 1 yb = mkN (Jq (k + 1)) 1 (C γ) := by
    rw [← prj_rho _ _ _ (by norm_num : 1 ≤ 3), hyj, low_of_good _ _ _ _ (by norm_num)]
  rw [hu] at h17 huy
  obtain ⟨rfl, rfl, rfl⟩ := pin (k + 1) s hs a ha kk n yb γ h17 huy hyL hyJ
  have hU : u = uU (k + 1) n := by rw [hu, uU_form]
  rw [hU] at hux
  obtain ⟨h1, h2⟩ := jets_x (k + 1) n xb e hux
  obtain ⟨g, v1, v2, d1, d2, hlin, hxl, hxj⟩ := hx
  rw [hxl] at h1
  rw [hxj] at h2
  obtain ⟨-, e1⟩ := rep_unique _ (k + 1) (Jl_degree (k + 1)) _ _ _ _ d1 (V1_natDeg n) h1
  obtain ⟨-, e2⟩ := rep_unique _ (k + 1) (Jq_degree (k + 1)) _ _ _ _ d2 (V2_natDeg _ e) h2
  rw [e1, e2] at hlin
  obtain ⟨hn, h0⟩ := (lin_iff Qs hQ n e).mp hlin
  exact ⟨n, h0, hn⟩

end
end QCF
