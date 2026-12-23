import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Amplify
-- SPDX-License-Identifier: Apache-2.0

/-!
# Simultaneous double products contradict the rank theorem

This argument uses a rank at side y^80 only once. In particular it
does not require a direct sum theorem or a wreath product.
-/

namespace DoubleProduct

open OAI.LinearAlgebra.MatrixExponent

theorem incompatible (hup : omega ℂ < 12/5) (ht : Admissible ℂ 3)
    (hlow : ∀ (F : Type) [Field F] (n r : ℕ), 2 ≤ n → RankLE F n r →
      ¬ ((r:ℝ) < (n:ℝ)^((9:ℝ)/4))) : ¬ ((
by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H), (n : ℝ)^(2-ε) ≤ Nat.card H ∧ (Nat.card H : ℝ) ≤ (n : ℝ)^(2+ε) ∧ (∀ i, (n : ℝ)^(2-ε) ≤ ((A i).card : ℝ)*(B i).card) ∧ (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, ∀ u ∈ A i, ∀ v ∈ B i, x+y=u+v → x=u ∧ y=v) ∧ ∀ i j k, j ≠ k → ∀ x ∈ A i, ∀ y ∈ B i, ∀ u ∈ A j, ∀ v ∈ B k, x+y ≠ u+v
)) := by
  classical
  intro h
  obtain ⟨b, hb⟩ := small_outer hup ht
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp 100)
  let B₀ := b + m + 2^100
  obtain ⟨n,hn,H,inst,fin,A,B,_,hk,hAB,hu,hs⟩ :=
    h (1/100) (by norm_num) (B₀^100)
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨y,hy,hny,hy'⟩ := root_scale n B₀ (by unfold B₀; omega) hn.le
  have hyb : b ≤ y := by unfold B₀ at hy; omega
  have hym : m ≤ y := by unfold B₀ at hy; omega
  have hy₀ : 1000 ≤ y := by unfold B₀ at hy; omega
  have hy₂ : 2 ≤ y := by omega
  have hlog : 100 ≤ Real.log y :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (hm.le.trans (by exact_mod_cast hym))
  have hH : Fintype.card H ≤ y^205 := by
    rw [Nat.card_eq_fintype_card] at hk
    exact upper_size hy₂ hy' hk
  have d : Pairs A B := by
    refine ⟨hu,?_⟩
    intro i j k x hx z hz u h₁ v h₂ eq
    exact Classical.byContradiction (fun ne => hs i j k ne x hx z hz u h₁ v h₂ eq)
  obtain ⟨r,hr,alg⟩ := hb y hyb hy₂
  obtain ⟨enc⟩ := make_encoding A B d hy₀ hny hlog hH
    (fun i => lower_size hny (hAB i)) r hr
  have hsize : 2 ≤ y^80 * y^198 := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < y^198 by positivity))
    exact le_trans hy₂ (Nat.le_self_pow (by decide) _)
  apply hlow _ _ _ hsize (rank_product enc alg)
  rw [Fintype.card_prod, Fintype.card_prod]
  exact cheap_rank hy₂ hH

end DoubleProduct
