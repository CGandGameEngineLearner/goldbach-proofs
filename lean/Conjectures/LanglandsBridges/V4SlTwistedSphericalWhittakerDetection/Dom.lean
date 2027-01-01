import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Defs

namespace TW

private def stepU {F : Type} [Field F] {n : ℕ} (i j : Fin n) (h : i < j) (x : F) : G F n :=
  let E := Matrix.single i j x
  have he : E * E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.ne.symm _
  ⟨1 + E, 1 - E, by rw [mul_sub, mul_one, add_mul, one_mul, he, add_zero, add_sub_cancel_right],
    by rw [mul_add, mul_one, sub_mul, one_mul, he, sub_zero, sub_add_cancel]⟩

theorem dom {F : Type} [Field F] {n : ℕ} (O : ValuationSubring F) (ϖ : Fˣ) (ψ : F → ℂˣ)
    (hv : ∀ a : ℤ, ((ϖ ^ a : Fˣ) : F) ∈ O ↔ 0 ≤ a)
    (hψ : ∀ x, (∀ t ∈ O, ψ (x*t) = 1) ↔ x ∈ O)
    (W : G F n → ℂ) (hl : ∀ u, N u → ∀ g, W (u * g) = (θ ψ u : ℂ) * W g)
    (hr : ∀ k, K O k → ∀ g, W (g*k) = W g)
    (a : Fin n → ℤ) (hne : W (D ϖ a) ≠ 0) : Antitone a := by
  have step : ∀ i j : Fin n, i.val + 1 = j.val → a j ≤ a i := by
    intro i j hij
    have h : i < j := by omega
    apply sub_nonneg.mp
    apply (hv _).mp
    rw [zpow_sub, ← div_eq_mul_inv, Units.val_div_eq_div_val]
    apply (hψ _).mp
    intro t ht
    let x : F := (ϖ ^ a i : Fˣ).val / (ϖ ^ a j : Fˣ).val * t
    have hn : N (stepU i j h x) := by
      constructor
      · intro r s hrs
        have hns : ¬(i = r ∧ j = s) := by omega
        simp [stepU, Matrix.one_apply, Matrix.single_apply, hrs.ne.symm, hns]
      · intro r
        have hns : ¬(i = r ∧ j = r) := by omega
        simp [stepU, Matrix.one_apply, Matrix.single_apply, hns]
    have hk : K O (stepU i j h t) := by
      intro r s
      have hn1 : (1 : Matrix (Fin n) (Fin n) F) r s ∈ O := by
        rw [Matrix.one_apply]
        split
        · exact O.one_mem
        · exact O.zero_mem
      have hn2 : Matrix.single i j t r s ∈ O := by
        rw [Matrix.single_apply]
        split
        · exact ht
        · exact O.zero_mem
      exact ⟨add_mem hn1 hn2, sub_mem hn1 hn2⟩
    have he : stepU i j h x * D ϖ a = D ϖ a * stepU i j h t := by
      apply Units.ext
      change (1 + Matrix.single i j x) * Matrix.diagonal (fun k => (ϖ ^ a k : Fˣ).val) =
        Matrix.diagonal (fun k => (ϖ ^ a k : Fˣ).val) * (1 + Matrix.single i j t)
      rw [add_mul, one_mul, mul_add, mul_one]
      congr 1
      ext r s
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
      split
      · next h' =>
          obtain ⟨rfl, rfl⟩ := h'
          unfold x
          field_simp
      · simp
    have hx : θ ψ (stepU i j h x) = ψ x := by
      unfold θ
      congr 1
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hij, stepU, Matrix.one_apply, h.ne, Matrix.single_apply]
        · intro s _ hs
          rw [if_neg (by omega)]
        · simp
      · intro r _ hr'
        apply Finset.sum_eq_zero
        intro s _
        split
        · next hrs =>
            have hne' : r ≠ s := by omega
            simp [stepU, Matrix.one_apply, Matrix.single_apply, hne', hr'.symm]
        · rfl
      · simp
    have e := hl _ hn (D ϖ a)
    rw [he, hr _ hk, hx] at e
    exact Units.ext (mul_right_cancel₀ hne (e.symm.trans (one_mul _).symm))
  intro i j hij
  generalize hd : j.val - i.val = d
  induction d generalizing i with
  | zero =>
    have he : i = j := by omega
    rw [he]
  | succ d ih =>
    let l : Fin n := ⟨i.val + 1, by omega⟩
    have hl' : i.val + 1 = l.val := rfl
    exact le_trans (@ih l (by omega) (by omega)) (step i l hl')

end TW
