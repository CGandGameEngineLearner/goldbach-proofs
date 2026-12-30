import Mathlib
-- Jihao Liu, Global Langlands reciprocity and functoriality over function fields, liuxiv 2612.0205v2, Theorem 1.2. https://jihaoliu.org/liuxiv.html Classical groups, sections 4–9. Auxiliary step from Danus facts/9a9b4c1702818b9f.md L81. Split primitive Whittaker test and dominance.



theorem whunit {F : Type} [Field F] (O : Subring F) {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (t : F) (ht : t ∈ O) :
    ∃ K : (Matrix (Fin n) (Fin n) (↥O))ˣ, K.val.map O.subtype = 1 + Matrix.single i j t := by
  let E := Matrix.single i j (⟨t, ht⟩ : O)
  have he : E * E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
  have h₁ : (1 + E) * (1 - E) = 1 := by
    rw [mul_sub, mul_one, add_mul, one_mul, he, add_zero, add_sub_cancel_right]
  have h₂ : (1 - E) * (1 + E) = 1 := by
    rw [mul_add, mul_one, sub_mul, one_mul, he, sub_zero, sub_add_cancel]
  refine ⟨⟨1 + E, 1 - E, h₁, h₂⟩, ?_⟩
  change O.subtype.mapMatrix (1 + E) = _
  rw [map_add, map_one]
  exact congrArg (1 + ·) (Matrix.map_single i j (⟨t, ht⟩ : O) O.subtype)




theorem whmat {F : Type} [Field F] {n : ℕ} (a : Fin n → Fˣ) (i j : Fin n) (t : F) :
    (1 + Matrix.single i j ((a i).val / (a j).val * t)) * Matrix.diagonal (fun i => (a i).val) =
    Matrix.diagonal (fun i => (a i).val) * (1 + Matrix.single i j t) := by
  rw [add_mul, one_mul, mul_add, mul_one]
  congr 1
  ext r s
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      field_simp
  · simp




theorem whchain {F : Type} [Field F] (O : Subring F) {n : ℕ} (a : Fin n → Fˣ)
    (h : ∀ i j : Fin n, i.val + 1 = j.val → (a i).val / (a j).val ∈ O) :
    ∀ i j : Fin n, i ≤ j → (a i).val / (a j).val ∈ O := by
  intro i j hij
  generalize hd : j.val - i.val = d
  induction d generalizing i with
  | zero =>
    have he : i = j := Fin.ext (by omega)
    subst i
    rw [div_self (a j).ne_zero]
    exact O.one_mem
  | succ d ih =>
    let k : Fin n := ⟨i.val + 1, by omega⟩
    have hk : i.val + 1 = k.val := rfl
    have hprod := O.mul_mem (h i k hk) (ih k (by omega) (by omega))
    rwa [div_mul_div_cancel₀ (a k).ne_zero] at hprod



theorem Conjectures.LanglandsBridges.PrimitiveWhittakerDominantDiagonal : (by
  classical
  exact
    ∀ (F : Type) [Field F] (O : Subring F) (ψ : F → ℂ)
      (n : ℕ) (W : Matrix (Fin n) (Fin n) F → ℂ) (a : Fin n → Fˣ),
      (∀ x, Iff (∀ t ∈ O, ψ (x*t) = 1) (x ∈ O)) →
      (∀ i j : Fin n, i.val + 1 = j.val → ∀ x M,
        W ((1 + Matrix.single i j x) * M) = ψ x * W M) →
      (∀ M, ∀ K : (Matrix (Fin n) (Fin n) (↥O))ˣ,
        W (M * (K.val.map O.subtype)) = W M) →
      W (Matrix.diagonal fun i => (a i).val) ≠ 0 →
      ∀ i j : Fin n, i ≤ j → (a i).val / (a j).val ∈ O) := by
  classical
  intro F _ O ψ n W a hψ hw hi hne
  apply whchain O a
  intro i j hj
  apply (hψ _).mp
  intro t ht
  obtain ⟨K,hK⟩ := whunit O i j (by intro h; subst i; omega) t ht
  let D := Matrix.diagonal (fun i => (a i).val)
  have e := hw i j hj ((a i).val / (a j).val * t) D
  change W ((1 + Matrix.single i j _) * (Matrix.diagonal (fun i => (a i).val))) = _ at e
  rw [whmat, ← hK, hi] at e
  exact (mul_right_cancel₀ hne (e.symm.trans (one_mul _).symm))
