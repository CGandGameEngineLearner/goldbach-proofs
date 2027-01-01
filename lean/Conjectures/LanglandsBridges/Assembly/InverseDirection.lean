import Conjectures.LanglandsBridges.Assembly.CentralSeed

namespace LiuEisenstein
variable {G K F : Type} [Group G] [Field K] [Field F] {m : ℕ}

/-- For the right action on a row whose weight is minimal, translate by the
inverse cocharacter. The shift is a common scalar, not a claimed group element. -/
theorem inverseRowDirection (R : G →* Matrix (Fin m) (Fin m) F) (o : Fin m)
    (τ : G) (π : F) (hπ : π ≠ 0) (wt : Fin m → ℤ)
    (diag : R τ = Matrix.diagonal (fun j => π ^ wt j))
    (low : ∀ j, j ≠ o → wt o < wt j) :
    ∃ (a : Fin m → ℕ) (z : ℤ), (∀ j, (a j : ℤ) = -wt j + z) ∧
      (∀ j, j ≠ o → a j < a o) ∧
      ∀ t : ℕ, R (τ⁻¹ ^ t) = Matrix.diagonal (fun j => π ^ ((t : ℤ) * (-wt j))) := by
  classical
  let z := Finset.univ.sup' (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨o,Finset.mem_univ _⟩) wt
  let a := fun j => (-wt j + z).toNat
  have he (j) : (a j : ℤ) = -wt j + z := by
    have h : wt j ≤ z := Finset.le_sup' wt (Finset.mem_univ j)
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨a,z,he,?_,?_⟩
  · intro j hj
    have h := low j hj
    have ho := he o
    have h' := he j
    omega
  have inv : R τ⁻¹ = Matrix.diagonal (fun j => π ^ (-wt j)) := by
    let A := Matrix.diagonal (fun j => π ^ (-wt j))
    have h : R τ * A = 1 := by
      rw [diag]
      unfold A
      rw [Matrix.diagonal_mul_diagonal]
      simp only [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hπ), Matrix.diagonal_one]
    calc
      R τ⁻¹ = R τ⁻¹ * (R τ * A) := by rw [h,mul_one]
      _ = A := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, map_mul, ih, inv, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    simp only [Nat.cast_succ, add_mul, one_mul, zpow_add₀ hπ]

/-- The normalized row used in the counting problem is the actual translated
row up to a nonzero, explicitly identified scalar for every depth. -/
theorem inverseTranslatedRow (R : G →* Matrix (Fin m) (Fin m) F) (o : Fin m)
    (τ : G) (π : F) (hπ : π ≠ 0) (wt : Fin m → ℤ)
    (diag : R τ = Matrix.diagonal (fun j => π ^ wt j))
    (low : ∀ j, j ≠ o → wt o < wt j) (ι : K →+* F) :
    ∃ (a : Fin m → ℕ) (z : ℤ), (∀ j, (a j : ℤ) = -wt j + z) ∧
      (∀ j, j ≠ o → a j < a o) ∧
      ∀ (t : ℕ) (γ g : G) (row : Fin m → K), (∀ j, R γ o j = ι (row j)) →
        ∀ k, row k ≠ 0 →
          let c := π ^ ((t : ℤ) * z) / ι (row k)
          c ≠ 0 ∧ ∀ b, (∑ j, (ι (row j / row k) * π ^ (t * a j)) * R g j b) =
            c * R (γ * τ⁻¹ ^ t * g) o b := by
  obtain ⟨a,z,ha,high,eq⟩ := inverseRowDirection R o τ π hπ wt diag low
  exact ⟨a,z,ha,high,fun t γ g row hr k hk => translatedRow R o γ _ g π hπ t z
    (fun j => -wt j) a ha (eq t) ι row hr k hk⟩

#print axioms inverseRowDirection
#print axioms inverseTranslatedRow
end LiuEisenstein
