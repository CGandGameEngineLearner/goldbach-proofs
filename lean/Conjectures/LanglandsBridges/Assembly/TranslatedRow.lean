import Conjectures.LanglandsBridges.Assembly.CartanDirections

namespace LiuEisenstein
open Finset
variable {G K F : Type} [Group G] [Field K] [Field F] {m : ℕ}

/-- Pass from the nonnegative exponents used in shell counting to the signed
weights of the actual cocharacter. Both the pivot and the common shift are kept. -/
theorem translatedRow (R : G →* Matrix (Fin m) (Fin m) F) (o : Fin m)
    (γ τ g : G) (π : F) (hπ : π ≠ 0) (t : ℕ) (z : ℤ) (wt : Fin m → ℤ)
    (a : Fin m → ℕ) (ha : ∀ j, (a j : ℤ) = wt j + z)
    (diag : R τ = Matrix.diagonal (fun j => π ^ ((t : ℤ) * wt j)))
    (ι : K →+* F) (row : Fin m → K) (hr : ∀ j, R γ o j = ι (row j))
    (k : Fin m) (hk : row k ≠ 0) :
    let c := π ^ ((t : ℤ) * z) / ι (row k)
    c ≠ 0 ∧ ∀ b, (∑ j, (ι (row j / row k) * π ^ (t * a j)) * R g j b) =
      c * R (γ * τ * g) o b := by
  intro c
  refine ⟨div_ne_zero (zpow_ne_zero _ hπ) ((map_ne_zero ι).mpr hk), ?_⟩
  intro b
  rw [map_mul, map_mul, diag, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, hr, map_div₀]
  have he : π ^ (t * a j) = π ^ ((t : ℤ) * wt j) * π ^ ((t : ℤ) * z) := by
    rw [← zpow_add₀ hπ, ← mul_add, ← ha, ← Nat.cast_mul, zpow_natCast]
  rw [he]
  unfold c
  ring

/-- Under the degree convention for principal divisors, the rational pivot
contributes zero total degree. This compares all nonzero entries, never ν(0). -/
theorem minimumRowShift (ν : F → ℤ) (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
    (c : F) (hc : c ≠ 0) (f h : Fin m → F) (he : ∀ j, f j = c * h j) (L : ℤ)
    (hmin : (∃ j, h j ≠ 0 ∧ ν (h j) = L) ∧ ∀ j, h j ≠ 0 → L ≤ ν (h j)) :
    (∃ j, f j ≠ 0 ∧ ν (f j) = ν c + L) ∧ ∀ j, f j ≠ 0 → ν c + L ≤ ν (f j) := by
  obtain ⟨⟨j,hj,ej⟩,lo⟩ := hmin
  constructor
  · exact ⟨j, by rw [he]; exact mul_ne_zero hc hj, by rw [he, hm _ _ hc hj, ej]⟩
  · intro l hl
    have nz : h l ≠ 0 := fun h0 => hl (by rw [he,h0,mul_zero])
    rw [he,hm _ _ hc nz]
    exact add_le_add_right (lo l nz) _

#print axioms translatedRow
#print axioms minimumRowShift
end LiuEisenstein
