import Conjectures.LanglandsBridges.ClassicalCayleyCommutant
import Mathlib
namespace MF
variable {k Γ L : Type} [Field k] [Group Γ]
def orth [Fintype L] (B : Matrix L L k) (r : Γ → Matrix L L k) :=
  {A : Matrix L L k | A.transpose * B * A = B ∧ ∀ g, Commute A (r g)}
theorem full (n : ℕ) (B : Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (r : Γ → Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (hB : IsUnit B) (hf : Set.Finite {u ∈ orth B r | u.det = 1}) :
    (orth B r).Finite := by
  apply (hf.union (hf.image (fun x => -x))).subset
  rintro u ⟨he, hc⟩
  have hn := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have ht : u.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul, sq, mul_right_comm]
    exact h
  rcases sq_eq_one_iff.mp ht with h1 | h1
  · exact Or.inl ⟨⟨he,hc⟩, h1⟩
  · right
    refine ⟨-u, ⟨⟨?_, ?_⟩, ?_⟩, neg_neg u⟩
    · simp only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg, he]
    · intro g
      exact (hc g).neg_left
    · rw [Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul, neg_one_sq, one_pow, h1]
      simp

end MF
namespace MF
variable {k H : Type} [Field k] [CharZero k] [Group H]
theorem adj (n : ℕ) (B : Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (δ : H →* Matrix (Fin (2*n+1)) (Fin (2*n+1)) k) (hB : IsUnit B) (hb : B.transpose = B)
    (hp : ∀ g, (δ g).transpose * B * δ g = B ∧ (δ g).det = 1)
    (hf : Set.Finite {u : Matrix (Fin (2*n+1)) (Fin (2*n+1)) k | IsUnit u ∧ u.transpose * B * u = B ∧ u.det = 1 ∧
      ∀ g, u * δ g = δ g * u}) :
    ∀ M, (∀ g, Commute M (δ g)) → M.transpose * B = B * M := by
  have hf' : Set.Finite {u ∈ MF.orth B δ | u.det = 1} := by
    apply hf.subset
    rintro u ⟨⟨he,hc⟩,hu⟩
    have hh : IsUnit u.det := by rw [hu]; exact isUnit_one
    exact ⟨(Matrix.isUnit_iff_isUnit_det u).mpr hh,he,hu,fun g => (hc g).eq⟩
  have hv := MF.full n B δ hB hf'
  exact (Conjectures.LanglandsBridges.ClassicalCayleyCommutant k H (Fin (2*n+1)) B
    δ.toHomUnits (fun _ => 1) hB (.inl hb)
    (fun g => by rw [Units.val_one,one_smul]; exact (hp g).1)
    (hv.subset (fun _ h => ⟨h.2,h.1⟩))).1

variable {I : Type} [Fintype I] [DecidableEq I]
theorem noAlternating (B : Matrix I I k) (δ : H →* Matrix I I k) (hB : IsUnit B)
    (hb : B.transpose = B) (hp : ∀ g, (δ g).transpose * B * δ g = B ∧ (δ g).det = 1)
    (ha : ∀ M, (∀ g, Commute M (δ g)) → M.transpose * B = B * M)
    (A : Matrix I I k) (ht : A.transpose = -A)
    (hi : ∀ g, (δ g).transpose * A * δ g = A) : A = 0 := by
  let M := hB.unit.inv * A
  have he : B * M = A := by
    unfold M
    rw [← Matrix.mul_assoc, show B * hB.unit.inv = 1 from hB.unit.val_inv, Matrix.one_mul]
  have hc : ∀ g, Commute M (δ g) := by
    intro g
    have h1 : ((δ g).transpose * B) * (M * δ g) = ((δ g).transpose * B) * (δ g * M) := by
      rw [← Matrix.mul_assoc _ (δ g), (hp g).1, ← Matrix.mul_assoc _ M, Matrix.mul_assoc _ B M, he]
      exact hi g
    have hu : IsUnit (δ g) := (δ.toHomUnits g).isUnit
    have hu' : IsUnit (δ g).transpose := by simpa using hu
    exact (hu'.mul hB).mul_left_cancel h1
  have e := congrArg Matrix.transpose he
  rw [Matrix.transpose_mul,hb,ha M hc,he,ht] at e
  ext i j
  have h := congrArg (fun Z => Z i j) e
  change A i j = -A i j at h
  exact (mul_eq_zero.mp (show (2 : k) * A i j = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two_ne_zero

theorem noMixed (B : Matrix I I k) (δ : H →* Matrix I I k) (hB : IsUnit B)
    (hp : ∀ g, (δ g).transpose * B * δ g = B ∧ (δ g).det = 1)
    (hn : ∀ x : I → k, (∀ g, (δ g).mulVec x = x) → x = 0)
    (A : Matrix I (Fin 2) k) (hi : ∀ g, (δ g).transpose * A = A) : A = 0 := by
  let M := hB.unit.inv * A
  have he : B * M = A := by
    unfold M
    rw [← Matrix.mul_assoc, show B * hB.unit.inv = 1 from hB.unit.val_inv, Matrix.one_mul]
  have hc (g : H) : δ g * M = M := by
    have hu : IsUnit (δ g) := (δ.toHomUnits g).isUnit
    have hu' : IsUnit (δ g).transpose := by simpa using hu
    let u := (hu'.mul hB).unit
    have h1 : u.val * (δ g * M) = u.val * M := by
      change ((δ g).transpose * B) * (δ g * M) = ((δ g).transpose * B) * M
      rw [← Matrix.mul_assoc, (hp g).1, Matrix.mul_assoc _ B M, he, hi]
    have h2 := congrArg (fun X => u.inv * X) h1
    simpa only [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul] using h2
  have hm : M = 0 := by
    ext i j
    exact congrFun (hn (M.col j) (fun g => by rw [← Matrix.col_mul_eq_mulVec_col,hc])) i
  rw [← he,hm,Matrix.mul_zero]
end MF
