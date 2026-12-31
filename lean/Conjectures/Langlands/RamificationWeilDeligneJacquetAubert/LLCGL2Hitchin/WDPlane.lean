
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas



/-! Two-dimensional linear algebra for the geometric Frobenius convention. -/

namespace LanglandsGaloisGeo.LLCGL2Hitchin.WD

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {x y z : V} {a b c : K} {A : End K V}

/-- Split semisimplicity in dimension two, expressed without choosing coordinates. -/
def Diagonalizable (f : End K V) : Prop :=
  ∃ (v w : V) (r s : K), LinearIndependent K ![v, w] ∧ f v = r • v ∧ f w = s • w

lemma coordinates (d : finrank K V = 2) (h : LinearIndependent K ![x, y]) (v : V) :
    ∃ r s : K, r • x + s • y = v := by
  have e : Fintype.card (Fin 2) = finrank K V := by simp [d]
  let B := basisOfLinearIndependentOfCardEqFinrank h e
  have coe : ⇑B = ![x, y] := coe_basisOfLinearIndependentOfCardEqFinrank h e
  exact ⟨B.repr v 0, B.repr v 1, by
    simpa only [Fin.sum_univ_two, coe, Matrix.cons_val_zero, Matrix.cons_val_one]
      using B.sum_repr v⟩

lemma scalar_on_plane (d : finrank K V = 2) (h : LinearIndependent K ![x, y])
    (hx : A x = a • x) (hy : A y = a • y) (v : V) : A v = a • v := by
  obtain ⟨r, s, rfl⟩ := coordinates d h v
  rw [map_add, map_smul, map_smul, hx, hy, smul_add, smul_comm r a, smul_comm s a]

lemma independent_eigenvectors (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : A x = a • x) (ey : A y = b • y) (ne : a ≠ b) :
    LinearIndependent K ![x, y] := by
  refine linearIndependent_fin2.mpr ⟨hy, ?_⟩
  change ∀ r : K, r • y ≠ x
  rintro r rfl
  rw [map_smul, ey, smul_comm r b] at ex
  exact ne (smul_left_injective K hx ex.symm)

/-- For a nonscalar diagonalizable endomorphism the two eigenlines are all of them. -/
lemma eigenline (d : finrank K V = 2) (h : LinearIndependent K ![x, y])
    (ex : A x = a • x) (ey : A y = b • y) (ne : a ≠ b)
    (hz : z ≠ 0) (ez : A z = c • z) :
    (c = a ∧ ∃ r : K, r • x = z) ∨ (c = b ∧ ∃ s : K, s • y = z) := by
  obtain ⟨r, s, rfl⟩ := coordinates d h z
  rw [map_add, map_smul, map_smul, ex, ey, smul_add, smul_comm c r, smul_comm c s,
    smul_smul, smul_smul, smul_smul, smul_smul] at ez
  obtain ⟨hr, hs⟩ := h.eq_of_pair ez
  by_cases h₀ : r = 0
  · have h₁ : s ≠ 0 := by
      intro e
      simp [h₀, e] at hz
    exact .inr ⟨(mul_left_cancel₀ h₁ hs).symm, s, by simp [h₀]⟩
  have e := mul_left_cancel₀ h₀ hr
  have h₁ : s = 0 := by
    by_contra hn
    exact ne (e.trans (mul_left_cancel₀ hn hs).symm)
  exact .inl ⟨e.symm, r, by simp [h₁]⟩

lemma power_eigenvector (ex : A x = a • x) (m : ℕ) : (A ^ m) x = a ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ex, map_smul, ih, smul_smul, pow_succ']

lemma nilpotent_on_line (hA : ∀ v, A (A v) = 0) (hx : x ≠ 0) (r : K)
    (ex : r • x = A x) : A x = 0 := by
  have hv := hA x
  rw [← ex, map_smul, ← ex, smul_smul, smul_eq_zero, or_iff_left hx, mul_eq_zero,
    or_self] at hv
  rw [← ex, hv, zero_smul]

lemma killed_on_simple_line {N : End K V} (d : finrank K V = 2)
    (h : LinearIndependent K ![x, y]) (ex : A x = a • x) (ey : A y = b • y)
    (ne : a ≠ b) (hc : ∀ v, A (N v) = N (A v)) (hn : ∀ v, N (N v) = 0) :
    N x = 0 := by
  by_contra hnx
  have e : A (N x) = a • N x := by rw [hc, ex, map_smul]
  rcases eigenline d h ex ey ne hnx e with ⟨_, r, hr⟩ | ⟨he, _⟩
  · exact hnx (nilpotent_on_line hn (h.ne_zero 0) r hr)
  · exact ne he

lemma nilpotent_zero {N : End K V} (d : finrank K V = 2)
    (h : LinearIndependent K ![x, y]) (ex : A x = a • x) (ey : A y = b • y)
    (ne : a ≠ b) (hc : ∀ v, A (N v) = N (A v)) (hn : ∀ v, N (N v) = 0) :
    N = 0 := by
  have hx := killed_on_simple_line d h ex ey ne hc hn
  have hy := killed_on_simple_line d (LinearIndependent.pair_symm_iff.mpr h) ey ex ne.symm hc hn
  ext v
  obtain ⟨r, s, rfl⟩ := coordinates d h v
  simp [hx, hy]

end LanglandsGaloisGeo.LLCGL2Hitchin.WD
