-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Laurent.Series.Scalars

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
variable {F R A : Type} [OpField F] [OpField R] [Ring A] {X : Ser F} {x : F} {a : ℝ} {T : Set Site}

theorem exists_factor_C (h : X ∈ series F) (l : ‖X‖ ≤ ‖x‖) : ∃ P ∈ series F, ∃ Q ∈ series F, P * C x * Q = X := by
  obtain ⟨Y, r, m⟩ := exists_image X
  have i : X * Y * (X * Y) = X * Y := by rw [← mul_assoc, r]
  obtain ⟨U, V, -, u, v, -, -, e⟩ := exists_conj i m
  rw [← rank_mul_quasi r, ← rank_coeff_idem i m] at l
  obtain ⟨p, q, f⟩ := exists_factor l
  rw [← e, ← f] at r
  exact ⟨U * C p, by is_series, C q * V * X, by is_series, by simpa [mul_assoc] using r⟩

theorem exists_C_factor (l : ‖x‖ ≤ rk a X) : ∃ P ∈ series F, ∃ Q ∈ series F, P * X * Q = C x := by
  obtain ⟨Y, s⟩ := exists_smith a X
  obtain ⟨U, V, -, u, v, -, o, e⟩ := exists_conj s.idem s.image
  rw [← s.rank_image, ← rank_coeff_idem s.idem s.image] at l
  generalize coeff 0 (X * Y) = y at e l
  obtain ⟨p, q, rfl⟩ := exists_factor l
  have := s.inverse
  exact ⟨C p * V, by is_series, Y * U * C q, by is_series, by simp [mul_assoc, ← mul_assoc X, ← e, ← mul_assoc V, o]⟩

theorem rank_eq_of_constants (c : T.Countable) {i : A →+* Ser F} (j : Injective i) (r : ∀ X, X ∈ range i ↔ X ∈ series F ∧ Lies Tᶜ X) (f : A →+* R)
    (h : ∀ P x, i P = C x → ‖f P‖ = ‖x‖) (P : A) : ‖f P‖ = ‖i P‖ := by
  have m (P) := (r _).1 ⟨P, rfl⟩
  have le {X Y} : (∃ P ∈ series F, ∃ Q ∈ series F, P * i X * Q = i Y) → ‖f Y‖ ≤ ‖f X‖ := fun ⟨P, p, Q, q, e⟩ => by
    obtain ⟨g, k, l⟩ := (lies_prod.2 ⟨(m X).2, (m Y).2⟩).exists_copy c (Nominal.lies (P, Q))
    simp only [Prod.smul_mk, lies_prod, Prod.mk.injEq] at k l
    obtain ⟨P', p⟩ := (r _).2 ⟨copy_mem_series p, l.1⟩
    obtain ⟨Q', q⟩ := (r _).2 ⟨copy_mem_series q, l.2⟩
    obtain rfl : P' * X * Q' = Y := j (by simpa [p, q, k] using congrArg (g • ·) e)
    simpa using rank_mul_le_mid ..
  have const {s : ℝ} (p : 0 ≤ s) (l : s ≤ 1) : ∃ Q x, i Q = C x ∧ ‖x‖ = s := by
    obtain ⟨x, -, e⟩ := exists_idempotent F p l
    obtain ⟨g, -, l⟩ := (m 0).2.exists_copy c (Nominal.lies x)
    exact ((r (C (g • x))).2 ⟨C_mem_series, C.lies_iff.2 l⟩).imp fun _ k => ⟨_, k, by simpa⟩
  refine le_antisymm ?_ (le_of_tendsto' (tendsto_rk_atTop _) fun a => ?_)
  · obtain ⟨Q, x, e, n⟩ := const (norm_nonneg (i P)) (rank_le_one _)
    exact (le (e ▸ exists_factor_C (m P).1 n.ge)).trans ((h _ _ e).trans n).le
  · obtain ⟨Q, x, e, n⟩ := const (rk_nonneg a (i P)) (rk_le_one ..)
    exact ((h _ _ e).trans n).ge.trans (le (e ▸ exists_C_factor n.le))

theorem rank_hom (f : LaurentSeries F →+* R) (h : ∀ x, ‖f (HahnSeries.single 0 x)‖ = ‖x‖) (P) : ‖f P‖ = ‖of P‖ :=
  rank_eq_of_constants countable_empty of_injective (fun X => (and_iff_left (by simpa using Nominal.lies X)).symm) f
    (fun P x e => by rw [of_injective (e.trans (C_def x)), h]) P

theorem exists_hom (f : LaurentSeries F →+* R) (s : ∀ (g : Sym) P, f (g • P) = g • f P) (h : ∀ x, ‖f (HahnSeries.single 0 x)‖ = ‖x‖) :
    ∃ φ : Ser F →ₒ R, ∀ P, φ (of P) = f P := OpHom.exists_extension denseRange_of of_smul f s (rank_hom f h)

theorem ext_of {φ ψ : Ser F →ₒ R} (h : ∀ P, φ (of P) = ψ (of P)) : φ = ψ := OpHom.ext_dense denseRange_of h
theorem ext_series {φ ψ : Ser F →ₒ R} (h : ∀ X ∈ series F, φ X = ψ X) : φ = ψ := ext_of fun _ => h _ (of_mem_series _)

end GaussianFoundations.Laurent.Ser
