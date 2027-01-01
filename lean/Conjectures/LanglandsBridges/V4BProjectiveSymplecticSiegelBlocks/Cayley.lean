import Mathlib
import Conjectures.LanglandsBridges.ClassicalCayleyCommutant
namespace SB
variable {k Γ I : Type} [Field k] [CharZero k] [Group Γ] [Fintype I] [DecidableEq I]
theorem cayley [Nonempty I] (B : Matrix I I k) (σ : Γ →* (Matrix I I k)ˣ)
    (χ : Γ →* kˣ) (ht : B.transpose = -B) (hB : IsUnit B)
    (hσ : ∀ g, (σ g).val.transpose * B * (σ g).val = (χ g : k) • B)
    (hfin : ∃ S : Finset (Matrix I I k), ∀ X : Matrix I I k,
      (X.transpose * B * X = B ∧ ∀ g : Γ, ∃ c : kˣ,
        X * (σ g).val = (c : k) • ((σ g).val * X)) → ∃ Y ∈ S, ∃ c : kˣ, X = (c : k) • Y) :
    (∀ A, (∀ g, Commute A (σ g).val) → A.transpose * B = B * A) ∧
    (∀ A D, (∀ g, Commute A (σ g).val) → (∀ g, Commute D (σ g).val) → Commute A D) := by
  classical
  obtain ⟨S,hS⟩ := hfin
  let T := fun Y : Matrix I I k => {X : Matrix I I k |
    X.transpose * B * X = B ∧ ∃ c : kˣ, X = (c : k) • Y}
  have ft (Y : Matrix I I k) : (T Y).Finite := by
    by_cases h : (T Y).Nonempty
    · obtain ⟨Z,hz,c,hc⟩ := h
      apply (Set.finite_singleton Z |>.insert (-Z)).subset
      rintro X ⟨hx,d,hd⟩
      let t := (d : k) / (c : k)
      have he : X = t • Z := by
        rw [hd,hc, smul_smul, show t * (c : k) = (d : k) from div_mul_cancel₀ _ c.ne_zero]
      rw [he, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        hz, smul_smul, ← sq] at hx
      have hsq : t^2 = 1 := by
        apply smul_left_injective k hB.ne_zero
        exact hx.trans (one_smul k B).symm
      rcases sq_eq_one_iff.mp hsq with h1|h1
      · simp [he,h1]
      · simp [he,h1]
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  have hf : {A : Matrix I I k | (∀ g, Commute A (σ g).val) ∧ A.transpose * B * A = B}.Finite := by
    apply (S.finite_toSet.biUnion (fun Y _ => ft Y)).subset
    rintro X ⟨hx,ho⟩
    obtain ⟨Y,hy,h⟩ := hS X ⟨ho, fun g => ⟨1, by simpa using (hx g).eq⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨Y,hy,ho,h⟩
  have h := Conjectures.LanglandsBridges.ClassicalCayleyCommutant k Γ I B σ χ hB (Or.inr ht) hσ hf
  exact ⟨h.1,h.2.1⟩
end SB
