
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.FiniteGeometry
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Analysis.Complex.Polynomial.Basic


/-! From integral representation matrices to complex irreducibles and
multiplicities. Each finite certificate checks a basis of the whole group
algebra, including noncentral test functions. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open CategoryTheory

variable {G : Type} [Group G]
def Realizes (χ : G → ℤ) : Prop :=
  ∃ V : FDRep ℂ G, ∀ g, V.character g = (χ g : ℂ)

theorem integral_model {d : ℕ} (χ : G → ℤ) (A : G → Matrix (Fin d) (Fin d) ℤ)
    (h₁ : A 1 = 1) (h₂ : ∀ a b, A (a*b) = A a * A b)
    (ht : ∀ g, (A g).trace = χ g) : Realizes χ := by
  let f : G →* Matrix (Fin d) (Fin d) ℤ := ⟨⟨A,h₁⟩,h₂⟩
  let B : G →* Matrix (Fin d) (Fin d) ℂ := (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp f
  let ρ : Representation ℂ G (Fin d → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp B
  refine ⟨FDRep.of ρ, fun g => ?_⟩
  change LinearMap.trace ℂ _ (Matrix.toLin' (B g)) = _
  rw [Matrix.trace_toLin'_eq, ← ht]
  change ((A g).map (Int.castRingHom ℂ)).trace = _
  simp [Matrix.trace]

theorem integral_line (χ : G → ℤ) (h₁ : χ 1 = 1)
    (h₂ : ∀ a b, χ (a*b) = χ a * χ b) : Realizes χ := by
  apply integral_model χ (fun g => Matrix.of (fun _ _ : Fin 1 => χ g))
  · ext i j
    simp [h₁, Matrix.one_apply, Subsingleton.elim i j]
  · intro a b
    ext i j
    simp [Matrix.mul_apply, h₂]
  · intro g
    simp [Matrix.trace]

variable [Fintype G] [DecidableEq G] {n : ℕ}

def TableCorrect (L : AbelianList G) [Fintype (G ⧸ L.lattice)]
    (χ : Fin n → G → ℤ) (μ : Fin n → ℕ) : Prop :=
  (∀ i, ∃ V : FDRep ℂ G, Simple V ∧ (∀ g, V.character g = (χ i g : ℂ)) ∧
    Module.finrank ℂ (V ⟶ FDRep.of (translations G (G ⧸ L.lattice))) = μ i) ∧
  (∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) ∧
  (∀ g, LinearMap.trace ℂ _ (translations G (G ⧸ L.lattice) g) =
    ∑ i, (μ i : ℂ) * χ i g) ∧
  (∀ g, L.geo g = ∑ i, (μ i : ℤ) * χ i g)

theorem certify_table (L : AbelianList G) [Fintype (G ⧸ L.lattice)]
    (χ : Fin n → G → ℤ) (μ : Fin n → ℕ)
    (models : ∀ i, Realizes (χ i))
    (hn : ∀ i, ∑ g, χ i g * χ i g⁻¹ = (Fintype.card G : ℤ))
    (hm : ∀ i, ∑ g, L.geo g * χ i g⁻¹ = (Fintype.card G : ℤ) * μ i)
    (hd : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g)
    (he : ∀ g, L.geo g = ∑ i, (μ i : ℤ) * χ i g) :
    TableCorrect L χ μ := by
  refine ⟨fun i => ?_, hd, fun g => ?_, he⟩
  · obtain ⟨V,hV⟩ := models i
    refine ⟨V, (FDRep.simple_iff_char_is_norm_one V).mpr ?_, hV, ?_⟩
    · simp only [hV, Nat.card_eq_fintype_card]
      exact_mod_cast hn i
    · let W := FDRep.of (translations G (G ⧸ L.lattice))
      have hW (g : G) : W.character g = (L.geo g : ℂ) := L.permutation_value g
      have hnz : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      let := invertibleOfNonzero hnz
      have h := V.scalar_product_char_eq_finrank_equivariant W
      have hsum : ∑ g, W.character g * V.character g⁻¹ = (Nat.card G : ℂ) * μ i := by
        simp only [hW, hV, Nat.card_eq_fintype_card]
        exact_mod_cast hm i
      rw [hsum, inv_mul_cancel_left₀ hnz] at h
      exact Nat.cast_injective (R := ℂ) h.symm
  · rw [L.permutation_value, he]
    push_cast
    rfl

theorem TableCorrect.any_test {L : AbelianList G} [Fintype (G ⧸ L.lattice)]
    {χ : Fin n → G → ℤ} {μ : Fin n → ℕ} (h : TableCorrect L χ μ) (f : G →₀ ℂ) :
    testTrace (translations G (G ⧸ L.lattice)) f =
      ∑ i, (μ i : ℂ) * ∑ g ∈ f.support, f g * χ i g := by
  rw [trace_expansion]
  simp only [h.2.2.1, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LanglandsAutomorphic.TraceMaassSelberg
