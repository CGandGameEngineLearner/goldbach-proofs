
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.BNMonomial
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.Parabolic
import Mathlib.Algebra.Field.ZMod


/-!
# BN-pairs for SL₂ and GL₂ over any field

A single row operation clears the top left entry of any matrix outside the
upper triangular subgroup. Left multiplication by an anti-diagonal matrix
then returns it to that subgroup. This supplies both the generation and step
axioms. The fixed shear with parameter 1 witnesses thickness even over 𝔽₂.
-/

namespace LFInfra.RootTits

open Matrix DoubleCoset
open scoped MatrixGroups

namespace RankOne

variable {G K : Type*} [Group G] [Field K] (ρ : G →* Matrix (Fin 2) (Fin 2) K)

/-- Lifts of the elementary upper shears and of a signed permutation matrix. -/
structure Generators where
  u : K → G
  s : G
  shear : ∀ t, ρ (u t) = !![1, t; 0, 1]
  reflection : ρ s = !![0, -1; 1, 0]

variable (D : Generators ρ)

theorem shear_upper (t : K) : D.u t ∈ upper ρ := by
  rw [mem_upper, D.shear]
  rfl

theorem reflection_anti : Anti ρ D.s := by
  simp [Anti, D.reflection]

theorem projection_surjective (d : Generators ρ) : Function.Surjective (projection ρ) := by
  intro w
  rcases cases_W w with rfl | rfl
  · exact ⟨1, map_one _⟩
  · have h := reflection_anti ρ d
    exact ⟨⟨d.s, Or.inr h⟩, (projection_swap ρ _).mpr h⟩

theorem clear_entry (g : G) (hg : g ∉ upper ρ) :
    ρ (D.u (-(ρ g 0 0 / ρ g 1 0)) * g) 0 0 = 0 := by
  rw [mem_upper] at hg
  simp [Matrix.mul_apply, D.shear, Fin.sum_univ_two, div_mul_cancel₀ _ hg]

/-- Any anti-diagonal lift represents the entire open cell. -/
theorem open_cell (d : Generators ρ) {g a : G} (hg : g ∉ upper ρ) (ha : Anti ρ a) :
    g ∈ doubleCoset a (upper ρ) (upper ρ) := by
  let u := d.u (-(ρ g 0 0 / ρ g 1 0))
  have hu : u ∈ upper ρ := shear_upper ρ d _
  have ha' : ρ a⁻¹ 1 1 = 0 := by
    simp [map_inv_matrix, Matrix.inv_def, Matrix.adjugate_fin_two, ha.1]
  have hu' : ρ (u * g) 0 0 = 0 := clear_entry ρ d g hg
  have hb : a⁻¹ * (u * g) ∈ upper ρ := by
    rw [mem_upper, map_mul, Matrix.mul_apply, Fin.sum_univ_two, hu', ha', mul_zero,
      zero_mul, add_zero]
  exact mem_doubleCoset.mpr ⟨u⁻¹, (upper ρ).inv_mem hu, _, hb, by
    rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]⟩

theorem upper_cell {g a : G} (hg : g ∈ upper ρ) (ha : Diag ρ a) :
    g ∈ doubleCoset a (upper ρ) (upper ρ) := by
  have hb : a ∈ upper ρ := ha.1
  exact mem_doubleCoset.mpr ⟨g * a⁻¹, (upper ρ).mul_mem hg ((upper ρ).inv_mem hb), 1,
    (upper ρ).one_mem, by rw [mul_one, inv_mul_cancel_right]⟩

theorem generate (d : Generators ρ) : upper ρ ⊔ monomial ρ = ⊤ := by
  apply top_unique
  have h₁ : upper ρ ≤ upper ρ ⊔ monomial ρ := le_sup_left
  have h₂ : monomial ρ ≤ upper ρ ⊔ monomial ρ := le_sup_right
  intro g _
  by_cases h : g ∈ upper ρ
  · exact h₁ h
  have hs := reflection_anti ρ d
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp (open_cell ρ d h hs)
  exact (upper ρ ⊔ monomial ρ).mul_mem
    ((upper ρ ⊔ monomial ρ).mul_mem (h₁ hx) (h₂ (Or.inr hs))) (h₁ hy)

theorem two_cells (d : Generators ρ) {a : G} (ha : Anti ρ a) (n : monomial ρ) (g : G) :
    g ∈ doubleCoset (a * (n : G)) (upper ρ) (upper ρ) ∪
      doubleCoset (n : G) (upper ρ) (upper ρ) := by
  rcases (mem_monomial ρ).mp n.property with hd | ht
  · by_cases h : g ∈ upper ρ
    · exact Or.inr (upper_cell ρ h hd)
    · exact Or.inl (open_cell ρ d h (anti_diag ρ ha hd))
  · by_cases h : g ∈ upper ρ
    · exact Or.inl (upper_cell ρ h (anti_anti ρ ha ht))
    · exact Or.inr (open_cell ρ d h ht)

theorem thick (d : Generators ρ) {a : G} (ha : Anti ρ a) :
    ∃ b ∈ upper ρ, a * b * a ∉ upper ρ := by
  refine ⟨d.u 1, shear_upper ρ d 1, ?_⟩
  simp [mem_upper, Matrix.mul_apply, Fin.sum_univ_two, d.shear, ha.1, ha.2, anti_ne_zero ρ ha]

/-- The rank-one Tits system for any such representation. -/
noncomputable def pair (d : Generators ρ) : TitsBNPair G W where
  B := upper ρ
  N := monomial ρ
  π := projection ρ
  S := {swap}
  surj := projection_surjective ρ d
  ker := projection_ker ρ
  gen := generate ρ d
  simple_gen := swap_generates
  invol := by
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    rw [hs, swap_square]
  step := fun s hs w b _ => two_cells ρ d ((projection_swap ρ s).mp hs) w (s * b * (w : G))
  thick := fun s hs => thick ρ d ((projection_swap ρ s).mp hs)

variable (K) in
def slGenerators : Generators (SpecialLinearGroup.coeMonoidHom :
    SL(2, K) →* Matrix (Fin 2) (Fin 2) K) where
  u t := .mk !![1, t; 0, 1] (by simp [Matrix.det_fin_two_of])
  s := .mk !![0, -1; 1, 0] (by simp [Matrix.det_fin_two_of])
  shear _ := rfl
  reflection := rfl

variable (K) in
def glGenerators : Generators (Units.coeHom (Matrix (Fin 2) (Fin 2) K)) where
  u t := SpecialLinearGroup.toGL ((slGenerators K).u t)
  s := SpecialLinearGroup.toGL (slGenerators K).s
  shear _ := rfl
  reflection := rfl

/-- The two Bruhat indices are distinguished by a single matrix entry. -/
theorem mem_swap_cell (d : Generators ρ) (g : G) :
    g ∈ (pair ρ d).cell swap ↔ ρ g 1 0 ≠ 0 := by
  have h : g ∈ (pair ρ d).cell 1 ↔ ρ g 1 0 = 0 := by
    rw [TitsBNPair.cell_one]
    exact mem_upper ρ
  refine ⟨fun hs h₀ => swap_ne_one (((pair ρ d).bruhat g).unique hs (h.mpr h₀)), ?_⟩
  intro hn
  obtain ⟨w, hw⟩ := (pair ρ d).exists_cell g
  rcases cases_W w with rfl | rfl
  · exact (hn (h.mp hw)).elim
  · exact hw

end RankOne

open RankOne

variable (K : Type*) [Field K]

/-- The standard BN-pair on the determinant-one matrices. -/
noncomputable def sl2BN : TitsBNPair (SL(2, K)) W :=
  pair _ (slGenerators K)

/-- The standard BN-pair on all invertible matrices. -/
noncomputable def gl2BN : TitsBNPair (GL (Fin 2) K) W :=
  pair _ (glGenerators K)

theorem sl2_open_cell (g : SL(2, K)) : g ∈ (sl2BN K).cell swap ↔ g 1 0 ≠ 0 :=
  mem_swap_cell _ (slGenerators K) g

theorem gl2_open_cell (g : GL (Fin 2) K) : g ∈ (gl2BN K).cell swap ↔ g.val 1 0 ≠ 0 :=
  mem_swap_cell _ (glGenerators K) g

/-- The same rank-one classification in characteristic two, including the smallest field. -/
theorem rankOne_binary (g : SL(2, ZMod 2)) (h : GL (Fin 2) (ZMod 2)) :
    (g ∈ (sl2BN (ZMod 2)).cell swap ↔ g 1 0 ≠ 0) ∧
    (h ∈ (gl2BN (ZMod 2)).cell swap ↔ h.val 1 0 ≠ 0) :=
  ⟨sl2_open_cell _ g, gl2_open_cell _ h⟩

/-- The same criterion over the field of three elements. -/
theorem rankOne_ternary (g : SL(2, ZMod 3)) (h : GL (Fin 2) (ZMod 3)) :
    (g ∈ (sl2BN (ZMod 3)).cell swap ↔ g 1 0 ≠ 0) ∧
    (h ∈ (gl2BN (ZMod 3)).cell swap ↔ h.val 1 0 ≠ 0) :=
  ⟨sl2_open_cell _ g, gl2_open_cell _ h⟩

end LFInfra.RootTits
