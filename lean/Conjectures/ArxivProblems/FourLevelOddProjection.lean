import Mathlib
import Conjectures.ArxivProblems.FourLevelOddProjection.Directions

/-! The four parallel levels, in coordinates centered on the bisecting singleton. -/
namespace LayerParity

open Finset
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y : Finset E} {a : ℝ}

def correction (X Y : Finset E) (z : E) (a : ℝ) :=
  insert (a⁻¹ • (-z)) ((X.image (fun x => (1 + a)⁻¹ • (x - z))) ∪
    (Y.image (fun y => (1 - a)⁻¹ • (y + z))))

theorem correction_hit (X Y : Finset E) (z : E) (ha : a ≠ 0) (hm : a ≠ -1) (hp : a ≠ 1)
    (v : E) (t : ℝ) :
    t ∈ project (correction X Y z a) v ↔
      inner ℝ z v + a * t ∈ insert 0 (lower (project X v) t ∪ upper (project Y v) t) := by
  have h₁ : 1 + a ≠ 0 := by intro e; apply hm; linarith
  have h₂ : 1 - a ≠ 0 := sub_ne_zero.mpr hp.symm
  simp only [project, correction, lower, upper, image_insert, image_union, image_image,
    mem_insert, mem_union, mem_image, Function.comp_apply, real_inner_smul_left, inner_neg_left,
    inner_sub_left, inner_add_left]
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [inv_mul_eq_div, eq_div_iff ha]
    constructor <;> intro e <;> linarith
  · apply exists_congr
    intro x
    refine and_congr_right fun _ => ?_
    rw [inv_mul_eq_div, div_eq_iff h₁]
    constructor <;> intro e <;> linarith
  · apply exists_congr
    intro y
    refine and_congr_right fun _ => ?_
    rw [inv_mul_eq_div, div_eq_iff h₂]
    constructor <;> intro e <;> linarith

theorem four_levels (D : IsConnected ({0}ᶜ : Set E)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (z : E) (ha : a ≠ 0) (hm : a ≠ -1) (hp : a ≠ 1) :
    ∃ v : E, v ≠ 0 ∧ ∃ t : ℝ,
      Odd (values (project X v) (project Y v) (inner ℝ z v) a t).card := by
  by_contra he
  simp only [not_exists, not_and] at he
  have hZ : (correction X Y z a).Nonempty := insert_nonempty _ _
  exact impossible D hX hY hZ fun v hv =>
    matches_of_even (he v hv) (correction_hit X Y z ha hm hp v)

end
end LayerParity

theorem Conjectures.ArxivProblems.FourLevelOddProjection : (by
  classical
  exact ∀ (n : ℕ), 2 ≤ n →
    ∀ X Y : Set (EuclideanSpace ℝ (Fin n)), X.Finite → X.Nonempty → Y.Finite → Y.Nonempty →
    ∀ (z : EuclideanSpace ℝ (Fin n)) (a : ℝ), a ≠ 0 → a ≠ -1 → a ≠ 1 →
    ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ ∃ t : ℝ,
      Odd (insert (inner ℝ z v + a * t) (insert (0 : ℝ)
        (Set.image (fun x => inner ℝ x v - t) X ∪
         Set.image (fun y => t - inner ℝ y v) Y))).ncard) := by
  classical
  intro n hn X Y hX nx hY ny z a ha hm hp
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa using (show 1 < n from hn)
  have D := isConnected_compl_singleton_of_one_lt_rank hr 0
  obtain ⟨v, hv, t, h⟩ := LayerParity.four_levels D (hX.toFinset_nonempty.mpr nx)
    (hY.toFinset_nonempty.mpr ny) z ha hm hp
  refine ⟨v, hv, t, ?_⟩
  rw [← Set.ncard_coe_finset] at h
  simpa only [LayerParity.values, LayerParity.lower, LayerParity.upper, LayerParity.project,
    Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.image_image,
    Set.Finite.coe_toFinset] using h
