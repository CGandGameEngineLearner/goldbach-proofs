-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Curve.Defs
import GaussianModel.MaassForms.RichFields.CompleteLattice
import GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace Maass.Line
open GaussianFoundations Finset Filter

section
variable {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem excess_finsetInf_le₇ (a : α) (s : Finset I) (f : I → α) : exc a (s.inf f) ≤ ∑ i ∈ s, exc a (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_rank_sub_rank_inf₂]
  | cons i s _ h => rw [inf_cons, sum_cons]; linarith [excess_inf_le₂ a (f i) (s.inf f)]
end

variable {k : Lin} [Tensor k] {R : Set Site} {X X' Y Y' S : k.Sub Unit} {I : Type*} {s : Finset I}

theorem excess_product₂ (x : On R X) (x' : On R X') (y : On Rᶜ Y) (y' : On Rᶜ Y') : exc (X ⊓ Y) (X' ⊔ Y') = exc X X' * exc Y Y' := by
  have a := isProduct_inf.excess_layer₂ (a := X) (a' := X') (b := Y ⊔ Y') (b' := Y') (by indep) (by indep) (by indep) (by indep) le_sup_right
  simp only [top_inf_eq] at a
  rw [show exc Y Y' = rk (Y ⊔ Y') - rk Y' from rfl, ← a]
  have b : Y' ⊔ X ⊓ (Y ⊔ Y') = Y' ⊔ X ⊓ Y := by
    rw [Indep.inf_sup (by indep) (by indep), sup_comm (X ⊓ Y), ← sup_assoc, sup_of_le_left (inf_le_right : X ⊓ Y' ≤ Y')]
  have c : exc (Y' ⊔ X ⊓ Y) (Y' ⊔ X' ⊓ (Y ⊔ Y')) = exc (X ⊓ Y) (Y' ⊔ X' ⊓ (Y ⊔ Y')) := by
    simp only [exc]; rw [← sup_sup_distrib_left, sup_left_comm]
  rw [b, c, ← sup_inf_assoc_of_le _ le_sup_right, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc (X ⊓ Y), sup_comm Y' X',
    inf_of_le_left (b := Y ⊔ Y') (inf_le_left.trans (inf_le_right.trans le_sup_left))]

theorem inf_sup_indep (h : Indep X Y) (h' : Indep X' Y) : X ⊓ X' ⊔ Y = (X ⊔ Y) ⊓ (X' ⊔ Y) := by
  simpa [sup_comm Y] using isProduct_inf.layer_inf (a := X) (a' := X') (b := ⊤) (b' := Y) (by simp) h (by simp) h' le_top

theorem finsetInf_sup_indep {X : I → k.Sub Unit} (x : ∀ i, On R (X i)) (y : On Rᶜ Y) : s.inf X ⊔ Y = s.inf fun i => X i ⊔ Y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => rw [inf_cons, inf_cons, ← h, inf_sup_indep (On.indep_compl (x i) y) (On.indep_compl ((On R).finsetInf fun i _ => x i) y)]

variable {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P] (T : Frame k G P) {E : I → Divisor G P} {A : I → k.Sub Unit}

theorem K_anti {E E' : Divisor G P} (h : E ≤ E') : T.K E' ≤ T.K E := by rw [← sup_of_le_right h, T.K_sup]; exact inf_le_left

theorem K_le (E : Divisor G P) : T.K E ≤ T.K 0 := K_anti T bot_le

theorem rk_space (h : 0 ≤ T.width) : rk (T.K 0) = T.unit * T.width := by simp [T.rk_K, h]

theorem excess_kernel_le_mass₂ (E : Divisor G P) : exc (T.K 0) (T.K E) ≤ T.unit * E.mass := by
  rw [excess_of_ge₂ (K_le T E), T.rk_K, T.rk_K, ← mul_sub, Divisor.mass_zero]
  have := T.unit_pos; have := E.mass_nonneg; gcongr; grind

theorem disjoint_sum {B : Divisor G P} (h : ∀ i ∈ s, Disjoint B (E i)) : Disjoint B (∑ i ∈ s, E i) :=
  sum_induction _ (Disjoint B) (fun _ _ a b => Divisor.disjoint_add_right.2 ⟨a, b⟩) disjoint_bot_right h

theorem pairwise_cons {i h} (d : (↑(cons i s h) : Set I).PairwiseDisjoint E) : (s : Set I).PairwiseDisjoint E ∧ Disjoint (E i) (∑ j ∈ s, E j) :=
  ⟨d.subset (by simp), disjoint_sum fun j m => d (by simp) (by simp [m]) (by grind)⟩

theorem K_sum (d : (s : Set I).PairwiseDisjoint E) : T.K (∑ i ∈ s, E i) = T.K 0 ⊓ s.inf fun i => T.K (E i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => rw [sum_cons, ← Divisor.sup_eq_add (pairwise_cons d).2, T.K_sup, h (pairwise_cons d).1, inf_cons, inf_left_comm]

theorem excess_mark_le₂ (E : Divisor G P) (l : S ≤ T.K 0) (y : On T.sitesᶜ Y) (y' : On T.sitesᶜ Y') :
    exc S (T.K E ⊔ Y') ≤ exc S (T.K E ⊔ Y) + T.unit * E.mass * exc Y Y' := by
  have a := excess_triangle₄ S (T.K E ⊔ T.K 0 ⊓ Y) (T.K E ⊔ Y')
  have b : exc S (T.K E ⊔ T.K 0 ⊓ Y) = exc S (T.K E ⊔ Y) := by
    rw [inf_comm, ← sup_inf_assoc_of_le _ (K_le T E), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_of_le_left (inf_le_left.trans l)]
  have c := excess_sup_le₂ (T.K E) (T.K 0 ⊓ Y) (T.K E ⊔ Y')
  rw [excess_eq_zero₂.2 (le_sup_left : T.K E ≤ _), excess_product₂ (T.on_K _) (T.on_K _) y y'] at c
  linarith [mul_le_mul_of_nonneg_right (excess_kernel_le_mass₂ T E) (exc_nonneg Y Y')]

end Maass.Line
