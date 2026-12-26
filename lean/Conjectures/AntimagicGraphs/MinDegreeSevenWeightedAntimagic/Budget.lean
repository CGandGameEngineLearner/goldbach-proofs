import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelEdge
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Tests

/-! Counting residue constraints via degree sums, following Deng and Yu,
arXiv:2612.08507, Section 4, Step 2, equation (4.2). -/
namespace WAM.CutWitness.Reserved

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma budget_degrees :
    (∑ x : C.X, G.degree (x : V)) + (∑ y : C.Y, G.degree (y : V)) =
      2 * (R.H.card + 3 * C.Y.card) := by
  rw [R.edge_card, ← G.sum_degrees_eq_twice_card_edges]
  rw [sum_coe_sort C.X (fun v : V => G.degree v), sum_coe_sort C.Y (fun v : V => G.degree v),
    ← sum_union C.disjoint, C.cover]

lemma budget_arm (C : CutWitness G) (d : C.Y → C.X) (y : C.Y) :
    (∑ z : C.Y, if (y : V) ∈ arm C d z then (1 : ℕ) else 0) = 1 := by
  have h (z : C.Y) : (y : V) ∈ arm C d z ↔ y = z := by
    rw [arm, Sym2.mem_iff, or_iff_right (arm_ne_xy C (d z) y).symm]
    exact Subtype.val_inj
  simp [h]

lemma budget_leaf_degree (y : C.Y) :
    (univ.filter (fun i : R.H => (y : V) ∈ (i : Sym2 V))).card + 3 =
      G.degree (y : V) := by
  have he : (∑ e ∈ G.edgeFinset, if (y : V) ∈ e then (1 : ℕ) else 0) =
      G.degree (y : V) := by
    rw [sum_boole, ← SimpleGraph.incidenceFinset_eq_filter,
      G.card_incidenceFinset_eq_degree, Nat.cast_id]
  rw [← R.edgeOf_image, sum_image R.edgeOf_injective.injOn] at he
  simp only [Roles, Fintype.sum_sum_type, edgeOf, Sum.elim_inl, Sum.elim_inr] at he
  change (∑ i : R.H, if (y : V) ∈ (i : Sym2 V) then (1 : ℕ) else 0) +
    ((∑ z : C.Y, if (y : V) ∈ arm C R.f z then (1 : ℕ) else 0) +
     ((∑ z : C.Y, if (y : V) ∈ arm C R.a z then (1 : ℕ) else 0) +
      (∑ z : C.Y, if (y : V) ∈ arm C R.b z then (1 : ℕ) else 0))) = G.degree (y : V) at he
  rw [budget_arm, budget_arm, budget_arm, sum_boole, Nat.cast_id] at he
  exact he

lemma budget_leaf_coeff (y : C.Y) (hy : G.degree (y : V) = 7) :
    (∑ i : R.H, R.coeff y i) ≠ 0 := by
  have he : (univ.filter (fun i : R.H => (y : V) ∈ (i : Sym2 V))).card = 4 := by
    have := R.budget_leaf_degree y
    omega
  unfold coeff
  rw [sum_boole, he, ne_eq, ZMod.natCast_eq_zero_iff]
  decide

lemma budget_equations (A : Finset C.X) :
    (R.equations A).card ≤ A.card + C.X.card := by
  let M := univ.filter (fun x : C.X => p ≠ some x)
  let P := univ.filter (fun x : C.X => p = some x)
  have hsum : P.card + M.card = C.X.card := by
    simpa [P, M, Ne, Fintype.card_coe] using
      (card_filter_add_card_filter_not (s := univ) (fun x : C.X => p = some x))
  unfold equations
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  apply (Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _).trans
  change A.card + M.card + P.card ≤ _
  omega

theorem budget (hd : ∀ v, 7 ≤ G.degree v) (hy : C.Y.Nonempty)
    (A B : Finset C.X) (hp : ∀ x, p = some x → x ∈ B)
    (hb : 2 * (3*A.card + 2*B.card) + 3*C.X.card + 2*C.Y.card ≤
      ∑ x : C.X, G.degree (x : V)) :
    3*(R.equations A).card + 2*(R.tests B).card ≤ Fintype.card R.H ∧
    (Fintype.card R.H = 3*(R.equations A).card + 2*(R.tests B).card →
      3 ∣ Fintype.card R.H →
      ∃ v ∈ R.equations A ∪ R.tests B, (∑ i : R.H, R.coeff v i) ≠ 0) := by
  rw [Fintype.card_coe]
  have hE := R.budget_equations A
  have hT : (R.tests B).card ≤ (B.filter fun x => p ≠ some x).card := card_image_le
  have hF := card_filter_le B (fun x => p ≠ some x)
  have hXY : C.X.card ≤ C.Y.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective C.m C.inj
  have hsum := R.budget_degrees
  have hconst : (∑ _ : C.Y, (7 : ℕ)) = 7 * C.Y.card := by
    simp [Nat.mul_comm]
  have hY : 7 * C.Y.card ≤ ∑ y : C.Y, G.degree (y : V) :=
    hconst ▸ sum_le_sum (s := univ) (fun y _ => hd (y : C.Y))
  constructor
  · omega
  · intro he _
    obtain ⟨y, hy⟩ := hy
    let x := R.f ⟨y, hy⟩
    have hpm : p ≠ some x := by
      intro hex
      have hlt : (B.filter fun z => p ≠ some z).card < B.card :=
        card_lt_card (filter_ssubset.mpr ⟨x, hp x hex, fun h => h hex⟩)
      omega
    have hseven (z : C.Y) : G.degree (z : V) = 7 := by
      have hEq : (∑ _ : C.Y, (7 : ℕ)) = ∑ y : C.Y, G.degree (y : V) := by omega
      exact ((sum_eq_sum_iff_of_le (fun i _ => hd (i : C.Y))).mp hEq z (mem_univ _)).symm
    refine ⟨C.m x, ?_, R.budget_leaf_coeff _ (hseven _)⟩
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hpm⟩, rfl⟩))))))

end WAM.CutWitness.Reserved
