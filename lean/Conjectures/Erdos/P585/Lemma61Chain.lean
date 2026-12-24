import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers

open scoped BigOperators
open Finset

namespace Conjectures.Erdos.P585

/-!
# Section 6 Lemma 6.1 Chain Engine: Balanced Weights, Perfect Matchings, `Q_F`, and Mixing `(6.2)`

1. Balanced weights from `ConditionB` via `HoffmanRounding.hoffman_bipartite_weights`,
   degree bounds, bipartition balance, Hall existence of a perfect matching, and equivalence
   between perfect matchings of `J` and left-to-right partner bijections.
2. The matching chain `Q_F`, its time-reversal `Q_F^*`, lazy kernel `L_F = (I + Q_F) / 2`,
   stationary distribution `π_i ∝ 1 - s_i`, Poincare inequality from `ConditionP`, and
   uniform mixing `(6.2)` via `CyclesSwitches.lazy_mixing_of_poincare`.
-/

/-! ## Part A: Balanced Weights, Degree Bounds, and Perfect Matching Bijections -/

section BalancedWeightsPM

lemma sum_subtype_of_zero_outside {U : Type*} [Fintype U]
    (P : Set U) [DecidablePred (· ∈ P)] (g : U → ℝ)
    (hzero : ∀ u : U, u ∉ P → g u = 0) :
    ∑ u : U, g u = ∑ x : {u : U // u ∈ P}, g x.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ P)]
  have hz : ∑ u ∈ Finset.univ.filter (fun u : U => u ∉ P), g u = 0 :=
    Finset.sum_eq_zero fun u hu => hzero u (Finset.mem_filter.mp hu).2
  rw [hz, add_zero]
  refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
  · intro x _; exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩
  · intro _ _; rfl

/-- Convert `ConditionB` on a bipartite graph `J` to symmetric edge weights `w : U → U → ℝ`
supported on edges of `J`, in `[1 - γ, 1 + γ]` on edges, with constant weighted degree `D`. -/
theorem balanced_weights_of_conditionB
    {U : Type*} [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    (L R : Set U) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (D γ : ℝ) (hγ : 0 ≤ γ)
    (hB : ConditionB J L R D γ) :
    ∃ w : U → U → ℝ,
      (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ J.Adj u v → w u v = 0) ∧
      (∀ u v, J.Adj u v → 1 - γ ≤ w u v ∧ w u v ≤ 1 + γ) ∧
      (∀ u, ∑ v, w u v = D) := by
  let LU := {x : U // x ∈ L}
  let RU := {y : U // y ∈ R}
  let E : LU → RU → Prop := fun x y => J.Adj x.1 y.1
  have hcut : ∀ (S_L : Finset LU) (S_R : Finset RU),
      |(eLR E S_L S_R : ℝ) - (eRL E S_L S_R : ℝ) - D * ((S_L.card : ℝ) - (S_R.card : ℝ))| ≤
        γ * ((eLR E S_L S_R : ℝ) + (eRL E S_L S_R : ℝ)) := by
    intro S_L S_R
    let S : Finset U := S_L.image Subtype.val ∪ S_R.image Subtype.val
    have hdisj_img : Disjoint (S_L.image Subtype.val) (S_R.image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro u huL huR
      rcases Finset.mem_image.mp huL with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp huR with ⟨y, _, hy⟩
      exact hbip.not_mem_left_of_mem_right y.2 (hy ▸ x.2)
    have hfiltL : S.filter (· ∈ L) = S_L.image Subtype.val := by
      ext u
      simp only [Finset.mem_filter, S, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨(⟨x, hx, rfl⟩ | ⟨y, _, rfl⟩), huL⟩
        · exact ⟨x, hx, rfl⟩
        · exact absurd huL (hbip.not_mem_left_of_mem_right y.2)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Or.inl ⟨x, hx, rfl⟩, x.2⟩
    have hfiltR : S.filter (· ∈ R) = S_R.image Subtype.val := by
      ext u
      simp only [Finset.mem_filter, S, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨(⟨x, _, rfl⟩ | ⟨y, hy, rfl⟩), huR⟩
        · exact absurd x.2 (hbip.not_mem_left_of_mem_right huR)
        · exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Or.inr ⟨y, hy, rfl⟩, y.2⟩
    have himb : partImbalance L S = (S_L.card : ℝ) - (S_R.card : ℝ) := by
      unfold partImbalance partSign
      rw [Finset.sum_union hdisj_img]
      have h1 : ∑ x ∈ S_L.image Subtype.val, (if x ∈ L then (1 : ℝ) else -1) = (S_L.card : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        simp [Subtype.prop]
      have h2 : ∑ y ∈ S_R.image Subtype.val, (if y ∈ L then (1 : ℝ) else -1) = -(S_R.card : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        have hnotL : ∀ y : RU, y.1 ∉ L := fun y => hbip.not_mem_left_of_mem_right y.2
        simp [hnotL]
      linarith
    have heLR : cutLeftCount J L S = eLR E S_L S_R := by
      unfold cutLeftCount eLR
      rw [hfiltL, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), ← Finset.card_sigma]
      refine Finset.card_bij
        (fun p hp => (p.1, ⟨p.2, hbip.adj_mem_right_of_mem_left
          ((J.mem_neighborFinset p.1.1 p.2).mp (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).1)
          p.1.2⟩)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hx, hv⟩
        rcases Finset.mem_sdiff.mp hv with ⟨hv_adj, hv_notS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hySR => hv_notS (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨_, hySR, rfl⟩))⟩⟩,
          (J.mem_neighborFinset p.1.1 p.2).mp hv_adj⟩
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := congrArg Prod.fst heq
        have h2 : p₁.2 = p₂.2 := congrArg Subtype.val (congrArg Prod.snd heq)
        cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq_prod, hadj⟩
        rcases Finset.mem_product.mp hq_prod with ⟨hx, hy⟩
        rcases Finset.mem_sdiff.mp hy with ⟨_, hy_notSR⟩
        refine ⟨⟨q.1, q.2.1⟩, Finset.mem_sigma.mpr ⟨hx, Finset.mem_sdiff.mpr
          ⟨(J.mem_neighborFinset q.1.1 q.2.1).mpr hadj, ?_⟩⟩, ?_⟩
        · intro hmemS
          rcases Finset.mem_union.mp hmemS with hL | hR
          · rcases Finset.mem_image.mp hL with ⟨x', _, hx'⟩
            dsimp only at hx'
            have hq2L : q.2.1 ∈ L := by rw [← hx']; exact x'.2
            exact hbip.not_mem_left_of_mem_right q.2.2 hq2L
          · rcases Finset.mem_image.mp hR with ⟨y', hy', hy'eq⟩
            exact hy_notSR (Subtype.ext hy'eq ▸ hy')
        · ext <;> rfl
    have heRL : cutRightCount J R S = eRL E S_L S_R := by
      unfold cutRightCount eRL
      rw [hfiltR, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), ← Finset.card_sigma]
      refine Finset.card_bij
        (fun p hp => (⟨p.2, hbip.adj_mem_left_of_mem_right
          ((J.mem_neighborFinset p.1.1 p.2).mp (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).1)
          p.1.2⟩, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hy, hu⟩
        rcases Finset.mem_sdiff.mp hu with ⟨hu_adj, hu_notS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hxSL => hu_notS (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨_, hxSL, rfl⟩))⟩, hy⟩,
          ((J.mem_neighborFinset p.1.1 p.2).mp hu_adj).symm⟩
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := congrArg Prod.snd heq
        have h2 : p₁.2 = p₂.2 := congrArg Subtype.val (congrArg Prod.fst heq)
        cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq_prod, hadj⟩
        rcases Finset.mem_product.mp hq_prod with ⟨hx, hy⟩
        rcases Finset.mem_sdiff.mp hx with ⟨_, hx_notSL⟩
        refine ⟨⟨q.2, q.1.1⟩, Finset.mem_sigma.mpr ⟨hy, Finset.mem_sdiff.mpr
          ⟨(J.mem_neighborFinset q.2.1 q.1.1).mpr hadj.symm, ?_⟩⟩, ?_⟩
        · intro hmemS
          rcases Finset.mem_union.mp hmemS with hL | hR
          · rcases Finset.mem_image.mp hL with ⟨x', hx', hx'eq⟩
            exact hx_notSL (Subtype.ext hx'eq ▸ hx')
          · rcases Finset.mem_image.mp hR with ⟨y', _, hy'⟩
            dsimp only at hy'
            have hq1R : q.1.1 ∈ R := by rw [← hy']; exact y'.2
            exact hbip.not_mem_left_of_mem_right hq1R q.1.2
        · ext <;> rfl
    have hBS := hB S
    rw [heLR, heRL, himb] at hBS
    exact hBS
  obtain ⟨w0, hw0_zero, hw0_bnd, hw0_L, hw0_R⟩ :=
    (hoffman_bipartite_weights E D γ hγ).mpr hcut
  let w : U → U → ℝ := fun u v =>
    if hu : u ∈ L then
      if hv : v ∈ R then w0 ⟨u, hu⟩ ⟨v, hv⟩ else 0
    else if hv : v ∈ L then
      if huR : u ∈ R then w0 ⟨v, hv⟩ ⟨u, huR⟩ else 0
    else 0
  have hcover : ∀ u : U, u ∈ L ∨ u ∈ R := fun u => by
    have : u ∈ L ∪ R := hbip.cover.symm ▸ Set.mem_univ u
    exact this
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro u v
    unfold w
    by_cases huL : u ∈ L <;> by_cases hvL : v ∈ L
    · have huR : u ∉ R := fun h => hbip.not_mem_left_of_mem_right h huL
      have hvR : v ∉ R := fun h => hbip.not_mem_left_of_mem_right h hvL
      simp [huL, hvL, huR, hvR]
    · have hvR : v ∈ R := (hcover v).resolve_left hvL
      simp [huL, hvL, hvR]
    · have huR : u ∈ R := (hcover u).resolve_left huL
      simp [huL, hvL, huR]
    · simp [huL, hvL]
  · intro u v hnadj
    unfold w
    by_cases huL : u ∈ L
    · by_cases hvR : v ∈ R
      · simp only [huL, hvR, ↓reduceDIte]
        exact hw0_zero ⟨u, huL⟩ ⟨v, hvR⟩ hnadj
      · simp [huL, hvR]
    · by_cases hvL : v ∈ L
      · by_cases huR : u ∈ R
        · simp only [huL, hvL, huR, ↓reduceDIte]
          exact hw0_zero ⟨v, hvL⟩ ⟨u, huR⟩ (fun h => hnadj h.symm)
        · simp [huL, hvL, huR]
      · simp [huL, hvL]
  · intro u v hadj
    rcases hbip.edges_between hadj with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · unfold w; simp only [huL, hvR, ↓reduceDIte]; exact hw0_bnd ⟨u, huL⟩ ⟨v, hvR⟩ hadj
    · have huL : u ∉ L := hbip.not_mem_left_of_mem_right huR
      unfold w; simp only [huL, hvL, huR, ↓reduceDIte]
      exact hw0_bnd ⟨v, hvL⟩ ⟨u, huR⟩ hadj.symm
  · intro u
    by_cases huL : u ∈ L
    · rw [sum_subtype_of_zero_outside R (w u) (fun v hv => by simp [w, huL, hv])]
      have hterm : ∀ y : RU, w u y.1 = w0 ⟨u, huL⟩ y := fun y => by simp [w, huL, y.2]
      simp_rw [hterm]
      exact hw0_L ⟨u, huL⟩
    · have huR : u ∈ R := (hcover u).resolve_left huL
      rw [sum_subtype_of_zero_outside L (w u) (fun v hv => by simp [w, huL, hv])]
      have hterm : ∀ x : LU, w u x.1 = w0 x ⟨u, huR⟩ := fun x => by simp [w, huL, huR, x.2]
      simp_rw [hterm]
      exact hw0_R ⟨u, huR⟩

/-- Degree bounds and bipartition cardinality equality from balanced weights. -/
lemma degree_bounds_of_balanced_weights
    {U : Type*} [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    (L R : Set U) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (w : U → U → ℝ) (D γ : ℝ) (hD : 0 < D) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_zero : ∀ u v, ¬ J.Adj u v → w u v = 0)
    (hw_bnd : ∀ u v, J.Adj u v → 1 - γ ≤ w u v ∧ w u v ≤ 1 + γ)
    (hw_deg : ∀ u, ∑ v, w u v = D) :
    (∀ u : U, D / (1 + γ) ≤ (J.degree u : ℝ) ∧ (J.degree u : ℝ) ≤ D / (1 - γ)) ∧
    Fintype.card {x : U // x ∈ L} = Fintype.card {y : U // y ∈ R} := by
  have h1p : 0 < 1 + γ := by linarith
  have h1m : 0 < 1 - γ := by linarith
  constructor
  · intro u
    have hsum_nb : ∑ v ∈ J.neighborFinset u, w u v = D := by
      rw [← hw_deg u]
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      exact hw_zero u v (by simpa [SimpleGraph.mem_neighborFinset] using hv)
    have hlo : (1 - γ) * (J.degree u : ℝ) ≤ D := by
      calc
        (1 - γ) * (J.degree u : ℝ) = ∑ _v ∈ J.neighborFinset u, (1 - γ) := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
        _ ≤ ∑ v ∈ J.neighborFinset u, w u v :=
          Finset.sum_le_sum fun v hv => (hw_bnd u v ((J.mem_neighborFinset u v).mp hv)).1
        _ = D := hsum_nb
    have hhi : D ≤ (1 + γ) * (J.degree u : ℝ) := by
      calc
        D = ∑ v ∈ J.neighborFinset u, w u v := hsum_nb.symm
        _ ≤ ∑ _v ∈ J.neighborFinset u, (1 + γ) :=
          Finset.sum_le_sum fun v hv => (hw_bnd u v ((J.mem_neighborFinset u v).mp hv)).2
        _ = (1 + γ) * (J.degree u : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    exact ⟨(div_le_iff₀ h1p).mpr (by linarith), (le_div_iff₀ h1m).mpr (by linarith)⟩
  · have hrow : ∀ x : {x : U // x ∈ L}, ∑ y : {y : U // y ∈ R}, w x.1 y.1 = D := fun x => by
      rw [← sum_subtype_of_zero_outside R (w x.1)
        (fun v hv => hw_zero x.1 v fun hadj => hv (hbip.adj_mem_right_of_mem_left hadj x.2))]
      exact hw_deg x.1
    have hcol : ∀ y : {y : U // y ∈ R}, ∑ x : {x : U // x ∈ L}, w x.1 y.1 = D := fun y => by
      have hsym : ∀ x : {x : U // x ∈ L}, w x.1 y.1 = w y.1 x.1 := fun x => hw_symm x.1 y.1
      simp_rw [hsym]
      rw [← sum_subtype_of_zero_outside L (w y.1)
        (fun v hv => hw_zero y.1 v fun hadj => hv (hbip.adj_mem_left_of_mem_right hadj y.2))]
      exact hw_deg y.1
    have htotL : ∑ x : {x : U // x ∈ L}, ∑ y : {y : U // y ∈ R}, w x.1 y.1 =
        (Fintype.card {x : U // x ∈ L} : ℝ) * D := by
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htotR : ∑ x : {x : U // x ∈ L}, ∑ y : {y : U // y ∈ R}, w x.1 y.1 =
        (Fintype.card {y : U // y ∈ R} : ℝ) * D := by
      rw [Finset.sum_comm]
      simp_rw [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcast : (Fintype.card {x : U // x ∈ L} : ℝ) = (Fintype.card {y : U // y ∈ R} : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hD) (htotL.symm.trans htotR)
    exact_mod_cast hcast

/-- Construct a bipartite perfect matching `SimpleGraph U` from a bijection `φ : L_U ≃ R_U`. -/
def matchingOfBijection
    {U : Type*} {L R : Set U} (hdisj : Disjoint L R)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) : SimpleGraph U where
  Adj u v :=
    (∃ (hu : u ∈ L) (hv : v ∈ R), φ ⟨u, hu⟩ = ⟨v, hv⟩) ∨
    (∃ (hv : v ∈ L) (hu : u ∈ R), φ ⟨v, hv⟩ = ⟨u, hu⟩)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, hφ⟩ | ⟨hv, hu, hφ⟩
    · exact Or.inr ⟨hu, hv, hφ⟩
    · exact Or.inl ⟨hv, hu, hφ⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hu, hu', _⟩ | ⟨hu, hu', _⟩
    · exact Set.disjoint_left.mp hdisj hu hu'
    · exact Set.disjoint_left.mp hdisj hu hu'⟩

lemma matchingOfBijection_adj_lr
    {U : Type*} {L R : Set U} (hdisj : Disjoint L R)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (i : {x : U // x ∈ L}) (j : {y : U // y ∈ R}) :
    (matchingOfBijection hdisj φ).Adj i.1 j.1 ↔ φ i = j := by
  constructor
  · rintro (⟨_, _, hφ⟩ | ⟨hjL, _, _⟩)
    · exact hφ
    · exact absurd hjL (Set.disjoint_right.mp hdisj j.2)
  · intro hφ; exact Or.inl ⟨i.2, j.2, hφ⟩

lemma matchingOfBijection_le
    {U : Type*} {J : SimpleGraph U} {L R : Set U}
    (hbip : BipartiteParts J L R)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (hφ : ∀ i, J.Adj i.1 (φ i).1) :
    matchingOfBijection hbip.disjoint φ ≤ J := by
  intro u v huv
  rcases huv with ⟨hu, hv, h⟩ | ⟨hv, hu, h⟩
  · have := hφ ⟨u, hu⟩; rw [h] at this; exact this
  · have := hφ ⟨v, hv⟩; rw [h] at this; exact this.symm

lemma matchingOfBijection_isPerfectMatching
    {U : Type*} [Fintype U] [DecidableEq U]
    {L R : Set U} (hdisj : Disjoint L R) (hcover : L ∪ R = Set.univ)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    [DecidableRel (matchingOfBijection hdisj φ).Adj] :
    ∀ u : U, (matchingOfBijection hdisj φ).degree u = 1 := by
  intro u
  have hcov : u ∈ L ∨ u ∈ R := by
    have : u ∈ L ∪ R := hcover.symm ▸ Set.mem_univ u
    exact this
  rcases hcov with huL | huR
  · have hnb : (matchingOfBijection hdisj φ).neighborFinset u = {(φ ⟨u, huL⟩).1} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro (⟨_, _, hφ⟩ | ⟨_, huR, _⟩)
        · exact (congrArg Subtype.val hφ).symm
        · exact absurd huL (Set.disjoint_right.mp hdisj huR)
      · rintro rfl; exact Or.inl ⟨huL, (φ ⟨u, huL⟩).2, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  · have hnb : (matchingOfBijection hdisj φ).neighborFinset u = {(φ.symm ⟨u, huR⟩).1} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro (⟨huL, _, _⟩ | ⟨hvL, _, hφ⟩)
        · exact absurd huL (Set.disjoint_right.mp hdisj huR)
        · have : ⟨v, hvL⟩ = φ.symm ⟨u, huR⟩ := (Equiv.eq_symm_apply φ).mpr hφ
          exact congrArg Subtype.val this
      · rintro rfl; exact Or.inr ⟨(φ.symm ⟨u, huR⟩).2, huR, φ.apply_symm_apply ⟨u, huR⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Hall's theorem gives a perfect matching bijection `φ : L_U ≃ R_U` inside any bipartite graph
admitting strictly positive balanced weights. -/
theorem exists_perfectMatching_bijection_of_balanced_weights
    {U : Type*} [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    (L R : Set U) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (w : U → U → ℝ) (D γ : ℝ) (hD : 0 < D) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_zero : ∀ u v, ¬ J.Adj u v → w u v = 0)
    (hw_bnd : ∀ u v, J.Adj u v → 1 - γ ≤ w u v ∧ w u v ≤ 1 + γ)
    (hw_deg : ∀ u, ∑ v, w u v = D) :
    ∃ φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}, ∀ i, J.Adj i.1 (φ i).1 := by
  let LU := {x : U // x ∈ L}
  let RU := {y : U // y ∈ R}
  let N : LU → Finset RU := fun x => Finset.univ.filter (fun y : RU => J.Adj x.1 y.1)
  have hw_nn : ∀ u v, 0 ≤ w u v := fun u v => by
    by_cases h : J.Adj u v
    · linarith [(hw_bnd u v h).1]
    · rw [hw_zero u v h]
  have hrowL : ∀ x : LU, ∑ y : RU, w x.1 y.1 = D := fun x => by
    rw [← sum_subtype_of_zero_outside R (w x.1)
      (fun v hv => hw_zero x.1 v fun hadj => hv (hbip.adj_mem_right_of_mem_left hadj x.2))]
    exact hw_deg x.1
  have hcolR : ∀ y : RU, ∑ x : LU, w x.1 y.1 = D := fun y => by
    have hsym : ∀ x : LU, w x.1 y.1 = w y.1 x.1 := fun x => hw_symm x.1 y.1
    simp_rw [hsym]
    rw [← sum_subtype_of_zero_outside L (w y.1)
      (fun v hv => hw_zero y.1 v fun hadj => hv (hbip.adj_mem_left_of_mem_right hadj y.2))]
    exact hw_deg y.1
  have hhall : ∀ S : Finset LU, S.card ≤ (S.biUnion N).card := by
    intro S
    have h1 : (S.card : ℝ) * D = ∑ x ∈ S, ∑ y ∈ S.biUnion N, w x.1 y.1 := by
      have hterm : ∀ x ∈ S, ∑ y ∈ S.biUnion N, w x.1 y.1 = D := fun x hx => by
        rw [← hrowL x]
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hw_zero x.1 y.1 fun hadj =>
          hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ S, ∑ y ∈ S.biUnion N, w x.1 y.1 ≤ ((S.biUnion N).card : ℝ) * D := by
      rw [Finset.sum_comm]
      calc
        ∑ y ∈ S.biUnion N, ∑ x ∈ S, w x.1 y.1
            ≤ ∑ y ∈ S.biUnion N, ∑ x : LU, w x.1 y.1 :=
              Finset.sum_le_sum fun y _ => Finset.sum_le_univ_sum_of_nonneg fun x => hw_nn x.1 y.1
        _ = ((S.biUnion N).card : ℝ) * D := by
              simp_rw [hcolR, Finset.sum_const, nsmul_eq_mul]
    have hle : (S.card : ℝ) ≤ ((S.biUnion N).card : ℝ) :=
      le_of_mul_le_mul_right (h1 ▸ h2) hD
    exact_mod_cast hle
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hhall
  have hcard_eq : Fintype.card LU = Fintype.card RU :=
    (degree_bounds_of_balanced_weights J L R hbip w D γ hD hγ0 hγ1 hw_symm hw_zero hw_bnd hw_deg).2
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun i => (Finset.mem_filter.mp (hf_mem i)).2⟩

/-- Extract the unique neighbor bijection `φ : L_U ≃ R_U` from a perfect matching `F ≤ J`. -/
noncomputable def partnerOfMatching
    {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U}
    (hbip : BipartiteParts J L R)
    (F : SimpleGraph U) [DecidableRel F.Adj]
    (hFJ : F ≤ J) (hPM : ∀ u : U, F.degree u = 1) :
    {x : U // x ∈ L} ≃ {y : U // y ∈ R} := by
  have hex : ∀ u : U, ∃ v : U, F.Adj u v := fun u => by
    have hcard : (F.neighborFinset u).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hPM u]
    rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
    exact ⟨v, (F.mem_neighborFinset u v).mp (hv ▸ Finset.mem_singleton_self v)⟩
  have huniq : ∀ u v₁ v₂ : U, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2
    have hcard : (F.neighborFinset u).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hPM u]
    rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
    have hv1 : v₁ = v := Finset.mem_singleton.mp (hv ▸ (F.mem_neighborFinset u v₁).mpr h1)
    have hv2 : v₂ = v := Finset.mem_singleton.mp (hv ▸ (F.mem_neighborFinset u v₂).mpr h2)
    exact hv1.trans hv2.symm
  let toF : {x : U // x ∈ L} → {y : U // y ∈ R} := fun x =>
    ⟨Classical.choose (hex x.1),
      hbip.adj_mem_right_of_mem_left (hFJ (Classical.choose_spec (hex x.1))) x.2⟩
  let invF : {y : U // y ∈ R} → {x : U // x ∈ L} := fun y =>
    ⟨Classical.choose (hex y.1),
      hbip.adj_mem_left_of_mem_right (hFJ (Classical.choose_spec (hex y.1))) y.2⟩
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => Subtype.ext (huniq (toF x).1 (invF (toF x)).1 x.1
        (Classical.choose_spec (hex (toF x).1)) (Classical.choose_spec (hex x.1)).symm)
      right_inv := fun y => Subtype.ext (huniq (invF y).1 (toF (invF y)).1 y.1
        (Classical.choose_spec (hex (invF y).1)) (Classical.choose_spec (hex y.1)).symm) }

lemma partnerOfMatching_adj
    {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U}
    (hbip : BipartiteParts J L R)
    (F : SimpleGraph U) [DecidableRel F.Adj]
    (hFJ : F ≤ J) (hPM : ∀ u : U, F.degree u = 1)
    (i : {x : U // x ∈ L}) :
    F.Adj i.1 (partnerOfMatching hbip F hFJ hPM i).1 := by
  unfold partnerOfMatching
  exact Classical.choose_spec (by
    have hcard : (F.neighborFinset i.1).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hPM i.1]
    rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
    exact ⟨v, (F.mem_neighborFinset i.1 v).mp (hv ▸ Finset.mem_singleton_self v)⟩)

lemma partnerOfMatching_adj_iff
    {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U}
    (hbip : BipartiteParts J L R)
    (F : SimpleGraph U) [DecidableRel F.Adj]
    (hFJ : F ≤ J) (hPM : ∀ u : U, F.degree u = 1)
    (i : {x : U // x ∈ L}) (j : {y : U // y ∈ R}) :
    F.Adj i.1 j.1 ↔ partnerOfMatching hbip F hFJ hPM i = j := by
  constructor
  · intro hadj
    have hcard : (F.neighborFinset i.1).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hPM i.1]
    rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
    have h1 : (partnerOfMatching hbip F hFJ hPM i).1 = v :=
      Finset.mem_singleton.mp (hv ▸ (F.mem_neighborFinset i.1 _).mpr (partnerOfMatching_adj hbip F hFJ hPM i))
    have h2 : j.1 = v := Finset.mem_singleton.mp (hv ▸ (F.mem_neighborFinset i.1 j.1).mpr hadj)
    exact Subtype.ext (h1.trans h2.symm)
  · rintro rfl; exact partnerOfMatching_adj hbip F hFJ hPM i

lemma matchingOfBijection_partnerOfMatching
    {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U}
    (hbip : BipartiteParts J L R)
    (F : SimpleGraph U) [DecidableRel F.Adj]
    (hFJ : F ≤ J) (hPM : ∀ u : U, F.degree u = 1) :
    matchingOfBijection hbip.disjoint (partnerOfMatching hbip F hFJ hPM) = F := by
  ext u v
  constructor
  · rintro (⟨hu, hv, hφ⟩ | ⟨hv, hu, hφ⟩)
    · exact (partnerOfMatching_adj_iff hbip F hFJ hPM ⟨u, hu⟩ ⟨v, hv⟩).mpr hφ
    · exact ((partnerOfMatching_adj_iff hbip F hFJ hPM ⟨v, hv⟩ ⟨u, hu⟩).mpr hφ).symm
  · intro huv
    rcases hbip.edges_between (hFJ huv) with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · exact Or.inl ⟨huL, hvR, (partnerOfMatching_adj_iff hbip F hFJ hPM ⟨u, huL⟩ ⟨v, hvR⟩).mp huv⟩
    · exact Or.inr ⟨hvL, huR, (partnerOfMatching_adj_iff hbip F hFJ hPM ⟨v, hvL⟩ ⟨u, huR⟩).mp huv.symm⟩

lemma partnerOfMatching_matchingOfBijection
    {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U}
    (hbip : BipartiteParts J L R)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (hφ : ∀ i, J.Adj i.1 (φ i).1)
    [DecidableRel (matchingOfBijection hbip.disjoint φ).Adj] :
    partnerOfMatching hbip (matchingOfBijection hbip.disjoint φ)
      (matchingOfBijection_le hbip φ hφ)
      (matchingOfBijection_isPerfectMatching hbip.disjoint hbip.cover φ) = φ := by
  ext i
  have hadj := partnerOfMatching_adj hbip (matchingOfBijection hbip.disjoint φ)
    (matchingOfBijection_le hbip φ hφ)
    (matchingOfBijection_isPerfectMatching hbip.disjoint hbip.cover φ) i
  have hiff := (matchingOfBijection_adj_lr hbip.disjoint φ i _).mp hadj
  exact congrArg Subtype.val hiff.symm

end BalancedWeightsPM

/-! ## Part B: Matching Chain `Q_F`, Reversal `Q_F^*`, Poincare, and Mixing `(6.2)` -/

section MatchingChainMixing

/-- Diagonal weight `s_i = p(i, φ i)` for matched pair `i`. -/
def pmStay {U : Type*} {L R : Set U}
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (i : {x : U // x ∈ L}) : ℝ :=
  p i.1 (φ i).1

/-- Forward non-lazy transition kernel `Q_F(i, j) = p(i, φ j) / (1 - s_i)` for `i ≠ j`, else `0`. -/
noncomputable def pmChainQ {U : Type*} [DecidableEq U] {L R : Set U}
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (i j : {x : U // x ∈ L}) : ℝ :=
  if i = j then 0 else p i.1 (φ j).1 / (1 - pmStay p φ i)

/-- Reversed non-lazy transition kernel `Q_F^*(i, j) = p(j, φ i) / (1 - s_i)` for `i ≠ j`, else `0`. -/
noncomputable def pmChainQRev {U : Type*} [DecidableEq U] {L R : Set U}
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (i j : {x : U // x ∈ L}) : ℝ :=
  if i = j then 0 else p j.1 (φ i).1 / (1 - pmStay p φ i)

/-- Stationary distribution `π_i = (1 - s_i) / ∑_k (1 - s_k)` for `Q_F`, `Q_F^*`, and `L_F`. -/
noncomputable def pmStationary {U : Type*} [Fintype U] {L R : Set U} [DecidablePred (· ∈ L)]
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (i : {x : U // x ∈ L}) : ℝ :=
  (1 - pmStay p φ i) / ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k)

/-- Lazy matching chain kernel `L_F = (I + Q_F) / 2`. -/
noncomputable def pmLazy {U : Type*} [DecidableEq U] {L R : Set U}
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) :
    {x : U // x ∈ L} → {x : U // x ∈ L} → ℝ :=
  lazyKernel (pmChainQ p φ)

/-- Reversed lazy matching chain kernel `L_F^* = (I + Q_F^*) / 2`. -/
noncomputable def pmLazyRev {U : Type*} [DecidableEq U] {L R : Set U}
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) :
    {x : U // x ∈ L} → {x : U // x ∈ L} → ℝ :=
  lazyKernel (pmChainQRev p φ)

/-- Matching weight `W(φ) = ∏_i p(i, φ i) * (1 - p(i, φ i))`. -/
def pmWeight {U : Type*} [Fintype U] {L R : Set U} [DecidablePred (· ∈ L)]
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) : ℝ :=
  ∏ i : {x : U // x ∈ L}, p i.1 (φ i).1 * (1 - p i.1 (φ i).1)

lemma pmStay_bounds {U : Type*} {J : SimpleGraph U} {L R : Set U}
    (p : U → U → ℝ) (D : ℝ) (hD : 6 ≤ D)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (i : {x : U // x ∈ L}) :
    1 / (2 * D) ≤ pmStay p φ i ∧ pmStay p φ i ≤ 1 / 4 ∧ 3 / 4 ≤ 1 - pmStay p φ i := by
  unfold pmStay
  have hb := hp_bnd i.1 (φ i).1 (hφ i)
  have hle : 3 / (2 * D) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨hb.1, le_trans hb.2 hle, by linarith⟩

lemma pmChainQ_props
    {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D : ℝ) (hD : 6 ≤ D)
    (hp_symm : ∀ u v, p u v = p v u)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (hp_deg : ∀ u, ∑ v, p u v = 1)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (hne : Nonempty {x : U // x ∈ L}) :
    (∀ i j, 0 ≤ pmChainQ p φ i j) ∧
    (∀ i, ∑ j, pmChainQ p φ i j = 1) ∧
    (∀ i j, 0 ≤ pmChainQRev p φ i j) ∧
    (∀ i, ∑ j, pmChainQRev p φ i j = 1) ∧
    (∀ i, 0 < pmStationary p φ i) ∧
    (∑ i, pmStationary p φ i = 1) ∧
    (∀ i j, pmStationary p φ i * pmChainQ p φ i j = pmStationary p φ j * pmChainQRev p φ j i) ∧
    (∀ j, ∑ i, pmStationary p φ i * pmChainQ p φ i j = pmStationary p φ j) ∧
    (∀ j, ∑ i, pmStationary p φ i * pmChainQRev p φ i j = pmStationary p φ j) ∧
    (∀ i j, pmChainQ p φ i j ≤ 3 / D) ∧
    (∀ i j, pmChainQRev p φ i j ≤ 3 / D) ∧
    (∀ i, 1 / (2 * (Fintype.card {x : U // x ∈ L} : ℝ)) ≤ pmStationary p φ i ∧
      pmStationary p φ i ≤ 2 / (Fintype.card {x : U // x ∈ L} : ℝ)) := by
  have hp_nn : ∀ u v, 0 ≤ p u v := fun u v => by
    by_cases h : J.Adj u v
    · exact le_trans (div_nonneg (by norm_num) (by linarith)) (hp_bnd u v h).1
    · rw [hp_zero u v h]
  have hs : ∀ i, 3 / 4 ≤ 1 - pmStay p φ i ∧ 1 - pmStay p φ i ≤ 1 := fun i =>
    ⟨(pmStay_bounds p D hD hp_bnd φ hφ i).2.2, by unfold pmStay; linarith [hp_nn i.1 (φ i).1]⟩
  have hs_pos : ∀ i, 0 < 1 - pmStay p φ i := fun i => by linarith [(hs i).1]
  have hcard_pos : (0 : ℝ) < (Fintype.card {x : U // x ∈ L} : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hZ_bounds :
      (3 / 4 : ℝ) * (Fintype.card {x : U // x ∈ L} : ℝ) ≤
        ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k) ∧
      ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k) ≤
        (Fintype.card {x : U // x ∈ L} : ℝ) := by
    constructor
    · calc
        (3 / 4 : ℝ) * (Fintype.card {x : U // x ∈ L} : ℝ)
            = ∑ _k : {x : U // x ∈ L}, (3 / 4 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k) := Finset.sum_le_sum fun k _ => (hs k).1
    · calc
        ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k)
            ≤ ∑ _k : {x : U // x ∈ L}, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hs k).2
        _ = (Fintype.card {x : U // x ∈ L} : ℝ) := by simp
  have hZ_pos : 0 < ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k) := by linarith [hZ_bounds.1]
  have hrow_pL : ∀ i : {x : U // x ∈ L}, ∑ j : {x : U // x ∈ L}, p i.1 (φ j).1 = 1 := fun i => by
    rw [Fintype.sum_equiv φ (fun j => p i.1 (φ j).1) (fun y => p i.1 y.1) (fun _ => rfl),
      ← sum_subtype_of_zero_outside R (p i.1)
        (fun v hv => hp_zero i.1 v fun hadj => hv (hbip.adj_mem_right_of_mem_left hadj i.2))]
    exact hp_deg i.1
  have hcol_pR : ∀ i : {x : U // x ∈ L}, ∑ j : {x : U // x ∈ L}, p j.1 (φ i).1 = 1 := fun i => by
    have hsym : ∀ j : {x : U // x ∈ L}, p j.1 (φ i).1 = p (φ i).1 j.1 := fun j => hp_symm j.1 (φ i).1
    simp_rw [hsym]
    rw [← sum_subtype_of_zero_outside L (p (φ i).1)
      (fun v hv => hp_zero (φ i).1 v fun hadj => hv (hbip.adj_mem_left_of_mem_right hadj (φ i).2))]
    exact hp_deg (φ i).1
  have hQ_nn : ∀ i j, 0 ≤ pmChainQ p φ i j := fun i j => by
    unfold pmChainQ
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hp_nn i.1 (φ j).1) (le_of_lt (hs_pos i))
  have hQ_row : ∀ i, ∑ j, pmChainQ p φ i j = 1 := fun i => by
    have hite : ∀ j : {x : U // x ∈ L}, pmChainQ p φ i j =
        (p i.1 (φ j).1 - if i = j then pmStay p φ i else 0) / (1 - pmStay p φ i) := fun j => by
      unfold pmChainQ
      split_ifs with h
      · subst h; simp [pmStay]
      · simp
    have hsum : ∑ j, pmChainQ p φ i j =
        ((∑ j : {x : U // x ∈ L}, p i.1 (φ j).1) - pmStay p φ i) / (1 - pmStay p φ i) := by
      simp_rw [hite, ← Finset.sum_div, Finset.sum_sub_distrib]
      simp
    rw [hsum, hrow_pL i, div_self (ne_of_gt (hs_pos i))]
  have hQR_nn : ∀ i j, 0 ≤ pmChainQRev p φ i j := fun i j => by
    unfold pmChainQRev
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hp_nn j.1 (φ i).1) (le_of_lt (hs_pos i))
  have hQR_row : ∀ i, ∑ j, pmChainQRev p φ i j = 1 := fun i => by
    have hite : ∀ j : {x : U // x ∈ L}, pmChainQRev p φ i j =
        (p j.1 (φ i).1 - if i = j then pmStay p φ i else 0) / (1 - pmStay p φ i) := fun j => by
      unfold pmChainQRev
      split_ifs with h
      · subst h; simp [pmStay]
      · simp
    have hsum : ∑ j, pmChainQRev p φ i j =
        ((∑ j : {x : U // x ∈ L}, p j.1 (φ i).1) - pmStay p φ i) / (1 - pmStay p φ i) := by
      simp_rw [hite, ← Finset.sum_div, Finset.sum_sub_distrib]
      simp
    rw [hsum, hcol_pR i, div_self (ne_of_gt (hs_pos i))]
  have hpi_pos : ∀ i, 0 < pmStationary p φ i := fun i => div_pos (hs_pos i) hZ_pos
  have hpi_sum : ∑ i, pmStationary p φ i = 1 := by
    unfold pmStationary; rw [← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
  have hbal : ∀ i j,
      pmStationary p φ i * pmChainQ p φ i j = pmStationary p φ j * pmChainQRev p φ j i := fun i j => by
    unfold pmStationary pmChainQ pmChainQRev
    by_cases h : i = j
    · subst h; simp
    · have hne' : j ≠ i := Ne.symm h
      simp only [h, hne', ↓reduceIte]
      field_simp [ne_of_gt (hs_pos i), ne_of_gt (hs_pos j), ne_of_gt hZ_pos]
  have hstatQ : ∀ j, ∑ i, pmStationary p φ i * pmChainQ p φ i j = pmStationary p φ j := fun j => by
    simp_rw [hbal, ← Finset.mul_sum, hQR_row j, mul_one]
  have hstatQR : ∀ j, ∑ i, pmStationary p φ i * pmChainQRev p φ i j = pmStationary p φ j := fun j => by
    simp_rw [← hbal, ← Finset.mul_sum, hQ_row j, mul_one]
  have hpub : ∀ u v, p u v ≤ 3 / (2 * D) := fun u v => by
    by_cases hadj : J.Adj u v
    · exact (hp_bnd u v hadj).2
    · rw [hp_zero u v hadj]; positivity
  have hdiv3 : ∀ (x : ℝ) (i : {x : U // x ∈ L}), x ≤ 3 / (2 * D) → x / (1 - pmStay p φ i) ≤ 3 / D :=
    fun x i hx => calc
      x / (1 - pmStay p φ i) ≤ (3 / (2 * D)) / (3 / 4) :=
        div_le_div₀ (by positivity) hx (by norm_num) (hs i).1
      _ = 2 / D := by field_simp; ring
      _ ≤ 3 / D := div_le_div_of_nonneg_right (by norm_num) (by linarith)
  have hQ_le : ∀ i j, pmChainQ p φ i j ≤ 3 / D := fun i j => by
    unfold pmChainQ
    split_ifs
    · positivity
    · exact hdiv3 _ i (hpub _ _)
  have hQR_le : ∀ i j, pmChainQRev p φ i j ≤ 3 / D := fun i j => by
    unfold pmChainQRev
    split_ifs
    · positivity
    · exact hdiv3 _ i (hpub _ _)
  have hpi_bnd : ∀ i,
      1 / (2 * (Fintype.card {x : U // x ∈ L} : ℝ)) ≤ pmStationary p φ i ∧
      pmStationary p φ i ≤ 2 / (Fintype.card {x : U // x ∈ L} : ℝ) := fun i => by
    unfold pmStationary
    set N := (Fintype.card {x : U // x ∈ L} : ℝ)
    set Z := ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k)
    refine ⟨?_, ?_⟩
    · calc
        1 / (2 * N) ≤ (3 / 4) / N := by rw [div_le_div_iff₀ (by positivity) hcard_pos]; linarith
        _ ≤ (1 - pmStay p φ i) / Z :=
          div_le_div₀ (le_of_lt (hs_pos i)) (hs i).1 hZ_pos hZ_bounds.2
    · calc
        (1 - pmStay p φ i) / Z ≤ 1 / ((3 / 4) * N) :=
          div_le_div₀ (by norm_num) (hs i).2 (by positivity) hZ_bounds.1
        _ ≤ 2 / N := by rw [div_le_div_iff₀ (by positivity) hcard_pos]; linarith
  exact ⟨hQ_nn, hQ_row, hQR_nn, hQR_row, hpi_pos, hpi_sum, hbal, hstatQ, hstatQR,
    hQ_le, hQR_le, hpi_bnd⟩

lemma pmLazy_rev_balance
    {U : Type*} [Fintype U] [DecidableEq U]
    {L R : Set U} [DecidablePred (· ∈ L)]
    (p : U → U → ℝ) (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (hbal : ∀ i j, pmStationary p φ i * pmChainQ p φ i j = pmStationary p φ j * pmChainQRev p φ j i)
    (i j : {x : U // x ∈ L}) :
    pmStationary p φ i * pmLazy p φ i j = pmStationary p φ j * pmLazyRev p φ j i := by
  unfold pmLazy pmLazyRev lazyKernel
  by_cases h : i = j
  · subst h; linarith [hbal i i]
  · have hne : j ≠ i := Ne.symm h
    simp only [h, hne, ↓reduceIte]
    linarith [hbal i j]

/-- Poincare inequality for `pmChainQ` deduced from `ConditionP J C_P T`,
with gap `1 / (6 * C_P * T ^ 2)` independent of `D`, `N`, and `φ`. -/
theorem pmChain_poincare_of_conditionP
    {U : Type*} [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    (L R : Set U) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D C_P T : ℝ)
    (hD : 6 ≤ D) (hCP : 0 < C_P) (hT : 0 < T)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (hdeg_lo : ∀ u : U, (2 / 3 : ℝ) * D ≤ (J.degree u : ℝ))
    (hP : ConditionP J C_P T)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (hne : Nonempty {x : U // x ∈ L})
    (g : {x : U // x ∈ L} → ℝ)
    (hmean : ∑ i, pmStationary p φ i * g i = 0) :
    (1 / (6 * C_P * T ^ 2)) * ∑ i, pmStationary p φ i * g i ^ 2 ≤
      (1 / 4 : ℝ) * ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2 := by
  set Z := ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k)
  have hs_lo : ∀ i, 3 / 4 ≤ 1 - pmStay p φ i := fun i => (pmStay_bounds p D hD hp_bnd φ hφ i).2.2
  have hs_hi : ∀ i, 1 - pmStay p φ i ≤ 1 := fun i => by
    have : 0 ≤ pmStay p φ i := le_trans (div_nonneg (by norm_num) (by linarith)) (hp_bnd i.1 (φ i).1 (hφ i)).1
    linarith
  have hs_pos : ∀ i, 0 < 1 - pmStay p φ i := fun i => by linarith [hs_lo i]
  have hZ_pos : 0 < Z := Finset.sum_pos (fun k _ => hs_pos k) Finset.univ_nonempty
  have hpi_sum : ∑ i, pmStationary p φ i = 1 := by
    unfold pmStationary; rw [← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
  let f : U → ℝ := fun u =>
    if hu : u ∈ L then g ⟨u, hu⟩
    else if huR : u ∈ R then g (φ.symm ⟨u, huR⟩)
    else 0
  have hf_L : ∀ i : {x : U // x ∈ L}, f i.1 = g i := fun i => by simp [f, i.2]
  obtain ⟨a, ha⟩ := hP f
  have hvar_le : ∑ i, pmStationary p φ i * g i ^ 2 ≤ ∑ i, pmStationary p φ i * (g i - a) ^ 2 := by
    have hexp :
        ∑ i, pmStationary p φ i * (g i - a) ^ 2 =
          (∑ i, pmStationary p φ i * g i ^ 2) - 2 * a * (∑ i, pmStationary p φ i * g i) +
            a ^ 2 * ∑ i, pmStationary p φ i := by
      have hpt : ∀ i,
          pmStationary p φ i * (g i - a) ^ 2 =
            pmStationary p φ i * g i ^ 2 - 2 * a * (pmStationary p φ i * g i) +
              a ^ 2 * pmStationary p φ i := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hmean, hpi_sum]; nlinarith [sq_nonneg a]
  have hpi_le_invZ : ∑ i, pmStationary p φ i * (g i - a) ^ 2 ≤ (1 / Z) * ∑ i, (g i - a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold pmStationary
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hs_hi i) (le_of_lt hZ_pos)) (sq_nonneg _)
  have hdeg_norm : (4 / 3 : ℝ) * D * ∑ i, (g i - a) ^ 2 ≤ degNormSq J (fun x => f x - a) := by
    have hsplit : ∑ x : U, (f x - a) ^ 2 = 2 * ∑ i : {x : U // x ∈ L}, (g i - a) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
      have hLpart : ∑ x ∈ Finset.univ.filter (· ∈ L), (f x - a) ^ 2 =
          ∑ i : {x : U // x ∈ L}, (g i - a) ^ 2 := by
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro i _; exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro x hx; rw [hf_L ⟨x, (Finset.mem_filter.mp hx).2⟩]
      have hRpart : ∑ x ∈ Finset.univ.filter (fun x : U => x ∉ L), (f x - a) ^ 2 =
          ∑ i : {x : U // x ∈ L}, (g i - a) ^ 2 := by
        refine Finset.sum_bij
          (fun x hx => φ.symm ⟨x, (hbip.cover.symm ▸ Set.mem_univ x).resolve_left (Finset.mem_filter.mp hx).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; simpa using congrArg (fun z => (φ z).1) h
        · intro i _
          exact ⟨(φ i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hbip.not_mem_left_of_mem_right (φ i).2⟩, by simp⟩
        · intro x hx
          have hxR : x ∈ R := (hbip.cover.symm ▸ Set.mem_univ x).resolve_left (Finset.mem_filter.mp hx).2
          have hnotL : x ∉ L := (Finset.mem_filter.mp hx).2
          simp [f, hnotL, hxR]
      rw [hLpart, hRpart]; ring
    unfold degNormSq degInner
    calc
      (4 / 3 : ℝ) * D * ∑ i, (g i - a) ^ 2
          = ((2 / 3 : ℝ) * D) * ∑ x : U, (f x - a) ^ 2 := by rw [hsplit]; ring
      _ = ∑ x : U, ((2 / 3 : ℝ) * D) * (f x - a) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ x : U, (J.degree x : ℝ) * (f x - a) * (f x - a) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hrw : (J.degree x : ℝ) * (f x - a) * (f x - a) = (J.degree x : ℝ) * (f x - a) ^ 2 := by ring
            rw [hrw]
            exact mul_le_mul_of_nonneg_right (hdeg_lo x) (sq_nonneg _)
  have henergy :
      dirichletEnergy J f ≤ 2 * D * Z * ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2 := by
    have hdir_eq :
        dirichletEnergy J f =
          ∑ i : {x : U // x ∈ L}, ∑ j : {x : U // x ∈ L},
            if J.Adj i.1 (φ j).1 then (g i - g j) ^ 2 else 0 := by
      unfold dirichletEnergy localDirichlet
      have hsplitU :
          ∑ x : U, ∑ y ∈ J.neighborFinset x, (f x - f y) ^ 2 =
            (∑ x ∈ Finset.univ.filter (· ∈ L), ∑ y ∈ J.neighborFinset x, (f x - f y) ^ 2) +
            (∑ x ∈ Finset.univ.filter (fun x : U => x ∉ L), ∑ y ∈ J.neighborFinset x, (f x - f y) ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L) _).symm
      have hLside :
          ∑ x ∈ Finset.univ.filter (· ∈ L), ∑ y ∈ J.neighborFinset x, (f x - f y) ^ 2 =
            ∑ i : {x : U // x ∈ L}, ∑ j : {x : U // x ∈ L},
              if J.Adj i.1 (φ j).1 then (g i - g j) ^ 2 else 0 := by
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro i _; exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro x hx
          have hxL : x ∈ L := (Finset.mem_filter.mp hx).2
          rw [← Finset.sum_filter]
          refine Finset.sum_bij
            (fun y hy => φ.symm ⟨y, hbip.adj_mem_right_of_mem_left ((J.mem_neighborFinset x y).mp hy) hxL⟩)
            ?_ ?_ ?_ ?_
          · intro y hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (J.mem_neighborFinset x y).mp hy⟩
          · intro _ _ _ _ h; simpa using congrArg (fun z => (φ z).1) h
          · intro j hj
            exact ⟨(φ j).1, (J.mem_neighborFinset x (φ j).1).mpr (Finset.mem_filter.mp hj).2, by simp⟩
          · intro y hy
            have hyR : y ∈ R := hbip.adj_mem_right_of_mem_left ((J.mem_neighborFinset x y).mp hy) hxL
            have hyNotL : y ∉ L := hbip.not_mem_left_of_mem_right hyR
            simp [f, hxL, hyR, hyNotL]
      have hRside :
          ∑ x ∈ Finset.univ.filter (fun x : U => x ∉ L), ∑ y ∈ J.neighborFinset x, (f x - f y) ^ 2 =
            ∑ i : {x : U // x ∈ L}, ∑ j : {x : U // x ∈ L},
              if J.Adj i.1 (φ j).1 then (g i - g j) ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_bij
          (fun y hy => φ.symm ⟨y, (hbip.cover.symm ▸ Set.mem_univ y).resolve_left (Finset.mem_filter.mp hy).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; simpa using congrArg (fun z => (φ z).1) h
        · intro j _
          exact ⟨(φ j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hbip.not_mem_left_of_mem_right (φ j).2⟩, by simp⟩
        · intro y hy
          have hyR : y ∈ R := (hbip.cover.symm ▸ Set.mem_univ y).resolve_left (Finset.mem_filter.mp hy).2
          have hyNotL : y ∉ L := (Finset.mem_filter.mp hy).2
          rw [← Finset.sum_filter]
          refine Finset.sum_bij
            (fun x hx => ⟨x, hbip.adj_mem_left_of_mem_right ((J.mem_neighborFinset y x).mp hx) hyR⟩)
            ?_ ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ((J.mem_neighborFinset y x).mp hx).symm⟩
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro i hi
            have hadj : J.Adj i.1 y := by simpa using (Finset.mem_filter.mp hi).2
            exact ⟨i.1, (J.mem_neighborFinset y i.1).mpr hadj.symm, rfl⟩
          · intro x hx
            have hxL : x ∈ L := hbip.adj_mem_left_of_mem_right ((J.mem_neighborFinset y x).mp hx) hyR
            simp only [f, hyNotL, hyR, hxL, ↓reduceDIte]; ring
      rw [hsplitU, hLside, hRside]; ring
    rw [hdir_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hterm :
          2 * D * Z * (pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2) =
            2 * D * p i.1 (φ j).1 * (g i - g j) ^ 2 := by
        unfold pmStationary pmChainQ
        simp only [hij, ↓reduceIte]
        have hZeq : ∑ k : {x : U // x ∈ L}, (1 - pmStay p φ k) = Z := rfl
        rw [hZeq]
        field_simp [ne_of_gt (hs_pos i), ne_of_gt hZ_pos]
      rw [hterm]
      by_cases hadj : J.Adj i.1 (φ j).1
      · simp only [hadj, ↓reduceIte]
        have h1 : 1 ≤ 2 * D * p i.1 (φ j).1 := by
          have := (hp_bnd i.1 (φ j).1 hadj).1
          rw [div_le_iff₀ (by linarith)] at this; linarith
        nlinarith [sq_nonneg (g i - g j)]
      · simp only [hadj, ↓reduceIte]; rw [hp_zero i.1 (φ j).1 hadj]; simp
  have hchain :
      ∑ i, pmStationary p φ i * g i ^ 2 ≤
        (3 / 2 : ℝ) * C_P * T ^ 2 *
          ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2 := by
    have h1 : (4 / 3 : ℝ) * D * Z * ∑ i, pmStationary p φ i * g i ^ 2 ≤
        C_P * T ^ 2 * dirichletEnergy J f := by
      calc
        (4 / 3 : ℝ) * D * Z * ∑ i, pmStationary p φ i * g i ^ 2
            ≤ (4 / 3 : ℝ) * D * Z * ∑ i, pmStationary p φ i * (g i - a) ^ 2 :=
              mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ ≤ (4 / 3 : ℝ) * D * Z * ((1 / Z) * ∑ i, (g i - a) ^ 2) :=
              mul_le_mul_of_nonneg_left hpi_le_invZ (by positivity)
        _ = (4 / 3 : ℝ) * D * ∑ i, (g i - a) ^ 2 := by field_simp [ne_of_gt hZ_pos]
        _ ≤ degNormSq J (fun x => f x - a) := hdeg_norm
        _ ≤ C_P * T ^ 2 * dirichletEnergy J f := ha
    have h2 : C_P * T ^ 2 * dirichletEnergy J f ≤
        C_P * T ^ 2 * (2 * D * Z * ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    have hDZ_pos : 0 < (4 / 3 : ℝ) * D * Z := by positivity
    have h3 : (4 / 3 : ℝ) * D * Z * ∑ i, pmStationary p φ i * g i ^ 2 ≤
        (4 / 3 : ℝ) * D * Z * ((3 / 2 : ℝ) * C_P * T ^ 2 *
          ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2) := by
      have hrw :
          (4 / 3 : ℝ) * D * Z * ((3 / 2 : ℝ) * C_P * T ^ 2 *
            ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2) =
          C_P * T ^ 2 * (2 * D * Z *
            ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hDZ_pos
  calc
    (1 / (6 * C_P * T ^ 2)) * ∑ i, pmStationary p φ i * g i ^ 2
        ≤ (1 / (6 * C_P * T ^ 2)) * ((3 / 2 : ℝ) * C_P * T ^ 2 *
            ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2) :=
          mul_le_mul_of_nonneg_left hchain (by positivity)
    _ = (1 / 4 : ℝ) * ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2 := by
          field_simp [ne_of_gt hCP, ne_of_gt hT]; ring

/-- Uniform `(6.2)` mixing for both `pmLazy p φ` and `pmLazyRev p φ` at all times
`j ≥ 12 * C_P * T ^ 2 * (T + 2)`. -/
theorem pmLazy_mixing_62
    {U : Type*} [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    (L R : Set U) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D C_P T : ℝ)
    (hD : 6 ≤ D) (hCP : 0 < C_P) (hT : 2 ≤ T) (hgap_le : 1 ≤ 6 * C_P * T ^ 2)
    (hp_symm : ∀ u v, p u v = p v u)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (hp_deg : ∀ u, ∑ v, p u v = 1)
    (hdeg_lo : ∀ u : U, (2 / 3 : ℝ) * D ≤ (J.degree u : ℝ))
    (hP : ConditionP J C_P T)
    (hcard_exp : (Fintype.card {x : U // x ∈ L} : ℝ) ≤ Real.exp T)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (hne : Nonempty {x : U // x ∈ L})
    (j : ℕ) (hj : 12 * C_P * T ^ 2 * (T + 2) ≤ (j : ℝ))
    (x y : {x : U // x ∈ L}) :
    ((1 / 2 : ℝ) * pmStationary p φ y ≤ markovPow (pmLazy p φ) j x y ∧
      markovPow (pmLazy p φ) j x y ≤ (3 / 2 : ℝ) * pmStationary p φ y) ∧
    ((1 / 2 : ℝ) * pmStationary p φ y ≤ markovPow (pmLazyRev p φ) j x y ∧
      markovPow (pmLazyRev p φ) j x y ≤ (3 / 2 : ℝ) * pmStationary p φ y) := by
  have hT_pos : 0 < T := by linarith
  rcases pmChainQ_props hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ hφ hne with
    ⟨hQ_nn, hQ_row, hQR_nn, hQR_row, hpi_pos, hpi_sum, hbal, hstatQ, hstatQR, _, _, hpi_bnd⟩
  set c_gap : ℝ := 1 / (6 * C_P * T ^ 2)
  have hc_le : c_gap ≤ 2 := by
    have : c_gap ≤ 1 := (div_le_one (by positivity)).mpr hgap_le
    linarith
  have hpoincQ : ∀ g : {x : U // x ∈ L} → ℝ,
      ∑ i, pmStationary p φ i * g i = 0 →
        c_gap * ∑ i, pmStationary p φ i * g i ^ 2 ≤
          1 / 4 * ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2 :=
    fun g hg => pmChain_poincare_of_conditionP J L R hbip p D C_P T hD hCP hT_pos
      hp_zero hp_bnd hdeg_lo hP φ hφ hne g hg
  have hpoincQR : ∀ g : {x : U // x ∈ L} → ℝ,
      ∑ i, pmStationary p φ i * g i = 0 →
        c_gap * ∑ i, pmStationary p φ i * g i ^ 2 ≤
          1 / 4 * ∑ i, ∑ j, pmStationary p φ i * pmChainQRev p φ i j * (g i - g j) ^ 2 := by
    intro g hg
    have heq :
        ∑ i, ∑ j, pmStationary p φ i * pmChainQRev p φ i j * (g i - g j) ^ 2 =
          ∑ i, ∑ j, pmStationary p φ i * pmChainQ p φ i j * (g i - g j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hbal i j]; ring
    rw [heq]; exact hpoincQ g hg
  have hexp_cond : Real.exp (-(c_gap / 2) * (j : ℝ)) ≤
      1 / 2 * Real.sqrt (pmStationary p φ x * pmStationary p φ y) := by
    have hN_pos : (0 : ℝ) < (Fintype.card {x : U // x ∈ L} : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hpx : 1 / (2 * Real.exp T) ≤ pmStationary p φ x :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (hpi_bnd x).1
    have hpy : 1 / (2 * Real.exp T) ≤ pmStationary p φ y :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (hpi_bnd y).1
    have hsq_lb : 1 / (2 * Real.exp T) ≤ Real.sqrt (pmStationary p φ x * pmStationary p φ y) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.exp T))]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hpx hpy (by positivity) (le_of_lt (hpi_pos x)))
    have h4_le_e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    have htarget : Real.exp (-(T + 2)) ≤ 1 / (4 * Real.exp T) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      have hmul : (Real.exp T)⁻¹ * (Real.exp 2)⁻¹ ≤ (Real.exp T)⁻¹ * (4 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h4_le_e2) (by positivity)
      calc
        (Real.exp T)⁻¹ * (Real.exp 2)⁻¹ ≤ (Real.exp T)⁻¹ * (4 : ℝ)⁻¹ := hmul
        _ = 1 / (4 * Real.exp T) := by field_simp
    have hexp_le : Real.exp (-(c_gap / 2) * (j : ℝ)) ≤ Real.exp (-(T + 2)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : T + 2 ≤ (c_gap / 2) * (j : ℝ) := by
        have hrw : (c_gap / 2) * (j : ℝ) = (j : ℝ) / (12 * C_P * T ^ 2) := by
          unfold c_gap; field_simp; ring
        rw [hrw, le_div_iff₀ (by positivity)]; linarith
      linarith
    calc
      Real.exp (-(c_gap / 2) * (j : ℝ)) ≤ Real.exp (-(T + 2)) := hexp_le
      _ ≤ 1 / (4 * Real.exp T) := htarget
      _ = 1 / 2 * (1 / (2 * Real.exp T)) := by ring
      _ ≤ 1 / 2 * Real.sqrt (pmStationary p φ x * pmStationary p φ y) := by linarith
  exact ⟨lazy_mixing_of_poincare (pmChainQ p φ) (pmStationary p φ) c_gap hc_le
      hQ_nn hQ_row hpi_pos hpi_sum hstatQ hpoincQ j x y hexp_cond,
    lazy_mixing_of_poincare (pmChainQRev p φ) (pmStationary p φ) c_gap hc_le
      hQR_nn hQR_row hpi_pos hpi_sum hstatQR hpoincQR j x y hexp_cond⟩

end MatchingChainMixing

end Conjectures.Erdos.P585
