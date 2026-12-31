import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBoundGlobal
import Conjectures.EdgePublic.FerroThermalPressureLimits.MacroBound

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Rectangle-splitting 3-axis blk tree -/

/-- Macro-block rectangle `[lo, hi) ⊆ [0, m)^3` mapped to lattice vertices. -/
def rectBox (l m : ℕ) (lo hi : Fin 3 → ℕ) : Finset (ferroX l) :=
  boxSet l (fun i => eqPartLo (l + 3) m (lo i)) (fun i => eqPartLo (l + 3) m (hi i))

def rectBoxEdges (l m : ℕ) (lo hi : Fin 3 → ℕ) : Finset (ferroE l) :=
  boxEdges l (fun i => eqPartLo (l + 3) m (lo i)) (fun i => eqPartLo (l + 3) m (hi i))

/-- Helper: quadratic form of `blkWeightedCasimir` on a `BoxTree.node L R` splits cleanly. -/
private lemma casimirSub_quad_eq_edgeH {l : ℕ} {S B : Finset (ferroX l)} (hSB : S ⊆ B)
    (v : (B → Bool) → ℝ) :
    (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v (casimirSub hSB v) =
      (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S,
        dotProduct (fun θ : ferroX l → Bool => v (fun z => θ z.1))
          ((edgeH x y).mulVec (fun θ : ferroX l → Bool => v (fun z => θ z.1))) := by
  let w : (ferroX l → Bool) → ℝ := fun θ => v (fun z => θ z.1)
  have hquad : ∀ x y : S,
      (2 : ℝ) ^ (ferroV l - B.card) *
        ∑ η : B → Bool, v η * (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) =
      2 * dotProduct w ((edgeH x.1 y.1).mulVec w) := by
    intro x y; rw [edgeH_quad_eq]
    have hsum_v : ∑ η : B → Bool, v η * (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) =
        (1 / 2 : ℝ) * ∑ η : B → Bool, (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) ^ 2 := by
      let ψ : (B → Bool) ≃ (B → Bool) :=
        { toFun := fun η => η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩
          invFun := fun η => η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩
          left_inv := fun η => by ext z; simp
          right_inv := fun η => by ext z; simp }
      have hsq : ∑ η : B → Bool, v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩) ^ 2 = ∑ η : B → Bool, v η ^ 2 :=
        Fintype.sum_equiv ψ _ _ fun _ => rfl
      have hA : ∀ η : B → Bool, (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) ^ 2 =
          v η ^ 2 + v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩) ^ 2 -
          2 * (v η * v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) := fun _ => by ring
      have hB' : ∀ η : B → Bool, v η * (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) =
          v η ^ 2 - v η * v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩) := fun _ => by ring
      simp_rw [hA, hB', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]; ring
    have hlift : ∑ θ : ferroX l → Bool, (w θ - w (θ ∘ Equiv.swap x.1 y.1)) ^ 2 =
        (2 : ℝ) ^ (ferroV l - B.card) * ∑ η : B → Bool, (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) ^ 2 := by
      let hsp : (ferroX l → Bool) ≃ ((B → Bool) × ({z : ferroX l // z ∉ B} → Bool)) :=
        { toFun := fun θ => (fun z => θ z.1, fun z => θ z.1)
          invFun := fun p z => if hz : z ∈ B then p.1 ⟨z, hz⟩ else p.2 ⟨z, hz⟩
          left_inv := fun θ => by ext z; by_cases hz : z ∈ B <;> simp [hz]
          right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun ⟨z, hz⟩ => by simp [hz]) (funext fun ⟨z, hz⟩ => by simp [hz]) }
      rw [Fintype.sum_equiv hsp _ (fun q => (v q.1 - v (q.1 ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) ^ 2) fun θ => by
        have h1 : w θ = v (hsp θ).1 := rfl
        have h2 : w (θ ∘ Equiv.swap x.1 y.1) = v ((hsp θ).1 ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩) := by
          apply congr_arg v; funext ⟨z, hz⟩
          simp only [Function.comp, Equiv.swap_apply_def, hsp]
          by_cases h1' : z = x.1
          · subst h1'; simp
          · by_cases h2' : z = y.1
            · subst h2'
              have hyx : (⟨y.1, hz⟩ : B) ≠ ⟨x.1, hSB x.2⟩ := fun h => h1' (congr_arg (fun u : B => u.1) h)
              simp [h1', hyx]
            · have h1'' : (⟨z, hz⟩ : B) ≠ ⟨x.1, hSB x.2⟩ := fun h => h1' (congr_arg (fun u : B => u.1) h)
              have h2'' : (⟨z, hz⟩ : B) ≠ ⟨y.1, hSB y.2⟩ := fun h => h2' (congr_arg (fun u : B => u.1) h)
              simp [h1', h2', h1'', h2'']
        rw [h1, h2]]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hcard_c : Fintype.card ({z : ferroX l // z ∉ B} → Bool) = 2 ^ (ferroV l - B.card) := by
        rw [Fintype.card_fun, Fintype.card_bool]
        have : Fintype.card {z : ferroX l // z ∉ B} = (Finset.univ \ B).card := by
          rw [Fintype.card_subtype]; congr 1; ext z; simp
        rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ, card_ferroX]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_c]; push_cast; ring
    rw [hsum_v, hlift]; ring
  have hlhs : dotProduct v (casimirSub hSB v) =
      (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, ∑ η : B → Bool, v η * (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩)) := by
    unfold dotProduct casimirSub; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun η _ => by ring
  rw [hlhs, ← mul_assoc, mul_comm ((2 : ℝ) ^ (ferroV l - B.card)) (1 / 4 : ℝ), mul_assoc, Finset.mul_sum]
  calc (1 / 4 : ℝ) * ∑ x : S, (2 : ℝ) ^ (ferroV l - B.card) * ∑ y : S, ∑ η : B → Bool,
          v η * (v η - v (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩))
      = (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, 2 * dotProduct w ((edgeH x.1 y.1).mulVec w) := by
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => hquad x y
    _ = (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct w ((edgeH x y).mulVec w) := by
        have h1 : ∑ x : S, ∑ y : S, (2 : ℝ) * dotProduct w ((edgeH x.1 y.1).mulVec w) =
            2 * ∑ x ∈ S, ∑ y ∈ S, dotProduct w ((edgeH x y).mulVec w) := by
          simp only [← Finset.mul_sum]; congr 1
          rw [← Finset.sum_attach S]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort S (fun y => dotProduct w ((edgeH x.1 y).mulVec w))
        rw [h1]; ring

/-- `blkWeightedCasimir w T` depends only on `w S` for subtrees `S` whose leaves lie in `T.leaves`. -/
private lemma blkWeightedCasimir_congr {α : Type*} [DecidableEq α] {U : Finset α}
    {w₁ w₂ : BoxTree α → ℝ} (T : BoxTree α) (hTU : T.leaves ⊆ U)
    (heq : ∀ S : BoxTree α, S.leaves ⊆ T.leaves → w₁ S = w₂ S)
    (f : (U → Bool) → ℝ) :
    blkWeightedCasimir w₁ T hTU f = blkWeightedCasimir w₂ T hTU f := by
  induction T with
  | leaf _ => simp [blkWeightedCasimir]
  | node L R ihL ihR =>
    simp only [blkWeightedCasimir]
    rw [heq (.node L R) (Finset.Subset.refl _),
        ihL (Finset.subset_union_left.trans hTU) (fun S hS => heq S (hS.trans Finset.subset_union_left)),
        ihR (Finset.subset_union_right.trans hTU) (fun S hS => heq S (hS.trans Finset.subset_union_right))]

private lemma eqPartLo_strictMono_of_le {n m : ℕ} (hmn : m ≤ n) (hm : 0 < m) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    eqPartLo n m k₁ < eqPartLo n m k₂ := by
  unfold eqPartLo
  have h1 : n * k₁ + m ≤ n * k₂ := by nlinarith
  have h2 : n * k₁ / m + 1 = (n * k₁ + m) / m := (Nat.add_div_right (n * k₁) hm).symm
  have h3 : (n * k₁ + m) / m ≤ n * k₂ / m := Nat.div_le_div_right h1
  omega

private lemma rectBox_nonempty {l m : ℕ} (hm_pos : 0 < m) (hm_le_R : m ≤ l + 3)
    {lo hi : Fin 3 → ℕ} (hlohi : ∀ i, lo i < hi i ∧ hi i ≤ m) :
    (rectBox l m lo hi).Nonempty := by
  have : NeZero (l + 3) := ⟨by omega⟩
  refine ⟨fun i => ((eqPartLo (l + 3) m (lo i) : ℕ) : ZMod (l + 3)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩⟩
  have hlt1 : eqPartLo (l + 3) m (lo i) < eqPartLo (l + 3) m (hi i) :=
    eqPartLo_strictMono_of_le hm_le_R hm_pos (hlohi i).1
  have hle2 : eqPartLo (l + 3) m (hi i) ≤ l + 3 :=
    (eqPartLo_mono (l + 3) m (hlohi i).2).trans_eq (eqPartLo_last (l + 3) m hm_pos)
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hlt1 hle2)]
  exact ⟨le_rfl, hlt1⟩

private lemma rectBox_disjoint_axis {l m : ℕ} (ax : Fin 3) {lo1 hi1 lo2 hi2 : Fin 3 → ℕ}
    (hsep : hi1 ax ≤ lo2 ax) :
    Disjoint (rectBox l m lo1 hi1) (rectBox l m lo2 hi2) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  have h1 : eqPartLo (l + 3) m (lo1 ax) ≤ (x ax).val ∧ (x ax).val < eqPartLo (l + 3) m (hi1 ax) :=
    (Finset.mem_filter.mp hx1).2 ax
  have h2 : eqPartLo (l + 3) m (lo2 ax) ≤ (x ax).val ∧ (x ax).val < eqPartLo (l + 3) m (hi2 ax) :=
    (Finset.mem_filter.mp hx2).2 ax
  have hmono := eqPartLo_mono (l + 3) m hsep
  omega

private lemma rectBox_union_axis {l m : ℕ} (ax : Fin 3) {lo hi : Fin 3 → ℕ} {mid : ℕ}
    (hlo : lo ax ≤ mid) (hhi : mid ≤ hi ax) :
    rectBox l m lo (Function.update hi ax mid) ∪ rectBox l m (Function.update lo ax mid) hi = rectBox l m lo hi := by
  ext x; simp only [rectBox, boxSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h) i
    · by_cases hi' : i = ax
      · subst hi'; have := h i; simp only [Function.update_self] at this
        exact ⟨this.1, lt_of_lt_of_le this.2 (eqPartLo_mono (l + 3) m hhi)⟩
      · simpa [Function.update_of_ne hi'] using h i
    · by_cases hi' : i = ax
      · subst hi'; have := h i; simp only [Function.update_self] at this
        exact ⟨le_trans (eqPartLo_mono (l + 3) m hlo) this.1, this.2⟩
      · simpa [Function.update_of_ne hi'] using h i
  · intro h
    by_cases hlt : (x ax).val < eqPartLo (l + 3) m mid
    · left; intro i; by_cases hi' : i = ax
      · subst hi'; simpa using ⟨(h i).1, hlt⟩
      · simpa [Function.update_of_ne hi'] using h i
    · right; intro i; by_cases hi' : i = ax
      · subst hi'; simpa using ⟨Nat.le_of_not_lt hlt, (h i).2⟩
      · simpa [Function.update_of_ne hi'] using h i

private lemma rectBoxEdges_subset {l m : ℕ} {lo1 hi1 lo2 hi2 : Fin 3 → ℕ}
    (hlo : ∀ i, lo2 i ≤ lo1 i) (hhi : ∀ i, hi1 i ≤ hi2 i) :
    rectBoxEdges l m lo1 hi1 ⊆ rectBoxEdges l m lo2 hi2 := by
  intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨hx, ht⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, fun i => ?_⟩, ?_⟩
  · have h := (Finset.mem_filter.mp hx).2 i
    exact ⟨le_trans (eqPartLo_mono (l + 3) m (hlo i)) h.1, lt_of_lt_of_le h.2 (eqPartLo_mono (l + 3) m (hhi i))⟩
  · exact lt_of_lt_of_le ht (eqPartLo_mono (l + 3) m (hhi e.2))

private lemma rectBoxEdges_disjoint_axis {l m : ℕ} (ax : Fin 3) {lo1 hi1 lo2 hi2 : Fin 3 → ℕ}
    (hsep : hi1 ax ≤ lo2 ax) :
    Disjoint (rectBoxEdges l m lo1 hi1) (rectBoxEdges l m lo2 hi2) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  exact Finset.disjoint_left.mp (rectBox_disjoint_axis ax hsep) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1

private lemma blkWeightedCasimir_join_le {l m : ℕ} {lo hi : Fin 3 → ℕ}
    (hm_pos : 0 < m) (hhi_le : ∀ i, hi i ≤ m)
    {L R : BoxTree (ferroX l)} {wL wR : BoxTree (ferroX l) → ℝ}
    {wt cL cR L_lat : ℝ} (hwt_pos : 0 < wt) (hL_pos : 0 < L_lat)
    (hdisj : Disjoint L.leaves R.leaves)
    (hLV : L.Valid) (hRV : R.Valid)
    (hLne : L.leaves.Nonempty) (hRne : R.leaves.Nonempty)
    (hunion : L.leaves ∪ R.leaves = rectBox l m lo hi)
    (hwL_pos : ∀ S, 0 < wL S) (hwR_pos : ∀ S, 0 < wR S)
    (hside : ∀ i, ((eqPartLo (l + 3) m (hi i) - eqPartLo (l + 3) m (lo i) : ℕ) : ℝ) ≤ L_lat)
    (hquadL : ∀ f : (univX l → Bool) → ℝ,
      dotProduct f (blkWeightedCasimir wL L (Finset.subset_univ _) f) ≤
        cL * ∑ e ∈ rectBoxEdges l m lo hi,
          dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
            ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))))
    (hquadR : ∀ f : (univX l → Bool) → ℝ,
      dotProduct f (blkWeightedCasimir wR R (Finset.subset_univ _) f) ≤
        cR * ∑ e ∈ rectBoxEdges l m lo hi,
          dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
            ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))))
    -- Optional sharp form when sub-boxes are disjoint: pass combined `c_sub` directly
    (hsub_sum : ∀ f : (univX l → Bool) → ℝ,
      dotProduct f (blkWeightedCasimir wL L (Finset.subset_univ _) f) +
      dotProduct f (blkWeightedCasimir wR R (Finset.subset_univ _) f) ≤
        max cL cR * ∑ e ∈ rectBoxEdges l m lo hi,
          dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
            ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1)))) :
    let w : BoxTree (ferroX l) → ℝ := fun S => if S = .node L R then wt else if S.leaves ⊆ L.leaves then wL S else wR S
    (BoxTree.node L R).Valid ∧
    (BoxTree.node L R).leaves = rectBox l m lo hi ∧
    (∀ S, 0 < w S) ∧
    w (.node L R) = wt ∧
    (∀ f : (univX l → Bool) → ℝ,
      dotProduct f (blkWeightedCasimir w (.node L R) (Finset.subset_univ _) f) ≤
        (max cL cR + 24 * wt * L_lat ^ 2) * ∑ e ∈ rectBoxEdges l m lo hi,
          dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
            ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1)))) ∧
    BoxTree.geomProd w (.node L R) =
      BoxTree.geomProd wL L * BoxTree.geomProd wR R * (1 / (1 - Real.exp (-wt))) := by
  intro w
  have hw_pos : ∀ S, 0 < w S := fun S => by dsimp only [w]; split_ifs; exact hwt_pos; exact hwL_pos S; exact hwR_pos S
  have hL_not_eq : ∀ S : BoxTree (ferroX l), S.leaves ⊆ L.leaves → S ≠ .node L R := by
    intro S hS heq; subst heq; rcases hRne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj (hS (Finset.mem_union_right _ hx)) hx
  have hR_not_eq : ∀ S : BoxTree (ferroX l), S.leaves ⊆ R.leaves → S ≠ .node L R := by
    intro S hS heq; subst heq; rcases hLne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (hS (Finset.mem_union_left _ hx))
  have hR_not_L : ∀ S : BoxTree (ferroX l), S.leaves.Nonempty → S.leaves ⊆ R.leaves → ¬ S.leaves ⊆ L.leaves := by
    intro S ⟨x, hx⟩ hSR hSL; exact Finset.disjoint_left.mp hdisj (hSL hx) (hSR hx)
  have hTne : ∀ T : BoxTree (ferroX l), T.leaves.Nonempty := fun T => T.leaves_nonempty
  have hgeomL : ∀ T : BoxTree (ferroX l), T.leaves ⊆ L.leaves → BoxTree.geomProd w T = BoxTree.geomProd wL T := by
    intro T hT; induction T with
    | leaf _ => rfl
    | node A B ihA ihB =>
      simp only [BoxTree.geomProd]
      rw [ihA (Finset.subset_union_left.trans hT), ihB (Finset.subset_union_right.trans hT)]
      have hw_eq : w (.node A B) = wL (.node A B) := by simp [w, hL_not_eq _ hT, hT]
      rw [hw_eq]
  have hgeomR : ∀ T : BoxTree (ferroX l), T.leaves ⊆ R.leaves → BoxTree.geomProd w T = BoxTree.geomProd wR T := by
    intro T hT; induction T with
    | leaf _ => rfl
    | node A B ihA ihB =>
      simp only [BoxTree.geomProd]
      rw [ihA (Finset.subset_union_left.trans hT), ihB (Finset.subset_union_right.trans hT)]
      have hw_eq : w (.node A B) = wR (.node A B) := by simp [w, hR_not_eq _ hT, hR_not_L _ (hTne _) hT]
      rw [hw_eq]
  have _ := hquadL; have _ := hquadR
  refine ⟨⟨hLV, hRV, hdisj⟩, hunion, hw_pos, by simp [w], fun f => ?_, ?_⟩
  · have hcasL := blkWeightedCasimir_congr (w₁ := w) (w₂ := wL) L (Finset.subset_univ _)
      (fun S hS => by dsimp only [w]; rw [ite_eq_right (hL_not_eq S hS), ite_eq_left hS]) f
    have hcasR := blkWeightedCasimir_congr (w₁ := w) (w₂ := wR) R (Finset.subset_univ _)
      (fun S hS => by dsimp only [w]; rw [ite_eq_right (hR_not_eq S hS), ite_eq_right (hR_not_L S (hTne S) hS)]) f
    have hnode : blkWeightedCasimir w (.node L R) (Finset.subset_univ _) f =
        (wt * (4 / ((rectBox l m lo hi).card : ℝ))) • casimirSub (Finset.subset_univ (rectBox l m lo hi)) f +
        (blkWeightedCasimir wL L (Finset.subset_univ _) f + blkWeightedCasimir wR R (Finset.subset_univ _) f) := by
      simp only [blkWeightedCasimir, hcasL, hcasR]
      have hw_top : w (.node L R) = wt := by simp [w]
      rw [hw_top, add_assoc]
      refine congr_arg₂ (· + ·) ?_ rfl
      have hcard_eq : (L.leaves ∪ R.leaves).card = (rectBox l m lo hi).card := congr_arg Finset.card hunion
      rw [hcard_eq]
      refine congr_arg ((wt * (4 / ((rectBox l m lo hi).card : ℝ))) • ·) (funext fun η => ?_)
      have hsub_eq : ∀ (S₁ S₂ : Finset (ferroX l)) (hS : S₁ = S₂) (h1 : S₁ ⊆ univX l) (h2 : S₂ ⊆ univX l),
          casimirSub h1 f η = casimirSub h2 f η := fun S₁ S₂ hS _ _ => by subst hS; rfl
      exact hsub_eq (L.leaves ∪ R.leaves) (rectBox l m lo hi) hunion _ _
    rw [hnode, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hcard_univ : (univX l).card = ferroV l := by rw [univX, Finset.card_univ, card_ferroX]
    have hpow0 : (2 : ℝ) ^ (ferroV l - (univX l).card) = 1 := by rw [hcard_univ, Nat.sub_self, pow_zero]
    let θ : (ferroX l → Bool) → ℝ := fun η => f (fun z => η z.1)
    have hcas_eq : dotProduct f (casimirSub (Finset.subset_univ (rectBox l m lo hi)) f) =
        (1 / 2 : ℝ) * ∑ x ∈ rectBox l m lo hi, ∑ y ∈ rectBox l m lo hi, dotProduct θ ((edgeH x y).mulVec θ) := by
      have h := casimirSub_quad_eq_edgeH (l := l) (S := rectBox l m lo hi) (B := univX l) (Finset.subset_univ _) f
      rw [hpow0, one_mul] at h; exact h
    have hbc := box_casimir_le (l := l)
      (a := fun i => eqPartLo (l + 3) m (lo i))
      (b := fun i => eqPartLo (l + 3) m (hi i))
      (fun i => (eqPartLo_mono (l + 3) m (hhi_le i)).trans_eq (eqPartLo_last (l + 3) m hm_pos))
      (L := L_lat) hL_pos.le hside θ
    change (1 / 2 : ℝ) * ∑ x ∈ rectBox l m lo hi, ∑ y ∈ rectBox l m lo hi, dotProduct θ ((edgeH x y).mulVec θ) ≤
      6 * L_lat ^ 2 * ((rectBox l m lo hi).card : ℝ) *
        ∑ e ∈ rectBoxEdges l m lo hi, dotProduct θ ((edgeH e.1 (ferroTip e)).mulVec θ) at hbc
    have hBpos : (0 : ℝ) < ((rectBox l m lo hi).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hunion ▸ hLne.mono Finset.subset_union_left))
    have htop_le : wt * (4 / ((rectBox l m lo hi).card : ℝ)) *
        dotProduct f (casimirSub (Finset.subset_univ (rectBox l m lo hi)) f) ≤
        24 * wt * L_lat ^ 2 *
          ∑ e ∈ rectBoxEdges l m lo hi, dotProduct θ ((edgeH e.1 (ferroTip e)).mulVec θ) := by
      rw [hcas_eq]
      exact (mul_le_mul_of_nonneg_left hbc (mul_nonneg hwt_pos.le (div_nonneg (by norm_num) hBpos.le))).trans_eq
        (by field_simp [hBpos.ne']; ring)
    linarith [htop_le, hsub_sum f]
  · simp only [BoxTree.geomProd]
    rw [hgeomL L (Finset.Subset.refl _), hgeomR R (Finset.Subset.refl _), show w (.node L R) = wt by simp [w]]

/-- Recursive 3-axis binary splitting tree on `rectBox l m lo hi` with `∀ i, hi i - lo i ≤ 2 ^ d`! -/
private lemma build_rect_macro_tree {l m K : ℕ} (hm_pos : 0 < m) (hm_le_R : m ≤ l + 3) (hK : 1 ≤ K)
    {β δ : ℝ} (hβ_pos : 0 < β) (hδ0 : 0 < δ)
    (hhi_box : ∀ (idx : Fin 3 → Fin m) (i : Fin 3),
      ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β)
    (E_box : (B : Finset (ferroX l)) → Finset (B × B))
    (d : ℕ) :
    let w_lev : ℕ → ℝ := fun r => δ / (72 * ((K : ℝ) + 1) ^ 2 * (8 : ℝ) ^ r)
    ∀ (lo hi : Fin 3 → ℕ), (∀ i, lo i < hi i ∧ hi i ≤ m) → (∀ i, hi i - lo i ≤ 2 ^ d) →
      ∃ (T : BoxTree (ferroX l)) (w : BoxTree (ferroX l) → ℝ),
        T.Valid ∧
        T.leaves = rectBox l m lo hi ∧
        (∀ S, 0 < w S) ∧
        (∀ s : ℝ, BoxTree.leafFProd E_box s T =
          ∏ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin m => ∀ i, lo i ≤ (idx i).val ∧ (idx i).val < hi i),
            ∑ p ∈ Finset.range ((eqBox l m idx).card / 2 + 1),
              subTrace (graphHB (eqBox l m idx) (E_box (eqBox l m idx)))
                (graphHB_isHermitian _ _) (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) s) ∧
        (∀ f : (univX l → Bool) → ℝ,
          dotProduct f (blkWeightedCasimir w T (Finset.subset_univ _) f) ≤
            δ * β * (1 - (1 / 2 : ℝ) ^ d) *
              ∑ e ∈ rectBoxEdges l m lo hi,
                dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
                  ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1)))) ∧
        BoxTree.geomProd w T ≤
          ∏ r ∈ Finset.range d, (1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d - (r + 1))) := by
  intro w_lev
  have hw_lev_pos : ∀ r, 0 < w_lev r := fun r => by dsimp only [w_lev]; positivity
  have hside_rect : ∀ (lo hi : Fin 3 → ℕ) (S : ℕ), (∀ i, lo i < hi i ∧ hi i ≤ m) → (∀ i, hi i - lo i ≤ S) →
      ∀ i, ((eqPartLo (l + 3) m (hi i) - eqPartLo (l + 3) m (lo i) : ℕ) : ℝ) ≤ (S : ℝ) * (((K : ℝ) + 1) * Real.sqrt β) := by
    intro lo hi S hlohi hS i
    have htele : eqPartLo (l + 3) m (hi i) - eqPartLo (l + 3) m (lo i) =
        ∑ k ∈ Finset.Ico (lo i) (hi i), (eqPartHi (l + 3) m k - eqPartLo (l + 3) m k) := by
      have haux : ∀ n, lo i ≤ n → eqPartLo (l + 3) m n - eqPartLo (l + 3) m (lo i) =
          ∑ k ∈ Finset.Ico (lo i) n, (eqPartHi (l + 3) m k - eqPartLo (l + 3) m k) := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ← ih]
          change eqPartLo (l + 3) m (k + 1) - eqPartLo (l + 3) m (lo i) =
            eqPartLo (l + 3) m k - eqPartLo (l + 3) m (lo i) + (eqPartLo (l + 3) m (k + 1) - eqPartLo (l + 3) m k)
          have h1 := eqPartLo_mono (l + 3) m hk
          have h2 : eqPartLo (l + 3) m k ≤ eqPartLo (l + 3) m (k + 1) := eqPartLo_mono (l + 3) m (Nat.le_succ k)
          omega
      exact haux (hi i) (hlohi i).1.le
    rw [htele, Nat.cast_sum]
    calc ∑ k ∈ Finset.Ico (lo i) (hi i), ((eqPartHi (l + 3) m k - eqPartLo (l + 3) m k : ℕ) : ℝ)
        ≤ ∑ _k ∈ Finset.Ico (lo i) (hi i), (((K : ℝ) + 1) * Real.sqrt β) :=
          Finset.sum_le_sum fun k hk => hhi_box (fun _ => ⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (hlohi i).2⟩) i
      _ = ((hi i - lo i : ℕ) : ℝ) * (((K : ℝ) + 1) * Real.sqrt β) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (S : ℝ) * (((K : ℝ) + 1) * Real.sqrt β) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS i) (by positivity)
  have h1_le_geom : ∀ r, 1 ≤ 1 / (1 - Real.exp (-w_lev r)) := fun r => by
    have hlt1 : Real.exp (-w_lev r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw_lev_pos r))
    rw [one_le_div (by linarith)]; linarith [Real.exp_pos (-w_lev r)]
  -- Helper: split along a single axis `ax` at `mid = lo ax + 2^d` (no-op if `hi ax ≤ lo ax + 2^d`)
  have hsplit_ax : ∀ (ax : Fin 3) (d' : ℕ) (c_child : ℝ) (g_child : ℝ) (lo hi : Fin 3 → ℕ),
      0 ≤ c_child → 1 ≤ g_child →
      (∀ i, lo i < hi i ∧ hi i ≤ m) →
      (∀ i, hi i - lo i ≤ 2 ^ (d' + 1)) →
      (∀ (lo' hi' : Fin 3 → ℕ), (∀ i, lo' i < hi' i ∧ hi' i ≤ m) →
        (∀ i, lo i ≤ lo' i ∧ hi' i ≤ hi i) → hi' ax - lo' ax ≤ 2 ^ d' →
        ∃ (T : BoxTree (ferroX l)) (w : BoxTree (ferroX l) → ℝ),
          T.Valid ∧ T.leaves = rectBox l m lo' hi' ∧ (∀ S, 0 < w S) ∧
          (∀ s : ℝ, BoxTree.leafFProd E_box s T =
            ∏ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin m => ∀ i, lo' i ≤ (idx i).val ∧ (idx i).val < hi' i),
              ∑ p ∈ Finset.range ((eqBox l m idx).card / 2 + 1),
                subTrace (graphHB (eqBox l m idx) (E_box (eqBox l m idx)))
                  (graphHB_isHermitian _ _) (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) s) ∧
          (∀ f : (univX l → Bool) → ℝ,
            dotProduct f (blkWeightedCasimir w T (Finset.subset_univ _) f) ≤
              c_child * ∑ e ∈ rectBoxEdges l m lo' hi',
                dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
                  ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1)))) ∧
          BoxTree.geomProd w T ≤ g_child) →
      ∃ (T : BoxTree (ferroX l)) (w : BoxTree (ferroX l) → ℝ),
        T.Valid ∧ T.leaves = rectBox l m lo hi ∧ (∀ S, 0 < w S) ∧
        (∀ s : ℝ, BoxTree.leafFProd E_box s T =
          ∏ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin m => ∀ i, lo i ≤ (idx i).val ∧ (idx i).val < hi i),
            ∑ p ∈ Finset.range ((eqBox l m idx).card / 2 + 1),
              subTrace (graphHB (eqBox l m idx) (E_box (eqBox l m idx)))
                (graphHB_isHermitian _ _) (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) s) ∧
        (∀ f : (univX l → Bool) → ℝ,
          dotProduct f (blkWeightedCasimir w T (Finset.subset_univ _) f) ≤
            (c_child + (1 / 3 : ℝ) * δ * β * (1 / 2 : ℝ) ^ (d' + 1)) * ∑ e ∈ rectBoxEdges l m lo hi,
              dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
                ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1)))) ∧
        BoxTree.geomProd w T ≤ g_child ^ 2 * (1 / (1 - Real.exp (-w_lev (d' + 1)))) := by
    intro ax d' c_child g_child lo hi hc_nn hg1 hlohi hsz hbuild
    by_cases hsmall : hi ax - lo ax ≤ 2 ^ d'
    · obtain ⟨T, w, hV, hL, hw, hF, hQ, hG⟩ := hbuild lo hi hlohi (fun i => ⟨le_rfl, le_rfl⟩) hsmall
      refine ⟨T, w, hV, hL, hw, hF, fun f => (hQ f).trans ?_, hG.trans ?_⟩
      · have hsum_nn : 0 ≤ ∑ e ∈ rectBoxEdges l m lo hi,
            dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
              ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))) :=
          Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _
        have hstep_nn : 0 ≤ (1 / 3 : ℝ) * δ * β * (1 / 2 : ℝ) ^ (d' + 1) := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith only [hstep_nn]) hsum_nn
      · calc g_child = g_child * 1 * 1 := by ring
          _ ≤ g_child * g_child * (1 / (1 - Real.exp (-w_lev (d' + 1)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg1 (by linarith)) (h1_le_geom (d' + 1)) (by norm_num) (by nlinarith)
          _ = g_child ^ 2 * (1 / (1 - Real.exp (-w_lev (d' + 1)))) := by ring
    · set mid := lo ax + 2 ^ d'
      have hlo_mid : lo ax < mid := Nat.lt_add_of_pos_right (pow_pos (by norm_num) _)
      have hmid_hi : mid < hi ax := by omega
      let hiL := Function.update hi ax mid
      let loR := Function.update lo ax mid
      have hlohiL : ∀ i, lo i < hiL i ∧ hiL i ≤ m := fun i => by
        by_cases h : i = ax
        · subst h; simp [hiL]; exact ⟨hlo_mid, hmid_hi.le.trans (hlohi i).2⟩
        · simpa [hiL, Function.update_of_ne h] using hlohi i
      have hlohiR : ∀ i, loR i < hi i ∧ hi i ≤ m := fun i => by
        by_cases h : i = ax
        · subst h; simp [loR]; exact ⟨hmid_hi, (hlohi i).2⟩
        · simpa [loR, Function.update_of_ne h] using hlohi i
      have hsubL : ∀ i, lo i ≤ lo i ∧ hiL i ≤ hi i := fun i => ⟨le_rfl, by
        by_cases h : i = ax
        · subst h; simp [hiL]; exact hmid_hi.le
        · simp [hiL, Function.update_of_ne h]⟩
      have hsubR : ∀ i, lo i ≤ loR i ∧ hi i ≤ hi i := fun i => ⟨by
        by_cases h : i = ax
        · subst h; simp [loR]; exact hlo_mid.le
        · simp [loR, Function.update_of_ne h], le_rfl⟩
      obtain ⟨TL, wL, hVL, hLL, hwL, hFL, hQL, hGL⟩ := hbuild lo hiL hlohiL hsubL (by simp [hiL, mid])
      obtain ⟨TR, wR, hVR, hLR, hwR, hFR, hQR, hGR⟩ := hbuild loR hi hlohiR hsubR (by
        have := hsz ax; simp only [loR, Function.update_self, mid]; rw [pow_succ'] at this; omega)
      have hdisj : Disjoint TL.leaves TR.leaves := by
        rw [hLL, hLR]; exact rectBox_disjoint_axis ax (by simp [hiL, loR])
      have hunion : TL.leaves ∪ TR.leaves = rectBox l m lo hi := by
        rw [hLL, hLR]; exact rectBox_union_axis ax hlo_mid.le hmid_hi.le
      have hdisj_e : Disjoint (rectBoxEdges l m lo hiL) (rectBoxEdges l m loR hi) :=
        rectBoxEdges_disjoint_axis ax (by simp [hiL, loR])
      have hsub_eL : rectBoxEdges l m lo hiL ⊆ rectBoxEdges l m lo hi :=
        rectBoxEdges_subset (fun _ => le_rfl) (fun i => (hsubL i).2)
      have hsub_eR : rectBoxEdges l m loR hi ⊆ rectBoxEdges l m lo hi :=
        rectBoxEdges_subset (fun i => (hsubR i).1) (fun _ => le_rfl)
      set L_lat : ℝ := ((2 ^ (d' + 1) : ℕ) : ℝ) * (((K : ℝ) + 1) * Real.sqrt β)
      have hL_pos : 0 < L_lat := by positivity
      have hcoef_eq : 24 * w_lev (d' + 1) * L_lat ^ 2 = (1 / 3 : ℝ) * δ * β * (1 / 2 : ℝ) ^ (d' + 1) := by
        dsimp only [w_lev, L_lat]
        rw [mul_pow, mul_pow, Real.sq_sqrt hβ_pos.le, Nat.cast_pow, Nat.cast_ofNat]
        have hK_ne : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        have h8_ne : (8 : ℝ) ^ (d' + 1) ≠ 0 := by positivity
        field_simp [hK_ne, h8_ne]
        rw [one_div, inv_pow, show (8 : ℝ) ^ (d' + 1) = ((2 : ℝ) ^ (d' + 1)) ^ 3 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp [show (2 : ℝ) ^ (d' + 1) ≠ 0 by positivity]
        ring
      have hsub_sum : ∀ f : (univX l → Bool) → ℝ,
          dotProduct f (blkWeightedCasimir wL TL (Finset.subset_univ _) f) +
          dotProduct f (blkWeightedCasimir wR TR (Finset.subset_univ _) f) ≤
            max c_child c_child * ∑ e ∈ rectBoxEdges l m lo hi,
              dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
                ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))) := fun f => by
        rw [max_self]
        have h1 := add_le_add (hQL f) (hQR f)
        rw [← mul_add, ← Finset.sum_union hdisj_e] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub_eL hsub_eR) fun _ _ _ => edgeH_quad_nonneg _ _ _) hc_nn)
      have hj := blkWeightedCasimir_join_le hm_pos (fun i => (hlohi i).2) (hw_lev_pos (d' + 1)) hL_pos
        hdisj hVL hVR (hLL ▸ rectBox_nonempty hm_pos hm_le_R hlohiL) (hLR ▸ rectBox_nonempty hm_pos hm_le_R hlohiR)
        hunion hwL hwR (hside_rect lo hi (2 ^ (d' + 1)) hlohi hsz)
        (fun f => (hQL f).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_eL fun _ _ _ => edgeH_quad_nonneg _ _ _) hc_nn))
        (fun f => (hQR f).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_eR fun _ _ _ => edgeH_quad_nonneg _ _ _) hc_nn))
        hsub_sum
      refine ⟨.node TL TR, _, hj.1, hj.2.1, hj.2.2.1, fun s => ?_, fun f => ?_, ?_⟩
      · simp only [BoxTree.leafFProd, hFL s, hFR s]
        let SL := Finset.univ.filter fun idx : Fin 3 → Fin m => ∀ i, lo i ≤ (idx i).val ∧ (idx i).val < hiL i
        let SR := Finset.univ.filter fun idx : Fin 3 → Fin m => ∀ i, loR i ≤ (idx i).val ∧ (idx i).val < hi i
        have hdj : Disjoint SL SR := Finset.disjoint_left.mpr fun idx h1 h2 => by
          have ha := (Finset.mem_filter.mp h1).2 ax; have hb := (Finset.mem_filter.mp h2).2 ax
          simp only [hiL, loR, Function.update_self] at ha hb; omega
        have hu : SL ∪ SR = Finset.univ.filter fun idx : Fin 3 → Fin m => ∀ i, lo i ≤ (idx i).val ∧ (idx i).val < hi i := by
          ext idx; simp only [SL, SR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h | h) i
            · by_cases hi' : i = ax
              · subst hi'; have := h i; simp [hiL] at this; exact ⟨this.1, lt_trans this.2 hmid_hi⟩
              · simpa [hiL, Function.update_of_ne hi'] using h i
            · by_cases hi' : i = ax
              · subst hi'; have := h i; simp [loR] at this; exact ⟨le_trans hlo_mid.le this.1, this.2⟩
              · simpa [loR, Function.update_of_ne hi'] using h i
          · intro h
            by_cases hlt : (idx ax).val < mid
            · left; intro i; by_cases hi' : i = ax
              · subst hi'; simpa [hiL] using ⟨(h i).1, hlt⟩
              · simpa [hiL, Function.update_of_ne hi'] using h i
            · right; intro i; by_cases hi' : i = ax
              · subst hi'; simpa [loR] using ⟨Nat.le_of_not_lt hlt, (h i).2⟩
              · simpa [loR, Function.update_of_ne hi'] using h i
        rw [← Finset.prod_union hdj, hu]
      · have h := hj.2.2.2.2.1 f; rwa [max_self, hcoef_eq] at h
      · rw [hj.2.2.2.2.2]
        have hg_nn : 0 ≤ BoxTree.geomProd wL TL := (BoxTree.geomProd_pos wL hwL TL).le
        have hpr : BoxTree.geomProd wL TL * BoxTree.geomProd wR TR ≤ g_child ^ 2 := by
          rw [sq]; exact mul_le_mul hGL hGR (BoxTree.geomProd_pos wR hwR TR).le (by linarith)
        exact mul_le_mul_of_nonneg_right hpr (by linarith [h1_le_geom (d' + 1)])
  induction d with
  | zero =>
    intro lo hi hlohi hsz
    have hidx_eq : ∀ i, hi i = lo i + 1 := fun i => by have := hlohi i; have := hsz i; rw [pow_zero] at this; omega
    let idx0 : Fin 3 → Fin m := fun i => ⟨lo i, lt_of_lt_of_le (hlohi i).1 (hlohi i).2⟩
    have hbox_eq : eqBox l m idx0 = rectBox l m lo hi := by
      simp only [eqBox, rectBox, eqPartHi, idx0, eqPartLo, hidx_eq]
    have hsingle : Finset.univ.filter (fun idx : Fin 3 → Fin m => ∀ i, lo i ≤ (idx i).val ∧ (idx i).val < hi i) = {idx0} := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext i; apply Fin.ext; have := h i; have := hidx_eq i; dsimp [idx0]; omega
      · rintro rfl i; dsimp [idx0]; have := hidx_eq i; omega
    refine ⟨.leaf (eqBox l m idx0) (hbox_eq ▸ rectBox_nonempty hm_pos hm_le_R hlohi), fun _ => 1,
      trivial, hbox_eq, fun _ => by norm_num, fun s => ?_, fun f => ?_, ?_⟩
    · simp [BoxTree.leafFProd, hsingle]
    · simp [blkWeightedCasimir]
    · simp [BoxTree.geomProd]
  | succ d' ih =>
    intro lo hi hlohi hsz
    set g0 : ℝ := ∏ r ∈ Finset.range d', (1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d' - (r + 1)))
    have hg0_ge1 : 1 ≤ g0 := by
      have haux : ∀ n : ℕ, 1 ≤ ∏ r ∈ Finset.range n, (1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d' - (r + 1))) := fun n => by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.prod_range_succ]
          exact one_le_mul_of_one_le_of_one_le ihn (one_le_pow₀ (h1_le_geom (n + 1)))
      exact haux d'
    set c0 : ℝ := δ * β * (1 - (1 / 2 : ℝ) ^ d')
    have hc0_nn : 0 ≤ c0 := mul_nonneg (mul_nonneg hδ0.le hβ_pos.le)
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    set step : ℝ := (1 / 3 : ℝ) * δ * β * (1 / 2 : ℝ) ^ (d' + 1)
    have hstep_nn : 0 ≤ step := by positivity
    set gf : ℝ := 1 / (1 - Real.exp (-w_lev (d' + 1)))
    have hgf_ge1 : 1 ≤ gf := h1_le_geom (d' + 1)
    have hres :=
      hsplit_ax 0 d' (c0 + step + step) (g0 ^ 4 * gf ^ 3) lo hi
        (by linarith) (by nlinarith [pow_le_pow_left₀ (by norm_num) hg0_ge1 4, pow_le_pow_left₀ (by norm_num) hgf_ge1 3])
        hlohi hsz
        (fun lo0 hi0 hl0 hsub0 h0_le => by
          obtain ⟨T0, w0, hV0, hL0, hw0, hF0, hQ0, hG0⟩ :=
            hsplit_ax 1 d' (c0 + step) (g0 ^ 2 * gf) lo0 hi0
              (by linarith) (by nlinarith [sq_nonneg g0, hg0_ge1, hgf_ge1])
              hl0 (fun i => by
                by_cases h : i = 0
                · subst h; rw [pow_succ']; omega
                · have := (hsub0 i).1; have := (hsub0 i).2; have := hsz i; omega)
              (fun lo1 hi1 hl1 hsub1 h1_le => by
                obtain ⟨T1, w1, hV1, hL1, hw1, hF1, hQ1, hG1⟩ :=
                  hsplit_ax 2 d' c0 g0 lo1 hi1 hc0_nn hg0_ge1 hl1
                    (fun i => by
                      by_cases h : i = 1
                      · subst h; rw [pow_succ']; omega
                      · by_cases h' : i = 0
                        · subst h'; have := (hsub1 0).1; have := (hsub1 0).2; rw [pow_succ']; omega
                        · have := (hsub1 i).1; have := (hsub1 i).2; have := (hsub0 i).1; have := (hsub0 i).2; have := hsz i; omega)
                    (fun lo2 hi2 hl2 hsub2 h2_le =>
                      ih lo2 hi2 hl2 (fun i => by
                        fin_cases i
                        · change hi2 0 - lo2 0 ≤ 2 ^ d'
                          have a2 := hsub2 0; have a1 := hsub1 0; have ha0 : hi0 0 - lo0 0 ≤ 2 ^ d' := h0_le; omega
                        · change hi2 1 - lo2 1 ≤ 2 ^ d'
                          have a2 := hsub2 1; have ha1 : hi1 1 - lo1 1 ≤ 2 ^ d' := h1_le; omega
                        · exact h2_le))
                exact ⟨T1, w1, hV1, hL1, hw1, hF1, hQ1, hG1⟩)
          refine ⟨T0, w0, hV0, hL0, hw0, hF0, hQ0, hG0.trans_eq ?_⟩
          dsimp only [gf]; ring)
    obtain ⟨T, w, hV, hL, hw, hF, hQ, hG⟩ := hres
    refine ⟨T, w, hV, hL, hw, hF, fun f => (hQ f).trans_eq ?_, hG.trans_eq ?_⟩
    · congr 1; dsimp only [c0, step]; rw [pow_succ]; ring
    · dsimp only [g0, gf]
      rw [show ((∏ r ∈ Finset.range d', (1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d' - (r + 1)))) ^ 4 *
          (1 / (1 - Real.exp (-w_lev (d' + 1)))) ^ 3) ^ 2 * (1 / (1 - Real.exp (-w_lev (d' + 1)))) =
          (∏ r ∈ Finset.range d', (1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d' - (r + 1)))) ^ 8 *
          (1 / (1 - Real.exp (-w_lev (d' + 1)))) ^ 7 by ring,
          Finset.prod_range_succ, ← Finset.prod_pow]
      congr 1
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hr' : r < d' := Finset.mem_range.mp hr
        rw [← pow_mul]; congr 1
        rw [show d' + 1 - (r + 1) = (d' - (r + 1)) + 1 by omega, pow_succ]; ring
      · simp

/-- Quadratic form of `blkLocalH` on `univX l` is bounded by the sum of `edgeH` over edges inside `T.leaves`. -/
private lemma blkLocalH_quad_le_univEdges {l : ℕ}
    (E_box : (B : Finset (ferroX l)) → Finset (B × B))
    (hE_eq : ∀ B, E_box B =
      (Finset.univ.filter fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B).attach.image
        fun ⟨e, he⟩ => (⟨e.1, (Finset.mem_filter.mp he).2.1⟩, ⟨ferroTip e, (Finset.mem_filter.mp he).2.2⟩))
    (T : BoxTree (ferroX l)) (hTV : T.Valid) (hTU : T.leaves ⊆ univX l)
    (f : (univX l → Bool) → ℝ) :
    dotProduct f (blkLocalH E_box T hTU f) ≤
      ∑ e ∈ Finset.univ.filter (fun e : ferroE l => e.1 ∈ T.leaves ∧ ferroTip e ∈ T.leaves),
        dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1))
          ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))) := by
  induction T with
  | leaf B hB =>
    have hTU' : B ⊆ univX l := hTU
    change dotProduct f (liftMatOp hTU' (graphHB B (E_box B)) f) ≤ _
    rw [liftMatOp_graphHB_quad hTU' (E_box B) f, hE_eq B]
    rw [Finset.sum_image (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h =>
      Subtype.ext (ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h))))]
    have hsum_eq_att : ∑ e ∈ Finset.univ.filter (fun e : ferroE l => e.1 ∈ (BoxTree.leaf B hB).leaves ∧ ferroTip e ∈ (BoxTree.leaf B hB).leaves),
          dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1)) ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))) =
        ∑ x ∈ (Finset.univ.filter fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B).attach,
          dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1)) ((edgeH x.1.1 (ferroTip x.1)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))) := by
      have hset : (Finset.univ.filter fun e : ferroE l => e.1 ∈ (BoxTree.leaf B hB).leaves ∧ ferroTip e ∈ (BoxTree.leaf B hB).leaves) =
          Finset.univ.filter (fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B) := by
        ext e; rw [Finset.mem_filter, Finset.mem_filter]; simp [BoxTree.leaves]
      rw [hset]
      exact (Finset.sum_attach (Finset.univ.filter fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B)
        (fun e => dotProduct (fun θ : ferroX l → Bool => f (fun z => θ z.1)) ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => f (fun z => θ z.1))))).symm
    rw [hsum_eq_att]
    refine Finset.sum_le_sum fun ⟨e, _⟩ _ => le_of_eq ?_
    rw [edgeHB_quad_eq, edgeH_quad_eq]; congr 1
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x) (Equiv.refl Bool)) _ _ fun η => by
      congr 1; congr 1; congr 1; funext z
      dsimp only [Function.comp]
      change η (Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩ z) =
        η ⟨Equiv.swap e.1 (ferroTip e) z.1, Finset.mem_univ _⟩
      apply congr_arg η
      by_cases h1 : z.1 = e.1
      · have hz : z = ⟨e.1, Finset.mem_univ _⟩ := Subtype.ext h1
        rw [hz, Equiv.swap_apply_left]; exact Subtype.ext (Equiv.swap_apply_left _ _).symm
      · by_cases h2 : z.1 = ferroTip e
        · have hz : z = ⟨ferroTip e, Finset.mem_univ _⟩ := Subtype.ext h2
          rw [hz, Equiv.swap_apply_right]; exact Subtype.ext (Equiv.swap_apply_right _ _).symm
        · have hne1 : z ≠ ⟨e.1, Finset.mem_univ _⟩ := fun h => h1 (congr_arg Subtype.val h)
          have hne2 : z ≠ ⟨ferroTip e, Finset.mem_univ _⟩ := fun h => h2 (congr_arg Subtype.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact Subtype.ext (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
  | node L R ihL ihR =>
    rcases hTV with ⟨hLV, hRV, hdisj⟩
    simp only [blkLocalH, dotProduct_add, BoxTree.leaves]
    have hdj : Disjoint (Finset.univ.filter fun e : ferroE l => e.1 ∈ L.leaves ∧ ferroTip e ∈ L.leaves)
        (Finset.univ.filter fun e : ferroE l => e.1 ∈ R.leaves ∧ ferroTip e ∈ R.leaves) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub : (Finset.univ.filter fun e : ferroE l => e.1 ∈ L.leaves ∧ ferroTip e ∈ L.leaves) ∪
        (Finset.univ.filter fun e : ferroE l => e.1 ∈ R.leaves ∧ ferroTip e ∈ R.leaves) ⊆
        Finset.univ.filter fun e : ferroE l => e.1 ∈ L.leaves ∪ R.leaves ∧ ferroTip e ∈ L.leaves ∪ R.leaves := by
      intro e he; rcases Finset.mem_union.mp he with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_filter.mp h).2.1,
          Finset.mem_union_left _ (Finset.mem_filter.mp h).2.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_filter.mp h).2.1,
          Finset.mem_union_right _ (Finset.mem_filter.mp h).2.2⟩
    calc _ ≤ (∑ e ∈ Finset.univ.filter (fun e : ferroE l => e.1 ∈ L.leaves ∧ ferroTip e ∈ L.leaves), _) +
             (∑ e ∈ Finset.univ.filter (fun e : ferroE l => e.1 ∈ R.leaves ∧ ferroTip e ∈ R.leaves), _) := add_le_add (ihL hLV (Finset.subset_union_left.trans hTU)) (ihR hRV (Finset.subset_union_right.trans hTU))
      _ = ∑ e ∈ (Finset.univ.filter fun e : ferroE l => e.1 ∈ L.leaves ∧ ferroTip e ∈ L.leaves) ∪
            (Finset.univ.filter fun e : ferroE l => e.1 ∈ R.leaves ∧ ferroTip e ∈ R.leaves), _ := (Finset.sum_union hdj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => edgeH_quad_nonneg _ _ _

/-- Sum of `subTrace` over distinct `hwSub B p` (`p < K`) is at most `subTrace` over `hwAllSub B`. -/
private lemma sum_subTrace_hwSub_le_hwAllSub {α : Type*} [DecidableEq α]
    (B : Finset α) (E : Finset (B × B)) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ p ∈ Finset.range K,
      subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E p) t ≤
    subTrace (graphHB B E) (graphHB_isHermitian B E) (hwAllSub B) (fun _ => graphHB_preserves_hwAllSub B E) t := by
  let H := graphHB B E
  have hH := graphHB_isHermitian B E
  let bp : ∀ p : Fin K, OrthonormalBasis (Fin (Module.finrank ℝ (hwSub B p.val))) ℝ (hwSub B p.val) :=
    fun p => (restrictMat_isSymmetric hH (hwSub B p.val) (fun _ => graphHB_preserves_hwSub B E p.val)).eigenvectorBasis rfl
  let evp : ∀ p : Fin K, Fin (Module.finrank ℝ (hwSub B p.val)) → ℝ :=
    fun p => (restrictMat_isSymmetric hH (hwSub B p.val) (fun _ => graphHB_preserves_hwSub B E p.val)).eigenvalues rfl
  let ι := Σ p : Fin K, Fin (Module.finrank ℝ (hwSub B p.val))
  let e_fin : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let u : Fin (Fintype.card ι) → hwAllSub B := fun j =>
    let q := e_fin j; ⟨(bp q.1 q.2).1, (bp q.1 q.2).2.2⟩
  have horth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    change inner ℝ (bp (e_fin j₁).1 (e_fin j₁).2).1 (bp (e_fin j₂).1 (e_fin j₂).2).1 = _
    by_cases hp : (e_fin j₁).1 = (e_fin j₂).1
    · rcases eq_or_ne j₁ j₂ with rfl | hne
      · rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
        have hn : ‖((bp (e_fin j₁).1) (e_fin j₁).2).1‖ = 1 := (bp (e_fin j₁).1).orthonormal.1 (e_fin j₁).2
        rw [hn, one_pow]
      · rw [ite_eq_right hne]
        cases h1 : e_fin j₁ with | mk p₁ k₁ =>
        cases h2 : e_fin j₂ with | mk p₂ k₂ =>
        simp only [h1, h2] at hp; subst hp
        have hk : k₁ ≠ k₂ := fun h => hne (e_fin.injective (by rw [h1, h2, h]))
        exact (bp p₁).orthonormal.2 hk
    · have hne : j₁ ≠ j₂ := fun h => hp (by rw [h])
      rw [ite_eq_right hne]
      have h1 := (bp (e_fin j₁).1 (e_fin j₁).2).2.1
      have h2 := (bp (e_fin j₂).1 (e_fin j₂).2).2.1
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      refine Finset.sum_eq_zero fun η _ => ?_
      by_cases hc : downCount B η = (e_fin j₁).1.val
      · have hne_c : downCount B η ≠ (e_fin j₂).1.val := fun h => hp (Fin.ext (hc.symm.trans h))
        rw [h2 η hne_c, zero_mul]
      · rw [h1 η hc, mul_zero]
  have hpeierls := sum_exp_quad_le_subTrace hH (hwAllSub B) (fun _ => graphHB_preserves_hwAllSub B E) u horth ht
  have hquad : ∀ j : Fin (Fintype.card ι),
      dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp) = evp (e_fin j).1 (e_fin j).2 := fun j => by
    let p := (e_fin j).1; let k := (e_fin j).2
    let vj := bp p k
    have hev := (restrictMat_isSymmetric hH (hwSub B p.val) (fun _ => graphHB_preserves_hwSub B E p.val)).apply_eigenvectorBasis rfl k
    have hval : H.mulVec vj.1.ofLp = evp p k • vj.1.ofLp :=
      congr_arg WithLp.ofLp (congr_arg Subtype.val hev)
    have hv1 : dotProduct vj.1.ofLp vj.1.ofLp = 1 := by
      have hn : ‖vj.1‖ = 1 := (bp p).orthonormal.1 k
      have hi : inner ℝ vj.1 vj.1 = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
      simpa [star_trivial] using hi
    change dotProduct vj.1.ofLp (H.mulVec vj.1.ofLp) = evp p k
    rw [hval, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hlhs : ∑ p ∈ Finset.range K, subTrace H hH (hwSub B p) (fun _ => graphHB_preserves_hwSub B E p) t =
      ∑ j : Fin (Fintype.card ι), Real.exp (-t * dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp)) := by
    simp_rw [hquad]
    rw [Fintype.sum_equiv e_fin _ (fun q : ι => Real.exp (-t * evp q.1 q.2)) (fun _ => rfl),
        Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun p _ => rfl
  exact hlhs.le.trans hpeierls

private lemma geom_prod_exp_ub {m K d : ℕ} (hpow_le_2m : 2 ^ d ≤ 2 * m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let w_lev : ℕ → ℝ := fun r => δ / (72 * ((K : ℝ) + 1) ^ 2 * 8 ^ r)
    ∏ r ∈ Finset.range d, (1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d - (r + 1))) ≤
      Real.exp (8 * (m : ℝ) ^ 3 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ)) := by
  intro w_lev
  set A : ℝ := 72 * ((K : ℝ) + 1) ^ 2 / δ
  have hA_ge72 : 72 ≤ A := by
    dsimp only [A]; rw [le_div_iff₀ hδ0]
    have hK1 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith
  have hA_pos : 0 < A := by linarith
  have hfac_le : ∀ r ∈ Finset.range d,
      1 / (1 - Real.exp (-w_lev (r + 1))) ≤ 2 * A * (8 : ℝ) ^ (r + 1) := by
    intro r _
    have hx : w_lev (r + 1) = (A * (8 : ℝ) ^ (r + 1))⁻¹ := by
      dsimp only [w_lev, A]
      have hneK : (72 : ℝ) * ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hne8 : (8 : ℝ) ^ (r + 1) ≠ 0 := by positivity
      field_simp [hδ0.ne', hneK, hne8]
    have hx_pos : 0 < w_lev (r + 1) := by rw [hx]; positivity
    have hexp_ge : 1 + w_lev (r + 1) ≤ Real.exp (w_lev (r + 1)) := by linarith [Real.add_one_le_exp (w_lev (r + 1))]
    have h1sub : w_lev (r + 1) / (1 + w_lev (r + 1)) ≤ 1 - Real.exp (-w_lev (r + 1)) := by
      have hinv : Real.exp (-w_lev (r + 1)) ≤ 1 / (1 + w_lev (r + 1)) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) hexp_ge
      have hne1 : 1 + w_lev (r + 1) ≠ 0 := by linarith
      have : 1 - 1 / (1 + w_lev (r + 1)) = w_lev (r + 1) / (1 + w_lev (r + 1)) := by field_simp [hne1]; ring
      linarith
    have hrec : 1 / (1 - Real.exp (-w_lev (r + 1))) ≤ 1 + (w_lev (r + 1))⁻¹ := by
      calc 1 / (1 - Real.exp (-w_lev (r + 1)))
          ≤ 1 / (w_lev (r + 1) / (1 + w_lev (r + 1))) :=
            div_le_div_of_nonneg_left zero_le_one (div_pos hx_pos (by linarith)) h1sub
        _ = 1 + (w_lev (r + 1))⁻¹ := by field_simp [hx_pos.ne']; ring
    have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
    rw [hx, inv_inv] at hrec
    rw [hx]
    nlinarith [hrec, hA_ge72, h8_ge1]
  have hw_pos : ∀ r, 0 < w_lev (r + 1) := fun r => by dsimp only [w_lev]; positivity
  have hprod_pos : ∀ r ∈ Finset.range d, 0 < (1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d - (r + 1))) := fun r _ =>
    pow_pos (div_pos one_pos (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw_pos r))])) _
  rw [← Real.exp_log (Finset.prod_pos hprod_pos)]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_prod fun r hr => (hprod_pos r hr).ne']
  have hsum1 : ∑ r ∈ Finset.range d, ((8 : ℝ)⁻¹) ^ (r + 1) ≤ 1 / 7 := by
    have : ∑ r ∈ Finset.range d, ((8 : ℝ)⁻¹) ^ (r + 1) = (8 : ℝ)⁻¹ * ∑ r ∈ Finset.range d, ((8 : ℝ)⁻¹) ^ r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [pow_succ']
    rw [this, geom_sum_eq (by norm_num : (8 : ℝ)⁻¹ ≠ 1)]
    have hnn : 0 ≤ ((8 : ℝ)⁻¹) ^ d := by positivity
    rw [show (8 : ℝ)⁻¹ * (((8 : ℝ)⁻¹ ^ d - 1) / ((8 : ℝ)⁻¹ - 1)) = (1 - (8 : ℝ)⁻¹ ^ d) / 7 by ring]
    linarith
  have hsum2 : ∑ r ∈ Finset.range d, ((r + 1 : ℕ) : ℝ) * ((8 : ℝ)⁻¹) ^ (r + 1) ≤ 8 / 49 := by
    have haux : ∀ n : ℕ, ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℝ) * ((8 : ℝ)⁻¹) ^ (r + 1) ≤
        (8 / 49 : ℝ) - ((7 * (n : ℝ) + 8) / 49) * ((8 : ℝ)⁻¹) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ]
        push_cast at ih ⊢; linarith
    have := haux d
    have hnn : 0 ≤ ((7 * (d : ℝ) + 8) / 49) * ((8 : ℝ)⁻¹) ^ d := by positivity
    linarith
  have hlog_step : ∑ r ∈ Finset.range d, Real.log ((1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d - (r + 1)))) ≤
      7 * (8 : ℝ) ^ d * ((1 / 7 : ℝ) * Real.log (2 * A) + (8 / 49 : ℝ) * Real.log 8) := by
    calc ∑ r ∈ Finset.range d, Real.log ((1 / (1 - Real.exp (-w_lev (r + 1)))) ^ (7 * 8 ^ (d - (r + 1))))
        ≤ ∑ r ∈ Finset.range d, ((7 * 8 ^ (d - (r + 1)) : ℕ) : ℝ) * Real.log (2 * A * (8 : ℝ) ^ (r + 1)) :=
          Finset.sum_le_sum fun r hr => by
            rw [Real.log_pow]
            refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ (hfac_le r hr)) (Nat.cast_nonneg _)
            exact div_pos one_pos (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw_pos r))])
      _ = 7 * (8 : ℝ) ^ d * (Real.log (2 * A) * ∑ r ∈ Finset.range d, ((8 : ℝ)⁻¹) ^ (r + 1) +
            Real.log 8 * ∑ r ∈ Finset.range d, ((r + 1 : ℕ) : ℝ) * ((8 : ℝ)⁻¹) ^ (r + 1)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' : r + 1 ≤ d := Finset.mem_range.mp hr
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          have hpow_eq : (8 : ℝ) ^ (d - (r + 1)) = (8 : ℝ) ^ d * ((8 : ℝ)⁻¹) ^ (r + 1) := by
            rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel hr']
          push_cast; rw [hpow_eq]; ring
      _ ≤ 7 * (8 : ℝ) ^ d * ((1 / 7 : ℝ) * Real.log (2 * A) + (8 / 49 : ℝ) * Real.log 8) := by
          have hl1 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
          have hl2 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
          exact mul_le_mul_of_nonneg_left (by nlinarith [hsum1, hsum2, hl1, hl2]) (by positivity)
  have hlog8_le : (8 / 7 : ℝ) * Real.log 8 ≤ 4 := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have h2A_le : Real.log (2 * A) + 4 ≤ Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) := by
    have hexp4 : Real.exp 4 ≤ 81 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
    rw [show (4 : ℝ) = Real.log (Real.exp 4) by rw [Real.log_exp],
        ← Real.log_mul (by positivity) (Real.exp_pos 4).ne']
    refine Real.log_le_log (by positivity) ?_
    have : 2 * A * Real.exp 4 ≤ 2 * A * 81 := by nlinarith [hexp4, hA_pos]
    have : 2 * A * 81 = 11664 * ((K : ℝ) + 1) ^ 2 / δ := by dsimp [A]; ring
    have : 11664 * ((K : ℝ) + 1) ^ 2 / δ ≤ 12000 * ((K : ℝ) + 1) ^ 2 / δ :=
      div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) K]) hδ0.le
    linarith
  have h8d_le : (8 : ℝ) ^ d ≤ 8 * (m : ℝ) ^ 3 := by
    have h1 : ((2 ^ d : ℕ) : ℝ) ^ 3 ≤ ((2 * m : ℕ) : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hpow_le_2m 3
    calc (8 : ℝ) ^ d = ((2 : ℝ) ^ 3) ^ d := by norm_num
      _ = ((2 : ℝ) ^ d) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = ((2 ^ d : ℕ) : ℝ) ^ 3 := by push_cast; rfl
      _ ≤ ((2 * m : ℕ) : ℝ) ^ 3 := h1
      _ = 8 * (m : ℝ) ^ 3 := by push_cast; ring
  have hlog_nn : 0 ≤ Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith [Nat.cast_nonneg (α := ℝ) K, hδ1])
  calc _ ≤ (8 : ℝ) ^ d * (Real.log (2 * A) + (8 / 7 : ℝ) * Real.log 8) := by linarith [hlog_step]
    _ ≤ (8 : ℝ) ^ d * (Real.log (2 * A) + 4) := mul_le_mul_of_nonneg_left (by linarith [hlog8_le]) (by positivity)
    _ ≤ (8 : ℝ) ^ d * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) := mul_le_mul_of_nonneg_left h2A_le (by positivity)
    _ ≤ 8 * (m : ℝ) ^ 3 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ) := mul_le_mul_of_nonneg_right h8d_le hlog_nn

/-- Macro-tree `b = 0` splitting upper bound on the full highest-weight trace `∑_{p ≤ V_l / 2} W_l(β, p)`! -/
theorem blk_hw_splitting_bound {l m K : ℕ} (hm_pos : 0 < m) (hm_le_R : m ≤ l + 3) (hK : 1 ≤ K)
    {β δ : ℝ} (hβ_pos : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hhi_box : ∀ (idx : Fin 3 → Fin m) (i : Fin 3),
      ((eqPartHi (l + 3) m (idx i).val - eqPartLo (l + 3) m (idx i).val : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β) :
    let E_box : (B : Finset (ferroX l)) → Finset (B × B) := fun B =>
      (Finset.univ.filter fun e : ferroE l => e.1 ∈ B ∧ ferroTip e ∈ B).attach.image
        fun ⟨e, he⟩ => (⟨e.1, (Finset.mem_filter.mp he).2.1⟩, ⟨ferroTip e, (Finset.mem_filter.mp he).2.2⟩)
    ∑ p ∈ Finset.range (ferroV l / 2 + 1), ferroW l β p ≤
      Real.exp (8 * (m : ℝ) ^ 3 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ)) *
        ∏ idx : Fin 3 → Fin m,
          ∑ p ∈ Finset.range ((eqBox l m idx).card / 2 + 1),
            subTrace (graphHB (eqBox l m idx) (E_box (eqBox l m idx)))
              (graphHB_isHermitian _ _) (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) (β * (1 - δ)) := by
  intro E_box
  set d : ℕ := Nat.clog 2 m
  have hm_le_pow : m ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) m
  have hpow_le_2m : 2 ^ d ≤ 2 * m := by
    by_cases h1 : m ≤ 1
    · have : d = 0 := by dsimp [d]; interval_cases m <;> simp
      rw [this, pow_zero]; omega
    · have hgt : 2 ^ (d - 1) < m := Nat.pow_pred_clog_lt_self 2 (by omega)
      have hd1 : 1 ≤ d := by
        by_contra h0; have : d = 0 := by omega
        rw [this, pow_zero] at hm_le_pow; omega
      have : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
      omega
  have hlohi0 : ∀ i : Fin 3, (0 : ℕ) < m ∧ m ≤ m := fun _ => ⟨hm_pos, le_rfl⟩
  have hsz0 : ∀ i : Fin 3, m - 0 ≤ 2 ^ d := fun _ => by simpa using hm_le_pow
  let w_lev : ℕ → ℝ := fun r => δ / (72 * ((K : ℝ) + 1) ^ 2 * (8 : ℝ) ^ r)
  obtain ⟨T, w, hTV, hT_leaves, hw_pos, hleafF, hcas_bd, hgeom_bd⟩ :=
    build_rect_macro_tree hm_pos hm_le_R hK hβ_pos hδ0 hhi_box E_box d (fun _ => 0) (fun _ => m) hlohi0 hsz0
  have hrect_all : rectBox l m (fun _ => 0) (fun _ => m) = univX l := by
    ext x; simp only [rectBox, boxSet, univX, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i; rw [eqPartLo_zero, eqPartLo_last (l + 3) m hm_pos]; exact ⟨Nat.zero_le _, ZMod.val_lt (x i)⟩
  have hTU : T.leaves = univX l := hT_leaves.trans hrect_all
  obtain ⟨N, m_spin, D, hDm, chain, lam_loc, lam_cas, lam_def, horth, hcard_eq, hlam_le, hloc_eig, hcas_eig, hexp_le⟩ :=
    blk_tree_decomp E_box w hw_pos T hTV
  let φU : (univX l → Bool) ≃ (T.leaves → Bool) :=
    { toFun := fun η x => η ⟨x.1, Finset.mem_univ _⟩
      invFun := fun η x => η ⟨x.1, by change x.1 ∈ T.leaves; rw [hTU]; exact Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let chainU : ∀ a : Fin N, SpinChain (univX l) (m_spin a) := fun a =>
    let ch := chain a
    let htr_p : ∀ (f : (T.leaves → Bool) → ℝ) (η : univX l → Bool),
        sPlus (univX l) (fun θ => f (φU θ)) η = sPlus T.leaves f (φU η) := fun f η => by
      dsimp only [sPlus]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp [hTU]) _ _ fun x => ?_
      have hcond : (φU η ((Equiv.subtypeEquivRight fun x => by simp [hTU]) x) = true) ↔ (η x = true) := Iff.rfl
      by_cases hx : η x = true
      · rw [ite_eq_left hx, ite_eq_left (hcond.mpr hx)]
        exact congr_arg f (funext fun z => by
          change Function.update η x false ⟨z.1, Finset.mem_univ _⟩ =
            Function.update (φU η) ⟨x.1, by rw [hTU]; exact x.2⟩ false z
          by_cases h1 : z.1 = x.1
          · rw [show (⟨z.1, Finset.mem_univ _⟩ : univX l) = x from Subtype.ext h1,
                show z = ⟨x.1, by rw [hTU]; exact x.2⟩ from Subtype.ext h1, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (fun h => h1 (congr_arg Subtype.val h)),
                Function.update_of_ne (fun h => h1 (congr_arg Subtype.val h))]; rfl)
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hcond.mp h))]
    let htr_m : ∀ (f : (T.leaves → Bool) → ℝ) (η : univX l → Bool),
        sMinus (univX l) (fun θ => f (φU θ)) η = sMinus T.leaves f (φU η) := fun f η => by
      dsimp only [sMinus]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp [hTU]) _ _ fun x => ?_
      have hcond : (φU η ((Equiv.subtypeEquivRight fun x => by simp [hTU]) x) = false) ↔ (η x = false) := Iff.rfl
      by_cases hx : η x = false
      · rw [ite_eq_left hx, ite_eq_left (hcond.mpr hx)]
        exact congr_arg f (funext fun z => by
          change Function.update η x true ⟨z.1, Finset.mem_univ _⟩ =
            Function.update (φU η) ⟨x.1, by rw [hTU]; exact x.2⟩ true z
          by_cases h1 : z.1 = x.1
          · rw [show (⟨z.1, Finset.mem_univ _⟩ : univX l) = x from Subtype.ext h1,
                show z = ⟨x.1, by rw [hTU]; exact x.2⟩ from Subtype.ext h1, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (fun h => h1 (congr_arg Subtype.val h)),
                Function.update_of_ne (fun h => h1 (congr_arg Subtype.val h))]; rfl)
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hcond.mp h))]
    { vec := fun k η => ch.vec k (φU η)
      orth := fun k₁ k₂ => by rw [← ch.orth k₁ k₂]; exact Fintype.sum_equiv φU _ _ fun _ => rfl
      sPlus_zero := by ext η; rw [htr_p, ch.sPlus_zero]; rfl
      sPlus_succ := fun k hk => by ext η; rw [htr_p, ch.sPlus_succ k hk]; rfl
      sMinus_last := by ext η; rw [htr_m, ch.sMinus_last]; rfl
      sMinus_lt := fun k hk => by ext η; rw [htr_m, ch.sMinus_lt k hk]; rfl
      sZ_apply := fun k => by
        ext η; have h := congr_fun (ch.sZ_apply k) (φU η)
        simp only [sZ, Pi.smul_apply, smul_eq_mul] at h ⊢
        have hc_eq : (univX l).card = T.leaves.card := congr_arg Finset.card hTU.symm
        have hdc_eq : (Finset.univ.filter fun x : univX l => η x = false).card =
            (Finset.univ.filter fun x : T.leaves => φU η x = false).card :=
          Finset.card_bij (fun x _ => ⟨x.1, by rw [hTU]; exact x.2⟩)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ he => Subtype.ext (congr_arg (fun u : T.leaves => u.1) he))
            (fun y hy => ⟨⟨y.1, by rw [← hTU]; exact y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
        rw [hc_eq, hdc_eq]; exact h }
  have horthU : ∀ (a₁ a₂ : Fin N) (k₁ : Fin (m_spin a₁ + 1)) (k₂ : Fin (m_spin a₂ + 1)),
      dotProduct ((chainU a₁).vec k₁) ((chainU a₂).vec k₂) =
        if (⟨a₁, k₁⟩ : Σ a, Fin (m_spin a + 1)) = ⟨a₂, k₂⟩ then 1 else 0 := fun a₁ a₂ k₁ k₂ => by
    rw [← horth a₁ a₂ k₁ k₂]; exact Fintype.sum_equiv φU _ _ fun _ => rfl
  have hcardU : Fintype.card (Σ a : Fin N, Fin (m_spin a + 1)) = Fintype.card (univX l → Bool) :=
    hcard_eq.trans (Fintype.card_congr (Equiv.arrowCongr (Equiv.subtypeEquivRight fun x => by simp [hTU]) (Equiv.refl Bool)))
  let b_hw : OrthonormalBasis (Fin N) ℝ (hwAllSub (univX l)) := hwAllSubONB (univX l) m_spin chainU horthU hcardU
  have hb_hw_val : ∀ a : Fin N, (b_hw a).1.ofLp = (chainU a).vec 0 := fun a => by
    simp [b_hw, hwAllSubONB]
  -- Lower bound `graphHB (univX l) (univEdges l)` on `hwAllSub (univX l)` by `(1 - δ) * lam_loc + (1 / β) * lam_def`!
  have hquad_lb : ∀ v : hwAllSub (univX l),
      ∑ a : Fin N, ((1 - δ) * lam_loc a + (1 / β) * lam_def a) * (inner ℝ (b_hw a) v) ^ 2 ≤
        dotProduct v.1.ofLp ((graphHB (univX l) (univEdges l)).mulVec v.1.ofLp) := by
    intro v
    have hT_sub : T.leaves ⊆ univX l := hTU.symm ▸ Finset.Subset.refl _
    have hexp_v : v.1.ofLp = ∑ a : Fin N, inner ℝ (b_hw a) v • (chainU a).vec 0 := by
      have h := (b_hw.sum_repr' v).symm
      calc v.1.ofLp = ((∑ a : Fin N, inner ℝ (b_hw a) v • b_hw a : hwAllSub (univX l)).1).ofLp := by rw [← h]
        _ = ∑ a : Fin N, inner ℝ (b_hw a) v • (b_hw a).1.ofLp := by ext η; simp
        _ = _ := by simp_rw [hb_hw_val]
    have hloc_v : dotProduct v.1.ofLp (blkLocalH E_box T hT_sub v.1.ofLp) =
        ∑ a : Fin N, lam_loc a * (inner ℝ (b_hw a) v) ^ 2 := by
      have heig_U : ∀ a : Fin N, blkLocalH E_box T hT_sub ((chainU a).vec 0) = lam_loc a • (chainU a).vec 0 := by
        intro a; ext η
        have h := congr_fun (hloc_eig a 0) (φU η)
        have htr : blkLocalH E_box T hT_sub ((chainU a).vec 0) η =
            blkLocalH E_box T (Finset.Subset.refl _) ((chain a).vec 0) (φU η) := by
          have : ∀ (S : BoxTree (ferroX l)) (hS1 : S.leaves ⊆ univX l) (hS2 : S.leaves ⊆ T.leaves)
              (f : (T.leaves → Bool) → ℝ) (η : univX l → Bool),
              blkLocalH E_box S hS1 (fun θ => f (φU θ)) η = blkLocalH E_box S hS2 f (φU η) := by
            intro S; induction S with
            | leaf B _ => intro _ _ _ _; rfl
            | node L R ihL ihR =>
              intro hS1 hS2 f η; simp only [blkLocalH, Pi.add_apply]
              rw [ihL (Finset.subset_union_left.trans hS1) (Finset.subset_union_left.trans hS2) f η,
                ihR (Finset.subset_union_right.trans hS1) (Finset.subset_union_right.trans hS2) f η]
          exact this T hT_sub (Finset.Subset.refl _) ((chain a).vec 0) η
        rw [htr, h]; rfl
      have hlin : ∀ (s : Finset (Fin N)) (g : Fin N → ℝ),
          blkLocalH E_box T hT_sub (∑ a ∈ s, g a • (chainU a).vec 0) =
            ∑ a ∈ s, g a • blkLocalH E_box T hT_sub ((chainU a).vec 0) := fun s g => by
        induction s using Finset.cons_induction with
        | empty => simpa using blkLocalH_smul E_box T hT_sub 0 0
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, blkLocalH_add, blkLocalH_smul, ih]
      rw [hexp_v, hlin]; simp_rw [heig_U, smul_smul]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single a]
      · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, horthU a a 0 0, ite_eq_left rfl]; ring
      · intro a' _ hne; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          horthU a a' 0 0, ite_eq_right (fun h => hne (congr_arg Sigma.fst h).symm)]; ring
      · intro h; exact absurd (Finset.mem_univ a) h
    have hcas_v : dotProduct v.1.ofLp (blkWeightedCasimir w T hT_sub v.1.ofLp) =
        ∑ a : Fin N, lam_cas a * (inner ℝ (b_hw a) v) ^ 2 := by
      have heig_U : ∀ a : Fin N, blkWeightedCasimir w T hT_sub ((chainU a).vec 0) = lam_cas a • (chainU a).vec 0 := by
        intro a; ext η
        have h := congr_fun (hcas_eig a 0) (φU η)
        have htr : ∀ (S : BoxTree (ferroX l)) (hS1 : S.leaves ⊆ univX l) (hS2 : S.leaves ⊆ T.leaves)
            (f : (T.leaves → Bool) → ℝ) (η : univX l → Bool),
            blkWeightedCasimir w S hS1 (fun θ => f (φU θ)) η = blkWeightedCasimir w S hS2 f (φU η) := by
          intro S; induction S with
          | leaf _ => intro _ _ _ _; simp [blkWeightedCasimir]
          | node L R ihL ihR =>
            intro hS1 hS2 f η
            rw [blkWeightedCasimir_node_eq, blkWeightedCasimir_node_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [ihL (Finset.subset_union_left.trans hS1) (Finset.subset_union_left.trans hS2) f η,
                ihR (Finset.subset_union_right.trans hS1) (Finset.subset_union_right.trans hS2) f η]
            refine congr_arg₂ (· + ·) (congr_arg₂ (· * ·) rfl ?_) rfl
            dsimp only [casimirSub]
            refine congr_arg₂ (· * ·) rfl (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
            refine congr_arg (f (φU η) - ·) (congr_arg f (funext fun z => ?_))
            dsimp only [φU, Function.comp]
            apply congr_arg η
            by_cases h1 : z.1 = x.1
            · rw [show (⟨z.1, Finset.mem_univ _⟩ : univX l) = ⟨x.1, Finset.mem_univ _⟩ from Subtype.ext h1,
                  show z = ⟨x.1, by rw [hTU]; exact Finset.mem_univ _⟩ from Subtype.ext h1,
                  Equiv.swap_apply_left, Equiv.swap_apply_left]
            · by_cases h2 : z.1 = y.1
              · rw [show (⟨z.1, Finset.mem_univ _⟩ : univX l) = ⟨y.1, Finset.mem_univ _⟩ from Subtype.ext h2,
                    show z = ⟨y.1, by rw [hTU]; exact Finset.mem_univ _⟩ from Subtype.ext h2,
                    Equiv.swap_apply_right, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congr_arg Subtype.val h)) (fun h => h2 (congr_arg Subtype.val h)),
                    Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congr_arg Subtype.val h)) (fun h => h2 (congr_arg Subtype.val h))]
        rw [htr T hT_sub (Finset.Subset.refl _) ((chain a).vec 0) η, h]; rfl
      have hlin : ∀ (s : Finset (Fin N)) (g : Fin N → ℝ),
          blkWeightedCasimir w T hT_sub (∑ a ∈ s, g a • (chainU a).vec 0) =
            ∑ a ∈ s, g a • blkWeightedCasimir w T hT_sub ((chainU a).vec 0) := fun s g => by
        induction s using Finset.cons_induction with
        | empty => simpa using blkWeightedCasimir_smul w T hT_sub 0 0
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, blkWeightedCasimir_add, blkWeightedCasimir_smul, ih]
      rw [hexp_v, hlin]; simp_rw [heig_U, smul_smul]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single a]
      · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, horthU a a 0 0, ite_eq_left rfl]; ring
      · intro a' _ hne; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          horthU a a' 0 0, ite_eq_right (fun h => hne (congr_arg Sigma.fst h).symm)]; ring
      · intro h; exact absurd (Finset.mem_univ a) h
    have hH_eq : ∑ e : ferroE l,
        dotProduct (fun θ : ferroX l → Bool => v.1.ofLp (fun z => θ z.1))
          ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => v.1.ofLp (fun z => θ z.1))) =
        dotProduct v.1.ofLp ((graphHB (univX l) (univEdges l)).mulVec v.1.ofLp) := by
      unfold graphHB univEdges
      rw [Finset.sum_image (fun e₁ _ e₂ _ h =>
            ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h))),
          Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [edgeH_quad_eq, edgeHB_quad_eq]; congr 1
      let e_u : (ferroX l → Bool) ≃ (univX l → Bool) :=
        { toFun := fun θ x => θ x.1
          invFun := fun η x => η ⟨x, Finset.mem_univ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e_u _ _ fun θ => ?_
      have h2 : (fun z : ferroX l => e_u θ (Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩ ⟨z, Finset.mem_univ _⟩)) =
          θ ∘ Equiv.swap e.1 (ferroTip e) := by
        funext z; dsimp only [e_u, Equiv.coe_fn_mk, Function.comp]
        by_cases h1 : z = e.1
        · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h2 : z = ferroTip e
          · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congr_arg Subtype.val h)) (fun h => h2 (congr_arg Subtype.val h)),
                Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h2' : (e_u θ ∘ Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩) =
          e_u (θ ∘ Equiv.swap e.1 (ferroTip e)) := by
        funext z; exact congr_fun h2 z.1
      simp only [h2']
      rfl
    have hloc_le_H : dotProduct v.1.ofLp (blkLocalH E_box T hT_sub v.1.ofLp) ≤
        dotProduct v.1.ofLp ((graphHB (univX l) (univEdges l)).mulVec v.1.ofLp) := by
      have h1 := blkLocalH_quad_le_univEdges E_box (fun _ => rfl) T hTV hT_sub v.1.ofLp
      refine h1.trans (hH_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => edgeH_quad_nonneg _ _ _))
    have hcas_le_H : dotProduct v.1.ofLp (blkWeightedCasimir w T hT_sub v.1.ofLp) ≤
        δ * β * dotProduct v.1.ofLp ((graphHB (univX l) (univEdges l)).mulVec v.1.ofLp) := by
      have h1 := hcas_bd v.1.ofLp
      have hsub_e : ∑ e ∈ rectBoxEdges l m (fun _ => 0) (fun _ => m),
          dotProduct (fun θ : ferroX l → Bool => v.1.ofLp (fun z => θ z.1))
            ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => v.1.ofLp (fun z => θ z.1))) ≤
          ∑ e : ferroE l,
            dotProduct (fun θ : ferroX l → Bool => v.1.ofLp (fun z => θ z.1))
              ((edgeH e.1 (ferroTip e)).mulVec (fun θ : ferroX l → Bool => v.1.ofLp (fun z => θ z.1))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => edgeH_quad_nonneg _ _ _
      rw [hH_eq] at hsub_e
      have h1' : dotProduct v.1.ofLp (blkWeightedCasimir w T (Finset.subset_univ _) v.1.ofLp) ≤
          δ * β * (1 - (1 / 2 : ℝ) ^ d) *
            dotProduct v.1.ofLp ((graphHB (univX l) (univEdges l)).mulVec v.1.ofLp) :=
        h1.trans (mul_le_mul_of_nonneg_left hsub_e (mul_nonneg (mul_nonneg hδ0.le hβ_pos.le)
          (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))))
      have hcongr_sub : blkWeightedCasimir w T hT_sub v.1.ofLp = blkWeightedCasimir w T (Finset.subset_univ _) v.1.ofLp := rfl
      rw [hcongr_sub]; exact h1'.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d))
          (mul_nonneg hδ0.le hβ_pos.le)).trans_eq (mul_one _))
        (by unfold graphHB; rw [Matrix.sum_mulVec, dotProduct_sum]; exact Finset.sum_nonneg fun _ _ => by rw [edgeHB_quad_eq]; positivity))
    have hstep1 : ∑ a : Fin N, ((1 - δ) * lam_loc a + (1 / β) * lam_def a) * (inner ℝ (b_hw a) v) ^ 2 ≤
        ∑ a : Fin N, ((1 - δ) * lam_loc a + (1 / β) * lam_cas a) * (inner ℝ (b_hw a) v) ^ 2 :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
        (by rw [one_div]; linarith [mul_le_mul_of_nonneg_left (hlam_le a) (inv_pos.mpr hβ_pos).le]) (sq_nonneg _)
    have hsplit_sum : ∑ a : Fin N, ((1 - δ) * lam_loc a + (1 / β) * lam_cas a) * (inner ℝ (b_hw a) v) ^ 2 =
        (1 - δ) * dotProduct v.1.ofLp (blkLocalH E_box T hT_sub v.1.ofLp) +
        (1 / β) * dotProduct v.1.ofLp (blkWeightedCasimir w T hT_sub v.1.ofLp) := by
      rw [hloc_v, hcas_v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    refine hstep1.trans (hsplit_sum.le.trans ?_)
    have hmul1 := mul_le_mul_of_nonneg_left hloc_le_H (by linarith : 0 ≤ 1 - δ)
    have hmul2 := mul_le_mul_of_nonneg_left hcas_le_H (inv_pos.mpr hβ_pos).le
    have hcancel : (1 / β) * (δ * β * dotProduct v.1.ofLp ((graphHB (univX l) (univEdges l)).mulVec v.1.ofLp)) =
        δ * dotProduct v.1.ofLp ((graphHB (univX l) (univEdges l)).mulVec v.1.ofLp) := by
      field_simp [hβ_pos.ne']
    rw [one_div] at hcancel ⊢
    linarith [hmul1, hmul2, hcancel]
  -- Bound `∑_{p ≤ V/2} ferroW l β p ≤ subTrace (graphHB) (hwAllSub) β`!
  have hsum_le_all : ∑ p ∈ Finset.range (ferroV l / 2 + 1), ferroW l β p ≤
      subTrace (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
        (hwAllSub (univX l)) (fun _ => graphHB_preserves_hwAllSub _ _) β := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (sum_subTrace_hwSub_le_hwAllSub (univX l) (univEdges l) _ hβ_pos.le)
    exact (ferroW_eq_subTrace_hwSub l β (by have := Finset.mem_range.mp hp; omega)).le
  -- Apply `subTrace_le_of_basis_lb` and `hexp_le`!
  have htr_le := subTrace_le_of_basis_lb (graphHB_isHermitian (univX l) (univEdges l))
    (hwAllSub (univX l)) (fun _ => graphHB_preserves_hwAllSub _ _) b_hw
    (fun a => (1 - δ) * lam_loc a + (1 / β) * lam_def a) hquad_lb hβ_pos.le
  have hexp_eq : ∑ a : Fin N, Real.exp (-β * ((1 - δ) * lam_loc a + (1 / β) * lam_def a)) =
      ∑ a : Fin N, Real.exp (-(β * (1 - δ)) * lam_loc a - lam_def a) :=
    Finset.sum_congr rfl fun a _ => congr_arg Real.exp (by field_simp [hβ_pos.ne']; ring)
  -- Bound `BoxTree.geomProd w T ≤ exp (8 * m^3 * log (12000 * (K + 1)^2 / δ))`!
  have hgeom_exp : BoxTree.geomProd w T ≤ Real.exp (8 * (m : ℝ) ^ 3 * Real.log (12000 * ((K : ℝ) + 1) ^ 2 / δ)) :=
    hgeom_bd.trans (geom_prod_exp_ub hpow_le_2m hδ0 hδ1)
  refine hsum_le_all.trans (htr_le.trans ?_)
  rw [hexp_eq]
  refine (hexp_le (β * (1 - δ))).trans ?_
  rw [hleafF (β * (1 - δ)), mul_comm]
  have hfilter_all : Finset.univ.filter (fun idx : Fin 3 → Fin m => ∀ i, 0 ≤ (idx i).val ∧ (idx i).val < m) = Finset.univ := by
    ext idx; simp [Fin.isLt]
  rw [hfilter_all]
  exact mul_le_mul_of_nonneg_right hgeom_exp (Finset.prod_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => subTrace_nonneg _ _ _ _ _)

end Conjectures.EdgePublic.FerroThermalPressureLimits
