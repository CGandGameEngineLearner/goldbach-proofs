import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part066
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part091
import Conjectures.Erdos.P99.Part092

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.LargeCell.BaseU
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
theorem U_le : U ≤ atTop := Nat.hyperfilter_le_atTop
instance U_neBot : NeBot U := (hyperfilter ℕ).neBot
theorem eventually_U {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) : ∀ᶠ k in U, p k := h.filter_mono U_le
theorem not_eventually_U {p : ℕ → Prop} : (¬ ∀ᶠ k in U, p k) ↔ ∀ᶠ k in U, ¬ p k :=
  (Ultrafilter.eventually_not (f := hyperfilter ℕ) (p := p)).symm
theorem eventually_or_U {p q : ℕ → Prop} : (∀ᶠ k in U, p k ∨ q k) ↔ (∀ᶠ k in U, p k) ∨ ∀ᶠ k in U, q k :=
  Ultrafilter.eventually_or (f := hyperfilter ℕ)
theorem eventually_exists_mem_U {α : Type*} (s : Finset α) {p : ℕ → α → Prop} (h : ∀ᶠ k in U, ∃ a ∈ s, p k a) :
    ∃ a ∈ s, ∀ᶠ k in U, p k a := by
  by_contra hno
  push Not at hno
  have h1 : ∀ a ∈ s, ∀ᶠ k in U, ¬ p k a := fun a ha => not_eventually_U.1 (by simpa using hno a ha)
  have h2 := (Filter.eventually_all_finset s).2 h1
  obtain ⟨k, ⟨a, ha, hk⟩, hk'⟩ := (h.and h2).exists
  exact hk' a ha hk
theorem exists_lim_U {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K) {f : ℕ → α} (h : ∀ᶠ k in U, f k ∈ K) :
    ∃ a ∈ K, Tendsto f U (nhds a) := by
  obtain ⟨a, ha, hle⟩ := hK.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (le_principal_iff.2 h)
  exact ⟨a, ha, hle⟩
variable (S : LexSeq)
namespace LexSeq
theorem R_pos (k : ℕ) : 0 < S.R k := by
  have hc : (S.A k).card = S.n k := (S.lex k).isMinimalOptimum.isOptimal.1
  have h3 := S.three k
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (S.A k).card by omega)
  have h1 := lex_sep (S.lex k) a ha b hb hab
  have h2 := Metric.dist_le_diam_of_mem (S.A k).finite_toSet.isBounded (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
  unfold R D
  linarith
theorem D_eq (k : ℕ) : S.D k = 2 * S.R k := by
  unfold R
  ring
theorem R_ge (M : ℝ) : ∀ᶠ k in U, M ≤ S.R k := by
  obtain ⟨N, hN⟩ := exists_diam_ge (2 * M)
  refine eventually_U ?_
  filter_upwards [S.tend.eventually_ge_atTop N] with k hk
  have := hN _ hk _ (S.lex k).isMinimalOptimum.isOptimal
  unfold R D
  linarith
variable {S}
theorem Negl.mono {f g : ℕ → ℝ} (h : S.Negl g) (hfg : ∀ᶠ k in U, f k ≤ g k) : S.Negl f := by
  intro ε hε
  filter_upwards [h ε hε, hfg] with k h1 h2 using h2.trans h1
theorem Negl.add {f g : ℕ → ℝ} (h : S.Negl f) (h' : S.Negl g) : S.Negl (fun k => f k + g k) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with k h1 h2
  linarith
theorem Negl.const_mul {f : ℕ → ℝ} (h : S.Negl f) {c : ℝ} (hc : 0 ≤ c) : S.Negl (fun k => c * f k) := by
  intro ε hε
  have hc1 : 0 < c + 1 := by linarith
  filter_upwards [h (ε / (c + 1)) (by positivity)] with k h1
  have hR := S.R_pos k
  calc c * f k ≤ c * (ε / (c + 1) * S.R k) := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ (c + 1) * (ε / (c + 1) * S.R k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε * S.R k := by field_simp
theorem negl_const (c : ℝ) : S.Negl (fun _ => c) := by
  intro ε hε
  filter_upwards [S.R_ge (c / ε)] with k hk
  rw [div_le_iff₀ hε] at hk
  linarith
theorem Negl.tendsto {f : ℕ → ℝ} (h : S.Negl (fun k => |f k|)) : Tendsto (fun k => (S.R k)⁻¹ * f k) U (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with k hk
  have hR := S.R_pos k
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR]
  nlinarith
theorem Negl2.mono {f g : ℕ → ℝ} (h : S.Negl2 g) (hfg : ∀ᶠ k in U, f k ≤ g k) : S.Negl2 f := by
  intro ε hε
  filter_upwards [h ε hε, hfg] with k h1 h2 using h2.trans h1
theorem Negl2.add {f g : ℕ → ℝ} (h : S.Negl2 f) (h' : S.Negl2 g) : S.Negl2 (fun k => f k + g k) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with k h1 h2
  linarith
theorem Negl2.const_mul {f : ℕ → ℝ} (h : S.Negl2 f) {c : ℝ} (hc : 0 ≤ c) : S.Negl2 (fun k => c * f k) := by
  intro ε hε
  have hc1 : 0 < c + 1 := by linarith
  filter_upwards [h (ε / (c + 1)) (by positivity)] with k h1
  have hR := S.R_pos k
  calc c * f k ≤ c * (ε / (c + 1) * S.R k ^ 2) := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ (c + 1) * (ε / (c + 1) * S.R k ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε * S.R k ^ 2 := by field_simp
theorem negl2_of_linear {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ k in U, f k ≤ C * S.R k) : S.Negl2 f := by
  intro ε hε
  filter_upwards [h, S.R_ge (C / ε)] with k h1 hk
  have hR := S.R_pos k
  rw [div_le_iff₀ hε] at hk
  nlinarith
theorem Negl.mul_linear {f : ℕ → ℝ} (h : S.Negl f) {C : ℝ} (hC : 0 ≤ C) : S.Negl2 (fun k => f k * (C * S.R k)) := by
  intro ε hε
  have hc1 : 0 < C + 1 := by linarith
  filter_upwards [h (ε / (C + 1)) (by positivity)] with k h1
  have hR := S.R_pos k
  calc f k * (C * S.R k) ≤ ε / (C + 1) * S.R k * (C * S.R k) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε / (C + 1) * S.R k * ((C + 1) * S.R k) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ε * S.R k ^ 2 := by field_simp
variable (S)
theorem sep (k : ℕ) : Erdos99.IsSeparated (core (S.A k)) := lex_sepCore (S.lex k)
theorem tri (k : ℕ) : ¬ Erdos99.HasUnitTriangle (core (S.A k)) := lex_triCore (S.lex k)
theorem mem_st {k : ℕ} {p : R2d × R2d} : p ∈ S.st k ↔ IsStrip (core (S.A k)) p := mem_strips
theorem norm_edir {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : ‖edir p‖ = 1 := (S.mem_st.1 hp).norm_dir (S.sep k) (S.tri k)
theorem edir_fin (k : ℕ) (p : R2d × R2d) : edir (S.fin k p) = edir p := edir_hopEnd _ p
theorem rv_mem {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : S.rv k p ∈ S.st k := S.mem_st.2 (S.mem_st.1 hp).rev
theorem fin_rv {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : S.fin k (S.rv k p) = revDart p :=
  (S.mem_st.1 hp).hopEnd_rev (S.sep k) (S.tri k)
theorem rv_rv {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : S.rv k (S.rv k p) = p := by
  show revDart (S.fin k (S.rv k p)) = p
  rw [S.fin_rv hp]
  rfl
theorem edir_rv (k : ℕ) (p : R2d × R2d) : edir (S.rv k p) = -edir p := by
  unfold rv
  rw [revDart_edir, S.edir_fin]
theorem pl_rv (k : ℕ) (p : R2d × R2d) : S.pl k (S.rv k p) = S.pl k (S.fin k p) := place_revDart _ _ _
theorem pl_fin_rv {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : S.pl k (S.fin k (S.rv k p)) = S.pl k p := by
  rw [S.fin_rv hp]
  exact place_revDart _ _ _
theorem len_rv {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : S.len k (S.rv k p) = S.len k p :=
  (S.mem_st.1 hp).hopLen_rev (S.sep k) (S.tri k)
theorem norm_pl_sub_le {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : ‖S.pl k p - S.pl k (S.fin k p)‖ ≤ S.len k p / S.R k :=
  norm_place_sub_le (S.lex k) (S.R_pos k) (S.mem_st.1 hp)
theorem len_le {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : (S.len k p : ℝ) ≤ 3 * S.R k := by
  have h1 := (S.mem_st.1 hp).hopLen_mul_lt (S.sep k) (S.tri k)
  have h2 : Erdos99.diam (core (S.A k)) ≤ S.D k :=
    Metric.diam_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) (S.A k).finite_toSet.isBounded
  have h3 : (1.7 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h4 : (0 : ℝ) ≤ S.len k p := Nat.cast_nonneg _
  have h5 : (S.len k p : ℝ) * (√3 / 2) < Erdos99.diam (core (S.A k)) := h1
  rw [S.D_eq] at h2
  nlinarith
theorem card_edgesT_le (k : ℕ) : ((edgesT (S.A k)).card : ℝ) ≤ 7 * S.R k := by
  have h1 : ((edgesT (S.A k)).card : ℝ) ≤ Real.pi * S.D k := (S.lex k).card_edgesT_le_pi_mul_diam
  have h2 := Real.pi_lt_d2
  have h3 := S.R_pos k
  rw [S.D_eq] at h1
  nlinarith
theorem card_st_le (k : ℕ) : ((S.st k).card : ℝ) ≤ 42 * S.R k := by
  have h1 : ((S.st k).card : ℝ) ≤ 6 * (edgesT (S.A k)).card := by exact_mod_cast card_strips_le (S.lex k) (S.three k)
  linarith [S.card_edgesT_le k]
theorem card_exS_filter (k : ℕ) (P : R2d × R2d → Prop) :
    (((S.exS k).filter (fun x => P x.2)).card : ℝ) = ∑ X ∈ excCells (S.A k), (((ccwSides X).filter P).card : ℝ) := by
  unfold exS
  rw [Finset.card_filter, Finset.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.card_filter]
  push_cast
  rfl
theorem card_exS_eq (k : ℕ) : ((S.exS k).card : ℝ) = ∑ X ∈ excCells (S.A k), (X.card : ℝ) := by
  unfold exS
  rw [Finset.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun X hX => ?_
  have hc := isCell_of_exc hX
  rw [card_ccwSides hc.2.1 hc.three_le]
theorem card_exS_le (k : ℕ) : ((S.exS k).card : ℝ) ≤ 35 * S.R k := by
  rw [S.card_exS_eq]
  have h1 : (∑ X ∈ excCells (S.A k), (X.card : ℝ)) ≤ 5 * (edgesT (S.A k)).card := by
    exact_mod_cast sum_card_excCells_le (S.lex k) (S.three k)
  linarith [S.card_edgesT_le k]
theorem card_flat_le (k : ℕ) {η : ℝ} (hη : 0 < η) :
    (((Erdos99.rhombi (core (S.A k))).filter (IsFlat η)).card : ℝ) ≤ 80 / η * S.R k := by
  have h1 : (((Erdos99.rhombi (core (S.A k))).filter (IsFlat η)).card : ℝ) ≤ 40 / η * S.D k :=
    card_flat_rhombi_le (S.lex k) (S.three k) hη
  rw [S.D_eq] at h1
  calc _ ≤ _ := h1
    _ = 80 / η * S.R k := by ring
end LexSeq
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.CaseWalk
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_iterate_mem)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
theorem ca_walk_real {k : ℕ} {g : ℕ → ℝ} (hg : ∀ m, m + 1 < k → |g m - g (m + 1)| ≤ 1) {i j : ℕ} (hi : i < k) (hj : j < k) {α β : ℝ}
    (h : g i ≤ α) (h' : β ≤ g j) :
    β - α ≤ (((Finset.range (k - 1)).filter (fun m => ¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1)))).card : ℝ) := by
  rcases le_total β α with hαβ | hαβ
  · exact le_trans (by linarith) (Nat.cast_nonneg _)
  set c : ℝ → ℝ := fun t => max α (min β t) with hc
  have hci : c (g i) = α := by simp only [hc]; rw [max_eq_left]; exact (min_le_right _ _).trans h
  have hcj : c (g j) = β := by simp only [hc]; rw [min_eq_left h', max_eq_right hαβ]
  have hstep : ∀ m, m + 1 < k → dist (c (g m)) (c (g (m + 1))) ≤
      if (¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1))) then 1 else 0 := by
    intro m hm
    split_ifs with hif
    · refine le_trans ?_ (hg m hm)
      rw [Real.dist_eq]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
    · rw [not_and_or, not_not, not_not] at hif
      rcases hif with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [hc]
        rw [max_eq_left ((min_le_right _ _).trans h1), max_eq_left ((min_le_right _ _).trans h2), dist_self]
      · simp only [hc]
        rw [min_eq_left h1, min_eq_left h2, dist_self]
  have key : ∀ a b, a ≤ b → b < k → dist (c (g a)) (c (g b)) ≤
      (((Finset.range (k - 1)).filter (fun m => ¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1)))).card : ℝ) := by
    intro a b hab hb
    have h2 := dist_le_Ico_sum_of_dist_le (f := fun m => c (g m)) hab
      (d := fun m => if (¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1))) then (1 : ℝ) else 0)
      (fun {m} _ hm => hstep m (by omega))
    refine h2.trans ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => by split_ifs <;> norm_num)
    have := Finset.mem_Ico.1 hm
    exact Finset.mem_range.2 (by omega)
  have hd : β - α ≤ dist (c (g i)) (c (g j)) := by
    rw [hci, hcj, Real.dist_eq, abs_sub_comm]
    exact le_abs_self _
  rcases le_total i j with hij | hij
  · exact hd.trans (key i j hij hj)
  · rw [dist_comm] at hd
    exact hd.trans (key j i hij hi)
theorem ca_walk {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1) {f : R2d → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ dist x y) {a b : R2d} (ha : a ∈ X) (hb : b ∈ X) {α β : ℝ} (h : f a ≤ α) (h' : β ≤ f b) :
    β - α ≤ (((ccwSides X).filter (fun p => α - 1 / 2 ≤ f (midpt p) ∧ f (midpt p) ≤ β + 1 / 2)).card : ℝ) := by
  obtain ⟨d, hd, hstep⟩ := exists_unit_start hX h3 h1
  have hidx : ∀ z ∈ X, ∃ i, i < X.card ∧ (polySucc X)^[i] d = z := by
    intro z hz
    obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hX h3 hd hz
    refine ⟨i % X.card, Nat.mod_lt _ (by omega), ?_⟩
    rw [← hi]
    conv_lhs => rw [← Erdos99Lean.polySucc_minimalPeriod hX h3 hd]
    exact Function.iterate_mod_minimalPeriod_eq
  obtain ⟨i, hi, rfl⟩ := hidx a ha
  obtain ⟨j, hj, rfl⟩ := hidx b hb
  refine (ca_walk_real (g := fun m => f ((polySucc X)^[m] d)) (fun m hm => (hf _ _).trans (hstep m hm).le) hi hj h h').trans ?_
  norm_cast
  refine Finset.card_le_card_of_injOn (fun m => ((polySucc X)^[m] d, (polySucc X)^[m + 1] d)) ?_ ?_
  · intro m hm
    obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    have hmk : m + 1 < X.card := by have := Finset.mem_range.1 hm1; omega
    have hs := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hd m)
    rw [← Function.iterate_succ_apply' (polySucc X) m d] at hs
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_ccwSides.2 hs, ?_⟩)
    have hu := hstep m hmk
    set x := (polySucc X)^[m] d
    set y := (polySucc X)^[m + 1] d
    have hx : dist (midpt (x, y)) x = 1 / 2 := by
      have e1 : midpt (x, y) - x = (1 / 2 : ℝ) • (y - x) := by unfold midpt; module
      rw [dist_eq_norm, e1, norm_smul, ← dist_eq_norm, dist_comm, hu]
      norm_num
    have hy : dist (midpt (x, y)) y = 1 / 2 := by
      have e1 : midpt (x, y) - y = (1 / 2 : ℝ) • (x - y) := by unfold midpt; module
      rw [dist_eq_norm, e1, norm_smul, ← dist_eq_norm, hu]
      norm_num
    have h4 := abs_le.1 ((hf (midpt (x, y)) x).trans hx.le)
    have h5 := abs_le.1 ((hf (midpt (x, y)) y).trans hy.le)
    rw [not_and_or, not_le, not_le] at hm2 hm3
    constructor
    · rcases hm2 with h6 | h6 <;> linarith [h4.1, h5.1]
    · rcases hm3 with h6 | h6 <;> linarith [h4.2, h5.2]
  · intro m hm m' hm' he
    have hm1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).1
    have hm2 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hm')).1
    have hp := Erdos99Lean.polySucc_minimalPeriod hX h3 hd
    exact Function.iterate_injOn_Iio_minimalPeriod (f := polySucc X) (x := d) (by rw [Set.mem_Iio, hp]; omega) (by rw [Set.mem_Iio, hp]; omega)
      (Prod.ext_iff.1 he).1
theorem ca_exists_far {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : ∀ p ∈ ccwSides X, 1 ≤ dist p.1 p.2) (x : R2d) :
    ∃ y ∈ X, X.card / (2 * Real.pi) ≤ dist y x := by
  by_contra hno
  push Not at hno
  have hk : 0 < X.card := by omega
  have hpi := Real.pi_pos
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image X (fun y => dist y x) (Finset.card_pos.1 hk)
  have hd : Metric.diam (X : Set R2d) ≤ 2 * dist y x := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
    have h4 := hmax u (Finset.mem_coe.1 hu)
    have h5 := hmax v (Finset.mem_coe.1 hv)
    have h6 := dist_triangle_right u v x
    linarith
  have h6 := sum_ccwSides_dist_le hX h3
  have h7 : (X.card : ℝ) ≤ ∑ p ∈ ccwSides X, dist p.1 p.2 := by
    rw [← card_ccwSides hX h3]
    have := Finset.card_nsmul_le_sum (ccwSides X) (fun p => dist p.1 p.2) 1 h1
    simpa using this
  have h8 := hno y hy
  rw [lt_div_iff₀ (by positivity)] at h8
  have h9 : Real.pi * Metric.diam (X : Set R2d) ≤ Real.pi * (2 * dist y x) := mul_le_mul_of_nonneg_left hd hpi.le
  linarith
theorem ca_ball_subset {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {o m : R2d} {r ℓ : ℝ}
    (hs : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ ℓ) (hc : ∀ x ∈ X, r + ℓ < dist x o) (hm : m ∈ convexHull ℝ (X : Set R2d)) (hmo : dist m o ≤ r) :
    Metric.closedBall o r ⊆ convexHull ℝ (X : Set R2d) := by
  intro z hz
  by_contra hzn
  obtain ⟨y, hy1, hy2⟩ := Erdos99Lean.meets_frontier_of_isPreconnected (convex_closedBall o r).isPreconnected
    (Metric.mem_closedBall.2 hmo) hm hz hzn
  obtain ⟨a, ha, hya⟩ := Erdos99Lean.frontier_subset_sides hX h3 hy2
  have hside := isSide_polySucc hX h3 ha
  have h1 := hs (a, polySucc X a) (mem_ccwSides.2 hside)
  have h2 : dist a y ≤ dist a (polySucc X a) := by
    have := dist_add_dist_of_mem_segment hya
    linarith [dist_nonneg (x := y) (y := polySucc X a)]
  have h4 := hc a ha
  have h5 := dist_triangle a y o
  rw [Metric.mem_closedBall] at hy1
  simp only at h1
  linarith
theorem ca_perimeter {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {o : R2d} {r : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall o r ⊆ convexHull ℝ (X : Set R2d)) : 2 * Real.pi * r ≤ ∑ p ∈ ccwSides X, dist p.1 p.2 := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hw : ∀ u : R2d, ‖u‖ = 1 → 4 * r ≤ Erdos99Lean.projSum X u := by
    intro u hu
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image X (fun x => (inner ℝ u x : ℝ)) hne
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image X (fun x => (inner ℝ u x : ℝ)) hne
    have hb : ∀ s : ℝ, |s| ≤ r → o + s • u ∈ convexHull ℝ (X : Set R2d) := by
      intro s hs
      apply h
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs]
      exact hs
    have h1 := Erdos99Lean.inner_le_of_mem_convexHullR hmax (hb r (abs_of_nonneg hr).le)
    have h2 := Erdos99Lean.le_inner_of_mem_convexHullR hmin (hb (-r) (by rw [abs_neg, abs_of_nonneg hr]))
    have h4 := Erdos99Lean.two_inner_le_projSum hX h3 hx hy u
    have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [inner_add_right, inner_smul_right, huu] at h1 h2
    rw [inner_sub_left, real_inner_comm, real_inner_comm u y] at h4
    linarith
  have h1 : ∫ _θ in (0 : ℝ)..Real.pi, 4 * r ≤ ∫ θ in (0 : ℝ)..Real.pi, Erdos99Lean.projSum X (Erdos99.unitVec θ) :=
    intervalIntegral.integral_mono Real.pi_pos.le (by simp) ((Erdos99Lean.continuous_projSum X).intervalIntegrable _ _)
      fun θ => hw _ (Erdos99.norm_unitVec θ)
  rw [Erdos99Lean.integral_projSum, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [sum_ccwSides hX h3]
  have h2 : Erdos99Lean.cornerPerimeter X = ∑ a ∈ X, dist a (polySucc X a) := by
    unfold Erdos99Lean.cornerPerimeter
    exact Finset.sum_congr rfl fun a _ => by rw [dist_comm, dist_eq_norm]
  rw [h2] at h1
  linarith
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.Level
open scoped Classical
namespace E99Hoop.LargeC
noncomputable section
variable {ι : Type*}
def spI (P : Prop) : ℝ := if P then 1 else 0
theorem spI_true {P : Prop} (h : P) : spI P = 1 := if_pos h
theorem spI_false {P : Prop} (h : ¬ P) : spI P = 0 := if_neg h
theorem spI_nonneg (P : Prop) : 0 ≤ spI P := by unfold spI; split_ifs <;> norm_num
theorem sum_spI (F : Finset ι) (P : ι → Prop) [DecidablePred P] : ∑ q ∈ F, spI (P q) = ((F.filter P).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun q _ => by by_cases h : P q <;> simp [spI, h]
structure SpLevels (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (R ρ ε C : ℝ) : Prop where
  lt : ∀ q ∈ F, a q < b q
  cont : ∀ q ∈ F, Continuous (u q)
  ne : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x, a p ≤ x → x ≤ b p → a q ≤ x → x ≤ b q → u p x ≠ u q x
  norm : ∀ q ∈ F, ∀ x, a q ≤ x → x ≤ b q → u q x ^ 2 + x ^ 2 ≤ (1 + ρ) ^ 2
  innerS : ((F.filter (fun q => u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2)).card : ℝ) ≤ ε * R
  innerE : ((F.filter (fun q => u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2)).card : ℝ) ≤ ε * R
  few : ∀ x v l, 0 ≤ l → ((F.filter (fun q => a q ≤ x ∧ x ≤ b q ∧ v ≤ u q x ∧ u q x ≤ v + l)).card : ℝ) ≤ C * (l * R + 1)
def spNetL (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ F, (spI (u q (a q) < 0 ∧ a q ≤ x) - spI (u q (b q) < 0 ∧ b q ≤ x))
def spNetR (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ F, (spI (0 ≤ u q (a q) ∧ a q ≤ x) - spI (0 ≤ u q (b q) ∧ b q ≤ x))
def SpProf (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (R ε η : ℝ) : Prop :=
  ∀ x, -1 + η ≤ x → x ≤ 0 → |spNetL F a b u x - R * prof x| ≤ ε * R ∧ |spNetR F a b u x - R * prof x| ≤ ε * R
def spLeft (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (p : ι) (x : ℝ) : ℝ :=
  ((F.filter (fun q => a q ≤ x ∧ x < b q ∧ u q x < u p x)).card : ℝ)
def spC (F : Finset ι) (a b : ι → ℝ) (x : ℝ) : Finset ι := F.filter (fun q => a q ≤ x ∧ x < b q)
theorem prof_ge {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0) : (1 + x) / 2 ≤ prof x := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : √3 < 2 := by nlinarith
  have hgt : 1.7 < √3 := by
    by_contra hc
    push Not at hc
    nlinarith
  unfold prof
  split_ifs with h
  · have : 1 ≤ 2 / √3 := by rw [le_div_iff₀ h3]; linarith
    nlinarith
  · push Not at h
    have h4 : √3 / 2 ≤ √(1 - x ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have h5 : 2 / √3 = 2 / 3 * √3 := by field_simp; linarith
    rw [h5]
    nlinarith
namespace SpLevels
variable {F : Finset ι} {a b : ι → ℝ} {u : ι → ℝ → ℝ} {R ρ ε C : ℝ}
theorem neg (h : SpLevels F a b u R ρ ε C) :
    SpLevels F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) R ρ ε C where
  lt q hq := neg_lt_neg (h.lt q hq)
  cont q hq := ((h.cont q hq).comp continuous_neg).neg
  ne p hp q hq hpq x h1 h2 h3 h4 he := h.ne p hp q hq hpq (-x) (by linarith) (by linarith) (by linarith) (by linarith) (neg_injective he)
  norm q hq x h1 h2 := by
    have := h.norm q hq (-x) (by linarith) (by linarith)
    simpa using this
  innerS := by simpa using h.innerE
  innerE := by simpa using h.innerS
  few x v l hl := by
    refine le_trans ?_ (h.few (-x) (-(v + l)) l hl)
    exact_mod_cast Finset.card_le_card (fun q hq => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_filter.2 ⟨h1, ?_, ?_, ?_, ?_⟩ <;> linarith)
theorem order (h : SpLevels F a b u R ρ ε C) {p q : ι} (hp : p ∈ F) (hq : q ∈ F) (hpq : q ≠ p) {x y : ℝ}
    (hx1 : a p ≤ x) (hx2 : x ≤ b p) (hx3 : a q ≤ x) (hx4 : x ≤ b q) (hy1 : a p ≤ y) (hy2 : y ≤ b p) (hy3 : a q ≤ y) (hy4 : y ≤ b q)
    (hlt : u q x < u p x) : u q y < u p y := by
  by_contra hc
  push Not at hc
  have hcont : ContinuousOn (fun t => u q t - u p t) (Set.uIcc x y) := ((h.cont q hq).sub (h.cont p hp)).continuousOn
  have h0 : (0 : ℝ) ∈ Set.uIcc (u q x - u p x) (u q y - u p y) := Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc hcont h0
  have ht1 : min x y ≤ t := ht.1
  have ht2 : t ≤ max x y := ht.2
  have : u q t = u p t := by simpa [sub_eq_zero] using hte
  exact h.ne q hq p hp hpq t ((le_min hx3 hy3).trans ht1) (ht2.trans (max_le hx4 hy4)) ((le_min hx1 hy1).trans ht1)
    (ht2.trans (max_le hx2 hy2)) this
theorem order_iff (h : SpLevels F a b u R ρ ε C) {p q : ι} (hp : p ∈ F) (hq : q ∈ F) (hpq : q ≠ p) {x y : ℝ}
    (hx1 : a p ≤ x) (hx2 : x ≤ b p) (hx3 : a q ≤ x) (hx4 : x ≤ b q) (hy1 : a p ≤ y) (hy2 : y ≤ b p) (hy3 : a q ≤ y) (hy4 : y ≤ b q) :
    u q x < u p x ↔ u q y < u p y :=
  ⟨h.order hp hq hpq hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4, h.order hp hq hpq hy1 hy2 hy3 hy4 hx1 hx2 hx3 hx4⟩
end SpLevels
theorem spI_aux {A B x₁ : ℝ} {l₀ l₁ lA lB sA sB iA iB : Prop} (hAB : A < B) (hx : x₁ ≤ 0)
    (h01 : A ≤ x₁ → 0 ≤ B → (l₀ ↔ l₁)) (hA0 : x₁ < A → A ≤ 0 → 0 ≤ B → (lA ↔ l₀)) (hB1 : A ≤ x₁ → x₁ < B → B ≤ 0 → (lB ↔ l₁))
    (hBA : x₁ < A → B ≤ 0 → (lB ↔ lA)) (hsA : x₁ < A → A ≤ 0 → ¬ iA → (sA ↔ lA)) (hsB : x₁ < B → B ≤ 0 → ¬ iB → (sB ↔ lB)) :
    |(spI (A ≤ 0 ∧ 0 < B ∧ l₀) - spI (A ≤ x₁ ∧ x₁ < B ∧ l₁)) -
      ((spI (sA ∧ A ≤ 0) - spI (sB ∧ B ≤ 0)) - (spI (sA ∧ A ≤ x₁) - spI (sB ∧ B ≤ x₁)))| ≤ spI iA + spI iB := by
  have key : ∀ {P Q i : Prop}, (¬ i → (P ↔ Q)) → |spI P - spI Q| ≤ spI i := by
    intro P Q i hi
    by_cases h : i
    · rw [spI_true h]
      unfold spI
      split_ifs <;> norm_num
    · have := hi h
      simp only [this, sub_self, abs_zero]
      exact spI_nonneg _
  have nA := spI_nonneg iA
  have nB := spI_nonneg iB
  rcases le_or_gt A x₁ with h1 | h1
  · have hA : A ≤ 0 := h1.trans hx
    rcases le_or_gt B x₁ with h2 | h2
    · have hB : B ≤ 0 := h2.trans hx
      simp only [hA, h1, hB, h2, not_lt.2 hB, not_lt.2 h2, and_true, false_and, and_false, sub_self, abs_zero]
      linarith
    · rcases le_or_gt B 0 with h3 | h3
      · have e := key (fun hi => (hsB h2 h3 hi).trans (hB1 h1 h2 h3))
        rw [abs_le] at e ⊢
        simp only [hA, h1, h3, h2, not_lt.2 h3, not_le.2 h2, and_true, true_and, false_and, and_false,
          spI_false not_false]
        constructor <;> linarith
      · have e := h01 h1 h3.le
        simp only [hA, h1, h3, h2, not_le.2 h3, not_le.2 h2, and_true, true_and, and_false, e, sub_self, abs_zero]
        linarith
  · have h2 : x₁ < B := h1.trans hAB
    rcases le_or_gt A 0 with h3 | h3
    · rcases le_or_gt B 0 with h4 | h4
      · have e1 := key (fun hi => hsA h1 h3 hi)
        have e2 := key (fun hi => (hsB h2 h4 hi).trans (hBA h1 h4))
        rw [abs_le] at e1 e2 ⊢
        simp only [h3, h4, not_lt.2 h4, not_le.2 h1, not_le.2 h2, and_true, false_and, and_false,
          spI_false not_false]
        constructor <;> linarith
      · have e1 := key (fun hi => (hsA h1 h3 hi).trans (hA0 h1 h3 h4.le))
        rw [abs_le] at e1 ⊢
        simp only [h3, h4, not_le.2 h4, not_le.2 h1, not_le.2 h2, and_true, true_and, false_and, and_false,
          spI_false not_false]
        constructor <;> linarith
    · have h4 : 0 < B := h3.trans hAB
      simp only [not_le.2 h3, not_le.2 h4, not_le.2 h1, not_le.2 h2, false_and, and_false, sub_self, abs_zero]
      linarith
namespace SpLevels
variable {F : Finset ι} {a b : ι → ℝ} {u : ι → ℝ → ℝ} {R ρ ε C : ℝ}
theorem spExact (h : SpLevels F a b u R ρ ε C) {p : ι} (hp : p ∈ F) {x₁ : ℝ} (hx : x₁ ≤ 0) (hap : a p ≤ x₁) (hbp : 0 < b p)
    (hin : ∀ x, x₁ < x → x ≤ 0 → u p x ^ 2 + x ^ 2 < (1 - ρ) ^ 2) :
    |(spLeft F a b u p 0 - spLeft F a b u p x₁) - (spNetL F a b u 0 - spNetL F a b u x₁)| ≤ 2 * (ε * R) := by
  have sgn : ∀ {s t x : ℝ}, t ^ 2 + x ^ 2 < (1 - ρ) ^ 2 → ¬ (s ^ 2 + x ^ 2 ≤ (1 - ρ) ^ 2) → (s < 0 ↔ s < t) := by
    intro s t x h1 h2
    have h3 : t ^ 2 < s ^ 2 := by linarith
    have h4 := sq_lt_sq.1 h3
    constructor
    · intro hs
      rw [abs_of_neg hs] at h4
      linarith [(abs_lt.1 h4).1]
    · intro hs
      by_contra hc
      push Not at hc
      rw [abs_of_nonneg hc] at h4
      linarith [(abs_lt.1 h4).2]
  unfold spLeft spNetL
  rw [← sum_spI, ← sum_spI, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS := h.innerS
  have hE := h.innerE
  rw [← sum_spI] at hS hE
  refine le_trans (Finset.sum_le_sum (g := fun q => spI (u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2) +
    spI (u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2)) fun q hq => ?_) (by rw [Finset.sum_add_distrib]; linarith)
  by_cases hpq : q = p
  · subst hpq
    have h1 : a q ≤ 0 := hap.trans hx
    simp only [lt_irrefl, and_false, h1, hap, not_le.2 hbp, not_le.2 (hx.trans_lt hbp), and_true, sub_self, abs_zero]
    exact add_nonneg (spI_nonneg _) (spI_nonneg _)
  · have hab := h.lt q hq
    refine spI_aux (lA := u q (a q) < u p (a q)) (lB := u q (b q) < u p (b q)) hab hx ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1 h2
      exact h.order_iff hp hq hpq (hap.trans hx) hbp.le (h1.trans hx) h2 hap (hx.trans hbp.le) h1 (hx.trans h2)
    · intro h1 h2 h3
      exact h.order_iff hp hq hpq (hap.trans h1.le) (h2.trans hbp.le) le_rfl hab.le (hap.trans hx) hbp.le h2 h3
    · intro h1 h2 h3
      exact h.order_iff hp hq hpq (hap.trans h2.le) (h3.trans hbp.le) hab.le le_rfl hap (hx.trans hbp.le) h1 h2.le
    · intro h1 h2
      exact h.order_iff hp hq hpq (hap.trans (h1.trans hab).le) (h2.trans hbp.le) hab.le le_rfl (hap.trans h1.le)
        ((hab.le.trans h2).trans hbp.le) le_rfl hab.le
    · intro h1 h2 h3
      exact sgn (hin _ h1 h2) h3
    · intro h1 h2 h3
      exact sgn (hin _ h1 h2) h3
theorem card_spC (h : SpLevels F a b u R ρ ε C) (x : ℝ) :
    ((spC F a b x).card : ℝ) = spNetL F a b u x + spNetR F a b u x := by
  unfold spC spNetL spNetR
  rw [← sum_spI, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hab := h.lt q hq
  have aux : ∀ s t : ℝ, spI (s < 0 ∧ t ≤ x) + spI (0 ≤ s ∧ t ≤ x) = spI (t ≤ x) := by
    intro s t
    rcases lt_or_ge s 0 with h1 | h1
    · simp [h1, not_le.2 h1, spI]
    · simp [h1, not_lt.2 h1, spI]
  have e1 := aux (u q (a q)) (a q)
  have e2 := aux (u q (b q)) (b q)
  have e3 : spI (a q ≤ x ∧ x < b q) = spI (a q ≤ x) - spI (b q ≤ x) := by
    rcases le_or_gt (a q) x with h1 | h1
    · rcases le_or_gt (b q) x with h2 | h2
      · simp [h1, h2, not_lt.2 h2, spI]
      · simp [h1, h2, not_le.2 h2, spI]
    · simp [not_le.2 h1, not_le.2 (h1.trans hab), spI]
  linarith
theorem card_split (h : SpLevels F a b u R ρ ε C) {p : ι} (hp : p ∈ F) {x : ℝ} (h1 : a p ≤ x) (h2 : x < b p) :
    ((spC F a b x).card : ℝ) = spLeft F a b u p x + 1 + ((F.filter (fun q => a q ≤ x ∧ x < b q ∧ u p x < u q x)).card : ℝ) := by
  unfold spC spLeft
  have e1 : (1 : ℝ) = ∑ q ∈ F, spI (q = p) := by
    simp [spI, hp]
  rw [e1, ← sum_spI, ← sum_spI, ← sum_spI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hpq : q = p
  · subst hpq
    simp [spI, h1, h2]
  · by_cases h3 : a q ≤ x ∧ x < b q
    · have := h.ne q hq p hp hpq x h3.1 h3.2.le h1 h2.le
      rcases lt_or_gt_of_ne this with h4 | h4
      · simp [spI, hpq, h3.1, h3.2, h4, h4.not_gt]
      · simp [spI, hpq, h3.1, h3.2, h4, h4.not_gt]
    · have h5 : ¬ (a q ≤ x ∧ x < b q ∧ u q x < u p x) := fun h => h3 ⟨h.1, h.2.1⟩
      have h6 : ¬ (a q ≤ x ∧ x < b q ∧ u p x < u q x) := fun h => h3 ⟨h.1, h.2.1⟩
      simp [spI, hpq, h3, h5, h6]
theorem near_circle (h : SpLevels F a b u R ρ ε C) (hρ : 0 ≤ ρ) {p : ι} {x : ℝ} (hn : (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2) :
    ∃ s, (∀ q ∈ F, a q ≤ x → x ≤ b q → |u q x| ≤ s) ∧ s ≤ |u p x| + 2 * √ρ := by
  refine ⟨√((1 + ρ) ^ 2 - x ^ 2), fun q hq h3 h4 => Real.abs_le_sqrt (by linarith [h.norm q hq x h3 h4]), ?_⟩
  have hge : √((1 - ρ) ^ 2 - x ^ 2) ≤ |u p x| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs : √((1 + ρ) ^ 2 - x ^ 2) ≤ √((1 - ρ) ^ 2 - x ^ 2) + 2 * √ρ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : (1 - ρ) ^ 2 - x ^ 2 ≤ √((1 - ρ) ^ 2 - x ^ 2) ^ 2 := by
      rcases le_total 0 ((1 - ρ) ^ 2 - x ^ 2) with h0 | h0
      · exact (Real.sq_sqrt h0).ge
      · exact h0.trans (sq_nonneg _)
    have e2 := Real.sq_sqrt hρ
    have e3 : 0 ≤ √((1 - ρ) ^ 2 - x ^ 2) * √ρ := by positivity
    nlinarith
  linarith
theorem left_few (h : SpLevels F a b u R ρ ε C) (hρ : 0 ≤ ρ) {p : ι} {x : ℝ}
    (hn : (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2) (hneg : u p x < 0) : spLeft F a b u p x ≤ C * (2 * √ρ * R + 1) := by
  obtain ⟨s, hle, hs⟩ := h.near_circle hρ hn
  rw [abs_of_neg hneg] at hs
  refine le_trans ?_ (h.few x (-s) (2 * √ρ) (by positivity))
  unfold spLeft
  exact_mod_cast Finset.card_le_card (fun q hq => by
    obtain ⟨h3, h4, h5, h6⟩ := Finset.mem_filter.1 hq
    have := (abs_le.1 (hle q h3 h4 h5.le)).1
    exact Finset.mem_filter.2 ⟨h3, h4, h5.le, this, by linarith⟩)
theorem right_few (h : SpLevels F a b u R ρ ε C) (hρ : 0 ≤ ρ) {p : ι} {x : ℝ}
    (hn : (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2) (hpos : 0 ≤ u p x) :
    ((F.filter (fun q => a q ≤ x ∧ x < b q ∧ u p x < u q x)).card : ℝ) ≤ C * (2 * √ρ * R + 1) := by
  obtain ⟨s, hle, hs⟩ := h.near_circle hρ hn
  rw [abs_of_nonneg hpos] at hs
  refine le_trans ?_ (h.few x (s - 2 * √ρ) (2 * √ρ) (by positivity))
  exact_mod_cast Finset.card_le_card (fun q hq => by
    obtain ⟨h3, h4, h5, h6⟩ := Finset.mem_filter.1 hq
    have := (abs_le.1 (hle q h3 h4 h5.le)).2
    exact Finset.mem_filter.2 ⟨h3, h4, h5.le, by linarith, by linarith⟩)
theorem down (h : SpLevels F a b u R ρ ε C) {η κ : ℝ} (hP : SpProf F a b u R ε η) (hR : 0 < R) (hρ : 0 ≤ ρ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {p : ι} (hp : p ∈ F) (hap : a p ≤ 0) (hbp : 0 < b p) (hs : ¬ u p (a p) ^ 2 + a p ^ 2 ≤ (1 - ρ) ^ 2)
    (hL : |spLeft F a b u p 0 - R * prof 0| ≤ κ) (hsm : κ + 6 * (ε * R) + 1 + C * (2 * √ρ * R + 1) < η / 2 * R) : a p ≤ -1 + η := by
  by_contra hc
  push Not at hc
  push Not at hs
  let K : Set ℝ := Set.Icc (a p) 0 ∩ {x | (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2}
  have hcu := h.cont p hp
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isGreatest ⟨a p, ⟨le_rfl, hap⟩, hs.le⟩
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx₁
  have hx3' : (1 - ρ) ^ 2 ≤ u p x₁ ^ 2 + x₁ ^ 2 := hx3
  have hex := h.spExact hp hx2 hx1 hbp (fun x h1 h2 => by
    by_contra h3
    push Not at h3
    exact absurd (hmax ⟨⟨hx1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1))
  have hx4 : -1 + η ≤ x₁ := hc.le.trans hx1
  obtain ⟨hl0, hr0⟩ := hP 0 (by linarith) le_rfl
  obtain ⟨hl1, hr1⟩ := hP x₁ hx4 hx2
  have hpr : η / 2 * R ≤ R * prof x₁ := by
    have : η / 2 ≤ prof x₁ := le_trans (by linarith) (prof_ge (by linarith) hx2)
    nlinarith
  have hbx : x₁ < b p := hx2.trans_lt hbp
  rw [abs_le] at hex hl0 hl1 hr1 hL
  rcases lt_or_ge (u p x₁) 0 with h5 | h5
  · have := h.left_few hρ hx3' h5
    linarith [hex.1, hex.2, hl0.1, hl0.2, hl1.1, hl1.2, hL.1, hL.2]
  · have e1 := h.card_split hp hx1 hbx
    rw [h.card_spC] at e1
    have := h.right_few hρ hx3' h5
    linarith [hex.1, hex.2, hl0.1, hl0.2, hl1.1, hl1.2, hL.1, hL.2, hr1.1, hr1.2]
end SpLevels
theorem exists_rank {s Bad : Finset ι} {f : ι → ℝ} (hf : Set.InjOn f s) {m : ℕ} (hm : m + Bad.card < s.card) :
    ∃ p ∈ s, p ∉ Bad ∧ m ≤ (s.filter (fun q => f q < f p)).card ∧ (s.filter (fun q => f q < f p)).card ≤ m + Bad.card := by
  let r : ι → ℕ := fun p => (s.filter (fun q => f q < f p)).card
  have hlt : ∀ p ∈ s, ∀ q ∈ s, f p < f q → r p < r q := by
    intro p hp q hq hpq
    refine Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨h1, h2.trans hpq⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hp, hpq⟩))).2
  have hinj : Set.InjOn r s := by
    intro p hp q hq hpq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hf hp hq h)) with h | h
    · exact absurd hpq (hlt p hp q hq h).ne
    · exact absurd hpq (hlt q hq p hp h).ne'
  have himg : s.image r = Finset.range s.card := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
      refine Finset.mem_range.2 (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩)
      exact lt_irrefl _ (Finset.mem_filter.1 (hsub hp)).2
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  by_contra hno
  push Not at hno
  have hsub : Finset.Icc m (m + Bad.card) ⊆ Bad.image r := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have : j ∈ s.image r := by rw [himg]; exact Finset.mem_range.2 (h2.trans_lt hm)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 this
    by_contra hpB
    exact absurd h2 (not_le.2 (hno p hp (fun h => hpB (Finset.mem_image_of_mem _ h)) h1))
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc] at this
  omega
theorem prof_zero : prof 0 = 2 - 2 / √3 := by
  unfold prof
  rw [if_neg (by norm_num)]
  norm_num
theorem spSpan {F : Finset ι} {a b : ι → ℝ} {u : ι → ℝ → ℝ} {R ρ ε C : ℝ} (h : SpLevels F a b u R ρ ε C) {η : ℝ}
    (hP : SpProf F a b u R ε η) (hP' : SpProf F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) R ε η)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hsm : 12 * (ε * R) + 3 + 4 * (C * (2 * ρ * R + 1)) + C * (2 * √ρ * R + 1) < η / 2 * R) :
    ∃ p ∈ F, a p ≤ -1 + η ∧ 1 - η ≤ b p := by
  let N (v : ℝ) : Finset ι := F.filter (fun q => a q ≤ 0 ∧ 0 ≤ b q ∧ v ≤ u q 0 ∧ u q 0 ≤ v + 2 * ρ)
  let I₁ : Finset ι := F.filter (fun q => u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2)
  let I₂ : Finset ι := F.filter (fun q => u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2)
  let Bad : Finset ι := (I₁ ∪ I₂) ∪ (N (1 - ρ) ∪ N (-1 - ρ))
  have hN : ∀ v, ((N v).card : ℝ) ≤ C * (2 * ρ * R + 1) := fun v => h.few 0 v (2 * ρ) (by linarith)
  have hBad : (Bad.card : ℝ) ≤ 2 * (ε * R) + 2 * (C * (2 * ρ * R + 1)) := by
    have e1 : (Bad.card : ℝ) ≤ (((I₁.card + I₂.card) + ((N (1 - ρ)).card + (N (-1 - ρ)).card) : ℕ) : ℝ) :=
      Nat.cast_le.2 ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
    push_cast at e1
    have e2 : (I₁.card : ℝ) ≤ ε * R := h.innerS
    have e3 : (I₂.card : ℝ) ≤ ε * R := h.innerE
    linarith [hN (1 - ρ), hN (-1 - ρ)]
  have hnear : ∀ q ∈ F, a q ≤ 0 → 0 ≤ b q → ¬ u q 0 ^ 2 + 0 ^ 2 ≤ (1 - ρ) ^ 2 → q ∈ Bad := by
    intro q hq h1 h2 h3
    have h4 : u q 0 ^ 2 ≤ (1 + ρ) ^ 2 := by linarith [h.norm q hq 0 h1 h2]
    have h5 : (1 - ρ) ^ 2 < u q 0 ^ 2 := by linarith
    have h7 : |u q 0| ≤ 1 + ρ := abs_le_of_sq_le_sq h4 (by linarith)
    have h8 : 1 - ρ < |u q 0| := by
      by_contra hc
      push Not at hc
      have := sq_abs (u q 0)
      nlinarith [abs_nonneg (u q 0)]
    refine Finset.mem_union_right _ ?_
    rcases le_or_gt 0 (u q 0) with h9 | h9
    · rw [abs_of_nonneg h9] at h7 h8
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h1, h2, h8.le, by linarith⟩)
    · rw [abs_of_neg h9] at h7 h8
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, h1, h2, by linarith, by linarith⟩)
  have hstart : ∀ q ∈ F, u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2 → q ∈ Bad := fun q hq h1 =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h1⟩))
  have hend : ∀ q ∈ F, u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2 → q ∈ Bad := fun q hq h1 =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, h1⟩))
  have ha0 : ∀ q ∈ F, a q = 0 → q ∈ Bad := by
    intro q hq h1
    by_cases h2 : u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2
    · exact hstart q hq h2
    · rw [h1] at h2
      exact hnear q hq h1.le (h1 ▸ (h.lt q hq).le) h2
  have hb0 : ∀ q ∈ F, b q = 0 → q ∈ Bad := by
    intro q hq h1
    by_cases h2 : u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2
    · exact hend q hq h2
    · rw [h1] at h2
      exact hnear q hq (h1 ▸ (h.lt q hq).le) h1.ge h2
  have hp0 : 1 / 2 ≤ prof 0 := le_trans (by norm_num) (prof_ge (by norm_num) le_rfl)
  have hpR : 1 / 2 * R ≤ R * prof 0 := by nlinarith
  have hηR : η / 2 * R ≤ 1 / 2 * R := by nlinarith
  have hεR : 0 ≤ ε * R := by positivity
  have hX0 : 0 ≤ C * (2 * ρ * R + 1) := by positivity
  have hX1 : 0 ≤ C * (2 * √ρ * R + 1) := by positivity
  obtain ⟨hl0, hr0⟩ := hP 0 (by linarith) le_rfl
  have hs := h.card_spC 0
  rw [abs_le] at hl0 hr0
  have hm1 := Nat.le_ceil (R * prof 0)
  have hm2 := Nat.ceil_lt_add_one (show 0 ≤ R * prof 0 by linarith)
  have hinj : Set.InjOn (fun q => u q 0) (spC F a b 0 : Set ι) := by
    intro q hq q' hq' he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
    obtain ⟨h1', h2', h3'⟩ := Finset.mem_filter.1 hq'
    by_contra hne
    exact h.ne q h1 q' h1' hne 0 h2 h3.le h2' h3'.le he
  obtain ⟨p, hp, hpB, hr1, hr2⟩ := exists_rank (Bad := Bad) hinj (m := ⌈R * prof 0⌉₊) (by
    have : ((⌈R * prof 0⌉₊ + Bad.card : ℕ) : ℝ) < ((spC F a b 0).card : ℝ) := by
      push_cast
      linarith [hl0.1, hr0.1]
    exact_mod_cast this)
  obtain ⟨hpF, hap, hbp⟩ := Finset.mem_filter.1 hp
  have hap' : a p < 0 := lt_of_le_of_ne hap (fun h1 => hpB (ha0 p hpF h1))
  have hrank : (((spC F a b 0).filter (fun q => u q 0 < u p 0)).card : ℝ) = spLeft F a b u p 0 := by
    unfold spC spLeft
    rw [Finset.filter_filter]
    simp only [and_assoc]
  have hr1' : R * prof 0 ≤ spLeft F a b u p 0 := by
    rw [← hrank]
    exact hm1.trans (by exact_mod_cast hr1)
  have hr2' : spLeft F a b u p 0 ≤ R * prof 0 + 1 + Bad.card := by
    rw [← hrank]
    have : (((spC F a b 0).filter (fun q => u q 0 < u p 0)).card : ℝ) ≤ ((⌈R * prof 0⌉₊ + Bad.card : ℕ) : ℝ) := by exact_mod_cast hr2
    push_cast at this
    linarith
  have hsplit := h.card_split hpF hap hbp
  have hc1 : spLeft F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) p 0 ≤
      ((F.filter (fun q => a q ≤ 0 ∧ 0 < b q ∧ u p 0 < u q 0)).card : ℝ) + Bad.card := by
    unfold spLeft
    exact_mod_cast (Finset.card_le_card (fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hq
      simp only [neg_zero] at h2 h3 h4
      by_cases h5 : b q = 0
      · exact Finset.mem_union_right _ (hb0 q h1 h5)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, by linarith, lt_of_le_of_ne (by linarith) (Ne.symm h5), by linarith⟩))).trans
      (Finset.card_union_le _ _)
  have hc2 : ((F.filter (fun q => a q ≤ 0 ∧ 0 < b q ∧ u p 0 < u q 0)).card : ℝ) ≤
      spLeft F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) p 0 + Bad.card := by
    unfold spLeft
    exact_mod_cast (Finset.card_le_card (fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hq
      by_cases h5 : a q = 0
      · exact Finset.mem_union_right _ (ha0 q h1 h5)
      · have h6 : a q < 0 := lt_of_le_of_ne h2 h5
        refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, by linarith, by linarith, ?_⟩)
        simp only [neg_zero]
        linarith)).trans (Finset.card_union_le _ _)
  refine ⟨p, hpF, ?_, ?_⟩
  · refine h.down (κ := 6 * (ε * R) + 2 + 4 * (C * (2 * ρ * R + 1))) hP hR hρ hη0 hη1 hpF hap hbp (fun h1 => hpB (hstart p hpF h1)) ?_ (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · have := h.neg.down (κ := 6 * (ε * R) + 2 + 4 * (C * (2 * ρ * R + 1))) hP' hR hρ hη0 hη1 hpF (by linarith) (by linarith) ?_ ?_ (by linarith)
    · linarith
    · intro h1
      refine hpB (hend p hpF ?_)
      simpa using h1
    · rw [abs_le]
      constructor <;> linarith [hl0.1, hl0.2, hr0.1, hr0.2]
end
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.PhaseOn
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide IsLexMinimalOptimum core)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
def phOn (X : Finset R2d) (s : R2d × R2d) (Q : Finset R2d) : Prop :=
  ∃ i < hopLen X s, Q = rhomb (dart X s i) (dart X s (i + 1))
def phDir (s : R2d × R2d) : ℂ := Erdos99.dir6 (edir s)
theorem ph_edir_dart (X : Finset R2d) (s : R2d × R2d) (i : ℕ) : edir (dart X s i) = edir s := dart_sub i
theorem ph_edir_rev (s : R2d × R2d) : edir (revDart s) = -edir s := (neg_sub _ _).symm
section
variable {X : Finset R2d} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri
omit hX htri in
theorem ph_mem_stripEdges_dart {s : R2d × R2d} {i : ℕ} (hi : i ≤ hopLen X s) :
    s((dart X s i).1, (dart X s i).2) ∈ stripEdges X s := (mem_stripEdges).2 ⟨i, hi, rfl⟩
theorem ph_strip_unique {s t : R2d × R2d} (hs : IsStrip X s) (ht : IsStrip X t) {i j : ℕ} (hi : i ≤ hopLen X s)
    (hj : j ≤ hopLen X t) (h : dart X s i = dart X t j) : s = t := by
  have h1 := ph_mem_stripEdges_dart hi
  have h2 := ph_mem_stripEdges_dart hj
  rw [h] at h1
  have e1 := Erdos99.eq_trackOf_of_mem (hs.stripEdges_mem hX htri) h1
  have e2 := Erdos99.eq_trackOf_of_mem (ht.stripEdges_mem hX htri) h2
  have h3 : s(t.1, t.2) ∈ stripEdges X s := by
    rw [e1, ← e2]
    exact ph_mem_stripEdges_dart (s := t) (i := 0) (Nat.zero_le _)
  rcases hs.eq_or_eq_rev ht h3 with h4 | h4
  · exact h4.symm
  · exfalso
    have h5 : edir s = edir t := by rw [← ph_edir_dart X s i, h, ph_edir_dart]
    have h6 : edir t = -edir s := by
      rw [h4, ph_edir_rev, edir_hopEnd]
    have h7 : ‖edir s‖ = 1 := hs.norm_dir hX htri
    rw [← h5] at h6
    have h9 : edir s + edir s = 0 := by
      nth_rewrite 2 [h6]
      exact add_neg_cancel _
    have h8 : edir s = 0 := by
      rw [← two_smul ℝ, smul_eq_zero] at h9
      exact h9.resolve_left two_ne_zero
    rw [h8, norm_zero] at h7
    exact zero_ne_one h7
theorem ph_exists_strip {p q : R2d × R2d} (h : LeftStep X p q) : ∃ s, IsStrip X s ∧ ∃ i < hopLen X s, dart X s i = p := by
  have hT : Erdos99.trackOf X s(p.1, p.2) ∈ Erdos99.tracks X := Finset.mem_image_of_mem _ h.rhombusEdge
  obtain ⟨s, hs, -, h2⟩ := exists_strip_of_mem_tracks hX htri hT
  have h3 := ((h2 s).2 (Or.inl rfl)).2
  have h4 : s(p.1, p.2) ∈ stripEdges X s := by
    rw [h3]
    exact Erdos99.mem_trackOf_self h.rhombusEdge
  obtain ⟨k, hk, h5⟩ := mem_stripEdges.1 h4
  rcases Sym2.eq_iff.1 h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e : dart X s k = p := Prod.ext e1.symm e2.symm
    refine ⟨s, hs, k, ?_, e⟩
    rw [← e] at h
    exact hs.lt_of_leftStep hk h
  · have hr := hs.rev
    have hl := hs.hopLen_rev hX htri
    have e : dart X (revDart (hopEnd X s)) (hopLen X s - k) = p := by
      rw [hs.dart_rev hX htri (Nat.sub_le _ _), Nat.sub_sub_self hk]
      exact Prod.ext e1.symm e2.symm
    refine ⟨_, hr, hopLen X s - k, ?_, e⟩
    rw [← e] at h
    exact hr.lt_of_leftStep (by rw [hl]; exact Nat.sub_le _ _) h
theorem phOn_of_leftStep {p q : R2d × R2d} (h : LeftStep X p q) : ∃ s, IsStrip X s ∧ edir s = edir p ∧ phOn X s (rhomb p q) := by
  obtain ⟨s, hs, i, hi, e⟩ := ph_exists_strip hX htri h
  refine ⟨s, hs, by rw [← e, ph_edir_dart], i, hi, ?_⟩
  rw [dart_succ, e, stepL_eq hX htri h]
omit hX htri in
theorem phOn.mem_rhombi {s : R2d × R2d} {Q : Finset R2d} (h : phOn X s Q) : Q ∈ Erdos99.rhombi X := by
  obtain ⟨i, hi, rfl⟩ := h
  exact mem_rhombi_of_leftStep (leftStep_dart hi)
omit hX htri in
theorem ph_leftStep_turn {p q : R2d × R2d} (h : LeftStep X p q) : LeftStep X (p.2, q.2) (p.1, q.1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : q.2 - p.2 = q.1 - p.1 := by
    have : q.2 = q.1 + (p.2 - p.1) := by rw [← h5]; abel
    rw [this]; abel
  refine ⟨?_, h2, h3, h4, h1, ?_, ?_⟩
  · convert h0 using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact e1.symm
  · show 0 < Erdos99.det2 (q.2 - p.2) (p.1 - p.2)
    rw [e1]
    unfold Erdos99.det2 at h6 ⊢
    simp only [PiLp.sub_apply] at h6 ⊢
    linarith
theorem phOn_other {s : R2d × R2d} {Q : Finset R2d} (h : phOn X s Q) : ∃ t, IsStrip X t ∧ phOn X t Q ∧
    |inner ℝ (edir s) (edir t)| < 1 / 2 ∧ ‖edir s‖ = 1 ∧ ‖edir t‖ = 1 ∧
      ∃ a, Q = {a, a + edir s, a + edir t, a + edir s + edir t} := by
  obtain ⟨i, hi, rfl⟩ := h
  have hst := leftStep_dart hi
  have hg := leftStep_geom hX htri hst
  obtain ⟨t, ht, he, hon⟩ := phOn_of_leftStep hX htri (ph_leftStep_turn hst)
  have e1 : (dart X s i).2 - (dart X s i).1 = edir s := dart_sub i
  have e2 : edir t = (dart X s (i + 1)).1 - (dart X s i).1 := by
    rw [he]
    show (dart X s (i + 1)).2 - (dart X s i).2 = _
    have h5 := hst.2.2.2.2.2.1
    have : (dart X s (i + 1)).2 = (dart X s (i + 1)).1 + ((dart X s i).2 - (dart X s i).1) := by rw [← h5]; abel
    rw [this]; abel
  refine ⟨t, ht, ?_, ?_, ?_, ?_, (dart X s i).1, ?_⟩
  · convert hon using 1
    unfold rhomb
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [← e1, e2]; exact hg.2.2.1
  · rw [← e1]; exact hg.1
  · rw [e2]; exact hg.2.1
  · rw [rhomb_eq hst, e1, e2]
omit hX htri in
theorem phOn_edge {t : R2d × R2d} {Q : Finset R2d} (h : phOn X t Q) : ∃ x ∈ Q, ∃ y ∈ Q, y - x = edir t := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨(dart X t i).1, by simp [rhomb], (dart X t i).2, by simp [rhomb], dart_sub i⟩
theorem phOn_flat {s t : R2d × R2d} {Q : Finset R2d} (hs : phOn X s Q) (ht : phOn X t Q) (htn : ‖edir t‖ = 1) {η : ℝ} (hη : 0 ≤ η)
    (h : |inner ℝ (edir s) (edir t)| < 1 / 2 - η) : IsFlat η Q := by
  obtain ⟨s', -, -, h1, h2, h3, a, hQ⟩ := phOn_other hX htri hs
  obtain ⟨x, hx, y, hy, hxy⟩ := phOn_edge ht
  set u := edir s
  set w := edir s'
  set v := edir t
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hww : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h3]; norm_num
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, htn]; norm_num
  have h1' := abs_lt.1 h1
  have hwu : inner ℝ w u = (inner ℝ u w : ℝ) := real_inner_comm _ _
  have key : v = u ∨ v = -u ∨ v = w ∨ v = -w := by
    rw [hQ] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | (left; rw [← hxy]; abel1)
      | (right; left; rw [← hxy]; abel1)
      | (right; right; left; rw [← hxy]; abel1)
      | (right; right; right; rw [← hxy]; abel1)
      | (exfalso
         have h0 : v = 0 := by rw [← hxy]; abel1
         rw [h0, inner_zero_left] at hvv
         exact zero_ne_one hvv)
      | (exfalso
         have h0 : v = u + w := by rw [← hxy]; abel1
         rw [h0, inner_add_left, inner_add_right, inner_add_right, huu, hww, hwu] at hvv
         linarith [h1'.1])
      | (exfalso
         have h0 : v = -(u + w) := by rw [← hxy]; abel1
         rw [h0, inner_neg_neg, inner_add_left, inner_add_right, inner_add_right, huu, hww, hwu] at hvv
         linarith [h1'.1])
      | (exfalso
         have h0 : v = u - w := by rw [← hxy]; abel1
         rw [h0, inner_sub_left, inner_sub_right, inner_sub_right, huu, hww, hwu] at hvv
         linarith [h1'.2])
      | (exfalso
         have h0 : v = w - u := by rw [← hxy]; abel1
         rw [h0, inner_sub_left, inner_sub_right, inner_sub_right, huu, hww, hwu] at hvv
         linarith [h1'.2])
  rcases key with e | e | e | e
  · rw [e, huu, abs_one] at h
    linarith
  · rw [e, inner_neg_right, huu, abs_neg, abs_one] at h
    linarith
  · rw [e] at h
    exact ⟨a, u, w, hQ, h2, h3, h⟩
  · rw [e, inner_neg_right, abs_neg] at h
    exact ⟨a, u, w, hQ, h2, h3, h⟩
theorem ph_rhomb_inj {s : R2d × R2d} {i j : ℕ} (hij : i < j) (hj : j < hopLen X s) :
    rhomb (dart X s i) (dart X s (i + 1)) ≠ rhomb (dart X s j) (dart X s (j + 1)) := by
  intro he
  have hc : ∀ k, cross (s.2 - s.1) (dart X s k).2 = cross (s.2 - s.1) (dart X s k).1 := by
    intro k
    have : (dart X s k).2 = (dart X s k).1 + (s.2 - s.1) := by rw [← dart_sub (X := X) (p := s) k]; abel
    rw [this, cross_add_right, cross_self, add_zero]
  have hm : ∀ k, cross (s.2 - s.1) (mids X s k) = cross (s.2 - s.1) (dart X s k).1 := by
    intro k
    unfold mids midpt
    rw [cross_smul_right, cross_add_right, hc k]
    ring
  have hlt : ∀ k l, k < l → l ≤ hopLen X s → cross (s.2 - s.1) (dart X s k).1 < cross (s.2 - s.1) (dart X s l).1 := by
    intro k l hkl hl
    have h1 := cross_mids_lt hX htri hkl hl
    have h2 : (0 : ℝ) < (l : ℝ) - k := by
      have : (k : ℝ) < l := Nat.cast_lt.2 hkl
      linarith
    have h3 : 0 < ((l : ℝ) - k) * (√3 / 2) := by positivity
    have h4 : mids X s l = mids X s k + (mids X s l - mids X s k) := by abel
    rw [← hm, ← hm, h4, cross_add_right]
    linarith
  have h1 : (dart X s i).1 ∈ rhomb (dart X s j) (dart X s (j + 1)) := by
    rw [← he]; simp [rhomb]
  have h2 := hlt i j hij hj.le
  have h3 := hlt i (j + 1) (by omega) hj
  simp only [rhomb, Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with e | e | e | e
  · rw [e] at h2; exact lt_irrefl _ h2
  · rw [e, hc] at h2; exact lt_irrefl _ h2
  · rw [e, hc] at h3; exact lt_irrefl _ h3
  · rw [e] at h3; exact lt_irrefl _ h3
theorem ph_card_on {s : R2d × R2d} : ((Erdos99.rhombi X).filter (phOn X s)).card = hopLen X s := by
  have e : (Erdos99.rhombi X).filter (phOn X s) =
      (Finset.range (hopLen X s)).image (fun i => rhomb (dart X s i) (dart X s (i + 1))) := by
    ext Q
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, i, hi, rfl⟩
      exact ⟨i, Finset.mem_range.2 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have h : phOn X s (rhomb (dart X s i) (dart X s (i + 1))) := ⟨i, Finset.mem_range.1 hi, rfl⟩
      exact ⟨h.mem_rhombi, h⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
  have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (ph_rhomb_inj hX htri h1 hj')
  · exact h1
  · exact absurd h.symm (ph_rhomb_inj hX htri h1 hi')
theorem ph_card_on_le (T : Finset (R2d × R2d)) (hT : ∀ s ∈ T, IsStrip X s) (Q : Finset R2d) :
    (T.filter (fun s => phOn X s Q)).card ≤ 16 := by
  by_cases hQ : Q ∈ Erdos99.rhombi X
  · have h4 : Q.card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hQ).1).2
    have : ∀ s ∈ T.filter (fun s => phOn X s Q), ∃ i ≤ hopLen X s, dart X s i ∈ Q ×ˢ Q := by
      intro s hs
      obtain ⟨-, i, hi, e⟩ := Finset.mem_filter.1 hs
      refine ⟨i, hi.le, ?_⟩
      rw [e, Finset.mem_product]
      simp [rhomb]
    choose! i hi hm using this
    have h16 : (Q ×ˢ Q).card = 16 := by rw [Finset.card_product, h4]
    rw [← h16]
    refine Finset.card_le_card_of_injOn (fun s => dart X s (i s)) hm ?_
    intro s hs t ht h
    exact ph_strip_unique hX htri (hT s (Finset.mem_filter.1 hs).1) (hT t (Finset.mem_filter.1 ht).1) (hi s hs) (hi t ht) h
  · rw [Finset.filter_eq_empty_iff.2 (fun s _ h => hQ h.mem_rhombi)]
    simp
theorem phOn_near {s : R2d × R2d} (hs : IsStrip X s) {Q : Finset R2d} (h : phOn X s Q) :
    ∃ i < hopLen X s, ∃ v ∈ Q, ‖mids X s i - v‖ ≤ 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i, hi, (dart X s i).1, by simp [rhomb], ?_⟩
  have h1 : ‖edir s‖ = 1 := hs.norm_dir hX htri
  have e : mids X s i - (dart X s i).1 = (1 / 2 : ℝ) • edir s := by
    rw [← ph_edir_dart X s i]
    unfold mids midpt edir
    module
  rw [e, norm_smul, h1]
  norm_num
end
theorem ph_exists_on {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {Q : Finset R2d} (hQ : Q ∈ Erdos99.rhombi (core A)) :
    ∃ s, IsStrip (core A) s ∧ phOn (core A) s Q := by
  have hc := isCell_of_mem_rhombi h hQ
  have hne : (ccwSides Q).Nonempty := by
    rw [← Finset.card_pos, card_ccwSides hc.2.1 hc.three_le]
    have := hc.three_le
    omega
  obtain ⟨p, hp⟩ := hne
  have hs := mem_ccwSides.1 hp
  obtain ⟨q, hq⟩ := exists_leftStep_of_side h hQ hs
  have hs' := isSide_of_leftStep hq
  have e := hc.eq_of_side h (isCell_of_mem_rhombi h (mem_rhombi_of_leftStep hq)) hs hs'
  obtain ⟨s, h1, -, h2⟩ := phOn_of_leftStep (lex_sepCore h) (lex_triCore h) hq
  exact ⟨s, h1, by rw [e]; exact h2⟩
end
end E99Hoop.LargeC
end

section -- E99Hoop.Cut.CountTwo
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem lvl_add_pi (z₀ : R2d) (φ : ℝ) (z : R2d) : lvl z₀ (φ + π) z = -lvl z₀ φ z := by
  rw [lvl, lvl, show φ + π + π / 2 = φ + π / 2 + π by ring, e_add_pi, inner_neg_right]
theorem pos_add_pi (z₀ : R2d) (φ : ℝ) (z : R2d) : pos z₀ (φ + π) z = -pos z₀ φ z := by
  rw [pos, pos, e_add_pi, inner_neg_right]
namespace Cut
variable {Q Q' : Cut} {𝒯 : Finset (Finset R2d)}
structure Faces (Q Q' : Cut) : Prop where
  z₀ : Q'.z₀ = Q.z₀
  φ : Q'.φ = Q.φ + π
  ℓ : Q'.ℓ = Q.ℓ
  σ : Q'.σ = Q.σ
  gap : Q.c + 20 ≤ -Q'.c
theorem Faces.lv (h : Q.Faces Q') (z : R2d) : Q'.lv z = -Q.lv z := by
  change lvl Q'.z₀ Q'.φ z = _
  rw [h.z₀, h.φ, lvl_add_pi]
theorem Faces.ps (h : Q.Faces Q') (z : R2d) : Q'.ps z = -Q.ps z := by
  change pos Q'.z₀ Q'.φ z = _
  rw [h.z₀, h.φ, pos_add_pi]
theorem Faces.symm (h : Q.Faces Q') : ∀ z, |Q'.ps z| = |Q.ps z| := fun z => by rw [h.ps, abs_neg]
theorem Faces.column (h : Q.Faces Q') : Q'.column = Q.column := by
  ext z
  change |Q'.ps z| ≤ Q'.ℓ / 2 ↔ |Q.ps z| ≤ Q.ℓ / 2
  rw [h.symm, h.ℓ]
theorem mem_other {T : Finset R2d} (hT : T ∈ Q.up 𝒯) (hcol : Q'.column = Q.column) (hlv : ∀ z, Q'.lv z = -Q.lv z)
    (hgap : Q.c + 20 ≤ -Q'.c) {z : R2d} (hz : z ∈ hull T) (h : Q.lv z ≤ Q.c + 6) : T ∈ Q'.up 𝒯 := by
  obtain ⟨hT1, hA, hc, t, ht, -⟩ := mem_up.1 hT
  refine mem_up.2 ⟨hT1, hA, by rwa [hcol], t, ht, Or.inl ?_⟩
  have h1 := lv_sub_le (Q := Q) t z
  have h2 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 ht)) hz
  rw [hlv]
  linarith
end Cut
open Classical in
theorem IsCut.count_two : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (Q Q' : Cut) (E E' : ℝ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    1 ≤ Q.ℓ → 0 ≤ Q.σ → Q.σ ≤ 1 / 100 → Q.Faces Q' → IsCut Y 𝒯 Q E → IsCut Y 𝒯 Q' E' →
    CleanOn 𝒯 {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} →
    ∀ d : R2d, Q.Skew d → Q'.Skew d → GenDir Y d →
      (volume ({z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (Q.lowD d ∪ Q'.lowD d))).toReal
        - √3 / 2 * ({p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p} : Finset R2d).card
      ≤ ∑ T ∈ Q.up 𝒯 ∩ Q'.up 𝒯, exF T + C * (E + E' + (-Q'.c - Q.c) + 1) := by
  refine ⟨100, by norm_num, ?_⟩
  intro Y 𝒯 Q Q' E E' hs hD hℓ hσ0 hσ hf hQ hQ' hcl d hsk hsk' hgen
  have hgap := hf.gap
  set 𝒮 := Q.up 𝒯 ∩ Q'.up 𝒯 with h𝒮
  have hsubT : 𝒮 ⊆ 𝒯 := Finset.inter_subset_left.trans Cut.up_subset
  set V : Finset R2d := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p} with hV
  set W : Finset R2d := {p ∈ Y | Q.ℓ / 2 ≤ |Q.ps p| ∧ |Q.ps p| ≤ Q.ℓ / 2 + 2 ∧ Q.Above p ∧ Q'.Above p} with hW
  set U : Set R2d := ⋃ T ∈ 𝒮, hull T with hU
  set L := Q.lowD d with hL
  set L' := Q'.lowD d with hL'
  have hE : 0 ≤ E := ENNReal.toReal_nonneg.trans hQ.below
  have hE' : 0 ≤ E' := ENNReal.toReal_nonneg.trans hQ'.below
  have hLm : MeasurableSet L := Cut.measurableSet_lowD d
  have hLm' : MeasurableSet L' := Cut.measurableSet_lowD d
  have hσ' : Q'.σ ≤ 1 / 100 := by rw [hf.σ]; exact hσ
  have hUY : U ⊆ hull Y := Set.iUnion₂_subset fun T hT => convexHull_mono (by exact_mod_cast (hD.triple T (hsubT hT)).1)
  have hUfin : volume U ≠ ⊤ := ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono hUY)
  have hlow : Q.upSet 𝒯 ∩ L ⊆ U ∩ L := by
    rintro z ⟨hz, hzL⟩
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    refine ⟨Set.mem_biUnion (Finset.mem_inter.2 ⟨hT, Cut.mem_other hT hf.column hf.lv hgap hzT ?_⟩) hzT, hzL⟩
    linarith [Cut.lv_le_of_mem_lowD hzL]
  have hlv' : ∀ z, Q.lv z = -Q'.lv z := fun z => by rw [hf.lv, neg_neg]
  have hlow' : Q'.upSet 𝒯 ∩ L' ⊆ U ∩ L' := by
    rintro z ⟨hz, hzL⟩
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    refine ⟨Set.mem_biUnion (Finset.mem_inter.2 ⟨Cut.mem_other hT hf.column.symm hlv' (by linarith) hzT ?_, hT⟩) hzT, hzL⟩
    linarith [Cut.lv_le_of_mem_lowD hzL]
  have hLL : Disjoint (U ∩ L) (U ∩ L') := by
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have h3 := Cut.lv_le_of_mem_lowD h1.2
    have h4 := Cut.lv_le_of_mem_lowD h2.2
    rw [hf.lv] at h4
    linarith
  have hWc : (W.card : ℝ) ≤ 14 * (2 * (-Q'.c + 1 / 100 - (Q.c - 1 / 100)) + 3) := by
    refine Cut.ends_card (Q := Q) (hs.mono (by exact_mod_cast Finset.filter_subset _ _)) (by linarith) fun z hz => ?_
    obtain ⟨hzY, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hz
    have h5 := h4.lv_gt hσ'
    rw [hf.lv] at h5
    exact ⟨h1, h2, (h3.lv_gt hσ).le, by linarith⟩
  obtain ⟨P, hP⟩ : ∃ P : R2d → Prop, ∀ v, P v ↔ Q.Above v ∧ Q'.Above v := ⟨_, fun _ => Iff.rfl⟩
  have hcount := hD.ent_card_le (d := d) hsubT P (V := V) (W := W) (F := ∅) (fun T hT v hv hva => by
      obtain ⟨hT1, hA, hc, -⟩ := Cut.mem_up.1 (Finset.mem_inter.1 hT).1
      have hvY := (hD.triple T hT1).1 hv
      rcases le_total |Q.ps v| (Q.ℓ / 2) with h1 | h1
      · exact Or.inl (Finset.mem_filter.2 ⟨hvY, h1, (hP v).1 hva⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hvY, h1, Cut.ps_corner hA (hD.triple T hT1).2.1 hc hv, (hP v).1 hva⟩))
    (Finset.empty_subset _) (fun v hv => absurd hv (Finset.notMem_empty v))
  have hsum := hD.sum_exF_eq hsubT hgen P
  have hent := hQ.entries d hsk hgen
  have hent' := hQ'.entries d hsk' hgen
  have hsplit : ∀ d' : R2d, (((IsDelaunay.ent Y 𝒮 d').filter fun v => ¬ P v).card : ℝ) ≤
      ((IsDelaunay.ent Y (Q.up 𝒯) d').filter fun v => ¬ Q.Above v).card + ((IsDelaunay.ent Y (Q'.up 𝒯) d').filter fun v => ¬ Q'.Above v).card := by
    intro d'
    have h1 : ((IsDelaunay.ent Y 𝒮 d').filter fun v => ¬ P v) ⊆
        ((IsDelaunay.ent Y (Q.up 𝒯) d').filter fun v => ¬ Q.Above v) ∪ ((IsDelaunay.ent Y (Q'.up 𝒯) d').filter fun v => ¬ Q'.Above v) := by
      intro v hv
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      obtain ⟨hvY, T, hT, hTv⟩ := IsDelaunay.mem_ent.1 h1
      obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
      by_cases h3 : Q.Above v
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨IsDelaunay.mem_ent.2 ⟨hvY, T, hT2, hTv⟩, fun h4 => h2 ((hP v).2 ⟨h3, h4⟩)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨IsDelaunay.mem_ent.2 ⟨hvY, T, hT1, hTv⟩, h3⟩)
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  set N : Set R2d := {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c} with hN
  set S : Set R2d := {z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri) with hS
  set S' : Set R2d := {z ∈ Q'.column | Q'.c - 10 ≤ Q'.lv z ∧ Q'.lv z ≤ Q'.c + 5} \ (Q'.upSet 𝒯 ∪ Q'.lowTri) with hS'
  have hNv : volume N ≤ ENNReal.ofReal (4 * (-Q'.c - Q.c)) := Cut.ends_area (by linarith)
  have hNfin : volume N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNv
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top (Cut.volume_strip_ne_top _ _) (measure_mono Set.sdiff_subset)
  have hSfin' : volume S' ≠ ⊤ := ne_top_of_le_ne_top (Cut.volume_strip_ne_top _ _) (measure_mono Set.sdiff_subset)
  have hsub : {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (L ∪ L') ⊆ (U \ (L ∪ L')) ∪ ((S ∪ S') ∪ N) := by
    rintro z ⟨⟨h1, h2, h2'⟩, hzL⟩
    by_cases hzU : z ∈ U
    · exact Or.inl ⟨hzU, hzL⟩
    refine Or.inr ?_
    rcases le_or_gt (Q.lv z) (Q.c + 5) with h3 | h3
    · refine Or.inl (Or.inl ⟨⟨h1, h2, h3⟩, ?_⟩)
      rintro (h4 | h4)
      · obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 h4
        exact hzU (Set.mem_biUnion (Finset.mem_inter.2 ⟨hT, Cut.mem_other hT hf.column hf.lv hgap hzT (by linarith)⟩) hzT)
      · exact hzL (Or.inl (Cut.lowTri_subset_lowD hsk h4))
    rcases le_or_gt (-Q'.c - 5) (Q.lv z) with h3' | h3'
    · refine Or.inl (Or.inr ⟨⟨by rw [hf.column]; exact h1, by rw [hf.lv]; linarith, by rw [hf.lv]; linarith⟩, ?_⟩)
      rintro (h4 | h4)
      · obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 h4
        exact hzU (Set.mem_biUnion (Finset.mem_inter.2
          ⟨Cut.mem_other hT hf.column.symm hlv' (by linarith) hzT (by rw [hf.lv]; linarith), hT⟩) hzT)
      · exact hzL (Or.inr (Cut.lowTri_subset_lowD hsk' h4))
    refine Or.inr ?_
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (hcl.2 ⟨h1, h2, h2'⟩)
    have hA := hcl.1 T hT ⟨z, hzT, h1, h2, h2'⟩
    have h3T := (hD.triple T hT).2.1
    have hc : centroid T ∉ Q.column := by
      intro hc
      obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
      have h4 := Cut.lv_sub_le (Q := Q) z t
      have h5 := hA.dist_le_two_of_mem hzT ht'
      have h6 := Cut.lv_sub_le (Q := Q) t z
      have h7 := hA.dist_le_two_of_mem ht' hzT
      refine hzU (Set.mem_biUnion (Finset.mem_inter.2 ⟨Cut.mem_up.2 ⟨hT, hA, hc, t, ht, Or.inl (by linarith)⟩,
        Cut.mem_up.2 ⟨hT, hA, by rwa [hf.column], t, ht, Or.inl ?_⟩⟩) hzT)
      rw [hf.lv]
      linarith
    exact ⟨(Cut.far_end hA h3T hc hzT h1).1, h1, by linarith, by linarith⟩
  have ha1 : volume.real ({z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (L ∪ L')) ≤
      volume.real (U \ (L ∪ L')) + ((volume.real S + volume.real S') + volume.real N) := by
    refine (measureReal_mono hsub ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))))
    exact measure_union_ne_top (ne_top_of_le_ne_top hUfin (measure_mono Set.sdiff_subset))
      (measure_union_ne_top (measure_union_ne_top hSfin hSfin') hNfin)
  have ha2 : volume.real (U ∩ (L ∪ L')) + volume.real (U \ (L ∪ L')) = volume.real U :=
    measureReal_inter_add_sdiff (μ := volume) (s := U) (hLm.union hLm') hUfin
  have ha5 : volume.real (U ∩ (L ∪ L')) = volume.real (U ∩ L) + volume.real (U ∩ L') := by
    have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun T _ => (T.finite_toSet.isClosed_convexHull ℝ).measurableSet
    rw [Set.inter_union_distrib_left]
    exact measureReal_union hLL (hUm.inter hLm') (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
      (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
  have ha6 : volume.real (Q.upSet 𝒯 ∩ L) ≤ volume.real (U ∩ L) :=
    measureReal_mono hlow (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
  have ha7 : volume.real (Q'.upSet 𝒯 ∩ L') ≤ volume.real (U ∩ L') :=
    measureReal_mono hlow' (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
  have ha3 : volume.real S ≤ E := hQ.cover
  have ha3' : volume.real S' ≤ E' := hQ'.cover
  have ha4 : volume.real N ≤ 4 * (-Q'.c - Q.c) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hW2 : √3 / 2 * W.card ≤ W.card := by
    have : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    nlinarith
  have hc2 := mul_le_mul_of_nonneg_left hcount (show 0 ≤ √3 / 4 by positivity)
  rw [Finset.card_empty, Nat.cast_zero, add_zero] at hc2
  have hc3 := mul_le_mul_of_nonneg_left (add_le_add (hsplit d) (hsplit (-d))) (show 0 ≤ √3 / 4 by positivity)
  rw [hsum]
  change volume.real _ - _ ≤ volume.real U - _ - _ + _
  change _ ≤ volume.real (Q.upSet 𝒯 ∩ L) + E at hent
  change _ ≤ volume.real (Q'.upSet 𝒯 ∩ L') + E' at hent'
  linarith
end
end E99Hoop
end

section -- E99Hoop.Cut.Perturb
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem ori_close {s s' p q z : R2d} {σ : ℝ} (hσ : σ ≤ 1 / 100) (h1 : dist s s' = 1) (hp : dist p s ≤ σ) (hq : dist q s' ≤ σ)
    (hz : dist z s ≤ 3) : |ori p q z - ori s s' z| ≤ 8 * σ := by
  have h0 : 0 ≤ σ := dist_nonneg.trans hp
  have e1 : ori p q z - ori s s' z = cross ((q - s') - (p - s)) (z - p) - cross (s' - s) (p - s) := by
    simp only [ori, cross, PiLp.sub_apply]
    ring
  rw [e1]
  have k1 : ‖(q - s') - (p - s)‖ ≤ 2 * σ := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have k2 : ‖z - p‖ ≤ 3 + 1 / 100 := by
    rw [← dist_eq_norm]
    have := dist_triangle_right z p s
    linarith
  have k3 : ‖s' - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, h1]
  have k4 : ‖p - s‖ ≤ σ := by rwa [← dist_eq_norm]
  have k5 := abs_cross_le ((q - s') - (p - s)) (z - p)
  have k6 := abs_cross_le (s' - s) (p - s)
  have k7 : ‖(q - s') - (p - s)‖ * ‖z - p‖ ≤ 2 * σ * (3 + 1 / 100) := mul_le_mul k1 k2 (norm_nonneg _) (by linarith)
  rw [k3, one_mul] at k6
  have k8 := abs_sub (cross ((q - s') - (p - s)) (z - p)) (cross (s' - s) (p - s))
  linarith
def sideStrip (s : R2d) (φ σ : ℝ) : Set R2d := {z | (-3 ≤ pos s φ z ∧ pos s φ z ≤ 3) ∧ -(8 * σ) ≤ lvl s φ z ∧ lvl s φ z ≤ 8 * σ}
theorem volume_sideStrip (s : R2d) (φ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) : volume (sideStrip s φ σ) = ENNReal.ofReal (96 * σ) := by
  rw [sideStrip, rect_area _ _ (by norm_num) (by linarith)]
  congr 1
  ring
theorem lvl_self_eq (s : R2d) (φ : ℝ) (z : R2d) : lvl s φ z = ori s (s + e φ) z := by
  rw [lvl, ori, add_sub_cancel_left, ← J_e, real_inner_comm, inner_J_left]
theorem mem_sideStrip {s p q z : R2d} {φ σ : ℝ} (hσ : σ ≤ 1 / 100) (hp : dist p s ≤ σ) (hq : dist q (s + e φ) ≤ σ) (hz : dist z s ≤ 3)
    (h : (0 ≤ ori s (s + e φ) z ∧ ori p q z < 0) ∨ (ori s (s + e φ) z < 0 ∧ 0 ≤ ori p q z)) : z ∈ sideStrip s φ σ := by
  have h1 := abs_le.1 (ori_close hσ (by rw [dist_self_add_right, norm_e]) hp hq hz)
  have h2 := abs_le.1 ((abs_pos_sub_le s φ z s).trans hz)
  have h3 : pos s φ s = 0 := by rw [pos, sub_self, inner_zero_left]
  rw [h3, sub_zero] at h2
  refine ⟨h2, ?_⟩
  rw [lvl_self_eq]
  rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
  · exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
theorem nbr_succ_eq (θ : ℝ) (a : R2d) (k : ℕ) : nbr θ a (k + 1) = nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3)) := by
  rw [nbr, nbr, e_step]
  abel
theorem nbr_back (θ : ℝ) (a : R2d) (k : ℕ) : a = nbr θ a (k + 1) + e (θ + (k + 1 + 3 : ℕ) * (π / 3)) := by
  rw [nbr, e_opp]
  abel
def triStrips (θ : ℝ) (a : R2d) (k : ℕ) (σ : ℝ) : Set R2d :=
  sideStrip a (θ + k * (π / 3)) σ ∪ (sideStrip (nbr θ a k) (θ + (k + 2 : ℕ) * (π / 3)) σ ∪
    sideStrip (nbr θ a (k + 1)) (θ + (k + 1 + 3 : ℕ) * (π / 3)) σ)
theorem volume_triStrips (θ : ℝ) (a : R2d) (k : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) : volume (triStrips θ a k σ) ≤ ENNReal.ofReal (288 * σ) := by
  refine (measure_union_le _ _).trans ((add_le_add_right (measure_union_le _ _) _).trans ?_)
  rw [volume_sideStrip _ _ hσ, volume_sideStrip _ _ hσ, volume_sideStrip _ _ hσ, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem diff_subset_strips {θ σ : ℝ} {a p q r : R2d} {k : ℕ} (hσ : σ ≤ 1 / 100) (hp : dist p a ≤ σ) (hq : dist q (nbr θ a k) ≤ σ)
    (hr : dist r (nbr θ a (k + 1)) ≤ σ) (ho : 0 < ori p q r) :
    utri θ a k \ convexHull ℝ {p, q, r} ⊆ triStrips θ a k σ ∧ convexHull ℝ {p, q, r} \ utri θ a k ⊆ triStrips θ a k σ := by
  have n1 := dist_nbr θ a k
  have n2 := dist_nbr θ a (k + 1)
  have hq' : dist q (a + e (θ + k * (π / 3))) ≤ σ := hq
  have hr' : dist r (nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3))) ≤ σ := nbr_succ_eq θ a k ▸ hr
  have hp' : dist p (nbr θ a (k + 1) + e (θ + (k + 1 + 3 : ℕ) * (π / 3))) ≤ σ := nbr_back θ a k ▸ hp
  have hutri : ∀ z, z ∈ utri θ a k ↔ 0 ≤ ori a (a + e (θ + k * (π / 3))) z ∧
      0 ≤ ori (nbr θ a k) (nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3))) z ∧
      0 ≤ ori (nbr θ a (k + 1)) (nbr θ a (k + 1) + e (θ + (k + 1 + 3 : ℕ) * (π / 3))) z := by
    intro z
    rw [utri, mem_convexHull_tri (ori_utri_pos θ a k), ← nbr_succ_eq, ← nbr_back]
    rfl
  have far : ∀ z, dist z a ≤ 1 + 1 / 100 → dist z a ≤ 3 ∧ dist z (nbr θ a k) ≤ 3 ∧ dist z (nbr θ a (k + 1)) ≤ 3 := by
    intro z hz
    have t1 := dist_triangle_right z (nbr θ a k) a
    have t2 := dist_triangle_right z (nbr θ a (k + 1)) a
    exact ⟨by linarith, by linarith, by linarith⟩
  constructor
  · rintro z ⟨hz, hn⟩
    obtain ⟨f1, f2, f3⟩ := far z (by linarith [dist_le_of_mem_utri hz])
    obtain ⟨u1, u2, u3⟩ := (hutri z).1 hz
    rw [mem_convexHull_tri ho] at hn
    by_cases c1 : 0 ≤ ori p q z
    · by_cases c2 : 0 ≤ ori q r z
      · have c3 : ori r p z < 0 := not_le.1 fun c3 => hn ⟨c1, c2, c3⟩
        exact Or.inr (Or.inr (mem_sideStrip hσ hr hp' f3 (Or.inl ⟨u3, c3⟩)))
      · exact Or.inr (Or.inl (mem_sideStrip hσ hq hr' f2 (Or.inl ⟨u2, not_le.1 c2⟩)))
    · exact Or.inl (mem_sideStrip hσ hp hq' f1 (Or.inl ⟨u1, not_le.1 c1⟩))
  · rintro z ⟨hz, hn⟩
    have hball : convexHull ℝ {p, q, r} ⊆ Metric.closedBall a (1 + 1 / 100) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro x (rfl | rfl | rfl)
      · exact Metric.mem_closedBall.2 (by linarith)
      · exact Metric.mem_closedBall.2 (by linarith [dist_triangle x (nbr θ a k) a])
      · exact Metric.mem_closedBall.2 (by linarith [dist_triangle x (nbr θ a (k + 1)) a])
    obtain ⟨f1, f2, f3⟩ := far z (Metric.mem_closedBall.1 (hball hz))
    obtain ⟨u1, u2, u3⟩ := (mem_convexHull_tri ho).1 hz
    rw [hutri] at hn
    by_cases c1 : 0 ≤ ori a (a + e (θ + k * (π / 3))) z
    · by_cases c2 : 0 ≤ ori (nbr θ a k) (nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3))) z
      · have c3 := not_le.1 fun c3 => hn ⟨c1, c2, c3⟩
        exact Or.inr (Or.inr (mem_sideStrip hσ hr hp' f3 (Or.inr ⟨c3, u3⟩)))
      · exact Or.inr (Or.inl (mem_sideStrip hσ hq hr' f2 (Or.inr ⟨not_le.1 c2, u2⟩)))
    · exact Or.inl (mem_sideStrip hσ hp hq' f1 (Or.inr ⟨not_le.1 c1, u1⟩))
theorem TriOf.hull_eq {T : Finset R2d} {p q r : R2d} (h : TriOf T p q r) : hull T = convexHull ℝ {p, q, r} := by rw [hull, h.1]
theorem perturb_diff_le {T : Finset R2d} {θ σ : ℝ} {a p q r : R2d} {k : ℕ} (hσ : σ ≤ 1 / 100) (hT : TriOf T p q r) (hp : dist p a ≤ σ)
    (hq : dist q (nbr θ a k) ≤ σ) (hr : dist r (nbr θ a (k + 1)) ≤ σ) : volume (hull T \ utri θ a k) ≤ ENNReal.ofReal (288 * σ) := by
  rw [hT.hull_eq]
  exact (measure_mono (diff_subset_strips hσ hp hq hr hT.2).2).trans (volume_triStrips θ a k (dist_nonneg.trans hp))
theorem perturb_diff_le' {T : Finset R2d} {θ σ : ℝ} {a p q r : R2d} {k : ℕ} (hσ : σ ≤ 1 / 100) (hT : TriOf T p q r) (hp : dist p a ≤ σ)
    (hq : dist q (nbr θ a k) ≤ σ) (hr : dist r (nbr θ a (k + 1)) ≤ σ) : volume (utri θ a k \ hull T) ≤ ENNReal.ofReal (288 * σ) := by
  rw [hT.hull_eq]
  exact (measure_mono (diff_subset_strips hσ hp hq hr hT.2).1).trans (volume_triStrips θ a k (dist_nonneg.trans hp))
theorem volume_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set R2d) {x : ℝ} (_ : 0 ≤ x)
    (h : ∀ i ∈ s, volume (f i) ≤ ENNReal.ofReal x) : volume (⋃ i ∈ s, f i) ≤ ENNReal.ofReal (s.card * x) := by
  refine (measure_biUnion_finset_le s f).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
theorem volume_near_le (B : Finset R2d) : volume {z : R2d | ∃ b ∈ B, dist z b ≤ 4} ≤ ENNReal.ofReal (B.card * 51) := by
  have h1 : {z : R2d | ∃ b ∈ B, dist z b ≤ 4} = ⋃ b ∈ B, Metric.closedBall b 4 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Metric.mem_closedBall]
  rw [h1]
  refine volume_biUnion_le B _ (by norm_num) fun b _ => ?_
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_d2])
theorem IsDelaunay.card_le_two_mul {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {V : Finset R2d}
    (hV : ∀ T ∈ 𝒮, ∀ t ∈ T, t ∈ V) : (𝒮.card : ℝ) ≤ 2 * V.card := by
  obtain ⟨d, -, hd⟩ := exists_genDir Y isOpen_univ Set.univ_nonempty
  have h1 := h.card_le_local h𝒮 hd (V := V) (W₁ := ∅) (W₂ := ∅) (fun T hT v hv => Or.inl (hV T hT v hv.mem))
    (fun T hT v hv => Or.inl (hV T hT v hv.mem))
  simp only [Finset.card_empty, add_zero] at h1
  exact_mod_cast h1
namespace Cut
variable {Q : Cut} {Y B : Finset R2d} {𝒯 : Finset (Finset R2d)}
theorem GoodLevel.near' (h : Q.GoodLevel Y 𝒯 B) {y : R2d} (hy : y ∈ Y) (h1 : |Q.lv y - Q.c| ≤ 12) (h2 : |Q.ps y| ≤ Q.ℓ / 2 + 3) :
    (∃ a, Q.Good Y 𝒯 a ∧ dist y a ≤ Q.σ) ∨ ∃ b ∈ B, dist y b ≤ 2 := by
  have key : ∀ x ∈ Q.lat, dist y x ≤ 1 → x ∉ B → Q.Good Y 𝒯 x := by
    intro x hx hd hB
    have k1 := abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ x y)
    have k2 := abs_ps_le (Q := Q) x y
    rw [dist_comm] at k1 k2
    have k3 := abs_le.1 h1
    refine h.good x hx (abs_le.2 ?_) (by linarith) hB
    constructor
    · linarith [k1.1, k3.1]
    · linarith [k1.2, k3.2]
  obtain ⟨s, hs, hd⟩ := unitLattice_cover Q.θ Q.o y
  by_cases hsB : s ∈ B
  · exact Or.inr ⟨s, hsB, by linarith⟩
  have hgs := key s hs hd hsB
  obtain ⟨x, hx, hdx⟩ := hgs.mat.site y hy (by linarith)
  rw [unitLattice_eq_of_mem hgs.site] at hx
  have hσ := h.σ1
  by_cases hxB : x ∈ B
  · exact Or.inr ⟨x, hxB, by linarith⟩
  · exact Or.inl ⟨x, key x hx (by linarith) hxB, hdx⟩
def Close (Q : Cut) (T : Finset R2d) (a : R2d) (k : ℕ) : Prop :=
  a ∈ Q.lat ∧ ∃ p q r, TriOf T p q r ∧ dist p a ≤ Q.σ ∧ dist q (nbr Q.θ a k) ≤ Q.σ ∧ dist r (nbr Q.θ a (k + 1)) ≤ Q.σ
theorem GoodLevel.tri_near (h : Q.GoodLevel Y 𝒯 B) {T : Finset R2d} (hT : T ∈ 𝒯) {t : R2d} (ht : t ∈ T) (h1 : |Q.lv t - Q.c| ≤ 12)
    (h2 : |Q.ps t| ≤ Q.ℓ / 2 + 3) : (∃ a k, Q.Close T a k) ∨ ∃ b ∈ B, dist t b ≤ 2 := by
  rcases h.near' ((h.del.triple T hT).1 ht) h1 h2 with ⟨a, ha, hd⟩ | hb
  · obtain ⟨-, k, -, p, q, h3, h4, h5⟩ := ha.tri h.del hd hT ht
    exact Or.inl ⟨a, k, ha.site, t, p, q, h3, hd, h4, h5⟩
  · exact Or.inr hb
theorem Close.above {T : Finset R2d} {a : R2d} {k : ℕ} (h : Q.Close T a k) (hσ : Q.σ ≤ 1 / 100) :
    (∃ t ∈ T, Q.Above t) ↔ ¬ (Q.lv a ≤ Q.c ∧ Q.lv (nbr Q.θ a k) ≤ Q.c ∧ Q.lv (nbr Q.θ a (k + 1)) ≤ Q.c) := by
  obtain ⟨ha, p, q, r, hT, h1, h2, h3⟩ := h
  have k1 := above_iff hσ ha h1
  have k2 := above_iff hσ (lat_nbr ha k) h2
  have k3 := above_iff hσ (lat_nbr ha (k + 1)) h3
  constructor
  · rintro ⟨t, ht, hA⟩ ⟨l1, l2, l3⟩
    rcases hT.mem_iff.1 ht with rfl | rfl | rfl
    · exact absurd (k1.1 hA) (not_lt.2 l1)
    · exact absurd (k2.1 hA) (not_lt.2 l2)
    · exact absurd (k3.1 hA) (not_lt.2 l3)
  · intro hn
    by_contra hcon
    push Not at hcon
    exact hn ⟨not_lt.1 fun hlt => hcon p hT.ha (k1.2 hlt), not_lt.1 fun hlt => hcon q hT.hb (k2.2 hlt),
      not_lt.1 fun hlt => hcon r hT.hc (k3.2 hlt)⟩
theorem Close.diff_le {T : Finset R2d} {a : R2d} {k : ℕ} (h : Q.Close T a k) (hσ : Q.σ ≤ 1 / 100) :
    volume (hull T \ utri Q.θ a k) ≤ ENNReal.ofReal (288 * Q.σ) := by
  obtain ⟨-, p, q, r, hT, h1, h2, h3⟩ := h
  exact perturb_diff_le hσ hT h1 h2 h3
end Cut
end
end E99Hoop
end

section -- E99Hoop.Exchange.MoveGeom
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
namespace Mv
theorem inner_frame (φ : ℝ) (a b : R2d) :
    inner ℝ a b = inner ℝ a (e φ) * inner ℝ b (e φ) + inner ℝ a (e (φ + π / 2)) * inner ℝ b (e (φ + π / 2)) := by
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (-(a 0 * b 0 + a 1 * b 1)) * Real.sin_sq_add_cos_sq φ
theorem inner_e_perp (φ : ℝ) : (inner ℝ (e φ) (e (φ + π / 2)) : ℝ) = 0 := by
  rw [inner_e_e, show φ - (φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
theorem inner_e_perp' (φ : ℝ) : (inner ℝ (e (φ + π / 2)) (e φ) : ℝ) = 0 := by
  rw [real_inner_comm, inner_e_perp]
theorem inner_e_self (φ : ℝ) : (inner ℝ (e φ) (e φ) : ℝ) = 1 := by
  rw [inner_e_e, sub_self, Real.cos_zero]
section Rim
variable {H : Set R2d} {o : R2d} {φ R E : ℝ}
theorem inner_pos (z : R2d) : (inner ℝ (z - o) (e φ) : ℝ) = pos (o + R • e (φ + π / 2)) φ z := by
  rw [pos, show z - o = (z - (o + R • e (φ + π / 2))) + R • e (φ + π / 2) by abel, inner_add_left, real_inner_smul_left, inner_e_perp', mul_zero, add_zero]
theorem inner_lvl (z : R2d) : (inner ℝ (z - o) (e (φ + π / 2)) : ℝ) = R + lvl (o + R • e (φ + π / 2)) φ z := by
  rw [lvl, show z - o = (z - (o + R • e (φ + π / 2))) + R • e (φ + π / 2) by abel, inner_add_left, real_inner_smul_left, inner_e_self, mul_one, add_comm]
theorem dist_sq_frame (z : R2d) :
    dist z o ^ 2 = pos (o + R • e (φ + π / 2)) φ z ^ 2 + (R + lvl (o + R • e (φ + π / 2)) φ z) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_frame φ, inner_pos (R := R), inner_lvl (R := R)]
  ring
theorem lvl_le {z : R2d} (h : dist z o ≤ R + E) : lvl (o + R • e (φ + π / 2)) φ z ≤ E := by
  have h1 := dist_sq_frame (R := R) (φ := φ) (o := o) z
  have h2 : (R + lvl (o + R • e (φ + π / 2)) φ z) ^ 2 ≤ dist z o ^ 2 := by
    rw [h1]
    linarith [sq_nonneg (pos (o + R • e (φ + π / 2)) φ z)]
  have h3 := abs_le_of_sq_le_sq h2 dist_nonneg
  linarith [(abs_le.1 h3).2]
theorem lvl_ge {z : R2d} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hR : 0 < R) (hE : E ≤ R / 2) (h : R - E ≤ dist z o)
    (hp : |pos (o + R • e (φ + π / 2)) φ z| ≤ R * ρ) (hl : -R ≤ lvl (o + R • e (φ + π / 2)) φ z) : -(E + 2 * R * ρ ^ 2) ≤ lvl (o + R • e (φ + π / 2)) φ z := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := dist_sq_frame (R := R) (φ := φ) (o := o) z
  set P := pos (o + R • e (φ + π / 2)) φ z
  set L := lvl (o + R • e (φ + π / 2)) φ z
  have h2 : P ^ 2 ≤ (R * ρ) ^ 2 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  have h3 : (R - E) ^ 2 ≤ dist z o ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  have h4 : (R + L) ^ 2 ≤ (R - E - 2 * R * ρ ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h7 : R + L < R - E - 2 * R * ρ ^ 2 := by linarith
  have h8 : 0 < R - E - 2 * R * ρ ^ 2 := by linarith
  rcases hρ.eq_or_lt with h0 | h0
  · have h9 : (R + L) ^ 2 < (R - E - 2 * R * ρ ^ 2) ^ 2 := pow_lt_pow_left₀ h7 (by linarith) two_ne_zero
    rw [← h0] at h2 h9
    nlinarith
  · have h5 : 0 < R ^ 2 * ρ ^ 2 := by positivity
    have h6 : ρ ^ 2 ≤ 1 / 4 := by nlinarith
    have h10 : R ^ 2 * ρ ^ 2 * ρ ^ 2 ≤ R ^ 2 * ρ ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h6 h5.le
    have h11 : R / 2 * (R * ρ ^ 2) ≤ (R - E) * (R * ρ ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h12 : (R - E) ^ 2 ≤ (R * ρ) ^ 2 + (R - E - 2 * R * ρ ^ 2) ^ 2 := by linarith
    nlinarith
theorem shift_mem (hH : Convex ℝ H) (hin : Metric.closedBall o (R - E) ⊆ H) (hout : ∀ z ∈ H, dist z o ≤ R + E) {S δ ρ : ℝ} (hS : 0 ≤ S) (hδ : 0 < δ)
    (hρS : ρ * (S + 1) ≤ δ / 8) (hR : 0 < R) (hE0 : 0 ≤ E) (hE : 300 * (S + 2) ^ 2 * E ≤ δ ^ 2 * R) (hER : E ≤ R) (hR1 : 8 * (S + 2) ^ 2 ≤ δ * R) {z u : R2d} (hz : z ∈ H)
    (hp : |pos (o + R • e (φ + π / 2)) φ z| ≤ R * ρ) (hl : -(R / 2) ≤ lvl (o + R • e (φ + π / 2)) φ z)
    (hu0 : |inner ℝ u (e φ)| ≤ S + 1) (hu1 : inner ℝ u (e (φ + π / 2)) ≤ -(δ / 2)) (hu : ‖u‖ ≤ S + 2) : z + u ∈ interior H := by
  set K := 8 * (S + 2) ^ 2 / δ with hK
  have hS2 : 0 < (S + 2) ^ 2 := by positivity
  have hK0 : 0 < K := by positivity
  have hKR : K ≤ R := (div_le_iff₀ hδ).2 (by linarith)
  set s := K / R with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hR).2 hKR
  set c := R / K with hc
  have hc0 : 0 < c := by positivity
  have hsc : s * c = 1 := by
    rw [hs, hc]
    field_simp
  have hcS : c * (S + 2) ^ 2 = R * δ / 8 := by
    rw [hc, hK]
    field_simp
  set q := z + c • u with hq
  have hX : (inner ℝ (z - o) u : ℝ) ≤ -(R * δ / 8) := by
    rw [inner_frame φ, inner_pos (R := R), inner_lvl (R := R)]
    set P := pos (o + R • e (φ + π / 2)) φ z
    set L := lvl (o + R • e (φ + π / 2)) φ z
    have h1 : P * inner ℝ u (e φ) ≤ R * ρ * (S + 1) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hp hu0 (abs_nonneg _) ((abs_nonneg _).trans hp)
    have h2 : (R + L) * inner ℝ u (e (φ + π / 2)) ≤ (R + L) * -(δ / 2) := mul_le_mul_of_nonneg_left hu1 (by linarith)
    have h3 : R / 2 * (δ / 2) ≤ (R + L) * (δ / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : R * (ρ * (S + 1)) ≤ R * (δ / 8) := mul_le_mul_of_nonneg_left hρS hR.le
    linarith
  have hqo : dist q o < R - E := by
    have h0 : 0 ≤ R - E := by linarith
    refine lt_of_pow_lt_pow_left₀ 2 h0 ?_
    have e1 : q - o = (z - o) + c • u := by
      rw [hq]
      abel
    rw [dist_eq_norm, e1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, mul_pow]
    have h1 : ‖z - o‖ ^ 2 ≤ (R + E) ^ 2 := by
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hout z hz) 2
    have h2 : ‖u‖ ^ 2 ≤ (S + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h3 : c ^ 2 * ‖u‖ ^ 2 ≤ c * (R * δ / 8) := by
      rw [← hcS, sq c, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc0.le) hc0.le
    have h4 : c * inner ℝ (z - o) u ≤ c * -(R * δ / 8) := mul_le_mul_of_nonneg_left hX hc0.le
    have h5 : 4 * R * E < c * (R * δ / 8) := by
      have h6 : c * (S + 2) ^ 2 * (R * δ / 8) = (R * δ / 8) * (R * δ / 8) := by rw [hcS]
      have h7 : 4 * R * E * (S + 2) ^ 2 < c * (R * δ / 8) * (S + 2) ^ 2 := by
        have h8 : c * (R * δ / 8) * (S + 2) ^ 2 = R * (δ ^ 2 * R) / 64 := by
          linear_combination h6
        rw [h8]
        rcases hE0.eq_or_lt with h9 | h9
        · rw [← h9]
          have : 0 < R * (δ ^ 2 * R) := by positivity
          linarith
        · have h10 : R * (300 * (S + 2) ^ 2 * E) ≤ R * (δ ^ 2 * R) := mul_le_mul_of_nonneg_left hE hR.le
          have h11 : 0 < R * ((S + 2) ^ 2 * E) := by positivity
          linarith
      exact lt_of_mul_lt_mul_right h7 hS2.le
    linarith
  have hqi : q ∈ interior H := by
    refine interior_mono hin ?_
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball.2 hqo)
  have e2 : z + u = (1 - s) • z + s • q := by
    rw [hq, smul_add, smul_smul, hsc, one_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  rw [e2]
  exact hH.combo_closure_interior_mem_interior (subset_closure hz) hqi (by linarith) hs0 (by ring)
end Rim
def lay (H : Set R2d) (z₀ : R2d) (φ ξ b l₀ : ℝ) : Set R2d :=
  {z | z ∉ H ∧ z - ξ • e (φ + π / 2) ∈ H ∧ |pos z₀ φ z| ≤ b ∧ l₀ ≤ lvl z₀ φ z}
theorem layer {H : Set R2d} (hm : MeasurableSet H) (hf : volume H ≠ ⊤) (z₀ : R2d) (φ : ℝ) {ξ b : ℝ} (l₀ : ℝ) (hξ : 0 ≤ ξ) (hb : 0 ≤ b)
    (hdown : ∀ z ∈ H, |pos z₀ φ z| ≤ b → l₀ ≤ lvl z₀ φ z → z - ξ • e (φ + π / 2) ∈ H) :
    volume (lay H z₀ φ ξ b l₀) ≤ ENNReal.ofReal (2 * b * ξ) := by
  set n := e (φ + π / 2) with hn
  have hps : ∀ z, pos z₀ φ (z - ξ • n) = pos z₀ φ z := fun z => by
    rw [sub_eq_add_neg, pos_add, inner_neg_left, real_inner_smul_left, hn, inner_e_perp', mul_zero, neg_zero, add_zero]
  have hlv : ∀ z, lvl z₀ φ (z - ξ • n) = lvl z₀ φ z - ξ := fun z => by
    rw [sub_eq_add_neg, lvl_add, inner_neg_left, real_inner_smul_left, hn, inner_e_self, mul_one, ← sub_eq_add_neg]
  set U : Set R2d := {z | z ∈ H ∧ |pos z₀ φ z| ≤ b ∧ l₀ - ξ ≤ lvl z₀ φ z} with hU
  set V : Set R2d := {z | z ∈ H ∧ |pos z₀ φ z| ≤ b ∧ l₀ ≤ lvl z₀ φ z} with hV
  have hVm : MeasurableSet V :=
    hm.inter ((measurableSet_le (continuous_pos z₀ φ).abs.measurable measurable_const).inter (measurableSet_le measurable_const (continuous_lvl z₀ φ).measurable))
  have hVf : volume V ≠ ⊤ := measure_ne_top_of_subset (fun z hz => hz.1) hf
  have h1 : lay H z₀ φ ξ b l₀ ∪ V ⊆ (fun z => z + -(ξ • n)) ⁻¹' U := by
    rintro z (⟨-, g2, g3, g4⟩ | ⟨g1, g2, g3⟩)
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine ⟨g2, ?_, ?_⟩
      · rwa [hps]
      · rw [hlv]
        linarith
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine ⟨hdown z g1 g2 g3, ?_, ?_⟩
      · rwa [hps]
      · rw [hlv]
        linarith
  have h2 : Disjoint (lay H z₀ φ ξ b l₀) V := Set.disjoint_left.2 fun z g1 g2 => g1.1 g2.1
  have h3 : volume (lay H z₀ φ ξ b l₀) + volume V ≤ volume U := by
    rw [← measure_union h2 hVm, ← measure_preimage_add_right volume (-(ξ • n)) U]
    exact measure_mono h1
  have h4 : U ⊆ {z | (-b ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ b) ∧ l₀ - ξ ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ l₀} ∪ V := by
    rintro z ⟨g1, g2, g3⟩
    rcases le_total l₀ (lvl z₀ φ z) with g4 | g4
    · exact Or.inr ⟨g1, g2, g4⟩
    · exact Or.inl ⟨abs_le.1 g2, g3, g4⟩
  have h5 := h3.trans ((measure_mono h4).trans (measure_union_le _ _))
  rw [rect_area z₀ φ (by linarith) (by linarith)] at h5
  refine (ENNReal.le_of_add_le_add_right hVf h5).trans (le_of_eq ?_)
  congr 1
  ring
end Mv
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Price.Pair
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Price
noncomputable section
theorem far_of_near {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {d₁ d₂ e₁ e₂ : ℕ → ℝ} (h1 : Limit.Near R d₁ e₁) (h2 : Limit.Near R d₂ e₂)
    (hf : Tendsto (fun n => R n * tiltDist (e₁ n) (e₂ n)) atTop atTop) : Tendsto (fun n => R n * tiltDist (d₁ n) (d₂ n)) atTop atTop := by
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h1, h2, hf.eventually_ge_atTop (K + C₁ + C₂), hR.eventually_ge_atTop 0] with n a1 a2 a3 a4
  have t1 := tiltDist_triangle (e₁ n) (d₁ n) (e₂ n)
  have t2 := tiltDist_triangle (d₁ n) (d₂ n) (e₂ n)
  rw [tiltDist_comm (e₁ n) (d₁ n)] at t1
  have t3 := mul_le_mul_of_nonneg_left (t1.trans (add_le_add_right t2 _)) a4
  rw [mul_add, mul_add] at t3
  linarith
theorem collar_small {m : Measure R2d} [IsFiniteMeasure m] {E : Set R2d} {x c : R2d} {φ h : ℝ} (hc : c ≠ 0) (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hh : 0 < h)
    (hh8 : h ≤ 1 / 8) (hflat : Dens.FlatAt m x c) {s : ℝ} (hs : s = 1 ∨ s = -1) (hE : Dens.FillsHalf E x (s • c)) {ϑ : ℝ} (hϑ : 0 < ϑ) {a c' : ℝ}
    (hac : a = h ∧ c' = 5 * h ∧ s = 1 ∨ a = -(5 * h) ∧ c' = -h ∧ s = -1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ) ⊆ Metric.closedBall x (2 * ρ) ∧
      m.real (slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (3 / 5 * ρ) (a * ρ) (c' * ρ) \ E) ≤ 3 / 5 * (c' - a) * ρ ^ 2 := by
  have hc0 := norm_pos_iff.2 hc
  have h2 := tendsto_mul_nhdsGT (k := 2) two_pos
  have e1 := ((hflat.off (h / 4) (by positivity)).comp h2).eventually_lt_const (show 0 < ϑ / 2 by positivity)
  have e2 := (hE.comp h2).eventually_lt_const (show 0 < 3 / 5 * (4 * h) / 4 by positivity)
  have hinner : ∀ z, (inner ℝ (z - x) (s • c) : ℝ) = ‖c‖ * (s * lvl x φ z) := by
    intro z
    have h3 : s • c = (‖c‖ * s) • e (φ + π / 2) := by
      rw [← hν, smul_smul]
      congr 1
      field_simp
    rw [h3, inner_smul_right, lvl]
    ring
  filter_upwards [e1, e2, self_mem_nhdsWithin] with ρ h3 h4 hρ
  have hρ : 0 < ρ := hρ
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  have hhρ8 : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hda : c' - a = 4 * h := by rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> ring
  have hba : -(11 / 2 * (h * ρ)) ≤ (a - h / 2) * ρ ∧ (c' + h / 2) * ρ ≤ 11 / 2 * (h * ρ) := by
    rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> constructor <;> linarith
  have hba' : -(5 * (h * ρ)) ≤ a * ρ ∧ c' * ρ ≤ 5 * (h * ρ) := by
    rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> constructor <;> linarith
  have hsub : slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ) ⊆ Metric.closedBall x (2 * ρ) := fun z hz =>
    mem_ball_of_slab hz hba.1 hba.2 (by linarith)
  refine ⟨hsub, ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h3
    suffices h5 : slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ) ⊆
        {z ∈ Metric.closedBall x (2 * ρ) | h / 4 * (2 * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|} from
      lt_of_le_of_lt (measureReal_mono h5) (h3.trans_le (le_of_eq (by ring)))
    intro z hz
    refine ⟨hsub hz, ?_⟩
    rw [hν]
    change _ ≤ |lvl x φ z|
    rw [mem_slab] at hz
    rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact le_abs.2 (Or.inl (by linarith [hz.2.1]))
    · exact le_abs.2 (Or.inr (by linarith [hz.2.2]))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    rw [hda]
    suffices h5 : slab x φ (3 / 5 * ρ) (a * ρ) (c' * ρ) ⊆ {z | z ∈ Metric.ball x (2 * ρ) ∧ 0 < (inner ℝ (z - x) (s • c) : ℝ)} from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h5)
        ((measure_mono (Set.sdiff_subset.trans (show {z | z ∈ Metric.ball x (2 * ρ) ∧ 0 < (inner ℝ (z - x) (s • c) : ℝ)} ⊆ Metric.ball x (2 * ρ) from fun z hz => hz.1))).trans_lt (measure_ball_lt_top (x := x) (r := 2 * ρ))).ne).trans
          (h4.le.trans (le_of_eq (by ring)))
    intro z hz
    refine ⟨?_, ?_⟩
    · exact Metric.closedBall_subset_ball (show 3 / 2 * ρ < 2 * ρ by linarith) (mem_ball_of_slab hz hba'.1 hba'.2 (by linarith))
    · rw [hinner]
      rw [mem_slab] at hz
      refine mul_pos hc0 ?_
      rcases hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · linarith [hz.2.1]
      · linarith [hz.2.2]
theorem pair_scale (hcol : Collar) {b σ₀ C : ℝ} (hσ₀ : 0 < σ₀)
    (hW : ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
      ∀ (z₀ : R2d) (φ ℓ h σ m θ θ' : ℝ) (o o' : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
        CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ) - 10) (5 * h * ℓ + 10)) →
        Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (5 * h * ℓ)) σ m →
        Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ)) (-(h * ℓ))) σ m →
        b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * h * ℓ)) (5 * h * ℓ)))
    {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) {x c : R2d} (hx : x ∈ Metric.ball (0 : R2d) 1) {i j : L.ι} (hij : i ≠ j) (hc : c ≠ 0)
    (hflat : Dens.FlatAt (L.μ.restrict (Metric.ball 0 1)) x c) (hi : Dens.FillsHalf (L.E i) x (-c)) (hj : Dens.FillsHalf (L.E j) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - 3 * |C| * h) * ρ ≤ L.μ.real (Metric.closedBall x ((1 / 2 + 5 * h) * ρ)) := by
  have hR := hA.radius_top
  have hD := hA.limData L
  set σ := min σ₀ h with hσ
  have hσ0 : 0 < σ := lt_min hσ₀ hh
  obtain ⟨ϑ₁, hϑ₁, hc1⟩ := hcol (3 / 5) h (5 * h) (h / 2) (by norm_num) (by linarith) (by positivity) σ hσ0 (h ^ 2) (by positivity)
  obtain ⟨ϑ₂, hϑ₂, hc2⟩ := hcol (3 / 5) (-(5 * h)) (-h) (h / 2) (by norm_num) (by linarith) (by positivity) σ hσ0 (h ^ 2) (by positivity)
  have s1 := collar_small hc hν hh hh8 hflat (s := 1) (Or.inl rfl) (by rw [one_smul]; exact hj) hϑ₁ (Or.inl ⟨rfl, rfl, rfl⟩)
  have s2 := collar_small hc hν hh hh8 hflat (s := -1) (Or.inr rfl) (by rw [neg_one_smul]; exact hi) hϑ₂ (Or.inr ⟨rfl, rfl, rfl⟩)
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < (1 - ‖x‖) / 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  filter_upwards [s1, s2, s3, self_mem_nhdsWithin] with ρ s1 s2 s3 hρ
  have hρ : 0 < ρ := hρ
  have hball : Metric.closedBall x (2 * ρ) ⊆ Metric.ball 0 1 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    have := dist_triangle z x 0
    rw [dist_zero_right x] at this
    rw [Metric.mem_ball]
    linarith
  have hres : ∀ {S : Set R2d}, S ⊆ Metric.closedBall x (2 * ρ) → (L.μ.restrict (Metric.ball 0 1)).real S = L.μ.real S := fun hS => by
    rw [measureReal_def, measureReal_def, Measure.restrict_eq_self _ (hS.trans hball)]
  obtain ⟨d₁, n1, f1⟩ := hc1 A hA L j x φ ρ hρ (s1.1.trans hball) (by rw [← hres s1.1]; exact s1.2.1) s1.2.2
  obtain ⟨d₂, n2, f2⟩ := hc2 A hA L i x φ ρ hρ (s2.1.trans hball) (by rw [← hres s2.1]; exact s2.2.1) s2.2.2
  have hfar := far_of_near hR n1 n2 (L.far j i hij.symm)
  refine mass_ge hR hh hρ hσ0.le (min_le_right _ _) fun η hη => ?_
  have hex := exIn_lt hD (x := x) (φ := φ) (s := (1 / 2 + 5 * h) * ρ) (by positivity) (l := fun n => radius (A n) * ρ / 2)
    (a := fun n => -(5 * h * (radius (A n) * ρ))) (c := fun n => 5 * h * (radius (A n) * ρ)) hη
    (Eventually.of_forall fun n => scaled_subset le_rfl le_rfl (le_of_eq (by ring)))
  filter_upwards [f1, f2, hfar.eventually_ge_atTop (1 / η), hfar.eventually_gt_atTop 0, hex, hD.cleanOn (by positivity) hball,
    hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / (h * ρ))] with n f1 f2 g1 g2 g3 g4 g5 g6
  obtain ⟨o₁, f1⟩ := f1
  obtain ⟨o₂, f2⟩ := f2
  have hω : 0 < tiltDist (d₁ n) (d₂ n) := pos_of_mul_pos_right g2 g5.le
  rw [div_le_iff₀ (by positivity)] at g6
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = radius (A n) * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : radius (A n) * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : radius (A n) * (h * ρ) = h * ℓ := by rw [hℓ]; ring
  have r3 : radius (A n) * (5 * h * ρ) = 5 * h * ℓ := by rw [hℓ]; ring
  have r4 : radius (A n) * (-(5 * h) * ρ) = -(5 * h * ℓ) := by rw [hℓ]; ring
  have r5 : radius (A n) * (-h * ρ) = -(h * ℓ) := by rw [hℓ]; ring
  have r6 : radius (A n) * (2 * ρ) = 2 * ℓ := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [r1, r4, r5, ← hℓ] at f2
  rw [← hℓ] at g3 ⊢
  refine ⟨1 / tiltDist (d₁ n) (d₂ n), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hη] at g1
    rw [div_le_iff₀ hω]
    linarith
  · refine (hW (A n) (L.tri n) (hD.sep n) (hD.del n) (L.o n + radius (A n) • x) φ ℓ h σ (h ^ 2 * ℓ ^ 2) (d₁ n) (d₂ n) o₁ o₂ (by linarith) hh hh8 hhℓ
      hσ0.le (min_le_left _ _) (by positivity) hω (g4.hp_mono (scaled_subset (k := 5 * h * ℓ + 10) (by linarith) le_rfl (by rw [r6]; linarith)))
      (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl) (f2.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl)).trans g3
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
theorem E99Hoop.pairPrice_of (hcol : Collar) {b : ℝ} (hb : 0 < b) (hwin : WindowPrice b) : PairPrice b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := hwin
  intro A hA L
  unfold Priced
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx i j c hij hc hflat hi hj
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)])
  have hν : ‖c‖⁻¹ • c = e (γ - π / 2 + π / 2) := by rw [hγ, sub_add_cancel]
  have hdens : Tendsto (fun r : ℝ => L.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (1 / ‖c‖)) := by
    refine hflat.dens.congr' ?_
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 - ‖x‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    filter_upwards [h1] with r hr
    rw [measureReal_def, measureReal_def, Measure.restrict_eq_self _ fun z hz => ?_]
    rw [Metric.mem_closedBall] at hz
    have := dist_triangle z x 0
    rw [dist_zero_right x] at this
    rw [Metric.mem_ball]
    linarith
  have h1 := density_ge (by norm_num) hdens fun h hh hh8 => pair_scale hcol hσ₀ hW hA L hx hij hc hflat hi hj hν hh hh8
  have hc0 := norm_pos_iff.2 hc
  rw [le_div_iff₀ hc0] at h1
  rw [le_div_iff₀ hb]
  linarith
end
namespace E99Hoop.Price
noncomputable section
end
end E99Hoop.Price
end

section -- E99Hoop.Price.Window
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Price
noncomputable section
theorem Ex_le_exIn {𝒯 𝒮 : Finset (Finset R2d)} {U : Set R2d} (h𝒮 : ∀ T ∈ 𝒮, T ∈ 𝒯 ∧ centroid T ∈ U)
    (hU : ∀ T ∈ 𝒯, centroid T ∈ U → AdmissibleF T) : Ex 𝒮 ≤ exIn 𝒯 U := by
  classical
  unfold Ex exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => Finset.mem_filter.2 (h𝒮 T hT)) fun T hT _ => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact (hU T h1 h2).exF_nonneg
theorem price_numbers {b ℓ C K s u X t E x : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hu : 0 ≤ u) (hX : 0 ≤ X) (ht : 0 ≤ t) (hE : E ≤ |K| * (s + u + 1))
    (h : b * ℓ - (2 * |b| + 2 * C + 2 * (C * t) + 2 * (C * (4 * s + 2 * E)) + C * (90000 * (X + 1))) ≤ x) :
    b * ℓ - 100000 * (1 + |b| + C) * (1 + |K|) * (t + s + u + X + 1) ≤ x := by
  refine le_trans ?_ h
  have hb := abs_nonneg b
  have hK := abs_nonneg K
  have r1 : 0 ≤ C * |K| := mul_nonneg hC hK
  have q5 : C * E ≤ C * (|K| * (s + u + 1)) := mul_le_mul_of_nonneg_left hE hC
  obtain ⟨S, hS⟩ : ∃ S, S = t + s + u + X + 1 := ⟨_, rfl⟩
  rw [← hS]
  have hS1 : 1 ≤ S := by linarith
  have g1 : |b| * 1 ≤ |b| * S := mul_le_mul_of_nonneg_left hS1 hb
  have g2 : C * (2 + 2 * t + 8 * s + 90000 * (X + 1)) ≤ C * (100000 * S) := mul_le_mul_of_nonneg_left (by linarith) hC
  have g3 : C * |K| * (s + u + 1) ≤ C * |K| * S := mul_le_mul_of_nonneg_left (by linarith) r1
  have g4 : 0 ≤ (|K| + |b| * |K| + 1) * S := by positivity
  have g5 : (1 + |b| + C) * (1 + |K|) * S = |b| * S + C * S + C * |K| * S + (|K| + |b| * |K| + 1) * S := by ring
  have g6 : 0 ≤ |b| * S := by positivity
  have g7 : 0 ≤ C * |K| * S := by positivity
  have g8 : 100000 * (1 + |b| + C) * (1 + |K|) * S = 100000 * ((1 + |b| + C) * (1 + |K|) * S) := by ring
  rw [g8, g5]
  have g9 : C * (2 + 2 * t + 8 * s + 90000 * (X + 1)) = 2 * C + 2 * (C * t) + 8 * (C * s) + C * (90000 * (X + 1)) := by ring
  have g10 : C * (4 * s + 2 * E) = 4 * (C * s) + 2 * (C * E) := by ring
  have g11 : C * (|K| * (s + u + 1)) = C * |K| * (s + u + 1) := by ring
  have g12 : C * (100000 * S) = 100000 * (C * S) := by ring
  rw [g10]
  rw [g9, g12] at g2
  rw [g11] at q5
  linarith
theorem err_le {K s m X Y : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hX : 0 < X) (hXY : X ≤ Y) : K * (s + m / Y + 1) ≤ |K| * (s + m / X + 1) := by
  have h5 : m / Y ≤ m / X := div_le_div_of_nonneg_left hm hX hXY
  have h6 : 0 ≤ m / Y := div_nonneg hm (hX.le.trans hXY)
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
theorem E99Hoop.windowPrice_of (hcut : CutLemma) {b : ℝ} (hwave : ExistsWave b) : WindowPrice b := by
  classical
  obtain ⟨K, hcut⟩ := hcut
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro Y 𝒯 hs hd z₀ φ ℓ h σ m θ θ' o o' hℓ hh hh8 hhℓ hσ hσ1 hm hω hU hfit hfit'
  set X := h * ℓ with hX
  have hX5 : 5 * h * ℓ = 5 * X := by rw [hX]; ring
  rw [hX5] at hU hfit hfit' ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ' o' (e (φ + π / 2)) (norm_e _)
  have hC := hw.hp_C_nonneg
  obtain ⟨c₁, h1, h2, hc₁⟩ := hcut Y 𝒯 hs hd z₀ φ ℓ (-(5 * X)) (-X) σ m θ' o' hℓ (by linarith) hσ hσ1 hm
    (hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) hfit'
  have hfl : slab z₀ (φ + π) (ℓ / 2 + 10) (-(5 * X)) (-X) = slab z₀ φ (ℓ / 2 + 10) X (5 * X) := slab_flip _ _ _ _ _
  obtain ⟨c₂, h3, h4, hc₂⟩ := hcut Y 𝒯 hs hd z₀ (φ + π) ℓ (-(5 * X)) (-X) σ m θ o hℓ (by linarith) hσ hσ1 hm
    (by rw [hfl]; exact hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) (by rw [hfl]; exact hfit)
  set E := K * (σ * ℓ + m / (-X - -(5 * X)) + 1) with hE
  have F := facing_of (Cut.mk θ' o' z₀ φ ℓ σ c₁) (Cut.mk θ o z₀ (φ + π) ℓ σ c₂) rfl rfl rfl rfl hσ1 rfl rfl rfl rfl hσ1 𝒯
  set Q₁ := Cut.mk θ' o' z₀ φ ℓ σ c₁ with hQ₁
  set Q₂ := Cut.mk θ o z₀ (φ + π) ℓ σ c₂ with hQ₂
  obtain ⟨z, n, hz, hs1⟩ := hc₁.hp_low_sum hd hw hσ hσ1
  obtain ⟨z', n', hz', hs2⟩ := hc₂.hp_low_sum hd hw hσ hσ1
  have hp1 : b * ℓ - 2 * |b| - 2 * C ≤ _ := hz.hp_frame_le (Φ := Φ) (P := P) (C := C) hw hP
  have hp2 : _ ≤ 2 * (C / tiltDist θ θ') := hz'.hp_turned_le hw hω
  have hsum := F.between_sum (Φ := Φ) (H := 5 * X) hd hC hw.bdd hU (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : Q₁.up 𝒯 ∩ Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).1
  have hex := hw.sum_bdry_le hd hsub fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).2.1
  have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => centroid_mem_hull (hd.triple T hT).2.1
  have hexIn : Ex (Q₁.up 𝒯 ∩ Q₂.up 𝒯) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * X)) (5 * X)) := by
    refine Ex_le_exIn (fun T hT => ?_) fun T hT hTU => hU.1 T hT ⟨_, hcen T hT, slab_mono (by linarith) (by linarith) (by linarith) hTU⟩
    obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
    obtain ⟨h5, -, h6, -⟩ := F.m1.1 hT1
    have h7 : -(5 * X) + 17 ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ 5 * X - 17 :=
      F.lvl_mem (H := 5 * X) (by linarith) (by linarith) hT1 hT2 (hcen T h5)
    have h8 := h7.1
    have h9 := h7.2
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith, by linarith⟩⟩
  have q1 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs1).1
  have q2 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs2).1
  have q3 := (abs_le.1 hp2).1
  have q4 := (abs_le.1 hsum).1
  have q6 : C * (15552 * (2 * (5 * X) / 8 + 1)) ≤ C * (90000 * (X + 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
  refine price_numbers (E := E) hC (mul_nonneg hσ (by linarith)) (div_nonneg hm (by linarith)) (by linarith) (by positivity)
    (err_le (mul_nonneg hσ (by linarith)) hm (by linarith) (by linarith)) ?_
  have e1 : C * (1 / tiltDist θ θ') = C / tiltDist θ θ' := by ring
  have e2 : 4 * σ * ℓ = 4 * (σ * ℓ) := by ring
  rw [e2] at q1 q2
  rw [e1]
  clear_value E
  clear hs1 hs2 hp2 hsum hcut hwave
  linarith
end
namespace E99Hoop.Price
noncomputable section
end
end E99Hoop.Price
end

section -- E99Hoop.Price.RimLimit
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Price
noncomputable section
theorem norm_sq_rim (α : ℝ) (z : R2d) : ‖z‖ ^ 2 = pos (e α) (α - π / 2) z ^ 2 + (1 + lvl (e α) (α - π / 2) z) ^ 2 := by
  rw [← dist_zero_right, dist_sq_pos_lvl (e α) (α - π / 2)]
  have h1 : pos (e α) (α - π / 2) 0 = 0 := by
    rw [pos, zero_sub, inner_neg_left, inner_e_e, sub_sub_cancel, Real.cos_pi_div_two, neg_zero]
  have h2 : lvl (e α) (α - π / 2) 0 = -1 := by
    rw [lvl, zero_sub, inner_neg_left, sub_add_cancel, inner_e_e, sub_self, Real.cos_zero]
  rw [h1, h2]
  ring
theorem slab_in_disk {α l a c u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 2) (hl : 0 ≤ l) (hlu : l ^ 2 ≤ u) (ha : -1 ≤ a) (hc : c ≤ -u) :
    slab (e α) (α - π / 2) l a c ⊆ Metric.closedBall 0 (1 - u / 4) := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
  rw [Metric.mem_closedBall, dist_zero_right]
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [norm_sq_rim α]
  have h4 : pos (e α) (α - π / 2) z ^ 2 ≤ l ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h5 : (1 + lvl (e α) (α - π / 2) z) ^ 2 ≤ (1 - u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [mul_nonneg hu.le (sub_nonneg.2 hu1)]
theorem rim_collar_small {m : Measure R2d} [IsFiniteMeasure m] {E : Set R2d} {α h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hm : Tendsto (fun r : ℝ => m.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 0)) (hE : HasTrace E α) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab (e α) (α - π / 2) ((3 / 5 + h / 4) * ρ) ((-(3 * h) - h / 4) * ρ) ((-(h / 2) + h / 4) * ρ) ⊆ Metric.ball 0 1 ∧
      m.real (slab (e α) (α - π / 2) ((3 / 5 + h / 4) * ρ) ((-(3 * h) - h / 4) * ρ) ((-(h / 2) + h / 4) * ρ)) < ϑ * ρ ∧
      volume.real (slab (e α) (α - π / 2) (3 / 5 * ρ) (-(3 * h) * ρ) (-(h / 2) * ρ) \ E) ≤ 3 / 5 * (-(h / 2) - -(3 * h)) * ρ ^ 2 := by
  have h2 := tendsto_mul_nhdsGT (k := 2) two_pos
  have e1 := (hm.comp h2).eventually_lt_const (show 0 < ϑ / 4 by positivity)
  have e2 := (Tendsto.comp hE h2).eventually_lt_const (show 0 < 3 / 5 * (5 / 2 * h) / 4 by positivity)
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < h / 4 := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with ρ h3 h4 h6 hρ
  have hρ : 0 < ρ := hρ
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  have hhρ8 : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hρρ : ρ * ρ ≤ h / 4 * ρ := mul_le_mul_of_nonneg_right h6.le hρ.le
  have hdisk : ∀ l, 0 ≤ l → l ≤ 7 / 10 → slab (e α) (α - π / 2) (l * ρ) ((-(3 * h) - h / 4) * ρ) ((-(h / 2) + h / 4) * ρ) ⊆ Metric.ball 0 1 := by
    intro l hl hl1
    refine (slab_in_disk (u := h * ρ / 4) (by positivity) (by linarith) (by positivity) ?_ (by linarith) (by linarith)).trans
      (Metric.closedBall_subset_ball (by linarith))
    have h7 : l ^ 2 ≤ (7 / 10) ^ 2 := pow_le_pow_left₀ hl hl1 2
    calc (l * ρ) ^ 2 = l ^ 2 * (ρ * ρ) := by ring
      _ ≤ (7 / 10) ^ 2 * (h / 4 * ρ) := mul_le_mul h7 hρρ (by positivity) (by positivity)
      _ ≤ _ := by linarith
  refine ⟨hdisk _ (by positivity) (by linarith), ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h3
    exact lt_of_le_of_lt (measureReal_mono fun z hz => mem_ball_of_slab hz (k := 13 / 4 * (h * ρ)) (by linarith) (by linarith) (by linarith))
      (h3.trans_le (le_of_eq (by ring)))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    suffices h5 : slab (e α) (α - π / 2) (3 / 5 * ρ) (-(3 * h) * ρ) (-(h / 2) * ρ) ⊆ Metric.ball 0 1 ∩ Metric.ball (e α) (2 * ρ) from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h5)
        ((measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)).trans_lt measure_ball_lt_top).ne).trans (h4.le.trans (le_of_eq (by ring)))
    intro z hz
    refine ⟨hdisk (3 / 5) (by norm_num) (by norm_num) (slab_mono le_rfl (by linarith) (by linarith) hz), ?_⟩
    exact Metric.closedBall_subset_ball (show 3 / 2 * ρ < 2 * ρ by linarith)
      (mem_ball_of_slab hz (k := 3 * (h * ρ)) (by linarith) (by linarith) (by linarith))
theorem rim_scale (hcol : Collar) {b σ₀ C : ℝ} (hσ₀ : 0 < σ₀)
    (hW : ∀ (A : Finset R2d) (𝒯 : Finset (Finset R2d)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      ∀ (z₀ : R2d) (φ ℓ h σ m ζ θ : ℝ) (o : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
        slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
        (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
        Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
        (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
          p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
        b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8)))
    {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) {α : ℝ} {i : L.ι} (hi : HasTrace (L.E i) α)
    (hm : Tendsto (fun r : ℝ => (L.μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 0))
    (hτ : 0 < tiltDist (α + π / 2) (L.θ i)) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - 3 * |C| * h) * ρ ≤ L.μ.real (Metric.closedBall (e α) ((1 / 2 + 3 * h) * ρ)) := by
  have hR := hA.radius_top
  have hD := hA.limData L
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min σ₀ h := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact lt_min hσ₀ hh
  have hσ1 : σ ≤ σ₀ := by rw [hσ]; exact min_le_left _ _
  have hσ2 : σ ≤ h := by rw [hσ]; exact min_le_right _ _
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = tiltDist (α + π / 2) (L.θ i) := ⟨_, rfl⟩
  rw [← hτd] at hτ
  obtain ⟨ϑ, hϑ, hc⟩ := hcol (3 / 5) (-(3 * h)) (-(h / 2)) (h / 4) (by norm_num) (by linarith) (by positivity) σ hσ0 (h ^ 2) (by positivity)
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min (h / 4) ((τ / 4) ^ 2 / 10) := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [rim_collar_small hh hh8 hm hi hϑ, s3, self_mem_nhdsWithin] with ρ s1 s3 hρ
  have hρ : 0 < ρ := hρ
  have hρh : ρ < h / 4 := s3.trans_le (min_le_left _ _)
  have hρτ : ρ < (τ / 4) ^ 2 / 10 := s3.trans_le (min_le_right _ _)
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  have hhρ8 : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hρρ : ρ * ρ ≤ h / 4 * ρ := mul_le_mul_of_nonneg_right hρh.le hρ.le
  obtain ⟨d, ⟨C', n1⟩, f1⟩ := hc A hA L i (e α) (α - π / 2) ρ hρ s1.1
    (by rw [measureReal_def, ← Measure.restrict_eq_self _ s1.1, ← measureReal_def]; exact s1.2.1) s1.2.2
  refine mass_ge hR hh hρ hσ0.le hσ2 fun η hη => ?_
  have hex := exIn_lt hD (x := e α) (φ := α - π / 2) (s := (1 / 2 + 3 * h) * ρ) (by positivity) (l := fun n => radius (A n) * ρ / 2)
    (a := fun n => -(3 * h * (radius (A n) * ρ))) (c := fun n => h * (radius (A n) * ρ) / 8) hη
    (hR.eventually_gt_atTop 0 |>.mono fun n hn => scaled_subset (k := 3 * h * (radius (A n) * ρ)) le_rfl
      (by have : 0 < h * (radius (A n) * ρ) := by positivity
          linarith) (le_of_eq (by ring)))
  obtain ⟨ε, hε⟩ : ∃ ε, ε = h * ρ / 32 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  filter_upwards [f1, n1, hex, L.round ε hε0, (L.dir_lim i).eventually_lt_const (show 0 < τ / 4 by positivity), hR.eventually_gt_atTop 0,
    hR.eventually_ge_atTop (100 / (h * ρ)), hR.eventually_ge_atTop (C' / (τ / 4)), hR.eventually_ge_atTop (1 / (τ / 4) / η)] with
    n f1 n1 g3 g4 g7 g5 g6 g8 g9
  obtain ⟨o₁, f1⟩ := f1
  rw [div_le_iff₀ (by positivity)] at g6 g8
  rw [div_le_iff₀ hη] at g9
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = radius (A n) * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : radius (A n) * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : radius (A n) * (-(3 * h) * ρ) = -(3 * h * ℓ) := by rw [hℓ]; ring
  have r3 : radius (A n) * (-(h / 2) * ρ) = -(h * ℓ / 2) := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [← hℓ] at g3 ⊢
  obtain ⟨k, v, hv⟩ := isBareHoop_iff.1 (hA.bare n)
  have hRn : radius (A n) ≠ 0 := g5.ne'
  refine ⟨1 / (τ / 4), by positivity, by linarith, ?_⟩
  refine (hW (A n) (L.tri n) (hA.bare n) (hD.del n) (hD.adm n) (L.o n + radius (A n) • e α) (α - π / 2) ℓ h σ (h ^ 2 * ℓ ^ 2) (τ / 4) (d n) o₁
    (by linarith) hh hh8 hhℓ hσ0.le hσ1 (by positivity) (by positivity) ?_ ?_ (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl) ?_).trans g3
  ·
    intro z hz
    apply g4.1
    rw [mem_slab, pos_scale hRn, lvl_scale hRn, abs_mul, abs_of_pos g5] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    set y := (radius (A n))⁻¹ • (z - L.o n) with hy
    have b1 : |pos (e α) (α - π / 2) y| ≤ 3 / 5 * ρ := by
      refine le_of_mul_le_mul_left (h1.trans ?_) g5
      rw [r1]
      linarith
    have b2 : -1 ≤ lvl (e α) (α - π / 2) y := by
      refine le_of_mul_le_mul_left (le_trans ?_ h2) g5
      have h4 : ℓ ≤ radius (A n) * (1 / 32) := by rw [hℓ]; exact mul_le_mul_of_nonneg_left (by linarith) g5.le
      linarith
    have b3 : lvl (e α) (α - π / 2) y ≤ -(h * ρ / 8) := by
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) g5
      rw [hℓ]
      ring
    have h4 : y ∈ Metric.closedBall (0 : R2d) (1 - h * ρ / 8 / 4) := by
      refine slab_in_disk (α := α) (l := 3 / 5 * ρ) (a := -1) (c := -(h * ρ / 8)) (by positivity) (by linarith) (by positivity) ?_ le_rfl le_rfl (mem_slab.2 ⟨b1, b2, b3⟩)
      calc (3 / 5 * ρ) ^ 2 = 9 / 25 * (ρ * ρ) := by ring
        _ ≤ 9 / 25 * (h / 4 * ρ) := mul_le_mul_of_nonneg_left hρρ (by norm_num)
        _ ≤ _ := by linarith
    rw [Metric.mem_closedBall, dist_zero_right] at h4
    have h5 : z - L.o n = radius (A n) • y := by rw [hy, smul_inv_smul₀ hRn]
    rw [Metric.mem_closedBall, dist_eq_norm, h5, norm_smul, Real.norm_of_nonneg g5.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (h4.trans (le_of_eq (by rw [hε]; ring))) g5.le
  ·
    intro z hz _
    have h1 := g4.2 hz
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    have h2 := real_inner_le_norm (z - L.o n) (e α)
    rw [norm_e, mul_one] at h2
    rw [sub_add_cancel, ← sub_sub, inner_sub_left, inner_smul_left, inner_e_e, sub_self, Real.cos_zero]
    have h3 : h * ℓ / 8 = 4 * ε * radius (A n) := by rw [hε, hℓ]; ring
    rw [h3]
    have h4 : 0 < ε * radius (A n) := by positivity
    simp only [conj_trivial, mul_one]
    linarith
  ·
    intro p hp β hβ _ hslab
    have h1 : dist p (L.o n + radius (A n) • e α) ≤ ρ * radius (A n) := by
      have h2 := mem_ball_of_slab hslab (k := h * ℓ / 8) (s := ℓ) (by linarith) le_rfl (by linarith)
      rw [Metric.mem_closedBall, hℓ, mul_comm] at h2
      exact h2
    have h2 : ε + ρ ≤ (τ / 4) ^ 2 / 5 := by linarith
    have h3 := side_tilt hv g5 (by linarith) g4.1 hp hβ h1 (show 0 ≤ τ / 4 by positivity) h2
    have h4 : tiltDist (d n) (L.dir i n) ≤ τ / 4 := le_of_mul_le_mul_left (by linarith) g5
    have t1 := tiltDist_triangle (α + π / 2) β (L.θ i)
    have t2 := tiltDist_triangle β (d n) (L.θ i)
    have t3 := tiltDist_triangle (d n) (L.dir i n) (L.θ i)
    rw [← hτd, tiltDist_comm (α + π / 2) β] at t1
    linarith
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
theorem E99Hoop.rimFloor_of (hcol : Collar) {b : ℝ} (hrim : RimWindowPrice b) (hT : TraceCover) : RimFloor b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := hrim
  intro A hA L
  have : Countable L.ι := L.countable
  filter_upwards [L.a_lim, hT A hA L, inner_mass_zero L.μ, ae_tilt_ne L.θ] with α h1 h2 h3 h4
  obtain ⟨i, hi⟩ := h2
  exact density_ge (by norm_num) h1 fun h hh hh8 => rim_scale hcol hσ₀ hW hA L hi h3 (h4 i) hh hh8
end
namespace E99Hoop.Price
noncomputable section
end
end E99Hoop.Price
end
