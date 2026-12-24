import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.LoopErasedWalk

/-!
# Section 7 Lemma 7.1 Auxiliary Infrastructure: Sampling, Tree-Ball Bounds, Hall Trees, and Path Union

This file provides the first half of the complete proof of Section 7 Lemma 7.1 (`Spec.Prop_Lemma71`):
1. Random-walk power identities (`rwStep`, `rwPow`, `rwMass`), shortest-path expansion bound
   `β_ℓ(X_u) ≤ (2d)^{u+1} β_ℓ(A)`, and the tree-ball pointwise `L^∞` bound
   `P^ℓ(x, y) ≤ (2 / √d_min)^ℓ` from girth `> 2ℓ`.
2. Sampling `J ⊆ V \ B` via `Spec.Prop_Lemma51` + `Spec.Prop_Lemma41`, and sampling
   `I ⊆ V \ (B ∪ J)` via `chernoff_two_sided` + `symmetric_lll_exists`.
3. Spectral expansion of `P[X_u, X_u]` via `principal_submatrix_spectral_expansion` and
   Hall `b`-star growth of pairwise vertex-disjoint depth-`u` trees from `A` with leaves in `J`.
4. Degree, acyclicity, and reachability invariants for a vertex-disjoint union of simple paths.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical
open Finset SimpleGraph

/-! ## Section 1: Random-Walk Kernel Identities and Ball / Tree-Ball Bounds -/

section RandomWalkBasics

variable {V : Type} [Fintype V]

lemma l71_rwStep_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    0 ≤ Spec.rwStep G x y := by
  unfold Spec.rwStep
  split_ifs
  · positivity
  · exact le_rfl

lemma rwStep_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {x : V}
    (hx : 0 < G.degree x) :
    ∑ y : V, Spec.rwStep G x y = 1 := by
  unfold Spec.rwStep
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  have hne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hx)
  field_simp [hne]

lemma rwStep_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.degree x : ℝ) * Spec.rwStep G x y = (G.degree y : ℝ) * Spec.rwStep G y x := by
  unfold Spec.rwStep
  by_cases hxy : G.Adj x y
  · have hyx : G.Adj y x := hxy.symm
    have hdx : (G.degree x : ℝ) ≠ 0 := by
      have hpos : 0 < G.degree x := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr hxy⟩
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    have hdy : (G.degree y : ℝ) ≠ 0 := by
      have hpos : 0 < G.degree y := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset G y x).mpr hyx⟩
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    simp only [hxy, hyx, ↓reduceIte]
    field_simp [hdx, hdy]
  · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
    simp [hxy, hyx]

lemma l71_rwPow_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (x y : V), 0 ≤ Spec.rwPow G k x y
  | 0, x, y => by
    unfold Spec.rwPow
    split_ifs <;> norm_num
  | k + 1, x, y => by
    unfold Spec.rwPow
    exact Finset.sum_nonneg fun z _ => mul_nonneg (l71_rwStep_nonneg G x z) (l71_rwPow_nonneg G k z y)

lemma rwPow_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x : V, 0 < G.degree x) :
    ∀ (k : ℕ) (x : V), ∑ y : V, Spec.rwPow G k x y = 1
  | 0, x => by
    unfold Spec.rwPow
    simp
  | k + 1, x => by
    simp only [Spec.rwPow]
    rw [Finset.sum_comm]
    have hstep : ∀ z : V, ∑ y : V, Spec.rwStep G x z * Spec.rwPow G k z y = Spec.rwStep G x z := by
      intro z
      rw [← Finset.mul_sum, rwPow_sum_eq_one G hdeg k z, mul_one]
    simp_rw [hstep]
    exact rwStep_sum_eq_one G (hdeg x)

lemma l71_rwPow_add (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (a b : ℕ) (x y : V),
      Spec.rwPow G (a + b) x y = ∑ z : V, Spec.rwPow G a x z * Spec.rwPow G b z y
  | 0, b, x, y => by
    simp [Spec.rwPow]
  | a + 1, b, x, y => by
    rw [Nat.succ_add]
    simp only [Spec.rwPow]
    simp_rw [l71_rwPow_add G a b]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by ring

lemma l71_rwPow_one (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Spec.rwPow G 1 x y = Spec.rwStep G x y := by
  simp [Spec.rwPow]

lemma l71_rwMass_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (x : V) (S : Finset V) :
    0 ≤ Spec.rwMass G k x S :=
  Finset.sum_nonneg fun y _ => l71_rwPow_nonneg G k x y

lemma l71_rwMass_mono (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (x : V)
    {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    Spec.rwMass G k x S₁ ≤ Spec.rwMass G k x S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun y _ _ => l71_rwPow_nonneg G k x y

lemma l71_rwMass_union_le (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (k : ℕ) (x : V) (S₁ S₂ : Finset V) :
    Spec.rwMass G k x (S₁ ∪ S₂) ≤ Spec.rwMass G k x S₁ + Spec.rwMass G k x S₂ := by
  unfold Spec.rwMass
  have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun y => Spec.rwPow G k x y)
  have hnn : 0 ≤ ∑ y ∈ S₁ ∩ S₂, Spec.rwPow G k x y :=
    Finset.sum_nonneg fun y _ => l71_rwPow_nonneg G k x y
  linarith

lemma rwMass_one_eq (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (x : V) (S : Finset V) :
    Spec.rwMass G 1 x S = ((G.neighborFinset x ∩ S).card : ℝ) / (G.degree x : ℝ) := by
  unfold Spec.rwMass
  simp_rw [l71_rwPow_one, Spec.rwStep]
  rw [← Finset.sum_filter]
  have hfilt : S.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ S := by
    ext y
    simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]

lemma l71_rwMass_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x : V, 0 < G.degree x) (k : ℕ) (x : V) (S : Finset V) :
    Spec.rwMass G k x S ≤ 1 := by
  calc Spec.rwMass G k x S ≤ Spec.rwMass G k x Finset.univ :=
        l71_rwMass_mono G k x (Finset.subset_univ S)
    _ = 1 := rwPow_sum_eq_one G hdeg k x

lemma rwMassLe_add_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x : V, 0 < G.degree x) {i ℓ : ℕ} {A : Finset V} {β : ℝ}
    (hβ : Spec.rwMassLe G ℓ A β) :
    Spec.rwMassLe G (i + ℓ) A β := by
  intro x
  unfold Spec.rwMass
  simp_rw [l71_rwPow_add G i ℓ x]
  rw [Finset.sum_comm]
  calc ∑ z : V, ∑ y ∈ A, Spec.rwPow G i x z * Spec.rwPow G ℓ z y
      = ∑ z : V, Spec.rwPow G i x z * Spec.rwMass G ℓ z A := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum]
        rfl
    _ ≤ ∑ z : V, Spec.rwPow G i x z * β := by
        refine Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hβ z) (l71_rwPow_nonneg G i x z)
    _ = β := by
        rw [← Finset.sum_mul, rwPow_sum_eq_one G hdeg i x, one_mul]

lemma rwPow_ge_inv_pow_of_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    {D_max : ℝ} (hD : 0 < D_max) (hdeg_le : ∀ v : V, (G.degree v : ℝ) ≤ D_max) :
    ∀ {y a : V} (p : G.Walk y a), (1 / D_max) ^ p.length ≤ Spec.rwPow G p.length y a
  | y, _, SimpleGraph.Walk.nil => by
    simp [Spec.rwPow]
  | y, a, SimpleGraph.Walk.cons (v := w) hadj q => by
    rw [SimpleGraph.Walk.length_cons, pow_succ']
    unfold Spec.rwPow
    have hstep : 1 / D_max ≤ Spec.rwStep G y w := by
      unfold Spec.rwStep
      simp only [hadj, ↓reduceIte]
      have hpos : (0 : ℝ) < (G.degree y : ℝ) := by
        have hp : 0 < G.degree y := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G y w).mpr hadj⟩
        exact_mod_cast hp
      exact one_div_le_one_div_of_le hpos (hdeg_le y)
    have hih := rwPow_ge_inv_pow_of_walk G hD hdeg_le q
    have hterm : (1 / D_max) * (1 / D_max) ^ q.length ≤
        Spec.rwStep G y w * Spec.rwPow G q.length w a :=
      mul_le_mul hstep hih (by positivity) (l71_rwStep_nonneg G y w)
    exact hterm.trans (Finset.single_le_sum (f := fun z => Spec.rwStep G y z * Spec.rwPow G q.length z a)
      (fun z _ => mul_nonneg (l71_rwStep_nonneg G y z) (l71_rwPow_nonneg G q.length z a)) (Finset.mem_univ w))

/-- Shortest-path bound for Step 3 of Lemma 7.1: if `X = ⋃_{a ∈ A} B_G(a, u)`,
all degrees are in `(0, D_max]` (`2 ≤ D_max`), and `β_ℓ(A) ≤ β`, then
`β_ℓ(X) ≤ D_max^(u + 1) * β`. -/
theorem rwMass_ball_biUnion_le (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {D_max β : ℝ} {u ℓ : ℕ} {A : Finset V}
    (hD2 : 2 ≤ D_max) (hβ0 : 0 ≤ β)
    (hdeg_pos : ∀ v : V, 0 < G.degree v)
    (hdeg_le : ∀ v : V, (G.degree v : ℝ) ≤ D_max)
    (hA : Spec.rwMassLe G ℓ A β) :
    Spec.rwMassLe G ℓ (A.biUnion (fun a => Spec.ballFinset G a u)) (D_max ^ (u + 1) * β) := by
  have hDpos : 0 < D_max := by linarith
  let X := A.biUnion (fun a => Spec.ballFinset G a u)
  have hpt : ∀ y ∈ X, (1 : ℝ) ≤ ∑ i ∈ Finset.range (u + 1), D_max ^ i * Spec.rwMass G i y A := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨a, haA, hya⟩
    simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hya
    obtain ⟨p, hp_len⟩ := hya.1.symm.exists_walk_length_eq_dist
    have hlen_le : p.length ≤ u := by rw [hp_len, G.dist_comm]; exact hya.2
    have hge := rwPow_ge_inv_pow_of_walk G hDpos hdeg_le p
    have h1 : (1 : ℝ) ≤ D_max ^ p.length * Spec.rwPow G p.length y a := by
      have hmul := mul_le_mul_of_nonneg_left hge (pow_nonneg hDpos.le p.length)
      have hcancel : D_max ^ p.length * (1 / D_max) ^ p.length = 1 := by
        rw [← mul_pow]
        have hne : D_max ≠ 0 := hDpos.ne'
        simp [hne]
      linarith
    have h2 : D_max ^ p.length * Spec.rwPow G p.length y a ≤
        D_max ^ p.length * Spec.rwMass G p.length y A := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hDpos.le p.length)
      exact Finset.single_le_sum (f := fun z => Spec.rwPow G p.length y z)
        (fun z _ => l71_rwPow_nonneg G p.length y z) haA
    have h3 : D_max ^ p.length * Spec.rwMass G p.length y A ≤
        ∑ i ∈ Finset.range (u + 1), D_max ^ i * Spec.rwMass G i y A := by
      refine Finset.single_le_sum (f := fun i => D_max ^ i * Spec.rwMass G i y A)
        (fun i _ => mul_nonneg (pow_nonneg hDpos.le i) (l71_rwMass_nonneg G i y A))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen_le))
    linarith
  have hgeom : ∑ i ∈ Finset.range (u + 1), D_max ^ i ≤ D_max ^ (u + 1) := by
    have hmul : (D_max - 1) * ∑ i ∈ Finset.range (u + 1), D_max ^ i = D_max ^ (u + 1) - 1 := by
      have h := geom_sum_mul D_max (u + 1)
      linarith
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (u + 1), D_max ^ i :=
      Finset.sum_nonneg fun i _ => pow_nonneg hDpos.le i
    nlinarith
  intro x
  calc Spec.rwMass G ℓ x X
      = ∑ y ∈ X, Spec.rwPow G ℓ x y * 1 := by simp [Spec.rwMass]
    _ ≤ ∑ y ∈ X, Spec.rwPow G ℓ x y *
          (∑ i ∈ Finset.range (u + 1), D_max ^ i * Spec.rwMass G i y A) := by
        refine Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hpt y hy) (l71_rwPow_nonneg G ℓ x y)
    _ ≤ ∑ y : V, Spec.rwPow G ℓ x y *
          (∑ i ∈ Finset.range (u + 1), D_max ^ i * Spec.rwMass G i y A) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun y _ _ => ?_
        exact mul_nonneg (l71_rwPow_nonneg G ℓ x y)
          (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hDpos.le i) (l71_rwMass_nonneg G i y A))
    _ = ∑ i ∈ Finset.range (u + 1), D_max ^ i * Spec.rwMass G (ℓ + i) x A := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold Spec.rwMass
        simp_rw [l71_rwPow_add G ℓ i x, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ i ∈ Finset.range (u + 1), D_max ^ i * β := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hshift : Spec.rwMass G (ℓ + i) x A ≤ β := by
          rw [Nat.add_comm]
          exact rwMassLe_add_left G hdeg_pos hA x
        exact mul_le_mul_of_nonneg_left hshift (pow_nonneg hDpos.le i)
    _ = (∑ i ∈ Finset.range (u + 1), D_max ^ i) * β := by rw [← Finset.sum_mul]
    _ ≤ D_max ^ (u + 1) * β := mul_le_mul_of_nonneg_right hgeom hβ0

omit [Fintype V] in
private lemma bipartite_walk_parity {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) :
    ∀ {u v : V} (p : H.Walk u v), (u ∈ L ↔ v ∈ L) ↔ Even p.length
  | u, _, SimpleGraph.Walk.nil => by simp
  | u, v, SimpleGraph.Walk.cons (v := w) hadj q => by
    have hflip : (u ∈ L ↔ w ∉ L) := by
      constructor
      · intro hu
        exact hbip.not_mem_left_of_mem_right (hbip.adj_mem_right_of_mem_left hadj hu)
      · intro hw
        exact hbip.adj_mem_left_of_mem_right hadj.symm ((hbip.mem_right_iff_not_mem_left w).mpr hw)
    have ih := bipartite_walk_parity hbip q
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    tauto

omit [Fintype V] in
private lemma edist_adj_ne_self_of_bipartite {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {y z w : V} {r : ℕ}
    (hz : H.edist y z = (r : ℕ∞)) (hadj : H.Adj z w) :
    H.edist y w = ((r + 1 : ℕ) : ℕ∞) ∨ (1 ≤ r ∧ H.edist y w = ((r - 1 : ℕ) : ℕ∞)) := by
  have h1 : H.edist y w ≤ (r : ℕ∞) + 1 :=
    H.edist_triangle.trans (by rw [hz, H.edist_eq_one_iff_adj.mpr hadj])
  have h2 : (r : ℕ∞) ≤ H.edist y w + 1 := by
    calc (r : ℕ∞) = H.edist y z := hz.symm
      _ ≤ H.edist y w + H.edist w z := H.edist_triangle
      _ = H.edist y w + 1 := by rw [H.edist_eq_one_iff_adj.mpr hadj.symm]
  cases hyw : H.edist y w with
  | top =>
    rw [hyw] at h1
    simp at h1
  | coe m =>
    rw [hyw] at h1 h2
    have hm1 : m ≤ r + 1 := Nat.cast_le.mp (by simpa using h1)
    have hm2 : r ≤ m + 1 := Nat.cast_le.mp (by simpa using h2)
    have hne : m ≠ r := by
      intro hmr
      subst hmr
      obtain ⟨pz, hpz⟩ := H.exists_walk_of_edist_eq_coe hz
      obtain ⟨pw, hpw⟩ := H.exists_walk_of_edist_eq_coe hyw
      have hparz := bipartite_walk_parity hbip pz
      have hparw := bipartite_walk_parity hbip pw
      have hpar_edge := bipartite_walk_parity hbip (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      rw [hpz] at hparz
      rw [hpw] at hparw
      have hzeq : (y ∈ L ↔ z ∈ L) ↔ (y ∈ L ↔ w ∈ L) := hparz.trans hparw.symm
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hpar_edge
      have hodd : ¬ (z ∈ L ↔ w ∈ L) := fun hzw => Nat.not_even_one (hpar_edge.mp hzw)
      apply hodd
      by_cases hy : y ∈ L
      · exact ⟨fun hzL => (hzeq.mp (iff_of_true hy hzL)).mp hy,
               fun hwL => (hzeq.mpr (iff_of_true hy hwL)).mp hy⟩
      · exact ⟨fun hzL => by_contra fun hwL => hy ((hzeq.mpr (iff_of_false hy hwL)).mpr hzL),
               fun hwL => by_contra fun hzL => hy ((hzeq.mp (iff_of_false hy hzL)).mpr hwL)⟩
    by_cases hm_eq : m = r + 1
    · left; exact congrArg (Nat.cast : ℕ → ℕ∞) hm_eq
    · right
      have hr1 : 1 ≤ r := by omega
      have hmp : m = r - 1 := by omega
      exact ⟨hr1, congrArg (Nat.cast : ℕ → ℕ∞) hmp⟩

omit [Fintype V] in
private lemma unique_pred_of_girthGt {H : SimpleGraph V} {ℓ r : ℕ}
    (hgirth : Spec.girthGt H (2 * ℓ)) {y z w₁ w₂ : V}
    (hr1 : 1 ≤ r) (hrl : r ≤ ℓ)
    (hz : H.edist y z = (r : ℕ∞))
    (h1 : H.Adj z w₁) (hw₁ : H.edist y w₁ = ((r - 1 : ℕ) : ℕ∞))
    (h2 : H.Adj z w₂) (hw₂ : H.edist y w₂ = ((r - 1 : ℕ) : ℕ∞)) :
    w₁ = w₂ := by
  by_contra hne
  obtain ⟨q₁, hq₁⟩ := H.exists_walk_of_edist_eq_coe hw₁
  obtain ⟨q₂, hq₂⟩ := H.exists_walk_of_edist_eq_coe hw₂
  let q₁' : H.Walk y w₁ := q₁.toPath
  let q₂' : H.Walk y w₂ := q₂.toPath
  have hq₁'_len : q₁'.length ≤ r - 1 := q₁.length_bypass_le_length.trans hq₁.le
  have hq₂'_len : q₂'.length ≤ r - 1 := q₂.length_bypass_le_length.trans hq₂.le
  have hz_not1 : z ∉ q₁'.support := by
    intro hmem
    have hle : H.edist y z ≤ (q₁'.takeUntil z hmem).length := H.edist_le _
    have hlen : (q₁'.takeUntil z hmem).length ≤ r - 1 :=
      (q₁'.length_takeUntil_le_length hmem).trans hq₁'_len
    rw [hz] at hle
    have hnat : r ≤ (q₁'.takeUntil z hmem).length := Nat.cast_le.mp hle
    omega
  have hz_not2 : z ∉ q₂'.support := by
    intro hmem
    have hle : H.edist y z ≤ (q₂'.takeUntil z hmem).length := H.edist_le _
    have hlen : (q₂'.takeUntil z hmem).length ≤ r - 1 :=
      (q₂'.length_takeUntil_le_length hmem).trans hq₂'_len
    rw [hz] at hle
    have hnat : r ≤ (q₂'.takeUntil z hmem).length := Nat.cast_le.mp hle
    omega
  let p₁ : H.Walk z y := SimpleGraph.Walk.cons h1 q₁'.reverse
  let p₂ : H.Walk z y := SimpleGraph.Walk.cons h2 q₂'.reverse
  have hp₁ : p₁.IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff h1 q₁'.reverse).mpr ⟨q₁.toPath.isPath.reverse, by simpa using hz_not1⟩
  have hp₂ : p₂.IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff h2 q₂'.reverse).mpr ⟨q₂.toPath.isPath.reverse, by simpa using hz_not2⟩
  have hp_ne : p₁ ≠ p₂ := fun heq =>
    hne (by simpa [p₁, p₂] using congrArg SimpleGraph.Walk.snd heq)
  obtain ⟨v₀, _, _, c, hc_cyc, hc_len⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hp_ne
  have hgt := hgirth v₀ c hc_cyc
  have hp₁_len : p₁.length ≤ r := by simp [p₁]; omega
  have hp₂_len : p₂.length ≤ r := by simp [p₂]; omega
  omega

/-- Tree-ball `L^∞` row bound for Step 7 of Lemma 7.1: if `H` is bipartite with
`girthGt H (2 * ℓ)` and minimum degree `≥ d_min ≥ 1`, then
`rwPow H ℓ x y ≤ (2 / √d_min)^ℓ` for all `x, y : V`. -/
theorem rwPow_le_of_girthGt {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} (hbip : BipartiteParts H L R)
    {ℓ : ℕ} {d_min : ℝ} (hd_min : 1 ≤ d_min)
    (hgirth : Spec.girthGt H (2 * ℓ))
    (hdeg : ∀ v : V, d_min ≤ (H.degree v : ℝ)) (x y : V) :
    Spec.rwPow H ℓ x y ≤ (2 / Real.sqrt d_min) ^ ℓ := by
  let α : ℝ := 1 / Real.sqrt d_min
  have hsqrt_pos : 0 < Real.sqrt d_min := Real.sqrt_pos.mpr (by linarith)
  have hα_pos : 0 < α := one_div_pos.mpr hsqrt_pos
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hsqrt_pos, Real.le_sqrt zero_le_one (by linarith)]
    linarith
  have hα_sq : α ^ 2 = 1 / d_min := by
    dsimp only [α]
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have hmain : ∀ k : ℕ, k ≤ ℓ → ∀ z : V,
      Spec.rwPow H k z y ≤
        if H.edist y z ≤ (k : ℕ∞) then (2 * α) ^ k * α ^ (H.dist y z) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ z
      by_cases hzy : z = y
      · subst hzy
        simp [Spec.rwPow]
      · have hgt : ¬ H.edist y z ≤ (0 : ℕ∞) := by
          simp [SimpleGraph.edist_eq_zero_iff, Ne.symm hzy]
        simp [Spec.rwPow, hzy, hgt]
    | succ k ih =>
      intro hk z
      have hih := ih (by omega)
      have hdeg_pos : (0 : ℝ) < (H.degree z : ℝ) := lt_of_lt_of_le (by linarith) (hdeg z)
      by_cases hle : H.edist y z ≤ ((k + 1 : ℕ) : ℕ∞)
      · simp only [hle, ↓reduceIte]
        cases hyz : H.edist y z with
        | top =>
          rw [hyz] at hle
          simp at hle
        | coe r =>
          have hr_le : r ≤ k + 1 := Nat.cast_le.mp (by rwa [hyz] at hle)
          have hdist_eq : H.dist y z = r := by
            rw [SimpleGraph.dist, hyz, ENat.toNat_natCast]
          rw [hdist_eq]
          have hstep_eq :
              Spec.rwPow H (k + 1) z y =
                (∑ w ∈ H.neighborFinset z, Spec.rwPow H k w y) / (H.degree z : ℝ) := by
            change ∑ w : V, Spec.rwStep H z w * Spec.rwPow H k w y = _
            have hfilt : Finset.univ.filter (fun w => H.Adj z w) = H.neighborFinset z := by
              ext w; simp [SimpleGraph.mem_neighborFinset]
            have hsum_ite :
                ∑ w : V, Spec.rwStep H z w * Spec.rwPow H k w y =
                  ∑ w ∈ H.neighborFinset z, (1 / (H.degree z : ℝ)) * Spec.rwPow H k w y := by
              rw [← hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun w _ => ?_
              unfold Spec.rwStep
              split_ifs <;> simp
            rw [hsum_ite, ← Finset.mul_sum, one_div_mul_eq_div]
          rw [hstep_eq, div_le_iff₀ hdeg_pos]
          by_cases hr0 : r = 0
          · subst hr0
            have hsum_le :
                ∑ w ∈ H.neighborFinset z, Spec.rwPow H k w y ≤
                  ∑ _w ∈ H.neighborFinset z, ((2 * α) ^ k * α) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hadj : H.Adj z w := (SimpleGraph.mem_neighborFinset H z w).mp hw
              have hyz0 : y = z := H.edist_eq_zero_iff.mp (by simpa using hyz)
              have hyw1 : H.edist y w = 1 := by rw [hyz0, H.edist_eq_one_iff_adj.mpr hadj]
              have hdw1 : H.dist y w = 1 := by simp [SimpleGraph.dist, hyw1]
              have hbw := hih w
              by_cases h1k : H.edist y w ≤ (k : ℕ∞)
              · simp only [h1k, ↓reduceIte, hdw1, pow_one] at hbw
                exact hbw
              · simp only [h1k, ↓reduceIte] at hbw
                exact hbw.trans (by positivity)
            calc ∑ w ∈ H.neighborFinset z, Spec.rwPow H k w y
                ≤ ∑ _w ∈ H.neighborFinset z, ((2 * α) ^ k * α) := hsum_le
              _ = (H.degree z : ℝ) * ((2 * α) ^ k * α) := by
                  rw [Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree]
              _ ≤ (2 * α) ^ (k + 1) * α ^ 0 * (H.degree z : ℝ) := by
                  rw [pow_succ, pow_zero, mul_one]
                  have : (0 : ℝ) ≤ (2 * α) ^ k * α * (H.degree z : ℝ) := by positivity
                  linarith
          · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
            let preds := (H.neighborFinset z).filter (fun w => H.edist y w = ((r - 1 : ℕ) : ℕ∞))
            let succs := (H.neighborFinset z).filter (fun w => H.edist y w ≠ ((r - 1 : ℕ) : ℕ∞))
            have hsplit :
                ∑ w ∈ H.neighborFinset z, Spec.rwPow H k w y =
                  ∑ w ∈ preds, Spec.rwPow H k w y + ∑ w ∈ succs, Spec.rwPow H k w y := by
              rw [Finset.sum_filter_add_sum_filter_not]
            have hpred_card : preds.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro w₁ hw₁ w₂ hw₂
              rcases Finset.mem_filter.mp hw₁ with ⟨h1, hd1⟩
              rcases Finset.mem_filter.mp hw₂ with ⟨h2, hd2⟩
              exact unique_pred_of_girthGt hgirth hr1 (by omega) hyz
                ((SimpleGraph.mem_neighborFinset H z w₁).mp h1) hd1
                ((SimpleGraph.mem_neighborFinset H z w₂).mp h2) hd2
            have hpred_sum :
                ∑ w ∈ preds, Spec.rwPow H k w y ≤ (2 * α) ^ k * α ^ (r - 1) := by
              calc ∑ w ∈ preds, Spec.rwPow H k w y
                  ≤ ∑ _w ∈ preds, ((2 * α) ^ k * α ^ (r - 1)) := by
                    refine Finset.sum_le_sum fun w hw => ?_
                    have hdw : H.edist y w = ((r - 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hw).2
                    have hdistw : H.dist y w = r - 1 := by rw [SimpleGraph.dist, hdw, ENat.toNat_natCast]
                    have hbw := hih w
                    by_cases hwk : H.edist y w ≤ (k : ℕ∞)
                    · simp only [hwk, ↓reduceIte, hdistw] at hbw; exact hbw
                    · simp only [hwk, ↓reduceIte] at hbw; exact hbw.trans (by positivity)
                _ = (preds.card : ℝ) * ((2 * α) ^ k * α ^ (r - 1)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 1 * ((2 * α) ^ k * α ^ (r - 1)) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hpred_card) (by positivity)
                _ = (2 * α) ^ k * α ^ (r - 1) := one_mul _
            have hsucc_sum :
                ∑ w ∈ succs, Spec.rwPow H k w y ≤
                  (H.degree z : ℝ) * ((2 * α) ^ k * α ^ (r + 1)) := by
              have hsub : succs.card ≤ H.degree z := by
                rw [← H.card_neighborFinset_eq_degree]
                exact Finset.card_le_card (Finset.filter_subset _ _)
              calc ∑ w ∈ succs, Spec.rwPow H k w y
                  ≤ ∑ _w ∈ succs, ((2 * α) ^ k * α ^ (r + 1)) := by
                    refine Finset.sum_le_sum fun w hw => ?_
                    rcases Finset.mem_filter.mp hw with ⟨hadj, hne_pred⟩
                    have hcases := edist_adj_ne_self_of_bipartite hbip hyz
                      ((SimpleGraph.mem_neighborFinset H z w).mp hadj)
                    have hdw : H.edist y w = ((r + 1 : ℕ) : ℕ∞) := by
                      rcases hcases with h1 | ⟨_, h2⟩
                      · exact h1
                      · exact absurd h2 hne_pred
                    have hdistw : H.dist y w = r + 1 := by rw [SimpleGraph.dist, hdw, ENat.toNat_natCast]
                    have hbw := hih w
                    by_cases hwk : H.edist y w ≤ (k : ℕ∞)
                    · simp only [hwk, ↓reduceIte, hdistw] at hbw; exact hbw
                    · simp only [hwk, ↓reduceIte] at hbw; exact hbw.trans (by positivity)
                _ = (succs.card : ℝ) * ((2 * α) ^ k * α ^ (r + 1)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (H.degree z : ℝ) * ((2 * α) ^ k * α ^ (r + 1)) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) (by positivity)
            have hpred_to_deg :
                (2 * α) ^ k * α ^ (r - 1) ≤
                  (H.degree z : ℝ) * ((2 * α) ^ k * α ^ (r + 1)) := by
              have hpow : α ^ (r + 1) = α ^ 2 * α ^ (r - 1) := by
                have : r + 1 = 2 + (r - 1) := by omega
                rw [this, pow_add]
              rw [hpow, hα_sq]
              have hd_ge : 1 ≤ (H.degree z : ℝ) * (1 / d_min) := by
                rw [mul_one_div, one_le_div (by linarith)]
                exact hdeg z
              have hnn : 0 ≤ (2 * α) ^ k * α ^ (r - 1) := by positivity
              calc (2 * α) ^ k * α ^ (r - 1)
                  = 1 * ((2 * α) ^ k * α ^ (r - 1)) := (one_mul _).symm
                _ ≤ ((H.degree z : ℝ) * (1 / d_min)) * ((2 * α) ^ k * α ^ (r - 1)) :=
                    mul_le_mul_of_nonneg_right hd_ge hnn
                _ = (H.degree z : ℝ) * ((2 * α) ^ k * (1 / d_min * α ^ (r - 1))) := by ring
            rw [hsplit]
            have hgoal_eq :
                (2 * α) ^ (k + 1) * α ^ r * (H.degree z : ℝ) =
                  2 * ((H.degree z : ℝ) * ((2 * α) ^ k * α ^ (r + 1))) := by
              rw [pow_succ, pow_succ]
              ring
            linarith
      · simp only [hle, ↓reduceIte]
        have hzero : Spec.rwPow H (k + 1) z y = 0 := by
          unfold Spec.rwPow
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hadj : H.Adj z w
          · have hw_gt : ¬ H.edist y w ≤ (k : ℕ∞) := by
              intro hwk
              apply hle
              calc H.edist y z ≤ H.edist y w + H.edist w z := H.edist_triangle
                _ ≤ (k : ℕ∞) + 1 := by
                    rw [H.edist_eq_one_iff_adj.mpr hadj.symm]
                    exact add_le_add hwk le_rfl
                _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast
            have hbw := hih w
            simp only [hw_gt, ↓reduceIte] at hbw
            have h0 : Spec.rwPow H k w y = 0 := le_antisymm hbw (l71_rwPow_nonneg H k w y)
            rw [h0, mul_zero]
          · simp [Spec.rwStep, hadj]
        rw [hzero]
  have hfinal := hmain ℓ le_rfl x
  have h2α : 2 * α = 2 / Real.sqrt d_min := by dsimp only [α]; ring
  rw [h2α] at hfinal
  by_cases hle : H.edist y x ≤ (ℓ : ℕ∞)
  · simp only [hle, ↓reduceIte] at hfinal
    have hpow1 : α ^ (H.dist y x) ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    calc Spec.rwPow H ℓ x y ≤ (2 / Real.sqrt d_min) ^ ℓ * α ^ (H.dist y x) := hfinal
      _ ≤ (2 / Real.sqrt d_min) ^ ℓ * 1 := mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = (2 / Real.sqrt d_min) ^ ℓ := mul_one _
  · simp only [hle, ↓reduceIte] at hfinal
    exact hfinal.trans (by positivity)

end RandomWalkBasics

/-! ## Section 2: Sampling `J` via Lemmas 5.1 + 4.1, and `I` via Chernoff + Symmetric LLL -/

section SamplingIJ

lemma conditionP_of_iso {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {C T : ℝ} (hP : ConditionP G₁ C T) :
    ConditionP G₂ C T := by
  intro f
  obtain ⟨a, ha⟩ := hP (fun x => f (e x))
  refine ⟨a, ?_⟩
  have hdeg : ∀ x : V₁, G₁.degree x = G₂.degree (e x) := fun x => (e.degree_eq x).symm
  have hnorm : degNormSq G₂ (fun y => f y - a) = degNormSq G₁ (fun x => f (e x) - a) := by
    simp only [degNormSq_eq_sum_sq]
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun x _ => by rw [hdeg x]; rfl
  have henergy : dirichletEnergy G₂ f = dirichletEnergy G₁ (fun x => f (e x)) := by
    unfold dirichletEnergy localDirichlet
    congr 1
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_bij (fun y _ => e.symm y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact (e.map_rel_iff).mp (by simpa using hy)
    · intro y₁ _ y₂ _ h
      exact e.symm.injective h
    · intro x' hx'
      rw [SimpleGraph.mem_neighborFinset] at hx'
      refine ⟨e x', (SimpleGraph.mem_neighborFinset G₂ _ _).mpr ((e.map_rel_iff).mpr hx'), ?_⟩
      simp
    · intro y _
      simp
  rw [hnorm, henergy]
  exact ha

lemma girthGt_induceFinset {V : Type} {G : SimpleGraph V} {g : ℕ}
    (hg : Spec.girthGt G g) (S : Finset V) :
    Spec.girthGt (Spec.induceFinset G S) g := by
  intro u p hp
  let f : Spec.induceFinset G S →g G :=
    ⟨Subtype.val, fun h => h⟩
  have hcyc : (p.map f).IsCycle := hp.map Subtype.val_injective
  have hlen : (p.map f).length = p.length := SimpleGraph.Walk.length_map f p
  rw [← hlen]
  exact hg u.1 (p.map f) hcyc

/-- Step 1 of Lemma 7.1: apply `Spec.Prop_Lemma51` then `Spec.Prop_Lemma41` to extract a
nonempty set `J ⊆ V \ B` such that `H[J]` satisfies `(P)` and `P(x, J) ∈ [θ/3, 2θ]` for all `x`. -/
theorem lemma71_sample_J (h41 : Spec.Prop_Lemma41) (h51 : Spec.Prop_Lemma51)
    {δ ν C_P : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (hν0 : 0 < ν) (hν : ν < δ / 100)
    (hCP : 0 < C_P) :
    let θ : ℝ := δ / 20
    ∃ (η₀ C_P_J : ℝ) (d₀ : ℕ), 0 < η₀ ∧ η₀ ≤ 1 / 4 ∧ 1 ≤ C_P_J ∧ 64 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
          ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
              (B : Finset V),
              BipartiteParts H L R →
              (Fintype.card V : ℝ) ≤ Real.exp T →
              Spec.girthGt H (Nat.ceil (M_g * Real.log T)) →
              ConditionP H C_P T →
              ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
              (∀ x : V, Spec.rwMass H 1 x B ≤ η₀) →
              (∀ g ∈ Spec.spectralSubspace H ν,
                (∑ x ∈ B, localDirichlet H x g) ≤ η₀ * dirichletEnergy H g) →
              ∃ J : Finset V,
                J.Nonempty ∧
                Disjoint J B ∧
                ConditionP (Spec.induceFinset H J) C_P_J T ∧
                ∀ x : V, θ / 3 ≤ Spec.rwMass H 1 x J ∧ Spec.rwMass H 1 x J ≤ 2 * θ := by
  intro θ
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hν_lt_quarter : ν < 1 / 4 := by linarith
  have hν_lt_θ4 : ν < θ / 4 := by dsimp only [θ]; linarith
  obtain ⟨η₅₁, C_P1, C_ext, hη₅₁_pos, hη₅₁_lt, hCP1_pos, _, h51_app⟩ :=
    h51 (1 / 2) 2 ν C_P (by norm_num) (by norm_num) hν0 hν_lt_quarter hCP
  obtain ⟨C_P2, hCP2_pos, h41_row⟩ :=
    h41 (1 / 4) 2 θ ν C_P1 1 (by norm_num) (by norm_num) hθ0 hθ1 hν0 hν_lt_θ4 hCP1_pos le_rfl
  obtain ⟨D₀, hD0_ge, h41_app⟩ := h41_row (1 / 4) 2 2 (by norm_num) (by norm_num) (by norm_num)
  -- Choose `η₀ ≤ min(η₅₁, 1/4)` and `d₀` large enough so `d^(-1/40) ≤ 1/4` and `d^(-1/16) ≤ 1/4`
  let η₀ : ℝ := min η₅₁ (1 / 4)
  let d₀ : ℕ := max (max 64 (Nat.ceil D₀)) (2 ^ 80)
  refine ⟨η₀, max C_P2 1, d₀, lt_min hη₅₁_pos (by norm_num), min_le_right _ _,
    le_max_right _ _, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro d hd
  have hd_ge64 : 64 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd_geD0 : D₀ ≤ (d : ℝ) :=
    (Nat.le_ceil D₀).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd)
  have hd_ge280 : (2 : ℝ) ^ 80 ≤ (d : ℝ) := by
    have : 2 ^ 80 ≤ d := le_trans (le_max_right _ _) hd
    exact_mod_cast this
  obtain ⟨M_g, T₀, hMg_pos, hT0_ge, h41_d⟩ := h41_app (d : ℝ) hd_geD0
  refine ⟨M_g, T₀, hMg_pos, hT0_ge, ?_⟩
  intro T hT V _ _ _ H _ L R _ _ B hbip hcard hgirth hCP_H hCB_H hB_mass hB_dir
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Degree bounds on `H` from `ConditionB H L R d (d^(-1/40))`
  have hd40_le : (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ (d : ℝ) ^ (1 / 40 : ℝ) := by
      have h4eq : (4 : ℝ) = ((2 : ℝ) ^ (80 : ℝ)) ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_mul zero_le_two]
        norm_num
      rw [h4eq]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      simpa [Real.rpow_natCast] using hd_ge280
    rw [Real.rpow_neg hd_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hd_pos _) (by norm_num)]
    linarith
  have hd16_le : (d : ℝ) ^ (-(1 / 16 : ℝ)) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ (d : ℝ) ^ (1 / 16 : ℝ) := by
      have h4eq : (4 : ℝ) = ((2 : ℝ) ^ (32 : ℝ)) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_mul zero_le_two]
        norm_num
      rw [h4eq]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h32 : (2 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (80 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa [Real.rpow_natCast] using h32.trans hd_ge280
    rw [Real.rpow_neg hd_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hd_pos _) (by norm_num)]
    linarith
  have hdeg_H : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * (d : ℝ) := by
    intro x
    have hdb := hCB_H.degree_bounds hbip (Real.rpow_nonneg hd_pos.le _) (by linarith) x
    have hd40_nn : 0 ≤ (d : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_nonneg hd_pos.le _
    have hlo : (1 / 2 : ℝ) * (d : ℝ) ≤ (d : ℝ) / (1 + (d : ℝ) ^ (-(1 / 40 : ℝ))) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 : (1 / 2 : ℝ) * (1 + (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      linarith
    have hhi : (d : ℝ) / (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ 2 * (d : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (1 : ℝ) ≤ 2 * (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      linarith
    exact ⟨hlo.trans hdb.1, hdb.2.trans hhi⟩
  -- Step 1a: Apply `h51` to `H` and `B`
  have h51_res := h51_app (d : ℝ) T η₀ (by exact_mod_cast (by omega : 1 ≤ d)) (hT0_ge.trans hT)
    (lt_min hη₅₁_pos (by norm_num)) (min_le_left _ _) H B hdeg_H hCP_H hB_mass hB_dir
  let W : Finset V := Finset.univ \ B
  have hW_ne : W.Nonempty := h51_res.1
  have hCP_W : ConditionP (Spec.induceFinset H W) C_P1 T := h51_res.2.1
  have : Nonempty W := hW_ne.to_subtype
  -- Step 1b: Build `extraRows` on `W` from `N_H(x) \ B` for all `x : V`
  let rowOf : V → Finset W := fun x => Finset.univ.filter (fun w : W => H.Adj x w.1)
  let extraRows : Finset (Finset W) := Finset.univ.image rowOf
  have hrow_card_eq : ∀ x : V, (rowOf x).card = (H.neighborFinset x \ B).card := by
    intro x
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      have hadj : H.Adj x w.1 := (Finset.mem_filter.mp hw).2
      have hwB : w.1 ∉ B := (Finset.mem_sdiff.mp w.2).2
      exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H x w.1).mpr hadj, hwB⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hadj, hvB⟩
      have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩
      exact ⟨⟨v, hvW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset H x v).mp hadj⟩, rfl⟩
  have hrow_bounds : ∀ x : V,
      (3 / 4 : ℝ) * (H.degree x : ℝ) ≤ ((rowOf x).card : ℝ) ∧
        ((rowOf x).card : ℝ) ≤ (H.degree x : ℝ) := by
    intro x
    rw [hrow_card_eq x]
    have hpart : (H.neighborFinset x \ B).card + (H.neighborFinset x ∩ B).card = H.degree x := by
      rw [Finset.card_sdiff_add_card_inter, H.card_neighborFinset_eq_degree]
    have hdeg_pos : (0 : ℝ) < (H.degree x : ℝ) := lt_of_lt_of_le (by positivity) (hdeg_H x).1
    have hB_le : ((H.neighborFinset x ∩ B).card : ℝ) ≤ (1 / 4 : ℝ) * (H.degree x : ℝ) := by
      have hm := hB_mass x
      rw [rwMass_one_eq] at hm
      have hη_le : η₀ ≤ 1 / 4 := min_le_right _ _
      rw [div_le_iff₀ hdeg_pos] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hη_le hdeg_pos.le)
    have hpartR : ((H.neighborFinset x \ B).card : ℝ) + ((H.neighborFinset x ∩ B).card : ℝ) =
        (H.degree x : ℝ) := by exact_mod_cast hpart
    have hnn : (0 : ℝ) ≤ ((H.neighborFinset x ∩ B).card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hdeg_W : ∀ w : W,
      (1 / 4 : ℝ) * (d : ℝ) ≤ ((Spec.induceFinset H W).degree w : ℝ) ∧
        ((Spec.induceFinset H W).degree w : ℝ) ≤ 2 * (d : ℝ) := by
    intro w
    have hdw_eq : (Spec.induceFinset H W).degree w = (rowOf w.1).card := by
      rw [← (Spec.induceFinset H W).card_neighborFinset_eq_degree]
      congr 1
      ext u
      simp [rowOf, SimpleGraph.mem_neighborFinset]
    rw [hdw_eq]
    have hrb := hrow_bounds w.1
    have hdh := hdeg_H w.1
    constructor <;> linarith
  have hextra_card : ∀ A ∈ extraRows,
      (1 / 4 : ℝ) * (d : ℝ) ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ 2 * (d : ℝ) := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    have hrb := hrow_bounds x
    have hdh := hdeg_H x
    constructor <;> linarith
  have hextra_inc : ∀ w : W,
      ((extraRows.filter (fun A => w ∈ A)).card : ℝ) ≤ 2 * (d : ℝ) := by
    intro w
    have hsub : extraRows.filter (fun A => w ∈ A) ⊆ (H.neighborFinset w.1).image rowOf := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAimg, hwA⟩
      rcases Finset.mem_image.mp hAimg with ⟨x, _, rfl⟩
      have hadj : H.Adj x w.1 := (Finset.mem_filter.mp hwA).2
      exact Finset.mem_image.mpr ⟨x, (SimpleGraph.mem_neighborFinset H w.1 x).mpr hadj.symm, rfl⟩
    have hle : (extraRows.filter (fun A => w ∈ A)).card ≤ H.degree w.1 := by
      calc (extraRows.filter (fun A => w ∈ A)).card
          ≤ ((H.neighborFinset w.1).image rowOf).card := Finset.card_le_card hsub
        _ ≤ (H.neighborFinset w.1).card := Finset.card_image_le
        _ = H.degree w.1 := H.card_neighborFinset_eq_degree w.1
    exact (by exact_mod_cast hle : ((extraRows.filter (fun A => w ∈ A)).card : ℝ) ≤ (H.degree w.1 : ℝ)).trans
      (hdeg_H w.1).2
  -- Apply `h41_d` on `H[W]` with singleton block partition and constant `p = θ`
  let bpW := BlockPartition.singletons (hbip.induce (W : Set V))
  have hcardW : (Fintype.card W : ℝ) ≤ Real.exp T := by
    have hle : Fintype.card W ≤ Fintype.card V := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ W
    exact (by exact_mod_cast hle : (Fintype.card W : ℝ) ≤ (Fintype.card V : ℝ)).trans hcard
  have hcycleW : bpW.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) :=
    BlockPartition.SatisfiesCycleCond.of_no_short_cycle bpW (girthGt_induceFinset hgirth W)
  obtain ⟨S, hS_ne, _, hCP_S, hconst⟩ :=
    h41_d T hT (Spec.induceFinset H W) (Spec.induceLeft L W) (Spec.induceRight R W)
      bpW (fun _ => θ) extraRows hcardW hcycleW hdeg_W hCP_W (fun _ => ⟨le_rfl, hθ1⟩)
      hextra_card hextra_inc
  have hS_rows := (hconst θ (fun _ => rfl)).1
  let J : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ_ne : J.Nonempty := hS_ne.map
  have hJ_disj : Disjoint J B := by
    rw [Finset.disjoint_left]
    intro v hvJ
    rcases Finset.mem_map.mp hvJ with ⟨w, _, rfl⟩
    exact (Finset.mem_sdiff.mp w.2).2
  -- Transfer `ConditionP` from `induceFinset (induceFinset H W) S` to `induceFinset H J`
  have hCP_J : ConditionP (Spec.induceFinset H J) (max C_P2 1) T := by
    let e : Spec.induceFinset (Spec.induceFinset H W) S ≃g Spec.induceFinset H J :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          have hyW : y.1 ∈ W := by
            rcases Finset.mem_map.mp y.2 with ⟨w, _, hw⟩
            exact hw ▸ w.2
          have hyS : (⟨y.1, hyW⟩ : W) ∈ S := by
            rcases Finset.mem_map.mp y.2 with ⟨w, hwS, hw⟩
            have : w = ⟨y.1, hyW⟩ := Subtype.ext hw
            exact this ▸ hwS
          ⟨⟨y.1, hyW⟩, hyS⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl
        map_rel_iff' := by intro a b; rfl }
    have hCP_J2 : ConditionP (Spec.induceFinset H J) C_P2 T := conditionP_of_iso e hCP_S
    exact hCP_J2.mono_const (mul_le_mul_of_nonneg_right (le_max_left C_P2 1) (sq_nonneg T))
  refine ⟨J, hJ_ne, hJ_disj, hCP_J, ?_⟩
  intro x
  have hrow_in : rowOf x ∈ extraRows := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hdev := hS_rows (rowOf x) hrow_in
  have hinter_card : (rowOf x ∩ S).card = (H.neighborFinset x ∩ J).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwrow, hwS⟩
      have hadj : H.Adj x w.1 := (Finset.mem_filter.mp hwrow).2
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset H x w.1).mpr hadj, Finset.mem_map.mpr ⟨w, hwS, rfl⟩⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hadj, hvJ⟩
      rcases Finset.mem_map.mp hvJ with ⟨w, hwS, rfl⟩
      exact ⟨w, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, (SimpleGraph.mem_neighborFinset H x w.1).mp hadj⟩,
          hwS⟩, rfl⟩
  have hsum_eq : (∑ _y ∈ rowOf x ∩ S, (1 : ℝ) / θ) = ((H.neighborFinset x ∩ J).card : ℝ) / θ := by
    rw [Finset.sum_const, nsmul_eq_mul, hinter_card, mul_one_div]
  rw [hsum_eq] at hdev
  have habs := abs_le.mp hdev
  have hrow_pos : (0 : ℝ) ≤ ((rowOf x).card : ℝ) := Nat.cast_nonneg _
  have hlo_card : (3 / 4 : ℝ) * θ * ((rowOf x).card : ℝ) ≤ ((H.neighborFinset x ∩ J).card : ℝ) := by
    have h1 : (1 - (d : ℝ) ^ (-(1 / 16 : ℝ))) * ((rowOf x).card : ℝ) ≤
        ((H.neighborFinset x ∩ J).card : ℝ) / θ := by linarith
    have h2 : (3 / 4 : ℝ) * ((rowOf x).card : ℝ) ≤ ((H.neighborFinset x ∩ J).card : ℝ) / θ :=
      (mul_le_mul_of_nonneg_right (by linarith : (3 / 4 : ℝ) ≤ 1 - (d : ℝ) ^ (-(1 / 16 : ℝ))) hrow_pos).trans h1
    rwa [le_div_iff₀ hθ0, mul_comm, ← mul_assoc, mul_comm θ] at h2
  have hhi_card : ((H.neighborFinset x ∩ J).card : ℝ) ≤ (5 / 4 : ℝ) * θ * ((rowOf x).card : ℝ) := by
    have h1 : ((H.neighborFinset x ∩ J).card : ℝ) / θ ≤
        (1 + (d : ℝ) ^ (-(1 / 16 : ℝ))) * ((rowOf x).card : ℝ) := by linarith
    have h2 : ((H.neighborFinset x ∩ J).card : ℝ) / θ ≤ (5 / 4 : ℝ) * ((rowOf x).card : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith : 1 + (d : ℝ) ^ (-(1 / 16 : ℝ)) ≤ 5 / 4) hrow_pos)
    rwa [div_le_iff₀ hθ0, mul_comm _ θ, ← mul_assoc, mul_comm θ] at h2
  have hrb := hrow_bounds x
  have hdeg_pos : (0 : ℝ) < (H.degree x : ℝ) := lt_of_lt_of_le (by positivity) (hdeg_H x).1
  rw [rwMass_one_eq]
  constructor
  · rw [le_div_iff₀ hdeg_pos]
    have h1 : (3 / 4 : ℝ) * θ * ((3 / 4 : ℝ) * (H.degree x : ℝ)) ≤
        (3 / 4 : ℝ) * θ * ((rowOf x).card : ℝ) :=
      mul_le_mul_of_nonneg_left hrb.1 (by positivity)
    have h2 : θ / 3 * (H.degree x : ℝ) ≤ (3 / 4 : ℝ) * θ * ((3 / 4 : ℝ) * (H.degree x : ℝ)) := by
      have : (0 : ℝ) ≤ θ * (H.degree x : ℝ) := by positivity
      linarith
    exact h2.trans (h1.trans hlo_card)
  · rw [div_le_iff₀ hdeg_pos]
    have h1 : (5 / 4 : ℝ) * θ * ((rowOf x).card : ℝ) ≤ (5 / 4 : ℝ) * θ * (H.degree x : ℝ) :=
      mul_le_mul_of_nonneg_left hrb.2 (by positivity)
    have h2 : (5 / 4 : ℝ) * θ * (H.degree x : ℝ) ≤ 2 * θ * (H.degree x : ℝ) := by
      have : (0 : ℝ) ≤ θ * (H.degree x : ℝ) := by positivity
      linarith
    exact (hhi_card.trans h1).trans h2

/-- Step 2 of Lemma 7.1: independent Bernoulli(`θ`) sampling on `V \ (B ∪ J)` combined with
two-sided Chernoff and the symmetric Lovasz Local Lemma yields `I` disjoint from `B ∪ J`
with `P(x, I) ∈ [θ/3, 2θ]` for all `x`. -/
theorem lemma71_sample_I {θ η₀ : ℝ} (hθ0 : 0 < θ) (hθ_le : θ ≤ 1 / 40)
    (hη_le : η₀ ≤ 1 / 4) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (H : SimpleGraph V) [DecidableRel H.Adj]
          (B J : Finset V),
          (∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * (d : ℝ)) →
          Disjoint J B →
          (∀ x : V, Spec.rwMass H 1 x B ≤ η₀) →
          (∀ x : V, Spec.rwMass H 1 x J ≤ 2 * θ) →
          ∃ I : Finset V,
            Disjoint I B ∧
            Disjoint I J ∧
            ∀ x : V, θ / 3 ≤ Spec.rwMass H 1 x I ∧ Spec.rwMass H 1 x I ≤ 2 * θ := by
  let d₀ : ℕ := max 16 (Nat.ceil (180 * (192 : ℝ) ^ 3 / θ ^ 3) + 1)
  refine ⟨d₀, le_max_left _ _, ?_⟩
  intro d hd V _ _ H _ B J hdeg hJB hB_mass hJ_mass
  have hd_ge16 : 16 ≤ d := le_trans (le_max_left _ _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let U : Finset V := Finset.univ \ (B ∪ J)
  have hθ1 : θ ≤ 1 := by linarith
  let Q : V → FinProbSpace Bool := fun _ => FinProbSpace.bernoulli θ hθ0.le hθ1
  let P := FinProbSpace.pi Q
  let supp : V → Finset V := fun x => H.neighborFinset x ∩ U
  have hsupp_card : ∀ x : V,
      (1 / 2 : ℝ) * (H.degree x : ℝ) ≤ ((supp x).card : ℝ) ∧
        ((supp x).card : ℝ) ≤ (H.degree x : ℝ) := by
    intro x
    have hdeg_pos : (0 : ℝ) < (H.degree x : ℝ) := lt_of_lt_of_le (by positivity) (hdeg x).1
    have hB_le : ((H.neighborFinset x ∩ B).card : ℝ) ≤ (1 / 4 : ℝ) * (H.degree x : ℝ) := by
      have hm := hB_mass x
      rw [rwMass_one_eq, div_le_iff₀ hdeg_pos] at hm
      nlinarith
    have hJ_le : ((H.neighborFinset x ∩ J).card : ℝ) ≤ (2 * θ) * (H.degree x : ℝ) := by
      have hm := hJ_mass x
      rw [rwMass_one_eq, div_le_iff₀ hdeg_pos] at hm
      exact hm
    have hpart : (supp x).card + (H.neighborFinset x ∩ (B ∪ J)).card = H.degree x := by
      have h1 : supp x = H.neighborFinset x \ (B ∪ J) := by
        ext v
        simp [supp, U, Finset.mem_inter, Finset.mem_sdiff]
      rw [h1, Finset.card_sdiff_add_card_inter, H.card_neighborFinset_eq_degree]
    have hBJ : (H.neighborFinset x ∩ (B ∪ J)).card =
        (H.neighborFinset x ∩ B).card + (H.neighborFinset x ∩ J).card := by
      rw [Finset.inter_union_distrib_left]
      exact Finset.card_union_of_disjoint (hJB.symm.mono inf_le_right inf_le_right)
    have hpartR : ((supp x).card : ℝ) + ((H.neighborFinset x ∩ B).card : ℝ) +
        ((H.neighborFinset x ∩ J).card : ℝ) = (H.degree x : ℝ) := by
      have : (supp x).card + (H.neighborFinset x ∩ B).card +
          (H.neighborFinset x ∩ J).card = H.degree x := by omega
      exact_mod_cast this
    have hle : ((supp x).card : ℝ) ≤ (H.degree x : ℝ) := by
      have h1 : (0 : ℝ) ≤ ((H.neighborFinset x ∩ B).card : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ ((H.neighborFinset x ∩ J).card : ℝ) := Nat.cast_nonneg _
      linarith
    exact ⟨by nlinarith, hle⟩
  let X_rv : V → V → (V → Bool) → ℝ := fun x v f =>
    if v ∈ supp x then (if f v then 1 else 0) else 0
  let bad : V → Finset (V → Bool) := fun x =>
    Finset.univ.filter (fun f =>
      (1 / 4 : ℝ) * (θ * ((supp x).card : ℝ)) ≤
        |(∑ v : V, X_rv x v f) - θ * ((supp x).card : ℝ)|)
  let Γ : V → Finset V := fun x =>
    Finset.univ.filter (fun y => y ≠ x ∧ ¬ Disjoint (supp x) (supp y))
  -- Dependency degree `|Γ x| ≤ 4 * d^2`
  have hΓ_card : ∀ x : V, (Γ x).card ≤ 4 * d ^ 2 := by
    intro x
    have hsub : Γ x ⊆ (H.neighborFinset x).biUnion (fun w => H.neighborFinset w) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨_, _, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwx, hwy⟩
      rw [Finset.mem_biUnion]
      refine ⟨w, (Finset.mem_inter.mp hwx).1, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ((SimpleGraph.mem_neighborFinset H y w).mp (Finset.mem_inter.mp hwy).1).symm
    have hcard_le : (Γ x).card ≤ ∑ w ∈ H.neighborFinset x, H.degree w := by
      calc (Γ x).card
          ≤ ((H.neighborFinset x).biUnion (fun w => H.neighborFinset w)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ w ∈ H.neighborFinset x, (H.neighborFinset w).card := Finset.card_biUnion_le
        _ = ∑ w ∈ H.neighborFinset x, H.degree w := by
            refine Finset.sum_congr rfl fun w _ => H.card_neighborFinset_eq_degree w
    have hdeg_nat : ∀ v : V, H.degree v ≤ 2 * d := by
      intro v
      have h := (hdeg v).2
      exact_mod_cast h
    calc (Γ x).card
        ≤ ∑ w ∈ H.neighborFinset x, H.degree w := hcard_le
      _ ≤ ∑ _w ∈ H.neighborFinset x, (2 * d) := Finset.sum_le_sum fun w _ => hdeg_nat w
      _ = H.degree x * (2 * d) := by
          rw [Finset.sum_const, smul_eq_mul, H.card_neighborFinset_eq_degree]
      _ ≤ (2 * d) * (2 * d) := Nat.mul_le_mul_right _ (hdeg_nat x)
      _ = 4 * d ^ 2 := by ring
  -- LLL independence
  have hind : ∀ x (S : Finset V), Disjoint S (insert x (Γ x)) →
      P.prob (bad x ∩ avoid bad S) = P.prob (bad x) * P.prob (avoid bad S) := by
    refine pi_lll_indep Q bad supp Γ ?_ ?_
    · intro x f₁ f₂ hEq
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : ∑ v : V, X_rv x v f₁ = ∑ v : V, X_rv x v f₂ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [X_rv]
        by_cases hv : v ∈ supp x
        · simp only [hv, ↓reduceIte, hEq v hv]
        · simp only [hv, ↓reduceIte]
      rw [hsum]
    · intro x y hy
      by_contra hnd
      apply hy
      by_cases hyx : y = x
      · exact Finset.mem_insert.mpr (Or.inl hyx)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx, hnd⟩))
  -- Individual bad-event probability via `chernoff_two_sided`
  let p_bad : ℝ := 2 * Real.exp (-(θ * (d : ℝ) / 192))
  have hp_bound : ∀ x : V, P.prob (bad x) ≤ p_bad := by
    intro x
    have hmut : P.MutuallyIndep (X_rv x) :=
      FinProbSpace.pi_mutuallyIndep Q (fun v b => if v ∈ supp x then (if b then 1 else 0) else 0)
    have h0 : ∀ v f, 0 ≤ X_rv x v f := by
      intro v f; dsimp only [X_rv]; split_ifs <;> norm_num
    have h1 : ∀ v f, X_rv x v f ≤ 1 := by
      intro v f; dsimp only [X_rv]; split_ifs <;> norm_num
    have hexp_sum : ∑ v : V, P.expect (X_rv x v) = θ * ((supp x).card : ℝ) := by
      have hpt : ∀ v : V, P.expect (X_rv x v) = if v ∈ supp x then θ else 0 := by
        intro v
        have hcoord := FinProbSpace.pi_expect_coord Q v
          (fun b => if v ∈ supp x then (if b then (1 : ℝ) else 0) else 0)
        change P.expect (X_rv x v) = _
        rw [hcoord]
        by_cases hv : v ∈ supp x
        · simp only [hv, ↓reduceIte]
          exact FinProbSpace.bernoulli_expect_ind hθ0.le hθ1
        · simp only [hv, ↓reduceIte]
          exact FinProbSpace.expect_const (Q v) 0
      simp_rw [hpt, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v => v ∈ supp x) = supp x := by ext v; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hch := chernoff_two_sided P (X_rv x) h0 h1 hmut (δ := 1 / 4) (by norm_num) (by norm_num)
    rw [hexp_sum] at hch
    have hmu_ge : θ * (d : ℝ) / 4 ≤ θ * ((supp x).card : ℝ) := by
      have hsc := (hsupp_card x).1
      have hdh := (hdeg x).1
      nlinarith
    have hexp_le : -(1 / 4 : ℝ) ^ 2 * (θ * ((supp x).card : ℝ)) / 3 ≤ -(θ * (d : ℝ) / 192) := by
      linarith
    exact hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
  -- Check LLL criterion `e * p_bad * (4 d^2 + 1) ≤ 1`
  have hepd : Real.exp 1 * p_bad * (((4 * d ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
    let z : ℝ := θ * (d : ℝ) / 192
    have hz_pos : 0 < z := by dsimp only [z]; positivity
    have hz3_le_exp : z ^ 3 / 6 ≤ Real.exp z := by
      have hsum := Real.sum_le_exp_of_nonneg hz_pos.le 4
      have hterm : z ^ 3 / (Nat.factorial 3 : ℝ) ≤
          ∑ i ∈ Finset.range 4, z ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i => z ^ i / (Nat.factorial i : ℝ))
          (fun i _ => div_nonneg (pow_nonneg hz_pos.le i) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (by omega))
      have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      linarith
    have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hpoly : ((4 * d ^ 2 : ℕ) : ℝ) + 1 ≤ 5 * (d : ℝ) ^ 2 := by
      push_cast
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        nlinarith
      linarith
    have hd_large : 180 * (192 : ℝ) ^ 3 / θ ^ 3 ≤ (d : ℝ) := by
      have hnat : Nat.ceil (180 * (192 : ℝ) ^ 3 / θ ^ 3) ≤ d :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hd)
      exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
    have hnum_le_z3 : 30 * (d : ℝ) ^ 2 ≤ z ^ 3 / 6 := by
      dsimp only [z]
      have h1 : 180 * (192 : ℝ) ^ 3 ≤ (d : ℝ) * θ ^ 3 :=
        (div_le_iff₀ (pow_pos hθ0 3)).mp hd_large
      have h2 : 180 * (192 : ℝ) ^ 3 * (d : ℝ) ^ 2 ≤ θ ^ 3 * (d : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (d : ℝ))
        linarith
      have hdiv : (192 : ℝ) ^ 3 * 6 > 0 := by positivity
      rw [div_pow, div_div, le_div_iff₀ hdiv]
      nlinarith
    have hmain_le : Real.exp 1 * (2 * Real.exp (-z)) * (((4 * d ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp z := Real.exp_pos z
      have h1 : Real.exp 1 * (2 * (Real.exp z)⁻¹) * (((4 * d ^ 2 : ℕ) : ℝ) + 1) ≤
          3 * (2 * (Real.exp z)⁻¹) * (5 * (d : ℝ) ^ 2) := by
        have ha : 0 ≤ Real.exp 1 * (2 * (Real.exp z)⁻¹) := by positivity
        have hb : 0 ≤ (2 * (Real.exp z)⁻¹) := by positivity
        calc Real.exp 1 * (2 * (Real.exp z)⁻¹) * (((4 * d ^ 2 : ℕ) : ℝ) + 1)
            ≤ Real.exp 1 * (2 * (Real.exp z)⁻¹) * (5 * (d : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hpoly ha
          _ ≤ 3 * (2 * (Real.exp z)⁻¹) * (5 * (d : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he_lt3.le hb) (by positivity)
      have h2 : 3 * (2 * (Real.exp z)⁻¹) * (5 * (d : ℝ) ^ 2) = 30 * (d : ℝ) ^ 2 / Real.exp z := by
        ring
      rw [h2] at h1
      have h3 : 30 * (d : ℝ) ^ 2 / Real.exp z ≤ 1 := by
        rw [div_le_one hexp_pos]
        exact hnum_le_z3.trans hz3_le_exp
      linarith
    exact hmain_le
  -- Apply symmetric LLL to obtain good sample `f : V → Bool`
  obtain ⟨f, hf_avoid, _⟩ := symmetric_lll_exists P bad Γ (4 * d ^ 2) p_bad hΓ_card hp_bound hepd hind
  let I : Finset V := U.filter (fun v => f v = true)
  have hIB : Disjoint I B := by
    rw [Finset.disjoint_left]
    intro v hvI
    have hvU : v ∈ U := (Finset.mem_filter.mp hvI).1
    exact fun hvB => (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left J hvB)
  have hIJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro v hvI
    have hvU : v ∈ U := (Finset.mem_filter.mp hvI).1
    exact fun hvJ => (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right B hvJ)
  refine ⟨I, hIB, hIJ, ?_⟩
  intro x
  have hnot_bad : f ∉ bad x := (mem_avoid.mp hf_avoid) x (Finset.mem_univ x)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_bad
  have hsum_eq : ∑ v : V, X_rv x v f = ((H.neighborFinset x ∩ I).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun v => v ∈ supp x ∧ f v = true) = H.neighborFinset x ∩ I := by
      ext v
      simp [supp, I, Finset.mem_inter, Finset.mem_filter, and_assoc]
    rw [← hfilt, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [X_rv]
    by_cases h1 : v ∈ supp x <;> by_cases h2 : f v = true <;> simp [h1, h2]
  rw [hsum_eq] at hnot_bad
  have habs := abs_lt.mp hnot_bad
  have hsc := hsupp_card x
  have hdeg_pos : (0 : ℝ) < (H.degree x : ℝ) := lt_of_lt_of_le (by positivity) (hdeg x).1
  rw [rwMass_one_eq]
  constructor
  · rw [le_div_iff₀ hdeg_pos]
    nlinarith
  · rw [div_le_iff₀ hdeg_pos]
    nlinarith

end SamplingIJ

/-! ## Section 3: Spectral Expansion of `P[X, X]` and Hall `b`-Star Disjoint Trees -/

section HallTrees

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma mem_ballFinset_succ_of_adj {H : SimpleGraph V} {a x y : V} {k : ℕ}
    (hx : x ∈ Spec.ballFinset H a k) (hadj : H.Adj x y) :
    y ∈ Spec.ballFinset H a (k + 1) := by
  simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  refine ⟨hx.1.trans hadj.reachable, ?_⟩
  have hstep : H.edist a y ≤ H.edist a x + 1 := by
    simpa [H.edist_eq_one_iff_adj.mpr hadj] using
      SimpleGraph.edist_triangle (G := H) (u := a) (v := x) (w := y)
  have hne1 := H.edist_ne_top_iff_reachable.mpr hx.1
  have hne2 := H.edist_ne_top_iff_reachable.mpr (hx.1.trans hadj.reachable)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne1
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne2
  change H.edist a x = (m : ℕ∞) at hm
  change H.edist a y = (n : ℕ∞) at hn
  rw [hm, hn] at hstep
  have hmn : n ≤ m + 1 := Nat.cast_le.mp (by simpa using hstep)
  simp only [SimpleGraph.dist, hm, hn, ENat.toNat_natCast] at hx ⊢
  omega

private lemma principalSubmatrix_pow_le_rwPow (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) :
    let P : Matrix V V ℝ := Matrix.of (fun x y => Spec.rwStep H x y)
    ∀ (k : ℕ) (x y : V),
      ((principalSubmatrix P X) ^ k) x y ≤ Spec.rwPow H k x y ∧
      (1 ≤ k → y ∉ X → ((principalSubmatrix P X) ^ k) x y = 0) := by
  intro P k
  induction k with
  | zero =>
    intro x y
    refine ⟨?_, fun h => by omega⟩
    by_cases hxy : x = y <;> simp [Spec.rwPow, hxy]
  | succ k ih =>
    intro x y
    have hnonneg : ∀ a b, 0 ≤ P a b := fun a b => l71_rwStep_nonneg H a b
    constructor
    · rw [pow_succ', Matrix.mul_apply]
      unfold Spec.rwPow
      refine Finset.sum_le_sum fun z _ => ?_
      have h1 : principalSubmatrix P X x z ≤ Spec.rwStep H x z := by
        unfold principalSubmatrix
        split_ifs
        · exact le_rfl
        · exact l71_rwStep_nonneg H x z
      exact mul_le_mul h1 (ih z y).1 (principalSubmatrix_pow_nonneg hnonneg X k z y)
        (l71_rwStep_nonneg H x z)
    · intro _ hy
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      have h0 : principalSubmatrix P X z y = 0 := by
        unfold principalSubmatrix
        simp only [show ¬ (z ∈ X ∧ y ∈ X) from fun h => hy h.2, ↓reduceIte]
      rw [h0, mul_zero]

/-- Steps 4 and 5a of Lemma 7.1: spectral expansion of `Q = P[X_u, X_u]` implies Hall
`b`-expansion from `X_{u-1}` into any set `T_set` with `∀ x, θ/3 ≤ P(x, T_set)`. -/
theorem lemma71_hall_expansion (H : SimpleGraph V) [DecidableRel H.Adj]
    {d u b : ℕ} {θ : ℝ} {A T_set : Finset V}
    (hd_pos : 0 < d) (hu : 1 ≤ u) (hθ0 : 0 < θ)
    (hdeg : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * (d : ℝ))
    (hX_mass : Spec.rwMassLe H (100 * u) (A.biUnion (fun a => Spec.ballFinset H a u))
      (((d ^ u : ℕ) : ℝ) ^ (-3 : ℤ)))
    (hT_mass : ∀ x : V, θ / 3 ≤ Spec.rwMass H 1 x T_set)
    (hb_le : (b : ℝ) ≤ (θ ^ 2 / 36) * (d : ℝ) ^ ((3 : ℝ) / 50)) :
    ∀ S ⊆ A.biUnion (fun a => Spec.ballFinset H a (u - 1)),
      b * S.card ≤ (S.biUnion (fun x => H.neighborFinset x ∩ T_set)).card := by
  let X := A.biUnion (fun a => Spec.ballFinset H a u)
  let X_prev := A.biUnion (fun a => Spec.ballFinset H a (u - 1))
  let P : Matrix V V ℝ := Matrix.of (fun x y => Spec.rwStep H x y)
  let Q : Matrix V V ℝ := principalSubmatrix P X
  let degFn : V → ℝ := fun x => (H.degree x : ℝ)
  let ℓ : ℕ := 100 * u
  let α : ℝ := (((d ^ u : ℕ) : ℝ) ^ (-3 : ℤ))
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hQ_nonneg : ∀ x y, 0 ≤ Q x y :=
    principalSubmatrix_nonneg (fun x y => l71_rwStep_nonneg H x y) X
  have hQ_symm : ∀ x y, degFn x * Q x y = degFn y * Q y x := by
    intro x y
    dsimp only [Q, principalSubmatrix, P, Matrix.of_apply, degFn]
    by_cases hxy : x ∈ X ∧ y ∈ X
    · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
      exact rwStep_symm H x y
    · have hyx : ¬ (y ∈ X ∧ x ∈ X) := fun h => hxy ⟨h.2, h.1⟩
      simp only [hxy, hyx, ↓reduceIte, mul_zero]
  have hrow : ∀ x : V, ∑ y : V, (Q ^ ℓ) x y ≤ α := by
    intro x
    have hsplit : ∑ y : V, (Q ^ ℓ) x y = ∑ y ∈ X, (Q ^ ℓ) x y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ X) fun y _ hyX => ?_
      exact (principalSubmatrix_pow_le_rwPow H X ℓ x y).2 (by omega) hyX
    rw [hsplit]
    calc ∑ y ∈ X, (Q ^ ℓ) x y
        ≤ ∑ y ∈ X, Spec.rwPow H ℓ x y :=
          Finset.sum_le_sum fun y _ => (principalSubmatrix_pow_le_rwPow H X ℓ x y).1
      _ ≤ α := hX_mass x
  have hα_pow : α ^ ((2 : ℝ) / (ℓ : ℝ)) = (d : ℝ) ^ (-(3 : ℝ) / 50) := by
    have hdu : (((d ^ u : ℕ) : ℝ) ^ (-3 : ℤ)) = (d : ℝ) ^ (-(3 * (u : ℝ))) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul hd_rpos.le]
      congr 1
      push_cast
      ring
    dsimp only [α, ℓ]
    rw [hdu, ← Real.rpow_mul hd_rpos.le]
    congr 1
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hu_ne]
    ring
  intro S hS
  let Y : Finset V := S.biUnion (fun x => H.neighborFinset x ∩ T_set)
  have hS_sub_X : S ⊆ X := by
    intro x hx
    rcases Finset.mem_biUnion.mp (hS hx) with ⟨a, haA, hax⟩
    refine Finset.mem_biUnion.mpr ⟨a, haA, ?_⟩
    simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hax ⊢
    exact ⟨hax.1, hax.2.trans (Nat.sub_le u 1)⟩
  have hY_sub_X : Y ⊆ X := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, hxS, hxy⟩
    have hadj : H.Adj x y := (SimpleGraph.mem_neighborFinset H x y).mp (Finset.mem_inter.mp hxy).1
    rcases Finset.mem_biUnion.mp (hS hxS) with ⟨a, haA, hax⟩
    refine Finset.mem_biUnion.mpr ⟨a, haA, ?_⟩
    have hball := mem_ballFinset_succ_of_adj hax hadj
    rwa [Nat.sub_add_cancel hu] at hball
  have hcut : (θ / 3) * ∑ x ∈ S, degFn x ≤ ∑ x ∈ S, ∑ y ∈ Y, degFn x * Q x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hxS => ?_
    have hxX : x ∈ X := hS_sub_X hxS
    have hsubY : H.neighborFinset x ∩ T_set ⊆ Y :=
      Finset.subset_biUnion_of_mem (fun z => H.neighborFinset z ∩ T_set) hxS
    have hdeg_pos : 0 < degFn x := lt_of_lt_of_le (by positivity) (hdeg x).1
    have hsum_ge :
        ∑ y ∈ H.neighborFinset x ∩ T_set, degFn x * Q x y ≤ ∑ y ∈ Y, degFn x * Q x y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubY fun y _ _ =>
        mul_nonneg hdeg_pos.le (hQ_nonneg x y)
    have hsum_eq : ∑ y ∈ H.neighborFinset x ∩ T_set, degFn x * Q x y =
        ((H.neighborFinset x ∩ T_set).card : ℝ) := by
      have hpt : ∀ y ∈ H.neighborFinset x ∩ T_set, degFn x * Q x y = 1 := by
        intro y hy
        have hyX : y ∈ X := hY_sub_X (hsubY hy)
        have hadj : H.Adj x y := (SimpleGraph.mem_neighborFinset H x y).mp (Finset.mem_inter.mp hy).1
        dsimp only [Q, principalSubmatrix, P, Matrix.of_apply, Spec.rwStep, degFn]
        simp only [hxX, hyX, and_self, hadj, ↓reduceIte]
        have hne : (H.degree x : ℝ) ≠ 0 := hdeg_pos.ne'
        field_simp [hne]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmass := hT_mass x
    rw [rwMass_one_eq, le_div_iff₀ hdeg_pos] at hmass
    linarith
  have hexp := principal_submatrix_spectral_expansion Q degFn ℓ α (θ / 3)
    (by omega) hα_pos.le (by positivity) (fun x => lt_of_lt_of_le (by positivity) (hdeg x).1)
    hQ_nonneg hQ_symm hrow S Y hcut
  rw [hα_pow] at hexp
  have hS_deg : (1 / 2 : ℝ) * (d : ℝ) * (S.card : ℝ) ≤ ∑ x ∈ S, degFn x := by
    calc (1 / 2 : ℝ) * (d : ℝ) * (S.card : ℝ)
        = ∑ _x ∈ S, ((1 / 2 : ℝ) * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, degFn x := Finset.sum_le_sum fun x _ => (hdeg x).1
  have hY_deg : ∑ y ∈ Y, degFn y ≤ 2 * (d : ℝ) * (Y.card : ℝ) := by
    calc ∑ y ∈ Y, degFn y
        ≤ ∑ _y ∈ Y, (2 * (d : ℝ)) := Finset.sum_le_sum fun y _ => (hdeg y).2
      _ = 2 * (d : ℝ) * (Y.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hreal : (b : ℝ) * (S.card : ℝ) ≤ (Y.card : ℝ) := by
    have h1 : (θ / 3) ^ 2 * ((1 / 2 : ℝ) * (d : ℝ) * (S.card : ℝ)) ≤
        (d : ℝ) ^ (-(3 : ℝ) / 50) * (2 * (d : ℝ) * (Y.card : ℝ)) := by
      calc (θ / 3) ^ 2 * ((1 / 2 : ℝ) * (d : ℝ) * (S.card : ℝ))
          ≤ (θ / 3) ^ 2 * ∑ x ∈ S, degFn x := mul_le_mul_of_nonneg_left hS_deg (sq_nonneg _)
        _ ≤ (d : ℝ) ^ (-(3 : ℝ) / 50) * ∑ y ∈ Y, degFn y := hexp
        _ ≤ (d : ℝ) ^ (-(3 : ℝ) / 50) * (2 * (d : ℝ) * (Y.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hY_deg (Real.rpow_nonneg hd_rpos.le _)
    have hmul_pow : (d : ℝ) ^ ((3 : ℝ) / 50) * (d : ℝ) ^ (-(3 : ℝ) / 50) = 1 := by
      rw [← Real.rpow_add hd_rpos]
      norm_num
    have h2 : (θ ^ 2 / 36) * (d : ℝ) ^ ((3 : ℝ) / 50) * (S.card : ℝ) ≤ (Y.card : ℝ) := by
      have hpos2d : 0 < 2 * (d : ℝ) := by positivity
      have hdiv : (θ ^ 2 / 36) * (S.card : ℝ) ≤ (d : ℝ) ^ (-(3 : ℝ) / 50) * (Y.card : ℝ) := by
        nlinarith
      have hm := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hd_rpos.le ((3 : ℝ) / 50))
      have hrhs : (d : ℝ) ^ ((3 : ℝ) / 50) * ((d : ℝ) ^ (-(3 : ℝ) / 50) * (Y.card : ℝ)) =
          (Y.card : ℝ) := by
        rw [← mul_assoc, hmul_pow, one_mul]
      linarith
    have hb_mul := mul_le_mul_of_nonneg_right hb_le (Nat.cast_nonneg S.card)
    linarith
  exact_mod_cast hreal

/-- Step 5b of Lemma 7.1: Hall `b`-star child assignments on `X_{u-1}` into `I` and `J`
grow pairwise vertex-disjoint depth-`u` trees from `A`, with internal vertices in `I ∩ X_u`
and `b^u` distinct leaves per root in `J`. -/
theorem lemma71_grow_trees [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {u b : ℕ} {A B I J : Finset V}
    (hu : 1 ≤ u)
    (hAB : A ⊆ B) (hIB : Disjoint I B) (hJB : Disjoint J B) (hIJ : Disjoint I J)
    (hexpI : ∀ S ⊆ A.biUnion (fun a => Spec.ballFinset H a (u - 1)),
      b * S.card ≤ (S.biUnion (fun x => H.neighborFinset x ∩ I)).card)
    (hexpJ : ∀ S ⊆ A.biUnion (fun a => Spec.ballFinset H a (u - 1)),
      b * S.card ≤ (S.biUnion (fun x => H.neighborFinset x ∩ J)).card) :
    let X := A.biUnion (fun a => Spec.ballFinset H a u)
    ∃ (treeLeaf : V → (Fin u → Fin b) → V)
      (treeWalk : ∀ a σ, H.Walk a (treeLeaf a σ)),
      (∀ a ∈ A, ∀ σ, (treeWalk a σ).IsPath ∧ (treeWalk a σ).length = u) ∧
      (∀ a ∈ A, ∀ σ, treeLeaf a σ ∈ J) ∧
      (∀ a ∈ A, ∀ σ, ∀ z ∈ (treeWalk a σ).support,
        z = a ∨ (z ∈ I ∧ z ∈ X) ∨ z = treeLeaf a σ) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ σ₁ σ₂ z,
        z ∈ (treeWalk a₁ σ₁).support → z ∉ (treeWalk a₂ σ₂).support) ∧
      (∀ a₁ ∈ A, ∀ σ₁, ∀ a₂ ∈ A, ∀ σ₂,
        treeLeaf a₁ σ₁ = treeLeaf a₂ σ₂ → a₁ = a₂ ∧ σ₁ = σ₂) := by
  intro X
  let X_prev := A.biUnion (fun a => Spec.ballFinset H a (u - 1))
  obtain ⟨childI, hchildI_mem, hchildI_inj⟩ :=
    hall_star_expansion_fun X_prev (fun x => H.neighborFinset x ∩ I) b hexpI
  obtain ⟨childJ, hchildJ_mem, hchildJ_inj⟩ :=
    hall_star_expansion_fun X_prev (fun x => H.neighborFinset x ∩ J) b hexpJ
  -- Define the `k`-th vertex (`k ≤ u`) along address `σ : Fin u → Fin b` from `a`
  let stepV : V → (Fin u → Fin b) → ℕ → V := fun a σ k =>
    Nat.rec a (fun j prev =>
      if hj : j + 1 < u then childI prev (σ ⟨j, by omega⟩)
      else if hj' : j < u then childJ prev (σ ⟨j, hj'⟩)
      else prev) k
  have hstep0 : ∀ a σ, stepV a σ 0 = a := fun _ _ => rfl
  have hstep_I : ∀ a σ j (hj : j + 1 < u),
      stepV a σ (j + 1) = childI (stepV a σ j) (σ ⟨j, by omega⟩) := by
    intro a σ j hj; simp [stepV, hj]
  have hstep_J : ∀ a σ, stepV a σ u = childJ (stepV a σ (u - 1)) (σ ⟨u - 1, by omega⟩) := by
    intro a σ
    have hu_eq : u = (u - 1) + 1 := by omega
    conv_lhs => rw [hu_eq]
    have h1 : ¬ ((u - 1) + 1 < u) := by omega
    have h2 : u - 1 < u := by omega
    simp [stepV, h1, h2]
  -- Every vertex `stepV a σ k` (`k ≤ u`) lies in `ballFinset H a k` (hence in `X_prev` for `k < u`)
  -- and has `H.Adj (stepV a σ j) (stepV a σ (j + 1))`
  have hstep_props : ∀ a ∈ A, ∀ σ, ∀ k, k ≤ u →
      stepV a σ k ∈ Spec.ballFinset H a k ∧
      (1 ≤ k → k < u → stepV a σ k ∈ I) ∧
      (k = u → stepV a σ k ∈ J) := by
    intro a haA σ k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun h => by omega, fun h => by omega⟩
      simp [Spec.ballFinset, hstep0]
    | succ j ih =>
      intro hj_le
      have hprev := ih (by omega)
      have hprev_Xp : stepV a σ j ∈ X_prev := by
        refine Finset.mem_biUnion.mpr ⟨a, haA, ?_⟩
        have hball := hprev.1
        simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hball ⊢
        exact ⟨hball.1, hball.2.trans (by omega)⟩
      by_cases hlt : j + 1 < u
      · have hmem := hchildI_mem (stepV a σ j) hprev_Xp (σ ⟨j, by omega⟩)
        rw [← hstep_I a σ j hlt] at hmem
        rcases Finset.mem_inter.mp hmem with ⟨hadj, hI⟩
        have hadj' : H.Adj (stepV a σ j) (stepV a σ (j + 1)) :=
          (SimpleGraph.mem_neighborFinset H _ _).mp hadj
        exact ⟨mem_ballFinset_succ_of_adj hprev.1 hadj', fun _ _ => hI, fun h => by omega⟩
      · have hjeq : j + 1 = u := by omega
        have hj_eq : j = u - 1 := by omega
        have hmem := hchildJ_mem (stepV a σ (u - 1)) (hj_eq ▸ hprev_Xp) (σ ⟨u - 1, by omega⟩)
        rw [← hstep_J a σ] at hmem
        rcases Finset.mem_inter.mp hmem with ⟨hadj, hJ⟩
        have hadj' : H.Adj (stepV a σ j) (stepV a σ (j + 1)) := by
          rw [hjeq, hj_eq]
          exact (SimpleGraph.mem_neighborFinset H _ _).mp hadj
        exact ⟨mem_ballFinset_succ_of_adj hprev.1 hadj', fun _ hlt' => by omega, fun _ => hjeq ▸ hJ⟩
  have hstep_Xp : ∀ a ∈ A, ∀ σ, ∀ j, j < u → stepV a σ j ∈ X_prev := by
    intro a haA σ j hj
    refine Finset.mem_biUnion.mpr ⟨a, haA, ?_⟩
    have hb := (hstep_props a haA σ j (by omega)).1
    simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨hb.1, hb.2.trans (by omega)⟩
  have hstep_adj : ∀ a ∈ A, ∀ σ, ∀ j, j < u → H.Adj (stepV a σ j) (stepV a σ (j + 1)) := by
    intro a haA σ j hj
    by_cases hlt : j + 1 < u
    · rw [hstep_I a σ j hlt]
      exact (SimpleGraph.mem_neighborFinset H _ _).mp
        (Finset.mem_inter.mp (hchildI_mem _ (hstep_Xp a haA σ j hj) _)).1
    · have hjeq : j + 1 = u := by omega
      have hjeq2 : j = u - 1 := by omega
      rw [hjeq, hstep_J a σ, hjeq2]
      exact (SimpleGraph.mem_neighborFinset H _ _).mp
        (Finset.mem_inter.mp (hchildJ_mem _ (hstep_Xp a haA σ (u - 1) (by omega)) _)).1
  -- Key injectivity lemma by backward induction on depth `k₁`!
  have hstep_inj_lt :
      ∀ k₁ k₂, k₁ < u → k₂ < u →
        ∀ a₁ ∈ A, ∀ σ₁, ∀ a₂ ∈ A, ∀ σ₂,
          stepV a₁ σ₁ k₁ = stepV a₂ σ₂ k₂ →
          k₁ = k₂ ∧ a₁ = a₂ ∧ ∀ j : Fin u, j.1 < k₁ → σ₁ j = σ₂ j := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ _ hk₂ a₁ ha₁ σ₁ a₂ ha₂ σ₂ heq
      rw [hstep0] at heq
      by_cases hk₂0 : k₂ = 0
      · subst hk₂0
        rw [hstep0] at heq
        exact ⟨rfl, heq, fun _ hj => by omega⟩
      · have hI : stepV a₂ σ₂ k₂ ∈ I := (hstep_props a₂ ha₂ σ₂ k₂ (by omega)).2.1 (by omega) hk₂
        have hB : a₁ ∈ B := hAB ha₁
        exact absurd hB (Finset.disjoint_left.mp hIB (heq ▸ hI))
    | succ k₁ ih =>
      intro k₂ hk₁ hk₂ a₁ ha₁ σ₁ a₂ ha₂ σ₂ heq
      by_cases hk₂0 : k₂ = 0
      · subst hk₂0
        rw [hstep0] at heq
        have hI : stepV a₁ σ₁ (k₁ + 1) ∈ I :=
          (hstep_props a₁ ha₁ σ₁ (k₁ + 1) (by omega)).2.1 (by omega) hk₁
        exact absurd (hAB ha₂) (Finset.disjoint_left.mp hIB (heq ▸ hI))
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₂0
        rw [hstep_I a₁ σ₁ k₁ hk₁, hstep_I a₂ σ₂ m hk₂] at heq
        have hres := hchildI_inj _ (hstep_Xp a₁ ha₁ σ₁ k₁ (by omega)) _
          _ (hstep_Xp a₂ ha₂ σ₂ m (by omega)) _ heq
        obtain ⟨hk_eq, ha_eq, hσ_eq⟩ := ih m (by omega) (by omega) a₁ ha₁ σ₁ a₂ ha₂ σ₂ hres.1
        subst hk_eq
        refine ⟨rfl, ha_eq, fun j hj => ?_⟩
        by_cases hjk : j.1 < k₁
        · exact hσ_eq j hjk
        · have hj_eq : j = ⟨k₁, by omega⟩ := Fin.ext (show j.1 = k₁ by omega)
          rw [hj_eq]
          exact hres.2
  have hstep_inj_all :
      ∀ k₁ k₂, k₁ ≤ u → k₂ ≤ u →
        ∀ a₁ ∈ A, ∀ σ₁, ∀ a₂ ∈ A, ∀ σ₂,
          stepV a₁ σ₁ k₁ = stepV a₂ σ₂ k₂ →
          k₁ = k₂ ∧ a₁ = a₂ ∧ ∀ j : Fin u, j.1 < k₁ → σ₁ j = σ₂ j := by
    intro k₁ k₂ hk₁ hk₂ a₁ ha₁ σ₁ a₂ ha₂ σ₂ heq
    by_cases h1 : k₁ = u <;> by_cases h2 : k₂ = u
    · subst k₁; subst k₂
      rw [hstep_J a₁ σ₁, hstep_J a₂ σ₂] at heq
      have hres := hchildJ_inj _ (hstep_Xp a₁ ha₁ σ₁ (u - 1) (by omega)) _
        _ (hstep_Xp a₂ ha₂ σ₂ (u - 1) (by omega)) _ heq
      obtain ⟨_, ha_eq, hσ_eq⟩ :=
        hstep_inj_lt (u - 1) (u - 1) (by omega) (by omega) a₁ ha₁ σ₁ a₂ ha₂ σ₂ hres.1
      refine ⟨rfl, ha_eq, fun j hj => ?_⟩
      by_cases hjm : j.1 < u - 1
      · exact hσ_eq j hjm
      · have hj_eq : j = ⟨u - 1, by omega⟩ := Fin.ext (show j.1 = u - 1 by omega)
        rw [hj_eq]
        exact hres.2
    · subst k₁
      have hJ1 : stepV a₁ σ₁ u ∈ J := (hstep_props a₁ ha₁ σ₁ u le_rfl).2.2 rfl
      by_cases hk₂0 : k₂ = 0
      · subst hk₂0
        rw [hstep0] at heq
        exact absurd (hAB ha₂) (Finset.disjoint_left.mp hJB (heq ▸ hJ1))
      · have hI2 : stepV a₂ σ₂ k₂ ∈ I :=
          (hstep_props a₂ ha₂ σ₂ k₂ hk₂).2.1 (by omega) (by omega)
        exact absurd (heq ▸ hJ1) (Finset.disjoint_left.mp hIJ hI2)
    · subst k₂
      have hJ2 : stepV a₂ σ₂ u ∈ J := (hstep_props a₂ ha₂ σ₂ u le_rfl).2.2 rfl
      by_cases hk₁0 : k₁ = 0
      · subst hk₁0
        rw [hstep0] at heq
        exact absurd (hAB ha₁) (Finset.disjoint_left.mp hJB (heq.symm ▸ hJ2))
      · have hI1 : stepV a₁ σ₁ k₁ ∈ I :=
          (hstep_props a₁ ha₁ σ₁ k₁ hk₁).2.1 (by omega) (by omega)
        exact absurd (heq.symm ▸ hJ2) (Finset.disjoint_left.mp hIJ hI1)
    · exact hstep_inj_lt k₁ k₂ (by omega) (by omega) a₁ ha₁ σ₁ a₂ ha₂ σ₂ heq
  -- Build the walk `buildWalk a σ k` from `stepV a σ k` to `stepV a σ u` for `a ∈ A`
  -- (and arbitrary fallback for `a ∉ A` by returning a leaf equal to `a` when `a ∉ A`)
  let treeLeaf : V → (Fin u → Fin b) → V := fun a σ =>
    if a ∈ A then stepV a σ u else a
  let buildWalk : ∀ (a : V) (ha : a ∈ A) (σ : Fin u → Fin b) (k : ℕ) (hk : k ≤ u),
      H.Walk (stepV a σ (u - k)) (stepV a σ u) := fun a ha σ k =>
    Nat.rec (fun _ => by
      have : u - 0 = u := Nat.sub_zero u
      exact this ▸ SimpleGraph.Walk.nil)
      (fun j ih hj =>
        have hlt : u - (j + 1) < u := by omega
        have hsucc : u - (j + 1) + 1 = u - j := by omega
        have hadj : H.Adj (stepV a σ (u - (j + 1))) (stepV a σ (u - j)) := by
          rw [← hsucc]
          exact hstep_adj a ha σ (u - (j + 1)) hlt
        SimpleGraph.Walk.cons hadj (ih (by omega))) k
  have hbuild_len : ∀ a ha σ k hk, (buildWalk a ha σ k hk).length = k := by
    intro a ha σ k
    induction k with
    | zero =>
      intro hk
      change (Eq.rec SimpleGraph.Walk.nil (Nat.sub_zero u).symm : H.Walk (stepV a σ (u - 0)) (stepV a σ u)).length = 0
      cases (Nat.sub_zero u)
      rfl
    | succ j ih =>
      intro hk
      change (SimpleGraph.Walk.cons _ (buildWalk a ha σ j (by omega))).length = j + 1
      rw [SimpleGraph.Walk.length_cons, ih (by omega)]
  have hbuild_supp : ∀ a ha σ k hk,
      (buildWalk a ha σ k hk).support = (List.range (k + 1)).map (fun t => stepV a σ (u - k + t)) := by
    intro a ha σ k
    induction k with
    | zero =>
      intro hk
      have h0 : u - 0 = u := Nat.sub_zero u
      change (Eq.rec SimpleGraph.Walk.nil h0.symm : H.Walk (stepV a σ (u - 0)) (stepV a σ u)).support =
        [stepV a σ (u - 0)]
      cases h0
      rfl
    | succ j ih =>
      intro hk
      change (SimpleGraph.Walk.cons _ (buildWalk a ha σ j (by omega))).support = _
      rw [SimpleGraph.Walk.support_cons, ih (by omega)]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_apply]
      have : u - j + t = u - (j + 1) + (t + 1) := by omega
      rw [this]
  let treeWalk : ∀ a σ, H.Walk a (treeLeaf a σ) := fun a σ =>
    if ha : a ∈ A then
      have hstart : stepV a σ (u - u) = a := by simp [stepV]
      have hend : stepV a σ u = treeLeaf a σ := by simp [treeLeaf, ha]
      (buildWalk a ha σ u le_rfl).copy hstart hend
    else
      have hend : a = treeLeaf a σ := by simp [treeLeaf, ha]
      hend ▸ SimpleGraph.Walk.nil
  have hwalk_supp : ∀ a (ha : a ∈ A) σ,
      (treeWalk a σ).support = (List.range (u + 1)).map (fun t => stepV a σ t) := by
    intro a ha σ
    have h1 : (treeWalk a σ).support = (buildWalk a ha σ u le_rfl).support := by
      simp [treeWalk, ha]
    rw [h1, hbuild_supp a ha σ u le_rfl]
    refine List.map_congr_left fun t _ => by simp
  refine ⟨treeLeaf, treeWalk, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha σ
    constructor
    · rw [SimpleGraph.Walk.isPath_def, hwalk_supp a ha σ, List.nodup_map_iff_inj_on List.nodup_range]
      intro t₁ ht₁ t₂ ht₂ heq
      rw [List.mem_range] at ht₁ ht₂
      exact (hstep_inj_all t₁ t₂ (by omega) (by omega) a ha σ a ha σ heq).1
    · have hlen : (treeWalk a σ).length = (buildWalk a ha σ u le_rfl).length := by
        simp [treeWalk, ha]
      rw [hlen, hbuild_len a ha σ u le_rfl]
  · intro a ha σ
    simp only [treeLeaf, ha, ↓reduceIte]
    exact (hstep_props a ha σ u le_rfl).2.2 rfl
  · intro a ha σ z hz
    rw [hwalk_supp a ha σ, List.mem_map] at hz
    rcases hz with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    by_cases ht0 : t = 0
    · left; rw [ht0, hstep0]
    · by_cases htu : t = u
      · right; right; simp [treeLeaf, ha, htu]
      · right; left
        have hp := hstep_props a ha σ t (by omega)
        refine ⟨hp.2.1 (by omega) (by omega), Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩⟩
        have hb := hp.1
        simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact ⟨hb.1, hb.2.trans (by omega)⟩
  · intro a₁ ha₁ a₂ ha₂ hne σ₁ σ₂ z hz₁ hz₂
    rw [hwalk_supp a₁ ha₁ σ₁, List.mem_map] at hz₁
    rw [hwalk_supp a₂ ha₂ σ₂, List.mem_map] at hz₂
    rcases hz₁ with ⟨t₁, ht₁, rfl⟩
    rcases hz₂ with ⟨t₂, ht₂, heq⟩
    rw [List.mem_range] at ht₁ ht₂
    exact hne (hstep_inj_all t₁ t₂ (by omega) (by omega) a₁ ha₁ σ₁ a₂ ha₂ σ₂ heq.symm).2.1
  · intro a₁ ha₁ σ₁ a₂ ha₂ σ₂ heq
    simp only [treeLeaf, ha₁, ha₂, ↓reduceIte] at heq
    have hres := hstep_inj_all u u le_rfl le_rfl a₁ ha₁ σ₁ a₂ ha₂ σ₂ heq
    exact ⟨hres.2.1, funext fun j => hres.2.2 j j.isLt⟩

end HallTrees

/-! ## Section 4: Path-Graph Degree / Acyclicity and Disjoint Path Union -/

section DisjointPathUnion

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma walkGraph_le (H : SimpleGraph V) {a b : V} (p : H.Walk a b) : walkGraph p ≤ H := by
  intro u v huv
  rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at huv
  exact H.mem_edgeSet.mp (p.edges_subset_edgeSet huv.1)

omit [DecidableEq V] in
private lemma degree_eq_of_eq {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ = G₂) (v : V) : G₁.degree v = G₂.degree v := by
  rw [← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, h]

lemma walkGraph_isPath_invariants {H : SimpleGraph V} :
    ∀ {a b : V} (p : H.Walk a b), p.IsPath → 1 ≤ p.length →
      (walkGraph p).IsAcyclic ∧
      (walkGraph p).degree a = 1 ∧
      (walkGraph p).degree b = 1 ∧
      (∀ z ∈ p.support, z ≠ a → z ≠ b → (walkGraph p).degree z = 2) ∧
      (∀ z ∉ p.support, (walkGraph p).degree z = 0) := by
  intro a b p
  induction p with
  | nil =>
    intro _ hlen; simp at hlen
  | @cons a w b hadj q ih =>
    intro hp _
    rcases (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp with ⟨hq, ha_not_q⟩
    have hwg : walkGraph (SimpleGraph.Walk.cons hadj q) =
        walkGraph q ⊔ SimpleGraph.edge a w := by
      rw [walkGraph_cons, sup_comm]
    have ha_deg0 : (walkGraph q).degree a = 0 := by
      rw [← (walkGraph q).card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact ha_not_q (walkGraph_adj_mem_support q ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)).1
    have hnot_aw : ¬ (walkGraph q).Reachable a w :=
      not_reachable_of_degree_eq_zero ha_deg0 hadj.ne
    have hnadj_aw : ¬ (walkGraph q).Adj a w := fun h => hnot_aw h.reachable
    cases q with
    | nil =>
      have hwg1 : walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) =
          (⊥ : SimpleGraph V) ⊔ SimpleGraph.edge a w := by
        rw [walkGraph_cons, walkGraph_nil, sup_bot_eq, bot_sup_eq]
      have hbot_acyc : (⊥ : SimpleGraph V).IsAcyclic := SimpleGraph.isAcyclic_bot
      have hnot_bot : ¬ (⊥ : SimpleGraph V).Reachable a w := by
        rintro ⟨r⟩
        cases r with
        | nil => exact hadj.ne rfl
        | cons h _ => exact h
      have hacyc : (walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).IsAcyclic := by
        rw [hwg1]
        exact hbot_acyc.sup_edge_of_not_reachable hnot_bot
      have hda : (walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).degree a = 1 := by
        rw [degree_eq_of_eq hwg1 a, degree_sup_edge_left (⊥ : SimpleGraph V) hadj.ne (by simp)]
        simp
      have hdw : (walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).degree w = 1 := by
        rw [degree_eq_of_eq hwg1 w, degree_sup_edge_right (⊥ : SimpleGraph V) hadj.ne (by simp)]
        simp
      refine ⟨hacyc, hda, hdw, ?_, ?_⟩
      · intro z hz hza hzw
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact absurd rfl hza
        · exact absurd rfl hzw
      · intro z hz
        have hza : z ≠ a := fun h => hz (by simp [h])
        have hzw : z ≠ w := fun h => hz (by simp [h])
        rw [degree_eq_of_eq hwg1 z, degree_sup_edge_other (⊥ : SimpleGraph V) hza hzw]
        simp
    | @cons _ w₂ _ hadj₂ q' =>
      obtain ⟨hq_acyc, hq_w, hq_b, hq_int, hq_out⟩ := ih hq (by simp)
      have hwb : w ≠ b := by
        intro h
        subst h
        have hnd := hq.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 q'.end_mem_support
      have hab : a ≠ b := fun h => ha_not_q (h ▸ (SimpleGraph.Walk.cons hadj₂ q').end_mem_support)
      have hacyc : (walkGraph (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj₂ q'))).IsAcyclic := by
        rw [hwg]
        exact hq_acyc.sup_edge_of_not_reachable hnot_aw
      have hda : (walkGraph (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj₂ q'))).degree a = 1 := by
        rw [degree_eq_of_eq hwg a, degree_sup_edge_left _ hadj.ne hnadj_aw, ha_deg0]
      have hdw : (walkGraph (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj₂ q'))).degree w = 2 := by
        rw [degree_eq_of_eq hwg w, degree_sup_edge_right _ hadj.ne hnadj_aw, hq_w]
      have hdb : (walkGraph (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj₂ q'))).degree b = 1 := by
        rw [degree_eq_of_eq hwg b, degree_sup_edge_other _ hab.symm hwb.symm, hq_b]
      refine ⟨hacyc, hda, hdb, ?_, ?_⟩
      · intro z hz hza hzb
        rcases List.mem_cons.mp (by rwa [SimpleGraph.Walk.support_cons] at hz) with rfl | hzq
        · exact absurd rfl hza
        · by_cases hzw : z = w
          · subst hzw; exact hdw
          · rw [degree_eq_of_eq hwg z, degree_sup_edge_other _ hza hzw, hq_int z hzq hzw hzb]
      · intro z hz
        have hza : z ≠ a := fun h => hz (by simp [h])
        have hzq : z ∉ (SimpleGraph.Walk.cons hadj₂ q').support :=
          fun h => hz (List.mem_cons_of_mem a h)
        have hzw : z ≠ w := fun h => hzq (h ▸ (SimpleGraph.Walk.cons hadj₂ q').start_mem_support)
        rw [degree_eq_of_eq hwg z, degree_sup_edge_other _ hza hzw, hq_out z hzq]

omit [Fintype V] [DecidableEq V] in
lemma not_walkGraph_adj_endpoints_of_two_le {H : SimpleGraph V} {a b : V}
    (p : H.Walk a b) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ¬ (walkGraph p).Adj a b := by
  intro hadj
  rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at hadj
  cases p with
  | nil => simp at hlen
  | @cons _ w _ h1 q =>
    rcases (SimpleGraph.Walk.cons_isPath_iff h1 q).mp hp with ⟨hq, ha_not⟩
    have hmem : s(a, b) ∈ (SimpleGraph.Walk.cons h1 q).edges := hadj.1
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem
    rcases hmem with (⟨_, rfl⟩ | ⟨rfl, rfl⟩) | hmem'
    · cases q with
      | nil => simp at hlen
      | cons h2 q' =>
        have hnd := hq.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 q'.end_mem_support
    · exact h1.ne rfl
    · exact ha_not (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmem')

/-- Given `m` pairwise vertex-disjoint simple paths in `H` of length `≥ 2` realizing a pairing
`Pair` on `A` with interiors disjoint from `B`, their union `Q` and interior set `Z` satisfy
all graph-theoretic clauses of `Spec.Prop_Lemma71`. -/
theorem disjoint_paths_union_spec (H Pair : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableRel Pair.Adj] {A B : Finset V} {m : ℕ}
    (hAB : A ⊆ B)
    (pairL pairR : Fin m → V)
    (hpair_mem : ∀ i : Fin m, pairL i ∈ A ∧ pairR i ∈ A)
    (hpair_adj : ∀ u v : V, Pair.Adj u v →
      ∃ i : Fin m, (pairL i = u ∧ pairR i = v) ∨ (pairL i = v ∧ pairR i = u))
    (hpair_cover : ∀ u ∈ A, ∃ i : Fin m, u = pairL i ∨ u = pairR i)
    (fullPath : ∀ i : Fin m, H.Walk (pairL i) (pairR i))
    (hpath_isPath : ∀ i : Fin m, (fullPath i).IsPath)
    (hpath_len : ∀ i : Fin m, 2 ≤ (fullPath i).length)
    (hpath_disj : ∀ i j : Fin m, i ≠ j → ∀ z, z ∈ (fullPath i).support → z ∉ (fullPath j).support)
    (hpath_int_B : ∀ i : Fin m, ∀ z ∈ (fullPath i).support, z ≠ pairL i → z ≠ pairR i → z ∉ B) :
    let Q : SimpleGraph V :=
      { Adj := fun u v => ∃ i : Fin m, (walkGraph (fullPath i)).Adj u v
        symm := ⟨fun _ _ ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
        loopless := ⟨fun _ ⟨_i, hi⟩ => hi.ne rfl⟩ }
    let Z : Finset V :=
      (Finset.univ.biUnion (fun i : Fin m => (fullPath i).support.toFinset)) \ A
    Q ≤ H ∧
    Disjoint Z B ∧
    (∀ u v : V, Q.Adj u v → u ∈ A ∪ Z ∧ v ∈ A ∪ Z) ∧
    (∀ u v : V, Q.Adj u v → ¬ (u ∈ A ∧ v ∈ A)) ∧
    (∀ u ∈ A, Q.degree u = 1) ∧
    (∀ u ∈ Z, Q.degree u = 2) ∧
    (∀ u ∉ A ∪ Z, Q.degree u = 0) ∧
    (∀ u v : V, Pair.Adj u v → Q.Reachable u v) ∧
    Q.IsAcyclic ∧
    (∀ z ∈ Z, ∃ i : Fin m, z ∈ (fullPath i).support ∧ z ≠ pairL i ∧ z ≠ pairR i) := by
  intro Q Z
  have hQ_adj_iff : ∀ u v : V, Q.Adj u v ↔ ∃ i : Fin m, (walkGraph (fullPath i)).Adj u v :=
    fun _ _ => Iff.rfl
  have hQ_le_H : Q ≤ H := by
    intro u v huv
    rcases (hQ_adj_iff u v).mp huv with ⟨i, hi⟩
    exact walkGraph_le H (fullPath i) hi
  have hZ_char : ∀ z ∈ Z, ∃ i : Fin m, z ∈ (fullPath i).support ∧ z ≠ pairL i ∧ z ≠ pairR i := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzU, hzA⟩
    rcases Finset.mem_biUnion.mp hzU with ⟨i, _, hzi⟩
    rw [List.mem_toFinset] at hzi
    refine ⟨i, hzi, fun h => hzA (h ▸ (hpair_mem i).1), fun h => hzA (h ▸ (hpair_mem i).2)⟩
  have hZ_disj_B : Disjoint Z B := by
    rw [Finset.disjoint_left]
    intro z hzZ
    rcases hZ_char z hzZ with ⟨i, hzi, hL, hR⟩
    exact hpath_int_B i z hzi hL hR
  have hQ_supp : ∀ u v : V, Q.Adj u v → u ∈ A ∪ Z ∧ v ∈ A ∪ Z := by
    intro u v huv
    rcases (hQ_adj_iff u v).mp huv with ⟨i, hi⟩
    have hmem := walkGraph_adj_mem_support (fullPath i) hi
    constructor
    · by_cases huA : u ∈ A
      · exact Finset.mem_union_left Z huA
      · exact Finset.mem_union_right A (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hmem.1⟩, huA⟩)
    · by_cases hvA : v ∈ A
      · exact Finset.mem_union_left Z hvA
      · exact Finset.mem_union_right A (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hmem.2⟩, hvA⟩)
  -- For `z ∈ (fullPath i).support`, `Q.neighborFinset z = (walkGraph (fullPath i)).neighborFinset z`
  have hQ_deg_of_mem : ∀ i : Fin m, ∀ z ∈ (fullPath i).support,
      Q.degree z = (walkGraph (fullPath i)).degree z := by
    intro i z hzi
    rw [← Q.card_neighborFinset_eq_degree, ← (walkGraph (fullPath i)).card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, hQ_adj_iff]
    constructor
    · rintro ⟨j, hj⟩
      have hzj := (walkGraph_adj_mem_support (fullPath j) hj).1
      have hij : i = j := by
        by_contra hne
        exact hpath_disj i j hne z hzi hzj
      exact hij ▸ hj
    · exact fun h => ⟨i, h⟩
  have hdeg_A : ∀ u ∈ A, Q.degree u = 1 := by
    intro u huA
    rcases hpair_cover u huA with ⟨i, rfl | rfl⟩
    · rw [hQ_deg_of_mem i _ (fullPath i).start_mem_support]
      exact (walkGraph_isPath_invariants (fullPath i) (hpath_isPath i) (by have := hpath_len i; omega)).2.1
    · rw [hQ_deg_of_mem i _ (fullPath i).end_mem_support]
      exact (walkGraph_isPath_invariants (fullPath i) (hpath_isPath i) (by have := hpath_len i; omega)).2.2.1
  have hdeg_Z : ∀ u ∈ Z, Q.degree u = 2 := by
    intro u huZ
    rcases hZ_char u huZ with ⟨i, hui, hL, hR⟩
    rw [hQ_deg_of_mem i u hui]
    exact (walkGraph_isPath_invariants (fullPath i) (hpath_isPath i) (by have := hpath_len i; omega)).2.2.2.1
      u hui hL hR
  have hdeg_out : ∀ u ∉ A ∪ Z, Q.degree u = 0 := by
    intro u hu
    rw [← Q.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact hu (hQ_supp u w hw).1
  have hreach : ∀ u v : V, Pair.Adj u v → Q.Reachable u v := by
    intro u v huv
    rcases hpair_adj u v huv with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hle : walkGraph (fullPath i) ≤ Q := fun _ _ h => ⟨i, h⟩
      have hedges : ∀ e ∈ (fullPath i).edges, e ∈ Q.edgeSet := fun e he =>
        SimpleGraph.edgeSet_mono hle (walkGraph_edges_subset (fullPath i) e he)
      exact ((fullPath i).transfer Q hedges).reachable
    · have hle : walkGraph (fullPath i) ≤ Q := fun _ _ h => ⟨i, h⟩
      have hedges : ∀ e ∈ (fullPath i).edges, e ∈ Q.edgeSet := fun e he =>
        SimpleGraph.edgeSet_mono hle (walkGraph_edges_subset (fullPath i) e he)
      exact ((fullPath i).transfer Q hedges).reachable.symm
  have hacyc : Q.IsAcyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.not_nil SimpleGraph.Walk.Nil.nil
    | @cons _ w _ hadj q =>
      rcases (hQ_adj_iff v w).mp hadj with ⟨i, hi⟩
      have hvi : v ∈ (fullPath i).support := (walkGraph_adj_mem_support (fullPath i) hi).1
      -- Every edge along any walk in `Q` starting in `(fullPath i).support` lies in `walkGraph (fullPath i)`
      have hstay : ∀ {a b : V} (r : Q.Walk a b), a ∈ (fullPath i).support →
          ∀ e ∈ r.edges, e ∈ (walkGraph (fullPath i)).edgeSet := by
        intro a b r
        induction r with
        | nil => intro _ _ he; simp at he
        | @cons x y z hxy r' ih =>
          intro hxi e he
          rcases (hQ_adj_iff x y).mp hxy with ⟨j, hj⟩
          have hxj := (walkGraph_adj_mem_support (fullPath j) hj).1
          have hij : i = j := by
            by_contra hne
            exact hpath_disj i j hne x hxi hxj
          subst hij
          have hyi : y ∈ (fullPath i).support := (walkGraph_adj_mem_support (fullPath i) hj).2
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · exact hj
          · exact ih hyi e he'
      let c_full : Q.Walk v v := SimpleGraph.Walk.cons hadj q
      have hedges_i := hstay c_full hvi
      have hc_i : (c_full.transfer (walkGraph (fullPath i)) hedges_i).IsCycle :=
        hc.transfer hedges_i
      exact (walkGraph_isPath_invariants (fullPath i) (hpath_isPath i) (by have := hpath_len i; omega)).1
        _ hc_i
  have hno_AA : ∀ u v : V, Q.Adj u v → ¬ (u ∈ A ∧ v ∈ A) := by
    intro u v huv ⟨huA, hvA⟩
    rcases (hQ_adj_iff u v).mp huv with ⟨i, hi⟩
    have hmem := walkGraph_adj_mem_support (fullPath i) hi
    have hu_end : u = pairL i ∨ u = pairR i := by
      by_contra hnot
      push Not at hnot
      exact hpath_int_B i u hmem.1 hnot.1 hnot.2 (hAB huA)
    have hv_end : v = pairL i ∨ v = pairR i := by
      by_contra hnot
      push Not at hnot
      exact hpath_int_B i v hmem.2 hnot.1 hnot.2 (hAB hvA)
    have hno := not_walkGraph_adj_endpoints_of_two_le (fullPath i) (hpath_isPath i) (hpath_len i)
    rcases hu_end with rfl | rfl <;> rcases hv_end with rfl | rfl
    · exact hi.ne rfl
    · exact hno hi
    · exact hno hi.symm
    · exact hi.ne rfl
  exact ⟨hQ_le_H, hZ_disj_B, hQ_supp, hno_AA, hdeg_A, hdeg_Z, hdeg_out, hreach, hacyc, hZ_char⟩

end DisjointPathUnion

end Conjectures.Erdos.P585
