import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.Sec6PathCoverHelpers

/-!
# Section 6 Lemma 6.2 Base: Lemma 6.1 Interface, Tree-Ball Walk Bound (4.1), and Pair Contraction

First helper module for `Conjectures.Erdos.P585.Lemma62`:
1. `Lemma61Hyp`: exact matching hypothesis for Lemma 6.1 (conditional partner bound).
2. `ConditionB` degree bounds, ball-size bounds (`card_ballFinset_le`), and the tree-ball
   random walk bound `(4.1)` (`rwPow_sec6_ell_le`: `rwPow H (sec6_ell d T) x y ≤ K^{-43}`).
3. Pair contraction (`LPair`, `partnerOf`, `nextPerm`, `pairOf`, `pairVerts`,
   `pairNeighborhood`, `pairWeight`, `keepGraph`), bad pairs, records, and deterministic
   path-cover properties (`short_orbit_isBad`, `keepGraph_linearForest_and_structure`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Lemma 6.1 Hypothesis Interface -/

open Classical in
/-- Exact statement of Section 6 Lemma 6.1 (conditional partner bound) as a hypothesis
for `lemma62_of_lemma61`. -/
def Lemma61Hyp : Prop :=
  ∀ (c_J C_J C_P : ℝ), 0 < c_J → c_J ≤ C_J → 0 < C_P →
    ∃ (C_part : ℝ) (d₀ : ℕ), 0 < C_part ∧ 16 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
          ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
              (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj] (D_J : ℝ),
              BipartiteParts H L R →
              (Fintype.card V : ℝ) ≤ Real.exp T →
              Spec.girthGt H (Nat.ceil (M_g * Real.log T)) →
              ConditionP H C_P T →
              ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
              U.Nonempty →
              J ≤ Spec.induceFinset H U →
              c_J * (d : ℝ) ≤ D_J → D_J ≤ C_J * (d : ℝ) →
              ConditionP J C_P T →
              ConditionB J (Spec.induceLeft L U) (Spec.induceRight R U) D_J (1 / 2) →
              ∃ μ : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} → ℝ,
                (∀ F, 0 ≤ μ F) ∧
                (∑ F, μ F = 1) ∧
                (∀ (F₀ : SimpleGraph U) [DecidableRel F₀.Adj],
                  F₀ ≤ J →
                  (∀ x : U, F₀.degree x ≤ 1) →
                  (∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}, F₀ ≤ F.1) →
                  (∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ Spec.sec6_u d T →
                    (((Finset.univ.filter (fun z : U => F₀.degree z = 1)).map
                        ⟨Subtype.val, Subtype.val_injective⟩) ∩
                      Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1)) →
                  ∀ (u v : U), J.Adj u v → F₀.degree u = 0 → F₀.degree v = 0 →
                    (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1 ∧ F.1.Adj u v), μ F) ≤
                      (C_part / (d : ℝ)) *
                        (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1), μ F))

/-! ## Section 2: Degree Bounds, Ball Sizes, and Tree-Ball Walk Bound (4.1) -/

/-- A closed simple path must be `nil`. -/
lemma isPath_eq_nil {V : Type} {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsPath) : p = SimpleGraph.Walk.nil := by
  cases p with
  | nil => rfl
  | cons h q => exact (((SimpleGraph.Walk.cons_isPath_iff h q).mp hp).2 q.end_mem_support).elim

/-- Under `BipartiteParts` and `ConditionB H L R D γ` with `0 ≤ γ ≤ 1/2`, every vertex has
degree in `[2 D / 3, 2 D]`, in particular `[D / 2, 2 D]`. -/
lemma degree_bounds_of_conditionB {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {D γ : ℝ} (hbip : BipartiteParts H L R) (hB : ConditionB H L R D γ)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (x : V) :
    D / 2 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * D := by
  have hS := hB {x}
  have hsdiff : H.neighborFinset x \ {x} = H.neighborFinset x := by
    ext y
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne'⟩⟩
  by_cases hxL : x ∈ L
  · have hxR : x ∉ R := Set.disjoint_left.mp hbip.disjoint hxL
    have hLcnt : cutLeftCount H L {x} = H.degree x := by
      unfold cutLeftCount
      rw [Finset.sum_filter, Finset.sum_singleton]
      simp only [hxL, ↓reduceIte, hsdiff, SimpleGraph.card_neighborFinset_eq_degree]
    have hRcnt : cutRightCount H R {x} = 0 := by
      unfold cutRightCount
      rw [Finset.sum_filter, Finset.sum_singleton]
      simp only [hxR, ↓reduceIte]
    have himb : partImbalance L {x} = 1 := by
      simp [partImbalance, partSign, hxL]
    rw [hLcnt, hRcnt, himb] at hS
    simp only [Nat.cast_zero, sub_zero, mul_one, add_zero] at hS
    rw [abs_le] at hS
    have hnn : (0 : ℝ) ≤ (H.degree x : ℝ) := Nat.cast_nonneg _
    have hmul : γ * (H.degree x : ℝ) ≤ (1 / 2) * (H.degree x : ℝ) :=
      mul_le_mul_of_nonneg_right hγ hnn
    constructor <;> linarith
  · have hxR : x ∈ R := by
      have hcov : x ∈ L ∪ R := by rw [hbip.cover]; trivial
      exact hcov.resolve_left hxL
    have hLcnt : cutLeftCount H L {x} = 0 := by
      unfold cutLeftCount
      rw [Finset.sum_filter, Finset.sum_singleton]
      simp only [hxL, ↓reduceIte]
    have hRcnt : cutRightCount H R {x} = H.degree x := by
      unfold cutRightCount
      rw [Finset.sum_filter, Finset.sum_singleton]
      simp only [hxR, ↓reduceIte, hsdiff, SimpleGraph.card_neighborFinset_eq_degree]
    have himb : partImbalance L {x} = -1 := by
      simp [partImbalance, partSign, hxL]
    rw [hLcnt, hRcnt, himb] at hS
    simp only [Nat.cast_zero, zero_sub, zero_add] at hS
    rw [abs_le] at hS
    have hnn : (0 : ℝ) ≤ (H.degree x : ℝ) := Nat.cast_nonneg _
    have hmul : γ * (H.degree x : ℝ) ≤ (1 / 2) * (H.degree x : ℝ) :=
      mul_le_mul_of_nonneg_right hγ hnn
    constructor <;> linarith

lemma rpow_neg_one_div_40_le_half {d : ℕ} (hd : 2 ^ 40 ≤ d) :
    (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h240 : ((2 : ℝ) ^ (40 : ℕ)) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (2 : ℝ) ≤ (d : ℝ) ^ ((1 / 40 : ℝ)) := by
    have hpow := Real.rpow_le_rpow (by positivity) h240 (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have h2 : ((2 : ℝ) ^ (40 : ℕ)) ^ ((1 / 40 : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  rw [Real.rpow_neg (le_of_lt hd_pos), show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hd_pos _) (by norm_num)).mpr h1

lemma l62_mem_ballFinset_iff {V : Type} [Fintype V] {H : SimpleGraph V} {x y : V} {r : ℕ} :
    y ∈ Spec.ballFinset H x r ↔ H.Reachable x y ∧ H.dist x y ≤ r := by
  simp [Spec.ballFinset]

lemma self_mem_ballFinset {V : Type} [Fintype V] (H : SimpleGraph V) (x : V) (r : ℕ) :
    x ∈ Spec.ballFinset H x r := by
  rw [l62_mem_ballFinset_iff]
  exact ⟨SimpleGraph.Reachable.refl x, by simp⟩

lemma dist_triangle_of_reachable {V : Type} {H : SimpleGraph V} {x y z : V}
    (h1 : H.Reachable x y) (h2 : H.Reachable y z) :
    H.dist x z ≤ H.dist x y + H.dist y z := by
  obtain ⟨p, _, hp⟩ := h1.exists_path_of_dist
  obtain ⟨q, _, hq⟩ := h2.exists_path_of_dist
  calc
    H.dist x z ≤ (p.append q).length := H.dist_le (p.append q)
    _ = H.dist x y + H.dist y z := by rw [SimpleGraph.Walk.length_append, hp, hq]

/-- Ball cardinality bound: if `∀ v, H.degree v ≤ Δ`, then `|B_H(x, r)| ≤ (Δ + 1)^r`. -/
lemma card_ballFinset_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {Δ : ℕ}
    (hΔ : ∀ v : V, H.degree v ≤ Δ) (x : V) (r : ℕ) :
    (Spec.ballFinset H x r).card ≤ (Δ + 1) ^ r := by
  induction r with
  | zero =>
    have hsub : Spec.ballFinset H x 0 ⊆ {x} := by
      intro y hy
      rw [l62_mem_ballFinset_iff] at hy
      rw [Finset.mem_singleton]
      have hd0 : H.dist x y = 0 := Nat.eq_zero_of_le_zero hy.2
      exact (H.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right (not_not.mpr hy.1) |>.symm
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ r ih =>
    have hsub : Spec.ballFinset H x (r + 1) ⊆
        Spec.ballFinset H x r ∪ (Spec.ballFinset H x r).biUnion (fun z => H.neighborFinset z) := by
      intro y hy
      rw [l62_mem_ballFinset_iff] at hy
      by_cases hle : H.dist x y ≤ r
      · exact Finset.mem_union_left _ (l62_mem_ballFinset_iff.mpr ⟨hy.1, hle⟩)
      · have hpos : H.dist x y = r + 1 := by omega
        obtain ⟨p, _, hplen⟩ := hy.1.exists_path_of_dist
        have hnil : ¬ p.Nil := by
          intro hn
          rw [hn.length_eq_zero] at hplen
          omega
        have hzy : H.Adj p.penultimate y := p.adj_penultimate hnil
        have hxz_len : p.dropLast.length = r := by
          have := p.length_dropLast_add_one hnil
          omega
        have hz_mem : p.penultimate ∈ Spec.ballFinset H x r :=
          l62_mem_ballFinset_iff.mpr
            ⟨p.dropLast.reachable, le_trans (H.dist_le p.dropLast) (le_of_eq hxz_len)⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p.penultimate, hz_mem, (SimpleGraph.mem_neighborFinset H _ _).mpr hzy⟩)
    have hbi : ((Spec.ballFinset H x r).biUnion (fun z => H.neighborFinset z)).card ≤
        (Spec.ballFinset H x r).card * Δ := by
      calc
        ((Spec.ballFinset H x r).biUnion (fun z => H.neighborFinset z)).card
            ≤ ∑ z ∈ Spec.ballFinset H x r, (H.neighborFinset z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Spec.ballFinset H x r, Δ := Finset.sum_le_sum (fun z _ => by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ z)
        _ = (Spec.ballFinset H x r).card * Δ := by simp
    calc
      (Spec.ballFinset H x (r + 1)).card
          ≤ (Spec.ballFinset H x r ∪
              (Spec.ballFinset H x r).biUnion (fun z => H.neighborFinset z)).card :=
            Finset.card_le_card hsub
      _ ≤ (Spec.ballFinset H x r).card +
            ((Spec.ballFinset H x r).biUnion (fun z => H.neighborFinset z)).card :=
            Finset.card_union_le _ _
      _ ≤ (Spec.ballFinset H x r).card + (Spec.ballFinset H x r).card * Δ := Nat.add_le_add_left hbi _
      _ = (Spec.ballFinset H x r).card * (Δ + 1) := by ring
      _ ≤ (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (r + 1) := by ring

lemma l62_rwStep_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) :
    0 ≤ Spec.rwStep H x y := by
  unfold Spec.rwStep
  split_ifs <;> positivity

lemma l62_rwPow_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (k : ℕ) (x y : V) : 0 ≤ Spec.rwPow H k x y := by
  induction k generalizing x with
  | zero =>
    simp only [Spec.rwPow]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [Spec.rwPow]
    exact Finset.sum_nonneg (fun z _ => mul_nonneg (l62_rwStep_nonneg H x z) (ih z))

lemma sum_rwStep {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {x : V} (hx : 0 < H.degree x) :
    ∑ y : V, Spec.rwStep H x y = 1 := by
  have h1 : ∑ y : V, Spec.rwStep H x y =
      ∑ y ∈ H.neighborFinset x, (1 : ℝ) / (H.degree x : ℝ) := by
    unfold Spec.rwStep
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  rw [h1, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hne : (H.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
  field_simp [hne]

lemma sum_rwPow {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hpos : ∀ x : V, 0 < H.degree x) (k : ℕ) (x : V) :
    ∑ y : V, Spec.rwPow H k x y = 1 := by
  induction k generalizing x with
  | zero =>
    classical
    simp only [Spec.rwPow]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx.symm]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  | succ k ih =>
    simp only [Spec.rwPow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact sum_rwStep H (hpos x)

lemma rwPow_eq_zero_of_not_ball {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (k : ℕ) (x y : V) (h : ¬ (H.Reachable x y ∧ H.dist x y ≤ k)) :
    Spec.rwPow H k x y = 0 := by
  induction k generalizing x with
  | zero =>
    simp only [Spec.rwPow]
    split_ifs with hxy
    · exfalso
      subst hxy
      exact h ⟨SimpleGraph.Reachable.refl x, by simp⟩
    · rfl
  | succ k ih =>
    simp only [Spec.rwPow]
    refine Finset.sum_eq_zero (fun z _ => ?_)
    by_cases hadj : H.Adj x z
    · have hz : ¬ (H.Reachable z y ∧ H.dist z y ≤ k) := by
        intro ⟨hr, hd⟩
        apply h
        refine ⟨hadj.reachable.trans hr, ?_⟩
        calc
          H.dist x y ≤ H.dist x z + H.dist z y := dist_triangle_of_reachable hadj.reachable hr
          _ ≤ 1 + k := Nat.add_le_add (H.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)) hd
          _ = k + 1 := by omega
      rw [ih z hz, mul_zero]
    · simp [Spec.rwStep, hadj]

/-- In a bipartite graph of girth `> 4 * ℓ` with minimum degree `≥ d_min > 0`,
any `ℓ`-step simple random walk transition probability satisfies
`rwPow H ℓ x y ≤ (2 / √d_min)^ℓ`. -/
theorem rwPow_le_of_high_girth {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} (hbip : BipartiteParts H L R)
    {ℓ : ℕ} (hgirth : Spec.girthGt H (4 * ℓ))
    {d_min : ℝ} (hd_min : 1 ≤ d_min)
    (hdeg : ∀ z : V, d_min ≤ (H.degree z : ℝ)) (x y : V) :
    Spec.rwPow H ℓ x y ≤ (2 / Real.sqrt d_min) ^ ℓ := by
  let ρ : ℝ := (Real.sqrt d_min)⁻¹
  have hsqrt_pos : 0 < Real.sqrt d_min := Real.sqrt_pos.mpr (by linarith)
  have hρ_pos : 0 < ρ := inv_pos.mpr hsqrt_pos
  have hρ_le1 : ρ ≤ 1 := by
    simp only [ρ]
    exact inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith)
  have hρ_sq : ρ ^ 2 = d_min⁻¹ := by
    simp only [ρ, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ d_min)]
  have hbip_col : H.IsBipartite := by
    classical
    refine ⟨SimpleGraph.Coloring.mk (fun z => if z ∈ L then (0 : Fin 2) else 1) ?_⟩
    intro u v hadj
    rcases hbip.edges_between hadj with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · have hvL : v ∉ L := Set.disjoint_right.mp hbip.disjoint hvR
      simp [huL, hvL]
    · have huL : u ∉ L := Set.disjoint_right.mp hbip.disjoint huR
      simp [huL, hvL]
  have hdist_ne_adj : ∀ z w : V, H.Reachable y z → H.Adj z w → H.dist y z ≠ H.dist y w := by
    intro z w hr hadj heq
    obtain ⟨p, _, hp⟩ := hr.exists_path_of_dist
    obtain ⟨q, _, hq⟩ := (hr.trans hadj.reachable).exists_path_of_dist
    let hclosed : H.Walk y y :=
      (p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).append q.reverse
    have heven := even_length_of_isBipartite hbip_col hclosed
    have hlen : hclosed.length = 2 * H.dist y z + 1 := by
      simp only [hclosed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_reverse, hp, hq, heq]
      omega
    rw [hlen] at heven
    rcases heven with ⟨k, hk⟩
    omega
  have hind : ∀ k ≤ ℓ, ∀ z : V, H.Reachable y z → H.dist y z ≤ 2 * ℓ - k →
      Spec.rwPow H k z y ≤ (2 * ρ) ^ k * ρ ^ (H.dist y z) := by
    intro k
    induction k with
    | zero =>
      intro _ z _ _
      simp only [Spec.rwPow, pow_zero, one_mul]
      split_ifs with hzy
      · subst hzy; simp
      · positivity
    | succ k ih =>
      intro hk z hrz hdz
      simp only [Spec.rwPow]
      have hdeg_pos : 0 < (H.degree z : ℝ) := lt_of_lt_of_le (by linarith) (hdeg z)
      have hsum_nb : ∑ w : V, Spec.rwStep H z w * Spec.rwPow H k w y =
          (1 / (H.degree z : ℝ)) * ∑ w ∈ H.neighborFinset z, Spec.rwPow H k w y := by
        rw [Finset.mul_sum]
        have hfilt : ∑ w : V, Spec.rwStep H z w * Spec.rwPow H k w y =
            ∑ w ∈ Finset.univ.filter (fun w => H.Adj z w),
              (1 / (H.degree z : ℝ)) * Spec.rwPow H k w y := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          unfold Spec.rwStep
          split_ifs <;> simp
        rw [hfilt]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      rw [hsum_nb]
      have hnb_bound : ∑ w ∈ H.neighborFinset z, Spec.rwPow H k w y ≤
          ∑ w ∈ H.neighborFinset z, (2 * ρ) ^ k * ρ ^ (H.dist y w) := by
        refine Finset.sum_le_sum (fun w hw => ?_)
        have hadj : H.Adj z w := (SimpleGraph.mem_neighborFinset H _ _).mp hw
        have hrw : H.Reachable y w := hrz.trans hadj.reachable
        have hdw : H.dist y w ≤ 2 * ℓ - k := by
          have htri := dist_triangle_of_reachable hrz hadj.reachable
          have h1 : H.dist z w ≤ 1 := H.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
          omega
        exact ih (Nat.le_of_succ_le hk) w hrw hdw
      rw [← Finset.mul_sum] at hnb_bound
      have hparent_bound : ∑ w ∈ H.neighborFinset z, ρ ^ (H.dist y w) ≤
          (H.degree z : ℝ) * (2 * ρ * ρ ^ (H.dist y z)) := by
        by_cases hdz0 : H.dist y z = 0
        · have heq : ∀ w ∈ H.neighborFinset z, H.dist y w = 1 := by
            intro w hw
            have hadj : H.Adj z w := (SimpleGraph.mem_neighborFinset H _ _).mp hw
            have hne := hdist_ne_adj z w hrz hadj
            have htri := dist_triangle_of_reachable hrz hadj.reachable
            have h1 : H.dist z w ≤ 1 := H.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
            omega
          calc
            ∑ w ∈ H.neighborFinset z, ρ ^ (H.dist y w)
                = ∑ _w ∈ H.neighborFinset z, ρ ^ 1 :=
                  Finset.sum_congr rfl (fun w hw => by rw [heq w hw])
            _ = (H.degree z : ℝ) * ρ := by
                  rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
                    nsmul_eq_mul, pow_one]
            _ ≤ (H.degree z : ℝ) * (2 * ρ * ρ ^ (H.dist y z)) := by
                  rw [hdz0, pow_zero, mul_one]
                  nlinarith
        · have hdz_pos : 1 ≤ H.dist y z := by omega
          let parents := (H.neighborFinset z).filter (fun w => H.dist y w = H.dist y z - 1)
          let children := (H.neighborFinset z).filter (fun w => H.dist y w = H.dist y z + 1)
          have hpart : H.neighborFinset z = parents ∪ children := by
            ext w
            simp only [parents, children, Finset.mem_union, Finset.mem_filter,
              SimpleGraph.mem_neighborFinset]
            constructor
            · intro hadj
              have hne := hdist_ne_adj z w hrz hadj
              have htri1 := dist_triangle_of_reachable hrz hadj.reachable
              have htri2 := dist_triangle_of_reachable (hrz.trans hadj.reachable) hadj.symm.reachable
              have h1 : H.dist z w ≤ 1 := H.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
              have h2 : H.dist w z ≤ 1 := H.dist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
              by_cases hlt : H.dist y w < H.dist y z
              · exact Or.inl ⟨hadj, by omega⟩
              · exact Or.inr ⟨hadj, by omega⟩
            · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
          have hdisj : Disjoint parents children := by
            rw [Finset.disjoint_left]
            intro w h1 h2
            have ha := (Finset.mem_filter.mp h1).2
            have hb := (Finset.mem_filter.mp h2).2
            omega
          have hparents_le : parents.card ≤ 1 := by
            refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
            have h1 := Finset.mem_filter.mp hw₁
            have h2 := Finset.mem_filter.mp hw₂
            have hadj1 : H.Adj z w₁ := (SimpleGraph.mem_neighborFinset H _ _).mp h1.1
            have hadj2 : H.Adj z w₂ := (SimpleGraph.mem_neighborFinset H _ _).mp h2.1
            obtain ⟨p₁, hp₁_path, hp₁_len⟩ := (hrz.trans hadj1.reachable).exists_path_of_dist
            obtain ⟨p₂, hp₂_path, hp₂_len⟩ := (hrz.trans hadj2.reachable).exists_path_of_dist
            have hz_not1 : z ∉ p₁.support := by
              intro hmem
              have hle := H.dist_le (p₁.takeUntil z hmem)
              have hlt := SimpleGraph.Walk.length_takeUntil_le_length p₁ hmem
              omega
            have hz_not2 : z ∉ p₂.support := by
              intro hmem
              have hle := H.dist_le (p₂.takeUntil z hmem)
              have hlt := SimpleGraph.Walk.length_takeUntil_le_length p₂ hmem
              omega
            let q₁ : H.Walk y z := p₁.concat hadj1.symm
            let q₂ : H.Walk y z := p₂.concat hadj2.symm
            have hq₁_path : q₁.IsPath := hp₁_path.concat hz_not1 hadj1.symm
            have hq₂_path : q₂.IsPath := hp₂_path.concat hz_not2 hadj2.symm
            have hq₁_len : q₁.length ≤ 2 * ℓ := by
              simp only [q₁, SimpleGraph.Walk.length_concat, hp₁_len, h1.2]; omega
            have hq₂_len : q₂.length ≤ 2 * ℓ := by
              simp only [q₂, SimpleGraph.Walk.length_concat, hp₂_len, h2.2]; omega
            have hq_eq : q₁ = q₂ := unique_path_of_high_girth
              (r := 2 * ℓ) (fun a c hc => by have := hgirth a c hc; omega)
              hq₁_path hq₂_path hq₁_len hq₂_len
            have hpen : q₁.penultimate = q₂.penultimate := by rw [hq_eq]
            have hp1_pen : q₁.penultimate = w₁ := by
              simp [q₁, SimpleGraph.Walk.penultimate_concat]
            have hp2_pen : q₂.penultimate = w₂ := by
              simp [q₂, SimpleGraph.Walk.penultimate_concat]
            rw [← hp1_pen, ← hp2_pen, hpen]
          have hch_le : children.card ≤ H.degree z := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_le_card (Finset.filter_subset _ _)
          have hsum_split : ∑ w ∈ H.neighborFinset z, ρ ^ (H.dist y w) =
              (parents.card : ℝ) * ρ ^ (H.dist y z - 1) +
              (children.card : ℝ) * ρ ^ (H.dist y z + 1) := by
            rw [hpart, Finset.sum_union hdisj]
            have h1 : ∑ w ∈ parents, ρ ^ (H.dist y w) =
                (parents.card : ℝ) * ρ ^ (H.dist y z - 1) := by
              rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])]
              simp
            have h2 : ∑ w ∈ children, ρ ^ (H.dist y w) =
                (children.card : ℝ) * ρ ^ (H.dist y z + 1) := by
              rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])]
              simp
            rw [h1, h2]
          rw [hsum_split]
          have hp_r : (parents.card : ℝ) ≤ 1 := by exact_mod_cast hparents_le
          have hc_r : (children.card : ℝ) ≤ (H.degree z : ℝ) := by exact_mod_cast hch_le
          have hterm1 : (parents.card : ℝ) * ρ ^ (H.dist y z - 1) ≤ ρ ^ (H.dist y z - 1) := by
            nlinarith [pow_nonneg (le_of_lt hρ_pos) (H.dist y z - 1)]
          have hterm2 : (children.card : ℝ) * ρ ^ (H.dist y z + 1) ≤
              (H.degree z : ℝ) * ρ ^ (H.dist y z + 1) :=
            mul_le_mul_of_nonneg_right hc_r (pow_nonneg (le_of_lt hρ_pos) _)
          have hpow_step : ρ ^ (H.dist y z) = ρ * ρ ^ (H.dist y z - 1) := by
            conv_lhs => rw [show H.dist y z = (H.dist y z - 1) + 1 by omega, pow_succ']
          have hdeg_ρ : 1 ≤ (H.degree z : ℝ) * ρ ^ 2 := by
            rw [hρ_sq]
            have : d_min * d_min⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
            nlinarith [hdeg z, inv_pos.mpr (by linarith : (0 : ℝ) < d_min)]
          have hterm1' : ρ ^ (H.dist y z - 1) ≤
              (H.degree z : ℝ) * (ρ * ρ ^ (H.dist y z)) := by
            have h1 : (H.degree z : ℝ) * (ρ * ρ ^ (H.dist y z)) =
                ((H.degree z : ℝ) * ρ ^ 2) * ρ ^ (H.dist y z - 1) := by
              rw [hpow_step]; ring
            rw [h1]
            nlinarith [pow_nonneg (le_of_lt hρ_pos) (H.dist y z - 1)]
          have hterm2' : (H.degree z : ℝ) * ρ ^ (H.dist y z + 1) =
              (H.degree z : ℝ) * (ρ * ρ ^ (H.dist y z)) := by
            rw [pow_succ']
          linarith
      calc
        (1 / (H.degree z : ℝ)) * ∑ w ∈ H.neighborFinset z, Spec.rwPow H k w y
            ≤ (1 / (H.degree z : ℝ)) *
                ((2 * ρ) ^ k * ∑ w ∈ H.neighborFinset z, ρ ^ (H.dist y w)) :=
              mul_le_mul_of_nonneg_left hnb_bound (by positivity)
        _ ≤ (1 / (H.degree z : ℝ)) *
              ((2 * ρ) ^ k * ((H.degree z : ℝ) * (2 * ρ * ρ ^ (H.dist y z)))) := by
              gcongr
        _ = (2 * ρ) ^ (k + 1) * ρ ^ (H.dist y z) := by
              have hne : (H.degree z : ℝ) ≠ 0 := ne_of_gt hdeg_pos
              have hrew : (1 / (H.degree z : ℝ)) *
                  ((2 * ρ) ^ k * ((H.degree z : ℝ) * (2 * ρ * ρ ^ (H.dist y z)))) =
                  ((H.degree z : ℝ) / (H.degree z : ℝ)) *
                    ((2 * ρ) ^ (k + 1) * ρ ^ (H.dist y z)) := by
                rw [pow_succ']; ring
              rw [hrew, div_self hne, one_mul]
  by_cases hball : H.Reachable x y ∧ H.dist x y ≤ ℓ
  · have hryx : H.Reachable y x := hball.1.symm
    have hdyx : H.dist y x ≤ 2 * ℓ - ℓ := by rw [SimpleGraph.dist_comm]; omega
    have h1 := hind ℓ le_rfl x hryx hdyx
    have hρ_pow : ρ ^ (H.dist y x) ≤ 1 := pow_le_one₀ (le_of_lt hρ_pos) hρ_le1
    have h2 : 2 * ρ = 2 / Real.sqrt d_min := by simp [ρ, div_eq_mul_inv]
    calc
      Spec.rwPow H ℓ x y ≤ (2 * ρ) ^ ℓ * ρ ^ (H.dist y x) := h1
      _ ≤ (2 * ρ) ^ ℓ * 1 := mul_le_mul_of_nonneg_left hρ_pow (by positivity)
      _ = (2 / Real.sqrt d_min) ^ ℓ := by rw [mul_one, h2]
  · rw [rwPow_eq_zero_of_not_ball H ℓ x y hball]
    positivity

/-- Equation (4.1) for Section 6: for `d ≥ 2^22`, `girth(H) > 4 * ℓ`, and `d/2 ≤ H.degree z`,
`rwPow H (sec6_ell d T) x y ≤ (sec6_K d T : ℝ) ^ (-43 : ℤ)`. -/
theorem rwPow_sec6_ell_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} (hbip : BipartiteParts H L R)
    {d : ℕ} {T : ℝ} (hd : 2 ^ 22 ≤ d)
    (hgirth : Spec.girthGt H (4 * Spec.sec6_ell d T))
    (hdeg : ∀ z : V, (d : ℝ) / 2 ≤ (H.degree z : ℝ)) (x y : V) :
    Spec.rwPow H (Spec.sec6_ell d T) x y ≤ ((Spec.sec6_K d T : ℝ)) ^ (-43 : ℤ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2 : 1 ≤ (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    linarith
  have h1 := rwPow_le_of_high_girth H hbip hgirth hd2 hdeg x y
  have hsq : (2 / Real.sqrt ((d : ℝ) / 2)) ^ 2 = 8 / (d : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
    ring
  have h50 : (8 / (d : ℝ)) ^ 50 ≤ (d : ℝ) ^ (-43 : ℤ) := by
    rw [div_pow, zpow_neg, zpow_ofNat, div_le_iff₀ (pow_pos hd_pos 50)]
    have hpow : (8 : ℝ) ^ 50 ≤ (d : ℝ) ^ 7 := by
      have hnat : (8 : ℕ) ^ 50 ≤ d ^ 7 := by
        calc
          (8 : ℕ) ^ 50 = 2 ^ 150 := by norm_num
          _ ≤ 2 ^ 154 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          _ = (2 ^ 22) ^ 7 := by norm_num
          _ ≤ d ^ 7 := Nat.pow_le_pow_left hd 7
      exact_mod_cast hnat
    have hmul : ((d : ℝ) ^ 43)⁻¹ * (d : ℝ) ^ 50 = (d : ℝ) ^ 7 := by
      rw [show (50 : ℕ) = 43 + 7 by norm_num, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 43 (ne_of_gt hd_pos)), one_mul]
    linarith
  have hpow_ell : (2 / Real.sqrt ((d : ℝ) / 2)) ^ Spec.sec6_ell d T ≤
      ((Spec.sec6_K d T : ℝ)) ^ (-43 : ℤ) := by
    have hrew1 : Spec.sec6_ell d T = 2 * (50 * Spec.sec6_u d T) := by
      unfold Spec.sec6_ell; ring
    rw [hrew1, pow_mul, hsq, pow_mul]
    have hle := pow_le_pow_left₀ (by positivity) h50 (Spec.sec6_u d T)
    have hrew2 : ((d : ℝ) ^ (-43 : ℤ)) ^ Spec.sec6_u d T =
        ((Spec.sec6_K d T : ℝ)) ^ (-43 : ℤ) := by
      unfold Spec.sec6_K
      rw [Nat.cast_pow, ← zpow_natCast ((d : ℝ) ^ (-43 : ℤ)), ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast]
    rwa [hrew2] at hle
  exact le_trans h1 hpow_ell

/-! ## Section 3: Pair Contraction, Directed Cycles, and Deterministic Cover Properties -/

lemma existsUnique_adj_of_isPerfectMatching {U : Type} [Fintype U]
    {M : SimpleGraph U} [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M) (x : U) :
    ∃! y : U, M.Adj x y := by
  have hcard : (M.neighborFinset x).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hM x
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  refine ⟨y, ?_, ?_⟩
  · exact (SimpleGraph.mem_neighborFinset M _ _).mp (hy.symm ▸ Finset.mem_singleton_self y)
  · intro z hz
    have hmem : z ∈ ({y} : Finset U) := hy ▸ (SimpleGraph.mem_neighborFinset M _ _).mpr hz
    exact Finset.mem_singleton.mp hmem

/-- The unique partner of `x` in a perfect matching `M`. -/
noncomputable def partnerOf {U : Type} [Fintype U]
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M) (x : U) : U :=
  (existsUnique_adj_of_isPerfectMatching hM x).choose

lemma adj_partnerOf {U : Type} [Fintype U]
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M) (x : U) :
    M.Adj x (partnerOf M hM x) :=
  (existsUnique_adj_of_isPerfectMatching hM x).choose_spec.1

lemma partnerOf_eq_iff {U : Type} [Fintype U]
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M) (x y : U) :
    partnerOf M hM x = y ↔ M.Adj x y := by
  constructor
  · rintro rfl; exact adj_partnerOf M hM x
  · intro h; exact ((existsUnique_adj_of_isPerfectMatching hM x).choose_spec.2 y h).symm

lemma partnerOf_partnerOf {U : Type} [Fintype U]
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M) (x : U) :
    partnerOf M hM (partnerOf M hM x) = x :=
  (partnerOf_eq_iff M hM _ _).mpr (adj_partnerOf M hM x).symm

lemma partnerOf_ne {U : Type} [Fintype U]
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M) (x : U) :
    partnerOf M hM x ≠ x :=
  (adj_partnerOf M hM x).ne'

lemma partnerOf_injective {U : Type} [Fintype U]
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M) :
    Function.Injective (partnerOf M hM) := by
  intro x y h
  have := congrArg (partnerOf M hM) h
  simpa [partnerOf_partnerOf] using this

/-- Pairs contracted from `M`, indexed by their left vertex `x ∈ U ∩ L`. -/
abbrev LPair {V : Type} (L : Set V) (U : Finset V) := {x : U // x.1 ∈ L}

lemma partnerOf_not_mem_left {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj] (hMsub : M ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) {x : U} (hx : x.1 ∈ L) :
    (partnerOf M hM x).1 ∉ L := by
  have hadj : H.Adj x.1 (partnerOf M hM x).1 := hMsub (adj_partnerOf M hM x)
  rcases hbip.edges_between hadj with ⟨_, hR⟩ | ⟨hR, _⟩
  · exact Set.disjoint_right.mp hbip.disjoint hR
  · exact (Set.disjoint_left.mp hbip.disjoint hx hR).elim

lemma partnerOf_mem_left {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj] (hMsub : M ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) {x : U} (hx : x.1 ∉ L) :
    (partnerOf M hM x).1 ∈ L := by
  have hadj : H.Adj x.1 (partnerOf M hM x).1 := hMsub (adj_partnerOf M hM x)
  rcases hbip.edges_between hadj with ⟨hL, _⟩ | ⟨_, hL⟩
  · exact (hx hL).elim
  · exact hL

/-- The permutation on `LPair L U` sending a pair `p` along its right vertex's `F`-edge to the
next left vertex. -/
noncomputable def nextPerm {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    {M F : SimpleGraph U} [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F) :
    Equiv.Perm (LPair L U) where
  toFun p := ⟨partnerOf F hF (partnerOf M hM p.1),
    partnerOf_mem_left hbip hFsub hF (partnerOf_not_mem_left hbip hMsub hM p.2)⟩
  invFun p := ⟨partnerOf M hM (partnerOf F hF p.1),
    partnerOf_mem_left hbip hMsub hM (partnerOf_not_mem_left hbip hFsub hF p.2)⟩
  left_inv p := Subtype.ext (by simp [partnerOf_partnerOf])
  right_inv p := Subtype.ext (by simp [partnerOf_partnerOf])

/-- Map any vertex `x : U` to the unique `M`-pair containing it. -/
noncomputable def pairOf {V : Type} {H : SimpleGraph V} {L R : Set V}
    [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hM : Spec.IsPerfectMatching M) (x : U) : LPair L U :=
  if hx : x.1 ∈ L then ⟨x, hx⟩
  else ⟨partnerOf M hM x, partnerOf_mem_left hbip hMsub hM hx⟩

/-- The two vertices in `V` forming pair `p`. -/
noncomputable def pairVerts {V : Type} [DecidableEq V] {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    (p : LPair L U) : Finset V :=
  {p.1.1, (partnerOf M hM p.1).1}

lemma mem_pairVerts_pairOf {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hM : Spec.IsPerfectMatching M) (x : U) :
    x.1 ∈ pairVerts M hM (pairOf hbip hMsub hM x) := by
  unfold pairOf pairVerts
  split_ifs with hx
  · simp
  · simp [partnerOf_partnerOf]

lemma pairOf_eq_of_mem_pairVerts {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hM : Spec.IsPerfectMatching M)
    {x : U} {p : LPair L U} (hx : x.1 ∈ pairVerts M hM p) :
    pairOf hbip hMsub hM x = p := by
  unfold pairVerts at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h1 | h2
  · have hxu : x = p.1 := Subtype.ext h1
    subst hxu
    unfold pairOf
    simp [p.2]
  · have hxu : x = partnerOf M hM p.1 := Subtype.ext h2
    subst hxu
    have hnot : (partnerOf M hM p.1).1 ∉ L := partnerOf_not_mem_left hbip hMsub hM p.2
    unfold pairOf
    simp [hnot, partnerOf_partnerOf]

/-- Closed neighborhood in `H` of the two vertices of pair `p`. -/
noncomputable def pairNeighborhood {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    (p : LPair L U) : Finset V :=
  pairVerts M hM p ∪ H.neighborFinset p.1.1 ∪ H.neighborFinset (partnerOf M hM p.1).1

/-- Pair weight `ω(pairNeighborhood p)` (independent of `F`). -/
noncomputable def pairWeight {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    (ω : V → ℝ) (p : LPair L U) : ℝ :=
  ∑ v ∈ pairNeighborhood H M hM p, ω v

lemma card_pairNeighborhood_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {Δ : ℕ} (hΔ : ∀ v : V, H.degree v ≤ Δ) (p : LPair L U) :
    (pairNeighborhood H M hM p).card ≤ 2 * Δ + 2 := by
  unfold pairNeighborhood pairVerts
  have h1 : ({p.1.1, (partnerOf M hM p.1).1} : Finset V).card ≤ 2 := Finset.card_le_two
  have h2 : (H.neighborFinset p.1.1).card ≤ Δ := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ _
  have h3 : (H.neighborFinset (partnerOf M hM p.1).1).card ≤ Δ := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ _
  have hu1 := Finset.card_union_le ({p.1.1, (partnerOf M hM p.1).1} ∪ H.neighborFinset p.1.1)
    (H.neighborFinset (partnerOf M hM p.1).1)
  have hu2 := Finset.card_union_le ({p.1.1, (partnerOf M hM p.1).1} : Finset V)
    (H.neighborFinset p.1.1)
  omega

lemma pairWeight_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {ω : V → ℝ} (hω : ∀ v, 0 ≤ ω v) (p : LPair L U) :
    0 ≤ pairWeight H M hM ω p :=
  Finset.sum_nonneg (fun v _ => hω v)

lemma pairWeight_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {Δ : ℕ} (hΔ : ∀ v : V, H.degree v ≤ Δ)
    {ω : V → ℝ} {W_inf : ℝ} (hW : 0 ≤ W_inf) (hω_le : ∀ v, ω v ≤ W_inf) (p : LPair L U) :
    pairWeight H M hM ω p ≤ ((2 * Δ + 2 : ℕ) : ℝ) * W_inf := by
  calc
    pairWeight H M hM ω p ≤ ∑ _v ∈ pairNeighborhood H M hM p, W_inf :=
      Finset.sum_le_sum (fun v _ => hω_le v)
    _ = ((pairNeighborhood H M hM p).card : ℝ) * W_inf := by simp
    _ ≤ ((2 * Δ + 2 : ℕ) : ℝ) * W_inf := by
      gcongr
      exact_mod_cast card_pairNeighborhood_le H M hM hΔ p

lemma sum_pairWeight_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] (hbip : BipartiteParts H L R)
    {U : Finset V} (M : SimpleGraph U) [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hM : Spec.IsPerfectMatching M)
    {Δ : ℕ} (hΔ : ∀ v : V, H.degree v ≤ Δ)
    {ω : V → ℝ} (hω : ∀ v, 0 ≤ ω v) :
    ∑ p : LPair L U, pairWeight H M hM ω p ≤ ((Δ + 1 : ℕ) : ℝ) * ∑ v : V, ω v := by
  classical
  have hswap : ∑ p : LPair L U, pairWeight H M hM ω p =
      ∑ v : V, ((Finset.univ.filter (fun p : LPair L U => v ∈ pairNeighborhood H M hM p)).card : ℝ) *
        ω v := by
    unfold pairWeight
    have h1 : ∀ p : LPair L U, ∑ v ∈ pairNeighborhood H M hM p, ω v =
        ∑ v : V, if v ∈ pairNeighborhood H M hM p then ω v else 0 := fun p => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum (fun v _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (hω v)
  have hcard_le : (Finset.univ.filter (fun p : LPair L U => v ∈ pairNeighborhood H M hM p)).card ≤
      Δ + 1 := by
    let S_v : Finset V := insert v (H.neighborFinset v)
    have hinj : ∀ p ∈ Finset.univ.filter (fun p : LPair L U => v ∈ pairNeighborhood H M hM p),
        ∃ w ∈ S_v, ∃ hw : w ∈ U, pairOf hbip hMsub hM ⟨w, hw⟩ = p := by
      intro p hp
      have hmem := (Finset.mem_filter.mp hp).2
      unfold pairNeighborhood at hmem
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset] at hmem
      rcases hmem with (hpair | hadj1) | hadj2
      · have hvU : v ∈ U := by
          unfold pairVerts at hpair
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
          rcases hpair with rfl | rfl <;> exact Subtype.coe_prop _
        exact ⟨v, Finset.mem_insert_self v _, hvU,
          pairOf_eq_of_mem_pairVerts hbip hMsub hM (x := ⟨v, hvU⟩) hpair⟩
      · refine ⟨p.1.1, Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H _ _).mpr hadj1.symm),
          p.1.2, ?_⟩
        exact pairOf_eq_of_mem_pairVerts hbip hMsub hM (x := p.1) (by simp [pairVerts])
      · refine ⟨(partnerOf M hM p.1).1,
          Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H _ _).mpr hadj2.symm),
          (partnerOf M hM p.1).2, ?_⟩
        exact pairOf_eq_of_mem_pairVerts hbip hMsub hM (x := partnerOf M hM p.1)
          (by simp [pairVerts])
    let img : Finset (LPair L U) :=
      S_v.biUnion (fun w => if hw : w ∈ U then {pairOf hbip hMsub hM ⟨w, hw⟩} else ∅)
    have hsub : Finset.univ.filter (fun p : LPair L U => v ∈ pairNeighborhood H M hM p) ⊆ img := by
      intro p hp
      rcases hinj p hp with ⟨w, hwS, hwU, hpeq⟩
      exact Finset.mem_biUnion.mpr ⟨w, hwS, by simp [hwU, hpeq]⟩
    have hS_le : S_v.card ≤ Δ + 1 := by
      have h1 : (insert v (H.neighborFinset v)).card ≤ (H.neighborFinset v).card + 1 :=
        Finset.card_insert_le v (H.neighborFinset v)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      have h2 := hΔ v
      change (insert v (H.neighborFinset v)).card ≤ Δ + 1
      omega
    have himg_le : img.card ≤ S_v.card := by
      calc
        img.card ≤ ∑ w ∈ S_v,
            (if hw : w ∈ U then ({pairOf hbip hMsub hM ⟨w, hw⟩} : Finset (LPair L U)) else ∅).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ S_v, 1 := Finset.sum_le_sum (fun w _ => by split_ifs <;> simp)
        _ = S_v.card := by simp
    exact le_trans (Finset.card_le_card hsub) (le_trans himg_le hS_le)
  exact_mod_cast hcard_le

/-- The spanning subgraph `keepGraph M F Cut` obtained from `M ⊔ F` by deleting the outgoing
`F`-edge `{partnerM p, nextF p}` for every `p ∈ Cut`. -/
noncomputable def keepGraph {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Cut : Finset (LPair L U)) : SimpleGraph U :=
  M ⊔ SimpleGraph.fromEdgeSet
    {e : Sym2 U | ∃ p : LPair L U, p ∉ Cut ∧
      e = s(partnerOf M hM p.1, (nextPerm hbip hMsub hFsub hM hF p).1)}

lemma keepGraph_ge_M {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Cut : Finset (LPair L U)) :
    M ≤ keepGraph hbip M F hMsub hFsub hM hF Cut :=
  le_sup_left

lemma keepGraph_le_sup {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Cut : Finset (LPair L U)) :
    keepGraph hbip M F hMsub hFsub hM hF Cut ≤ M ⊔ F := by
  refine sup_le le_sup_left ?_
  intro x y hxy
  rw [SimpleGraph.fromEdgeSet_adj] at hxy
  rcases hxy.1 with ⟨p, _, he⟩
  right
  have hadj : F.Adj (partnerOf M hM p.1) (nextPerm hbip hMsub hFsub hM hF p).1 :=
    adj_partnerOf F hF (partnerOf M hM p.1)
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

lemma keepGraph_degree_le_two {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Cut : Finset (LPair L U))
    [DecidableRel (keepGraph hbip M F hMsub hFsub hM hF Cut).Adj] (x : U) :
    (keepGraph hbip M F hMsub hFsub hM hF Cut).degree x ≤ 2 := by
  classical
  have hsub : (keepGraph hbip M F hMsub hFsub hM hF Cut).neighborFinset x ⊆
      M.neighborFinset x ∪ F.neighborFinset x := by
    intro y hy
    have hadj := keepGraph_le_sup hbip M F hMsub hFsub hM hF Cut
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
    exact hadj
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    ((keepGraph hbip M F hMsub hFsub hM hF Cut).neighborFinset x).card
        ≤ (M.neighborFinset x ∪ F.neighborFinset x).card := Finset.card_le_card hsub
    _ ≤ (M.neighborFinset x).card + (F.neighborFinset x).card := Finset.card_union_le _ _
    _ = M.degree x + F.degree x := by
          simp only [SimpleGraph.card_neighborFinset_eq_degree]
    _ = 2 := by rw [hM x, hF x]

lemma mem_endSet_keepGraph_iff {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M F)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Cut : Finset (LPair L U))
    [DecidableRel (keepGraph hbip M F hMsub hFsub hM hF Cut).Adj] (x : U) :
    x ∈ Spec.endSet (keepGraph hbip M F hMsub hFsub hM hF Cut) ↔
      ∃ p ∈ Cut, x = partnerOf M hM p.1 ∨ x = (nextPerm hbip hMsub hFsub hM hF p).1 := by
  classical
  let K := keepGraph hbip M F hMsub hFsub hM hF Cut
  let σ := nextPerm hbip hMsub hFsub hM hF
  have hMF_ne : partnerOf M hM x ≠ partnerOf F hF x := by
    intro heq
    have h1 := adj_partnerOf M hM x
    have h2 := adj_partnerOf F hF x
    rw [← heq] at h2
    exact hdisj x (partnerOf M hM x) ⟨h1, h2⟩
  have hK_M : K.Adj x (partnerOf M hM x) :=
    keepGraph_ge_M hbip M F hMsub hFsub hM hF Cut (adj_partnerOf M hM x)
  have hK_sub : ∀ y, K.Adj x y → y = partnerOf M hM x ∨ y = partnerOf F hF x := by
    intro y hy
    rcases keepGraph_le_sup hbip M F hMsub hFsub hM hF Cut hy with hMy | hFy
    · exact Or.inl ((partnerOf_eq_iff M hM x y).mpr hMy).symm
    · exact Or.inr ((partnerOf_eq_iff F hF x y).mpr hFy).symm
  have hdeg1_iff : K.degree x = 1 ↔ ¬ K.Adj x (partnerOf F hF x) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hKF : K.Adj x (partnerOf F hF x)
    · have heq : K.neighborFinset x = {partnerOf M hM x, partnerOf F hF x} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hK_sub y, fun h => h.elim (fun hy => hy ▸ hK_M) (fun hy => hy ▸ hKF)⟩
      rw [heq, Finset.card_pair hMF_ne]
      simp [hKF]
    · have heq : K.neighborFinset x = {partnerOf M hM x} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hy
          rcases hK_sub y hy with rfl | rfl
          · rfl
          · exact (hKF hy).elim
        · rintro rfl; exact hK_M
      rw [heq, Finset.card_singleton]
      simp [hKF]
  have hKF_iff : K.Adj x (partnerOf F hF x) ↔
      ∃ p : LPair L U, p ∉ Cut ∧
        s(x, partnerOf F hF x) = s(partnerOf M hM p.1, (σ p).1) := by
    unfold K keepGraph
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    constructor
    · rintro (hM_adj | ⟨⟨p, hp, he⟩, _⟩)
      · exact (hdisj x (partnerOf F hF x) ⟨hM_adj, adj_partnerOf F hF x⟩).elim
      · exact ⟨p, hp, he⟩
    · rintro ⟨p, hp, he⟩
      exact Or.inr ⟨⟨p, hp, he⟩, (adj_partnerOf F hF x).ne⟩
  simp only [Spec.endSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hdeg1_iff, hKF_iff]
  by_cases hxL : x.1 ∈ L
  · let p₀ : LPair L U := σ.symm ⟨x, hxL⟩
    have hp₀_eq : (σ p₀).1 = x := by simp [p₀]
    have hp₀_M : partnerOf M hM p₀.1 = partnerOf F hF x := by
      simp [p₀, σ, nextPerm, partnerOf_partnerOf]
    constructor
    · intro hnot
      refine ⟨p₀, ?_, Or.inr hp₀_eq.symm⟩
      by_contra hnc
      exact hnot ⟨p₀, hnc, by rw [hp₀_eq, hp₀_M, Sym2.eq_swap]⟩
    · rintro ⟨p, hpCut, hx1 | hx2⟩ hEx
      · have := partnerOf_not_mem_left hbip hMsub hM p.2
        rw [← hx1] at this
        exact this hxL
      · rcases hEx with ⟨q, hqNot, hseq⟩
        have hqp : q = p := by
          rcases Sym2.eq_iff.mp hseq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := partnerOf_not_mem_left hbip hMsub hM q.2
            rw [← h1] at this; exact (this hxL).elim
          · have hσ : σ q = σ p := Subtype.ext (by rw [← h1, hx2])
            exact σ.injective hσ
        exact hqNot (hqp ▸ hpCut)
  · let p₀ : LPair L U := ⟨partnerOf M hM x, partnerOf_mem_left hbip hMsub hM hxL⟩
    have hp₀_M : partnerOf M hM p₀.1 = x := by simp [p₀, partnerOf_partnerOf]
    have hp₀_σ : (σ p₀).1 = partnerOf F hF x := by simp [p₀, σ, nextPerm, partnerOf_partnerOf]
    constructor
    · intro hnot
      refine ⟨p₀, ?_, Or.inl hp₀_M.symm⟩
      by_contra hnc
      exact hnot ⟨p₀, hnc, by rw [hp₀_M, hp₀_σ]⟩
    · rintro ⟨p, hpCut, hx1 | hx2⟩ hEx
      · rcases hEx with ⟨q, hqNot, hseq⟩
        have hqp : q = p := by
          rcases Sym2.eq_iff.mp hseq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Subtype.ext (partnerOf_injective M hM (by rw [← h1, hx1]))
          · exact (hxL (h1 ▸ (σ q).2)).elim
        exact hqNot (hqp ▸ hpCut)
      · exact hxL (hx2 ▸ (σ p).2)

/-- Every end vertex of `keepGraph M F Cut` lies in `pairNeighborhood H M p` for some `p ∈ Cut`. -/
lemma endSet_keepGraph_subset_biUnion_pairNeighborhood {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {L R : Set V} [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M F)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Cut : Finset (LPair L U))
    [DecidableRel (keepGraph hbip M F hMsub hFsub hM hF Cut).Adj] :
    (Spec.endSet (keepGraph hbip M F hMsub hFsub hM hF Cut)).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Cut.biUnion (pairNeighborhood H M hM) := by
  intro v hv
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hv
  rcases hv with ⟨x, hx, rfl⟩
  rw [mem_endSet_keepGraph_iff hbip M F hMsub hFsub hdisj hM hF Cut] at hx
  rcases hx with ⟨p, hpCut, rfl | rfl⟩
  · exact Finset.mem_biUnion.mpr ⟨p, hpCut, by simp [pairNeighborhood, pairVerts]⟩
  · refine Finset.mem_biUnion.mpr ⟨p, hpCut, ?_⟩
    have hadj : H.Adj (partnerOf M hM p.1).1 (nextPerm hbip hMsub hFsub hM hF p).1.1 :=
      hFsub (adj_partnerOf F hF (partnerOf M hM p.1))
    unfold pairNeighborhood
    exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset H _ _).mpr hadj)

/-- Distance predicate `VertsClose H R a b`: `a` and `b` are reachable at distance `≤ R`. -/
def VertsClose {V : Type} (H : SimpleGraph V) (R : ℕ) (a b : V) : Prop :=
  H.Reachable a b ∧ H.dist a b ≤ R

lemma vertsClose_symm {V : Type} {H : SimpleGraph V} {R : ℕ} {a b : V}
    (h : VertsClose H R a b) : VertsClose H R b a :=
  ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩

/-- Pair distance predicate: some vertex of `p` is within `H`-distance `R` of some vertex of `q`. -/
def PairClose {V : Type} [DecidableEq V] (H : SimpleGraph V) {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    (R : ℕ) (p q : LPair L U) : Prop :=
  ∃ a ∈ pairVerts M hM p, ∃ b ∈ pairVerts M hM q, VertsClose H R a b

/-- Mutual separation between two vertex sets: no `a ∈ A` and `b ∈ B` are within `H`-distance `R`. -/
def SetsFar {V : Type} (H : SimpleGraph V) (R : ℕ) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ VertsClose H R a b

lemma setsFar_symm {V : Type} {H : SimpleGraph V} {R : ℕ} {A B : Finset V}
    (h : SetsFar H R A B) : SetsFar H R B A :=
  fun b hb a ha hcl => h a ha b hb (vertsClose_symm hcl)

lemma ball_meets_at_most_one_of_setsFar {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {l u : ℕ} (hl : l ≤ u) {A B : Finset V}
    (hfar : SetsFar H (2 * u) A B) (x : V) :
    (A ∩ Spec.ballFinset H x l = ∅) ∨ (B ∩ Spec.ballFinset H x l = ∅) := by
  by_contra hboth
  push Not at hboth
  rcases hboth.1 with ⟨a, ha⟩
  rcases hboth.2 with ⟨b, hb⟩
  have haA : a ∈ A := (Finset.mem_inter.mp ha).1
  have haB : H.Reachable x a ∧ H.dist x a ≤ l := l62_mem_ballFinset_iff.mp (Finset.mem_inter.mp ha).2
  have hbB : b ∈ B := (Finset.mem_inter.mp hb).1
  have hbBall : H.Reachable x b ∧ H.dist x b ≤ l := l62_mem_ballFinset_iff.mp (Finset.mem_inter.mp hb).2
  have hcl : VertsClose H (2 * u) a b := by
    refine ⟨haB.1.symm.trans hbBall.1, ?_⟩
    have htri := dist_triangle_of_reachable haB.1.symm hbBall.1
    have hcomm : H.dist a x = H.dist x a := SimpleGraph.dist_comm
    omega
  exact hfar a haA b hbB hcl

/-- Expand a valid sequence of pairs `τ : Fin (k + 1) → LPair L U` into an alternating `M-J` walk
of length `2 * k` in `H`. -/
noncomputable def expandTrailWalk {V : Type} {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) :
    ∀ {k : ℕ} (τ : Fin (k + 1) → LPair L U),
      (∀ r : Fin k, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1) →
      H.Walk (τ 0).1.1 (τ (Fin.last k)).1.1
  | 0, _, _ => SimpleGraph.Walk.nil
  | _ + 1, τ, hadj =>
      SimpleGraph.Walk.cons
        (show H.Adj (τ 0).1.1 (partnerOf M hM (τ 0).1).1 from
          hMsub (adj_partnerOf M hM (τ 0).1))
        (SimpleGraph.Walk.cons
          (show H.Adj (partnerOf M hM (τ 0).1).1 (τ (0 : Fin _).succ).1.1 from
            hJsub (by simpa using hadj 0))
          (expandTrailWalk hMsub hJsub hM (fun r => τ r.succ) (fun r => hadj r.succ)))

lemma expandTrailWalk_length {V : Type} {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) :
    ∀ {k : ℕ} (τ : Fin (k + 1) → LPair L U)
      (hadj : ∀ r : Fin k, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1),
      (expandTrailWalk hMsub hJsub hM τ hadj).length = 2 * k
  | 0, _, _ => rfl
  | k + 1, τ, hadj => by
      simp only [expandTrailWalk, SimpleGraph.Walk.length_cons]
      rw [expandTrailWalk_length hMsub hJsub hM (fun r => τ r.succ) (fun r => hadj r.succ)]
      ring

lemma expandTrailWalk_getVert_even {V : Type} {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) :
    ∀ {k : ℕ} (τ : Fin (k + 1) → LPair L U)
      (hadj : ∀ r : Fin k, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1)
      (r : Fin (k + 1)),
      (expandTrailWalk hMsub hJsub hM τ hadj).getVert (2 * r.1) = (τ r).1.1
  | 0, τ, _, r => by
      have hr : r = 0 := Fin.ext (by omega)
      subst hr; rfl
  | k + 1, τ, hadj, r => by
      refine Fin.cases ?_ ?_ r
      · rfl
      · intro j
        have h2 : 2 * j.succ.1 = (2 * j.1 + 1) + 1 := by simp; ring
        rw [h2]
        simp only [expandTrailWalk, SimpleGraph.Walk.getVert_cons_succ]
        exact expandTrailWalk_getVert_even hMsub hJsub hM (fun m => τ m.succ)
          (fun m => hadj m.succ) j

lemma expandTrailWalk_getVert_odd {V : Type} {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) :
    ∀ {k : ℕ} (τ : Fin (k + 1) → LPair L U)
      (hadj : ∀ r : Fin k, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1)
      (r : Fin k),
      (expandTrailWalk hMsub hJsub hM τ hadj).getVert (2 * r.1 + 1) =
        (partnerOf M hM (τ r.castSucc).1).1
  | 0, _, _, r => Fin.elim0 r
  | k + 1, τ, hadj, r => by
      refine Fin.cases ?_ ?_ r
      · rfl
      · intro j
        have h2 : 2 * j.succ.1 + 1 = ((2 * j.1 + 1) + 1) + 1 := by simp; ring
        rw [h2]
        simp only [expandTrailWalk, SimpleGraph.Walk.getVert_cons_succ]
        exact expandTrailWalk_getVert_odd hMsub hJsub hM (fun m => τ m.succ)
          (fun m => hadj m.succ) j

lemma expandTrailWalk_isNonbacktracking {V : Type} {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M) :
    ∀ {k : ℕ} (τ : Fin (k + 1) → LPair L U)
      (hadj : ∀ r : Fin k, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1),
      IsNonbacktracking (expandTrailWalk hMsub hJsub hM τ hadj)
  | 0, _, _ => IsNonbacktracking.nil
  | 1, τ, hadj => by
      dsimp only [expandTrailWalk]
      have hne : (τ 0).1.1 ≠ (τ 1).1.1 := by
        intro heq
        have h1 : M.Adj (partnerOf M hM (τ 0).1) (τ 0).1 := (adj_partnerOf M hM (τ 0).1).symm
        have h2 : J.Adj (partnerOf M hM (τ 0).1) (τ 1).1 := by simpa using hadj 0
        have heqU : (τ 0).1 = (τ 1).1 := Subtype.ext heq
        rw [← heqU] at h2
        exact hdisj _ _ ⟨h1, h2⟩
      exact IsNonbacktracking.cons_cons _ _ SimpleGraph.Walk.nil hne
        (IsNonbacktracking.single _)
  | k + 2, τ, hadj => by
      dsimp only [expandTrailWalk]
      have hne1 : (τ 0).1.1 ≠ (τ (0 : Fin (k + 2)).succ).1.1 := by
        intro heq
        have h1 : M.Adj (partnerOf M hM (τ 0).1) (τ 0).1 := (adj_partnerOf M hM (τ 0).1).symm
        have h2 : J.Adj (partnerOf M hM (τ 0).1) (τ (0 : Fin (k + 2)).succ).1 := by
          simpa using hadj 0
        have heqU : (τ 0).1 = (τ (0 : Fin (k + 2)).succ).1 := Subtype.ext heq
        rw [← heqU] at h2
        exact hdisj _ _ ⟨h1, h2⟩
      have hne2 : (partnerOf M hM (τ 0).1).1 ≠
          (partnerOf M hM (τ (0 : Fin (k + 2)).succ).1).1 := by
        intro heq
        have h1 : M.Adj (τ (0 : Fin (k + 2)).succ).1
            (partnerOf M hM (τ (0 : Fin (k + 2)).succ).1) := adj_partnerOf M hM _
        have h2 : J.Adj (τ (0 : Fin (k + 2)).succ).1 (partnerOf M hM (τ 0).1) :=
          (by simpa using hadj 0 : J.Adj (partnerOf M hM (τ 0).1) _).symm
        have heqU : partnerOf M hM (τ 0).1 = partnerOf M hM (τ (0 : Fin (k + 2)).succ).1 :=
          Subtype.ext heq
        rw [heqU] at h2
        exact hdisj _ _ ⟨h1, h2⟩
      refine IsNonbacktracking.cons_cons _ _ _ hne1 ?_
      refine IsNonbacktracking.cons_cons _ _ _ hne2 ?_
      exact expandTrailWalk_isNonbacktracking hMsub hJsub hdisj hM
        (fun r => τ r.succ) (fun r => hadj r.succ)

/-- High-girth uniqueness of an `h_cut`-step pair trail given its endpoints. -/
theorem unique_trail_of_high_girth {V : Type} {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M)
    {k : ℕ} (hgirth : Spec.girthGt H (4 * k))
    {τ₁ τ₂ : Fin (k + 1) → LPair L U}
    (hadj₁ : ∀ r : Fin k, J.Adj (partnerOf M hM (τ₁ r.castSucc).1) (τ₁ r.succ).1)
    (hadj₂ : ∀ r : Fin k, J.Adj (partnerOf M hM (τ₂ r.castSucc).1) (τ₂ r.succ).1)
    (h0 : τ₁ 0 = τ₂ 0) (hlast : τ₁ (Fin.last k) = τ₂ (Fin.last k)) :
    τ₁ = τ₂ := by
  let w₁ := expandTrailWalk hMsub hJsub hM τ₁ hadj₁
  let w₂ := (expandTrailWalk hMsub hJsub hM τ₂ hadj₂).copy
    (congrArg (fun p => p.1.1) h0.symm) (congrArg (fun p => p.1.1) hlast.symm)
  have hw₁_nb : IsNonbacktracking w₁ := expandTrailWalk_isNonbacktracking hMsub hJsub hdisj hM τ₁ hadj₁
  have hw₂_nb : IsNonbacktracking w₂ :=
    (expandTrailWalk_isNonbacktracking hMsub hJsub hdisj hM τ₂ hadj₂).copy _ _
  have hw₁_len : w₁.length ≤ 2 * k := le_of_eq (expandTrailWalk_length hMsub hJsub hM τ₁ hadj₁)
  have hw₂_len : w₂.length ≤ 2 * k := by
    simp only [w₂, SimpleGraph.Walk.length_copy]
    exact le_of_eq (expandTrailWalk_length hMsub hJsub hM τ₂ hadj₂)
  have heq : w₁ = w₂ := unique_nonbacktracking_of_high_girth
    (l := 2 * k) (fun x c hc => by have := hgirth x c hc; omega) hw₁_nb hw₂_nb hw₁_len hw₂_len
  funext r
  apply Subtype.ext
  apply Subtype.ext
  have h1 := expandTrailWalk_getVert_even hMsub hJsub hM τ₁ hadj₁ r
  have h2 := expandTrailWalk_getVert_even hMsub hJsub hM τ₂ hadj₂ r
  have h3 : w₁.getVert (2 * r.1) = w₂.getVert (2 * r.1) := by rw [heq]
  simp only [w₂, SimpleGraph.Walk.getVert_copy] at h3
  rw [← h1, ← h2, h3]

/-- Bad pair predicate for `F` with parameters `(L_len, h_cut, R_close)`:
within `4 * L_len` steps along `nextPerm`, some two pairs at least `h_cut` steps apart
are within `H`-distance `R_close`. -/
def isBadPair {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (L_len h_cut R_close : ℕ) (p : LPair L U) : Prop :=
  let σ := nextPerm hbip hMsub hFsub hM hF
  ∃ j ≤ 4 * L_len, ∃ i : ℕ, i + h_cut ≤ j ∧
    PairClose H M hM R_close (σ^[i] p) (σ^[j] p)

/-- Stopping step `recLen` of a bad pair (0 if not bad). -/
noncomputable def recLen {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (L_len h_cut R_close : ℕ) (p : LPair L U) : ℕ := by
  classical
  exact if h : isBadPair hbip M F hMsub hFsub hM hF L_len h_cut R_close p then
    Nat.find h
  else 0

/-- Vertex set of the stopped record of pair `p` (all pairs visited up to step `recLen`). -/
noncomputable def recordVerts {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (L_len h_cut R_close : ℕ) (p : LPair L U) : Finset V :=
  let σ := nextPerm hbip hMsub hFsub hM hF
  let j := recLen hbip M F hMsub hFsub hM hF L_len h_cut R_close p
  (Finset.range (j + 1)).biUnion (fun t => pairVerts M hM (σ^[t] p))

/-- Deterministic Claim 1: every cycle of `nextPerm` of length `≤ 4 * L_len` contains a bad pair
(in fact every pair on it is bad), provided `girthGt H (2 * h_cut)`. -/
theorem short_orbit_isBad {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M F)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    {L_len h_cut R_close : ℕ} (hgirth : Spec.girthGt H (2 * h_cut))
    {p : LPair L U} {k : ℕ} (hk0 : 0 < k) (hk_le : k ≤ 4 * L_len)
    (hret : (nextPerm hbip hMsub hFsub hM hF)^[k] p = p) :
    isBadPair hbip M F hMsub hFsub hM hF L_len h_cut R_close p := by
  let σ := nextPerm hbip hMsub hFsub hM hF
  let τ : Fin (k + 1) → LPair L U := fun r => σ^[r.1] p
  have hadj : ∀ r : Fin k, F.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1 := by
    intro r
    simp only [τ, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
    exact adj_partnerOf F hF (partnerOf M hM (σ^[r.1] p).1)
  have hge : h_cut ≤ k := by
    by_contra hlt
    push Not at hlt
    let w := expandTrailWalk hMsub hFsub hM τ hadj
    have hnb : IsNonbacktracking w := expandTrailWalk_isNonbacktracking hMsub hFsub hdisj hM τ hadj
    have hlen : w.length ≤ 2 * h_cut := by
      rw [expandTrailWalk_length]; omega
    have hpath : w.IsPath := isPath_of_isNonbacktracking_of_high_girth hgirth hnb hlen
    have hend : (τ (Fin.last k)).1.1 = (τ 0).1.1 := by
      simp only [τ, Fin.val_last, Fin.val_zero, Function.iterate_zero, id_eq]
      exact congrArg (fun q => q.1.1) hret
    have hnil : w.length = 0 := by
      let w' : H.Walk (τ 0).1.1 (τ 0).1.1 := w.copy rfl hend
      have hw'_path : w'.IsPath := (SimpleGraph.Walk.isPath_copy w rfl hend).mpr hpath
      have h0 : w' = SimpleGraph.Walk.nil := isPath_eq_nil hw'_path
      have hl : w'.length = 0 := by rw [h0]; rfl
      simpa [w'] using hl
    rw [expandTrailWalk_length] at hnil
    omega
  refine ⟨k, hk_le, 0, by omega, ?_⟩
  simp only [Function.iterate_zero, id_eq, hret]
  exact ⟨p.1.1, by simp [pairVerts], p.1.1, by simp [pairVerts],
    SimpleGraph.Reachable.refl _, by simp⟩

/-- Connected component characterization for `keepGraph M F Cut` under the window-hit invariant:
if `∀ p, ∃ t < 4 * L_len, σ^[t] p ∈ Cut`, then `keepGraph` is a spanning linear forest whose
components each have at most `8 * L_len` vertices, and every surviving path stays inside a
single `20 * ℓ`-ball when its endpoints do (provided `Cut` contains all bad pairs). -/
lemma keepGraph_linearForest_and_structure {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {L R : Set V} [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (_hdisj : Spec.EdgeDisjoint M F)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Cut : Finset (LPair L U))
    [DecidableRel (keepGraph hbip M F hMsub hFsub hM hF Cut).Adj]
    {L_len h_cut ℓ : ℕ}
    (hwin : ∀ p : LPair L U, ∃ t < 4 * L_len,
      (nextPerm hbip hMsub hFsub hM hF)^[t] p ∈ Cut)
    (hbad_sub : ∀ p : LPair L U,
      isBadPair hbip M F hMsub hFsub hM hF L_len h_cut (40 * ℓ) p → p ∈ Cut)
    (hgirth : Spec.girthGt H (2 * h_cut + 40 * ℓ + 10)) :
    let K := keepGraph hbip M F hMsub hFsub hM hF Cut
    Spec.IsLinearForest K ∧
    (∀ x : U, (Finset.univ.filter (fun y : U => K.Reachable x y)).card ≤ 8 * L_len) ∧
    (∀ (x : V) (u v : U),
      u.1 ∈ Spec.ballFinset H x (20 * ℓ) →
      v.1 ∈ Spec.ballFinset H x (20 * ℓ) →
      K.Reachable u v →
      ∀ (p : K.Walk u v), p.IsPath →
        ∀ w ∈ p.support, w.1 ∈ Spec.ballFinset H x (20 * ℓ)) := by
  classical
  let K := keepGraph hbip M F hMsub hFsub hM hF Cut
  let σ := nextPerm hbip hMsub hFsub hM hF
  have hfwd_ex : ∀ p : LPair L U, ∃ t, t < 4 * L_len ∧ σ^[t] p ∈ Cut := hwin
  let fwd : LPair L U → ℕ := fun p => Nat.find (hfwd_ex p)
  have hfwd_lt : ∀ p, fwd p < 4 * L_len := fun p => (Nat.find_spec (hfwd_ex p)).1
  have hfwd_mem : ∀ p, σ^[fwd p] p ∈ Cut := fun p => (Nat.find_spec (hfwd_ex p)).2
  have hfwd_min : ∀ p t, t < fwd p → σ^[t] p ∉ Cut := by
    intro p t ht hmem
    exact Nat.find_min (hfwd_ex p) ht ⟨lt_trans ht (hfwd_lt p), hmem⟩
  have hfwd_step : ∀ p, p ∉ Cut → fwd p = fwd (σ p) + 1 := by
    intro p hp
    have hpos : 0 < fwd p := by
      by_contra h0
      have heq : fwd p = 0 := by omega
      have := hfwd_mem p
      rw [heq, Function.iterate_zero, id_eq] at this
      exact hp this
    have hle1 : fwd (σ p) ≤ fwd p - 1 := by
      refine Nat.find_le ⟨by have := hfwd_lt p; omega, ?_⟩
      have := hfwd_mem p
      rwa [show fwd p = (fwd p - 1) + 1 by omega, Function.iterate_succ_apply] at this
    have hle2 : fwd p ≤ fwd (σ p) + 1 := by
      by_contra hgt
      have hlt : fwd (σ p) + 1 < fwd p := by omega
      have hmem : σ^[fwd (σ p) + 1] p ∈ Cut := by
        rw [Function.iterate_succ_apply]
        exact hfwd_mem (σ p)
      exact hfwd_min p (fwd (σ p) + 1) hlt hmem
    omega
  let Φ : U → ℕ := fun u =>
    if u.1 ∈ L then 2 * fwd (pairOf hbip hMsub hM u) + 1
    else 2 * fwd (pairOf hbip hMsub hM u)
  let term : U → LPair L U := fun u => σ^[fwd (pairOf hbip hMsub hM u)] (pairOf hbip hMsub hM u)
  have hedge_info : ∀ u v : U, K.Adj u v →
      term u = term v ∧ (Φ u = Φ v + 1 ∨ Φ v = Φ u + 1) := by
    intro u v huv
    unfold K keepGraph at huv
    rcases huv with hMuv | hFuv
    · have hp_eq : pairOf hbip hMsub hM u = pairOf hbip hMsub hM v := by
        have hmem : v.1 ∈ pairVerts M hM (pairOf hbip hMsub hM u) := by
          unfold pairOf pairVerts
          split_ifs with huL
          · simp [(partnerOf_eq_iff M hM u v).mpr hMuv]
          · have : partnerOf M hM u = v := (partnerOf_eq_iff M hM u v).mpr hMuv
            simp [this]
        exact (pairOf_eq_of_mem_pairVerts hbip hMsub hM hmem).symm
      have hterm : term u = term v := by simp [term, hp_eq]
      have hHuv : H.Adj u.1 v.1 := hMsub hMuv
      rcases hbip.edges_between hHuv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
      · have hvL : v.1 ∉ L := Set.disjoint_right.mp hbip.disjoint hvR
        exact ⟨hterm, Or.inl (by simp [Φ, huL, hvL, hp_eq])⟩
      · have huL : u.1 ∉ L := Set.disjoint_right.mp hbip.disjoint huR
        exact ⟨hterm, Or.inr (by simp [Φ, huL, hvL, hp_eq])⟩
    · rw [SimpleGraph.fromEdgeSet_adj] at hFuv
      rcases hFuv.1 with ⟨p, hpNot, he⟩
      change s(u, v) = s(partnerOf M hM p.1, (σ p).1) at he
      have hstep := hfwd_step p hpNot
      have hpair_r : pairOf hbip hMsub hM (partnerOf M hM p.1) = p :=
        pairOf_eq_of_mem_pairVerts hbip hMsub hM (by simp [pairVerts])
      have hpair_l : pairOf hbip hMsub hM (σ p).1 = σ p :=
        pairOf_eq_of_mem_pairVerts hbip hMsub hM (by simp [pairVerts])
      have hnotL : (partnerOf M hM p.1).1 ∉ L := partnerOf_not_mem_left hbip hMsub hM p.2
      have hL : (σ p).1.1 ∈ L := (σ p).2
      have hterm_eq : σ^[fwd p] p = σ^[fwd (σ p)] (σ p) := by
        rw [hstep, Function.iterate_succ_apply]
      have hΦ_r : Φ (partnerOf M hM p.1) = 2 * fwd (σ p) + 2 := by
        simp only [Φ, hnotL, ↓reduceIte, hpair_r, hstep]; ring
      have hΦ_l : Φ (σ p).1 = 2 * fwd (σ p) + 1 := by
        simp only [Φ, hL, ↓reduceIte, hpair_l]
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, Or.inl (by rw [hΦ_r, hΦ_l])⟩
        simp only [term, hpair_r, hpair_l, hterm_eq]
      · refine ⟨?_, Or.inr (by rw [hΦ_r, hΦ_l])⟩
        simp only [term, hpair_r, hpair_l, hterm_eq]
  have hterm_reach : ∀ u v : U, K.Reachable u v → term u = term v := by
    intro u v ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hedge_info _ _ hadj).1.trans ih
  have hΦ_inj : ∀ u v : U, term u = term v → Φ u = Φ v → u = v := by
    intro u v hteq hΦeq
    have hL_iff : u.1 ∈ L ↔ v.1 ∈ L := by
      by_cases huL : u.1 ∈ L <;> by_cases hvL : v.1 ∈ L <;>
        simp only [Φ, huL, hvL, ↓reduceIte] at hΦeq
      · exact ⟨fun _ => hvL, fun _ => huL⟩
      · omega
      · omega
      · exact ⟨fun h => (huL h).elim, fun h => (hvL h).elim⟩
    have hfwd_eq : fwd (pairOf hbip hMsub hM u) = fwd (pairOf hbip hMsub hM v) := by
      simp only [Φ] at hΦeq
      split_ifs at hΦeq with huL hvL <;> omega
    have hp_eq : pairOf hbip hMsub hM u = pairOf hbip hMsub hM v := by
      simp only [term] at hteq
      rw [hfwd_eq] at hteq
      exact Function.Injective.iterate σ.injective (fwd (pairOf hbip hMsub hM v)) hteq
    by_cases huL : u.1 ∈ L
    · have hvL : v.1 ∈ L := hL_iff.mp huL
      have h1 : (pairOf hbip hMsub hM u).1 = u := by simp [pairOf, huL]
      have h2 : (pairOf hbip hMsub hM v).1 = v := by simp [pairOf, hvL]
      rw [← h1, ← h2, hp_eq]
    · have hvL : v.1 ∉ L := fun h => huL (hL_iff.mpr h)
      have h1 : (pairOf hbip hMsub hM u).1 = partnerOf M hM u := by simp [pairOf, huL]
      have h2 : (pairOf hbip hMsub hM v).1 = partnerOf M hM v := by simp [pairOf, hvL]
      exact partnerOf_injective M hM (by rw [← h1, ← h2, hp_eq])
  have hacyc : K.IsAcyclic := by
    intro u c hc
    let S : Finset U := c.support.toFinset
    have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨w, hwS, hwMax⟩ := S.exists_max_image Φ hSne
    have hw_mem : w ∈ c.support := List.mem_toFinset.mp hwS
    let c' := c.rotate w hw_mem
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hw_mem).mpr hc
    have hne_sp : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
    have hadj1 : K.Adj w c'.snd := c'.adj_snd hc'.not_nil
    have hadj2 : K.Adj w c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
    have hmem1 : c'.snd ∈ S := List.mem_toFinset.mpr
      ((c.mem_support_rotate_iff w hw_mem).mp (c'.getVert_mem_support 1))
    have hmem2 : c'.penultimate ∈ S := List.mem_toFinset.mpr
      ((c.mem_support_rotate_iff w hw_mem).mp (c'.getVert_mem_support (c'.length - 1)))
    have hmax1 : Φ c'.snd ≤ Φ w := hwMax _ hmem1
    have hmax2 : Φ c'.penultimate ≤ Φ w := hwMax _ hmem2
    have hinfo1 := hedge_info w c'.snd hadj1
    have hinfo2 := hedge_info w c'.penultimate hadj2
    have hΦeq : Φ c'.snd = Φ c'.penultimate := by omega
    have hteq : term c'.snd = term c'.penultimate := hinfo1.1.symm.trans hinfo2.1
    exact hne_sp (hΦ_inj c'.snd c'.penultimate hteq hΦeq)
  have hcomp_le : ∀ x : U, (Finset.univ.filter (fun y : U => K.Reachable x y)).card ≤ 8 * L_len := by
    intro x
    let C := Finset.univ.filter (fun y : U => K.Reachable x y)
    have himg : C.image Φ ⊆ Finset.range (8 * L_len) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨y, _, rfl⟩
      rw [Finset.mem_range]
      have hlt := hfwd_lt (pairOf hbip hMsub hM y)
      simp only [Φ]
      split_ifs <;> omega
    have hinjC : Set.InjOn Φ C := by
      intro y₁ hy₁ y₂ hy₂ hΦeq
      have hr1 := (Finset.mem_filter.mp hy₁).2
      have hr2 := (Finset.mem_filter.mp hy₂).2
      exact hΦ_inj y₁ y₂ ((hterm_reach x y₁ hr1).symm.trans (hterm_reach x y₂ hr2)) hΦeq
    calc
      C.card = (C.image Φ).card := (Finset.card_image_of_injOn hinjC).symm
      _ ≤ (Finset.range (8 * L_len)).card := Finset.card_le_card himg
      _ = 8 * L_len := Finset.card_range _
  have hlip : ∀ {x y : U} (w : K.Walk x y),
      Φ x ≤ Φ y + w.length ∧ Φ y ≤ Φ x + w.length := by
    intro x y w
    induction w with
    | nil => simp
    | cons he _ ihw =>
      have := (hedge_info _ _ he).2
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hpath_len_eq : ∀ {u v : U} (q : K.Walk u v), q.IsPath →
      (q.length + Φ v = Φ u) ∨ (q.length + Φ u = Φ v) := by
    intro u v q hq
    induction q with
    | nil => left; simp
    | @cons a b c hadj r ih =>
      have hr : r.IsPath := hq.of_cons
      have ha_not : a ∉ r.support := ((SimpleGraph.Walk.cons_isPath_iff hadj r).mp hq).2
      have hab := hedge_info a b hadj
      rcases ih hr with hdec | hinc
      · rcases hab.2 with ha_gt | hb_gt
        · left; simp only [SimpleGraph.Walk.length_cons]; omega
        · cases r with
          | nil => right; simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega
          | @cons _ d _ hbd r' =>
            have hbd_info := hedge_info b d hbd
            have h1 := (hlip r').1
            simp only [SimpleGraph.Walk.length_cons] at hdec
            have hΦd : Φ d = Φ a := by omega
            have hda : d = a := hΦ_inj d a (hbd_info.1.symm.trans hab.1.symm) hΦd
            have hd_mem : d ∈ (SimpleGraph.Walk.cons hbd r').support := by
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ r'.start_mem_support
            exact (ha_not (hda ▸ hd_mem)).elim
      · rcases hab.2 with ha_gt | hb_gt
        · cases r with
          | nil => left; simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega
          | @cons _ d _ hbd r' =>
            have hbd_info := hedge_info b d hbd
            have h1 := (hlip r').2
            simp only [SimpleGraph.Walk.length_cons] at hinc
            have hΦd : Φ d = Φ a := by omega
            have hda : d = a := hΦ_inj d a (hbd_info.1.symm.trans hab.1.symm) hΦd
            have hd_mem : d ∈ (SimpleGraph.Walk.cons hbd r').support := by
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ r'.start_mem_support
            exact (ha_not (hda ▸ hd_mem)).elim
        · right; simp only [SimpleGraph.Walk.length_cons]; omega
  have hinterval : ∀ (x : V) (u v : U),
      u.1 ∈ Spec.ballFinset H x (20 * ℓ) →
      v.1 ∈ Spec.ballFinset H x (20 * ℓ) →
      K.Reachable u v →
      ∀ (p : K.Walk u v), p.IsPath →
        ∀ w ∈ p.support, w.1 ∈ Spec.ballFinset H x (20 * ℓ) := by
    intro x u v hu hv _ p hp w hw
    by_contra hw_not
    have hK_le_H : K ≤ Spec.induceFinset H U := by
      refine le_trans (keepGraph_le_sup hbip M F hMsub hFsub hM hF Cut) ?_
      exact sup_le hMsub hFsub
    let fKH : K →g H := ⟨Subtype.val, fun h => hK_le_H h⟩
    let pH : H.Walk u.1 v.1 := p.map fKH
    have hpH_path : pH.IsPath := hp.map Subtype.val_injective
    have hpH_len : pH.length = p.length := p.length_map fKH
    have huB := l62_mem_ballFinset_iff.mp hu
    have hvB := l62_mem_ballFinset_iff.mp hv
    obtain ⟨pu, _, hpu_len⟩ := huB.1.symm.exists_path_of_dist
    obtain ⟨pv, _, hpv_len⟩ := hvB.1.exists_path_of_dist
    let q_raw : H.Walk u.1 v.1 := pu.append pv
    let qH : H.Walk u.1 v.1 := q_raw.bypass
    have hqH_path : qH.IsPath := q_raw.bypass_isPath
    have hqH_len : qH.length ≤ 40 * ℓ := by
      have h1 : qH.length ≤ q_raw.length := SimpleGraph.Walk.length_bypass_le_length q_raw
      have h2 : q_raw.length = H.dist u.1 x + H.dist x v.1 := by
        simp [q_raw, hpu_len, hpv_len]
      have hu_comm : H.dist u.1 x = H.dist x u.1 := SimpleGraph.dist_comm
      omega
    have hqH_ball : ∀ z ∈ qH.support, z ∈ Spec.ballFinset H x (20 * ℓ) := by
      intro z hz
      have hz_raw : z ∈ q_raw.support := SimpleGraph.Walk.support_bypass_subset_support q_raw hz
      rw [SimpleGraph.Walk.support_append] at hz_raw
      rcases List.mem_append.mp hz_raw with h1 | h2
      · have hlen := SimpleGraph.Walk.length_dropUntil_le_length pu h1
        refine l62_mem_ballFinset_iff.mpr ⟨(pu.dropUntil z h1).reachable.symm, ?_⟩
        rw [SimpleGraph.dist_comm]
        have hdist_le := H.dist_le (pu.dropUntil z h1)
        have hu_comm : H.dist u.1 x = H.dist x u.1 := SimpleGraph.dist_comm
        omega
      · have hz_pv : z ∈ pv.support := List.mem_of_mem_tail h2
        have hlen := SimpleGraph.Walk.length_takeUntil_le_length pv hz_pv
        refine l62_mem_ballFinset_iff.mpr ⟨(pv.takeUntil z hz_pv).reachable, ?_⟩
        have hdist_le := H.dist_le (pv.takeUntil z hz_pv)
        omega
    have hw_in_pH : w.1 ∈ pH.support := by
      dsimp only [pH]
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have hpq_ne : pH ≠ qH := by
      intro heq
      rw [heq] at hw_in_pH
      exact hw_not (hqH_ball w.1 hw_in_pH)
    obtain ⟨z₀, _, _, cyc, hcyc, hcyc_len⟩ :=
      hpH_path.exists_isCycle_length_le_add_of_ne hqH_path hpq_ne
    have hg := hgirth z₀ cyc hcyc
    have hp_long : 2 * h_cut + 10 < p.length := by omega
    have hterm_uv : term u = term v := hterm_reach u v ⟨p⟩
    have hplen := hpath_len_eq p hp
    let pu_pair := pairOf hbip hMsub hM u
    let pv_pair := pairOf hbip hMsub hM v
    have hdist_uv : VertsClose H (40 * ℓ) u.1 v.1 := by
      refine ⟨huB.1.symm.trans hvB.1, ?_⟩
      have htri := dist_triangle_of_reachable huB.1.symm hvB.1
      have hcomm : H.dist u.1 x = H.dist x u.1 := SimpleGraph.dist_comm
      omega
    have hdiff_fwd :
        (fwd pv_pair + h_cut ≤ fwd pu_pair ∧ 0 < fwd pu_pair) ∨
        (fwd pu_pair + h_cut ≤ fwd pv_pair ∧ 0 < fwd pv_pair) := by
      simp only [Φ] at hplen
      change (p.length + (if v.1 ∈ L then 2 * fwd pv_pair + 1 else 2 * fwd pv_pair) =
          if u.1 ∈ L then 2 * fwd pu_pair + 1 else 2 * fwd pu_pair) ∨
        (p.length + (if u.1 ∈ L then 2 * fwd pu_pair + 1 else 2 * fwd pu_pair) =
          if v.1 ∈ L then 2 * fwd pv_pair + 1 else 2 * fwd pv_pair) at hplen
      split_ifs at hplen <;> omega
    rcases hdiff_fwd with ⟨hge1, hpos1⟩ | ⟨hge2, hpos2⟩
    · let j := fwd pu_pair - fwd pv_pair
      have hj_def : j = fwd pu_pair - fwd pv_pair := rfl
      have hj_le : j ≤ 4 * L_len := by have := hfwd_lt pu_pair; omega
      have hσj : σ^[j] pu_pair = pv_pair := by
        have ht : σ^[fwd pu_pair] pu_pair = σ^[fwd pv_pair] pv_pair := hterm_uv
        have hsplit : fwd pu_pair = fwd pv_pair + j := by omega
        rw [hsplit, Function.iterate_add_apply] at ht
        exact Function.Injective.iterate σ.injective (fwd pv_pair) ht
      have hbad_u : isBadPair hbip M F hMsub hFsub hM hF L_len h_cut (40 * ℓ) pu_pair := by
        refine ⟨j, hj_le, 0, by omega, ?_⟩
        simp only [Function.iterate_zero, id_eq]
        rw [hσj]
        exact ⟨u.1, mem_pairVerts_pairOf hbip hMsub hM u,
          v.1, mem_pairVerts_pairOf hbip hMsub hM v, hdist_uv⟩
      have hcut_u : pu_pair ∈ Cut := hbad_sub pu_pair hbad_u
      exact hfwd_min pu_pair 0 hpos1 (by simpa using hcut_u)
    · let j := fwd pv_pair - fwd pu_pair
      have hj_def : j = fwd pv_pair - fwd pu_pair := rfl
      have hj_le : j ≤ 4 * L_len := by have := hfwd_lt pv_pair; omega
      have hσj : σ^[j] pv_pair = pu_pair := by
        have ht : σ^[fwd pv_pair] pv_pair = σ^[fwd pu_pair] pu_pair := hterm_uv.symm
        have hsplit : fwd pv_pair = fwd pu_pair + j := by omega
        rw [hsplit, Function.iterate_add_apply] at ht
        exact Function.Injective.iterate σ.injective (fwd pu_pair) ht
      have hbad_v : isBadPair hbip M F hMsub hFsub hM hF L_len h_cut (40 * ℓ) pv_pair := by
        refine ⟨j, hj_le, 0, by omega, ?_⟩
        simp only [Function.iterate_zero, id_eq]
        rw [hσj]
        exact ⟨v.1, mem_pairVerts_pairOf hbip hMsub hM v,
          u.1, mem_pairVerts_pairOf hbip hMsub hM u, vertsClose_symm hdist_uv⟩
      have hcut_v : pv_pair ∈ Cut := hbad_sub pv_pair hbad_v
      exact hfwd_min pv_pair 0 hpos2 (by simpa using hcut_v)
  exact ⟨⟨hacyc, keepGraph_degree_le_two hbip M F hMsub hFsub hM hF Cut⟩, hcomp_le, hinterval⟩

end Conjectures.Erdos.P585
