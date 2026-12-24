import Mathlib

/-!
# Section 6 Path Cover Helpers for Erdos Problem 585

Self-contained high-girth walk, nonbacktracking transition, separated-record arithmetic,
and edge-cut component accounting primitives in `Conjectures.Erdos.P585` (Section 6,
Lemma 6.2 of Wang-Yu):
1. High-girth unique simple path (`unique_path_of_high_girth`,
   `unique_geodesic_of_high_girth`): in a graph with no cycle of length `≤ 2 * r`, any two
   simple paths of length `≤ r` with the same endpoints coincide.
2. Nonbacktracking walks and tree-ball transition bounds (`IsNonbacktracking`,
   `isPath_of_isNonbacktracking_of_high_girth`, `unique_nonbacktracking_of_high_girth`,
   `walkWeight`, `nonbacktracking_walk_set_card_le_one`, `nonbacktracking_transition_pow`,
   `nbTrajectories`, `nbTrajectories_card_le_one`, `nonbacktracking_transition_pow_traj`).
3. Separated-record exposure arithmetic (`two_mul_add_three_le`,
   `separated_record_exposure`) and edge-cut component accounting
   (`delete_edge_increases_components_le_one`, `cut_increases_components_le`,
   `cut_increases_components_le_of_card_le`).
-/

namespace Conjectures.Erdos.P585

/-! ## Section 1: High-Girth Unique Simple Path and Tree-Ball Geodesics -/

/-- High-girth uniqueness of short simple paths: if `G` has no simple cycle of length `≤ 2 * r`,
then any two simple paths `p, q : G.Walk u v` of length at most `r` are equal. -/
theorem unique_path_of_high_girth {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * r < c.length)
    {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath)
    (hplen : p.length ≤ r) (hqlen : q.length ≤ r) :
    p = q := by
  by_contra hne
  obtain ⟨w, _, _, c, hcyc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hgt := hgirth w c hcyc
  omega

/-- Tree-ball geodesic uniqueness corollary: if `G` has no simple cycle of length `≤ 2 * r`,
and `u, v` are reachable with `G.dist u v ≤ r`, then there is a unique simple path of length
at most `r` from `u` to `v` (and its length equals `G.dist u v`). -/
theorem unique_geodesic_of_high_girth {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * r < c.length)
    {u v : V} (hreach : G.Reachable u v) (hdist : G.dist u v ≤ r) :
    ∃! p : G.Walk u v, p.IsPath ∧ p.length ≤ r := by
  obtain ⟨p, hp, hplen⟩ := hreach.exists_path_of_dist
  refine ⟨p, ⟨hp, hplen ▸ hdist⟩, ?_⟩
  rintro q ⟨hq, hqlen⟩
  exact unique_path_of_high_girth hgirth hq hp hqlen (hplen ▸ hdist)

/-! ## Section 2: Nonbacktracking Walks and Tree-Ball Transition Bound -/

/-- A walk is nonbacktracking if it never immediately traverses the same edge backwards
(i.e. no consecutive triple `u - w - u`). -/
inductive IsNonbacktracking {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → Prop
  | nil {u : V} : IsNonbacktracking (SimpleGraph.Walk.nil (u := u))
  | single {u v : V} (h : G.Adj u v) :
      IsNonbacktracking (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  | cons_cons {u w z v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w z) (q : G.Walk z v) :
      u ≠ z → IsNonbacktracking (SimpleGraph.Walk.cons h₂ q) →
      IsNonbacktracking (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ q))

lemma IsNonbacktracking.tail {V : Type*} {G : SimpleGraph V} {u w v : V}
    {h : G.Adj u w} {q : G.Walk w v}
    (hnb : IsNonbacktracking (SimpleGraph.Walk.cons h q)) :
    IsNonbacktracking q := by
  cases hnb with
  | single _ => exact IsNonbacktracking.nil
  | cons_cons _ _ _ _ htail => exact htail

lemma IsNonbacktracking.copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} (hp : IsNonbacktracking p) (hu : u = u') (hv : v = v') :
    IsNonbacktracking (p.copy hu hv) := by
  subst hu
  subst hv
  exact hp

/-- In a graph with no simple cycle of length `≤ L`, every nonbacktracking walk of length
at most `L` is a simple path. -/
theorem isPath_of_isNonbacktracking_of_high_girth {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → L < c.length)
    {u v : V} {p : G.Walk u v}
    (hnb : IsNonbacktracking p) (hlen : p.length ≤ L) :
    p.IsPath := by
  classical
  induction p with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons a b c hadj q ih =>
    have hq_path : q.IsPath := ih hnb.tail (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hq_path, ?_⟩
    intro ha_mem
    let q₁ : G.Walk b a := q.takeUntil a ha_mem
    have hq₁_path : q₁.IsPath := hq_path.takeUntil ha_mem
    have hq₁_len_le : q₁.length ≤ q.length := SimpleGraph.Walk.length_takeUntil_le_length q ha_mem
    have hq₁_gt_one : 1 < q₁.length := by
      cases hq₁_eq : q₁ with
      | nil => exact (hadj.ne rfl).elim
      | @cons b' z a' h₁ r =>
        cases r with
        | nil =>
          have hspec : q₁.append (q.dropUntil a ha_mem) = q :=
            SimpleGraph.Walk.take_spec q ha_mem
          rw [hq₁_eq, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] at hspec
          rw [← hspec] at hnb
          cases hnb with
          | cons_cons _ _ _ hne _ => exact (hne rfl).elim
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons]
          omega
    let step : G.Walk a b := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have hstep_path : step.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simp [hadj.ne])
    have hdisj : step.support.tail.Disjoint q₁.support.tail := by
      intro x hx1 hx2
      have hxb : x = b := by
        simp only [step, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_singleton] at hx1
        exact hx1
      subst hxb
      have hnodup : q₁.support.Nodup := hq₁_path.support_nodup
      cases hq₁_eq : q₁ with
      | nil => exact (hadj.ne rfl).elim
      | cons h' r' =>
        rw [hq₁_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        rw [hq₁_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at hx2
        exact hnodup.1 hx2
    have hcyc : (step.append q₁).IsCycle :=
      hstep_path.isCycle_append hq₁_path hdisj (Or.inr hq₁_gt_one)
    have hcyc_len : (step.append q₁).length ≤ L := by
      rw [SimpleGraph.Walk.length_append]
      simp only [step, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen ⊢
      omega
    have hgt := hgirth a (step.append q₁) hcyc
    omega

/-- High-girth uniqueness of nonbacktracking walks: if `G` has no simple cycle of length
`≤ 2 * l`, then any two nonbacktracking walks `p, q : G.Walk u v` of length at most `l`
are equal. -/
theorem unique_nonbacktracking_of_high_girth {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * l < c.length)
    {u v : V} {p q : G.Walk u v}
    (hp : IsNonbacktracking p) (hq : IsNonbacktracking q)
    (hplen : p.length ≤ l) (hqlen : q.length ≤ l) :
    p = q := by
  have hp_path : p.IsPath :=
    isPath_of_isNonbacktracking_of_high_girth hgirth hp (by omega)
  have hq_path : q.IsPath :=
    isPath_of_isNonbacktracking_of_high_girth hgirth hq (by omega)
  exact unique_path_of_high_girth hgirth hp_path hq_path hplen hqlen

/-- Any finite set of nonbacktracking walks of length at most `l` between fixed endpoints
in a graph of girth `> 2 * l` has cardinality at most `1`. -/
theorem nonbacktracking_walk_set_card_le_one {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * l < c.length)
    {u v : V} (W : Finset (G.Walk u v))
    (hW : ∀ p ∈ W, IsNonbacktracking p ∧ p.length ≤ l) :
    W.card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
  exact unique_nonbacktracking_of_high_girth hgirth (hW p hp).1 (hW q hq).1
    (hW p hp).2 (hW q hq).2

/-- Transition probability weight of a walk under a step weight function `step : V → V → ℝ`. -/
def walkWeight {V : Type*} {G : SimpleGraph V} (step : V → V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, SimpleGraph.Walk.nil => 1
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ q => step u w * walkWeight step q

lemma walkWeight_nonneg {V : Type*} {G : SimpleGraph V} {step : V → V → ℝ}
    (hnn : ∀ x y, G.Adj x y → 0 ≤ step x y) {u v : V} (p : G.Walk u v) :
    0 ≤ walkWeight step p := by
  induction p with
  | nil => simp [walkWeight]
  | cons hadj q ih => exact mul_nonneg (hnn _ _ hadj) ih

lemma walkWeight_le_pow {V : Type*} {G : SimpleGraph V} {step : V → V → ℝ} {α : ℝ}
    (hnn : ∀ x y, G.Adj x y → 0 ≤ step x y)
    (hstep : ∀ x y, G.Adj x y → step x y ≤ α)
    {u v : V} (p : G.Walk u v) :
    walkWeight step p ≤ α ^ p.length := by
  induction p with
  | nil => simp [walkWeight]
  | cons hadj q ih =>
    simp only [walkWeight, SimpleGraph.Walk.length_cons, pow_succ']
    have hα : 0 ≤ α := le_trans (hnn _ _ hadj) (hstep _ _ hadj)
    exact mul_le_mul (hstep _ _ hadj) ih (walkWeight_nonneg hnn q) hα

/-- Nonbacktracking tree-ball transition bound (walk-set form):
if `G` has no cycle of length `≤ 2 * l`, and each step transition weight satisfies
`0 ≤ step x y ≤ C / d` along edges of `G` (with `0 ≤ C / d`), then for any finite set `W`
of nonbacktracking walks of length `l` from `u` to `v`,
`∑ p ∈ W, walkWeight step p ≤ (C / d) ^ l`. -/
theorem nonbacktracking_transition_pow {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * l < c.length)
    {step : V → V → ℝ} {C d : ℝ}
    (hCd : 0 ≤ C / d)
    (hnn : ∀ x y, G.Adj x y → 0 ≤ step x y)
    (hstep : ∀ x y, G.Adj x y → step x y ≤ C / d)
    {u v : V} (W : Finset (G.Walk u v))
    (hW : ∀ p ∈ W, IsNonbacktracking p ∧ p.length = l) :
    ∑ p ∈ W, walkWeight step p ≤ (C / d) ^ l := by
  have hcard : W.card ≤ 1 :=
    nonbacktracking_walk_set_card_le_one hgirth W (fun p hp => ⟨(hW p hp).1, le_of_eq (hW p hp).2⟩)
  calc
    ∑ p ∈ W, walkWeight step p ≤ ∑ _p ∈ W, (C / d) ^ l :=
      Finset.sum_le_sum (fun p hp => by
        rw [← (hW p hp).2]
        exact walkWeight_le_pow hnn hstep p)
    _ = (W.card : ℝ) * (C / d) ^ l := by simp
    _ ≤ 1 * (C / d) ^ l := by
      have hcard_r : (W.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right hcard_r (pow_nonneg hCd l)
    _ = (C / d) ^ l := one_mul _

/-- Construct a graph walk from a valid vertex trajectory `γ : Fin (k + 1) → V`. -/
def walkOfTrajectory {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (γ : Fin (k + 1) → V),
      (∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ)) →
      G.Walk (γ 0) (γ (Fin.last k))
  | 0, _, _ => SimpleGraph.Walk.nil
  | _ + 1, γ, hadj =>
      SimpleGraph.Walk.cons (by simpa using hadj 0)
        (walkOfTrajectory (fun j => γ j.succ) (fun i => hadj i.succ))

lemma walkOfTrajectory_length {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (γ : Fin (k + 1) → V)
      (hadj : ∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ)),
      (walkOfTrajectory γ hadj).length = k
  | 0, _, _ => rfl
  | k + 1, γ, hadj => by
      dsimp only [walkOfTrajectory]
      rw [SimpleGraph.Walk.length_cons,
        walkOfTrajectory_length (fun j => γ j.succ) (fun i => hadj i.succ)]

lemma walkOfTrajectory_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (γ : Fin (k + 1) → V)
      (hadj : ∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ))
      (i : Fin (k + 1)),
      (walkOfTrajectory γ hadj).getVert i.1 = γ i
  | 0, γ, _, i => by
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
  | k + 1, γ, hadj, i => by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        dsimp only [walkOfTrajectory]
        rw [Fin.val_succ, SimpleGraph.Walk.getVert_cons_succ]
        exact walkOfTrajectory_getVert (fun m => γ m.succ) (fun m => hadj m.succ) j

lemma walkOfTrajectory_isNonbacktracking {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (γ : Fin (k + 1) → V)
      (hadj : ∀ i : Fin k, G.Adj (γ i.castSucc) (γ i.succ)),
      (∀ (i : ℕ) (hi : i + 2 ≤ k), γ ⟨i, by omega⟩ ≠ γ ⟨i + 2, by omega⟩) →
      IsNonbacktracking (walkOfTrajectory γ hadj)
  | 0, _, _, _ => IsNonbacktracking.nil
  | 1, _, hadj, _ => IsNonbacktracking.single (by simpa using hadj 0)
  | k + 2, γ, hadj, hnb => by
      dsimp only [walkOfTrajectory]
      refine IsNonbacktracking.cons_cons _ _ _ (hnb 0 (by omega)) ?_
      exact walkOfTrajectory_isNonbacktracking (fun j => γ j.succ) (fun i => hadj i.succ)
        (fun i hi => hnb (i + 1) (by omega))

/-- All length-`l` nonbacktracking trajectories in `G` from `u` to `v`. -/
def nbTrajectories {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) (u v : V) :
    Finset (Fin (l + 1) → V) :=
  Finset.univ.filter (fun γ =>
    γ 0 = u ∧
    γ (Fin.last l) = v ∧
    (∀ i : Fin l, G.Adj (γ i.castSucc) (γ i.succ)) ∧
    (∀ i : Fin (l - 1), γ ⟨i.1, by omega⟩ ≠ γ ⟨i.1 + 2, by omega⟩))

/-- In a finite graph with no simple cycle of length `≤ 2 * l`, there is at most `1`
nonbacktracking trajectory of length `l` between any fixed pair `(u, v)`. -/
theorem nbTrajectories_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * l < c.length)
    (u v : V) :
    (nbTrajectories G l u v).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun γ₁ h₁ γ₂ h₂ => ?_)
  simp only [nbTrajectories, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  rcases h₁ with ⟨hu1, hv1, hadj1, hnb1⟩
  rcases h₂ with ⟨hu2, hv2, hadj2, hnb2⟩
  let w₁ : G.Walk u v := (walkOfTrajectory γ₁ hadj1).copy hu1 hv1
  let w₂ : G.Walk u v := (walkOfTrajectory γ₂ hadj2).copy hu2 hv2
  have hw₁_nb : IsNonbacktracking w₁ :=
    (walkOfTrajectory_isNonbacktracking γ₁ hadj1 (fun i hi => hnb1 ⟨i, by omega⟩)).copy hu1 hv1
  have hw₂_nb : IsNonbacktracking w₂ :=
    (walkOfTrajectory_isNonbacktracking γ₂ hadj2 (fun i hi => hnb2 ⟨i, by omega⟩)).copy hu2 hv2
  have hw₁_len : w₁.length ≤ l := by
    simp only [w₁, SimpleGraph.Walk.length_copy, walkOfTrajectory_length]
    exact le_rfl
  have hw₂_len : w₂.length ≤ l := by
    simp only [w₂, SimpleGraph.Walk.length_copy, walkOfTrajectory_length]
    exact le_rfl
  have heq : w₁ = w₂ := unique_nonbacktracking_of_high_girth hgirth hw₁_nb hw₂_nb hw₁_len hw₂_len
  funext i
  have hgv1 : w₁.getVert i.1 = γ₁ i := by
    simp only [w₁, SimpleGraph.Walk.getVert_copy]
    exact walkOfTrajectory_getVert γ₁ hadj1 i
  have hgv2 : w₂.getVert i.1 = γ₂ i := by
    simp only [w₂, SimpleGraph.Walk.getVert_copy]
    exact walkOfTrajectory_getVert γ₂ hadj2 i
  rw [← hgv1, ← hgv2, heq]

/-- Nonbacktracking tree-ball transition bound summed over ALL length-`l` nonbacktracking
trajectories from `u` to `v`:
`∑ γ ∈ nbTrajectories G l u v, ∏ i : Fin l, step (γ i.castSucc) (γ i.succ) ≤ (C / d) ^ l`. -/
theorem nonbacktracking_transition_pow_traj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℕ}
    (hgirth : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * l < c.length)
    {step : V → V → ℝ} {C d : ℝ}
    (hCd : 0 ≤ C / d)
    (hnn : ∀ x y, G.Adj x y → 0 ≤ step x y)
    (hstep : ∀ x y, G.Adj x y → step x y ≤ C / d)
    (u v : V) :
    ∑ γ ∈ nbTrajectories G l u v, ∏ i : Fin l, step (γ i.castSucc) (γ i.succ) ≤
      (C / d) ^ l := by
  have hcard : (nbTrajectories G l u v).card ≤ 1 := nbTrajectories_card_le_one G hgirth u v
  calc
    ∑ γ ∈ nbTrajectories G l u v, ∏ i : Fin l, step (γ i.castSucc) (γ i.succ)
        ≤ ∑ _γ ∈ nbTrajectories G l u v, (C / d) ^ l := by
          refine Finset.sum_le_sum (fun γ hγ => ?_)
          simp only [nbTrajectories, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
          calc
            ∏ i : Fin l, step (γ i.castSucc) (γ i.succ)
                ≤ ∏ _i : Fin l, (C / d) :=
              Finset.prod_le_prod₀
                (fun i _ => hnn _ _ (hγ.2.2.1 i))
                (fun i _ => hstep _ _ (hγ.2.2.1 i))
            _ = (C / d) ^ l := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ((nbTrajectories G l u v).card : ℝ) * (C / d) ^ l := by simp
    _ ≤ 1 * (C / d) ^ l := by
      have hcard_r : ((nbTrajectories G l u v).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right hcard_r (pow_nonneg hCd l)
    _ = (C / d) ^ l := one_mul _

/-! ## Section 3: Separated-Record Exposure Arithmetic and Edge-Cut Component Accounting -/

/-- Exact Section 6 arithmetic bound `2 * l + 3 ≤ 10 * (2 * l + 1)`. -/
lemma two_mul_add_three_le (l : ℕ) : 2 * l + 3 ≤ 10 * (2 * l + 1) := by
  omega

/-- Separated-record exposure exponential decay bound (Section 6, p. 12-13):
for `h = 1000 * t₂`, `1 ≤ d`, and `C^2 ≤ d`,
`(C / d) ^ (1000 * t₂) ≤ d ^ (-(500 * t₂ : ℤ))` and
`d ^ (-(500 * t₂ : ℤ)) ≤ d ^ (-(50 * t₂ : ℤ))`. -/
theorem separated_record_exposure (t₂ : ℕ) {d C : ℝ}
    (hd : 1 ≤ d) (hC2 : C ^ 2 ≤ d) :
    (C / d) ^ (1000 * t₂) ≤ d ^ (-(500 * (t₂ : ℤ))) ∧
    d ^ (-(500 * (t₂ : ℤ))) ≤ d ^ (-(50 * (t₂ : ℤ))) := by
  have hd_pos : 0 < d := by linarith
  have hsq : (C / d) ^ 2 ≤ d⁻¹ := by
    rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
    nlinarith
  have h1 : (C / d) ^ (1000 * t₂) ≤ d ^ (-(500 * (t₂ : ℤ))) := by
    have hpow_eq : (C / d) ^ (1000 * t₂) = ((C / d) ^ 2) ^ (500 * t₂) := by
      rw [← pow_mul]
      congr 1
      ring
    have hzpow : (d⁻¹) ^ (500 * t₂) = d ^ (-(500 * (t₂ : ℤ))) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
    rw [hpow_eq, ← hzpow]
    exact pow_le_pow_left₀ (sq_nonneg _) hsq (500 * t₂)
  have h2 : d ^ (-(500 * (t₂ : ℤ))) ≤ d ^ (-(50 * (t₂ : ℤ))) :=
    zpow_le_zpow_right₀ hd (by omega)
  exact ⟨h1, h2⟩

/-- Walk reachability trichotomy after deleting a single edge `s(u, v)`:
any walk `x ~> y` in `H` either stays in `H.deleteEdges {s(u, v)}` or reaches `u` or `v`
in `H.deleteEdges {s(u, v)}`. -/
lemma reachable_deleteEdge_trichotomy {V : Type*} (H : SimpleGraph V) (u v : V)
    {x y : V} (p : H.Walk x y) :
    (H.deleteEdges {s(u, v)}).Reachable x y ∨
    (H.deleteEdges {s(u, v)}).Reachable x u ∨
    (H.deleteEdges {s(u, v)}).Reachable x v := by
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hadj q ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
      · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl _))
    · have hadj' : (H.deleteEdges {s(u, v)}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hmem => he (Set.mem_singleton_iff.mp hmem)⟩
      have hab : (H.deleteEdges {s(u, v)}).Reachable a b := hadj'.reachable
      rcases ih with hbc | hbu | hbv
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr (Or.inl (hab.trans hbu))
      · exact Or.inr (Or.inr (hab.trans hbv))

/-- Deleting a single edge from a finite graph increases the number of connected components
by at most `1`. -/
theorem delete_edge_increases_components_le_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) (e : Sym2 V) :
    Nat.card (H.deleteEdges {e}).ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1 := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    let H' : SimpleGraph V := H.deleteEdges {s(u, v)}
    let f : H'.ConnectedComponent → H.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (H.deleteEdges_le {s(u, v)}))
    let cu : H'.ConnectedComponent := H'.connectedComponentMk u
    let cv : H'.ConnectedComponent := H'.connectedComponentMk v
    have hinj : Function.Injective (fun C : {C : H'.ConnectedComponent // C ≠ cu} => f C.1) := by
      rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hfeq
      apply Subtype.ext
      rcases C₁.exists_rep with ⟨x, rfl⟩
      rcases C₂.exists_rep with ⟨y, rfl⟩
      have hreach : H.Reachable x y := by
        have hmk : H.connectedComponentMk x = H.connectedComponentMk y := hfeq
        exact SimpleGraph.ConnectedComponent.exact hmk
      obtain ⟨p⟩ := hreach
      rcases reachable_deleteEdge_trichotomy H u v p with hxy | hxu | hxv
      · exact SimpleGraph.ConnectedComponent.sound hxy
      · exact (hC₁ (SimpleGraph.ConnectedComponent.sound hxu)).elim
      · rcases reachable_deleteEdge_trichotomy H u v p.reverse with hyx | hyu | hyv
        · exact SimpleGraph.ConnectedComponent.sound hyx.symm
        · exact (hC₂ (SimpleGraph.ConnectedComponent.sound hyu)).elim
        · exact SimpleGraph.ConnectedComponent.sound (hxv.trans hyv.symm)
    have hcard_sub : Fintype.card {C : H'.ConnectedComponent // C ≠ cu} ≤
        Fintype.card H.ConnectedComponent :=
      Fintype.card_le_of_injective _ hinj
    have hcard_eq : Fintype.card {C : H'.ConnectedComponent // C ≠ cu} + 1 =
        Fintype.card H'.ConnectedComponent := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card H'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cu⟩
      omega
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card H'.ConnectedComponent ≤ Fintype.card H.ConnectedComponent + 1
    omega

/-- Deleting a finite set `F` of edges from a finite graph `H` increases `Nat.card H.ConnectedComponent`
by at most `F.card`. -/
theorem cut_increases_components_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (F : Finset (Sym2 V)) :
    Nat.card (H.deleteEdges (F : Set (Sym2 V))).ConnectedComponent ≤
      Nat.card H.ConnectedComponent + F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp
  | insert e F' he ih =>
    have hdel : H.deleteEdges ((insert e F' : Finset (Sym2 V)) : Set (Sym2 V)) =
        (H.deleteEdges (F' : Set (Sym2 V))).deleteEdges {e} := by
      ext x y
      simp only [SimpleGraph.deleteEdges_adj, Finset.coe_insert, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      tauto
    rw [hdel, Finset.card_insert_of_notMem he]
    have hstep := delete_edge_increases_components_le_one (H.deleteEdges (F' : Set (Sym2 V))) e
    omega

/-- Deleting at most `k` edges from a finite graph `H` increases `Nat.card H.ConnectedComponent`
by at most `k`. -/
theorem cut_increases_components_le_of_card_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (F : Finset (Sym2 V)) {k : ℕ} (hFk : F.card ≤ k) :
    Nat.card (H.deleteEdges (F : Set (Sym2 V))).ConnectedComponent ≤
      Nat.card H.ConnectedComponent + k :=
  le_trans (cut_increases_components_le H F) (Nat.add_le_add_left hFk _)

end Conjectures.Erdos.P585
