import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.LoopErasedWalk

/-!
# Section 8 Lemma 8.2 (Alternating Connections Attaching W to U)

Formalization of Lemma 8.2 from Section 8 of `2612.05410v1.pdf`:
proving `lemma82_of_lemma81 : Spec.Prop_Lemma81 → Spec.Prop_Lemma82`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical

/-! ## Section 1: Tree-Ball Acyclicity, Ball Counts, and Parameter Arithmetic -/

section TreeBallAndParams

lemma mem_ballFinset_iff {V : Type} [Fintype V] (H : SimpleGraph V) (x y : V) (r : ℕ) :
    y ∈ Spec.ballFinset H x r ↔ H.Reachable x y ∧ H.dist x y ≤ r := by
  classical
  simp [Spec.ballFinset]

lemma mem_ballFinset_self {V : Type} [Fintype V] (H : SimpleGraph V) (x : V) (r : ℕ) :
    x ∈ Spec.ballFinset H x r := by
  rw [mem_ballFinset_iff]
  exact ⟨SimpleGraph.Reachable.refl x, by simp⟩

lemma mem_ballFinset_symm {V : Type} [Fintype V] (H : SimpleGraph V) {x y : V} {r : ℕ} :
    y ∈ Spec.ballFinset H x r ↔ x ∈ Spec.ballFinset H y r := by
  rw [mem_ballFinset_iff, mem_ballFinset_iff, SimpleGraph.dist_comm]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

lemma mem_ballFinset_of_walk {V : Type} [Fintype V] {H : SimpleGraph V} {x y : V} {r : ℕ}
    (w : H.Walk x y) (hlen : w.length ≤ r) :
    y ∈ Spec.ballFinset H x r := by
  rw [mem_ballFinset_iff]
  exact ⟨w.reachable, le_trans (SimpleGraph.dist_le w) hlen⟩

lemma mem_ballFinset_mono {V : Type} [Fintype V] {H : SimpleGraph V} {x y : V} {r₁ r₂ : ℕ}
    (h : y ∈ Spec.ballFinset H x r₁) (hle : r₁ ≤ r₂) :
    y ∈ Spec.ballFinset H x r₂ := by
  rw [mem_ballFinset_iff] at h ⊢
  exact ⟨h.1, le_trans h.2 hle⟩

lemma l82_ballFinset_card_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v : V, H.degree v ≤ 2 * d) (x : V) (r : ℕ) :
    (Spec.ballFinset H x r).card ≤ (3 * d) ^ r := by
  induction r with
  | zero =>
    have hsub : Spec.ballFinset H x 0 ⊆ {x} := by
      intro y hy
      rw [mem_ballFinset_iff] at hy
      have h0 : H.dist x y = 0 := Nat.eq_zero_of_le_zero hy.2
      rw [Finset.mem_singleton]
      exact (SimpleGraph.Reachable.dist_eq_zero_iff hy.1).mp h0 |>.symm
    calc
      (Spec.ballFinset H x 0).card ≤ ({x} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton x
      _ = (3 * d) ^ 0 := by simp
  | succ r ih =>
    have hsub : Spec.ballFinset H x (r + 1) ⊆
        (Spec.ballFinset H x r).biUnion (fun u => insert u (H.neighborFinset u)) := by
      intro y hy
      rw [mem_ballFinset_iff] at hy
      rcases hy with ⟨hreach, hdist⟩
      obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
      have hlen_rev : p.reverse.length = H.dist x y := by rw [SimpleGraph.Walk.length_reverse, hp_len]
      cases hp_rev : p.reverse with
      | nil =>
        exact Finset.mem_biUnion.mpr ⟨x, mem_ballFinset_self H x r, Finset.mem_insert_self x _⟩
      | @cons _ u _ hadj q =>
        have hq_len : q.length ≤ r := by
          rw [hp_rev, SimpleGraph.Walk.length_cons] at hlen_rev
          omega
        have hu_mem : u ∈ Spec.ballFinset H x r := mem_ballFinset_of_walk q.reverse (by simpa using hq_len)
        refine Finset.mem_biUnion.mpr ⟨u, hu_mem, Finset.mem_insert_of_mem ?_⟩
        exact (SimpleGraph.mem_neighborFinset H u _).mpr hadj.symm
    calc
      (Spec.ballFinset H x (r + 1)).card
          ≤ ((Spec.ballFinset H x r).biUnion (fun u => insert u (H.neighborFinset u))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Spec.ballFinset H x r, (insert u (H.neighborFinset u)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Spec.ballFinset H x r, (3 * d) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have h1 : (insert u (H.neighborFinset u)).card ≤ (H.neighborFinset u).card + 1 :=
              Finset.card_insert_le _ _
            have h2 : (H.neighborFinset u).card = H.degree u := H.card_neighborFinset_eq_degree u
            have h3 := hdeg u
            omega
      _ = (Spec.ballFinset H x r).card * (3 * d) := by simp
      _ ≤ (3 * d) ^ r * (3 * d) := Nat.mul_le_mul_right (3 * d) ih
      _ = (3 * d) ^ (r + 1) := by rw [pow_succ]

/-- In a graph of girth `> 2r + 1`, for any edge `a - b` in the `r`-ball around `x` with
`dist(x, b) ≤ dist(x, a)`, `b` must be the penultimate vertex on the unique geodesic from `x` to `a`. -/
private lemma ball_parent_unique {V : Type} [Fintype V] {H : SimpleGraph V} {x : V} {r : ℕ}
    (hgirth : Spec.girthGt H (2 * r + 1))
    {a b : V} (ha : a ∈ Spec.ballFinset H x r) (hb : b ∈ Spec.ballFinset H x r)
    (hab : H.Adj a b) (hle : H.dist x b ≤ H.dist x a)
    {γa : H.Walk x a} (hγa_path : γa.IsPath) (hγa_len : γa.length = H.dist x a) :
    b = γa.getVert (γa.length - 1) := by
  rw [mem_ballFinset_iff] at ha hb
  obtain ⟨γb, hγb_path, hγb_len⟩ := hb.1.exists_path_of_dist
  have ha_not_mem : a ∉ γb.support := by
    intro hmem
    have hsplit := congrArg SimpleGraph.Walk.length (γb.take_spec hmem)
    rw [SimpleGraph.Walk.length_append] at hsplit
    have hda : H.dist x a ≤ (γb.takeUntil a hmem).length := SimpleGraph.dist_le _
    have hdrop0 : (γb.dropUntil a hmem).length = 0 := by omega
    cases hdu : γb.dropUntil a hmem with
    | nil => exact hab.ne rfl
    | cons _ _ => rw [hdu, SimpleGraph.Walk.length_cons] at hdrop0; omega
  let p : H.Walk x a := γb.concat hab.symm
  have hp_path : p.IsPath := by
    have hrev : p.reverse = SimpleGraph.Walk.cons hab γb.reverse := by
      simp [p, SimpleGraph.Walk.reverse_concat]
    rw [← SimpleGraph.Walk.isPath_reverse_iff, hrev, SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨hγb_path.reverse, by simpa using ha_not_mem⟩
  have hp_len : p.length ≤ r + 1 := by
    simp only [p, SimpleGraph.Walk.length_concat]
    omega
  have hp_eq : p = γa := by
    by_contra hne
    obtain ⟨w, _, _, c, hcyc, hclen⟩ := hp_path.exists_isCycle_length_le_add_of_ne hγa_path hne
    have hgt := hgirth w c hcyc
    omega
  have hgv : p.getVert (p.length - 1) = b := by
    have hplen : p.length = γb.length + 1 := SimpleGraph.Walk.length_concat γb hab.symm
    rw [hplen, Nat.add_sub_cancel]
    have h1 : p.getVert γb.length = γb.getVert γb.length := by
      simp only [p, SimpleGraph.Walk.concat_eq_append,
        SimpleGraph.Walk.getVert_append]
      simp
    rw [h1, SimpleGraph.Walk.getVert_length]
  rw [← hp_eq, hgv]

/-- Every ball of radius `r` in a graph of girth `> 2r + 1` induces an acyclic subgraph. -/
theorem induce_ballFinset_isAcyclic {V : Type} [Fintype V] {H : SimpleGraph V} {x : V} {r : ℕ}
    (hgirth : Spec.girthGt H (2 * r + 1)) :
    (Spec.induceFinset H (Spec.ballFinset H x r)).IsAcyclic := by
  intro u c hc
  have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨v, hv_mem, hv_max⟩ :=
    Finset.exists_max_image c.support.toFinset (fun z => H.dist x z.1) hne
  have hv_supp : v ∈ c.support := List.mem_toFinset.mp hv_mem
  let c' := c.rotate v hv_supp
  have hc' : c'.IsCycle := hc.rotate hv_supp
  have hc'_len : 3 ≤ c'.length := hc'.three_le_length
  let w₁ := c'.getVert 1
  let w₂ := c'.getVert (c'.length - 1)
  have hadj₁ : H.Adj v.1 w₁.1 := by
    have h0 := c'.adj_getVert_succ (i := 0) (by omega)
    simpa [w₁, SimpleGraph.Walk.getVert_zero] using h0
  have hadj₂ : H.Adj v.1 w₂.1 := by
    have hlast := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    have heq : c'.length - 1 + 1 = c'.length := by omega
    rw [heq, SimpleGraph.Walk.getVert_length] at hlast
    exact hlast.symm
  have hw₁_supp : w₁ ∈ c.support :=
    (c.mem_support_rotate_iff v hv_supp).mp (c'.getVert_mem_support 1)
  have hw₂_supp : w₂ ∈ c.support :=
    (c.mem_support_rotate_iff v hv_supp).mp (c'.getVert_mem_support (c'.length - 1))
  have hw₁_le : H.dist x w₁.1 ≤ H.dist x v.1 := hv_max w₁ (List.mem_toFinset.mpr hw₁_supp)
  have hw₂_le : H.dist x w₂.1 ≤ H.dist x v.1 := hv_max w₂ (List.mem_toFinset.mpr hw₂_supp)
  have hv_reach : H.Reachable x v.1 := ((mem_ballFinset_iff H x v.1 r).mp v.2).1
  obtain ⟨γv, hγv_path, hγv_len⟩ := hv_reach.exists_path_of_dist
  have hw₁_eq : w₁.1 = γv.getVert (γv.length - 1) :=
    ball_parent_unique hgirth v.2 w₁.2 hadj₁ hw₁_le hγv_path hγv_len
  have hw₂_eq : w₂.1 = γv.getVert (γv.length - 1) :=
    ball_parent_unique hgirth v.2 w₂.2 hadj₂ hw₂_le hγv_path hγv_len
  have hw_eq : w₁ = w₂ := Subtype.ext (hw₁_eq.trans hw₂_eq.symm)
  have hnd : c'.support.tail.Nodup := hc'.support_nodup
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | @cons _ z _ hstep q =>
    have hq_len : 2 ≤ q.length := by
      rw [hc'_eq, SimpleGraph.Walk.length_cons] at hc'_len; omega
    have hw₁_z : w₁ = z := by
      simp [w₁, hc'_eq]
    have hw₂_q : w₂ = q.getVert (q.length - 1) := by
      have hq_succ : q.length = (q.length - 1) + 1 := by omega
      calc
        w₂ = (SimpleGraph.Walk.cons hstep q).getVert ((SimpleGraph.Walk.cons hstep q).length - 1) := by
            simp only [w₂, hc'_eq]
        _ = (SimpleGraph.Walk.cons hstep q).getVert q.length := by simp
        _ = (SimpleGraph.Walk.cons hstep q).getVert ((q.length - 1) + 1) := by rw [← hq_succ]
        _ = q.getVert (q.length - 1) := rfl
    have hnd_q : q.support.Nodup := by
      rw [hc'_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
      exact hnd
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' hnd_q
    have h0_eq : q.getVert 0 = q.getVert (q.length - 1) :=
      calc
        q.getVert 0 = z := SimpleGraph.Walk.getVert_zero q
        _ = w₁ := hw₁_z.symm
        _ = w₂ := hw_eq
        _ = q.getVert (q.length - 1) := hw₂_q
    have hinj := hq_path.getVert_injOn
    have hidx : (0 : ℕ) = q.length - 1 :=
      hinj (Set.mem_ofPred.mpr (Nat.zero_le q.length))
        (Set.mem_ofPred.mpr (Nat.sub_le q.length 1)) h0_eq
    omega

/-- In an acyclic graph, any two simple paths with the same endpoints are equal. -/
lemma isAcyclic_unique_path {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {u v : V} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath) :
    p = q := by
  by_contra hne
  obtain ⟨w, _, _, c, hcyc, _⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  exact hacyc c hcyc

/-! ### Parameter Arithmetic for Lemma 8.2 -/

lemma sec6_u_pos {d : ℕ} {T : ℝ} (hd : 16 ≤ d) (hT : 2 ≤ T) :
    1 ≤ Spec.sec6_u d T := by
  unfold Spec.sec6_u
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'

lemma sec6_K_ge_pow_T {d : ℕ} {T : ℝ} (hd : 16 ≤ d) (hT : 2 ≤ T) :
    T ^ (10000 : ℕ) ≤ (Spec.sec6_K d T : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt
  have hu : (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) ≤ (Spec.sec6_u d T : ℝ) :=
    Nat.le_ceil _
  have hmul : (10000 : ℝ) * Real.log T ≤ (Spec.sec6_u d T : ℝ) * Real.log (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hu (le_of_lt hlogd)
    rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlogd)] at h1
  have hexp : Real.exp ((10000 : ℝ) * Real.log T) ≤
      Real.exp ((Spec.sec6_u d T : ℝ) * Real.log (d : ℝ)) := Real.exp_le_exp.mpr hmul
  have hlhs : Real.exp ((10000 : ℝ) * Real.log T) = T ^ (10000 : ℕ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hT_pos]
    exact Real.rpow_natCast T 10000
  have hrhs : Real.exp ((Spec.sec6_u d T : ℝ) * Real.log (d : ℝ)) = (Spec.sec6_K d T : ℝ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hd_pos, Real.rpow_natCast]
    simp [Spec.sec6_K]
  rwa [hlhs, hrhs] at hexp

lemma sec6_ell_le_log {d : ℕ} {T : ℝ} (hd : 16 ≤ d) (hT : 3 ≤ T) :
    (Spec.sec6_ell d T : ℝ) ≤ 500100 * Real.log T := by
  have hd16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlog16 : (2 : ℝ) ≤ Real.log (d : ℝ) := by
    have h1 : Real.log 16 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd16
    have h2 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith
  have hlogT : (1 : ℝ) ≤ Real.log T := le_of_lt (lt_of_lt_of_le one_lt_log_three
    (Real.log_le_log (by norm_num) hT))
  have hu_lt : (Spec.sec6_u d T : ℝ) < (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hdiv : Real.log T / Real.log (d : ℝ) ≤ Real.log T / 2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog16
  unfold Spec.sec6_ell
  push_cast
  nlinarith

lemma deg_err_le_half {d : ℕ} (hd : 2 ^ 40 ≤ d) :
    (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 2 := by
  have h1 : ((2 : ℝ) ^ (40 : ℕ)) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ (-(1 / 40 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  have h3 : ((2 : ℝ) ^ (40 : ℕ)) ^ (-(1 / 40 : ℝ)) = 1 / 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) 40, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_trans h2 (le_of_eq h3)

lemma rel_deg_arith {d : ℕ} {T : ℝ} (hd : 3 ^ 10 ≤ d) :
    (3 * d) ^ (12 * Spec.sec6_ell d T) * (Spec.sec6_K d T) ^ 18 ≤
      (Spec.sec6_K d T) ^ 2000 := by
  set u := Spec.sec6_u d T
  set K := Spec.sec6_K d T
  have hd_pos : 1 ≤ d := le_trans (by norm_num) hd
  have hK_pos : 1 ≤ K := Nat.one_le_pow u d hd_pos
  have h10 : (3 * d) ^ 10 ≤ d ^ 11 := by
    calc
      (3 * d) ^ 10 = 3 ^ 10 * d ^ 10 := mul_pow 3 d 10
      _ ≤ d * d ^ 10 := Nat.mul_le_mul_right (d ^ 10) hd
      _ = d ^ 11 := by ring
  have h12 : (3 * d) ^ (12 * Spec.sec6_ell d T) ≤ K ^ 1320 := by
    have heq1 : 12 * Spec.sec6_ell d T = 10 * (120 * u) := by
      simp [Spec.sec6_ell, u]; ring
    have heq2 : (d ^ 11) ^ (120 * u) = K ^ 1320 := by
      simp only [K, Spec.sec6_K, u, ← pow_mul]
      congr 1
      ring
    rw [heq1, pow_mul, ← heq2]
    exact Nat.pow_le_pow_left h10 (120 * u)
  calc
    (3 * d) ^ (12 * Spec.sec6_ell d T) * K ^ 18
        ≤ K ^ 1320 * K ^ 18 := Nat.mul_le_mul_right (K ^ 18) h12
    _ = K ^ (1320 + 18) := by rw [← pow_add]
    _ ≤ K ^ 2000 := pow_le_pow_right₀ (a := K) (m := 1320 + 18) (n := 2000) hK_pos (by omega)

lemma q_step_pow_le_K90 {c_J : ℝ} {d : ℕ} {T : ℝ}
    (hc : 0 < c_J) (hd_pos : 1 ≤ d)
    (hd_c : (3 / (2 * c_J)) ^ (10 : ℕ) ≤ (d : ℝ)) :
    ((3 / (2 * c_J)) / (d : ℝ)) ^ (Spec.sec6_ell d T) ≤
      ((Spec.sec6_K d T : ℝ)) ^ (-90 : ℤ) := by
  set u := Spec.sec6_u d T
  set Cq : ℝ := 3 / (2 * c_J)
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by positivity
  have h10 : (Cq / (d : ℝ)) ^ (10 : ℕ) ≤ ((d : ℝ) ^ (9 : ℕ))⁻¹ := by
    rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos hd_rpos 10) (pow_pos hd_rpos 9)]
    have hpow : (d : ℝ) ^ (10 : ℕ) = (d : ℝ) * (d : ℝ) ^ (9 : ℕ) := by rw [pow_succ']
    rw [hpow, one_mul]
    exact mul_le_mul_of_nonneg_right hd_c (pow_nonneg (le_of_lt hd_rpos) 9)
  have hpow_lhs : (Cq / (d : ℝ)) ^ (Spec.sec6_ell d T) =
      ((Cq / (d : ℝ)) ^ (10 : ℕ)) ^ (10 * u) := by
    rw [← pow_mul]
    congr 1
    simp [Spec.sec6_ell, u]
    ring
  have hpow_rhs : (((d : ℝ) ^ (9 : ℕ))⁻¹) ^ (10 * u) = ((Spec.sec6_K d T : ℝ)) ^ (-90 : ℤ) := by
    rw [inv_pow, ← pow_mul]
    have hexp : 9 * (10 * u) = u * 90 := by ring
    rw [hexp, pow_mul]
    have hK : ((Spec.sec6_K d T : ℝ)) = (d : ℝ) ^ u := by simp [Spec.sec6_K, u]
    rw [← hK, zpow_neg, show (90 : ℤ) = ((90 : ℕ) : ℤ) by rfl, zpow_natCast]
  rw [hpow_lhs, ← hpow_rhs]
  exact pow_le_pow_left₀ (by positivity) h10 (10 * u)

end TreeBallAndParams

/-! ## Section 2: Neighborhood `D(x)`, Separation Relation, and Balanced Ends -/

section NeighborhoodAndEnds

/-- Optional jump along a base path of `P_base`: maps `v ∈ U` to its `P_base`-component
and `v ∉ U` to `{v}`. -/
noncomputable def jumpSet {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} (P_base : SimpleGraph U) (v : V) : Finset V := by
  classical
  exact if hv : v ∈ U then
    (Finset.univ.filter (fun w : U => P_base.Reachable ⟨v, hv⟩ w)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  else {v}

lemma mem_jumpSet_self {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} (P_base : SimpleGraph U) (v : V) :
    v ∈ jumpSet P_base v := by
  classical
  unfold jumpSet
  split_ifs with hv
  · exact Finset.mem_map.mpr ⟨⟨v, hv⟩, by simp, rfl⟩
  · exact Finset.mem_singleton_self v

lemma mem_jumpSet_of_reachable {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} (P_base : SimpleGraph U) {u v : U} (h : P_base.Reachable u v) :
    v.1 ∈ jumpSet P_base u.1 := by
  classical
  unfold jumpSet
  split_ifs with hv
  · exact Finset.mem_map.mpr ⟨v, by simp [h], rfl⟩
  · exact absurd u.2 hv

lemma mem_jumpSet_symm {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} (P_base : SimpleGraph U) {u v : V} :
    v ∈ jumpSet P_base u ↔ u ∈ jumpSet P_base v := by
  classical
  have hdir : ∀ {a b : V}, b ∈ jumpSet P_base a → a ∈ jumpSet P_base b := by
    intro a b hab
    unfold jumpSet at hab ⊢
    split_ifs at hab with ha
    · rcases Finset.mem_map.mp hab with ⟨w, hw, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Function.Embedding.coeFn_mk]
      split_ifs with hwu
      · exact Finset.mem_map.mpr ⟨⟨a, ha⟩, by simp [hw.symm], rfl⟩
      · exact absurd w.2 hwu
    · rw [Finset.mem_singleton] at hab
      subst hab
      simp [ha]
  exact ⟨hdir, hdir⟩

lemma jumpSet_card_le {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} (P_base : SimpleGraph U) {B : ℕ} (hB1 : 1 ≤ B)
    (hcomp : ∀ x : U, (Finset.univ.filter (fun y : U => P_base.Reachable x y)).card ≤ B)
    (v : V) :
    (jumpSet P_base v).card ≤ B := by
  classical
  unfold jumpSet
  split_ifs with hv
  · rw [Finset.card_map]
    exact hcomp ⟨v, hv⟩
  · simpa using hB1

/-- Vertices reachable from `x` in `H` in `≤ 3ℓ` steps, an optional jump along a base path,
and `≤ 3ℓ` further steps. -/
noncomputable def DSet {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {U : Finset V} (P_base : SimpleGraph U) (ℓ : ℕ) (x : V) : Finset V :=
  (Spec.ballFinset H x (3 * ℓ)).biUnion (fun a =>
    (jumpSet P_base a).biUnion (fun b => Spec.ballFinset H b (3 * ℓ)))

lemma mem_DSet_iff {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {U : Finset V} (P_base : SimpleGraph U) (ℓ : ℕ) (x y : V) :
    y ∈ DSet H P_base ℓ x ↔
      ∃ a b : V, a ∈ Spec.ballFinset H x (3 * ℓ) ∧
        b ∈ jumpSet P_base a ∧ y ∈ Spec.ballFinset H b (3 * ℓ) := by
  simp [DSet, Finset.mem_biUnion]

lemma mem_DSet_self {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {U : Finset V} (P_base : SimpleGraph U) (ℓ : ℕ) (x : V) :
    x ∈ DSet H P_base ℓ x := by
  rw [mem_DSet_iff]
  exact ⟨x, x, mem_ballFinset_self H x (3 * ℓ), mem_jumpSet_self P_base x,
    mem_ballFinset_self H x (3 * ℓ)⟩

lemma mem_DSet_symm {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {U : Finset V} (P_base : SimpleGraph U) (ℓ : ℕ) {x y : V} :
    y ∈ DSet H P_base ℓ x ↔ x ∈ DSet H P_base ℓ y := by
  rw [mem_DSet_iff, mem_DSet_iff]
  constructor
  · rintro ⟨a, b, ha, hab, hyb⟩
    exact ⟨b, a, (mem_ballFinset_symm H).mp hyb, (mem_jumpSet_symm P_base).mp hab,
      (mem_ballFinset_symm H).mp ha⟩
  · rintro ⟨a, b, ha, hab, hxb⟩
    exact ⟨b, a, (mem_ballFinset_symm H).mp hxb, (mem_jumpSet_symm P_base).mp hab,
      (mem_ballFinset_symm H).mp ha⟩

lemma DSet_card_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {U : Finset V} (P_base : SimpleGraph U)
    {d ℓ B : ℕ} (hd : 1 ≤ d) (hB1 : 1 ≤ B)
    (hdeg : ∀ v : V, H.degree v ≤ 2 * d)
    (hcomp : ∀ x : U, (Finset.univ.filter (fun y : U => P_base.Reachable x y)).card ≤ B)
    (x : V) :
    (DSet H P_base ℓ x).card ≤ (3 * d) ^ (6 * ℓ) * B := by
  unfold DSet
  calc
    ((Spec.ballFinset H x (3 * ℓ)).biUnion (fun a =>
        (jumpSet P_base a).biUnion (fun b => Spec.ballFinset H b (3 * ℓ)))).card
        ≤ ∑ a ∈ Spec.ballFinset H x (3 * ℓ),
            ((jumpSet P_base a).biUnion (fun b => Spec.ballFinset H b (3 * ℓ))).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Spec.ballFinset H x (3 * ℓ), (B * (3 * d) ^ (3 * ℓ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc
            ((jumpSet P_base a).biUnion (fun b => Spec.ballFinset H b (3 * ℓ))).card
                ≤ ∑ b ∈ jumpSet P_base a, (Spec.ballFinset H b (3 * ℓ)).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _b ∈ jumpSet P_base a, (3 * d) ^ (3 * ℓ) :=
                  Finset.sum_le_sum fun b _ => l82_ballFinset_card_le H hd hdeg b (3 * ℓ)
            _ = (jumpSet P_base a).card * (3 * d) ^ (3 * ℓ) := by simp
            _ ≤ B * (3 * d) ^ (3 * ℓ) :=
                  Nat.mul_le_mul_right _ (jumpSet_card_le P_base hB1 hcomp a)
    _ = (Spec.ballFinset H x (3 * ℓ)).card * (B * (3 * d) ^ (3 * ℓ)) := by simp
    _ ≤ (3 * d) ^ (3 * ℓ) * (B * (3 * d) ^ (3 * ℓ)) :=
          Nat.mul_le_mul_right _ (l82_ballFinset_card_le H hd hdeg x (3 * ℓ))
    _ = (3 * d) ^ (6 * ℓ) * B := by
          have hpow : (3 * d) ^ (3 * ℓ) * (3 * d) ^ (3 * ℓ) = (3 * d) ^ (6 * ℓ) := by
            rw [← pow_add]; congr 1; omega
          calc
            (3 * d) ^ (3 * ℓ) * (B * (3 * d) ^ (3 * ℓ))
                = (3 * d) ^ (3 * ℓ) * (3 * d) ^ (3 * ℓ) * B := by ring
            _ = (3 * d) ^ (6 * ℓ) * B := by rw [hpow]

/-- Symmetric reflexive separation relation `RelD x y ↔ (D(x) ∩ D(y)).Nonempty`. -/
def RelD {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {U : Finset V} (P_base : SimpleGraph U) (ℓ : ℕ) (x y : V) : Prop :=
  (DSet H P_base ℓ x ∩ DSet H P_base ℓ y).Nonempty

lemma RelD_refl {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {U : Finset V} (P_base : SimpleGraph U) (ℓ : ℕ) (x : V) :
    RelD H P_base ℓ x x :=
  ⟨x, Finset.mem_inter.mpr ⟨mem_DSet_self H P_base ℓ x, mem_DSet_self H P_base ℓ x⟩⟩

lemma RelD_symm {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {U : Finset V} (P_base : SimpleGraph U) (ℓ : ℕ) {x y : V}
    (h : RelD H P_base ℓ x y) : RelD H P_base ℓ y x := by
  rcases h with ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  exact ⟨z, Finset.mem_inter.mpr ⟨hz.2, hz.1⟩⟩

lemma RelD_degree_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {U : Finset V} (P_base : SimpleGraph U)
    {d ℓ B : ℕ} (hd : 1 ≤ d) (hB1 : 1 ≤ B)
    (hdeg : ∀ v : V, H.degree v ≤ 2 * d)
    (hcomp : ∀ x : U, (Finset.univ.filter (fun y : U => P_base.Reachable x y)).card ≤ B)
    (x : V) :
    (Finset.univ.filter (fun y => RelD H P_base ℓ x y)).card ≤
      (3 * d) ^ (12 * ℓ) * B ^ 2 := by
  have hsub : Finset.univ.filter (fun y => RelD H P_base ℓ x y) ⊆
      (DSet H P_base ℓ x).biUnion (fun z => DSet H P_base ℓ z) := by
    intro y hy
    have hrel : RelD H P_base ℓ x y := (Finset.mem_filter.mp hy).2
    rcases hrel with ⟨z, hz⟩
    rw [Finset.mem_inter] at hz
    exact Finset.mem_biUnion.mpr ⟨z, hz.1, (mem_DSet_symm H P_base ℓ).mp hz.2⟩
  have hD : ∀ v, (DSet H P_base ℓ v).card ≤ (3 * d) ^ (6 * ℓ) * B :=
    DSet_card_le H P_base hd hB1 hdeg hcomp
  calc
    (Finset.univ.filter (fun y => RelD H P_base ℓ x y)).card
        ≤ ((DSet H P_base ℓ x).biUnion (fun z => DSet H P_base ℓ z)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ z ∈ DSet H P_base ℓ x, (DSet H P_base ℓ z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ DSet H P_base ℓ x, ((3 * d) ^ (6 * ℓ) * B) :=
          Finset.sum_le_sum fun z _ => hD z
    _ = (DSet H P_base ℓ x).card * ((3 * d) ^ (6 * ℓ) * B) := by simp
    _ ≤ ((3 * d) ^ (6 * ℓ) * B) * ((3 * d) ^ (6 * ℓ) * B) := Nat.mul_le_mul_right _ (hD x)
    _ = (3 * d) ^ (12 * ℓ) * B ^ 2 := by
          have hpow : (3 * d) ^ (6 * ℓ) * (3 * d) ^ (6 * ℓ) = (3 * d) ^ (12 * ℓ) := by
            rw [← pow_add]; congr 1; omega
          calc
            (3 * d) ^ (6 * ℓ) * B * ((3 * d) ^ (6 * ℓ) * B)
                = ((3 * d) ^ (6 * ℓ) * (3 * d) ^ (6 * ℓ)) * (B * B) := by ring
            _ = (3 * d) ^ (12 * ℓ) * B ^ 2 := by rw [hpow, sq]

/-- A bipartite linear forest on a balanced vertex set `W` with no isolated vertices has
equally many degree-1 endpoints in `L` and in `R`. -/
lemma bipartite_linearForest_balanced_ends {V : Type} [Fintype V] [DecidableEq V]
    {W : Finset V} {F₁ : SimpleGraph W} [DecidableRel F₁.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts F₁ (Spec.induceLeft L W) (Spec.induceRight R W))
    (hbal : (W.filter (· ∈ L)).card = (W.filter (· ∈ R)).card)
    (hdeg2 : ∀ w : W, F₁.degree w ≤ 2)
    (hdeg0 : ∀ w : W, F₁.degree w ≠ 0) :
    ((Spec.endSet F₁).filter (fun w : W => w.1 ∈ L)).card =
      ((Spec.endSet F₁).filter (fun w : W => w.1 ∈ R)).card := by
  let WL : Finset W := Finset.univ.filter (fun w : W => w.1 ∈ L)
  let WR : Finset W := Finset.univ.filter (fun w : W => w.1 ∈ R)
  have hsum_eq : ∑ u ∈ WL, F₁.degree u = ∑ v ∈ WR, F₁.degree v := by
    have hL : ∑ u ∈ WL, F₁.degree u =
        ∑ u ∈ WL, ∑ v ∈ WR, (if F₁.Adj u v then 1 else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← F₁.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, WR, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hadj
        exact ⟨hbip.adj_mem_right_of_mem_left hadj (Finset.mem_filter.mp hu).2, hadj⟩
      · exact fun h => h.2
    have hR : ∑ v ∈ WR, F₁.degree v =
        ∑ v ∈ WR, ∑ u ∈ WL, (if F₁.Adj u v then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← F₁.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, WL, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hadj
        exact ⟨hbip.adj_mem_left_of_mem_right hadj (Finset.mem_filter.mp hv).2, hadj.symm⟩
      · exact fun h => h.2.symm
    rw [hL, hR, Finset.sum_comm]
  have hcard_WL : WL.card = (W.filter (· ∈ L)).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1
    ext x
    simp [WL, and_comm]
  have hcard_WR : WR.card = (W.filter (· ∈ R)).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1
    ext x
    simp [WR, and_comm]
  have hdeg_add : ∀ S : Finset W,
      (∑ w ∈ S, F₁.degree w) + (S.filter (fun w => F₁.degree w = 1)).card = 2 * S.card := by
    intro S
    have hpt : ∀ w ∈ S, F₁.degree w + (if F₁.degree w = 1 then 1 else 0) = 2 := by
      intro w _
      have h1 := hdeg0 w
      have h2 := hdeg2 w
      split_ifs <;> omega
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    simpa [Nat.cast_id] using hsum
  have hEL : ((Spec.endSet F₁).filter (fun w : W => w.1 ∈ L)) =
      WL.filter (fun w => F₁.degree w = 1) := by
    ext w
    simp [Spec.endSet, WL, and_comm]
  have hER : ((Spec.endSet F₁).filter (fun w : W => w.1 ∈ R)) =
      WR.filter (fun w => F₁.degree w = 1) := by
    ext w
    simp [Spec.endSet, WR, and_comm]
  rw [hEL, hER]
  have h1 := hdeg_add WL
  have h2 := hdeg_add WR
  omega

end NeighborhoodAndEnds

/-! ## Section 3: Matching States, Doubly-Stochastic Walk `Q`, Mixing `(6.2)`, and `(8.2)` -/

section MatchingWalk

/-- Matching partner bijection `U_L ≃ U_R` induced by a bipartite perfect matching `M` on `U`. -/
noncomputable def matchingPartnerEquiv {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} {M : SimpleGraph U} [DecidableRel M.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts M (Spec.induceLeft L U) (Spec.induceRight R U))
    (hM : Spec.IsPerfectMatching M) :
    {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R} := by
  classical
  have hexL : ∀ u : {u : U // u.1 ∈ L}, ∃! v : {v : U // v.1 ∈ R}, M.Adj u.1 v.1 := by
    intro u
    have hcard : (M.neighborFinset u.1).card = 1 := by
      rw [M.card_neighborFinset_eq_degree, hM u.1]
    rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
    have huv : M.Adj u.1 v := (SimpleGraph.mem_neighborFinset M u.1 v).mp (by simp [hv])
    have hvR : v.1 ∈ R := hbip.adj_mem_right_of_mem_left huv u.2
    refine ⟨⟨v, hvR⟩, huv, ?_⟩
    rintro ⟨w, _⟩ huw
    apply Subtype.ext
    have hw_mem : w ∈ M.neighborFinset u.1 := (SimpleGraph.mem_neighborFinset M u.1 w).mpr huw
    rw [hv, Finset.mem_singleton] at hw_mem
    exact hw_mem
  have hexR : ∀ v : {v : U // v.1 ∈ R}, ∃! u : {u : U // u.1 ∈ L}, M.Adj u.1 v.1 := by
    intro v
    have hcard : (M.neighborFinset v.1).card = 1 := by
      rw [M.card_neighborFinset_eq_degree, hM v.1]
    rcases Finset.card_eq_one.mp hcard with ⟨u, hu⟩
    have hvu : M.Adj v.1 u := (SimpleGraph.mem_neighborFinset M v.1 u).mp (by simp [hu])
    have huL : u.1 ∈ L := hbip.adj_mem_left_of_mem_right hvu v.2
    refine ⟨⟨u, huL⟩, hvu.symm, ?_⟩
    rintro ⟨w, _⟩ hwv
    apply Subtype.ext
    have hw_mem : w ∈ M.neighborFinset v.1 := (SimpleGraph.mem_neighborFinset M v.1 w).mpr hwv.symm
    rw [hu, Finset.mem_singleton] at hw_mem
    exact hw_mem
  let toFun : {u : U // u.1 ∈ L} → {v : U // v.1 ∈ R} := fun u => Classical.choose (hexL u)
  let invFun : {v : U // v.1 ∈ R} → {u : U // u.1 ∈ L} := fun v => Classical.choose (hexR v)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro u
    have h1 : M.Adj u.1 (toFun u).1 := (Classical.choose_spec (hexL u)).1
    have h2 : M.Adj (invFun (toFun u)).1 (toFun u).1 := (Classical.choose_spec (hexR (toFun u))).1
    exact ((Classical.choose_spec (hexR (toFun u))).2 u h1).symm
  · intro v
    have h1 : M.Adj (invFun v).1 v.1 := (Classical.choose_spec (hexR v)).1
    exact ((Classical.choose_spec (hexL (invFun v))).2 v h1).symm

lemma matchingPartnerEquiv_adj {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} {M : SimpleGraph U} [DecidableRel M.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts M (Spec.induceLeft L U) (Spec.induceRight R U))
    (hM : Spec.IsPerfectMatching M) (u : {u : U // u.1 ∈ L}) :
    M.Adj u.1 (matchingPartnerEquiv hbip hM u).1 := by
  classical
  have hcard : (M.neighborFinset u.1).card = 1 := by
    rw [M.card_neighborFinset_eq_degree, hM u.1]
  -- Unfold via the defining property of Classical.choose in matchingPartnerEquiv
  dsimp only [matchingPartnerEquiv]
  exact (Classical.choose_spec (show ∃! v : {v : U // v.1 ∈ R}, M.Adj u.1 v.1 by
    rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
    have huv : M.Adj u.1 v := (SimpleGraph.mem_neighborFinset M u.1 v).mp (by simp [hv])
    refine ⟨⟨v, hbip.adj_mem_right_of_mem_left huv u.2⟩, huv, ?_⟩
    rintro ⟨w, _⟩ huw
    apply Subtype.ext
    have hw_mem : w ∈ M.neighborFinset u.1 := (SimpleGraph.mem_neighborFinset M u.1 w).mpr huw
    rw [hv, Finset.mem_singleton] at hw_mem
    exact hw_mem)).1

/-- Existence of Hoffman weights `w : U_L → U_R → ℝ` in `[1/2, 3/2]` with uniform weighted
degree `D_J` from `ConditionB J (induceLeft L U) (induceRight R U) D_J (1/2)`. -/
lemma exists_hoffman_weights_J {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} {J : SimpleGraph U} [DecidableRel J.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J (Spec.induceLeft L U) (Spec.induceRight R U))
    {D_J : ℝ}
    (hBJ : ConditionB J (Spec.induceLeft L U) (Spec.induceRight R U) D_J (1 / 2)) :
    ∃ w : {u : U // u.1 ∈ L} → {v : U // v.1 ∈ R} → ℝ,
      (∀ u v, ¬ J.Adj u.1 v.1 → w u v = 0) ∧
      (∀ u v, J.Adj u.1 v.1 → (1 / 2 : ℝ) ≤ w u v ∧ w u v ≤ (3 / 2 : ℝ)) ∧
      (∀ u, ∑ v, w u v = D_J) ∧
      (∀ v, ∑ u, w u v = D_J) := by
  let E : {u : U // u.1 ∈ L} → {v : U // v.1 ∈ R} → Prop := fun u v => J.Adj u.1 v.1
  have hcut : ∀ (S_L : Finset {u : U // u.1 ∈ L}) (S_R : Finset {v : U // v.1 ∈ R}),
      |(eLR E S_L S_R : ℝ) - (eRL E S_L S_R : ℝ) -
        D_J * ((S_L.card : ℝ) - (S_R.card : ℝ))| ≤
        (1 / 2 : ℝ) * ((eLR E S_L S_R : ℝ) + (eRL E S_L S_R : ℝ)) := by
    intro S_L S_R
    let S : Finset U := S_L.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      S_R.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj_LR : Disjoint (S_L.map ⟨Subtype.val, Subtype.val_injective⟩)
        (S_R.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨v, _, hveq⟩
      simp only [Function.Embedding.coeFn_mk] at hveq
      exact hbip.not_mem_right_of_mem_left u.2 (hveq ▸ v.2)
    have hSL_filt : S.filter (· ∈ Spec.induceLeft L U) =
        S_L.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩ | ⟨v, _, rfl⟩, hxL⟩
        · exact ⟨u, hu, rfl⟩
        · exact absurd hxL (hbip.not_mem_left_of_mem_right v.2)
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Or.inl ⟨u, hu, rfl⟩, u.2⟩
    have hSR_filt : S.filter (· ∈ Spec.induceRight R U) =
        S_R.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨u, _, rfl⟩ | ⟨v, hv, rfl⟩, hxR⟩
        · exact absurd hxR (hbip.not_mem_right_of_mem_left u.2)
        · exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨Or.inr ⟨v, hv, rfl⟩, v.2⟩
    have himb : partImbalance (Spec.induceLeft L U) S = (S_L.card : ℝ) - (S_R.card : ℝ) := by
      unfold partImbalance
      rw [Finset.sum_union hdisj_LR, Finset.sum_map, Finset.sum_map]
      have h1 : ∑ u ∈ S_L, partSign (Spec.induceLeft L U) u.1 = (S_L.card : ℝ) := by
        calc
          ∑ u ∈ S_L, partSign (Spec.induceLeft L U) u.1 = ∑ _u ∈ S_L, (1 : ℝ) :=
            Finset.sum_congr rfl fun u _ => by simp [partSign, Spec.induceLeft]
          _ = (S_L.card : ℝ) := by simp
      have h2 : ∑ v ∈ S_R, partSign (Spec.induceLeft L U) v.1 = -(S_R.card : ℝ) := by
        calc
          ∑ v ∈ S_R, partSign (Spec.induceLeft L U) v.1 = ∑ _v ∈ S_R, (-1 : ℝ) :=
            Finset.sum_congr rfl fun v _ => by
              have hvL : v.1 ∉ Spec.induceLeft L U := hbip.not_mem_left_of_mem_right v.2
              simp [partSign, hvL]
          _ = -(S_R.card : ℝ) := by simp
      simp only [Function.Embedding.coeFn_mk]
      rw [h1, h2]
      ring
    have heLR : cutLeftCount J (Spec.induceLeft L U) S = eLR E S_L S_R := by
      unfold cutLeftCount eLR
      rw [hSL_filt, Finset.sum_map]
      have hcard_eq : ((S_L ×ˢ (Finset.univ \ S_R)).filter (fun p => E p.1 p.2)).card =
          ∑ u ∈ S_L, ((Finset.univ \ S_R).filter (fun v => E u v)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.card_bij (fun y hy =>
        ⟨y, hbip.adj_mem_right_of_mem_left
          ((SimpleGraph.mem_neighborFinset J u.1 y).mp (Finset.mem_sdiff.mp hy).1) u.2⟩)
        ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, E]
        refine ⟨fun hv => hy.2 ?_, hy.1⟩
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, hv, rfl⟩)
      · intro y₁ _ y₂ _ h
        exact congrArg Subtype.val h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, E] at hv
        refine ⟨v.1, ?_, by simp⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        refine ⟨hv.2, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨u', _, hu'eq⟩
          simp only [Function.Embedding.coeFn_mk] at hu'eq
          exact hbip.not_mem_right_of_mem_left u'.2 (hu'eq ▸ v.2)
        · rcases Finset.mem_map.mp h2 with ⟨v', hv', hv'eq⟩
          simp only [Function.Embedding.coeFn_mk] at hv'eq
          exact hv.1 (by rwa [Subtype.ext hv'eq] at hv')
    have heRL : cutRightCount J (Spec.induceRight R U) S = eRL E S_L S_R := by
      unfold cutRightCount eRL
      rw [hSR_filt, Finset.sum_map]
      have hcard_eq : (((Finset.univ \ S_L) ×ˢ S_R).filter (fun p => E p.1 p.2)).card =
          ∑ v ∈ S_R, ((Finset.univ \ S_L).filter (fun u => E u v)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.card_bij (fun x hx =>
        ⟨x, hbip.adj_mem_left_of_mem_right
          ((SimpleGraph.mem_neighborFinset J v.1 x).mp (Finset.mem_sdiff.mp hx).1) v.2⟩)
        ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, E]
        refine ⟨fun hu => hx.2 ?_, hx.1.symm⟩
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, hu, rfl⟩)
      · intro x₁ _ x₂ _ h
        exact congrArg Subtype.val h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, E] at hu
        refine ⟨u.1, ?_, by simp⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        refine ⟨hu.2.symm, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨u', hu', hu'eq⟩
          simp only [Function.Embedding.coeFn_mk] at hu'eq
          exact hu.1 (by rwa [Subtype.ext hu'eq] at hu')
        · rcases Finset.mem_map.mp h2 with ⟨v', _, hv'eq⟩
          simp only [Function.Embedding.coeFn_mk] at hv'eq
          exact hbip.not_mem_left_of_mem_right v'.2 (hv'eq ▸ u.2)
    have hB_S := hBJ S
    rw [heLR, heRL, himb] at hB_S
    exact hB_S
  have hw := (hoffman_bipartite_weights E D_J (1 / 2) (by norm_num)).mpr hcut
  rcases hw with ⟨w, hw0, hwb, hwL, hwR⟩
  refine ⟨w, hw0, ?_, hwL, hwR⟩
  intro u v huv
  have hb := hwb u v huv
  constructor <;> linarith

/-- Elementary spectral contraction of the doubly-stochastic matching-edge walk `Q` on
mean-zero functions, deduced directly from `ConditionP J C_P T` and `ConditionB` degree bounds. -/
theorem matchingWalk_l2_contraction {V : Type} [Fintype V] [DecidableEq V]
    {U : Finset V} {J : SimpleGraph U} [DecidableRel J.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J (Spec.induceLeft L U) (Spec.induceRight R U))
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (w : {u : U // u.1 ∈ L} → {v : U // v.1 ∈ R} → ℝ)
    {D_J C_P T : ℝ} (hD_pos : 0 < D_J) (hCP : 0 < C_P) (hT : 2 ≤ T)
    (hw0 : ∀ u v, ¬ J.Adj u.1 v.1 → w u v = 0)
    (hw_lo : ∀ u v, J.Adj u.1 v.1 → (1 / 2 : ℝ) ≤ w u v)
    (hwL : ∀ u, ∑ v, w u v = D_J)
    (hwR : ∀ v, ∑ u, w u v = D_J)
    (hPJ : ConditionP J C_P T)
    (hdeg_lo : ∀ x : U, (2 / 3 : ℝ) * D_J ≤ (J.degree x : ℝ))
    (f : {u : U // u.1 ∈ L} → ℝ) (hf_mean : ∑ i, f i = 0) :
    let Q : Matrix {u : U // u.1 ∈ L} {u : U // u.1 ∈ L} ℝ := fun i j => w j (partner i) / D_J
    let c_spec : ℝ := min (1 / 2) (1 / (6 * C_P))
    let ρ : ℝ := 1 - c_spec / T ^ 2
    ∑ i, (Q.mulVec f i) ^ 2 ≤ ρ ^ 2 * ∑ j, (f j) ^ 2 := by
  intro Q c_spec ρ
  let g : U → ℝ := fun x =>
    if hx : x.1 ∈ L then f ⟨x, hx⟩
    else Q.mulVec f (partner.symm ⟨x, (hbip.mem_right_iff_not_mem_left x).mpr hx⟩)
  have hgL : ∀ j : {u : U // u.1 ∈ L}, g j.1 = f j := fun j => by
    simp [g, j.2]
  have hgR : ∀ v : {v : U // v.1 ∈ R}, g v.1 = Q.mulVec f (partner.symm v) := fun v => by
    have hvL : v.1.1 ∉ L := hbip.not_mem_left_of_mem_right v.2
    simp [g, hvL]
  -- Weighted Dirichlet identity: ∑ v, ∑ j, w j v * (f j - g v)^2 = D_J * (‖f‖^2 - ‖Q f‖^2)
  have hEw : ∑ v : {v : U // v.1 ∈ R}, ∑ j : {u : U // u.1 ∈ L},
      w j v * (f j - g v.1) ^ 2 =
      D_J * ((∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2) := by
    have hinner : ∀ v : {v : U // v.1 ∈ R},
        ∑ j : {u : U // u.1 ∈ L}, w j v * (f j - g v.1) ^ 2 =
          (∑ j, w j v * (f j) ^ 2) - D_J * (g v.1) ^ 2 := by
      intro v
      have havg : ∑ j, w j v * f j = D_J * g v.1 := by
        rw [hgR v]
        simp only [Matrix.mulVec, dotProduct, Q, Equiv.apply_symm_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [ne_of_gt hD_pos]
      have hexp : ∀ j : {u : U // u.1 ∈ L},
          w j v * (f j - g v.1) ^ 2 =
            w j v * (f j) ^ 2 - 2 * g v.1 * (w j v * f j) + w j v * (g v.1) ^ 2 :=
        fun j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, havg, hwR v]
      ring
    simp_rw [hinner, Finset.sum_sub_distrib]
    have h1 : ∑ v : {v : U // v.1 ∈ R}, ∑ j : {u : U // u.1 ∈ L}, w j v * (f j) ^ 2 =
        D_J * ∑ j, (f j) ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hwL j]
    have h2 : ∑ v : {v : U // v.1 ∈ R}, D_J * (g v.1) ^ 2 =
        D_J * ∑ i, (Q.mulVec f i) ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp partner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgR (partner i), Equiv.symm_apply_apply]
    rw [h1, h2]
    ring
  -- Unweighted Dirichlet energy is at most 2 * weighted Dirichlet energy
  have hEJ_eq : dirichletEnergy J g =
      ∑ v : {v : U // v.1 ∈ R}, ∑ j : {u : U // u.1 ∈ L},
        if J.Adj j.1 v.1 then (f j - g v.1) ^ 2 else 0 := by
    unfold dirichletEnergy localDirichlet
    have hsum_split : ∑ x : U, ∑ y ∈ J.neighborFinset x, (g x - g y) ^ 2 =
        (∑ j : {u : U // u.1 ∈ L}, ∑ y ∈ J.neighborFinset j.1, (g j.1 - g y) ^ 2) +
        (∑ v : {v : U // v.1 ∈ R}, ∑ y ∈ J.neighborFinset v.1, (g v.1 - g y) ^ 2) := by
      have hpart := Fintype.sum_subtype_add_sum_subtype (fun x : U => x.1 ∈ L)
        (fun x : U => ∑ y ∈ J.neighborFinset x, (g x - g y) ^ 2)
      rw [← hpart]
      congr 1
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight (fun x : U => (hbip.mem_right_iff_not_mem_left x).symm))
        (fun x : {x : U // x.1 ∉ L} => ∑ y ∈ J.neighborFinset x.1, (g x.1 - g y) ^ 2)
        (fun v : {v : U // v.1 ∈ R} => ∑ y ∈ J.neighborFinset v.1, (g v.1 - g y) ^ 2)
        (fun _ => rfl)
    have hL_sum : ∑ j : {u : U // u.1 ∈ L}, ∑ y ∈ J.neighborFinset j.1, (g j.1 - g y) ^ 2 =
        ∑ v : {v : U // v.1 ∈ R}, ∑ j : {u : U // u.1 ∈ L},
          if J.Adj j.1 v.1 then (f j - g v.1) ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgL j]
      have hfilt : (∑ v : {v : U // v.1 ∈ R}, if J.Adj j.1 v.1 then (f j - g v.1) ^ 2 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : {v : U // v.1 ∈ R} => J.Adj j.1 v.1),
            (f j - g v.1) ^ 2 := (Finset.sum_filter _ _).symm
      rw [hfilt]
      refine Finset.sum_bij (fun y hy =>
          ⟨y, hbip.adj_mem_right_of_mem_left ((SimpleGraph.mem_neighborFinset J j.1 y).mp hy) j.2⟩)
        ?_ ?_ ?_ ?_
      · intro y hy
        simp [(SimpleGraph.mem_neighborFinset J j.1 y).mp hy]
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨v.1, (SimpleGraph.mem_neighborFinset J j.1 v.1).mpr hv, by simp⟩
      · intro _ _; rfl
    have hR_sum : ∑ v : {v : U // v.1 ∈ R}, ∑ y ∈ J.neighborFinset v.1, (g v.1 - g y) ^ 2 =
        ∑ v : {v : U // v.1 ∈ R}, ∑ j : {u : U // u.1 ∈ L},
          if J.Adj j.1 v.1 then (f j - g v.1) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hfilt : (∑ j : {u : U // u.1 ∈ L}, if J.Adj j.1 v.1 then (f j - g v.1) ^ 2 else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : {u : U // u.1 ∈ L} => J.Adj j.1 v.1),
            (f j - g v.1) ^ 2 := (Finset.sum_filter _ _).symm
      rw [hfilt]
      refine Finset.sum_bij (fun y hy =>
          ⟨y, hbip.adj_mem_left_of_mem_right ((SimpleGraph.mem_neighborFinset J v.1 y).mp hy) v.2⟩)
        ?_ ?_ ?_ ?_
      · intro y hy
        simp [((SimpleGraph.mem_neighborFinset J v.1 y).mp hy).symm]
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.1, (SimpleGraph.mem_neighborFinset J v.1 j.1).mpr hj.symm, by simp⟩
      · intro y hy
        have hyL : y.1 ∈ L :=
          hbip.adj_mem_left_of_mem_right ((SimpleGraph.mem_neighborFinset J v.1 y).mp hy) v.2
        have hgy : g y = f ⟨y, hyL⟩ := hgL ⟨y, hyL⟩
        rw [hgy]
        ring
    rw [hsum_split, hL_sum, hR_sum]
    ring
  have hEJ_le : dirichletEnergy J g ≤
      2 * D_J * ((∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2) := by
    rw [hEJ_eq, show 2 * D_J * ((∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2) =
      2 * (D_J * ((∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2)) by ring, ← hEw,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hadj : J.Adj j.1 v.1
    · simp only [hadj, ↓reduceIte]
      have hlo := hw_lo j v hadj
      nlinarith [sq_nonneg (f j - g v.1)]
    · simp only [hadj, ↓reduceIte, hw0 j v hadj, zero_mul, mul_zero, le_refl]
  -- Apply ConditionP J C_P T to g and lower bound degNormSq using U_L
  rcases hPJ g with ⟨a, ha⟩
  have hLHS_ge : (2 / 3 : ℝ) * D_J * ∑ j, (f j) ^ 2 ≤ degNormSq J (fun x => g x - a) := by
    rw [degNormSq_eq_sum_sq]
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x : U => x.1 ∈ L)
      (fun x : U => (J.degree x : ℝ) * (g x - a) ^ 2)
    have hR_nn : 0 ≤ ∑ x : {x : U // x.1 ∉ L}, (J.degree x.1 : ℝ) * (g x.1 - a) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hL_ge : (2 / 3 : ℝ) * D_J * ∑ j : {u : U // u.1 ∈ L}, (f j) ^ 2 ≤
        ∑ j : {u : U // u.1 ∈ L}, (J.degree j.1 : ℝ) * (g j.1 - a) ^ 2 := by
      have horth : ∑ j : {u : U // u.1 ∈ L}, (f j) ^ 2 ≤
          ∑ j : {u : U // u.1 ∈ L}, (f j - a) ^ 2 := by
        have hexp : ∀ j : {u : U // u.1 ∈ L},
            (f j - a) ^ 2 = (f j) ^ 2 - 2 * a * f j + a ^ 2 := fun j => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf_mean]
        have ha2 : 0 ≤ ∑ _j : {u : U // u.1 ∈ L}, a ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg a
        linarith
      calc
        (2 / 3 : ℝ) * D_J * ∑ j, (f j) ^ 2
            ≤ (2 / 3 : ℝ) * D_J * ∑ j, (f j - a) ^ 2 :=
              mul_le_mul_of_nonneg_left horth (by positivity)
        _ = ∑ j, (2 / 3 : ℝ) * D_J * (f j - a) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j : {u : U // u.1 ∈ L}, (J.degree j.1 : ℝ) * (g j.1 - a) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [hgL j]
              exact mul_le_mul_of_nonneg_right (hdeg_lo j.1) (sq_nonneg _)
    linarith
  have hcomb : (2 / 3 : ℝ) * D_J * ∑ j, (f j) ^ 2 ≤
      C_P * T ^ 2 * (2 * D_J * ((∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2)) :=
    le_trans hLHS_ge (le_trans ha (mul_le_mul_of_nonneg_left hEJ_le (by positivity)))
  have hgap : (1 / (3 * C_P * T ^ 2)) * ∑ j, (f j) ^ 2 ≤
      (∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2 := by
    have hden_pos : 0 < 2 * C_P * T ^ 2 * D_J := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 3 * C_P * T ^ 2 by positivity)]
    have hmul : (2 / 3 : ℝ) * D_J * (∑ j, (f j) ^ 2) ≤
        (2 * D_J) * (C_P * T ^ 2 * ((∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2)) := by
      linarith
    have hdiv2 : (1 / 3 : ℝ) * (∑ j, (f j) ^ 2) ≤
        C_P * T ^ 2 * ((∑ j, (f j) ^ 2) - ∑ i, (Q.mulVec f i) ^ 2) := by
      nlinarith
    linarith
  have hcspec_le : c_spec ≤ 1 / (6 * C_P) := min_le_right _ _
  have hrho_ge : 1 - 1 / (3 * C_P * T ^ 2) ≤ ρ ^ 2 := by
    have h1 : 2 * (c_spec / T ^ 2) ≤ 1 / (3 * C_P * T ^ 2) := by
      have h2 : 2 * c_spec ≤ 1 / (3 * C_P) := by
        have h3 : 2 * (1 / (6 * C_P)) = 1 / (3 * C_P) := by field_simp [ne_of_gt hCP]; ring
        linarith
      have hdiv := div_le_div_of_nonneg_right h2 (sq_nonneg T)
      have hL_eq : 2 * (c_spec / T ^ 2) = (2 * c_spec) / T ^ 2 := by ring
      have hR_eq : (1 / (3 * C_P)) / T ^ 2 = 1 / (3 * C_P * T ^ 2) := by rw [div_div]
      linarith
    have hsq : ρ ^ 2 = 1 - 2 * (c_spec / T ^ 2) + (c_spec / T ^ 2) ^ 2 := by
      simp only [ρ]; ring
    nlinarith [sq_nonneg (c_spec / T ^ 2)]
  have hf_nn : 0 ≤ ∑ j, (f j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

/-- Non-reversible mixing `(6.2)` for the uniform doubly-stochastic chain `Q` on `U_L`. -/
theorem matchingWalk_mixing_62 {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (Q : Matrix X X ℝ) (hQ : IsDoublyStochastic Q)
    {C_P T : ℝ} (hCP : 0 < C_P) (hT : 2 ≤ T)
    (hcard : (Fintype.card X : ℝ) ≤ Real.exp T)
    (hcontr : ∀ f : X → ℝ, ∑ i, f i = 0 →
      ∑ i, (Q.mulVec f i) ^ 2 ≤
        (1 - min (1 / 2) (1 / (6 * C_P)) / T ^ 2) ^ 2 * ∑ j, (f j) ^ 2)
    {t : ℕ}
    (ht : Nat.ceil ((2 / min (1 / 2) (1 / (6 * C_P))) * T ^ 3) ≤ t)
    (i j : X) :
    (1 / 2 : ℝ) * (1 / (Fintype.card X : ℝ)) ≤ (Q ^ t) i j ∧
    (Q ^ t) i j ≤ (3 / 2 : ℝ) * (1 / (Fintype.card X : ℝ)) := by
  let N : ℝ := Fintype.card X
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let π : X → ℝ := fun _ => 1 / N
  have hπ_pos : ∀ k, 0 < π k := fun _ => by positivity
  have hπ_sum : ∑ k : X, π k = 1 := by
    simp [π, N, ne_of_gt hN_pos]
  have hQ_stat : ∀ m, ∑ k, π k * Q k m = π m := fun m => by
    simp only [π, ← Finset.mul_sum, hQ.2.2 m, mul_one]
  set c_spec : ℝ := min (1 / 2) (1 / (6 * C_P))
  have hc_pos : 0 < c_spec := lt_min (by norm_num) (by positivity)
  have hc_le : c_spec ≤ 1 / 2 := min_le_left _ _
  set ρ : ℝ := 1 - c_spec / T ^ 2
  have hρ_nn : 0 ≤ ρ := by
    have hT2 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
    have hdiv : c_spec / T ^ 2 ≤ (1 / 2) / 4 :=
      div_le_div₀ (by norm_num) hc_le (by norm_num) hT2
    linarith
  have hρ_le1 : ρ ≤ 1 := by
    have : 0 ≤ c_spec / T ^ 2 := by positivity
    linarith
  have hρ_contr : ∀ f : X → ℝ, ∑ k, π k * f k = 0 →
      ∑ k, π k * (Q.mulVec f k) ^ 2 ≤ ρ ^ 2 * ∑ k, π k * (f k) ^ 2 := by
    intro f hf
    have hf0 : ∑ k, f k = 0 := by
      simp only [π, ← Finset.mul_sum] at hf
      exact (mul_eq_zero.mp hf).resolve_left (by positivity)
    simp only [π, ← Finset.mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hcontr f hf0) (by positivity)
  have hmix := nonreversible_mixing_bound Q π hπ_pos hπ_sum hQ.2.1 hQ_stat hρ_nn hρ_contr t i j
  have hsqrt1 : Real.sqrt (π j / π i) = 1 := by
    rw [div_self (ne_of_gt (hπ_pos i)), Real.sqrt_one]
  rw [hsqrt1, mul_one] at hmix
  have hρt : ρ ^ t ≤ (1 / 2 : ℝ) * (1 / N) := by
    have h1 : ρ ≤ Real.exp (-(c_spec / T ^ 2)) := by
      simpa [ρ, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(c_spec / T ^ 2))
    have h2 : ρ ^ t ≤ Real.exp (-((t : ℝ) * (c_spec / T ^ 2))) := by
      calc
        ρ ^ t ≤ (Real.exp (-(c_spec / T ^ 2))) ^ t := pow_le_pow_left₀ hρ_nn h1 t
        _ = Real.exp ((t : ℝ) * (-(c_spec / T ^ 2))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-((t : ℝ) * (c_spec / T ^ 2))) := by ring_nf
    have ht_real : (2 / c_spec) * T ^ 3 ≤ (t : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast ht)
    have hexp_ge : 2 * T ≤ (t : ℝ) * (c_spec / T ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right ht_real (show 0 ≤ c_spec / T ^ 2 by positivity)
      have hsimp : (2 / c_spec) * T ^ 3 * (c_spec / T ^ 2) = 2 * T := by
        field_simp [ne_of_gt hc_pos, show T ≠ 0 by linarith]
      linarith
    have hlog2 : Real.log 2 < 1 := log_two_lt_one
    have h3 : Real.exp (-((t : ℝ) * (c_spec / T ^ 2))) ≤ (1 / 2 : ℝ) * Real.exp (-T) := by
      have hhalf : (1 / 2 : ℝ) * Real.exp (-T) = Real.exp (-(T + Real.log 2)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
        ring
      rw [hhalf]
      exact Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-T) ≤ 1 / N := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hN_pos hcard
    exact le_trans h2 (le_trans h3 (mul_le_mul_of_nonneg_left h4 (by norm_num)))
  have habs : |(Q ^ t) i j - π j| ≤ (1 / 2 : ℝ) * π j := le_trans hmix hρt
  have hcomp := bridge_prefix_suffix_comparison Q π t i i j (hπ_pos j) habs habs
  exact ⟨hcomp.1, hcomp.2.1⟩

/-- Transition weight of a length-`n` state trajectory `ω : Fin (n + 1) → X` under `Q`. -/
def trajWeight {X : Type*} (Q : Matrix X X ℝ) (n : ℕ) (ω : Fin (n + 1) → X) : ℝ :=
  ∏ t : Fin n, Q (ω t.castSucc) (ω t.succ)

lemma trajWeight_nonneg {X : Type*} {Q : Matrix X X ℝ} (hnn : ∀ i j, 0 ≤ Q i j)
    (n : ℕ) (ω : Fin (n + 1) → X) :
    0 ≤ trajWeight Q n ω :=
  Finset.prod_nonneg fun _ _ => hnn _ _

lemma trajWeight_snoc {X : Type*} (Q : Matrix X X ℝ) (n : ℕ)
    (ω : Fin (n + 1) → X) (z : X) :
    trajWeight Q (n + 1) (snocVec ω z) = trajWeight Q n ω * Q (ω (Fin.last n)) z := by
  unfold trajWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : (t.castSucc : Fin (n + 1)).castSucc = (t.castSucc : Fin (n + 1)).castSucc := rfl
    have h2 : (t.castSucc : Fin (n + 1)).succ = (t.succ : Fin (n + 1)).castSucc := by
      ext; simp
    rw [h2, snocVec_castSucc, snocVec_castSucc]
  · have hlast1 : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
    have hlast2 : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    rw [snocVec_castSucc, hlast2, snocVec_last]

/-- Sum of `trajWeight Q n ω` over trajectories from `a` to `b` equals `(Q ^ n) a b`. -/
lemma sum_trajWeight_eq_pow {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) :
    ∀ (n : ℕ) (a b : X),
      (∑ ω : Fin (n + 1) → X, if ω 0 = a ∧ ω (Fin.last n) = b then trajWeight Q n ω else 0) =
        (Q ^ n) a b
  | 0, a, b => by
    let e : (Fin 1 → X) ≃ X := Equiv.funUnique (Fin 1) X
    rw [Fintype.sum_equiv e _ (fun x => if x = a ∧ x = b then (1 : ℝ) else 0)]
    · rw [pow_zero, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · have h0 : ∀ x : X, (if x = a ∧ x = b then (1 : ℝ) else 0) = 0 := by
          intro x
          split_ifs with h
          · exact absurd (h.1.symm.trans h.2) hab
          · rfl
        simp [h0, hab]
    · intro ω
      simp [e, trajWeight, Fin.last]
  | n + 1, a, b => by
    rw [sum_fin_succ_eq_sum_snoc (m := n + 1)]
    have hrewrite :
        ∑ ω : Fin (n + 1) → X, ∑ z : X,
          (if snocVec ω z 0 = a ∧ snocVec ω z (Fin.last (n + 1)) = b then
            trajWeight Q (n + 1) (snocVec ω z) else 0) =
        ∑ ω : Fin (n + 1) → X,
          (if ω 0 = a then trajWeight Q n ω * Q (ω (Fin.last n)) b else 0) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h0 : snocVec ω b 0 = ω 0 := by
        simpa using snocVec_castSucc ω b 0
      rw [Finset.sum_eq_single b]
      · simp only [snocVec_last, and_true, h0, trajWeight_snoc]
      · intro z _ hzb
        simp [snocVec_last, hzb]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    rw [hrewrite, pow_succ, Matrix.mul_apply]
    have hgroup :
        (∑ ω : Fin (n + 1) → X, if ω 0 = a then trajWeight Q n ω * Q (ω (Fin.last n)) b else 0) =
        ∑ u : X, (∑ ω : Fin (n + 1) → X,
          if ω 0 = a ∧ ω (Fin.last n) = u then trajWeight Q n ω else 0) * Q u b := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (ω (Fin.last n))]
      · by_cases h0 : ω 0 = a <;> simp [h0]
      · intro u _ hu
        simp [Ne.symm hu]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hgroup]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_trajWeight_eq_pow Q n a u]

/-- Splitting a length-`(k + m)` trajectory sum at intermediate time `k` with state `u`. -/
lemma sum_trajWeight_split {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) {k m n : ℕ} (hkm : k + m = n) (u : X)
    (g₁ : (Fin (k + 1) → X) → ℝ) (g₂ : (Fin (m + 1) → X) → ℝ) :
    (∑ ω : Fin (n + 1) → X,
      if ω ⟨k, by omega⟩ = u then
        g₁ (fun i => ω ⟨i.1, by omega⟩) * g₂ (fun j => ω ⟨k + j.1, by omega⟩) * trajWeight Q n ω
      else 0) =
    (∑ ω₁ : Fin (k + 1) → X, if ω₁ (Fin.last k) = u then g₁ ω₁ * trajWeight Q k ω₁ else 0) *
    (∑ ω₂ : Fin (m + 1) → X, if ω₂ 0 = u then g₂ ω₂ * trajWeight Q m ω₂ else 0) := by
  subst hkm
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let S : Finset (Fin (k + m + 1) → X) := Finset.univ.filter (fun ω => ω ⟨k, by omega⟩ = u)
  let T : Finset ((Fin (k + 1) → X) × (Fin (m + 1) → X)) :=
    Finset.univ.filter (fun p => p.1 (Fin.last k) = u ∧ p.2 0 = u)
  have hL : (∑ ω : Fin (k + m + 1) → X,
      if ω ⟨k, by omega⟩ = u then
        g₁ (fun i => ω ⟨i.1, by omega⟩) * g₂ (fun j => ω ⟨k + j.1, by omega⟩) *
          trajWeight Q (k + m) ω
      else 0) =
      ∑ ω ∈ S, g₁ (fun i => ω ⟨i.1, by omega⟩) * g₂ (fun j => ω ⟨k + j.1, by omega⟩) *
        trajWeight Q (k + m) ω := by
    simp [S, Finset.sum_filter]
  have hR : (∑ p : (Fin (k + 1) → X) × (Fin (m + 1) → X),
      (if p.1 (Fin.last k) = u then g₁ p.1 * trajWeight Q k p.1 else 0) *
      (if p.2 0 = u then g₂ p.2 * trajWeight Q m p.2 else 0)) =
      ∑ p ∈ T, (g₁ p.1 * trajWeight Q k p.1) * (g₂ p.2 * trajWeight Q m p.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 (Fin.last k) = u <;> by_cases h2 : p.2 0 = u <;> simp [h1, h2]
  rw [hL, hR]
  refine Finset.sum_bij
    (fun ω _ => (fun i : Fin (k + 1) => ω ⟨i.1, by omega⟩,
                 fun j : Fin (m + 1) => ω ⟨k + j.1, by omega⟩))
    ?_ ?_ ?_ ?_
  · intro ω hω
    have hu : ω ⟨k, by omega⟩ = u := (Finset.mem_filter.mp hω).2
    simp [T, Fin.last, hu]
  · intro ω₁ _ ω₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext t
    by_cases ht : t.1 ≤ k
    · have := congrFun h1 ⟨t.1, by omega⟩
      simpa using this
    · have := congrFun h2 ⟨t.1 - k, by omega⟩
      have hidx : k + (t.1 - k) = t.1 := by omega
      simpa [hidx] using this
  · intro p hp
    have hp1 : p.1 (Fin.last k) = u := (Finset.mem_filter.mp hp).2.1
    have hp2 : p.2 0 = u := (Finset.mem_filter.mp hp).2.2
    let ω : Fin (k + m + 1) → X := fun t =>
      if ht : t.1 ≤ k then p.1 ⟨t.1, by omega⟩ else p.2 ⟨t.1 - k, by omega⟩
    refine ⟨ω, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ω]
      simp [← hp1, Fin.last]
    · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · simp only [ω]
        have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
        simp [hi]
      · simp only [ω]
        by_cases hj : j.1 = 0
        · have hj0 : j = 0 := Fin.ext hj
          subst hj0
          simp [hp2, ← hp1, Fin.last]
        · have hnot : ¬ (k + j.1 ≤ k) := by omega
          have hsub : k + j.1 - k = j.1 := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext hsub)
  · intro ω _
    have hprod : trajWeight Q (k + m) ω =
        trajWeight Q k (fun i => ω ⟨i.1, by omega⟩) *
        trajWeight Q m (fun j => ω ⟨k + j.1, by omega⟩) := by
      unfold trajWeight
      rw [Fin.prod_univ_add]
      rfl
    rw [hprod]
    ring

/-- Expanding a valid `k`-step `Q`-trajectory into an alternating walk in `H` of length `2k + 1`. -/
def expandWalk {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L}),
      (∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1) →
      H.Walk (γ 0).1.1 (partner (γ (Fin.last k))).1.1
  | 0, γ, _ =>
      SimpleGraph.Walk.cons (hMH (hpart (γ 0))) SimpleGraph.Walk.nil
  | _ + 1, γ, hvalid =>
      SimpleGraph.Walk.cons (hMH (hpart (γ 0)))
        (SimpleGraph.Walk.cons (hJH (hvalid 0))
          (expandWalk hMH hJH partner hpart (fun t => γ t.succ) (fun t => hvalid t.succ)))

lemma expandWalk_length {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L})
      (hvalid : ∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1),
      (expandWalk hMH hJH partner hpart γ hvalid).length = 2 * k + 1
  | 0, _, _ => rfl
  | k + 1, γ, hvalid => by
      dsimp only [expandWalk]
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
        expandWalk_length hMH hJH partner hpart (fun t => γ t.succ) (fun t => hvalid t.succ)]
      omega

lemma expandWalk_getVert_even {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L})
      (hvalid : ∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1)
      (t : Fin (k + 1)),
      (expandWalk hMH hJH partner hpart γ hvalid).getVert (2 * t.1) = (γ t).1.1
  | 0, γ, _, t => by
      have ht : t = 0 := Fin.ext (by omega)
      subst ht; rfl
  | k + 1, γ, hvalid, t => by
      refine Fin.cases ?_ ?_ t
      · rfl
      · intro s
        dsimp only [expandWalk]
        have hidx : 2 * (s.succ : Fin (k + 2)).1 = (2 * s.1 + 1) + 1 := by simp; omega
        rw [hidx, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
        exact expandWalk_getVert_even hMH hJH partner hpart (fun j => γ j.succ)
          (fun j => hvalid j.succ) s

lemma expandWalk_getVert_odd {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L})
      (hvalid : ∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1)
      (t : Fin (k + 1)),
      (expandWalk hMH hJH partner hpart γ hvalid).getVert (2 * t.1 + 1) = (partner (γ t)).1.1
  | 0, γ, _, t => by
      have ht : t = 0 := Fin.ext (by omega)
      subst ht; rfl
  | k + 1, γ, hvalid, t => by
      refine Fin.cases ?_ ?_ t
      · rfl
      · intro s
        dsimp only [expandWalk]
        have hidx : 2 * (s.succ : Fin (k + 2)).1 + 1 = ((2 * s.1 + 1) + 1) + 1 := by simp; omega
        rw [hidx, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
        exact expandWalk_getVert_odd hMH hJH partner hpart (fun j => γ j.succ)
          (fun j => hvalid j.succ) s

lemma expandWalk_isNonbacktracking {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M P_base J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (hMP : M ≤ P_base) (hdisj : Spec.EdgeDisjoint P_base J)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L})
      (hvalid : ∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1),
      IsNonbacktracking (expandWalk hMH hJH partner hpart γ hvalid)
  | 0, _, _ => IsNonbacktracking.single _
  | k + 1, γ, hvalid => by
      have hne1 : (γ 0).1.1 ≠ (γ (0 : Fin (k + 1)).succ).1.1 := by
        intro heq
        have heqU : (γ 0).1 = (γ (0 : Fin (k + 1)).succ).1 := Subtype.ext heq
        have hM1 : P_base.Adj (partner (γ 0)).1 (γ 0).1 := hMP (hpart (γ 0)).symm
        have hJ1 : J.Adj (partner (γ 0)).1 (γ 0).1 := by
          have h0 := hvalid 0
          have hc0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
          rw [hc0, ← heqU] at h0
          exact h0
        exact hdisj _ _ ⟨hM1, hJ1⟩
      have hne2 : (partner (γ 0)).1.1 ≠ (partner (γ (0 : Fin (k + 1)).succ)).1.1 := by
        intro heq
        have heqU : (partner (γ 0)).1 = (partner (γ (0 : Fin (k + 1)).succ)).1 := Subtype.ext heq
        have hM2 : P_base.Adj (partner (γ 0)).1 (γ (0 : Fin (k + 1)).succ).1 := by
          rw [heqU]
          exact hMP (hpart (γ (0 : Fin (k + 1)).succ)).symm
        have hJ2 : J.Adj (partner (γ 0)).1 (γ (0 : Fin (k + 1)).succ).1 := by
          simpa using hvalid 0
        exact hdisj _ _ ⟨hM2, hJ2⟩
      have ih := expandWalk_isNonbacktracking hMH hJH hMP hdisj partner hpart
        (fun t => γ t.succ) (fun t => hvalid t.succ)
      dsimp only [expandWalk]
      refine IsNonbacktracking.cons_cons _ _ _ hne1 ?_
      cases k with
      | zero =>
        exact IsNonbacktracking.cons_cons _ _ _ hne2 (IsNonbacktracking.single _)
      | succ k' =>
        exact IsNonbacktracking.cons_cons _ _ _ hne2 ih

/-- Expanding a valid `k`-step `Q`-trajectory into an alternating walk in `H` of length `2k`
from `l_{γ 0}` to `l_{γ k}`. -/
def expandWalkEven {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L}),
      (∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1) →
      H.Walk (γ 0).1.1 (γ (Fin.last k)).1.1
  | 0, _, _ => SimpleGraph.Walk.nil
  | _ + 1, γ, hvalid =>
      SimpleGraph.Walk.cons (hMH (hpart (γ 0)))
        (SimpleGraph.Walk.cons (hJH (hvalid 0))
          (expandWalkEven hMH hJH partner hpart (fun t => γ t.succ) (fun t => hvalid t.succ)))

lemma expandWalkEven_length {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L})
      (hvalid : ∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1),
      (expandWalkEven hMH hJH partner hpart γ hvalid).length = 2 * k
  | 0, _, _ => rfl
  | k + 1, γ, hvalid => by
      dsimp only [expandWalkEven]
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
        expandWalkEven_length hMH hJH partner hpart (fun t => γ t.succ) (fun t => hvalid t.succ)]
      omega

lemma expandWalkEven_isNonbacktracking {V : Type} {H : SimpleGraph V} {U : Finset V}
    {M P_base J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (hMP : M ≤ P_base) (hdisj : Spec.EdgeDisjoint P_base J)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1) :
    ∀ {k : ℕ} (γ : Fin (k + 1) → {u : U // u.1 ∈ L})
      (hvalid : ∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1),
      IsNonbacktracking (expandWalkEven hMH hJH partner hpart γ hvalid)
  | 0, _, _ => IsNonbacktracking.nil
  | k + 1, γ, hvalid => by
      have hne1 : (γ 0).1.1 ≠ (γ (0 : Fin (k + 1)).succ).1.1 := by
        intro heq
        have heqU : (γ 0).1 = (γ (0 : Fin (k + 1)).succ).1 := Subtype.ext heq
        have hM1 : P_base.Adj (partner (γ 0)).1 (γ 0).1 := hMP (hpart (γ 0)).symm
        have hJ1 : J.Adj (partner (γ 0)).1 (γ 0).1 := by
          have h0 := hvalid 0
          have hc0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
          rw [hc0, ← heqU] at h0
          exact h0
        exact hdisj _ _ ⟨hM1, hJ1⟩
      have hne2 : (partner (γ 0)).1.1 ≠ (partner (γ (0 : Fin (k + 1)).succ)).1.1 := by
        intro heq
        have heqU : (partner (γ 0)).1 = (partner (γ (0 : Fin (k + 1)).succ)).1 := Subtype.ext heq
        have hM2 : P_base.Adj (partner (γ 0)).1 (γ (0 : Fin (k + 1)).succ).1 := by
          rw [heqU]
          exact hMP (hpart (γ (0 : Fin (k + 1)).succ)).symm
        have hJ2 : J.Adj (partner (γ 0)).1 (γ (0 : Fin (k + 1)).succ).1 := by
          simpa using hvalid 0
        exact hdisj _ _ ⟨hM2, hJ2⟩
      have ih := expandWalkEven_isNonbacktracking hMH hJH hMP hdisj partner hpart
        (fun t => γ t.succ) (fun t => hvalid t.succ)
      dsimp only [expandWalkEven]
      refine IsNonbacktracking.cons_cons _ _ _ hne1 ?_
      cases k with
      | zero => exact IsNonbacktracking.single _
      | succ k' => exact IsNonbacktracking.cons_cons _ _ _ hne2 ih

/-- Lifting a walk `w : H.Walk u v` whose support lies in `B` into `induceFinset H B`. -/
private def liftWalkToBall {V : Type} {H : SimpleGraph V} (B : Finset V) :
    ∀ {u v : V} (w : H.Walk u v) (hB : ∀ z ∈ w.support, z ∈ B),
      (Spec.induceFinset H B).Walk ⟨u, hB u w.start_mem_support⟩ ⟨v, hB v w.end_mem_support⟩
  | _, _, SimpleGraph.Walk.nil, _ => SimpleGraph.Walk.nil
  | _, _, @SimpleGraph.Walk.cons _ _ u w _ hadj q, hB =>
      SimpleGraph.Walk.cons
        (show (Spec.induceFinset H B).Adj ⟨u, hB u (SimpleGraph.Walk.start_mem_support _)⟩
            ⟨w, hB w (List.mem_cons_of_mem u q.start_mem_support)⟩ from hadj)
        (liftWalkToBall B q (fun z hz => hB z (List.mem_cons_of_mem _ hz)))

private lemma liftWalkToBall_support {V : Type} {H : SimpleGraph V} (B : Finset V) :
    ∀ {u v : V} (w : H.Walk u v) (hB : ∀ z ∈ w.support, z ∈ B),
      (liftWalkToBall B w hB).support.map Subtype.val = w.support
  | _, _, SimpleGraph.Walk.nil, _ => rfl
  | _, _, SimpleGraph.Walk.cons _ q, hB => by
      dsimp only [liftWalkToBall]
      rw [SimpleGraph.Walk.support_cons, List.map_cons, SimpleGraph.Walk.support_cons,
        liftWalkToBall_support B q _]

private lemma liftWalkToBall_edges {V : Type} {H : SimpleGraph V} (B : Finset V) :
    ∀ {u v : V} (w : H.Walk u v) (hB : ∀ z ∈ w.support, z ∈ B),
      (liftWalkToBall B w hB).edges.map (Sym2.map Subtype.val) = w.edges
  | _, _, SimpleGraph.Walk.nil, _ => rfl
  | _, _, SimpleGraph.Walk.cons _ q, hB => by
      dsimp only [liftWalkToBall]
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, SimpleGraph.Walk.edges_cons,
        liftWalkToBall_edges B q _]
      rfl

/-- Mapping a walk in `P_base ≤ induceFinset H U` to a walk in `H`. -/
private def embedPBaseWalk {V : Type} {H : SimpleGraph V} {U : Finset V}
    {P_base : SimpleGraph U} (hPH : P_base ≤ Spec.induceFinset H U) :
    ∀ {u v : U}, P_base.Walk u v → H.Walk u.1 v.1
  | _, _, SimpleGraph.Walk.nil => SimpleGraph.Walk.nil
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ hadj q =>
      SimpleGraph.Walk.cons (show H.Adj a.1 b.1 from hPH hadj) (embedPBaseWalk hPH q)

private lemma embedPBaseWalk_support {V : Type} {H : SimpleGraph V} {U : Finset V}
    {P_base : SimpleGraph U} (hPH : P_base ≤ Spec.induceFinset H U) :
    ∀ {u v : U} (p : P_base.Walk u v),
      (embedPBaseWalk hPH p).support = p.support.map Subtype.val
  | _, _, SimpleGraph.Walk.nil => rfl
  | _, _, SimpleGraph.Walk.cons _ q => by
      dsimp only [embedPBaseWalk]
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
        embedPBaseWalk_support hPH q]

private lemma embedPBaseWalk_edges {V : Type} {H : SimpleGraph V} {U : Finset V}
    {P_base : SimpleGraph U} (hPH : P_base ≤ Spec.induceFinset H U) :
    ∀ {u v : U} (p : P_base.Walk u v),
      (embedPBaseWalk hPH p).edges = p.edges.map (Sym2.map Subtype.val)
  | _, _, SimpleGraph.Walk.nil => rfl
  | _, _, SimpleGraph.Walk.cons _ q => by
      dsimp only [embedPBaseWalk]
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
        embedPBaseWalk_edges hPH q]
      rfl

/-- Any valid `≤ ℓ`-step `Q`-trajectory visits states in pairwise distinct `P_base`-components. -/
theorem valid_short_walk_distinct_colors {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V}
    {M P_base J : SimpleGraph U} {L R : Set V}
    (hMP : M ≤ P_base) (hPH : P_base ≤ Spec.induceFinset H U)
    (hJH : J ≤ Spec.induceFinset H U) (hdisj : Spec.EdgeDisjoint P_base J)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1)
    {ℓ : ℕ} (hgirth : Spec.girthGt H (40 * ℓ + 2))
    (hP_int : ∀ (x : V) (u v : U),
      u.1 ∈ Spec.ballFinset H x (20 * ℓ) →
      v.1 ∈ Spec.ballFinset H x (20 * ℓ) →
      P_base.Reachable u v →
      ∀ (p : P_base.Walk u v), p.IsPath →
        ∀ w ∈ p.support, w.1 ∈ Spec.ballFinset H x (20 * ℓ))
    {k : ℕ} (hk : k ≤ ℓ)
    (γ : Fin (k + 1) → {u : U // u.1 ∈ L})
    (hvalid : ∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1)
    {t₁ t₂ : Fin (k + 1)} (hlt : t₁ < t₂) :
    ¬ P_base.Reachable (γ t₁).1 (γ t₂).1 := by
  intro hreach
  let k' : ℕ := t₂.1 - t₁.1 - 1
  have hk'_eq : k' + 1 = t₂.1 - t₁.1 := by omega
  have hk'_le : k' + 1 ≤ ℓ := by omega
  let γ' : Fin (k' + 1 + 1) → {u : U // u.1 ∈ L} := fun s => γ ⟨t₁.1 + s.1, by omega⟩
  have hvalid' : ∀ s : Fin (k' + 1), J.Adj (partner (γ' s.castSucc)).1 (γ' s.succ).1 := by
    intro s
    have h := hvalid ⟨t₁.1 + s.1, by omega⟩
    have h1 : (⟨t₁.1 + s.1, by omega⟩ : Fin k).castSucc = ⟨t₁.1 + s.castSucc.1, by omega⟩ := by
      ext; simp
    have h2 : (⟨t₁.1 + s.1, by omega⟩ : Fin k).succ = ⟨t₁.1 + s.succ.1, by omega⟩ := by
      ext; simp; omega
    simpa only [γ', h1, h2] using h
  have hγ'0 : γ' 0 = γ t₁ := by simp [γ']
  have hγ'last : γ' (Fin.last (k' + 1)) = γ t₂ := by
    simp only [γ', Fin.last]
    congr 1; ext; dsimp; omega
  have hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1 := fun h => hPH (hMP h)
  have hJH' : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1 := fun h => hJH h
  let w_u : H.Walk (γ' 0).1.1 (γ' (Fin.last (k' + 1))).1.1 :=
    expandWalkEven hMH hJH' partner hpart γ' hvalid'
  have hw_nb : IsNonbacktracking w_u :=
    expandWalkEven_isNonbacktracking hMH hJH' hMP hdisj partner hpart γ' hvalid'
  have hw_len : w_u.length = 2 * (k' + 1) :=
    expandWalkEven_length hMH hJH' partner hpart γ' hvalid'
  have hw_u_path : w_u.IsPath :=
    isPath_of_isNonbacktracking_of_high_girth hgirth hw_nb (by omega)
  let B := Spec.ballFinset H (γ' 0).1.1 (20 * ℓ)
  have hB_acyc : (Spec.induceFinset H B).IsAcyclic :=
    induce_ballFinset_isAcyclic (fun u c hc => by have := hgirth u c hc; omega)
  have hw_u_in_B : ∀ z ∈ w_u.support, z ∈ B := by
    intro z hz
    have h1 : (w_u.takeUntil z hz).length ≤ w_u.length :=
      SimpleGraph.Walk.length_takeUntil_le_length w_u hz
    exact mem_ballFinset_of_walk (w_u.takeUntil z hz) (by omega)
  let wB := liftWalkToBall B w_u hw_u_in_B
  have hwB_path : wB.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    exact List.Nodup.of_map Subtype.val
      ((liftWalkToBall_support B w_u hw_u_in_B).symm ▸ hw_u_path.support_nodup)
  obtain ⟨p_raw⟩ := hγ'0 ▸ hγ'last ▸ hreach
  let p : P_base.Walk (γ' 0).1 (γ' (Fin.last (k' + 1))).1 := p_raw.toPath
  have hp_path : p.IsPath := p_raw.toPath.isPath
  let pH : H.Walk (γ' 0).1.1 (γ' (Fin.last (k' + 1))).1.1 := embedPBaseWalk hPH p
  have hpH_path : pH.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, embedPBaseWalk_support]
    exact hp_path.support_nodup.map Subtype.val_injective
  have hpH_in_B : ∀ z ∈ pH.support, z ∈ B := by
    intro z hz
    rw [embedPBaseWalk_support, List.mem_map] at hz
    rcases hz with ⟨a, ha, rfl⟩
    exact hP_int (γ' 0).1.1 (γ' 0).1 (γ' (Fin.last (k' + 1))).1
      (mem_ballFinset_self H _ _) (hw_u_in_B _ w_u.end_mem_support)
      (hγ'0 ▸ hγ'last ▸ hreach) p hp_path a ha
  let pB := liftWalkToBall B pH hpH_in_B
  have hpB_path : pB.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    exact List.Nodup.of_map Subtype.val
      ((liftWalkToBall_support B pH hpH_in_B).symm ▸ hpH_path.support_nodup)
  have hweq : wB = pB := isAcyclic_unique_path hB_acyc hwB_path hpB_path
  have hedges_eq : w_u.edges = pH.edges := by
    rw [← liftWalkToBall_edges B w_u hw_u_in_B, ← liftWalkToBall_edges B pH hpH_in_B]
    exact congrArg (fun x => List.map (Sym2.map Subtype.val) x.edges) hweq
  have hJ_edge_in_w : s((partner (γ' 0)).1.1, (γ' (0 : Fin (k' + 1)).succ).1.1) ∈ w_u.edges := by
    dsimp only [w_u, expandWalkEven, SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  rw [hedges_eq, embedPBaseWalk_edges] at hJ_edge_in_w
  rcases List.mem_map.mp hJ_edge_in_w with ⟨e, he_p, he_eq⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hPxy : P_base.Adj x y := p.edges_subset_edgeSet he_p
    change s(x.1, y.1) = s((partner (γ' 0)).1.1, (γ' (0 : Fin (k' + 1)).succ).1.1) at he_eq
    rw [Sym2.eq_iff] at he_eq
    have hP_adj : P_base.Adj (partner (γ' 0)).1 (γ' (0 : Fin (k' + 1)).succ).1 := by
      rcases he_eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact (Subtype.ext hx) ▸ (Subtype.ext hy) ▸ hPxy
      · exact (Subtype.ext hy) ▸ (Subtype.ext hx) ▸ hPxy.symm
    have hJ_adj : J.Adj (partner (γ' 0)).1 (γ' (0 : Fin (k' + 1)).succ).1 := by
      simpa using hvalid' 0
    exact hdisj _ _ ⟨hP_adj, hJ_adj⟩

/-- Equation `(8.2)` and its persistence for all `t ≥ ℓ`:
both `(Q ^ t) i j` and `(Q.transpose ^ t) i j` are at most `β`. -/
theorem matchingWalk_pow_le_K90 {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V}
    {M P_base J : SimpleGraph U} {L R : Set V}
    (hMP : M ≤ P_base) (hPH : P_base ≤ Spec.induceFinset H U)
    (hJH : J ≤ Spec.induceFinset H U) (hdisj : Spec.EdgeDisjoint P_base J)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1)
    (Q : Matrix {u : U // u.1 ∈ L} {u : U // u.1 ∈ L} ℝ)
    (hQ : IsDoublyStochastic Q)
    (hQ_supp : ∀ i j, Q i j ≠ 0 → J.Adj (partner i).1 j.1)
    {α β : ℝ} (hα : 0 ≤ α) (hQ_le : ∀ i j, Q i j ≤ α)
    {ℓ : ℕ} (hα_pow : α ^ ℓ ≤ β)
    (hgirth : Spec.girthGt H (40 * ℓ + 2)) :
    ∀ (t : ℕ), ℓ ≤ t → ∀ i j : {u : U // u.1 ∈ L},
      (Q ^ t) i j ≤ β ∧ (Q.transpose ^ t) i j ≤ β := by
  have hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1 := fun h => hPH (hMP h)
  have hJH' : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1 := fun h => hJH h
  have hbase : ∀ i j : {u : U // u.1 ∈ L}, (Q ^ ℓ) i j ≤ β := by
    intro i j
    rw [← sum_trajWeight_eq_pow Q ℓ i j]
    let S := Finset.univ.filter (fun ω : Fin (ℓ + 1) → {u : U // u.1 ∈ L} =>
      ω 0 = i ∧ ω (Fin.last ℓ) = j ∧ ∀ s : Fin ℓ, J.Adj (partner (ω s.castSucc)).1 (ω s.succ).1)
    have hsum_eq :
        (∑ ω : Fin (ℓ + 1) → {u : U // u.1 ∈ L},
          if ω 0 = i ∧ ω (Fin.last ℓ) = j then trajWeight Q ℓ ω else 0) =
        ∑ ω ∈ S, trajWeight Q ℓ ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h0 : ω 0 = i ∧ ω (Fin.last ℓ) = j
      · by_cases hv : ∀ s : Fin ℓ, J.Adj (partner (ω s.castSucc)).1 (ω s.succ).1
        · simp [h0, hv]
        · have hne_v : ∃ s : Fin ℓ, ¬ J.Adj (partner (ω s.castSucc)).1 (ω s.succ).1 := by
            push Not at hv; exact hv
          rcases hne_v with ⟨s, hs⟩
          have hq0 : Q (ω s.castSucc) (ω s.succ) = 0 := by
            by_contra hne
            exact hs (hQ_supp _ _ hne)
          have htw0 : trajWeight Q ℓ ω = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ s) hq0
          simp [h0, hv, htw0]
      · simp only [h0, ↓reduceIte]
        split_ifs with h1
        · exact absurd ⟨h1.1, h1.2.1⟩ h0
        · rfl
    rw [hsum_eq]
    have hcard : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun ω₁ h₁ ω₂ h₂ => ?_
      rcases (Finset.mem_filter.mp h₁).2 with ⟨h10, h1l, h1v⟩
      rcases (Finset.mem_filter.mp h₂).2 with ⟨h20, h2l, h2v⟩
      let w₁ : H.Walk i.1.1 (partner j).1.1 :=
        (expandWalk hMH hJH' partner hpart ω₁ h1v).copy (by rw [h10]) (by rw [h1l])
      let w₂ : H.Walk i.1.1 (partner j).1.1 :=
        (expandWalk hMH hJH' partner hpart ω₂ h2v).copy (by rw [h20]) (by rw [h2l])
      have hw₁_nb : IsNonbacktracking w₁ :=
        (expandWalk_isNonbacktracking hMH hJH' hMP hdisj partner hpart ω₁ h1v).copy _ _
      have hw₂_nb : IsNonbacktracking w₂ :=
        (expandWalk_isNonbacktracking hMH hJH' hMP hdisj partner hpart ω₂ h2v).copy _ _
      have hw₁_len : w₁.length ≤ 2 * ℓ + 1 := by
        simp [w₁, expandWalk_length]
      have hw₂_len : w₂.length ≤ 2 * ℓ + 1 := by
        simp [w₂, expandWalk_length]
      have hg2 : ∀ (x : V) (c : H.Walk x x), c.IsCycle → 2 * (2 * ℓ + 1) < c.length :=
        fun x c hc => by have := hgirth x c hc; omega
      have hweq : w₁ = w₂ :=
        unique_nonbacktracking_of_high_girth hg2 hw₁_nb hw₂_nb hw₁_len hw₂_len
      funext s
      have hgv1 : w₁.getVert (2 * s.1) = (ω₁ s).1.1 := by
        simp only [w₁, SimpleGraph.Walk.getVert_copy]
        exact expandWalk_getVert_even hMH hJH' partner hpart ω₁ h1v s
      have hgv2 : w₂.getVert (2 * s.1) = (ω₂ s).1.1 := by
        simp only [w₂, SimpleGraph.Walk.getVert_copy]
        exact expandWalk_getVert_even hMH hJH' partner hpart ω₂ h2v s
      have heq_val : (ω₁ s).1.1 = (ω₂ s).1.1 := by rw [← hgv1, ← hgv2, hweq]
      exact Subtype.ext (Subtype.ext heq_val)
    have hterm : ∀ ω ∈ S, trajWeight Q ℓ ω ≤ α ^ ℓ := by
      intro ω _
      unfold trajWeight
      calc
        ∏ s : Fin ℓ, Q (ω s.castSucc) (ω s.succ)
            ≤ ∏ _s : Fin ℓ, α := Finset.prod_le_prod₀ (fun s _ => hQ.1 _ _) (fun s _ => hQ_le _ _)
        _ = α ^ ℓ := by simp
    calc
      ∑ ω ∈ S, trajWeight Q ℓ ω ≤ ∑ _ω ∈ S, α ^ ℓ := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * α ^ ℓ := by simp
      _ ≤ 1 * α ^ ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hα ℓ)
      _ = α ^ ℓ := one_mul _
      _ ≤ β := hα_pow
  intro t ht i j
  have ht_bound : ∀ a b, (Q ^ t) a b ≤ β := by
    intro a b
    have hsplit : Q ^ t = Q ^ (t - ℓ) * Q ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    rw [hsplit, Matrix.mul_apply]
    have hds := hQ.pow (t - ℓ)
    calc
      ∑ k, (Q ^ (t - ℓ)) a k * (Q ^ ℓ) k b
          ≤ ∑ k, (Q ^ (t - ℓ)) a k * β :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbase k b) (hds.1 a k)
      _ = (∑ k, (Q ^ (t - ℓ)) a k) * β := (Finset.sum_mul _ _ _).symm
      _ = 1 * β := by rw [hds.2.1 a]
      _ = β := one_mul _
  refine ⟨ht_bound i j, ?_⟩
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  exact ht_bound j i

/-- If `(Q ^ s) a b > 0`, then `l_b` is within `H`-distance `2s` of `l_a`, and `r_b` is
within `H`-distance `2s` of `r_a`. -/
lemma pos_Q_pow_ball {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V}
    {M J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1)
    (Q : Matrix {u : U // u.1 ∈ L} {u : U // u.1 ∈ L} ℝ)
    (hQ_nn : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j ≠ 0 → J.Adj (partner i).1 j.1) :
    ∀ (s : ℕ) (a b : {u : U // u.1 ∈ L}),
      0 < (Q ^ s) a b →
        b.1.1 ∈ Spec.ballFinset H a.1.1 (2 * s) ∧
        (partner b).1.1 ∈ Spec.ballFinset H (partner a).1.1 (2 * s)
  | 0, a, b, hpos => by
      rw [pow_zero, Matrix.one_apply] at hpos
      have hab : a = b := by
        by_contra hne
        simp [hne] at hpos
      subst hab
      exact ⟨mem_ballFinset_self H _ _, mem_ballFinset_self H _ _⟩
  | s + 1, a, b, hpos => by
      rw [pow_succ, Matrix.mul_apply] at hpos
      have hterm : ∃ c : {u : U // u.1 ∈ L}, 0 < (Q ^ s) a c * Q c b := by
        by_contra hall
        push Not at hall
        have hle : ∑ c, (Q ^ s) a c * Q c b ≤ 0 := Finset.sum_nonpos fun c _ => hall c
        linarith
      rcases hterm with ⟨c, hc⟩
      have hQs_nn : 0 ≤ (Q ^ s) a c := by
        have : ∀ k x y, 0 ≤ (Q ^ k) x y := by
          intro k
          induction k with
          | zero =>
            intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
          | succ k ih =>
            intro x y; rw [pow_succ, Matrix.mul_apply]
            exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ_nn z y)
        exact this s a c
      have h1 : 0 < (Q ^ s) a c := by
        rcases eq_or_lt_of_le hQs_nn with h0 | hlt
        · rw [← h0, zero_mul] at hc; linarith
        · exact hlt
      have h2 : 0 < Q c b := by
        rcases eq_or_lt_of_le (hQ_nn c b) with h0 | hlt
        · rw [← h0, mul_zero] at hc; linarith
        · exact hlt
      have hJcb : H.Adj (partner c).1.1 b.1.1 := hJH (hQ_supp c b (ne_of_gt h2))
      have hMc : H.Adj c.1.1 (partner c).1.1 := hMH (hpart c)
      have hMb : H.Adj b.1.1 (partner b).1.1 := hMH (hpart b)
      obtain ⟨hbL, hbR⟩ := pos_Q_pow_ball hMH hJH partner hpart Q hQ_nn hQ_supp s a c h1
      rw [mem_ballFinset_iff] at hbL hbR
      obtain ⟨pL, _, hpL⟩ := hbL.1.exists_path_of_dist
      obtain ⟨pR, _, hpR⟩ := hbR.1.exists_path_of_dist
      let wL := pL.append (SimpleGraph.Walk.cons hMc (SimpleGraph.Walk.cons hJcb SimpleGraph.Walk.nil))
      let wR := pR.append (SimpleGraph.Walk.cons hJcb (SimpleGraph.Walk.cons hMb SimpleGraph.Walk.nil))
      refine ⟨mem_ballFinset_of_walk wL ?_, mem_ballFinset_of_walk wR ?_⟩
      · simp only [wL, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        omega
      · simp only [wR, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        omega

/-- Helper: if `x` is adjacent to `l_a` and `0 < (Q ^ s) a i` with `s ≤ ℓ` (`1 ≤ ℓ`), then
every vertex `u` on `i`'s base path lies in `DSet H P_base ℓ x`, and any state `v` with
`0 < (Q ^ ℓ) v w` or `0 < (Q ^ ℓ) w v` (for `w` on `i`'s base path) has `l_v ∈ DSet H P_base ℓ x`. -/
lemma DSet_mem_of_near_start {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V}
    {M P_base J : SimpleGraph U} {L R : Set V}
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1)
    (Q : Matrix {u : U // u.1 ∈ L} {u : U // u.1 ∈ L} ℝ)
    (hQ_nn : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j ≠ 0 → J.Adj (partner i).1 j.1)
    {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : s ≤ ℓ)
    {x : V} {a i w v : {u : U // u.1 ∈ L}}
    (hxa : H.Adj x a.1.1) (hpos : 0 < (Q ^ s) a i)
    (hcol : P_base.Reachable i.1 w.1)
    (hstep : v = w ∨ 0 < (Q ^ ℓ) v w ∨ 0 < (Q ^ ℓ) w v) :
    v.1.1 ∈ DSet H P_base ℓ x := by
  have hball_ai := (pos_Q_pow_ball hMH hJH partner hpart Q hQ_nn hQ_supp s a i hpos).1
  rw [mem_ballFinset_iff] at hball_ai
  obtain ⟨p, _, hp⟩ := hball_ai.1.exists_path_of_dist
  have hxi : i.1.1 ∈ Spec.ballFinset H x (3 * ℓ) :=
    mem_ballFinset_of_walk (SimpleGraph.Walk.cons hxa p) (by simp only [SimpleGraph.Walk.length_cons]; omega)
  have hiw : w.1.1 ∈ jumpSet P_base i.1.1 := mem_jumpSet_of_reachable P_base hcol
  have hwv : v.1.1 ∈ Spec.ballFinset H w.1.1 (3 * ℓ) := by
    rcases hstep with rfl | hfwd | hrev
    · exact mem_ballFinset_self H _ _
    · have h := (pos_Q_pow_ball hMH hJH partner hpart Q hQ_nn hQ_supp ℓ v w hfwd).1
      exact mem_ballFinset_mono ((mem_ballFinset_symm H).mp h) (by omega)
    · have h := (pos_Q_pow_ball hMH hJH partner hpart Q hQ_nn hQ_supp ℓ w v hrev).1
      exact mem_ballFinset_mono h (by omega)
  exact (mem_DSet_iff H P_base ℓ x v.1.1).mpr ⟨i.1.1, w.1.1, hxi, hiw, hwv⟩

/-- Reverse-end analogue of `DSet_mem_of_near_start` for a left end `y` adjacent to `r_b`. -/
lemma DSet_mem_of_near_end {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V}
    {M P_base J : SimpleGraph U} {L R : Set V}
    (hMP : M ≤ P_base)
    (hMH : ∀ {a b : U}, M.Adj a b → H.Adj a.1 b.1)
    (hJH : ∀ {a b : U}, J.Adj a b → H.Adj a.1 b.1)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1)
    (Q : Matrix {u : U // u.1 ∈ L} {u : U // u.1 ∈ L} ℝ)
    (hQ_nn : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j ≠ 0 → J.Adj (partner i).1 j.1)
    {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : s ≤ ℓ)
    {y : V} {b i w v : {u : U // u.1 ∈ L}}
    (hyb : H.Adj y (partner b).1.1) (hpos : 0 < (Q ^ s) i b)
    (hcol : P_base.Reachable i.1 w.1)
    (hstep : v = w ∨ 0 < (Q ^ ℓ) v w ∨ 0 < (Q ^ ℓ) w v) :
    v.1.1 ∈ DSet H P_base ℓ y := by
  have hball_ib := (pos_Q_pow_ball hMH hJH partner hpart Q hQ_nn hQ_supp s i b hpos).2
  have hball_bi := (mem_ballFinset_symm H).mp hball_ib
  rw [mem_ballFinset_iff] at hball_bi
  obtain ⟨p, _, hp⟩ := hball_bi.1.exists_path_of_dist
  have hyi : (partner i).1.1 ∈ Spec.ballFinset H y (3 * ℓ) :=
    mem_ballFinset_of_walk (SimpleGraph.Walk.cons hyb p) (by simp only [SimpleGraph.Walk.length_cons]; omega)
  have hri_w : P_base.Reachable (partner i).1 w.1 :=
    (hMP (hpart i)).symm.reachable.trans hcol
  have hiw : w.1.1 ∈ jumpSet P_base (partner i).1.1 := mem_jumpSet_of_reachable P_base hri_w
  have hwv : v.1.1 ∈ Spec.ballFinset H w.1.1 (3 * ℓ) := by
    rcases hstep with rfl | hfwd | hrev
    · exact mem_ballFinset_self H _ _
    · have h := (pos_Q_pow_ball hMH hJH partner hpart Q hQ_nn hQ_supp ℓ v w hfwd).1
      exact mem_ballFinset_mono ((mem_ballFinset_symm H).mp h) (by omega)
    · have h := (pos_Q_pow_ball hMH hJH partner hpart Q hQ_nn hQ_supp ℓ w v hrev).1
      exact mem_ballFinset_mono h (by omega)
  exact (mem_DSet_iff H P_base ℓ y v.1.1).mpr ⟨(partner i).1.1, w.1.1, hyi, hiw, hwv⟩

end MatchingWalk

end Conjectures.Erdos.P585
