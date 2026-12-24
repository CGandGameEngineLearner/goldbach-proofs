import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.GraphConstruct

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: the component count (Lemma 3.1 of Luo–Wu)

Fix a vertex set `S` and a graph `H` on `V W` that has the path structure of `G`
(`PathLike W H`: no hub–hub edges, and the path edges of `G`). The hub edges of `H` are
arbitrary, so the results hold for `G` itself and for every `G - e` with `e` a hub edge
(`pathLike_graphOf`, `pathLike_deleteEdges_hub`).

Notation of Section 3 (per path `k`, positions `0, …, len W k + 1`):

* `delAt W S k b` : position `b` is deleted (`R_P = Rset W S k`);
* `hP` : deleted endpoints; `jP` : path edges with both ends deleted;
* a *segment* is a maximal run of surviving positions; it is represented by its first position,
  `IsStart W S k s`; `InRun W S k s a` says that `a` lies in the segment that starts at `s`;
* `Attached W S H k s` : the segment has an `H`-neighbour among the surviving hubs;
* `dP`, `fP` : attached and free segments; `aP = hP + jP + dP`;
* `Lset`, `Zset` : surviving hubs in `Y` and in `X` (so `ℓ = (Lset W S).card`,
  `z = (Zset W S).card`);
* `ball W S H` : the number of components of `H - S` that contain a surviving hub (`b_all`).

Main results:

* `hjdf` : `h_P + j_P + d_P + f_P = 1 + |R_P|` (so `a(P) = 1 + |R_P| - f_P`, `aP_eq`);
* `card_cc` : `c(H - S) = b_all + ∑_P f_P`;
* `lemma_3_1` : `c(H - S) + ∑_P a(P) = |S| + ℓ + z + b_all`, and `lemma_3_1_int`:
  `c(H - S) - |S| = ℓ + z + b_all - ∑_P a(P)` in `ℤ`.

Segment tools for Lemmas 3.2–3.5: `exists_start`, `start_unique`, `inRun_refl`,
`reach_inRun`, `attached_of_adj`, `closed_free`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset

noncomputable section

variable {P : Params} (W : WordFamily P)

/-! ### Graphs with the path structure of `G` -/

/-- `H` has no hub–hub edges and exactly the path edges of `G`; its hub edges are arbitrary. -/
structure PathLike (H : SimpleGraph (V W)) : Prop where
  hub_hub : ∀ t t' : P.T, ¬ H.Adj (.inl t) (.inl t')
  path_path : ∀ v w : PV W, H.Adj (.inr v) (.inr w) ↔ PathAdj W v w

theorem pathLike_graphOf : PathLike W (graphOf W) := ⟨fun _ _ h => h, fun _ _ => Iff.rfl⟩

theorem PathLike.deleteEdges {W : WordFamily P} {H : SimpleGraph (V W)} (hH : PathLike W H)
    (F : Set (Sym2 (V W))) (hF : ∀ v w : PV W, s(Sum.inr v, Sum.inr w) ∉ F) :
    PathLike W (H.deleteEdges F) where
  hub_hub t t' h := hH.hub_hub t t' (SimpleGraph.deleteEdges_adj.mp h).1
  path_path v w := by
    rw [SimpleGraph.deleteEdges_adj, hH.path_path]
    exact ⟨fun h => h.1, fun h => ⟨h, hF v w⟩⟩

/-- `G - e` for a hub edge `e`. -/
theorem pathLike_deleteEdges_hub (t : P.T) (v : PV W) :
    PathLike W ((graphOf W).deleteEdges {s(Sum.inl t, Sum.inr v)}) :=
  (pathLike_graphOf W).deleteEdges _ fun v' w' h => by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> exact Sum.inr_ne_inl h

/-! ### Per-path data -/

section Count

variable (S : Set (V W))

/-- Position `b` of the path `k` is a vertex of `S`. -/
def delAt (k : P.PathIdx) (b : ℕ) : Prop :=
  ∃ hb : b < len W k + 2, (Sum.inr ⟨k, ⟨b, hb⟩⟩ : V W) ∈ S

theorem delAt_iff {k : P.PathIdx} {a : Fin (len W k + 2)} :
    delAt W S k a.val ↔ (Sum.inr ⟨k, a⟩ : V W) ∈ S :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.isLt, h⟩⟩

theorem lt_of_delAt {k : P.PathIdx} {b : ℕ} (h : delAt W S k b) : b < len W k + 2 := h.1

open Classical in
/-- `R_P`: the deleted positions of the path `k`. -/
def Rset (k : P.PathIdx) : Finset (Fin (len W k + 2)) :=
  univ.filter fun a => (Sum.inr ⟨k, a⟩ : V W) ∈ S

open Classical in
/-- `h_P`: the number of deleted endpoints. -/
def hP (k : P.PathIdx) : ℕ :=
  (if delAt W S k 0 then 1 else 0) + (if delAt W S k (len W k + 1) then 1 else 0)

open Classical in
/-- `j_P`: the number of path edges with both ends deleted (indexed by their first end). -/
def jP (k : P.PathIdx) : ℕ :=
  (univ.filter fun a : Fin (len W k + 2) => delAt W S k a.val ∧ delAt W S k (a.val + 1)).card

/-- `s` is the first position of a segment. -/
abbrev IsStart (k : P.PathIdx) (s : Fin (len W k + 2)) : Prop :=
  ¬ delAt W S k s.val ∧ (s.val = 0 ∨ delAt W S k (s.val - 1))

/-- `a` lies in the segment that starts at `s`. -/
def InRun (k : P.PathIdx) (s a : Fin (len W k + 2)) : Prop :=
  s.val ≤ a.val ∧ ∀ b : ℕ, s.val ≤ b → b ≤ a.val → ¬ delAt W S k b

variable (H : SimpleGraph (V W))

/-- The segment starting at `s` has an `H`-neighbour among the surviving hubs. -/
def Attached (k : P.PathIdx) (s : Fin (len W k + 2)) : Prop :=
  ∃ a, InRun W S k s a ∧ ∃ t : P.T, (Sum.inl t : V W) ∉ S ∧ H.Adj (Sum.inr ⟨k, a⟩) (Sum.inl t)

open Classical in
/-- `d_P`: attached segments. -/
def dP (k : P.PathIdx) : ℕ := (univ.filter fun s => IsStart W S k s ∧ Attached W S H k s).card

open Classical in
/-- `f_P`: free segments. -/
def fP (k : P.PathIdx) : ℕ := (univ.filter fun s => IsStart W S k s ∧ ¬ Attached W S H k s).card

/-- `a(P) = h_P + j_P + d_P`. -/
def aP (k : P.PathIdx) : ℕ := hP W S k + jP W S k + dP W S H k

open Classical in
/-- `L = U ∩ Y`: surviving letters. -/
def Lset : Finset P.Y := univ.filter fun y => (Sum.inl (Sum.inr y) : V W) ∉ S

open Classical in
/-- `Z = U ∩ X`: surviving hubs of the first kind. -/
def Zset : Finset P.X := univ.filter fun x => (Sum.inl (Sum.inl x) : V W) ∉ S

/-- The components of `H - S` that contain a surviving hub. -/
def hubComps : Set (H.induce Sᶜ).ConnectedComponent :=
  {c | ∃ u : ↥Sᶜ, (∃ t : P.T, u.1 = Sum.inl t) ∧ (H.induce Sᶜ).connectedComponentMk u = c}

/-- `b_all`: the number of parts of `U` (components of `H - S` meeting `U`). -/
def ball : ℕ := (hubComps W S H).ncard

/-! ### The path identity `h_P + j_P + d_P + f_P = 1 + |R_P|` -/

open Classical in
theorem path_count_aux (D : ℕ → Prop) : ∀ M : ℕ,
    ∑ b ∈ range (M + 1), (if D b ∧ D (b + 1) then 1 else 0) +
    ∑ b ∈ range (M + 1), (if ¬ D b ∧ (b = 0 ∨ D (b - 1)) then 1 else 0) +
    (if D 0 then 1 else 0) + (if D M ∧ ¬ D (M + 1) then 1 else 0) =
    1 + ∑ b ∈ range (M + 1), (if D b then 1 else 0)
  | 0 => by
    simp only [zero_add, sum_range_one]
    by_cases h0 : D 0 <;> by_cases h1 : D 1 <;> simp [h0, h1]
  | M + 1 => by
    have ih := path_count_aux D M
    rw [sum_range_succ (n := M + 1), sum_range_succ (n := M + 1), sum_range_succ (n := M + 1)]
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, false_or]
    by_cases h1 : D M <;> by_cases h2 : D (M + 1) <;> by_cases h3 : D (M + 1 + 1) <;>
      simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false,
        ↓reduceIte] at ih ⊢ <;> omega

open Classical in
theorem path_count (M : ℕ) (D : ℕ → Prop) (hD : ∀ b, D b → b < M + 2) :
    (if D 0 then 1 else 0) + (if D (M + 1) then 1 else 0) +
    ∑ b ∈ range (M + 2), (if D b ∧ D (b + 1) then 1 else 0) +
    ∑ b ∈ range (M + 2), (if ¬ D b ∧ (b = 0 ∨ D (b - 1)) then 1 else 0) =
    1 + ∑ b ∈ range (M + 2), (if D b then 1 else 0) := by
  have h := path_count_aux D (M + 1)
  have h2 : ¬ D (M + 1 + 1) := fun h' => absurd (hD _ h') (by omega)
  simp only [h2, not_false_eq_true, and_true] at h
  rw [show M + 1 + 1 = M + 2 from rfl] at h
  omega

open Classical in
/-- **Forest count on one path**: `h_P + j_P + d_P + f_P = 1 + |R_P|`. -/
theorem hjdf (k : P.PathIdx) :
    hP W S k + jP W S k + dP W S H k + fP W S H k = 1 + (Rset W S k).card := by
  have hdf : dP W S H k + fP W S H k =
      ∑ a : Fin (len W k + 2), if IsStart W S k a then 1 else 0 := by
    simp only [dP, fP, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : IsStart W S k a <;> by_cases h2 : Attached W S H k a <;> simp [h1, h2]
  have hR : (Rset W S k).card =
      ∑ a : Fin (len W k + 2), if delAt W S k a.val then 1 else 0 := by
    simp only [Rset, card_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : (Sum.inr ⟨k, a⟩ : V W) ∈ S <;> simp [h, delAt_iff]
  have hj : jP W S k =
      ∑ a : Fin (len W k + 2), if delAt W S k a.val ∧ delAt W S k (a.val + 1) then 1 else 0 := by
    simp only [jP, card_filter]
  have e1 := Fin.sum_univ_eq_sum_range (fun b => if delAt W S k b then 1 else 0) (len W k + 2)
  have e2 := Fin.sum_univ_eq_sum_range
    (fun b => if delAt W S k b ∧ delAt W S k (b + 1) then 1 else 0) (len W k + 2)
  have e3 := Fin.sum_univ_eq_sum_range
    (fun b => if ¬ delAt W S k b ∧ (b = 0 ∨ delAt W S k (b - 1)) then 1 else 0) (len W k + 2)
  have := path_count (len W k) (delAt W S k) (fun b hb => lt_of_delAt W S hb)
  have e3' : (∑ a : Fin (len W k + 2), if IsStart W S k a then 1 else 0) =
      ∑ b ∈ range (len W k + 2), if ¬ delAt W S k b ∧ (b = 0 ∨ delAt W S k (b - 1)) then 1 else 0 :=
    e3
  rw [e1] at hR
  rw [e2] at hj
  rw [e3'] at hdf
  unfold hP
  omega

theorem aP_add_fP (k : P.PathIdx) : aP W S H k + fP W S H k = 1 + (Rset W S k).card := by
  have := hjdf W S H k
  unfold aP
  omega

/-- The paper's definition `a(P) = 1 + |R_P| - f_P`. -/
theorem aP_eq (k : P.PathIdx) : aP W S H k = 1 + (Rset W S k).card - fP W S H k := by
  have := aP_add_fP W S H k
  omega

/-! ### Segments -/

theorem notMem_of_isStart {k : P.PathIdx} {s : Fin (len W k + 2)} (h : IsStart W S k s) :
    (Sum.inr ⟨k, s⟩ : V W) ∉ S :=
  fun h' => h.1 ((delAt_iff W S).mpr h')

theorem notMem_of_inRun {k : P.PathIdx} {s a b : Fin (len W k + 2)} (h : InRun W S k s a)
    (h1 : s.val ≤ b.val) (h2 : b.val ≤ a.val) : (Sum.inr ⟨k, b⟩ : V W) ∉ S :=
  fun h' => h.2 b.val h1 h2 ((delAt_iff W S).mpr h')

theorem inRun_refl {k : P.PathIdx} {s : Fin (len W k + 2)} (h : IsStart W S k s) :
    InRun W S k s s :=
  ⟨le_rfl, fun b h1 h2 => by
    obtain rfl : b = s.val := by omega
    exact h.1⟩

open Classical in
/-- Every surviving path vertex lies in a segment. -/
theorem exists_start {k : P.PathIdx} {a : Fin (len W k + 2)} (ha : (Sum.inr ⟨k, a⟩ : V W) ∉ S) :
    ∃ s, IsStart W S k s ∧ InRun W S k s a := by
  have hex : ∃ b, b ≤ a.val ∧ ∀ c, b ≤ c → c ≤ a.val → ¬ delAt W S k c :=
    ⟨a.val, le_rfl, fun c h1 h2 => by
      obtain rfl : c = a.val := by omega
      exact fun h => ha ((delAt_iff W S).mp h)⟩
  have hb := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, by omega⟩, ⟨hb.2 _ le_rfl hb.1, ?_⟩, ⟨hb.1, hb.2⟩⟩
  by_contra hcon
  have h0 : Nat.find hex ≠ 0 := fun h => hcon (Or.inl h)
  have h1 : ¬ delAt W S k (Nat.find hex - 1) := fun h => hcon (Or.inr h)
  refine Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    ⟨by omega, fun c hc1 hc2 => ?_⟩
  rcases Nat.lt_or_ge c (Nat.find hex) with hc | hc
  · obtain rfl : c = Nat.find hex - 1 := by omega
    exact h1
  · exact hb.2 c hc hc2

/-- A position lies in at most one segment. -/
theorem start_unique {k : P.PathIdx} {s s' a : Fin (len W k + 2)} (hs : IsStart W S k s)
    (hs' : IsStart W S k s') (h : InRun W S k s a) (h' : InRun W S k s' a) : s = s' := by
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases hs'.2 with h0 | hd
    · omega
    · exact h.2 _ (by omega) (by have := h'.1; omega) hd
  · rcases hs.2 with h0 | hd
    · omega
    · exact h'.2 _ (by omega) (by have := h.1; omega) hd

/-- The vertices of a segment lie in one component of `H - S`. -/
theorem reach_inRun (hH : PathLike W H) {k : P.PathIdx} {s a : Fin (len W k + 2)}
    (h : InRun W S k s a) :
    (H.induce Sᶜ).Reachable ⟨Sum.inr ⟨k, s⟩, notMem_of_inRun W S h le_rfl h.1⟩
      ⟨Sum.inr ⟨k, a⟩, notMem_of_inRun W S h h.1 le_rfl⟩ :=
  reach_within W H S k (lo := s.val) (hi := a.val)
    (fun b hb h1 h2 h' => h.2 b h1 h2 ⟨hb, h'⟩)
    (fun _ _ _ _ => (hH.path_path _ _).mpr ⟨rfl, Or.inl rfl⟩) le_rfl h.1 h.1 le_rfl

theorem attached_of_adj {k : P.PathIdx} {s a : Fin (len W k + 2)} (h : InRun W S k s a)
    {t : P.T} (ht : (Sum.inl t : V W) ∉ S) (hadj : H.Adj (Sum.inr ⟨k, a⟩) (Sum.inl t)) :
    Attached W S H k s :=
  ⟨a, h, t, ht, hadj⟩

/-- A free segment is closed in `H - S`: everything reachable from it stays in it. -/
theorem closed_free (hH : PathLike W H) {k : P.PathIdx} {s : Fin (len W k + 2)}
    (hs : IsStart W S k s) (hfree : ¬ Attached W S H k s) {u u' : ↥Sᶜ}
    (hr : (H.induce Sᶜ).Reachable u u') :
    (∃ a, u.1 = Sum.inr ⟨k, a⟩ ∧ InRun W S k s a) →
      ∃ a, u'.1 = Sum.inr ⟨k, a⟩ ∧ InRun W S k s a := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact id
  | @cons x y z hadj _ ih =>
    rintro ⟨a, hu, ha⟩
    apply ih
    obtain ⟨y1, hy⟩ := y
    obtain ⟨x1, hx⟩ := x
    change x1 = Sum.inr ⟨k, a⟩ at hu
    subst hu
    change H.Adj (Sum.inr ⟨k, a⟩) y1 at hadj
    rcases y1 with t | ⟨k', b⟩
    · exact (hfree ⟨a, ha, t, hy, hadj⟩).elim
    · obtain ⟨hk, hb⟩ := (hH.path_path _ _).mp hadj
      change k = k' at hk
      subst hk
      change a.val + 1 = b.val ∨ b.val + 1 = a.val at hb
      have hbS : ¬ delAt W S k b.val := fun h => hy ((delAt_iff W S).mp h)
      refine ⟨b, rfl, ?_⟩
      rcases hb with hb | hb
      · refine ⟨by have := ha.1; omega, fun c h1 h2 => ?_⟩
        rcases Nat.lt_or_ge c b.val with hc | hc
        · exact ha.2 c h1 (by omega)
        · obtain rfl : c = b.val := by omega
          exact hbS
      · by_cases hsb : s.val ≤ b.val
        · exact ⟨hsb, fun c h1 h2 => ha.2 c h1 (by omega)⟩
        · exfalso
          have hsa : s.val = a.val := by have := ha.1; omega
          rcases hs.2 with h0 | hd
          · omega
          · exact hbS (by rw [show b.val = s.val - 1 by omega]; exact hd)

/-! ### `c(H - S) = b_all + ∑ f_P` -/

open Classical in
theorem card_cc (hH : PathLike W H) :
    Nat.card (H.induce Sᶜ).ConnectedComponent = ball W S H + ∑ k, fP W S H k := by
  rw [← Set.ncard_add_ncard_compl (hubComps W S H), ball]
  congr 1
  have hsum : ∑ k, fP W S H k =
      (univ.filter fun v : PV W => IsStart W S v.1 v.2 ∧ ¬ Attached W S H v.1 v.2).card := by
    rw [card_filter, Fintype.sum_sigma]
    simp only [fP, card_filter]
  rw [hsum, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun v hv => (H.induce Sᶜ).connectedComponentMk
      ⟨Sum.inr v, notMem_of_isStart W S (mem_filter.mp (mem_coe.mp hv)).2.1⟩) ?_ ?_ ?_
  · intro v hv hmem
    obtain ⟨u, ⟨t, ht⟩, hu⟩ := hmem
    have hv' := mem_filter.mp (mem_coe.mp hv)
    have hr := (SimpleGraph.ConnectedComponent.exact hu).symm
    obtain ⟨a, ha, -⟩ := closed_free W S H hH hv'.2.1 hv'.2.2 hr
      ⟨v.2, rfl, inRun_refl W S hv'.2.1⟩
    rw [ht] at ha
    exact Sum.inl_ne_inr ha
  · intro v v' hv hv' heq
    have hv1 := mem_filter.mp (mem_coe.mp hv)
    have hv2 := mem_filter.mp (mem_coe.mp hv')
    have hr := SimpleGraph.ConnectedComponent.exact heq
    obtain ⟨a, ha, hrun⟩ := closed_free W S H hH hv1.2.1 hv1.2.2 hr
      ⟨v.2, rfl, inRun_refl W S hv1.2.1⟩
    have hv'eq : v' = ⟨v.1, a⟩ := Sum.inr_injective ha
    subst hv'eq
    have : a = v.2 := start_unique W S hv2.2.1 hv1.2.1 (inRun_refl W S hv2.2.1) hrun
    subst this
    rfl
  · intro c hc
    revert hc
    refine SimpleGraph.ConnectedComponent.ind (fun u hc => ?_) c
    obtain ⟨x, hx⟩ := u
    rcases x with t | ⟨k, a⟩
    · exact (hc ⟨⟨Sum.inl t, hx⟩, ⟨t, rfl⟩, rfl⟩).elim
    · obtain ⟨s, hs, hrun⟩ := exists_start W S (a := a) hx
      have hfree : ¬ Attached W S H k s := by
        rintro ⟨a', hrun', t, ht, hadj⟩
        apply hc
        refine ⟨⟨Sum.inl t, ht⟩, ⟨t, rfl⟩, ?_⟩
        have hadj' : (H.induce Sᶜ).Adj ⟨Sum.inr ⟨k, a'⟩, notMem_of_inRun W S hrun' hrun'.1 le_rfl⟩
            ⟨Sum.inl t, ht⟩ := hadj
        exact SimpleGraph.ConnectedComponent.sound
          (((SimpleGraph.Adj.reachable hadj').symm.trans (reach_inRun W S H hH hrun').symm).trans
            (reach_inRun W S H hH hrun))
      exact ⟨⟨k, s⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hs, hfree⟩),
        SimpleGraph.ConnectedComponent.sound (reach_inRun W S H hH hrun)⟩

/-! ### Lemma 3.1 -/

open Classical in
theorem ncard_split :
    S.ncard + (Lset W S).card + (Zset W S).card = P.t + ∑ k, (Rset W S k).card := by
  have hS : S.ncard = ∑ v : V W, if v ∈ S then 1 else 0 := by
    have : ((univ.filter (· ∈ S) : Finset (V W)) : Set (V W)) = S := by
      ext v
      simp
    conv_lhs => rw [← this]
    rw [Set.ncard_coe_finset, card_filter]
  have hR : ∑ k, (Rset W S k).card =
      ∑ v : PV W, if (Sum.inr v : V W) ∈ S then 1 else 0 := by
    rw [Fintype.sum_sigma]
    simp only [Rset, card_filter]
  have hL : (Lset W S).card + ∑ y : P.Y, (if (Sum.inl (Sum.inr y) : V W) ∈ S then 1 else 0) =
      P.m := by
    rw [← P.card_Y, Fintype.card_eq_sum_ones, Lset, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : (Sum.inl (Sum.inr y) : V W) ∈ S <;> simp [h]
  have hZ : (Zset W S).card + ∑ x : P.X, (if (Sum.inl (Sum.inl x) : V W) ∈ S then 1 else 0) =
      P.n := by
    rw [← P.card_X, Fintype.card_eq_sum_ones, Zset, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : (Sum.inl (Sum.inl x) : V W) ∈ S <;> simp [h]
  rw [hS, hR, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have := P.n_add_m
  omega

/-- **Lemma 3.1** (ℕ form): `c(H - S) + ∑_P a(P) = |S| + ℓ + z + b_all`. -/
theorem lemma_3_1 (hH : PathLike W H) :
    Nat.card (H.induce Sᶜ).ConnectedComponent + ∑ k, aP W S H k =
      S.ncard + (Lset W S).card + (Zset W S).card + ball W S H := by
  have hB := card_cc W S H hH
  have hA : ∑ k, (aP W S H k + fP W S H k) = P.t + ∑ k, (Rset W S k).card := by
    rw [← P.card_PathIdx, Fintype.card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => aP_add_fP W S H k
  have hS := ncard_split W S
  rw [sum_add_distrib] at hA
  omega

/-- **Lemma 3.1** (ℤ form): `c(H - S) - |S| = ℓ + z + b_all - ∑_P a(P)`. -/
theorem lemma_3_1_int (hH : PathLike W H) :
    (Nat.card (H.induce Sᶜ).ConnectedComponent : ℤ) - S.ncard =
      (Lset W S).card + (Zset W S).card + ball W S H - ∑ k, (aP W S H k : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (lemma_3_1 W S H hH)
  push_cast at h
  linarith

end Count

end

end Conjectures.Mathoverflow.KriesellDegreeTwo
