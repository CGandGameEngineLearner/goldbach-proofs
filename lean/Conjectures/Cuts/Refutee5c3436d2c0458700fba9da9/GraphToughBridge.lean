import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.GraphCount
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.GraphTough

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: `G` is `1`-tough (Proposition 3.4 of Luo–Wu)

This file joins the component count of `GraphCount` (Lemma 3.1) to the inequality of
`GraphTough` (Proposition 3.4).

Fix a vertex set `S` of `G = graphOf W`.  Each path `k` of `G` gives the cut path `cp W S k`:
its hub neighbourhoods are the `HubAdj` neighbourhoods, and its deleted vertices are `Rset W S k`.
The surviving hubs are `hubU W S`, and `part W S t` is the component of `G - S` that contains
the surviving hub `t`.

* `aP_cut` : the number `a(P)` of `GraphCount` is the number `a(P)` of the cut path;
* `ordinaryShape`, `specialShape`, `segCoherent` : the hypotheses of `tough_ineq`;
* `ball_eq` : `b_all` is the number of parts of the surviving hubs;
* `tough_graphOf` : `G` is `1`-tough.

In the exceptional case of `tough_ineq` all hubs survive, so every segment is attached, and
`c(G - S) = b_all ≤ 1`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset Classical

noncomputable section

variable {P : Params}

namespace GraphToughBridge

/-- The hub of a letter (a junk hub for a value outside `Y`). -/
def hubY (P : Params) (y : ZMod P.q) : P.T :=
  if h : y ∈ P.Yset then .inr ⟨y, h⟩ else .inl (0, 0)

theorem hubY_eq (P : Params) {y : ZMod P.q} (h : y ∈ P.Yset) : hubY P y = .inr ⟨y, h⟩ :=
  by simp [hubY, h]

variable (W : WordFamily P) (S : Set (V W))

/-- The cut path of the path `k`. -/
def cp (k : P.PathIdx) : CutPath P.T where
  len := len W k
  nb a := univ.filter fun t => HubAdj W t ⟨k, a⟩
  cut := Rset W S k

/-- The surviving hubs. -/
def hubU : Finset P.T := univ.filter fun t => (Sum.inl t : V W) ∉ S

/-- The component of `G - S` that contains a surviving hub. -/
def part (t : P.T) : Option ((graphOf W).induce Sᶜ).ConnectedComponent :=
  if h : (Sum.inl t : V W) ∈ Sᶜ then some (((graphOf W).induce Sᶜ).connectedComponentMk ⟨_, h⟩)
  else none

theorem part_eq {t : P.T} (h : (Sum.inl t : V W) ∉ S) :
    part W S t = some (((graphOf W).induce Sᶜ).connectedComponentMk ⟨Sum.inl t, h⟩) :=
  by simp [part, h]

/-- The surviving letters, as a subset of `Y`. -/
def Lfin : Finset (ZMod P.q) := (Lset W S).map (Function.Embedding.subtype _)

theorem mem_Lfin {y : ZMod P.q} :
    y ∈ Lfin W S ↔ ∃ h : y ∈ P.Yset, (Sum.inl (Sum.inr ⟨y, h⟩) : V W) ∉ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_map.mp h
    exact ⟨a.2, (mem_filter.mp ha).2⟩
  · rintro ⟨h, hS⟩
    exact mem_map.mpr ⟨⟨y, h⟩, mem_filter.mpr ⟨mem_univ _, hS⟩, rfl⟩

theorem card_Lfin : (Lfin W S).card = (Lset W S).card := card_map _

theorem Lfin_subset : Lfin W S ⊆ P.Yset := fun _ hy => ((mem_Lfin W S).mp hy).1

theorem hubY_mem_U : ∀ y ∈ Lfin W S, hubY P y ∈ hubU W S := by
  intro y hy
  obtain ⟨h, hS⟩ := (mem_Lfin W S).mp hy
  rw [hubY_eq P h]
  exact mem_filter.mpr ⟨mem_univ _, hS⟩

theorem inl_mem_U : ∀ x ∈ Zset W S, (Sum.inl x : P.T) ∈ hubU W S :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

/-! ### `a(P)` of the graph is `a(P)` of the cut path -/

/-- Two filters of `univ` by equivalent predicates have the same size, whatever the decidability
instances (they are found by unification only). -/
theorem card_filter_congr {α : Type*} {inst : Fintype α} {p q : α → Prop}
    {hp : DecidablePred p} {hq : DecidablePred q} (h : ∀ a, p a ↔ q a) :
    (@Finset.filter α p hp (@univ α inst)).card = (@Finset.filter α q hq (@univ α inst)).card := by
  obtain rfl : p = q := funext fun a => propext (h a)
  obtain rfl : hp = hq := Subsingleton.elim _ _
  rfl

theorem mem_cut {k : P.PathIdx} {a : Fin (len W k + 2)} :
    a ∈ (cp W S k).cut ↔ delAt W S k a.val :=
  (mem_filter.trans (and_iff_right (mem_univ _))).trans (delAt_iff W S).symm

theorem hP_cut (k : P.PathIdx) : hP W S k = (cp W S k).hP := by
  rw [CutPath.hP_eq]
  unfold hP
  have h0 : (0 : Fin ((cp W S k).len + 2)) ∈ (cp W S k).cut ↔ delAt W S k 0 :=
    (mem_cut W S).trans (by simp)
  have hl : Fin.last ((cp W S k).len + 1) ∈ (cp W S k).cut ↔ delAt W S k (len W k + 1) :=
    (mem_cut W S).trans (by simp [cp])
  by_cases a : delAt W S k 0 <;> by_cases b : delAt W S k (len W k + 1) <;> simp [h0, hl, a, b]

theorem jP_cut (k : P.PathIdx) : jP W S k = (cp W S k).jP := by
  rw [CutPath.jP_eq]
  unfold jP
  refine card_filter_congr fun a => ?_
  constructor
  · rintro ⟨h1, hb, h2⟩
    exact ⟨(mem_cut W S).mpr h1, ⟨a.val + 1, hb⟩, (mem_cut W S).mpr ⟨hb, h2⟩, rfl⟩
  · rintro ⟨h1, b, hb, hab⟩
    refine ⟨(mem_cut W S).mp h1, ?_⟩
    rw [← hab]
    exact (mem_cut W S).mp hb

theorem start_iff (k : P.PathIdx) (s : Fin (len W k + 2)) :
    (s.val = 0 ∨ delAt W S k (s.val - 1)) ↔
      (s.val = 0 ∨ ∃ w ∈ (cp W S k).cut, w.val + 1 = s.val) := by
  constructor
  · rintro (h | ⟨hb, h⟩)
    · exact Or.inl h
    · by_cases h0 : s.val = 0
      · exact Or.inl h0
      · exact Or.inr ⟨⟨s.val - 1, hb⟩, (mem_cut W S).mpr ⟨hb, h⟩, show s.val - 1 + 1 = s.val by omega⟩
  · rintro (h | ⟨w, hw, hws⟩)
    · exact Or.inl h
    · right
      rw [← hws, Nat.add_sub_cancel]
      exact (mem_cut W S).mp hw

theorem run_iff (k : P.PathIdx) (s a : Fin (len W k + 2)) :
    (∀ b : ℕ, s.val ≤ b → b ≤ a.val → ¬ delAt W S k b) ↔
      ∀ w : Fin (len W k + 2), s ≤ w → w ≤ a → w ∉ (cp W S k).cut := by
  constructor
  · intro h w h1 h2 hw
    exact h w.val h1 h2 ((mem_cut W S).mp hw)
  · rintro h b h1 h2 ⟨hb, hS⟩
    exact h ⟨b, hb⟩ h1 h2 ((mem_cut W S).mpr ⟨hb, hS⟩)

theorem hub_iff (k : P.PathIdx) (a : Fin (len W k + 2)) :
    (∃ t : P.T, (Sum.inl t : V W) ∉ S ∧ (graphOf W).Adj (Sum.inr ⟨k, a⟩) (Sum.inl t)) ↔
      ∃ y ∈ (cp W S k).nb a, y ∈ hubU W S := by
  constructor
  · rintro ⟨t, ht, hadj⟩
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, hadj⟩, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  · rintro ⟨t, ht, htU⟩
    exact ⟨t, (mem_filter.mp htU).2, (mem_filter.mp ht).2⟩

theorem dP_cut (k : P.PathIdx) : dP W S (graphOf W) k = (cp W S k).dP (hubU W S) := by
  rw [CutPath.dP_eq_starts]
  unfold dP
  refine card_filter_congr fun s => ?_
  unfold Attached InRun
  constructor
  · rintro ⟨⟨h1, h2⟩, a, ⟨ha1, ha2⟩, hh⟩
    exact ⟨⟨fun h => h1 ((mem_cut W S).mp h), (start_iff W S k s).mp h2⟩, a, ha1,
      (run_iff W S k s a).mp ha2, (hub_iff W S k a).mp hh⟩
  · rintro ⟨⟨h1, h2⟩, a, ha1, ha2, hh⟩
    exact ⟨⟨fun h => h1 ((mem_cut W S).mpr h), (start_iff W S k s).mpr h2⟩, a,
      ⟨ha1, (run_iff W S k s a).mpr ha2⟩, (hub_iff W S k a).mpr hh⟩

theorem aP_cut (k : P.PathIdx) : aP W S (graphOf W) k = (cp W S k).aP (hubU W S) := by
  rw [aP, CutPath.aP, hP_cut W S k, jP_cut W S k, dP_cut W S k]

/-! ### The shapes of the paths -/

theorem nb_internal (k : P.PathIdx) (v : Fin (len W k + 2)) (s : ℕ) (hs : s < len W k)
    (hv : v.val = s + 1) : (cp W S k).nb v = {hubY P ((word W k)[s])} := by
  rw [hubY_eq P (word_mem_Yset W k s hs)]
  ext t
  rw [mem_singleton]
  change t ∈ univ.filter (fun t => HubAdj W t ⟨k, v⟩) ↔ _
  rw [mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨s', hs', h, rfl⟩)
    · change v.val = 0 at h
      omega
    · change v.val = len W k + 1 at h
      omega
    · change v.val = s' + 1 at h
      obtain rfl : s' = s := by omega
      rfl
  · rintro rfl
    exact Or.inr (Or.inr ⟨s, hs, hv, rfl⟩)

theorem ends_mem_nb (k : P.PathIdx) (c : Fin 4) :
    P.ends k c ∈ (cp W S k).nb 0 ∨ P.ends k c ∈ (cp W S k).nb (Fin.last _) := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨by simp, Or.inl rfl⟩⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨by simp, Or.inr rfl⟩⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨by simp [cp], Or.inl rfl⟩)⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨by simp [cp], Or.inr rfl⟩)⟩)

theorem card_nb_zero (k : P.PathIdx) : ((cp W S k).nb 0).card ≤ 2 := by
  refine (card_le_card (t := {P.ends k 0, P.ends k 1}) fun t ht => ?_).trans card_le_two
  rw [mem_insert, mem_singleton]
  rcases (mem_filter.mp ht).2 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨s, -, h, -⟩
  · exact h
  · exfalso
    simp at h
  · exfalso
    simp at h

theorem card_nb_last (k : P.PathIdx) : ((cp W S k).nb (Fin.last _)).card ≤ 2 := by
  refine (card_le_card (t := {P.ends k 2, P.ends k 3}) fun t ht => ?_).trans card_le_two
  rw [mem_insert, mem_singleton]
  rcases (mem_filter.mp ht).2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨s, hs, h, -⟩
  · exfalso
    simp at h
  · exact h
  · exfalso
    change len W k + 1 = s + 1 at h
    change s < len W k at hs
    omega

theorem ordinaryShape (i : ZMod P.q) :
    OrdinaryShape P W i (cp W S (.inl i)) Sum.inl (hubY P) where
  len_eq := rfl
  internal v s hs hv := nb_internal W S (.inl i) v s hs hv
  endpoint c := ends_mem_nb W S (.inl i) c

theorem specialShape (j : Fin 2) : SpecialShape P (cp W S (.inr j)) (hubY P) (P.sblock j) :=
  specialShape_of_word P _ (hubY P) (P.sblock j) rfl
    (fun v s hs hv => nb_internal W S (.inr j) v s hs hv)
    (fun y hy => by
      obtain ⟨c, rfl⟩ := P.exists_bpt hy
      rw [hubY_eq P (P.bpt_mem_Yset j c)]
      exact ends_mem_nb W S (.inr j) c)
    (card_nb_zero W S _) (card_nb_last W S _)

/-! ### Segments lie in one part -/

theorem segCoherent (k : P.PathIdx) : (cp W S k).SegCoherent (hubU W S) (part W S) := by
  have key : ∀ u v : Fin (len W k + 2), u ≤ v → u ∉ (cp W S k).cut → v ∉ (cp W S k).cut →
      (cp W S k).seg u = (cp W S k).seg v → ∀ y ∈ (cp W S k).nb u, y ∈ hubU W S →
      ∀ y' ∈ (cp W S k).nb v, y' ∈ hubU W S → part W S y = part W S y' := by
    intro u v huv hu hv hseg y hy hyU y' hy' hy'U
    have hrun := ((cp W S k).seg_eq_iff huv).mp hseg
    have hS : ∀ b (hb : b < len W k + 2), u.val ≤ b → b ≤ v.val →
        (Sum.inr ⟨k, ⟨b, hb⟩⟩ : V W) ∉ S := by
      intro b hb h1 h2 hmem
      have hmem' : (⟨b, hb⟩ : Fin (len W k + 2)) ∈ (cp W S k).cut := (mem_cut W S).mpr ⟨hb, hmem⟩
      rcases Nat.lt_or_ge b v.val with hlt | hge
      · exact hrun ⟨b, hb⟩ h1 hlt hmem'
      · have hbv : (⟨b, hb⟩ : Fin (len W k + 2)) = v := Fin.ext (by simp only; omega)
        rw [hbv] at hmem'
        exact hv hmem'
    have hr := reach_within W (graphOf W) S k hS (fun _ _ _ _ => ⟨rfl, Or.inl rfl⟩)
      (a := u) (b := v) le_rfl huv huv le_rfl
    have hyS : (Sum.inl y : V W) ∉ S := (mem_filter.mp hyU).2
    have hy'S : (Sum.inl y' : V W) ∉ S := (mem_filter.mp hy'U).2
    have h1 : ((graphOf W).induce Sᶜ).Adj ⟨Sum.inl y, hyS⟩
        ⟨Sum.inr ⟨k, u⟩, hS u.val u.isLt le_rfl huv⟩ := (mem_filter.mp hy).2
    have h2 : ((graphOf W).induce Sᶜ).Adj ⟨Sum.inr ⟨k, v⟩, hS v.val v.isLt huv le_rfl⟩
        ⟨Sum.inl y', hy'S⟩ := (mem_filter.mp hy').2
    rw [part_eq W S hyS, part_eq W S hy'S]
    exact congrArg some (SimpleGraph.ConnectedComponent.sound
      ((h1.reachable.trans hr).trans h2.reachable))
  intro u v hu hv hseg y hy hyU y' hy' hy'U
  rcases le_total u v with h | h
  · exact key u v h hu hv hseg y hy hyU y' hy' hy'U
  · exact (key v u h hv hu hseg.symm y' hy' hy'U y hy hyU).symm

/-! ### `b_all` -/

theorem ball_eq : ball W S (graphOf W) =
    (partsAll (part W S) Sum.inl (hubY P) (Lfin W S) (Zset W S)).card := by
  have key : (Option.some '' hubComps W S (graphOf W)) =
      ↑(partsAll (part W S) Sum.inl (hubY P) (Lfin W S) (Zset W S)) := by
    ext o
    rw [mem_coe, partsAll, mem_union, partsOf, partsOf, mem_image, mem_image]
    constructor
    · rintro ⟨c, ⟨⟨x, hx⟩, ⟨t, ht⟩, rfl⟩, rfl⟩
      change x = Sum.inl t at ht
      subst ht
      rcases t with x | y
      · exact Or.inr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, part_eq W S hx⟩
      · refine Or.inl ⟨y.1, (mem_Lfin W S).mpr ⟨y.2, hx⟩, ?_⟩
        rw [hubY_eq P y.2]
        exact part_eq W S hx
    · rintro (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨h, hS⟩ := (mem_Lfin W S).mp hy
        rw [hubY_eq P h, part_eq W S hS]
        exact ⟨_, ⟨⟨Sum.inl (Sum.inr ⟨y, h⟩), hS⟩, ⟨_, rfl⟩, rfl⟩, rfl⟩
      · have hS : (Sum.inl (Sum.inl x) : V W) ∉ S := (mem_filter.mp hx).2
        rw [part_eq W S hS]
        exact ⟨_, ⟨⟨Sum.inl (Sum.inl x), hS⟩, ⟨_, rfl⟩, rfl⟩, rfl⟩
  rw [ball, ← Set.ncard_image_of_injective _ (Option.some_injective _), key, Set.ncard_coe_finset]

/-! ### The exceptional case -/

theorem exists_hubAdj (v : PV W) : ∃ t, HubAdj W t v := by
  obtain ⟨k, a⟩ := v
  rcases Nat.eq_zero_or_pos a.val with h0 | hpos
  · exact ⟨P.ends k 0, Or.inl ⟨h0, Or.inl rfl⟩⟩
  · rcases Nat.lt_or_ge a.val (len W k + 1) with hlt | hge
    · obtain ⟨s, hs⟩ : ∃ s, a.val = s + 1 := ⟨a.val - 1, by omega⟩
      have hsl : s < len W k := by omega
      exact ⟨.inr ⟨(word W k)[s]'hsl, word_mem_Yset W k s hsl⟩,
        Or.inr (Or.inr ⟨s, hsl, hs, rfl⟩)⟩
    · have ha := a.isLt
      exact ⟨P.ends k 2, Or.inr (Or.inl ⟨show a.val = len W k + 1 by omega, Or.inl rfl⟩)⟩

theorem fP_eq_zero (hall : ∀ t : P.T, (Sum.inl t : V W) ∉ S) (k : P.PathIdx) :
    fP W S (graphOf W) k = 0 := by
  unfold fP
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro s - ⟨hs, hna⟩
  obtain ⟨t, ht⟩ := exists_hubAdj W ⟨k, s⟩
  exact hna ⟨s, inRun_refl W S hs, t, hall t, adj_of_hubAdj W ht⟩

theorem all_survive (hLY : Lfin W S = P.Yset) (hZu : Zset W S = univ) (t : P.T) :
    (Sum.inl t : V W) ∉ S := by
  rcases t with x | y
  · have hx : x ∈ Zset W S := by
      rw [hZu]
      exact mem_univ x
    exact (mem_filter.mp hx).2
  · have hy : y.1 ∈ Lfin W S := by
      rw [hLY]
      exact y.2
    obtain ⟨_, h⟩ := (mem_Lfin W S).mp hy
    exact h

end GraphToughBridge

open GraphToughBridge in
/-- **Proposition 3.4**: the graph `G` of a word family is `1`-tough. -/
theorem tough_graphOf (W : WordFamily P) : tough (graphOf W) 1 := by
  intro S hc
  have h31 := lemma_3_1 W S (graphOf W) (pathLike_graphOf W)
  have hball := ball_eq W S
  rcases tough_ineq W (U := hubU W S) (part := part W S) (ιX := Sum.inl) (ιY := hubY P)
      (Lfin_subset W S) (hubY_mem_U W S) (inl_mem_U W S)
      (P.disjoint_sblock (j := 0) (j' := 1) (by decide)) (P.card_sblock 0) (P.card_sblock 1)
      (specialShape W S 0) (specialShape W S 1) (segCoherent W S _) (segCoherent W S _)
      (cs := fun i => cp W S (.inl i)) (ordinaryShape W S) (fun i => segCoherent W S _)
      with h | ⟨hLY, hZu, h1⟩
  · have hsum : ∑ k, aP W S (graphOf W) k =
        (cp W S (.inr 0)).aP (hubU W S) + (cp W S (.inr 1)).aP (hubU W S) +
          ∑ i, (cp W S (.inl i)).aP (hubU W S) := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [aP_cut]
      omega
    rw [card_Lfin] at h
    have hle : Nat.card ((graphOf W).induce Sᶜ).ConnectedComponent ≤ S.ncard := by omega
    rw [one_mul]
    exact_mod_cast hle
  · exfalso
    have hcc := card_cc W S (graphOf W) (pathLike_graphOf W)
    simp only [fP_eq_zero W S (all_survive W S hLY hZu), sum_const_zero, add_zero] at hcc
    omega

end

end Conjectures.Mathoverflow.KriesellDegreeTwo
