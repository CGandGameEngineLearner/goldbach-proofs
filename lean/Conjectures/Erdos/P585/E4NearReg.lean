import Mathlib
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.AFKRegular

/-!
# Near-Regularization of Almost-Regular Graphs (CJMM E4 Core)
Self-contained formalization of `cjmm_near_regular_subgraph` (`C_add = 4`, `α = 3 / 4`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ### Part 1: Finite Product-Bernoulli Weights -/

section ProductBernoulli

variable {ι : Type*} [DecidableEq ι]

def prodBerWeight (q : ι → ℝ) (I B : Finset ι) : ℝ :=
  (∏ i ∈ B, q i) * (∏ i ∈ I \ B, (1 - q i))

lemma prodBerWeight_nonneg {q : ι → ℝ} {I B : Finset ι}
    (hBI : B ⊆ I) (hq0 : ∀ i ∈ I, 0 ≤ q i) (hq1 : ∀ i ∈ I, q i ≤ 1) :
    0 ≤ prodBerWeight q I B := by
  unfold prodBerWeight
  exact mul_nonneg (Finset.prod_nonneg fun i hi => hq0 i (hBI hi))
    (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hq1 i (Finset.mem_sdiff.mp hi).1))

lemma prodBerWeight_insert_notMem {q : ι → ℝ} {a : ι} {I B : Finset ι}
    (haI : a ∉ I) (hBI : B ⊆ I) :
    prodBerWeight q (insert a I) B = (1 - q a) * prodBerWeight q I B := by
  have haB : a ∉ B := fun h => haI (hBI h)
  have hsdiff : insert a I \ B = insert a (I \ B) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hx => Or.inr ⟨hx, h2⟩),
      fun h => h.elim (fun hx => ⟨Or.inl hx, hx ▸ haB⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
  have hanot : a ∉ I \ B := fun h => haI (Finset.mem_sdiff.mp h).1
  unfold prodBerWeight; rw [hsdiff, Finset.prod_insert hanot]; ring

lemma prodBerWeight_insert_mem {q : ι → ℝ} {a : ι} {I B : Finset ι}
    (haI : a ∉ I) (hBI : B ⊆ I) :
    prodBerWeight q (insert a I) (insert a B) = q a * prodBerWeight q I B := by
  have haB : a ∉ B := fun h => haI (hBI h)
  have hsdiff : insert a I \ insert a B = I \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxI, hxB⟩
      · exact False.elim (hxB (Or.inl rfl))
      · exact ⟨hxI, fun h => hxB (Or.inr h)⟩
    · rintro ⟨hxI, hxB⟩; refine ⟨Or.inr hxI, ?_⟩
      rintro (rfl | h); exacts [haI hxI, hxB h]
  unfold prodBerWeight; rw [Finset.prod_insert haB, hsdiff]; ring

lemma sum_prodBerWeight_subset (q : ι → ℝ) (I J : Finset ι) (hJI : J ⊆ I) :
    ∑ B ∈ I.powerset, prodBerWeight q I B * (if J ⊆ B then (1 : ℝ) else 0) =
      ∏ j ∈ J, q j := by
  induction I using Finset.induction_on generalizing J with
  | empty =>
    have hJ : J = ∅ := Finset.subset_empty.mp hJI
    subst hJ
    simp [prodBerWeight]
  | @insert a I ha ih =>
    have hdisj : Disjoint I.powerset (I.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro B hB1 hB2
      rcases Finset.mem_image.mp hB2 with ⟨C, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a C))
    have hinj : ∀ A ∈ I.powerset, ∀ B ∈ I.powerset, insert a A = insert a B → A = B := by
      intro A hA B hB hAB
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      have hEq := congrArg (fun S => S.erase a) hAB
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using hEq
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    by_cases haJ : a ∈ J
    · have h1 :
          ∑ B ∈ I.powerset, prodBerWeight q (insert a I) B *
              (if J ⊆ B then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        have hnot : ¬ J ⊆ B := fun hJB => ha (Finset.mem_powerset.mp hB (hJB haJ))
        simp [hnot]
      have hJsub : J.erase a ⊆ I := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxa, hxJ⟩
        rcases Finset.mem_insert.mp (hJI hxJ) with rfl | hxI
        · exact False.elim (hxa rfl)
        · exact hxI
      have h2 :
          ∑ B ∈ I.powerset, prodBerWeight q (insert a I) (insert a B) *
              (if J ⊆ insert a B then (1 : ℝ) else 0) =
          q a * ∑ B ∈ I.powerset, prodBerWeight q I B *
              (if J.erase a ⊆ B then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [prodBerWeight_insert_mem ha (Finset.mem_powerset.mp hB)]
        have hiff : J ⊆ insert a B ↔ J.erase a ⊆ B := by
          constructor
          · intro h x hx
            rcases Finset.mem_erase.mp hx with ⟨hxa, hxJ⟩
            rcases Finset.mem_insert.mp (h hxJ) with rfl | hxB
            · exact False.elim (hxa rfl)
            · exact hxB
          · intro h x hx
            by_cases hxa : x = a
            · subst hxa; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hxa, hx⟩))
        by_cases h : J.erase a ⊆ B
        · have h' : J ⊆ insert a B := hiff.mpr h
          simp [h, h']
        · have h' : ¬ J ⊆ insert a B := fun h1 => h (hiff.mp h1)
          simp [h, h']
      rw [h1, zero_add, h2, ih (J.erase a) hJsub, Finset.mul_prod_erase J q haJ]
    · have hJI' : J ⊆ I := by
        intro x hx
        rcases Finset.mem_insert.mp (hJI hx) with rfl | hxI
        · exact False.elim (haJ hx)
        · exact hxI
      have h1 :
          ∑ B ∈ I.powerset, prodBerWeight q (insert a I) B *
              (if J ⊆ B then (1 : ℝ) else 0) =
          (1 - q a) * ∑ B ∈ I.powerset, prodBerWeight q I B *
              (if J ⊆ B then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [prodBerWeight_insert_notMem ha (Finset.mem_powerset.mp hB)]
        ring
      have h2 :
          ∑ B ∈ I.powerset, prodBerWeight q (insert a I) (insert a B) *
              (if J ⊆ insert a B then (1 : ℝ) else 0) =
          q a * ∑ B ∈ I.powerset, prodBerWeight q I B *
              (if J ⊆ B then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [prodBerWeight_insert_mem ha (Finset.mem_powerset.mp hB)]
        have hiff : J ⊆ insert a B ↔ J ⊆ B := by
          constructor
          · intro h x hx
            rcases Finset.mem_insert.mp (h hx) with rfl | hxB
            · exact False.elim (haJ hx)
            · exact hxB
          · intro h
            exact Finset.Subset.trans h (Finset.subset_insert a B)
        by_cases h : J ⊆ B
        · have h' : J ⊆ insert a B := hiff.mpr h
          simp [h, h']
        · have h' : ¬ J ⊆ insert a B := fun h1 => h (hiff.mp h1)
          simp [h, h']
      rw [h1, h2, ih J hJI']
      ring

lemma sum_prodBerWeight (q : ι → ℝ) (I : Finset ι) :
    ∑ B ∈ I.powerset, prodBerWeight q I B = 1 := by
  simpa using sum_prodBerWeight_subset q I ∅ (Finset.empty_subset I)

lemma sum_prodBerWeight_mem (q : ι → ℝ) {I : Finset ι} {a : ι} (ha : a ∈ I) :
    ∑ B ∈ I.powerset, prodBerWeight q I B * (if a ∈ B then (1 : ℝ) else 0) = q a := by
  simpa using sum_prodBerWeight_subset q I {a} (Finset.singleton_subset_iff.mpr ha)

lemma sum_prodBerWeight_mem_two (q : ι → ℝ) {I : Finset ι} {a b : ι}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    ∑ B ∈ I.powerset, prodBerWeight q I B * (if a ∈ B ∧ b ∈ B then (1 : ℝ) else 0) = q a * q b := by
  have hsub : ({a, b} : Finset ι) ⊆ I := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rw [Finset.mem_singleton.mp hx']; exact hb
  have h := sum_prodBerWeight_subset q I {a, b} hsub
  rw [Finset.prod_pair hab] at h; rw [← h]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hiff : ({a, b} : Finset ι) ⊆ B ↔ a ∈ B ∧ b ∈ B := by simp [Finset.insert_subset_iff]
  by_cases hc : a ∈ B ∧ b ∈ B
  · have hc' := hiff.mpr hc; simp [hc, hc']
  · have hc' : ¬ ({a, b} : Finset ι) ⊆ B := fun h1 => hc (hiff.mp h1); simp [hc, hc']

lemma sum_prodBerWeight_mem_three (q : ι → ℝ) {I : Finset ι} {a b c : ι}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ B ∈ I.powerset, prodBerWeight q I B * (if a ∈ B ∧ b ∈ B ∧ c ∈ B then (1 : ℝ) else 0) =
      q a * q b * q c := by
  have hsub : ({a, b, c} : Finset ι) ⊆ I := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exacts [ha, hb, hc]
  have h := sum_prodBerWeight_subset q I {a, b, c} hsub
  have ha_not : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
  rw [Finset.prod_insert ha_not, Finset.prod_pair hbc, ← mul_assoc] at h; rw [← h]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hiff : ({a, b, c} : Finset ι) ⊆ B ↔ a ∈ B ∧ b ∈ B ∧ c ∈ B := by simp [Finset.insert_subset_iff]
  by_cases hcond : a ∈ B ∧ b ∈ B ∧ c ∈ B
  · have hcond' := hiff.mpr hcond; simp [hcond, hcond']
  · have hcond' : ¬ ({a, b, c} : Finset ι) ⊆ B := fun h1 => hcond (hiff.mp h1); simp [hcond, hcond']

omit [DecidableEq ι] in
lemma weighted_abs_le_sqrt_sq {I : Finset ι} {w g : ι → ℝ}
    (hw0 : ∀ i ∈ I, 0 ≤ w i) (hw1 : ∑ i ∈ I, w i = 1) :
    ∑ i ∈ I, w i * |g i| ≤ Real.sqrt (∑ i ∈ I, w i * (g i) ^ 2) := by
  set m : ℝ := ∑ i ∈ I, w i * |g i|
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (abs_nonneg _)
  have hsq : 0 ≤ ∑ i ∈ I, w i * (|g i| - m) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ I, w i * (|g i| - m) ^ 2 = (∑ i ∈ I, w i * (g i) ^ 2) - m ^ 2 := by
    have hpt : ∀ i ∈ I,
        w i * (|g i| - m) ^ 2 = w i * (g i) ^ 2 - (2 * m) * (w i * |g i|) + m ^ 2 * w i := by
      intro i _; have habs : |g i| ^ 2 = (g i) ^ 2 := sq_abs (g i); ring_nf; rw [habs]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw1]; dsimp only [m]; ring
  have hmle : m ^ 2 ≤ ∑ i ∈ I, w i * (g i) ^ 2 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hmle; rwa [Real.sqrt_sq hm0] at hsqrt

lemma one_sub_max (a b : ℝ) : 1 - max a b = min (1 - a) (1 - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

end ProductBernoulli

/-! ### Part 2: Edge Trimming -/

section EdgeTrimming

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_trimmed_subgraph (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      (∀ u v : V, H.Adj u v → G.Adj u v) ∧
      (∀ u : V, H.degree u ≤ D) ∧
      ∑ u : V, (G.degree u - H.degree u) ≤ 2 * ∑ u : V, (G.degree u - D) := by
  have hex_del : ∀ u : V, ∃ E : Finset (Sym2 V),
      E ⊆ G.incidenceFinset u ∧ E.card = G.degree u - D := by
    intro u
    have hle : G.degree u - D ≤ (G.incidenceFinset u).card := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]
      exact Nat.sub_le _ _
    exact Finset.exists_subset_card_eq hle
  choose del hdel_sub hdel_card using hex_del
  let E_del : Finset (Sym2 V) := Finset.univ.biUnion del
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ s(u, v) ∉ E_del
      symm := ⟨fun _ _ ⟨huv, hnot⟩ => ⟨G.symm.symm _ _ huv, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨huu, _⟩ => G.loopless.irrefl u huu⟩ }
  have : DecidableRel H.Adj :=
    fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ s(u, v) ∉ E_del))
  refine ⟨H, this, fun u v huv => huv.1, ?_, ?_⟩
  · intro u
    have hinc_sub : H.incidenceFinset u ⊆ G.incidenceFinset u \ del u := by
      intro e he
      rw [SimpleGraph.mem_incidenceFinset] at he
      rcases he with ⟨heH, hue⟩
      have heG : e ∈ G.incidenceFinset u := by
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨by induction e using Sym2.ind with | _ x y => exact heH.1, hue⟩
      have hnot_del : e ∉ del u := by
        intro hmem
        have hmemE : e ∈ E_del := Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hmem⟩
        induction e using Sym2.ind with
        | _ x y => exact heH.2 hmemE
      exact Finset.mem_sdiff.mpr ⟨heG, hnot_del⟩
    have hcard : H.degree u ≤ (G.incidenceFinset u \ del u).card := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      exact Finset.card_le_card hinc_sub
    rw [Finset.card_sdiff_of_subset (hdel_sub u), SimpleGraph.card_incidenceFinset_eq_degree,
      hdel_card u] at hcard
    omega
  · have hHsub : H.edgeFinset ⊆ G.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ x y => exact he.1
    have hsdiff_sub : G.edgeFinset \ H.edgeFinset ⊆ E_del := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heG, heH⟩
      rw [SimpleGraph.mem_edgeFinset] at heG heH
      induction e using Sym2.ind with
      | _ x y =>
        by_contra hnot
        exact heH ⟨heG, hnot⟩
    have hdel_le : (G.edgeFinset \ H.edgeFinset).card ≤ ∑ u : V, (G.degree u - D) := by
      calc
        (G.edgeFinset \ H.edgeFinset).card ≤ E_del.card := Finset.card_le_card hsdiff_sub
        _ ≤ ∑ u : V, (del u).card := Finset.card_biUnion_le
        _ = ∑ u : V, (G.degree u - D) := Finset.sum_congr rfl fun u _ => hdel_card u
    have hdeg_le : ∀ u : V, H.degree u ≤ G.degree u := by
      intro u
      rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_le_card fun e he => ?_
      rw [SimpleGraph.mem_incidenceFinset] at he ⊢
      exact ⟨by induction e using Sym2.ind with | _ x y => exact he.1.1, he.2⟩
    have hsum_deg :
        ∑ u : V, (G.degree u - H.degree u) + ∑ u : V, H.degree u = ∑ u : V, G.degree u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hdeg_le u)
    have hhsG : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hhsH : ∑ u : V, H.degree u = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have hcard_sdiff : (G.edgeFinset \ H.edgeFinset).card = G.edgeFinset.card - H.edgeFinset.card :=
      Finset.card_sdiff_of_subset hHsub
    have hcard_le : H.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hHsub
    omega

end EdgeTrimming

/-! ### Part 3: One-Step Deletion -/

section OneStepRegularize

def HasGoodSubgraph {V : Type*} [Fintype V] [DecidableEq V] (G0 : SimpleGraph V)
    (D : ℕ) (γ η : ℝ) : Prop :=
  ∃ (S : Finset V) (G : SimpleGraph S) (_ : DecidableRel G.Adj) (f : S → ℝ),
    S.Nonempty ∧ (∀ u v : S, G.Adj u v → G0.Adj u.1 v.1) ∧ (∀ u : S, 0 ≤ f u) ∧
    (∀ u : S, (1 - γ) * (D : ℝ) ≤ (G.degree u : ℝ) + f u ∧ (G.degree u : ℝ) + f u ≤ (D : ℝ)) ∧
    ∑ u : S, f u ≤ η * (D : ℝ) * (S.card : ℝ)

def cjmmEdgeProb {S : Type*} (hasH : Bool) (isH : S → Bool) (ε : ℝ) : Sym2 S → ℝ :=
  Sym2.lift ⟨fun u v =>
    if hasH then (if isH u && isH v then (1 - ε) ^ 2 else if isH u || isH v then 1 - ε else 1)
    else 1 - ε, fun _ _ => by simp only [Bool.and_comm, Bool.or_comm]⟩

def randDeg {S : Type*} [Fintype S] [DecidableEq S]
    (G : SimpleGraph S) [DecidableRel G.Adj]
    (ω : Finset S × Finset (Sym2 S)) (u : S) : ℕ :=
  ((G.neighborFinset u).filter (fun v => v ∈ ω.1 ∧ s(u, v) ∈ ω.2)).card

lemma randDeg_variance_eq {S : Type*} [Fintype S] [DecidableEq S]
    (G : SimpleGraph S) [DecidableRel G.Adj]
    (pV pDeg : S → ℝ) (pE : Sym2 S → ℝ)
    (hpE_key : ∀ u v : S, pV v * pE s(u, v) = pDeg u) (u : S) :
    let Ω : Finset (Finset S × Finset (Sym2 S)) :=
      (Finset.univ : Finset S).powerset ×ˢ G.edgeFinset.powerset
    let W : Finset S × Finset (Sym2 S) → ℝ :=
      fun ω => prodBerWeight pV Finset.univ ω.1 * prodBerWeight pE G.edgeFinset ω.2
    ∑ ω ∈ Ω, W ω *
        (if u ∈ ω.1 then ((randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)) ^ 2 else 0) =
      (G.degree u : ℝ) * (pV u * pDeg u * (1 - pDeg u)) := by
  intro Ω W
  let ΩV : Finset (Finset S) := (Finset.univ : Finset S).powerset
  let ΩE : Finset (Finset (Sym2 S)) := G.edgeFinset.powerset
  let N := G.neighborFinset u
  let ind (ω : Finset S × Finset (Sym2 S)) (v : S) : ℝ :=
    if v ∈ ω.1 ∧ s(u, v) ∈ ω.2 then 1 else 0
  have hdiff : ∀ ω : Finset S × Finset (Sym2 S),
      (randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ) = ∑ v ∈ N, (ind ω v - pDeg u) := by
    intro ω
    have hcard : (randDeg G ω u : ℝ) = ∑ v ∈ N, ind ω v := by
      dsimp only [randDeg, ind, N]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    have hdeg : pDeg u * (G.degree u : ℝ) = ∑ _v ∈ N, pDeg u := by
      rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    rw [hcard, hdeg, Finset.sum_sub_distrib]
  have hsq_expand : ∀ ω : Finset S × Finset (Sym2 S),
      (if u ∈ ω.1 then ((randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)) ^ 2 else 0) =
      ∑ v ∈ N, ∑ w ∈ N,
        (if u ∈ ω.1 then (ind ω v - pDeg u) * (ind ω w - pDeg u) else 0) := by
    intro ω
    by_cases hu : u ∈ ω.1
    · simp only [hu, ↓reduceIte, hdiff ω, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
    · simp only [hu, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hsq_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ v ∈ N, ∑ ω ∈ Ω, ∑ w ∈ N,
        W ω * (if u ∈ ω.1 then (ind ω v - pDeg u) * (ind ω w - pDeg u) else 0) =
      ∑ v ∈ N, ∑ w ∈ N, ∑ ω ∈ Ω,
        W ω * (if u ∈ ω.1 then (ind ω v - pDeg u) * (ind ω w - pDeg u) else 0) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hE_u : ∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then (1 : ℝ) else 0) = pV u := by
    dsimp only [Ω, W]
    rw [Finset.sum_product]
    calc
      ∑ A ∈ ΩV, ∑ B ∈ ΩE,
          prodBerWeight pV Finset.univ A * prodBerWeight pE G.edgeFinset B *
            (if u ∈ A then (1 : ℝ) else 0)
        = (∑ A ∈ ΩV, prodBerWeight pV Finset.univ A * (if u ∈ A then (1 : ℝ) else 0)) *
            (∑ B ∈ ΩE, prodBerWeight pE G.edgeFinset B) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by ring
      _ = pV u * 1 := by rw [sum_prodBerWeight_mem pV (Finset.mem_univ u), sum_prodBerWeight]
      _ = pV u := mul_one _
  have hE_uv : ∀ v ∈ N,
      ∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then ind ω v else 0) = pV u * pDeg u := by
    intro v hv
    have hadj : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
    have huv : u ≠ v := G.ne_of_adj hadj
    have hemem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    dsimp only [Ω, W]
    rw [Finset.sum_product]
    have hfactor :
        ∑ A ∈ ΩV, ∑ B ∈ ΩE,
          prodBerWeight pV Finset.univ A * prodBerWeight pE G.edgeFinset B *
            (if u ∈ A then ind (A, B) v else 0) =
        (∑ A ∈ ΩV, prodBerWeight pV Finset.univ A * (if u ∈ A ∧ v ∈ A then (1 : ℝ) else 0)) *
        (∑ B ∈ ΩE, prodBerWeight pE G.edgeFinset B * (if s(u, v) ∈ B then (1 : ℝ) else 0)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        dsimp only [ind]
        by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> by_cases h3 : s(u, v) ∈ B <;>
          simp only [h1, h2, h3, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
            zero_mul]
    rw [hfactor, sum_prodBerWeight_mem_two pV (Finset.mem_univ u) (Finset.mem_univ v) huv,
      sum_prodBerWeight_mem pE hemem, mul_assoc, hpE_key u v]
  have hE_uvw : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      ∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then ind ω v * ind ω w else 0) = pV u * pDeg u * pDeg u := by
    intro v hv w hw hvw
    have hadjv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
    have hadjw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
    have huv : u ≠ v := G.ne_of_adj hadjv
    have huw : u ≠ w := G.ne_of_adj hadjw
    have hev : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadjv
    have hew : s(u, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadjw
    have hene : s(u, v) ≠ s(u, w) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact hvw h1
      · exact huw h2
    dsimp only [Ω, W]
    rw [Finset.sum_product]
    have hfactor :
        ∑ A ∈ ΩV, ∑ B ∈ ΩE,
          prodBerWeight pV Finset.univ A * prodBerWeight pE G.edgeFinset B *
            (if u ∈ A then ind (A, B) v * ind (A, B) w else 0) =
        (∑ A ∈ ΩV, prodBerWeight pV Finset.univ A *
            (if u ∈ A ∧ v ∈ A ∧ w ∈ A then (1 : ℝ) else 0)) *
        (∑ B ∈ ΩE, prodBerWeight pE G.edgeFinset B *
            (if s(u, v) ∈ B ∧ s(u, w) ∈ B then (1 : ℝ) else 0)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        dsimp only [ind]
        by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> by_cases h3 : w ∈ A <;>
          by_cases h4 : s(u, v) ∈ B <;> by_cases h5 : s(u, w) ∈ B <;>
          simp only [h1, h2, h3, h4, h5, and_self, and_false, false_and, ↓reduceIte, mul_one,
            mul_zero, zero_mul]
    rw [hfactor,
      sum_prodBerWeight_mem_three pV (Finset.mem_univ u) (Finset.mem_univ v) (Finset.mem_univ w)
        huv huw hvw,
      sum_prodBerWeight_mem_two pE hev hew hene]
    calc
      pV u * pV v * pV w * (pE s(u, v) * pE s(u, w))
        = pV u * (pV v * pE s(u, v)) * (pV w * pE s(u, w)) := by ring
      _ = pV u * pDeg u * pDeg u := by rw [hpE_key u v, hpE_key u w]
  have hcov : ∀ v ∈ N, ∀ w ∈ N,
      ∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then (ind ω v - pDeg u) * (ind ω w - pDeg u) else 0) =
        if v = w then pV u * pDeg u * (1 - pDeg u) else 0 := by
    intro v hv w hw
    have hdecomp :
        ∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then (ind ω v - pDeg u) * (ind ω w - pDeg u) else 0) =
        (∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then ind ω v * ind ω w else 0)) -
        pDeg u * (∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then ind ω v else 0)) -
        pDeg u * (∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then ind ω w else 0)) +
        pDeg u ^ 2 * (∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hu : u ∈ ω.1
      · simp only [hu, ↓reduceIte]; ring
      · simp only [hu, ↓reduceIte, mul_zero, sub_self, add_zero]
    rw [hdecomp, hE_uv v hv, hE_uv w hw, hE_u]
    by_cases hvw : v = w
    · subst hvw
      have hsqind : ∀ ω : Finset S × Finset (Sym2 S),
          (if u ∈ ω.1 then ind ω v * ind ω v else 0) = (if u ∈ ω.1 then ind ω v else 0) := by
        intro ω
        dsimp only [ind]
        split_ifs <;> norm_num
      simp_rw [hsqind]
      rw [hE_uv v hv]
      simp only [↓reduceIte]
      ring
    · rw [hE_uvw v hv w hw hvw]
      simp only [hvw, ↓reduceIte]
      ring
  have hinner : ∀ v ∈ N,
      ∑ w ∈ N,
        ∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then (ind ω v - pDeg u) * (ind ω w - pDeg u) else 0) =
      pV u * pDeg u * (1 - pDeg u) := by
    intro v hv
    rw [Finset.sum_congr rfl fun w hw => hcov v hv w hw]
    simp only [Finset.sum_ite_eq, hv, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree]

lemma build_post_step_subgraph {V : Type*} [Fintype V] [DecidableEq V] {G0 : SimpleGraph V}
    {S : Finset V} (G : SimpleGraph S) [DecidableRel G.Adj]
    (f pDeg : S → ℝ) {D' : ℕ} {γ' η' : ℝ}
    (hGsub : ∀ u v : S, G.Adj u v → G0.Adj u.1 v.1)
    (hf0 : ∀ u : S, 0 ≤ f u)
    (hpDeg0 : ∀ u : S, 0 ≤ pDeg u)
    (hmu : ∀ u : S, (1 - γ') * (D' : ℝ) ≤ pDeg u * ((G.degree u : ℝ) + f u) ∧
      pDeg u * ((G.degree u : ℝ) + f u) ≤ (D' : ℝ))
    {A : Finset S} {B : Finset (Sym2 S)} (hAne : A.Nonempty)
    (hΦ : (∑ u ∈ A, pDeg u * f u) +
        2 * (∑ u ∈ A, |(randDeg G (A, B) u : ℝ) - pDeg u * (G.degree u : ℝ)|) ≤
      η' * (D' : ℝ) * (A.card : ℝ)) :
    HasGoodSubgraph G0 D' γ' η' := by
  let G' : SimpleGraph A :=
    { Adj := fun x y => G.Adj x.1 y.1 ∧ s(x.1, y.1) ∈ B
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨G.symm.symm _ _ h1, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G.loopless.irrefl x.1 h1⟩ }
  have : DecidableRel G'.Adj :=
    fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ s(x.1, y.1) ∈ B))
  have hdegG' : ∀ x : A, G'.degree x = randDeg G (A, B) x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    dsimp only [randDeg]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      have hadj : G'.Adj x y := (SimpleGraph.mem_neighborFinset G' x y).mp hy
      exact Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G x.1 y.1).mpr hadj.1, y.2, hadj.2⟩
    · intro _ _ _ _ heq
      exact Subtype.ext heq
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hN, hvA, hvB⟩
      refine ⟨⟨v, hvA⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨(SimpleGraph.mem_neighborFinset G x.1 v).mp hN, hvB⟩
  rcases exists_trimmed_subgraph G' D' with ⟨G'', hdecG'', hG''sub, hG''deg, hG''loss⟩
  let : DecidableRel G''.Adj := hdecG''
  let T : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTne : T.Nonempty := hAne.map
  let eTA : T ≃ A :=
    { toFun := fun t =>
        ⟨⟨t.1, by rcases Finset.mem_map.mp t.2 with ⟨x, _, hx⟩; exact hx ▸ x.2⟩,
          by
            rcases Finset.mem_map.mp t.2 with ⟨x, hxA, hx⟩
            have hEq : (⟨t.1, hx ▸ x.2⟩ : S) = x := Subtype.ext hx.symm
            rwa [hEq]⟩
      invFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let H : SimpleGraph T := SimpleGraph.comap eTA G''
  have hdecH : DecidableRel H.Adj := fun t1 t2 => hdecG'' (eTA t1) (eTA t2)
  have hHdeg : ∀ t : T, H.degree t = G''.degree (eTA t) := by
    intro t
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun s _ => eTA s) ?_ ?_ ?_
    · intro s hs; rw [SimpleGraph.mem_neighborFinset] at hs ⊢; exact hs
    · intro _ _ _ _ heq; exact eTA.injective heq
    · intro y hy
      refine ⟨eTA.symm y, ?_, eTA.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      change G''.Adj (eTA t) (eTA (eTA.symm y))
      rwa [eTA.apply_symm_apply]
  let f' : T → ℝ := fun t => max 0 ((1 - γ') * (D' : ℝ) - (H.degree t : ℝ))
  refine ⟨T, H, hdecH, f', hTne, ?_, fun _ => le_max_left _ _, ?_, ?_⟩
  · intro t1 t2 ht
    exact hGsub _ _ (hG''sub _ _ ht).1
  · intro t
    dsimp only [f']
    have hdeg_le : (H.degree t : ℝ) ≤ (D' : ℝ) := by
      rw [hHdeg t]; exact_mod_cast hG''deg (eTA t)
    have hL_le_D' : (1 - γ') * (D' : ℝ) ≤ (D' : ℝ) := by linarith [hmu (eTA t).1]
    constructor
    · linarith [le_max_right (0 : ℝ) ((1 - γ') * (D' : ℝ) - (H.degree t : ℝ))]
    · rw [add_max]
      exact max_le (by linarith) (by linarith)
  · have hsum_f' :
        ∑ t : T, f' t = ∑ x : A, max 0 ((1 - γ') * (D' : ℝ) - (G''.degree x : ℝ)) :=
      Fintype.sum_equiv eTA _ _ fun t => by dsimp only [f']; rw [hHdeg t]
    rw [hsum_f']
    have hG''le : ∀ x : A, G''.degree x ≤ G'.degree x := by
      intro x
      rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_le_card fun e he => ?_
      rw [SimpleGraph.mem_incidenceFinset] at he ⊢
      exact ⟨by induction e using Sym2.ind with | _ a b => exact hG''sub a b he.1, he.2⟩
    have hpt_tight : ∀ x : A,
        max 0 ((1 - γ') * (D' : ℝ) - (G''.degree x : ℝ)) ≤
          pDeg x.1 * f x.1 +
          max 0 (pDeg x.1 * (G.degree x.1 : ℝ) - (randDeg G (A, B) x.1 : ℝ)) +
          ((G'.degree x - G''.degree x : ℕ) : ℝ) := by
      intro x
      have hsub : ((G'.degree x - G''.degree x : ℕ) : ℝ) =
          (G'.degree x : ℝ) - (G''.degree x : ℝ) := Nat.cast_sub (hG''le x)
      have hpf_nn : 0 ≤ pDeg x.1 * f x.1 := mul_nonneg (hpDeg0 x.1) (hf0 x.1)
      have hlow := (hmu x.1).1
      refine max_le (by positivity) ?_
      rw [hsub, hdegG' x]
      linarith [le_max_right (0 : ℝ) (pDeg x.1 * (G.degree x.1 : ℝ) - (randDeg G (A, B) x.1 : ℝ))]
    have hloss_tight :
        ∑ x : A, ((G'.degree x - G''.degree x : ℕ) : ℝ) ≤
        2 * ∑ x : A, max 0 ((randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ)) := by
      have hnat_cast :
          ∑ x : A, ((G'.degree x - G''.degree x : ℕ) : ℝ) ≤
          2 * ∑ x : A, ((G'.degree x - D' : ℕ) : ℝ) := by exact_mod_cast hG''loss
      refine le_trans hnat_cast (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
        (by norm_num))
      by_cases hgt : D' < G'.degree x
      · rw [Nat.cast_sub (le_of_lt hgt), hdegG' x]
        have hup := (hmu x.1).2
        have hpf_nn : 0 ≤ pDeg x.1 * f x.1 := mul_nonneg (hpDeg0 x.1) (hf0 x.1)
        exact le_trans (by linarith) (le_max_right (0 : ℝ) _)
      · rw [Nat.sub_eq_zero_of_le (not_lt.mp hgt), Nat.cast_zero]
        exact le_max_left _ _
    have hcomb_abs : ∀ z : ℝ, max 0 (-z) + 2 * max 0 z ≤ 2 * |z| := by
      intro z
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz, max_eq_left (by linarith), max_eq_right hz]; linarith
      · rw [abs_of_neg hz, max_eq_right (by linarith), max_eq_left (le_of_lt hz)]; linarith
    have hsum_A1 : ∑ x : A, pDeg x.1 * f x.1 = ∑ u ∈ A, pDeg u * f u := by
      rw [Finset.univ_eq_attach, Finset.sum_attach A (fun u => pDeg u * f u)]
    have hsum_A2 :
        ∑ x : A, |(randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ)| =
        ∑ u ∈ A, |(randDeg G (A, B) u : ℝ) - pDeg u * (G.degree u : ℝ)| := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach A (fun u => |(randDeg G (A, B) u : ℝ) - pDeg u * (G.degree u : ℝ)|)]
    have hTcard : (T.card : ℝ) = (A.card : ℝ) := by simp [T]
    have hstep_sum :
        ∑ x : A, max 0 ((1 - γ') * (D' : ℝ) - (G''.degree x : ℝ)) ≤
          (∑ u ∈ A, pDeg u * f u) +
          2 * (∑ u ∈ A, |(randDeg G (A, B) u : ℝ) - pDeg u * (G.degree u : ℝ)|) := by
      calc
        ∑ x : A, max 0 ((1 - γ') * (D' : ℝ) - (G''.degree x : ℝ))
          ≤ ∑ x : A, (pDeg x.1 * f x.1 +
              max 0 (pDeg x.1 * (G.degree x.1 : ℝ) - (randDeg G (A, B) x.1 : ℝ)) +
              ((G'.degree x - G''.degree x : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun x _ => hpt_tight x
        _ = (∑ x : A, pDeg x.1 * f x.1) +
            (∑ x : A, max 0 (pDeg x.1 * (G.degree x.1 : ℝ) - (randDeg G (A, B) x.1 : ℝ))) +
            (∑ x : A, ((G'.degree x - G''.degree x : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ (∑ x : A, pDeg x.1 * f x.1) +
            ∑ x : A, (max 0 (-((randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ))) +
              2 * max 0 ((randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ))) := by
            have hneg : ∀ x : A,
                pDeg x.1 * (G.degree x.1 : ℝ) - (randDeg G (A, B) x.1 : ℝ) =
                -((randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ)) := fun x => by ring
            have h1 :
                ∑ x : A, max 0 (pDeg x.1 * (G.degree x.1 : ℝ) - (randDeg G (A, B) x.1 : ℝ)) +
                2 * ∑ x : A, max 0 ((randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ)) =
                ∑ x : A, (max 0 (-((randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ))) +
                  2 * max 0 ((randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ))) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by rw [hneg x]
            linarith [hloss_tight]
        _ ≤ (∑ x : A, pDeg x.1 * f x.1) +
            ∑ x : A, (2 * |(randDeg G (A, B) x.1 : ℝ) - pDeg x.1 * (G.degree x.1 : ℝ)|) := by
            exact add_le_add le_rfl (Finset.sum_le_sum fun x _ => hcomb_abs _)
        _ = (∑ u ∈ A, pDeg u * f u) +
            2 * (∑ u ∈ A, |(randDeg G (A, B) u : ℝ) - pDeg u * (G.degree u : ℝ)|) := by
            rw [← Finset.mul_sum, hsum_A1, hsum_A2]
    rw [hTcard]
    linarith

lemma one_step_regularize {V : Type*} [Fintype V] [DecidableEq V] {G0 : SimpleGraph V}
    {D : ℕ} {γ η ε : ℝ}
    (hD : 1 ≤ D) (hγ1 : γ ≤ 1) (hη0 : 0 ≤ η) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hstate : HasGoodSubgraph G0 D γ η) :
    HasGoodSubgraph G0
      (Nat.ceil ((1 - ε) ^ 2 * (D : ℝ)))
      (max ε ((γ - ε) / (1 - ε)) + 1 / ((1 - ε) ^ 2 * (D : ℝ)))
      (η / (1 - ε) + (2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ))) := by
  rcases hstate with ⟨S, G, hdecG, f, hSne, hGsub, hf0, hdegf, hfsum⟩
  let : DecidableRel G.Adj := hdecG
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_le1 : 1 - ε ≤ 1 := by linarith
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set D' : ℕ := Nat.ceil ((1 - ε) ^ 2 * (D : ℝ))
  have hD'ge : (1 - ε) ^ 2 * (D : ℝ) ≤ (D' : ℝ) := Nat.le_ceil _
  have hD'lt : (D' : ℝ) < (1 - ε) ^ 2 * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD'pos : (0 : ℝ) < (D' : ℝ) := lt_of_lt_of_le (by positivity) hD'ge
  set γ_raw : ℝ := max ε ((γ - ε) / (1 - ε))
  set γ' : ℝ := γ_raw + 1 / ((1 - ε) ^ 2 * (D : ℝ))
  set η' : ℝ := η / (1 - ε) + (2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ))
  let isH : S → Bool := fun u => decide ((1 - ε) * (D : ℝ) < (G.degree u : ℝ) + f u)
  let UH : Finset S := Finset.univ.filter (fun u => isH u = true)
  let hasH : Bool := decide UH.Nonempty
  let pV : S → ℝ := fun u => if hasH then (if isH u then 1 else 1 - ε) else 1
  let pDeg : S → ℝ := fun u => if isH u then (1 - ε) ^ 2 else 1 - ε
  let pE : Sym2 S → ℝ := cjmmEdgeProb hasH isH ε
  have hpV_bounds : ∀ u : S, 1 - ε ≤ pV u ∧ pV u ≤ 1 := by
    intro u
    dsimp only [pV]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hpV_nonneg : ∀ u : S, 0 ≤ pV u := fun u => le_trans (le_of_lt h1mε_pos) (hpV_bounds u).1
  have hpE_bounds : ∀ e : Sym2 S, 0 ≤ pE e ∧ pE e ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      dsimp only [pE, cjmmEdgeProb]
      rw [Sym2.lift_mk]
      dsimp only
      split_ifs <;> constructor <;> nlinarith
  have hpDeg_bounds : ∀ u : S, (1 - ε) ^ 2 ≤ pDeg u ∧ pDeg u ≤ 1 - ε := by
    intro u
    dsimp only [pDeg]
    split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
  have hpE_key : ∀ u v : S, pV v * pE s(u, v) = pDeg u := by
    intro u v
    dsimp only [pV, pE, pDeg, cjmmEdgeProb]
    rw [Sym2.lift_mk]
    by_cases hh : hasH = true
    · by_cases hu : isH u = true <;> by_cases hv : isH v = true <;> simp [hh, hu, hv, sq]
    · have hUH_emp : ¬ UH.Nonempty := by simpa [hasH] using hh
      have hu_false : isH u = false := by
        cases h : isH u
        · rfl
        · exact False.elim (hUH_emp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩)
      simp [hh, hu_false]
  have hu0_exists : ∃ u0 : S, pV u0 = 1 := by
    by_cases hh : UH.Nonempty
    · rcases hh with ⟨u0, hu0⟩
      refine ⟨u0, ?_⟩
      have hne : UH.Nonempty := ⟨u0, hu0⟩
      have h1 : hasH = true := by simp [hasH, hne]
      have h2 : isH u0 = true := (Finset.mem_filter.mp hu0).2
      simp [pV, h1, h2]
    · rcases hSne with ⟨x0, hx0⟩
      refine ⟨⟨x0, hx0⟩, ?_⟩
      have h1 : hasH = false := by simp [hasH, hh]
      simp [pV, h1]
  have hmu_bounds : ∀ u : S,
      (1 - γ') * (D' : ℝ) ≤ pDeg u * ((G.degree u : ℝ) + f u) ∧
      pDeg u * ((G.degree u : ℝ) + f u) ≤ (D' : ℝ) := by
    intro u
    have hdu := hdegf u
    have h1m_raw : 1 - γ_raw = min (1 - ε) ((1 - γ) / (1 - ε)) := by
      dsimp only [γ_raw]
      have hsub : 1 - (γ - ε) / (1 - ε) = (1 - γ) / (1 - ε) := by
        field_simp [ne_of_gt h1mε_pos]; ring
      rw [one_sub_max, hsub]
    have h1m_raw_nn : 0 ≤ 1 - γ_raw := by
      rw [h1m_raw]
      exact le_min (le_of_lt h1mε_pos) (div_nonneg (sub_nonneg.mpr hγ1) (le_of_lt h1mε_pos))
    have h1m_raw_le1 : 1 - γ_raw ≤ 1 := by
      rw [h1m_raw]; exact le_trans (min_le_left _ _) h1mε_le1
    have hlow_target :
        (1 - γ') * (D' : ℝ) ≤ (1 - γ_raw) * ((1 - ε) ^ 2 * (D : ℝ)) := by
      have hinv : (1 : ℝ) ≤ (D' : ℝ) / ((1 - ε) ^ 2 * (D : ℝ)) := by
        rw [one_le_div (by positivity)]; exact hD'ge
      have h1 : (1 - γ') * (D' : ℝ) = (1 - γ_raw) * (D' : ℝ) - (D' : ℝ) / ((1 - ε) ^ 2 * (D : ℝ)) := by
        dsimp only [γ']; ring
      rw [h1]
      nlinarith
    by_cases hu : isH u = true
    · have hgt : (1 - ε) * (D : ℝ) < (G.degree u : ℝ) + f u := by simpa [isH] using hu
      have hpD : pDeg u = (1 - ε) ^ 2 := by simp [pDeg, hu]
      rw [hpD]
      constructor
      · refine le_trans hlow_target ?_
        have hmin : 1 - γ_raw ≤ 1 - ε := by rw [h1m_raw]; exact min_le_left _ _
        have h1 : (1 - γ_raw) * ((1 - ε) ^ 2 * (D : ℝ)) ≤ (1 - ε) * ((1 - ε) ^ 2 * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
        have h2 : (1 - ε) ^ 2 * ((1 - ε) * (D : ℝ)) ≤ (1 - ε) ^ 2 * ((G.degree u : ℝ) + f u) :=
          mul_le_mul_of_nonneg_left (le_of_lt hgt) (sq_nonneg _)
        linarith
      · exact le_trans (mul_le_mul_of_nonneg_left hdu.2 (sq_nonneg _)) hD'ge
    · have hle : (G.degree u : ℝ) + f u ≤ (1 - ε) * (D : ℝ) := by
        have hnot : ¬ ((1 - ε) * (D : ℝ) < (G.degree u : ℝ) + f u) := by simpa [isH] using hu
        linarith
      have hpD : pDeg u = 1 - ε := by simp [pDeg, hu]
      rw [hpD]
      constructor
      · refine le_trans hlow_target ?_
        have hmin : 1 - γ_raw ≤ (1 - γ) / (1 - ε) := by rw [h1m_raw]; exact min_le_right _ _
        have hprod : ((1 - γ) / (1 - ε)) * ((1 - ε) ^ 2 * (D : ℝ)) =
            (1 - ε) * ((1 - γ) * (D : ℝ)) := by field_simp [ne_of_gt h1mε_pos]
        exact le_trans (by rw [← hprod]; exact mul_le_mul_of_nonneg_right hmin (by positivity))
          (mul_le_mul_of_nonneg_left hdu.1 (le_of_lt h1mε_pos))
      · calc
          (1 - ε) * ((G.degree u : ℝ) + f u) ≤ (1 - ε) * ((1 - ε) * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt h1mε_pos)
          _ = (1 - ε) ^ 2 * (D : ℝ) := by ring
          _ ≤ (D' : ℝ) := hD'ge
  let ΩV : Finset (Finset S) := (Finset.univ : Finset S).powerset
  let ΩE : Finset (Finset (Sym2 S)) := G.edgeFinset.powerset
  let Ω : Finset (Finset S × Finset (Sym2 S)) := ΩV ×ˢ ΩE
  let W : Finset S × Finset (Sym2 S) → ℝ :=
    fun ω => prodBerWeight pV Finset.univ ω.1 * prodBerWeight pE G.edgeFinset ω.2
  have hW_nonneg : ∀ ω ∈ Ω, 0 ≤ W ω := by
    intro ω hω
    rcases Finset.mem_product.mp hω with ⟨hA, hB⟩
    exact mul_nonneg
      (prodBerWeight_nonneg (Finset.mem_powerset.mp hA) (fun u _ => hpV_nonneg u)
        (fun u _ => (hpV_bounds u).2))
      (prodBerWeight_nonneg (Finset.mem_powerset.mp hB) (fun e _ => (hpE_bounds e).1)
        (fun e _ => (hpE_bounds e).2))
  have hW_sum : ∑ ω ∈ Ω, W ω = 1 := by
    rw [Finset.sum_product]
    calc
      ∑ A ∈ ΩV, ∑ B ∈ ΩE, prodBerWeight pV Finset.univ A * prodBerWeight pE G.edgeFinset B
        = (∑ A ∈ ΩV, prodBerWeight pV Finset.univ A) *
            (∑ B ∈ ΩE, prodBerWeight pE G.edgeFinset B) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm
      _ = 1 * 1 := by rw [sum_prodBerWeight, sum_prodBerWeight]
      _ = 1 := one_mul 1
  have hE_card : ∑ ω ∈ Ω, W ω * (ω.1.card : ℝ) = ∑ u : S, pV u := by
    have hcard_eq : ∀ ω : Finset S × Finset (Sym2 S),
        (ω.1.card : ℝ) = ∑ u : S, if u ∈ ω.1 then (1 : ℝ) else 0 := by
      intro ω
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hcard_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_product]
    calc
      ∑ A ∈ ΩV, ∑ B ∈ ΩE,
          prodBerWeight pV Finset.univ A * prodBerWeight pE G.edgeFinset B *
            (if u ∈ A then (1 : ℝ) else 0)
        = (∑ A ∈ ΩV, prodBerWeight pV Finset.univ A * (if u ∈ A then (1 : ℝ) else 0)) *
            (∑ B ∈ ΩE, prodBerWeight pE G.edgeFinset B) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by ring
      _ = pV u * 1 := by rw [sum_prodBerWeight_mem pV (Finset.mem_univ u), sum_prodBerWeight]
      _ = pV u := mul_one _
  have hE_fmid :
      ∑ ω ∈ Ω, W ω * (∑ u ∈ ω.1, pDeg u * f u) = ∑ u : S, pV u * pDeg u * f u := by
    have hf_eq : ∀ ω : Finset S × Finset (Sym2 S),
        ∑ u ∈ ω.1, pDeg u * f u = ∑ u : S, (if u ∈ ω.1 then (1 : ℝ) else 0) * (pDeg u * f u) := by
      intro ω
      trans ∑ u : S, if u ∈ ω.1 then pDeg u * f u else 0
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp_rw [hf_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_product]
    calc
      ∑ A ∈ ΩV, ∑ B ∈ ΩE,
          prodBerWeight pV Finset.univ A * prodBerWeight pE G.edgeFinset B *
            ((if u ∈ A then (1 : ℝ) else 0) * (pDeg u * f u))
        = (∑ A ∈ ΩV, prodBerWeight pV Finset.univ A * (if u ∈ A then (1 : ℝ) else 0)) *
            (∑ B ∈ ΩE, prodBerWeight pE G.edgeFinset B) * (pDeg u * f u) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun B _ => by ring
      _ = pV u * 1 * (pDeg u * f u) := by
          rw [sum_prodBerWeight_mem pV (Finset.mem_univ u), sum_prodBerWeight]
      _ = pV u * pDeg u * f u := by ring
  have hE_abs : ∀ u : S,
      ∑ ω ∈ Ω, W ω * (if u ∈ ω.1 then |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)| else 0) ≤
        Real.sqrt (2 * ε * (D : ℝ)) := by
    intro u
    let g (ω : Finset S × Finset (Sym2 S)) : ℝ :=
      if u ∈ ω.1 then (randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ) else 0
    have habs_eq : ∀ ω ∈ Ω,
        W ω * (if u ∈ ω.1 then |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)| else 0) =
        W ω * |g ω| := by
      intro ω _
      dsimp only [g]
      by_cases hu : u ∈ ω.1
      · simp only [hu, ↓reduceIte]
      · simp only [hu, ↓reduceIte, abs_zero]
    have hsq_eq : ∀ ω ∈ Ω,
        W ω * (g ω) ^ 2 =
        W ω * (if u ∈ ω.1 then ((randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)) ^ 2 else 0) := by
      intro ω _
      dsimp only [g]
      by_cases hu : u ∈ ω.1
      · simp only [hu, ↓reduceIte]
      · simp only [hu, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
    have hvar_le :
        ∑ ω ∈ Ω, W ω *
            (if u ∈ ω.1 then ((randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)) ^ 2 else 0) ≤
          2 * ε * (D : ℝ) := by
      rw [randDeg_variance_eq G pV pDeg pE hpE_key u]
      have hdeg_le : (G.degree u : ℝ) ≤ (D : ℝ) := by linarith [(hdegf u).2, hf0 u]
      have hpV_le1 : pV u ≤ 1 := (hpV_bounds u).2
      have hpD_le1 : pDeg u ≤ 1 := le_trans (hpDeg_bounds u).2 h1mε_le1
      have hpD_nn : 0 ≤ pDeg u := le_trans (sq_nonneg _) (hpDeg_bounds u).1
      have h1mpD : 1 - pDeg u ≤ 2 * ε := by nlinarith [(hpDeg_bounds u).1]
      have hprod_le : pV u * pDeg u * (1 - pDeg u) ≤ 2 * ε := by
        have h1 : pV u * pDeg u ≤ 1 := by nlinarith [hpV_nonneg u]
        have h2 : 0 ≤ 1 - pDeg u := sub_nonneg.mpr hpD_le1
        nlinarith
      have hdeg_nn : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [Finset.sum_congr rfl habs_eq]
    calc
      ∑ ω ∈ Ω, W ω * |g ω| ≤ Real.sqrt (∑ ω ∈ Ω, W ω * (g ω) ^ 2) :=
        weighted_abs_le_sqrt_sq hW_nonneg hW_sum
      _ = Real.sqrt (∑ ω ∈ Ω, W ω *
            (if u ∈ ω.1 then ((randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)) ^ 2 else 0)) := by
          rw [Finset.sum_congr rfl hsq_eq]
      _ ≤ Real.sqrt (2 * ε * (D : ℝ)) := Real.sqrt_le_sqrt hvar_le
  have hE_abs_sum :
      ∑ ω ∈ Ω, W ω * (∑ u ∈ ω.1, |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)|) ≤
        (S.card : ℝ) * Real.sqrt (2 * ε * (D : ℝ)) := by
    have hrew : ∀ ω : Finset S × Finset (Sym2 S),
        ∑ u ∈ ω.1, |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)| =
        ∑ u : S, if u ∈ ω.1 then |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)| else 0 := by
      intro ω
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hrew, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ u : S, ∑ ω ∈ Ω,
          W ω * (if u ∈ ω.1 then |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)| else 0)
        ≤ ∑ _u : S, Real.sqrt (2 * ε * (D : ℝ)) := Finset.sum_le_sum fun u _ => hE_abs u
      _ = (S.card : ℝ) * Real.sqrt (2 * ε * (D : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hpV_sum_ge : (1 - ε) * (S.card : ℝ) ≤ ∑ u : S, pV u := by
    calc
      (1 - ε) * (S.card : ℝ) = ∑ _u : S, (1 - ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u : S, pV u := Finset.sum_le_sum fun u _ => (hpV_bounds u).1
  have hfmid_bound :
      ∑ u : S, pV u * pDeg u * f u ≤ (η / (1 - ε)) * (D' : ℝ) * (∑ u : S, pV u) := by
    by_cases hh : hasH = true
    · have hprod_eq : ∀ u : S, pV u * pDeg u = (1 - ε) ^ 2 := by
        intro u; dsimp only [pV, pDeg]; by_cases hu : isH u = true <;> simp [hh, hu, sq]
      calc
        ∑ u : S, pV u * pDeg u * f u = (1 - ε) ^ 2 * ∑ u : S, f u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hprod_eq u]
        _ ≤ (1 - ε) ^ 2 * (η * (D : ℝ) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hfsum (sq_nonneg _)
        _ = (η / (1 - ε)) * ((1 - ε) ^ 2 * (D : ℝ)) * ((1 - ε) * (S.card : ℝ)) := by
            field_simp [ne_of_gt h1mε_pos]
        _ ≤ (η / (1 - ε)) * (D' : ℝ) * (∑ u : S, pV u) := by
            have h1 : (η / (1 - ε)) * ((1 - ε) ^ 2 * (D : ℝ)) ≤ (η / (1 - ε)) * (D' : ℝ) :=
              mul_le_mul_of_nonneg_left hD'ge (div_nonneg hη0 (le_of_lt h1mε_pos))
            have h2 : 0 ≤ (η / (1 - ε)) * (D' : ℝ) :=
              mul_nonneg (div_nonneg hη0 (le_of_lt h1mε_pos)) (le_of_lt hD'pos)
            exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity))
              (mul_le_mul_of_nonneg_left hpV_sum_ge h2)
    · have hUH_emp : ¬ UH.Nonempty := by simpa [hasH] using hh
      have hprod_eq : ∀ u : S, pV u * pDeg u = 1 - ε := by
        intro u
        have hu_false : isH u = false := by
          cases h : isH u
          · rfl
          · exact False.elim (hUH_emp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩)
        simp [pV, pDeg, hh, hu_false]
      have hpV_sum_eq : ∑ u : S, pV u = (S.card : ℝ) := by
        have hpV1 : ∀ u : S, pV u = 1 := fun u => by simp [pV, hh]
        simp [hpV1]
      calc
        ∑ u : S, pV u * pDeg u * f u = (1 - ε) * ∑ u : S, f u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hprod_eq u]
        _ ≤ (1 - ε) * (η * (D : ℝ) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hfsum (le_of_lt h1mε_pos)
        _ = (η / (1 - ε)) * ((1 - ε) ^ 2 * (D : ℝ)) * (S.card : ℝ) := by
            field_simp [ne_of_gt h1mε_pos]
        _ ≤ (η / (1 - ε)) * (D' : ℝ) * (∑ u : S, pV u) := by
            rw [hpV_sum_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hD'ge (div_nonneg hη0 (le_of_lt h1mε_pos)))
              (Nat.cast_nonneg _)
  have herr_bound :
      2 * ((S.card : ℝ) * Real.sqrt (2 * ε * (D : ℝ))) ≤
        ((2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ))) *
          (D' : ℝ) * (∑ u : S, pV u) := by
    have hcoeff_nn : 0 ≤ (2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ)) := by
      positivity
    calc
      2 * ((S.card : ℝ) * Real.sqrt (2 * ε * (D : ℝ)))
        = ((2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ))) *
            ((1 - ε) ^ 2 * (D : ℝ)) * ((1 - ε) * (S.card : ℝ)) := by
          field_simp [ne_of_gt h1mε_pos, ne_of_gt hDpos]
      _ ≤ ((2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ))) *
            (D' : ℝ) * ((1 - ε) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD'ge hcoeff_nn) (by positivity)
      _ ≤ ((2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ))) *
            (D' : ℝ) * (∑ u : S, pV u) :=
          mul_le_mul_of_nonneg_left hpV_sum_ge (mul_nonneg hcoeff_nn (le_of_lt hD'pos))
  let Φ (ω : Finset S × Finset (Sym2 S)) : ℝ :=
    (∑ u ∈ ω.1, pDeg u * f u) +
    2 * (∑ u ∈ ω.1, |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)|) -
    η' * (D' : ℝ) * (ω.1.card : ℝ)
  have hE_Φ : ∑ ω ∈ Ω, W ω * Φ ω ≤ 0 := by
    have hsplit :
        ∑ ω ∈ Ω, W ω * Φ ω =
        (∑ ω ∈ Ω, W ω * (∑ u ∈ ω.1, pDeg u * f u)) +
        2 * (∑ ω ∈ Ω, W ω * (∑ u ∈ ω.1, |(randDeg G ω u : ℝ) - pDeg u * (G.degree u : ℝ)|)) -
        η' * (D' : ℝ) * (∑ ω ∈ Ω, W ω * (ω.1.card : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by dsimp only [Φ]; ring
    rw [hsplit, hE_fmid, hE_card]
    have hη'expand :
        η' * (D' : ℝ) * (∑ u : S, pV u) =
        (η / (1 - ε)) * (D' : ℝ) * (∑ u : S, pV u) +
        ((2 * Real.sqrt (2 * ε * (D : ℝ))) / ((1 - ε) ^ 3 * (D : ℝ))) *
          (D' : ℝ) * (∑ u : S, pV u) := by dsimp only [η']; ring
    linarith
  have hex_ω : ∃ ω ∈ Ω, 0 < W ω ∧ Φ ω ≤ 0 := by
    by_contra hall
    push Not at hall
    have hex_pos : ∃ ω ∈ Ω, 0 < W ω := by
      by_contra h0
      push Not at h0
      have hsum0 : ∑ ω ∈ Ω, W ω = 0 :=
        Finset.sum_eq_zero fun ω hω => le_antisymm (h0 ω hω) (hW_nonneg ω hω)
      linarith [hW_sum]
    rcases hex_pos with ⟨ω0, hω0, hW0⟩
    have hstrict : 0 < ∑ ω ∈ Ω, W ω * Φ ω := by
      refine Finset.sum_pos' ?_ ⟨ω0, hω0, mul_pos hW0 (hall ω0 hω0 hW0)⟩
      intro ω hω
      rcases lt_or_eq_of_le (hW_nonneg ω hω) with hpos | heq
      · exact le_of_lt (mul_pos hpos (hall ω hω hpos))
      · rw [← heq, zero_mul]
    linarith
  rcases hex_ω with ⟨⟨A, B⟩, _, hWpos, hΦle⟩
  have hAne : A.Nonempty := by
    rcases hu0_exists with ⟨u0, hu0⟩
    refine ⟨u0, ?_⟩
    by_contra hu0A
    have hu0sdiff : u0 ∈ (Finset.univ : Finset S) \ A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u0, hu0A⟩
    have hprod0 : ∏ i ∈ (Finset.univ : Finset S) \ A, (1 - pV i) = 0 :=
      Finset.prod_eq_zero hu0sdiff (by rw [hu0, sub_self])
    have hW0 : W (A, B) = 0 := by
      dsimp only [W, prodBerWeight]
      rw [hprod0, mul_zero, zero_mul]
    linarith
  exact build_post_step_subgraph G f pDeg hGsub hf0
    (fun u => le_trans (sq_nonneg _) (hpDeg_bounds u).1) hmu_bounds hAne
    (by dsimp only [Φ] at hΦle; linarith)

end OneStepRegularize

/-! ### Part 4: Main Theorem -/

section MainTheorem

lemma phase0_greedy_core {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G0 : SimpleGraph V) [DecidableRel G0.Adj] {lam d : ℝ}
    (hlam : 1 ≤ lam) (hd : 1 ≤ d)
    (hmax : ∀ v : V, (G0.degree v : ℝ) ≤ lam * d)
    (havg : d * (Fintype.card V : ℝ) ≤ 2 * (G0.edgeFinset.card : ℝ)) :
    HasGoodSubgraph G0 (Nat.ceil (lam * d)) (1 - 1 / (8 * lam)) 0 := by
  let indG (S : Finset V) : SimpleGraph S :=
    { Adj := fun u v => G0.Adj u.1 v.1
      symm := ⟨fun _ _ h => G0.symm.symm _ _ h⟩
      loopless := ⟨fun u h => G0.loopless.irrefl u.1 h⟩ }
  let : ∀ S : Finset V, DecidableRel (indG S).Adj :=
    fun _ u v => inferInstanceAs (Decidable (G0.Adj u.1 v.1))
  let score (S : Finset V) : ℝ :=
    2 * ((indG S).edgeFinset.card : ℝ) - (d / 2) * (S.card : ℝ)
  have hpow_ne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨Finset.univ, Finset.mem_univ _⟩
  rcases Finset.exists_max_image (Finset.univ : Finset (Finset V)) score hpow_ne with
    ⟨S, _, hSmax⟩
  have hscore_univ : (d / 2) * (Fintype.card V : ℝ) ≤ score Finset.univ := by
    have hedge_eq : (indG Finset.univ).edgeFinset.card = G0.edgeFinset.card := by
      let eV : (Finset.univ : Finset V) ≃ V :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, Finset.mem_univ v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Finset.card_bij (fun e _ => Sym2.map eV e) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with | _ x y => exact he
      · intro _ _ _ _ heq; exact Sym2.map.injective eV.injective heq
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        refine ⟨Sym2.map eV.symm e, ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with | _ x y => exact he
        · rw [Sym2.map_map]
          have hcomp : (eV : ↥(Finset.univ : Finset V) → V) ∘ eV.symm = fun x => x := rfl
          rw [hcomp, Sym2.map_id']; rfl
    dsimp only [score]
    rw [hedge_eq, Finset.card_univ]
    linarith
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hscore_pos : 0 < score S := by
    have h1 := hSmax Finset.univ (Finset.mem_univ _)
    nlinarith
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : score S = 0 := by
      subst hemp
      have he0 : (indG ∅).edgeFinset = ∅ := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with | _ x _ => exact False.elim (Finset.notMem_empty x.1 x.2)
      dsimp only [score]
      rw [he0, Finset.card_empty, Finset.card_empty]
      simp
    linarith
  have hdeg_ge : ∀ u : S, d / 4 ≤ ((indG S).degree u : ℝ) := by
    intro u
    let S' : Finset V := S.erase u.1
    have hmax_u : score S' ≤ score S := hSmax S' (Finset.mem_univ _)
    have hcardS' : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem u.2, Nat.cast_sub (Finset.one_le_card.mpr ⟨u.1, u.2⟩),
        Nat.cast_one]
    have hedge_rel : (indG S').edgeFinset.card + (indG S).degree u = (indG S).edgeFinset.card := by
      let emb : S' ↪ S :=
        ⟨fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
          fun _ _ h => Subtype.ext (congrArg (fun z : S => z.1) h)⟩
      let embSym2 : Sym2 S' ↪ Sym2 S := ⟨Sym2.map emb, Sym2.map.injective emb.injective⟩
      let E1 : Finset (Sym2 S) := (indG S').edgeFinset.map embSym2
      let E2 : Finset (Sym2 S) := (indG S).incidenceFinset u
      have hdisj : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_map.mp he1 with ⟨e', _, rfl⟩
        rw [SimpleGraph.mem_incidenceFinset] at he2
        induction e' using Sym2.ind with
        | _ x y =>
          have hmem : u ∈ s(emb x, emb y) := he2.2
          simp only [Sym2.mem_iff] at hmem
          rcases hmem with h1 | h2
          · exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h1).symm
          · exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h2).symm
      have hunion : E1 ∪ E2 = (indG S).edgeFinset := by
        ext e
        simp only [Finset.mem_union, E1, E2, Finset.mem_map, SimpleGraph.mem_incidenceFinset,
          SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ x y =>
          constructor
          · rintro (⟨e', he', heq⟩ | ⟨hadj, _⟩)
            · induction e' using Sym2.ind with
              | _ a b =>
                have hadj : G0.Adj a.1 b.1 := he'
                have hpair : s(emb a, emb b) = s(x, y) := heq
                change G0.Adj x.1 y.1
                rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← congrArg (fun z : S => z.1) h1, ← congrArg (fun z : S => z.1) h2]
                  exact hadj
                · rw [← congrArg (fun z : S => z.1) h1, ← congrArg (fun z : S => z.1) h2]
                  exact G0.symm.symm _ _ hadj
            · exact hadj
          · intro hadj
            by_cases hu : u ∈ s(x, y)
            · exact Or.inr ⟨hadj, hu⟩
            · left
              have hxne : x.1 ≠ u.1 := fun h => hu (by
                rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext h).symm)
              have hyne : y.1 ≠ u.1 := fun h => hu (by
                rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext h).symm)
              refine ⟨s(⟨x.1, Finset.mem_erase.mpr ⟨hxne, x.2⟩⟩,
                ⟨y.1, Finset.mem_erase.mpr ⟨hyne, y.2⟩⟩), hadj, rfl⟩
      have hcard_u := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_map, SimpleGraph.card_incidenceFinset_eq_degree] at hcard_u
      exact hcard_u.symm
    have hedge_real :
        ((indG S').edgeFinset.card : ℝ) = ((indG S).edgeFinset.card : ℝ) - ((indG S).degree u : ℝ) := by
      have hcast : ((indG S').edgeFinset.card : ℝ) + ((indG S).degree u : ℝ) =
          ((indG S).edgeFinset.card : ℝ) := by exact_mod_cast hedge_rel
      linarith
    dsimp only [score] at hmax_u
    rw [hedge_real, hcardS'] at hmax_u
    linarith
  set D0 : ℕ := Nat.ceil (lam * d)
  have hD0_ge : lam * d ≤ (D0 : ℝ) := Nat.le_ceil _
  have hD0_lt : (D0 : ℝ) < lam * d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD0_le2 : (D0 : ℝ) ≤ 2 * lam * d := by nlinarith
  refine ⟨S, indG S, inferInstance, fun _ => 0, hSne, fun _ _ h => h, fun _ => le_rfl, ?_, by simp⟩
  intro u
  rw [add_zero]
  constructor
  · have h1 : (1 - (1 - 1 / (8 * lam))) * (D0 : ℝ) = (D0 : ℝ) / (8 * lam) := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    have hdu := hdeg_ge u
    nlinarith
  · have hdeg_le_G0 : (indG S).degree u ≤ G0.degree u.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro x hx; rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
      · intro _ _ _ _ hxy; exact Subtype.ext hxy
    have hcast : ((indG S).degree u : ℝ) ≤ (G0.degree u.1 : ℝ) := by exact_mod_cast hdeg_le_G0
    exact le_trans hcast (le_trans (hmax u.1) hD0_ge)

lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (- (2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg]
  have hpos : 0 < 1 + 2 * x := by linarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hinv : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos hexp
  have halg : (1 + 2 * x)⁻¹ ≤ 1 - x := by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
  exact le_trans hinv halg

lemma prod_range_le_prod_range {f g : ℕ → ℝ} (m : ℕ)
    (hf0 : ∀ j < m, 0 ≤ f j) (hfg : ∀ j < m, f j ≤ g j) :
    ∏ j ∈ Finset.range m, f j ≤ ∏ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hih := ih (fun j hj => hf0 j (Nat.lt_succ_of_lt hj))
      (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
    have hnn : 0 ≤ ∏ j ∈ Finset.range m, f j :=
      Finset.prod_nonneg fun j hj => hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    exact mul_le_mul hih (hfg m (Nat.lt_succ_self m)) (hf0 m (Nat.lt_succ_self m))
      (le_trans hnn hih)

lemma phase2_prod_bounds (m : ℕ) :
    (1 / 9 : ℝ) ≤ ∏ j ∈ Finset.range m, (1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j) ∧
    ∏ j ∈ Finset.range m, (1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j) ≤ 1 := by
  constructor
  · have hsum_eps : ∑ j ∈ Finset.range m, ((1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j) ≤ 1 := by
      have hgeom : ∑ j ∈ Finset.range m, (25 / 36 : ℝ) ^ j ≤ 36 / 11 := by
        have hid : (∑ j ∈ Finset.range m, (25 / 36 : ℝ) ^ j) * (1 - 25 / 36 : ℝ) =
            1 - (25 / 36 : ℝ) ^ m := by
          induction m with
          | zero => simp
          | succ k ihk => rw [Finset.sum_range_succ, add_mul, ihk, pow_succ]; ring
        have hnn : (0 : ℝ) ≤ (25 / 36 : ℝ) ^ m := by positivity
        nlinarith
      rw [← Finset.mul_sum]
      linarith
    have hexp_le :
        Real.exp (- (2 * ∑ j ∈ Finset.range m, ((1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j))) ≤
        ∏ j ∈ Finset.range m, (1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine prod_range_le_prod_range m (fun _ _ => le_of_lt (Real.exp_pos _)) (fun j _ => ?_)
      have h1 : (25 / 36 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact exp_neg_two_mul_le (by positivity) (by linarith)
    have hexp2 : (1 / 9 : ℝ) ≤ Real.exp (- 2) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    exact le_trans hexp2 (le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_le)
  · have h1 := prod_range_le_prod_range (f := fun j => 1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j)
      (g := fun _ => (1 : ℝ)) m
      (fun j _ => by
        have : (25 / 36 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith)
      (fun j _ => by
        have : 0 ≤ (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j := by positivity
        linarith)
    simpa using h1

lemma phase1_iter {V : Type*} [Fintype V] [DecidableEq V] {G0 : SimpleGraph V}
    {lam : ℝ} (hlam : 1 ≤ lam) {D0 : ℕ}
    (hinit : HasGoodSubgraph G0 D0 (1 - 1 / (8 * lam)) 0) :
    ∀ k : ℕ, 100 * lam ≤ (4 / 9 : ℝ) ^ k * (D0 : ℝ) →
      ∃ (Dk : ℕ) (γk ηk : ℝ),
        (4 / 9 : ℝ) ^ k * (D0 : ℝ) ≤ (Dk : ℝ) ∧
        (Dk : ℝ) ≤ (D0 : ℝ) ∧
        1 - γk ≥ min (1 / 2) ((5 / 4 : ℝ) ^ k / (8 * lam)) ∧
        γk ≤ 1 ∧
        0 ≤ ηk ∧
        ηk ≤ (2 : ℝ) ^ k * (20 / Real.sqrt ((4 / 9 : ℝ) ^ k * (D0 : ℝ))) ∧
        HasGoodSubgraph G0 Dk γk ηk := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨D0, 1 - 1 / (8 * lam), 0, by simp, le_rfl, ?_, ?_, le_rfl, by positivity, hinit⟩
    · simp only [sub_sub_cancel, pow_zero, ge_iff_le]
      exact min_le_right _ _
    · have : 0 < 1 / (8 * lam) := by positivity
      linarith
  | succ k ih =>
    intro hD_ge
    have hD_ge_k : 100 * lam ≤ (4 / 9 : ℝ) ^ k * (D0 : ℝ) := by
      have hpow : (4 / 9 : ℝ) ^ (k + 1) ≤ (4 / 9 : ℝ) ^ k := by
        rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (4 / 9 : ℝ) ^ k by positivity]
      nlinarith [show (0 : ℝ) ≤ (D0 : ℝ) from Nat.cast_nonneg _]
    rcases ih hD_ge_k with ⟨Dk, γk, ηk, hDk_ge, hDk_le, hγk_low, hγk_le1, hηk0, hηk_le, hstatek⟩
    have hDk_ge100 : 100 * lam ≤ (Dk : ℝ) := le_trans hD_ge_k hDk_ge
    have hDk_pos : (0 : ℝ) < (Dk : ℝ) := by linarith
    have hDk1 : 1 ≤ Dk := by exact_mod_cast (show (1 : ℝ) ≤ (Dk : ℝ) by linarith)
    have hstep := one_step_regularize hDk1 hγk_le1 hηk0 (ε := 1 / 3) (by norm_num) (by norm_num) hstatek
    set Dk1 : ℕ := Nat.ceil ((1 - (1 / 3 : ℝ)) ^ 2 * (Dk : ℝ))
    set γk1 : ℝ := max (1 / 3 : ℝ) ((γk - 1 / 3) / (1 - 1 / 3)) +
      1 / ((1 - (1 / 3 : ℝ)) ^ 2 * (Dk : ℝ))
    set ηk1 : ℝ := ηk / (1 - (1 / 3 : ℝ)) +
      (2 * Real.sqrt (2 * (1 / 3 : ℝ) * (Dk : ℝ))) / ((1 - (1 / 3 : ℝ)) ^ 3 * (Dk : ℝ))
    have hDk1_ge : (4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ) ≤ (Dk1 : ℝ) := by
      have hceil : (4 / 9 : ℝ) * (Dk : ℝ) ≤ (Dk1 : ℝ) := by
        have heq : (1 - (1 / 3 : ℝ)) ^ 2 = 4 / 9 := by norm_num
        dsimp only [Dk1]; rw [heq]; exact Nat.le_ceil _
      rw [pow_succ]; nlinarith
    have hDk1_le : (Dk1 : ℝ) ≤ (D0 : ℝ) := by
      have hceil_le : Dk1 ≤ Dk := by
        dsimp only [Dk1]; rw [Nat.ceil_le]
        have : (1 - (1 / 3 : ℝ)) ^ 2 = 4 / 9 := by norm_num
        rw [this]; linarith
      exact le_trans (by exact_mod_cast hceil_le) hDk_le
    have hγk1_low : 1 - γk1 ≥ min (1 / 2) ((5 / 4 : ℝ) ^ (k + 1) / (8 * lam)) := by
      have hraw :
          1 - max (1 / 3 : ℝ) ((γk - 1 / 3) / (1 - 1 / 3)) =
            min (2 / 3 : ℝ) ((3 / 2 : ℝ) * (1 - γk)) := by
        have h1 : 1 - (γk - 1 / 3) / (1 - 1 / 3) = (3 / 2 : ℝ) * (1 - γk) := by ring
        rw [one_sub_max, h1]; norm_num
      have hcorr : 1 / ((1 - (1 / 3 : ℝ)) ^ 2 * (Dk : ℝ)) = 9 / (4 * (Dk : ℝ)) := by
        have : (1 - (1 / 3 : ℝ)) ^ 2 = 4 / 9 := by norm_num
        rw [this]; field_simp [ne_of_gt hDk_pos]
      have hcorr_le : 9 / (4 * (Dk : ℝ)) ≤ 1 / (40 * lam) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h1m : 1 - γk1 = min (2 / 3 : ℝ) ((3 / 2 : ℝ) * (1 - γk)) - 9 / (4 * (Dk : ℝ)) := by
        dsimp only [γk1]; rw [← sub_sub, hraw, hcorr]
      rw [ge_iff_le, h1m]
      refine le_sub_iff_add_le.mpr (le_min ?_ ?_)
      · have h1 : min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ (k + 1) / (8 * lam)) ≤ 1 / 2 := min_le_left _ _
        have h2 : 1 / (40 * lam) ≤ 1 / 6 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · rcases le_or_gt (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ k / (8 * lam)) with hbig | hsmall
        · have hmin1 : min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ k / (8 * lam)) = 1 / 2 := min_eq_left hbig
          have h1m_ge : 1 / 2 ≤ 1 - γk := by linarith
          have hgoal_le : min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ (k + 1) / (8 * lam)) ≤ 1 / 2 :=
            min_le_left _ _
          have h2 : 1 / (40 * lam) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        · have hmin1 : min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ k / (8 * lam)) = (5 / 4 : ℝ) ^ k / (8 * lam) :=
            min_eq_right (le_of_lt hsmall)
          have h1m_ge : (5 / 4 : ℝ) ^ k / (8 * lam) ≤ 1 - γk := by linarith
          have hgoal_le :
              min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ (k + 1) / (8 * lam)) ≤
                (5 / 4 : ℝ) ^ (k + 1) / (8 * lam) := min_le_right _ _
          have hpow1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hcorr2 : 9 / (4 * (Dk : ℝ)) ≤ (1 / 4 : ℝ) * ((5 / 4 : ℝ) ^ k / (8 * lam)) := by
            have hstep_c : 1 / (40 * lam) ≤ (1 / 4 : ℝ) * (1 / (8 * lam)) := by
              rw [show (1 / 4 : ℝ) * (1 / (8 * lam)) = 1 / (32 * lam) by ring,
                div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
            have hstep_d : (1 / 4 : ℝ) * (1 / (8 * lam)) ≤
                (1 / 4 : ℝ) * ((5 / 4 : ℝ) ^ k / (8 * lam)) := by gcongr
            linarith
          have hpow_succ : (5 / 4 : ℝ) ^ (k + 1) / (8 * lam) =
              (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ k / (8 * lam)) := by rw [pow_succ]; ring
          linarith
    have hγk1_le1 : γk1 ≤ 1 := by
      have : 0 ≤ min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ (k + 1) / (8 * lam)) :=
        le_min (by norm_num) (by positivity)
      linarith
    have hηk1_nn : 0 ≤ ηk1 := by dsimp only [ηk1]; positivity
    have hηk1_le : ηk1 ≤ (2 : ℝ) ^ (k + 1) * (20 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ))) := by
      have hterm1 : ηk / (1 - (1 / 3 : ℝ)) ≤
          (3 / 2 : ℝ) * ((2 : ℝ) ^ k * (20 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)))) := by
        have hsqrt_mono :
            Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) ≤
            Real.sqrt ((4 / 9 : ℝ) ^ k * (D0 : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (4 / 9 : ℝ) ^ k * (D0 : ℝ) by positivity]
        have hinv_mono :
            20 / Real.sqrt ((4 / 9 : ℝ) ^ k * (D0 : ℝ)) ≤
            20 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsqrt_mono
        have heq : ηk / (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ) * ηk := by ring
        rw [heq]
        have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        nlinarith
      have hterm2 :
          (2 * Real.sqrt (2 * (1 / 3 : ℝ) * (Dk : ℝ))) / ((1 - (1 / 3 : ℝ)) ^ 3 * (Dk : ℝ)) ≤
            10 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) := by
        have hsqrt_le : Real.sqrt (2 * (1 / 3 : ℝ) * (Dk : ℝ)) ≤ Real.sqrt (Dk : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        have hdiv_sqrt : Real.sqrt (Dk : ℝ) / (Dk : ℝ) = 1 / Real.sqrt (Dk : ℝ) := by
          have hspos : 0 < Real.sqrt (Dk : ℝ) := Real.sqrt_pos.mpr hDk_pos
          rw [div_eq_div_iff (ne_of_gt hDk_pos) (ne_of_gt hspos), one_mul,
            Real.mul_self_sqrt (le_of_lt hDk_pos)]
        have hc : (1 - (1 / 3 : ℝ)) ^ 3 = 8 / 27 := by norm_num
        have h1 :
            (2 * Real.sqrt (2 * (1 / 3 : ℝ) * (Dk : ℝ))) / ((1 - (1 / 3 : ℝ)) ^ 3 * (Dk : ℝ)) ≤
            (2 * Real.sqrt (Dk : ℝ)) / ((8 / 27 : ℝ) * (Dk : ℝ)) := by rw [hc]; gcongr
        have h2 : (2 * Real.sqrt (Dk : ℝ)) / ((8 / 27 : ℝ) * (Dk : ℝ)) =
            (27 / 4 : ℝ) / Real.sqrt (Dk : ℝ) := by
          have hrew : (2 * Real.sqrt (Dk : ℝ)) / ((8 / 27 : ℝ) * (Dk : ℝ)) =
              (27 / 4 : ℝ) * (Real.sqrt (Dk : ℝ) / (Dk : ℝ)) := by ring
          rw [hrew, hdiv_sqrt]; ring
        have hsm : Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) ≤ Real.sqrt (Dk : ℝ) :=
          Real.sqrt_le_sqrt (le_trans (by
            rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (4 / 9 : ℝ) ^ k * (D0 : ℝ) by positivity])
            hDk_ge)
        have h3 : (27 / 4 : ℝ) / Real.sqrt (Dk : ℝ) ≤
            10 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) := by
          calc
            (27 / 4 : ℝ) / Real.sqrt (Dk : ℝ)
              ≤ (27 / 4 : ℝ) / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) :=
                div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsm
            _ ≤ 10 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) := by gcongr; norm_num
        linarith
      set R : ℝ := 20 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ))
      have hhalfR : 10 / Real.sqrt ((4 / 9 : ℝ) ^ (k + 1) * (D0 : ℝ)) = R / 2 := by
        dsimp only [R]; ring
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hRnn : 0 ≤ R := by positivity
      have ht2 :
          (2 * Real.sqrt (2 * (1 / 3 : ℝ) * (Dk : ℝ))) / ((1 - (1 / 3 : ℝ)) ^ 3 * (Dk : ℝ)) ≤
          (1 / 2 : ℝ) * ((2 : ℝ) ^ k * R) := by nlinarith only [hterm2, hhalfR, h2k_ge1, hRnn]
      have h2R : (2 : ℝ) ^ k * 2 * R = 2 * ((2 : ℝ) ^ k * R) := by ring
      dsimp only [ηk1]
      rw [pow_succ (2 : ℝ) k]
      linarith only [hterm1, ht2, h2R]
    exact ⟨Dk1, γk1, ηk1, hDk1_ge, hDk1_le, hγk1_low, hγk1_le1, hηk1_nn, hηk1_le, hstep⟩

lemma phase2_step_bounds {Ds Dt : ℝ} {γt : ℝ} {t : ℕ}
    (hDs : (10 ^ 6 : ℝ) ≤ Ds) (hDt_ge : Ds / 100 ≤ Dt)
    (hγt : γt ≤ (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ t)
    (hgt : Ds ^ (-(1 / 4 : ℝ)) < (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ t) :
    let ε : ℝ := (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ t
    max ε ((γt - ε) / (1 - ε)) + 1 / ((1 - ε) ^ 2 * Dt) ≤ (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ (t + 1) ∧
    (2 * Real.sqrt (2 * ε * Dt)) / ((1 - ε) ^ 2 * Dt) ≤
      (40 / Real.sqrt Ds) * (5 / 6 : ℝ) ^ t := by
  intro ε
  set g : ℝ := (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ t
  have hpow_le1 : (25 / 36 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by dsimp only [ε]; linarith
  have h1mε_ge : (3 / 4 : ℝ) ≤ 1 - ε := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1m2 : (1 / 2 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
  have hDs_pos : 0 < Ds := by linarith
  have hDt_pos : 0 < Dt := by linarith
  have hg_eq : ε = g / 2 := by dsimp only [ε, g]; ring
  have hg_pos : 0 < g := by positivity
  constructor
  · have hmax_le : max ε ((γt - ε) / (1 - ε)) ≤ (2 / 3 : ℝ) * g := by
      refine max_le (by linarith) ?_
      rw [div_le_iff₀ h1mε_pos]
      have h1 : γt - ε ≤ g / 2 := by linarith
      nlinarith
    have hDs34 : (7200 : ℝ) ≤ Ds ^ (3 / 4 : ℝ) := by
      have hpow4 : (7200 : ℝ) ^ (4 : ℝ) ≤ (Ds ^ (3 / 4 : ℝ)) ^ (4 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hDs_pos)]
        norm_num
        have h3 : (10 ^ 6 : ℝ) ^ (3 : ℕ) ≤ Ds ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hDs 3
        have hcast3 : Ds ^ (3 : ℝ) = Ds ^ (3 : ℕ) := Real.rpow_natCast _ 3
        have hnum : (7200 : ℝ) ^ (4 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (3 : ℕ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        linarith
      have h1 := Real.rpow_le_rpow (by positivity) hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hg_mul_Ds : Ds ^ (3 / 4 : ℝ) ≤ g * Ds := by
      have hrpow : Ds ^ (-(1 / 4 : ℝ)) * Ds = Ds ^ (3 / 4 : ℝ) := by
        calc
          Ds ^ (-(1 / 4 : ℝ)) * Ds = Ds ^ (-(1 / 4 : ℝ)) * Ds ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = Ds ^ (-(1 / 4 : ℝ) + 1) := (Real.rpow_add hDs_pos _ _).symm
          _ = Ds ^ (3 / 4 : ℝ) := by norm_num
      rw [← hrpow]
      exact mul_le_mul_of_nonneg_right (le_of_lt hgt) (le_of_lt hDs_pos)
    have h72 : 72 ≤ g * Dt := by nlinarith
    have hcorr_le : 1 / ((1 - ε) ^ 2 * Dt) ≤ (1 / 36 : ℝ) * g := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsucc : (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ (t + 1) = (25 / 36 : ℝ) * g := by
      dsimp only [g]; rw [pow_succ]; ring
    linarith
  · have hsqrt_split : Real.sqrt (2 * ε * Dt) ≤ (5 / 6 : ℝ) ^ t * Real.sqrt Dt := by
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h2ε : 2 * ε ≤ ((5 / 6 : ℝ) ^ t) ^ 2 := by
        dsimp only [ε]
        rw [← pow_mul, mul_comm t 2, pow_mul, show ((5 / 6 : ℝ) ^ 2) = 25 / 36 by norm_num]
        linarith [show (0 : ℝ) ≤ (25 / 36 : ℝ) ^ t by positivity]
      have hs := Real.sqrt_le_sqrt h2ε
      rwa [Real.sqrt_sq (by positivity)] at hs
    have hdiv_sqrt : Real.sqrt Dt / Dt = 1 / Real.sqrt Dt := by
      have hspos : 0 < Real.sqrt Dt := Real.sqrt_pos.mpr hDt_pos
      rw [div_eq_div_iff (ne_of_gt hDt_pos) (ne_of_gt hspos), one_mul,
        Real.mul_self_sqrt (le_of_lt hDt_pos)]
    have h2 : (2 * Real.sqrt (2 * ε * Dt)) / ((1 - ε) ^ 2 * Dt) ≤
        4 * (5 / 6 : ℝ) ^ t / Real.sqrt Dt := by
      have ha : (2 * Real.sqrt (2 * ε * Dt)) / ((1 - ε) ^ 2 * Dt) ≤
          (2 * ((5 / 6 : ℝ) ^ t * Real.sqrt Dt)) / ((1 / 2 : ℝ) * Dt) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
      have hb : (2 * ((5 / 6 : ℝ) ^ t * Real.sqrt Dt)) / ((1 / 2 : ℝ) * Dt) =
          4 * (5 / 6 : ℝ) ^ t * (Real.sqrt Dt / Dt) := by ring
      rw [hb, hdiv_sqrt, mul_one_div] at ha
      exact ha
    have hsqrt_Dt : Real.sqrt Ds / 10 ≤ Real.sqrt Dt := by
      have h10 : Real.sqrt (Ds / 100) = Real.sqrt Ds / 10 := by
        rw [Real.sqrt_div (le_of_lt hDs_pos)]; norm_num
      rw [← h10]
      exact Real.sqrt_le_sqrt hDt_ge
    have hinv : 1 / Real.sqrt Dt ≤ 10 / Real.sqrt Ds := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hDt_pos) (Real.sqrt_pos.mpr hDs_pos)]
      linarith
    have h3 : 4 * (5 / 6 : ℝ) ^ t / Real.sqrt Dt ≤ (40 / Real.sqrt Ds) * (5 / 6 : ℝ) ^ t := by
      rw [show 4 * (5 / 6 : ℝ) ^ t / Real.sqrt Dt = (4 * (5 / 6 : ℝ) ^ t) * (1 / Real.sqrt Dt)
        by ring,
        show (40 / Real.sqrt Ds) * (5 / 6 : ℝ) ^ t = (4 * (5 / 6 : ℝ) ^ t) * (10 / Real.sqrt Ds)
        by ring]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    exact le_trans h2 h3

lemma phase2_iter {V : Type*} [Fintype V] [DecidableEq V] {G0 : SimpleGraph V}
    {Ds : ℕ} {γs ηs : ℝ}
    (hDs : (10 ^ 6 : ℝ) ≤ (Ds : ℝ))
    (hγs : γs ≤ 1 / 2) (hηs : 0 ≤ ηs)
    (hinit : HasGoodSubgraph G0 Ds γs ηs) :
    ∀ t : ℕ,
      (∀ j < t, (Ds : ℝ) ^ (-(1 / 4 : ℝ)) < (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ j) →
      let prodFac : ℝ := ∏ j ∈ Finset.range t, (1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j)
      ∃ (Dt : ℕ) (γt ηt : ℝ),
        prodFac ^ 2 * (Ds : ℝ) ≤ (Dt : ℝ) ∧
        (Dt : ℝ) ≤ (Ds : ℝ) ∧
        γt ≤ (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ t ∧
        0 ≤ ηt ∧
        ηt * prodFac ≤ ηs + (40 / Real.sqrt (Ds : ℝ)) * ∑ j ∈ Finset.range t, (5 / 6 : ℝ) ^ j ∧
        HasGoodSubgraph G0 Dt γt ηt := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Ds, γs, ηs, by simp, le_rfl, by simpa using hγs, hηs, by simp, hinit⟩
  | succ t ih =>
    intro hcond
    rcases ih (fun j hj => hcond j (Nat.lt_succ_of_lt hj)) with
      ⟨Dt, γt, ηt, hDt_ge, hDt_le, hγt_le, hηt0, hξ_le, hstatet⟩
    set prod_t : ℝ := ∏ j ∈ Finset.range t, (1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j)
    set ε : ℝ := (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ t
    have hε0 : 0 < ε := by positivity
    have hpow_le1 : (25 / 36 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hε1 : ε ≤ 1 / 2 := by dsimp only [ε]; linarith
    have h1mε_pos : 0 < 1 - ε := by linarith
    have hpb := phase2_prod_bounds t
    have hDt_ge100 : (Ds : ℝ) / 100 ≤ (Dt : ℝ) := by
      have hsq : (1 / 100 : ℝ) ≤ prod_t ^ 2 := by nlinarith [hpb.1]
      nlinarith
    have hDt1 : 1 ≤ Dt := by exact_mod_cast (show (1 : ℝ) ≤ (Dt : ℝ) by linarith)
    have hγt_le1 : γt ≤ 1 := by linarith [show (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ t ≤ 1 / 2 by linarith]
    have hstep := one_step_regularize hDt1 hγt_le1 hηt0 hε0 hε1 hstatet
    have haux := phase2_step_bounds hDs hDt_ge100 hγt_le (hcond t (Nat.lt_succ_self t))
    set Dt1 : ℕ := Nat.ceil ((1 - ε) ^ 2 * (Dt : ℝ))
    set γt1 : ℝ := max ε ((γt - ε) / (1 - ε)) + 1 / ((1 - ε) ^ 2 * (Dt : ℝ))
    set ηt1 : ℝ := ηt / (1 - ε) + (2 * Real.sqrt (2 * ε * (Dt : ℝ))) / ((1 - ε) ^ 3 * (Dt : ℝ))
    have hprod_succ :
        ∏ j ∈ Finset.range (t + 1), (1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j) = prod_t * (1 - ε) :=
      Finset.prod_range_succ _ t
    refine ⟨Dt1, γt1, ηt1, ?_, ?_, haux.1, by dsimp only [ηt1]; positivity, ?_, hstep⟩
    · rw [hprod_succ, mul_pow]
      have h1 : prod_t ^ 2 * (1 - ε) ^ 2 * (Ds : ℝ) = (1 - ε) ^ 2 * (prod_t ^ 2 * (Ds : ℝ)) := by
        ring
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_left hDt_ge (sq_nonneg _)) (Nat.le_ceil _)
    · have hceil_le : Dt1 ≤ Dt := by
        dsimp only [Dt1]; rw [Nat.ceil_le]
        have : (1 - ε) ^ 2 ≤ 1 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (Dt : ℝ) from Nat.cast_nonneg _]
      exact le_trans (by exact_mod_cast hceil_le) hDt_le
    · rw [hprod_succ, Finset.sum_range_succ, mul_add]
      have hmul_expand :
          ηt1 * (prod_t * (1 - ε)) =
            ηt * prod_t +
            prod_t * ((2 * Real.sqrt (2 * ε * (Dt : ℝ))) / ((1 - ε) ^ 2 * (Dt : ℝ))) := by
        dsimp only [ηt1]; field_simp [ne_of_gt h1mε_pos]
      rw [hmul_expand]
      have hnn : 0 ≤ (2 * Real.sqrt (2 * ε * (Dt : ℝ))) / ((1 - ε) ^ 2 * (Dt : ℝ)) := by positivity
      have hprod_le :
          prod_t * ((2 * Real.sqrt (2 * ε * (Dt : ℝ))) / ((1 - ε) ^ 2 * (Dt : ℝ))) ≤
            (2 * Real.sqrt (2 * ε * (Dt : ℝ))) / ((1 - ε) ^ 2 * (Dt : ℝ)) := by
        nlinarith [hpb.2]
      linarith [haux.2]

open Classical in
lemma final_near_reg_from_state {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {DK : ℕ} {γK ηK c d : ℝ}
    (hDK_104 : (10 ^ 4 : ℝ) ≤ (DK : ℝ)) (hDK_c : 2 * c * d ≤ (DK : ℝ))
    (hγK_rpow : γK ≤ (DK : ℝ) ^ (-(1 / 4 : ℝ))) (hηK_rpow : ηK ≤ (DK : ℝ) ^ (-(1 / 4 : ℝ)))
    (hstateK : HasGoodSubgraph G DK γK ηK) :
    ∃ (S : Finset V) (H : SimpleGraph S),
      S.Nonempty ∧
      (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
      let d' := (2 * (H.edgeFinset.card : ℝ)) / (S.card : ℝ)
      c * d ≤ d' ∧
      (∀ u : S, (H.degree u : ℝ) ≤ d' + 4 * d' ^ (3 / 4 : ℝ)) := by
  have hDK_pos : (0 : ℝ) < (DK : ℝ) := by linarith only [hDK_104]
  rcases hstateK with ⟨S, H, hdecH, f, hSne, hHsub, hf0, hdegf, hfsum⟩
  have hdecEq : hdecH = Classical.decRel H.Adj := Subsingleton.elim _ _
  subst hdecEq
  refine ⟨S, H, hSne, hHsub, ?_⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  have hsum_deg_eq : (∑ u : S, (H.degree u : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hsum_ge : ((1 - γK) * (DK : ℝ) - ηK * (DK : ℝ)) * (S.card : ℝ) ≤
      2 * (H.edgeFinset.card : ℝ) := by
    have h1 : (1 - γK) * (DK : ℝ) * (S.card : ℝ) ≤ ∑ u : S, ((H.degree u : ℝ) + f u) := by
      calc
        (1 - γK) * (DK : ℝ) * (S.card : ℝ)
          = ∑ _u : S, ((1 - γK) * (DK : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u : S, ((H.degree u : ℝ) + f u) := Finset.sum_le_sum fun u _ => (hdegf u).1
    rw [Finset.sum_add_distrib, hsum_deg_eq] at h1
    linarith only [h1, hfsum]
  set d' : ℝ := (2 * (H.edgeFinset.card : ℝ)) / (S.card : ℝ)
  have hd'_ge_DK : (DK : ℝ) - 2 * (DK : ℝ) ^ (3 / 4 : ℝ) ≤ d' := by
    have h1 : (1 - γK) * (DK : ℝ) - ηK * (DK : ℝ) ≤ d' := by
      dsimp only [d']; rw [le_div_iff₀ hSpos]; exact hsum_ge
    have hrpow34 : (DK : ℝ) ^ (-(1 / 4 : ℝ)) * (DK : ℝ) = (DK : ℝ) ^ (3 / 4 : ℝ) := by
      calc
        (DK : ℝ) ^ (-(1 / 4 : ℝ)) * (DK : ℝ)
          = (DK : ℝ) ^ (-(1 / 4 : ℝ)) * (DK : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (DK : ℝ) ^ (-(1 / 4 : ℝ) + 1) := (Real.rpow_add hDK_pos _ _).symm
        _ = (DK : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have hγDK : γK * (DK : ℝ) ≤ (DK : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← hrpow34]; exact mul_le_mul_of_nonneg_right hγK_rpow (le_of_lt hDK_pos)
    have hηDK : ηK * (DK : ℝ) ≤ (DK : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← hrpow34]; exact mul_le_mul_of_nonneg_right hηK_rpow (le_of_lt hDK_pos)
    linarith only [h1, hγDK, hηDK]
  have h2DK34_le : 2 * (DK : ℝ) ^ (3 / 4 : ℝ) ≤ (DK : ℝ) / 2 := by
    have h4 : (4 : ℝ) ≤ (DK : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow4 : (4 : ℝ) ^ (4 : ℝ) ≤ (DK : ℝ) := by
        have h44 : (4 : ℝ) ^ (4 : ℝ) = (4 : ℝ) ^ (4 : ℕ) := by simp
        linarith only [h44, hDK_104]
      have h1 := Real.rpow_le_rpow (by norm_num) hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have hmul : (DK : ℝ) ^ (1 / 4 : ℝ) * (DK : ℝ) ^ (3 / 4 : ℝ) = (DK : ℝ) := by
      rw [← Real.rpow_add hDK_pos]; norm_num
    nlinarith only [h4, hmul, show (0 : ℝ) ≤ (DK : ℝ) ^ (3 / 4 : ℝ) by positivity]
  have hd'_ge_half : (DK : ℝ) / 2 ≤ d' := by linarith only [hd'_ge_DK, h2DK34_le]
  have hd'_pos : 0 < d' := by linarith only [hd'_ge_half, hDK_pos]
  constructor
  · linarith only [hd'_ge_half, hDK_c]
  · intro u
    have hdu_le_DK : (H.degree u : ℝ) ≤ (DK : ℝ) := by linarith only [(hdegf u).2, hf0 u]
    have hDK34_le : (DK : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * d' ^ (3 / 4 : ℝ) := by
      have h1 : (DK : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * d') ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hDK_pos) (by linarith only [hd'_ge_half]) (by norm_num)
      rw [Real.mul_rpow (by norm_num) (le_of_lt hd'_pos)] at h1
      have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
      exact le_trans h1 (mul_le_mul_of_nonneg_right h234 (by positivity))
    linarith only [hdu_le_DK, hd'_ge_DK, hDK34_le]

open Classical in
/-- **Near-Regularization Theorem (`E4` core, CJMM arXiv:2411.11785)**:
with `C_add = 4` and `α = 3 / 4`, for every `lam ≥ 1` there exist `c, d₀ > 0`
such that every nonempty finite graph `G` with avg degree `≥ d ≥ d₀` and max degree
`≤ lam * d` has a nonempty subgraph `H` on `S ⊆ V` with `d' ≥ c * d` and
`deg_H(u) ≤ d' + C_add * d' ^ α`. -/
theorem cjmm_near_regular_subgraph :
    ∃ (C_add : ℝ) (α : ℝ), 0 < C_add ∧ 0 ≤ α ∧ α < 1 ∧
      ∀ (lam : ℝ), 1 ≤ lam →
        ∃ (c : ℝ) (d₀ : ℝ), 0 < c ∧ 0 < d₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
            (G : SimpleGraph V) [DecidableRel G.Adj]
            (d : ℝ), d₀ ≤ d →
            (∀ v : V, (G.degree v : ℝ) ≤ lam * d) →
            d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
            ∃ (S : Finset V) (H : SimpleGraph S),
              S.Nonempty ∧
              (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
              let d' := (2 * (H.edgeFinset.card : ℝ)) / (S.card : ℝ)
              c * d ≤ d' ∧
              (∀ u : S, (H.degree u : ℝ) ≤ d' + C_add * d' ^ α) := by
  refine ⟨4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
  intro lam hlam
  have hex_M1 : ∃ M1 : ℕ, 4 * lam < (5 / 4 : ℝ) ^ M1 := by
    refine ⟨Nat.ceil (16 * lam), ?_⟩
    have hbern := one_add_mul_le_pow (a := (1 / 4 : ℝ)) (by norm_num) (Nat.ceil (16 * lam))
    have hceil : 16 * lam ≤ (Nat.ceil (16 * lam) : ℝ) := Nat.le_ceil _
    norm_num at hbern
    linarith only [hbern, hceil]
  rcases hex_M1 with ⟨M1, hM1⟩
  set c1 : ℝ := (4 / 9 : ℝ) ^ M1
  have hc1_pos : 0 < c1 := by positivity
  set C1 : ℝ := (2 : ℝ) ^ M1 * (20 / Real.sqrt c1)
  have hC1_pos : 0 < C1 := by positivity
  set M_err : ℝ := 9 * C1 + 2160 / Real.sqrt c1
  have hMerr_pos : 0 < M_err := by positivity
  set c : ℝ := c1 / 200
  have hc_pos : 0 < c := by positivity
  set d0 : ℝ := max (max 1 (10 ^ 6 / c1)) (max (100 * lam / c1) ((M_err * (2 * lam)) ^ 4 + 1))
  have hd0_pos : 0 < d0 := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c, d0, hc_pos, hd0_pos, ?_⟩
  intro V _ _ _ G _ d hd hmax havg
  have hd1 : 1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd_106 : 10 ^ 6 / c1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd_100lam : 100 * lam / c1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd_err : (M_err * (2 * lam)) ^ 4 + 1 ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hph0 := phase0_greedy_core G hlam hd1 hmax havg
  set D0 : ℕ := Nat.ceil (lam * d)
  have hD0_ge_d : d ≤ (D0 : ℝ) := le_trans (by nlinarith only [hlam, hd1]) (Nat.le_ceil (lam * d))
  have hD0_le2lamd : (D0 : ℝ) ≤ 2 * lam * d := by
    have hlt := Nat.ceil_lt_add_one (a := lam * d) (by positivity)
    nlinarith only [hlt, hlam, hd1]
  have hph1_cond : 100 * lam ≤ c1 * (D0 : ℝ) := by
    have h1 : 100 * lam ≤ c1 * d := by
      rw [div_le_iff₀ hc1_pos] at hd_100lam; rw [mul_comm c1 d]; exact hd_100lam
    exact le_trans h1 (mul_le_mul_of_nonneg_left hD0_ge_d (le_of_lt hc1_pos))
  rcases phase1_iter hlam hph0 M1 hph1_cond with
    ⟨Ds, γs, ηs, hDs_ge, hDs_le, hγs_low, _, hηs0, hηs_le, hstates⟩
  have hDs_ge_c1d : c1 * d ≤ (Ds : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hD0_ge_d (le_of_lt hc1_pos)) hDs_ge
  have hDs_ge106 : (10 ^ 6 : ℝ) ≤ (Ds : ℝ) := by
    have h1 : (10 ^ 6 : ℝ) ≤ c1 * d := by
      rw [div_le_iff₀ hc1_pos] at hd_106; rw [mul_comm c1 d]; exact hd_106
    exact le_trans h1 hDs_ge_c1d
  have hDs_pos : (0 : ℝ) < (Ds : ℝ) := by linarith only [hDs_ge106]
  have hγs_le : γs ≤ 1 / 2 := by
    have h1 : 1 / 2 ≤ (5 / 4 : ℝ) ^ M1 / (8 * lam) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hM1]
    rw [min_eq_left h1] at hγs_low
    linarith only [hγs_low]
  have hηs_bound : ηs ≤ C1 / Real.sqrt d := by
    have hsqrt_ge : Real.sqrt c1 * Real.sqrt d ≤ Real.sqrt (c1 * (D0 : ℝ)) := by
      rw [← Real.sqrt_mul (le_of_lt hc1_pos)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD0_ge_d (le_of_lt hc1_pos))
    have h1 : 20 / Real.sqrt (c1 * (D0 : ℝ)) ≤ 20 / (Real.sqrt c1 * Real.sqrt d) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
    have h2 : (2 : ℝ) ^ M1 * (20 / (Real.sqrt c1 * Real.sqrt d)) = C1 / Real.sqrt d := by
      dsimp only [C1]; ring
    exact le_trans hηs_le (le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_of_eq h2))
  have hex_K : ∃ K : ℕ, (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ K ≤ (Ds : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hpos : 0 < 2 * (Ds : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    rcases exists_pow_lt_of_lt_one hpos (show (25 / 36 : ℝ) < 1 by norm_num) with ⟨K, hK⟩
    exact ⟨K, by linarith only [hK]⟩
  let K : ℕ := Nat.find hex_K
  have hK_spec : (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ K ≤ (Ds : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Nat.find_spec hex_K
  have hK_min : ∀ j < K, (Ds : ℝ) ^ (-(1 / 4 : ℝ)) < (1 / 2 : ℝ) * (25 / 36 : ℝ) ^ j :=
    fun j hj => not_le.mp (Nat.find_min hex_K hj)
  rcases phase2_iter hDs_ge106 hγs_le hηs0 hstates K hK_min with
    ⟨DK, γK, ηK, hDK_ge, hDK_le, hγK_le, hηK0, hξK_le, hstateK⟩
  set prodK : ℝ := ∏ j ∈ Finset.range K, (1 - (1 / 4 : ℝ) * (25 / 36 : ℝ) ^ j)
  have hprodK_lb : (1 / 9 : ℝ) ≤ prodK := (phase2_prod_bounds K).1
  have hDK_ge_Ds100 : (Ds : ℝ) / 100 ≤ (DK : ℝ) := by
    have hsq : (1 / 100 : ℝ) ≤ prodK ^ 2 := by nlinarith only [hprodK_lb]
    nlinarith only [hsq, hDK_ge, hDs_pos]
  have hDK_ge_104 : (10 ^ 4 : ℝ) ≤ (DK : ℝ) := by linarith only [hDK_ge_Ds100, hDs_ge106]
  have hDK_pos : (0 : ℝ) < (DK : ℝ) := by linarith only [hDK_ge_104]
  have hDK_le_2lamd : (DK : ℝ) ≤ 2 * lam * d := le_trans hDK_le (le_trans hDs_le hD0_le2lamd)
  have hgeom56 : ∑ j ∈ Finset.range K, (5 / 6 : ℝ) ^ j ≤ 6 := by
    have hid : (∑ j ∈ Finset.range K, (5 / 6 : ℝ) ^ j) * (1 - 5 / 6 : ℝ) =
        1 - (5 / 6 : ℝ) ^ K := by
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, add_mul, ihm, pow_succ]; ring
    linarith only [hid, show (0 : ℝ) ≤ (5 / 6 : ℝ) ^ K by positivity]
  have hηK_le_Merr : ηK ≤ M_err / Real.sqrt d := by
    have hmul : (40 / Real.sqrt (Ds : ℝ)) * ∑ j ∈ Finset.range K, (5 / 6 : ℝ) ^ j ≤
        240 / Real.sqrt (Ds : ℝ) := by
      calc
        (40 / Real.sqrt (Ds : ℝ)) * ∑ j ∈ Finset.range K, (5 / 6 : ℝ) ^ j
          ≤ (40 / Real.sqrt (Ds : ℝ)) * 6 := mul_le_mul_of_nonneg_left hgeom56 (by positivity)
        _ = 240 / Real.sqrt (Ds : ℝ) := by ring
    have h1 : ηK * prodK ≤ ηs + 240 / Real.sqrt (Ds : ℝ) :=
      le_trans hξK_le (add_le_add le_rfl hmul)
    have h2 : ηK ≤ 9 * (ηs + 240 / Real.sqrt (Ds : ℝ)) := by nlinarith only [h1, hprodK_lb, hηK0]
    have hsqrt_Ds : Real.sqrt c1 * Real.sqrt d ≤ Real.sqrt (Ds : ℝ) := by
      rw [← Real.sqrt_mul (le_of_lt hc1_pos)]
      exact Real.sqrt_le_sqrt hDs_ge_c1d
    have h3 : 2160 / Real.sqrt (Ds : ℝ) ≤ 2160 / (Real.sqrt c1 * Real.sqrt d) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_Ds
    have h4 : 9 * (C1 / Real.sqrt d) + 2160 / (Real.sqrt c1 * Real.sqrt d) =
        M_err / Real.sqrt d := by dsimp only [M_err]; ring
    have h9 : 9 * (ηs + 240 / Real.sqrt (Ds : ℝ)) = 9 * ηs + 2160 / Real.sqrt (Ds : ℝ) := by ring
    linarith only [h2, h9, hηs_bound, h3, h4]
  have hγK_rpow : γK ≤ (DK : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hmono : (Ds : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (DK : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hDs_pos), Real.rpow_neg (le_of_lt hDK_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hDK_pos _)
        (Real.rpow_le_rpow (le_of_lt hDK_pos) hDK_le (by norm_num))
    exact le_trans hγK_le (le_trans hK_spec hmono)
  have hηK_rpow : ηK ≤ (DK : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hDK_14_le : (DK : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * lam * d) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hDK_pos) hDK_le_2lamd (by norm_num)
    have h2lam_le : (2 * lam) ^ (1 / 4 : ℝ) ≤ 2 * lam := by
      calc
        (2 * lam) ^ (1 / 4 : ℝ) ≤ (2 * lam) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlam]) (by norm_num)
        _ = 2 * lam := Real.rpow_one _
    have hd_14_ge : M_err * (2 * lam) ≤ d ^ (1 / 4 : ℝ) := by
      have hpow4 : (M_err * (2 * lam)) ^ (4 : ℝ) ≤ d := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith only [hd_err]
      have h1 := Real.rpow_le_rpow (by positivity) hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hprod_le1 : ηK * (DK : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := by
      have hDK_14_split : (2 * lam * d) ^ (1 / 4 : ℝ) = (2 * lam) ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      have hsqrt_d : Real.sqrt d = d ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith only [hd1])]; norm_num
      have h1 : ηK * (DK : ℝ) ^ (1 / 4 : ℝ) ≤ (M_err / Real.sqrt d) * ((2 * lam) * d ^ (1 / 4 : ℝ)) := by
        have hDK_14_le' : (DK : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * lam) * d ^ (1 / 4 : ℝ) := by
          rw [hDK_14_split] at hDK_14_le
          exact le_trans hDK_14_le (mul_le_mul_of_nonneg_right h2lam_le (by positivity))
        exact mul_le_mul hηK_le_Merr hDK_14_le' (by positivity) (by positivity)
      have h2 : (M_err / Real.sqrt d) * ((2 * lam) * d ^ (1 / 4 : ℝ)) =
          (M_err * (2 * lam)) / d ^ (1 / 4 : ℝ) := by
        rw [hsqrt_d]
        have hd14_ne : d ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith only [hd1]) _)
        field_simp [hd14_ne]
      have h3 : (M_err * (2 * lam)) / d ^ (1 / 4 : ℝ) ≤ 1 := by
        rw [div_le_one (Real.rpow_pos_of_pos (by linarith only [hd1]) _)]
        exact hd_14_ge
      linarith only [h1, h2, h3]
    rw [Real.rpow_neg (le_of_lt hDK_pos), ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hDK_pos _)]
    exact hprod_le1
  have hDK_c : 2 * c * d ≤ (DK : ℝ) := by
    dsimp only [c]; linarith only [hDs_ge_c1d, hDK_ge_Ds100]
  exact final_near_reg_from_state hDK_ge_104 hDK_c hγK_rpow hηK_rpow hstateK

open Classical in
/-- Convenience variant of `cjmm_near_regular_subgraph` using `0 < Fintype.card V`
instead of the `[Nonempty V]` typeclass. -/
theorem cjmm_near_regular_subgraph_of_card_pos :
    ∃ (C_add : ℝ) (α : ℝ), 0 < C_add ∧ 0 ≤ α ∧ α < 1 ∧
      ∀ (lam : ℝ), 1 ≤ lam →
        ∃ (c : ℝ) (d₀ : ℝ), 0 < c ∧ 0 < d₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V]
            (G : SimpleGraph V) [DecidableRel G.Adj]
            (d : ℝ), 0 < Fintype.card V → d₀ ≤ d →
            (∀ v : V, (G.degree v : ℝ) ≤ lam * d) →
            d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
            ∃ (S : Finset V) (H : SimpleGraph S),
              S.Nonempty ∧
              (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
              let d' := (2 * (H.edgeFinset.card : ℝ)) / (S.card : ℝ)
              c * d ≤ d' ∧
              (∀ u : S, (H.degree u : ℝ) ≤ d' + C_add * d' ^ α) := by
  rcases cjmm_near_regular_subgraph with ⟨C_add, α, hC, hα0, hα1, hmain⟩
  refine ⟨C_add, α, hC, hα0, hα1, fun lam hlam => ?_⟩
  rcases hmain lam hlam with ⟨c, d₀, hc, hd₀, hG⟩
  refine ⟨c, d₀, hc, hd₀, ?_⟩
  intro V _ _ G _ d hcard hd hmax havg
  have : Nonempty V := Fintype.card_pos_iff.mp hcard
  exact hG G d hd hmax havg

open Classical in
/-- Full proof of `Spec.Prop_E4`, combining `cjmm_near_regular_subgraph` with
`afk_bipartite_j_regular_of_near_regular`. -/
theorem prop_E4_proof : Spec.Prop_E4 := by
  rcases cjmm_near_regular_subgraph with ⟨C_add, α, hC, hα0, hα1, hmain⟩
  refine ⟨1 - α, by linarith only [hα1], by linarith only [hα0], ?_⟩
  intro lam hlam
  rcases hmain lam hlam with ⟨c1, d1, hc1, hd1, hG⟩
  set c : ℝ := min (c1 / 4) (c1 ^ (1 - α) / (4 * C_add))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  set d₀ : ℝ := max 1 (max d1 (1 / c1))
  refine ⟨c, d₀, hc, le_max_left _ _, ?_⟩
  intro V _ _ _ G _ L R _ _ d j hBip hd havg hmax hj1 hj_le
  have hd_ge1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hd_pos : 0 < d := by linarith only [hd_ge1]
  have hd_ged1 : d1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd_geinv : 1 / c1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hc1d_ge1 : 1 ≤ c1 * d := by
    rw [div_le_iff₀ hc1] at hd_geinv; linarith only [hd_geinv]
  rcases hG G d hd_ged1 hmax havg with ⟨S, H, hSne, hHsub, hd'_ge, hHdeg⟩
  set d' : ℝ := (2 * (H.edgeFinset.card : ℝ)) / (S.card : ℝ)
  have hd'_ge1 : 1 ≤ d' := le_trans hc1d_ge1 hd'_ge
  have hd'_pos : 0 < d' := by linarith only [hd'_ge1]
  have hcard_eq : (Fintype.card ↥S : ℝ) = (S.card : ℝ) := by simp
  let A_S : Finset ↥S := Finset.univ.filter (fun u : ↥S => u.1 ∈ L)
  let B_S : Finset ↥S := Finset.univ.filter (fun u : ↥S => u.1 ∈ R)
  have hdisjAB : Disjoint A_S B_S := by
    rw [Finset.disjoint_left]
    intro u huA huB
    exact Set.disjoint_left.mp hBip.disjoint
      (Finset.mem_filter.mp huA).2 (Finset.mem_filter.mp huB).2
  have hbipart : ∀ ⦃u v : ↥S⦄, H.Adj u v → (u ∈ A_S ∧ v ∈ B_S) ∨ (u ∈ B_S ∧ v ∈ A_S) := by
    intro u v huv
    rcases hBip.edges_between (hHsub u v huv) with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvR⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvL⟩⟩
  set Δ : ℕ := Nat.floor (d' + C_add * d' ^ α)
  have hΔ_ge : ∀ u : ↥S, H.degree u ≤ Δ := fun u => Nat.le_floor (hHdeg u)
  have hΔ_le : (Δ : ℝ) ≤ d' + C_add * d' ^ α := Nat.floor_le (by positivity)
  have h4j_le : 4 * (j : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) / (Fintype.card ↥S : ℝ) := by
    rw [hcard_eq]
    have hd_θ_le : d ^ (1 - α) ≤ d := by
      calc
        d ^ (1 - α) ≤ d ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith only [hα0])
        _ = d := Real.rpow_one d
    have h1 : (j : ℝ) ≤ (c1 / 4) * d :=
      le_trans hj_le (mul_le_mul (min_le_left _ _) hd_θ_le (by positivity) (by positivity))
    change 4 * (j : ℝ) ≤ d'
    linarith only [h1, hd'_ge]
  have hΔ_near :
      (Δ : ℝ) ≤ (1 + 1 / (4 * (j : ℝ))) * (2 * (H.edgeFinset.card : ℝ) / (Fintype.card ↥S : ℝ)) := by
    rw [hcard_eq]
    change (Δ : ℝ) ≤ (1 + 1 / (4 * (j : ℝ))) * d'
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj1)
    have hc_le2 : c ≤ c1 ^ (1 - α) / (4 * C_add) := min_le_right _ _
    have h4jC : 4 * (j : ℝ) * C_add ≤ d' ^ (1 - α) := by
      calc
        4 * (j : ℝ) * C_add ≤ 4 * (c * d ^ (1 - α)) * C_add := by gcongr
        _ ≤ 4 * ((c1 ^ (1 - α) / (4 * C_add)) * d ^ (1 - α)) * C_add := by gcongr
        _ = c1 ^ (1 - α) * d ^ (1 - α) := by field_simp [ne_of_gt hC]
        _ = (c1 * d) ^ (1 - α) := (Real.mul_rpow (le_of_lt hc1) (le_of_lt hd_pos)).symm
        _ ≤ d' ^ (1 - α) := Real.rpow_le_rpow (by positivity) hd'_ge (by linarith only [hα1])
    have hprod : (4 * (j : ℝ)) * (C_add * d' ^ α) ≤ d' := by
      calc
        (4 * (j : ℝ)) * (C_add * d' ^ α) = (4 * (j : ℝ) * C_add) * d' ^ α := by ring
        _ ≤ d' ^ (1 - α) * d' ^ α := mul_le_mul_of_nonneg_right h4jC (by positivity)
        _ = d' ^ ((1 - α) + α) := (Real.rpow_add hd'_pos _ _).symm
        _ = d' := by rw [sub_add_cancel, Real.rpow_one]
    have hgap : C_add * d' ^ α ≤ d' / (4 * (j : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hprod]
    have hexp : (1 + 1 / (4 * (j : ℝ))) * d' = d' + d' / (4 * (j : ℝ)) := by ring
    linarith only [hΔ_le, hgap, hexp]
  rcases afk_bipartite_j_regular_of_near_regular hdisjAB hbipart hj1 hΔ_ge h4j_le hΔ_near with
    ⟨S', F, _, hS'ne, hFH, _, _, _, hF_reg, hF_bip⟩
  let T : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTne : T.Nonempty := hS'ne.map
  let eT : ↥T ≃ ↥(S' : Set ↥S) :=
    { toFun := fun t =>
        ⟨⟨t.1, by rcases Finset.mem_map.mp t.2 with ⟨x, _, hx⟩; exact hx ▸ x.2⟩,
          by
            rcases Finset.mem_map.mp t.2 with ⟨x, hxS', hx⟩
            have hEq : (⟨t.1, hx ▸ x.2⟩ : ↥S) = x := Subtype.ext hx.symm
            simpa [hEq] using hxS'⟩
      invFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let K : SimpleGraph ↥T := SimpleGraph.comap eT (SimpleGraph.induce (↑S') F)
  let Ls : Set ↥T := eT ⁻¹' (Subtype.val ⁻¹' (A_S : Set ↥S))
  let Rs : Set ↥T := eT ⁻¹' (Subtype.val ⁻¹' (A_S : Set ↥S)ᶜ)
  refine ⟨T, K, inferInstance, Ls, Rs, inferInstance, inferInstance, hTne, ?_, ?_, ?_⟩
  · intro u v huv
    exact hHsub _ _ (hFH huv)
  · exact
      { disjoint := hF_bip.disjoint.preimage eT
        cover := by rw [← Set.preimage_union, hF_bip.cover, Set.preimage_univ]
        edges_between := fun _ _ huv => hF_bip.edges_between huv }
  · intro u
    rw [← hF_reg (eT u), ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => eT w) ?_ ?_ ?_
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
    · intro _ _ _ _ h; exact eT.injective h
    · intro y hy
      refine ⟨eT.symm y, ?_, eT.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      change (SimpleGraph.induce (↑S') F).Adj (eT u) (eT (eT.symm y))
      rwa [eT.apply_symm_apply]

end MainTheorem

end Conjectures.Erdos.P585
