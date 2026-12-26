import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part016
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part043
import Conjectures.Erdos.P99.Part044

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

section -- Erdos99Lean.OuterDisc
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem dist_toC_symm (a : ℂ) (y : R2d) : dist (Erdos99.toC.symm a) y = dist a (Erdos99.toC y) := by
  rw [← LinearIsometryEquiv.dist_map Erdos99.toC, LinearIsometryEquiv.apply_symm_apply]
theorem card_darts_leftFace_in {A S : Finset R2d}
    (hP : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))
    (hSC : S ⊆ core A) (F : Set ℂ) :
    (((darts (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A))).filter
        (fun d => s(d.1, d.2) ∈ Erdos99.cUnitEdges S)).filter
      (fun d => leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2 = F)).card =
      sideLenIn A S F := by
  rw [sideLenIn_eq hSC, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := fun d : ℂ × ℂ => s(d.1, d.2)) (t := Erdos99.cUnitEdges S)
    (fun d hd => (Finset.mem_filter.1 hd).2)]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
  have heE : s(a, b) ∈ Erdos99.cUnitEdges (core A) := cUnitEdges_mono hSC he
  have hpair : ((darts (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A))).filter
      (fun d => s(d.1, d.2) ∈ Erdos99.cUnitEdges S)).filter
        (fun d => s(d.1, d.2) = s(a, b)) = {(a, b), (b, a)} := by
    rw [Finset.filter_filter, ← filter_darts_eq_pair hP heE]
    refine Finset.filter_congr fun d _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ he, h⟩
  rw [hpair, Finset.sum_pair (pair_ne_swap hP heE), edgeSides_mk]
theorem card_le_sideLenIn {A S : Finset R2d}
    (hP : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))
    (hSC : S ⊆ core A) {F : Set ℂ} {W : Finset (ℂ × ℂ)}
    (hW : ∀ e ∈ W, e ∈ darts (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) ∧
      leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e.1 e.2 = F ∧
      Erdos99.toC.symm e.1 ∈ S ∧ Erdos99.toC.symm e.2 ∈ S) :
    W.card ≤ sideLenIn A S F := by
  rw [← card_darts_leftFace_in hP hSC F]
  apply Finset.card_le_card
  intro e he
  obtain ⟨hd, hL, h1, h2⟩ := hW e he
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hd, ?_⟩, hL⟩
  exact (mk_mem_cUnitEdges' S e.1 e.2).2 ⟨h1, h2, cUnitEdges_dist _ _ _ ((mem_darts hP).1 hd)⟩
theorem exists_window_near {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) {y : ℂ}
    (hy : y ∈ segment ℝ d.1 d.2) {j : ℕ}
    (hj : 2 * j ≤ (orbitIn (faceSucc V E) (darts V E) d).card) :
    ∃ z, (z = d.1 ∨ z = d.2) ∧ dist z y ≤ 1 / 2 ∧
      ∃ W ⊆ orbitIn (faceSucc V E) (darts V E) d, W.card = 2 * j ∧
        ∀ e ∈ W, dist z e.1 ≤ j ∧ dist z e.2 ≤ j := by
  have hd1 : dist d.1 d.2 = 1 := hunit _ _ ((mem_darts hP).1 hd)
  have hseg := dist_add_dist_of_mem_segment hy
  rcases le_or_gt (dist d.1 y) (1 / 2) with h | h
  · obtain ⟨W, hW, hc, hW'⟩ := exists_window hP hunit hd hj
    exact ⟨d.1, Or.inl rfl, h, W, hW, hc, hW'⟩
  · have hd' : faceSucc V E d ∈ darts V E := faceSucc_mapsTo hP hd
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
    have hper : d ∈ Function.periodicPts (faceSucc V E) := Function.mk_mem_periodicPts hm0 hm0d
    have hlen : (orbitIn (faceSucc V E) (darts V E) (faceSucc V E d)).card =
        (orbitIn (faceSucc V E) (darts V E) d).card := by
      rw [card_orbitIn_eq_minimalPeriod hP hd', card_orbitIn_eq_minimalPeriod hP hd,
        Function.minimalPeriod_apply hper]
    rw [← hlen] at hj
    obtain ⟨W, hW, hc, hW'⟩ := exists_window hP hunit hd' hj
    refine ⟨d.2, Or.inr rfl, ?_, W, ?_, hc, hW'⟩
    · rw [dist_comm]
      linarith
    · intro e he
      obtain ⟨heD, n, hn⟩ := mem_orbitIn.1 (hW he)
      refine mem_orbitIn.2 ⟨heD, n + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hn
theorem card_walkOf_comp {S : Finset R2d} {p : R2d}
    (hPS : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts S) (Erdos99.cUnitEdges S))
    (hPK : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (unitComp S p))
      (Erdos99.cUnitEdges (unitComp S p)))
    {d : ℂ × ℂ} (hd : d ∈ uDarts (unitComp S p)) (hdS : d ∈ uDarts S) :
    (walkOf (unitComp S p) d).card = (walkOf S d).card := by
  unfold walkOf
  have h1 := card_orbitIn_eq_minimalPeriod hPK hd
  have h2 := card_orbitIn_eq_minimalPeriod hPS hdS
  unfold uSucc uDarts
  rw [h1, h2, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have h3 := iterate_uSucc_comp hPK hd n
  unfold uSucc at h3
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [h3]
theorem IsPinned.cut_disc_walk {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ (walkOf (core A) d).card)
    (r : ℝ) (hr1 : 1 / 2 < r) (hr2 : r ≤ ρ) :
    r + 1 ≤ ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hP := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hunit : ∀ a b : ℂ, s(a, b) ∈ Erdos99.cUnitEdges (core A) → dist a b = 1 :=
    cUnitEdges_dist (core A)
  have hj : (⌊r - 1⌋₊ : ℝ) + 1 / 2 < r := by
    rcases le_or_gt 1 r with h | h
    · have := Nat.floor_le (show (0 : ℝ) ≤ r - 1 by linarith)
      linarith
    · rw [Nat.floor_eq_zero.2 (by linarith : r - 1 < 1), Nat.cast_zero]
      linarith
  have hj2 : r - 1 < (⌊r - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjW : 2 * ⌊r - 1⌋₊ ≤ (walkOf (core A) d).card := by
    have h : (2 * ⌊r - 1⌋₊ : ℝ) ≤ (walkOf (core A) d).card := by linarith
    exact_mod_cast h
  obtain ⟨z, hz, hzy, W, hWsub, hWc, hW⟩ := exists_window_near hP hunit hd hy hjW
  have hdV := Finset.mem_product.1 (Finset.mem_filter.1 hd).1
  have hzV : z ∈ Erdos99.cVerts (core A) := by
    rcases hz with rfl | rfl
    · exact hdV.1
    · exact hdV.2
  have hzC : Erdos99.toC.symm z ∈ core A := Erdos99.mem_cVerts.1 hzV
  have hzS : Erdos99.toC.symm z ∈ sublevelCore A (fun v => dist v y) r := by
    refine (mem_sublevelCore A _ r _).2 ⟨hzC, ?_⟩
    show dist (Erdos99.toC.symm z) y < r
    rw [dist_toC_symm]
    linarith
  have hSC : sublevelCore A (fun v => dist v y) r ⊆ core A :=
    fun v hv => ((mem_sublevelCore A _ r v).1 hv).1
  have hST : ∀ p ∈ sublevelCore A (fun v => dist v y) r, p ∉ diamPoints A := by
    intro p hp hpT
    have h1 : dist p y < r := ((mem_sublevelCore A _ r p).1 hp).2
    have h2 := ha p hpT
    rw [dist_comm] at h2
    linarith
  have hmemS : ∀ x : ℂ, x ∈ Erdos99.cVerts (core A) → dist z x ≤ ⌊r - 1⌋₊ →
      Erdos99.toC.symm x ∈ sublevelCore A (fun v => dist v y) r := by
    intro x hx hzx
    refine (mem_sublevelCore A _ r _).2 ⟨Erdos99.mem_cVerts.1 hx, ?_⟩
    show dist (Erdos99.toC.symm x) y < r
    rw [dist_toC_symm]
    have := dist_triangle x z (Erdos99.toC y)
    rw [dist_comm x z] at this
    linarith
  have hF : leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2 ∈ coreFaces A :=
    leftFace_mem_faces hP ((mem_darts hP).1 hd)
  have hcount : W.card ≤ sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) := by
    apply card_le_sideLenIn hP hSC
    intro e he
    obtain ⟨heD, hR⟩ := mem_orbitIn.1 (hWsub he)
    have heV := Finset.mem_product.1 (Finset.mem_filter.1 heD).1
    exact ⟨heD, leftFace_of_reach hP hd hR, hmemS _ heV.1 (hW e he).1, hmemS _ heV.2 (hW e he).2⟩
  have hcut := hA.cut_ineq_one_face_sides hsep htf _ ⟨_, hzS⟩ hSC hST _ hF
  have hc2 : 2 * ⌊r - 1⌋₊ ≤ sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) := by
    rw [← hWc]
    exact hcount
  have h1 : (2 * ⌊r - 1⌋₊ : ℝ) ≤ (sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) : ℝ) := by
    exact_mod_cast hc2
  have h2 : (6 : ℝ) + (sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) : ℝ) ≤
      2 * ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    exact_mod_cast hcut
  linarith
theorem IsPinned.disc_edges_walk {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t)
    (hlen : 2 * ρ ≤ (walkOf (core A) d).card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) := by
  have hZ1 := coarea_sublevel A (fun v => dist v y) (lipschitz_dist_pt y) (1 / 2) ρ
  have hlow : ∫ r in (1 / 2 : ℝ)..ρ, r ≤
      ∫ r in (1 / 2 : ℝ)..ρ, ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hρ.le
    · exact continuous_id.intervalIntegrable _ _
    · exact intervalIntegrable_card_edgesLeaving A _ (1 / 2) ρ
    · intro r hr
      have h := hA.cut_disc_walk hsep htf hd hy ρ ha hlen r hr.1 hr.2.le
      linarith
  have hI : ∫ r in (1 / 2 : ℝ)..ρ, r = ρ ^ 2 / 2 - 1 / 8 := by
    rw [integral_id]
    ring
  rw [hI] at hlow
  have hsub : touchedEdges A (fun v => dist v y) (1 / 2) ρ ⊆ discEdges A y ρ := by
    intro e he
    unfold touchedEdges at he
    rw [Finset.mem_filter] at he
    obtain ⟨x, hx, hxρ⟩ := he.2.1
    exact (mem_discEdges A y ρ e).2 ⟨he.1, x, hx, hxρ⟩
  have hE : ((touchedEdges A (fun v => dist v y) (1 / 2) ρ).card : ℝ) ≤
      ((discEdges A y ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith
theorem IsPinned.disc_law_walk {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t)
    (hlen : 2 * ρ ≤ (walkOf (core A) d).card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) := by
  have hfirst := hA.disc_edges_walk hsep htf hd hy ρ hρ ha hlen
  refine ⟨hfirst, ?_⟩
  have hsubA : coreDisc A y (ρ + 1) ⊆ A :=
    fun v hv => core_subset A ((mem_coreDisc A y _ v).1 hv).1
  have hsubE : discEdges A y ρ ⊆ unitEdges (coreDisc A y (ρ + 1)) := by
    intro e he
    obtain ⟨heU, x, hx, hxy⟩ := (mem_discEdges A y ρ e).1 he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have key : dist p y < ρ + 1 ∧ dist q y < ρ + 1 := by
      rcases Sym2.mem_iff.1 hx with h | h
      · rw [h] at hxy
        exact ⟨by linarith, by linarith [dist_triangle q p y]⟩
      · rw [h] at hxy
        exact ⟨by linarith [dist_triangle p q y], by linarith⟩
    rw [mk_mem_unitEdges]
    exact ⟨(mem_coreDisc A y _ p).2 ⟨hpC, key.1⟩, (mem_coreDisc A y _ q).2 ⟨hqC, key.2⟩, hpq⟩
  have hcut := hA.cut_disc_walk hsep htf hd hy ρ ha hlen ρ hρ le_rfl
  have h2 : 1 < (edgesLeaving A (sublevelCore A (fun v => dist v y) ρ)).card := by
    have h : (1 : ℝ) < ((edgesLeaving A (sublevelCore A (fun v => dist v y) ρ)).card : ℝ) := by
      linarith
    exact_mod_cast h
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 h2
  have hend : ∀ e ∈ edgesLeaving A (sublevelCore A (fun v => dist v y) ρ), ∃ p q : R2d, e = s(p, q) ∧
      p ∈ core (coreDisc A y (ρ + 1)) ∧ q ∈ core (coreDisc A y (ρ + 1)) ∧ p ≠ q := by
    intro e he
    unfold edgesLeaving at he
    rw [Finset.mem_filter] at he
    obtain ⟨heU, ⟨x, hx, hxS⟩, -⟩ := he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A _ heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have hxy : dist x y < ρ := ((mem_sublevelCore A _ ρ x).1 hxS).2
    have key : dist p y < ρ + 1 ∧ dist q y < ρ + 1 := by
      rcases Sym2.mem_iff.1 hx with h | h
      · rw [h] at hxy
        exact ⟨by linarith, by linarith [dist_triangle q p y]⟩
      · rw [h] at hxy
        exact ⟨by linarith [dist_triangle p q y], by linarith⟩
    have hpD : p ∈ coreDisc A y (ρ + 1) := (mem_coreDisc A y _ p).2 ⟨hpC, key.1⟩
    have hqD : q ∈ coreDisc A y (ρ + 1) := (mem_coreDisc A y _ q).2 ⟨hqC, key.2⟩
    refine ⟨p, q, rfl, (mem_core _ p).2 ⟨hpD, q, hqD, hpq⟩, (mem_core _ q).2 ⟨hqD, p, hpD, hqp⟩, ?_⟩
    intro h
    rw [h, dist_self] at hpq
    norm_num at hpq
  obtain ⟨p1, q1, rfl, hp1, hq1, hpq1⟩ := hend _ he1
  obtain ⟨p2, q2, rfl, hp2, hq2, hpq2⟩ := hend _ he2
  have h3 : 3 ≤ (core (coreDisc A y (ρ + 1))).card := by
    by_cases ha2 : p2 = p1 ∨ p2 = q1
    · by_cases hb2 : q2 = p1 ∨ q2 = q1
      · exfalso
        apply hne
        rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
          first | exact absurd rfl hpq2 | rfl | exact Sym2.eq_swap
      · push Not at hb2
        exact Finset.two_lt_card.2 ⟨p1, hp1, q1, hq1, q2, hq2, hpq1, hb2.1.symm, hb2.2.symm⟩
    · push Not at ha2
      exact Finset.two_lt_card.2 ⟨p1, hp1, q1, hq1, p2, hp2, hpq1, ha2.1.symm, ha2.2.symm⟩
  have hsep' : ∀ p ∈ coreDisc A y (ρ + 1), ∀ q ∈ coreDisc A y (ρ + 1), p ≠ q → 1 ≤ dist p q :=
    fun p hp q hq hpq => hsep p (hsubA hp) q (hsubA hq) hpq
  have htf' : TriangleFree (coreDisc A y (ρ + 1)) := by
    intro hX
    apply htf
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hX
    exact ⟨p, hsubA hp, q, hsubA hq, r, hsubA hr, h⟩
  have hedge := card_unitEdges_add_four_le _ hsep' htf' h3
  have hcore := card_core_le (coreDisc A y (ρ + 1))
  have hdisc := Finset.card_le_card hsubE
  have hN : (discEdges A y ρ).card + 4 ≤ 2 * (coreDisc A y (ρ + 1)).card := by omega
  have hR : ((discEdges A y ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A y (ρ + 1)).card : ℝ) := by
    exact_mod_cast hN
  linarith
theorem IsNormalForm.disc_law_walk {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t)
    (hlen : 2 * ρ ≤ (walkOf (core A) d).card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) :=
  hA.isPinned.disc_law_walk hsep htf hd hy ρ hρ ha hlen
theorem IsPinned.outer_walk_long {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    ∃ t ∈ diamPoints A, ∀ y ∈ segment ℝ d.1 d.2,
      2 * dist y (Erdos99.toC t) ≤ ((walkOf (core A) d).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hdV := Finset.mem_product.1 (Finset.mem_filter.1 hd).1
  have hpC : Erdos99.toC.symm d.1 ∈ core A := Erdos99.mem_cVerts.1 hdV.1
  have hKC : unitComp (core A) (Erdos99.toC.symm d.1) ⊆ core A := unitComp_subset
  have hsK : Erdos99.IsSeparated (unitComp (core A) (Erdos99.toC.symm d.1)) :=
    isSeparated_of_subset hsep (hKC.trans hCA)
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have hdK : d ∈ uDarts (unitComp (core A) (Erdos99.toC.symm d.1)) :=
    (mem_darts hPK).2 (mem_cUnitEdges_comp (self_mem_unitComp hpC) ((mem_darts hPC).1 hd))
  obtain ⟨t, -, ht, d0, hd0, -, -, -, hiffC, hlenK⟩ := hA.exists_outerWalk hsep hpC
  have hdW : d ∈ walkOf (unitComp (core A) (Erdos99.toC.symm d.1)) d0 := (hiffC d hdK).2 hO
  obtain ⟨-, n, hn⟩ := mem_orbitIn.1 hdW
  have hcard : (walkOf (unitComp (core A) (Erdos99.toC.symm d.1)) d0).card =
      (walkOf (core A) d).card := by
    rw [← card_walkOf_comp hPC hPK hdK hd]
    unfold walkOf uSucc uDarts
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hPK) (faceSucc_injOn hPK) hd0
    rw [card_orbitIn_eq_minimalPeriod hPK hd0, card_orbitIn_eq_minimalPeriod hPK hdK]
    have h3 := Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hm0 hm0d) n
    unfold uSucc at hn
    rw [hn] at h3
    exact h3.symm
  refine ⟨t, ht, fun y hy => ?_⟩
  rw [← hcard]
  exact hlenK d hdW y hy
theorem IsPinned.depth_bound_outer {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set R2d) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  by_contra hcon
  have hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist y (diamPoints A : Set R2d) := not_le.1 hcon
  have hsq : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ^ 2 =
      2 * ((unitEdges A).card : ℝ) + 1 / 4 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (2 * ((unitEdges A).card : ℝ) + 1 / 4)
  have hu0 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
  have hhalf : 1 / 2 ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by nlinarith
  have ha : ∀ t ∈ diamPoints A, Metric.infDist y (diamPoints A : Set R2d) ≤ dist y t :=
    fun t ht => Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ht)
  obtain ⟨t, ht, hlong⟩ := hA.outer_walk_long hsep hd hO
  have hl : 2 * Metric.infDist y (diamPoints A : Set R2d) ≤ ((walkOf (core A) d).card : ℝ) := by
    have h1 := hlong _ hy
    rw [LinearIsometryEquiv.dist_map] at h1
    have h2 := ha t ht
    linarith
  have h1 := hA.disc_edges_walk hsep htf hd hy _ (by linarith) ha hl
  have hU : ((discEdges A y (Metric.infDist y (diamPoints A : Set R2d))).card : ℝ) ≤
      ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) <
    Metric.infDist y (diamPoints A : Set R2d) + Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4))]
theorem IsNormalForm.depth_bound_outer {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set R2d) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) :=
  hA.isPinned.depth_bound_outer hsep htf hd hO hy
theorem IsPinned.outer_vertex_bound {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set R2d) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set R2d) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have he := (mem_darts hPC).1 hd
  obtain ⟨h1C, h2C, h12⟩ := (mk_mem_cUnitEdges' (core A) d.1 d.2).1 he
  have hU : s(Erdos99.toC.symm d.1, Erdos99.toC.symm d.2) ∈ unitEdges A := by
    rw [mk_mem_unitEdges]
    refine ⟨hCA h1C, hCA h2C, ?_⟩
    rw [dist_toC_symm, LinearIsometryEquiv.apply_symm_apply]
    exact h12
  have hu1 : (1 : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hU⟩
  have hroot : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ≤
      2 * Real.sqrt ((unitEdges A).card : ℝ) := by
    have h := Real.sqrt_le_sqrt (show 2 * ((unitEdges A).card : ℝ) + 1 / 4 ≤
        (2 * Real.sqrt ((unitEdges A).card : ℝ)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hy1 : Erdos99.toC (Erdos99.toC.symm d.1) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact left_mem_segment ℝ d.1 d.2
  have hy2 : Erdos99.toC (Erdos99.toC.symm d.2) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact right_mem_segment ℝ d.1 d.2
  exact ⟨(hA.depth_bound_outer hsep htf hd hO hy1).trans hroot,
    (hA.depth_bound_outer hsep htf hd hO hy2).trans hroot⟩
theorem IsNormalForm.outer_vertex_bound {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set R2d) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set R2d) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) :=
  hA.isPinned.outer_vertex_bound hsep htf hd hO
end Erdos99Lean
end

section -- Erdos99Lean.Pockets
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsNormalForm.diamPoint_of_mem_frontier {A : Finset R2d} (hA : IsNormalForm A) {x : R2d}
    (hxC : x ∈ core A) (hfr : x ∈ frontier (convexHull ℝ (core A : Set R2d))) :
    x ∈ diamPoints A := by
  by_contra hxd
  obtain ⟨w, hw, hsupp⟩ := E99.Skeleton.exists_support_of_mem_frontier hfr
  obtain ⟨q, hq, hxq, hpos⟩ := hA.not_in_closed_half_plane x hxC hxd w hw
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hq, x, core_subset A hxC, by rw [dist_comm]; exact hxq⟩
  exact absurd (hsupp q hqC) (not_le.mpr hpos)
theorem mem_hullVertices_core_of_diamPoint {A : Finset R2d} {t : R2d} (htC : t ∈ core A)
    (htd : t ∈ diamPoints A) : t ∈ Erdos99.hullVertices (core A) :=
  Finset.mem_filter.2 ⟨htC, diamPoint_extreme_core A t htC htd⟩
theorem IsNormalForm.mem_hullVertices_of_mem_frontier {A : Finset R2d} (hA : IsNormalForm A) :
    ∀ x ∈ core A, x ∈ frontier (convexHull ℝ (core A : Set R2d)) →
      x ∈ Erdos99.hullVertices (core A) :=
  fun _ hxC hfr => mem_hullVertices_core_of_diamPoint hxC (hA.diamPoint_of_mem_frontier hxC hfr)
theorem IsNormalForm.hullVertices_core_subset {A : Finset R2d} (hA : IsNormalForm A) :
    Erdos99.hullVertices (core A) ⊆ diamPoints A := by
  intro x hx
  obtain ⟨hxC, hext⟩ := Finset.mem_filter.1 hx
  exact hA.diamPoint_of_extremePoint_core hxC hext
theorem IsNormalForm.hullVertices_core_eq {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) : Erdos99.hullVertices (core A) = diamPoints A :=
  Finset.Subset.antisymm hA.hullVertices_core_subset
    (fun _ ht => mem_hullVertices_core_of_diamPoint (hTC ht) ht)
theorem IsNormalForm.convexHull_core_eq {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) :
    convexHull ℝ (core A : Set R2d) = convexHull ℝ (diamPoints A : Set R2d) :=
  Set.Subset.antisymm (convexHull_min hA.core_subset_convexHull_diamPoints (convex_convexHull ℝ _))
    (convexHull_mono (fun _ ht => Finset.mem_coe.2 (hTC (Finset.mem_coe.1 ht))))
theorem IsNormalForm.isCcwHullSide_core_iff {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (v w : R2d) :
    Erdos99.IsCcwHullSide (core A) v w ↔
      v ∈ diamPoints A ∧ w ∈ diamPoints A ∧ v ≠ w ∧
        ∀ y ∈ diamPoints A, 0 ≤ Erdos99.det2 (w - v) (y - v) := by
  unfold Erdos99.IsCcwHullSide
  rw [hA.hullVertices_core_eq hTC]
  constructor
  · rintro ⟨hv, hw, hne, hl⟩
    exact ⟨hv, hw, hne, fun y hy => hl y (hTC hy)⟩
  · rintro ⟨hv, hw, hne, hl⟩
    refine ⟨hv, hw, hne, fun y hy => ?_⟩
    have hyT := hA.core_subset_convexHull_diamPoints (Finset.mem_coe.2 hy)
    exact convexHull_min (fun x hx => hl x (Finset.mem_coe.1 hx))
      (Erdos99.convex_det2_halfplane (w - v) v) hyT
theorem IsNormalForm.mem_diamPoints_of_mem_frontier_hullT {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {x : R2d} (hxC : x ∈ core A)
    (hfr : x ∈ frontier (convexHull ℝ (diamPoints A : Set R2d))) : x ∈ diamPoints A := by
  rw [← hA.convexHull_core_eq hTC] at hfr
  exact hA.diamPoint_of_mem_frontier hxC hfr
theorem IsNormalForm.not_mem_openSegment_hullSide {A : Finset R2d} (hA : IsNormalForm A)
    {v w : R2d} (hs : Erdos99.IsCcwHullSide (core A) v w) {p : R2d} (hp : p ∈ core A) :
    p ∉ openSegment ℝ v w := by
  intro hpo
  rcases Erdos99.no_point_on_side hA.mem_hullVertices_of_mem_frontier hs hp
      (openSegment_subset_segment ℝ v w hpo) with h | h
  · rw [h] at hpo
    exact hs.2.2.1 (left_mem_openSegment_iff.1 hpo)
  · rw [h] at hpo
    exact hs.2.2.1 (right_mem_openSegment_iff.1 hpo)
theorem IsNormalForm.eq_of_unit_segment_meets_openSegment {A : Finset R2d} (hA : IsNormalForm A)
    {v w : R2d} (hs : Erdos99.IsCcwHullSide (core A) v w) {a b : R2d} (ha : a ∈ A) (hb : b ∈ A)
    (hab : dist a b = 1) {z : R2d} (hza : z ∈ segment ℝ a b) (hzo : z ∈ openSegment ℝ v w) :
    s(a, b) = s(v, w) := by
  have haC : a ∈ core A := (mem_core A a).2 ⟨ha, b, hb, hab⟩
  have hbC : b ∈ core A := (mem_core A b).2 ⟨hb, a, ha, by rw [dist_comm]; exact hab⟩
  by_contra hne
  obtain ⟨-, h2⟩ := Erdos99.seg_inter_hull_side hA.mem_hullVertices_of_mem_frontier hs haC hbC hne
    hza (openSegment_subset_segment ℝ v w hzo)
  rcases h2 with h | h
  · rw [h] at hzo
    exact hs.2.2.1 (left_mem_openSegment_iff.1 hzo)
  · rw [h] at hzo
    exact hs.2.2.1 (right_mem_openSegment_iff.1 hzo)
theorem unit_segment_left_of_hullSide {A : Finset R2d} {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {a b : R2d} (ha : a ∈ A) (hb : b ∈ A)
    (hab : dist a b = 1) : ∀ z ∈ segment ℝ a b, 0 ≤ Erdos99.det2 (w - v) (z - v) := by
  intro z hz
  have haC : a ∈ core A := (mem_core A a).2 ⟨ha, b, hb, hab⟩
  have hbC : b ∈ core A := (mem_core A b).2 ⟨hb, a, ha, by rw [dist_comm]; exact hab⟩
  have hzK : z ∈ convexHull ℝ (core A : Set R2d) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 haC))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hbC)) hz
  exact Erdos99.hull_subset_halfplane hs hzK
theorem IsNormalForm.fd3 {A : Finset R2d} (hA : IsNormalForm A) (hTC : diamPoints A ⊆ core A) :
    (∀ x ∈ core A, x ∈ frontier (convexHull ℝ (diamPoints A : Set R2d)) → x ∈ diamPoints A) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ p ∈ core A, p ∉ openSegment ℝ v w) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, z ∈ openSegment ℝ v w → s(a, b) = s(v, w)) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, 0 ≤ Erdos99.det2 (w - v) (z - v)) :=
  ⟨fun _ hxC hfr => hA.mem_diamPoints_of_mem_frontier_hullT hTC hxC hfr,
    fun _ _ hs _ hp => hA.not_mem_openSegment_hullSide hs hp,
    fun _ _ hs _ ha _ hb hab _ hza hzo => hA.eq_of_unit_segment_meets_openSegment hs ha hb hab hza hzo,
    fun _ _ hs _ ha _ hb hab => unit_segment_left_of_hullSide hs ha hb hab⟩
theorem IsLexMinimalOptimum.fd3 {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    (∀ x ∈ core A, x ∈ frontier (convexHull ℝ (diamPoints A : Set R2d)) → x ∈ diamPoints A) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ p ∈ core A, p ∉ openSegment ℝ v w) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, z ∈ openSegment ℝ v w → s(a, b) = s(v, w)) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, 0 ≤ Erdos99.det2 (w - v) (z - v)) :=
  h.isNormalForm.fd3 (diamPoints_subset_core n A h)
noncomputable def primeEdges (A : Finset R2d) : Finset (Sym2 ℂ) :=
  Erdos99.cUnitEdges (core A) ∪ Erdos99.hullSideEdges (core A)
noncomputable def primeFaces (A : Finset R2d) : Set (Set ℂ) :=
  EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A)
theorem mem_primeEdges (A : Finset R2d) (e : Sym2 ℂ) :
    e ∈ primeEdges A ↔
      (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
        ∃ v w, Erdos99.IsCcwHullSide (core A) v w ∧ e = s(Erdos99.toC v, Erdos99.toC w) := by
  unfold primeEdges
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact Or.inl (Erdos99.cUnitEdges_cases h)
    · exact Or.inr (Erdos99.hullSideEdges_cases h)
  · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨v, w, hs, rfl⟩)
    · exact Or.inl ((mk_mem_cUnitEdges (core A) a b).2 ⟨ha, hb, hab⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨(v, w), Erdos99.mem_ccwHullSides.2 hs, rfl⟩)
theorem IsNormalForm.primeEdges_isPlaneGraph {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (primeEdges A) :=
  Erdos99.augEdges_isPlaneGraph_of (isSeparated_of_subset hsep (core_subset A))
    hA.mem_hullVertices_of_mem_frontier
theorem IsNormalForm.primeFanCondition {A : Finset R2d} (hA : IsNormalForm A) :
    Erdos99.FanCondition (Erdos99.cVerts (core A)) (primeEdges A) := by
  intro y hy hext ν hν
  obtain ⟨y', hy', hpos⟩ := hA.fanCondition y hy hext ν hν
  exact ⟨y', Finset.mem_union_left _ hy', hpos⟩
theorem IsNormalForm.primeFace_polygon {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {F : Set ℂ} (hF : F ∈ primeFaces A)
    (hb : Bornology.IsBounded F) :
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      F = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) F = Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v w, Erdos99.IsCcwHullSide (core A) v w ∧ e = s(Erdos99.toC v, Erdos99.toC w) := by
  obtain ⟨S, hS, hext, hFS, hbd⟩ :=
    Erdos99.boundedFace_polygon (hA.primeEdges_isPlaneGraph hsep) hA.primeFanCondition hF hb
  refine ⟨S, hS, hext, hFS, hbd, fun e he => (mem_primeEdges A e).1 ?_⟩
  rw [← hbd] at he
  exact (Finset.mem_filter.1 he).1
theorem primeEdges_connected_of_unit {A : Finset R2d}
    (hG : EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) := by
  refine ⟨hG.1, fun u hu w hw => ?_⟩
  exact Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_union_left _ hxy) _ _ (hG.2 u hu w hw)
theorem IsNormalForm.primeEdges_connected {A : Finset R2d} (_hA : IsNormalForm A)
    (hG : EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) :=
  primeEdges_connected_of_unit hG
theorem IsLexMinimalOptimum.primeEdges_connected {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) := by
  refine ⟨(core_nonempty A h.1.1.2.1).image _, ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  refine Relation.ReflTransGen.lift Erdos99.toC (fun a b hab => ?_) _ _ (core_unit_chain h x y hx hy)
  exact Finset.mem_union_left _ ((mk_mem_cUnitEdges (core A) a b).2 hab)
theorem IsLexMinimalOptimum.b1 {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (primeEdges A) ∧
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) ∧
    ∀ F ∈ primeFaces A, Bornology.IsBounded F →
      ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
        (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
        F = interior (convexHull ℝ (S : Set ℂ)) ∧
        EstablishedExternalResults.bdryEdges (primeEdges A) F = Erdos99.cSides S ∧
        ∀ e ∈ Erdos99.cSides S,
          (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
            ∃ v w, Erdos99.IsCcwHullSide (core A) v w ∧ e = s(Erdos99.toC v, Erdos99.toC w) := by
  have hNF := h.isNormalForm
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := h.1.1.2.1.1
  exact ⟨hNF.primeEdges_isPlaneGraph hsep, h.primeEdges_connected,
    fun F hF hb => hNF.primeFace_polygon hsep hF hb⟩
theorem hullSide_mem_primeEdges {A : Finset R2d} {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    s(Erdos99.toC v, Erdos99.toC w) ∈ primeEdges A :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, w), Erdos99.mem_ccwHullSides.2 hs, rfl⟩)
noncomputable def pocket (A : Finset R2d) (v w : R2d) : Set ℂ :=
  leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC v) (Erdos99.toC w)
theorem IsNormalForm.pocket_isLeftFace {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    IsLeftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC v) (Erdos99.toC w)
      (pocket A v w) :=
  isLeftFace_leftFace (hA.primeEdges_isPlaneGraph hsep) (hullSide_mem_primeEdges hs)
theorem IsNormalForm.pocket_mem_primeFaces {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) : pocket A v w ∈ primeFaces A :=
  (hA.pocket_isLeftFace hsep hs).1
theorem mem_primeDrawing_of_mem_edge {A : Finset R2d} {e : Sym2 ℂ} (he : e ∈ primeEdges A) {z : ℂ}
    (hz : z ∈ EstablishedExternalResults.edgeSeg e) :
    z ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
  unfold EstablishedExternalResults.drawing
  exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hz⟩)
theorem IsNormalForm.pocket_free {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    (∀ x ∈ segment ℝ v w, Erdos99.toC x ∉ pocket A v w) := by
  have hsub := face_subset_compl' (hA.pocket_mem_primeFaces hsep hs)
  refine ⟨fun p hp hpP => hsub hpP ?_, fun p hp q hq hpq x hx hxP => hsub hxP ?_,
    fun x hx hxP => hsub hxP ?_⟩
  · unfold EstablishedExternalResults.drawing
    refine Set.mem_union_left _ (Finset.mem_coe.2 (Erdos99.mem_cVerts.2 ?_))
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hp
  · have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    refine mem_primeDrawing_of_mem_edge
      (Finset.mem_union_left _ ((mk_mem_cUnitEdges (core A) p q).2 ⟨hpC, hqC, hpq⟩)) ?_
    rw [Erdos99.mem_edgeSeg_toC, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  · refine mem_primeDrawing_of_mem_edge (hullSide_mem_primeEdges hs) ?_
    rw [Erdos99.mem_edgeSeg_toC, LinearIsometryEquiv.symm_apply_apply]
    exact hx
theorem mem_openSegment_toC {a b : R2d} {z : ℂ} :
    z ∈ openSegment ℝ (Erdos99.toC a) (Erdos99.toC b) ↔
      Erdos99.toC.symm z ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨s, t, hs, ht, hst, h⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [← Erdos99.toC.apply_symm_apply z, ← h, map_add, map_smul, map_smul]
theorem drawing_unit_subset_prime (A : Finset R2d) :
    EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) ⊆
      EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
  intro z hz
  unfold EstablishedExternalResults.drawing at hz ⊢
  rcases hz with hz | hz
  · exact Or.inl hz
  · right
    rw [Set.mem_iUnion₂] at hz ⊢
    obtain ⟨e, he, hze⟩ := hz
    exact ⟨e, Finset.mem_union_left _ he, hze⟩
theorem im_wc_nonneg_of_mem_unitDrawing {A : Finset R2d} {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {y : ℂ}
    (hy : y ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))) :
    0 ≤ (EstablishedExternalResults.wc (Erdos99.toC v) (Erdos99.toC w) y).im := by
  have hm : Erdos99.toC.symm y ∈ coreDrawingR A := by
    unfold coreDrawingR
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hy
  have hK : Erdos99.toC.symm y ∈ convexHull ℝ (core A : Set R2d) := by
    rcases (mem_coreDrawingR A _).1 hm with h | ⟨p, hp, q, hq, -, hx⟩
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 h)
    · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hp))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hq)) hx
  have h1 : 0 ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm y - v) := Erdos99.hull_subset_halfplane hs hK
  have h2 := Erdos99.im_wc_toC v w (Erdos99.toC.symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at h2
  rw [h2]
  exact div_nonneg h1 (Complex.normSq_nonneg _)
theorem IsNormalForm.not_mem_unitDrawing_of_openSegment {A : Finset R2d} (hA : IsNormalForm A)
    {v w : R2d} (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) {z : ℂ}
    (hz : z ∈ openSegment ℝ (Erdos99.toC v) (Erdos99.toC w)) :
    z ∉ EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A)) := by
  intro hzD
  have hm : Erdos99.toC.symm z ∈ openSegment ℝ v w := mem_openSegment_toC.1 hz
  have hmD : Erdos99.toC.symm z ∈ coreDrawingR A := by
    unfold coreDrawingR
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hzD
  rcases (mem_coreDrawingR A _).1 hmD with h | ⟨p, hp, q, hq, hpq, hx⟩
  · exact hA.not_mem_openSegment_hullSide hs h hm
  · have he := hA.eq_of_unit_segment_meets_openSegment hs (core_subset A hp) (core_subset A hq) hpq
      hx hm
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hpq
      exact absurd hpq hlong.ne'
    · rw [h1, h2, dist_comm] at hpq
      exact absurd hpq hlong.ne'
theorem not_isBounded_ray (z0 d : ℂ) (hd : d ≠ 0) (δ : ℝ) :
    ¬ Bornology.IsBounded ((fun s : ℝ => z0 + (s : ℂ) * d) '' Set.Iic δ) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hK : 0 ≤ (|C| + ‖z0‖ + 1) / ‖d‖ := by positivity
  have hs0 : min δ 0 - (|C| + ‖z0‖ + 1) / ‖d‖ ∈ Set.Iic δ := by
    rw [Set.mem_Iic]
    linarith [min_le_left δ 0]
  have h1 := hC _ ⟨_, hs0, rfl⟩
  have h2 := norm_sub_le (z0 + ((min δ 0 - (|C| + ‖z0‖ + 1) / ‖d‖ : ℝ) : ℂ) * d) z0
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [min_le_right δ 0])] at h2
  have h3 : (|C| + ‖z0‖ + 1) / ‖d‖ * ‖d‖ = |C| + ‖z0‖ + 1 := div_mul_cancel₀ _ hnd.ne'
  have h4 : (|C| + ‖z0‖ + 1) / ‖d‖ * ‖d‖ ≤
      -(min δ 0 - (|C| + ‖z0‖ + 1) / ‖d‖) * ‖d‖ :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right δ 0]) hnd.le
  linarith [le_abs_self C]
theorem IsNormalForm.pocket_subset_outerFace {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    pocket A v w ⊆ outerFace (core A) := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hab : Erdos99.toC v ≠ Erdos99.toC w := ne_of_mem_edges hP (hullSide_mem_primeEdges hs)
  have hba : Erdos99.toC w - Erdos99.toC v ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨hPf, z0, hz0, ρ, hρ, hleft⟩ := hA.pocket_isLeftFace hsep hs
  have hz0D := hA.not_mem_unitDrawing_of_openSegment hs hlong hz0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (EstablishedExternalResults.isClosed_drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))).isOpen_compl z0 hz0D
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = Complex.I * (Erdos99.toC w - Erdos99.toC v) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact mul_ne_zero Complex.I_ne_zero hba
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min r ρ / (2 * ‖d‖) := ⟨_, rfl⟩
  have hm0 : 0 < min r ρ := lt_min hr hρ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδd : δ * ‖d‖ = min r ρ / 2 := by
    rw [hδ]
    field_simp
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun s : ℝ => z0 + (s : ℂ) * d := ⟨_, rfl⟩
  have h0 : ((z0 - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im = 0 :=
    (Erdos99.mem_openSegment_wc hab hz0).1
  have him : ∀ s : ℝ, ((f s - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im = s := by
    intro s
    have e1 : f s - Erdos99.toC v =
        (z0 - Erdos99.toC v) + ((s : ℂ) * Complex.I) * (Erdos99.toC w - Erdos99.toC v) := by
      rw [hf, hd]
      ring
    rw [e1, add_div, mul_div_assoc, div_self hba, mul_one, Complex.add_im, h0]
    simp
  have hdist : ∀ s : ℝ, dist (f s) z0 = |s| * ‖d‖ := by
    intro s
    rw [dist_eq_norm, hf]
    simp only
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hR : f '' Set.Iic δ ⊆ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A)))ᶜ := by
    rintro _ ⟨s, hsδ, rfl⟩ hsD
    rcases lt_or_ge s 0 with hneg | hnn
    · have h1 := im_wc_nonneg_of_mem_unitDrawing hs hsD
      unfold EstablishedExternalResults.wc at h1
      rw [him s] at h1
      linarith
    · refine hball ?_ hsD
      rw [Metric.mem_ball, hdist, abs_of_nonneg hnn]
      have h2 : s * ‖d‖ ≤ δ * ‖d‖ := mul_le_mul_of_nonneg_right hsδ hnd.le
      linarith [min_le_left r ρ]
  have hδmem : f δ ∈ f '' Set.Iic δ := ⟨δ, le_refl δ, rfl⟩
  have hfδP : f δ ∈ pocket A v w := by
    refine hleft (f δ) ?_ ?_
    · rw [Metric.mem_ball, hdist, abs_of_pos hδ0, hδd]
      linarith [min_le_right r ρ]
    · rw [him δ]
      exact hδ0
  have hRpre : IsPreconnected (f '' Set.Iic δ) := by
    refine (convex_Iic δ).isPreconnected.image f ?_
    rw [hf]
    fun_prop
  have hRg : f '' Set.Iic δ ⊆ connectedComponentIn (EstablishedExternalResults.drawing
      (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ (f δ) :=
    hRpre.subset_connectedComponentIn hδmem hR
  have hgF : connectedComponentIn (EstablishedExternalResults.drawing
      (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ (f δ) ∈ unitFaces (core A) := by
    unfold unitFaces
    exact EstablishedExternalResults.mem_faces_iff.2 ⟨f δ, hR hδmem, rfl⟩
  have hgU : ¬ Bornology.IsBounded (connectedComponentIn (EstablishedExternalResults.drawing
      (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ (f δ)) := by
    intro hb
    apply not_isBounded_ray z0 d hd0 δ
    rw [← hf]
    exact hb.subset hRg
  have hgO := eq_outerFace (core A) (isSeparated_of_subset hsep (core_subset A)) hgF hgU
  have hPpre : IsPreconnected (pocket A v w) := by
    obtain ⟨x, -, hx⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    rw [hx]
    exact isPreconnected_connectedComponentIn
  have hPsub : pocket A v w ⊆ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A)))ᶜ :=
    fun y hy hyD => face_subset_compl' hPf hy (drawing_unit_subset_prime A hyD)
  rw [← hgO]
  exact hPpre.subset_connectedComponentIn hfδP hPsub
theorem IsNormalForm.hullSide_mem_bdryEdges_pocket {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    s(Erdos99.toC v, Erdos99.toC w) ∈
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have he := hullSide_mem_primeEdges hs
  have hab := ne_of_mem_edges hP he
  obtain ⟨-, z0, hz0, ρ, hρ, hleft⟩ := hA.pocket_isLeftFace hsep hs
  refine Finset.mem_filter.2 ⟨he, z0, ?_, ?_⟩
  · rw [EstablishedExternalResults.edgeOpenSeg_mk]
    exact hz0
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz0 (lt_min hρ hε)
    refine ⟨y, hleft y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _)
theorem IsNormalForm.pocket_polygon {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hb : Bornology.IsBounded (pocket A v w)) :
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S := by
  obtain ⟨S, hS, hext, hFS, hbd⟩ := Erdos99.boundedFace_polygon (hA.primeEdges_isPlaneGraph hsep)
    hA.primeFanCondition (hA.pocket_mem_primeFaces hsep hs) hb
  refine ⟨S, hS, hext, hFS, hbd, ?_⟩
  rw [← hbd]
  exact hA.hullSide_mem_bdryEdges_pocket hsep hs
theorem mem_frontier_of_halfplane {X : Finset R2d} {p d : R2d} (hp : p ∈ X) (hd : d ≠ 0)
    (hl : ∀ y ∈ X, 0 ≤ Erdos99.det2 d (y - p)) :
    p ∈ frontier (convexHull ℝ (X : Set R2d)) := by
  have hpK : p ∈ convexHull ℝ (X : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  have hsub : convexHull ℝ (X : Set R2d) ⊆ {z : R2d | 0 ≤ Erdos99.det2 d (z - p)} :=
    convexHull_min (fun y hy => hl y hy) (Erdos99.convex_det2_halfplane d p)
  refine ⟨subset_closure hpK, fun hint => ?_⟩
  have hc : Continuous fun ε : ℝ => p - ε • Erdos99.rot d := by fun_prop
  have hint' : p - (0 : ℝ) • Erdos99.rot d ∈ interior (convexHull ℝ (X : Set R2d)) := by
    rw [zero_smul, sub_zero]
    exact hint
  have hev := (hc.tendsto 0).eventually (mem_interior_iff_mem_nhds.1 hint')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem := hball (y := δ / 2) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have h1 : 0 ≤ Erdos99.det2 d (p - (δ / 2) • Erdos99.rot d - p) := hsub hmem
  have h00 : Erdos99.det2 d 0 = 0 := by
    unfold Erdos99.det2
    simp
  rw [show p - (δ / 2) • Erdos99.rot d - p = (p - p) - (δ / 2) • Erdos99.rot d by abel,
    Erdos99.det2_sub_right, Erdos99.det2_smul_right, Erdos99.det2_rot, real_inner_self_eq_norm_sq,
    sub_self, h00] at h1
  have h2 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have h3 := mul_pos (half_pos hδ) (pow_pos h2 2)
  linarith
theorem IsNormalForm.exists_strict_left {A : Finset R2d} (hA : IsNormalForm A) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    ∃ y ∈ core A, 0 < Erdos99.det2 (w - v) (y - v) := by
  by_contra hcon'
  have hcon : ∀ y ∈ core A, Erdos99.det2 (w - v) (y - v) ≤ 0 :=
    fun y hy => not_lt.1 (fun h => hcon' ⟨y, hy, h⟩)
  have hvC : v ∈ core A := Erdos99.mem_of_mem_hullVertices hs.1
  obtain ⟨-, q, hq, hvq⟩ := (mem_core A v).1 hvC
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hq, v, core_subset A hvC, by rw [dist_comm]; exact hvq⟩
  have h0 : Erdos99.det2 (w - v) (q - v) = 0 := le_antisymm (hcon q hqC) (hs.2.2.2 q hqC)
  rcases Erdos99.no_point_on_side hA.mem_hullVertices_of_mem_frontier hs hqC
      (Erdos99.mem_segment_of_det2_zero hs hqC h0) with h | h
  · rw [h, dist_self] at hvq
    exact zero_ne_one hvq
  · rw [h] at hvq
    exact hlong.ne' hvq
theorem not_collinear_of_wc_im_ne {S : Set ℂ} {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (him : (EstablishedExternalResults.wc a b c).im ≠ 0) : ¬ Collinear ℝ S := by
  intro hcol
  obtain ⟨u, hu⟩ := (collinear_iff_of_mem ha).1 hcol
  obtain ⟨r1, hr1⟩ := hu b hb
  obtain ⟨r2, hr2⟩ := hu c hc
  rw [vadd_eq_add] at hr1 hr2
  have hb' : b - a = (r1 : ℂ) * u := by
    rw [hr1, Complex.real_smul]
    ring
  have hc' : c - a = (r2 : ℂ) * u := by
    rw [hr2, Complex.real_smul]
    ring
  have hne : (r1 : ℂ) * u ≠ 0 := by
    rw [← hb']
    exact sub_ne_zero.2 hab.symm
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hne
  apply him
  unfold EstablishedExternalResults.wc
  rw [hc', hb', mul_div_mul_right _ _ hu0, ← Complex.ofReal_div, Complex.ofReal_im]
theorem interior_convexHull_nonempty_of_not_collinear {S : Set ℂ} (h : ¬ Collinear ℝ S) :
    (interior (convexHull ℝ S)).Nonempty := by
  refine interior_convexHull_nonempty_iff_affineSpan_eq_top.2 ?_
  by_contra hne
  apply h
  rw [collinear_iff_finrank_le_one]
  have hs : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    subst he
    exact h (collinear_empty _ _)
  have hv : vectorSpan ℝ S ≠ ⊤ := by
    intro hv
    apply hne
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hs),
      direction_affineSpan, hv]
  have := Submodule.finrank_lt hv
  rw [Complex.finrank_real_complex] at this
  omega
theorem IsNormalForm.mem_primeDrawing_of_frontier {A : Finset R2d} (hA : IsNormalForm A)
    (hint : (interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))).Nonempty) {m : ℂ}
    (hm : m ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))
    (hmi : m ∉ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    m ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
  by_cases hmS : m ∈ Erdos99.cVerts (core A)
  · unfold EstablishedExternalResults.drawing
    exact Set.mem_union_left _ (Finset.mem_coe.2 hmS)
  obtain ⟨a, b, hside, hmab⟩ := Erdos99.exists_side_of_frontier hint hm hmi hmS
  obtain ⟨haS, hbS, hab, hl⟩ := hside
  have haC : Erdos99.toC.symm a ∈ core A := Erdos99.mem_cVerts.1 haS
  have hbC : Erdos99.toC.symm b ∈ core A := Erdos99.mem_cVerts.1 hbS
  have hvw : Erdos99.toC.symm a ≠ Erdos99.toC.symm b :=
    fun h => hab (Erdos99.toC.symm.injective h)
  have hn : 0 < Complex.normSq (b - a) := Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
  have hdet : ∀ y ∈ core A, 0 ≤ Erdos99.det2 (Erdos99.toC.symm b - Erdos99.toC.symm a)
      (y - Erdos99.toC.symm a) := by
    intro y hy
    have hyS : Erdos99.toC y ∈ Erdos99.cVerts (core A) := by
      rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
      exact hy
    have h1 := hl (Erdos99.toC y) hyS
    have h2 := Erdos99.im_wc_toC (Erdos99.toC.symm a) (Erdos99.toC.symm b) y
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h2
    rw [h2] at h1
    have h3 := mul_nonneg h1 hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at h3
  have hd : Erdos99.toC.symm b - Erdos99.toC.symm a ≠ 0 := sub_ne_zero.2 hvw.symm
  have hfa := mem_frontier_of_halfplane haC hd hdet
  have hfb : Erdos99.toC.symm b ∈ frontier (convexHull ℝ (core A : Set R2d)) := by
    refine mem_frontier_of_halfplane hbC hd (fun y hy => ?_)
    have hdd : Erdos99.det2 (Erdos99.toC.symm b - Erdos99.toC.symm a)
        (Erdos99.toC.symm b - Erdos99.toC.symm a) = 0 := by
      unfold Erdos99.det2
      ring
    rw [show y - Erdos99.toC.symm b = (y - Erdos99.toC.symm a) -
      (Erdos99.toC.symm b - Erdos99.toC.symm a) by abel, Erdos99.det2_sub_right, hdd, sub_zero]
    exact hdet y hy
  have hs : Erdos99.IsCcwHullSide (core A) (Erdos99.toC.symm a) (Erdos99.toC.symm b) := by
    unfold Erdos99.IsCcwHullSide
    exact ⟨hA.mem_hullVertices_of_mem_frontier _ haC hfa,
      hA.mem_hullVertices_of_mem_frontier _ hbC hfb, hvw, hdet⟩
  have he := hullSide_mem_primeEdges hs
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at he
  refine mem_primeDrawing_of_mem_edge he ?_
  rw [EstablishedExternalResults.edgeSeg_mk]
  exact openSegment_subset_segment ℝ a b hmab
theorem IsNormalForm.pocket_subset_interior {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hab : Erdos99.toC v ≠ Erdos99.toC w := ne_of_mem_edges hP (hullSide_mem_primeEdges hs)
  have hba : Erdos99.toC w - Erdos99.toC v ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨hPf, z0, hz0, ρ, hρ, hleft⟩ := hA.pocket_isLeftFace hsep hs
  obtain ⟨y, hyC, hy⟩ := hA.exists_strict_left hs hlong
  have hn : 0 < Complex.normSq (Erdos99.toC w - Erdos99.toC v) := Complex.normSq_pos.2 hba
  have hc : 0 < ((Erdos99.toC y - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im := by
    have h := Erdos99.im_wc_toC v w y
    unfold EstablishedExternalResults.wc at h
    rw [h]
    exact div_pos hy hn
  have hvS : Erdos99.toC v ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact Erdos99.mem_of_mem_hullVertices hs.1
  have hwS : Erdos99.toC w ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact Erdos99.mem_of_mem_hullVertices hs.2.1
  have hyS : Erdos99.toC y ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hyC
  have hint := interior_convexHull_nonempty_of_not_collinear
    (not_collinear_of_wc_im_ne (Finset.mem_coe.2 hvS) (Finset.mem_coe.2 hwS)
      (Finset.mem_coe.2 hyS) hab hc.ne')
  have hKc : IsCompact (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ
  have hz0K : z0 ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hvS))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hwS)) (openSegment_subset_segment ℝ _ _ hz0)
  have h0 : ((z0 - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im = 0 :=
    (Erdos99.mem_openSegment_wc hab hz0).1
  have hyz : Erdos99.toC y - z0 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, h0] at hc
    exact lt_irrefl _ hc
  have hnyz : 0 < ‖Erdos99.toC y - z0‖ := norm_pos_iff.2 hyz
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (ρ / (2 * ‖Erdos99.toC y - z0‖)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact min_le_left _ _
  have htn : t * ‖Erdos99.toC y - z0‖ < ρ := by
    have h1 : t ≤ ρ / (2 * ‖Erdos99.toC y - z0‖) := by
      rw [ht]
      exact min_le_right _ _
    have h2 : ρ / (2 * ‖Erdos99.toC y - z0‖) * ‖Erdos99.toC y - z0‖ = ρ / 2 := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hnyz.le
    linarith
  have hpK : z0 + t • (Erdos99.toC y - z0) ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hz0K (subset_convexHull ℝ _ (Finset.mem_coe.2 hyS))
      ⟨ht0.le, ht1⟩
  have hpP : z0 + t • (Erdos99.toC y - z0) ∈ pocket A v w := by
    refine hleft _ ?_ ?_
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0]
      exact htn
    · have e1 : z0 + t • (Erdos99.toC y - z0) - Erdos99.toC v = (z0 - Erdos99.toC v) +
          (t : ℂ) * ((Erdos99.toC y - Erdos99.toC v) - (z0 - Erdos99.toC v)) := by
        rw [Complex.real_smul]
        ring
      rw [e1, add_div, Complex.add_im, h0, zero_add, mul_div_assoc, Complex.im_ofReal_mul, sub_div,
        Complex.sub_im, h0, sub_zero]
      exact mul_pos ht0 hc
  have hPD := face_subset_compl' hPf
  have hsplit : pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∪
      (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))ᶜ := by
    intro q hq
    by_cases hqK : q ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)
    · left
      by_contra hqi
      exact hPD hq (hA.mem_primeDrawing_of_frontier hint hqK hqi)
    · exact Or.inr hqK
  have hpI : z0 + t • (Erdos99.toC y - z0) ∈
      interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
    rcases hsplit hpP with h | h
    · exact h
    · exact absurd hpK h
  have hPpre : IsPreconnected (pocket A v w) := by
    obtain ⟨x, -, hx⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    rw [hx]
    exact isPreconnected_connectedComponentIn
  exact hPpre.subset_left_of_subset_union isOpen_interior hKc.isClosed.isOpen_compl
    (Set.disjoint_left.2 (fun x hx hxc => hxc (interior_subset hx))) hsplit ⟨_, hpP, hpI⟩
theorem IsNormalForm.pocket_isBounded {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    Bornology.IsBounded (pocket A v w) :=
  ((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset
    ((hA.pocket_subset_interior hsep hs hlong).trans interior_subset)
theorem IsNormalForm.pocket_spec {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    pocket A v w ∈ primeFaces A ∧ Bornology.IsBounded (pocket A v w) ∧
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∧
    pocket A v w ⊆ outerFace (core A) ∧
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v' w', Erdos99.IsCcwHullSide (core A) v' w' ∧
            e = s(Erdos99.toC v', Erdos99.toC w') := by
  have hb := hA.pocket_isBounded hsep hs hlong
  have hfree := hA.pocket_free hsep hs
  obtain ⟨S, hS, hext, hFS, hbd, hside⟩ := hA.pocket_polygon hsep hs hb
  refine ⟨hA.pocket_mem_primeFaces hsep hs, hb, hA.pocket_subset_interior hsep hs hlong,
    hA.pocket_subset_outerFace hsep hs hlong, hfree.1, hfree.2.1, S, hS, hext, hFS, hbd, hside,
    fun e he => (mem_primeEdges A e).1 ?_⟩
  rw [← hbd] at he
  exact (Finset.mem_filter.1 he).1
theorem IsLexMinimalOptimum.pocket_spec {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    pocket A v w ∈ primeFaces A ∧ Bornology.IsBounded (pocket A v w) ∧
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∧
    pocket A v w ⊆ outerFace (core A) ∧
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v' w', Erdos99.IsCcwHullSide (core A) v' w' ∧
            e = s(Erdos99.toC v', Erdos99.toC w') :=
  h.isNormalForm.pocket_spec h.1.1.2.1.1 hs hlong
end Erdos99Lean
end

section -- E99Hoop.Slim.S03.SpecW
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S03
open E99Hoop.PairCert
noncomputable section
def kwOf (groups : List (List PairCert.Wave)) : ℕ := (groups.map List.length).sum
def slot0 (groups : List (List PairCert.Wave)) (p : ℕ) : ℕ := ((groups.take p).map List.length).sum
def waveAt2 (groups : List (List PairCert.Wave)) (σ : ℕ) : ℕ × ℕ :=
  ((List.range groups.length).flatMap fun p : ℕ => (List.range (groups.getD p []).length).map fun i : ℕ => (p, i)).getD σ (0, 0)
def part (im : Bool) (z : ℤ × ℤ) : ℤ := if im then z.2 else z.1
def wd (groups : List (List PairCert.Wave)) (n : ℕ) (v : Bool → ℕ → ℕ → ℕ → ℤ) (D : ℕ) : ℤ :=
  v (decide (kwOf groups ≤ D / n)) (waveAt2 groups (D / n % kwOf groups)).1 (waveAt2 groups (D / n % kwOf groups)).2 (D % n)
def tvOf (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) : List Var :=
  mapL (fun cls : List (List Pr) => varOf (conW P (kwOf groups)) (wideT (conW P (kwOf groups)) cls)) T
def ewsOf (P : Par) (groups : List (List PairCert.Wave)) (Es : List (List (List (List Pr)))) : List EW :=
  mapL (fun e : List (List (List Pr)) => ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con e)) Es
def SlotStmt : Prop := ∀ groups : List (List PairCert.Wave),
  (∀ p < groups.length, ∀ i < (groups.getD p []).length, slot0 groups p + i < kwOf groups ∧ waveAt2 groups (slot0 groups p + i) = (p, i)) ∧
  (∀ σ < kwOf groups, (waveAt2 groups σ).1 < groups.length ∧ (waveAt2 groups σ).2 < (groups.getD (waveAt2 groups σ).1 []).length ∧
    slot0 groups (waveAt2 groups σ).1 + (waveAt2 groups σ).2 = σ) ∧
  lenL (flatL groups) = kwOf groups
def WideTStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig), P.Good → groups.length = 5 → CircHolds P groups T td → ∀ r < P.mm,
  IsPack P.F (2 * kwOf groups * P.n) (wideT (conW P (kwOf groups)) (T.getD r [])) (wd groups P.n fun im p i j => part im (td r p i j) + 2 ^ P.sm)
def RotWStmt : Prop := ∀ (P : Par) (kw x s : ℕ) (f : ℕ → ℤ), P.Good → IsPack P.F (2 * kw * P.n) x f → (∀ D < 2 * kw * P.n, 0 ≤ f D ∧ f D < 2 ^ P.F) → s ≤ P.n →
  IsPack P.F (2 * kw * P.n) (rotW (conW P kw) x s) (fun D => f (D / P.n * P.n + (D % P.n + s) % P.n))
def MulWStmt : Prop := ∀ (P : Par) (kw m x x' y y' : ℕ) (u u' v v' : ℕ → ℤ), P.Good → m ≤ P.F →
  IsPack P.F (2 * kw * P.n) x u → IsPack P.F (2 * kw * P.n) x' u' → IsPack P.F (2 * kw * P.n) y v → IsPack P.F (2 * kw * P.n) y' v' →
  (∀ D < 2 * kw * P.n, 0 ≤ u D ∧ u D < 2 ^ P.F ∧ 0 ≤ u' D ∧ u' D < 2 ^ P.F ∧ 0 ≤ v D ∧ v D < 2 ^ m ∧ 0 ≤ v' D ∧ v' D < 2 ^ m ∧ u D * v D + u' D * v' D < 2 ^ P.F) →
  IsPack P.F (2 * kw * P.n) (mulW x x' (mapL (fun b : ℕ => Pr.mk (maskOf (conW P kw) y b) (maskOf (conW P kw) y' b)) (downL m))) (fun D => u D * v D + u' D * v' D)
def CornerWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig) (c : CornerA), P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) →
  CircHolds P groups T td → CircBd P groups td → c.pos < 12582912 →
  IsPack P.F (2 * kwOf groups * P.n) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
    (wd groups P.n fun im p i j => part im (Gint P td (cornerOf P.con c.pos c.Al c.Bl c.Ac c.Bc c.e) p i ((j + P.n - c.pos / P.st) % P.n)) + 3 * 2 ^ P.sm)
def DenseEStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (e : List (List (List Pr))) (ed : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → groups.length = 5 →
  ETabHolds P groups e ed → EBd P groups ed →
  IsPack P.F (kwOf groups * P.n) (denseE (conW P (kwOf groups)) P.con e).re
      (fun D => (ed (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)).1 + 2 ^ (P.se + 1)) ∧
    IsPack P.F (kwOf groups * P.n) (denseE (conW P (kwOf groups)) P.con e).im
      (fun D => (ed (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)).2 + 2 ^ (P.se + 1))
def XWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape),
  P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) → CircHolds P groups T td → CircBd P groups td → Es.length = offs.length →
  (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → ShapeFits P a offs s →
  IsPack P.F (2 * kwOf groups * P.n) (xW (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) (cornersA a s))
    (wd groups P.n fun im p i j => part im (Xint P td ed (corners P.con a s) p i j) + 6 * 2 ^ P.sx)
def YWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (tr : Trig) (ct sn : ℕ → ℤ) (X : ℕ) (Xv : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → (conW P (kwOf groups)).ok = true →
  groups.length = 5 → (∀ g ∈ groups, ∀ w ∈ g, w.q < 5) → (∀ g ∈ groups, g.length ≤ 9) → TrigHolds P tr ct sn → TrigBd P ct sn →
  IsPack P.F (2 * kwOf groups * P.n) X (wd groups P.n fun im p i j => part im (Xv p i j) + 6 * 2 ^ P.sx) → XBd P groups Xv → ∀ p < 5,
  IsPack P.F (48 * (P.n + 3)) (groupYW (conW P (kwOf groups)) X ((gosOf (conW P (kwOf groups)) tr groups).getD p ⟨[], 0, []⟩)).re
      (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).1 + P.kY) ∧
    IsPack P.F (48 * (P.n + 3)) (groupYW (conW P (kwOf groups)) X ((gosOf (conW P (kwOf groups)) tr groups).getD p ⟨[], 0, []⟩)).im
      (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).2 + P.kY)
def TestWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (xs : List XRow) (Y : List Pr) (Xv : ℕ → ℕ → ℕ → ℤ × ℤ) (t : ℕ),
  P.Good → groups.length = 5 → TrigBd P ct sn → TrigSq P ct sn → t ≤ 2 * P.k0 → XBd P groups Xv → Y.length = 5 →
  (∀ p < 5, IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).re (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).1 + P.kY) ∧
    IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).im (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).2 + P.kY)) →
  (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) →
  allL (testX (conB P) t (Nat.add (conB P).topA (Nat.mul t (conB P).rA)) (Nat.add (conB P).topA (Nat.mul (Nat.mul 6 t) (conB P).rA))
    (Nat.mul (conB P).tt (sumL (mapL Pr.re Y))) (Nat.mul (conB P).tt (sumL (mapL Pr.im Y))) Y) xs = true →
  ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    Six ((t : ℤ) - P.k0) (Vint groups ct sn Xv σ x y j) (Vint groups ct sn Xv σ x y ((j + 1) % P.n)) (Vint groups ct sn Xv σ x y ((j + 2) % P.n))
      (Vint groups ct sn Xv σ x y ((j + 3) % P.n))
end
end E99Hoop.Slim.S03
end

section -- E99Hoop.Sound.BoundsBase
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds
noncomputable section
def nn (r : IntWave) : ℕ := (r.p * r.p - r.p * r.q + r.q * r.q).toNat
def Zn (n : ℕ) : ℕ := nsq (31415927 ^ 2 * (4 * n) * 2 ^ 48 / (3 * 10 ^ 14) + 1)
def KI (n : ℕ) : ℕ :=
  match n with
  | 0 => 22501250
  | 1 => 22446435
  | 2 => 22287166
  | 3 => 22029001
  | _ => 21678028
theorem kerB_KI {n : ℕ} (hn : n ≤ 4) : kerB n = (KI n : ℝ) / (KI 0 : ℝ) := by
  have h : ∀ n ≤ 4, ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum = (KI n : ℤ) := by decide +kernel
  have h0 := h 0 (by norm_num)
  rw [kerB_eq n _ _ (h n hn) h0]
  push_cast
  rfl
def gw (i : ℕ) (ch : Bool) (r : IntWave) : ℝ := (π * ‖r.toCoef.k‖) ^ i / (if ch then kerB r.p.natAbs * kerB r.q.natAbs else 1)
def wN (i : ℕ) (ch : Bool) (r : IntWave) : ℕ :=
  if ch then Zn (nn r) ^ i * 2 ^ 24 * (KI 0 * KI 0) / (2 ^ (24 * i) * (KI r.p.natAbs * KI r.q.natAbs)) + 1
  else Zn (nn r) ^ i * 2 ^ 24 / 2 ^ (24 * i) + 1
theorem nn_cast (r : IntWave) : ((nn r : ℕ) : ℝ) = ((r.p * r.p - r.p * r.q + r.q * r.q : ℤ) : ℝ) := by
  have h : 0 ≤ r.p * r.p - r.p * r.q + r.q * r.q := by nlinarith [sq_nonneg (r.p - r.q), sq_nonneg r.p, sq_nonneg r.q, sq_nonneg (r.p + r.q)]
  have h2 : ((nn r : ℕ) : ℤ) = r.p * r.p - r.p * r.q + r.q * r.q := Int.toNat_of_nonneg h
  exact_mod_cast h2
theorem le_Zn (r : IntWave) : π * ‖r.toCoef.k‖ ≤ (Zn (nn r) : ℝ) / 2 ^ 24 := by
  have h1 := norm_k_sq r.toCoef
  have h2 : ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) := (nn_cast r).symm
  rw [h2] at h1
  have h3 := nsq_sq (31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1)
  have h4 : ((31415927 ^ 2 * (4 * nn r) * 2 ^ 48 : ℕ) : ℝ) ≤ ((31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1 : ℕ) : ℝ) * (3 * 10 ^ 14) := by
    have := Nat.lt_div_mul_add (a := 31415927 ^ 2 * (4 * nn r) * 2 ^ 48) (b := 3 * 10 ^ 14) (by norm_num)
    have h5 : 31415927 ^ 2 * (4 * nn r) * 2 ^ 48 ≤ (31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1) * (3 * 10 ^ 14) := by linarith
    exact_mod_cast h5
  rw [← Zn] at h3
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ h3
  generalize ((31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1 : ℕ) : ℝ) = X at *
  have h6 : π ^ 2 ≤ (31415927 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le (by have := Real.pi_lt_d20; norm_num at this ⊢; linarith) 2
  have h7 : (0 : ℝ) ≤ nn r := Nat.cast_nonneg _
  push_cast at h4
  rw [mul_pow, mul_pow, h1]
  have h8 : π ^ 2 * (4 * (nn r : ℝ) / 3) * (2 ^ 24) ^ 2 ≤ (31415927 / 10 ^ 7) ^ 2 * (4 * (nn r : ℝ) / 3) * (2 ^ 24) ^ 2 := by gcongr
  refine h8.trans ?_
  have h9 : (31415927 / 10 ^ 7) ^ 2 * (4 * (nn r : ℝ) / 3) * (2 ^ 24) ^ 2 * (3 * 10 ^ 14) = 31415927 ^ 2 * (4 * (nn r : ℝ)) * 2 ^ 48 := by ring
  refine le_of_mul_le_mul_right (a := (3 * 10 ^ 14 : ℝ)) ?_ (by norm_num)
  rw [h9]
  norm_num at h4 ⊢
  linarith
theorem gw_nonneg {r : IntWave} (hr : RowOK r) (i : ℕ) (ch : Bool) : 0 ≤ gw i ch r := by
  have h1 := (kerB_mem hr.2.1).1
  have h2 := (kerB_mem hr.2.2.1).1
  have h3 := Real.pi_pos
  unfold gw
  cases ch <;> simp <;> positivity
theorem div_cast_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_div_mul_add (a := a) (b := b) hb
  have h5 : a ≤ (a / b + 1) * b := by linarith
  exact_mod_cast h5
theorem KI_pos (n : ℕ) : 0 < KI n := by
  unfold KI
  split <;> norm_num
theorem gw_le {r : IntWave} (hr : RowOK r) (i : ℕ) (ch : Bool) : gw i ch r * 2 ^ 24 ≤ (wN i ch r : ℝ) := by
  have h0 : 0 ≤ π * ‖r.toCoef.k‖ := by have := Real.pi_pos; positivity
  have h1 : (π * ‖r.toCoef.k‖) ^ i ≤ ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i := pow_le_pow_left₀ h0 (le_Zn r) i
  cases ch
  · refine le_trans ?_ (div_cast_le _ _ (by positivity))
    simp only [gw, Bool.false_eq_true, if_false, div_one]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
    push_cast
    rw [div_pow, ← pow_mul]
    ring
  · have k0 : (0 : ℝ) < KI 0 := by exact_mod_cast KI_pos 0
    have k1 : (0 : ℝ) < KI r.p.natAbs := by exact_mod_cast KI_pos _
    have k2 : (0 : ℝ) < KI r.q.natAbs := by exact_mod_cast KI_pos _
    refine le_trans ?_ (div_cast_le _ _ (Nat.mul_pos (by positivity) (Nat.mul_pos (KI_pos _) (KI_pos _))))
    simp only [gw, if_true]
    rw [kerB_KI hr.2.1, kerB_KI hr.2.2.1]
    have h2 : (π * ‖r.toCoef.k‖) ^ i / ((KI r.p.natAbs : ℝ) / KI 0 * ((KI r.q.natAbs : ℝ) / KI 0)) * 2 ^ 24 ≤
        ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i / ((KI r.p.natAbs : ℝ) / KI 0 * ((KI r.q.natAbs : ℝ) / KI 0)) * 2 ^ 24 := by gcongr
    refine h2.trans (le_of_eq ?_)
    push_cast
    rw [div_pow, ← pow_mul]
    field_simp
    norm_num
def XYD (j : ℕ) : ℕ × ℕ × ℕ :=
  match j with
  | 0 => (4, 3, 5)
  | 1 => (4, 3, 5)
  | 2 => (20, 21, 29)
  | 3 => (3, 4, 5)
  | 4 => (28, 45, 53)
  | _ => (8, 15, 17)
def AprOK (n : ℕ) (S P : ℕ → ℕ) : Prop :=
  1024 ≤ S 0 ∧ (∀ j < 7, ∑ i ∈ Finset.range (j + 1), j.choose i * Zn n * S (j - i) ≤ S (j + 1) * 2 ^ 24) ∧
  ∀ j < 7, (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1 + 1), (j + 1).choose i * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, (j + 1).choose (i + 1 + 1) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1))) ≤ 3 * (j + 1) * (XYD j).1 * P j ∧
    (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1), j.choose i * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, j.choose (i + 1) * 3 ^ (i + 1) * P (j - (i + 1))) ≤ (XYD j).2.1 * P j
instance (n : ℕ) (S P : ℕ → ℕ) : Decidable (AprOK n S P) := by unfold AprOK; infer_instance
theorem XYD_ok (j : ℕ) : 0 < (XYD j).1 ∧ 0 < (XYD j).2.1 ∧ 0 < (XYD j).2.2 ∧ (XYD j).1 ^ 2 + (XYD j).2.1 ^ 2 ≤ (XYD j).2.2 ^ 2 := by
  unfold XYD
  split <;> norm_num
theorem AprOK.apri {n : ℕ} {S P : ℕ → ℕ} (h : AprOK n S P) :
    Apri ((Zn n : ℝ) / 2 ^ 24) (fun j => (S j : ℝ) / 1024) (fun j => (P j : ℝ) / 1024) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [le_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast h0
  · have h3 : ((∑ i ∈ Finset.range (j + 1), j.choose i * Zn n * S (j - i) : ℕ) : ℝ) ≤ ((S (j + 1) * 2 ^ 24 : ℕ) : ℝ) := by exact_mod_cast h1 j hj
    push_cast at h3
    have e : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((Zn n : ℝ) / 2 ^ 24) * ((S (j - i) : ℝ) / 1024) =
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Zn n : ℝ) * (S (j - i) : ℝ)) / (2 ^ 24 * 1024) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    ring
  · obtain ⟨hX, hY, hD, hXY⟩ := XYD_ok j
    obtain ⟨h3, h4⟩ := h2 j hj
    generalize (XYD j).1 = X at *
    generalize (XYD j).2.1 = Y at *
    generalize (XYD j).2.2 = D at *
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    refine ⟨(X : ℝ) / D, (Y : ℝ) / D, by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      exact_mod_cast hXY
    · have h5 : ((D * (3 * (∑ i ∈ Finset.range (j + 1 + 1), (j + 1).choose i * 3 ^ i * S (j + 1 - i)) +
          ∑ i ∈ Finset.range j, (j + 1).choose (i + 1 + 1) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1))) : ℕ) : ℝ) ≤
          ((3 * (j + 1) * X * P j : ℕ) : ℝ) := by exact_mod_cast h3
      have e : ∀ i : ℕ, j + 1 - (i + 1 + 1) = j - (i + 1) := fun i => by omega
      push_cast at h5
      simp only [e]
      simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
      rw [show 3 * ((j : ℝ) + 1) * X / D * (P j : ℝ) / 1024 = (3 * ((j : ℝ) + 1) * X * P j) / D / 1024 by ring]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [le_div_iff₀ hD', mul_comm]
      exact h5
    · have h5 : ((D * (3 * (∑ i ∈ Finset.range (j + 1), j.choose i * 3 ^ i * S (j - i)) +
          ∑ i ∈ Finset.range j, j.choose (i + 1) * 3 ^ (i + 1) * P (j - (i + 1))) : ℕ) : ℝ) ≤ ((Y * P j : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at h5
      simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
      rw [show (Y : ℝ) / D * (P j : ℝ) / 1024 = (Y * P j : ℝ) / D / 1024 by ring]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [le_div_iff₀ hD', mul_comm]
      exact h5
def aprS (n : ℕ) : List ℕ :=
  match n with
  | 1 => [1024, 3715, 17192, 93034, 568732, 3844907, 28333093, 225184609]
  | 3 => [1024, 6434, 46860, 381717, 3409401, 32950212, 341278637, 3760472603]
  | 4 => [1024, 7430, 61336, 560247, 5568865, 59555110, 679474205, 8216572383]
  | 7 => [1024, 9829, 104165, 1198248, 14792531, 194362104, 2700790566, 39489247048]
  | 9 => [1024, 11144, 132422, 1694822, 23142746, 334778388, 5102086753, 81554031751]
  | 12 => [1024, 12868, 174573, 2530026, 38872473, 629481070, 10693413451, 189836197314]
  | _ => []
def aprP (n : ℕ) : List ℕ :=
  match n with
  | 1 => [8484, 76355, 939849, 14845549, 291058327, 6879505050, 196242127068]
  | 3 => [11883, 106945, 1426051, 23821605, 482033092, 11568536914, 332148903444]
  | 4 => [13128, 118150, 1619095, 27672435, 568621676, 13767764891, 397065078308]
  | 7 => [16127, 145140, 2117067, 38367630, 823899445, 20530590118, 602078969541]
  | 9 => [17770, 163633, 2440466, 45634429, 1006132836, 25560650781, 759124023131]
  | 12 => [19925, 200483, 3122304, 60037188, 1364245636, 36278794019, 1088363820564]
  | _ => []
theorem apr_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), AprOK n (fun j => (aprS n).getD j 0) (fun j => (aprP n).getD j 0) := by decide +kernel
def apW (r : IntWave) (j : ℕ) : ℕ :=
  nsq (r.c.1.natAbs ^ 2 + r.c.2.natAbs ^ 2) * (aprP (nn r)).getD j 0 +
    ∑ l ∈ Finset.range 3, (nsq ((r.α.getD l (0, 0)).1.natAbs ^ 2 + (r.α.getD l (0, 0)).2.natAbs ^ 2) +
      nsq ((r.β.getD l (0, 0)).1.natAbs ^ 2 + (r.β.getD l (0, 0)).2.natAbs ^ 2)) *
      ∑ i ∈ Finset.range (j + 1), j.choose i * (6 * (l + 1)) ^ i * (aprS (nn r)).getD (j - i) 0
theorem norm_coef20 (x : ℤ × ℤ) : ‖coef20 x‖ * 2 ^ 20 ≤ (nsq (x.1.natAbs ^ 2 + x.2.natAbs ^ 2) : ℝ) := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) (nsq_sq _)
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  have h : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs]
  simp only [coef20]
  ring
def RowN (r : IntWave) : Prop := nn r ∈ ([1, 3, 4, 7, 9, 12] : List ℕ)
instance (r : IntWave) : Decidable (RowN r) := by unfold RowN; infer_instance
theorem apW_ge {r : IntWave} (hr : RowOK r) (hn : RowN r) (j : ℕ) (hj : j < 7) (t : ℝ) :
    ‖iteratedDeriv j (wt r.toCoef) t‖ * 2 ^ 30 ≤ (apW r j : ℝ) := by
  have h := (apr_all _ hn).apri.wave (le_Zn r) j hj t
  have hd : r.toCoef.deg = 3 := hr.1
  rw [hd] at h
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 30)
  refine h1.trans ?_
  rw [add_mul, Finset.sum_mul, apW]
  push_cast
  refine add_le_add ?_ (Finset.sum_le_sum fun l _ => ?_)
  · have h2 := mul_le_mul_of_nonneg_right (norm_coef20 r.c) (Nat.cast_nonneg ((aprP (nn r)).getD j 0) : (0 : ℝ) ≤ _)
    refine le_trans (le_of_eq ?_) h2
    rw [show r.toCoef.c = coef20 r.c from rfl]
    ring
  · have h2 := add_le_add (norm_coef20 (r.α.getD l (0, 0))) (norm_coef20 (r.β.getD l (0, 0)))
    have h3 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (6 * ((l : ℝ) + 1)) ^ i * (((aprS (nn r)).getD (j - i) 0 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    refine le_trans (le_of_eq ?_) h4
    rw [show r.toCoef.α l = coef20 (r.α.getD l (0, 0)) from rfl, show r.toCoef.β l = coef20 (r.β.getD l (0, 0)) from rfl]
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
theorem apW_sum (T : List IntWave) (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i : ℕ) (ch : Bool) (j : ℕ) (hj : j < 7) (t : ℝ) :
    wsum (gw i ch) T j t * 2 ^ 54 ≤ (((T.map fun r => wN i ch r * apW r j).sum : ℕ) : ℝ) := by
  induction T with
  | nil => simp [wsum]
  | cons r T ih =>
    have h1 := ih fun r' h => hT r' (by simp [h])
    obtain ⟨h2, h3⟩ := hT r (by simp)
    have h4 := mul_le_mul (gw_le h2 i ch) (apW_ge h2 h3 j hj t) (by positivity) (Nat.cast_nonneg _)
    rw [wsum_cons, List.map_cons, List.sum_cons]
    push_cast at h1 ⊢
    nlinarith
theorem polSize_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), (aprP n).getD 0 0 ≤ 20 * 1024 ∧ (aprP n).getD 1 0 ≤ 196 * 1024 ∧
    (aprP n).getD 2 0 ≤ 3050 * 1024 ∧ (aprP n).getD 3 0 ≤ 58640 * 1024 ∧ (aprP n).getD 4 0 ≤ 1332300 * 1024 := by decide
theorem polSize {r : IntWave} (hn : RowN r) (t : ℝ) : PolSize r.toCoef t := by
  have h := (apr_all _ hn).apri
  obtain ⟨h0, h1, h2, h3, h4⟩ := polSize_all _ hn
  have key : ∀ j < 7, ∀ B : ℕ, (aprP (nn r)).getD j 0 ≤ B * 1024 → |Pd r.toCoef j t| ≤ (B : ℝ) := by
    intro j hj B hB
    refine (h.pol (le_Zn r) j hj t).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hB
  exact ⟨key 0 (by norm_num) _ h0, key 1 (by norm_num) _ h1, key 2 (by norm_num) _ h2, key 3 (by norm_num) _ h3, key 4 (by norm_num) _ h4⟩
theorem derivSum_eq_wsum (T : List IntWave) (j i : ℕ) (t : ℝ) : derivSum (T.map IntWave.toCoef) j i t = wsum (gw i false) T j t := by
  rw [derivSum_eq, wsum, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun r _ => ?_
  simp [gw]
theorem derivSum_changed_eq_wsum (T : List IntWave) (hT : ∀ r ∈ T, RowOK r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map changed) j i t = wsum (gw i true) T j t := by
  rw [derivSum_eq, wsum, List.map_map, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun r hr => ?_
  have h1 := (kerB_mem (hT r hr).2.1).1
  have h2 := (kerB_mem (hT r hr).2.2.1).1
  have h3 : 0 < kerB r.p.natAbs * kerB r.q.natAbs := mul_pos h1 h2
  simp only [Function.comp_apply, k_changed, iteratedDeriv_wt_changed, gw, if_true]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show r.toCoef.p = r.p from rfl, show r.toCoef.q = r.q from rfl, abs_of_pos h3]
  ring
def KeyOK (T : List IntWave) (κ : Key) (j i : ℕ) (ch : Bool) (m c : ℝ) : Prop :=
  κ.j = j ∧ κ.W = T.map (wN i ch) ∧ m * 2 ^ 21 ≤ (κ.M : ℝ) ∧ (κ.C : ℝ) ≤ c * 2 ^ 64
theorem stepBounds_of_check {T : List IntWave} {C : StepConst} {ns : List (ℤ × ℕ)} (hns : spans ns) (hT : ∀ r ∈ T, RowOK r ∧ RowN r)
    {a20 a10 a11 a02 a01 c40 c31 c22 c21 c13 c12 c11 c04 c03 c02 c01 : Key}
    (hok : ∀ n ∈ ns, nodeOK T [a20, a10, a11, a02, a01, c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01] n = true)
    (M60 M51 : ℕ) (h60 : (T.map fun r => wN 0 true r * apW r 6).sum ≤ M60 * 2 ^ 54) (h51 : (T.map fun r => wN 1 true r * apW r 5).sum ≤ M51 * 2 ^ 54)
    (k40 : KeyOK T c40 4 0 true M60 C.c40) (k31 : KeyOK T c31 3 1 true M51 C.c31)
    (k22 : KeyOK T c22 2 2 true (158 * C.c40) C.c22) (k21 : KeyOK T c21 2 1 true (13 * C.c40) C.c21)
    (k13 : KeyOK T c13 1 3 true (158 * C.c31) C.c13) (k12 : KeyOK T c12 1 2 true (13 * C.c31) C.c12) (k11 : KeyOK T c11 1 1 true C.c31 C.c11)
    (k04 : KeyOK T c04 0 4 true (158 * C.c22) C.c04) (k03 : KeyOK T c03 0 3 true (13 * C.c22) C.c03) (k02 : KeyOK T c02 0 2 true C.c22 C.c02)
    (k01 : KeyOK T c01 0 1 true C.c21 C.c01)
    (l20 : KeyOK T a20 2 0 false C.c40 C.a20) (l10 : KeyOK T a10 1 0 false (C.c31 * (10 / 36)) C.a10) (l11 : KeyOK T a11 1 1 false C.c31 C.a11)
    (l02 : KeyOK T a02 0 2 false C.c22 C.a02) (l01 : KeyOK T a01 0 1 false C.c21 C.a01) :
    StepBounds (T.map IntWave.toCoef) C := by
  have hT1 : ∀ r ∈ T, RowOK r := fun r hr => (hT r hr).1
  have key : ∀ {κ : Key} {j i : ℕ} {ch : Bool} {m c : ℝ}, κ ∈ [a20, a10, a11, a02, a01, c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01] →
      KeyOK T κ j i ch m c → j ≤ 4 → (∀ t : ℝ, wsum (gw i ch) T (j + 2) t ≤ m) → ∀ t : ℝ, wsum (gw i ch) T j t ≤ c := by
    intro κ j i ch m c hκ hk hj hm t
    obtain ⟨rfl, h2, h3, h4⟩ := hk
    have h5 := grid hns hok hT1 (fun r hr t => polSize (hT r hr).2 t) (fun r hr => gw_nonneg (hT1 r hr) i ch) (wN i ch)
      (fun r hr => gw_le (hT1 r hr) i ch) hκ hj h2 h3 hm t
    exact le_of_mul_le_mul_right (h5.trans h4) (by positivity)
  have z13 : ∀ r ∈ T, π * ‖r.toCoef.k‖ ≤ 12567 / 1000 ∧ 36 / 10 ≤ π * ‖r.toCoef.k‖ := by
    intro r hr
    have h1 := norm_k_sq r.toCoef
    rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
    have h2 : 1 ≤ nn r ∧ nn r ≤ 12 := by
      have := (hT r hr).2
      simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    have h3 : (1 : ℝ) ≤ nn r := by exact_mod_cast h2.1
    have h4 : ((nn r : ℕ) : ℝ) ≤ 12 := by exact_mod_cast h2.2
    have h5 := Real.pi_lt_d4
    have h6 := Real.pi_gt_d4
    have h7 := norm_nonneg r.toCoef.k
    have h8 : ‖r.toCoef.k‖ ≤ 4 := le_of_sq_le_sq (by rw [h1]; linarith) (by norm_num)
    have h9 : 1154 / 1000 ≤ ‖r.toCoef.k‖ := le_of_sq_le_sq (by rw [h1]; linarith) h7
    constructor
    · norm_num at h5
      nlinarith
    · norm_num at h6
      nlinarith
  have up1 : ∀ (i : ℕ) (r : IntWave), r ∈ T → gw (i + 1) true r ≤ 12567 / 1000 * gw i true r := by
    intro i r hr
    have h1 := gw_nonneg (hT1 r hr) i true
    have h2 : gw (i + 1) true r = π * ‖r.toCoef.k‖ * gw i true r := by simp only [gw, pow_succ]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (z13 r hr).1 h1
  have up2 : ∀ (i : ℕ) (r : IntWave), r ∈ T → gw (i + 2) true r ≤ 158 * gw i true r := by
    intro i r hr
    have h1 := gw_nonneg (hT1 r hr) i true
    have h2 := up1 (i + 1) r hr
    have h3 := up1 i r hr
    linarith
  have dn : ∀ (i : ℕ) (r : IntWave), r ∈ T → gw i false r ≤ 1 * gw i true r := by
    intro i r hr
    obtain ⟨a1, a2⟩ := kerB_mem (hT1 r hr).2.1
    obtain ⟨b1, b2⟩ := kerB_mem (hT1 r hr).2.2.1
    have h1 := gw_nonneg (hT1 r hr) i false
    simp only [gw, Bool.false_eq_true, if_false, if_true, div_one, one_mul] at h1 ⊢
    exact le_div_self h1 (mul_pos a1 b1) (mul_le_one₀ a2 b1.le b2)
  have dn1 : ∀ r : IntWave, r ∈ T → gw 0 false r ≤ 10 / 36 * gw 1 true r := by
    intro r hr
    have h1 := dn 0 r hr
    have h2 : gw 1 true r = π * ‖r.toCoef.k‖ * gw 0 true r := by simp only [gw]; ring
    have h3 := mul_le_mul_of_nonneg_right (z13 r hr).2 (gw_nonneg (hT1 r hr) 0 true)
    rw [h2]
    linarith
  have q40 := key (by simp) k40 (by norm_num) fun t => by
    have h1 : wsum (gw 0 true) T 6 t * 2 ^ 54 ≤ (M60 : ℝ) * 2 ^ 54 := (apW_sum T hT 0 true 6 (by norm_num) t).trans (by exact_mod_cast h60)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have q31 := key (by simp) k31 (by norm_num) fun t => by
    have h1 : wsum (gw 1 true) T 5 t * 2 ^ 54 ≤ (M51 : ℝ) * 2 ^ 54 := (apW_sum T hT 1 true 5 (by norm_num) t).trans (by exact_mod_cast h51)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have n40 : 0 ≤ C.c40 := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (gw_nonneg (hT1 r hr) 0 true) (norm_nonneg _)) (q40 0)
  have n31 : 0 ≤ C.c31 := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (gw_nonneg (hT1 r hr) 1 true) (norm_nonneg _)) (q31 0)
  have q22 := key (by simp) k22 (by norm_num) fun t => (wsum_le_wsum 158 (up2 0) 4 t).trans (by linarith [q40 t])
  have q21 := key (by simp) k21 (by norm_num) fun t => (wsum_le_wsum _ (up1 0) 4 t).trans (by linarith [q40 t])
  have n22 : 0 ≤ C.c22 := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (gw_nonneg (hT1 r hr) 2 true) (norm_nonneg _)) (q22 0)
  have q13 := key (by simp) k13 (by norm_num) fun t => (wsum_le_wsum 158 (up2 1) 3 t).trans (by linarith [q31 t])
  have q12 := key (by simp) k12 (by norm_num) fun t => (wsum_le_wsum _ (up1 1) 3 t).trans (by linarith [q31 t])
  have q11 := key (by simp) k11 (by norm_num) q31
  have q04 := key (by simp) k04 (by norm_num) fun t => (wsum_le_wsum 158 (up2 2) 2 t).trans (by linarith [q22 t])
  have q03 := key (by simp) k03 (by norm_num) fun t => (wsum_le_wsum _ (up1 2) 2 t).trans (by linarith [q22 t])
  have q02 := key (by simp) k02 (by norm_num) q22
  have q01 := key (by simp) k01 (by norm_num) q21
  have p20 := key (by simp) l20 (by norm_num) fun t => (wsum_le_wsum 1 (dn 0) 4 t).trans (by linarith [q40 t])
  have p10 := key (by simp) l10 (by norm_num) fun t => (wsum_le_wsum _ dn1 3 t).trans (by linarith [q31 t])
  have p11 := key (by simp) l11 (by norm_num) fun t => (wsum_le_wsum 1 (dn 1) 3 t).trans (by linarith [q31 t])
  have p02 := key (by simp) l02 (by norm_num) fun t => (wsum_le_wsum 1 (dn 2) 2 t).trans (by linarith [q22 t])
  have p01 := key (by simp) l01 (by norm_num) fun t => (wsum_le_wsum 1 (dn 1) 2 t).trans (by linarith [q21 t])
  have e := derivSum_eq_wsum T
  have e' := derivSum_changed_eq_wsum T hT1
  exact ⟨fun t => (e 2 0 t).trans_le (p20 t), fun t => (e 1 0 t).trans_le (p10 t), fun t => (e 1 1 t).trans_le (p11 t),
    fun t => (e 0 2 t).trans_le (p02 t), fun t => (e 0 1 t).trans_le (p01 t), fun t => (e' 4 0 t).trans_le (q40 t),
    fun t => (e' 3 1 t).trans_le (q31 t), fun t => (e' 2 2 t).trans_le (q22 t), fun t => (e' 2 1 t).trans_le (q21 t),
    fun t => (e' 1 3 t).trans_le (q13 t), fun t => (e' 1 2 t).trans_le (q12 t), fun t => (e' 1 1 t).trans_le (q11 t),
    fun t => (e' 0 4 t).trans_le (q04 t), fun t => (e' 0 3 t).trans_le (q03 t), fun t => (e' 0 2 t).trans_le (q02 t),
    fun t => (e' 0 1 t).trans_le (q01 t)⟩
end
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Sound.LineA
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
theorem lineALemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (hG : Good C) :
    LineALemma ws C :=
  LineAH.lineA_of_long hC fun m t _ hI _ _ _ hc h0 h1 => long_side hC hws hG m t hI hc h0 h1
end E99Hoop.Sound
end

section -- E99Hoop.Sound.TipLine
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
namespace TipH
theorem mid_one (m : R2d) (R ψ A₁ A₂ : ℝ) :
    m - (R * Real.cos (π - A₁ - A₂)) • e ψ + (R * Real.cos A₁) • e (ψ + (π - A₂)) = m - (R * Real.sin A₂) • e (ψ + A₁ - π / 2) := by
  rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.cos_pi_sub, show ψ + (π - A₂) = ψ - A₂ + π by ring, e_add_pi]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.cos_sub, Real.sin_add]
    ring
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.sin_sub, Real.sin_add]
    ring
theorem mid_two (m : R2d) (R ψ A₁ A₂ : ℝ) :
    m - (R * Real.cos (π - A₁ - A₂)) • e ψ + (R * Real.cos A₂) • e (ψ + (π + A₁)) = m - (R * Real.sin A₁) • e (ψ - A₂ + π / 2) := by
  rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.cos_pi_sub, show ψ + (π + A₁) = ψ + A₁ + π by ring, e_add_pi]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.sin_sub, Real.cos_sub]
    ring
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.sin_add, Real.sin_sub, Real.cos_sub]
    ring
theorem circSum_moved (ws : List WaveCoef) (m : R2d) (ψ : ℝ) {α A₁ A₂ B₁ B₂ B₃ : ℝ}
    (h1 : |B₁| < π / 2) (h2 : |B₂| < π / 2) (h3 : |B₃| < π / 2) (c1 : Real.cos B₁ = circR α * Real.sin A₁)
    (c2 : Real.cos B₂ = circR α * Real.sin A₂) (c3 : Real.cos B₃ = circR α * Real.sin (π - A₁ - A₂)) :
    circSum (tablePhi ws) (m - (circR α * Real.cos (π - A₁ - A₂)) • e ψ) (ψ - (π - A₁ - A₂)) α A₁ (π - A₁ - A₂) =
      sideVal ws m (ψ + π / 2) B₃ + sideVal ws (m - (circR α * Real.sin A₂) • e (ψ + A₁ - π / 2)) (ψ + (π - A₂) + π / 2) B₁ +
        sideVal ws (m - (circR α * Real.sin A₁) • e (ψ - A₂ + π / 2)) (ψ + (π + A₁) + π / 2) B₂ := by
  rw [circSum_sides ws _ _ α (by ring : A₁ + A₂ + (π - A₁ - A₂) = π) h1 h2 h3 c1 c2 c3, ← mid_one, ← mid_two,
    show ψ - (π - A₁ - A₂) + (π - A₁ - A₂) = ψ by ring,
    show ψ - (π - A₁ - A₂) + 2 * (π - A₁ - A₂) + A₁ = ψ + (π - A₂) by ring,
    show ψ - (π - A₁ - A₂) + 2 * (π - A₁ - A₂) + 2 * A₁ + A₂ = ψ + (π + A₁) by ring, sub_add_cancel]
def walk (ws : List WaveCoef) (m : R2d) (ψ t₁ t₂ s : ℝ) : ℝ :=
  sideVal ws m (ψ + π / 2) (Real.arccos (hc (1 - t₁ - t₂) s)) +
    sideVal ws (m - hc t₂ s • e (ψ + π / 3 - π / 2 + (t₁ - 1 / 3) * s)) (ψ + π - π / 3 + π / 2 + -(t₂ - 1 / 3) * s) (Real.arccos (hc t₁ s)) +
    sideVal ws (m - hc t₁ s • e (ψ - π / 3 + π / 2 + -(t₂ - 1 / 3) * s)) (ψ + π + π / 3 + π / 2 + (t₁ - 1 / 3) * s) (Real.arccos (hc t₂ s)) -
    (2 * (hc t₁ s * hc t₂ s * Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s)) - √3 / 4)
theorem walk_eq (ws : List WaveCoef) (m : R2d) (ψ : ℝ) {t₁ t₂ s : ℝ} (hs : s ∈ Ip) (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : t₁ + t₂ ≤ 1) :
    circSum (tablePhi ws) (m - (circR (π / 3 - s / 3) * Real.cos (π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂))) • e ψ)
        (ψ - (π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂))) (π / 3 - s / 3) (π / 3 - s / 3 + s * t₁)
        (π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂)) -
      excess (π / 3 - s / 3) (π / 3 - s / 3 + s * t₁) (π / 3 - s / 3 + s * t₂) = walk ws m ψ t₁ t₂ s := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |Real.arccos (hc t s)| < π / 2 ∧ Real.cos (Real.arccos (hc t s)) = hc t s := by
    intro t t0 t1
    obtain ⟨⟨c0, c1⟩, -⟩ := rate_bounds hs t0 t1
    exact (arccos_side (by linarith) (by linarith)).2.2
  obtain ⟨a1, b1⟩ := key t₁ h1 (by linarith)
  obtain ⟨a2, b2⟩ := key t₂ h2 (by linarith)
  obtain ⟨a3, b3⟩ := key (1 - t₁ - t₂) (by linarith) (by linarith)
  have e3 : π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂) = π / 3 - s / 3 + s * (1 - t₁ - t₂) := by ring
  rw [circSum_moved ws m ψ a1 a2 a3 (by rw [b1, hc_eq hs]) (by rw [b2, hc_eq hs]) (by rw [b3, e3, hc_eq hs]), hc_eq hs, hc_eq hs, walk]
  have x1 : excess (π / 3 - s / 3) (π / 3 - s / 3 + s * t₁) (π / 3 - s / 3 + s * t₂) =
      2 * (hc t₁ s * hc t₂ s * Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s)) - √3 / 4 := by
    rw [excess, ← hc_eq hs t₁, ← hc_eq hs t₂, show π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂) =
      π / 3 + (2 / 3 - t₁ - t₂) * s by ring]
    ring
  rw [x1, show ψ + (π / 3 - s / 3 + s * t₁) - π / 2 = ψ + π / 3 - π / 2 + (t₁ - 1 / 3) * s by ring,
    show ψ + (π - (π / 3 - s / 3 + s * t₂)) + π / 2 = ψ + π - π / 3 + π / 2 + -(t₂ - 1 / 3) * s by ring,
    show ψ - (π / 3 - s / 3 + s * t₂) + π / 2 = ψ - π / 3 + π / 2 + -(t₂ - 1 / 3) * s by ring,
    show ψ + (π + (π / 3 - s / 3 + s * t₁)) + π / 2 = ψ + π + π / 3 + π / 2 + (t₁ - 1 / 3) * s by ring]
theorem walk_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : R2d) (ψ : ℝ) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (h23 : t₂ ≤ 1 - t₁ - t₂) : ∃ S1 S2 : ℝ → ℝ, Path2 Ip (walk ws m ψ t₁ t₂) S1 S2 ∧ ∀ s ∈ Ip, -boundTip C ≤ S2 s := by
  obtain ⟨h0, hl, h11, h02, h01⟩ := const_nonneg hC
  have h2 : 0 ≤ t₂ := h1.trans h12
  obtain ⟨F1, F2, hF, bF⟩ := fixed_side hC m (ψ + π / 2) (by linarith : 0 ≤ 1 - t₁ - t₂) (by linarith)
  obtain ⟨G1, G2, hG, bG⟩ := moving_side hC m (ψ + π / 3 - π / 2) (t₁ - 1 / 3) (ψ + π - π / 3 + π / 2) (-(t₂ - 1 / 3)) h1 (by linarith) h2
    (by linarith)
  obtain ⟨H1, H2, hH, bH⟩ := moving_side hC m (ψ - π / 3 + π / 2) (-(t₂ - 1 / 3)) (ψ + π + π / 3 + π / 2) (t₁ - 1 / 3) h2 (by linarith) h1
    (by linarith)
  obtain ⟨E1, E2, hE, bE⟩ := area_path h1 h12 h23
  refine ⟨_, _, ((hF.add hG).add hH).sub hE, fun s hs => ?_⟩
  have k1 := (abs_le.1 (bF s hs)).1
  have k2 := (abs_le.1 (bG s hs)).1
  have k3 := (abs_le.1 (bH s hs)).1
  have k4 := bE s hs
  have k5 := total_le h0 hl h11 h02 h01 h1 h12 h23
  linarith
end TipH
open TipH in
theorem tipLineLemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : TipLineLemma ws C := by
  intro σ₁ t₁ t₂ m hσ hσ1 h1 h12 h23 hm σ s0 s1 O ω
  have h2 : 0 ≤ t₂ := h1.trans h12
  have h3 : t₁ + t₂ ≤ 1 := by linarith
  have hsub : ∀ s ∈ Set.Icc 0 σ₁, s ∈ Ip := fun s hs => ⟨hs.1, hs.2.trans hσ1⟩
  have hs : σ ∈ Ip := hsub σ ⟨s0, s1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = π - (π / 3 - σ / 3 + σ * t₁) - (π / 3 - σ / 3 + σ * t₂) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = ω + A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : R2d, M = O + (circR (π / 3 - σ / 3) * Real.cos A) • e ψ := ⟨_, rfl⟩
  obtain ⟨S1, S2, hS, bS⟩ := walk_path hC M ψ h1 h12 h23
  have hcont : ContinuousOn (walk ws M ψ t₁ t₂) (Set.Icc 0 σ₁) := fun s hs' =>
    (hS.d1 s (hsub s hs')).continuousAt.continuousWithinAt
  have h := Path2.le_interp hσ hcont (hS.mono fun s hs' => hsub s (Set.Ioo_subset_Icc_self hs'))
    (fun s hs' => bS s (hsub s (Set.Ioo_subset_Icc_self hs'))) σ s0 s1
  have w0 : walk ws M ψ t₁ t₂ 0 ≤ 0 := by
    have hu : Claim (tablePhi ws) (π / 3 - 0 / 3) (π / 3 - 0 / 3 + 0 * t₁) (π / 3 - 0 / 3 + 0 * t₂) 0 := by
      rw [zero_div, sub_zero, zero_mul, zero_mul, add_zero]
      exact claim_unit ws
    rw [← walk_eq ws M ψ (hsub 0 ⟨le_refl 0, hσ.le⟩) h1 h2 h3]
    linarith [hu (M - (circR (π / 3 - 0 / 3) * Real.cos (π - (π / 3 - 0 / 3 + 0 * t₁) - (π / 3 - 0 / 3 + 0 * t₂))) • e ψ)
      (ψ - (π - (π / 3 - 0 / 3 + 0 * t₁) - (π / 3 - 0 / 3 + 0 * t₂)))]
  have w1 : walk ws M ψ t₁ t₂ σ₁ ≤ -m := by
    rw [← walk_eq ws M ψ (hsub σ₁ ⟨hσ.le, le_refl σ₁⟩) h1 h2 h3]
    linarith [hm (M - (circR (π / 3 - σ₁ / 3) * Real.cos (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂))) • e ψ)
      (ψ - (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂)))]
  have w2 := walk_eq ws M ψ hs h1 h2 h3
  rw [← hA] at w2 ⊢
  rw [show M - (circR (π / 3 - σ / 3) * Real.cos A) • e ψ = O by rw [hM, add_sub_cancel_right], show ψ - A = ω by rw [hψ]; ring] at w2
  have h4 : ((σ₁ - σ) * walk ws M ψ t₁ t₂ 0 + (σ - 0) * walk ws M ψ t₁ t₂ σ₁) / (σ₁ - 0) ≤ -(σ / σ₁ * m) := by
    rw [sub_zero, sub_zero, div_le_iff₀ hσ]
    have k1 := mul_nonneg (sub_nonneg.2 s1) (neg_nonneg.2 w0)
    have k2 := mul_le_mul_of_nonneg_left w1 s0
    have k3 : -(σ / σ₁ * m) * σ₁ = -(σ * m) := by
      field_simp
    rw [k3]
    linarith
  rw [sub_zero] at h
  rw [sub_zero] at h4
  linarith
end
end E99Hoop.Sound
end
