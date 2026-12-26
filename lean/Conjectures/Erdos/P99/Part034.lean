import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part030
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part032
import Conjectures.Erdos.P99.Part033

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

section -- Erdos99Lean.KCount
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem intervalIntegrable_card_edgesLeaving (A : Finset R2d) (φ : R2d → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun r => ((edgesLeaving A (sublevelCore A φ r)).card : ℝ))
      MeasureTheory.volume a b := by
  have hfun : (fun r => ((edgesLeaving A (sublevelCore A φ r)).card : ℝ)) =
      ∑ e ∈ unitEdges A, (leaveSet φ e).indicator (fun _ => (1 : ℝ)) := by
    funext r
    rw [card_edgesLeaving_sublevelCore, Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum (unitEdges A) (fun e _ => intervalIntegrable_leaveSet φ e a b)
theorem faceLenIn_mono (A : Finset R2d) {S S' : Finset R2d} (h : S ⊆ S') (F : Set ℂ) :
    faceLenIn A S F ≤ faceLenIn A S' F := by
  unfold faceLenIn
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun z hz => h (he.2 z hz)⟩
theorem IsPinned.cut_sublevel {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (φ : R2d → ℝ) (I : Finset R2d) (hI : I.Nonempty) (hIC : I ⊆ core A) (hI0 : ∀ v ∈ I, φ v ≤ 0)
    (d : ℝ) (hD : ∀ p ∈ diamPoints A, d ≤ φ p) (F : Set ℂ) (hF : F ∈ coreFaces A)
    (r : ℝ) (hr0 : 0 < r) (hrd : r ≤ d) :
    3 + (faceLenIn A I F : ℝ) / 2 ≤ ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) := by
  have hIS : I ⊆ sublevelCore A φ r := by
    intro v hv
    rw [mem_sublevelCore]
    exact ⟨hIC hv, lt_of_le_of_lt (hI0 v hv) hr0⟩
  have hSC : sublevelCore A φ r ⊆ core A := fun v hv => ((mem_sublevelCore A φ r v).1 hv).1
  have hST : ∀ p ∈ sublevelCore A φ r, p ∉ diamPoints A := by
    intro p hp hpd
    have h1 := ((mem_sublevelCore A φ r p).1 hp).2
    have h2 := hD p hpd
    linarith
  obtain ⟨v, hv⟩ := hI
  have h := hA.cut_ineq_one_face hsep htf (sublevelCore A φ r) ⟨v, hIS hv⟩ hSC hST F hF
  have hm := faceLenIn_mono A hIS F
  have h' : (6 : ℝ) + (faceLenIn A (sublevelCore A φ r) F : ℝ) ≤
      2 * ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) := by
    exact_mod_cast h
  have hm' : (faceLenIn A I F : ℝ) ≤ (faceLenIn A (sublevelCore A φ r) F : ℝ) := by
    exact_mod_cast hm
  linarith
theorem IsPinned.kcount {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (φ : R2d → ℝ) (hφ : LipschitzWith 1 φ) (I : Finset R2d) (hI : I.Nonempty) (hIC : I ⊆ core A)
    (hI0 : ∀ v ∈ I, φ v ≤ 0) (d : ℝ) (hd : 0 ≤ d) (hD : ∀ p ∈ diamPoints A, d ≤ φ p)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤ 2 * ((touchedEdges A φ 0 d).card : ℝ) := by
  have hZ1 := coarea_sublevel A φ hφ 0 d
  rw [intervalIntegral.integral_of_le hd] at hZ1
  have hlow := MeasureTheory.setIntegral_ge_of_const_le (μ := MeasureTheory.volume)
    (s := Set.Ioc (0 : ℝ) d) (c := 3 + (faceLenIn A I F : ℝ) / 2)
    (f := fun r => ((edgesLeaving A (sublevelCore A φ r)).card : ℝ)) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (fun r hr => hA.cut_sublevel hsep htf φ I hI hIC hI0 d hD F hF r hr.1 hr.2)
    (intervalIntegrable_card_edgesLeaving A φ 0 d).1
  rw [Real.volume_real_Ioc_of_le hd, sub_zero, smul_eq_mul] at hlow
  nlinarith [hlow, hZ1]
theorem IsPinned.kcount_dist {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (I : Finset R2d) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set R2d)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set R2d)) 0 d).card : ℝ) :=
  hA.kcount hsep htf _ (Metric.lipschitz_infDist_pt (I : Set R2d)) I hI hIC
    (fun _ hv => (Metric.infDist_zero_of_mem (Finset.mem_coe.2 hv)).le) d hd hD F hF
theorem IsNormalForm.kcount_dist {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (I : Finset R2d) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set R2d)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set R2d)) 0 d).card : ℝ) :=
  hA.isPinned.kcount_dist hsep htf I hI hIC d hd hD F hF
theorem IsMinimalOptimum.kcount_dist {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (I : Finset R2d) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set R2d)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set R2d)) 0 d).card : ℝ) :=
  h.isNormalForm.kcount_dist h.isOptimal.sep h.triangleFree I hI hIC d hd hD F hF
theorem IsLexMinimalOptimum.kcount_dist {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (I : Finset R2d) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set R2d)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set R2d)) 0 d).card : ℝ) :=
  h.isMinimalOptimum.kcount_dist I hI hIC d hd hD F hF
theorem card_unitEdges_add_four_le (A : Finset R2d)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hC : 3 ≤ (core A).card) :
    (unitEdges A).card + 4 ≤ 2 * (core A).card := by
  have hCA : core A ⊆ A := core_subset A
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hX := Erdos99.cVerts_sep hS
  have htri := Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hCA)
  have hCne : (core A).Nonempty := Finset.card_pos.1 (by omega)
  have hne : (Erdos99.cVerts (core A)).Nonempty := hCne.image _
  have hv : (Erdos99.cVerts (core A)).card = (core A).card := cVerts_card (core A)
  have he : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
      (unitEdges A).card := by
    have h1 : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
        (edgesWithin A (core A)).card := card_cUnitEdges_eq_edgesWithin A (core A) hCA
    rw [h1]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [mk_mem_edgesWithin, mk_mem_unitEdges]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, (mem_core A p).2 ⟨h.1, q, h.2.1, h.2.2⟩,
          (mem_core A q).2 ⟨h.2.1, p, h.1, by rw [dist_comm]; exact h.2.2⟩⟩
  obtain ⟨f0, hf0, -⟩ := exists_unbounded_unitFace (core A) hS
  by_cases h1 : ∃ f1 ∈ unitFaces (core A), f1 ≠ f0
  · obtain ⟨f1, hf1, hne1⟩ := h1
    have hc := plane_unit_count _ hX htri hne f1 hf1 ∅
      (fun f hf => absurd hf (Finset.notMem_empty f))
    have h4 : 4 ≤ planeFaceLen (Erdos99.cVerts (core A)) f1 :=
      four_le_bdryEdges_of_ne _ hX htri hf0 hf1 hne1
    rw [Finset.sum_empty, add_zero] at hc
    omega
  · simp only [not_exists, not_and, ne_eq, not_not] at h1
    have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
    have heul := EstablishedExternalResults.euler_ineq _ rfl hP hne
    have hle : (EstablishedExternalResults.faces (Erdos99.cVerts (core A))
        (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A)))).encard ≤ 1 := by
      rw [Set.encard_le_one_iff]
      intro a b ha hb
      rw [h1 a ha, h1 b hb]
    have h2 : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card : ℕ∞) + 2 ≤
        1 + ((Erdos99.cVerts (core A)).card : ℕ∞) := heul.trans (by gcongr)
    have h3 : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card + 2 ≤
        1 + (Erdos99.cVerts (core A)).card := by
      exact_mod_cast h2
    omega
end Erdos99Lean
end

section -- Erdos99Lean.PCBPlus
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsLexMinimalOptimum.hasPointwiseStress {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) : E99.Skeleton.HasPointwiseStress A :=
  E99.SkeletonMain.hasPointwiseStress_of_isContactMinimal
    (n := n) (A := A) ((isLexMinimalOptimum_iff_isContactMinimal n A).1 hA :
      E99.ContactMinimal.IsContactMinimal n A) hn
def IsStress (A : Finset R2d) (ω μ : R2d → R2d → ℝ) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, 0 ≤ ω x y) ∧ (∀ x ∈ A, ∀ y ∈ A, 0 ≤ μ x y) ∧
  (∀ x ∈ A, ∀ y ∈ A, ω x y = ω y x) ∧ (∀ x ∈ A, ∀ y ∈ A, μ x y = μ y x) ∧
  (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1 → ω x y = 0) ∧
  (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ Metric.diam (A : Set R2d) → μ x y = 0) ∧
  ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = ∑ y ∈ A, μ x y • (x - y)
def IsProperStress (A : Finset R2d) (ω μ : R2d → R2d → ℝ) : Prop :=
  IsStress A ω μ ∧ ∃ x ∈ A, ∃ y ∈ A, μ x y ≠ 0
def IsStrictStress (A : Finset R2d) (ω μ : R2d → R2d → ℝ) : Prop :=
  IsStress A ω μ ∧ (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 < ω x y) ∧
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) → 0 < μ x y
noncomputable def onPairs (A : Finset R2d) (f : R2d → R2d → ℝ) (x y : R2d) : ℝ :=
  if x ∈ A ∧ y ∈ A then f x y else 0
theorem onPairs_of_mem {A : Finset R2d} {f : R2d → R2d → ℝ} {x y : R2d} (hx : x ∈ A) (hy : y ∈ A) :
    onPairs A f x y = f x y := if_pos ⟨hx, hy⟩
theorem onPairs_of_not {A : Finset R2d} {f : R2d → R2d → ℝ} {x y : R2d} (h : ¬ (x ∈ A ∧ y ∈ A)) :
    onPairs A f x y = 0 := if_neg h
theorem exists_isStrictStress_of_hasPointwiseStress {A : Finset R2d}
    (h : E99.Skeleton.HasPointwiseStress A) : ∃ ω μ : R2d → R2d → ℝ, IsStrictStress A ω μ := by
  obtain ⟨lam, mu, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨lam, mu, ⟨fun x _ y _ => h1 x y, fun x _ y _ => h2 x y, fun x _ y _ => h3 x y,
    fun x _ y _ => h4 x y, fun x _ y _ => h5 x y, fun x _ y _ => h6 x y, h9⟩, h7, h8⟩
theorem hasPointwiseStress_of_isStrictStress {A : Finset R2d} {ω μ : R2d → R2d → ℝ}
    (h : IsStrictStress A ω μ) : E99.Skeleton.HasPointwiseStress A := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h9⟩, h7, h8⟩ := h
  refine ⟨onPairs A ω, onPairs A μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h1 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy]
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h2 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy]
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2, onPairs_of_mem hxy.2 hxy.1]
      exact h3 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy, onPairs_of_not (x := y) (y := x) (fun hyx => hxy ⟨hyx.2, hyx.1⟩)]
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2, onPairs_of_mem hxy.2 hxy.1]
      exact h4 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy, onPairs_of_not (x := y) (y := x) (fun hyx => hxy ⟨hyx.2, hyx.1⟩)]
  · intro x y hd
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h5 x hxy.1 y hxy.2 hd
    · exact onPairs_of_not hxy
  · intro x y hd
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h6 x hxy.1 y hxy.2 hd
    · exact onPairs_of_not hxy
  · intro x hx y hy hd
    rw [onPairs_of_mem hx hy]
    exact h7 x hx y hy hd
  · intro x hx y hy hd
    rw [onPairs_of_mem hx hy]
    exact h8 x hx y hy hd
  · intro x hx
    have e1 : ∑ y ∈ A, onPairs A ω x y • (x - y) = ∑ y ∈ A, ω x y • (x - y) :=
      Finset.sum_congr rfl (fun y hy => by rw [onPairs_of_mem hx hy])
    have e2 : ∑ y ∈ A, onPairs A μ x y • (x - y) = ∑ y ∈ A, μ x y • (x - y) :=
      Finset.sum_congr rfl (fun y hy => by rw [onPairs_of_mem hx hy])
    rw [e1, e2]
    exact h9 x hx
theorem hasPointwiseStress_iff (A : Finset R2d) :
    E99.Skeleton.HasPointwiseStress A ↔ ∃ ω μ : R2d → R2d → ℝ, IsStrictStress A ω μ :=
  ⟨exists_isStrictStress_of_hasPointwiseStress,
    fun ⟨_, _, h⟩ => hasPointwiseStress_of_isStrictStress h⟩
theorem IsLexMinimalOptimum.exists_isStrictStress {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) : ∃ ω μ : R2d → R2d → ℝ, IsStrictStress A ω μ :=
  exists_isStrictStress_of_hasPointwiseStress (hA.hasPointwiseStress hn)
theorem IsStrictStress.loads {A : Finset R2d} {ω μ : R2d → R2d → ℝ} (h : IsStrictStress A ω μ)
    {x y : R2d} (hx : x ∈ A) (hy : y ∈ A) (hd : dist x y = Metric.diam (A : Set R2d)) :
    IsProperStress A ω μ ∧ 0 < μ x y :=
  ⟨⟨h.1, x, hx, y, hy, (h.2.2 x hx y hy hd).ne'⟩, h.2.2 x hx y hy hd⟩
theorem IsLexMinimalOptimum.diam_pair_loaded {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
      ∃ ω μ : R2d → R2d → ℝ, IsProperStress A ω μ ∧ 0 < μ x y := by
  obtain ⟨ω, μ, h⟩ := hA.exists_isStrictStress hn
  intro x hx y hy hd
  exact ⟨ω, μ, h.loads hx hy hd⟩
theorem IsLexMinimalOptimum.firstOrder_locking {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (v : R2d → R2d)
    (hU : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q))
    (hT : ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set R2d) →
      inner ℝ (p - q) (v p - v q) ≤ 0) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (v p - v q) = 0) ∧
    ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set R2d) →
      inner ℝ (p - q) (v p - v q) = 0 :=
  E99.SkeletonMain.firstOrder_locking
    ((isLexMinimalOptimum_iff_isContactMinimal n A).1 hA) hn hU hT
theorem pieceVel_inner_mem_mem {S : Finset R2d} {β : R2d} {ω : ℝ} {c x y : R2d} (hx : x ∈ S)
    (hy : y ∈ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) = 0 := by
  rw [pieceVel_sub_of_mem hx hy, inner_smul_right, inner_rot90_self, mul_zero]
theorem pieceVel_inner_mem_not {S : Finset R2d} {β : R2d} {ω : ℝ} {c x y : R2d} (hx : x ∈ S)
    (hy : y ∉ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) =
      inner ℝ (x - y) (β + ω • rot90 (x - c)) := by
  rw [pieceVel_of_mem hx, pieceVel_of_not_mem hy, sub_zero]
theorem pieceVel_inner_not_mem {S : Finset R2d} {β : R2d} {ω : ℝ} {c x y : R2d} (hx : x ∉ S)
    (hy : y ∈ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) =
      inner ℝ (y - x) (β + ω • rot90 (y - c)) := by
  rw [pieceVel_of_not_mem hx, pieceVel_of_mem hy, zero_sub, inner_neg_right, ← neg_sub y x,
    inner_neg_left, neg_neg]
theorem pieceVel_inner_not_not {S : Finset R2d} {β : R2d} {ω : ℝ} {c x y : R2d} (hx : x ∉ S)
    (hy : y ∉ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) = 0 := by
  rw [pieceVel_of_not_mem hx, pieceVel_of_not_mem hy, sub_self, inner_zero_right]
theorem IsLexMinimalOptimum.rigidPiece_strict {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {S : Finset R2d} (hSA : S ⊆ A) (β : R2d) (ω : ℝ)
    (c : R2d)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c))) :
    (∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 < inner ℝ (t - t') (β + ω • rot90 (t - c))) ∨
    ((∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) = 0) ∧
      ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
        inner ℝ (p - q) (β + ω • rot90 (p - c)) = 0) := by
  by_cases hex : ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      0 < inner ℝ (t - t') (β + ω • rot90 (t - c))
  · exact Or.inl hex
  · right
    have hle : ∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) ≤ 0 := by
      intro t ht t' ht' ht'S hd
      by_contra hpos
      exact hex ⟨t, ht, t', ht', ht'S, hd, not_le.1 hpos⟩
    have hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
        0 ≤ inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) := by
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact le_of_eq (pieceVel_inner_mem_mem hxS hyS).symm
      · rw [pieceVel_inner_mem_not hxS hyS]
        exact hb x hxS y hy hyS hxy
      · rw [pieceVel_inner_not_mem hxS hyS]
        exact hb y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      · exact le_of_eq (pieceVel_inner_not_not hxS hyS).symm
    have hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
        inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) ≤ 0 := by
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact le_of_eq (pieceVel_inner_mem_mem hxS hyS)
      · rw [pieceVel_inner_mem_not hxS hyS]
        exact hle x hxS y hy hyS hxy
      · rw [pieceVel_inner_not_mem hxS hyS]
        exact hle y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      · exact le_of_eq (pieceVel_inner_not_not hxS hyS)
    obtain ⟨hU0, hT0⟩ := hA.firstOrder_locking hn (pieceVel S β ω c) hU hT
    constructor
    · intro t ht t' ht' ht'S hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) ht ht'S]
      exact hT0 t (hSA ht) t' ht' hd
    · intro p hp q hq hqS hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) hp hqS]
      exact hU0 p (hSA hp) q hq hd
theorem IsLexMinimalOptimum.hinge_pm_strict {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u) :
    (∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (rot90 u) = 0) ∨
    ((∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 < inner ℝ (t - t') (rot90 u)) ∧
      ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) < 0) := by
  have hperp : ∀ σ : ℝ, ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 →
      0 ≤ inner ℝ (p - q) (σ • rot90 u + (0 : ℝ) • rot90 (p - 0)) := by
    intro σ p hp q hq hqH hpq
    rw [zero_smul, add_zero]
    rcases hpm p hp q hq hqH hpq with h | h
    · rw [h, inner_smul_right, inner_rot90_self, mul_zero]
    · rw [h, inner_neg_left, inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
  rcases hA.rigidPiece_strict hn hHA ((1 : ℝ) • rot90 u) 0 0 (hperp 1) with h1 | h1
  · rcases hA.rigidPiece_strict hn hHA ((-1 : ℝ) • rot90 u) 0 0 (hperp (-1)) with h2 | h2
    · right
      obtain ⟨t, ht, t', ht', ht'H, hd, hin⟩ := h1
      obtain ⟨s, hs, s', hs', hs'H, hd', hin'⟩ := h2
      rw [zero_smul, add_zero, one_smul] at hin
      rw [zero_smul, add_zero, neg_one_smul, inner_neg_right] at hin'
      exact ⟨⟨t, ht, t', ht', ht'H, hd, hin⟩, s, hs, s', hs', hs'H, hd', by linarith⟩
    · left
      intro t ht t' ht' ht'H hd
      have h := h2.1 t ht t' ht' ht'H hd
      rw [zero_smul, add_zero, neg_one_smul, inner_neg_right] at h
      linarith
  · left
    intro t ht t' ht' ht'H hd
    have h := h1.1 t ht t' ht' ht'H hd
    rw [zero_smul, add_zero, one_smul] at h
    exact h
theorem exists_isLexMinimalOptimum_iff (n : ℕ) :
    (∃ A : Finset R2d, IsLexMinimalOptimum n A) ↔
      ∃ A : Finset R2d, IsOptimal n A ∧ TriangleFree A :=
  ⟨fun ⟨A, h⟩ => ⟨A, h.1.1, h.1.2.1⟩, exists_isLexMinimalOptimum n⟩
end Erdos99Lean
end

section -- E99Hoop.Dens.DiskTrace
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
universe u
def DiskTrace (A : Set Pl) (α : ℝ) : Prop :=
  Tendsto (fun r : ℝ => volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) / r ^ 2) (𝓝[>] 0) (𝓝 0)
noncomputable def arc : Measure Pl := arcMeasure 0 1 (ball 0 2)
instance : IsFiniteMeasure arc := arcMeasure_finite _ _ _
lemma circ_unit : circ 0 1 = e := by
  funext α
  rw [circ, zero_add, one_smul]
lemma arc_eq : arc = Measure.map e (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  rw [arc, arcMeasure, circ_unit, ENNReal.ofReal_one, one_smul]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  refine (ae_map_iff (p := fun x => x ∈ ball (0 : Pl) 2) continuous_e.measurable.aemeasurable isOpen_ball.measurableSet).2 ?_
  refine ae_of_all _ fun α => ?_
  rw [mem_ball, dist_zero_right, norm_e]
  norm_num
lemma isRim_unit : IsRim (ball (0 : Pl) 1) (ball 0 2) arc (fun z => z) 1 := by
  have h := isRim_disk (0 : Pl) one_pos (isOpen_ball (x := (0 : Pl)) (ε := 2)) (by rw [mul_one])
  have h1 : (fun z : Pl => (1 : ℝ)⁻¹ • (z - 0)) = fun z => z := by
    funext z
    simp
  rw [h1, inter_eq_self_of_subset_left (ball_subset_ball (by norm_num))] at h
  exact h
lemma ae_of_periodic {q : ℝ → Prop} (hq : Function.Periodic q (2 * Real.pi))
    (h : ∀ᵐ α ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), q α) : ∀ᵐ α, q α := by
  have h1 : ∀ᵐ α, α ∈ Ioc (-Real.pi) Real.pi → q α := (ae_restrict_iff' measurableSet_Ioc).1 h
  have h2 : ∀ᵐ α : ℝ, ∀ k : ℤ, α + k • (2 * Real.pi) ∈ Ioc (-Real.pi) Real.pi → q (α + k • (2 * Real.pi)) :=
    ae_all_iff.2 fun k => (measurePreserving_add_right (volume : Measure ℝ) (k • (2 * Real.pi))).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with α hα
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos α (-Real.pi)
  have h3 := hα k (by rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hk)
  rwa [hq.zsmul k α] at h3
lemma ae_angle {p : Pl → Prop} (h : ∀ᵐ x ∂arc, p x) : ∀ᵐ α, p (e α) := by
  refine ae_of_periodic (q := fun α => p (e α)) (fun α => by simp only [e_add_two_pi]) ?_
  rw [arc_eq] at h
  exact ae_of_ae_map continuous_e.measurable.aemeasurable h
variable {ι : Type u} {m : Measure Pl} {E : ι → Set Pl} {C : ℝ}
lemma tendsto_sq_iff {V : ℝ → ℝ} (h0 : ∀ r, 0 ≤ V r) (hV : Monotone V) : Tendsto (fun r => V r / r ^ 2) (𝓝[>] 0) (𝓝 0) ↔
    ∀ k : ℕ, ∃ n : ℕ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / ((n : ℝ) + 1) → V q ≤ 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2 := by
  constructor
  · intro h k
    obtain ⟨r₀, hr₀, h1⟩ := ev_iff.1 (h.eventually_lt_const (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr₀
    refine ⟨n, fun q hq hqn => ?_⟩
    exact ((div_lt_iff₀ (by positivity)).1 (h1 q hq (hqn.trans hn).le)).le
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    obtain ⟨n, hn⟩ := h k
    refine ev_iff.2 ⟨1 / ((n : ℝ) + 1) / 2, by positivity, fun r hr hrn => ?_⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < 2 * r by linarith)
    have h1 := (hV hq1.le).trans (hn q (hr.trans hq1) (by linarith))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h0 r) (sq_nonneg r)), div_lt_iff₀ (by positivity)]
    have h2 : (q : ℝ) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (hr.trans hq1).le hq2.le 2
    have h3 : 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2 ≤ 1 / ((k : ℝ) + 1) * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 1 / ((k : ℝ) + 1) * (2 * r) ^ 2 < ε / 4 * (2 * r) ^ 2 := mul_lt_mul_of_pos_right hk (by positivity)
    calc V r ≤ _ := h1
      _ ≤ _ := h3
      _ < _ := h4
      _ = _ := by ring
theorem measurableSet_diskTrace {A : Set Pl} (hA : MeasurableSet A) : MeasurableSet {α | DiskTrace A α} := by
  have hfin : ∀ α r, volume ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) ≠ ⊤ := fun α r =>
    ((measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt measure_ball_lt_top).ne
  have h1 : ∀ α, DiskTrace A α ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / ((n : ℝ) + 1) →
      volume.real ((ball (0 : Pl) 1 ∩ ball (e α) q) \ A) ≤ 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2 := fun α =>
    tendsto_sq_iff (V := fun r => volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A)) (fun _ => measureReal_nonneg) fun r s hrs =>
      measureReal_mono (sdiff_subset_sdiff_left (inter_subset_inter_right _ (ball_subset_ball hrs))) (hfin α s)
  have h2 : ∀ r : ℝ, Measurable fun α : ℝ => volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) := by
    intro r
    have hS : MeasurableSet {p : ℝ × Pl | p.2 ∈ ball (0 : Pl) 1 \ A ∧ dist p.2 (e p.1) < r} :=
      (measurable_snd (isOpen_ball.measurableSet.diff hA)).inter
        (isOpen_lt (continuous_snd.dist (continuous_e.comp continuous_fst)) continuous_const).measurableSet
    have h3 := (measurable_measure_prodMk_left (ν := (volume : Measure Pl)) hS).ennreal_toReal
    convert h3 using 2 with α
    rw [measureReal_def]
    congr 2
    ext z
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have h4 : {α | DiskTrace A α} = ⋂ k : ℕ, ⋃ n : ℕ, ⋂ q : ℚ, {α | 0 < (q : ℝ) → (q : ℝ) < 1 / ((n : ℝ) + 1) →
      volume.real ((ball (0 : Pl) 1 ∩ ball (e α) q) \ A) ≤ 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2} := by
    ext α
    simp only [mem_ofPred_eq, h1, mem_iInter, mem_iUnion]
  rw [h4]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1 / ((n : ℝ) + 1)
  · simp only [hq.1, hq.2, forall_const]
    exact measurableSet_le (h2 q) measurable_const
  · have huniv : {α | 0 < (q : ℝ) → (q : ℝ) < 1 / ((n : ℝ) + 1) →
        volume.real ((ball (0 : Pl) 1 ∩ ball (e α) q) \ A) ≤ 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun x h2 h3 => absurd ⟨h2, h3⟩ hq
    rw [huniv]
    exact MeasurableSet.univ
lemma not_both_trace {A B : Set Pl} (hAB : Disjoint A B) {α : ℝ} (hA : DiskTrace A α) (hB : DiskTrace B α) : False := by
  have h1 := hA.add hB
  rw [add_zero] at h1
  have hpi := Real.pi_pos
  obtain ⟨r, hr1, hr0, hr2⟩ := ((h1.eventually_lt_const (show (0 : ℝ) < Real.pi / 4 by positivity)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hsub : ball ((1 - r / 2) • e α) (r / 2) ⊆ ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) ∪ ((ball (0 : Pl) 1 ∩ ball (e α) r) \ B) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h2 : z ∈ ball (0 : Pl) 1 := by
      rw [mem_ball, dist_zero_right]
      have h3 : ‖(1 - r / 2) • e α‖ = 1 - r / 2 := by rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg (by linarith)]
      have h4 := norm_le_norm_sub_add z ((1 - r / 2) • e α)
      linarith
    have h5 : z ∈ ball (e α) r := by
      rw [mem_ball, dist_eq_norm]
      have h3 : ‖(1 - r / 2) • e α - e α‖ = r / 2 := by
        rw [show (1 - r / 2) • e α - e α = (-(r / 2)) • e α by rw [sub_smul, one_smul, neg_smul]; abel, norm_smul, norm_e, mul_one,
          norm_neg, Real.norm_of_nonneg (by linarith)]
      have h4 := norm_sub_le_norm_sub_add_norm_sub z ((1 - r / 2) • e α) (e α)
      linarith
    by_cases hzA : z ∈ A
    · exact Or.inr ⟨⟨h2, h5⟩, fun hzB => Set.disjoint_left.1 hAB hzA hzB⟩
    · exact Or.inl ⟨⟨h2, h5⟩, hzA⟩
  have hfin : volume (((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) ∪ ((ball (0 : Pl) 1 ∩ ball (e α) r) \ B)) ≠ ⊤ :=
    ((measure_mono (union_subset (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_left))).trans_lt
      (measure_ball_lt_top (μ := (volume : Measure Pl)))).ne
  have h6 := (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)
  rw [volume_real_ball _ (by linarith)] at h6
  rw [← add_div, div_lt_iff₀ (by positivity)] at hr1
  nlinarith
theorem ae_exists_trace [Countable ι] [IsFiniteMeasure m] (hE : IsPartition (ball (0 : Pl) 1) E) (hC : 0 ≤ C)
    (hiso : Iso (ball (0 : Pl) 1) m E C) : ∀ᵐ α, ∃ i, DiskTrace (E i) α := by
  obtain ⟨C₁, -, h⟩ := rim_structure.{u} C hC one_pos
  obtain ⟨g, hg⟩ := h (m := m) isRim_unit hE hiso
  filter_upwards [ae_angle hg.trace] with α hα
  obtain ⟨i, hi⟩ := hα
  exact ⟨i, hi.fills⟩
theorem one_class (hE : IsPartition (ball (0 : Pl) 1) E) (hiso : Iso (ball (0 : Pl) 1) m E C) (h0 : m (ball (0 : Pl) 1) = 0) :
    ∃ i, volume (ball (0 : Pl) 1 \ E i) = 0 := by
  let U : ι → Set Pl := fun i => {x | ∃ r > 0, volume (ball x r \ E i) = 0}
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, h⟩
    refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, measure_mono_null (sdiff_subset_sdiff_left ?_) h⟩⟩
    exact ball_subset_ball' (by have := mem_ball.1 hy; linarith)
  have hcov : ∀ x ∈ ball (0 : Pl) 1, ∃ i, x ∈ U i := by
    intro x hx
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    have h2 : closedBall x (2 * (ε / 4)) ⊆ ball (0 : Pl) 1 := (closedBall_subset_ball (by linarith)).trans h1
    obtain ⟨i, hi⟩ := hiso x (ε / 4) (by positivity) h2
    refine ⟨i, ε / 4, by positivity, ?_⟩
    have h3 : m.real (closedBall x (2 * (ε / 4))) = 0 := by
      rw [measureReal_def, measure_mono_null h2 h0, ENNReal.toReal_zero]
    rw [h3, zero_pow two_ne_zero, mul_zero] at hi
    exact (measureReal_eq_zero_iff ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne).1 (le_antisymm hi measureReal_nonneg)
  have hdisj : ∀ i j x, x ∈ U i → x ∈ U j → i = j := by
    rintro i j x ⟨r, hr, h1⟩ ⟨s, hs, h2⟩
    by_contra hij
    have h3 : ball x (min r s) ⊆ (ball x r \ E i) ∪ (ball x s \ E j) := by
      intro z hz
      by_cases hzi : z ∈ E i
      · exact Or.inr ⟨ball_subset_ball (min_le_right _ _) hz, fun h => Set.disjoint_left.1 (hE.disj hij) hzi h⟩
      · exact Or.inl ⟨ball_subset_ball (min_le_left _ _) hz, hzi⟩
    have h4 := measure_mono_null h3 (measure_union_null h1 h2)
    exact (measure_ball_pos volume x (lt_min hr hs)).ne' h4
  obtain ⟨i, hi⟩ := hcov 0 (mem_ball_self one_pos)
  refine ⟨i, ?_⟩
  have hall : ball (0 : Pl) 1 ⊆ U i := by
    intro x hx
    by_contra hxi
    have hconn : IsPreconnected (ball (0 : Pl) 1) := (convex_ball _ _).isPreconnected
    obtain ⟨j, hj⟩ := hcov x hx
    have hji : j ≠ i := fun h => hxi (h ▸ hj)
    let V : Set Pl := {y | ∃ k, k ≠ i ∧ y ∈ U k}
    have hV : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨k, hk, hyk⟩
      exact mem_of_superset ((hU k).mem_nhds hyk) fun w hw => ⟨k, hk, hw⟩
    have hsub : ball (0 : Pl) 1 ⊆ U i ∪ V := by
      intro y hy
      obtain ⟨k, hk⟩ := hcov y hy
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr ⟨k, hki, hk⟩
    have hne1 : (ball (0 : Pl) 1 ∩ U i).Nonempty := ⟨0, mem_ball_self one_pos, hi⟩
    have hne2 : (ball (0 : Pl) 1 ∩ V).Nonempty := ⟨x, hx, j, hji, hj⟩
    obtain ⟨y, -, hy1, k, hk, hyk⟩ := hconn (U i) V (hU i) hV hsub hne1 hne2
    exact hk (hdisj k i y hyk hy1)
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨r, hr, h1⟩ := hall hx.1
  refine ⟨ball x r ∩ (ball (0 : Pl) 1 \ E i), ?_, measure_mono_null (t := ball x r \ E i) (fun z hz => ⟨hz.1, hz.2.2⟩) h1⟩
  rw [inter_comm]
  exact inter_mem_nhdsWithin _ (ball_mem_nhds x hr)
theorem one_class_trace (hE : IsPartition (ball (0 : Pl) 1) E) (hiso : Iso (ball (0 : Pl) 1) m E C) (h0 : m (ball (0 : Pl) 1) = 0) :
    ∃ i, ∀ α, DiskTrace (E i) α := by
  obtain ⟨i, hi⟩ := one_class hE hiso h0
  refine ⟨i, fun α => ?_⟩
  have h1 : ∀ r, volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ E i) = 0 := fun r => by
    rw [measureReal_def, measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hi, ENNReal.toReal_zero]
  simp only [DiskTrace, h1, zero_div]
  exact tendsto_const_nhds
end E99Hoop.Dens
end

section -- E99Hoop.Cert.Pack
namespace E99Hoop.PairCert
theorem mapL_eq {α β : Type} (f : α → β) (l : List α) : mapL f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a :: mapL f l = _; rw [ih]; rfl
theorem zipL_eq {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) : zipL f l m = List.zipWith f l m := by
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons a l ih =>
    cases m with
    | nil => rfl
    | cons b m => show f a b :: zipL f l m = _; rw [ih]; rfl
theorem sumL_eq (l : List ℕ) : sumL l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => show a + sumL l = _; rw [ih, List.sum_cons]
theorem allL_eq {α : Type} (f : α → Bool) (l : List α) : allL f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => Bool) false (allL f l) (f a) = _
    rw [ih, List.all_cons]
    cases f a <;> rfl
theorem nthL_eq {α : Type} (d : α) (l : List α) (i : ℕ) : nthL d l i = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => show nthL d l i = _; rw [ih]; rfl
theorem dropL_eq {α : Type} (l : List α) (i : ℕ) : dropL l i = l.drop i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => show dropL [] i = _; rw [ih]; simp
    | cons a l => show dropL l i = _; rw [ih]; rfl
theorem takeL_eq {α : Type} (l : List α) (i : ℕ) : takeL l i = l.take i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons a l => show a :: takeL l i = _; rw [ih]; rfl
theorem appL_eq {α : Type} (l m : List α) : appL l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => show a :: appL l m = _; rw [ih]; rfl
theorem rotL_eq {α : Type} (l : List α) (i : ℕ) : rotL l i = l.drop i ++ l.take i := by
  show appL (dropL l i) (takeL l i) = _
  rw [appL_eq, dropL_eq, takeL_eq]
theorem iota_eq (k n : ℕ) : iota k n = List.range' k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => show k :: iota (k + 1) n = _; rw [ih]; rfl
theorem copies_eq {α : Type} (a : α) (n : ℕ) : copies a n = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => show a :: copies a n = _; rw [ih]; rfl
theorem catL_nil (w : ℕ) : catL w [] = 0 := rfl
theorem catL_cons (w a : ℕ) (l : List ℕ) : catL w (a :: l) = a + catL w l * 2 ^ w := by
  show a + (catL w l) <<< w = _
  rw [Nat.shiftLeft_eq]
theorem catL_append (w : ℕ) (l m : List ℕ) : catL w (l ++ m) = catL w l + catL w m * 2 ^ (w * l.length) := by
  induction l with
  | nil => simp [catL_nil]
  | cons a l ih =>
    rw [List.cons_append, catL_cons, ih, catL_cons, List.length_cons, mul_add, pow_add]
    ring
theorem getD_rotL {α : Type} (d : α) (l : List α) (q i : ℕ) (hq : q ≤ l.length) (hi : i < l.length) :
    (rotL l q).getD i d = l.getD ((i + q) % l.length) d := by
  rw [rotL_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop]
  by_cases h : i < l.length - q
  · rw [if_pos h, List.getElem?_drop, Nat.mod_eq_of_lt (by omega), Nat.add_comm q i]
  · have h2 : (i + q) % l.length = i - (l.length - q) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_neg h, List.getElem?_take, if_pos (by omega), h2]
theorem natsum_lt {w : ℕ} (d : ℕ → ℕ) (n : ℕ) (hd : ∀ i < n, d i < 2 ^ w) : ∑ i ∈ Finset.range n, d i * 2 ^ (w * i) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => hd i (by omega)
    have h2 : (d n + 1) * 2 ^ (w * n) ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ (hd n (by omega))
    rw [Finset.sum_range_succ, mul_add, mul_one, pow_add, mul_comm (2 ^ (w * n)) (2 ^ w)]
    rw [add_mul] at h2
    omega
theorem natsum_bit {w : ℕ} (hw : 0 < w) (d : ℕ → ℕ) (n : ℕ) (hd : ∀ i < n, d i < 2 ^ w) (b : ℕ) :
    (∑ i ∈ Finset.range n, d i * 2 ^ (w * i)).testBit b = (decide (b / w < n) && (d (b / w)).testBit (b % w)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => hd i (by omega)
    have h2 := natsum_lt d n fun i hi => hd i (by omega)
    rw [Finset.sum_range_succ, add_comm, mul_comm (d n), Nat.testBit_two_pow_mul_add _ h2, h1]
    have h3 : b < w * n ↔ b / w < n := by rw [Nat.div_lt_iff_lt_mul hw, mul_comm]
    have h4 := Nat.div_add_mod b w
    by_cases h : b < w * n
    · rw [if_pos h]
      have h5 := h3.1 h
      simp [h5, Nat.lt_succ_of_lt h5]
    · rw [if_neg h]
      have h5 : ¬ b / w < n := fun h' => h (h3.2 h')
      by_cases h6 : b / w = n
      · rw [h6] at h4 ⊢
        have h7 : b - w * n = b % w := by omega
        simp [h7]
      · have h8 : ¬ b / w < n + 1 := by omega
        have h9 : w * (n + 1) ≤ w * (b / w) := Nat.mul_le_mul_left _ (by omega)
        have h10 : w ≤ b - w * n := by rw [mul_add] at h9; omega
        have h11 : (d n).testBit (b - w * n) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hd n (by omega)) (Nat.pow_le_pow_right (by norm_num) h10))
        simp [h8, h11]
theorem natsum_pack (w n : ℕ) (d : ℕ → ℕ) : IsPack w n (∑ i ∈ Finset.range n, d i * 2 ^ (w * i)) (fun i => (d i : ℤ)) := by
  unfold IsPack; push_cast; rfl
theorem sum_range_split (n m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (n + m), f i = ∑ i ∈ Finset.range n, f i + ∑ i ∈ Finset.range m, f (n + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
theorem sum_range_mul (s b : ℕ) (f : ℕ → ℤ) :
    ∑ t ∈ Finset.range (s * b), f t = ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range s, f (s * j + i) := by
  induction b with
  | zero => simp
  | succ b ih => rw [mul_add, mul_one, sum_range_split, ih, Finset.sum_range_succ]
theorem rep_eq (w k : ℕ) : rep w k = (2 ^ (w * k) - 1) / (2 ^ w - 1) := rfl
theorem rep_pack {w : ℕ} (hw : 0 < w) (k : ℕ) : IsPack w k (rep w k) (fun _ => 1) := by
  have h1 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h : rep w k = ∑ i ∈ Finset.range k, 1 * 2 ^ (w * i) := by
    rw [rep_eq, pow_mul, ← Nat.geomSum_eq h1]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_mul, one_mul]
  rw [h]
  exact natsum_pack w k fun _ => 1
theorem const_pack {w : ℕ} (hw : 0 < w) (k a : ℕ) : IsPack w k (a * rep w k) (fun _ => (a : ℤ)) := by
  have h := rep_pack hw k
  unfold IsPack at h ⊢
  push_cast
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem zero_pack (w n : ℕ) : IsPack w n 0 (fun _ => 0) := by
  simp [IsPack]
namespace IsPack
variable {w n x y : ℕ} {f g : ℕ → ℤ}
theorem congr (h : IsPack w n x f) (hfg : ∀ i < n, f i = g i) : IsPack w n x g := by
  unfold IsPack at h ⊢
  rw [h]
  exact Finset.sum_congr rfl fun i hi => by rw [hfg i (Finset.mem_range.1 hi)]
theorem add (h : IsPack w n x f) (h' : IsPack w n y g) : IsPack w n (x + y) (fun i => f i + g i) := by
  unfold IsPack at h h' ⊢
  push_cast
  rw [h, h', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem smul (a : ℕ) (h : IsPack w n x f) : IsPack w n (a * x) (fun i => (a : ℤ) * f i) := by
  unfold IsPack at h ⊢
  push_cast
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem sub_of_le (h : IsPack w n x f) (h' : IsPack w n y g) (hd : y ≤ x) : IsPack w n (x - y) (fun i => f i - g i) := by
  unfold IsPack at h h' ⊢
  rw [Nat.cast_sub hd, h, h', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem sub (h : IsPack w n x f) (h' : IsPack w n y g) (hd : ∀ i < n, g i ≤ f i) : IsPack w n (x - y) (fun i => f i - g i) := by
  refine h.sub_of_le h' ?_
  unfold IsPack at h h'
  have : (y : ℤ) ≤ x := by
    rw [h, h']
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i (Finset.mem_range.1 hi)) (by positivity)
  exact_mod_cast this
theorem unique (h : IsPack w n x f) (h' : IsPack w n y f) : x = y := by
  unfold IsPack at h h'
  exact_mod_cast h.trans h'.symm
theorem nat_form (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) : x = ∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (w * i) :=
  h.unique ((natsum_pack w n fun i => (f i).toNat).congr fun i hi => Int.toNat_of_nonneg (h0 i hi))
theorem toNat_lt {k : ℕ} {z : ℤ} (h1 : z < 2 ^ k) : z.toNat < 2 ^ k := by
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  have h3 : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  omega
theorem testBit (hw : 0 < w) (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (b : ℕ) :
    x.testBit b = (decide (b / w < n) && (f (b / w)).toNat.testBit (b % w)) := by
  rw [h.nat_form h0]
  exact natsum_bit hw _ n (fun i hi => toNat_lt (h1 i hi)) b
theorem trunc {m : ℕ} (h : IsPack w m x f) (hn : n ≤ m) (hz : ∀ i, n ≤ i → i < m → f i = 0) : IsPack w n x f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold IsPack at h ⊢
  rw [h, sum_range_split, Finset.sum_eq_zero (s := Finset.range k), add_zero]
  intro i hi
  rw [hz (n + i) (by omega) (by have := Finset.mem_range.1 hi; omega), zero_mul]
theorem lt (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) : x < 2 ^ (w * n) := by
  rw [h.nat_form h0]
  exact natsum_lt _ n fun i hi => toNat_lt (h1 i hi)
theorem digit (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    ((x / 2 ^ (w * i) % 2 ^ w : ℕ) : ℤ) = f i := by
  have hx := h.nat_form h0
  have hd : ∀ i < n, (f i).toNat < 2 ^ w := fun i hi => toNat_lt (h1 i hi)
  have key : x / 2 ^ (w * i) % 2 ^ w = (f i).toNat := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hi
    have hs : x = ∑ j ∈ Finset.range i, (f j).toNat * 2 ^ (w * j) +
        2 ^ (w * i) * ((f i).toNat + 2 ^ w * ∑ j ∈ Finset.range m, (f (i + 1 + j)).toNat * 2 ^ (w * j)) := by
      rw [hx, hm, show i + m + 1 = (i + 1) + m by ring]
      have h3 := sum_range_split (i + 1) m fun j => (((f j).toNat * 2 ^ (w * j) : ℕ) : ℤ)
      have h4 : ∑ j ∈ Finset.range (i + 1 + m), (f j).toNat * 2 ^ (w * j) =
          ∑ j ∈ Finset.range (i + 1), (f j).toNat * 2 ^ (w * j) + ∑ j ∈ Finset.range m, (f (i + 1 + j)).toNat * 2 ^ (w * (i + 1 + j)) := by
        exact_mod_cast h3
      rw [h4, Finset.sum_range_succ, add_assoc, mul_add, Finset.mul_sum, Finset.mul_sum, mul_comm ((f i).toNat)]
      congr 2
      exact Finset.sum_congr rfl fun j _ => by rw [mul_add, mul_add, pow_add, pow_add, mul_one]; ring
    rw [hs, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (natsum_lt _ i fun j hj => hd j (by omega)), zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd i hi)]
  rw [key, Int.toNat_of_nonneg (h0 i hi)]
theorem pad (h : IsPack w n x f) {m : ℕ} (hm : n ≤ m) : IsPack w m x (fun i => if i < n then f i else 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold IsPack at h ⊢
  rw [h, sum_range_split, Finset.sum_eq_zero (s := Finset.range k), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by beta_reduce; rw [if_pos (Finset.mem_range.1 hi)]
  · intro i _
    beta_reduce
    rw [if_neg (by omega), zero_mul]
theorem append (h : IsPack w n x f) {m : ℕ} (h' : IsPack w m y g) : IsPack w (n + m) (x + y * 2 ^ (w * n)) (fun i => if i < n then f i else g (i - n)) := by
  unfold IsPack at h h' ⊢
  push_cast
  rw [h, h', sum_range_split, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
  · exact Finset.sum_congr rfl fun i _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left, mul_add, pow_add]; ring
end IsPack
end E99Hoop.PairCert
section
variable {w n x y : ℕ} {f g : ℕ → ℤ}
theorem E99Hoop.PairCert.top_pack' {w b : ℕ} (hw : 0 < w) (hb : b < 2 ^ w) (c : ℕ) :
    IsPack w (c + 1) (2 ^ (w * c) - b * rep w c) (fun t => if t < c then -(b : ℤ) else 1) := by
  have h1 := const_pack hw c b
  have h2 : b * rep w c < 2 ^ (w * c) := h1.lt (fun _ _ => by positivity) fun _ _ => by exact_mod_cast hb
  unfold IsPack at h1 ⊢
  rw [Nat.cast_sub h2.le, h1, Finset.sum_range_succ]
  beta_reduce
  rw [if_neg (lt_irrefl c)]
  have h3 : ∑ i ∈ Finset.range c, (if i < c then -(b : ℤ) else 1) * 2 ^ (w * i) = -∑ i ∈ Finset.range c, (b : ℤ) * 2 ^ (w * i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]; ring
  rw [h3]
  push_cast
  ring
end
namespace E99Hoop.PairCert
namespace IsPack
variable {w n x y : ℕ} {f g : ℕ → ℤ}
theorem signed {c b : ℕ} (hw : 0 < w) (hb : b < 2 ^ w) (h : IsPack w c x f) :
    IsPack w (c + 1) (x + (2 ^ (w * c) - b * rep w c)) (fun t => if t < c then f t - b else 1) := by
  refine ((h.pad (Nat.le_succ c)).add (top_pack' hw hb c)).congr fun i hi => ?_
  by_cases hi' : i < c
  · simp only [if_pos hi']; ring
  · simp only [if_neg hi']; ring
theorem pick {F N k c s m : ℕ} (hF : 0 < F) (hk : 0 < k) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F) (hc : k * (c - 1) < N)
    (hs : s + m ≤ F) (hd : ∀ i < c, f (k * i) < 2 ^ (s + m)) :
    IsPack (k * F) c ((x >>> s) &&& ((2 ^ m - 1) * rep (k * F) c)) (fun i => f (k * i) / 2 ^ s) := by
  have hkF : 0 < k * F := Nat.mul_pos hk hF
  have hki : ∀ i < c, k * i < N := fun i hi => lt_of_le_of_lt (Nat.mul_le_mul_left k (by omega)) hc
  have hmF : m ≤ k * F := le_trans (by omega) (Nat.le_mul_of_pos_left F hk)
  have hsm : ∀ i < c, f (k * i) / 2 ^ s < 2 ^ m := fun i hi => by
    apply Int.ediv_lt_of_lt_mul (by positivity)
    rw [← pow_add, add_comm m s]
    exact hd i hi
  have hs0 : ∀ i < c, 0 ≤ f (k * i) / 2 ^ s := fun i hi => Int.ediv_nonneg (h0 _ (hki i hi)) (by positivity)
  have hP := natsum_pack (k * F) c fun i => (f (k * i) / 2 ^ s).toNat
  have hE : (x >>> s) &&& ((2 ^ m - 1) * rep (k * F) c) = ∑ i ∈ Finset.range c, (f (k * i) / 2 ^ s).toNat * 2 ^ (k * F * i) := by
    apply Nat.eq_of_testBit_eq
    intro b
    have hmm : (2 ^ m - 1 : ℕ) < 2 ^ (k * F) := lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) (Nat.pow_le_pow_right (by norm_num) hmF)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h.testBit hF h0 h1,
      (const_pack hkF c (2 ^ m - 1)).testBit hkF (fun _ _ => by positivity) (fun _ _ => by exact_mod_cast hmm),
      natsum_bit hkF _ c fun i hi => toNat_lt (lt_of_lt_of_le (hsm i hi) (pow_le_pow_right₀ (by norm_num) hmF))]
    by_cases hb : b / (k * F) < c
    · have h4 := Nat.div_add_mod b (k * F)
      set i := b / (k * F)
      set r := b % (k * F)
      have h5 : (f (k * i) / 2 ^ s).toNat = (f (k * i)).toNat / 2 ^ s := by
        obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le (h0 _ (hki i hb))
        rw [hd']
        have : ((d : ℤ) / 2 ^ s) = ((d / 2 ^ s : ℕ) : ℤ) := by push_cast; rfl
        rw [this, Int.toNat_natCast, Int.toNat_natCast]
      rw [Int.toNat_natCast, Nat.testBit_two_pow_sub_one]
      by_cases hr : r < m
      · have h6 : s + b = F * (k * i) + (s + r) := by rw [← h4]; ring
        have h7 : (s + b) / F = k * i := by rw [h6, Nat.mul_add_div hF, Nat.div_eq_of_lt (by omega), add_zero]
        have h8 : (s + b) % F = s + r := by rw [h6, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h7, h8, h5, Nat.testBit_div_two_pow]
        simp [hb, hr, hki i hb, Nat.add_comm]
      · have h9 : (f (k * i) / 2 ^ s).toNat.testBit r = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (toNat_lt (hsm i hb)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [h9]
        simp [hr]
    · simp [hb]
  rw [hE]
  exact hP.congr fun i hi => Int.toNat_of_nonneg (hs0 i hi)
theorem mask {F c s m : ℕ} (hF : 0 < F) (h : IsPack F c x f) (h0 : ∀ i < c, 0 ≤ f i) (h1 : ∀ i < c, f i < 2 ^ F)
    (hs : s + m ≤ F) (hd : ∀ i < c, f i < 2 ^ (s + m)) :
    IsPack F c ((x >>> s) &&& ((2 ^ m - 1) * rep F c)) (fun i => f i / 2 ^ s) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have : rep F 0 = 0 := by simp [rep_eq]
    simp [this, IsPack]
  · have h2 := pick (k := 1) hF one_pos h h0 h1 (c := c) (by omega) hs fun i hi => by rw [one_mul]; exact hd i hi
    simpa only [one_mul] using h2
theorem mul {F a b s : ℕ} {u v : ℕ → ℤ} (h : IsPack F a x u) (h' : IsPack (s * F) b y v) (hs : a ≤ s) (hs0 : 0 < s) :
    IsPack F (s * b) (x * y) (fun t => if t % s < a then u (t % s) * v (t / s) else 0) := by
  unfold IsPack at h h' ⊢
  push_cast
  rw [sum_range_mul, h', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [sum_range_split, Finset.sum_eq_zero (s := Finset.range r), add_zero, h, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have e1 : ((a + r) * j + i) % (a + r) = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have e2 : ((a + r) * j + i) / (a + r) = j := by rw [Nat.mul_add_div hs0, Nat.div_eq_of_lt (by omega), add_zero]
    rw [e1, e2, if_pos hi, show F * ((a + r) * j + i) = F * i + (a + r) * F * j by ring, pow_add]
    ring
  · intro i hi
    have hi := Finset.mem_range.1 hi
    have e1 : ((a + r) * j + (a + i)) % (a + r) = a + i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e1, if_neg (by omega), zero_mul]
theorem mulc {F c s : ℕ} {u v : ℕ → ℤ} (h : IsPack F (c + 1) x u) (h' : IsPack (s * F) (c + 1) y v) (hs : c < s) :
    IsPack F ((s + 1) * c + 1) (x * y) (fun t => if t % s ≤ c then u (t % s) * v (t / s) else 0) := by
  have h1 := mul h h' (s := s) (by omega) (by omega)
  refine (h1.congr (g := fun t => if t % s ≤ c then u (t % s) * v (t / s) else 0) fun i _ => ?_).trunc ?_ ?_
  · by_cases hi : i % s ≤ c
    · simp only [if_pos hi, if_pos (Nat.lt_succ_of_le hi)]
    · simp only [if_neg hi, if_neg (fun h' => hi (Nat.le_of_lt_succ h'))]
  · have : (s + 1) * c + 1 = s * c + (c + 1) := by ring
    rw [this, mul_add, mul_one]
    omega
  · intro i h2 h3
    have h4 : i = s * c + (i - s * c) := by
      have : (s + 1) * c = s * c + c := by ring
      omega
    have h5 : i - s * c < s := by rw [mul_add, mul_one] at h3; omega
    have h6 : i % s = i - s * c := by
      conv_lhs => rw [h4]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h5]
    have h7 : (s + 1) * c = s * c + c := by ring
    rw [h6, if_neg (by omega)]
theorem compress {F c s : ℕ} (hF : 0 < F) (h : IsPack ((s + 1) * F) c x f) (h0 : ∀ i < c, 0 ≤ f i) (h1 : ∀ i < c, f i < 2 ^ F) (hs : c < s) :
    IsPack F c (x % (2 ^ (s * F) - 1)) f := by
  have hx := h.nat_form h0
  have hd : ∀ i < c, (f i).toNat < 2 ^ F := fun i hi => toNat_lt (h1 i hi)
  have hy := natsum_lt _ c hd
  set y := ∑ i ∈ Finset.range c, (f i).toNat * 2 ^ (F * i) with hydef
  have hM : y < 2 ^ (s * F) - 1 := by
    have e1 : 2 ^ (F * c) * 2 ≤ 2 ^ (s * F) := by
      rw [← pow_succ]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc F * c + 1 ≤ F * c + F := by omega
        _ = (c + 1) * F := by ring
        _ ≤ s * F := Nat.mul_le_mul_right F hs
    omega
  have hone : 2 ^ (s * F) ≡ 1 [MOD 2 ^ (s * F) - 1] := ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).2 dvd_rfl).symm
  have hmod : x ≡ y [MOD 2 ^ (s * F) - 1] := by
    rw [hx, hydef]
    clear hx hydef hM hy hd h h0 h1 hs
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ih.add (Nat.ModEq.mul_left _ ?_)
      have e2 : 2 ^ ((s + 1) * F * c) = (2 ^ (s * F)) ^ c * 2 ^ (F * c) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [e2]
      simpa using (hone.pow c).mul_right (2 ^ (F * c))
  have hr : x % (2 ^ (s * F) - 1) = y := by
    rw [show x % (2 ^ (s * F) - 1) = y % (2 ^ (s * F) - 1) from hmod, Nat.mod_eq_of_lt hM]
  rw [hr]
  exact (natsum_pack F c _).congr fun i hi => Int.toNat_of_nonneg (h0 i hi)
theorem split_at (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) {s : ℕ} (hs : s ≤ n) :
    ∃ A B : ℕ, x = A + 2 ^ (w * s) * B ∧ A < 2 ^ (w * s) ∧ IsPack w s A f ∧ IsPack w (n - s) B (fun i => f (s + i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hA := (natsum_pack w s fun i => (f i).toNat).congr fun i hi => Int.toNat_of_nonneg (h0 i (by omega))
  have hB := (natsum_pack w k fun i => (f (s + i)).toNat).congr fun i hi => Int.toNat_of_nonneg (h0 (s + i) (by omega))
  refine ⟨_, _, ?_, hA.lt (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega)), hA, by rw [Nat.add_sub_cancel_left]; exact hB⟩
  have h2 := (hA.append hB).congr (g := f) fun i hi => by
    by_cases hi' : i < s
    · simp only [if_pos hi']
    · simp only [if_neg hi']; congr 1; omega
  rw [mul_comm (2 ^ (w * s))]
  exact h.unique h2
theorem drop (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (s : ℕ) :
    IsPack w (n - s) (x >>> (w * s)) (fun i => f (s + i)) := by
  rw [Nat.shiftRight_eq_div_pow]
  rcases le_total s n with hs | hs
  · obtain ⟨A, B, e, hA, -, hB⟩ := h.split_at h0 h1 hs
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add]
    exact hB
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (h.lt h0 h1) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left w hs))), Nat.sub_eq_zero_of_le hs]
    simp [IsPack]
theorem dropz (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (s : ℕ) :
    IsPack w n (x >>> (w * s)) (fun i => if s + i < n then f (s + i) else 0) := by
  refine ((h.drop h0 h1 s).pad (Nat.sub_le n s)).congr fun i _ => ?_
  by_cases hi : s + i < n
  · rw [if_pos hi, if_pos (by omega)]
  · rw [if_neg hi, if_neg (by omega)]
theorem take (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) {m : ℕ} (hm : m ≤ n) :
    IsPack w m (x &&& (2 ^ (w * m) - 1)) f := by
  obtain ⟨A, B, e, hA, hA', -⟩ := h.split_at h0 h1 hm
  rw [Nat.and_two_pow_sub_one_eq_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  exact hA'
theorem chunk {c nc z : ℕ} (h : IsPack w (c * nc) x f) (h0 : ∀ i < c * nc, 0 ≤ f i) (h1 : ∀ i < c * nc, f i < 2 ^ w) (hz : z < nc) :
    IsPack w c ((x >>> (w * c * z)) &&& (2 ^ (w * c) - 1)) (fun l => f (c * z + l)) := by
  have h2 : c * z + c ≤ c * nc := by
    calc c * z + c = c * (z + 1) := by ring
      _ ≤ c * nc := Nat.mul_le_mul_left c hz
  rw [mul_assoc]
  exact (h.drop h0 h1 (c * z)).take (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega)
theorem nest {F k c X C : ℕ} (h : IsPack (k * F) c X f) (h' : IsPack F k C g) : IsPack F (k * c) (X * C) (fun D => f (D / k) * g (D % k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : C = 0 := by simpa [IsPack] using h'
    simp [this, IsPack]
  · rw [mul_comm X C]
    refine (h'.mul h le_rfl hk).congr fun i _ => ?_
    rw [if_pos (Nat.mod_lt i hk), mul_comm]
theorem top_test {m : ℕ} (hw : 0 < w) (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (hm : m ≤ n)
    (ht : x &&& (2 ^ (w - 1) * rep w m) = 2 ^ (w - 1) * rep w m) : ∀ i < m, 2 ^ (w - 1) ≤ f i := by
  intro i hi
  have hb : ((2 ^ (w - 1) : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 := congrArg (fun z : ℕ => z.testBit (w * i + (w - 1))) ht
  have e1 : (w * i + (w - 1)) / w = i := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega), add_zero]
  have e2 : (w * i + (w - 1)) % w = w - 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.testBit_and] at h2
  rw [(const_pack hw m (2 ^ (w - 1))).testBit hw (fun _ _ => by positivity) (fun _ _ => hb), h.testBit hw h0 h1, e1, e2, Int.toNat_natCast,
    Nat.testBit_two_pow_self] at h2
  have h3 : (f i).toNat.testBit (w - 1) = true := by simpa [hi, lt_of_lt_of_le hi hm] using h2
  have h4 := Nat.ge_two_pow_of_testBit h3
  have h5 := h0 i (by omega)
  have h6 : ((2 ^ (w - 1) : ℕ) : ℤ) ≤ ((f i).toNat : ℤ) := by exact_mod_cast h4
  rw [Int.toNat_of_nonneg h5] at h6
  exact_mod_cast h6
end IsPack
theorem catL_pack {w c : ℕ} {f : ℕ → ℤ} (l : List ℕ) (h : ∀ z < l.length, IsPack w c (l.getD z 0) (fun t => f (c * z + t))) :
    IsPack w (c * l.length) (catL (w * c) l) f := by
  induction l generalizing f with
  | nil => simp [IsPack, catL_nil]
  | cons a l ih =>
    have h1 := h 0 (by simp)
    have h2 := ih (f := fun i => f (c + i)) fun z hz => by
      have h3 := h (z + 1) (by simpa using hz)
      rw [List.getD_cons_succ] at h3
      exact h3.congr fun i _ => by congr 1; ring
    rw [catL_cons, List.length_cons, show c * (l.length + 1) = c + c * l.length by ring]
    refine (h1.append h2).congr fun i _ => ?_
    by_cases hi : i < c
    · simp only [if_pos hi]; congr 1; ring
    · simp only [if_neg hi]; congr 1; omega
theorem top_pack {w b : ℕ} (hw : 0 < w) (hb : b < 2 ^ w) (c : ℕ) : IsPack w (c + 1) (2 ^ (w * c) - b * rep w c) (fun t => if t < c then -(b : ℤ) else 1) := by
  exact top_pack' hw hb c
namespace Par
variable (P : Par)
theorem con_nn : P.con.nn = P.nn := rfl
theorem con_mm : P.con.mm = P.mm := rfl
theorem con_tau : P.con.tau = P.tau := rfl
theorem con_st : P.con.st = P.st := rfl
theorem con_ff : P.con.ff = P.ff := rfl
theorem con_FF : P.con.FF = P.F := rfl
theorem con_w6 : P.con.w6 = 6 * 2 ^ (3 * P.tau - P.sw) := rfl
theorem con_w2 : P.con.w2 = 2 * 2 ^ (3 * P.tau - P.sw) := rfl
theorem con_c : P.con.c = P.c := rfl
theorem con_nc : P.con.nc = P.nc := rfl
theorem con_nc3 : P.con.nc3 = P.nc / 3 := rfl
theorem con_fc : P.con.fc = P.F * P.c := rfl
theorem con_mc : P.con.mc = 2 ^ (P.F * P.c) - 1 := rfl
theorem con_r1 : P.con.r1 = rep P.F P.c := rfl
theorem con_rn : P.con.rn = rep P.F P.n := rfl
theorem con_su : P.con.su = P.su := rfl
theorem con_b1 : P.con.b1 = 2 ^ (P.su + 1) * rep P.F P.c := rfl
theorem con_topD : P.con.topD = 2 ^ (P.F * P.c) - 2 ^ (P.su + 1) * rep P.F P.c := rfl
theorem con_r46 : P.con.r46 = rep (46 * P.F) P.c := rfl
theorem con_m47 : P.con.m47 = (2 ^ P.F - 1) * rep (47 * P.F) P.c := by
  show (2 ^ (P.F * 1) - 1) * rep (47 * P.F) P.c = _
  rw [mul_one]
theorem con_topS : P.con.topS = 2 ^ (47 * P.F * P.c) - 2 ^ (P.su + 1) * rep (47 * P.F) P.c := by
  show 2 ^ (P.F * (47 * P.c)) - _ = _
  rw [show P.F * (47 * P.c) = 47 * P.F * P.c by ring]; rfl
theorem con_kpD : P.con.kpD = (2 ^ (P.su + 1) * 2 ^ P.su + 2 ^ (P.su - 1)) * rep P.F (48 * P.c + 1) := rfl
theorem con_m48D : P.con.m48D = (2 ^ (P.su + 2) - 1) * rep (48 * P.F) P.c := rfl
theorem con_q47 : P.con.q47 = 2 ^ (47 * P.F) - 1 := by
  show 2 ^ (P.F * 47) - 1 = _
  rw [mul_comm]
theorem con_mU : P.con.mU = (2 ^ (P.su + 2) - 1) * rep P.F P.n := rfl
theorem con_kU : P.con.kU = (2 ^ (P.su + 1) * 2 ^ (P.su + 1) + 2 ^ P.su) * rep P.F P.n := rfl
theorem con_r45 : P.con.r45 = rep (45 * P.F) P.c := rfl
theorem con_m46 : P.con.m46 = (2 ^ P.F - 1) * rep (46 * P.F) P.c := by
  show (2 ^ (P.F * 1) - 1) * rep (46 * P.F) P.c = _
  rw [mul_one]
theorem con_topQ : P.con.topQ = 2 ^ (46 * P.F * P.c) - 2 ^ (P.su + 1) * rep (46 * P.F) P.c := by
  show 2 ^ (P.F * (46 * P.c)) - _ = _
  rw [show P.F * (46 * P.c) = 46 * P.F * P.c by ring]; rfl
theorem con_kpE : P.con.kpE = (2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1)) * rep P.F (47 * P.c + 1) := rfl
theorem con_shE : P.con.shE = 2 * P.su - P.se := rfl
theorem con_m47E : P.con.m47E = (2 ^ (P.se + 2) - 1) * rep (47 * P.F) P.c := rfl
theorem con_topE : P.con.topE = 2 ^ (47 * P.F * P.c) - 2 ^ (P.se + 1) * rep (47 * P.F) P.c := by
  show 2 ^ (P.F * (47 * P.c)) - _ = _
  rw [show P.F * (47 * P.c) = 47 * P.F * P.c by ring]; rfl
theorem con_s47 : P.con.s47 = 47 * P.F := rfl
theorem con_fn : P.con.fn = P.F * P.n := rfl
theorem con_gk : P.con.gk = (2 ^ (P.sm + 2) * 2 ^ P.sw + 2 ^ (P.sw - 1)) * rep P.F (2 * P.n) := rfl
theorem con_sw : P.con.sw = P.sw := rfl
theorem con_mG : P.con.mG = (2 ^ (P.sm + 3) - 1) * rep P.F P.n := rfl
theorem con_topG : P.con.topG = 2 ^ (P.F * P.c) - 2 ^ (P.sm + 2) * rep P.F P.c := rfl
theorem con_kpX : P.con.kpX = (2 ^ (P.F - 2) + 2 ^ (P.sX - 1)) * rep P.F (48 * P.c + 1) := rfl
theorem con_shX : P.con.shX = P.sX := rfl
theorem con_m48X : P.con.m48X = (2 ^ (P.F - P.sX) - 1) * rep (48 * P.F) P.c := rfl
theorem con_bX : P.con.bX = P.bX := rfl
theorem con_tt : P.con.tt = P.tt := rfl
theorem con_t48 : P.con.t48 = P.tt * rep P.F 48 := rfl
theorem con_r48 : P.con.r48 = rep P.F 48 := rfl
theorem con_rc : P.con.rc = rep (48 * P.F) P.c := rfl
theorem con_kY : P.con.kY = P.kY := rfl
theorem con_k0 : P.con.k0 = P.k0 := rfl
theorem con_w48 : P.con.w48 = 48 * P.F * P.c := rfl
theorem con_s48 : P.con.s48 = 48 * P.F := rfl
theorem con_m3 : P.con.m3 = 2 ^ (P.F * 144) - 1 := rfl
theorem con_rA : P.con.rA = rep P.F (48 * (P.n + 3)) := rfl
theorem con_topA : P.con.topA = 2 ^ (P.F - 1) * rep P.F (48 * (P.n + 3)) := rfl
theorem con_top : P.con.top = 2 ^ (P.F - 1) * rep P.F (48 * P.n) := rfl
variable {P}
theorem Good.F_pos (h : P.Good) : 0 < P.F := by have := h.su_hi; omega
theorem Good.c_pos (h : P.Good) : 0 < P.c := by have := h.c_lo; omega
theorem Good.n_pos (h : P.Good) : 0 < P.n := Nat.mul_pos h.c_pos h.nc_pos
theorem top_pack2 {w e F : ℕ} (hF : e < F) (hw : F ≤ w) (c : ℕ) :
    IsPack w (c + 1) (2 ^ (w * c) - 2 ^ e * rep w c) (fun t => if t < c then -2 ^ e else 1) := by
  have h := top_pack (w := w) (b := 2 ^ e) (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega)) c
  exact h.congr fun i _ => by push_cast; rfl
theorem Good.topD_pack (h : P.Good) : IsPack P.F (P.c + 1) P.con.topD (fun t => if t < P.c then -2 ^ (P.su + 1) else 1) := by
  rw [con_topD]
  exact top_pack2 (F := P.F) (by have := h.su_hi; omega) le_rfl _
theorem Good.topS_pack (h : P.Good) : IsPack (47 * P.F) (P.c + 1) P.con.topS (fun t => if t < P.c then -2 ^ (P.su + 1) else 1) := by
  rw [con_topS]
  exact top_pack2 (F := P.F) (by have := h.su_hi; omega) (by omega) _
theorem Good.topQ_pack (h : P.Good) : IsPack (46 * P.F) (P.c + 1) P.con.topQ (fun t => if t < P.c then -2 ^ (P.su + 1) else 1) := by
  rw [con_topQ]
  exact top_pack2 (F := P.F) (by have := h.su_hi; omega) (by omega) _
theorem Good.topE_pack (h : P.Good) : IsPack (47 * P.F) (P.c + 1) P.con.topE (fun t => if t < P.c then -2 ^ (P.se + 1) else 1) := by
  rw [con_topE]
  exact top_pack2 (F := P.F) (by have := h.su_hi; have := h.se_hi; omega) (by omega) _
theorem Good.topG_pack (h : P.Good) : IsPack P.F (P.c + 1) P.con.topG (fun t => if t < P.c then -2 ^ (P.sm + 2) else 1) := by
  rw [con_topG]
  exact top_pack2 (F := P.F) (by have := h.smsw; have := h.sw_lo; omega) le_rfl _
end Par
theorem k_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem k_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem k_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem k_div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem k_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem k_pow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem k_land (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem k_shr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem k_shl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem k_succ (a : ℕ) : Nat.succ a = a + 1 := rfl
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.RealsSpec
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
structure KConst.Is (cn : KConst) (C : StepConst) : Prop where
  h40 : C.c40 = (cn.k40 : ℝ) / 1000
  h31 : C.c31 = (cn.k31 : ℝ) / 1000
  h22 : C.c22 = (cn.k22 : ℝ) / 1000
  h21 : C.c21 = (cn.k21 : ℝ) / 1000
  h13 : C.c13 = (cn.k13 : ℝ) / 1000
  h12 : C.c12 = (cn.k12 : ℝ) / 1000
  h11 : C.c11 = (cn.k11 : ℝ) / 1000
  h04 : C.c04 = (cn.k04 : ℝ) / 1000
  h03 : C.c03 = (cn.k03 : ℝ) / 1000
  h02 : C.c02 = (cn.k02 : ℝ) / 1000
  h01 : C.c01 = (cn.k01 : ℝ) / 1000
theorem kR_is : kR.Is constR := by constructor <;> norm_num [kR, constR]
theorem kA_is : kA.Is constA := by constructor <;> norm_num [kA, constA]
structure RealGood (P : Par) (C : StepConst) (rest a : ℕ) (offs : List Off) (s : Shape) (m : ℕ) : Prop where
  fits : ShapeFits P a offs s
  t_le : s.t ≤ 2 * P.k0
  angle : AngleShape (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))
  arc1 : |fine P s.B1 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b1))| ≤ fine P 1
  arc2 : |fine P s.B2 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b2))| ≤ fine P 1
  arc3 : |fine P s.B3 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)))| ≤ fine P 1
  margin : ((s.t : ℝ) - P.k0) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - excess (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) +
    turnErr C (circR (π / 6 + ang a)) P.n + (rest : ℝ) / 2 ^ 60 ≤ -((m : ℝ) / 2 ^ 60)
def RealsSound : Prop :=
  ∀ (P : Par) (C : StepConst) (cn : KConst) (rest rho : ℕ) (g : Group) (ms : List ℕ), P.Good → cn.Is C → realOK P cn rest rho g ms = true →
    0 < g.offs.length ∧ (∀ o ∈ g.offs, OffOK P (circR (π / 6 + ang g.a)) o ∧ o.f ≤ P.st) ∧ List.Forall₂ (RealGood P C rest g.a g.offs) g.shapes ms
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.RoundBook
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
namespace Par.Good
variable {P : Par} (h : P.Good)
omit h in
theorem rd_nn_pos' (P : Par) : 0 < P.nn := by
  have : 0 < 2 ^ P.L := by positivity
  unfold Par.nn
  omega
include h
theorem rd_n_pos : 0 < P.n := Nat.mul_pos (by have := h.c_lo; omega) h.nc_pos
theorem rd_nn_eq : P.nn = P.mm * P.n := (Nat.div_mul_cancel h.nodes).symm
theorem rd_st_eq : P.st * P.n = 12 * 2 ^ 20 := Nat.div_mul_cancel h.turns
theorem rd_nn_pos : 0 < P.nn := (fun _ => rd_nn_pos' P) h
theorem rd_mm_pos : 0 < P.mm := by
  have h1 := h.rd_nn_pos
  rw [h.rd_nn_eq] at h1
  exact Nat.pos_of_mul_pos_right h1
theorem rd_st_pos : 0 < P.st := by
  have h1 := h.rd_st_eq
  rcases Nat.eq_zero_or_pos P.st with h0 | h0
  · rw [h0] at h1
    norm_num at h1
  · exact h0
theorem rd_F_pos : 0 < P.F := by
  have := h.su_hi
  omega
end Par.Good
namespace Round
theorem node_modEq {P : Par} (h : P.Good) (I j : ℕ) :
    I % P.nn % P.mm + P.mm * ((j + I % P.nn / P.mm) % P.n) ≡ I + P.mm * j [MOD P.nn] := by
  have h1 : P.mm * ((j + I % P.nn / P.mm) % P.n) ≡ P.mm * (j + I % P.nn / P.mm) [MOD P.mm * P.n] := (Nat.mod_modEq _ _).mul_left' _
  rw [← h.rd_nn_eq] at h1
  have h2 := h1.add_left (I % P.nn % P.mm)
  refine h2.trans ?_
  have h3 : I % P.nn % P.mm + P.mm * (j + I % P.nn / P.mm) = I % P.nn + P.mm * j := by
    have := Nat.mod_add_div (I % P.nn) P.mm
    rw [mul_add]
    omega
  rw [h3]
  exact (Nat.mod_modEq _ _).add_right _
def Per (g : ℝ → ℂ) : Prop := ∀ (β : ℝ) (k : ℤ), g (β + k * (2 * π)) = g β
theorem e_per (β : ℝ) (k : ℤ) : e (β + k * (2 * π)) = e β := by
  apply ext2
  · simp only [e_zero_coord, Real.cos_add_int_mul_two_pi]
  · simp only [e_one_coord, Real.sin_add_int_mul_two_pi]
theorem gw_per (w : WaveCoef) : Per (gw w) := by
  intro β k
  simp only [gw, e_per]
theorem Per.congr {g : ℝ → ℂ} (hg : Per g) {N : ℕ} (hN : 0 < N) {a b : ℕ} (h : a ≡ b [MOD N]) : g (2 * π * (a : ℝ) / N) = g (2 * π * (b : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 h)
  have h1 : (b : ℝ) = a + N * k := by
    have : (b : ℤ) = a + N * k := by linarith
    exact_mod_cast this
  rw [h1, ← hg (2 * π * (a : ℝ) / N) k]
  congr 1
  field_simp
def cnd (P : Par) (z : ℕ → ℕ → ℂ) (l : List Node) (j : ℕ) : ℂ := (l.map fun nd : Node => (nd.w : ℂ) * z nd.r ((j + nd.s / P.F) % P.n)).sum
def cz (z : ℤ × ℤ) : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩
theorem cnd_append (P : Par) (z : ℕ → ℕ → ℂ) (l m : List Node) (j : ℕ) : cnd P z (l ++ m) j = cnd P z l j + cnd P z m j := by
  simp [cnd]
theorem cnd_cz (P : Par) (f : ℕ → ℕ → ℤ × ℤ) (l : List Node) (j : ℕ) :
    cnd P (fun r j => cz (f r j)) l j = cz (ndSum P (fun r j => (f r j).1) l j, ndSum P (fun r j => (f r j).2) l j) := by
  induction l with
  | nil => apply Complex.ext <;> simp [cnd, ndSum, cz]
  | cons nd l ih =>
    simp only [cnd, ndSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    apply Complex.ext <;> simp [cz]
theorem appL_eq {α : Type} (l m : List α) : appL l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a :: appL l m = _
    rw [ih]
    rfl
theorem node_term {P : Par} (h : P.Good) (z : ℕ → ℕ → ℂ) (I w j : ℕ) :
    ((nodeAt P.con I w).w : ℂ) * z (nodeAt P.con I w).r ((j + (nodeAt P.con I w).s / P.F) % P.n) =
      (w : ℂ) * z (I % P.nn % P.mm) ((j + I % P.nn / P.mm) % P.n) := by
  have h1 : (nodeAt P.con I w).s / P.F = I % P.nn / P.mm := by
    change P.F * (I % P.nn / P.mm) / P.F = _
    exact Nat.mul_div_cancel_left _ h.rd_F_pos
  rw [h1]
  rfl
theorem natdiv (N M : ℕ) : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M ∧ (N : ℝ) / M < ((N / M : ℕ) : ℝ) + 1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ) N M]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
def L0 (x : ℝ) : ℝ := x * (1 - x) * (2 - x) / 6
def L1 (x : ℝ) : ℝ := (1 + x) * (1 - x) * (2 - x) / 2
def L2 (x : ℝ) : ℝ := (1 + x) * x * (2 - x) / 2
def L3 (x : ℝ) : ℝ := (1 + x) * x * (1 - x) / 6
theorem L_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ L0 x ∧ 0 ≤ L1 x ∧ 0 ≤ L2 x ∧ 0 ≤ L3 x := by
  have h2 : 0 ≤ 1 - x := by linarith
  have h3 : 0 ≤ 2 - x := by linarith
  have h4 : 0 ≤ 1 + x := by linarith
  unfold L0 L1 L2 L3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
theorem L_sum (x : ℝ) : L1 x = 1 + L0 x + L3 x - L2 x := by
  unfold L0 L1 L2 L3
  ring
theorem L_small (x : ℝ) : L0 x + L3 x ≤ 1 / 8 := by
  unfold L0 L3
  nlinarith [sq_nonneg (x - 1 / 2)]
theorem weights (τ s t : ℕ) (hs : s ≤ 3 * τ) (ht : t < 2 ^ τ) :
    let u0 : ℕ := t * (2 ^ τ - t) * (2 * 2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) + 1
    let u3 : ℕ := (2 ^ τ + t) * t * (2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) + 1
    let u2 : ℕ := (2 ^ τ + t) * t * (2 * 2 ^ τ - t) / (2 * 2 ^ (3 * τ - s))
    let x : ℝ := (t : ℝ) / 2 ^ τ
    |(u0 : ℝ) - 2 ^ s * L0 x| ≤ 1 ∧ |((2 ^ s + u0 + u3 - u2 : ℕ) : ℝ) - 2 ^ s * L1 x| ≤ 3 ∧ |(u2 : ℝ) - 2 ^ s * L2 x| ≤ 1 ∧ |(u3 : ℝ) - 2 ^ s * L3 x| ≤ 1 ∧
      u2 ≤ 2 ^ s + u0 + u3 := by
  intro u0 u3 u2 x
  have hD : (0 : ℝ) < 2 ^ τ := by positivity
  have hM : (0 : ℝ) < 2 ^ (3 * τ - s) := by positivity
  have hW : (0 : ℝ) < 2 ^ s := by positivity
  have hDM : (2 : ℝ) ^ (3 * τ - s) * 2 ^ s = (2 ^ τ) ^ 3 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have htx : (t : ℝ) = x * 2 ^ τ := by
    change (t : ℝ) = (t : ℝ) / 2 ^ τ * 2 ^ τ
    field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have : (t : ℝ) < 2 ^ τ := by exact_mod_cast ht
    exact (div_le_one hD).2 this.le
  have e1 : ((2 ^ τ - t : ℕ) : ℝ) = 2 ^ τ - t := by
    rw [Nat.cast_sub ht.le]
    push_cast
    ring
  have e2 : ((2 * 2 ^ τ - t : ℕ) : ℝ) = 2 * 2 ^ τ - t := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have a0 : ((t * (2 ^ τ - t) * (2 * 2 ^ τ - t) : ℕ) : ℝ) / ((6 * 2 ^ (3 * τ - s) : ℕ) : ℝ) = 2 ^ s * L0 x := by
    rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
    push_cast
    rw [div_eq_iff (by positivity), htx]
    unfold L0
    linear_combination (-(x * (1 - x) * (2 - x))) * hDM
  have a3 : (((2 ^ τ + t) * t * (2 ^ τ - t) : ℕ) : ℝ) / ((6 * 2 ^ (3 * τ - s) : ℕ) : ℝ) = 2 ^ s * L3 x := by
    rw [Nat.cast_mul, Nat.cast_mul, e1]
    push_cast
    rw [div_eq_iff (by positivity), htx]
    unfold L3
    linear_combination (-((1 + x) * x * (1 - x))) * hDM
  have a2 : (((2 ^ τ + t) * t * (2 * 2 ^ τ - t) : ℕ) : ℝ) / ((2 * 2 ^ (3 * τ - s) : ℕ) : ℝ) = 2 ^ s * L2 x := by
    rw [Nat.cast_mul, Nat.cast_mul, e2]
    push_cast
    rw [div_eq_iff (by positivity), htx]
    unfold L2
    linear_combination (-((1 + x) * x * (2 - x))) * hDM
  have b0 := natdiv (t * (2 ^ τ - t) * (2 * 2 ^ τ - t)) (6 * 2 ^ (3 * τ - s))
  have b3 := natdiv ((2 ^ τ + t) * t * (2 ^ τ - t)) (6 * 2 ^ (3 * τ - s))
  have b2 := natdiv ((2 ^ τ + t) * t * (2 * 2 ^ τ - t)) (2 * 2 ^ (3 * τ - s))
  rw [a0] at b0
  rw [a3] at b3
  rw [a2] at b2
  have c0 : (u0 : ℝ) = ((t * (2 ^ τ - t) * (2 * 2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have c3 : (u3 : ℝ) = (((2 ^ τ + t) * t * (2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have c2 : (u2 : ℝ) = (((2 ^ τ + t) * t * (2 * 2 ^ τ - t) / (2 * 2 ^ (3 * τ - s)) : ℕ) : ℝ) := rfl
  rw [← c2] at b2
  have hL := L_nonneg hx0 hx1
  have hs1 : (2 : ℝ) ^ s * L1 x = 2 ^ s + 2 ^ s * L0 x + 2 ^ s * L3 x - 2 ^ s * L2 x := by
    rw [L_sum]
    ring
  have hL1 : 0 ≤ (2 : ℝ) ^ s * L1 x := mul_nonneg hW.le hL.2.1
  have hle : u2 ≤ 2 ^ s + u0 + u3 := by
    have : (u2 : ℝ) ≤ 2 ^ s + u0 + u3 := by linarith [b0.2, b3.2, b2.1]
    exact_mod_cast this
  have c1 : ((2 ^ s + u0 + u3 - u2 : ℕ) : ℝ) = 2 ^ s + u0 + u3 - u2 := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [c1, hs1]
  refine ⟨?_, ?_, ?_, ?_, hle⟩ <;> rw [abs_le] <;> constructor <;> linarith [b0.1, b0.2, b3.1, b3.2, b2.1, b2.2]
theorem lag4_of (N : ℕ) (g : ℝ → ℂ) (β : ℝ) (m : ℤ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (h : β * N / (2 * π) = m + x) :
    lag4 N g β = -((L0 x : ℝ) : ℂ) * g (2 * π * ((m : ℝ) - 1) / N) + ((L1 x : ℝ) : ℂ) * g (2 * π * (m : ℝ) / N) + ((L2 x : ℝ) : ℂ) * g (2 * π * ((m : ℝ) + 1) / N) -
      ((L3 x : ℝ) : ℂ) * g (2 * π * ((m : ℝ) + 2) / N) := by
  have hf : ⌊β * N / (2 * π)⌋ = m := by
    rw [h, Int.floor_eq_iff]
    constructor <;> linarith
  have hx : β * N / (2 * π) - ((⌊β * N / (2 * π)⌋ : ℤ) : ℝ) = x := by
    rw [hf, h]
    ring
  simp only [lag4]
  rw [hx, hf]
  simp only [L0, L1, L2, L3]
  push_cast
  ring
def mid (P : Par) (β j : ℕ) : ℕ := β / 2 ^ P.tau + P.nn + P.mm * j
def frac (P : Par) (β : ℕ) : ℝ := ((β % 2 ^ P.tau : ℕ) : ℝ) / 2 ^ P.tau
theorem frac_mem (P : Par) (β : ℕ) : 0 ≤ frac P β ∧ frac P β < 1 := by
  have hD : (0 : ℝ) < 2 ^ P.tau := by positivity
  have h1 : β % 2 ^ P.tau < 2 ^ P.tau := Nat.mod_lt _ (by positivity)
  refine ⟨by unfold frac; positivity, ?_⟩
  unfold frac
  rw [div_lt_one hD]
  exact_mod_cast h1
def nv (P : Par) (g : ℝ → ℂ) (ν : ℕ) : ℂ := g (2 * π * (ν : ℝ) / P.nn)
theorem fine_nodes {P : Par} (h : P.Good) (β j : ℕ) (k : ℤ) :
    (2 * π * j / P.n + fine P β + k * (2 * π)) * P.nn / (2 * π) = ((((β / 2 ^ P.tau + P.mm * j : ℕ) : ℤ) + k * P.nn : ℤ) : ℝ) + frac P β := by
  have hpi := Real.pi_pos
  have hD : (0 : ℝ) < 2 ^ P.tau := by positivity
  have hn : (0 : ℝ) < P.n := by exact_mod_cast h.rd_n_pos
  have h1 : (β : ℝ) = 2 ^ P.tau * ((β / 2 ^ P.tau : ℕ) : ℝ) + ((β % 2 ^ P.tau : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod β (2 ^ P.tau)).symm
  have h2 : (P.nn : ℝ) = P.mm * P.n := by exact_mod_cast h.rd_nn_eq
  have h3 : (2 : ℝ) ^ (20 + P.ff) = 2 ^ P.tau * 2 ^ P.L := by
    rw [← pow_add]
    congr 1
    have := h.L_hi
    unfold Par.tau
    omega
  have h4 : (P.nn : ℝ) = 12 * 2 ^ P.L := by
    unfold Par.nn
    push_cast
    ring
  have h5 : fine P β * P.nn / (2 * π) = (β : ℝ) / 2 ^ P.tau := by
    unfold fine
    rw [h3, h4]
    field_simp
    ring
  have h6 : 2 * π * j / P.n * P.nn / (2 * π) = P.mm * j := by
    rw [h2]
    field_simp
  have h7 : (β : ℝ) / 2 ^ P.tau = ((β / 2 ^ P.tau : ℕ) : ℝ) + frac P β := by
    unfold frac
    rw [div_eq_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']
    linarith
  have h8 : (k : ℝ) * (2 * π) * P.nn / (2 * π) = k * P.nn := by
    field_simp
  rw [add_mul, add_mul, add_div, add_div, h5, h6, h7, h8]
  generalize β / 2 ^ P.tau = q
  push_cast
  ring
theorem lag4_eq {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (β j : ℕ) (k : ℤ) :
    lag4 P.nn g (2 * π * j / P.n + fine P β + k * (2 * π)) =
      -((L0 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j - 1) + ((L1 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j) + ((L2 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j + 1) -
        ((L3 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j + 2) := by
  have hnn : (P.nn : ℝ) ≠ 0 := by
    have := h.rd_nn_pos
    positivity
  have hx := frac_mem P β
  rw [lag4_of P.nn g _ _ _ hx.1 hx.2 (fine_nodes h β j k)]
  have hm : 1 ≤ mid P β j := by
    have := h.rd_nn_pos
    unfold mid
    generalize β / 2 ^ P.tau = q
    omega
  have key : ∀ (c : ℝ) (ν : ℕ), (ν : ℝ) = (mid P β j : ℝ) + c →
      g (2 * π * (((((β / 2 ^ P.tau + P.mm * j : ℕ) : ℤ) + k * P.nn : ℤ) : ℝ) + c) / P.nn) = nv P g ν := by
    intro c ν hν
    unfold nv
    rw [hν, ← hg (2 * π * ((mid P β j : ℝ) + c) / P.nn) (k - 1)]
    congr 1
    unfold mid
    generalize β / 2 ^ P.tau = q
    push_cast
    field_simp
    ring
  have k0 := key (-1) (mid P β j - 1) (by rw [Nat.cast_sub hm]; push_cast; ring)
  have k1 := key 0 (mid P β j) (by ring)
  have k2 := key 1 (mid P β j + 1) (by push_cast; ring)
  have k3 := key 2 (mid P β j + 2) (by push_cast; ring)
  rw [← k0, ← k1, ← k2, ← k3, add_zero, ← sub_eq_add_neg]
def nodeQ (P : Par) (β j : ℕ) (g : ℝ → ℂ) : ℝ :=
  ‖nv P g (mid P β j - 1)‖ + 3 * ‖nv P g (mid P β j)‖ + ‖nv P g (mid P β j + 1)‖ + ‖nv P g (mid P β j + 2)‖
def nodeB (P : Par) (β j : ℕ) (g : ℝ → ℂ) : ℝ :=
  L0 (frac P β) * ‖nv P g (mid P β j - 1)‖ + L1 (frac P β) * ‖nv P g (mid P β j)‖ + L2 (frac P β) * ‖nv P g (mid P β j + 1)‖ + L3 (frac P β) * ‖nv P g (mid P β j + 2)‖
theorem norm_lag4_le {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (β j : ℕ) (k : ℤ) :
    ‖lag4 P.nn g (2 * π * j / P.n + fine P β + k * (2 * π))‖ ≤ nodeB P β j g := by
  have hx := frac_mem P β
  obtain ⟨h0, h1, h2, h3⟩ := L_nonneg hx.1 hx.2.le
  rw [lag4_eq h hg]
  refine (norm_sub_le _ _).trans ?_
  unfold nodeB
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
theorem term_err {u S W L c : ℝ} {z v : ℂ} (hu : 0 ≤ u) (hS : 0 ≤ S) (h1 : |u - W * L| ≤ c) (h2 : ‖z - S * v‖ ≤ √2) :
    ‖(u : ℂ) * z - (S : ℂ) * W * (L * v)‖ ≤ √2 * u + S * (c * ‖v‖) := by
  have e1 : (u : ℂ) * z - (S : ℂ) * W * (L * v) = (u : ℂ) * (z - S * v) + (S : ℂ) * (((u - W * L : ℝ) : ℂ) * v) := by
    push_cast
    ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hu
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hS, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hS
theorem dirErr {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (z : ℕ → ℕ → ℂ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖z r j - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (β j : ℕ) (k : ℤ) :
    ‖cnd P z (interp P.con β).1 j - cnd P z (interp P.con β).2 j -
        ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * lag4 P.nn g (2 * π * j / P.n + fine P β + k * (2 * π))‖ ≤
      √2 * (5 / 4 * 2 ^ P.sw + 4) + 2 ^ P.sm * nodeQ P β j g := by
  have hD : 0 < 2 ^ P.tau := by positivity
  have hw := weights P.tau P.sw (β % 2 ^ P.tau) h.tau_sw (Nat.mod_lt _ hD)
  simp only at hw
  set t : ℕ := β % 2 ^ P.tau with ht
  set u0 : ℕ := t * (2 ^ P.tau - t) * (2 * 2 ^ P.tau - t) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu0
  set u3 : ℕ := (2 ^ P.tau + t) * t * (2 ^ P.tau - t) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu3
  set u2 : ℕ := (2 ^ P.tau + t) * t * (2 * 2 ^ P.tau - t) / (2 * 2 ^ (3 * P.tau - P.sw)) with hu2
  set u1 : ℕ := 2 ^ P.sw + u0 + u3 - u2 with hu1
  have hfr : ((t : ℕ) : ℝ) / 2 ^ P.tau = frac P β := rfl
  rw [hfr] at hw
  obtain ⟨w0, w1, w2, w3, hle⟩ := hw
  set I : ℕ := β / 2 ^ P.tau + P.nn with hI
  have hnn := h.rd_nn_pos
  have hint : interp P.con β = ([nodeAt P.con I u1, nodeAt P.con (I + 1) u2], [nodeAt P.con (I - 1) u0, nodeAt P.con (I + 2) u3]) := by
    have hs : Nat.shiftRight β P.tau = β / 2 ^ P.tau := Nat.shiftRight_eq_div_pow β P.tau
    rw [hI, ← hs]
    rfl
  have hd : ∀ J : ℕ, ‖z (J % P.nn % P.mm) ((j + J % P.nn / P.mm) % P.n) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (J + P.mm * j)‖ ≤ √2 := by
    intro J
    have h1 := hz (J % P.nn % P.mm) (Nat.mod_lt _ h.rd_mm_pos) ((j + J % P.nn / P.mm) % P.n) (Nat.mod_lt _ h.rd_n_pos)
    have h2 : nv P g (J % P.nn % P.mm + P.mm * ((j + J % P.nn / P.mm) % P.n)) = nv P g (J + P.mm * j) := hg.congr hnn (node_modEq h J j)
    rwa [h2] at h1
  have hS : (0 : ℝ) ≤ 2 ^ P.sm := by positivity
  have t0 := term_err (Nat.cast_nonneg u0) hS w0 (hd (I - 1))
  have t1 := term_err (Nat.cast_nonneg u1) hS w1 (hd I)
  have t2 := term_err (Nat.cast_nonneg u2) hS w2 (hd (I + 1))
  have t3 := term_err (Nat.cast_nonneg u3) hS w3 (hd (I + 2))
  have m0 : I - 1 + P.mm * j = mid P β j - 1 := by
    unfold mid
    rw [hI]
    generalize β / 2 ^ P.tau = q
    omega
  have m1 : I + P.mm * j = mid P β j := rfl
  have m2 : I + 1 + P.mm * j = mid P β j + 1 := by
    unfold mid
    omega
  have m3 : I + 2 + P.mm * j = mid P β j + 2 := by
    unfold mid
    omega
  rw [m0] at t0
  rw [m1] at t1
  rw [m2] at t2
  rw [m3] at t3
  rw [hint, lag4_eq h hg]
  simp only [cnd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, node_term h]
  have hx := frac_mem P β
  have hsum : (u0 : ℝ) + u1 + u2 + u3 ≤ 5 / 4 * 2 ^ P.sw + 4 := by
    have h1 : (u1 : ℝ) = 2 ^ P.sw + u0 + u3 - u2 := by
      rw [hu1, Nat.cast_sub hle]
      push_cast
      ring
    have a0 := (abs_le.1 w0).2
    have a3 := (abs_le.1 w3).2
    have hW : (0 : ℝ) < 2 ^ P.sw := by positivity
    have a4 := mul_le_mul_of_nonneg_left (L_small (frac P β)) hW.le
    rw [h1]
    linarith
  have hsum2 := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2)
  unfold nodeQ
  set Z0 : ℂ := z ((I - 1) % P.nn % P.mm) ((j + (I - 1) % P.nn / P.mm) % P.n)
  set Z1 : ℂ := z (I % P.nn % P.mm) ((j + I % P.nn / P.mm) % P.n)
  set Z2 : ℂ := z ((I + 1) % P.nn % P.mm) ((j + (I + 1) % P.nn / P.mm) % P.n)
  set Z3 : ℂ := z ((I + 2) % P.nn % P.mm) ((j + (I + 2) % P.nn / P.mm) % P.n)
  set V0 : ℂ := nv P g (mid P β j - 1)
  set V1 : ℂ := nv P g (mid P β j)
  set V2 : ℂ := nv P g (mid P β j + 1)
  set V3 : ℂ := nv P g (mid P β j + 2)
  set x : ℝ := frac P β
  simp only [Complex.ofReal_natCast] at t0 t1 t2 t3
  have e1 : (u1 : ℂ) * Z1 + (u2 : ℂ) * Z2 - ((u0 : ℂ) * Z0 + (u3 : ℂ) * Z3) -
      ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (-((L0 x : ℝ) : ℂ) * V0 + ((L1 x : ℝ) : ℂ) * V1 + ((L2 x : ℝ) : ℂ) * V2 - ((L3 x : ℝ) : ℂ) * V3) =
      (((u1 : ℂ) * Z1 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L1 x : ℝ) : ℂ) * V1)) +
        ((u2 : ℂ) * Z2 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L2 x : ℝ) : ℂ) * V2))) -
      (((u0 : ℂ) * Z0 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L0 x : ℝ) : ℂ) * V0)) +
        ((u3 : ℂ) * Z3 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L3 x : ℝ) : ℂ) * V3))) := by
    ring
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) ((norm_add_le _ _).trans (add_le_add t0 t3))).trans ?_)
  linarith
end Round
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.BoundsFix
open Real
namespace E99Hoop.Sound.Bounds
noncomputable section
structure Ap (x : ℝ) (X : ℤ) (r A : ℕ) : Prop where
  err : |x * 2 ^ 80 - (X : ℝ)| ≤ (r : ℝ)
  mag : |x| ≤ (A : ℝ)
namespace Ap
variable {x y : ℝ} {X Y : ℤ} {r s A B : ℕ}
theorem weaken (h : Ap x X r A) (r' : ℕ) (hr : r ≤ r') {A' : ℕ} (hA : |x| ≤ (A' : ℝ)) : Ap x X r' A' :=
  ⟨h.err.trans (by exact_mod_cast hr), hA⟩
theorem weaken' (h : Ap x X r A) (r' A' : ℕ) (hr : r ≤ r') (hA : A ≤ A') : Ap x X r' A' :=
  ⟨h.err.trans (by exact_mod_cast hr), h.mag.trans (by exact_mod_cast hA)⟩
theorem congr (h : Ap x X r A) (hxy : x = y) : Ap y X r A := hxy ▸ h
theorem add (h : Ap x X r A) (k : Ap y Y s B) : Ap (x + y) (X + Y) (r + s) (A + B) := by
  have h1 := abs_le.1 h.err
  have h2 := abs_le.1 k.err
  have h3 := abs_le.1 h.mag
  have h4 := abs_le.1 k.mag
  constructor <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
theorem sub (h : Ap x X r A) (k : Ap y Y s B) : Ap (x - y) (X - Y) (r + s) (A + B) := by
  have h1 := abs_le.1 h.err
  have h2 := abs_le.1 k.err
  have h3 := abs_le.1 h.mag
  have h4 := abs_le.1 k.mag
  constructor <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
theorem neg (h : Ap x X r A) : Ap (-x) (-X) r A := by
  have h1 := abs_le.1 h.err
  have h3 := abs_le.1 h.mag
  constructor <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
theorem imul (h : Ap x X r A) (n : ℤ) (N : ℕ) (hn : |n| ≤ (N : ℤ)) : Ap ((n : ℝ) * x) (n * X) (N * r) (N * A) := by
  have h1 : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  constructor
  · rw [show (n : ℝ) * x * 2 ^ 80 - ((n * X : ℤ) : ℝ) = n * (x * 2 ^ 80 - X) by push_cast; ring, abs_mul]
    push_cast
    exact mul_le_mul h1 h.err (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [abs_mul]
    push_cast
    exact mul_le_mul h1 h.mag (abs_nonneg _) (Nat.cast_nonneg _)
set_option maxRecDepth 20000 in
theorem mul (h : Ap x X r A) (k : Ap y Y s B) : Ap (x * y) (mu X Y) (A * s + B * r + r * s / 2 ^ 80 + 2) (A * B) := by
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  constructor
  · have e0 : mu X Y = X * Y / 2 ^ 80 := by
      have := Int.shiftRight_eq_div_pow (X * Y) 80
      rw [mu, show Int.mul X Y = X * Y from rfl]
      exact_mod_cast this
    have f1 : ((mu X Y : ℤ) : ℝ) * 2 ^ 80 ≤ X * Y := by
      rw [e0]
      exact_mod_cast Int.ediv_mul_le (X * Y) (by norm_num : (2 : ℤ) ^ 80 ≠ 0)
    have f2 : (X : ℝ) * Y < ((mu X Y : ℤ) + 1 : ℝ) * 2 ^ 80 := by
      rw [e0]
      exact_mod_cast Int.lt_ediv_add_one_mul_self (X * Y) (by norm_num : (0 : ℤ) < 2 ^ 80)
    have f3 : ((r * s : ℕ) : ℝ) < ((r * s / 2 ^ 80 : ℕ) + 1 : ℝ) * 2 ^ 80 := by
      have := Nat.lt_div_mul_add (a := r * s) (b := 2 ^ 80) (by positivity)
      have h2 : r * s < (r * s / 2 ^ 80 + 1) * 2 ^ 80 := by linarith
      exact_mod_cast h2
    set u : ℝ := X - x * 2 ^ 80 with hu
    set v : ℝ := Y - y * 2 ^ 80 with hv
    have hu1 : |u| ≤ r := by rw [hu, abs_sub_comm]; exact h.err
    have hv1 : |v| ≤ s := by rw [hv, abs_sub_comm]; exact k.err
    have g1 : |x * v| ≤ A * s := by rw [abs_mul]; exact mul_le_mul h.mag hv1 (abs_nonneg _) (Nat.cast_nonneg _)
    have g2 : |y * u| ≤ B * r := by rw [abs_mul]; exact mul_le_mul k.mag hu1 (abs_nonneg _) (Nat.cast_nonneg _)
    have g3 : |u * v| ≤ r * s := by rw [abs_mul]; exact mul_le_mul hu1 hv1 (abs_nonneg _) (Nat.cast_nonneg _)
    have e1 : (X : ℝ) * Y = (x * y * 2 ^ 80 + x * v + y * u) * 2 ^ 80 + u * v := by rw [hu, hv]; ring
    push_cast at f3 ⊢
    generalize ((mu X Y : ℤ) : ℝ) = Z at *
    generalize ((r * s / 2 ^ 80 : ℕ) : ℝ) = D at *
    rw [abs_le] at g1 g2 g3 ⊢
    generalize x * v = a at *
    generalize y * u = b at *
    generalize u * v = c at *
    generalize x * y = d at *
    generalize (X : ℝ) * Y = W at *
    generalize (A : ℝ) * s = a' at *
    generalize (B : ℝ) * r = b' at *
    generalize (r : ℝ) * s = c' at *
    constructor
    · have : (Z - d * 2 ^ 80 - a - b) * 2 ^ 80 ≤ (D + 1) * 2 ^ 80 := by linarith
      have := le_of_mul_le_mul_right this hQ
      linarith
    · have : (d * 2 ^ 80 + a + b - Z - 1) * 2 ^ 80 ≤ (D + 1) * 2 ^ 80 := by linarith
      have := le_of_mul_le_mul_right this hQ
      linarith
  · rw [abs_mul]
    push_cast
    exact mul_le_mul h.mag k.mag (abs_nonneg _) (Nat.cast_nonneg _)
set_option maxRecDepth 20000 in
theorem div (h : Ap x X r A) (k : Ap y Y s B) {p : ℝ} (hp : p * y = x) (hY : 3022314549036572936766 ≤ Y.natAbs) (P : ℕ) (hP : |p| ≤ (P : ℝ)) :
    Ap p (dv X Y) (400 * (r + P * s) + 1) P := by
  refine ⟨?_, hP⟩
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  have hY0 : Y ≠ 0 := by rintro rfl; simp at hY
  have hY1 : (2 : ℝ) ^ 80 ≤ 400 * |(Y : ℝ)| := by
    have h0 : (3022314549036572936766 : ℤ) ≤ (Y.natAbs : ℤ) := by exact_mod_cast hY
    have h1 : (2 : ℤ) ^ 80 ≤ 400 * |Y| := by
      rw [Int.abs_eq_natAbs]
      calc (2 : ℤ) ^ 80 ≤ 400 * 3022314549036572936766 := by norm_num
        _ ≤ _ := by linarith
    exact_mod_cast h1
  have hY2 : (0 : ℝ) < |(Y : ℝ)| := by
    rcases (abs_nonneg (Y : ℝ)).eq_or_lt with h0 | h0
    · rw [← h0] at hY1; linarith
    · exact h0
  have e0 : dv X Y = X * 2 ^ 80 / Y := by
    rw [dv, show Int.mul X 1208925819614629174706176 = X * 2 ^ 80 by rw [show (2 : ℤ) ^ 80 = 1208925819614629174706176 by norm_num]; rfl]
    rfl
  have e1 : Y * dv X Y + X * 2 ^ 80 % Y = X * 2 ^ 80 := by rw [e0]; exact Int.mul_ediv_add_emod _ _
  have e2 : 0 ≤ X * 2 ^ 80 % Y := Int.emod_nonneg _ hY0
  have e3 : X * 2 ^ 80 % Y < |Y| := Int.emod_lt_abs _ hY0
  generalize X * 2 ^ 80 % Y = R at *
  have e1' : (Y : ℝ) * (dv X Y : ℤ) + R = X * 2 ^ 80 := by exact_mod_cast e1
  have e2' : (0 : ℝ) ≤ R := by exact_mod_cast e2
  have e3' : (R : ℝ) < |(Y : ℝ)| := by exact_mod_cast e3
  generalize ((dv X Y : ℤ) : ℝ) = Z at *
  have k1 : |p * ((Y : ℝ) - y * 2 ^ 80)| ≤ (P : ℝ) * (s : ℝ) := by
    rw [abs_mul, abs_sub_comm (Y : ℝ)]
    exact mul_le_mul hP k.err (abs_nonneg _) (Nat.cast_nonneg _)
  have k2 : |p * ((Y : ℝ) - y * 2 ^ 80) + (x * 2 ^ 80 - (X : ℝ))| ≤ (P : ℝ) * (s : ℝ) + (r : ℝ) := (abs_add_le _ _).trans (add_le_add k1 h.err)
  have k3 : (p * 2 ^ 80 - Z) * Y = (p * (Y - y * 2 ^ 80) + (x * 2 ^ 80 - X)) * 2 ^ 80 + R := by
    rw [← hp]
    linear_combination -e1'
  have k4 : |p * 2 ^ 80 - Z| * |(Y : ℝ)| ≤ (P * s + r) * 2 ^ 80 + |(Y : ℝ)| := by
    rw [← abs_mul, k3]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg e2']; exact e3'.le))
    rw [abs_mul, abs_of_pos hQ]
    exact mul_le_mul_of_nonneg_right k2 hQ.le
  have k5 : (P * s + r : ℝ) * 2 ^ 80 ≤ (P * s + r) * (400 * |(Y : ℝ)|) := mul_le_mul_of_nonneg_left hY1 (by positivity)
  refine le_of_mul_le_mul_right (a := |(Y : ℝ)|) ?_ hY2
  push_cast
  linarith
theorem exact (X : ℤ) (x : ℝ) (A : ℕ) (h : x * 2 ^ 80 = X) (hA : |x| ≤ (A : ℝ)) : Ap x X 0 A := ⟨by rw [h]; simp, hA⟩
theorem up_le (h : Ap x X r A) (δ : ℕ) (hr : r + 2 ^ 60 ≤ δ * 2 ^ 60) : |x| * 2 ^ 20 ≤ (up δ X : ℝ) := by
  have h1 : |x| * 2 ^ 80 ≤ |(X : ℝ)| + r := by
    have := abs_sub_abs_le_abs_sub (x * 2 ^ 80) (X : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at this
    linarith [h.err]
  have h2 : X.natAbs < (X.natAbs / 2 ^ 60 + 1) * 2 ^ 60 := by
    have := Nat.lt_div_mul_add (a := X.natAbs) (b := 2 ^ 60) (by positivity)
    linarith
  have h3 : (up δ X : ℕ) = X.natAbs / 2 ^ 60 + δ := by
    rw [up, show (2 : ℕ) ^ 60 = 1152921504606846976 by norm_num]; rfl
  have h4 : X.natAbs + r ≤ up δ X * 2 ^ 60 := by rw [h3]; linarith
  have h5 : |(X : ℝ)| + r ≤ (up δ X : ℝ) * 2 ^ 60 := by
    have : ((X.natAbs + r : ℕ) : ℝ) ≤ ((up δ X * 2 ^ 60 : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at this
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    linarith
  have h6 : |x| * 2 ^ 20 * 2 ^ 60 ≤ (up δ X : ℝ) * 2 ^ 60 := by
    calc |x| * 2 ^ 20 * 2 ^ 60 = |x| * 2 ^ 80 := by ring
      _ ≤ _ := h1.trans h5
  exact le_of_mul_le_mul_right h6 (by positivity)
end Ap
theorem newton_step (X a : ℕ) (ha : 0 < a) : (X : ℝ) ≤ ((Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2) : ℕ) : ℝ) ^ 2 := by
  have h1 : X < (X / a + 1) * a := by
    have := Nat.lt_div_mul_add (a := X) (b := a) ha
    linarith
  set b := X / a with hb
  have h2 : a + b + 1 ≤ 2 * ((a + b) / 2 + 1) := by omega
  have e : Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2) = (a + b) / 2 + 1 := rfl
  rw [e]
  set c := (a + b) / 2 + 1
  have h1' : (X : ℝ) ≤ (b + 1) * a := by exact_mod_cast h1.le
  have h2' : (a : ℝ) + b + 1 ≤ 2 * c := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  nlinarith [sq_nonneg ((a : ℝ) - (b + 1)), mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (a : ℝ) + b + 1) h2']
theorem nsq_sq (X : ℕ) : (X : ℝ) ≤ (nsq X : ℝ) ^ 2 := by
  rw [nsq]
  exact newton_step X _ (Nat.succ_pos _)
theorem sqrt_le_nsq (X : ℕ) : √(X : ℝ) ≤ nsq X := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact nsq_sq X
theorem norm_le_modB {z : ℂ} {X Y : ℤ} {r A s B : ℕ} (h : Ap z.re X r A) (k : Ap z.im Y s B) (δ : ℕ) (hr : r + 2 ^ 60 ≤ δ * 2 ^ 60)
    (hs : s + 2 ^ 60 ≤ δ * 2 ^ 60) : ‖z‖ * 2 ^ 20 ≤ (modB δ X Y : ℝ) := by
  have h1 := h.up_le δ hr
  have h2 := k.up_le δ hs
  have h3 := nsq_sq (Nat.add (Nat.mul (up δ X) (up δ X)) (Nat.mul (up δ Y) (up δ Y)))
  have e : (modB δ X Y : ℕ) = nsq (Nat.add (Nat.mul (up δ X) (up δ X)) (Nat.mul (up δ Y) (up δ Y))) := rfl
  rw [e]
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ h3
  have e2 : ((Nat.add (Nat.mul (up δ X) (up δ X)) (Nat.mul (up δ Y) (up δ Y)) : ℕ) : ℝ) = (up δ X : ℝ) * up δ X + (up δ Y : ℝ) * up δ Y := by
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
  rw [e2, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  have k1 := mul_self_le_mul_self (by positivity) h1
  have k2 := mul_self_le_mul_self (by positivity) h2
  have k3 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self _
  have k4 : |z.im| * |z.im| = z.im * z.im := abs_mul_abs_self _
  nlinarith
def expErr (n : ℕ) : ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0) (fun k p => ((4 * p.1 + 1) / (k + 1) + 2, p.2 + p.1)) n
theorem ediv_err (a : ℝ) (Z : ℤ) (e k : ℕ) (h : |a - Z| ≤ (e : ℝ)) :
    |a / ((k + 1 : ℕ) : ℝ) - ((Int.ediv Z (Int.ofNat (Nat.succ k)) : ℤ) : ℝ)| ≤ ((e / (k + 1) + 2 : ℕ) : ℝ) := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkz : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  have e0 : Int.ediv Z (Int.ofNat (Nat.succ k)) = Z / ((k + 1 : ℕ) : ℤ) := rfl
  rw [e0]
  have f1 : ((Z / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ Z := by exact_mod_cast Int.ediv_mul_le Z hkz.ne'
  have f2 : (Z : ℝ) < ((Z / ((k + 1 : ℕ) : ℤ) : ℤ) + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Int.lt_ediv_add_one_mul_self Z hkz
  have f3 : (e : ℝ) < ((e / (k + 1) : ℕ) + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := e) (b := k + 1) (by positivity)
    have h2 : e < (e / (k + 1) + 1) * (k + 1) := by linarith
    exact_mod_cast h2
  have f4 : a / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = a := div_mul_cancel₀ _ hk.ne'
  rw [abs_le] at h ⊢
  rw [Nat.cast_add (e / (k + 1)) 2]
  generalize ((k + 1 : ℕ) : ℝ) = K at *
  generalize ((Z / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = z at *
  generalize ((e / (k + 1) : ℕ) : ℝ) = d at *
  generalize a / K = q at *
  constructor
  · refine le_of_mul_le_mul_right (a := K) ?_ hk
    push_cast
    nlinarith
  · refine le_of_mul_le_mul_right (a := K) ?_ hk
    push_cast
    nlinarith
set_option maxRecDepth 20000 in
theorem mu_err (Y Z : ℤ) (a : ℝ) (e : ℕ) (hY : |(Y : ℝ)| ≤ 4 * 2 ^ 80) (h : |a - Z| ≤ (e : ℝ)) :
    |(Y : ℝ) / 2 ^ 80 * a - ((mu Y Z : ℤ) : ℝ)| ≤ ((4 * e + 1 : ℕ) : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  have e0 : mu Y Z = Y * Z / 2 ^ 80 := by
    have := Int.shiftRight_eq_div_pow (Y * Z) 80
    rw [mu, show Int.mul Y Z = Y * Z from rfl]
    exact_mod_cast this
  have f1 : ((mu Y Z : ℤ) : ℝ) * 2 ^ 80 ≤ Y * Z := by
    rw [e0]
    exact_mod_cast Int.ediv_mul_le (Y * Z) (by norm_num : (2 : ℤ) ^ 80 ≠ 0)
  have f2 : (Y : ℝ) * Z < ((mu Y Z : ℤ) + 1 : ℝ) * 2 ^ 80 := by
    rw [e0]
    exact_mod_cast Int.lt_ediv_add_one_mul_self (Y * Z) (by norm_num : (0 : ℤ) < 2 ^ 80)
  have g : |(Y : ℝ) * (a - Z)| ≤ 4 * 2 ^ 80 * e := by
    rw [abs_mul]
    exact mul_le_mul hY h (abs_nonneg _) (by positivity)
  have e1 : (Y : ℝ) / 2 ^ 80 * a * 2 ^ 80 = Y * (a - Z) + Y * Z := by field_simp; ring
  generalize ((mu Y Z : ℤ) : ℝ) = z at *
  generalize (Y : ℝ) / 2 ^ 80 * a = q at *
  generalize (Y : ℝ) * (a - Z) = c at *
  generalize (Y : ℝ) * Z = d at *
  rw [abs_le] at g ⊢
  push_cast
  constructor
  · refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 80) ?_ hQ
    linarith
  · refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 80) ?_ hQ
    linarith
theorem expN_err (Y : ℤ) (hY : |(Y : ℝ)| ≤ 4 * 2 ^ 80) (n : ℕ) :
    (|(((((Y : ℝ) / 2 ^ 80 : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).re * 2 ^ 80 - ((expN Y n).1.re : ℝ)| ≤ ((expErr n).1 : ℝ) ∧
      |(((((Y : ℝ) / 2 ^ 80 : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).im * 2 ^ 80 - ((expN Y n).1.im : ℝ)| ≤ ((expErr n).1 : ℝ)) ∧
    |(∑ m ∈ Finset.range n, (((Y : ℝ) / 2 ^ 80 : ℝ) * Complex.I) ^ m / (m.factorial : ℂ)).re * 2 ^ 80 - ((expN Y n).2.re : ℝ)| ≤ ((expErr n).2 : ℝ) ∧
      |(∑ m ∈ Finset.range n, (((Y : ℝ) / 2 ^ 80 : ℝ) * Complex.I) ^ m / (m.factorial : ℂ)).im * 2 ^ 80 - ((expN Y n).2.im : ℝ)| ≤ ((expErr n).2 : ℝ) := by
  set w : ℝ := (Y : ℝ) / 2 ^ 80 with hw
  induction n with
  | zero => simp [expN, expErr, CI.one]; norm_num
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    have eT : ((w : ℂ) * Complex.I) ^ (n + 1) / ((n + 1).factorial : ℂ) =
        ((w : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) * ((w / ((n + 1 : ℕ) : ℝ) : ℝ) * Complex.I) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h5 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
    have e1 : (expN Y (n + 1)).1.re = -(Int.ediv (mu Y (expN Y n).1.im) (Int.ofNat (Nat.succ n))) := rfl
    have e2 : (expN Y (n + 1)).1.im = Int.ediv (mu Y (expN Y n).1.re) (Int.ofNat (Nat.succ n)) := rfl
    have e3 : (expN Y (n + 1)).2.re = (expN Y n).2.re + (expN Y n).1.re := rfl
    have e4 : (expN Y (n + 1)).2.im = (expN Y n).2.im + (expN Y n).1.im := rfl
    have e5 : (expErr (n + 1)).1 = (4 * (expErr n).1 + 1) / (n + 1) + 2 := rfl
    have e6 : (expErr (n + 1)).2 = (expErr n).2 + (expErr n).1 := rfl
    rw [Finset.sum_range_succ, eT, e1, e2, e3, e4, e5, e6]
    generalize ((w : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) = τ at *
    generalize ∑ m ∈ Finset.range n, ((w : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) = σ at *
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := ediv_err _ _ _ n (mu_err Y _ _ _ hY h2)
      rw [← hw] at this
      rw [abs_sub_comm] at this
      convert this using 2
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    · have := ediv_err _ _ _ n (mu_err Y _ _ _ hY h1)
      rw [← hw] at this
      convert this using 2
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    · rw [Complex.add_re]
      rw [abs_le] at h1 h3 ⊢
      push_cast
      constructor <;> linarith
    · rw [Complex.add_im]
      rw [abs_le] at h2 h4 ⊢
      push_cast
      constructor <;> linarith
set_option maxRecDepth 20000 in
theorem expI_ap {y : ℝ} {Y : ℤ} {r A : ℕ} (h : Ap y Y r A) (hy : |y| ≤ 39 / 10) (hr : r ≤ 2 ^ 70) :
    Ap (Real.cos y) (expI Y).re (r + 210) 1 ∧ Ap (Real.sin y) (expI Y).im (r + 210) 1 := by
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  have hr' : (r : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hr
  have hY : |(Y : ℝ)| ≤ 4 * 2 ^ 80 := by
    have h1 := abs_sub_abs_le_abs_sub (Y : ℝ) (y * 2 ^ 80)
    rw [abs_mul, abs_of_pos hQ, abs_sub_comm] at h1
    have h2 := h.err
    have h3 := mul_le_mul_of_nonneg_right hy hQ.le
    have h4 : (2 : ℝ) ^ 70 ≤ 1 / 10 * 2 ^ 80 := by norm_num
    linarith
  obtain ⟨-, h3, h4⟩ := expN_err Y hY 40
  set w : ℝ := (Y : ℝ) / 2 ^ 80 with hw
  have hE : (expErr 40).2 ≤ 200 := by decide +kernel
  have hE' : ((expErr 40).2 : ℝ) ≤ 200 := by exact_mod_cast hE
  have hw4 : |w| ≤ 4 := by rw [hw, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]; exact hY
  have hn : ‖(w : ℂ) * Complex.I‖ = |w| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hT := Complex.exp_bound' (x := (w : ℂ) * Complex.I) (n := 40) (by
    rw [hn, div_le_iff₀ (by positivity)]
    push_cast
    linarith)
  rw [hn] at hT
  have hT2 : ‖Complex.exp ((w : ℂ) * Complex.I) - ∑ m ∈ Finset.range 40, ((w : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ * 2 ^ 80 ≤ 9 := by
    have h5 : |w| ^ 40 ≤ 4 ^ 40 := pow_le_pow_left₀ (abs_nonneg _) hw4 40
    have h6 : |w| ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 ≤ 4 ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 := by gcongr
    have h7 : (4 : ℝ) ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 * 2 ^ 80 ≤ 9 := by
      norm_num [Nat.factorial]
    calc _ ≤ 4 ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 * 2 ^ 80 := mul_le_mul_of_nonneg_right (hT.trans h6) hQ.le
      _ ≤ 9 := h7
  generalize ∑ m ∈ Finset.range 40, ((w : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) = σ at *
  have hd : |y - w| * 2 ^ 80 ≤ r := by
    have : y * 2 ^ 80 - Y = (y - w) * 2 ^ 80 := by rw [hw]; field_simp
    have h5 := h.err
    rwa [this, abs_mul, abs_of_pos hQ] at h5
  have hre : |(Complex.exp ((w : ℂ) * Complex.I) - σ).re| * 2 ^ 80 ≤ 9 :=
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) hQ.le).trans hT2
  have him : |(Complex.exp ((w : ℂ) * Complex.I) - σ).im| * 2 ^ 80 ≤ 9 :=
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) hQ.le).trans hT2
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at him
  have key : ∀ (a b c : ℝ) (Z : ℤ), |a - b| ≤ |y - w| → |b - c| * 2 ^ 80 ≤ 9 → |c * 2 ^ 80 - Z| ≤ ((expErr 40).2 : ℝ) →
      |a * 2 ^ 80 - Z| ≤ ((r + 210 : ℕ) : ℝ) := by
    intro a b c Z h5 h6 h7
    have h8 : |a - b| * 2 ^ 80 ≤ r := (mul_le_mul_of_nonneg_right h5 hQ.le).trans hd
    rw [← abs_of_pos hQ, ← abs_mul, abs_le] at h6 h8
    rw [abs_le] at h7 ⊢
    push_cast
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  exact ⟨⟨key _ _ _ _ (Real.abs_cos_sub_cos_le y w) hre h3, by simpa using Real.abs_cos_le_one y⟩,
    ⟨key _ _ _ _ (Real.abs_sin_sub_sin_le y w) him h4, by simpa using Real.abs_sin_le_one y⟩⟩
end
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Sound.Step
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
def wt (w : WaveCoef) (t : ℝ) : ℂ := w.W (e t)
theorem contDiff_e {n : WithTop ℕ∞} : ContDiff ℝ n e := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
theorem contDiff_ofReal' {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
theorem contDiff_wt (w : WaveCoef) {n : WithTop ℕ∞} : ContDiff ℝ n (wt w) := by
  have h1 : ContDiff ℝ n fun t : ℝ => ((polK w.k (e t) : ℝ) : ℂ) := contDiff_ofReal'.comp ((contDiff_polK w.k).comp contDiff_e)
  have h2 : ContDiff ℝ n fun t : ℝ => ((Real.sin (π * inner ℝ w.k (e t)) : ℝ) : ℂ) :=
    contDiff_ofReal'.comp (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_e)))
  have h3 : ContDiff ℝ n fun t : ℝ => w.trigU (e t) := by
    simp only [WaveCoef.trigU_e]
    refine ContDiff.sum fun j _ => ?_
    exact (contDiff_const.mul (contDiff_ofReal'.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (contDiff_ofReal'.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  exact (contDiff_const.mul h1).add (h3.mul h2)
theorem hasDerivAt_wt (w : WaveCoef) (j : ℕ) (t : ℝ) : HasDerivAt (iteratedDeriv j (wt w)) (iteratedDeriv (j + 1) (wt w) t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_wt w (n := ⊤)).differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _) t).hasDerivAt
theorem derivSum_eq (ws : List WaveCoef) (j i : ℕ) (t : ℝ) :
    derivSum ws j i t = (ws.map fun w : WaveCoef => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (wt w) t‖).sum := rfl
theorem derivSum_nonneg (ws : List WaveCoef) (j i : ℕ) (t : ℝ) : 0 ≤ derivSum ws j i t := by
  rw [derivSum_eq]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
  have := Real.pi_pos
  positivity
theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) : HasDerivAt (fun x : ℝ => (f x).re) f'.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
theorem E_path (w : WaveCoef) {I : Set ℝ} {Y Y1 Y2 : ℝ → R2d} (hY : Path2 I Y Y1 Y2) :
    Path2 I (fun s : ℝ => w.E (Y s)) (fun s : ℝ => w.E (Y s) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I))
      (fun s : ℝ => w.E (Y s) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I) +
        w.E (Y s) * ((2 * π * inner ℝ w.k (Y2 s) : ℝ) * Complex.I)) := by
  have key : ∀ {Z : ℝ → R2d} {z : R2d} {s : ℝ}, HasDerivAt Z z s →
      HasDerivAt (fun x : ℝ => ((2 * π * inner ℝ w.k (Z x) : ℝ) : ℂ) * Complex.I) ((2 * π * inner ℝ w.k z : ℝ) * Complex.I) s := by
    intro Z z s h
    have h1 : HasDerivAt (fun x : ℝ => inner ℝ w.k (Z x)) (inner ℝ w.k z) s := by
      simpa using (hasDerivAt_const s w.k).inner ℝ h
    exact ((h1.const_mul (2 * π)).ofReal_comp).mul_const Complex.I
  have hE : ∀ s ∈ I, HasDerivAt (fun s : ℝ => w.E (Y s)) (w.E (Y s) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I)) s :=
    fun s hs => (key (hY.d1 s hs)).cexp
  exact ⟨hE, fun s hs => (hE s hs).mul (key (hY.d2 s hs))⟩
theorem abs_two_pi_inner_le (k y : R2d) : ‖((2 * π * inner ℝ k y : ℝ) : ℂ) * Complex.I‖ ≤ 2 * (π * ‖k‖) * ‖y‖ := by
  have := Real.pi_pos
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc 2 * π * |inner ℝ k y| ≤ 2 * π * (‖k‖ * ‖y‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k y) (by positivity)
    _ = _ := by ring
theorem wave_path (w : WaveCoef) {I : Set ℝ} {T T1 T2 : ℝ → ℝ} {Y Y1 Y2 : ℝ → R2d} (hT : Path2 I T T1 T2) (hY : Path2 I Y Y1 Y2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => (w.W (e (T s)) * w.E (Y s)).re) F1 F2 ∧ ∀ s : ℝ, |F2 s| ≤
      T1 s ^ 2 * ((π * ‖w.k‖) ^ 0 * ‖iteratedDeriv 2 (wt w) (T s)‖) + |T2 s| * ((π * ‖w.k‖) ^ 0 * ‖iteratedDeriv 1 (wt w) (T s)‖) +
      4 * (|T1 s| * ‖Y1 s‖) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 1 (wt w) (T s)‖) +
      4 * ‖Y1 s‖ ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 0 (wt w) (T s)‖) +
      2 * ‖Y2 s‖ * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 0 (wt w) (T s)‖) := by
  have hE := E_path w hY
  have hW1 : ∀ x : ℝ, HasDerivAt (wt w) (iteratedDeriv 1 (wt w) x) x := fun x => by
    have := hasDerivAt_wt w 0 x
    rwa [iteratedDeriv_zero] at this
  have hW : Path2 I (fun s : ℝ => wt w (T s)) (fun s : ℝ => T1 s • iteratedDeriv 1 (wt w) (T s))
      (fun s : ℝ => (T1 s ^ 2) • iteratedDeriv 2 (wt w) (T s) + T2 s • iteratedDeriv 1 (wt w) (T s)) :=
    Path2.comp hW1 (hasDerivAt_wt w 1) hT
  refine ⟨_, _, ⟨fun s hs => hasDerivAt_re ((hW.d1 s hs).mul (hE.d1 s hs)),
    fun s hs => hasDerivAt_re (((hW.d2 s hs).mul (hE.d1 s hs)).add ((hW.d1 s hs).mul (hE.d2 s hs)))⟩, fun s => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  have hpi := Real.pi_pos
  have hn := w.norm_E (Y s)
  have h1 := abs_two_pi_inner_le w.k (Y1 s)
  have h2 := abs_two_pi_inner_le w.k (Y2 s)
  rw [iteratedDeriv_zero]
  generalize ((2 * π * inner ℝ w.k (Y1 s) : ℝ) : ℂ) * Complex.I = D1 at *
  generalize ((2 * π * inner ℝ w.k (Y2 s) : ℝ) : ℂ) * Complex.I = D2 at *
  generalize w.E (Y s) = E0 at *
  generalize wt w (T s) = U0
  generalize iteratedDeriv 1 (wt w) (T s) = U1
  generalize iteratedDeriv 2 (wt w) (T s) = U2
  generalize hK : π * ‖w.k‖ = K at *
  have hK0 : 0 ≤ K := by rw [← hK]; positivity
  have e1 : ((T1 s ^ 2) • U2 + T2 s • U1) * E0 + T1 s • U1 * (E0 * D1) + (T1 s • U1 * (E0 * D1) + U0 * (E0 * D1 * D1 + E0 * D2)) =
      (T1 s ^ 2) • U2 * E0 + T2 s • U1 * E0 + (2 * T1 s) • U1 * E0 * D1 + U0 * E0 * D1 * D1 + U0 * E0 * D2 := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [e1]
  have n1 : ‖(T1 s ^ 2) • U2 * E0‖ = T1 s ^ 2 * ‖U2‖ := by
    rw [norm_mul, hn, mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have n2 : ‖T2 s • U1 * E0‖ = |T2 s| * ‖U1‖ := by rw [norm_mul, hn, mul_one, norm_smul, Real.norm_eq_abs]
  have n3 : ‖(2 * T1 s) • U1 * E0 * D1‖ ≤ 2 * |T1 s| * ‖U1‖ * (2 * K * ‖Y1 s‖) := by
    rw [norm_mul, norm_mul, hn, mul_one, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have n4 : ‖U0 * E0 * D1 * D1‖ ≤ ‖U0‖ * ((2 * K * ‖Y1 s‖) * (2 * K * ‖Y1 s‖)) := by
    rw [norm_mul, norm_mul, norm_mul, hn, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h1 (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have n5 : ‖U0 * E0 * D2‖ ≤ ‖U0‖ * (2 * K * ‖Y2 s‖) := by
    rw [norm_mul, norm_mul, hn, mul_one]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add n1.le n2.le)) n3)) n4)) n5).trans (le_of_eq ?_))
  ring
def stepBd (C : StepConst) (a b y z : ℝ) : ℝ := C.a20 * a ^ 2 + C.a10 * |b| + 4 * C.a11 * (|a| * y) + 4 * C.a02 * y ^ 2 + 2 * C.a01 * z
theorem sum_map_lin (ws : List WaveCoef) (a b c d f : ℝ) (A B D E' G : WaveCoef → ℝ) :
    (ws.map fun w => a * A w + b * B w + c * D w + d * E' w + f * G w).sum =
      a * (ws.map A).sum + b * (ws.map B).sum + c * (ws.map D).sum + d * (ws.map E').sum + f * (ws.map G).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring
theorem stepU_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {I : Set ℝ} {T T1 T2 : ℝ → ℝ} {Y Y1 Y2 : ℝ → R2d}
    (hT : Path2 I T T1 T2) (hY : Path2 I Y Y1 Y2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => stepU ws (T s) (Y s)) F1 F2 ∧ ∀ s : ℝ, |F2 s| ≤ stepBd C (T1 s) (T2 s) ‖Y1 s‖ ‖Y2 s‖ := by
  have key : ∀ ws : List WaveCoef, ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => stepU ws (T s) (Y s)) F1 F2 ∧ ∀ s : ℝ, |F2 s| ≤
      T1 s ^ 2 * derivSum ws 2 0 (T s) + |T2 s| * derivSum ws 1 0 (T s) + 4 * (|T1 s| * ‖Y1 s‖) * derivSum ws 1 1 (T s) +
        4 * ‖Y1 s‖ ^ 2 * derivSum ws 0 2 (T s) + 2 * ‖Y2 s‖ * derivSum ws 0 1 (T s) := by
    intro ws
    induction ws with
    | nil => exact ⟨fun _ => 0, fun _ => 0, by simpa [stepU] using Path2.const (I := I) (0 : ℝ), fun s => by simp [derivSum]⟩
    | cons w ws ih =>
      obtain ⟨F1, F2, hF, hb⟩ := ih
      obtain ⟨G1, G2, hG, hg⟩ := wave_path w hT hY
      refine ⟨_, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s => ?_⟩
      refine (abs_add_le _ _).trans ((add_le_add (hg s) (hb s)).trans (le_of_eq ?_))
      simp only [derivSum_eq, List.map_cons, List.sum_cons]
      ring
  obtain ⟨F1, F2, hF, hb⟩ := key ws
  refine ⟨F1, F2, hF, fun s => (hb s).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hC.h20 (T s)) (sq_nonneg (T1 s))
  have h2 := mul_le_mul_of_nonneg_left (hC.h10 (T s)) (abs_nonneg (T2 s))
  have h3 := mul_le_mul_of_nonneg_left (hC.h11 (T s)) (by positivity : 0 ≤ 4 * (|T1 s| * ‖Y1 s‖))
  have h4 := mul_le_mul_of_nonneg_left (hC.h02 (T s)) (by positivity : 0 ≤ 4 * ‖Y1 s‖ ^ 2)
  have h5 := mul_le_mul_of_nonneg_left (hC.h01 (T s)) (by positivity : 0 ≤ 2 * ‖Y2 s‖)
  rw [stepBd]
  linarith
def sideVal (ws : List WaveCoef) (m : R2d) (t B : ℝ) : ℝ :=
  (stepU ws (t + B) (m - (1 / 2 : ℝ) • e (t - B)) + stepU ws (t + B) (m + (1 / 2 : ℝ) • e (t - B)) +
    stepU ws (t - B) (m - (1 / 2 : ℝ) • e (t + B)) + stepU ws (t - B) (m + (1 / 2 : ℝ) • e (t + B))) / 2
theorem sideVal_neg (ws : List WaveCoef) (m : R2d) (t B : ℝ) : sideVal ws m t (-B) = sideVal ws m t B := by
  rw [sideVal, sideVal, sub_neg_eq_add, ← sub_eq_add_neg]
  ring
theorem tablePhi_eq_sideVal (ws : List WaveCoef) (m : R2d) (t : ℝ) {B : ℝ} (hB : |B| < π / 2) :
    tablePhi ws (m - Real.cos B • e t) (m + Real.cos B • e t) = sideVal ws m t B := by
  rcases le_total 0 B with h | h
  · rw [abs_of_nonneg h] at hB
    exact twoPath ws m t h hB
  · rw [abs_of_nonpos h] at hB
    rw [← sideVal_neg, ← Real.cos_neg]
    exact twoPath ws m t (neg_nonneg.2 h) hB
theorem StepBounds.nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) :
    0 ≤ C.a20 ∧ 0 ≤ C.a10 ∧ 0 ≤ C.a11 ∧ 0 ≤ C.a02 ∧ 0 ≤ C.a01 :=
  ⟨(derivSum_nonneg ws 2 0 0).trans (hC.h20 0), (derivSum_nonneg ws 1 0 0).trans (hC.h10 0), (derivSum_nonneg ws 1 1 0).trans (hC.h11 0),
    (derivSum_nonneg ws 0 2 0).trans (hC.h02 0), (derivSum_nonneg ws 0 1 0).trans (hC.h01 0)⟩
theorem norm_e_mul (c t : ℝ) : ‖c • e t‖ = |c| := by rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
theorem norm_Je_mul (c t : ℝ) : ‖c • J (e t)‖ = |c| := by rw [norm_smul, norm_J, norm_e, mul_one, Real.norm_eq_abs]
theorem abs_half_two (a : ℝ) : |2 * a / 2| = |a| := by rw [mul_div_cancel_left₀ _ (two_ne_zero)]
theorem side_arith {C : StepConst} (h11 : 0 ≤ C.a11) (h01 : 0 ≤ C.a01) {x y b M M2 p q r s zp zq zr zs : ℝ}
    (h1 : p ^ 2 + q ^ 2 = 2 * M ^ 2 + y ^ 2 / 2) (h2 : r ^ 2 + s ^ 2 = 2 * M ^ 2 + x ^ 2 / 2)
    (z1 : zp ≤ M2 + (|b| + y ^ 2) / 2) (z2 : zq ≤ M2 + (|b| + y ^ 2) / 2) (z3 : zr ≤ M2 + (|b| + x ^ 2) / 2)
    (z4 : zs ≤ M2 + (|b| + x ^ 2) / 2) :
    (stepBd C x b p zp + stepBd C x b q zq + stepBd C y (-b) r zr + stepBd C y (-b) s zs) / 2 ≤
      C.s0 * (x ^ 2 + y ^ 2) + 8 * C.a02 * M ^ 2 + 4 * C.a11 * √((x ^ 2 + y ^ 2) * (2 * M ^ 2 + (x ^ 2 + y ^ 2) / 4)) + C.l0 * |b| +
        4 * C.a01 * M2 := by
  have hmix : |x| * p + |x| * q + |y| * r + |y| * s ≤ 2 * √((x ^ 2 + y ^ 2) * (2 * M ^ 2 + (x ^ 2 + y ^ 2) / 4)) := by
    have hx := abs_nonneg x
    have hy := abs_nonneg y
    have ex := sq_abs x
    have ey := sq_abs y
    have h0 : (|x| * p + |x| * q + |y| * r + |y| * s) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) * (p ^ 2 + q ^ 2 + (r ^ 2 + s ^ 2)) := by
      rw [← ex, ← ey]
      nlinarith [sq_nonneg (|x| * q - |x| * p), sq_nonneg (|x| * r - |y| * p), sq_nonneg (|x| * s - |y| * p), sq_nonneg (|x| * r - |y| * q),
        sq_nonneg (|x| * s - |y| * q), sq_nonneg (|y| * r - |y| * s)]
    have h3 : (2 * (x ^ 2 + y ^ 2)) * (p ^ 2 + q ^ 2 + (r ^ 2 + s ^ 2)) =
        2 ^ 2 * ((x ^ 2 + y ^ 2) * (2 * M ^ 2 + (x ^ 2 + y ^ 2) / 4)) := by rw [h1, h2]; ring
    rw [h3] at h0
    have h4 := Real.le_sqrt_of_sq_le h0
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h4
  have w1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add z1 z2) (add_le_add z3 z4)) h01
  have w2 := mul_le_mul_of_nonneg_left hmix h11
  have e1 : C.a02 * (p ^ 2 + q ^ 2) = C.a02 * (2 * M ^ 2 + y ^ 2 / 2) := by rw [h1]
  have e2 : C.a02 * (r ^ 2 + s ^ 2) = C.a02 * (2 * M ^ 2 + x ^ 2 / 2) := by rw [h2]
  simp only [stepBd, abs_neg, StepConst.s0, StepConst.l0]
  linarith
theorem side_arith_fixed {C : StepConst} (h01 : 0 ≤ C.a01) {x y b M2 zp zq zr zs : ℝ}
    (z1 : zp ≤ M2 + (|b| + y ^ 2) / 2) (z2 : zq ≤ M2 + (|b| + y ^ 2) / 2) (z3 : zr ≤ M2 + (|b| + x ^ 2) / 2)
    (z4 : zs ≤ M2 + (|b| + x ^ 2) / 2) :
    (stepBd C x b (|y| / 2) zp + stepBd C x b (|y| / 2) zq + stepBd C y (-b) (|x| / 2) zr + stepBd C y (-b) (|x| / 2) zs) / 2 ≤
      C.s0 * (x ^ 2 + y ^ 2) + 4 * C.a11 * |x * y| + C.l0 * |b| + 4 * C.a01 * M2 := by
  have w1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add z1 z2) (add_le_add z3 z4)) h01
  have e1 : (|x| / 2) ^ 2 = x ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
  have e2 : (|y| / 2) ^ 2 = y ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
  simp only [stepBd, abs_neg, StepConst.s0, StepConst.l0, e1, e2, abs_mul]
  linarith
theorem sideVal_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {I : Set ℝ} {m m1 m2 : ℝ → R2d} {t t1 B B1 B2 : ℝ → ℝ}
    (hm : Path2 I m m1 m2) (ht : Path2 I t t1 (fun _ : ℝ => 0)) (hB : Path2 I B B1 B2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws (m s) (t s) (B s)) F1 F2 ∧
      (∀ s : ℝ, |F2 s| ≤ C.s0 * (2 * (t1 s ^ 2 + B1 s ^ 2)) + 8 * C.a02 * ‖m1 s‖ ^ 2 +
        4 * C.a11 * √(2 * (t1 s ^ 2 + B1 s ^ 2) * (2 * ‖m1 s‖ ^ 2 + 2 * (t1 s ^ 2 + B1 s ^ 2) / 4)) + C.l0 * |B2 s| + 4 * C.a01 * ‖m2 s‖) ∧
      ∀ s : ℝ, m1 s = 0 → |F2 s| ≤ C.s0 * (2 * (t1 s ^ 2 + B1 s ^ 2)) + 4 * C.a11 * |t1 s ^ 2 - B1 s ^ 2| + C.l0 * |B2 s| +
        4 * C.a01 * ‖m2 s‖ := by
  obtain ⟨-, -, h11, -, h01⟩ := StepBounds.nonneg hC
  have hp := ht.add hB
  have hn := ht.sub hB
  have ep := (Path2.e hp).const_smul (1 / 2)
  have en := (Path2.e hn).const_smul (1 / 2)
  obtain ⟨P1, P2, hP, bP⟩ := stepU_path hC hp (hm.sub en)
  obtain ⟨Q1, Q2, hQ, bQ⟩ := stepU_path hC hp (hm.add en)
  obtain ⟨R1, R2, hR, bR⟩ := stepU_path hC hn (hm.sub ep)
  obtain ⟨S1, S2, hS, bS⟩ := stepU_path hC hn (hm.add ep)
  have hF := (((hP.add hQ).add hR).add hS).const_smul (1 / 2)
  refine ⟨_, _, hF.congr' fun s => ?_, fun s => ?_, fun s h0 => ?_⟩
  · simp only [sideVal, smul_eq_mul]
    ring
  all_goals
    have hz : ∀ (c d θ : ℝ) (M : R2d), ‖M - (1 / 2 : ℝ) • (c • J (e θ) - d ^ 2 • e θ)‖ ≤ ‖M‖ + (|c| + d ^ 2) / 2 ∧
        ‖M + (1 / 2 : ℝ) • (c • J (e θ) - d ^ 2 • e θ)‖ ≤ ‖M‖ + (|c| + d ^ 2) / 2 := by
      intro c d θ M
      have h3 : ‖(1 / 2 : ℝ) • (c • J (e θ) - d ^ 2 • e θ)‖ ≤ (|c| + d ^ 2) / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h4 := norm_sub_le (c • J (e θ)) (d ^ 2 • e θ)
        rw [norm_Je_mul, norm_e_mul, abs_of_nonneg (sq_nonneg d)] at h4
        linarith
      exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
    have habs : |(1 / 2 : ℝ) • (P2 s + Q2 s + R2 s + S2 s)| ≤ (|P2 s| + |Q2 s| + |R2 s| + |S2 s|) / 2 := by
      rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have a1 := abs_add_le (P2 s + Q2 s + R2 s) (S2 s)
      have a2 := abs_add_le (P2 s + Q2 s) (R2 s)
      have a3 := abs_add_le (P2 s) (Q2 s)
      linarith
    refine habs.trans ((div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add (bP s) (bQ s)) (bR s)) (bS s))
      (by norm_num)).trans ?_)
    have z1 := (hz (0 - B2 s) (t1 s - B1 s) (t s - B s) (m2 s)).1
    have z2 := (hz (0 - B2 s) (t1 s - B1 s) (t s - B s) (m2 s)).2
    have z3 := (hz (0 + B2 s) (t1 s + B1 s) (t s + B s) (m2 s)).1
    have z4 := (hz (0 + B2 s) (t1 s + B1 s) (t s + B s) (m2 s)).2
    rw [zero_sub, abs_neg] at z1 z2
    rw [zero_add] at z3 z4
    rw [zero_add, zero_sub]
  · have hpar : ∀ (v : R2d) (c θ : ℝ), ‖v - (1 / 2 : ℝ) • c • J (e θ)‖ ^ 2 + ‖v + (1 / 2 : ℝ) • c • J (e θ)‖ ^ 2 =
        2 * ‖v‖ ^ 2 + c ^ 2 / 2 := by
      intro v c θ
      have h3 := parallelogram_law_with_norm ℝ v ((1 / 2 : ℝ) • c • J (e θ))
      have h4 : ‖(1 / 2 : ℝ) • c • J (e θ)‖ ^ 2 = c ^ 2 / 4 := by
        rw [smul_smul, norm_Je_mul, sq_abs]; ring
      rw [h4] at h3
      linarith
    have := side_arith h11 h01
      (hpar (m1 s) (t1 s - B1 s) (t s - B s)) (hpar (m1 s) (t1 s + B1 s) (t s + B s)) z1 z2 z3 z4
    refine this.trans (le_of_eq ?_)
    rw [show (t1 s + B1 s) ^ 2 + (t1 s - B1 s) ^ 2 = 2 * (t1 s ^ 2 + B1 s ^ 2) by ring]
  · have hv : ∀ c θ : ℝ, ‖m1 s - (1 / 2 : ℝ) • c • J (e θ)‖ = |c| / 2 ∧ ‖m1 s + (1 / 2 : ℝ) • c • J (e θ)‖ = |c| / 2 := by
      intro c θ
      rw [h0, zero_sub, zero_add, norm_neg, smul_smul, norm_Je_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      constructor <;> ring
    rw [(hv _ _).1, (hv _ _).2, (hv _ _).1, (hv _ _).2]
    refine (side_arith_fixed h01 z1 z2 z3 z4).trans (le_of_eq ?_)
    rw [show (t1 s + B1 s) ^ 2 + (t1 s - B1 s) ^ 2 = 2 * (t1 s ^ 2 + B1 s ^ 2) by ring,
      show (t1 s + B1 s) * (t1 s - B1 s) = t1 s ^ 2 - B1 s ^ 2 by ring]
end
end E99Hoop.Sound
end
