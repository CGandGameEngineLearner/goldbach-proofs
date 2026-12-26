import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part005
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part037
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part040
import Conjectures.Erdos.P99.Part042
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part048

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

section -- Erdos99Lean.PocketCount
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def polyOrbit (S : Finset ℂ) (b : ℂ) (i : ℕ) : ℂ := (Erdos99.PolyCycle.nxt S)^[i] b
theorem polyOrbit_zero (S : Finset ℂ) (b : ℂ) : polyOrbit S b 0 = b := rfl
theorem polyOrbit_succ (S : Finset ℂ) (b : ℂ) (i : ℕ) :
    polyOrbit S b (i + 1) = Erdos99.PolyCycle.nxt S (polyOrbit S b i) :=
  Function.iterate_succ_apply' _ _ _
theorem polyOrbit_add (S : Finset ℂ) (b : ℂ) (i k : ℕ) :
    polyOrbit S b (i + k) = (Erdos99.PolyCycle.nxt S)^[i] (polyOrbit S b k) :=
  Function.iterate_add_apply _ _ _ _
theorem polygon_side_lt {S : Finset ℂ}
    (hext : ∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) {a b : ℂ} (hab : Erdos99.IsCSide S a b)
    (hunit : ∀ x y, Erdos99.IsCSide S x y → s(x, y) ≠ s(a, b) → dist x y = 1) :
    dist a b + 1 < (S.card : ℝ) := by
  obtain ⟨c, hc⟩ := hint
  have hint' : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := ⟨c, hc⟩
  have ha : a ∈ S := hab.1
  have hb : b ∈ S := hab.2.1
  have hfS : ∀ i, polyOrbit S b i ∈ S := fun i => Erdos99.PolyCycle.iterate_nxt_mem hext hint' hb i
  have hex : ∃ m, 0 < m ∧ polyOrbit S b m = b := Erdos99.PolyCycle.exists_return hext hint' hb
  obtain ⟨hm0, hmb⟩ := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < Nat.find hex → polyOrbit S b k ≠ b :=
    fun k hk hkm hfk => Nat.find_min hex hkm ⟨hk, hfk⟩
  set m := Nat.find hex with hmdef
  have hdist : ∀ i j, i < j → j < m → polyOrbit S b i ≠ polyOrbit S b j := by
    intro i j hij hjm he
    have e : polyOrbit S b j = (Erdos99.PolyCycle.nxt S)^[i] (polyOrbit S b (j - i)) := by
      rw [← polyOrbit_add, Nat.add_sub_of_le hij.le]
    rw [e] at he
    have h := Erdos99.PolyCycle.iterate_nxt_cancel hext hint' hb (hfS (j - i)) i he
    exact hmin (j - i) (by omega) (by omega) h.symm
  have hnxt : Erdos99.PolyCycle.nxt S a = b :=
    Erdos99.PolyCycle.side_succ_unique hext hc (Erdos99.PolyCycle.nxt_side hext hint' ha) hab
  have hlast : polyOrbit S b (m - 1) = a := by
    apply Erdos99.PolyCycle.nxt_injOn hext hint' (hfS _) ha
    have e1 : m - 1 + 1 = m := by omega
    rw [hnxt, ← polyOrbit_succ, e1]
    exact hmb
  have hcardS : S.card ≤ m := by
    have hsub : S ⊆ (Finset.range m).image (polyOrbit S b) := by
      intro x hx
      obtain ⟨i, hi, hix⟩ := Erdos99.PolyCycle.orbit_covers hext hint' hb hm0 hmb hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hix⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range m).le)
  have hcardm : m ≤ S.card := by
    have hinj : Set.InjOn (polyOrbit S b) (Finset.range m : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdist i j h hj hij
      · exact hdist j i h hi hij.symm
    have hci := Finset.card_image_of_injOn hinj
    rw [Finset.card_range] at hci
    rw [← hci]
    refine Finset.card_le_card (fun x hx => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hfS i
  have hm3 : 3 ≤ m := (Erdos99.three_le_card_of_interior hint').trans hcardS
  have hstep : ∀ i, i + 1 < m → dist (polyOrbit S b i) (polyOrbit S b (i + 1)) = 1 := by
    intro i hi
    have hside : Erdos99.IsCSide S (polyOrbit S b i) (polyOrbit S b (i + 1)) := by
      rw [polyOrbit_succ]
      exact Erdos99.PolyCycle.nxt_side hext hint' (hfS i)
    apply hunit _ _ hside
    intro he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdist 0 (i + 1) (by omega) hi ((polyOrbit_zero S b).trans h2.symm)
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hdist 1 (m - 1) (by omega) (by omega) (h2.trans hlast.symm)
      · exact hdist 0 i hi0 (by omega) ((polyOrbit_zero S b).trans h1.symm)
  have hpath : dist (polyOrbit S b 1) (polyOrbit S b (m - 2 + 1)) ≤
      ∑ i ∈ Finset.range (m - 2), dist (polyOrbit S b (i + 1)) (polyOrbit S b (i + 1 + 1)) :=
    dist_le_range_sum_dist (fun i => polyOrbit S b (i + 1)) (m - 2)
  have hsum : ∀ i ∈ Finset.range (m - 2), dist (polyOrbit S b (i + 1)) (polyOrbit S b (i + 1 + 1)) = 1 :=
    fun i hi => hstep (i + 1) (by rw [Finset.mem_range] at hi; omega)
  have e2 : m - 2 + 1 = m - 1 := by omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, e2, hlast,
    Nat.cast_sub (by omega : 2 ≤ m)] at hpath
  have hb1 : dist b (polyOrbit S b 1) = 1 := hstep 0 (by omega)
  have hcard : (S.card : ℝ) = m := by exact_mod_cast le_antisymm hcardS hcardm
  rw [hcard]
  by_contra hge0
  have hge := not_lt.1 hge0
  have htri := dist_triangle b (polyOrbit S b 1) a
  have hba : dist b a = dist a b := dist_comm b a
  have heq : dist b (polyOrbit S b 1) + dist (polyOrbit S b 1) a = dist b a := by
    push_cast at hpath
    linarith
  have hseg : polyOrbit S b 1 ∈ segment ℝ b a := mem_segment_iff_wbtw.2 (dist_add_dist_eq_iff.1 heq)
  have hne_b : b ≠ polyOrbit S b 1 :=
    fun h => hdist 0 1 (by norm_num) (by omega) ((polyOrbit_zero S b).trans h)
  have hne_a : a ≠ polyOrbit S b 1 :=
    fun h => hdist 1 (m - 1) (by omega) (by omega) (h.symm.trans hlast.symm)
  have hopen := mem_openSegment_of_ne_left_right hne_b hne_a hseg
  have hx := (mem_extremePoints.1 (hext _ (hfS 1))).2 b (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) a
    (subset_convexHull ℝ _ (Finset.mem_coe.2 ha)) hopen
  exact hne_b hx.1
theorem IsNormalForm.pocket_count {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ S : Finset ℂ, pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      (∀ e ∈ Erdos99.cSides S, e ≠ s(Erdos99.toC v, Erdos99.toC w) →
        ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∧
      dist v w + 1 < ((Erdos99.cSides S).card : ℝ) := by
  obtain ⟨hPf, -, -, -, -, -, S, -, hext, hFS, hbd, hside, -⟩ := hA.pocket_spec_T hTC hsep hs hlong
  have hPSU := hA.pocketSidesUnit hTC hsep hSt hs hlong
  rw [pocketSidesUnit_iff hbd] at hPSU
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  refine ⟨S, hFS, hbd, hside, hPSU, ?_⟩
  rw [Erdos99.card_cSides hext hint]
  obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.1 hside
  have hpqS : Erdos99.IsCSide S p q := (Finset.mem_filter.1 hpq).2
  have he' : s(p, q) = s(Erdos99.toC v, Erdos99.toC w) := he
  have hd : dist v w = dist p q := by
    rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm]
  have key := polygon_side_lt hext hint hpqS (fun x y hxy hne => by
    have hmem : s(x, y) ∈ Erdos99.cSides S :=
      Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxy.1, hxy.2.1⟩, hxy⟩, rfl⟩
    obtain ⟨a, -, b, -, hab, hxyab⟩ := hPSU _ hmem (by rw [← he']; exact hne)
    rcases Sym2.eq_iff.1 hxyab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map, hab]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm, hab])
  rw [hd]
  exact key
theorem IsLexMinimalOptimum.pocket_count {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ S : Finset ℂ, pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      (∀ e ∈ Erdos99.cSides S, e ≠ s(Erdos99.toC v, Erdos99.toC w) →
        ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∧
      dist v w + 1 < ((Erdos99.cSides S).card : ℝ) :=
  h.isNormalForm.pocket_count (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong
end Erdos99Lean
end

section -- Erdos99Lean.PocketSlice
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def IsLargestPartnerAngle (A : Finset R2d) (a b : R2d) (θ : ℝ) : Prop :=
  (∃ p ∈ A, dist a p = Metric.diam (A : Set R2d) ∧ ∠ b a p = θ) ∧
    ∀ p ∈ A, dist a p = Metric.diam (A : Set R2d) → ∠ b a p ≤ θ
def IsLeastUnitAngle (A : Finset R2d) (a b : R2d) (μ : ℝ) : Prop :=
  (∃ u ∈ A, dist a u = 1 ∧ ∠ b a u = μ) ∧ ∀ u ∈ A, dist a u = 1 → μ ≤ ∠ b a u
theorem exists_largestPartnerAngle {A : Finset R2d} {a : R2d} (ha : a ∈ diamPoints A) (b : R2d) :
    ∃ θ, IsLargestPartnerAngle A a b θ := by
  obtain ⟨-, p₀, hp₀, hap₀⟩ := (mem_diamPoints A a).1 ha
  have hP : (A.filter (fun p => dist a p = Metric.diam (A : Set R2d))).Nonempty :=
    ⟨p₀, Finset.mem_filter.2 ⟨hp₀, hap₀⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun p => ∠ b a p) hP
  obtain ⟨hpA, hap⟩ := Finset.mem_filter.1 hp
  exact ⟨∠ b a p, ⟨p, hpA, hap, rfl⟩, fun q hq haq => hmax q (Finset.mem_filter.2 ⟨hq, haq⟩)⟩
theorem exists_leastUnitAngle {A : Finset R2d} {a : R2d} (ha : a ∈ core A) (b : R2d) :
    ∃ μ, IsLeastUnitAngle A a b μ := by
  obtain ⟨-, u₀, hu₀, hau₀⟩ := (mem_core A a).1 ha
  have hU : (A.filter (fun u => dist a u = 1)).Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨hu₀, hau₀⟩⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun u => ∠ b a u) hU
  obtain ⟨huA, hau⟩ := Finset.mem_filter.1 hu
  exact ⟨∠ b a u, ⟨u, huA, hau, rfl⟩, fun q hq haq => hmin q (Finset.mem_filter.2 ⟨hq, haq⟩)⟩
theorem IsLexMinimalOptimum.exists_angles {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) :
    (∃ θ, IsLargestPartnerAngle A v w θ) ∧ (∃ μ, IsLeastUnitAngle A v w μ) ∧
    (∃ θ, IsLargestPartnerAngle A w v θ) ∧ (∃ μ, IsLeastUnitAngle A w v μ) :=
  ⟨exists_largestPartnerAngle hs.1 w, exists_leastUnitAngle (diamPoints_subset_core n A h hs.1) w,
    exists_largestPartnerAngle hs.2.1 v, exists_leastUnitAngle (diamPoints_subset_core n A h hs.2.1) v⟩
theorem inner_rot90_eq_det2 (e x : R2d) : inner ℝ x (rot90 e) = Erdos99.det2 e x := by
  rw [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one, det2_eq]
  ring
theorem inner_sq_add_det2_sq (e x : R2d) :
    inner ℝ e x ^ 2 + Erdos99.det2 e x ^ 2 = ‖e‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [E99.Skeleton.inner_eq_coord, det2_eq]
  ring
theorem cos_sin_of_det2 {e x : R2d} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 ≤ σ * Erdos99.det2 e x) :
    inner ℝ x e = ‖x‖ * ‖e‖ * Real.cos (InnerProductGeometry.angle e x) ∧
    σ * Erdos99.det2 e x = ‖x‖ * ‖e‖ * Real.sin (InnerProductGeometry.angle e x) := by
  constructor
  · rw [real_inner_comm, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    ring
  · have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm e x
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hrad : inner ℝ e e * inner ℝ x x - inner ℝ e x * inner ℝ e x = (σ * Erdos99.det2 e x) ^ 2 := by
      rw [mul_pow, hσ2, one_mul]
      simp only [E99.Skeleton.inner_eq_coord, det2_eq]
      ring
    rw [hrad, Real.sqrt_sq h] at hsin
    rw [← hsin]
    ring
theorem exists_sep_of_angle_lt {e : R2d} (he : e ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {P U : R2d → Prop}
    (hP : ∀ x, P x → x ≠ 0 ∧ 0 ≤ σ * Erdos99.det2 e x) (hU : ∀ x, U x → x ≠ 0 ∧ 0 ≤ σ * Erdos99.det2 e x)
    {θ μ : ℝ} (hθ0 : 0 ≤ θ) (hμπ : μ ≤ Real.pi) (hθ : ∀ x, P x → InnerProductGeometry.angle e x ≤ θ)
    (hμ : ∀ x, U x → μ ≤ InnerProductGeometry.angle e x) (hlt : θ < μ) :
    ∃ v : R2d, (∀ x, P x → 0 < inner ℝ x v) ∧ (∀ x, U x → inner ℝ x v < 0) := by
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  have hform : ∀ x, 0 ≤ σ * Erdos99.det2 e x →
      inner ℝ x (Real.sin ((θ + μ) / 2) • e - Real.cos ((θ + μ) / 2) • (σ • rot90 e)) =
        ‖x‖ * ‖e‖ * Real.sin ((θ + μ) / 2 - InnerProductGeometry.angle e x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := cos_sin_of_det2 hσ hx
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_rot90_eq_det2, h1, h2, Real.sin_sub]
    ring
  refine ⟨Real.sin ((θ + μ) / 2) • e - Real.cos ((θ + μ) / 2) • (σ • rot90 e), ?_, ?_⟩
  · intro x hx
    obtain ⟨hx0, hxs⟩ := hP x hx
    rw [hform x hxs]
    have hφ := hθ x hx
    have hφ0 := InnerProductGeometry.angle_nonneg e x
    apply mul_pos (mul_pos (norm_pos_iff.2 hx0) he')
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  · intro x hx
    obtain ⟨hx0, hxs⟩ := hU x hx
    rw [hform x hxs]
    have hφ := hμ x hx
    have hφπ := InnerProductGeometry.angle_le_pi e x
    apply mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.2 hx0) he')
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith
theorem IsMinimalOptimum.mouth_le_partner {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) {a b : R2d}
    (haA : a ∈ A) (hab : a ≠ b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ x ∈ A, (dist a x = Metric.diam (A : Set R2d) ∨ dist a x = 1) →
      0 ≤ σ * Erdos99.det2 (b - a) (x - a))
    {θ μ : ℝ} (hθ : IsLargestPartnerAngle A a b θ) (hμ : IsLeastUnitAngle A a b μ) : μ ≤ θ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨p₀, hp₀, hap₀, hθp₀⟩, hθall⟩ := hθ
  obtain ⟨⟨u₀, hu₀, hau₀, hμu₀⟩, hμall⟩ := hμ
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le zero_lt_one (one_le_diam A h.1.2.1)
  have he : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hθ0 : 0 ≤ θ := by rw [← hθp₀]; exact EuclideanGeometry.angle_nonneg _ _ _
  have hμπ : μ ≤ Real.pi := by rw [← hμu₀]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hang : ∀ x : R2d, ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  obtain ⟨v, hv1, hv2⟩ := exists_sep_of_angle_lt he hσ
    (P := fun x => ∃ p ∈ A, dist a p = Metric.diam (A : Set R2d) ∧ x = p - a)
    (U := fun x => ∃ u ∈ A, dist a u = 1 ∧ x = u - a)
    (fun x ⟨p, hp, hap, hx⟩ => by
      refine ⟨?_, ?_⟩
      · rw [hx, sub_ne_zero]
        intro e
        rw [e, dist_self] at hap
        linarith
      · rw [hx]
        exact hside p hp (Or.inl hap))
    (fun x ⟨u, hu, hau, hx⟩ => by
      refine ⟨?_, ?_⟩
      · rw [hx, sub_ne_zero]
        intro e
        rw [e, dist_self] at hau
        exact zero_ne_one hau
      · rw [hx]
        exact hside u hu (Or.inr hau))
    hθ0 hμπ
    (fun x ⟨p, hp, hap, hx⟩ => by rw [hx, ← hang]; exact hθall p hp hap)
    (fun x ⟨u, hu, hau, hx⟩ => by rw [hx, ← hang]; exact hμall u hu hau)
    hlt
  have ha : a ∈ diamPoints A := (mem_diamPoints A a).2 ⟨haA, p₀, hp₀, hap₀⟩
  exact h.b2 ha ⟨u₀, hu₀, hau₀⟩ v
    ⟨fun p hp hap => hv1 (p - a) ⟨p, hp, hap, rfl⟩, fun u hu hau => hv2 (u - a) ⟨u, hu, hau, rfl⟩⟩
theorem IsLexMinimalOptimum.b2_prime {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) {θm μm θp μp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hμm : IsLeastUnitAngle A v w μm) (hθp : IsLargestPartnerAngle A w v θp) (hμp : IsLeastUnitAngle A w v μp) :
    μm ≤ θm ∧ θm ≤ Real.pi / 2 - Real.arcsin (dist v w / (2 * Metric.diam (A : Set R2d))) ∧
    μp ≤ θp ∧ θp ≤ Real.pi / 2 - Real.arcsin (dist v w / (2 * Metric.diam (A : Set R2d))) := by
  have hmin : IsMinimalOptimum n A := h.1
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  have hcore : ∀ a ∈ A, ∀ x ∈ A, (dist a x = Metric.diam (A : Set R2d) ∨ dist a x = 1) → x ∈ core A := by
    intro a ha x hx hax
    rcases hax with hax | hax
    · exact diamPoints_subset_core n A h ((mem_diamPoints A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩)
    · exact (mem_core A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩
  have hleft : ∀ x ∈ core A, 0 ≤ Erdos99.det2 (w - v) (x - v) := hsC.2.2.2
  have hsidev : ∀ x ∈ A, (dist v x = Metric.diam (A : Set R2d) ∨ dist v x = 1) →
      0 ≤ 1 * Erdos99.det2 (w - v) (x - v) := by
    intro x hx hvx
    rw [one_mul]
    exact hleft x (hcore v hvA x hx hvx)
  have hsidew : ∀ x ∈ A, (dist w x = Metric.diam (A : Set R2d) ∨ dist w x = 1) →
      0 ≤ -1 * Erdos99.det2 (v - w) (x - w) := by
    intro x hx hwx
    have e : -1 * Erdos99.det2 (v - w) (x - w) = Erdos99.det2 (w - v) (x - v) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e]
    exact hleft x (hcore w hwA x hx hwx)
  have hvw : v ≠ w := hs.2.2.1
  refine ⟨hmin.mouth_le_partner hvA hvw (Or.inl rfl) hsidev hθm hμm, ?_,
    hmin.mouth_le_partner hwA (Ne.symm hvw) (Or.inr rfl) hsidew hθp hμp, ?_⟩
  · obtain ⟨⟨p, hp, hvp, hθ⟩, -⟩ := hθm
    rw [← hθ, dist_comm v w]
    exact lemma13b_angle hwA hp hvp hD
  · obtain ⟨⟨p, hp, hwp, hθ⟩, -⟩ := hθp
    rw [← hθ]
    exact lemma13b_angle hvA hp hwp hD
end Erdos99Lean
end

section -- E99Hoop.Cert.CircWave
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert.CT
noncomputable section
set_option maxRecDepth 100000 in
def resi (z : ℤ × ℤ) : ℕ := ((z.1 + z.2 * (rX : ℤ)) % (rM : ℤ)).toNat
set_option maxRecDepth 100000 in
def hc (r : IntWave) (m : ℕ) : ℤ × ℤ :=
  let a : ℕ → ℤ × ℤ := fun j : ℕ => ((r.α.getD j (0, 0)).1 + (r.β.getD j (0, 0)).2, (r.α.getD j (0, 0)).2 - (r.β.getD j (0, 0)).1)
  let b : ℕ → ℤ × ℤ := fun j : ℕ => ((r.α.getD j (0, 0)).1 - (r.β.getD j (0, 0)).2, (r.α.getD j (0, 0)).2 + (r.β.getD j (0, 0)).1)
  match m with
  | 0 => (-(b 2).1, -(b 2).2)
  | 1 => ((b 2).1 - (b 1).1, (b 2).2 - (b 1).2)
  | 2 => ((b 1).1 - (b 0).1, (b 1).2 - (b 0).2)
  | 3 => (-6 * r.c.2 + (b 0).1, 6 * r.c.1 + (b 0).2)
  | 4 => (-6 * r.c.2 - (a 0).1, 6 * r.c.1 - (a 0).2)
  | 5 => ((a 0).1 - (a 1).1, (a 0).2 - (a 1).2)
  | 6 => ((a 1).1 - (a 2).1, (a 1).2 - (a 2).2)
  | _ => ((a 2).1, (a 2).2)
set_option maxRecDepth 100000 in
def K2 : ℕ := 506306251562500
set_option maxRecDepth 100000 in
def sc (z : ℤ × ℤ) : ℤ × ℤ := ((K2 : ℤ) * z.1, (K2 : ℤ) * z.2)
set_option maxRecDepth 100000 in
def zc (r : IntWave) (j : ℤ) : ℤ × ℤ := (r.c.1 * j, r.c.2 * j)
set_option maxRecDepth 100000 in
def l1 (z : ℤ × ℤ) : ℕ := z.1.natAbs + z.2.natAbs
set_option maxRecDepth 100000 in
def CWOK (w : CW) (r : IntWave) : Prop :=
  (r.α.length = 3 ∧ r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 ∧ w.p ≤ 4 ∧ w.h ≤ 12 ∧ (w.p : ℤ) = r.p ∧ (w.h : ℤ) = 2 * r.q - r.p + 6) ∧
  (w.h0 = resi (sc (hc r 0)) ∧ w.h1 = resi (sc (hc r 1)) ∧ w.h2 = resi (sc (hc r 2)) ∧ w.h3 = resi (sc (hc r 3)) ∧
    w.h4 = resi (sc (hc r 4)) ∧ w.h5 = resi (sc (hc r 5)) ∧ w.h6 = resi (sc (hc r 6)) ∧ w.h7 = resi (sc (hc r 7))) ∧
  (w.ck = Sound.Bounds.KI r.p.natAbs * Sound.Bounds.KI r.q.natAbs ∧ 0 < w.ck ∧ w.ck ≤ 2 ^ 50 ∧
    K2 * (l1 (hc r 0) + l1 (hc r 1) + l1 (hc r 2) + l1 (hc r 3) + l1 (hc r 4) + l1 (hc r 5) + l1 (hc r 6) + l1 (hc r 7)) ≤ w.ck * 2 ^ 20) ∧
  (w.z0 = resi (sc (zc r (2 * r.q - r.p))) ∧ w.z1 = resi (sc (zc r (r.q - 2 * r.p))) ∧ w.z2 = resi (sc (zc r (-r.p - r.q))) ∧
    K2 * l1 (zc r (2 * r.q - r.p)) ≤ w.ck * 2 ^ 20 ∧ K2 * l1 (zc r (r.q - 2 * r.p)) ≤ w.ck * 2 ^ 20 ∧ K2 * l1 (zc r (-r.p - r.q)) ≤ w.ck * 2 ^ 20)
set_option maxRecDepth 100000 in
instance (w : CW) (r : IntWave) : Decidable (CWOK w r) := by unfold CWOK; infer_instance
set_option maxRecDepth 100000 in
def CWS (cws : List (List CW)) (T : List IntWave) : Prop :=
  cws.length = 5 ∧ ∀ p < 5, (cws.getD p []).length = ((groupsI T).getD p []).length ∧ ∀ i < ((groupsI T).getD p []).length,
    CWOK ((cws.getD p []).getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (((groupsI T).getD p []).getD i ⟨0, 0, (0, 0), [], []⟩)
set_option maxRecDepth 100000 in
instance (cws : List (List CW)) (T : List IntWave) : Decidable (CWS cws T) := by unfold CWS; infer_instance
set_option maxRecDepth 100000 in
theorem cwR_ok : CWS cwR tableR := by decide +kernel
set_option maxRecDepth 100000 in
theorem cwA_ok : CWS cwA tableA := by decide +kernel
set_option maxRecDepth 100000 in
def zi (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
set_option maxRecDepth 100000 in
theorem resi_cx (z : ℤ × ℤ) : Cx (resi z) (zi z) := by
  refine ⟨z.1, z.2, ?_, rfl⟩
  have hM : (rM : ℤ) ≠ 0 := by
    have : 0 < rM := lt_of_le_of_lt (Nat.zero_le _) rX_lt_rM
    exact_mod_cast this.ne'
  unfold resi
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM)]
  exact Int.mod_modEq _ _
set_option maxRecDepth 100000 in
theorem zi_sc (z : ℤ × ℤ) : zi (sc z) = (K2 : ℂ) * zi z := by
  unfold zi sc
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem norm_zi (z : ℤ × ℤ) : ‖zi z‖ ≤ (l1 z : ℝ) := by
  unfold zi l1
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
set_option maxRecDepth 100000 in
theorem coef20_zi (z : ℤ × ℤ) : coef20 z = zi z / 2 ^ 20 := by
  apply Complex.ext
  · have : (zi z / 2 ^ 20 : ℂ) = (((z.1 : ℝ) / 1048576 : ℝ) : ℂ) + (((z.2 : ℝ) / 1048576 : ℝ) : ℂ) * Complex.I := by
      unfold zi; push_cast; ring
    rw [this]; simp [coef20]
  · have : (zi z / 2 ^ 20 : ℂ) = (((z.1 : ℝ) / 1048576 : ℝ) : ℂ) + (((z.2 : ℝ) / 1048576 : ℝ) : ℂ) * Complex.I := by
      unfold zi; push_cast; ring
    rw [this]; simp [coef20]
set_option maxRecDepth 100000 in
theorem inner_k_e (w : WaveCoef) (β : ℝ) : inner ℝ w.k (e β) = w.p * Real.cos β + (2 * w.q - w.p) / √3 * Real.sin β := by
  rw [inner_eq]
  rfl
set_option maxRecDepth 100000 in
theorem inner_k_Je (w : WaveCoef) (β : ℝ) : inner ℝ w.k (J (e β)) = -(w.p * Real.sin β) + (2 * w.q - w.p) / √3 * Real.cos β := by
  rw [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, mul_neg]
  rfl
set_option maxRecDepth 100000 in
theorem kerB_ck {w : CW} {r : IntWave} (h : CWOK w r) : kerB r.p.natAbs * kerB r.q.natAbs = (w.ck : ℝ) / K2 := by
  rw [Sound.Bounds.kerB_KI h.1.2.1, Sound.Bounds.kerB_KI h.1.2.2.1, h.2.2.1.1]
  have : (K2 : ℝ) = (Sound.Bounds.KI 0 : ℝ) * Sound.Bounds.KI 0 := by norm_num [K2, Sound.Bounds.KI]
  rw [this]
  push_cast
  rw [div_mul_div_comm]
set_option maxRecDepth 100000 in
theorem gw_changed {w : CW} {r : IntWave} (h : CWOK w r) (β : ℝ) : (w.ck : ℂ) * gw (changed r.toCoef) β = (K2 : ℂ) * (r.toCoef.W (e β) * r.toCoef.E ((1 / 2 : ℝ) • e β)) := by
  have h1 := Sound.iteratedDeriv_wt_changed r.toCoef 0 β
  rw [iteratedDeriv_zero, iteratedDeriv_zero, show r.toCoef.p.natAbs = r.p.natAbs from rfl, show r.toCoef.q.natAbs = r.q.natAbs from rfl, kerB_ck h] at h1
  have h2 : (changed r.toCoef).W (e β) = r.toCoef.W (e β) / (((w.ck : ℝ) / K2 : ℝ) : ℂ) := h1
  have h3 : (changed r.toCoef).E ((1 / 2 : ℝ) • e β) = r.toCoef.E ((1 / 2 : ℝ) • e β) := rfl
  have h4 : (w.ck : ℂ) ≠ 0 := by exact_mod_cast h.2.2.1.2.1.ne'
  have h5 : (K2 : ℂ) ≠ 0 := by norm_num [K2]
  rw [gw, h2, h3]
  push_cast
  field_simp
set_option maxRecDepth 100000 in
theorem poly_id (x y c a1 a2 a3 b1 b2 b3 : ℂ) (h : x * y = 1) :
    -b3 * y ^ 7 + (b3 - b2) * y ^ 5 + (b2 - b1) * y ^ 3 + (c + b1) * y + (c - a1) * x + (a1 - a2) * x ^ 3 + (a2 - a3) * x ^ 5 + a3 * x ^ 7 =
      c * (x + y) + (x - y) * (a1 * x ^ 2 + b1 * y ^ 2 + (a2 * x ^ 4 + b2 * y ^ 4) + (a3 * x ^ 6 + b3 * y ^ 6)) := by
  linear_combination (a1 * x + a2 * x ^ 3 + a3 * x ^ 5 - b1 * y - b2 * y ^ 3 - b3 * y ^ 5) * h
set_option maxRecDepth 100000 in
theorem ex_pow (x : ℝ) (n : ℕ) : ex x ^ n = ex (x * n) := by
  rw [ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
set_option maxRecDepth 100000 in
def Vk (r : IntWave) (β : ℝ) : ℂ := ex (2 * π * Real.cos β * r.p) * ex (2 * π / √3 * Real.sin β * (2 * r.q - r.p))
set_option maxRecDepth 100000 in
def Sk (r : IntWave) (β : ℝ) : ℂ :=
  zi (sc (hc r 0)) * ex (3 * β * (-7)) + zi (sc (hc r 1)) * ex (3 * β * (-5)) + zi (sc (hc r 2)) * ex (3 * β * (-3)) + zi (sc (hc r 3)) * ex (3 * β * (-1)) +
    zi (sc (hc r 4)) * ex (3 * β * 1) + zi (sc (hc r 5)) * ex (3 * β * 3) + zi (sc (hc r 6)) * ex (3 * β * 5) + zi (sc (hc r 7)) * ex (3 * β * 7)
set_option maxRecDepth 100000 in
theorem wave_id {w : CW} {r : IntWave} (h : CWOK w r) {β : ℝ} (hs : Real.sin (3 * β) ≠ 0) :
    Sk r β / 2 ^ 21 * (Vk r β - 1) = -((4 * Real.sin (3 * β) : ℝ) : ℂ) * ((w.ck : ℂ) * gw (changed r.toCoef) β) := by
  rw [gw_changed h, WaveCoef.W_e _ hs, WaveCoef.E_half]
  set θ : ℝ := π * inner ℝ r.toCoef.k (e β) with hθ
  have hV : Vk r β = ex θ * ex θ := by
    unfold Vk
    rw [ex_mul, ex_mul, hθ, inner_k_e, show (r.toCoef.p : ℝ) = r.p from rfl, show (r.toCoef.q : ℝ) = r.q from rfl]
    congr 1
    ring
  have hE : ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I = ex θ := (ex_parts θ).symm
  have hV2 : ex θ * ex θ - 1 = 2 * Complex.I * ((Real.sin θ : ℝ) : ℂ) * ex θ := by
    have e1 : ex θ * ex (-θ) = 1 := by rw [ex_mul, add_neg_cancel, ex_zero]
    have e2 : ((Real.sin θ : ℝ) : ℂ) * (2 * Complex.I) = ex θ - ex (-θ) := by
      rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    linear_combination (-ex θ) * e2 + e1
  have hxy : ex (3 * β) * ex (-(3 * β)) = 1 := by rw [ex_mul, add_neg_cancel, ex_zero]
  have hc3 : ((Real.cos (3 * β) : ℝ) : ℂ) * 2 = ex (3 * β) + ex (-(3 * β)) := by
    rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hs3 : ((Real.sin (3 * β) : ℝ) : ℂ) * (2 * Complex.I) = ex (3 * β) - ex (-(3 * β)) := by
    rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hI := Complex.I_mul_I
  have cs : ∀ n : ℕ, ((Real.cos ((6 * (n + 1) : ℕ) * β) : ℝ) : ℂ) * 2 = ex (3 * β) ^ (2 * (n + 1)) + ex (-(3 * β)) ^ (2 * (n + 1)) ∧
      ((Real.sin ((6 * (n + 1) : ℕ) * β) : ℝ) : ℂ) * 2 = -Complex.I * (ex (3 * β) ^ (2 * (n + 1)) - ex (-(3 * β)) ^ (2 * (n + 1))) := by
    intro n
    have e1 : 3 * β * ((2 * (n + 1) : ℕ) : ℝ) = (6 * (n + 1) : ℕ) * β := by push_cast; ring
    have e2 : -(3 * β) * ((2 * (n + 1) : ℕ) : ℝ) = -((6 * (n + 1) : ℕ) * β) := by push_cast; ring
    rw [ex_pow, ex_pow, e1, e2, ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
    constructor
    · push_cast; ring
    · push_cast
      linear_combination (2 * Complex.sin (6 * (n + 1) * β)) * hI
  have hsC : ((Real.sin (3 * β) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hκ : ((Real.sin (3 * β) : ℝ) : ℂ) * r.toCoef.kappa β = 3 * coef20 r.c * ((Real.cos (3 * β) : ℝ) : ℂ) + ((Real.sin (3 * β) : ℝ) : ℂ) *
      ((coef20 (r.α.getD 0 (0, 0)) * ((Real.cos ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ) + coef20 (r.β.getD 0 (0, 0)) * ((Real.sin ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ)) +
        (coef20 (r.α.getD 1 (0, 0)) * ((Real.cos ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ) + coef20 (r.β.getD 1 (0, 0)) * ((Real.sin ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ)) +
        (coef20 (r.α.getD 2 (0, 0)) * ((Real.cos ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ) + coef20 (r.β.getD 2 (0, 0)) * ((Real.sin ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ))) := by
    unfold WaveCoef.kappa cot3
    rw [show r.toCoef.deg = 3 from h.1.1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_add]
    congr 1
    rw [show r.toCoef.c = coef20 r.c from rfl, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp
    push_cast
    ring
  have p : ∀ n : ℕ, ex (3 * β * n) = ex (3 * β) ^ n ∧ ex (3 * β * (-(n : ℝ))) = ex (-(3 * β)) ^ n := fun n =>
    ⟨(ex_pow _ _).symm, by rw [ex_pow]; congr 1; ring⟩
  have hS : Sk r β = (K2 : ℂ) * (zi (hc r 0) * ex (-(3 * β)) ^ 7 + zi (hc r 1) * ex (-(3 * β)) ^ 5 + zi (hc r 2) * ex (-(3 * β)) ^ 3 + zi (hc r 3) * ex (-(3 * β)) +
      zi (hc r 4) * ex (3 * β) + zi (hc r 5) * ex (3 * β) ^ 3 + zi (hc r 6) * ex (3 * β) ^ 5 + zi (hc r 7) * ex (3 * β) ^ 7) := by
    have p7 := p 7
    have p5 := p 5
    have p3 := p 3
    push_cast at p7 p5 p3
    unfold Sk
    rw [p7.1, p7.2, p5.1, p5.2, p3.1, p3.2, show 3 * β * (-1) = -(3 * β) by ring, mul_one]
    simp only [zi_sc]
    ring
  set A : ℕ → ℂ := fun j => zi (r.α.getD j (0, 0)) - Complex.I * zi (r.β.getD j (0, 0)) with hA
  set B : ℕ → ℂ := fun j => zi (r.α.getD j (0, 0)) + Complex.I * zi (r.β.getD j (0, 0)) with hB
  have q0 : zi (hc r 0) = -B 2 := by simp only [hc, zi, hB]; push_cast; linear_combination (-((r.β.getD 2 (0, 0)).2 : ℂ)) * hI * (-1)
  have q1 : zi (hc r 1) = B 2 - B 1 := by
    simp only [hc, zi, hB]; push_cast; linear_combination (((r.β.getD 1 (0, 0)).2 : ℂ) - ((r.β.getD 2 (0, 0)).2 : ℂ)) * hI
  have q2 : zi (hc r 2) = B 1 - B 0 := by
    simp only [hc, zi, hB]; push_cast; linear_combination (((r.β.getD 0 (0, 0)).2 : ℂ) - ((r.β.getD 1 (0, 0)).2 : ℂ)) * hI
  have q3 : zi (hc r 3) = 6 * Complex.I * zi r.c + B 0 := by
    simp only [hc, zi, hB]; push_cast; linear_combination (-((r.β.getD 0 (0, 0)).2 : ℂ) - 6 * (r.c.2 : ℂ)) * hI
  have q4 : zi (hc r 4) = 6 * Complex.I * zi r.c - A 0 := by
    simp only [hc, zi, hA]; push_cast; linear_combination (-((r.β.getD 0 (0, 0)).2 : ℂ) - 6 * (r.c.2 : ℂ)) * hI
  have q5 : zi (hc r 5) = A 0 - A 1 := by
    simp only [hc, zi, hA]; push_cast; linear_combination (((r.β.getD 0 (0, 0)).2 : ℂ) - ((r.β.getD 1 (0, 0)).2 : ℂ)) * hI
  have q6 : zi (hc r 6) = A 1 - A 2 := by
    simp only [hc, zi, hA]; push_cast; linear_combination (((r.β.getD 1 (0, 0)).2 : ℂ) - ((r.β.getD 2 (0, 0)).2 : ℂ)) * hI
  have q7 : zi (hc r 7) = A 2 := by simp only [hc, zi, hA]; push_cast; linear_combination (((r.β.getD 2 (0, 0)).2 : ℂ)) * hI
  rw [q0, q1, q2, q3, q4, q5, q6, q7, poly_id _ _ _ _ _ _ _ _ _ hxy] at hS
  have c0 := cs 0
  have c1 := cs 1
  have c2 := cs 2
  simp only [show 2 * (0 + 1) = 2 from rfl, show 2 * (1 + 1) = 4 from rfl, show 2 * (2 + 1) = 6 from rfl] at c0 c1 c2
  have hfin : Sk r β = (K2 : ℂ) * (2 ^ 21 * (2 * Complex.I) * (((Real.sin (3 * β) : ℝ) : ℂ) * r.toCoef.kappa β)) := by
    rw [hS, hκ]
    simp only [coef20_zi]
    rw [← hs3, ← hc3]
    generalize ((Real.cos ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ) = C0 at *
    generalize ((Real.cos ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ) = C1 at *
    generalize ((Real.cos ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ) = C2 at *
    generalize ((Real.sin ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ) = S0 at *
    generalize ((Real.sin ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ) = S1 at *
    generalize ((Real.sin ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ) = S2 at *
    simp only [hA, hB]
    generalize ex (3 * β) = x at *
    generalize ex (-(3 * β)) = y at *
    generalize ((Real.sin (3 * β) : ℝ) : ℂ) = s at *
    have k0 : (zi (r.α.getD 0 (0, 0)) - Complex.I * zi (r.β.getD 0 (0, 0))) * x ^ 2 + (zi (r.α.getD 0 (0, 0)) + Complex.I * zi (r.β.getD 0 (0, 0))) * y ^ 2 =
        2 * (zi (r.α.getD 0 (0, 0)) * C0 + zi (r.β.getD 0 (0, 0)) * S0) := by
      linear_combination (-zi (r.α.getD 0 (0, 0))) * c0.1 - zi (r.β.getD 0 (0, 0)) * c0.2
    have k1 : (zi (r.α.getD 1 (0, 0)) - Complex.I * zi (r.β.getD 1 (0, 0))) * x ^ 4 + (zi (r.α.getD 1 (0, 0)) + Complex.I * zi (r.β.getD 1 (0, 0))) * y ^ 4 =
        2 * (zi (r.α.getD 1 (0, 0)) * C1 + zi (r.β.getD 1 (0, 0)) * S1) := by
      linear_combination (-zi (r.α.getD 1 (0, 0))) * c1.1 - zi (r.β.getD 1 (0, 0)) * c1.2
    have k2 : (zi (r.α.getD 2 (0, 0)) - Complex.I * zi (r.β.getD 2 (0, 0))) * x ^ 6 + (zi (r.α.getD 2 (0, 0)) + Complex.I * zi (r.β.getD 2 (0, 0))) * y ^ 6 =
        2 * (zi (r.α.getD 2 (0, 0)) * C2 + zi (r.β.getD 2 (0, 0)) * S2) := by
      linear_combination (-zi (r.α.getD 2 (0, 0))) * c2.1 - zi (r.β.getD 2 (0, 0)) * c2.2
    rw [k0, k1, k2]
    ring
  rw [hfin, hV, hV2, hE]
  push_cast
  linear_combination (8 * (K2 : ℂ) * Complex.sin (3 * β) * r.toCoef.kappa β * Complex.sin θ * ex θ) * hI * (1 / 2)
set_option maxRecDepth 100000 in
def ja (r : IntWave) (a : ℕ) : ℤ := match a % 3 with
  | 0 => 2 * r.q - r.p
  | 1 => r.q - 2 * r.p
  | _ => -r.p - r.q
set_option maxRecDepth 100000 in
theorem row_id {w : CW} {r : IntWave} (h : CWOK w r) {a : ℕ} (ha : a < 6) :
    (w.ck : ℂ) * gw (changed r.toCoef) (π / 3 * a) = (if 3 ≤ a then -1 else 1) * (zi (sc (zc r (ja r a))) / 2 ^ 20 * ((π * √3 / 3 : ℝ) : ℂ)) := by
  have hs : Real.sin (3 * (π / 3 * a)) = 0 := by
    rw [show 3 * (π / 3 * (a : ℝ)) = (a : ℕ) * π by ring]
    exact Real.sin_nat_mul_pi a
  have hθ : Real.sin (π * inner ℝ r.toCoef.k (e (π / 3 * a))) = 0 := sin_pi_inner_row r.toCoef.k_mem hs
  have hsq := Real.sin_sq_add_cos_sq (π * inner ℝ r.toCoef.k (e (π / 3 * a)))
  rw [gw_changed h, WaveCoef.W_row _ hs, WaveCoef.E_half, hθ]
  rw [hθ] at hsq
  have hcc : ((Real.cos (π * inner ℝ r.toCoef.k (e (π / 3 * a))) : ℝ) : ℂ) * ((Real.cos (π * inner ℝ r.toCoef.k (e (π / 3 * a))) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    norm_cast
    nlinarith
  have hJ : inner ℝ r.toCoef.k (J (e (π / 3 * a))) = (if 3 ≤ a then -1 else 1) * ((ja r a : ℝ) * (√3 / 3)) := by
    rw [inner_k_Je, show (r.toCoef.p : ℝ) = r.p from rfl, show (r.toCoef.q : ℝ) = r.q from rfl]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h0 : √3 ≠ 0 := by positivity
    have hd : ∀ x : ℝ, x / √3 = x * (√3 / 3) := fun x => by
      rw [div_eq_iff h0]
      linear_combination (-x / 3) * h3
    rw [hd]
    have t1 : Real.cos (π / 3 * 2) = -(1 / 2) := by rw [show π / 3 * 2 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have t2 : Real.sin (π / 3 * 2) = √3 / 2 := by rw [show π / 3 * 2 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    interval_cases a
    · simp [ja]
    · simp [ja, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    · simp only [Nat.cast_ofNat, t1, t2]
      simp [ja]
      ring
    · have e : π / 3 * ((3 : ℕ) : ℝ) = π := by push_cast; ring
      rw [e, Real.cos_pi, Real.sin_pi]
      simp [ja]
    · have e : π / 3 * ((4 : ℕ) : ℝ) = π / 3 + π := by push_cast; ring
      rw [e, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      simp [ja]
      ring
    · have e : π / 3 * ((5 : ℕ) : ℝ) = π / 3 * 2 + π := by push_cast; ring
      rw [e, Real.cos_add_pi, Real.sin_add_pi, t1, t2]
      simp [ja]
      ring
  rw [hJ, show r.toCoef.c = coef20 r.c from rfl, coef20_zi, zi_sc]
  have hz : zi (zc r (ja r a)) = zi r.c * ((ja r a : ℤ) : ℂ) := by unfold zi zc; push_cast; ring
  rw [hz]
  push_cast at hcc ⊢
  generalize Complex.cos (π * ((inner ℝ r.toCoef.k (e (π / 3 * a)) : ℝ) : ℂ)) = X at *
  split
  · push_cast
    linear_combination (-(K2 : ℂ) * (zi r.c / 2 ^ 20) * π * (ja r a : ℂ) * ((√3 : ℝ) : ℂ) / 3) * hcc
  · push_cast
    linear_combination ((K2 : ℂ) * (zi r.c / 2 ^ 20) * π * (ja r a : ℂ) * ((√3 : ℝ) : ℂ) / 3) * hcc
set_option maxRecDepth 100000 in
theorem core {S S0 V V0 W D G : ℂ} {s c η T : ℝ} (hc : 0 < c) (hS0 : ‖S0‖ ≤ c / 2) (hS : ‖S - S0‖ ≤ c * (10000 * u100)) (hV0 : ‖V0‖ ≤ 1)
    (hV : ‖V - V0‖ ≤ 300000 * u100) (hW : ‖W - ((4 * s : ℝ) : ℂ)‖ ≤ 9000 * u100) (hG : ‖G‖ ≤ 3 / 10)
    (hid : S0 * (V0 - 1) = -((4 * s : ℝ) : ℂ) * ((c : ℂ) * G)) (hs : 1 / 2 ^ 14 ≤ |s|) (hη0 : 1 / 2 ^ 62 ≤ η) (hη1 : η ≤ 1) (hT : T ≤ 3 * |s| + 4000 * u100)
    (h1 : |(S * (V - 1) + W * ((c : ℂ) * D)).re| ≤ c * T * η) (h2 : |(S * (V - 1) + W * ((c : ℂ) * D)).im| ≤ c * T * η) :
    |(D - G).re| ≤ η ∧ |(D - G).im| ≤ η := by
  have hu := u100_pos
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη0
  set R := S * (V - 1) + W * ((c : ℂ) * D) with hR
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hE : R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G)) = (S - S0) * (V - 1) + S0 * (V - V0) + (W - ((4 * s : ℝ) : ℂ)) * ((c : ℂ) * D) := by
    rw [hR]
    linear_combination hid
  have hsm : 300000 * u100 ≤ 1 := by unfold u100; norm_num
  have hV1 : ‖V - 1‖ ≤ 3 := by
    have : V - 1 = (V - V0) + V0 - 1 := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (V - V0) V0
    rw [norm_one]
    linarith
  have e1 : ‖(S - S0) * (V - 1)‖ ≤ c * (30000 * u100) := by
    rw [norm_mul]
    calc _ ≤ c * (10000 * u100) * 3 := mul_le_mul hS hV1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : ‖S0 * (V - V0)‖ ≤ c * (150000 * u100) := by
    rw [norm_mul]
    calc _ ≤ c / 2 * (300000 * u100) := mul_le_mul hS0 hV (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e3 : ‖(W - ((4 * s : ℝ) : ℂ)) * ((c : ℂ) * D)‖ ≤ c * (9000 * u100 * ‖D‖) := by
    rw [norm_mul, norm_mul, hcn]
    calc _ ≤ 9000 * u100 * (c * ‖D‖) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ = _ := by ring
  have hEn : ‖R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ ≤ c * (180000 * u100 + 9000 * u100 * ‖D‖) := by
    rw [hE]
    refine norm_add₃_le.trans ?_
    linarith
  have hR2 : ‖R‖ ≤ 2 * (c * T * η) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith
  have hn4 : ‖((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ = c * (4 * |s| * ‖D - G‖) := by
    rw [norm_mul, norm_mul, hcn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  have hs0 : 0 < |s| := lt_of_lt_of_le (by positivity) hs
  have hT0 : T * η ≤ 3 * |s| + 4000 * u100 := by
    have hp : 0 ≤ 3 * |s| + 4000 * u100 := by positivity
    calc T * η ≤ (3 * |s| + 4000 * u100) * η := mul_le_mul_of_nonneg_right hT hη.le
      _ ≤ (3 * |s| + 4000 * u100) * 1 := mul_le_mul_of_nonneg_left hη1 hp
      _ = _ := mul_one _
  have hDn : ‖D‖ ≤ ‖D - G‖ + 3 / 10 := by
    have : D = (D - G) + G := by ring
    calc ‖D‖ = ‖(D - G) + G‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hx : 4 * |s| * ‖D - G‖ ≤ 2 * (T * η) + (180000 * u100 + 9000 * u100 * ‖D‖) := by
    have h5 : ‖((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ ≤ ‖R‖ + ‖R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ := by
      have := norm_sub_le R (R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G)))
      rwa [sub_sub_cancel] at this
    rw [hn4] at h5
    refine le_of_mul_le_mul_left (a := c) ?_ hc
    linarith
  have hus : 1000000 * u100 ≤ |s| := le_trans (by unfold u100; norm_num) hs
  have hx2 : ‖D - G‖ ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have h6 : 9000 * u100 * ‖D‖ ≤ 9000 * u100 * (‖D - G‖ + 3 / 10) := mul_le_mul_of_nonneg_left hDn (by positivity)
    have h7 : 1000000 * u100 * ‖D - G‖ ≤ |s| * ‖D - G‖ := mul_le_mul_of_nonneg_right hus (norm_nonneg _)
    have h8 : |s| * 2 ≤ |s| * ‖D - G‖ := mul_le_mul_of_nonneg_left hcon.le hs0.le
    have h9 : u100 * 2 ≤ u100 * ‖D - G‖ := mul_le_mul_of_nonneg_left hcon.le hu.le
    linarith
  have hD3 : ‖D‖ ≤ 23 / 10 := by linarith
  have hEn2 : ‖R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ ≤ c * (201000 * u100) := by
    refine hEn.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    have := mul_le_mul_of_nonneg_left hD3 (by positivity : 0 ≤ 9000 * u100)
    linarith
  have hslack : 3 * |s| * η + 4000 * u100 * η + 201000 * u100 ≤ 4 * |s| * η := by
    have k1 : 1 / 2 ^ 14 * (1 / 2 ^ 62) ≤ |s| * η := mul_le_mul hs hη0 (by positivity) (abs_nonneg _)
    have k2 : 4000 * u100 * η ≤ 4000 * u100 * 1 := mul_le_mul_of_nonneg_left hη1 (by positivity)
    have k3 : 205000 * u100 ≤ 1 / 2 ^ 14 * (1 / 2 ^ 62) := by unfold u100; norm_num
    linarith
  have hTη : T * η ≤ 3 * |s| * η + 4000 * u100 * η := by
    calc T * η ≤ (3 * |s| + 4000 * u100) * η := mul_le_mul_of_nonneg_right hT hη.le
      _ = _ := by ring
  have part : ∀ a b : ℝ, |a| ≤ c * T * η → |a - 4 * s * (c * b)| ≤ c * (201000 * u100) → |b| ≤ η := by
    intro a b ha hb
    have h5 : |4 * s * (c * b)| ≤ |a| + |a - 4 * s * (c * b)| := by
      have := abs_sub a (a - 4 * s * (c * b))
      rwa [sub_sub_cancel] at this
    have h6 : |4 * s * (c * b)| = c * (4 * |s| * |b|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    rw [h6] at h5
    have h7 : 4 * |s| * |b| ≤ T * η + 201000 * u100 := by
      refine le_of_mul_le_mul_left (a := c) ?_ hc
      linarith
    refine le_of_mul_le_mul_left (a := 4 * |s|) ?_ (by positivity)
    linarith
  constructor
  · refine part R.re _ h1 ?_
    have := (Complex.abs_re_le_norm _).trans hEn2
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at this
    exact this
  · refine part R.im _ h2 ?_
    have := (Complex.abs_im_le_norm _).trans hEn2
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at this
    exact this
end
end E99Hoop.PairCert.CT
end

section -- E99Hoop.Slim.S04.LevelDef
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
def Bs (R A : ℝ) : ℝ := if R < 1 then Real.arccos (R * Real.sin A) else π / 2 - A
def Gs (ws : List WaveCoef) (O : R2d) (R u v : ℝ) : ℝ :=
  sideVal ws (O + (R * Real.cos ((v - u) / 2)) • e ((u + v) / 2)) ((u + v) / 2 + π / 2) (Bs R ((v - u) / 2)) - R ^ 2 / 2 * Real.sin (v - u) + √3 / 12
def fL (ws : List WaveCoef) (O : R2d) (α t x y : ℝ) : ℝ :=
  Gs ws O (circR α) t (t + 2 * α + y) + Gs ws O (circR α) (t + 2 * α + y) (t - 2 * α - x + 2 * π) + Gs ws O (circR α) (t - 2 * α - x) t
def fI (ws : List WaveCoef) (O : R2d) (α ω₀ : ℝ) (n g : ℕ) (t j k : ℤ) : ℝ :=
  fL ws O α (ω₀ + 2 * π / (n : ℝ) * (t : ℝ)) (2 * ang g * (j : ℝ)) (2 * ang g * (k : ℝ))
structure Row where
  D : ℕ
  l : List (ℤ × ℤ)
def Row.app (r : Row) (f : ℤ → ℝ) : ℝ := (r.l.map fun p : ℤ × ℤ => (p.2 : ℝ) * f p.1).sum / (r.D : ℝ)
def Row.raw (i : ℤ) : Row := ⟨1, [(i, 1)]⟩
def Row.ctl (i : ℤ) : Row := ⟨6, [(i - 1, -1), (i, 8), (i + 1, -1)]⟩
def Row.clamp : Row := ⟨18, [(0, 7), (1, 18), (2, -9), (3, 2)]⟩
def testVal (ws : List WaveCoef) (O : R2d) (α ω₀ : ℝ) (n g : ℕ) (ρ σ : Row) (t : ℤ) : ℝ :=
  (Row.ctl t).app fun t' : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ => fI ws O α ω₀ n g t' j k
def TestsAt (ws : List WaveCoef) (O : R2d) (α ω₀ : ℝ) (n g : ℕ) (L : List (Row × Row)) (m : ℝ) : Prop :=
  ∀ q ∈ L, ∀ t : ℤ, testVal ws O α ω₀ n g q.1 q.2 t ≤ -m
def gridN (N x y : ℕ) : R2d := ((x : ℝ) / (N : ℝ)) • e 0 + ((y : ℝ) / (N : ℝ)) • e (π / 3)
def LevelTests (ws : List WaveCoef) (N a n g : ℕ) (L : List (Row × Row)) (m : ℝ) : Prop :=
  ∃ ω₀ : ℝ, ∀ x y : ℕ, x < N → y < N → TestsAt ws (gridN N x y) (π / 6 + ang a) ω₀ n g L m
def rowsR (j₀ j₁ : ℕ) : List Row :=
  (if j₀ = 0 then [.raw 0, .clamp] else if j₀ = 1 then [.clamp] else []) ++
    (List.range (j₁ + 3 - max 1 (j₀ - 1))).map fun i : ℕ => .ctl ((max 1 (j₀ - 1) + i : ℕ) : ℤ)
def rowsT2 : List Row := [.raw 0, ⟨9, [(0, -2), (1, 18), (2, -9), (3, 2)]⟩, ⟨9, [(0, -1), (1, 6), (2, 6), (3, -2)]⟩, .raw 2]
def rowsT3 : List Row := [.raw 0, ⟨6, [(0, -5), (1, 18), (2, -9), (3, 2)]⟩, ⟨6, [(0, 2), (1, -9), (2, 18), (3, -5)]⟩, .raw 3]
structure Pan where
  a : ℕ
  n : ℕ
  g : ℕ
  kind : ℕ
  j₀ : ℕ
  j₁ : ℕ
  k₀ : ℕ
  k₁ : ℕ
  m : ℕ
def Pan.rx (p : Pan) : List Row := if p.kind = 0 then rowsR p.j₀ p.j₁ else if p.kind = 1 then rowsT2 else [.raw (p.j₀ : ℤ)]
def Pan.ry (p : Pan) : List Row := if p.kind = 0 then rowsR p.k₀ p.k₁ else if p.kind = 1 then rowsT3 else [.raw (p.k₀ : ℤ)]
def Pan.L (p : Pan) : List (Row × Row) := p.rx.flatMap fun ρ : Row => p.ry.map fun σ : Row => (ρ, σ)
def Pan.Holds (p : Pan) (ws : List WaveCoef) (N : ℕ) : Prop := LevelTests ws N p.a p.n p.g p.L ((p.m : ℝ) / 2 ^ 60)
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S02.PBase
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
theorem b_quot (A S D : ℕ) : |(((A - S) * S / D : ℕ) : ℝ) - (((S - A) * S / D : ℕ) : ℝ) - ((A : ℝ) - (S : ℕ)) * (S : ℕ) / (D : ℕ)| ≤ 1 := by
  have f : ∀ m : ℕ, ((m / D : ℕ) : ℝ) ≤ (m : ℝ) / D ∧ (m : ℝ) / D < ((m / D : ℕ) : ℝ) + 1 := fun m => by
    have e : ((m / D : ℕ) : ℝ) = (⌊(m : ℝ) / D⌋₊ : ℝ) := by rw [Nat.floor_div_eq_div]
    rw [e]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rcases le_total A S with g | g
  · have z := f ((S - A) * S)
    rw [Nat.cast_mul, Nat.cast_sub g] at z
    rw [Nat.sub_eq_zero_of_le g, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, show ((A : ℝ) - S) * S / D = -(((S : ℝ) - A) * S / D) by ring, abs_le]
    constructor <;> linarith [z.1, z.2]
  · have z := f ((A - S) * S)
    rw [Nat.cast_mul, Nat.cast_sub g] at z
    rw [Nat.sub_eq_zero_of_le g, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, abs_le]
    constructor <;> linarith [z.1, z.2]
theorem b_cot {A B s L : ℕ} {c n : ℝ} (hcn : c ^ 2 + n ^ 2 = 1) (hA : |(A : ℝ) - 2 ^ s - 2 ^ s * c| ≤ 501 / 1000) (hB : |(B : ℝ) - 2 ^ s - 2 ^ s * n| ≤ 501 / 1000)
    (hn : n = 0 ∨ 1 ≤ n * 2 ^ L) (hs : 2 * L + 24 ≤ s) :
    |(((A - 2 ^ s) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) - (((2 ^ s - A) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) - 2 ^ s * (c / n)| ≤ 2 * 4 ^ L ∧
      |(((A - 2 ^ s) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) - (((2 ^ s - A) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ)| ≤ 2 ^ (s + L + 1) := by
  have hT : (2 : ℝ) ^ 24 * (2 ^ L) ^ 2 ≤ 2 ^ s := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have L1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have S0 : (0 : ℝ) < 2 ^ s := by positivity
  have q := b_quot A (2 ^ s) (B - 2 ^ s)
  rw [show (4 : ℝ) ^ L = (2 ^ L) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, show (2 : ℝ) ^ (s + L + 1) = 2 * (2 ^ s * 2 ^ L) by rw [pow_succ, pow_add]; ring]
  rcases hn with h0 | h1
  · have hB' : B ≤ 2 ^ s := by
      by_contra hc
      have h2 : (2 : ℝ) ^ s + 1 ≤ B := by exact_mod_cast Nat.succ_le_of_lt (not_le.1 hc)
      rw [h0, mul_zero, sub_zero] at hB
      linarith [(abs_le.1 hB).2]
    rw [Nat.sub_eq_zero_of_le hB', Nat.div_zero, Nat.div_zero, h0, div_zero, Nat.cast_zero, sub_zero, mul_zero, sub_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  have L0 : (0 : ℝ) < 2 ^ L := by positivity
  have n0 : 0 < n := by
    by_contra hc
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) L0.le]
  have D1 := (abs_le.1 hB).1
  have v3 : (2 : ℝ) ^ s ≤ 2 ^ s * (n * 2 ^ L) := le_mul_of_one_le_right S0.le h1
  have Sn : (2 : ℝ) ^ 24 * 2 ^ L ≤ 2 ^ s * n := le_of_mul_le_mul_right (by linarith) L0
  have hB' : 2 ^ s < B := by exact_mod_cast (by linarith : (2 : ℝ) ^ s < B)
  rw [Nat.cast_sub hB'.le, Nat.cast_pow, Nat.cast_ofNat] at q
  generalize (((A - 2 ^ s) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) = q1 at q ⊢
  generalize (((2 ^ s - A) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) = q2 at q ⊢
  generalize (2 : ℝ) ^ s = S at *
  generalize (2 : ℝ) ^ L = Λ at *
  have D0 : 0 < (B : ℝ) - S := by linarith
  have ST : 2 ^ 24 * Λ ≤ S := by nlinarith
  have c1 : |c| ≤ 1 := by nlinarith [sq_abs c, sq_nonneg n, abs_nonneg c]
  have t1 : |((A : ℝ) - S) * S / (B - S) - S * (c / n)| ≤ 76 / 100 * Λ ^ 2 := by
    have u : |((A : ℝ) - S - S * c) * n - c * (B - S - S * n)| ≤ 501 / 1000 * (3 / 2) := by
      have u1 : |c| + n ≤ 3 / 2 := by nlinarith [sq_abs c, sq_nonneg (|c| - n)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos n0]
      nlinarith [mul_le_mul_of_nonneg_right hA n0.le, mul_le_mul_of_nonneg_left hB (abs_nonneg c)]
    have v1 : Λ * (B - S) ≤ Λ * (B - S) * (n * Λ) := le_mul_of_one_le_right (by positivity) h1
    have v2 : Λ * (S * n - 501 / 1000) ≤ Λ * (B - S) := mul_le_mul_of_nonneg_left (by linarith) L0.le
    rw [show ((A : ℝ) - S) * S / (B - S) - S * (c / n) = S * ((A - S - S * c) * n - c * (B - S - S * n)) / ((B - S) * n) by field_simp; ring, abs_div,
      abs_of_pos (mul_pos D0 n0), div_le_iff₀ (mul_pos D0 n0), abs_mul, abs_of_pos S0]
    linarith [mul_le_mul_of_nonneg_left u S0.le]
  have t2 : |S * (c / n)| ≤ S * Λ := by
    rw [abs_mul, abs_of_pos S0, abs_div, abs_of_pos n0]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ n0).2 (by linarith)) S0.le
  have t3 : |q1 - q2 - S * (c / n)| ≤ 2 * Λ ^ 2 := by
    have := abs_sub_le (q1 - q2) (((A : ℝ) - S) * S / (B - S)) (S * (c / n))
    nlinarith
  refine ⟨t3, ?_⟩
  have := abs_add_le (q1 - q2 - S * (c / n)) (S * (c / n))
  rw [sub_add_cancel] at this
  nlinarith [mul_le_mul_of_nonneg_right ST L0.le]
theorem b_sin {L x : ℕ} (hx : x < 2 * 2 ^ L) : Real.sin (3 * (2 * π * x / (12 * 2 ^ L : ℕ))) = 0 ∨ 1 ≤ Real.sin (3 * (2 * π * x / (12 * 2 ^ L : ℕ))) * 2 ^ L := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · left; simp [h0]
  right
  have hx' : (x : ℝ) + 1 ≤ 2 * 2 ^ L := by exact_mod_cast hx
  have h0' : (1 : ℝ) ≤ x := by exact_mod_cast h0
  have L0 : (0 : ℝ) < 2 ^ L := by positivity
  push_cast
  generalize (2 : ℝ) ^ L = Λ at *
  have key : ∀ t : ℝ, 1 ≤ t → t ≤ Λ → 1 ≤ Real.sin (π * t / (2 * Λ)) * Λ := fun t h1 h2 => by
    have h3 := Real.mul_le_sin (x := π * t / (2 * Λ)) (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos])
    have e : 2 / π * (π * t / (2 * Λ)) * Λ = t := by field_simp
    linarith [mul_le_mul_of_nonneg_right h3 L0.le]
  have e : 3 * (2 * π * (x : ℝ) / (12 * Λ)) = π * x / (2 * Λ) := by field_simp; ring
  rw [e]
  rcases le_total (x : ℝ) Λ with h | h
  · exact key x h0' h
  · rw [← Real.sin_pi_sub, show π - π * x / (2 * Λ) = π * (2 * Λ - x) / (2 * Λ) by field_simp]
    exact key _ (by linarith) (by linarith)
theorem b_beq : ∀ x : ℕ, Nat.beq x x = true
  | 0 => rfl
  | x + 1 => b_beq x
theorem b_dig {Q : Par} {k : CP} (h : GoodF Q k) (q x : ℕ) {t : ℝ} (ht : (q : ℝ) = t) :
    (|((digN k.F0 (coR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ)| ≤ (Nat.pow 2 k.s : ℕ) ∧
      |((((digN k.F0 (coR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ) : ℤ) : ℝ) - 2 ^ k.s * Real.cos (t * (2 * π * x / Q.nn))| ≤ 501 / 1000) ∧
    (|((digN k.F0 (siR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ)| ≤ (Nat.pow 2 k.s : ℕ) ∧
      |((((digN k.F0 (siR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ) : ℤ) : ℝ) - 2 ^ k.s * Real.sin (t * (2 * π * x / Q.nn))| ≤ 501 / 1000) := by
  have hF := h.F0
  have hS : Nat.pow 2 k.s ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) h.s_hi
  have hJ : Q.L ≤ 62 := h.L_hi.trans (by norm_num)
  obtain ⟨fc, fs, p1, p2, p3, p4⟩ := circle_spec (F := k.F0) (S := Nat.pow 2 k.s) (J := Q.L) (b := k.b0) (m := k.m0) (s := siR Q k) (c := coR Q k) (by omega) hJ h.b_lo h.b_hi h.b hS (by
    have t : ∀ x y : ℕ, andB (Nat.beq x x) (Nat.beq y y) = true := fun x y => by rw [b_beq, b_beq]; rfl
    exact t _ _)
  have p5 := p4 (501 / 1000) fun j hj => by
    have := parts_of_norm (pt_err (b := k.b0) hJ h.b_lo h.b_hi hj)
    exact ⟨(rnd_near this.1 hS).trans (by norm_num), (rnd_near this.2 hS).trans (by norm_num)⟩
  have b2 : 2 * ((Nat.pow 2 k.s : ℕ) : ℤ) < 2 ^ k.F0 := by
    have : 2 * 2 ^ k.s < 2 ^ k.F0 := by rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hy : Nat.mod (Nat.mul q x) Q.nn < 12 * 2 ^ Q.L := Nat.mod_lt _ h.good.nn_pos
  have hd : (q : ℝ) * x = Q.nn * ((q * x / Q.nn : ℕ) : ℝ) + ((Nat.mod (Nat.mul q x) Q.nn : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod (q * x) Q.nn).symm
  generalize Nat.mod (Nat.mul q x) Q.nn = y at *
  have n0 : (Q.nn : ℝ) ≠ 0 := by exact_mod_cast h.good.nn_pos.ne'
  have ang : t * (2 * π * x / Q.nn) = 2 * π * y / Q.nn + ((q * x / Q.nn : ℕ) : ℝ) * (2 * π) := by
    rw [← ht]
    field_simp
    linear_combination hd
  have eS : ((Nat.pow 2 k.s : ℕ) : ℝ) = 2 ^ k.s := Nat.cast_pow 2 k.s
  have p6 := p5 y hy
  rw [eS] at p6
  rw [ang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    dig_spec p1 (fun i _ => by have := (abs_le.1 (p3 i).1).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).1).2; linarith) hy,
    dig_spec p2 (fun i _ => by have := (abs_le.1 (p3 i).2).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).2).2; linarith) hy, add_sub_cancel_right, add_sub_cancel_right]
  exact ⟨⟨(p3 y).1, p6.1⟩, (p3 y).2, p6.2⟩
theorem b_entry {Q : Par} {k : CP} (h : GoodF Q k) {x m : ℕ} (hx : x < 2 * 2 ^ Q.L) (hm : m < 7) :
    |(((baseD k (coR Q k) (siR Q k) Q.nn x).getD m 0 : ℕ) : ℤ) - ((biases k).getD m 0 : ℕ)| ≤ ((biases k).getD m 0 : ℕ) ∧
      |(((((baseD k (coR Q k) (siR Q k) Q.nn x).getD m 0 : ℕ) : ℤ) - ((biases k).getD m 0 : ℕ) : ℤ) : ℝ) - 2 ^ k.s * bv (2 * π * x / Q.nn) m| ≤ if m = 0 then 2 * 4 ^ Q.L else 1 := by
  have w : ∀ {z : ℝ}, z ≤ 501 / 1000 → z ≤ 1 := fun h => h.trans (by norm_num)
  have g6 := b_dig h 6 x (t := 6) (by norm_num)
  have g12 := b_dig h 12 x (t := 12) (by norm_num)
  have g18 := b_dig h 18 x (t := 18) (by norm_num)
  interval_cases m
  · rw [if_pos rfl]
    obtain ⟨⟨-, a⟩, -, b⟩ := b_dig h 3 x (t := 3) (by norm_num)
    show |((cotD k (coR Q k) (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) : ℕ) : ℤ) - ((2 ^ k.bc : ℕ) : ℤ)| ≤ ((2 ^ k.bc : ℕ) : ℤ) ∧
      |((((cotD k (coR Q k) (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) : ℕ) : ℤ) - ((2 ^ k.bc : ℕ) : ℤ) : ℤ) : ℝ) -
        2 ^ k.s * (Real.cos (3 * (2 * π * x / Q.nn)) / Real.sin (3 * (2 * π * x / Q.nn)))| ≤ 2 * 4 ^ Q.L
    have e : ∀ y, cotD k (coR Q k) (siR Q k) y = 2 ^ k.bc + (digN k.F0 (coR Q k) y - 2 ^ k.s) * 2 ^ k.s / (digN k.F0 (siR Q k) y - 2 ^ k.s) -
        (2 ^ k.s - digN k.F0 (coR Q k) y) * 2 ^ k.s / (digN k.F0 (siR Q k) y - 2 ^ k.s) := fun y => by
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
      rfl
    have eS : ((Nat.pow 2 k.s : ℕ) : ℝ) = 2 ^ k.s := Nat.cast_pow 2 k.s
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, eS] at a b
    rw [e]
    obtain ⟨c1, c2⟩ := b_cot (Real.cos_sq_add_sin_sq _) a b (b_sin hx) (by have := h.h6; have := h.sm_lo; omega)
    rw [← h.bc] at c2
    generalize (digN k.F0 (coR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) - 2 ^ k.s) * 2 ^ k.s / (digN k.F0 (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) - 2 ^ k.s) = q1 at c1 c2 ⊢
    generalize (2 ^ k.s - digN k.F0 (coR Q k) (Nat.mod (Nat.mul 3 x) Q.nn)) * 2 ^ k.s / (digN k.F0 (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) - 2 ^ k.s) = q2 at c1 c2 ⊢
    have le : q2 ≤ 2 ^ k.bc + q1 := by exact_mod_cast (by linarith [(abs_le.1 c2).1] : (q2 : ℝ) ≤ 2 ^ k.bc + q1)
    rw [show ((2 ^ k.bc + q1 - q2 : ℕ) : ℤ) - ((2 ^ k.bc : ℕ) : ℤ) = q1 - q2 by rw [Nat.cast_sub le, Nat.cast_add]; ring]
    exact ⟨by exact_mod_cast c2, by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact c1⟩
  all_goals rw [if_neg (by norm_num)]
  · exact ⟨g6.1.1, w g6.1.2⟩
  · exact ⟨g6.2.1, w g6.2.2⟩
  · exact ⟨g12.1.1, w g12.1.2⟩
  · exact ⟨g12.2.1, w g12.2.2⟩
  · exact ⟨g18.1.1, w g18.1.2⟩
  · exact ⟨g18.2.1, w g18.2.2⟩
theorem base_spec {Q : Par} {k : CP} (h : GoodF Q k) {r : ℕ} (hr : r < Q.mm) :
    (baseQ Q k r).length = 7 ∧ ∃ d : ℕ → ℕ → ℤ, ∀ m < 7,
      IsPack Q.F (Q.n / 6) ((baseQ Q k r).getD m ⟨0, 0⟩).re (fun i => ((biases k).getD m 0 : ℕ) + d m i) ∧
        IsPack Q.F (Q.n / 6) ((baseQ Q k r).getD m ⟨0, 0⟩).im (fun i => ((biases k).getD m 0 : ℕ) - d m i) ∧
          ∀ i < Q.n / 6, |d m i| ≤ ((biases k).getD m 0 : ℕ) ∧ |(d m i : ℝ) - 2 ^ k.s * bv (nodeB Q r i) m| ≤ if m = 0 then 2 * 4 ^ Q.L else 1 := by
  refine ⟨by unfold baseQ baseR; beta_reduce; rw [zipL_eq, List.length_zipWith, len_iota]; rfl,
    fun m i => (((baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0 : ℕ) : ℤ) - ((biases k).getD m 0 : ℕ), fun m hm => ?_⟩
  have hx : ∀ i < Q.n / 6, r + Q.mm * i < 2 * 2 ^ Q.L := fun i hi => by
    have e1 : 12 * 2 ^ Q.L = Q.mm * (6 * (Q.n / 6)) := by rw [Nat.mul_div_cancel' h.six]; exact h.good.nn_eq
    have e2 := Nat.mul_le_mul_left Q.mm (Nat.succ_le_of_lt hi)
    rw [Nat.mul_left_comm] at e1
    rw [Nat.mul_succ] at e2
    omega
  have en := fun i hi => b_entry h (hx i hi) hm
  have e : (baseQ Q k r).getD m ⟨0, 0⟩ = ⟨catL Q.F (mapL (fun i => (baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0) (iota 0 (Q.n / 6))),
      2 * (biases k).getD m 0 * rep Q.F (Q.n / 6) - catL Q.F (mapL (fun i => (baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0) (iota 0 (Q.n / 6)))⟩ := by
    unfold baseQ baseR
    beta_reduce
    rw [zipL_eq, getD_zip' _ _ (biases k) m 0 0 _ (by rw [len_iota]; exact hm) hm, getD_iota _ _ _ hm]
    simp only [mapL_eq, List.map_map, nthL_eq]
    rfl
  have p := catL_iota Q.F (Q.n / 6) (fun i => (baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0)
  rw [e]
  refine ⟨p.congr fun i _ => by ring, ((const_pack h.good.F_pos _ (2 * (biases k).getD m 0)).sub p fun i hi => ?_).congr fun i _ => by push_cast; ring, en⟩
  have := (abs_le.1 (en i hi).1).2
  push_cast
  linarith
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S02.PJoin
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
theorem j_compress {F c W x : ℕ} {f : ℕ → ℤ} (hc : 0 < c) (h : IsPack W c x f) (h0 : ∀ i < c, 0 ≤ f i) (h1 : ∀ i < c, f i + 1 < 2 ^ F) (hW : F * (c + 1) ≤ W) :
    IsPack F c (x % (2 ^ (W - F) - 1)) f := by
  rw [mul_add, mul_one] at hW
  obtain ⟨M, rfl⟩ : ∃ M, W = M + F := ⟨W - F, by omega⟩
  rw [Nat.add_sub_cancel]
  have hM : ∑ i ∈ Finset.range c, (f i).toNat * 2 ^ (F * i) < 2 ^ M - 1 := by
    have a := natsum_lt (w := F) (fun i => (f i).toNat + 1) c fun i hi => by
      have := IsPack.toNat_lt (h1 i hi); have := h0 i hi; show (f i).toNat + 1 < 2 ^ F; omega
    have b : 2 ^ (F * 0) ≤ ∑ i ∈ Finset.range c, 2 ^ (F * i) :=
      Finset.single_le_sum (f := fun i => 2 ^ (F * i)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hc)
    have d : 2 ^ (F * c) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [add_mul, one_mul, Finset.sum_add_distrib] at a
    rw [mul_zero, pow_zero] at b
    omega
  have hone : 2 ^ M ≡ 1 [MOD 2 ^ M - 1] := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
  have hmod : x ≡ ∑ i ∈ Finset.range c, (f i).toNat * 2 ^ (F * i) [MOD 2 ^ M - 1] := by
    rw [h.nat_form h0]
    refine Nat.ModEq.sum fun i _ => Nat.ModEq.mul_left _ ?_
    rw [add_mul, pow_add, pow_mul]
    simpa using (hone.pow i).mul_right (2 ^ (F * i))
  rw [show x % (2 ^ M - 1) = _ from hmod, Nat.mod_eq_of_lt hM]
  exact (natsum_pack F c _).congr fun i hi => Int.toNat_of_nonneg (h0 i hi)
theorem j_dig {Q : Par} {k : CP} (h : GoodF Q k) {x : ℤ} (hx : 16 * |x| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se)) :
    0 ≤ (x + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX ∧ (x + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX + 1 < 2 ^ k.F := by
  have hA := h.good.sX_add
  have hB := h.good.smse
  have hX : (0 : ℤ) < 2 ^ Q.sX := by positivity
  have h1 : (1 : ℤ) ≤ 2 ^ Q.sx := one_le_pow₀ (by norm_num)
  have e := pow_pred (k := Q.sX) (by have := h.good.sX_lo; omega)
  have r := round_abs x _ (show (0 : ℤ) < 2 ^ (Q.sX - 1) by positivity)
  rw [← e] at r
  have eX : (2 : ℤ) ^ Q.sX * 2 ^ Q.sx = 2 * (2 ^ Q.sm * 2 ^ Q.se) := by rw [← pow_add, hA, pow_succ, pow_add]; ring
  have q := mul_le_mul_of_nonneg_left h1 hX.le
  have hD : |(x + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX| ≤ 4 * 2 ^ Q.sx := le_of_mul_le_mul_right (by linarith) hX
  have hb : (Q.bX : ℤ) = 2 ^ (Q.F - 2 - Q.sX) := by unfold Par.bX; push_cast; rfl
  have b1 : (2 : ℤ) ^ (Q.sx + 3) ≤ 2 ^ (Q.F - 2 - Q.sX) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b2 : (2 : ℤ) ^ (Q.F - 2 - Q.sX) ≤ 2 ^ (Q.sx + 4) := pow_le_pow_right₀ (by norm_num) h.good.bx_hi
  have b3 : (2 : ℤ) ^ (Q.sx + 5) ≤ 2 ^ k.F := pow_le_pow_right₀ (by norm_num) h.h9
  rw [pow_add] at b1 b2 b3
  have := abs_le.1 hD
  rw [hb]
  constructor <;> linarith
theorem j_join {Q : Par} {k : CP} (h : GoodF Q k) {l : List ℕ} {x : ℕ → ℤ} (hl : l.length = Q.nc)
    (hx : ∀ z < Q.nc, IsPack (48 * Q.F) Q.c (l.getD z 0) (fun t => (x (Q.c * z + t) + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) ∧
      ∀ t < Q.c, 16 * |x (Q.c * z + t)| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se)) :
    IsPack k.F Q.n (join Q k l) (fun j => (x j + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) := by
  have a := catL_pack (w := k.F) (c := Q.c) (f := fun j => (x j + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) (l.map fun y => y % (2 ^ (48 * Q.F - k.F) - 1)) fun z hz => by
    rw [List.length_map] at hz
    rw [getD_mapX _ l z 0 0 hz]
    obtain ⟨u, v⟩ := hx z (hl ▸ hz)
    exact j_compress h.good.c_pos u (fun i hi => (j_dig h (v i hi)).1) (fun i hi => (j_dig h (v i hi)).2) h.h10
  rw [List.length_map, hl] at a
  unfold join
  rw [mapL_eq]
  exact a
theorem join_spec {Q : Par} {k : CP} (h : GoodF Q k) {G : Pr} {g1 g2 : ℕ → ℤ} (hg : ∀ j < Q.n, 2 * |g1 j| ≤ 3 * 2 ^ Q.sm ∧ 2 * |g2 j| ≤ 3 * 2 ^ Q.sm)
    (h1 : IsPack Q.F Q.n G.re (fun j => g1 j + 2 ^ (Q.sm + 2))) (h2 : IsPack Q.F Q.n G.im (fun j => g2 j + 2 ^ (Q.sm + 2))) {es : List Pr} {e : ℕ → ℤ × ℤ}
    (hes : es.length = Q.nc ∧ ∀ z < Q.nc, IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).re (fun l => (e (Q.c * z + l)).1 + 2 ^ (Q.se + 1)) ∧
      IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).im (fun l => (e (Q.c * z + l)).2 + 2 ^ (Q.se + 1)))
    (he : ∀ j < Q.n, 16 * |(e j).1| ≤ 17 * 2 ^ Q.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ Q.se) :
    IsPack k.F Q.n (join Q k (mapL Pr.re (cuts Q G es))) (fun j => (g1 j * ((e j).1 - 2 ^ Q.se) - g2 j * (e j).2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) ∧
      IsPack k.F Q.n (join Q k (mapL Pr.im (cuts Q G es))) (fun j => (g1 j * (e j).2 + g2 j * ((e j).1 - 2 ^ Q.se) + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) := by
  obtain ⟨hl, hes⟩ := hes
  have hE : (0 : ℤ) < 2 ^ Q.se := by positivity
  have hME : (0 : ℤ) < 2 ^ Q.sm * 2 ^ Q.se := by positivity
  have hF := h.good.F_pos
  have hs := h.good.smse
  have hw : 2 ^ (Q.se + 2) ≤ 2 ^ (47 * Q.F) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 0 < 2 ^ Q.se := by positivity
  rw [pow_add] at hw
  set g : ℕ → ℤ × ℤ := fun j => (g1 j, g2 j) with eg
  set e' : ℕ → ℤ × ℤ := fun j => ((e j).1 - 2 ^ Q.se, (e j).2) with ee
  have hg' : ∀ j < Q.n, |(g j).1| + |(g j).2| ≤ 3 * 2 ^ Q.sm := fun j hj => by have := hg j hj; simp only [eg]; linarith
  have hl' : (mapL (sgE Q) es).length = Q.nc := by rw [mapL_eq, List.length_map, hl]
  obtain ⟨pl, pt⟩ := prodC_pack h.good hg' ⟨h1, h2⟩ (es := mapL (sgE Q) es) (e := e') hl' fun z hz => by
    rw [mapL_eq, getD_mapX _ es z (Pr.mk 0 0) (Pr.mk 0 0) (by omega)]
    constructor
    · refine IsPack.congr (IsPack.signed (b := 3 * 2 ^ Q.se) (by omega) (by omega) (hes z hz).1) fun i _ => ?_
      simp only [sg1, ee]
      split_ifs
      · push_cast; ring
      · rfl
    · refine IsPack.congr (IsPack.signed (b := 2 ^ (Q.se + 1)) (by omega) (by rw [pow_succ]; omega) (hes z hz).2) fun i _ => ?_
      simp only [sg1, ee]
      split_ifs
      · push_cast; ring
      · rfl
  have bd : ∀ z < Q.nc, ∀ t, 16 * |dA Q g e' z t - dN Q g e' z t| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se) ∧ 16 * |dI Q g e' z t| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se) := by
    intro z hz t
    rw [show (102 : ℤ) * (2 ^ Q.sm * 2 ^ Q.se) = 51 * (2 ^ Q.sm * 2 ^ (Q.se + 1)) by rw [pow_succ]; ring]
    refine d_bd (P := { Q with se := Q.se + 1 }) hg' (fun j hj => ?_) hz t
    obtain ⟨a, b⟩ := he j hj
    have c := abs_sub (e j).1 (2 ^ Q.se)
    rw [abs_of_pos hE] at c
    show 16 * |(e j).1 - 2 ^ Q.se| ≤ 17 * 2 ^ (Q.se + 1) ∧ 16 * |(e j).2| ≤ 17 * 2 ^ (Q.se + 1)
    rw [pow_succ]
    constructor <;> linarith
  have dg : ∀ z, ∀ t < Q.c, dA Q g e' z (48 * t) - dN Q g e' z (48 * t) = g1 (Q.c * z + t) * ((e (Q.c * z + t)).1 - 2 ^ Q.se) - g2 (Q.c * z + t) * (e (Q.c * z + t)).2 ∧
      dI Q g e' z (48 * t) = g1 (Q.c * z + t) * (e (Q.c * z + t)).2 + g2 (Q.c * z + t) * ((e (Q.c * z + t)).1 - 2 ^ Q.se) := by
    intro z t ht
    unfold dA dN dI
    simp only [pr_diag h.good.c_hi ht, eg, ee, and_self]
  have hc : (cuts Q G es).length = Q.nc := by unfold cuts; rw [mapL_eq, List.length_map, pl]
  have ct : ∀ z < Q.nc, (cuts Q G es).getD z ⟨0, 0⟩ = cutX Q.con ((prodC Q.con G (mapL (sgE Q) es)).getD z ⟨0, 0, 0⟩) := fun z hz => by
    unfold cuts; rw [mapL_eq, getD_mapX _ _ z (Tr.mk 0 0 0) (Pr.mk 0 0) (by omega)]
  have cp := fun z hz => cutX_pack h.good (pt z hz) fun i => ⟨by linarith [(bd z hz i).1], by linarith [(bd z hz i).2]⟩
  constructor
  · refine j_join h (x := fun j => g1 j * ((e j).1 - 2 ^ Q.se) - g2 j * (e j).2) (by rw [mapL_eq, List.length_map, hc]) fun z hz => ⟨?_, fun t ht => ?_⟩
    · rw [mapL_eq, getD_mapX _ _ z ⟨0, 0⟩ 0 (by omega), ct z hz]
      exact (cp z hz).1.congr fun t ht => by rw [(dg z t ht).1]
    · have := (bd z hz (48 * t)).1; rwa [(dg z t ht).1] at this
  · refine j_join h (x := fun j => g1 j * (e j).2 + g2 j * ((e j).1 - 2 ^ Q.se)) (by rw [mapL_eq, List.length_map, hc]) fun z hz => ⟨?_, fun t ht => ?_⟩
    · rw [mapL_eq, getD_mapX _ _ z ⟨0, 0⟩ 0 (by omega), ct z hz]
      exact (cp z hz).2.congr fun t ht => by rw [(dg z t ht).2]
    · have := (bd z hz (48 * t)).2; rwa [(dg z t ht).2] at this
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S02.POff
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
set_option maxRecDepth 100000 in
theorem o_step : (stepC 62).s = 165935075541487390153681296415 := by decide +kernel
set_option maxRecDepth 100000 in
theorem o_pi : |π * √3 - 7952612221854180428156873215033002147388781540663 * uu| ≤ 1 / 2 ^ 92 := by
  have h := (parts_of_norm (stepC_err (J := 62) le_rfl)).2
  rw [o_step, Nat.cast_ofNat] at h
  obtain ⟨x, hx⟩ : ∃ x, x = π / 6 / 2 ^ 62 := ⟨_, rfl⟩
  rw [← hx] at h
  have hp : π = 6 * 2 ^ 62 * x := by rw [hx]; field_simp
  have h0 : 0 < x := by rw [hx]; positivity
  have h1 : x ≤ 1 / 2 ^ 62 := by rw [hx]; gcongr; linarith [Real.pi_lt_four]
  have h2 := Real.sin_le h0.le
  have h3 := Real.sin_gt_sub_cube h0
  have h4 := pow_le_pow_left₀ h0.le h1 3
  obtain ⟨l, u⟩ := abs_le.1 h
  unfold uu at l u ⊢
  have lo : 6 * 2 ^ 62 * (165935075541487390153681296410 / 2 ^ 160) ≤ π := by rw [hp]; linarith
  have hi : π ≤ 6 * 2 ^ 62 * (165935075541487390153681296420001 / 1000 / 2 ^ 160) := by rw [hp]; linarith
  have r1 : √3 ≤ (7952612221854180428156873215033002147388781540663 / 2 ^ 160 + 1 / 2 ^ 92) / (6 * 2 ^ 62 * (165935075541487390153681296420001 / 1000 / 2 ^ 160)) := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  have r2 : (7952612221854180428156873215033002147388781540663 / 2 ^ 160 - 1 / 2 ^ 92) / (6 * 2 ^ 62 * (165935075541487390153681296410 / 2 ^ 160)) ≤ √3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have k1 := mul_le_mul hi r1 (Real.sqrt_nonneg 3) (by positivity)
  have k2 := mul_le_mul lo r2 (by norm_num) Real.pi_pos.le
  rw [mul_div_cancel₀ _ (by positivity)] at k1 k2
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem o_num {su v p D : ℕ} {c : ℝ} (hp : |π * √3 - p * uu| ≤ 1 / 2 ^ 92) (hD : (D : ℝ) = 2 ^ 160 * 2 ^ 160) (hsu : su ≤ 90) (hc : |c| ≤ 1)
    (hv : |(v : ℝ) * uu - c| ≤ 512 * uu) : |(((2 ^ (su + 1) * p * v + 3 * D) / (6 * D) : ℕ) : ℝ) - 2 ^ (su + 1) * (4 * π * 1 / √3 / 8) * c| ≤ 1 := by
  have hD0 : 0 < D := by
    have : (0 : ℝ) < D := by rw [hD]; positivity
    exact_mod_cast this
  have h1 := Nat.div_mul_le_self (2 ^ (su + 1) * p * v + 3 * D) (6 * D)
  have h2 := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((2 ^ (su + 1) * p * v + 3 * D) / (6 * D))) (by positivity)).le
  generalize (2 ^ (su + 1) * p * v + 3 * D) / (6 * D) = d at *
  rw [← Nat.cast_le (α := ℝ)] at h1 h2
  push_cast at h1 h2
  have e : (2 : ℝ) ^ (su + 1) * p * v = 2 ^ (su + 1) / 6 * (p * uu * (v * uu)) * (6 * D) := by rw [hD]; unfold uu; field_simp
  have hD' : (0 : ℝ) < 6 * D := by positivity
  have k1 := le_of_mul_le_mul_right (by linarith : ((d : ℝ) - 1 / 2) * (6 * D) ≤ 2 ^ (su + 1) / 6 * (p * uu * (v * uu)) * (6 * D)) hD'
  have k2 := le_of_mul_le_mul_right (by linarith : 2 ^ (su + 1) / 6 * (p * uu * (v * uu)) * (6 * D) ≤ ((d : ℝ) + 1 / 2) * (6 * D)) hD'
  have h3 : 1 / √3 = √3 / 3 := by rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [show (2 : ℝ) ^ (su + 1) * (4 * π * 1 / √3 / 8) * c = 2 ^ (su + 1) / 6 * (3 * π * (1 / √3) * c) by ring, h3, show 3 * π * (√3 / 3) = π * √3 by ring]
  have hB : π * √3 ≤ 4 * 2 := mul_le_mul Real.pi_lt_four.le (by rw [Real.sqrt_le_left] <;> norm_num) (Real.sqrt_nonneg 3) (by norm_num)
  have hq : (2 : ℝ) ^ (su + 1) ≤ 2 ^ 91 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hu := uu_pos
  have hA : (0 : ℝ) ≤ p * uu := mul_nonneg (Nat.cast_nonneg p) hu.le
  have k : |p * uu * (v * uu) - π * √3 * c| ≤ 1 / 2 ^ 91 := by
    rw [show p * uu * (v * uu) - π * √3 * c = p * uu * (v * uu - c) - (π * √3 - p * uu) * c by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (p * uu), abs_mul (π * √3 - _), abs_of_nonneg hA]
    have m1 := mul_le_mul (by linarith [(abs_le.1 hp).1] : p * uu ≤ 9) hv (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul hp hc (abs_nonneg _) (by positivity)
    have m3 : 9 * (512 * uu) ≤ 1 / 2 ^ 92 := by unfold uu; norm_num
    linarith
  have m : 2 ^ (su + 1) / 6 * |p * uu * (v * uu) - π * √3 * c| ≤ 2 ^ 91 / 6 * (1 / 2 ^ 91) := by gcongr
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (su + 1) / 6), ← abs_mul, mul_sub] at m
  have := abs_le.1 m
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem offF_ok {Q : Par} (hsu : Q.su ≤ 90) {f : ℕ} (hf : f ≤ 3145728) : OffOK Q 1 (offF Q f) :=
  have hD : ((2 ^ 320 : ℕ) : ℝ) = 2 ^ 160 * 2 ^ 160 := (Nat.cast_pow 2 320).trans (by rw [Nat.cast_ofNat]; exact pow_add 2 160 160)
  have hp : |π * √3 - (7952612221854180428156873215033002147388781540663 : ℕ) * uu| ≤ 1 / 2 ^ 92 := by rw [Nat.cast_ofNat]; exact o_pi
  ⟨o_num hp hD hsu (Real.abs_cos_le_one _) (parts_of_norm (csU_err hf)).1, o_num hp hD hsu (Real.abs_sin_le_one _) (parts_of_norm (csU_err hf)).2⟩
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S02.PWave
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
theorem w_gw {w : IntWave} (hw : WOK w) (β : ℝ) :
    gw (changed w.toCoef) β = lam w * (w.toCoef.W (e β) * w.toCoef.E ((1 / 2 : ℝ) • e β)) := by
  have h1 : (changed w.toCoef).W (e β) = w.toCoef.W (e β) / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := Sound.wt_changed w.toCoef β
  have h2 : kerB w.p.natAbs * kerB w.q.natAbs = (lam w)⁻¹ := by
    rw [Sound.Bounds.kerB_KI hw.p4, Sound.Bounds.kerB_KI hw.q4, lam, kk,
      show ((Nat.mul (Sound.Bounds.KI w.p.natAbs) (Sound.Bounds.KI w.q.natAbs) : ℕ) : ℝ) = Sound.Bounds.KI w.p.natAbs * Sound.Bounds.KI w.q.natAbs from Nat.cast_mul _ _,
      show ((Sound.Bounds.KI 0 : ℕ) : ℝ) = 22501250 by norm_num [Sound.Bounds.KI], inv_div, div_mul_div_comm]
    norm_num
  rw [gw, h1, h2, show (changed w.toCoef).E ((1 / 2 : ℝ) • e β) = w.toCoef.E ((1 / 2 : ℝ) • e β) from rfl, Complex.ofReal_inv, div_inv_eq_mul]
  ring
theorem w_V {w : IntWave} (hw : WOK w) (β : ℝ) :
    Complex.exp ((phase 1 β w.p.natAbs (wv w) : ℝ) * Complex.I) = w.toCoef.E ((1 / 2 : ℝ) • e β) ^ 2 := by
  have h := Round.E_phase w.toCoef w.p.natAbs (by have := hw.p0; show w.p = _; omega) 1 β
  refine Eq.trans h.symm ?_
  rw [sq, ← WaveCoef.E_add]
  congr 1
  module
noncomputable def w_S (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : ℝ :=
  ((Int.mul 3 (f w.c) : ℤ) : ℝ) * (Real.cos (3 * β) / Real.sin (3 * β)) + (f (w.α.getD 0 (0, 0)) : ℝ) * Real.cos (6 * β) + (f (w.β.getD 0 (0, 0)) : ℝ) * Real.sin (6 * β) +
    (f (w.α.getD 1 (0, 0)) : ℝ) * Real.cos (12 * β) + (f (w.β.getD 1 (0, 0)) : ℝ) * Real.sin (12 * β) + (f (w.α.getD 2 (0, 0)) : ℝ) * Real.cos (18 * β) +
      (f (w.β.getD 2 (0, 0)) : ℝ) * Real.sin (18 * β)
theorem w_gpart (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : gpart f w β = lam w / 2 ^ 21 * w_S f w β := by
  rw [gpart]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl
theorem w_neg (w : IntWave) (β : ℝ) : w_S fN w β = -w_S Prod.fst w β := by
  have h : ∀ z, fN z = -z.1 := fun _ => rfl
  have h3 : ∀ x : ℤ, Int.mul 3 x = 3 * x := fun _ => rfl
  simp only [w_S, h, h3]
  push_cast
  ring
theorem w_c20 (z : ℤ × ℤ) : coef20 z = ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) / 2 ^ 20 := by
  have : ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) / 2 ^ 20 = (((z.1 : ℝ) / 1048576 : ℝ) : ℂ) + (((z.2 : ℝ) / 1048576 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  apply Complex.ext <;> simp [coef20]
theorem w_kappa {w : IntWave} (hw : WOK w) (β : ℝ) : w.toCoef.kappa β = ((w_S Prod.fst w β : ℂ) + (w_S Prod.snd w β : ℂ) * Complex.I) / 2 ^ 20 := by
  have h3 : ∀ x : ℤ, Int.mul 3 x = 3 * x := fun _ => rfl
  rw [WaveCoef.kappa, cot3, show w.toCoef.deg = 3 from hw.deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show ((6 * (0 + 1) : ℕ) : ℝ) = 6 by norm_num, show ((6 * (1 + 1) : ℕ) : ℝ) = 12 by norm_num, show ((6 * (2 + 1) : ℕ) : ℝ) = 18 by norm_num]
  simp only [IntWave.toCoef, w_c20, w_S, h3]
  push_cast
  ring
theorem w_alg (l P Q S C : ℂ) (hc : S ^ 2 + C ^ 2 = 1) :
    l * ((P + Q * Complex.I) / 2 ^ 20 * S * (C + S * Complex.I)) = (l / 2 ^ 21 * Q + l / 2 ^ 21 * (-P) * Complex.I) * ((C + S * Complex.I) ^ 2 - 1) := by
  have hI := Complex.I_mul_I
  linear_combination (l / 2 ^ 20 * S * (C + S * Complex.I) * P + l / 2 ^ 21 * (Q - P * Complex.I) * S ^ 2) * hI - l / 2 ^ 21 * (Q - P * Complex.I) * hc
theorem gw_wave {w : IntWave} (hw : WOK w) {β : ℝ} (hs : Real.sin (3 * β) ≠ 0) :
    gw (changed w.toCoef) β = ((gpart fI w β : ℂ) + (gpart fN w β : ℂ) * Complex.I) * (Complex.exp ((phase 1 β w.p.natAbs (wv w) : ℝ) * Complex.I) - 1) := by
  rw [w_gw hw, w_V hw, WaveCoef.W_e _ hs, WaveCoef.E_half, w_kappa hw, w_gpart, w_gpart, w_neg, show w_S fI w β = w_S Prod.snd w β from rfl]
  have h := w_alg (lam w) (w_S Prod.fst w β) (w_S Prod.snd w β) (Real.sin (π * inner ℝ w.toCoef.k (e β)) : ℝ) (Real.cos (π * inner ℝ w.toCoef.k (e β)) : ℝ)
    (by exact_mod_cast Real.sin_sq_add_cos_sq _)
  push_cast at h ⊢
  linear_combination h
theorem w_J (w : IntWave) {a : ℕ} (ha : a < 6) : inner ℝ w.toCoef.k (J (e (π / 3 * a))) = (((jas w).getD a 0 : ℤ) : ℝ) * (√3 / 3) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd : ∀ x : ℝ, x / √3 = x * (√3 / 3) := fun x => by
    rw [div_eq_iff (by positivity)]
    linear_combination (-x / 3) * h3
  have h : inner ℝ w.toCoef.k (J (e (π / 3 * a))) = -(w.p * Real.sin (π / 3 * a)) + (2 * w.q - w.p) / √3 * Real.cos (π / 3 * a) := by
    rw [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, mul_neg]
    rfl
  have C := Real.cos_pi_div_three
  have S := Real.sin_pi_div_three
  rw [h, hd]
  interval_cases a
  · rw [show π / 3 * ((0 : ℕ) : ℝ) = 0 by simp, Real.cos_zero, Real.sin_zero, show (jas w).getD 0 0 = 2 * w.q - w.p from rfl]
    push_cast; ring
  · rw [show π / 3 * ((1 : ℕ) : ℝ) = π / 3 by simp, C, S, show (jas w).getD 1 0 = w.q - 2 * w.p from rfl]
    push_cast; ring
  · rw [show π / 3 * ((2 : ℕ) : ℝ) = π - π / 3 by push_cast; ring, Real.cos_pi_sub, Real.sin_pi_sub, C, S, show (jas w).getD 2 0 = -w.p - w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((3 : ℕ) : ℝ) = π by push_cast; ring, Real.cos_pi, Real.sin_pi, show (jas w).getD 3 0 = w.p - 2 * w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((4 : ℕ) : ℝ) = π / 3 + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, C, S, show (jas w).getD 4 0 = 2 * w.p - w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((5 : ℕ) : ℝ) = 2 * π - π / 3 by push_cast; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, C, S, show (jas w).getD 5 0 = w.p + w.q from rfl]
    push_cast; ring
theorem w_pi : π / √3 = π * √3 / 3 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-π) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
theorem gw_pole {w : IntWave} (hw : WOK w) {a : ℕ} (ha : a < 6) :
    gw (changed w.toCoef) (π / 3 * a) = (poleV w w.c.1 a : ℂ) + (poleV w w.c.2 a : ℂ) * Complex.I ∧ Complex.exp ((phase 1 (π / 3 * a) w.p.natAbs (wv w) : ℝ) * Complex.I) = 1 := by
  have hs : Real.sin (3 * (π / 3 * a)) = 0 := by
    rw [show 3 * (π / 3 * (a : ℝ)) = (a : ℕ) * π by ring]
    exact Real.sin_nat_mul_pi a
  have hθ : Real.sin (π * inner ℝ w.toCoef.k (e (π / 3 * a))) = 0 := sin_pi_inner_row w.toCoef.k_mem hs
  have hc := Real.sin_sq_add_cos_sq (π * inner ℝ w.toCoef.k (e (π / 3 * a)))
  rw [hθ] at hc
  have hcc : ((Real.cos (π * inner ℝ w.toCoef.k (e (π / 3 * a))) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow]
    norm_cast
    linarith
  rw [w_gw hw, w_V hw, WaveCoef.W_row _ hs, WaveCoef.E_half, hθ, w_J w ha, show w.toCoef.c = coef20 w.c from rfl, w_c20, poleV, poleV, w_pi]
  generalize Real.cos (π * inner ℝ w.toCoef.k (e (π / 3 * a))) = X at *
  generalize (jas w).getD a 0 = j
  push_cast
  constructor
  · linear_combination (lam w : ℂ) * (((w.c.1 : ℂ) + (w.c.2 : ℂ) * Complex.I) / 2 ^ 20) * (π * (j * ((√3 : ℝ) / 3))) * hcc
  · linear_combination hcc
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S04.FB15A
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_
namespace E99Hoop.Slim.S04
namespace FB_.A15
def ft : List FN := [
  ⟨.ofNat 0, .ofNat 1, 65536, 85232, 71936, 65536, 69233, 65536, 68353, 65536, 65536, 54794, 65536, 61572, 65536, 62972⟩,
  ⟨.ofNat 1, .ofNat 1, 87280, 54357, 62516, 66878, 64450, 67280, 65036, 65436, 55585, 64837, 65405, 67372, 66353, 66636⟩,
  ⟨.ofNat 1, .ofNat 0, 87280, 54357, 68556, 64194, 66622, 63792, 66036, 65636, 55585, 64837, 65405, 67372, 66353, 66636⟩,
  ⟨.ofNat 1, .ofNat 2, 65776, 65900, 66046, 63916, 66881, 66695, 65902, 66379, 63771, 63842, 64225, 64575, 64983, 65102⟩,
  ⟨.ofNat 1, .negSucc 0, 65776, 65900, 65026, 67156, 64191, 64377, 65170, 64693, 63771, 63842, 64225, 64575, 64983, 65102⟩,
  ⟨.ofNat 2, .ofNat 1, 71505, 65833, 65536, 65536, 65536, 65536, 65536, 65536, 58908, 59366, 62281, 65037, 64676, 64924⟩,
  ⟨.ofNat 0, .ofNat 2, 65536, 66701, 64560, 65536, 63387, 65536, 64478, 65536, 65536, 62397, 65536, 63640, 65536, 65302⟩,
  ⟨.ofNat 2, .ofNat 2, 67410, 64395, 65573, 63838, 64807, 64733, 65658, 65367, 60074, 64058, 66190, 67196, 64702, 65678⟩,
  ⟨.ofNat 2, .ofNat 0, 67410, 64395, 65499, 67234, 66265, 66339, 65414, 65705, 60074, 64058, 66190, 67196, 64702, 65678⟩,
  ⟨.ofNat 1, .ofNat 3, 65652, 65505, 67047, 67427, 65121, 64239, 65419, 65264, 68093, 64880, 67651, 67186, 64941, 65351⟩,
  ⟨.ofNat 1, .negSucc 1, 65652, 65505, 64025, 63645, 65951, 66833, 65653, 65808, 68093, 64880, 67651, 67186, 64941, 65351⟩,
  ⟨.ofNat 2, .ofNat 3, 65732, 66046, 65516, 66481, 65149, 65085, 65791, 66075, 65906, 63903, 65425, 64805, 65988, 65229⟩,
  ⟨.ofNat 2, .negSucc 0, 65732, 66046, 65556, 64591, 65923, 65987, 65281, 64997, 65906, 63903, 65425, 64805, 65988, 65229⟩,
  ⟨.ofNat 3, .ofNat 2, 66168, 66955, 66962, 65328, 66392, 66488, 65927, 65665, 66618, 60341, 65787, 65347, 66261, 65440⟩,
  ⟨.ofNat 3, .ofNat 1, 66168, 66955, 64110, 65744, 64680, 64584, 65145, 65407, 66618, 60341, 65787, 65347, 66261, 65440⟩]
def ka20 : Key := ⟨2, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  4875878400, 175686790558009769590⟩
def ka10 : Key := ⟨1, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  534540744, 14443800609714578915⟩
def ka11 : Key := ⟨1, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  1924346676, 93119164084085816557⟩
def ka02 : Key := ⟨0, [
  220779325, 220779325, 220779325, 662337964, 662337964, 662337964, 883117284, 883117284, 883117284, 1545455246, 1545455246, 1545455246, 1545455246,
  1545455246, 1545455246],
  1045849703, 142537991457553705336⟩
def ka01 : Key := ⟨0, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  137803858, 23814746599159031136⟩
def kc40 : Key := ⟨4, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 16979738, 17301492, 16979738, 17301492, 17178729],
  62914796978176, 42888679971374707507200⟩
def kc31 : Key := ⟨3, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  14427986329600, 16926732362035884562841⟩
def kc22 : Key := ⟨2, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068],
  770388787200, 9199391269558953390899⟩
def kc21 : Key := ⟨2, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  63386419200, 1212135553083454636687⟩
def kc13 : Key := ⟨1, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15011903659, 15296368624,
  15011903659, 15296368624, 15187833022],
  304046774682, 5668684453850945211596⟩
def kc12 : Key := ⟨1, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068],
  25016506778, 700791807360225865891⟩
def kc11 : Key := ⟨1, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  1924346676, 94742477562572257099⟩
def kc04 : Key := ⟨0, [
  2912434552, 2919546822, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427, 144080111914,
  146810328207, 144080111914, 146810328207, 145768633427],
  165244252980, 7885983091510833315840⟩
def kc03 : Key := ⟨0, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15011903659, 15296368624,
  15011903659, 15296368624, 15187833022],
  13596046132, 1011066042680020524072⟩
def kc02 : Key := ⟨0, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068],
  1045849703, 144843834466767399288⟩
def kc01 : Key := ⟨0, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  137803858, 24109894504338383962⟩
def keys : List Key := [ka20, ka10, ka11, ka02, ka01, kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01]
theorem ft_eq : ft.map FN.toWave = W15b198.tableA := rfl
theorem ft_ok : ∀ r ∈ ft, r.OK := by decide +kernel
def n0 : List (ℤ × ℕ) := [
  (-950, 9265), (8315, 9530), (17845, 9688), (27533, 10041), (37574, 10515), (48089, 10772), (58861, 10998), (69859, 11391), (81250, 11996),
  (93246, 12906), (106152, 14220), (120372, 14220), (133950, 13578), (146204, 12254), (157387, 11183), (167442, 10055), (176743, 9301), (185591, 8848),
  (194350, 8987), (203337, 9245), (212582, 9768), (222350, 10673), (233023, 12015), (245038, 13471), (258509, 15397), (273906, 15875), (289781, 15875),
  (303621, 13840), (316285, 12664), (327976, 11691), (338652, 10676), (349293, 10653), (359946, 10933), (370879, 11888), (382767, 13451),
  (396218, 15017), (411235, 16288), (427523, 16288), (442241, 14718), (455978, 13737), (468923, 13199), (482122, 13411), (495533, 13553),
  (509086, 14270), (523356, 15638), (538994, 15638), (554008, 15014), (568945, 14937), (583074, 14129), (596140, 13066), (609069, 12930),
  (621999, 13381)]
def n1 : List (ℤ × ℕ) := [
  (635380, 14542), (649922, 15703), (665625, 15703), (681071, 15446), (695084, 14013), (707680, 12596), (719762, 12082), (731138, 11376),
  (742447, 11538), (753985, 11786), (765771, 12518), (778289, 13793), (792082, 15211), (807293, 15486), (822779, 15486), (837229, 14450),
  (850970, 13741), (864168, 13198), (875822, 11654), (886176, 10354), (895302, 9126), (903655, 8353), (911719, 8123), (919842, 8151), (927993, 8596),
  (936589, 9317), (945906, 10249), (956155, 10249), (965745, 9590), (973217, 7472), (979040, 5823), (983744, 4704), (987747, 4003), (991290, 3543),
  (994756, 3501), (998257, 3787), (1002044, 4410), (1006454, 5386), (1011840, 6761), (1018601, 8610), (1027211, 10705), (1037916, 10705),
  (1046746, 8830), (1054138, 7392), (1060283, 6145), (1065387, 5104), (1069633, 4246), (1073296, 3663), (1076386, 3090), (1079129, 2743),
  (1081707, 2578), (1084145, 2507)]
def n2 : List (ℤ × ℕ) := [
  (1086652, 2574), (1089226, 2799), (1092025, 3184), (1095209, 3184), (1097119, 4128), (1101247, 5019), (1106266, 6173), (1112439, 7622),
  (1120061, 9360), (1129421, 11245), (1140666, 12654), (1153320, 12763), (1166083, 12851), (1178934, 13086), (1192020, 13086), (1205020, 13000),
  (1216655, 11635), (1227794, 11210), (1239004, 11453), (1250457, 12429), (1262886, 13894), (1276780, 15481), (1292261, 16481), (1308742, 16481),
  (1324390, 15648), (1339332, 14942), (1353925, 14593), (1368174, 14338), (1382512, 15058), (1397570, 16430), (1414000, 17136), (1431136, 17136),
  (1447488, 16352), (1462896, 15408), (1477933, 15037), (1492569, 15012), (1507581, 15845), (1523426, 16324), (1539750, 16324), (1555704, 15954),
  (1571268, 15564), (1586086, 14818), (1600896, 15072), (1615968, 15151), (1631119, 15183), (1646302, 15183), (1661228, 14926), (1676016, 14788),
  (1690661, 15081), (1705742, 15193), (1720935, 15695), (1736630, 16018)]
def n3 : List (ℤ × ℕ) := [
  (1752648, 16380), (1769028, 16380), (1784903, 15875), (1799927, 15024), (1814539, 15024), (1829563, 15433), (1844996, 16259), (1861255, 17291),
  (1878546, 17291), (1894697, 16151), (1909842, 15145), (1924130, 14347), (1938477, 14572), (1953049, 14989), (1968038, 15748), (1983786, 16083),
  (1999869, 16083), (2015436, 15567), (2029299, 13863), (2041790, 12491), (2053286, 11496), (2064117, 11118), (2075235, 11571), (2086806, 12789),
  (2099595, 12789), (2112377, 12782), (2124756, 12663), (2137419, 12820), (2150239, 12820), (2161662, 11423), (2171400, 9738), (2179379, 7979),
  (2185701, 6322), (2190830, 5129), (2195109, 4279), (2198568, 3459), (2201394, 2826), (2203817, 2423), (2205936, 2119), (2207847, 1911),
  (2209700, 1893), (2211593, 1931), (2213524, 2085), (2215609, 2353), (2217962, 2740), (2220702, 3259), (2223961, 3928), (2227889, 4768),
  (2232657, 5804), (2238461, 7067), (2245528, 8584), (2254112, 10372)]
def n4 : List (ℤ × ℕ) := [
  (2264484, 10372), (2273270, 8786), (2280100, 6830), (2285413, 5313), (2289694, 4281), (2293056, 3362), (2295846, 2790), (2298320, 2474),
  (2300708, 2425), (2303133, 2566), (2305699, 2958), (2308657, 3618), (2312275, 4595), (2316870, 5967), (2322837, 7811), (2330648, 10190),
  (2340838, 10190), (2350615, 9777), (2359359, 8744), (2367579, 8220), (2375411, 7927), (2383338, 7947), (2391285, 8441), (2399726, 9364),
  (2409090, 10628), (2419718, 12120), (2431838, 13607), (2445445, 14020), (2459465, 14694), (2474159, 15553), (2489712, 15553), (2504558, 14846),
  (2517781, 13223), (2529735, 11954), (2541311, 11576), (2552580, 11395), (2563975, 11538), (2575513, 12000), (2587513, 12820), (2600333, 14313),
  (2614646, 15940), (2630586, 15940), (2645913, 15327), (2660102, 14189), (2673212, 13110), (2685670, 12832), (2698502, 13243), (2711745, 14252),
  (2725997, 14943), (2740940, 15354), (2756294, 15458), (2771752, 15458)]
def n5 : List (ℤ × ℕ) := [
  (2785934, 14182), (2799283, 13349), (2812407, 13124), (2825385, 13169), (2838554, 13734), (2852288, 15030), (2867318, 16113), (2883431, 16113),
  (2898222, 14791), (2911464, 13242), (2922990, 11526), (2933863, 10873), (2944492, 10666), (2955158, 10972), (2966130, 11709), (2977839, 12812),
  (2990651, 14314), (3004965, 16171), (3021136, 16171), (3036159, 15023), (3049297, 13138), (3061190, 11893), (3071824, 10634), (3081586, 9762),
  (3090819, 9233), (3099846, 9055), (3108901, 9103), (3118004, 9497), (3127501, 10312), (3137813, 11498), (3149311, 12785), (3162096, 13986),
  (3176082, 13986), (3189759, 13677), (3202146, 12387), (3213813, 11667), (3225051, 11238), (3235764, 10713), (3246464, 10700), (3256963, 10499),
  (3266897, 9934), (3276382, 9485), (3285814, 9432), (3293295, 9265), (3302560, 9265)]
set_option maxRecDepth 100000 in
theorem ok0 : allN ft keys n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : allN ft keys n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : allN ft keys n2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok3 : allN ft keys n3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok4 : allN ft keys n4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok5 : allN ft keys n5 = true := by decide +kernel
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4 ++ (n5)))))
theorem ok : ∀ n ∈ nodes, nodeOK W15b198.tableA keys n = true := by
  rw [← ft_eq]
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn
  · exact allN_ok ft_ok ok0 n hn
  · exact allN_ok ft_ok ok1 n hn
  · exact allN_ok ft_ok ok2 n hn
  · exact allN_ok ft_ok ok3 n hn
  · exact allN_ok ft_ok ok4 n hn
  · exact allN_ok ft_ok ok5 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem rows : ∀ r ∈ W15b198.tableA, RowOK r ∧ RowN r := by decide +kernel
set_option maxRecDepth 100000 in
theorem bounds : StepBounds (W15b198.tableA.map IntWave.toCoef) constA15 := by
  refine stepBounds_of_check spans_nodes rows ok 30000113 6879800 (by decide +kernel) (by decide +kernel)
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01, ka20, ka10, ka11, ka02, ka01, constA15]
end FB_.A15
theorem FB15.stepBounds_A15 : StepBounds (W15b198.tableA.map IntWave.toCoef) constA15 := FB_.A15.bounds
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.FB15R
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_
namespace E99Hoop.Slim.S04
namespace FB_.R15
def ft : List FN := [
  ⟨.negSucc 0, .ofNat 0, 84720, 73733, 60722, 63834, 64793, 65071, 65673, 65254, 54513, 58243, 60710, 64715, 64947, 65383⟩,
  ⟨.ofNat 1, .ofNat 1, 84720, 73733, 70350, 67238, 66279, 66001, 65399, 65818, 54513, 58243, 60710, 64715, 64947, 65383⟩,
  ⟨.ofNat 0, .ofNat 1, 78280, 57155, 65536, 65536, 65536, 65536, 65536, 65536, 47228, 68496, 57984, 67096, 62886, 64788⟩,
  ⟨.ofNat 0, .ofNat 1, 78280, 57155, 65536, 65536, 65536, 65536, 65536, 65536, 47229, 68497, 57985, 67096, 62887, 64788⟩,
  ⟨.negSucc 1, .negSucc 0, 65536, 66323, 70505, 65536, 66527, 65536, 64576, 65536, 65536, 60104, 65536, 63167, 65536, 64451⟩,
  ⟨.negSucc 0, .ofNat 1, 67993, 66879, 65530, 62702, 66911, 65885, 65917, 65464, 64728, 57254, 64171, 63717, 66171, 64952⟩,
  ⟨.ofNat 1, .ofNat 2, 67993, 66879, 65542, 68370, 64161, 65187, 65155, 65608, 64728, 57254, 64171, 63717, 66171, 64952⟩,
  ⟨.negSucc 1, .ofNat 0, 66862, 65786, 64952, 66072, 64897, 65741, 65342, 65338, 67318, 61624, 66305, 65706, 65739, 65527⟩,
  ⟨.ofNat 2, .ofNat 2, 66862, 65786, 66120, 65000, 66175, 65331, 65730, 65734, 67318, 61624, 66305, 65706, 65739, 65527⟩,
  ⟨.ofNat 0, .ofNat 2, 66256, 64310, 65536, 65536, 65536, 65536, 65536, 65536, 55701, 58568, 66132, 61883, 65855, 64982⟩,
  ⟨.negSucc 2, .negSucc 0, 65350, 65608, 63949, 65805, 66817, 65565, 66063, 65815, 65154, 67210, 66654, 65464, 64949, 65522⟩,
  ⟨.ofNat 3, .ofNat 2, 65350, 65608, 67123, 65267, 64255, 65507, 65009, 65257, 65154, 67210, 66654, 65464, 64949, 65522⟩,
  ⟨.negSucc 1, .ofNat 1, 65615, 66132, 65721, 65251, 65672, 65751, 65496, 66185, 68052, 63935, 65400, 64611, 65518, 65778⟩,
  ⟨.ofNat 2, .ofNat 3, 65615, 66132, 65351, 65821, 65400, 65321, 65576, 64887, 68052, 63935, 65400, 64611, 65518, 65778⟩,
  ⟨.negSucc 0, .ofNat 2, 66180, 66044, 66230, 66200, 64896, 65891, 65633, 65355, 67557, 62910, 66237, 65131, 65532, 65919⟩,
  ⟨.ofNat 1, .ofNat 3, 66180, 66044, 64842, 64872, 66176, 65181, 65439, 65717, 67557, 62910, 66237, 65131, 65532, 65919⟩]
def ka20 : Key := ⟨2, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217],
  5364514816, 213059894051345321164⟩
def ka10 : Key := ⟨1, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217],
  522773391, 16177794552643276767⟩
def ka11 : Key := ⟨1, [
  60861010, 60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  1881984205, 90259918752660836057⟩
def ka02 : Key := ⟨0, [
  220779325, 220779325, 220779325, 220779325, 662337964, 662337964, 662337964, 883117284, 883117284, 883117284, 1545455246, 1545455246, 1545455246,
  1545455246, 1545455246, 1545455246],
  859412890, 122965995995347871072⟩
def ka01 : Key := ⟨0, [
  60861010, 60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  134490358, 22043859168082914181⟩
def kc40 : Key := ⟨4, [
  16818187, 16859258, 16818187, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738,
  17178729],
  57823528484864, 47186771340549033033728⟩
def kc31 : Key := ⟨3, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  12550970277888, 16554108131746951620198⟩
def kc22 : Key := ⟨2, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  847593340928, 7559475721406174252236⟩
def kc21 : Key := ⟨2, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  69738692608, 1182989697446993545134⟩
def kc13 : Key := ⟨1, [
  802854642, 804815242, 802854642, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624,
  15011903659, 15296368624, 15011903659, 15187833022],
  297353504359, 4410616508023953791385⟩
def kc12 : Key := ⟨1, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  24465794663, 595829833580818517196⟩
def kc11 : Key := ⟨1, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  1881984205, 91256042932641151844⟩
def kc04 : Key := ⟨0, [
  2912434552, 2919546822, 2912434552, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427,
  146810328207, 144080111914, 146810328207, 144080111914, 145768633427],
  135787236557, 6137231753323167822643⟩
def kc03 : Key := ⟨0, [
  802854642, 804815242, 802854642, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624,
  15011903659, 15296368624, 15011903659, 15187833022],
  11172367565, 817744164787544423137⟩
def kc02 : Key := ⟨0, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  859412890, 124275714824581249236⟩
def kc01 : Key := ⟨0, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  134490358, 22228326608820009697⟩
def keys : List Key := [ka20, ka10, ka11, ka02, ka01, kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01]
def pre : List IntWave := [
  ⟨-1, 0, (19184, 8197), [(-4814, -1702), (-743, -465), (137, -282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩,
  ⟨1, 1, (19184, 8197), [(4814, 1702), (743, 465), (-137, 282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩]
def wR : IntWave := ⟨0, 1, (25488, -16762), [(0, 0), (0, 0), (0, 0)], [(-36615, 5921), (-15103, 3120), (-5299, -1496)]⟩
def wA : IntWave := ⟨0, 1, (12744, -8381), [(0, 0), (0, 0), (0, 0)], [(-18308, 2960), (-7552, 1560), (-2650, -748)]⟩
def wB : IntWave := ⟨0, 1, (12744, -8381), [(0, 0), (0, 0), (0, 0)], [(-18307, 2961), (-7551, 1560), (-2649, -748)]⟩
def post : List IntWave := [
  ⟨-2, -1, (0, 787), [(4969, 0), (991, 0), (-960, 0)], [(0, -5432), (0, -2369), (0, -1085)]⟩,
  ⟨-1, 1, (2457, 1343), [(-6, -2834), (1375, 349), (381, -72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨1, 2, (2457, 1343), [(6, 2834), (-1375, -349), (-381, 72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨-2, 0, (1326, 250), [(-584, 536), (-639, 205), (-194, -198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨2, 2, (1326, 250), [(584, -536), (639, -205), (194, 198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨0, 2, (720, -1226), [(0, 0), (0, 0), (0, 0)], [(-9835, -6968), (596, -3653), (319, -554)]⟩,
  ⟨-3, -1, (-186, 72), [(-1587, 269), (1281, 29), (527, 279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨3, 2, (-186, 72), [(1587, -269), (-1281, -29), (-527, -279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨-2, 1, (79, 596), [(185, -285), (136, 215), (-40, 649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨2, 3, (79, 596), [(-185, 285), (-136, -215), (40, -649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨-1, 2, (644, 508), [(694, 664), (-640, 355), (97, -181)], [(2021, -2626), (701, -405), (-4, 383)]⟩,
  ⟨1, 3, (644, 508), [(-694, -664), (640, -355), (-97, 181)], [(2021, -2626), (701, -405), (-4, 383)]⟩]
def tab : List IntWave := pre ++ wA :: wB :: post
theorem tab_split : W15b198.tableR = pre ++ wR :: post := rfl
theorem isSum : IsSum wR wA wB := by unfold IsSum; decide
theorem ft_eq : ft.map FN.toWave = tab := rfl
theorem ft_ok : ∀ r ∈ ft, r.OK := by decide +kernel
def n0 : List (ℤ × ℕ) := [
  (-950, 2029), (1079, 2037), (3116, 2093), (5209, 2268), (7477, 2536), (10013, 2865), (12878, 3253), (16131, 3761), (19892, 4495), (24387, 5557),
  (29944, 7045), (36989, 9050), (46039, 11655), (57694, 13606), (71300, 13606), (81830, 10530), (89701, 7871), (95704, 6003), (100439, 4735),
  (104210, 3771), (107416, 3206), (110405, 3076), (113481, 3276), (116757, 3872), (120629, 4886), (125515, 6397), (131912, 8529), (140441, 11431),
  (151872, 11431), (162360, 10488), (171354, 8994), (179539, 8185), (187361, 8040), (195401, 8467), (203868, 9576), (213444, 11352), (224796, 13770),
  (238566, 16634), (255200, 17915), (273115, 18446), (291561, 18446), (309931, 18370), (327426, 17495), (344012, 16928), (360940, 17572),
  (378512, 19263), (397775, 19563), (417338, 19563), (436286, 18948), (455153, 18867), (474016, 19045), (493061, 19526)]
def n1 : List (ℤ × ℕ) := [
  (512587, 21116), (533703, 21218), (554921, 21218), (574376, 19455), (592864, 18928), (611792, 19370), (631162, 20555), (651717, 21977),
  (673694, 21977), (695565, 21871), (715272, 19707), (733433, 18161), (751285, 18119), (769404, 18489), (787893, 19362), (807255, 20661),
  (827916, 21096), (849012, 21096), (867202, 18190), (882443, 15241), (895896, 13453), (908441, 12799), (921240, 13099), (934339, 14706),
  (949045, 16001), (965046, 16001), (979307, 14600), (993907, 14997), (1008904, 17189), (1026093, 17189), (1041397, 15304), (1055268, 13871),
  (1068339, 13146), (1081485, 13229), (1094714, 13229), (1107706, 13303), (1121009, 13310), (1134319, 14036), (1148355, 15757), (1164112, 16816),
  (1180928, 16816), (1194601, 13673), (1206469, 12218), (1218687, 12294), (1230981, 14246), (1245227, 14246), (1259426, 14199), (1271938, 12512),
  (1284073, 12235), (1296308, 12729), (1309037, 14298), (1323335, 16776)]
def n2 : List (ℤ × ℕ) := [
  (1340111, 19403), (1359514, 19434), (1378948, 19796), (1398744, 19796), (1417111, 18367), (1435153, 18248), (1453401, 18408), (1471809, 19371),
  (1491180, 21243), (1512423, 21243), (1533340, 20917), (1552260, 18920), (1570403, 18266), (1588669, 18706), (1607375, 20375), (1627750, 21241),
  (1648991, 21509), (1670500, 21509), (1690171, 19671), (1708450, 18279), (1726456, 18312), (1744768, 19526), (1764294, 21736), (1786030, 21736),
  (1806846, 20816), (1825887, 19041), (1843873, 17986), (1861660, 18236), (1879896, 18716), (1898612, 19259), (1917871, 19681), (1937552, 19681),
  (1956533, 18981), (1972882, 16349), (1986520, 13638), (1998945, 12425), (2010772, 12159), (2022931, 12883), (2035814, 14672), (2050486, 14672),
  (2063958, 13472), (2075916, 11958), (2087613, 12002), (2099615, 13650), (2113265, 16795), (2130060, 16795), (2145369, 15309), (2159317, 13948),
  (2172489, 13172), (2185331, 13224), (2198555, 13224), (2211488, 12933)]
def n3 : List (ℤ × ℕ) := [
  (2224306, 13083), (2237389, 13709), (2251098, 15362), (2266460, 16961), (2283421, 16961), (2298418, 14997), (2312615, 14416), (2327031, 15678),
  (2342709, 15678), (2357728, 15019), (2370628, 12900), (2383090, 12690), (2395780, 13416), (2409196, 15206), (2424402, 17795), (2442197, 20748),
  (2462945, 21070), (2484015, 21070), (2503116, 19101), (2521560, 18444), (2539530, 18170), (2557700, 18238), (2575938, 19545), (2595483, 21859),
  (2617342, 21986), (2639328, 21986), (2659559, 20231), (2678521, 18962), (2696915, 18893), (2715808, 19369), (2735177, 20876), (2756053, 21261),
  (2777314, 21261), (2796930, 19616), (2815518, 19032), (2834550, 19250), (2853800, 19411), (2873211, 19913), (2893124, 19913), (2912136, 19012),
  (2929480, 17344), (2946250, 16897), (2963147, 17362), (2980509, 18368), (2998877, 18368), (3016875, 18247), (3035122, 18247), (3052212, 17090),
  (3066109, 13897), (3077747, 11638), (3087647, 9900), (3096177, 8530)]
def n4 : List (ℤ × ℕ) := [
  (3104070, 8015), (3112085, 8072), (3120157, 8822), (3128979, 10225), (3139204, 11917), (3151121, 11917), (3159824, 8703), (3166536, 6712),
  (3171593, 5057), (3175523, 3930), (3178634, 3111), (3181283, 2649), (3183848, 2588), (3186436, 2795), (3189231, 3330), (3192561, 4214),
  (3196775, 5510), (3202285, 7309), (3209594, 9719), (3219313, 12806), (3232119, 12806), (3244693, 12574), (3254271, 9578), (3261762, 7491),
  (3267610, 5848), (3272368, 4758), (3276300, 3932), (3279645, 3345), (3282592, 2947), (3285255, 2663), (3287611, 2356), (3289710, 2099),
  (3291738, 2028), (3293283, 2029), (3295312, 2029)]
set_option maxRecDepth 100000 in
theorem ok0 : allN ft keys n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : allN ft keys n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : allN ft keys n2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok3 : allN ft keys n3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok4 : allN ft keys n4 = true := by decide +kernel
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4))))
theorem ok : ∀ n ∈ nodes, nodeOK tab keys n = true := by
  rw [← ft_eq]
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn
  · exact allN_ok ft_ok ok0 n hn
  · exact allN_ok ft_ok ok1 n hn
  · exact allN_ok ft_ok ok2 n hn
  · exact allN_ok ft_ok ok3 n hn
  · exact allN_ok ft_ok ok4 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem rows : ∀ r ∈ tab, RowOK r ∧ RowN r := by decide +kernel
set_option maxRecDepth 100000 in
theorem bounds : StepBounds (tab.map IntWave.toCoef) constR15 := by
  refine stepBounds_of_check spans_nodes rows ok 27572407 5984769 (by decide +kernel) (by decide +kernel)
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01, ka20, ka10, ka11, ka02, ka01, constR15]
end FB_.R15
theorem FB15.stepBounds_R15 : StepBounds (W15b198.tableR.map IntWave.toCoef) constR15 := by
  rw [FB_.R15.tab_split]
  exact stepBounds_split _ _ FB_.R15.isSum FB_.R15.bounds
end E99Hoop.Slim.S04
end

section -- Erdos99Lean.DiamBounds
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def hexVec : Fin 2 → R2d := ![!₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]]
theorem hexVec_zero_apply_zero : hexVec 0 0 = 1 := rfl
theorem hexVec_zero_apply_one : hexVec 0 1 = 0 := rfl
theorem hexVec_one_apply_zero : hexVec 1 0 = 1 / 2 := rfl
theorem hexVec_one_apply_one : hexVec 1 1 = Real.sqrt 3 / 2 := rfl
theorem hexVec_linearIndependent : LinearIndependent ℝ hexVec := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hx : hexVec 0 ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : R2d => p 0) h
    simp only [hexVec_zero_apply_zero, PiLp.zero_apply] at h1
    exact one_ne_zero h1
  have e : hexVec = ![hexVec 0, hexVec 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [e, LinearIndependent.pair_iff' hx]
  intro a h
  have h1 := congrArg (fun p : R2d => p 1) h
  simp only [PiLp.smul_apply, smul_eq_mul, hexVec_zero_apply_one, hexVec_one_apply_one, mul_zero] at h1
  linarith
noncomputable def hexBasis : Module.Basis (Fin 2) ℝ R2d :=
  basisOfLinearIndependentOfCardEqFinrank hexVec_linearIndependent (by simp)
theorem coe_hexBasis : ⇑hexBasis = hexVec :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _
theorem exists_latPt_of_mem {g : R2d} (hg : g ∈ Submodule.span ℤ (Set.range hexBasis)) :
    ∃ p : ℤ × ℤ, latPt p = g := by
  rw [coe_hexBasis, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c, hc⟩ := hg
  refine ⟨(c 0, c 1), ?_⟩
  rw [← hc, Fin.sum_univ_two, ← Int.cast_smul_eq_zsmul ℝ (c 0), ← Int.cast_smul_eq_zsmul ℝ (c 1),
    Erdos99.plane_ext_iff]
  simp only [latPt_apply_zero, latPt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hexVec_zero_apply_zero, hexVec_zero_apply_one, hexVec_one_apply_zero, hexVec_one_apply_one]
  constructor <;> ring
theorem one_le_dist_of_mem_hexLat {g g' : R2d} (hg : g ∈ Submodule.span ℤ (Set.range hexBasis))
    (hg' : g' ∈ Submodule.span ℤ (Set.range hexBasis)) (hne : g ≠ g') : 1 ≤ dist g g' := by
  obtain ⟨p, rfl⟩ := exists_latPt_of_mem hg
  obtain ⟨q, rfl⟩ := exists_latPt_of_mem hg'
  exact one_le_dist_latPt p q (fun h => hne (by rw [h]))
theorem volume_hexFD :
    MeasureTheory.volume (ZSpan.fundamentalDomain hexBasis) = ENNReal.ofReal (Real.sqrt 3 / 2) := by
  rw [MeasureTheory.measure_congr
      (ZSpan.fundamentalDomain_ae_parallelepiped hexBasis MeasureTheory.volume),
    ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume, MeasureTheory.Measure.addHaar_parallelepiped,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    coe_hexBasis, hexVec_zero_apply_zero, hexVec_zero_apply_one, hexVec_one_apply_zero, hexVec_one_apply_one]
  congr 1
  have h3 : 0 < Real.sqrt 3 := by positivity
  rw [abs_of_pos (by linarith)]
  ring
theorem exists_translate_card (b : Module.Basis (Fin 2) ℝ R2d) {s : Set R2d} (hs : MeasurableSet s) (n : ℕ)
    (h : (n : ENNReal) * MeasureTheory.volume (ZSpan.fundamentalDomain b) < MeasureTheory.volume s) :
    ∃ x : R2d, ∃ T : Finset R2d, T.card = n + 1 ∧ (∀ g ∈ T, g ∈ Submodule.span ℤ (Set.range b)) ∧
      ∀ g ∈ T, g + x ∈ s := by
  by_contra hcon
  push Not at hcon
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hF : MeasureTheory.IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) MeasureTheory.volume :=
    ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  let f : (Submodule.span ℤ (Set.range b)).toAddSubgroup → R2d → ENNReal :=
    fun g x => s.indicator 1 (-g +ᵥ x)
  have hfm : ∀ g, Measurable (f g) := fun g =>
    (measurable_one.indicator hs).comp (measurable_const_vadd (-g))
  have hpt : ∀ x : R2d, ∑' g, f g x ≤ (n : ENNReal) := by
    intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun U => ?_
    have hsum : ∑ g ∈ U, f g x = ((U.filter
        (fun g : (Submodule.span ℤ (Set.range b)).toAddSubgroup => -g +ᵥ x ∈ s)).card : ENNReal) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [f, Set.indicator_apply, Pi.one_apply]
    rw [hsum, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    obtain ⟨g', hg'T, hg's⟩ := hcon x (V.image fun g => (((-g : (Submodule.span ℤ (Set.range b)).toAddSubgroup)) : R2d))
      (by
        rw [Finset.card_image_of_injective _ (fun a c hac => neg_injective (Subtype.val_injective hac)), hVcard])
      (fun g' hg' => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hg'
        exact (-g).2)
    obtain ⟨g, hgV, rfl⟩ := Finset.mem_image.1 hg'T
    have hgs := (Finset.mem_filter.1 (hVsub hgV)).2
    exact hg's hgs
  have h1 : MeasureTheory.volume s = ∑' g, ∫⁻ x in ZSpan.fundamentalDomain b, f g x := by
    rw [← MeasureTheory.lintegral_indicator_one hs]
    exact hF.lintegral_eq_tsum' _
  have h2 : ∑' g, ∫⁻ x in ZSpan.fundamentalDomain b, f g x =
      ∫⁻ x in ZSpan.fundamentalDomain b, ∑' g, f g x :=
    (MeasureTheory.lintegral_tsum fun g => (hfm g).aemeasurable).symm
  have h3 : ∫⁻ x in ZSpan.fundamentalDomain b, ∑' g, f g x ≤
      ∫⁻ _ in ZSpan.fundamentalDomain b, (n : ENNReal) :=
    MeasureTheory.lintegral_mono hpt
  rw [MeasureTheory.setLIntegral_const] at h3
  rw [h1, h2] at h
  exact lt_irrefl _ (lt_of_lt_of_le h h3)
theorem exists_separated_in_ball (c : R2d) {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (h : (n : ℝ) * (Real.sqrt 3 / 2) < Real.pi * r ^ 2) :
    ∃ P : Finset R2d, P.card = n + 1 ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ dist p q) ∧ ∀ p ∈ P, dist p c < r := by
  have hq : 0 < r ^ 2 * Real.pi := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) * (Real.sqrt 3 / 2) := by positivity
    have e : r ^ 2 * Real.pi = Real.pi * r ^ 2 := mul_comm _ _
    linarith
  have hvol : (n : ENNReal) * MeasureTheory.volume (ZSpan.fundamentalDomain hexBasis) <
      MeasureTheory.volume (Metric.ball c r) := by
    rw [volume_hexFD, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_lt_ofReal_iff hq]
    linarith
  obtain ⟨x, T, hT, hTL, hTs⟩ := exists_translate_card hexBasis Metric.isOpen_ball.measurableSet n hvol
  refine ⟨T.image (· + x), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective x), hT]
  · intro p hp q hq hpq
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hq
    rw [dist_add_right]
    exact one_le_dist_of_mem_hexLat (hTL g hg) (hTL g' hg') (fun e => hpq (by rw [e]))
  · intro p hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    exact Metric.mem_ball.1 (hTs g hg)
theorem exists_separated_diam_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : Finset R2d, B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      Metric.diam (B : Set R2d) ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set r := Real.sqrt (Real.sqrt 3 * n / (2 * Real.pi)) with hr_def
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Real.sqrt 3 * n / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hlt : ((n - 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2) < Real.pi * r ^ 2 := by
    rw [hr2, Nat.cast_sub hn, Nat.cast_one]
    field_simp
    nlinarith
  obtain ⟨P, hP, hsep, hball⟩ := exists_separated_in_ball 0 hr (n - 1) hlt
  have h2r : 2 * r = Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
    congr 1
    rw [mul_pow, hr2]
    field_simp
  refine ⟨P, by rw [hP]; omega, hsep, ?_⟩
  rw [← h2r]
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  intro p hp q hq
  have h1 := hball p hp
  have h2 := hball q hq
  have := dist_triangle_right p q 0
  linarith
theorem IsOptimal.diam_le_of_separated {n : ℕ} {A B : Finset R2d} (hA : IsOptimal n A) (hB : B.card = n)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) :
    Metric.diam (A : Set R2d) ≤ Metric.diam (B : Set R2d) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hcard, hmd, hmin⟩ := hA
  subst hcard
  have h := (E99.ContactMinimal.minimizer_of_sep_of_diam_le hmd hmin hB hsep hlt.le).2
  linarith
theorem IsOptimal.diam_le_sharp {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) :
    Metric.diam (A : Set R2d) ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
  have hn : 2 ≤ n := hA.1 ▸ two_le_card A hA.2.1
  obtain ⟨B, hB, hsep, hdiam⟩ := exists_separated_diam_le n (by omega)
  exact (hA.diam_le_of_separated hB hsep).trans hdiam
theorem diamUpper : DiamUpper := by
  intro n A hA
  unfold DiamUpperAt
  rw [hA.1]
  exact hA.diam_le_sharp.trans (le_add_of_nonneg_right (by positivity))
theorem IsOptimal.sqrt_sub_two_le_diam {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) :
    Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) - 2 ≤ Metric.diam (A : Set R2d) := by
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hA.2.1.1 p hp q hq hpq
  have h := E99.DensityBound.card_le_density_mul_sq A hsep
  rw [hA.1] at h
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  have hD : 0 ≤ Metric.diam (A : Set R2d) + 2 := by
    have : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
    linarith
  have h2 : 2 * Real.sqrt 3 * n / Real.pi ≤ (Metric.diam (A : Set R2d) + 2) ^ 2 := by
    rw [div_le_iff₀ hpi]
    have e : Real.pi / (2 * Real.sqrt 3) * (Metric.diam (A : Set R2d) + 2) ^ 2 * (2 * Real.sqrt 3) =
        (Metric.diam (A : Set R2d) + 2) ^ 2 * Real.pi := by
      field_simp
    have k := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)
    rw [e] at k
    linarith
  have k := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq hD] at k
  linarith
theorem IsOptimal.abs_diam_sub_le_two {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) :
    |Metric.diam (A : Set R2d) - Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)| ≤ 2 := by
  have h1 := hA.diam_le_sharp
  have h2 := hA.sqrt_sub_two_le_diam
  rw [abs_le]
  constructor <;> linarith
theorem tendsto_diam_div_sqrt {ν : ℕ → ℕ} {A : ℕ → Finset R2d}
    (hν : Filter.Tendsto ν Filter.atTop Filter.atTop) (hA : ∀ k, IsOptimal (ν k) (A k)) :
    Filter.Tendsto (fun k => Metric.diam (A k : Set R2d) / Real.sqrt (2 * Real.sqrt 3 * (ν k : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  set S := fun k : ℕ => Real.sqrt (2 * Real.sqrt 3 * (ν k : ℝ) / Real.pi) with hS
  have hc : 0 < 2 * Real.sqrt 3 / Real.pi := by positivity
  have hSt : Filter.Tendsto S Filter.atTop Filter.atTop := by
    have e : S = fun k : ℕ => Real.sqrt (2 * Real.sqrt 3 / Real.pi * (ν k : ℝ)) := by
      funext k
      show Real.sqrt (2 * Real.sqrt 3 * (ν k : ℝ) / Real.pi) = Real.sqrt (2 * Real.sqrt 3 / Real.pi * (ν k : ℝ))
      rw [div_mul_eq_mul_div]
    rw [e]
    exact Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.comp hν))
  have hinv : Filter.Tendsto (fun k => 2 / S k) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hSt
  have hpos : ∀ᶠ k in Filter.atTop, 0 < S k := hSt.eventually (Filter.eventually_gt_atTop 0)
  have hlow : Filter.Tendsto (fun k => 1 - 2 / S k) Filter.atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with k hk
    rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne', one_mul]
    exact (hA k).sqrt_sub_two_le_diam
  · filter_upwards [hpos] with k hk
    rw [div_le_one hk]
    exact (hA k).diam_le_sharp
theorem isCaseH_of_lexMin_seq_P11 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq hZ4 hZ5 hK5 diamUpper hRF hIso hBar hMono hν hA hδ
theorem caseH_of_not_G3oLex_P11 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex hZ4 hZ5 hK5 diamUpper hRF hIso hBar hMono hG
end Erdos99Lean
end
