import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.HoleDetour
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail

/-!
# Coarse Maximal Filled Clusters, Thickened Component Bound, Radius `R_z` Tail (Q7), and Coarse Detours

Pure Mathlib (finite sums only, no MeasureTheory):
1. Translation equivariance for `HoleDetour` (`fourNhbd`, `fillHoles`, `outerBdry`) and `l1Adj` bridge.
2. Coarse-torus maximal filled clusters `coarseMaxFilled`, `coarseOuterRep`, `U_thick`,
   Bridge Lemma (`coarseMaxFilled_bridge_step24`), and `U_thick_comp_diam_le`.
3. Reusable stretched-exponential dyadic sum and finite-sum moment-bound utilities.
4. Local cluster radius `coarseRadius` / `radiusR`, stretched-exponential tail `radius_tail_Q7`,
   and uniform moment bounds `radius_moment_bound`.
-/

/-! ## Section 1: HoleDetour Translation Equivariance and `l1Adj` Bridge -/

lemma projFrom_zero (d m : ℕ) (a : TPt d m) : projFrom d m a 0 = a := by
  funext i; simp [projFrom]

lemma torusDist_projFrom_zero {d m : ℕ} [NeZero m] (a : TPt d m) (x : TreeSparsity.ZPt d)
    (hx : TreeSparsity.linfDist 0 x ≤ m / 4) :
    torusDist d m a (projFrom d m a x) = TreeSparsity.linfDist 0 x := by
  have h := torusDist_projFrom_eq a 0 x (by simp [TreeSparsity.linfDist_self]) hx
  rwa [projFrom_zero] at h

lemma natAbs_liftFrom_le {d m : ℕ} (a x : TPt d m) (i : Fin d) :
    (liftFrom d m a x i).natAbs ≤ torusDist d m a x := by
  rw [← linfDist_zero_liftFrom d m a x]
  simpa [TreeSparsity.linfDist] using
    le_sup (f := fun j : Fin d => ((0 : TreeSparsity.ZPt d) j - liftFrom d m a x j).natAbs) (mem_univ i)

lemma fourNhbd_translate {d : ℕ} (S : Finset (HoleDetour.ZPt d)) (t : HoleDetour.ZPt d) :
    HoleDetour.fourNhbd (S.image (· + t)) = (HoleDetour.fourNhbd S).image (· + t) := by
  ext z; simp only [HoleDetour.mem_fourNhbd_iff, mem_image]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hdist⟩; refine ⟨z - t, ⟨x, hx, ?_⟩, sub_add_cancel z t⟩
    rwa [show HoleDetour.linfDist x (z - t) = HoleDetour.linfDist (x + t) z by
      unfold HoleDetour.linfDist; congr 1; funext i; simp [sub_eq_add_neg]; ring_nf]
  · rintro ⟨y, ⟨x, hx, hdist⟩, rfl⟩; refine ⟨x + t, ⟨x, hx, rfl⟩, ?_⟩
    rwa [show HoleDetour.linfDist (x + t) (y + t) = HoleDetour.linfDist x y by
      unfold HoleDetour.linfDist; congr 1; funext i; simp]

private lemma walkEnd_add_const {d : ℕ} (y t : HoleDetour.ZPt d) (w : List (Fin d × Bool)) :
    HoleDetour.walkEnd (y + t) w = HoleDetour.walkEnd y w + t := by
  induction w generalizing y with
  | nil => rfl
  | cons s r ih =>
    simp only [HoleDetour.walkEnd,
      show y + t + HoleDetour.stepDir s = y + HoleDetour.stepDir s + t by funext i; simp; ring]
    exact ih _

private lemma walkStaysIn_translate {d : ℕ} (D : Finset (HoleDetour.ZPt d)) (t y : HoleDetour.ZPt d)
    (w : List (Fin d × Bool)) :
    HoleDetour.walkStaysIn (fun z => z ∉ D.image (· + t)) (y + t) w ↔
      HoleDetour.walkStaysIn (fun z => z ∉ D) y w := by
  induction w generalizing y with
  | nil =>
    simp only [HoleDetour.walkStaysIn, mem_image, not_exists, not_and]
    exact ⟨fun h hy => h y hy rfl, fun h x hx hxt => h (add_right_cancel hxt ▸ hx)⟩
  | cons s r ih =>
    simp only [HoleDetour.walkStaysIn,
      show y + t + HoleDetour.stepDir s = y + HoleDetour.stepDir s + t by funext i; simp; ring, ih]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun hy => h1 (mem_image_of_mem _ hy), h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun hy => by rcases mem_image.mp hy with ⟨x, hx, hxt⟩; exact h1 (add_right_cancel hxt ▸ hx), h2⟩⟩

lemma fillHoles_translate {d : ℕ} (hd : 2 ≤ d) (D : Finset (HoleDetour.ZPt d)) (t : HoleDetour.ZPt d) :
    HoleDetour.fillHoles (D.image (· + t)) = (HoleDetour.fillHoles D).image (· + t) := by
  have hiff : ∀ y : HoleDetour.ZPt d, HoleDetour.inExterior (D.image (· + t)) (y + t) ↔ HoleDetour.inExterior D y := fun y => by
    constructor
    · rintro ⟨w, hws, htop⟩; refine ⟨w, (walkStaysIn_translate D t y w).mp hws, fun x hx i => ?_⟩
      have h := htop (x + t) (mem_image_of_mem _ hx) i; rw [walkEnd_add_const] at h; simp only [Pi.add_apply] at h; omega
    · rintro ⟨w, hws, htop⟩; refine ⟨w, (walkStaysIn_translate D t y w).mpr hws, fun _ hx' i => ?_⟩
      rcases mem_image.mp hx' with ⟨x, hx, rfl⟩; rw [walkEnd_add_const]; have := htop x hx i; simp only [Pi.add_apply]; omega
  ext z; constructor
  · intro hz; refine mem_image.mpr ⟨z - t, ?_, sub_add_cancel z t⟩
    by_contra hnot; have hext := (hiff (z - t)).mpr ((HoleDetour.not_mem_fillHoles_iff hd D (z - t)).mp hnot)
    rw [sub_add_cancel] at hext; exact ((HoleDetour.not_mem_fillHoles_iff hd (D.image (· + t)) z).mpr hext) hz
  · intro hz; rcases mem_image.mp hz with ⟨y, hy, rfl⟩; by_contra hnot
    exact ((HoleDetour.not_mem_fillHoles_iff hd D y).mpr ((hiff y).mp ((HoleDetour.not_mem_fillHoles_iff hd (D.image (· + t)) (y + t)).mp hnot))) hy

lemma outerBdry_translate {d : ℕ} (H : Finset (HoleDetour.ZPt d)) (t : HoleDetour.ZPt d) :
    HoleDetour.outerBdry (H.image (· + t)) = (HoleDetour.outerBdry H).image (· + t) := by
  ext z; simp only [HoleDetour.mem_outerBdry_iff, mem_image]; constructor
  · rintro ⟨hznot, _, ⟨x, hx, rfl⟩, s, rfl⟩
    refine ⟨x + HoleDetour.stepDir s, ⟨fun hmem => hznot ⟨x + HoleDetour.stepDir s, hmem, by funext i; simp; ring⟩, x, hx, s, rfl⟩, by funext i; simp; ring⟩
  · rintro ⟨_, ⟨hynot, x, hx, s, rfl⟩, rfl⟩
    exact ⟨fun ⟨w, hw, hwt⟩ => hynot (add_right_cancel hwt ▸ hw), x + t, ⟨x, hx, rfl⟩, s, by funext i; simp; ring⟩

lemma hole_l1Adj_iff_nash {d : ℕ} {u v : HoleDetour.ZPt d} :
    HoleDetour.l1Adj u v ↔ LatticeNash.l1Adj d u v := by
  rw [LatticeNash.l1Adj_iff_exists_eVec]; constructor
  · rintro ⟨⟨i, b⟩, rfl⟩; cases b
    · exact ⟨i, Or.inr (by funext j; by_cases h : j = i <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, h])⟩
    · exact ⟨i, Or.inl (by funext j; by_cases h : j = i <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, h])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨(i, true), by funext j; by_cases h : j = i <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, h]⟩
    · exact ⟨(i, false), by funext j; by_cases h : j = i <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, h]⟩

/-! ## Section 2: Coarse-Torus Maximal Filled Clusters, `U_thick`, and Bridge Lemma -/

open Classical in
noncomputable def filledOfComp (d m : ℕ) (C : Finset (TPt d m)) : Finset (TPt d m) :=
  if hC : C.Nonempty then
    let a := hC.choose
    (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a)))).image (projFrom d m a)
  else ∅

open Classical in
noncomputable def coarseAllFilled (d m : ℕ) (D : Finset (TPt d m)) : Finset (Finset (TPt d m)) :=
  D.image (fun x => filledOfComp d m (torusStepComp d m 8 D x))

open Classical in
noncomputable def coarseMaxFilled (d m : ℕ) (D : Finset (TPt d m)) : Finset (Finset (TPt d m)) :=
  (coarseAllFilled d m D).filter (fun H => ∀ H' ∈ coarseAllFilled d m D, H ⊆ H' → H' = H)

open Classical in
noncomputable def coarseOuterRepOfComp (d m : ℕ) (hd : 1 ≤ d) (C : Finset (TPt d m)) : TPt d m :=
  if hC : C.Nonempty then
    let a := hC.choose
    projFrom d m a (HoleDetour.filledRep hd (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a)))))
  else 0

open Classical in
noncomputable def coarseOuterRep (d m : ℕ) (hd : 1 ≤ d) (D H : Finset (TPt d m)) : TPt d m :=
  if h : ∃ x ∈ D, filledOfComp d m (torusStepComp d m 8 D x) = H then
    coarseOuterRepOfComp d m hd (torusStepComp d m 8 D h.choose)
  else 0

open Classical in
noncomputable def U_thick (d m : ℕ) [NeZero m] (D : Finset (TPt d m)) : Finset (TPt d m) :=
  (coarseMaxFilled d m D).biUnion (fun H => H.biUnion (fun y => univ.filter (fun z : TPt d m => torusDist d m y z ≤ 3)))

lemma mem_coarseAllFilled_iff {d m : ℕ} {D H : Finset (TPt d m)} :
    H ∈ coarseAllFilled d m D ↔ ∃ x ∈ D, filledOfComp d m (torusStepComp d m 8 D x) = H := by
  unfold coarseAllFilled; exact mem_image

lemma mem_coarseMaxFilled_iff {d m : ℕ} {D H : Finset (TPt d m)} :
    H ∈ coarseMaxFilled d m D ↔
      H ∈ coarseAllFilled d m D ∧ ∀ H' ∈ coarseAllFilled d m D, H ⊆ H' → H' = H := by
  unfold coarseMaxFilled; exact mem_filter

lemma mem_U_thick_iff {d m : ℕ} [NeZero m] {D : Finset (TPt d m)} {z : TPt d m} :
    z ∈ U_thick d m D ↔ ∃ H ∈ coarseMaxFilled d m D, ∃ y ∈ H, torusDist d m y z ≤ 3 := by
  unfold U_thick; simp only [mem_biUnion, mem_filter, mem_univ, true_and]

open Classical in
lemma filledOfComp_eq_lift_at {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m) {C : Finset (TPt d m)} (hC : C.Nonempty)
    (hdiam : diamTorus d m C < m / 100) (z₀ : TPt d m) (hz₀ : ∀ x ∈ C, torusDist d m z₀ x ≤ m / 8) :
    filledOfComp d m C = (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m z₀)))).image (projFrom d m z₀) ∧
    (∀ y ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m z₀))), TreeSparsity.linfDist 0 y ≤ m / 8 + 4) := by
  have : NeZero m := ⟨by omega⟩
  let a := hC.choose; have ha : a ∈ C := hC.choose_spec
  let t := liftFrom d m z₀ a
  have hshift : C.image (liftFrom d m z₀) = (C.image (liftFrom d m a)).image (· + t) := by
    ext y; simp only [mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨liftFrom d m a x, ⟨x, hx, rfl⟩,
        (liftFrom_shift z₀ a x (hz₀ a ha) (le_trans (torusDist_le_diamTorus ha hx) (by omega)) (by omega)).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, liftFrom_shift z₀ a x (hz₀ a ha) (le_trans (torusDist_le_diamTorus ha hx) (by omega)) (by omega)⟩
  have hfh : HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m z₀))) =
      (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a)))).image (· + t) := by
    rw [hshift, fourNhbd_translate, fillHoles_translate hd]
  constructor
  · simp only [filledOfComp, hC, ↓reduceDIte]; rw [hfh, image_image]
    exact image_congr (fun y _ => (projFrom_add_liftFrom z₀ a y).symm)
  · intro y hy
    let D' := HoleDetour.fourNhbd (C.image (liftFrom d m z₀))
    have hD'ne : D'.Nonempty := ⟨liftFrom d m z₀ a,
      (HoleDetour.mem_fourNhbd_iff _ _).mpr ⟨liftFrom d m z₀ a, mem_image_of_mem _ ha, by simp [HoleDetour.linfDist_self]⟩⟩
    have hrect := (HoleDetour.mem_rectBox_iff _ _ _).mp (HoleDetour.fillHoles_subset_bbox D' hD'ne hy)
    have hD'bnd : ∀ u ∈ D', ∀ i : Fin d, -((m / 8 + 4 : ℕ) : ℤ) ≤ u i ∧ u i ≤ ((m / 8 + 4 : ℕ) : ℤ) := by
      intro u hu i; obtain ⟨v, hv, hvu⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      have h0v : TreeSparsity.linfDist 0 (liftFrom d m z₀ x) ≤ m / 8 := by rw [linfDist_zero_liftFrom]; exact hz₀ x hx
      have h1 : (liftFrom d m z₀ x i).natAbs ≤ m / 8 :=
        le_trans (by simpa [TreeSparsity.linfDist] using le_sup (f := fun j : Fin d => ((0 : TreeSparsity.ZPt d) j - liftFrom d m z₀ x j).natAbs) (mem_univ i)) h0v
      have h2 : (liftFrom d m z₀ x i - u i).natAbs ≤ 4 :=
        le_trans (le_sup (f := fun j : Fin d => (liftFrom d m z₀ x j - u j).natAbs) (mem_univ i)) hvu
      omega
    unfold TreeSparsity.linfDist; rw [Finset.sup_le_iff]; intro i _
    have hlo : -((m / 8 + 4 : ℕ) : ℤ) ≤ HoleDetour.bboxMin D' hD'ne i := le_inf' hD'ne _ (fun u hu => (hD'bnd u hu i).1)
    have hhi : HoleDetour.bboxMax D' hD'ne i ≤ ((m / 8 + 4 : ℕ) : ℤ) := sup'_le hD'ne _ (fun u hu => (hD'bnd u hu i).2)
    have hyi := hrect i; simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]; omega

open Classical in
lemma subset_filledOfComp {d m : ℕ} (hm : 200 ≤ m) {C : Finset (TPt d m)} : C ⊆ filledOfComp d m C := by
  have : NeZero m := ⟨by omega⟩; intro x hx
  have hC : C.Nonempty := ⟨x, hx⟩; simp only [filledOfComp, hC, ↓reduceDIte]
  refine mem_image.mpr ⟨liftFrom d m hC.choose x, HoleDetour.subset_fillHoles _ ?_, projFrom_liftFrom d m hC.choose x⟩
  exact (HoleDetour.mem_fourNhbd_iff _ _).mpr ⟨liftFrom d m hC.choose x, mem_image_of_mem _ hx, by simp [HoleDetour.linfDist_self]⟩

open Classical in
lemma filledOfComp_diam_le {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m) {C : Finset (TPt d m)} (hC : C.Nonempty)
    (hdiam : diamTorus d m C < m / 100) :
    diamTorus d m (filledOfComp d m C) ≤ diamTorus d m C + 8 ∧
    ∀ a ∈ C, ∀ y ∈ filledOfComp d m C, torusDist d m a y ≤ diamTorus d m C + 4 := by
  have : NeZero m := ⟨by omega⟩
  have hrad : ∀ a ∈ C, ∀ y ∈ filledOfComp d m C, torusDist d m a y ≤ diamTorus d m C + 4 := by
    intro a ha y hy
    have hz : ∀ x ∈ C, torusDist d m a x ≤ m / 8 := fun x hx => le_trans (torusDist_le_diamTorus ha hx) (by omega)
    obtain ⟨heq, _⟩ := filledOfComp_eq_lift_at hd hm hC hdiam a hz
    rw [heq] at hy; obtain ⟨yZ, hyZ, rfl⟩ := mem_image.mp hy
    let D' := HoleDetour.fourNhbd (C.image (liftFrom d m a))
    have hD'ne : D'.Nonempty := ⟨0, (HoleDetour.mem_fourNhbd_iff _ _).mpr
      ⟨0, by rw [← liftFrom_self d m a]; exact mem_image_of_mem _ ha, by simp [HoleDetour.linfDist_self]⟩⟩
    have hrect := (HoleDetour.mem_rectBox_iff _ _ _).mp (HoleDetour.fillHoles_subset_bbox D' hD'ne hyZ)
    have hD'b : ∀ u ∈ D', ∀ i : Fin d, (u i).natAbs ≤ diamTorus d m C + 4 := fun u hu i => by
      obtain ⟨v, hv, hvu⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hu; obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      have h1 : (liftFrom d m a x i).natAbs ≤ diamTorus d m C :=
        (natAbs_liftFrom_le a x i).trans (torusDist_le_diamTorus ha hx)
      have h2 : (liftFrom d m a x i - u i).natAbs ≤ 4 :=
        le_trans (le_sup (f := fun j : Fin d => (liftFrom d m a x j - u j).natAbs) (mem_univ i)) hvu
      omega
    have hyZ_rad : TreeSparsity.linfDist 0 yZ ≤ diamTorus d m C + 4 := by
      unfold TreeSparsity.linfDist; rw [Finset.sup_le_iff]; intro i _
      have hlo : -((diamTorus d m C + 4 : ℕ) : ℤ) ≤ HoleDetour.bboxMin D' hD'ne i :=
        le_inf' hD'ne _ (fun u hu => by have := hD'b u hu i; omega)
      have hhi : HoleDetour.bboxMax D' hD'ne i ≤ ((diamTorus d m C + 4 : ℕ) : ℤ) :=
        sup'_le hD'ne _ (fun u hu => by have := hD'b u hu i; omega)
      have := hrect i; simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]; omega
    rw [torusDist_projFrom_zero a yZ (by omega)]
    exact hyZ_rad
  refine ⟨?_, hrad⟩
  let a := hC.choose; have ha : a ∈ C := hC.choose_spec
  have hz : ∀ x ∈ C, torusDist d m a x ≤ m / 8 := fun x hx => le_trans (torusDist_le_diamTorus ha hx) (by omega)
  obtain ⟨heq, hbnd⟩ := filledOfComp_eq_lift_at hd hm hC hdiam a hz
  let CZ := C.image (liftFrom d m a); let D' := HoleDetour.fourNhbd CZ
  have hCZne : CZ.Nonempty := ⟨liftFrom d m a a, mem_image_of_mem _ ha⟩
  have hD'ne : D'.Nonempty := ⟨liftFrom d m a a,
    (HoleDetour.mem_fourNhbd_iff _ _).mpr ⟨_, mem_image_of_mem _ ha, by simp [HoleDetour.linfDist_self]⟩⟩
  unfold diamTorus; rw [Finset.sup_le_iff]; intro u hu; rw [Finset.sup_le_iff]; intro v hv
  rw [heq] at hu hv; obtain ⟨uZ, huZ, rfl⟩ := mem_image.mp hu; obtain ⟨vZ, hvZ, rfl⟩ := mem_image.mp hv
  rw [torusDist_projFrom_eq a uZ vZ (le_trans (hbnd uZ huZ) (by omega)) (le_trans (hbnd vZ hvZ) (by omega))]
  have hru := (HoleDetour.mem_rectBox_iff _ _ _).mp (HoleDetour.fillHoles_subset_bbox D' hD'ne huZ)
  have hrv := (HoleDetour.mem_rectBox_iff _ _ _).mp (HoleDetour.fillHoles_subset_bbox D' hD'ne hvZ)
  unfold TreeSparsity.linfDist; rw [Finset.sup_le_iff]; intro i _
  have hlo : HoleDetour.bboxMin CZ hCZne i - 4 ≤ HoleDetour.bboxMin D' hD'ne i := le_inf' hD'ne _ (fun w hw => by
    obtain ⟨q, hq, hqw⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hw
    have h1 : HoleDetour.bboxMin CZ hCZne i ≤ q i := inf'_le (f := fun p : HoleDetour.ZPt d => p i) hq
    have h2 : (q i - w i).natAbs ≤ 4 := le_trans (le_sup (f := fun j => (q j - w j).natAbs) (mem_univ i)) hqw; omega)
  have hhi : HoleDetour.bboxMax D' hD'ne i ≤ HoleDetour.bboxMax CZ hCZne i + 4 := sup'_le hD'ne _ (fun w hw => by
    obtain ⟨q, hq, hqw⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hw
    have h1 : q i ≤ HoleDetour.bboxMax CZ hCZne i := le_sup' (f := fun p : HoleDetour.ZPt d => p i) hq
    have h2 : (q i - w i).natAbs ≤ 4 := le_trans (le_sup (f := fun j => (q j - w j).natAbs) (mem_univ i)) hqw; omega)
  obtain ⟨q1, hq1, hmin⟩ := exists_mem_eq_inf' hCZne (fun q : HoleDetour.ZPt d => q i)
  obtain ⟨q2, hq2, hmax⟩ := exists_mem_eq_sup' hCZne (fun q : HoleDetour.ZPt d => q i)
  obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hq1; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hq2
  have hspan : (liftFrom d m a x2 i - liftFrom d m a x1 i).natAbs ≤ diamTorus d m C := by
    have hle := le_sup (f := fun j => (liftFrom d m a x2 j - liftFrom d m a x1 j).natAbs) (mem_univ i)
    change (liftFrom d m a x2 i - liftFrom d m a x1 i).natAbs ≤ TreeSparsity.linfDist (liftFrom d m a x2) (liftFrom d m a x1) at hle
    rw [linfDist_liftFrom_eq a x2 x1 (le_trans (torusDist_le_diamTorus ha hx2) (by omega))
      (le_trans (torusDist_le_diamTorus ha hx1) (by omega))] at hle
    exact hle.trans (torusDist_le_diamTorus hx2 hx1)
  have hu1 := hru i; have hv1 := hrv i
  change HoleDetour.bboxMin CZ hCZne i = liftFrom d m a x1 i at hmin
  change HoleDetour.bboxMax CZ hCZne i = liftFrom d m a x2 i at hmax
  change (uZ i - vZ i).natAbs ≤ diamTorus d m C + 8
  omega

open Classical in
private lemma fourNhbd_lift_connected {d m : ℕ} (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (x₀ z₀ : TPt d m) (hx₀ : x₀ ∈ D) (hz₀ : ∀ x ∈ torusStepComp d m 8 D x₀, torusDist d m z₀ x ≤ m / 8) :
    let CZ := (torusStepComp d m 8 D x₀).image (liftFrom d m z₀)
    ∀ u ∈ HoleDetour.fourNhbd CZ, ∀ v ∈ HoleDetour.fourNhbd CZ,
      ∃ w : List (Fin d × Bool), HoleDetour.walkStaysIn (fun y => y ∈ HoleDetour.fourNhbd CZ) u w ∧ HoleDetour.walkEnd u w = v := by
  have : NeZero m := ⟨by omega⟩
  let C := torusStepComp d m 8 D x₀; let CZ := C.image (liftFrom d m z₀)
  have hcomp_eq : HoleDetour.step8Comp CZ (liftFrom d m z₀ x₀) = CZ := by
    ext q; simp only [HoleDetour.step8Comp, mem_filter]; constructor
    · exact fun h => h.1
    · intro hq; refine ⟨hq, ?_⟩
      obtain ⟨y, hyC, rfl⟩ := mem_image.mp hq
      have hrel : torusStepRel d m 8 D x₀ y := (mem_torusStepComp_iff.mp hyC).2
      obtain ⟨L, hLp, hLh, hLl⟩ := exists_torusStepPath_of_rel hx₀ hrel
      have hLC : ∀ v ∈ L, v ∈ C := fun v hv => by
        have haux : ∀ M : List (TPt d m), IsTorusStepPath d m 8 D M → (∃ a, M.head? = some a ∧ a ∈ C) → ∀ v ∈ M, v ∈ C := by
          intro M hMp ⟨a, ha, haC⟩; induction M generalizing a with
          | nil => simp [IsTorusStepPath] at hMp
          | cons p rest ih =>
            simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
            cases rest with
            | nil => intro v hv; simp at hv; subst hv; exact haC
            | cons r rs =>
              have hrC : r ∈ C := by
                have hp' : torusStepRel d m 8 D x₀ p := (mem_torusStepComp_iff.mp haC).2
                have hrD : r ∈ D := isTorusStepPath_mem hMp.2.2 r List.mem_cons_self
                exact mem_torusStepComp_iff.mpr ⟨hrD, Relation.EqvGen.trans _ _ _ hp' (Relation.EqvGen.rel p r ⟨hMp.1, hrD, hMp.2.1⟩)⟩
              intro v hv; rcases List.mem_cons.mp hv with rfl | hrest; exact haC; exact ih hMp.2.2 r rfl hrC v hrest
        exact haux L hLp ⟨x₀, hLh, mem_torusStepComp_self hx₀⟩ v hv
      have hrelL : ∀ M : List (TPt d m), IsTorusStepPath d m 8 D M → (∀ v ∈ M, v ∈ C) →
          ∀ a b, M.head? = some a → M.getLast? = some b → HoleDetour.step8Rel CZ (liftFrom d m z₀ a) (liftFrom d m z₀ b) := by
        intro M hMp hMC; induction M with
        | nil => simp [IsTorusStepPath] at hMp
        | cons p rest ih =>
          intro a b hh hl; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          cases rest with
          | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact Relation.EqvGen.refl _
          | cons r rs =>
            rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hl
            have hpC : p ∈ C := hMC p List.mem_cons_self
            have hrC : r ∈ C := hMC r (List.mem_cons_of_mem p List.mem_cons_self)
            have hstep : HoleDetour.linfDist (liftFrom d m z₀ p) (liftFrom d m z₀ r) ≤ 8 := by
              change TreeSparsity.linfDist (liftFrom d m z₀ p) (liftFrom d m z₀ r) ≤ 8
              rw [linfDist_liftFrom_eq z₀ p r (le_trans (hz₀ p hpC) (by omega)) (le_trans (hz₀ r hrC) (by omega))]; exact hMp.2.1
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨mem_image_of_mem _ hpC, mem_image_of_mem _ hrC, hstep⟩)
              (ih hMp.2.2 (fun v hv => hMC v (List.mem_cons_of_mem p hv)) r b rfl hl)
      exact hrelL L hLp hLC x₀ y hLh hLl
  have hconn := HoleDetour.fourNhbd_step8Comp_connected CZ (liftFrom d m z₀ x₀)
  rw [hcomp_eq] at hconn
  exact hconn

open Classical in
theorem coarseMaxFilled_pairwise_disjoint {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {H₁ H₂ : Finset (TPt d m)} (h1 : H₁ ∈ coarseMaxFilled d m D) (h2 : H₂ ∈ coarseMaxFilled d m D) (hne : H₁ ≠ H₂) :
    Disjoint H₁ H₂ := by
  have : NeZero m := ⟨by omega⟩
  rw [disjoint_left]; intro zstar hz1 hz2
  have h1a := (mem_coarseMaxFilled_iff.mp h1).1; have h2a := (mem_coarseMaxFilled_iff.mp h2).1
  obtain ⟨x₁, hx₁D, rfl⟩ := mem_coarseAllFilled_iff.mp h1a; obtain ⟨x₂, hx₂D, rfl⟩ := mem_coarseAllFilled_iff.mp h2a
  let C₁ := torusStepComp d m 8 D x₁; let C₂ := torusStepComp d m 8 D x₂
  have hdiam1 : diamTorus d m C₁ < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x₁ ha) (torusStepComp_mono (by omega : 8 ≤ 24) D x₁ hb)) (hsmall x₁)
  have hdiam2 : diamTorus d m C₂ < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x₂ ha) (torusStepComp_mono (by omega : 8 ≤ 24) D x₂ hb)) (hsmall x₂)
  have hC1_ne : C₁.Nonempty := ⟨x₁, mem_torusStepComp_self hx₁D⟩; have hC2_ne : C₂.Nonempty := ⟨x₂, mem_torusStepComp_self hx₂D⟩
  have hC_disj : Disjoint C₁ C₂ := by
    rcases torusStepComp_eq_or_disjoint D x₁ x₂ (R := 8) with heq | hd'
    · exact absurd (congrArg (filledOfComp d m) heq) hne
    · exact hd'
  have hz1_C1 : ∀ x ∈ C₁, torusDist d m zstar x ≤ m / 8 := fun x hx => by
    rw [torusDist_comm]; exact le_trans ((filledOfComp_diam_le hd hm hC1_ne hdiam1).2 x hx zstar hz1) (by omega)
  have hz2_C2 : ∀ x ∈ C₂, torusDist d m zstar x ≤ m / 8 := fun x hx => by
    rw [torusDist_comm]; exact le_trans ((filledOfComp_diam_le hd hm hC2_ne hdiam2).2 x hx zstar hz2) (by omega)
  obtain ⟨heq1, hbnd1⟩ := filledOfComp_eq_lift_at hd hm hC1_ne hdiam1 zstar hz1_C1
  obtain ⟨heq2, hbnd2⟩ := filledOfComp_eq_lift_at hd hm hC2_ne hdiam2 zstar hz2_C2
  let D₁ := HoleDetour.fourNhbd (C₁.image (liftFrom d m zstar))
  let D₂ := HoleDetour.fourNhbd (C₂.image (liftFrom d m zstar))
  have hD_disj : Disjoint D₁ D₂ := by
    rw [disjoint_left]; intro q hq1 hq2
    obtain ⟨u, hu, huq⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hq1; obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨v, hv, hvq⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hq2; obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    have hsep := torusStepComp_sep hC_disj ha hb
    have hlinf : HoleDetour.linfDist (liftFrom d m zstar a) (liftFrom d m zstar b) = torusDist d m a b :=
      linfDist_liftFrom_eq zstar a b (le_trans (hz1_C1 a ha) (by omega)) (le_trans (hz2_C2 b hb) (by omega))
    have htri := HoleDetour.linfDist_triangle (liftFrom d m zstar a) q (liftFrom d m zstar b)
    rw [HoleDetour.linfDist_comm q] at htri; omega
  rcases HoleDetour.fillHoles_disjoint_or_nested hd D₁ D₂ hD_disj
      (fourNhbd_lift_connected hm x₁ zstar hx₁D hz1_C1)
      (fourNhbd_lift_connected hm x₂ zstar hx₂D hz2_C2) with hd' | hsub12 | hsub21
  · rw [heq1] at hz1; rw [heq2] at hz2
    obtain ⟨q1, hq1, hq1e⟩ := mem_image.mp hz1; obtain ⟨q2, hq2, hq2e⟩ := mem_image.mp hz2
    have hqeq : q1 = q2 := by
      have h1' := liftFrom_projFrom zstar q1 (by have := hbnd1 q1 hq1; omega)
      have h2' := liftFrom_projFrom zstar q2 (by have := hbnd2 q2 hq2; omega)
      rw [← h1', ← h2', hq1e, hq2e]
    exact disjoint_left.mp hd' hq1 (hqeq ▸ hq2)
  · have hsub : filledOfComp d m C₁ ⊆ filledOfComp d m C₂ := by rw [heq1, heq2]; exact image_subset_image hsub12
    exact hne ((mem_coarseMaxFilled_iff.mp h1).2 _ h2a hsub).symm
  · have hsub : filledOfComp d m C₂ ⊆ filledOfComp d m C₁ := by rw [heq1, heq2]; exact image_subset_image hsub21
    exact hne ((mem_coarseMaxFilled_iff.mp h2).2 _ h1a hsub)

open Classical in
theorem mem_coarseMaxFilled_of_mem_D {d m : ℕ} (hm : 200 ≤ m) {D : Finset (TPt d m)} {x : TPt d m} (hx : x ∈ D) :
    ∃ H ∈ coarseMaxFilled d m D, x ∈ H := by
  have hH : filledOfComp d m (torusStepComp d m 8 D x) ∈ coarseAllFilled d m D :=
    mem_coarseAllFilled_iff.mpr ⟨x, hx, rfl⟩
  let S := (coarseAllFilled d m D).filter (fun K => filledOfComp d m (torusStepComp d m 8 D x) ⊆ K)
  obtain ⟨M, hM, hMmax⟩ := exists_max_image S card ⟨_, mem_filter.mpr ⟨hH, Subset.refl _⟩⟩
  refine ⟨M, mem_coarseMaxFilled_iff.mpr ⟨(mem_filter.mp hM).1, fun K hKa hMK => ?_⟩,
    (mem_filter.mp hM).2 (subset_filledOfComp hm (mem_torusStepComp_self hx))⟩
  exact (eq_of_subset_of_card_le hMK (hMmax K (mem_filter.mpr ⟨hKa, (mem_filter.mp hM).2.trans hMK⟩))).symm

open Classical in
lemma coarseOuterRep_spec {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {H : Finset (TPt d m)} (hH : H ∈ coarseMaxFilled d m D) :
    ∃ x ∈ D, filledOfComp d m (torusStepComp d m 8 D x) = H ∧
      (∀ w : TPt d m, torusDist d m (coarseOuterRep d m (by omega) D H) w ≤ 1 → w ∉ D) ∧
      (∀ z ∈ H, torusDist d m z (coarseOuterRep d m (by omega) D H) ≤ diamTorus d m H + 1) := by
  have : NeZero m := ⟨by omega⟩
  have hex : ∃ x ∈ D, filledOfComp d m (torusStepComp d m 8 D x) = H :=
    mem_coarseAllFilled_iff.mp (mem_coarseMaxFilled_iff.mp hH).1
  let x₀ := hex.choose; have hx₀D : x₀ ∈ D := hex.choose_spec.1
  have hHeq : filledOfComp d m (torusStepComp d m 8 D x₀) = H := hex.choose_spec.2
  let C := torusStepComp d m 8 D x₀; have hCne : C.Nonempty := ⟨x₀, mem_torusStepComp_self hx₀D⟩
  have hdiamC : diamTorus d m C < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x₀ ha) (torusStepComp_mono (by omega : 8 ≤ 24) D x₀ hb)) (hsmall x₀)
  let a := hCne.choose; have haC : a ∈ C := hCne.choose_spec
  let rZ := HoleDetour.filledRep (by omega : 1 ≤ d) (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a))))
  have hCne' : (torusStepComp d m 8 D x₀).Nonempty := hCne
  have hrep_eq : coarseOuterRep d m (by omega) D H = projFrom d m a rZ := by
    simp only [coarseOuterRep, hex, ↓reduceDIte, coarseOuterRepOfComp, show (torusStepComp d m 8 D hex.choose).Nonempty from hCne']; rfl
  have hrZ_mem : rZ ∈ HoleDetour.outerBdry (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a)))) :=
    HoleDetour.filledRep_mem_outerBdry (by omega)
      ⟨0, HoleDetour.subset_fillHoles _ ((HoleDetour.mem_fourNhbd_iff _ _).mpr
        ⟨0, by rw [← liftFrom_self d m a]; exact mem_image_of_mem _ haC, by simp [HoleDetour.linfDist_self]⟩)⟩
  obtain ⟨hr_not, yZ, hyZ, s, hsr⟩ := (HoleDetour.mem_outerBdry_iff _ _).mp hrZ_mem
  have hyH : projFrom d m a yZ ∈ H := by
    rw [← hHeq]; simp only [filledOfComp, hCne', ↓reduceDIte]; exact mem_image_of_mem _ hyZ
  have hyZ_rad : TreeSparsity.linfDist 0 yZ ≤ m / 8 + 4 :=
    (filledOfComp_eq_lift_at hd hm hCne hdiamC a (fun x hx => le_trans (torusDist_le_diamTorus haC hx) (by omega))).2 yZ hyZ
  have hrZ_rad : TreeSparsity.linfDist 0 rZ ≤ m / 8 + 5 := by
    have hstep : TreeSparsity.linfDist yZ rZ ≤ 1 := by
      change HoleDetour.linfDist yZ rZ ≤ 1; rw [hsr]; exact HoleDetour.linfDist_add_stepDir yZ s
    exact le_trans (TreeSparsity.linfDist_triangle 0 yZ rZ) (by omega)
  refine ⟨x₀, hx₀D, hHeq, ?_, ?_⟩
  · intro w hdist hwD
    have hwa : torusDist d m a w ≤ m / 8 + 6 := by
      have h1 : torusDist d m a (projFrom d m a rZ) ≤ m / 8 + 5 := by
        rw [torusDist_projFrom_zero a rZ (by omega)]; exact hrZ_rad
      rw [hrep_eq] at hdist; exact le_trans (torusDist_triangle d m a (projFrom d m a rZ) w) (by omega)
    have hlw : HoleDetour.linfDist rZ (liftFrom d m a w) ≤ 1 := by
      change TreeSparsity.linfDist rZ (liftFrom d m a w) ≤ 1
      rw [← torusDist_projFrom_eq a rZ (liftFrom d m a w) (by omega) (by rw [linfDist_zero_liftFrom]; omega),
        projFrom_liftFrom, ← hrep_eq]; exact hdist
    obtain ⟨uZ, huD, hadj⟩ := HoleDetour.outerBdry_fillHoles_adj_D hd _ hrZ_mem
    obtain ⟨cZ, hcZ, hcZu⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp huD
    obtain ⟨c, hcC, rfl⟩ := mem_image.mp hcZ
    by_cases hwC : w ∈ C
    · have hr_in : rZ ∈ HoleDetour.fourNhbd (C.image (liftFrom d m a)) :=
        (HoleDetour.mem_fourNhbd_iff _ _).mpr ⟨liftFrom d m a w, mem_image_of_mem _ hwC, by rw [HoleDetour.linfDist_comm]; omega⟩
      exact hr_not (HoleDetour.subset_fillHoles _ hr_in)
    · have hdisj : Disjoint C (torusStepComp d m 8 D w) := by
        rcases torusStepComp_eq_or_disjoint D x₀ w (R := 8) with heq | hd'
        · exact absurd (by change w ∈ torusStepComp d m 8 D x₀; rw [heq]; exact mem_torusStepComp_self hwD) hwC
        · exact hd'
      have hsep := torusStepComp_sep hdisj hcC (mem_torusStepComp_self hwD)
      have hcw : HoleDetour.linfDist (liftFrom d m a c) (liftFrom d m a w) = torusDist d m c w :=
        linfDist_liftFrom_eq a c w (le_trans (torusDist_le_diamTorus haC hcC) (by omega)) (by omega)
      have ht1 := HoleDetour.linfDist_triangle (liftFrom d m a c) uZ rZ
      have ht2 := HoleDetour.linfDist_triangle (liftFrom d m a c) rZ (liftFrom d m a w)
      have := HoleDetour.l1Adj_linfDist hadj; omega
  · intro z hz
    have hstep1 : torusDist d m (projFrom d m a yZ) (coarseOuterRep d m (by omega) D H) ≤ 1 := by
      rw [hrep_eq, torusDist_projFrom_eq a yZ rZ (by omega) (by omega)]
      change HoleDetour.linfDist yZ rZ ≤ 1; rw [hsr]; exact HoleDetour.linfDist_add_stepDir yZ s
    exact le_trans (torusDist_triangle d m z (projFrom d m a yZ) _) (by have := torusDist_le_diamTorus hz hyH; omega)

private lemma mem_D_of_fillHoles_adj_compl {d : ℕ} (hd : 2 ≤ d) {D : Finset (HoleDetour.ZPt d)}
    {p q : HoleDetour.ZPt d} (hp : p ∈ HoleDetour.fillHoles D) (hq : q ∉ HoleDetour.fillHoles D)
    (hpq : HoleDetour.l1Adj p q) : p ∈ D := by
  by_contra hpnot; rcases hpq with ⟨s, rfl⟩
  obtain ⟨w, hws, htop⟩ := (HoleDetour.not_mem_fillHoles_iff hd D (p + HoleDetour.stepDir s)).mp hq
  exact ((HoleDetour.not_mem_fillHoles_iff hd D p).mpr ⟨s :: w, ⟨hpnot, hws⟩, htop⟩) hp

private lemma fillHoles_ne_of_disjoint {d : ℕ} (hd : 2 ≤ d) {D₁ D₂ : Finset (HoleDetour.ZPt d)}
    (h1 : D₁.Nonempty) (hdisj : Disjoint D₁ D₂) : HoleDetour.fillHoles D₁ ≠ HoleDetour.fillHoles D₂ := by
  intro heq
  obtain ⟨p, hp, hmax⟩ := exists_max_image (HoleDetour.fillHoles D₁) (fun u => u ⟨0, by omega⟩)
    ⟨h1.choose, HoleDetour.subset_fillHoles D₁ h1.choose_spec⟩
  let q := p + HoleDetour.eVec ⟨0, by omega⟩
  have hqnot : q ∉ HoleDetour.fillHoles D₁ := fun hq => by have := hmax q hq; simp [q, HoleDetour.eVec] at this
  have hpq : HoleDetour.l1Adj p q := ⟨(⟨0, by omega⟩, true), rfl⟩
  exact disjoint_left.mp hdisj (mem_D_of_fillHoles_adj_compl hd hp hqnot hpq)
    (mem_D_of_fillHoles_adj_compl hd (heq ▸ hp) (heq ▸ hqnot) hpq)

open Classical in
theorem coarseMaxFilled_bridge_step24 {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {x₁ x₂ u₁ u₂ : TPt d m} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hH1 : filledOfComp d m (torusStepComp d m 8 D x₁) ∈ coarseMaxFilled d m D)
    (hH2 : filledOfComp d m (torusStepComp d m 8 D x₂) ∈ coarseMaxFilled d m D)
    (hu₁ : u₁ ∈ filledOfComp d m (torusStepComp d m 8 D x₁))
    (hu₂ : u₂ ∈ filledOfComp d m (torusStepComp d m 8 D x₂))
    (hdist : torusDist d m u₁ u₂ ≤ 7) :
    torusStepRel d m 24 D x₁ x₂ := by
  have : NeZero m := ⟨by omega⟩
  let C₁ := torusStepComp d m 8 D x₁; let C₂ := torusStepComp d m 8 D x₂
  have hC1_ne : C₁.Nonempty := ⟨x₁, mem_torusStepComp_self hx₁⟩; have hC2_ne : C₂.Nonempty := ⟨x₂, mem_torusStepComp_self hx₂⟩
  have hdiam1 : diamTorus d m C₁ < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x₁ ha) (torusStepComp_mono (by omega : 8 ≤ 24) D x₁ hb)) (hsmall x₁)
  have hdiam2 : diamTorus d m C₂ < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x₂ ha) (torusStepComp_mono (by omega : 8 ≤ 24) D x₂ hb)) (hsmall x₂)
  have hu1_C1 : ∀ x ∈ C₁, torusDist d m u₁ x ≤ m / 8 := fun x hx => by
    rw [torusDist_comm]; exact le_trans ((filledOfComp_diam_le hd hm hC1_ne hdiam1).2 x hx u₁ hu₁) (by omega)
  have hu1_C2 : ∀ x ∈ C₂, torusDist d m u₁ x ≤ m / 8 := fun x hx => by
    have h2 : torusDist d m u₂ x ≤ diamTorus d m C₂ + 4 := by
      rw [torusDist_comm]; exact (filledOfComp_diam_le hd hm hC2_ne hdiam2).2 x hx u₂ hu₂
    exact le_trans (torusDist_triangle d m u₁ u₂ x) (by omega)
  obtain ⟨heq1, hbnd1⟩ := filledOfComp_eq_lift_at hd hm hC1_ne hdiam1 u₁ hu1_C1
  obtain ⟨heq2, hbnd2⟩ := filledOfComp_eq_lift_at hd hm hC2_ne hdiam2 u₁ hu1_C2
  by_cases hsame : filledOfComp d m C₁ = filledOfComp d m C₂
  · rcases torusStepComp_eq_or_disjoint D x₁ x₂ (R := 8) with heqC | hdisjC
    · have hx2C1 : x₂ ∈ C₁ := by change x₂ ∈ torusStepComp d m 8 D x₁; rw [heqC]; exact mem_torusStepComp_self hx₂
      exact torusStepRel_mono (by omega : 8 ≤ 24) (mem_torusStepComp_iff.mp hx2C1).2
    · exfalso
      have hD_disj : Disjoint (HoleDetour.fourNhbd (C₁.image (liftFrom d m u₁))) (HoleDetour.fourNhbd (C₂.image (liftFrom d m u₁))) := by
        rw [disjoint_left]; intro q hq1 hq2
        obtain ⟨_, hu, huq⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hq1; obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
        obtain ⟨_, hv, hvq⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hq2; obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
        have hsep := torusStepComp_sep hdisjC ha hb
        have hlinf : HoleDetour.linfDist (liftFrom d m u₁ a) (liftFrom d m u₁ b) = torusDist d m a b :=
          linfDist_liftFrom_eq u₁ a b (le_trans (hu1_C1 a ha) (by omega)) (le_trans (hu1_C2 b hb) (by omega))
        have htri := HoleDetour.linfDist_triangle (liftFrom d m u₁ a) q (liftFrom d m u₁ b); rw [HoleDetour.linfDist_comm q] at htri; omega
      have hH_eqZ : HoleDetour.fillHoles (HoleDetour.fourNhbd (C₁.image (liftFrom d m u₁))) =
          HoleDetour.fillHoles (HoleDetour.fourNhbd (C₂.image (liftFrom d m u₁))) := by
        ext q; constructor <;> intro hq
        · have hp : projFrom d m u₁ q ∈ filledOfComp d m C₂ := by rw [← hsame, heq1]; exact mem_image_of_mem _ hq
          rw [heq2] at hp; obtain ⟨q', hq', hqq'⟩ := mem_image.mp hp
          have h1' := liftFrom_projFrom u₁ q (by have := hbnd1 q hq; omega)
          have h2' := liftFrom_projFrom u₁ q' (by have := hbnd2 q' hq'; omega)
          rwa [show q = q' by rw [← h1', ← h2', hqq']]
        · have hp : projFrom d m u₁ q ∈ filledOfComp d m C₁ := by rw [hsame, heq2]; exact mem_image_of_mem _ hq
          rw [heq1] at hp; obtain ⟨q', hq', hqq'⟩ := mem_image.mp hp
          have h1' := liftFrom_projFrom u₁ q (by have := hbnd2 q hq; omega)
          have h2' := liftFrom_projFrom u₁ q' (by have := hbnd1 q' hq'; omega)
          rwa [show q = q' by rw [← h1', ← h2', hqq']]
      exact fillHoles_ne_of_disjoint hd ⟨liftFrom d m u₁ x₁, (HoleDetour.mem_fourNhbd_iff _ _).mpr
        ⟨_, mem_image_of_mem _ (mem_torusStepComp_self hx₁), by simp [HoleDetour.linfDist_self]⟩⟩ hD_disj hH_eqZ
  · have hHdisj := coarseMaxFilled_pairwise_disjoint hd hm hsmall hH1 hH2 hsame
    let H1Z := HoleDetour.fillHoles (HoleDetour.fourNhbd (C₁.image (liftFrom d m u₁)))
    let H2Z := HoleDetour.fillHoles (HoleDetour.fourNhbd (C₂.image (liftFrom d m u₁)))
    have h0_H1 : (0 : HoleDetour.ZPt d) ∈ H1Z := by
      rw [heq1] at hu₁; obtain ⟨q, hq, hqe⟩ := mem_image.mp hu₁
      have hq0 : q = 0 := by
        have := liftFrom_projFrom u₁ q (by have := hbnd1 q hq; omega)
        rw [hqe, liftFrom_self] at this; exact this.symm
      rwa [← hq0]
    let u2Z := liftFrom d m u₁ u₂
    have hu2_H2 : u2Z ∈ H2Z := by
      rw [heq2] at hu₂; obtain ⟨q, hq, hqe⟩ := mem_image.mp hu₂
      have hq2 : q = u2Z := by
        have := liftFrom_projFrom u₁ q (by have := hbnd2 q hq; omega)
        rw [hqe] at this; exact this.symm
      rwa [← hq2]
    have hdisjZ : Disjoint H1Z H2Z := by
      rw [disjoint_left]; intro q hq1 hq2
      exact disjoint_left.mp hHdisj (by rw [heq1]; exact mem_image_of_mem _ hq1) (by rw [heq2]; exact mem_image_of_mem _ hq2)
    have hpath_box : ∃ L : List (HoleDetour.ZPt d), L.head? = some 0 ∧ L.getLast? = some u2Z ∧
        (∀ (k : ℕ) (hk : k + 1 < L.length), HoleDetour.l1Adj (L[k]'(by omega)) (L[k + 1]'hk)) ∧
        (∀ p ∈ L, ∀ q ∈ L, HoleDetour.linfDist p q ≤ 7) := by
      have hall : ∀ n : ℕ, n ≤ d → ∃ L : List (HoleDetour.ZPt d), L.head? = some 0 ∧
          L.getLast? = some (fun i : Fin d => if i.val < n then u2Z i else 0) ∧
          (∀ (k : ℕ) (hk : k + 1 < L.length), HoleDetour.l1Adj (L[k]'(by omega)) (L[k + 1]'hk)) ∧
          (∀ p ∈ L, ∀ i : Fin d, min 0 (u2Z i) ≤ p i ∧ p i ≤ max 0 (u2Z i)) := by
        intro n; induction n with
        | zero => intro _; exact ⟨[0], rfl, by simp; rfl, fun k hk => by simp at hk, fun p hp i => by simp at hp; subst hp; simp⟩
        | succ n' ih =>
          intro hn; obtain ⟨L₁, h1h, h1l, h1a, h1b⟩ := ih (by omega)
          let j₀ : Fin d := ⟨n', by omega⟩
          let st : HoleDetour.ZPt d := fun i => if i.val < n' then u2Z i else 0
          let seg := LatticeNash.lineSeg d st j₀ (u2Z j₀)
          have hseg := LatticeNash.lineSeg_isL1Path d st j₀ (u2Z j₀)
          have hcat := LatticeNash.concatPath_isL1Path
            ⟨h1h, h1l, fun k hk => hole_l1Adj_iff_nash.mp (h1a k hk)⟩ hseg
          refine ⟨LatticeNash.concatPath L₁ seg, hcat.1, ?_, fun k hk => hole_l1Adj_iff_nash.mpr (hcat.2.2 k hk), fun p hp i => ?_⟩
          · convert hcat.2.1 using 2; funext i; by_cases hij : i = j₀
            · subst hij; simp [j₀]
            · rw [Function.update_of_ne hij]; dsimp only [st]; have : i.val ≠ n' := fun h => hij (Fin.ext h)
              by_cases hlt : i.val < n' <;> simp [hlt, show i.val < n' + 1 ↔ i.val < n' by omega]
          · rcases LatticeNash.mem_concatPath hp with h1 | h2
            · exact h1b p h1 i
            · by_cases hij : i = j₀
              · subst hij; have := LatticeNash.mem_lineSeg_coord_between h2; simpa [st, j₀] using this
              · rw [LatticeNash.mem_lineSeg_coord_ne h2 hij]; dsimp only [st]; split_ifs <;> simp
      obtain ⟨L, hh, hl, ha, hb⟩ := hall d le_rfl
      refine ⟨L, hh, by convert hl using 2; funext i; simp [i.isLt], ha, fun p hp q hq => ?_⟩
      unfold HoleDetour.linfDist; rw [Finset.sup_le_iff]; intro i _
      have hp' := hb p hp i; have hq' := hb q hq i
      have hu2i : (u2Z i).natAbs ≤ 7 := (natAbs_liftFrom_le u₁ u₂ i).trans hdist
      omega
    obtain ⟨L, hLh, hLl, hLa, hLbox⟩ := hpath_box
    have hLlen : 0 < L.length := by cases L with | nil => simp at hLh | cons _ _ => simp
    have hL0 : L[0]'hLlen = 0 := by cases L with | nil => simp at hLh | cons _ _ => simpa using hLh
    have hLlast : L[L.length - 1]'(by omega) = u2Z := by
      have hgl : L.getLast? = L[L.length - 1]? := List.getLast?_eq_getElem?
      rw [hLl, List.getElem?_eq_getElem (by omega)] at hgl; exact Option.some.inj hgl.symm
    let S1 := (range L.length).filter (fun k => if h : k < L.length then L[k]'h ∈ H1Z else False)
    have hS1ne : S1.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hLlen, by simp [hLlen, hL0, h0_H1]⟩⟩
    obtain ⟨i, hiS1, himax⟩ := exists_max_image S1 id hS1ne
    have hilt : i < L.length := mem_range.mp (mem_filter.mp hiS1).1
    have hiH1 : L[i]'hilt ∈ H1Z := by have := (mem_filter.mp hiS1).2; simpa [hilt] using this
    have hilt_last : i < L.length - 1 := by
      by_contra hge; have heq : i = L.length - 1 := by omega
      have h1 : u2Z ∈ H1Z := by rw [← hLlast]; simpa [heq] using hiH1
      exact disjoint_left.mp hdisjZ h1 hu2_H2
    have hi1_not : L[i + 1]'(by omega) ∉ H1Z := fun h => by
      have hle := himax (i + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [show i + 1 < L.length by omega, h]⟩)
      dsimp only [id] at hle; omega
    have hpi_D1 : L[i]'hilt ∈ HoleDetour.fourNhbd (C₁.image (liftFrom d m u₁)) :=
      mem_D_of_fillHoles_adj_compl hd hiH1 hi1_not (hLa i (by omega))
    have hex2 : ∃ j : ℕ, ∃ hj : j < L.length, i < j ∧ L[j]'hj ∈ H2Z :=
      ⟨L.length - 1, by omega, hilt_last, by rw [hLlast]; exact hu2_H2⟩
    let j := Nat.find hex2; obtain ⟨hjlt, hij, hjH2⟩ := Nat.find_spec hex2
    have hj1_not : L[j - 1]'(by omega) ∉ H2Z := fun h => by
      by_cases hj1 : i < j - 1
      · exact Nat.find_min hex2 (show j - 1 < j by omega) ⟨by omega, hj1, h⟩
      · have heq : j - 1 = i := by omega
        exact disjoint_left.mp hdisjZ (by convert hiH1 using 2) h
    have hpj_D2 : L[j]'hjlt ∈ HoleDetour.fourNhbd (C₂.image (liftFrom d m u₁)) :=
      mem_D_of_fillHoles_adj_compl hd hjH2 hj1_not (HoleDetour.l1Adj_symm (by convert hLa (j - 1) (by omega) using 2; omega))
    obtain ⟨_, hc1m, h1d⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hpi_D1; obtain ⟨c₁, hc₁C, rfl⟩ := mem_image.mp hc1m
    obtain ⟨_, hc2m, h2d⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hpj_D2; obtain ⟨c₂, hc₂C, rfl⟩ := mem_image.mp hc2m
    have hpij : HoleDetour.linfDist (L[i]'hilt) (L[j]'hjlt) ≤ 7 := hLbox _ (List.getElem_mem _) _ (List.getElem_mem _)
    have hcc : torusDist d m c₁ c₂ ≤ 15 := by
      rw [← linfDist_liftFrom_eq u₁ c₁ c₂ (le_trans (hu1_C1 c₁ hc₁C) (by omega)) (le_trans (hu1_C2 c₂ hc₂C) (by omega))]
      have ht1 := HoleDetour.linfDist_triangle (liftFrom d m u₁ c₁) (L[i]'hilt) (liftFrom d m u₁ c₂)
      have ht2 := HoleDetour.linfDist_triangle (L[i]'hilt) (L[j]'hjlt) (liftFrom d m u₁ c₂)
      rw [HoleDetour.linfDist_comm (L[j]'hjlt)] at ht2; change HoleDetour.linfDist _ _ ≤ 15; omega
    have h1r : torusStepRel d m 24 D x₁ c₁ := torusStepRel_mono (by omega : 8 ≤ 24) (mem_torusStepComp_iff.mp hc₁C).2
    have h2r : torusStepRel d m 24 D x₂ c₂ := torusStepRel_mono (by omega : 8 ≤ 24) (mem_torusStepComp_iff.mp hc₂C).2
    exact Relation.EqvGen.trans _ _ _ h1r
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel c₁ c₂ ⟨torusStepComp_subset _ _ hc₁C, torusStepComp_subset _ _ hc₂C, by omega⟩)
        (Relation.EqvGen.symm _ _ h2r))

open Classical in
theorem coarseMaxFilled_subset_U_thick_comp {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {H : Finset (TPt d m)} (hH : H ∈ coarseMaxFilled d m D) {u v : TPt d m} (hu : u ∈ H) (hv : v ∈ H) :
    torusStepRel d m 1 (U_thick d m D) u v := by
  have hHU : ∀ y ∈ H, y ∈ U_thick d m D := fun y hy =>
    mem_U_thick_iff.mpr ⟨H, hH, y, hy, by rw [torusDist_self]; omega⟩
  obtain ⟨x₀, hx₀D, hHeq⟩ := mem_coarseAllFilled_iff.mp (mem_coarseMaxFilled_iff.mp hH).1
  let C := torusStepComp d m 8 D x₀; have hCne : C.Nonempty := ⟨x₀, mem_torusStepComp_self hx₀D⟩
  have hdiamC : diamTorus d m C < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x₀ ha) (torusStepComp_mono (by omega : 8 ≤ 24) D x₀ hb)) (hsmall x₀)
  have hx0C : ∀ x ∈ C, torusDist d m x₀ x ≤ m / 8 := fun x hx =>
    le_trans (torusDist_le_diamTorus (S := C) (mem_torusStepComp_self hx₀D) hx) (by omega)
  obtain ⟨heq, hbnd⟩ := filledOfComp_eq_lift_at hd hm hCne hdiamC x₀ hx0C
  rw [← hHeq, heq] at hu hv; obtain ⟨uZ, huZ, rfl⟩ := mem_image.mp hu; obtain ⟨vZ, hvZ, rfl⟩ := mem_image.mp hv
  obtain ⟨w, hws, hwe⟩ := HoleDetour.fillHoles_connected hd _ (fourNhbd_lift_connected hm x₀ x₀ hx₀D hx0C) uZ huZ vZ hvZ
  have hwalk : ∀ (a : HoleDetour.ZPt d) (L : List (Fin d × Bool)),
      HoleDetour.walkStaysIn (fun z => z ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m x₀)))) a L →
      torusStepRel d m 1 (U_thick d m D) (projFrom d m x₀ a) (projFrom d m x₀ (HoleDetour.walkEnd a L)) := by
    intro a L; induction L generalizing a with
    | nil => intro _; exact Relation.EqvGen.refl _
    | cons s r ih =>
      intro hL
      have haH : projFrom d m x₀ a ∈ H := by rw [← hHeq, heq]; exact mem_image_of_mem _ hL.1
      have ha1Z : a + HoleDetour.stepDir s ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m x₀))) := by
        cases r with | nil => exact hL.2 | cons _ _ => exact hL.2.1
      have ha1H : projFrom d m x₀ (a + HoleDetour.stepDir s) ∈ H := by rw [← hHeq, heq]; exact mem_image_of_mem _ ha1Z
      have hd1 : torusDist d m (projFrom d m x₀ a) (projFrom d m x₀ (a + HoleDetour.stepDir s)) ≤ 1 := by
        rw [torusDist_projFrom_eq x₀ a (a + HoleDetour.stepDir s) (le_trans (hbnd a hL.1) (by omega)) (le_trans (hbnd _ ha1Z) (by omega))]
        exact HoleDetour.linfDist_add_stepDir a s
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hHU _ haH, hHU _ ha1H, hd1⟩) (ih _ hL.2)
  rw [← hwe]; exact hwalk uZ w hws

open Classical in
theorem U_thick_comp_diam_le {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {y : TPt d m} (hy : y ∈ U_thick d m D) :
    ∃ x₀ ∈ D, diamTorus d m (torusStepComp d m 1 (U_thick d m D) y) ≤ diamTorus d m (torusStepComp d m 24 D x₀) + 14 ∧
      ∀ u ∈ torusStepComp d m 1 (U_thick d m D) y, torusDist d m x₀ u ≤ diamTorus d m (torusStepComp d m 24 D x₀) + 7 := by
  have hex_H : ∀ u ∈ U_thick d m D, ∃ x ∈ D, filledOfComp d m (torusStepComp d m 8 D x) ∈ coarseMaxFilled d m D ∧
      ∃ v ∈ filledOfComp d m (torusStepComp d m 8 D x), torusDist d m v u ≤ 3 := fun u hu => by
    rcases mem_U_thick_iff.mp hu with ⟨H, hH, v, hvH, hvu⟩
    obtain ⟨x, hxD, rfl⟩ := mem_coarseAllFilled_iff.mp (mem_coarseMaxFilled_iff.mp hH).1
    exact ⟨x, hxD, hH, v, hvH, hvu⟩
  obtain ⟨x₀, hx₀D, hH₀, v₀, hv₀, hv₀y⟩ := hex_H y hy
  let K24 := torusStepComp d m 24 D x₀; have hK24_diam : diamTorus d m K24 < m / 100 := hsmall x₀
  let P : TPt d m → Prop := fun a =>
    ∃ x ∈ K24, filledOfComp d m (torusStepComp d m 8 D x) ∈ coarseMaxFilled d m D ∧
      ∃ v ∈ filledOfComp d m (torusStepComp d m 8 D x), torusDist d m v a ≤ 3
  have hP_step : ∀ p q : TPt d m, p ∈ U_thick d m D → q ∈ U_thick d m D → torusDist d m p q ≤ 1 → P p → P q := by
    intro p q _ hqU hpq ⟨xp, hxpK, hHp, vp, hvp, hvpp⟩
    obtain ⟨xq, hxqD, hHq, vq, hvq, hvqq⟩ := hex_H q hqU
    have hvpq : torusDist d m vp vq ≤ 7 := by
      have ht1 := torusDist_triangle d m vp p vq
      have ht2 := torusDist_triangle d m p q vq
      rw [torusDist_comm d m q vq] at ht2; omega
    have hxpD : xp ∈ D := torusStepComp_subset _ _ hxpK
    have hrel_pq := coarseMaxFilled_bridge_step24 hd hm hsmall hxpD hxqD hHp hHq hvp hvq hvpq
    have hrel_0p : torusStepRel d m 24 D x₀ xp := (mem_torusStepComp_iff.mp hxpK).2
    exact ⟨xq, mem_torusStepComp_iff.mpr ⟨hxqD, Relation.EqvGen.trans _ _ _ hrel_0p hrel_pq⟩, hHq, vq, hvq, hvqq⟩
  have hP_inv : ∀ a b, torusStepRel d m 1 (U_thick d m D) a b → (P a ↔ P b) := by
    intro a b hab; induction hab with
    | rel p q hpq => exact ⟨hP_step p q hpq.1 hpq.2.1 hpq.2.2, hP_step q p hpq.2.1 hpq.1 (by rw [torusDist_comm]; exact hpq.2.2)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let K24Z := K24.image (liftFrom d m x₀)
  have hK24Z_ne : K24Z.Nonempty := ⟨liftFrom d m x₀ x₀, mem_image_of_mem _ (mem_torusStepComp_self hx₀D)⟩
  let lo : HoleDetour.ZPt d := HoleDetour.bboxMin K24Z hK24Z_ne
  let hi : HoleDetour.ZPt d := HoleDetour.bboxMax K24Z hK24Z_ne
  have hspan : ∀ i : Fin d, hi i - lo i ≤ (diamTorus d m K24 : ℤ) ∧
      -((diamTorus d m K24 : ℕ) : ℤ) ≤ lo i ∧ hi i ≤ ((diamTorus d m K24 : ℕ) : ℤ) := by
    intro i
    obtain ⟨q1, hq1, hmin⟩ := exists_mem_eq_inf' hK24Z_ne (fun q : HoleDetour.ZPt d => q i)
    obtain ⟨q2, hq2, hmax⟩ := exists_mem_eq_sup' hK24Z_ne (fun q : HoleDetour.ZPt d => q i)
    obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hq1; obtain ⟨a2, ha2, rfl⟩ := mem_image.mp hq2
    have h1 : (liftFrom d m x₀ a1 i).natAbs ≤ diamTorus d m K24 :=
      (natAbs_liftFrom_le x₀ a1 i).trans (torusDist_le_diamTorus (S := K24) (mem_torusStepComp_self hx₀D) ha1)
    have h2 : (liftFrom d m x₀ a2 i).natAbs ≤ diamTorus d m K24 :=
      (natAbs_liftFrom_le x₀ a2 i).trans (torusDist_le_diamTorus (S := K24) (mem_torusStepComp_self hx₀D) ha2)
    have h12 : (liftFrom d m x₀ a2 i - liftFrom d m x₀ a1 i).natAbs ≤ diamTorus d m K24 := by
      have hle := le_sup (f := fun j => (liftFrom d m x₀ a2 j - liftFrom d m x₀ a1 j).natAbs) (mem_univ i)
      change (liftFrom d m x₀ a2 i - liftFrom d m x₀ a1 i).natAbs ≤ TreeSparsity.linfDist (liftFrom d m x₀ a2) (liftFrom d m x₀ a1) at hle
      rw [linfDist_liftFrom_eq x₀ a2 a1 (le_trans (torusDist_le_diamTorus (S := K24) (mem_torusStepComp_self hx₀D) ha2) (by omega))
        (le_trans (torusDist_le_diamTorus (S := K24) (mem_torusStepComp_self hx₀D) ha1) (by omega))] at hle
      exact hle.trans (torusDist_le_diamTorus (S := K24) ha2 ha1)
    change lo i = liftFrom d m x₀ a1 i at hmin; change hi i = liftFrom d m x₀ a2 i at hmax
    omega
  have hu_box : ∀ u ∈ torusStepComp d m 1 (U_thick d m D) y,
      torusDist d m x₀ u ≤ diamTorus d m K24 + 7 ∧
      ∀ i : Fin d, lo i - 7 ≤ liftFrom d m x₀ u i ∧ liftFrom d m x₀ u i ≤ hi i + 7 := by
    intro u hu
    have hrel : torusStepRel d m 1 (U_thick d m D) y u := (mem_torusStepComp_iff.mp hu).2
    obtain ⟨x, hxK, _, v, hvH, hvu⟩ := (hP_inv y u hrel).mp ⟨x₀, mem_torusStepComp_self hx₀D, hH₀, v₀, hv₀, hv₀y⟩
    let C := torusStepComp d m 8 D x
    have hC_sub_K : C ⊆ K24 := fun w hw => by
      have hw' := torusStepComp_mono (by omega : 8 ≤ 24) D x hw
      rwa [torusStepComp_eq_of_mem hxK] at hw'
    have hCne : C.Nonempty := ⟨x, mem_torusStepComp_self (torusStepComp_subset _ _ hxK)⟩
    have hdiamC : diamTorus d m C < m / 100 := lt_of_le_of_lt
      (by unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb; exact torusDist_le_diamTorus (hC_sub_K ha) (hC_sub_K hb)) hK24_diam
    have hzC : ∀ w ∈ C, torusDist d m x₀ w ≤ m / 8 := fun w hw => le_trans (torusDist_le_diamTorus (S := K24) (mem_torusStepComp_self hx₀D) (hC_sub_K hw)) (by omega)
    obtain ⟨heqC, _⟩ := filledOfComp_eq_lift_at hd hm hCne hdiamC x₀ hzC
    rw [heqC] at hvH; obtain ⟨vZ, hvZ, rfl⟩ := mem_image.mp hvH
    let D' := HoleDetour.fourNhbd (C.image (liftFrom d m x₀))
    have hD'ne : D'.Nonempty := ⟨liftFrom d m x₀ x, (HoleDetour.mem_fourNhbd_iff _ _).mpr
      ⟨_, mem_image_of_mem _ (mem_torusStepComp_self (torusStepComp_subset _ _ hxK)), by simp [HoleDetour.linfDist_self]⟩⟩
    have hrv := (HoleDetour.mem_rectBox_iff _ _ _).mp (HoleDetour.fillHoles_subset_bbox D' hD'ne hvZ)
    have hvZ_box : ∀ i : Fin d, lo i - 4 ≤ vZ i ∧ vZ i ≤ hi i + 4 := fun i => by
      have hlo' : lo i - 4 ≤ HoleDetour.bboxMin D' hD'ne i := le_inf' hD'ne _ (fun w hw => by
        obtain ⟨q, hq, hqw⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hw
        obtain ⟨a, haC, rfl⟩ := mem_image.mp hq
        have h1 : lo i ≤ liftFrom d m x₀ a i := inf'_le (f := fun p : HoleDetour.ZPt d => p i) (mem_image_of_mem _ (hC_sub_K haC))
        have h2 : (liftFrom d m x₀ a i - w i).natAbs ≤ 4 := le_trans (le_sup (f := fun j => (liftFrom d m x₀ a j - w j).natAbs) (mem_univ i)) hqw; omega)
      have hhi' : HoleDetour.bboxMax D' hD'ne i ≤ hi i + 4 := sup'_le hD'ne _ (fun w hw => by
        obtain ⟨q, hq, hqw⟩ := (HoleDetour.mem_fourNhbd_iff _ _).mp hw
        obtain ⟨a, haC, rfl⟩ := mem_image.mp hq
        have h1 : liftFrom d m x₀ a i ≤ hi i := le_sup' (f := fun p : HoleDetour.ZPt d => p i) (mem_image_of_mem _ (hC_sub_K haC))
        have h2 : (liftFrom d m x₀ a i - w i).natAbs ≤ 4 := le_trans (le_sup (f := fun j => (liftFrom d m x₀ a j - w j).natAbs) (mem_univ i)) hqw; omega)
      have := hrv i; omega
    have hvZ_rad : TreeSparsity.linfDist 0 vZ ≤ diamTorus d m K24 + 4 := by
      unfold TreeSparsity.linfDist; rw [Finset.sup_le_iff]; intro i _
      have := hvZ_box i; have := hspan i; simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]; omega
    have hv_dist : torusDist d m x₀ (projFrom d m x₀ vZ) ≤ diamTorus d m K24 + 4 := by
      rw [torusDist_projFrom_zero x₀ vZ (by omega)]; exact hvZ_rad
    have hu_dist : torusDist d m x₀ u ≤ diamTorus d m K24 + 7 := le_trans (torusDist_triangle d m x₀ (projFrom d m x₀ vZ) u) (by omega)
    refine ⟨hu_dist, fun i => ?_⟩
    have hvuZ : TreeSparsity.linfDist vZ (liftFrom d m x₀ u) ≤ 3 := by
      rw [← torusDist_projFrom_eq x₀ vZ (liftFrom d m x₀ u) (by omega) (by rw [linfDist_zero_liftFrom]; omega), projFrom_liftFrom]; exact hvu
    have hvu_i : (vZ i - liftFrom d m x₀ u i).natAbs ≤ 3 := le_trans (le_sup (f := fun j => (vZ j - liftFrom d m x₀ u j).natAbs) (mem_univ i)) hvuZ
    have := hvZ_box i; omega
  refine ⟨x₀, hx₀D, ?_, fun u hu => (hu_box u hu).1⟩
  unfold diamTorus; rw [Finset.sup_le_iff]; intro u₁ hu₁; rw [Finset.sup_le_iff]; intro u₂ hu₂
  rw [← linfDist_liftFrom_eq x₀ u₁ u₂ (le_trans (hu_box u₁ hu₁).1 (by omega)) (le_trans (hu_box u₂ hu₂).1 (by omega))]
  unfold TreeSparsity.linfDist; rw [Finset.sup_le_iff]; intro i _
  have := (hu_box u₁ hu₁).2 i; have := (hu_box u₂ hu₂).2 i; have := hspan i
  change (liftFrom d m x₀ u₁ i - liftFrom d m x₀ u₂ i).natAbs ≤ diamTorus d m K24 + 14; omega

/-! ## Section 3: Stretched-Exponential Dyadic Sum and Moment Utilities -/

noncomputable def polyExpConst (c γ : ℝ) (k : ℕ) : ℝ :=
  max 1 (((Nat.ceil ((k : ℝ) / γ)).factorial : ℝ) / c ^ (Nat.ceil ((k : ℝ) / γ)))

lemma polyExpConst_pos (c γ : ℝ) (k : ℕ) : 0 < polyExpConst c γ k :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem rpow_mul_exp_neg_le {c γ u : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-c * u ^ γ) ≤ polyExpConst c γ k := by
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ k ≤ 1 := pow_le_one₀ hu hu1
    have h2 : Real.exp (-c * u ^ γ) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := Real.rpow_nonneg hu γ; nlinarith)
    have h12 : u ^ k * Real.exp (-c * u ^ γ) ≤ 1 := by
      calc u ^ k * Real.exp (-c * u ^ γ) ≤ 1 * 1 := mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) zero_le_one
        _ = 1 := one_mul 1
    exact le_trans h12 (le_max_left _ _)
  · push Not at hu1
    have hu_pos : 0 < u := lt_trans zero_lt_one hu1
    let m := Nat.ceil ((k : ℝ) / γ)
    have hkm : (k : ℝ) ≤ γ * (m : ℝ) := by
      have := Nat.le_ceil ((k : ℝ) / γ)
      exact (div_le_iff₀ hγ).mp this |>.trans_eq (mul_comm _ _)
    have huk : u ^ k ≤ (u ^ γ) ^ m := by
      rw [← Real.rpow_natCast u k, ← Real.rpow_natCast (u ^ γ) m, ← Real.rpow_mul hu]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hu1) hkm
    have hx_nn : 0 ≤ c * u ^ γ := mul_nonneg (le_of_lt hc) (Real.rpow_nonneg hu γ)
    have hexp_ge : (c * u ^ γ) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * u ^ γ) := by
      have hsum := Real.sum_le_exp_of_nonneg hx_nn (m + 1)
      exact le_trans (single_le_sum (f := fun i => (c * u ^ γ) ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx_nn i) (Nat.cast_nonneg _)) (mem_range.mpr (Nat.lt_succ_self m))) hsum
    have hcm_pos : 0 < c ^ m := pow_pos hc m
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp_pos : 0 < Real.exp (c * u ^ γ) := Real.exp_pos _
    have hmain : (u ^ γ) ^ m * Real.exp (-c * u ^ γ) ≤ (m.factorial : ℝ) / c ^ m := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos hcm_pos]
      rw [mul_pow] at hexp_ge
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hfac_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hfac_pos)] at hmul
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right huk (le_of_lt (Real.exp_pos _))) (hmain.trans (le_max_right _ _))

noncomputable def dyadicExpConst (d : ℕ) (c γ : ℝ) : ℝ :=
  polyExpConst (c / 2) γ d / (1 - Real.exp (-(c / 2) * ((2 : ℝ) ^ γ - 1)))

lemma dyadicExpConst_pos (d : ℕ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) : 0 < dyadicExpConst d c γ := by
  unfold dyadicExpConst
  have hθ : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ)
  have hq : Real.exp (-(c / 2) * ((2 : ℝ) ^ γ - 1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact div_pos (polyExpConst_pos _ _ _) (sub_pos.mpr hq)

theorem stretched_exp_dyadic_sum (d : ℕ) {c γ x0 : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hx0 : 1 ≤ x0) (K : ℕ) :
    ∑ k ∈ range K, (x0 * (2 : ℝ) ^ k) ^ d * Real.exp (-c * (x0 * (2 : ℝ) ^ k) ^ γ) ≤
      dyadicExpConst d c γ * Real.exp (-(c / 2) * x0 ^ γ) := by
  let θ : ℝ := (2 : ℝ) ^ γ - 1
  have hθ : 0 < θ := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ)
  let q : ℝ := Real.exp (-(c / 2) * θ)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hx0_pos : 0 < x0 := lt_of_lt_of_le zero_lt_one hx0
  have hx0γ : 1 ≤ x0 ^ γ := Real.one_le_rpow hx0 (le_of_lt hγ)
  have hterm : ∀ k : ℕ, (x0 * (2 : ℝ) ^ k) ^ d * Real.exp (-c * (x0 * (2 : ℝ) ^ k) ^ γ) ≤
      polyExpConst (c / 2) γ d * Real.exp (-(c / 2) * x0 ^ γ) * q ^ k := fun k => by
    let u := x0 * (2 : ℝ) ^ k
    have hu : 0 ≤ u := by positivity
    have hsplit : Real.exp (-c * u ^ γ) = Real.exp (-(c / 2) * u ^ γ) * Real.exp (-(c / 2) * u ^ γ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := rpow_mul_exp_neg_le (c := c / 2) (γ := γ) (u := u) (by linarith) hγ hu d
    have h2 : Real.exp (-(c / 2) * u ^ γ) ≤ Real.exp (-(c / 2) * x0 ^ γ) * q ^ k := by
      have huγ : u ^ γ = x0 ^ γ * ((2 : ℝ) ^ γ) ^ k := by
        dsimp only [u]; rw [Real.mul_rpow (le_of_lt hx0_pos) (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) γ, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hbern : 1 + (k : ℝ) * θ ≤ ((2 : ℝ) ^ γ) ^ k := by
        have h := one_add_mul_le_pow (a := θ) (by linarith : (-2 : ℝ) ≤ θ) k
        simpa [θ] using h
      have hlb : x0 ^ γ + (k : ℝ) * θ ≤ u ^ γ := by
        rw [huγ]; nlinarith [mul_nonneg (Nat.cast_nonneg k) (le_of_lt hθ)]
      rw [show q ^ k = Real.exp ((k : ℝ) * (-(c / 2) * θ)) by dsimp only [q]; rw [← Real.exp_nat_mul],
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc u ^ d * Real.exp (-c * u ^ γ)
        = (u ^ d * Real.exp (-(c / 2) * u ^ γ)) * Real.exp (-(c / 2) * u ^ γ) := by rw [hsplit]; ring
      _ ≤ polyExpConst (c / 2) γ d * (Real.exp (-(c / 2) * x0 ^ γ) * q ^ k) :=
          mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (le_of_lt (polyExpConst_pos _ _ _))
      _ = _ := by ring
  have hgeom : ∑ k ∈ range K, q ^ k ≤ 1 / (1 - q) := by
    rw [geom_sum_eq (ne_of_lt hq_lt)]
    have hqK : 0 ≤ q ^ K := pow_nonneg (le_of_lt hq_pos) K
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
    rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by field_simp [ne_of_gt h1q, sub_ne_zero.mpr (ne_of_lt hq_lt)]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1q)
  calc ∑ k ∈ range K, (x0 * (2 : ℝ) ^ k) ^ d * Real.exp (-c * (x0 * (2 : ℝ) ^ k) ^ γ)
      ≤ ∑ k ∈ range K, (polyExpConst (c / 2) γ d * Real.exp (-(c / 2) * x0 ^ γ)) * q ^ k := sum_le_sum (fun k _ => hterm k)
    _ = polyExpConst (c / 2) γ d * Real.exp (-(c / 2) * x0 ^ γ) * ∑ k ∈ range K, q ^ k := (mul_sum _ _ _).symm
    _ ≤ polyExpConst (c / 2) γ d * Real.exp (-(c / 2) * x0 ^ γ) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (le_of_lt (polyExpConst_pos _ _ _)) (le_of_lt (Real.exp_pos _)))
    _ = dyadicExpConst d c γ * Real.exp (-(c / 2) * x0 ^ γ) := by unfold dyadicExpConst; dsimp only [q, θ]; ring

noncomputable def momentConst (C c γ : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * (1 + C * polyExpConst c γ (j + 2))

lemma momentConst_nonneg {C : ℝ} (hC : 0 ≤ C) (c γ : ℝ) (j : ℕ) : 0 ≤ momentConst C c γ j := by
  unfold momentConst; have := polyExpConst_pos c γ (j + 2); positivity

private lemma inv_sq_sum_le_one (M : ℕ) :
    ∑ n ∈ Ico 2 M, (1 : ℝ) / ((n : ℝ) * (n : ℝ)) ≤ 1 := by
  have htel : ∀ k : ℕ, 2 ≤ k →
      ∑ n ∈ Ico 2 k, (1 / (((n - 1 : ℕ) : ℝ)) - 1 / (n : ℝ)) = 1 - 1 / (((k - 1 : ℕ) : ℝ)) := by
    intro k hk; induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk2 : k' < 2
      · have : k' = 1 := by omega
        subst this; simp
      · push Not at hk2
        rw [Nat.Ico_succ_right_eq_insert_Ico hk2, sum_insert (by simp), ih hk2]
        have heq : k' + 1 - 1 = k' := by omega
        rw [heq]; ring
  by_cases hM : M < 2
  · rw [Ico_eq_empty (by omega), sum_empty]; norm_num
  · push Not at hM
    calc ∑ n ∈ Ico 2 M, (1 : ℝ) / ((n : ℝ) * (n : ℝ))
        ≤ ∑ n ∈ Ico 2 M, (1 / (((n - 1 : ℕ) : ℝ)) - 1 / (n : ℝ)) := sum_le_sum (fun n hn => by
          have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
          have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [div_sub_div _ _ (ne_of_gt hn1) (ne_of_gt hn0), hsub]
          rw [show (1 : ℝ) * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 by ring]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith))
      _ = 1 - 1 / (((M - 1 : ℕ) : ℝ)) := htel M hM
      _ ≤ 1 := by
          have hpos : (0 : ℝ) ≤ 1 / (((M - 1 : ℕ) : ℝ)) := by positivity
          linarith

open Classical in
theorem moment_bound_of_stretched_exp_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    {G : Ω → Prop} {X : Ω → ℝ} (hX_nn : ∀ ω, G ω → 0 ≤ X ω)
    {C c γ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hγ : 0 < γ)
    (htail : ∀ s : ℝ, 0 ≤ s → ∑ ω ∈ univ.filter (fun ω => G ω ∧ s < X ω), w ω ≤ C * Real.exp (-c * s ^ γ))
    (j : ℕ) :
    ∑ ω ∈ univ.filter G, w ω * (X ω) ^ j ≤ momentConst C c γ j := by
  let M : ℕ := max 2 (univ.sup (fun ω : Ω => Nat.ceil (X ω)) + 1)
  have hpt : ∀ ω : Ω, (if G ω then w ω * (X ω) ^ j else 0) ≤
      (if G ω ∧ X ω ≤ 2 then w ω * (2 : ℝ) ^ j else 0) +
      ∑ n ∈ Ico 2 M, if G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ) then w ω * ((n + 1 : ℕ) : ℝ) ^ j else 0 := by
    intro ω
    have hnn_sum : ∀ n ∈ Ico 2 M,
        0 ≤ if G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ) then w ω * ((n + 1 : ℕ) : ℝ) ^ j else 0 :=
      fun _ _ => by have := hw_nn ω; split_ifs <;> positivity
    by_cases hG : G ω
    · have hL : (if G ω then w ω * (X ω) ^ j else 0) = w ω * (X ω) ^ j := by split_ifs; rfl
      rw [hL]
      by_cases hle2 : X ω ≤ 2
      · have hpow : (X ω) ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (hX_nn ω hG) hle2 j
        have h1 : w ω * (X ω) ^ j ≤ w ω * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hpow (hw_nn ω)
        have hR1 : (if G ω ∧ X ω ≤ 2 then w ω * (2 : ℝ) ^ j else 0) = w ω * (2 : ℝ) ^ j := by
          split_ifs with h; rfl; exact absurd ⟨hG, hle2⟩ h
        rw [hR1]; linarith [sum_nonneg hnn_sum]
      · push Not at hle2
        let k := Nat.ceil (X ω)
        have hk3 : 3 ≤ k := by have := Nat.lt_ceil.mpr (show ((2 : ℕ) : ℝ) < X ω by norm_num; exact hle2); omega
        let n := k - 1
        have hn_mem : n ∈ Ico 2 M := mem_Ico.mpr ⟨by omega, by
          have hk_le : k ≤ univ.sup (fun ω' : Ω => Nat.ceil (X ω')) := le_sup (f := fun ω' : Ω => Nat.ceil (X ω')) (mem_univ ω)
          dsimp only [M]; omega⟩
        have hn_lt : (n : ℝ) < X ω := by
          have h1 : (k : ℝ) < X ω + 1 := Nat.ceil_lt_add_one (hX_nn ω hG)
          have h2 : (n : ℝ) = (k : ℝ) - 1 := by dsimp only [n]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          linarith
        have hn_le : X ω ≤ ((n + 1 : ℕ) : ℝ) := by
          rw [show n + 1 = k by omega]; exact Nat.le_ceil (X ω)
        have hcond : G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ) := ⟨hG, hn_lt, hn_le⟩
        have hpow : (X ω) ^ j ≤ ((n + 1 : ℕ) : ℝ) ^ j := pow_le_pow_left₀ (hX_nn ω hG) hn_le j
        have h1 : w ω * (X ω) ^ j ≤ if G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ) then w ω * ((n + 1 : ℕ) : ℝ) ^ j else 0 := by
          split_ifs; exact mul_le_mul_of_nonneg_left hpow (hw_nn ω)
        have hR1 : (if G ω ∧ X ω ≤ 2 then w ω * (2 : ℝ) ^ j else 0) = 0 := by
          split_ifs with h; linarith [h.2]; rfl
        rw [hR1, zero_add]
        exact h1.trans (single_le_sum hnn_sum hn_mem)
    · have hL : (if G ω then w ω * (X ω) ^ j else 0) = 0 := by split_ifs; rfl
      have hR1 : (if G ω ∧ X ω ≤ 2 then w ω * (2 : ℝ) ^ j else 0) = 0 := by
        split_ifs with h; exact absurd h.1 hG; rfl
      rw [hL, hR1, zero_add]; exact sum_nonneg hnn_sum
  have hpart1 : ∑ ω ∈ univ.filter (fun ω => G ω ∧ X ω ≤ 2), w ω * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j := by
    rw [← sum_mul]
    calc (∑ ω ∈ univ.filter (fun ω => G ω ∧ X ω ≤ 2), w ω) * (2 : ℝ) ^ j
        ≤ (∑ ω : Ω, w ω) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hw_nn ω)) (by positivity)
      _ = (2 : ℝ) ^ j := by rw [hw_sum, one_mul]
  have hpart2 : ∑ n ∈ Ico 2 M, ∑ ω ∈ univ.filter (fun ω => G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ)),
      w ω * ((n + 1 : ℕ) : ℝ) ^ j ≤ (2 : ℝ) ^ j * C * polyExpConst c γ (j + 2) := by
    calc _ ≤ ∑ n ∈ Ico 2 M, ((n + 1 : ℕ) : ℝ) ^ j * (C * Real.exp (-c * (n : ℝ) ^ γ)) := sum_le_sum (fun n _ => by
          rw [← sum_mul, mul_comm]
          have hsub : univ.filter (fun ω => G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ)) ⊆
              univ.filter (fun ω => G ω ∧ (n : ℝ) < X ω) :=
            fun ω hω => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.1, (mem_filter.mp hω).2.2.1⟩
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hw_nn ω)).trans (htail (n : ℝ) (Nat.cast_nonneg n)))
            (by positivity))
      _ ≤ ∑ n ∈ Ico 2 M, ((2 : ℝ) ^ j * C * polyExpConst c γ (j + 2)) * ((1 : ℝ) / ((n : ℝ) * (n : ℝ))) := sum_le_sum (fun n hn => by
          have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            push_cast; have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith
          have hpow1 : ((n + 1 : ℕ) : ℝ) ^ j ≤ (2 : ℝ) ^ j * (n : ℝ) ^ j := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn1 j
          have hpe := rpow_mul_exp_neg_le hc hγ (Nat.cast_nonneg n) (j + 2)
          have hpe' : (n : ℝ) ^ j * Real.exp (-c * (n : ℝ) ^ γ) ≤ polyExpConst c γ (j + 2) * (1 / ((n : ℝ) * (n : ℝ))) := by
            rw [mul_one_div, le_div_iff₀ (mul_pos hn_pos hn_pos)]
            calc (n : ℝ) ^ j * Real.exp (-c * (n : ℝ) ^ γ) * ((n : ℝ) * (n : ℝ))
                = (n : ℝ) ^ (j + 2) * Real.exp (-c * (n : ℝ) ^ γ) := by rw [pow_add, pow_two]; ring
              _ ≤ polyExpConst c γ (j + 2) := hpe
          calc ((n + 1 : ℕ) : ℝ) ^ j * (C * Real.exp (-c * (n : ℝ) ^ γ))
              ≤ ((2 : ℝ) ^ j * (n : ℝ) ^ j) * (C * Real.exp (-c * (n : ℝ) ^ γ)) :=
                mul_le_mul_of_nonneg_right hpow1 (mul_nonneg hC (le_of_lt (Real.exp_pos _)))
            _ = (2 : ℝ) ^ j * C * ((n : ℝ) ^ j * Real.exp (-c * (n : ℝ) ^ γ)) := by ring
            _ ≤ (2 : ℝ) ^ j * C * (polyExpConst c γ (j + 2) * (1 / ((n : ℝ) * (n : ℝ)))) :=
                mul_le_mul_of_nonneg_left hpe' (by positivity)
            _ = _ := by ring)
      _ = ((2 : ℝ) ^ j * C * polyExpConst c γ (j + 2)) * ∑ n ∈ Ico 2 M, (1 : ℝ) / ((n : ℝ) * (n : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ j * C * polyExpConst c γ (j + 2)) * 1 :=
          mul_le_mul_of_nonneg_left (inv_sq_sum_le_one M) (mul_nonneg (by positivity) (le_of_lt (polyExpConst_pos _ _ _)))
      _ = _ := mul_one _
  calc ∑ ω ∈ univ.filter G, w ω * (X ω) ^ j
      = ∑ ω : Ω, if G ω then w ω * (X ω) ^ j else 0 := sum_filter _ _
    _ ≤ ∑ ω : Ω, ((if G ω ∧ X ω ≤ 2 then w ω * (2 : ℝ) ^ j else 0) +
          ∑ n ∈ Ico 2 M, if G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ) then w ω * ((n + 1 : ℕ) : ℝ) ^ j else 0) :=
        sum_le_sum (fun ω _ => hpt ω)
    _ = (∑ ω ∈ univ.filter (fun ω => G ω ∧ X ω ≤ 2), w ω * (2 : ℝ) ^ j) +
        ∑ n ∈ Ico 2 M, ∑ ω ∈ univ.filter (fun ω => G ω ∧ (n : ℝ) < X ω ∧ X ω ≤ ((n + 1 : ℕ) : ℝ)), w ω * ((n + 1 : ℕ) : ℝ) ^ j := by
        rw [sum_add_distrib, sum_filter, sum_comm]; congr 1; exact sum_congr rfl (fun _ _ => (sum_filter _ _).symm)
    _ ≤ (2 : ℝ) ^ j + (2 : ℝ) ^ j * C * polyExpConst c γ (j + 2) := add_le_add hpart1 hpart2
    _ = momentConst C c γ j := by unfold momentConst; ring

/-! ## Section 4: Local Radius `coarseRadius` / `radiusR`, Tail Q7, and Uniform Moments -/

open Classical in
noncomputable def coarseRadius (d m : ℕ) [NeZero m] (D : Finset (TPt d m)) (z : TPt d m) : ℕ :=
  let U := U_thick d m D
  10 + (U.filter (fun y => torusDist d m z y ≤ 5)).sup (fun y => diamTorus d m (torusStepComp d m 1 U y))

open Classical in
noncomputable def radiusR {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (ω : Ω) (z : TPt d ((l + 3) / b)) : ℕ :=
  if goodGeom d l N b cfg u B_u G ω then
    coarseRadius d ((l + 3) / b) (dirtySet d l N b (cfg ω) u (B_u ω)) z
  else 0

open Classical in
lemma diam_H_le_coarseRadius {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {H : Finset (TPt d m)} (hH : H ∈ coarseMaxFilled d m D) {z y : TPt d m}
    (hyH : y ∈ H) (hzy : torusDist d m z y ≤ 5) :
    diamTorus d m H + 10 ≤ coarseRadius d m D z := by
  have hyU : y ∈ U_thick d m D := mem_U_thick_iff.mpr ⟨H, hH, y, hyH, by rw [torusDist_self]; omega⟩
  have hH_sub : H ⊆ torusStepComp d m 1 (U_thick d m D) y := fun w hw =>
    mem_torusStepComp_iff.mpr ⟨mem_U_thick_iff.mpr ⟨H, hH, w, hw, by rw [torusDist_self]; omega⟩,
      coarseMaxFilled_subset_U_thick_comp hd hm hsmall hH hyH hw⟩
  have hdiam_le : diamTorus d m H ≤ diamTorus d m (torusStepComp d m 1 (U_thick d m D) y) := by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (hH_sub ha) (hH_sub hb)
  have hyF : y ∈ (U_thick d m D).filter (fun v => torusDist d m z v ≤ 5) := mem_filter.mpr ⟨hyU, hzy⟩
  have hsup := le_sup (f := fun v => diamTorus d m (torusStepComp d m 1 (U_thick d m D) v)) hyF
  unfold coarseRadius; dsimp only; omega

open Classical in
lemma coarseRadius_lt_div_four {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100) (z : TPt d m) :
    coarseRadius d m D z ≤ m / 100 + 24 ∧ coarseRadius d m D z + 4 < m / 4 := by
  have hsup : ((U_thick d m D).filter (fun y => torusDist d m z y ≤ 5)).sup
      (fun y => diamTorus d m (torusStepComp d m 1 (U_thick d m D) y)) ≤ m / 100 + 14 := by
    rw [Finset.sup_le_iff]; intro y hy
    obtain ⟨x₀, _, hle, _⟩ := U_thick_comp_diam_le hd hm hsmall (mem_filter.mp hy).1
    have := hsmall x₀; omega
  unfold coarseRadius; dsimp only; omega

noncomputable def γ_7 (d : ℕ) : ℝ := γ_b d
noncomputable def c_7 (d : ℕ) : ℝ := c_b d / (2 * (6 : ℝ) ^ (γ_b d))
noncomputable def C_7 (d : ℕ) : ℝ :=
  max (Real.exp (c_7 d * (30 : ℝ) ^ (γ_7 d))) (C_b d * (17 : ℝ) ^ d * dyadicExpConst d (c_b d) (γ_b d))

lemma γ_7_pos (d : ℕ) : 0 < γ_7 d := γ_b_pos d
lemma c_7_pos (d : ℕ) : 0 < c_7 d := div_pos (c_b_pos d) (by have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (γ_b d); positivity)
lemma C_7_pos (d : ℕ) : 0 < C_7 d := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)

open Classical in
theorem radius_tail_Q7 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d l N b : ℕ} [NeZero ((l + 3) / b)] {β p_eff M0 : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (cfg : Ω → SwitchCfg d l N)
    (hcfg_marg : ∀ τ : SwitchCfg d l N, ∑ ω ∈ univ.filter (fun ω => cfg ω = τ), w ω = bernWeight d l N (β / (N : ℝ)) τ)
    (G : Ω → Prop) (u : Fin N) (B_u : Ω → Finset (X d l))
    (hsparse_B : ∀ S : Finset (X d l),
      (∀ (x₀ : X d l) (r : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card : ℝ) ≤ M0 * (1 + (r : ℝ)) ^ alpha_coarse) →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B_u ω), w ω ≤ p_eff ^ S.card)
    (z : TPt d ((l + 3) / b)) (s : ℝ) (hs : 0 ≤ s) :
    ∑ ω ∈ univ.filter (fun ω : Ω => goodGeom d l N b cfg u B_u G ω ∧ s < (radiusR d l N b cfg u B_u G ω z : ℝ)), w ω ≤
      C_7 d * Real.exp (-c_7 d * s ^ (γ_7 d)) := by
  let m := (l + 3) / b
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hs30 : s < 30
  · have h1 : ∑ ω ∈ univ.filter (fun ω : Ω => goodGeom d l N b cfg u B_u G ω ∧ s < (radiusR d l N b cfg u B_u G ω z : ℝ)), w ω ≤ 1 := by
      rw [← hw_sum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hw_nn ω)
    have hexp : s ^ (γ_7 d) ≤ (30 : ℝ) ^ (γ_7 d) := Real.rpow_le_rpow hs (le_of_lt hs30) (le_of_lt (γ_7_pos d))
    have h2 : 1 ≤ Real.exp (c_7 d * (30 : ℝ) ^ (γ_7 d)) * Real.exp (-c_7 d * s ^ (γ_7 d)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [c_7_pos d])
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))))
  · push Not at hs30
    let r0 := Nat.floor (s - 24)
    have hr0_ge : 6 ≤ r0 := Nat.le_floor (by norm_num; linarith)
    have hr0_le : (r0 : ℝ) ≤ s - 24 := Nat.floor_le (by linarith)
    have hs_lt_r0 : s - 24 < (r0 : ℝ) + 1 := Nat.lt_floor_add_one (s - 24)
    let Kmax := Nat.log 2 (m / 50) + 1
    let K := (range Kmax).filter (fun k => r0 * 2 ^ k ≤ m / 50)
    have hcover : ∀ ω : Ω, goodGeom d l N b cfg u B_u G ω ∧ s < (radiusR d l N b cfg u B_u G ω z : ℝ) →
        ∃ k ∈ K, ∃ w₁ : TPt d m, torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k) ∧
          G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) w₁ ∧
          ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) w₁ w₂ ∧
            r0 * 2 ^ k ≤ torusDist d m w₁ w₂ := by
      rintro ω ⟨hgood, hgt⟩
      have hrad_eq : radiusR d l N b cfg u B_u G ω z = coarseRadius d m (dirtySet d l N b (cfg ω) u (B_u ω)) z := by
        unfold radiusR; simp only [hgood, ↓reduceIte]; rfl
      rw [hrad_eq] at hgt
      let D := dirtySet d l N b (cfg ω) u (B_u ω)
      let U := U_thick d m D
      let F := U.filter (fun y => torusDist d m z y ≤ 5)
      have hFne : F.Nonempty := by
        by_contra hem
        have hgt' : s < ((10 + F.sup (fun y => diamTorus d m (torusStepComp d m 1 U y)) : ℕ) : ℝ) := hgt
        rw [not_nonempty_iff_eq_empty.mp hem] at hgt'
        simp at hgt'; linarith
      obtain ⟨y, hyF, hy_sup⟩ := exists_mem_eq_sup F hFne (fun v => diamTorus d m (torusStepComp d m 1 U v))
      obtain ⟨x₀, hx₀D, hdiam_le, hdist_le⟩ := U_thick_comp_diam_le (by omega) hm200 hgood.2 (mem_filter.mp hyF).1
      let K24 := torusStepComp d m 24 D x₀
      let R := diamTorus d m K24
      have hR_lt : R < m / 100 := hgood.2 x₀
      have hR_ge_r0 : r0 ≤ R := by
        have h1 : s < ((10 + diamTorus d m (torusStepComp d m 1 U y) : ℕ) : ℝ) := by
          simpa [coarseRadius, D, U, F, hy_sup] using hgt
        have h2 : s < (R : ℝ) + 24 := by
          have : (diamTorus d m (torusStepComp d m 1 U y) : ℝ) ≤ (R : ℝ) + 14 := by exact_mod_cast hdiam_le
          push_cast at h1; linarith
        exact Nat.floor_le_of_le (by linarith)
      obtain ⟨w₁, hw₁K, w₂, hw₂K, hw12⟩ := exists_diamTorus_pair (⟨x₀, mem_torusStepComp_self hx₀D⟩ : K24.Nonempty)
      let k := Nat.log 2 (R / r0)
      have hk_lo : r0 * 2 ^ k ≤ R := by
        have h1 := Nat.pow_log_le_self 2 (show R / r0 ≠ 0 by have := Nat.div_pos hR_ge_r0 (by omega); omega)
        calc r0 * 2 ^ k ≤ r0 * (R / r0) := Nat.mul_le_mul_left r0 h1
          _ ≤ R := Nat.mul_div_le R r0
      have hk_hi : R < r0 * 2 ^ (k + 1) := by
        have h1 : R / r0 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (R / r0)
        have h2 : R < r0 * (R / r0 + 1) := by have := Nat.lt_div_mul_add (a := R) (b := r0) (by omega); nlinarith
        have h3 : r0 * (R / r0 + 1) ≤ r0 * 2 ^ (k + 1) := Nat.mul_le_mul_left r0 (by omega)
        omega
      have hrk_m50 : r0 * 2 ^ k ≤ m / 50 := by omega
      have hkK : k ∈ K := mem_filter.mpr ⟨mem_range.mpr (by
        by_contra hge; have h1 : 2 ^ Kmax ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : m / 50 < 2 ^ Kmax := Nat.lt_pow_succ_log_self (by norm_num) (m / 50)
        have h3 : 2 ^ k ≤ r0 * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
        omega), hrk_m50⟩
      have hzw1 : torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k) := by
        have hy_in : y ∈ torusStepComp d m 1 U y := mem_torusStepComp_self (mem_filter.mp hyF).1
        have hzy : torusDist d m z y ≤ 5 := (mem_filter.mp hyF).2
        have hx0y : torusDist d m x₀ y ≤ R + 7 := hdist_le y hy_in
        have hx0w1 : torusDist d m x₀ w₁ ≤ R := torusDist_le_diamTorus (mem_torusStepComp_self hx₀D) hw₁K
        have ht1 := torusDist_triangle d m z y w₁
        have ht2 := torusDist_triangle d m y x₀ w₁
        rw [torusDist_comm d m y x₀] at ht2
        have h2k : r0 * 2 ^ (k + 1) = 2 * (r0 * 2 ^ k) := by rw [pow_succ]; ring
        omega
      have hrel : torusStepRel d m 24 D w₁ w₂ :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (mem_torusStepComp_iff.mp hw₁K).2) (mem_torusStepComp_iff.mp hw₂K).2
      exact ⟨k, hkK, w₁, hzw1, hgood.1, mem_dirtySet_iff.mp (torusStepComp_subset _ _ hw₁K), w₂, hrel, by omega⟩
    have hunion : ∑ ω ∈ univ.filter (fun ω : Ω => goodGeom d l N b cfg u B_u G ω ∧ s < (radiusR d l N b cfg u B_u G ω z : ℝ)), w ω ≤
        ∑ k ∈ K, ∑ w₁ ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
          ∑ ω ∈ univ.filter (fun ω : Ω => G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) w₁ ∧
            ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) w₁ w₂ ∧
              r0 * 2 ^ k ≤ torusDist d m w₁ w₂), w ω := by
      rw [sum_filter]
      calc _ ≤ ∑ ω : Ω, ∑ k ∈ K, ∑ w₁ ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
            if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) w₁ ∧
              ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) w₁ w₂ ∧
                r0 * 2 ^ k ≤ torusDist d m w₁ w₂
            then w ω else 0 := sum_le_sum (fun ω _ => by
          have hnn1 : ∀ k ∈ K, 0 ≤ ∑ w₁ ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
              if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) w₁ ∧
                ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) w₁ w₂ ∧
                  r0 * 2 ^ k ≤ torusDist d m w₁ w₂
              then w ω else 0 := fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> linarith [hw_nn ω])
          split_ifs with hω
          · obtain ⟨k, hkK, w₁, hzw1, hcond⟩ := hcover ω hω
            have hnn2 : ∀ v ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
                0 ≤ if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) v ∧
                  ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) v w₂ ∧
                    r0 * 2 ^ k ≤ torusDist d m v w₂
                then w ω else 0 := fun _ _ => by split_ifs <;> linarith [hw_nn ω]
            have h1 : w ω ≤ ∑ v ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
                if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) v ∧
                  ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) v w₂ ∧
                    r0 * 2 ^ k ≤ torusDist d m v w₂
                then w ω else 0 := by
              calc w ω = if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) w₁ ∧
                    ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) w₁ w₂ ∧
                      r0 * 2 ^ k ≤ torusDist d m w₁ w₂
                  then w ω else 0 := by simp [hcond]
                _ ≤ _ := single_le_sum hnn2 (mem_filter.mpr ⟨mem_univ _, hzw1⟩)
            exact h1.trans (single_le_sum hnn1 hkK)
          · exact sum_nonneg hnn1)
        _ = ∑ k ∈ K, ∑ w₁ ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
              ∑ ω : Ω, if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) w₁ ∧
                ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) w₁ w₂ ∧
                  r0 * 2 ^ k ≤ torusDist d m w₁ w₂
              then w ω else 0 := by
            rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => (sum_filter _ _).symm))
    have hband : ∀ k ∈ K,
        ∑ w₁ ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
          ∑ ω ∈ univ.filter (fun ω : Ω => G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) w₁ ∧
            ∃ w₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) w₁ w₂ ∧
              r0 * 2 ^ k ≤ torusDist d m w₁ w₂), w ω ≤
        C_b d * (17 : ℝ) ^ d * (((r0 : ℝ) * (2 : ℝ) ^ k) ^ d * Real.exp (-c_b d * ((r0 : ℝ) * (2 : ℝ) ^ k) ^ (γ_b d))) := by
      intro k hkK
      have hrk1 : 1 ≤ r0 * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
      have hrk_le : r0 * 2 ^ k ≤ m / 50 := (mem_filter.mp hkK).2
      have hcard : (univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k))).card ≤
          (17 * (r0 * 2 ^ k)) ^ d := by
        have heq : univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)) =
            univ.filter (fun w₁ : TPt d m => torusDist d m w₁ z ≤ 8 * (r0 * 2 ^ k)) := by
          ext w₁; simp [torusDist_comm]
        rw [heq]
        exact (card_torusBall_le d m z (8 * (r0 * 2 ^ k))).trans (Nat.pow_le_pow_left (by omega) d)
      calc _ ≤ ∑ _w₁ ∈ univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k)),
              (C_b d * Real.exp (-c_b d * ((r0 * 2 ^ k : ℕ) : ℝ) ^ (γ_b d))) :=
            sum_le_sum (fun w₁ _ => dirty_cluster_tail_eq_b hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum
              cfg hcfg_marg G u B_u hsparse_B w₁ (r0 * 2 ^ k) hrk1 hrk_le)
        _ = ((univ.filter (fun w₁ : TPt d m => torusDist d m z w₁ ≤ 8 * (r0 * 2 ^ k))).card : ℝ) *
            (C_b d * Real.exp (-c_b d * ((r0 * 2 ^ k : ℕ) : ℝ) ^ (γ_b d))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (((17 * (r0 * 2 ^ k)) ^ d : ℕ) : ℝ) *
            (C_b d * Real.exp (-c_b d * ((r0 * 2 ^ k : ℕ) : ℝ) ^ (γ_b d))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (le_of_lt (C_b_pos d)) (le_of_lt (Real.exp_pos _)))
        _ = C_b d * (17 : ℝ) ^ d * (((r0 : ℝ) * (2 : ℝ) ^ k) ^ d * Real.exp (-c_b d * ((r0 : ℝ) * (2 : ℝ) ^ k) ^ (γ_b d))) := by
            push_cast; rw [mul_pow]; ring
    have hr0_1 : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast (show 1 ≤ r0 by omega)
    have hdyad := stretched_exp_dyadic_sum d (c_b_pos d) (γ_b_pos d) hr0_1 Kmax
    have hs6 : s / 6 ≤ (r0 : ℝ) := by linarith
    have hexp_cmp : Real.exp (-(c_b d / 2) * (r0 : ℝ) ^ (γ_b d)) ≤ Real.exp (-c_7 d * s ^ (γ_7 d)) := by
      apply Real.exp_le_exp.mpr
      have h1 : (s / 6) ^ (γ_b d) ≤ (r0 : ℝ) ^ (γ_b d) :=
        Real.rpow_le_rpow (by linarith) hs6 (le_of_lt (γ_b_pos d))
      rw [Real.div_rpow hs (by norm_num : (0 : ℝ) ≤ 6)] at h1
      have h2 : c_7 d * s ^ (γ_7 d) = (c_b d / 2) * (s ^ (γ_b d) / (6 : ℝ) ^ (γ_b d)) := by
        unfold c_7 γ_7; ring
      rw [neg_mul, neg_mul, neg_le_neg_iff, h2]
      exact mul_le_mul_of_nonneg_left h1 (by linarith [c_b_pos d])
    calc ∑ ω ∈ univ.filter (fun ω : Ω => goodGeom d l N b cfg u B_u G ω ∧ s < (radiusR d l N b cfg u B_u G ω z : ℝ)), w ω
        ≤ ∑ k ∈ K, C_b d * (17 : ℝ) ^ d * (((r0 : ℝ) * (2 : ℝ) ^ k) ^ d * Real.exp (-c_b d * ((r0 : ℝ) * (2 : ℝ) ^ k) ^ (γ_b d))) :=
          hunion.trans (sum_le_sum hband)
      _ ≤ ∑ k ∈ range Kmax, C_b d * (17 : ℝ) ^ d * (((r0 : ℝ) * (2 : ℝ) ^ k) ^ d * Real.exp (-c_b d * ((r0 : ℝ) * (2 : ℝ) ^ k) ^ (γ_b d))) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (mul_nonneg (le_of_lt (C_b_pos d)) (by positivity))
            (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))))
      _ = C_b d * (17 : ℝ) ^ d * ∑ k ∈ range Kmax, ((r0 : ℝ) * (2 : ℝ) ^ k) ^ d * Real.exp (-c_b d * ((r0 : ℝ) * (2 : ℝ) ^ k) ^ (γ_b d)) :=
          (mul_sum _ _ _).symm
      _ ≤ C_b d * (17 : ℝ) ^ d * (dyadicExpConst d (c_b d) (γ_b d) * Real.exp (-(c_b d / 2) * (r0 : ℝ) ^ (γ_b d))) :=
          mul_le_mul_of_nonneg_left hdyad (mul_nonneg (le_of_lt (C_b_pos d)) (by positivity))
      _ ≤ (C_b d * (17 : ℝ) ^ d * dyadicExpConst d (c_b d) (γ_b d)) * Real.exp (-c_7 d * s ^ (γ_7 d)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hexp_cmp (mul_nonneg (mul_nonneg (le_of_lt (C_b_pos d)) (by positivity))
            (le_of_lt (dyadicExpConst_pos d (c_b_pos d) (γ_b_pos d))))
      _ ≤ C_7 d * Real.exp (-c_7 d * s ^ (γ_7 d)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))

open Classical in
theorem radius_moment_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d l N b : ℕ} [NeZero ((l + 3) / b)] {β p_eff M0 : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (cfg : Ω → SwitchCfg d l N)
    (hcfg_marg : ∀ τ : SwitchCfg d l N, ∑ ω ∈ univ.filter (fun ω => cfg ω = τ), w ω = bernWeight d l N (β / (N : ℝ)) τ)
    (G : Ω → Prop) (u : Fin N) (B_u : Ω → Finset (X d l))
    (hsparse_B : ∀ S : Finset (X d l),
      (∀ (x₀ : X d l) (r : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card : ℝ) ≤ M0 * (1 + (r : ℝ)) ^ alpha_coarse) →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B_u ω), w ω ≤ p_eff ^ S.card)
    (j : ℕ) (z : TPt d ((l + 3) / b)) :
    ∑ ω ∈ univ.filter (goodGeom d l N b cfg u B_u G), w ω * (radiusR d l N b cfg u B_u G ω z : ℝ) ^ j ≤
      momentConst (C_7 d) (c_7 d) (γ_7 d) j :=
  moment_bound_of_stretched_exp_tail hw_nn hw_sum (fun _ _ => Nat.cast_nonneg _)
    (le_of_lt (C_7_pos d)) (c_7_pos d) (γ_7_pos d)
    (fun s hs => radius_tail_Q7 hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B z s hs) j

end Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
