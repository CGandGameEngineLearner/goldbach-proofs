import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.HoleDetour
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry

/-!
# Coarse Rerouting, Clean-Block Fine-Hole Connectivity, Coarse Extension, and Fine Detour Paths

Pure Mathlib (finite sums only, no MeasureTheory):
1. Coarse rerouting map `coarseReroute` and simple dirty-avoiding coarse detour paths `exists_coarse_detour_path`.
2. Clean-block fine-hole connectivity, `same_block_hole_diff_le`, and adjacent clean-block fine-hole paths.
3. Coarse extension `coarseExt`, simple fine hole detour paths `fineDetourPath`, `fineEdgeLoad`, and `coarseLoad`.
-/

/-! ## Section 1: Coarse Rerouting Map and Simple Clean Coarse Detour Paths -/

def coarseAdj (d m : ℕ) (a b : TPt d m) : Prop :=
  ∃ i : Fin d, b = a + eVecT d m i ∨ a = b + eVecT d m i

open Classical in
noncomputable def coarseReroute (d m : ℕ) (hd : 1 ≤ d) (D : Finset (TPt d m)) (z : TPt d m) : TPt d m :=
  if h : ∃ H ∈ coarseMaxFilled d m D, z ∈ H then coarseOuterRep d m hd D h.choose else z

open Classical in
lemma coarseReroute_eq_of_mem {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {H : Finset (TPt d m)} (hH : H ∈ coarseMaxFilled d m D) {z : TPt d m} (hz : z ∈ H) :
    coarseReroute d m (by omega) D z = coarseOuterRep d m (by omega) D H := by
  have hex : ∃ K ∈ coarseMaxFilled d m D, z ∈ K := ⟨H, hH, hz⟩
  simp only [coarseReroute, hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  have heq : hex.choose = H := by
    by_contra hne
    exact disjoint_left.mp (coarseMaxFilled_pairwise_disjoint hd hm hsmall hspec.1 hH hne) hspec.2 hz
  rw [heq]

open Classical in
lemma coarseReroute_eq_self {d m : ℕ} (hd : 1 ≤ d) (D : Finset (TPt d m)) {z : TPt d m}
    (hz : ∀ H ∈ coarseMaxFilled d m D, z ∉ H) :
    coarseReroute d m hd D z = z := by
  have hnot : ¬ ∃ H ∈ coarseMaxFilled d m D, z ∈ H := by rintro ⟨H, hH, hzH⟩; exact hz H hH hzH
  simp only [coarseReroute, hnot, ↓reduceDIte]

open Classical in
lemma coarseReroute_not_mem_D {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m) {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100) (z : TPt d m) :
    coarseReroute d m (by omega) D z ∉ D := by
  by_cases h : ∃ H ∈ coarseMaxFilled d m D, z ∈ H
  · rcases h with ⟨H, hH, hzH⟩
    rw [coarseReroute_eq_of_mem hd hm hsmall hH hzH]
    obtain ⟨_, _, _, hclean, _⟩ := coarseOuterRep_spec hd hm hsmall hH
    exact hclean _ (by rw [torusDist_self]; omega)
  · rw [coarseReroute_eq_self (by omega) D (fun H hH hzH => h ⟨H, hH, hzH⟩)]
    intro hzD; obtain ⟨H, hH, hzH⟩ := mem_coarseMaxFilled_of_mem_D hm hzD
    exact h ⟨H, hH, hzH⟩

open Classical in
lemma torusDist_coarseReroute_le_coarseRadius {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m)
    {D : Finset (TPt d m)} (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100) (z : TPt d m) :
    torusDist d m z (coarseReroute d m (by omega) D z) ≤ coarseRadius d m D z := by
  by_cases h : ∃ H ∈ coarseMaxFilled d m D, z ∈ H
  · rcases h with ⟨H, hH, hzH⟩
    rw [coarseReroute_eq_of_mem hd hm hsmall hH hzH]
    obtain ⟨_, _, _, _, hdist⟩ := coarseOuterRep_spec hd hm hsmall hH
    have hdiam := diam_H_le_coarseRadius hd hm hsmall hH hzH (by rw [torusDist_self]; omega)
    have := hdist z hzH; omega
  · rw [coarseReroute_eq_self (by omega) D (fun H hH hzH => h ⟨H, hH, hzH⟩), torusDist_self]
    exact Nat.zero_le _

open Classical in
private lemma lift_step8Comp_eq {d m : ℕ} [NeZero m] (hm : 200 ≤ m)
    {D : Finset (TPt d m)} (u x₀ : TPt d m) (hx₀D : x₀ ∈ D)
    (huC : ∀ x ∈ torusStepComp d m 8 D x₀, torusDist d m u x ≤ m / 8) :
    let B : Finset (HoleDetour.ZPt d) := (D.filter (fun w => torusDist d m u w ≤ m / 4)).image (liftFrom d m u)
    HoleDetour.step8Comp B (liftFrom d m u x₀) = (torusStepComp d m 8 D x₀).image (liftFrom d m u) := by
  dsimp only
  let B : Finset (HoleDetour.ZPt d) := (D.filter (fun w => torusDist d m u w ≤ m / 4)).image (liftFrom d m u)
  let C := torusStepComp d m 8 D x₀
  have hC_sub_B : C.image (liftFrom d m u) ⊆ B := fun q hq => by
    obtain ⟨x, hxC, rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ (mem_filter.mpr ⟨torusStepComp_subset _ _ hxC, le_trans (huC x hxC) (by omega)⟩)
  ext q; simp only [HoleDetour.step8Comp, mem_filter]; constructor
  · rintro ⟨hqB, hrel⟩
    have haux : ∀ p₁ p₂, HoleDetour.step8Rel B p₁ p₂ → (p₁ ∈ C.image (liftFrom d m u) ↔ p₂ ∈ C.image (liftFrom d m u)) := by
      intro p₁ p₂ h; induction h with
      | rel a b hab =>
        obtain ⟨wa, hwa, rfl⟩ := mem_image.mp hab.1; obtain ⟨wb, hwb, rfl⟩ := mem_image.mp hab.2.1
        have hab_d : torusDist d m wa wb ≤ 8 := by
          rw [← linfDist_liftFrom_eq u wa wb (mem_filter.mp hwa).2 (mem_filter.mp hwb).2]; exact hab.2.2
        have hrel_ab : torusStepRel d m 8 D wa wb := Relation.EqvGen.rel wa wb ⟨(mem_filter.mp hwa).1, (mem_filter.mp hwb).1, hab_d⟩
        constructor <;> intro hm' <;> obtain ⟨c, hcC, hce⟩ := mem_image.mp hm'
        · have hcw : c = wa := by have := congrArg (projFrom d m u) hce; rwa [projFrom_liftFrom, projFrom_liftFrom] at this
          subst hcw; exact mem_image_of_mem _ (mem_torusStepComp_iff.mpr ⟨(mem_filter.mp hwb).1,
            Relation.EqvGen.trans _ _ _ (mem_torusStepComp_iff.mp hcC).2 hrel_ab⟩)
        · have hcw : c = wb := by have := congrArg (projFrom d m u) hce; rwa [projFrom_liftFrom, projFrom_liftFrom] at this
          subst hcw; exact mem_image_of_mem _ (mem_torusStepComp_iff.mpr ⟨(mem_filter.mp hwa).1,
            Relation.EqvGen.trans _ _ _ (mem_torusStepComp_iff.mp hcC).2 (Relation.EqvGen.symm _ _ hrel_ab)⟩)
      | refl _ => exact Iff.rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (haux _ _ hrel).mp (mem_image_of_mem _ (mem_torusStepComp_self hx₀D))
  · intro hqC; refine ⟨hC_sub_B hqC, ?_⟩
    obtain ⟨x, hxC, rfl⟩ := mem_image.mp hqC
    obtain ⟨L, hLp, hLh, hLl⟩ := exists_torusStepPath_of_rel hx₀D (mem_torusStepComp_iff.mp hxC).2
    have hLC : ∀ w ∈ L, w ∈ C := fun w hw => by
      have haux : ∀ M : List (TPt d m), IsTorusStepPath d m 8 D M → (∃ a, M.head? = some a ∧ a ∈ C) → ∀ w ∈ M, w ∈ C := by
        intro M hMp ⟨a, ha, haC⟩; induction M generalizing a with
        | nil => simp [IsTorusStepPath] at hMp
        | cons p rest ih =>
          simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
          cases rest with
          | nil => intro w hw; simp at hw; subst hw; exact haC
          | cons r rs =>
            have hrD : r ∈ D := isTorusStepPath_mem hMp.2.2 r List.mem_cons_self
            have hrC : r ∈ C := mem_torusStepComp_iff.mpr ⟨hrD,
              Relation.EqvGen.trans _ _ _ (mem_torusStepComp_iff.mp haC).2 (Relation.EqvGen.rel p r ⟨hMp.1, hrD, hMp.2.1⟩)⟩
            intro w hw; rcases List.mem_cons.mp hw with rfl | hrest; exact haC; exact ih hMp.2.2 r rfl hrC w hrest
      exact haux L hLp ⟨x₀, hLh, mem_torusStepComp_self hx₀D⟩ w hw
    have hrelL : ∀ M : List (TPt d m), IsTorusStepPath d m 8 D M → (∀ w ∈ M, w ∈ C) →
        ∀ a b, M.head? = some a → M.getLast? = some b → HoleDetour.step8Rel B (liftFrom d m u a) (liftFrom d m u b) := by
      intro M hMp hMC; induction M with
      | nil => simp [IsTorusStepPath] at hMp
      | cons p rest ih =>
        intro a b hh hl; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        cases rest with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact Relation.EqvGen.refl _
        | cons r rs =>
          rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hl
          have hpC := hMC p List.mem_cons_self; have hrC := hMC r (List.mem_cons_of_mem p List.mem_cons_self)
          have hst : HoleDetour.linfDist (liftFrom d m u p) (liftFrom d m u r) ≤ 8 := by
            change TreeSparsity.linfDist _ _ ≤ 8
            rw [linfDist_liftFrom_eq u p r (le_trans (huC p hpC) (by omega)) (le_trans (huC r hrC) (by omega))]; exact hMp.2.1
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hC_sub_B (mem_image_of_mem _ hpC), hC_sub_B (mem_image_of_mem _ hrC), hst⟩)
            (ih hMp.2.2 (fun w hw => hMC w (List.mem_cons_of_mem p hw)) r b rfl hl)
    exact hrelL L hLp hLC x₀ x hLh hLl

open Classical in
private lemma lift_coarseOuterRep_mem_outerBdry {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m)
    {D : Finset (TPt d m)} (u : TPt d m) (H : Finset (TPt d m))
    (hex : ∃ x ∈ D, filledOfComp d m (torusStepComp d m 8 D x) = H)
    (hdiamC : diamTorus d m (torusStepComp d m 8 D hex.choose) < m / 100)
    (huC : ∀ x ∈ torusStepComp d m 8 D hex.choose, torusDist d m u x ≤ m / 8)
    (hdiamH_lt : diamTorus d m H + 4 < m / 4)
    (hq_rad : ∀ q ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd ((torusStepComp d m 8 D hex.choose).image (liftFrom d m u))),
      TreeSparsity.linfDist 0 q ≤ diamTorus d m H + 1) :
    liftFrom d m u (coarseOuterRep d m (by omega) D H) ∈
      HoleDetour.outerBdry (HoleDetour.fillHoles (HoleDetour.fourNhbd ((torusStepComp d m 8 D hex.choose).image (liftFrom d m u)))) := by
  let x₀ := hex.choose; have hx₀D : x₀ ∈ D := hex.choose_spec.1
  let C := torusStepComp d m 8 D x₀; have hCne : C.Nonempty := ⟨x₀, mem_torusStepComp_self hx₀D⟩
  have hdiamC' : diamTorus d m C < m / 100 := hdiamC
  let HZ := HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m u)))
  let a := hCne.choose; have haC : a ∈ C := hCne.choose_spec
  let t := liftFrom d m u a
  let rZa := HoleDetour.filledRep (by omega : 1 ≤ d) (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a))))
  have hCne' : (torusStepComp d m 8 D hex.choose).Nonempty := hCne
  have hrep_eq : coarseOuterRep d m (by omega) D H = projFrom d m a rZa := by
    simp only [coarseOuterRep, hex, ↓reduceDIte, coarseOuterRepOfComp, hCne']; rfl
  have hrZa_mem : rZa ∈ HoleDetour.outerBdry (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a)))) :=
    HoleDetour.filledRep_mem_outerBdry (by omega)
      ⟨0, HoleDetour.subset_fillHoles _ ((HoleDetour.mem_fourNhbd_iff _ _).mpr
        ⟨0, by rw [← liftFrom_self d m a]; exact mem_image_of_mem _ haC, by simp [HoleDetour.linfDist_self]⟩)⟩
  have hshift : C.image (liftFrom d m u) = (C.image (liftFrom d m a)).image (· + t) := by
    ext q; simp only [mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨liftFrom d m a x, ⟨x, hx, rfl⟩, (liftFrom_shift u a x (huC a haC) (le_trans (torusDist_le_diamTorus haC hx) (by omega)) (by omega)).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, liftFrom_shift u a x (huC a haC) (le_trans (torusDist_le_diamTorus haC hx) (by omega)) (by omega)⟩
  have hHZ_tr : HZ = (HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m a)))).image (· + t) := by
    dsimp only [HZ]; rw [hshift, fourNhbd_translate, fillHoles_translate hd]
  have hrt_mem : rZa + t ∈ HoleDetour.outerBdry HZ := by
    rw [hHZ_tr, outerBdry_translate]; exact mem_image_of_mem _ hrZa_mem
  have hrt_rad : TreeSparsity.linfDist 0 (rZa + t) ≤ diamTorus d m H + 2 := by
    obtain ⟨_, qZ, hqZ, s, hsq⟩ := (HoleDetour.mem_outerBdry_iff _ _).mp hrt_mem
    have hstep : TreeSparsity.linfDist qZ (rZa + t) ≤ 1 := by
      change HoleDetour.linfDist qZ (rZa + t) ≤ 1; rw [hsq]; exact HoleDetour.linfDist_add_stepDir qZ s
    have := hq_rad qZ hqZ; exact le_trans (TreeSparsity.linfDist_triangle 0 qZ (rZa + t)) (by omega)
  have hproj_eq : projFrom d m u (rZa + t) = coarseOuterRep d m (by omega) D H := by
    rw [hrep_eq, projFrom_add_liftFrom]
  have hl_eq : liftFrom d m u (coarseOuterRep d m (by omega) D H) = rZa + t := by
    rw [← hproj_eq, liftFrom_projFrom u (rZa + t) (by omega)]
  rwa [hl_eq]

open Classical in
private lemma lift_filled_comp_spec {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m)
    {D : Finset (TPt d m)} (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    (u : TPt d m) (H : Finset (TPt d m)) (hH : H ∈ coarseMaxFilled d m D)
    (y : TPt d m) (hyH : y ∈ H) (huy : torusDist d m u y ≤ 1) :
    let B : Finset (HoleDetour.ZPt d) := (D.filter (fun w => torusDist d m u w ≤ m / 4)).image (liftFrom d m u)
    let SafeZ : HoleDetour.ZPt d → Prop := fun z =>
      z ∉ B ∧ TreeSparsity.linfDist 0 z ≤ coarseRadius d m D u
    ∃ x₀ ∈ D,
      let C := torusStepComp d m 8 D x₀
      let HZ := HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m u)))
      H = HZ.image (projFrom d m u) ∧
      HoleDetour.step8Comp B (liftFrom d m u x₀) = C.image (liftFrom d m u) ∧
      liftFrom d m u (coarseOuterRep d m (by omega) D H) ∈ HoleDetour.outerBdry HZ ∧
      (∀ q ∈ HZ, TreeSparsity.linfDist 0 q ≤ diamTorus d m H + 1) ∧
      (∀ z : HoleDetour.ZPt d, z ∈ HZ ↔ projFrom d m u z ∈ H ∧ TreeSparsity.linfDist 0 z ≤ m / 4) ∧
      (∀ a ∈ HoleDetour.outerBdry HZ, ∀ b ∈ HoleDetour.outerBdry HZ,
        ∃ w : List (Fin d × Bool), HoleDetour.walkStaysIn SafeZ a w ∧ HoleDetour.walkEnd a w = b) := by
  dsimp only
  let B : Finset (HoleDetour.ZPt d) := (D.filter (fun w => torusDist d m u w ≤ m / 4)).image (liftFrom d m u)
  let SafeZ : HoleDetour.ZPt d → Prop := fun z =>
    z ∉ B ∧ TreeSparsity.linfDist 0 z ≤ coarseRadius d m D u
  have hrad_le : coarseRadius d m D u + 4 < m / 4 := (coarseRadius_lt_div_four hd hm hsmall u).2
  have hex : ∃ x ∈ D, filledOfComp d m (torusStepComp d m 8 D x) = H :=
    mem_coarseAllFilled_iff.mp (mem_coarseMaxFilled_iff.mp hH).1
  let x₀ := hex.choose; have hx₀D : x₀ ∈ D := hex.choose_spec.1
  have hHeq : filledOfComp d m (torusStepComp d m 8 D x₀) = H := hex.choose_spec.2
  let C := torusStepComp d m 8 D x₀; have hCne : C.Nonempty := ⟨x₀, mem_torusStepComp_self hx₀D⟩
  have hdiamC : diamTorus d m C < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x₀ ha) (torusStepComp_mono (by omega : 8 ≤ 24) D x₀ hb)) (hsmall x₀)
  have huC : ∀ x ∈ C, torusDist d m u x ≤ m / 8 := fun x hx => by
    have hyx : torusDist d m y x ≤ diamTorus d m C + 4 := by
      rw [torusDist_comm]; exact (filledOfComp_diam_le hd hm hCne hdiamC).2 x hx y (hHeq.symm ▸ hyH)
    exact le_trans (torusDist_triangle d m u y x) (by omega)
  obtain ⟨hH_img, hbnd⟩ := filledOfComp_eq_lift_at hd hm hCne hdiamC u huC
  let HZ := HoleDetour.fillHoles (HoleDetour.fourNhbd (C.image (liftFrom d m u)))
  have hH_eq_img : H = HZ.image (projFrom d m u) := hHeq.symm.trans hH_img
  have hdiamH_rad : diamTorus d m H + 10 ≤ coarseRadius d m D u := diam_H_le_coarseRadius hd hm hsmall hH hyH (by omega)
  have hq_rad : ∀ q ∈ HZ, TreeSparsity.linfDist 0 q ≤ diamTorus d m H + 1 := fun q hq => by
    have hqp : projFrom d m u q ∈ H := by rw [hH_eq_img]; exact mem_image_of_mem _ hq
    have hdist : TreeSparsity.linfDist 0 q = torusDist d m u (projFrom d m u q) :=
      (torusDist_projFrom_zero u q (le_trans (hbnd q hq) (by omega))).symm
    rw [hdist]; exact le_trans (torusDist_triangle d m u y (projFrom d m u q)) (by have := torusDist_le_diamTorus hyH hqp; omega)
  have hB_comp : HoleDetour.step8Comp B (liftFrom d m u x₀) = C.image (liftFrom d m u) :=
    lift_step8Comp_eq hm u x₀ hx₀D huC
  have hrep_bdry : liftFrom d m u (coarseOuterRep d m (by omega) D H) ∈ HoleDetour.outerBdry HZ :=
    lift_coarseOuterRep_mem_outerBdry hd hm u H hex hdiamC huC (by omega) hq_rad
  refine ⟨x₀, hx₀D, hH_eq_img, hB_comp, hrep_bdry, hq_rad, ?_, ?_⟩
  · intro z; constructor
    · intro hz; exact ⟨by rw [hH_eq_img]; exact mem_image_of_mem _ hz, le_trans (hbnd z hz) (by omega)⟩
    · rintro ⟨hzH, hzrad⟩; rw [hH_eq_img] at hzH; obtain ⟨q, hq, hqz⟩ := mem_image.mp hzH
      have h1 := liftFrom_projFrom u q (by have := hbnd q hq; omega)
      have h2 := liftFrom_projFrom u z (by omega)
      rwa [show z = q by rw [← h1, ← h2, hqz]]
  · intro a ha b hb
    have hHZ_eq : HoleDetour.fillHoles (HoleDetour.fourNhbd (HoleDetour.step8Comp B (liftFrom d m u x₀))) = HZ :=
      congrArg (fun S => HoleDetour.fillHoles (HoleDetour.fourNhbd S)) hB_comp
    have ha' : a ∈ HoleDetour.outerBdry (HoleDetour.fillHoles (HoleDetour.fourNhbd (HoleDetour.step8Comp B (liftFrom d m u x₀)))) :=
      hHZ_eq.symm ▸ ha
    have hb' : b ∈ HoleDetour.outerBdry (HoleDetour.fillHoles (HoleDetour.fourNhbd (HoleDetour.step8Comp B (liftFrom d m u x₀)))) :=
      hHZ_eq.symm ▸ hb
    obtain ⟨w, hws, hwe⟩ := HoleDetour.outerBdry_filledComp_l1Walk hd B (liftFrom d m u x₀) ha' hb'
    refine ⟨w, HoleDetour.walkStaysIn_mono (fun z hz => ⟨hz.1, ?_⟩) hws, hwe⟩
    rcases hz.2 with ⟨q, hqB, hqz⟩
    have hqB' : q ∈ HoleDetour.outerBdry HZ := hHZ_eq ▸ hqB
    obtain ⟨_, p, hpH, s, hsp⟩ := (HoleDetour.mem_outerBdry_iff _ _).mp hqB'
    have hp_rad := hq_rad p hpH
    have hpq : TreeSparsity.linfDist p q ≤ 1 := by
      change HoleDetour.linfDist p q ≤ 1; rw [hsp]; exact HoleDetour.linfDist_add_stepDir p s
    have hqz' : TreeSparsity.linfDist q z ≤ 1 := hqz
    have ht1 := TreeSparsity.linfDist_triangle 0 p z
    have ht2 := TreeSparsity.linfDist_triangle p q z; omega

open Classical in
theorem exists_coarse_detour_path {d m : ℕ} [NeZero m] (hd : 2 ≤ d) (hm : 200 ≤ m)
    {D : Finset (TPt d m)} (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    (u : TPt d m) (j : Fin d) :
    let v := u + eVecT d m j
    let ψ := coarseReroute d m (by omega) D
    ∃ γ : List (TPt d m),
      γ.Nodup ∧ γ.head? = some (ψ u) ∧ γ.getLast? = some (ψ v) ∧
      (∀ w ∈ γ, w ∉ D) ∧
      (∀ w ∈ γ, torusDist d m u w ≤ coarseRadius d m D u) ∧
      (∀ (k : ℕ) (hk : k + 1 < γ.length), coarseAdj d m (γ[k]'(by omega)) (γ[k + 1]'hk)) := by
  dsimp only
  let v := u + eVecT d m j
  let ψ := coarseReroute d m (by omega) D
  have huv_dist : torusDist d m u v ≤ 1 := by
    unfold torusDist; rw [Finset.sup_le_iff]; intro i _
    by_cases hij : i = j
    · subst hij; simp only [v, Pi.add_apply, eVecT, ↓reduceIte, sub_add_cancel_left, zmodDist_neg]
      simpa using zmodDist_natCast_le m 1
    · simp [v, eVecT, hij, zmodDist_zero]
  let vZ : HoleDetour.ZPt d := HoleDetour.eVec j
  have hvZ_eq : liftFrom d m u v = vZ := by
    funext i; simp only [liftFrom, v, vZ, Pi.add_apply, eVecT, HoleDetour.eVec, add_sub_cancel_left]
    split_ifs
    · simpa using liftZMod_intCast_eq (m := m) (k := (1 : ℤ)) (by omega)
    · simp [liftZMod]
  have h0_vZ : HoleDetour.l1Adj (0 : HoleDetour.ZPt d) vZ := ⟨(j, true), by funext i; simp [vZ, HoleDetour.stepDir]⟩
  let B : Finset (HoleDetour.ZPt d) := (D.filter (fun w => torusDist d m u w ≤ m / 4)).image (liftFrom d m u)
  let SafeZ : HoleDetour.ZPt d → Prop := fun z =>
    z ∉ B ∧ TreeSparsity.linfDist 0 z ≤ coarseRadius d m D u
  have hrad_le : coarseRadius d m D u + 4 < m / 4 := (coarseRadius_lt_div_four hd hm hsmall u).2
  have hrad_ge10 : 10 ≤ coarseRadius d m D u := by unfold coarseRadius; dsimp only; omega
  have hlift_H := fun H hH y hyH huy => lift_filled_comp_spec hd hm hsmall u H hH y hyH huy
  have hwalk_to_path : ∀ w : List (Fin d × Bool),
      HoleDetour.walkStaysIn SafeZ (liftFrom d m u (ψ u)) w →
      HoleDetour.walkEnd (liftFrom d m u (ψ u)) w = liftFrom d m u (ψ v) →
      ∃ γ : List (TPt d m),
        γ.Nodup ∧ γ.head? = some (ψ u) ∧ γ.getLast? = some (ψ v) ∧
        (∀ z ∈ γ, z ∉ D) ∧ (∀ z ∈ γ, torusDist d m u z ≤ coarseRadius d m D u) ∧
        (∀ (k : ℕ) (hk : k + 1 < γ.length), coarseAdj d m (γ[k]'(by omega)) (γ[k + 1]'hk)) := by
    intro w hws hwe
    obtain ⟨γZ, hnodup, hh, hl, hsafe, hadj⟩ := HoleDetour.walk_loop_erase SafeZ _ _ w hws hwe
    let γ := γZ.map (projFrom d m u)
    refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun a ha b hb heq => ?_) hnodup
      have h1 := liftFrom_projFrom u a (by have := (hsafe a ha).2; omega)
      have h2 := liftFrom_projFrom u b (by have := (hsafe b hb).2; omega)
      rw [← h1, ← h2, heq]
    · simp only [γ, List.head?_map, hh, Option.map_some, projFrom_liftFrom]
    · simp only [γ, List.getLast?_map, hl, Option.map_some, projFrom_liftFrom]
    · intro z hz hzD; obtain ⟨zZ, hzZ, rfl⟩ := List.mem_map.mp hz
      have hrad := (hsafe zZ hzZ).2
      have hdu : torusDist d m u (projFrom d m u zZ) ≤ m / 4 := by
        rw [torusDist_projFrom_zero u zZ (by omega)]; omega
      have hmemB : zZ ∈ B := by
        rw [← liftFrom_projFrom u zZ (by omega)]
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hzD, hdu⟩)
      exact (hsafe zZ hzZ).1 hmemB
    · intro z hz; obtain ⟨zZ, hzZ, rfl⟩ := List.mem_map.mp hz
      have hrad := (hsafe zZ hzZ).2
      rw [torusDist_projFrom_zero u zZ (by omega)]; exact hrad
    · intro k hk; simp only [γ, List.length_map] at hk
      simp only [γ, List.getElem_map]
      rcases hadj k hk with ⟨⟨i, b⟩, hstep⟩
      refine ⟨i, ?_⟩
      cases b
      · right; funext r; simp only [projFrom, Pi.add_apply, eVecT, hstep, HoleDetour.stepDir, HoleDetour.eVec, Pi.neg_apply, Bool.false_eq_true, ↓reduceIte]
        by_cases hri : r = i <;> simp [hri]; ring
      · left; funext r; simp only [projFrom, Pi.add_apply, eVecT, hstep, HoleDetour.stepDir, HoleDetour.eVec, ↓reduceIte]
        by_cases hri : r = i <;> simp [hri]; ring
  by_cases hu : ∃ H ∈ coarseMaxFilled d m D, u ∈ H
  · rcases hu with ⟨Hu, hHu, huHu⟩
    have hψu : ψ u = coarseOuterRep d m (by omega) D Hu := coarseReroute_eq_of_mem hd hm hsmall hHu huHu
    obtain ⟨xu, hxuD, hHu_img, _, hru_bdry, _, hHu_iff, hHu_walk⟩ := hlift_H Hu hHu u huHu (by rw [torusDist_self]; omega)
    let Cu := torusStepComp d m 8 D xu
    let HuZ := HoleDetour.fillHoles (HoleDetour.fourNhbd (Cu.image (liftFrom d m u)))
    have h0_HuZ : (0 : HoleDetour.ZPt d) ∈ HuZ :=
      (hHu_iff 0).mpr ⟨by rw [projFrom_zero]; exact huHu, by simp [TreeSparsity.linfDist_self]⟩
    by_cases hv : ∃ H ∈ coarseMaxFilled d m D, v ∈ H
    · rcases hv with ⟨Hv, hHv, hvHv⟩
      have hψv : ψ v = coarseOuterRep d m (by omega) D Hv := coarseReroute_eq_of_mem hd hm hsmall hHv hvHv
      by_cases hsame : Hu = Hv
      · subst hsame
        have hψeq : ψ u = ψ v := by rw [hψu, hψv]
        obtain ⟨w, hws, hwe⟩ := hHu_walk _ hru_bdry _ hru_bdry
        exact hwalk_to_path w (by rwa [hψu]) (by rw [hψu, hψv, hwe])
      · have hdisj := coarseMaxFilled_pairwise_disjoint hd hm hsmall hHu hHv hsame
        obtain ⟨xv, hxvD, hHv_img, _, hrv_bdry, _, hHv_iff, hHv_walk⟩ := hlift_H Hv hHv v hvHv huv_dist
        let Cv := torusStepComp d m 8 D xv
        let HvZ := HoleDetour.fillHoles (HoleDetour.fourNhbd (Cv.image (liftFrom d m u)))
        have hvZ_HvZ : vZ ∈ HvZ :=
          (hHv_iff vZ).mpr ⟨by rw [← hvZ_eq, projFrom_liftFrom]; exact hvHv, by
            rw [← hvZ_eq, linfDist_zero_liftFrom]; omega⟩
        have hvZ_not_HuZ : vZ ∉ HuZ := fun h =>
          disjoint_right.mp hdisj hvHv (by have := ((hHu_iff vZ).mp h).1; rwa [← hvZ_eq, projFrom_liftFrom] at this)
        have h0_not_HvZ : (0 : HoleDetour.ZPt d) ∉ HvZ := fun h =>
          disjoint_left.mp hdisj huHu (by have := ((hHv_iff 0).mp h).1; rwa [projFrom_zero] at this)
        have hvZ_bdry : vZ ∈ HoleDetour.outerBdry HuZ := (HoleDetour.mem_outerBdry_iff _ _).mpr ⟨hvZ_not_HuZ, 0, h0_HuZ, h0_vZ⟩
        have h0_bdry : (0 : HoleDetour.ZPt d) ∈ HoleDetour.outerBdry HvZ :=
          (HoleDetour.mem_outerBdry_iff _ _).mpr ⟨h0_not_HvZ, vZ, hvZ_HvZ, HoleDetour.l1Adj_symm h0_vZ⟩
        obtain ⟨w₁, hw₁s, hw₁e⟩ := hHu_walk _ hru_bdry vZ hvZ_bdry
        obtain ⟨w₂, hw₂s, hw₂e⟩ := hHv_walk 0 h0_bdry _ hrv_bdry
        obtain ⟨s, hs⟩ := HoleDetour.l1Adj_symm h0_vZ
        have hw1_end_safe : SafeZ vZ := by
          have hend : ∀ (a : HoleDetour.ZPt d) (L : List (Fin d × Bool)), HoleDetour.walkStaysIn SafeZ a L → SafeZ (HoleDetour.walkEnd a L) := by
            intro a L hL; induction L generalizing a with | nil => exact hL | cons _ _ ih => exact ih _ hL.2
          rw [← hw₁e]; exact hend _ w₁ hw₁s
        have hstep_safe : HoleDetour.walkStaysIn SafeZ vZ [s] :=
          ⟨hw1_end_safe, by rw [← hs]; cases w₂ with | nil => exact hw₂s | cons _ _ => exact hw₂s.1⟩
        have hws_all : HoleDetour.walkStaysIn SafeZ (liftFrom d m u (ψ u)) (w₁ ++ [s] ++ w₂) := by
          rw [hψu]
          have h12 : HoleDetour.walkStaysIn SafeZ (liftFrom d m u (coarseOuterRep d m (by omega) D Hu)) (w₁ ++ [s]) :=
            HoleDetour.walkStaysIn_append hw₁s (by rwa [hw₁e])
          have h12e : HoleDetour.walkEnd (liftFrom d m u (coarseOuterRep d m (by omega) D Hu)) (w₁ ++ [s]) = 0 := by
            rw [HoleDetour.walkEnd_append, hw₁e, HoleDetour.walkEnd, HoleDetour.walkEnd, ← hs]
          exact HoleDetour.walkStaysIn_append h12 (by rw [h12e]; exact hw₂s)
        have hwe_all : HoleDetour.walkEnd (liftFrom d m u (ψ u)) (w₁ ++ [s] ++ w₂) = liftFrom d m u (ψ v) := by
          rw [hψu, hψv, HoleDetour.walkEnd_append, HoleDetour.walkEnd_append, hw₁e, HoleDetour.walkEnd, HoleDetour.walkEnd, ← hs, hw₂e]
        exact hwalk_to_path (w₁ ++ [s] ++ w₂) hws_all hwe_all
    · have hv_all : ∀ H ∈ coarseMaxFilled d m D, v ∉ H := fun H hH hvH => hv ⟨H, hH, hvH⟩
      have hψv : ψ v = v := coarseReroute_eq_self (by omega) D hv_all
      have hvZ_not_HuZ : vZ ∉ HuZ := fun h =>
        hv_all Hu hHu (by have := ((hHu_iff vZ).mp h).1; rwa [← hvZ_eq, projFrom_liftFrom] at this)
      have hvZ_bdry : vZ ∈ HoleDetour.outerBdry HuZ := (HoleDetour.mem_outerBdry_iff _ _).mpr ⟨hvZ_not_HuZ, 0, h0_HuZ, h0_vZ⟩
      obtain ⟨w₁, hw₁s, hw₁e⟩ := hHu_walk _ hru_bdry vZ hvZ_bdry
      exact hwalk_to_path w₁ (by rwa [hψu]) (by rw [hψu, hψv, hvZ_eq, hw₁e])
  · have hu_all : ∀ H ∈ coarseMaxFilled d m D, u ∉ H := fun H hH huH => hu ⟨H, hH, huH⟩
    have hψu : ψ u = u := coarseReroute_eq_self (by omega) D hu_all
    by_cases hv : ∃ H ∈ coarseMaxFilled d m D, v ∈ H
    · rcases hv with ⟨Hv, hHv, hvHv⟩
      have hψv : ψ v = coarseOuterRep d m (by omega) D Hv := coarseReroute_eq_of_mem hd hm hsmall hHv hvHv
      obtain ⟨xv, hxvD, _, _, hrv_bdry, _, hHv_iff, hHv_walk⟩ := hlift_H Hv hHv v hvHv huv_dist
      let Cv := torusStepComp d m 8 D xv
      let HvZ := HoleDetour.fillHoles (HoleDetour.fourNhbd (Cv.image (liftFrom d m u)))
      have hvZ_HvZ : vZ ∈ HvZ :=
        (hHv_iff vZ).mpr ⟨by rw [← hvZ_eq, projFrom_liftFrom]; exact hvHv, by
          rw [← hvZ_eq, linfDist_zero_liftFrom]; omega⟩
      have h0_not_HvZ : (0 : HoleDetour.ZPt d) ∉ HvZ := fun h =>
        hu_all Hv hHv (by have := ((hHv_iff 0).mp h).1; rwa [projFrom_zero] at this)
      have h0_bdry : (0 : HoleDetour.ZPt d) ∈ HoleDetour.outerBdry HvZ :=
        (HoleDetour.mem_outerBdry_iff _ _).mpr ⟨h0_not_HvZ, vZ, hvZ_HvZ, HoleDetour.l1Adj_symm h0_vZ⟩
      obtain ⟨w₂, hw₂s, hw₂e⟩ := hHv_walk 0 h0_bdry _ hrv_bdry
      exact hwalk_to_path w₂ (by rwa [hψu, liftFrom_self]) (by rw [hψu, hψv, liftFrom_self, hw₂e])
    · have hv_all : ∀ H ∈ coarseMaxFilled d m D, v ∉ H := fun H hH hvH => hv ⟨H, hH, hvH⟩
      have hψv : ψ v = v := coarseReroute_eq_self (by omega) D hv_all
      have h0_notB : (0 : HoleDetour.ZPt d) ∉ B := fun h0B => by
        obtain ⟨x, hxF, hx0⟩ := mem_image.mp h0B
        have hxu : x = u := by have := congrArg (projFrom d m u) hx0; rw [projFrom_liftFrom, projFrom_zero] at this; exact this
        subst hxu; obtain ⟨H, hH, huH⟩ := mem_coarseMaxFilled_of_mem_D hm (mem_filter.mp hxF).1
        exact hu_all H hH huH
      have hvZ_notB : vZ ∉ B := fun hvB => by
        obtain ⟨x, hxF, hxv⟩ := mem_image.mp hvB
        have hxv' : x = v := by have := congrArg (projFrom d m u) hxv; rw [projFrom_liftFrom, ← hvZ_eq, projFrom_liftFrom] at this; exact this
        subst hxv'; obtain ⟨H, hH, hvH⟩ := mem_coarseMaxFilled_of_mem_D hm (mem_filter.mp hxF).1
        exact hv_all H hH hvH
      obtain ⟨s, hs⟩ := h0_vZ
      have hstay : HoleDetour.walkStaysIn SafeZ 0 [s] :=
        ⟨⟨h0_notB, by simp [TreeSparsity.linfDist_self]⟩, by
          rw [← hs]; exact ⟨hvZ_notB, by rw [← hvZ_eq, linfDist_zero_liftFrom]; omega⟩⟩
      exact hwalk_to_path [s] (by rwa [hψu, liftFrom_self])
        (by rw [hψu, hψv, liftFrom_self, hvZ_eq, HoleDetour.walkEnd, HoleDetour.walkEnd, ← hs])

/-! ## Section 2: List Loop-Erasure, Clean-Block Fine-Hole Connectivity, and `same_block_hole_diff_le` -/

private lemma getElem_idx_eq {α : Type*} {L : List α} {i j : ℕ} (h : i = j)
    (hi : i < L.length) (hj : j < L.length) : L[i]'hi = L[j]'hj := by subst h; rfl

private lemma list_loop_erase {α : Type*} [DecidableEq α] (P : α → Prop) (Adj : α → α → Prop)
    {a b : α} (L : List α) (hh : L.head? = some a) (hl : L.getLast? = some b)
    (hP : ∀ x ∈ L, P x) (hAdj : ∀ (k : ℕ) (hk : k + 1 < L.length), Adj (L[k]'(by omega)) (L[k + 1]'hk)) :
    ∃ γ : List α, γ.Nodup ∧ γ.length ≤ L.length ∧ γ.head? = some a ∧ γ.getLast? = some b ∧
      (∀ x ∈ γ, P x) ∧ (∀ (k : ℕ) (hk : k + 1 < γ.length), Adj (γ[k]'(by omega)) (γ[k + 1]'hk)) := by
  classical
  suffices hstrong : ∀ n : ℕ, ∀ M : List α, M.length ≤ n → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, P x) → (∀ (k : ℕ) (hk : k + 1 < M.length), Adj (M[k]'(by omega)) (M[k + 1]'hk)) →
      ∃ γ : List α, γ.Nodup ∧ γ.length ≤ M.length ∧ γ.head? = some a ∧ γ.getLast? = some b ∧
        (∀ x ∈ γ, P x) ∧ (∀ (k : ℕ) (hk : k + 1 < γ.length), Adj (γ[k]'(by omega)) (γ[k + 1]'hk)) by
    exact hstrong L.length L le_rfl hh hl hP hAdj
  intro n; induction n with
  | zero => intro M hlen hhd; cases M with | nil => simp at hhd | cons _ _ => simp at hlen
  | succ n ih =>
    intro M hlen hhd hlt hPM hAdjM
    by_cases hnd : M.Nodup
    · exact ⟨M, hnd, le_rfl, hhd, hlt, hPM, hAdjM⟩
    · have hdup : ∃ i j : ℕ, ∃ (hi : i < M.length) (hj : j < M.length), i < j ∧ M[i]'hi = M[j]'hj := by
        rw [List.nodup_iff_injective_getElem] at hnd
        unfold Function.Injective at hnd; push Not at hnd
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
        have hij : i ≠ j := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hij with hlt' | hgt'
        · exact ⟨i, j, hi, hj, hlt', heq⟩
        · exact ⟨j, i, hj, hi, hgt', heq.symm⟩
      obtain ⟨i, j, hi, hj, hij, hMij⟩ := hdup
      let M' := M.take i ++ M.drop j
      have hM'len : M'.length = i + (M.length - j) := by
        simp [M', Nat.min_eq_left (le_of_lt hi)]
      have hM'lt : M'.length < M.length := by omega
      have hM'get : ∀ (k : ℕ) (hk : k < M'.length),
          M'[k]'hk = if hk' : k < i then M[k]'(by omega) else M[j + (k - i)]'(by omega) := fun k hk => by
        dsimp only [M']; split_ifs with hki
        · rw [List.getElem_append_left (by simp [Nat.min_eq_left (le_of_lt hi)]; exact hki), List.getElem_take]
        · rw [List.getElem_append_right (by simp [Nat.min_eq_left (le_of_lt hi)]; omega)]
          simp only [List.length_take, Nat.min_eq_left (le_of_lt hi), List.getElem_drop]
      have hM'hd : M'.head? = some a := by
        have hpos : 0 < M'.length := by omega
        have h0 : M'.head? = some (M'[0]'hpos) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
        rw [h0, hM'get 0 hpos]
        split_ifs with hi0
        · cases M with | nil => simp at hi | cons _ _ => simpa using hhd
        · have hi0' : i = 0 := by omega
          have hMj0 : M[j + (0 - i)]'(by omega) = M[0]'(by omega) :=
            (getElem_idx_eq (by omega : j + (0 - i) = j) _ _).trans (hMij.symm.trans (getElem_idx_eq hi0' _ _))
          rw [hMj0]; cases M with | nil => simp at hi | cons _ _ => simpa using hhd
      have hM'last : M'.getLast? = some b := by
        have hgl : M'.getLast? = M'[M'.length - 1]? := List.getLast?_eq_getElem?
        rw [hgl, List.getElem?_eq_getElem (by omega), hM'get (M'.length - 1) (by omega)]
        have hnot : ¬ (M'.length - 1 < i) := by omega
        simp only [hnot, ↓reduceDIte]
        have hglM : M.getLast? = M[M.length - 1]? := List.getLast?_eq_getElem?
        rw [hlt, List.getElem?_eq_getElem (by omega)] at hglM
        have heq_idx : j + (M'.length - 1 - i) = M.length - 1 := by omega
        simp only [heq_idx, ← Option.some.inj hglM]
      have hPM' : ∀ x ∈ M', P x := fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        rw [hM'get k hk]; split_ifs <;> exact hPM _ (List.getElem_mem _)
      have hAdjM' : ∀ (k : ℕ) (hk : k + 1 < M'.length), Adj (M'[k]'(by omega)) (M'[k + 1]'hk) := by
        intro k hk; rw [hM'get k (by omega), hM'get (k + 1) hk]
        by_cases hk1 : k + 1 < i
        · simp only [show k < i by omega, hk1, ↓reduceDIte]; exact hAdjM k (by omega)
        · by_cases hki : k < i
          · simp only [hki, hk1, ↓reduceDIte]
            have h1 : M[j + (k + 1 - i)]'(by omega) = M[k + 1]'(by omega) :=
              (getElem_idx_eq (by omega : j + (k + 1 - i) = j) _ _).trans
                (hMij.symm.trans (getElem_idx_eq (by omega : i = k + 1) _ _))
            rw [h1]; exact hAdjM k (by omega)
          · simp only [hki, hk1, ↓reduceDIte]
            have heq : j + (k + 1 - i) = (j + (k - i)) + 1 := by omega
            convert hAdjM (j + (k - i)) (by omega) using 2
      obtain ⟨γ, hndγ, hlenγ, hhdγ, hltγ, hPγ, hAdjγ⟩ := ih M' (by omega) hM'hd hM'last hPM' hAdjM'
      exact ⟨γ, hndγ, le_trans hlenγ (le_of_lt hM'lt), hhdγ, hltγ, hPγ, hAdjγ⟩

private lemma list_concat_adj {α : Type*} (P : α → Prop) (Adj : α → α → Prop) {a b c : α}
    {L₁ L₂ : List α} (h1h : L₁.head? = some a) (h1l : L₁.getLast? = some b)
    (h1P : ∀ x ∈ L₁, P x) (h1A : ∀ (k : ℕ) (hk : k + 1 < L₁.length), Adj (L₁[k]'(by omega)) (L₁[k + 1]'hk))
    (h2h : L₂.head? = some b) (h2l : L₂.getLast? = some c)
    (h2P : ∀ x ∈ L₂, P x) (h2A : ∀ (k : ℕ) (hk : k + 1 < L₂.length), Adj (L₂[k]'(by omega)) (L₂[k + 1]'hk)) :
    let L := L₁ ++ L₂.tail
    L.length = L₁.length + L₂.length - 1 ∧ L.head? = some a ∧ L.getLast? = some c ∧
      (∀ x ∈ L, P x) ∧ (∀ (k : ℕ) (hk : k + 1 < L.length), Adj (L[k]'(by omega)) (L[k + 1]'hk)) := by
  dsimp only
  have h1ne : L₁ ≠ [] := fun h => by simp [h] at h1h
  have h2ne : L₂ ≠ [] := fun h => by simp [h] at h2h
  have h1pos : 0 < L₁.length := List.length_pos_of_ne_nil h1ne
  have h2pos : 0 < L₂.length := List.length_pos_of_ne_nil h2ne
  have hlen : (L₁ ++ L₂.tail).length = L₁.length + L₂.length - 1 := by
    simp only [List.length_append, List.length_tail]; omega
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · cases L₁ with | nil => exact absurd rfl h1ne | cons _ _ => simpa using h1h
  · cases h2t : L₂.tail with
    | nil =>
      rw [List.append_nil]
      cases L₂ with
      | nil => exact absurd rfl h2ne
      | cons x xs =>
        simp only [List.tail_cons] at h2t; subst h2t
        simp only [List.head?_cons, Option.some.injEq] at h2h
        simp only [List.getLast?_singleton, Option.some.injEq] at h2l
        rw [h1l, ← h2h, h2l]
    | cons y ys =>
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys), ← h2t]
      cases L₂ with
      | nil => exact absurd rfl h2ne
      | cons x xs =>
        simp only [List.tail_cons] at h2t ⊢
        rwa [List.getLast?_cons_of_ne_nil (by rw [h2t]; exact List.cons_ne_nil y ys)] at h2l
  · intro x hx; rcases List.mem_append.mp hx with h | h
    · exact h1P x h
    · exact h2P x (List.mem_of_mem_tail h)
  · intro k hk
    by_cases hk1 : k + 1 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]; exact h1A k hk1
    · by_cases hk2 : k < L₁.length
      · have hkeq : k = L₁.length - 1 := by omega
        rw [List.getElem_append_left hk2, List.getElem_append_right (by omega)]
        have hgl1 : L₁.getLast? = L₁[L₁.length - 1]? := List.getLast?_eq_getElem?
        rw [h1l, List.getElem?_eq_getElem (by omega)] at hgl1
        have hL1k : L₁[k]'hk2 = b := by convert (Option.some.inj hgl1).symm using 2
        have hL20 : L₂[0]'h2pos = b := by cases L₂ with | nil => exact absurd rfl h2ne | cons _ _ => simpa using h2h
        have htail0 : L₂.tail[k + 1 - L₁.length]'(by simp [List.length_tail]; omega) = L₂[1]'(by simp [List.length_tail] at hk; omega) := by
          rw [List.getElem_tail]; congr 1; omega
        rw [hL1k, ← hL20, htail0]; exact h2A 0 (by simp [List.length_tail] at hk; omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have heq : k + 1 - L₁.length + 1 = (k - L₁.length + 1) + 1 := by omega
        convert h2A (k - L₁.length + 1) (by omega) using 2

def fineHoleDirichlet (d l : ℕ) (B_u : Finset (X d l)) (w_u : X d l → ℝ) : ℝ :=
  ∑ x : X d l, ∑ j : Fin d,
    if x ∉ B_u ∧ x + eVecT d (l + 3) j ∉ B_u then (w_u x - w_u (x + eVecT d (l + 3) j)) ^ 2 else 0

open Classical in
noncomputable def fineHoleDirichletLocal (d l b : ℕ) (z : TPt d ((l + 3) / b))
    (B_u : Finset (X d l)) (w_u : X d l → ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x : X d l => ∃ p ∈ fineBlock d l b z, torusDist d (l + 3) p x ≤ LatticeNash.M_star d + 2),
    ∑ j : Fin d, if x ∉ B_u ∧ x + eVecT d (l + 3) j ∉ B_u then (w_u x - w_u (x + eVecT d (l + 3) j)) ^ 2 else 0

lemma fineHoleDirichlet_nonneg (d l : ℕ) (B_u : Finset (X d l)) (w_u : X d l → ℝ) :
    0 ≤ fineHoleDirichlet d l B_u w_u :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))

open Classical in
lemma fineHoleDirichletLocal_le (d l b : ℕ) (z : TPt d ((l + 3) / b))
    (B_u : Finset (X d l)) (w_u : X d l → ℝ) :
    fineHoleDirichletLocal d l b z B_u w_u ≤ fineHoleDirichlet d l B_u w_u :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))

private lemma two_mul_lt_three_pow {d : ℕ} (hd : 1 ≤ d) : 2 * d < 3 ^ d := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have := ih (by omega); rw [pow_succ]; omega

lemma exists_clean_block_hole {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)}
    (hclean : ¬ isDirtyType1 d l b B_u z) :
    ∃ h ∈ fineBlock d l b z, h ∉ B_u := by
  let m := (l + 3) / b
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hb3 : 3 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hLb : b ≤ l + 3 := by omega
  have hm_pos : 1 ≤ m := Nat.div_pos hLb hb1
  have : NeZero m := ⟨by omega⟩
  have hmb : m * b ≤ l + 3 := Nat.div_mul_le_self (l + 3) b
  let c : X d l := fun i => (((z i).val * b + 1 : ℕ) : ZMod (l + 3))
  have hmem_k : ∀ (k : Fin d → Fin 3),
      (fun i => (((z i).val * b + (k i).val : ℕ) : ZMod (l + 3))) ∈ fineBlock d l b z := by
    intro k; simp only [fineBlock, mem_filter, mem_univ, true_and]; funext i
    have hzi_lt : (z i).val < m := ZMod.val_lt (z i)
    have hv_lt : (z i).val * b + (k i).val < l + 3 := by
      have hk := (k i).isLt; have : ((z i).val + 1) * b ≤ m * b := Nat.mul_le_mul_right b (by omega); nlinarith
    apply ZMod.val_injective; dsimp only [blockOf]; rw [coarseCoord_val hb1 hLb, ZMod.val_natCast_of_lt hv_lt]
    unfold coarseCoordNat
    have hdiv : ((z i).val * b + (k i).val) / b = (z i).val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by have := (k i).isLt; omega), zero_add]
    rw [hdiv, min_eq_left (by omega)]
  have hc_mem : c ∈ fineBlock d l b z := hmem_k (fun _ => ⟨1, by omega⟩)
  let F : Finset (X d l) := univ.image (fun k : Fin d → Fin 3 => (fun i => (((z i).val * b + (k i).val : ℕ) : ZMod (l + 3))))
  have hinj : Function.Injective (fun k : Fin d → Fin 3 => (fun i => (((z i).val * b + (k i).val : ℕ) : ZMod (l + 3)))) := by
    intro k₁ k₂ heq; funext i; apply Fin.ext
    have hi := congrArg ZMod.val (congrFun heq i)
    have h1 : (z i).val * b + (k₁ i).val < l + 3 := by
      have := ZMod.val_lt (z i); have := (k₁ i).isLt; have : ((z i).val + 1) * b ≤ m * b := Nat.mul_le_mul_right b (by omega); nlinarith
    have h2 : (z i).val * b + (k₂ i).val < l + 3 := by
      have := ZMod.val_lt (z i); have := (k₂ i).isLt; have : ((z i).val + 1) * b ≤ m * b := Nat.mul_le_mul_right b (by omega); nlinarith
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hi; omega
  have hF_card : F.card = 3 ^ d := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hF_close : ∀ x ∈ F, torusDist d (l + 3) c x ≤ LatticeNash.M_star d := by
    intro x hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    have hle1 : torusDist d (l + 3) c (fun i => (((z i).val * b + (k i).val : ℕ) : ZMod (l + 3))) ≤ 1 := by
      unfold torusDist; rw [Finset.sup_le_iff]; intro i _
      have hk3 : (k i).val < 3 := (k i).isLt
      let diff : ℤ := (1 : ℤ) - ((k i).val : ℤ)
      have hdiff : c i - (((z i).val * b + (k i).val : ℕ) : ZMod (l + 3)) = (diff : ZMod (l + 3)) := by
        dsimp only [c, diff]; push_cast; ring
      have hd1 : diff.natAbs ≤ 1 := by dsimp only [diff]; omega
      rw [hdiff, zmodDist_intCast_eq (by omega)]; exact hd1
    unfold LatticeNash.M_star; omega
  have hB_lt : (univ.filter (fun v : X d l => torusDist d (l + 3) c v ≤ LatticeNash.M_star d ∧ v ∈ B_u)).card < 2 * d := by
    by_contra hge; exact hclean ⟨c, ⟨c, hc_mem, by rw [torusDist_self]; omega⟩, by omega⟩
  by_contra hall; push Not at hall
  have hsub : F ⊆ univ.filter (fun v : X d l => torusDist d (l + 3) c v ≤ LatticeNash.M_star d ∧ v ∈ B_u) := fun x hx => by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, hF_close _ hx, hall _ (hmem_k k)⟩
  have := (card_le_card hsub).trans_lt hB_lt
  rw [hF_card] at this; have := two_mul_lt_three_pow (show 1 ≤ d by omega); omega

open Classical in
noncomputable def cleanBlockRep (d l b : ℕ) (B_u : Finset (X d l)) (z : TPt d ((l + 3) / b)) : X d l :=
  if h : ∃ h ∈ fineBlock d l b z, h ∉ B_u then h.choose else 0

open Classical in
lemma cleanBlockRep_spec {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)}
    (hclean : ¬ isDirtyType1 d l b B_u z) :
    cleanBlockRep d l b B_u z ∈ fineBlock d l b z ∧ cleanBlockRep d l b B_u z ∉ B_u := by
  have hex := exists_clean_block_hole hd hbM hL hclean
  simp only [cleanBlockRep, hex, ↓reduceDIte]; exact hex.choose_spec

private lemma exists_fine_hole_near {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)}
    (hclean : ¬ isDirtyType1 d l b B_u z) {y : X d l} (hy : y ∈ fineBlock d l b z) :
    ∃ h : X d l, torusDist d (l + 3) y h ≤ 1 ∧ h ∉ B_u := by
  have hb4 : 4 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hB_lt : (univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d ∧ v ∈ B_u)).card < 2 * d := by
    by_contra hge; exact hclean ⟨y, ⟨y, hy, by rw [torusDist_self]; omega⟩, by omega⟩
  let B1 := (HoleDetour.boxZ d 0 1).image (projFrom d (l + 3) y)
  have hinj : Set.InjOn (projFrom d (l + 3) y) (HoleDetour.boxZ d 0 1 : Set (HoleDetour.ZPt d)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hd1 : TreeSparsity.linfDist 0 q₁ ≤ 1 := (HoleDetour.mem_boxZ_iff 0 q₁ 1).mp hq₁
    have hd2 : TreeSparsity.linfDist 0 q₂ ≤ 1 := (HoleDetour.mem_boxZ_iff 0 q₂ 1).mp hq₂
    have h1 := liftFrom_projFrom y q₁ (by omega)
    have h2 := liftFrom_projFrom y q₂ (by omega)
    rw [← h1, ← h2, heq]
  have hcard : B1.card = 3 ^ d := by
    rw [card_image_of_injOn hinj]
    have hbox : (HoleDetour.boxZ d 0 1).card = 3 ^ d := by
      unfold HoleDetour.boxZ; rw [Fintype.card_piFinset]; simp
    exact hbox
  by_contra hall; push Not at hall
  have hsub : B1 ⊆ univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d ∧ v ∈ B_u) := fun v hv => by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    have hq1 : TreeSparsity.linfDist 0 q ≤ 1 := (HoleDetour.mem_boxZ_iff 0 q 1).mp hq
    have hdist : torusDist d (l + 3) y (projFrom d (l + 3) y q) ≤ 1 := by
      rw [torusDist_projFrom_zero y q (by omega)]; exact hq1
    exact mem_filter.mpr ⟨mem_univ _, le_trans hdist (by unfold LatticeNash.M_star; omega), hall _ hdist⟩
  have := (card_le_card hsub).trans_lt hB_lt
  rw [hcard] at this; have := two_mul_lt_three_pow (show 1 ≤ d by omega); omega

private lemma local_fine_hole_connect {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)}
    (hclean : ¬ isDirtyType1 d l b B_u z) {y u₁ u₂ : X d l}
    (hy : y ∈ fineBlock d l b z) (hu₁ : u₁ ∉ B_u) (hu₂ : u₂ ∉ B_u)
    (h1 : torusDist d (l + 3) y u₁ ≤ 3) (h2 : torusDist d (l + 3) y u₂ ≤ 3) :
    ∃ γ : List (X d l), γ.head? = some u₁ ∧ γ.getLast? = some u₂ ∧
      γ.length ≤ LatticeNash.L_star d ∧ (∀ x ∈ γ, x ∉ B_u) ∧
      (∀ x ∈ γ, torusDist d (l + 3) u₁ x ≤ LatticeNash.M_star d) ∧
      (∀ (k : ℕ) (hk : k + 1 < γ.length), coarseAdj d (l + 3) (γ[k]'(by omega)) (γ[k + 1]'hk)) := by
  have hb4 : 4 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hM_lt : 2 * LatticeNash.M_star d < (l + 3) / 4 := by omega
  have hB_lt : (univ.filter (fun v : X d l => torusDist d (l + 3) u₁ v ≤ LatticeNash.M_star d ∧ v ∈ B_u)).card < 2 * d := by
    by_contra hge; exact hclean ⟨u₁, ⟨y, hy, by unfold LatticeNash.M_star; omega⟩, by omega⟩
  let S : Finset (LatticeNash.ZPt d) :=
    (univ.filter (fun v : X d l => torusDist d (l + 3) u₁ v ≤ LatticeNash.M_star d ∧ v ∈ B_u)).image (liftFrom d (l + 3) u₁)
  have hS_lt : S.card < 2 * d := lt_of_le_of_lt card_image_le hB_lt
  have h0S : (0 : LatticeNash.ZPt d) ∉ S := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := mem_image.mp h0
    have hvu : v = u₁ := by
      have := congrArg (projFrom d (l + 3) u₁) hv0
      rwa [projFrom_liftFrom, projFrom_zero] at this
    exact hu₁ (hvu ▸ (mem_filter.mp hv).2.2)
  let vZ := liftFrom d (l + 3) u₁ u₂
  have hvZ_S : vZ ∉ S := fun hv => by
    obtain ⟨v, hvF, hveq⟩ := mem_image.mp hv
    have hvu : v = u₂ := by
      have := congrArg (projFrom d (l + 3) u₁) hveq
      rwa [projFrom_liftFrom, projFrom_liftFrom] at this
    exact hu₂ (hvu ▸ (mem_filter.mp hvF).2.2)
  have h0v : LatticeNash.linfDist (0 : LatticeNash.ZPt d) vZ ≤ 20 * d + 20 := by
    change TreeSparsity.linfDist 0 (liftFrom d (l + 3) u₁ u₂) ≤ 20 * d + 20
    rw [linfDist_zero_liftFrom]
    have ht := torusDist_triangle d (l + 3) u₁ y u₂; rw [torusDist_comm d (l + 3) u₁ y] at ht; omega
  obtain ⟨γZ, hpath, hnotS, hrad, hlen⟩ := LatticeNash.local_connectivity hd S hS_lt 0 vZ h0S hvZ_S h0v
  let γ := γZ.map (projFrom d (l + 3) u₁)
  refine ⟨γ, ?_, ?_, by simpa [γ] using hlen, ?_, ?_, ?_⟩
  · simp only [γ, List.head?_map, hpath.1, Option.map_some, projFrom_zero]
  · simp only [γ, List.getLast?_map, hpath.2.1, Option.map_some, vZ, projFrom_liftFrom]
  · intro x hx hxB; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hqr : TreeSparsity.linfDist 0 q ≤ LatticeNash.M_star d := hrad q hq
    have hdu : torusDist d (l + 3) u₁ (projFrom d (l + 3) u₁ q) ≤ LatticeNash.M_star d := by
      rw [torusDist_projFrom_zero u₁ q (by omega)]; exact hqr
    have hmemS : q ∈ S := by
      rw [← liftFrom_projFrom u₁ q (by omega)]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hdu, hxB⟩)
    exact hnotS q hq hmemS
  · intro x hx; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hqr : TreeSparsity.linfDist 0 q ≤ LatticeNash.M_star d := hrad q hq
    rw [torusDist_projFrom_zero u₁ q (by omega)]; exact hqr
  · intro k hk; simp only [γ, List.length_map] at hk; simp only [γ, List.getElem_map]
    rcases LatticeNash.l1Adj_iff_exists_eVec.mp (hpath.2.2 k hk) with ⟨i, hi | hi⟩
    · refine ⟨i, Or.inl ?_⟩; funext r; simp only [projFrom, Pi.add_apply, eVecT, hi, LatticeNash.eVec]
      by_cases hri : r = i <;> simp [hri]; ring
    · refine ⟨i, Or.inr ?_⟩; funext r; simp only [projFrom, Pi.add_apply, eVecT, hi, LatticeNash.eVec]
      by_cases hri : r = i <;> simp [hri]; ring

lemma exists_same_block_holePath {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)}
    (hclean : ¬ isDirtyType1 d l b B_u z) {p₁ p₂ u₁ u₂ : X d l}
    (hp₁ : p₁ ∈ fineBlock d l b z) (hp₂ : p₂ ∈ fineBlock d l b z)
    (hu₁ : u₁ ∉ B_u) (hu₂ : u₂ ∉ B_u)
    (h1 : torusDist d (l + 3) p₁ u₁ ≤ 2) (h2 : torusDist d (l + 3) p₂ u₂ ≤ 2) :
    ∃ γ : List (X d l), γ.Nodup ∧ γ.head? = some u₁ ∧ γ.getLast? = some u₂ ∧
      γ.length ≤ (2 * d * b + 1) * LatticeNash.L_star d + 1 ∧
      (∀ x ∈ γ, x ∉ B_u) ∧
      (∀ x ∈ γ, ∃ p ∈ fineBlock d l b z, torusDist d (l + 3) p x ≤ LatticeNash.M_star d + 2) ∧
      (∀ (k : ℕ) (hk : k + 1 < γ.length), coarseAdj d (l + 3) (γ[k]'(by omega)) (γ[k + 1]'hk)) := by
  classical
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hLb : b ≤ l + 3 := by omega
  have : NeZero ((l + 3) / b) := ⟨by have := Nat.div_pos hLb hb1; omega⟩
  have hblk_walk : ∃ Q : List (X d l), Q.head? = some p₁ ∧ Q.getLast? = some p₂ ∧
      Q.length ≤ 2 * d * b + 1 ∧ (∀ q ∈ Q, q ∈ fineBlock d l b z) ∧
      (∀ (k : ℕ) (hk : k + 1 < Q.length), torusDist d (l + 3) (Q[k]'(by omega)) (Q[k + 1]'hk) ≤ 1) := by
    have hcoord_seg : ∀ (x : X d l) (j : Fin d) (target : ZMod (l + 3)),
        x ∈ fineBlock d l b z → coarseCoord (l + 3) b target = z j →
        ∃ S : List (X d l), S.head? = some x ∧ S.getLast? = some (Function.update x j target) ∧
          S.length ≤ 2 * b + 1 ∧ (∀ q ∈ S, q ∈ fineBlock d l b z) ∧
          (∀ (k : ℕ) (hk : k + 1 < S.length), torusDist d (l + 3) (S[k]'(by omega)) (S[k + 1]'hk) ≤ 1) := by
      intro x j target hx ht
      let x0 : ℕ := (x j).val; let t0 : ℕ := target.val
      have hxb := coarseCoordNat_bounds hb1 hLb (ZMod.val_lt (x j))
      have htb := coarseCoordNat_bounds hb1 hLb (ZMod.val_lt target)
      have hx_eq : coarseCoordNat (l + 3) b x0 = (z j).val := by
        rw [← coarseCoord_val hb1 hLb]; exact congrArg ZMod.val (congrFun (mem_filter.mp hx).2 j)
      have ht_eq : coarseCoordNat (l + 3) b t0 = (z j).val := by
        rw [← coarseCoord_val hb1 hLb, ht]
      rw [hx_eq] at hxb; rw [ht_eq] at htb
      have hdiff_le : (t0 : ℤ) - (x0 : ℤ) ≤ 2 * (b : ℤ) ∧ (x0 : ℤ) - (t0 : ℤ) ≤ 2 * (b : ℤ) := by
        have h1' : ((z j).val : ℤ) * (b : ℤ) ≤ (x0 : ℤ) := by exact_mod_cast hxb.1
        have h2' : (x0 : ℤ) < (((z j).val : ℤ) + 2) * (b : ℤ) := by exact_mod_cast hxb.2.2
        have h3' : ((z j).val : ℤ) * (b : ℤ) ≤ (t0 : ℤ) := by exact_mod_cast htb.1
        have h4' : (t0 : ℤ) < (((z j).val : ℤ) + 2) * (b : ℤ) := by exact_mod_cast htb.2.2
        constructor <;> nlinarith
      let n : ℕ := ((t0 : ℤ) - (x0 : ℤ)).natAbs
      let dir : ℤ := if x0 ≤ t0 then 1 else -1
      let stepNat : ℕ → ℕ := fun k => ((x0 : ℤ) + dir * (k : ℤ)).toNat
      let S : List (X d l) := (List.range (n + 1)).map (fun k => Function.update x j ((stepNat k : ℕ) : ZMod (l + 3)))
      have hstep_val : ∀ k ≤ n, ((stepNat k : ℕ) : ℤ) = (x0 : ℤ) + dir * (k : ℤ) ∧
          min x0 t0 ≤ stepNat k ∧ stepNat k ≤ max x0 t0 ∧ stepNat k < l + 3 := fun k hk => by
        have hlt1 := ZMod.val_lt (x j); have hlt2 := ZMod.val_lt target
        dsimp only [stepNat, dir, n] at hk ⊢; split_ifs with hle <;> omega
      refine ⟨S, ?_, ?_, by simp only [S, List.length_map, List.length_range]; dsimp only [n]; omega, ?_, ?_⟩
      · simp only [S, List.head?_map, List.head?_range, Nat.succ_ne_zero, ↓reduceIte, Option.map_some, Option.some.injEq]
        funext i; by_cases hi : i = j
        · subst hi
          have h0 : stepNat 0 = x0 := by dsimp only [stepNat]; simp
          simp only [Function.update_self, h0, x0, ZMod.natCast_zmod_val]
        · simp [hi]
      · simp only [S, List.getLast?_map, show (List.range (n + 1)).getLast? = some n by rw [List.getLast?_eq_getElem?]; simp,
          Option.map_some, Option.some.injEq]
        funext i; by_cases hi : i = j
        · subst hi; simp only [Function.update_self]
          have hv : stepNat n = t0 := by
            have h1 := (hstep_val n le_rfl).1
            have hn_eq : (n : ℤ) = if x0 ≤ t0 then (t0 : ℤ) - (x0 : ℤ) else (x0 : ℤ) - (t0 : ℤ) := by
              dsimp only [n]; split_ifs <;> omega
            dsimp only [dir] at h1; rw [hn_eq] at h1; split_ifs at h1 <;> omega
          rw [hv]; exact ZMod.natCast_zmod_val target
        · simp [hi]
      · intro q hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hk
        simp only [fineBlock, mem_filter, mem_univ, true_and]; funext i
        by_cases hi : i = j
        · subst hi; simp only [blockOf, Function.update_self]
          have hsv := hstep_val k (by omega)
          apply ZMod.val_injective; rw [coarseCoord_val hb1 hLb, ZMod.val_natCast_of_lt hsv.2.2.2]
          have h1 : coarseCoordNat (l + 3) b (min x0 t0) = (z i).val := by rcases min_cases x0 t0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
          have h2 : coarseCoordNat (l + 3) b (max x0 t0) = (z i).val := by rcases max_cases x0 t0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
          have hmono : ∀ a c : ℕ, a ≤ c → coarseCoordNat (l + 3) b a ≤ coarseCoordNat (l + 3) b c := fun _ _ h => min_le_min_right _ (Nat.div_le_div_right h)
          have hl1 := hmono _ _ hsv.2.1; have hl2 := hmono _ _ hsv.2.2.1; omega
        · simp only [blockOf, Function.update_of_ne hi]; exact congrFun (mem_filter.mp hx).2 i
      · intro k hk; simp only [S, List.length_map, List.length_range] at hk
        simp only [S, List.getElem_map, List.getElem_range]
        unfold torusDist; rw [Finset.sup_le_iff]; intro i _
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]
          have h1 := (hstep_val k (by omega)).1; have h2 := (hstep_val (k + 1) (by omega)).1
          have hdiff : ((stepNat k : ℕ) : ZMod (l + 3)) - ((stepNat (k + 1) : ℕ) : ZMod (l + 3)) = ((-dir : ℤ) : ZMod (l + 3)) := by
            rw [← Int.cast_natCast (stepNat k), ← Int.cast_natCast (stepNat (k + 1)), ← Int.cast_sub]
            congr 1; push_cast at h2; linarith
          rw [hdiff, zmodDist_intCast_eq (by dsimp only [dir]; split_ifs <;> omega)]
          dsimp only [dir]; split_ifs <;> decide
        · simp [Function.update_of_ne hi, zmodDist_zero]
    have hall : ∀ m' : ℕ, m' ≤ d → ∃ Q : List (X d l), Q.head? = some p₁ ∧
        Q.getLast? = some (fun i : Fin d => if i.val < m' then p₂ i else p₁ i) ∧
        Q.length ≤ 2 * m' * b + 1 ∧ (∀ q ∈ Q, q ∈ fineBlock d l b z) ∧
        (∀ (k : ℕ) (hk : k + 1 < Q.length), torusDist d (l + 3) (Q[k]'(by omega)) (Q[k + 1]'hk) ≤ 1) := by
      intro m'; induction m' with
      | zero => intro _; exact ⟨[p₁], rfl, by simp, by simp, fun q hq => by simp at hq; subst hq; exact hp₁, fun k hk => by simp at hk⟩
      | succ n ih =>
        intro hn; obtain ⟨Q₁, h1h, h1l, h1len, h1blk, h1adj⟩ := ih (by omega)
        let j₀ : Fin d := ⟨n, by omega⟩
        let st : X d l := fun i => if i.val < n then p₂ i else p₁ i
        have hst_blk : st ∈ fineBlock d l b z := h1blk st (List.mem_of_getLast? h1l)
        obtain ⟨S, hSh, hSl, hSlen, hSblk, hSadj⟩ := hcoord_seg st j₀ (p₂ j₀) hst_blk (congrFun (mem_filter.mp hp₂).2 j₀)
        have hcat := list_concat_adj (fun q => q ∈ fineBlock d l b z) (fun a c => torusDist d (l + 3) a c ≤ 1)
          h1h h1l h1blk h1adj hSh hSl hSblk hSadj
        refine ⟨Q₁ ++ S.tail, hcat.2.1, ?_, ?_, hcat.2.2.2.1, hcat.2.2.2.2⟩
        · convert hcat.2.2.1 using 2; funext i; by_cases hi : i = j₀
          · subst hi; simp [j₀]
          · rw [Function.update_of_ne hi]; dsimp only [st]
            have : i.val ≠ n := fun h => hi (Fin.ext h)
            by_cases hlt : i.val < n <;> simp [hlt, show i.val < n + 1 ↔ i.val < n by omega]
        · have hmul : 2 * (n + 1) * b = 2 * n * b + 2 * b := by ring
          have := hcat.1; omega
    obtain ⟨Q, hh, hl, hlen, hblk, hadj⟩ := hall d le_rfl
    exact ⟨Q, hh, by convert hl using 2; funext i; simp [i.isLt], hlen, hblk, hadj⟩
  obtain ⟨Q, hQh, hQl, hQlen, hQblk, hQadj⟩ := hblk_walk
  have hQne : Q ≠ [] := fun h => by simp [h] at hQh
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  let P_safe : X d l → Prop := fun x => x ∉ B_u ∧ ∃ p ∈ fineBlock d l b z, torusDist d (l + 3) p x ≤ LatticeNash.M_star d + 2
  have hchain : ∀ (k : ℕ) (hk : k < Q.length),
      ∃ (hk_pt : X d l) (γ : List (X d l)),
        hk_pt ∉ B_u ∧ torusDist d (l + 3) (Q[k]'hk) hk_pt ≤ 2 ∧
        (k = Q.length - 1 → hk_pt = u₂) ∧
        γ.head? = some u₁ ∧ γ.getLast? = some hk_pt ∧
        γ.length ≤ (k + 1) * LatticeNash.L_star d + 1 ∧
        (∀ x ∈ γ, P_safe x) ∧
        (∀ (t : ℕ) (ht : t + 1 < γ.length), coarseAdj d (l + 3) (γ[t]'(by omega)) (γ[t + 1]'ht)) := by
    intro k; induction k with
    | zero =>
      intro h0lt
      have hQ0 : Q[0]'h0lt = p₁ := by cases Q with | nil => exact absurd rfl hQne | cons _ _ => simpa using hQh
      by_cases hlast : 0 = Q.length - 1
      · have hQlast : Q[0]'h0lt = p₂ := by
          have hgl : Q.getLast? = Q[Q.length - 1]? := List.getLast?_eq_getElem?
          rw [hQl, List.getElem?_eq_getElem (by omega)] at hgl
          have hlast_eq : Q[Q.length - 1]'(by omega) = p₂ := (Option.some.inj hgl).symm
          exact (getElem_idx_eq hlast _ _).trans hlast_eq
        have h1' : torusDist d (l + 3) p₁ u₁ ≤ 3 := by omega
        have h2' : torusDist d (l + 3) p₁ u₂ ≤ 3 := by rw [← hQ0, hQlast]; omega
        obtain ⟨γ, hγh, hγl, hγlen, hγB, hγrad, hγadj⟩ := local_fine_hole_connect hd hbM hL hclean hp₁ hu₁ hu₂ h1' h2'
        refine ⟨u₂, γ, hu₂, by rw [hQlast]; exact h2, fun _ => rfl, hγh, hγl, by omega, fun x hx => ⟨hγB x hx, p₁, hp₁, ?_⟩, hγadj⟩
        exact le_trans (torusDist_triangle d (l + 3) p₁ u₁ x) (by have := hγrad x hx; omega)
      · refine ⟨u₁, [u₁], hu₁, by rw [hQ0]; exact h1, fun h => absurd h hlast, rfl, rfl, by simp, fun x hx => ?_, fun t ht => by simp at ht⟩
        simp at hx; subst hx; exact ⟨hu₁, p₁, hp₁, by unfold LatticeNash.M_star; omega⟩
    | succ k' ih =>
      intro hklt
      obtain ⟨hprev, γ₁, hprevB, hprev_d, _, h1h, h1l, h1len, h1P, h1A⟩ := ih (by omega)
      have hqk : Q[k']'(by omega) ∈ fineBlock d l b z := hQblk _ (List.getElem_mem _)
      have hqk1 : Q[k' + 1]'hklt ∈ fineBlock d l b z := hQblk _ (List.getElem_mem _)
      have hstep : torusDist d (l + 3) (Q[k']'(by omega)) (Q[k' + 1]'hklt) ≤ 1 := hQadj k' hklt
      have hnext_ex : ∃ hnext : X d l, hnext ∉ B_u ∧ torusDist d (l + 3) (Q[k' + 1]'hklt) hnext ≤ 2 ∧
          (k' + 1 = Q.length - 1 → hnext = u₂) := by
        by_cases hlast : k' + 1 = Q.length - 1
        · have hQl' : Q[k' + 1]'hklt = p₂ := by
            have hgl : Q.getLast? = Q[Q.length - 1]? := List.getLast?_eq_getElem?
            rw [hQl, List.getElem?_eq_getElem (by omega)] at hgl
            exact (getElem_idx_eq hlast _ _).trans (Option.some.inj hgl).symm
          exact ⟨u₂, hu₂, by rw [hQl']; exact h2, fun _ => rfl⟩
        · obtain ⟨h, hd1, hB⟩ := exists_fine_hole_near hd hbM hL hclean hqk1
          exact ⟨h, hB, by omega, fun heq => absurd heq hlast⟩
      obtain ⟨hnext, hnextB, hnext_d, hnext_last⟩ := hnext_ex
      have hdist_prev : torusDist d (l + 3) (Q[k' + 1]'hklt) hprev ≤ 3 :=
        le_trans (torusDist_triangle d (l + 3) (Q[k' + 1]'hklt) (Q[k']'(by omega)) hprev)
          (by rw [torusDist_comm d (l + 3) (Q[k' + 1]'hklt)]; omega)
      obtain ⟨γ₂, h2h, h2l, h2len, h2B, h2rad, h2A⟩ :=
        local_fine_hole_connect hd hbM hL hclean hqk1 hprevB hnextB hdist_prev (by omega)
      have h2P : ∀ x ∈ γ₂, P_safe x := fun x hx =>
        ⟨h2B x hx, Q[k']'(by omega), hqk, le_trans (torusDist_triangle d (l + 3) (Q[k']'(by omega)) hprev x)
          (by have := h2rad x hx; omega)⟩
      have hcat := list_concat_adj P_safe (coarseAdj d (l + 3)) h1h h1l h1P h1A h2h h2l h2P h2A
      refine ⟨hnext, γ₁ ++ γ₂.tail, hnextB, hnext_d, hnext_last, hcat.2.1, hcat.2.2.1, ?_, hcat.2.2.2.1, hcat.2.2.2.2⟩
      have := hcat.1; have : (k' + 1 + 1) * LatticeNash.L_star d = (k' + 1) * LatticeNash.L_star d + LatticeNash.L_star d := by ring
      omega
  obtain ⟨hlast, γ₀, _, _, hlast_eq, h0h, h0l, h0len, h0P, h0A⟩ := hchain (Q.length - 1) (by omega)
  rw [hlast_eq rfl] at h0l
  obtain ⟨γ, hnd, hlen, hh, hl, hP, hA⟩ := list_loop_erase P_safe (coarseAdj d (l + 3)) γ₀ h0h h0l h0P h0A
  refine ⟨γ, hnd, hh, hl, ?_, fun x hx => (hP x hx).1, fun x hx => (hP x hx).2, hA⟩
  have h1 : Q.length - 1 + 1 ≤ 2 * d * b + 1 := by omega
  have h2 := Nat.mul_le_mul_right (LatticeNash.L_star d) h1; omega

open Classical in
noncomputable def undirFineEdge (d l : ℕ) (hd : 1 ≤ d) (x y : X d l) : X d l × Fin d :=
  if h : ∃ j : Fin d, y = x + eVecT d (l + 3) j then (x, h.choose)
  else if h' : ∃ j : Fin d, x = y + eVecT d (l + 3) j then (y, h'.choose)
  else (x, ⟨0, by omega⟩)

open Classical in
lemma undirFineEdge_spec {d l : ℕ} (hd : 1 ≤ d) {x y : X d l} (h : coarseAdj d (l + 3) x y) :
    let e := undirFineEdge d l hd x y
    (e.1 = x ∧ e.1 + eVecT d (l + 3) e.2 = y) ∨ (e.1 = y ∧ e.1 + eVecT d (l + 3) e.2 = x) := by
  dsimp only [undirFineEdge]
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1.choose_spec.symm⟩
  · exact Or.inr ⟨rfl, h2.choose_spec.symm⟩
  · rcases h with ⟨j, hj | hj⟩
    · exact absurd ⟨j, hj⟩ h1
    · exact absurd ⟨j, hj⟩ h2

open Classical in
noncomputable def pathFineEdges (d l : ℕ) (hd : 1 ≤ d) (γ : List (X d l)) : Finset (X d l × Fin d) :=
  (range (γ.length - 1)).image (fun k =>
    if hk : k + 1 < γ.length then undirFineEdge d l hd (γ[k]'(by omega)) (γ[k + 1]'hk) else (0, ⟨0, by omega⟩))

open Classical in
lemma pathFineEdges_card_le (d l : ℕ) (hd : 1 ≤ d) (γ : List (X d l)) :
    (pathFineEdges d l hd γ).card ≤ γ.length - 1 :=
  card_image_le.trans (by simp)

open Classical in
lemma pathFineEdges_mem_spec {d l : ℕ} (hd : 1 ≤ d) {γ : List (X d l)}
    (hadj : ∀ (k : ℕ) (hk : k + 1 < γ.length), coarseAdj d (l + 3) (γ[k]'(by omega)) (γ[k + 1]'hk))
    {a : X d l × Fin d} (ha : a ∈ pathFineEdges d l hd γ) :
    a.1 ∈ γ ∧ a.1 + eVecT d (l + 3) a.2 ∈ γ := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp ha; rw [mem_range] at hk
  have hk1 : k + 1 < γ.length := by omega
  simp only [hk1, ↓reduceDIte]
  rcases undirFineEdge_spec hd (hadj k hk1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2, h1] <;> exact ⟨List.getElem_mem _, List.getElem_mem _⟩

open Classical in
lemma abs_sub_le_sum_pathFineEdges {d l : ℕ} (hd : 1 ≤ d) {x₁ x₂ : X d l} {γ : List (X d l)}
    (hnd : γ.Nodup) (hh : γ.head? = some x₁) (hl : γ.getLast? = some x₂)
    (hadj : ∀ (k : ℕ) (hk : k + 1 < γ.length), coarseAdj d (l + 3) (γ[k]'(by omega)) (γ[k + 1]'hk))
    (w_u : X d l → ℝ) :
    |w_u x₁ - w_u x₂| ≤ ∑ a ∈ pathFineEdges d l hd γ, |w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)| := by
  have hne : γ ≠ [] := fun h => by simp [h] at hh
  have hpos : 0 < γ.length := List.length_pos_of_ne_nil hne
  have h0 : γ[0]'hpos = x₁ := by cases γ with | nil => exact absurd rfl hne | cons _ _ => simpa using hh
  have hlast : γ[γ.length - 1]'(by omega) = x₂ := by
    have hgl : γ.getLast? = γ[γ.length - 1]? := List.getLast?_eq_getElem?
    rw [hl, List.getElem?_eq_getElem (by omega)] at hgl; exact (Option.some.inj hgl).symm
  let f : ℕ → X d l × Fin d := fun k =>
    if hk : k + 1 < γ.length then undirFineEdge d l hd (γ[k]'(by omega)) (γ[k + 1]'hk) else (0, ⟨0, by omega⟩)
  have hinj : Set.InjOn f (range (γ.length - 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_coe, mem_range] at hk₁ hk₂
    have hk1 : k₁ + 1 < γ.length := by omega
    have hk2 : k₂ + 1 < γ.length := by omega
    simp only [f, hk1, hk2, ↓reduceDIte] at heq
    have hsp1 := undirFineEdge_spec hd (hadj k₁ hk1)
    have hsp2 := undirFineEdge_spec hd (hadj k₂ hk2)
    rw [← heq] at hsp2
    have hget_inj := List.nodup_iff_injective_getElem.mp hnd
    have hpair : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < γ.length) (hb₁ : b₁ < γ.length)
        (ha₂ : a₂ < γ.length) (hb₂ : b₂ < γ.length),
        γ[a₁]'ha₁ = γ[a₂]'ha₂ → γ[b₁]'hb₁ = γ[b₂]'hb₂ → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h1 h2
      have hA : (⟨a₁, ha₁⟩ : Fin γ.length) = ⟨a₂, ha₂⟩ := hget_inj h1
      have hB : (⟨b₁, hb₁⟩ : Fin γ.length) = ⟨b₂, hb₂⟩ := hget_inj h2
      exact ⟨congrArg Fin.val hA, congrArg Fin.val hB⟩
    rcases hsp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hsp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact (hpair (by omega) hk1 (by omega) hk2 (h1a.symm.trans h2a) (h1b.symm.trans h2b)).1
    · have := hpair (by omega) hk1 hk2 (by omega) (h1a.symm.trans h2a) (h1b.symm.trans h2b); omega
    · have := hpair hk1 (by omega) (by omega) hk2 (h1a.symm.trans h2a) (h1b.symm.trans h2b); omega
    · exact (hpair hk1 (by omega) hk2 (by omega) (h1a.symm.trans h2a) (h1b.symm.trans h2b)).2
  let term : ℕ → ℝ := fun k => if hk : k + 1 < γ.length then |w_u (γ[k]'(by omega)) - w_u (γ[k + 1]'hk)| else 0
  have htel : ∀ (m : ℕ) (hm : m ≤ γ.length - 1),
      |w_u (γ[0]'hpos) - w_u (γ[m]'(by omega))| ≤ ∑ k ∈ range m, term k := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm; rw [sum_range_succ]
      have hm1 : m' + 1 < γ.length := by omega
      have htm : term m' = |w_u (γ[m']'(by omega)) - w_u (γ[m' + 1]'hm1)| := by
        dsimp only [term]; simp only [hm1, ↓reduceDIte]
      have htri : |w_u (γ[0]'hpos) - w_u (γ[m' + 1]'hm1)| ≤
          |w_u (γ[0]'hpos) - w_u (γ[m']'(by omega))| + |w_u (γ[m']'(by omega)) - w_u (γ[m' + 1]'hm1)| := by
        rw [show w_u (γ[0]'hpos) - w_u (γ[m' + 1]'hm1) =
          (w_u (γ[0]'hpos) - w_u (γ[m']'(by omega))) + (w_u (γ[m']'(by omega)) - w_u (γ[m' + 1]'hm1)) by ring]
        exact abs_add_le _ _
      rw [htm]; linarith [ih (by omega)]
  have hsum_eq : ∑ a ∈ pathFineEdges d l hd γ, |w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)| =
      ∑ k ∈ range (γ.length - 1), term k := by
    unfold pathFineEdges; rw [sum_image hinj]
    refine sum_congr rfl (fun k hk => ?_); rw [mem_range] at hk
    have hk1 : k + 1 < γ.length := by omega
    simp only [f, term, hk1, ↓reduceDIte]
    rcases undirFineEdge_spec hd (hadj k hk1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]
    · rw [h2, h1, abs_sub_comm]
  rw [← h0, ← hlast, hsum_eq]; exact htel (γ.length - 1) le_rfl

def C_blk (d b : ℕ) : ℝ := (((2 * d * b + 1) * LatticeNash.L_star d : ℕ) : ℝ)

lemma C_blk_pos {d : ℕ} (hd : 1 ≤ d) (b : ℕ) : 0 < C_blk d b := by
  unfold C_blk LatticeNash.L_star; positivity

open Classical in
theorem same_block_hole_diff_le {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)}
    (hclean : ¬ isDirtyType1 d l b B_u z) {x₁ x₂ : X d l}
    (hx₁ : x₁ ∈ fineBlock d l b z) (hx₂ : x₂ ∈ fineBlock d l b z)
    (h1B : x₁ ∉ B_u) (h2B : x₂ ∉ B_u) (w_u : X d l → ℝ) :
    (w_u x₁ - w_u x₂) ^ 2 ≤ C_blk d b * fineHoleDirichletLocal d l b z B_u w_u := by
  obtain ⟨γ, hnd, hh, hl, hlen, hB, hnear, hadj⟩ :=
    exists_same_block_holePath hd hbM hL hclean hx₁ hx₂ h1B h2B
      (by rw [torusDist_self]; omega) (by rw [torusDist_self]; omega)
  let E := pathFineEdges d l (by omega) γ
  have habs := abs_sub_le_sum_pathFineEdges (by omega) hnd hh hl hadj w_u
  have hcs := sq_sum_le_card_mul_sum_sq (s := E) (f := fun a : X d l × Fin d => |w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)|)
  have hsq : (w_u x₁ - w_u x₂) ^ 2 ≤ (E.card : ℝ) * ∑ a ∈ E, (w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)) ^ 2 := by
    rw [← sq_abs (w_u x₁ - w_u x₂)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simp only [sq_abs] at hcs; exact h1.trans hcs
  have hcard_le : (E.card : ℝ) ≤ C_blk d b := by
    unfold C_blk; exact_mod_cast (pathFineEdges_card_le d l (by omega) γ).trans (by omega)
  have hE_le : ∑ a ∈ E, (w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)) ^ 2 ≤ fineHoleDirichletLocal d l b z B_u w_u := by
    let F := univ.filter (fun x : X d l => ∃ p ∈ fineBlock d l b z, torusDist d (l + 3) p x ≤ LatticeNash.M_star d + 2)
    have hsub : E ⊆ F ×ˢ (univ : Finset (Fin d)) := fun a ha => by
      have hm := pathFineEdges_mem_spec (by omega) hadj ha
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hnear a.1 hm.1⟩, mem_univ _⟩
    have hle1 : ∑ a ∈ E, (w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)) ^ 2 =
        ∑ a ∈ E, if a.1 ∉ B_u ∧ a.1 + eVecT d (l + 3) a.2 ∉ B_u then (w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)) ^ 2 else 0 :=
      sum_congr rfl (fun a ha => by
        have hm := pathFineEdges_mem_spec (by omega) hadj ha
        simp [hB _ hm.1, hB _ hm.2])
    rw [hle1]
    calc _ ≤ ∑ a ∈ F ×ˢ (univ : Finset (Fin d)),
            if a.1 ∉ B_u ∧ a.1 + eVecT d (l + 3) a.2 ∉ B_u then (w_u a.1 - w_u (a.1 + eVecT d (l + 3) a.2)) ^ 2 else 0 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
      _ = fineHoleDirichletLocal d l b z B_u w_u := by unfold fineHoleDirichletLocal; rw [sum_product]
  exact hsq.trans (mul_le_mul hcard_le hE_le (sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt (C_blk_pos (by omega) b)))

private lemma exists_crossing_pair {d l b : ℕ} (hb : 1 ≤ b) (hL : 200 * b ≤ l + 3)
    {z₁ z₂ : TPt d ((l + 3) / b)} {j : Fin d} (hz : z₂ = z₁ + eVecT d ((l + 3) / b) j) :
    ∃ a₁ ∈ fineBlock d l b z₁, ∃ a₂ ∈ fineBlock d l b z₂, torusDist d (l + 3) a₁ a₂ ≤ 1 := by
  let m := (l + 3) / b
  have hLb : b ≤ l + 3 := by omega
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have : NeZero m := ⟨by omega⟩
  have hmb : m * b ≤ l + 3 := Nat.div_mul_le_self (l + 3) b
  let a₁ : X d l := fun i =>
    if i = j then
      if (z₁ j).val < m - 1 then ((((z₁ j).val + 1) * b - 1 : ℕ) : ZMod (l + 3))
      else ((l + 2 : ℕ) : ZMod (l + 3))
    else (((z₁ i).val * b : ℕ) : ZMod (l + 3))
  let a₂ : X d l := a₁ + eVecT d (l + 3) j
  have ha₁ : a₁ ∈ fineBlock d l b z₁ := by
    simp only [fineBlock, mem_filter, mem_univ, true_and]; funext i
    have hzi := ZMod.val_lt (z₁ i)
    by_cases hi : i = j
    · subst hi; simp only [blockOf, a₁, ↓reduceIte]; split_ifs with hlt
      · have hv : ((z₁ i).val + 1) * b - 1 < l + 3 := by
          have : ((z₁ i).val + 1) * b ≤ m * b := Nat.mul_le_mul_right b (by omega); omega
        apply ZMod.val_injective; rw [coarseCoord_val hb hLb, ZMod.val_natCast_of_lt hv]; unfold coarseCoordNat
        have hq : (((z₁ i).val + 1) * b - 1) / b = (z₁ i).val := by
          rw [show ((z₁ i).val + 1) * b - 1 = (z₁ i).val * b + (b - 1) by rw [add_mul, one_mul]; omega,
            Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        rw [hq, min_eq_left (by omega)]
      · apply ZMod.val_injective; rw [coarseCoord_val hb hLb, ZMod.val_natCast_of_lt (by omega : l + 2 < l + 3)]; unfold coarseCoordNat
        have hq : m - 1 ≤ (l + 2) / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by
          have : (m - 1) * b + b = m * b := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
          omega)
        rw [min_eq_right hq]; omega
    · simp only [blockOf, a₁, hi, ↓reduceIte]
      have hv : (z₁ i).val * b < l + 3 := by
        have : ((z₁ i).val + 1) * b ≤ m * b := Nat.mul_le_mul_right b (by omega); nlinarith
      apply ZMod.val_injective; rw [coarseCoord_val hb hLb, ZMod.val_natCast_of_lt hv]; unfold coarseCoordNat
      rw [Nat.mul_div_cancel _ (by omega), min_eq_left (by omega)]
  have ha₂ : a₂ ∈ fineBlock d l b z₂ := by
    simp only [fineBlock, mem_filter, mem_univ, true_and]; funext i
    have hzi := ZMod.val_lt (z₁ i)
    by_cases hi : i = j
    · subst hi; simp only [blockOf, a₂, a₁, Pi.add_apply, eVecT, hz, ↓reduceIte]; split_ifs with hlt
      · have hval_z2 : (z₁ i + 1).val = (z₁ i).val + 1 := by
          rw [← show (((z₁ i).val + 1 : ℕ) : ZMod m) = z₁ i + 1 by push_cast; simp, ZMod.val_natCast_of_lt (by omega)]
        have hadd : ((((z₁ i).val + 1) * b - 1 : ℕ) : ZMod (l + 3)) + 1 = ((((z₁ i).val + 1) * b : ℕ) : ZMod (l + 3)) := by
          rw [show (1 : ZMod (l + 3)) = ((1 : ℕ) : ZMod (l + 3)) from Nat.cast_one.symm, ← Nat.cast_add,
            Nat.sub_add_cancel (Nat.mul_pos (by omega) hb)]
        have hv : ((z₁ i).val + 1) * b < l + 3 := by
          have : ((z₁ i).val + 1) * b + b ≤ m * b := by
            rw [← add_one_mul]; exact Nat.mul_le_mul_right b (by omega)
          omega
        rw [hadd]; apply ZMod.val_injective; rw [coarseCoord_val hb hLb, ZMod.val_natCast_of_lt hv, hval_z2]
        unfold coarseCoordNat; rw [Nat.mul_div_cancel _ (by omega), min_eq_left (by omega)]
      · have hval1 : (z₁ i).val = m - 1 := by omega
        have hz20 : z₁ i + 1 = 0 := by
          have h1 : ((m : ℕ) : ZMod m) = (((z₁ i).val + 1 : ℕ) : ZMod m) := congrArg Nat.cast (by omega)
          push_cast at h1; rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at h1; exact h1.symm
        have hadd : ((l + 2 : ℕ) : ZMod (l + 3)) + 1 = 0 := by
          rw [show (1 : ZMod (l + 3)) = ((1 : ℕ) : ZMod (l + 3)) from Nat.cast_one.symm, ← Nat.cast_add]
          exact ZMod.natCast_self (l + 3)
        rw [hadd, hz20]; unfold coarseCoord coarseCoordNat; simp
    · simp only [blockOf, a₂, Pi.add_apply, eVecT, hz, hi, ↓reduceIte, add_zero]
      exact congrFun (mem_filter.mp ha₁).2 i
  refine ⟨a₁, ha₁, a₂, ha₂, ?_⟩
  unfold torusDist; rw [Finset.sup_le_iff]; intro i _
  by_cases hi : i = j
  · subst hi; simp only [a₂, Pi.add_apply, eVecT, ↓reduceIte, sub_add_cancel_left, zmodDist_neg]
    simpa using zmodDist_natCast_le (l + 3) 1
  · simp [a₂, eVecT, hi, zmodDist_zero]

lemma exists_clean_adj_holePath {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) {B_u : Finset (X d l)} {z₁ z₂ : TPt d ((l + 3) / b)}
    (hc₁ : ¬ isDirtyType1 d l b B_u z₁) (hc₂ : ¬ isDirtyType1 d l b B_u z₂)
    (hadj : coarseAdj d ((l + 3) / b) z₁ z₂) :
    ∃ γ : List (X d l), γ.Nodup ∧
      γ.head? = some (cleanBlockRep d l b B_u z₁) ∧ γ.getLast? = some (cleanBlockRep d l b B_u z₂) ∧
      (∀ x ∈ γ, x ∉ B_u) ∧
      (∀ x ∈ γ, torusDist d ((l + 3) / b) z₁ (blockOf d l b x) ≤ 2 ∨
        torusDist d ((l + 3) / b) z₂ (blockOf d l b x) ≤ 2) ∧
      (∀ (k : ℕ) (hk : k + 1 < γ.length), coarseAdj d (l + 3) (γ[k]'(by omega)) (γ[k + 1]'hk)) := by
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hLb : b ≤ l + 3 := by omega
  have hcross : ∃ a₁ ∈ fineBlock d l b z₁, ∃ a₂ ∈ fineBlock d l b z₂, torusDist d (l + 3) a₁ a₂ ≤ 1 := by
    rcases hadj with ⟨j, hz | hz⟩
    · exact exists_crossing_pair hb1 hL hz
    · obtain ⟨a₂, ha₂, a₁, ha₁, hdist⟩ := exists_crossing_pair hb1 hL hz
      exact ⟨a₁, ha₁, a₂, ha₂, by rwa [torusDist_comm]⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := hcross
  obtain ⟨h, ha₁h, hB⟩ := exists_fine_hole_near hd hbM hL hc₁ ha₁
  have ha₂h : torusDist d (l + 3) a₂ h ≤ 2 :=
    le_trans (torusDist_triangle d (l + 3) a₂ a₁ h) (by rw [torusDist_comm d (l + 3) a₂ a₁]; omega)
  have hr₁ := cleanBlockRep_spec hd hbM hL hc₁
  have hr₂ := cleanBlockRep_spec hd hbM hL hc₂
  obtain ⟨γ₁, _, h1h, h1l, _, h1B, h1n, h1A⟩ := exists_same_block_holePath hd hbM hL hc₁ hr₁.1 ha₁ hr₁.2 hB (by rw [torusDist_self]; omega) (by omega)
  obtain ⟨γ₂, _, h2h, h2l, _, h2B, h2n, h2A⟩ := exists_same_block_holePath hd hbM hL hc₂ ha₂ hr₂.1 hB hr₂.2 ha₂h (by rw [torusDist_self]; omega)
  have hnear_blk : ∀ (z : TPt d ((l + 3) / b)) (x : X d l),
      (∃ p ∈ fineBlock d l b z, torusDist d (l + 3) p x ≤ LatticeNash.M_star d + 2) →
      torusDist d ((l + 3) / b) z (blockOf d l b x) ≤ 2 := fun z x ⟨p, hp, hpx⟩ => by
    have hcf := coarse_dist_le_fine_dist hb1 hLb p x
    rw [(mem_filter.mp hp).2] at hcf
    have hlt_b : LatticeNash.M_star d + 2 < b := by unfold LatticeNash.M_star at hbM ⊢; omega
    have hlt3 : b * torusDist d ((l + 3) / b) z (blockOf d l b x) < b * 3 := by omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt3)
  let P : X d l → Prop := fun x => x ∉ B_u ∧
    (torusDist d ((l + 3) / b) z₁ (blockOf d l b x) ≤ 2 ∨ torusDist d ((l + 3) / b) z₂ (blockOf d l b x) ≤ 2)
  have hcat := list_concat_adj P (coarseAdj d (l + 3)) h1h h1l
    (fun x hx => ⟨h1B x hx, Or.inl (hnear_blk z₁ x (h1n x hx))⟩) h1A
    h2h h2l (fun x hx => ⟨h2B x hx, Or.inr (hnear_blk z₂ x (h2n x hx))⟩) h2A
  obtain ⟨γ, hnd, _, hh, hl, hP, hA⟩ := list_loop_erase P (coarseAdj d (l + 3)) (γ₁ ++ γ₂.tail) hcat.2.1 hcat.2.2.1 hcat.2.2.2.1 hcat.2.2.2.2
  exact ⟨γ, hnd, hh, hl, fun x hx => (hP x hx).1, fun x hx => (hP x hx).2, hA⟩

/-! ## Section 3: Coarse Extension `coarseExt`, Fine Detour Paths `Γ_e`, `fineEdgeLoad`, `coarseLoad` -/

open Classical in
noncomputable def coarseExt {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)] (hd : 1 ≤ d)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (w_u : Ω → X d l → ℝ) (ω : Ω) (z : TPt d ((l + 3) / b)) : ℝ :=
  if goodGeom d l N b cfg u B_u G ω then
    w_u ω (cleanBlockRep d l b (B_u ω) (coarseReroute d ((l + 3) / b) hd (dirtySet d l N b (cfg ω) u (B_u ω)) z))
  else 0

open Classical in
lemma exists_fineDetourPath {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    {cfg : SwitchCfg d l N} {u : Fin N} {B_u : Finset (X d l)}
    (hsmall : ∀ z, diamTorus d ((l + 3) / b) (torusStepComp d ((l + 3) / b) 24 (dirtySet d l N b cfg u B_u) z) < ((l + 3) / b) / 100)
    (e : TPt d ((l + 3) / b) × Fin d) :
    let m := (l + 3) / b
    let D := dirtySet d l N b cfg u B_u
    let ψ := coarseReroute d m (by omega) D
    ∃ Γ : List (X d l), Γ.Nodup ∧
      Γ.head? = some (cleanBlockRep d l b B_u (ψ e.1)) ∧
      Γ.getLast? = some (cleanBlockRep d l b B_u (ψ (e.1 + eVecT d m e.2))) ∧
      (∀ x ∈ Γ, x ∉ B_u) ∧
      (∀ x ∈ Γ, torusDist d m e.1 (blockOf d l b x) ≤ coarseRadius d m D e.1 + 2) ∧
      (∀ (k : ℕ) (hk : k + 1 < Γ.length), coarseAdj d (l + 3) (Γ[k]'(by omega)) (Γ[k + 1]'hk)) := by
  dsimp only
  let m := (l + 3) / b
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  let D := dirtySet d l N b cfg u B_u
  let ψ := coarseReroute d m (by omega) D
  obtain ⟨γc, _, hch, hcl, hcD, hcrad, hcadj⟩ := exists_coarse_detour_path (by omega) hm200 hsmall e.1 e.2
  have hc_clean : ∀ z ∈ γc, ¬ isDirtyType1 d l b B_u z := fun z hz h1 =>
    hcD z hz (mem_dirtySet_iff.mpr (Or.inl h1))
  let P : X d l → Prop := fun x => x ∉ B_u ∧ torusDist d m e.1 (blockOf d l b x) ≤ coarseRadius d m D e.1 + 2
  have hexpand : ∀ (M : List (TPt d m)) (a b' : TPt d m),
      M.head? = some a → M.getLast? = some b' →
      (∀ z ∈ M, ¬ isDirtyType1 d l b B_u z) →
      (∀ z ∈ M, torusDist d m e.1 z ≤ coarseRadius d m D e.1) →
      (∀ (k : ℕ) (hk : k + 1 < M.length), coarseAdj d m (M[k]'(by omega)) (M[k + 1]'hk)) →
      ∃ Γ : List (X d l), Γ.head? = some (cleanBlockRep d l b B_u a) ∧
        Γ.getLast? = some (cleanBlockRep d l b B_u b') ∧
        (∀ x ∈ Γ, P x) ∧
        (∀ (k : ℕ) (hk : k + 1 < Γ.length), coarseAdj d (l + 3) (Γ[k]'(by omega)) (Γ[k + 1]'hk)) := by
    intro M; induction M with
    | nil => intro _ _ hh; simp at hh
    | cons z rest ih =>
      intro a b' hh hl hcln hrad hadj
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        have hr := cleanBlockRep_spec hd hbM hL (hcln z List.mem_cons_self)
        refine ⟨[cleanBlockRep d l b B_u z], rfl, rfl, fun x hx => ?_, fun k hk => by simp at hk⟩
        simp at hx; subst hx; refine ⟨hr.2, ?_⟩
        rw [(mem_filter.mp hr.1).2]; exact le_trans (hrad z List.mem_cons_self) (by omega)
      | cons z' zs =>
        rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hl
        have hstep_adj : coarseAdj d m z z' := hadj 0 (by simp)
        obtain ⟨Γ₁, _, h1h, h1l, h1B, h1blk, h1A⟩ :=
          exists_clean_adj_holePath hd hbM hL (hcln z List.mem_cons_self) (hcln z' (List.mem_cons_of_mem z List.mem_cons_self)) hstep_adj
        obtain ⟨Γ₂, h2h, h2l, h2P, h2A⟩ :=
          ih z' b' rfl hl (fun w hw => hcln w (List.mem_cons_of_mem z hw)) (fun w hw => hrad w (List.mem_cons_of_mem z hw))
            (fun k hk => hadj (k + 1) (by simpa using hk))
        have h1P : ∀ x ∈ Γ₁, P x := fun x hx => by
          refine ⟨h1B x hx, ?_⟩
          rcases h1blk x hx with h1 | h2
          · change torusDist d m z (blockOf d l b x) ≤ 2 at h1
            exact le_trans (torusDist_triangle d m e.1 z (blockOf d l b x)) (by have := hrad z List.mem_cons_self; omega)
          · change torusDist d m z' (blockOf d l b x) ≤ 2 at h2
            exact le_trans (torusDist_triangle d m e.1 z' (blockOf d l b x)) (by have := hrad z' (List.mem_cons_of_mem z List.mem_cons_self); omega)
        have hcat := list_concat_adj P (coarseAdj d (l + 3)) h1h h1l h1P h1A h2h h2l h2P h2A
        exact ⟨Γ₁ ++ Γ₂.tail, hcat.2.1, hcat.2.2.1, hcat.2.2.2.1, hcat.2.2.2.2⟩
  obtain ⟨Γ₀, h0h, h0l, h0P, h0A⟩ := hexpand γc (ψ e.1) (ψ (e.1 + eVecT d m e.2)) hch hcl hc_clean hcrad hcadj
  obtain ⟨Γ, hnd, _, hh, hl, hP, hA⟩ := list_loop_erase P (coarseAdj d (l + 3)) Γ₀ h0h h0l h0P h0A
  exact ⟨Γ, hnd, hh, hl, fun x hx => (hP x hx).1, fun x hx => (hP x hx).2, hA⟩

open Classical in
noncomputable def fineDetourPath {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (ω : Ω) (e : TPt d ((l + 3) / b) × Fin d) : List (X d l) :=
  if h : goodGeom d l N b cfg u B_u G ω then
    (exists_fineDetourPath hd hbM hL h.2 e).choose
  else []

open Classical in
lemma fineDetourPath_spec {Ω : Type*} {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    {cfg : Ω → SwitchCfg d l N} {u : Fin N} {B_u : Ω → Finset (X d l)} {G : Ω → Prop}
    {ω : Ω} (hgood : goodGeom d l N b cfg u B_u G ω) (e : TPt d ((l + 3) / b) × Fin d) :
    let m := (l + 3) / b
    let D := dirtySet d l N b (cfg ω) u (B_u ω)
    let ψ := coarseReroute d m (by omega) D
    let Γ := fineDetourPath d l N b hd hbM hL cfg u B_u G ω e
    Γ.Nodup ∧
      Γ.head? = some (cleanBlockRep d l b (B_u ω) (ψ e.1)) ∧
      Γ.getLast? = some (cleanBlockRep d l b (B_u ω) (ψ (e.1 + eVecT d m e.2))) ∧
      (∀ x ∈ Γ, x ∉ B_u ω) ∧
      (∀ x ∈ Γ, torusDist d m e.1 (blockOf d l b x) ≤ radiusR d l N b cfg u B_u G ω e.1 + 2) ∧
      (∀ (k : ℕ) (hk : k + 1 < Γ.length), coarseAdj d (l + 3) (Γ[k]'(by omega)) (Γ[k + 1]'hk)) := by
  dsimp only [fineDetourPath]; simp only [hgood, ↓reduceDIte]
  have hsp := (exists_fineDetourPath hd hbM hL hgood.2 e).choose_spec
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun x hx => ?_, hsp.2.2.2.2.2⟩
  have hr : radiusR d l N b cfg u B_u G ω e.1 = coarseRadius d ((l + 3) / b) (dirtySet d l N b (cfg ω) u (B_u ω)) e.1 := by
    unfold radiusR; simp only [hgood, ↓reduceIte]
  rw [hr]; exact hsp.2.2.2.2.1 x hx

open Classical in
noncomputable def fineEdgeLoad {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (ω : Ω) (a : X d l × Fin d) : ℕ :=
  (univ.filter (fun e : TPt d ((l + 3) / b) × Fin d =>
    a ∈ pathFineEdges d l (by omega) (fineDetourPath d l N b hd hbM hL cfg u B_u G ω e))).card

open Classical in
noncomputable def coarseLoad {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (ω : Ω) (e : TPt d ((l + 3) / b) × Fin d) : ℕ :=
  if goodGeom d l N b cfg u B_u G ω then
    ∑ a ∈ pathFineEdges d l (by omega) (fineDetourPath d l N b hd hbM hL cfg u B_u G ω e),
      fineEdgeLoad d l N b hd hbM hL cfg u B_u G ω a
  else 0

end Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
