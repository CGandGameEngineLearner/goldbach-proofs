import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows

/-!
# Coarse Torus Partition, Centered Lift, Step-`R` Components, and Dirty-Block Tail (eq (b))

Formalizes Section 10.1 Step 2 (eq (b)) in pure Mathlib (finite sums only, no MeasureTheory):
1. Coarse torus partition of `(ZMod (l + 3))^d` into `m = (l + 3) / b` blocks per axis
   of side lengths in `[b, 2 * b]`, adjacency, and two-sided distance comparison.
2. Centered integer lift `liftFrom` / `projFrom` giving an exact isometry on balls of radius `<= m / 4`.
3. Generic torus step-`R` components `torusStepComp` and diameter `diamTorus`.
4. Type-1 (dense blocking) and Type-2 (length-`b` time-ordered jump walk) dirty blocks,
   stretched-exponential step-24 cluster tail `dirty_cluster_tail_eq_b`, and `goodGeom` failure bound.
-/

private lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a t))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (prod_nonneg (fun i hi => hf i (mem_insert_of_mem hi)))
      (le_trans (hf a (mem_insert_self a t)) (hfg a (mem_insert_self a t)))

/-! ## Section 1: Coarse Torus Partition -/

def coarseCoordNat (L b v : ℕ) : ℕ := min (v / b) (L / b - 1)
def coarseCoord (L b : ℕ) (a : ZMod L) : ZMod (L / b) := (coarseCoordNat L b a.val : ZMod (L / b))
def blockOf (d l b : ℕ) (x : X d l) : TPt d ((l + 3) / b) := fun i => coarseCoord (l + 3) b (x i)
def fineBlock (d l b : ℕ) (z : TPt d ((l + 3) / b)) : Finset (X d l) :=
  univ.filter (fun x : X d l => blockOf d l b x = z)

lemma coarseCoordNat_lt {L b v : ℕ} (hb : 1 ≤ b) (hL : b ≤ L) : coarseCoordNat L b v < L / b := by
  have hm : 1 ≤ L / b := Nat.div_pos hL hb; unfold coarseCoordNat; omega

lemma coarseCoord_val {L b : ℕ} (hb : 1 ≤ b) (hL : b ≤ L) (a : ZMod L) :
    (coarseCoord L b a).val = coarseCoordNat L b a.val := by
  have hm : 1 ≤ L / b := Nat.div_pos hL hb; have : NeZero (L / b) := ⟨by omega⟩
  exact ZMod.val_natCast_of_lt (coarseCoordNat_lt hb hL)

lemma coarseCoordNat_bounds {L b v : ℕ} (hb : 1 ≤ b) (hL : b ≤ L) (hv : v < L) :
    coarseCoordNat L b v * b ≤ v ∧
    (coarseCoordNat L b v < L / b - 1 → v < (coarseCoordNat L b v + 1) * b) ∧
    v < (coarseCoordNat L b v + 2) * b := by
  have hm : 1 ≤ L / b := Nat.div_pos hL hb
  have hL_lt : L < (L / b + 1) * b := by have := Nat.lt_div_mul_add (a := L) (b := b) (by omega); nlinarith
  unfold coarseCoordNat; by_cases hlt : v / b < L / b - 1
  · rw [min_eq_left (le_of_lt hlt)]
    have h2 : v < (v / b + 1) * b := by have := Nat.lt_div_mul_add (a := v) (b := b) (by omega); nlinarith
    exact ⟨Nat.div_mul_le_self v b, fun _ => h2, by nlinarith⟩
  · rw [min_eq_right (by omega)]
    have h1 : (L / b - 1) * b ≤ v := le_trans (Nat.mul_le_mul_right b (by omega)) (Nat.div_mul_le_self v b)
    exact ⟨h1, fun h => absurd h (lt_irrefl _), by rw [show L / b - 1 + 2 = L / b + 1 by omega]; exact hv.trans hL_lt⟩

lemma coarseCoord_fiber_card {L b : ℕ} [NeZero L] (hb : 1 ≤ b) (hL : b ≤ L) (k : ZMod (L / b)) :
    b ≤ (univ.filter (fun a : ZMod L => coarseCoord L b a = k)).card ∧
    (univ.filter (fun a : ZMod L => coarseCoord L b a = k)).card ≤ 2 * b := by
  let m := L / b; have hm : 1 ≤ m := Nat.div_pos hL hb; have : NeZero (L / b) := ⟨by omega⟩
  have hmb : m * b ≤ L := Nat.div_mul_le_self L b
  have hL_lt : L < (m + 1) * b := by
    have := Nat.lt_div_mul_add (a := L) (b := b) (by omega)
    have heq : (m + 1) * b = L / b * b + b := by dsimp only [m]; ring
    omega
  have hk_lt : k.val < m := ZMod.val_lt k
  let lo : ℕ := k.val * b; let hi : ℕ := if k.val < m - 1 then (k.val + 1) * b else L
  have hhi_le : hi ≤ L := by dsimp only [hi]; split_ifs with h; exact le_trans (Nat.mul_le_mul_right b (by omega)) hmb; exact le_rfl
  have hlo_hi : b ≤ hi - lo ∧ hi - lo ≤ 2 * b := by
    dsimp only [lo, hi]; split_ifs with h
    · have : (k.val + 1) * b = k.val * b + b := by ring
      omega
    · have hkm : k.val = m - 1 := by omega
      rw [hkm]
      have h1 : (m - 1) * b + b = m * b := by
        have h' : (m - 1 + 1) * b = m * b := by rw [Nat.sub_add_cancel hm]
        linarith
      have h2 : (m - 1) * b + 2 * b = (m + 1) * b := by
        have h' : (m - 1 + 2) * b = (m + 1) * b := by rw [show m - 1 + 2 = m + 1 by omega]
        linarith
      omega
  have hbij : univ.filter (fun a : ZMod L => coarseCoord L b a = k) = (Ico lo hi).image (fun v : ℕ => (v : ZMod L)) := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_image, mem_Ico]; constructor
    · intro ha
      have hval : coarseCoordNat L b a.val = k.val := by rw [← coarseCoord_val hb hL a, ha]
      have hbnd := coarseCoordNat_bounds hb hL (ZMod.val_lt a); rw [hval] at hbnd
      refine ⟨a.val, ⟨hbnd.1, ?_⟩, ZMod.natCast_zmod_val a⟩
      dsimp only [hi]; split_ifs with h; exact hbnd.2.1 h; exact ZMod.val_lt a
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      have hvL : v < L := lt_of_lt_of_le hv2 hhi_le
      apply ZMod.val_injective; rw [coarseCoord_val hb hL, ZMod.val_natCast_of_lt hvL]; unfold coarseCoordNat
      dsimp only [lo, hi] at hv1 hv2; split_ifs at hv2 with h
      · have hq : v / b = k.val := le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hv2))
            ((Nat.le_div_iff_mul_le (by omega)).mpr hv1)
        rw [hq, min_eq_left (by omega)]
      · have hkm : k.val = m - 1 := by omega
        rw [min_eq_right ((Nat.le_div_iff_mul_le (by omega)).mpr (hkm ▸ hv1)), hkm]
  rw [hbij, card_image_of_injOn]
  · rw [Nat.card_Ico]; exact hlo_hi
  · intro x hx y hy hxy; simp only [mem_coe, mem_Ico] at hx hy
    have := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hx.2 hhi_le), ZMod.val_natCast_of_lt (lt_of_lt_of_le hy.2 hhi_le)] at this

theorem fineBlock_card_bounds {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3) (z : TPt d ((l + 3) / b)) :
    b ^ d ≤ (fineBlock d l b z).card ∧ (fineBlock d l b z).card ≤ (2 * b) ^ d := by
  let fiber : Fin d → Finset (ZMod (l + 3)) := fun i => univ.filter (fun a => coarseCoord (l + 3) b a = z i)
  have hpi : fineBlock d l b z = Fintype.piFinset fiber := by
    ext x; simp only [fineBlock, blockOf, Fintype.mem_piFinset, mem_filter, mem_univ, true_and, fiber, funext_iff]
  rw [hpi, Fintype.card_piFinset]; constructor
  · calc b ^ d = ∏ _i : Fin d, b := by simp
      _ ≤ ∏ i : Fin d, (fiber i).card := prod_le_prod (fun i _ => (coarseCoord_fiber_card hb hL (z i)).1)
  · calc ∏ i : Fin d, (fiber i).card ≤ ∏ _i : Fin d, (2 * b) := prod_le_prod (fun i _ => (coarseCoord_fiber_card hb hL (z i)).2)
      _ = (2 * b) ^ d := by simp

private lemma zmodDist_eq_min_sub {m : ℕ} [NeZero m] (a₁ a₂ : ZMod m) (hle : a₁.val ≤ a₂.val) :
    zmodDist m (a₂ - a₁) = min (a₂.val - a₁.val) (m - (a₂.val - a₁.val)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m); have hlt2 := ZMod.val_lt a₂
  have hsub : ((a₂.val - a₁.val : ℕ) : ZMod m) = a₂ - a₁ := by rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hv1 : (a₂ - a₁).val = a₂.val - a₁.val := by rw [← hsub, ZMod.val_natCast_of_lt (by omega)]
  unfold zmodDist; by_cases heq : a₁.val = a₂.val
  · have : a₂ - a₁ = 0 := by rw [ZMod.val_injective m heq, sub_self]
    simp [this, heq]
  · have hneg : ((m - (a₂.val - a₁.val) : ℕ) : ZMod m) = -(a₂ - a₁) :=
      eq_neg_of_add_eq_zero_left (by rw [← hsub, ← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self])
    rw [hv1, ← hneg, ZMod.val_natCast_of_lt (by omega)]

lemma zmodDist_coarseCoord_adj {L b : ℕ} [NeZero L] (hb : 1 ≤ b) (hL : b ≤ L) (a : ZMod L) :
    zmodDist (L / b) (coarseCoord L b (a + 1) - coarseCoord L b a) ≤ 1 := by
  have hm : 1 ≤ L / b := Nat.div_pos hL hb; have : NeZero (L / b) := ⟨by omega⟩
  have ha_lt := ZMod.val_lt a
  by_cases hwrap : a.val + 1 < L
  · have ha1 : (a + 1).val = a.val + 1 := by
      rw [← show ((a.val + 1 : ℕ) : ZMod L) = a + 1 by push_cast; simp, ZMod.val_natCast_of_lt hwrap]
    have hstep : coarseCoordNat L b (a.val + 1) = coarseCoordNat L b a.val ∨
        coarseCoordNat L b (a.val + 1) = coarseCoordNat L b a.val + 1 := by
      unfold coarseCoordNat
      have h1 : a.val / b ≤ (a.val + 1) / b := Nat.div_le_div_right (by omega)
      have h2 : (a.val + 1) / b ≤ a.val / b + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have := Nat.lt_div_mul_add (a := a.val) (b := b) (by omega); nlinarith
      omega
    rcases hstep with heq | hsucc
    · rw [show coarseCoord L b (a + 1) = coarseCoord L b a by unfold coarseCoord; rw [ha1, heq], sub_self, zmodDist_zero]; exact Nat.zero_le 1
    · rw [show coarseCoord L b (a + 1) - coarseCoord L b a = 1 by unfold coarseCoord; rw [ha1, hsucc]; push_cast; ring]
      simpa using zmodDist_natCast_le (L / b) 1
  · have hav : a.val = L - 1 := by omega
    have ha1 : (a + 1).val = 0 := by
      have h1 : ((L : ℕ) : ZMod L) = a + 1 := by rw [show ((L : ℕ) : ZMod L) = ((a.val + 1 : ℕ) : ZMod L) by congr 1; omega]; push_cast; simp
      rw [← h1, ZMod.natCast_self, ZMod.val_zero]
    have h0 : coarseCoord L b (a + 1) = 0 := by unfold coarseCoord coarseCoordNat; rw [ha1]; simp
    have hlast : coarseCoord L b a = ((L / b - 1 : ℕ) : ZMod (L / b)) := by
      unfold coarseCoord coarseCoordNat
      have h1 : L / b * b ≤ L := Nat.div_mul_le_self L b
      have h2 : (L / b - 1) * b + b = L / b * b := by
        have h' : (L / b - 1 + 1) * b = L / b * b := by rw [Nat.sub_add_cancel hm]
        linarith
      rw [min_eq_right ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))]
    have hdiff : coarseCoord L b (a + 1) - coarseCoord L b a = 1 := by
      rw [h0, hlast, zero_sub]; symm; apply eq_neg_of_add_eq_zero_left
      rw [show (1 : ZMod (L / b)) + ((L / b - 1 : ℕ) : ZMod (L / b)) = ((1 + (L / b - 1) : ℕ) : ZMod (L / b)) by push_cast; rfl,
        show ((1 + (L / b - 1) : ℕ) : ZMod (L / b)) = ((L / b : ℕ) : ZMod (L / b)) by congr 1; omega, ZMod.natCast_self]
    rw [hdiff]; simpa using zmodDist_natCast_le (L / b) 1

theorem blockOf_adj_le_one {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3) (x : X d l) (j : Fin d) :
    torusDist d ((l + 3) / b) (blockOf d l b x) (blockOf d l b (x + eVecT d (l + 3) j)) ≤ 1 := by
  unfold torusDist; rw [Finset.sup_le_iff]; intro i _
  by_cases hij : i = j
  · subst hij; rw [← zmodDist_neg, neg_sub]
    simp only [blockOf, show (x + eVecT d (l + 3) i) i = x i + 1 by simp [eVecT]]
    exact zmodDist_coarseCoord_adj hb hL (x i)
  · simp only [blockOf, show (x + eVecT d (l + 3) j) i = x i by simp [eVecT, hij], sub_self, zmodDist_zero]
    exact Nat.zero_le 1

private lemma zmodDist_coarse_fine_1d {L b : ℕ} [NeZero L] (hb : 1 ≤ b) (hL : b ≤ L) (a₁ a₂ : ZMod L) :
    b * zmodDist (L / b) (coarseCoord L b a₁ - coarseCoord L b a₂) ≤ zmodDist L (a₁ - a₂) + 2 * b ∧
    zmodDist L (a₁ - a₂) ≤ 2 * b * (zmodDist (L / b) (coarseCoord L b a₁ - coarseCoord L b a₂) + 1) := by
  let m := L / b; have hm : 1 ≤ m := Nat.div_pos hL hb; have : NeZero (L / b) := ⟨by omega⟩
  have hmb : m * b ≤ L := Nat.div_mul_le_self L b
  have hL_lt : L < (m + 1) * b := by
    have := Nat.lt_div_mul_add (a := L) (b := b) (by omega)
    have heq : (m + 1) * b = L / b * b + b := by dsimp only [m]; ring
    omega
  suffices hord : ∀ x₁ x₂ : ZMod L, x₁.val ≤ x₂.val →
      b * zmodDist m (coarseCoord L b x₂ - coarseCoord L b x₁) ≤ zmodDist L (x₂ - x₁) + 2 * b ∧
      zmodDist L (x₂ - x₁) ≤ 2 * b * (zmodDist m (coarseCoord L b x₂ - coarseCoord L b x₁) + 1) by
    rcases le_total a₁.val a₂.val with h | h
    · have := hord a₁ a₂ h; rwa [← zmodDist_neg m, neg_sub, ← zmodDist_neg L, neg_sub] at this
    · exact hord a₂ a₁ h
  intro x₁ x₂ hle
  let k₁ := coarseCoordNat L b x₁.val; let k₂ := coarseCoordNat L b x₂.val
  have hk1_eq : (coarseCoord L b x₁).val = k₁ := coarseCoord_val hb hL x₁
  have hk2_eq : (coarseCoord L b x₂).val = k₂ := coarseCoord_val hb hL x₂
  have hk_le : k₁ ≤ k₂ := min_le_min_right _ (Nat.div_le_div_right hle)
  have hk2_lt : k₂ < m := coarseCoordNat_lt hb hL
  have hb1 := coarseCoordNat_bounds hb hL (ZMod.val_lt x₁); have hb2 := coarseCoordNat_bounds hb hL (ZMod.val_lt x₂)
  change k₁ * b ≤ x₁.val ∧ _ ∧ x₁.val < (k₁ + 2) * b at hb1
  change k₂ * b ≤ x₂.val ∧ _ ∧ x₂.val < (k₂ + 2) * b at hb2
  rw [zmodDist_eq_min_sub x₁ x₂ hle, zmodDist_eq_min_sub (coarseCoord L b x₁) (coarseCoord L b x₂)
      (by rw [hk1_eq, hk2_eq]; exact hk_le), hk1_eq, hk2_eq]
  have hleL : x₂.val - x₁.val ≤ L := by have := ZMod.val_lt x₂; omega
  constructor
  · by_cases hdir : x₂.val - x₁.val ≤ L - (x₂.val - x₁.val)
    · rw [min_eq_left hdir]; refine (Nat.mul_le_mul_left b (min_le_left _ _)).trans ?_
      have hx1 : x₁.val < (k₁ + 2) * b := hb1.2.2; have hx2 : k₂ * b ≤ x₂.val := hb2.1
      zify [hle, hk_le] at hx1 hx2 ⊢; nlinarith
    · rw [min_eq_right (le_of_not_ge hdir)]; refine (Nat.mul_le_mul_left b (min_le_right _ _)).trans ?_
      have hx1 : k₁ * b ≤ x₁.val := hb1.1; have hx2 : x₂.val < (k₂ + 2) * b := hb2.2.2
      have hmb' : (L / b) * b ≤ L := hmb
      have hkm : k₂ - k₁ ≤ L / b := by omega
      zify [hle, hleL, hk_le, hkm] at hx1 hx2 hmb' ⊢; nlinarith
  · by_cases hkc : k₂ - k₁ ≤ m - (k₂ - k₁)
    · rw [min_eq_left hkc]; refine (min_le_left _ _).trans ?_
      have hx1 : k₁ * b ≤ x₁.val := hb1.1; have hx2 : x₂.val < (k₂ + 2) * b := hb2.2.2
      zify [hle, hk_le] at hx1 hx2 ⊢; nlinarith
    · rw [min_eq_right (le_of_not_ge hkc)]; refine (min_le_right _ _).trans ?_
      have hx1 : x₁.val < (k₁ + 2) * b := hb1.2.2; have hx2 : k₂ * b ≤ x₂.val := hb2.1
      have hq1 : 1 ≤ m - (k₂ - k₁) := by omega
      zify [hle, hleL, hk_le, show k₂ - k₁ ≤ m by omega] at hx1 hx2 hL_lt hq1 ⊢; nlinarith

theorem coarse_dist_le_fine_dist {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3) (x₁ x₂ : X d l) :
    b * torusDist d ((l + 3) / b) (blockOf d l b x₁) (blockOf d l b x₂) ≤
      torusDist d (l + 3) x₁ x₂ + 2 * b := by
  by_cases hd0 : d = 0
  · subst hd0; simp [torusDist]
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin d)) ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, mem_univ _⟩
      (fun j => zmodDist ((l + 3) / b) (blockOf d l b x₁ j - blockOf d l b x₂ j))
    change b * univ.sup (fun j => zmodDist ((l + 3) / b) (blockOf d l b x₁ j - blockOf d l b x₂ j)) ≤ _
    rw [hi]
    exact le_trans (zmodDist_coarse_fine_1d hb hL (x₁ i) (x₂ i)).1
      (Nat.add_le_add_right (le_sup (f := fun j => zmodDist (l + 3) (x₁ j - x₂ j)) (mem_univ i)) (2 * b))

theorem fine_dist_le_coarse_dist {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3) (x₁ x₂ : X d l) :
    torusDist d (l + 3) x₁ x₂ ≤
      2 * b * (torusDist d ((l + 3) / b) (blockOf d l b x₁) (blockOf d l b x₂) + 1) := by
  unfold torusDist; rw [Finset.sup_le_iff]; intro i _
  exact le_trans (zmodDist_coarse_fine_1d hb hL (x₁ i) (x₂ i)).2
    (Nat.mul_le_mul_left (2 * b) (Nat.add_le_add_right
      (le_sup (f := fun j => zmodDist ((l + 3) / b) (blockOf d l b x₁ j - blockOf d l b x₂ j)) (mem_univ i)) 1))

/-! ## Section 2: Centered Integer Lift -/

def liftZMod (m : ℕ) (a : ZMod m) : ℤ := if a.val ≤ (-a).val then (a.val : ℤ) else -((-a).val : ℤ)
lemma liftZMod_cast (m : ℕ) [NeZero m] (a : ZMod m) : (liftZMod m a : ZMod m) = a := by unfold liftZMod; split_ifs <;> simp
lemma liftZMod_natAbs (m : ℕ) (a : ZMod m) : (liftZMod m a).natAbs = zmodDist m a := by
  unfold liftZMod zmodDist; split_ifs with h
  · rw [Int.natAbs_natCast, min_eq_left h]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge h)]

lemma zmodDist_intCast_eq {m : ℕ} [NeZero m] {k : ℤ} (hk : 2 * k.natAbs ≤ m) :
    zmodDist m (k : ZMod m) = k.natAbs := by
  suffices hnn : ∀ n : ℕ, 2 * n ≤ m → zmodDist m (n : ZMod m) = n by
    by_cases h0 : 0 ≤ k
    · rw [← Int.toNat_of_nonneg h0, Int.cast_natCast, Int.natAbs_natCast]; exact hnn k.toNat (by omega)
    · rw [← zmodDist_neg, ← Int.cast_neg, ← Int.natAbs_neg, ← Int.toNat_of_nonneg (show 0 ≤ -k by omega),
        Int.cast_natCast, Int.natAbs_natCast]; exact hnn (-k).toNat (by omega)
  intro n hn; by_cases hn0 : n = 0
  · subst hn0; simp [zmodDist_zero]
  · have hv1 : ((n : ℕ) : ZMod m).val = n := ZMod.val_natCast_of_lt (by omega)
    have hneg : ((m - n : ℕ) : ZMod m) = -(n : ZMod m) :=
      eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self])
    unfold zmodDist; rw [hv1, ← hneg, ZMod.val_natCast_of_lt (by omega), min_eq_left (by omega)]

lemma liftZMod_intCast_eq {m : ℕ} [NeZero m] {k : ℤ} (hk : 2 * k.natAbs < m) :
    liftZMod m (k : ZMod m) = k := by
  by_cases h0 : k = 0
  · subst h0; simp [liftZMod]
  · by_cases hpos : 0 < k
    · set n := k.toNat; have hkn : k = (n : ℤ) := (Int.toNat_of_nonneg (le_of_lt hpos)).symm
      rw [hkn, Int.cast_natCast]
      have hneg : ((m - n : ℕ) : ZMod m) = -(n : ZMod m) :=
        eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self])
      unfold liftZMod; rw [ZMod.val_natCast_of_lt (by omega), ← hneg, ZMod.val_natCast_of_lt (by omega)]; simp only [show n ≤ m - n by omega, ↓reduceIte]
    · set n := (-k).toNat; have hkn : k = -(n : ℤ) := by omega
      rw [hkn, Int.cast_neg, Int.cast_natCast]
      have hneg : ((m - n : ℕ) : ZMod m) = -(n : ZMod m) :=
        eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self])
      unfold liftZMod; rw [neg_neg, ZMod.val_natCast_of_lt (by omega), ← hneg, ZMod.val_natCast_of_lt (by omega)]; simp only [show ¬ m - n ≤ n by omega, ↓reduceIte]

def liftFrom (d m : ℕ) (z₀ v : TPt d m) : TreeSparsity.ZPt d := fun i => liftZMod m (v i - z₀ i)
def projFrom (d m : ℕ) (z₀ : TPt d m) (x : TreeSparsity.ZPt d) : TPt d m := fun i => z₀ i + (x i : ZMod m)

lemma projFrom_liftFrom (d m : ℕ) [NeZero m] (z₀ v : TPt d m) : projFrom d m z₀ (liftFrom d m z₀ v) = v := by
  funext i; simp [projFrom, liftFrom, liftZMod_cast]

lemma liftFrom_self (d m : ℕ) (z₀ : TPt d m) : liftFrom d m z₀ z₀ = 0 := by funext i; simp [liftFrom, liftZMod]

lemma linfDist_zero_liftFrom (d m : ℕ) (z₀ v : TPt d m) :
    TreeSparsity.linfDist 0 (liftFrom d m z₀ v) = torusDist d m z₀ v := by
  unfold TreeSparsity.linfDist torusDist liftFrom; congr 1; funext i
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg, liftZMod_natAbs]; rw [← zmodDist_neg, neg_sub]

lemma liftFrom_projFrom {d m : ℕ} [NeZero m] (z₀ : TPt d m) (x : TreeSparsity.ZPt d)
    (hx : 2 * TreeSparsity.linfDist 0 x < m) : liftFrom d m z₀ (projFrom d m z₀ x) = x := by
  funext i; simp only [liftFrom, projFrom, add_sub_cancel_left]
  have hi : (x i).natAbs ≤ TreeSparsity.linfDist 0 x := by
    simpa [TreeSparsity.linfDist] using le_sup (f := fun j : Fin d => ((0 : TreeSparsity.ZPt d) j - x j).natAbs) (mem_univ i)
  exact liftZMod_intCast_eq (by omega)

lemma linfDist_liftFrom_eq {d m : ℕ} [NeZero m] (z₀ u v : TPt d m)
    (hu : torusDist d m z₀ u ≤ m / 4) (hv : torusDist d m z₀ v ≤ m / 4) :
    TreeSparsity.linfDist (liftFrom d m z₀ u) (liftFrom d m z₀ v) = torusDist d m u v := by
  unfold TreeSparsity.linfDist torusDist; congr 1; funext i
  have h1 : (liftFrom d m z₀ u i).natAbs ≤ m / 4 := by
    rw [liftFrom, liftZMod_natAbs, ← zmodDist_neg, neg_sub]; exact le_trans (le_sup (f := fun j => zmodDist m (z₀ j - u j)) (mem_univ i)) hu
  have h2 : (liftFrom d m z₀ v i).natAbs ≤ m / 4 := by
    rw [liftFrom, liftZMod_natAbs, ← zmodDist_neg, neg_sub]; exact le_trans (le_sup (f := fun j => zmodDist m (z₀ j - v j)) (mem_univ i)) hv
  have hdiff : 2 * (liftFrom d m z₀ u i - liftFrom d m z₀ v i).natAbs ≤ m := by have := Int.natAbs_sub_le (liftFrom d m z₀ u i) (liftFrom d m z₀ v i); omega
  rw [← show ((liftFrom d m z₀ u i - liftFrom d m z₀ v i : ℤ) : ZMod m) = u i - v i by simp only [Int.cast_sub, liftFrom, liftZMod_cast]; ring, zmodDist_intCast_eq hdiff]

lemma torusDist_projFrom_eq {d m : ℕ} [NeZero m] (z₀ : TPt d m) (x y : TreeSparsity.ZPt d)
    (hx : TreeSparsity.linfDist 0 x ≤ m / 4) (hy : TreeSparsity.linfDist 0 y ≤ m / 4) :
    torusDist d m (projFrom d m z₀ x) (projFrom d m z₀ y) = TreeSparsity.linfDist x y := by
  unfold TreeSparsity.linfDist torusDist; congr 1; funext i
  have h1 : (x i).natAbs ≤ m / 4 := le_trans (by simpa [TreeSparsity.linfDist] using le_sup (f := fun j : Fin d => ((0 : TreeSparsity.ZPt d) j - x j).natAbs) (mem_univ i)) hx
  have h2 : (y i).natAbs ≤ m / 4 := le_trans (by simpa [TreeSparsity.linfDist] using le_sup (f := fun j : Fin d => ((0 : TreeSparsity.ZPt d) j - y j).natAbs) (mem_univ i)) hy
  have hdiff : 2 * (x i - y i).natAbs ≤ m := by have := Int.natAbs_sub_le (x i) (y i); omega
  rw [show projFrom d m z₀ x i - projFrom d m z₀ y i = ((x i - y i : ℤ) : ZMod m) by simp only [projFrom, Int.cast_sub]; ring, zmodDist_intCast_eq hdiff]

lemma liftFrom_shift {d m : ℕ} [NeZero m] (z₀ z₁ v : TPt d m)
    (hz : torusDist d m z₀ z₁ ≤ m / 8) (hv : torusDist d m z₁ v ≤ m / 8) (hm : 8 ≤ m) :
    liftFrom d m z₀ v = liftFrom d m z₁ v + liftFrom d m z₀ z₁ := by
  funext i; simp only [Pi.add_apply, liftFrom]
  have h1 : (liftZMod m (z₁ i - z₀ i)).natAbs ≤ m / 8 := by
    rw [liftZMod_natAbs, ← zmodDist_neg, neg_sub]; exact le_trans (le_sup (f := fun j => zmodDist m (z₀ j - z₁ j)) (mem_univ i)) hz
  have h2 : (liftZMod m (v i - z₁ i)).natAbs ≤ m / 8 := by
    rw [liftZMod_natAbs, ← zmodDist_neg, neg_sub]; exact le_trans (le_sup (f := fun j => zmodDist m (z₁ j - v j)) (mem_univ i)) hv
  have hsum : 2 * (liftZMod m (v i - z₁ i) + liftZMod m (z₁ i - z₀ i)).natAbs < m := by
    have := Int.natAbs_add_le (liftZMod m (v i - z₁ i)) (liftZMod m (z₁ i - z₀ i)); omega
  rw [← show ((liftZMod m (v i - z₁ i) + liftZMod m (z₁ i - z₀ i) : ℤ) : ZMod m) = v i - z₀ i by simp only [Int.cast_add, liftZMod_cast]; ring,
    liftZMod_intCast_eq hsum]

lemma projFrom_add_liftFrom {d m : ℕ} [NeZero m] (z₀ z₁ : TPt d m) (x : TreeSparsity.ZPt d) :
    projFrom d m z₀ (x + liftFrom d m z₀ z₁) = projFrom d m z₁ x := by
  funext i; simp only [projFrom, Pi.add_apply, Int.cast_add, liftFrom, liftZMod_cast]; ring

/-! ## Section 3: Generic Torus Step-`R` Components and Diameter -/

def torusStepAdj (d m R : ℕ) (S : Finset (TPt d m)) (u v : TPt d m) : Prop := u ∈ S ∧ v ∈ S ∧ torusDist d m u v ≤ R
def torusStepRel (d m R : ℕ) (S : Finset (TPt d m)) : TPt d m → TPt d m → Prop := Relation.EqvGen (torusStepAdj d m R S)

open Classical in
noncomputable def torusStepComp (d m R : ℕ) (S : Finset (TPt d m)) (x : TPt d m) : Finset (TPt d m) :=
  S.filter (fun y => torusStepRel d m R S x y)

def diamTorus (d m : ℕ) (S : Finset (TPt d m)) : ℕ := S.sup (fun x => S.sup (fun y => torusDist d m x y))

lemma torusDist_le_diamTorus {d m : ℕ} {S : Finset (TPt d m)} {x y : TPt d m} (hx : x ∈ S) (hy : y ∈ S) :
    torusDist d m x y ≤ diamTorus d m S :=
  le_trans (le_sup (f := fun w => torusDist d m x w) hy) (le_sup (f := fun u => S.sup (fun w => torusDist d m u w)) hx)

lemma exists_diamTorus_pair {d m : ℕ} {S : Finset (TPt d m)} (hS : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, torusDist d m x y = diamTorus d m S := by
  obtain ⟨x, hx, hxe⟩ := exists_mem_eq_sup S hS (fun u => S.sup (fun w => torusDist d m u w))
  obtain ⟨y, hy, hye⟩ := exists_mem_eq_sup S hS (fun w => torusDist d m x w)
  exact ⟨x, hx, y, hy, by rw [← hye, ← hxe]; rfl⟩

open Classical in
lemma mem_torusStepComp_iff {d m R : ℕ} {S : Finset (TPt d m)} {x y : TPt d m} :
    y ∈ torusStepComp d m R S x ↔ y ∈ S ∧ torusStepRel d m R S x y := by
  unfold torusStepComp; exact mem_filter

lemma mem_torusStepComp_self {d m R : ℕ} {S : Finset (TPt d m)} {x : TPt d m} (hx : x ∈ S) :
    x ∈ torusStepComp d m R S x := mem_torusStepComp_iff.mpr ⟨hx, Relation.EqvGen.refl x⟩

lemma torusStepComp_subset {d m R : ℕ} (S : Finset (TPt d m)) (x : TPt d m) : torusStepComp d m R S x ⊆ S :=
  fun _ hy => (mem_torusStepComp_iff.mp hy).1

lemma torusStepComp_eq_or_disjoint {d m R : ℕ} (S : Finset (TPt d m)) (x y : TPt d m) :
    torusStepComp d m R S x = torusStepComp d m R S y ∨ Disjoint (torusStepComp d m R S x) (torusStepComp d m R S y) := by
  by_cases h : torusStepRel d m R S x y
  · left; ext z; simp only [mem_torusStepComp_iff]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hxz⟩,
      fun ⟨hz, hyz⟩ => ⟨hz, Relation.EqvGen.trans _ _ _ h hyz⟩⟩
  · right; rw [disjoint_left]; intro z hzx hzy
    exact h (Relation.EqvGen.trans _ _ _ (mem_torusStepComp_iff.mp hzx).2 (Relation.EqvGen.symm _ _ (mem_torusStepComp_iff.mp hzy).2))

lemma torusStepComp_eq_of_mem {d m R : ℕ} {S : Finset (TPt d m)} {x y : TPt d m} (hy : y ∈ torusStepComp d m R S x) :
    torusStepComp d m R S y = torusStepComp d m R S x := by
  rcases torusStepComp_eq_or_disjoint S y x with h | hd
  · exact h
  · exact absurd hy (disjoint_left.mp hd (mem_torusStepComp_self (torusStepComp_subset S x hy)))

lemma torusStepComp_sep {d m R : ℕ} {S : Finset (TPt d m)} {x y u v : TPt d m}
    (hdisj : Disjoint (torusStepComp d m R S x) (torusStepComp d m R S y))
    (hu : u ∈ torusStepComp d m R S x) (hv : v ∈ torusStepComp d m R S y) : R + 1 ≤ torusDist d m u v := by
  by_contra hlt; have hu' := mem_torusStepComp_iff.mp hu; have hv' := mem_torusStepComp_iff.mp hv
  exact disjoint_left.mp hdisj (mem_torusStepComp_iff.mpr ⟨hv'.1, Relation.EqvGen.trans _ _ _ hu'.2
    (Relation.EqvGen.rel u v ⟨hu'.1, hv'.1, by omega⟩)⟩) hv

lemma torusStepRel_mono {d m R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {S : Finset (TPt d m)} {x y : TPt d m}
    (h : torusStepRel d m R₁ S x y) : torusStepRel d m R₂ S x y := by
  induction h with
  | rel u v huv => exact Relation.EqvGen.rel u v ⟨huv.1, huv.2.1, huv.2.2.trans hR⟩
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm u v ih
  | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans u v w ih1 ih2

lemma torusStepComp_mono {d m R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (S : Finset (TPt d m)) (x : TPt d m) :
    torusStepComp d m R₁ S x ⊆ torusStepComp d m R₂ S x := fun _ hy =>
  mem_torusStepComp_iff.mpr ⟨(mem_torusStepComp_iff.mp hy).1, torusStepRel_mono hR (mem_torusStepComp_iff.mp hy).2⟩

def IsTorusStepPath (d m R : ℕ) (S : Finset (TPt d m)) : List (TPt d m) → Prop
  | [] => False
  | [x] => x ∈ S
  | u :: v :: rest => u ∈ S ∧ torusDist d m u v ≤ R ∧ IsTorusStepPath d m R S (v :: rest)

lemma isTorusStepPath_mem {d m R : ℕ} {S : Finset (TPt d m)} {L : List (TPt d m)} (h : IsTorusStepPath d m R S L) :
    ∀ u ∈ L, u ∈ S := by
  induction L with
  | nil => simp [IsTorusStepPath] at h
  | cons a rest ih =>
    cases rest with
    | nil => intro u hu; simp at hu; subst hu; exact h
    | cons b bs => intro u hu; rcases List.mem_cons.mp hu with rfl | hr; exact h.1; exact ih h.2.2 u hr

private lemma isTorusStepPath_append {d m R : ℕ} {S : Finset (TPt d m)} {L₁ L₂ : List (TPt d m)} {u v w : TPt d m}
    (h1 : IsTorusStepPath d m R S L₁) (hh1 : L₁.head? = some u) (hl1 : L₁.getLast? = some v)
    (h2 : IsTorusStepPath d m R S L₂) (hh2 : L₂.head? = some v) (hl2 : L₂.getLast? = some w) :
    IsTorusStepPath d m R S (L₁ ++ L₂.tail) ∧ (L₁ ++ L₂.tail).head? = some u ∧ (L₁ ++ L₂.tail).getLast? = some w := by
  induction L₁ generalizing u with
  | nil => simp [IsTorusStepPath] at h1
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh1; subst hh1
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl1; subst hl1
      cases L₂ with | nil => simp [IsTorusStepPath] at h2 | cons b bs => simp only [List.head?_cons, Option.some.injEq] at hh2; subst hh2; exact ⟨h2, rfl, hl2⟩
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_cons_of_ne_nil hne] at hl1
      obtain ⟨hp, _, hlt⟩ := ih h1.2.2 rfl hl1
      refine ⟨⟨h1.1, h1.2.1, hp⟩, rfl, ?_⟩
      change (a :: ((b :: bs) ++ L₂.tail)).getLast? = some w
      rw [List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_left_ne_nil hne _)]; exact hlt

private lemma isTorusStepPath_reverse {d m R : ℕ} {S : Finset (TPt d m)} {L : List (TPt d m)} {u v : TPt d m}
    (h : IsTorusStepPath d m R S L) (hh : L.head? = some u) (hl : L.getLast? = some v) :
    IsTorusStepPath d m R S L.reverse ∧ L.reverse.head? = some v ∧ L.reverse.getLast? = some u := by
  induction L generalizing u with
  | nil => simp [IsTorusStepPath] at h
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases rest with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact ⟨h, rfl, rfl⟩
    | cons b bs =>
      rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hl
      obtain ⟨hp, hhd, hlt⟩ := ih h.2.2 rfl hl
      have hpair : IsTorusStepPath d m R S [b, a] := ⟨isTorusStepPath_mem h.2.2 b List.mem_cons_self, by rw [torusDist_comm]; exact h.2.1, h.1⟩
      simpa [List.reverse_cons] using isTorusStepPath_append hp hhd hlt hpair rfl rfl

lemma exists_torusStepPath_of_rel {d m R : ℕ} {S : Finset (TPt d m)} {x y : TPt d m}
    (hx : x ∈ S) (hrel : torusStepRel d m R S x y) :
    ∃ L : List (TPt d m), IsTorusStepPath d m R S L ∧ L.head? = some x ∧ L.getLast? = some y := by
  induction hrel with
  | rel u v huv => exact ⟨[u, v], ⟨huv.1, huv.2.2, huv.2.1⟩, rfl, rfl⟩
  | refl u => exact ⟨[u], hx, rfl, rfl⟩
  | symm u v huv ih =>
    have hmem : ∀ a b, torusStepRel d m R S a b → (a ∈ S ↔ b ∈ S) := by
      intro a b hab; induction hab with
      | rel p q hpq => exact ⟨fun _ => hpq.2.1, fun _ => hpq.1⟩
      | refl _ => exact Iff.rfl | symm _ _ _ ih' => exact ih'.symm | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    obtain ⟨L, hp, hh, hl⟩ := ih ((hmem u v huv).mpr hx)
    exact ⟨L.reverse, isTorusStepPath_reverse hp hh hl⟩
  | trans u v w _ _ ih1 ih2 =>
    obtain ⟨L₁, hp1, hh1, hl1⟩ := ih1 hx
    obtain ⟨L₂, hp2, hh2, hl2⟩ := ih2 (isTorusStepPath_mem hp1 v (List.mem_of_getLast? hl1))
    exact ⟨L₁ ++ L₂.tail, isTorusStepPath_append hp1 hh1 hl1 hp2 hh2 hl2⟩

private lemma truncate_torusStepPath {d m R : ℕ} [NeZero m] {S : Finset (TPt d m)} {z₀ : TPt d m} {s : ℕ} {L : List (TPt d m)}
    (hp : IsTorusStepPath d m R S L) (hh : L.head? = some z₀) (hreach : ∃ v ∈ L, s ≤ torusDist d m z₀ v) :
    ∃ L' : List (TPt d m), IsTorusStepPath d m R S L' ∧ L'.head? = some z₀ ∧
      (∃ v ∈ L', s ≤ torusDist d m z₀ v) ∧ (∀ v ∈ L', torusDist d m z₀ v < s + R + 1) := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < L.length, s ≤ torusDist d m z₀ (L[i]'hi) := by
    rcases hreach with ⟨v, hv, hvs⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact ⟨i, hi, hvs⟩
  let i₀ := Nat.find hex; obtain ⟨hi₀_lt, hi₀_ge⟩ := Nat.find_spec hex
  have hlt_prev : ∀ j < i₀, ∀ hj : j < L.length, torusDist d m z₀ (L[j]'hj) < s := fun j hj hj_lt => by
    by_contra hge; exact Nat.find_min hex hj ⟨hj_lt, not_lt.mp hge⟩
  let L' := L.take (i₀ + 1)
  have hL'_len : L'.length = i₀ + 1 := by simp [L', Nat.min_eq_left (by omega : i₀ + 1 ≤ L.length)]
  have hstep_get : ∀ (M : List (TPt d m)), IsTorusStepPath d m R S M →
      ∀ (k : ℕ) (hk : k + 1 < M.length), torusDist d m (M[k]'(by omega)) (M[k + 1]'hk) ≤ R := by
    intro M hM; induction M with
    | nil => intro k hk; simp at hk
    | cons a rest ih => cases rest with | nil => intro k hk; simp at hk | cons b bs => intro k hk; cases k with | zero => exact hM.2.1 | succ k' => exact ih hM.2.2 k' (by simpa using hk)
  have htake_path : ∀ (M : List (TPt d m)) (n : ℕ), IsTorusStepPath d m R S M → 1 ≤ n → IsTorusStepPath d m R S (M.take n) := by
    intro M n hM hn; induction M generalizing n with
    | nil => simp [IsTorusStepPath] at hM
    | cons a rest ih => cases n with
      | zero => omega
      | succ n' => cases n' with
        | zero => simp only [List.take_succ_cons, List.take_zero]; exact isTorusStepPath_mem hM a List.mem_cons_self
        | succ n'' => cases rest with | nil => simpa using hM | cons b bs => simp only [List.take_succ_cons]; exact ⟨hM.1, hM.2.1, ih (n'' + 1) hM.2.2 (by omega)⟩
  refine ⟨L', htake_path L (i₀ + 1) hp (by omega), by cases L with | nil => simp at hi₀_lt | cons a as => simpa [L'] using hh,
    ⟨L[i₀]'hi₀_lt, List.mem_iff_getElem.mpr ⟨i₀, by rw [hL'_len]; omega, by simp [L']⟩, hi₀_ge⟩, ?_⟩
  intro v hv; obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hv; rw [hL'_len] at hj_lt
  rw [show L'[j]'(by rw [hL'_len]; exact hj_lt) = L[j]'(by omega) by simp [L']]
  by_cases hji : j < i₀
  · have := hlt_prev j hji (by omega); omega
  · have hjeq : j = i₀ := by omega
    subst hjeq; by_cases hi0 : i₀ = 0
    · have h0eq : L[i₀]'hi₀_lt = z₀ := by cases L with | nil => simp at hi₀_lt | cons a as => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; simp [hi0]
      rw [h0eq, torusDist_self]; omega
    · have hprev := hlt_prev (i₀ - 1) (by omega) (by omega)
      have hst := hstep_get L hp (i₀ - 1) (by omega)
      have htri := torusDist_triangle d m z₀ (L[i₀ - 1]'(by omega)) (L[i₀ - 1 + 1]'(by omega))
      rw [show L[i₀]'hi₀_lt = L[i₀ - 1 + 1]'(by omega) by congr 1; omega]; omega

/-! ## Section 4: Type-1 & Type-2 Dirty Blocks and Step-24 Cluster Tail (eq (b)) -/

def isDirtyType1 (d l b : ℕ) (B_u : Finset (X d l)) (z : TPt d ((l + 3) / b)) : Prop :=
  ∃ y : X d l, (∃ x ∈ fineBlock d l b z, torusDist d (l + 3) x y ≤ 2 * LatticeNash.M_star d) ∧
    2 * d ≤ (univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d ∧ v ∈ B_u)).card

def edgeApplies (d l : ℕ) (idx : Fin (d * V d l)) (u v : X d l) : Prop :=
  let e := edgeEnum d l idx
  (u = e.1 ∧ v = e.1 + eVecT d (l + 3) e.2) ∨ (v = e.1 ∧ u = e.1 + eVecT d (l + 3) e.2)

def circSlice (N : ℕ) (dir : Bool) (u s : Fin N) : Fin N :=
  if dir then ⟨(u.val + s.val) % N, Nat.mod_lt _ (by have := u.isLt; omega)⟩
  else ⟨(u.val + N - 1 - s.val) % N, Nat.mod_lt _ (by have := u.isLt; omega)⟩

def type2WalkFrom (d l N b : ℕ) (ω : SwitchCfg d l N) (u : Fin N) (dir : Bool) (x : X d l) : Prop :=
  ∃ (v : Fin (b + 1) → X d l) (s : Fin b → Fin N) (e : Fin b → Fin (d * V d l)),
    v 0 = x ∧ Monotone s ∧ Function.Injective (fun k : Fin b => (s k, e k)) ∧
    ∀ k : Fin b, ω (circSlice N dir u (s k)) (e k) = true ∧ edgeApplies d l (e k) (v k.castSucc) (v k.succ)

def isDirtyType2 (d l N b : ℕ) (ω : SwitchCfg d l N) (u : Fin N) (z : TPt d ((l + 3) / b)) : Prop :=
  ∃ (dir : Bool) (x : X d l), x ∈ fineBlock d l b z ∧ type2WalkFrom d l N b ω u dir x

def isDirtyBlock (d l N b : ℕ) (ω : SwitchCfg d l N) (u : Fin N) (B_u : Finset (X d l))
    (z : TPt d ((l + 3) / b)) : Prop :=
  isDirtyType1 d l b B_u z ∨ isDirtyType2 d l N b ω u z

open Classical in
noncomputable def dirtySet (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (ω : SwitchCfg d l N) (u : Fin N) (B_u : Finset (X d l)) : Finset (TPt d ((l + 3) / b)) :=
  univ.filter (fun z => isDirtyBlock d l N b ω u B_u z)

lemma mem_dirtySet_iff {d l N b : ℕ} [NeZero ((l + 3) / b)]
    {ω : SwitchCfg d l N} {u : Fin N} {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)} :
    z ∈ dirtySet d l N b ω u B_u ↔ isDirtyBlock d l N b ω u B_u z := by
  unfold dirtySet; simp

def h0_coarse : ℕ := 1024
def btree_coarse : ℕ := 2 ^ 20
noncomputable def alpha_coarse : ℝ := 1 / 20

noncomputable def q_target (d : ℕ) : ℝ :=
  (Real.exp (-1) / (2 * TreeSparsity.treeCountBase d h0_coarse btree_coarse)) ^ 2

lemma q_target_pos (d : ℕ) : 0 < q_target d := by unfold q_target TreeSparsity.treeCountBase h0_coarse btree_coarse; positivity

def witnessCountCoeff (d : ℕ) : ℕ :=
  2 ^ d * (4 * LatticeNash.M_star d + 1) ^ d * ((2 * LatticeNash.M_star d + 1) ^ d) ^ (2 * d)

lemma witnessCountCoeff_pos (d : ℕ) : 0 < witnessCountCoeff d := by unfold witnessCountCoeff; positivity

noncomputable def p0_coarse (d b : ℕ) : ℝ :=
  (q_target d / (witnessCountCoeff d : ℝ)) ^ ((1 : ℝ) / (2 * (d : ℝ))) / Real.sqrt (b : ℝ)

lemma p0_coarse_pos {d b : ℕ} (hb : 1 ≤ b) : 0 < p0_coarse d b :=
  div_pos (Real.rpow_pos_of_pos (div_pos (q_target_pos d) (Nat.cast_pos.mpr (witnessCountCoeff_pos d))) _)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb))

noncomputable def b0_coarse (d : ℕ) (β : ℝ) : ℕ :=
  max (max 4 (6 * LatticeNash.M_star d))
    (max (24 * d * Nat.ceil β) (4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4))

noncomputable def C_b (_d : ℕ) : ℝ := Real.exp (((h0_coarse * btree_coarse : ℕ) : ℝ) ^ (-alpha_coarse) * (h0_coarse : ℝ) ^ alpha_coarse)
noncomputable def c_b (_d : ℕ) : ℝ := ((h0_coarse * btree_coarse : ℕ) : ℝ) ^ (-alpha_coarse)
noncomputable def γ_b (_d : ℕ) : ℝ := alpha_coarse
lemma C_b_pos (d : ℕ) : 0 < C_b d := Real.exp_pos _
lemma c_b_pos (d : ℕ) : 0 < c_b d := by unfold c_b h0_coarse btree_coarse; exact Real.rpow_pos_of_pos (by norm_num) _
lemma γ_b_pos (d : ℕ) : 0 < γ_b d := by unfold γ_b alpha_coarse; norm_num

private lemma bernWeight_indep_two {d l N : ℕ} (p : ℝ) (E₁ E₂ : Finset (Fin (d * V d l))) (hdisj : Disjoint E₁ E₂)
    (A₁ A₂ : SwitchCfg d l N → Prop) [DecidablePred A₁] [DecidablePred A₂]
    (hA₁ : ∀ ω₁ ω₂, (∀ s, ∀ e ∈ E₁, ω₁ s e = ω₂ s e) → (A₁ ω₁ ↔ A₁ ω₂))
    (hA₂ : ∀ ω₁ ω₂, (∀ s, ∀ e ∈ E₂, ω₁ s e = ω₂ s e) → (A₂ ω₁ ↔ A₂ ω₂)) :
    (∑ ω ∈ univ.filter (fun ω => A₁ ω ∧ A₂ ω), bernWeight d l N p ω) =
    (∑ ω ∈ univ.filter A₁, bernWeight d l N p ω) * (∑ ω ∈ univ.filter A₂, bernWeight d l N p ω) := by
  classical
  let K := d * V d l; let T₁ := Fin N → {e : Fin K // e ∈ E₁} → Bool; let T₂ := Fin N → {e : Fin K // e ∉ E₁} → Bool
  let eqv : SwitchCfg d l N ≃ T₁ × T₂ :=
    { toFun := fun ω => (fun s e => ω s e.1, fun s e => ω s e.1)
      invFun := fun q s e => if h : e ∈ E₁ then q.1 s ⟨e, h⟩ else q.2 s ⟨e, h⟩
      left_inv := fun ω => by funext s e; by_cases h : e ∈ E₁ <;> simp [h]
      right_inv := fun q => by ext s e <;> simp [e.2] }
  let w₁ : T₁ → ℝ := fun τ => ∏ s : Fin N, ∏ e : {e : Fin K // e ∈ E₁}, if τ s e then p else 1 - p
  let w₂ : T₂ → ℝ := fun τ => ∏ s : Fin N, ∏ e : {e : Fin K // e ∉ E₁}, if τ s e then p else 1 - p
  have hw_split : ∀ q : T₁ × T₂, bernWeight d l N p (eqv.symm q) = w₁ q.1 * w₂ q.2 := fun q => by
    unfold bernWeight w₁ w₂; rw [← prod_mul_distrib]; apply prod_congr rfl; intro s _
    rw [← prod_filter_mul_prod_filter_not univ (fun e : Fin K => e ∈ E₁)]; congr 1
    · exact (prod_nbij (fun e => e.1) (fun e _ => mem_filter.mpr ⟨mem_univ _, e.2⟩) (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (mem_filter.mp he).2⟩, mem_coe.mpr (mem_univ _), rfl⟩) (fun e _ => by simp [eqv, e.2])).symm
    · exact (prod_nbij (fun e => e.1) (fun e _ => mem_filter.mpr ⟨mem_univ _, e.2⟩) (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (mem_filter.mp he).2⟩, mem_coe.mpr (mem_univ _), rfl⟩) (fun e _ => by simp [eqv, e.2])).symm
  have hw₁_sum : ∑ τ : T₁, w₁ τ = 1 := by
    unfold w₁; rw [← Fintype.prod_sum (fun (_ : Fin N) (row : {e : Fin K // e ∈ E₁} → Bool) => ∏ e, if row e then p else 1 - p)]
    exact prod_eq_one (fun _ _ => by rw [← Fintype.prod_sum (fun (_ : {e : Fin K // e ∈ E₁}) (b : Bool) => if b then p else 1 - p)]; exact prod_eq_one (fun _ _ => by simp))
  have hw₂_sum : ∑ τ : T₂, w₂ τ = 1 := by
    unfold w₂; rw [← Fintype.prod_sum (fun (_ : Fin N) (row : {e : Fin K // e ∉ E₁} → Bool) => ∏ e, if row e then p else 1 - p)]
    exact prod_eq_one (fun _ _ => by rw [← Fintype.prod_sum (fun (_ : {e : Fin K // e ∉ E₁}) (b : Bool) => if b then p else 1 - p)]; exact prod_eq_one (fun _ _ => by simp))
  let B₁ : T₁ → Prop := fun τ => A₁ (eqv.symm (τ, fun _ _ => false))
  let B₂ : T₂ → Prop := fun τ => A₂ (eqv.symm (fun _ _ => false, τ))
  have hB₁ : ∀ q : T₁ × T₂, A₁ (eqv.symm q) ↔ B₁ q.1 := fun q => hA₁ _ _ (fun _ _ he => by simp [eqv, he])
  have hB₂ : ∀ q : T₁ × T₂, A₂ (eqv.symm q) ↔ B₂ q.2 := fun q => hA₂ _ _ (fun _ _ he => by simp [eqv, disjoint_right.mp hdisj he])
  have h1 : (∑ ω ∈ univ.filter A₁, bernWeight d l N p ω) = ∑ τ₁ : T₁, if B₁ τ₁ then w₁ τ₁ else 0 := by
    rw [sum_filter, ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]; simp_rw [hw_split, hB₁]
    refine sum_congr rfl (fun τ₁ _ => ?_); by_cases h : B₁ τ₁ <;> simp [h, ← mul_sum, hw₂_sum]
  have h2 : (∑ ω ∈ univ.filter A₂, bernWeight d l N p ω) = ∑ τ₂ : T₂, if B₂ τ₂ then w₂ τ₂ else 0 := by
    rw [sum_filter, ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]; simp_rw [hw_split, hB₂]; rw [sum_comm]
    refine sum_congr rfl (fun τ₂ _ => ?_); by_cases h : B₂ τ₂ <;> simp [h, ← sum_mul, hw₁_sum]
  rw [h1, h2, sum_filter, ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]; simp_rw [hw_split, hB₁, hB₂]
  rw [sum_mul]; refine sum_congr rfl (fun τ₁ _ => ?_); rw [mul_sum]
  refine sum_congr rfl (fun τ₂ _ => ?_); by_cases h1' : B₁ τ₁ <;> by_cases h2' : B₂ τ₂ <;> simp [h1', h2']

private lemma bernWeight_indep_finset {ι : Type*} [DecidableEq ι] {d l N : ℕ} (p : ℝ)
    (S : Finset ι) (E : ι → Finset (Fin (d * V d l)))
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (E a) (E b))
    (A : ι → SwitchCfg d l N → Prop) [∀ i, DecidablePred (A i)]
    (hloc : ∀ i ∈ S, ∀ ω₁ ω₂, (∀ s, ∀ e ∈ E i, ω₁ s e = ω₂ s e) → (A i ω₁ ↔ A i ω₂)) :
    (∑ ω ∈ univ.filter (fun ω => ∀ i ∈ S, A i ω), bernWeight d l N p ω) =
      ∏ i ∈ S, (∑ ω ∈ univ.filter (A i), bernWeight d l N p ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sum_bernWeight_eq_one]
  | insert a s ha ih =>
    have hdisj_as : Disjoint (E a) (s.biUnion E) := by
      rw [disjoint_biUnion_right]; intro b hb
      exact hdisj a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have hloc_s : ∀ ω₁ ω₂, (∀ t, ∀ e ∈ s.biUnion E, ω₁ t e = ω₂ t e) → ((∀ i ∈ s, A i ω₁) ↔ (∀ i ∈ s, A i ω₂)) := fun ω₁ ω₂ heq =>
      ⟨fun h i hi => (hloc i (mem_insert_of_mem hi) ω₁ ω₂ (fun t e he => heq t e (mem_biUnion.mpr ⟨i, hi, he⟩))).mp (h i hi),
       fun h i hi => (hloc i (mem_insert_of_mem hi) ω₁ ω₂ (fun t e he => heq t e (mem_biUnion.mpr ⟨i, hi, he⟩))).mpr (h i hi)⟩
    have hfilt : univ.filter (fun ω => ∀ i ∈ insert a s, A i ω) = univ.filter (fun ω => A a ω ∧ ∀ i ∈ s, A i ω) := by
      ext ω; simp
    rw [hfilt, bernWeight_indep_two p (E a) (s.biUnion E) hdisj_as (A a) (fun ω => ∀ i ∈ s, A i ω)
        (hloc a (mem_insert_self a s)) hloc_s, prod_insert ha]
    congr 1; exact ih (fun x hx y hy hxy => hdisj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
      (fun i hi => hloc i (mem_insert_of_mem hi))

private lemma mod_circ_inv_fwd {N u s : ℕ} (hu : u < N) (hs : s < N) :
    ((u + s) % N + N - u) % N = s := by
  by_cases hlt : u + s < N
  · rw [Nat.mod_eq_of_lt hlt, show u + s + N - u = s + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · have h1 : (u + s) % N = u + s - N := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, show u + s - N + N - u = s by omega, Nat.mod_eq_of_lt hs]

private lemma mod_circ_inv_bwd {N u s : ℕ} (hu : u < N) (hs : s < N) :
    (u + N - 1 - (u + N - 1 - s) % N) % N = s := by
  by_cases hlt : s < u
  · have h1 : (u + N - 1 - s) % N = u - 1 - s := by
      rw [show u + N - 1 - s = (u - 1 - s) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show u + N - 1 - (u - 1 - s) = s + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · have h1 : (u + N - 1 - s) % N = u + N - 1 - s := Nat.mod_eq_of_lt (by omega)
    rw [h1, show u + N - 1 - (u + N - 1 - s) = s by omega, Nat.mod_eq_of_lt hs]

private def circSlicePerm (N : ℕ) (hN : 0 < N) (dir : Bool) (u : Fin N) : Equiv.Perm (Fin N) where
  toFun s := circSlice N dir u s
  invFun t := if dir then ⟨(t.val + N - u.val) % N, Nat.mod_lt _ hN⟩ else ⟨(u.val + N - 1 - t.val) % N, Nat.mod_lt _ hN⟩
  left_inv s := by
    apply Fin.ext; unfold circSlice; cases dir
    · simpa using mod_circ_inv_bwd u.isLt s.isLt
    · simpa using mod_circ_inv_fwd u.isLt s.isLt
  right_inv t := by
    apply Fin.ext; unfold circSlice; cases dir
    · simpa using mod_circ_inv_bwd u.isLt t.isLt
    · simp only [↓reduceIte]
      have hu := u.isLt; have ht := t.isLt
      by_cases hle : u.val ≤ t.val
      · have h1 : (t.val + N - u.val) % N = t.val - u.val := by
          rw [show t.val + N - u.val = (t.val - u.val) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show u.val + (t.val - u.val) = t.val by omega, Nat.mod_eq_of_lt ht]
      · have h1 : (t.val + N - u.val) % N = t.val + N - u.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, show u.val + (t.val + N - u.val) = t.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

open Classical in
private lemma edgeApplies_deg_le (d l : ℕ) (x : X d l) :
    (univ.filter (fun q : Fin (d * V d l) × X d l => edgeApplies d l q.1 x q.2)).card ≤ 2 * d := by
  let f1 : Fin d → Fin (d * V d l) × X d l := fun j => ((edgeEnum d l).symm (x, j), x + eVecT d (l + 3) j)
  let f2 : Fin d → Fin (d * V d l) × X d l := fun j => ((edgeEnum d l).symm (x - eVecT d (l + 3) j, j), x - eVecT d (l + 3) j)
  have hsub : univ.filter (fun q : Fin (d * V d l) × X d l => edgeApplies d l q.1 x q.2) ⊆ univ.image f1 ∪ univ.image f2 := by
    intro q hq; have hap := (mem_filter.mp hq).2; dsimp only [edgeApplies] at hap
    rcases hap with ⟨hx, hv⟩ | ⟨hv, hx⟩
    · refine mem_union_left _ (mem_image.mpr ⟨(edgeEnum d l q.1).2, mem_univ _, ?_⟩)
      dsimp only [f1]; apply Prod.ext
      · rw [hx]; exact (edgeEnum d l).symm_apply_apply q.1
      · rw [hx, hv]
    · have hb : x - eVecT d (l + 3) (edgeEnum d l q.1).2 = (edgeEnum d l q.1).1 := by rw [hx, add_sub_cancel_right]
      refine mem_union_right _ (mem_image.mpr ⟨(edgeEnum d l q.1).2, mem_univ _, ?_⟩)
      dsimp only [f2]; apply Prod.ext
      · rw [hb]; exact (edgeEnum d l).symm_apply_apply q.1
      · rw [hb, hv]
  calc _ ≤ (univ.image f1 ∪ univ.image f2).card := card_le_card hsub
    _ ≤ (univ.image f1).card + (univ.image f2).card := card_union_le _ _
    _ ≤ d + d := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
    _ = 2 * d := by ring

private lemma edgeApplies_dist_le_one (d l : ℕ) (idx : Fin (d * V d l)) (u v : X d l) (h : edgeApplies d l idx u v) :
    torusDist d (l + 3) u v ≤ 1 ∧ torusDist d (l + 3) u (edgeEnum d l idx).1 ≤ 1 := by
  have he : ∀ (a : X d l) (j : Fin d), torusDist d (l + 3) a (a + eVecT d (l + 3) j) ≤ 1 := fun a j => by
    unfold torusDist; rw [Finset.sup_le_iff]; intro i _
    by_cases hij : i = j
    · subst hij; rw [show a i - (a + eVecT d (l + 3) i) i = -1 by simp [eVecT], zmodDist_neg]; simpa using zmodDist_natCast_le (l + 3) 1
    · rw [show a i - (a + eVecT d (l + 3) j) i = 0 by simp [eVecT, hij], zmodDist_zero]; exact Nat.zero_le 1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨he _ _, by rw [torusDist_self]; exact Nat.zero_le 1⟩
  · exact ⟨by rw [torusDist_comm]; exact he _ _, by rw [torusDist_comm]; exact he _ _⟩

private noncomputable def localEdges (d l b : ℕ) (z : TPt d ((l + 3) / b)) : Finset (Fin (d * V d l)) :=
  univ.filter (fun idx => ∃ x ∈ fineBlock d l b z, torusDist d (l + 3) x (edgeEnum d l idx).1 ≤ b)

private lemma isDirtyType2_local (d l N b : ℕ) (u : Fin N) (z : TPt d ((l + 3) / b)) (ω₁ ω₂ : SwitchCfg d l N)
    (heq : ∀ s, ∀ idx ∈ localEdges d l b z, ω₁ s idx = ω₂ s idx) :
    isDirtyType2 d l N b ω₁ u z ↔ isDirtyType2 d l N b ω₂ u z := by
  have hwalk_loc : ∀ (v : Fin (b + 1) → X d l) (e : Fin b → Fin (d * V d l)), v 0 ∈ fineBlock d l b z →
      (∀ k : Fin b, edgeApplies d l (e k) (v k.castSucc) (v k.succ)) → ∀ k : Fin b, e k ∈ localEdges d l b z := by
    intro v e hv0 hadj k
    have hv_dist : ∀ m : ℕ, (hm : m ≤ b) → torusDist d (l + 3) (v 0) (v ⟨m, by omega⟩) ≤ m := by
      intro m; induction m with
      | zero => intro _; change torusDist d (l + 3) (v 0) (v 0) ≤ 0; rw [torusDist_self]
      | succ m' ih =>
        intro hm; have hprev := ih (by omega)
        have hstep := (edgeApplies_dist_le_one d l (e ⟨m', by omega⟩) _ _ (hadj ⟨m', by omega⟩)).1
        change torusDist d (l + 3) (v ⟨m', by omega⟩) (v ⟨m' + 1, by omega⟩) ≤ 1 at hstep
        exact le_trans (torusDist_triangle d (l + 3) (v 0) (v ⟨m', by omega⟩) (v ⟨m' + 1, by omega⟩)) (by omega)
    have hprev : torusDist d (l + 3) (v 0) (v k.castSucc) ≤ k.val := hv_dist k.val (by omega)
    have hbase := (edgeApplies_dist_le_one d l (e k) _ _ (hadj k)).2
    exact mem_filter.mpr ⟨mem_univ _, v 0, hv0, le_trans (torusDist_triangle d (l + 3) (v 0) (v k.castSucc) (edgeEnum d l (e k)).1) (by omega)⟩
  constructor <;> (rintro ⟨dir, x, hx, v, s, e, rfl, hmono, hinj, hstep⟩; refine ⟨dir, v 0, hx, v, s, e, rfl, hmono, hinj, fun k => ⟨?_, (hstep k).2⟩⟩)
  · rw [← heq _ _ (hwalk_loc v e hx (fun r => (hstep r).2) k)]; exact (hstep k).1
  · rw [heq _ _ (hwalk_loc v e hx (fun r => (hstep r).2) k)]; exact (hstep k).1

open Classical in
private lemma type2_single_block_prob_le {d l N b : ℕ} {β : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : b ≤ l + 3)
    (u : Fin N) (z : TPt d ((l + 3) / b)) :
    ∑ ω ∈ univ.filter (fun ω : SwitchCfg d l N => isDirtyType2 d l N b ω u z),
      bernWeight d l N (β / (N : ℝ)) ω ≤ q_target d := by
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb_log : 4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4 ≤ b :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hβ_le_N : β ≤ (N : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith))
  let p := β / (N : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβ_le_N
  have hsingle : ∀ (dir : Bool) (x : X d l),
      ∑ ω ∈ univ.filter (fun ω => type2WalkFrom d l N b ω u dir x), bernWeight d l N p ω ≤
        ((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b := by
    intro dir x; let π := circSlicePerm N hN1 dir u
    let reidx : SwitchCfg d l N ≃ SwitchCfg d l N :=
      { toFun := fun ω s e => ω (π s) e, invFun := fun ω s e => ω (π.symm s) e
        left_inv := fun ω => by funext s e; simp
        right_inv := fun ω => by funext s e; simp }
    have hw_inv : ∀ τ : SwitchCfg d l N, bernWeight d l N p (reidx.symm τ) = bernWeight d l N p τ := fun τ => by
      unfold bernWeight reidx; exact Fintype.prod_equiv π.symm _ _ (fun _ => rfl)
    have hsum_eq : ∑ ω ∈ univ.filter (fun ω => type2WalkFrom d l N b ω u dir x), bernWeight d l N p ω =
        ∑ τ ∈ univ.filter (fun τ : SwitchCfg d l N =>
            ∃ (v : Fin (b + 1) → X d l) (s : Fin b → Fin N) (e : Fin b → Fin (d * V d l)),
              v 0 = x ∧ Monotone s ∧ Function.Injective (fun k : Fin b => (s k, e k)) ∧
              ∀ k : Fin b, edgeApplies d l (e k) (v k.castSucc) (v k.succ) ∧ τ (s k) (e k) = true),
          bernWeight d l N p τ := by
      rw [sum_filter, sum_filter, ← Equiv.sum_comp reidx.symm]; apply sum_congr rfl; intro τ _
      rw [hw_inv τ]
      have hiff : type2WalkFrom d l N b (reidx.symm τ) u dir x ↔
          ∃ (v : Fin (b + 1) → X d l) (s : Fin b → Fin N) (e : Fin b → Fin (d * V d l)),
            v 0 = x ∧ Monotone s ∧ Function.Injective (fun k : Fin b => (s k, e k)) ∧
            ∀ k : Fin b, edgeApplies d l (e k) (v k.castSucc) (v k.succ) ∧ τ (s k) (e k) = true := by
        constructor <;> (rintro ⟨v, s, e, h1, h2, h3, h4⟩; refine ⟨v, s, e, h1, h2, h3, fun k => ?_⟩)
        · exact ⟨(h4 k).2, by have hk := (h4 k).1; change τ (π.symm (π (s k))) (e k) = true at hk; simpa using hk⟩
        · exact ⟨by change τ (π.symm (π (s k))) (e k) = true; simpa using (h4 k).2, (h4 k).1⟩
      simp [hiff]
    rw [hsum_eq]
    have hord := TreeSparsity.ordered_walk_prob_le N b (2 * d) hN1 p hp0 hp1 (fun u idx v => edgeApplies d l idx u v) (edgeApplies_deg_le d l) x
    convert hord using 1; exact sum_congr (by ext τ; simp) (fun _ _ => rfl)
  have hunion : ∑ ω ∈ univ.filter (fun ω => isDirtyType2 d l N b ω u z), bernWeight d l N p ω ≤
      2 * ((2 * b : ℕ) : ℝ) ^ d * (((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b) := by
    have hpt : ∀ ω : SwitchCfg d l N, (if isDirtyType2 d l N b ω u z then bernWeight d l N p ω else 0) ≤
        ∑ dir : Bool, ∑ x ∈ fineBlock d l b z, if type2WalkFrom d l N b ω u dir x then bernWeight d l N p ω else 0 := by
      intro ω; have hw := bernWeight_nonneg d l N p hp0 hp1 ω
      have hnn1 : ∀ dir : Bool, ∀ y ∈ fineBlock d l b z,
          0 ≤ if type2WalkFrom d l N b ω u dir y then bernWeight d l N p ω else 0 := fun _ _ _ => by split_ifs <;> linarith
      have hnn2 : ∀ dir ∈ (univ : Finset Bool),
          0 ≤ ∑ y ∈ fineBlock d l b z, if type2WalkFrom d l N b ω u dir y then bernWeight d l N p ω else 0 :=
        fun dir _ => sum_nonneg (hnn1 dir)
      by_cases hω : isDirtyType2 d l N b ω u z
      · simp only [hω, ↓reduceIte]; rcases hω with ⟨dir, x, hx, hwalk⟩
        have h1 : bernWeight d l N p ω ≤ ∑ y ∈ fineBlock d l b z, if type2WalkFrom d l N b ω u dir y then bernWeight d l N p ω else 0 :=
          calc bernWeight d l N p ω = if type2WalkFrom d l N b ω u dir x then bernWeight d l N p ω else 0 := by simp [hwalk]
            _ ≤ _ := single_le_sum (hnn1 dir) hx
        exact h1.trans (single_le_sum hnn2 (mem_univ dir))
      · simp only [hω, ↓reduceIte]; exact sum_nonneg hnn2
    calc ∑ ω ∈ univ.filter (fun ω => isDirtyType2 d l N b ω u z), bernWeight d l N p ω
        = ∑ ω : SwitchCfg d l N, if isDirtyType2 d l N b ω u z then bernWeight d l N p ω else 0 := sum_filter _ _
      _ ≤ ∑ ω : SwitchCfg d l N, ∑ dir : Bool, ∑ x ∈ fineBlock d l b z, if type2WalkFrom d l N b ω u dir x then bernWeight d l N p ω else 0 :=
          sum_le_sum (fun ω _ => hpt ω)
      _ = ∑ dir : Bool, ∑ x ∈ fineBlock d l b z, ∑ ω ∈ univ.filter (fun ω => type2WalkFrom d l N b ω u dir x), bernWeight d l N p ω := by
          rw [sum_comm]; apply sum_congr rfl; intro dir _; rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_filter]
      _ ≤ ∑ _dir : Bool, ∑ _x ∈ fineBlock d l b z, (((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b) :=
          sum_le_sum (fun dir _ => sum_le_sum (fun x _ => hsingle dir x))
      _ = 2 * ((fineBlock d l b z).card : ℝ) * (((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b) := by
          simp; ring
      _ ≤ 2 * ((2 * b : ℕ) : ℝ) ^ d * (((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b) := by
          have hc : ((fineBlock d l b z).card : ℝ) ≤ ((2 * b : ℕ) : ℝ) ^ d := by exact_mod_cast (fineBlock_card_bounds (by omega) hL z).2
          have hnn : 0 ≤ ((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b := by positivity
          nlinarith
  have hwalk_le : ((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b ≤ (1 / 2 : ℝ) ^ b := by
    have hch := TreeSparsity.choose_add_sub_div_pow_le N b hN hN1
    rw [show ((2 * d : ℕ) : ℝ) ^ b * (Nat.choose (N + b - 1) b : ℝ) * p ^ b =
        ((2 * d : ℕ) : ℝ) ^ b * ((Nat.choose (N + b - 1) b : ℝ) / (N : ℝ) ^ b) * β ^ b by dsimp only [p]; rw [div_pow]; ring]
    have h1 : ((2 * d : ℕ) : ℝ) ^ b * ((Nat.choose (N + b - 1) b : ℝ) / (N : ℝ) ^ b) * β ^ b ≤ (4 * (d : ℝ) * β) ^ b / (b.factorial : ℝ) := by
      calc _ ≤ ((2 * d : ℕ) : ℝ) ^ b * ((2 : ℝ) ^ b / (b.factorial : ℝ)) * β ^ b :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch (by positivity)) (pow_nonneg (by linarith) b)
        _ = _ := by push_cast; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hA : 2 * Real.exp 1 * (4 * (d : ℝ) * β) ≤ (b : ℝ) := by
      have hceil : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
      have hbn : 24 * (d : ℝ) * (Nat.ceil β : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_β
      have hdb : 0 ≤ (d : ℝ) * β := by positivity
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    exact h1.trans (TreeSparsity.pow_div_factorial_le_half_pow (by positivity) b hA)
  have hpoly : ((2 * b : ℕ) : ℝ) ^ d ≤ (8 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp ((b : ℝ) / 4) := by
    have hterm : ((b : ℝ) / 4) ^ d / (d.factorial : ℝ) ≤ Real.exp ((b : ℝ) / 4) :=
      (single_le_sum (f := fun k => ((b : ℝ) / 4) ^ k / (k.factorial : ℝ)) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self d))).trans
        (Real.sum_le_exp_of_nonneg (by positivity) (d + 1))
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp hterm
    rw [show ((2 * b : ℕ) : ℝ) ^ d = (8 : ℝ) ^ d * ((b : ℝ) / 4) ^ d by push_cast; rw [← mul_pow]; congr 1; ring]
    calc (8 : ℝ) ^ d * ((b : ℝ) / 4) ^ d ≤ (8 : ℝ) ^ d * (Real.exp ((b : ℝ) / 4) * (d.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  have hhalf : (1 / 2 : ℝ) ^ b ≤ Real.exp (-(b : ℝ) / 2) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ b := Nat.cast_nonneg b; nlinarith)
  have hexp_final : 2 * ((8 : ℝ) ^ d * (d.factorial : ℝ)) * Real.exp (-(b : ℝ) / 4) ≤ q_target d := by
    have hqt := q_target_pos d; set K0 : ℝ := 2 * (8 : ℝ) ^ d * (d.factorial : ℝ)
    have hK0 : 0 < K0 := by positivity
    have hb_ge : Real.log (K0 / q_target d) ≤ (b : ℝ) / 4 := by
      have h1 : Real.log (K0 / q_target d) ≤ (Nat.ceil (Real.log (K0 / q_target d)) : ℝ) := Nat.le_ceil _
      have h2 : 4 * (Nat.ceil (Real.log (K0 / q_target d)) : ℝ) ≤ (b : ℝ) := by
        have : 4 * Nat.ceil (Real.log (K0 / q_target d)) ≤ b := by omega
        exact_mod_cast this
      linarith
    have hle : Real.exp (-(b : ℝ) / 4) ≤ Real.exp (-Real.log (K0 / q_target d)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos hK0 hqt), inv_div] at hle
    calc 2 * ((8 : ℝ) ^ d * (d.factorial : ℝ)) * Real.exp (-(b : ℝ) / 4) = K0 * Real.exp (-(b : ℝ) / 4) := by dsimp only [K0]; ring
      _ ≤ K0 * (q_target d / K0) := mul_le_mul_of_nonneg_left hle (le_of_lt hK0)
      _ = q_target d := by field_simp [ne_of_gt hK0]
  calc _ ≤ 2 * ((2 * b : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ b := hunion.trans (mul_le_mul_of_nonneg_left hwalk_le (by positivity))
    _ ≤ 2 * ((8 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp ((b : ℝ) / 4)) * Real.exp (-(b : ℝ) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hhalf (by positivity) (by positivity)
    _ = 2 * ((8 : ℝ) ^ d * (d.factorial : ℝ)) * (Real.exp ((b : ℝ) / 4) * Real.exp (-(b : ℝ) / 2)) := by ring
    _ = 2 * ((8 : ℝ) ^ d * (d.factorial : ℝ)) * Real.exp (-(b : ℝ) / 4) := by rw [← Real.exp_add, show (b : ℝ) / 4 + -(b : ℝ) / 2 = -(b : ℝ) / 4 by ring]
    _ ≤ q_target d := hexp_final

open Classical in
private noncomputable def candWitness (d l b : ℕ) (z : TPt d ((l + 3) / b)) : Finset (Finset (X d l)) :=
  ((fineBlock d l b z).biUnion (fun x => univ.filter (fun y : X d l => torusDist d (l + 3) x y ≤ 2 * LatticeNash.M_star d))).biUnion
    (fun y => (univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d)).powersetCard (2 * d))

private lemma card_candWitness_le {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3) (z : TPt d ((l + 3) / b)) :
    (candWitness d l b z).card ≤ witnessCountCoeff d * b ^ d := by
  classical
  let Y := (fineBlock d l b z).biUnion (fun x => univ.filter (fun y : X d l => torusDist d (l + 3) x y ≤ 2 * LatticeNash.M_star d))
  have hY : Y.card ≤ (2 * b) ^ d * (4 * LatticeNash.M_star d + 1) ^ d := by
    calc Y.card ≤ ∑ x ∈ fineBlock d l b z, (univ.filter (fun y : X d l => torusDist d (l + 3) x y ≤ 2 * LatticeNash.M_star d)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ fineBlock d l b z, (4 * LatticeNash.M_star d + 1) ^ d := sum_le_sum (fun x _ => by
          have hcomm : univ.filter (fun y : X d l => torusDist d (l + 3) x y ≤ 2 * LatticeNash.M_star d) =
              univ.filter (fun y : X d l => torusDist d (l + 3) y x ≤ 2 * LatticeNash.M_star d) := by ext y; simp [torusDist_comm]
          rw [hcomm]; simpa [show 2 * (2 * LatticeNash.M_star d) + 1 = 4 * LatticeNash.M_star d + 1 by omega] using card_torusBall_le d (l + 3) x (2 * LatticeNash.M_star d))
      _ = (fineBlock d l b z).card * (4 * LatticeNash.M_star d + 1) ^ d := by rw [sum_const, smul_eq_mul]
      _ ≤ (2 * b) ^ d * (4 * LatticeNash.M_star d + 1) ^ d := Nat.mul_le_mul_right _ (fineBlock_card_bounds hb hL z).2
  have hpow : ∀ y : X d l, ((univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d)).powersetCard (2 * d)).card ≤
      ((2 * LatticeNash.M_star d + 1) ^ d) ^ (2 * d) := fun y => by
    rw [card_powersetCard]
    have hch : ∀ n k : ℕ, Nat.choose n k ≤ n ^ k := fun n k => by
      have h1 : Nat.choose n k * k.factorial = Nat.descFactorial n k := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have h2 := Nat.descFactorial_le_pow n k; have := Nat.factorial_pos k; nlinarith
    have hb_card : (univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d)).card ≤ (2 * LatticeNash.M_star d + 1) ^ d := by
      have hcomm : univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d) =
          univ.filter (fun v : X d l => torusDist d (l + 3) v y ≤ LatticeNash.M_star d) := by ext v; simp [torusDist_comm]
      rw [hcomm]; exact card_torusBall_le d (l + 3) y (LatticeNash.M_star d)
    exact (hch _ _).trans (Nat.pow_le_pow_left hb_card (2 * d))
  calc (candWitness d l b z).card ≤ ∑ y ∈ Y, ((univ.filter (fun v : X d l => torusDist d (l + 3) y v ≤ LatticeNash.M_star d)).powersetCard (2 * d)).card := by
        unfold candWitness; convert card_biUnion_le
    _ ≤ ∑ _y ∈ Y, ((2 * LatticeNash.M_star d + 1) ^ d) ^ (2 * d) := sum_le_sum (fun y _ => hpow y)
    _ = Y.card * ((2 * LatticeNash.M_star d + 1) ^ d) ^ (2 * d) := by rw [sum_const, smul_eq_mul]
    _ ≤ ((2 * b) ^ d * (4 * LatticeNash.M_star d + 1) ^ d) * ((2 * LatticeNash.M_star d + 1) ^ d) ^ (2 * d) := Nat.mul_le_mul_right _ hY
    _ = witnessCountCoeff d * b ^ d := by unfold witnessCountCoeff; rw [Nat.mul_pow]; ring

private lemma mem_candWitness_spec {d l b : ℕ} {z : TPt d ((l + 3) / b)} {W : Finset (X d l)} (hW : W ∈ candWitness d l b z) :
    W.card = 2 * d ∧ ∃ x ∈ fineBlock d l b z, ∀ v ∈ W, torusDist d (l + 3) x v ≤ 3 * LatticeNash.M_star d := by
  classical
  simp only [candWitness, mem_biUnion, mem_filter, mem_univ, true_and, mem_powersetCard] at hW
  rcases hW with ⟨y, ⟨x, hx, hxy⟩, hWsub, hWcard⟩
  exact ⟨hWcard, x, hx, fun v hv => le_trans (torusDist_triangle d (l + 3) x y v) (by have := (mem_filter.mp (hWsub hv)).2; omega)⟩

private lemma exists_candWitness_of_dirtyType1 {d l b : ℕ} {B_u : Finset (X d l)} {z : TPt d ((l + 3) / b)}
    (h : isDirtyType1 d l b B_u z) : ∃ W ∈ candWitness d l b z, W ⊆ B_u := by
  classical rcases h with ⟨y, ⟨x, hx, hxy⟩, hcard⟩
  obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq hcard
  refine ⟨W, ?_, fun v hv => (mem_filter.mp (hWsub hv)).2.2⟩
  simp only [candWitness, mem_biUnion, mem_filter, mem_univ, true_and, mem_powersetCard]
  exact ⟨y, ⟨x, hx, hxy⟩, fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hWsub hv)).2.1⟩, hWcard⟩

open Classical in
private lemma dirty_sparse_bad_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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
    (z₀ : TPt d ((l + 3) / b)) (S : Finset (TreeSparsity.ZPt d))
    (hS_sp : TreeSparsity.IsSparse (max 1 ((16 / (h0_coarse : ℝ)) ^ alpha_coarse)) alpha_coarse S) :
    ∑ ω ∈ univ.filter (fun ω => ∀ x ∈ S,
        G ω ∧ TreeSparsity.linfDist 0 x ≤ ((l + 3) / b) / 4 ∧
          isDirtyBlock d l N b (cfg ω) u (B_u ω) (projFrom d ((l + 3) / b) z₀ x)), w ω ≤
      (Real.exp (-1) / TreeSparsity.treeCountBase d h0_coarse btree_coarse) ^ S.card := by
  let m := (l + 3) / b
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right 4 _) (le_max_left _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hLb : b ≤ l + 3 := by omega
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  let bad : Ω → TreeSparsity.ZPt d → Prop := fun ω x =>
    G ω ∧ TreeSparsity.linfDist 0 x ≤ m / 4 ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) (projFrom d m z₀ x)
  have hα0 : (0 : ℝ) < alpha_coarse := by unfold alpha_coarse; norm_num
  have hMmax : max (1 : ℝ) ((16 / (h0_coarse : ℝ)) ^ alpha_coarse) = 1 :=
    max_eq_left (by unfold h0_coarse alpha_coarse; exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))
  let p_tree : ℝ := Real.exp (-1) / TreeSparsity.treeCountBase d h0_coarse btree_coarse
  have hp_tree0 : 0 ≤ p_tree := by unfold p_tree TreeSparsity.treeCountBase h0_coarse btree_coarse; positivity
  change ∑ ω ∈ univ.filter (fun ω => ∀ x ∈ S, bad ω x), w ω ≤ p_tree ^ S.card
  rw [hMmax] at hS_sp
  by_cases hS0 : S = ∅
  · subst hS0; rw [card_empty, pow_zero, ← hw_sum]; exact sum_le_univ_sum_of_nonneg hw_nn
  by_cases hball : ∀ x ∈ S, TreeSparsity.linfDist 0 x ≤ m / 4
  · have hsep_S : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 101 ≤ TreeSparsity.linfDist x y := by
      intro x hx y hy hxy; by_contra hlt
      have hcard2 : 2 ≤ (S.filter (fun v => TreeSparsity.linfDist x v ≤ 100)).card := by
        have hsub : ({x, y} : Finset _) ⊆ S.filter (fun v => TreeSparsity.linfDist x v ≤ 100) := fun v hv => by
          rcases mem_insert.mp hv with rfl | hvy
          · exact mem_filter.mpr ⟨hx, by rw [TreeSparsity.linfDist_self]; omega⟩
          · rw [mem_singleton] at hvy; subst hvy; exact mem_filter.mpr ⟨hy, by omega⟩
        have := card_le_card hsub; rwa [card_pair hxy] at this
      have h2R : (2 : ℝ) ≤ ((S.filter (fun v => TreeSparsity.linfDist x v ≤ 100)).card : ℝ) := by exact_mod_cast hcard2
      have h2le : (2 : ℝ) ≤ (1 + (100 : ℝ)) ^ alpha_coarse := h2R.trans (by simpa using hS_sp x 100)
      have hpow20 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) h2le (by norm_num : (0 : ℝ) ≤ 20)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 + 100)] at hpow20; unfold alpha_coarse at hpow20; norm_num at hpow20
    have hinj_proj : Set.InjOn (projFrom d m z₀) S := fun x hx y hy heq =>
      TreeSparsity.eq_of_linfDist_eq_zero (by rw [← torusDist_projFrom_eq z₀ x y (hball x hx) (hball y hy), heq, torusDist_self])
    let S_T := S.image (projFrom d m z₀); have hST_card : S_T.card = S.card := card_image_of_injOn hinj_proj
    have hsep_ST : ∀ z₁ ∈ S_T, ∀ z₂ ∈ S_T, z₁ ≠ z₂ → 101 ≤ torusDist d m z₁ z₂ := fun z₁ hz₁ z₂ hz₂ hne => by
      obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hz₁; obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp hz₂
      rw [torusDist_projFrom_eq z₀ x₁ x₂ (hball x₁ hx₁) (hball x₂ hx₂)]; exact hsep_S x₁ hx₁ x₂ hx₂ (fun h => hne (congrArg _ h))
    have htype1_bound : ∀ S₁ : Finset (TPt d m), S₁ ⊆ S_T →
        ∑ ω ∈ univ.filter (fun ω => G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z), w ω ≤ (q_target d) ^ S₁.card := by
      intro S₁ hS₁; let F := Fintype.piFinset (fun z : S₁ => candWitness d l b z.1)
      have hF_card : (F.card : ℝ) ≤ ((witnessCountCoeff d : ℝ) * (b : ℝ) ^ d) ^ S₁.card := by
        have hnat : F.card ≤ (witnessCountCoeff d * b ^ d) ^ S₁.card := by
          rw [Fintype.card_piFinset]
          exact (prod_le_prod (fun z _ => card_candWitness_le hb1 hLb z.1)).trans (by simp)
        exact_mod_cast hnat
      have hchoice_prob : ∀ W ∈ F, ∑ ω ∈ univ.filter (fun ω => G ω ∧ ∀ z : S₁, W z ⊆ B_u ω), w ω ≤ p_eff ^ (2 * d * S₁.card) := by
        intro W hW; have hWm : ∀ z : S₁, W z ∈ candWitness d l b z.1 := fun z => (Fintype.mem_piFinset.mp hW) z
        have hW_sep : ∀ (z₁ z₂ : S₁), z₁ ≠ z₂ → ∀ v₁ ∈ W z₁, ∀ v₂ ∈ W z₂, 98 * b ≤ torusDist d (l + 3) v₁ v₂ := by
          intro z₁ z₂ hne v₁ hv₁ v₂ hv₂
          obtain ⟨_, x₁, hx₁, hx₁v⟩ := mem_candWitness_spec (hWm z₁); obtain ⟨_, x₂, hx₂, hx₂v⟩ := mem_candWitness_spec (hWm z₂)
          have hzd := hsep_ST z₁.1 (hS₁ z₁.2) z₂.1 (hS₁ z₂.2) (fun h => hne (Subtype.ext h))
          have hcf : b * torusDist d m z₁.1 z₂.1 ≤ torusDist d (l + 3) x₁ x₂ + 2 * b := by
            have h := coarse_dist_le_fine_dist hb1 hLb x₁ x₂
            rwa [(mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2] at h
          have ht1 := torusDist_triangle d (l + 3) x₁ v₁ v₂; have ht2 := torusDist_triangle d (l + 3) x₁ v₂ x₂
          rw [torusDist_comm d (l + 3) v₂ x₂] at ht2; have := hx₁v v₁ hv₁; have := hx₂v v₂ hv₂; nlinarith
        let U : Finset (X d l) := univ.biUnion (fun z : S₁ => W z)
        have hU_card : U.card = 2 * d * S₁.card := by
          rw [card_biUnion (fun z₁ _ z₂ _ hne => by change Disjoint _ _; rw [disjoint_left]; intro v h1 h2; have := hW_sep z₁ z₂ hne v h1 v h2; rw [torusDist_self] at this; omega)]
          simp_rw [fun z : S₁ => (mem_candWitness_spec (hWm z)).1]; simp [mul_comm]
        have hU_sp : ∀ (x₀ : X d l) (r : ℕ), ((U.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card : ℝ) ≤ M0 * (1 + (r : ℝ)) ^ alpha_coarse := by
          intro x₀ r; let H : Finset S₁ := univ.filter (fun z : S₁ => ∃ v ∈ W z, torusDist d (l + 3) x₀ v ≤ r)
          have hcard_le : (U.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card ≤ 2 * d * H.card := by
            have hsub : U.filter (fun y => torusDist d (l + 3) x₀ y ≤ r) ⊆ H.biUnion (fun z : S₁ => W z) := fun y hy => by
              rcases mem_filter.mp hy with ⟨hyU, hyd⟩; rcases mem_biUnion.mp hyU with ⟨z, _, hyz⟩
              exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, y, hyz, hyd⟩, hyz⟩
            calc _ ≤ (H.biUnion (fun z : S₁ => W z)).card := card_le_card hsub
              _ ≤ ∑ z ∈ H, (W z).card := card_biUnion_le
              _ = ∑ _z ∈ H, (2 * d) := sum_congr rfl (fun z _ => (mem_candWitness_spec (hWm z)).1)
              _ = 2 * d * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
          have hH_le : (H.card : ℝ) ≤ (1 + (r : ℝ)) ^ alpha_coarse := by
            by_cases hr : r < 49 * b
            · have hH1 : H.card ≤ 1 := card_le_one.mpr (fun z₁ hz₁ z₂ hz₂ => by
                by_contra hne; rcases (mem_filter.mp hz₁).2 with ⟨v₁, hv₁, hd₁⟩; rcases (mem_filter.mp hz₂).2 with ⟨v₂, hv₂, hd₂⟩
                have := hW_sep z₁ z₂ hne v₁ hv₁ v₂ hv₂; have ht := torusDist_triangle d (l + 3) v₁ x₀ v₂
                rw [torusDist_comm d (l + 3) v₁ x₀] at ht; omega)
              exact le_trans (by exact_mod_cast hH1) (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) r]) (le_of_lt hα0))
            · by_cases hHne : H.Nonempty
              · rcases hHne with ⟨zs, hzs⟩; rcases (mem_filter.mp hzs).2 with ⟨vs, hvs, hds⟩
                obtain ⟨_, xs, hxs, hxsv⟩ := mem_candWitness_spec (hWm zs)
                obtain ⟨qs, hqs, hqs_eq⟩ := mem_image.mp (hS₁ zs.2)
                let ur : ℕ := 2 * r / b + 3
                have hH_map : H.image (fun z : S₁ => liftFrom d m z₀ z.1) ⊆ S.filter (fun q => TreeSparsity.linfDist qs q ≤ ur) := by
                  intro q hq; rcases mem_image.mp hq with ⟨z, hzH, rfl⟩; rcases (mem_filter.mp hzH).2 with ⟨v, hvW, hdv⟩
                  obtain ⟨_, xz, hxz, hxzv⟩ := mem_candWitness_spec (hWm z)
                  obtain ⟨qz, hqz, hqz_eq⟩ := mem_image.mp (hS₁ z.2)
                  rw [show liftFrom d m z₀ z.1 = qz by rw [← hqz_eq]; exact liftFrom_projFrom z₀ qz (by have := hball qz hqz; omega)]
                  refine mem_filter.mpr ⟨hqz, ?_⟩
                  rw [← torusDist_projFrom_eq z₀ qs qz (hball qs hqs) (hball qz hqz), hqs_eq, hqz_eq]
                  have hcf : b * torusDist d m zs.1 z.1 ≤ torusDist d (l + 3) xs xz + 2 * b := by
                    have h := coarse_dist_le_fine_dist hb1 hLb xs xz
                    rwa [(mem_filter.mp hxs).2, (mem_filter.mp hxz).2] at h
                  have ht1 := torusDist_triangle d (l + 3) xs vs xz; have ht2 := torusDist_triangle d (l + 3) vs v xz
                  have ht3 := torusDist_triangle d (l + 3) vs x₀ v; rw [torusDist_comm d (l + 3) vs x₀] at ht3; rw [torusDist_comm d (l + 3) v xz] at ht2
                  have h1 := hxsv vs hvs; have h2 := hxzv v hvW
                  have hx_dist : torusDist d (l + 3) xs xz ≤ 2 * r + b := by omega
                  have hmul_le : b * torusDist d m zs.1 z.1 ≤ 2 * r + 3 * b := by omega
                  have hdiv_le : torusDist d m zs.1 z.1 ≤ (2 * r + 3 * b) / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul_le)
                  rw [Nat.add_mul_div_right (2 * r) 3 (by omega)] at hdiv_le; exact hdiv_le
                have hinj_l : Set.InjOn (fun z : S₁ => liftFrom d m z₀ z.1) H := fun z₁ _ z₂ _ heq =>
                  Subtype.ext (by have := congrArg (projFrom d m z₀) heq; rwa [projFrom_liftFrom, projFrom_liftFrom] at this)
                have hu_le : ur ≤ r := by
                  dsimp only [ur]; have hrge : 49 * b ≤ r := not_lt.mp hr
                  have hdiv2 : 2 * r / b ≤ r / 2 := (Nat.div_le_div_left hb4 (by omega : 0 < 4)).trans (by omega)
                  omega
                have hurR : (ur : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu_le
                calc (H.card : ℝ) ≤ ((S.filter (fun q => TreeSparsity.linfDist qs q ≤ ur)).card : ℝ) := by
                      exact_mod_cast (by rw [← card_image_of_injOn hinj_l]; exact card_le_card hH_map)
                  _ ≤ 1 * (1 + (ur : ℝ)) ^ alpha_coarse := hS_sp qs ur
                  _ ≤ (1 + (r : ℝ)) ^ alpha_coarse := by rw [one_mul]; exact Real.rpow_le_rpow (by positivity) (by linarith) (le_of_lt hα0)
              · rw [not_nonempty_iff_eq_empty.mp hHne, card_empty, Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _
          calc ((U.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card : ℝ) ≤ ((2 * d * H.card : ℕ) : ℝ) := by exact_mod_cast hcard_le
            _ = (2 * d : ℝ) * (H.card : ℝ) := by push_cast; ring
            _ ≤ M0 * (1 + (r : ℝ)) ^ alpha_coarse := mul_le_mul hM0 hH_le (Nat.cast_nonneg _) (le_trans (by positivity) hM0)
        have hsub_eq : univ.filter (fun ω => G ω ∧ ∀ z : S₁, W z ⊆ B_u ω) = univ.filter (fun ω => G ω ∧ U ⊆ B_u ω) := by
          ext ω; simp [U]
        rw [hsub_eq, ← hU_card]; exact hsparse_B U hU_sp
      have hcover_F : ∑ ω ∈ univ.filter (fun ω => G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z), w ω ≤
          ∑ W ∈ F, ∑ ω ∈ univ.filter (fun ω => G ω ∧ ∀ z : S₁, W z ⊆ B_u ω), w ω := by
        rw [sum_filter]
        calc _ ≤ ∑ ω : Ω, ∑ W ∈ F, if G ω ∧ ∀ z : S₁, W z ⊆ B_u ω then w ω else 0 := sum_le_sum (fun ω _ => by
              have hnnF : ∀ W ∈ F, 0 ≤ if G ω ∧ ∀ z : S₁, W z ⊆ B_u ω then w ω else 0 := fun _ _ => by split_ifs <;> linarith [hw_nn ω]
              split_ifs with hω
              · let W₀ : (z : S₁) → Finset (X d l) := fun z => (exists_candWitness_of_dirtyType1 (hω.2 z.1 z.2)).choose
                have hW₀ : ∀ z : S₁, W₀ z ∈ candWitness d l b z.1 ∧ W₀ z ⊆ B_u ω := fun z => (exists_candWitness_of_dirtyType1 (hω.2 z.1 z.2)).choose_spec
                have hcond : G ω ∧ ∀ z : S₁, W₀ z ⊆ B_u ω := ⟨hω.1, fun z => (hW₀ z).2⟩
                calc w ω = if G ω ∧ ∀ z : S₁, W₀ z ⊆ B_u ω then w ω else 0 := by simp [hcond]
                  _ ≤ _ := single_le_sum hnnF (Fintype.mem_piFinset.mpr (fun z => (hW₀ z).1))
              · exact sum_nonneg hnnF)
          _ = ∑ W ∈ F, ∑ ω : Ω, if G ω ∧ ∀ z : S₁, W z ⊆ B_u ω then w ω else 0 := sum_comm
          _ = _ := sum_congr rfl (fun _ _ => (sum_filter _ _).symm)
      have hbase_le : (witnessCountCoeff d : ℝ) * (b : ℝ) ^ d * p_eff ^ (2 * d) ≤ q_target d := by
        have hp0_pow : (p0_coarse d b) ^ (2 * d) = (q_target d / (witnessCountCoeff d : ℝ)) / (b : ℝ) ^ d := by
          unfold p0_coarse; rw [div_pow]; congr 1
          · rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (le_of_lt (q_target_pos d)) (Nat.cast_nonneg _)),
              show (1 : ℝ) / (2 * (d : ℝ)) * ((2 * d : ℕ) : ℝ) = 1 by push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)], Real.rpow_one]
          · rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg b)]
        have hwne : (witnessCountCoeff d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (witnessCountCoeff_pos d))
        have hbne : ((b : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))
        calc _ ≤ (witnessCountCoeff d : ℝ) * (b : ℝ) ^ d * (p0_coarse d b) ^ (2 * d) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp_le _) (by positivity)
          _ = q_target d := by rw [hp0_pow]; field_simp [hwne, hbne]
      calc _ ≤ ∑ W ∈ F, ∑ ω ∈ univ.filter (fun ω => G ω ∧ ∀ z : S₁, W z ⊆ B_u ω), w ω := hcover_F
        _ ≤ ∑ _W ∈ F, p_eff ^ (2 * d * S₁.card) := sum_le_sum hchoice_prob
        _ = (F.card : ℝ) * (p_eff ^ (2 * d)) ^ S₁.card := by rw [sum_const, nsmul_eq_mul, pow_mul]
        _ ≤ ((witnessCountCoeff d : ℝ) * (b : ℝ) ^ d) ^ S₁.card * (p_eff ^ (2 * d)) ^ S₁.card := mul_le_mul_of_nonneg_right hF_card (pow_nonneg (pow_nonneg hp0 _) _)
        _ = ((witnessCountCoeff d : ℝ) * (b : ℝ) ^ d * p_eff ^ (2 * d)) ^ S₁.card := (mul_pow _ _ _).symm
        _ ≤ (q_target d) ^ S₁.card := pow_le_pow_left₀ (by positivity) hbase_le _
    have htype2_bound : ∀ S₂ : Finset (TPt d m), S₂ ⊆ S_T →
        ∑ ω ∈ univ.filter (fun ω => ∀ z ∈ S₂, isDirtyType2 d l N b (cfg ω) u z), w ω ≤ (q_target d) ^ S₂.card := by
      intro S₂ hS₂
      have hpush : ∑ ω ∈ univ.filter (fun ω => ∀ z ∈ S₂, isDirtyType2 d l N b (cfg ω) u z), w ω =
          ∑ τ ∈ univ.filter (fun τ : SwitchCfg d l N => ∀ z ∈ S₂, isDirtyType2 d l N b τ u z), bernWeight d l N (β / (N : ℝ)) τ := by
        have hfiber : ∑ ω ∈ univ.filter (fun ω => ∀ z ∈ S₂, isDirtyType2 d l N b (cfg ω) u z), w ω =
            ∑ τ ∈ univ.filter (fun τ : SwitchCfg d l N => ∀ z ∈ S₂, isDirtyType2 d l N b τ u z), ∑ ω ∈ univ.filter (fun ω => cfg ω = τ), w ω := by
          rw [sum_filter, sum_filter]
          have hpart : ∀ ω : Ω, (if ∀ z ∈ S₂, isDirtyType2 d l N b (cfg ω) u z then w ω else 0) =
              ∑ τ : SwitchCfg d l N, if (∀ z ∈ S₂, isDirtyType2 d l N b τ u z) ∧ cfg ω = τ then w ω else 0 := fun ω => by
            rw [sum_eq_single (cfg ω) (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd (mem_univ _) h)]; simp
          simp_rw [hpart]; rw [sum_comm]; apply sum_congr rfl; intro τ _
          rw [sum_filter]; split_ifs with hτ
          · exact sum_congr rfl (fun x _ => by split_ifs <;> tauto)
          · exact sum_eq_zero (fun x _ => by split_ifs with h; exact absurd h.1 hτ; rfl)
        rw [hfiber]; exact sum_congr rfl (fun τ _ => hcfg_marg τ)
      rw [hpush]
      have hdisj_E : ∀ z₁ ∈ S₂, ∀ z₂ ∈ S₂, z₁ ≠ z₂ → Disjoint (localEdges d l b z₁) (localEdges d l b z₂) := fun z₁ hz₁ z₂ hz₂ hne => by
        rw [disjoint_left]; intro idx h1 h2; rcases (mem_filter.mp h1).2 with ⟨x₁, hx₁, hd₁⟩; rcases (mem_filter.mp h2).2 with ⟨x₂, hx₂, hd₂⟩
        have hzd := hsep_ST z₁ (hS₂ hz₁) z₂ (hS₂ hz₂) hne
        have hcf : b * torusDist d m z₁ z₂ ≤ torusDist d (l + 3) x₁ x₂ + 2 * b := by
          have h := coarse_dist_le_fine_dist hb1 hLb x₁ x₂; rwa [(mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2] at h
        have htri := torusDist_triangle d (l + 3) x₁ (edgeEnum d l idx).1 x₂; rw [torusDist_comm d (l + 3) (edgeEnum d l idx).1 x₂] at htri; nlinarith
      have hindep := bernWeight_indep_finset (β / (N : ℝ)) S₂ (localEdges d l b) hdisj_E
        (fun z τ => isDirtyType2 d l N b τ u z) (fun z _ => isDirtyType2_local d l N b u z)
      have hrew : ∑ τ ∈ univ.filter (fun τ : SwitchCfg d l N => ∀ z ∈ S₂, isDirtyType2 d l N b τ u z), bernWeight d l N (β / (N : ℝ)) τ =
          ∏ z ∈ S₂, ∑ τ ∈ univ.filter (fun τ => isDirtyType2 d l N b τ u z), bernWeight d l N (β / (N : ℝ)) τ := by
        rw [← hindep]; refine sum_congr ?_ (fun _ _ => rfl); ext τ; simp
      rw [hrew]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hβN : β ≤ (N : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast (show Nat.ceil β ≤ N by have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb; nlinarith))
      calc ∏ z ∈ S₂, ∑ τ ∈ univ.filter (fun τ => isDirtyType2 d l N b τ u z), bernWeight d l N (β / (N : ℝ)) τ
          ≤ ∏ _z ∈ S₂, q_target d := prod_le_prod_real
            (fun z _ => sum_nonneg (fun τ _ => bernWeight_nonneg d l N _ (div_nonneg (by linarith) (le_of_lt hNpos)) ((div_le_one hNpos).mpr hβN) τ))
            (fun z _ => type2_single_block_prob_le hd hβ hb hN hLb u z)
        _ = (q_target d) ^ S₂.card := by simp
    have hS_ne : S.Nonempty := nonempty_iff_ne_empty.mpr hS0
    have hsplit_ev : ∑ ω ∈ univ.filter (fun ω => ∀ x ∈ S, bad ω x), w ω ≤
        ∑ S₁ ∈ S_T.powerset, ∑ ω ∈ univ.filter (fun ω =>
          (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z)), w ω := by
      rw [sum_filter]
      calc _ ≤ ∑ ω : Ω, ∑ S₁ ∈ S_T.powerset,
            if (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z) then w ω else 0 :=
          sum_le_sum (fun ω _ => by
            have hnnS : ∀ S₁ ∈ S_T.powerset, 0 ≤ if (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z) then w ω else 0 :=
              fun _ _ => by split_ifs <;> linarith [hw_nn ω]
            split_ifs with hω
            · let S₁ := S_T.filter (fun z => isDirtyType1 d l b (B_u ω) z)
              obtain ⟨x₀, hx₀⟩ := hS_ne
              have hcond : (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z) := by
                refine ⟨⟨(hω x₀ hx₀).1, fun z hz => (mem_filter.mp hz).2⟩, fun z hz => ?_⟩
                rcases mem_sdiff.mp hz with ⟨hzST, hznot⟩; obtain ⟨x, hxS, rfl⟩ := mem_image.mp hzST
                rcases (hω x hxS).2.2 with h1 | h2; exact absurd (mem_filter.mpr ⟨hzST, h1⟩) hznot; exact h2
              calc w ω = if (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z) then w ω else 0 := by
                    split_ifs; rfl
                _ ≤ _ := single_le_sum hnnS (mem_powerset.mpr (filter_subset _ _))
            · exact sum_nonneg hnnS)
        _ = ∑ S₁ ∈ S_T.powerset, ∑ ω : Ω, if (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z) then w ω else 0 := sum_comm
        _ = _ := sum_congr rfl (fun _ _ => (sum_filter _ _).symm)
    have hterm_le : ∀ S₁ ∈ S_T.powerset,
        ∑ ω ∈ univ.filter (fun ω => (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z)), w ω ≤
        (Real.sqrt (q_target d)) ^ S.card := by
      intro S₁ hS₁m; have hS₁ := mem_powerset.mp hS₁m
      set A := ∑ ω ∈ univ.filter (fun ω => (G ω ∧ ∀ z ∈ S₁, isDirtyType1 d l b (B_u ω) z) ∧ (∀ z ∈ S_T \ S₁, isDirtyType2 d l N b (cfg ω) u z)), w ω
      have hAnn : 0 ≤ A := sum_nonneg (fun ω _ => hw_nn ω)
      have hA1 : A ≤ (q_target d) ^ S₁.card := (sum_le_sum_of_subset_of_nonneg (fun ω hω => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.1⟩) (fun ω _ _ => hw_nn ω)).trans (htype1_bound S₁ hS₁)
      have hA2 : A ≤ (q_target d) ^ (S_T \ S₁).card := (sum_le_sum_of_subset_of_nonneg (fun ω hω => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.2⟩) (fun ω _ _ => hw_nn ω)).trans (htype2_bound (S_T \ S₁) sdiff_subset)
      have hcards : S₁.card + (S_T \ S₁).card = S.card := by rw [← hST_card, card_sdiff, inter_eq_left.mpr hS₁]; exact Nat.add_sub_of_le (card_le_card hS₁)
      have hsq : A ^ 2 ≤ ((Real.sqrt (q_target d)) ^ S.card) ^ 2 := by
        have h1 : A ^ 2 ≤ (q_target d) ^ S.card := by rw [← hcards, pow_add, sq]; exact mul_le_mul hA1 hA2 hAnn (pow_nonneg (le_of_lt (q_target_pos d)) _)
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (le_of_lt (q_target_pos d))]; exact h1
      have hrnn : 0 ≤ (Real.sqrt (q_target d)) ^ S.card := pow_nonneg (Real.sqrt_nonneg _) _
      nlinarith
    have hsqrt_eq : 2 * Real.sqrt (q_target d) = p_tree := by
      unfold q_target p_tree; rw [Real.sqrt_sq (by unfold TreeSparsity.treeCountBase h0_coarse btree_coarse; positivity)]; ring
    calc _ ≤ ∑ _S₁ ∈ S_T.powerset, (Real.sqrt (q_target d)) ^ S.card := hsplit_ev.trans (sum_le_sum hterm_le)
      _ = (2 * Real.sqrt (q_target d)) ^ S.card := by rw [sum_const, card_powerset, hST_card, nsmul_eq_mul, mul_pow]; norm_cast
      _ = p_tree ^ S.card := by rw [hsqrt_eq]
  · push Not at hball; rcases hball with ⟨x, hx, hgt⟩
    rw [filter_eq_empty_iff.mpr (fun ω _ hall => by have := (hall x hx).2.1; omega), sum_empty]; exact pow_nonneg hp_tree0 _

open Classical in
theorem dirty_cluster_tail_eq_b {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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
    (z₀ : TPt d ((l + 3) / b)) (s : ℕ) (_hs1 : 1 ≤ s) (hsm : s ≤ ((l + 3) / b) / 50) :
    ∑ ω ∈ univ.filter (fun ω : Ω =>
        G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₀ ∧
        ∃ z' : TPt d ((l + 3) / b), torusStepRel d ((l + 3) / b) 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₀ z' ∧
          s ≤ torusDist d ((l + 3) / b) z₀ z'), w ω ≤ C_b d * Real.exp (-c_b d * (s : ℝ) ^ (γ_b d)) := by
  let m := (l + 3) / b
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right 4 _) (le_max_left _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hLb : b ≤ l + 3 := by omega
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  let bad : Ω → TreeSparsity.ZPt d → Prop := fun ω x =>
    G ω ∧ TreeSparsity.linfDist 0 x ≤ m / 4 ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) (projFrom d m z₀ x)
  have hlift_ev : ∀ ω : Ω,
      (G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₀ ∧
        ∃ z' : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₀ z' ∧ s ≤ torusDist d m z₀ z') →
      ∃ γ : List (TreeSparsity.ZPt d), TreeSparsity.IsStepPath 24 γ ∧ γ.head? = some 0 ∧
        (∀ x ∈ γ, bad ω x) ∧ (∃ x ∈ γ, s ≤ TreeSparsity.linfDist 0 x) := by
    rintro ω ⟨hG, hz₀_d, z', hrel, hdist⟩
    have hz₀_mem : z₀ ∈ dirtySet d l N b (cfg ω) u (B_u ω) := mem_dirtySet_iff.mpr hz₀_d
    obtain ⟨L, hLp, hLh, hLl⟩ := exists_torusStepPath_of_rel hz₀_mem hrel
    obtain ⟨L', hL'p, hL'h, ⟨vh, hvh, hvs⟩, hL'rad⟩ := truncate_torusStepPath hLp hLh ⟨z', List.mem_of_getLast? hLl, hdist⟩
    have hsm' : s ≤ m / 50 := hsm
    have hrad : ∀ v ∈ L', torusDist d m z₀ v ≤ m / 4 := fun v hv => by
      have h1 : torusDist d m z₀ v < s + 24 + 1 := hL'rad v hv
      omega
    have hpath : ∀ M : List (TPt d m), IsTorusStepPath d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) M →
        (∀ v ∈ M, torusDist d m z₀ v ≤ m / 4) → TreeSparsity.IsStepPath 24 (M.map (liftFrom d m z₀)) := by
      intro M hMp hMr; induction M with
      | nil => simp [IsTorusStepPath] at hMp
      | cons a rest ih => cases rest with
        | nil => trivial
        | cons c cs =>
          simp only [List.map_cons]; refine ⟨?_, ih hMp.2.2 (fun v hv => hMr v (List.mem_cons_of_mem a hv))⟩
          rw [linfDist_liftFrom_eq z₀ a c (hMr a List.mem_cons_self) (hMr c (List.mem_cons_of_mem a List.mem_cons_self))]; exact hMp.2.1
    refine ⟨L'.map (liftFrom d m z₀), hpath L' hL'p hrad, ?_, ?_, ⟨liftFrom d m z₀ vh, List.mem_map_of_mem hvh, by rw [linfDist_zero_liftFrom]; exact hvs⟩⟩
    · cases L' with | nil => simp [IsTorusStepPath] at hL'p | cons a as => simp only [List.head?_cons, Option.some.injEq] at hL'h; subst hL'h; simp [liftFrom_self]
    · intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact ⟨hG, by rw [linfDist_zero_liftFrom]; exact hrad v hv, by rw [projFrom_liftFrom]; exact mem_dirtySet_iff.mp (isTorusStepPath_mem hL'p v hv)⟩
  have hh0 : 16 * 24 ≤ h0_coarse := by unfold h0_coarse; norm_num
  have hh0' : 16 ≤ h0_coarse := by unfold h0_coarse; norm_num
  have hbt : 101 ≤ btree_coarse := by unfold btree_coarse; norm_num
  have hα0 : (0 : ℝ) < alpha_coarse := by unfold alpha_coarse; norm_num
  have hbα : (2 : ℝ) ≤ (btree_coarse : ℝ) ^ alpha_coarse := by
    unfold btree_coarse alpha_coarse; rw [show ((2 ^ 20 : ℕ) : ℝ) = (2 : ℝ) ^ (20 : ℝ) by norm_cast, ← Real.rpow_mul (by norm_num)]; norm_num
  let p_tree : ℝ := Real.exp (-1) / TreeSparsity.treeCountBase d h0_coarse btree_coarse
  have hp_tree0 : 0 ≤ p_tree := by unfold p_tree TreeSparsity.treeCountBase h0_coarse btree_coarse; positivity
  have hp_tree_small : TreeSparsity.treeCountBase d h0_coarse btree_coarse * p_tree ≤ Real.exp (-1) := by
    dsimp only [p_tree]; rw [mul_div_cancel₀ _ (by unfold TreeSparsity.treeCountBase h0_coarse btree_coarse; positivity)]
  have hsparse_bad : ∀ S : Finset (TreeSparsity.ZPt d),
      TreeSparsity.IsSparse (max 1 ((16 / (h0_coarse : ℝ)) ^ alpha_coarse)) alpha_coarse S →
      ∑ ω ∈ univ.filter (fun ω => ∀ x ∈ S, bad ω x), w ω ≤ p_tree ^ S.card :=
    fun S hS => dirty_sparse_bad_bound hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B z₀ S hS
  have hle_tail : ∑ ω ∈ univ.filter (fun ω : Ω => G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₀ ∧
        ∃ z' : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₀ z' ∧ s ≤ torusDist d m z₀ z'), w ω ≤
      ∑ ω ∈ univ.filter (fun ω : Ω => ∃ γ : List (TreeSparsity.ZPt d), TreeSparsity.IsStepPath 24 γ ∧ γ.head? = some 0 ∧
        (∀ x ∈ γ, bad ω x) ∧ (∃ x ∈ γ, s ≤ TreeSparsity.linfDist 0 x)), w ω :=
    sum_le_sum_of_subset_of_nonneg (fun ω hω => mem_filter.mpr ⟨mem_univ _, hlift_ev ω (mem_filter.mp hω).2⟩) (fun ω _ _ => hw_nn ω)
  have hct := TreeSparsity.cluster_radius_tail (R := 24) (h0 := h0_coarse) (b := btree_coarse) (α := alpha_coarse)
    (p := p_tree) hh0 hh0' hbt hα0 hbα w hw_nn hw_sum bad hp_tree0 hp_tree_small
    (fun S hS => by
      refine le_trans ?_ (hsparse_bad S hS)
      exact le_of_eq (sum_congr (by ext ω; simp) (fun _ _ => rfl))) 0 s
  have hγ_eq : Real.log 2 / Real.log (btree_coarse : ℝ) = alpha_coarse := by
    unfold btree_coarse alpha_coarse; rw [show ((2 ^ 20 : ℕ) : ℝ) = (2 : ℝ) ^ (20 : ℕ) by norm_cast, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num)); field_simp [hlog2]; norm_num
  dsimp only at hct; rw [hγ_eq] at hct
  have hct' : ∑ ω ∈ univ.filter (fun ω : Ω => ∃ γ : List (TreeSparsity.ZPt d), TreeSparsity.IsStepPath 24 γ ∧ γ.head? = some 0 ∧
        (∀ x ∈ γ, bad ω x) ∧ (∃ x ∈ γ, s ≤ TreeSparsity.linfDist 0 x)), w ω ≤
      C_b d * Real.exp (-c_b d * (s : ℝ) ^ (γ_b d)) := by
    unfold C_b c_b γ_b; convert hct using 1
  exact hle_tail.trans hct'

/-! ## Section 5: Good Geometry Event `goodGeom` and Failure Bound -/

def goodGeom {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)] (cfg : Ω → SwitchCfg d l N) (u : Fin N)
    (B_u : Ω → Finset (X d l)) (G : Ω → Prop) (ω : Ω) : Prop :=
  G ω ∧ ∀ z : TPt d ((l + 3) / b),
    diamTorus d ((l + 3) / b) (torusStepComp d ((l + 3) / b) 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z) <
      ((l + 3) / b) / 100

open Classical in
theorem prob_not_goodGeom_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d l N b : ℕ} [NeZero ((l + 3) / b)] {β p_eff M0 : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (cfg : Ω → SwitchCfg d l N)
    (hcfg_marg : ∀ τ : SwitchCfg d l N, ∑ ω ∈ univ.filter (fun ω => cfg ω = τ), w ω = bernWeight d l N (β / (N : ℝ)) τ)
    (G : Ω → Prop) (u : Fin N) (B_u : Ω → Finset (X d l))
    (hsparse_B : ∀ S : Finset (X d l),
      (∀ (x₀ : X d l) (r : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card : ℝ) ≤ M0 * (1 + (r : ℝ)) ^ alpha_coarse) →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B_u ω), w ω ≤ p_eff ^ S.card) :
    ∑ ω ∈ univ.filter (fun ω : Ω => G ω ∧ ¬ goodGeom d l N b cfg u B_u G ω), w ω ≤
      C_b d * (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) := by
  let m := (l + 3) / b
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcover : ∀ ω : Ω, G ω ∧ ¬ goodGeom d l N b cfg u B_u G ω →
      ∃ z₁ : TPt d m, G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₁ ∧
        ∃ z₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₁ z₂ ∧ m / 100 ≤ torusDist d m z₁ z₂ := by
    rintro ω ⟨hG, hng⟩; unfold goodGeom at hng; push Not at hng
    obtain ⟨z, hz⟩ := hng hG
    have hz' : m / 100 ≤ diamTorus d m (torusStepComp d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z) := hz
    have hne : (torusStepComp d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z).Nonempty := by
      by_contra hem; rw [not_nonempty_iff_eq_empty.mp hem] at hz'; simp [diamTorus] at hz'; omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hdist⟩ := exists_diamTorus_pair hne
    have hrel : torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₁ z₂ :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (mem_torusStepComp_iff.mp hz₁).2) (mem_torusStepComp_iff.mp hz₂).2
    exact ⟨z₁, hG, mem_dirtySet_iff.mp (torusStepComp_subset _ _ hz₁), z₂, hrel, by omega⟩
  calc ∑ ω ∈ univ.filter (fun ω => G ω ∧ ¬ goodGeom d l N b cfg u B_u G ω), w ω
      = ∑ ω : Ω, if G ω ∧ ¬ goodGeom d l N b cfg u B_u G ω then w ω else 0 := sum_filter _ _
    _ ≤ ∑ ω : Ω, ∑ z₁ : TPt d m,
          if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₁ ∧
            ∃ z₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₁ z₂ ∧ m / 100 ≤ torusDist d m z₁ z₂
          then w ω else 0 := sum_le_sum (fun ω _ => by
        have hnn : ∀ z₁ ∈ (univ : Finset (TPt d m)),
            0 ≤ if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₁ ∧
              ∃ z₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₁ z₂ ∧ m / 100 ≤ torusDist d m z₁ z₂
            then w ω else 0 := fun _ _ => by split_ifs <;> linarith [hw_nn ω]
        split_ifs with hω
        · obtain ⟨z₁, hz₁⟩ := hcover ω hω
          calc w ω = if G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₁ ∧
              ∃ z₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₁ z₂ ∧ m / 100 ≤ torusDist d m z₁ z₂
              then w ω else 0 := by simp [hz₁]
            _ ≤ _ := single_le_sum hnn (mem_univ z₁)
        · exact sum_nonneg hnn)
    _ = ∑ z₁ : TPt d m, ∑ ω ∈ univ.filter (fun ω => G ω ∧ isDirtyBlock d l N b (cfg ω) u (B_u ω) z₁ ∧
          ∃ z₂ : TPt d m, torusStepRel d m 24 (dirtySet d l N b (cfg ω) u (B_u ω)) z₁ z₂ ∧ m / 100 ≤ torusDist d m z₁ z₂), w ω := by
        rw [sum_comm]; exact sum_congr rfl (fun _ _ => (sum_filter _ _).symm)
    _ ≤ ∑ _z₁ : TPt d m, (C_b d * Real.exp (-c_b d * ((m / 100 : ℕ) : ℝ) ^ (γ_b d))) :=
        sum_le_sum (fun z₁ _ => dirty_cluster_tail_eq_b hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B z₁ (m / 100) (by omega) (by omega))
    _ = C_b d * (m : ℝ) ^ d * Real.exp (-c_b d * ((m / 100 : ℕ) : ℝ) ^ (γ_b d)) := by
        have hcard : Fintype.card (TPt d m) = m ^ d := by simp [TPt, ZMod.card]
        rw [sum_const, card_univ, hcard, nsmul_eq_mul]; push_cast; ring

end Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
