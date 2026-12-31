import Mathlib
import Conjectures.EdgePublic.FerroSingleDeficitEntropy
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothGrand

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroPermCmp

/-!
1-particle smoothed kernel `vBoxKernel` bounds and dyadic coarse-scale tree reduction
for the shifted-box residual operator `β' ((1 - δ) H - α V^τ)`, following Chapter 30 §§3-4 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section SmoothKernel1P

/-- `muKernel` is even: `muKernel l l0 (-u) = muKernel l l0 u`. -/
lemma muKernel_neg (l l0 : ℕ) (u : Torus l) : muKernel l l0 (-u) = muKernel l l0 u := by
  unfold muKernel; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hiff : boxEmb (0 : Torus l) b - boxEmb (0 : Torus l) a = -u ↔
      boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u := by
    constructor <;> intro h
    · have := congrArg Neg.neg h; simpa [sub_eq_add_neg, add_comm] using this
    · have := congrArg Neg.neg h; simpa [sub_eq_add_neg, add_comm] using this
  by_cases h : boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma boxEmb_zero_inj {l l0 : ℕ} (hl0R : l0 ≤ l + 3) :
    Function.Injective (boxEmb (0 : Torus l) : BoxPt l0 l0 l0 → Torus l) := by
  intro a b h
  have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
  simp only [boxEmb, Pi.zero_apply, zero_add] at h0 h1 h2
  have hinj : ∀ {x y : Fin l0}, ((x.val : ℕ) : ZMod (l + 3)) = ((y.val : ℕ) : ZMod (l + 3)) → x = y := by
    intro x y he
    have := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le x.isLt hl0R),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le y.isLt hl0R)] at this
    exact Fin.ext this
  cases a with | mk a0 a12 => cases a12 with | mk a1 a2 =>
  cases b with | mk b0 b12 => cases b12 with | mk b1 b2 =>
  exact Prod.ext (hinj h0) (Prod.ext (hinj h1) (hinj h2))

lemma muKernel_le_inv_cube {l l0 : ℕ} (hl0 : 1 ≤ l0) (hl0R : l0 ≤ l + 3) (u : Torus l) :
    muKernel l l0 u ≤ ((l0 : ℝ) ^ 3)⁻¹ := by
  have hl0_pos : (0 : ℝ) < l0 := by exact_mod_cast hl0
  unfold muKernel
  have hsum : ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) ≤
      (l0 : ℝ) ^ 3 := by
    rw [Finset.sum_comm]
    have hpt : ∀ b : BoxPt l0 l0 l0,
        ∑ a : BoxPt l0 l0 l0, (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) ≤ 1 := by
      intro b
      by_cases hex : ∃ a : BoxPt l0 l0 l0, boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u
      · obtain ⟨a0, ha0⟩ := hex
        rw [Finset.sum_eq_single a0]
        · rw [ite_eq_left ha0]
        · intro a _ hne
          refine ite_eq_right fun ha => hne (boxEmb_zero_inj hl0R ?_)
          exact sub_left_inj.mp (ha.trans ha0.symm)
        · intro h; exact absurd (Finset.mem_univ a0) h
      · push Not at hex
        rw [Finset.sum_eq_zero fun a _ => ite_eq_right (hex a)]; exact zero_le_one
    calc _ ≤ ∑ _b : BoxPt l0 l0 l0, (1 : ℝ) := Finset.sum_le_sum fun b _ => hpt b
      _ = (l0 : ℝ) ^ 3 := by simp [BoxPt, Fintype.card_prod, Fintype.card_fin]; ring
  calc _ ≤ ((l0 : ℝ) ^ 6)⁻¹ * (l0 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((l0 : ℝ) ^ 3)⁻¹ := by field_simp

lemma muKernel_eq_zero_of_large_coord {l l0 : ℕ} (hl0R : l0 ≤ l + 3) {u : Torus l}
    (i : Fin 3) (hlo : l0 ≤ (u i).val) (hhi : (u i).val + l0 ≤ l + 3) :
    muKernel l l0 u = 0 := by
  unfold muKernel
  suffices h : ∀ a b : BoxPt l0 l0 l0, boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b ≠ u by
    rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right (h a b), mul_zero]
  intro a b he
  have hci : (boxEmb (0 : Torus l) a i) - (boxEmb (0 : Torus l) b i) = u i := congr_fun he i
  have ha_lt : (boxEmb (0 : Torus l) a i).val < l0 := by
    fin_cases i <;> simp only [boxEmb, Pi.zero_apply, zero_add] <;>
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Fin.isLt _) hl0R)] <;> exact Fin.isLt _
  have hb_lt : (boxEmb (0 : Torus l) b i).val < l0 := by
    fin_cases i <;> simp only [boxEmb, Pi.zero_apply, zero_add] <;>
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Fin.isLt _) hl0R)] <;> exact Fin.isLt _
  set av := (boxEmb (0 : Torus l) a i).val
  set bv := (boxEmb (0 : Torus l) b i).val
  have hnat : ((av : ZMod (l + 3)) - (bv : ZMod (l + 3))) = u i := by
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  by_cases hge : bv ≤ av
  · have hsub : ((av - bv : ℕ) : ZMod (l + 3)) = u i := by
      rw [Nat.cast_sub hge]; exact hnat
    have hv := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt (by omega)] at hv; omega
  · have hsub : ((l + 3 + av - bv : ℕ) : ZMod (l + 3)) = u i := by
      rw [show (l + 3 + av - bv : ℕ) = (l + 3) - (bv - av) by omega, Nat.cast_sub (by omega),
        ZMod.natCast_self, zero_sub, Nat.cast_sub (by omega)]; rw [← hnat]; ring
    have hv := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt (by omega)] at hv; omega

/-- 1D `L¹` shift bound: `∑_u |muKernel (u - e_j) - muKernel u| ≤ 2 / l0`. -/
lemma muKernel_shift_l1_le {l l0 : ℕ} (hl0 : 1 ≤ l0) (hl0R : 2 * l0 < l + 3) (j : Fin 3) :
    ∑ u : Torus l, |muKernel l l0 (u - unitVec l j) - muKernel l l0 u| ≤ 2 / (l0 : ℝ) := by
  have hl0_pos : (0 : ℝ) < l0 := by exact_mod_cast hl0
  let S0 : Finset (Torus l) := Finset.univ.image (boxEmb (0 : Torus l) : BoxPt l0 l0 l0 → Torus l)
  let S1 : Finset (Torus l) := S0.image (· + unitVec l j)
  have hmem_emb : ∀ u : Torus l,
      muKernel l l0 u = ((l0 : ℝ) ^ 6)⁻¹ * ∑ y ∈ S0, (if u + y ∈ S0 then (1 : ℝ) else 0) := by
    intro u; unfold muKernel; congr 1
    rw [Finset.sum_comm, Finset.sum_image (fun a _ b _ h => boxEmb_zero_inj (by omega) h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : u + boxEmb (0 : Torus l) b ∈ S0
    · rw [ite_eq_left h]
      obtain ⟨a0, _, ha0⟩ := Finset.mem_image.mp h
      rw [Finset.sum_eq_single a0]
      · rw [ite_eq_left (by rw [ha0]; abel)]
      · intro a _ hne; refine ite_eq_right fun ha => hne (boxEmb_zero_inj (by omega : l0 ≤ l + 3) ?_)
        have : boxEmb (0 : Torus l) a = u + boxEmb (0 : Torus l) b := by rw [← ha]; abel
        exact this.trans ha0.symm
      · intro hm; exact absurd (Finset.mem_univ a0) hm
    · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => h ?_
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by rw [← ha]; abel⟩
  have hmem_shift : ∀ u : Torus l,
      muKernel l l0 (u - unitVec l j) = ((l0 : ℝ) ^ 6)⁻¹ * ∑ y ∈ S0, (if u + y ∈ S1 then (1 : ℝ) else 0) := by
    intro u; rw [hmem_emb]; congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have hiff : u - unitVec l j + y ∈ S0 ↔ u + y ∈ S1 := by
      simp only [S1, Finset.mem_image]
      constructor
      · intro h; exact ⟨u - unitVec l j + y, h, by abel⟩
      · rintro ⟨w, hw, he⟩
        have hw' : u - unitVec l j + y = w := by
          calc u - unitVec l j + y = (u + y) - unitVec l j := by abel
            _ = (w + unitVec l j) - unitVec l j := by rw [← he]
            _ = w := by abel
        exact hw' ▸ hw
    by_cases h : u - unitVec l j + y ∈ S0
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  have hdiff_pt : ∀ u : Torus l,
      |muKernel l l0 (u - unitVec l j) - muKernel l l0 u| ≤
        ((l0 : ℝ) ^ 6)⁻¹ * ∑ y ∈ S0, (if (u + y ∈ S1 ∧ u + y ∉ S0) ∨ (u + y ∈ S0 ∧ u + y ∉ S1) then (1 : ℝ) else 0) := by
    intro u; rw [hmem_shift, hmem_emb, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    by_cases h1 : u + y ∈ S1 <;> by_cases h0 : u + y ∈ S0 <;> simp [h1, h0]
  have hS0_card : S0.card = l0 ^ 3 := by
    rw [Finset.card_image_of_injective _ (boxEmb_zero_inj (by omega))]
    simp [BoxPt, Fintype.card_prod, Fintype.card_fin]; ring
  have hS0_iff : ∀ w : Torus l, w ∈ S0 ↔ ∀ i : Fin 3, (w i).val < l0 := by
    intro w; constructor
    · rintro hw i; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
      fin_cases i <;> simp only [boxEmb, Pi.zero_apply, zero_add] <;>
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Fin.isLt _) (by omega))] <;> exact Fin.isLt _
    · intro hw
      refine Finset.mem_image.mpr ⟨(⟨(w 0).val, hw 0⟩, (⟨(w 1).val, hw 1⟩, ⟨(w 2).val, hw 2⟩)),
        Finset.mem_univ _, ?_⟩
      funext i; fin_cases i <;> simp [boxEmb]
  have hsdiff_card : (S0 \ S1).card ≤ l0 ^ 2 ∧ (S1 \ S0).card ≤ l0 ^ 2 := by
    have hcard_slice : ∀ (c : ZMod (l + 3)),
        (S0.filter fun w : Torus l => w j = c).card ≤ l0 ^ 2 := fun c => by
      let f : ↥(S0.filter fun w : Torus l => w j = c) → Fin l0 × Fin l0 := fun ⟨w, hw⟩ =>
        have hlt := (hS0_iff w).mp (Finset.mem_filter.mp hw).1
        match j with
        | 0 => (⟨(w 1).val, hlt 1⟩, ⟨(w 2).val, hlt 2⟩)
        | 1 => (⟨(w 0).val, hlt 0⟩, ⟨(w 2).val, hlt 2⟩)
        | 2 => (⟨(w 0).val, hlt 0⟩, ⟨(w 1).val, hlt 1⟩)
      have hinj : Function.Injective f := by
        rintro ⟨w1, hw1⟩ ⟨w2, hw2⟩ he
        have hc1 := (Finset.mem_filter.mp hw1).2
        have hc2 := (Finset.mem_filter.mp hw2).2
        apply Subtype.ext; funext i
        fin_cases j <;> fin_cases i
        · exact hc1.trans hc2.symm
        · exact ZMod.val_injective _ (congrArg (fun p : Fin l0 × Fin l0 => p.1.val) he)
        · exact ZMod.val_injective _ (congrArg (fun p : Fin l0 × Fin l0 => p.2.val) he)
        · exact ZMod.val_injective _ (congrArg (fun p : Fin l0 × Fin l0 => p.1.val) he)
        · exact hc1.trans hc2.symm
        · exact ZMod.val_injective _ (congrArg (fun p : Fin l0 × Fin l0 => p.2.val) he)
        · exact ZMod.val_injective _ (congrArg (fun p : Fin l0 × Fin l0 => p.1.val) he)
        · exact ZMod.val_injective _ (congrArg (fun p : Fin l0 × Fin l0 => p.2.val) he)
        · exact hc1.trans hc2.symm
      have hcard := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
      exact hcard.trans_eq (sq l0).symm
    constructor
    · refine (Finset.card_le_card (s := S0 \ S1) (t := S0.filter fun w => w j = 0) ?_).trans (hcard_slice 0)
      intro w hw; obtain ⟨hw0, hwn1⟩ := Finset.mem_sdiff.mp hw
      refine Finset.mem_filter.mpr ⟨hw0, ?_⟩
      by_contra hne
      have hpos : 1 ≤ (w j).val := Nat.pos_of_ne_zero fun h0 =>
        hne (ZMod.val_injective _ (h0.trans ZMod.val_zero.symm))
      have hw_lt := (hS0_iff w).mp hw0
      apply hwn1; refine Finset.mem_image.mpr ⟨w - unitVec l j, (hS0_iff _).mpr fun i => ?_, by abel⟩
      by_cases hij : i = j
      · subst hij; simp only [Pi.sub_apply, unitVec, ite_true]
        have he : w i - 1 = (((w i).val - 1 : ℕ) : ZMod (l + 3)) := by
          rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [he, ZMod.val_natCast_of_lt (by have := hw_lt i; omega)]; have := hw_lt i; omega
      · simp only [Pi.sub_apply, unitVec, hij, ite_false, sub_zero]; exact hw_lt i
    · have hsub : S1 \ S0 ⊆ (S0.filter fun w => w j = ((l0 - 1 : ℕ) : ZMod (l + 3))).image (· + unitVec l j) := by
        intro w hw; obtain ⟨hw1, hwn0⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp hw1
        have hx_lt := (hS0_iff x).mp hx0
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx0, ?_⟩, rfl⟩
        by_contra hne
        have hlt' : (x j).val + 1 < l0 := by
          have := hx_lt j
          have hne_v : (x j).val ≠ l0 - 1 := fun he => hne (by rw [← ZMod.natCast_zmod_val (x j), he])
          omega
        apply hwn0; refine (hS0_iff _).mpr fun i => ?_
        by_cases hij : i = j
        · subst hij; simp only [Pi.add_apply, unitVec, ite_true]
          have he : x i + 1 = (((x i).val + 1 : ℕ) : ZMod (l + 3)) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [he, ZMod.val_natCast_of_lt (by omega)]; exact hlt'
        · simp only [Pi.add_apply, unitVec, hij, ite_false, add_zero]; exact hx_lt i
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard_slice _))
  calc ∑ u : Torus l, |muKernel l l0 (u - unitVec l j) - muKernel l l0 u|
      ≤ ((l0 : ℝ) ^ 6)⁻¹ * ∑ u : Torus l, ∑ y ∈ S0,
          (if (u + y ∈ S1 ∧ u + y ∉ S0) ∨ (u + y ∈ S0 ∧ u + y ∉ S1) then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => hdiff_pt u
    _ = ((l0 : ℝ) ^ 6)⁻¹ * ∑ y ∈ S0, ∑ w : Torus l,
          (if (w ∈ S1 ∧ w ∉ S0) ∨ (w ∈ S0 ∧ w ∉ S1) then (1 : ℝ) else 0) := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ => rfl
    _ = ((l0 : ℝ) ^ 6)⁻¹ * ((S0.card : ℝ) * (((S1 \ S0) ∪ (S0 \ S1)).card : ℝ)) := by
        congr 1
        have hw : ∑ w : Torus l, (if (w ∈ S1 ∧ w ∉ S0) ∨ (w ∈ S0 ∧ w ∉ S1) then (1 : ℝ) else 0) =
            (((S1 \ S0) ∪ (S0 \ S1)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun w => by
            simp [Finset.mem_sdiff, Finset.mem_union]))
        simp_rw [hw, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((l0 : ℝ) ^ 6)⁻¹ * ((l0 : ℝ) ^ 3 * (2 * (l0 : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
        · rw [hS0_card]; exact_mod_cast le_rfl
        · have hu : ((S1 \ S0) ∪ (S0 \ S1)).card ≤ (S1 \ S0).card + (S0 \ S1).card := Finset.card_union_le _ _
          have : ((S1 \ S0) ∪ (S0 \ S1)).card ≤ 2 * l0 ^ 2 := by omega
          exact_mod_cast this
    _ = 2 / (l0 : ℝ) := by field_simp

/-- Translation-invariant 1-particle smoothed kernel on a rectangular box `Rect L`. -/
noncomputable def vBoxKernel (l l0 n : ℕ) (L : Fin 3 → ℕ) (a b : Rect L) : ℝ :=
  vTorusKernel l l0 n (fun i => ((a i).val : ZMod (l + 3))) (fun i => ((b i).val : ZMod (l + 3)))

lemma vBoxKernel_nonneg (l l0 n : ℕ) (L : Fin 3 → ℕ) (a b : Rect L) :
    0 ≤ vBoxKernel l l0 n L a b :=
  vTorusKernel_nonneg l l0 n _ _

lemma vBoxKernel_symm {l l0 n : ℕ} (hn : 1 ≤ n) (L : Fin 3 → ℕ) (a b : Rect L) :
    vBoxKernel l l0 n L a b = vBoxKernel l l0 n L b a := by
  unfold vBoxKernel vTorusKernel
  refine congrArg ((stepVar n)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hneg_mem : ∀ z : ℤ, z ∈ stepSupp n ↔ -z ∈ stepSupp n := fun z => by
    unfold stepSupp; simp only [Finset.mem_union, Finset.mem_Icc]; constructor <;> intro h <;> omega
  refine Finset.sum_bij (fun z _ => -z) (fun z hz => (hneg_mem z).mp hz)
    (fun _ _ _ _ h => neg_injective h)
    (fun z hz => ⟨-z, (hneg_mem (-z)).mpr (by simpa using hz), neg_neg z⟩)
    (fun z _ => ?_)
  have hp : stepProb n (-z) = stepProb n z := stepProb_neg n z
  have hu : (fun j : Fin 3 => ((a j).val : ZMod (l + 3))) - (fun j : Fin 3 => ((b j).val : ZMod (l + 3))) - (-z) • unitVec l i =
      -((fun j : Fin 3 => ((b j).val : ZMod (l + 3))) - (fun j : Fin 3 => ((a j).val : ZMod (l + 3))) - z • unitVec l i) := by
    funext j; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, neg_zsmul]; ring
  rw [hp, hu, muKernel_neg]

lemma vBoxKernel_diag {l l0 n : ℕ} (hn : 1 ≤ n) (hl0 : l0 ≤ n) (hfit : 2 * n + l0 < l + 3)
    (L : Fin 3 → ℕ) (a : Rect L) :
    vBoxKernel l l0 n L a a = 0 := by
  unfold vBoxKernel vTorusKernel
  suffices h : ∀ (i : Fin 3) (z : ℤ), z ∈ stepSupp n → muKernel l l0 (-(z • unitVec l i)) = 0 by
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z hz => by
      rw [sub_self, zero_sub, h i z hz, mul_zero], mul_zero]
  intro i z hz
  have ⟨hlo, hhi⟩ := stepSupp_abs_bounds hz
  have hz_nat : n ≤ z.natAbs ∧ z.natAbs ≤ 2 * n := by
    have h1 : ((n : ℕ) : ℤ) ≤ |z| := by exact_mod_cast hlo
    have h2 : |z| ≤ ((2 * n : ℕ) : ℤ) := by exact_mod_cast (by push_cast; exact hhi : |(z : ℝ)| ≤ ((2 * n : ℕ) : ℝ))
    rw [← Int.natCast_natAbs] at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hval : l0 ≤ (-(z • unitVec l i) i).val ∧ (-(z • unitVec l i) i).val + l0 ≤ l + 3 := by
    simp only [Pi.smul_apply, unitVec, ite_true, zsmul_one]
    by_cases hzp : 0 ≤ z
    · have hze : (-(z : ZMod (l + 3))) = ((l + 3 - z.natAbs : ℕ) : ZMod (l + 3)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        have := congrArg (fun t : ℤ => (t : ZMod (l + 3))) (Int.natAbs_of_nonneg hzp)
        simp only [Int.cast_natCast] at this; rw [this]
      rw [hze, ZMod.val_natCast_of_lt (by omega)]; omega
    · have hze : (-(z : ZMod (l + 3))) = ((z.natAbs : ℕ) : ZMod (l + 3)) := by
        have := congrArg (fun t : ℤ => (t : ZMod (l + 3))) (show (z.natAbs : ℤ) = -z by omega)
        simp only [Int.cast_natCast, Int.cast_neg] at this; exact this.symm
      rw [hze, ZMod.val_natCast_of_lt (by omega)]; omega
  exact muKernel_eq_zero_of_large_coord (by omega) i hval.1 hval.2

lemma vBoxKernel_le {l l0 n : ℕ} (hl0 : 1 ≤ l0) (hl0R : l0 ≤ l + 3) (hn : 1 ≤ n)
    (L : Fin 3 → ℕ) (a b : Rect L) :
    vBoxKernel l l0 n L a b ≤ 3 / (stepVar n * (l0 : ℝ) ^ 3) := by
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  unfold vBoxKernel vTorusKernel
  calc _ ≤ (stepVar n)⁻¹ * ∑ _i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * ((l0 : ℝ) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (muKernel_le_inv_cube hl0 hl0R _) (stepProb_nonneg n z)) (by positivity)
    _ = 3 / (stepVar n * (l0 : ℝ) ^ 3) := by
        rw [← Finset.sum_mul, stepProb_sum_one hn, one_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp

lemma vBoxKernel_row_sum_le {l l0 n : ℕ} (hl0 : 1 ≤ l0) (hn : 1 ≤ n)
    (L : Fin 3 → ℕ) (hL : ∀ i, L i ≤ l + 3) (a : Rect L) :
    ∑ b : Rect L, vBoxKernel l l0 n L a b ≤ 3 / stepVar n := by
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  let emb : Rect L → Torus l := fun b i => ((b i).val : ZMod (l + 3))
  have hinj : Function.Injective emb := by
    intro b1 b2 h; funext i
    have := congrArg ZMod.val (congr_fun h i)
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (b1 i).isLt (hL i)),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (b2 i).isLt (hL i))] at this
    exact Fin.ext this
  have hle_torus : ∑ b : Rect L, vBoxKernel l l0 n L a b ≤ ∑ y : Torus l, vTorusKernel l l0 n (emb a) y := by
    have heq : ∑ b : Rect L, vBoxKernel l l0 n L a b = ∑ y ∈ Finset.univ.image emb, vTorusKernel l l0 n (emb a) y :=
      (Finset.sum_image (fun x _ y _ h => hinj h)).symm
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => vTorusKernel_nonneg l l0 n _ _
  refine hle_torus.trans_eq ?_
  unfold vTorusKernel
  rw [← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin 3, ∑ y : Torus l, ∑ z ∈ stepSupp n, stepProb n z * muKernel l l0 (y - emb a - z • unitVec l i) = 1 := by
    intro i; rw [Finset.sum_comm]
    have hz : ∀ z : ℤ, ∑ y : Torus l, stepProb n z * muKernel l l0 (y - emb a - z • unitVec l i) = stepProb n z := by
      intro z; rw [← Finset.mul_sum]
      have he : ∑ y : Torus l, muKernel l l0 (y - emb a - z • unitVec l i) = ∑ u : Torus l, muKernel l l0 u :=
        Fintype.sum_equiv (Equiv.subRight (emb a + z • unitVec l i)) _ _ fun y => by
          change muKernel l l0 (y - emb a - z • unitVec l i) = muKernel l l0 (y - (emb a + z • unitVec l i))
          congr 1; abel
      rw [he, muKernel_sum_one hl0, mul_one]
    simp_rw [hz, stepProb_sum_one hn]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

lemma vBoxKernel_diff_l1_le {l l0 n : ℕ} (hl0 : 1 ≤ l0) (hl0R : 2 * l0 < l + 3) (hn : 1 ≤ n)
    (L : Fin 3 → ℕ) (hL : ∀ i, L i ≤ l + 3) (a a' : Rect L) (j : Fin 3)
    (hadj : (fun i => ((a' i).val : ZMod (l + 3))) = (fun i => ((a i).val : ZMod (l + 3))) + unitVec l j) :
    ∑ b : Rect L, |vBoxKernel l l0 n L a' b - vBoxKernel l l0 n L a b| ≤ 6 / (stepVar n * (l0 : ℝ)) := by
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  let emb : Rect L → Torus l := fun b i => ((b i).val : ZMod (l + 3))
  have hinj : Function.Injective emb := by
    intro b1 b2 h; funext i
    have := congrArg ZMod.val (congr_fun h i)
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (b1 i).isLt (hL i)),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (b2 i).isLt (hL i))] at this
    exact Fin.ext this
  have hle_torus : ∑ b : Rect L, |vBoxKernel l l0 n L a' b - vBoxKernel l l0 n L a b| ≤
      ∑ y : Torus l, |vTorusKernel l l0 n (emb a') y - vTorusKernel l l0 n (emb a) y| := by
    let g : Torus l → ℝ := fun y => |vTorusKernel l l0 n (emb a') y - vTorusKernel l l0 n (emb a) y|
    have heq : ∑ b : Rect L, g (emb b) = ∑ y ∈ Finset.univ.image emb, g y :=
      (Finset.sum_image (f := g) (fun x _ y _ h => hinj h)).symm
    exact (le_of_eq heq).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)
  refine hle_torus.trans ?_
  have hpt : ∀ y : Torus l,
      |vTorusKernel l l0 n (emb a') y - vTorusKernel l l0 n (emb a) y| ≤
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        |muKernel l l0 ((y - emb a - z • unitVec l i) - unitVec l j) -
          muKernel l l0 (y - emb a - z • unitVec l i)| := by
    intro y; unfold vTorusKernel; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (stepProb_nonneg n z)]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (stepProb_nonneg n z)
    have hae : y - emb a' - z • unitVec l i = (y - emb a - z • unitVec l i) - unitVec l j := by
      rw [show emb a' = emb a + unitVec l j from hadj]; abel
    rw [hae]
  calc _ ≤ (stepVar n)⁻¹ * ∑ y : Torus l, ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
            |muKernel l l0 ((y - emb a - z • unitVec l i) - unitVec l j) -
              muKernel l l0 (y - emb a - z • unitVec l i)| := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ => hpt y
    _ = (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
          ∑ u : Torus l, |muKernel l l0 (u - unitVec l j) - muKernel l l0 u| := by
          congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum]; congr 1
          exact Fintype.sum_equiv (Equiv.subRight (emb a + z • unitVec l i)) _ _ fun y => by
            change |muKernel l l0 ((y - emb a - z • unitVec l i) - unitVec l j) -
                muKernel l l0 (y - emb a - z • unitVec l i)| =
              |muKernel l l0 ((y - (emb a + z • unitVec l i)) - unitVec l j) -
                muKernel l l0 (y - (emb a + z • unitVec l i))|
            rw [show y - emb a - z • unitVec l i = y - (emb a + z • unitVec l i) by abel]
    _ ≤ (stepVar n)⁻¹ * ∑ _i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * (2 / (l0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (muKernel_shift_l1_le hl0 hl0R j) (stepProb_nonneg n z)) (by positivity)
    _ = 6 / (stepVar n * (l0 : ℝ)) := by
          rw [← Finset.sum_mul, stepProb_sum_one hn, one_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp; ring

/-- `vTorusKernel` is symmetric: `vTorusKernel x y = vTorusKernel y x`. -/
lemma vTorusKernel_symm {l l0 n : ℕ} (hn : 1 ≤ n) (x y : Torus l) :
    vTorusKernel l l0 n x y = vTorusKernel l l0 n y x := by
  unfold vTorusKernel
  refine congrArg ((stepVar n)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hneg_mem : ∀ z : ℤ, z ∈ stepSupp n ↔ -z ∈ stepSupp n := fun z => by
    unfold stepSupp; simp only [Finset.mem_union, Finset.mem_Icc]; constructor <;> intro h <;> omega
  refine Finset.sum_bij (fun z _ => -z) (fun z hz => (hneg_mem z).mp hz)
    (fun _ _ _ _ h => neg_injective h)
    (fun z hz => ⟨-z, (hneg_mem (-z)).mpr (by simpa using hz), neg_neg z⟩)
    (fun z _ => ?_)
  have hp : stepProb n (-z) = stepProb n z := stepProb_neg n z
  have hu : x - y - (-z) • unitVec l i = -(y - x - z • unitVec l i) := by
    funext j; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, neg_zsmul]; ring
  rw [hp, hu, muKernel_neg]

lemma vGridKernel_symm {l l0 n m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) (hn : 1 ≤ n) (τ x y : Torus l) :
    vGridKernel (l0 := l0) (n := n) hq hl hu τ x y =
      vGridKernel (l0 := l0) (n := n) hq hl hu τ y x := by
  unfold vGridKernel
  have hiff : sameShiftBox hq hl hu τ x y ↔ sameShiftBox hq hl hu τ y x :=
    ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
  by_cases hs : sameShiftBox hq hl hu τ x y
  · rw [ite_eq_left hs, ite_eq_left (hiff.mp hs), vTorusKernel_symm hn]
  · rw [ite_eq_right hs, ite_eq_right (mt hiff.mpr hs)]

end SmoothKernel1P

section CoarsePotTree

/-- Symmetric adjacency kernel of `rectBox L` (equals `1` on each undirected bond, `0` on diag). -/
noncomputable def symBoardKernel (G : Board) (x y : X G) : ℝ :=
  (boardKernel G x y + boardKernel G y x) / 2

lemma opMat_symBoardKernel (G : Board) (p : ℕ) :
    opMat G (symBoardKernel G) p = HMat G p := by
  rw [← opMat_boardKernel G p]
  ext A B
  have hq : ∀ v : HSec G p → ℝ, dotProduct v (opMat G (symBoardKernel G) p *ᵥ v) =
      dotProduct v (opMat G (boardKernel G) p *ᵥ v) := fun v => by
    rw [opMat_quad, opMat_quad]; congr 1
    simp_rw [symBoardKernel, add_div, add_mul, Finset.sum_add_distrib]
    have hsw : ∑ x : X G, ∑ y : X G, boardKernel G y x / 2 *
          ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        ∑ x : X G, ∑ y : X G, boardKernel G x y / 2 *
          ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [Equiv.swap_comm]
    rw [hsw]
    have hadd : ∀ a : ℝ, a / 2 + a / 2 = a := fun a => by ring
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
  set D := opMat G (symBoardKernel G) p - opMat G (boardKernel G) p
  have hsym : Dᵀ = D := by
    have h1 := (opMat_isHermitian G (symBoardKernel G) p).sub (opMat_isHermitian G (boardKernel G) p)
    simpa [D, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hzero : ∀ v, dotProduct v (D *ᵥ v) = 0 := fun v => by
    dsimp [D]; rw [Matrix.sub_mulVec, dotProduct_sub, hq v, sub_self]
  have hpol : ∀ u w, dotProduct u (D *ᵥ w) = 0 := fun u w => by
    have h1 := hzero (u + w); have h2 := hzero u; have h3 := hzero w
    have hsw : dotProduct w (D *ᵥ u) = dotProduct u (D *ᵥ w) := by
      rw [dotProduct_comm w, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, hsw] at h1
    linarith only [h1]
  have h := hpol (Pi.single A 1) (Pi.single B 1)
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul] at h
  exact sub_eq_zero.mp h

lemma symBoardKernel_rectBox_eq_neg_rectLap (L : Fin 3 → ℕ) (x y : Rect L) (hne : x ≠ y) :
    symBoardKernel (rectBox L) x y = -rectLap false L x y := by
  have h1 : ∀ a b : Rect L, a ≠ b →
      boardKernel (rectBox L) a b =
        ∑ i : Fin 3, if Function.update a i (b i) = b ∧ (a i).val + 1 = (b i).val then (1 : ℝ) else 0 := by
    intro a b hab; unfold boardKernel
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if Function.update a i (nextSite (a i)) = b then (1 : ℝ) else 0) = _
    by_cases hup : Function.update a i (b i) = b ∧ (a i).val + 1 = (b i).val
    · rw [ite_eq_left hup, ite_eq_left]
      have hns : nextSite (a i) = b i := by
        unfold nextSite; rw [dite_eq_left (by have := (b i).isLt; omega)]; exact Fin.ext hup.2
      rw [hns]; exact hup.1
    · rw [ite_eq_right hup, ite_eq_right]
      intro he; apply hup
      have hi : nextSite (a i) = b i := by simpa using congr_fun he i
      refine ⟨by rwa [hi] at he, ?_⟩
      unfold nextSite at hi; split_ifs at hi with hlt
      · exact congrArg Fin.val hi
      · exfalso; apply hab; rw [← he]; simp only [hi]
        rw [show nextSite (b i) = b i from by
          unfold nextSite; rw [dite_eq_right (by rw [← hi]; exact hlt)]]
        rw [← hi]; exact (Function.update_eq_self i a).symm
  unfold symBoardKernel
  rw [h1 x y hne, h1 y x hne.symm, rectLap_entry]
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : Function.update x i (y i) = y ↔ Function.update y i (x i) = x := by
    constructor <;> intro e <;> funext j <;> (by_cases hj : j = i)
    · subst hj; simp
    · have := congr_fun e j; simp [hj] at this ⊢; exact this.symm
    · subst hj; simp
    · have := congr_fun e j; simp [hj] at this ⊢; exact this.symm
  by_cases hu : Function.update x i (y i) = y
  · have hne_i : x i ≠ y i := fun e => hne (by rw [← hu, ← e, Function.update_eq_self])
    rw [ite_eq_left hu]
    simp only [hu, hiff.mp hu, true_and, pathLap, hne_i, ite_false]
    by_cases h12 : (x i).val + 1 = (y i).val
    · have h21 : ¬ ((y i).val + 1 = (x i).val) := by omega
      simp [h12, h21]
    · by_cases h21 : (y i).val + 1 = (x i).val
      · simp [h12, h21]
      · simp [h12, h21]
  · simp [hu, mt hiff.mpr hu]

/-- Sub-rectangle `[lo i, hi i)` of the grid of blocks `Fin q`. -/
def subBoxLen (l m q : ℕ) (lo hi : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
  ∑ a ∈ (Finset.Ico (lo i) (hi i)), if a < (l + 3) - q * m then m + 1 else m

def subBoxOff (l m q : ℕ) (lo : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
  ∑ a ∈ Finset.range (lo i), if a < (l + 3) - q * m then m + 1 else m

lemma subBoxOff_add_len (l m q : ℕ) {lo hi : Fin 3 → ℕ} {i : Fin 3} (h : lo i ≤ hi i) :
    subBoxOff l m q lo i + subBoxLen l m q lo hi i = subBoxOff l m q hi i := by
  unfold subBoxOff subBoxLen
  exact Finset.sum_range_add_sum_Ico _ h

lemma subBoxOff_zero (l m q : ℕ) : subBoxOff l m q (fun _ => 0) = fun _ => 0 := by
  funext i; simp [subBoxOff]

lemma subBoxOff_top {l m q : ℕ} (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1)) (i : Fin 3) :
    subBoxOff l m q (fun _ => q) i = l + 3 := by
  unfold subBoxOff
  set r := (l + 3) - q * m
  have hr_le : r ≤ q := by
    have : q * (m + 1) = q * m + q := by ring
    omega
  have h1 : ∀ a ∈ Finset.range q, (if a < r then m + 1 else m) = m + if a < r then 1 else 0 := by
    intro a _; split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ∑ a ∈ Finset.range q, (if a < r then 1 else 0) = r := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have : (Finset.range q).filter (· < r) = Finset.range r := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  rw [h2]; omega

lemma subBoxLen_single {l m q : ℕ} (b : Fin 3 → Fin q) (i : Fin 3) :
    subBoxLen l m q (fun j => (b j).val) (fun j => (b j).val + 1) i = blockLen l m q (b i) := by
  unfold subBoxLen blockLen
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton]

lemma subBoxLen_le {l m q : ℕ} {lo hi : Fin 3 → ℕ} (i : Fin 3) :
    subBoxLen l m q lo hi i ≤ (hi i - lo i) * (m + 1) := by
  unfold subBoxLen
  calc _ ≤ ∑ _a ∈ Finset.Ico (lo i) (hi i), (m + 1) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = (hi i - lo i) * (m + 1) := by simp

lemma subBoxLen_pos {l m q : ℕ} (hm : 0 < m) {lo hi : Fin 3 → ℕ} {i : Fin 3} (hlt : lo i < hi i) :
    0 < subBoxLen l m q lo hi i := by
  unfold subBoxLen
  exact Finset.sum_pos (fun _ _ => by split_ifs <;> omega) (Finset.nonempty_Ico.mpr hlt)

/-- Grid-restricted smoothed kernel on a sub-rectangle `[lo, hi)` of `cubeBoard l`. -/
noncomputable def subVKernel {l l0 n m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) (lo hi : Fin 3 → ℕ)
    (a b : Rect (subBoxLen l m q lo hi)) : ℝ :=
  let ea : FerroPermCmp.Torus l := fun i => ((subBoxOff l m q lo i + (a i).val : ℕ) : ZMod (l + 3))
  let eb : FerroPermCmp.Torus l := fun i => ((subBoxOff l m q lo i + (b i).val : ℕ) : ZMod (l + 3))
  vGridKernel (l0 := l0) (n := n) hq hl hu 0 ea eb

/-- Total residual kernel `t • symBoardKernel + (1 - δ) * β' • symBoardKernel - α * β' • subVKernel`. -/
noncomputable def resKernel {l l0 n m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) (β' δ α t : ℝ) (lo hi : Fin 3 → ℕ)
    (a b : Rect (subBoxLen l m q lo hi)) : ℝ :=
  (t + (1 - δ) * β') * symBoardKernel (rectBox (subBoxLen l m q lo hi)) a b -
    α * β' * subVKernel (l0 := l0) (n := n) hq hl hu lo hi a b

lemma resKernel_sub_pos {l l0 n m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) (β' δ α t : ℝ) (lo hi : Fin 3 → ℕ) :
    resKernel (l0 := l0) (n := n) hq hl hu β' δ α t lo hi =
      fun a b => resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi a b +
        t * symBoardKernel (rectBox (subBoxLen l m q lo hi)) a b := by
  funext a b; unfold resKernel; ring

/-- Shift on `grandMat` for `resKernel` (adding `t - s` to `H`, paying `a` on `b`)! -/
lemma grandMat_res_shift {l l0 n m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) {β' δ α s t a b : ℝ} {lo hi : Fin 3 → ℕ}
    (ha : 0 ≤ a) (r : ℝ) (hr : 0 < r) (hL : ∀ i, (subBoxLen l m q lo hi i : ℝ) ≤ r)
    (hst : s + 24 * r ^ 2 * a ≤ t) :
    topZMat (rectBox (subBoxLen l m q lo hi))
        (resKernel (l0 := l0) (n := n) hq hl hu β' δ α t lo hi) b ≤
      grandMat (rectBox (subBoxLen l m q lo hi))
        (resKernel (l0 := l0) (n := n) hq hl hu β' δ α s lo hi) (b + a) := by
  refine le_trans ?_ (topZMat_le_grandMat _ _ _)
  have hcmp := rect_compare hL
  rw [resKernel_sub_pos (t := t), resKernel_sub_pos (t := s)]
  -- `opMat symBoardKernel = opMat boardKernel = HMat`
  have h1 := topZMat_shift (rectBox (subBoxLen l m q lo hi))
    (K := resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi)
    hcmp (by positivity : 0 < 24 * r ^ 2) ha hst (b := b)
  have hop_eq : ∀ (p : ℕ) (u : ℝ),
      opMat (rectBox (subBoxLen l m q lo hi))
        (fun x y => resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi x y +
          u * boardKernel (rectBox (subBoxLen l m q lo hi)) x y) p =
      opMat (rectBox (subBoxLen l m q lo hi))
        (fun x y => resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi x y +
          u * symBoardKernel (rectBox (subBoxLen l m q lo hi)) x y) p := fun p u => by
    let G := rectBox (subBoxLen l m q lo hi)
    let K0 : X G → X G → ℝ := resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi
    change opMat G (fun x y => K0 x y + u * boardKernel G x y) p =
      opMat G (fun x y => K0 x y + u * symBoardKernel G x y) p
    rw [opMat_add G K0 _ p, opMat_add G K0 _ p, opMat_smul G u _ p, opMat_smul G u _ p,
      opMat_boardKernel G p, opMat_symBoardKernel G p]
  have htr_eq : ∀ (p : ℕ) (u : ℝ),
      kerSpTrace (rectBox (subBoxLen l m q lo hi))
        (fun x y => resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi x y +
          u * symBoardKernel (rectBox (subBoxLen l m q lo hi)) x y) p =
      kerSpTrace (rectBox (subBoxLen l m q lo hi))
        (fun x y => resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi x y +
          u * boardKernel (rectBox (subBoxLen l m q lo hi)) x y) p := fun p u => by
    refine le_antisymm ?_ ?_ <;> exact kerSpTrace_mono fun v _ => by rw [hop_eq p u]
  refine le_trans (le_of_eq ?_) (h1.trans_eq ?_)
  · exact Finset.sum_congr rfl fun p _ => congrArg _ (htr_eq p t)
  · exact Finset.sum_congr rfl fun p _ => congrArg _ (htr_eq p s).symm

private lemma sum_if_lt_range (n r m : ℕ) :
    ∑ a ∈ Finset.range n, (if a < r then m + 1 else m) = n * m + min n r := by
  have h1 : ∀ a ∈ Finset.range n, (if a < r then m + 1 else m) = m + if a < r then 1 else 0 :=
    fun _ _ => by split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  rw [show (Finset.range n).filter (· < r) = Finset.range (min n r) from by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

private lemma subBox_grandMat_split {l l0 n m q : ℕ} (hq : 0 < q) (hm : 0 < m) (hn : 1 ≤ n)
    (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    {β' δ α t a : ℝ} (hβ' : 0 < β') (hδ1 : δ < 1) (ht : 0 ≤ t)
    (lo hi : Fin 3 → ℕ) (i : Fin 3) (mid : ℕ)
    (hbounds : ∀ r, lo r < hi r ∧ hi r ≤ q) (hlm : lo i < mid) (hmh : mid < hi i) :
    grandMat (rectBox (subBoxLen l m q lo hi))
      (resKernel (l0 := l0) (n := n) hq hl hu β' δ α t lo hi) a ≤
    grandMat (rectBox (subBoxLen l m q lo (Function.update hi i mid)))
      (resKernel (l0 := l0) (n := n) hq hl hu β' δ α t lo (Function.update hi i mid)) a *
    grandMat (rectBox (subBoxLen l m q (Function.update lo i mid) hi))
      (resKernel (l0 := l0) (n := n) hq hl hu β' δ α t (Function.update lo i mid) hi) a := by
  let L := subBoxLen l m q lo hi
  let L1 := subBoxLen l m q lo (Function.update hi i mid)
  let L2 := subBoxLen l m q (Function.update lo i mid) hi
  have hadd : L1 i + L2 i = L i := by
    dsimp [L1, L2, L, subBoxLen]; simp only [Function.update_self]
    exact Finset.sum_Ico_consecutive _ hlm.le hmh.le
  have hL1_eq : L1 = Function.update L i (L1 i) := by
    funext r; by_cases hr : r = i
    · subst hr; simp
    · simp [L1, L, subBoxLen, Function.update_of_ne hr]
  have hL2_eq : L2 = Function.update L i (L2 i) := by
    funext r; by_cases hr : r = i
    · subst hr; simp
    · simp [L2, L, subBoxLen, Function.update_of_ne hr]
  let eR : Rect L1 ⊕ Rect L2 ≃ Rect L :=
    (Equiv.sumCongr (Equiv.cast (congrArg Rect hL1_eq)) (Equiv.cast (congrArg Rect hL2_eq))).trans
      (rectSum hadd)
  have hcast_val : ∀ {A B : Fin 3 → ℕ} (h : A = B) (y : Rect A) (r : Fin 3),
      ((Equiv.cast (congrArg Rect h) y) r).val = (y r).val := by
    rintro A _ rfl y r; rfl
  have hval1 : ∀ (x : Rect L1) (r : Fin 3), (eR (.inl x) r).val = (x r).val := by
    intro x r
    change (rectSum hadd (.inl (Equiv.cast (congrArg Rect hL1_eq) x)) r).val = (x r).val
    change (piece (show 0 + L1 i ≤ L i by omega) (Equiv.cast (congrArg Rect hL1_eq) x) r).val = (x r).val
    unfold piece offset; by_cases hr : r = i
    · subst hr; simpa using hcast_val hL1_eq x r
    · simpa [hr] using hcast_val hL1_eq x r
  have hval2 : ∀ (x : Rect L2) (r : Fin 3),
      subBoxOff l m q lo r + (eR (.inr x) r).val =
        subBoxOff l m q (Function.update lo i mid) r + (x r).val := by
    intro x r
    have hpt : (eR (.inr x) r).val = (if r = i then L1 i else 0) + (x r).val := by
      change (rectSum hadd (.inr (Equiv.cast (congrArg Rect hL2_eq) x)) r).val = _
      change (piece (show L1 i + L2 i ≤ L i by omega) (Equiv.cast (congrArg Rect hL2_eq) x) r).val = _
      unfold piece offset; by_cases hr : r = i
      · subst hr; simpa using hcast_val hL2_eq x r
      · simpa [hr] using hcast_val hL2_eq x r
    rw [hpt]; by_cases hr : r = i
    · subst hr; simp only [ite_true]
      rw [← add_assoc, show L1 r = subBoxLen l m q lo (Function.update hi r mid) r from rfl,
        subBoxOff_add_len l m q (by simp; omega : lo r ≤ Function.update hi r mid r)]
      have he : subBoxOff l m q (Function.update hi r mid) r =
          subBoxOff l m q (Function.update lo r mid) r := by
        unfold subBoxOff; simp only [Function.update_self]
      rw [he]
    · simp only [hr, ite_false, zero_add]
      have he : subBoxOff l m q (Function.update lo i mid) r = subBoxOff l m q lo r := by
        unfold subBoxOff; simp only [Function.update_of_ne hr]
      rw [he]
  have hblock_sep : ∀ (x : Rect L1) (y : Rect L2),
      subVKernel (l0 := l0) (n := n) hq hl hu lo hi (eR (.inl x)) (eR (.inr y)) = 0 := by
    intro x y; unfold subVKernel vGridKernel; refine ite_eq_right fun hs => ?_
    have hsi := hs i
    simp only [Pi.zero_apply, sub_zero] at hsi
    have hlo_lt : subBoxOff l m q lo i + (eR (.inl x) i).val <
        subBoxOff l m q (Function.update lo i mid) i := by
      rw [hval1 x i]
      have he : subBoxOff l m q (Function.update lo i mid) i =
          subBoxOff l m q (Function.update hi i mid) i := by
        unfold subBoxOff; simp only [Function.update_self]
      rw [he, ← subBoxOff_add_len l m q (by simp; omega : lo i ≤ Function.update hi i mid i)]
      have hx_lt : (x i).val < subBoxLen l m q lo (Function.update hi i mid) i := (x i).isLt
      exact Nat.add_lt_add_left hx_lt _
    have hhi_ge : subBoxOff l m q (Function.update lo i mid) i ≤
        subBoxOff l m q lo i + (eR (.inr y) i).val := by
      rw [hval2 y i]; exact Nat.le_add_right _ _
    have htop_lt : subBoxOff l m q lo i + (eR (.inr y) i).val < l + 3 := by
      rw [← subBoxOff_top hl hu i]
      have hlen := (eR (.inr y) i).isLt
      have h1 : subBoxOff l m q lo i + L i = subBoxOff l m q hi i := subBoxOff_add_len l m q (hbounds i).1.le
      have h2 : subBoxOff l m q hi i ≤ subBoxOff l m q (fun _ => q) i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (hbounds i).2)
      omega
    have hmid_lt : subBoxOff l m q lo i + (eR (.inl x) i).val < l + 3 := lt_of_lt_of_le (by omega) htop_lt.le
    have hx_b : (blockOf hq hl hu ((subBoxOff l m q lo i + (eR (.inl x) i).val : ℕ) : ZMod (l + 3))).val < mid := by
      have hsp := blockOf_spec hq hl hu ((subBoxOff l m q lo i + (eR (.inl x) i).val : ℕ) : ZMod (l + 3))
      rw [ZMod.val_natCast_of_lt hmid_lt] at hsp
      by_contra hge; push Not at hge
      have hst_ge : subBoxOff l m q (Function.update lo i mid) i ≤
          blockStart l m q (blockOf hq hl hu ((subBoxOff l m q lo i + (eR (.inl x) i).val : ℕ) : ZMod (l + 3))) := by
        unfold subBoxOff blockStart; rw [Function.update_self]
        rw [sum_if_lt_range]
        set c := (blockOf hq hl hu ((subBoxOff l m q lo i + (eR (.inl x) i).val : ℕ) : ZMod (l + 3))).val
        exact Nat.add_le_add (Nat.mul_le_mul_right m hge) (min_le_min_right _ hge)
      omega
    have hy_b : mid ≤ (blockOf hq hl hu ((subBoxOff l m q lo i + (eR (.inr y) i).val : ℕ) : ZMod (l + 3))).val := by
      have hsp := blockOf_spec hq hl hu ((subBoxOff l m q lo i + (eR (.inr y) i).val : ℕ) : ZMod (l + 3))
      rw [ZMod.val_natCast_of_lt htop_lt] at hsp
      by_contra hlt; push Not at hlt
      set c := blockOf hq hl hu ((subBoxOff l m q lo i + (eR (.inr y) i).val : ℕ) : ZMod (l + 3))
      have hend_le : blockStart l m q c + blockLen l m q c ≤
          subBoxOff l m q (Function.update lo i mid) i := by
        unfold subBoxOff blockStart blockLen; rw [Function.update_self]
        rw [sum_if_lt_range]
        set r := (l + 3) - q * m
        by_cases hcr : c.val < r
        · rw [ite_eq_left hcr]
          have hm1 : c.val * m + m ≤ mid * m := by
            calc c.val * m + m = (c.val + 1) * m := by ring
              _ ≤ mid * m := Nat.mul_le_mul_right m hlt
          have hmin1 : min c.val r + 1 ≤ min mid r := by
            rw [min_eq_left hcr.le]; exact le_min (by omega) (by omega)
          omega
        · rw [ite_eq_right hcr]
          have hm1 : c.val * m + m ≤ mid * m := by
            calc c.val * m + m = (c.val + 1) * m := by ring
              _ ≤ mid * m := Nat.mul_le_mul_right m hlt
          have hmin1 : min c.val r ≤ min mid r := min_le_min_right r hlt.le
          omega
      omega
    have heq_v := congrArg Fin.val hsi
    omega
  have hcoeff_nn : 0 ≤ t + (1 - δ) * β' := add_nonneg ht (mul_nonneg (by linarith) hβ'.le)
  have hsum_upd : ∀ (A : Fin 3 → ℕ) (x y : Rect A) (r : Fin 3),
      ∑ z : Fin (A r), (if Function.update x r z = y then pathLap false (A r) (x r) z else (0 : ℝ)) =
        if Function.update x r (y r) = y then pathLap false (A r) (x r) (y r) else 0 := by
    intro A x y r
    by_cases hup : Function.update x r (y r) = y
    · rw [ite_eq_left hup]
      refine (Finset.sum_eq_single (y r) (fun z _ hzy => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans (ite_eq_left hup)
      refine ite_eq_right fun he => hzy ?_
      have hcr : (Function.update x r z) r = y r := congr_fun he r
      rwa [Function.update_self] at hcr
    · rw [ite_eq_right hup]
      refine Finset.sum_eq_zero fun z _ => ite_eq_right fun he => hup ?_
      have hz : z = y r := by
        have hcr : (Function.update x r z) r = y r := congr_fun he r
        rwa [Function.update_self] at hcr
      rwa [← hz]
  refine @grandMat_split (rectBox L) (rectBox L1) (rectBox L2) eR
    (resKernel (l0 := l0) (n := n) hq hl hu β' δ α t lo hi)
    (resKernel (l0 := l0) (n := n) hq hl hu β' δ α t lo (Function.update hi i mid))
    (resKernel (l0 := l0) (n := n) hq hl hu β' δ α t (Function.update lo i mid) hi) a ?_ ?_ ?_ ?_
  · intro (x : Rect L1) (y : Rect L1) hxy
    unfold resKernel
    have hV : subVKernel (l0 := l0) (n := n) hq hl hu lo (Function.update hi i mid) x y =
        subVKernel (l0 := l0) (n := n) hq hl hu lo hi (eR (.inl x)) (eR (.inl y)) := by
      unfold subVKernel
      have he : ∀ z : Rect L1, (fun r => ((subBoxOff l m q lo r + (z r).val : ℕ) : ZMod (l + 3))) =
          (fun r => ((subBoxOff l m q lo r + (eR (.inl z) r).val : ℕ) : ZMod (l + 3))) :=
        fun z => funext fun r => by rw [hval1 z r]
      rw [he x, he y]
    rw [hV]; refine sub_le_sub_right (mul_le_mul_of_nonneg_left (le_of_eq ?_) hcoeff_nn) _
    have hL1s := symBoardKernel_rectBox_eq_neg_rectLap L1 x y hxy
    have hLs := symBoardKernel_rectBox_eq_neg_rectLap L (eR (.inl x)) (eR (.inl y))
      (eR.injective.ne (fun h => hxy (Sum.inl_injective h)))
    change symBoardKernel (rectBox L1) x y = symBoardKernel (rectBox L) (eR (.inl x)) (eR (.inl y))
    rw [hL1s, hLs, neg_inj]
    simp only [rectLap_entry]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : Function.update x r (y r) = y ↔ Function.update (eR (.inl x)) r (eR (.inl y) r) = eR (.inl y) := by
      constructor <;> intro h <;> funext s
      · have hs := congr_fun h s
        by_cases hsr : s = r
        · subst hsr; simp
        · simp only [Function.update_of_ne hsr] at hs ⊢
          exact Fin.ext (by rw [hval1 x s, hval1 y s]; exact congrArg Fin.val hs)
      · have hs := congr_fun h s
        by_cases hsr : s = r
        · subst hsr; simp
        · simp only [Function.update_of_ne hsr] at hs ⊢
          exact Fin.ext (by rw [← hval1 x s, ← hval1 y s]; exact congrArg Fin.val hs)
    by_cases hup : Function.update x r (y r) = y
    · rw [ite_eq_left hup, ite_eq_left (hiff.mp hup)]
      have hne_r : x r ≠ y r := fun e => hxy (by rw [← hup, ← e, Function.update_eq_self])
      have hne_r' : eR (.inl x) r ≠ eR (.inl y) r :=
        fun e => hne_r (Fin.ext (by rw [← hval1 x r, ← hval1 y r]; exact congrArg Fin.val e))
      simp only [pathLap, hne_r, hne_r', ite_false, hval1 x r, hval1 y r, and_false, or_false]
    · rw [ite_eq_right hup, ite_eq_right (mt hiff.mpr hup)]
  · intro (x : Rect L2) (y : Rect L2) hxy
    unfold resKernel
    have hV : subVKernel (l0 := l0) (n := n) hq hl hu (Function.update lo i mid) hi x y =
        subVKernel (l0 := l0) (n := n) hq hl hu lo hi (eR (.inr x)) (eR (.inr y)) := by
      unfold subVKernel
      have he : ∀ z : Rect L2,
          (fun r => ((subBoxOff l m q (Function.update lo i mid) r + (z r).val : ℕ) : ZMod (l + 3))) =
          (fun r => ((subBoxOff l m q lo r + (eR (.inr z) r).val : ℕ) : ZMod (l + 3))) :=
        fun z => funext fun r => by rw [hval2 z r]
      rw [he x, he y]
    rw [hV]; refine sub_le_sub_right (mul_le_mul_of_nonneg_left (le_of_eq ?_) hcoeff_nn) _
    have hL2s := symBoardKernel_rectBox_eq_neg_rectLap L2 x y hxy
    have hLs := symBoardKernel_rectBox_eq_neg_rectLap L (eR (.inr x)) (eR (.inr y))
      (eR.injective.ne (fun h => hxy (Sum.inr_injective h)))
    change symBoardKernel (rectBox L2) x y = symBoardKernel (rectBox L) (eR (.inr x)) (eR (.inr y))
    rw [hL2s, hLs, neg_inj]
    simp only [rectLap_entry]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : Function.update x r (y r) = y ↔ Function.update (eR (.inr x)) r (eR (.inr y) r) = eR (.inr y) := by
      constructor <;> intro h <;> funext s
      · have hs := congr_fun h s
        by_cases hsr : s = r
        · subst hsr; simp
        · simp only [Function.update_of_ne hsr] at hs ⊢
          have := congrArg Fin.val hs
          have h2x := hval2 x s; have h2y := hval2 y s
          exact Fin.ext (by omega)
      · have hs := congr_fun h s
        by_cases hsr : s = r
        · subst hsr; simp
        · simp only [Function.update_of_ne hsr] at hs ⊢
          have := congrArg Fin.val hs
          have h2x := hval2 x s; have h2y := hval2 y s
          exact Fin.ext (by omega)
    by_cases hup : Function.update x r (y r) = y
    · rw [ite_eq_left hup, ite_eq_left (hiff.mp hup)]
      have hne_r : x r ≠ y r := fun e => hxy (by rw [← hup, ← e, Function.update_eq_self])
      have h2x := hval2 x r; have h2y := hval2 y r
      have hne_r' : eR (.inr x) r ≠ eR (.inr y) r :=
        fun e => hne_r (Fin.ext (by have := congrArg Fin.val e; omega))
      simp only [pathLap, hne_r, hne_r', ite_false, and_false, or_false]
      have h11 : (x r).val + 1 = (y r).val ↔ (eR (.inr x) r).val + 1 = (eR (.inr y) r).val := by omega
      have h22 : (y r).val + 1 = (x r).val ↔ (eR (.inr y) r).val + 1 = (eR (.inr x) r).val := by omega
      simp only [h11, h22]
    · rw [ite_eq_right hup, ite_eq_right (mt hiff.mpr hup)]
  · intro (x : Rect L1) (y : Rect L2)
    have hs0 : subVKernel (l0 := l0) (n := n) hq hl hu lo hi (eR (.inl x)) (eR (.inr y)) = 0 := hblock_sep x y
    change 0 ≤ (t + (1 - δ) * β') * symBoardKernel (rectBox L) (eR (.inl x)) (eR (.inr y)) -
      α * β' * subVKernel (l0 := l0) (n := n) hq hl hu lo hi (eR (.inl x)) (eR (.inr y))
    rw [hs0, mul_zero, sub_zero]
    exact mul_nonneg hcoeff_nn (div_nonneg (add_nonneg (boardKernel_symm_quad _ _ _) (boardKernel_symm_quad _ _ _)) (by norm_num))
  · intro (x : Rect L2) (y : Rect L1)
    have hsym : subVKernel (l0 := l0) (n := n) hq hl hu lo hi (eR (.inr x)) (eR (.inl y)) = 0 := by
      unfold subVKernel; rw [vGridKernel_symm hq hl hu hn]; exact hblock_sep y x
    change 0 ≤ (t + (1 - δ) * β') * symBoardKernel (rectBox L) (eR (.inr x)) (eR (.inl y)) -
      α * β' * subVKernel (l0 := l0) (n := n) hq hl hu lo hi (eR (.inr x)) (eR (.inl y))
    rw [hsym, mul_zero, sub_zero]
    exact mul_nonneg hcoeff_nn (div_nonneg (add_nonneg (boardKernel_symm_quad _ _ _) (boardKernel_symm_quad _ _ _)) (by norm_num))

private lemma topZMat_mono_b (G : Board) (K : X G → X G → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    topZMat G K b ≤ topZMat G K 0 :=
  Finset.sum_le_sum fun p _ => by
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
    exact mul_le_of_le_one_left (kerSpTrace_nonneg_of_eq_W G K p)
      (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) p]))

private lemma log_grandMat_le_log_topZMat_add (G : Board) (K : X G → X G → ℝ) {a : ℝ} (ha : 0 < a) :
    Real.log (grandMat G K a) ≤ Real.log (topZMat G K 0) + geomCost a := by
  have hinv_pos : 0 < (1 - Real.exp (-a))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)))
  have hg : grandMat G K a ≤ (1 - Real.exp (-a))⁻¹ * topZMat G K 0 :=
    (grandMat_le_topZMat G K ha).trans (mul_le_mul_of_nonneg_left (topZMat_mono_b G K ha.le) hinv_pos.le)
  have hlg := Real.log_le_log (grandMat_pos G K a) hg
  rw [Real.log_mul hinv_pos.ne' (topZMat_pos G K 0).ne', Real.log_inv] at hlg
  exact hlg.trans_eq (add_comm _ _)

private lemma neg_rectLap_le_symBoardKernel_torus {l : ℕ} (Ltop : Fin 3 → ℕ)
    (τ : Torus l) (x y : Rect Ltop) (hxy : x ≠ y) :
    -rectLap false Ltop x y ≤
      symBoardKernel (torus l) (fun i => ((x i).val : ZMod (l + 3)) + τ i)
        (fun i => ((y i).val : ZMod (l + 3)) + τ i) := by
  have hite_nn : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (1 : ℝ) else 0) := fun P _ => by
    by_cases h : P
    · rw [ite_eq_left h]; norm_num
    · rw [ite_eq_right h]
  have hite_eq : ∀ (P : Prop) [Decidable P], P → (if P then (1 : ℝ) else 0) = 1 := fun P _ h =>
    ite_eq_left h
  have hterm_nn : ∀ (a b : Torus l) (r : Fin 3),
      0 ≤ ((if tip (l := torus l) (a, r) = b then (1 : ℝ) else 0) +
        (if tip (l := torus l) (b, r) = a then (1 : ℝ) else 0)) / 2 := fun a b r =>
    div_nonneg (add_nonneg (hite_nn _) (hite_nn _)) (by norm_num)
  have htip_eq : ∀ (a b : Rect Ltop) (r : Fin 3),
      Function.update a r (b r) = b → (a r).val + 1 = (b r).val →
      tip (l := torus l) (fun i => ((a i).val : ZMod (l + 3)) + τ i, r) =
        fun i => ((b i).val : ZMod (l + 3)) + τ i := by
    intro a b r hu h12; funext s
    change (((a s).val : ZMod (l + 3)) + τ s) + (if s = r then 1 else 0) =
      ((b s).val : ZMod (l + 3)) + τ s
    by_cases hsr : s = r
    · subst hsr; simp only [ite_true, show (b s).val = (a s).val + 1 from h12.symm, Nat.cast_add, Nat.cast_one]; ring
    · simp only [hsr, ite_false, add_zero]
      have hs := congr_fun hu s; rw [Function.update_of_ne hsr] at hs; rw [hs]
  rw [rectLap_entry]
  have hsym_eq : symBoardKernel (torus l) (fun i => ((x i).val : ZMod (l + 3)) + τ i)
        (fun i => ((y i).val : ZMod (l + 3)) + τ i) =
      ∑ r : Fin 3, ((if tip (l := torus l) (fun i => ((x i).val : ZMod (l + 3)) + τ i, r) =
          (fun i => ((y i).val : ZMod (l + 3)) + τ i) then (1 : ℝ) else 0) +
        (if tip (l := torus l) (fun i => ((y i).val : ZMod (l + 3)) + τ i, r) =
          (fun i => ((x i).val : ZMod (l + 3)) + τ i) then (1 : ℝ) else 0)) / 2 := by
    unfold symBoardKernel boardKernel; rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : @ite ℝ (tip (l := torus l) (fun i => ((x i).val : ZMod (l + 3)) + τ i, r) =
          fun i => ((y i).val : ZMod (l + 3)) + τ i) (instDecidableEqSite (torus l) _ _) 1 0 =
        @ite ℝ (tip (l := torus l) (fun i => ((x i).val : ZMod (l + 3)) + τ i, r) =
          fun i => ((y i).val : ZMod (l + 3)) + τ i) (Classical.propDecidable _) 1 0 := by
      split_ifs <;> simp_all
    have h2 : @ite ℝ (tip (l := torus l) (fun i => ((y i).val : ZMod (l + 3)) + τ i, r) =
          fun i => ((x i).val : ZMod (l + 3)) + τ i) (instDecidableEqSite (torus l) _ _) 1 0 =
        @ite ℝ (tip (l := torus l) (fun i => ((y i).val : ZMod (l + 3)) + τ i, r) =
          fun i => ((x i).val : ZMod (l + 3)) + τ i) (Classical.propDecidable _) 1 0 := by
      split_ifs <;> simp_all
    exact congrArg (· / 2) (congrArg₂ (· + ·) h1 h2)
  rw [hsym_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hu : Function.update x r (y r) = y
  · have hne_r : x r ≠ y r := fun e => hxy (by rw [← hu, ← e, Function.update_eq_self])
    rw [ite_eq_left hu]; simp only [pathLap, hne_r, ite_false]
    by_cases h12 : (x r).val + 1 = (y r).val
    · have h21 : ¬ ((y r).val + 1 = (x r).val) := by omega
      have ht := htip_eq x y r hu h12
      simp only [h12, h21, ite_true, ite_false, and_false, or_false]
      have h1 := hite_eq (tip (l := torus l) (fun i => ((x i).val : ZMod (l + 3)) + τ i, r) =
        fun i => ((y i).val : ZMod (l + 3)) + τ i) ht
      have h2 := hite_nn (tip (l := torus l) (fun i => ((y i).val : ZMod (l + 3)) + τ i, r) =
        fun i => ((x i).val : ZMod (l + 3)) + τ i)
      rw [h1]; linarith only [h2]
    · by_cases h21 : (y r).val + 1 = (x r).val
      · have huy : Function.update y r (x r) = x := by
          funext s; by_cases hsr : s = r
          · subst hsr; simp
          · rw [Function.update_of_ne hsr]; exact (congr_fun hu s).symm.trans (Function.update_of_ne hsr _ _)
        have ht := htip_eq y x r huy h21
        simp only [h12, h21, ite_true, ite_false, and_false, or_false]
        have h1 := hite_eq (tip (l := torus l) (fun i => ((y i).val : ZMod (l + 3)) + τ i, r) =
          fun i => ((x i).val : ZMod (l + 3)) + τ i) ht
        have h2 := hite_nn (tip (l := torus l) (fun i => ((x i).val : ZMod (l + 3)) + τ i, r) =
          fun i => ((y i).val : ZMod (l + 3)) + τ i)
        rw [h1]; linarith only [h2]
      · simp only [h12, h21, ite_false, and_false, or_false, sub_zero, neg_zero]
        exact hterm_nn _ _ r
  · rw [ite_eq_right hu, neg_zero]
    exact hterm_nn _ _ r

private lemma topZMat_eq_of_opMat (G : Board) (K1 K2 : X G → X G → ℝ) (b : ℝ)
    (hK : ∀ p : ℕ, opMat G K1 p = opMat G K2 p) : topZMat G K1 b = topZMat G K2 b := by
  unfold topZMat
  refine Finset.sum_congr rfl fun p _ => congrArg _ (kerSpTrace_eq_sum_of_basis G K1 p
    (fun i => (kerBasisK G K2 p i).1.ofLp) (kerEvalK G K2 p)
    (fun i j => by
      have hd : inner ℝ (kerBasisK G K2 p i) (kerBasisK G K2 p j) =
          dotProduct (kerBasisK G K2 p i).1.ofLp (kerBasisK G K2 p j).1.ofLp := by
        change inner ℝ (kerBasisK G K2 p i).1 (kerBasisK G K2 p j).1 = _
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [← hd]; by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, (kerBasisK G K2 p).orthonormal.1 i, one_pow]
      · rw [ite_eq_right hij]; exact (kerBasisK G K2 p).orthonormal.2 hij)
    (fun i => kerBasisK_mem G K2 p i) (Fintype.card_fin _)
    (fun i => by rw [hK p]; exact kerBasisK_eig G K2 p i))

/-- **Full dyadic coarse-scale tree bound** reducing the shifted-torus residual trace to single boxes! -/
theorem coarse_pot_bound {l l0 n m q : ℕ} (hq : 0 < q) (hm : 0 < m) (hn : 1 ≤ n)
    (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    {β' δ α F B : ℝ} (hβ' : 0 < β') (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 ≤ α)
    (hF : 0 < F) (hw : (m : ℝ) + 1 ≤ 2 * F * Real.sqrt β')
    (τ : Torus l)
    (hB : ∀ b : Fin 3 → Fin q,
      Real.log (topZMat (rectBox (fun i => blockLen l m q (b i)))
        (fun x y => (1 - δ) * β' * symBoardKernel (rectBox (fun i => blockLen l m q (b i))) x y -
          α * β' * vBoxKernel l l0 n (fun i => blockLen l m q (b i)) x y) 0) ≤ B) :
    Real.log (topZMat (torus l)
      (fun x y => β' * symBoardKernel (torus l) x y -
        α * β' * vGridKernel (l0 := l0) (n := n) hq hl hu τ x y) 0) ≤
      (q : ℝ) ^ 3 * (B + 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|)) := by
  let a0 : ℝ := δ / (10000 * F ^ 2)
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  let tSeq : ℕ → ℝ := fun j => δ * β' * (1 - (2⁻¹ : ℝ) ^ j)
  let aSeq : ℕ → ℝ := fun j => a0 * (8⁻¹ : ℝ) ^ j
  have ht_nn : ∀ j, 0 ≤ tSeq j := fun j => by
    dsimp [tSeq]
    exact mul_nonneg (mul_nonneg hδ.le hβ'.le) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have ht_le : ∀ j, tSeq j ≤ δ * β' := fun j => by
    dsimp [tSeq]; nlinarith [mul_pos hδ hβ', pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) j]
  have hstep : ∀ j, tSeq j + 24 * (((m : ℝ) + 1) * 2 ^ (j + 1)) ^ 2 * aSeq j ≤ tSeq (j + 1) := fun j => by
    have hsq := pow_le_pow_left₀ (by positivity) hw 2
    have he : ((2 : ℝ) ^ (j + 1)) ^ 2 * (8⁻¹ : ℝ) ^ j = 4 * (2⁻¹ : ℝ) ^ j := by
      rw [pow_succ' (2 : ℝ) j, mul_pow, mul_assoc, ← pow_mul, Nat.mul_comm j 2,
        pow_mul, ← mul_pow]; norm_num
    dsimp [tSeq, aSeq, a0]
    rw [mul_pow, show 24 * (((m : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (j + 1)) ^ 2) *
        (δ / (10000 * F ^ 2) * (8⁻¹ : ℝ) ^ j) =
        24 * ((m : ℝ) + 1) ^ 2 * (δ / (10000 * F ^ 2)) * (((2 : ℝ) ^ (j + 1)) ^ 2 * (8⁻¹ : ℝ) ^ j) by ring,
      he, pow_succ (2⁻¹ : ℝ)]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 24))
        (by positivity : 0 ≤ δ / (10000 * F ^ 2)))
      (by positivity : 0 ≤ 4 * (2⁻¹ : ℝ) ^ j)
    rw [mul_pow (2 * F), Real.sq_sqrt hβ'.le] at h1
    have h2 : 24 * ((2 * F) ^ 2 * β') * (δ / (10000 * F ^ 2)) * (4 * (2⁻¹ : ℝ) ^ j) =
        (384 / 10000) * (δ * β' * (2⁻¹ : ℝ) ^ j) := by field_simp; ring
    rw [h2] at h1
    have hpos : 0 ≤ δ * β' * (2⁻¹ : ℝ) ^ j := by positivity
    linarith only [h1, hpos]
  have hcost_zero : ∀ D : ℕ → ℝ, BoxCut.cost D 0 = 0 := fun _ => by simp [BoxCut.cost]
  have hcost_succ : ∀ (D : ℕ → ℝ) (t : ℕ), BoxCut.cost D (t + 1) = 8 * BoxCut.cost D t + 8 * D t := by
    intro D t; unfold BoxCut.cost
    rw [Finset.sum_range_succ, pow_succ', mul_add]
    have h1 : (8 : ℝ) * (8 : ℝ) ^ t * (D t * ((8 : ℝ)⁻¹) ^ t) =
        8 * D t * ((8 : ℝ) ^ t * ((8 : ℝ)⁻¹) ^ t) := by ring
    rw [h1, show (8 : ℝ) ^ t * ((8 : ℝ)⁻¹) ^ t = 1 by rw [← mul_pow]; norm_num, mul_one]; ring
  let U : ℕ → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ := fun j lo hi =>
    Real.log (topZMat (rectBox (subBoxLen l m q lo hi))
      (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq j) lo hi) 0) +
    geomCost (aSeq j)
  -- Block-aligned split along axis `i`: `[lo, hi) = [lo, mid) ⊔ [mid, hi)`.
  have hsplit : ∀ (j : ℕ) (lo hi : Fin 3 → ℕ) (i : Fin 3) (mid : ℕ),
      (∀ r, lo r < hi r ∧ hi r ≤ q) → lo i < mid → mid < hi i →
      grandMat (rectBox (subBoxLen l m q lo hi))
        (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq j) lo hi) (aSeq j) ≤
      grandMat (rectBox (subBoxLen l m q lo (Function.update hi i mid)))
        (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq j) lo (Function.update hi i mid)) (aSeq j) *
      grandMat (rectBox (subBoxLen l m q (Function.update lo i mid) hi))
        (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq j) (Function.update lo i mid) hi) (aSeq j) :=
    fun j lo hi i mid hbd hlm hmh =>
      subBox_grandMat_split hq hm hn hl hu hβ' hδ1 (ht_nn j) lo hi i mid hbd hlm hmh
  -- Dyadic recursion on `k`: `∀ i, hi i - lo i ≤ 2^k`.
  have hrec : ∀ (k : ℕ) (lo hi : Fin 3 → ℕ),
      (∀ i, lo i < hi i ∧ hi i ≤ q ∧ hi i - lo i ≤ 2 ^ k) →
      U k lo hi ≤ (∏ i : Fin 3, ((hi i - lo i : ℕ) : ℝ)) * (B + geomCost (aSeq 0)) +
        BoxCut.cost (fun j => geomCost (aSeq (j + 1))) k := by
    intro k; induction k with
    | zero =>
      intro lo hi hb
      have h1 : ∀ i, hi i = lo i + 1 := fun i => by have := (hb i).1; have := (hb i).2.2; omega
      let b : Fin 3 → Fin q := fun i => ⟨lo i, by have := (hb i).1; have := (hb i).2.1; omega⟩
      have hlen : subBoxLen l m q lo hi = fun i => blockLen l m q (b i) := by
        funext i; rw [show hi = fun r => (b r).val + 1 from funext fun r => h1 r]; exact subBoxLen_single b i
      simp only [U, tSeq, pow_zero, sub_self, mul_zero, add_zero, hcost_zero]
      have hprod : ∏ i : Fin 3, ((hi i - lo i : ℕ) : ℝ) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_; rw [h1 i]; simp
      rw [hprod, one_mul]
      have hsub_eq : ∀ (x y : Rect (subBoxLen l m q lo hi)),
          subVKernel (l0 := l0) (n := n) hq hl hu lo hi x y =
            vBoxKernel l l0 n (subBoxLen l m q lo hi) x y := by
        intro x y; unfold subVKernel vGridKernel vBoxKernel
        have hsame : sameShiftBox hq hl hu 0
            (fun i => ((subBoxOff l m q lo i + (x i).val : ℕ) : ZMod (l + 3)))
            (fun i => ((subBoxOff l m q lo i + (y i).val : ℕ) : ZMod (l + 3))) := by
          intro i
          have hst_eq : subBoxOff l m q lo i = blockStart l m q (b i) := by
            unfold subBoxOff blockStart; exact sum_if_lt_range (lo i) _ m
          have hx_lt : (x i).val < blockLen l m q (b i) := Nat.lt_of_lt_of_eq (x i).isLt (congr_fun hlen i)
          have hy_lt : (y i).val < blockLen l m q (b i) := Nat.lt_of_lt_of_eq (y i).isLt (congr_fun hlen i)
          have hbl := blockStart_add_len_le hl hu (b i)
          have hbx : blockOf hq hl hu ((subBoxOff l m q lo i + (x i).val : ℕ) : ZMod (l + 3)) = b i := by
            rw [blockOf_eq_iff, ZMod.val_natCast_of_lt (by omega), hst_eq]; omega
          have hby : blockOf hq hl hu ((subBoxOff l m q lo i + (y i).val : ℕ) : ZMod (l + 3)) = b i := by
            rw [blockOf_eq_iff, ZMod.val_natCast_of_lt (by omega), hst_eq]; omega
          change blockOf hq hl hu (((subBoxOff l m q lo i + (x i).val : ℕ) : ZMod (l + 3)) - 0) =
            blockOf hq hl hu (((subBoxOff l m q lo i + (y i).val : ℕ) : ZMod (l + 3)) - 0)
          rw [sub_zero, sub_zero, hbx, hby]
        rw [ite_eq_left hsame]; unfold vTorusKernel
        refine congrArg ((stepVar n)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_)
        congr 2; funext r; simp only [Pi.sub_apply, Nat.cast_add]; ring
      have hB' := hB b
      refine add_le_add ?_ le_rfl
      have hlog_eq : Real.log (topZMat (rectBox (subBoxLen l m q lo hi))
          (resKernel (l0 := l0) (n := n) hq hl hu β' δ α 0 lo hi) 0) =
          Real.log (topZMat (rectBox (fun i => blockLen l m q (b i)))
            (fun x y => (1 - δ) * β' * symBoardKernel (rectBox (fun i => blockLen l m q (b i))) x y -
              α * β' * vBoxKernel l l0 n (fun i => blockLen l m q (b i)) x y) 0) := by
        congr 1; unfold resKernel; simp_rw [zero_add, hsub_eq]
        generalize hLdef : subBoxLen l m q lo hi = L
        rw [hlen] at hLdef; subst hLdef; rfl
      rwa [hlog_eq]
    | succ k' ih =>
      intro lo hi hb
      have hcut : ∀ (s : Finset (Fin 3)) (lo' hi' : Fin 3 → ℕ),
          (∀ i, lo' i < hi' i ∧ hi' i ≤ q) →
          (∀ i ∉ s, hi' i - lo' i ≤ 2 ^ k') →
          (∀ i ∈ s, hi' i - lo' i ≤ 2 ^ (k' + 1)) →
          Real.log (grandMat (rectBox (subBoxLen l m q lo' hi'))
            (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k') lo' hi') (aSeq k')) ≤
          (∏ i : Fin 3, ((hi' i - lo' i : ℕ) : ℝ)) * (B + geomCost (aSeq 0)) +
            (2 : ℝ) ^ s.card * BoxCut.cost (fun j => geomCost (aSeq (j + 1))) k' := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          intro lo' hi' hbd hle _
          simp only [Finset.card_empty, pow_zero, one_mul]
          have hpos_a : 0 < aSeq k' := by dsimp [aSeq]; positivity
          exact (log_grandMat_le_log_topZMat_add (rectBox (subBoxLen l m q lo' hi'))
            (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k') lo' hi') hpos_a).trans
            (ih lo' hi' fun i => ⟨(hbd i).1, (hbd i).2, hle i (Finset.notMem_empty _)⟩)
        | @insert i s' hi_s ihs =>
          intro lo' hi' hbd hnot hmem
          have hcard_ins : (2 : ℝ) ^ (insert i s').card = 2 * (2 : ℝ) ^ s'.card := by
            rw [Finset.card_insert_of_notMem hi_s, pow_succ']
          have hcost_nn : 0 ≤ BoxCut.cost (fun j => geomCost (aSeq (j + 1))) k' :=
            BoxCut.cost_nonneg (fun j => bose_log_nonneg (show 0 < aSeq (j + 1) by dsimp [aSeq]; positivity)) k'
          by_cases hsm : hi' i - lo' i ≤ 2 ^ k'
          · have h1 := ihs lo' hi' hbd (fun r hr => by
              by_cases hri : r = i
              · subst hri; exact hsm
              · exact hnot r (by simp [hri, hr]))
              (fun r hr => hmem r (Finset.mem_insert_of_mem hr))
            rw [hcard_ins]
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) s'.card]
          · push Not at hsm
            let mid := lo' i + 2 ^ k'
            have hlm : lo' i < mid := Nat.lt_add_of_pos_right (Nat.two_pow_pos k')
            have hmh : mid < hi' i := by dsimp [mid]; omega
            have hsp := hsplit k' lo' hi' i mid hbd hlm hmh
            have hlog := Real.log_le_log (grandMat_pos _ _ _) hsp
            have hlm2 := Real.log_mul (grandMat_pos (rectBox (subBoxLen l m q lo' (Function.update hi' i mid)))
                (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k') lo' (Function.update hi' i mid)) (aSeq k')).ne'
              (grandMat_pos (rectBox (subBoxLen l m q (Function.update lo' i mid) hi'))
                (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k') (Function.update lo' i mid) hi') (aSeq k')).ne'
            rw [hlm2] at hlog
            have h1 := ihs lo' (Function.update hi' i mid)
              (fun r => by
                by_cases hr : r = i
                · subst hr; simp only [Function.update_self]; exact ⟨hlm, hmh.le.trans (hbd r).2⟩
                · simp only [Function.update_of_ne hr]; exact hbd r)
              (fun r hr => by
                by_cases hri : r = i
                · subst hri; dsimp [mid]; simp
                · simp only [Function.update_of_ne hri]; exact hnot r (by simp [hr, hri]))
              (fun r hr => by
                have hri : r ≠ i := fun e => hi_s (e ▸ hr)
                simp only [Function.update_of_ne hri]; exact hmem r (Finset.mem_insert_of_mem hr))
            have h2 := ihs (Function.update lo' i mid) hi'
              (fun r => by
                by_cases hr : r = i
                · subst hr; simp only [Function.update_self]; exact ⟨hmh, (hbd r).2⟩
                · simp only [Function.update_of_ne hr]; exact hbd r)
              (fun r hr => by
                by_cases hri : r = i
                · subst hri; have := hmem r (Finset.mem_insert_self _ _)
                  dsimp [mid]; simp only [Function.update_self]; rw [pow_succ] at this; omega
                · simp only [Function.update_of_ne hri]; exact hnot r (by simp [hr, hri]))
              (fun r hr => by
                have hri : r ≠ i := fun e => hi_s (e ▸ hr)
                simp only [Function.update_of_ne hri]; exact hmem r (Finset.mem_insert_of_mem hr))
            have hprod_add : (∏ r : Fin 3, ((Function.update hi' i mid r - lo' r : ℕ) : ℝ)) +
                (∏ r : Fin 3, ((hi' r - Function.update lo' i mid r : ℕ) : ℝ)) =
                ∏ r : Fin 3, ((hi' r - lo' r : ℕ) : ℝ) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              have hp1 : ∏ r ∈ Finset.univ.erase i, ((Function.update hi' i mid r - lo' r : ℕ) : ℝ) =
                  ∏ r ∈ Finset.univ.erase i, ((hi' r - lo' r : ℕ) : ℝ) :=
                Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
              have hp2 : ∏ r ∈ Finset.univ.erase i, ((hi' r - Function.update lo' i mid r : ℕ) : ℝ) =
                  ∏ r ∈ Finset.univ.erase i, ((hi' r - lo' r : ℕ) : ℝ) :=
                Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
              rw [hp1, hp2, ← add_mul, Function.update_self, Function.update_self]
              congr 1; exact_mod_cast (by omega : (mid - lo' i) + (hi' i - mid) = hi' i - lo' i)
            rw [hcard_ins]; linarith only [hlog, h1, h2, congrArg (· * (B + geomCost (aSeq 0))) hprod_add]
      have hr_bd : ∀ i, (subBoxLen l m q lo hi i : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (k' + 1) := fun i => by
        have h1 : subBoxLen l m q lo hi i ≤ 2 ^ (k' + 1) * (m + 1) :=
          (subBoxLen_le i).trans (Nat.mul_le_mul_right _ (hb i).2.2)
        have h2 : ((subBoxLen l m q lo hi i : ℕ) : ℝ) ≤ ((2 ^ (k' + 1) * (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith only [h2]
      have hsh := grandMat_res_shift (l0 := l0) (n := n) hq hl hu
        (β' := β') (δ := δ) (α := α) (s := tSeq k') (t := tSeq (k' + 1)) (a := aSeq k') (b := 0)
        (lo := lo) (hi := hi) (by dsimp [aSeq]; positivity)
        (((m : ℝ) + 1) * (2 : ℝ) ^ (k' + 1)) (by positivity) hr_bd (hstep k')
      rw [zero_add] at hsh
      have hlog := Real.log_le_log (topZMat_pos _ _ _) hsh
      have hc := hcut Finset.univ lo hi (fun i => ⟨(hb i).1, (hb i).2.1⟩) (by simp) (fun i _ => (hb i).2.2)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      dsimp [U]; rw [hcost_succ]
      have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
      have hgnn : 0 ≤ geomCost (aSeq (k' + 1)) := bose_log_nonneg (by dsimp [aSeq]; positivity)
      rw [h8] at hc; linarith only [hlog, hc, hgnn]
  -- Root wrap: `torus l` (shifted by `τ`) dominated by `cubeBoard l = subBoxLen [0, q)`.
  let k := Nat.clog 2 q
  have hqk : q ≤ 2 ^ k := Nat.le_pow_clog (by decide) q
  have hR_le : R l ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (k + 1) := by
    have h0 : l + 3 ≤ (m + 1) * 2 ^ (k + 1) := by
      have : q * (m + 1) ≤ 2 ^ (k + 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (hqk.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
      linarith
    unfold R; exact_mod_cast h0
  have htop_len : subBoxLen l m q (fun _ => 0) (fun _ => q) = fun _ => l + 3 := by
    funext i
    have h := subBoxOff_add_len l m q (lo := fun _ => 0) (hi := fun _ => q) (i := i) (Nat.zero_le q)
    simp only [subBoxOff_zero, zero_add] at h
    rwa [subBoxOff_top hl hu i] at h
  have hroot_shift : topZMat (torus l)
      (fun x y => β' * symBoardKernel (torus l) x y - α * β' * vGridKernel (l0 := l0) (n := n) hq hl hu τ x y) 0 ≤
      grandMat (rectBox (subBoxLen l m q (fun _ => 0) (fun _ => q)))
        (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k) (fun _ => 0) (fun _ => q)) (aSeq k) := by
    -- First shift `β' → tSeq k + (1 - δ) * β'` using `torus_compare`!
    have hsh_eq : tSeq k + 24 * R l ^ 2 * aSeq k ≤ δ * β' :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (R_pos l).le hR_le 2) (by norm_num)) (by dsimp [aSeq]; positivity)) _).trans
        ((hstep k).trans (ht_le (k + 1)))
    have htorus_sh := topZMat_shift (torus l)
      (K := fun x y => (1 - δ) * β' * boardKernel (torus l) x y - α * β' * vGridKernel (l0 := l0) (n := n) hq hl hu τ x y)
      (torus_compare l) (by have := R_pos l; positivity) (s := tSeq k) (t := δ * β') (a := aSeq k) (b := 0)
      (by dsimp [aSeq]; positivity) hsh_eq
    rw [zero_add] at htorus_sh
    have hwrap : grandMat (torus l)
        (fun x y => (tSeq k + (1 - δ) * β') * symBoardKernel (torus l) x y -
          α * β' * vGridKernel (l0 := l0) (n := n) hq hl hu τ x y) (aSeq k) ≤
        grandMat (rectBox (subBoxLen l m q (fun _ => 0) (fun _ => q)))
          (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k) (fun _ => 0) (fun _ => q)) (aSeq k) := by
      let eP : X (rectBox (subBoxLen l m q (fun _ => 0) (fun _ => q))) ≃ Torus l :=
        { toFun := fun a i => ((a i).val : ZMod (l + 3)) + τ i
          invFun := fun x i => ⟨(x i - τ i).val, by rw [congr_fun htop_len i]; exact ZMod.val_lt _⟩
          left_inv := fun a => by
            funext i; apply Fin.ext
            simp only [add_sub_cancel_right]
            exact ZMod.val_natCast_of_lt (Nat.lt_of_lt_of_eq (a i).isLt (congr_fun htop_len i))
          right_inv := fun x => by
            funext i; simp only [ZMod.natCast_zmod_val, sub_add_cancel] }
      have hcoeff_nn : 0 ≤ tSeq k + (1 - δ) * β' := add_nonneg (ht_nn k) (mul_nonneg (by linarith) hβ'.le)
      refine grandMat_transport eP (aSeq k) (fun x y hxy => ?_)
      unfold resKernel subVKernel
      have hV_eq : vGridKernel (l0 := l0) (n := n) hq hl hu 0
          (fun i => ((subBoxOff l m q (fun _ => 0) i + (x i).val : ℕ) : ZMod (l + 3)))
          (fun i => ((subBoxOff l m q (fun _ => 0) i + (y i).val : ℕ) : ZMod (l + 3))) =
          vGridKernel (l0 := l0) (n := n) hq hl hu τ (eP x) (eP y) := by
        simp only [subBoxOff_zero, zero_add]; unfold vGridKernel
        have hs_iff : sameShiftBox hq hl hu 0 (fun i => ((x i).val : ZMod (l + 3))) (fun i => ((y i).val : ZMod (l + 3))) ↔
            sameShiftBox hq hl hu τ (eP x) (eP y) := by
          unfold sameShiftBox; refine forall_congr' fun i => ?_
          change blockOf hq hl hu (((x i).val : ZMod (l + 3)) - 0) =
              blockOf hq hl hu (((y i).val : ZMod (l + 3)) - 0) ↔
            blockOf hq hl hu ((((x i).val : ZMod (l + 3)) + τ i) - τ i) =
              blockOf hq hl hu ((((y i).val : ZMod (l + 3)) + τ i) - τ i)
          simp only [sub_zero, add_sub_cancel_right]
        by_cases hs : sameShiftBox hq hl hu 0 (fun i => ((x i).val : ZMod (l + 3))) (fun i => ((y i).val : ZMod (l + 3)))
        · rw [ite_eq_left hs, ite_eq_left (hs_iff.mp hs)]
          unfold vTorusKernel
          refine congrArg ((stepVar n)⁻¹ * ·) (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun z _ => congrArg (stepProb n z * ·) (congrArg (muKernel l l0) ?_))
          funext r; change ((y r).val : ZMod (l + 3)) - ((x r).val : ZMod (l + 3)) - _ =
            (((y r).val : ZMod (l + 3)) + τ r) - (((x r).val : ZMod (l + 3)) + τ r) - _
          ring
        · rw [ite_eq_right hs, ite_eq_right (mt hs_iff.mpr hs)]
      rw [hV_eq]; refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hcoeff_nn) _
      rw [symBoardKernel_rectBox_eq_neg_rectLap (subBoxLen l m q (fun _ => 0) (fun _ => q)) x y hxy]
      exact neg_rectLap_le_symBoardKernel_torus (subBoxLen l m q (fun _ => 0) (fun _ => q)) τ x y hxy
    let G := torus l
    let KB : X G → X G → ℝ := boardKernel G
    let KS : X G → X G → ℝ := symBoardKernel G
    let KV : X G → X G → ℝ := vGridKernel (l0 := l0) (n := n) hq hl hu τ
    refine le_trans (le_of_eq ?_) ((htorus_sh.trans (le_of_eq ?_)).trans ((topZMat_le_grandMat G _ (aSeq k)).trans hwrap))
    · exact topZMat_eq_of_opMat G _ _ 0 fun p => by
        have hL : opMat G (fun x y => β' * KS x y - α * β' * KV x y) p =
            β' • HMat G p - (α * β') • opMat G KV p := by
          rw [opMat_sub G _ _ p, opMat_smul G β' KS p, opMat_smul G (α * β') KV p, opMat_symBoardKernel G p]
        have hR : opMat G (fun x y => ((1 - δ) * β' * KB x y - α * β' * KV x y) + δ * β' * KB x y) p =
            (((1 - δ) * β') • HMat G p - (α * β') • opMat G KV p) + (δ * β') • HMat G p := by
          rw [opMat_add G _ _ p, opMat_sub G _ _ p, opMat_smul G ((1 - δ) * β') KB p,
            opMat_smul G (α * β') KV p, opMat_smul G (δ * β') KB p, opMat_boardKernel G p]
        change opMat G (fun x y => β' * KS x y - α * β' * KV x y) p =
          opMat G (fun x y => ((1 - δ) * β' * KB x y - α * β' * KV x y) + δ * β' * KB x y) p
        rw [hL, hR]; ext A B; simp; ring
    · exact topZMat_eq_of_opMat G _ _ (aSeq k) fun p => by
        have hL : opMat G (fun x y => ((1 - δ) * β' * KB x y - α * β' * KV x y) + tSeq k * KB x y) p =
            (((1 - δ) * β') • HMat G p - (α * β') • opMat G KV p) + tSeq k • HMat G p := by
          rw [opMat_add G _ _ p, opMat_sub G _ _ p, opMat_smul G ((1 - δ) * β') KB p,
            opMat_smul G (α * β') KV p, opMat_smul G (tSeq k) KB p, opMat_boardKernel G p]
        have hR : opMat G (fun x y => (tSeq k + (1 - δ) * β') * KS x y - α * β' * KV x y) p =
            (tSeq k + (1 - δ) * β') • HMat G p - (α * β') • opMat G KV p := by
          rw [opMat_sub G _ _ p, opMat_smul G (tSeq k + (1 - δ) * β') KS p,
            opMat_smul G (α * β') KV p, opMat_symBoardKernel G p]
        change opMat G (fun x y => ((1 - δ) * β' * KB x y - α * β' * KV x y) + tSeq k * KB x y) p =
          opMat G (fun x y => (tSeq k + (1 - δ) * β') * KS x y - α * β' * KV x y) p
        rw [hL, hR]; ext A B; simp; ring
  have hlog_root := Real.log_le_log (topZMat_pos _ _ _) hroot_shift
  have htop_rec := hrec k (fun _ => 0) (fun _ => q) (fun _ => ⟨hq, le_rfl, hqk⟩)
  have hcost_bd : BoxCut.cost (fun j => geomCost (aSeq (j + 1))) k ≤
      (8 : ℝ) ^ k * (80 * (1 + |Real.log a0|)) := by
    let g := fun j : ℕ => ((8 : ℝ)⁻¹) ^ j * geomCost (aSeq j)
    have hcost_eq : ∀ t, BoxCut.cost (fun j => geomCost (aSeq (j + 1))) t ≤
        (8 : ℝ) ^ t * ∑ j ∈ Finset.range t, 8 * g (j + 1) := by
      intro t; induction t with
      | zero => simp [BoxCut.cost]
      | succ t' iht =>
        rw [hcost_succ, Finset.sum_range_succ, mul_add, pow_succ']
        have he : (8 : ℝ) ^ t' * 8 * 8 * (8⁻¹ ^ (t' + 1) * geomCost (aSeq (t' + 1))) =
            8 * geomCost (aSeq (t' + 1)) := by
          have : (8 : ℝ) ^ t' * ((8 : ℝ)⁻¹) ^ t' = 1 := by rw [← mul_pow]; norm_num
          have hpow : (8 : ℝ) ^ t' * 8 * 8 * ((8 : ℝ)⁻¹ ^ (t' + 1) * geomCost (aSeq (t' + 1))) =
              8 * ((8 : ℝ) ^ t' * ((8 : ℝ)⁻¹) ^ t') * geomCost (aSeq (t' + 1)) := by
            rw [pow_succ]; ring
          rw [hpow, this, mul_one]
        have he' : 8 * (8 : ℝ) ^ t' * (8 * g (t' + 1)) = 8 * geomCost (aSeq (t' + 1)) := by
          dsimp [g]; linarith only [he]
        nlinarith [mul_le_mul_of_nonneg_left iht (by norm_num : (0 : ℝ) ≤ 8)]
    have hsum_le : ∑ j ∈ Finset.range k, g (j + 1) ≤ 10 * (1 + |Real.log a0|) := by
      have hg0 : 0 ≤ g 0 := mul_nonneg (by positivity) (bose_log_nonneg (by dsimp [aSeq]; positivity))
      have h2 : ∑ j ∈ Finset.range (k + 1), g j ≤ 10 * (1 + |Real.log a0|) := dyadic_log_sum_le ha0 _
      rw [Finset.sum_range_succ'] at h2; linarith only [hg0, h2]
    have h1 := hcost_eq k
    rw [← Finset.mul_sum] at h1
    have h8sum : 8 * ∑ j ∈ Finset.range k, g (j + 1) ≤ 80 * (1 + |Real.log a0|) := by linarith only [hsum_le]
    exact h1.trans (mul_le_mul_of_nonneg_left h8sum (by positivity))
  have h8k : (8 : ℝ) ^ k ≤ 8 * (q : ℝ) ^ 3 := by exact_mod_cast Sizing.eight_pow_clog_le hq
  have hgeom0 : geomCost (aSeq 0) ≤ 1 + |Real.log a0| := by
    simpa [geomCost, aSeq] using bose_log_large ha0
  have hprod_q : ∏ _i : Fin 3, ((q - 0 : ℕ) : ℝ) = (q : ℝ) ^ 3 := by simp [pow_succ]
  have htop_bd : Real.log (grandMat (rectBox (subBoxLen l m q (fun _ => 0) (fun _ => q)))
        (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k) (fun _ => 0) (fun _ => q)) (aSeq k)) ≤
      (q : ℝ) ^ 3 * (B + 1000 * (1 + |Real.log a0|)) := by
    have hq_pos : 0 < aSeq k := by dsimp [aSeq]; positivity
    have hlg := log_grandMat_le_log_topZMat_add (rectBox (subBoxLen l m q (fun _ => 0) (fun _ => q)))
      (resKernel (l0 := l0) (n := n) hq hl hu β' δ α (tSeq k) (fun _ => 0) (fun _ => q)) hq_pos
    dsimp only [U] at htop_rec
    rw [hprod_q] at htop_rec
    have hc := mul_le_mul_of_nonneg_right h8k (show 0 ≤ 80 * (1 + |Real.log a0|) by positivity)
    have hgeom_mul : (q : ℝ) ^ 3 * geomCost (aSeq 0) ≤ (q : ℝ) ^ 3 * (1 + |Real.log a0|) :=
      mul_le_mul_of_nonneg_left hgeom0 (by positivity)
    have hq3_nn : 0 ≤ (q : ℝ) ^ 3 * (1 + |Real.log a0|) := by positivity
    linarith only [htop_rec, hlg, hcost_bd, hc, hgeom_mul, hq3_nn]
  exact hlog_root.trans htop_bd

end CoarsePotTree

end FerroHelix
