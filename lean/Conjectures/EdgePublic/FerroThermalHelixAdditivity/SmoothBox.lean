import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothOp

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Shifted box partition of the smoothed Laplacian operator `V`, following Chapter 30 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section BoxPartition

open FerroPermCmp

private lemma int_natAbs_cast_eq_abs' (δ : ℤ) : (δ.natAbs : ℝ) = |(δ : ℝ)| := by
  by_cases hδ : 0 ≤ δ
  · rw [abs_of_nonneg (by exact_mod_cast hδ)]
    have h : (δ.natAbs : ℤ) = δ := Int.natAbs_of_nonneg hδ
    rw [← Int.cast_natCast, h]
  · rw [abs_of_neg (by exact_mod_cast (show δ < 0 by omega))]
    have h : (δ.natAbs : ℤ) = -δ := by omega
    rw [← Int.cast_natCast, h, Int.cast_neg]

private lemma int_sub_natAbs_lt' {a b m : ℕ} (ha : a < m) (hb : b < m) :
    ((a : ℤ) - (b : ℤ)).natAbs < m := by omega

private lemma int_sub_abs_le' {a b m : ℕ} (ha : a < m) (hb : b < m) :
    |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ)| ≤ (m : ℝ) := by
  have h1 : |((a : ℤ) - (b : ℤ))| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast (int_sub_natAbs_lt' ha hb).le
  exact_mod_cast h1

/-- Length of the `a`-th interval when partitioning `{0, ..., l + 2}` into `q` blocks of length `m` or `m + 1`. -/
def blockLen (l m q : ℕ) (a : Fin q) : ℕ :=
  if a.val < (l + 3) - q * m then m + 1 else m

/-- Starting offset of the `a`-th interval in `{0, ..., l + 2}`. -/
def blockStart (l m q : ℕ) (a : Fin q) : ℕ :=
  a.val * m + min a.val ((l + 3) - q * m)

lemma blockLen_bounds {l m q : ℕ} (a : Fin q) :
    m ≤ blockLen l m q a ∧ blockLen l m q a ≤ m + 1 := by
  unfold blockLen; split_ifs <;> omega

lemma blockStart_add_len_le {l m q : ℕ} (hl : q * m ≤ l + 3) (_hu : l + 3 ≤ q * (m + 1)) (a : Fin q) :
    blockStart l m q a + blockLen l m q a ≤ l + 3 := by
  unfold blockStart blockLen
  have ha1 : a.val + 1 ≤ q := a.isLt
  set r := (l + 3) - q * m
  have hr : q * m + r = l + 3 := by omega
  by_cases hlt : a.val < r
  · rw [ite_eq_left hlt, min_eq_left hlt.le]
    have : (a.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m ha1
    linarith
  · rw [ite_eq_right hlt, min_eq_right (by omega)]
    have : (a.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m ha1
    linarith

lemma blockStart_mono {l m q : ℕ} {a b : Fin q} (h : a.val < b.val) :
    blockStart l m q a + blockLen l m q a ≤ blockStart l m q b := by
  unfold blockStart blockLen
  set r := (l + 3) - q * m
  have ham : (a.val + 1) * m ≤ b.val * m := Nat.mul_le_mul_right m h
  by_cases hlt : a.val < r
  · rw [ite_eq_left hlt, min_eq_left hlt.le]
    have hmin : a.val + 1 ≤ min b.val r := le_min h hlt
    linarith
  · rw [ite_eq_right hlt, min_eq_right (by omega)]
    have hmin : r ≤ min b.val r := le_min (by omega) le_rfl
    linarith

lemma block_interval_covers {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (t : ℕ) (ht : t < l + 3) :
    ∃ a : Fin q, blockStart l m q a ≤ t ∧ t < blockStart l m q a + blockLen l m q a := by
  let S : Finset (Fin q) := Finset.univ.filter fun a => blockStart l m q a ≤ t
  have hne : S.Nonempty := ⟨⟨0, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [blockStart]⟩⟩
  let a := S.max' hne
  refine ⟨a, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  by_contra hge; push Not at hge
  set r := (l + 3) - q * m
  by_cases ha : a.val + 1 < q
  · let a' : Fin q := ⟨a.val + 1, ha⟩
    have hst : blockStart l m q a' = blockStart l m q a + blockLen l m q a := by
      unfold blockStart blockLen; dsimp [a']
      by_cases hlt : a.val < r
      · rw [ite_eq_left hlt, min_eq_left hlt.le, min_eq_left (show a.val + 1 ≤ r by omega)]; ring
      · rw [ite_eq_right hlt, min_eq_right (by omega : r ≤ a.val),
          min_eq_right (show r ≤ a.val + 1 by omega)]; ring
    have hmem : a' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hle : a' ≤ a := Finset.le_max' S a' hmem
    have : a.val + 1 ≤ a.val := hle
    omega
  · have hlast : a.val + 1 = q := by have := a.isLt; omega
    have hr_le : r ≤ q := by
      have : l + 3 ≤ q * m + q := by linarith
      omega
    have hend : blockStart l m q a + blockLen l m q a = l + 3 := by
      unfold blockStart blockLen
      by_cases hlt : a.val < r
      · rw [ite_eq_left hlt, min_eq_left hlt.le]
        have heq1 : (a.val + 1) * m = q * m := by rw [hlast]
        have heq2 : r = q := by omega
        linarith only [heq1, heq2, show q * m + r = l + 3 by omega, hlast]
      · rw [ite_eq_right hlt, min_eq_right (by omega : r ≤ a.val)]
        have heq1 : (a.val + 1) * m = q * m := by rw [hlast]
        have heq2 : a.val * m + m = (a.val + 1) * m := by ring
        linarith only [heq1, heq2, show q * m + r = l + 3 by omega]
    omega

/-- Unique block index containing `t : ZMod (l + 3)`. -/
noncomputable def blockOf {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (t : ZMod (l + 3)) : Fin q :=
  (block_interval_covers hq hl hu t.val (ZMod.val_lt t)).choose

lemma blockOf_spec {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (t : ZMod (l + 3)) :
    blockStart l m q (blockOf hq hl hu t) ≤ t.val ∧
      t.val < blockStart l m q (blockOf hq hl hu t) + blockLen l m q (blockOf hq hl hu t) :=
  (block_interval_covers hq hl hu t.val (ZMod.val_lt t)).choose_spec

lemma blockOf_eq_iff {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (t : ZMod (l + 3)) (a : Fin q) :
    blockOf hq hl hu t = a ↔
      blockStart l m q a ≤ t.val ∧ t.val < blockStart l m q a + blockLen l m q a := by
  constructor
  · rintro rfl; exact blockOf_spec hq hl hu t
  · intro ⟨h1, h2⟩
    have ⟨s1, s2⟩ := blockOf_spec hq hl hu t
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := blockStart_mono (l := l) (m := m) hlt; omega
    · have := blockStart_mono (l := l) (m := m) hgt; omega

/-- Predicate for `x` lying inside box `b` of the `τ`-shifted partition. -/
def inShiftBox {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (τ : Torus l) (b : Fin 3 → Fin q) (x : Torus l) : Prop :=
  ∀ i : Fin 3, blockOf hq hl hu (x i - τ i) = b i

/-- Predicate for `x` and `y` lying in the same box of the `τ`-shifted partition. -/
def sameShiftBox {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (τ : Torus l) (x y : Torus l) : Prop :=
  ∀ i : Fin 3, blockOf hq hl hu (x i - τ i) = blockOf hq hl hu (y i - τ i)

/-- **Convexity of every shifted box** for displacements `|δ i| + m + 1 < l + 3`. -/
lemma inShiftBox_conv {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (τ : Torus l) (b : Fin 3 → Fin q)
    (x : Torus l) (δ : Fin 3 → ℤ)
    (hsmall : ∀ i : Fin 3, (δ i).natAbs + (m + 1) < l + 3)
    (hx : inShiftBox hq hl hu τ b x)
    (hy : inShiftBox hq hl hu τ b (x + fun i => (δ i : ZMod (l + 3))))
    (i : Fin 3) (k : ℕ) (hk : k ≤ (δ i).natAbs) :
    let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
    inShiftBox hq hl hu τ b (x' + (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) := by
  intro x' j
  by_cases hji : j = i
  · subst hji
    have hval_x := (blockOf_eq_iff hq hl hu (x j - τ j) (b j)).mp (hx j)
    have hval_y := (blockOf_eq_iff hq hl hu (x j + (δ j : ZMod (l + 3)) - τ j) (b j)).mp (hy j)
    have hlen_le : blockLen l m q (b j) ≤ m + 1 := (blockLen_bounds (b j)).2
    have hs_x : (x j - τ j).val < l + 3 := ZMod.val_lt _
    have hs_y : (x j + (δ j : ZMod (l + 3)) - τ j).val < l + 3 := ZMod.val_lt _
    have hmod : (((x j + (δ j : ZMod (l + 3)) - τ j).val : ℤ) - ((x j - τ j).val : ℤ) - δ j) % ((l + 3 : ℕ) : ℤ) = 0 := by
      have hc : ((((x j + (δ j : ZMod (l + 3)) - τ j).val : ℤ) - ((x j - τ j).val : ℤ) - δ j : ℤ) : ZMod (l + 3)) = 0 := by
        rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
    have hdiff_lt : |((x j + (δ j : ZMod (l + 3)) - τ j).val : ℤ) - ((x j - τ j).val : ℤ) - δ j| < ((l + 3 : ℕ) : ℤ) := by
      have hsm := hsmall j
      have h1 : |((x j + (δ j : ZMod (l + 3)) - τ j).val : ℤ) - ((x j - τ j).val : ℤ)| ≤ (m : ℤ) := by
        rw [abs_le]; constructor <;> omega
      have h2 : |δ j| = ((δ j).natAbs : ℤ) := Int.natCast_natAbs (δ j) ▸ rfl
      have htri := abs_sub (((x j + (δ j : ZMod (l + 3)) - τ j).val : ℤ) - ((x j - τ j).val : ℤ)) (δ j)
      omega
    have heq_int : ((x j + (δ j : ZMod (l + 3)) - τ j).val : ℤ) = ((x j - τ j).val : ℤ) + δ j := by
      have hdvd : ((l + 3 : ℕ) : ℤ) ∣ ((x j + (δ j : ZMod (l + 3)) - τ j).val : ℤ) - ((x j - τ j).val : ℤ) - δ j :=
        Int.dvd_of_emod_eq_zero hmod
      obtain ⟨r, hr⟩ := hdvd
      have hr0 : r = 0 := by
        by_contra hne
        have : ((l + 3 : ℕ) : ℤ) ≤ |((l + 3 : ℕ) : ℤ) * r| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have : 1 ≤ |r| := Int.one_le_abs hne
          nlinarith
        rw [← hr] at this; omega
      rw [hr0, mul_zero] at hr; omega
    rw [blockOf_eq_iff hq hl hu]
    have hcoord : (x' + (if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) • unitVec l j) j - τ j =
        (x j - τ j) + (((if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) : ℤ) : ZMod (l + 3)) := by
      have h1 : x' j = x j := by simp only [x', Pi.add_apply, lt_irrefl, ite_false, add_zero]
      have h2 : unitVec l j j = 1 := by simp only [unitVec, ite_true]
      have h3 : ((if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) • unitVec l j) j =
          (((if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) : ℤ) : ZMod (l + 3)) := by
        rw [Pi.smul_apply, h2, zsmul_one]
      rw [Pi.add_apply, h1, h3]; ring
    rw [hcoord]
    set t_nat : ℕ := (((x j - τ j).val : ℤ) + if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)).toNat
    have ht_lo : blockStart l m q (b j) ≤ t_nat := by dsimp [t_nat]; split_ifs <;> omega
    have ht_hi : t_nat < blockStart l m q (b j) + blockLen l m q (b j) := by dsimp [t_nat]; split_ifs <;> omega
    have ht_ltR : t_nat < l + 3 := lt_of_lt_of_le ht_hi (blockStart_add_len_le hl hu (b j))
    have ht_eq : (x j - τ j) + (((if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) : ℤ) : ZMod (l + 3)) = (t_nat : ZMod (l + 3)) := by
      have hz : (t_nat : ℤ) = ((x j - τ j).val : ℤ) + (if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) := by
        dsimp [t_nat]; split_ifs <;> omega
      have h1 := congrArg (fun z : ℤ => (z : ZMod (l + 3))) hz
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h1
      exact h1.symm
    rw [ht_eq, ZMod.val_natCast_of_lt ht_ltR]
    exact ⟨ht_lo, ht_hi⟩
  · have hcoord : (x' + (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) j =
        if j < i then x j + (δ j : ZMod (l + 3)) else x j := by
      have h2 : unitVec l i j = 0 := by simp only [unitVec, hji, ite_false]
      have h3 : ((if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) j = 0 := by
        rw [Pi.smul_apply, h2, zsmul_zero]
      rw [Pi.add_apply, h3, add_zero]
      simp only [x', Pi.add_apply]
      split_ifs <;> simp
    rw [hcoord]; split_ifs
    · exact hy j
    · exact hx j

/-- Box-restricted smoothed operator `V_B^τ` for a single shifted box `b`. -/
noncomputable def VBoxMat {l l0 n m q p : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (τ : Torus l) (b : Fin 3 → Fin q) : Matrix (HSec (torus l) p) (HSec (torus l) p) ℝ :=
  (stepVar n)⁻¹ • ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z •
    ∑ u : Torus l, muKernel l l0 u •
      ∑ x ∈ Finset.univ.filter (fun x =>
        inShiftBox hq hl hu τ b x ∧ inShiftBox hq hl hu τ b (x + z • unitVec l i + u)),
        hSwapMat l p x (x + z • unitVec l i + u)

/-- Sum of `VBoxMat` over all `q^3` shifted boxes. -/
noncomputable def VGridMat {l l0 n m q p : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (τ : Torus l) : Matrix (HSec (torus l) p) (HSec (torus l) p) ℝ :=
  ∑ b : Fin 3 → Fin q, VBoxMat (l0 := l0) (n := n) (p := p) hq hl hu τ b

lemma VBoxMat_isHermitian {l l0 n m q p : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (τ : Torus l) (b : Fin 3 → Fin q) :
    (VBoxMat (l0 := l0) (n := n) (p := p) hq hl hu τ b).IsHermitian := by
  unfold VBoxMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _
  rw [Matrix.conjTranspose_sum]; apply Finset.sum_congr rfl; intro z _
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1; apply Finset.sum_congr rfl; intro u _
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1; apply Finset.sum_congr rfl; intro x _
  exact (hSwapMat_isHermitian l p x _).eq

/-- Upper bound `VBoxMat ≤ (1 + 12 l0/n + 9 (l0/n)^2) HBoxMat` on any shifted box `b`! -/
lemma VBoxMat_le_HBoxMat {l l0 n m q p : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (hl0 : 1 ≤ l0) (hn : 1 ≤ n) (hfit : 2 * n + l0 + (m + 1) < l + 3)
    (τ : Torus l) (b : Fin 3 → Fin q) (v : HSec (torus l) p → ℝ) :
    dotProduct v (VBoxMat (l0 := l0) (n := n) (p := p) hq hl hu τ b *ᵥ v) ≤
      (1 + 12 * ((l0 : ℝ) / (n : ℝ)) + 9 * ((l0 : ℝ) / (n : ℝ)) ^ 2) *
        ∑ i : Fin 3, ∑ w ∈ Finset.univ.filter (fun w =>
          inShiftBox hq hl hu τ b w ∧ inShiftBox hq hl hu τ b (w + unitVec l i)),
          dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) := by
  have h := VBox_quad_le hl0 hn v (inShiftBox hq hl hu τ b)
    (fun x δ hδ hx hy i k hk =>
      inShiftBox_conv hq hl hu τ b x δ (fun j => by have := hδ j; omega) hx hy i k hk)
  have hV_eq : dotProduct v (VBoxMat (l0 := l0) (n := n) (p := p) hq hl hu τ b *ᵥ v) =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ u : Torus l, muKernel l l0 u *
          ∑ x ∈ Finset.univ.filter (fun x =>
            inShiftBox hq hl hu τ b x ∧ inShiftBox hq hl hu τ b (x + z • unitVec l i + u)),
            dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v) := by
    unfold VBoxMat
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  rwa [hV_eq]

/-- Count of shifts `s : ZMod (l + 3)` separated by a 1D integer jump `δ`. -/
lemma card_blockOf_diff_le {l m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (δ : ℤ) (hδ : δ.natAbs < l + 3) :
    ((Finset.univ.filter fun s : ZMod (l + 3) =>
      blockOf hq hl hu s ≠ blockOf hq hl hu (s + (δ : ZMod (l + 3)))).card : ℝ) ≤
      (q : ℝ) * |(δ : ℝ)| := by
  let bad : Finset (ZMod (l + 3)) :=
    Finset.univ.biUnion fun c : Fin q =>
      (Finset.range δ.natAbs).image fun k : ℕ =>
        ((blockStart l m q c : ℕ) : ZMod (l + 3)) -
          ((if 0 ≤ δ then (k + 1 : ℤ) else -(k : ℤ)) : ZMod (l + 3))
  have hsub : Finset.univ.filter (fun s : ZMod (l + 3) =>
      blockOf hq hl hu s ≠ blockOf hq hl hu (s + (δ : ZMod (l + 3)))) ⊆ bad := by
    intro s hs
    have hne := (Finset.mem_filter.mp hs).2
    rw [Finset.mem_biUnion]
    by_cases hδp : 0 ≤ δ
    · have hz : (δ : ZMod (l + 3)) = (δ.natAbs : ZMod (l + 3)) := by
        have := congrArg (fun z : ℤ => (z : ZMod (l + 3))) (Int.natAbs_of_nonneg hδp)
        simpa only [Int.cast_natCast] using this.symm
      rcases lt_or_ge (s.val + δ.natAbs) (l + 3) with hlt | hge
      · have hval : (s + (δ : ZMod (l + 3))).val = s.val + δ.natAbs := by
          conv_lhs => rw [hz, ← ZMod.natCast_zmod_val s, ← Nat.cast_add]
          exact ZMod.val_natCast_of_lt hlt
        set bs := blockOf hq hl hu s
        set bt := blockOf hq hl hu (s + (δ : ZMod (l + 3)))
        have hs_spec := blockOf_spec hq hl hu s
        have s1 : blockStart l m q bs ≤ s.val := hs_spec.1
        have s2 : s.val < blockStart l m q bs + blockLen l m q bs := hs_spec.2
        have ht_spec := blockOf_spec hq hl hu (s + (δ : ZMod (l + 3)))
        have t1 : blockStart l m q bt ≤ (s + (δ : ZMod (l + 3))).val := ht_spec.1
        have t2 : (s + (δ : ZMod (l + 3))).val < blockStart l m q bt + blockLen l m q bt := ht_spec.2
        rw [hval] at t1 t2
        have hlt_b : bs.val < bt.val := by
          by_contra hge_b; push Not at hge_b
          rcases eq_or_lt_of_le hge_b with he | hgt
          · exact hne (Fin.ext he.symm)
          · have hm := blockStart_mono (l := l) (m := m) hgt; omega
        have hst_gt : s.val < blockStart l m q bt := by
          have hm := blockStart_mono (l := l) (m := m) hlt_b; omega
        have hk_lt : blockStart l m q bt - s.val - 1 < δ.natAbs := by omega
        refine ⟨bt, Finset.mem_univ _, Finset.mem_image.mpr ⟨blockStart l m q bt - s.val - 1,
          Finset.mem_range.mpr hk_lt, ?_⟩⟩
        rw [ite_eq_left hδp]
        have hnat : (blockStart l m q bt - s.val - 1) + 1 + s.val = blockStart l m q bt := by omega
        have h1 := congrArg (fun n : ℕ => (n : ZMod (l + 3))) hnat
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h1
        rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
        exact (eq_sub_of_add_eq' h1).symm
      · let c : Fin q := ⟨0, hq⟩
        have hst0 : blockStart l m q c = 0 := by simp [blockStart, c]
        have hk_lt : (l + 3) - s.val - 1 < δ.natAbs := by have := ZMod.val_lt s; omega
        refine ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨(l + 3) - s.val - 1,
          Finset.mem_range.mpr hk_lt, ?_⟩⟩
        simp only [hδp, ite_true, hst0, Nat.cast_zero, zero_sub]
        have hnat : ((l + 3) - s.val - 1) + 1 + s.val = l + 3 := by have := ZMod.val_lt s; omega
        have h1 := congrArg (fun n : ℕ => (n : ZMod (l + 3))) hnat
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, ZMod.natCast_zmod_val] at h1
        rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
        rw [eq_neg_of_add_eq_zero_left h1, neg_neg]
    · set s' := s + (δ : ZMod (l + 3))
      have hpos : 0 ≤ -δ := by omega
      have hna : (-δ).natAbs = δ.natAbs := Int.natAbs_neg δ
      have hs_eq : s = s' + ((-δ : ℤ) : ZMod (l + 3)) := by dsimp [s']; push_cast; ring
      have hz : ((-δ : ℤ) : ZMod (l + 3)) = (δ.natAbs : ZMod (l + 3)) := by
        have := congrArg (fun z : ℤ => (z : ZMod (l + 3))) (Int.natAbs_of_nonneg hpos)
        rw [hna, Int.cast_natCast] at this; exact this.symm
      rcases lt_or_ge (s'.val + δ.natAbs) (l + 3) with hlt | hge
      · have hval : s.val = s'.val + δ.natAbs := by
          rw [hs_eq, hz]; conv_lhs => rw [← ZMod.natCast_zmod_val s', ← Nat.cast_add]
          exact ZMod.val_natCast_of_lt hlt
        set bs' := blockOf hq hl hu s'
        set bs := blockOf hq hl hu s
        have hs'_spec := blockOf_spec hq hl hu s'
        have s1 : blockStart l m q bs' ≤ s'.val := hs'_spec.1
        have s2 : s'.val < blockStart l m q bs' + blockLen l m q bs' := hs'_spec.2
        have hs_spec := blockOf_spec hq hl hu s
        have t1 : blockStart l m q bs ≤ s.val := hs_spec.1
        have t2 : s.val < blockStart l m q bs + blockLen l m q bs := hs_spec.2
        rw [hval] at t1 t2
        have hlt_b : bs'.val < bs.val := by
          by_contra hge_b; push Not at hge_b
          rcases eq_or_lt_of_le hge_b with he | hgt
          · exact hne (Fin.ext he)
          · have hm := blockStart_mono (l := l) (m := m) hgt; omega
        have hst_gt : s'.val < blockStart l m q bs := by
          have hm := blockStart_mono (l := l) (m := m) hlt_b; omega
        have hk_lt : s.val - blockStart l m q bs < δ.natAbs := by omega
        refine ⟨bs, Finset.mem_univ _, Finset.mem_image.mpr ⟨s.val - blockStart l m q bs,
          Finset.mem_range.mpr hk_lt, ?_⟩⟩
        rw [ite_eq_right hδp]
        have hnat : blockStart l m q bs + (s.val - blockStart l m q bs) = s.val := by omega
        have h1 := congrArg (fun n : ℕ => (n : ZMod (l + 3))) hnat
        rw [Nat.cast_add, ZMod.natCast_zmod_val] at h1
        rw [sub_neg_eq_add]; exact_mod_cast h1
      · let c : Fin q := ⟨0, hq⟩
        have hst0 : blockStart l m q c = 0 := by simp [blockStart, c]
        have hk_lt : s.val < δ.natAbs := by
          have hlt2 : s'.val + δ.natAbs - (l + 3) < l + 3 := by have := ZMod.val_lt s'; omega
          have heq : (s'.val + δ.natAbs : ZMod (l + 3)) = ((s'.val + δ.natAbs - (l + 3) : ℕ) : ZMod (l + 3)) := by
            have hnat : s'.val + δ.natAbs = (s'.val + δ.natAbs - (l + 3)) + (l + 3) := by omega
            have h1 := congrArg (fun n : ℕ => (n : ZMod (l + 3))) hnat
            rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero] at h1; exact h1
          have hval : s.val = s'.val + δ.natAbs - (l + 3) := by
            rw [hs_eq, hz]; conv_lhs => rw [← ZMod.natCast_zmod_val s', heq]
            exact ZMod.val_natCast_of_lt hlt2
          have := ZMod.val_lt s'; omega
        refine ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨s.val, Finset.mem_range.mpr hk_lt, ?_⟩⟩
        simp only [hδp, ite_false, hst0, Nat.cast_zero, Int.cast_natCast,
          sub_neg_eq_add, zero_add]
        exact ZMod.natCast_zmod_val s
  have hcard : bad.card ≤ q * δ.natAbs := by
    calc bad.card ≤ ∑ c : Fin q, ((Finset.range δ.natAbs).image _).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Fin q, (Finset.range δ.natAbs).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = q * δ.natAbs := by simp
  have hcast : ((Finset.univ.filter fun s : ZMod (l + 3) =>
      blockOf hq hl hu s ≠ blockOf hq hl hu (s + (δ : ZMod (l + 3)))).card : ℝ) ≤
      (q : ℝ) * (δ.natAbs : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans hcard
  rwa [int_natAbs_cast_eq_abs'] at hcast

/-- **Shift-average sandwich**: `(1 - (3n + 2 l0)/m) VMat ≤ (1/V_l) ∑_τ VGridMat τ ≤ VMat`. -/
theorem shift_avg_bounds {l l0 n m q p : ℕ} (hq : 0 < q) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hl : q * m ≤ l + 3) (hu : l + 3 ≤ q * (m + 1))
    (hl0 : l0 ≤ n) (hfit : 3 * n < l + 3) (v : HSec (torus l) p → ℝ) :
    (1 - (3 * (n : ℝ) + 2 * (l0 : ℝ)) / (m : ℝ)) * dotProduct v (VMat l l0 n p *ᵥ v) ≤
      (V (torus l) : ℝ)⁻¹ * ∑ τ : Torus l,
        dotProduct v (VGridMat (l0 := l0) (n := n) (p := p) hq hl hu τ *ᵥ v) ∧
    (V (torus l) : ℝ)⁻¹ * ∑ τ : Torus l,
        dotProduct v (VGridMat (l0 := l0) (n := n) (p := p) hq hl hu τ *ᵥ v) ≤
      dotProduct v (VMat l l0 n p *ᵥ v) := by
  have hV_eq : (V (torus l) : ℝ) = ((l + 3 : ℕ) : ℝ) ^ 3 := by simp [V, torus]
  have hR_pos : (0 : ℝ) < (l + 3 : ℕ) := by positivity
  have hV_pos : (0 : ℝ) < V (torus l) := by rw [hV_eq]; positivity
  have hgrid_eq : ∀ τ : Torus l,
      dotProduct v (VGridMat (l0 := l0) (n := n) (p := p) hq hl hu τ *ᵥ v) =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ u : Torus l, muKernel l l0 u * ∑ x : Torus l,
          if sameShiftBox hq hl hu τ x (x + z • unitVec l i + u) then
            dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v) else 0 := by
    intro τ
    unfold VGridMat VBoxMat
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hs : sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)
    · rw [ite_eq_left hs, Finset.sum_eq_single (fun j => blockOf hq hl hu (x j - τ j))]
      · rw [ite_eq_left ⟨fun _ => rfl, fun j => (hs j).symm⟩]
      · intro b _ hne; rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hne (funext fun j => (h1 j).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hs]; refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hs fun j => (h1 j).trans (h2 j).symm
  have hVmat_eq : dotProduct v (VMat l l0 n p *ᵥ v) =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ u : Torus l, muKernel l l0 u * ∑ x : Torus l,
          dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v) := by
    unfold VMat
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hswap : (V (torus l) : ℝ)⁻¹ * ∑ τ : Torus l,
        dotProduct v (VGridMat (l0 := l0) (n := n) (p := p) hq hl hu τ *ᵥ v) =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ u : Torus l, muKernel l l0 u * ∑ x : Torus l,
          ((V (torus l) : ℝ)⁻¹ * ((Finset.univ.filter fun τ : Torus l =>
            sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ)) *
          dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v) := by
    simp_rw [hgrid_eq, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (V (torus l) : ℝ)⁻¹, mul_assoc]; congr 1
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [← Finset.mul_sum]; rw [← mul_assoc, mul_comm (V (torus l) : ℝ)⁻¹, mul_assoc]; congr 1
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [← Finset.mul_sum]; rw [← mul_assoc, mul_comm (V (torus l) : ℝ)⁻¹, mul_assoc]; congr 1
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hfrac : ∀ (i : Fin 3) (z : ℤ) (u : Torus l) (x : Torus l),
      z ∈ stepSupp n → 0 < muKernel l l0 u →
      1 - (3 * (n : ℝ) + 2 * (l0 : ℝ)) / (m : ℝ) ≤
        (V (torus l) : ℝ)⁻¹ * ((Finset.univ.filter fun τ : Torus l =>
          sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ) ∧
      (V (torus l) : ℝ)⁻¹ * ((Finset.univ.filter fun τ : Torus l =>
          sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ) ≤ 1 := by
    intro i z u x hz hmu
    constructor
    · have hex_ab : ∃ a b : BoxPt l0 l0 l0, boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u := by
        by_contra hnone; push Not at hnone
        have h0 : muKernel l l0 u = 0 := by
          unfold muKernel
          have : ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
              (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right (hnone a b)
          rw [this, mul_zero]
        linarith only [hmu, h0]
      obtain ⟨a, b, hab⟩ := hex_ab
      let du : Fin 3 → ℤ := fun
        | 0 => (a.1.val : ℤ) - (b.1.val : ℤ)
        | 1 => (a.2.1.val : ℤ) - (b.2.1.val : ℤ)
        | 2 => (a.2.2.val : ℤ) - (b.2.2.val : ℤ)
      let δ : Fin 3 → ℤ := fun j => (if j = i then z else 0) + du j
      have hvec : z • unitVec l i + u = fun j => (δ j : ZMod (l + 3)) := by
        rw [← hab]; funext j; fin_cases j <;> fin_cases i <;> simp [δ, du, unitVec, boxEmb]
      have hza : |(z : ℝ)| ≤ 2 * (n : ℝ) := (stepSupp_abs_bounds hz).2
      have hz_nat : z.natAbs ≤ 2 * n := by
        have h1 : |z| ≤ ((2 * n : ℕ) : ℤ) := by
          exact_mod_cast (by push_cast; exact hza : |(z : ℝ)| ≤ ((2 * n : ℕ) : ℝ))
        rw [← Int.natCast_natAbs] at h1; exact_mod_cast h1
      have hdu_nat : ∀ j : Fin 3, (du j).natAbs < l0 := fun j => by
        fin_cases j
        · exact int_sub_natAbs_lt' a.1.isLt b.1.isLt
        · exact int_sub_natAbs_lt' a.2.1.isLt b.2.1.isLt
        · exact int_sub_natAbs_lt' a.2.2.isLt b.2.2.isLt
      have hδ_lt : ∀ j : Fin 3, (δ j).natAbs < l + 3 := fun j => by
        have h1 : (δ j).natAbs ≤ (if j = i then z else 0).natAbs + (du j).natAbs :=
          Int.natAbs_add_le (if j = i then z else 0) (du j)
        have hdu_j := hdu_nat j
        by_cases hji : j = i
        · rw [ite_eq_left hji] at h1; omega
        · rw [ite_eq_right hji, Int.natAbs_zero, zero_add] at h1; omega
      have hδ_sum : ∑ j : Fin 3, |(δ j : ℝ)| ≤ 3 * (n : ℝ) + 2 * (l0 : ℝ) := by
        have hdu_le : ∀ j : Fin 3, |(du j : ℝ)| ≤ (l0 : ℝ) := fun j => by
          fin_cases j
          · exact int_sub_abs_le' a.1.isLt b.1.isLt
          · exact int_sub_abs_le' a.2.1.isLt b.2.1.isLt
          · exact int_sub_abs_le' a.2.2.isLt b.2.2.isLt
        have hδ_le : ∀ j : Fin 3, |(δ j : ℝ)| ≤ (if j = i then 2 * (n : ℝ) else 0) + (l0 : ℝ) := fun j => by
          dsimp [δ]; push_cast
          have htri := abs_add_le (if j = i then (z : ℝ) else 0) (du j : ℝ)
          have hdu_j := hdu_le j
          split_ifs at htri ⊢
          · linarith only [htri, hza, hdu_j]
          · rw [abs_zero] at htri; linarith only [htri, hdu_j]
        have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hδ_le j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at h
        simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h
        push_cast at h
        have hl0r : (l0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl0
        linarith only [h, hl0r]
      let badJ : Fin 3 → Finset (Torus l) := fun j =>
        Finset.univ.filter fun τ : Torus l =>
          blockOf hq hl hu (x j - τ j) ≠ blockOf hq hl hu (x j - τ j + (δ j : ZMod (l + 3)))
      have hbad_card : ∀ j : Fin 3, ((badJ j).card : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ 2 * ((q : ℝ) * |(δ j : ℝ)|) := by
        intro j
        let bad1D : Finset (ZMod (l + 3)) :=
          Finset.univ.filter fun s : ZMod (l + 3) =>
            blockOf hq hl hu s ≠ blockOf hq hl hu (s + (δ j : ZMod (l + 3)))
        let e : Torus l ≃ ZMod (l + 3) × (ZMod (l + 3) × ZMod (l + 3)) :=
          match j with
          | 0 => { toFun := fun τ => (x 0 - τ 0, (τ 1, τ 2))
                   invFun := fun p k => match k with | 0 => x 0 - p.1 | 1 => p.2.1 | 2 => p.2.2
                   left_inv := fun τ => by funext k; fin_cases k <;> simp
                   right_inv := fun p => by cases p with | mk a bc => cases bc; simp }
          | 1 => { toFun := fun τ => (x 1 - τ 1, (τ 0, τ 2))
                   invFun := fun p k => match k with | 0 => p.2.1 | 1 => x 1 - p.1 | 2 => p.2.2
                   left_inv := fun τ => by funext k; fin_cases k <;> simp
                   right_inv := fun p => by cases p with | mk a bc => cases bc; simp }
          | 2 => { toFun := fun τ => (x 2 - τ 2, (τ 0, τ 1))
                   invFun := fun p k => match k with | 0 => p.2.1 | 1 => p.2.2 | 2 => x 2 - p.1
                   left_inv := fun τ => by funext k; fin_cases k <;> simp
                   right_inv := fun p => by cases p with | mk a bc => cases bc; simp }
        have hce : (badJ j).card = (bad1D ×ˢ (Finset.univ : Finset (ZMod (l + 3) × ZMod (l + 3)))).card := by
          refine Finset.card_bij (fun τ _ => e τ) ?_ ?_ ?_
          · intro τ hτ
            have := (Finset.mem_filter.mp hτ).2
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
            fin_cases j <;> exact this
          · intro τ1 _ τ2 _ h; exact e.injective h
          · intro p hp
            refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
            have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            fin_cases j <;> simpa [e] using h1
        rw [hce, Finset.card_product]
        have h1 := card_blockOf_diff_le hq hl hu (δ j) (hδ_lt j)
        have hcard_u : ((Finset.univ : Finset (ZMod (l + 3) × ZMod (l + 3))).card : ℝ) = ((l + 3 : ℕ) : ℝ) ^ 2 := by
          simp [sq]
        rw [Nat.cast_mul, hcard_u, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have hcompl : (Finset.univ.filter fun τ : Torus l =>
          ¬ sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)) ⊆ Finset.univ.biUnion badJ := by
        intro τ hτ
        have hns := (Finset.mem_filter.mp hτ).2
        unfold sameShiftBox at hns; push Not at hns
        obtain ⟨j, hj⟩ := hns
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have heq : x j + (z • unitVec l i + u) j - τ j = x j - τ j + (δ j : ZMod (l + 3)) := by
          rw [show (z • unitVec l i + u) j = (δ j : ZMod (l + 3)) from congr_fun hvec j]; ring
        have hrew : (x + z • unitVec l i + u) j - τ j = x j - τ j + (δ j : ZMod (l + 3)) := by
          rw [show (x + z • unitVec l i + u) j = x j + (z • unitVec l i + u) j by
            simp only [Pi.add_apply]; ring, heq]
        rwa [← hrew]
      have hbad_tot : ((Finset.univ.filter fun τ : Torus l =>
          ¬ sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ) ≤
          ((l + 3 : ℕ) : ℝ) ^ 2 * (q : ℝ) * (3 * (n : ℝ) + 2 * (l0 : ℝ)) := by
        calc _ ≤ ((Finset.univ.biUnion badJ).card : ℝ) := by exact_mod_cast Finset.card_le_card hcompl
          _ ≤ ∑ j : Fin 3, ((badJ j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ j : Fin 3, ((l + 3 : ℕ) : ℝ) ^ 2 * ((q : ℝ) * |(δ j : ℝ)|) := Finset.sum_le_sum fun j _ => hbad_card j
          _ = ((l + 3 : ℕ) : ℝ) ^ 2 * (q : ℝ) * ∑ j : Fin 3, |(δ j : ℝ)| := by
              simp_rw [← Finset.mul_sum]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hδ_sum (by positivity)
      have hpart : ((Finset.univ.filter fun τ : Torus l =>
            sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ) +
          ((Finset.univ.filter fun τ : Torus l =>
            ¬ sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ) = (V (torus l) : ℝ) := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Torus l)))
          (p := fun τ => sameShiftBox hq hl hu τ x (x + z • unitVec l i + u))
        have htot : (Finset.univ : Finset (Torus l)).card = V (torus l) := by simp [Torus, V, torus]
        rw [htot] at h; exact_mod_cast h
      have hqm : (q : ℝ) / ((l + 3 : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        rw [div_le_div_iff₀ hR_pos hm_pos]
        have : (q : ℝ) * (m : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast hl
        linarith only [this]
      have hdiv : (V (torus l) : ℝ)⁻¹ * (((l + 3 : ℕ) : ℝ) ^ 2 * (q : ℝ) * (3 * (n : ℝ) + 2 * (l0 : ℝ))) ≤
          (3 * (n : ℝ) + 2 * (l0 : ℝ)) / (m : ℝ) := by
        rw [hV_eq]
        have heq : (((l + 3 : ℕ) : ℝ) ^ 3)⁻¹ * (((l + 3 : ℕ) : ℝ) ^ 2 * (q : ℝ) * (3 * (n : ℝ) + 2 * (l0 : ℝ))) =
            ((q : ℝ) / ((l + 3 : ℕ) : ℝ)) * (3 * (n : ℝ) + 2 * (l0 : ℝ)) := by field_simp
        rw [heq]
        calc ((q : ℝ) / ((l + 3 : ℕ) : ℝ)) * (3 * (n : ℝ) + 2 * (l0 : ℝ))
            ≤ (1 / (m : ℝ)) * (3 * (n : ℝ) + 2 * (l0 : ℝ)) :=
              mul_le_mul_of_nonneg_right hqm (by positivity)
          _ = (3 * (n : ℝ) + 2 * (l0 : ℝ)) / (m : ℝ) := by ring
      have h1 := mul_le_mul_of_nonneg_left hbad_tot (inv_nonneg.mpr hV_pos.le)
      have h2 : (V (torus l) : ℝ)⁻¹ * ((Finset.univ.filter fun τ : Torus l =>
            sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ) +
          (V (torus l) : ℝ)⁻¹ * ((Finset.univ.filter fun τ : Torus l =>
            ¬ sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card : ℝ) = 1 := by
        rw [← mul_add, hpart, inv_mul_cancel₀ hV_pos.ne']
      linarith only [h1, h2, hdiv]
    · have hle : (Finset.univ.filter fun τ : Torus l =>
          sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)).card ≤ V (torus l) := by
        exact (Finset.card_le_univ _).trans_eq (by simp [Torus, V, torus])
      rw [inv_mul_le_iff₀ hV_pos, mul_one]; exact_mod_cast hle
  rw [hswap, hVmat_eq]
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  constructor
  · rw [← mul_assoc, mul_comm (1 - _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z hz => ?_
    rw [← mul_assoc, mul_comm _ (stepProb n z), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (stepProb_nonneg n z)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    by_cases hmu : muKernel l l0 u = 0
    · simp [hmu]
    · have hmup : 0 < muKernel l l0 u := lt_of_le_of_ne (muKernel_nonneg l l0 u) (Ne.symm hmu)
      rw [← mul_assoc, mul_comm _ (muKernel l l0 u), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hmup.le
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
      exact mul_le_mul_of_nonneg_right (hfrac i z u x hz hmup).1 (hSwapMat_quad_nonneg _ _ _ _ _)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun u _ => ?_) (stepProb_nonneg n z)) (by positivity)
    by_cases hmu : muKernel l l0 u = 0
    · simp [hmu]
    · have hmup : 0 < muKernel l l0 u := lt_of_le_of_ne (muKernel_nonneg l l0 u) (Ne.symm hmu)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hmup.le
      have := mul_le_mul_of_nonneg_right (hfrac i z u x hz hmup).2
        (hSwapMat_quad_nonneg _ _ _ _ _ : 0 ≤ dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v))
      rwa [one_mul] at this

end BoxPartition

end FerroHelix
