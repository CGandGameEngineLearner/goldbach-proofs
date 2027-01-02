import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.HighBeta
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MatrixTools
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SpinOps
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.PathCompare
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section BlockGeom

abbrev BIdx (l s : ℕ) := Fin 3 → Fin ((l + 3) / s)

def block (l s : ℕ) (Q : BIdx l s) : Finset (X l) :=
  FerroThermalPressureLimits.partBox l s Q

lemma block_disjoint {l s : ℕ} (hs : 0 < s) (hsl : s ≤ l + 3)
    {Q1 Q2 : BIdx l s} (hne : Q1 ≠ Q2) :
    Disjoint (block l s Q1) (block l s Q2) :=
  FerroThermalPressureLimits.partBox_disjoint hs hsl hne

lemma block_cover (l s : ℕ) (hs : 0 < s) (hsl : s ≤ l + 3) :
    (Finset.univ : Finset (BIdx l s)).biUnion (block l s) = Finset.univ :=
  FerroThermalPressureLimits.partBox_cover l s hs hsl

lemma card_filter_pi3 {α : Type*} [Fintype α] [DecidableEq α] (P : Fin 3 → α → Prop)
    [DecidablePred fun f : Fin 3 → α => ∀ i : Fin 3, P i (f i)]
    [DecidablePred (P 0)] [DecidablePred (P 1)] [DecidablePred (P 2)] :
    (Finset.univ.filter fun f : Fin 3 → α => ∀ i : Fin 3, P i (f i)).card =
      (Finset.univ.filter (P 0)).card * (Finset.univ.filter (P 1)).card *
        (Finset.univ.filter (P 2)).card := by
  have hbij : (Finset.univ.filter fun f : Fin 3 → α => ∀ i : Fin 3, P i (f i)).card =
      (((Finset.univ.filter (P 0)) ×ˢ (Finset.univ.filter (P 1))) ×ˢ
        (Finset.univ.filter (P 2))).card := by
    refine Finset.card_bij (fun f _ => ((f 0, f 1), f 2)) ?_ ?_ ?_
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hf' 0, hf' 1⟩, hf' 2⟩
    · intro f1 _ f2 _ heq
      ext i
      fin_cases i
      · exact congr_arg (fun p => p.1.1) heq
      · exact congr_arg (fun p => p.1.2) heq
      · exact congr_arg (fun p => p.2) heq
    · intro p hp
      rcases p with ⟨⟨a, b⟩, c⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨fun i => match i with | 0 => a | 1 => b | 2 => c, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      fin_cases i
      · exact hp.1.1
      · exact hp.1.2
      · exact hp.2
  rw [hbij, Finset.card_product, Finset.card_product]

lemma card_zmod_Ico {l a b : ℕ} (hb : b ≤ l + 3) :
    (Finset.univ.filter fun z : ZMod (l + 3) => a ≤ z.val ∧ z.val < b).card = b - a := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    exact Finset.mem_Ico.mpr hz'
  · intro z1 _ z2 _ h
    exact ZMod.val_injective (l + 3) h
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hval : ((k : ZMod (l + 3))).val = k := ZMod.val_natCast_of_lt (by omega)
    refine ⟨(k : ZMod (l + 3)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; exact hk'⟩, hval⟩

lemma boxSet_card {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3) :
    (FerroThermalTraceUniformBound.boxSet l a b).card =
      (b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2) := by
  have hEq : FerroThermalTraceUniformBound.boxSet l a b =
      Finset.univ.filter (fun x : Fin 3 → ZMod (l + 3) => ∀ i : Fin 3, a i ≤ (x i).val ∧ (x i).val < b i) := by
    ext x; simp [FerroThermalTraceUniformBound.boxSet]
  have hc := card_filter_pi3 (α := ZMod (l + 3)) (fun i z => a i ≤ z.val ∧ z.val < b i)
  rw [hEq, hc, card_zmod_Ico (hb 0), card_zmod_Ico (hb 1), card_zmod_Ico (hb 2)]

lemma partHi_sub_partLo_le_two_mul {l s k : ℕ} (hs : 0 < s) (hsl : 2 * s ≤ l + 3) :
    FerroThermalPressureLimits.partHi (l + 3) s k -
      FerroThermalPressureLimits.partLo (l + 3) s k ≤ 2 * s := by
  have hbd := (FerroThermalPressureLimits.partHi_sub_partLo (l + 3) s k hs (by omega)).2
  by_cases hs1 : s = 1
  · subst hs1
    have hdiv : 1 / ((l + 3) / 1) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hm : 2 ≤ (l + 3) / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
    have hq : s / ((l + 3) / s) ≤ s / 2 := Nat.div_le_div_left hm (by omega)
    omega

lemma block_card_ge {l s : ℕ} (hs : 0 < s) (hsl : s ≤ l + 3) (Q : BIdx l s) :
    s ^ 3 ≤ (block l s Q).card := by
  unfold block FerroThermalPressureLimits.partBox
  rw [boxSet_card (fun i => FerroThermalPressureLimits.partHi_le (l + 3) s (Q i).val hs hsl (Q i).isLt)]
  have h0 := (FerroThermalPressureLimits.partHi_sub_partLo (l + 3) s (Q 0).val hs hsl).1
  have h1 := (FerroThermalPressureLimits.partHi_sub_partLo (l + 3) s (Q 1).val hs hsl).1
  have h2 := (FerroThermalPressureLimits.partHi_sub_partLo (l + 3) s (Q 2).val hs hsl).1
  rw [show s ^ 3 = s * s * s by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2

lemma block_card_le {l s : ℕ} (hs : 0 < s) (hsl : 2 * s ≤ l + 3) (Q : BIdx l s) :
    (block l s Q).card ≤ (2 * s) ^ 3 := by
  unfold block FerroThermalPressureLimits.partBox
  rw [boxSet_card (fun i => FerroThermalPressureLimits.partHi_le (l + 3) s (Q i).val hs (by omega) (Q i).isLt)]
  have h0 := partHi_sub_partLo_le_two_mul (l := l) (k := (Q 0).val) hs hsl
  have h1 := partHi_sub_partLo_le_two_mul (l := l) (k := (Q 1).val) hs hsl
  have h2 := partHi_sub_partLo_le_two_mul (l := l) (k := (Q 2).val) hs hsl
  rw [show (2 * s) ^ 3 = (2 * s) * (2 * s) * (2 * s) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2

lemma card_BIdx_le {l s : ℕ} (hs : 0 < s) :
    (Fintype.card (BIdx l s) : ℝ) ≤ (V l : ℝ) / (s : ℝ) ^ 3 := by
  have hcard : Fintype.card (BIdx l s) = ((l + 3) / s) ^ 3 := by
    simp [BIdx]
  rw [hcard, Nat.cast_pow, V, Nat.cast_pow, ← div_pow]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hdiv : (((l + 3) / s : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    exact_mod_cast Nat.div_mul_le_self (l + 3) s
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 3

noncomputable def blockOf {l s : ℕ} (hs : 0 < s) (hsl : s ≤ l + 3) (x : X l) : BIdx l s :=
  Classical.choose (Finset.mem_biUnion.mp (by rw [block_cover l s hs hsl]; exact Finset.mem_univ x))

lemma mem_block_blockOf {l s : ℕ} (hs : 0 < s) (hsl : s ≤ l + 3) (x : X l) :
    x ∈ block l s (blockOf hs hsl x) :=
  (Classical.choose_spec (Finset.mem_biUnion.mp
    (by rw [block_cover l s hs hsl]; exact Finset.mem_univ x))).2

lemma blockOf_eq_of_mem {l s : ℕ} (hs : 0 < s) (hsl : s ≤ l + 3) {x : X l} {Q : BIdx l s}
    (hx : x ∈ block l s Q) : blockOf hs hsl x = Q := by
  by_contra hne
  exact Finset.disjoint_left.mp (block_disjoint hs hsl hne) (mem_block_blockOf hs hsl x) hx

lemma zmod_sub_val_of_le {l : ℕ} {a b : ZMod (l + 3)} (h : b.val ≤ a.val) :
    (a - b).val = a.val - b.val := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have h1 : a - b = ((a.val - b.val : ℕ) : ZMod (l + 3)) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt (by have := ZMod.val_lt a; omega)]

lemma zmod_sub_val_of_lt {l : ℕ} {a b : ZMod (l + 3)} (h : a.val < b.val) :
    (a - b).val = l + 3 + a.val - b.val := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hb : b.val < l + 3 := ZMod.val_lt b
  have h1 : a - b = ((l + 3 + a.val - b.val : ℕ) : ZMod (l + 3)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt (by omega)]

lemma zmod_neg_val {l : ℕ} (z : ZMod (l + 3)) :
    (-z).val = if z.val = 0 then 0 else l + 3 - z.val := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  by_cases hz : z.val = 0
  · rw [if_pos hz]
    have h0 : z = 0 := ZMod.val_injective (l + 3) (by rw [hz, ZMod.val_zero])
    simp [h0]
  · rw [if_neg hz]
    have h1 := zmod_sub_val_of_lt (a := (0 : ZMod (l + 3))) (b := z) (by rw [ZMod.val_zero]; omega)
    simpa [ZMod.val_zero] using h1

lemma zmod_val_add_one {l : ℕ} (z : ZMod (l + 3)) :
    (z + 1).val = if z.val + 1 < l + 3 then z.val + 1 else 0 := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hz : z.val < l + 3 := ZMod.val_lt z
  have h1 : (z + 1).val = (z.val + 1) % (l + 3) := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < l + 3 by omega)]
  rw [h1]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : z.val + 1 = l + 3 := by omega
    rw [heq, Nat.mod_self]

def dist1D (l : ℕ) (a b : ZMod (l + 3)) : ℕ :=
  min (a - b).val (b - a).val

lemma dist1D_symm (l : ℕ) (a b : ZMod (l + 3)) : dist1D l a b = dist1D l b a :=
  min_comm _ _

lemma dist1D_self (l : ℕ) (a : ZMod (l + 3)) : dist1D l a a = 0 := by
  simp [dist1D]

lemma dist1D_le_half (l : ℕ) (a b : ZMod (l + 3)) : 2 * dist1D l a b ≤ l + 3 := by
  unfold dist1D
  have hba : b - a = -(a - b) := by ring
  rw [hba, zmod_neg_val]
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hlt := ZMod.val_lt (a - b)
  split_ifs <;> omega

lemma dist1D_add_one_nat (l : ℕ) (a b : ZMod (l + 3)) :
    dist1D l (a + 1) b ≤ dist1D l a b + 1 ∧ dist1D l a b ≤ dist1D l (a + 1) b + 1 := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  set z : ZMod (l + 3) := a - b
  have h0 : a - b = z := rfl
  have h1 : a + 1 - b = z + 1 := by dsimp only [z]; ring
  have h2 : b - (a + 1) = -(z + 1) := by dsimp only [z]; ring
  have h3 : b - a = -z := by dsimp only [z]; ring
  unfold dist1D
  rw [h0, h1, h2, h3, zmod_neg_val, zmod_neg_val, zmod_val_add_one]
  have hz := ZMod.val_lt z
  by_cases hz0 : z.val = 0
  · have hlt : z.val + 1 < l + 3 := by omega
    rw [if_pos hlt, if_neg (by omega : z.val + 1 ≠ 0), if_pos hz0, min_def, min_def]
    split_ifs <;> omega
  · by_cases hz1 : z.val + 1 < l + 3
    · rw [if_pos hz1, if_neg (by omega : z.val + 1 ≠ 0), if_neg hz0, min_def, min_def]
      split_ifs <;> omega
    · rw [if_neg hz1, if_pos rfl, if_neg hz0, min_def, min_def]
      split_ifs <;> omega

lemma dist1D_add_one_le (l : ℕ) (a b : ZMod (l + 3)) :
    |(dist1D l (a + 1) b : ℝ) - (dist1D l a b : ℝ)| ≤ 1 := by
  have h := dist1D_add_one_nat l a b
  have h1 : (dist1D l (a + 1) b : ℝ) ≤ (dist1D l a b : ℝ) + 1 := by exact_mod_cast h.1
  have h2 : (dist1D l a b : ℝ) ≤ (dist1D l (a + 1) b : ℝ) + 1 := by exact_mod_cast h.2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

def pBox (l : ℕ) (x0 : X l) (L : ℕ) : Finset (X l) :=
  Finset.univ.filter fun x => ∀ i : Fin 3, (x i - x0 i).val < L

def pBoxEdges (l : ℕ) (x0 : X l) (L : ℕ) : Finset (E l) :=
  Finset.univ.filter fun e => e.1 ∈ pBox l x0 L ∧ (e.1 e.2 - x0 e.2).val + 1 < L

lemma card_zmod_sub_lt {l L : ℕ} (c : ZMod (l + 3)) (hL : L ≤ l + 3) :
    (Finset.univ.filter fun z : ZMod (l + 3) => (z - c).val < L).card = L := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  conv_rhs => rw [← Finset.card_range L]
  refine Finset.card_bij (fun z _ => (z - c).val) ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
  · intro z1 _ z2 _ h
    have hsub := ZMod.val_injective (l + 3) h
    calc z1 = z1 - c + c := (sub_add_cancel z1 c).symm
      _ = z2 - c + c := by rw [hsub]
      _ = z2 := sub_add_cancel z2 c
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have hval : ((k : ZMod (l + 3))).val = k := ZMod.val_natCast_of_lt (by omega)
    refine ⟨c + (k : ZMod (l + 3)), ?_, by rw [add_sub_cancel_left, hval]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [add_sub_cancel_left, hval]; exact hk'⟩

lemma pBox_card {l : ℕ} (x0 : X l) {L : ℕ} (hL : L ≤ l + 3) :
    (pBox l x0 L).card = L ^ 3 := by
  change (Finset.univ.filter fun x : Fin 3 → ZMod (l + 3) =>
    ∀ i : Fin 3, (x i - x0 i).val < L).card = _
  rw [card_filter_pi3 (P := fun i z => (z - x0 i).val < L),
    card_zmod_sub_lt (x0 0) hL, card_zmod_sub_lt (x0 1) hL, card_zmod_sub_lt (x0 2) hL]
  ring

def blockCorner (l s : ℕ) (Q : BIdx l s) : X l :=
  fun i => ((FerroThermalPressureLimits.partLo (l + 3) s (Q i).val : ℕ) : ZMod (l + 3))

def blockPlusBase (l s : ℕ) (Q : BIdx l s) : X l :=
  fun i => blockCorner l s Q i - ((2 * s : ℕ) : ZMod (l + 3))

def blockPlus (l s : ℕ) (Q : BIdx l s) : Finset (X l) :=
  pBox l (blockPlusBase l s Q) (6 * s)

def blockPlusEdges (l s : ℕ) (Q : BIdx l s) : Finset (E l) :=
  pBoxEdges l (blockPlusBase l s Q) (6 * s)

lemma block_subset_blockPlus {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (Q : BIdx l s) :
    block l s Q ⊆ blockPlus l s Q := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  intro x hx
  simp only [block, FerroThermalPressureLimits.partBox, FerroThermalTraceUniformBound.boxSet,
    Finset.mem_filter, Finset.mem_univ, true_and] at hx
  unfold blockPlus pBox blockPlusBase blockCorner
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  set a := FerroThermalPressureLimits.partLo (l + 3) s (Q i).val
  set b := FerroThermalPressureLimits.partHi (l + 3) s (Q i).val
  have hba : b - a ≤ 2 * s := partHi_sub_partLo_le_two_mul (by omega) (by omega)
  have hxi := hx i
  have hdiff : x i - ((a : ZMod (l + 3)) - ((2 * s : ℕ) : ZMod (l + 3))) =
      (((x i).val - a + 2 * s : ℕ) : ZMod (l + 3)) := by
    rw [Nat.cast_add, Nat.cast_sub hxi.1, ZMod.natCast_zmod_val]; ring
  rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
  omega

lemma tip_mem_blockPlus_of_mem_block {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {Q : BIdx l s} {x : X l} (hx : x ∈ block l s Q) (d : Fin 3) :
    tip (x, d) ∈ blockPlus l s Q := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  simp only [block, FerroThermalPressureLimits.partBox, FerroThermalTraceUniformBound.boxSet,
    Finset.mem_filter, Finset.mem_univ, true_and] at hx
  unfold blockPlus pBox blockPlusBase blockCorner
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  set a := FerroThermalPressureLimits.partLo (l + 3) s (Q i).val
  set b := FerroThermalPressureLimits.partHi (l + 3) s (Q i).val
  have hba : b - a ≤ 2 * s := partHi_sub_partLo_le_two_mul (by omega) (by omega)
  have hxi := hx i
  dsimp only [tip]
  by_cases hi : i = d
  · rw [if_pos hi]
    have hdiff : x i + 1 - ((a : ZMod (l + 3)) - ((2 * s : ℕ) : ZMod (l + 3))) =
        (((x i).val - a + 2 * s + 1 : ℕ) : ZMod (l + 3)) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hxi.1, ZMod.natCast_zmod_val, Nat.cast_one]; ring
    rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
    omega
  · rw [if_neg hi, add_zero]
    have hdiff : x i - ((a : ZMod (l + 3)) - ((2 * s : ℕ) : ZMod (l + 3))) =
        (((x i).val - a + 2 * s : ℕ) : ZMod (l + 3)) := by
      rw [Nat.cast_add, Nat.cast_sub hxi.1, ZMod.natCast_zmod_val]; ring
    rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
    omega

lemma finer_block_subset_blockPlus {l s s' : ℕ} (hs' : 1 ≤ s') (hss : s' ≤ s)
    (hsl : 8 * s ≤ l + 3) {Q' : BIdx l s'} {Q : BIdx l s}
    (hmeet : ∃ z, z ∈ block l s' Q' ∧ z ∈ block l s Q) :
    block l s' Q' ⊆ blockPlus l s Q := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  rcases hmeet with ⟨z, hz', hz⟩
  simp only [block, FerroThermalPressureLimits.partBox, FerroThermalTraceUniformBound.boxSet,
    Finset.mem_filter, Finset.mem_univ, true_and] at hz' hz
  intro x hx
  simp only [block, FerroThermalPressureLimits.partBox, FerroThermalTraceUniformBound.boxSet,
    Finset.mem_filter, Finset.mem_univ, true_and] at hx
  unfold blockPlus pBox blockPlusBase blockCorner
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  set a := FerroThermalPressureLimits.partLo (l + 3) s (Q i).val
  set b := FerroThermalPressureLimits.partHi (l + 3) s (Q i).val
  set a' := FerroThermalPressureLimits.partLo (l + 3) s' (Q' i).val
  set b' := FerroThermalPressureLimits.partHi (l + 3) s' (Q' i).val
  have hba : b - a ≤ 2 * s := partHi_sub_partLo_le_two_mul (by omega) (by omega)
  have hba' : b' - a' ≤ 2 * s' := partHi_sub_partLo_le_two_mul (by omega) (by omega)
  have hzi := hz i
  have hzi' := hz' i
  have hxi := hx i
  have hle : a ≤ (x i).val + 2 * s := by omega
  have hdiff : x i - ((a : ZMod (l + 3)) - ((2 * s : ℕ) : ZMod (l + 3))) =
      ((((x i).val + 2 * s) - a : ℕ) : ZMod (l + 3)) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val]; ring
  rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
  omega

lemma blockPlus_overlap_1D {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (z : ZMod (l + 3)) :
    (Finset.univ.filter fun q : Fin ((l + 3) / s) =>
      (z - (((FerroThermalPressureLimits.partLo (l + 3) s q.val : ℕ) : ZMod (l + 3)) -
        ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s).card ≤ 7 := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  set S := Finset.univ.filter fun q : Fin ((l + 3) / s) =>
    (z - (((FerroThermalPressureLimits.partLo (l + 3) s q.val : ℕ) : ZMod (l + 3)) -
      ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s
  set d : Fin ((l + 3) / s) → ℕ := fun q =>
    (z - (((FerroThermalPressureLimits.partLo (l + 3) s q.val : ℕ) : ZMod (l + 3)) -
      ((2 * s : ℕ) : ZMod (l + 3)))).val
  have hcard6 : S.card ≤ (Finset.range 6).card := by
    refine Finset.card_le_card_of_injOn (fun q => d q / s) ?_ ?_
    · intro q hq
      have hlt : d q < 6 * s := (Finset.mem_filter.mp hq).2
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)
    · intro q1 hq1 q2 hq2 hdiv
      have hd1 : d q1 < 6 * s := (Finset.mem_filter.mp hq1).2
      have hd2 : d q2 < 6 * s := (Finset.mem_filter.mp hq2).2
      have hgap : ∀ u v : Fin ((l + 3) / s), u.val < v.val →
          s ≤ FerroThermalPressureLimits.partLo (l + 3) s v.val -
            FerroThermalPressureLimits.partLo (l + 3) s u.val ∧
          FerroThermalPressureLimits.partLo (l + 3) s v.val -
            FerroThermalPressureLimits.partLo (l + 3) s u.val ≤ l + 3 - s := by
        intro u v huv
        have hstep := (FerroThermalPressureLimits.partHi_sub_partLo (l + 3) s u.val (by omega) (by omega)).1
        have hmono := FerroThermalPressureLimits.partLo_mono (l + 3) s (show u.val + 1 ≤ v.val by omega)
        have hhi := FerroThermalPressureLimits.partHi_le (l + 3) s v.val (by omega) (by omega) v.isLt
        have hvstep := (FerroThermalPressureLimits.partHi_sub_partLo (l + 3) s v.val (by omega) (by omega)).1
        unfold FerroThermalPressureLimits.partHi at hstep hhi hvstep
        omega
      have hsep : ∀ u v : Fin ((l + 3) / s), u.val < v.val →
          d u < 6 * s → d v < 6 * s → d u / s ≠ d v / s := by
        intro u v huv hdu hdv heq
        have hdu_eq := Nat.div_add_mod (d u) s
        have hdv_eq := Nat.div_add_mod (d v) s
        have hdu_mod := Nat.mod_lt (d u) (by omega : 0 < s)
        have hdv_mod := Nat.mod_lt (d v) (by omega : 0 < s)
        have hclose : d u < d v + s ∧ d v < d u + s := by rw [heq] at hdu_eq; omega
        set au := FerroThermalPressureLimits.partLo (l + 3) s u.val
        set av := FerroThermalPressureLimits.partLo (l + 3) s v.val
        have hgb := hgap u v huv
        have hau_le_av : au ≤ av := FerroThermalPressureLimits.partLo_mono (l + 3) s huv.le
        have hz_eq : ((d u : ℕ) : ZMod (l + 3)) - ((d v : ℕ) : ZMod (l + 3)) =
            ((av - au : ℕ) : ZMod (l + 3)) := by
          dsimp only [d]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_sub hau_le_av]
          ring
        by_cases hle : d v ≤ d u
        · have hlhs : ((d u : ℕ) : ZMod (l + 3)) - ((d v : ℕ) : ZMod (l + 3)) =
              ((d u - d v : ℕ) : ZMod (l + 3)) := (Nat.cast_sub hle).symm
          rw [hlhs] at hz_eq
          have hv := congr_arg ZMod.val hz_eq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
        · have hlhs : ((d u : ℕ) : ZMod (l + 3)) - ((d v : ℕ) : ZMod (l + 3)) =
              ((l + 3 + d u - d v : ℕ) : ZMod (l + 3)) := by
            symm; rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
          rw [hlhs] at hz_eq
          have hv := congr_arg ZMod.val hz_eq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsep q1 q2 hlt hd1 hd2 hdiv
      · exact hsep q2 q1 hgt hd2 hd1 hdiv.symm
  rw [Finset.card_range] at hcard6
  omega

lemma blockPlus_site_overlap {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (x : X l) :
    (Finset.univ.filter fun Q : BIdx l s => x ∈ blockPlus l s Q).card ≤ 343 := by
  have hfilt : (Finset.univ.filter fun Q : BIdx l s => x ∈ blockPlus l s Q) =
      Finset.univ.filter fun Q : BIdx l s => ∀ i : Fin 3,
        (x i - (((FerroThermalPressureLimits.partLo (l + 3) s (Q i).val : ℕ) : ZMod (l + 3)) -
          ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold blockPlus pBox blockPlusBase blockCorner
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hc := card_filter_pi3 (α := Fin ((l + 3) / s)) (fun i q =>
    (x i - (((FerroThermalPressureLimits.partLo (l + 3) s q.val : ℕ) : ZMod (l + 3)) -
      ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s)
  rw [hfilt]
  have hcard : (Finset.univ.filter fun Q : BIdx l s => ∀ i : Fin 3,
        (x i - (((FerroThermalPressureLimits.partLo (l + 3) s (Q i).val : ℕ) : ZMod (l + 3)) -
          ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s).card =
      (Finset.univ.filter fun q : Fin ((l + 3) / s) =>
        (x 0 - (((FerroThermalPressureLimits.partLo (l + 3) s q.val : ℕ) : ZMod (l + 3)) -
          ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s).card *
      (Finset.univ.filter fun q : Fin ((l + 3) / s) =>
        (x 1 - (((FerroThermalPressureLimits.partLo (l + 3) s q.val : ℕ) : ZMod (l + 3)) -
          ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s).card *
      (Finset.univ.filter fun q : Fin ((l + 3) / s) =>
        (x 2 - (((FerroThermalPressureLimits.partLo (l + 3) s q.val : ℕ) : ZMod (l + 3)) -
          ((2 * s : ℕ) : ZMod (l + 3)))).val < 6 * s).card := by
    convert hc
  rw [hcard]
  have h0 := blockPlus_overlap_1D hs hsl (x 0)
  have h1 := blockPlus_overlap_1D hs hsl (x 1)
  have h2 := blockPlus_overlap_1D hs hsl (x 2)
  exact (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2).trans (by norm_num)

lemma blockPlusEdges_overlap {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (e : E l) :
    (Finset.univ.filter fun Q : BIdx l s => e ∈ blockPlusEdges l s Q).card ≤ 343 := by
  have hsub : (Finset.univ.filter fun Q : BIdx l s => e ∈ blockPlusEdges l s Q) ⊆
      Finset.univ.filter fun Q : BIdx l s => e.1 ∈ blockPlus l s Q := by
    intro Q hQ
    have hQ1 := (Finset.mem_filter.mp hQ).2
    have hQ2 := (Finset.mem_filter.mp hQ1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ2.1⟩
  exact (Finset.card_le_card hsub).trans (blockPlus_site_overlap hs hsl e.1)

noncomputable def tent1D (l s : ℕ) (c z : ZMod (l + 3)) : ℝ :=
  max 0 (1 - (dist1D l z c : ℝ) / (2 * (s : ℝ)))

noncomputable def wBlock (l s : ℕ) (Q : BIdx l s) (x : X l) : ℝ :=
  (∏ i : Fin 3, tent1D l s (blockCorner l s Q i) (x i)) / (8 * (s : ℝ) ^ 3)

lemma tent1D_nonneg (l s : ℕ) (c z : ZMod (l + 3)) : 0 ≤ tent1D l s c z :=
  le_max_left 0 _

lemma tent1D_le_one (l s : ℕ) (c z : ZMod (l + 3)) : tent1D l s c z ≤ 1 := by
  unfold tent1D
  refine max_le zero_le_one ?_
  have hnn : 0 ≤ (dist1D l z c : ℝ) / (2 * (s : ℝ)) := by positivity
  linarith

lemma sum_range_cast_real (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

lemma tent1D_sum_eq {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (c : ZMod (l + 3)) :
    ∑ z : ZMod (l + 3), tent1D l s c z = 2 * (s : ℝ) := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hshift : ∑ z : ZMod (l + 3), tent1D l s c z = ∑ z : ZMod (l + 3), tent1D l s 0 z := by
    refine Fintype.sum_equiv (Equiv.addRight (-c)) _ _ fun z => ?_
    have hd : dist1D l z c = dist1D l ((Equiv.addRight (-c)) z) 0 := by
      unfold dist1D
      have h1 : z - c = (Equiv.addRight (-c)) z - 0 := by change z - c = (z + -c) - 0; ring
      have h2 : c - z = 0 - (Equiv.addRight (-c)) z := by change c - z = 0 - (z + -c); ring
      rw [h1, h2]
    unfold tent1D
    rw [hd]
  rw [hshift]
  have hrange : ∑ z : ZMod (l + 3), tent1D l s 0 z =
      ∑ k ∈ Finset.range (l + 3), tent1D l s 0 (k : ZMod (l + 3)) := by
    let e : Fin (l + 3) ≃ ZMod (l + 3) :=
      { toFun := fun k => (k.val : ZMod (l + 3))
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    rw [← Fintype.sum_equiv e (fun k => tent1D l s 0 (k.val : ZMod (l + 3))) _ (fun _ => rfl),
      Fin.sum_univ_eq_sum_range (fun k => tent1D l s 0 (k : ZMod (l + 3)))]
  rw [hrange]
  set n := l + 3
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_val : ∀ k : ℕ, k < n →
      dist1D l (k : ZMod (l + 3)) 0 = if k = 0 then 0 else min k (n - k) := by
    intro k hk
    unfold dist1D
    rw [sub_zero, zero_sub, zmod_neg_val, ZMod.val_natCast_of_lt hk]
    split_ifs with h0
    · simp [h0]
    · rfl
  have hf_zero : tent1D l s 0 (0 : ZMod (l + 3)) = 1 := by
    unfold tent1D; rw [dist1D_self]; simp
  have hf_lo : ∀ k ∈ Finset.Ico 1 (2 * s),
      tent1D l s 0 (k : ZMod (l + 3)) = 1 - (k : ℝ) / (2 * (s : ℝ)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    unfold tent1D
    rw [hdist_val k (by omega), if_neg (by omega), min_eq_left (by omega)]
    apply max_eq_right
    have hk_le : (k : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (show k ≤ 2 * s by omega)
    have hdiv : (k : ℝ) / (2 * (s : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hk_le
    linarith
  have hf_mid : ∀ k ∈ Finset.Ico (2 * s) (n - 2 * s + 1),
      tent1D l s 0 (k : ZMod (l + 3)) = 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    unfold tent1D
    rw [hdist_val k (by omega), if_neg (by omega)]
    apply max_eq_left
    have hmin_nat : 2 * s ≤ min k (n - k) := Nat.le_min.mpr ⟨by omega, by omega⟩
    have hmin : 2 * (s : ℝ) ≤ ((min k (n - k) : ℕ) : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hmin_nat
      rw [Nat.cast_mul, Nat.cast_ofNat] at h; exact h
    have hdiv : 1 ≤ ((min k (n - k) : ℕ) : ℝ) / (2 * (s : ℝ)) :=
      (one_le_div (by positivity)).mpr hmin
    linarith
  have hf_hi : ∀ k ∈ Finset.Ico (n - 2 * s + 1) n,
      tent1D l s 0 (k : ZMod (l + 3)) = 1 - ((n - k : ℕ) : ℝ) / (2 * (s : ℝ)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    unfold tent1D
    rw [hdist_val k (by omega), if_neg (by omega), min_eq_right (by omega)]
    apply max_eq_right
    have hk_le : ((n - k : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr (show n - k ≤ 2 * s by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h; exact h
    have hdiv : ((n - k : ℕ) : ℝ) / (2 * (s : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hk_le
    linarith
  have hsplit : ∑ k ∈ Finset.range n, tent1D l s 0 (k : ZMod (l + 3)) =
      tent1D l s 0 (0 : ZMod (l + 3)) +
      (∑ k ∈ Finset.Ico 1 (2 * s), tent1D l s 0 (k : ZMod (l + 3))) +
      (∑ k ∈ Finset.Ico (2 * s) (n - 2 * s + 1), tent1D l s 0 (k : ZMod (l + 3))) +
      (∑ k ∈ Finset.Ico (n - 2 * s + 1) n, tent1D l s 0 (k : ZMod (l + 3))) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ n),
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2 * s) (by omega : 2 * s ≤ n),
      ← Finset.sum_Ico_consecutive _ (by omega : 2 * s ≤ n - 2 * s + 1) (by omega : n - 2 * s + 1 ≤ n)]
    have h01 : Finset.Ico 0 1 = {0} := by ext k; simp
    rw [h01, Finset.sum_singleton, Nat.cast_zero]
    ring
  rw [hsplit, hf_zero, Finset.sum_congr rfl hf_lo, Finset.sum_eq_zero hf_mid,
    Finset.sum_congr rfl hf_hi, add_zero]
  have hhi_eq : ∑ k ∈ Finset.Ico (n - 2 * s + 1) n, (1 - ((n - k : ℕ) : ℝ) / (2 * (s : ℝ))) =
      ∑ k ∈ Finset.Ico 1 (2 * s), (1 - (k : ℝ) / (2 * (s : ℝ))) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro k1 hk1 k2 hk2 h
      have h1 := Finset.mem_Ico.mp hk1
      have h2 := Finset.mem_Ico.mp hk2
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hhi_eq]
  have hsum_lo : ∑ k ∈ Finset.Ico 1 (2 * s), (1 - (k : ℝ) / (2 * (s : ℝ))) = (s : ℝ) - 1 / 2 := by
    have hfull : (1 : ℝ) + ∑ k ∈ Finset.Ico 1 (2 * s), (1 - (k : ℝ) / (2 * (s : ℝ))) =
        ∑ k ∈ Finset.range (2 * s), (1 - (k : ℝ) / (2 * (s : ℝ))) := by
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ 2 * s)]
      have h01 : Finset.Ico 0 1 = {0} := by ext k; simp
      rw [h01, Finset.sum_singleton]; simp
    have hcalc : ∑ k ∈ Finset.range (2 * s), (1 - (k : ℝ) / (2 * (s : ℝ))) = (s : ℝ) + 1 / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, sum_range_cast_real]
      push_cast
      field_simp [hs_pos.ne']
      ring
    linarith
  rw [hsum_lo]; ring

lemma wBlock_nonneg (l s : ℕ) (Q : BIdx l s) (x : X l) : 0 ≤ wBlock l s Q x := by
  unfold wBlock
  exact div_nonneg (Finset.prod_nonneg fun i _ => tent1D_nonneg l s _ _) (by positivity)

lemma wBlock_sum_one {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (Q : BIdx l s) :
    ∑ x : X l, wBlock l s Q x = 1 := by
  unfold wBlock
  rw [← Finset.sum_div]
  have hprod : ∑ x : X l, ∏ i : Fin 3, tent1D l s (blockCorner l s Q i) (x i) =
      ∏ i : Fin 3, ∑ z : ZMod (l + 3), tent1D l s (blockCorner l s Q i) z :=
    (Fintype.prod_sum (fun i z => tent1D l s (blockCorner l s Q i) z)).symm
  rw [hprod]
  have hval : ∏ i : Fin 3, ∑ z : ZMod (l + 3), tent1D l s (blockCorner l s Q i) z = 8 * (s : ℝ) ^ 3 := by
    rw [Fin.prod_univ_three, tent1D_sum_eq hs hsl, tent1D_sum_eq hs hsl, tent1D_sum_eq hs hsl]
    ring
  rw [hval]
  have hne : (8 * (s : ℝ) ^ 3) ≠ 0 := by positivity
  exact div_self hne

lemma wBlock_le {l s : ℕ} (hs : 1 ≤ s) (Q : BIdx l s) (x : X l) :
    wBlock l s Q x ≤ 1 / (8 * (s : ℝ) ^ 3) := by
  unfold wBlock
  have hprod : ∏ i : Fin 3, tent1D l s (blockCorner l s Q i) (x i) ≤ 1 := by
    rw [Fin.prod_univ_three]
    have h0 := tent1D_le_one l s (blockCorner l s Q 0) (x 0)
    have h1 := tent1D_le_one l s (blockCorner l s Q 1) (x 1)
    have h2 := tent1D_le_one l s (blockCorner l s Q 2) (x 2)
    have n0 := tent1D_nonneg l s (blockCorner l s Q 0) (x 0)
    have n1 := tent1D_nonneg l s (blockCorner l s Q 1) (x 1)
    have n2 := tent1D_nonneg l s (blockCorner l s Q 2) (x 2)
    exact mul_le_one₀ (mul_le_one₀ h0 n1 h1) n2 h2
  have hpos : (0 : ℝ) < 8 * (s : ℝ) ^ 3 := by
    have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact div_le_div_of_nonneg_right hprod hpos.le

lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rw [abs_le]
  have h1 := (abs_le.mp (le_refl |u - v|)).1
  have h2 := (abs_le.mp (le_refl |u - v|)).2
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · rw [max_eq_right hu, max_eq_right hv]; exact ⟨h1, h2⟩
  · rw [max_eq_right hu, max_eq_left (le_of_not_ge hv)]; constructor <;> linarith
  · rw [max_eq_left (le_of_not_ge hu), max_eq_right hv]; constructor <;> linarith
  · rw [max_eq_left (le_of_not_ge hu), max_eq_left (le_of_not_ge hv)]; constructor <;> linarith [abs_nonneg (u - v)]

lemma tent1D_grad_le {l s : ℕ} (hs : 1 ≤ s) (c a : ZMod (l + 3)) :
    |tent1D l s c (a + 1) - tent1D l s c a| ≤ 1 / (2 * (s : ℝ)) := by
  unfold tent1D
  have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by
    have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine (abs_max_zero_sub_le _ _).trans ?_
  have heq : (1 - (dist1D l (a + 1) c : ℝ) / (2 * (s : ℝ))) - (1 - (dist1D l a c : ℝ) / (2 * (s : ℝ))) =
      -((dist1D l (a + 1) c : ℝ) - (dist1D l a c : ℝ)) / (2 * (s : ℝ)) := by ring
  rw [heq, abs_div, abs_neg, abs_of_pos hs_pos]
  exact div_le_div_of_nonneg_right (dist1D_add_one_le l a c) hs_pos.le

lemma wBlock_grad_le {l s : ℕ} (hs : 1 ≤ s) (Q : BIdx l s) (e : E l) :
    |wBlock l s Q (tip e) - wBlock l s Q e.1| ≤ 1 / (16 * (s : ℝ) ^ 4) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (0 : ℝ) < 8 * (s : ℝ) ^ 3 := by positivity
  unfold wBlock
  rw [← sub_div, abs_div, abs_of_pos hden, Fin.prod_univ_three, Fin.prod_univ_three]
  have hnum : |tent1D l s (blockCorner l s Q 0) (tip e 0) *
      tent1D l s (blockCorner l s Q 1) (tip e 1) *
      tent1D l s (blockCorner l s Q 2) (tip e 2) -
      tent1D l s (blockCorner l s Q 0) (e.1 0) *
      tent1D l s (blockCorner l s Q 1) (e.1 1) *
      tent1D l s (blockCorner l s Q 2) (e.1 2)| ≤ 1 / (2 * (s : ℝ)) := by
    have ht0 := tent1D_le_one l s (blockCorner l s Q 0) (e.1 0)
    have ht1 := tent1D_le_one l s (blockCorner l s Q 1) (e.1 1)
    have ht2 := tent1D_le_one l s (blockCorner l s Q 2) (e.1 2)
    have hn0 := tent1D_nonneg l s (blockCorner l s Q 0) (e.1 0)
    have hn1 := tent1D_nonneg l s (blockCorner l s Q 1) (e.1 1)
    have hn2 := tent1D_nonneg l s (blockCorner l s Q 2) (e.1 2)
    rcases e with ⟨x, d⟩
    fin_cases d
    · have h0 : tip (x, (⟨0, by decide⟩ : Fin 3)) 0 = x 0 + 1 := by simp [tip]
      have h1 : tip (x, (⟨0, by decide⟩ : Fin 3)) 1 = x 1 := by simp [tip]
      have h2 : tip (x, (⟨0, by decide⟩ : Fin 3)) 2 = x 2 := by simp [tip]
      rw [h0, h1, h2,
        show tent1D l s (blockCorner l s Q 0) (x 0 + 1) * tent1D l s (blockCorner l s Q 1) (x 1) *
            tent1D l s (blockCorner l s Q 2) (x 2) -
          tent1D l s (blockCorner l s Q 0) (x 0) * tent1D l s (blockCorner l s Q 1) (x 1) *
            tent1D l s (blockCorner l s Q 2) (x 2) =
          (tent1D l s (blockCorner l s Q 0) (x 0 + 1) - tent1D l s (blockCorner l s Q 0) (x 0)) *
            (tent1D l s (blockCorner l s Q 1) (x 1) * tent1D l s (blockCorner l s Q 2) (x 2)) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg hn1 hn2)]
      calc _ ≤ (1 / (2 * (s : ℝ))) * 1 :=
            mul_le_mul (tent1D_grad_le hs _ _) (mul_le_one₀ ht1 hn2 ht2) (mul_nonneg hn1 hn2) (by positivity)
        _ = 1 / (2 * (s : ℝ)) := mul_one _
    · have h0 : tip (x, (⟨1, by decide⟩ : Fin 3)) 0 = x 0 := by simp [tip]
      have h1 : tip (x, (⟨1, by decide⟩ : Fin 3)) 1 = x 1 + 1 := by simp [tip]
      have h2 : tip (x, (⟨1, by decide⟩ : Fin 3)) 2 = x 2 := by simp [tip]
      rw [h0, h1, h2,
        show tent1D l s (blockCorner l s Q 0) (x 0) * tent1D l s (blockCorner l s Q 1) (x 1 + 1) *
            tent1D l s (blockCorner l s Q 2) (x 2) -
          tent1D l s (blockCorner l s Q 0) (x 0) * tent1D l s (blockCorner l s Q 1) (x 1) *
            tent1D l s (blockCorner l s Q 2) (x 2) =
          (tent1D l s (blockCorner l s Q 1) (x 1 + 1) - tent1D l s (blockCorner l s Q 1) (x 1)) *
            (tent1D l s (blockCorner l s Q 0) (x 0) * tent1D l s (blockCorner l s Q 2) (x 2)) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg hn0 hn2)]
      calc _ ≤ (1 / (2 * (s : ℝ))) * 1 :=
            mul_le_mul (tent1D_grad_le hs _ _) (mul_le_one₀ ht0 hn2 ht2) (mul_nonneg hn0 hn2) (by positivity)
        _ = 1 / (2 * (s : ℝ)) := mul_one _
    · have h0 : tip (x, (⟨2, by decide⟩ : Fin 3)) 0 = x 0 := by simp [tip]
      have h1 : tip (x, (⟨2, by decide⟩ : Fin 3)) 1 = x 1 := by simp [tip]
      have h2 : tip (x, (⟨2, by decide⟩ : Fin 3)) 2 = x 2 + 1 := by simp [tip]
      rw [h0, h1, h2,
        show tent1D l s (blockCorner l s Q 0) (x 0) * tent1D l s (blockCorner l s Q 1) (x 1) *
            tent1D l s (blockCorner l s Q 2) (x 2 + 1) -
          tent1D l s (blockCorner l s Q 0) (x 0) * tent1D l s (blockCorner l s Q 1) (x 1) *
            tent1D l s (blockCorner l s Q 2) (x 2) =
          (tent1D l s (blockCorner l s Q 2) (x 2 + 1) - tent1D l s (blockCorner l s Q 2) (x 2)) *
            (tent1D l s (blockCorner l s Q 0) (x 0) * tent1D l s (blockCorner l s Q 1) (x 1)) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg hn0 hn1)]
      calc _ ≤ (1 / (2 * (s : ℝ))) * 1 :=
            mul_le_mul (tent1D_grad_le hs _ _) (mul_le_one₀ ht0 hn1 ht1) (mul_nonneg hn0 hn1) (by positivity)
        _ = 1 / (2 * (s : ℝ)) := mul_one _
  calc _ ≤ (1 / (2 * (s : ℝ))) / (8 * (s : ℝ) ^ 3) := div_le_div_of_nonneg_right hnum hden.le
    _ = 1 / (16 * (s : ℝ) ^ 4) := by field_simp [hs_pos.ne']; ring

lemma wBlock_supp_blockPlus {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {Q : BIdx l s} {x : X l} (hne : wBlock l s Q x ≠ 0) :
    x ∈ blockPlus l s Q := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hprod_ne : ∏ i : Fin 3, tent1D l s (blockCorner l s Q i) (x i) ≠ 0 := by
    intro h0; apply hne; unfold wBlock; rw [h0, zero_div]
  unfold blockPlus pBox blockPlusBase
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  have hi_ne : tent1D l s (blockCorner l s Q i) (x i) ≠ 0 :=
    fun h0 => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hi_pos : 0 < 1 - (dist1D l (x i) (blockCorner l s Q i) : ℝ) / (2 * (s : ℝ)) := by
    by_contra hle
    push Not at hle
    exact hi_ne (max_eq_left hle)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_lt : dist1D l (x i) (blockCorner l s Q i) < 2 * s := by
    have h1 : (dist1D l (x i) (blockCorner l s Q i) : ℝ) < 2 * (s : ℝ) := by
      have := (div_lt_one (by positivity : (0 : ℝ) < 2 * (s : ℝ))).mp (by linarith)
      exact this
    exact_mod_cast h1
  set c := blockCorner l s Q i
  unfold dist1D at hdist_lt
  rcases min_lt_iff.mp hdist_lt with h1 | h2
  · have heq : x i - (c - ((2 * s : ℕ) : ZMod (l + 3))) =
        (((x i - c).val + 2 * s : ℕ) : ZMod (l + 3)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have heq : x i - (c - ((2 * s : ℕ) : ZMod (l + 3))) =
        ((2 * s - (c - x i).val : ℕ) : ZMod (l + 3)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; ring
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
    omega

lemma wBlock_site_overlap {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (x : X l) :
    (Finset.univ.filter fun Q : BIdx l s => wBlock l s Q x ≠ 0).card ≤ 343 := by
  have hsub : (Finset.univ.filter fun Q : BIdx l s => wBlock l s Q x ≠ 0) ⊆
      Finset.univ.filter fun Q : BIdx l s => x ∈ blockPlus l s Q := by
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    exact wBlock_supp_blockPlus hs hsl hQ
  exact (Finset.card_le_card hsub).trans (blockPlus_site_overlap hs hsl x)

lemma wBlock_edge_overlap {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (e : E l) :
    (Finset.univ.filter fun Q : BIdx l s =>
      wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0).card ≤ 686 := by
  have hunion : (Finset.univ.filter fun Q : BIdx l s =>
      wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0) =
      (Finset.univ.filter fun Q : BIdx l s => wBlock l s Q e.1 ≠ 0) ∪
      (Finset.univ.filter fun Q : BIdx l s => wBlock l s Q (tip e) ≠ 0) := by
    ext Q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hunion]
  have h1 := wBlock_site_overlap hs hsl e.1
  have h2 := wBlock_site_overlap hs hsl (tip e)
  have hu := Finset.card_union_le
    (Finset.univ.filter fun Q : BIdx l s => wBlock l s Q e.1 ≠ 0)
    (Finset.univ.filter fun Q : BIdx l s => wBlock l s Q (tip e) ≠ 0)
  omega

lemma qExpR_sum {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}
    (τ : Matrix n n ℂ) (s : Finset ι) (f : ι → Matrix n n ℂ) :
    qExpR τ (∑ i ∈ s, f i) = ∑ i ∈ s, qExpR τ (f i) := by
  unfold qExpR
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

lemma qExpR_smul_real {n : Type*} [Fintype n] [DecidableEq n]
    (τ A : Matrix n n ℂ) (c : ℝ) :
    qExpR τ ((c : ℂ) • A) = c * qExpR τ A := by
  unfold qExpR
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma qExpR_h_bond_nonneg {l : ℕ} {τ : Mat l} (hτ : IsDensity τ) (x y : X l) :
    0 ≤ qExpR τ (h_bond l x y) :=
  qExpR_nonneg_of_posSemidef hτ.psd (h_bond_psd l x y)

lemma qExpR_H_R_eq_sum {l : ℕ} (τ : Mat l) :
    qExpR τ (H_R l) = ∑ e : E l, qExpR τ (h_bond l e.1 (tip e)) := by
  unfold H_R
  exact qExpR_sum τ Finset.univ (fun e : E l => h_bond l e.1 (tip e))

lemma re_star_dotProduct_map_real {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re =
      dotProduct (fun i => (v i).re) (M.mulVec (fun i => (v i).re)) +
      dotProduct (fun i => (v i).im) (M.mulVec (fun i => (v i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply,
    Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

lemma qExpR_map_of_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    {τ : Matrix n n ℂ} (hτ : IsDensity τ)
    {A B : Matrix n n ℝ} (_hA : A.IsHermitian) (_hB : B.IsHermitian)
    (hquad : ∀ f : n → ℝ, dotProduct f (A.mulVec f) ≤ dotProduct f (B.mulVec f)) :
    qExpR τ (A.map Complex.ofReal) ≤ qExpR τ (B.map Complex.ofReal) := by
  change (qExp τ (A.map Complex.ofReal)).re ≤ (qExp τ (B.map Complex.ofReal)).re
  rw [qExp_eq_sum_eigs hτ.hermitian, qExp_eq_sum_eigs hτ.hermitian, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hτ.eigs_nonneg k)
  rw [inner_toEucCLM_eq, inner_toEucCLM_eq,
    re_star_dotProduct_map_real A, re_star_dotProduct_map_real B]
  have h1 := hquad (fun i => ((hτ.hermitian.eigenvectorBasis k).ofLp i).re)
  have h2 := hquad (fun i => ((hτ.hermitian.eigenvectorBasis k).ofLp i).im)
  linarith

lemma matrix_map_ofReal_smul {n : Type*} (c : ℝ) (M : Matrix n n ℝ) :
    (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]

lemma matrix_map_ofReal_sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ) :
    (∑ k ∈ s, f k).map Complex.ofReal = ∑ k ∈ s, (f k).map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]

lemma isHermitian_real_sum {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℝ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hf i hi).eq

lemma isHermitian_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

lemma pBox_mem_iff_boxSet (l : ℕ) (x0 : X l) (L : ℕ) (u : X l) :
    u + x0 ∈ pBox l x0 L ↔
      u ∈ FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L) := by
  unfold pBox FerroThermalTraceUniformBound.boxSet
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Pi.add_apply, add_sub_cancel_right, Nat.zero_le]

lemma pBoxEdges_mem_iff_boxEdges (l : ℕ) (x0 : X l) (L : ℕ) (e : E l) :
    (e.1 + x0, e.2) ∈ pBoxEdges l x0 L ↔
      e ∈ FerroThermalTraceUniformBound.boxEdges l (fun _ => 0) (fun _ => L) := by
  unfold pBoxEdges FerroThermalTraceUniformBound.boxEdges
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Pi.add_apply, add_sub_cancel_right]
  rw [pBox_mem_iff_boxSet]

lemma pBox_card_eq_boxSet (l : ℕ) (x0 : X l) (L : ℕ) :
    (pBox l x0 L).card = (FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L)).card := by
  refine (Finset.card_bij (fun u _ => u + x0) ?_ ?_ ?_).symm
  · intro u hu; exact (pBox_mem_iff_boxSet l x0 L u).mpr hu
  · intro u1 _ u2 _ h
    have h' := congr_arg (fun z : X l => z - x0) h
    simpa [add_sub_cancel_right] using h'
  · intro x hx
    refine ⟨x - x0, (pBox_mem_iff_boxSet l x0 L (x - x0)).mp ?_, sub_add_cancel x x0⟩
    rwa [sub_add_cancel]

lemma sum_pBox_eq_boxSet {β : Type*} [AddCommMonoid β] (l : ℕ) (x0 : X l) (L : ℕ)
    (F : X l → X l → β) :
    ∑ x ∈ pBox l x0 L, ∑ y ∈ pBox l x0 L, F x y =
      ∑ u ∈ FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L),
        ∑ v ∈ FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L),
          F (u + x0) (v + x0) := by
  refine (Finset.sum_bij (fun u _ => u + x0) ?_ ?_ ?_ ?_).symm
  · intro u hu; exact (pBox_mem_iff_boxSet l x0 L u).mpr hu
  · intro u1 _ u2 _ h
    have h' := congr_arg (fun z : X l => z - x0) h
    simpa [add_sub_cancel_right] using h'
  · intro x hx
    refine ⟨x - x0, (pBox_mem_iff_boxSet l x0 L (x - x0)).mp ?_, sub_add_cancel x x0⟩
    rwa [sub_add_cancel]
  · intro u _
    refine Finset.sum_bij (fun v _ => v + x0) ?_ ?_ ?_ ?_
    · intro v hv; exact (pBox_mem_iff_boxSet l x0 L v).mpr hv
    · intro v1 _ v2 _ h
      have h' := congr_arg (fun z : X l => z - x0) h
      simpa [add_sub_cancel_right] using h'
    · intro y hy
      refine ⟨y - x0, (pBox_mem_iff_boxSet l x0 L (y - x0)).mp ?_, sub_add_cancel y x0⟩
      rwa [sub_add_cancel]
    · intro _ _; rfl

lemma sum_pBoxEdges_eq_boxEdges {β : Type*} [AddCommMonoid β] (l : ℕ) (x0 : X l) (L : ℕ)
    (G : E l → β) :
    ∑ e ∈ pBoxEdges l x0 L, G e =
      ∑ e ∈ FerroThermalTraceUniformBound.boxEdges l (fun _ => 0) (fun _ => L),
        G (e.1 + x0, e.2) := by
  refine (Finset.sum_bij (fun e _ => (e.1 + x0, e.2)) ?_ ?_ ?_ ?_).symm
  · intro e he; exact (pBoxEdges_mem_iff_boxEdges l x0 L e).mpr he
  · intro e1 _ e2 _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (by have h1' := congr_arg (fun z : X l => z - x0) h1; simpa [add_sub_cancel_right] using h1') h2
  · intro e he
    refine ⟨(e.1 - x0, e.2), (pBoxEdges_mem_iff_boxEdges l x0 L (e.1 - x0, e.2)).mp ?_,
      Prod.ext (sub_add_cancel e.1 x0) rfl⟩
    rwa [sub_add_cancel]
  · intro _ _; rfl

theorem pBox_casimir_qExpR {l : ℕ} (x0 : X l) {L : ℕ} (_hL1 : 1 ≤ L) (hL : L ≤ l + 3)
    {τ : Mat l} (hτ : IsDensity τ) :
    (1 / 2 : ℝ) * ∑ x ∈ pBox l x0 L, ∑ y ∈ pBox l x0 L, qExpR τ (h_bond l x y) ≤
      6 * (L : ℝ) ^ 2 * ((pBox l x0 L).card : ℝ) *
        ∑ e ∈ pBoxEdges l x0 L, qExpR τ (h_bond l e.1 (tip e)) := by
  set A : Matrix (Cfg l) (Cfg l) ℝ :=
    (1 / 2 : ℝ) • ∑ x ∈ pBox l x0 L, ∑ y ∈ pBox l x0 L, FerroThermalTraceUniformBound.edgeH x y with hA_def
  set B : Matrix (Cfg l) (Cfg l) ℝ :=
    (6 * (L : ℝ) ^ 2 * ((pBox l x0 L).card : ℝ)) •
      ∑ e ∈ pBoxEdges l x0 L, FerroThermalTraceUniformBound.edgeH e.1 (tip e) with hB_def
  have hA_herm : A.IsHermitian := by
    rw [hA_def]
    exact isHermitian_real_smul _ (isHermitian_real_sum _ _ fun x _ =>
      isHermitian_real_sum _ _ fun y _ => FerroThermalTraceUniformBound.edgeH_isHermitian x y)
  have hB_herm : B.IsHermitian := by
    rw [hB_def]
    exact isHermitian_real_smul _ (isHermitian_real_sum _ _ fun e _ =>
      FerroThermalTraceUniformBound.edgeH_isHermitian e.1 (tip e))
  have hA_map : A.map Complex.ofReal =
      ((1 / 2 : ℝ) : ℂ) • ∑ x ∈ pBox l x0 L, ∑ y ∈ pBox l x0 L, h_bond l x y := by
    rw [hA_def, matrix_map_ofReal_smul, matrix_map_ofReal_sum]
    refine congrArg (((1 / 2 : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun x _ => ?_)
    rw [matrix_map_ofReal_sum]
    exact Finset.sum_congr rfl fun y _ => (h_bond_eq_map l x y).symm
  have hB_map : B.map Complex.ofReal =
      ((6 * (L : ℝ) ^ 2 * ((pBox l x0 L).card : ℝ) : ℝ) : ℂ) •
        ∑ e ∈ pBoxEdges l x0 L, h_bond l e.1 (tip e) := by
    rw [hB_def, matrix_map_ofReal_smul, matrix_map_ofReal_sum]
    refine congrArg (((6 * (L : ℝ) ^ 2 * ((pBox l x0 L).card : ℝ) : ℝ) : ℂ) • ·)
      (Finset.sum_congr rfl fun e _ => (h_bond_eq_map l e.1 (tip e)).symm)
  have hA_q : qExpR τ (A.map Complex.ofReal) =
      (1 / 2 : ℝ) * ∑ x ∈ pBox l x0 L, ∑ y ∈ pBox l x0 L, qExpR τ (h_bond l x y) := by
    rw [hA_map, qExpR_smul_real, qExpR_sum]
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun x _ => qExpR_sum τ _ _)
  have hB_q : qExpR τ (B.map Complex.ofReal) =
      6 * (L : ℝ) ^ 2 * ((pBox l x0 L).card : ℝ) *
        ∑ e ∈ pBoxEdges l x0 L, qExpR τ (h_bond l e.1 (tip e)) := by
    rw [hB_map, qExpR_smul_real, qExpR_sum]
  rw [← hA_q, ← hB_q]
  refine qExpR_map_of_quad_le hτ hA_herm hB_herm fun f => ?_
  let T : X l ≃ X l :=
    { toFun := fun u => u + x0
      invFun := fun x => x - x0
      left_inv := fun u => add_sub_cancel_right u x0
      right_inv := fun x => sub_add_cancel x x0 }
  let Φ : Cfg l ≃ Cfg l :=
    { toFun := fun η => η ∘ T.symm
      invFun := fun ζ => ζ ∘ T
      left_inv := fun η => by ext u; simp [Function.comp]
      right_inv := fun ζ => by ext x; simp [Function.comp] }
  let g : Cfg l → ℝ := fun η => f (Φ η)
  have hedge_trans : ∀ u v : X l,
      dotProduct f ((FerroThermalTraceUniformBound.edgeH (u + x0) (v + x0)).mulVec f) =
        dotProduct g ((FerroThermalTraceUniformBound.edgeH u v).mulVec g) := fun u v => by
    rw [FerroThermalTraceUniformBound.edgeH_quad_eq, FerroThermalTraceUniformBound.edgeH_quad_eq]
    refine congrArg ((1 / 4 : ℝ) * ·) ?_
    refine (Fintype.sum_equiv Φ _ _ fun η => ?_).symm
    have hcomp : Φ (η ∘ Equiv.swap u v) = (Φ η) ∘ Equiv.swap (u + x0) (v + x0) := by
      ext w
      change η (Equiv.swap u v (T.symm w)) = η (T.symm (Equiv.swap (T u) (T v) w))
      congr 1
      simp only [Equiv.swap_apply_def]
      by_cases h1 : w = T u
      · subst h1; simp
      · have h1' : T.symm w ≠ u := fun h => h1 (by rw [← h, Equiv.apply_symm_apply])
        by_cases h2 : w = T v
        · subst h2; simp [h1, h1']
        · have h2' : T.symm w ≠ v := fun h => h2 (by rw [← h, Equiv.apply_symm_apply])
          simp [h1, h1', h2, h2']
    dsimp only [g]
    rw [hcomp]
  have hLHS : dotProduct f (A.mulVec f) =
      (1 / 2 : ℝ) * ∑ u ∈ FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L),
        ∑ v ∈ FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L),
          dotProduct g ((FerroThermalTraceUniformBound.edgeH u v).mulVec g) := by
    rw [hA_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    have hinner : ∀ x ∈ pBox l x0 L,
        dotProduct f ((∑ y ∈ pBox l x0 L, FerroThermalTraceUniformBound.edgeH x y).mulVec f) =
          ∑ y ∈ pBox l x0 L, dotProduct f ((FerroThermalTraceUniformBound.edgeH x y).mulVec f) :=
      fun x _ => by rw [Matrix.sum_mulVec, dotProduct_sum]
    rw [Finset.sum_congr rfl hinner,
      sum_pBox_eq_boxSet l x0 L (fun x y => dotProduct f ((FerroThermalTraceUniformBound.edgeH x y).mulVec f))]
    exact congrArg ((1 / 2 : ℝ) * ·)
      (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hedge_trans u v)
  have hRHS : dotProduct f (B.mulVec f) =
      6 * (L : ℝ) ^ 2 * ((FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L)).card : ℝ) *
        ∑ e ∈ FerroThermalTraceUniformBound.boxEdges l (fun _ => 0) (fun _ => L),
          dotProduct g ((FerroThermalTraceUniformBound.edgeH e.1 (FerroThermalTraceUniformBound.ferroTip e)).mulVec g) := by
    rw [hB_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum,
      pBox_card_eq_boxSet l x0 L,
      sum_pBoxEdges_eq_boxEdges l x0 L
        (fun e => dotProduct f ((FerroThermalTraceUniformBound.edgeH e.1 (tip e)).mulVec f))]
    refine congrArg (6 * (L : ℝ) ^ 2 * ((FerroThermalTraceUniformBound.boxSet l (fun _ => 0) (fun _ => L)).card : ℝ) * ·)
      (Finset.sum_congr rfl fun e _ => ?_)
    have htip : tip (e.1 + x0, e.2) = tip e + x0 := by
      ext i; unfold tip; dsimp only [Pi.add_apply]; ring
    rw [htip, ← tip_eq_trace]
    exact hedge_trans e.1 (tip e)
  rw [hLHS, hRHS]
  exact FerroThermalTraceUniformBound.box_casimir_le (fun _ => hL) (Nat.cast_nonneg L)
    (fun _ => by simp) g

lemma sum_blockPlusEdges_le {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    (f : E l → ℝ) (hf : ∀ e : E l, 0 ≤ f e) :
    ∑ Q : BIdx l s, ∑ e ∈ blockPlusEdges l s Q, f e ≤ 343 * ∑ e : E l, f e := by
  have h1 : ∀ Q : BIdx l s, ∑ e ∈ blockPlusEdges l s Q, f e =
      ∑ e : E l, if e ∈ blockPlusEdges l s Q then f e else 0 := fun Q => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ Q : BIdx l s, ∑ e ∈ blockPlusEdges l s Q, f e
      = ∑ Q : BIdx l s, ∑ e : E l, if e ∈ blockPlusEdges l s Q then f e else 0 :=
        Finset.sum_congr rfl fun Q _ => h1 Q
    _ = ∑ e : E l, ∑ Q : BIdx l s, if e ∈ blockPlusEdges l s Q then f e else 0 := Finset.sum_comm
    _ = ∑ e : E l, ((Finset.univ.filter fun Q : BIdx l s => e ∈ blockPlusEdges l s Q).card : ℝ) * f e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e : E l, (343 : ℝ) * f e := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hcard : ((Finset.univ.filter fun Q : BIdx l s => e ∈ blockPlusEdges l s Q).card : ℝ) ≤ 343 := by
          exact_mod_cast blockPlusEdges_overlap hs hsl e
        exact mul_le_mul_of_nonneg_right hcard (hf e)
    _ = 343 * ∑ e : E l, f e := (Finset.mul_sum _ _ _).symm

theorem wBlock_pair_h_bond_le {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    (Q : BIdx l s) {τ : Mat l} (hτ : IsDensity τ) :
    ∑ x : X l, ∑ y : X l, wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y) ≤
      1458 / (s : ℝ) * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrestrict : ∑ x : X l, ∑ y : X l, wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y) =
      ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
        wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y) := by
    symm
    calc ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
          wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y)
        = ∑ x ∈ blockPlus l s Q, ∑ y : X l,
            wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          have hw0 : wBlock l s Q y = 0 := by
            by_contra hne; exact hy (wBlock_supp_blockPlus hs hsl hne)
          simp [hw0]
      _ = ∑ x : X l, ∑ y : X l, wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          have hw0 : wBlock l s Q x = 0 := by
            by_contra hne; exact hx (wBlock_supp_blockPlus hs hsl hne)
          simp [hw0]
  rw [hrestrict]
  have hpt : ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
      wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y) ≤
      (1 / (64 * (s : ℝ) ^ 6)) *
        ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hwx := wBlock_le hs Q x
    have hwy := wBlock_le hs Q y
    have hprod : wBlock l s Q x * wBlock l s Q y ≤ 1 / (64 * (s : ℝ) ^ 6) := by
      have hm := mul_le_mul hwx hwy (wBlock_nonneg l s Q y) (by positivity)
      exact hm.trans_eq (by field_simp [hs_pos.ne']; ring)
    exact mul_le_mul_of_nonneg_right hprod (qExpR_h_bond_nonneg hτ x y)
  have hcas := pBox_casimir_qExpR (blockPlusBase l s Q) (L := 6 * s) (by omega) (by omega) hτ
  have hcard : ((blockPlus l s Q).card : ℝ) = (6 * (s : ℝ)) ^ 3 := by
    unfold blockPlus
    rw [pBox_card _ (by omega)]
    push_cast; ring
  have hcas2 : ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) ≤
      93312 * (s : ℝ) ^ 5 * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := by
    change (1 / 2 : ℝ) * ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) ≤
      6 * ((6 * s : ℕ) : ℝ) ^ 2 * ((blockPlus l s Q).card : ℝ) *
        ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) at hcas
    rw [hcard] at hcas
    have hcoeff : 2 * (6 * ((6 * s : ℕ) : ℝ) ^ 2 * (6 * (s : ℝ)) ^ 3) = 93312 * (s : ℝ) ^ 5 := by
      push_cast; ring
    linarith [hcas, show 2 * (6 * ((6 * s : ℕ) : ℝ) ^ 2 * (6 * (s : ℝ)) ^ 3 *
        ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e))) =
      93312 * (s : ℝ) ^ 5 * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) by
      rw [← mul_assoc, hcoeff]]
  calc ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
        wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y)
      ≤ (1 / (64 * (s : ℝ) ^ 6)) *
          ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) := hpt
    _ ≤ (1 / (64 * (s : ℝ) ^ 6)) *
          (93312 * (s : ℝ) ^ 5 * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e))) :=
        mul_le_mul_of_nonneg_left hcas2 (by positivity)
    _ = 1458 / (s : ℝ) * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := by
        rw [← mul_assoc]
        exact congrArg (· * _) (by field_simp [hs_pos.ne']; ring)

theorem sum_block_wBlock_pair_h_bond_le {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {τ : Mat l} (hτ : IsDensity τ) :
    ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        (∑ x : X l, ∑ y : X l, wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y)) ≤
      4000752 * (s : ℝ) ^ 2 * qExpR τ (H_R l) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_le : ∀ Q : BIdx l s, ((block l s Q).card : ℝ) *
      (∑ x : X l, ∑ y : X l, wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y)) ≤
      (11664 * (s : ℝ) ^ 2) * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := fun Q => by
    have hcard : ((block l s Q).card : ℝ) ≤ 8 * (s : ℝ) ^ 3 := by
      have hnat : ((block l s Q).card : ℝ) ≤ (((2 * s) ^ 3 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (block_card_le (by omega) (by omega) Q)
      exact hnat.trans_eq (by push_cast; ring)
    have hsum_nn : 0 ≤ ∑ x : X l, ∑ y : X l,
        wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (wBlock_nonneg l s Q x) (wBlock_nonneg l s Q y))
          (qExpR_h_bond_nonneg hτ x y)
    calc ((block l s Q).card : ℝ) *
          (∑ x : X l, ∑ y : X l, wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y))
        ≤ (8 * (s : ℝ) ^ 3) *
          (1458 / (s : ℝ) * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e))) :=
          mul_le_mul hcard (wBlock_pair_h_bond_le hs hsl Q hτ) hsum_nn (by positivity)
      _ = (11664 * (s : ℝ) ^ 2) * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := by
          rw [← mul_assoc]
          exact congrArg (· * _) (by field_simp [hs_pos.ne']; ring)
  calc ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        (∑ x : X l, ∑ y : X l, wBlock l s Q x * wBlock l s Q y * qExpR τ (h_bond l x y))
      ≤ ∑ Q : BIdx l s, (11664 * (s : ℝ) ^ 2) *
          ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) :=
        Finset.sum_le_sum fun Q _ => hQ_le Q
    _ = (11664 * (s : ℝ) ^ 2) *
          ∑ Q : BIdx l s, ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (11664 * (s : ℝ) ^ 2) * (343 * ∑ e : E l, qExpR τ (h_bond l e.1 (tip e))) :=
        mul_le_mul_of_nonneg_left
          (sum_blockPlusEdges_le hs hsl _ fun e => qExpR_h_bond_nonneg hτ e.1 (tip e))
          (by positivity)
    _ = 4000752 * (s : ℝ) ^ 2 * qExpR τ (H_R l) := by
        rw [qExpR_H_R_eq_sum]; ring

theorem sum_blockPlus_pair_h_bond_le {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {τ : Mat l} (hτ : IsDensity τ) :
    ∑ Q : BIdx l s, ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
        wBlock l s Q x * qExpR τ (h_bond l x y) ≤
      4000752 * (s : ℝ) ^ 2 * qExpR τ (H_R l) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_le : ∀ Q : BIdx l s,
      ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
        wBlock l s Q x * qExpR τ (h_bond l x y) ≤
      (11664 * (s : ℝ) ^ 2) * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := fun Q => by
    have hpt : ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
        wBlock l s Q x * qExpR τ (h_bond l x y) ≤
        (1 / (8 * (s : ℝ) ^ 3)) *
          ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (wBlock_le hs Q x) (qExpR_h_bond_nonneg hτ x y)
    have hcas := pBox_casimir_qExpR (blockPlusBase l s Q) (L := 6 * s) (by omega) (by omega) hτ
    have hcard : ((blockPlus l s Q).card : ℝ) = (6 * (s : ℝ)) ^ 3 := by
      unfold blockPlus
      rw [pBox_card _ (by omega)]
      push_cast; ring
    have hcas2 : ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) ≤
        93312 * (s : ℝ) ^ 5 * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := by
      change (1 / 2 : ℝ) * ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) ≤
        6 * ((6 * s : ℕ) : ℝ) ^ 2 * ((blockPlus l s Q).card : ℝ) *
          ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) at hcas
      rw [hcard] at hcas
      have hcoeff : 2 * (6 * ((6 * s : ℕ) : ℝ) ^ 2 * (6 * (s : ℝ)) ^ 3) = 93312 * (s : ℝ) ^ 5 := by
        push_cast; ring
      linarith [hcas, show 2 * (6 * ((6 * s : ℕ) : ℝ) ^ 2 * (6 * (s : ℝ)) ^ 3 *
          ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e))) =
        93312 * (s : ℝ) ^ 5 * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) by
        rw [← mul_assoc, hcoeff]]
    calc ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
          wBlock l s Q x * qExpR τ (h_bond l x y)
        ≤ (1 / (8 * (s : ℝ) ^ 3)) *
            ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q, qExpR τ (h_bond l x y) := hpt
      _ ≤ (1 / (8 * (s : ℝ) ^ 3)) *
            (93312 * (s : ℝ) ^ 5 * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e))) :=
          mul_le_mul_of_nonneg_left hcas2 (by positivity)
      _ = (11664 * (s : ℝ) ^ 2) * ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) := by
          rw [← mul_assoc]
          exact congrArg (· * _) (by field_simp [hs_pos.ne']; ring)
  calc ∑ Q : BIdx l s, ∑ x ∈ blockPlus l s Q, ∑ y ∈ blockPlus l s Q,
        wBlock l s Q x * qExpR τ (h_bond l x y)
      ≤ ∑ Q : BIdx l s, (11664 * (s : ℝ) ^ 2) *
          ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) :=
        Finset.sum_le_sum fun Q _ => hQ_le Q
    _ = (11664 * (s : ℝ) ^ 2) *
          ∑ Q : BIdx l s, ∑ e ∈ blockPlusEdges l s Q, qExpR τ (h_bond l e.1 (tip e)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (11664 * (s : ℝ) ^ 2) * (343 * ∑ e : E l, qExpR τ (h_bond l e.1 (tip e))) :=
        mul_le_mul_of_nonneg_left
          (sum_blockPlusEdges_le hs hsl _ fun e => qExpR_h_bond_nonneg hτ e.1 (tip e))
          (by positivity)
    _ = 4000752 * (s : ℝ) ^ 2 * qExpR τ (H_R l) := by
        rw [qExpR_H_R_eq_sum]; ring

end BlockGeom

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
