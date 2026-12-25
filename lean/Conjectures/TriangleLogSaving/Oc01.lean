import Mathlib
import Conjectures.TriangleLogSaving.Oc01.Base
import Conjectures.TriangleLogSaving.Oc01.Inverse

namespace Oc01Proof
open Finset

-- Universal 3-row positive u solver over all 256 Venn patterns
def cond3 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (b3 || b7) && (b5 || b7) && (b6 || b7) &&
  (b1 || b5) && (b2 || b6) &&
  (b1 || b3) && (b4 || b6) &&
  (b2 || b3) && (b4 || b5) &&
  (b0 || b4) && (b0 || b2) && (b0 || b1)

def solve3 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → ℕ :=
  match b0, b1, b2, b3, b4, b5, b6, b7 with
  | false, true, true, false, true, false, false, true => ![0, 1, 1, 0, 1, 0, 0, 1]
  | false, true, true, false, true, false, true, true => ![0, 2, 1, 0, 1, 0, 1, 1]
  | false, true, true, false, true, true, false, true => ![0, 1, 2, 0, 1, 1, 0, 1]
  | false, true, true, false, true, true, true, true => ![0, 2, 2, 0, 1, 1, 1, 1]
  | false, true, true, true, true, false, false, true => ![0, 1, 1, 1, 2, 0, 0, 1]
  | false, true, true, true, true, false, true, true => ![0, 2, 1, 1, 2, 0, 1, 1]
  | false, true, true, true, true, true, false, true => ![0, 1, 2, 1, 2, 1, 0, 1]
  | false, true, true, true, true, true, true, false => ![0, 1, 1, 1, 1, 1, 1, 0]
  | false, true, true, true, true, true, true, true => ![0, 2, 2, 1, 2, 1, 1, 1]
  | true, false, false, true, false, true, true, false => ![1, 0, 0, 1, 0, 1, 1, 0]
  | true, false, false, true, false, true, true, true => ![2, 0, 0, 1, 0, 1, 1, 1]
  | true, false, false, true, true, true, true, false => ![1, 0, 0, 2, 1, 1, 1, 0]
  | true, false, false, true, true, true, true, true => ![2, 0, 0, 2, 1, 1, 1, 1]
  | true, false, true, true, false, true, true, false => ![1, 0, 1, 1, 0, 2, 1, 0]
  | true, false, true, true, false, true, true, true => ![2, 0, 1, 1, 0, 2, 1, 1]
  | true, false, true, true, true, true, false, true => ![1, 0, 1, 1, 1, 1, 0, 1]
  | true, false, true, true, true, true, true, false => ![1, 0, 1, 2, 1, 2, 1, 0]
  | true, false, true, true, true, true, true, true => ![2, 0, 1, 2, 1, 2, 1, 1]
  | true, true, false, true, false, true, true, false => ![1, 1, 0, 1, 0, 1, 2, 0]
  | true, true, false, true, false, true, true, true => ![2, 1, 0, 1, 0, 1, 2, 1]
  | true, true, false, true, true, false, true, true => ![1, 1, 0, 1, 1, 0, 1, 1]
  | true, true, false, true, true, true, true, false => ![1, 1, 0, 2, 1, 1, 2, 0]
  | true, true, false, true, true, true, true, true => ![2, 1, 0, 2, 1, 1, 2, 1]
  | true, true, true, false, false, true, true, true => ![1, 1, 1, 0, 0, 1, 1, 1]
  | true, true, true, false, true, false, false, true => ![1, 1, 1, 0, 1, 0, 0, 2]
  | true, true, true, false, true, false, true, true => ![1, 2, 1, 0, 1, 0, 1, 2]
  | true, true, true, false, true, true, false, true => ![1, 1, 2, 0, 1, 1, 0, 2]
  | true, true, true, false, true, true, true, true => ![1, 2, 2, 0, 1, 1, 1, 2]
  | true, true, true, true, false, true, true, false => ![1, 1, 1, 1, 0, 2, 2, 0]
  | true, true, true, true, false, true, true, true => ![2, 1, 1, 1, 0, 2, 2, 1]
  | true, true, true, true, true, false, false, true => ![1, 1, 1, 1, 2, 0, 0, 2]
  | true, true, true, true, true, false, true, true => ![1, 2, 1, 1, 2, 0, 1, 2]
  | true, true, true, true, true, true, false, true => ![1, 1, 2, 1, 2, 1, 0, 2]
  | true, true, true, true, true, true, true, false => ![1, 1, 1, 2, 1, 2, 2, 0]
  | true, true, true, true, true, true, true, true => ![1, 1, 1, 1, 1, 1, 1, 1]
  | _, _, _, _, _, _, _, _ => ![0, 0, 0, 0, 0, 0, 0, 0]

lemma solve3_ok : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    cond3 b0 b1 b2 b3 b4 b5 b6 b7 = true →
    let w := solve3 b0 b1 b2 b3 b4 b5 b6 b7
    (w 0 > 0 ↔ b0 = true) ∧ (w 1 > 0 ↔ b1 = true) ∧ (w 2 > 0 ↔ b2 = true) ∧ (w 3 > 0 ↔ b3 = true) ∧
    (w 4 > 0 ↔ b4 = true) ∧ (w 5 > 0 ↔ b5 = true) ∧ (w 6 > 0 ↔ b6 = true) ∧ (w 7 > 0 ↔ b7 = true) ∧
    (w 1 + w 3 + w 5 + w 7 = w 0 + w 2 + w 4 + w 6) ∧
    (w 2 + w 3 + w 6 + w 7 = w 0 + w 1 + w 4 + w 5) ∧
    (w 4 + w 5 + w 6 + w 7 = w 0 + w 1 + w 2 + w 3) := by decide

def vennIdx (R0 R1 R2 : Finset ℕ) (x : ℕ) : Fin 8 :=
  ⟨(if x ∈ R0 then 1 else 0) + (if x ∈ R1 then 2 else 0) + (if x ∈ R2 then 4 else 0), by
    split_ifs <;> omega⟩

lemma exists_pos_u_of_antichain3 {i j k : ℕ} (hi : i < 175) (hj : j < 175) (hk : k < 175)
    (hij : i < j) (hjk : j < k) (haij : adjB i j = true) (haik : adjB i k = true)
    (hajk : adjB j k = true) :
    ∃ u : ℕ → ℝ, (∀ x ∈ D, 0 < u x) ∧ lin (row i) u = 0 ∧ lin (row j) u = 0 ∧ lin (row k) u = 0 := by
  let R0 := row i; let R1 := row j; let R2 := row k
  let f : ℕ → Fin 8 := vennIdx R0 R1 R2
  let B : Fin 8 → Finset ℕ := fun b => D.filter fun x => f x = b
  let ne : Fin 8 → Bool := fun b => decide (B b).Nonempty
  have hmemB : ∀ x ∈ D, x ∈ B (f x) := fun x hx => Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hne_of : ∀ (x : ℕ), x ∈ D → ne (f x) = true := fun x hx =>
    decide_eq_true ⟨x, hmemB x hx⟩
  obtain ⟨⟨x01, hx01D, hx01a, hx01b⟩, ⟨x0n1, hx0n1D, hx0n1a, hx0n1b⟩, ⟨xn01, hxn01D, hxn01a, hxn01b⟩⟩ :=
    adjB_props hi hj haij
  obtain ⟨⟨x02, hx02D, hx02a, hx02b⟩, ⟨x0n2, hx0n2D, hx0n2a, hx0n2b⟩, ⟨xn02, hxn02D, hxn02a, hxn02b⟩⟩ :=
    adjB_props hi hk haik
  obtain ⟨⟨x12, hx12D, hx12a, hx12b⟩, ⟨x1n2, hx1n2D, hx1n2a, hx1n2b⟩, ⟨xn12, hxn12D, hxn12a, hxn12b⟩⟩ :=
    adjB_props hj hk hajk
  obtain ⟨xo01, hxo01D, hxo01a, hxo01b⟩ := exists_outside_union hi hj hij
  obtain ⟨xo02, hxo02D, hxo02a, hxo02b⟩ := exists_outside_union hi hk (lt_trans hij hjk)
  obtain ⟨xo12, hxo12D, hxo12a, hxo12b⟩ := exists_outside_union hj hk hjk
  have hcond : cond3 (ne 0) (ne 1) (ne 2) (ne 3) (ne 4) (ne 5) (ne 6) (ne 7) = true := by
    have h37 : ne 3 = true ∨ ne 7 = true := by
      have h := hne_of x01 hx01D
      by_cases hc : x01 ∈ R2
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx01a, hx01b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx01a, hx01b, hc]
    have h57 : ne 5 = true ∨ ne 7 = true := by
      have h := hne_of x02 hx02D
      by_cases hc : x02 ∈ R1
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx02a, hx02b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx02a, hx02b, hc]
    have h67 : ne 6 = true ∨ ne 7 = true := by
      have h := hne_of x12 hx12D
      by_cases hc : x12 ∈ R0
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx12a, hx12b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx12a, hx12b, hc]
    have h15 : ne 1 = true ∨ ne 5 = true := by
      have h := hne_of x0n1 hx0n1D
      by_cases hc : x0n1 ∈ R2
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx0n1a, hx0n1b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx0n1a, hx0n1b, hc]
    have h26 : ne 2 = true ∨ ne 6 = true := by
      have h := hne_of xn01 hxn01D
      by_cases hc : xn01 ∈ R2
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxn01a, hxn01b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxn01a, hxn01b, hc]
    have h13 : ne 1 = true ∨ ne 3 = true := by
      have h := hne_of x0n2 hx0n2D
      by_cases hc : x0n2 ∈ R1
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx0n2a, hx0n2b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx0n2a, hx0n2b, hc]
    have h46 : ne 4 = true ∨ ne 6 = true := by
      have h := hne_of xn02 hxn02D
      by_cases hc : xn02 ∈ R1
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxn02a, hxn02b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxn02a, hxn02b, hc]
    have h23 : ne 2 = true ∨ ne 3 = true := by
      have h := hne_of x1n2 hx1n2D
      by_cases hc : x1n2 ∈ R0
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx1n2a, hx1n2b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hx1n2a, hx1n2b, hc]
    have h45 : ne 4 = true ∨ ne 5 = true := by
      have h := hne_of xn12 hxn12D
      by_cases hc : xn12 ∈ R0
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxn12a, hxn12b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxn12a, hxn12b, hc]
    have h04 : ne 0 = true ∨ ne 4 = true := by
      have h := hne_of xo01 hxo01D
      by_cases hc : xo01 ∈ R2
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxo01a, hxo01b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxo01a, hxo01b, hc]
    have h02 : ne 0 = true ∨ ne 2 = true := by
      have h := hne_of xo02 hxo02D
      by_cases hc : xo02 ∈ R1
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxo02a, hxo02b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxo02a, hxo02b, hc]
    have h01 : ne 0 = true ∨ ne 1 = true := by
      have h := hne_of xo12 hxo12D
      by_cases hc : xo12 ∈ R0
      · right; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxo12a, hxo12b, hc]
      · left; convert h using 2; simp [f, vennIdx, R0, R1, R2, hxo12a, hxo12b, hc]
    unfold cond3
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h37, h57⟩, h67⟩, h15⟩, h26⟩, h13⟩, h46⟩, h23⟩, h45⟩, h04⟩, h02⟩, h01⟩
  have hsol := solve3_ok (ne 0) (ne 1) (ne 2) (ne 3) (ne 4) (ne 5) (ne 6) (ne 7) hcond
  let w : Fin 8 → ℕ := solve3 (ne 0) (ne 1) (ne 2) (ne 3) (ne 4) (ne 5) (ne 6) (ne 7)
  have hw_pos : ∀ b : Fin 8, w b > 0 ↔ ne b = true := by
    intro b; fin_cases b
    · exact hsol.1
    · exact hsol.2.1
    · exact hsol.2.2.1
    · exact hsol.2.2.2.1
    · exact hsol.2.2.2.2.1
    · exact hsol.2.2.2.2.2.1
    · exact hsol.2.2.2.2.2.2.1
    · exact hsol.2.2.2.2.2.2.2.1
  let u : ℕ → ℝ := fun x => (w (f x) : ℝ) / ((B (f x)).card : ℝ)
  have hu_pos : ∀ x ∈ D, 0 < u x := by
    intro x hx
    have hne : ne (f x) = true := hne_of x hx
    have hwp : 0 < w (f x) := (hw_pos (f x)).mpr hne
    have hcp : 0 < (B (f x)).card := Finset.card_pos.mpr ⟨x, hmemB x hx⟩
    exact div_pos (by exact_mod_cast hwp) (by exact_mod_cast hcp)
  have hsumB : ∀ b : Fin 8, ∑ x ∈ B b, u x = (w b : ℝ) := by
    intro b
    by_cases hne : (B b).Nonempty
    · have hc0 : ((B b).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
      have hcongr : ∑ x ∈ B b, u x = ∑ _x ∈ B b, ((w b : ℝ) / ((B b).card : ℝ)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hfx : f x = b := (Finset.mem_filter.mp hx).2
        simp only [u, hfx]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc0]
    · have hemp : B b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hnef : ne b ≠ true := by
        intro ht; exact hne (decide_eq_true_eq.mp ht)
      have hw0 : w b = 0 := by
        by_contra hpos
        exact hnef ((hw_pos b).mp (Nat.pos_of_ne_zero hpos))
      rw [hemp, Finset.sum_empty, hw0]; simp
  have hlin_fiber : ∀ (R : Finset ℕ) (pred : Fin 8 → Bool),
      (∀ x ∈ D, (x ∈ R ↔ pred (f x) = true)) →
      lin R u = ∑ b : Fin 8, if pred b = true then -(w b : ℝ) else (w b : ℝ) := by
    intro R pred hpred
    unfold lin
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ∑ x ∈ B b, (if x ∈ R then -u x else u x) = _
    by_cases hp : pred b = true
    · have hcongr : ∑ x ∈ B b, (if x ∈ R then -u x else u x) = ∑ x ∈ B b, -u x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxD := (Finset.mem_filter.mp hx).1
        have hfx := (Finset.mem_filter.mp hx).2
        have hxR : x ∈ R := (hpred x hxD).mpr (by rw [hfx]; exact hp)
        simp only [hxR, ↓reduceIte]
      rw [hcongr, Finset.sum_neg_distrib, hsumB b]
      simp only [hp, ↓reduceIte]
    · have hcongr : ∑ x ∈ B b, (if x ∈ R then -u x else u x) = ∑ x ∈ B b, u x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxD := (Finset.mem_filter.mp hx).1
        have hfx := (Finset.mem_filter.mp hx).2
        have hxR : x ∉ R := fun h => hp (by rw [← hfx]; exact (hpred x hxD).mp h)
        simp only [hxR, ↓reduceIte]
      rw [hcongr, hsumB b]
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
  let b0p : Fin 8 → Bool := ![false, true, false, true, false, true, false, true]
  let b1p : Fin 8 → Bool := ![false, false, true, true, false, false, true, true]
  let b2p : Fin 8 → Bool := ![false, false, false, false, true, true, true, true]
  refine ⟨u, hu_pos, ?_, ?_, ?_⟩
  · rw [hlin_fiber R0 b0p (fun x _ => by
      dsimp only [f, vennIdx, b0p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [Fin.sum_univ_eight]
    have hs : ((w 1 + w 3 + w 5 + w 7 : ℕ) : ℝ) = ((w 0 + w 2 + w 4 + w 6 : ℕ) : ℝ) := by
      exact_mod_cast hsol.2.2.2.2.2.2.2.2.1
    push_cast at hs
    dsimp only [b0p]; simp; linarith
  · rw [hlin_fiber R1 b1p (fun x _ => by
      dsimp only [f, vennIdx, b1p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [Fin.sum_univ_eight]
    have hs : ((w 2 + w 3 + w 6 + w 7 : ℕ) : ℝ) = ((w 0 + w 1 + w 4 + w 5 : ℕ) : ℝ) := by
      exact_mod_cast hsol.2.2.2.2.2.2.2.2.2.1
    push_cast at hs
    dsimp only [b1p]; simp; linarith
  · rw [hlin_fiber R2 b2p (fun x _ => by
      dsimp only [f, vennIdx, b2p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [Fin.sum_univ_eight]
    have hs : ((w 4 + w 5 + w 6 + w 7 : ℕ) : ℝ) = ((w 0 + w 1 + w 2 + w 3 : ℕ) : ℝ) := by
      exact_mod_cast hsol.2.2.2.2.2.2.2.2.2.2
    push_cast at hs
    dsimp only [b2p]; simp; linarith

-- Check all 79 witnesses via decide +kernel
def checkDepWit (w : DepWit) : Bool :=
  decide (w.i < w.j ∧ w.j < w.k ∧ w.k < 175) &&
  adjB w.i w.j && adjB w.i w.k && adjB w.j w.k &&
  w.yi != 0 && w.yj != 0 && w.yk != 0 &&
  (List.range 4).all fun r => Kval r w.i * w.yi + Kval r w.j * w.yj + Kval r w.k * w.yk == 0

set_option maxHeartbeats 80000000 in
lemma depWits_ok : depWits.all checkDepWit = true := by decide +kernel

lemma depTriples_nodup : depTriples.Nodup := by decide +kernel
lemma depTriples_len : depTriples.length = 79 := by decide +kernel

def mkTriple (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}
def F_set : Finset (Finset ℕ) := (depTriples.map mkTriple).toFinset

lemma mem_F_of_pair {w v : ℕ → ℝ} (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ D, 0 < v x)
    (hagree : ∀ i ∈ I, (lin (row i) w) ^ 2 = (lin (row i) v) ^ 2)
    (hne : ¬ ∀ x ∈ D, w x = v x) :
    (I.filter fun i => lin (row i) w ≠ lin (row i) v) ∈ F_set := by
  let d : ℕ → ℝ := fun x => w x - v x
  let y : ℕ → ℝ := fun i => lin (row i) d
  let F : Finset ℕ := I.filter fun i => lin (row i) w ≠ lin (row i) v
  have hF_sub : ∀ i ∈ F, i < 175 := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hF_y : ∀ i ∈ F, y i ≠ 0 := by
    intro i hi hy0
    have hne_i := (Finset.mem_filter.mp hi).2
    apply hne_i
    change lin (row i) (fun x => w x - v x) = 0 at hy0
    rw [lin_sub] at hy0; linarith
  have hF_flip : ∀ i ∈ F, lin (row i) w = -lin (row i) v := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hagree i hmem.1) with heq | hneg
    · exact absurd heq hmem.2
    · exact hneg
  have hF_adj : ∀ i ∈ F, ∀ j ∈ F, i < j → adjB i j = true := fun i hi j hj hij =>
    flip_adj hw hv (hF_sub i hi) (hF_sub j hj) hij (hF_flip i hi) (hF_flip j hj)
  have hsumF : ∀ r < 4, ∑ i ∈ F, (Kval r i : ℝ) * y i = 0 := by
    intro r hr
    rw [← K_annihilate d hr]
    refine Finset.sum_subset (Finset.filter_subset _ I) fun i hiI hiF => ?_
    have heq : lin (row i) w = lin (row i) v := by
      by_contra hne_i; exact hiF (Finset.mem_filter.mpr ⟨hiI, hne_i⟩)
    change (Kval r i : ℝ) * lin (row i) (fun x => w x - v x) = 0
    rw [lin_sub, heq, sub_self, mul_zero]
  let L := F.sort (· ≤ ·)
  have hnodup : L.Nodup := F.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := F.pairwise_sort (· ≤ ·)
  have hlt : L.Pairwise (· < ·) := by
    have aux : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
      intro l hs hn
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a t ih =>
        rw [List.pairwise_cons] at hs ⊢
        rw [List.nodup_cons] at hn
        refine ⟨fun b hb => lt_of_le_of_ne (hs.1 b hb) ?_, ih hs.2 hn.2⟩
        intro hab; subst hab; exact hn.1 hb
    exact aux L hsorted hnodup
  have hmemL : ∀ x, x ∈ L ↔ x ∈ F := fun x => F.mem_sort (· ≤ ·)
  have hsumL : ∀ r < 4, (L.map fun i => (Kval r i : ℝ) * y i).sum = 0 := by
    intro r hr
    have hset : L.toFinset = F := by ext x; simp [hmemL]
    rw [← hsumF r hr, ← hset, List.sum_toFinset _ hnodup]
  cases hL : L with
  | nil =>
    exfalso; apply hne
    have hzero : ∀ i ∈ I, lin (row i) d = 0 := by
      intro i hi
      by_contra hne_i
      have hne_wv : lin (row i) w ≠ lin (row i) v := by
        intro heq; apply hne_i; change lin (row i) (fun x => w x - v x) = 0
        rw [lin_sub, heq, sub_self]
      have hm : i ∈ F := Finset.mem_filter.mpr ⟨hi, hne_wv⟩
      have := (hmemL i).mpr hm
      rw [hL] at this; simp at this
    intro x hx; exact sub_eq_zero.mp (from_zero d hzero x hx)
  | cons i t1 =>
    have hiF : i ∈ F := (hmemL i).mp (by rw [hL]; simp)
    have hi : i < 175 := hF_sub i hiF
    have hyi : y i ≠ 0 := hF_y i hiF
    cases t1 with
    | nil =>
      obtain ⟨r0, hr0, hdet⟩ := clique_indep1 hi
      have hs := hsumL r0 hr0
      rw [hL] at hs; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
      exact False.elim (hyi (lin_indep1 hdet hs))
    | cons j t2 =>
      have hjF : j ∈ F := (hmemL j).mp (by rw [hL]; simp)
      have hj : j < 175 := hF_sub j hjF
      rw [hL] at hlt
      have hij : i < j := (List.pairwise_cons.mp hlt).1 j (by simp)
      have haij : adjB i j = true := hF_adj i hiF j hjF hij
      cases t2 with
      | nil =>
        obtain ⟨r0, r1, hr0, hr1, hdet⟩ := clique_indep2 hi hj hij haij
        have hs0 := hsumL r0 hr0; have hs1 := hsumL r1 hr1
        rw [hL] at hs0 hs1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs0 hs1
        exact False.elim (hyi (lin_indep2 hdet hs0 hs1))
      | cons k t3 =>
        have hkF : k ∈ F := (hmemL k).mp (by rw [hL]; simp)
        have hk : k < 175 := hF_sub k hkF
        have hlt2 := (List.pairwise_cons.mp hlt).2
        have hik : i < k := (List.pairwise_cons.mp hlt).1 k (by simp)
        have hjk : j < k := (List.pairwise_cons.mp hlt2).1 k (by simp)
        have haik := hF_adj i hiF k hkF hik
        have hajk := hF_adj j hjF k hkF hjk
        cases t3 with
        | nil =>
          rcases clique_check3 hi hj hk hij hjk haij haik hajk with ⟨r0, r1, r2, hr0, hr1, hr2, hdet⟩ | hdep
          · have hs0 := hsumL r0 hr0; have hs1 := hsumL r1 hr1; have hs2 := hsumL r2 hr2
            rw [hL] at hs0 hs1 hs2
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at hs0 hs1 hs2
            exact False.elim (hyi (lin_indep3 hdet hs0 hs1 hs2))
          · have hFeq : F = mkTriple (i, j, k) := by
              ext x
              rw [← hmemL, hL]
              simp [mkTriple]
            change F ∈ F_set
            rw [hFeq]
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, j, k), hdep, rfl⟩)
        | cons l _ =>
          have hlF : l ∈ F := (hmemL l).mp (by rw [hL]; simp)
          have hl : l < 175 := hF_sub l hlF
          have hlt3 := (List.pairwise_cons.mp hlt2).2
          have hil : i < l := (List.pairwise_cons.mp hlt).1 l (by simp)
          have hjl : j < l := (List.pairwise_cons.mp hlt2).1 l (by simp)
          have hkl : k < l := (List.pairwise_cons.mp hlt3).1 l (by simp)
          exact False.elim (no_clique4 hi hj hk hl hij hjk hkl
            haij haik (hF_adj i hiF l hlF hil) hajk (hF_adj j hjF l hlF hjl) (hF_adj k hkF l hlF hkl))

lemma pair_of_mem_F {G : Finset ℕ} (hG : G ∈ F_set) :
    ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ i ∈ I, (lin (row i) w) ^ 2 = (lin (row i) v) ^ 2) ∧
      (¬ ∀ x ∈ D, w x = v x) ∧
      (I.filter fun i => lin (row i) w ≠ lin (row i) v) = G := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hG)
  obtain ⟨wit, hwit, hteq⟩ := List.mem_map.mp ht
  have hchk := List.all_eq_true.mp depWits_ok wit hwit
  unfold checkDepWit at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hij, hjk, hk⟩, haij⟩, haik⟩, hajk⟩, hyi⟩, hyj⟩, hyk⟩, hker⟩
  have hi : wit.i < 175 := by omega
  have hj : wit.j < 175 := by omega
  let y : Fin 175 → ℝ := fun r =>
    if r.val = wit.i then (wit.yi : ℝ)
    else if r.val = wit.j then (wit.yj : ℝ)
    else if r.val = wit.k then (wit.yk : ℝ)
    else 0
  have hy_ker : ∀ r < 4, ∑ m : Fin 175, (Kval r m.val : ℝ) * y m = 0 := by
    intro r hr
    let S : Finset (Fin 175) := {⟨wit.i, hi⟩, ⟨wit.j, hj⟩, ⟨wit.k, hk⟩}
    have hsub : ∑ m : Fin 175, (Kval r m.val : ℝ) * y m = ∑ m ∈ S, (Kval r m.val : ℝ) * y m := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun m _ hmS => ?_
      have hmi : m.val ≠ wit.i := fun h => hmS (by simp [S, Fin.ext_iff, h])
      have hmj : m.val ≠ wit.j := fun h => hmS (by simp [S, Fin.ext_iff, h])
      have hmk : m.val ≠ wit.k := fun h => hmS (by simp [S, Fin.ext_iff, h])
      simp [y, hmi, hmj, hmk]
    rw [hsub]
    have hij_ne : (⟨wit.i, hi⟩ : Fin 175) ≠ ⟨wit.j, hj⟩ := by simp [Fin.ext_iff]; omega
    have hik_ne : (⟨wit.i, hi⟩ : Fin 175) ≠ ⟨wit.k, hk⟩ := by simp [Fin.ext_iff]; omega
    have hjk_ne : (⟨wit.j, hj⟩ : Fin 175) ≠ ⟨wit.k, hk⟩ := by simp [Fin.ext_iff]; omega
    have hji_ne : wit.j ≠ wit.i := by omega
    have hki_ne : wit.k ≠ wit.i := by omega
    have hkj_ne : wit.k ≠ wit.j := by omega
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hij_ne, hik_ne,
      hjk_ne, or_self, not_false_eq_true, Finset.sum_singleton, y, ↓reduceIte, hji_ne, hki_ne, hkj_ne]
    have hkz : Kval r wit.i * wit.yi + Kval r wit.j * wit.yj + Kval r wit.k * wit.yk = 0 := hker r hr
    have hkr : (Kval r wit.i : ℝ) * (wit.yi : ℝ) + (Kval r wit.j : ℝ) * (wit.yj : ℝ) +
        (Kval r wit.k : ℝ) * (wit.yk : ℝ) = 0 := by exact_mod_cast hkz
    linarith
  obtain ⟨d, hd⟩ := exists_d_of_kerK y hy_ker
  obtain ⟨u, hu_pos, hui, huj, huk⟩ := exists_pos_u_of_antichain3 hi hj hk hij hjk haij haik hajk
  have hDne : D.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨xmin, hxminD, hxmin_le⟩ := Finset.exists_min_image D u hDne
  have humin : 0 < u xmin := hu_pos xmin hxminD
  obtain ⟨M_d, hMd_eq⟩ : ∃ M_d : ℝ, M_d = 1 + ∑ x ∈ D, |d x| := ⟨_, rfl⟩
  have hnn : 0 ≤ ∑ x ∈ D, |d x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMd_pos : 0 < M_d := by linarith
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = u xmin / (2 * M_d) := ⟨_, rfl⟩
  have hc_pos : 0 < c := by rw [hc_eq]; exact div_pos humin (by linarith)
  let w : ℕ → ℝ := fun x => u x + c * d x
  let v : ℕ → ℝ := fun x => u x - c * d x
  have hcd_lt : ∀ x ∈ D, |c * d x| < u x := by
    intro x hx
    have hdx_le : |d x| ≤ ∑ z ∈ D, |d z| :=
      Finset.single_le_sum (fun z _ => abs_nonneg (d z)) hx
    have hdx_lt : |d x| < M_d := by linarith
    rw [abs_mul, abs_of_pos hc_pos]
    have h1 : c * |d x| < c * M_d := mul_lt_mul_of_pos_left hdx_lt hc_pos
    have h2 : c * M_d = u xmin / 2 := by
      rw [hc_eq]; have hMd_ne : M_d ≠ 0 := hMd_pos.ne'; field_simp [hMd_ne]
    have h3 : u xmin ≤ u x := hxmin_le x hx
    linarith
  have hw_pos : ∀ x ∈ D, 0 < w x := fun x hx => by
    have := (abs_lt.mp (hcd_lt x hx)).1; dsimp only [w]; linarith
  have hv_pos : ∀ x ∈ D, 0 < v x := fun x hx => by
    have := (abs_lt.mp (hcd_lt x hx)).2; dsimp only [v]; linarith
  have hlin_w : ∀ r, lin (row r) w = lin (row r) u + c * lin (row r) d := fun r => by
    dsimp only [w]; rw [lin_add, lin_smul]
  have hlin_v : ∀ r, lin (row r) v = lin (row r) u - c * lin (row r) d := fun r => by
    dsimp only [v]; rw [lin_sub, lin_smul]
  have hagree : ∀ r ∈ I, (lin (row r) w) ^ 2 = (lin (row r) v) ^ 2 := by
    intro r hr
    have hr' : r < 175 := Finset.mem_range.mp hr
    have hdr := hd ⟨r, hr'⟩
    rw [hlin_w, hlin_v, hdr]
    dsimp only [y]
    by_cases h1 : r = wit.i
    · subst h1; simp only [↓reduceIte, hui]; ring
    · by_cases h2 : r = wit.j
      · subst h2; simp only [h1, ↓reduceIte, huj]; ring
      · by_cases h3 : r = wit.k
        · subst h3; simp only [h1, h2, ↓reduceIte, huk]; ring
        · simp only [h1, h2, h3, ↓reduceIte]; ring
  have hflip : (I.filter fun r => lin (row r) w ≠ lin (row r) v) = mkTriple t := by
    rw [← hteq]
    ext r
    simp only [Finset.mem_filter, I, Finset.mem_range, mkTriple, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hne⟩
      have hdr := hd ⟨r, hr⟩
      rw [hlin_w, hlin_v, hdr] at hne
      dsimp only [y] at hne
      by_cases h1 : r = wit.i
      · left; exact h1
      · by_cases h2 : r = wit.j
        · right; left; exact h2
        · by_cases h3 : r = wit.k
          · right; right; exact h3
          · exfalso; apply hne; simp [h1, h2, h3]
    · rintro (rfl | rfl | rfl)
      · refine ⟨hi, ?_⟩
        rw [hlin_w, hlin_v, hd ⟨wit.i, hi⟩]
        simp only [y, ↓reduceIte, hui]
        have hyiR : (wit.yi : ℝ) ≠ 0 := by exact_mod_cast hyi
        have hprod : c * (wit.yi : ℝ) ≠ 0 := mul_ne_zero hc_pos.ne' hyiR
        intro heq; apply hprod; linarith
      · refine ⟨hj, ?_⟩
        rw [hlin_w, hlin_v, hd ⟨wit.j, hj⟩]
        have hji : wit.j ≠ wit.i := by omega
        simp only [y, hji, ↓reduceIte, huj]
        have hyjR : (wit.yj : ℝ) ≠ 0 := by exact_mod_cast hyj
        have hprod : c * (wit.yj : ℝ) ≠ 0 := mul_ne_zero hc_pos.ne' hyjR
        intro heq; apply hprod; linarith
      · refine ⟨hk, ?_⟩
        rw [hlin_w, hlin_v, hd ⟨wit.k, hk⟩]
        have hki : wit.k ≠ wit.i := by omega
        have hkj : wit.k ≠ wit.j := by omega
        simp only [y, hki, hkj, ↓reduceIte, huk]
        have hykR : (wit.yk : ℝ) ≠ 0 := by exact_mod_cast hyk
        have hprod : c * (wit.yk : ℝ) ≠ 0 := mul_ne_zero hc_pos.ne' hykR
        intro heq; apply hprod; linarith
  have hne_wv : ¬ ∀ x ∈ D, w x = v x := by
    intro heq
    have hli : lin (row wit.i) w = lin (row wit.i) v := by
      unfold lin; refine Finset.sum_congr rfl fun x hx => ?_; rw [heq x hx]
    have hmem : wit.i ∈ I.filter (fun r => lin (row r) w ≠ lin (row r) v) := by
      rw [hflip, ← hteq]; simp [mkTriple]
    exact (Finset.mem_filter.mp hmem).2 hli
  exact ⟨w, v, hw_pos, hv_pos, hagree, hne_wv, hflip⟩

lemma mkTriple_inj {a b : ℕ × ℕ × ℕ} (ha : a.1 < a.2.1 ∧ a.2.1 < a.2.2)
    (hb : b.1 < b.2.1 ∧ b.2.1 < b.2.2) (heq : mkTriple a = mkTriple b) : a = b := by
  have ha1 : a.1 ∈ mkTriple b := by rw [← heq]; simp [mkTriple]
  have ha2 : a.2.1 ∈ mkTriple b := by rw [← heq]; simp [mkTriple]
  have ha3 : a.2.2 ∈ mkTriple b := by rw [← heq]; simp [mkTriple]
  have hb1 : b.1 ∈ mkTriple a := by rw [heq]; simp [mkTriple]
  have hb2 : b.2.1 ∈ mkTriple a := by rw [heq]; simp [mkTriple]
  have hb3 : b.2.2 ∈ mkTriple a := by rw [heq]; simp [mkTriple]
  simp only [mkTriple, Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 ha3 hb1 hb2 hb3
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  dsimp only at ha hb ha1 ha2 ha3 hb1 hb2 hb3
  have e1 : a1 = b1 := by omega
  have e3 : a3 = b3 := by omega
  have e2 : a2 = b2 := by omega
  simp [e1, e2, e3]

lemma depTriples_ord : depTriples.all (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 175)) = true := by
  decide +kernel

lemma F_set_card : F_set.card = 79 := by
  unfold F_set
  have hnd : (depTriples.map mkTriple).Nodup := by
    rw [List.nodup_map_iff_inj_on depTriples_nodup]
    intro a ha b hb heq
    have hoa := decide_eq_true_eq.mp (List.all_eq_true.mp depTriples_ord a ha)
    have hob := decide_eq_true_eq.mp (List.all_eq_true.mp depTriples_ord b hb)
    exact mkTriple_inj ⟨hoa.1, hoa.2.1⟩ ⟨hob.1, hob.2.1⟩ heq
  rw [List.toFinset_card_of_nodup hnd, List.length_map, depTriples_len]

lemma F_set_card3 : ∀ G ∈ F_set, G.card = 3 := by
  intro G hG
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hG)
  have ho := decide_eq_true_eq.mp (List.all_eq_true.mp depTriples_ord t ht)
  unfold mkTriple
  have h12 : t.1 ≠ t.2.1 := by omega
  have h13 : t.1 ≠ t.2.2 := by omega
  have h23 : t.2.1 ≠ t.2.2 := by omega
  simp [Finset.card_insert_of_notMem, h12, h13, h23]

def unsharedB (t : ℕ × ℕ × ℕ) : Bool := (rmask t.1 &&& rmask t.2.1 &&& rmask t.2.2) == 0

set_option maxHeartbeats 80000000 in
lemma unshared_filter_eq :
    depTriples.filter unsharedB = [(13, 24, 108), (106, 138, 160), (113, 144, 153), (119, 149, 151)] := by
  decide +kernel

lemma unsharedB_iff {t : ℕ × ℕ × ℕ} (ht : t.1 < 175 ∧ t.2.1 < 175 ∧ t.2.2 < 175) :
    unsharedB t = true ↔ ¬ ∃ x ∈ D, ∀ i ∈ mkTriple t, x ∈ row i := by
  unfold unsharedB
  rw [beq_iff_eq]
  constructor
  · rintro h0 ⟨x, hxD, hall⟩
    have hx : x < 171 := Finset.mem_range.mp hxD
    have h1 : x ∈ row t.1 := hall t.1 (by simp [mkTriple])
    have h2 : x ∈ row t.2.1 := hall t.2.1 (by simp [mkTriple])
    have h3 : x ∈ row t.2.2 := hall t.2.2 (by simp [mkTriple])
    have hb : (rmask t.1 &&& rmask t.2.1 &&& rmask t.2.2).testBit x = true := by
      rw [Nat.testBit_and, Nat.testBit_and, (testBit_rmask ht.1 hx).mpr h1,
        (testBit_rmask ht.2.1 hx).mpr h2, (testBit_rmask ht.2.2 hx).mpr h3]; rfl
    rw [h0] at hb; simp at hb
  · intro hno
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and, Nat.testBit_and, Nat.zero_testBit]
    by_cases hx : x < 171
    · cases h1 : (rmask t.1).testBit x <;> cases h2 : (rmask t.2.1).testBit x <;>
        cases h3 : (rmask t.2.2).testBit x <;> simp
      exfalso; apply hno
      refine ⟨x, Finset.mem_range.mpr hx, fun i hi => ?_⟩
      simp only [mkTriple, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact (testBit_rmask ht.1 hx).mp h1
      · exact (testBit_rmask ht.2.1 hx).mp h2
      · exact (testBit_rmask ht.2.2 hx).mp h3
    · rw [rmask_testBit_ge ht.1 (by omega)]; rfl

lemma F_set_unshared :
    (F_set.filter fun G => ¬ ∃ x ∈ D, ∀ i ∈ G, x ∈ row i) =
      {{13, 24, 108}, {106, 138, 160}, {113, 144, 153}, {119, 149, 151}} := by
  ext G
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hG, hno⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hG)
    have ho := decide_eq_true_eq.mp (List.all_eq_true.mp depTriples_ord t ht)
    have hu : unsharedB t = true := (unsharedB_iff ⟨by omega, by omega, ho.2.2⟩).mpr hno
    have hmem : t ∈ depTriples.filter unsharedB := List.mem_filter.mpr ⟨ht, hu⟩
    rw [unshared_filter_eq] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp [mkTriple]
  · rintro (rfl | rfl | rfl | rfl)
    · have hm : (13, 24, 108) ∈ depTriples.filter unsharedB := by rw [unshared_filter_eq]; simp
      have ⟨ht, hu⟩ := List.mem_filter.mp hm
      exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(13, 24, 108), ht, rfl⟩),
        (unsharedB_iff (by decide)).mp hu⟩
    · have hm : (106, 138, 160) ∈ depTriples.filter unsharedB := by rw [unshared_filter_eq]; simp
      have ⟨ht, hu⟩ := List.mem_filter.mp hm
      exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(106, 138, 160), ht, rfl⟩),
        (unsharedB_iff (by decide)).mp hu⟩
    · have hm : (113, 144, 153) ∈ depTriples.filter unsharedB := by rw [unshared_filter_eq]; simp
      have ⟨ht, hu⟩ := List.mem_filter.mp hm
      exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(113, 144, 153), ht, rfl⟩),
        (unsharedB_iff (by decide)).mp hu⟩
    · have hm : (119, 149, 151) ∈ depTriples.filter unsharedB := by rw [unshared_filter_eq]; simp
      have ⟨ht, hu⟩ := List.mem_filter.mp hm
      exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(119, 149, 151), ht, rfl⟩),
        (unsharedB_iff (by decide)).mp hu⟩

end Oc01Proof

theorem Conjectures.TriangleLogSaving.Oc01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 45959180122458850824264489642639112495715737178210841147084406045072186493789106686546492742633422984881043557048435199002130415590474513310817495718879228397179341638765565844842007521320988819034294274157274548125756202080943301157050122987050221063712221033842417996115456241362747141886783119991195445041236496491502294114003272072590257859703287965751943041055267777788594452711193534156636598899060331327174785777703616733142435624525322175525396462909545804293087869970245163714067802642415812460836710638467373455121978209163703050724838465964452258063032091005582442640692992739220050546915615887364825373011460717026901312078947911378449313023559840919551361153783153449737348165361751195365295305091843037193853639440420650145612656033768832596903615853328811878309781447637184187575446453403661695032526039738660662136023908763178521578868437825809662457144429530762603162346669240312360570613936652433238831803124563764671547882369918228349704153269466204622897102080247503902713815346729379523137400088801844827080636468153120859224679409711405488078487108213313107908861627332689872256542693232297176077911412070803489482528644514349315558670461681309441587268687159543377689334810682765862028394944452992181608902368175445026121549243190327654979877064609583053456491599295954815265419786427431474547926297624149052111236012578421472004490174467927783831068326499371712329332440965821627618017553173211991174176633058800493918323846523209435014809214273424901167695021473222550230877500285508563079140347285517750612756042547315271851443473586851860568155738399850239927241044534200025987825809623719166395703252221526639326814858337943440105899497653327312982005581682198356729417510411422766757505282114997604737949635970991030872934718081600577184069352153246889925202166994691160693194007869219980809546776618736046515821624703791065385912768212140869582529946343430965372913911771223189275744788422504348145432660419505936315571557467818258406205935519430986653080387933343819942141963889629329017302861243203922877155976877435000168047097269952039260248064573198370329591607547695509319004507759348287562174164353400851232406519185281468305621477064378342334360093527299624053180579734164868480093842383455684347506907700409831259414413119705002162950203650111899151449884088735797350338619629328011153086101448948202243411278281934321442814419701145087828709623079917639259842177764122430798109703527067314635131915300198831073575834290467735605000
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let agree := fun w v : ℕ → ℝ => ∀ i ∈ I, (lin (row i) w)^2 = (lin (row i) v)^2
let pair := fun w v => pos w ∧ pos v ∧ agree w v ∧ ¬ eqD w v
let flip := fun w v : ℕ → ℝ => I.filter fun i => lin (row i) w ≠ lin (row i) v
let F := I.powerset.filter fun G => ∃ w v, pair w v ∧ flip w v = G
let shared := fun G : Finset ℕ => ∃ x ∈ D, ∀ i ∈ G, x ∈ row i
F.card = 79 ∧ (∀ G ∈ F, G.card = 3) ∧
  (F.filter fun G => ¬ shared G) =
    {{13,24,108},{106,138,160},{113,144,153},{119,149,151}})  := by
  extract_lets D I tape row lin eqD pos agree pair flip F shared
  have htape : tape = Oc01Proof.tape := rfl
  have hrow : ∀ i, row i = Oc01Proof.row i := fun i => by
    ext x; simp [row, Oc01Proof.row, D, Oc01Proof.D, htape]
  have hlin : ∀ (U : Finset ℕ) (w : ℕ → ℝ), lin U w = Oc01Proof.lin U w := fun U w => by
    unfold lin Oc01Proof.lin D Oc01Proof.D
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> rfl
  have hF_eq : F = Oc01Proof.F_set := by
    ext G
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨_, w, v, ⟨hw, hv, hagree, hne⟩, rfl⟩
      have hagree' : ∀ i ∈ Oc01Proof.I, (Oc01Proof.lin (Oc01Proof.row i) w) ^ 2 =
          (Oc01Proof.lin (Oc01Proof.row i) v) ^ 2 := fun i hi => by
        have h := hagree i hi; rwa [hlin, hlin, hrow] at h
      have hfl : flip w v = Oc01Proof.I.filter fun i =>
          Oc01Proof.lin (Oc01Proof.row i) w ≠ Oc01Proof.lin (Oc01Proof.row i) v := by
        ext i; simp only [flip, Finset.mem_filter, I, Oc01Proof.I, hlin, hrow]
      rw [hfl]
      exact Oc01Proof.mem_F_of_pair hw hv hagree' hne
    · intro hG
      obtain ⟨w, v, hw, hv, hagree, hne, hfl⟩ := Oc01Proof.pair_of_mem_F hG
      refine ⟨?_, w, v, ⟨hw, hv, fun i hi => ?_, hne⟩, ?_⟩
      · rw [← hfl]; exact Finset.filter_subset _ _
      · rw [hlin, hlin, hrow]; exact hagree i hi
      · rw [← hfl]; ext i; simp only [flip, Finset.mem_filter, I, Oc01Proof.I, hlin, hrow]
  rw [hF_eq]
  refine ⟨Oc01Proof.F_set_card, Oc01Proof.F_set_card3, ?_⟩
  ext G
  have hmem := (Finset.ext_iff.mp Oc01Proof.F_set_unshared) G
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  simp only [shared, D, Oc01Proof.D, hrow] at hmem ⊢
  rw [hmem]
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]
