import Mathlib
import Conjectures.TriangleLogSaving.Oc04.Base
import Conjectures.TriangleLogSaving.Oc04.Inverse

namespace Oc04Proof
open Finset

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
        exact False.elim (hyi (lin_indep2 hdet hs0 hs1).1)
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


-- Universal 2-point co-flip solver: Case A (all 3 rows contain a, none contain b)
def condA (b1 b2 b4 b3 b5 b6 : Bool) : Bool :=
  (b1 || b5) && (b1 || b3) && (b2 || b6) && (b2 || b3) && (b4 || b6) && (b4 || b5)

def solveA (b1 b2 b4 b3 b5 b6 : Bool) : Fin 6 → ℕ :=
  match b1, b2, b4, b3, b5, b6 with
  | false, false, false, true, true, true => ![0, 0, 0, 1, 1, 1]
  | false, false, true, true, true, true => ![0, 0, 1, 2, 1, 1]
  | false, true, false, true, true, true => ![0, 1, 0, 1, 2, 1]
  | false, true, true, true, true, false => ![0, 1, 1, 1, 1, 0]
  | false, true, true, true, true, true => ![0, 1, 1, 2, 2, 1]
  | true, false, false, true, true, true => ![1, 0, 0, 1, 1, 2]
  | true, false, true, true, false, true => ![1, 0, 1, 1, 0, 1]
  | true, false, true, true, true, true => ![1, 0, 1, 2, 1, 2]
  | true, true, false, false, true, true => ![1, 1, 0, 0, 1, 1]
  | true, true, false, true, true, true => ![1, 1, 0, 1, 2, 2]
  | true, true, true, false, false, false => ![1, 1, 1, 0, 0, 0]
  | true, true, true, false, false, true => ![2, 1, 1, 0, 0, 1]
  | true, true, true, false, true, false => ![1, 2, 1, 0, 1, 0]
  | true, true, true, false, true, true => ![2, 2, 1, 0, 1, 1]
  | true, true, true, true, false, false => ![1, 1, 2, 1, 0, 0]
  | true, true, true, true, false, true => ![2, 1, 2, 1, 0, 1]
  | true, true, true, true, true, false => ![1, 2, 2, 1, 1, 0]
  | true, true, true, true, true, true => ![1, 1, 1, 1, 1, 1]
  | _, _, _, _, _, _ => ![0, 0, 0, 0, 0, 0]

lemma solveA_ok : ∀ b1 b2 b4 b3 b5 b6 : Bool,
    condA b1 b2 b4 b3 b5 b6 = true →
    let w := solveA b1 b2 b4 b3 b5 b6
    (w 0 > 0 ↔ b1 = true) ∧ (w 1 > 0 ↔ b2 = true) ∧ (w 2 > 0 ↔ b4 = true) ∧
    (w 3 > 0 ↔ b3 = true) ∧ (w 4 > 0 ↔ b5 = true) ∧ (w 5 > 0 ↔ b6 = true) ∧
    (w 0 + w 3 + w 4 = w 1 + w 3 + w 5) ∧ (w 0 + w 3 + w 4 = w 2 + w 4 + w 5) := by decide

-- Case B (R0, R1 contain a and not b; R2 contains b and not a)
def condB (b1 b5 b7 b0 b2 b6 : Bool) : Bool :=
  (b1 || b5) && (b2 || b6) && (b5 || b7) && (b0 || b2) && (b0 || b1) && (b6 || b7)

def solveB (b1 b5 b7 b0 b2 b6 : Bool) : Fin 6 → ℕ :=
  match b1, b5, b7, b0, b2, b6 with
  | false, true, false, true, false, true => ![0, 1, 0, 1, 0, 1]
  | false, true, false, true, true, true => ![0, 2, 0, 1, 1, 1]
  | false, true, true, true, false, true => ![0, 1, 1, 2, 0, 1]
  | false, true, true, true, true, false => ![0, 1, 1, 1, 1, 0]
  | false, true, true, true, true, true => ![0, 2, 1, 2, 1, 1]
  | true, false, true, false, true, false => ![1, 0, 1, 0, 1, 0]
  | true, false, true, false, true, true => ![2, 0, 1, 0, 1, 1]
  | true, false, true, true, false, true => ![1, 0, 1, 1, 0, 1]
  | true, false, true, true, true, false => ![1, 0, 2, 1, 1, 0]
  | true, false, true, true, true, true => ![2, 0, 2, 1, 1, 1]
  | true, true, false, false, true, true => ![1, 1, 0, 0, 1, 1]
  | true, true, false, true, false, true => ![1, 1, 0, 1, 0, 2]
  | true, true, false, true, true, true => ![1, 2, 0, 1, 1, 2]
  | true, true, true, false, true, false => ![1, 1, 1, 0, 2, 0]
  | true, true, true, false, true, true => ![2, 1, 1, 0, 2, 1]
  | true, true, true, true, false, true => ![1, 1, 1, 2, 0, 2]
  | true, true, true, true, true, false => ![1, 1, 2, 1, 2, 0]
  | true, true, true, true, true, true => ![1, 1, 1, 1, 1, 1]
  | _, _, _, _, _, _ => ![0, 0, 0, 0, 0, 0]

lemma solveB_ok : ∀ b1 b5 b7 b0 b2 b6 : Bool,
    condB b1 b5 b7 b0 b2 b6 = true →
    let w := solveB b1 b5 b7 b0 b2 b6
    (w 0 > 0 ↔ b1 = true) ∧ (w 1 > 0 ↔ b5 = true) ∧ (w 2 > 0 ↔ b7 = true) ∧
    (w 3 > 0 ↔ b0 = true) ∧ (w 4 > 0 ↔ b2 = true) ∧ (w 5 > 0 ↔ b6 = true) ∧
    (w 0 + w 1 = w 4 + w 5) ∧ (w 1 + w 2 = w 3 + w 4) := by decide

lemma coflip_caseA {a b : ℕ} (haD : a ∈ D) (hbD : b ∈ D) (hab : a ≠ b)
    {R0 R1 R2 : Finset ℕ} (hR0 : R0 ⊆ D) (hR1 : R1 ⊆ D) (hR2 : R2 ⊆ D)
    (ha0 : a ∈ R0) (ha1 : a ∈ R1) (ha2 : a ∈ R2)
    (hb0 : b ∉ R0) (hb1 : b ∉ R1) (hb2 : b ∉ R2)
    (h01 : ∃ x ∈ D, x ∈ R0 ∧ x ∉ R1) (h02 : ∃ x ∈ D, x ∈ R0 ∧ x ∉ R2)
    (h10 : ∃ x ∈ D, x ∈ R1 ∧ x ∉ R0) (h12 : ∃ x ∈ D, x ∈ R1 ∧ x ∉ R2)
    (h20 : ∃ x ∈ D, x ∈ R2 ∧ x ∉ R0) (h21 : ∃ x ∈ D, x ∈ R2 ∧ x ∉ R1) :
    ∃ u : ℕ → ℝ, (∀ x ∈ D, 0 < u x) ∧ lin ({a, b} : Finset ℕ) u = 0 ∧
      lin R0 u = 0 ∧ lin R1 u = 0 ∧ lin R2 u = 0 := by
  let E : Finset ℕ := D \ {a, b}
  let f : ℕ → Fin 8 := vennIdx R0 R1 R2
  let B : Fin 8 → Finset ℕ := fun k => E.filter fun x => f x = k
  let ne : Fin 8 → Bool := fun k => decide (B k).Nonempty
  have hmemE : ∀ x ∈ D, x ≠ a → x ≠ b → x ∈ E := fun x hx hxa hxb =>
    Finset.mem_sdiff.mpr ⟨hx, by simp [hxa, hxb]⟩
  have hne_of : ∀ x ∈ E, ne (f x) = true := fun x hx =>
    decide_eq_true ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨x01, hx01D, hx01a, hx01b⟩ := h01
  obtain ⟨x02, hx02D, hx02a, hx02b⟩ := h02
  obtain ⟨x10, hx10D, hx10a, hx10b⟩ := h10
  obtain ⟨x12, hx12D, hx12a, hx12b⟩ := h12
  obtain ⟨x20, hx20D, hx20a, hx20b⟩ := h20
  obtain ⟨x21, hx21D, hx21a, hx21b⟩ := h21
  have h15 : ne 1 = true ∨ ne 5 = true := by
    have h := hne_of x01 (hmemE x01 hx01D (fun he => hx01b (he ▸ ha1)) (fun he => hb0 (he ▸ hx01a)))
    by_cases hc : x01 ∈ R2
    · right; convert h using 2; simp [f, vennIdx, hx01a, hx01b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx01a, hx01b, hc]
  have h13 : ne 1 = true ∨ ne 3 = true := by
    have h := hne_of x02 (hmemE x02 hx02D (fun he => hx02b (he ▸ ha2)) (fun he => hb0 (he ▸ hx02a)))
    by_cases hc : x02 ∈ R1
    · right; convert h using 2; simp [f, vennIdx, hx02a, hx02b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx02a, hx02b, hc]
  have h26 : ne 2 = true ∨ ne 6 = true := by
    have h := hne_of x10 (hmemE x10 hx10D (fun he => hx10b (he ▸ ha0)) (fun he => hb1 (he ▸ hx10a)))
    by_cases hc : x10 ∈ R2
    · right; convert h using 2; simp [f, vennIdx, hx10a, hx10b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx10a, hx10b, hc]
  have h23 : ne 2 = true ∨ ne 3 = true := by
    have h := hne_of x12 (hmemE x12 hx12D (fun he => hx12b (he ▸ ha2)) (fun he => hb1 (he ▸ hx12a)))
    by_cases hc : x12 ∈ R0
    · right; convert h using 2; simp [f, vennIdx, hx12a, hx12b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx12a, hx12b, hc]
  have h46 : ne 4 = true ∨ ne 6 = true := by
    have h := hne_of x20 (hmemE x20 hx20D (fun he => hx20b (he ▸ ha0)) (fun he => hb2 (he ▸ hx20a)))
    by_cases hc : x20 ∈ R1
    · right; convert h using 2; simp [f, vennIdx, hx20a, hx20b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx20a, hx20b, hc]
  have h45 : ne 4 = true ∨ ne 5 = true := by
    have h := hne_of x21 (hmemE x21 hx21D (fun he => hx21b (he ▸ ha1)) (fun he => hb2 (he ▸ hx21a)))
    by_cases hc : x21 ∈ R0
    · right; convert h using 2; simp [f, vennIdx, hx21a, hx21b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx21a, hx21b, hc]
  have hcond : condA (ne 1) (ne 2) (ne 4) (ne 3) (ne 5) (ne 6) = true := by
    unfold condA; simp only [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨h15, h13⟩, h26⟩, h23⟩, h46⟩, h45⟩
  have hsol := solveA_ok (ne 1) (ne 2) (ne 4) (ne 3) (ne 5) (ne 6) hcond
  let w6 := solveA (ne 1) (ne 2) (ne 4) (ne 3) (ne 5) (ne 6)
  let w : Fin 8 → ℕ := ![if ne 0 then 1 else 0, w6 0, w6 1, w6 3, w6 2, w6 4, w6 5, if ne 7 then 1 else 0]
  have hw_pos : ∀ k : Fin 8, w k > 0 ↔ ne k = true := by
    intro k; fin_cases k
    · dsimp only [w]; cases h : ne 0 <;> simp [h]
    · exact hsol.1
    · exact hsol.2.1
    · exact hsol.2.2.2.1
    · exact hsol.2.2.1
    · exact hsol.2.2.2.2.1
    · exact hsol.2.2.2.2.2.1
    · dsimp only [w]; cases h : ne 7 <;> simp [h]
  let s : ℝ := (w 1 : ℝ) + (w 3 : ℝ) + (w 5 : ℝ) + (w 7 : ℝ)
  let Etot : ℝ := (w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) + (w 3 : ℝ) + (w 4 : ℝ) + (w 5 : ℝ) + (w 6 : ℝ) + (w 7 : ℝ)
  have hs_pos : 0 < s := by
    rcases h15 with h1 | h5
    · have hp : 0 < (w 1 : ℝ) := by exact_mod_cast (hw_pos 1).mpr h1
      dsimp only [s]; positivity
    · have hp : 0 < (w 5 : ℝ) := by exact_mod_cast (hw_pos 5).mpr h5
      dsimp only [s]; positivity
  have hsa_pos : 0 < Etot - s := by
    have hdiff : Etot - s = (w 0 : ℝ) + (w 2 : ℝ) + (w 4 : ℝ) + (w 6 : ℝ) := by dsimp only [Etot, s]; ring
    rw [hdiff]
    rcases h26 with h2 | h6
    · have hp : 0 < (w 2 : ℝ) := by exact_mod_cast (hw_pos 2).mpr h2
      positivity
    · have hp : 0 < (w 6 : ℝ) := by exact_mod_cast (hw_pos 6).mpr h6
      positivity
  let u : ℕ → ℝ := fun x =>
    if x = a then Etot - s else if x = b then s else (w (f x) : ℝ) / ((B (f x)).card : ℝ)
  have hu_pos : ∀ x ∈ D, 0 < u x := by
    intro x hx
    dsimp only [u]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]; exact hsa_pos
    · by_cases hxb : x = b
      · subst hxb; simp only [Ne.symm hab, ↓reduceIte]; exact hs_pos
      · simp only [hxa, hxb, ↓reduceIte]
        have hxE : x ∈ E := hmemE x hx hxa hxb
        have hwp : 0 < w (f x) := (hw_pos (f x)).mpr (hne_of x hxE)
        have hcp : 0 < (B (f x)).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxE, rfl⟩⟩
        exact div_pos (by exact_mod_cast hwp) (by exact_mod_cast hcp)
  have hsumB : ∀ k : Fin 8, ∑ x ∈ B k, u x = (w k : ℝ) := by
    intro k
    by_cases hne : (B k).Nonempty
    · have hc0 : ((B k).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
      have hcongr : ∑ x ∈ B k, u x = ∑ _x ∈ B k, ((w k : ℝ) / ((B k).card : ℝ)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxE := (Finset.mem_filter.mp hx).1
        have hfx := (Finset.mem_filter.mp hx).2
        have hnot := (Finset.mem_sdiff.mp hxE).2
        have hxa : x ≠ a := fun h => hnot (by simp [h])
        have hxb : x ≠ b := fun h => hnot (by simp [h])
        simp only [u, hxa, hxb, ↓reduceIte, hfx]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc0]
    · have hemp : B k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hnef : ne k ≠ true := fun ht => hne (decide_eq_true_eq.mp ht)
      have hw0 : w k = 0 := by
        by_contra hpos; exact hnef ((hw_pos k).mp (Nat.pos_of_ne_zero hpos))
      rw [hemp, Finset.sum_empty, hw0]; simp
  have hsumE : ∑ x ∈ E, u x = Etot := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hcongr : (∑ k : Fin 8, ∑ x ∈ B k, u x) = ∑ k : Fin 8, (w k : ℝ) :=
      Finset.sum_congr rfl fun k _ => hsumB k
    rw [hcongr, Fin.sum_univ_eight]
  have hsumD : ∑ x ∈ D, u x = 2 * Etot := by
    have hsub : ({a, b} : Finset ℕ) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsplit : ∑ x ∈ D, u x = (∑ x ∈ E, u x) + ∑ x ∈ ({a, b} : Finset ℕ), u x := by
      rw [← Finset.sum_sdiff hsub]
    rw [hsplit, hsumE, Finset.sum_pair hab]
    have hua : u a = Etot - s := by simp [u]
    have hub : u b = s := by simp [u, Ne.symm hab]
    rw [hua, hub]; ring
  have hsum_ER : ∀ (R : Finset ℕ) (pred : Fin 8 → Bool),
      R ⊆ D → a ∈ R → b ∉ R →
      (∀ x ∈ E, (x ∈ R ↔ pred (f x) = true)) →
      ∑ x ∈ R, u x = (Etot - s) + ∑ k : Fin 8, if pred k = true then (w k : ℝ) else 0 := by
    intro R pred hRD haR hbR hpred
    have hER : R.erase a = E ∩ R := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_inter, E, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, hxR⟩
        exact ⟨⟨hRD hxR, fun h => by rcases h with rfl | rfl; exact hxa rfl; exact hbR hxR⟩, hxR⟩
      · rintro ⟨⟨_, hnot⟩, hxR⟩
        exact ⟨fun hxa => hnot (Or.inl hxa), hxR⟩
    have hua : u a = Etot - s := by simp [u]
    rw [← Finset.add_sum_erase R u haR, hER, hua]
    refine congrArg ((Etot - s) + ·) ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : pred k = true
    · have hEq : (E ∩ R).filter (fun x => f x = k) = B k := by
        ext x; simp only [Finset.mem_filter, Finset.mem_inter, B]
        exact ⟨fun ⟨⟨hxE, _⟩, hfx⟩ => ⟨hxE, hfx⟩,
          fun ⟨hxE, hfx⟩ => ⟨⟨hxE, (hpred x hxE).mpr (by rw [hfx]; exact hp)⟩, hfx⟩⟩
      rw [hEq, hsumB k]; simp only [hp, ↓reduceIte]
    · have hEq : (E ∩ R).filter (fun x => f x = k) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hxE, hxR⟩, hfx⟩
        exact hp (by rw [← hfx]; exact (hpred x hxE).mp hxR)
      rw [hEq, Finset.sum_empty]; simp only [hp, Bool.false_eq_true, ↓reduceIte]
  have heq01 : (w 1 : ℝ) + (w 3 : ℝ) + (w 5 : ℝ) = (w 2 : ℝ) + (w 3 : ℝ) + (w 6 : ℝ) := by
    have h := hsol.2.2.2.2.2.2.1; exact_mod_cast h
  have heq02 : (w 1 : ℝ) + (w 3 : ℝ) + (w 5 : ℝ) = (w 4 : ℝ) + (w 5 : ℝ) + (w 6 : ℝ) := by
    have h := hsol.2.2.2.2.2.2.2; exact_mod_cast h
  let b0p : Fin 8 → Bool := ![false, true, false, true, false, true, false, true]
  let b1p : Fin 8 → Bool := ![false, false, true, true, false, false, true, true]
  let b2p : Fin 8 → Bool := ![false, false, false, false, true, true, true, true]
  refine ⟨u, hu_pos, ?_, ?_, ?_, ?_⟩
  · have hUsub : ({a, b} : Finset ℕ) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [lin_eq_sub hUsub, hsumD, Finset.sum_pair hab]
    have hua : u a = Etot - s := by simp [u]
    have hub : u b = s := by simp [u, Ne.symm hab]
    rw [hua, hub]; ring
  · rw [lin_eq_sub hR0, hsumD, hsum_ER R0 b0p hR0 ha0 hb0 (fun x _ => by
      dsimp only [f, vennIdx, b0p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [Fin.sum_univ_eight]
    dsimp only [b0p]; simp; dsimp only [s]; linarith
  · rw [lin_eq_sub hR1, hsumD, hsum_ER R1 b1p hR1 ha1 hb1 (fun x _ => by
      dsimp only [f, vennIdx, b1p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [Fin.sum_univ_eight]
    dsimp only [b1p]; simp; dsimp only [s]; linarith
  · rw [lin_eq_sub hR2, hsumD, hsum_ER R2 b2p hR2 ha2 hb2 (fun x _ => by
      dsimp only [f, vennIdx, b2p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [Fin.sum_univ_eight]
    dsimp only [b2p]; simp; dsimp only [s]; linarith

lemma coflip_caseB {a b : ℕ} (haD : a ∈ D) (hbD : b ∈ D) (hab : a ≠ b)
    {R0 R1 R2 : Finset ℕ} (hR0 : R0 ⊆ D) (hR1 : R1 ⊆ D) (hR2 : R2 ⊆ D)
    (ha0 : a ∈ R0) (ha1 : a ∈ R1) (ha2 : a ∉ R2)
    (hb0 : b ∉ R0) (hb1 : b ∉ R1) (hb2 : b ∈ R2)
    (h01 : ∃ x ∈ D, x ∈ R0 ∧ x ∉ R1) (h10 : ∃ x ∈ D, x ∈ R1 ∧ x ∉ R0)
    (hi02 : ∃ x ∈ D, x ∈ R0 ∧ x ∈ R2) (ho02 : ∃ x ∈ D, x ∉ R0 ∧ x ∉ R2)
    (hi12 : ∃ x ∈ D, x ∈ R1 ∧ x ∈ R2) (ho12 : ∃ x ∈ D, x ∉ R1 ∧ x ∉ R2) :
    ∃ u : ℕ → ℝ, (∀ x ∈ D, 0 < u x) ∧ lin ({a, b} : Finset ℕ) u = 0 ∧
      lin R0 u = 0 ∧ lin R1 u = 0 ∧ lin R2 u = 0 := by
  let E : Finset ℕ := D \ {a, b}
  let f : ℕ → Fin 8 := vennIdx R0 R1 R2
  let B : Fin 8 → Finset ℕ := fun k => E.filter fun x => f x = k
  let ne : Fin 8 → Bool := fun k => decide (B k).Nonempty
  have hmemE : ∀ x ∈ D, x ≠ a → x ≠ b → x ∈ E := fun x hx hxa hxb =>
    Finset.mem_sdiff.mpr ⟨hx, by simp [hxa, hxb]⟩
  have hne_of : ∀ x ∈ E, ne (f x) = true := fun x hx =>
    decide_eq_true ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨x01, hx01D, hx01a, hx01b⟩ := h01
  obtain ⟨x10, hx10D, hx10a, hx10b⟩ := h10
  obtain ⟨xi02, hxi02D, hxi02a, hxi02b⟩ := hi02
  obtain ⟨xo02, hxo02D, hxo02a, hxo02b⟩ := ho02
  obtain ⟨xi12, hxi12D, hxi12a, hxi12b⟩ := hi12
  obtain ⟨xo12, hxo12D, hxo12a, hxo12b⟩ := ho12
  have h15 : ne 1 = true ∨ ne 5 = true := by
    have h := hne_of x01 (hmemE x01 hx01D (fun he => hx01b (he ▸ ha1)) (fun he => hb0 (he ▸ hx01a)))
    by_cases hc : x01 ∈ R2
    · right; convert h using 2; simp [f, vennIdx, hx01a, hx01b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx01a, hx01b, hc]
  have h26 : ne 2 = true ∨ ne 6 = true := by
    have h := hne_of x10 (hmemE x10 hx10D (fun he => hx10b (he ▸ ha0)) (fun he => hb1 (he ▸ hx10a)))
    by_cases hc : x10 ∈ R2
    · right; convert h using 2; simp [f, vennIdx, hx10a, hx10b, hc]
    · left; convert h using 2; simp [f, vennIdx, hx10a, hx10b, hc]
  have h57 : ne 5 = true ∨ ne 7 = true := by
    have h := hne_of xi02 (hmemE xi02 hxi02D (fun he => ha2 (he ▸ hxi02b)) (fun he => hb0 (he ▸ hxi02a)))
    by_cases hc : xi02 ∈ R1
    · right; convert h using 2; simp [f, vennIdx, hxi02a, hxi02b, hc]
    · left; convert h using 2; simp [f, vennIdx, hxi02a, hxi02b, hc]
  have h02 : ne 0 = true ∨ ne 2 = true := by
    have h := hne_of xo02 (hmemE xo02 hxo02D (fun he => hxo02a (he ▸ ha0)) (fun he => hxo02b (he ▸ hb2)))
    by_cases hc : xo02 ∈ R1
    · right; convert h using 2; simp [f, vennIdx, hxo02a, hxo02b, hc]
    · left; convert h using 2; simp [f, vennIdx, hxo02a, hxo02b, hc]
  have h67 : ne 6 = true ∨ ne 7 = true := by
    have h := hne_of xi12 (hmemE xi12 hxi12D (fun he => ha2 (he ▸ hxi12b)) (fun he => hb1 (he ▸ hxi12a)))
    by_cases hc : xi12 ∈ R0
    · right; convert h using 2; simp [f, vennIdx, hxi12a, hxi12b, hc]
    · left; convert h using 2; simp [f, vennIdx, hxi12a, hxi12b, hc]
  have h01' : ne 0 = true ∨ ne 1 = true := by
    have h := hne_of xo12 (hmemE xo12 hxo12D (fun he => hxo12a (he ▸ ha1)) (fun he => hxo12b (he ▸ hb2)))
    by_cases hc : xo12 ∈ R0
    · right; convert h using 2; simp [f, vennIdx, hxo12a, hxo12b, hc]
    · left; convert h using 2; simp [f, vennIdx, hxo12a, hxo12b, hc]
  have hcond : condB (ne 1) (ne 5) (ne 7) (ne 0) (ne 2) (ne 6) = true := by
    unfold condB; simp only [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨h15, h26⟩, h57⟩, h02⟩, h01'⟩, h67⟩
  have hsol := solveB_ok (ne 1) (ne 5) (ne 7) (ne 0) (ne 2) (ne 6) hcond
  let w6 := solveB (ne 1) (ne 5) (ne 7) (ne 0) (ne 2) (ne 6)
  let w : Fin 8 → ℕ := ![w6 3, w6 0, w6 4, if ne 3 then 1 else 0, if ne 4 then 1 else 0, w6 1, w6 5, w6 2]
  have hw_pos : ∀ k : Fin 8, w k > 0 ↔ ne k = true := by
    intro k; fin_cases k
    · exact hsol.2.2.2.1
    · exact hsol.1
    · exact hsol.2.2.2.2.1
    · dsimp only [w]; cases h : ne 3 <;> simp [h]
    · dsimp only [w]; cases h : ne 4 <;> simp [h]
    · exact hsol.2.1
    · exact hsol.2.2.2.2.2.1
    · exact hsol.2.2.1
  let sa : ℝ := (w 4 : ℝ) + (w 5 : ℝ) + (w 6 : ℝ) + (w 7 : ℝ)
  let sb : ℝ := (w 1 : ℝ) + (w 3 : ℝ) + (w 5 : ℝ) + (w 7 : ℝ)
  let Etot : ℝ := (w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) + (w 3 : ℝ) + (w 4 : ℝ) + (w 5 : ℝ) + (w 6 : ℝ) + (w 7 : ℝ)
  have hsa_pos : 0 < sa := by
    rcases h57 with h5 | h7
    · have hp : 0 < (w 5 : ℝ) := by exact_mod_cast (hw_pos 5).mpr h5
      dsimp only [sa]; positivity
    · have hp : 0 < (w 7 : ℝ) := by exact_mod_cast (hw_pos 7).mpr h7
      dsimp only [sa]; positivity
  have hsb_pos : 0 < sb := by
    rcases h57 with h5 | h7
    · have hp : 0 < (w 5 : ℝ) := by exact_mod_cast (hw_pos 5).mpr h5
      dsimp only [sb]; positivity
    · have hp : 0 < (w 7 : ℝ) := by exact_mod_cast (hw_pos 7).mpr h7
      dsimp only [sb]; positivity
  have heq1 : (w 1 : ℝ) + (w 5 : ℝ) = (w 2 : ℝ) + (w 6 : ℝ) := by
    have h := hsol.2.2.2.2.2.2.1; exact_mod_cast h
  have heq2 : (w 5 : ℝ) + (w 7 : ℝ) = (w 0 : ℝ) + (w 2 : ℝ) := by
    have h := hsol.2.2.2.2.2.2.2; exact_mod_cast h
  have hsum_ab : sa + sb = Etot := by dsimp only [sa, sb, Etot]; linarith
  let u : ℕ → ℝ := fun x =>
    if x = a then sa else if x = b then sb else (w (f x) : ℝ) / ((B (f x)).card : ℝ)
  have hu_pos : ∀ x ∈ D, 0 < u x := by
    intro x hx; dsimp only [u]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]; exact hsa_pos
    · by_cases hxb : x = b
      · subst hxb; simp only [Ne.symm hab, ↓reduceIte]; exact hsb_pos
      · simp only [hxa, hxb, ↓reduceIte]
        have hxE : x ∈ E := hmemE x hx hxa hxb
        have hwp : 0 < w (f x) := (hw_pos (f x)).mpr (hne_of x hxE)
        have hcp : 0 < (B (f x)).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxE, rfl⟩⟩
        exact div_pos (by exact_mod_cast hwp) (by exact_mod_cast hcp)
  have hsumB : ∀ k : Fin 8, ∑ x ∈ B k, u x = (w k : ℝ) := by
    intro k
    by_cases hne : (B k).Nonempty
    · have hc0 : ((B k).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
      have hcongr : ∑ x ∈ B k, u x = ∑ _x ∈ B k, ((w k : ℝ) / ((B k).card : ℝ)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxE := (Finset.mem_filter.mp hx).1
        have hfx := (Finset.mem_filter.mp hx).2
        have hnot := (Finset.mem_sdiff.mp hxE).2
        have hxa : x ≠ a := fun h => hnot (by simp [h])
        have hxb : x ≠ b := fun h => hnot (by simp [h])
        simp only [u, hxa, hxb, ↓reduceIte, hfx]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc0]
    · have hemp : B k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hnef : ne k ≠ true := fun ht => hne (decide_eq_true_eq.mp ht)
      have hw0 : w k = 0 := by
        by_contra hpos; exact hnef ((hw_pos k).mp (Nat.pos_of_ne_zero hpos))
      rw [hemp, Finset.sum_empty, hw0]; simp
  have hsumE : ∑ x ∈ E, u x = Etot := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hcongr : (∑ k : Fin 8, ∑ x ∈ B k, u x) = ∑ k : Fin 8, (w k : ℝ) :=
      Finset.sum_congr rfl fun k _ => hsumB k
    rw [hcongr, Fin.sum_univ_eight]
  have hsumD : ∑ x ∈ D, u x = 2 * Etot := by
    have hsub : ({a, b} : Finset ℕ) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsplit : ∑ x ∈ D, u x = (∑ x ∈ E, u x) + ∑ x ∈ ({a, b} : Finset ℕ), u x := by
      rw [← Finset.sum_sdiff hsub]
    rw [hsplit, hsumE, Finset.sum_pair hab]
    have hua : u a = sa := by simp [u]
    have hub : u b = sb := by simp [u, Ne.symm hab]
    rw [hua, hub]; linarith
  have hsum_ER : ∀ (R : Finset ℕ) (p q : ℕ) (pred : Fin 8 → Bool),
      ({p, q} : Finset ℕ) = {a, b} → R ⊆ D → p ∈ R → q ∉ R →
      (∀ x ∈ E, (x ∈ R ↔ pred (f x) = true)) →
      ∑ x ∈ R, u x = u p + ∑ k : Fin 8, if pred k = true then (w k : ℝ) else 0 := by
    intro R p q pred hpq hRD hpR hqR hpred
    have hEeq : E = D \ ({p, q} : Finset ℕ) := by dsimp only [E]; rw [hpq]
    have hER : R.erase p = E ∩ R := by
      ext x
      rw [hEeq]
      simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hxp, hxR⟩
        exact ⟨⟨hRD hxR, fun h => by rcases h with rfl | rfl; exact hxp rfl; exact hqR hxR⟩, hxR⟩
      · rintro ⟨⟨_, hnot⟩, hxR⟩
        exact ⟨fun hxp => hnot (Or.inl hxp), hxR⟩
    rw [← Finset.add_sum_erase R u hpR, hER]
    refine congrArg (u p + ·) ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : pred k = true
    · have hEq : (E ∩ R).filter (fun x => f x = k) = B k := by
        ext x; simp only [Finset.mem_filter, Finset.mem_inter, B]
        exact ⟨fun ⟨⟨hxE, _⟩, hfx⟩ => ⟨hxE, hfx⟩,
          fun ⟨hxE, hfx⟩ => ⟨⟨hxE, (hpred x hxE).mpr (by rw [hfx]; exact hp)⟩, hfx⟩⟩
      rw [hEq, hsumB k]; simp only [hp, ↓reduceIte]
    · have hEq : (E ∩ R).filter (fun x => f x = k) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hxE, hxR⟩, hfx⟩
        exact hp (by rw [← hfx]; exact (hpred x hxE).mp hxR)
      rw [hEq, Finset.sum_empty]; simp only [hp, Bool.false_eq_true, ↓reduceIte]
  have hua : u a = sa := by simp [u]
  have hub : u b = sb := by simp [u, Ne.symm hab]
  let b0p : Fin 8 → Bool := ![false, true, false, true, false, true, false, true]
  let b1p : Fin 8 → Bool := ![false, false, true, true, false, false, true, true]
  let b2p : Fin 8 → Bool := ![false, false, false, false, true, true, true, true]
  refine ⟨u, hu_pos, ?_, ?_, ?_, ?_⟩
  · have hUsub : ({a, b} : Finset ℕ) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [lin_eq_sub hUsub, hsumD, Finset.sum_pair hab, hua, hub]; linarith
  · rw [lin_eq_sub hR0, hsumD, hsum_ER R0 a b b0p rfl hR0 ha0 hb0 (fun x _ => by
      dsimp only [f, vennIdx, b0p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [hua, Fin.sum_univ_eight]
    dsimp only [b0p]; simp; dsimp only [sb] at hsum_ab; linarith
  · rw [lin_eq_sub hR1, hsumD, hsum_ER R1 a b b1p rfl hR1 ha1 hb1 (fun x _ => by
      dsimp only [f, vennIdx, b1p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [hua, Fin.sum_univ_eight]
    dsimp only [b1p]; simp; dsimp only [sb] at hsum_ab; linarith
  · rw [lin_eq_sub hR2, hsumD, hsum_ER R2 b a b2p (Finset.pair_comm b a) hR2 hb2 ha2 (fun x _ => by
      dsimp only [f, vennIdx, b2p]; by_cases h0 : x ∈ R0 <;> by_cases h1 : x ∈ R1 <;> by_cases h2 : x ∈ R2 <;> simp [h0, h1, h2])]
    rw [hub, Fin.sum_univ_eight]
    dsimp only [b2p]; simp; dsimp only [sa] at hsum_ab; linarith

def adjMask (um rm : ℕ) : Bool :=
  let m := um &&& rm
  m != 0 && m != um && m != rm

lemma adjMask_pair_iff {a b t : ℕ} (ha : a < 171) (hb : b < 171) (ht : t < 175)
    (hadj : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask t) = true) :
    (a ∈ row t ∧ b ∉ row t) ∨ (a ∉ row t ∧ b ∈ row t) := by
  unfold adjMask at hadj
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hadj
  have ht_or : ∀ x, ((2 ^ a) ||| (2 ^ b)).testBit x = (decide (a = x) || decide (b = x)) := fun x => by
    rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hta : a ∈ row t <;> by_cases htb : b ∈ row t
  · exfalso; apply hadj.1.2
    apply Nat.eq_of_testBit_eq; intro x
    rw [Nat.testBit_and, ht_or]
    by_cases hxa : a = x
    · subst hxa; simp [(testBit_rmask ht ha).mpr hta]
    · by_cases hxb : b = x
      · subst hxb; simp [(testBit_rmask ht hb).mpr htb]
      · simp [hxa, hxb]
  · left; exact ⟨hta, htb⟩
  · right; exact ⟨hta, htb⟩
  · exfalso; apply hadj.1.1
    apply Nat.eq_of_testBit_eq; intro x
    rw [Nat.testBit_and, ht_or, Nat.zero_testBit]
    by_cases hxa : a = x
    · subst hxa
      have hf : (rmask t).testBit a = false := Bool.eq_false_iff.mpr fun h => hta ((testBit_rmask ht ha).mp h)
      simp [hf]
    · by_cases hxb : b = x
      · subst hxb
        have hf : (rmask t).testBit b = false := Bool.eq_false_iff.mpr fun h => htb ((testBit_rmask ht hb).mp h)
        simp [hf]
      · simp [hxa, hxb]

lemma exists_pos_u_coflip {a b i j k : ℕ} (ha : a < 171) (hb : b < 171) (hab : a < b)
    (hi : i < 175) (hj : j < 175) (hk : k < 175) (hij : i < j) (hjk : j < k)
    (haij : adjB i j = true) (haik : adjB i k = true) (hajk : adjB j k = true)
    (hui : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask i) = true)
    (huj : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask j) = true)
    (huk : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask k) = true) :
    ∃ u : ℕ → ℝ, (∀ x ∈ D, 0 < u x) ∧ lin ({a, b} : Finset ℕ) u = 0 ∧
      lin (row i) u = 0 ∧ lin (row j) u = 0 ∧ lin (row k) u = 0 := by
  have haD : a ∈ D := Finset.mem_range.mpr ha
  have hbD : b ∈ D := Finset.mem_range.mpr hb
  have hne : a ≠ b := by omega
  have hba : ({b, a} : Finset ℕ) = {a, b} := Finset.pair_comm b a
  obtain ⟨hi01, h01, h10⟩ := adjB_props hi hj haij
  obtain ⟨hi02, h02, h20⟩ := adjB_props hi hk haik
  obtain ⟨hi12, h12, h21⟩ := adjB_props hj hk hajk
  obtain ⟨xo01, hxo01D, hxo01a, hxo01b⟩ := exists_outside_union hi hj hij
  obtain ⟨xo02, hxo02D, hxo02a, hxo02b⟩ := exists_outside_union hi hk (lt_trans hij hjk)
  obtain ⟨xo12, hxo12D, hxo12a, hxo12b⟩ := exists_outside_union hj hk hjk
  have ho01 : ∃ x ∈ D, x ∉ row i ∧ x ∉ row j := ⟨xo01, hxo01D, hxo01a, hxo01b⟩
  have ho02 : ∃ x ∈ D, x ∉ row i ∧ x ∉ row k := ⟨xo02, hxo02D, hxo02a, hxo02b⟩
  have ho12 : ∃ x ∈ D, x ∉ row j ∧ x ∉ row k := ⟨xo12, hxo12D, hxo12a, hxo12b⟩
  have hi_s := adjMask_pair_iff ha hb hi hui
  have hj_s := adjMask_pair_iff ha hb hj huj
  have hk_s := adjMask_pair_iff ha hb hk huk
  have hi01' : ∃ x ∈ D, x ∈ row j ∧ x ∈ row i := by rcases hi01 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have hi02' : ∃ x ∈ D, x ∈ row k ∧ x ∈ row i := by rcases hi02 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have hi12' : ∃ x ∈ D, x ∈ row k ∧ x ∈ row j := by rcases hi12 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have ho01' : ∃ x ∈ D, x ∉ row j ∧ x ∉ row i := by rcases ho01 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have ho02' : ∃ x ∈ D, x ∉ row k ∧ x ∉ row i := by rcases ho02 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have ho12' : ∃ x ∈ D, x ∉ row k ∧ x ∉ row j := by rcases ho12 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have h10' : ∃ x ∈ D, x ∈ row j ∧ x ∉ row i := by rcases h10 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have h20' : ∃ x ∈ D, x ∈ row k ∧ x ∉ row i := by rcases h20 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  have h21' : ∃ x ∈ D, x ∈ row k ∧ x ∉ row j := by rcases h21 with ⟨x, hD, h1, h2⟩; exact ⟨x, hD, h2, h1⟩
  rcases hi_s with ⟨hai, hbi⟩ | ⟨hai, hbi⟩ <;>
    rcases hj_s with ⟨haj, hbj⟩ | ⟨haj, hbj⟩ <;>
    rcases hk_s with ⟨hak, hbk⟩ | ⟨hak, hbk⟩
  · exact coflip_caseA haD hbD hne (row_subset_D i) (row_subset_D j) (row_subset_D k)
      hai haj hak hbi hbj hbk h01 h02 h10' h12 h20' h21'
  · exact coflip_caseB haD hbD hne (row_subset_D i) (row_subset_D j) (row_subset_D k)
      hai haj hak hbi hbj hbk h01 h10' hi02 ho02 hi12 ho12
  · obtain ⟨u, hp, hU, hRi, hRk, hRj⟩ := coflip_caseB haD hbD hne (row_subset_D i) (row_subset_D k) (row_subset_D j)
      hai hak haj hbi hbk hbj h02 h20' hi01 ho01 hi12' ho12'
    exact ⟨u, hp, hU, hRi, hRj, hRk⟩
  · obtain ⟨u, hp, hU, hRj, hRk, hRi⟩ := coflip_caseB hbD haD hne.symm (row_subset_D j) (row_subset_D k) (row_subset_D i)
      hbj hbk hbi haj hak hai h12 h21' hi01' ho01' hi02' ho02'
    exact ⟨u, hp, hba ▸ hU, hRi, hRj, hRk⟩
  · obtain ⟨u, hp, hU, hRj, hRk, hRi⟩ := coflip_caseB haD hbD hne (row_subset_D j) (row_subset_D k) (row_subset_D i)
      haj hak hai hbj hbk hbi h12 h21' hi01' ho01' hi02' ho02'
    exact ⟨u, hp, hU, hRi, hRj, hRk⟩
  · obtain ⟨u, hp, hU, hRi, hRk, hRj⟩ := coflip_caseB hbD haD hne.symm (row_subset_D i) (row_subset_D k) (row_subset_D j)
      hbi hbk hbj hai hak haj h02 h20' hi01 ho01 hi12' ho12'
    exact ⟨u, hp, hba ▸ hU, hRi, hRj, hRk⟩
  · obtain ⟨u, hp, hU, hRi, hRj, hRk⟩ := coflip_caseB hbD haD hne.symm (row_subset_D i) (row_subset_D j) (row_subset_D k)
      hbi hbj hbk hai haj hak h01 h10' hi02 ho02 hi12 ho12
    exact ⟨u, hp, hba ▸ hU, hRi, hRj, hRk⟩
  · obtain ⟨u, hp, hU, hRi, hRj, hRk⟩ := coflip_caseA hbD haD hne.symm (row_subset_D i) (row_subset_D j) (row_subset_D k)
      hbi hbj hbk hai haj hak h01 h02 h10' h12 h20' h21'
    exact ⟨u, hp, hba ▸ hU, hRi, hRj, hRk⟩

end Oc04Proof
