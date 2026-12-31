import Conjectures.TriangleLogSaving.Lc08.Low
import Conjectures.TriangleLogSaving.Lc08.High

noncomputable section
namespace QC8
open Finset BandProof
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem cover_bits (a b c d e : Bool) :
    ∃ h ∈ Icc 1 (k/2), mask h = Cost.bits a b c d e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact ⟨1, mem_Icc.mpr (by decide +kernel),
      @mask_eq 1 0 0 0 0 0 val0_0 val0_1 val0_2 val0_3 val0_4⟩
  · exact ⟨55, mem_Icc.mpr (by decide +kernel),
      @mask_eq 55 0 0 0 0 1 val16_0 val16_1 val16_2 val16_3 val16_4⟩
  · exact ⟨114, mem_Icc.mpr (by decide +kernel),
      @mask_eq 114 0 0 0 1 0 val8_0 val8_1 val8_2 val8_3 val8_4⟩
  · exact ⟨2145, mem_Icc.mpr (by decide +kernel),
      @mask_eq 2145 0 0 0 1 1 val24_0 val24_1 val24_2 val24_3 val24_4⟩
  · exact ⟨609, mem_Icc.mpr (by decide +kernel),
      @mask_eq 609 0 0 1 0 0 val4_0 val4_1 val4_2 val4_3 val4_4⟩
  · exact ⟨18326, mem_Icc.mpr (by decide +kernel),
      @mask_eq 18326 0 0 1 0 1 val20_0 val20_1 val20_2 val20_3 val20_4⟩
  · exact ⟨10995, mem_Icc.mpr (by decide +kernel),
      @mask_eq 10995 0 0 1 1 0 val12_0 val12_1 val12_2 val12_3 val12_4⟩
  · exact ⟨819600, mem_Icc.mpr (by decide +kernel),
      @mask_eq 819600 0 0 1 1 1 val28_0 val28_1 val28_2 val28_3 val28_4⟩
  · exact ⟨61, mem_Icc.mpr (by decide +kernel),
      @mask_eq 61 0 1 0 0 0 val2_0 val2_1 val2_2 val2_3 val2_4⟩
  · exact ⟨3106, mem_Icc.mpr (by decide +kernel),
      @mask_eq 3106 0 1 0 0 1 val18_0 val18_1 val18_2 val18_3 val18_4⟩
  · exact ⟨2480, mem_Icc.mpr (by decide +kernel),
      @mask_eq 2480 0 1 0 1 0 val10_0 val10_1 val10_2 val10_3 val10_4⟩
  · exact ⟨2730, mem_Icc.mpr (by decide +kernel),
      @mask_eq 2730 0 1 0 1 1 val26_0 val26_1 val26_2 val26_3 val26_4⟩
  · exact ⟨1010, mem_Icc.mpr (by decide +kernel),
      @mask_eq 1010 0 1 1 0 0 val6_0 val6_1 val6_2 val6_3 val6_4⟩
  · exact ⟨2415, mem_Icc.mpr (by decide +kernel),
      @mask_eq 2415 0 1 1 0 1 val22_0 val22_1 val22_2 val22_3 val22_4⟩
  · exact ⟨91030, mem_Icc.mpr (by decide +kernel),
      @mask_eq 91030 0 1 1 1 0 val14_0 val14_1 val14_2 val14_3 val14_4⟩
  · exact ⟨8365245, mem_Icc.mpr (by decide +kernel),
      @mask_eq 8365245 0 1 1 1 1 val30_0 val30_1 val30_2 val30_3 val30_4⟩
  · exact ⟨130, mem_Icc.mpr (by decide +kernel),
      @mask_eq 130 1 0 0 0 0 val1_0 val1_1 val1_2 val1_3 val1_4⟩
  · exact ⟨95, mem_Icc.mpr (by decide +kernel),
      @mask_eq 95 1 0 0 0 1 val17_0 val17_1 val17_2 val17_3 val17_4⟩
  · exact ⟨3255, mem_Icc.mpr (by decide +kernel),
      @mask_eq 3255 1 0 0 1 0 val9_0 val9_1 val9_2 val9_3 val9_4⟩
  · exact ⟨21156, mem_Icc.mpr (by decide +kernel),
      @mask_eq 21156 1 0 0 1 1 val25_0 val25_1 val25_2 val25_3 val25_4⟩
  · exact ⟨684, mem_Icc.mpr (by decide +kernel),
      @mask_eq 684 1 0 1 0 0 val5_0 val5_1 val5_2 val5_3 val5_4⟩
  · exact ⟨86625, mem_Icc.mpr (by decide +kernel),
      @mask_eq 86625 1 0 1 0 1 val21_0 val21_1 val21_2 val21_3 val21_4⟩
  · exact ⟨332565, mem_Icc.mpr (by decide +kernel),
      @mask_eq 332565 1 0 1 1 0 val13_0 val13_1 val13_2 val13_3 val13_4⟩
  · exact ⟨1108380, mem_Icc.mpr (by decide +kernel),
      @mask_eq 1108380 1 0 1 1 1 val29_0 val29_1 val29_2 val29_3 val29_4⟩
  · exact ⟨1295, mem_Icc.mpr (by decide +kernel),
      @mask_eq 1295 1 1 0 0 0 val3_0 val3_1 val3_2 val3_3 val3_4⟩
  · exact ⟨25956, mem_Icc.mpr (by decide +kernel),
      @mask_eq 25956 1 1 0 0 1 val19_0 val19_1 val19_2 val19_3 val19_4⟩
  · exact ⟨11585, mem_Icc.mpr (by decide +kernel),
      @mask_eq 11585 1 1 0 1 0 val11_0 val11_1 val11_2 val11_3 val11_4⟩
  · exact ⟨2186310, mem_Icc.mpr (by decide +kernel),
      @mask_eq 2186310 1 1 0 1 1 val27_0 val27_1 val27_2 val27_3 val27_4⟩
  · exact ⟨45990, mem_Icc.mpr (by decide +kernel),
      @mask_eq 45990 1 1 1 0 0 val7_0 val7_1 val7_2 val7_3 val7_4⟩
  · exact ⟨143780, mem_Icc.mpr (by decide +kernel),
      @mask_eq 143780 1 1 1 0 1 val23_0 val23_1 val23_2 val23_3 val23_4⟩
  · exact ⟨1270950, mem_Icc.mpr (by decide +kernel),
      @mask_eq 1270950 1 1 1 1 0 val15_0 val15_1 val15_2 val15_3 val15_4⟩
  · exact ⟨73774785, mem_Icc.mpr (by decide +kernel),
      @mask_eq 73774785 1 1 1 1 1 val31_0 val31_1 val31_2 val31_3 val31_4⟩


theorem allMasks (w : Word) : ∃ h ∈ Icc 1 (k/2), mask h = w := by
  rw [← Cost.showBits w]
  exact cover_bits _ _ _ _ _

theorem read_mask (h : ℕ) (hh : h ∈ Icc 1 (k/2)) :
    Reads (fun b => readBit b h) (mask h) := by
  obtain ⟨c,hc,hd⟩ := maskSign h
  refine ⟨(-1:ℝ)^adj A h * c, ?_, fun b => ?_⟩
  · rw [mul_pow, hc, maskSq, one_mul]
  · rw [readSign b h hh, hd, mul_assoc]

theorem answer (n d : ℕ) :
    (∃ (h : Fin n → ℕ) (a : Finset (Fin n) → ℝ),
      (∀ i, h i ∈ Icc 1 (k/2)) ∧ (∀ I, a I ≠ 0 → I.card ≤ d) ∧
      ∀ b : Word, let T := univ.filter fun i => readBit b (h i) = 1
                 (∑ I ∈ T.powerset, a I) = (LC7.pass (LC7.R b) : ℝ)) ↔ Can n d := by
  have hp (b : Word) : (LC7.pass (LC7.R b) : ℝ) = if b = univ then 1 else 0 := by
    have hs : b.card = 5 ↔ b = univ := by
      simpa only [Fintype.card_fin] using (card_eq_iff_eq_univ (s := b))
    simp only [LC7.pass_eq, hs]
    split <;> norm_num
  simp only [hp]
  apply criterion (H := Icc 1 (k/2)) (f := readBit)
  · exact fun h hh => ⟨_,read_mask h hh⟩
  · intro w
    obtain ⟨h,hh,rfl⟩ := allMasks w
    exact ⟨h,hh,read_mask h hh⟩


end QC8
end


theorem Conjectures.TriangleLogSaving.Lc08 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let H := fun S : Finset ℕ => ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
let M := fun S : Finset ℕ => 30*(H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
let good := fun R : Finset (Fin 5) → Finset ℕ =>
  (∀ b, R b ⊆ A ∧ same (R b) (R ∅) ∧ (R b).card = 335 ∧ G (R b) = 570+b.card ∧ H (R b) = 110) ∧
  (∀ j ∈ A, (∀ b, j ∈ R b ↔ j ∈ R ∅) ∨
    ∃ i : Fin 5, (∀ b, j ∈ R b ↔ i ∈ b) ∨ (∀ b, j ∈ R b ↔ i ∉ b))
let pass := fun S : Finset ℕ => if 0 ≤ M S then 1 else (0 : ℕ)
let bit := fun (S : Finset ℕ) (h : ℕ) => (C S h + C (A \ S) h) % 2
∃ R : Finset (Fin 5) → Finset ℕ, good R ∧
  let cost := fun d m : ℕ => ∀ n : ℕ,
    (∃ (h : Fin n → ℕ) (a : Finset (Fin n) → ℝ),
      (∀ i, h i ∈ Finset.Icc 1 (k/2)) ∧ (∀ I, a I ≠ 0 → I.card ≤ d) ∧
      ∀ b, let T := Finset.univ.filter fun i => bit (R b) (h i) = 1
           (∑ I ∈ T.powerset, a I) = (pass (R b) : ℝ)) ↔ m ≤ n
  cost 1 31 ∧ cost 2 9 ∧ cost 3 6 ∧ cost 4 6 ∧ cost 5 5) := by
  classical
  refine ⟨LC7.R, ⟨LC7.good.1, fun j _ => LC7.good.2 j⟩, ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := QC8.costs QC8.noEight
  exact ⟨fun n => (QC8.answer n 1).trans (h1 n), fun n => (QC8.answer n 2).trans (h2 n),
    fun n => (QC8.answer n 3).trans (h3 n), fun n => (QC8.answer n 4).trans (h4 n),
    fun n => (QC8.answer n 5).trans (h5 n)⟩
