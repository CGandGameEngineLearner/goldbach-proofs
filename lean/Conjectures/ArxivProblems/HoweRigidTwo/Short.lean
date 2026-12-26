import Conjectures.ArxivProblems.HoweRigidTwo.Divisor

/-! Direct application of the quadratic moment bound to the smaller divisors. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols
noncomputable section

variable {ι : Type*} [Fintype ι] {X P Y T b z width : ℕ}
    {p : ι → ℕ} [∀ i, Fact (p i).Prime] {w : ι → ℝ}

private theorem upper_segment (d : Data X p w)
    (hw : Periods.Window X (Fintype.card ι) P z)
    {S : Finset ℕ} (hs : ∀ D ∈ S, z ≤ D ∧ Large p w D)
    (l : ℕ) : (S.filter (· ≤ 2^l)).card * P ≤ 4*2^l := by
  let U := S.filter (· ≤ 2^l)
  by_cases h : U.Nonempty
  · obtain ⟨D,hD⟩ := h
    have hz : z ≤ 2*2^l := by
      exact ((hs D (mem_filter.mp hD).1).1.trans (mem_filter.mp hD).2).trans (by omega)
    have hu : U ⊆ range (2*2^l) := by
      intro x hx
      have hx' : x ≤ 2^l := (mem_filter.mp hx).2
      have : 0 < 2^l := by positivity
      exact mem_range.mpr (by omega)
    exact (direct d (hw.extend le_rfl hz) U hu
      (fun x hx => (hs _ (mem_filter.mp hx).1).2)).trans_eq (by ring)
  · change U.card * P ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_mul]
    exact Nat.zero_le _

theorem short (d : Data X p w)
    (hw : Periods.Window X (Fintype.card ι) P z)
    (hz : 1 ≤ z) (ht : 1 ≤ T) (hy : Y ≤ 2^b) (ht' : T ≤ 2^b)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Y)
    (h : ∀ a ∈ A, ∃ D : ℕ, z ≤ D ∧ D ≤ Y*T ∧ Squarefree D ∧
        D.primeFactors.card ≤ width ∧ Large p w D ∧ D ∣ a^2-1) :
    A.card * P ≤ 16*(2*b+1)*2^width*T*Y := by
  let S := (Icc z (Y*T)).filter (fun D => Squarefree D ∧
      D.primeFactors.card ≤ width ∧ Large p w D)
  let U (D : ℕ) := A.filter (fun a => D ∣ a^2-1)
  have hU : A ⊆ S.biUnion U := by
    intro a hA
    obtain ⟨D,hzD,hyD,hsq,hc,hl,hd⟩ := h a hA
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_Icc.mpr ⟨hzD,hyD⟩,hsq,hc,hl⟩,
      mem_filter.mpr ⟨hA,hd⟩⟩
  have hS (D : ℕ) (hD : D ∈ S) := mem_Icc.mp (mem_filter.mp hD).1
  have hc (D : ℕ) (hD : D ∈ S) : D*(U D).card ≤ 2*Y*T*2^width := by
    obtain ⟨_,hsq,hc,_⟩ := mem_filter.mp hD
    have hC := roots (A := U D) (Y := Y) hsq (by
      intro a hU'
      obtain ⟨ha',hd⟩ := mem_filter.mp hU'
      exact ⟨(ha _ ha').1,(ha _ ha').2,hd⟩)
    have hm : D*(Y/D+1) ≤ 2*Y*T := by
      rw [mul_add,mul_one,mul_assoc 2]
      have hyT : Y ≤ Y*T := Nat.le_mul_of_pos_right _ ht
      have := Nat.mul_div_le Y D
      have := (hS _ hD).2
      omega
    exact (Nat.mul_le_mul_left D hC).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) hc))
  have hS' (D : ℕ) (hD : D ∈ S) : D ≤ 2^(2*b) := by
    rw [two_mul,pow_add]
    exact (hS _ hD).2.trans (Nat.mul_le_mul hy ht')
  have hab := dyadic S (fun D => (U D).card) (fun D hD => hz.trans (hS D hD).1)
    hS' hc (P := P) (fun l _ => upper_segment d hw
      (fun D hD => ⟨(hS D hD).1,(mem_filter.mp hD).2.2.2⟩) l)
  exact (Nat.mul_le_mul_right P ((card_le_card hU).trans card_biUnion_le)).trans
    (hab.trans_eq (by ring))

end
end RigidTwo.Symbols
