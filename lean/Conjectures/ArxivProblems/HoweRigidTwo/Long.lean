import Conjectures.ArxivProblems.HoweRigidTwo.Progression

/-! Sum first over the possible divisors of a+1, then of a−1.
The progression estimate pays for the two harmonic sums. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols
noncomputable section

variable {ι : Type*} [Fintype ι] {X P Y T b : ℕ}
    {p : ι → ℕ} [∀ i, Fact (p i).Prime] {w : ι → ℝ}

theorem split_complement {a D : ℕ} (hy : 2 ≤ a) (h : a ≤ Y)
    (ht : 1 ≤ T) (hD : Y*T ≤ D) (hd : D ∣ a^2-1) :
    ∃ u ∈ Icc 1 Y, ∃ v ∈ Icc 1 Y, T*(u*v) ≤ Y ∧ u ∣ a-1 ∧ v ∣ a+1 ∧
      a^2-1 = D*(u*v) := by
  obtain ⟨m,he⟩ := hd
  have hm : 0 < m := by
    by_contra! hn
    rw [show m = 0 by omega,mul_zero] at he
    have hlo : 2^2 ≤ a^2 := Nat.pow_le_pow_left hy _
    omega
  have hY : 0 < Y := by omega
  have hc : T*m ≤ Y := by
    apply Nat.le_of_mul_le_mul_left _ hY
    rw [← mul_assoc]
    calc
      _ ≤ D*m := Nat.mul_le_mul_right m hD
      _ = a^2-1 := he.symm
      _ ≤ a^2 := Nat.sub_le _ _
      _ ≤ Y*Y := by rw [sq]; exact Nat.mul_le_mul h h
  have he' : m ∣ (a-1)*(a+1) := by
    rw [← factor_sq,he]
    exact Nat.dvd_mul_left _ _
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp he'
  have hm' : u*v ≤ Y := (Nat.le_mul_of_pos_left (u*v) ht).trans hc
  have hu' : 0 < u := Nat.pos_of_mul_pos_right hm
  have hv' : 0 < v := Nat.pos_of_mul_pos_left hm
  exact ⟨u,mem_Icc.mpr ⟨hu',(Nat.le_mul_of_pos_right u hv').trans hm'⟩,
    v,mem_Icc.mpr ⟨hv',(Nat.le_mul_of_pos_left v hu').trans hm'⟩,hc,hu,hv,he⟩

theorem double_sum (f : ℕ × ℕ → ℕ) (hy : Y ≤ 2^b)
    (h : ∀ u ∈ Icc 1 Y, ∀ v ∈ Icc 1 Y, u*v*f (u,v) ≤ 8*Y) :
    (∑ x ∈ Icc 1 Y ×ˢ Icc 1 Y, f x) ≤ 512*(b+1)^2*Y := by
  have hpos (x : ℕ) (hx : x ∈ Icc 1 Y) := (mem_Icc.mp hx).1
  have hmax (x : ℕ) (hx : x ∈ Icc 1 Y) := (mem_Icc.mp hx).2.trans hy
  rw [sum_product]
  have hu (u : ℕ) (hu : u ∈ Icc 1 Y) :
      u*(∑ v ∈ Icc 1 Y, f (u,v)) ≤ 8*(b+1)*(8*Y) := by
    rw [mul_sum]
    apply plain _ (fun v => u*f (u,v)) hpos hmax
    intro v hv
    rw [← mul_assoc,mul_comm v]
    exact h u hu v hv
  exact (plain _ _ hpos hmax hu).trans_eq (by ring)

theorem long (d : Data X p w)
    (hw : Periods.Window X (Fintype.card ι) P T)
    (ht : 1 ≤ T) (hy : Y ≤ 2^b)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ Y ∧ ∀ i, ¬p i ∣ a^2-1)
    (h : ∀ a ∈ A, ∃ D : ℕ, Y*T ≤ D ∧ Large p w D ∧ D ∣ a^2-1) :
    A.card * P ≤ 512*(b+1)^2*Y := by
  let S := Icc 1 Y ×ˢ Icc 1 Y
  let U (x : ℕ × ℕ) := A.filter (Along p w T Y x.1 x.2)
  have hU : A ⊆ S.biUnion U := by
    intro a hA
    obtain ⟨D,hD,hl,hd⟩ := h a hA
    obtain ⟨u,hu,v,hv,hm,hua,hva,he⟩ :=
      split_complement (ha _ hA).1 (ha _ hA).2.1 ht hD hd
    exact mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,
      mem_filter.mpr ⟨hA,hm,hua,hva,D,he,hl⟩⟩
  refine (Nat.mul_le_mul_right P ((card_le_card hU).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  apply double_sum _ hy
  intro u hu v hv
  apply progression d hw ht (mem_Icc.mp hu).1 (mem_Icc.mp hv).1 (U (u,v))
  · intro a hx
    have ha' := ha a (mem_filter.mp hx).1
    exact ⟨(by have := ha'.1; omega),ha'.2⟩
  · exact fun _ hx => (mem_filter.mp hx).2

end
end RigidTwo.Symbols
