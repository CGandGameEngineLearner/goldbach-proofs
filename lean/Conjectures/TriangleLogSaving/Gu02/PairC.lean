import Conjectures.TriangleLogSaving.Gu02.Bill

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

theorem pairC (n q a : ℕ) (D : Finset ℤ) (r : ℕ) (l t : ℝ)
    (hq : 1024 ≤ q) (hn : n = a*q) (ht : 1 ≤ t) (rg : RoofG n l t)
    (hr : 1 ≤ r) (hr' : r ≤ 12)
    (masks : ∀ j : ℕ, 1024 ≤ j → 5*j ≤ n →
      ∃ E : Finset ℤ, E ⊆ D ∪ (D.image fun x => x+(j:ℤ)) ∧
      E.card = r ∧ ∀ u ∈ E, |u| ≤ 4*(n:ℤ)) :
    ((repeats (smallF n l D) q).card:ℝ) * t^(24*r-1) ≤ (a:ℝ)*n := by
  let R := smallF n l D
  let K := repeats R q
  let g := fun p : ℕ × ℕ => (p.2-p.1)/q
  have hq' : 0 < q := by omega
  have auxiliary (p : ℕ × ℕ) (hp : p ∈ K) :
      g p ∈ Icc 1 a ∧ 5*(g p*q) ≤ n ∧ p.2 = p.1+g p*q := by
    obtain ⟨hp,lt,eq⟩ := mem_filter.mp hp
    have hv : q ∣ p.2-p.1 :=
      (Nat.modEq_iff_dvd' lt.le).mp eq
    have hz : g p*q = p.2-p.1 := Nat.div_mul_cancel hv
    have hy := (mem_Icc.mp (mem_filter.mp (mem_product.mp hp).2).1).2
    refine ⟨mem_Icc.mpr ⟨?_,?_⟩,by omega,by omega⟩
    · apply le_of_mul_le_mul_right _ hq'
      rw [one_mul]
      exact Nat.le_of_dvd (by omega) (dvd_mul_left _ _)
    · apply le_of_mul_le_mul_right _ hq'
      omega
  have hfiber (i : ℕ) (hi : i ∈ Icc 1 a) :
      ((K.filter fun p => g p = i).card:ℝ)*t^(24*r-1) ≤ n := by
    by_cases h : (K.filter fun p => g p = i).Nonempty
    · obtain ⟨p,hp'⟩ := h
      obtain ⟨hp,rfl⟩ := mem_filter.mp hp'
      obtain ⟨-,hle,-⟩ := auxiliary p hp
      have hlo : 1024 ≤ g p*q :=
        hq.trans (Nat.le_mul_of_pos_left _ (mem_Icc.mp hi).1)
      obtain ⟨E,hE,hc,hu⟩ := masks _ hlo hle
      have hc' := rg E (hc.symm ▸ hr) (hc.symm ▸ hr') hu
      rw [hc] at hc'
      have ht' : 0 < t := by linarith
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)) hc'
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        have he' := (auxiliary _ hv).2.2
        rw [he] at he'
        obtain ⟨vx,vy⟩ := mem_product.mp (mem_filter.mp hv).1
        obtain ⟨hv1,hv2⟩ := mem_filter.mp vx
        have hx := mem_Icc.mp hv1
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
        intro u hu'
        rcases mem_union.mp (hE hu') with hd | hm
        · exact hv2 _ hd
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
        rw [show (v.1:ℤ)+(z+(g p*q:ℕ)) = (v.2:ℤ)+z by omega]
        exact (mem_filter.mp vy).2 z hz
      · intro v hv w hw he
        obtain ⟨hv,he1⟩ := mem_filter.mp hv
        obtain ⟨hw,he2⟩ := mem_filter.mp hw
        have hv' := (auxiliary _ hv).2.2
        have hw' := (auxiliary _ hw).2.2
        exact Prod.ext he (by rw [hv',hw',he1,he2,he])
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hc : ∑ i ∈ Icc 1 a, ((K.filter fun p => g p = i).card:ℝ) = K.card := by
    simpa using sum_fiberwise_of_maps_to (s := K) (t := Icc 1 a) (g := g)
      (fun p hp => (auxiliary p hp).1) (fun _ => (1:ℝ))
  have h := sum_le_sum hfiber
  rw [← sum_mul,hc,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact h
end ShiftR
