import Conjectures.TriangleLogSaving.Ou01.General
import Conjectures.TriangleLogSaving.Ou01.Minors

namespace PairErasure
open Finset

set_option maxRecDepth 8192 in
theorem relation (d : ℕ → ℝ) {a : ℕ} (ha : a ∈ checks) :
    ∑ i ∈ I, (z a i : ℝ) * lin d i = 0 := by
  have ht := mem_Ico.mp ha
  have h : a ∈ I := mem_range.mpr ht.2
  have nd : a ∉ D := fun u => (Nat.not_lt_of_ge ht.1) (mem_range.mp u)
  rw [sum_congr (s₂ := I) rfl (fun i hi => show (z a i : ℝ) * lin d i =
      Rank.coeff a i * lin d i by rw [cast_z ha hi]), Rank.recover d h,ite_eq_right nd]

set_option maxRecDepth 8192 in
private theorem det_zero {a b c d x y : ℝ} (hne : a*d ≠ b*c)
    (h : a*x + b*y = 0) (h' : c*x + d*y = 0) : x = 0 ∧ y = 0 := by
  have hn := sub_ne_zero.mpr hne
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*x = 0 by linear_combination d*h - b*h')).resolve_left hn
  · apply (mul_eq_zero.mp (show (a*d-b*c)*y = 0 by linear_combination a*h' - c*h)).resolve_left hn

set_option maxRecDepth 8192 in
theorem forced {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (ho : i ∉ fam)
    {d : ℕ → ℝ} (hs : ∀ q ∈ I, q ≠ i → q ≠ j → lin d q = 0) : ∀ x ∈ D, d x = 0 := by
  obtain ⟨b,hb,hn⟩ := minors i hi ho j hj hne
  have eq (a : ℕ) (ha : a ∈ checks) :
      (z a i : ℝ) * lin d i + (z a j : ℝ) * lin d j = 0 := by
    have sub : ({i,j} : Finset ℕ) ⊆ I := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hi
      · exact hj
    have h := relation d ha
    rw [← sum_subset sub (by
      intro q hq hnq
      simp only [mem_insert,mem_singleton,not_or] at hnq
      rw [hs q hq hnq.1 hnq.2,mul_zero]),sum_pair hne] at h
    exact h
  have hn' : (z (pivot i) i : ℝ) * z b j ≠ (z (pivot i) j : ℝ) * z b i := by
    exact_mod_cast hn
  obtain ⟨zi,zj⟩ := det_zero hn' (eq _ (pivot_mem i hi)) (eq _ hb)
  apply full_rank
  intro q hq
  by_cases qi : q = i
  · exact qi.symm ▸ zi
  by_cases qj : q = j
  · exact qj.symm ▸ zj
  exact hs q hq qi qj

set_option maxRecDepth 8192 in
theorem single (C : Finset ℕ) (hc : C ∈ M) : Full (M.erase C) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,ho,hne⟩ := other i hi
  intro d hs
  apply forced hj hi hne ho
  intro q hq _ hn
  exact hs (row q) (mem_erase.mpr ⟨fun h => hn (inj hq hi h),mem_image_of_mem _ hq⟩)

set_option maxRecDepth 8192 in
theorem good {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (ho : i ∉ fam) :
    Full (M \ {row i,row j}) := by
  intro d hs
  apply forced hi hj hne ho
  intro q hq hqi hqj
  apply hs (row q)
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ hq,by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun h => hqi (inj hq hi h),fun h => hqj (inj hq hj h)⟩⟩

set_option maxRecDepth 8192 in
theorem bad {i j : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hne : i ≠ j) :
    ¬ Full (M \ {row i,row j}) := by
  obtain ⟨cp,ps,dp⟩ := pivots
  have ds : Disjoint P {i,j} := dp.mono_right (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hi
      · exact hj)
  have sub : P ∪ {i,j} ⊆ I := union_subset ps (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact fam_sub hi
    · exact fam_sub hj)
  have small : (I \ (P ∪ {i,j})).card < D.card := by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint ds,cp,card_pair hne]
    decide
  obtain ⟨d,hd,hn⟩ := deficient _ small
  have vanish (q : ℕ) (hq : q ∈ I) (qi : q ≠ i) (qj : q ≠ j) (np : q ∉ P) : lin d q = 0 :=
    hd _ (mem_sdiff.mpr ⟨hq,by simp [np,qi,qj]⟩)
  have onP (u : ℕ) (hu : u ∈ P) : lin d u = 0 := by
    obtain ⟨a,ha,nh,el⟩ := piv_basis u hu
    have ha' : a ∈ checks := mem_Ico.mpr
      ⟨le_trans (by decide : 171 ≤ 172) (mem_Ico.mp ha).1,(mem_Ico.mp ha).2⟩
    have h := relation d ha'
    rw [sum_eq_single_of_mem u (ps hu) (by
      intro q hq nq
      by_cases qp : q ∈ P
      · rw [el q qp nq,Int.cast_zero,zero_mul]
      by_cases qi : q = i
      · rw [qi,zeros a ha i hi,Int.cast_zero,zero_mul]
      by_cases qj : q = j
      · rw [qj,zeros a ha j hj,Int.cast_zero,zero_mul]
      rw [vanish q hq qi qj qp,mul_zero])] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast nh)
  intro h
  apply hn
  apply h d
  intro U hU
  obtain ⟨hu,hne'⟩ := mem_sdiff.mp hU
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
  by_cases qp : q ∈ P
  · exact onP q qp
  exact vanish q hq (fun e => hne' (by simp [e])) (fun e => hne' (by simp [e])) qp

end PairErasure
