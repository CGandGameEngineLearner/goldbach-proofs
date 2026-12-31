import Conjectures.TriangleLogSaving.Gu06.Cost

open Finset
noncomputable section
namespace RoughH

def tri (n d : ℕ) : Finset ℤ := {0,-(n:ℤ),(d:ℤ)-n}
def pool (n : ℕ) (t : ℝ) (H : Finset ℕ) :=
  H.biUnion fun d => (windowH n (t^20) (tri n d)).image fun x => (x,d)

private lemma triSize (n d : ℕ) : (tri n d).card ≤ 3 := by
  unfold tri
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two ..))

private lemma triApt (n m d : ℕ) (he : Even n) (hd : 6*m ∣ d) : apt (tri n d) := by
  intro p hp
  have h6 : 6 ∣ d := dvd_trans (dvd_mul_right _ _) hd
  have h2 : 2 ∣ d := dvd_trans (by decide : 2 ∣ 6) h6
  have h3 : 3 ∣ d := dvd_trans (by decide : 3 ∣ 6) h6
  have := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3 ∨ 3 < p) with rfl | rfl | h
  · have hn := (ZMod.natCast_eq_zero_iff n 2).mpr he.two_dvd
    have hd' := (ZMod.natCast_eq_zero_iff d 2).mpr h2
    simp [residues, tri, hn, hd']
  · have hd' := (ZMod.natCast_eq_zero_iff d 3).mpr h3
    simp only [residues, tri, image_insert, image_singleton, Int.cast_sub,
      Int.cast_natCast, Int.cast_neg, hd', zero_sub, insert_eq_of_mem, mem_singleton]
    exact lt_of_le_of_lt (card_le_two ..) (by decide)
  · exact lt_of_le_of_lt (card_image_le.trans (triSize n d)) h

theorem poolSum (n m : ℕ) (H : Finset ℕ) (t C : ℝ) (hn : 1024 ≤ n) (he : Even n)
    (hs : Supply n t C) (hl : Long n m H) :
    (H.card:ℝ)*n ≤ C*t^60*(pool n t H).card := by
  unfold pool
  rw [card_biUnion, Nat.cast_sum, mul_sum, ← nsmul_eq_mul, ← sum_const]
  · apply sum_le_sum
    intro d hd
    rw [card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x,d)) from
      fun _ _ h => congrArg Prod.fst h)]
    obtain ⟨h,_,hu⟩ := hl d hd
    apply hs 3 (by decide) le_rfl _ (triSize n d) (triApt n m d he h)
    intro x hx hy a ha
    simp only [tri, mem_insert, mem_singleton] at ha
    omega
  · intro d _ e _ hne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,hy⟩ := mem_image.mp hb
    exact hne (congrArg Prod.snd hy.symm)

theorem usable (n m : ℕ) (H : Finset ℕ) (t : ℝ) (hn : 1024 ≤ n) (hl : Long n m H)
    (a : ℕ × ℕ) (ha : a ∈ pool n t H) :
    a.1 ∈ zone n ∧ a.1+a.2 ∈ zone n ∧ t^20 < Real.log a.1.minFac ∧
      t^20 < Real.log (n-a.1).minFac ∧ t^20 < Real.log (n-(a.1+a.2)).minFac ∧
      a.1 % (2*m) = (a.1+a.2) % (2*m) ∧ a.1 < a.1+a.2 ∧ n < 8*((a.1+a.2)-a.1) := by
  obtain ⟨d,hd,ha⟩ := mem_biUnion.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨hdiv,hlow,hup⟩ := hl d hd
  obtain ⟨hc,hx1,hx2⟩ := mem_filter.mp hx
  have h := (mem_filter.mp hc).2
  dsimp only
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩,
    mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · simpa using h 0 (by simp [tri])
  · have hh := h (-(n:ℤ)) (by simp [tri])
    rw [show ((x:ℤ) + -(n:ℤ)).natAbs = n-x by omega] at hh
    exact hh
  · have hh := h ((d:ℤ)-n) (by simp [tri])
    rw [show ((x:ℤ) + ((d:ℤ)-n)).natAbs = n-(x+d) by omega] at hh
    exact hh
  · have h2 : 2*m ∣ d := dvd_trans (show 2*m ∣ 6*m from ⟨3, by ring⟩) hdiv
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, add_zero, Nat.mod_mod]

end RoughH
