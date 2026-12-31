import Conjectures.TriangleLogSaving.Gc06.Push
import Conjectures.TriangleLogSaving.Gc06.Project
import Conjectures.TriangleLogSaving.Gc06.Basis

open Finset
open scoped Classical
noncomputable section
namespace TileC

variable {k : ℕ}

private theorem sparseOther (U : Fin 4 → Finset (Vec k)) (h : Fin 4 → Vec k → ℝ)
    (he : kills U h) (hu : ∀ i, ∀ x ∈ U i, h i x ≠ 0)
    (i : Fin 4) (hi : (U i).Nonempty) :
    ∃ j, j ≠ i ∧ (U j).Nonempty := by
  by_contra! hn
  obtain ⟨x,hx⟩ := (U i).exists_maximal hi
  let d := digit (k := k) i (fun _ => true)
  have hd : d ∈ shape k i := mem_image_of_mem _ (mem_univ _)
  have top (e) (he' : e ∈ shape k i) : e ≤ d := by
    obtain ⟨ε, -, rfl⟩ := mem_image.mp he'
    intro a
    simp only [d, digit]
    split_ifs <;> norm_num
  have only (y) (hy : y ∈ U i) (e) (he' : e ∈ shape k i)
      (eq : y + (0,e) = x + (0,d)) : y = x := by
    have le : x ≤ y := by
      apply le_of_add_le_add_right (a := (0,d))
      rw [← eq]
      exact add_le_add_right (show ((0,e) : Vec k) ≤ (0,d) from ⟨le_rfl, top e he'⟩) _
    exact le_antisymm (hx.2 hy le) le
  have H := he (fun z => if z = x + (0,d) then 1 else 0)
  rw [sum_eq_single_of_mem i (mem_univ _)] at H
  · rw [sum_eq_single_of_mem x hx.1] at H
    · rw [sum_eq_single_of_mem d hd] at H
      · exact hu i x hx.1 (by simpa using H)
      · intro e _ hne
        simp [hne]
    · intro y hy hne
      exact sum_eq_zero fun e he' => by
        rw [ite_eq_right (mt (only y hy e he') hne), mul_zero]
  · intro j _ hji
    rw [hn j hji, sum_empty]

private theorem sparsePair (U : Fin 4 → Finset (Vec k)) (h : Fin 4 → Vec k → ℝ)
    (he : kills U h) (hu : ∀ i, ∀ x ∈ U i, h i x ≠ 0)
    (i : Fin 4) (hi : (U i).Nonempty) :
    ∃ j, j ≠ i ∧ (U j).Nonempty ∧ 2^(axes k j).card ≤ (U i).card := by
  generalize ht : ∑ l, (U l).card = n
  induction n using Nat.strong_induction_on generalizing U h with
  | ind n ih =>
    obtain ⟨j,hji,hj⟩ := sparseOther U h he hu i hi
    by_cases hb : 2^(axes k j).card ≤ (U i).card
    · exact ⟨j,hji,hj,hb⟩
    obtain ⟨V,v,hv,hv',hvi,hvj,hc⟩ := project U h he hu i j hji.symm hi (lt_of_not_ge hb)
    have ht' : ∑ l, (V l).card < n := by
      rw [← ht]
      exact sum_lt_sum (fun l _ => hc l) ⟨j,mem_univ _, by rw [hvj, card_empty]; exact card_pos.mpr hj⟩
    obtain ⟨l,hli,hl,hl'⟩ := ih _ ht' V v hv hv' hvi rfl
    exact ⟨l,hli,card_pos.mp ((card_pos.mpr hl).trans_le (hc l)),hl'.trans (hc i)⟩

private theorem sparseAxes (j : Fin 4) :
    k ≤ (axes k j).card ∧ (j ≠ 3 → k+1 ≤ (axes k j).card) := by
  constructor
  · refine le_trans (show k ≤ (univ : Finset (Fin k)).card by simp) ?_
    apply card_le_card_of_injOn (fun a => (j,some a))
    · intro a _
      simp [axes]
    · intro a _ b _ hab
      simpa using hab
  · intro hj
    have h : (univ : Finset (Option (Fin k))).card ≤ (axes k j).card := by
      apply card_le_card_of_injOn (fun a => (j,a))
      · intro a _
        simp [axes,hj]
      · intro a _ b _ hab
        simpa using hab
    simpa using h

theorem sparse {k : ℕ} (s : Ix k → ℤ) (hs : UnitS s)
    (g : Fin 4 → (ℤ →₀ ℝ)) (hne : ∃ i, g i ≠ 0)
    (he : ∀ f : ℤ → ℝ, ∑ i, ∑ x ∈ (g i).support, ∑ d ∈ shape k i, g i x * f (x+enc s d) = 0) :
    3*2^k ≤ ∑ i, (g i).support.card := by
  by_contra! hc
  obtain ⟨U,h,hk,hu,hcard⟩ := push s hs.1 g hc he
  have active : ∃ i, (U i).Nonempty ∧ ((U 3).Nonempty → i = 3) := by
    by_cases h3 : (U 3).Nonempty
    · exact ⟨3,h3,fun _ => rfl⟩
    obtain ⟨i,hi⟩ := hne
    refine ⟨i,card_pos.mp ?_,fun h' => (h3 h').elim⟩
    rw [hcard, card_pos]
    by_contra! h0
    exact hi (Finsupp.support_eq_empty.mp h0)
  obtain ⟨i,hi,h3⟩ := active
  obtain ⟨j,hji,hj,hi'⟩ := sparsePair U h hk hu i hi
  have hj3 : j ≠ 3 := by
    rintro rfl
    exact hji (h3 hj).symm
  obtain ⟨l,_,_,hj'⟩ := sparsePair U h hk hu j hj
  have bi : 2^(k+1) ≤ (U i).card :=
    (Nat.pow_le_pow_right (by decide) ((sparseAxes j).2 hj3)).trans hi'
  have bj : 2^k ≤ (U j).card :=
    (Nat.pow_le_pow_right (by decide) (sparseAxes l).1).trans hj'
  have pair : ∑ t ∈ ({j,i} : Finset (Fin 4)), (U t).card ≤ ∑ t, (U t).card :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simpa using hji), sum_singleton] at pair
  simp only [hcard] at pair bi bj
  rw [pow_succ] at bi
  omega

end TileC
