import Conjectures.TriangleLogSaving.Oe03.HiSphere

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


lemma no_rank_four (h : Model U Y S) (m : Moves U M) (hz : (Z Y).card = 1) : False := by
  have hs := sphere h hz
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (few Y 2).card by omega)
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset ℕ).card < (few Y 2).card by simp; omega)
  obtain ⟨c,hc,hcc⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset ℕ).card < (few Y 2).card by
      have hh := card_insert_le a ({b} : Finset ℕ)
      rw [card_singleton] at hh
      omega)
  simp only [mem_insert,mem_singleton,not_or] at hba hcc
  have hyt (x y : ℕ) (hx : x ∈ few Y 2) (hy : y ∈ few Y 2) (hn : x ≠ y) : Y x ≠ Y y :=
    fun hh => hn (injective h hz (few_elem h hx).1 (few_elem h hy).1 hh)
  have hbr (x : ℕ) (hx : x ∈ few Y 2) : obj U Y x ∈ brief :=
    List.mem_filter.mpr ⟨ss_mem h hx,near_obj m (few_elem h hx).1⟩
  have bad (i j : ℕ) (hi : i ∈ few Y 2) (hj : j ∈ few Y 2) (hlt : i < j)
      (hci : c ≠ i) (hcj : c ≠ j) : False := by
    have ht := List.all_eq_true.mp (List.all_eq_true.mp no_three _ (hbr i hi)) _ (hbr j hj)
    have hil := (few_elem h hi).1
    have hjl := (few_elem h hj).1
    have hcl := (few_elem h hc).1
    have hpair : matchTwo (obj U Y i) (obj U Y j) = true := by
      rw [matchTwo,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨⟨decide_eq_true hlt,bne_iff_ne.mpr (hyt _ _ hi hj hlt.ne)⟩, close_obj m hil hjl⟩,
        agrees_obj h hil hjl⟩
    have hthird : matchThree (obj U Y i) (obj U Y j) (obj U Y c) = true := by
      rw [matchThree,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨⟨⟨bne_iff_ne.mpr (hyt _ _ hc hi hci),bne_iff_ne.mpr (hyt _ _ hc hj hcj)⟩,
        decide_eq_true (low m (together (together (under m hil) (under m hjl)) (under m hcl)))⟩,
        agrees_obj h hil hcl⟩,agrees_obj h hjl hcl⟩
    rw [hpair] at ht
    have hn := List.all_eq_true.mp ht _ (hbr c hc)
    rw [hthird] at hn
    contradiction
  rcases lt_or_gt_of_ne hba with hab|hab
  · exact bad _ _ hb ha hab hcc.2 hcc.1
  · exact bad _ _ ha hb hab hcc.1 hcc.2

end O3.Hi
