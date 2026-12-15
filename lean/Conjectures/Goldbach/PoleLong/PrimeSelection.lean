import Conjectures.Goldbach.PoleLong.PrimeEnergy

/-! Minimise the total pair energy after trimming high charges. Exchanging
one point at a time controls every individual interpolation denominator. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset
open scoped Classical

variable {S R T : Finset ℕ} {D : ℕ} {A : ℝ}

theorem trim (hs : proper S) (ha : 0 < A) (hn : 0 < S.card)
    (he : energy S ≤ (S.card:ℝ)^2*A) :
    ∃ R ⊆ S, S.card ≤ 2*R.card ∧ ∀ i ∈ R, charge S i ≤ 2*S.card*A := by
  let U := S.filter fun i => 2*S.card*A < charge S i
  have hu : U ⊆ S := filter_subset _ _
  have ht : (U.card:ℝ)*(2*S.card*A) ≤ (S.card:ℝ)^2*A := by
    calc
      _ = ∑ _i ∈ U, 2*S.card*A := by simp
      _ ≤ ∑ i ∈ U, charge S i := sum_le_sum fun i hi =>
        (show 2*S.card*A < charge S i from (mem_filter.mp hi).2).le
      _ ≤ energy S := sum_le_sum_of_subset_of_nonneg hu fun _ hi _ => charge_nonneg hs hi
      _ ≤ _ := he
  have hc : 2*U.card ≤ S.card := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < S.card*A by positivity)
    linarith
  refine ⟨S \ U,sdiff_subset,by rw [card_sdiff_of_subset hu]; omega,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)

theorem optimal_row (hT : T ⊆ R) (hc : T.card = D+1)
    (hmin : ∀ V ∈ R.powersetCard (D+1), energy T ≤ energy V)
    {i : ℕ} (hi : i ∈ T) (j : ℕ) (hj : j ∈ R \ T.erase i) :
    charge (T.erase i) i ≤ charge (T.erase i) j := by
  obtain ⟨hj,hne⟩ := mem_sdiff.mp hj
  have he := hmin (insert j (T.erase i)) (mem_powersetCard.mpr
    ⟨insert_subset hj ((erase_subset _ _).trans hT),
      by rw [card_insert_of_notMem hne,card_erase_of_mem hi,hc]; omega⟩)
  have h₁ := energy_insert (notMem_erase i T)
  rw [insert_erase hi] at h₁
  rw [energy_insert hne] at he
  linarith

theorem select (hs : proper S) (ha : 0 < A) (hr : R ⊆ S)
    (hc : S.card ≤ 4*R.card) (hd : 8*D < S.card)
    (hb : ∀ j ∈ R, charge S j ≤ 2*S.card*A) :
    ∃ T ⊆ R, T.card = D+1 ∧ ∀ i ∈ T, condition T i (Real.exp (16*D*A)) := by
  obtain ⟨U,hu,huc⟩ := exists_subset_card_eq (show D+1 ≤ R.card by omega)
  obtain ⟨T,ht,hmin⟩ := (R.powersetCard (D+1)).exists_min_image energy
    ⟨U,mem_powersetCard.mpr ⟨hu,huc⟩⟩
  obtain ⟨ht,htc⟩ := mem_powersetCard.mp ht
  refine ⟨T,ht,htc,fun i hi => charge_condition (hs.subset (ht.trans hr)) hi ?_⟩
  let V := T.erase i
  let W := R \ V
  have hvr : V ⊆ R := (erase_subset _ _).trans ht
  have hv : V.card = D := by rw [card_erase_of_mem hi,htc]; omega
  have hw : S.card ≤ 8*W.card := by
    rw [card_sdiff_of_subset hvr]
    omega
  have hpos : 0 < W.card := by omega
  have h₁ : (W.card:ℝ)*charge V i ≤ (D:ℝ)*(2*S.card*A) := by
    calc
      _ = ∑ _j ∈ W, charge V i := by simp
      _ ≤ ∑ j ∈ W, charge V j := sum_le_sum (optimal_row ht htc hmin hi)
      _ = ∑ j ∈ V, charge W j := by
        unfold charge
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => loss_symm k j
      _ ≤ ∑ _j ∈ V, 2*S.card*A := by
        refine sum_le_sum fun j hj => le_trans ?_ (hb j (hvr hj))
        exact sum_le_sum_of_subset_of_nonneg (show W ⊆ S from sdiff_subset.trans hr)
          fun _ hk _ => loss_nonneg hs (hr (hvr hj)) hk
      _ = _ := by rw [sum_const,nsmul_eq_mul,hv]
  apply le_of_mul_le_mul_left _ (show 0 < (W.card:ℝ) by positivity)
  refine h₁.trans ?_
  have h₂ : (S.card:ℝ) ≤ 8*W.card := by exact_mod_cast hw
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (D:ℝ)*A by positivity)]

theorem robust_of_energy (hs : proper S) (ha : 0 < A) (hd : 8*D < S.card)
    (he : energy S ≤ (S.card:ℝ)^2*A) :
    robust S D (S.card/4+1) (Real.exp (16*D*A)) := by
  intro Z hz hZ
  obtain ⟨R,hr,hc,hb⟩ := trim hs ha (by omega) he
  have hcard : S.card ≤ 4*(R \ Z).card := by
    have h : R.card ≤ (R \ Z).card + Z.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨T,ht,hu⟩ := select hs ha (show R \ Z ⊆ S from sdiff_subset.trans hr)
    hcard hd (fun j hj => hb j (mem_sdiff.mp hj).1)
  exact ⟨T,ht.trans (sdiff_subset_sdiff hr (Subset.refl _)),hu⟩

end HeckeShadow.Jacobi
