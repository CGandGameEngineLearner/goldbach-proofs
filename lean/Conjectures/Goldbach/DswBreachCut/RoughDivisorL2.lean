import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand.Setup

section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswBreach.RoughL2

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet DswLeastPrime
open UniqueFactorizationMonoid (squarefree_iff_nodup_normalizedFactors)

def tauSum (y d : ℕ) : ℝ :=
  ∑ F ∈ Pattern.Degree.modelSet y d, (2 : ℝ) ^ (factors F).card

def tau2Sum (y d : ℕ) : ℝ :=
  ∑ F ∈ Pattern.Degree.modelSet y d, (4 : ℝ) ^ (factors F).card

theorem modelSet_subset_support (y d : ℕ) :
    Pattern.Degree.modelSet y d ⊆ Slice.support y d := by
  intro F hF
  obtain ⟨hm, hd, hr, _⟩ := Pattern.Degree.mem_modelSet.mp hF
  exact mem_filter.mpr ⟨mem_monics.mpr ⟨hm, hd⟩, hr⟩

theorem support_sqfree_subset_modelSet (y d : ℕ) :
    (Slice.support y d).filter Squarefree ⊆ Pattern.Degree.modelSet y d := by
  intro F hF
  obtain ⟨hFs, hsq⟩ := mem_filter.mp hF
  obtain ⟨hFm, hr⟩ := mem_filter.mp hFs
  obtain ⟨hm, hd⟩ := mem_monics.mp hFm
  exact Pattern.Degree.mem_modelSet.mpr
    ⟨hm, hd, hr, (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq⟩

theorem modelSet_card_zero (y : ℕ) :
    ((Pattern.Degree.modelSet y 0).card : ℝ) ≤ 1 := by
  have hsub : Pattern.Degree.modelSet y 0 ⊆ monics 0 := fun F hF =>
    (mem_filter.mp (modelSet_subset_support y 0 hF)).1
  have h1 : (Pattern.Degree.modelSet y 0).card ≤ (monics 0).card := card_le_card hsub
  rw [card_monics, pow_zero] at h1
  exact_mod_cast h1

theorem modelSet_card_pos {y d : ℕ} (hy : 0 < y) (hd : 0 < d) :
    ((Pattern.Degree.modelSet y d).card : ℝ) ≤ (𝓺 : ℝ) ^ d / (y : ℝ) :=
  (Nat.cast_le.mpr (card_le_card (modelSet_subset_support y d))).trans (Slice.support_size hy hd)

theorem tauSum_zero (y : ℕ) : tauSum y 0 ≤ 1 := by
  unfold tauSum
  have hpt : ∀ F ∈ Pattern.Degree.modelSet y 0, (2 : ℝ) ^ (factors F).card ≤ 1 := by
    intro F hF
    obtain ⟨hm, hd, _, _⟩ := Pattern.Degree.mem_modelSet.mp hF
    have hfc : (factors F).card ≤ 0 := (factors_card hm.ne_zero).trans hd.le
    have h0 : (factors F).card = 0 := Nat.eq_zero_of_le_zero hfc
    rw [h0, pow_zero]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact modelSet_card_zero y

theorem tauSum_le_conv (y d : ℕ) :
    tauSum y d ≤
      ∑ i ∈ range (d + 1),
        ((Pattern.Degree.modelSet y i).card : ℝ) *
          ((Pattern.Degree.modelSet y (d - i)).card : ℝ) := by
  have hrew : tauSum y d =
      ∑ F ∈ Pattern.Degree.modelSet y d, ∑ _S ∈ (factors F).powerset, (1 : ℝ) := by
    unfold tauSum
    refine sum_congr rfl fun F _ => ?_
    rw [sum_const, card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [hrew, Pattern.Degree.split_model y d (fun _ _ => (1 : ℝ))]
  refine sum_le_sum fun i _ => ?_
  have hinner : ∀ A ∈ Pattern.Degree.modelSet y i,
      (∑ _B ∈ (Pattern.Degree.modelSet y (d - i)).filter (fun B => Disjoint (factors A) (factors B)),
        (1 : ℝ)) ≤ ((Pattern.Degree.modelSet y (d - i)).card : ℝ) := by
    intro A _
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_filter_le _ _
  refine (sum_le_sum hinner).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

theorem conv_step_bound {g : ℕ → ℝ} {C : ℝ} {y d : ℕ}
    (hy : 0 < y) (hd : 0 < d) (hC : 0 ≤ C)
    (hg0 : g 0 ≤ 1)
    (hgp : ∀ i, 0 < i → i ≤ d → g i ≤ C * (𝓺 : ℝ) ^ i / (y : ℝ))
    (hgnn : ∀ i, 0 ≤ g i) :
    (∑ i ∈ range (d + 1), g i * g (d - i)) ≤
      (2 * C + C ^ 2 * ((d : ℝ) / (y : ℝ))) * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have h0_mem : 0 ∈ range (d + 1) := mem_range.mpr (Nat.succ_pos d)
  rw [← add_sum_erase _ _ h0_mem]
  have hd_mem : d ∈ (range (d + 1)).erase 0 :=
    mem_erase.mpr ⟨hd.ne', mem_range.mpr (Nat.lt_succ_self d)⟩
  rw [← add_sum_erase _ _ hd_mem]
  have hterm0 : g 0 * g (d - 0) ≤ C * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by
    rw [Nat.sub_zero]
    calc
      g 0 * g d ≤ 1 * (C * (𝓺 : ℝ) ^ d / (y : ℝ)) :=
        mul_le_mul hg0 (hgp d hd le_rfl) (hgnn d) zero_le_one
      _ = C * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by ring
  have htermd : g d * g (d - d) ≤ C * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by
    rw [Nat.sub_self]
    calc
      g d * g 0 ≤ (C * (𝓺 : ℝ) ^ d / (y : ℝ)) * 1 :=
        mul_le_mul (hgp d hd le_rfl) hg0 (hgnn 0) (by positivity)
      _ = C * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by ring
  let mid := ((range (d + 1)).erase 0).erase d
  have hmid_pt : ∀ i ∈ mid,
      g i * g (d - i) ≤ C ^ 2 * ((𝓺 : ℝ) ^ d / (y : ℝ) ^ 2) := by
    intro i hi
    obtain ⟨hne_d, hi0⟩ := mem_erase.mp hi
    obtain ⟨hne_0, hir⟩ := mem_erase.mp hi0
    have hi_lt : i < d := by have := mem_range.mp hir; omega
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hne_0
    have hdi_pos : 0 < d - i := by omega
    have h1 := hgp i hi_pos hi_lt.le
    have h2 := hgp (d - i) hdi_pos (Nat.sub_le d i)
    calc
      g i * g (d - i) ≤ (C * (𝓺 : ℝ) ^ i / (y : ℝ)) * (C * (𝓺 : ℝ) ^ (d - i) / (y : ℝ)) :=
        mul_le_mul h1 h2 (hgnn _) (by positivity)
      _ = C ^ 2 * (((𝓺 : ℝ) ^ i * (𝓺 : ℝ) ^ (d - i)) / (y : ℝ) ^ 2) := by ring
      _ = C ^ 2 * ((𝓺 : ℝ) ^ d / (y : ℝ) ^ 2) := by
        rw [← pow_add, Nat.add_sub_of_le hi_lt.le]
  have hmid_card : (mid.card : ℝ) ≤ (d : ℝ) := by
    have hsub : mid ⊆ Ico 1 d := by
      intro i hi
      obtain ⟨hne_d, hi0⟩ := mem_erase.mp hi
      obtain ⟨hne_0, hir⟩ := mem_erase.mp hi0
      have := mem_range.mp hir
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hnat : mid.card ≤ d := (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    exact_mod_cast hnat
  have hmid_sum : (∑ i ∈ mid, g i * g (d - i)) ≤
      (C ^ 2 * ((d : ℝ) / (y : ℝ))) * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by
    refine (sum_le_sum hmid_pt).trans ?_
    rw [sum_const, nsmul_eq_mul]
    calc
      (mid.card : ℝ) * (C ^ 2 * ((𝓺 : ℝ) ^ d / (y : ℝ) ^ 2))
          ≤ (d : ℝ) * (C ^ 2 * ((𝓺 : ℝ) ^ d / (y : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hmid_card (by positivity)
      _ = (C ^ 2 * ((d : ℝ) / (y : ℝ))) * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by ring
  linarith

theorem tauSum_pos_le {y d : ℕ} (hy : 0 < y) (hd : 0 < d) :
    tauSum y d ≤ (2 + (d : ℝ) / (y : ℝ)) * ((𝓺 : ℝ) ^ d / (y : ℝ)) := by
  refine (tauSum_le_conv y d).trans ?_
  have h := conv_step_bound (g := fun i => ((Pattern.Degree.modelSet y i).card : ℝ))
    (C := 1) hy hd zero_le_one (modelSet_card_zero y)
    (fun i hi _ => by simpa only [one_mul] using modelSet_card_pos hy hi)
    (fun _ => Nat.cast_nonneg _)
  refine h.trans_eq ?_
  ring

theorem tau2Sum_le_conv (y d : ℕ) :
    tau2Sum y d ≤ ∑ i ∈ range (d + 1), tauSum y i * tauSum y (d - i) := by
  have hrew : tau2Sum y d =
      ∑ F ∈ Pattern.Degree.modelSet y d,
        ∑ S ∈ (factors F).powerset, (2 : ℝ) ^ S.card * (2 : ℝ) ^ (factors F \ S).card := by
    unfold tau2Sum
    refine sum_congr rfl fun F _ => ?_
    have hpt : ∀ S ∈ (factors F).powerset,
        (2 : ℝ) ^ S.card * (2 : ℝ) ^ (factors F \ S).card = (2 : ℝ) ^ (factors F).card := by
      intro S hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (mem_powerset.mp hS)]
    rw [sum_congr rfl hpt, sum_const, card_powerset, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [hrew, Pattern.Degree.split_model y d (fun S T => (2 : ℝ) ^ S.card * (2 : ℝ) ^ T.card)]
  refine sum_le_sum fun i _ => ?_
  unfold tauSum
  rw [sum_mul]
  refine sum_le_sum fun A _ => ?_
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem tau2Sum_pos_le {y e : ℕ} (hy : 0 < y) (he : 0 < e) :
    tau2Sum y e ≤ (2 + (e : ℝ) / (y : ℝ)) ^ 3 * ((𝓺 : ℝ) ^ e / (y : ℝ)) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  let C : ℝ := 2 + (e : ℝ) / (y : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h := (tau2Sum_le_conv y e).trans
    (conv_step_bound (g := tauSum y) (C := C) hy he hC (tauSum_zero y)
      (fun i hi hie => by
        have h1 := tauSum_pos_le hy hi
        have h2 : 2 + (i : ℝ) / (y : ℝ) ≤ C := by
          dsimp only [C]
          have hie' : (i : ℝ) ≤ (e : ℝ) := by exact_mod_cast hie
          have hdiv : (i : ℝ) / (y : ℝ) ≤ (e : ℝ) / (y : ℝ) :=
            div_le_div_of_nonneg_right hie' hy_pos.le
          linarith
        calc
          tauSum y i ≤ (2 + (i : ℝ) / (y : ℝ)) * ((𝓺 : ℝ) ^ i / (y : ℝ)) := h1
          _ ≤ C * ((𝓺 : ℝ) ^ i / (y : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = C * (𝓺 : ℝ) ^ i / (y : ℝ) := (mul_div_assoc _ _ _).symm)
      (fun i => sum_nonneg fun _ _ => by positivity))
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hd : (e : ℝ) / (y : ℝ) = C - 2 := by dsimp only [C]; ring
  rw [hd]
  have hC2 : 2 ≤ C := by
    dsimp only [C]
    have hdiv_nn : 0 ≤ (e : ℝ) / (y : ℝ) := by positivity
    linarith
  have hdiff : 0 ≤ C ^ 3 - (2 * C + C ^ 2 * (C - 2)) := by
    have hfac : C ^ 3 - (2 * C + C ^ 2 * (C - 2)) = 2 * C * (C - 1) := by ring
    rw [hfac]
    nlinarith
  linarith

theorem support_sqfree_four_pow_le {y e n : ℕ} {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hy : 0 < y) (he0 : 0 < e) (hen : e ≤ n)
    (hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ)) :
    (∑ X ∈ Slice.support y e, if Squarefree X then (4 : ℝ) ^ (factors X).card else 0) ≤
      (64 / κ ^ 4) * ((𝓺 : ℝ) ^ e / (y : ℝ)) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hsub :
      (∑ X ∈ Slice.support y e, if Squarefree X then (4 : ℝ) ^ (factors X).card else 0) ≤
        tau2Sum y e := by
    rw [← sum_filter]
    unfold tau2Sum
    exact sum_le_sum_of_subset_of_nonneg (support_sqfree_subset_modelSet y e)
      fun _ _ _ => by positivity
  refine hsub.trans ((tau2Sum_pos_le hy he0).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hey : (e : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    have hen' : (e : ℝ) ≤ (n : ℝ) := by exact_mod_cast hen
    nlinarith
  have hbase : 2 + (e : ℝ) / (y : ℝ) ≤ 4 / κ := by
    have h2 : (2 : ℝ) ≤ 2 / κ := by rw [le_div_iff₀ hκ0]; nlinarith
    calc
      2 + (e : ℝ) / (y : ℝ) ≤ 2 / κ + 2 / κ := add_le_add h2 hey
      _ = 4 / κ := by ring
  calc
    (2 + (e : ℝ) / (y : ℝ)) ^ 3 ≤ (4 / κ) ^ 3 := pow_le_pow_left₀ (by positivity) hbase 3
    _ = 64 / κ ^ 3 := by ring
    _ ≤ 64 / κ ^ 4 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      calc
        κ ^ 4 = κ ^ 3 * κ := by ring
        _ ≤ κ ^ 3 * 1 := mul_le_mul_of_nonneg_left hκ1 (by positivity)
        _ = κ ^ 3 := mul_one _

end

end DswBreach.RoughL2

end
