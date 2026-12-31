import Conjectures.TriangleLogSaving.Dc09.Mesh
import Conjectures.TriangleLogSaving.Dc09.Contact

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology
open Wdg Lanes

private theorem rateOne {K i : ℕ} (hk : 1 ≤ K) (hi : i ≤ 2*K) (x y : ℕ) :
    1 ≤ rateR K i x y := by
  obtain ⟨hl, hu⟩ := (ar hk hi).2.2
  unfold rateR
  split
  · apply (le_div_iff₀ (by linarith : 0 < r K i)).mpr
    linarith
  · exact le_rfl

private theorem endCharge {K M i : ℕ} (hk : 1 ≤ K) (hi : i ≤ 2*K)
    (f : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) [DecidableRel P] (F : ℕ → ℕ → ℝ)
    (p : ℕ × ℕ → ℕ × ℕ) (hp : Set.InjOn p (↑(range M ×ˢ range (K^2))))
    (h : ∀ x < M, ∀ y < K^2, P x y →
      let z := p (x,y)
      (Permit K M i z.1 z.2 ∧ avoid K i z.1 z.2) ∧
      F x y ≤ rateR K i z.1 z.2 * max (f i z.1 - f (i+1) z.2) 0) :
    (∑ x ∈ range M, ∑ y ∈ range (K^2), if P x y then F x y else 0) ≤ feesR K M i f := by
  let s := (range M ×ˢ range (K^2)).filter fun z => P z.1 z.2
  let w := fun z : ℕ × ℕ => rateR K i z.1 z.2 * max (f i z.1 - f (i+1) z.2) 0
  have sub : s.image p ⊆ nets K M i := by
    intro z hz
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hz
    simp only [s, mem_filter, mem_product, mem_range] at hxy
    have hh := (h x hxy.1.1 y hxy.1.2 hxy.2).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hh.1.1.trans hh.1.2.1),
      mem_range.mpr hh.1.2.1⟩, hh⟩
  calc
    _ = ∑ z ∈ s, F z.1 z.2 := by
      unfold s
      rw [sum_filter, sum_product]
    _ ≤ ∑ z ∈ s, w (p z) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ hxy
      simp only [s, mem_filter, mem_product, mem_range] at hxy
      exact (h x hxy.1.1 y hxy.1.2 hxy.2).2
    _ = ∑ z ∈ s.image p, w z :=
      (sum_image (hp.mono (show (s : Set (ℕ × ℕ)) ⊆ _ from
        fun _ hz => (mem_filter.mp hz).1))).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro z _ _
      exact mul_nonneg (zero_le_one.trans (rateOne hk hi _ _)) (le_max_right _ _)

private theorem billGoal {K M : ℕ} {u : ℝ} (hu : 0 < u) (F : ℕ → ℝ)
    (h : (1/2-2*u)*(M:ℝ)^2 ≤ bill (K^2) M F) :
    target K M u ≤ ∑ x ∈ range M, ∑ y ∈ range (K^2),
      if x < y ∧ y < M then (9/2:ℝ)*(1-F y) else 0 := by
  refine (min_le_left _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 9/2)
  simp only [bill, mul_sum, mul_ite, mul_zero] at hh
  linarith only [hh, mul_nonneg hu.le (sq_nonneg (M:ℝ))]

private theorem gateGoal {K M : ℕ} {u : ℝ} (hu : 0 < u) :
    target K M u ≤ 10*(K:ℝ)^3 := by
  refine (min_le_right _ _).trans ?_
  have h : 0 ≤ (K:ℝ)^3 := by positivity
  linarith only [h, mul_nonneg hu.le h, sq_nonneg (K:ℝ)]

theorem billEnd {K M : ℕ} (hk : 1000000 ≤ K) {u : ℝ} (hu : 0 < u) (hs : u ≤ 1/100000)
    (hl : 1000*K ≤ u^2*M) (hm : (M:ℝ) ≤ u*(K:ℝ)^2)
    (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = 0 ∨ f i j = 1)
    (h0 : ∀ j, f 0 j = 1) (hn : ∀ j, f (2*K+1) j = 0) :
    ((1-2*u)*(K:ℝ)^2 ≤ ∑ j ∈ range (K^2), f 2 j) ∧
    ((∑ j ∈ range (K^2), f (2*K-1) j) ≤ 2*u*(K:ℝ)^2) ∨
    ∃ i ≤ 2*K, target K M u ≤ feesR K M i f := by
  have hK : 1 ≤ K := by omega
  have ht : M ≤ K^2 := by
    have hh := hm.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
    exact_mod_cast hh
  have b (i j : ℕ) : 0 ≤ f i j ∧ f i j ≤ 1 := by
    rcases hf i j with e | e <;> simp [e]
  let R := fun i j => 1 - f i (K^2-1-j)
  have br (i j : ℕ) : 0 ≤ R i j ∧ R i j ≤ 1 := by
    unfold R
    constructor <;> linarith [b i (K^2-1-j)]
  have cr (i j : ℕ) : R i j = 0 ∨ R i j = 1 := by
    rcases hf i (K^2-1-j) with e | e <;> simp [R, e]
  let p := fun z : ℕ × ℕ => (K^2-1-z.2, K^2-1-z.1)
  have hp : Set.InjOn p (↑(range M ×ˢ range (K^2))) := by
    rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab he
    simp only [mem_coe, mem_product, mem_range, p, Prod.mk.injEq] at hxy hab he ⊢
    omega
  have hidx : 2*K-1+1 = 2*K := by omega
  refine or_iff_not_imp_right.mpr fun hno => ?_
  constructor
  · rcases contact K M hk u hu hs hl hm (f 1) (f 2) (fun j _ => b 1 j)
      (fun j _ => b 2 j) (fun j _ => hf 1 j) (fun j _ => hf 2 j) with h | h | h
    · exact h
    · exfalso
      refine hno ⟨0, by omega, (billGoal hu _ h).trans ?_⟩
      refine endCharge hK (by omega) f (fun x y => x < y ∧ y < M)
        (fun _ y => 9/2*(1-f 1 y)) id (Set.injOn_id _) ?_
      intro x hx y hy hxy
      refine ⟨by simp only [id, Permit, avoid]; omega, ?_⟩
      simp only [id, rateR, near, true_or, ite_true, (re K hK).1, h0,
        zero_add, max_eq_left (sub_nonneg.mpr (b 1 y).2)]
      norm_num
    · exfalso
      refine hno ⟨1, by omega, (gateGoal hu).trans (h.trans ?_)⟩
      refine endCharge hK (by omega) f (fun _ y => M ≤ y)
        (fun x y => max (f 1 x - f 2 y) 0) id (Set.injOn_id _) ?_
      intro x hx y hy hxy
      refine ⟨by simp only [id, Permit, avoid]; omega, ?_⟩
      exact le_mul_of_one_le_left (le_max_right _ _) (rateOne hK (by omega) _ _)
  · rcases contact K M hk u hu hs hl hm (R (2*K)) (R (2*K-1)) (fun j _ => br _ j)
      (fun j _ => br _ j) (fun j _ => cr _ j) (fun j _ => cr _ j) with h | h | h
    · unfold R at h
      rw [sum_sub_distrib, sum_range_reflect, sum_const, card_range, nsmul_eq_mul,
        mul_one, Nat.cast_pow] at h
      linarith only [h]
    · exfalso
      refine hno ⟨2*K, le_rfl, (billGoal hu _ h).trans ?_⟩
      refine endCharge hK le_rfl f (fun x y => x < y ∧ y < M)
        (fun _ y => 9/2*(1-R (2*K) y)) p hp ?_
      intro x hx y hy hxy
      refine ⟨by simp only [p, Permit, avoid]; omega, ?_⟩
      simp only [p, R, rateR, near, true_or, or_true, ite_true, (re K hK).2,
        hn, sub_zero, max_eq_left (b (2*K) _).1, sub_sub_cancel]
      norm_num
    · exfalso
      refine hno ⟨2*K-1, by omega, (gateGoal hu).trans (h.trans ?_)⟩
      refine endCharge hK (by omega) f (fun _ y => M ≤ y)
        (fun x y => max (R (2*K) x - R (2*K-1) y) 0) p hp ?_
      intro x hx y hy hxy
      refine ⟨by simp only [p, Permit, avoid]; omega, ?_⟩
      simp only [p, R, hidx, sub_sub_sub_cancel_left]
      exact le_mul_of_one_le_left (le_max_right _ _) (rateOne hK (by omega) _ _)

end Dike
