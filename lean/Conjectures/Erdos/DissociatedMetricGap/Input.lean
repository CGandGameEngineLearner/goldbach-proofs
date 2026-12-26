import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Range
import Conjectures.Erdos.DissociatedMetricGap.Rounding

open Finset
open scoped Classical
noncomputable section
namespace Gap963

def Separated (δ : ℝ) (S : Finset ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|

def Stable (δ : ℝ) (S : Finset ℝ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, U ≠ V → δ ≤ |U.sum id - V.sum id|

private theorem input_side (S : Finset ℝ) {δ : ℝ} (hp : 0 < δ) :
    ∃ (r : ℝ) (A : Finset ℝ), |r| * δ = 1 ∧ A ⊆ S ∧ S.card ≤ 2*A.card ∧
      ∀ x ∈ A, 0 ≤ r*x := by
  have hsum := card_filter_add_card_filter_not (s := S) (fun x => 0 ≤ x)
  by_cases h : S.card ≤ 2*(S.filter (fun x => 0 ≤ x)).card
  · refine ⟨δ⁻¹, S.filter (fun x => 0 ≤ x), ?_, filter_subset _ _, h, ?_⟩
    · rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    · exact fun x hx => mul_nonneg (inv_pos.mpr hp).le (mem_filter.mp hx).2
  · refine ⟨-δ⁻¹, S.filter (fun x => ¬ 0 ≤ x), ?_, filter_subset _ _, by omega, ?_⟩
    · rw [abs_neg, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    · intro x hx
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_pos.mpr hp).le)
        (le_of_not_ge (mem_filter.mp hx).2)

-- At most one point per unit bin. Equal residues modulo 65 leave a gap of 64.
private theorem input_thin {δ : ℝ} (S : Finset ℝ) (hp : 0 < δ) (hs : Separated δ S)
    (hn : 512 ≤ S.card) :
    ∃ (r : ℝ) (B : Finset ℝ), |r| * δ = 1 ∧ B ⊆ S ∧ S.card ≤ 512*B.card ∧
      (∀ x ∈ B, 64 ≤ r*x) ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → r*x + 64 ≤ r*y ∨ r*y + 64 ≤ r*x := by
  obtain ⟨r, A, hr, hA, hsize, ha⟩ := input_side S hp
  let n := fun x : ℝ => ⌊r*x⌋₊
  have hlo : ∀ x ∈ A, (n x : ℝ) ≤ r*x := fun x hx => Nat.floor_le (ha x hx)
  have hhi : ∀ x, r*x < (n x : ℝ) + 1 := fun x => Nat.lt_floor_add_one _
  have hinj : Set.InjOn n (A : Set ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have hgap : 1 ≤ |r*x - r*y| := by
      rw [← mul_sub, abs_mul, ← hr]
      exact mul_le_mul_of_nonneg_left (hs x (hA hx) y (hA hy) hne) (abs_nonneg r)
    have he : (n x : ℝ) = n y := congrArg Nat.cast hxy
    apply not_lt_of_ge hgap
    exact abs_lt.mpr ⟨by linarith [hlo x hx, hhi y], by linarith [hlo y hy, hhi x]⟩
  let C := A.filter (fun x => 64 ≤ n x)
  have hsmall : (A.filter (fun x => ¬ 64 ≤ n x)).card ≤ 64 := by
    rw [← card_range 64]
    apply card_le_card_of_injOn n
    · intro x hx
      exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hx).2)
    · intro x hx y hy hxy
      exact hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
  have hcount : (range 65).card * ((S.card + 511) / 512) ≤ C.card := by
    have hsum := card_filter_add_card_filter_not (s := A) (fun x => 64 ≤ n x)
    rw [card_range]
    unfold C
    omega
  have hmap : ∀ x ∈ C, n x % 65 ∈ range 65 :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmap
    (nonempty_range_iff.mpr (by decide)) hcount
  let B := C.filter (fun x => n x % 65 = b)
  have hBA : B ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨r, B, hr, hBA.trans hA, ?_, ?_, ?_⟩
  · change (S.card + 511) / 512 ≤ B.card at hb
    omega
  · intro x hx
    have hl : 64 ≤ n x := (mem_filter.mp (mem_filter.mp hx).1).2
    exact le_trans (by exact_mod_cast hl : (64 : ℝ) ≤ n x) (hlo x (hBA hx))
  · intro x hx y hy hne
    have e₁ : n x % 65 = b := (mem_filter.mp hx).2
    have e₂ : n y % 65 = b := (mem_filter.mp hy).2
    have hdiff : n x ≠ n y := fun e => hne (hinj (hBA hx) (hBA hy) e)
    rcases (show n x + 65 ≤ n y ∨ n y + 65 ≤ n x by omega) with h | h
    · left
      have he : (n x : ℝ) + 65 ≤ n y := by exact_mod_cast h
      linarith [hhi x, hlo y (hBA hy)]
    · right
      have he : (n y : ℝ) + 65 ≤ n x := by exact_mod_cast h
      linarith [hhi y, hlo x (hBA hx)]

-- The total rounding error is at most the number of chosen labels.
private theorem input_guard {I : Type} [Fintype I] {δ c : ℝ} {h : ℕ}
    (hc : |c| * δ = (h : ℝ) + 1) (hI : Fintype.card I = h)
    (x : I → ℕ) (y : I → ℝ) (ha : ∀ i, |(x i : ℝ) - c*y i| ≤ 1)
    (hg : Oz.Guard (2*(h+1)) x) :
    ∀ e : I → ℤ, (∀ i, |e i| ≤ 1) → |∑ i, (e i : ℝ)*y i| < δ → e = 0 := by
  intro e he hsmall
  apply hg e he
  have herr : |∑ i, (e i : ℝ)*((x i : ℝ) - c*y i)| ≤ (h : ℝ) := by
    calc
      _ ≤ ∑ i, |(e i : ℝ)*((x i : ℝ) - c*y i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : I, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        have hei : |(e i : ℝ)| ≤ 1 := by exact_mod_cast he i
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hei (abs_nonneg _)).trans (by simpa using ha i)
      _ = _ := by simp [hI]
  have hscale : |c * ∑ i, (e i : ℝ)*y i| ≤ (h : ℝ) + 1 := by
    rw [abs_mul, ← hc]
    exact mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg c)
  have heq : ((∑ i, e i * (x i : ℤ)) : ℝ) =
      (∑ i, (e i : ℝ)*((x i : ℝ) - c*y i)) + c * ∑ i, (e i : ℝ)*y i := by
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hle : |((∑ i, e i * (x i : ℤ)) : ℝ)| ≤ ((2*(h+1) : ℕ) : ℝ) := by
    rw [heq]
    have hb := (abs_add_le _ _).trans (add_le_add herr hscale)
    push_cast
    linarith
  exact_mod_cast hle

private theorem input_recover {I : Type} [Fintype I] {δ : ℝ} (hp : 0 < δ)
    (y : I → ℝ)
    (hg : ∀ e : I → ℤ, (∀ i, |e i| ≤ 1) → |∑ i, (e i : ℝ)*y i| < δ → e = 0) :
    (univ.image y).card = Fintype.card I ∧ Stable δ (univ.image y) := by
  have hsub : ∀ A B : Finset I, |(∑ i ∈ A, y i) - (∑ i ∈ B, y i)| < δ → A = B := by
    intro A B hnear
    let e := fun i : I => (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then 1 else 0)
    have he : ∀ i, |e i| ≤ 1 := by
      intro i
      unfold e
      split_ifs <;> norm_num
    have heq (i : I) : (e i : ℝ) * y i =
        (if i ∈ A then y i else 0) - (if i ∈ B then y i else 0) := by
      unfold e
      split_ifs <;> simp
    have hz : e = 0 := hg e he (by
      simp only [heq, sum_sub_distrib, sum_ite_mem, univ_inter]
      exact hnear)
    ext i
    have hi := congrFun hz i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [e, hA, hB] at hi ⊢
  have hinj : Function.Injective y := by
    intro i j hij
    have h := hsub {i} {j} (by simpa [hij] using hp)
    simpa using h
  refine ⟨by rw [card_image_of_injective _ hinj, card_univ], ?_⟩
  intro U hU V hV hne
  obtain ⟨A, _, rfl⟩ := subset_image_iff.mp hU
  obtain ⟨B, _, rfl⟩ := subset_image_iff.mp hV
  apply le_of_not_gt
  intro h
  rw [sum_image hinj.injOn, sum_image hinj.injOn] at h
  exact hne (congrArg (Finset.image y) (hsub A B h))

theorem discretize {δ : ℝ} (S : Finset ℝ) (h : ℕ) (hp : 0 < δ) (hs : Separated δ S)
    (hn : 512 ≤ S.card) :
    ∃ (K : ℕ) (T : Finset ℕ), 0 < K ∧ Clear K T ∧ S.card ≤ 512*T.card ∧
      (∀ (I : Type) (_ : Fintype I), Fintype.card I = h →
        ∀ x : I → ℕ, (∀ i, x i ∈ T) → Oz.Guard K x →
        ∃ U ⊆ S, U.card = h ∧ Stable δ U) := by
  obtain ⟨r, B, hr, hB, hcard, hfirst, hgap⟩ := input_thin S hp hs hn
  let K := 2*(h+1)
  let c := ((h : ℝ) + 1)*r
  let z := fun x : ℝ => ⌊c*x⌋₊
  have hk : 0 < K := by unfold K; omega
  have hc : |c| * δ = (h : ℝ) + 1 := by
    rw [show c = ((h : ℝ) + 1)*r from rfl, abs_mul, mul_assoc, hr, mul_one,
      abs_of_nonneg (by positivity)]
  have hc' (x : ℝ) : c*x = ((h : ℝ) + 1)*(r*x) := mul_assoc _ _ _
  have hpos : 0 ≤ (h : ℝ) + 1 := by positivity
  have hnonneg (x : ℝ) (hx : x ∈ B) : 0 ≤ c*x := by
    rw [hc']
    exact mul_nonneg hpos (by linarith [hfirst x hx])
  have hbot : ∀ x ∈ B, 32*K ≤ z x := by
    intro x hx
    apply Nat.le_floor
    rw [hc']
    unfold K
    push_cast
    linarith [mul_le_mul_of_nonneg_left (hfirst x hx) hpos]
  have hstep (x y : ℝ) (hx : x ∈ B) (hxy : r*x + 64 ≤ r*y) :
      z x + 32*K ≤ z y := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    refine le_trans (add_le_add_left (Nat.floor_le (hnonneg x hx)) _) ?_
    rw [hc', hc']
    unfold K
    push_cast
    linarith [mul_le_mul_of_nonneg_left hxy hpos]
  have hspace (x y : ℝ) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
      z x + 32*K ≤ z y ∨ z y + 32*K ≤ z x :=
    (hgap x hx y hy hne).imp (hstep x y hx) (hstep y x hy)
  have hinj : Set.InjOn z (B : Set ℝ) := by
    intro x hx y hy he
    by_contra hne
    have := hspace x y hx hy hne
    omega
  refine ⟨K, B.image z, hk, ?_, ?_, ?_⟩
  · constructor
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact hbot a ha
    · intro x hx y hy hlt
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      have hne : a ≠ b := fun e => hlt.ne (congrArg z e)
      have := hspace a b ha hb hne
      omega
  · rw [card_image_iff.mpr hinj]
    exact hcard
  · intro I inst hI x hx hg
    choose y hy hxy using fun i => mem_image.mp (hx i)
    have herr : ∀ i, |(x i : ℝ) - c*y i| ≤ 1 := by
      intro i
      rw [← hxy i, abs_le]
      have hl : (z (y i) : ℝ) ≤ c*y i := Nat.floor_le (hnonneg _ (hy i))
      have hu : c*y i < (z (y i) : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor <;> linarith
    obtain ⟨hsize, hstable⟩ := input_recover hp y (input_guard hc hI x y herr hg)
    refine ⟨univ.image y, ?_, hsize.trans hI, hstable⟩
    exact image_subset_iff.mpr fun i _ => hB (hy i)

end Gap963
end
