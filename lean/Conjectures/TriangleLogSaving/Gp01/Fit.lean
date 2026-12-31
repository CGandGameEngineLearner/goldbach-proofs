import Conjectures.TriangleLogSaving.Gp01.Accurate
import Conjectures.TriangleLogSaving.Gp01.Window

open Finset Filter Real
open scoped Classical
noncomputable section
namespace ConeM

theorem fit (a r c d δ : ℝ) (ha : 0 < a) (hr : 1/2 ≤ r) (hr2 : r ≤ 2)
    (hc : 1/4 ≤ c) (h : c < d) (hd : d ≤ 1) (he : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ p ∈ slab c d x,
      let w := wid a r x p
      let B := len a r x p
      1 ≤ p ∧ 1 ≤ w ∧ 1 ≤ δ*w ∧
      (∀ i : ℕ, i ≤ B → Fine (Real.log x / 2) (Ico p (p+i)) (δ*w)) ∧
      (∀ q ∈ Ico p (p+B), Fine (Real.log x) (strip p B q) (δ*p*w)) := by
  filter_upwards [accurate a (δ/16) ha (by positivity),
    (dTop a ha).eventually (eventually_ge_atTop 2),
    dsmall a (1/4) (by norm_num), dsmall a (δ/4) (by positivity)] with x H hD hs ht
  intro p hp
  let w := wid a r x p
  let B := len a r x p
  obtain ⟨h1,h2⟩ := (slab_iff c d x p (by linarith) (by linarith)).mp hp
  have hlo : (x:ℝ)/4 < (p:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) x)]
  have hhi : (p:ℝ)^2 ≤ x := by nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) x)]
  have hl : sqrt x / 2 < (p:ℝ) := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) x), sqrt_nonneg x]
  have hu := Real.le_sqrt (Nat.cast_nonneg (α := ℝ) p)
    (Nat.cast_nonneg (α := ℝ) x) |>.mpr hhi
  have hp0 : 0 < (p:ℝ) := by linarith [sqrt_nonneg x]
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  have hD0 : 0 < D a x := by linarith
  have hw : w * D a x = (p:ℝ) * r := div_mul_cancel₀ _ hD0.ne'
  have hlow : sqrt x / 4 ≤ w * D a x := by nlinarith
  have hw1 : 1 ≤ w := by
    apply le_of_mul_le_mul_right _ hD0
    linarith
  have hw2 : 1 ≤ δ*w := by
    apply le_of_mul_le_mul_right _ hD0
    nlinarith [mul_le_mul_of_nonneg_left hlow he.le]
  have hw3 : w ≤ p := by
    apply le_of_mul_le_mul_right _ hD0
    nlinarith
  have hB : (B:ℝ) ≤ w := Nat.floor_le (by linarith : 0 ≤ w)
  have hb : B ≤ p := by exact_mod_cast hB.trans hw3
  refine ⟨hp1, hw1, hw2, ?_, ?_⟩
  · intro i hi
    have eq : Ioc (p-1) (p+i-1) = Ico p (p+i) := by
      ext k
      simp only [mem_Ioc, mem_Ico]
      omega
    have HH := H (p-1) (p+i-1) (sqrt x) (log x/2) (.inl ⟨rfl,rfl⟩)
    rw [eq] at HH
    have hi' : (i:ℝ) ≤ B := by exact_mod_cast hi
    apply le_trans (HH ?_)
    · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have hz : sqrt x / D a x ≤ 4 * w := (div_le_iff₀ hD0).mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (show (i:ℝ) + sqrt x / D a x ≤ 16*w
        by linarith) he.le]
    · intro k hk
      obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
      have hk3 : (p:ℝ) ≤ k := by exact_mod_cast hk1
      have hk4 : (k:ℝ) < p + (i:ℝ) := by exact_mod_cast hk2
      constructor <;> linarith [sqrt_nonneg x]
  · intro q hq
    obtain ⟨hq1,hq2⟩ := mem_Ico.mp hq
    have hq3 : p^2 ≤ p*q := by rw [sq]; gcongr
    have hq4 : 2*p*(p+B)-p*q-p*q ≤ 2*p*B := by
      have heq : 2*p*(p+B) = 2*p^2 + 2*p*B := by ring
      omega
    have HH := H (p*q) (2*p*(p+B)-p*q) x (log x) (.inr ⟨rfl,rfl⟩)
    apply le_trans (HH ?_)
    · rw [Nat.card_Ioc]
      have hc' : ((2*p*(p+B)-p*q-p*q:ℕ):ℝ) ≤ 2*(p:ℝ)*w := by
        apply le_trans (Nat.cast_le.mpr hq4)
        push_cast
        gcongr
      have hz : (x:ℝ) / D a x ≤ 8*p*w := by
        apply (div_le_iff₀ hD0).mpr
        nlinarith only [hlo, congrArg (fun y => (p:ℝ)*y) hw,
          mul_le_mul_of_nonneg_left hr (sq_nonneg (p:ℝ))]
      have hle : ((2*p*(p+B)-p*q-p*q:ℕ):ℝ) + x / D a x ≤ 16*p*w := by
        nlinarith [mul_nonneg hp0.le (show 0 ≤ w by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left hle he.le]
    · intro k hk
      obtain ⟨hk1,hk2⟩ := mem_Ioc.mp hk
      have hk3 : (p:ℝ)^2 < k := by exact_mod_cast hq3.trans_lt hk1
      have hk4 : k ≤ 4*p^2 := calc
        k ≤ 2*p*(p+B) := hk2.trans (Nat.sub_le _ _)
        _ ≤ 2*p*(p+p) := by gcongr
        _ = _ := by ring
      have hk5 : (k:ℝ) ≤ 4*(p:ℝ)^2 := by exact_mod_cast hk4
      constructor <;> linarith

end ConeM
