import Conjectures.Collatz.InverseSublinearBias.Scales

noncomputable section
open Finset
namespace SubBias

open scoped Classical

def hits (T : Finset ℕ) (v : ℝ) (t d : ℕ) := T.filter (Hit v t d)

def Wide (r : ℕ) (T : Finset ℕ) (W : ℕ) :=
  4*r + T.sup id + 4 ≤ W ∧ (T.card:ℝ)*(largeGap^2/2) ≤ W*((unitGap r)^2/2)

def reward (T : Finset ℕ) (v : ℝ) (t r i : ℕ) : ℝ :=
  ((hits T v t (r+2+i)).card:ℝ)*(largeGap^2/2)

variable {T : Finset ℕ} {s W r t i k d : ℕ} {v x p : ℝ} {b : ℤ}

lemma wide_exists (r : ℕ) (T : Finset ℕ) : ∃ W, Wide r T W := by
  have hp := unitGap_pos r
  obtain ⟨j,hj⟩ := exists_nat_gt (T.card*(largeGap^2/2)/((unitGap r)^2/2))
  refine ⟨4*r+T.sup id+4+j,by omega,?_⟩
  exact ((div_lt_iff₀ (by positivity)).mp hj).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ 4*r+T.sup id+4+j by omega)) (by positivity))

lemma aligned_case (hT : Spaced T) (hw : Wide r T W) (ht : W ≤ t) (hi : i < r-1)
    (hb : (3:ℤ)^(r+2+i) ∣ b) :
    ‖amp 1 (2*W+1) (2^(t-W)*((v+b)/denom r i))‖ ≤
      ↑(2*W+1:ℕ) - reward T v t r i := by
  let d := r+2+i
  let S := hits T v t d
  have ht0 : ∀ l ∈ S, ∃ n, n ≤ turn d+l+2 ∧ turn d+l ≤ n+2 ∧
      Far largeGap (2^(t+n)*(v/3^d)) :=
    fun _ hl => (mem_filter.mp hl).2
  choose! g hg using ht0
  let G := fun l => W + g l
  have inj : Set.InjOn G (↑S) := by
    intro j hj l hl he
    have h1 := hg j hj
    have h2 := hg l hl
    have h3 := hT j (mem_filter.mp hj).1 l (mem_filter.mp hl).1
    have h4 := hT l (mem_filter.mp hl).1 j (mem_filter.mp hj).1
    unfold G at he
    omega
  have hg1 : ∀ l ∈ S, G l+1 < 2*W+1 := by
    intro l hl
    have hu := (hg _ hl).1
    have hv : l ≤ T.sup id := le_sup (f:=id) (mem_filter.mp hl).1
    have hh := hw.1
    have h := turn_le d
    unfold G
    unfold d at *
    omega
  apply debit_from_hits (T:=S) (by omega) largeGap_pos.le inj hg1
  intro l hl
  obtain ⟨a,ha⟩ := hb
  have e : (2:ℝ)^(t-W)*((v+b)/denom r i)*2^(G l) =
      2^(t+g l)*(v/3^d) + (↑(2^(t+g l)*a:ℤ):ℝ) := by
    rw [ha]
    push_cast
    have hv : (2:ℝ)^(t-W)*2^(G l) = 2^(t+g l) := by
      rw [← pow_add,show t-W+G l=t+g l by unfold G; omega]
    rw [mul_right_comm,hv]
    unfold denom d
    field_simp
  rw [e]
  exact (hg l hl).2.2.addZ _

lemma unaligned_case (hw : Wide r T W) (ht : W ≤ t) (hv : Tick v t) (hi : i < r-1)
    (hb : ¬(3:ℤ)^(r+2+i) ∣ b) :
    ‖amp 1 (2*W+1) (2^(t-W)*((v+b)/denom r i))‖ ≤
      ↑(2*W+1:ℕ) - reward T v t r i := by
  have ht' (j : ℕ) (hj : j ∈ range W) :
      Far (unitGap r) ((2:ℝ)^(t-W)*((v+b)/denom r i)*2^j) := by
    rw [mul_right_comm,← pow_add]
    have hh := mem_range.mp hj
    exact (far_offset hb (hv.mono (by omega : t-W+j ≤ t))).weaken
      ((unitGap_le hi).trans (div_le_div_of_nonneg_right (by norm_num) (denom_pos ..).le))
  refine le_trans (debit_from_hits (w:=2*W+1) (T:=range W) (g:=id) (by omega) (unitGap_pos _).le
    (Set.injOn_id _) (fun j hj => by have := mem_range.mp hj; change j+1 < 2*W+1; omega) ht') ?_
  rw [card_range]
  apply sub_le_sub_left
  exact le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_filter_le T (Hit v t (r+2+i)))) (by positivity)) hw.2

lemma hit_rebate (hT : Spaced T) (hw : Wide r T W) (ht : W ≤ t) (hv : Tick v t) :
    Rebate r (t-W) (2*W+1) v (reward T v t r) := by
  refine ⟨fun i => by unfold reward; positivity, fun i hi b => ?_⟩
  by_cases he : (3:ℤ)^(r+2+i) ∣ b
  · exact aligned_case hT hw ht hi he
  exact unaligned_case hw ht hv hi he

def won (p v : ℝ) (s t r l i : ℕ) := if Hit v t (r+2+i) l then bp p s i else 0

variable {a j l B : ℕ}

lemma won_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (v : ℝ) (s t r l i : ℕ) :
    0 ≤ won p v s t r l i := by
  unfold won
  split
  · exact bp_nonneg hp hq ..
  · exact le_rfl

lemma win_pair (hp : 0 < p) (hq : p ≤ 1/2) (hv : Tick v t)
    (hb : j ≤ B) (he : Shift a j l) (hm : (s:ℝ)*p ≤ r)
    (hu : 64*((B:ℝ)+2)^2 ≤ varB p s) :
    1/200 ≤ ∑ i ∈ range (r-1), won p v s t r l i := by
  let S := pool p s (B+2)
  let f := won p v s t r l
  have hq' : p < 1 := by linarith
  have h0 := bp_left hp.le hq'.le (by linarith [Nat.cast_nonneg (α:=ℝ) B] : (1:ℝ) ≤ B+2) hu
  have hy (i : ℕ) (hi : i ∈ S) : i+j < r-1 ∧ (i:ℝ)+j ≤ (s+1:ℝ)*p := by
    have g := (mem_filter.mp hi).2
    have hj : (j:ℝ) ≤ B := by exact_mod_cast hb
    have h : i+j+2 ≤ r := by exact_mod_cast (show (i:ℝ)+j+2 ≤ r by linarith)
    exact ⟨by omega,by linarith⟩
  have hf (i : ℕ) : 0 ≤ f i := won_nonneg hp.le hq'.le ..
  have ht : ∑ i ∈ S, bp p s i ≤ ∑ i ∈ S, (f i + f (i+j)) := by
    apply sum_le_sum
    intro i hi
    rcases hit_pair hv he (r+2+i) with h|h
    · refine le_add_of_le_of_nonneg ?_ (hf _)
      rw [show f i = bp p s i by simp only [f,won,ite_eq_left h]]
    · rw [Nat.add_assoc r.succ.succ i j] at h
      refine le_add_of_nonneg_of_le (hf _) ?_
      rw [show f (i+j) = bp p s (i+j) by simp only [f,won,ite_eq_left h]]
      exact bp_mono hp hq' (by omega) (by rw [Nat.cast_add]; exact (hy i hi).2)
  rw [sum_add_distrib] at ht
  have hs : (∑ i ∈ S, f i) ≤ ∑ i ∈ range (r-1), f i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (by have := (hy i hi).1; omega))
      (fun _ _ _ => hf _)
  have hs' : (∑ i ∈ S, f (i+j)) ≤ ∑ i ∈ range (r-1), f i := by
    have hg : Set.InjOn (fun i => i+j) (↑S) := fun _ _ _ _ h => Nat.add_right_cancel h
    rw [← sum_image hg]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hf _)
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hy l hl).1
  have g := (h0.trans ht).trans (add_le_add hs hs')
  change 1/200 ≤ ∑ i ∈ range (r-1), f i
  linarith only [g]

lemma hits_total (hT : Suitable T B) (hp : 0 < p) (hq : p ≤ 1/2) (hv : Tick v t)
    (hm : (s:ℝ)*p ≤ r) (hu : 64*((B:ℝ)+2)^2 ≤ varB p s) :
    T.card*(1/200)*(largeGap^2/2) ≤ winning p r s (reward T v t r) := by
  have e (i : ℕ) : bp p s i * reward T v t r i =
      (∑ l ∈ T, won p v s t r l i)*(largeGap^2/2) := by
    simp only [reward,hits,won,← sum_filter,sum_const,nsmul_eq_mul]
    ring
  unfold winning
  simp_rw [e,← sum_mul]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l hl
  obtain ⟨a,j,hj,he⟩ := hT.2 l hl
  exact win_pair hp hq hv hj he hm hu

lemma hits_pay (hr : 29 ≤ r) (hT : Suitable T B) (hw : Wide r T W) (hp : 0 < p)
    (hq : p ≤ 1/2) (hw' : p*↑(2*W+1:ℕ) ≤ 1/2)
    (ht : Tick (residual x) t) (hm : (t:ℝ)*p ≤ r)
    (hu : 128*((B:ℝ)+2)^2+1 ≤ t*p) (n : ℕ) :
    U p r n 1 x + (p/200)*(T.card*(1/200)*(largeGap^2/2)) ≤
      1 + windowToll r (2*W+1) * (price r * p^6) := by
  push_cast at hw'
  have he : W ≤ t := by
    by_contra! h
    have hh : (t:ℝ) ≤ W := by exact_mod_cast h.le
    nlinarith
  have h0 : 64*((B:ℝ)+2)^2 ≤ varB p (t-W) := by
    have u : 128*((B:ℝ)+2)^2 ≤ (↑(t-W):ℝ)*p := by rw [Nat.cast_sub he]; linarith
    unfold varB
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (t-W)) hp.le]
  have h1 : (↑(t-W):ℝ)*p ≤ r := by rw [Nat.cast_sub he]; nlinarith
  refine le_trans ?_ (u1_total hr (by omega : 0 < 2*W+1) (z:=round (2*x)) rfl
    (hit_rebate hT.1 hw he ht) hp hq (by push_cast; exact hw') n)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hits_total hT hp hq ht h1 h0) (by positivity))

end SubBias
