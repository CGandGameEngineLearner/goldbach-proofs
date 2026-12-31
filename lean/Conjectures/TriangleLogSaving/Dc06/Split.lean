import Conjectures.TriangleLogSaving.Dc06.Grid
import Conjectures.TriangleLogSaving.Dc06.Corner

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes

open scoped Topology

open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

private def base (V : ℝ) (m : ℕ) := (2:ℝ)^m*V
private def tag (K i : ℕ) := if Even i then K-i/2 else i/2
private def clk (K j i : ℕ) :=
  if Even i then right K j (tag K i) else left K j (tag K i)

private theorem mid (g : Site K Z N D X V d δ) {j i p : ℕ} (hj : j < K)
    (lo : 2 ≤ i) (hi : i < 2*K) (hp : p ∈ layer K Z V δ j i) :
    1 ≤ tag K i ∧ tag K i ≤ K-1 ∧
    base V (tag K i)*clk K j i ≤ (p:ℝ) ∧
    (p:ℝ) < (1+h K)*(base V (tag K i)*clk K j i) ∧
    (11/10)*V < (p:ℝ) ∧ (p:ℝ) < (9/10)*d ∧
    (57/100)*base V (tag K i) ≤ (p:ℝ) ∧ (p:ℝ) < (87/100)*base V (tag K i) ∧
    ((p:ℝ) < (7/10)*base V (tag K i) ↔ Even i) := by
  have hk := g.k
  have ht : 1 ≤ tag K i ∧ tag K i ≤ K-1 := by
    unfold tag
    split <;> omega
  obtain ⟨hl,hl',hr,hr'⟩ := lr hk hj (show tag K i ≤ K by omega)
  have ht' : pos K V δ j i = base V (tag K i)*clk K j i := by
    simp only [pos, base, clk, tag, A, B]
    split <;> simp [show i ≠ 0 by omega, show i ≠ 2*K+1 by omega,
      show K-i/2 ≠ 0 by omega,show K-i/2 ≠ K by omega,
      show i/2 ≠ 0 by omega,show i/2 ≠ K by omega]
  have h0 : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hs : h K ≤ 1/100 := by
    unfold h
    rw [div_le_iff₀ (by positivity)]
    linarith [show (1:ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K)]
  have hb : 2*V ≤ base V (tag K i) := by
    unfold base
    apply mul_le_mul_of_nonneg_right _ g.vp.le
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht.1
  have hv : base V (tag K i) ≤ d := by
    rw [g.dy]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht.2) g.vp.le
  have hpv : 0 < base V (tag K i) := by linarith [g.vp]
  obtain ⟨_,_,ha,hb'⟩ := mem_filter.mp hp
  rw [ht'] at ha hb'
  rw [show wide K i δ = h K by simp [wide,show ¬(i ≤ 1 ∨ 2*K ≤ i) by omega]] at hb'
  have hy : 57/100 ≤ clk K j i ∧ clk K j i ≤ 86/100 := by
    unfold clk
    split <;> constructor <;> linarith
  have top := mul_le_mul_of_nonneg_left hy.2 hpv.le
  have bot := mul_le_mul_of_nonneg_left hy.1 hpv.le
  have z := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ base V (tag K i)*clk K j i by nlinarith)
  refine ⟨ht.1,ht.2,ha,hb',?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · unfold clk at ha hb' z
    by_cases he : Even i
    · simp only [ite_eq_left he] at ha hb' z
      exact iff_of_true (by linarith [mul_le_mul_of_nonneg_left hr' hpv.le]) he
    · simp only [ite_eq_right he] at ha hb'
      exact iff_of_false (by linarith [mul_le_mul_of_nonneg_left hl hpv.le]) he

private theorem coeffSep {i j m : ℕ} (hk : 1000000 ≤ K) (hj : j < K)
    (hm : m < K) (ht : tag K i ≤ K) (hjm : j < m) :
    (1+h K)*clk K j i ≤ clk K m i ∨ (1+h K)*clk K m i ≤ clk K j i := by
  have hp : 0 < h K := by
    have : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
    unfold h
    positivity
  have hjm' : (j:ℝ)+1 ≤ m := by exact_mod_cast hjm
  have sep (r : ℕ) (hr : r ≤ K) : (1+h K)*left K j r ≤ left K m r := by
    have hl := (lr hk hj hr).2.1
    have hd : left K j r + 4*h K ≤ left K m r := by
      unfold left
      linarith [mul_le_mul_of_nonneg_left hjm' hp.le]
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  unfold clk
  split
  · right
    unfold right
    have hc : K-1-tag K i ≤ K := by omega
    have h₁ : 0 < left K j (K-1-tag K i) := by linarith [(lr hk hj hc).1]
    have h₂ : 0 < left K m (K-1-tag K i) := by linarith [(lr hk hm hc).1]
    rw [← mul_div_assoc, div_le_div_iff₀ h₂ h₁]
    linarith [mul_le_mul_of_nonneg_left (sep _ hc) (by positivity : 0 ≤ 1/2+h K)]
  · exact .inl (sep _ ht)

theorem inner (g : Site K Z N D X V d δ) {j i r m p : ℕ} (hj : j < K)
    (hi : 2 ≤ i) (hi' : i < 2*K) (hm : m < K)
    (hr : 2 ≤ r) (hr' : r < 2*K) (hp : p ∈ layer K Z V δ j i) (hq : p ∈ layer K Z V δ m r) :
    i = r ∧ j = m := by
  obtain ⟨_,ht,h1,h2,_,_,h3,h4,he⟩ := mid g hj hi hi' hp
  obtain ⟨_,_,q1,q2,_,_,q3,q4,qe⟩ := mid g hm hr hr' hq
  have inc (b c : ℕ) (hbc : b < c) : 2*base V b ≤ base V c := by
    unfold base
    rw [← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hbc) g.vp.le
  have hv (b) : 0 < base V b := by have := g.vp; unfold base; positivity
  have et : tag K i = tag K r := by
    rcases lt_trichotomy (tag K i) (tag K r) with a|a|a
    · linarith [inc _ _ a,hv (tag K i)]
    · exact a
    · linarith [inc _ _ a,hv (tag K r)]
  rw [← et] at qe
  have ei : i = r := by
    have h := he.symm.trans qe
    unfold tag at et
    simp only [h] at et
    simp only [Nat.even_iff] at et h
    split at et <;> omega
  have ht : tag K i ≤ K := by omega
  subst r
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j m with a|a|a
  · rcases coeffSep g.k hj hm ht a with b|b <;>
      linarith [mul_le_mul_of_nonneg_left b (hv (tag K i)).le]
  · exact a
  · rcases coeffSep g.k hm hj ht a with b|b <;>
      linarith [mul_le_mul_of_nonneg_left b (hv (tag K i)).le]
theorem inRange (g : Site K Z N D X V d δ) {j i p : ℕ} (hj : j < K)
    (hi : 2 ≤ i) (hi' : i < 2*K) (hp : p ∈ layer K Z V δ j i) :
    V < (p:ℝ) ∧ (p:ℝ) < d := by
  obtain ⟨_,_,_,_,a,b,_⟩ := mid g hj hi hi' hp
  constructor <;> linarith [g.vp,g.gap]
end Lanes
