import Conjectures.TriangleLogSaving.Dc07.Grid
import Conjectures.TriangleLogSaving.Dc07.Corner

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

private theorem inner (g : Site K Z N D X V d δ) {j i r m p : ℕ} (hj : j < K)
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


private def zone (K i : ℕ) (p V d δ : ℝ) :=
  if i = 0 then d < p ∧ p < (1+δ/6)*d
  else if i = 1 then (1-δ/3)*V < p ∧ p < V
  else if i = 2*K then p < (1-δ/3)*V
  else if i = 2*K+1 then (1+δ/6)*d < p
  else (11/10)*V < p ∧ p < (9/10)*d

private theorem region (g : Site K Z N D X V d δ) {j i p : ℕ} (hj : j < K)
    (hi : i ≤ 2*K+1) (hp : p ∈ layer K Z V δ j i) :
    zone K i p V d δ := by
  have hk := g.k
  have hd : 0 < δ := by
    by_contra! hh
    linarith [g.lower, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 12*(log Z)^2 by positivity) hh]
  have he : 0 < d := by linarith [g.gap,g.vp]
  obtain ⟨_,_,hb,hb'⟩ := mem_filter.mp hp
  have ht := g.tiny
  have hdv := mul_pos hd g.vp
  have hdd := mul_pos hd he
  have hd' := mul_le_mul_of_nonneg_right ht hdd.le
  have heq : (2:ℝ)^K*V = 2*d := by
    conv_lhs => rw [show K = K-1+1 by omega,pow_succ']
    rw [mul_assoc,← g.dy]
  unfold zone
  split
  · subst i
    simp only [pos, show Even (0:ℕ) by decide, ↓reduceIte, Nat.zero_div, Nat.sub_zero, heq, B, wide, a,
      Nat.zero_le, true_or, show K ≠ 0 by omega] at hb hb'
    constructor <;> linarith
  split
  · subst i
    simp [pos, wide, A, a, show K ≠ 0 by omega] at hb hb'
    constructor <;> linarith [mul_pos hd hdv]
  split
  · subst i
    simp [pos, wide, B, a, show K ≠ 0 by omega] at hb'
    linarith [mul_pos hd hdv]
  split
  · subst i
    have h : ¬ Even (2*K+1) := by rw [Nat.even_iff]; omega
    simp [pos,h,A,show (2*K+1)/2 = K by omega,show K ≠ 0 by omega,heq] at hb
    linarith
  · obtain ⟨_,_,_,_,h1,h2,_⟩ := mid g hj (by omega : 2 ≤ i) (by omega) hp
    exact ⟨h1,h2⟩

theorem apart (g : Site K Z N D X V d δ) {j i r m p : ℕ} (hj : j < K)
    (hi : i ≤ 2*K+1) (hm : m < K) (hr : r ≤ 2*K+1)
    (hp : p ∈ layer K Z V δ j i) (hq : p ∈ layer K Z V δ m r) :
    i = r ∧ (2 ≤ i → i < 2*K → j = m) := by
  have z := region g hj hi hp
  have w := region g hm hr hq
  have ht := g.gap
  have hv := g.vp
  have hh := mul_nonneg g.pos hv.le
  have hh' := mul_nonneg g.pos (by linarith : 0 ≤ d)
  have hk := g.k
  have he : i = r := by
    unfold zone at z w
    split_ifs at z w <;> first | omega | linarith | exact (inner g hj (by omega) (by omega) hm (by omega) (by omega) hp hq).1
  subst r
  exact ⟨rfl,fun a b => (inner g hj a b hm a b hp hq).2⟩

end Lanes
