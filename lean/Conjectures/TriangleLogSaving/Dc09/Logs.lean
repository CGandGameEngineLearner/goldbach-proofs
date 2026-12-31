import Conjectures.TriangleLogSaving.Dc09.Frame

noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem logRange (g : Region K Z N D X V d δ u) {x : ℕ}
    (hl : (N:ℝ)/4 ≤ x) (hr : x ≤ N) : |log x - log Z| ≤ 2 := by
  have hz : 0 < (Z:ℝ) := by rw [g.base]; positivity
  have hn : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
  have hm : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  have hx : 0 < (x:ℝ) := by linarith
  have h1 := log_le_log hz (show (Z:ℝ) ≤ 2^2*(x:ℝ) by linarith)
  have h2 := log_le_log hx (show (x:ℝ) ≤ 2*(Z:ℝ) by linarith [Nat.cast_le (α := ℝ) |>.mpr hr])
  rw [log_mul (by positivity) hx.ne', log_pow] at h1
  rw [log_mul (by positivity) hz.ne'] at h2
  norm_num at h1
  rw [abs_le]
  constructor <;> linarith [Real.log_two_lt_d9]

private theorem logsPair (g : Region K Z N D X V d δ u) {i : ℕ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : |height V d i p| ≤ 2) (hb : |height V d (i+1) q| ≤ 2) :
    let A := if i % 2 = 0 then alpha K i else 1-alpha K i
    |log p - A*log Z| ≤ 10 ∧ |log q - (1-A)*log Z| ≤ 10 := by
  have hk : 1 ≤ K := le_trans (by decide) g.k
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  have hn := abs_le.mp (logRange g (x := N) (by linarith [Nat.cast_nonneg (α := ℝ) N]) le_rfl)
  have hZ : log Z = 3*K*log 2 := by
    rw [g.base,Nat.cast_pow,Nat.cast_ofNat,log_pow,show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
    ring
  have hD : log d = ((K:ℝ)-1)*log 2 + log V := by
    rw [g.dy, log_mul (by positivity) hv.ne',log_pow,Nat.cast_sub hk,Nat.cast_one]
  have hN : log N = log 2 + (log V + log d) := by
    rw [g.half,← g.prod,log_mul (by positivity) (by positivity),log_mul hv.ne' hd.ne']
  have hA : alpha K i * log Z = 2*K*log 2 - ((i/2:ℕ):ℝ)*log 2 := by
    rw [hZ,alpha]
    field_simp
  have hP (j x : ℕ) (hx : 0 < x) (h : |height V d j x| ≤ 2) :
      |(if j % 2 = 0 then ((j/2:ℕ):ℝ)*log 2 + log x - log d
        else ((j/2:ℕ):ℝ)*log 2 + log V - log x)| ≤ 2 := by
    unfold height at h
    split at h <;> rename_i he <;>
      rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow] at h <;>
      simpa only [he, ↓reduceIte] using h
  have h1 := hP i p hp ha
  have h2 := hP (i+1) q hq hb
  dsimp only
  by_cases hi : i % 2 = 0
  · have hj : (i+1) % 2 ≠ 0 := by omega
    simp only [hi,hj,↓reduceIte,show (i+1)/2 = i/2 by omega,abs_le] at h1 h2 ⊢
    constructor <;> constructor <;> linarith only [h1,h2,hn,hD,hN,hZ,hA,log_two_lt_d9,log_two_gt_d9]
  · have hj : (i+1) % 2 = 0 := by omega
    simp only [hi,hj,↓reduceIte,show (i+1)/2 = i/2+1 by omega,Nat.cast_add,Nat.cast_one,abs_le] at h1 h2 ⊢
    constructor <;> constructor <;> linarith only [h1,h2,hn,hD,hN,hZ,hA,log_two_lt_d9,log_two_gt_d9]

private theorem triple {x y z a b c : ℝ} (hu : 0 < u) (hs : u ≤ 1/100000)
    (ha : 100 ≤ u*a) (hb : 100 ≤ u*b) (hc : 100 ≤ u*c)
    (hx : |x-a| ≤ 10) (hy : |y-b| ≤ 10) (hz : |z-c| ≤ 10) :
    (1-u)*(a*(b*c)) ≤ x*(y*z) ∧ x*(y*z) ≤ (1+u)*(a*(b*c)) := by
  have f {v t : ℝ} (h : 100 ≤ u*t) (h' : |v-t| ≤ 10) :
      0 < t ∧ 0 ≤ v ∧ (1-u/10)*t ≤ v ∧ v ≤ (1+u/10)*t := by
    have ht := pos_of_mul_pos_right (show 0 < u*t by linarith) hu.le
    have hl : (1-u/10)*t ≤ v := by linarith [abs_le.mp h']
    exact ⟨ht, (mul_nonneg (by linarith) ht.le).trans hl, hl, by linarith [abs_le.mp h']⟩
  obtain ⟨ap,xp,xl,xh⟩ := f ha hx
  obtain ⟨bp,yp,yl,yh⟩ := f hb hy
  obtain ⟨cp,zp,zl,zh⟩ := f hc hz
  have hp : 0 < 1-u/10 := by linarith
  have h2 : u^2 ≤ u := by nlinarith
  have h3 : u^3 ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_left h2 hu.le]
  have h4 : 0 ≤ u^3 := by positivity
  constructor
  · calc
      _ ≤ (1-u/10)^3*(a*(b*c)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1-u/10)*a*((1-u/10)*b*((1-u/10)*c)) := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1+u/10)*a*((1+u/10)*b*((1+u/10)*c)) := by gcongr
      _ = (1+u/10)^3*(a*(b*c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem weight (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : |height V d i p| ≤ 2) (hb : |height V d (i+1) q| ≤ 2)
    (hn : (N:ℝ)/4 ≤ ((N-p*q:ℕ) : ℝ)) :
    (1-u)* (r K i * wt i * (log Z)^3) ≤ prodL N (p,q) ∧ prodL N (p,q) ≤ (1+u)*(r K i * wt i * (log Z)^3) := by
  let A := if i % 2 = 0 then alpha K i else 1-alpha K i
  obtain ⟨al,ah,_⟩ := ar (le_trans (by decide) g.k) hi
  have aa : 1/3 ≤ A ∧ A ≤ 2/3 := by unfold A; split <;> constructor <;> linarith
  have key : r K i * wt i * (log Z)^3 = A*log Z*((1-A)*log Z*log Z) := by
    unfold r wt A
    split <;> ring
  have hL : 1000000 ≤ u*log Z := by
    linarith only [g.roomK,mul_le_mul_of_nonneg_left g.l g.up.le]
  have lower (s : ℝ) (h : 1/3 ≤ s) : 100 ≤ u*(s*log Z) := by
    linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ u*log Z),hL]
  have hh := logsPair g hp hq ha hb
  rw [key]
  exact triple g.up g.us (lower A aa.1) (lower (1-A) (by linarith)) (by linarith : 100 ≤ u*log Z)
    hh.1 hh.2 ((logRange g hn (Nat.sub_le _ _)).trans (by norm_num))

end Dike
