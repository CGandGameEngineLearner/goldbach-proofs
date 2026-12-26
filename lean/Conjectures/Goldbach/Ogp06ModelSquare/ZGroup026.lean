import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup025

-- Chord
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

open Sound

def chord (a : Sound) (W : ℕ → ℝ) (n : ℕ) := (W n:ℂ)*a.val n/n

lemma chord_one (hw : PosMul W) (a : Sound) : chord a W 1 = 1 := by
  simp [chord,hw.one,Sound.val,ph]

lemma chord_small (a : Sound) (h : 0 ≤ W n) : ‖chord a W n‖ ≤ W n / n := by
  rw [chord,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg h,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right h (a.bound n)) (by positivity)

lemma poly_small (a : Sound) (h : ∀ n ∈ P, 0 ≤ W n) :
    ‖poly P W a‖ ≤ pop P W :=
  (norm_sum_le _ _).trans (sum_le_sum (fun n hn => chord_small a (h n hn)))

lemma chord_mul (h : PosMul W) (a : Sound) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) : chord a W (m*n) = chord a W m * chord a W n := by
  rw [chord,chord,chord,a.mul hm hn,h.mul _ _ hm hn hc,Nat.cast_mul,Complex.ofReal_mul]
  ring

lemma chord_sum (h : PosMul W) (a : Sound) (hg : geom W 4 p)
    (hp : p.Prime) (hs : 24 ≤ (p:ℝ)) (m N : ℕ) :
    ‖∑ j ∈ range N, chord a W (p^(j+m))‖ ≤ 2*(12/(p:ℝ))^m := by
  have ht := hg.sum (by norm_num) hp (by linarith) (σ:=1) (by simp) m N
  rw [show (3:ℝ)*4 = 12 by norm_num] at ht
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => chord_small a
    (h.nn (p^(j+m))))).trans ?_)
  simpa only [tilt,Real.rpow_one] using ht

lemma chord_local (h : PosMul W) (a : Sound) (hg : geom W 4 p)
    (hp : p.Prime) (hs : 24 ≤ (p:ℝ)) (hN : 0 < N) :
    ‖∑ j ∈ range (N+1), chord a W (p^j)‖ ≤
      Real.exp ((chord a W p).re + 576/(p:ℝ)^2) := by
  let w := ∑ j ∈ range N, chord a W (p^(j+1))
  have hu : ‖w‖ ≤ 2*(12/(p:ℝ))^1 := chord_sum h a hg hp hs 1 N
  have hv : ‖w‖^2 ≤ (2*(12/(p:ℝ))^1)^2 := pow_le_pow_left₀ (norm_nonneg _) hu _
  have ht : w.re ≤ 2*(12/(p:ℝ))^2 + (chord a W p).re := by
    cases N with
    | zero => omega
    | succ k =>
      unfold w
      rw [sum_range_succ',zero_add,pow_one,Complex.add_re]
      exact add_le_add_left ((Complex.re_le_norm _).trans (chord_sum h a hg hp hs 2 k)) _
  rw [sum_range_succ',pow_zero,chord_one h,add_comm]
  refine (norm_one_add w).trans (Real.exp_le_exp.mpr ?_)
  exact (add_le_add ht (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)
end Sift

end DM
end

-- Melody
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

open Sound

def squares (P : Finset ℕ) := ∑ p ∈ P, 1/(p:ℝ)^2

lemma square_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ P, squares P ≤ C := by
  have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  exact ⟨_,tsum_nonneg fun n => by positivity, fun P => h.sum_le_tsum P
    (fun _ _ => by positivity)⟩

lemma square_band (hz : 0 < z) (y : ℝ) :
    squares (band z y) ≤ invs (band z y)/z := by
  rw [squares,invs,sum_div]
  refine sum_le_sum fun p hp => ?_
  have he := (Nat.floor_lt hz.le).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_left (by positivity) hz he.le

lemma chord_box (h : PosMul W) (a : Sound) (hp : primes P)
    (hg : ∀ p ∈ P, geom W 4 p ∧ 24 ≤ (p:ℝ)) (hN : 0 < N) :
    ‖poly (box N P) W a‖ ≤ Real.exp ((poly P W a).re + 576*squares P) := by
  change ‖∑ n ∈ box N P, chord a W n‖ ≤ _
  rw [box_prod hp N _ (chord_one h a) (chord_mul h a),norm_prod,poly,Complex.re_sum,
    squares,mul_sum,← sum_add_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hh => ?_)
  rw [mul_one_div]
  exact chord_local h a (hg p hh).1 (hp _ hh) (hg p hh).2 hN

lemma chord_bound (h : PosMul W) (a : Sound) (hp : primes P)
    (hg : ∀ p ∈ P, geom W 4 p ∧ 24 ≤ (p:ℝ)) (hN : 0 < N) (hs : σ ≤ 1) :
    ‖poly (sm N P) W a‖ ≤ Real.exp ((poly P W a).re + 576*squares P) +
      cash N σ W P / (N:ℝ)^(1-σ) := by
  let D := box N P \ sm N P
  have hd : poly D W a + poly (sm N P) W a = poly (box N P) W a :=
    sum_sdiff (sm_sub_box hp _)
  have h0 : D ⊆ box N P := sdiff_subset
  have hu := rankin h hp h0 (Nat.cast_pos.mpr hN)
    (fun n hn => Nat.cast_le.mpr (box_out hp (mem_sdiff.mp hn).1 (mem_sdiff.mp hn).2).le) hs
  rw [eq_sub_of_add_eq' hd]
  exact (norm_sub_le _ _).trans (add_le_add (chord_box h a hp hg hN)
    ((poly_small a (fun _ _ => h.nn _)).trans hu))
end Sift

end DM
end
