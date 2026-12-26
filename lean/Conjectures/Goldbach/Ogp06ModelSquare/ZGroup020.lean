import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup019

-- Smooth
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

def lip (D C : ℝ) (f : ℝ → ℂ) :=
  Continuous f ∧ (∀ x ∈ Set.Icc 0 D, ‖f x‖ ≤ C) ∧
    ∀ x ∈ Set.Icc 0 D, ∀ y ∈ Set.Icc 0 D, ‖f x - f y‖ ≤ C * |x-y|

variable {C : ℝ}

lemma lip.approx_norm (h : lip D C f) (hD : 0 < D) (hp : 0 < P) (x : ℝ) :
    ‖approx P D 0 D f x‖ ≤ C := by
  rw [approx,integral_of_le hD.le]
  have hc : IntegrableOn (fun y => C * kern P D x y) (Set.Ioc 0 D) :=
    (continuous_const.mul (kern_cont P D x)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  refine le_trans (norm_integral_le_of_norm_le hc ?_) (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (kern_nn _ hD _ _)]
    exact mul_le_mul_of_nonneg_right (h.2.1 y ⟨hy.1.le,hy.2⟩) (kern_nn _ hD _ _)
  rw [← integral_of_le hD.le,intervalIntegral.integral_const_mul]
  have he := mass hp hD x 0
  rw [zero_add,cut] at he
  rw [he,mul_one]

lemma lip.approx_error (h : lip D C f) (hC : 0 ≤ C) (hD : 0 < D) (hp : 0 < P)
    (hd : 0 < δ) (hx : δ ≤ x) (hy : x ≤ D-δ) :
    ‖f x-approx P D 0 D f x‖ ≤ C*δ+2*C*tol P D δ := by
  have hx' : x ∈ Set.Icc 0 D := ⟨by linarith,by linarith⟩
  have he : ∫ y in (0:ℝ)..D, kern P D x y = 1 := by
    simpa only [zero_add,cut] using mass hp hD x 0
  have hk : Continuous (fun y => (kern P D x y:ℂ)) := Complex.continuous_ofReal.comp (kern_cont P D x)
  let B := 2*C*(tol P D δ/D)
  have hi : IntegrableOn (fun y => C*δ*kern P D x y+B) (Set.Ioc 0 D) :=
    ((continuous_const.mul (kern_cont P D x)).add continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hu : (∫ y in (0:ℝ)..D, f x * (kern P D x y:ℂ)) = f x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,he,
      Complex.ofReal_one,mul_one]
  rw [approx,← hu,← intervalIntegral.integral_sub
    (f := fun y => f x * (kern P D x y:ℂ)) (g := fun y => f y * (kern P D x y:ℂ))
    ((continuous_const.mul hk).intervalIntegrable _ _)
    ((h.1.mul hk).intervalIntegrable _ _),integral_of_le hD.le]
  refine le_trans (norm_integral_le_of_norm_le hi ?_) (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
    have hy0 : y ∈ Set.Icc 0 D := ⟨hy'.1.le,hy'.2⟩
    have hn := kern_nn P hD x y
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
    by_cases h1 : |x-y| ≤ δ
    · exact (mul_le_mul_of_nonneg_right ((h.2.2 _ hx' _ hy0).trans
        (mul_le_mul_of_nonneg_left h1 hC)) hn).trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (div_nonneg (tol_nn _ _ _) hD.le)))
    have hf := far hp hD hd (le_of_not_ge h1) (abs_le.mpr
      ⟨by linarith [hy'.2],by linarith [hy'.1]⟩)
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul
      ((norm_sub_le _ _).trans (by linarith [h.2.1 _ hx',h.2.1 _ hy0])) hf hn (by positivity))
  rw [← integral_of_le hD.le,intervalIntegral.integral_add (f := fun y => C*δ*kern P D x y) (g := fun _ => B)
    ((continuous_const.mul (kern_cont P D x)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,he,mul_one,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]
  unfold B
  field_simp
end Window

end DM
end

-- Twirl
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

def twirl (t x : ℝ) := (Real.exp x:ℂ) * ph (t*x)

lemma move (x y : ℝ) : ‖ph x - ph y‖ ≤ |x-y| := by
  have h : ph x - ph y = (ph (x-y)-1)*ph y := by
    rw [sub_mul,← ph_add,sub_add_cancel,one_mul]
  rw [h,norm_mul,ph_norm,mul_one,ph,mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := (x-y)/2))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)];ring)

lemma exp_le (hx : x ≤ Real.log 2) (y : ℝ) : Real.exp x - Real.exp y ≤ 2*|x-y| := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at he
  have h1 := Real.exp_le_exp.mpr hx
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h1
  exact le_trans (b := Real.exp x * (x-y)) (by linarith) ((mul_le_mul_of_nonneg_left
    (le_abs_self _) (Real.exp_pos x).le).trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)))

lemma twirl_lip (ht : |t| ≤ 16) : lip (Real.log 2) 40 (twirl t) := by
  have bound {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) (Real.log 2)) : ‖(Real.exp x:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_exp.mpr h.2).trans_eq (Real.exp_log (by norm_num))
  refine ⟨(Complex.continuous_ofReal.comp Real.continuous_exp).mul
    (ph_cont.comp (continuous_const.mul continuous_id)),?_,?_⟩
  · intro x hx
    rw [twirl,norm_mul,ph_norm,mul_one]
    exact (bound hx).trans (by norm_num)
  intro x hx y hy
  have hd : ‖(Real.exp x:ℂ) - Real.exp y‖ ≤ 2*|x-y| := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_le_iff]
    exact ⟨exp_le hx.2 _,by rw [abs_sub_comm];exact exp_le hy.2 _⟩
  have hp : ‖ph (t*x)-ph (t*y)‖ ≤ 16*|x-y| := by
    apply (move _ _).trans
    rw [← mul_sub,abs_mul];gcongr
  rw [twirl,twirl]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((Real.exp x:ℂ)*ph (t*y)) _).trans ?_
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,ph_norm,mul_one]
  linarith only [hd,mul_le_mul (bound hx) hp (norm_nonneg _) (by norm_num),abs_nonneg (x-y)]
end Window

end DM
end

-- Away
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

def hard (a b x : ℝ) : ℝ := if a < x ∧ x ≤ b then 1 else 0

lemma good (hp : 0 < P) (hD : 0 < D) (hd : 0 < δ) (hd' : δ ≤ D/2)
    (ha : 0 ≤ a) (hb : b ≤ D/2) (hab : a ≤ b) (hx : 0 ≤ x) (hx' : x ≤ D/2)
    (hi : δ ≤ |x-a|) (hj : δ ≤ |x-b|) :
    |hard a b x - cut P D a b x| ≤ 2 * tol P D δ := by
  have ht := tol_nn P D δ
  have hn := cut_nonneg P hD hab x
  unfold hard
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr (cut_le hp hD hab (by linarith) _))]
    rw [abs_of_nonneg (sub_nonneg.mpr h.1.le)] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr h.2)] at hj
    exact inside hp hD hd ha hb (by linarith) (by linarith)
  next h =>
    rw [zero_sub,abs_neg,abs_of_nonneg hn]
    refine (small_cut hp hD hd hab (by linarith) ?_).trans (by linarith)
    intro y hy
    refine ⟨?_,abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩⟩
    by_cases hh : a < x
    · have hh' := lt_of_not_ge (fun hxb => h ⟨hh,hxb⟩)
      rw [abs_of_pos (sub_pos.mpr hh')] at hj
      linarith [le_abs_self (x-y),hy.2]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hh))] at hi
    linarith [neg_le_abs (x-y),hy.1]

lemma global (hp : 0 < P) (hD : 0 < D) (hab : a ≤ b) (hl : b ≤ a+D) (x : ℝ) :
    |hard a b x - cut P D a b x| ≤ 1 := by
  have h1 := cut_nonneg P hD hab x
  have h2 := cut_le hp hD hab hl x
  unfold hard;rw [abs_le];split <;> constructor <;> linarith

lemma log_interval {M : ℝ} (hm : 0 < M) (hx : 0 < x) :
    hard (Real.log M) (Real.log (2*M)) (Real.log x) =
      if M < x ∧ x ≤ 2*M then 1 else 0 := by
  simp only [hard,Real.log_lt_log_iff hm hx,Real.log_le_log_iff hx (by positivity : 0 < 2*M)]

lemma near {M : ℝ} (hm : 0 < M) (hx : 0 < x) (hd : δ ≤ 1/2)
    (he : |Real.log x - Real.log M| < δ) :
    M/2 ≤ x ∧ (1-δ)*M < x ∧ x ≤ (1+2*δ)*M := by
  obtain ⟨h1,h2⟩ := abs_lt.mp he
  have h3 := Real.add_one_le_exp (Real.log x - Real.log M)
  have h4 := Real.add_one_le_exp (Real.log M - Real.log x)
  rw [Real.exp_sub,Real.exp_log hm,Real.exp_log hx] at h3 h4
  have ht := (lt_div_iff₀ hm).mp (show 1-δ < x/M by linarith)
  have hu := (lt_div_iff₀ hx).mp (show 1-δ < M/x by linarith)
  have hh : x ≤ 2*M := by nlinarith
  exact ⟨by nlinarith,ht,by nlinarith [lt_of_le_of_lt (abs_nonneg _) he]⟩
end Window

end DM
end

-- Edge
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

def edge (δ M : ℝ) (n : ℕ) : ℝ :=
  if |Real.log n-Real.log M| < δ then 1 else 0

lemma edge_nn (δ M : ℝ) (n : ℕ) : 0 ≤ edge δ M n := by unfold edge;split <;> simp

variable {M : ℝ} {s : Finset ℕ}
lemma edge_sum (hm : 0 < M) (hd : δ ≤ 1/2) (hb : 1 ≤ δ*M)
    (hs : ∀ n ∈ s, 0 < n) :
    ∑ n ∈ s, edge δ M n / n ≤ 8*δ := by
  let l := (1-δ)*M
  let u := (1+2*δ)*M
  let S := s.filter (fun n : ℕ => |Real.log n-Real.log M| < δ)
  have hd' : 0 < δ := pos_of_mul_pos_left (zero_lt_one.trans_le hb) hm.le
  have h0 : 0 ≤ l := mul_nonneg (by linarith) hm.le
  have he : l ≤ u := by unfold l u;nlinarith
  have h (n : ℕ) (hn : n ∈ S) : M/2 ≤ n ∧ l < n ∧ (n:ℝ) ≤ u := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    exact near hm (Nat.cast_pos.mpr (hs _ h1)) hd h2
  have hsub : S ⊆ Ioc ⌊l⌋₊ ⌊u⌋₊ := by
    intro n hn
    rw [mem_Ioc,Nat.floor_lt h0,Nat.le_floor_iff (h0.trans he)]
    exact (h n hn).2
  have hc : (S.card:ℝ) ≤ 4*δ*M := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono he)]
    have hk : u-l = 3*δ*M := by unfold l u;ring
    linarith only [hk,hb,Nat.floor_le (h0.trans he),Nat.lt_floor_add_one l]
  have he' (n : ℕ) (hn : n ∈ S) : (1:ℝ)/n ≤ 1/(M/2) :=
    one_div_le_one_div_of_le (by positivity) (h n hn).1
  have ha : ∑ n ∈ s, edge δ M n/n = ∑ n ∈ S, 1/(n:ℝ) := by
    simp only [edge,S,sum_filter,ite_div,zero_div]
  rw [ha]
  refine (sum_le_card_nsmul _ _ _ he').trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(M/2))).trans_eq (by field_simp; norm_num)

def fringe (δ M : ℝ) (n : ℕ) := edge δ M n + edge δ (2*M) n
lemma fringe_nn (δ M : ℝ) (n : ℕ) : 0 ≤ fringe δ M n :=
  (add_nonneg (edge_nn _ _ _) (edge_nn _ _ _))

lemma fringe_sum (hm : 0 < M) (hd : δ ≤ 1/2) (hb : 1 ≤ δ*M)
    (hs : ∀ n ∈ s, 0 < n) :
    ∑ n ∈ s, fringe δ M n / n ≤ 16*δ := by
  simp only [fringe,add_div,sum_add_distrib]
  exact (add_le_add (edge_sum hm hd hb hs)
    (edge_sum (by positivity : 0 < 2*M) hd (by linarith) hs)).trans_eq (by ring)
end Window

end DM
end

-- Charge
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

variable {M B C J V : ℝ} {s : Finset ℕ}
lemma charge (hm : 0 < M) (hd : δ ≤ 1/2) (hb : 1 ≤ δ*M)
    (hs : ∀ n ∈ s, 0 < n) (hj : ∑ n ∈ s, 1/(n:ℝ) ≤ J)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    {g : ℕ → ℂ} (hg : ∀ n ∈ s, ‖g n‖ ≤ B*(V+C*fringe δ M n)/n) :
    ‖∑ n ∈ s, g n‖ ≤ B*(V*J+C*(16*δ)) := by
  refine (norm_sum_le ..).trans ((sum_le_sum hg).trans ?_)
  refine le_trans (b := B*(V*(∑ n ∈ s, 1/(n:ℝ))+C*(∑ n ∈ s, fringe δ M n/n)))
    (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hj hV)
        (mul_le_mul_of_nonneg_left (fringe_sum hm hd hb hs) hC)) hB)
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma char_err (hp : 0 < P) (hD : 0 < D) (hd : 0 < δ) (hd' : δ ≤ D/2)
    (ha : 1 ≤ M) (hb : Real.log (2*M) ≤ D/2) {n : ℕ} (hn : Real.log n ≤ D/2) :
    |hard (Real.log M) (Real.log (2*M)) (Real.log n) -
      cut P D (Real.log M) (Real.log (2*M)) (Real.log n)| ≤
      2*tol P D δ + fringe δ M n := by
  have ha' := Real.log_nonneg ha
  have h := Real.log_le_log (zero_lt_one.trans_le ha) (by linarith : M ≤ 2*M)
  have hn' := Real.log_natCast_nonneg n
  have hc := global hp hD h (by linarith) (Real.log n)
  have ht := tol_nn P D δ
  unfold fringe edge
  split
  · split <;> linarith
  next h1 =>
    split
    · linarith
    next h2 =>
      rw [add_zero,add_zero]
      exact good hp hD hd hd' ha' hb h hn' hn (le_of_not_gt h1) (le_of_not_gt h2)

def dy := Real.log 2
lemma dy_le : dy ≤ 1 := by unfold dy;linarith [Real.log_two_lt_d9]
lemma dy_ge : (1:ℝ)/2 ≤ dy := by unfold dy;linarith [Real.log_two_gt_d9]
lemma dy_pos : 0 < dy := by linarith [dy_ge]

lemma interp_err (hp : 0 < P) (hd : 0 < δ) (ht : |t| ≤ 16) (hm : 0 < M)
    {n : ℕ} (hn : M < n) (hn' : (n:ℝ) ≤ 2*M) :
    let x := Real.log n - Real.log M
    ‖twirl t x - approx P dy 0 dy (twirl t) x‖ ≤
      40*δ+2*40*tol P dy δ + 80*fringe δ M n := by
  intro x
  have h0 : 0 ≤ x := sub_nonneg.mpr (Real.log_le_log hm hn.le)
  have he : Real.log (2*M) = dy+Real.log M := Real.log_mul (by norm_num) hm.ne'
  have hu : x ≤ dy := by
    unfold x;linarith [Real.log_le_log (hm.trans hn) hn']
  have hl : lip dy 40 (twirl t) := twirl_lip ht
  have h1 := hl.2.1 x ⟨h0,hu⟩
  have h2 := hl.approx_norm dy_pos hp x
  have hh := (norm_sub_le _ _).trans (add_le_add h1 h2)
  have h3 : |Real.log n-Real.log M| = x := abs_of_nonneg h0
  have h4 : |Real.log n-Real.log (2*M)| = dy-x := by
    unfold x at *
    rw [he,abs_of_nonpos (by linarith : Real.log n - (dy + Real.log M) ≤ 0)];ring
  have h5 := tol_nn P dy δ
  rw [fringe,edge,edge,h3,h4]
  split
  · split <;> linarith
  next h6 =>
    split
    · linarith
    next h7 =>
      rw [add_zero,mul_zero,add_zero]
      exact hl.approx_error (by norm_num) dy_pos hp hd (le_of_not_gt h6) (by linarith)
end Window

end DM
end

-- Read
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

open Window

def grid (a : Sound) := ∃ j : ℤ, a.t = 2*π*j/dy
def inBox (Q : ℕ) (T : ℝ) (a : Sound) := a.q ≤ Q ∧ |a.t| ≤ T ∧ a.grid

def read (S : Finset ℕ) (g : ℕ → ℂ) (a : Sound) :=
  ∑ n ∈ S, g n * a.val n / n

def scan (S : Finset ℕ) (g : ℕ → ℂ) (a : Sound) (b : ℝ) (f : ℝ → ℂ) :=
  ∑ n ∈ S, g n * a.val n / n * f (Real.log n - b)

lemma grid.shift_freq {a : Sound} (ha : a.grid) (i j : ℕ) :
    (a.shift (Window.freq dy i j)).grid := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k+(i:ℤ)-j,?_⟩
  dsimp only [shift,Window.freq];rw [hk];push_cast;ring

lemma grid_close (a : Sound) :
    ∃ b : Sound, b.grid ∧ b.q = a.q ∧ |b.t| ≤ |a.t|+16 ∧
      ∃ t : ℝ, |t| ≤ 16 ∧ a = b.shift t := by
  let z := a.t*dy/(2*π)
  let k := ⌊z⌋
  let u := 2*π*k/dy
  have hd := dy_pos
  have hd' := dy_ge
  have h1 : u ≤ a.t := by
    unfold u
    rw [div_le_iff₀ hd,mul_comm (2*π)]
    exact (le_div_iff₀ (by positivity)).mp (Int.floor_le z)
  have h2 : a.t ≤ u+16 := by
    have h0 : 2*π ≤ 16*dy := by linarith [Real.pi_lt_four]
    have he := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp (Int.lt_floor_add_one z)
    unfold u k
    rw [← sub_le_iff_le_add,le_div_iff₀ hd];linarith
  have he : |a.t-u| ≤ 16 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨{a with t := u},⟨k,rfl⟩,rfl,?_,a.t-u,he,?_⟩
  · change |u| ≤ _
    simpa only [sub_add_cancel,add_comm,add_sub_cancel] using
      (abs_add_le (u-a.t) a.t).trans (add_le_add (by rwa [abs_sub_comm] : |u-a.t| ≤ 16) le_rfl)
  · simp [shift]

lemma read_expand (S : Finset ℕ) (g : ℕ → ℂ) (c : Sound) (d D a b : ℝ)
    {P : ℕ} (hp : 0 < P) {f : ℝ → ℂ} (hf : Continuous f) :
    scan S g c d (approx P D a b f) =
      (∑ i ∈ range P, ∑ j ∈ range P,
        coeff D a b f (Window.freq D i j) * ph (-(Window.freq D i j*d)) *
          read S g (c.shift (Window.freq D i j)))/P := by
  unfold scan
  simp_rw [expand hp D a b _ hf]
  simp only [← mul_div_assoc,mul_sum,← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [read,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sub,sub_eq_add_neg,ph_add,shift_val]
  ring
end Sound

end DM
end

-- Scan
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {A : Sound} {M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ} {d a b D t E T B δ : ℝ}

lemma freq_bound {i j : ℕ} (hD : 1/2 ≤ D) (hi : i ∈ range P) (hj : j ∈ range P) :
    |Window.freq D i j| ≤ 16*P := by
  have hi' : (i:ℝ) ≤ P := by exact_mod_cast (mem_range.mp hi).le
  have hj' : (j:ℝ) ≤ P := by exact_mod_cast (mem_range.mp hj).le
  have h : |(i:ℝ)-j| ≤ P := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],
    by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩
  have hd : 0 < D := by linarith
  rw [Window.freq,abs_div,abs_mul,abs_of_pos hd,abs_of_pos (by positivity : 0 < 2*π)]
  exact (div_le_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left h (by positivity)).trans
    (by nlinarith [Real.pi_lt_four,Nat.cast_nonneg (α:=ℝ) P]))

lemma scan_norm (hp : 0 < P) (g : ℕ → ℂ) (S : Finset ℕ) (A : Sound)
    {f : ℝ → ℂ} (hf : Continuous f) (d D a b : ℝ) :
    ‖scan S g A d (approx P D a b f)‖ ≤
      (∑ i ∈ range P, ∑ j ∈ range P,
        ‖coeff D a b f (Window.freq D i j)‖ * ‖read S g (A.shift (Window.freq D i j))‖)/P := by
  rw [read_expand S g A d D a b hp hf,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => (norm_sum_le ..).trans ?_)
  exact sum_le_sum fun j _ => le_of_eq (by rw [norm_mul,norm_mul,ph_norm,mul_one])

lemma scan_small (hp : 0 < P) (hc : A.grid) (hq : A.q ≤ Q)
    (ht : |A.t|+16*P ≤ T) (hd : |t| ≤ 16)
    (he : ∀ a : Sound, a.inBox Q T → ‖read S g a‖ ≤ E) (d : ℝ) :
    ‖scan S g A d (approx P dy 0 dy (twirl t))‖ ≤ P*(40*E) := by
  have hl : lip dy 40 (twirl t) := twirl_lip hd
  refine (scan_norm hp g S A hl.1 d dy 0 dy).trans ?_
  have hu (i) (hi : i ∈ range P) (j) (hj : j ∈ range P) :
      ‖coeff dy 0 dy (twirl t) (Window.freq dy i j)‖ *
        ‖read S g (A.shift (Window.freq dy i j))‖ ≤ 40*E := by
    have h1 := coeff_norm dy_pos dy_pos.le (Window.freq dy i j) hl.2.1
    rw [sub_zero,mul_div_cancel_right₀ _ dy_pos.ne'] at h1
    have h2 := he (A.shift (Window.freq dy i j)) ⟨hq,
      (abs_add_le ..).trans ((add_le_add_right (freq_bound dy_ge hi hj) _).trans ht),
      hc.shift_freq i j⟩
    exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i hi => sum_le_sum (hu i hi))
    (Nat.cast_nonneg _)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_range]
  field_simp
end Sound

end DM
end

-- Interp
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {A : Sound} {M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ} {d a b D t E T B δ : ℝ}

def block (M : ℕ) := Ioc M (2*M)

lemma block_hi {n : ℕ} (hn : n ∈ block M) :
    (M:ℝ) < n ∧ (n:ℝ) ≤ 2*M := by
  exact ⟨by exact_mod_cast (mem_Ioc.mp hn).1,by exact_mod_cast (mem_Ioc.mp hn).2⟩

lemma block_pos {n : ℕ} (hn : n ∈ block M) : 0 < n := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1

lemma block_invs (hM : 0 < M) : ∑ n ∈ block M, 1/(n:ℝ) ≤ 1 := by
  have h (n : ℕ) (hn : n ∈ block M) : 1/(n:ℝ) ≤ 1/(M:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (block_hi hn).1.le
  refine (sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [block,Nat.card_Ioc,show 2*M-M=M by omega,nsmul_eq_mul];field_simp

lemma twirl_sum (A : Sound) (t : ℝ) (g : ℕ → ℂ) (hM : 0 < M) :
    ‖∑ n ∈ block M, g n*(A.shift t).val n‖ / M =
      ‖scan (block M) g A (Real.log M) (twirl t)‖ := by
  have h (n : ℕ) (hn : n ∈ block M) :
      g n * (A.shift t).val n / M =
        g n * A.val n / n * twirl t (Real.log n-Real.log M) * ph (t*Real.log M) := by
    have hp := block_pos hn
    rw [twirl,Real.exp_sub,Real.exp_log (by positivity : 0 < (n:ℝ)),
      Real.exp_log (by positivity : 0 < (M:ℝ)),Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_natCast,mul_assoc (_ / _ : ℂ),mul_assoc,
      ← ph_add,show t*(Real.log n-Real.log M)+t*Real.log M=t*Real.log n by ring,
      shift_val]
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp [hn0]
  conv_lhs => rw [← Complex.norm_natCast M]
  rw [← norm_div,sum_div,sum_congr rfl h,← sum_mul,
    norm_mul,ph_norm,mul_one]
  rfl

lemma twirl_gap (A : Sound) (hM : 0 < M) (hp : 0 < P) (ht : |t| ≤ 16)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hm : 1 ≤ δ*M)
    (hb : 0 ≤ B) (hg : ∀ n ∈ block M, ‖g n‖ ≤ B) :
    ‖scan (block M) g A (Real.log M) (twirl t) -
      scan (block M) g A (Real.log M) (approx P dy 0 dy (twirl t))‖ ≤
      B*(1320*δ+80*tol P dy δ) := by
  have hv : 0 ≤ 40*δ+2*40*tol P dy δ :=
    (add_nonneg (by positivity) (mul_nonneg (by norm_num) (tol_nn _ _ _)))
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [scan,scan,← sum_sub_distrib]
  refine le_trans (charge hm' hd' hm (fun _ h => block_pos h) (block_invs hM) hb
    (by norm_num : (0:ℝ) ≤ 80) hv ?_) (le_of_eq (by ring))
  intro n hn
  rw [← mul_sub,norm_mul,norm_div,norm_mul,Complex.norm_natCast,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he := block_hi hn
  exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (A.bound _)).trans (hg n hn))
    (interp_err hp hd ht hm' he.1 he.2) (norm_nonneg _) hb

theorem interpolate (hM : 0 < M) (hp : 0 < P)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hm : 1 ≤ δ*M)
    (hb : 0 ≤ B) (hg : ∀ n ∈ block M, ‖g n‖ ≤ B)
    (he : ∀ a : Sound, a.inBox Q T → ‖read (block M) g a‖ ≤ E)
    (hq : A.q ≤ Q) (ht : |A.t|+16+16*P ≤ T) :
    ‖∑ n ∈ block M, g n*A.val n‖ / M ≤
      B*(1320*δ+80*tol P dy δ) + P*(40*E) := by
  obtain ⟨b,hb',hbq,hbt,u,hu,rfl⟩ := grid_close A
  rw [twirl_sum b u g hM]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (twirl_gap _ hM hp hu hd hd' hm hb hg)
    (scan_small hp hb' (hbq.le.trans hq) ((add_le_add_left hbt _).trans ht) hu he _))
end Sound

end DM
end
