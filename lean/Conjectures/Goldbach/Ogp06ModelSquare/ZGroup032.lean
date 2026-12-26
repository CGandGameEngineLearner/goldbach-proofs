import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup031

-- Cushion
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

variable {M A K R : ℕ} {a : Sound} {J Y L H G F Z Δ δ : ℝ}

structure Pad (N A M : ℕ) (P : Finset ℕ) (L H : ℝ) : Prop where
  order : 0 < A
  mass : 0 < M
  broad : 2*M ≤ N
  period : 8*Real.log N ≤ L
  cushion : ∃ δ E : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ δ*M ∧ 0 < E ∧
    smoothCost A L δ E (invs (Ioc 0 (N^4))) (expense N P) ≤ H

lemma Pad.space (h : Field r N W) (g : Pool r N P) (p : Pad N A M P L H)
    (T : Finset ℕ) (hu : ∀ n, 0 ≤ U n ∧ U n ≤ W n) :
    Sound.space A M L (invs (Ioc 0 (N^4))) H (Ioc 0 (N^4)) (through N P T W U) := by
  obtain ⟨δ,E,hδ,hδ',he,hE,hH⟩ := p.cushion
  have hn := h.pos
  have hN : N ≤ N^4 := Nat.le_self_pow (by decide) _
  refine ⟨?_,fun _ hn => (mem_Ioc.mp hn).1,?_,le_rfl,δ,E,hδ,hδ',he,hE,?_⟩
  · exact Ioc_subset_Ioc (Nat.zero_le _) (p.broad.trans hN)
  · intro n hh
    have ht := Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hh).1) (Nat.cast_le.mpr (mem_Ioc.mp hh).2)
    rw [Nat.cast_pow,Real.log_pow] at ht
    norm_num at ht
    linarith [p.period]
  · exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (through_sq h g T hu) hE.le) _) hH

lemma cap_factor (h : Field r N W) (g : Pool r N P) (ht : primes T)
    (hb : 0 < B) (a : Sound) :
    ‖read (Ioc 0 (N^4)) (lost N P T W B) a‖ ≤ ‖poly P W a‖^2 * (burden (N^2)/B) := by
  rw [lost,through_read g ht,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (cap_price h P T hb a) (sq_nonneg _)

lemma upper_factor (h : Field r N W) (g : Pool r N P) (ht : primes T)
    (hb : 0 < B) (a : Sound) :
    ‖read (Ioc 0 (N^4)) (upper N P T W B) a‖ ≤
      ‖poly P W a‖^2 * (‖poly (Ioc 0 (N^2)) (rect N T (paid P W)) a‖ + burden (N^2)/B) := by
  have hh := cap_factor (T:=T) h g ht hb a
  rw [lost,through_sub,read_sub] at hh
  apply le_trans (norm_le_norm_sub_add _ (read (Ioc 0 (N^4)) (through N P T W (paid P W)) a))
  rw [norm_sub_rev,mul_add,add_comm]
  refine add_le_add ?_ hh
  rw [through_read g ht,norm_mul,norm_pow]

def due (N r : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) (B σ z : ℝ) :=
  pitch N T W σ z * outsideCost r N T W + burden (N^2)/B

lemma due_le (N r : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) (B σ z : ℝ) :
    burden (N^2)/B ≤ due N r T W B σ z :=
  le_add_of_nonneg_left (mul_nonneg (pitch_nn _ _ _ _ _) (Real.exp_pos _).le)

lemma due_nn (N r : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) (hb : 0 < B) (σ z : ℝ) :
    0 ≤ due N r T W B σ z :=
  (div_nonneg (Real.exp_pos _).le hb.le).trans (due_le _ _ _ _ _ _ _)
end Mark

end DM
end

-- Duo
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

variable {M A K R : ℕ} {a : Sound} {J Y L H G F Z Δ δ : ℝ}

variable {u v : ℝ}

lemma lost_factor (h : Field r N W) (g : Pool r N (band u v)) (ht : primes T)
    (hb : 0 < B) (p : Pad N A M (band u v) L H) (Q : ℕ) (Z J σ z : ℝ) :
    Factor A M L (invs (Ioc 0 (N^4))) H u v (due N r T W B σ z) (Ioc 0 (N^4))
      (lost N (band u v) T W B) W (fun a => a.inBox Q Z ∧ ¬ J < |a.t|) := by
  constructor
  · apply p.space h g
    intro n
    obtain ⟨_,h1,h2,_⟩ := cap_tail (paid_le h.toPosMul (band u v) n).1
      (paid_le h.toPosMul (band u v) n).2 hb
    exact ⟨h1,h2⟩
  intro a _ t _
  exact (cap_factor h g ht hb (a.shift t)).trans
    (mul_le_mul_of_nonneg_left (due_le _ _ _ _ _ _ _) (sq_nonneg _))

lemma upper_good (h : Field r N W) (g : Pool r N (band u v))
    (gt : Pool r N (band z y)) (hd : Disjoint (band u v) (band z y))
    (ht : ∀ p ∈ band z y, Real.log p*(1-σ) ≤ 1) (hs : σ ≤ 1)
    (hr : Room Y L z y r R) (hz : 1 < z) (hg : Q ≤ r)
    (hb : 0 < B) (p : Pad N A M (band u v) L H)
    (hj : 1+16*A ≤ J) (hy : Z+16*A ≤ 10*Y) :
    Factor A M L (invs (Ioc 0 (N^4))) H u v (due N r (band z y) W B σ z) (Ioc 0 (N^4))
      (upper N (band u v) (band z y) W B) W (fun a => a.inBox Q Z ∧ J < |a.t|) := by
  constructor
  · apply p.space h g
    intro n
    obtain ⟨⟨h1,h2,_⟩,_⟩ := cap_tail (paid_le h.toPosMul (band u v) n).1
      (paid_le h.toPosMul (band u v) n).2 hb
    exact ⟨h1,h2⟩
  rintro a ⟨ha,he⟩ t hh
  refine (upper_factor h g gt.prime hb (a.shift t)).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left ?_ _) (sq_nonneg _))
  refine rect_bound h g.prime gt hd hr hz hs ht (ha.1.trans hg) ?_ ?_
  · change 1 ≤ |a.t+t|
    have hk := abs_add_le (a.t+t) (-t)
    rw [add_neg_cancel_right,abs_neg] at hk
    linarith only [hk,hh,hj,he]
  · change |a.t+t| ≤ _
    exact (abs_add_le _ _).trans ((add_le_add ha.2.1 hh).trans hy)
end Mark

end DM
end

-- Orchestra
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

variable {M A K R : ℕ} {a : Sound} {J Y L H G F Z Δ δ : ℝ}

variable {u v : ℝ}

structure Ready (W : ℕ → ℝ) (N Q r M A K R : ℕ) (Y L u v z y J Z σ B c E F G H Δ : ℝ) :
    Prop where
  base : Field r N W
  mark : Pool r N (band u v)
  rest : Pool r N (band z y)
  apart : Disjoint (band u v) (band z y)
  major : Room Y L u v r R
  minor : Room Y L z y r R
  largem : 1 < u
  larger : 1 < z
  test : ∀ p ∈ band z y, Real.log p*(1-σ) ≤ 1
  ref : Reference N Q r M σ J Y Z G F
  pad : Pad N A M (band u v) L H
  height : 1 + 16*A ≤ J
  size : Z + 16*A ≤ 10*Y
  room : K*A ≤ R
  clip : 0 < B
  expense : 0 ≤ H
  nn : 0 ≤ E
  bound : law N Q (column (band u v) W) c σ E
  low : lowCost M σ E J + |ratio r c| * F ≤ H
  cost : 2*dualPrice R L u v (due N r (band z y) W B σ z) + K*(H+H) ≤
    Δ * invs (roughBlock r M)

theorem Ready.peaks (h : Ready W N Q r M A K R Y L u v z y J Z σ B c E F G H Δ) :
    Sound.peaks r Q K Z (Δ * invs (roughBlock r M)) (roughBlock r M)
      (target (band u v) W B (ratio r c)) := by
  have ht := h.rest.prime
  have h1 := upper_good h.base h.mark h.rest h.apart h.test h.ref.regular.2.2.2.2.1
    h.minor h.larger h.ref.q h.clip h.pad h.height h.size
  have h2 := lost_factor h.base h.mark ht h.clip h.pad Q Z J σ z
  have hh : Z+16*A ≤ 32*Y := by linarith only [h.size,h.major.Y_big]
  refine by_factors (fun a => J < |a.t|) h1 h2 h.major h.largem h.ref.q hh (h.mark.abs h.base)
    h.pad.order h.pad.mass (due_nn _ _ _ _ h.clip _ _) h.room h.expense h.cost ?_ ?_
  · intro a ha he
    exact (discount_high h.base h.mark ht h.ref ha he B (ratio r c)).trans
      (add_le_add_right ((le_add_of_nonneg_left (lowCost_nn M σ h.nn h.ref.large.le)).trans h.low) _)
  intro a ha he
  exact (discount_low h.base h.mark ht h.ref ha (le_of_not_gt he) h.bound h.nn B).trans
    (add_le_add_right h.low _)

def width (N : ℕ) (B d : ℝ) := 64*Real.log N^2*B+|d|

lemma target_size (h : Field r N W) (g : Pool r N P) (hb : 0 < B)
    (hn : 0 < n) (hu : n ≤ N) (d : ℝ) :
    ‖target P W B d n‖ ≤ width N B d := by
  refine (norm_sub_le ..).trans (add_le_add (twice_bound g h hb hn hu) ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]

def dark (n : ℕ) (δ B E : ℝ) :=
  (B+1)*(1320*δ+80*Window.tol n Window.dy δ) + n*(40*(2*E))

theorem Ready.out (h : Ready W N Q r M A K R Y L u v z y J Z σ B c E F G H Δ)
    (hF : 0 ≤ F) (hi : 0 < invs (roughBlock r M))
    (hc : Δ * invs (roughBlock r M) < K*F) (hd : Δ ≤ 1)
    (hn : 0 < n) (he : 0 < δ) (he' : δ ≤ 1/2) (hm : 1 ≤ δ*M) :
    ∃ d : ℕ → ℂ, (∀ i, ‖d i‖ ≤ Δ) ∧
      ∀ a : Sound, a.q ≤ Q → |a.t|+16+16*n ≤ Z →
      ‖∑ i ∈ block M, Sound.column r (fun k => target (band u v) W B (ratio r c) k - d k)
        i * a.val i‖ / M ≤ dark n δ (width N B (ratio r c)) F := by
  refine residual h.pad.mass hn he he' hm (fun i hi => ?_) ?_ hi h.peaks h.ref.off h.ref.q hF hc hd
  · exact target_size h.base h.mark h.clip (sifted_block r M i hi).1
      ((mem_Ioc.mp (mem_filter.mp hi).1).2.trans h.pad.broad) _
  · have hb := h.clip
    unfold width
    positivity
end Mark

end DM
end

-- Scales
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

def ll (N : ℕ) := Real.log (Real.log N)
def pw (d : ℝ) (N : ℕ) := Real.exp (d*ll N)
def top (d : ℝ) (N : ℕ) := Real.exp (pw d N)
def num (d : ℝ) (N : ℕ) := ⌈pw d N⌉₊
def bottom (d : ℝ) (N : ℕ) := ⌊top d N⌋₊

lemma ll_top : Tendsto ll atTop atTop := Real.tendsto_log_atTop.comp tlog
lemma pw_pos (d : ℝ) (N : ℕ) : 0 < pw d N := Real.exp_pos _
lemma top_pos (d : ℝ) (N : ℕ) : 0 < top d N := Real.exp_pos _
lemma top_one (d : ℝ) (N : ℕ) : 1 < top d N := Real.one_lt_exp_iff.mpr (pw_pos _ _)
lemma log_pw (d : ℝ) (N : ℕ) : Real.log (pw d N) = d*ll N := Real.log_exp _
lemma log_top (d : ℝ) (N : ℕ) : Real.log (top d N) = pw d N := Real.log_exp _
lemma pw_eq (hN : 0 < Real.log N) (d : ℝ) : pw d N = Real.log N ^ d := by
  rw [Real.rpow_def_of_pos hN,mul_comm];rfl

lemma pw_one (hN : 0 < Real.log N) : pw 1 N = Real.log N := by
  rw [pw_eq hN,Real.rpow_one]

lemma pw_zero (N : ℕ) : pw 0 N = 1 := by simp [pw]
lemma pw_add (a b : ℝ) (N : ℕ) : pw (a+b) N = pw a N*pw b N := by
  rw [pw,add_mul,Real.exp_add];rfl
lemma pw_sub (a b : ℝ) (N : ℕ) : pw (a-b) N = pw a N/pw b N := by
  rw [pw,sub_mul,Real.exp_sub];rfl
lemma pw_neg (a : ℝ) (N : ℕ) : pw (-a) N = 1/pw a N := by
  rw [pw,neg_mul,Real.exp_neg,one_div];rfl
lemma pw_mono (hN : 0 ≤ ll N) (h : a ≤ b) : pw a N ≤ pw b N :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hN)
lemma pw_lt (hN : 0 < ll N) (h : a < b) : pw a N < pw b N :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h hN)

lemma pw_big (hd : 0 < d) : Tendsto (pw d) atTop atTop :=
  Real.tendsto_exp_atTop.comp (ll_top.const_mul_atTop hd)
lemma top_big (hd : 0 < d) : Tendsto (top d) atTop atTop :=
  Real.tendsto_exp_atTop.comp (pw_big hd)
lemma bottom_big (hd : 0 < d) : Tendsto (bottom d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (top_big hd)
lemma pw_num (d : ℝ) (N : ℕ) : pw d N ≤ num d N := Nat.le_ceil _
lemma num_pos (d : ℝ) (N : ℕ) : 0 < num d N :=
  Nat.cast_pos.mp ((pw_pos _ _).trans_le (pw_num _ _))

lemma arbitrary (h : a < b) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c*pw a N < pw b N := by
  filter_upwards [(pw_big (sub_pos.mpr h)).eventually_gt_atTop c] with N hN
  rw [pw_sub,lt_div_iff₀ (pw_pos _ _)] at hN
  exact hN
end Scale

end DM
end

-- Growth
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

def grow (a : ℝ) (f : ℕ → ℝ) := ∀ b : ℝ, a < b →
  ∀ᶠ N : ℕ in atTop, 0 ≤ f N ∧ f N ≤ pw b N

def vanish (f : ℕ → ℝ) := ∀ a, grow a f

lemma grow.nn (h : grow a f) : ∀ᶠ N in atTop, 0 ≤ f N :=
  (h (a+1) (by linarith)).mono fun _ h => h.1

lemma grow.le (h : grow a f) (hb : a < b) : ∀ᶠ N in atTop, f N ≤ pw b N :=
  (h _ hb).mono fun _ h => h.2

lemma grow.lt (h : grow a f) (hb : a < b) : ∀ᶠ N in atTop, f N < pw b N := by
  obtain ⟨d,hd,hb⟩ := exists_between hb
  filter_upwards [h.le hd,ll_top.eventually_gt_atTop 0] with N hh hm
  exact hh.trans_lt (pw_lt hm hb)

lemma grow.up (h : grow a f) (hb : a ≤ b) : grow b f := fun _ he => h _ (hb.trans_lt he)

lemma grow.of_le (h : grow a f) (hs : ∀ᶠ N in atTop, 0 ≤ g N ∧ g N ≤ f N) :
    grow a g := by
  intro b hb
  filter_upwards [h.le hb,hs] with N hn he
  exact ⟨he.1,he.2.trans hn⟩

lemma grow.congr (h : grow a f) (hs : ∀ᶠ N in atTop, f N = g N) : grow a g := by
  intro b hb
  filter_upwards [h _ hb,hs] with N he hn
  rwa [← hn]

lemma pw_grow (a : ℝ) : grow a (pw a) := by
  intro b hb
  filter_upwards [ll_top.eventually_ge_atTop 0] with N hn
  exact ⟨(pw_pos _ _).le,pw_mono hn hb.le⟩

lemma grow_const (ha : 0 ≤ a) : grow 0 (fun _ => a) := by
  intro b hb
  exact ((pw_big hb).eventually_ge_atTop a).mono (fun _ h => ⟨ha,h⟩)

lemma grow.mul (hf : grow a f) (hg : grow b g) :
    grow (a+b) (fun N => f N * g N) := by
  intro d hd
  let e := (d-(a+b))/2
  have he : 0 < e := half_pos (sub_pos.mpr hd)
  filter_upwards [hf (a+e) (by linarith),hg (b+e) (by linarith)] with N h1 h2
  exact ⟨mul_nonneg h1.1 h2.1,(mul_le_mul h1.2 h2.2 h2.1 (pw_pos _ _).le).trans_eq
    (by rw [← pw_add,show a+e+(b+e) = d by unfold e;ring])⟩

lemma grow.pair (hf : grow a f) (hg : grow a g) :
    grow a (fun N => f N + g N) := by
  intro d hd
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  filter_upwards [hf _ hb,hg _ hb,arbitrary hb' 2] with N h1 h2 he
  exact ⟨add_nonneg h1.1 h2.1,(add_le_add h1.2 h2.2).trans (by linarith)⟩

lemma grow.add (hf : grow a f) (hg : grow b g) :
    grow (max a b) (fun N => f N + g N) :=
  (hf.up (le_max_left _ _)).pair (hg.up (le_max_right _ _))

lemma grow.left (hf : grow a f) (hc : 0 ≤ c) : grow a (fun N => c*f N) := by
  simpa only [zero_add] using (grow_const hc).mul hf

lemma grow.right (hf : grow a f) (hc : 0 ≤ c) : grow a (fun N => f N*c) := by
  simpa only [add_zero] using hf.mul (grow_const hc)

lemma grow.sq (hf : grow a f) : grow (a+a) (fun N => f N^2) := by
  simpa only [pow_two] using hf.mul hf

lemma grow.div (hf : grow a f) (hg : grow b (fun n => 1/g n)) :
    grow (a+b) (fun N => f N / g N) := by
  simpa only [mul_one_div] using hf.mul hg

lemma grow.dp (hf : grow a f) (b : ℝ) : grow (a-b) (fun N => f N/pw b N) := by
  have hg : grow (-b) (fun n => 1/pw b n) :=
    (pw_grow _).congr (Eventually.of_forall fun _ => pw_neg _ _)
  exact hf.div hg
end Scale

end DM
end
