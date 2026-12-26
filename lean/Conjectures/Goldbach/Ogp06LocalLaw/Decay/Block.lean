import Conjectures.Goldbach.Ogp06LocalLaw.Moments.Sample

section
/-!
Use the short convolution on a half-open dyadic block. The sharp weights
are dominated there by a positive sample with a power level of distribution.
-/
noncomputable section
open Finset Filter OGP.Shift
open scoped Classical
namespace OGP.Gain.Pairs

def block (h : ℤ) (X : ℕ) := indices h X \ indices h (X/2)

def testSum (W : ℕ → ℝ) (h : ℤ) (z : ℂ) (s : Finset ℕ) :=
  ∑ n ∈ s, (W n:ℂ) * z ^ omega (index h n)

def portion (W : ℕ → ℝ) (h : ℤ) (z : ℂ) (X : ℕ) := testSum W h z (indices h X)

def domination (W : ℕ → ℝ) (X : ℕ) (C : ℝ) (A : Sample) : Prop :=
  (∀ n ∈ A.s, 0 < n ∧ n ≤ X^2) ∧ A.total ≤ C ∧
  ∀ n ∈ Ioc (X/2) X, n ∈ A.s ∧ W n ≤ C*X*A.w n

def Control (W : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ A : Sample,
    AP N ((X:ℝ)^δ) A ∧ domination W X C A

variable {W : ℕ → ℝ} {η Y C : ℝ} {H X N n : ℕ} {z : ℂ} {h : ℤ} {A : Sample}

lemma index_mem (hn : n ∈ indices h X) : 1 ≤ n ∧ n ≤ X ∧ 0 < (n:ℤ)+h := by
  simp only [indices,mem_filter,mem_Icc] at hn
  exact ⟨hn.1.1,hn.1.2,hn.2⟩

lemma sub_indices (h : ℤ) (X : ℕ) : indices h (X/2) ⊆ indices h X :=
  filter_subset_filter _ (Icc_subset_Icc_right (Nat.div_le_self _ _))

lemma block_mem (hn : n ∈ block h X) : n ∈ Ioc (X/2) X ∧ 0 < (n:ℤ)+h := by
  obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
  obtain ⟨h₁,h₂,h₃⟩ := index_mem hn
  exact ⟨mem_Ioc.mpr ⟨lt_of_not_ge fun h => hn' (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h⟩,h₃⟩),h₂⟩,h₃⟩

lemma portion_split (W : ℕ → ℝ) (h : ℤ) (z : ℂ) (X : ℕ) :
    portion W h z X = testSum W h z (block h X) + portion W h z (X/2) :=
  (sum_sdiff (sub_indices h X)).symm

lemma block_test (e : Regime η H) (hc : Cancel W η H) (hz : ‖z‖ = 1)
    (hh : h ≠ 0) (hx : 4*(1+X+h.natAbs) < H) (hd : h.natAbs ∣ H) (hl : (h.natAbs:ℝ) ≤ Real.log H) :
    ‖∑ n ∈ block h X, (W n:ℂ)*convSum (kernel η H) (beta z η H) (index h n)‖ ≤
      2 * ((H:ℝ)/(Real.log H)^(1/8:ℝ)) := by
  let f (n : ℕ) := (W n:ℂ)*shifted (convSum (kernel η H) (beta z η H)) h n
  have he : (∑ n ∈ block h X, (W n:ℂ) * convSum (kernel η H) (beta z η H) (index h n)) =
      ∑ n ∈ block h X, f n := by
    refine sum_congr rfl fun n hn => ?_
    rw [index_pos (block_mem hn).2]; rfl
  rw [he,block,sum_sdiff_eq_sub (sub_indices _ _),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (hc X h hh hx hd hl _ (beta_ok e hz))
    (hc (X/2) h hh (by omega) hd hl _ (beta_ok e hz)))

lemma block_cost (s : Scales η H N h Y) (ha : AP N Y A) (hc : 0 < C) (hx : X ≤ H)
    (hd : domination W X C A) :
    ∑ n ∈ block h X, W n * priceAt η H (index h n) ≤
      C*X * (budget η * (C+1) * center H) := by
  obtain ⟨hs,ht,hW⟩ := hd
  have hsub : block h X ⊆ A.s := fun n hn => (hW _ (block_mem hn).1).1
  have hq := s.price ha (fun n hn => ⟨(hs _ hn).1,(hs _ hn).2.trans (Nat.pow_le_pow_left hx _)⟩)
  have hp := priceAt_nn s.toRegime
  calc
    _ ≤ ∑ n ∈ block h X, C*X * (A.w n * priceAt η H (index h n)) := by
      refine sum_le_sum fun n hn => ?_
      rw [← mul_assoc (C*X)]
      exact mul_le_mul_of_nonneg_right (hW _ (block_mem hn).1).2 (hp _)
    _ ≤ ∑ n ∈ A.s, C*X * (A.w n * priceAt η H (index h n)) :=
      sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
        mul_nonneg (by positivity) (mul_nonneg (A.nn _ hn) (hp _))
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (hq.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ht])
        (budget_pos _).le) s.toRegime.pos.le

end OGP.Gain.Pairs
end
end

section
/-! Inequality for the Fourier sum on a dyadic interval. -/
noncomputable section
open Finset Filter OGP.Shift
open scoped Classical
namespace OGP.Gain.Pairs

variable {W : ℕ → ℝ} {η Y C : ℝ} {H X N : ℕ} {z : ℂ} {h : ℤ} {A : Sample}

lemma block_residual (e : Regime η H) (hz : ‖z‖ = 1) (hw : ∀ n, 0 ≤ W n) (h : ℤ) (X : ℕ) :
    ‖z^2 * (∑ n ∈ block h X, (W n:ℂ)*convSum (kernel η H) (beta z η H) (index h n)) -
      multiplier z H * testSum W h z (block h X)‖ ≤
      ∑ n ∈ block h X, W n * priceAt η H (index h n) := by
  rw [testSum,mul_sum,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  have hh := (block_mem hn).2
  have hp : 0 < index h n := by rw [index_pos hh]; omega
  rw [mul_left_comm (z^2),mul_left_comm (multiplier z H),← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)]
  exact mul_le_mul_of_nonneg_left (second_difference e hz hp) (hw n)

lemma residual_triangle {F T : ℂ} {u v : ℝ} (hz : ‖z‖ = 1)
    (hf : ‖F‖ ≤ u) (hd : ‖z^2 * F - multiplier z H * T‖ ≤ v) :
    mass (inserts H)^2 * ‖1-z‖^2 * ‖T‖ ≤ u + v := by
  rw [← multiplier_norm,← norm_mul]
  have hf' : ‖z^2 * F‖ ≤ u := by
    rwa [norm_mul,norm_pow,hz,one_pow,one_mul]
  exact (norm_le_norm_add_norm_sub (z^2 * F) (multiplier z H * T)).trans (add_le_add hf' hd)

lemma block_bound (s : Scales η H N h Y) (ha : AP N Y A) (hc : 0 < C)
    (hW : ∀ n, 0 ≤ W n) (hd : domination W X C A) (hcancel : Cancel W η H)
    (hx : 4*(1+X+h.natAbs) < H) (hdiv : h.natAbs ∣ H) (hz : ‖z‖ = 1) :
    mass (inserts H)^2 * ‖1-z‖^2 * ‖testSum W h z (block h X)‖ ≤
      2 * ((H:ℝ)/(Real.log H)^(1/8:ℝ)) + C*X * (budget η * (C+1) * center H) := by
  have hb := block_cost s ha hc (by omega : X ≤ H) hd
  have ht := block_test s.toRegime hcancel hz s.shift hx hdiv s.shift_small
  have hu := (block_residual s.toRegime hz hW h X).trans hb
  exact residual_triangle hz ht hu

lemma center_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : center x ≤ center y :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hxy)

lemma downscale {η C K x y u L H X B : ℝ}
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hH : H = K*X)
    (hl : 1 ≤ L) (hy : 1 ≤ y) (hxy : x ≤ y) (hu : y/200 ≤ u) (hb : 0 ≤ B)
    (h : u^2 * B ≤ 2 * (H/L^(1/8:ℝ)) + C*X * (budget η * (C+1) * y)) :
    x * B ≤ 40000 * (2*K+C*budget η*(C+1)) * X := by
  have hY := zero_lt_one.trans_le hy
  have hlu := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)
  have hH0 : 0 ≤ H := hH.symm ▸ mul_nonneg hK hX
  have hm := (div_le_self hH0 hlu).trans (le_mul_of_one_le_right hH0 hy)
  have hl' : x*y ≤ 40000*u^2 := by
    have hl'' := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [hl'',mul_le_mul_of_nonneg_right hxy hY.le]
  apply le_of_mul_le_mul_right _ hY
  have ht := mul_le_mul_of_nonneg_right hl' hb
  rw [hH] at hm h
  linarith only [ht,h,hm]

def blockConstant (K C η : ℝ) := 40000 * (2*K+C*budget η*(C+1))

lemma block_decay {K : ℕ} (s : Scales η H N h Y) (ha : AP N Y A) (hc : 0 < C)
    (hW : ∀ n, 0 ≤ W n) (hd : domination W X C A) (hcancel : Cancel W η H)
    (hx : 4*(1+X+h.natAbs) < H) (hdiv : h.natAbs ∣ H) (he : H = K*X) (hx1 : 1 < X)
    (hz : ‖z‖ = 1) :
    center X * (‖1-z‖^2 * ‖testSum W h z (block h X)‖) ≤ blockConstant K C η * X := by
  have h := block_bound s ha hc hW hd hcancel hx hdiv hz
  rw [mul_assoc (mass (inserts H)^2)] at h
  exact downscale (C := C) (η := η) (Nat.cast_nonneg K) (Nat.cast_nonneg X)
    (by exact_mod_cast he) (by linarith only [s.large]) (by linarith only [s.bigY])
    (center_mono (by exact_mod_cast hx1) (by exact_mod_cast (show X ≤ H by omega))) s.lower
    (by positivity) h

end OGP.Gain.Pairs
end
end

section
/-! Choose a common height divisible by the fixed shift. -/
noncomputable section
open Finset Filter OGP.Shift
open scoped Classical
namespace OGP.Gain.Pairs

variable {W : ℕ → ℝ} {N : ℕ} {h : ℤ}

lemma control_dyad (hN : 0 < N) (hW : ∀ n, 0 ≤ W n) (hw : Uniform W)
    (hm : Control W N) (hh : h ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 →
      center X * (‖1-z‖^2 * ‖testSum W h z (block h X)‖) ≤ D * X := by
  obtain ⟨δ,C,hδ,hC,hA⟩ := hm
  obtain ⟨η,he,h1,ht⟩ := release hw
  let K := 16*h.natAbs
  have hp := Int.natAbs_pos.mpr hh
  have hk : 0 < K := by unfold K; positivity
  have htK : Tendsto (fun X => K*X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hk) (tendsto_id (α := ℕ))
  have hb := budget_pos η
  refine ⟨blockConstant K C η,by unfold blockConstant; positivity,?_⟩
  filter_upwards [hA,htK.eventually ht,htK.eventually (scales he h1 hN hh
    (by positivity : 0 < δ/2)),eventually_ge_atTop K,eventually_gt_atTop 1]
    with X hA hu hs hx hx1 z hz
  obtain ⟨A,ha,hd⟩ := hA
  have hhY : ((K*X:ℕ):ℝ)^(δ/2) ≤ (X:ℝ)^δ := by
    have h : ((K*X:ℕ):ℝ) ≤ (X:ℝ)^2 := by rw [sq,Nat.cast_mul]; gcongr
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity : 0 ≤ δ/2)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),Nat.cast_ofNat,show 2*(δ/2) = δ by ring]
  have hX : 4*(1+X+h.natAbs) < K*X := by
    unfold K
    nlinarith only [hx1,hp,Nat.le_mul_of_pos_right h.natAbs (by omega : 0 < X),
      Nat.le_mul_of_pos_left X hp]
  have hdiv : h.natAbs ∣ K*X := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact block_decay (hs _ hhY) ha hC hW hd hu hX hdiv rfl hx1 hz

end OGP.Gain.Pairs
end
end

section
/-! Sum the block estimates with a small loss in the iterated logarithm. -/
noncomputable section
open Finset Filter OGP.Shift
open scoped Classical
namespace OGP.Gain.Pairs

def Decay (W : ℕ → ℝ) (h : ℤ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 →
    center X * (‖1-z‖^2 * ‖portion W h z X‖) ≤ D * X

variable {W : ℕ → ℝ} {N X T : ℕ} {h : ℤ} {z : ℂ}

lemma portion_le (hw : ∀ n, 0 ≤ W n) (h : ℤ) (hz : ‖z‖ = 1) (X : ℕ) :
    ‖portion W h z X‖ ≤ ∑ n ∈ Ioc 0 X, W n := by
  have hs : indices h X ⊆ Ioc 0 X := fun n hn => mem_Ioc.mpr
    ⟨(index_mem hn).1,(index_mem hn).2.1⟩
  unfold portion testSum
  refine (norm_sum_le (indices h X) (fun n => (W n:ℂ) * z ^ omega (index h n))).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := W)
    hs fun n _ _ => hw n))
  exact sum_le_sum fun n _ => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hw n),norm_pow,hz,one_pow,mul_one]

lemma center_half (hX : 3 ≤ X/2) (hy : 2 ≤ center (X/2:ℕ)) :
    center X ≤ 3/2 * center (X/2:ℕ) := by
  have h : X ≤ (X/2)^2 := by
    have hh : X ≤ 3*(X/2) := by omega
    exact hh.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hX)
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have ht : 1 < ((X/2:ℕ):ℝ) := by exact_mod_cast (show 1 < X/2 by omega)
  have he := center_mono hx (show (X:ℝ) ≤ ((X/2:ℕ):ℝ)^2 by exact_mod_cast h)
  have hp := Real.log_pos ht
  have hid : center (((X/2:ℕ):ℝ)^2) = Real.log 2 + center (X/2:ℕ) := by
    rw [center,Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne',center]
  rw [hid] at he
  linarith only [he,hy,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma small_start {B : ℝ} (ht : 3 ≤ T) (hX : T ≤ X) (hx : X/2 < T)
    (hy : 2 ≤ center X) (hu : ‖portion W h z X‖ ≤ B*X) (hz : ‖z‖ = 1) :
    center X * (‖1-z‖^2 * ‖portion W h z X‖) ≤ 4*B*center (2*T:ℕ)*X := by
  have hy' := center_mono (by exact_mod_cast (show 1 < X by omega) : 1 < (X:ℝ))
    (by exact_mod_cast (show X ≤ 2*T by omega) : (X:ℝ) ≤ ((2*T:ℕ):ℝ))
  have hc : 0 < center X := by linarith
  have hc' := hc.trans_le hy'
  have hz' : ‖1-z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,hz]; norm_num)
  calc
    _ ≤ center (2*T:ℕ) * (2^2 * (B*X)) := by gcongr
    _ = _ := by ring

lemma combine_half {B D x y u v w : ℝ} (hB : 4*B ≤ D) (hD : 0 < D)
    (hX : 0 ≤ x) (hc : x ≤ 3/2*y) (hw : 0 ≤ w) (hs : u ≤ v+w)
    (hb : x*v ≤ B*X) (hp : y*w ≤ D*(X/2:ℕ)) : x*u ≤ D*X := by
  have hx : ((X/2:ℕ):ℝ) ≤ (X:ℝ)/2 := (le_div_iff₀ (by norm_num)).mpr
    (by exact_mod_cast (Nat.div_mul_le_self X 2))
  have hh := hp.trans (mul_le_mul_of_nonneg_left hx hD.le)
  linarith only [mul_le_mul_of_nonneg_left hs hX,mul_le_mul_of_nonneg_right hc hw,
    hh,hb,mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) X)]

theorem decay_of_control (hN : 0 < N) (hW : ∀ n, 0 ≤ W n) (hw : Uniform W)
    (hm : Control W N) (hu : Upper W) (hh : h ≠ 0) : Decay W h := by
  obtain ⟨B,hB,hb⟩ := control_dyad hN hW hw hm hh
  obtain ⟨A,_,ha⟩ := hu
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((hb.and (centers.eventually_ge_atTop 2)).and (eventually_ge_atTop 3))
  have ht := (hT T le_rfl).2
  let D := max (4*B) (4*A*center (2*T:ℕ))
  have hd : 4*B ≤ D := le_max_left _ _
  have hd' := (by positivity : 0 < 4*B).trans_le hd
  refine ⟨D,hd',eventually_atTop.mpr ⟨T,?_⟩⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hx z hz
    have hy := (hT X hx).1.2
    rcases lt_or_ge (X/2) T with hsmall|hlarge
    · have hi := (portion_le hW h hz X).trans (ha X)
      exact (small_start ht hx hsmall hy hi hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    have hprev := ih (X/2) (by omega) hlarge z hz
    have hm := center_half (ht.trans hlarge) (hT _ hlarge).1.2
    have hs := norm_add_le (testSum W h z (block h X)) (portion W h z (X/2))
    rw [← portion_split] at hs
    have hc := mul_le_mul_of_nonneg_left hs (sq_nonneg ‖1-z‖)
    rw [mul_add] at hc
    exact combine_half hd hd' (by linarith only [hy]) hm (by positivity) hc ((hT X hx).1.1 z hz)
      hprev

end OGP.Gain.Pairs
end
end
