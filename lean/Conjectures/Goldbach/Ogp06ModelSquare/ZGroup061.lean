import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup060

-- ReflectI
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)
variable {i : ℕ} {c z : ℝ} {β : ℕ → ℂ}

def corr (W : ℕ → ℝ) (l : ℤ) (X : ℕ) (f : ℕ → ℂ) :=
  dotSum (indices l X) l f (fun n => (W n:ℂ))

lemma dot_scale (S : Finset ℕ) (l : ℤ) (f g : ℕ → ℂ) (a : ℂ) :
    dotSum S l f (fun n => a * g n) = a * dotSum S l f g := by
  simp only [dotSum,mul_sum,mul_assoc]

lemma shade_eq (W : ℕ → ℝ) (j : ℕ) (c x u : ℝ) (H w : ℕ)
    (S : Finset ℕ) (l : ℤ) (f : ℕ → ℂ) :
    dotSum S l f (fun n => (shade W j c x H w n:ℂ)) -
      factor W j c x u H w * dotSum S l f (fun n => (low W x H w n:ℂ)) =
      (alpha (onRough W j) c H:ℂ) * dotSum S l f
        (projected u H w (trim (height x) H W) (high W x H w)) := by
  rw [← dot_scale,← dot_sub,← dot_scale]
  refine sum_congr rfl fun n _ => ?_
  simp only [shade,shortShell,low,factor,projected,main,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

lemma compare_chain {a b c d e t : ℂ} {R : ℝ}
    (ha : ‖a-b‖ ≤ R) (hb : ‖b-c‖ ≤ R) (hc : ‖c-t*d‖ ≤ R) (he : ‖e-d‖ ≤ R) :
    ‖a-t*e‖ ≤ (1+‖t‖)*(3*R) := by
  have hr := (norm_nonneg _).trans ha
  have he' : ‖t*(e-d)‖ ≤ ‖t‖*R := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  rw [show a-t*e = (a-b)+(b-c)+(c-t*d)-t*(e-d) by ring]
  refine (norm_sub_le ..).trans (le_trans (add_le_add
    ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ha hb)) hc)) he') ?_)
  nlinarith [mul_nonneg (norm_nonneg t) hr]

lemma cash_small : ∀ᶠ H : ℕ in atTop, 4*pay H ≤ H*Scale.pw (-(58/10000)) H ∧
    Scale.pw grain H * pay H ≤ H*Scale.pw (-(58/10000)) H ∧
    3*(H*Scale.pw (-(58/10000)) H) ≤ H*Scale.pw (-(56/10000)) H := by
  filter_upwards [pay_saving 4 (by norm_num) (by norm_num : -(59/10000:ℝ) < -(58/10000)),
    grow_ll.nn,((pw_grow (-(58/10000))).left (by norm_num : (0:ℝ) ≤ 3)).le
      (by norm_num : -(58/10000:ℝ) < -(56/10000))] with H hp hh he
  refine ⟨hp,?_,?_⟩
  · rw [Twin.pay,mul_left_comm,← pw_add]
    exact mul_le_mul_of_nonneg_left (pw_mono hh (by norm_num [grain])) (Nat.cast_nonneg _)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
end Center

end DM
end

-- SecondComparison
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)
variable {i : ℕ} {c z : ℝ} {β : ℕ → ℂ}

def matched (W V : ℕ → ℝ) (l : ℤ) (H X w : ℕ) (z : ℝ) :=
  ∀ f, Dom V f →
    ‖corr W l X f - (z:ℂ) * corr (front W w) l X f‖ ≤
      (1+|z|)*(H * Scale.pw (-(56/10000)) H)

lemma direct_match (ha : Account W V J j κ Z c l x y u H i)
    (ht : ∀ W U, (∀ n, 0 < n → |W n| ≤ Scale.pw (height x) H) →
      (∀ n, 0 < n → |U n| ≤ Scale.pw (height x) H) → ∀ f, Dom V f →
      ‖dotSum (direct (witness H) l X) l f (projected u H w W U)‖ ≤ (H:ℝ)/Real.log H)
    (hf : Dom V f) :
    ‖dotSum (direct (witness H) l X) l f (fun n => (shade W j c x H w n:ℂ)) -
      factor W j c x u H w * dotSum (direct (witness H) l X) l f (fun n => (low W x H w n:ℂ))‖ ≤
        Scale.pw grain H * pay H := by
  rw [shade_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ha.mild ((ht _ _ (trim_bd _ H ha.first.nn)
    (trim_bd _ H (further_nn ha.first.toPosMul H w)) f hf).trans ha.log)
    (norm_nonneg _) (pw_pos _ _).le

lemma front_norm (ha : Account W V J j κ Z c l x y u H i) (hx : ShiftBox H X l)
    (hj : J ≤ w) (hr : w ≤ root H) (hf : Dom V f) :
    ‖corr (front W w) l X f‖ ≤ 2*(H * Scale.pw (1/10000) H) := by
  have ho : Allowed W J H (front W w) := Or.inr ⟨w,hj,hr,rfl⟩
  have hs := scope_of hx
  rw [two_mul]
  refine (dot_piece _ _ _ _ (SoundPair J l x y u H)).trans (add_le_add ?_ ?_)
  · have ht := ha.ledger.both _ ⟨hs.sub (filter_subset _ _),fun _ hn => (mem_filter.mp hn).2⟩ _ ho
    exact (dot_abs ..).trans (compare_exact hf (front_mul ha.first.toPosMul w).nn ht)
  · refine (ha.bad hf (hs.sub (filter_subset _ _)) (fun _ hn => (mem_filter.mp hn).2)
      (routine.allowed ha.first ha.hz ho)).trans ?_
    exact mul_le_mul_of_nonneg_left (pw_mono ha.ll (by norm_num)) (Nat.cast_nonneg _)

theorem second_compare (hw : Tame J κ Z W) (hv : Tame J κ Z V) (hb : Base j (onRough W j) c)
    (h : Control J κ l x y u) (hl : l ≠ 0) (hr : Robust V) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ X, ShiftBox H X l →
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ root H →
        matched W V l H X w (factor W j c x u H w) := by
  obtain ⟨K,hk,ht⟩ := wide_i hr (h.gap.trans h.wider) h.thin (height x) l
  refine ⟨K,hk,?_⟩
  filter_upwards [accounts hw hv hb h hl 0,ht,first_compare hw hv hb h hl hr,cash_small,
    (pw_big (zero_lt_one.trans_le hk)).eventually_ge_atTop J]
    with H ha hi he hp hj X hx w hw' hr' f hf
  have hj' : J ≤ w := Nat.cast_le.mp (hj.trans hw')
  have hh := compare_chain (he X hx f hf) ((restore_shade ha hx hf hr').trans hp.1)
    ((direct_match ha (hi X hx w hw' hr') hf).trans hp.2.1)
    ((restore_low ha hx hf hj' hr').trans hp.1)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hp.2.2 (by positivity))
end Center

end DM
end

-- SmoothPair
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma box_divisors (hp : primes P) (hn : 0 < n) (he : n ≤ N) (hs : smoothOn P n) :
    (Sift.box N P).filter (fun a => a ∣ n) = n.divisors := by
  ext a
  rw [mem_filter,Nat.mem_divisors]
  refine ⟨fun h => ⟨h.2,hn.ne'⟩,fun h => ⟨sm_sub_box hp N ?_,h.1⟩⟩
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1).trans he⟩,
    smooth_mono hn h.1 hs⟩

lemma box_pair (hp : primes P) (hn : 0 < n) (ha : a ∈ Sift.box N P) (hb : b ∈ Sift.box N P) :
    a*b ∣ n ↔ a*b ∣ part P n := by
  refine ⟨fun hd => ?_,fun hd => hd.trans (part_dvd hp _)⟩
  have hs : smoothOn P (a*b) := by
    intro p he
    rw [Nat.primeFactors_mul (box_pos ha).ne' (box_pos hb).ne'] at he
    exact (mem_union.mp he).elim (fun h => box_smooth hp ha h) (fun h => box_smooth hp hb h)
  have hh := part_sub hp hp (Subset.rfl) hn hd
  rwa [part_id hp (Nat.mul_pos (box_pos ha) (box_pos hb)) hs] at hh

lemma inverse_pair (hn : 0 < n) (W : ℕ → ℝ) :
    (∑ a ∈ n.divisors, (moebius a:ℝ) * ∑ b ∈ (n/a).divisors, W b) = W n := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f:=W) (g:=fun m => ∑ b ∈ m.divisors, W b)).mp
    (fun _ _ => rfl) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun a m => (moebius a:ℝ) * ∑ b ∈ m.divisors, W b)] at h
  exact h

lemma full_pair (hp : primes P) (hn : 0 < n) (he : n ≤ N) (hs : smoothOn P n)
    (W : ℕ → ℝ) :
    (∑ a ∈ Sift.box N P, ∑ b ∈ Sift.box N P, if a*b ∣ n then (moebius a:ℝ)*W b else 0) = W n := by
  refine Eq.trans ?_ (inverse_pair hn W)
  rw [← box_divisors hp hn he hs,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases hd : a ∣ n
  · rw [ite_eq_left hd,← box_divisors hp (Mark.pos_div hn hd) ((Nat.div_le_self _ _).trans he)
      (smooth_mono hn (Nat.div_dvd_of_dvd hd) hs),mul_sum,sum_filter]
    simp only [Nat.dvd_div_iff_mul_dvd hd]
  · rw [ite_eq_right hd]
    exact sum_eq_zero fun b _ => ite_eq_right (fun h => hd (dvd_trans (dvd_mul_right a b) h))

lemma smooth_pair (hp : primes P) (hn : 0 < n) (he : n ≤ N) (W : ℕ → ℝ) :
    (∑ a ∈ Sift.box N P, ∑ b ∈ Sift.box N P, if a*b ∣ n then (moebius a:ℝ)*W b else 0) =
      W (part P n) := by
  refine Eq.trans ?_ (full_pair hp (part_pos hp n) ((Nat.le_of_dvd hn (part_dvd hp n)).trans he)
    (part_smooth hp n) W)
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [box_pair hp hn ha hb]
end Cal

end DM
end

-- BoxAverage
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def uni (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))
def raw (P : Finset ℕ) (W : ℕ → ℝ) := ∏ p ∈ P, ∑' j : ℕ, localW p W j
def euler (P : Finset ℕ) (W : ℕ → ℝ) := uni P * raw P W

lemma uni_local (hp : p.Prime) (hN : 0 < N) :
    ∑ j ∈ range (N+1), (moebius (p^j):ℝ) / ((p^j:ℕ):ℝ) = 1-1/(p:ℝ) := by
  rw [sum_range_succ',sum_eq_single_of_mem 0 (mem_range.mpr hN)]
  · simp [moebius_apply_prime hp,sub_eq_add_neg,add_comm,neg_div]
  · intro j _ hj
    simp [moebius_apply_prime_pow hp (Nat.succ_ne_zero j),hj]

lemma uni_box (hp : primes P) (hN : 0 < N) :
    ∑ a ∈ Sift.box N P, (moebius a:ℝ) / a = uni P := by
  rw [box_prod hp N _ (by simp) (fun m n _ _ hc => ?_)]
  · exact prod_congr rfl fun p he => uni_local (hp _ he) hN
  · rw [isMultiplicative_moebius.map_mul_of_coprime hc,Int.cast_mul,Nat.cast_mul,mul_div_mul_comm]

lemma main_sum (hp : primes P) (hN : 0 < N) (hw : PosMul W) (X : ℕ) :
    (∑ a ∈ Sift.box N P, ∑ b ∈ Sift.box N P, (X/(a*b:ℝ)) * ((moebius a:ℝ)*W b)) =
      X * (uni P * localProd N W P) := by
  have h := (box_tilt hw hp N 1).trans (cash_one hw P N)
  rw [← uni_box hp hN,← h,sum_mul,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [tilt,Real.rpow_one,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

lemma count_pair (hp : primes P) (hx : X ≤ N) (W : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 X, W (part P n)) =
      ∑ a ∈ Sift.box N P, ∑ b ∈ Sift.box N P, ((X/(a*b):ℕ):ℝ) * ((moebius a:ℝ)*W b) := by
  refine Eq.trans (sum_congr rfl (fun n hn =>
    (smooth_pair hp (mem_Ioc.mp hn).1 ((mem_Ioc.mp hn).2.trans hx) W).symm)) ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter,Mark.sum_multiples (Nat.mul_pos (box_pos ha) (box_pos hb)) X
    (fun _ _ => (moebius a:ℝ)*W b),sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
end Cal

end DM
end

-- BoxError
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma floor_err (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hy : 0 < y) :
    |(⌊y⌋₊:ℝ)-y| ≤ y^σ := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hy.le)),neg_sub]
  rcases le_total y 1 with he|he
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_ge hy he hσ'
  exact (show y - (⌊y⌋₊:ℝ) ≤ 1 by linarith [Nat.sub_one_lt_floor y]).trans
    (Real.one_le_rpow he hσ)

lemma term_err (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hw : PosMul W)
    (hX : 0 < X) (ha : 0 < a) (hb : 0 < b) :
    |((X/(a*b):ℕ):ℝ)*((moebius a:ℝ)*W b) - (X/(a*b:ℝ))*((moebius a:ℝ)*W b)| ≤
      (X:ℝ)^σ * (tilt σ (fun _ => 1) a * tilt σ W b) := by
  have hm : |(moebius a:ℝ)| ≤ 1 := by
    rw [← Int.cast_abs];exact_mod_cast (abs_moebius_le_one (n:=a))
  have ht := floor_err hσ hσ' (by positivity : 0 < (X:ℝ)/(↑(a*b):ℝ))
  rw [Nat.floor_div_natCast,Nat.floor_natCast,Nat.cast_mul] at ht
  rw [← sub_mul,abs_mul,abs_mul,abs_of_nonneg (hw.nn b)]
  refine (mul_le_mul ht (mul_le_of_le_one_left (hw.nn _) hm)
    (mul_nonneg (abs_nonneg _) (hw.nn _)) (by positivity)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  unfold tilt
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma box_err (hp : primes P) (hX : 0 < X) (hx : X ≤ N)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hw : PosMul W) :
    |(∑ n ∈ Ioc 0 X, W (part P n)) - X * (uni P * localProd N W P)| ≤
      (X:ℝ)^σ * (cash N σ (fun _ => 1) P * cash N σ W P) := by
  rw [count_pair hp hx,← main_sum hp (hX.trans_le hx) hw,← box_tilt Sift.unit hp,
    ← box_tilt hw hp,← sum_sub_distrib,sum_mul,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun b hb => term_err hσ hσ' hw hX (box_pos ha) (box_pos hb))

lemma prod_tends (hs : ∀ p ∈ P, Summable (localW p W)) :
    Tendsto (fun N => localProd N W P) atTop (𝓝 (raw P W)) := by
  refine tendsto_finsetProd (f:=fun p N => Sift.total N W p) P (fun p hp => ?_)
  exact (hs p hp).tendsto_sum_tsum_nat.comp (tendsto_atTop_mono
    (f:=id) (g:=fun N : ℕ => N+1) (fun _ => by simp) tendsto_id)
end Cal

end DM
end

-- BoxControl
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma cash_sub (hw : PosMul W) (he : P ⊆ Q) (N : ℕ) (σ : ℝ) :
    cash N σ W P ≤ cash N σ W Q := by
  have ht := mul_le_mul_of_nonneg_right (cash_lb hw N σ (Q \ P))
    (zero_le_one.trans (cash_lb hw N σ P))
  rw [one_mul,cash,cash,prod_sdiff he] at ht
  exact ht

lemma cash_log (hw : Tame J κ Z W) :
    ∀ᶠ H : ℕ in atTop, ∀ P, P ⊆ zone grain H → ∀ N,
      cash N (sigma grain H) W P ≤ Scale.pw 1 H := by
  have hz := ((invs_at grain_pos).mul 24).exp.left (zero_le_one.trans hw.base)
  filter_upwards [hw.tilted grain_pos,hz.le (by norm_num [grain] : 24*grain < 1)]
    with H hh he P hp N
  exact (cash_sub hw.toPosMul hp _ _).trans ((hh N).trans he)

lemma discount (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, X ≤ H →
      (X:ℝ)^(sigma grain H) * (Scale.pw 1 H * Scale.pw 1 H) ≤ H * Scale.pw x H := by
  have hu := (inv_top (by norm_num [grain] : (0:ℝ) < 1 + -grain)).mul
    ((pw_grow 1).mul (pw_grow 1))
  filter_upwards [tlog.eventually_gt_atTop 0,eventually_gt_atTop 0,grow_ll.nn,
    (hu (x-1)).le (by linarith : x-1 < x)] with H hp hn hh he X hx
  have hh' : (H:ℝ)^(Scale.pw (-grain) H) = Scale.top (1 + -grain) H := by
    rw [← top_raise,top_eq hp]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg X)
    (Nat.cast_le.mpr hx) (sig_nn grain_pos.le hh))
    (mul_nonneg (pw_pos _ _).le (pw_pos _ _).le)).trans ?_
  rw [Scale.sigma,Real.rpow_sub (Nat.cast_pos.mpr hn),Real.rpow_one,hh',← mul_one_div,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

lemma smooth_sum (hw : Tame J κ Z W) (h1 : Tame J κ Z (fun _ => 1))
    (hs : ∀ p : ℕ, p.Prime → Summable (localW p W)) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 0 < X → X ≤ H → ∀ w, w ≤ Scale.bottom grain H →
      |(∑ n ∈ Ioc 0 X, front W w n) - X * euler (small w) W| ≤ H * Scale.pw x H := by
  filter_upwards [cash_log hw,cash_log h1,discount x,grow_ll.nn]
    with H hv ht hd hh X hX hx w he
  have hp := small_primes w
  have hu : small w ⊆ zone grain H := small_sub he
  have hl := prod_tends (P:=small w) (W:=W) (fun p h => hs p (hp _ h))
  refine le_of_tendsto ((tendsto_const_nhds (x:=∑ n ∈ Ioc 0 X, front W w n)).sub
    ((hl.const_mul (uni (small w))).const_mul (X:ℝ))).abs ?_
  filter_upwards [eventually_ge_atTop X] with N hn
  refine (box_err hp hX hn (sig_nn grain_pos.le hh) (sig_le _ _) hw.toPosMul).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (ht _ hu N) (hv _ hu N)
    (zero_le_one.trans (cash_lb hw.toPosMul _ _ _)) (pw_pos _ _).le)
      (by positivity : 0 ≤ (X:ℝ)^(sigma grain H))).trans (hd X hx)
end Cal

end DM
end

-- EulerInv
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

open Sound (invs)

lemma one_step (hp : p.Prime) :
    1 ≤ (1-1/(p:ℝ)) * Real.exp (2*(1/(p:ℝ))) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ht
  have hy : 0 ≤ 1/(p:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(1/(p:ℝ)))) (by linarith))
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hx)]

lemma uni_lower (hp : primes P) : 1 ≤ uni P * Real.exp (2 * invs P) := by
  rw [uni,Sound.invs,mul_sum,Real.exp_sum,← prod_mul_distrib]
  exact one_le_prod₀ (fun p he => one_step (hp p he))

lemma euler_lower (hp : primes P) (hw : PosMul W)
    (hs : ∀ p ∈ P, Summable (localW p W)) :
    1 ≤ euler P W * Real.exp (2 * invs P) := by
  have hr : 1 ≤ raw P W :=
    ge_of_tendsto (prod_tends hs) (Eventually.of_forall fun N => local_lb hw N P)
  rw [euler,mul_right_comm]
  exact one_le_mul_of_one_le_of_one_le (uni_lower hp) hr

def fee := (1:ℝ)/10000

lemma euler_inv (hw : PosMul W) (hs : ∀ p : ℕ, p.Prime → Summable (localW p W)) :
    ∀ᶠ H : ℕ in atTop, ∀ w, w ≤ Scale.bottom grain H →
      0 < euler (small w) W ∧ (euler (small w) W)⁻¹ ≤ Scale.pw fee H := by
  filter_upwards [((invs_at grain_pos).mul 2).exp.le (by norm_num [grain,fee] : 2*grain < fee)]
    with H ht w hw'
  have h1 := euler_lower (small_primes w) hw (fun p hp => hs p (small_primes w _ hp))
  have h2 : 0 < euler (small w) W :=
    pos_of_mul_pos_left (zero_lt_one.trans_le h1) (Real.exp_pos _).le
  refine ⟨h2,?_⟩
  rw [← one_div,div_le_iff₀ h2,mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (invs_mono (small_sub hw')) (by norm_num))).trans ht) h2.le)

lemma euler_model (W : ℕ → ℝ) (c : ℝ) (w : ℕ) :
    c / euler (small w) W = c * ∏ p ∈ (Icc 2 w).filter Nat.Prime,
      ((1-1/(p:ℝ)) * ∑' j : ℕ, W (p^j)/(p:ℝ)^j)⁻¹ := by
  have he : small w = (Icc 2 w).filter Nat.Prime := by
    ext p
    rw [mem_small,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [div_eq_mul_inv,euler,uni,raw,he,← prod_mul_distrib,prod_inv_distrib]
  rfl
end Cal

end DM
end

-- SampleMean
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def sample (W : ℕ → ℝ) (l : ℤ) (X : ℕ) := ∑ n ∈ indices l X, W n

lemma unit_corr (W : ℕ → ℝ) (l : ℤ) (X : ℕ) :
    corr W l X (fun _ => 1) = (sample W l X:ℂ) := by
  simp only [corr,dotSum,sample,Complex.ofReal_sum,mul_one]

lemma test_one (he : matched W (fun _ => 1) l H X w z) :
    |sample W l X - z * sample (front W w) l X| ≤ (1+|z|)*(H*Scale.pw (-(56/10000)) H) := by
  have ht := he _ unit_dom
  rwa [unit_corr,unit_corr,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at ht

def leftCost (W : ℕ → ℝ) (l : ℤ) := ∑ n ∈ Icc 1 l.natAbs, |W n|

lemma omit_le (he : ∀ n, 0 < n → n ≤ l.natAbs → U n = W n) (X : ℕ) :
    |sample U l X - ∑ n ∈ Ioc 0 X, U n| ≤ leftCost W l := by
  have hs : indices l X ⊆ Icc 1 X := filter_subset _ _
  have hn {n : ℕ} (h : n ∈ Icc 1 X \ indices l X) : n ∈ Icc 1 l.natAbs := by
    obtain ⟨hg,hh⟩ := Finset.mem_sdiff.mp h
    have ht : ¬0 < (n:ℤ)+l := fun hp => hh (mem_filter.mpr ⟨hg,hp⟩)
    exact mem_Icc.mpr ⟨(mem_Icc.mp hg).1,by omega⟩
  rw [sample,abs_sub_comm,← show Icc 1 X = Ioc 0 X by ext;rw [mem_Icc,mem_Ioc];omega,
    ← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Icc 1 X \ indices l X ⊆ Icc 1 l.natAbs from fun _ h => hn h)
    (f:=fun n => |W n|) (fun _ _ _ => abs_nonneg _)))
  exact sum_le_sum fun n h => le_of_eq (congrArg abs (he _ (mem_Icc.mp (hn h)).1
    (mem_Icc.mp (hn h)).2))

lemma front_equal (hw : n ≤ w) (hn : 0 < n) (W : ℕ → ℝ) : front W w n = W n := by
  have hs : smoothOn (small w) n := by
    intro p hp
    obtain ⟨he,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_small.mpr ⟨he,(Nat.le_of_dvd hn hd).trans hw⟩
  rw [front,part_id (small_primes w) hn hs]

lemma sample_ready (W : ℕ → ℝ) (l : ℤ) :
    ∀ᶠ H : ℕ in atTop, ∀ U, (∀ n, 0 < n → n ≤ l.natAbs → U n = W n) →
      ∀ X : ℕ, ∀ z : ℝ, |(∑ n ∈ Ioc 0 X, U n) - z| ≤ H * Scale.pw (-2) H →
        |sample U l X - z| ≤ H * Scale.pw (-1) H := by
  have hc : 0 ≤ leftCost W l := sum_nonneg fun _ _ => abs_nonneg _
  filter_upwards [((pw_grow 2).left hc).lt_nat,
    ((pw_grow (-2)).left (by norm_num : (0:ℝ) ≤ 2)).le (by norm_num : (-2:ℝ) < -1)]
    with H h1 h2 U he X z hz
  have ht : leftCost W l ≤ H * Scale.pw (-2) H := by
    rw [pw_neg,mul_one_div,le_div_iff₀ (pw_pos _ _)]
    exact h1.le
  refine (abs_sub_le _ _ _).trans ((add_le_add ((omit_le he X).trans ht) hz).trans ?_)
  rw [← two_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
end Cal

end DM
end
