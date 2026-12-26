import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup056

-- Clipped
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

lemma major_nn (J : ℕ) (κ : ℝ) (n : ℕ) : 0 ≤ major J κ n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)

lemma major_le (hk : 0 < κ) (J n : ℕ) (l : ℤ) :
    major J κ n ≤ burden J l n ^ 2 := by
  have h1 : (1:ℝ) ≤ part (small J) n := by exact_mod_cast part_pos (small_primes J) n
  have h2 : (1:ℝ) ≤ part (small J) (move l n) := by
    exact_mod_cast part_pos (small_primes J) (move l n)
  rw [burden,jointPart,mul_pow,major]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (tau_nn n) (le_max_left (tau n) (tau (move l n))) 2)
    (sq_nonneg _) (sq_nonneg _)
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h2) 2)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num;linarith)

lemma major_charge (hk : k ≤ 12) (hn : 0 < n) (J : ℕ) (κ : ℝ) (l : ℤ) :
    major J κ n * major J κ (move l n) * tau n ^ k ≤ charge J κ l n := by
  have hh := height_ge hn l
  rw [major,major,mul_mul_mul_comm,← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_assoc,charge,jointPart]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (tau_nn n) (le_max_left (tau n) (tau (move l n))) 2)
    (pow_le_pow_left₀ (tau_nn (move l n)) (le_max_right (tau n) (tau (move l n))) 2) (sq_nonneg _) (sq_nonneg _))
    (pow_le_pow_left₀ (tau_nn n) (le_max_left (tau n) (tau (move l n))) k)
      (pow_nonneg (tau_nn _) _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ hh (by omega)

lemma SoundPair.limit (h : SoundPair J l x y u H n) (hw : Tame J κ Z W)
    (hz : Z ≤ Scale.pw x H) (hn : 0 < n) (hd : m ∣ n) :
    W m ≤ Scale.pw (3*x) H := by
  have ht := (major_le hw.pos J n l).trans
    (pow_le_pow_left₀ (zero_le_one.trans (burden_ge hn _ _)) h.size 2)
  refine (hw.dvd hn hd).trans ((mul_le_mul hz ht (major_nn _ _ _) (pw_pos _ _).le).trans_eq ?_)
  rw [pw_pow,← pw_add,show x+x*↑(2:ℕ) = 3*x by norm_num;ring]

lemma SoundPair.trim_eq (h : SoundPair J l x y u H n) (hw : Tame J κ Z W)
    (hz : Z ≤ Scale.pw x H) (hn : 0 < n) :
    trim W (3*x) H (piece H n) = W (piece H n) :=
  ite_eq_left ⟨h.root,h.limit hw hz hn (part_dvd (zone_p _ _) _)⟩

lemma Normal.sq (h : Normal y u H n) (hn : 0 < n) (hh : 0 ≤ ll H) :
    Squarefree (crumb H n) := by
  have hc : Sift.clean (root H) (crumb H n) := fun p hp he hd =>
    h.clean p hp ((bot_mono hh (by norm_num [zeroCut] : 1/4 ≤ zeroCut)).trans_lt he)
      (dvd_trans hd (rest_dvd _ _ _))
  exact hc.squarefree (crumb_rough hn (dvd_refl _)) (rest_pos hn _ _)
end Twin

end DM
end

-- Tall
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

lemma use_of_square (hh : 16 ≤ H) (hu : 2*m ≤ H) (ht : 4*H ≤ m^2) :
    useAt H m := by
  have he : 1 < m := by
    by_contra! ha
    have := Nat.pow_le_pow_left ha 2
    omega
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (self_block he)
  have hs : H ≤ addr m ^ 2 := by
    have h := ht.trans (Nat.pow_le_pow_left hb 2)
    rw [mul_pow] at h
    omega
  have h3 : 3 ≤ addr m := by
    by_contra! hy
    have hz := Nat.pow_le_pow_left (show addr m ≤ 2 by omega) 2
    omega
  refine ⟨he,?_,by omega,hs⟩
  have h4 : (3:ℝ) ≤ addr m := by exact_mod_cast h3
  exact (Real.le_log_iff_exp_le (by linarith : 0 < (addr m:ℝ))).mpr
    (by linarith [Real.exp_one_lt_d9])

lemma tall_aux (hT : 0 < T) (hH : (0:ℝ) < H) (hw : 0 < x)
    (h : 4*T^4 ≤ (H:ℝ)*x^2) (hs : H*x ≤ (n:ℝ)) (hn : (n:ℝ) ≤ T*T*m) :
    4*H ≤ m^2 := by
  have he : (4:ℝ)*H ≤ (m:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < T^4)
    calc
      T^4*(4*H) = (4*T^4)*H := by ring
      _ ≤ H*x^2*H := mul_le_mul_of_nonneg_right h hH.le
      _ = (H*x)^2 := by ring
      _ ≤ (T*T*m)^2 := pow_le_pow_left₀ (by positivity) (hs.trans hn) 2
      _ = _ := by ring
  exact_mod_cast he

lemma tall_bound (x : ℝ) :
    ∀ᶠ H in atTop, 4*Scale.top highMark H ^ 4 ≤ (H:ℝ)*(Scale.pw (threshold x) H)^2 := by
  have he := ((top_over order4 4 (threshold x+threshold x-1)).left
    (by norm_num : (0:ℝ) ≤ 4)).le (by linarith : threshold x+threshold x-1 < threshold x+threshold x)
  filter_upwards [he,eventually_gt_atTop 0] with H hh hu
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),pw_add,mul_comm _ (H:ℝ)] at hh
  rwa [pow_two (Scale.pw _ _)]

lemma look_up (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ J l y u n, SoundPair J l x y u H n → 2*n ≤ H →
      ∀ p ∈ hits (marks H) (crumb H n), useAt H (crumb H n/p) := by
  filter_upwards [tall_bound x,eventually_ge_atTop 16,grow_ll.nn] with H hh hu hl J l y u n hs he p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  have hv : crumb H n / p ≤ n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  refine use_of_square hu (by omega) (tall_aux (top_pos highMark H) (by exact_mod_cast
    (by omega : 0 < H)) (pw_pos _ _) hh hs.start ?_)
  have ha : (piece H n:ℝ) ≤ Scale.top highMark H := (Nat.cast_le.mpr
    (show piece H n ≤ Scale.bottom highMark H from le_trans hs.root (bot_mono hl
      (by norm_num [highMark] : (65:ℝ)/100 ≤ highMark)))).trans (Nat.floor_le (top_pos _ _).le)
  have hb : (p:ℝ) ≤ Scale.top highMark H :=
    (Nat.cast_le.mpr (mem_belt.mp hp).1.2).trans (Nat.floor_le (top_pos _ _).le)
  have ht : n = piece H n * p * (crumb H n/p) := by
    rw [mul_assoc,Nat.mul_div_cancel' hd,portions]
  refine le_trans (le_of_eq (congrArg (Nat.cast (R:=ℝ)) ht)) ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  gcongr
  exact (top_pos _ _).le
end Twin

end DM
end

-- Ribbon
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

def roughWt (W : ℕ → ℝ) (j H : ℕ) := core (onRough W j) H

def raw (W : ℕ → ℝ) (j : ℕ) (D : ℝ) (H : ℕ) :=
  let U := roughWt W j H
  twice (marks H) U (cap (Scale.pw D H) U (paid (marks H) U))

def tag (W : ℕ → ℝ) (H n : ℕ) := ∑ p ∈ hits (marks H) n, W p

def shell (W : ℕ → ℝ) (H n : ℕ) := front W (root H) n * tag W H n

def shadow (W : ℕ → ℝ) (j : ℕ) (c : ℝ) (H n : ℕ) :=
  alpha (onRough W j) c H * shell W H n

def bid (W : ℕ → ℝ) (j : ℕ) (c D : ℝ) (H : ℕ) (e : ℕ → ℂ) :=
  convSum (assembled (onRough W j) c D H e) (partner W D H)

lemma roughWt_mul (hw : PosMul W) (j H : ℕ) : PosMul (roughWt W j H) :=
  select_pos (onRough_mul hw j) _ _

lemma roughWt_le (hw : PosMul W) (j H n : ℕ) : roughWt W j H n ≤ W n :=
  (strip_le (onRough_mul hw j) (small (root H)) n).trans (strip_le hw _ n)

lemma roughWt_eq (W : ℕ → ℝ) (hj : j ≤ root H) (hn : 0 < n) (hr : Rough (root H) n) :
    roughWt W j H n = W n := by
  change onRough (onRough W j) (root H) n = _
  rw [onRough_val _ _ hn,ite_eq_left hr,onRough_val _ _ hn,
    ite_eq_left (show Rough j n from fun p hp => hj.trans_lt (hr p hp))]

lemma roughWt_mark (W : ℕ → ℝ) (hj : j ≤ root H) (hh : 0 ≤ ll H)
    (hp : p ∈ marks H) : roughWt W j H p = W p := by
  have ht := marks_prime _ _ hp
  refine roughWt_eq W hj ht.pos ?_
  intro q hq
  have he := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hq).1 ht).mp
    (Nat.mem_primeFactors.mp hq).2.1
  exact he.symm ▸ marks_size hh hp

lemma recover (h : SoundPair J l x y u H n) (hw : Tame J κ Z W) (hz : Z ≤ Scale.pw x H)
    (hj : j ≤ root H) (hh : 0 ≤ ll H) (hn : 0 < n) :
    W (piece H n) * con (marks H) W (raw W j (3*x) H) (crumb H n) =
      if 3 ≤ (hits (marks H) n).card then W n else 0 := by
  let U := roughWt W j H
  have hc : ∀ d, d ∣ crumb H n → U d ≤ Scale.pw (3*x) H := fun d hd =>
    (roughWt_le hw.toPosMul _ _ _).trans (h.limit hw hz hn (dvd_trans hd (rest_dvd _ _ _)))
  have he := pay_three (roughWt_mul hw.toPosMul j H) (marks_prime H) (h.left.sq hn hh) hc
  have hv : con (marks H) W (raw W j (3*x) H) (crumb H n) =
      con (marks H) U (raw W j (3*x) H) (crumb H n) := by
    refine sum_congr rfl fun p hp => ?_
    rw [show U p = W p from roughWt_mark _ hj hh (mem_filter.mp hp).1]
  rw [hv]
  unfold raw
  rw [he,hit_crumb hh,roughWt_eq W hj (rest_pos hn _ _) (crumb_rough hn (dvd_refl _))]
  split
  · exact (Mark.split_weight (zone_p zeroCut H) hw.toPosMul hn).symm
  rw [mul_zero]
end Twin

end DM
end

-- Reassembly
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

variable {e : ℕ → ℂ}

def dust (W : ℕ → ℝ) (H : ℕ) (e : ℕ → ℂ) (n : ℕ) :=
  (W (piece H n):ℂ) * Mark.add (marks H) W e (crumb H n)

lemma assembled_here (W : ℕ → ℝ) (j : ℕ) (c D : ℝ) (e : ℕ → ℂ)
    (hu : useAt H m) (hr : Rough (root H) m) :
    assembled (onRough W j) c D H e m =
      (raw W j D H m:ℂ) - (alpha (onRough W j) c H:ℂ) - e m := by
  rw [assembled,ite_eq_left hu,corrected,Sound.column,ite_eq_left hr]
  rfl

lemma mark_expand (W : ℕ → ℝ) (j : ℕ) (c D : ℝ) (e : ℕ → ℂ)
    (hn : 0 < n) (hu : ∀ p ∈ hits (marks H) (crumb H n), useAt H (crumb H n/p)) :
    Mark.add (marks H) W (assembled (onRough W j) c D H e) (crumb H n) =
      (con (marks H) W (raw W j D H) (crumb H n):ℂ) -
        (tag W H (crumb H n):ℂ) * (alpha (onRough W j) c H:ℂ) -
        Mark.add (marks H) W e (crumb H n) := by
  simp only [Mark.add,con,tag,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hr := crumb_rough hn (Nat.div_dvd_of_dvd (mem_filter.mp hp).2)
  rw [assembled_here _ _ _ _ _ (hu p hp) hr,mul_sub,mul_sub]

lemma bid_eq (h : SoundPair J l x y u H n) (hw : Tame J κ Z W) (hz : Z ≤ Scale.pw x H)
    (hj : j ≤ root H) (hh : 0 ≤ ll H) (hn : 0 < n)
    (hu : ∀ p ∈ hits (marks H) (crumb H n), useAt H (crumb H n/p))
    (c : ℝ) (e : ℕ → ℂ) :
    bid W j c (3*x) H e n =
      (if 3 ≤ (hits (marks H) n).card then (W n:ℂ) else 0) - (shadow W j c H n:ℂ) -
        dust W H e n := by
  have hg : roughSupport H (assembled (onRough W j) c (3*x) H e) :=
    fun _ h => (assembled_sup h).2
  have he := congrArg Complex.ofReal (recover h hw hz hj hh hn)
  simp only [Complex.ofReal_mul,apply_ite Complex.ofReal,Complex.ofReal_zero] at he
  have ht : tag W H (crumb H n) = tag W H n := by rw [tag,tag,hit_crumb hh]
  rw [bid,partner_sum hg hn,h.trim_eq hw hz hn,mark_expand W j c _ _ hn hu,ht,
    mul_sub,mul_sub,he]
  change _ = _ - ((alpha (onRough W j) c H * (W (piece H n) * tag W H n):ℝ):ℂ) - _
  rw [Complex.ofReal_mul,Complex.ofReal_mul,dust]
  ring

lemma dust_bound (h : SoundPair J l x y u H n) (hw : PosMul W)
    (ht : ∀ p ∈ marks H, W p ≤ 4) (hh : 0 ≤ ll H) (hn : 0 < n)
    (he : ∀ n, ‖e n‖ ≤ saving H) :
    ‖dust W H e n‖ ≤ front W (root H) n * (Scale.pw grain H * (4*saving H)) := by
  rw [dust,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.nn _)]
  refine mul_le_mul_of_nonneg_left ((norm_add_marks hw ht (fun m _ => he m)).trans ?_) (hw.nn _)
  rw [hit_crumb hh]
  exact mul_le_mul_of_nonneg_right ((hits_omega (marks_prime H) hn).trans h.left.count)
    (mul_nonneg (by norm_num) (pw_pos _ _).le)
end Twin

end DM
end

-- RawBounds
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

lemma hits_tau (hn : 0 < n) (_hp : primes P) :
    ((hits P n).card:ℝ) ≤ tau n := by
  refine Nat.cast_le.mpr (card_le_card fun _ h => Nat.mem_divisors.mpr
    ⟨(mem_filter.mp h).2,hn.ne'⟩)

lemma tag_bound (hw : PosMul W) (ht : ∀ p ∈ marks H, W p ≤ 4) (n : ℕ) :
    0 ≤ tag W H n ∧ tag W H n ≤ ((hits (marks H) n).card:ℝ) * 4 := by
  refine ⟨sum_nonneg (fun _ _ => hw.nn _),?_⟩
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => ht p (mem_filter.mp hp).1

def under (n : ℕ) (W : ℕ → ℝ) (A : ℝ) := ∀ d, d ∣ n → 0 ≤ W d ∧ W d ≤ A

lemma under.add (h : under n V A) (hn : 0 < n) (hw : PosMul W) (hp : primes P)
    (ht : ∀ p ∈ P, W p ≤ 4) : under n (con P W V) (tau n*(4*A)) := by
  intro d hd
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have ha := (h d hd).1.trans (h d hd).2
  have hh (p : ℕ) (he : p ∈ hits P d) :=
    h (d/p) (dvd_trans (Nat.div_dvd_of_dvd (mem_filter.mp he).2) hd)
  refine ⟨sum_nonneg fun p he => mul_nonneg (hw.nn _) (hh p he).1,?_⟩
  have he := (hits_tau hd0 hp).trans (tau_mono hn hd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*A))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => mul_le_mul (ht _ (mem_filter.mp hp).1) (hh p hp).2
    (hh p hp).1 (by norm_num)

lemma rough_tau (h : Tame J κ Z W) (hj : J ≤ root H) (hn : 0 < n) (j : ℕ) :
    roughWt W j H n ≤ tau n ^ 2 := by
  by_cases he : Rough (root H) n
  · exact (roughWt_le h.toPosMul _ _ _).trans
      (h.rough hn ((small_rough _ hn).mpr (fun p hp => hj.trans_lt (he p hp))))
  change onRough (onRough W j) (root H) n ≤ _
  rw [onRough_val _ _ hn,ite_eq_right he]
  exact sq_nonneg _

lemma raw_bound (h : Tame J κ Z W) (hj : J ≤ root H) (hn : 0 < n)
    (ht : ∀ p ∈ marks H, W p ≤ 4) (j : ℕ) (D : ℝ) :
    under n (raw W j D H) (16 * tau n ^ 4) := by
  let U := roughWt W j H
  have hw : PosMul U := roughWt_mul h.toPosMul j H
  have h4 : ∀ p ∈ marks H, U p ≤ 4 := fun p hp =>
    (roughWt_le h.toPosMul _ _ _).trans (ht _ hp)
  have he : under n (cap (Scale.pw D H) U (paid (marks H) U)) (tau n ^ 2) := by
    intro m hd
    unfold cap
    split
    · have hh := Mark.paid_le hw (marks H) m
      exact ⟨hh.1,hh.2.trans ((rough_tau h hj (Nat.pos_of_dvd_of_pos hd hn) j).trans
        (pow_le_pow_left₀ (tau_nn m) (tau_mono hn hd) _))⟩
    exact ⟨le_rfl,sq_nonneg _⟩
  rw [show 16 * tau n ^ 4 = tau n*(4*(tau n*(4*tau n^2))) by ring]
  exact (he.add hn hw (marks_prime _) h4).add hn hw (marks_prime _) h4
end Twin

end DM
end

-- Coarse
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

variable {e : ℕ → ℂ}

lemma pw_lb (hh : 0 ≤ ll H) (ha : 0 ≤ A) : 1 ≤ Scale.pw A H :=
  (pw_zero H).ge.trans (pw_mono hh ha)

lemma save_le (hh : 0 ≤ ll H) : saving H ≤ 1 :=
  (pw_mono hh (by norm_num : -(1:ℝ)/100 ≤ 0)).trans_eq (pw_zero H)

lemma ass_bound (h : Tame J κ Z W) (hj : J ≤ root H) (hn : 0 < n)
    (ht : ∀ p ∈ marks H, W p ≤ 4) (hh : 0 ≤ ll H) (D : ℝ)
    (ha : |alpha (onRough W j) c H| ≤ Scale.pw grain H)
    (he : ∀ n, ‖e n‖ ≤ saving H) (hd : m ∣ n) :
    ‖assembled (onRough W j) c D H e m‖ ≤ 18*Scale.pw grain H * tau n ^ 4 := by
  have hl := pw_lb hh grain_pos.le
  have h4 := one_le_pow₀ (tau_lb hn) (n:=4)
  by_cases hz : assembled (onRough W j) c D H e m = 0
  · rw [hz,norm_zero]
    have : 0 < Scale.pw grain H := pw_pos _ _
    positivity
  obtain ⟨hu,hr⟩ := assembled_sup hz
  rw [assembled_here W j _ _ _ hu hr]
  refine (norm_sub_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
  obtain ⟨h1,h2⟩ := raw_bound h hj hn ht j D m hd
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h1]
  have he' := (he m).trans (save_le hh)
  nlinarith only [h2,ha,he',h4,hl,mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ tau n^4),
    mul_le_mul_of_nonneg_left h4 (pw_pos grain H).le]

lemma bid_bound (h : Tame J κ Z W) (hj : J ≤ root H) (hn : 0 < n)
    (ht : ∀ p ∈ marks H, W p ≤ 4) (hh : 0 ≤ ll H) (D : ℝ)
    (ha : |alpha (onRough W j) c H| ≤ Scale.pw grain H)
    (he : ∀ n, ‖e n‖ ≤ saving H) :
    ‖bid W j c D H e n‖ ≤ (72*Z*Scale.pw grain H)*major J κ n * tau n ^ 5 := by
  have hg : roughSupport H (assembled (onRough W j) c D H e) :=
    fun _ h => (assembled_sup h).2
  have hh' := norm_add_marks (g:=assembled (onRough W j) c D H e) (n:=crumb H n) h.toPosMul ht
    (fun _ hd => ass_bound h hj hn ht hh D ha he (dvd_trans hd (rest_dvd _ _ _)))
  have hh1 := trim_le h.toPosMul D H (piece H n)
  have h2 := hh1.2.1.trans (h.dvd hn (part_dvd (zone_p zeroCut H) n))
  rw [bid,partner_sum hg hn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh1.1]
  refine (mul_le_mul h2 hh' (norm_nonneg _) (hh1.1.trans h2)).trans ?_
  rw [hit_crumb hh]
  have h3 := hits_tau hn (marks_prime H)
  have h4 := pw_pos grain H
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity :
    0 ≤ 4 * (18*Scale.pw grain H * tau n ^ 4))) (hh1.1.trans h2)).trans_eq ?_
  ring
end Twin

end DM
end

-- Negligible
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

variable {U : ℕ → ℝ} {e : ℕ → ℂ}

def routine (J : ℕ) (κ : ℝ) (H : ℕ) (g : ℕ → ℂ) :=
  ∀ n, 0 < n → ‖g n‖ ≤ Scale.pw 1 H * major J κ n * tau n ^ 12

lemma routine.of_le (hk : k ≤ 12) (ha : A ≤ Scale.pw 1 H)
    (h : ∀ n, 0 < n → ‖g n‖ ≤ A * major J κ n * tau n ^ k) : routine J κ H g := by
  intro n hn
  exact (h n hn).trans (mul_le_mul (mul_le_mul_of_nonneg_right ha (major_nn _ _ _))
    (pow_le_pow_right₀ (tau_lb hn) hk) (pow_nonneg (tau_nn _) _)
    (mul_nonneg (pw_pos _ _).le (major_nn _ _ _)))

lemma routine.allowed (hw : Tame J κ Z W) (hz : Z ≤ Scale.pw 1 H) (h : Allowed W J H U) :
    routine J κ H (fun n => (U n:ℂ)) := by
  refine routine.of_le (k:=0) (by decide) hz (fun n hn => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nn hw.toPosMul n),pow_zero,mul_one]
  exact h.bound hw hn

lemma routine.small (h : routine J κ H g) (hv : Tame J κ Z V) (hz : Z ≤ Scale.pw 1 H)
    (hs : scope H l S) (ht : light J κ l H S) (hf : Dom V f) :
    ∑ n ∈ S, ‖g n * f (move l n)‖ ≤ H * Scale.pw (-3) H := by
  have hu := mul_le_mul_of_nonneg_left (show ∑ n ∈ S, charge J κ l n ≤ H * Scale.pw (-5) H from ht)
    (sq_nonneg (Scale.pw 1 H))
  refine le_trans ?_ (hu.trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hh := hs.left hn
    have he := (hf.bd (move l n)).trans ((hv.dvd (hs.right hn) (dvd_refl _)).trans
      (mul_le_mul_of_nonneg_right hz (major_nn _ _ _)))
    rw [norm_mul]
    refine (mul_le_mul (h n hh) he (norm_nonneg _) ((norm_nonneg _).trans (h n hh))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (major_charge (k:=12) le_rfl hh J κ l) (sq_nonneg (Scale.pw 1 H)))
    exact le_of_eq (by ring)
  · rw [mul_left_comm,pow_two,← pw_add,← pw_add,show (1:ℝ)+1+ -5 = -3 by norm_num]

lemma routine.tiny (h : routine J κ H g) (hv : Tame J κ Z V) (hz : Z ≤ Scale.pw 1 H)
    (hs : scope H l S) (ht : light J κ l H S) (hf : Dom V f) :
    ‖∑ n ∈ S, g n * f (move l n)‖ ≤ H * Scale.pw (-3) H :=
  (norm_sum_le ..).trans (h.small hv hz hs ht hf)

lemma overhead (hz : 1 ≤ Z) :
    ∀ᶠ H : ℕ in atTop, 72*Z*Scale.pw grain H ≤ Scale.pw 1 H := by
  have h1 : 0 < Z := by linarith
  exact ((pw_grow grain).left (by positivity : 0 ≤ 72*Z)).le (by norm_num [grain])

lemma routine.bid (hw : Tame J κ Z W) (hj : J ≤ root H)
    (ht : ∀ p ∈ marks H, W p ≤ 4) (hh : 0 ≤ ll H) (D : ℝ)
    (ha : |alpha (onRough W j) c H| ≤ Scale.pw grain H) (ho : 72*Z*Scale.pw grain H ≤ Scale.pw 1 H)
    (he : ∀ n, ‖e n‖ ≤ saving H) :
    routine J κ H (Twin.bid W j c D H e) :=
  routine.of_le (by decide : 5 ≤ 12) ho (fun _ hn => bid_bound hw hj hn ht hh D ha he)
end Twin

end DM
end
