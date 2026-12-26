import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup049
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup043
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup045

-- MajorWeights
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma part_sub (hp : primes P) (hq : primes Q) (hs : P ⊆ Q) (hn : 0 < n) (hm : m ∣ n) :
    part P m ∣ part Q n := by
  have hm0 := Nat.pos_of_dvd_of_pos hm hn
  have he := (Nat.factorization_le_iff_dvd hm0.ne' hn.ne').mpr hm
  rw [← Nat.factorization_le_iff_dvd (part_pos hp _).ne' (part_pos hq _).ne']
  intro p
  rw [part,part,pow_fac hp,pow_fac hq]
  split
  next ha => rw [ite_eq_left (hs ha)];exact he _
  exact Nat.zero_le _

def major (J : ℕ) (κ : ℝ) (n : ℕ) :=
  (part (small J) n:ℝ)^(1-4*κ) * tau n ^ 2

lemma Tame.dvd (h : Tame J κ Z W) (hn : 0 < n) (hd : m ∣ n) :
    W m ≤ Z * major J κ n := by
  have hp := small_primes J
  have hm := Nat.pos_of_dvd_of_pos hd hn
  have hs := Nat.le_of_dvd (part_pos hp n) (part_sub hp hp (Subset.rfl) hn hd)
  have hu := part_dvd hp m
  have hq := h.rough (Mark.pos_div hm hu) (part_clear hp hm)
  have ht := tau_mono hn (dvd_trans (Nat.div_dvd_of_dvd hu) hd)
  rw [Mark.split_weight hp h.toPosMul hm,major,← mul_assoc]
  refine mul_le_mul ((h.smooth (part_pos hp _) (part_smooth hp _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hs)
      (by linarith [h.tiny])) (by linarith [h.base])))
    (hq.trans (pow_le_pow_left₀ (tau_nn _) ht 2)) (h.nn _) ?_
  have : 0 ≤ Z := by linarith [h.base]
  positivity

def height (l : ℤ) (n : ℕ) := max (tau n) (tau (move l n))

def burden (J : ℕ) (l : ℤ) (n : ℕ) := jointPart (small J) l n * height l n

def charge (J : ℕ) (κ : ℝ) (l : ℤ) (n : ℕ) :=
  (jointPart (small J) l n)^(1-4*κ) * (height l n)^16

lemma height_ge (hn : 0 < n) (l : ℤ) : 1 ≤ height l n :=
  (tau_lb hn).trans (le_max_left _ _)

lemma burden_ge (hn : 0 < n) (J : ℕ) (l : ℤ) : 1 ≤ burden J l n :=
  one_le_mul_of_one_le_of_one_le (joint_ge (small_primes _) _ _) (height_ge hn _)

lemma charge_nn (J : ℕ) (κ : ℝ) (l : ℤ) (n : ℕ) : 0 ≤ charge J κ l n :=
  mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (joint_ge (small_primes _) _ _)) _)
    (pow_nonneg ((tau_nn _).trans (le_max_left _ _)) _)

lemma charge_le (hk : 0 < κ) (hn : 0 < n) (J : ℕ) (l : ℤ) :
    charge J κ l n ≤ burden J l n ^ 16 := by
  rw [charge,burden,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans (height_ge hn _)) _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (joint_ge (small_primes _) _ _) (by norm_num;linarith)

lemma scope.inj (h : scope H l S) : Set.InjOn (move l) ↑S := by
  intro a ha b hb he
  rw [← undo (h.2.1 a ha),← undo (h.2.1 b hb),he]

lemma scope.image (h : scope H l S) : S.image (move l) ⊆ Ioc 0 H := by
  intro a ha
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
  exact mem_Ioc.mpr ⟨h.right hn,h.2.2 n hn⟩

lemma scope.sum (h : scope H l S) (hw : ∀ n, 0 ≤ W n) :
    ∑ n ∈ S, W (move l n) ≤ ∑ n ∈ Ioc 0 H, W n := by
  rw [← sum_image h.inj]
  exact sum_le_sum_of_subset_of_nonneg h.image (fun _ _ _ => hw _)

lemma harmonic_full (hs : S ⊆ Ioc 0 H) (hw : ∀ n, 0 ≤ W n) :
    ∑ n ∈ S, W n ≤ H * pop (Ioc 0 H) W := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hw _)).trans ?_
  rw [pop,mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn,he⟩ := mem_Ioc.mp hn
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr (by
    rw [mul_comm (W n)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (hw _))

end Twin

end DM
end

-- JointCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma height_split (hx : 1 ≤ x) (hy : 1 ≤ y) (hk : 0 < κ) (hk' : κ ≤ 1) (k : ℕ)
    (he : 17 ≤ (k:ℝ)*κ) :
    x^(1-4*κ) * y^16 * (x*y)^κ ≤ x^(1-2*κ) + y^(k+17) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [Real.mul_rpow hx0.le hy0.le,mul_mul_mul_comm,
    ← Real.rpow_add hx0,show 1-4*κ+κ = 1-3*κ by ring]
  have h17 : y^16 * y^κ ≤ y^17 := by
    have := Real.rpow_le_rpow_of_exponent_le hy hk'
    rw [Real.rpow_one] at this
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (pow_succ y 16).symm
  refine (mul_le_mul_of_nonneg_left h17 (by positivity : 0 ≤ x^(1-3*κ))).trans ?_
  rcases le_total (y^17) (x^κ) with h|h
  · refine le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
      (by positivity)
    rw [← Real.rpow_add hx0,show 1-3*κ+κ = 1-2*κ by ring]
  · have h1 : x ≤ y^k := by
      apply (Real.rpow_le_rpow_iff hx0.le (by positivity) hk).mp
      rw [← Real.rpow_natCast_mul hy0.le]
      refine h.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num;exact he)
    have h2 := Real.rpow_le_rpow_of_exponent_le hx (show 1-3*κ ≤ 1 by linarith)
    rw [Real.rpow_one] at h2
    rw [pow_add]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity))

lemma height_sum (h : scope H l S) (k : ℕ) :
    ∑ n ∈ S, (height l n)^k ≤ H * (2 * pop (Ioc 0 H) (fun n => tau n ^ k)) := by
  have hn := (tau_mul k).nn
  have hu := harmonic_full (H:=H) (Subset.rfl) hn
  refine (sum_le_sum (g:=fun n => tau n ^ k + tau (move l n)^k) (fun n _ => ?_)).trans ?_
  · unfold height
    rcases le_total (tau n) (tau (move l n)) with he|he
    · rw [max_eq_right he]; exact le_add_of_nonneg_left (hn _)
    · rw [max_eq_left he]; exact le_add_of_nonneg_right (hn _)
  rw [sum_add_distrib]
  exact (add_le_add (harmonic_full h.1 hn) ((h.sum hn).trans hu)).trans_eq (by ring)
end Twin

end DM
end

-- Spending
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma total_cost (hl : l ≠ 0) (hk : 0 < κ) (hk' : κ ≤ 1) (J : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ H : ℕ in atTop, ∀ S, scope H l S →
      ∑ n ∈ S, charge J κ l n * (burden J l n)^κ ≤ H * Scale.pw A H := by
  obtain ⟨k,he⟩ := exists_nat_gt (17/κ)
  have he' := ((div_lt_iff₀ hk).mp he).le
  obtain ⟨D,hd,hd'⟩ := tau_harmonic (k+17)
  obtain ⟨C,hc,h⟩ := joint_moment (Places.apart hl hk) (small_primes J) hk hk' hl
  have h1 := (grow_const hc.le).add (hd'.left (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h,h1.le (show max 0 D < D+1 by rw [max_eq_right hd.le];linarith)] with H hh hu
  intro S hs
  have hm := hh S hs.1 hs.2.1 hs.2.2
  refine (sum_le_sum (fun n hn => height_split (joint_ge (small_primes J) l n)
    (height_ge (hs.left hn) l) hk hk' k he')).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add hm (height_sum hs (k+17))).trans ?_
  rw [mul_comm C,← mul_add]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

def light (J : ℕ) (κ : ℝ) (l : ℤ) (H : ℕ) (S : Finset ℕ) :=
  ∑ n ∈ S, charge J κ l n ≤ H * Scale.pw (-5) H

def thin (x : ℝ) (H : ℕ) (S : Finset ℕ) := (S.card:ℝ) ≤ H * Scale.pw x H

lemma pw_rpow (H : ℕ) (x y : ℝ) : (Scale.pw x H)^y = Scale.pw (x*y) H := by
  rw [Scale.pw,Scale.pw,← Real.exp_mul]
  ring_nf

lemma pw_pow (H k : ℕ) (x : ℝ) : (Scale.pw x H)^k = Scale.pw (x*k) H := by
  rw [← Real.rpow_natCast,pw_rpow]

lemma charge_low (hk : 0 < κ) (hs : scope H l S)
    (he : ∀ n ∈ S, burden J l n ≤ Scale.pw x H) (ht : thin (-(16*x+6)) H S) :
    ∑ n ∈ S, charge J κ l n ≤ H * Scale.pw (-6) H := by
  have h0 := pw_pos x H
  refine (sum_le_sum (g:=fun _ => Scale.pw x H ^ 16) (fun n hn => ?_)).trans ?_
  · exact (charge_le hk (hs.left hn) J l).trans
      (pow_le_pow_left₀ (zero_le_one.trans (burden_ge (hs.left hn) _ _)) (he n hn) _)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  rw [mul_assoc,pw_pow,← pw_add]
  rw [show -(16*x+6) + x * (↑(16:ℕ):ℝ) = -6 by norm_num;ring]

lemma charge_high (hk : 0 < κ) (he : ∀ n ∈ S, Scale.pw x H ≤ burden J l n)
    (ht : ∑ n ∈ S, charge J κ l n * (burden J l n)^κ ≤ H * Scale.pw (x*κ-6) H) :
    ∑ n ∈ S, charge J κ l n ≤ H * Scale.pw (-6) H := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (Scale.pw_pos x H) κ)
  rw [sum_mul]
  refine (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Scale.pw_pos _ _).le (he n hn) hk.le) (charge_nn J κ l n)).trans
    (ht.trans_eq ?_)
  rw [mul_assoc,pw_rpow,← pw_add,show -6 + x * κ = x * κ - 6 by ring]

lemma thin.sub (ht : thin x H S) (h : Q ⊆ S) : thin x H Q :=
  (Nat.cast_le.mpr (card_le_card h)).trans ht

lemma thin.up (ht : thin x H S) (hH : 0 ≤ ll H) (he : x ≤ y) : thin y H S :=
  le_trans ht (mul_le_mul_of_nonneg_left (pw_mono hH he) (Nat.cast_nonneg _))

end Twin

end DM
end

-- LightSets
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

def valid (J : ℕ) (κ : ℝ) (l : ℤ) (x : ℝ) (H : ℕ) :=
  ∀ S, scope H l S →
    thin (-(16*x+6)) H (S.filter fun n => burden J l n ≤ Scale.pw x H) → light J κ l H S

lemma choose_budget (hl : l ≠ 0) (hk : 0 < κ) (hk' : κ ≤ 1) (J : ℕ) :
    ∃ x : ℝ, 200 ≤ x ∧ ∀ᶠ H : ℕ in atTop, valid J κ l x H := by
  obtain ⟨A,_,h⟩ := total_cost hl hk hk' J
  let x := max 200 ((A+6)/κ)
  have hx : A ≤ x*κ-6 := by linarith [(div_le_iff₀ hk).mp (show (A+6)/κ ≤ x from le_max_right _ _)]
  refine ⟨x,le_max_left _ _,?_⟩
  filter_upwards [h,grow_ll.nn,((pw_grow (-6)).pair (pw_grow (-6))).le
    (by norm_num : (-6:ℝ) < -5)] with H hh hv hd
  intro S hs ht
  unfold light
  rw [← sum_filter_add_sum_filter_not S (fun n => burden J l n ≤ Scale.pw x H)]
  have h1 := charge_low hk (hs.sub (filter_subset _ _))
    (fun n hn => (mem_filter.mp hn).2) ht
  have h2 := charge_high (J:=J) (l:=l) (x:=x)
    (S:=S.filter fun n => ¬burden J l n ≤ Scale.pw x H) hk
    (fun n hn => le_of_not_ge (mem_filter.mp hn).2)
    ((hh _ (hs.sub (filter_subset _ _))).trans
      (mul_le_mul_of_nonneg_left (pw_mono hv hx) (Nat.cast_nonneg _)))
  exact (add_le_add h1 h2).trans (by rw [← mul_add];exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))

def few (l : ℤ) (x : ℝ) (E : ℕ → ℕ → Prop) :=
  ∀ y : ℝ, x < y → ∀ᶠ H : ℕ in atTop, ∀ S, scope H l S →
    (∀ n ∈ S, E H n) → thin y H S

def sparse (l : ℤ) (E : ℕ → ℕ → Prop) := ∀ x, few l x E

variable {E F : ℕ → ℕ → Prop}

lemma few.imp (h : few l x E) (he : ∀ᶠ H : ℕ in atTop, ∀ S, scope H l S →
    ∀ n ∈ S, F H n → E H n) : few l x F := by
  intro y hy
  filter_upwards [h y hy,he] with H hh hf S hs ht
  exact hh S hs (fun n hn => hf S hs n hn (ht n hn))

lemma few.union (h : few l x E) (g : few l x F) :
    few l x (fun H n => E H n ∨ F H n) := by
  intro y hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  filter_upwards [h z hz,g z hz,((pw_grow z).pair (pw_grow z)).le hz'] with H hh hg hd S hs ht
  have h1 := hh (S.filter (E H)) (hs.sub (filter_subset _ _)) fun _ hn => (mem_filter.mp hn).2
  have h2 := hg (S.filter fun n => ¬E H n) (hs.sub (filter_subset _ _)) fun n hn =>
    (ht n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2
  unfold thin
  rw [← card_filter_add_card_filter_not (s:=S) (E H),Nat.cast_add]
  exact (add_le_add h1 h2).trans (by rw [← mul_add];exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))

lemma sparse.union (h : sparse l E) (g : sparse l F) :
    sparse l (fun H n => E H n ∨ F H n) := fun x => (h x).union (g x)

def scarce (x : ℝ) (E : ℕ → ℕ → Prop) :=
  ∀ y : ℝ, x < y → ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Ioc 0 H →
    (∀ n ∈ S, E H n) → thin y H S

lemma scarce.left (h : scarce x E) (l : ℤ) : few l x E := by
  intro y hy
  filter_upwards [h y hy] with H hh S hs ht
  exact hh S hs.1 ht

lemma scarce.right (h : scarce x E) (l : ℤ) : few l x (fun H n => E H (move l n)) := by
  intro y hy
  filter_upwards [h y hy] with H hh S hs ht
  have he := hh _ hs.image (by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact ht a ha)
  rwa [thin,card_image_of_injOn hs.inj] at he

lemma scarce.both (h : scarce x E) (l : ℤ) :
    few l x (fun H n => E H n ∨ E H (move l n)) :=
  (h.left l).union (h.right l)

end Twin

end DM
end

-- TiltedZone
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma neg_tiny (hy : 0 < y) (hx : 0 < x) :
    ∀ᶠ H : ℕ in atTop, Scale.pw (-y) H ≤ x := by
  filter_upwards [(pw_big hy).eventually_ge_atTop (1/x)] with H hh
  rw [pw_neg,div_le_iff₀ (pw_pos y H),mul_comm]
  exact (div_le_iff₀ hx).mp hh

lemma contains (J : ℕ) (hy : 0 < y) :
    ∀ᶠ H : ℕ in atTop, small J ⊆ zone y H := by
  filter_upwards [(bottom_big hy).eventually_ge_atTop J] with H hh p hp
  exact mem_small.mpr ⟨(mem_small.mp hp).1,(mem_small.mp hp).2.trans hh⟩

lemma Tame.tilted (h : Tame J κ Z W) (hy : 0 < y) :
    ∀ᶠ H : ℕ in atTop, ∀ N, cash N (sigma y H) W (zone y H) ≤
      Z * Real.exp (24 * invs (zone y H)) := by
  filter_upwards [neg_tiny hy (by linarith [h.pos] : 0 < 4*κ),contains J hy] with H hh hs N
  have hp : primes (zone y H \ small J) := fun p hp => zone_p _ _ _ (mem_sdiff.mp hp).1
  have hg : ∀ p ∈ zone y H \ small J, geom W 4 p ∧ 6*4 ≤ (p:ℝ) ∧
      Real.log p * (1 - sigma y H) ≤ 1 := by
    intro p he
    have ht := hp p he
    obtain ⟨he,ha⟩ := mem_sdiff.mp he
    have h1 : J < p := lt_of_not_ge fun hu => ha (mem_small.mpr ⟨ht,hu⟩)
    have h2 : (96:ℝ) ≤ p := by exact_mod_cast h.size.trans h1.le
    exact ⟨square_geom (h.out p h1 ht),by linarith,sig_test (mem_small.mp he).2 ht.pos⟩
  rw [cash,← prod_sdiff hs,mul_comm]
  refine mul_le_mul (h.limit _ hh N) ((cash_geom h.toPosMul (by norm_num) hp hg N).trans
    (Real.exp_le_exp.mpr ?_))
    (zero_le_one.trans (cash_lb h.toPosMul N _ _)) (zero_le_one.trans h.base)
  rw [show (6:ℝ)*4 = 24 by norm_num]
  exact mul_le_mul_of_nonneg_left (invs_mono sdiff_subset) (by norm_num)

lemma Profile.rankin (h : Profile W) (hy : 0 < y) (hu : y < u) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ N S, S ⊆ box N (zone y H) →
      (∀ n ∈ S, Scale.top u H ≤ n) → pop S W ≤ Scale.pw x H := by
  obtain ⟨J,κ,Z,_,ht,_⟩ := prepare h h 0
  have hz := (invs_at hy).mul 24
  have h1 := hz.exp.left (zero_le_one.trans ht.base)
  have h2 := h1.vanish_mul (inv_top (by linarith : 0 < u + -y))
  filter_upwards [ht.tilted hy,(h2 (x-1)).le (by linarith : x-1 < x)] with H hh he N S hs hu'
  refine (Sift.rankin h.toPosMul (zone_p _ _) hs (top_pos _ _) hu' (sig_le y H)).trans ?_
  rw [sig,top_raise]
  refine (div_le_div_of_nonneg_right (hh N) (top_pos _ _).le).trans ?_
  rw [← mul_one_div]
  exact he
end Twin

end DM
end

-- SparseHits
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma hits_pop (hw : ∀ n, 0 ≤ W n) (hp : ∀ p ∈ P, 0 < p) (hs : S ⊆ Ioc 0 H) :
    ∑ n ∈ S, ∑ d ∈ Mark.hits P n, W d ≤ H * pop P W := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sum_nonneg fun d _ => hw d)).trans ?_
  rw [Mark.sum_hits hp H (fun _ d _ => W d),pop,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_div_left_comm]
  have h0 := hp d hd
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self H d

lemma divisor_pop (f : ℕ → ℕ) (hw : ∀ n, 0 ≤ W n) (hp : ∀ p ∈ P, 0 < p)
    (hs : S ⊆ Ioc 0 H) (he : ∀ n ∈ S, f n ∈ P ∧ f n ∣ n) :
    ∑ n ∈ S, W (f n) ≤ H * pop P W :=
  (sum_le_sum (fun n hn => single_le_sum (f:=W) (fun d _ => hw d)
    (show f n ∈ Mark.hits P n from mem_filter.mpr (he n hn)))).trans (hits_pop hw hp hs)

lemma scarce_part (hy : 0 < y) (hu : y < u) (x : ℝ) :
    scarce x (fun H n => ¬short y u H n) := by
  intro z _
  filter_upwards [unit_profile.rankin hy hu z] with H hh S hs ht
  let P := (sm H (zone y H)).filter fun d : ℕ => Scale.top u H ≤ (d:ℝ)
  have hp := zone_p y H
  have hm (n : ℕ) (hn : n ∈ S) : part (zone y H) n ∈ P ∧ part (zone y H) n ∣ n := by
    obtain ⟨hn',he⟩ := mem_Ioc.mp (hs hn)
    exact ⟨mem_filter.mpr ⟨part_mem hp hn' he,(Nat.lt_of_floor_lt (lt_of_not_ge (ht n hn))).le⟩,
      part_dvd hp _⟩
  have he := divisor_pop _ Sift.unit.nn (fun d hd => sm_pos (mem_filter.mp hd).1) hs hm
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hh H P ((filter_subset _ _).trans (sm_sub_box hp _))
    (fun _ h => (mem_filter.mp h).2)) (Nat.cast_nonneg _))

lemma scarce_square (hy : 0 < y) (x : ℝ) :
    scarce x (fun H n => ¬clean (Scale.bottom y H) n) := by
  intro z _
  filter_upwards [(bottom_big hy).eventually_gt_atTop 0,(pw_grow (-z)).le_bot hy] with H hh ht S hs he
  have hu : S ⊆ (Ioc 0 H).filter (fun n => ¬clean (Scale.bottom y H) n) :=
    fun n hn => mem_filter.mpr ⟨hs hn,he n hn⟩
  refine ((Nat.cast_le.mpr (card_le_card hu)).trans (square_card hh H)).trans ?_
  rw [pw_neg,div_le_iff₀ (pw_pos _ _)] at ht
  rw [div_le_iff₀ (by positivity),mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by rwa [mul_comm])

def rest (y : ℝ) (H n : ℕ) := n / part (zone y H) n

lemma rest_mem (hy : 0 < n) (hu : n ≤ H) (y : ℝ) : rest y H n ∈ sm H (high y H) := by
  have hd := part_dvd (zone_p y H) n
  have he : rest y H n ≤ H := (Nat.div_le_self _ _).trans hu
  have ht : 0 < rest y H n := Mark.pos_div hy hd
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,he⟩,fun p hp => ?_⟩
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact mem_high.mpr ⟨⟨lt_of_not_ge (fun h =>
    part_clear (zone_p y H) hy p (mem_small.mpr ⟨hp,h⟩) hd),
    (Nat.le_of_dvd ht hd).trans he⟩,hp⟩

lemma rest_moment (hs : S ⊆ Ioc 0 H) (y : ℝ) (k : ℕ) :
    ∑ n ∈ S, tau (rest y H n)^k ≤ H * pop (sm H (high y H)) (fun n => tau n ^ k) :=
  divisor_pop _ (tau_mul k).nn (fun _ hd => sm_pos hd) hs (fun n hn =>
    ⟨rest_mem (mem_Ioc.mp (hs hn)).1 (mem_Ioc.mp (hs hn)).2 y,
      Nat.div_dvd_of_dvd (part_dvd (zone_p y H) n)⟩)

end Twin

end DM
end

-- LargeRest
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma scarce_rest (hd : 0 < δ) (x : ℝ) :
    ∃ y, highMark < y ∧ y < 1 ∧ scarce x (fun H n => Scale.pw δ H < tau (rest y H n)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((1-x)/δ)
  obtain ⟨C,hc,h⟩ := tau_pop k
  have h1 : max highMark (1-1/C) < 1 :=
    max_lt (by norm_num [highMark]) (by exact sub_lt_self _ (by positivity))
  obtain ⟨y,hy,hy'⟩ := exists_between h1
  obtain ⟨hy1,hy2⟩ := max_lt_iff.mp hy
  have he : C * (1-y) < 1 := by
    rw [mul_comm,← lt_div_iff₀ hc]
    linarith
  have hy0 : 0 < y := lt_trans (by norm_num [highMark]) hy1
  have hf : line (1-y) (fun H => invs (high y H)) := high_at ordinary_mass hy0 hy'.le
  refine ⟨y,hy1,hy',fun z hz => ?_⟩
  have hg : C * (1-y) < z + δ*k := by linarith [(div_lt_iff₀ hd).mp hk]
  filter_upwards [(hf.mul C).exp.le hg] with H hh S hs ht
  have hh' := (h (high y H) (fun p hp => (mem_high.mp hp).2) H).trans hh
  have h0 := pw_pos δ H
  apply le_of_mul_le_mul_right _ (pow_pos h0 k)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun n hn => pow_le_pow_left₀ h0.le (ht n hn).le k)).trans
    ((rest_moment hs y k).trans ((mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg H)).trans_eq ?_))
  rw [pw_pow,pw_add,mul_assoc]

lemma count_bound (n : ℕ) (hn : 0 < n) : (2:ℝ)^n.primeFactors.card ≤ tau n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [tau_one]
  | prime_pow p k hp hk =>
    rw [tau_pow hp,Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_one]
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  | coprime a b ha hb he ia ib =>
    have hu : 0 < a := by omega
    have hv : 0 < b := by omega
    rw [Nat.primeFactors_mul hu.ne' hv.ne']
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_union_le _ _)).trans ?_
    rw [pow_add]
    exact (mul_le_mul (ia hu) (ib hv) (by positivity) (tau_nn _)).trans_eq
      (by simp [tau,he.card_divisors_mul])
end Twin

end DM
end
