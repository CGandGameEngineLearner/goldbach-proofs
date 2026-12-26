import Conjectures.Goldbach.Ogp06Pair.ZGroup002

-- Trim
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def pairing (W V : ℕ → ℝ) (l : ℤ) (X : ℕ) :=
    ∑ n ∈ indices l X, W n * V (move l n)

def hitsCount (l : ℤ) (X a b : ℕ) : ℝ :=
    ∑ n ∈ indices l X, if meets l a b n then 1 else 0

lemma hits_count (ha : 0 < a) (hb : 0 < b) (l : ℤ) (X : ℕ) :
    |hitsCount l X a b - X * density l a b| ≤ (l.natAbs:ℝ) + 1 := by
  let F := fun n : ℕ => if meets l a b n then (1:ℝ) else 0
  have hh : ∑ n ∈ Ioc 0 X, F n = (meetsCount l a b X:ℝ) := by
    simp only [F,← sum_filter,sum_const,nsmul_eq_mul,mul_one,meetsCount]
  have he : leftCost F l ≤ (l.natAbs:ℝ) := by
    have hb' := sum_le_sum (s:=Icc 1 l.natAbs) (f:=fun n => |F n|)
      (g:=fun _ => (1:ℝ)) (fun n _ => by unfold F;split <;> simp)
    simpa only [leftCost,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] using hb'
  have he' := (omit_le (U:=F) (W:=F) (l:=l) (fun _ _ _ => rfl) X).trans he
  rw [hh] at he'
  exact (abs_sub_le _ (meetsCount l a b X:ℝ) _).trans
    (add_le_add he' (count_err ha hb l X))

lemma meets_move (hn : n ∈ indices l X) :
    meets l a b n ↔ a ∣ n ∧ b ∣ move l n := by
  have he : 0 < (n:ℤ)+l := (mem_filter.mp hn).2
  simp only [meets,move,← Int.natCast_dvd_natCast,Int.toNat_of_nonneg he.le]

lemma scan (S T : Finset ℕ) (W V : ℕ → ℝ) (X : ℕ) (l : ℤ) :
    pairing (sumAt S W) (sumAt T V) l X =
      ∑ a ∈ S, ∑ b ∈ T, hitsCount l X a b * (W a * V b) := by
  unfold pairing
  simp only [sumAt,Mark.hits,sum_filter,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [hitsCount,sum_mul]
  refine sum_congr rfl fun n hn => ?_
  simp only [ite_mul,zero_mul,mul_ite,mul_zero,one_mul,meets_move hn]
  split_ifs <;> simp_all
end Duo

end DM
end

-- ScanEstimate
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def cut (W : ℕ → ℝ) (R : ℕ) (P : Finset ℕ) := sumAt (sm R P) (coeff W)

lemma scan_est (W V : ℕ → ℝ) (X R : ℕ) (l : ℤ) (P : Finset ℕ) :
    |pairing (cut W R P) (cut V R P) l X - X * double W V l (sm R P) (sm R P)| ≤
      (l.natAbs+1:ℝ) * ((∑ n ∈ sm R P, |coeff W n|) * ∑ n ∈ sm R P, |coeff V n|) := by
  rw [cut,cut,scan,double,mul_sum,← sum_sub_distrib,sum_mul,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  rw [mul_sum,← sum_sub_distrib,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b hb => ?_)
  rw [entry,mul_comm (coeff W a * coeff V b),← mul_assoc (X:ℝ),← sub_mul,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hits_count (sm_pos ha) (sm_pos hb) _ _) (by positivity)

lemma search_cost (hu : u < 1) (k : ℕ) (hC : 0 ≤ C) (x y : ℝ) :
    ∀ᶠ H : ℕ in atTop, C * ((Scale.top u H)^k * Scale.pw y H) ≤ H * Scale.pw x H := by
  have ht := (grow_const hC).vanish_mul ((top_over hu k).mul (pw_grow y))
  filter_upwards [(ht (x-1)).le (by linarith : x-1 < x),eventually_gt_atTop 0]
    with H hh hn
  rw [div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm _ (H:ℝ)] at hh
  exact hh

lemma scan_small (hu : u < 1) (l : ℤ) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ P, budgets W u v H P → budgets V u v H P → ∀ X : ℕ,
      |pairing (cut W (Scale.bottom u H) P) (cut V (Scale.bottom u H) P) l X -
        X * double W V l (sm (Scale.bottom u H) P) (sm (Scale.bottom u H) P)| ≤ H * Scale.pw x H := by
  filter_upwards [search_cost hu 2 (show (0:ℝ) ≤ l.natAbs+1 by positivity) x (2+2)]
    with H hh P hf hg X
  refine (scan_est W V X _ l P).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul (short_cost hf) (short_cost hg) (sum_nonneg (fun _ _ => abs_nonneg _))
      (mul_nonneg (top_pos _ _).le (pw_pos _ _).le)) (by positivity)).trans ?_)
  rw [sq,pw_add,← mul_mul_mul_comm (Scale.top u H) (Scale.pw 2 H)] at hh
  exact hh
end Duo

end DM
end

-- Minor
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def minor (J : ℕ) (κ Z : ℝ) (W : ℕ → ℝ) :=
  ∀ n, 0 < n → |W n| ≤ Z * major J κ n * tau n ^ 2

lemma minor.of_bd (hw : ∀ n, 0 < n → |W n| ≤ Z * major J κ n) :
    minor J κ Z W := by
  intro n hn
  exact (hw _ hn).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hw _ hn))
    (one_le_pow₀ (tau_lb hn)))

lemma minor.full (hw : Tame J κ Z W) : minor J κ Z W := by
  exact minor.of_bd fun n hn =>
    (abs_of_nonneg (hw.nn _)).trans_le (hw.dvd hn (dvd_refl _))

lemma minor.front (hw : Tame J κ Z W) (w : ℕ) : minor J κ Z (front W w) := by
  exact minor.of_bd fun n hn =>
    (abs_of_nonneg (hw.nn _)).trans_le (hw.dvd hn (part_dvd (small_primes w) n))

lemma coeff_divisor (hw : Tame J κ Z W) (hn : 0 < n) (hd : d ∣ n) :
    |coeff W d| ≤ Z * major J κ n * tau n := by
  rw [coeff]
  have ht : 0 ≤ Z * major J κ n :=
    mul_nonneg (zero_le_one.trans hw.base) (major_nn _ _ _)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (tau_mono hn hd) ht))
  rw [tau,mul_comm _ (d.divisors.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have he : |(moebius i:ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]; exact_mod_cast (abs_moebius_le_one (n:=i))
  rw [abs_mul,abs_of_nonneg (hw.nn _)]
  exact (mul_le_of_le_one_left (hw.nn _) he).trans (hw.dvd hn
    (dvd_trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hi).1) hd))

lemma minor.cut (hw : Tame J κ Z W) (R : ℕ) (P : Finset ℕ) :
    minor J κ Z (cut W R P) := by
  intro n hn
  have hs : Mark.hits (sm R P) n ⊆ n.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn.ne'⟩
  rw [Duo.cut,sumAt]
  refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => abs_nonneg _))).trans ?_
  have hu := sum_le_sum (s:=n.divisors) (fun d hd =>
    coeff_divisor hw hn (Nat.mem_divisors.mp hd).1)
  rw [sum_const,nsmul_eq_mul] at hu
  exact hu.trans_eq (by unfold tau; ring)
end Duo

end DM
end

-- MinorCharge
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma minor.ab (h : minor J κ Z W) (hn : 0 < n) :
    |W n| ≤ Z * ((part (small J) n:ℝ)^(1-4*κ)) * tau n^4 := by
  refine (h n hn).trans_eq ?_
  unfold major
  ring

lemma minor.both (hw : minor J κ Z W) (hv : minor J κ Z V) (hn : 0 < n)
    (hm : 0 < move l n) : |W n * V (move l n)| ≤ Z^2 * Twin.charge J κ l n := by
  rw [abs_mul]
  refine (mul_le_mul (hw.ab hn) (hv.ab hm) (abs_nonneg _) ((abs_nonneg _).trans
    (hw.ab hn))).trans ?_
  rw [mul_mul_mul_comm,mul_mul_mul_comm Z,← Real.mul_rpow (Nat.cast_nonneg _)
    (Nat.cast_nonneg _),Twin.charge,jointPart,← sq,← mul_assoc (Z^2)]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  swap
  · positivity
  have hh : tau n^4 * tau (move l n)^4 ≤ Twin.height l n^4 * Twin.height l n^4 :=
    mul_le_mul (pow_le_pow_left₀ (tau_nn n) (le_max_left _ _) _)
      (pow_le_pow_left₀ (tau_nn _) (le_max_right _ _) _) (pow_nonneg (tau_nn _) _) (pow_nonneg (zero_le_one.trans (height_ge hn l)) _)
  rw [← pow_add] at hh
  exact hh.trans (pow_le_pow_right₀ (height_ge hn l) (by decide))

lemma minor.sum (hw : minor J κ Z W) (hv : minor J κ Z V)
    (hs : scope H l S) (ht : light J κ l H S) :
    |∑ n ∈ S, W n * V (move l n)| ≤ Z^2 * (H * Scale.pw (-5) H) := by
  have hh := mul_le_mul_of_nonneg_left
    (show ∑ n ∈ S, Twin.charge J κ l n ≤ H * Scale.pw (-5) H from ht) (sq_nonneg Z)
  rw [mul_sum] at hh
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun n hn =>
    hw.both hv (hs.left hn) (hs.right hn)).trans hh)
end Duo

end DM
end

-- Replace
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def safe (J : ℕ) (κ Z : ℝ) (l : ℤ) (x y u : ℝ) (H : ℕ) :=
    (∀ S, scope H l S → (∀ n ∈ S, ¬SoundPair J l x y u H n) → light J κ l H S) ∧
    (2*Z^2) * Scale.pw (-5) H ≤ Scale.pw (-4) H

lemma safe_ok (hc : Control J κ l x y u) (Z : ℝ) :
    ∀ᶠ H : ℕ in atTop, safe J κ Z l x y u H := by
  exact hc.tail.and (((pw_grow _).left (show 0 ≤ 2*Z^2 by positivity)).le
    (by norm_num : (-5:ℝ) < -4))

lemma replace {D E : ℕ → ℝ} (hs : safe J κ Z l x y u H) (hx : ShiftBox H X l)
    (hw : minor J κ Z W) (hv : minor J κ Z V) (hd : minor J κ Z D) (he : minor J κ Z E)
    (hh : ∀ n, 0 < n → 0 < move l n → SoundPair J l x y u H n →
      W n * V (move l n) = D n * E (move l n)) :
    |pairing W V l X - pairing D E l X| ≤ H * Scale.pw (-4) H := by
  let B := (indices l X).filter (fun n => ¬SoundPair J l x y u H n)
  have hb : scope H l B := (scope_of hx).sub (filter_subset _ _)
  have ht := hs.1 B hb (fun _ h => (mem_filter.mp h).2)
  have hg : ∑ n ∈ (indices l X).filter (SoundPair J l x y u H),
      W n * V (move l n) =
      ∑ n ∈ (indices l X).filter (SoundPair J l x y u H), D n * E (move l n) := by
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact hh _ (hx.first hn).1 (hx.second hn).1 he
  unfold pairing
  rw [← sum_filter_add_sum_filter_not _ (SoundPair J l x y u H),
    ← sum_filter_add_sum_filter_not (indices l X) (SoundPair J l x y u H)
      (fun n => D n * E (move l n)),hg,add_sub_add_left_eq_sub]
  refine (abs_sub ..).trans ((add_le_add (hw.sum hv hb ht) (hd.sum he hb ht)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg H))
  exact le_of_eq (by ring)

lemma small_short (hn : 0 < n) (h : Normal y u H n) (hw : w ≤ Scale.bottom y H) :
    part (small w) n ≤ Scale.bottom u H :=
  (Nat.le_of_dvd (part_pos (zone_p y H) _)
    (part_sub (small_primes w) (zone_p y H) (small_sub hw) hn (dvd_refl _))).trans h.short

lemma cut_front (hn : 0 < n) (h : Normal y u H n) (hw : w ≤ Scale.bottom y H)
    (W : ℕ → ℝ) : cut W (Scale.bottom u H) (small w) n = front W w n :=
  sumAt_eq (small_primes _) hn (small_short hn h hw) W
end Duo

end DM
end

-- PairedFront
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def bill (H : ℕ) (x : ℝ) := (H:ℝ) * Scale.pw x H

lemma bill_nn (H : ℕ) (x : ℝ) : 0 ≤ bill H x :=
  mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le

lemma three (hx : x < y) :
    ∀ᶠ H : ℕ in atTop, bill H x + (bill H x + bill H x) ≤ bill H y := by
  filter_upwards [((pw_grow x).left (by norm_num : (0:ℝ) ≤ 3)).le hx] with H he
  unfold bill
  have ht := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H)
  linarith

lemma front_match (hw : Tame J κ Z W) (hg : Tame J κ Z V)
    (hs : safe J κ Z l x y u H) (hx : ShiftBox H X l) (hz : w ≤ Scale.bottom y H) :
    |pairing (front W w) (front V w) l X -
      pairing (cut W (Scale.bottom u H) (small w)) (cut V (Scale.bottom u H) (small w)) l X| ≤
        bill H (-4) := by
  apply replace hs hx (minor.front hw _) (minor.front hg _) (minor.cut hw _ _) (minor.cut hg _ _)
  intro n hn hm h
  rw [cut_front hn h.left hz,cut_front hm h.right hz]

lemma front_volume (hl : l ≠ 0) (hw : Tame J κ Z W) (hg : Tame J κ Z V)
    (h1 : Tame J κ Z (fun _ => 1)) (hs : moments W) (ht : moments V)
    (hc : Control J κ l x y u) (hv : 0 < v) (he : v ≤ grain) (hu : v ≤ y) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, ShiftBox H X l → ∀ w, w ≤ Scale.bottom v H →
      |pairing (front W w) (front V w) l X - X * volume W V l (small w)| ≤ bill H (-3) := by
  filter_upwards [safe_ok hc Z,grow_ll.nn,budgets_ok hw h1 hv he u,budgets_ok hg h1 hv he u,
    scan_small (W:=W) (V:=V) (v:=v) hc.thin l (-4),
    volume_main hl hw hg h1 hs ht hv he (hu.trans_lt hc.wider) (-4),
    three (by norm_num : (-4:ℝ) < -3)] with H ha hh hW hV hb hm h3 X hx w hz
  have hP : small w ⊆ zone v H := small_sub hz
  have hF := front_match hw hg ha hx (hz.trans (bot_mono hh hu))
  have hG := hb _ (hW _ hP) (hV _ hP) X
  have hX : X ≤ H := by have := hx.2.1;omega
  refine (abs_sub_le ..).trans ((add_le_add hF
    ((abs_sub_le ..).trans (add_le_add hG ?_))).trans h3)
  rw [← mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hX) (hm _ hP) (abs_nonneg _) (Nat.cast_nonneg _)
end Duo

end DM
end

-- FlatStart
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma char_blocks [NeZero q] {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1) :
    (∑ n ∈ range q, χ ((1:ZMod q) + n)) = 0 := by
  have hz : ∑ n : ZMod q, χ (1 + n) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft (1:ZMod q)) χ).trans (MulChar.sum_eq_zero_of_ne_one hc)
  refine Eq.trans ?_ hz
  refine sum_bij (fun n _ => (n:ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt
      (mem_range.mp hj)] using congrArg ZMod.val he
  · exact fun n _ => ⟨n.val,mem_range.mpr n.val_lt,ZMod.natCast_zmod_val _⟩

lemma char_prefix (hq : 0 < q) {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ ((1:ZMod q) + n)‖ ≤ q := by
  let : NeZero q := ⟨hq.ne'⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : q ≤ N
    · have he := ih (N-q) (by omega)
      rw [← Nat.add_sub_of_le h,sum_range_add,char_blocks hc,zero_add]
      simpa only [Nat.cast_add,ZMod.natCast_self,zero_add] using he
    refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => (1:ℝ))
      (fun n _ => χ.norm_le_one _)).trans ?_)
    simpa using (Nat.cast_le (α:=ℝ) |>.mpr (by omega : N ≤ q))

lemma char_segment (hq : 0 < q) {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q := by
  rw [show Icc 1 N = Ico 1 (N+1) by ext;rw [mem_Icc,mem_Ico];omega,sum_Ico_eq_sum_range]
  simpa only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,add_comm] using char_prefix hq hc N
end Duo

end DM
end

-- FlatChar
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma flat_insert (hP : primes P) (hp : p.Prime) (hne : p ∉ P)
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    pre (flat (insert p P)) (fun n => χ (n:ZMod q)) x =
      pre (flat P) (fun n => χ (n:ZMod q)) x -
        χ (p:ZMod q) * pre (flat P) (fun n => χ (n:ZMod q)) (x/p) := by
  have he (n : ℕ) :
      (flat (insert p P) n:ℂ) * χ (n:ZMod q) = (flat P n:ℂ)*χ (n:ZMod q) -
        if p ∣ n then (flat P n:ℂ)*χ (n:ZMod q) else 0 := by
    unfold flat
    rw [strip_insert,OGP.cut];split <;> simp
  simp only [pre,icc_eq,he,sum_sub_distrib,Nat.floor_div_natCast]
  congr 1
  rw [← sum_filter,Mark.sum_multiples hp.pos ⌊x⌋₊ (fun n _ => (flat P n:ℂ)*χ (n:ZMod q)),
    mul_sum]
  exact sum_congr rfl fun n _ => by
    rw [flat_mul hP hp hne,Nat.cast_mul,map_mul,mul_left_comm]

lemma flat_initial (hq : 0 < q) {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1)
    (hx : 0 ≤ x) (hσ : 0 ≤ σ) :
    ‖pre (flat ∅) (fun n => χ (n:ZMod q)) x‖ ≤ q*x^σ := by
  simp only [pre,Sift.flat,Sift.strip,Sift.clearOf,notMem_empty,false_implies,implies_true,ite_true,
    Complex.ofReal_one,one_mul]
  rcases lt_or_ge x 1 with hs|hs
  · have he : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hs
    simp only [he, Icc_eq_empty_of_lt Nat.one_pos,sum_empty,norm_zero]
    positivity
  exact (char_segment hq hc _).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hs hσ))
end Duo

end DM
end

-- FlatLaw
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma flat_osc (hq : 0 < q) {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1)
    (hP : primes P) (hσ : 0 ≤ σ) (hs : ∀ p ∈ P, Real.log p * (1-σ) ≤ 1) :
    ∀ x : ℝ, 0 ≤ x →
    ‖pre (flat P) (fun n => χ (n:ZMod q)) x‖ ≤ q*Real.exp (3*Sound.invs P)*x^σ := by
  induction P using Finset.induction_on with
  | empty =>
    intro x hx
    simpa only [Sound.invs,sum_empty,mul_zero,Real.exp_zero,mul_one] using
      flat_initial hq hc hx hσ
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hr : primes P := fun _ h => hP _ (mem_insert_of_mem h)
    have ht := ih hr (fun _ h => hs _ (mem_insert_of_mem h))
    have h3 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have h4 : 1/(p:ℝ)^σ ≤ 3*(1/(p:ℝ)) := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) h3,one_mul]
      exact rough_power hp (hs p (mem_insert_self _ _))
    intro x hx
    rw [flat_insert hr hp hn]
    refine (norm_sub_le ..).trans ((add_le_add (ht _ hx) (le_trans ?_ (ht (x/p) (by positivity)))).trans ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    rw [Real.div_rpow hx h3.le,Sound.invs,Sound.invs,sum_insert hn,mul_add,Real.exp_add]
    have h5 := (add_le_add_left h4 1).trans (Real.add_one_le_exp _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
        (Nat.cast_nonneg q)) (Real.rpow_nonneg hx σ))
    exact le_of_eq (by ring)

lemma law_flat (hP : primes P) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hs : ∀ p ∈ P, Real.log p * (1-σ) ≤ 1) (N Q : ℕ) :
    law N Q (flat P) (Sift.density P) σ ((Q+1:ℝ)*Real.exp (3*Sound.invs P)) := by
  intro a ha
  unfold bare
  by_cases he : a.ch = 1
  · simp only [Sift.center,he,ite_true]
    exact (flat_rate hP hσ hσ' hs N).mono (le_mul_of_one_le_left
      (Real.exp_pos _).le (le_add_of_nonneg_left (Nat.cast_nonneg Q)))
  intro x hx _
  simp only [Sift.center,ite_eq_right he,Sift.discrepancy,Complex.ofReal_zero,zero_mul,sub_zero]
  exact (flat_osc a.pos he hP hσ hs _ hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr ha).trans (le_add_of_nonneg_right zero_le_one))
      (Real.exp_pos _).le) (Real.rpow_nonneg hx σ))
end Duo

end DM
end

-- OuterLaw
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma roughen (hw : J ≤ w) (W : ℕ → ℝ) :
    Sift.strip (small w \ small J) (onRough W J) = onRough W w := by
  funext n
  have he : clearOf (small w) n ↔
      clearOf (small w \ small J) n ∧ clearOf (small J) n := by
    refine ⟨fun h => ⟨fun p hp => h p (mem_sdiff.mp hp).1,
      fun p hp => h p (small_sub hw hp)⟩,?_⟩
    rintro ⟨hf,hg⟩ p hp
    by_cases he : p ∈ small J
    · exact hg p he
    exact hf p (mem_sdiff.mpr ⟨hp,he⟩)
  simp only [onRough,Sift.strip,he,ite_and]

def ticket (H Q : ℕ) : ℝ := (Q+1:ℝ) * Scale.pw 1 H
lemma ticket_nn (H Q : ℕ) : 0 ≤ ticket H Q :=
  mul_nonneg (by positivity) (pw_pos _ _).le

lemma extra_exp (hv : 0 < v) (he : v ≤ grain) (hK : 0 ≤ K) (hx : 0 ≤ x) (hu : x ≤ 48) :
    ∀ᶠ H : ℕ in atTop, ∀ P, P ⊆ zone v H →
      K * Real.exp (x * Sound.invs P) ≤ Scale.pw 1 H := by
  have hg := ((invs_at hv).mul x).exp.left hK
  have h' : x*v < 1 := (mul_le_mul_of_nonneg_right hu hv.le).trans_lt
    (by unfold grain at he;linarith)
  filter_upwards [hg.le h'] with H hb P hp
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (invs_mono hp) hx)) hK) hb

lemma outer_law (hb : Base J (onRough V J) c) (hv : 0 < v) (he : v ≤ grain) :
    ∀ᶠ H : ℕ in atTop, ∀ w, J ≤ w → w ≤ Scale.bottom v H →
      ∃ z : ℝ, 0 ≤ z ∧ z ≤ c ∧ ∀ Q,
      law H Q (onRough V w) z (Scale.sigma v H) (ticket H Q) := by
  obtain ⟨d,A,hd,hA,hu⟩ := hb.easy
  filter_upwards [neg_tiny hv hd,extra_exp hv he hA.le (by norm_num : (0:ℝ) ≤ 48) le_rfl]
    with H hs ht w hw hw'
  let P := small w \ small J
  have hp : primes P := fun p h => small_primes _ _ (mem_sdiff.mp h).1
  have hp' : P ⊆ zone v H := sdiff_subset.trans (small_sub hw')
  have h1 := local_lb hb.mul H P
  have h2 := zero_lt_one.trans_le h1
  refine ⟨c/localProd H (onRough V J) P,div_nonneg hb.pos.le h2.le,
    div_le_self hb.pos.le h1,fun Q => ?_⟩
  have ha := hu _ (pw_pos _ _).le hs H Q
  have hh : ∀ p ∈ P, geom (onRough V J) 4 p ∧ 48 ≤ (p:ℝ) ∧
      Real.log p * (1-Scale.sigma v H) ≤ 1 := by
    intro p h
    have hq := hp _ h
    have hj : J < p := lt_of_not_ge fun hle =>
      (mem_sdiff.mp h).2 (mem_small.mpr ⟨hq,hle⟩)
    have hh' : (96:ℝ) ≤ p := by exact_mod_cast hb.size.trans hj.le
    exact ⟨hb.power p hq hj,by linarith,sig_test (mem_small.mp (hp' h)).2 hq.pos⟩
  have hz := ha.strip hb.mul (by positivity) hp hh
  rw [show P = _ from rfl,roughen hw] at hz
  refine hz.mono ?_
  rw [mul_comm A,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht P hp') (by positivity)
end Duo

end DM
end
