import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z10Majorant
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z09MangPrime
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z02Source

section PartFourier
noncomputable section
namespace Endpoint
open Finset
open LeanLab.Song2020.Repair591FourierMajorant

def modes (H : ℕ) := Icc (-(H:ℤ)) (H:ℤ)
def core (H : ℕ) := (modes H).filter (fun h => h ≠ 0)

lemma in_modes {H : ℕ} {h : ℤ} (hh : h ∈ modes H) : |h| ≤ (H:ℤ) := abs_le.mpr (mem_Icc.mp hh)
lemma core_mem {H : ℕ} {h : ℤ} (hh : h ∈ core H) :
    1 ≤ |(h:ℝ)| ∧ |(h:ℝ)| ≤ H := by
  have h1 : 1 ≤ |h| := by
    obtain ⟨_,hn⟩ := mem_filter.mp hh
    have hpos := abs_pos.mpr hn
    omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast in_modes (mem_filter.mp hh).1⟩

lemma core_size {H : ℕ} (hH : 1 ≤ H) : ((core H).card:ℝ) ≤ 3 * H := by
  have hm : (modes H).card ≤ 3 * H := by unfold modes;rw [Int.card_Icc];omega
  exact_mod_cast (show (core H).card ≤ 3 * H from
    (card_le_card (filter_subset _ (modes H))).trans hm)

lemma fourier_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℕ), 1 ≤ H → ∀ (s : Finset ℕ) (w : ℕ → ℂ)
      (x : ℕ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ n ∈ s, ‖w n‖ ≤ 1) →
      (∀ h ∈ core H, ‖∑ n ∈ s, w n * eC (x n * h)‖ ≤ D ∧
        ‖∑ n ∈ s, eC (x n * h)‖ ≤ D) →
      ‖∑ n ∈ s, w n * (saw (x n):ℂ)‖ ≤ C * (6 * H * D + s.card / (H:ℝ)) := by
  obtain ⟨C,hC,a,b,hbound⟩ := song_lemma1_majorant591
  refine ⟨C,hC,?_⟩
  intro H hH s w x D hD hw hmain
  have hhp : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := zero_lt_one.trans_le hhp
  obtain ⟨ha,hb,h⟩ := hbound H hH
  let A (t : ℝ) : ℂ := ∑ j ∈ core H, a H j * eC (t * j)
  let P (t : ℝ) : ℂ := ∑ j ∈ modes H, b H j * eC (t * j)
  have hA : ‖∑ n ∈ s, w n * A (x n)‖ ≤ 3 * H * (C*D) := by
    dsimp only [A]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ core H, C*D := by
        refine sum_le_sum fun j hj => ?_
        have hh : ‖a H j‖ ≤ C := (ha j (mem_filter.mp hj).2
          (in_modes (mem_filter.mp hj).1)).trans (div_le_self hC (core_mem hj).1)
        have he : (∑ n ∈ s, w n * (a H j * eC (x n * j))) =
            a H j * ∑ n ∈ s, w n * eC (x n * j) := by
          rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
        rw [he,norm_mul]
        exact mul_le_mul hh (hmain j hj).1 (norm_nonneg _) hC
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (core_size hH) (by positivity)
  have hP : (∑ n ∈ s, (P (x n)).re) ≤ 3 * H * (C*D) + C * s.card / H := by
    rw [← Complex.re_sum]
    dsimp only [P]
    rw [sum_comm]
    apply (Complex.re_le_norm _).trans
    refine (norm_sum_le _ _).trans ?_
    have hz : (0:ℤ) ∈ modes H := by simp [modes]
    have he : (modes H).erase 0 = core H := by ext; simp [core,and_comm]
    rw [← sum_erase_add _ _ hz, he]
    apply add_le_add
    · calc
        _ ≤ ∑ _ ∈ core H, C*D := by
          refine sum_le_sum fun j hj => ?_
          rw [← mul_sum, norm_mul]
          exact mul_le_mul ((hb j (in_modes (mem_filter.mp hj).1)).trans (div_le_self hC hhp))
            (hmain j hj).2 (norm_nonneg _) hC
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (core_size hH) (by positivity)
    · have he0 (n : ℕ) : eC (x n * ((0:ℤ):ℝ)) = 1 := by simp [eC]
      simp only [he0,mul_one,sum_const,nsmul_eq_mul, norm_mul,Complex.norm_natCast]
      have hh := hb 0 (in_modes hz)
      exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg s.card)).trans_eq (by ring)
  have hm : ‖(∑ n ∈ s, w n * (saw (x n):ℂ)) - ∑ n ∈ s, w n * A (x n)‖ ≤
      ∑ n ∈ s, (P (x n)).re := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw n hn)).trans (h (x n)).2
  apply (norm_le_norm_sub_add _ (∑ n ∈ s, w n * A (x n))).trans
  exact (add_le_add (hm.trans hP) hA).trans_eq (by ring)

end Endpoint
end
end PartFourier

section PartSaw
noncomputable section
namespace Endpoint
open Finset
open LeanLab.Song2020.Repair591FourierMajorant
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
open scoped ArithmeticFunction.Moebius

lemma phase_eq (X : ℝ) (h : ℤ) (d : ℕ) :
    eC (X / (d:ℝ) * (h:ℝ)) = phase (X * h) d := by
  rw [div_mul_eq_mul_div]
  unfold phase eC eK
  congr 1;push_cast;ring

private lemma frequency_mode {B : ℝ} (hb : 2 ≤ B) {h : ℤ} (hh : h ∈ core ⌊B^16⌋₊) :
    Frequency B (B^10000 * h) := by
  have hp : 0 < B := by linarith
  obtain ⟨h1,h2⟩ := core_mem hh
  have hle := h2.trans (Nat.floor_le (by positivity))
  have he : |B^10000 * h| = B^10000 * |(h:ℝ)| := by rw [abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
  constructor
  · rw [he]
    exact le_mul_of_one_le_right (pow_nonneg hp.le _) h1
  · rw [he]
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg hp.le 10000)).trans_eq (by ring)


lemma saw_core (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {s : Finset ℕ}, Window B s →
      ∀ (f : ℕ → ℝ), (∀ n ∈ s, |f n| ≤ 1) →
      (∀ X : ℝ, Frequency B X →
        ‖∑ d ∈ s, (f d:ℂ) * phase X d‖ ≤ D * B^4901 ∧
        ‖∑ d ∈ s, phase X d‖ ≤ D * B^4901) →
      |∑ d ∈ s, f d * saw (B^10000 / d)| ≤ C * B^4985 := by
  obtain ⟨C,hC,hbound⟩ := fourier_bound
  refine ⟨1 + C * (6 * D + 2), by positivity,?_⟩
  intro B s w f hf hE
  have hb := w.pos
  have h1 := w.one
  let H := ⌊B^16⌋₊
  have hHp : 1 ≤ H := Nat.floor_pos.mpr (one_le_pow₀ h1)
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hHp
  have hhlo : B^16 ≤ 2 * (H:ℝ) := by
    have hh : B^16 < (H:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hhhi : (H:ℝ) ≤ B^16 := Nat.floor_le (by positivity)
  have hv := hbound H hHp s (fun d => (f d:ℂ)) (fun d => B^10000 / d) (D * B^4901)
    (by positivity) (fun d hd => by rw [Complex.norm_real,Real.norm_eq_abs];exact hf d hd) (by
      intro h hh
      simp_rw [phase_eq]
      exact hE _ (frequency_mode w.two hh))
  have hcast :
      ‖∑ d ∈ s, (f d:ℂ) * (saw (B^10000 / d):ℂ)‖ =
        |∑ d ∈ s, (f d) * saw (B^10000 / d)| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast;rfl
  rw [← hcast]
  have hx : 6 * H * (D * B^4901) ≤ 6 * D * B^4985 := by
    calc
      _ ≤ 6 * B^16 * (D * B^4901) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhhi (by norm_num)) (by positivity)
      _ = 6 * D * B^4917 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1 (show 4917 ≤ 4985 by decide)) (by positivity)
  have hy : (s.card:ℝ) / H ≤ 2 * B^4985 := by
    rw [div_le_iff₀ (show (0:ℝ) < H by linarith)]
    calc
      _ ≤ B^5001 := w.size
      _ = B^16 * B^4985 := by ring
      _ ≤ 2 * (H:ℝ) * B^4985 := mul_le_mul_of_nonneg_right hhlo (by positivity)
      _ = _ := by ring
  exact hv.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hy) hC).trans
    (by linarith only [show 0 ≤ B^4985 by positivity]))



theorem saw_scale (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {s : Finset ℕ}, Window B s →
      ∀ (f : ℕ → ℝ) {R : ℝ}, 0 < R → (∀ n ∈ s, |f n| ≤ R) →
      (∀ X : ℝ, Frequency B X →
        ‖∑ d ∈ s, (f d:ℂ) * phase X d‖ ≤ R * (D * B^4901)) →
      |∑ d ∈ s, f d * saw (B^10000 / d)| ≤ R * (C * B^4985) := by
  have hv : 0 < vdcC := by linarith [vdcC_ge]
  obtain ⟨C,hC,h⟩ := saw_core (D+vdcC) (by positivity)
  refine ⟨C,hC,?_⟩
  intro B s w f R hR hf hE
  have hb := w.pos
  have hh := h w (fun n => f n / R) (by
    intro n hn
    rw [abs_div,abs_of_pos hR];exact div_le_one_of_le₀ (hf _ hn) hR.le) (by
    intro X hX
    constructor
    · simp only [Complex.ofReal_div, div_mul_eq_mul_div, ←sum_div,norm_div,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact ((div_le_iff₀' hR).mpr (hE X hX)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · exact (unweighted w hX).trans
        (mul_le_mul (by linarith) (pow_le_pow_right₀ w.one (by decide)) (by positivity)
          (by positivity)))
  simp only [div_mul_eq_mul_div,←sum_div,abs_div,abs_of_pos hR] at hh
  exact (div_le_iff₀' hR).mp hh

theorem prime_saw :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {s : Finset ℕ}, Window B s →
      ∀ L : ℝ, |∑ n ∈ s, pweight L n * saw (B^10000 / n)| ≤ C * B^4986 := by
  obtain ⟨D,hD,hm⟩ := pweight_mode
  obtain ⟨C,hC,h⟩ := saw_scale D hD
  refine ⟨(5001*4)*C,by positivity,?_⟩
  intro B s w L
  have hb := w.pos
  have h1 : 1 ≤ 5001*4*B := by linarith [w.one]
  apply (h w (pweight L) (R:=5001*4*B) (by positivity) ?_ ?_).trans_eq
  · ring
  · intro n hn
    rw [pweight,abs_mul,abs_of_nonneg (pm_bounds w _ hn).1,abs_of_nonneg (Quarter.win_bound _).1]
    exact (mul_le_mul (pm_bounds w _ hn).2 (Quarter.win_bound _).2
      (Quarter.win_bound _).1 (by positivity)).trans_eq (by ring)
  · intro X f
    exact (hm w f L).trans (le_mul_of_one_le_left (by positivity) h1)

lemma flaw_id (x : ℝ) (hx : 0 ≤ x) (m : ℝ) :
    m * ((⌊x⌋₊:ℝ) - x) = -(m * saw x) - m/2 := by
  unfold saw
  rw [Int.floor_eq_iff.mpr (show ((⌊x⌋₊:ℤ):ℝ) ≤ x ∧
      x < ((⌊x⌋₊:ℤ):ℝ) + 1 by
        push_cast;exact ⟨Nat.floor_le hx,Nat.lt_floor_add_one _⟩)]
  push_cast;ring


end Endpoint
end
end PartSaw

section PartMulti
noncomputable section
namespace Shape
open Finset Quarter Endpoint
open LeanLab.Song2020.Repair591FourierMajorant (saw)
open scoped Classical
variable {K k r a b : ℕ} {B X : ℝ} {s : Finset ℕ}

set_option maxRecDepth 10000 in
lemma power_norm (hK : minK ≤ (K:ℝ)) (k r n : ℕ) :
    power (mBlk K) (fun e => mean K k e / qmax K k) r n =
      pw K k r n / qmax K k ^ r := by
  unfold pw power
  rw [sum_div]
  exact sum_congr rfl fun a _ => by
    rw [row,row,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_right_comm]

set_option maxRecDepth 10000 in
lemma ps_sub (hr : 1 ≤ ((K^2:ℕ):ℝ)) (ha : a ≤ r)
    (hu : (9*((K^2:ℕ):ℝ))^r ≤ B^5001) :
    ps K a ⊆ Icc 1 ⌊B^5001⌋₊ := by
  intro i hi
  have h := ps_bounds hi
  exact mem_Icc.mpr ⟨by exact_mod_cast (one_le_pow₀ hr).trans h.1,
    Nat.le_floor (h.2.trans ((pow_le_pow_right₀ (by linarith) ha).trans hu))⟩

set_option maxRecDepth 10000 in
lemma norm_support (hK : minK ≤ (K:ℝ)) (k : ℕ) (hB : 0 < B)
    (ha : B^500 < ((K^2:ℕ):ℝ)^a) (n : ℕ)
    (hn : (↑(power (mBlk K) (fun e => mean K k e / qmax K k) a n):ℂ) ≠ 0) :
    ⌊B^500⌋₊ < n := by
  have hs : n ∈ ps K a := by
    by_contra h
    exact hn (by rw [power_zero _ h];simp)
  have hn' : ((K^2:ℕ):ℝ)^a ≤ (n:ℝ) := (ps_bounds hs).1
  apply (Nat.floor_lt (pow_nonneg hB.le 500)).mpr
  exact lt_of_lt_of_le ha hn'

set_option maxRecDepth 10000 in
lemma norm_bnd (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k) (a n : ℕ) :
    |power (mBlk K) (fun e => mean K k e / qmax K k) a n| ≤ 1 := by
  rw [power_norm hK,abs_div,abs_of_nonneg (pow_nonneg (qmax_pos hK k).le _)]
  exact div_le_one_of_le₀ (pw_bound hK hq a n) (pow_nonneg (qmax_pos hK k).le _)

def middleD := 8004 * vdcC
set_option maxRecDepth 10000 in
lemma middleD_pos : 0 < middleD := by unfold middleD;linarith [vdcC_ge]

set_option maxRecDepth 10000 in
lemma multi_mode (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k)
    (w : Window B s) (f : Frequency B X)
    (ha : B^500 < ((K^2:ℕ):ℝ)^a) (hb : B^500 < ((K^2:ℕ):ℝ)^b)
    (hu : (9*((K^2:ℕ):ℝ))^(a+b) ≤ B^5001) (hs : ps K (a+b) ⊆ s) :
    ‖∑ n ∈ s, (power (mBlk K) (fun e => mean K k e / qmax K k) (a+b) n:ℂ) * phase X n‖ ≤
      middleD * B^4901 := by
  have hN := (aBox_bounds hK).hN_ge1
  have hh (i n : ℕ) (_ : n ∈ Icc 1 ⌊B^5001⌋₊) :
      ‖(↑(power (mBlk K) (fun e => mean K k e / qmax K k) i n):ℂ)‖ ≤ 1 * B := by
    rw [Complex.norm_real,Real.norm_eq_abs,one_mul]
    exact (norm_bnd hK hq i n).trans w.one
  apply (power_mode (ps_sub hN (Nat.le_add_right _ _) hu) (ps_sub hN (Nat.le_add_left _ _) hu) hs
    _ _).trans
  apply (type_two w f le_rfl _ _ (hh a) (hh b)
    (norm_support (B:=B) (a:=a) hK k w.pos ha) (norm_support (B:=B) (a:=b) hK k w.pos hb)).trans
  rw [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.one (by decide)) middleD_pos.le

set_option maxRecDepth 10000 in
theorem multi_saw :
    ∃ C : ℝ, 0 < C ∧ ∀ {K k a b : ℕ} {B : ℝ}, minK ≤ (K:ℝ) → QBlkProps K k →
      2 ≤ B → B^500 < ((K^2:ℕ):ℝ)^a → B^500 < ((K^2:ℕ):ℝ)^b →
      B^4990 ≤ ((K^2:ℕ):ℝ)^(a+b) → (9*((K^2:ℕ):ℝ))^(a+b) ≤ B^5001 →
      |∑ n ∈ ps K (a+b), pw K k (a+b) n *
         LeanLab.Song2020.Repair591FourierMajorant.saw (B^10000/n)| ≤
        qmax K k ^ (a+b) * (C * B^4985) := by
  obtain ⟨C,hC,h⟩ := saw_scale middleD middleD_pos
  refine ⟨C,hC,?_⟩
  intro K k a b B hK hq hB ha hb hl hu
  let s := Icc ((K^2)^(a+b)) ((9*K^2)^(a+b))
  have hs : ps K (a+b) ⊆ s := by
    intro i hi
    exact mem_Icc.mpr ⟨by exact_mod_cast (ps_bounds hi).1,by exact_mod_cast (ps_bounds hi).2⟩
  have w : Window B s := by
    refine ⟨hB,?_,?_⟩
    · intro i hi j hj n hn hn'
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hn,hn'.trans (mem_Icc.mp hj).2⟩
    · intro n hn
      exact ⟨hl.trans (by exact_mod_cast (mem_Icc.mp hn).1),
        le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hu⟩
  have hq' := pow_pos (qmax_pos hK k) (a+b)
  have hsum := h w (power (mBlk K) (fun e => mean K k e / qmax K k) (a+b)) zero_lt_one
    (fun i _ => norm_bnd hK hq (a+b) i) (fun _ hf => by rw [one_mul];exact multi_mode (B:=B) (a:=a) (b:=b) hK hq w hf ha hb hu hs)
  rw [one_mul,←sum_subset hs (fun n _ hn => by rw [power_zero _ hn,zero_mul])] at hsum
  simp only [power_norm hK,div_mul_eq_mul_div,←sum_div,abs_div,abs_of_pos hq'] at hsum
  exact (div_le_iff₀' hq').mp hsum

end Shape
end
end PartMulti

section PartSingle
noncomputable section
namespace Shape
open Finset Quarter Endpoint
open LeanLab.Song2020.Repair591FourierMajorant
open scoped Classical
variable {K k n : ℕ} {B A : ℝ}

abbrev tooth := LeanLab.Song2020.Repair591FourierMajorant.saw
def pError (n : ℕ) (z : ℝ) :=
  ∑ p ∈ band n, Quarter.pweight n p * tooth (z / p)

set_option maxRecDepth 12000 in
lemma error_mode :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {n : ℕ}, 2 ≤ B → B^4990 ≤ (n:ℝ) →
      2*(n:ℝ) ≤ B^5001 → |pError n (B^10000)| ≤ C * B^4986 := by
  obtain ⟨C,hC,h⟩ := prime_saw
  refine ⟨C,hC,?_⟩
  intro B n hb hl hu
  have hwin : Window B (Ico n (2*n)) := by
    refine ⟨hb,?_,?_⟩
    · intro i hi j hj k hk hk'
      exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1.trans hk, hk'.trans_lt (mem_Ico.mp hj).2⟩
    · intro i hi
      exact ⟨hl.trans (by exact_mod_cast (mem_Ico.mp hi).1),
        le_trans (by exact_mod_cast (mem_Ico.mp hi).2.le) hu⟩
  refine le_trans (le_of_eq ?_) (h hwin (Real.log n))
  rw [pError,band,sum_filter]
  apply congrArg (fun x : ℝ => |x|)
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p.Prime <;> simp [h,Quarter.pweight,Endpoint.pweight,pm,tooth]

set_option maxRecDepth 12000 in
lemma prime_pair (K k : ℕ) (z : ℝ) :
    (∑ n ∈ ps K 1, pw K k 1 n * tooth (z/n)) =
    (MBlk K k:ℝ)/((K^2:ℕ):ℝ) * pError (K^2) (z/3) -
    (MBlk K k:ℝ)/(L1Blk K:ℝ) * pError (L1Blk K) z := by
  rw [pw_one _ _ (fun n => tooth (z/n)),Fintype.sum_sum_type,sub_eq_add_neg]
  congr 1
  · rw [pError,mul_sum,←sumAB (K:=K)]
    refine sum_congr rfl fun a _ => ?_
    rw [mean,qBlk,pick,sgnBlk,mBlk,three,mul_one,Nat.cast_mul,Nat.cast_ofNat,div_div,mul_assoc]
  · rw [pError,mul_sum,←sumC (K:=K),←sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [mean,qBlk,pick,sgnBlk,mBlk];ring

set_option maxRecDepth 12000 in
private lemma scale_pow {i j : ℕ} (h : i ≤ j) (ha : 0 < A) (hu : A ≤ B)
    (he : A^j = B^j/3) : B^i ≤ 3*A^i := by
  have hb := ha.trans_le hu
  refine le_of_mul_le_mul_right ?_ (pow_pos ha (j-i))
  calc
    _ ≤ B^i * B^(j-i) := by gcongr
    _ = B^j := by rw [←pow_add,Nat.add_sub_of_le h]
    _ = 3*A^j := by rw [he];ring
    _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le h]

set_option maxRecDepth 12000 in
lemma third_scale (hb : 6 ≤ B) :
    ∃ A : ℝ, 2 ≤ A ∧ A ≤ B ∧ B^10000/3 = A^10000 ∧ B^5001 ≤ 3*A^5001 := by
  let A := (B^10000/3) ^ (((10000:ℕ):ℝ)⁻¹)
  have hp : 0 < B := by linarith
  have ha : 0 < A := by unfold A; positivity
  have he : A^10000 = B^10000/3 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hl : 2 ≤ A := by
    apply le_of_pow_le_pow_left₀ (show (10000:ℕ) ≠ 0 by decide) ha.le
    rw [he,le_div_iff₀ (by norm_num)]
    calc (2:ℝ)^10000 * 3 ≤ 2^10000 * 3^10000 :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by decide)) (by positivity)
      _ = 6^10000 := by rw [←mul_pow, show (2:ℝ)*3 = 6 by norm_num]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb _
  have hu : A ≤ B := by
    apply le_of_pow_le_pow_left₀ (show (10000:ℕ) ≠ 0 by decide) hp.le
    rw [he];exact div_le_self (by positivity) (by norm_num)
  refine ⟨A,hl,hu,he.symm,?_⟩
  exact scale_pow (by decide : 5001 ≤ 10000) ha hu he

set_option maxRecDepth 12000 in
theorem single_saw :
    ∃ C : ℝ, 0 < C ∧ ∀ {K k : ℕ} {B : ℝ}, minK ≤ (K:ℝ) → (MBlk K k:ℝ) ≤ K →
      6 ≤ B → B^4990 ≤ ((K^2:ℕ):ℝ) → 9*((K^2:ℕ):ℝ) ≤ B^5001 →
      |∑ n ∈ ps K 1, pw K k 1 n * tooth (B^10000/n)| ≤
        qmax K k * (C * B^4986) := by
  obtain ⟨C,hC,h⟩ := error_mode
  refine ⟨C,hC,?_⟩
  intro K k B hK hm hb hl hu
  obtain ⟨A,ha,hab,he,h5⟩ := third_scale hb
  have hx := h ha ((pow_le_pow_left₀ (by linarith : 0 ≤ A) hab _).trans hl)
    (by linarith : 2*((K^2:ℕ):ℝ) ≤ A^5001)
  have h3 : (L1Blk K:ℝ) = 3*((K^2:ℕ):ℝ) := by simp [L1Blk]
  have hy := h (by linarith : 2 ≤ B) (hl.trans (aBox_bounds hK).hL1_ge_N) (by linarith)
  have hp := (aBox_bounds hK).hK_pos
  have h0 := (aBox_bounds hK).hN_pos
  have h1 : (MBlk K k:ℝ) / ((K^2:ℕ):ℝ) ≤ 1 / (K:ℝ) := by
    rw [Nat.cast_pow,div_le_div_iff₀ (by positivity) hp]
    nlinarith
  have h2 := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (MBlk K k))
    h0 (aBox_bounds hK).hL1_ge_N).trans h1
  have h3' : 2 / (K:ℝ) ≤ qmax K k := by
    exact div_le_div_of_nonneg_right (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]) hp.le
  have hBp : 0 < B := by linarith
  rw [prime_pair,he]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (MBlk K k:ℝ) / ((K^2:ℕ):ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (MBlk K k:ℝ) / (L1Blk K:ℝ))]
  exact (add_le_add (mul_le_mul h1 (hx.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) hab _) hC.le)) (abs_nonneg _) (by positivity))
    (mul_le_mul h2 hy (abs_nonneg _) (by positivity))).trans
      ((le_of_eq (by ring : _ = 2 / (K:ℝ) * (C * B^4986))).trans
        (mul_le_mul_of_nonneg_right h3' (by positivity)))

end Shape
end
end PartSingle
