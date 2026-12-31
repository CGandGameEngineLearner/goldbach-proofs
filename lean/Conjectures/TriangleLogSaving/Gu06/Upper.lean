import Conjectures.TriangleLogSaving.Gu06.Defs
import Conjectures.TriangleLogSaving.Gu01
import Conjectures.TriangleLogSaving.Gu03

-- Uses Gu01 and Gu03 by kamyururi.
open Finset Real Filter
open scoped Classical
noncomputable section
namespace RoughH

private theorem room (b d C : ℝ) (hb : 0 < b) (ht : b < 1) (hd : 0 < d) (hc : 0 < C) :
    ∀ᶠ L : ℝ in atTop, 36 ≤ L ∧ 1 ≤ L^b ∧ 8*C*log L ≤ L^d ∧
      log L ≤ L^b ∧ 104 * L^b ≤ L := by
  filter_upwards [eventually_ge_atTop (36:ℝ),
    (isLittleO_log_rpow_atTop hd).bound (show 0 < (8*C)⁻¹ by positivity),
    (isLittleO_log_rpow_atTop hb).bound one_pos,
    (tendsto_rpow_atTop (show 0 < 1-b by linarith)).eventually (eventually_ge_atTop 104)]
    with L hl h g w
  have hp : 0 < L := by linarith
  have hl1 : 1 ≤ L := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hl1),
    abs_of_pos (rpow_pos_of_pos hp _), one_mul] at h g
  refine ⟨hl, one_le_rpow hl1 hb.le, (le_inv_mul_iff₀ (by positivity : 0 < 8*C)).mp h, g, ?_⟩
  calc
    _ ≤ L^(1-b)*L^b := mul_le_mul_of_nonneg_right w (by positivity)
    _ = L := by rw [← rpow_add hp, sub_add_cancel, rpow_one]

private theorem calcBound (L N C b d y : ℝ) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 6)
    (hb : 0 < b) (ht : b < 1) (hd : 0 < d) (hc : 0 < C)
    (hl : 36 ≤ L) (hb1 : 1 ≤ L^b) (hC : 8*C*log L ≤ L^d)
    (hg : log L ≤ L^b) (hw : 104 * L^b ≤ L) (hn : exp L = N)
    (hy : 0 < y) (hy' : y ≤ exp (L^b)) (hz : L^b ≤ log (y+1)) :
    (4*N*(C*log L/log (y+1))^k + y^(16*k)) * L^((b-d)*k) ≤ N := by
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hpN : 0 < N := hn ▸ exp_pos L
  have hlog := log_nonneg h1
  have hz' : 0 < log (y+1) := by linarith
  have hbase : C*log L/log (y+1)*L^(b-d) ≤ 1/8 := by
    rw [rpow_sub hp, div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ L^d by positivity),
      mul_le_mul_of_nonneg_right hC (show 0 ≤ L^b by positivity)]
  rw [add_mul, mul_assoc, rpow_mul_natCast hp.le, ← mul_pow]
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  have hkR : (k:ℝ) ≤ 6 := by exact_mod_cast hk'
  have htail : y^(16*k)*(L^(b-d))^k ≤ N/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← hn]
    have hylog := (log_le_iff_le_exp hy).mpr hy'
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by norm_num),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_rpow hp]
    push_cast
    have ha : (b-d)*log L ≤ L^b := by nlinarith
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      mul_le_mul_of_nonneg_left hylog (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k)]
  have hsmall := hpow.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
  rw [pow_one] at hsmall
  nlinarith

private theorem rough (b d : ℝ) (hb : 0 < b) (ht : b < 1) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Finset ℤ, 1 ≤ D.card → D.card ≤ 6 →
    (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) →
    ((cloud n ((Real.log n)^b) D).card:ℝ) * (Real.log n)^((b-d)*D.card) ≤ n := by
  obtain ⟨C,hc,N,hN⟩ := SiftGU.tupleSieve
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (room b d C hb ht hd hc)]
    with n hn hn1 h
  let L := log n
  change 36 ≤ L ∧ 1 ≤ L^b ∧ 8*C*log L ≤ L^d ∧ log L ≤ L^b ∧ 104 * L^b ≤ L at h
  obtain ⟨hl,hb1,hC,hg,hw⟩ := h
  have hp : 0 < L := by linarith
  let y := ⌊exp (L^b)⌋₊
  have hy : 2 ≤ y := Nat.le_floor (by
    push_cast
    linarith [add_one_le_exp (L^b)])
  have hy' : (y:ℝ) ≤ exp (L^b) := Nat.floor_le (by positivity)
  have hz : L^b ≤ log (y+1) := (le_log_iff_exp_le (by positivity)).mpr
    (Nat.lt_floor_add_one _).le
  intro D hD hu ha
  have hcard : (D.card:ℝ) ≤ √L := by
    exact (show (D.card:ℝ) ≤ 6 by exact_mod_cast hu).trans
      ((le_sqrt (by norm_num) hp.le).mpr (by linarith))
  have hs := hN n hn D (card_pos.mp hD) hcard ha y hy (cloud n (L^b) D) (by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    refine ⟨Nat.le_of_lt_succ (mem_range.mp hx), ?_⟩
    intro a hA p hP hdiv
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hP
    have hv := Nat.minFac_le_of_dvd hpr.two_le
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv))
    have hm := hv.trans hle
    have hlt := hx' a hA
    have hpos : 0 < (((x:ℤ)+a).natAbs.minFac:ℝ) := by exact_mod_cast Nat.minFac_pos _
    exact (not_lt_of_ge ((log_le_iff_le_exp hpos).mpr
      ((Nat.cast_le.mpr hm).trans hy'))) hlt)
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans
    (calcBound L n C b d y D.card hD hu hb ht hd hc hl hb1 hC hg hw
      (exp_log (by positivity)) (by positivity) hy' hz)

theorem clouds :
    ∀ᶠ n : ℕ in atTop, ∀ D : Finset ℤ, 1 ≤ D.card → D.card ≤ 6 →
    (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) →
    ((cloud n ((Real.log n)^((5:ℝ)/6)) D).card:ℝ) * (Real.log n)^(((5:ℝ)/6)*D.card-1/24) ≤ n := by
  filter_upwards [rough (5/6) (1/144) (by norm_num) (by norm_num) (by norm_num),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n h hn D hd hu ha
  refine le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn ?_)
    (by positivity)) (h D hd hu ha)
  linarith [show (D.card:ℝ) ≤ 6 by exact_mod_cast hu]

private def roots (n m : ℕ) (j : ℤ) : Finset ℤ :=
  {0, -(n:ℤ), (↑(2*m : ℕ):ℤ)*j-n}

private def shifts (n m H : ℕ) :=
  (Icc (-(H:ℤ)) (H:ℤ)).filter fun j => (↑(2*m : ℕ):ℤ)*j ≠ 0 ∧
    -(n:ℤ) ≤ (↑(2*m : ℕ):ℤ)*j ∧ (↑(2*m : ℕ):ℤ)*j < n

private theorem covering (n m H : ℕ) (l : ℝ) (hm : 0 < m) (hh : n ≤ H*(2*m))
    (X S T : Finset ℕ) (h : config n m l X S T) :
    X ∩ T ⊆ (shifts n m H).biUnion fun j => cloud n l (roots n m j) := by
  obtain ⟨hX,hxR,⟨hS,hsR⟩,⟨_,htR⟩,_,_,_,he,_,hd⟩ := h
  intro x hx
  obtain ⟨hx,ht⟩ := mem_inter.mp hx
  have hp : 0 < 2*m := by omega
  have hne : (S.filter fun y => y % (2*m) = x % (2*m)).Nonempty := by
    rw [← card_pos, he _ (mem_range.mpr (Nat.mod_lt x hp))]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨s,hs⟩ := hne
  obtain ⟨hs,heq⟩ := mem_filter.mp hs
  have hxs := ne_of_mem_of_not_mem hx (show s ∉ X from fun h' => disjoint_left.mp hd h' hs)
  obtain ⟨j,hj⟩ := Nat.ModEq.dvd (show x ≡ s [MOD 2*m] from heq.symm)
  have hxb := mem_Icc.mp (mem_filter.mp (hX hx)).1
  have hsb := mem_Icc.mp (mem_filter.mp (hS hs)).1
  refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ?_, by omega⟩, ?_⟩
  · have hh' : (n:ℤ) ≤ (↑(2*m : ℕ):ℤ)*H := by exact_mod_cast (mul_comm H (2*m) ▸ hh : n ≤ 2*m*H)
    have hp' : (0:ℤ) < (↑(2*m : ℕ):ℤ) := by exact_mod_cast hp
    constructor
    · apply le_of_mul_le_mul_left _ hp'
      rw [mul_neg]
      omega
    · apply le_of_mul_le_mul_left _ hp'
      omega
  · refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    intro a ha
    simp only [roots, mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · simpa using hxR x hx
    · rw [show ((x:ℤ) + -(n:ℤ)).natAbs = n-x by omega]
      exact htR x ht
    · rw [show ((x:ℤ) + ((↑(2*m : ℕ):ℤ)*j-n)).natAbs = n-s by omega]
      exact hsR s hs

theorem upper (β : ℝ) (hb : 5/6 < β) (ht : β < 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ X S T : Finset ℕ, config n (modH n) ((Real.log n)^β) X S T →
    ((X ∩ T).card:ℝ) ≤ ε*((n:ℝ)/(Real.log n)^2) := by
  let d := (β-5/6)/2
  let p := (β-d)*3
  have hd : 0 < d := by unfold d; linarith
  have hp : 0 < p-5/2 := by unfold p d; linarith
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [rough β d (by linarith) ht hd, eventually_ge_atTop 1024,
    hlog.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop hp |>.comp hlog).eventually (eventually_ge_atTop (19/ε))]
    with n hr hn hl ha X S T h
  let L := log n
  let H := ⌈8 * √L⌉₊
  let m := modH n
  change 1 ≤ L at hl
  change 19/ε ≤ L^(p-5/2) at ha
  have hL : 0 < L := by linarith
  obtain ⟨hm,_,hh⟩ := SiftU3.mLevel n hn hl
  have hcover := covering n m H (L^β) hm hh X S T h
  have hsum : ((X ∩ T).card:ℝ) * L^p ≤ ((shifts n m H).card:ℝ)*n := by
    have hle := (card_le_card hcover).trans card_biUnion_le
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)) ?_
    rw [Nat.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨_,hj1,hj2,hj3⟩ := mem_filter.mp hj
    have hc : (roots n m j).card = 3 := by
      have h₁ : (0:ℤ) ≠ -(n:ℤ) := by omega
      have h₂ : (0:ℤ) ≠ (↑(2*m : ℕ):ℤ)*j-n := by omega
      have h₃ : -(n:ℤ) ≠ (↑(2*m : ℕ):ℤ)*j-n := by omega
      unfold roots
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
        card_insert_of_notMem (by simp only [mem_singleton]; tauto), card_singleton]
    have hu := hr (roots n m j) (by omega) (by omega) (by
      intro a ha'
      simp only [roots, mem_insert, mem_singleton] at ha'
      rw [abs_le]
      omega)
    rw [hc, Nat.cast_ofNat] at hu
    exact hu
  have hcount : ((shifts n m H).card:ℝ) ≤ 19*√L := by
    have hle := card_filter_le (Icc (-(H:ℤ)) (H:ℤ)) (fun j => (↑(2*m : ℕ):ℤ)*j ≠ 0 ∧
      -(n:ℤ) ≤ (↑(2*m : ℕ):ℤ)*j ∧ (↑(2*m : ℕ):ℤ)*j < n)
    rw [Int.card_Icc] at hle
    have hnat : (shifts n m H).card ≤ 2*H+1 := by unfold shifts; omega
    have hs : 1 ≤ √L := by simpa using sqrt_le_sqrt hl
    have hc : (H:ℝ) < 8*√L+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [show ((shifts n m H).card:ℝ) ≤ 2*H+1 by exact_mod_cast hnat]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hL p)
  refine hsum.trans ((mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg n)).trans ?_)
  change 19 * √L * n ≤ ε * ((n:ℝ)/L^2) * L^p
  have hpow : L^p = L^(p-5/2) * √L * L^2 := by
    rw [sqrt_eq_rpow, ← rpow_add hL, ← rpow_natCast, ← rpow_add hL]
    push_cast
    ring_nf
  rw [hpow]
  have he' := (div_le_iff₀ he).mp ha
  calc
    _ ≤ (L^(p-5/2)*ε) * √L * n := by gcongr
    _ = _ := by field_simp

end RoughH
