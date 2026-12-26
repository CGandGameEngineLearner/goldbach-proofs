import Conjectures.TriangleLogSaving.Is2.Z02Pulse
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z11Fourier

section PartZone
noncomputable section
namespace Extend
open Shape Quarter Finset
open scoped Classical

variable {K j p : ℕ}
def zone (K j : ℕ) := Icc ⌈Real.exp (ledge K j)⌉₊ ⌊Real.exp (ceilL K j)⌋₊
def yard (K j : ℕ) := (zone K j).filter Nat.Prime
lemma in_zone : p ∈ zone K j ↔ Real.exp (ledge K j) ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (ceilL K j) := by
  rw [zone,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (Real.exp_pos _).le]
lemma zone_pos (hp : p ∈ zone K j) : 0 < p := by
  exact_mod_cast (Real.exp_pos _).trans_le (in_zone.mp hp).1
lemma zone_log (hp : p ∈ zone K j) :
    ledge K j ≤ Real.log p ∧ Real.log p ≤ ceilL K j := by
  have h : (0:ℝ) < p := by exact_mod_cast zone_pos hp
  rw [Real.le_log_iff_exp_le h,Real.log_le_iff_le_exp h];exact in_zone.mp hp
lemma in_yard : p ∈ yard K j ↔ p ∈ zone K j ∧ p.Prime := mem_filter
lemma zone_of_log (hp : 0 < p) (h : Real.log p ∈ Set.Icc (ledge K j) (ceilL K j)) :
    p ∈ zone K j := by
  have hv : (0:ℝ) < p := by exact_mod_cast hp
  rw [in_zone,←Real.le_log_iff_exp_le hv,←Real.log_le_iff_le_exp hv];exact h
lemma grade_bound (K j : ℕ) :
    ((zone K j).card:ℝ) ≤ Real.exp (ceilL K j) := by
  have h : zone K j ⊆ Icc 1 ⌊Real.exp (ceilL K j)⌋₊ :=
    fun _ hp => mem_Icc.mpr ⟨zone_pos hp,(mem_Icc.mp hp).2⟩
  exact (Nat.cast_le.mpr (card_le_card h)).trans (by rw [Nat.card_Icc,Nat.add_sub_cancel];exact Nat.floor_le (Real.exp_pos _).le)
lemma yard_bound (K j : ℕ) :
    ((yard K j).card:ℝ) ≤ Real.exp (ceilL K j) :=
  (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (grade_bound ..)

namespace Strong
variable (h : Strong K)
include h
lemma narrow (j : ℕ) : (j:ℝ) ≤ dust*ledge K j := by
  rw [ledge,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (by unfold dust;linarith [h.vast])
lemma ceil_small (j : ℕ) : ceilL K j ≤ (1+dust)*ledge K j := by
  rw [ceil_decomp];linarith [h.narrow j]
lemma small (hj : 1 ≤ j) {a : ℝ} (ha : a ≤ 200*ledge K j) :
    a ≤ Real.exp (chip/2 * ledge K j) := by
  have hu : 0 ≤ chip/2 * ledge K j := mul_nonneg (by linarith [chip_pos]) (h.large _)
  apply ha.trans
  apply le_trans _ (Real.pow_div_factorial_le_exp _ hu 2)
  norm_num [Nat.factorial,chip]
  nlinarith only [mul_le_mul_of_nonneg_right (h.long hj) (h.large j)]
lemma baseQ_max (hj : 1 ≤ j) (hp : p ∈ zone K j) :
    baseQ K j p ≤ Real.exp (limitQ*ledge K j) := by
  have hh := h.layer_smooth hj
  have h1 := h.small hj ((zone_log hp).2.trans ((h.ceil_small _).trans
    (mul_le_mul_of_nonneg_right (by norm_num [dust]) (h.large _))))
  have hg := h.toScale.qabsorbs hj h.pay
  have hn := Real.exp_pos (ledge K j)
  unfold baseQ pwgt
  apply (mul_le_mul ((div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hn (in_zone.mp hp).1).trans
    (div_le_div_of_nonneg_right h1 hn.le))
    ((le_abs_self _).trans ((hh.density_bound _).trans
      (mul_le_mul_of_nonneg_left hg (amp_pos _ _).le))) (layer_nn _ hj _) (by positivity)).trans
  rw [amp,←Real.exp_sub,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,limitQ]
  unfold dust chip;linarith [h.large j]
lemma outside (hj : 1 ≤ j) (hp : 0 < p) (hn : p ∉ zone K j) : baseQ K j p = 0 := by
  have hf := h.layer_smooth hj
  rw [baseQ,hf.supp.density_out hf.int (mt (zone_of_log hp) hn),mul_zero]
end Strong
end Extend
end
end PartZone

section PartTable
noncomputable section
namespace Extend
open Shape Quarter Finset
open scoped Classical
variable {K M : ℕ}

abbrev Site (K M : ℕ) := (i : Fin M) × ↥(yard K (i.val+1))
def table (h : Strong K) (M : ℕ) : ArrayP K where
  key := Site K M
  p := fun i => i.2.val
  d := fun i => i.1.val+1
  prime := fun i => (in_yard.mp i.2.prop).2
  pos := fun i => Nat.succ_pos _
  unique := by
    rintro ⟨i,p⟩ ⟨j,q⟩ hp hd
    have he : i = j := Fin.ext (Nat.succ.inj hd)
    subst j
    rw [show p = q from Subtype.ext hp]
  q := fun i => baseQ K (i.1.val+1) i.2.val
  scale := h
  window := fun i => zone_log (in_yard.mp i.2.prop).1
  rate := fun i => ⟨baseQ_nn K (Nat.succ_pos _) _,h.baseQ_max (Nat.succ_pos _) (in_yard.mp i.2.prop).1⟩

namespace ArrayP
variable (a : ArrayP K)
def Exact (M : ℕ) :=
  (∀ i, a.d i ≤ M) ∧ ∀ j, 1 ≤ j → j ≤ M → ∀ p ∈ yard K j, ∃ i, a.d i = j ∧ a.p i = p
def Priced := ∀ i, a.q i = baseQ K (a.d i) (a.p i)
end ArrayP
lemma table_exact (h : Strong K) (M : ℕ) : (table h M).Exact M := by
  refine ⟨fun i => i.1.isLt,?_⟩
  rintro (_|j) hj hm p hp
  · omega
  exact ⟨⟨⟨j,hm⟩,⟨p,hp⟩⟩,rfl,rfl⟩
lemma table_priced (h : Strong K) (M : ℕ) : (table h M).Priced := fun _ => rfl
end Extend
end
end PartTable

section PartPivVD
noncomputable section
namespace Extend.Piv
open Endpoint Finset
open LegendreFloor.Bilinear
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_neg eK_sub)
private lemma sixth {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 6 : ℝ)) ^ 6 = x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

private lemma vdmain {V c B : ℝ}
    (hB : 2 ≤ B) (hV : 0 < V) (hcl : V * B^1800 ≤ c) (hcu : c * B^1800 ≤ V^4) :
    V * (c / V^4) ^ (1 / 6 : ℝ) + V ^ (1 / 2 : ℝ) * (c / V^4) ^ (-(1 / 6 : ℝ)) ≤
      2 * V / B^300 := by
  have hbp : 0 < B := by linarith
  have hcp : 0 < c := lt_of_lt_of_le (by positivity) hcl
  have h1 : (c / V^4) ^ (1 / 6 : ℝ) ≤ 1 / B^300 := by
    apply le_of_pow_le_pow_left₀ (show 6 ≠ (0:ℕ) by decide) (by positivity)
    rw [sixth (by positivity), div_pow, one_pow, ← pow_mul]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hcu)
  have h2 : V ^ (1 / 2 : ℝ) * (c / V^4) ^ (-(1 / 6 : ℝ)) ≤ V / B^300 := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    apply le_of_pow_le_pow_left₀ (show 6 ≠ (0:ℕ) by decide) (by positivity)
    rw [div_pow, div_pow, sixth (by positivity), ← pow_mul,
        show (V ^ (1 / 2 : ℝ)) ^ 6 = V ^ 3 by
          rw [← Real.rpow_mul_natCast hV.le]
          norm_num]
    change V ^ 3 / (c / V^4) ≤ V^6 / B^1800
    field_simp
    exact hcl
  calc
    _ ≤ V * (1 / B^300) + V / B^300 := by gcongr
    _ = _ := by ring

private lemma vdint {B V c : ℝ} {p q : ℤ} (hB : 2 ≤ B)
    (hV : B^2501 ≤ V) (hcl : V * B^1800 ≤ c) (hcu : c * B^1800 ≤ V^4)
    (hpq : p ≤ q) (hp : -(p:ℝ) ≤ V) (hq : V / B^12 ≤ -(q:ℝ)) :
    ‖∑ j ∈ Icc p q, eK (c / (-(j:ℝ)))‖ ≤ vdcC * V / B^248 := by
  have hb : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hc : 0 < c := lt_of_lt_of_le (by positivity) hcl
  have hbv : 2 * B^12 ≤ V := calc
    _ ≤ B * B^12 := by gcongr
    _ = B^13 := by ring
    _ ≤ B^2501 := pow_le_pow_right₀ hb1 (by decide)
    _ ≤ _ := hV
  have hx : 2 ≤ V / B^12 := (le_div_iff₀ (by positivity)).mpr hbv
  have hw : V / B^13 ≤ V / B^12 - 1 := by
    have h : V / B^13 ≤ V / B^12 / 2 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hv.le (by positivity) (by
        rw [pow_succ B 12]; exact mul_le_mul_of_nonneg_left hB (by positivity))
    linarith
  have hsize : ((Icc p q).card : ℝ) ≤ V := by
    have hcard : ((Icc p q).card : ℝ) = (q:ℝ) + 1 - p := by
      exact_mod_cast Int.card_Icc_of_le p q (by omega)
    linarith
  have hband (t : ℝ) (ht : t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1)) :
      V / B^13 ≤ 0 - t ∧ 0 - t ≤ V :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hder (j : ℕ) (_ : j < 1 + 2) (t : ℝ)
      (ht : t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1)) :
      HasDerivAt (inversePhaseDeriv c 0 j) (inversePhaseDeriv c 0 (j+1) t) t :=
    hasDerivAt_inversePhaseDeriv _ _ _ _ (by
      have := (hband t ht).1
      linarith [show 0 < V / B^13 by positivity])
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1)) :
      c / V^4 ≤ inversePhaseDeriv c 0 (1+2) t ∧
        inversePhaseDeriv c 0 (1+2) t ≤ 6 * B^52 * (c / V^4) := by
    obtain ⟨h1,h2⟩ := hband t ht
    have hpos : 0 < 0 - t := lt_of_lt_of_le (by positivity) h1
    change c / V^4 ≤ c * ((3:ℕ).factorial:ℝ) / (0-t)^4 ∧
      c * ((3:ℕ).factorial:ℝ) / (0-t)^4 ≤ _
    rw [show ((3:ℕ).factorial:ℝ) = 6 by norm_num [Nat.factorial]]
    constructor
    · exact (div_le_div_of_nonneg_right (show c ≤ c * 6 by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hpos.le h2 4))
    · calc
        _ ≤ c * 6 / (V / B^13)^4 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) h1 4)
        _ = 6 * B^52 * (c / V^4) := by rw [div_pow, div_div_eq_mul_div]; ring
  have hr := higher_derivative_signed 1 (inversePhaseDeriv c 0) p q hv
    (show 0 < c / V^4 by positivity) (show 1 ≤ 6 * B^52 by
      nlinarith [one_le_pow₀ (n := 52) hb1]) hsize hder hbound
  have hr' : ‖∑ j ∈ Icc p q, eK (c / (-(j:ℝ)))‖ ≤
      higherDerivativeConstant 1 * (6 * B^52) * (V * (c / V^4) ^ (1/6:ℝ) +
        V ^ (1/2:ℝ) * (c / V^4) ^ (-(1 / 6 : ℝ))) := by
    norm_num [inversePhaseDeriv] at hr ⊢
    exact hr
  have hd : 0 ≤ higherDerivativeConstant 1 := by linarith [two_le_higherDerivativeConstant 1]
  exact hr'.trans ((mul_le_mul_of_nonneg_left (vdmain hB hv hcl hcu)
    (by positivity)).trans_eq (by unfold vdcC; field_simp; ring))


lemma vdpos {B V c : ℝ} {s : Finset ℕ} (hB : 2 ≤ B)
    (hV : B^2501 ≤ V) (hcl : V * B^1800 ≤ c) (hcu : c * B^1800 ≤ V^4)
    (hs : Endpoint.Interval s) (hsb : ∀ v ∈ s, V / B^12 ≤ (v:ℝ) ∧ (v:ℝ) ≤ V) :
    ‖∑ v ∈ s, eK (c / (v:ℝ))‖ ≤ vdcC * V / B^248 := by
  have hbp : 0 < B := by linarith
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hconst : 0 < vdcC := by linarith [vdcC_ge]
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h, sum_empty, norm_zero]; positivity
  let m := s.min' h
  let M := s.max' h
  have hm : m ∈ s := min'_mem _ _
  have hM : M ∈ s := max'_mem _ _
  have hmM : m ≤ M := le_max' _ _ hm
  have he : (∑ v ∈ s, eK (c / (v:ℝ))) =
      ∑ j ∈ Icc (-(M:ℤ)) (-(m:ℤ)), eK (c / (-(j:ℝ))) := by
    apply sum_bij (fun (v : ℕ) _ => -(v:ℤ))
    · intro v hv'
      have ha : m ≤ v := min'_le _ _ hv'
      have hb : v ≤ M := le_max' _ _ hv'
      rw [mem_Icc]; omega
    · intros; omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨(-j).toNat, hs _ hm _ hM _ (by omega) (by omega), by omega⟩
    · intros; simp
  rw [he]
  exact vdint hB hV hcl hcu (by omega) (by simpa using (hsb M hM).2)
    (by simpa using (hsb m hm).1)

lemma reciprocal {B V c : ℝ} {s : Finset ℕ} (hB : 2 ≤ B)
    (hV : B^2501 ≤ V) (hcl : V * B^1800 ≤ |c|) (hcu : |c| ≤ V * B^5700)
    (hs : Endpoint.Interval s) (hsb : ∀ v ∈ s, V / B^12 ≤ (v:ℝ) ∧ (v:ℝ) ≤ V) :
    ‖∑ v ∈ s, eK (c / (v:ℝ))‖ ≤ vdcC * V / B^248 := by
  have hbp : 0 < B := by linarith
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hi : |c| * B^1800 ≤ V^4 := calc
    _ ≤ V * B^5700 * B^1800 := by gcongr
    _ = V * B^7500 := by ring
    _ ≤ V * B^7503 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) hv.le
    _ = V * (B^2501)^3 := by ring
    _ ≤ V * V^3 := by gcongr
    _ = _ := by ring
  have h := vdpos hB hV hcl hi hs hsb
  rcases le_total 0 c with hp|hp
  · simpa [abs_of_nonneg hp] using h
  · rwa [abs_of_nonpos hp, show (fun v : ℕ => eK (-c / (v:ℝ))) =
        (fun v : ℕ => (starRingEnd ℂ) (eK (c / (v:ℝ)))) by
          funext v; rw [neg_div, eK_neg], ← map_sum, Complex.norm_conj] at h

end Extend.Piv
end
end PartPivVD

section PartPivF
noncomputable section
namespace Extend.Piv
open Endpoint Finset

structure Frequency (B X : ℝ) : Prop where
  lo : B^9970 ≤ |X|
  hi : |X| ≤ B^10690

variable {B X U V : ℝ} {s : Finset ℕ}
lemma freq_one (w : Window B s) (f : Frequency B X) (hu : 1 ≤ U)
    (hUV : U*V = B^5001) :
    V * B^1800 ≤ |X/U| ∧ |X/U| ≤ V * B^5700 := by
  have hb := w.pos
  have hb1 := w.one
  have hu0 : 0 < U := by linarith
  rw [abs_div, abs_of_pos hu0, le_div_iff₀ hu0, div_le_iff₀ hu0]
  constructor
  · calc
      _ = U * V * B^1800 := by ring
      _ = B^6801 := by rw [hUV]; ring
      _ ≤ B^9970 := pow_le_pow_right₀ hb1 (by decide)
      _ ≤ _ := f.lo
  · calc
      _ ≤ B^10690 := f.hi
      _ ≤ B^10701 := pow_le_pow_right₀ hb1 (by decide)
      _ = U * V * B^5700 := by rw [hUV]; ring
      _ = _ := by ring

lemma freq_diff {u z : ℕ} (w : Window B s) (f : Frequency B X)
    (hu0 : 0 < U) (hu1 : U ≤ B^2500) (hUV : U*V = B^5001)
    (hu : U ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ U*B)
    (hz : U ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ U*B) (hne : u ≠ z) :
    V * B^1800 ≤ |X/u - X/z| ∧ |X/u - X/z| ≤ V * B^5700 := by
  have hb := w.pos
  have hb1 := w.one
  have hup := hu0.trans_le hu
  have hzp := hu0.trans_le hz
  have hv : 0 < V := pos_of_mul_pos_right (by rw [hUV]; positivity) hu0.le
  have hdiff : 1 ≤ |(z:ℝ) - u| := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · have : (u:ℝ) + 1 ≤ z := by exact_mod_cast hl
      linarith [le_abs_self ((z:ℝ) - u)]
    · have : (z:ℝ) + 1 ≤ u := by exact_mod_cast hl
      linarith [neg_le_abs ((z:ℝ) - u)]
  have hmax : |(z:ℝ)-u| ≤ U*B := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show X / u - X / z = X * ((z:ℝ)-u) / ((u:ℝ)*z) by field_simp, abs_div,
    abs_mul, abs_of_pos (mul_pos hup hzp), le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ V*B^1800*(U*B*(U*B)) := by gcongr
      _ = U*V*U*B^1802 := by ring
      _ ≤ B^5001*B^2500*B^1802 := by rw [hUV]; gcongr
      _ = B^9303 := by ring
      _ ≤ B^9970 := pow_le_pow_right₀ hb1 (by decide)
      _ ≤ _ := f.lo.trans (le_mul_of_one_le_right (abs_nonneg _) hdiff)
  · calc
      _ ≤ B^10690 * (U*B) := by gcongr; exact f.hi
      _ = B^10691 * U := by ring
      _ ≤ B^10701 * U := by gcongr;decide
      _ = (U*V) * B^5700 * U := by rw [hUV]; ring
      _ = V * B^5700 * (U*U) := by ring
      _ ≤ _ := by gcongr
set_option maxHeartbeats 800000 in
lemma cauchy_scale {B U V m n C : ℝ} (hB : 2 ≤ B) (hC : 1 ≤ C)
    (hU : B^500 ≤ U) (hUV : U * V = B^5001) (hn0 : 0 ≤ n) (hm0 : 0 ≤ m)
    (hn : n ≤ U * B) (hm : m ≤ V) :
    m * (C*B)^2 * (n * (C*B)^2 * (m + n*(vdcC*V/B^248))) ≤
      (2 * vdcC * C^2 * B^4900)^2 := by
  have hbp : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hv : 0 ≤ V := le_trans hm0 hm
  have hd := vdcC_ge
  have hdp : 0 < vdcC := by linarith
  have hu' : 1 ≤ U * B * vdcC / B^248 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ B^500 * 1 * 1 := by simp [pow_le_pow_right₀ hb1 (show 248 ≤ 500 by decide)]
      _ ≤ _ := by gcongr
  have hsum : m + n * (vdcC*V/B^248) ≤ 2 * (U*B*(vdcC*V/B^248)) := by
    have hm' : m ≤ U * B * (vdcC * V / B^248) := by
      apply hm.trans
      calc
        V = 1 * V := by ring
        _ ≤ (U * B * vdcC / B^248)* V := mul_le_mul_of_nonneg_right hu' hv
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ vdcC*V/B^248 by positivity)]
  calc
    _ ≤ V * (C*B)^2 * (U * B * (C*B)^2 * (2 * (U*B*(vdcC*V/B^248)))) := by gcongr
    _ = 2 * vdcC * C^4 * B^6 * (U*V)^2 / B^248 := by ring
    _ = 2 * vdcC * C^4 * B^9760 := by rw [hUV]; field_simp
    _ ≤ 2 * vdcC * C^4 * B^9800 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hb1 (show 9760 ≤ 9800 by decide)) (by positivity)
    _ ≤ (2 * vdcC * C^2 * B^4900)^2 := by
      have h := mul_le_mul_of_nonneg_right (show 2*vdcC ≤ 4*vdcC^2 by nlinarith)
        (show 0 ≤ C^4 * B^9800 by positivity)
      convert h using 1 <;> ring

end Extend.Piv
end
end PartPivF
