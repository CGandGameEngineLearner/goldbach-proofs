import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Bounds
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Smooth
-- SPDX-License-Identifier: Apache-2.0

/-! ### Rear -/

/-! Completion after inverting the fraction. The discrete Abel step and the
    phase estimates are adapted from the ABL LongLens, LongApply and
    LongTranspose modules in gb_gwx_bfi_kloosterman_acct1. -/
namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma discrete_abel {P H : ℕ → ℂ} (hc : 0 < C)
    (hb : 0 ≤ B) (ht : 0 ≤ T) (hu : (U:ℝ) ≤ 2 * C)
    (hp : ∀ l ≤ U, ‖∑ i ∈ range l, P i‖ ≤ T)
    (hf : ∀ i, ‖H i‖ ≤ 1) (hv : ∀ i, ‖H (i+1) - H i‖ ≤ B / C) :
    ‖∑ i ∈ range U, H i * P i‖ ≤ (1 + 2 * B) * T := by
  have hf' := sum_range_by_parts H P U
  simp only [smul_eq_mul] at hf'
  rw [hf',add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hf _) (hp U le_rfl) (norm_nonneg _) zero_le_one
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range (U-1), B/C * T := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul (hv _) (hp (i+1) (by have := mem_range.mp hi; omega))
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range]
        have hh : ((U-1:ℕ):ℝ) ≤ 2*C := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hu
        refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ B/C*T)).trans_eq ?_
        field_simp

def lens (C Y : ℝ) (c : ℕ) := eC (Y / max C (c:ℝ))

lemma lens_step (hc : 0 < C) (Y : ℝ) (i : ℕ) :
    ‖lens C Y (i+1) - lens C Y i‖ ≤ 8 * (|Y| / C) / C := by
  let A := max C (i:ℝ)
  let L := max C (↑(i+1):ℝ)
  have ha : C ≤ A := le_max_left _ _
  have hl : C ≤ L := le_max_left _ _
  have hp := hc.trans_le ha
  have hq := hc.trans_le hl
  have hu : A ≤ L := max_le_max le_rfl (by simp)
  have hv : L ≤ A + 1 := by
    unfold L A
    push_cast
    exact max_le (by linarith [le_max_left C (i:ℝ)])
      (by linarith [le_max_right C (i:ℝ)])
  refine (norm_eC_sub_le ..).trans ?_
  rw [show Y/L - Y/A = Y*(A-L)/(A*L) by field_simp,
    abs_div,abs_mul,abs_of_nonpos (by linarith : A-L ≤ 0), abs_of_pos (by positivity : 0 < A*L)]
  calc
    _ ≤ 8 * (|Y| * 1/(C*C)) := by
      have hpi : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      have hl : -(A-L) ≤ 1 := by linarith
      have hn : 0 ≤ -(A-L) := by linarith
      gcongr
    _ = _ := by ring_nf


def backLine (m k u s : ℕ) (A : ℤ) (C Y : ℝ) (G : ℝ → ℂ) :=
  ∑ c ∈ residue k u C, if (s*c).Coprime m then
    G c * (lens (C/4) Y c * osc A m s c) else 0

theorem back_weight (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k.Coprime m) (hc : 0 < C)
    {G : ℝ → ℂ} {B₀ B₁ : ℝ} (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (hf : Differentiable ℝ G) (hb : ∀ x, ‖G x‖ ≤ B₀) (hv : ∀ x, ‖deriv G x‖ ≤ B₁ / C)
    (u s : ℕ) (A : ℤ) (Y : ℝ) :
    ‖backLine m k u s A C Y G‖ ≤
    (B₀ + 2 * B₁) * ((1 + 2*(128*(|Y|/C))) *
       basic m A (2*C)) := by
  have ht := basic_nonneg hm A (by positivity : 0 ≤ 2*C)
  by_cases hh : s.Coprime m
  · let P (i : ℕ) := if (i+1) % k = u % k ∧ Nat.Coprime (i+1) m then osc A m s (i+1) else 0
    let H (i : ℕ) := lens (C/4) Y (i+1)
    have hu := Nat.floor_le (show (0:ℝ) ≤ 2*C by positivity)
    have hp : ∀ l ≤ ⌊2*C⌋₊, ‖∑ i ∈ range l, H i * P i‖ ≤
       (1 + 2*(128*(|Y|/C))) *
       basic m A (2*C) := by
      intro l hu'
      have hl' := (Nat.cast_le.mpr hu').trans hu
      refine discrete_abel hc (by positivity) (by positivity) hl' ?_ ?_ ?_
      · intro j hj
        unfold P
        rw [shift_filter m k u (osc A m s)]
        exact unweighted hm hk hkm hh ((Nat.cast_le.mpr hj).trans hl') u A
      · intro i
        exact (norm_eC _).le
      · intro i
        refine (lens_step (show 0 < C/4 by positivity) Y (i+1)).trans_eq ?_
        ring_nf
    refine le_trans (le_of_eq (congrArg norm ?_)) (abel hc h₁ (by positivity) hu hp hf hb hv)
    simp only [H,P,mul_ite,mul_zero]
    rw [shift_filter m k u (fun c => G c * (lens (C/4) Y c * osc A m s c))]
    simp only [backLine,residue,layer,sum_filter,Nat.coprime_mul_iff_left,ite_and,ite_eq_left hh]
  · simp only [backLine,Nat.coprime_mul_iff_left,hh,false_and,ite_false,sum_const_zero,norm_zero]
    positivity


lemma coprime_residue (hh : u.Coprime k) (hc : c ∈ residue k u C) : c.Coprime k :=
  show c.gcd k = 1 from (show c ≡ u [MOD k] from (mem_filter.mp hc).2).gcd_eq.trans hh

def angle (a : ℤ) (n r s d : ℕ) := ((a*n:ℤ):ℝ) / ((↑(r*d):ℝ)*s)

def rear (C : ℝ) (a : ℤ) (k u n r s d : ℕ) (g : Weight) :=
  backLine (r*d) k u s (-(a*n)) C (angle a n r s d) (fun c => g c d n r s)

lemma turn_kernel (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : u.Coprime k)
    (hbox : OnBox C D N R S g) (a : ℤ) (n v : ℕ) :
    kernel C D a k u v g n r s =
      if k.Coprime s then ∑ d ∈ active k v D, rear C a k u n r s d g else 0 := by
  unfold kernel lineSum
  rw [sum_comm]
  rw [←sum_subset (show active k v D ⊆ residue k v D from filter_subset _ _)
    (f:=fun d => ∑ c ∈ residue k u C, if Nat.Coprime (k*r*d) (s*c)
      then g c d n r s * osc (a*n) (s*c) r d else 0) (by
    intro d hd hx
    have hd' : (d:ℝ) ≤ D/4 := le_of_not_gt (fun h => hx (mem_filter.mpr ⟨hd,h⟩))
    simp only [hbox _ d n r s (.inr (.inr (.inl hd'))),zero_mul,ite_self,sum_const_zero])]
  split_ifs with hh
  · refine sum_congr rfl fun d hd => sum_congr rfl fun c hc => ?_
    have hc' := (coprime_residue hu hc).symm
    have he : Nat.Coprime (k*r*d) (s*c) ↔ (s*c).Coprime (r*d) := by
      rw [mul_assoc,Nat.coprime_mul_iff_left]
      exact (and_iff_right (Nat.coprime_mul_iff_right.mpr ⟨hh,hc'⟩)).trans Nat.coprime_comm
    rw [if_congr he rfl rfl]
    split_ifs with he
    · by_cases he' : (c:ℝ) ≤ C/4
      · simp only [hbox c d n r s (.inl he'),zero_mul]
      have h1 := Nat.mul_pos hr (mem_Icc.mp (active_sub k v D hd)).1
      have h2 := Nat.mul_pos hs (mem_Icc.mp (mem_filter.mp hc).1).1
      rw [osc,eC_reciprocity_two _ h1 h2 he.symm, lens,max_eq_right (not_le.mp he').le,
        angle,osc]
      push_cast
      ring_nf
    · rfl
  · refine sum_eq_zero fun d _ => sum_eq_zero fun c _ => ite_eq_right (fun h => ?_)
    exact hh ((Nat.coprime_mul_iff_right.mp
      (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp h).1).1).1)


lemma angle_upper (e : Params C D N R S a k) (hn : n ∈ small N)
    (hr : r ∈ band R) (hs : s ∈ band S) (hd : d ∈ active k v D) :
    1 + 2*(128*(|angle a n r s d|/C)) ≤ 256 * turn C D N R S a := by
  obtain ⟨hc,hD,hN,hR,hS,_⟩ := e.basic
  have hu := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hN.le)
  have hh := (sc_range hD hR hr hd).1
  have hj := (band_range hS hs).1.le
  have ht : |angle a n r s d|/C ≤ a.natAbs*N/(C*D*R*S/144) := by
    rw [angle,abs_div,abs_of_nonneg (by positivity : 0 ≤ (↑(r*d):ℝ)*s),
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,Int.natAbs_mul,Int.natAbs_natCast,
      Nat.cast_mul,div_div]
    refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
    rw [show C*D*R*S/144 = (R*D/12)*(S/3)*C/4 by ring]
    apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
    gcongr
  unfold turn
  linarith only [ht]

end
end WattEnergy

/-! ### Transpose -/

/-! Using one derivative in the modulus variable. -/
noncomputable section
namespace WattEnergy
open Finset
open scoped Classical

variable {a : ℤ} {n r s d : ℕ} {C D N R S T : ℝ} {W : ℕ → ℝ} {g : Weight}

def CRegular (C : ℝ) (W : ℕ → ℝ) (g : Weight) : Prop :=
  ∀ d n r s : ℝ, Differentiable ℝ (fun c => g c d n r s) ∧
    (∀ c, ‖g c d n r s‖ ≤ W 0) ∧
    ∀ c, ‖deriv (fun c => g c d n r s) c‖ ≤ W 1 / C

lemma turn_pos (e : Params C D N R S a 1) : 0 < turn C D N R S a := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold turn
  positivity

lemma rear_one (e : Params C D N R S a 1) (hn : n ∈ small N)
    (hr : r ∈ band R) (hs : s ∈ band S) (hd : d ∈ active 1 0 D)
    (hg : CRegular C W g) (hw : ∀ j, 0 < W j) :
    ‖rear C a 1 0 n r s d g‖ ≤
      lineCost W * (256 * turn C D N R S a) * basic (r*d) (-(a*n)) (2*C) := by
  have hp := (mem_Icc.mp (band_sub R hr)).1
  have hd₀ := (mem_Icc.mp (active_sub 1 0 D hd)).1
  obtain ⟨hf,hb,hv⟩ := hg d n r s
  have hc := e.basic.1
  have hq := back_weight (Nat.mul_pos hp hd₀) e.hk (Nat.coprime_one_left _) hc
    (hw 0).le (hw 1).le hf hb hv 0 s (-(a*n)) (angle a n r s d)
  have hv₀ := basic_nonneg (Nat.mul_pos hp hd₀) (-(a*n)) (by positivity : 0 ≤ 2*C)
  rw [mul_assoc (lineCost W)]
  exact hq.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (angle_upper e hn hr hs hd) hv₀) (lineCost_pos hw).le)

lemma turned_scale (e : Params C D N R S a 1) : 4 * (R*D) ≤ 4*scale C D N R S a 1 := by
  have e' : Params D C N S R a 1 := ⟨e.hd,e.hc,e.hn,e.hs,e.hr,e.ha,e.hk⟩
  refine e'.scale_lower.2.1.trans_eq ?_
  unfold scale
  ring

lemma rear_kernel (e : Params C D N R S a 1)
    (ht : Allowance (4*scale C D N R S a 1) T)
    (hn : n ∈ small N) (hr : r ∈ band R) (hs : s ∈ band S)
    (hg : CRegular C W g) (hb : OnBox C D N R S g) (hw : ∀ j, 0 < W j) :
    ‖kernel C D a 1 0 0 g n r s‖ ≤
      (lineCost W * (256 * turn C D N R S a) * (48*T^3)) * cost D C R (a*n:ℤ).natAbs r := by
  have hpr := (mem_Icc.mp (band_sub R hr)).1
  have hps := (mem_Icc.mp (band_sub S hs)).1
  obtain ⟨hc,hd,_,hR,_⟩ := e.basic
  obtain ⟨ha,hA⟩ := e.numerator hn
  have hl := lineCost_pos hw
  have ht' := turn_pos e
  have hq := basic_sum_le ht hd hR hc (neg_ne_zero.mpr ha)
    (by rw [Int.natAbs_neg]; exact hA) (turned_scale e) hr 1 0
  rw [Int.natAbs_neg] at hq
  rw [turn_kernel hpr hps (Nat.coprime_one_right _) hb,ite_eq_left (Nat.coprime_one_left _),
    mul_assoc _ (48*T^3)]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity)))
  rw [mul_sum]
  exact sum_le_sum fun _ h => rear_one e hn hr hs h hg hw

lemma rear_sq_sum (e : Params C D N R S a 1)
    (ht : Allowance (4*scale C D N R S a 1) T)
    (hg : CRegular C W g) (hb : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hn : n ∈ small N) (hs : s ∈ band S) :
    ∑ r ∈ band R, ‖kernel C D a 1 0 0 g n r s‖^2 ≤
      (lineCost W * (256 * turn C D N R S a) * (48*T^3))^2 * (8*T*(C^2+D^3*R^2)) := by
  obtain ⟨hc,hd,_,hR,_⟩ := e.basic
  obtain ⟨ha,hA⟩ := e.numerator hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cost_sq_sum ht hd hR hc (Int.natAbs_pos.mpr ha) hA) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun r h => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (rear_kernel e ht hn h hs hg hb hw) 2

theorem rear_energy (e : Params C D N R S a 1)
    (ht : Allowance (4*scale C D N R S a 1) T)
    (hg : CRegular C W g) (hb : OnBox C D N R S g) (hw : ∀ j, 0 < W j) :
    energy N R S (kernel C D a 1 0 0 g) ≤
      (192 * lineCost W * T^4)^2 *
      ((256 * turn C D N R S a)^2 * expense D C N S R) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht0 := ht.pos
  have h := range_card hn.le (Subset.rfl : small N ⊆ Icc 1 ⌊N⌋₊)
  have h' := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  have hp : 0 ≤ (lineCost W * (256 * turn C D N R S a) * (48*T^3))^2 *
      (8*T*(C^2+D^3*R^2)) := by positivity
  refine (upper_sum h (mul_nonneg (by positivity : 0 ≤ 2*S) hp) ?_).trans ?_
  · intro n hnn
    rw [sum_comm]
    exact upper_sum h' hp fun _ hs' => rear_sq_sum e ht hg hb hw hnn hs'
  · unfold expense
    refine (le_mul_of_one_le_right (by positivity) ht.one).trans_eq ?_
    ring

end WattEnergy

namespace WattSum.Box
open WattEnergy
variable {B : ℕ → ℝ} {T : ℝ} (p : Box)

lemma smooth_c (a : Data B) (hB : ∀ j, 0 < B j) :
    CRegular p.cLen (ctrl B) (p.testFn a) := by
  intro d n r s
  obtain ⟨hd,hb⟩ := a.DZ ⌊r⌋₊ ⌊s⌋₊ (n/p.N) (d/p.D)
  obtain ⟨hd',hb'⟩ := rescale p.cp hd hb
  refine ⟨hd',fun c => (a.bound_test ..).trans ?_,fun c => (hb' c).trans ?_⟩
  · unfold ctrl; linarith [hB 0]
  · unfold ctrl cLen
    have := p.cp
    field_simp
    linarith [hB 1]

def reciprocal := (256 * turn p.cLen p.dLen p.nLen p.R p.S 1)^2 *
    expense p.dLen p.cLen p.nLen p.S p.R

theorem reciprocal_bound (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.inner a) ≤ (loss B T)^2 * p.reciprocal := by
  rw [p.inner_eq,reciprocal]
  have ht' := rear_energy (p.param a) (p.adm a ht) (p.smooth_c a hB) (p.support a) (ctrl_pos hB)
  simpa only [turn,a.abs,Int.natAbs_one,loss] using ht'

end WattSum.Box
end

/-! ### Tight -/

/-! In the range left by the forward estimates the reciprocal phase
    has uniformly bounded variation. -/

noncomputable section
namespace WattSum
open WattEnergy
namespace Box

variable {p : Box}

lemma Hard.short_n (h : p.Hard) : p.N < p.D^2*p.R := p.N_le_length.trans_lt h.long_D

lemma Hard.small_turn (h : p.Hard) : p.N ≤ p.C*p.D*p.R*p.S := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ (p.C^2*p.S)*(p.D^2*p.R) := by
      rw [sq]
      exact mul_le_mul h.2.1.le h.short_n.le h₅.le (by positivity)
    _ ≤ (p.C^2*p.S)*(p.D^2*p.R)*(p.R*p.S) := le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le p.hr p.hs)
    _ = _ := by ring

lemma Hard.turn_bound (h : p.Hard) :
    turn p.cLen p.dLen p.nLen p.R p.S 1 ≤ 193 := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  rw [p.turn_le]
  apply le_trans (b:=1+192)
  · apply add_le_add_right
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left h.small_turn (by norm_num))
  · norm_num

lemma reciprocal_main (p : Box) : p.N*p.S*p.C^2 ≤ p.budget := by
  refine le_trans ?_ p.baseline_le
  unfold width
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  linarith only [show 0 ≤ p.N*p.C*p.S*p.D*p.R by positivity]

def turnK : ℝ := (256 * 193 : ℝ)^2 * 17

lemma turnK_pos : 0 < turnK := by unfold turnK; norm_num

lemma reciprocal_cost (h : p.Hard) (h' : p.N*p.S*p.D^3*p.R^2 ≤ p.budget) :
    p.reciprocal ≤ turnK * p.budget := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  have h₆ : 0 < p.cLen := by unfold cLen; positivity
  have h₇ : 0 < p.dLen := by unfold dLen; positivity
  have h₈ : 0 < p.nLen := by rw [nLen_eq]; positivity
  have h₉ : 0 < turn p.cLen p.dLen p.nLen p.R p.S 1 := by unfold turn; positivity
  rw [reciprocal,expense,turnK,mul_assoc _ 17]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr
    exact h.turn_bound
  · rw [cLen,dLen,nLen_eq]
    linarith only [p.reciprocal_main,h',p.budget_pos]

def Tight (p : Box) : Prop := p.Hard ∧ p.budget < p.N*p.S*p.D^3*p.R^2

lemma Tight.short_C (h : p.Tight) : p.C^2 < p.D^3*p.R^2 := by
  apply lt_of_mul_lt_mul_left _ (mul_nonneg p.np.le p.sp.le)
  linarith only [p.reciprocal_main.trans_lt h.2]

lemma Tight.long_D (h : p.Tight) :
    p.length * (p.C+p.D*p.R) * p.C < p.N*p.D^3*p.R^2 := by
  apply lt_of_mul_lt_mul_right _ p.sp.le
  have := p.off_le.trans_lt h.2
  unfold width at this
  linarith only [this]

end Box

theorem reciprocal_estimate :
    Estimate (fun p => p.Hard ∧ p.N*p.S*p.D^3*p.R^2 ≤ p.budget) :=
  from_energy Box.turnK_pos fun p hp _ hb a _ ht =>
    (p.reciprocal_bound a hb ht).trans
      (mul_le_mul_of_nonneg_left (Box.reciprocal_cost hp.1 hp.2) (sq_nonneg _))

theorem complementary : Estimate (fun p => ¬p.Tight) := by
  refine (unrestricted_easy.union reciprocal_estimate).weaken ?_
  intro p hp
  by_cases h : p.Hard
  · exact .inr ⟨h,le_of_not_gt fun hh => hp ⟨h,hh⟩⟩
  · exact .inl h

theorem tight_iff : Issued ↔ Estimate Box.Tight := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),
    fun h => (h.union complementary).weaken (fun p _ => Classical.em p.Tight)⟩

end WattSum
end

/-! ### Poisson -/

/-! Exact Poisson summation with the real lengths and the floor cutoff.
    The grouping by units follows Bfi1986, BfiS1Prep.s1_b_poisson_kloosterman.
    The lattice summation theorem is MaynardPascadi.Smooth.poisson_kloosterman_shifted. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical SchwartzMap ContDiff FourierTransform

variable {B : ℕ → ℝ} {D : ℝ} {m r d : ℕ}

namespace Data
variable (a : Data B) (r s : ℕ) (x z : ℝ)

lemma d_supp (y : ℝ) (hy : y ∉ Set.Icc (1/2:ℝ) (5/2)) : a.test r s x y z = 0 := by
  apply a.ht
  by_cases h : y < 1/2
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (lt_of_not_ge (fun h' => hy ⟨le_of_not_gt h,h'⟩)))))

lemma d_compact : HasCompactSupport (fun y => a.test r s x y z) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(1/2:ℝ)) (b:=(5/2:ℝ)))
    (fun y hy => by_contra fun h => hy (a.d_supp r s x z y h))

lemma d_smooth : ContDiff ℝ ∞ (fun y => a.test r s x y z) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  simpa using a.mixedBound.2.1 r s j 0 x z

def slice : 𝓢(ℝ,ℂ) := (a.d_compact r s x z).toSchwartzMap (a.d_smooth r s x z)

lemma slice_apply (y : ℝ) : a.slice r s x z y = a.test r s x y z := rfl

end Data

lemma osc_char [NeZero m] (h : (r*d).Coprime m) (u : ℤ) :
    osc u m r d = ZMod.stdAddChar ((u : ZMod m) * (↑(ZMod.unitOfCoprime (r*d) h)⁻¹ : ZMod m)) := by
  unfold osc BettinChandee.invVal
  change crossCuspExp _ = _
  rw [←stdAddChar_intCast_eq_e,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    ←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]

def strip (D : ℝ) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) :=
  ∑ d ∈ (Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => Nat.Coprime (r*d) m),
    f (d/D) * osc u m r d

def harmonic (D : ℝ) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :=
  if h : r.Coprime m ∧ m ≠ 0 then
    letI : NeZero m := ⟨h.2⟩
    ((D/(m:ℝ):ℝ):ℂ) * (𝓕 (f : ℝ → ℂ) ((j:ℝ)*D/m) *
      kloostermanSum m (j:ZMod m) ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod m) * u))
  else 0

lemma harmonic_of_coprime [NeZero m] (hr : r.Coprime m) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :
    harmonic D m r u f j =
    ((D/(m:ℝ):ℝ):ℂ) * (𝓕 (f : ℝ → ℂ) ((j:ℝ)*D/m) *
      kloostermanSum m (j:ZMod m) ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * u)) :=
  dite_eq_left ⟨hr,NeZero.ne _⟩

lemma strip_group [NeZero m] (hr : r.Coprime m) (u : ℤ) (f : 𝓢(ℝ,ℂ)) :
    strip D m r u f =
      ∑ x : (ZMod m)ˣ, ZMod.stdAddChar
        ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * (u:ZMod m) * (↑x⁻¹ : ZMod m)) *
        (∑ d ∈ (Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => (d : ZMod m) = ((1:ℕ) : ZMod m) * (x : ZMod m)),
          f ((d:ℝ)/D)) := by
  simp only [strip,Nat.coprime_mul_iff_left,and_iff_right hr]
  rw [←sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod m)ˣ))
    (g := fun d => if h : d.Coprime m then ZMod.unitOfCoprime d h else 1)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  have he : ((Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => d.Coprime m)).filter
        (fun d => (if h : d.Coprime m then ZMod.unitOfCoprime d h else 1) = x) =
      (Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => (d : ZMod m) = ((1:ℕ) : ZMod m) * (x : ZMod m)) := by
    ext d
    simp only [mem_filter,Nat.cast_one,one_mul]
    constructor
    · rintro ⟨⟨hi,hd⟩,hu⟩
      rw [dite_eq_left hd] at hu
      exact ⟨hi,by rw [←hu,ZMod.coe_unitOfCoprime]⟩
    · rintro ⟨hi,hx⟩
      have hd := (ZMod.isUnit_iff_coprime d m).mp (hx ▸ x.isUnit)
      refine ⟨⟨hi,hd⟩,?_⟩
      rw [dite_eq_left hd]
      exact Units.ext hx
  rw [he]
  refine sum_congr rfl fun d hd => ?_
  have hx : (d:ZMod m) = (x:ZMod m) := by simpa using (mem_filter.mp hd).2
  have hrd := hr.mul_left ((ZMod.isUnit_iff_coprime d m).mp (hx ▸ x.isUnit))
  have hu : ZMod.unitOfCoprime (r*d) hrd = ZMod.unitOfCoprime r hr * x := by
    ext; simp [ZMod.coe_unitOfCoprime,hx]
  rw [osc_char hrd,hu,mul_inv_rev,Units.val_mul,mul_comm]
  congr 2
  ring

lemma strip_poisson (hD : 0 < D) (hm : 1 ≤ m) (r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ))
    (hf : ∀ y, y ∉ Set.Icc (1/2:ℝ) (5/2) → f y = 0) :
    strip D m r u f = ∑' j : ℤ, harmonic D m r u f j := by
  let : NeZero m := ⟨by omega⟩
  by_cases hr : r.Coprime m
  · rw [strip_group hr]
    have hceil : ⌊3*D⌋₊ ≤ ⌈3*D⌉₊ := Nat.floor_le_ceil _
    let M : ZMod m := (↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * u
    refine Eq.trans ?_ ((poisson_kloosterman_shifted f hf hD hm (le_refl ⌈3*D⌉₊) 1 M).trans ?_)
    · apply sum_congr rfl
      intro x _
      apply congrArg (ZMod.stdAddChar (M * (↑x⁻¹ : ZMod m)) * ·)
      refine sum_subset (filter_subset_filter _ (Icc_subset_Icc_right hceil)) fun d hd hn => ?_
      have ht := (mem_filter.mp hd)
      have hn' : ⌊3*D⌋₊ < d := lt_of_not_ge
        (fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ht.1).1,h⟩,ht.2⟩))
      exact hf _ (fun h => by linarith only [Nat.lt_of_floor_lt hn',hD,(div_le_iff₀ hD).mp h.2])
    · rw [←tsum_mul_left]
      apply tsum_congr
      intro j
      rw [harmonic_of_coprime hr,Nat.cast_one,one_mul]
  · simp only [strip,Nat.coprime_mul_iff_left,hr,false_and,filter_false,sum_empty,
      harmonic,dite_false,tsum_zero]

end WattSum
end

/-! ### Frequencies -/

/-! Absolute convergence permits the same frequency index throughout the box. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus
open scoped Classical SchwartzMap FourierTransform

variable {B : ℕ → ℝ} {D : ℝ} {m n r s : ℕ}

lemma harmonic_sum (hD : 0 < D) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) :
    Summable (harmonic D m r u f) := by
  by_cases h : r.Coprime m ∧ m ≠ 0
  · let : NeZero m := ⟨h.2⟩
    let w : ZMod m := (↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod m) * u
    let L := (m:ℝ)/D
    have hL : 0 < L := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2)) hD
    have hh := (summable_schwartz_fourier_scaled f hL).norm
    let H := ∑ z : ZMod m, ‖kloostermanSum m z w‖
    refine Summable.of_norm_bounded (hh.mul_right H) fun j => ?_
    have h1 : ‖kloostermanSum m (j:ZMod m) w‖ ≤ H :=
      single_le_sum (f:=fun z => ‖kloostermanSum m z w‖) (fun _ _ => norm_nonneg _) (mem_univ _)
    unfold L
    rw [harmonic_of_coprime h.1,←mul_assoc,norm_mul,inv_div,div_div_eq_mul_div]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  · unfold harmonic
    simp only [dite_eq_right h]
    exact summable_zero

lemma harmonic_vanish (D : ℝ) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (hf : ∀ y, f y = 0) (j : ℤ) :
    harmonic D m r u f j = 0 := by
  have he : (f:ℝ → ℂ) = 0 := funext hf
  unfold harmonic
  split
  · simp [he,Real.fourier_eq]
  · rfl

namespace Box
variable (p : Box)

def term (a : Data B) (n r s c : ℕ) (j : ℤ) :=
  harmonic p.D (s*c) r (a.sign*n)
    (a.slice r s (n/p.N) (c/p.C)) j

def column (a : Data B) (j : ℤ) : Coef :=
  fun n r s => ∑ c ∈ Icc 1 ⌊3*p.C⌋₊, p.term a n r s c j

def pair (a : Data B) (w : Table) (z : Coef) :=
  ∑ n ∈ small p.nLen, ∑ r ∈ band p.R, ∑ s ∈ band p.S, p.coeff a w n r s * z n r s

def dual (a : Data B) (w : Table) (j : ℤ) := p.pair a w (p.column a j)
def nonzero (a : Data B) (w : Table) := ∑' j : ℤ, if j = 0 then 0 else p.dual a w j

lemma col_sum (a : Data B) (n r s : ℕ) :
    Summable (fun j => p.column a j n r s) :=
  summable_sum fun _ _ => harmonic_sum p.dp _ _ _ _

lemma col_total (a : Data B) (n r : ℕ) (hs : s ∈ band p.S) :
    HasSum (fun j => p.column a j n r s) (p.inner a n r s) := by
  have hs₁ := (mem_Icc.mp (band_sub _ hs)).1
  suffices he : (∑' j : ℤ, p.column a j n r s) = p.inner a n r s by
    rw [←he]
    exact (p.col_sum a n r s).hasSum
  unfold column inner term
  rw [Summable.tsum_finsetSum (fun c _ => harmonic_sum p.dp (s*c) r (a.sign*n)
    (a.slice r s (n/p.N) (c/p.C)))]
  refine sum_congr rfl fun c hc => ?_
  have hm : 1 ≤ s*c := Nat.mul_pos hs₁ (mem_Icc.mp hc).1
  exact (strip_poisson p.dp hm r (a.sign*n) (a.slice r s (n/p.N) (c/p.C))
    (a.d_supp r s (n/p.N) (c/p.C))).symm

lemma dual_total (a : Data B) (w : Table) :
    HasSum (p.dual a w) (p.form a w) := by
  rw [p.form_eq]
  exact hasSum_sum fun n _ => hasSum_sum fun r _ => hasSum_sum fun s hs =>
    (p.col_total a n r hs).mul_left _

theorem split_form (a : Data B) (w : Table) :
    p.form a w = p.dual a w 0 + p.nonzero a w :=
  (p.dual_total a w).tsum_eq.symm.trans ((p.dual_total a w).summable.tsum_eq_add_tsum_ite 0)

lemma term_outside (a : Data B) {c : ℕ} (hc : (c:ℝ) ≤ p.cLen/4) (n r s : ℕ) (j : ℤ) :
    p.term a n r s c j = 0 := by
  apply harmonic_vanish
  intro y
  rw [Data.slice_apply]
  apply a.ht
  right; right; right; right; left
  rw [div_lt_iff₀ p.cp]
  unfold cLen at hc
  linarith [p.cp]

lemma col_active (a : Data B) (j : ℤ) (n r s : ℕ) :
    p.column a j n r s = ∑ c ∈ active 1 0 p.cLen, p.term a n r s c j := by
  have he : residue 1 0 p.cLen = Icc 1 ⌊3*p.C⌋₊ := by
    simp only [residue,cLen,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Nat.mod_one,filter_true]
  rw [column,active,he]
  symm
  refine sum_subset (filter_subset ..) fun c hc h => ?_
  exact p.term_outside a (le_of_not_gt fun hh => h (mem_filter.mpr ⟨hc,hh⟩)) n r s j

end Box
end WattSum
end

/-! ### Decay -/

/-! Fourier bounds uniform in the variables of the original test family. -/

noncomputable section
namespace WattSum
open MeasureTheory Filter
open scoped FourierTransform ContDiff SchwartzMap Topology

variable {B : ℕ → ℝ}

lemma norm_integral_test {f : ℝ → ℂ} {K : ℝ}
    (h : ∀ y, y ∉ Set.Icc (1/2:ℝ) (5/2) → f y = 0) (hk : ∀ y, ‖f y‖ ≤ K) :
    (∫ y, ‖f y‖) ≤ 2*K := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc (1/2:ℝ) (5/2))
    (fun y hy => by rw [h y hy,norm_zero])]
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C:=K)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_).trans_eq ?_
  · intro y _
    simpa only [norm_norm] using hk y
  · rw [Real.volume_real_Icc]
    norm_num
    ring

lemma deriv_outside {f : ℝ → ℂ} {I : Set ℝ} (hi : IsClosed I) (h : ∀ y, y ∉ I → f y = 0)
    (j : ℕ) (x : ℝ) (hx : x ∉ I) : iteratedDeriv j f x = 0 := by
  have hh : f =ᶠ[𝓝 x] (0:ℝ → ℂ) :=
    (hi.isOpen_compl.eventually_mem hx).mono fun y hy => h y hy
  rw [(hh.iteratedDeriv j).eq_of_nhds,iteratedDeriv_const_zero]

def decayCost (B : ℕ → ℝ) (j : ℕ) :=
  2*B 0 + ((2*Real.pi)^j)⁻¹*(2*B j)

lemma decay_pos (hB : ∀ j, 0 < B j) (j : ℕ) : 0 < decayCost B j := by
  have := hB 0
  have := hB j
  unfold decayCost
  positivity

namespace Data
variable (a : Data B) (r s : ℕ) (x z : ℝ)

lemma d_integral (j : ℕ) :
    (∫ y, ‖iteratedDeriv j (a.slice r s x z : ℝ → ℂ) y‖) ≤ 2*B j := by
  apply norm_integral_test (deriv_outside isClosed_Icc (a.d_supp r s x z) j)
  intro y
  simpa using (a.mixedBound.2.2.2 r s 0 j 0).2 x y z

lemma d_norm_integral : (∫ y, ‖a.slice r s x z y‖) ≤ 2*B 0 := by
  simpa using a.d_integral r s x z 0

lemma hat_bound (u : ℝ) : ‖𝓕 (a.slice r s x z : ℝ → ℂ) u‖ ≤ 2*B 0 :=
  (Real.norm_fourier_le_integral_norm _ _).trans (a.d_norm_integral r s x z)

lemma hat_decay (j : ℕ) (u : ℝ) :
    (1+|u|^j) * ‖𝓕 (a.slice r s x z : ℝ → ℂ) u‖ ≤ decayCost B j := by
  have h : ContDiff ℝ j (a.slice r s x z : ℝ → ℂ) := (a.slice r s x z).smooth _
  have hint (k : ℕ) (hk : k ≤ j) : Integrable (iteratedDeriv k (a.slice r s x z : ℝ → ℂ)) := by
    apply (h.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:=(1/2:ℝ)) (b:=(5/2:ℝ)))
    intro t ht
    exact by_contra fun hh => ht (deriv_outside isClosed_Icc (a.d_supp r s x z) k t hh)
  refine (Real.one_add_pow_mul_norm_fourier_le h hint u).trans ?_
  exact add_le_add (a.d_norm_integral r s x z)
    (mul_le_mul_of_nonneg_left (a.d_integral r s x z j) (by positivity))

end Data
end WattSum
end

/-! ### Zero -/

/-! Ramanujan sums account for the diagonal term of the Watt estimate. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical FourierTransform

variable {B : ℕ → ℝ} {m n r s c : ℕ} {T : ℝ}

lemma ram_gcd [NeZero m] (hr : r.Coprime m) {u : ℤ} (hu : u ≠ 0) :
    ‖kloostermanSum m 0 ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * (u:ZMod m))‖ ≤
        tau u.natAbs * gfac u.natAbs m := by
  refine (norm_kloostermanSum_zero_unit_le hr hu).trans ?_
  calc
    _ ≤ ∑ _d ∈ u.natAbs.divisors, gfac u.natAbs m := by
      refine sum_le_sum fun d hd => ?_
      split
      · rename_i hm
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos m))
          (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hm)
      · exact gcd_nn ..
    _ = _ := by rw [sum_const,nsmul_eq_mul]

namespace Box
variable (p : Box)

lemma tau_n (a : Data B) (ht : Allowance (27*p.X) T) (hn : n ∈ small p.nLen) :
    tau n ≤ T := by
  have hu := ((p.param a).numerator hn).2
  rw [Int.natAbs_mul,a.abs,one_mul,Int.natAbs_natCast] at hu
  exact (p.adm a ht).divisors n (mem_Icc.mp hn).1 hu

lemma zero_each (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (hs : s ∈ band p.S) (hc : c ∈ active 1 0 p.cLen) (r : ℕ) :
    ‖p.term a n r s c 0‖ ≤ (p.D/(p.S*p.cLen/12) * (2*B 0*(T*gfac n s))) * gfac n c := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := (p.param a).basic.1
  have h₄ := hB 0
  have h₅ := ht.pos
  have hsc := (sc_range h₃ h₁ hs hc).1
  have hm := (show 0 < p.S*p.cLen/12 by positivity).trans_le hsc
  let : NeZero (s*c) := ⟨(Nat.cast_pos.mp hm).ne'⟩
  by_cases hr : r.Coprime (s*c)
  · have h := ram_gcd hr ((p.param a).numerator hn).1
    rw [Int.natAbs_mul,a.abs,one_mul,Int.natAbs_natCast] at h
    have hh := h.trans (mul_le_mul (p.tau_n a ht hn) (gcd_prod (mem_Icc.mp hn).1 s c)
      (gcd_nn ..) ht.pos.le)
    have hns := gcd_nn n s
    have hnc := gcd_nn n c
    rw [term,harmonic_of_coprime hr,Int.cast_zero,Int.cast_zero,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul (div_le_div_of_nonneg_left h₂.le (by positivity) hsc)
      (mul_le_mul (a.hat_bound ..) hh (norm_nonneg _) (by positivity)) (by positivity)
        (by positivity)).trans_eq ?_
    ring
  · have hns := gcd_nn n s
    have hnc := gcd_nn n c
    rw [term,harmonic,dite_eq_right (fun h => hr h.1),norm_zero]
    positivity

lemma zero_column (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (hs : s ∈ band p.S) (r : ℕ) :
    ‖p.column a 0 n r s‖ ≤ (48*B 0*T^2*p.D/p.S)*gfac n s := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := (p.param a).basic.1
  have h₄ := hB 0
  have h₅ := ht.pos
  have hns := gcd_nn n s
  rw [p.col_active]
  refine (norm_sum_le ..).trans ((sum_le_sum fun c hc => p.zero_each a hB ht hn hs hc r).trans ?_)
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (gcd_sum (mem_Icc.mp hn).1 (p.tau_n a ht hn) h₃.le (active_sub ..))
      (by positivity)).trans_eq ?_
  field_simp
  ring

lemma zero_row (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (r : ℕ) :
    ∑ s ∈ band p.S, ‖p.column a 0 n r s‖^2 ≤ 9216*(B 0)^2*T^5*p.D^2 := by
  have h := gcd_sq_sum (mem_Icc.mp hn).1 (p.tau_n a ht hn) p.sp.le (band_sub p.S)
  have h₁ := p.sp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (sq_nonneg (48*B 0*T^2*p.D/p.S))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.zero_column a hB ht hn hs r) 2
  · field_simp
    ring

theorem zero_energy (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.column a 0) ≤ (loss B T)^2 * p.diagonal := by
  have hn := (p.param a).basic.2.2.1
  have hr := p.rp
  have hd := p.dp
  have ht' := ht.pos
  have h₀ := hB 0
  have h₁ := hB 1
  have h : (192 * lineCost (ctrl B) * T^4)^2 ≥ 55296*(B 0)^2*T^5 := by
    rw [mul_pow _ (T^4),←pow_mul]
    refine mul_le_mul ?_ (pow_le_pow_right₀ ht.one (by norm_num)) (by positivity) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (show (55296:ℝ) ≤ 576^2 by norm_num)
      (sq_nonneg (B 0))).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by unfold lineCost ctrl; linarith) _
  have hp : 0 ≤ 9216*(B 0)^2*T^5*p.D^2 := by positivity
  refine (upper_sum (range_card hn.le (Subset.rfl : small p.nLen ⊆ Icc 1 ⌊p.nLen⌋₊))
    (mul_nonneg (by positivity : 0 ≤ 2*p.R) hp) (fun _ hnn =>
      upper_sum (range_card (by positivity) (band_sub p.R)) hp
        (fun r _ => p.zero_row a hB ht hnn r))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h p.diag_pos.le)
  rw [nLen_eq,diagonal]
  ring

end Box
end WattSum
end

/-! ### Cutoff -/

/-! The dual length can be truncated at a subpower multiple of SC/D. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical FourierTransform SchwartzMap

variable {B : ℕ → ℝ} {m n r s c k : ℕ} {j : ℤ} {η D : ℝ}

lemma trivial_kl [NeZero m] (v w : ZMod m) : ‖kloostermanSum m v w‖ ≤ (m : ℝ) := by
  have one (z : ZMod m) : ‖ZMod.stdAddChar z‖ ≤ 1 := by
    rw [←ZMod.natCast_zmod_val z,←Int.cast_natCast,stdAddChar_intCast_eq_e,crossCuspExp_norm]
  refine (norm_sum_le ..).trans ((sum_le_sum fun _ _ => one _).trans ?_)
  simpa [ZMod.card_units_eq_totient] using
    (show (Nat.totient m:ℝ) ≤ m by exact_mod_cast Nat.totient_le m)

lemma harmonic_bound (hD : 0 < D) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :
    ‖harmonic D m r u f j‖ ≤ D * ‖𝓕 (f : ℝ → ℂ) ((j : ℝ)*D/m)‖ := by
  by_cases h : r.Coprime m ∧ m ≠ 0
  · let : NeZero m := ⟨h.2⟩
    have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2)
    rw [harmonic_of_coprime h.1,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trivial_kl ..)
      (norm_nonneg _)) (by positivity : 0 ≤ D/m)).trans_eq ?_
    field_simp
  · rw [harmonic,dite_eq_right h,norm_zero]
    positivity

def cutoffPower (η : ℝ) := ⌈4/η⌉₊
lemma cutoffPower_spec (hη : 0 < η) : 4 ≤ η*cutoffPower η := by
  rw [mul_comm]
  exact (div_le_iff₀ hη).mp (Nat.le_ceil _)

namespace Box
variable (p : Box)

def H := p.S*p.C/p.D
def window (η : ℝ) := 6*p.H*p.X^η
def top (η : ℝ) := ⌊p.window η⌋₊
def inFreq (η : ℝ) := (Icc (-(p.top η:ℤ)) (p.top η:ℤ)).erase 0

lemma H_pos : 0 < p.H := div_pos (mul_pos p.sp p.cp) p.dp

lemma window_pos (η : ℝ) : 0 < p.window η :=
  mul_pos (mul_pos (by norm_num) p.H_pos) (Real.rpow_pos_of_pos p.xp _)

lemma inFreq_iff : j ∈ p.inFreq η ↔ j ≠ 0 ∧ |(j:ℝ)| ≤ p.window η := by
  rw [inFreq,mem_erase,mem_Icc,←abs_le,←Int.natCast_natAbs,Int.ofNat_le,top,
    Nat.le_floor_iff (p.window_pos η).le,←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

lemma X_eq : p.X = p.N*p.R*p.S*p.C*p.D := by unfold X N; ring

lemma sc_le_X : p.S*p.C ≤ p.X := by
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le p.hN p.hr) p.hd
  rw [p.X_eq]
  refine (le_mul_of_one_le_right (mul_nonneg p.sp.le p.cp.le) h).trans_eq ?_
  ring

lemma sc_upper (hs : s ∈ band p.S) (hc : c ∈ Icc 1 ⌊3*p.C⌋₊) :
    (↑(s*c):ℝ) ≤ 6*(p.S*p.C) := by
  have hc' := (Nat.cast_le.mpr (mem_Icc.mp hc).2).trans
    (Nat.floor_le (mul_nonneg (by norm_num) p.cp.le))
  rw [Nat.cast_mul]
  refine (mul_le_mul (band_range p.sp hs).2 hc' (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) p.sp.le)).trans_eq ?_
  ring

lemma cutoff_scale (hη : 0 < η) (hj : p.window η < |(j:ℝ)|)
    (hm : 1 ≤ m) (hub : (m:ℝ) ≤ 6*(p.S*p.C)) :
    p.X^4 ≤ |(j:ℝ)*p.D/m|^(cutoffPower η) := by
  have h₁ := p.dp
  have h₂ : (0:ℝ) < m := by exact_mod_cast hm
  have h₃ := p.xp
  have h : p.X^η ≤ |(j:ℝ)*p.D/m| := by
    rw [abs_div,abs_mul,abs_of_pos h₁,abs_of_pos h₂,le_div_iff₀ h₂]
    calc
      _ ≤ p.X^η*(6*(p.S*p.C)) := by gcongr
      _ = p.window η * p.D := by unfold window H; field_simp
      _ ≤ _ := by gcongr
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h (cutoffPower η))
  rw [←Real.rpow_mul_natCast h₃.le,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le p.hX (by push_cast; exact cutoffPower_spec hη)

lemma cutoff_each (a : Data B)
    (hη : 0 < η) (hj : p.window η < |(j:ℝ)|)
    (hs : s ∈ band p.S) (hc : c ∈ Icc 1 ⌊3*p.C⌋₊) (n r : ℕ) :
    ‖p.term a n r s c j‖ * (p.X^2 * (j:ℝ)^2) ≤ 36 * decayCost B (cutoffPower η + 2) := by
  have h₁ := p.dp
  have h₂ := p.xp
  have hm : 1 ≤ s*c := Nat.mul_pos (mem_Icc.mp (band_sub _ hs)).1 (mem_Icc.mp hc).1
  have hp : (0:ℝ) < ↑(s*c) := by exact_mod_cast hm
  have hsc := p.sc_upper hs hc
  let f := a.slice r s (n/p.N) (c/p.C)
  let u := (j:ℝ)*p.D/↑(s*c)
  let t := cutoffPower η
  have hz := p.cutoff_scale hη hj hm hsc
  have hh : |u|^(t+2) * ‖𝓕 (f:ℝ → ℂ) u‖ ≤ decayCost B (t+2) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans
      (a.hat_decay r s (n/p.N) (c/p.C) (t+2) u)
  have hml : (↑(s*c):ℝ)^2 ≤ 36*p.X^2*p.D := by
    have hl := hsc.trans (mul_le_mul_of_nonneg_left p.sc_le_X (by norm_num))
    refine (pow_le_pow_left₀ hp.le hl 2).trans ?_
    rw [mul_pow,show (6:ℝ)^2 = 36 by norm_num]
    exact le_mul_of_one_le_right (by positivity) p.hd
  have hgeom : p.D * (p.X^2*(j:ℝ)^2) ≤ 36 * (p.X^4 * |u|^2) := by
    rw [sq_abs]
    unfold u
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hml (sq_nonneg (j:ℝ))]
  calc
    _ ≤ (p.D * ‖𝓕 (f:ℝ → ℂ) u‖) * (p.X^2 * (j:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (harmonic_bound p.dp _ _ _ _ _) (by positivity)
    _ = p.D * (p.X^2*(j:ℝ)^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by ring
    _ ≤ 36 * (|u|^t * |u|^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hgeom.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) (by norm_num))
    _ ≤ 36 * decayCost B (t+2) := by
      rw [←pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Box
end WattSum
end
