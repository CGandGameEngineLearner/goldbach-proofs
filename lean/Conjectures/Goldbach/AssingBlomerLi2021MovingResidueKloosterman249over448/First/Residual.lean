import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Trials
-- SPDX-License-Identifier: Apache-2.0

/-! ### FitFrame -/

/-! Matching the original box, including both sharp upper cutoffs. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {a : ℤ} {k u v d n : ℕ} {C D N R S : ℝ}
variable {W : ℕ → ℝ} {g : Weight}

lemma Smooth.n_control (hg : Smooth C D N R S W g) (c d r s : ℝ) :
    Differentiable ℝ (fun n => g c d n r s) ∧
      ∀ n, ‖deriv (fun n => g c d n r s) n‖ ≤ W 1 / N := by
  refine ⟨?_,fun n => ?_⟩
  · simpa using hg.2.2.1 0 0 0 c d r s
  simpa [Real.rpow_neg_one,div_eq_mul_inv] using (hg.2.2.2.2.2 0 0 1 0 0).2 c d n r s

lemma Params.frame_fit (e : Params C D N R S a k) (hW : ∀ i, 0 < W i)
    (hb : OnBox C D N R S g) (hg : Smooth C D N R S W g) : e.box.Fit (e.frame hb hg) := by
  obtain ⟨hc,hd,hn,_,_,ha,_⟩ := e.basic
  have ha' := one_pos.trans_le ha
  have h : e.box.flatTestFn (e.frame hb hg) =
      fun c d n r s => g c d (n/a.natAbs) ⌊r⌋₊ ⌊s⌋₊ :=
    funext fun c => funext fun d => funext fun n => funext fun r => funext fun s =>
      e.frame_applied hb hg c d n r s
  unfold WattSum.Box.Fit
  rw [h]
  change WattEnergy.Smooth (3*C/2) (3*D/2) (3*(a.natAbs:ℝ)*N) R S _ _ ∧
    WattEnergy.OnBox (3*C/2) (3*D/2) (3*(a.natAbs:ℝ)*N) R S _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c n r s
    obtain ⟨hf,hb',hv⟩ := hg.control c (n/a.natAbs) ⌊r⌋₊ ⌊s⌋₊
    refine ⟨hf,fun d => (hb' d).trans ?_,fun d => (hv d).trans ?_⟩
    · unfold WattSum.ctrl
      linarith [hW 0]
    unfold WattSum.ctrl
    field_simp
    linarith [hW 1]
  · intro c d r s
    obtain ⟨hf,hf'⟩ := hg.n_control c d ⌊r⌋₊ ⌊s⌋₊
    obtain ⟨hw,hw'⟩ := WattSum.rescale ha' hf hf'
    refine ⟨hw,fun n => (hw' n).trans_eq ?_⟩
    unfold WattSum.ctrl
    field_simp
  intro c d n r s hh
  apply hb
  rcases hh with h₁|h₁|h₁|h₁|h₁|h₁
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; left
    rw [div_lt_iff₀ ha']
    linarith
  right; right; right; right; right; left
  rw [lt_div_iff₀ ha']
  nlinarith [mul_le_mul_of_nonneg_left e.hn ha'.le]

lemma Params.kernel_frame (e : Params C D N R S a 1)
    (hb : OnBox C D N R S g) (hg : Smooth C D N R S W g) (u v n r s : ℕ) :
    e.box.flatInner (e.frame hb hg) (a.natAbs*n) r s =
      kernel C D a 1 u v g n r s := by
  obtain ⟨hc,hd,hn,_,_,ha,_⟩ := e.basic
  have ha' := one_pos.trans_le ha
  have he (c d : ℕ) :
      e.box.flatTestFn (e.frame hb hg) c d (↑(a.natAbs*n:ℕ)) r s = g c d n r s := by
    rw [e.frame_applied hb hg,Nat.cast_mul,mul_div_cancel_left₀ _ ha'.ne',
      Nat.floor_natCast,Nat.floor_natCast]
  have hs : (e.frame hb hg).sign * (↑(a.natAbs*n:ℕ):ℤ) = a*n := by
    change a.sign * _ = _
    rw [Nat.cast_mul,←mul_assoc,Int.sign_mul_natAbs]
  have hC : 2*C ≤ 3*C := by linarith
  have hD : 2*D ≤ 3*D := by linarith
  rw [e.box.flatInner_eq]
  simp only [WattEnergy.kernel,kernel,WattEnergy.residue,residue,WattEnergy.lineSum,lineSum,
    Nat.mod_one,filter_true,WattSum.Box.cLen,WattSum.Box.dLen,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hs,he]
  change (∑ c ∈ Icc 1 ⌊3*C⌋₊, ∑ d ∈ Icc 1 ⌊3*D⌋₊,
    if Nat.Coprime (1*r*d) (s*c) then g c d n r s * osc (a*n) (s*c) r d else 0) = _
  have h₁ := Icc_subset_Icc (le_refl 1) (Nat.floor_mono hC)
  have h₂ := Icc_subset_Icc (le_refl 1) (Nat.floor_mono hD)
  symm
  refine (sum_congr rfl (g:=fun c => ∑ d ∈ Icc 1 ⌊3*D⌋₊,
    if Nat.Coprime (1*r*d) (s*c) then g c d n r s * osc (a*n) (s*c) r d else 0)
    (fun c _ => sum_subset h₂ ?_)).trans (sum_subset h₁ ?_)
  swap
  · intro c h₃ h₄
    have ho : 2*C < c := lt_of_not_ge fun hh => h₄ (mem_Icc.mpr ⟨(mem_Icc.mp h₃).1,Nat.le_floor hh⟩)
    exact sum_eq_zero fun d _ => by simp [hb c d n r s (.inr (.inl ho))]
  
  · rename_i c _
    intro d h₃ h₄
    have ho : 2*D < d := lt_of_not_ge fun hh => h₄ (mem_Icc.mpr ⟨(mem_Icc.mp h₃).1,Nat.le_floor hh⟩)
    simp [hb c d n r s (.inr (.inr (.inr (.inl ho))))]

end MovingKloosterman
end

/-! ### FrameImage -/

/-! Energy of the coefficient blocks in the issued statement. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {a : ℤ} {k u v d n h : ℕ} {C D N R S : ℝ}
variable {W : ℕ → ℝ} {g : Weight}

def selected (N : ℝ) (h d : ℕ) := (partB N h d).image (fun m => h*(m*d))

lemma band_watt (R : ℝ) : band R ⊆ WattEnergy.band R := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
  exact mem_Icc.mpr ⟨by omega,h₂⟩

lemma part_range (hn : 0 < N) (hd : d ∈ partA N h) :
    1 ≤ N/d ∧ N/d ≤ N := by
  have hl : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have hu := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2).trans (Nat.floor_le hn.le)
  exact ⟨(one_le_div (one_pos.trans_le hl)).mpr hu,div_le_self hn.le hl⟩

lemma selected_size (hn : 0 < N) (hd : d ∈ partA N h) : ((selected N h d).card:ℝ) ≤ N/d :=
  (Nat.cast_le.mpr card_image_le).trans (range_card (zero_le_one.trans (part_range hn hd).1)
    (filter_subset ..))

lemma Params.selected_in (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    selected N a.natAbs d ⊆ WattEnergy.small e.box.nLen := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨_,_,hN,_,_,ha,_⟩ := e.basic
  obtain ⟨hl,hu⟩ := mem_Icc.mp (part_product hN hd hm)
  refine mem_Icc.mpr ⟨Nat.mul_pos (Int.natAbs_pos.mpr e.ha) hl,Nat.le_floor ?_⟩
  rw [WattSum.Box.nLen_eq,e.boxN,Nat.cast_mul]
  have h : (↑(m*d:ℕ):ℝ) ≤ N := (Nat.cast_le.mpr hu).trans (Nat.floor_le hN.le)
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma Params.mass_selected (e : Params C D N R S a 1) (hd : d ∈ partA N a.natAbs)
    (hb : OnBox C D N R S g) (hg : Smooth C D N R S W g) (u v : ℕ) :
    mass N R S a.natAbs d (kernel C D a 1 u v g) ≤
      e.box.partSq (selected N a.natAbs d) (e.box.flatInner (e.frame hb hg)) := by
  have h₁ : 0 < a.natAbs := Int.natAbs_pos.mpr e.ha
  have h₂ : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hin : Set.InjOn (fun m : ℕ => a.natAbs*(m*d)) (partB N a.natAbs d) :=
    fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_right h₂ (Nat.eq_of_mul_eq_mul_left h₁ eq)
  rw [WattSum.Box.partSq,selected,sum_image hin]
  refine sum_le_sum fun m _ => ?_
  simp only [e.kernel_frame hb hg u v]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (band_watt R)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (band_watt S)
    (fun _ _ _ => sq_nonneg _)

def occupied (C D N R S : ℝ) (a : ℤ) (d : ℕ) :=
  if (a.natAbs:ℝ)*N ≤ C*D*R*S then N/d else (a.natAbs:ℝ)*N

def shiftedCost (C D N R S : ℝ) (a : ℤ) (d : ℕ) :=
  C*S*(C+D*R)*(R*S+(a.natAbs:ℝ)*N) +
    (C^2*D*S*Real.sqrt (R*(R*S+(a.natAbs:ℝ)*N)) + D^2*occupied C D N R S a d*R)

theorem shifted_energy {ε : ℝ} (he : 0 < ε) (hW : ∀ j, 0 < W j) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C D N R S : ℝ} {a : ℤ} {u v d : ℕ} {g : Weight},
    Params C D N R S a 1 → d ∈ partA N a.natAbs →
    OnBox C D N R S g → Smooth C D N R S W g →
    mass N R S a.natAbs d (kernel C D a 1 u v g) ≤
      (K * (scale C D N R S a 1)^ε)^2 * shiftedCost C D N R S a d := by
  obtain ⟨K,hK,h⟩ := WattSum.interval_energy he hW
  refine ⟨K,hK,?_⟩
  intro C D N R S a u v d g e hd hb hg
  obtain ⟨_,_,hn,_,_,ha,_⟩ := e.basic
  let Y := occupied C D N R S a d
  have hl := part_range hn hd
  have hy : N/d ≤ Y := by
    unfold Y occupied
    split
    · exact le_rfl
    exact hl.2.trans (le_mul_of_one_le_left hn.le ha)
  have hY := hl.1.trans hy
  have hcard := ((selected_size hn hd).trans hy).trans (le_mul_of_one_le_left
    (zero_le_one.trans hY) (show (1:ℝ) ≤ 3 by norm_num))
  refine (e.mass_selected hd hb hg u v).trans ?_
  rw [←e.boxX]
  refine h e.box (e.frame hb hg) (e.selected_in hd) hY hcard ?_
  by_cases hc : (a.natAbs:ℝ)*N ≤ C*D*R*S
  · exact .inl hc
  exact .inr ⟨le_of_eq (by rw [e.boxN]; unfold occupied; rw [ite_eq_right hc]),
    e.frame_fit hW hb hg⟩

end MovingKloosterman
end

/-! ### Shifted -/

/-! Comparing the shifted coefficient estimate with the issued price. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {a : ℤ} {k u v d n h : ℕ} {C D N R S : ℝ}
variable {W : ℕ → ℝ} {g : Weight}

def ShiftFits (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  k = 1 ∧ shiftedCost C D N R S a d ≤ 4 * prize C D N R S a k d

theorem shift_blocks : Blocks ShiftFits := by
  intro ε he W hw
  obtain ⟨K,hK,h⟩ := shifted_energy he hw
  refine ⟨2*K,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hb hg
  obtain ⟨rfl,hp⟩ := hp
  exact (h e hd hb hg).trans
    ((mul_le_mul_of_nonneg_left hp (sq_nonneg (K*(scale C D N R S a 1)^ε))).trans_eq (by ring))

lemma shift_unit (e : Params C D N R S a 1) (hd : d ∈ partA N a.natAbs)
    (ha : a.natAbs = 1) : ShiftFits C D N R S a 1 d := by
  have hd' : d = 1 := by
    by_contra he
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
    exact hp.not_dvd_one (ha ▸ (mem_filter.mp hd).2 p hp hpd)
  subst d
  have h := prize_simple e hd
  obtain ⟨hc,hD,hn,hr,hs,_,_⟩ := e.basic
  refine ⟨rfl,le_trans ?_ (le_mul_of_one_le_left (prize_nn e 1) (by norm_num))⟩
  unfold shiftedCost occupied
  unfold diagonal at h
  rw [ha,Nat.cast_one,div_one,one_mul,ite_self]
  rw [ha,Nat.cast_one,div_one] at h
  linarith only [h,show 0 ≤ S*N*R by positivity]

lemma shift_low (e : Params C D N R S a 1) (hd : d ∈ partA N a.natAbs)
    (ha : (a.natAbs:ℝ)*N ≤ R*S) : ShiftFits C D N R S a 1 d := by
  obtain ⟨hc,hD,hn,hr,hs,hA,_⟩ := e.basic
  have hf : (a.natAbs:ℝ)*N ≤ C*D*R*S :=
    ha.trans ((le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le e.hc e.hd)).trans_eq (by ring))
  have hu : R*S+(a.natAbs:ℝ)*N ≤ 2*(R*S+N/d) := by
    linarith only [ha,show 0 ≤ N/d by positivity]
  have hu' : Real.sqrt (R*(R*S+(a.natAbs:ℝ)*N)) ≤ 2 * Real.sqrt (R*(R*S+N)) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_left ha hr.le,show 0 ≤ R*(R*S) by positivity,
      show 0 ≤ R*N by positivity]
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ C*S*(C+D*R) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hu' (show 0 ≤ C^2*D*S by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (part_range hn hd).2 (sq_nonneg D)) hr.le
  have h := prize_simple e hd
  unfold diagonal at h
  refine ⟨rfl,?_⟩
  unfold shiftedCost occupied
  rw [ite_eq_left hf]
  linarith only [h₁,h₂,h₃,h,prize_nn e d,show 0 ≤ (a.natAbs:ℝ)*S*N*R by positivity,
    show 0 ≤ D^2*N*R by positivity]

/-- The full first inequality for all unit multipliers without congruence
restrictions, and for every nonzero multiplier up to RS/N. -/
theorem small_multiplier : Claim (fun _ _ N R S a k =>
    k = 1 ∧ (a.natAbs = 1 ∨ (a.natAbs:ℝ)*N ≤ R*S)) := by
  apply claim_of_blocks
  apply shift_blocks.restrict
  intro C D N R S a k d e hd h
  obtain ⟨rfl,h⟩ := h
  exact h.elim (shift_unit e hd) (shift_low e hd)

def Residual (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  Uncovered C D N R S a k d ∧ ¬ShiftFits C D N R S a k d

theorem first_residual : First ↔ Blocks Residual := by
  rw [first_uncovered]
  constructor
  · intro h
    exact h.restrict (fun _ _ hh => hh.1)
  intro h
  apply (shift_blocks.join h).restrict
  intro C D N R S a k d _ _ hu
  exact (Classical.em _).imp_right (fun hh => ⟨hu,hh⟩)

lemma Residual.strict (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (h : Residual C D N R S a k d) :
    1 < k ∨ (1 < a.natAbs ∧ R*S < (a.natAbs:ℝ)*N) := by
  rcases e.hk.eq_or_lt with hk|hk
  · subst k
    have ha := Int.natAbs_pos.mpr e.ha
    have hne : a.natAbs ≠ 1 := fun hh => h.2 (shift_unit e hd hh)
    exact .inr ⟨by omega,lt_of_not_ge fun hh => h.2 (shift_low e hd hh)⟩
  exact .inl hk

end MovingKloosterman
end

/-! ### ShiftBlocks -/

/-! The progression estimate applied to the issued dual coefficient blocks. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {ε T K X : ℝ}

lemma powers_charge (hx : 0 < X) (ht : T^4 = K*(X^2)^(ε/4)) :
    T^8*(X^(ε/7))^7 = (K*X^ε)^2 := by
  rw [show T^8=(T^4)^2 by ring,ht,mul_pow,mul_pow K,
    ←Real.rpow_mul_natCast (sq_nonneg X),←Real.rpow_mul_natCast hx.le,
    ←Real.rpow_mul_natCast hx.le]
  rw [←Real.rpow_natCast_mul hx.le,mul_assoc,←Real.rpow_add hx]
  congr 2
  push_cast
  ring

theorem plane_blocks : Blocks PlaneFits := by
  intro ε he W hw
  let η := ε/7
  have he' : 0 < η := div_pos he (by norm_num)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/4 by positivity)
  have hc := Trial.total_pos W η
  refine ⟨Real.sqrt (Trial.totalConstant W η)*K,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg.separate⟩
  obtain ⟨T,ht,ht'⟩ := hb (p.box.X^2) (one_le_pow₀ p.box.hX)
  refine (p.plane_fit he' hd hp ht).trans_eq ?_
  rw [show T^8*(p.box.X^η)^7=(K*p.box.X^ε)^2 from powers_charge p.box.xp ht',p.box_X]
  rw [mul_assoc (Real.sqrt _),mul_pow (Real.sqrt _),Real.sq_sqrt hc.le]
  rfl

def ResidualPlane (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  Residual C D N R S a k d ∧ ¬PlaneFits C D N R S a k d

theorem plane_residual : First ↔ Blocks ResidualPlane := by
  rw [first_residual]
  constructor
  · exact fun h => h.restrict (fun _ _ hh => hh.1)
  intro h
  apply (plane_blocks.join h).restrict
  intro C D N R S a k d _ _ hu
  exact (Classical.em _).imp_right (fun hh => ⟨hu,hh⟩)

end MovingKloosterman
end

/-! ### MoveTrial -/

/-! The moved expansion of the original progression test. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

lemma mult_coprime (hd : d ∈ partA p.N p.a.natAbs) (hn : n ∈ partB p.N p.a.natAbs d) :
    (p.a*d:ℤ).natAbs.Coprime n := by
  have he := (mem_filter.mp hn).2
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact he.symm.mul_left ((show supported p.a.natAbs d from (mem_filter.mp hd).2).coprime he)

def coeff (σ : ℤ) (b : ℕ → ℂ) (d r s : ℕ) (z : ℝ) (q m n : ℕ) :=
  spin (p.y s) (σ*m)*b n*p.modulate r s (n*d) (σ*m) q z

def pieceSum (η : ℝ) (σ : ℤ) (b : ℕ → ℂ) (d : ℕ)
    (hr : r ∈ band p.R) (hs : s ∈ band p.S) (z : ℝ) (e : ℕ) :=
  cell (p.level hr hs) (p.res s) (p.a*d) σ (s*p.C) (p.box.window η)
    (partB p.N p.a.natAbs d) (p.coeff σ b d r s z) e

theorem shift (hr : r ∈ band p.R) (hs : s ∈ band p.S) (η : ℝ)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (z : ℝ) :
    p.transform η σ b d r s z =
      ∑ e ∈ divisors (p.k*r) (p.a*d), p.pieceSum η σ b d hr hs z e := by
  refine Eq.trans ?_ (exchange (p.level hr hs) (p.res s) (s*p.C) (p.box.window η)
    (p.e.numerator (mem_filter.mp hd).1).1 hσ (fun _ hn => p.mult_coprime hd hn)
    (p.coeff σ b d r s z))
  rw [p.sum_indices hr hs,Finset.sum_comm (s:=p.validC r s)]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm (s:=p.validC r s)]
  refine sum_congr rfl fun n _ => sum_congr rfl fun c _ => ?_
  rw [summand,coeff,red,mul_div_assoc]

def pieces (d r : ℕ) := divisors (p.k*r) (p.a*d)
def multiplier (d e : ℕ) (σ : ℤ) := p.a*d/e*σ

lemma mult_le (hd : d ∈ partA p.N p.a.natAbs) :
    (p.mult d:ℝ) ≤ p.large := by
  refine (p.e.numerator (mem_filter.mp hd).1).2.trans ?_
  rw [←p.box_X]
  exact p.large_enough

lemma mult_pos (hd : d ∈ partA p.N p.a.natAbs) : 0 < p.mult d :=
  Int.natAbs_pos.mpr (p.e.numerator (mem_filter.mp hd).1).1

lemma pieces_card (hd : d ∈ partA p.N p.a.natAbs) (r : ℕ) (ht : WattEnergy.Allowance p.large T) :
    ((p.pieces d r).card:ℝ) ≤ T :=
  (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans
    (ht.divisors _ (p.mult_pos hd) (p.mult_le hd))

lemma multiplier_abs (hσ : |σ| = 1) (he : e ∈ p.pieces d r) :
    (p.multiplier d e σ).natAbs = p.mult d / e := by
  rw [multiplier,Int.natAbs_mul,sig_abs hσ,mul_one,
    Int.natAbs_ediv_of_dvd (divisors_dvd he),Int.natAbs_natCast]
  rfl

lemma piece_range (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r) :
    1 ≤ (e:ℝ) ∧ e ∣ p.mult d ∧ 0 < p.mult d / e := by
  have h := divisors_pos he
  have hh : e ∣ p.mult d := Int.natCast_dvd.mp (divisors_dvd he)
  exact ⟨by exact_mod_cast h,hh,Nat.div_pos (Nat.le_of_dvd (p.mult_pos hd) hh) h⟩

end MovingKloosterman.Trial
end

/-! ### MoveEdges -/

/-! Frequency and amplitude data after moving the multiplier. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

def movedLeft (w : Windows U V Z) (s : ℕ) (η : ℝ)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r) : Edge where
  U := w.left
  half := w.half₁
  I := small (p.box.window η/e)
  a m := spin (p.y s) (σ*(↑(e*m:ℕ):ℤ))
  σ := p.multiplier d e σ
  nz := Int.natAbs_pos.mp (by rw [p.multiplier_abs hσ he]; exact (p.piece_range hd he).2.2)
  M := p.box.window η/e
  pos := div_nonneg (p.box.window_pos η).le (Nat.cast_nonneg _)
  indices _ hm := ⟨(mem_Icc.mp hm).1,(Nat.cast_le.mpr (mem_Icc.mp hm).2).trans
    (Nat.floor_le (div_nonneg (p.box.window_pos η).le (Nat.cast_nonneg _)))⟩

def movedRight (w : Windows U V Z) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) : Edge :=
  {p.rightEdge w hd b with σ:=1, nz:=one_ne_zero}

lemma moved_energy (w : Windows U V Z) (s : ℕ) (η : ℝ)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r) :
    (p.movedLeft w s η hσ hd he).energy ≤ p.box.window η/e := by
  simp only [Edge.energy,movedLeft,spin_norm,one_pow,sum_const,nsmul_eq_mul,mul_one]
  exact range_card (div_nonneg (p.box.window_pos η).le (Nat.cast_nonneg _)) Subset.rfl

lemma moved_rate (w : Windows U V Z) (s : ℕ) (η : ℝ)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r) :
    (p.movedLeft w s η hσ hd he).rate = p.mult d*p.box.window η/(e:ℝ)^2 := by
  have hp := one_pos.trans_le (p.piece_range hd he).1
  change ((p.multiplier d e σ).natAbs:ℝ)*(p.box.window η/e) = _
  rw [p.multiplier_abs hσ he,Nat.cast_div (p.piece_range hd he).2.1 hp.ne']
  ring

def movedWeight (w : Windows U V Z) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r)
    (b : ℕ → ℂ) (hz : z ∈ ys) :
    MovingPlane.Weight (p.movedLeft w s η hσ hd he) (p.movedRight w hd b) where
  g n := p.amplitude r s (n*d) z
  ξ m := p.phase s (σ*(↑(e*m:ℕ):ℤ)) z
  C := smoothCost p.W
  Y := 15*p.box.X^η
  nn := p.smoothPos.le
  one := one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow p.box.hX hη.le)
  phase _ hm := p.phase_le hs hz hσ ((range_iff (divisors_pos he)).mp hm)
  meas _ := (p.amp_x ..).measurable
  smooth _ _ := p.amp_twice ..
  outside _ _ := p.amp_supp _ _ _ _

theorem piece_eq (w : Windows U V Z) (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r)
    (b : ℕ → ℂ) (hz : z ∈ ys) :
    p.pieceSum η σ b d hr hs z e = (p.movedWeight w hs hη hσ hd he b hz).arithmetic
      (lower (p.level hr hs) e) ((e:ZMod p.k)⁻¹*p.res s) (s*p.C/e) := by
  rw [pieceSum,cell,MovingPlane.Weight.arithmetic]
  refine sum_congr rfl fun q _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  have heq : (↑(e*q:ℕ):ℝ)/(s*p.C) = (q:ℝ)/(s*p.C/e) := by
    rw [Nat.cast_mul,div_div_eq_mul_div,mul_comm (e:ℝ)]
  have hh : (p.movedRight w hd b).freq n = n := one_mul (n:ℤ)
  rw [MovingPlane.Weight.entry,coeff,modulate,heq,red,←mul_div_assoc,hh]
  rfl

end MovingKloosterman.Trial
end

/-! ### MoveCaps -/

/-! Area restrictions for the second placement of the multiplier. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

structure MoveCaps (C D N R S : ℝ) (a : ℤ) (k d : ℕ) (U V : ℝ) : Prop where
  up : 0 < U
  vp : 0 < V
  ux : U ≤ (scale C D N R S a k)^2
  vx : V ≤ (scale C D N R S a k)^2
  prod : U*V ≤ 4*traceSize C R S k
  pos : (a*d:ℤ).natAbs*dualSize C D S k*V ≤ 4*traceSize C R S k
  neg : (N/d)*U ≤ 4*traceSize C R S k

def MoveFits (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ∃ U V, MoveCaps C D N R S a k d U V ∧
    planeCost C D N R S k d U V ≤ 64 * prize C D N R S a k d

namespace Trial
variable (p : Trial) {n r s c d e : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer

def newScale (hr : r ∈ band p.R) (hs : s ∈ band p.S) (e : ℕ) :=
  s*p.C/e*(lower (p.level hr hs) e).root

lemma newScale_sq (hr : r ∈ band p.R) (hs : s ∈ band p.S) (e : ℕ) :
    p.newScale hr hs e ^ 2 = p.height r s/(e:ℝ)^2 := by
  rw [newScale,mul_pow,div_pow,Level.root_sq,div_mul_eq_mul_div]
  rfl

lemma newScale_pos (hr : r ∈ band p.R) (hs : s ∈ band p.S) (he : 0 < e) :
    0 < p.newScale hr hs e :=
  mul_pos (div_pos (mul_pos (p.sp.trans (band_range p.sp hs).1) p.cp)
    (Nat.cast_pos.mpr he)) (Level.root_pos _)

lemma get_windows (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V) (he : 0 < e) :
    Nonempty (Windows (U/(e:ℝ)^2) (V/p.expand η) (p.newScale hr hs e)) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr he
  have ht := p.expand_one hη
  apply windows_exist (div_pos h.up (by positivity)) (div_pos h.vp (one_pos.trans_le ht))
    (p.newScale_pos hr hs he)
  rw [p.newScale_sq,div_mul_eq_mul_div,←mul_div_assoc 4]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (div_le_self h.vp.le ht) h.up.le).trans
    (h.prod.trans (mul_le_mul_of_nonneg_left (p.height_range hr hs).1 (by norm_num)))

lemma new_match (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r)
    (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (w : Windows (U/(e:ℝ)^2) (V/p.expand η) (p.newScale hr hs e)) (b : ℕ → ℂ) :
    Match (p.movedLeft w s η hσ hd he) (p.movedRight w hd b) (p.newScale hr hs e) := by
  have ht := one_pos.trans_le (p.expand_one hη)
  have hh := mul_le_mul_of_nonneg_left (p.height_range hr hs).1 (by norm_num : (0:ℝ) ≤ 4)
  apply w.matching rfl rfl
  · rw [p.moved_rate,p.newScale_sq,div_mul_eq_mul_div,←mul_div_assoc 4]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hm : (p.mult d:ℝ)*p.box.window η*(V/p.expand η) =
        (p.mult d:ℝ)*dualSize p.C p.D p.S p.k*V := by
      rw [p.expanded]
      field_simp
    rw [hm]
    exact h.pos.trans hh
  rw [p.newScale_sq,←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hm : (p.movedRight w hd b).rate = p.N/d := by
    change ((1:ℤ).natAbs:ℝ)*(p.N/d)=_
    simp
  rw [hm]
  exact h.neg.trans hh

lemma new_fits (s : ℕ) (hη : 0 < η) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r)
    (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (w : Windows (U/(e:ℝ)^2) (V/p.expand η) Z) (b : ℕ → ℂ) :
    (p.movedLeft w s η hσ hd he).Fits p.large ∧ (p.movedRight w hd b).Fits p.large := by
  obtain ⟨hp,he',_⟩ := p.piece_range hd he
  have hu : 4*(U/(e:ℝ)^2) ≤ p.large := by
    rw [large,p.box_X]
    exact mul_le_mul_of_nonneg_left
      ((div_le_self h.up.le (one_le_pow₀ hp)).trans h.ux) (by norm_num)
  have hv : 4*(V/p.expand η) ≤ p.large := by
    rw [large,p.box_X]
    exact mul_le_mul_of_nonneg_left
      ((div_le_self h.vp.le (p.expand_one hη)).trans h.vx) (by norm_num)
  refine ⟨⟨?_,by rw [←w.one] at hu; exact hu⟩,⟨?_,by rw [←w.two] at hv; exact hv⟩⟩
  · change ((p.multiplier d e σ).natAbs:ℝ) ≤ _
    rw [p.multiplier_abs hσ he]
    exact (Nat.cast_le.mpr (Nat.div_le_self ..)).trans (p.mult_le hd)
  change ((1:ℤ).natAbs:ℝ) ≤ _
  simpa using (show (1:ℝ) ≤ p.large from
    le_trans (by linarith only [p.box.hX]) p.large_enough)

end Trial
end MovingKloosterman
end

/-! ### MovePrices -/

/-! The reducing divisor can cost at most its size on the undilated side.
The shorter range on the dilated side supplies that factor. -/

noncomputable section
namespace MovingKloosterman
open Finset MovingPlane
open scoped Classical

variable {E M U Q : ℝ}
lemma fare_down (he : 1 ≤ E) (hm : 0 ≤ M) (hu : 0 ≤ U) (hq : 0 < Q) :
    fare (Q/E) (M/E) (U/E^2) ≤ fare Q M U := by
  have he' := one_pos.trans_le he
  have h₁ : U/E^2/(Q/E) = U/Q/E := by field_simp
  have h₂ : M/E*Real.sqrt (U/E^2)/(Q/E) = M*Real.sqrt U/Q/E := by
    rw [Real.sqrt_div hu,Real.sqrt_sq he'.le]
    field_simp
  rw [fare,fare,h₁,h₂]
  exact add_le_add le_rfl (min_le_min (div_le_self (by positivity) he)
    (div_le_self (by positivity) he))

lemma fare_up (he : 1 ≤ E) (M U Q : ℝ) : fare (Q/E) M U ≤ E * fare Q M U := by
  rw [fare,fare,mul_add,mul_one,mul_min_of_nonneg _ _ (zero_le_one.trans he),
    div_div_eq_mul_div,div_div_eq_mul_div]
  exact add_le_add he (le_of_eq (by congr 1 <;> ring))

namespace Trial
open MovingPlane.Transfer
variable (p : Trial) {n r s c d e : ℕ} {η U V T : ℝ}

lemma lower_q (hr : r ∈ band p.R) (hs : s ∈ band p.S) (he : 0 < e) :
    levelSize p.R p.S p.k / e ≤ (lower (p.level hr hs) e).q := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr he),←Nat.cast_mul]
  refine (p.level_lower hr hs).trans (Nat.cast_le.mpr ?_)
  change p.k*r*s ≤ p.k*r*reduced s e*e
  rw [mul_assoc (p.k*r),mul_comm (reduced s e)]
  exact Nat.mul_le_mul_left _ ((reduced_mul s e).symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.gcd_le_right s he)))

lemma lower_gcd (hr : r ∈ band p.R) (hs : s ∈ band p.S)
    (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r) :
    gfac (p.mult d/e) (lower (p.level hr hs) e).q ≤ gfac (p.mult d) (p.modulus r s) := by
  have hh : (lower (p.level hr hs) e).q ∣ p.modulus r s :=
    mul_dvd_mul (dvd_refl (p.k*r)) (reduced_dvd s e)
  apply Nat.cast_le.mpr
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (p.mult_pos hd))
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (p.piece_range hd he).2.1))
    ((Nat.gcd_dvd_right _ _).trans hh)

lemma price_moved_left (hη : 0 < η) (hr : r ∈ band p.R) (hs : s ∈ band p.S)
    (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r) (hu : 0 < U) :
    price (lower (p.level hr hs) e).q (p.mult d/e) (p.box.window η/e) (U/(e:ℝ)^2) ≤
      p.expand η * gfac (p.mult d) (p.modulus r s) *
        fare (levelSize p.R p.S p.k) (dualSize p.C p.D p.S p.k) U := by
  obtain ⟨he',_,ha⟩ := p.piece_range hd he
  have he₀ := one_pos.trans_le he'
  have hQ := div_pos p.level_pos he₀
  have hm := (div_pos p.dual_pos he₀).le
  have hn := div_nonneg hu.le (sq_nonneg (e:ℝ))
  have hx := p.expand_one hη
  have hk := one_pos.trans_le hx
  have h := price_control ha hQ (p.lower_q hr hs (divisors_pos he))
    hx (div_nonneg (p.box.window_pos η).le he₀.le) hm hn le_rfl
    (by rw [p.expanded,mul_div_assoc])
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (p.lower_gcd hr hs hd he) hk.le)
    (fare_down he' p.dual_pos.le hu.le p.level_pos)
    (zero_le_one.trans (fare_one hQ hm hn)) (mul_nonneg hk.le (gcd_nn ..)))

lemma price_moved_right (hη : 0 < η) (hr : r ∈ band p.R) (hs : s ∈ band p.S)
    (he : 0 < e) (hv : 0 < V) (d : ℕ) :
    price (lower (p.level hr hs) e).q 1 (p.N/d) (V/p.expand η) ≤
      e * fare (levelSize p.R p.S p.k) (p.N/d) V := by
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have ht := p.expand_one hη
  have hn := div_nonneg p.np.le (Nat.cast_nonneg d)
  have h := price_control (A:=1) one_pos (div_pos p.level_pos (Nat.cast_pos.mpr he))
    (p.lower_q hr hs he) (le_refl (1:ℝ)) hn hn (div_nonneg hv.le (zero_le_one.trans ht))
      (div_le_self hv.le ht) (one_mul _).ge
  simp only [gfac,Nat.gcd_one_left,Nat.cast_one,mul_one,one_mul] at h
  exact h.trans (fare_up he' ..)

end Trial
end MovingKloosterman
end

/-! ### MoveEstimate -/

/-! Uniform bound for each term of the Selberg expansion. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

def movedCost (η T U V : ℝ) (d r s e : ℕ) :=
  (↑(p.k*r:ℕ):ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*(p.height r s/(U*V))*
    (p.box.window η/e)*(price (p.k*r*reduced s e) (p.mult d/e) (p.box.window η/e) (U/(e:ℝ)^2)*
      price (p.k*r*reduced s e) 1 (p.N/d) V))

lemma scale_ratio {Y H : ℝ} (h : 0 < (e:ℝ)) (hh : Y^2 = H/(e:ℝ)^2) (U V : ℝ) :
    Y^2/(U/(e:ℝ)^2*V) = H/(U*V) := by
  rw [hh,div_mul_eq_mul_div,div_div_div_cancel_right₀ (by positivity : (e:ℝ)^2 ≠ 0)]

set_option maxHeartbeats 600000 in
lemma piece_le (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r)
    (b : ℕ → ℂ) (hz : z ∈ ys) (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (ht : WattEnergy.Allowance p.large T) :
    ‖p.pieceSum η σ b d hr hs z e‖^2 ≤
      p.movedCost η T U (V/p.expand η) d r s e * p.norm2 d b := by
  let L := lower (p.level hr hs) e
  let Y : ℝ := s*p.C/e
  have hp := divisors_pos he
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr hp
  have hy : 0 < Y := div_pos (mul_pos (p.sp.trans (band_range p.sp hs).1) p.cp) he'
  obtain ⟨w⟩ := p.get_windows hr hs hη h hp
  let i := p.movedLeft w s η hσ hd he
  let j := p.movedRight w hd b
  have hu : i.U.area = U/(e:ℝ)^2 := w.one
  have hv : j.U.area = V/p.expand η := w.two
  have ha : i.σ.natAbs = p.mult d/e := p.multiplier_abs hσ he
  have hb : j.σ.natAbs = 1 := rfl
  have hm : Match i j (Y*L.root) := p.new_match hr hs hη hσ hd he h w b
  obtain ⟨hi,hj⟩ := p.new_fits s hη hσ hd he h w b
  rw [p.piece_eq w hr hs hη hσ hd he b hz]
  have hh := (p.movedWeight w hs hη hσ hd he b hz).arithmetic_le L
    ((e:ZMod p.k)⁻¹*p.res s) Y hy hm ht hi hj
  have hn := j.energy_nn
  have hc := mul_nonneg (i.cost_pos L).le (j.cost_pos L).le
  refine hh.trans ?_
  change (L.r:ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*
      (p.newScale hr hs e^2/(i.U.area*j.U.area))*(i.energy*j.energy)*(i.cost L*j.cost L)) ≤ _
  rw [hu,hv,scale_ratio he' (p.newScale_sq hr hs e)]
  have hu' := h.up
  have hv' := div_pos h.vp (one_pos.trans_le (p.expand_one hη))
  have h₁ := (p.trace_pos.trans_le (p.height_range hr hs).1).le
  calc
    _ ≤ (L.r:ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*(p.height r s/(U*(V/p.expand η)))*
      (p.box.window η/e*j.energy)*(i.cost L*j.cost L)) := by
        have hl : i.energy ≤ p.box.window η/e := p.moved_energy w s η hσ hd he
        gcongr
    _ = _ := by
      rw [price_eq i,price_eq j,ha,hb,hu,hv]
      change _ = (L.r:ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*(p.height r s/(U*(V/p.expand η)))*
        (p.box.window η/e)*(price L.q (p.mult d/e) i.M (U/(e:ℝ)^2) *
          price L.q 1 j.M (V/p.expand η)))*j.energy
      ring

end MovingKloosterman.Trial
end

/-! ### MoveSum -/

/-! Summation over all divisors with a common majorant. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

lemma move_cancel (E L M F G K : ℝ) (he : 0 < E) :
    (L*M/E)*(L*K*F*(E*G)) = L*M*(L*F*G)*K := by field_simp

set_option maxHeartbeats 600000 in
lemma moved_le (hη : 0 < η) (hr : r ∈ band p.R) (hs : s ∈ band p.S)
    (hu : 0 < U) (hv : 0 < V) (hd : d ∈ partA p.N p.a.natAbs)
    (he : e ∈ p.pieces d r) (T : ℝ) :
    p.movedCost η T U (V/p.expand η) d r s e ≤
      p.perLevel η T U V d * gfac (p.mult d) (p.modulus r s) := by
  have he₀ := divisors_pos he
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr he₀
  have h₁ := one_pos.trans_le (p.expand_one hη)
  have h₂ := p.rp
  have h₃ := p.trace_pos
  have h₄ := p.dual_pos
  have h₅ := one_pos.trans_le (fare_one p.level_pos h₄.le hu.le)
  have h₆ := one_pos.trans_le (fare_one p.level_pos (div_nonneg p.np.le (Nat.cast_nonneg d)) hv.le)
  have h₇ := p.box.window_pos η
  have h₈ := gcd_nn (p.mult d) (p.modulus r s)
  have h₉ := one_pos.trans_le (price_one (p.k*r*reduced s e) 1
    (div_nonneg p.np.le (Nat.cast_nonneg d)) (div_nonneg hv.le h₁.le))
  have hP := one_pos.trans_le (price_one (p.k*r*reduced s e) (p.mult d/e)
    (div_nonneg h₇.le he'.le) (div_nonneg hu.le (sq_nonneg (e:ℝ))))
  have hH := h₃.trans_le (p.height_range hr hs).1
  rw [movedCost,Nat.cast_mul]
  calc
    _ ≤ (p.k*(2*p.R))*((720*T^3*charge p.W (p.box.X^η))^2*
        ((8*traceSize p.C p.R p.S p.k)/(U*(V/p.expand η)))*
        (p.box.window η/e)*
          (p.expand η*gfac (p.mult d) (p.modulus r s)*
            fare (levelSize p.R p.S p.k) (dualSize p.C p.D p.S p.k) U*
            (e*fare (levelSize p.R p.S p.k) (p.N/d) V))) := by
      have hl := p.price_moved_left hη hr hs hd he hu
      have ht := p.price_moved_right hη hr hs he₀ hv d
      have hq := (p.height_range hr hs).2
      have hr' := (band_range p.rp hr).2
      gcongr
      · exact hl
      exact ht
    _ = _ := by
      rw [perLevel,p.expanded,mul_assoc _ (p.expand η * dualSize _ _ _ _ / e),move_cancel _ _ _ _ _ _ he']
      ring

lemma divisor_sum {ι : Type} (I : Finset ι) (f : ι → ℂ) {B : ℝ}
    (hc : (I.card:ℝ) ≤ T) (hb : 0 ≤ B) (h : ∀ i ∈ I, ‖f i‖^2 ≤ B) :
    ‖∑ i ∈ I, f i‖^2 ≤ T^2*B := by
  have he : ‖∑ i ∈ I, f i‖ ≤ T*Real.sqrt B := by
    refine (norm_sum_le ..).trans ?_
    refine (sum_le_sum (g:=fun _ => Real.sqrt B)
      (fun i hi => Real.le_sqrt_of_sq_le (h i hi))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  simpa only [mul_pow,Real.sq_sqrt hb] using pow_le_pow_left₀ (norm_nonneg _) he 2

theorem transform_moved (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys)
    (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V) (ht : WattEnergy.Allowance p.large T) :
    ‖p.transform η σ b d r s z‖^2 ≤
      (T^2*p.perLevel η T U V d*gfac (p.mult d) (p.modulus r s))*p.norm2 d b := by
  have hn : 0 ≤ p.norm2 d b := sum_nonneg fun _ _ => sq_nonneg _
  rw [p.shift hr hs η hσ hd b z,mul_assoc (T^2),mul_assoc (T^2)]
  apply divisor_sum _ _ (p.pieces_card hd r ht)
    (mul_nonneg (mul_nonneg (p.per_nn hη h.up h.vp T d) (gcd_nn ..)) hn)
  intro e he
  exact (p.piece_le hr hs hη hσ hd he b hz h ht).trans
    (mul_le_mul_of_nonneg_right (p.moved_le hη hr hs h.up h.vp hd he T) hn)

end MovingKloosterman.Trial
end

/-! ### MoveRows -/

/-! Application of an arbitrary level bound to the transformed rows. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MeasureTheory
open scoped ComplexConjugate

theorem pair_bound (hs : s ∈ band p.S) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b z, z ∈ ys → ‖p.transform η σ b d r s z‖^2 ≤ B*p.norm2 d b)
    (b : ℕ → ℂ) :
    ‖p.pairing η σ b d r s‖^2 ≤ (4*(p.D/p.k)^2*B)*p.norm2 d b := by
  let H := B*p.norm2 d b
  have hh : 0 ≤ H := mul_nonneg hB (sum_nonneg fun _ _ => sq_nonneg _)
  have he : ‖∫ z in ys, p.transform η σ b d r s z‖ ≤ Real.sqrt H * 2 := by
    refine (norm_setIntegral_le_of_norm_le_const (C:=Real.sqrt H)
      (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (fun _ hz => Real.le_sqrt_of_sq_le (h b _ hz))).trans_eq ?_
    rw [ys,Real.volume_real_Icc]
    norm_num
  rw [p.pairing_eq hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hh]
  unfold H
  ring

theorem row_bound (hs : s ∈ band p.S) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b z, z ∈ ys → ‖p.transform η σ b d r s z‖^2 ≤ B*p.norm2 d b) :
    p.row d r s (p.side η σ) ≤ 4*(p.D/p.k)^2*B := by
  let b := fun n => conj (p.side η σ (n*d) r s)
  have hn : p.norm2 d b = p.row d r s (p.side η σ) := by simp [b,norm2,row]
  have hp := p.row_nn d r s (p.side η σ)
  have he : ‖p.pairing η σ b d r s‖ = p.row d r s (p.side η σ) := by
    have hr' : p.pairing η σ b d r s = (p.row d r s (p.side η σ):ℂ) := by
      simp only [b,pairing,row,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
    rw [hr',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  have hh := p.pair_bound hs hB h b
  rw [he,hn,sq] at hh
  rcases hp.eq_or_lt with he'|hp'
  · rw [←he']
    exact mul_nonneg (by positivity) hB
  exact le_of_mul_le_mul_right hh hp'

end MovingKloosterman.Trial
end

/-! ### MoveGlobal -/

/-! Recover the real-parameter price with the shifted area conditions. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

lemma mult_tau (hd : d ∈ partA p.N p.a.natAbs) (ht : WattEnergy.Allowance p.large T) :
    tau (p.mult d) ≤ T := ht.divisors _ (p.mult_pos hd) (p.mult_le hd)

lemma total_bound {B : ℝ} (hd : d ∈ partA p.N p.a.natAbs) (ht : WattEnergy.Allowance p.large T)
    (hB : 0 ≤ B)
    (h : ∀ r ∈ band p.R, ∀ s ∈ band p.S, ∀ b z, z ∈ ys →
      ‖p.transform η σ b d r s z‖^2 ≤ (B*gfac (p.mult d) (p.modulus r s))*p.norm2 d b) :
    p.totalMass d (p.side η σ) ≤ 4*(p.D/p.k)^2*(B*(4*T^2*p.k*(p.R*p.S))) := by
  have hh := common_sum (p.mult_pos hd) p.e.hk p.rp p.sp (p.mult_tau hd ht)
  rw [p.rows_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh hB) (by positivity))
  simp only [mul_sum]
  exact sum_le_sum fun r hr => sum_le_sum fun s hs => p.row_bound hs
    (mul_nonneg hB (gcd_nn ..)) (h r hr s hs)

theorem moved_cost (hη : 0 < η) (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V) (ht : WattEnergy.Allowance p.large T) :
    p.totalMass d (p.side η σ) ≤ planeConstant p.W * (T^10*(p.box.X^η)^7) *
      planeCost p.C p.D p.N p.R p.S p.k d U V := by
  refine (p.total_bound hd ht (mul_nonneg (sq_nonneg T) (p.per_nn hη h.up h.vp T d))
    (fun r hr s hs b z hz => p.transform_moved hr hs hη hσ hd b hz h ht)).trans_eq ?_
  rw [mul_assoc (T^2),←mul_assoc,mul_comm _ (T^2),mul_assoc (T^2),p.per_eq]
  ring

lemma plane_finish {C : ℝ} (hη : 0 < η) (hd : d ∈ partA p.N p.a.natAbs)
    (ht : WattEnergy.Allowance p.large T)
    (h : ∀ σ : ℤ, |σ| = 1 → p.totalMass d (p.side η σ) ≤
      planeConstant p.W * (T^10*(p.box.X^η)^7) * C)
    (hc : C ≤ 64*p.budget d) :
    p.totalMass d p.original ≤ totalConstant p.W η * ((T^2)^8*(p.box.X^η)^7) * p.budget d := by
  have hs : Allowance (4*p.box.X) T :=
    ⟨ht.one,fun _ h₁ h₂ => ht.divisors _ h₁ (h₂.trans p.large_enough),
      fun _ h₁ h₂ => ht.logarithms _ h₁ (h₂.trans p.large_enough)⟩
  let L := (T^2)^8*(p.box.X^η)^7
  have h₁ := one_le_pow₀ (Real.one_le_rpow p.box.hX hη.le) (n:=7)
  have h₂ : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ ht.one)) h₁
  have ht₀ := ht.pos
  have h₃ : T^5 ≤ L := by
    unfold L
    rw [←pow_mul]
    exact (pow_le_pow_right₀ ht.one (by decide : (5:ℕ) ≤ 2*8)).trans
      (le_mul_of_one_le_right (by positivity) h₁)
  have h₄ : T^10*(p.box.X^η)^7 ≤ L := by
    unfold L
    rw [←pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht.one (by decide))
      (zero_le_one.trans h₁)
  have h₅ := (zero_le_one.trans ht.one)
  have h₆ := (zero_le_one.trans h₁)
  have hp := one_pos.trans_le h₂
  have hpn := constant_nn p.W
  have hz : ∀ σ : ℤ, |σ| = 1 → p.totalMass d (p.side η σ) ≤ planeConstant p.W*64*L*p.budget d := by
    intro σ hσ
    refine (h σ hσ).trans ?_
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hpn)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (prize_nn p.e d))).trans_eq ?_
    unfold budget
    ring
  refine (p.settle hη hs hd hz).trans (mul_le_mul_of_nonneg_right ?_ (prize_nn p.e d))
  unfold totalConstant
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p.W 0)),hp,
    le_mul_of_one_le_right (sq_nonneg (tailCost p.W η)) h₂]

theorem move_fit (hη : 0 < η) (hd : d ∈ partA p.N p.a.natAbs)
    (h : MoveFits p.C p.D p.N p.R p.S p.a p.k d) (ht : WattEnergy.Allowance p.large T) :
    p.totalMass d p.original ≤ totalConstant p.W η * ((T^2)^8*(p.box.X^η)^7) * p.budget d := by
  obtain ⟨U,V,hc,h⟩ := h
  exact p.plane_finish hη hd ht (fun _ hσ => p.moved_cost hη hσ hd hc ht) h

end MovingKloosterman.Trial
end
