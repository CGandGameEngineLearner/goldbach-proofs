import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Short
-- SPDX-License-Identifier: Apache-2.0

/-! ### Selector -/

/-! A smooth selector of one numerator, a partition on the d-lattice,
and a cutoff matching the positive Kuznetsov test. -/

noncomputable section
namespace WattSum.Probe
open WattSpec Erdos287 Erdos287.ClassicalDI
open scoped ContDiff Topology

variable {m n : ℕ} {x y z : ℝ}

def select (n : ℕ) (x : ℝ) : ℂ := WattSpec.cut (16 * ((n:ℝ) * (x-1)))

lemma select_smooth (n : ℕ) : ContDiff ℝ ∞ (select n) :=
  cut_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 16 * ((n:ℝ)*(x-1))))

lemma select_hit (n : ℕ) : select n 1 = 1 := cut_one (by norm_num)

lemma select_support (hn : 1 ≤ n) : Supported (select n) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  intro t ht
  apply cut_zero
  rintro ⟨ha,hb⟩
  rcases ht with hl|hr
  · nlinarith only [h,ha,mul_lt_mul_of_pos_left hl (one_pos.trans_le h)]
  · nlinarith only [h,hb,mul_lt_mul_of_pos_left hr (one_pos.trans_le h)]

lemma select_miss (hn : 1 ≤ n) (he : m ≠ n) : select n ((m:ℝ)/n) = 0 := by
  apply cut_zero
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  rintro ⟨ha,hb⟩
  rcases lt_or_gt_of_ne he with h|h
  · have hx : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith
  · have hx : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    linarith

def ramp (t : ℝ) := Real.smoothTransition (5*t - 4)
def cell (t : ℝ) : ℝ := ramp t - ramp (t-1)

lemma ramp_off (hx : x ≤ 4/5) : ramp x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma ramp_on (hx : 1 ≤ x) : ramp x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cell_smooth : ContDiff ℝ ∞ cell := by
  have h : ContDiff ℝ ∞ ramp := Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 5*t - 4))
  exact h.sub (h.comp (contDiff_id.sub contDiff_const))

lemma cell_lo (hx : x ≤ 4/5) : cell x = 0 := by
  rw [cell,ramp_off hx,ramp_off (by linarith),sub_zero]

lemma cell_hi (hx : 2 ≤ x) : cell x = 0 := by
  rw [cell,ramp_on (by linarith),ramp_on (by linarith),sub_self]

lemma cell_pair (hx : 0 ≤ x) (hx' : x ≤ 1) : cell x + cell (x+1) = 1 := by
  rw [cell,cell,ramp_off (show x-1 ≤ 4/5 by linarith),ramp_on (show 1 ≤ x+1 by linarith),add_sub_cancel_right]
  ring

def gate (z : ℝ) : ℝ := if 0 < z then Tests.density (-Real.log z) / z else 0

lemma gate_support (hz : gate z ≠ 0) : 4/5 ≤ z ∧ z ≤ 5/4 := by
  have hp : 0 < z := by by_contra h; exact hz (ite_eq_right h)
  have ht : Tests.density (-Real.log z) ≠ 0 := fun h => hz (by rw [gate,ite_eq_left hp,h,zero_div])
  obtain ⟨ha,hb⟩ := Tests.density_support ht
  have h₁ := Real.add_one_le_exp (Real.log z)
  have h₂ := Real.add_one_le_exp (-Real.log z)
  rw [Real.exp_log hp] at h₁
  rw [Real.exp_neg,Real.exp_log hp] at h₂
  refine ⟨by linarith,?_⟩
  have hv : 4/5 ≤ z⁻¹ := by linarith
  have hw := mul_le_mul_of_nonneg_right hv hp.le
  rw [inv_mul_cancel₀ hp.ne'] at hw
  linarith

def panel (n : ℕ) (p : Space) :=
  (gate p.2.2 : ℂ) * select 1 p.1 * (cell (p.2.1 / p.2.2) : ℂ) *
    wave ((n:ℝ)*(p.2.1 / p.2.2))

lemma active {p : Space} (h : panel n p ≠ 0) :
    p.1 ∈ Set.Icc (1/2:ℝ) (5/2) ∧ p.2.1 ∈ Set.Icc (1/2:ℝ) (5/2) ∧
    p.2.2 ∈ Set.Icc (1/2:ℝ) (5/2) := by
  have hz : gate p.2.2 ≠ 0 := fun hh => h (by simp [panel,hh])
  have hx : select 1 p.1 ≠ 0 := fun hh => h (by simp [panel,hh])
  have hy : cell (p.2.1 / p.2.2) ≠ 0 := fun hh => h (by simp [panel,hh])
  obtain ⟨hu,hv⟩ := gate_support hz
  have hp : 0 < p.2.2 := by linarith
  have hlo := (lt_div_iff₀ hp).mp (lt_of_not_ge (fun h => hy (cell_lo h)))
  have hhi := (div_lt_iff₀ hp).mp (lt_of_not_ge (fun h => hy (cell_hi h)))
  exact ⟨⟨le_of_not_gt (fun h => hx (select_support le_rfl _ (.inl h))),
    le_of_not_gt (fun h => hx (select_support le_rfl _ (.inr h)))⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma panel_compact (n : ℕ) : HasCompactSupport (panel n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)) (fun _ h => active h)

lemma panel_box (n : ℕ) : InBox (pinned (panel n)) := by
  intro r s x y z h
  by_contra he
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,⟨hu,hv⟩⟩ := active (p:=(x,y,z)) (n:=n) he
  dsimp only at *
  rcases h with h|h|h|h|h|h <;> linarith

lemma gate_smooth : ContDiff ℝ ∞ gate := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have h : ContDiffAt ℝ ∞ (fun z => Tests.density (-Real.log z) / z) x :=
      ((Tests.density_contDiff.contDiffAt).comp x
        (Real.contDiffAt_log.mpr hx.ne').neg).div contDiffAt_id hx.ne'
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with z hz
    exact ite_eq_left hz
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show x < 4/5 by linarith)] with z hz
  exact by_contra fun h => (not_lt.mpr (gate_support h).1) hz

lemma panel_smooth (n : ℕ) : ContDiff ℝ ∞ (panel n) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < p.2.2
  · have hz : ContDiffAt ℝ ∞ (fun p : Space => p.2.2) p := by fun_prop
    have ht : ContDiffAt ℝ ∞ (fun p : Space => p.2.1 / p.2.2) p :=
      ContDiffAt.div (by fun_prop) hz hp.ne'
    have hg := Complex.ofRealCLM.contDiff.contDiffAt.comp p (gate_smooth.contDiffAt.comp p hz)
    have hs : ContDiffAt ℝ ∞ (fun p : Space => select 1 p.1) p :=
      (select_smooth 1).contDiffAt.comp p contDiffAt_fst
    have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp p (cell_smooth.contDiffAt.comp p ht)
    have hw := smooth_wave.contDiffAt.comp p ((contDiffAt_const (c:=(n:ℝ))).mul ht)
    exact ((hg.mul hs).mul hc).mul hw
  apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
  have hh : Continuous (fun p : Space => p.2.2) := by fun_prop
  filter_upwards [hh.continuousAt.eventually
    (gt_mem_nhds (show p.2.2 < 1/2 by linarith))] with x hx
  exact by_contra fun h => (not_lt.mpr (active h).2.2.1) hx

structure Chosen {B : ℕ → ℝ} (a : Data B) (n : ℕ) : Prop where
  sign : a.sign = 1
  left : a.left = select 1
  right : a.right = select n
  test : a.test = pinned (panel n)

theorem choose_probe (hn : 1 ≤ n) : ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧
    ∃ a : Data B, Chosen a n := by
  obtain ⟨B,hB,a,hs,hl,hr,ht⟩ := assemble (panel_smooth n) (panel_compact n)
    (panel_box n) (select_smooth 1) (select_support le_rfl) (select_smooth n) (select_support hn)
  exact ⟨B,hB,a,hs,hl,hr,ht⟩

end WattSum.Probe
end

/-! ### ResidueCell -/

/-! Each residue receives total weight exactly one. This includes modulus one. -/

noncomputable section
namespace WattSum.Probe
open Finset WattSpec WattEnergy MaynardPascadi.Smooth
open Goldbach.Dyadic2k.HighModulus
open scoped Classical SchwartzMap

variable {m n d : ℕ} {D : ℝ}

def fibre (x : ZMod m) (l H : ℕ) :=
  (Icc l H).filter fun d : ℕ => (d : ZMod m) = x

lemma two_points [NeZero m] (x : ZMod m) {H : ℕ} (hH : 2*m ≤ H) :
    ({x.val,x.val+m} : Finset ℕ) ⊆ fibre x 0 H := by
  intro d hd
  have h := ZMod.val_lt x
  rw [fibre,mem_filter,mem_Icc]
  rcases mem_insert.mp hd with rfl|hd
  · exact ⟨⟨Nat.zero_le _,by omega⟩,ZMod.natCast_zmod_val x⟩
  rw [mem_singleton.mp hd,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
  exact ⟨⟨Nat.zero_le _,by omega⟩,rfl⟩

lemma two_cover [NeZero m] (x : ZMod m) (hx : (d : ZMod m) = x)
    (h : d < 2*m) : d ∈ ({x.val,x.val+m} : Finset ℕ) := by
  have hv := congrArg ZMod.val hx
  rw [ZMod.val_natCast] at hv
  by_cases hd : d < m
  · rw [Nat.mod_eq_of_lt hd] at hv
    exact mem_insert.mpr (.inl hv)
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hd),Nat.mod_eq_of_lt (by omega)] at hv
  exact mem_insert.mpr (.inr (mem_singleton.mpr (by omega)))

lemma cell_sum [NeZero m] (x : ZMod m) {H : ℕ} (hH : 2*m ≤ H) :
    ∑ d ∈ fibre x 1 H, (cell ((d:ℝ)/m) : ℂ) = 1 := by
  have hm := NeZero.pos m
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₁ : fibre x 1 H ⊆ fibre x 0 H :=
    filter_subset_filter _ (Icc_subset_Icc (by decide) le_rfl)
  rw [sum_subset h₁,← sum_subset (two_points x hH)]
  · have he : x.val ≠ x.val+m := by omega
    rw [sum_insert (by simpa using he : x.val ∉ ({x.val+m} : Finset ℕ)),sum_singleton,
      Nat.cast_add,add_div,div_self hp.ne',←Complex.ofReal_add,
      cell_pair (by positivity) ((div_le_one hp).mpr (Nat.cast_le.mpr (ZMod.val_lt _).le)),
      Complex.ofReal_one]
  · intro d hd he
    have hd' : 2*m ≤ d := le_of_not_gt fun h => he (two_cover x (mem_filter.mp hd).2 h)
    rw [cell_hi ((le_div_iff₀ hp).mpr (by exact_mod_cast hd')),Complex.ofReal_zero]
  intro d hd he
  have hz : d = 0 := by
    by_contra h
    obtain ⟨hr,hx⟩ := mem_filter.mp hd
    exact he (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,(mem_Icc.mp hr).2⟩,hx⟩)
  rw [hz,Nat.cast_zero,zero_div,cell_lo (by norm_num),Complex.ofReal_zero]

lemma wave_residue [NeZero m] (x : ZMod m) (hx : (d:ZMod m) = x) (n : ℕ) :
    wave ((n:ℝ)*(d/m)) = ZMod.stdAddChar ((n:ZMod m)*x) := by
  rw [←hx,←Nat.cast_mul,←Int.cast_natCast (R:=ZMod m) (n*d),stdAddChar_intCast_eq_e]
  rw [Int.cast_natCast,Nat.cast_mul,mul_div_assoc]
  rfl

theorem cell_complete [NeZero m] (hH : 2*(m:ℝ) ≤ 3*D) (n : ℕ)
    (f : 𝓢(ℝ,ℂ)) (A : ℂ) (hf : ∀ d : ℕ, f (d/D) =
      A * (cell ((d:ℝ)/m) : ℂ) * wave ((n:ℝ)*(d/m))) :
    strip D m 1 n f = A * kloostermanSum m n n := by
  have hu : 2*m ≤ ⌊3*D⌋₊ := Nat.le_floor (by exact_mod_cast hH)
  rw [strip_group (Nat.coprime_one_left _),kloostermanSum,mul_sum]
  apply sum_congr rfl
  intro x hx
  simp only [Nat.cast_one,one_mul,←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime,
    ZMod.inv_one,Int.cast_natCast]
  have he : (∑ d ∈ fibre (x:ZMod m) 1 ⌊3*D⌋₊, f ((d:ℝ)/D)) =
      A * ZMod.stdAddChar ((n:ZMod m)*(x:ZMod m)) := by
    rw [←mul_one (A * ZMod.stdAddChar _),←cell_sum (x:ZMod m) hu,mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [hf,wave_residue (x:ZMod m) (mem_filter.mp hd).2]
    ring
  unfold fibre at he
  rw [he,AddChar.map_add_eq_mul]
  ring

end WattSum.Probe
end

/-! ### SingleRow -/

/-! Isolating one complete Kloosterman sum in each column. -/

noncomputable section
namespace WattSum.Probe
open Finset WattSpec WattEnergy Goldbach.Dyadic2k.HighModulus
open scoped Classical

variable {C : ℝ} {q n m c : ℕ} {B : ℕ → ℝ} {a : Data B}

def diagonal (hq : 0 < q) (hn : 0 < n) (hc : 1 ≤ C) : Box :=
  ⟨1,q,1,n,C,q*C,le_rfl,by exact_mod_cast hq,le_rfl,by exact_mod_cast hn,hc,
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) hc⟩

def spot (q : ℕ) : Table := fun r s => if r = 1 ∧ s = q then 1 else 0

variable (hq : 0 < q) (hn : 0 < n) (hc : 1 ≤ C)

lemma at_diagonal : 1 ∈ (diagonal hq hn hc).rows ∧ q ∈ (diagonal hq hn hc).cols 1 := by
  constructor
  · simp [Box.rows,diagonal]
  · rw [Box.cols,mem_filter,mem_Icc]
    exact ⟨⟨by simp [diagonal],Nat.le_floor (by simp only [diagonal]; linarith)⟩,
      Nat.coprime_one_left _⟩

lemma spot_sum {E : Type*} [AddCommMonoid E] (f : ℕ → ℕ → E) (z : E)
    (h₁ : f 1 q = z) (h₂ : ∀ r s, ¬(r = 1 ∧ s = q) → f r s = 0) :
    (∑ r ∈ (diagonal hq hn hc).rows, ∑ s ∈ (diagonal hq hn hc).cols r, f r s) = z := by
  obtain ⟨hr,hs⟩ := at_diagonal hq hn hc
  rw [sum_eq_single_of_mem 1 hr]
  · rw [sum_eq_single_of_mem q hs]
    · exact h₁
    exact fun s _ h => h₂ _ _ (fun h' => h h'.2)
  exact fun r _ h => sum_eq_zero fun s _ => h₂ _ _ (fun h' => h h'.1)

lemma spot_mass : (diagonal hq hn hc).mass (spot q) = 1 := by
  unfold Box.mass
  apply spot_sum hq hn hc
  · simp [spot]
  · intro r s h
    simp [spot,h]

lemma select_gamma (ha : Chosen a n) (hm : 0 < m) :
    (diagonal hq hn hc).gamma a m = if m = n then 1 else 0 := by
  rw [Box.gamma,ha.left,ha.right,sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hm.ne')]
  · simp only [diagonal,Nat.cast_one,div_one,select_hit,one_mul,Nat.div_one]
    by_cases he : m = n
    · rw [ite_eq_left he,he,div_self (by positivity),select_hit]
    rw [ite_eq_right he,select_miss hn he]
  intro u hu h
  have he := select_miss (n:=1) le_rfl h
  rw [Nat.cast_one] at he
  dsimp only [diagonal]
  rw [he,zero_mul]

lemma chosen_inner (ha : Chosen a n) :
    (diagonal hq hn hc).form a (spot q) = (diagonal hq hn hc).inner a n 1 q := by
  refine spot_sum hq hn hc (fun r s => spot q r s * (diagonal hq hn hc).entry a r s)
    _ ?_ (by intro r s h; simp [spot,h])
  rw [show spot q 1 q = 1 from ite_eq_left ⟨rfl,rfl⟩,one_mul,Box.entry]
  have hn' : n ∈ Icc 1 ⌊3*(diagonal hq hn hc).U*(diagonal hq hn hc).V⌋₊ :=
    mem_Icc.mpr ⟨hn,Nat.le_floor (by simp only [diagonal]; linarith)⟩
  rw [sum_eq_single_of_mem n hn']
  · rw [select_gamma hq hn hc ha hn,ite_eq_left rfl,one_mul]
  intro m hm h
  rw [select_gamma hq hn hc ha (mem_Icc.mp hm).1,ite_eq_right h,zero_mul]

def target (q n c : ℕ) (C : ℝ) :=
  if h : q*c ≠ 0 then
    let _ : NeZero (q*c) := ⟨h⟩
    (gate ((c:ℝ)/C) : ℂ) * kloostermanSum (q*c) n n
  else 0

include hq hc
lemma chosen_slice (ha : Chosen a n) (hu : 0 < c) (d : ℕ) :
    a.slice 1 q 1 (c/C) (d/((q:ℝ)*C)) =
    (gate (c/C) : ℂ) * cell ((d:ℝ)/(q*c:ℕ)) * wave (n*((d:ℝ)/(q*c:ℕ))) := by
  have hp := one_pos.trans_le hc
  have he : d/((q:ℝ)*C)/(c/C) = (d:ℝ)/(q*c:ℕ) := by
    push_cast
    field_simp
  rw [Data.slice_apply,ha.test,pinned,panel]
  simp only [select_hit,mul_one,he]

lemma one_column (ha : Chosen a n) (hu : 0 < c) :
    strip (q*C) (q*c) 1 n (a.slice 1 q 1 (c/C)) = target q n c C := by
  have hm := Nat.mul_pos hq hu
  let _ : NeZero (q*c) := ⟨hm.ne'⟩
  rw [target,dite_eq_left hm.ne']
  by_cases hz : gate (c/C) = 0
  · rw [hz,Complex.ofReal_zero,zero_mul,strip]
    exact sum_eq_zero fun d _ => by rw [chosen_slice hq hc ha hu,hz]; simp
  have hp := one_pos.trans_le hc
  have hv := (div_le_iff₀ hp).mp (gate_support hz).2
  have hh : 2 * (↑(q*c:ℕ):ℝ) ≤ 3*(q*C) := by
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg q),mul_nonneg (Nat.cast_nonneg q) hp.le]
  exact cell_complete hh n _ _ (chosen_slice hq hc ha hu)

theorem chosen_row (ha : Chosen a n) :
    (diagonal hq hn hc).form a (spot q) = ∑ c ∈ Icc 1 ⌊3*C⌋₊, target q n c C := by
  rw [chosen_inner hq hn hc ha,Box.inner,Box.N]
  dsimp only [diagonal]
  rw [one_mul,div_self (by positivity),ha.sign,one_mul]
  apply sum_congr rfl
  intro c h
  exact one_column hq hc ha (mem_Icc.mp h).1

end WattSum.Probe
end

/-! ### Diagonal -/

/-! Testing the issued form recovers the geometric side of the positive
Kuznetsov test without a tail or an approximation. -/

noncomputable section
namespace WattSum.Probe
open Finset WattSpec WattMean Erdos287 Erdos287.ClassicalDI
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {C Y : ℝ} {q n c : ℕ} {B : ℕ → ℝ} {a : Data B}

def stretch (q n : ℕ) := 4000 * Real.pi * n / q

lemma stretch_pos (hq : 0 < q) (hn : 0 < n) : 0 < stretch q n := by
  unfold stretch
  positivity

lemma stretch_lower (hq : 0 < q) (hn : 0 < n) (hy : (q:ℝ) ≤ Y) : 1 ≤ stretch q n * Y := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (stretch_pos hq hn).le)
  rw [stretch,div_mul_cancel₀ _ (by positivity)]
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hn'

lemma gate_physical (hq : 0 < q) (hn : 0 < n) (hy : 1 ≤ Y) (hu : 0 < c) :
    gate (c / (stretch q n * Y)) =
      Tests.phi Y (4*Real.pi*n / (↑(q*c:ℕ):ℝ)) / (c/(stretch q n*Y)) := by
  have hy0 := one_pos.trans_le hy
  have h₁ : (0:ℝ) < c/(stretch q n*Y) := by have := stretch_pos hq hn; positivity
  have h₂ : (0:ℝ) < 4*Real.pi*n/(↑(q*c:ℕ):ℝ) := by positivity
  rw [gate,ite_eq_left h₁,Tests.phi,ite_eq_left h₂,
    ←Real.log_mul h₂.ne' (by positivity),←Real.log_inv]
  congr 3
  unfold stretch
  push_cast
  field_simp
  ring

lemma target_geom (hq : 0 < q) (hn : 0 < n) (hy : 1 ≤ Y) (c : ℕ) :
    target q n c (stretch q n*Y) = (↑((q:ℝ)*(stretch q n*Y)):ℂ) *
      geomTerm 1 q c 1 (Tests.logTest Y hy).physical n n := by
  by_cases hu : c = 0
  · simp [hu,target,geomTerm]
  have hc := Nat.pos_of_ne_zero hu
  have hm := Nat.mul_pos hq hc
  let _ : NeZero (q*c) := ⟨hm.ne'⟩
  rw [target,dite_eq_left hm.ne',geomTerm,
    dite_eq_left (show Nat.Coprime 1 (q*c) ∧ q*c ≠ 0 from ⟨Nat.coprime_one_left _,hm.ne'⟩)]
  simp only [Nat.cast_one,Real.sqrt_one,mul_one,Real.sqrt_mul_self (Nat.cast_nonneg n),
    Tests.logTest_physical,←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime,ZMod.inv_one,Int.cast_one,one_mul]
  rw [gate_physical hq hn hy hc]
  have hz := stretch_pos hq hn
  have hy0 := one_pos.trans_le hy
  have hv : (↑(stretch q n):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hw : (Y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

theorem geometric (hq : 0 < q) (hn : 0 < n) (hy : (q:ℝ) ≤ Y)
    (ha : Chosen a n) :
    (diagonal hq hn (stretch_lower hq hn hy)).form a (spot q) =
      (↑((q:ℝ)*(stretch q n*Y)):ℂ) *
      geom 1 q 1 (Tests.logTest Y ((show (1:ℝ) ≤ q by exact_mod_cast hq).trans hy)).physical n n := by
  let C := stretch q n*Y
  have hc : 1 ≤ C := stretch_lower hq hn hy
  have hc0 := one_pos.trans_le hc
  have hy' := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans hy
  let g := Tests.logTest Y hy'
  have hp : (↑((q:ℝ)*C):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [chosen_row hq hn hc ha,geom,tsum_eq_sum (s:=Icc 1 ⌊3*C⌋₊),mul_sum]
  · exact sum_congr rfl fun c _ => target_geom hq hn hy' _
  intro c hu
  apply (mul_eq_zero.mp _).resolve_left hp
  rw [←target_geom hq hn hy']
  by_cases hc' : c = 0
  · simp [target,hc']
  have he : gate (c/C) = 0 := by
    by_contra h
    have ht := (div_le_iff₀ hc0).mp (gate_support h).2
    exact hu (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hc',Nat.le_floor (by linarith)⟩)
  rw [target,dite_eq_left (Nat.mul_pos hq (Nat.pos_of_ne_zero hc')).ne',he,
    Complex.ofReal_zero,zero_mul]

end WattSum.Probe
end

/-! ### DiagonalGrowth -/

/-! In the single-frequency specialization the penalty in the issued
statement bounds a positive test at exponent 7/32. -/

noncomputable section
namespace WattSum.Probe
open Erdos287 Erdos287.ClassicalDI
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Filter

variable {q n : ℕ} {C Y ε K : ℝ} {B : ℕ → ℝ} {a : Data B}

def rate : ℝ := 7/32
lemma rate_pos : 0 < rate := by unfold rate; norm_num

lemma penalty_cap (p : Box) : p.penalty ≤ 2 * (p.C^rate)^2 := by
  have hc := p.cp
  have hr : 1 ≤ p.R^2 * p.S * p.Y :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.hr) p.hs) p.oneY
  have hp : 1 + p.C^2 / (p.R^2*p.S*p.Y) ≤ 2 * p.C^2 := by
    linarith only [div_le_self (sq_nonneg p.C) hr,one_le_pow₀ (n:=2) p.hc]
  refine le_trans (Real.rpow_le_rpow (by positivity) hp rate_pos.le) ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hc.le,
    ←Real.rpow_mul_natCast hc.le,mul_comm (↑(2:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
    (by norm_num) (by norm_num)) (by positivity)

def amount (q n : ℕ) : ℝ := (q:ℝ)^2*n + 2*q*(1+(q:ℝ))*(q+(n:ℝ))

lemma amount_pos (hq : 0 < q) (hn : 0 < n) : 0 < amount q n := by
  unfold amount
  positivity

lemma diag_budget (hq : 0 < q) (hn : 0 < n) (hc : 1 ≤ C) :
    Real.sqrt (diagonal hq hn hc).budget ≤ C * C^rate * Real.sqrt (amount q n) := by
  have hp := penalty_cap (diagonal hq hn hc)
  have h₀ := one_pos.trans_le hc
  have ha := amount_pos hq hn
  have hv : 1 ≤ (C^rate)^2 := one_le_pow₀ (Real.one_le_rpow hc rate_pos.le)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt ha.le]
  unfold Box.budget
  simp only [Box.N,diagonal,mul_one,one_mul] at hp ⊢
  calc
    _ ≤ (q*C)^2*(n:ℝ)*(C^rate)^2 +
      2*(C^rate)^2*C*q*(C+q*C)*(q+(n:ℝ)) := by
      refine add_le_add (le_mul_of_one_le_right (by positivity) hv) ?_
      gcongr
    _ = _ := by unfold amount; ring

lemma diag_power (hq : 0 < q) (hn : 0 < n) (hc : 1 ≤ C) (ε : ℝ) :
    (diagonal hq hn hc).X^(ε/2) = ((q:ℝ)^2*n)^(ε/2) * C^ε := by
  have h₀ := one_pos.trans_le hc
  rw [show (diagonal hq hn hc).X = ((q:ℝ)^2*n)*C^2 by unfold Box.X diagonal; ring,
    Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul h₀.le]
  push_cast
  rw [show 2*(ε/2) = ε by ring]

def testGeom (q n : ℕ) (Y : ℝ) :=
  geom 1 q 1 (fun x => (Tests.phi Y x : ℂ)) n n

lemma testGeom_eq (q n : ℕ) (hy : 1 ≤ Y) :
    testGeom q n Y = geom 1 q 1 (Tests.logTest Y hy).physical n n := by
  rw [show (Tests.logTest Y hy).physical = _ from funext (Tests.logTest_physical Y hy)]
  rfl

def factor (q n : ℕ) (K ε : ℝ) :=
  K * ((q:ℝ)^2*n)^(ε/2) * Real.sqrt n * Real.sqrt (amount q n) * (stretch q n)^(rate+ε)

lemma factor_pos (hq : 0 < q) (hn : 0 < n) (hk : 0 < K) (ε : ℝ) :
    0 < factor q n K ε := by
  have := amount_pos hq hn
  have := stretch_pos hq hn
  unfold factor
  positivity

lemma diag_bound (hq : 0 < q) (hn : 0 < n) (hy : (q:ℝ) ≤ Y)
    (ha : Chosen a n) (hk : 0 < K)
    (hb : (diagonal hq hn (stretch_lower hq hn hy)).bound K (ε/2) a (spot q)) :
    ‖testGeom q n Y‖ ≤ factor q n K ε * Y^(rate+ε) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hy' := hq'.trans hy
  have hc := stretch_lower hq hn hy
  have hy0 := one_pos.trans_le hy'
  have hr := stretch_pos hq hn
  have hc0 := one_pos.trans_le hc
  have he : (diagonal hq hn hc).N = n := by simp [Box.N,diagonal]
  rw [Box.bound,geometric hq hn hy ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),←testGeom_eq q n hy',spot_mass,Real.sqrt_one,mul_one,
    diag_power,he] at hb
  apply le_of_mul_le_mul_left _ hc0
  calc
    _ ≤ ((q:ℝ)*(stretch q n*Y)) * ‖testGeom q n Y‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc0.le hq') (norm_nonneg _)
    _ ≤ _ := hb
    _ ≤ K * (((q:ℝ)^2*n)^(ε/2) * (stretch q n*Y)^ε) * Real.sqrt n *
        ((stretch q n*Y) * (stretch q n*Y)^rate * Real.sqrt (amount q n)) :=
      mul_le_mul_of_nonneg_left (diag_budget hq hn hc) (by positivity)
    _ = _ := by
      rw [factor,←mul_assoc, mul_assoc _ (stretch q n ^ _) (Y^_),←Real.mul_rpow hr.le hy0.le,
        Real.rpow_add hc0]
      ring

theorem geometric_growth (h : Issued) (hq : 0 < q) (hn : 0 < n) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y in atTop, ‖testGeom q n Y‖ ≤ K * Y^(rate+ε) := by
  obtain ⟨B,hB,a,ha⟩ := choose_probe hn
  obtain ⟨K,hK,hk⟩ := restate.mp h (ε/2) (by positivity) B hB
  refine ⟨_,factor_pos hq hn hK ε,?_⟩
  filter_upwards [eventually_ge_atTop (q:ℝ)] with Y hy
  exact diag_bound hq hn hy ha hK (hk _ trivial a _)

end WattSum.Probe
end

/-! ### ProbeMass -/

/-! From the original inequality to growth estimates for every positive
Fourier mode of the exceptional spectrum. -/

noncomputable section
namespace WattSum.Probe
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MaassPoincare SpectralProbe ExchangeBudget IntervalMean WattMean
open MeasureTheory DIBilinear Filter
open scoped ComplexConjugate

variable {q n : ℕ} {Y ε : ℝ}

lemma singleton_pos (hn : 0 < n) : ∀ m ∈ ({n} : Finset ℕ), 0 < m := by simpa

def signal (hq : 0 < q) (hn : 0 < n) (Y : ℝ) :=
  surfaceMass hq Y (natCarrier {n}) (natCoefficient (fun _ => 1))
    (natCarrier_nonzero _ (singleton_pos hn))

lemma single_signal (hq : 0 < q) (hn : 0 < n) (hy : 1 ≤ Y) :
    signal hq hn Y ≤ 16 * (WattMean.panel Y n q 1 + ‖testGeom q n Y‖) := by
  have hl : ∀ m ∈ ({n} : Finset ℕ), (m:ℝ) ≤ 2*n := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith
  have h := one_level ⟨q,hq⟩ (Nat.cast_pos.mpr hn) hy (natCarrier {n})
    (natCoefficient (fun _ => 1)) (positive_at (singleton_pos hn))
    (natCarrier_length _ hl) (natCarrier_nonzero _ (singleton_pos hn))
  rw [raw_formula hq hy (fun _ => 1) (singleton_pos hn),coefficientMass,natCoefficient_energy] at h
  rw [signal,testGeom_eq q n hy]
  simpa only [Finset.sum_singleton,norm_one,one_pow,WattMean.raw,map_one,one_mul] using! h

def lead (q n : ℕ) : ℝ := 2 * Real.exp 301200 * (1+2^rate/rate) *
    10000000000000 * (1+(n:ℝ)/q)

lemma lead_pos (q n : ℕ) : 0 < lead q n := by
  have := rate_pos
  unfold lead
  positivity

lemma panel_le (hy : 1 ≤ Y) (he : 0 < ε) (q n : ℕ) :
    WattMean.panel Y n q 1 ≤ lead q n * Y^(rate+ε) := by
  have hy0 := one_pos.trans_le hy
  have hr := rate_pos
  have h : 1 + Real.log (2*Y) ≤ (1+2^rate/rate)*Y^(rate+ε) := by
    calc
      _ ≤ Y^rate + (2*Y)^rate/rate := add_le_add (Real.one_le_rpow hy hr.le)
        (Real.log_le_rpow_div (by positivity) hr)
      _ = (1+2^rate/rate)*Y^rate := by rw [Real.mul_rpow (by norm_num) hy0.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy
        (le_add_of_nonneg_right he.le)) (by positivity)
  unfold WattMean.panel lead
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.exp 301200))
      (by norm_num : (0:ℝ) ≤ 10000000000000)) (by positivity : 0 ≤ 1+(n:ℝ)/q)).trans_eq
        (by ring)

theorem signal_growth (h : Issued) (hq : 0 < q) (hn : 0 < n) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y in atTop, signal hq hn Y ≤ K * Y^(rate+ε) := by
  obtain ⟨K,hK,hk⟩ := geometric_growth h hq hn he
  have := lead_pos q n
  refine ⟨16*(lead q n + K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hk] with Y hy hy'
  exact (single_signal hq hn hy).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (panel_le hy he q n) hy') (by norm_num)).trans_eq
      (by ring))

end WattSum.Probe
end

/-! ### GrowthLimit -/

/-! The growth bound for the positive test restricts the spectral support. -/

noncomputable section
namespace WattSum.Probe
open Erdos287 Erdos287.ClassicalDI IntervalMean
open MeasureTheory Filter Set

def index (x : ℝ) := 2 * Real.sqrt (1/4-x)

lemma continuous_index : Continuous index := by unfold index; fun_prop

lemma band_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {Y : ℝ} (hy : 0 < Y) :
    IntegrableOn (fun x => Y^index x) exceptionalBand μ := by
  have hc : Continuous (fun x => Y^index x) :=
    continuous_const.rpow continuous_index (fun _ => .inl hy.ne')
  exact hc.continuousOn.integrableOn_Icc.mono_set exceptionalBand_subset

def AdmissibleGrowth (μ : Measure ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ Y : ℝ in atTop, (∫ x in exceptionalBand, Y^index x ∂μ) ≤ K * Y^(rate+ε)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {δ : ℝ}

lemma away (h : AdmissibleGrowth μ) (hd : 0 < δ) :
    ∀ᵐ x ∂μ.restrict exceptionalBand, index x ≤ rate+δ := by
  let ν := μ.restrict exceptionalBand
  let E := {x : ℝ | rate + δ < index x}
  have hm : MeasurableSet E := measurableSet_lt measurable_const continuous_index.measurable
  suffices hzero : ν E = 0 by
    rw [ae_iff]
    simpa only [not_le] using hzero
  by_contra hn
  have hv : 0 < ν.real E := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hp : 0 < δ/2 := by positivity
  obtain ⟨K,hK,hk⟩ := h (δ/2) hp
  obtain ⟨Y,hY,hY',hK'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hp).eventually (eventually_gt_atTop (K/ν.real E)) |>.and hk)).exists
  have hy := one_pos.trans_le hY
  let f := fun x => Y^index x
  have hf : Integrable f ν := band_integrable μ hy
  have hpos : 0 ≤ᵐ[ν.restrict Set.univ] f := Eventually.of_forall fun x => Real.rpow_nonneg hy.le _
  have hb : ν.real E * Y^(rate+δ) ≤ ∫ x, f x ∂ν := by
    rw [←smul_eq_mul,←setIntegral_const]
    refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hf.integrableOn hm
      (fun x hx => Real.rpow_le_rpow_of_exponent_le hY (le_of_lt hx))).trans ?_
    conv_rhs => rw [←setIntegral_univ]
    exact setIntegral_mono_set hf.integrableOn hpos (Eventually.of_forall fun _ _ => trivial)
  have hle : ν.real E * Y^(rate+δ) ≤ K * Y^(rate+δ/2) := hb.trans hK'
  have hlt : K < ν.real E * Y^(δ/2) := (div_lt_iff₀' hv).mp hY'
  have hall := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hy (rate+δ/2))
  rw [mul_assoc (ν.real E),←Real.rpow_add hy,show δ/2+(rate+δ/2) = rate+δ by ring] at hall
  exact hall.not_ge hle

theorem support_limit (h : AdmissibleGrowth μ) :
    ∀ᵐ x ∂μ.restrict exceptionalBand, Real.sqrt (1/4-x) ≤ 7/64 := by
  have ht : ∀ᵐ x ∂μ.restrict exceptionalBand, ∀ n : ℕ, index x ≤ rate + 1/(n+1:ℝ) :=
    ae_all_iff.mpr fun n => away h (by positivity)
  filter_upwards [ht] with x hx
  by_contra! h'
  have ha : 0 < index x - rate := by unfold index rate; linarith
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  linarith only [hn,hx n]

def below : Set ℝ := exceptionalBand ∩ {x : ℝ | 7/64 < Real.sqrt (1/4-x)}

lemma below_measurable : MeasurableSet below :=
  measurableSet_Ico.inter (measurableSet_lt measurable_const (by fun_prop))

lemma below_zero (h : AdmissibleGrowth μ) : μ below = 0 := by
  have h' := ae_iff.mp (support_limit h)
  simp only [not_le] at h'
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop)),inter_comm] at h'
  exact h'

end WattSum.Probe
end

/-! ### GapRequired -/

/-! A necessary spectral gap for the Watt statement.
The radial completeness argument is adapted from BlueKloostermanModulationV2
Pack42 and Pack55, based on Erdos287.ClassicalDI.Selberg, copyright the
Erdos287 contributors, Apache-2.0. -/

noncomputable section
namespace WattSum
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MaassPoincare SpectralProbe KuznetsovRadial SpectralResolution PoincareBound
open MaassPoincare.Conjugation Selberg IntervalMean
open MeasureTheory DIBilinear Filter Set
open scoped ComplexConjugate

/-- The archimedean gap in the concrete Laplacian model. -/
def SurfaceGap (θ : ℝ) : Prop :=
  ∀ {q : ℕ} (hq : 0 < q) {lam : ℝ}, 0 < lam →
    ∀ u : Lp ℂ 2 (quotientArea q), u ≠ 0 →
    (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hq).graph → 1/4-θ^2 ≤ lam

namespace Probe
variable {q n : ℕ}

lemma radial_signal (hq : 0 < q) (hn : 0 < n) (hn' : (n:ℤ) ≠ 0) (Y : ℝ) :
    signal hq hn Y = ∫ x in exceptionalBand, Y^index x
      ∂surfaceSpectralMeasure hq (bandRadialCoefficient hq (1/4) n hn') := by
  let I := natCarrier {n}
  let hI := natCarrier_nonzero {n} (singleton_pos hn)
  have hsingle (J : Finset ℤ) (hJ : ∀ i ∈ J, i ≠ 0) (h : J = {(n:ℤ)}) :
      bandCoefficientVector hq (1/4) J
        (fun i => star (natCoefficient (fun _ => 1) i)) hJ =
        bandRadialCoefficient hq (1/4) n hn' := by
    subst J
    simp only [natCoefficient,star_one]
    exact bandCoefficientVector_singleton hq _ n hn' hJ
  unfold signal surfaceMass
  rw [hsingle I hI (by simp [I,natCarrier])]
  rfl

lemma no_positive (h : Issued) (hq : 0 < q) {m : ℤ} (hm : 0 < m) :
    surfaceSpectralProjection hq below below_measurable
      (bandRadialCoefficient hq (1/4) m hm.ne') = 0 := by
  lift m to ℕ using hm.le
  have hn : 0 < m := by exact_mod_cast hm
  have hg : AdmissibleGrowth
      (surfaceSpectralMeasure hq (bandRadialCoefficient hq (1/4) m hm.ne')) := by
    intro ε he
    obtain ⟨K,hK,hk⟩ := signal_growth h hq hn he
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with Y hy
    rwa [←radial_signal hq hn hm.ne']
  have hb := below_zero hg
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [surfaceSpectralProjection_norm_sq]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hb

lemma no_radial (h : Issued) (hq : 0 < q) (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hq below below_measurable
      (bandRadialCoefficient hq (1/4) n hn) = 0 := by
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have he := bandRadialCoefficient_conjugate hq (1/4) (-n) (neg_ne_zero.mpr hn)
    have he' : bandRadialCoefficient hq (1/4) n hn =
        conjugate (bandRadialCoefficient hq (1/4) (-n) (neg_ne_zero.mpr hn)) := by
      simpa only [neg_neg] using he
    rw [he',surfaceSpectralProjection_conjugate,no_positive h hq (neg_pos.mpr hneg)]
    exact conjugate_zero
  exact no_positive h hq hpos

lemma no_probe (h : Issued) (hq : 0 < q) (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hq below below_measurable (singleVector hq n hn) = 0 := by
  let I : Finset ℤ := {n}
  have hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith
  have hh := subband_project_scaledCombination_eq_nAtive_calculus hq (1/4) below
    below_measurable (fun _ he => exceptionalBand_subset he.1) I (fun _=>1)
    (scaledProbe (1/100)) (scaledProbe_continuous _) hP (by norm_num : (0 : ℝ)<1/100)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound
  rw [bandCoefficientVector_singleton hq (1/4) n hn hI,no_radial h hq,map_zero] at hh
  rw [singleProbe_scaledCombination hq n hn] at hh
  exact hh.symm

end Probe

open Probe

theorem required_gap (h : Issued) : SurfaceGap (7/64) := by
  intro q hq lam hlam u hu hg
  by_contra! ht
  have hl := surface_eigengraph_selberg hq hlam u hu hg
  let r := Real.sqrt (1/4-lam)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrsq : r^2 = 1/4-lam := Real.sq_sqrt (by linarith)
  have hrhalf : r < 1/2 := by nlinarith
  have hbad : lam ∈ below := ⟨⟨hl,by linarith⟩,show 7/64 < r by nlinarith⟩
  let v : (surfaceLaplacian hq).domain := ⟨u,LinearPMap.mem_domain_of_mem_graph hg⟩
  have heig : surfaceLaplacian hq v = ((1/4-r^2 : ℝ) : ℂ) • v.val := by
    rw [show 1/4-r^2=lam by linarith]
    exact ((LinearPMap.image_iff v.property).mpr hg).symm
  obtain ⟨n,hn,hcoeff⟩ :=
    SpectralGap.Residual.exists_nonzero_fullCoefficient_of_positive hq v hr hrhalf heig hu
  have hfix := SpectralGap.FullBand.projection_eigengraph hq hlam.le u hg below below_measurable
  rw [ite_eq_left hbad] at hfix
  have hsym := (surfaceSpectralProjection_isStarProjection hq below below_measurable).isSelfAdjoint.isSymmetric u (singleVector hq n hn)
  change inner ℂ (surfaceSpectralProjection hq below below_measurable u)
    (singleVector hq n hn) = inner ℂ u
      (surfaceSpectralProjection hq below below_measurable (singleVector hq n hn)) at hsym
  rw [hfix,no_probe h hq n hn,inner_zero_right] at hsym
  apply hcoeff
  change exceptionalCoefficient hq u r n = 0
  simp only [exceptionalCoefficient,dite_eq_right hn,hsym,map_zero,zero_div]

end WattSum
end

/-! ### GapMass -/

/-! Transfer a point spectrum bound to all the quadratic spectral costs. -/

noncomputable section
namespace WattSum.SurfaceGap
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Selberg IntervalMean Filter Set Probe
open scoped ComplexConjugate

variable {q : ℕ} {θ P A D : ℝ}

lemma aestrip (h : SurfaceGap θ) (hq : 0 < q) (u : Lp ℂ 2 (quotientArea q))
    {T : ℝ} (ht : 0 ≤ T) (ht' : T < 1/4) :
    ∀ᵐ x ∂surfaceSpectralMeasure hq u, x ∉ Ioo 0 (1/4-θ^2) ∩ Icc 0 T := by
  have hm : MeasurableSet (Ioo 0 (1/4-θ^2) ∩ Icc 0 T) :=
    measurableSet_Ioo.inter measurableSet_Icc
  rw [ae_iff]
  simp only [not_not,Set.ofPred_mem_eq]
  apply surfaceMeasure_null_of_projection_zero hq _ _ hm
  apply Selberg.projection_zero_of_atoms hq ht ht' _ hm inter_subset_right u
  intro lam hlam
  by_contra hu
  have hl := h hq hlam.1.1 _ hu (SpectralGap.surfaceSpectralProjection_singleton_graph hq lam u)
  exact hlam.1.2.not_ge hl

lemma band (h : SurfaceGap θ) (hθ : 0 ≤ θ) (hq : 0 < q)
    (u : Lp ℂ 2 (quotientArea q)) :
    ∀ᵐ x ∂(surfaceSpectralMeasure hq u).restrict exceptionalBand, index x ≤ 2*θ := by
  let T (n : ℕ) := max (1/8:ℝ) (1/4 - 1/(n+1:ℝ))
  have ht : ∀ᵐ x ∂surfaceSpectralMeasure hq u,
      ∀ n : ℕ, x ∉ Ioo 0 (1/4-θ^2) ∩ Icc 0 (T n) := by
    refine ae_all_iff.mpr fun n => h.aestrip hq u (by unfold T; positivity) ?_
    exact max_lt (by norm_num) (sub_lt_self _ (by positivity))
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem (show MeasurableSet exceptionalBand from
    measurableSet_Ico)] with x hx hx'
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx'.1
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx'.2)
  have hl : 1/4-θ^2 ≤ x := le_of_not_gt (fun he => hx n
    ⟨⟨hp,he⟩,⟨hp.le,le_max_of_le_right (by linarith only [hn])⟩⟩)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hθ,by linarith⟩) (by norm_num)

lemma grow (h : SurfaceGap θ) (hθ : 0 ≤ θ) (hq : 0 < q)
    (hA : 0 < A) (hd : 1 ≤ D) (I : Finset ℤ) (a : ℤ → ℂ) (hi : ∀ n ∈ I, n ≠ 0) :
    surfaceMass hq (D*A) I a hi ≤ D^(2*θ) * surfaceMass hq A I a hi := by
  let u := bandCoefficientVector hq (1/4) I (fun n => star (a n)) hi
  let μ := surfaceSpectralMeasure hq u
  have hD := one_pos.trans_le hd
  change (∫ x in exceptionalBand, (D*A)^index x ∂μ) ≤
    D^(2*θ) * ∫ x in exceptionalBand, A^index x ∂μ
  rw [←integral_const_mul]
  apply integral_mono_ae (band_integrable μ (mul_pos hD hA))
    ((band_integrable μ hA).integrable.const_mul _)
  filter_upwards [h.band hθ hq u] with x hx
  rw [Real.mul_rpow hD.le hA.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd hx) (by positivity)

lemma price_le (h : SurfaceGap θ) (hθ : 0 ≤ θ) (hq : 0 < q)
    (hP : 0 < P) (hA : 0 < A) (hd : 1 ≤ D)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) :
    WattMean.price hq P (D*A) I a hi ≤ D^(2*θ) * WattMean.price hq P A I a hi := by
  unfold WattMean.price WattMean.cost
  rw [mul_add (D^(2*θ))]
  exact add_le_add (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow hd (by positivity))) (h.grow hθ hq hA hd _ _ _)

lemma sqrt_price (h : SurfaceGap θ) (hθ : 0 ≤ θ) (hq : 0 < q)
    (hP : 0 < P) (hA : 0 < A) (hd : 1 ≤ D)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) :
    Real.sqrt (WattMean.price hq P (D*A) I a hi) ≤
      D^θ * Real.sqrt (WattMean.price hq P A I a hi) := by
  have hD := one_pos.trans_le hd
  have hr := Real.sqrt_le_sqrt (h.price_le hθ hq hP hA hd I a hi)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (D^(2*θ)),←Real.rpow_mul hD.le,
    show 2*θ*(1/2)=θ by ring] at hr
  exact hr

end WattSum.SurfaceGap
end
