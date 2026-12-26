import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z43LocalAF

section PartFloorAF
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical
variable {n m M : ℕ} {f g : AF}

def floorAF (f : AF) (m : ℕ) := ∑ i ∈ Icc 1 m, f i * ↑(m/i:ℕ)
lemma floorAF_zero (f : AF) : floorAF f 0 = 0 := by simp [floorAF]
lemma floorAF_extend (f : AF) (hm : m ≤ M) :
    floorAF f m = ∑ i ∈ Icc 1 M, f i * ↑(m/i:ℕ) := by
  apply sum_subset (Icc_subset_Icc_right hm)
  intro i hi hn
  have hh : m < i := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩)
  rw [Nat.div_eq_of_lt hh,Nat.cast_zero,mul_zero]
lemma floorAF_tsum (f : AF) (m : ℕ) :
    floorAF f m = ∑' i : ℕ, f i * ↑(m/i:ℕ) := by
  symm
  apply tsum_eq_sum
  intro i hi
  by_cases h : 1 ≤ i
  · rw [Nat.div_eq_of_lt (lt_of_not_ge fun he => hi (mem_Icc.mpr ⟨h,he⟩)),Nat.cast_zero,mul_zero]
  · have : i = 0 := by omega
    simp [this]
lemma Agree.floor (h : Agree M f g) (hm : m ≤ M) : floorAF f m = floorAF g m :=
  sum_congr rfl fun i hi => by rw [h i ((mem_Icc.mp hi).2.trans hm)]

lemma swap_div (m i j : ℕ) : m / i / j = m / j / i := by
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm]

lemma scan_even (f : AF) (m : ℕ) :
    scanAF false f m = floorAF f m - 2*floorAF f (m/2) := by
  rw [floorAF_extend f (Nat.div_le_self ..),floorAF,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [answer_false,swap_div];ring
lemma scan_prefix (f : AF) (m : ℕ) : scanAF true f m = ∑ i ∈ Icc 1 m, f i := by
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  rw [answer_true (Nat.div_pos h2 h1),mul_one]

lemma floorAF_mul (f g : AF) (m : ℕ) :
    floorAF (f*g) m = ∑ i ∈ Icc 1 m, f i * floorAF g (m/i) := by
  simp only [floorAF,ArithmeticFunction.mul_apply,sum_mul,mul_sum,Nat.div_div_eq_div_mul]
  rw [←anti_switch m (fun i j => f i * (g j * (↑(m/(i*j):ℕ):ℝ)))]
  exact sum_congr rfl fun n _ => sum_congr rfl fun p hp => by
    rw [mul_assoc,(Nat.mem_divisorsAntidiagonal.mp hp).1]

lemma floorAF_remove (hn : 2 ≤ n) (f : AF) (m : ℕ) :
    floorAF (muAF n * f) m = floorAF f m - floorAF f (m/n) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m;simp [floorAF_zero]
  have he (i : ℕ) (hi : i ∈ Icc 1 m) : muAF n i =
      (if i = 1 then (1:ℝ) else 0) - (if i = n then 1 else 0) := by
    rw [muAF_apply _ _ (by have := (mem_Icc.mp hi).1;omega)]
    by_cases h : i = 1
    · subst i;simp [show 1 ≠ n by omega]
    · simp [h];split <;> norm_num
  rw [floorAF_mul,sum_congr rfl (fun i hi => by rw [he i hi])]
  simp only [sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq',
    mem_Icc,le_refl,true_and,ite_eq_left (show 1 ≤ m from hm),Nat.div_one]
  by_cases h : n ≤ m
  · simp [h,show 1 ≤ n by omega]
  simp [h,Nat.div_eq_of_lt (lt_of_not_ge h),floorAF_zero]
end Shape
end
end PartFloorAF

section PartSlope
noncomputable section
namespace Shape
open Finset Filter
open scoped Classical Topology

def slopeAF (f : AF) := ∑' n, f n / n
def fraction (m i : ℕ) : ℝ := ↑(m/i:ℕ) / (m:ℝ)
lemma frac_bound (m i : ℕ) : fraction m i ≤ 1/i := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m;simp [fraction]
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i;simp [fraction]
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_le_self m i

lemma frac_gap {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) : 1/(i:ℝ) - 1/m ≤ fraction m i := by
  have h : (m:ℝ) < i * ((↑(m/i:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ m hi
  unfold fraction
  field_simp;linarith

lemma fraction_lim (i : ℕ) : Tendsto (fun m => fraction m i) atTop (𝓝 (1/i:ℝ)) := by
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i;simp [fraction]
  have hh : Tendsto (fun m : ℕ => 1/(i:ℝ) - 1/m) atTop (𝓝 (1/i:ℝ)) := by
    simpa using ((tendsto_const_nhds (x:=1/(i:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun _ hm => frac_gap hm hi) (.of_forall fun m => frac_bound m i)

lemma frac_term (f : AF) (m i : ℕ) :
    |f i * (↑(m/i:ℕ):ℝ) / m| ≤ |f i|/i := by
  rw [mul_div_assoc,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ ↑(m/i:ℕ)/(m:ℝ))]
  exact (mul_le_mul_of_nonneg_left (frac_bound m i) (abs_nonneg _)).trans_eq (by ring)

lemma slope_lim (f : AF) (hs : Summable (fun i : ℕ => |f i|/i)) :
    Tendsto (fun n : ℕ => floorAF f n / (n:ℝ)) atTop (𝓝 (slopeAF f)) := by
  have hh (n : ℕ) : floorAF f n / (n:ℝ) = ∑' i, f i * (↑(n/i:ℕ):ℝ) / n := by
    rw [floorAF_tsum,tsum_div_const]
  simp_rw [hh]
  apply tendsto_tsum_of_dominated_convergence hs _ (.of_forall fun n i => ?_)
  · intro i
    simpa [fraction,div_eq_mul_inv,mul_assoc] using (fraction_lim i).const_mul (f i)
  · rw [Real.norm_eq_abs];exact frac_term f n i


lemma slope_bounds (f : AF) (h1 : f 1 = 1) (h : ∀ M, massOne M f ≤ 1.1) :
    0.9 ≤ slopeAF f ∧ slopeAF f ≤ 1.1 := by
  have ht := slope_lim f (summable_mass_one h)
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he : 2 ≤ massOne n f + floorAF f n / n := by
      rw [massOne,floorAF,sum_div,←sum_add_distrib]
      have he : (2:ℝ) = |f 1| / ((1:ℕ):ℝ) + f 1 * ↑(n/1:ℕ) / (n:ℝ) := by
        have h0 : (n:ℝ) ≠ 0 := by positivity
        simp [h1,h0];norm_num
      rw [he]
      exact single_le_sum (f:=fun i : ℕ => |f i| / i + f i * ↑(n/i:ℕ) / (n:ℝ)) (fun i _ => by
        have hh := (abs_le.mp (frac_term f n i)).1
        linarith) (mem_Icc.mpr ⟨le_rfl,hn⟩)
    linarith [h n]
  · apply le_of_tendsto ht
    filter_upwards with n
    rw [floorAF,sum_div]
    exact (sum_le_sum (fun i _ => (le_abs_self _).trans (frac_term f n i))).trans (h n)
end Shape
end
end PartSlope

section PartParity
noncomputable section
namespace Shape
open Finset Filter
open scoped Classical Topology
variable {f : AF} {m : ℕ} {C α : ℝ}

lemma theta_two : (2:ℝ)^thetaB ≤ 1.5 := by
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith [thetaB_lt] : thetaB ≤ 1/2)).trans
  rw [←Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

def diffAF (f : AF) (α : ℝ) (m : ℕ) := floorAF f m - α*m
lemma tested.step (h : tested C f) (hm : 1 ≤ m) (α : ℝ) :
    2 * |diffAF f α m| ≤ C * ((2*m:ℕ):ℝ)^thetaB + |diffAF f α (2*m)| := by
  have he : 2 * diffAF f α m = diffAF f α (2*m) - scanAF false f (2*m) := by
    rw [scan_even,Nat.mul_div_cancel_left _ (by decide)]
    unfold diffAF;push_cast;ring
  rw [←abs_of_pos (by norm_num : (0:ℝ) < 2),←abs_mul,he]
  rw [add_comm]
  exact (abs_sub ..).trans (add_le_add le_rfl (h false _ (by omega)))

lemma tested.iterate (h : tested C f) (hc : 0 ≤ C) (α : ℝ) (k : ℕ) (hm : 1 ≤ m) :
    |diffAF f α m| ≤ 3*C*(m:ℝ)^thetaB + |diffAF f α (m*2^k)|/(2:ℝ)^k := by
  induction k generalizing m with
  | zero => simpa using (le_add_of_nonneg_left (a:=|diffAF f α m|)
      (by positivity : 0 ≤ 3*C*(m:ℝ)^thetaB))
  | succ k ih =>
    have hu := (h.step hm α).trans (add_le_add le_rfl (ih (m:=2*m) (by omega)))
    rw [show 2*m*2^k = m*2^(k+1) by ring,Nat.cast_mul,Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) (by positivity)] at hu
    have hv := mul_le_mul_of_nonneg_left theta_two (show 0 ≤ C*(m:ℝ)^thetaB by positivity)
    have he : |diffAF f α (m*2^(k+1))|/2^k = 2*(|diffAF f α (m*2^(k+1))|/2^(k+1)) := by
      rw [pow_succ (2:ℝ)];field_simp
    rw [he] at hu
    linarith only [hu,hv]

lemma diff_lim (f : AF) (hm : 1 ≤ m)
    (ht : Tendsto (fun n : ℕ => floorAF f n / (n:ℝ)) atTop (𝓝 α)) :
    Tendsto (fun k : ℕ => |diffAF f α (m*2^k)|/(2:ℝ)^k) atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ => m*2^k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hu := ((ht.comp hh).sub_const α).abs.const_mul (m:ℝ)
  simp only [Function.comp_apply,sub_self,abs_zero,mul_zero] at hu
  refine hu.congr' (Eventually.of_forall fun k => ?_)
  have hj : (0:ℝ) < m := by positivity
  dsimp only
  rw [diffAF,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←abs_of_pos hj,←abs_mul]
  simp only [abs_of_pos hj]
  rw [←abs_of_pos (by positivity : (0:ℝ) < 2^k),←abs_div]
  simp only [abs_of_pos (by positivity : (0:ℝ) < 2^k)]
  congr 1;field_simp

theorem tested.sharp (h : tested C f) (hc : 0 ≤ C)
    (hs : Summable (fun i : ℕ => |f i|/i)) (hm : 1 ≤ m) :
    |floorAF f m - slopeAF f * m| ≤ 3*C*(m:ℝ)^thetaB := by
  have he := (diff_lim f hm (slope_lim f hs)).const_add (3*C*(m:ℝ)^thetaB)
  rw [add_zero] at he
  exact ge_of_tendsto he (.of_forall fun k => h.iterate hc _ k hm)
end Shape
end
end PartParity

section PartControl
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical

def valueAF (b : Bool) (f : AF) (x : ℝ) :=
  if b then scanAF true f ⌊x⌋₊ else floorAF f ⌊x⌋₊
def devAF (b : Bool) (f : AF) (α x : ℝ) := valueAF b f x - if b then 0 else α*x

structure Control (α C : ℝ) (f : AF) : Prop where
  pos : 0 < α
  le : α ≤ C
  bound : ∀ b : Bool, ∀ x : ℝ, 0 ≤ x → |devAF b f α x| ≤ C*x^thetaB

variable {α C x : ℝ} {m n : ℕ} {f g : AF}
lemma thetaB_one : thetaB ≤ 1 := by linarith [thetaB_lt]
lemma small_dev (hα : 0 ≤ α) (hl : α ≤ C) (f : AF) (b : Bool) (hx : 0 ≤ x) (hu : x < 1) :
    |devAF b f α x| ≤ C*x^thetaB := by
  have hc := hα.trans hl
  have he : x ≤ x^thetaB := by
    rcases hx.eq_or_lt with he|hx
    · rw [←he];positivity
    nth_rw 1 [←Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_ge hx hu.le thetaB_one
  cases b
  · simp [devAF,valueAF,Nat.floor_eq_zero.mpr hu,floorAF_zero,abs_of_nonneg (mul_nonneg hα hx)]
    exact mul_le_mul hl he hx hc
  · simp [devAF,valueAF,Nat.floor_eq_zero.mpr hu,scan_zero];positivity


lemma tested.control (h : tested C f) (hc : 0 < C) (hs : Summable (fun i : ℕ => |f i|/i))
    (hp : 0 < slopeAF f) : Control (slopeAF f) (3*C+slopeAF f) f := by
  refine ⟨hp,by linarith,?_⟩
  intro b x hx
  rcases lt_or_ge x 1 with hu|hu
  · exact small_dev hp.le (by linarith) _ _ hx hu
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hu)
  have hb := Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) thetaB_pos.le
  have hw := Real.one_le_rpow hu thetaB_pos.le
  cases b
  · change |floorAF f ⌊x⌋₊ - slopeAF f * x| ≤ _
    have he := (h.sharp hc.le hs hn).trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have hf : slopeAF f * (x-⌊x⌋₊) ≤ slopeAF f * x^thetaB :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.lt_floor_add_one x]) hp.le
    rw [add_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1],by
      linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left (Nat.floor_le hx) hp.le,
        mul_nonneg hp.le (Real.rpow_nonneg hx thetaB)]⟩
  · simp only [devAF,valueAF,↓reduceIte,sub_zero]
    exact (h true _ hn).trans (mul_le_mul (by linarith) hb (by positivity) (by positivity))

lemma dev_remove (hn : 2 ≤ n) (b : Bool) (f : AF) (α x : ℝ) :
    devAF b (muAF n*f) (α*(1-1/n)) x =
      devAF b f α x - devAF b f α (x/n) := by
  cases b
  · change floorAF (muAF n*f) ⌊x⌋₊ - α*(1-1/n)*x = _
    simp [devAF,valueAF,Nat.floor_div_natCast,floorAF_remove hn]
    ring
  · simp [devAF,valueAF,Nat.floor_div_natCast,scan_remove _ hn]

lemma Control.delete_seven (h : Control α C f) : Control (α*(1-1/7)) (2*C) (muAF 7*f) := by
  have hc := h.pos.trans_le h.le
  refine ⟨by linarith [h.pos],by linarith [h.le],?_⟩
  intro b x hx
  rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num,dev_remove (by decide)]
  apply (abs_sub ..).trans
  apply (add_le_add (h.bound b x hx) (h.bound b _ (by positivity))).trans
  have hh : x / ((7:ℕ):ℝ) ≤ x := div_le_self hx (by norm_num)
  have hu := Real.rpow_le_rpow (by positivity) hh thetaB_pos.le
  linarith [mul_le_mul_of_nonneg_left hu hc.le]
end Shape
end
end PartControl
