import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z44FloorAF

section PartIncrease
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical
variable {α C x : ℝ} {m n : ℕ} {f g : AF}

def decayB (n : ℕ) := (n:ℝ)^(-thetaB)
def dropB (n : ℕ) := 1 - 1/(n:ℝ)
def raiseB (n : ℕ) (α : ℝ) := α / dropB n
def payB (n : ℕ) (C : ℝ) := C / (1-decayB n)

lemma drop_pos (hn : 2 ≤ n) : 0 < dropB n := by
  have ha : (1:ℝ) < n := by exact_mod_cast hn
  unfold dropB
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr ha)
lemma drop_le (n : ℕ) : dropB n ≤ 1 := sub_le_self _ (by positivity)
lemma decay_pos (hn : 2 ≤ n) : 0 < decayB n := by unfold decayB;positivity
lemma decay_lt (hn : 2 ≤ n) : decayB n < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (neg_neg_of_pos thetaB_pos)
lemma decay_mono (hn : 2 ≤ n) (hm : n ≤ m) : decayB m ≤ decayB n :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hm) (neg_nonpos.mpr thetaB_pos.le)
lemma decay_ge (hn : 2 ≤ n) : (1:ℝ)/n ≤ decayB n := by
  rw [one_div,←Real.rpow_neg_one,decayB]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
    (neg_le_neg thetaB_one)
lemma pay_pos (hn : 2 ≤ n) (hc : 0 < C) : 0 < payB n C := div_pos hc (sub_pos.mpr (decay_lt hn))
lemma raise_pos (hn : 2 ≤ n) (ha : 0 < α) : 0 < raiseB n α := div_pos ha (drop_pos hn)
lemma raise_le_pay (hn : 2 ≤ n) (ha : 0 < α) (hc : α ≤ C) :
    raiseB n α ≤ payB n C :=
  (div_le_div_of_nonneg_right hc (drop_pos hn).le).trans
    (div_le_div_of_nonneg_left (ha.le.trans hc) (sub_pos.mpr (decay_lt hn))
      (by unfold dropB;linarith [decay_ge hn]))
lemma pay_eq (hn : 2 ≤ n) (C : ℝ) : payB n C = C + payB n C * decayB n := by
  have he : payB n C * (1-decayB n) = C := div_mul_cancel₀ C (sub_pos.mpr (decay_lt hn)).ne'
  linarith
lemma decay_mul (n : ℕ) (hx : 0 ≤ x) :
    (x / n)^thetaB = decayB n * x^thetaB := by
  rw [Real.div_rpow hx (by positivity),decayB,Real.rpow_neg (by positivity),div_eq_inv_mul]

lemma dev_add (hn : 2 ≤ n) (b : Bool) (f : AF) (α x : ℝ) :
    devAF b (geoAF n*f) (raiseB n α) x =
      devAF b f α x + devAF b (geoAF n*f) (raiseB n α) (x/n) := by
  have he := dev_remove hn b (geoAF n*f) (raiseB n α) x
  rw [←mul_assoc,muAF_mul_geoAF hn,one_mul,←show dropB n = 1-1/(n:ℝ) from rfl,
    raiseB,div_mul_cancel₀ _ (drop_pos hn).ne'] at he
  exact eq_add_of_sub_eq he.symm

lemma Control.insert (h : Control α C f) (hn : 2 ≤ n) :
    Control (raiseB n α) (payB n C) (geoAF n*f) := by
  have hp := raise_pos hn h.pos
  have hl := raise_le_pay hn h.pos h.le
  refine ⟨hp,hl,?_⟩
  intro b
  suffices ∀ m : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ ≤ m →
      |devAF b (geoAF n*f) (raiseB n α) x| ≤ payB n C*x^thetaB from fun x hx => this _ x hx le_rfl
  intro m
  induction m with
  | zero =>
    intro x hx hf
    exact small_dev hp.le hl _ _ hx ((Nat.floor_lt_one hx).mp (by omega))
  | succ m ih =>
    intro x hx hf
    by_cases he : x < 1
    · exact small_dev hp.le hl _ _ hx he
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using le_of_not_gt he)
    have hm : ⌊x/(n:ℝ)⌋₊ ≤ m := by
      rw [Nat.floor_div_natCast]
      exact Nat.le_of_lt_succ ((Nat.div_lt_self h1 hn).trans_le hf)
    rw [dev_add hn]
    apply (abs_add_le ..).trans
    apply (add_le_add (h.bound b x hx) (ih _ (by positivity) hm)).trans_eq
    rw [decay_mul n hx]
    linear_combination -x^thetaB * pay_eq hn C

lemma Control.weaken (h : Control α C f) {D : ℝ} (hc : C ≤ D) : Control α D f :=
  ⟨h.pos,h.le.trans hc,fun b x hx => (h.bound b x hx).trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

lemma Control.congr (h : Control α C f) (he : g = f) : Control α C g := he.symm ▸ h
end Shape
end
end PartIncrease

section PartFill
noncomputable section
namespace Shape.Fill
open Finset Filter
open scoped Classical Topology

def slot (j : ℕ) : ℕ := 4 * 2^j + 4
lemma slot_zero : slot 0 = 8 := by decide
lemma slot_big (j : ℕ) : 8 ≤ slot j := by
  have : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  unfold slot;omega
lemma slot_ok (j : ℕ) : 2 ≤ slot j := le_trans (by decide) (slot_big j)
lemma slot_next (j : ℕ) : slot (j+1) + 4 = 2 * slot j := by unfold slot;ring
lemma slot_div (j : ℕ) : 4 ∣ slot j := by unfold slot;omega
lemma slot_mono : StrictMono slot :=
  strictMono_nat_of_lt_succ fun j => by linarith [slot_big j,slot_next j]
lemma slot_gt (j : ℕ) : j < slot j := by
  induction j with
  | zero => decide
  | succ j ih => exact lt_of_le_of_lt ih (slot_mono (Nat.lt_succ_self _))

def ramp (α : ℝ) : ℕ → ℝ
  | 0 => α
  | j+1 => if ramp α j ≤ dropB (slot j) then raiseB (slot j) (ramp α j) else ramp α j
def applySlot (α : ℝ) (j : ℕ) := ramp α j ≤ dropB (slot j)

variable {α : ℝ} {j i n : ℕ}

lemma slot_steps (j : ℕ) :
    1 - 2/(slot (j+1):ℝ) ≤ dropB (slot j) ∧
    1 - 2/(slot (j+1):ℝ) ≤ raiseB (slot j) (1-2/(slot j:ℝ)) := by
  have ha : (8:ℝ) ≤ slot j := by exact_mod_cast slot_big j
  have hb : (8:ℝ) ≤ slot (j+1) := by exact_mod_cast slot_big (j+1)
  have he : (slot (j+1):ℝ)+4 = 2*slot j := by exact_mod_cast slot_next j
  have hn : (0:ℝ) < slot j := by linarith
  have hp : (0:ℝ) < slot (j+1) := by linarith
  constructor
  · rw [dropB];field_simp;linarith
  · rw [raiseB,le_div_iff₀ (drop_pos (slot_ok _)),dropB]
    field_simp;linarith

lemma ramp_stays (hα : 3/4 ≤ α) (h1 : α ≤ 1) (j : ℕ) :
    1 - 2/(slot j:ℝ) ≤ ramp α j ∧ ramp α j ≤ 1 := by
  induction j with
  | zero => rw [ramp,slot_zero];push_cast;constructor <;> linarith
  | succ j ih =>
    rw [ramp];split
    · rename_i h
      exact ⟨(slot_steps j).2.trans (div_le_div_of_nonneg_right ih.1 (drop_pos (slot_ok _)).le),
        (div_le_one (drop_pos (slot_ok _))).mpr h⟩
    · rename_i h;exact ⟨(slot_steps j).1.trans (le_of_not_ge h),ih.2⟩

lemma ramp_lim (hα : 3/4 ≤ α) (h1 : α ≤ 1) : Tendsto (ramp α) atTop (𝓝 1) := by
  have he : Tendsto (fun j => 1-2/(slot j:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp slot_mono.tendsto_atTop)
    simpa only [sub_zero,Function.comp_apply] using h.const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
    (fun j => (ramp_stays hα h1 j).1) (fun j => (ramp_stays hα h1 j).2)
end Shape.Fill
end
end PartFill

section PartFillBound
noncomputable section
namespace Shape.Fill
open Finset BH04
open scoped Classical

def fixedB := (1 - decayB 2)⁻¹
lemma fixed_pos : 0 < fixedB := inv_pos.mpr (sub_pos.mpr (decay_lt (by decide)))
def toll (n : ℕ) := fixedB * decayB n
lemma slot_decay (i : ℕ) : decayB (slot i) ≤ (decayB 2)^i := by
  have he : 2^i ≤ slot i := by unfold slot;omega
  have hb : (0:ℝ) < ↑(2^i:ℕ) := by positivity
  apply (Real.rpow_le_rpow_of_nonpos hb
    (by exact_mod_cast he : ((2^i:ℕ):ℝ) ≤ slot i) (neg_nonpos.mpr thetaB_pos.le)).trans_eq
  rw [decayB,Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),mul_comm,
    Real.rpow_mul_natCast (by positivity)]

lemma toll_sum (K : ℕ) : ∑ i ∈ range K, toll (slot i) ≤ fixedB^2 := by
  have hp := (decay_pos (show 2 ≤ 2 by decide)).le
  have hu := decay_lt (show 2 ≤ 2 by decide)
  simp only [toll,←mul_sum,sq]
  apply mul_le_mul_of_nonneg_left _ fixed_pos.le
  apply (sum_le_sum (fun i _ => slot_decay i)).trans
  exact ((summable_geometric_of_lt_one hp hu).sum_le_tsum _
    (fun _ _ => pow_nonneg hp _)).trans_eq (tsum_geometric_of_lt_one hp hu)

lemma exp_toll {n : ℕ} (hn : 2 ≤ n) : 1/(1-decayB n) ≤ Real.exp (toll n) := by
  have h := decay_lt hn
  have ht := decay_pos hn
  have hu : (1-decayB n)⁻¹ ≤ fixedB := by
    unfold fixedB
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr (decay_lt (by decide : 2 ≤ 2)))
      (sub_le_sub_left (decay_mono (le_refl _) hn) 1)
  apply le_trans _ (Real.add_one_le_exp _)
  have he : 1/(1-decayB n) = (1-decayB n)⁻¹ * decayB n + 1 := by field_simp;ring
  rw [he,toll]
  exact add_le_add (mul_le_mul_of_nonneg_right hu ht.le) le_rfl

def pool (α : ℝ) (K : ℕ) := ((range K).filter (applySlot α)).image slot
def adjusted (α : ℝ) (K : ℕ) (f : AF) := changes (pool α K) * f
lemma activated {α : ℝ} {K : ℕ} (h : applySlot α K) :
    pool α (K+1) = insert (slot K) (pool α K) := by
  rw [pool,pool,range_add_one,filter_insert,ite_eq_left h,image_insert]
lemma inactive {α : ℝ} {K : ℕ} (h : ¬applySlot α K) :
    pool α (K+1) = pool α K := by
  rw [pool,pool,range_add_one,filter_insert,ite_eq_right h]
lemma unused (α : ℝ) (K : ℕ) : slot K ∉ pool α K := by
  intro hh
  obtain ⟨i,hi,he⟩ := mem_image.mp hh
  have : i < K := mem_range.mp (mem_filter.mp hi).1
  exact this.ne (slot_mono.injective he)
lemma slot_comp (j : ℕ) : ¬(slot j).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 4 (slot_div j) with he|he
  · contradiction
  · linarith [slot_big j]
lemma adjust_in {α : ℝ} {K : ℕ} (h : applySlot α K) (f : AF) :
    adjusted α (K+1) f = geoAF (slot K) * adjusted α K f := by
  rw [adjusted,activated h,changes,prod_insert (unused α K),changeAF,ite_eq_right (slot_comp _),mul_assoc];rfl
end Shape.Fill
end
end PartFillBound
