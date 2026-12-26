import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U52
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger053 for the common LinnikFiveUnconditional environment.

/- HazelFinance -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

lemma finance (hj : j ≤ 124) (ht : 0 < log X) :
    worth (Sedge.pack j X) (tag X) = worth (Sedge.pack j X) (fun _ => 1) -
      0.28 * marked (Sedge.pack j X) X ∧
    gram (Sedge.pack j X) (tag X) = worth (Sedge.pack j X) (fun _ => 1) -
      0.4816 * marked (Sedge.pack j X) X := by
  simp only [worth,gram,marked,sum_filter,mul_sum,←sum_sub_distrib]
  constructor
  · refine sum_congr rfl fun n hn => ?_
    rw [Skew.Band.Hazel.tag_eq hj ht hn]
    split <;> ring
  refine sum_congr rfl fun n hn => ?_
  rw [Skew.Band.Hazel.tag_eq hj ht hn]
  split <;> ring

open Cubes.Full Cubes.Full.Willow
def withheld (X : ℕ) := marked (Sedge.pack 124 X) X
def refund (X : ℕ) := (0.0557*log X - withheld X) / log X

lemma refund_nn :
    ∀ᶠ X : ℕ in atTop, 0 ≤ refund X := by
  filter_upwards [full_bound (j:=124) le_rfl] with X h
  exact div_nonneg (sub_nonneg.mpr h) (log_natCast_nonneg _)

lemma net (ht : 0 < log X) :
    Haz.capital X = Rect.capital X - 0.28 * withheld X ∧
    Haz.price X = Rect.capital X - 0.4816 * withheld X ∧
    refund X * log X = 0.0557*log X - withheld X := by
  have he := finance (j:=124) le_rfl ht
  exact ⟨he.1,he.2,div_mul_cancel₀ _ ht.ne'⟩

end
end Linnik2.Finch.Hazel

end

/- HazelMargin -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

def margin (a : ℝ) := 0.22333411 - 0.54 * drop a
def residue (j : ℕ) := 2233341100 - 540 * removed j
def cell (j : ℕ) := 9999*4999*residue j^2 / (1000000 * point (j+1) * (10000000-point (j+1)))
theorem bill : ((List.range 428).map cell).sum = 2912910522 := by decide +kernel

lemma margin_range (hx : 0.286 ≤ x) : 0.1 ≤ margin x ∧ 2*margin x ≤ 1/2 := by
  have hr : drop x ≤ 0.21187 :=
    max_le (by norm_num) ((min_le_left ..).trans (by linarith only [hx]))
  have hz : 0 ≤ drop x := le_max_left ..
  unfold margin
  constructor <;> linarith only [hr,hz]

lemma residue_eq (j : ℕ) : (residue j : ℝ) = 10000000000*margin (Apricot.grid j) := by
  have h := (margin_range (grid_start j)).1
  rw [residue,nat_max_diff,Nat.cast_mul,removed_eq]
  push_cast
  unfold margin at h ⊢
  rw [max_eq_right (by linarith only [h])]
  ring

lemma cell_fee (hj : j < 428) :
    (cell j:ℝ)/100000000000 ≤ factor (Apricot.grid j) (Apricot.grid (j+1)) * (margin (Apricot.grid j))^2 := by
  have hu : point (j+1) ≤ 10000000 := by unfold point;omega
  have ha := Nat.div_mul_le_self (9999*4999*residue j^2)
    (1000000*point (j+1)*(10000000-point (j+1)))
  have hr : (cell j:ℝ) * (1000000 * (point (j+1):ℝ) * ((10000000-point (j+1):ℕ):ℝ)) ≤
      9999*4999*(residue j:ℝ)^2 := by exact_mod_cast ha
  rw [Nat.cast_sub hu,residue_eq] at hr
  have h₁ := grid_start (j+1)
  have h₂ := grid_end hj
  have hp : 0 < Apricot.grid (j+1)*(1-Apricot.grid (j+1)) := mul_pos (by linarith) (by linarith)
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ hp]
  have eq : Apricot.grid (j+1) - Apricot.grid j = 0.0004999 := by unfold Apricot.grid point;push_cast;ring
  rw [eq]
  change _ * ((point _ : ℝ)/10000000 * (1 - (point _ : ℝ)/10000000)) ≤ _
  push_cast at hr
  linarith only [hr]

def due (j : ℕ) := factor (Apricot.grid j) (Apricot.grid (j+1)) * margin (Apricot.grid j)^2

lemma sum_fee_at (n : ℕ) (hn : n ≤ 428) (h : ((List.range n).map cell).sum = 2912910522) :
    0.0291291 ≤ ∑ j ∈ range n, due j := by
  have ht (j : ℕ) (hj : j ∈ range n) : (cell j:ℝ)/100000000000 ≤ due j :=
    cell_fee ((mem_range.mp hj).trans_le hn)
  refine le_trans ?_ (sum_le_sum ht)
  rw [←sum_div,←Nat.cast_sum,nat_table,h]
  norm_num

lemma sum_fee : 0.0291291 ≤ ∑ j ∈ range 428, due j :=
  sum_fee_at 428 le_rfl bill

end
end Linnik2.Finch.Hazel

end

/- HazelValue -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

lemma tag_loss (hj : j ≤ 124) (ht : 0 < log X) (ha : Sedge.pack j X ⊆ Ico 1 q)
    (hp : p.Prime) (hq : q.Prime) (hl : 0.286*log X < log p) :
    worth (Sedge.pack j X) (tag X) - pulse (Sedge.pack j X) (tag X) ((p*q:ℕ):ℤ) ≤
      0.72 * (p * bucket (Sedge.pack j X) p) := by
  simp only [worth,pulse,bucket,←sum_sub_distrib,sum_filter,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have he := mem_Ico.mp (ha hn)
  have hw := wave_error hp hq he.1 he.2
  rw [mul_comm (mu n),←mul_sub]
  by_cases hd : p ∣ n
  · have hh : big X n := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.ne_of_gt he.1⟩,hl⟩
    rw [Skew.Band.Hazel.tag_eq hj ht hn,ite_eq_left hh,ite_eq_left hd]
    rw [ite_eq_left hd] at hw
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  rw [ite_eq_right hd] at hw ⊢
  rw [mul_zero,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Skew.Band.Hazel.bounds ..).1 hw

open Cubes.Full Cubes.Full.Willow
theorem value :
    ∀ᶠ X : ℕ in atTop, ∀ {p q : ℕ} {x : ℝ}, p.Prime → q.Prime →
      0.286 ≤ x → x * log X < log p → 0.5*log X < log q →
      (margin x + 0.1264301 + 0.21 * refund X)*log X ≤
        0.75 * Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) := by
  obtain ⟨C,hC⟩ := harmonic_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,Rect.gain_at,ht.eventually_ge_atTop (10000000*(C+1))]
    with X H hg hx
  intro p q x hp hq hl hr hq'
  have hT : 0 < log X := by linarith only [H.log]
  have ha : Icc 1 (limit X) ⊆ Ico 1 q := fun _ hn =>
    mem_Ico.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans_lt (qtall H hq hq')⟩
  have hu := (tag_loss (j:=124) le_rfl hT ((pack_small H).trans ha) hp hq
    ((mul_le_mul_of_nonneg_right hl hT.le).trans_lt hr)).trans
    (mul_le_mul_of_nonneg_left (bucket_high le_rfl H hC hx hp hl hr) (by norm_num))
  rw [price_eq] at hg
  change Haz.capital X - Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) ≤ _ at hu
  unfold margin
  linarith only [hu,hg,(net hT).1,(net hT).2.2,hT]

end
end Linnik2.Finch.Hazel

end

/- HazelDefect -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)

def debt (X : ℕ) (i : ZMod X) :=
  0.59*Cubes.Full.Crown.P X i - 0.75*V X i

def defect (B : ℕ) (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ) (i : ZMod X) :=
  color ℓ i * ((debt X i - L B X i * F i)^2 +
    base B X * Fig.shell X i * Fig.loss (F i + 1))

lemma defect_nn (hh : 0 ≤ base B X) (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ) (i : ZMod X) :
    0 ≤ defect B ℓ F i :=
  mul_nonneg (color_nn ..) (add_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg hh (Fig.shell_nn ..)) (le_max_right ..)))
lemma tangent (ha : 0.286 ≤ a) (hT : 0 ≤ T) (h₁ : 0 ≤ x)
    (h₂ : x ≤ 0.1264301*T) (hu : 0 ≤ u)
    (hv : (margin a + 0.1264301 + 0.21*u)*T ≤ 0.75*v) (z : ℝ) :
    (margin a ^ 2+0.04*u) * T ^ 2 ≤ (0.59*0 - 0.75*v - x*z)^2 + x*(T/2)*Fig.loss (z+1) := by
  have h : (margin a+0.21*u) * T ≤ 0.75*v-x := by linarith only [hv,h₂]
  have hl : 0 ≤ Fig.loss (z+1) := le_max_right ..
  have hg : -(z+1) ≤ Fig.loss (z+1) := le_max_left ..
  obtain ⟨h₃,h₄⟩ := margin_range ha
  have he := mul_le_mul_of_nonneg_left
    (show (margin a+0.21*u)*T ≤ 0.75*v+x*z+x*Fig.loss (z+1) by
      linarith only [h,mul_le_mul_of_nonneg_left hg h₁]) (mul_nonneg (show 0 ≤ margin a by linarith) hT)
  have ht := mul_le_mul_of_nonneg_right h₄ (mul_nonneg (mul_nonneg h₁ hT) hl)
  have hh := mul_le_mul_of_nonneg_right (show 0.04 ≤ 0.42*margin a by linarith only [h₃])
    (mul_nonneg hu (sq_nonneg T))
  linarith only [he,ht,hh,sq_nonneg (0.75*v+x*z-margin a*T)]

end
end Linnik2.Finch.Hazel

end

/- HazelLocal -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}

def credit (j : ℕ) (u : ℝ) := factor (Apricot.grid j) (Apricot.grid (j+1)) * (margin (Apricot.grid j)^2+0.04*u)

lemma credit_le (hj : j < 428) (hu : 0 ≤ u) :
    due j+0.00007*u ≤ credit j u := by
  have h₁ := grid_start (j+1)
  have h₂ := grid_end hj
  have hp : 0 < Apricot.grid (j+1)*(1-Apricot.grid (j+1)) := mul_pos (by linarith) (by linarith)
  have h₀ : 0.00007 ≤ factor (Apricot.grid j) (Apricot.grid (j+1)) * 0.04 := by
    rw [factor,div_mul_eq_mul_div,le_div_iff₀ hp]
    have eq : Apricot.grid (j+1) - Apricot.grid j = 0.0004999 := by unfold Apricot.grid point;push_cast;ring
    rw [eq]
    linarith only [sq_nonneg (Apricot.grid (j+1)-0.5)]
  rw [due,credit,mul_add,←mul_assoc _ 0.04]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀ hu)

lemma credit_total (hu : 0 ≤ u) :
    0.0291291+0.0231*u ≤ ∑ j ∈ range 428, credit j u := by
  have he := sum_le_sum (s:=range 428) fun j hj => credit_le (mem_range.mp hj) hu
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
  linarith only [he,sum_fee,hu]

theorem defect_batch (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] (hj : j < 428) :
    ∀ᶠ X : ℕ in atTop, ∀ F : ZMod X → ℝ,
    credit j (refund X) * (X*log X) ≤ ∑ i ∈ batch X ℓ (Apricot.grid j) (Apricot.grid (j+1)), defect B ℓ F i := by
  have ha := grid_start j
  have hl := grid_incr (Nat.lt_succ_self j)
  have hb := grid_end (j:=j+1) hj
  filter_upwards [batch_count (by linarith only [ha]) hl hb ℓ,base_lower hB,base_upper hB,
    short_fit hB,large_factor w,value,refund_nn] with X hc h₁ h₂ h₃ h₄ h₅ h₆ F
  have ht := log_natCast_nonneg X
  have he := (show 0 ≤ 0.1264299*log X by positivity).trans h₁
  refine hc _ (add_nonneg (sq_nonneg (margin (Apricot.grid j))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.04) h₆)) _ ?_
  intro p hp q hq
  obtain ⟨hp,hp',_⟩ := in_begin hb hp
  obtain ⟨hq',hr,_⟩ := in_follow hp hq
  have hh := (mul_le_mul_of_nonneg_right ha ht).trans_lt hp'
  have hg := prodAt_rough hp hh hq
  have hv : (margin (Apricot.grid j) + 0.1264301 + 0.21*refund X)*log X ≤ 0.75 * V X (prodAt X p q) := by
    rw [V,prodAt_val hp hq]
    exact h₅ hp hq' ha hp' hr
  rw [defect,color_product hp (h₄ hp hh) hq,debt,prime_vanish hp hq,h₃ _ hg,
    Fig.shell,ite_eq_left hg,mul_comm (margin _ ^ 2 + _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent ha ht he h₂ h₆ hv _) (Nat.cast_nonneg _)

end
end Linnik2.Finch.Hazel

end

/- PlumBasis -/
section
namespace Linnik2.Finch.Hazel.Plum
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (tag)
open Apricot

def margin (a : ℝ) := 0.2233339 - 0.75 * drop a

lemma tag_loss (ha : A ⊆ Ico 1 q) (hp : p.Prime) (hq : q.Prime) :
    worth A (tag X) - pulse A (tag X) ((p*q:ℕ):ℤ) ≤ (p:ℝ) * bucket A p := by
  simp only [worth,pulse,bucket,←sum_sub_distrib,sum_filter,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have he := mem_Ico.mp (ha hn)
  have hw := wave_error hp hq he.1 he.2
  rw [mul_comm (mu n),←mul_sub]
  obtain ⟨h₁,h₂⟩ := Skew.Band.Hazel.bounds X n
  refine (mul_le_mul_of_nonneg_left hw h₁).trans ?_
  split
  · exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (mu_nonneg _)) h₂
  rw [mul_zero,mul_zero]

lemma bucket_middle (hj : j ≤ 124) (H : Large X) (hC : Harmonic C)
    (ht : 10000000*(C+1) ≤ log X) (hp : p.Prime)
    (hl : 0.214 ≤ a) (hr : a*log X < log p) :
    (p:ℝ) * bucket (Sedge.pack j X) p ≤ (drop a+0.000001)*log X := by
  have hT : 0 < log X := by linarith only [H.log]
  have hl' : 0 ≤ a := by linarith
  have he := bulk_middle hC.pos (T:=log X) ht
    ((mul_le_mul_of_nonneg_right hl hT.le).trans hr.le) hl' hp
  refine (bucket_le hC hp (pack_subset hj H) (mul_nonneg (drop_bounds hl').1 hT.le) ?_).trans he
  exact fun n hn hd => pack_multiple hj hT hp ((le_div_iff₀ hT).mpr hr.le) hn hd
open Cubes.Full Cubes.Full.Willow
theorem value :
    ∀ᶠ X : ℕ in atTop, ∀ {p q : ℕ} {x : ℝ}, p.Prime → q.Prime →
      0.214 ≤ x → x * log X < log p → 0.5*log X < log q →
      (margin x + 0.1264301)*log X ≤
        0.75 * Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) := by
  obtain ⟨C,hC⟩ := harmonic_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,Rect.gain_at,refund_nn,ht.eventually_ge_atTop (10000000*(C+1))]
    with X H hg hR hx
  intro p q x hp hq hl hr hq'
  have hT : 0 < log X := by linarith only [H.log]
  have ha : Icc 1 (limit X) ⊆ Ico 1 q := fun _ hn =>
    mem_Ico.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans_lt (qtall H hq hq')⟩
  have hu := (tag_loss (X:=X) ((pack_small H).trans ha) hp hq).trans
    (bucket_middle le_rfl H hC hx hp hl hr)
  rw [price_eq] at hg
  change Haz.capital X - Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) ≤ _ at hu
  unfold margin
  linarith only [hu,hg,(net hT).1,(net hT).2.2,hT,mul_nonneg (show 0 ≤ refund X from hR) hT.le]

end
end Linnik2.Finch.Hazel.Plum

end

/- PlumTable -/
section
namespace Linnik2.Finch.Hazel.Plum
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (tag)
open Apricot
def point (j : ℕ) : ℕ := 2140144 + 4999*j
def grid (j : ℕ) := (point j:ℝ)/10000000
def removed (j : ℕ) := min (4978700 - point j) (8732800 - 2 * point j)
lemma grid_incr : StrictMono grid := by
  intro m n h
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact Nat.cast_lt.mpr (by unfold point;omega)

lemma grid_start (j : ℕ) : 0.214 ≤ grid j :=
  le_trans (by norm_num [grid,point] : (0.214:ℝ) ≤ grid 0) (grid_incr.monotone (Nat.zero_le _))

lemma grid_end (hj : j ≤ 144) : grid j ≤ 0.49999 :=
  le_trans (grid_incr.monotone hj) (by norm_num [grid,point])

lemma removed_eq (j : ℕ) : (removed j:ℝ) = 10000000 * drop (grid j) := by
  unfold removed drop grid
  rw [Nat.cast_min,nat_max_diff,nat_max_diff,mul_max_of_nonneg _ _ (by norm_num),
    mul_min_of_nonneg _ _ (by norm_num),mul_zero,max_min_distrib_left]
  push_cast
  congr 2 <;> ring
def residue (j : ℕ) := 2233339000 - 750 * removed j
def cell (j : ℕ) := 9999*4999*residue j^2 / (1000000 * point (j+1) * (10000000-point (j+1)))
theorem bill : ((List.range 144).map cell).sum = 60427476 := by decide +kernel

lemma margin_range (hx : 0.214 ≤ x) : 0.01 ≤ margin x ∧ 2*margin x ≤ 1/2 := by
  have hr : drop x ≤ 0.28387 :=
    max_le (by norm_num) ((min_le_left ..).trans (by linarith only [hx]))
  have hz : 0 ≤ drop x := le_max_left ..
  unfold margin
  constructor <;> linarith only [hr,hz]

lemma residue_eq (j : ℕ) : (residue j : ℝ) = 10000000000*margin (grid j) := by
  have h := (margin_range (grid_start j)).1
  rw [residue,nat_max_diff,Nat.cast_mul,removed_eq]
  push_cast
  unfold margin at h ⊢
  rw [max_eq_right (by linarith only [h])]
  ring

lemma cell_fee (hj : j < 144) :
    (cell j:ℝ)/100000000000 ≤ factor (grid j) (grid (j+1)) * (margin (grid j))^2 := by
  have hu : point (j+1) ≤ 10000000 := by unfold point;omega
  have ha := Nat.div_mul_le_self (9999*4999*residue j^2)
    (1000000*point (j+1)*(10000000-point (j+1)))
  have hr : (cell j:ℝ) * (1000000 * (point (j+1):ℝ) * ((10000000-point (j+1):ℕ):ℝ)) ≤
      9999*4999*(residue j:ℝ)^2 := by exact_mod_cast ha
  rw [Nat.cast_sub hu,residue_eq] at hr
  have h₁ := grid_start (j+1)
  have h₂ := grid_end hj
  have hp : 0 < grid (j+1)*(1-grid (j+1)) := mul_pos (by linarith) (by linarith)
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ hp]
  have eq : grid (j+1) - grid j = 0.0004999 := by unfold grid point;push_cast;ring
  rw [eq]
  change _ * ((point _ : ℝ)/10000000 * (1 - (point _ : ℝ)/10000000)) ≤ _
  push_cast at hr
  linarith only [hr]

def due (j : ℕ) := factor (grid j) (grid (j+1)) * margin (grid j)^2

lemma sum_fee_at (n : ℕ) (hn : n ≤ 144) (h : ((List.range n).map cell).sum = 60427476) :
    0.00060427 ≤ ∑ j ∈ range n, due j := by
  have ht (j : ℕ) (hj : j ∈ range n) : (cell j:ℝ)/100000000000 ≤ due j :=
    cell_fee ((mem_range.mp hj).trans_le hn)
  refine le_trans ?_ (sum_le_sum ht)
  rw [←sum_div,←Nat.cast_sum,nat_table,h]
  norm_num

lemma sum_fee : 0.00060427 ≤ ∑ j ∈ range 144, due j :=
  sum_fee_at 144 le_rfl bill

lemma edge : grid 144 = Apricot.grid 0 := by norm_num [grid,point,Apricot.grid,Apricot.point]

end
end Linnik2.Finch.Hazel.Plum

end

/- PlumLocal -/
section
namespace Linnik2.Finch.Hazel.Plum
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (tag)
open Apricot
open Cubes.Full
open Cubes.Full.Willow.Rect (base_lower)
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
variable {F : ZMod X → ℝ}

lemma large_factor (w : ℕ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ {p : ℕ}, p.Prime → 0.214*log X < log p → p.Coprime w := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (6*log w)] with X h
  intro p hp hl
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hp.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos w) hd))
  change 6*log w ≤ log X at h
  linarith only [hl,hm,h,log_natCast_nonneg w]

lemma tangent (ha : 0.214 ≤ a) (hT : 0 ≤ T) (h₁ : 0 ≤ x)
    (h₂ : x ≤ 0.1264301*T) (hv : (margin a + 0.1264301)*T ≤ 0.75*v) (z : ℝ) :
    margin a ^ 2 * T ^ 2 ≤ (0.59*0 - 0.75*v - x*z)^2 + x*(T/2)*Fig.loss (z+1) := by
  have h : margin a * T ≤ 0.75*v-x := by linarith only [hv,h₂]
  have hl : 0 ≤ Fig.loss (z+1) := le_max_right ..
  have hg : -(z+1) ≤ Fig.loss (z+1) := le_max_left ..
  obtain ⟨h₃,h₄⟩ := margin_range ha
  have he := mul_le_mul_of_nonneg_left
    (show margin a*T ≤ 0.75*v+x*z+x*Fig.loss (z+1) by
      linarith only [h,mul_le_mul_of_nonneg_left hg h₁]) (mul_nonneg (show 0 ≤ margin a by linarith only [h₃]) hT)
  have ht := mul_le_mul_of_nonneg_right h₄ (mul_nonneg (mul_nonneg h₁ hT) hl)
  linarith only [he,ht,sq_nonneg (0.75*v+x*z-margin a*T)]

theorem defect_batch (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] (hj : j < 144) :
    ∀ᶠ X : ℕ in atTop, ∀ F : ZMod X → ℝ,
    due j * (X*log X) ≤ ∑ i ∈ batch X ℓ (grid j) (grid (j+1)), Hazel.defect B ℓ F i := by
  have ha := grid_start j
  have hl := grid_incr (Nat.lt_succ_self j)
  have hb := grid_end (j:=j+1) hj
  filter_upwards [batch_count (by linarith only [ha]) hl hb ℓ,base_lower hB,base_upper hB,
    short_fit hB,large_factor w,value] with X hc h₁ h₂ h₃ h₄ h₅ F
  have ht := log_natCast_nonneg X
  have he := (show 0 ≤ 0.1264299*log X by positivity).trans h₁
  refine hc _ (sq_nonneg (margin (grid j))) _ ?_
  intro p hp q hq
  obtain ⟨hp,hp',_⟩ := in_begin hb hp
  obtain ⟨hq',hr,_⟩ := in_follow hp hq
  have hh := (mul_le_mul_of_nonneg_right ha ht).trans_lt hp'
  have hg : Fig.Rough X (prodAt X p q).val := ⟨p,q,hp,hq',hh,hr,prodAt_val hp hq⟩
  have hv : (margin (grid j)+0.1264301)*log X ≤ 0.75*V X (prodAt X p q) := by
    rw [V,prodAt_val hp hq]
    exact h₅ hp hq' ha hp' hr
  rw [Hazel.defect,color_product hp (h₄ hp hh) hq,Hazel.debt,prime_vanish hp hq,h₃ _ hg,
    Fig.shell,ite_eq_left hg,mul_comm (margin _ ^ 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent ha ht he h₂ hv _) (Nat.cast_nonneg _)

lemma separated (ℓ : (ZMod w)ˣ) (i j : ℕ) (hi : i < 144) (hj : j < 144) (hne : i ≠ j) (X : ℕ) :
    Disjoint (batch X ℓ (grid i) (grid (i+1))) (batch X ℓ (grid j) (grid (j+1))) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact batch_disjoint (grid_incr.monotone h) (grid_end hi) (grid_end hj) ℓ (log_natCast_nonneg _)
  exact (batch_disjoint (grid_incr.monotone h) (grid_end hj) (grid_end hi) ℓ (log_natCast_nonneg _)).symm

end
end Linnik2.Finch.Hazel.Plum

end

/- HazelSaving -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}

lemma lower_total [NeZero X] (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ)
    (hh : 0 ≤ base B X)
    (hg : 0 ≤ refund X)
    (hl : ∀ j ∈ range 144, Plum.due j * (X*log X) ≤
      ∑ i ∈ batch X ℓ (Plum.grid j) (Plum.grid (j+1)), defect B ℓ F i)
    (ht : ∀ j ∈ range 428, credit j (refund X) * (X*log X) ≤
      ∑ i ∈ batch X ℓ (Apricot.grid j) (Apricot.grid (j+1)), defect B ℓ F i) :
    (0.02973337+0.0231*refund X) * log X ≤ 𝔼 i, defect B ℓ F i := by
  let U j := batch X ℓ (Apricot.grid j) (Apricot.grid (j+1))
  have he : Set.PairwiseDisjoint (↑(range 428)) U :=
    fun i hi j hj hn => separated ℓ i j (mem_range.mp hi) (mem_range.mp hj) hn X
  let R j := batch X ℓ (Plum.grid j) (Plum.grid (j+1))
  have dr : Set.PairwiseDisjoint (↑(range 144)) R :=
    fun i hi j hj hn => Plum.separated ℓ i j (mem_range.mp hi) (mem_range.mp hj) hn X
  have dis : Disjoint ((range 144).biUnion R) ((range 428).biUnion U) := by
    refine disjoint_left.mpr fun i h₁ h₂ => ?_
    obtain ⟨j,hj,h₃⟩ := mem_biUnion.mp h₁
    obtain ⟨k,hk,h₄⟩ := mem_biUnion.mp h₂
    have hg := (Plum.grid_incr.monotone (show j+1 ≤ 144 from mem_range.mp hj)).trans
      (Plum.edge.trans_le (grid_incr.monotone (Nat.zero_le k)))
    exact disjoint_left.mp
      (batch_disjoint hg (Plum.grid_end (mem_range.mp hj)) (grid_end (mem_range.mp hk)) ℓ
        (log_natCast_nonneg _)) h₃ h₄
  have hnn : 0 ≤ (X:ℝ)*log X := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos X)),
    mul_assoc,mul_comm (log X)]
  have hr : 0.02973337+0.0231*refund X ≤
      (∑ j ∈ range 144, Plum.due j) + ∑ j ∈ range 428, credit j (refund X) := by
    linarith only [Plum.sum_fee,credit_total hg]
  refine (mul_le_mul_of_nonneg_right hr hnn).trans ?_
  rw [add_mul,sum_mul,sum_mul]
  refine (add_le_add (sum_le_sum hl) (sum_le_sum ht)).trans ?_
  rw [←sum_biUnion he,←sum_biUnion dr,←sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => defect_nn hh ℓ F i

theorem saving (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ F : ZMod X → ℝ,
    (0.02973337+0.0231*refund X) * log X ≤ 𝔼 i, defect B ℓ F i := by
  filter_upwards [base_lower hB,refund_nn,
    (eventually_all_finset (range 144)).mpr fun j hj => Plum.defect_batch hB ℓ (mem_range.mp hj),
    (eventually_all_finset (range 428)).mpr fun j hj =>
    defect_batch hB ℓ (mem_range.mp hj)] with X hh hg hp h
  intro _ F
  have ht := log_natCast_nonneg X
  exact lower_total ℓ F (by linarith only [hh,ht]) hg (fun j hj => hp j hj F) fun j hj => h j hj F

end
end Linnik2.Finch.Hazel

end

/- HazelColor -/
section
section
namespace Linnik2.Cubes.Full.Willow.Haz
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Willow.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

theorem colored_V (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 x, Crown.color l x * V X x^2) ≤ price X + 2 := by
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  filter_upwards [large,estimate_V,stripe_eval w 5 (by norm_num) (inv_pos.mpr hp)]
    with X H hV h
  intro _
  have ht := single_paint l (V X) (ε:=(w.totient:ℝ)⁻¹) (by
    unfold V Skew.Band.Hazel.carrier
    exact h (f:=Skew.Band.Hazel.tag X) (Skew.Band.Sedge.pack_small H) (fun _ _ => (Skew.Band.Hazel.tag_abs ..).trans (by norm_num)) l)
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at ht
  change (𝔼 x, color l x * V X x^2) ≤ price X + 2
  simp only [color,mul_assoc,←mul_expect]
  linarith only [ht,hV.1]

end
end Linnik2.Cubes.Full.Willow.Haz
end

end

/- HazelPrice -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}

open Cubes.Full.Willow (old_mul L_on_old_prime rootCost)
open Cubes.Full.Crown (P P_square colored_PNT)

lemma debt_point {u v c r T : ℝ} (hc : 0 ≤ c) (hu : u^2 ≤ T*u) (hv : v*u = r*u) :
    c*(0.59*u - 0.75*v)^2 ≤
      (0.3481*T-0.885*r)*(c*u) + 0.5625*(c*v^2) := by
  linear_combination 0.3481 * mul_le_mul_of_nonneg_left hu hc - 0.885*c*hv

lemma debt_mean [NeZero X] (H : Large X) (ℓ : (ZMod w)ˣ) :
    (𝔼 i, color ℓ i * debt X i ^ 2) ≤
      (0.3481*log X-0.885*capital X)*(𝔼 i, color ℓ i * P X i) +
      0.5625*(𝔼 i, color ℓ i * V X i ^ 2) := by
  rw [mul_expect,mul_expect,←expect_add_distrib]
  exact expect_le_expect fun i _ =>
    debt_point (color_nn ℓ i) (P_square i) (old_mul (V_on_prime H i))

theorem debt_bound (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 i, color ℓ i * debt X i ^ 2) ≤ (0.1913852 + 0.0231*refund X)*log X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,Cubes.Full.Willow.Rect.gain_at,colored_V ℓ,cap_bounds,
    colored_PNT ℓ (by norm_num : (0:ℝ)<0.00000001),ht.eventually_ge_atTop 10000000]
    with X H hg hV hC hp hx
  change 10000000 ≤ log X at hx
  intro _
  have hm : |0.3481*log X-0.885*capital X| ≤ 10*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,hx]
  have he := mul_le_mul hm hp (abs_nonneg _) (by linarith only [hx])
  rw [←abs_mul] at he
  rw [price_eq] at hg
  obtain ⟨hc,hc',hr⟩ := net (show 0 < log X by linarith only [hx])
  refine (debt_mean H ℓ).trans ?_
  linarith only [(abs_le.mp he).2,hg,hx,hV,hc,hc',hr]

end
end Linnik2.Finch.Hazel

end

/- HazelSquare -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}
open Cubes.Full.Willow (old_mul L_on_old_prime rootCost)
open Cubes.Full.Crown (P P_square colored_PNT)

def earnings (ℓ : (ZMod w)ˣ) (P₀ U W F : ZMod X → ℝ) (i : ZMod X) :=
  1.18*(color ℓ i * P₀ i * F i) - 1.5*(color ℓ i * U i * F i) -
    color ℓ i * W i * F i^2

def shortfall (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ) (i : ZMod X) :=
  color ℓ i * (Fig.shell X i * Fig.loss (F i+1))

lemma close_square (hB : 0 < base B X) (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ)
    (i : ZMod X) (hp : L B X i * P X i = base B X * P X i) :
    base B X*(earnings ℓ (P X) (Cubes.Full.Willow.Haz.charge B X) (rootCost B X) F i - shortfall ℓ F i) =
      color ℓ i * debt X i ^ 2 - defect B ℓ F i := by
  unfold earnings Cubes.Full.Willow.Haz.charge rootCost defect debt shortfall
  field_simp
  linear_combination -1.18*color ℓ i * F i * hp

theorem projected_gain (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ F : ZMod X → ℝ,
    (𝔼 i, (earnings ℓ (P X) (Cubes.Full.Willow.Haz.charge B X) (rootCost B X) F i - shortfall ℓ F i)) ≤ 1.27859 := by
  filter_upwards [Skew.Band.Willow.Mean.large,saving hB ℓ,debt_bound ℓ,base_lower hB,L_on_old_prime hB]
    with X H hs hd hh hp
  intro _ F
  have hb : 0 < base B X := by linarith only [hh,H.log]
  apply le_of_mul_le_mul_left _ hb
  rw [mul_expect,expect_congr rfl (fun i _ => close_square hb ℓ F i (hp i)),expect_sub_distrib]
  linarith only [hs F,hd,hh,H.log]

end
end Linnik2.Finch.Hazel

end

/- HazelLinear -/
section
/- SiftApprox -/
section
namespace Linnik2.Cubes.Full.Willow.Haz
open Linnik2.Skew.Band.Mean (high)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

lemma rate_bound {T D : ℝ} (ht : 0 < T) (hd : 0.1264299*T ≤ D) : 0 ≤ T/D ∧ T/D ≤ 9 :=
  ⟨div_nonneg ht.le (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma approx_price [NeZero X] (H : Large X) (h₀ : 0.1264299*log X ≤ base B X)
    (hu : (𝔼 x : ZMod X, high u B X x.val ^ 2) ≤ (ε*0.1264299)^2/51 * log X)
    (hv : (𝔼 x : ZMod X, V X x ^ 2) ≤ 51*log X) (he : 0 < ε) :
    (𝔼 x : ZMod X, |charge B X x - rateX B X * Skew.Band.Hazel.blend 124 X u x.val|) ≤ ε := by
  have ht : 0 < log X := by linarith [H.log]
  have hd : 0 < base B X := by linarith
  have hh (x : ZMod X) :
      |charge B X x - rateX B X * Skew.Band.Hazel.blend 124 X u x.val| =
        |high u B X x.val| * |V X x| / base B X := by
    rw [←abs_mul,← abs_of_pos hd,←abs_div]
    congr 1
    simp only [charge,rateX,Skew.Band.Hazel.blend,Skew.Band.Willow.Mean.normalize,tagged,high,V,L,Int.natAbs_natCast]
    field_simp
  simp only [hh,←expect_div]
  rw [div_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  refine (expect_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  simp only [sq_abs]
  refine (mul_le_mul hu hv (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  calc
    _ = (ε*(0.1264299*log X))^2 := by ring
    _ ≤ _ := by gcongr

theorem approx_charge (he : 0 < ε) :
    ∃ u : ℝ → ℝ, Shape u ∧ ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      0 ≤ rateX B X ∧ rateX B X ≤ 9 ∧
      (𝔼 x : ZMod X, |charge B X x - rateX B X * Skew.Band.Hazel.blend 124 X u x.val|) ≤ ε := by
  obtain ⟨u,hu,h⟩ := approximation (show 0 < (ε*0.1264299)^2/51 by positivity)
  refine ⟨u,hu,?_⟩
  intro B hb
  filter_upwards [large,Rect.base_lower hb,h B hb,estimate_V] with X H h₀ ha hv
  intro _
  have hx := rate_bound (by linarith [H.log] : 0 < log X) h₀
  exact ⟨hx.1,hx.2,approx_price H h₀ ha hv.2 he⟩

end
end Linnik2.Cubes.Full.Willow.Haz
end

end

/- HazelMix -/
section
section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

lemma early_fit (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop,
      enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X ∧
      ∀ q ∈ enlarged B (smoothLength X), Skew.Band.Hazel.tag X q = 1 := by
  have hn : size a < (0.286:ℝ) := by norm_num [size,a]
  filter_upwards [large,Half.power_fit (W:=1) (wheel B:ℝ) hn,Rect.early_fit hb] with X H h ht
  rw [one_mul] at h
  have hx := H.pos
  have hs := mul_le_mul_of_nonneg_left (Skew.Band.Willow.cutoff_size hx (size a)) (Nat.cast_nonneg (wheel B))
  rw [Real.rpow_def_of_pos (by positivity) (0.286:ℝ),mul_comm (log _)] at h
  refine ⟨ht.1,fun q hq => ?_⟩
  have hu := (mem_Icc.mp (mem_filter.mp (expand_outside hb hq)).1).2
  have he : (q:ℝ) < exp (0.286 * log X) :=
    (Nat.cast_le.mpr hu).trans_lt (by rw [Nat.cast_mul];exact hs.trans_lt h)
  refine prod_eq_one fun p hp => ?_
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp hp
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero h₃) h₂)
  exact ite_eq_right (not_lt_of_ge ((log_le_iff_le_exp (Nat.cast_pos.mpr h₁.pos)).mpr (hv.trans he.le)))

end
end Linnik2.Cubes.Full.Willow.Haz
end

section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Linnik2.Skew.Band (mu)

def spice (B X : ℕ) (t : ℝ) (q : ℕ) :=
  Skew.Band.Hazel.tag X q + if q ∈ enlarged B (smoothLength X) then t else 0

lemma spice_abs (_H : Large X) (ht : |t| ≤ 1) :
    ∀ q ∈ Skew.Band.Sedge.pack 124 X, |spice B X t q| ≤ 6 := by
  refine fun q _ => ?_
  have ha : |Skew.Band.Hazel.tag X q| ≤ 5 := (Skew.Band.Hazel.tag_abs ..).trans (by norm_num)
  unfold spice
  split
  · exact (abs_add_le _ _).trans ((add_le_add ha ht).trans (by norm_num))
  rw [add_zero]
  exact ha.trans (by norm_num)

variable {S : Finset ℕ}
lemma spice_sum (hs : enlarged B (smoothLength X) ⊆ S)
    (t : ℝ) (f : ℕ → ℝ) :
    (∑ q ∈ S, (if q ∈ enlarged B (smoothLength X) then t else 0)*f q) =
      t * ∑ q ∈ enlarged B (smoothLength X), f q := by
  rw [mul_sum,←sum_subset hs (f:=fun q => (if q ∈ enlarged B (smoothLength X)
    then t else 0)*f q) (by intro q _ hq;simp [hq])]
  exact sum_congr rfl fun q hq => by simp [hq]

lemma spice_pulse (hs : enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X) (t : ℝ) (x : ZMod X) :
    pulse (Skew.Band.Sedge.pack 124 X) (spice B X t) x.val = V X x + t * L B X x := by
  rw [V,Skew.Band.Hazel.carrier,L,Half.box,pulse,pulse,pulse]
  simp only [spice,add_mul,sum_add_distrib,one_mul]
  rw [spice_sum hs]

lemma spice_gram (hb : 0 < B) (hs : enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X)
    (hp : ∀ q ∈ enlarged B (smoothLength X), Skew.Band.Hazel.tag X q = 1) :
    gram (Skew.Band.Sedge.pack 124 X) (spice B X 1) - gram (Skew.Band.Sedge.pack 124 X) (spice B X (-1)) = 4 * base B X := by
  rw [gram,gram,←sum_sub_distrib,base,←Half.den_eq hb]
  refine Eq.trans ?_ (spice_sum hs 4 mu)
  apply sum_congr rfl
  intro q _
  by_cases hq : q ∈ enlarged B (smoothLength X)
  · simp only [spice,hq,hp q hq,ite_true]
    ring
  simp [spice,hq]

end
end Linnik2.Cubes.Full.Willow.Haz
end

section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

lemma spice_difference (hs : enlarged B (smoothLength X) ⊆ Skew.Band.Sedge.pack 124 X) (x : ZMod X) :
    pulse (Skew.Band.Sedge.pack 124 X) (spice B X 1) x.val ^2 -
    pulse (Skew.Band.Sedge.pack 124 X) (spice B X (-1)) x.val ^2 = 4 * (L B X x * V X x) := by
  rw [spice_pulse hs,spice_pulse hs]
  ring

theorem cross_mean (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      |(𝔼 x : ZMod X, L B X x * V X x) - base B X| ≤ 1 := by
  filter_upwards [large,early_fit hb,eval_pulse 6 (by norm_num) zero_lt_one]
    with X H ht h
  intro _
  have hp := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=1) H (by norm_num))
  have hm := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=-1) H (by norm_num))
  have he := expect_congr (s := (univ : Finset (ZMod X))) rfl
    (fun x _ => spice_difference ht.1 x)
  rw [expect_sub_distrib,←mul_expect] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hm,he,spice_gram hb ht.1 ht.2]

theorem cross_residues (hb : 0 < B) (w : ℕ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ l s : (ZMod w)ˣ,
      |𝔼 x : ZMod X, strokes l s x.val * (L B X x * V X x)| ≤ 1 := by
  filter_upwards [large,early_fit hb,stripe_eval w 6 (by norm_num) zero_lt_one]
    with X H ht h
  intro _ l s
  have hp := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=1) H (by norm_num)) l s
  have hm := h (Skew.Band.Sedge.pack_small H) (spice_abs (B:=B) (t:=-1) H (by norm_num)) l s
  have he := expect_congr (s := (univ : Finset (ZMod X))) rfl
    (fun x _ => congrArg (strokes l s x.val * ·) (spice_difference ht.1 x))
  simp only [mul_sub,expect_sub_distrib,mul_left_comm _ (4:ℝ),←mul_expect] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hm,he]

end
end Linnik2.Cubes.Full.Willow.Haz
end

end

/- HazelClass -/
section
section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus factors_mod mod_pos ordinary ordinary_eq Invariant inv_at)

lemma charge_support (x : ZMod X) (hn : ¬IsUnit (x.val : ZMod (modulus n))) :
    L n.factorial X x = 0 := by
  rw [ZMod.isUnit_iff_coprime] at hn
  have h : ¬(modulus n).Coprime x.val := fun e => hn e.symm
  have hh : pulse (hub (wheel n.factorial)) (fun _ => 1) x.val = 0 := by
    have ht := ordinary_eq (mod_pos n) x.val
    rw [ordinary,ite_eq_right h,hub,factors_mod] at ht
    exact ht.symm
  rw [L,Half.box,extended_eq (Nat.factorial_pos n),hh,zero_mul]

lemma unit_coverage (x : ZMod X) (hu : IsUnit (x.val : ZMod w)) :
    (∑ s : (ZMod w)ˣ, paint s x.val) = 1 := by
  have he (s : (ZMod w)ˣ) : (x.val : ZMod w) = ↑s ↔ s=hu.unit :=
    ⟨fun a => Units.ext a.symm,by rintro rfl;rfl⟩
  simp [paint,he]

lemma cross_coverage [NeZero X] (n : ℕ) :
    (∑ s : (ZMod (modulus n))ˣ, 𝔼 x : ZMod X,
      paint s x.val * (L n.factorial X x * V X x)) =
    𝔼 x : ZMod X, L n.factorial X x * V X x := by
  rw [←expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [←sum_mul]
  by_cases hu : IsUnit (x.val : ZMod (modulus n))
  · rw [unit_coverage x hu,one_mul]
  rw [charge_support x hu,zero_mul,mul_zero]

end
end Linnik2.Cubes.Full.Willow.Haz
end

section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos)

lemma unit_average [NeZero X] (n : ℕ) (l : (ZMod (modulus n))ˣ)
    (h : ∀ s, |𝔼 x : ZMod X, strokes l s x.val * (L n.factorial X x * V X x)| ≤ 1) :
    |(𝔼 x : ZMod X, color l x * (L n.factorial X x * V X x)) -
      (𝔼 x : ZMod X, L n.factorial X x * V X x)| ≤ (modulus n).totient := by
  rw [←cross_coverage n]
  simp only [color,mul_assoc,←mul_expect]
  rw [←nsmul_eq_mul,←ZMod.card_units_eq_totient,←card_univ,←sum_const,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [strokes,sub_mul,expect_sub_distrib] at h
  exact (sum_le_sum fun s _ => h s).trans_eq (by simp [ZMod.card_units_eq_totient])

lemma base_large (hb : 0 < B) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C ≤ base B X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Rect.base_lower hb,ht.eventually_ge_atTop (C/0.1264299)] with X hx h
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<0.1264299)).mp h |>.trans hx

theorem charge_class (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ l : (ZMod (modulus n))ˣ,
    |(𝔼 x : ZMod X, color l x * charge n.factorial X x) - 1| ≤ ε := by
  have hn := Nat.factorial_pos n
  filter_upwards [cross_mean hn,cross_residues hn (modulus n),base_large hn 1,
    base_large hn ((((modulus n).totient:ℝ)+1)/ε)] with X h h₁ hb h₂
  intro _ l
  have ht := unit_average n l (h₁ l)
  have hp : 0 < base n.factorial X := zero_lt_one.trans_le hb
  simp only [charge,←mul_div_assoc,←expect_div]
  rw [div_sub' hp.ne',mul_one,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add ht h).trans ((div_le_iff₀' he).mp h₂))

end
end Linnik2.Cubes.Full.Willow.Haz
end

section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass)

lemma charge_off [NeZero X] (h : ¬ (modulus n).Coprime r) :
    localMass (modulus n) r (charge n.factorial X) = 0 := by
  apply expect_eq_zero
  intro x _
  split
  · next e =>
    have ha : ¬ IsUnit (x.val : ZMod (modulus n)) := by
      rw [ZMod.isUnit_iff_coprime]
      intro ho
      apply h
      apply (Half.copp _ _).mp
      rw [←show x.val % modulus n = r % modulus n from e]
      exact (Half.copp _ _).mpr ho.symm
    rw [charge,charge_support x ha,zero_mul,zero_div]
  · rfl

lemma charge_on [NeZero X] (l : (ZMod w)ˣ) (f : ZMod X → ℝ)
    (h : |(𝔼 x, color l x * f x) - 1| ≤ ε) (he : 0 < ε) :
    |localMass w l.val.val f - (w.totient:ℝ)⁻¹| ≤ ε := by
  have hw : 1 ≤ (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos w)
  have hp : 0 < (w.totient:ℝ) := zero_lt_one.trans_le hw
  simp only [color,mul_assoc,tint,←mul_expect] at h
  rw [←one_div,sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (w.totient:ℝ)]
  exact h.trans (le_mul_of_one_le_right he.le hw)

theorem charge_residue (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ i : Fin (modulus n),
      |localMass (modulus n) i.val (charge n.factorial X) - ordinary (modulus n) i.val / (modulus n)| ≤ ε := by
  filter_upwards [charge_class n he] with X h
  intro _ i
  rw [ordinary]
  split
  · next hc =>
    rw [div_right_comm,div_self (Nat.cast_ne_zero.mpr (mod_pos n).ne'),one_div]
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
    have ht := charge_on hu.unit _ (h hu.unit) he
    rw [IsUnit.unit_spec,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt] at ht
    exact ht
  · next hc =>
    rw [charge_off hc,zero_div,sub_zero,abs_zero]
    exact he.le

end
end Linnik2.Cubes.Full.Willow.Haz
end

section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant)

theorem charge_law (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], modulus n ∣ X → ∀ i : Fin (modulus n),
      |localMass (modulus n) i.val (charge n.factorial X) -
        localMass (modulus n) i.val (wheelWeight (modulus n) X)| ≤ ε := by
  filter_upwards [charge_residue n he] with X h
  intro e ht i
  obtain ⟨N,rfl⟩ := ht
  let : NeZero N := ⟨fun he => e.out (by rw [he,mul_zero])⟩
  rw [Half.wheel_class i]
  exact h i

theorem charge_periodic (n : ℕ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], modulus n ∣ X →
      ∀ f : ZMod X → ℝ, Invariant (modulus n) f → (∀ x, |f x| ≤ C) →
        |𝔼 x, (charge n.factorial X x-wheelWeight (modulus n) X x)*f x| ≤ ε := by
  let δ := ε/(modulus n*C+1)
  have hd : 0 < δ := by unfold δ;positivity
  filter_upwards [charge_law n hd] with X h
  intro _ ht f hf h'
  have ha : (modulus n*C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  exact (Half.compare_inv hf h' (h ht)).trans (by linarith only [ha,hd])

end
end Linnik2.Cubes.Full.Willow.Haz
end

end

/- HazelTravel -/
section
section
namespace Linnik2.Skew.Band.Willow.Mean.TagRect
open Finset Real Filter
open Linnik2.Skew.Band.Mean (travel travel_size travel_diffuse travel_rare span span_grows)
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {k : ℕ} {b : Fin k → ℕ}

theorem travel_wash (hu : Shape u) (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, Hazel.IsRect u X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (travel (m:=span d X) d b) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := travel_diffuse hd (show 0 < k by omega) hterms hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := diagonal R D
  obtain ⟨E,hE,h⟩ := ready_rect hu w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1,travel_rare hd hk hterms (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.paired H hu
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (travel (m:=span d X) d b) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (travel (m:=span d X) d b) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (travel (m:=span d X) d b) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (travel (m:=span d X) d b)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]

end
end Linnik2.Skew.Band.Willow.Mean.TagRect
end

section
namespace Linnik2.Skew.Band.Willow.Mean.TagRect
open Finset Real Filter
open Linnik2.Skew.Band.Mean (travel travel_size span span_grows Word)
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {k : ℕ} {b : Fin k → ℕ}

theorem travel_test (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, Hazel.IsRect u X F → T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := travel_wash hu hd hk hterms (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ T F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F (hF.paired H hu)).eval (by positivity)
  have hj (i : Word (span d X) k) : (travel (m:=span d X) d b i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (Short_period hw hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR

theorem travel_blend (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, Hazel.blend 124 X u x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  have hp : 0 < Hazel.terms := by unfold Hazel.terms; positivity
  obtain ⟨K,h⟩ := travel_test hu hd hk hterms (div_pos he hp)
  refine ⟨K,?_⟩
  filter_upwards [h,large] with X hX H
  intro _ T g R ht hc h₁ hR h₂
  exact (Hazel.triangle H (fun _ hf => hX hf ht hc h₁ hR h₂)).trans_eq
    (by rw [←mul_assoc,mul_div_cancel₀ _ hp.ne'])

end
end Linnik2.Skew.Band.Willow.Mean.TagRect
end

section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (probeList list_cap line_sum mixed_eval rowSum fullTest)
variable {a : J → Fin k → ℕ}
variable {b : Fin k → ℕ}

theorem list_orthogonal (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * probeList (span d X) d b g x| ≤ ε*R := by
  have hh : 0 < ε/10 := by positivity
  obtain ⟨u,hu,h⟩ := approx_charge hh
  obtain ⟨K,hk⟩ := Skew.Band.Willow.Mean.TagRect.travel_blend hu hd hk hterms hh
  refine ⟨K,?_⟩
  intro B hb
  filter_upwards [h B hb,hk,(span_grows hd).eventually_ge_atTop 1] with X hX h₀ h₁
  intro _ T g R ht hK h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  refine (mean_error hR (list_cap (M:=span d X) d b hg) hX.2.2).trans ?_
  rw [Half.as_travel]
  simp only [mul_assoc (rateX B X),←mul_expect,abs_mul,abs_of_nonneg hX.1]
  exact (add_le_add le_rfl (mul_le_mul hX.2.1 (h₀ ht hK h₂ hR hg) (abs_nonneg _)
    (by norm_num))).trans_eq (by ring)

theorem multi_linear (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ},
      T ∣ X → covers K T →
      ∀ u : J → ZMod X → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      |𝔼 x : ZMod X, charge B X x * rowSum d a u x| ≤ (Fintype.card J:ℝ)*ε := by
  choose t h using fun i => list_orthogonal hd hk (ha i) he
  refine ⟨∑ i, t i,?_⟩
  intro B hb
  filter_upwards [eventually_all.mpr (fun i => h i B hb)] with X hX
  intro _ T ht hT u hu h₁
  refine mixed_eval (f:=fun i => fullTest X d (a i) (u i)) ?_
  intro i
  have h₂ : covers (t i) T := fun q hq => hT q (Icc_subset_Icc le_rfl (line_sum t i) hq)
  exact (hX i ht h₂ (hu i) zero_le_one (h₁ i)).trans_eq (mul_one ε)

end
end Linnik2.Cubes.Full.Willow.Haz
end

end

/- HazelTrain -/
section
section
namespace Linnik2.Cubes.Full.Willow.Haz
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

lemma charge_open [NeZero X] (hw : Invariant M v)
    (h₁ : |𝔼 x, g x * Half.delta M f x| ≤ C)
    (h₂ : |𝔼 x, (g x-v x) * Skew.Band.Mean.avgClass M f x| ≤ D) :
    |𝔼 x, (g x-v x) * f x| ≤ C+D := by
  have hh : (𝔼 x, (g x-v x) * f x) =
      (𝔼 x, g x * Half.delta M f x) + (𝔼 x, (g x-v x) * Skew.Band.Mean.avgClass M f x) -
      (𝔼 x, v x * Half.delta M f x) := by
    rw [←expect_add_distrib,←expect_sub_distrib]
    exact expect_congr rfl fun x _ => by rw [Half.delta]; ring
  rw [hh,center_cancel hw (delta_center _ _),sub_zero]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem charge_test (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      |𝔼 x, (charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) *
        rowSum d a u x| ≤ ε := by
  let L : ℝ := Fintype.card (J × Bool)
  let η := ε/(L+1)
  have hL : 0 ≤ L := by unfold L;positivity
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨K,hK⟩ := multi_linear (a:= fun z : J × Bool => a z.1) hd hk (fun z => ha z.1) hη
  filter_upwards [eventually_ge_atTop K] with n hn
  have hb := Nat.factorial_pos n
  have hm := dilation (wheel_pos hb)
  filter_upwards [hm.eventually (hK _ hb),
    hm.eventually (charge_periodic n (C:=Fintype.card J) (by positivity) hη),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ hdv u hu
  have ht : modulus n ∣ wheel n.factorial*N := Nat.mul_dvd_mul_left _ hdv
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hc := half_ok (modulus n) hu
  have hv := hN ht (modulus_all hn) _ hc.1 hc.2
  rw [double_rowSum] at hv
  have hf := hp ht _ (average_inv _ (rowSum d a u)) (class_le _ (rowSum_bound a hu))
  have hw := weight_inv ht
  have hω : omegaW n.factorial (N:=N) = wheelWeight (modulus n) (wheel n.factorial*N) :=
    funext Half.omega_eq
  rw [←hω] at hf hw
  exact (charge_open hw hv hf).trans_eq (by
    change L*η+η=ε
    rw [←add_one_mul]
    exact mul_div_cancel₀ _ (by positivity))

end
end Linnik2.Cubes.Full.Willow.Haz
end

end

/- WalnutFee -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

def fee [NeZero X] (ℓ : (ZMod w)ˣ) (P₀ W F : ZMod X → ℝ) :=
  𝔼 i, (earnings ℓ P₀ W W F i - shortfall ℓ F i)

lemma compare_fee [NeZero X] (ℓ : (ZMod w)ˣ) (W F : ZMod X → ℝ)
    (hc : |𝔼 x, color ℓ x * (Willow.Haz.charge B X x - W x) * F x| ≤ C)
    (hr : |𝔼 x, (color ℓ x * rootCost B X x - color ℓ x * W x) * F x^2| ≤ D)
    (hj : (𝔼 x, (earnings ℓ (P X) (Willow.Haz.charge B X) (rootCost B X) F x - shortfall ℓ F x)) ≤
      1.27859) :
    fee ℓ (P X) W F ≤ 1.27859 + (1.5*C+D) := by
  refine le_trans ?_ (add_le_add hj (add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (by norm_num : (0:ℝ) ≤ 1.5)) (abs_le.mp hr).2))
  rw [fee,mul_expect,←expect_add_distrib,←expect_add_distrib]
  exact (expect_congr rfl fun _ _ => by unfold earnings;ring).le

lemma fee_primes (ℓ : (ZMod w)ˣ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ W F : ZMod X → ℝ, (∀ i, |F i| ≤ R) →
    fee ℓ (Half.P X) W F ≤ fee ℓ (P X) W F + ε := by
  filter_upwards [Crown.prime_error (1.18*w.totient*R) (by positivity) he] with X h
  intro _ W F hF
  let g (i : ZMod X) := 1.18*color ℓ i*F i
  have hg (i) : |g i| ≤ 1.18*w.totient*R := by
    unfold g
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (color_nn ..))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (color_le ..) (by norm_num)) (hF i)
      (abs_nonneg _) (by positivity)
  unfold fee
  rw [add_comm,←sub_le_iff_le_add,←expect_sub_distrib]
  refine le_trans (le_of_eq ?_) ((abs_le.mp (h g hg)).2)
  exact expect_congr rfl fun _ _ => by unfold earnings g; ring

end
end Linnik2.Finch.Walnut

end

/- WalnutTrain -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

theorem trained [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    fee l (P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ 1.27859 + ε := by
  let L : ℝ := Fintype.card J
  let D : ℝ := w.totient
  let δ := ε/(1.5 * D + D*L^2 + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Willow.Haz.charge_test hd (by omega) ha hδ,Oxbow.multi_square cutoff_reach hd hk ha hδ,
    eventually_ge_atTop w] with n hc hr hn
  have hb := Nat.factorial_pos n
  filter_upwards [hc,hr,(dilation (wheel_pos hb)).eventually (projected_gain hb l)] with N h₁ h₂ hj
  intro _ ht u hu
  have hx : w ∣ wheel n.factorial*N := (modulus_all hn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)).trans
    (Nat.mul_dvd_mul_left (wheel n.factorial) ht)
  have hv := stampList_bound l a hu
  have hlin := dye_push (a:=a) (u:=u) l hw hx (fun x => Willow.Haz.charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) (h₁ ht _ hv)
  have hhq := h₂ _ hv
  simp only [Oxbow.residual,Half.normalized hb] at hhq
  have hq := dye_power (a:=a) (u:=u) l hw hx (rootCost n.factorial (wheel n.factorial*N)) (omegaW n.factorial) hhq
  refine (compare_fee (B:=n.factorial) (C:=D*δ) (D:=D*(L^2*δ))
    l (omegaW n.factorial) (rowSum d a u) hlin hq (hj _)).trans ?_
  refine add_le_add le_rfl ?_
  change 1.5 * (D*δ)+D*(L^2*δ) ≤ ε
  have h : (1.5 * D + D*L^2 + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Finch.Walnut

end

/- WalnutRow -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

theorem wide [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    fee l (P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ 1.27859 + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [trained (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv
  rw [dilute_list] at h
  exact h

theorem at_primes [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    fee l (Half.P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ 1.27859 + ε := by
  filter_upwards [wide l hd hw hk ha R (half_pos he)] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (fee_primes (R:=Fintype.card J*R) l (by positivity) (half_pos he)),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ ht u hu
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hw' := hp (omegaW n.factorial) _ (row_bound (d:=d) a hu)
  linarith only [hw',hN ht u hu]

end
end Linnik2.Finch.Walnut

end

/- WalnutPanel -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma to_panel (hf : Blend (Base X d k b) R f) :
    Panel d (@label k b) R f := by
  induction hf with
  | zero =>
    refine ⟨0,fun _ _ => (abs_zero (α:=ℝ)).le,?_⟩
    funext x
    simp [rowSum,fullTest,probeList]
  | one h =>
    obtain ⟨α,ha,hb,v,hv,rfl⟩ := read_unit h
    obtain ⟨i,rfl⟩ := label_of α (fun j => ⟨ha j,hb j⟩)
    exact Panel.single d label i hv
  | scalar c _ ih => exact ih.scale c
  | plus _ _ ih jh => exact ih.add jh
  | weaken _ h ih => exact ih.raise h

lemma panel_bound [NeZero w] (o : Run s (t+1) neutral η) (ℓ : (ZMod w)ˣ)
    (hw : w ∣ wheel d) (hd : 0 < d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ g : x.Func, Panel d a R g →
      fee ℓ (P x.modulus) (liveWeight x) g ≤ 1.27859 + ε := by
  have hp := at_primes ℓ hd hw hk ha hR he
  have h : ∀ᶠ z in advances, ∀ u : J → z.Space → ℝ, (∀ i y, |u i y| ≤ R) →
      fee ℓ (P (wheel z.n.factorial*z.N)) (omegaW z.n.factorial (N:=z.N)) (rowSum d a u) ≤
        1.27859 + ε := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
    filter_upwards [hp] with n hn
    filter_upwards [hn] with N hN
    exact fun _ ht => hN ht
  filter_upwards [o.lift h] with x hx g hg
  obtain ⟨u,hu,rfl⟩ := hg
  have hh : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
  rw [hh]
  exact hx u hu

end
end Linnik2.Finch.Walnut

end

/- WalnutClose -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma slide {s p h f g : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hg : |g| ≤ R) (hd : 0 ≤ δ) (he : |f-g| ≤ δ) :
    1.18*p*f - 1.5*h*f - h*f^2 - s*Fig.loss (f+1) ≤
      1.18*p*g - 1.5*h*g - h*g^2 - s*Fig.loss (g+1) +
        (2+2*R)*δ*(p+h+s) := by
  obtain ⟨hl,hr⟩ := abs_le.mp he
  have ht : Fig.loss (g+1) ≤ Fig.loss (f+1)+δ :=
    max_le (by linarith only [hr,show -(f+1) ≤ Fig.loss (f+1) from le_max_left ..])
      (add_nonneg (le_max_right ..) hd)
  have hu := mul_le_mul hg he (abs_nonneg _) hR
  rw [←abs_mul] at hu
  have hb := (abs_le.mp hu).1
  have hv : 1.5*(g-f) + g^2-f^2 ≤ (2+2*R)*δ := by
    linarith only [hl,hb,sq_nonneg (f-g),hd]
  have hu' : 1.18*(f-g) ≤ (2+2*R)*δ := by linarith only [hr,hd,mul_nonneg hR hd]
  have hs' : Fig.loss (g+1)-Fig.loss (f+1) ≤ (2+2*R)*δ := by
    linarith only [ht,hd,mul_nonneg hR hd]
  linarith only [mul_le_mul_of_nonneg_left hv hh,mul_le_mul_of_nonneg_left hu' hp,
    mul_le_mul_of_nonneg_left hs' hs]

lemma fee_slide [NeZero X] (ℓ : (ZMod w)ˣ) (hW : ∀ i, 0 ≤ W i)
    (hΩ : ∀ i, 0 ≤ Ω i) (hR : 0 ≤ R) (hg : g ∈ Cube (ZMod X) R) (hd : 0 ≤ δ)
    (he : f-g ∈ Cube (ZMod X) δ) (hw : (𝔼 i, (W i + Ω i + Fig.shell X i)) ≤ 16) :
    fee ℓ W Ω f ≤ fee ℓ W Ω g + w.totient*((2+2*R)*δ)*16 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by positivity)))
  rw [fee,fee,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have h := slide (Fig.shell_nn X i) (hW i) (hΩ i) hR (cube.mp hg i) hd (cube.mp he i)
  have ht := mul_le_mul_of_nonneg_right (Crown.color_le ℓ i) (mul_nonneg
    (by positivity : 0 ≤ (2+2*R)*δ) (add_nonneg (add_nonneg (hW i) (hΩ i)) (Fig.shell_nn X i)))
  unfold earnings shortfall
  linarith only [mul_le_mul_of_nonneg_left h (Crown.color_nn ℓ i),ht]

end
end Linnik2.Finch.Walnut

end

/- WalnutFamily -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma family_bound [NeZero w] (ℓ : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 16384 < k)
    (hV : Family 𝒱 k V₀) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, fee ℓ (primeField x) (liveWeight x) (V₀ x) ≤ 1.27859 + ε := by
  obtain ⟨r,⟨b,_,R,hR,hh⟩,hr⟩ := (hV.and (eventually_ge_atTop q)).exists
  let δ := ε/(2*(w.totient*(2+2*R)*16+1))
  have hp := Nat.factorial_pos r
  have hR' := zero_le_one.trans hR
  have hδ : 0 < δ := by unfold δ; positivity
  have hd := panel_bound (a:=@label k b) o ℓ (hw.trans (wheel_chain hr)) hp hk
    label_positive hR' (half_pos he)
  filter_upwards [hh _ hδ,hd.filter_mono hv,o.combined_mass.filter_mono hv,
    (Fig.shell_mean o).filter_mono hv,
    (o.space_tends.eventually ((span_grows hp).eventually_ge_atTop 1)).filter_mono hv]
    with x hx hy hm hs hn
  let : NeZero (span r.factorial x.modulus) := ⟨(show 0 < span r.factorial x.modulus from hn).ne'⟩
  obtain ⟨g,hg,hdiff⟩ := hx
  have hw' : (𝔼 y : x.Space, (Half.P x.modulus y + liveWeight x y + Fig.shell x.modulus y)) ≤ 16 := by
    rw [expect_add_distrib]
    exact (add_le_add hm hs).trans (by norm_num)
  have hl := fee_slide (W:=Half.P x.modulus) ℓ (fun i => (Half.P_range i).1) (live_nn x) hR' (full_cube hg)
    hδ.le hdiff hw'
  refine hl.trans ((add_le_add (hy g (to_panel hg)) le_rfl).trans ?_)
  have h : 2*(w.totient*(2+2*R)*16+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Finch.Walnut

end

/- WalnutSubset -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)

def gain (Y Ω F : ZMod X → ℝ) :=
  1.18*pair Y F - 1.5*pair Ω F - wsize Ω F

lemma fee_exact (ℓ : (ZMod w)ˣ) (Y Ω F : ZMod X → ℝ) :
    fee ℓ Y Ω F =
      1.18*pair (color ℓ*Y) F - 1.5*pair (color ℓ*Ω) F - pair (color ℓ*Ω) (F*F) -
      pair (color ℓ*Fig.shell X) (Fig.loss ∘ (F+1)) := by
  simp only [fee,pair,mul_expect,←expect_sub_distrib]
  refine expect_congr rfl fun i _ => ?_
  simp only [earnings,shortfall,Pi.mul_apply,Pi.add_apply,Pi.one_apply,Function.comp_apply,
    show Crown.color ℓ i = color ℓ i from rfl]
  ring

lemma fee_sum (S : Finset (ZMod w)ˣ) (Y Ω F : ZMod X → ℝ) :
    ∑ ℓ ∈ S, fee ℓ Y Ω F =
      w.totient * (gain (arrayPaint S*Y) (arrayPaint S*Ω) F -
        pair (arrayPaint S*Fig.shell X) (Fig.loss ∘ (F+1))) := by
  simp only [fee_exact,sum_sub_distrib,←mul_sum,sum_masks,gain,wsize_pair]
  ring

lemma fee_set [NeZero w] (S : Finset (ZMod w)ˣ) {Y : ZMod X → ℝ}
    (he : 0 ≤ ε) (hf : ∀ ℓ : (ZMod w)ˣ, fee ℓ Y Ω F ≤ 1.27859 + ε)
    (hl : pair (Fig.shell X) (Fig.loss ∘ (F+1)) ≤ ε) :
    gain (arrayPaint S*Y) (arrayPaint S*Ω) F ≤ 1.27859*portionSize S + 2*ε := by
  have hp : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  have ht := sum_le_sum (s:=S) (fun ℓ _ => hf ℓ)
  rw [fee_sum,sum_const,nsmul_eq_mul,←residue_take S] at ht
  have hm : portionSize S ≤ 1 := (div_le_one hp).mpr
    (Nat.cast_le.mpr (by simpa only [ZMod.card_units_eq_totient] using card_le_univ S))
  have hu : pair (arrayPaint S*Fig.shell X) (Fig.loss ∘ (F+1)) ≤ ε := by
    refine le_trans (expect_le_expect fun i _ => ?_) hl
    rw [Pi.mul_apply,mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Fig.shell_nn ..) (le_max_right ..))
      ((arrayPaint_values S i).elim (fun h => h.trans_le zero_le_one) Eq.le)
  rw [mul_assoc] at ht
  linarith only [hu,le_of_mul_le_mul_left ht hp,mul_le_mul_of_nonneg_right hm he]

end
end Linnik2.Finch.Walnut

end

/- WalnutMove -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}

def motion (d : ℕ) (f : ZMod X → ℝ) := act (variance d X) f

def tariff (d X : ℕ) [NeZero X] (x : ZMod X) :=
  1.18*variance d X x - variance d X x ^ 2

lemma tariff_level (d X : ℕ) [NeZero X] : Level d (tariff d X) := by
  have h := Level.var d X
  exact ⟨fun x => by simp only [tariff,h.even x],
    fun hv x => by simp only [tariff,h.fixed hv x]⟩

lemma motion_mean [NeZero d] [NeZero (span d X)] (hw : Invariant (wheel d) W)
    (f : ZMod X → ℝ) : pair W (motion d f) = pair W f := by
  have h := (Level.var d X).push hw 1
  rw [act_unit,one_mul] at h
  rw [motion,Elm.dual (sym_var _ _),h]

lemma motion_contract [NeZero d] (hw : Invariant (wheel d) W) (hn : ∀ i, 0 ≤ W i)
    (f : ZMod X → ℝ) : wsize W (motion d f) ≤ wsize W f :=
  (Level.var d X).contract hw hn (Orbit.intensity_unit 1) f

lemma trace_tariff (hw : Invariant (wheel d) W) (hn : ∀ i, 0 ≤ W i)
    (f : ZMod X → ℝ) :
    trace W f (tariff d X) = 1.18*pair W (f * motion d f) - wsize W (motion d f) := by
  have h := Level.var d X
  rw [motion,←trace_eq h hw hn,wsize_pair,spectral h h hw hn]
  simp only [trace,tariff,sq,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

end
end Linnik2.Finch.Walnut

end

/- WalnutMoments -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}

structure Moments (Ω W f g : ZMod X → ℝ) (ε : ℝ) : Prop where
  left : |pair (Ω-W) f| ≤ ε
  right : |pair (Ω-W) g| ≤ ε
  cross : |pair (Ω-W) (f*g)| ≤ ε
  sq : |pair (Ω-W) (g*g)| ≤ ε

lemma near_moments [NeZero d] [NeZero (span d X)] [NeZero (span r X)]
    (hb : 0 < b) (hR : 1 ≤ R) (hδ : 0 < δ)
    (h : R*(R*δ)+chargeError R 1 δ ≤ ε)
    (hf : Near r k b R δ f)
    (hm : Model.mass (Ω-W) ≤ 3) (hp : Plain X r k b (Ω-W) δ) :
    Moments Ω W f (motion d f) ε := by
  have hg : Near r k b R δ (motion d f) := by
    simpa only [one_mul,motion] using hf.act (sym_var d X) (fare_var d X) zero_lt_one hδ
  have hh := unit_near (N:=X) (k:=k) (d₀:=r) hb hR hδ.le
  refine ⟨?_,?_,(hf.plain hg hm hp hδ.le).trans h,(hg.plain hg hm hp hδ.le).trans h⟩
  · simpa only [mul_one] using (hf.plain hh hm hp hδ.le).trans h
  simpa only [mul_one] using (hg.plain hh hm hp hδ.le).trans h

lemma masked_moments (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k)
    (hV : Family 𝒱 k V₀) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ χ, Sheet m x χ →
      Moments (χ*liveWeight x) (χ*fixedWeight m x) (V₀ x) (motion m.factorial (V₀ x)) ε := by
  obtain ⟨r,b,hb,R,hR,hh⟩ := hV.exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,hδ,_,h⟩ := tiny_continuous (f:=fun δ => R*(R*δ)+chargeError R 1 δ)
    (by unfold chargeError;fun_prop) (by simp [chargeError]) he
  filter_upwards [o.change_at (I:=Bool × Unit) hr hk hδ,eventually_ge_atTop b] with m hm hm'
  filter_upwards [hm.filter_mono hv,hh _ hδ,(o.span hr).filter_mono hv,
    (o.span (Nat.factorial_pos m)).filter_mono hv,(o.tends.eventually_ge_atTop m).filter_mono hv]
    with x hx h₁ h₂ h₃ hn
  let : NeZero (span r.factorial x.modulus) := ⟨h₂.ne'⟩
  let : NeZero (span m.factorial x.modulus) := ⟨h₃.ne'⟩
  intro χ hχ
  have hz := dvd_mul_right (wheel x.level.factorial) x.period
  refine near_moments hb hR hδ h h₁ ?_ ?_
  · rw [←mul_sub]
    exact mask_mass (wheel_mass hz ((wheel_chain hn).trans hz)) hχ.small
  rw [←mul_sub]
  exact mirrored_plain hx hm' hχ.small hχ.period

end
end Linnik2.Finch.Walnut

end

/- WalnutCenter -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}

lemma audit_mean (hn : ∀ x, 0 ≤ Ω x) (hc : wsize Ω (z-f) ≤ δ)
    (hd : √(δ*7) ≤ ε) (hg : wsize Ω g ≤ 7)
    (hr : |pair (Y-Ω-Ω*z) g| ≤ ε) :
    pair Ω (f*g) ≤ pair Y g - pair Ω g + 2*ε := by
  have ht := (weighted_cs hn hc hg).trans hd
  rw [mul_sub,pair_sub] at ht
  rw [pair_sub,pair_sub] at hr
  rw [show pair Ω (f*g) = pair (Ω*f) g from by simp only [pair,Pi.mul_apply,mul_assoc] ]
  linarith only [(abs_le.mp ht).1,(abs_le.mp hr).1]

lemma center_upper [NeZero d] [NeZero (span d X)]
    (hm : Moments Ω W f (motion d f) ε) (hw : Invariant (wheel d) W)
    (hn : ∀ i, 0 ≤ Ω i) (hc : wsize Ω (z-f) ≤ δ) (hd : √(δ*7) ≤ ε)
    (hv : pair Ω 1 ≤ 1) (hp : pair Y 1 ≤ pair Ω 1 + ε)
    (hr : |pair (Y-Ω-Ω*z) 1| ≤ ε) :
    pair Ω (motion d f) ≤ 5*ε := by
  have hu : wsize Ω 1 ≤ 7 := by rw [wsize_pair,one_mul];linarith only [hv]
  have ht := audit_mean hn hc hd hu hr
  rw [mul_one] at ht
  have hl := hm.left
  have hh := hm.right
  rw [pair_sub] at hl
  rw [pair_sub,motion_mean hw] at hh
  linarith only [(abs_le.mp hh).2,(abs_le.mp hl).1,hp,ht]

lemma tariff_bound [NeZero d] [NeZero (span d X)]
    (hm : Moments Ω W f (motion d f) ε) (hw : Invariant (wheel d) W) (hW : ∀ i, 0 ≤ W i)
    (hn : ∀ i, 0 ≤ Ω i) (hc : wsize Ω (z-f) ≤ δ)
    (hd : √(δ*7) ≤ ε) (he : ε ≤ 1)
    (hs : wsize W f ≤ 6) (hf : pair Ω (motion d f) ≤ 5*ε)
    (hr : |pair (Y-Ω-Ω*z) (motion d f)| ≤ ε)
    (h : gain Y Ω (motion d f) ≤ R+2*ε) :
    trace W f (tariff d X) ≤ R+9*ε := by
  have ht := hm.sq
  have hu := hm.cross
  rw [pair_sub,←wsize_pair,←wsize_pair] at ht
  rw [pair_sub] at hu
  have hg : wsize Ω (motion d f) ≤ 7 := by
    linarith only [he,(motion_contract hw hW f).trans hs,(abs_le.mp ht).2]
  have hp := audit_mean hn hc hd hg hr
  rw [trace_tariff hw hW]
  unfold gain at h
  linarith only [hp,h,hf,(abs_le.mp ht).2,(abs_le.mp hu).1,(abs_nonneg _).trans hr]

end
end Linnik2.Finch.Walnut

end

/- WalnutSettle -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

lemma settle_fee [NeZero w] [NeZero (span q.factorial x.modulus)]
    {u : x.Func} (he : 0 < ε) (he' : ε ≤ 1) (hd : √(δ*7) ≤ ε) (hm : q ≤ x.level)
    (hA : Area q.factorial w (primeField x) (liveWeight x) (fixedWeight q x) u (totalResidue x) δ ε)
    (h₁ : Listens w (primeField x) (liveWeight x) (totalResidue x) 1 ε)
    (h₂ : Listens w (primeField x) (liveWeight x) (totalResidue x) (motion q.factorial u) ε)
    (h₃ : ∀ χ, Sheet q x χ → Moments (χ*liveWeight x) (χ*fixedWeight q x) u
      (motion q.factorial u) ε)
    (h₄ : ∀ ℓ : (ZMod w)ˣ, fee ℓ (primeField x) (liveWeight x) (motion q.factorial u) ≤ 1.27859 + ε)
    (h₅ : Fig.penalty q.factorial u ≤ ε) (hν : 9*ε ≤ ν) :
    Enough w (fixedWeight q x) u (tariff q.factorial x.modulus) 1.27859 ν := by
  refine partial_trace (tariff_level ..) hA.hw hA.hn hA.inv hA.wpos ?_
  intro S
  have hs := arrayPaint_sheet (x:=x) hA.hw hA.hn S
  have hl := live_portion (x:=x) (hA.hw.trans (wheel_chain hm)) S
  have hi := inv_times hs.period hA.inv
  have hp := hA.cap S
  rw [←hl] at hp
  have hb : pair (arrayPaint S*liveWeight x) 1 ≤ 1 := by
    rw [hl]
    have ht : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
    exact (div_le_one ht).mpr (Nat.cast_le.mpr
      (by simpa only [ZMod.card_units_eq_totient] using card_le_univ S))
  have hn (i) := mul_nonneg (array_nn S i) (hA.opos i)
  have hv := h₃ _ hs
  have hc := center_upper hv hi hn (hA.close S) hd hb hp (h₁ S)
  exact (tariff_bound hv hi (fun i => mul_nonneg (array_nn S i) (hA.wpos i)) hn
    (hA.close S) hd he' (hA.energy S) hc (h₂ S) (fee_set S he.le h₄ h₅)).trans
    (add_le_add le_rfl hν)

end
end Linnik2.Finch.Walnut

end

/- WalnutFinal -/
section
namespace Linnik2.Finch.Walnut
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

lemma family_motion (hV : Family 𝒱 k V₀)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) :
    Family 𝒱 k (fun x => motion d (V₀ x)) := by
  refine hV.act (U₁:=fun x => variance d x.modulus) (b:=1) ?_ le_rfl
  filter_upwards [(o.span hd).filter_mono hv] with x hx
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (span d x.modulus) := ⟨hx.ne'⟩
  exact ⟨sym_var d x.modulus,fare_var d x.modulus⟩

theorem exact_tariff [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hk' : 16384 < k+1) (hν : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w (fixedWeight q x) (A₁ j x) (tariff q.factorial x.modulus) 1.27859 ν := by
  let ε := min (ν/9) 1
  have he : 0 < ε := lt_min (by positivity) zero_lt_one
  have he' : ε ≤ 1 := min_le_right _ _
  have hn : 9*ε ≤ ν := by linarith only [show ε ≤ ν/9 from min_le_left _ _]
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) he
  have hR := o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends s).eventually (Half.trained ..),Fig.vanishing h hv he] with j hj hc hj' hl
  have hf := of_trained hj' hv
  filter_upwards [hj,hl,masked_moments hv (Nat.succ_pos k) hf he] with q hq hl' hm
  intro w _ hw
  have hp := family_motion hf hv (Nat.factorial_pos q)
  have hh := eventually_all.mpr fun ℓ : (ZMod w)ˣ => family_bound ℓ hw hv hk' hp he
  filter_upwards [area hv hw he hc hq,read_portion hv hR hw (stable_one hv) he,
    read_portion hv hR hw hp.stable he,hm,hh,hl',(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span (Nat.factorial_pos q)).filter_mono hv] with x hA h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let : NeZero (span q.factorial x.modulus) := ⟨h₇.ne'⟩
  exact settle_fee he he' hd h₆ hA h₁ h₂ h₃ h₄ h₅ hn

end
end Linnik2.Finch.Walnut

end

/- BlueRebate -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

lemma rebate_cost : Pays tax 1.27859 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  exact Finch.Walnut.exact_tariff h hv hk hk' hν

def rebate : Label := ⟨tax,1.27859,by norm_num,rebate_cost,fee.nn⟩

end
end Linnik2.Blue

end

/- LoamQuote -/
section
namespace Linnik2.Finch.Loam
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}
def invoice (D : Data) (k : ℤ) := bill D.z + total (adjusted k ++ D.poly)

def offer (F : Measure N) (x y : ZMod N) : ℂ := Complex.ofReal ((F Tag.py x y + 4*F Tag.py1 x y - 2*F Tag.py2 x y) +
    (F Tag.qz x y + 4*F Tag.qz1 x y - 2*F Tag.qz2 x y))

def Quote (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, ∀ {I : Type} [Fintype I] [Nonempty I]
    {N : ℕ} [NeZero N] (S T : Set (ZMod N)) (H : I → ZMod N → ZMod N → Tag → ℂ),
    (∀ i, Layer (H i)) → Gate S T (mix (fun i => meter (H i))) m δ →
    Mark S T (offer (mix (fun i => meter (H i)))) r a

omit [NeZero N] in
lemma offer_eq (F : Measure N) {k : ℤ} (hk : 0 < (k:ℝ)) :
    (((k:ℝ)⁻¹:ℝ):ℂ) • pay F (adjusted k) = offer F := by
  funext x y
  simp only [offer,pay,adjusted,cash_cons,cash_nil,add_zero,Pi.smul_apply,smul_eq_mul,
    ← Complex.ofReal_mul,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  congr 1
  field_simp
  ring

lemma allowance (b : ℝ) (h : s < r) :
    ∃ δ : ℝ, 0 < δ ∧ s+b*(4*δ) ≤ r := by
  have hh : Tendsto (fun x : ℝ => s+b*(4*x)) (𝓝 0) (𝓝 s) := by
    simpa using (show Continuous (fun x : ℝ => s+b*(4*x)) by fun_prop).continuousAt
      (x:=0) |>.tendsto
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hx.and
    ((hh.eventually (ge_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists

theorem quote_ok {D : Data} (hc : D.check = true) {k : ℤ} (hk : 0 < (k:ℝ))
    (h : (invoice D k:ℝ) < k*r) : Quote r := by
  let l := adjusted k ++ D.poly
  obtain ⟨δ,hδ,hg⟩ := allowance (budget l) h
  obtain ⟨a,ha⟩ := (checked hc).mix
  let w := (k:ℝ)⁻¹
  refine ⟨need l,δ,hδ,(w+w^2)*(2*(a+2*(tolls (canon l)+0))),?_⟩
  intro I _ _ N _ S T H hH hG
  have hm := (ha S T H hH).add (hG.price l le_rfl)
  unfold l at hm
  rw [pay_add,add_comm (pay _ (adjusted _)),neg_add_cancel_left] at hm
  have hu := hm.scale (inv_nonneg.mpr hk.le)
  rw [offer_eq _ hk] at hu
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [invoice,Int.cast_add,add_assoc] at hg
  exact hg

end
end Linnik2.Finch.Loam

end

/- LoamGold -/
section
namespace Linnik2.Finch.Loam.LoamGold
open Linnik2.Finch.Ore
noncomputable section

end
end Linnik2.Finch.Loam.LoamGold

end

/- LoamScore -/
section
namespace Linnik2.Finch.Loam
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Metre
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}
open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def pulse (N : ℕ) [NeZero N] (D : ℕ) (x : ZMod N) (i : Fin D) :=
  conj (symb (ray N D (1*2^i.val)) x)

def tip (p : Note) (z : ℂ) : ℝ := (conj p.1 * z).re
def vote (p : Note) (z : ℂ) : ℝ := ((1+4*p.2)*tip p z + 2*(1-p.2^2))/5
def score (p : Fin D → Note) (x : ZMod N) := 𝔼 i, vote (p i) (pulse N D x i)

lemma repeat_self (p : Fin D → Note) (i : Fin D) : repeatAt p i.val = p i := by
  unfold repeatAt
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma field_py (hp : ∀ i, OK (p i)) (q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.py x y = 𝔼 i, tip (p i) (pulse N D y i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.py = conj (p i).1 := by
    simp [tag,play,level,Tag.py,Chord.nil,Amp.nil,repeat_self,Complex.inv_eq_conj (hp i).1]
  have ht (j : ℕ) : key j x y Tag.py = y * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.py]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]

lemma field_py1 (hp : ∀ i, OK (p i)) (q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.py1 x y = 𝔼 i, (p i).2 * tip (p i) (pulse N D y i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.py1 =
      conj (p i).1 * (p i).2 := by
    simp [tag,play,level,Tag.py1,Tag.py,Chord.nil,Amp.nil,repeat_self,
      Complex.inv_eq_conj (hp i).1]
  have ht (j : ℕ) : key j x y Tag.py1 = y * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.py1,Tag.py]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_py2 [NeZero (span D N)] (p q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.py2 x y = 𝔼 i, (p i).2^2 := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.py2 =
      Complex.ofReal ((p i).2^2) := by
    simp [tag,play,level,Tag.py2,Tag.neutral,Chord.nil,Amp.nil,repeat_self]
  have ht (j : ℕ) : key j x y Tag.py2 = 0 := by simp [key,Tag.py2,Tag.neutral]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp [tune,repeat_tag,he,ht,expect_const univ_nonempty]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

lemma field_qz (p : Fin D → Note) (hq : ∀ i, OK (q' i)) (x y : ZMod N) :
    Metre.field N p q' Tag.qz x y = 𝔼 i, tip (q' i) (pulse N D (x-y) i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.qz = conj (q' i).1 := by
    simp [tag,play,level,Tag.qz,Chord.nil,Amp.nil,repeat_self,Complex.inv_eq_conj (hq i).1]
  have ht (j : ℕ) : key j x y Tag.qz = (x-y) * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.qz]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]

lemma field_qz1 (p : Fin D → Note) (hq : ∀ i, OK (q' i)) (x y : ZMod N) :
    Metre.field N p q' Tag.qz1 x y = 𝔼 i, (q' i).2 * tip (q' i) (pulse N D (x-y) i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.qz1 =
      conj (q' i).1 * (q' i).2 := by
    simp [tag,play,level,Tag.qz1,Tag.qz,Chord.nil,Amp.nil,repeat_self,
      Complex.inv_eq_conj (hq i).1]
  have ht (j : ℕ) : key j x y Tag.qz1 = (x-y) * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.qz1,Tag.qz]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_qz2 [NeZero (span D N)] (p q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.qz2 x y = 𝔼 i, (q' i).2^2 := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.qz2 =
      Complex.ofReal ((q' i).2^2) := by
    simp [tag,play,level,Tag.qz2,Tag.neutral,Chord.nil,Amp.nil,repeat_self]
  have ht (j : ℕ) : key j x y Tag.qz2 = 0 := by simp [key,Tag.qz2,Tag.neutral]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp [tune,repeat_tag,he,ht,expect_const univ_nonempty]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

end
end Linnik2.Finch.Loam

end

/- LoamRate -/
section
namespace Linnik2.Finch.Loam
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Metre
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}
open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def duet (p q' : Fin D → Note) (x y : ZMod N) :=
  Complex.ofReal (score p y + score q' (x-y))

def Law (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ,
    ∀ {D N : ℕ} [NeZero D] [NeZero N] [NeZero (span D N)]
    (S T : Set (ZMod N)) (p q' : Fin D → Note), (∀ i, OK (p i)) → (∀ i, OK (q' i)) →
    2/((span D N*D:ℕ):ℝ) ≤ δ → (∀ x ∈ S, Quiet D (m*2^D) δ x) →
    Mark S T (duet p q') r a

lemma score_view (p : Fin D → Note) (x : ZMod N) :
    score p x = (2 + (1*(𝔼 i, tip (p i) (pulse N D x i)) +
      4*(𝔼 i, (p i).2 * tip (p i) (pulse N D x i)) - 2*(𝔼 i, (p i).2^2)))/5 := by
  simp only [score,vote,←expect_div,add_mul,mul_sub,mul_one,mul_assoc,expect_add_distrib,
    expect_sub_distrib,←mul_expect,expect_const univ_nonempty]
  ring

lemma duet_view [NeZero (span D N)] (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q' i)) :
    duet (N:=N) p q' = (((1/5:ℝ):ℂ)) •
      (offer (Metre.field N p q') + ((4:ℝ):ℂ) • 1) := by
  funext x y
  rw [duet,score_view,score_view,Pi.smul_apply,Pi.smul_apply,Pi.add_apply,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,Pi.one_apply,Pi.one_apply,offer,field_py hp,field_qz _ hq,field_py1 hp,
    field_qz1 _ hq,field_py2,field_qz2,smul_eq_mul,smul_eq_mul,mul_one,
    ←Complex.ofReal_add,←Complex.ofReal_mul]
  congr 1
  ring

lemma law_of_quote (h : Quote 3.255) : Law 1.451 := by
  obtain ⟨m,δ,hδ,a,ha⟩ := h
  refine ⟨m,δ,hδ,((1/5)+(1/5:ℝ)^2)*(2*(a+(4+4^2)*0)),?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  rw [duet_view hp hq]
  have hf := ha S T (fun i : Fin (span D N*D) => tune (repeatAt p) (repeatAt q') i)
    (fun _ => tune_layer (repeat_unit hp) (repeat_unit hq) _)
    (field_gate hp hq hδ.le hm hs)
  have ht := (Mark.base (Finch.unit S T)).scale (by norm_num : (0:ℝ) ≤ 4)
  exact ((hf.add ht).scale (by norm_num : (0:ℝ) ≤ 1/5)).relax (by norm_num) le_rfl

end
end Linnik2.Finch.Loam

end

/- LoamResult -/
section
namespace Linnik2.Finch.Loam
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

theorem offer3255 : Quote 3.255 := by
  apply quote_ok LoamGold.coherent (k:=10000000000000000) (by norm_num)
  rw [invoice,LoamGold.columns,LoamGold.balance]
  norm_num

theorem joint1451 : Law 1.451 := law_of_quote offer3255

end
end Linnik2.Finch.Loam

end

/- TungGain -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def mass (u : ℝ) := ((1:ℝ)*u+2*u^2+2)/5
def mean (D : ℕ) (x : ZMod N) := 𝔼 i, mass ‖pulse N D x i‖
def Aligned (p : Fin D → Note) := ∀ i, OK (p i)
def other (p : Note) : Note := (conj p.1,p.2)

omit [NeZero D] in
lemma Aligned.flip (hp : Aligned p) : Aligned (fun i => other (p i)) := by
  intro i
  exact ⟨(Complex.norm_conj _).trans (hp i).1,(hp i).2⟩

omit [NeZero D] in
lemma pulse_bound (x : ZMod N) (i : Fin D) : ‖pulse N D x i‖ ≤ 1 := by
  rw [pulse,Complex.norm_conj]
  exact symb_bound ..

lemma mass_le {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : mass x ≤ 1 := by
  unfold mass
  nlinarith [h.1,h.2]

lemma mean_le (x : ZMod N) : mean D x ≤ 1 := expect_le univ_nonempty fun _ _ =>
  mass_le ⟨norm_nonneg _,pulse_bound ..⟩

lemma vote_abs {p : Note} (hp : OK p) (z : ℂ) : |vote p z| ≤ mass ‖z‖ := by
  have ht : |tip p z| ≤ ‖z‖ := (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul,Complex.norm_conj,hp.1,one_mul])
  have h₁ : 0 ≤ 1 + 4*p.2 := by linarith only [hp.2.1]
  have h₂ : 0 ≤ 2*(1-p.2^2) := by nlinarith only [hp.2.1,hp.2.2]
  have hu := mul_le_mul_of_nonneg_left ht h₁
  rw [vote,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 5)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
  rw [abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  nlinarith only [hu,sq_nonneg (‖z‖-p.2)]

omit [NeZero D] in
lemma Aligned.score_le (hp : Aligned p) (x : ZMod N) : |score p x| ≤ mean D x := by
  exact (abs_expect_le _ _).trans (expect_le_expect fun i _ => vote_abs (hp i) _)

omit [NeZero D] in
lemma pulse_neg (x : ZMod N) (i : Fin D) : pulse N D (-x) i = conj (pulse N D x i) := by
  simp only [pulse,symb,neg_mul,neg_neg,char_neg,map_div₀,map_sum,map_natCast,starRingEnd_self_apply]

omit [NeZero D] in
lemma score_neg (p : Fin D → Note) (x : ZMod N) : score p (-x) = score (fun i => other (p i)) x := by
  simp only [score,pulse_neg,vote,tip,other,starRingEnd_self_apply,←map_mul,Complex.conj_re]

omit [NeZero D] in
lemma mean_neg (x : ZMod N) : mean D (-x) = mean D x := by
  simp only [mean,pulse_neg,Complex.norm_conj]

lemma Aligned.abs (hp : Aligned p) (x : ZMod N) : |score p x| ≤ 1 :=
  (hp.score_le x).trans (mean_le _)

end
end Linnik2.Finch.Tung

end

/- TungCut -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma drop_score (hp : Aligned p) (hl : l ≤ 1) (ht : ∀ y ∈ T, l ≤ score p y) :
    Mark S T (fun _ y => -Complex.ofReal (score p y)) (-l) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro t h₁ h₂
  rw [mul_one] at h₂
  let f (y : ZMod N) : ℂ := Complex.ofReal (1-t*score p y)
  have hn : 0 ≤ 1-t*l := sub_nonneg.mpr ((mul_le_of_le_one_right h₁ hl).trans h₂)
  have hs : Seal S T (fun _ y => f y) (1-t*l) := by
    refine right_seal _ f hn fun y hy => ?_
    have he : 0 ≤ 1-t*score p y :=
      sub_nonneg.mpr ((mul_le_of_le_one_right h₁ (le_of_abs_le (hp.abs y))).trans h₂)
    dsimp only [f]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ht y hy) h₁) _
  have he : 1-t*l ≤ 1+t*(-l)+t^2*1 := by nlinarith
  convert hs.le he using 1
  funext x y
  simp [f,sub_eq_add_neg]

def shifted (F : ZMod N → ℝ) (x y : ZMod N) := Complex.ofReal (F (x-y))

lemma slope (h : Mark S T (duet p q') r a)
    (hp : Aligned p) (hl : l ≤ 1) (ht : ∀ y ∈ T, l ≤ score p y) :
    Mark S T (shifted (score q')) (r-l) (2*(a+1)) := by
  rw [sub_eq_add_neg]
  convert h.add (drop_score hp hl ht) using 1
  funext x y
  simp [duet,shifted,add_comm (score p y)]

end
end Linnik2.Finch.Tung

end

/- TungRule -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Rule (J : (ZMod N → ℝ) → ℝ → Prop) : Prop where
  mono : ∀ {f r s}, J f r → r ≤ s → J f s
  const : ∀ c : ℝ, J (fun _ => c) |c|
  add : ∀ {f g r s}, J f r → J g s → J (fun x => f x + g x) (r+s)
  mul : ∀ {f g r s}, J f r → J g s → J (fun x => f x * g x) (r*s)

variable {J' : (ZMod N → ℝ) → ℝ → Prop}

omit [NeZero N] in
lemma Rule.nn (j : Rule J') (ha : 0 ≤ a) : J' (fun _ => a) a := by
  simpa only [abs_of_nonneg ha] using j.const a

omit [NeZero N] in
lemma Rule.sub (j : Rule J') (hf : J' F r) (hg : J' G s) :
    J' (fun x => F x - G x) (r+s) := by
  simpa only [neg_one_mul,←sub_eq_add_neg,abs_neg,abs_one,one_mul] using
    j.add hf (j.mul (j.const (-1)) hg)

omit [NeZero N] in
lemma Rule.pow (j : Rule J') (hf : J' F r) (n : ℕ) :
    J' (fun x => F x ^ n) (r^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact j.nn zero_le_one
  | succ n ih => simp only [pow_succ]; exact j.mul ih hf

omit [NeZero N] [Fintype I] in
lemma Rule.sum (j : Rule J') {f : I → ZMod N → ℝ} {v : I → ℝ}
    (l : Finset I) (hf : ∀ i ∈ l, J' (f i) (v i)) :
    J' (fun x => ∑ i ∈ l, f i x) (∑ i ∈ l, v i) := by
  induction l using Finset.induction_on with
  | empty => simp only [sum_empty]; exact j.nn le_rfl
  | @insert i l hi ih =>
    simp only [sum_insert hi]
    exact j.add (hf i (mem_insert_self ..)) (ih fun k hk => hf k (mem_insert_of_mem hk))

omit [NeZero N] in
lemma Rule.avg (j : Rule J') [Nonempty I] (f : I → ZMod N → ℝ) (hf : ∀ i, J' (f i) r) :
    J' (fun x => 𝔼 i, f i x) r := by
  have he := j.sum (f:=f) (v:=fun _ => r) univ (fun i _ => hf i)
  have hu := j.mul (j.nn (by positivity : 0 ≤ (Fintype.card I:ℝ)⁻¹)) he
  simp only [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity : (Fintype.card I:ℝ) ≠ 0)] at hu
  simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using hu

def Fare (F : ZMod N → ℝ) (c : ℝ) := Orbit.Binary.Price (fun x => (F x : ℂ)) c
def Tariff (S T : Set (ZMod N)) (F : ZMod N → ℝ) (c : ℝ) := Seal S T (shifted F) c

end
end Linnik2.Finch.Tung

end

/- TungAffine -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def affine (t x : ℝ) := (1+t*x)/(1+t)

lemma affine_one (ht : 0 ≤ t) : affine t 1 = 1 := by
  rw [affine,mul_one,div_self (by positivity)]

lemma affine_inc (ht : 0 < t) : StrictMono (affine t) := by
  intro x y h
  rw [affine,affine]
  gcongr

lemma affine_mem (ht : 0 < t) (hu : t ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    affine t x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (by nlinarith [(abs_le.mp hx).1]) (by positivity)
  exact ((affine_inc ht).monotone (le_of_abs_le hx)).trans_eq (affine_one ht.le)

omit [NeZero N] in
lemma Rule.affine {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (h : J' F 1)
    (ht : 0 ≤ t) : J' (fun x => Tung.affine t (F x)) 1 := by
  have h' := j.mul (j.add (j.nn zero_le_one) (j.mul (j.nn ht) h))
    (j.nn (show 0 ≤ (1+t)⁻¹ by positivity))
  simpa only [mul_one,mul_inv_cancel₀ (by positivity : 1+t ≠ 0),Tung.affine,div_eq_mul_inv] using h'

lemma small_tariff (h : Mark S T (shifted F) r a) (ht : 0 < t)
    (hu : t*a ≤ 1) (hv : r+t*a ≤ s) :
    Tariff S T (fun x => affine t (F x)) (affine t s) := by
  have hs := (h.2 t ht.le hu).le (show 1+t*r+t^2*a ≤ 1+t*s by
    nlinarith only [mul_le_mul_of_nonneg_left hv ht.le])
  have hh := hs.scale (Complex.ofReal (1+t)⁻¹)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_inv_mul] at hh
  unfold Tariff
  convert hh using 1
  funext x y
  simp only [shifted,affine,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
    div_eq_inv_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
  rfl

lemma short_time (a : ℝ) (hr : r < s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t*a ≤ 1 ∧ r+t*a ≤ s := by
  have hf : Tendsto (fun x : ℝ => x*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x)
      (𝓝[>] 0) (𝓝 0)).mul_const a)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hi : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 :=
    (ge_mem_nhds zero_lt_one : ∀ᶠ x : ℝ in 𝓝 0, x ≤ 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hu,hv,hw⟩ := (hp.and (hi.and ((hf.eventually (ge_mem_nhds zero_lt_one)).and
    (hf.eventually (ge_mem_nhds (sub_pos.mpr hr)))))).exists
  exact ⟨t,ht,hu,hv,by linarith⟩

end
end Linnik2.Finch.Tung

end

/- TungRules -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma Fare.rule (N : ℕ) [NeZero N] : Rule (Fare (N:=N)) := by
  constructor
  · exact fun h h' => Orbit.Binary.Price.relax h h'
  · intro c
    simpa only [Fare,Complex.norm_real,Real.norm_eq_abs] using Orbit.Binary.Price.constant (X:=N) (c:ℂ)
  · intro F G r s hf hg
    simp only [Fare,Complex.ofReal_add]
    exact Orbit.Binary.Price.add hf hg
  intro F G r s hf hg
  simp only [Fare,Complex.ofReal_mul]
  exact Orbit.Binary.Price.mul hf hg

lemma Tariff.rule (S T : Set (ZMod N)) : Rule (Tariff S T) := by
  constructor
  · exact fun h h' => Seal.le h h'
  · intro c
    have h := (Finch.unit S T).scale (c:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,mul_one] at h
    unfold Tariff
    convert h using 1
    funext x y
    simp [shifted]
  · intro F G r s hf hg
    unfold Tariff
    convert Seal.add hf hg using 1
    funext x y
    simp [shifted]
  intro F G r s hf hg
  unfold Tariff
  convert Seal.times hf hg using 1
  funext x y
  simp [shifted]

lemma score_fare (hp : Aligned p) : Fare (score (N:=N) p) 1 := by
  apply (Fare.rule N).avg (f:=fun i x => vote (p i) (pulse N D x i))
  intro i
  have hu := Orbit.Binary.Price.constant (X:=N) (conj (p i).1)
  rw [Complex.norm_conj,(hp i).1] at hu
  have hh := hu.mul (Orbit.Binary.Price.symbol (ray N D (1*2^i.val))).conjugate
  have hj : Fare (fun x => tip (p i) (pulse N D x i)) 1 := by
    simpa only [Fare,pulse,tip,one_mul] using hh.real
  have h₁ : 0 ≤ 1+4*(p i).2 := by linarith only [(hp i).2.1]
  have h₂ : 0 ≤ 2*(1-(p i).2^2) := by nlinarith only [(hp i).2.1,(hp i).2.2]
  have R := Fare.rule N
  simp only [vote,div_eq_mul_inv]
  exact R.mono (R.mul (R.add (R.mul (R.nn h₁) hj) (R.nn h₂))
    (R.nn (by norm_num : (0:ℝ) ≤ 5⁻¹))) (by nlinarith only [sq_nonneg (1-(p i).2)])

end
end Linnik2.Finch.Tung

end

/- TungNet -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Grid (D : ℕ) (W : Finset (Fin D → Note)) (r s : ℝ) : Prop where
  ne : W.Nonempty
  ok : ∀ p ∈ W, Aligned p
  hit : ∀ {N : ℕ} [NeZero N] (x : ZMod N), s ≤ mean D x → ∃ p ∈ W, r < score p x

def takeNote (z : ℂ) : Note := (if z = 0 then 1 else z / (‖z‖:ℂ), ‖z‖)

lemma ok_takeNote {z : ℂ} (hz : ‖z‖ ≤ 1) : OK (takeNote z) := by
  refine ⟨?_,norm_nonneg _,hz⟩
  by_cases h : z = 0
  · simp [takeNote,h]
  simp [takeNote,h]

lemma best_vote (z : ℂ) : vote (takeNote z) z = mass ‖z‖ := by
  have hh : tip (takeNote z) z = ‖z‖ := by
    by_cases h : z = 0
    · simp [tip,h]
    have ht : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    simp only [tip,takeNote,h,↓reduceIte,map_div₀,Complex.conj_ofReal]
    rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ ht,Complex.ofReal_re]
  rw [vote,hh,mass]
  simp only [takeNote]
  ring

lemma find_grid (D : ℕ) [NeZero D] (h : r < s) :
    ∃ W, Grid D W r s := by
  let K := Metric.closedBall (0 : Fin D → ℂ) 1 ∩
    {z | s ≤ 𝔼 i, mass ‖z i‖}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    simp only [mass,Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {p : Fin D → Note // Aligned p}
  let U (p : E) := {z : Fin D → ℂ | r < 𝔼 i, vote (p.val i) (z i)}
  have hU (p : E) : IsOpen (U p) := by
    apply isOpen_lt continuous_const
    simp only [vote,tip,Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin D → ℂ) : z ∈ Metric.closedBall (0 : Fin D → ℂ) 1 ↔ ∀ i, ‖z i‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ p, U p := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨fun i => takeNote (z i),
      fun i => ok_takeNote ((hball z).mp hz.1 i)⟩, ?_⟩
    change r < 𝔼 i, vote (takeNote (z i)) (z i)
    simp only [best_vote]
    exact h.trans_le hz.2
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨insert (fun _ => takeNote 0) (S.image Subtype.val),insert_nonempty ..,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact fun _ => ok_takeNote (by simp)
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  intro N _ x hx
  obtain ⟨p,hp,hz⟩ := Set.mem_iUnion₂.mp
    (hS ⟨(hball _).mpr (pulse_bound (D:=D) x),hx⟩)
  exact ⟨p.val,mem_insert_of_mem (mem_image_of_mem _ hp),hz⟩

end
end Linnik2.Finch.Tung

end

/- TungDial -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def arc (p : Fin D → Note) (t : ℝ) (n : ℕ) (z : ZMod N) :=
  affine t (score p z) ^ n

def dial (W : Finset (Fin D → Note)) (t : ℝ) (n : ℕ) (z : ZMod N) :=
  𝔼 p : W, (arc p.val t n z + arc p.val t n (-z)) * (1/2)

omit [NeZero D] in
lemma dial_neg (W : Finset (Fin D → Note)) (t : ℝ) (n : ℕ) (z : ZMod N) :
    dial W t n (-z) = dial W t n z := by simp only [dial,neg_neg,add_comm]

omit [NeZero D] in
lemma Rule.dial {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (hw : Grid D W u v)
    (h : ∀ p : Fin D → Note, Aligned p → J' (fun z => Tung.affine t (score p z)) r) (n : ℕ) :
    J' (Tung.dial W t n) (r^n) := by
  let : Nonempty W := hw.ne.to_subtype
  unfold Tung.dial
  apply j.avg
  intro p
  have hp := hw.ok p.val p.property
  have he := j.mul (j.add (j.pow (h _ hp) n) (j.pow (h _ hp.flip) n))
    (j.nn (by norm_num : (0:ℝ) ≤ 1/2))
  rw [show (r^n+r^n)*(1/2) = r^n by ring] at he
  simp only [arc,score_neg]
  exact he

lemma arc_ok (hp : Aligned p) (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) (z : ZMod N) :
    arc p t n z ∈ Set.Icc (0:ℝ) 1 := by
  have h := affine_mem ht hu (hp.abs z)
  exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩

lemma dial_ok (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) (z : ZMod N) :
    dial W t n z ∈ Set.Icc (0:ℝ) 1 := by
  let : Nonempty W := hw.ne.to_subtype
  have he (p : W) : (arc p.val t n z + arc p.val t n (-z)) * (1/2) ∈ Set.Icc (0:ℝ) 1 := by
    have h₁ := arc_ok (hw.ok p.val p.property) ht hu n z
    have h₂ := arc_ok (hw.ok p.val p.property) ht hu n (-z)
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  exact ⟨expect_nonneg fun p _ => (he p).1,expect_le univ_nonempty fun p _ => (he p).2⟩

lemma dial_fee (hw : Grid D W u v) (ht : 0 < t) (n : ℕ) :
    Fare (dial (N:=N) W t n) 1 := by
  simpa only [one_pow] using (Fare.rule N).dial hw
    (fun _ hp => (Fare.rule N).affine (score_fare hp) ht.le) n

end
end Linnik2.Finch.Tung

end

/- TungGap -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma jump {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (ha : 0 < a) :
    ∃ n : ℕ, x^n < y^n/a := by
  have hy := hx.trans_lt hxy
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hy.le)
    ((div_lt_one hy).mpr hxy)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/a))).exists
  rw [div_pow,div_lt_iff₀ (by positivity),one_div,inv_mul_eq_div] at hn
  exact ⟨n,hn⟩

lemma dial_lower (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1) (h : 0 ≤ u)
    {z : ZMod N} (hz : v ≤ mean D z) (n : ℕ) :
    affine t u ^ n / (2 * Fintype.card W) ≤ dial W t n z := by
  let : Nonempty W := hw.ne.to_subtype
  obtain ⟨p,hp,hz'⟩ := hw.hit z hz
  have h₀ : 0 ≤ affine t u := by unfold affine; positivity
  have hl := pow_le_pow_left₀ h₀ ((affine_inc ht hz').le) n
  have hc (p : W) (x : ZMod N) : 0 ≤ arc p.val t n x :=
    (arc_ok (hw.ok _ p.property) ht hu n x).1
  rw [dial,Fintype.expect_eq_sum_div_card,←div_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (single_le_sum
    (f:=fun p : W => (arc p.val t n z + arc p.val t n (-z)) * (1/2))
    (fun p _ => mul_nonneg (add_nonneg (hc p z) (hc p (-z))) (by norm_num))
    (mem_univ (⟨p,hp⟩ : W)))) (by positivity)
  simp only [mul_one_div]
  exact div_le_div_of_nonneg_right (hl.trans (le_add_of_nonneg_right (hc ⟨p,hp⟩ _))) (by norm_num)

lemma dial_upper (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1)
    {z : ZMod N} (hz : mean D z ≤ r) (n : ℕ) :
    dial W t n z ≤ affine t r ^ n := by
  let : Nonempty W := hw.ne.to_subtype
  have he (p : W) (x : ZMod N) (hx : mean D x ≤ r) :
      arc p.val t n x ≤ affine t r ^ n := by
    have hh := hw.ok _ p.property
    exact pow_le_pow_left₀ (affine_mem ht hu (hh.abs x)).1
      ((affine_inc ht).monotone ((le_of_abs_le (hh.score_le x)).trans hx)) _
  refine expect_le univ_nonempty fun i _ => ?_
  linarith only [he i z hz,he i (-z) (by rwa [mean_neg])]

end
end Linnik2.Finch.Tung

end

/- TungShift -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def center (w x : ℝ) := (0.468 - w * (1/4)) + x*(1/4)

lemma center_inc (w : ℝ) : StrictMono (center w) := by
  intro x y h
  unfold center
  linarith only [h]

lemma center_ok (hw : w ∈ Set.Icc (0:ℝ) 1) (hx : u ∈ Set.Icc (0:ℝ) 1) :
    center w u ∈ Set.Icc (0:ℝ) 1 := by
  unfold center
  constructor <;> linarith only [hw.1,hw.2,hx.1,hx.2]

lemma center_self (w : ℝ) : center w w = 0.468 := by unfold center; ring

omit [NeZero N] in
lemma Rule.center {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J')
    (hw : w ≤ 1) (h : J' F u) :
    J' (fun x => Tung.center w (F x)) (Tung.center w u) := by
  exact j.add (j.nn (by linarith : 0 ≤ 0.468-w*(1/4))) (j.mul h
    (j.nn (by norm_num : (0:ℝ) ≤ 1/4)))

def peak (W : Finset (Fin D → Note)) (t u : ℝ) (n : ℕ) :=
  affine t u ^ n / (2 * Fintype.card W)

omit [NeZero D] in
lemma peak_ok (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1)
    (hx : u ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    peak W t u n ∈ Set.Icc (0:ℝ) 1 := by
  let : Nonempty W := hw.ne.to_subtype
  have ha := affine_mem ht hu (show |u| ≤ 1 by rw [abs_of_nonneg hx.1]; exact hx.2)
  refine ⟨div_nonneg (pow_nonneg ha.1 _) (by positivity),?_⟩
  apply (div_le_self (pow_nonneg ha.1 _) ?_).trans (pow_le_one₀ ha.1 ha.2)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)

omit [NeZero D] in
lemma pick_peak (hw : Grid D W u v) (ht : 0 < t) (hr : 0 ≤ r) (hu : r < u) :
    ∃ n, affine t r ^ n < peak W t u n := by
  let : Nonempty W := hw.ne.to_subtype
  exact jump (by unfold affine; positivity) (affine_inc ht hu) (by positivity)

end
end Linnik2.Finch.Tung

end

/- TungWindow -/
section
namespace Linnik2.Finch.Tung
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Loam
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Window (D : ℕ) (r s : ℝ) where
  view : ∀ (N : ℕ) [NeZero N], ZMod N → ℝ
  level : ℝ
  lt : 0.468 < level
  le : level ≤ 1
  safe : ∀ {N : ℕ} [NeZero N] (x : ZMod N), view N x ∈ Set.Icc (0:ℝ) 1
  fee : ∀ (N : ℕ) [NeZero N], Fare (view N) 1
  symm : ∀ {N : ℕ} [NeZero N] (x : ZMod N), view N (-x) = view N x
  low : ∀ {N : ℕ} [NeZero N] (x : ZMod N), mean D x ≤ r → view N x ≤ 0.468
  high : ∀ {N : ℕ} [NeZero N] (x : ZMod N), s ≤ mean D x → level ≤ view N x

lemma window (D : ℕ) [NeZero D] (ht : 0 < t) (hu : t ≤ 1)
    (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1) :
    ∃ B : Window D r s, ∀ {N : ℕ} [NeZero N] (S T : Set (ZMod N)),
      (∀ p : Fin D → Note, Aligned p →
        Tariff S T (fun z => affine t (score p z)) (affine t r)) →
      Tariff S T (B.view N) 0.468 := by
  obtain ⟨u,hru,hus⟩ := exists_between hs
  obtain ⟨W,hW⟩ := find_grid D hus
  obtain ⟨n,hn⟩ := pick_peak hW ht hr hru
  let w := affine t r ^ n
  have hm := affine_mem ht hu (show |r| ≤ 1 by rw [abs_of_nonneg hr]; exact hs.le.trans hv)
  have hw : w ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hm.1 _,pow_le_one₀ hm.1 hm.2⟩
  have h₁ : 0.468 < center w (peak W t u n) :=
    (center_self w).symm.trans_lt (center_inc w hn)
  have h₂ := peak_ok hW ht hu ⟨hr.trans hru.le,hus.le.trans hv⟩ n
  refine ⟨⟨fun _ _ x => center w (dial W t n x),_,h₁,(center_ok hw h₂).2,
    fun x => center_ok hw (dial_ok hW ht hu n x),?_,?_,?_,?_⟩,?_⟩
  · intro N _
    exact (Fare.rule N).mono ((Fare.rule N).center hw.2 (dial_fee hW ht n))
      (center_ok hw (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).2
  · intro N _ x
    exact congrArg (center w) (dial_neg W t n x)
  · intro N _ x hx
    exact ((center_inc w).monotone (dial_upper hW ht hu hx n)).trans_eq (center_self w)
  · intro N _ x hx
    exact (center_inc w).monotone (dial_lower hW ht hu (hr.trans hru.le) hx n)
  intro N _ S T h
  have h' := (Tariff.rule S T).center hw.2 ((Tariff.rule S T).dial hW h n)
  rw [center_self] at h'
  exact h'

end
end Linnik2.Finch.Tung

end
