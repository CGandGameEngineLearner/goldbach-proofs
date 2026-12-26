import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup062
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup003
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup059

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveCover
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
variable {ι : Type*} {s : Scale ι} {X Z m k : ι → ℕ} {μ : ι → Mass}
    {R : ι → ℕ → ℝ} {x y a t r : ℝ} {u : Bool}
open ChenMoving.Tw.Local.Pack
open ChenMoving.Tw.Local.Pack.Grain

def reserve (s : Scale ι) (X Z : ι → ℕ) (μ : ι → Mass) (i : ι) :=
  expense (μ i) (normal (s.X i) (Z i)) (X i) (Z i)

theorem reserve_ready (hs : s.Ultra) (hx : Count s X 1) (hz : Count s Z 0)
    (hz' : Tendsto Z s.l atTop) (μ : ι → Mass) (hf : Frame s m k t x) (hfit : Fits s m t y)
    (hy : 1/100≤y) (hxy : x≤y) (hr : valid u r) (he : t+r*x=mid-y/2) :
    ∀ᶠ i in s.l,Paid (μ i) (normal (s.X i) (Z i)) (reserve s X Z μ i) (X i)
      (Z i) (m i) (scheme (k i) r) u := by
  have ht : 0≤t := hs.order (s.c 1).rate hf.mark.rate
    (hf.mark.pos.mono fun i hi => Nat.cast_le.mpr hi)
  have hr' : 0<r := by linarith only [hr.1]
  obtain ⟨n,hn,hg,hF⟩ := pick_bin hy (by linarith only [he,mul_pos hr' hf.xpos,ht])
  obtain ⟨v,w,a,b,hv,hw,ha,hb,hc,hm⟩ := hfit
  obtain ⟨h₁,h₂,h₃,_⟩ := bins_spec hn
  have hY := power hx h₁
  have hK := power hx h₃.le
  have hD := tier_rate hf.stop hf.xpos hr'
  filter_upwards [hf.mark.pos,hf.free,hz.lt hf.stop hf.xpos,hz'.eventually_ge_atTop 2,
    hm,hv.le (power hx (by norm_num [anchor] : 0≤anchor)) (ha.trans_lt (by norm_num [border,anchor])),
    hw.pos,hw.le hK (hb.trans_lt hg),hf.stop.le hK (hxy.trans_lt hg),
    (hf.mark.mul hw).le hY (hc.trans_lt hF),(hf.mark.mul hD).le hY (he.trans_lt hF),
    hY.le hx (h₂.trans (by norm_num [Tw.Local.d0]))]
    with i h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  intro d hd
  have hrow := insert_bin hn rfl rfl h₇ h₆ h₅ h₄ hr h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ hd
  have ht' : d≤tier (k i) r := (coeff_support _ _ _ _ hd).2.le
  exact ⟨(Nat.mul_le_mul_left _ ht').trans (h₁₄.trans h₁₅),by rw [reserve,expense,if_pos hrow]⟩

def spent (s : Scale ι) (X Z : ι → ℕ) (μ : ι → Mass) (n : ℕ) (i : ι) :=
  ((tau (X i):ℝ)+1)^7 * (∑ j∈bin (X i) (Z i) n,|residual (μ i) (normal (s.X i) (Z i)) j|)

theorem ledger_of_spent (hs : s.Ultra) (hx : Count s X 1) (hz : Count s Z 0)
    (hz' : Tendsto Z s.l atTop) (hμ : ∀ᶠ i in s.l,Monotone (μ i))
    (h : ∀ n∈bins,Tendsto (spent s X Z μ n) s.l (𝓝 0)) :
    Ledger s X Z μ (reserve s X Z μ) := by
  refine ⟨hs,hz',hz,hμ,Eventually.of_forall fun i => expense_pos _ _ _ _,?_,
    fun hf hfit hy hxy hr he => reserve_ready hs hx hz hz' μ hf hfit hy hxy hr he⟩
  have hh := tendsto_finsetSum bins h
  simp only [sum_const_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall fun _ => loss_nonneg (expense_pos _ _ _ _) _ _ _
  apply Eventually.of_forall
  intro i
  simp only [spent,loss,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [probe_total]
  exact sum_expense _ _ _ _


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.NarrowTail
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.AP

open Filter Topology Real
open FareyBrun ErdosStraus.BrunHooley
/- Specialization of the Brun tail estimates above with the sharper numerical constant. -/
private theorem euler_from_mass (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 4/5) :
    Real.exp (-5 * ∑ p ∈ P, w p) ≤ ∏ p ∈ P, (1-w p) := by
  rw [mul_sum,Real.exp_sum]
  apply fareyProdLe (fun _ _ => (Real.exp_pos _).le)
  intro p hp
  obtain ⟨hw0,hw1⟩ := hw p hp
  have hpos : 0 < 1-w p := by linarith
  have hi : (1-w p)⁻¹ ≤ 5 := by
    rw [← one_div,div_le_iff₀ hpos]
    linarith
  apply (Real.le_log_iff_exp_le hpos).mp
  have hh := mul_le_mul_of_nonneg_left hi hw0
  have hid := mul_inv_cancel₀ hpos.ne'
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  nlinarith

set_option maxRecDepth 4096 in
theorem narrow_tail {m : ℕ} (P : Fin m → Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p ≤ 4/5)
    (hm : ∀ j, (∑ p ∈ P j, w p) ≤ 16) :
    (∑ j : Fin m, ((∑ p ∈ P j, w p) ^ (2*FareyBrun.rank 128 j.val+1) /
      ((2*FareyBrun.rank 128 j.val+1).factorial:ℝ)) /
        (∏ p ∈ P j, (1-w p))) ≤ 1/67108864 := by
  let d (j : ℕ) := 2*FareyBrun.rank 128 j+1
  let t (i : ℕ) := (32:ℝ)^i / i.factorial
  have row (j : Fin m) : ((∑ p ∈ P j, w p)^(d j.val) /
      ((d j.val).factorial:ℝ)) / (∏ p ∈ P j, (1-w p)) ≤
      (Real.exp 80 / 2^256) * t (d j.val) := by
    have hV : Real.exp (-80) ≤ ∏ p ∈ P j, (1-w p) :=
      (Real.exp_le_exp.mpr (by linarith [hm j])).trans (euler_from_mass _ _ (hw j))
    have hS := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun p hp => (hw j p hp).1)) (hm j) (d j.val))
      (by positivity : (0:ℝ) ≤ (d j.val).factorial)
    apply (div_le_div₀ (by positivity : (0:ℝ) ≤ 16^(d j.val) / ((d j.val).factorial:ℝ))
      hS (Real.exp_pos (-80)) hV).trans
    have hd : 256 ≤ d j.val := by dsimp [d,FareyBrun.rank]; omega
    have h2 : (2:ℝ)^256 ≤ 2^(d j.val) := pow_le_pow_right₀ (by norm_num) hd
    dsimp only [t]
    rw [show (32:ℝ) = 2*16 by norm_num,mul_pow,Real.exp_neg,div_inv_eq_mul]
    have hf : (0:ℝ) < (d j.val).factorial := by positivity
    have hc : (0:ℝ) < 2^256 := by positivity
    field_simp [hf.ne',hc.ne']
    exact h2
  have hsum : ∑ j : Fin m, t (d j.val) ≤ Real.exp 32 := by
    let g (i : ℕ) := t (2*i+3)
    have total := factorial_odd_tail_sum_le_exp (128+m) 32 (by norm_num)
    change ∑ j : Fin (128+m), g j.val ≤ Real.exp 32 at total
    rw [Fin.sum_univ_eq_sum_range g (128+m),sum_range_add] at total
    have hn : 0 ≤ ∑ i ∈ range 128, g i := sum_nonneg fun i _ => by dsimp [g,t]; positivity
    have he (j : ℕ) : t (d j) = g (128+j) := by rfl
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => g (128+j)) m]
    linarith
  apply (sum_le_sum (s := univ) (fun j _ => row j)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ Real.exp 80 / 2^256)).trans
  have h112 : Real.exp 112 ≤ (4:ℝ)^112 := by
    rw [show (112:ℝ) = (112:ℕ)*1 by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    linarith [Real.exp_one_lt_d9]
  calc
    _ = Real.exp 112 / 2^256 := by
      rw [show (112:ℝ) = 80+32 by norm_num,Real.exp_add]
      ring
    _ ≤ (4:ℝ)^112 / 2^256 := div_le_div_of_nonneg_right h112 (by positivity)
    _ ≤ 1/67108864 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<67108864)).mpr
      rw [one_mul,show (4:ℝ) = 2^2 by norm_num,show (67108864:ℝ) = 2^26 by norm_num,
        ← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide : 2*112+26 ≤ 256)

theorem narrow_model {z : ℕ} (hz : 2≤z) {R : (p : ℕ) → Finset (ZMod p)} (hr : admissible z R) :
    0 ≤ volume z R ∧ volume z R ≤ box (parts z) (mass R) (evenCut z) ∧
    box (parts z) (mass R) (evenCut z) ≤ 1000001/1000000 * volume z R ∧
    999999/1000000 * volume z R ≤ lower (parts z) (mass R) (cut z) := by
  let P := parts z
  let w := mass R
  have h1 (j) (p : ℕ) (hp : p ∈ P j) : 0≤w p ∧ w p ≤ 4/5 :=
    ⟨by unfold w mass; positivity,(hr.2 p (parts_prime z j p hp).1 (parts_prime z j p hp).2).2⟩
  have hw (j) (p : ℕ) (hp : p ∈ P j) : 0≤w p ∧ w p<1 :=
    ⟨(h1 j p hp).1,(h1 j p hp).2.trans_lt (by norm_num)⟩
  have hm (j) : ∑ p ∈ P j, w p ≤ 16 := by
    calc
      _ ≤ ∑ p ∈ P j, 2*(2/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        exact (hr.2 p (parts_prime z j p hp).1 (parts_prime z j p hp).2).1.trans_eq (by ring)
      _ ≤ 16 := by rw [←mul_sum]; dsimp only [P,parts]; linarith only [block_mass 1 z j.val hz]
  have he : volume z R = ∏ j, ∏ p ∈ P j, (1-w p) := by
    rw [volume,←parts_cover hz,prod_biUnion]
    exact (parts_disjoint hz).set_pairwise _
  have hv : 0≤volume z R := by
    rw [he]
    exact prod_nonneg fun j _ => prod_nonneg fun p hp => sub_nonneg.mpr (hw j p hp).2.le
  have ht := narrow_tail P w h1 hm
  have hexp : Real.exp (1/67108864) ≤ 1000001/1000000 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (1:ℝ)/67108864<1)).trans
      (by norm_num)
  refine ⟨hv,?_,?_,?_⟩
  · rw [he]
    exact product_even_truncations_ge_product P w (fun j p h => ⟨(hw j p h).1,(hw j p h).2.le⟩) (cut z)
  · apply (product_truncation_upper P w hw (cut z)).trans
    rw [← he,mul_comm (volume z R)]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ht).trans hexp) hv
  · apply le_trans _ (lower_model P (cut z) w hw _ ht)
    rw [←he,mul_comm (volume z R)]
    exact mul_le_mul_of_nonneg_right (by linarith) hv

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PoolBase
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun ArithmeticFunction
open ChenMoving.Tw.Local
open ChenMoving.Tw.Local.Pack
variable {X z k b H T D Y : ℕ} {U : Finset ℕ} {w f : ℕ → ℝ} {u : Bool} {E L B : ℝ}

def net (u : Bool) (z : ℕ) (v : ℕ → ℝ) :=
  if u then (100001/100000)*hi z v-AP.lo z v else hi z v

theorem net_model (hz : 2≤z) {A : (p : ℕ) → Finset (ZMod p)} (h : AP.admissible z A) :
    AP.volume z A≤net false z (mass A) ∧
    net false z (mass A)≤(1000001/1000000)*AP.volume z A ∧
    (1/100000)*net false z (mass A) ≤ net true z (mass A) ∧
    net true z (mass A) ≤ (1/50000)*net false z (mass A) := by
  obtain ⟨hp,hl,hu,hv⟩ := narrow_model hz h
  have hq := lo_le_hi h
  simp only [net,hi,AP.lo,Bool.false_eq_true,↓reduceIte] at hq ⊢
  exact ⟨hl,hu,by linarith only [hq],by linarith only [hu,hv,hp]⟩

theorem guard (u : Bool) (hz : 2≤z) (A : (p : ℕ) → Finset (ZMod p)) (q : ℕ) :
    0≤net u z (indicator A q) := by
  obtain ⟨h₁,h₂⟩ := indicator_bounds hz A q
  have hc : 0≤(if clean z A q then (1:ℝ) else 0) := by split <;> norm_num
  unfold net hi AP.lo
  split <;> linarith only [h₁,h₂,hc]

def budget (u : Bool) (U : Finset ℕ) (H z : ℕ) :=
  ∑ T∈U,(H:ℝ)*net u z (mass (omitted T))

def baseTotal (U : Finset ℕ) (H z : ℕ) :=
  ∑ T∈U,(H:ℝ)*AP.volume z (omitted T)

theorem budget_cmp (hz : 2≤z) (hU : ∀ T∈U,T % 6=4) (H : ℕ) :
    baseTotal U H z≤budget false U H z ∧
    budget false U H z≤1000001/1000000*baseTotal U H z ∧
    1/100000*budget false U H z ≤ budget true U H z ∧
    budget true U H z ≤ 1/50000*budget false U H z := by
  unfold baseTotal budget
  rw [mul_sum,mul_sum,mul_sum]
  refine ⟨sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_⟩ <;> intro T ht
  · exact mul_le_mul_of_nonneg_left (net_model hz (omitted_ok (hU _ ht) z)).1 (Nat.cast_nonneg _)
  · rw [mul_left_comm (1000001/1000000:ℝ)]
    exact mul_le_mul_of_nonneg_left (net_model hz (omitted_ok (hU _ ht) z)).2.1 (Nat.cast_nonneg _)
  · rw [mul_left_comm (1/100000:ℝ)]
    exact mul_le_mul_of_nonneg_left (net_model hz (omitted_ok (hU _ ht) z)).2.2.1 (Nat.cast_nonneg _)
  rw [mul_left_comm (1/50000:ℝ)]
  exact mul_le_mul_of_nonneg_left (net_model hz (omitted_ok (hU _ ht) z)).2.2.2 (Nat.cast_nonneg _)

def pool (u : Bool) (U : Finset ℕ) (H z : ℕ) (f : ℕ → ℝ) :=
  ∑ T∈U,∑ q∈interval (AP.start T H) H,
    vonMangoldt q * f q * net u z (indicator (omitted T) q)

def sample (u : Bool) (U : Finset ℕ) (H z : ℕ) (B : ℝ) : Mass where
  toFun f := pool u U H z f / (budget u U H z * B)
  map_add' f g := by simp only [pool,Pi.add_apply,mul_add,add_mul,sum_add_distrib,add_div]
  map_smul' a f := by
    simp only [pool,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro T _
    apply sum_congr rfl
    intro q _
    ring

theorem mono_sample (hz : 2≤z) (h₀ : 0≤budget u U H z) (hB : 0≤B) :
    Monotone (sample u U H z B) := by
  intro f g h
  apply div_le_div_of_nonneg_right _ (mul_nonneg h₀ hB)
  apply sum_le_sum
  intro T _
  apply sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h q) vonMangoldt_nonneg)
    (guard _ hz _ q)


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PoolTest
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun ArithmeticFunction
open ChenMoving.Tw.Local
open ChenMoving.Tw.Local.Pack
variable {X z k b H T D Y : ℕ} {U : Finset ℕ} {w f : ℕ → ℝ} {u : Bool} {E L B : ℝ}

theorem net_held {g : Trial} {A : (p : ℕ) → Finset (ZMod p)}
    (u : Bool) (hz : 2≤z) (hr : AP.admissible z A) (hg : paid g z Y H E) :
    (∑ n∈interval Y H,g.f n * net u z (indicator A n)) -
    g.mean Y * net u z (mass A) ≤ 10*(z:ℝ)*charge z E := by
  have hh := vector hz hr hg
  have hp := charge_nonneg z hg.1
  have h₁ := mul_le_mul_of_nonneg_right (cell_cost hz) hp
  cases u
  · simp only [net,Bool.false_eq_true,↓reduceIte]
    linarith only [(abs_le.mp hh.1).2,h₁,hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (blockCount z)) hp]
  simp only [net,↓reduceIte,mul_sub,sum_sub_distrib]
  have h₂ : (∑ n∈interval Y H,g.f n * (100001/100000 * hi z (indicator A n))) =
      100001/100000 * ∑ n∈interval Y H,g.f n * hi z (indicator A n) := by
    rw [mul_sum]
    exact sum_congr rfl fun n _ => mul_left_comm ..
  rw [h₂]
  linarith only [(abs_le.mp hh.1).2,hh.2,h₁,hp]

def billTotal (z : ℕ) (E : ℝ) := 10*(z:ℝ)*charge z (charge z E)

theorem local_sum {g : Trial} {a : ℕ} (u : Bool) (hz : 2≤z) (hU : U⊆targets X)
    (hE : 0≤E) (hh : held (targets X) g z H (offset H a) E)
    (A : ℕ → (p : ℕ) → Finset (ZMod p)) (hr : ∀ T∈U,AP.admissible z (A T)) :
    (∑ T∈U,∑ n∈interval (offset H a T) H,g.f n * net u z (indicator (A T) n)) -
    (∑ T∈U,g.mean (offset H a T) * net u z (mass (A T))) ≤ billTotal z E := by
  have hp (T) := charge_nonneg z (debit_paid g z (offset H a T) H).1
  rw [← sum_sub_distrib,billTotal]
  apply (sum_le_sum (fun T ht => net_held u hz (hr T ht) (debit_paid ..))).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hU
    (fun T _ _ => hp T)).trans (sum_charges hh hE)) (by positivity)

theorem pool_sum (u : Bool) (hz : 2≤z) (hU : U⊆targets X) (hE : 0≤E)
    (hh : held (targets X) (experiment false (vM H) D w) z H (offset H 0) E) :
    pool u U H z (realShift D w) - realMean D w*budget u U H z ≤ billTotal z E := by
  have h := local_sum u hz hU hE hh omitted (fun T ht =>
    omitted_ok (mem_filter.mp (hU ht)).2 z)
  rw [pool,budget,mul_sum]
  simp only [offset,experiment,vM,Tw.Local.raw,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at h
  simpa only [←mul_assoc,mul_comm (realMean D w) (H:ℝ)] using h

theorem sample_sum (hz : 2≤z) (hU : U⊆targets X) (hE : 0≤E)
    (hh : held (targets X) (experiment false (vM H) D w) z H (offset H 0) E)
    (hc : 0<budget u U H z * B) :
    sample u U H z B (realShift D w) - realMean D w / B ≤
      billTotal z E / (budget u U H z * B) := by
  have hv := left_ne_zero_of_mul hc.ne'
  have hb := right_ne_zero_of_mul hc.ne'
  change pool u U H z (realShift D w) / _ - _ ≤ _
  rw [show realMean D w / B=realMean D w * budget u U H z / (budget u U H z * B) by field_simp,
    ←sub_div]
  exact div_le_div_of_nonneg_right (pool_sum u hz hU hE hh) hc.le


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PoolScale
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun ArithmeticFunction
open ChenMoving.Tw.Local ChenMoving.Tw.Local.Pack
variable {ι : Type*} {s : Scale ι} {X Z H : ι → ℕ} {U : ι → Finset ℕ} 
    {f : ι → ℝ} {a b c : ℝ} {u : Bool}

structure Setting (s : Scale ι) (X H Z : ι → ℕ) (U : ι → Finset ℕ) : Prop where
  system : ScaleData s X H Z (fun i => Tw.height (X i))
  ultra : s.Ultra
  zbig : Tendsto Z s.l atTop
  sub : ∀ᶠ i in s.l,U i⊆targets (X i)
  mass : Rate s (fun i => baseTotal (U i) (H i) (Z i)) (5/3)

theorem vanish (h : Rate s f a) (ha : a<0) : Tendsto f s.l (𝓝 0) := by
  have hh := ((s.fixed zero_lt_one).div h).grow (by linarith)
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hh

def stake (s : Scale ι) (Z H : ι → ℕ) (U : ι → Finset ℕ) (u : Bool) (i : ι) :=
  budget u (U i) (H i) (Z i) * normal (s.X i) (Z i)

def funds (s : Scale ι) (Z H : ι → ℕ) (U : ι → Finset ℕ) (u : Bool) (i : ι) :=
  sample u (U i) (H i) (Z i) (normal (s.X i) (Z i))

variable (h : Setting s X H Z U)
namespace Setting
include h

theorem normal_rate : Rate s (fun i => normal (s.X i) (Z i)) 0 := by
  have hl := (h.system.presieve.add (s.c 1)).rate.log_base (by
    filter_upwards [h.system.range] with i hi
    exact_mod_cast (show 2≤Z i+1 by have := hi.1;omega))
  exact ((hl.smul expC_pos).div s.lograte).adjust (by norm_num)

theorem budgets (u : Bool) : Rate s (fun i => budget u (U i) (H i) (Z i)) (5/3) := by
  refine (h.mass.smul (by norm_num : (0:ℝ)<1/100000)).squeeze
    (h.mass.smul (by norm_num : (0:ℝ)<2)) ?_ ?_ <;>
    filter_upwards [h.sub,h.system.range,h.mass.pos] with i h₁ h₂ h₃
  all_goals
    obtain ⟨ha,hb,hc,hd⟩ := budget_cmp h₂.1
      (fun T ht => (mem_filter.mp (h₁ ht)).2) (H i)
    cases u <;> linarith only [ha,hb,hc,hd,h₃]

theorem stake_rate (u : Bool) : Rate s (stake s Z H U u) (5/3) :=
  ((h.budgets u).mul h.normal_rate).adjust (add_zero _)

theorem monotone (u : Bool) : ∀ᶠ i in s.l, Monotone (funds s Z H U u i) := by
  filter_upwards [h.system.range,(h.budgets u).pos,h.normal_rate.pos] with i hi hj hk
  exact mono_sample hi.1 hj.le hk.le

theorem charge_rate (h₀ : Rate s f a) :
    Rate s (fun i => charge (Z i) (f i)) a :=
  (h.system.aux.rate.mul (h.system.aux.rate.mul h₀)).adjust (by ring)

theorem bill_rate (h₀ : Rate s f a) :
    Rate s (fun i => billTotal (Z i) (f i)) a :=
  ((h.system.presieve.rate.smul (by norm_num : (0:ℝ)<10)).mul
    (h.charge_rate (h.charge_rate h₀))).adjust (by ring)

theorem reserve_rate :
    Rate s (fun i => ((tau (X i):ℝ)+1)^7) 0 :=
  ((h.system.n.tau_rate.rate.add (s.fixed zero_lt_one)).pow 7).adjust (by norm_num)

theorem low {e : ℝ} (he : 0<e) : ∀ᶠ i in s.l,(Z i:ℝ)≤(X i:ℝ)^e :=
  (h.system.presieve.rate.lt (h.system.n.rate.real e) (by simpa using he)).mono fun _ h => h.le

end Setting


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PoolLedger
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun ArithmeticFunction
open ChenMoving.Tw.Local ChenMoving.Tw.Local.Pack
variable {ι : Type*} {s : Scale ι} {X Z H : ι → ℕ} {U : ι → Finset ℕ} 
    {f : ι → ℝ} {a b c : ℝ} {u : Bool}
variable (h : Setting s X H Z U)
namespace Setting
include h

open Grain

theorem factor_rate (e : ℝ) :
    Rate s (fun i => H i * (X i:ℝ)^(1-e)) (5/3-e) :=
  (h.system.length.rate.mul (h.system.n.rate.real _)).adjust (by ring)

theorem charge_limit (u : Bool) {e : ℝ} (he : 0<e) :
    Tendsto (fun i => ((tau (X i):ℝ)+1)^7 *
      (billTotal (Z i) (H i*(X i:ℝ)^(1-e))/stake s Z H U u i)) s.l (𝓝 0) :=
  vanish (h.reserve_rate.mul ((h.bill_rate (h.factor_rate e)).div (h.stake_rate u))) (by linarith)

theorem ledger (u : Bool) :
    Ledger s X Z (funds s Z H U u) (reserve s X Z (funds s Z H U u)) := by
  refine ledger_of_spent h.ultra h.system.n h.system.presieve h.zbig (h.monotone u) ?_
  intro n hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bins_spec hn
  obtain ⟨e,he,hr⟩ := marked_uniform h₁ h₂ h₃ h₄
    (by norm_num [anchor] : 0≤anchor) (by norm_num [anchor])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.charge_limit u he) ?_ ?_
  · exact Eventually.of_forall fun _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  filter_upwards [h.system.grow.eventually hr,h.low he,h.sub,h.system.range,
    (h.stake_rate u).pos,(h.factor_rate e).pos] with i hi hl hu hz hp hq
  unfold spent
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [probe_total]
  have ht := probe_ok (X i) (Z i) n (funds s Z H U u i) (normal (s.X i) (Z i))
  have hc := hi _ _ hz.2 hz.1 hl _ ht.1 ht.2
  exact sample_sum (u:=u) (B:=normal (s.X i) (Z i)) hz.1 hu hq.le hc.1 hp

theorem upper_gate :
    ∀ᶠ i in s.l,pool true (U i) (H i) (Z i) (rawGate s Z i) <
      7 * stake s Z H U true i := by
  filter_upwards [(h.ledger true).ceiling,(h.stake_rate true).pos] with i hi hp
  exact (div_lt_iff₀ hp).mp hi

theorem lower_score :
    ∀ᶠ i in s.l,16869/10000 * stake s Z H U false i <
      pool false (U i) (H i) (Z i) (rawScore s Z i) := by
  filter_upwards [(h.ledger false).profit,(h.stake_rate false).pos] with i hi hp
  exact (lt_div_iff₀ hp).mp hi

end Setting

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PoolClean
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun ArithmeticFunction
open ChenMoving.Tw.Local
open ChenMoving.Tw.Local.Pack
variable {X z k b H T D Y : ℕ} {U : Finset ℕ} {w f : ℕ → ℝ} {u : Bool} {E L B : ℝ}

def gross (U : Finset ℕ) (H z k b : ℕ) :=
  ∑ T∈U,∑ q∈Sw.candidates z (AP.start T H) H T, vonMangoldt q * score z k b q

theorem basic (z k b n : ℕ) : score z k b n ≤ gate z 1 k n ∧
    0≤gate z 1 k n ∧ gate z 1 k n≤1 := by
  constructor
  · apply sub_le_self
    apply sum_nonneg
    intro p hp
    unfold gate ind
    split <;> norm_num
  unfold gate ind
  split <;> norm_num

theorem clean_net (hz : 2≤z) (n k b T : ℕ) :
    score z k b n * net false z (indicator (omitted T) n) -
    gate z 1 k n * net true z (indicator (omitted T) n) ≤
    score z k b n * (if clean z (omitted T) n then 1 else 0) := by
  obtain ⟨ha,hb⟩ := indicator_bounds hz (omitted T) n
  obtain ⟨hx,hy,_⟩ := basic z k b n
  have hc : 0≤(if clean z (omitted T) n then (1:ℝ) else 0) := by split <;> norm_num
  simp only [net,Bool.false_eq_true,↓reduceIte,hi,AP.lo]
  linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left ha hy,mul_nonneg hy (hc.trans hb)]

theorem pool_clean (hz : 2≤z) (U : Finset ℕ) (H k b : ℕ) :
    pool false U H z (score z k b) - pool true U H z (gate z 1 k) ≤ gross U H z k b := by
  unfold pool gross
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro T ht
  rw [←sum_sub_distrib,Sw.candidates,sum_filter]
  apply sum_le_sum
  intro n hn
  have h := mul_le_mul_of_nonneg_left (clean_net hz n k b T) (vonMangoldt_nonneg (n:=n))
  simp only [mul_sub,←mul_assoc,mul_ite,mul_one,mul_zero] at h
  exact h

theorem Setting.direct_gain {ι : Type*} {s : Scale ι} {X H Z : ι → ℕ} {U : ι → Finset ℕ}
    (h : Setting s X H Z U) :
    ∀ᶠ i in s.l,1686/1000 * stake s Z H U false i <
      gross (U i) (H i) (Z i) (endpoint s left i) (endpoint s edge i) := by
  filter_upwards [h.lower_score,h.upper_gate,h.sub,h.system.range,h.normal_rate.pos,
    (h.stake_rate false).pos] with i hlo hhi hU hz hp h₀
  have hm := (budget_cmp hz.1 (fun T ht => (mem_filter.mp (hU ht)).2) (H i)).2.2.2
  have hs := mul_le_mul_of_nonneg_right hm hp.le
  rw [mul_assoc] at hs
  change stake s Z H U true i ≤ 1/50000 * stake s Z H U false i at hs
  apply lt_of_lt_of_le _ (pool_clean hz.1 _ _ _ _)
  unfold rawScore at hlo
  unfold rawGate at hhi
  linarith only [hlo,hhi,hs,h₀]


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughPair
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin

variable {B z n m p r d l t : ℕ} {f : ℕ → ℂ}

structure Alternating (z : ℕ) (f : ℕ → ℂ) : Prop where
  neg : ∀ p, p.Prime → p≤z → ∀ d, ¬p∣d → f (p*d)= - f d
  square : ∀ p, p.Prime → p≤z → ∀ d, p*p∣d → f d=0

def setAt (n B p : ℕ) :=
  n.divisors.filter fun d => d≤B ∨ p∣d ∧ d/p≤B

theorem cancel (hf : Alternating z f) (hp : p.Prime) (hz : p≤z) (hn : p∣n) (B : ℕ) :
    ∑ d∈setAt n B p,f d=0 := by
  rw [←sum_filter_add_sum_filter_not (setAt n B p) (fun d => p∣d)]
  apply eq_neg_iff_add_eq_zero.mp
  rw [←sum_neg_distrib]
  symm
  refine sum_bij_ne_zero (fun d _ _ => p*d) ?_ ?_ ?_ ?_
  · intro d hd _
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    obtain ⟨hc,he⟩ := mem_filter.mp ha
    obtain ⟨hi,hj⟩ := Nat.mem_divisors.mp hc
    have h := (hp.coprime_iff_not_dvd.mpr hb).mul_dvd_of_dvd_of_dvd hn hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,hj⟩,
      Or.inr ⟨dvd_mul_right ..,?_⟩⟩,dvd_mul_right ..⟩
    rw [Nat.mul_div_cancel_left _ hp.pos]
    exact he.resolve_right (fun h => hb h.1)
  · intro a _ _ b _ _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro d hd h₀
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    obtain ⟨hc,he⟩ := mem_filter.mp ha
    have hu := Nat.mul_div_cancel' hb
    have hq : ¬p∣d/p := by
      intro he
      exact h₀ (hf.square p hp hz d ((Nat.mul_dvd_mul_left p he).trans (dvd_of_eq hu)))
    have hv : d/p≤B := he.elim (fun h => (Nat.div_le_self ..).trans h) (fun h => h.2)
    refine ⟨d/p, mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.div_dvd_of_dvd hb).trans (Nat.dvd_of_mem_divisors hc),(Nat.mem_divisors.mp hc).2⟩,
      Or.inl hv⟩,hq⟩,?_,hu⟩
    rw [←hf.neg p hp hz _ hq,hu]
    exact h₀
  · exact fun d hd _ => (hf.neg p hp hz d (mem_filter.mp hd).2).symm

def muZ (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℂ)

theorem mu_alt (z : ℕ) : Alternating z muZ := by
  constructor
  · intro p hp _ d h
    simp only [muZ,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr h),ArithmeticFunction.moebius_apply_prime hp]
    push_cast;ring
  · intro p hp _ d h
    have hs : ¬ Squarefree d := fun he => hp.ne_one (Nat.isUnit_iff.mp (he p h))
    simp [muZ,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem mu_norm (d : ℕ) : ‖muZ d‖≤1 := by
  simpa [muZ] using (show |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)))

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughMask
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin

variable {B z n m p r d l t : ℕ} {f : ℕ → ℂ}

def short (B : ℕ) (f : ℕ → ℂ) (d : ℕ) := if d≤B then f d else 0
def edge (B z : ℕ) (f : ℕ → ℂ) (d : ℕ) :=
  if B<d ∧ d.minFac≤z ∧ d/d.minFac≤B then f d else 0
def value (B z : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if z<n.minFac then ∑ d∈n.divisors,short B f d else 0

def lead (d m : ℕ) : Prop := m=1 ∨ d.minFac≤ m.minFac

theorem lead_iff (hd : d∣n) (hd' : 1<d) :
    lead d (n/d) ↔ d.minFac=n.minFac := by
  have hp := Nat.minFac_prime hd'.ne'
  have hu : n.minFac≤d.minFac := Nat.minFac_le_of_dvd hp.two_le ((Nat.minFac_dvd _).trans hd)
  constructor
  · intro he
    refine le_antisymm ?_ hu
    refine (Nat.le_minFac.mpr ?_ : n=1 ∨ d.minFac≤n.minFac).resolve_left ?_
    · intro p h hq
      rw [←Nat.mul_div_cancel' hd] at hq
      exact (h.dvd_mul.mp hq).elim (Nat.minFac_le_of_dvd h.two_le) (Nat.le_minFac.mp he _ h)
    · exact fun h => hd'.ne' (Nat.eq_one_of_dvd_one (h ▸ hd))
  · intro h
    apply Nat.le_minFac.mpr
    intro p hp hq
    rw [h]
    exact Nat.minFac_le_of_dvd hp.two_le (hq.trans (Nat.div_dvd_of_dvd hd))

theorem edge_le (h : edge B z f d≠0) : B<d ∧ d≤B*z := by
  unfold edge at h
  split at h
  · rename_i he
    exact ⟨he.1,(Nat.div_mul_cancel (Nat.minFac_dvd d)).symm.le.trans
      (Nat.mul_le_mul he.2.2 he.2.1)⟩
  exact False.elim (h rfl)

theorem expand_term (hb : 1≤B) (hd : d∣n) :
    short B f d + (if lead d (n/d) then edge B z f d else 0) =
    if d≤B ∨ n.minFac≤z ∧ n.minFac∣d ∧ d/n.minFac≤B then f d else 0 := by
  by_cases hc : d≤B
  · simp [short,edge,hc,not_lt.mpr hc]
  have hg : 1<d := lt_of_le_of_lt hb (not_le.mp hc)
  have he : n.minFac∣d ↔ d.minFac=n.minFac := by
    constructor
    · intro hp
      have hh : n≠1 := fun h => hg.ne' (Nat.eq_one_of_dvd_one (h ▸ hd))
      exact le_antisymm (Nat.minFac_le_of_dvd (Nat.minFac_prime hh).two_le hp)
        (Nat.minFac_le_of_dvd (Nat.minFac_prime hg.ne').two_le ((Nat.minFac_dvd d).trans hd))
    · intro hp;rw [←hp];exact Nat.minFac_dvd d
  simp only [short,hc,ite_false,zero_add,lead_iff hd hg,edge,not_le.mp hc,true_and,he,false_or]
  by_cases h : d.minFac=n.minFac
  · simp [h]
  simp [h]

theorem expand (hf : Alternating z f) (hb : 1≤B) (hn : 1<n) :
    value B z f n = ∑ d∈n.divisors,(short B f d + (if lead d (n/d) then edge B z f d else 0)) := by
  rw [sum_congr (s₂:=n.divisors) rfl (fun d hd =>
    expand_term (f:=f) (z:=z) hb (Nat.dvd_of_mem_divisors hd))]
  unfold value
  split
  · rename_i hp
    simp only [not_le.mpr hp,false_and,or_false,short]
  · rename_i hp
    simp only [le_of_not_gt hp,true_and]
    rw [←sum_filter]
    exact (cancel hf (Nat.minFac_prime hn.ne') (le_of_not_gt hp) (Nat.minFac_dvd _) B).symm

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughMatch
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin

variable {α : Type*} {U : Finset α} {x y : α → ℕ} {f : α → ℂ} {P : ℝ}

def Tested (U : Finset α) (x y : α → ℕ) (f : α → ℂ) (P : ℝ) :=
  ∀ a b : ℕ → ℂ, (∀ n,‖a n‖≤1) → (∀ n,‖b n‖≤1) →
    ‖∑ i∈U,a (x i)*b (y i)*f i‖ ≤ P

def agrees (S : Finset ℕ) (a b : ℕ) : Prop := ∀ j∈S,a=j ↔ b=j
def flipAt (a : ℕ → ℂ) (j n : ℕ) := if n=j then -a n else a n

theorem flip_ok {a : ℕ → ℂ} (ha : ∀ n,‖a n‖≤1) (j n : ℕ) :
    ‖flipAt a j n‖≤1 := by
  simp only [flipAt]
  split <;> simpa using ha n

theorem retain (h : Tested U x y f P) (S : Finset ℕ) :
    Tested (U.filter fun i => agrees S (x i) (y i)) x y f P := by
  induction S using Finset.induction_on with
  | empty => simpa [agrees] using h
  | @insert j S hj ih =>
    intro a b ha hb
    have h₁ := ih a b ha hb
    have h₂ := ih (flipAt a j) (flipAt b j) (flip_ok ha j) (flip_ok hb j)
    have he :
        (2:ℂ)*(∑ i∈U with agrees (insert j S) (x i) (y i), a (x i)*b (y i)*f i) =
        (∑ i∈U with agrees S (x i) (y i), a (x i)*b (y i)*f i) +
        (∑ i∈U with agrees S (x i) (y i), flipAt a j (x i)*flipAt b j (y i)*f i) := by
      simp only [sum_filter,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have H : agrees (insert j S) (x i) (y i) ↔
          (x i=j ↔ y i=j) ∧ agrees S (x i) (y i) := by simp [agrees]
      simp only [H,flipAt]
      split_ifs <;> first | ring1 | tauto
    have hp := (norm_add_le ..).trans (add_le_add h₁ h₂)
    rw [←he,norm_mul,Complex.norm_ofNat] at hp
    exact le_of_mul_le_mul_left (hp.trans_eq (two_mul P).symm) (by norm_num : (0:ℝ)<2)

theorem equal_sum (h : Tested U x y f P) :
    ‖∑ i∈U with x i=y i, f i‖ ≤ P := by
  have he : (U.filter fun i => agrees (U.image x) (x i) (y i)) =
      U.filter fun i => x i=y i := by
    ext i
    rw [mem_filter,mem_filter]
    exact and_congr_right fun hi => ⟨fun hh =>
      ((hh _ (mem_image_of_mem x hi)).mp rfl).symm,fun hh => by simp [agrees,hh]⟩
  have hb := retain h (U.image x)
  rw [he] at hb
  simpa using hb (fun _ => 1) (fun _ => 1) (fun _ => norm_one.le) (fun _ => norm_one.le)

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end
