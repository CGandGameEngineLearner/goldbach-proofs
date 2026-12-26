import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup067

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnCharge
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}

theorem center_le (h : Ready X k d) (hb : Band a b) (hs : AP.sizes X H)
    (ht : T∈targets X) (hz : 2≤z) (hw : 0≤W) (hm : (row Y).mean true z ≤ W) :
    Tw.switchedCenter (box X k d H a b) Y z T (AP.start T H+2) ≤
    (weightBound a b (10/log X)/log X * W) * (H * net false z (mass (omitted T))) := by
  obtain ⟨hp,hu⟩ := h.model hs ht hb
  have hr := omitted_ok (mem_filter.mp ht).2 z
  have hv : 0≤net false z (mass (omitted T)) :=
    (narrow_model hz hr).1.trans (net_model hz hr).1
  have h₁ := (mul_le_mul_of_nonneg_left hm hp).trans (mul_le_mul_of_nonneg_right hu hw)
  exact (mul_le_mul_of_nonneg_right h₁ hv).trans_eq (by ring)

theorem total_le (h : Ready X k d) (hb : Band a b) (hs : AP.sizes X H)
    (hY : Y≤Tw.height X) (hp : Sw.Params Y z)
    (hU : U⊆targets X) (hE : 0≤E)
    (hh : Pane.Held X H z k Y (lo X k d a) (hi X b) E) :
    total X H k d z U a b ≤
      (weightBound a b (10/log X)/log X * max 0 ((row Y).mean true z)) * budget false U H z
      + billTotal z E := by
  apply (to_cross hY hp hs hU).trans
  rw [add_comm]
  apply (sub_le_iff_le_add.mp (sum_cross hU hp.pos hE hh)).trans
  apply add_le_add_right
  rw [budget,mul_sum]
  exact sum_le_sum fun T ht => center_le h hb hs (hU ht) hp.pos (le_max_left ..) (le_max_right ..)

def fee (X H k d z : ℕ) (U : Finset ℕ) (a b : ℝ) :=
  total X H k d z U a b * log (3*X:ℕ)/2

theorem fee_split (h : Ready X k d) (ha : 1/3≤a) (hc : a≤c) :
    fee X H k d z U a b≤fee X H k d z U a c+fee X H k d z U c b := by
  unfold fee
  rw [←add_div,←add_mul]
  have hv := h.big
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (total_split h ha hc)
      (log_nonneg (Nat.one_le_cast.mpr (by omega)))) (by norm_num)

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnMean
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

variable {Y : ι → ℕ} {g : ι → ℝ}

theorem Below.var_mul (h : Below s f a) (hg : Tendsto g s.l (𝓝 b)) (hp : ∀ᶠ i in s.l,0≤g i) :
    Below s (fun i => f i * g i) (a*b) := by
  rw [show a*b=(a+0)*b by ring]
  refine approach (h:=fun t => (a+t)*b) (by fun_prop) ?_
  intro r hr
  apply (limit (hg.const_mul (a+r))).le
  filter_upwards [hp,h (a+r) (by linarith)] with i hi hl using mul_le_mul_of_nonneg_right hl.le hi

theorem row_mean (hz : Tendsto Z s.l atTop) (hz' : Count s Z 0)
    (hy : Count s Y c) (hc : 0<c) :
    Below s (fun i => max 0 ((row (Y i)).mean true (Z i)) / normal (s.X i) (Z i))
      (2/c) := by
  have hk : Count s (fun i => (row (Y i)).stop) (1/3*c) :=
    tier_rate hy hc (by norm_num : (0:ℝ)<1/3)
  have hx : 0<1/3*c := by positivity
  let w := fun r : ℝ => (factor true 3+r)*(1/(expC*(1/3*c)))
  have he := expC_pos
  rw [show 2/c=w 0 by
    rw [←amount_two (by norm_num : (1:ℝ)<3) le_rfl]
    simp only [w,amount,sgt]
    field_simp
    <;> ring]
  apply approach (h:=w) (by unfold w;fun_prop)
  intro ε hε
  have h₁ := limit ((product_limit hz hz' hk hx).const_mul (factor true 3+ε))
  have ht : valid true 3 := by norm_num [valid]
  have h₂ : Below s (fun i => (row (Y i)).mean true (Z i)/normal (s.X i) (Z i)) (w ε) := by
    refine h₁.le ?_
    filter_upwards [s.high,hz.eventually_ge_atTop 2,(diverge hk hx).eventually_ge_atTop 2,
      (diverge hy hc).eventually (joint_mean ht hε)] with i hi hz₁ hk₁ hD
    rw [←mul_div_assoc]
    have h₃ := hD _ _ hz₁ hk₁ (le_refl _)
    simp only [sgt,one_mul] at h₃
    exact div_le_div_of_nonneg_right h₃ (normal_pos hi hz₁).le
  intro v hv
  have hn : 0<v := lt_trans (by
    have hm := amount_two (by norm_num : (1:ℝ)<3) le_rfl
    simp only [amount,sgt,one_mul,div_eq_iff he.ne'] at hm
    have hf : 0<factor true 3 := by linarith only [hm,he]
    unfold w
    positivity) hv
  filter_upwards [h₂ v hv,s.high,hz.eventually_ge_atTop 2] with i hi hi' hi''
  rw [div_lt_iff₀ (normal_pos hi' hi''),max_lt_iff]
  exact ⟨mul_pos hn (normal_pos hi' hi''),(div_lt_iff₀ (normal_pos hi' hi'')).mp hi⟩


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnSetup
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun
open ChenMoving.Tw.Local ChenMoving.Tw.Local.Pack
variable {ι : Type*} {s : Scale ι} {X Z H : ι → ℕ} {U : ι → Finset ℕ} 
    {f : ι → ℝ} {a b c : ℝ} {u : Bool}
variable (h : Setting s X H Z U)
namespace Setting
include h
open Turn

theorem turn_ready :
    ∀ᶠ i in s.l,Turn.Ready (X i) (endpoint s left i) (endpoint s edge i) := by
  have hk := size s left_pos.le
  have hd := size s (a:=edge) (by norm_num [edge,left])
  have hr := (s.rpower (1/3)).div (s.fixed (show (0:ℝ)<2 by norm_num))
  filter_upwards [s.logs.eventually_ge_atTop 1000,h.system.n.pos,(s.c 2).le hk left_pos,
    hk.le hd (by norm_num [edge,left]),hk.rate.lt hr (by norm_num [left])]
    with i hi hp h₂ hl hu
  rw [h.system.base i] at hi hu
  refine ⟨hp,hi,h₂,hl,?_,?_,hu.le⟩ <;> unfold endpoint <;>
    rw [h.system.base i] <;> exact Nat.le_ceil _

theorem turn_params {Y : ι → ℕ} (hy : Count s Y c) (hc : 0<c) :
    ∀ᶠ i in s.l,Sw.Params (Y i) (Z i) := by
  have hv := (h.system.presieve.inc le_rfl).pow 300
  have hg := hy.rate.grow hc
  filter_upwards [h.system.range,(s.c 2).le hy hc,
    (Real.tendsto_log_atTop.comp hg).eventually_ge_atTop 1000000,
    hv.le hy (by simpa using hc)] with i hi hd hl hk
  apply Sw.parameters hi.1 hd hl
  have he := Real.log_le_log (by positivity : (0:ℝ)<(((Z i+1:ℕ)^300:ℕ):ℝ))
    (Nat.cast_le.mpr hk)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  linarith only [he]

theorem log_three_rate : Rate s (fun i => log (3*X i:ℕ)) 0 := by
  have hr := (s.c 3).mul h.system.n
  exact hr.rate.log_base (by
    filter_upwards [h.system.n.pos] with i hi
    exact_mod_cast (show 2≤3*X i by omega))

theorem log_three_ratio : Tendsto (fun i => log (3*X i:ℕ)/log (X i)) s.l (𝓝 1) := by
  have hr := ((s.c 3).mul h.system.n).rate.adjust (zero_add _)
  apply hr.lim.congr'
  exact Eventually.of_forall fun i => by dsimp only;rw [h.system.base i]

theorem turn_limit (hb : Band a b) :
    Tendsto (fun i => weightBound a b (10/log (X i)) * (log (3*X i:ℕ)/log (X i))/2) s.l
      (𝓝 ((b-a)*price a b 0/2)) := by
  have hl : Tendsto (fun i => log (X i)) s.l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.system.grow)
  have hw := ((hb.cont.tendsto.comp (hl.const_div_atTop 10)).mul h.log_three_ratio).div_const 2
  simpa only [Function.comp_def,mul_one,show weightBound a b 0=(b-a)*price a b 0 by simp [weightBound]]
    using hw

end Setting

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnTax
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}

def tax {ι : Type*} (s : Scale ι) (X H Z : ι → ℕ) (U : ι → Finset ℕ) (a b : ℝ) (i : ι) :=
  fee (X i) (H i) (endpoint s left i) (endpoint s edge i) (Z i) (U i) a b /
    stake s Z H U false i

theorem cost_clean {B N A W L R C v : ℝ} (hB : 0<B) (hN : 0<N) (hL : 0≤L)
    (h : v≤(A/R * W)*B + C) :
    v * L / 2 / (B*N) ≤ W/N * (A * (L/R) / 2) + C * L / 2 / (B*N) := by
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h hL) (by norm_num : (0:ℝ)≤2)) (mul_pos hB hN).le)
  apply le_of_eq
  simp only [add_mul,add_div]
  congr 1
  rw [div_eq_mul_inv _ (B*N),mul_inv]
  field_simp
  <;> ring

theorem tax_raw {ι : Type*} {s : Scale ι} {X H Z : ι → ℕ} {U : ι → Finset ℕ} {i : ι}
    (h : Ready (X i) (endpoint s left i) (endpoint s edge i)) (hb : Band a b)
    (hs : AP.sizes (X i) (H i)) (hY : Y≤Tw.height (X i)) (hp : Sw.Params Y (Z i))
    (hU : U i⊆targets (X i)) (hE : 0≤E)
    (hh : Pane.Held (X i) (H i) (Z i) (endpoint s left i) Y
      (lo (X i) (endpoint s left i) (endpoint s edge i) a) (hi (X i) b) E)
    (hB : 0<budget false (U i) (H i) (Z i)) (hN : 0<normal (s.X i) (Z i)) :
    tax s X H Z U a b i ≤
      max 0 ((row Y).mean true (Z i)) / normal (s.X i) (Z i) *
        (weightBound a b (10/log (X i)) * (log (3*X i:ℕ)/log (X i))/2) +
      billTotal (Z i) E * log (3*X i:ℕ) / 2 / stake s Z H U false i := by
  have hx := h.big
  exact cost_clean hB hN (log_nonneg (Nat.one_le_cast.mpr (by omega)))
    (total_le h hb hs hY hp hU hE hh)

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnBelow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun
open ChenMoving.Tw.Local ChenMoving.Tw.Local.Pack
variable {ι : Type*} {s : Scale ι} {X Z H : ι → ℕ} {U : ι → Finset ℕ} 
    {f : ι → ℝ} {a b c : ℝ} {u : Bool}
variable (h : Setting s X H Z U)
namespace Setting
include h
open Turn

theorem tax_split (ha : 1/3≤a) (hc : a≤c) :
    ∀ᶠ i in s.l,tax s X H Z U a b i≤tax s X H Z U a c i+tax s X H Z U c b i := by
  filter_upwards [h.turn_ready,(h.stake_rate false).pos] with i hi hp
  unfold tax
  rw [←add_div]
  exact div_le_div_of_nonneg_right (fee_split hi ha hc) hp.le

theorem tax_zero {e : ℝ} (he : 0<e) :
    Below s (fun i => billTotal (Z i) (H i*(X i:ℝ)^(1-e)) *
      log (3*X i:ℕ) / 2 / stake s Z H U false i) 0 :=
  limit (vanish ((((h.bill_rate (h.factor_rate e)).mul h.log_three_rate).div
    (s.fixed (by norm_num : (0:ℝ)<2))).div (h.stake_rate false)) (by linarith))

theorem tax_bound (hb : Band a b) :
    Below s (tax s X H Z U a b) ((b-a)*(price a b 0/depth a b)) := by
  obtain ⟨hf,hf₁,hf₂⟩ := depth_ok hb.low hb.high hb.le
  obtain ⟨hg,hg'⟩ := balance_ok hb.low hb.high hb.le
  obtain ⟨e,he,he'⟩ := Pane.uniform hf.le hf₁ hg hf₂ hg'
  have hy := Pack.power h.system.n hf.le
  have hv := (row_mean h.zbig h.system.presieve hy hf).var_mul (h.turn_limit hb) (by
    filter_upwards [h.turn_ready,h.log_three_rate.pos] with i hi hp
    have hl : 0<log (X i) := by linarith only [hi.size]
    have hu := hb.nonneg (δ:=10/log (X i)) (by positivity)
      ((div_le_iff₀ hl).mpr (by linarith only [hi.size]))
    exact div_nonneg (mul_nonneg hu (div_nonneg hp.le hl.le)) (by norm_num))
  rw [show (b-a)*(price a b 0/depth a b)=2/depth a b * ((b-a)*price a b 0/2)+0 by ring]
  refine (hv.add (h.tax_zero he)).le ?_
  filter_upwards [h.turn_ready,h.system.range,h.sub,hy.le h.system.divisor hf₁,
    h.turn_params hy hf,h.system.grow.eventually he',h.low he,(h.factor_rate e).pos,
    (h.budgets false).pos,h.normal_rate.pos] with i hi hr hu hl hp hr' he' hv' hB hN
  exact tax_raw hi hb hr.2 hl hp hu hv'.le
    (hr' _ _ _ _ _ hr.2 hr.1 he' (hi.range hb.low b) hi.pow.1 hi.pow.2) hB hN

end Setting

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnContinuous
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
variable {l r A B C D E L T x y z t a b c δ : ℝ}

theorem prod_core {x : ℝ × ℝ} (ha : 0<a) (hl : 0<l) (he : l≤r) (hr : r<T)
    {a' l' r' T' : ℝ × ℝ → ℝ}
    (ha' : Tendsto a' (𝓝 x) (𝓝 a)) (hl' : Tendsto l' (𝓝 x) (𝓝 l))
    (he' : Tendsto r' (𝓝 x) (𝓝 r)) (hr' : Tendsto T' (𝓝 x) (𝓝 T)) :
    Tendsto (fun t => core (a' t) (T' t) (l' t) (r' t)) (𝓝 x) (𝓝 (core a T l r)) := by
  have hp := hl.trans_le he
  have ht := hp.trans hr
  have h₁ := (he'.div hl' hl.ne').log (div_pos hp hl).ne'
  have h₂ := ((hr'.sub hl').div (hr'.sub he') (sub_pos.mpr hr).ne').log
    (div_pos (sub_pos.mpr (he.trans_lt hr)) (sub_pos.mpr hr)).ne'
  exact (h₁.add h₂).div (ha'.mul hr') (mul_pos ha ht).ne'

def slope (a b : ℝ) := price a b 0/depth a b

theorem slope_cont (hx : x∈Set.Icc (1/3) finish) :
    ContinuousAt (fun p : ℝ × ℝ => slope p.1 p.2) (x,x) := by
  have hh : Band x x := ⟨hx.1,hx.2,le_rfl,by norm_num⟩
  obtain ⟨hp,hq,hl,he,hr⟩ := hh.width le_rfl (by norm_num)
  have hc : ContinuousAt (fun p : ℝ × ℝ => price p.1 p.2 0) (x,x) := by
    apply prod_core (a':=fun p => p.1-0) (l':=fun p => lower p.2 0)
      (r':=fun p => upper p.1 p.2 0) (T':=fun p => inside p.2 0) hp hl he hr
    all_goals
      apply ContinuousAt.tendsto
      try unfold lower
      try unfold upper
      try unfold inside
      fun_prop
  exact hc.div (show ContinuousAt (fun p : ℝ × ℝ => depth p.1 p.2) (x,x) by
    unfold depth balance
    fun_prop) (depth_ok hx.1 hx.2 le_rfl).1.ne'

theorem slope_open {J : ℝ → ℝ} (hx : x∈Set.Icc (1/3) finish) (hj : ContinuousAt J x)
    (h : slope x x < J x) :
    ∃ V : Set ℝ, IsOpen V ∧ x∈V ∧
      ∀ a∈V,∀ b∈V,∀ t∈V,b-a≤1/20 ∧ slope a b<J t := by
  obtain ⟨v,hv,hv'⟩ := exists_between h
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.2-p.1) (x,x) := by fun_prop
  have hm : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,x), p.2-p.1<1/20 ∧ slope p.1 p.2<v :=
    (hc.eventually (gt_mem_nhds (show x-x<1/20 by norm_num))).and
      ((slope_cont hx).eventually (gt_mem_nhds hv))
  obtain ⟨A,hA,B,hB,hp⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨V,hV,hVo,hVx⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hA hB) (hj.eventually (lt_mem_nhds hv')))
  refine ⟨V,hVo,hVx,?_⟩
  intro a ha b hb t ht
  have hz : b-a<1/20 ∧ slope a b<v := hp (show (a,b)∈A ×ˢ B from ⟨(hV ha).1.1,(hV hb).1.2⟩)
  exact ⟨hz.1.le,hz.2.trans (hV ht).2⟩

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnCurve
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
variable {l r A B C D E L T x y z t a b c δ : ℝ}

structure Curve (A B : ℝ) (G J : ℝ → ℝ) : Prop where
  low : 1/3≤A
  high : B≤finish
  order : A≤B
  deriv : ∀ t,HasDerivAt G (J t) t
  cont : Continuous J
  major : ∀ t∈Set.Icc A B,slope t t<J t

variable {G J : ℝ → ℝ}

theorem Curve.local_le (h : Curve A B G J) {V : Set ℝ}
    (hv : ∀ a∈V,∀ b∈V,∀ t∈V,b-a≤1/20 ∧ slope a b<J t)
    (ha : A≤a) (hb : b≤B) (he : a≤b) (hi : Set.Icc a b ⊆ V) :
    Band a b ∧ (b-a)*slope a b ≤ G b-G a := by
  have h₁ := hi (Set.left_mem_Icc.mpr he)
  have h₂ := hi (Set.right_mem_Icc.mpr he)
  refine ⟨⟨h.low.trans ha,hb.trans h.high,he,(hv a h₁ b h₂ a h₁).1⟩,?_⟩
  rcases he.eq_or_lt with he|he
  · simp [he]
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope G J he
    (fun x _ => (h.deriv x).continuousAt.continuousWithinAt) (fun x _ => h.deriv x)
  have hm := (hv a h₁ b h₂ t (hi (Set.Ioo_subset_Icc_self ht))).2
  rw [ht'] at hm
  exact ((lt_div_iff₀' (sub_pos.mpr he)).mp hm).le

theorem Curve.partition (h : Curve A B G J) :
    ∃ t : ℕ → ℝ,t 0=A ∧ (∃ m,t m=B) ∧
      ∀ n,Band (t n) (t (n+1)) ∧
        (t (n+1)-t n)*slope (t n) (t (n+1)) ≤ G (t (n+1))-G (t n) := by
  choose V hVo hx hv using fun x : Set.Icc A B =>
    slope_open (x:=(x:ℝ)) ⟨h.low.trans x.2.1,x.2.2.trans h.high⟩
      (h.cont.continuousAt) (h.major _ x.2)
  let c := fun x => (Subtype.val : Set.Icc A B → ℝ) ⁻¹' V x
  have hc (x) : IsOpen (c x) := (hVo x).preimage continuous_subtype_val
  obtain ⟨t,ht,hm,⟨m,hm'⟩,hu⟩ := exists_monotone_Icc_subset_open_cover_Icc h.order hc
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  refine ⟨fun n => t n,ht,⟨m,hm' m le_rfl⟩,?_⟩
  intro n
  obtain ⟨i,hi⟩ := hu n
  apply h.local_le (hv i) (t n).2.1 (t (n+1)).2.2 (hm (Nat.le_succ n))
  intro y hy
  let z : Set.Icc A B := ⟨y,(t n).2.1.trans hy.1,hy.2.trans (t (n+1)).2.2⟩
  exact hi (show z∈Set.Icc (t n) (t (n+1)) from ⟨hy.1,hy.2⟩)

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnJoin
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun
open ChenMoving.Tw.Local ChenMoving.Tw.Local.Pack
variable {ι : Type*} {s : Scale ι} {X Z H : ι → ℕ} {U : ι → Finset ℕ} 
    {f : ι → ℝ} {a b c : ℝ} {u : Bool}
variable (h : Setting s X H Z U)
namespace Setting
include h
open Turn

theorem tax_join {x y : ℝ} (ha : 1/3≤a) (hc : a≤c)
    (h₁ : Below s (tax s X H Z U a c) x) (h₂ : Below s (tax s X H Z U c b) y) :
    Below s (tax s X H Z U a b) (x+y) :=
  (h₁.add h₂).le (h.tax_split ha hc)

theorem tax_curve {G J : ℝ → ℝ} (hc : Curve a b G J) :
    Below s (tax s X H Z U a b) (G b-G a) := by
  obtain ⟨t,ht,⟨m,hm⟩,hu⟩ := hc.partition
  have H₁ (n : ℕ) : a≤t n := by
    induction n with
    | zero => exact ht.ge
    | succ n ih => exact ih.trans (hu n).1.le
  rw [←hm]
  clear hm
  induction m with
  | zero =>
    rw [ht]
    have h₀ : Band a a := ⟨hc.low,hc.order.trans hc.high,le_rfl,by norm_num⟩
    simpa only [sub_self,zero_mul] using h.tax_bound h₀
  | succ m ih =>
    have hh := h.tax_join hc.low (H₁ m) ih ((h.tax_bound (hu m).1).relax (hu m).2)
    rwa [show G (t m)-G a+(G (t (m+1))-G (t m))=G (t (m+1))-G a by ring] at hh

end Setting

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnRay
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
variable {l r A B C D E L T x y z t a b c δ : ℝ}

structure Ray where
  a : ℤ
  b : ℤ

namespace Ray

def ev (R : Ray) (x : ℝ) := R.a + R.b*(2*x-1)
def push (R : Ray) (p : Jet) := lin R.a R.b p

theorem push_val (R : Ray) (p : Jet) (x : ℝ) :
    Jet.val (R.push p) x = R.ev x * Jet.val p x := by
  rw [push,Jet.val,raw_lin,ev,Jet.val,mul_div_assoc]

def atom (n : ℤ) : Jet := [n*Jet.scale]

theorem atom_val (n : ℤ) (x : ℝ) : Jet.val (atom n) x = n := by
  simp only [atom,Jet.val,raw,zero_mul,add_zero,Int.cast_mul]
  exact mul_div_cancel_right₀ _ positive.ne'

theorem plus_val (p q : Jet) (x : ℝ) : Jet.val (plus p q) x=Jet.val p x+Jet.val q x := by
  simp only [Jet.val,raw_plus,add_div]

theorem sub_val (p q : Jet) (x : ℝ) : Jet.val (sub p q) x=Jet.val p x-Jet.val q x := by
  simp only [Jet.val,raw_sub,sub_div]

def flow (R : Ray) (x : ℝ) := 2*R.b/R.ev x

theorem log_deriv {R : Ray} (h : 0<R.ev x) :
    HasDerivAt (fun y => log (R.ev y)) (R.flow x) x := by
  have hd := ((((hasDerivAt_id' x).const_mul 2).sub_const 1).const_mul
    (R.b:ℝ)).const_add (R.a:ℝ)
  convert hd.log h.ne' using 1
  · rfl
  unfold flow ev
  ring

end Ray

structure Chart where
  u : Ray
  v : Ray
  l : Ray
  r : Ray
  z : Ray
  w : Ray
  f : Ray

namespace Chart
variable {C : Chart} {p q : Jet}

def density (C : Chart) (t : ℝ) :=
  log (C.u.ev t)+log (C.v.ev t)-log (C.l.ev t)-log (C.r.ev t)

def velocity (C : Chart) (t : ℝ) :=
  C.u.flow t+C.v.flow t-C.l.flow t-C.r.flow t

def Pos (C : Chart) (t : ℝ) :=
  0<C.u.ev t ∧ 0<C.v.ev t ∧ 0<C.l.ev t ∧ 0<C.r.ev t

theorem deriv (h : C.Pos t) : HasDerivAt C.density (C.velocity t) t :=
  (((Ray.log_deriv h.1).add (Ray.log_deriv h.2.1)).sub (Ray.log_deriv h.2.2.1)).sub
    (Ray.log_deriv h.2.2.2)
end Chart

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnCert
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
namespace Chart
open Ray
variable {C : Chart} {p q : Jet} {n : ℤ} {x A B t : ℝ}

def num (C : Chart) :=
  sub (sub (plus
    (C.v.push (C.l.push (C.r.push (atom C.u.b))))
    (C.u.push (C.l.push (C.r.push (atom C.v.b)))))
    (C.u.push (C.v.push (C.r.push (atom C.l.b)))))
    (C.u.push (C.v.push (C.l.push (atom C.r.b))))

def LogTest (C : Chart) (p : Jet) :=
  0≤floorVal (sub (C.u.push (C.v.push (C.l.push (C.r.push (der p))))) C.num)

theorem LogTest.bound (h : LogTest C p) (hx : x∈Set.Icc (0:ℝ) 1) (hp : C.Pos x) :
    C.velocity x ≤ grad p x := by
  have hm := Jet.test h hx
  simp only [num,push_val,atom_val,plus_val,sub_val] at hm
  obtain ⟨hu,hv,hl,hr⟩ := hp
  unfold velocity flow grad
  field_simp
  linarith only [hm]

def OuterTest (C : Chart) (p q : Jet) :=
  0<floorVal (sub (C.z.push (C.w.push (C.f.push (der q))))
    (times (4*9000000^2*C.z.b) p))

theorem OuterTest.bound (h : OuterTest C p q) (hx : x∈Set.Icc (0:ℝ) 1) :
    4*9000000^2*C.z.b * Jet.val p x <
      C.z.ev x * C.w.ev x * C.f.ev x * Jet.val (der q) x := by
  have hm := Jet.less h hx
  simp only [push_val] at hm
  rw [Jet.val,raw_times,mul_div_assoc] at hm
  push_cast at hm
  unfold Jet.val at hm ⊢
  linarith only [hm]

theorem log_compare (h : LogTest C p) (h₀ : C.density 0≤Jet.val p 0)
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1,C.Pos x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,C.density x ≤ Jet.val p x :=
  Jet.compare (u:=C.velocity) (v:=grad p) h₀ (fun x hx => deriv (hp x hx))
    (fun x _ => deriv_val p x) (fun x hx => h.bound hx (hp x hx))

end Chart
end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnMatch
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
namespace Chart
open Ray
variable {C : Chart} {p q : Jet} {n : ℤ} {x A B t : ℝ}

def start (x : ℝ) := max left (1-2*x)
def stop (x : ℝ) := min x (1-x-edge)
def integrand (x : ℝ) := logs (1-x) (start x) (stop x)
def within (A B t : ℝ) := A+(B-A)*t

theorem mass (x : ℝ) :
    slope x x = integrand x/(x*(1-x))/depth x x := by
  simp [slope,price,core,inside,integrand,start,stop,lower,upper]

structure Matched (C : Chart) (A B : ℝ) : Prop where
  low : 1/3≤A
  high : B≤finish
  ord : A<B
  gap : (C.z.b:ℝ)=9000000*(B-A)
  spec : ∀ t∈Set.Icc (0:ℝ) 1, let x := within A B t
    C.u.ev t=18000000*stop x ∧ C.v.ev t=18000000*(1-x-start x) ∧
    C.l.ev t=18000000*start x ∧ C.r.ev t=18000000*(1-x-stop x) ∧
    C.z.ev t=18000000*x ∧ C.w.ev t=18000000*(1-x) ∧ C.f.ev t=18000000*depth x x

theorem Matched.bounds (h : Matched C A B) (ht : t∈Set.Icc (0:ℝ) 1) :
    1/3≤within A B t ∧ within A B t≤finish := by
  have h₁ := sub_pos.mpr h.ord
  unfold within
  exact ⟨h.low.trans (le_add_of_nonneg_right (mul_nonneg h₁.le ht.1)),
    le_trans (by linarith only [mul_le_of_le_one_right h₁.le ht.2] : A+(B-A)*t≤B) h.high⟩

theorem Matched.log_info (h : Matched C A B) (ht : t∈Set.Icc (0:ℝ) 1) :
    C.Pos t ∧ C.density t=integrand (within A B t) := by
  have hx := h.bounds ht
  have hb : Band (within A B t) (within A B t) := ⟨hx.1,hx.2,le_rfl,by norm_num⟩
  obtain ⟨_,_,hl,hc,hr⟩ := hb.width le_rfl (by norm_num)
  simp only [lower,upper,inside,sub_zero,add_zero] at hl hc hr
  let x := within A B t
  have h₁ : 0< start x := hl
  have h₂ : 0< stop x := hl.trans_le hc
  have h₃ : 0<1-x-start x := sub_pos.mpr (hc.trans_lt hr)
  have h₄ : 0<1-x-stop x := sub_pos.mpr hr
  obtain ⟨hu,hv,hL,hR,_⟩ := h.spec t ht
  unfold Pos density
  rw [hu,hv,hL,hR]
  change (0<18000000*stop x ∧ 0<18000000*(1-x-start x) ∧ 0<18000000*start x ∧
      0<18000000*(1-x-stop x)) ∧ _ = logs (1-x) (start x) (stop x)
  constructor
  · exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  rw [logs,log_div h₂.ne' h₁.ne',log_div h₃.ne' h₄.ne',
    log_mul (by norm_num) h₂.ne',log_mul (by norm_num) h₃.ne',
    log_mul (by norm_num) h₁.ne',log_mul (by norm_num) h₄.ne']
  ring

end Chart
end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnMajor
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
namespace Chart
open Ray
variable {C : Chart} {p q : Jet} {n : ℤ} {x A B t : ℝ}

theorem Matched.bound (h : Matched C A B) (hl : C.LogTest p) (ho : C.OuterTest p q)
    (ha : integrand A≤Jet.val p 0) (ht : t∈Set.Icc (0:ℝ) 1) :
    slope (within A B t) (within A B t) < grad q t/(B-A) := by
  have h₀ := (h.log_info (t:=0) (by simp)).2
  rw [show within A B 0=A by simp [within]] at h₀
  have hp := log_compare hl (h₀.le.trans ha) (fun _ he => (h.log_info he).1) t ht
  rw [(h.log_info ht).2] at hp
  have hq := ho.bound ht
  obtain ⟨_,_,_,_,hz,hw,hf⟩ := h.spec t ht
  rw [h.gap,hz,hw,hf] at hq
  have hx := h.bounds ht
  have hx₁ : 0<within A B t := lt_of_lt_of_le (by norm_num) hx.1
  have hx₂ : 0<1-within A B t := by linarith only [hx.2,edge_bounds.2.2.2]
  have hx₃ := (depth_ok hx.1 hx.2 le_rfl).1
  have hx₄ := sub_pos.mpr h.ord
  rw [mass,grad]
  rw [div_lt_div_iff₀ hx₃ hx₄,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos hx₁ hx₂)]
  linarith only [hq,mul_le_mul_of_nonneg_right hp hx₄.le]

def primitive (A B : ℝ) (q : Jet) (x : ℝ) := Jet.val q ((x-A)/(B-A))
def gradient (A B : ℝ) (q : Jet) (x : ℝ) := grad q ((x-A)/(B-A))/(B-A)

theorem Matched.curve (h : Matched C A B) (hl : C.LogTest p) (ho : C.OuterTest p q)
    (ha : integrand A≤Jet.val p 0) :
    Curve A B (primitive A B q) (gradient A B q) := by
  refine ⟨h.low,h.high,h.ord.le,?_,?_,?_⟩
  · intro x
    have hd := ((hasDerivAt_id' x).sub_const A).div_const (B-A)
    have hh := (deriv_val q _).comp x hd
    rw [mul_one_div] at hh
    exact hh
  · exact ((grad_cont q).comp ((continuous_id'.sub continuous_const).div_const _)).div_const _
  intro x hx
  have h₁ := sub_pos.mpr h.ord
  have h₂ : (x-A)/(B-A)∈Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) h₁.le,(div_le_one h₁).mpr (by linarith only [hx.2])⟩
  have hh := h.bound hl ho ha h₂
  rwa [show within A B ((x-A)/(B-A))=x by
    rw [within,mul_div_cancel₀ _ h₁.ne',add_sub_cancel]] at hh

end Chart
end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnPart
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
namespace Chart
open Ray
variable {C : Chart} {p q : Jet} {n : ℤ} {x A B t : ℝ}

theorem Matched.next (h : Matched C A B) (hl : C.LogTest p) (ha : integrand A≤Jet.val p 0) :
    integrand B ≤ Jet.val p 1 := by
  have h₀ := (h.log_info (t:=0) (by simp)).2
  have h₁ := (h.log_info (t:=1) (by simp)).2
  rw [show within A B 0=A by simp [within]] at h₀
  rw [show within A B 1=B by simp [within]] at h₁
  exact h₁.ge.trans (log_compare hl (h₀.le.trans ha) (fun _ he => (h.log_info he).1) 1 (by simp))

def DeltaTest (q : Jet) (n : ℤ) :=
  (read 1 q-read (-1) q)*1000000 ≤ n*Jet.scale

theorem DeltaTest.limit (h : DeltaTest q n) (h₁ : A<B) :
    primitive A B q B-primitive A B q A ≤ (n:ℝ)/1000000 := by
  unfold primitive
  rw [div_self (sub_pos.mpr h₁).ne',sub_self,zero_div,at_zero,at_one,←sub_div]
  exact (div_le_div_iff₀ Jet.positive (by norm_num)).mpr (by exact_mod_cast h)

structure Cert (C : Chart) (A B : ℝ) (p q : Jet) (n : ℤ) : Prop where
  spec : Matched C A B
  logtest : C.LogTest p
  outer : C.OuterTest p q
  delta : DeltaTest q n

theorem integrand_first : integrand (1/3) = 0 := by
  norm_num [integrand,logs,start,stop,edge,left,min_def,max_def]

end Chart
open Mellin
theorem part {ι : Type*} {s : Scale ι} {X H Z : ι → ℕ} {U : ι → Finset ℕ}
    (h : Setting s X H Z U) {C : Chart} {p q : Jet} {n : ℤ} {A B : ℝ}
    (hc : C.Cert A B p q n) (hl : Chart.integrand A≤Jet.val p 0) :
    Below s (tax s X H Z U A B) ((n:ℝ)/1000000) ∧ Chart.integrand B≤Jet.val p 1 :=
  ⟨(h.tax_curve (hc.spec.curve hc.logtest hc.outer hl)).relax (hc.delta.limit hc.spec.ord),
    hc.spec.next hc.logtest hl⟩

namespace Chart

end Chart
end Turn

end ChenMoving.Bound
end
end
