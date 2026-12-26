import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup053
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup052

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetCheck
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet

set_option maxRecDepth 4096 in
theorem cert_l15 : Over 7 l15 hiF3 ∧ val l15 1<bottom :=
  ⟨higher (by decide +kernel),good_low (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_l14 : Over 5 l14 two ∧ val l14 1< val l15 0 :=
  ⟨higher (by decide +kernel),link (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_l13 : Over 3 l13 two ∧ val l13 1< val l14 0 :=
  ⟨higher (by decide +kernel),link (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u15 : Under 7 u15 lof3 ∧ top<val u15 1 :=
  ⟨under (by decide +kernel),good_high (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u14 : Under 5 u14 lof2 ∧ val u15 0<val u14 1 :=
  ⟨under (by decide +kernel),reverse (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u1c : val u14 0 < val u1c 1 := reverse (by decide +kernel)
set_option maxRecDepth 4096 in
theorem flat_u1c (x : ℝ) : val u1c x = val u1c 1 := by simp [val,u1c,raw]

set_option maxRecDepth 4096 in
theorem cert_l25 : Over 8 l25 u14 ∧ val l25 1<bottom :=
  ⟨higher (by decide +kernel),good_low (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_l24 : Over 6 l24 u1c ∧ val l24 1< val l25 0 :=
  ⟨higher (by decide +kernel),link (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_l23 : Over 4 l23 u1c ∧ val l23 1< val l24 0 :=
  ⟨higher (by decide +kernel),link (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u25 : Under 8 u25 l14 ∧ top<val u25 1 :=
  ⟨under (by decide +kernel),good_high (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u24 : Under 6 u24 l13 ∧ val u25 0<val u24 1 :=
  ⟨under (by decide +kernel),reverse (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u2c : val u24 0 < val u2c 1 := reverse (by decide +kernel)
set_option maxRecDepth 4096 in
theorem flat_u2c (x : ℝ) : val u2c x = val u2c 1 := by simp [val,u2c,raw]

set_option maxRecDepth 4096 in
theorem cert_u35 : Under 8 u35 l24 ∧ top<val u35 1 :=
  ⟨under (by decide +kernel),good_high (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u34 : Under 6 u34 l23 ∧ val u35 0<val u34 1 :=
  ⟨under (by decide +kernel),reverse (by decide +kernel)⟩

set_option maxRecDepth 4096 in
theorem cert_u3c : val u34 0 < val u3c 1 := reverse (by decide +kernel)
set_option maxRecDepth 4096 in
theorem flat_u3c (x : ℝ) : val u3c x = val u3c 1 := by simp [val,u3c,raw]

end Jet

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetPrice
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet

def hom (z : ℤ) : Jet → ℤ
  | [] => 0
  | a::p => a*100^(p.length+1) + z*hom z p

theorem raw_hom (z : ℤ) (p : Jet) :
    raw p (z/100) * 100^p.length = (hom z p:ℝ) := by
  induction p with
  | nil => simp [raw,hom]
  | cons a p ih =>
    rw [List.length_cons,raw,hom]
    push_cast
    rw [← ih,pow_succ]
    ring

theorem val_hom (z : ℤ) (p : Jet) :
    val p (z/200) = (hom (z-100) p:ℝ) / (100^p.length * scale) := by
  rw [←raw_hom,val]
  push_cast
  rw [show (2:ℝ)*(z/200)-1=(z-100)/100 by ring]
  have hs := positive
  field_simp

def Price (n : ℤ) (p q : Jet) :=
  0 < floorVal (sub (times 909 (lin (2*n) 1 (lin (11-2*n) (-1) (der q)))) (times 10000 p))

def Diff (q : Jet) (x y k : ℤ) :=
  (hom (y-100) q - hom (x-100) q)*1000000 < k*(100^q.length*scale)

abbrev Bill (n : ℤ) (p q : Jet) (x y k : ℤ) := Price n p q ∧ Diff q x y k

theorem Price.strict {n : ℤ} {p q : Jet} (h : Price n p q) {x : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) :
    val p x < 2 * left * fac (2*n) x * (11/2 - fac (2*n) x) * grad q x := by
  have hh := less h hx
  unfold grad val fac left
  unfold val at hh
  rw [raw_times,raw_times,raw_lin,raw_lin] at hh
  push_cast at *
  norm_num [scale] at hh ⊢
  linarith only [hh]

theorem Diff.bound {q : Jet} {x y k : ℤ} (h : Diff q x y k) :
    val q (y/200) - val q (x/200) < k/1000000 := by
  unfold Diff at h
  rw [val_hom,val_hom,←sub_div]
  have hs := positive
  exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by exact_mod_cast h)


set_option maxRecDepth 4096 in
def cost0 : Jet := [96097656760102,89628309634414,-4801516587552,1409969156662,-199042460581,47274407121,-8960035412,2028840168,-430204714,97328549,-21676816,4955394,-1131834,261691,-60684,14168,-3320,781,-184,44,-10,2,-1,0,0]

set_option maxRecDepth 4096 in
theorem bill0 : Bill 2 u1c cost0 132 200 578441 :=
  ⟨by unfold Price; decide +kernel, by unfold Diff; decide +kernel⟩

set_option maxRecDepth 4096 in
def cost1 : Jet := [83191425903589,83653088992073,1394218149867,960461392131,47248503968,20469187948,1618555309,533606055,56027393,15494302,1958893,481932,69139,15720,2462,531,88,18,3,1,0,0,0,0,0]

set_option maxRecDepth 4096 in
theorem bill1 : Bill 3 u1c cost1 0 15 125199 :=
  ⟨by unfold Price; decide +kernel, by unfold Diff; decide +kernel⟩

set_option maxRecDepth 4096 in
def cost2 : Jet := [81278702453618,81729751061030,1362162517683,938378623293,46162174210,19998563778,1581341754,521337473,54739220,15138060,1913854,470852,67550,15359,2405,519,86,18,3,1,0,0,0,0,0]

set_option maxRecDepth 4096 in
theorem bill2 : Bill 3 u2c cost2 15 200 1531454 :=
  ⟨by unfold Price; decide +kernel, by unfold Diff; decide +kernel⟩

set_option maxRecDepth 4096 in
def cost3 : Jet := [96214614835840,108018518081264,15419992908355,4259214087084,864573592751,272225467225,67299852131,20892702844,5752691771,1776863936,517087617,160360109,48125516,15022811,4595491,1443826,447458,141386,44235,14045,4426,1411,447,143,46]

set_option maxRecDepth 4096 in
theorem bill3 : Bill 4 u24 cost3 0 70 650883 :=
  ⟨by unfold Price; decide +kernel, by unfold Diff; decide +kernel⟩

set_option maxRecDepth 4096 in
def cost4 : Jet := [94900204491971,107205617882334,15775685996615,4150165582709,892561194462,265509039463,68877521400,20522080597,5840705119,1755624304,522307743,159052900,48458870,14936332,4618284,1437731,449109,140933,44361,14010,4436,1408,448,143,46]

set_option maxRecDepth 4096 in
theorem bill4 : Bill 4 u34 cost4 70 200 1592346 :=
  ⟨by unfold Price; decide +kernel, by unfold Diff; decide +kernel⟩

end Jet

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundBook
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}

def border : ℝ := 833/2500
def edge : ℝ := 167/50 * left

def Free (m k : ℕ) := ∀ p : ℕ,p.Prime → p ∣ m → k≤p

structure Frame (s : Scale ι) (m k : ι → ℕ) (t x : ℝ) : Prop where
  mark : Count s m t
  stop : Count s k x
  xpos : 0<x
  free : ∀ᶠ i in s.l,Free (m i) (k i)

theorem Frame.down (h : Frame s m k t x) (hl : Count s l y)
    (hy : 0<y) (he : ∀ᶠ i in s.l,l i ≤ k i) : Frame s m l t y :=
  ⟨h.mark,hl,hy,(h.free.and he).mono fun _ hi q hq hd => hi.2.trans (hi.1 q hq hd)⟩

theorem Frame.child (h : Frame s m k t x) (hp : Count s p y) (hy : 0<y)
    (he : ∀ᶠ i in s.l,(p i).Prime ∧ p i<k i) :
    Frame s (fun i => m i*p i) p (t+y) y := by
  refine ⟨h.mark.mul hp,hp,hy,?_⟩
  filter_upwards [h.free,he] with i h₁ h₂ q hq hd
  rcases hq.dvd_mul.mp hd with hm|hp
  · exact h₂.2.le.trans (h₁ _ hq hm)
  exact (Nat.prime_dvd_prime_iff_eq hq h₂.1).mp hp |>.ge

def Fits (s : Scale ι) (m : ι → ℕ) (t y : ℝ) :=
  ∃ v w : ι → ℕ,∃ a b : ℝ,Count s v a ∧ Count s w b ∧
    a≤border ∧ b≤y ∧ t+b≤ mid-y/2 ∧ ∀ᶠ i in s.l,m i=v i*w i

theorem fit_simple (h : Count s m t) (ht : t≤border)
    (hy : 0<y) (he : t≤ mid-y/2) : Fits s m t y :=
  ⟨m,fun _ => 1,t,0,h,s.c 1,ht,hy.le,by simpa using he,Eventually.of_forall fun _ => by simp⟩

theorem fit_cross (h : Count s m t) (ht : t≤border)
    (hp : Count s p y) (he : t+y+y≤ mid-y/2) : Fits s (fun i => m i*p i) (t+y) y :=
  ⟨m,p,t,y,h,hp,ht,le_rfl,he,Eventually.of_forall fun _ => rfl⟩

abbrev Values (ι : Type*) := ι → Bool → ℕ → ℕ → ℕ → ℝ

def line (W : Values ι) (u : Bool) (d : ℕ) (m k : ι → ℕ) :=
  fun i => W i u d (m i) (k i)

structure Book (s : Scale ι) (W : Values ι) : Prop where
  ultra : s.Ultra
  deeper : ∀ {d e : ℕ},d≤e → ∀ᶠ i in s.l,∀ u m k,W i u e m k≤W i u d m k
  widen : ∀ᶠ i in s.l,∀ d m k l,l≤k → W i true d m k≤W i true d m l
  direct : ∀ {m k : ι → ℕ} {t x y r : ℝ} {u : Bool},
    Frame s m k t x → Fits s m t y → 1/100≤y → x≤y → valid u r → t+r*x=mid-y/2 →
    Below s (line W u 0 m k) (sg u * factor u r / (expC*x))
  remove : ∀ {m k l : ι → ℕ} {t x y : ℝ},Frame s m k t x → Count s l y → 0<y →
    (∀ᶠ i in s.l,l i≤k i) → ∀ (u : Bool) (d : ℕ),∀ᶠ i in s.l,
    W i u (d+1) (m i) (k i) ≤ W i u d (m i) (l i) +
      ∑ p∈marks (l i) (k i),W i (!u) d (m i*p) p / ((p:ℝ)-1)

variable {W : Values ι}

theorem Book.lift (h : Book s W) (he : d≤e) (hl : Below s (line W u d m k) a) :
    Below s (line W u e m k) a := hl.le ((h.deeper he).mono fun _ hi => hi _ _ _)

theorem Book.sum (h : Book s W) (hf : Frame s m k t x) (hl : Count s l y) (hy : 0<y)
    (he : ∀ᶠ i in s.l,l i≤k i) {G J : ℝ → ℝ} (hg : Path G J)
    (h₀ : Below s (line W u d m l) (G y))
    (hh : ∀ p : ι → ℕ,∀ v : ℝ,y≤v → v≤x → Count s p v →
      Frame s (fun i => m i*p i) p (t+v) v →
      Strict s (line W (!u) d (fun i => m i*p i) p) (v*J v)) :
    Below s (line W u (d+1) m k) (G x) := by
  have ha := hg.integrate h.ultra hl hf.stop hy hf.xpos he
    (F:=fun i p => W i (!u) d (m i*p) p) (by
      intro p hp v hv hv' hc
      exact hh p v hv hv' hc (hf.child hc (hy.trans_le hv)
        (hp.mono fun _ hi => ⟨(mem_filter.mp hi).2,(mem_Ico.mp (mem_filter.mp hi).1).2⟩)))
  have hb := h₀.add ha
  rw [add_sub_cancel] at hb
  exact hb.le (h.remove hf hl hy he u d)


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundFactors
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux

def amount (u : Bool) (r : ℝ) := sg u * factor u r * r /expC

theorem amp : suzukiLowerSieveAmplitude=2*expC :=
  Taske724d7d203de1af512de02c5_chen_A1_lower_aux_suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract

theorem amount_two (h₁ : 1<r) (h₂ : r≤3) : amount true r=2 := by
  have hr : 0<r := by linarith
  have he := expC_pos
  change 1 * suzukiContinuousUpperFactor r * r/expC = 2
  rw [A2Upper.upperFactor_eq h₁ h₂]
  change 1 * (2*expC/r) * r /expC = 2
  field_simp

theorem amount_small (h₁ : 2≤r) (h₂ : r≤4) : amount false r= -small r := by
  have hr : 0<r := by linarith
  have he := expC_pos
  change -1 * suzukiContinuousLowerFactor r * r/expC = _
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    jr1965Section13HatSourceContract h₁ h₂,suzukiLowerSieveFactorFirstInterval_eq_log h₁ h₂,amp,small]
  field_simp

theorem amount_big (h₁ : 3≤r) (h₂ : r≤5) : amount true r=big r := by
  have hr : 0<r := by linarith
  have he := expC_pos
  change 1 * suzukiContinuousUpperFactor r * r /expC = _
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract
    h₁ h₂,amp,big,part]
  field_simp

theorem amount_more (h₁ : 4≤r) (h₂ : r≤6) : amount false r= -more r := by
  have hr : 0<r := by linarith
  have he := expC_pos
  change -1 * suzukiContinuousLowerFactor r * r /expC = _
  rw [suzukiContinuousLowerFactor_eq_second_source_formula jr1965Section13HatSourceContract
    h₁ h₂,amp]
  unfold more inc part
  field_simp

variable {W : Values ι}

theorem Book.once (h : Book s W) (hf : Frame s m k t x) (hm : Fits s m t y)
    (hy : 1/100≤y) (hx : x≤y) (hr : valid u r) (he : t+r*x=mid-y/2) :
    Below s (line W u d m k) (amount u r/(r*x)) := by
  have hr' : 0<r := by linarith [hr.1]
  have hp := hf.xpos
  have hq := expC_pos
  rw [show amount u r/(r*x)=sg u*factor u r/(expC*x) by unfold amount;field_simp]
  exact h.lift (Nat.zero_le d) (h.direct hf hm hy hx hr he)

theorem Book.quick (h : Book s W) (hf : Frame s m k t y) (hm : Fits s m t y)
    (hy : 1/100≤y) (hr : 1≤r) (hr' : r≤3) (he : t+r*y=mid-y/2) :
    Below s (line W true d m k) (2/(r*y)) := by
  by_cases hl : 3/2≤r
  · rw [←amount_two (by linarith : 1<r) hr']
    exact h.once hf hm hy le_rfl ⟨hl,by simp⟩ he
  let v := r*y/(3/2)
  have hv : 0<v := by
    have h₀ := hf.xpos
    have hp : 0<r := by linarith
    unfold v
    positivity
  have hv' : v≤y := by unfold v;nlinarith only [hf.xpos,not_le.mp hl]
  have hc := cap (size s hv.le) hf.stop hv'
  have hd := hf.down hc hv (Eventually.of_forall fun _ => min_le_right ..)
  have hh := h.once (d:=d) hd hm hy hv' (show valid true (3/2) from ⟨le_rfl,by simp⟩)
    (by unfold v;linarith)
  rw [amount_two (by norm_num) (by norm_num),show 3/2*v=r*y by unfold v;ring] at hh
  exact hh.le (h.widen.mono fun _ hi => hi _ _ _ _ (min_le_right ..))


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundArc
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}

def Result (s : Scale ι) (W : Values ι) (u : Bool) (d : ℕ) (m k : ι → ℕ) (t a : ℝ) :=
  Below s (line W u d m k) (sg u*a/(mid-t))

theorem remaining (h : t≤border) : 3/20< mid-t := by
  norm_num [mid,border] at h ⊢
  linarith

theorem remains (h : t≤border) : 0< mid-t := lt_trans (by norm_num) (remaining h)

theorem Result.ease (h : Result s W u d m k t a) (ht : t≤border) (he : sg u*a≤ sg u*b) :
    Result s W u d m k t b := Below.relax h (div_le_div_of_nonneg_right he (remains ht).le)

theorem Book.seed (h : Book s W) (hf : Frame s m k t x) (ht : t≤border)
    (he : mid-t=11/2*x) (u : Bool) (d : ℕ) :
    Result s W u d m k t (if u then top else bottom) := by
  have hm := fit_simple hf.mark ht hf.xpos (by linarith [hf.xpos])
  have hv : valid u 5 := ⟨by norm_num,by norm_num⟩
  have hh := h.once (d:=d) hf hm (by linarith [remaining ht]) le_rfl hv (by linarith)
  refine hh.relax ?_
  rw [he]
  have hx := hf.xpos
  cases u
  · rw [amount_more (by norm_num) (by norm_num)]
    simp only [sgf,Bool.false_eq_true,↓reduceIte,neg_mul,one_mul]
    field_simp
    linarith only [meets.2]
  · rw [amount_big (by norm_num) (by norm_num)]
    simp only [sgt,↓reduceIte,one_mul]
    field_simp
    linarith only [meets.1]

def arc (u : Bool) (P : Jet) (A a x : ℝ) := sg u * val P (A/x-a)/A
def slopeArc (u : Bool) (P : Jet) (A a x : ℝ) := -sg u * grad P (A/x-a)/x^2

theorem arc_path (u : Bool) (P : Jet) (hA : 0<A) (a : ℝ) :
    Path (arc u P A a) (slopeArc u P A a) := by
  constructor
  · intro x hx
    have hq := ((hasDerivAt_const x A).div (hasDerivAt_id' x) hx.ne').sub_const a
    have hd := (((deriv_val P (A/x-a)).comp x hq).const_mul (sg u)).div_const A
    convert hd using 1
    · rfl
    dsimp only [slopeArc]
    field_simp <;> ring
  · intro x hx
    have hq : ContinuousAt (fun t => A/t-a) x := by fun_prop (disch:=positivity)
    exact (continuousAt_const.mul ((grad_cont P).continuousAt.comp hq)).div
      (continuousAt_id.pow 2) (by change x^2≠0;positivity)

theorem arc_at (u : Bool) (P : Jet) {x : ℝ} (hx : 0<x) (he : A=(a+v)*x) :
    arc u P A a x=sg u*val P v/A := by
  rw [arc,(div_eq_iff hx.ne').mpr he,add_sub_cancel_left]

theorem arc_diff (u : Bool) (P : Jet) {x : ℝ} (hx : 0<x) (he : A=(a+v)*x) :
    x*slopeArc u P A a x= -sg u*grad P v/x := by
  rw [slopeArc,(div_eq_iff hx.ne').mpr he,add_sub_cancel_left]
  field_simp


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundFollow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}

def Here (s : Scale ι) (m k : ι → ℕ) (t x a v : ℝ) :=
  Frame s m k t x ∧ t≤border ∧ v∈Set.Icc (0:ℝ) 1 ∧ mid-t=(a+v)*x

def Begin (s : Scale ι) (W : Values ι) (u : Bool) (d : ℕ)
    (m : ι → ℕ) (t a : ℝ) (P : Jet) :=
  ∀ l : ι → ℕ,∀ y : ℝ,Frame s m l t y → mid-t=(a+1)*y →
    Result s W u d m l t (val P 1)

def Pay (s : Scale ι) (W : Values ι) (u : Bool) (d : ℕ)
    (m p : ι → ℕ) (y z : ℝ) (P : Jet) :=
  Strict s (line W (!u) d (fun i => m i*p i) p) (-sg u*grad P z/y)

theorem Book.follow (h : Book s W) (hh : Here s m k t x a v) (ha : 2≤a) (ha' : a≤9/2)
    (hb : Begin s W u d m t a P)
    (hc : ∀ p : ι → ℕ,∀ y z : ℝ,1/100≤y → y≤x → z∈Set.Icc (0:ℝ) 1 →
      mid-t=(a+z)*y → Count s p y → Frame s (fun i => m i*p i) p (t+y) y →
      Pay s W u d m p y z P) :
    Result s W u (d+1) m k t (val P v) := by
  obtain ⟨hf,ht,hv,he⟩ := hh
  let A := mid-t
  let b := A/(a+1)
  have hd : 0<a+1 := by linarith
  have hA : 0<A := remains ht
  have hp : 0<b := div_pos hA hd
  have hb₀ : A=(a+1)*b := (mul_div_cancel₀ _ hd.ne').symm
  have hb₁ : 1/100≤b := by
    unfold b A
    exact (le_div_iff₀ hd).mpr (by linarith [remaining ht])
  have hb₂ : b≤x := by
    apply (div_le_iff₀ hd).mpr
    rw [show A=(a+v)*x from he,mul_comm x]
    gcongr
    · exact hf.xpos.le
    · exact hv.2
  let l := fun i => min (endpoint s b i) (k i)
  have hr : Count s l b := cap (size s hp.le) hf.stop hb₂
  have hl : ∀ᶠ i in s.l,l i≤k i := Eventually.of_forall fun i => min_le_right .. 
  have h₀ : Below s (line W u d m l) (arc u P A a b) := by
    rw [arc_at u P hp hb₀]
    exact hb l b (hf.down hr hp hl) hb₀
  unfold Result
  rw [←arc_at u P hf.xpos he]
  apply h.sum hf hr hp hl (arc_path u P hA a) h₀
  intro p y hy hy' hq hfp
  have hy₀ := hp.trans_le hy
  let z := A/y-a
  have hz : z∈Set.Icc (0:ℝ) 1 := by
    apply Set.mem_Icc.mpr
    constructor
    · apply sub_nonneg.mpr
      rw [le_div_iff₀ hy₀,show A=(a+v)*x from he]
      exact mul_le_mul (le_add_of_nonneg_right hv.1) hy' hy₀.le (by linarith [hv.1])
    · rw [sub_le_iff_le_add,div_le_iff₀ hy₀,hb₀,add_comm 1]
      exact mul_le_mul_of_nonneg_left hy hd.le
  have hz' : A=(a+z)*y := by unfold z;field_simp;ring
  rw [arc_diff _ _ hy₀ hz']
  exact hc p y z (hb₁.trans hy) hy' hz hz' hq hfp

theorem Book.truncate (h : Book s W) (hf : Frame s m k t x) (ht : t≤border)
    (hle : mid-t≤7/2*x)
    (hb : ∀ l : ι → ℕ,∀ y : ℝ,Frame s m l t y → mid-t=7/2*y →
      Result s W true d m l t a) :
    Result s W true d m k t a := by
  let y := (mid-t)/(7/2)
  have hy : 0<y := div_pos (remains ht) (by norm_num)
  have hv : y≤x := (div_le_iff₀' (by norm_num : (0:ℝ)<7/2)).mpr hle
  have hr := cap (size s hy.le) hf.stop hv
  have hh := hb _ y (hf.down hr hy (Eventually.of_forall fun _ => min_le_right ..))
    (by unfold y;ring)
  exact Below.le hh (h.widen.mono fun _ hi => hi _ _ _ _ (min_le_right ..))


end ChenMoving.Bound
end
end
