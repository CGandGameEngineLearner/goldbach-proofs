import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup048
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup039
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup040

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackEndpoint
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

theorem high_rate (hj : Count s J c) (ht : Count s T t)
    (hz : Rate s Z (-c)) (hd : Rate s δ (-c-f)) (hh : Rate s h (-f))
    (ha : Rate s A 0) (hp : Rate s P (-u)) (hu : c≤2*u) (ht' : 0<t) :
    Rate s (fun i => highPrice (T i) (J i) (δ i) (h i) (Z i) (A i) (P i))
      (t+c+3*f) := by
  have hm := singleton_cost hj hz ha hp
  rw [min_eq_left hu] at hm
  have hc : Rate s (fun i => cost (range (J i)) (J i) (Z i) (A i) (P i)) 0 := by
    refine ((hm.mul hj.rate).adjust (neg_add_cancel c)).congr ?_
    exact Eventually.of_forall fun i => by
      simp only [cost,card_singleton,card_range,Nat.cast_one];ring
  have hv := (ht.rate.add (s.fixed (by norm_num : (0:ℝ)<2))).adjust (max_eq_left ht'.le)
  have hw := (hc.smul (show (0:ℝ)<54 by norm_num)).div (hd.mul (hh.pow 2))
  exact (hv.mul hw).adjust (by push_cast;ring)

theorem low_rate (hj : Count s J c) (hn : Count s N f) (ht : Count s T t)
    (hq : Count s Q u) (ha : Rate s A 0) (hp : Rate s P (-u)) (he : Rate s E (c-e))
    (hu : 0<u) (ht' : 0<t) :
    Rate s (fun i => lowPrice (T i) (N i) (Q i) (J i) (A i) (P i) (E i))
      (t+f+c-min u e) := by
  have hy := ((hq.rate.smul (by norm_num : (0:ℝ)<2)).add (s.fixed zero_lt_one)).adjust
    (max_eq_left hu.le)
  have hg := ((hj.rate.mul (hy.mul (hp.pow 2))).add (he.mul ha)).adjust
    (show max (c+(u+(2:ℕ)*(-u))) (c-e+0) = c-min u e by
      rw [min_def,max_def];push_cast;split_ifs <;> linarith)
  have hv := (ht.rate.add (s.fixed (by norm_num : (0:ℝ)<2))).adjust (max_eq_left ht'.le)
  exact (hv.mul ((hn.rate.smul (by norm_num : (0:ℝ)<3)).mul hg)).adjust (by ring)

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

theorem arc_top_rate (hk : Count s K f) (he : Rate s E' (c-e')) :
    Rate s (fun i => Arc.top (K i) (E' i)) (4*f+2*(c-e')) :=
  (((hk.rate.smul (by norm_num : (0:ℝ)<4)).pow 2).mul
    ((hk.rate.mul he).pow 2)).adjust (by push_cast;ring)

theorem arc_base_rate (hk : Count s K f) (hs : Count s (fun i => (S i).card) c)
    (hq : Count s Q' q) (hq' : 0<q) :
    Rate s (fun i => Arc.base (Q' i) (K i) (S i)) (2*q+3*f+2*c) := by
  have hy := ((hq.rate.smul (by norm_num : (0:ℝ)<2)).add (s.fixed zero_lt_one)).adjust
    (max_eq_left hq'.le)
  exact (((hy.mul (hk.rate.mul hs.rate)).pow 2).mul
    (hk.rate.smul (by norm_num : (0:ℝ)<4))).adjust (by push_cast;ring)

theorem tax_rate {a : ℝ} (hy : Count s Y 1) (hd : Count s D a)
    (hn : Count s N f) (hh : Rate s h (-f)) (ha : Rate s A 0) (hf : f<1) :
    Rate s (fun i => tax (Y i) (D i) (N i) (h i) (A i)) (1+a) := by
  have ht := hy.rate.mul (hh.smul (by norm_num : (0:ℝ)<5))
  have hpos : 0<1+-f := by linarith
  have h₁ := ht.ceil ((s.fixed zero_lt_one).lt ht hpos |>.mono fun _ h => h.le)
  exact (((h₁.inc hpos.le).mul hd).rate.mul
    ((hn.rate.smul (by norm_num : (0:ℝ)<3)).mul ha)).adjust (by ring)

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

theorem amp_rate (hr : Bal.Form s r (1/2) d) :
    Rate s (fun i => Bal.amp (r i) (s.X i) 0) 0 := by
  have hs := ((hr.span.mul hr.m₁.rate).div hr.lo.rate).adjust
    (show -(1-1/2-d)+(1-1/2)-d=0 by ring)
  have h := (((s.fixed zero_lt_one).add
    (hr.y.rate.div s.rate)).add hs).adjust (show max (max (0:ℝ) (1-1)) 0=0 by norm_num)
  simpa only [Bal.amp,Bal.gapDen,mul_zero,zero_mul,Nat.cast_zero,div_zero,add_zero] using h

theorem mesh_rate (hr : Bal.Form s r (1/2) d) (hb : Rate s b (-(1/3))) :
    Rate s (fun i => meshWidth (r i) (s.X i) (b i)) (-(1/3)) :=
  (((amp_rate hr).smul (by norm_num : (0:ℝ)<9)).mul hb).adjust (by ring)

theorem sites_rate (hr : Bal.Form s r (1/2) d) :
    Count s (fun i => sites (r i)) 1 :=
  (hr.y.mul ((hr.y.add (s.c 2)).tau_rate.pow 4)).adjust (by norm_num)

theorem density_rate (hr : Bal.Form s r (1/2) d) (hb : Rate s b (-(1/3))) :
    Count s (fun i => density (r i) (s.X i) (b i)) (1+(1/2-d)) :=
  ((sites_rate hr).add (hr.cost_rate (mesh_rate hr hb))).adjust
    (by rw [max_eq_right (by linarith only [hr.mid])];ring)

theorem mult_rate (hr : Bal.Form s r (1/2) d) : Count s (fun i => mult (r i)) 0 := by
  have ht := (((s.c 2).mul hr.y).add (s.c 2)).tau_rate
  exact (ht.mul ht).adjust (zero_add _)

theorem trace_rate (hr : Bal.Form s r (1/2) d) (hj : Count s J c)
    (hn : Count s N f) (hh : Rate s h (-f)) (ha : Rate s A 0) (hf : f<1) :
    Rate s (fun i => baseTrace (r i) (J i) (N i) (h i) (A i)) (1+c) :=
  (hj.rate.mul (tax_rate (((s.c 2).mul hr.y).adjust (by norm_num))
    (mult_rate hr) hn hh ha hf)).adjust (by ring)

theorem shifted_rate (hr : Bal.Form s r (1/2) d) (hj : Count s J c)
    (hn : Count s N f) (hh : Rate s h (-f)) (ha : Rate s A 0) (hf : f<1)
    (hs : Count s (fun i => (S i).card) c) (hb : Rate s b (-(1/3))) :
    Rate s (fun i => shiftedLoss (r i) (J i) (N i) (S i) (h i) (b i) (A i))
      (1+2*c-(f-1/3)) := by
  have ht := tax_rate (((s.c 2).mul hr.y).adjust (by norm_num))
    ((mult_rate hr).mul hs) hn hh ha hf
  have hw := ((hh.smul (show (0:ℝ)<4 by norm_num)).div hb).smul (show (0:ℝ)<2 by norm_num)
  exact (hj.rate.mul (hw.mul ht)).adjust (by ring)

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

theorem root_rate {a : ℝ} (hx : Rate s X a) : Rate s (fun i => √(X i)) (a/2) := by
  simp_rw [sqrt_eq_rpow]
  exact (hx.real (1/2)).adjust (by ring)

theorem toll_rate (hj : Count s J c) :
    Rate s (fun i => 2*Single.totalToll (16*J i)) 0 :=
  ((s.fixed zero_lt_one).add (((s.c 16).mul hj).harmonic.smul (show (0:ℝ)<40 by norm_num)) |>.adjust (max_self 0)).smul (by norm_num)

def premium (f q t e e' u c : ℝ) :=
  max (1+2*c+(3*f-1+t)/2-e') (1+2*c+q+(t-min u e)/2)

theorem budget_rate (hj : Count s J c) (hn : Count s N f) (hk : Count s K f)
    (ht : Count s T t) (hq : Count s Q u) (hq' : Count s Q' q)
    (hs : Count s (fun i => (S i).card) c)
    (hz : Rate s Z (-c)) (hd : Rate s δ (-c-f)) (hh : Rate s h (-f))
    (ha : Rate s A 0) (hp : Rate s P (-u)) (he : Rate s E (c-e))
    (he' : Rate s E' (c-e')) (hD : Rate s C (1+c)) (hM : Rate s M 1)
    (hR : Rate s R (1+c)) (hu : c≤2*u) (hu' : 0<u) (ht' : 0<t) (hq₀ : 0<q) :
    Rate s (fun i => budget (N i) (K i) (T i) (Q i) (Q' i) (J i) (S i)
      (h i) (δ i) (Z i) (A i) (P i) (E i) (E' i) (C i) (M i) (R i))
      (premium f q t e e' u c) := by
  have h₁ := high_rate hj ht hz hd hh ha hp hu ht'
  have h₂ := low_rate hj hn ht hq ha hp he hu' ht'
  have ht₁ := arc_top_rate hk he'
  have ht₂ := arc_base_rate hk hs hq' hq₀
  have hx := (root_rate (hD.mul (ht₁.mul h₁))).adjust
    (show (1+c+(4*f+2*(c-e')+(t+c+3*f)))/2=1+2*c+(3*f-1+t)/2-e'+2*f by ring)
  have hy := (root_rate (hM.mul (ht₂.mul (h₂.mul hR)))).adjust
    (show (1+(2*q+3*f+2*c+(t+f+c-min u e+(1+c))))/2=1+2*c+q+(t-min u e)/2+2*f by ring)
  have hw := ((hx.add hy).smul (show (0:ℝ)<256 by norm_num)).div (hk.rate.pow 2)
  exact ((toll_rate hj).mul hw).adjust (by unfold premium;push_cast;rw [max_add_add_right];ring)

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

structure Tune (c u q t e e' : ℝ) : Prop where
  hc : 0<c
  hu : c≤2*u
  ht : 0<t
  hq : 0<q
  high : 4*t<e'
  low : 2*q+4*t< min u e
  small : t<1/10
  med : t<c

theorem Tune.premium (g : Tune c u q t e e') :
    Edge.premium (1/3+t) q t e e' u c ≤ 1+2*c-t :=
  max_le (by linarith only [g.high,g.ht]) (by linarith only [g.low,g.ht])

theorem Tune.hu' (g : Tune c u q t e e') : 0<u := by linarith only [g.hu,g.hc]

theorem charge_rate (g : Tune c u q t e e') (hr : Bal.Form s r (1/2) d)
    (hcd : 1/2-d=c) (hj : Count s J c) (hn : Count s N (1/3+t))
    (hk : Count s K (1/3+t)) (ht : Count s T t)
    (hq : Count s Q u) (hq' : Count s Q' q) (hs : Count s (fun i => (S i).card) c)
    (hd : Rate s δ (-c-(1/3+t))) (hh : Rate s h (-(1/3+t)))
    (hb : Rate s b (-(1/3))) (ha : Rate s A 0) (hp : Rate s P (-u))
    (he : Rate s E (c-e)) (he' : Rate s E' (c-e')) :
    Rate s (fun i => charges (r i) (N i) (K i) (T i) (Q i) (Q' i) (J i) (S i)
      (s.X i) (h i) (δ i) (b i) (A i) (P i) (E i) (E' i)) (1+c-t) := by
  have hf : 1/3+t<1 := by linarith only [g.small]
  have hz := hr.span.adjust (show -(1-1/2-d) = -c by linarith)
  have hD := (density_rate hr hb).rate.adjust (congrArg (1+·) hcd)
  have hx := budget_rate hj hn hk ht hq hq' hs hz hd hh ha hp he he' hD (sites_rate hr).rate
    (trace_rate hr hj hn hh ha hf) g.hu g.hu' g.ht g.hq
  have hy := (shifted_rate hr hj hn hh ha hf hs hb).adjust
    (show 1+2*c-(1/3+t-1/3)=1+2*c-t by ring)
  exact (((hx.add hy).adjust (max_eq_right g.premium)).div hj.rate).adjust (by ring)

theorem bill_rate (hr : Bal.Form s r (1/2) d) (ha : Rate s A 0)
    (hl : Count s l (c-t/2)) (he : Rate s E (1+c-t)) (ht : 0<t) (hc : t<c) :
    Rate s (fun i => bill (r i) (l i) (A i) (E i)) (1+c-t/2) := by
  have hd := (hr.y.add (s.c 2)).tau_rate
  have hx := (((s.c 10).mul hr.y).rate.smul (show (0:ℝ)<3 by norm_num)).mul ha
  have hb := ((hd.rate.pow 3).mul hx).adjust
    (show (3:ℕ)*(0:ℝ)+(0+1+0)=1 by norm_num)
  have hs := (((hl.inc (by linarith)).rate.mul hb).add he).smul (show (0:ℝ)<2 by norm_num)
  exact ((hd.rate.mul hb).add hs).adjust (by rw [max_eq_left (show 1+c-t≤c-t/2+1 by linarith),max_eq_right (by linarith)];ring)

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

theorem ioc_size (hj : Count s J c) (hl : Count s l q) (hq : q<c) :
    Count s (fun i => (Ioc (l i) (J i)).card) c := by
  have hh := (hj.rate.div (s.fixed (show (0:ℝ)<2 by norm_num))).adjust (sub_zero _)
  apply Rate.cast
  apply hh.squeeze hj.rate
  · filter_upwards [hl.rate.lt hh hq] with i hi
    have h : l i≤J i := by exact_mod_cast (show (l i:ℝ)≤J i by linarith [Nat.cast_nonneg (α:=ℝ) (J i)])
    rw [Nat.card_Ioc,Nat.cast_sub h]
    linarith
  · exact Eventually.of_forall fun i => by rw [Nat.card_Ioc];exact Nat.cast_le.mpr (Nat.sub_le ..)

structure Run (s : Scale ι) (r : ι → Ranges) (H J N K T Q Q' l : ι → ℕ)
    (h δ b L A P E E' : ι → ℝ) (c d u q t e e' : ℝ) : Prop where
  tuning : Tune c u q t e e'
  link : 1/2-d=c
  form : Bal.Form s r (1/2) d
  position : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i) ∧
    log ((2*(r i).y:ℕ)/s.X i)<2*π
  depth : Count s J c
  fit : ∀ᶠ i in s.l,(r i).hi*J i≤(r i).m₀
  grid : Count s N (1/3+t)
  inner : Count s Q u
  outer : Count s Q' q
  limit : Count s T t
  low : Count s l (c-t/2)
  arc : Count s K (1/3+t)
  len : Rate s L 0
  large : ∀ᶠ i in s.l,log (s.X i)≤L i
  ms : ∀ᶠ i in s.l,L i*Arc.step (K i)=h i ∧ h i*N i=2*π ∧ δ i*N i=(r i).span
  h : Rate s h (-(1/3+t))
  dz : Rate s δ (-c-(1/3+t))
  inv : Rate s b (-(1/3))
  mass : Rate s A 0
  peak : Rate s P (-u)
  first : Rate s E (c-e)
  second : Rate s E' (c-e')

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

def Wave (c u e : ℝ) :=
  ∃ Y : ℝ,∀ X y : ℝ,Y≤X → X^(u/2)≤y → y≤X^(2:ℝ) →
    Van.Estimate (X^(c-e)) (X^(c+e)) y (X^(c-e))

theorem wave (hc : 0<c) (hu : 0<u) : ∃ e,0<e ∧ Wave c u e := by
  obtain ⟨e,he,B,hB⟩ := Van.uniform (half_pos hu) hc 2
  refine ⟨e,he,max B 2,fun X y hx hy hz => ?_⟩
  have hp : 1<X := by linarith only [(max_le_iff.mp hx).2]
  have hX : 0<X := by linarith
  have hY := (rpow_pos_of_pos hX _).trans_le hy
  refine hB X y (max_le_iff.mp hx).1 hY ⟨(le_div_iff₀ (log_pos hp)).mpr ?_,
    (div_le_iff₀ (log_pos hp)).mpr ?_⟩
  · rw [←log_rpow hX]
    exact log_le_log (rpow_pos_of_pos hX _) hy
  · rw [←log_rpow hX]
    exact log_le_log hY hz

theorem Wave.along (hw : Wave c u e) (s : Scale ι) :
    ∀ᶠ i in s.l,∀ y : ℝ,s.X i^(u/2)≤y → y≤ s.X i^(2:ℝ) →
      Van.Estimate (s.X i^(c-e)) (s.X i^(c+e)) y (s.X i^(c-e)) := by
  obtain ⟨Y,h⟩ := hw
  filter_upwards [s.big.eventually (eventually_ge_atTop Y)] with i hi y using h _ _ hi

theorem tune (hc : 0<c) (hu : c≤2*u) :
    ∃ q t e e',Tune c u q t e e' ∧ Wave c u e ∧ Wave c q e' := by
  have hu' : 0<u := by linarith
  obtain ⟨e,he,h⟩ := wave hc hu'
  let q := min u e/8
  have hq : 0<q := by unfold q;positivity
  obtain ⟨e',he',h'⟩ := wave hc hq
  obtain ⟨t,ht,h₁⟩ := exists_between (show 0< min (min (e'/4) q) (min (1/10) c) by positivity)
  rcases lt_min_iff.mp h₁ with ⟨h₂,h₃⟩
  rcases lt_min_iff.mp h₂ with ⟨h₄,h₅⟩
  rcases lt_min_iff.mp h₃ with ⟨h₆,h₇⟩
  refine ⟨q,t,e,e',⟨hc,hu,ht,hq,by linarith only [h₄],?_,h₆,h₇⟩,h,h'⟩
  unfold q at *
  linarith only [h₅,ht]
end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}
variable (hr : Run s r H J N K T Q Q' l h δ b L A P E E' c d u q t e e')
namespace Run
include hr

theorem inRange :
    ∀ᶠ i in s.l, s.X i^(c-e) ≤ innerL (r i) ∧
      innerB (r i) (J i) (s.X i) ≤ s.X i^(c+e) := by
  have g := hr.tuning
  have he : 0<e := by linarith only [(lt_min_iff.mp g.low).2,g.hq,g.ht]
  have ha := (s.rpower (c-e)).add (s.fixed zero_lt_one)
  have hb := hr.form.span.adjust (show -(1-1/2-d) = -c by linarith only [hr.link])
  have hc := (s.fixed zero_lt_one).div hb
  have hd := (((amp_rate hr.form).smul (show (0:ℝ)<2 by norm_num)).div hb).add hr.depth.rate
  filter_upwards [ha.lt hc (max_lt (by linarith only [he]) (by linarith only [g.hc])),
    hd.lt (s.rpower (c+e)) (max_lt (by linarith only [he]) (by linarith only [he]))] with i hl hu
  exact ⟨le_sub_iff_add_le.mpr hl.le,hu.le⟩

theorem inWave (hw : Wave c u e) (hE : ∀ i,E i=s.X i^(c-e)) :
    ∀ᶠ i in s.l,∀ m : ℤ,(Q i:ℤ)< |m| → b i*|(m:ℝ)|≤2 →
      Van.Estimate (innerL (r i)) (innerB (r i) (J i) (s.X i)) (|(m:ℝ)|/(2*π)) (E i) := by
  have hπ : 0<2*π := by positivity
  have ht := (s.fixed (by norm_num : (0:ℝ)<2)).div hr.inv
  have h₀ := (s.rpower (u/2)).lt (hr.inner.rate.div (s.fixed hπ)) (by linarith only [hr.tuning.hu'])
  have h₁ := (ht.div (s.fixed hπ)).lt (s.rpower 2) (by norm_num)
  filter_upwards [hw.along s,hr.inRange,h₀,h₁,hr.inv.pos] with i h hl hy hz hb m hm hm'
  have hlow : (Q i:ℝ)≤|(m:ℝ)| := by exact_mod_cast hm.le
  have hhigh := (le_div_iff₀' hb).mpr hm'
  rw [hE]
  have hV := h _ (hy.le.trans (div_le_div_of_nonneg_right hlow hπ.le))
    ((div_le_div_of_nonneg_right hhigh hπ.le).trans hz.le)
  exact fun x l r hp hle ha hb => hV _ _ _ hp hle (hl.1.trans ha) (hb.trans hl.2)
end Run
end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}
variable (hr : Run s r H J N K T Q Q' l h δ b L A P E E' c d u q t e e')
namespace Run
include hr

theorem outWave (hw : Wave c q e') (hE : ∀ i,E' i=s.X i^(c-e')) :
    ∀ᶠ i in s.l,Arc.good (Q' i) (K i) (Ioc (l i) (r i).stepK) (bandShift (L i)) (E' i) := by
  have hπ := hr.len.smul (by positivity : 0<2*π)
  have g := hr.tuning
  have h₀ := (s.rpower (q/2)).lt (hr.outer.rate.div hπ) (by linarith only [g.hq])
  have h₁ := (hr.arc.rate.div hπ).lt (s.rpower 2) (by linarith only [g.small])
  have hs := hr.form.shifts.adjust hr.link
  have h₂ := (s.rpower (c-e')).lt hr.low.rate (by linarith only [g.ht,g.high])
  have h₃ := (hs.rate.add (s.fixed zero_lt_one)).lt (s.rpower (c+e'))
    (max_lt (by linarith only [g.ht,g.high]) (by linarith only [g.hc,g.ht,g.high]))
  have h₄ := hr.low.lt hs (by linarith only [g.ht])
  filter_upwards [hw.along s,h₀,h₁,h₂,h₃,h₄,hr.len.pos,hπ.pos] with i h hy hz hl hu hle hL hp
  rw [hE]
  refine Arc.from_wave hL hle.le (hl.le.trans (le_add_of_nonneg_right zero_le_one)) hu.le ?_
  intro m hm hm'
  have hlow : (Q' i:ℝ)≤|(m:ℝ)| := by exact_mod_cast hm'.le
  have hhigh : |(m:ℝ)|≤K i := by exact_mod_cast Arc.width _ _ hm
  exact h _ (hy.le.trans (div_le_div_of_nonneg_right hlow hp.le))
    ((div_le_div_of_nonneg_right hhigh hp.le).trans hz.le)
end Run
end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}
variable (hr : Run s r H J N K T Q Q' l h δ b L A P E E' c d u q t e e')
namespace Run
include hr

theorem card : Count s (fun i => (Ioc (l i) (r i).stepK).card) c :=
  ioc_size (hr.form.shifts.adjust hr.link) hr.low (by linarith only [hr.tuning.ht])

theorem tax :
    ∀ᶠ i in s.l, (((r i).outer (H i)).card:ℝ)*bill (r i) (l i) (A i)
      (charges (r i) (N i) (K i) (T i) (Q i) (Q' i) (J i) (Ioc (l i) (r i).stepK)
      (s.X i) (h i) (δ i) (b i) (A i) (P i) (E i) (E' i)) ≤
      (s.X i ^ (1-t/2/4))^2 := by
  have ha := charge_rate (S:=fun i => Ioc (l i) (r i).stepK) hr.tuning hr.form hr.link
    hr.depth hr.grid hr.arc hr.limit hr.inner hr.outer hr.card hr.dz hr.h hr.inv hr.mass
    hr.peak hr.first hr.second
  have hd := bill_rate hr.form hr.mass hr.low ha hr.tuning.ht hr.tuning.med
  have ht := (hr.form.m₁.mul (hr.form.r₁.inc (by linarith only [hr.form.low]))).rate
  have hs := ht.mul hd
  have hh := (s.rpower (1-t/2/4)).pow 2
  filter_upwards [hd.pos,hs.lt hh (by push_cast;linarith only [hr.link,hr.tuning.ht])] with i hi ht
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Ranges.size_le _ _)) hi.le).trans ht.le

end Run
end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}
variable (hr : Run s r H J N K T Q Q' l h δ b L A P E E' c d u q t e e')
namespace Run
include hr

theorem site : ∀ᶠ i in s.l,Site (r i) (J i) (H i) (s.X i) := by
  filter_upwards [s.rate.pos,hr.position,hr.form.simple,hr.form.m₀.pos,
    hr.form.hi.pos,hr.fit] with i h hp hs hm he hf
  exact ⟨h,hp.1,hs,hm,he,hf,hp.2⟩

theorem plan (hw : Wave c u e) (hw' : Wave c q e')
    (he : ∀ i,E i=s.X i^(c-e)) (he' : ∀ i,E' i=s.X i^(c-e')) :
    ∀ᶠ i in s.l,Plan (r i) (H i) (J i) (N i) (K i) (T i) (Q i) (Q' i) (l i)
      (s.X i) (L i) (h i) (δ i) (b i) (E i) (E' i) := by
  have g := hr.tuning
  have ha := (hr.form.shifts.adjust hr.link).inc g.hc.le
  have hb := (hr.form.r₁.mul ha).rate.lt s.rate (by linarith only [hr.link])
  have hc := hr.h.lt (s.fixed (log_pos (show (1:ℝ)<2 by norm_num))) (by linarith only [g.ht])
  have hd := hr.form.span.adjust (show -(1-1/2-d) = -c by linarith only [hr.link])
  have hf := hr.dz.lt (hd.div ((amp_rate hr.form).smul (show (0:ℝ)<2 by norm_num)))
    (by linarith only [g.ht])
  have hj := ((s.c 2).mul hr.form.n₁).le
    ((hr.limit.mul hr.form.r₀).mul (hr.low.inc (by linarith only [g.ht,g.med])))
    (by linarith only [g.ht,hr.link])
  filter_upwards [hr.site,hr.form.n₀.pos,s.high,hr.form.n₁.rate.lt s.rate (by norm_num),
    hb,hr.depth.pos,hr.arc.pos,hr.limit.pos,hr.large,hr.ms,hr.h.pos,hc,
    hr.h.lt hr.inv (by linarith only [g.ht]),hr.dz.pos,hf,
    hd.lt (s.fixed zero_lt_one) (by linarith only [g.hc]),hj,
    hr.form.thin (mesh_rate hr.form hr.inv),hr.first.pos,hr.second.pos,hr.inWave hw he,
    hr.outWave hw' he'] with i hi hn hx hnx hrx hJ hK hT hL hm hh hl hq hδ hs hz ht ht' hp hp' wi wo
  exact ⟨hi,hn,hx,hnx.le,hrx.le,hJ,hK,hT,hL,hm.1,hh,hm.2.1,hl.le,hq.le,hδ,hm.2.2,
    hs.le,hz,ht,ht',hp.le,hp'.le,wi,wo⟩

theorem conclusion (hw : Wave c u e) (hw' : Wave c q e')
    (he : ∀ i,E i=s.X i^(c-e)) (he' : ∀ i,E' i=s.X i^(c-e')) :
    ∀ᶠ i in s.l,Saving (r i) (H i) (s.X i) (b i) (A i) (P i) (t/2) := by
  have hf : Rate s (fun i => fine (r i)) (-1) :=
    ((s.fixed (by positivity : (0:ℝ)<2*π)).div
      ((s.c 10).mul hr.form.y).rate).adjust (by norm_num)
  filter_upwards [hr.plan hw hw' he he',hr.form.y.pos,hf.pos,hf.lt hr.inv (by norm_num),hr.tax]
    with i h hy hp hb ht
  exact h.save hy hp hb.le ht

end Run
end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

/-- Type II estimate at the equal-factor exponent. The loss ξ is uniform
in the boxes, the frequency sets and the allowed coefficients. -/
theorem endpoint {d u : ℝ} (hd : d<1/2) (hu : 1/2-d≤2*u) :
    ∃ ξ : ℝ,0<ξ ∧ ∀ {ι : Type*} {s : Scale ι} {r : ι → Ranges}
      {H : ι → ℕ} {b A P : ι → ℝ},
      Bal.Form s r (1/2) d →
      (∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i) ∧
        log ((2*(r i).y:ℕ)/s.X i)<2*π) →
      Rate s b (-(1/3)) → Rate s A 0 → Rate s P (-u) →
      ∀ᶠ i in s.l,Saving (r i) (H i) (s.X i) (b i) (A i) (P i) ξ := by
  let c := 1/2-d
  obtain ⟨q,t,e,e',g,hw,hw'⟩ := tune (sub_pos.mpr hd) hu
  refine ⟨t/2,half_pos g.ht,?_⟩
  intro ι s r H b A P hr hloc hb ha hp
  let J := fun i => 2^(r i).depth
  let N := fun i => ⌈s.X i^(1/3+t)+1⌉₊
  let W := fun i => ⌈log (s.X i)+1⌉₊
  let K := fun i => N i*W i
  let L := fun i => 4*(W i:ℝ)
  let h := fun i => 2*π/(N i:ℝ)
  let δ := fun i => (r i).span/(N i:ℝ)
  have hn : Count s N (1/3+t) := (s.rpower _).integer (by linarith only [g.ht])
  have hv : Count s W 0 := s.lograte.integer le_rfl
  have hj : Count s J c := hr.depth.adjust (by unfold c;ring)
  have ht := (s.rpower t).integer g.ht.le
  have hq := (s.rpower u).integer g.hu'.le
  have hq' := (s.rpower q).integer g.hq.le
  have hl := (s.rpower (c-t/2)).integer (by unfold c;linarith only [g.ht,g.med])
  have hk : Count s K (1/3+t) := (hn.mul hv).adjust (add_zero _)
  have hL : Rate s L 0 := hv.rate.smul (by norm_num : (0:ℝ)<4)
  have hh : Rate s h (-(1/3+t)) := ((s.fixed (by positivity : 0<2*π)).div hn.rate).adjust (by ring)
  have hz : Rate s δ (-c-(1/3+t)) := (hr.span.div hn.rate).adjust (by unfold c;ring)
  have fit : ∀ᶠ i in s.l,(r i).hi*J i≤(r i).m₀ := by
    filter_upwards [hr.hi.pos,hr.hi.le hr.m₀ (by linarith only [hd])] with i hi h₀
    exact Ranges.shifts hi h₀
  have big : ∀ᶠ i in s.l,log (s.X i)≤L i := by
    refine Eventually.of_forall fun i => ?_
    unfold L W
    linarith only [ceil_large (log (s.X i)),Nat.cast_nonneg (α:=ℝ) (W i)]
  have hm : ∀ᶠ i in s.l,L i*Arc.step (K i)=h i ∧ h i*N i=2*π ∧ δ i*N i=(r i).span := by
    filter_upwards [hn.rate.pos,hv.rate.pos] with i hi hj
    refine ⟨?_,div_mul_cancel₀ _ hi.ne',div_mul_cancel₀ _ hi.ne'⟩
    simp only [K,L,Arc.step,h,Nat.cast_mul]
    field_simp
  have hz' := Run.mk g rfl hr hloc hj fit hn hq hq' ht hl hk hL big hm hh hz hb ha hp
    (s.rpower (c-e)) (s.rpower (c-e'))
  exact hz'.conclusion hw hw' (fun i => rfl) (fun i => rfl)
end Edge

end ChenMoving.Mellin.Back
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectScale
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real

variable {ι : Type*} {s : Scale ι} {f g : ι → ℝ} {a : ℝ}
theorem Rate.change (hf : Rate s f a) (hg : Rate s g 1) :
    Rate (⟨s.l,g,hg.grow zero_lt_one⟩:Scale ι) f a := by
  refine ⟨hf.pos,?_⟩
  have ht := hf.lim.div hg.lim one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [s.high] with i hi
  exact div_div_div_cancel_right₀ (log_pos hi).ne' _ _

theorem Rate.recover (hg : Rate s g 1) (hf : Rate (⟨s.l,g,hg.grow zero_lt_one⟩:Scale ι) f a) :
    Rate s f a :=
  hf.change (s.rate.change hg)

theorem Economy.recover {p : ι → ℝ → Prop} (hg : Rate s g 1)
    (h : Economy (⟨s.l,g,hg.grow zero_lt_one⟩:Scale ι) p) : Economy s p := by
  obtain ⟨b,B,hb,hB,ht⟩ := h
  exact ⟨b,B,hb,Rate.recover hg hB,ht⟩

theorem Economy.weak {p q : ι → ℝ → Prop} (h : Economy s p)
    (ht : ∀ᶠ i in s.l,∀ B,p i B → q i B) : Economy s q := by
  obtain ⟨b,B,hb,hB,he⟩ := h
  exact ⟨b,B,hb,hB,(he.and ht).mono fun _ hi => hi.2 _ hi.1⟩


end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectBasics
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect

structure Domain where
  H : ℕ
  M : ℕ
  L : ℕ
  U : ℕ

def Domain.rows (d : Domain) := Ioc d.H d.M
def Domain.cols (d : Domain) := Icc d.L d.U

structure Factors where
  left : ℕ → ℕ
  right : ℕ → ℕ
  lo : ℕ
  hi : ℕ
  low : ℕ
  high : ℕ
  pos : 0<lo
  small : 0<low

structure Valid (q : Factors) (V : Finset ℕ) : Prop where
  prod : ∀ j∈V, q.left j*q.right j=j
  left : ∀ j∈V, q.left j∈Icc q.lo q.hi
  right : ∀ j∈V, q.right j∈Icc q.low q.high
  odd : ∀ j∈V, j.Coprime 2

structure Fit (d : Domain) (σ : Bool) (X : ℝ) : Prop where
  base : 0<X
  pos : 0<d.L
  deep : σ=true → 2<d.L
  low : X≤((d.H/2*d.L:ℕ):ℝ)
  high : log ((2*(d.M*d.U):ℕ)/X) < 2*π
  range : d.H≤d.M

def side (σ : Bool) (u : ℕ) := if σ then u-2 else u+2
def cells (d : Domain) (V : Finset ℕ) (σ : Bool) :=
  (d.rows ×ˢ (d.cols ×ˢ V)).filter fun p => p.2.2∣side σ (p.1*p.2.1)

def sum (d : Domain) (V : Finset ℕ) (σ : Bool) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : ℕ → ℕ → ℕ → ℂ) :=
  ∑ p∈cells d V σ, w p.1 p.2.1 p.2.2 * test F a X (p.1*p.2.1)

def allowed (d : Domain) (V : Finset ℕ) (q : Factors) (n r s : ℕ) :=
  n∈d.cols ∧ r*s∈V ∧ q.left (r*s)=r ∧ q.right (r*s)=s

variable {d : Domain} {V : Finset ℕ} {q : Factors} {σ : Bool}
  {X h A P B : ℝ} {m n r s j : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w : ℕ → ℕ → ℕ → ℂ}

theorem Valid.odd_left (hv : Valid q V) (hh : allowed d V q n r s) : r.Coprime 2 :=
  Nat.Coprime.of_dvd_left (dvd_mul_right ..) (hv.odd _ hh.2.1)

theorem mem_cells {p : ℕ × ℕ × ℕ} :
    p∈cells d V σ ↔ p.1∈d.rows ∧ p.2.1∈d.cols ∧ p.2.2∈V ∧
      p.2.2∣side σ (p.1*p.2.1) := by
  simp only [cells,mem_filter,mem_product,and_assoc]

theorem sum_eq (d : Domain) (V : Finset ℕ) (σ : Bool)
    (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (w : ℕ → ℕ → ℕ → ℂ) :
    sum d V σ F a X w = ∑ m∈d.rows, ∑ n∈d.cols, ∑ j∈V,
        if j∣side σ (m*n) then w m n j * test F a X (m*n) else 0 := by
  rw [sum,cells,sum_filter,sum_product]
  apply sum_congr rfl
  intro m hm
  rw [sum_product]

theorem Fit.log_bound (h : Fit d σ X) : log ((d.M*d.U:ℕ)/X)<2*π := by
  by_cases hz : d.M*d.U=0
  · rw [hz,Nat.cast_zero,zero_div,log_zero];positivity
  have := h.base
  exact lt_of_le_of_lt (log_le_log (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0<2))) this.le)) h.high

end Rect

end ChenMoving.Mellin
end
end
