import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup022
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup019

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeBaseRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeRangeRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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
  (((amp_rate hr).smul (by norm_num : (0:ℝ)<5)).mul hb).adjust (by ring)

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeBudgetRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeTune
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeScenario
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeWaves
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeInWave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeOutWave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeTax
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeBuildPlan
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Endpoint
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackBase
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Real ChenMoving.Box

def top (p : Lift) := p.n^2*p.t*p.s
def bot (p : Lift) := p.v^2*p.t*p.s

structure Physical (G : Grid) (k : ℤ) (Z C α β L : ℝ) (p : Lift)
    (dta : Chart) : Prop extends Lift.Inside G k p where
  reg : Chart.Regular G.A Z dta
  pos : 0<p.c
  upper : p.c≤L
  left : log (top p:ℝ) = dta.l + α
  mid : log (p.size:ℝ) = dta.m + α
  right : log (bot p:ℝ) = dta.n + α
  room : 1≤3*(dta.x+C)
  ratio : log (p.c:ℝ) - log (p.a:ℝ) = dta.tail C + β

def lowD (G : Grid) := G.R*G.S
def highD (G : Grid) := G.A*G.R*(G.A*G.S)

variable {G : Grid} {k : ℤ} {Z C α β L : ℝ} {p q : Lift} {t u : Chart}

theorem topBound {x : ℤ} (hx : 0<x) (ha : x≤G.A*G.R) (hp : Lift.Inside G k p) :
    0<x^2*p.t*p.s ∧ x^2*p.t*p.s≤highD G ^ 2 := by
  have ht := hp.t
  have hs := hp.s
  have hr := G.pr
  have hw := G.pt
  have hv := G.ps
  refine ⟨by positivity,?_⟩
  rw [highD,mul_pow,mul_assoc (x^2)]
  exact mul_le_mul (pow_le_pow_left₀ hx.le ha 2)
    (by rw [sq]; exact mul_le_mul hp.ta hp.sa hs.le (by positivity))
    (by positivity) (by positivity)

theorem highA (hp : Lift.Inside G k p) : p.a ≤ highD G :=
  mul_le_mul hp.na hp.ta hp.t.le (hp.n.le.trans hp.na)

theorem lowA (hp : Lift.Inside G k p) : lowD G ≤ p.a :=
  mul_le_mul hp.nr hp.ts G.ps.le hp.n.le

theorem sizeHigh (hp : Lift.Inside G k p) : p.size ≤ highD G ^ 2 := by
  rw [sq]
  exact mul_le_mul (highA hp) (mul_le_mul hp.va hp.sa hp.s.le (hp.v.le.trans hp.va))
    hp.toData.pb.le (hp.toData.pa.le.trans (highA hp))

theorem productHigh (hp : Physical G k Z C α β L p t)
    (hq : Physical G k Z C α β L q u) :
    ((p.a*q.c:ℤ):ℝ) ≤ (highD G:ℝ)*L := by
  rw [Int.cast_mul]
  exact mul_le_mul (Int.cast_le.mpr (highA hp.toInside)) hq.upper
    (Int.cast_nonneg hq.pos.le)
    (Int.cast_nonneg (hp.toData.pa.le.trans (highA hp.toInside)))

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Real ChenMoving.Box

structure Dot where
  m : ℕ
  n : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  deriving DecidableEq

theorem Dot.ext {x y : Dot} (h0 : x.m=y.m) (h1 : x.n=y.n) (h2 : x.r=y.r) (h3 : x.s=y.s) (h4 : x.t=y.t) : x=y := by
  cases x
  cases y
  simp_all

namespace Dot

def v (k : ℕ) (p : Dot) := p.n+k*p.r
def c (p : Dot) := (p.m*p.n-2)/(p.r*p.s)
def d (k : ℕ) (p : Dot) := (p.m*(p.v k)-2)/(p.r*p.t)
def step (p : Dot) := p.r*p.s*p.t
def lift (k : ℕ) (p : Dot) : Lift := ⟨p.n,p.v k,p.t,p.s,p.c,p.d k⟩
def chart (X : ℝ) (k : ℕ) (p : Dot) : Chart :=
  ⟨(p.m:ℝ)*p.n/X, (p.m:ℝ)*(p.v k)/X,(p.step:ℝ)/p.m⟩

structure Valid (k : ℕ) (p : Dot) : Prop where
  m : 0<p.m
  n : 0<p.n
  r : 0<p.r
  s : 0<p.s
  t : 0<p.t
  left : p.r*p.s ∣ p.m*p.n-2
  right : p.r*p.t ∣ p.m*p.v k-2
  thick : 2<p.n

variable {k : ℕ} {p q : Dot}

theorem Valid.big (hp : Valid k p) : 2<p.m*p.n :=
  hp.thick.trans_le (Nat.le_mul_of_pos_left p.n hp.m)
theorem Valid.bigger (hp : Valid k p) : 2<p.m*p.v k :=
  hp.big.trans_le (Nat.mul_le_mul_left p.m (Nat.le_add_right ..))

theorem Valid.ec (hp : Valid k p) : p.r*p.s*p.c = p.m*p.n-2 :=
  Nat.mul_div_cancel' hp.left

theorem Valid.ed (hp : Valid k p) : p.r*p.t*p.d k = p.m*p.v k-2 :=
  Nat.mul_div_cancel' hp.right

theorem Valid.pc (hp : Valid k p) : 0<p.c := by
  by_contra! hz
  have he := hp.ec
  have := hp.big
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
  omega

theorem Valid.pv (hp : Valid k p) : 0<p.v k :=
  hp.n.trans_le (Nat.le_add_right _ _)

theorem Valid.det (hp : Valid k p) : (p.lift k).value = 2*(k:ℤ) := by
  have he : (p.r:ℤ)*p.s*p.c = (p.m:ℤ)*p.n-2 := by
    have he := congrArg (fun v : ℕ => (v:ℤ)) hp.ec
    simpa [Nat.cast_sub hp.big.le] using he
  have hf : (p.r:ℤ)*p.t*(p.d k) = (p.m:ℤ)*(p.v k)-2 := by
    have he := congrArg (fun v : ℕ => (v:ℤ)) hp.ed
    simpa [Nat.cast_sub hp.bigger.le] using he
  have hr : 0<(p.r:ℤ) := by exact_mod_cast hp.r
  have hv : (p.v k:ℤ)= p.n+(k:ℤ)*p.r := by simp [v]
  apply mul_left_cancel₀ hr.ne'
  unfold Lift.value Lift.a Lift.b
  simp only [lift]
  linear_combination (p.n:ℤ)*hf - (p.v k:ℤ)*he + 2*hv

theorem Valid.data (hp : Valid k p) : Lift.Data (2*(k:ℤ)) (p.lift k) :=
  ⟨Int.natCast_pos.mpr hp.n,Int.natCast_pos.mpr hp.pv,Int.natCast_pos.mpr hp.t,
    Int.natCast_pos.mpr hp.s,hp.det⟩

theorem lift_inj (hk : 0<k) (hp : Valid k p) (hq : Valid k q)
    (h : p.lift k=q.lift k) : p=q := by
  simp only [lift,Lift.mk.injEq,Int.natCast_inj] at h
  obtain ⟨hn,hv,ht,hs,hc,_⟩ := h
  unfold v at hv
  rw [hn] at hv
  have hr := Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel hv)
  have hm := hp.ec
  rw [hr,hs,hc,hq.ec,hn] at hm
  have h₁ := hq.big
  have h₂ := hp.big
  rw [hn] at h₂
  exact Dot.ext (Nat.eq_of_mul_eq_mul_right hq.n (by omega : p.m*q.n=q.m*q.n)) hn hr hs ht

end Dot

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Real ChenMoving.Box

namespace Dot

variable {k : ℕ} {p : Dot} {X : ℝ}

theorem chart_gap (X : ℝ) (p : Dot) (k : ℕ) :
    (p.chart X k).y-(p.chart X k).x = (p.m:ℝ)*k*p.r/X := by
  simp only [chart,v,Nat.cast_add,Nat.cast_mul]
  ring

theorem Valid.logX (hp : Valid k p) (hx : 0<X) :
    log (p.chart X k).x = log p.m + log p.n - log X := by
  have := hp.m
  have := hp.n
  simp only [chart]
  rw [log_div (by positivity) hx.ne',log_mul (by positivity) (by positivity)]

theorem Valid.logY (hp : Valid k p) (hx : 0<X) :
    log (p.chart X k).y = log p.m + log (p.v k) - log X := by
  have := hp.m
  have := hp.pv
  simp only [chart]
  rw [log_div (by positivity) hx.ne',log_mul (by positivity) (by positivity)]

theorem Valid.logZ (hp : Valid k p) (X : ℝ) :
    log (p.chart X k).z = log p.r + log p.s + log p.t - log p.m := by
  have hr := hp.r
  have hs := hp.s
  have ht := hp.t
  have hm := hp.m
  simp only [chart,step,Nat.cast_mul]
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

theorem Valid.logR (hp : Valid k p) (hx : 0<X) (hk : 0<k) :
    (p.chart X k).r = log p.s + log p.t - 2 * log p.m - log k + log X := by
  have hr := hp.r
  have hm := hp.m
  rw [Chart.r,hp.logZ,chart_gap,log_div (by positivity) hx.ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

theorem Valid.place (hp : Valid k p) (hx : 0<X) (he : 1≤(p.chart X k).x) :
    1≤3*((p.chart X k).x + -2/X) := by
  change 1≤(p.m:ℝ)*p.n/X at he
  change 1≤3*((p.m:ℝ)*p.n/X + -2/X)
  rw [←add_div,←mul_div_assoc,one_le_div hx]
  have ha : (3:ℝ)≤p.m*p.n := by exact_mod_cast hp.big
  linarith only [ha,(one_le_div hx).mp he]

theorem Valid.logC (hp : Valid k p) (hx : 0<X) :
    log ((p.chart X k).x+ -2/X) = log p.r + log p.s + log p.c - log X := by
  have hr := hp.r
  have hs := hp.s
  have hc := hp.pc
  have he : (p.m:ℝ)*p.n+ -2=(p.r:ℝ)*p.s*p.c := by
    have hh := congrArg (fun v : ℕ => (v:ℝ)) hp.ec.symm
    simpa [Nat.cast_sub hp.big.le,sub_eq_add_neg] using hh
  simp only [chart,←add_div,he]
  rw [log_div (by positivity) hx.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

end Dot

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Real ChenMoving.Box

namespace Dot

structure Bounds (G : Grid) (k : ℕ) (p : Dot) : Prop extends Valid k p where
  nr : G.R≤p.n
  vr : (p.v k:ℤ) ≤ G.A*G.R
  ts : G.S≤p.t
  ss : G.S≤p.s
  ta : (p.t:ℤ)≤G.A*G.S
  sa : (p.s:ℤ)≤G.A*G.S

structure Fit (G : Grid) (k : ℕ) (X Z L : ℝ) (p : Dot) : Prop extends Bounds G k p where
  reg : Chart.Regular G.A Z (p.chart X k)
  upper : p.c≤L

variable {G : Grid} {k : ℕ} {p : Dot} {X Z L : ℝ}

theorem Bounds.inside (hp : Bounds G k p) : Lift.Inside G (2*(k:ℤ)) (p.lift k) := by
  have hv : (p.n:ℤ) ≤ p.v k := by exact_mod_cast Nat.le_add_right p.n (k*p.r)
  exact ⟨hp.toValid.data,hp.nr,hp.nr.trans hv,hp.ts,hp.ss,hv.trans hp.vr,
    hp.vr,hp.ta,hp.sa⟩

theorem Fit.physical (hp : Fit G k X Z L p) (hx : 0<X) (hk : 0<k) :
    Physical G (2*(k:ℤ)) Z (-2/X) (log k + log X) 0 L (p.lift k) (p.chart X k) := by
  have h := hp.toValid
  have hn := h.n
  have hv := h.pv
  have ht := h.t
  have hs := h.s
  refine ⟨hp.toBounds.inside,hp.reg,Int.natCast_pos.mpr h.pc,by simpa [lift] using hp.upper,
    ?_,?_,?_,h.place hx hp.reg.px,?_⟩
  · rw [Chart.l,h.logR hx hk,h.logX hx]
    simp only [top,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    ring
  · rw [Chart.m,h.logR hx hk,h.logX hx,h.logY hx]
    simp only [Lift.size,Lift.a,Lift.b,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  · rw [Chart.n,h.logR hx hk,h.logY hx]
    simp only [bot,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    ring
  · rw [Chart.tail,h.logC hx,h.logX hx,h.logZ]
    simp only [Lift.a,lift]
    push_cast
    rw [log_mul (by positivity) (by positivity)]
    ring

end Dot

end ChenMoving.Mellin.Back
end
end
