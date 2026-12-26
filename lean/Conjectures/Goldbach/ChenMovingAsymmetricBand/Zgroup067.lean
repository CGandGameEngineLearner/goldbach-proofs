import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup066
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup063

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PaneSize
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pane
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
variable {γ F : ℝ} {K Y : ι → ℕ} {l t : ι → Face}

open Chart Chart.Packet
variable {r : Scale ι}

theorem prime_sizes (hs : s.Ultra) (h : ScaleData s X H Z D)
    (ht : ∀ᶠ i in s.l,Thin (X i) (l i) (t i) γ)
    (hr : r.l=s.l) (hx : ∀ i,r.X i=loc (X i)) (j : Fin 3) :
    ∃ b : ℝ,(j=0 → γ≤b ∧ b≤1-γ) ∧
      Size r (fun i => primes (l i) (t i) j) b := by
  obtain ⟨b,_,_,hl⟩ := hs.between (v:=fun i => l i j) (s.fixed (by norm_num : (0:ℝ)<2))
    (h.n.rate.smul (show (0:ℝ)<3 by norm_num))
    (ht.mono fun i hi => (hi.floor j).1) (ht.mono fun i hi => hi.front j)
  have hu : Rate s (fun i => t i j) b :=
    hl.squeeze (hl.smul ratio_pos) (ht.mono fun _ hi => (hi.valid j).1)
      (ht.mono fun _ hi => (hi.valid j).2)
  have hv : r=⟨s.l,fun i => loc (X i),h.loc_rate.grow zero_lt_one⟩ := by
    cases r
    simp only [Scale.mk.injEq]
    exact ⟨hr,funext hx⟩
  subst r
  refine ⟨b,?_,hl.change h.loc_rate,hu.change h.loc_rate,_,
    s.fixed (show (0:ℝ)<1 by norm_num) |>.change h.loc_rate,?_⟩
  · intro he
    subst j
    have h₁ := ((h.n.rate.real γ).div (s.fixed (show (0:ℝ)<2 by norm_num))).adjust
      (show γ * 1 - 0 = γ by ring)
    have h₂ := ((h.n.rate.real (1-γ)).smul (show (0:ℝ)<4 by norm_num)).adjust (mul_one _)
    exact ⟨hs.order h₁ hl (ht.mono fun _ hi => hi.bottom0),hs.order hu h₂ (ht.mono fun _ hi => hi.top0)⟩
  exact ht.mono fun _ hi => primes_valid hi.toNarrow j

variable {c : ι → Chart} {p q' : ι → Packet} {a : ℝ}

theorem strong_pair (hp : Size s p (1-b)) (hq : Size s q' b)
    (hγ : 1/3≤γ) (hb : γ≤b) (he : b≤1/2) (hl : Fits s p q') (hc : Live s c σ d u)
    (hg : Cut.Rough.Strong s c σ d γ) : Power s c fun i => pair (p i) (q' i) :=
  double_test hp hq (hγ.trans hb) he hl hc
    (hg.test hc (Sized hp hq (by linarith) he (fun _ => by linarith) hl) hb he)

theorem turn (hp : Size s p a) (hq : Size s q' b)
    (ha : γ≤a) (hb : γ≤b) (he : a+b=1) (hl : Fits s p q')
    (hc : Live s c σ d u) (hg : Cut.Rough.Strong s c σ d γ) (hγ : 1/3≤γ) :
    Power s c fun i => pair (p i) (q' i) := by
  rcases le_or_gt b (1/2) with ht|ht
  · exact strong_pair (hp.adjust (by linarith)) hq hγ hb ht hl hc hg
  apply exchange (strong_pair (hq.adjust (by linarith)) hp hγ ha (by linarith) hl.swap hc hg)
  exact Eventually.of_forall fun _ => swap _ _

end Pane
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PanePower
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pane
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
variable {γ F : ℝ} {K Y : ι → ℕ} {l t : ι → Face}

open Chart Chart.Packet Pack

theorem local_power (h : ScaleData s X H Z D) (hs : s.Ultra)
    (hf : Licensed s D W F γ) (ha : Allowed s X Z D P W)
    (ht : ∀ᶠ i in s.l,Thin (X i) (l i) (t i) γ) :
    Short s X D P W true (fun i => Prime.block (l i) (t i)) (fun _ => Prime.item) (fun _ _ => 1) := by
  apply offer hs hf h ha
  intro J N d hn hj hd h₁ h₂ r hr hx c hc hgap
  have hu : r.Ultra := by unfold Scale.Ultra;rw [hr]; exact hs
  let p := fun j i => primes (l i) (t i) j
  have hl : Close r (p 0) (p 1) (p 2) := by
    unfold Close Fits
    rw [hr]
    filter_upwards [ht] with i hi
    have h₁ := hi.low
    have h₂ := hi.high
    simp only [hx,loc,p,Packet.primes,Packet.join,Fin.prod_univ_three,mul_assoc] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) (X i)]
  obtain ⟨a,ha,hp⟩ := prime_sizes hs h ht hr hx 0
  obtain ⟨b,hb,hq⟩ := prime_sizes hs h ht hr hx 1
  obtain ⟨e,he,hm⟩ := prime_sizes hs h ht hr hx 2
  have hs' := hl.total hu hp hq hm
  have ht' := ha rfl
  apply exchange (turn hp (hq.join hm) ht'.1 (by linarith only [hs',ht'.2]) hs' hl hc hgap hf.base)
  exact Eventually.of_forall fun _ g => (Packet.cubes _ _ g).symm

theorem regular (h : ScaleData s X H Z D)
    (hb : ∀ᶠ i in s.l,Thin (X i) (l i) (t i) γ) :
    Prime.Regular s (fun i => Prime.block (l i) (t i)) (fun _ => Prime.item) (fun _ _ => 1)
      (fun i => 3*(X i:ℝ)) := by
  apply Prime.tuple_regular (y:=l) (by decide : 0<3)
    (h.n.rate.smul (by norm_num : (0:ℝ)<3))
  filter_upwards [hb] with i hi
  refine ⟨fun j => ⟨(hi.floor j).1,by linarith only [hi.front j,hi.pos j],le_rfl,
    (hi.valid j).1,(hi.valid j).2.trans (mul_le_mul_of_nonneg_right (by norm_num [ratio])
    (hi.pos j))⟩,hi.prod_bound⟩

variable {s : Scale ℕ} {X H Z D : ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    {P : ℕ → Pick} {l t : ℕ → Face} {L : ℕ → ℝ}

theorem layer (h : ScaleData s X H Z D) (hs : s.l=atTop)
    (hf : Licensed s D W F γ) (ha : Allowed s X Z D P W)
    (hl : Rate s L 1) (hb : ∀ᶠ i in s.l,Thin (X i) (l i) (t i) γ) :
    ∀ᶠ i in s.l,packet (X i) (H i) (D i) (P i) (W i) (l i) (t i) < H i*L i := by
  have ht : Diffuse s X D P W true (fun i => Prime.block (l i) (t i)) (fun _ => Prime.item)
      (fun _ _ => 1) := by
    apply reduced hs h ha
    intro r hu hr
    have hb' := hb.filter_mono hr.le
    exact ⟨regular (h.finer hr) hb',local_power (h.finer hr) hu (hf.restrict hr)
      (ha.filter_mono hr.le) hb'⟩
  have hr := regular h hb
  have hres := market h ha hl hr (hb.mono (fun _ hi _ hp => hi.inside hp))
    (h.n.rate.smul (by norm_num : (0:ℝ)<24)) (hb.mono (fun _ h => h.mass)) ht
  filter_upwards [hres] with i hi
  specialize hi ((targets (X i)).image (·+2))
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)] at hi
  exact hi

end Pane
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PaneTest
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pane
open Mellin Real Topology Pack
variable {s : Scale ℕ} {X H Z D K Y : ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    {l t : ℕ → Face} {F γ : ℝ} {L : ℕ → ℝ}
theorem test (h : ScaleData s X H Z D) (hs : s.l=atTop)
    (hf : Licensed s D W F γ) (hg : γ≤1/2)
    (hr : ∀ᶠ i in s.l,Range (X i) (K i) (l i) (t i) γ) :
    Tested s X H Z D (fun i => weight (X i) (K i) (H i) (l i) (t i)) 2 true W := by
  intro P L hl ha
  choose a c hh using fun i => worst (X i) (H i) (D i) (K i) (l i) (t i) γ (P i) (W i)
  have hj := (((h.range.and hr).and (neutral_ok h hg)).mono
    (fun i hi => hh i hi.1.1.2 hi.1.2 hi.2))
  have hu := layer h hs hf ha ((hl.div h.card.rate).adjust (sub_zero _))
    (l:=a) (t:=c) (hj.mono fun i h => h.1)
  filter_upwards [hj,hu,h.card.rate.pos] with i hi ht hp
  exact hi.2.trans ((mul_le_mul_of_nonneg_left ht.le hp.le).trans_eq (by field_simp))

def sieve (Y z : ℕ) := coefficients (row Y) true z

theorem license (h : ScaleData s X H Z D)
    (hy : Count s Y F) (hF : 0≤F) (hF' : F<d0)
    (h₁ : 1/3≤γ) (h₂ : 3*F<1+γ) :
    Licensed s D (fun i => pad (Y i) (sieve (Y i) (Z i))) F γ := by
  have he := hy.le h.divisor hF'
  have hp : Count s (fun i => pivot (Y i)) (2/3*F) := by
    apply (hy.rate.real (2/3)).ceil
    filter_upwards [hy.pos] with i hi
    exact one_le_rpow (Nat.one_le_cast.mpr hi) (by norm_num)
  refine ⟨h₁,h₂,2/3*F,Y,fun i => pivot (Y i),by positivity,by linarith [d0_small],hy,hp,?_⟩
  filter_upwards [he] with i hi
  exact pad_cut hi (switched _ _)

def Held (X H z a Y : ℕ) (l t : Face) (E : ℝ) :=
  held (targets X) (experiment true (weight X a H l t) Y (sieve Y z)) z H (offset H 2) E

theorem swapped (h : ScaleData s X H Z D) (hs : s.l=atTop)
    (hy : Count s Y F) (hF : 0≤F) (hF' : F<d0)
    (h₁ : 1/3≤γ) (h₂ : 3*F<1+γ) (h₃ : γ≤1/2)
    (hr : ∀ᶠ i in s.l,Range (X i) (K i) (l i) (t i) γ)
    (hk : ∀ᶠ i in s.l,K i≤X i ∧ ((X i:ℝ)^eta)^8≤K i)
    (hl : Rate s L 1) :
    ∀ᶠ i in s.l,Held (X i) (H i) (Z i) (K i) (Y i) (l i) (t i) (H i*L i) := by
  have hf := license h hy hF hF' h₁ h₂
  have ht := test h hs hf h₃ hr
  have he := h.delivery hl (v:=fun i => weight (X i) (K i) (H i) (l i) (t i)) (j:=2) (W:=fun i => pad (Y i) (sieve (Y i) (Z i)))
    (by
      filter_upwards [h.grow.eventually box_regular,hr,hk,h.range] with i hi hr hk hh
      exact hi hh.2 hr.base hk.1 hk.2 _ _)
    (Eventually.of_forall fun _ => pad_bounded (coeff_bounded (row _) true _ (by norm_num))) ht
  filter_upwards [he,hy.le h.divisor hF'] with i hi hv
  rw [pad_trial hv] at hi
  exact hi

end Pane
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PaneUniform
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pane
open Real Mellin
variable {F γ : ℝ}

def Uniform (F γ e : ℝ) (X : ℕ) :=
  ∀ H z a : ℕ,∀ l t : Face,sizes X H → 2≤z → (z:ℝ)≤(X:ℝ)^e →
    Range X a l t γ → a≤X → ((X:ℝ)^eta)^8≤a →
    Held X H z a (powerFloor X F) l t (H*(X:ℝ)^(1-e))

theorem uniform (hF : 0≤F) (hF' : F<d0) (h₁ : 1/3≤γ) (h₂ : 3*F<1+γ) (h₃ : γ≤1/2) :
    ∃ e : ℝ,0<e ∧ ∀ᶠ X in atTop,Uniform F γ e X := by
  by_contra he
  have ha (i : ℕ) :
      ∃ (X H z a : ℕ) (l t : Face),i+1≤X ∧ sizes X H ∧ 2≤z ∧ (z:ℝ)≤(X:ℝ)^(loss i) ∧
        Range X a l t γ ∧ a≤X ∧ ((X:ℝ)^eta)^8≤a ∧
        ¬Held X H z a (powerFloor X F) l t (H*(X:ℝ)^(1-loss i)) := by
    have hh : ∃ᶠ X in atTop,¬Uniform F γ (loss i) X := by
      by_contra ht
      push Not at ht
      exact he ⟨_,loss_pos i,ht⟩
    obtain ⟨X,hX,hv⟩ := (hh.and_eventually (eventually_ge_atTop (i+1))).exists
    unfold Uniform at hX
    push Not at hX
    obtain ⟨H,z,a,l,t,hs,hz,hl,hw,hc,hv',hb⟩ := hX
    exact ⟨X,H,z,a,l,t,hv,hs,hz,hl,hw,hc,hv',hb⟩
  choose X H Z K l t hx hr hz hz' hw hc hv hb using ha
  have hx' : Tendsto X atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ _).trans (hx i)) tendsto_id
  let s : Scale ℕ := ⟨atTop,fun i => X i,tendsto_natCast_atTop_atTop.comp hx'⟩
  have hX : Count s X 1 := s.rate
  have hZ : Count s Z 0 := by
    apply (s.c 1).rate.squeeze (Van.variablePow (s:=s) loss_tendsto) _ (Eventually.of_forall hz')
    exact Eventually.of_forall fun i => Nat.cast_le.mpr (le_trans (by decide : 1≤2) (hz i))
  have ht : Rate s (fun i => s.X i^(1-loss i)) 1 :=
    Van.variablePow (by simpa using loss_tendsto.const_sub (1:ℝ))
  have h : ScaleData s X H Z (height ∘ X) :=
    ⟨fun _ => rfl,Eventually.of_forall fun i => ⟨hz i,hr i⟩,
      small_length hX (Eventually.of_forall hr),hZ,fun _ => rfl⟩
  have hi := swapped h rfl (Pack.power hX hF) hF hF' h₁ h₂ h₃
    (Eventually.of_forall hw) (Eventually.of_forall fun i => ⟨hc i,hv i⟩) ht
  have : s.l.NeBot := by change (atTop : Filter ℕ).NeBot;infer_instance
  obtain ⟨i,hi⟩ := hi.exists
  exact hb i hi

end Pane
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnInner
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
variable {l r A B C D E L T x y z t a b c δ : ℝ}

def logs (T l r : ℝ) := log (r/l) + log ((T-l)/(T-r))

def core (a T l r : ℝ) := logs T l r / (a*T)

theorem logs_nonneg (hl : 0<l) (he : l≤r) (hr : r<T) : 0≤logs T l r := add_nonneg (log_nonneg ((one_le_div hl).mpr he))
    (log_nonneg ((one_le_div (sub_pos.mpr hr)).mpr (by linarith)))

theorem core_nonneg (ha : 0<a) (hl : 0<l) (he : l≤r) (hr : r<T) : 0≤core a T l r :=
  div_nonneg (logs_nonneg hl he hr) (mul_pos ha ((hl.trans_le he).trans hr)).le

def cross (a T x : ℝ) := (x⁻¹ + (T-x)⁻¹)/(a*T)

theorem cross_eq (ha : 0<a) (hx : 0<x) (hy : x<T) :
    cross a T x=(a*x*(T-x))⁻¹ := by
  have h := sub_pos.mpr hy
  have ht := hx.trans hy
  unfold cross
  field_simp
  ring

theorem int_cross (ha : 0<a) (hl : 0<l) (he : l≤r) (hr : r<T) :
    IntegrableOn (cross a T) (Set.Icc l r) ∧
    (∫ x in Set.Icc l r,cross a T x) = core a T l r := by
  have hm : IntegrableOn (fun x => x⁻¹) (Set.Icc l r) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_id.inv₀ fun x h => (hl.trans_le h.1).ne'
  have hn : IntegrableOn (fun x => (T-x)⁻¹) (Set.Icc l r) := by
    apply ContinuousOn.integrableOn_Icc
    exact (show ContinuousOn (fun x => T-x) _ by fun_prop).inv₀ fun x h =>
      (sub_pos.mpr (h.2.trans_lt hr)).ne'
  refine ⟨(hm.add hn).div_const _,?_⟩
  unfold cross core logs
  rw [integral_div,integral_add hm hn,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le he,←intervalIntegral.integral_of_le he,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹),
    integral_inv_of_pos hl (hl.trans_le he),
    integral_inv_of_pos (sub_pos.mpr hr) (sub_pos.mpr (he.trans_lt hr))]

theorem inner_bound (ha : 0<a) (hl : 0<l) (he : l≤r) (hr : r<T)
    (f : ℝ → ℝ) (h : ∀ x,f x≠0 → x∈Set.Icc l r ∧ f x ≤ (a*x*(T-x))⁻¹) :
    (∫ x,f x) ≤ core a T l r := by
  by_cases hf : Integrable f
  · obtain ⟨hi,he'⟩ := int_cross ha hl he hr
    rw [←he',←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc l r)
      (fun x hx => not_not.mp (fun hh => hx (h x hh).1))]
    apply setIntegral_mono_on hf.integrableOn hi measurableSet_Icc
    intro x hx
    have hp := hl.trans_le hx.1
    have hd := hx.2.trans_lt hr
    rw [cross_eq ha hp hd]
    by_cases hh : f x=0
    · rw [hh];exact inv_nonneg.mpr (mul_nonneg (by positivity) (sub_pos.mpr hd).le)
    exact (h x hh).2
  rw [integral_undef hf]
  exact core_nonneg ha hl he hr

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnRect
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
variable {l r A B C D E L T x y z t a b c δ : ℝ}

theorem rect_bound (ha : 0<a) (hb : a≤b) (hl : 0<l) (he : l≤r) (hr : r<T)
    (f : (Fin 2 → ℝ) → ℝ) (h : ∀ p,f p≠0 → p 0∈Set.Icc a b ∧ p 1∈Set.Icc l r ∧
      f p ≤ (a*p 1*(T-p 1))⁻¹) :
    (∫ p,f p) ≤ (b-a)*core a T l r := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  let F := fun p : ℝ × ℝ => f (e.symm p)
  have hi : (∫ p,f p) = ∫ p,F p ∂(MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((volume_preserving_piFinTwo (fun _ => ℝ)).symm.integral_comp' f).symm
  have spec (z x : ℝ) (hh : F (z,x)≠0) :
      z∈Set.Icc a b ∧ x∈Set.Icc l r ∧ F (z,x)≤(a*x*(T-x))⁻¹ := by
    have hs := h _ hh
    have hx : e.symm (z,x) 0=z ∧ e.symm (z,x) 1=x := by
      change (e (e.symm (z,x))).1=z ∧ (e (e.symm (z,x))).2=x
      simp
    rwa [hx.1,hx.2] at hs
  rw [hi]
  by_cases hint : Integrable F (MeasureTheory.volume.prod MeasureTheory.volume)
  · rw [integral_prod F hint]
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc a b) (fun t ht => by
      have hx : (fun x => F (t,x))=fun _ => 0 :=
        funext fun x => not_not.mp (fun hh => ht (spec _ _ hh).1)
      rw [hx,integral_zero])]
    have hc : (∫ _z in Set.Icc a b,core a T l r)=(b-a)*core a T l r := by
      rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hb),
        smul_eq_mul]
    rw [←hc]
    apply setIntegral_mono_on hint.integral_prod_left.integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc
    exact fun z _ => inner_bound ha hl he hr (fun x => F (z,x)) (fun x hx => (spec z x hx).2)
  rw [integral_undef hint]
  exact mul_nonneg (sub_nonneg.mpr hb) (core_nonneg ha hl he hr)

theorem core_scale (a T l r : ℝ) (hL : 0<L) :
    core (a*L) (T*L) (l*L) (r*L) = core a T l r / L^2 := by
  unfold core logs
  rw [←sub_mul,←sub_mul,mul_div_mul_right _ _ hL.ne',mul_div_mul_right _ _ hL.ne']
  ring

theorem scaled (ha : 0<a) (hb : a≤b) (hl : 0<l) (he : l≤r) (hr : r<T)
    (hL : 0<L) (f : (Fin 2 → ℝ) → ℝ)
    (h : ∀ p,f p≠0 → p 0∈Set.Icc (a*L) (b*L) ∧ p 1∈Set.Icc (l*L) (r*L) ∧
      f p ≤ (a*L*p 1*(T*L-p 1))⁻¹) :
    (∫ p,f p) ≤ (b-a)*core a T l r / L := by
  apply (rect_bound (mul_pos ha hL) (mul_le_mul_of_nonneg_right hb hL.le) (mul_pos hl hL)
    (mul_le_mul_of_nonneg_right he hL.le) (mul_lt_mul_of_pos_right hr hL) f h).trans_eq
  rw [core_scale _ _ _ _ hL]
  field_simp

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnWidth
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
variable {l r A B C D E L T x y z t a b c δ : ℝ}

def finish : ℝ := 1-left-edge

def lower (b δ : ℝ) := max left (1-2*b-δ)
def upper (a b δ : ℝ) := min (b+δ) (1-a-edge+δ)
def inside (b δ : ℝ) := 1-b-δ
def price (a b δ : ℝ) := core (a-δ) (inside b δ) (lower b δ) (upper a b δ)
def weightBound (a b δ : ℝ) := (b+δ-(a-δ))*price a b δ

structure Band (a b : ℝ) : Prop where
  low : 1/3≤a
  high : b≤finish
  le : a≤b
  gap : b-a≤1/20

theorem edge_bounds : 3/10<edge ∧ edge<1/3 ∧ 3/5<finish ∧ finish<2/3 := by
  norm_num [finish,edge,left]

theorem Band.width (h : Band a b) (h₀ : 0≤δ) (h₁ : δ≤1/100) :
    0<a-δ ∧ a-δ≤b+δ ∧ 0<lower b δ ∧ lower b δ≤upper a b δ ∧ upper a b δ< inside b δ := by
  have ha := h.low
  have hb := h.high
  have hc := h.le
  have hd := h.gap
  norm_num [finish,edge,left] at hb
  refine ⟨by linarith,by linarith,left_pos.trans_le (le_max_left ..),?_,?_⟩
  · rw [lower,upper,max_le_iff,le_min_iff,le_min_iff]
    norm_num [edge,left]
    constructor <;> constructor <;> linarith
  exact (min_le_right ..).trans_lt (by unfold inside;linarith [edge_bounds.1])

theorem Band.nonneg (h : Band a b) (h₀ : 0≤δ) (h₁ : δ≤1/100) : 0≤weightBound a b δ := by
  obtain ⟨hp,hq,hl,he,hr⟩ := h.width h₀ h₁
  exact mul_nonneg (sub_nonneg.mpr hq) (core_nonneg hp hl he hr)

theorem continuous_core (ha : 0<a) (hl : 0<l) (he : l≤r) (hr : r<T)
    {a' l' r' T' : ℝ → ℝ}
    (ha' : Tendsto a' (𝓝 x) (𝓝 a)) (hl' : Tendsto l' (𝓝 x) (𝓝 l))
    (he' : Tendsto r' (𝓝 x) (𝓝 r)) (hr' : Tendsto T' (𝓝 x) (𝓝 T)) :
    Tendsto (fun t => core (a' t) (T' t) (l' t) (r' t)) (𝓝 x) (𝓝 (core a T l r)) := by
  have hp := hl.trans_le he
  have ht := hp.trans hr
  have h₁ := (he'.div hl' hl.ne').log (div_pos hp hl).ne'
  have h₂ := ((hr'.sub hl').div (hr'.sub he') (sub_pos.mpr hr).ne').log
    (div_pos (sub_pos.mpr (he.trans_lt hr)) (sub_pos.mpr hr)).ne'
  exact (h₁.add h₂).div (ha'.mul hr') (mul_pos ha ht).ne'

theorem Band.cont (h : Band a b) : ContinuousAt (weightBound a b) 0 := by
  obtain ⟨hp,hq,hl,he,hr⟩ := h.width le_rfl (by norm_num)
  have hc : ContinuousAt (price a b) 0 := by
    apply continuous_core (a':=fun t => a-t) (l':=lower b) (r':=upper a b)
      (T':=inside b) hp hl he hr
    all_goals
      apply ContinuousAt.tendsto
      try unfold lower
      try unfold upper
      try unfold inside
      fun_prop
  exact (show ContinuousAt (fun t => b+t-(a-t)) 0 by fun_prop).mul hc

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnProfile
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
variable {l r A B C D E L T x y z t a b c δ : ℝ}

theorem Band.profile (hb : Band a b) (hL : 1000≤L) (hs : L-2≤T) (hs' : T≤L+2)
    (I : Fin 3 → Set ℝ) (hz : ∀ z ∈ I 0, a*L-2 ≤ z ∧ z ≤ b*L+2)
    (hx : ∀ x ∈ I 1, left*L ≤ x ∧ x ≤ b*L+2)
    (hy : ∀ y ∈ I 2, edge*L ≤ y ∧ y ≤ b*L+2) :
    StepWindowPhysicalSlice.profile 2 I T ≤ weightBound a b (10/L)/L := by
  let δ := 10/L
  have hp : 0<L := by linarith only [hL]
  have hd : δ*L = 10 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨ha,he,hl,hh,hr⟩ := hb.width (δ:=δ) (by unfold δ; positivity)
    ((div_le_iff₀ hp).mpr (by linarith only [hL]))
  unfold StepWindowPhysicalSlice.profile
  apply scaled ha he hl hh hr hp
  intro x h
  let t := T - (x 0 + x 1)
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.prod_empty, Fin.succ_zero_eq_one,add_zero,mul_one] at h ⊢
  have he : Fin.last 2 = (2:Fin 3) := by decide
  have h₀ : (0:Fin 2).castSucc = 0 := by decide
  have h₁ : (1:Fin 2).castSucc = 1 := by decide
  simp only [he,h₀,h₁] at h ⊢
  have hx₀ : x 0 ∈ I 0 := by by_contra hn; simp [hn] at h
  have hy₀ : x 1 ∈ I 1 := by by_contra hn; simp [hn] at h
  have ht : t ∈ I 2 := by by_contra hn; unfold t at hn; simp [hn] at h
  obtain ⟨hz₁,hz₂⟩ := hz _ hx₀
  obtain ⟨hx₁,hx₂⟩ := hx _ hy₀
  obtain ⟨hy₁,hy₂⟩ := hy _ ht
  have h₃ : (a-δ)*L≤x 0 := by linarith only [hz₁,hd]
  have h₄ : x 0≤(b+δ)*L := by linarith only [hz₂,hd]
  have h₅ : lower b δ*L≤x 1 := by
    rw [lower,max_mul_of_nonneg _ _ hp.le]
    exact max_le hx₁ (by unfold t at hy₂; linarith only [hy₂,hs,hd,hz₂])
  have h₆ : x 1≤upper a b δ*L := by
    rw [upper,min_mul_of_nonneg _ _ hp.le]
    exact le_min (by linarith only [hx₂,hd]) (by unfold t at hy₁;linarith only [hy₁,hs',hd,hz₁])
  have h₇ : inside b δ*L-x 1≤t := by unfold inside t; linarith only [hs,hz₂,hd]
  refine ⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩,?_⟩
  have h₈ := (mul_pos hl hp).trans_le h₅
  have h₉ := sub_pos.mpr (h₆.trans_lt (mul_lt_mul_of_pos_right hr hp))
  have hpos := mul_pos (mul_pos (mul_pos ha hp) h₈) h₉
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right h₃ h₈.le) h₇ h₉.le
    (mul_nonneg ((mul_pos ha hp).le.trans h₃) h₈.le)
  unfold t at ht
  simp only [ite_eq_left ht,ite_eq_left hx₀,ite_eq_left hy₀]
  apply le_trans _ (one_div_le_one_div_of_le hpos hm |>.trans_eq (one_div _))
  exact le_of_eq (by unfold t; simp only [one_div,mul_inv];ring)

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnVolume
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

theorem volume_bound {l : Face} {V L A : ℝ} (ha : 2≤k)
    (he : ∀ i,(k:ℝ)≤l i) (hl : 2<V)
    (hy : 0<y) (hL : L-2≤log y) (hY : log (y+H:ℕ)≤L+2)
    (hA : 0≤A) (hh : ∀ t : ℝ,L-2≤t → t≤L+2 →
      StepWindowPhysicalSlice.profile 2 (fun i => Set.Ico (log (l i)) (log V)) t ≤ A) :
    0≤(Pane.weight X k H l (fun _ => V)).model y ∧
    (Pane.weight X k H l (fun _ => V)).model y≤ A * H := by
  let U := log V
  let I (i : Fin 3) := Set.Ico (log (l i)) U
  have h₀ : (0:ℝ)<y := Nat.cast_pos.mpr hy
  have h₁ : (2:ℝ)≤k := by exact_mod_cast ha
  have hv (i) (x : ℝ) : (k:ℝ)≤x ∧ x ∈ Set.Ico (l i) V ↔
      0<x ∧ log x ∈ I i := by
    have hpos : 0<l i := by linarith only [h₁,he i]
    constructor
    · rintro ⟨_,h₁,h₂⟩
      exact ⟨hpos.trans_le h₁,log_le_log hpos h₁,log_lt_log (hpos.trans_le h₁) h₂⟩
    · rintro ⟨hx,h₁,h₂⟩
      have h₃ := (log_le_log_iff hpos hx).mp h₁
      exact ⟨(he i).trans h₃,h₃,(log_lt_log_iff hx (by linarith only [hl])).mp h₂⟩
  have hI : ∀ i,MeasurableSet (I i) ∧ I i ⊆ Set.Icc (log 2) U :=
    fun i => ⟨measurableSet_Ico,fun _ h =>
      ⟨(log_le_log (by norm_num) (h₁.trans (he i))).trans h.1,h.2.le⟩⟩
  have hle : (y:ℝ)≤(y+H:ℕ) := Nat.cast_le.mpr (by omega)
  have hp := volume_profile 2 k l (fun _ => V) I U h₁ 
    (log_lt_log (by norm_num) hl) hI hv _ _ h₀ hle
  change 0 ≤ originalCDF _ _ _ _ - originalCDF _ _ _ _ ∧
    originalCDF _ _ _ _ - originalCDF _ _ _ _ ≤ _
  rw [hp]
  have hd : (H:ℝ)=((y+H:ℕ):ℝ)-y := by push_cast;ring
  nth_rw 1 [hd]
  apply Sw.integrable_bound hle hA
  intro x hx
  constructor
  · unfold StepWindowPhysicalSlice.profile
    apply integral_nonneg
    intro p
    have hval (J : Set ℝ) (hj : J ⊆ Set.Icc (Real.log 2) U) (s : ℝ) : 0 ≤ if s∈J then s⁻¹ else 0 := by
      split
      · next h => exact inv_nonneg.mpr ((Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans (hj h).1)
      · exact le_rfl
    exact mul_nonneg (hval _ (hI (Fin.last 2)).2 (Real.log x-∑ i,p i)) (prod_nonneg fun i _ => hval _ (hI i.castSucc).2 (p i))
  exact hh (log x) (hL.trans (log_le_log h₀ hx.1.le))
    ((log_le_log (h₀.trans hx.1) hx.2).trans hY)

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnShape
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

def lo (X k d : ℕ) (a : ℝ) : Face := ![(X:ℝ)^a/2,k,d]
def hi (X : ℕ) (b : ℝ) : Face := fun _ => 4*(X:ℝ)^b
def box (X k d H : ℕ) (a b : ℝ) := Pane.weight X k H (lo X k d a) (hi X b)
def balance (a b : ℝ) := min a (1-b)
def depth (a b : ℝ) := (1+balance a b)/3-1/2000

structure Ready (X k d : ℕ) : Prop where
  big : 1≤X
  size : 1000≤log X
  two : 2≤k
  small : k≤d
  first : (X:ℝ)^left≤k
  next : (X:ℝ)^edge≤d
  least : (k:ℝ)≤(X:ℝ)^(1/3:ℝ)/2

theorem balance_ok (ha : 1/3≤a) (hb : b≤finish) (hc : a≤b) :
    1/3≤balance a b ∧ balance a b≤1/2 := by
  constructor
  · exact le_min ha (by linarith only [hb,edge_bounds.2.2.2])
  unfold balance
  rcases le_total a (1-b) with h|h
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_right ..).trans (by linarith)

theorem depth_ok (ha : 1/3≤a) (hb : b≤finish) (hc : a≤b) :
    0<depth a b ∧ depth a b<d0 ∧ 3*depth a b<1+balance a b := by
  obtain ⟨hl,hu⟩ := balance_ok ha hb hc
  unfold depth d0
  constructor
  · linarith
  constructor <;> linarith

theorem Ready.range (h : Ready X k d) (ha : 1/3≤a) (b : ℝ) :
    Pane.Range X k (lo X k d a) (hi X b) (balance a b) := by
  have hX := Nat.one_le_cast (α:=ℝ) |>.mpr h.big
  refine ⟨h.two,?_,fun i => by unfold hi; positivity,?_,?_⟩
  · intro i
    fin_cases i
    · exact h.least.trans (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hX ha)
        (by norm_num))
    · exact le_rfl
    · exact Nat.cast_le.mpr h.small
  · exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hX (min_le_left ..))
      (by norm_num)
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX
    (by linarith only [show balance a b≤1-b from min_le_right ..])) (by norm_num)

theorem Ready.pow (h : Ready X k d) :
    k≤X ∧ ((X:ℝ)^eta)^8≤k := by
  have hX := Nat.one_le_cast (α:=ℝ) |>.mpr h.big
  constructor
  · have hp := rpow_le_rpow_of_exponent_le hX (by norm_num : (1:ℝ)/3≤1)
    rw [rpow_one] at hp
    exact Nat.cast_le (α:=ℝ) |>.mp (h.least.trans (by linarith))
  rw [←rpow_mul_natCast (Nat.cast_nonneg _)]
  exact (rpow_le_rpow_of_exponent_le hX (by norm_num [eta,left])).trans h.first

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnModel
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

theorem log_four : log 4<2 := by
  rw [show (4:ℝ)=2^2 by norm_num, log_pow]
  norm_num
  linarith only [log_two_lt_d9]

theorem Ready.model (h : Ready X k d) (hh : AP.sizes X H) (ht : T∈targets X)
    (hb : Band a b) :
    0≤(box X k d H a b).model (AP.start T H+2) ∧
    (box X k d H a b).model (AP.start T H+2)≤weightBound a b (10/log X)/log X * H := by
  have hL := h.size
  have hx : 1≤(X:ℝ) := Nat.one_le_cast.mpr h.big
  have hx' : 0<(X:ℝ) := by linarith
  have hl : 0<log X := by linarith
  obtain ⟨ht₁,ht₂⟩ := target_inv ht
  have hk := hh.1
  have hd := hh.2.1
  have ht₃ : (X:ℝ)/2≤(AP.start T H+2:ℕ) := by
    apply (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast (by unfold AP.start;omega : X≤2*(AP.start T H+2))
  have ht₄ : ((AP.start T H+2+H:ℕ):ℝ)≤2*(X:ℝ) := by
    exact_mod_cast (by unfold AP.start;omega : AP.start T H+2+H≤2*X)
  have hu : 2<4*(X:ℝ)^b := by
    linarith only [one_le_rpow hx (by linarith [hb.le,hb.low] : 0≤b)]
  have hu' : log (4*(X:ℝ)^b)≤b*log X+2 := by
    rw [log_mul (by norm_num) (by positivity),log_rpow hx']
    linarith only [log_four]
  apply volume_bound (L:=log X) h.two (h.range hb.low b).floor hu (by omega)
  · refine le_trans ?_ (log_le_log (by positivity) ht₃)
    rw [log_div hx'.ne' (by norm_num)]
    linarith only [log_two_lt_d9]
  · refine (log_le_log (by positivity) ht₄).trans ?_
    rw [log_mul (by norm_num) hx'.ne']
    linarith only [log_two_lt_d9]
  · exact div_nonneg (hb.nonneg (by positivity)
      ((div_le_iff₀ hl).mpr (by linarith only [hL]))) hl.le
  intro t ht₅ ht₆
  refine hb.profile hL ht₅ ht₆ _ ?_ ?_ ?_ <;> intro x hx₁ <;>
    refine ⟨le_trans ?_ hx₁.1,hx₁.2.le.trans hu'⟩
  · change a*log X-2≤log ((X:ℝ)^a/2)
    rw [log_div (by positivity) (by norm_num),log_rpow hx']
    linarith only [log_two_lt_d9]
  · rw [←log_rpow hx']
    exact log_le_log (by positivity) h.first
  rw [←log_rpow hx']
  exact log_le_log (by positivity) h.next

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnSorted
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

open StepWindowRawPrimeAssembly

def tuples (X k d : ℕ) (a b : ℝ) (m : ℕ) :=
  (atProduct (Pane.population X k (lo X k d a) (hi X b)) m).filter fun p => ∀ i,p i≤p 0

def tally (X k d : ℕ) (a b : ℝ) (m : ℕ) : ℝ := (tuples X k d a b m).card

theorem tally_pos : 0≤tally X k d a b m := Nat.cast_nonneg _

theorem tally_le (H : ℕ) : tally X k d a b m ≤ (box X k d H a b).coeff m :=
  Nat.cast_le.mpr (card_le_card (filter_subset ..))

theorem tuples_mem (h : Ready X k d) (ha : 1/3≤a) :
    p∈tuples X k d a b m ↔ (∏ i,p i)=m ∧ (∀ i,p i≤p 0) ∧
      (∀ i,(p i).Prime ∧ p i≤3*X) ∧ (X:ℝ)^a/2≤p 0 ∧ k≤p 1 ∧ d≤p 2 ∧
      (p 0:ℝ)<4*(X:ℝ)^b := by
  unfold tuples atProduct
  rw [mem_filter,mem_filter,Pane.mem_population (h.range ha b)]
  constructor
  · rintro ⟨⟨hh,ht⟩,hp⟩
    exact ⟨ht,hp,fun i => ⟨(hh i).1,(hh i).2.2.2⟩,(hh 0).2.1,
      Nat.cast_le.mp (hh 1).2.1,Nat.cast_le.mp (hh 2).2.1,(hh 0).2.2.1⟩
  rintro ⟨ht,hp,hh,h₀,h₁,h₂,hu⟩
  refine ⟨⟨fun i => ⟨(hh i).1,?_,lt_of_le_of_lt (Nat.cast_le.mpr (hp i)) hu,(hh i).2⟩,ht⟩,hp⟩
  fin_cases i
  · exact h₀
  · exact Nat.cast_le.mpr h₁
  exact Nat.cast_le.mpr h₂

theorem tally_split (h : Ready X k d) (ha : 1/3≤a) (hc : a≤c) :
    tally X k d a b m≤tally X k d a c m+tally X k d c b m := by
  unfold tally
  rw [←Nat.cast_add,Nat.cast_le]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨ht,hp,hh,h₀,h₁,h₂,hu⟩ := (tuples_mem h ha).mp hp
  rw [mem_union,tuples_mem h ha,tuples_mem h (ha.trans hc)]
  rcases lt_or_ge (p 0:ℝ) (4*(X:ℝ)^c) with he|he
  · exact Or.inl ⟨ht,hp,hh,h₀,h₁,h₂,he⟩
  exact Or.inr ⟨ht,hp,hh,by linarith only [he,Nat.cast_nonneg (α:=ℝ) (p 0)],h₁,h₂,hu⟩

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnTotal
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

def total (X H k d z : ℕ) (U : Finset ℕ) (a b : ℝ) :=
  ∑ T∈U, ∑ m∈Sw.eligible z T (Tw.height X) (AP.start T H+2) H,tally X k d a b m

theorem total_split (h : Ready X k d) (ha : 1/3≤a) (hc : a≤c) :
    total X H k d z U a b≤total X H k d z U a c+total X H k d z U c b := by
  simp only [total,←sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => tally_split h ha hc

theorem to_cross (hY : Y≤Tw.height X) (hp : Sw.Params Y z) (hs : AP.sizes X H)
    (hU : U⊆targets X) :
    total X H k d z U a b ≤ ∑ T∈U, ∑ m∈interval (AP.start T H+2) H,
      Tw.crossed (box X k d H a b) Y z T m := by
  apply sum_le_sum
  intro T ht
  let v := box X k d H a b
  have hv (n : ℕ) : 0≤v.coeff n := Nat.cast_nonneg _
  have hy : 3≤AP.start T H+2 := by
    have := target_inv (hU ht)
    have := hs.1
    have := hs.2.1
    unfold AP.start
    omega
  have hm := Tw.crossed_cap (T:=T) (H:=H) v hp hy hv
  rw [Tw.productError,add_sub_cancel] at hm
  refine le_trans (sum_le_sum fun _ _ => tally_le H) (le_trans ?_ hm)
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hv n)
  intro m h
  rw [Sw.eligible,mem_filter] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,hY.trans_lt h.2.2.2⟩

theorem sum_cross (hU : U⊆targets X) (hz : 2≤z) (hE : 0≤E)
    (hh : Pane.Held X H z k Y (lo X k d a) (hi X b) E) :
    (∑ T∈U, ∑ m∈interval (AP.start T H+2) H,Tw.crossed (box X k d H a b) Y z T m)
      - (∑ T∈U,Tw.switchedCenter (box X k d H a b) Y z T (AP.start T H+2)) ≤
      billTotal z E := by
  have hv := local_sum false hz hU hE hh Sw.shifted
    (fun T ht => Sw.shifted_ok (mem_filter.mp (hU ht)).2 z)
  have he : realMean Y (Pane.sieve Y z)=(row Y).mean true z := coeff_mean (row Y) true hz
  simp only [experiment,he,Sw.shifted_mass] at hv
  exact hv

end Turn

end ChenMoving.Bound
end
end
