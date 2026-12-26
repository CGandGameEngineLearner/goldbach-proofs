import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup059
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup052

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackSupply
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pack
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
variable {F p : ℝ} {Y T : ι → ℕ}
open Chart Chart.Packet

theorem Flexible.few (h : ScaleData s X H Z D) (hs : s.Ultra)
    (hf : Flexible s D W F) : Few s X Z D W := by
  intro P l t ha ht
  apply grant hs hf h ha
  intro J N d hn hj hd h₁ h₂ r hr hx c hc hg
  have hu : r.Ultra := by unfold Scale.Ultra;rw [hr];exact hs
  exact Cut.prime hu ⟨hx,by rw [hr];exact ht⟩ hc hg

theorem Flexible.cubes (h : ScaleData s X H Z D) (hs : s.Ultra)
    (hf : Flexible s D W F) : Cubes s X Z D W := by
  intro P l t ha ht
  apply grant hs hf h ha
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
  apply exchange (triangle hp hq hm (by simpa using ha) (by simpa using hb) (by simpa using he)
    hl hu hc hgap)
  exact Eventually.of_forall fun _ g => (Packet.cubes _ _ g).symm


variable {s : Scale ℕ} {X H Z D : ℕ → ℕ} {W : ℕ → ℕ → ℝ}

theorem Flexible.primes (h : ScaleData s X H Z D) (hs : s.l=atTop)
    (hf : Flexible s D W F) : Tested s X H Z D (fun i => vM (H i)) 0 false W :=
  prime_test h (reduce_direct hs h (fun _ hu ht => (hf.restrict ht).few (h.finer ht) hu))

theorem Flexible.products (h : ScaleData s X H Z D) (hs : s.l=atTop)
    (hf : Flexible s D W F) :
    Tested s X H Z D (fun i => triples (3*X i) (D i) (H i)) 2 true W :=
  triple_test h (reduce_triple hs h (fun _ hu ht => (hf.restrict ht).cubes (h.finer ht) hu))

end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackPad
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pack

def pad (Y : ℕ) (w : ℕ → ℝ) (d : ℕ) := if d≤Y then w d else 0

variable {Y D d T z : ℕ} {w : ℕ → ℝ} {v : Weight} {σ : Bool}

theorem pad_bounded (h : bounded z Y w 2) : bounded z D (pad Y w) 2 := by
  refine ⟨h.1,?_⟩
  intro d hd
  by_cases he : d≤Y
  · rw [pad,ite_eq_left he]
    exact h.2 d (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,he⟩)
  simp [pad,he]

theorem pad_live (h : Y≤D) : live D (pad Y w)=live Y w := by
  ext j
  by_cases hj : j≤Y
  · simp [live,pad,hj,hj.trans h]
  simp [live,pad,hj]

theorem pad_mean (h : Y≤D) : realMean D (pad Y w)=realMean Y w := by
  unfold realMean
  have hg : (Icc 1 Y).filter (fun d => (2:ℕ).Coprime d) ⊆
      (Icc 1 D).filter (fun d => (2:ℕ).Coprime d) :=
    filter_subset_filter _ (Icc_subset_Icc_right h)
  rw [←sum_subset hg]
  · refine sum_congr rfl ?_
    intro d hd
    rw [pad,ite_eq_left (mem_Icc.mp (mem_filter.mp hd).1).2]
  · intro d hd he
    rw [pad,ite_eq_right,zero_mul]
    exact fun hu => he (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp
      (mem_filter.mp hd).1).1,hu⟩,(mem_filter.mp hd).2⟩)

theorem pad_trial (h : Y≤D) :
    experiment σ v D (pad Y w)=experiment σ v Y w := by
  have he : raw σ D (pad Y w)=raw σ Y w := by
    ext n
    rw [raw_sum,raw_sum,pad_live h]
    refine sum_congr rfl ?_
    intro d hd
    rw [pad,ite_eq_left (mem_Icc.mp (mem_filter.mp hd).1).2]
  rw [experiment,experiment,he,pad_mean h]

theorem pad_cut (h : Y≤D) (ha : Across Y z w) :
    Cutoff D Y (pivot Y) (pad Y w) := by
  intro d hd
  rw [pad_live h] at hd
  exact ⟨(mem_Icc.mp (mem_filter.mp hd).1).2,fun R S hr ht hs hy => ha R S hr ht hs hy d hd⟩

end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackDistribution
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pack
open Mellin
variable {s : Scale ℕ} {X H Z D Y T : ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    {F p : ℝ} {L : ℕ → ℝ}


structure Plan (s : Scale ℕ) (Y T Z : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (F p : ℝ) : Prop where
  level : Count s Y F
  cutoff : Count s T p
  small : F<4/9
  lo : 0≤p
  hi : p<1/3
  valid : ∀ᶠ i in s.l,bounded (Z i) (Y i) (W i) 2 ∧ Cutoff (Y i) (Y i) (T i) (W i)

namespace Plan
variable (h : Plan s Y T Z W F p)
include h

theorem below (a : ScaleData s X H Z D) : ∀ᶠ i in s.l,Y i≤D i :=
  h.level.le a.divisor (h.small.trans (by norm_num [d0]))

theorem flexible (a : ScaleData s X H Z D) : Flexible s D (fun i => pad (Y i) (W i)) F := by
  refine ⟨h.small,p,Y,T,h.lo,h.hi,h.level,h.cutoff,?_⟩
  filter_upwards [h.valid,h.below a] with i hi hl
  intro j hj
  rw [pad_live hl] at hj
  exact hi.2 j hj

theorem direct (a : ScaleData s X H Z D) (hs : s.l=atTop) (hl : Rate s L 1) :
    ∀ᶠ i in s.l,held (targets (X i)) (experiment false (vM (H i)) (Y i) (W i))
      (Z i) (H i) (offset (H i) 0) (H i*L i) := by
  have he := a.delivery hl (a.regular.mono fun _ hi => hi.1)
    (h.valid.mono fun _ hi => pad_bounded hi.1) ((h.flexible a).primes a hs)
  filter_upwards [he,h.below a] with i hi hv
  rw [pad_trial hv] at hi
  exact hi

theorem swapped (a : ScaleData s X H Z D) (hs : s.l=atTop) (hl : Rate s L 1) :
    ∀ᶠ i in s.l,held (targets (X i))
      (experiment true (triples (3*X i) (D i) (H i)) (Y i) (W i))
      (Z i) (H i) (offset (H i) 2) (H i*L i) := by
  have he := a.delivery hl (a.regular.mono fun _ hi => hi.2)
    (h.valid.mono fun _ hi => pad_bounded hi.1) ((h.flexible a).products a hs)
  filter_upwards [he,h.below a] with i hi hv
  rw [pad_trial hv] at hi
  exact hi
end Plan

end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackUniform
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pack
open Mellin Real Topology

def Control (X H Z Y : ℕ) (W : ℕ → ℝ) (E : ℝ) :=
  held (targets X) (experiment false (vM H) Y W) Z H (offset H 0) E ∧
  held (targets X) (experiment true (triples (3*X) (height X) H) Y W) Z H (offset H 2) E

variable {F p : ℝ}

def Range (F p e : ℝ) (X : ℕ) :=
  ∀ H z : ℕ,sizes X H → 2≤z → (z:ℝ)≤(X:ℝ)^e → ∀ W : ℕ → ℝ,
  bounded z (powerFloor X F) W 2 →
    Cutoff (powerFloor X F) (powerFloor X F) (powerFloor X p) W →
    Control X H z (powerFloor X F) W (H*(X:ℝ)^(1-e))

theorem power {ι : Type*} {s : Scale ι} {X : ι → ℕ} (hx : Count s X 1)
    (hF : 0≤F) : Count s (fun i => powerFloor (X i) F) F := by
  refine ((hx.rate.real F).adjust (mul_one _)).floor ?_
  filter_upwards [hx.pos] with i hi
  exact one_le_rpow (Nat.one_le_cast.mpr hi) hF

theorem uniform (h₁ : 0≤F) (h₂ : F<4/9) (hp : 0≤p) (hp' : p<1/3) :
    ∃ e : ℝ,0<e ∧ ∀ᶠ X in atTop,Range F p e X := by
  by_contra he
  have ha (i : ℕ) :
      ∃ (X H z : ℕ) (W : ℕ → ℝ),i+1≤X ∧ sizes X H ∧ 2≤z ∧ (z:ℝ)≤(X:ℝ)^(loss i) ∧
        bounded z (powerFloor X F) W 2 ∧
        Cutoff (powerFloor X F) (powerFloor X F) (powerFloor X p) W ∧
        ¬Control X H z (powerFloor X F) W (H*(X:ℝ)^(1-loss i)) := by
    have hh : ∃ᶠ X in atTop,¬Range F p (loss i) X := by
      by_contra ht
      push Not at ht
      exact he ⟨_,loss_pos i,ht⟩
    obtain ⟨X,hX,hv⟩ := (hh.and_eventually (eventually_ge_atTop (i+1))).exists
    unfold Range at hX
    push Not at hX
    obtain ⟨H,z,hs,hz,hl,W,hw,hc,hb⟩ := hX
    exact ⟨X,H,z,W,hv,hs,hz,hl,hw,hc,hb⟩
  choose X H Z W hx hr hz hz' hw hc hb using ha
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
  have a : Plan s (fun i => powerFloor (X i) F) (fun i => powerFloor (X i) p) Z W F p :=
    ⟨power hX h₁,power hX hp,h₂,hp,hp',Eventually.of_forall fun i => ⟨hw i,hc i⟩⟩
  obtain ⟨i,hv⟩ := ((a.direct h rfl ht).and (a.swapped h rfl ht)).exists
  exact hb i hv

end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothRates
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z i m)

theorem World.low (g : World s G o K R Z d b x y v z) :
    Count s (fun j => Low (G j)) b := g.sizes.row

include g h

theorem ksize : Count s (fun j => (k j).natAbs) (b-x) := by
  refine g.factors.equiv ?_
  filter_upwards [h.ord] with j hj
  rcases hj with ⟨_,hj⟩|⟨_,hj⟩ <;> simp [hj]

theorem detsize : Count s (fun j => (k j*d).natAbs) (b-x) := by
  simp only [Int.natAbs_mul]
  exact ((ksize g h).mul (const_d s g.shift)).adjust (add_zero _)

theorem detsize' : Rate s (fun j => |((k j*d:ℤ):ℝ)|) (b-x) := by
  apply (detsize g h).rate.congr
  exact Eventually.of_forall fun j => by simp

theorem regular :
    ∀ᶠ j in s.l,|((k j*d:ℤ):ℝ)| *a j<((Low (G j):ℝ)*B j)^2 := by
  apply ((detsize' g h).mul h.width).lt ((g.low.rate.mul h.t₀.rate).pow 2)
  push_cast
  linarith only [g.extra,h.high,h.low]

theorem ksmall : ∀ᶠ j in s.l,k j≠0 ∧ |k j*d|≤(Low (G j):ℤ) := by
  filter_upwards [(ksize g h).pos,(detsize g h).le g.low
    (by linarith only [g.toZone.xp])] with j hk hj
  have hh := Int.ofNat_le.mpr hj
  rw [Int.natCast_natAbs] at hh
  exact ⟨Int.natAbs_pos.mp hk,hh⟩

theorem volume_rate (hP : Count s P r) (hY : Count s Y t) (hr : 0≤r) (ht : 0≤t) :
    Count s (fun j => volume d (S j) (T j) (J j) (P j) (Y j)) (u+w+l+r+t) := by
  have hd := const_d s g.shift
  have hj := ((hd.mul hd).mul h.height).adjust (show 0+0+l=l by ring)
  exact (((((s.c 3).mul h.s₁).mul (hj.cube h.level)).mul
    (h.t₁.cube h.low)).mul ((hP.cube hr).mul (hY.cube ht))).adjust (by ring)

theorem full_rate :
    Count s (fun j => volume d (S j) (T j) (J j) (2*(G j).top)
      (2*((G j).top/(k j).natAbs+1))) (b+x+u+w+l) := by
  have hl := (g.sizes.top.div (ksize g h) (by linarith only [g.toZone.xp])).adjust
    (show b-(b-x)=x by ring)
  exact (volume_rate g h g.sizes.top.twice (hl.inc g.lo).twice
    (by linarith only [g.base]) g.lo).adjust (by ring)

theorem divisors (hA : Count s A t) :
    Count s (fun j => tau (topCap (k j) d (G j).top (S j) (T j) (J j) (A j))) 0 := by
  have hn := g.sizes.top
  have hl := hn.mul h.t₁
  have hp := hl.mul (hn.mul h.s₁)
  have hh := hA.mul (hl.twice.mul (h.height.mul hl))
  exact ((detsize g h).maximum (hp.maximum hh)).tau_rate

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothCrude
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z i m)

theorem Limit.zero (he : ∀ᶠ j in s.l, ∀ p,¬Stack (k j) d (R j) (Low (G j))
    (G j).top (F j) (S j) (B j) (T j) (J j) (Z j) i m p) (r : ℝ) :
    Limit s G k d R F S B T J Z i m a c r := by
  intro Y t _ _
  filter_upwards [he] with j hj
  intro U hu
  have hz : U=∅ := eq_empty_of_forall_notMem (fun p hp => hj _ (hu _ hp))
  simp [hz,pairs]

include g h

theorem crude (hh : 0<2/3-b-x-u-w) :
    Limit s G k d R F S B T J Z i m a c (priceAt b x u w l z) := by
  intro Y t ht hy
  let Q (j) := ⌈a j/((Low (G j):ℝ)*B j*F j)+1⌉₊
  have hm := (g.low.rate.mul h.t₀.rate).mul h.s₀.rate
  have hQ : Count s Q (b-1/3) :=
    ((h.width.div hm).adjust (show 2*b+u+w-1/3-(b+w+u)=b-1/3 by ring)).integer
      (sub_nonneg.mpr g.base)
  have hx : b-1/3≤b-x := by linarith only [g.base,h.lo,h.low,hh]
  have hr := reach_rate hQ.twice (ksize g h) hx
  have hd := (detsize g h).tau_rate
  have hv := hd.mul (volume_rate g h hQ hr (sub_nonneg.mpr g.base) le_rfl)
  have hs := (hv.mul (hd.mul (full_rate g h))).le hy (by
    unfold priceAt at ht
    linarith only [h.paid hh,h.crossing,ht,g.base,g.zp])
  have hd' : d≠0 := abs_pos.mp (by rw [g.shift];norm_num)
  filter_upwards [ksmall g h,hm.pos,hs,g.low.pos,h.s₀.pos,h.t₀.pos,
    h.width.pos,h.angle.pos] with j hk hp hs hl hf hb ha hc
  have hq : a j ≤ (Q j:ℝ)*Low (G j)*B j*F j := by
    rw [mul_assoc (Q j:ℝ),mul_assoc (Q j:ℝ)]
    exact (div_le_iff₀ hp).mp (ceil_large _)
  intro U hu
  exact (Chisel.crude hk.1 hd' (tau_bound _ _ le_rfl) hl hf hb hq
    (fun p hp => (hu _ hp).1) ha hc).trans hs

omit g in
theorem abandon (hi : i=0) (hm : m=0) (hp : 0<u ∨ 0<w) :
    Limit s G k d R F S B T J Z i m a c (priceAt b x u w l z) := by
  subst i m
  apply Limit.zero
  rcases hp with hh|hh
  · filter_upwards [(s.c 1).lt h.s₀ hh] with j hj
    intro p hp
    have hs := hp.1.s₀
    have he : p.s=1 := hp.2.1
    omega
  · filter_upwards [(s.c 1).lt h.t₀ hh] with j hj
    intro p hp
    have hs := hp.1.t₀
    have he : p.t=1 := hp.2.2
    omega

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothTerminal
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z i m)

include g

theorem radius (hx : 2/3-b-x≤0) :
    ∃ t : ℝ,2/3-x≤t ∧ Rate s (fun j => (Pin.radius (Chisel.base (G j)) o:ℝ)) t := by
  cases o
  · refine ⟨b,by linarith,g.sizes.row.rate.congr ?_⟩
    exact Eventually.of_forall fun j => by
      simp only [Pin.radius,Bool.false_eq_true,if_false,Chisel.base,mul_one]
      simp [(G j).pr.le]
  · refine ⟨v,g.ang rfl,g.sizes.down.rate.congr ?_⟩
    exact Eventually.of_forall fun j => by
      simp only [Pin.radius,if_true,Chisel.base]
      simp [(G j).pv.le]

theorem allowance (hx : 2/3-b-x≤0)
    (ha : Rate s a (2*b-1/3)) (hc : Rate s c (2/3-b-x)) :
    ∃ Q : ι → ℕ,Count s Q 0 ∧ ∀ᶠ j in s.l,
      a j≤(Q j:ℝ)*((G j).K*(G j).R:ℤ) ∧
      c j*((G j).top:ℝ)^2≤(Q j:ℝ)*((G j).R*Pin.radius (Chisel.base (G j)) o:ℤ) := by
  obtain ⟨r,hr,hq⟩ := radius g hx
  have hw : Rate s (fun j => ((G j).K:ℝ)) (b-1/3) :=
    g.sizes.up.rate.congr (Eventually.of_forall fun j => by simp [(G j).pk.le])
  have hy : Rate s (fun j => ((G j).R:ℝ)) b :=
    g.sizes.row.rate.congr (Eventually.of_forall fun j => by simp [(G j).pr.le])
  have h₁ := hw.mul hy
  have h₂ := hy.mul hq
  have ht := ha.div h₁
  have hu := (hc.mul (g.sizes.top.rate.pow 2)).div h₂
  have hh := (ht.maximum hu).adjust (show max (2*b-1/3-(b-1/3+b))
    (2/3-b-x+(2:ℕ)*b-(b+r))=0 by push_cast;rw [max_eq_left (by linarith)];ring)
  refine ⟨_,hh.integer le_rfl,?_⟩
  filter_upwards [h₁.pos,h₂.pos] with j hj hm
  rw [Int.cast_mul,Int.cast_mul]
  constructor
  · exact (div_le_iff₀ hj).mp ((le_max_left ..).trans (ceil_large _))
  · exact (div_le_iff₀ hm).mp ((le_max_right ..).trans (ceil_large _))

theorem terminal_cost (hJ : Count s J 0) (hP : Count s P 0) 
    (hq : Count s (fun j => Pin.quote (G j) o (K j) d (D j)) (2*b+min 0 (x-1/3))) :
    Count s (fun j => Pin.gridCost (Chisel.base (G j)) o (K j) d (D j)
      (d.natAbs*J j) (P j)) (2*b+min 0 (x-1/3)) := by
  have hl : Count s (fun j => (Chisel.base (G j)).labelBound) 0 :=
    g.sizes.amp.equiv (Eventually.of_forall fun j => by simp [Grid.labelBound,Chisel.base])
  have hj := ((const_d s g.shift).mul hJ).adjust (show (0:ℝ)+0=0 by ring)
  exact ((((hl.cube le_rfl).mul (hj.cube le_rfl)).pow 2).mul hq |>.mul
    ((hP.cube le_rfl).pow 3)).adjust (by simp)

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothStop
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z i m)

include g h

theorem finish (hi : i=0) (hh : 2/3-b-x-u-w≤0) :
    Limit s G k d R F S B T J Z i m a c (priceAt b x u w l z) := by
  subst i
  have hm : m=0 := by
    have := g.ultra.ne
    obtain ⟨j,hj⟩ := h.ord.exists
    unfold order at hj
    omega
  subst m
  rcases lt_or_eq_of_le h.lo with hu|hu
  · intro Y t hY ht
    exact abandon (G:=G) (d:=d) (R:=R) (Z:=Z) h rfl rfl (.inl hu) hY ht
  rcases lt_or_eq_of_le h.low with hw|hw
  · intro Y t hY ht
    exact abandon (G:=G) (d:=d) (R:=R) (Z:=Z) h rfl rfl (.inr hw) hY ht
  subst u w
  have he := h.stop rfl
  rw [max_eq_left hh] at he
  have hz := le_antisymm he h.level
  subst l
  simp only [sub_zero] at hh
  obtain ⟨D,hD,hq,hD'⟩ := g.standard
  obtain ⟨Q,hQ,hv⟩ := allowance g hh (h.width.adjust (by ring)) (h.angle.adjust (by ring))
  intro Y t ht hy
  have hq' := (terminal_cost g h.height hQ hq).le hy (by
    unfold priceAt at ht
    linarith only [g.zp,ht,min_le_left (0:ℝ) (x-1/3)])
  have hd : d≠0 := abs_pos.mp (by rw [g.shift];norm_num)
  filter_upwards [h.ord,g.factors.pos,g.roots.pos,hq',hD',hv,regular g h,
    h.width.pos,h.angle.pos] with j hj hk hr hq ho hv hm ha hc
  have he : k j=(K j:ℤ) := hj.resolve_right (fun h => by omega) |>.2
  rw [he] at hm ⊢
  intro U hu
  exact (Chisel.last (Int.natCast_pos.mpr hk) hd (Int.natCast_pos.mpr hr) ho hv.1 hv.2
    hm ha hc U hu).trans hq

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothNext
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

theorem div_up (hF : Count s F u) (hA : Count s A e) (hh : e≤u) :
    Count s (fun j => F j/A j+1) (u-e) := by
  rcases hh.eq_or_lt with h|h
  · exact (reach_rate hF hA h.ge).adjust (by rw [h,sub_self])
  exact (hF.div hA h).inc (sub_nonneg.mpr h.le)

theorem div_down (hF : Count s F u) (hA : Count s A e) (hh : e≤u) :
    Count s (fun j => max 1 (F j/A j)) (u-e) := by
  rcases hh.eq_or_lt with h|h
  · apply (s.c 1).rate.squeeze (reach_rate hF hA h.ge).rate
      (Eventually.of_forall fun j => Nat.cast_le.mpr (le_max_left ..))
      (Eventually.of_forall fun j => Nat.cast_le.mpr (max_le (Nat.succ_pos _) (Nat.le_succ _))) |>.adjust
    rw [h,sub_self]
  exact ((s.c 1).maximum (hF.div hA h)).adjust (max_eq_right (sub_nonneg.mpr h.le))

def increment (b x u w e : ℝ) := max 0 (e+(2/3-b-x-u-w))

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z (i+1) m)

include h

theorem next_stage (hc : 2/3-b-x-u-w≤0) (h₁ : 0≤e) (h₂ : e≤u)
    (h₃ : e≤z) (ha : Count s A e) (hp : Count s P (increment b x u w e)) :
    Stage s K (fun j => -k j) B T (fun j => max 1 (F j/(A j*2)))
      (fun j => S j/A j+1) P (fun j => a j/A j) (fun j => (A j*2:ℕ)*c j)
      b x y w (u-e) (increment b x u w e) z m i := by
  have hh := (ha.mul (s.c 2)).adjust (add_zero _)
  have hq : 2/3-b-x-w-(u-e)=e+(2/3-b-x-u-w) := by ring
  have hx : 0≤ increment b x u w e := le_max_left ..
  refine ⟨?_,h.t₀,h.t₁,div_down h.s₀ hh h₂,div_up h.s₁ ha h₂,hp,
    (h.width.div ha.rate).adjust (by ring),(hh.rate.mul h.angle).adjust hq.symm,
    h.low,sub_nonneg.mpr h₂,h.hi,by linarith only [h.high,h₁],hx,
    by linarith only [h₃,hc],?_,fun _ => by rw [hq];exact le_rfl⟩
  · filter_upwards [h.ord] with j hj
    unfold order at *
    rcases hj with ⟨he,hk⟩|⟨he,hk⟩
    · exact Or.inr ⟨he.symm,by rw [hk]⟩
    · exact Or.inl ⟨by omega,by rw [hk,neg_neg]⟩
  intro ht
  rw [hq] at ht ⊢
  exact (max_eq_right ht.le).le

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothPrice
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z i m)

def fee (b x u w l z : ℝ) :=
  priceAt b x u w (if 2/3-b-x-u-w≤0 then l else 0) z

theorem crossing_fee (b x u w e z : ℝ) :
    fee b x w (u-e) (increment b x u w e) z=priceAt b x w (u-e) 0 z := by
  unfold fee increment
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  rfl

include g h

theorem crossing (hh : 0<2/3-b-x-u-w) :
    Limit s G k d R F S B T J Z i m a c (priceAt b x u w 0 z) := by
  intro Y t ht hy
  let Q (j) := ⌈a j/((Low (G j):ℝ)*B j*F j)+1⌉₊
  have hm := (g.low.rate.mul h.t₀.rate).mul h.s₀.rate
  have hQ : Count s Q (b-1/3) :=
    ((h.width.div hm).adjust (show 2*b+u+w-1/3-(b+w+u)=b-1/3 by ring)).integer
      (sub_nonneg.mpr g.base)
  have hx : b-1/3≤b-x := by linarith only [g.base,h.lo,h.low,hh]
  have hr := reach_rate hQ.twice (ksize g h) hx
  have hd := (detsize g h).tau_rate
  have hv := hd.mul (volume_rate g h hQ hr (sub_nonneg.mpr g.base) le_rfl)
  have hs := (hv.mul (hd.mul (full_rate g h))).le hy (by
    unfold priceAt at ht
    linarith only [h.paid hh,h.crossing,ht,g.base,g.zp])
  have hd' : d≠0 := abs_pos.mp (by rw [g.shift];norm_num)
  filter_upwards [ksmall g h,hm.pos,hs,g.low.pos,h.s₀.pos,h.t₀.pos,
    h.width.pos,h.angle.pos] with j hk hp hs hl hf hb ha hc
  have hq : a j ≤ (Q j:ℝ)*Low (G j)*B j*F j := by
    rw [mul_assoc (Q j:ℝ),mul_assoc (Q j:ℝ)]
    exact (div_le_iff₀ hp).mp (ceil_large _)
  intro U hu
  exact (Chisel.crude hk.1 hd' (tau_bound _ _ le_rfl) hl hf hb hq
    (fun p hp => (hu _ hp).1) ha hc).trans hs

theorem layer (hA : Count s A e) (hD : Count s D 0) (hY : Count s Y t)
    (he : 0≤e) (he' : e≤z)
    (ht : priceAt b x w (u-e) 0 z<t) :
    Count s (fun j => layerCost (k j) d (G j).top (S j) (T j) (J j)
      (A j*2) (D j) (Y j)) (e+l+t) := by
  have hd := hD.twice
  have hc := ((hd.mul hd).mul hd).mul (hD.mul (full_rate g h))
  have hb := ((h.height.cube h.level).mul hd).mul (hY.mul (s.c 3125))
  have hh := (s.c 3).mul (hA.mul (s.c 2))
  refine ((hD.pow 2).mul (hh.mul (hc.add hb))).adjust ?_
  unfold priceAt at ht
  push_cast
  rw [max_eq_right (by linarith only [he',ht,g.lt])]
  ring

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothProcess
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

def Works (s : Scale ι) (G : ι → Grid) (d : ℤ) (K R Z : ι → ℕ)
    (b x y z : ℝ) (i m : ℕ) :=
  ∀ {k : ι → ℤ} {F S B T J : ι → ℕ} {a c : ι → ℝ} {u w l : ℝ},
    Stage s K k F S B T J a c b x y u w l z i m →
      Limit s G k d R F S B T J Z i m a c (fee b x u w l z)

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z (i+1) m)
include g h

theorem process (hc : 2/3-b-x-u-w≤0)
    (h₁ : 0≤e) (h₂ : e≤u) (h₃ : e≤z) (ha : Count s A e)
    (ih : Works s G d K R Z b x y z m i) (hy : Count s Y t) (ht : priceAt b x u w l z<t) :
    ∀ᶠ j in s.l,Branch (k j) d (R j) (Low (G j)) (G j).top (F j) (S j)
      (B j) (T j) (J j) (Z j) i m (A j) (a j) (c j) (Y j) := by
  have hw := ((ha.mul (s.c 2)).adjust (add_zero _)).rate.mul h.angle
  let P (j) := ⌈2+((A j*2:ℕ):ℝ)*c j+1⌉₊
  have hp : Count s P (increment b x u w e) :=
    ((s.fixed (by norm_num : (0:ℝ)<2)).add hw).integer (le_max_left ..)
  have ha' := next_stage h hc h₁ h₂ h₃ ha hp
  obtain ⟨t',ht',ht''⟩ := exists_between
    (show priceAt b x w (u-e) 0 z<t-e-l by unfold priceAt at ht ⊢;linarith only [ht])
  have ht₀ : 0≤t' := by
    unfold priceAt at ht'
    linarith only [ht',g.base,h.low,h₂,h₁,g.zp]
  have hy' := (s.rpower t').integer ht₀
  have hh := ih ha' (by rw [crossing_fee];exact ht') hy'
  have hd := divisors g h (ha.mul (s.c 2))
  have hg := (layer g h ha hd hy' h₁ h₃ ht').le hy (by linarith only [ht''])
  have hd' : d≠0 := abs_pos.mp (by rw [g.shift];norm_num)
  filter_upwards [hh,hg,ksmall g h,regular g h,ha.pos,h.width.pos,h.angle.pos] with
    j hh hg hk hr ho hv hc
  intro U f hu
  exact (next_layer hk.1 hd' hk.2 ho hv hc (ceil_large _) hr
    (tau_bound _) hu hh).trans hg

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothIterate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {o : Bool} {d : ℤ}
    {K R F S B T J Z P Y D A W : ι → ℕ} {k : ι → ℤ} {i m : ℕ} {a c : ι → ℝ}
    {b x y u v w z l r e t : ℝ}

variable (g : World s G o K R Z d b x y v z)
  (h : Stage s K k F S B T J a c b x y u w l z (i+1) m)

include g

theorem length_small (S : ι → ℕ) :
    Count s (fun j => Chisel.length (min (S j) (Z j))) 0 := by
  apply (s.c 1).rate.squeeze (g.chunk.log2 1).rate
  · exact Eventually.of_forall fun _ => Nat.cast_le.mpr (Nat.succ_pos _)
  exact Eventually.of_forall fun _ => Nat.cast_le.mpr
    (Nat.succ_le_succ (Nat.log_mono_right (min_le_right ..)))

include h in
theorem recurse (hc : 2/3-b-x-u-w≤0)
    (ih : Works s G d K R Z b x y z m i) :
    Limit s G k d R F S B T J Z (i+1) m a c (priceAt b x u w l z) := by
  intro Y t ht hy
  obtain ⟨t',ht',ht''⟩ := exists_between ht
  have ht₀ : 0≤t' := by
    unfold priceAt at ht'
    linarith only [ht',g.base,h.low,h.lo,h.level,g.zp]
  let Y' (j) := ⌈s.X j^t'+1⌉₊
  have hy' : Count s Y' t' := (s.rpower _).integer ht₀
  have hg := (((length_small g S).pow 2).mul hy').le hy (by simpa using ht'')
  let U (j) := range (Chisel.length (min (S j) (Z j)))
  have ha : ∀ᶠ j in s.l,∀ q∈U j,
      Branch (k j) d (R j) (Low (G j)) (G j).top (F j) (S j)
        (B j) (T j) (J j) (Z j) i m (2^q) (a j) (c j) (Y' j) := by
    apply every g.ultra
    intro q hq
    have hh : ∀ᶠ j in s.l,2^q j≤ min (S j) (Z j) := by
      filter_upwards [h.s₁.pos,g.chunk.pos,hq] with j hj hz hq
      have hl : q j≤Nat.log 2 (min (S j) (Z j)) := Nat.le_of_lt_succ (mem_range.mp hq)
      exact (Nat.pow_le_pow_right (by decide : 0<2) hl).trans
        (Nat.pow_log_le_self _ (lt_min hj hz).ne')
    obtain ⟨e,h₁,h₂,hA⟩ := g.ultra.between (v:=fun j => ((2^q j:ℕ):ℝ))
      (s.c 1).rate h.s₁.rate (Eventually.of_forall fun j =>
        Nat.cast_le.mpr (Nat.one_le_pow _ _ (by decide)))
      (hh.mono fun _ h => Nat.cast_le.mpr (h.trans (min_le_left ..)))
    have h₃ := g.ultra.order hA g.chunk.rate
      (hh.mono fun _ h => Nat.cast_le.mpr (h.trans (min_le_right ..)))
    exact process g h hc h₁ h₂ h₃ (hA.cast) ih hy' ht'
  filter_upwards [ha,hg] with j ha hg
  intro U hu
  exact (Chisel.split ha U hu).trans hg

theorem iterate (n : ℕ) : ∀ i m, i+m=n → Works s G d K R Z b x y z i m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i m hn k F S B T J a c u w l h Y t ht hy
    rcases le_or_gt (2/3-b-x-u-w) 0 with hc|hc
    · rw [fee,if_pos hc] at ht
      cases i with
      | zero => exact finish g h rfl hc ht hy
      | succ i => exact recurse g h hc (ih (m+i) (by omega) m i rfl) ht hy
    · rw [fee,if_neg hc.not_ge] at ht
      exact crossing g h hc ht hy

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothAperture
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Smooth
open Chisel

variable {G : Grid} {o : Bool} {k d R : ℤ} {Z C α β L h δ : ℝ} {p q : Lift} {t u : Chart}
  {B N J M D P Y i n : ℕ}

def lateral (G : Grid) (B : ℕ) := (((B:ℤ)*(G.K*G.R*G.S)*G.S:ℤ):ℝ)
def crossMax (G : Grid) (B : ℕ) (k : ℤ) := (((B:ℤ)*|k| *G.R^2:ℤ):ℝ)/(G.K:ℝ)^2
def depth (G : Grid) (B : ℕ) (k : ℤ) :=
  (crossMax G B k+2*|(k:ℝ)|)/(lowD G:ℝ)^2

theorem low (G : Grid) : 0<(lowD G:ℝ) := by exact_mod_cast mul_pos G.pr G.ps

theorem wedge (hp : Lift.Inside G k p) (hq : Lift.Inside G k q)
    (hc : Sharp G k B p q) :
    |Chisel.θ p-Chisel.θ q|≤crossMax G B k/(lowD G:ℝ)^2 := by
  have hl : (lowD G:ℝ)^2 ≤ (p.a:ℝ)*q.a := by
    rw [sq]
    exact_mod_cast mul_le_mul (lowA hp) (lowA hq) (mul_pos G.pr G.ps).le hp.toData.pa.le
  have hx : |(Lift.cross (p,q):ℝ)|≤crossMax G B k := by
    apply (le_div_iff₀ (pow_pos (show 0<(G.K:ℝ) by exact_mod_cast G.pk) 2)).mpr
    exact_mod_cast (show |Lift.cross (p,q)| *G.K^2≤(B:ℤ)*|k| *G.R^2 from hc)
  rw [Chisel.wedge hp.toData hq.toData]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (low G) 2) hl).trans
    (div_le_div_of_nonneg_right hx (pow_pos (low G) 2).le)

theorem end_shift (hp : Lift.Inside G k p) :
    |φ p-Chisel.θ p|≤|(k:ℝ)|/(lowD G:ℝ)^2 := by
  have hl : (lowD G:ℝ)^2 ≤ Chisel.mid p := by
    rw [sq,Chisel.mid]
    have hb : lowD G≤p.b := mul_le_mul hp.vr hp.ss G.ps.le hp.v.le
    exact_mod_cast mul_le_mul (lowA hp) hb (mul_pos G.pr G.ps).le hp.toData.pa.le
  rw [phase hp.toData,add_sub_cancel_left,abs_div,abs_of_pos ((pow_pos (low G) 2).trans_le hl)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (low G) 2) hl

theorem angle (hp : Lift.Inside G k p) (hq : Lift.Inside G k q)
    (hc : Sharp G k B p q) :
    |Chisel.θ p-Chisel.θ q|≤depth G B k ∧ |φ p-φ q|≤depth G B k := by
  have hm := wedge hp hq hc
  have ht := end_shift hp
  have hu := end_shift hq
  unfold depth
  rw [add_div,mul_div_assoc]
  have hl := (abs_nonneg _).trans ht
  refine ⟨hm.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [abs_le] at ht hu hm ⊢
  constructor <;> linarith only [hm,ht,hu]

end Smooth
end Tower

end ChenMoving.Mellin
end
end
