import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup061
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup060
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup056

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainLift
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
namespace Grain
open ChenMoving.Box.Chisel
open Mellin Rect
variable {ι : Type*} {s : Scale ι} {D X H Z R S J N : ι → ℕ} {W : ι → ℕ → ℝ}
  {E : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}
  {A P : ι → ℝ} {b d u ξ x y ρ τ : ℝ}
variable {n : ℕ} {F e α z : ℝ} {T Y : ι → ℕ}

theorem merge (h : ∀ᶠ i in s.l,Good n (Z i) (V i) (R i) (S i)) (hr : Count s R ρ)
    (hs : Count s S τ)
    (ht : ∀ j : ι → ℕ × ℕ,(∀ᶠ i in s.l,j i∈bins (R i) ×ˢ bins (S i)) →
      Goal s E (fun i => cells n (Z i) (R i) (S i) (V i) (j i)) σ N A P) :
    Goal s E V σ N A P := by
  let q := fun i j => II (E i) (cells n (Z i) (R i) (S i) (V i) j) σ (s.X i) (mesh (N i)) (A i) (P i)
  have hG : Count s (fun i => (bins (R i) ×ˢ bins (S i)).card) 0 := by
    simp only [bins,card_product,card_range]
    exact ((hr.log2 1).mul (hs.log2 1)).adjust (add_zero _)
  have hn := hG.pos.mono fun i hi => card_pos.mp hi
  obtain ⟨b,B,hb,hB,hq⟩ := Economy.every (q:=q) hn
    (fun _ _ _ _ h hh F a z w hz hw hf ha => (hh F a z w hz hw hf ha).trans h) ht
  refine ⟨_,_,by simpa using hb,hG.rate.mul hB,?_⟩
  filter_upwards [h,hq] with i hi hh using combine hi hh

def Handles (n : ℕ) (Z : ι → ℕ) (s : Scale ι) (σ : Bool) (b d u ρ τ : ℝ) :=
  ∀ {E : ι → Domain} {V : ι → Finset ℕ} {N : ι → ℕ} {A P : ι → ℝ}
      {Q : ι → Factors} {x y : ℝ},
    0≤x → x≤ρ → 0≤y → y≤τ → x+y=d →
      Work s E V σ N A P b u → Split s V Q x y →
      (∀ᶠ i in s.l,∀ j∈V i,Chunks (Z i) n ((Q i).right j)) → Goal s E V σ N A P

theorem accept (hu : s.Ultra) (h : ∀ᶠ i in s.l,Good n (Z i) (V i) (R i) (S i))
    (hr : Count s R ρ) (hs : Count s S τ)
    (hw : Work s E V σ N A P b u) (hl : Rect.Level s V d)
    (hc : Handles n Z s σ b d u ρ τ) : Goal s E V σ N A P := by
  apply merge h hr hs
  intro j hj
  let U := fun i => cells n (Z i) (R i) (S i) (V i) (j i)
  let Q := fun i => parts n (Z i) (R i) (S i) (j i)
  rcases hu.either (fun i => (U i).Nonempty) with hn|hn
  · obtain ⟨x,hx,h₁,hk⟩ := dyadic (J:=fun i => (j i).1) hu hr
      (hj.mono fun i hi => (mem_product.mp hi).1)
    obtain ⟨y,hy,h₂,hm⟩ := dyadic (J:=fun i => (j i).2) hu hs
      (hj.mono fun i hi => (mem_product.mp hi).2)
    have ht : Split s U Q x y := ⟨h.mono (fun i hi => hi.valid (j i)),hk,
      (hk.mul (s.c 2)).adjust (add_zero _),hm,(hm.mul (s.c 2)).adjust (add_zero _)⟩
    obtain ⟨hw',hl'⟩ := smaller (U:=U) (fun _ => filter_subset _ _) hw hl
    apply hc hx h₁ hy h₂ (total hu ht hl' hn) hw' ht
    filter_upwards [h] with i hi k hk
    have hk' := (mem_filter.mp hk).1
    exact (chosen (hi.pack k hk') (hi.pos k hk')).2.2.2.2.2
  · exact empty hn

def Cutoff (n Z D Y T : ℕ) (w : ℕ → ℝ) :=
  ∀ j∈live D w,j≤Y ∧
    ∀ R S,1≤R → T≤R → 1≤S → Y≤R*S → room n Z j R S

theorem can_pack (h : ∀ᶠ i in s.l,Cutoff n (Z i) (D i) (Y i) (T i) (W i))
    (hy : Count s Y F) (ht : Count s T α)
    (ha : 0≤α) (hρ : α<ρ) (he : ρ<F) (J : ι → ℕ) :
    ∃ R S : ι → ℕ, Count s R ρ ∧ Count s S (F-ρ) ∧
      ∀ᶠ i in s.l,Good n (Z i) (group (D i) (W i) (J i)) (R i) (S i) := by
  let R := fun i => ⌈s.X i^ρ+1⌉₊
  let S := fun i => Y i/R i+1
  have hr : Count s R ρ := (s.rpower _).integer (ha.trans hρ.le)
  have hs : Count s S (F-ρ) := ((hy.div hr he).add (s.c 1)).adjust
    (max_eq_left (by linarith))
  refine ⟨R,S,hr,hs,?_⟩
  filter_upwards [h,hr.pos,ht.le hr hρ] with i h hr ht
  have hh : Y i≤R i*S i := by
    unfold S
    rw [Nat.mul_succ]
    have hu := Nat.mod_add_div (Y i) (R i)
    have hq := Nat.mod_lt (Y i) hr
    omega
  exact ⟨fun _ hj => (h _ (group_sub _ hj)).2 _ _ hr ht (Nat.succ_pos _) hh,
    fun _ hj => (mem_Icc.mp (mem_filter.mp (group_sub _ hj)).1).1,
    fun _ hj => (mem_filter.mp (group_sub _ hj)).2.1.symm⟩
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainFlex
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
namespace Grain
open ChenMoving.Box.Chisel
open Mellin Rect
variable {ι : Type*} {s : Scale ι} {D X H Z R S J N : ι → ℕ} {W : ι → ℕ → ℝ}
  {E : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}
  {A P : ι → ℝ} {b d u ξ x y ρ τ : ℝ}
variable {n : ℕ} {F e α z : ℝ} {T Y : ι → ℕ}

theorem direct (hs : s.Ultra) (hb : 1/3≤b) (hd : b≤d) (hu : d≤F)
    (hn : 0<n) (hz : 0≤z) (ha : Count s Z z)
    (hξ : 0<ξ) (hj : 2*ξ<1-2*F-z) (hp : ξ+F-d+z<2*u) :
    Handles n Z s σ b d u (b-ξ) (F-b+ξ) := by
  intro E V N A P Q x y hx h₁ _ h₂ he hw hq hv
  have hZ : Tower.Zone b x y := ⟨hb,hx,by linarith,by linarith,by linarith⟩
  exact Tower.Smooth.complete hs hw hq hZ ha hn hz (by linarith) (lt_min (by linarith)
    (by linarith)) hv

theorem packed (hs : s.Ultra) (ha : 0≤α) (hα : α<b)
    (hn₀ : 0<n) (hz : 0≤z) (hZ : Count s Z z)
    (h : ∀ᶠ i in s.l,Cutoff n (Z i) (D i) (Y i) (T i) (W i))
    (hy : Count s Y F) (ht : Count s T α)
    (hw : Work s E (fun i => group (D i) (W i) (J i)) σ N A P b u)
    (hl : Rect.Level s (fun i => group (D i) (W i) (J i)) d)
    (hb : 1/3≤b) (hd : b≤d) (hF : 2*F+z<1) (hu : d≤F → F-d+z<2*u) :
    Goal s E (fun i => group (D i) (W i) (J i)) σ N A P := by
  rcases hs.either (fun i => (group (D i) (W i) (J i)).Nonempty) with hn|hn
  · have he : d≤F := by
      obtain ⟨L,_,hL,_,hv⟩ := hl.limits
      apply hs.order hL.rate hy.rate
      filter_upwards [hn,h,hv] with i hn h hv
      obtain ⟨j,hj⟩ := hn
      exact Nat.cast_le.mpr ((mem_Icc.mp (hv hj)).1.trans (h j (group_sub _ hj)).1)
    have hu := hu he
    have hx : 0< min (b-α) (min ((1-2*F-z)/2) (2*u-(F-d+z))) := by
      apply lt_min <;> [linarith;apply lt_min <;> linarith]
    obtain ⟨ξ,hξ,hb'⟩ := exists_between hx
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
    obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
    obtain ⟨R,S,hr,hS,hg⟩ := can_pack h hy ht ha (show α<b-ξ by linarith)
      (by linarith) J
    exact accept hs hg hr (hS.adjust (by ring)) hw hl (direct hs hb hd he hn₀ hz hZ hξ
      (by linarith) (by linarith))
  · exact empty hn

def pwr (F z d : ℝ) := (1/2-d)-min ((1/2-d)/4) ((1-2*F-z)/8)

theorem pwr_bound (hF : 2*F+z<1) (hd : d≤d0) :
    0<pwr F z d ∧ pwr F z d+d<1/2 ∧ (1/2-d)/2<pwr F z d := by
  have := d0_small
  unfold pwr
  rw [min_def]
  split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem pwr_ok (hF : 2*F+z<1) (hb : 1/3≤b) (hd : d≤F) :
    F-d+z<2*pwr F z d := by
  unfold pwr
  linarith only [hF,hb,hd,min_le_right ((1/2-d)/4) ((1-2*F-z)/8)]
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainGrant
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
namespace Grain
open ChenMoving.Box.Chisel
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
variable {F p : ℝ} {Y T : ι → ℕ}
variable {z : ℝ}

structure Flexible (s : Scale ι) (D : ι → ℕ) (W : ι → ℕ → ℝ) (F z : ℝ) : Prop where
  small : 2*F+z<1
  exp : 0≤z
  avail : ∃ (m : ℕ) (K : ι → ℕ) (p : ℝ) (Y T : ι → ℕ),0< m ∧ Count s K z ∧ 0≤p ∧ p<1/3 ∧ Count s Y F ∧ Count s T p ∧
    ∀ᶠ i in s.l,Cutoff m (K i) (D i) (Y i) (T i) (W i)

theorem Flexible.restrict {t : Scale ι} (h : Flexible s D W F z) (ht : t.Finer s) :
    Flexible t D W F z := by
  obtain ⟨m,K,p,Y,T,hm,hK,ha,hp,hy,hu,hz⟩ := h.avail
  exact ⟨h.small,h.exp,m,K,p,Y,T,hm,hK.restrict ht,ha,hp,hy.restrict ht,hu.restrict ht,hz.filter_mono ht.le⟩

theorem grant (hs : s.Ultra) (hf : Flexible s D W F z) (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (ht : ∀ (J N : ι → ℕ) (d : ℝ), Count s N (1/3) →
      (∀ᶠ i in s.l,J i∈bins (D i)) → Count s (fun i => 2^(J i)) d →
      1/3≤d → d≤d0 →
      ∀ {t : Scale ι},t.l=s.l → (∀ i,t.X i=loc (X i)) →
      let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-pwr F z d))
      Chart.Live t c σ d (pwr F z d) → Chart.Gap t c σ d → Chart.Power t c (fun i => series (U i) (n i) (f i))) :
    Short s X D P W σ U n f := by
  intro J N d hn hb hj h₁ h₂
  have hy := h.loc_rate
  let t : Scale ι := ⟨s.l,fun i => loc (X i),hy.grow zero_lt_one⟩
  let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-pwr F z d))
  have hc : Chart.Live t c σ d (pwr F z d) := by
    refine ⟨hn.rate.change hy,(s.rpower _).change hy,(ha.period h).rate.change hy,
      fun _ => rfl,fun _ => rfl,?_,group_level (hj.rate.change hy) h₁ h₂,(pwr_bound hf.small h₂).2.2⟩
    exact ha.mono fun i hi => hi.chart_sound _ _ _ _
  have hu : t.Ultra := hs
  have hG : Chart.Gap t c σ d := by
    intro E b hl hu' hw
    obtain ⟨m,K,p,Y,T,hm,hK,ha,hp,hy',ht,hg⟩ := hf.avail
    exact packed hu ha (hp.trans_le hl) (D:=D) (W:=W) (J:=J) hm hf.exp (hK.rate.change hy) hg (hy'.rate.change hy)
      (ht.rate.change hy) (hc.work hw) (group_level (hj.rate.change hy) h₁ h₂) hl hu'
      hf.small (pwr_ok hf.small hl)
  obtain ⟨b,B,hb',hB,ht'⟩ := ht J N d hn hb hj h₁ h₂ (t:=t) rfl (fun _ => rfl) hc hG
  refine ⟨_,(pwr_bound hf.small h₂).1,(pwr_bound hf.small h₂).2.1,b,B,hb',Rate.recover hy hB,?_⟩
  filter_upwards [show ∀ᶠ i in s.l,(c i).Has (B i) (series (U i) (n i) (f i)) from ht']
    with i hi F a hf hw
  apply le_trans (le_of_eq ?_) (hi F a hf hw)
  congr 1
  apply sum_congr rfl
  intro j _
  exact mul_right_comm _ _ _

open Chart Chart.Packet

theorem Flexible.few (h : ScaleData s X H Z D) (hs : s.Ultra)
    (hf : Flexible s D W F z) : Few s X Z D W := by
  intro P l t ha ht
  apply grant hs hf h ha
  intro J N d hn hj hd h₁ h₂ r hr hx c hc hg
  have hu : r.Ultra := by unfold Scale.Ultra;rw [hr];exact hs
  exact Cut.prime hu ⟨hx,by rw [hr];exact ht⟩ hc hg

theorem Flexible.cubes (h : ScaleData s X H Z D) (hs : s.Ultra)
    (hf : Flexible s D W F z) : Cubes s X Z D W := by
  intro P l t ha ht
  apply grant hs hf h ha
  intro J N d hn hj hd h₁ h₂ r hr hx c hc hgap
  have hu : r.Ultra := by unfold Scale.Ultra;rw [hr]; exact hs
  let p := fun j i => primes (l i) (t i) j
  have hl : Close r (p 0) (p 1) (p 2) := by
    unfold Close Packet.Fits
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
    (hf : Flexible s D W F z) : Tested s X H Z D (fun i => vM (H i)) 0 false W :=
  prime_test h (reduce_direct hs h (fun _ hu ht => (hf.restrict ht).few (h.finer ht) hu))

theorem Flexible.products (h : ScaleData s X H Z D) (hs : s.l=atTop)
    (hf : Flexible s D W F z) :
    Tested s X H Z D (fun i => triples (3*X i) (D i) (H i)) 2 true W :=
  triple_test h (reduce_triple hs h (fun _ hu ht => (hf.restrict ht).cubes (h.finer ht) hu))
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainPlan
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
namespace Grain
open ChenMoving.Box.Chisel
open Mellin
variable {s : Scale ℕ} {X H Z D Y T : ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    {F p g : ℝ} {m : ℕ} {K : ℕ → ℕ} {L : ℕ → ℝ}


structure Plan (s : Scale ℕ) (Y T Z : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (F p g : ℝ) (m : ℕ) (K : ℕ → ℕ) : Prop where
  level : Count s Y F
  cutoff : Count s T p
  small : F<d0
  gap : 2*F+g<1
  len : 0< m
  exp : 0≤g
  limit : Count s K g
  lo : 0≤p
  hi : p<1/3
  valid : ∀ᶠ i in s.l,bounded (Z i) (Y i) (W i) 2 ∧ Cutoff m (K i) (Y i) (Y i) (T i) (W i)

namespace Plan
variable (h : Plan s Y T Z W F p g m K)
include h

theorem below (a : ScaleData s X H Z D) : ∀ᶠ i in s.l,Y i≤D i :=
  h.level.le a.divisor h.small

theorem flexible (a : ScaleData s X H Z D) : Flexible s D (fun i => pad (Y i) (W i)) F g := by
  refine ⟨h.gap,h.exp,m,K,p,Y,T,h.len,h.limit,h.lo,h.hi,h.level,h.cutoff,?_⟩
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
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainUniform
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
namespace Grain
open ChenMoving.Box.Chisel
open Mellin Real Topology
variable {F p g : ℝ} {m : ℕ}

def Range (m : ℕ) (F p g e : ℝ) (X : ℕ) :=
  ∀ H z : ℕ,sizes X H → 2≤z → (z:ℝ)≤(X:ℝ)^e → ∀ W : ℕ → ℝ,
  bounded z (powerFloor X F) W 2 →
    Cutoff m (powerFloor X g) (powerFloor X F) (powerFloor X F) (powerFloor X p) W →
    Control X H z (powerFloor X F) W (H*(X:ℝ)^(1-e))

theorem uniform (h₁ : 0≤F) (h₂ : F<d0) (hg : 0≤g) (hg' : 2*F+g<1)
    (hm : 0< m) (hp : 0≤p) (hp' : p<1/3) :
    ∃ e : ℝ,0<e ∧ ∀ᶠ X in atTop,Range m F p g e X := by
  by_contra he
  have ha (i : ℕ) :
      ∃ (X H z : ℕ) (W : ℕ → ℝ),i+1≤X ∧ sizes X H ∧ 2≤z ∧ (z:ℝ)≤(X:ℝ)^(loss i) ∧
        bounded z (powerFloor X F) W 2 ∧
        Cutoff m (powerFloor X g) (powerFloor X F) (powerFloor X F) (powerFloor X p) W ∧
        ¬Control X H z (powerFloor X F) W (H*(X:ℝ)^(1-loss i)) := by
    have hh : ∃ᶠ X in atTop,¬Range m F p g (loss i) X := by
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
  have a : Plan s (fun i => powerFloor (X i) F) (fun i => powerFloor (X i) p) Z W F p g m
      (fun i => powerFloor (X i) g) :=
    ⟨power hX h₁,power hX hp,h₂,hg',hm,hg,power hX hg,hp,hp',Eventually.of_forall fun i => ⟨hw i,hc i⟩⟩
  obtain ⟨i,hv⟩ := ((a.direct h rfl ht).and (a.swapped h rfl ht)).exists
  exact hb i hv
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainBlocks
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
namespace Grain
open ChenMoving.Box.Chisel
variable {m L K a j z D R S Y T : ℕ} {t : List ℕ} {w : ℕ → ℝ} {r : Row} {u : Bool}

def light (K : ℕ) (t : List ℕ) := ∀ p∈t,0<p ∧ p≤K

theorem split (hL : 0<L) (hl : L*L≤K) (ht : light K t) (he : L≤t.prod) :
    ∃ b : ℕ,∃ s : List ℕ,L≤b ∧ b≤K ∧ light K s ∧ b*s.prod=t.prod := by
  have hk : L≤K := (Nat.le_mul_of_pos_right L hL).trans hl
  induction t with
  | nil => exact ⟨1,[],he,hL.trans_le hk,ht,one_mul _⟩
  | cons a t ih =>
    have ha := ht a List.mem_cons_self
    have hh : light K t := fun p hp => ht p (List.mem_cons_of_mem _ hp)
    rw [List.prod_cons] at he ⊢
    rcases le_total L a with h|h
    · exact ⟨a,t,h,ha.2,hh,rfl⟩
    rcases le_total t.prod L with hu|hu
    · exact ⟨a*t.prod,[],he,(Nat.mul_le_mul h hu).trans hl,by simp [light],by simp⟩
    obtain ⟨b,s,hb,hk,hs,hq⟩ := ih hh hu
    refine ⟨b,a::s,hb,hk,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ha
      exact hs _ hp
    rw [List.prod_cons,mul_left_comm,hq]

theorem one (hm : 0<K) (n : ℕ) : Chunks K n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨1,by decide,by omega,by simp,by simpa using ih⟩

theorem step {b c : ℕ} (hb : 0<b) (hk : b≤K) (hc : Chunks K m c) :
    Chunks K (m+1) ((b:ℤ)*c) :=
  ⟨b,by omega,by omega,dvd_mul_right _ _,by rw [Int.mul_ediv_cancel_left _ (by omega)];exact hc⟩

theorem break_up (hL : 0<L) (hl : L*L≤K) (ht : light K t) (he : t.prod≤L^m) :
    Chunks K m t.prod := by
  have hk : L≤K := (Nat.le_mul_of_pos_right L hL).trans hl
  have hp : 0<t.prod := List.prod_pos (fun p hp => (ht _ hp).1)
  induction m generalizing t with
  | zero =>
    rw [pow_zero] at he
    simp [Chunks,le_antisymm he hp]
  | succ m ih =>
    rcases le_total t.prod L with hu|hu
    · simpa only [Nat.cast_one,mul_one] using
        step hp (hu.trans hk) (c:=1) (by simpa using one (hL.trans_le hk) m)
    obtain ⟨b,s,hb,hk,hs,hq⟩ := split hL hl ht hu
    have hc : s.prod≤L^m := by
      apply Nat.le_of_mul_le_mul_left _ hL
      exact (Nat.mul_le_mul_right _ hb).trans (hq.le.trans (he.trans (pow_succ' _ _).le))
    rw [←hq,Nat.cast_mul]
    exact step (hL.trans_le hb) hk (ih hs hc (List.prod_pos (fun p hp => (hs _ hp).1)))
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainRows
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
namespace Grain
open ChenMoving.Box.Chisel
variable {m L K a j z D R S Y T : ℕ} {t : List ℕ} {w : ℕ → ℝ} {r : Row} {u : Bool}

theorem split_forced (hL : 0<L) (hcap : L*L≤K) (hY : a*r.D≤Y) (hy : Y≤L^m)
    (hh₁ : ∀ p∈(r.modulus z).primeFactors,p≤K)
    (hf : u=false → ∀ p∈(r.modulus z).primeFactors,p^2≤r.D)
    (hw : coefficients r u z j≠0) (hj : 0<a*j) (hj' : a*j≤Y)
    (ha : a≤R) (hb : 1≤S) (hd : Y≤R*S) :
    room m K (a*j) R S := by
  obtain ⟨k,p,hp,he,hu⟩ := chain hw
  have hc := passes_capacity p u hu (fun h i => hf h _ (hp i))
  have hg {v m : ℕ} {ps : List ℕ} (hh : capacity id m v ps) (x : ℕ) :
      capacity id (x*m) (x*v) ps := by
    induction ps generalizing v with
    | nil => trivial
    | cons q qs ih =>
      exact ⟨by rw [mul_assoc];exact Nat.mul_le_mul_left _ hh.1,
        by rw [mul_assoc]; exact ih hh.2⟩
  have ht := hg hc a
  rw [mul_one] at ht
  obtain ⟨l,t,hq,hl,hr⟩ := partition_factors id (hY.trans hd) (List.ofFn p) a 1 ha hb (by simpa only [mul_one] using ht)
  simp only [List.map_id,one_mul] at hl hr
  have hm : (∏ i,p i)=(l++t).prod := by rw [←hq.prod_eq,List.prod_ofFn]
  have heq : a*l.prod*t.prod=a*j := by rw [he,hm,List.prod_append,mul_assoc]
  refine ⟨_,_,heq,hl,hr,?_⟩
  have hv : 0<a*l.prod := Nat.pos_of_ne_zero (left_ne_zero_of_mul (heq.trans_ne hj.ne'))
  refine break_up hL hcap ?_ ((Nat.le_mul_of_pos_left _ hv).trans
    (heq.le.trans (hj'.trans hy)))
  intro q hq'
  have h₁ : q∈List.ofFn p := hq.mem_iff.mpr (List.mem_append.mpr (.inr hq'))
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h₁
  exact ⟨(Nat.prime_of_mem_primeFactors (hp i)).pos,hh₁ _ (hp i)⟩

def Basis (z K Y T : ℕ) (w : ℕ → ℝ) :=
  ∀ j∈live Y w, ∃ (a d : ℕ) (r : Row) (u : Bool), a≤T ∧ a*r.D≤Y ∧ j=a*d ∧
    (∀ p∈(r.modulus z).primeFactors,p≤K) ∧
    (u=false → ∀ p∈(r.modulus z).primeFactors,p^2≤r.D) ∧
    coefficients r u z d≠0

theorem Basis.cut (h : Basis z K Y T w) (hL : 0<L) (hl : L*L≤K) (hy : Y≤L^m) :
    Cutoff m K Y Y T w := by
  intro j hj
  obtain ⟨a,d,r,u,ha,hD,rfl,ht,hf,hw⟩ := h _ hj
  obtain ⟨hj,hj'⟩ := mem_Icc.mp (mem_filter.mp hj).1
  exact ⟨hj',fun _ _ _ hr hs hd => split_forced hL hl hD hy ht hf hw hj hj'
    (ha.trans hr) hs hd⟩
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainMarked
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
namespace Grain
open ChenMoving.Box.Chisel
variable {m L K a j z D R S Y T : ℕ} {t : List ℕ} {w : ℕ → ℝ} {r : Row} {u : Bool}

theorem split_marked {v : ℕ} (hv₀ : 0<v) (hvK : v≤K) (hvc : a*v^2≤Y)
    (hL : 0<L) (hcap : L*L≤K) (hY : a*v*r.D≤Y) (hy : Y≤L^m)
    (hh₁ : ∀ p∈(r.modulus z).primeFactors,p≤K)
    (hf : u=false → ∀ p∈(r.modulus z).primeFactors,p^2≤r.D)
    (hw : coefficients r u z j≠0) (hj : 0<a*v*j) (hj' : a*v*j≤Y)
    (ha : a≤R) (hb : 1≤S) (hd : Y≤R*S) :
    room m K (a*v*j) R S := by
  obtain ⟨k,p,hp,he,hu⟩ := chain hw
  have hc := passes_capacity p u hu (fun h i => hf h _ (hp i))
  have hg {v m : ℕ} {ps : List ℕ} (hh : capacity id m v ps) (x : ℕ) :
      capacity id (x*m) (x*v) ps := by
    induction ps generalizing v with
    | nil => trivial
    | cons q qs ih =>
      exact ⟨by rw [mul_assoc];exact Nat.mul_le_mul_left _ hh.1,
        by rw [mul_assoc]; exact ih hh.2⟩
  have ht := hg hc (a*v)
  rw [mul_one] at ht
  have hcap' {ps : List ℕ} {x : ℕ} (hc : capacity id (a*v*r.D) x ps) :
      capacity id Y x ps := by
    induction ps generalizing x with
    | nil => trivial
    | cons q qs ih => exact ⟨hc.1.trans hY,ih hc.2⟩
  have hm' : capacity id Y (a*1) (v::List.ofFn p) := by
    rw [mul_one]
    exact ⟨hvc,hcap' ht⟩
  obtain ⟨l,t,hq,hl,hr⟩ := partition_factors id hd (v::List.ofFn p) a 1 ha hb hm'
  simp only [List.map_id,one_mul] at hl hr
  have hm : v*(∏ i,p i)=(l++t).prod := by rw [←hq.prod_eq,List.prod_cons,List.prod_ofFn]
  have heq : a*l.prod*t.prod=a*v*j := by rw [he,mul_assoc a v,hm,List.prod_append,mul_assoc]
  refine ⟨_,_,heq,hl,hr,?_⟩
  have hv : 0<a*l.prod := Nat.pos_of_ne_zero (left_ne_zero_of_mul (heq.trans_ne hj.ne'))
  refine break_up hL hcap ?_ ((Nat.le_mul_of_pos_left _ hv).trans
    (heq.le.trans (hj'.trans hy)))
  intro q hq'
  have h₁ : q∈v::List.ofFn p := hq.mem_iff.mpr (List.mem_append.mpr (.inr hq'))
  rcases List.mem_cons.mp h₁ with rfl|h₁
  · exact ⟨hv₀,hvK⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h₁
  exact ⟨(Nat.prime_of_mem_primeFactors (hp i)).pos,hh₁ _ (hp i)⟩

def Marked (z K Y T j : ℕ) :=
  ∃ (a v d : ℕ) (r : Row) (u : Bool), a≤T ∧ 0<v ∧ v≤K ∧ a*v^2≤Y ∧
    a*v*r.D≤Y ∧ j=a*v*d ∧ (∀ p∈(r.modulus z).primeFactors,p≤K) ∧
    (u=false → ∀ p∈(r.modulus z).primeFactors,p^2≤r.D) ∧ coefficients r u z d≠0

def Works (z K Y T : ℕ) (w : ℕ → ℝ) := ∀ j∈live Y w,Marked z K Y T j

theorem Works.cut (h : Works z K Y T w) (hL : 0<L) (hl : L*L≤K) (hy : Y≤L^m) :
    Cutoff m K Y Y T w := by
  intro j hj
  obtain ⟨a,v,d,r,u,ha,hv,hk,hc,hD,rfl,ht,hf,hw⟩ := h _ hj
  obtain ⟨hj,hj'⟩ := mem_Icc.mp (mem_filter.mp hj).1
  exact ⟨hj',fun _ _ _ hr hs hd => split_marked hv hk hc hL hl hD hy ht hf hw hj hj'
    (ha.trans hr) hs hd⟩

end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainNew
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
namespace Grain
open ChenMoving.Box.Chisel
open Mellin Real Topology
variable {F p g : ℝ}

def AdmitsMark (F p g e : ℝ) (X : ℕ) :=
  ∀ H z : ℕ,sizes X H → 2≤z → (z:ℝ)≤(X:ℝ)^e → ∀ W : ℕ → ℝ,
  bounded z (powerFloor X F) W 2 →
    Works z (powerFloor X g) (powerFloor X F) (powerFloor X p) W →
    Control X H z (powerFloor X F) W (H*(X:ℝ)^(1-e))

theorem marked_uniform (h₁ : 0≤F) (h₂ : F<d0) (hg : 0<g) (hg' : 2*F+g<1)
    (hp : 0≤p) (hp' : p<1/3) :
    ∃ e : ℝ,0<e ∧ ∀ᶠ X in atTop,AdmitsMark F p g e X := by
  have hl : 0<g/3 := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (F/(g/3))
  have hv := (div_lt_iff₀ hl).mp hm
  have hm : 0< m := Nat.cast_pos.mp ((div_nonneg h₁ hl.le).trans_lt hm)
  obtain ⟨e,he,hh⟩ := uniform h₁ h₂ hg.le hg' hm hp hp'
  let s : Scale ℕ := ⟨atTop,fun i => i,tendsto_natCast_atTop_atTop⟩
  have hx : Count s id 1 := s.rate
  have hL := power hx hl.le
  refine ⟨e,he,?_⟩
  filter_upwards [hh,hL.pos,(hL.mul hL).le (power hx hg.le) (by linarith),
    (power hx h₁).le (hL.pow m) hv] with X h hl hK hY
  exact fun H z hs hz ht W hw hb => h H z hs hz ht W hw (hb.cut hl hK hY)
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveGrid
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
variable {z k l p m n X d e : ℕ} {μ : Mass} {R : ℕ → ℝ} {u : Bool} {B : ℝ} {r : Row}
open ChenMoving.Tw.Local.Pack
open ChenMoving.Tw.Local.Pack.Grain

theorem bins_exist : ∃ S : Finset ℕ,∀ n : ℕ,n∈S ↔ 1000≤n ∧ n≤99991 :=
  ⟨Icc 1000 99991,fun _ => mem_Icc⟩
def bins : Finset ℕ := Classical.choose bins_exist
theorem bins_iff (n : ℕ) : n∈bins ↔ 1000≤n ∧ n≤99991 := Classical.choose_spec bins_exist n
def grain (n : ℕ) : ℝ := n/100000
def heightAt (n : ℕ) : ℝ := (1-grain n)/2-1/100000
def anchor : ℝ := 3333/10000

theorem bins_spec (hn : n∈bins) :
    0≤heightAt n ∧ heightAt n<Tw.Local.d0 ∧ 0<grain n ∧ 2*heightAt n+grain n<1 := by
  obtain ⟨h₁,h₂⟩ := (bins_iff n).mp hn
  have h : (1000:ℝ)≤n := by exact_mod_cast h₁
  have hh : (n:ℝ)≤99991 := by exact_mod_cast h₂
  norm_num [grain,heightAt,Tw.Local.d0]
  constructor <;> [skip;constructor <;> [skip;constructor]] <;> first | linarith only [h,hh] | omega

theorem pick_bin {y : ℝ} (hy : 1/100≤y) (hy' : y≤2*mid) :
    ∃ n∈bins,y<grain n ∧ mid-y/2<heightAt n := by
  let n := ⌊100000*y⌋₊+1
  have h : (n:ℝ)=⌊100000*y⌋₊+1 := by simp [n]
  have h₁ := Nat.lt_floor_add_one (100000*y)
  have h₂ := Nat.floor_le (show 0≤100000*y by linarith)
  norm_num [mid] at hy'
  refine ⟨n,(bins_iff n).mpr ⟨?_,?_⟩,?_,?_⟩
  · exact_mod_cast (show (1000:ℝ)≤n by linarith)
  · exact_mod_cast (show (n:ℝ)≤99991 by linarith)
  · unfold grain
    linarith
  · unfold heightAt grain mid
    linarith

def eligible (X z n j : ℕ) :=
  Marked z (powerFloor X (grain n)) (powerFloor X (heightAt n)) (powerFloor X anchor) j ∧
  ∀ p : ℕ,p.Prime → p≤z → p.Coprime j

def bin (X z n : ℕ) := (indices (powerFloor X (heightAt n))).filter (eligible X z n)

def validRows (X z : ℕ) := bins.biUnion (bin X z)

def expense (μ : Mass) (B : ℝ) (X z : ℕ) (j : ℕ) :=
  if j∈validRows X z then |residual μ B j| else 0

theorem expense_pos (μ : Mass) (B : ℝ) (X z j : ℕ) : 0≤expense μ B X z j := by
  unfold expense
  split <;> simp

def probe (X z n : ℕ) (μ : Mass) (B : ℝ) (j : ℕ) :=
  if eligible X z n j then (if residual μ B j<0 then (-1:ℝ) else 1) else 0

theorem probe_ok (X z n : ℕ) (μ : Mass) (B : ℝ) :
    bounded z (powerFloor X (heightAt n)) (probe X z n μ B) 2 ∧
    Works z (powerFloor X (grain n)) (powerFloor X (heightAt n)) (powerFloor X anchor)
      (probe X z n μ B) := by
  constructor
  · refine ⟨by norm_num,fun j _ => ⟨?_,?_⟩⟩
    · unfold probe
      split_ifs <;> norm_num
    intro h
    exact (show eligible X z n j from by_contra fun ht => h (if_neg ht)).2
  intro j hj
  exact (show eligible X z n j from by_contra fun ht => (mem_filter.mp hj).2.2 (if_neg ht)).1

theorem probe_total (X z n : ℕ) (μ : Mass) (B : ℝ) :
    (∑ j∈bin X z n,|residual μ B j|) =
      μ (realShift (powerFloor X (heightAt n)) (probe X z n μ B)) -
      realMean (powerFloor X (heightAt n)) (probe X z n μ B) / B := by
  rw [shift_mean,bin,sum_filter]
  apply sum_congr rfl
  intro j _
  unfold probe
  split_ifs with h h'
  · rw [abs_of_neg h',neg_one_mul]
  · rw [abs_of_nonneg (le_of_not_gt h'),one_mul]
  simp


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveBin
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
variable {z k l p m n X d e : ℕ} {μ : Mass} {R : ℕ → ℝ} {u : Bool} {B : ℝ} {r : Row}
open ChenMoving.Tw.Local.Pack
open ChenMoving.Tw.Local.Pack.Grain

theorem tier_square {t : ℝ} (ht : 2≤t) (hk : 1≤k) (hp : p<k) : p^2≤tier k t := by
  have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤k by exact_mod_cast hk) ht
  norm_num at hh
  exact (Nat.pow_le_pow_left hp.le 2).trans (by exact_mod_cast hh.trans (Nat.le_ceil _))

theorem insert_bin {a v K Y : ℕ} {t : ℝ} (hn : n∈bins)
    (hK : K=powerFloor X (grain n)) (hY : Y=powerFloor X (heightAt n))
    (h₀ : 2≤z) (hz : z<k) (hf : Free m k)
    (hm : 0< m) (ht : valid u t) (he : m=a*v)
    (ha : a≤powerFloor X anchor) (hv : 0<v) (hv' : v≤K)
    (hk : k≤K) (h₁ : m*v≤Y) (h₂ : m*tier k t≤Y)
    (hd : coefficients (scheme k t) u z d≠0) : m*d∈validRows X z := by
  have hh := coeff_support _ _ _ _ hd
  have hi : 0<d := Nat.pos_of_mem_divisors hh.1
  have hdd : m*d≤Y := (Nat.mul_le_mul_left m hh.2.le).trans h₂
  have hcop (p : ℕ) (hp : p.Prime) (hl : p≤z) : p.Coprime (m*d) := by
    refine Nat.coprime_mul_iff_right.mpr ⟨hp.coprime_iff_not_dvd.mpr ?_,hp.coprime_iff_not_dvd.mpr ?_⟩
    · exact fun h => (hl.trans_lt hz).not_ge (hf p hp h)
    · exact fun h => hl.not_gt (coeff_prime _ _ hd hp h).1
  refine mem_biUnion.mpr ⟨n,hn,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hi,hdd.trans_eq hY⟩,hcop 2 Nat.prime_two h₀⟩,?_,hcop⟩⟩
  rw [←hK,←hY]
  refine ⟨a,v,d,scheme k t,u,ha,hv,hv',?_,?_,?_,?_,?_,hd⟩
  · rwa [pow_two,←mul_assoc,←he]
  · rwa [←he]
  · rw [he]
  · intro q hq
    exact ((Row.factors _ _ _).mp hq).2.1.le.trans hk
  intro hfalse q hq
  exact tier_square (ht.2 hfalse) (by omega) ((Row.factors _ _ _).mp hq).2.1

theorem union_upper (S : Finset ℕ) (f : ℕ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ j,0≤w j) :
    (∑ j∈S.biUnion f,w j) ≤ ∑ n∈S,∑ j∈f n,w j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert n S hn ih =>
    rw [biUnion_insert,sum_insert hn]
    have hh : (∑ j∈f n ∪ S.biUnion f,w j) + (∑ j∈f n ∩ S.biUnion f,w j) =
        (∑ j∈f n,w j) + ∑ j∈S.biUnion f,w j := sum_union_inter
    have he : 0≤∑ j∈f n ∩ S.biUnion f,w j := sum_nonneg fun _ _ => hw _
    linarith only [ih,hh,he]

theorem sum_expense (μ : Mass) (B : ℝ) (X z : ℕ) :
    rowSum X (expense μ B X z) 1 ≤
      ∑ n∈bins, (μ (realShift (powerFloor X (heightAt n)) (probe X z n μ B)) -
        realMean (powerFloor X (heightAt n)) (probe X z n μ B) / B) := by
  simp only [rowSum,expense,←sum_filter]
  apply le_trans (b:=∑ j∈validRows X z,|residual μ B j|)
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hj => (mem_filter.mp hj).2) (fun _ _ _ => abs_nonneg _)
  simp only [←probe_total]
  exact union_upper bins (bin X z) _ (fun _ => abs_nonneg _)


end ChenMoving.Bound
end
end
