import Conjectures.BenGreen.InverseSieveExceptions.SievePart013

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- SurveyPlan
/-!
Instantiate the survey from fixed parameters, masks and a giant law. Only the progression hypotheses and the bounds for the giant prior are supplied here.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

variable {X₀ W : ℕ} {A : MasksFamily} {U : Finset ℕ} {ν : Law Γ}

def treeRange (k : ℕ) (z : ℝ) := cut (510*arch k z)

structure Plan (k t m : ℕ) (z s : ℝ) (X : ℕ) (D K : ℝ) : Prop where
  env : Ambient k t m z s (Real.log X)
  budget : FreqBudget (freqSet (treeRange k z)) (treeRange k z) D
  fee : 8*D^4*(1+Real.log (treeRange k z))^3 ≤ Real.exp z
  bound : ClassControl K
  pos : 0 < K
  small : K ≤ Real.exp (s^72)

variable {D₀ K : ℝ} (p : Plan k t m z s X₀ D₀ K)

lemma Ambient.mpos (h : Ambient k t m z s L) : 0 < m :=
  (Nat.cast_pos (α:=ℝ)).mp (by linarith [h.data.t_one,h.data.ample''])

namespace Plan

def survey (p : Plan k t m z s X₀ D₀ K) (ha : Masks U A) (hm : WindowMix ν A X₀ (netHeight s) W) :
    Survey (freqSet (treeRange k z)) Γ (bulkLo s) (bulkHi s) m where
  A := A
  X := X₀
  N := treeRange k z
  V := cut (101*z)
  H := netHeight s
  t := t
  L := W
  ν := ν
  ψ j := pulse W j
  D := D₀
  c := smallMoment k
  K := K
  R := 1
  T := Real.exp (64*s^72)
  η := Real.exp (-48*s^72)
  J := Real.exp (s^72)
  err := Real.exp (-(s^72))
  band := p.env.band
  mask := ⟨U,ha⟩
  mix := hm
  freq := p.budget
  many := p.env.mpos
  cls := p.bound
  Kpos := p.pos
  Rnn := zero_le_one
  cnn := (smallMoment_pos _).le
  calm := smallMoment_le p.env.deep
  pos _ := (gate01_mem _).1
  enn := (Real.exp_pos _).le

variable (ha : Masks U A) (hm : WindowMix ν A X₀ (netHeight s) W)

lemma dimensions (hw : Real.exp (20*(Real.log X₀/1000000)) ≤ W) :
    Dimensions (p.survey ha hm) k t z (s^66) (s^89) (s^72) (s^90) := by
  exact ⟨p.env.geometry,(by decide : 2 ≤ 3).trans (cut_large
    (by linarith [p.env.data.arch_one k])),cut_upper _,p.env.large_band,p.env.bulk_last_cap,
    p.env.log_band,p.env.height_lower,p.env.height_upper,hw,p.env.height_space,p.small,
    rfl,rfl,rfl,rfl,rfl⟩

lemma settings (hw : Real.exp (20*(Real.log X₀/1000000)) ≤ W)
    (hp : Platform (p.survey ha hm) (regularPrice t)) :
    Settings (p.survey ha hm) k t z (Real.exp (s^66)) (Real.exp (s^89)) :=
  (p.dimensions ha hm hw).settings rfl rfl rfl rfl p.fee
    (smallMoment_power p.env.data) p.env.bulk_scarce hp

end Plan

theorem choose_plan (hk : Deep k) :
    ∀ᶠ X : ℕ in atTop, ∃ t m : ℕ, ∃ z s D K : ℝ, Plan k t m z s X D K := by
  obtain ⟨K,hK,hc⟩ := actualClassControl
  have hr := charge_room (510*(2:ℝ)^k) (by positivity)
  obtain ⟨B,hB⟩ := eventually_atTop.mp hr
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (choose_ambient hk),ht'.eventually (eventually_ge_atTop B),
    ht'.eventually (eventually_ge_atTop K)] with X h h₁ h₂
  let L := Real.log (X:ℝ)
  let Z := scaleAt k L
  let s := rootLog L
  change Ambient k (rounds L) (slotsAt k L) Z s L at h
  have hz : B ≤ Z := by
    change B ≤ Real.log L at h₁
    linarith only [h₁,h.round.1,h.data.ample'',h.data.t_one,h.data.mil]
  obtain ⟨D,hD⟩ := hB Z hz
  have he : (treeRange k Z:ℝ) ≤ Real.exp (510*(2:ℝ)^k*Z) := by
    rw [mul_assoc];exact cut_upper _
  obtain ⟨hf,hg⟩ := hD _ he
  have hw : K ≤ Real.exp (s^72) :=
    Rates.exp_ge ((le_trans (show K ≤ Real.log L from h₂) h.ell_le).trans
      (h.pow_ge (by decide)))
  exact ⟨_,_,_,_,D,K,h,hf,hg,hc,hK,hw⟩

end
end Inverse47

-- GiantCell
/-!
Two disjoint narrow intervals give an ordered pair of primes. The product prior is pushed forward exactly and has a uniform bound on atom size.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

variable {G : ℝ} {X W : ℕ} {A : MasksFamily} {U : Finset ℕ} {ν : Law Γ}

structure PairCell (G : ℝ) (t : ℕ) (Γ : Finset Giant) (ν : Law Γ) : Prop where
  left : ∀ w ∈ Γ, G/2-1/32 < Real.log w.p ∧ Real.log w.p ≤ G/2
  right : ∀ w ∈ Γ, G/2 < Real.log w.d ∧ Real.log w.d ≤ G/2+1/32
  cost : ∀ w : Γ, ν.wt w * w.val.size ≤ Real.exp (4*t)

lemma Law.image_inj {α β : Type} [Fintype α] [Fintype β] (μ : Law α)
    {g : α → β} (hg : Function.Injective g) (x : α) : (μ.image g).wt (g x) = μ.wt x := by
  simp only [Law.image,hg.eq_iff]
  simp

lemma pairCell_of_primes {P Q : Finset ℕ} (hp : primeList P) (hq : primeList Q)
    (hG : 4 ≤ G/2) (hl : ∀ p ∈ P, G/2-1/32 < Real.log p ∧ Real.log p ≤ G/2)
    (hr : ∀ q ∈ Q, G/2 < Real.log q ∧ Real.log q ≤ G/2+1/32)
    (h₁ : 0 < harmonic P ∧ (harmonic P)⁻¹ ≤ Real.exp (2*t))
    (h₂ : 0 < harmonic Q ∧ (harmonic Q)⁻¹ ≤ Real.exp (2*t)) :
    ∃ Γ : Finset Giant, ∃ ν : Law Γ, PairCell G t Γ ν := by
  have ho (i : P × Q) : i.1.val < i.2.val := by
    by_contra! he
    have hx := Real.log_le_log (Nat.cast_pos.mpr (hq _ i.2.property).pos)
      (Nat.cast_le.mpr he)
    exact (hr _ i.2.property).1.not_ge (hx.trans (hl _ i.1.property).2)
  have h3 (i : P × Q) : 3 ≤ i.1.val := by
    have hh := Real.log_le_self (Nat.cast_nonneg (α:=ℝ) i.1.val)
    exact (Nat.cast_le (α:=ℝ)).mp (by push_cast;linarith [(hl _ i.1.property).1])
  let g : P × Q → Giant := fun i =>
    ⟨i.1.val,i.2.val,hp _ i.1.property,hq _ i.2.property,
      (Nat.coprime_primes (hp _ i.1.property) (hq _ i.2.property)).mpr (ho i).ne,
      h3 i,(h3 i).trans (ho i).le⟩
  let Γ := univ.image g
  let f : P × Q → Γ := fun i => ⟨g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Prod.ext (Subtype.ext (congrArg (fun w : Γ => w.val.p) he))
      (Subtype.ext (congrArg (fun w : Γ => w.val.d) he))
  let μ := (harmonicLaw P h₁.1).prod (harmonicLaw Q h₂.1)
  refine ⟨Γ,μ.image f,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hl _ i.1.property
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hr _ i.2.property
  · intro w
    obtain ⟨i,_,he⟩ := mem_image.mp w.property
    have ht : f i = w := Subtype.ext he
    rw [←ht,Law.image_inj _ hf]
    change (harmonicLaw P h₁.1).wt i.1 * (harmonicLaw Q h₂.1).wt i.2 *
      ((i.1.val*i.2.val:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,mul_mul_mul_comm,PrimeBox.harmonic_eq hp,
      PrimeBox.harmonic_eq hq]
    exact up (times h₁.2 h₂.2 (inv_nonneg.mpr h₂.1.le)) (by linarith)

lemma Ambient.pairCell (h : Ambient k t m z s L) (hG : |2*G-L| ≤ s^90) :
    ∃ Γ : Finset Giant, ∃ ν : Law Γ, PairCell G t Γ ν := by
  have hl : 100*s^90 ≤ L := by
    rw [←h.id]
    exact h.absorb_num (by norm_num) (by decide)
  have hs := h.pow_ge (i:=90) (by decide)
  rw [abs_le] at hG
  refine pairCell_of_primes (narrow_primes (G/2-1/32)) (narrow_primes (G/2))
    (by linarith [h.big]) ?_ (fun q hq => (narrow_mem.mp hq).2)
    (h.price_narrow (by linarith [h.big]) (by linarith [h.big]))
    (h.price_narrow (by linarith [h.big]) (by linarith [h.big]))
  intro p hp
  obtain ⟨_,hh,hk⟩ := narrow_mem.mp hp
  exact ⟨hh,by linarith⟩

end
end Inverse47

-- PairCellSize
/-!
All large moduli lie on the flat part of the cutoff, and reduction modulo any one of them is injective on the entire list.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

variable {G : ℝ} {X W : ℕ} {A : MasksFamily} {U : Finset ℕ} {ν : Law Γ}

def giantWindow (G : ℝ) := 4*cut G

lemma drift_below_two {x y : ℕ} (h : Real.log x - Real.log y ≤ 1/16)
    (_hx : 0 < x) (hy : 0 < y) : x < 2*y := by
  have he : Real.log x < Real.log ((2*y:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith only [h,Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply lt_of_not_ge
  intro hl
  exact he.not_ge (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl))

lemma giant_size_pos (w : Giant) : 0 < w.size := Nat.mul_pos w.pprime.pos w.dprime.pos

namespace PairCell
variable (h : PairCell G t Γ ν)
include h

lemma near {w : Giant} (hw : w ∈ Γ) :
    G-1/32 ≤ Real.log w.size ∧ Real.log w.size ≤ G+1/32 := by
  rw [Giant.size,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr w.pprime.ne_zero)
    (Nat.cast_ne_zero.mpr w.dprime.ne_zero)]
  constructor <;> linarith [h.left w hw,h.right w hw]

lemma order : ∀ w ∈ Γ, w.p < w.d := by
  intro w hw
  by_contra! he
  exact (h.right w hw).1.not_ge
    ((Real.log_le_log (Nat.cast_pos.mpr w.dprime.pos) (Nat.cast_le.mpr he)).trans
      (h.left w hw).2)

lemma inj : Function.Injective (fun w : Γ => w.val.size) := by
  intro x y he
  exact Subtype.ext (giant_inj h.order x.property y.property he)

lemma narrow {v w : Giant} (hv : v ∈ Γ) (hw : w ∈ Γ) : v.size < 2*w.size :=
  drift_below_two (by linarith [h.near hv,h.near hw]) (giant_size_pos _) (giant_size_pos _)

lemma residues (x : Γ) : Function.Injective (fun w : Γ => (w.val.size:ZMod x.val.size)) := by
  intro y z he
  apply h.inj
  have hm : y.val.size ≡ z.val.size [MOD x.val.size] := (ZMod.natCast_eq_natCast_iff ..).mp he
  apply hm.eq_of_abs_lt
  have h₁ := h.narrow z.property x.property
  have h₂ := h.narrow y.property x.property
  have h₃ := h.narrow z.property y.property
  have h₄ := h.narrow y.property z.property
  rw [abs_lt];omega

lemma plateau (hG : 4 ≤ G) (w : Γ) :
    (giantWindow G:ℝ) ≤ 8*w.val.size ∧ 2*(w.val.size:ℝ) ≤ giantWindow G := by
  have hx := Nat.cast_pos (α:=ℝ) |>.mpr (giant_size_pos w.val)
  have h₁ : Real.exp G ≤ 2*w.val.size := by
    rw [←Real.le_log_iff_exp_le (by positivity),Real.log_mul (by norm_num) hx.ne']
    linarith [h.near w.property,Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₂ : (w.val.size:ℝ) ≤ (3/2)*Real.exp G := by
    rw [←Real.log_le_log_iff hx (by positivity),Real.log_mul (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp]
    linarith [h.near w.property,Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)]
  unfold giantWindow cut
  rw [Nat.cast_mul (α:=ℝ) 4,Nat.cast_ofNat]
  have hp := Real.exp_pos G
  constructor
  · linarith [Nat.floor_le hp.le]
  · linarith [Nat.lt_floor_add_one (Real.exp G),Real.add_one_le_exp G]

end PairCell

end
end Inverse47

-- GiantSpace
/-!
Balance, scale separation and probability estimates for a pair of large primes near one quarter of the ambient logarithm.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

variable {G : ℝ} {X W : ℕ} {A : MasksFamily} {U : Finset ℕ} {ν : Law Γ}

lemma Ambient.reserve (h : Ambient k t m z s L) : 10^10*s^90 ≤ L := by
  rw [←h.id];exact h.absorb_num (by norm_num) (by decide)

lemma Ambient.central (h : Ambient k t m z s L) (hc : |2*G-L| ≤ s^90) :
    4 ≤ G ∧ 100*s^90 ≤ G ∧ G/2+1 ≤ 1000001/4000000*L ∧
      4*t-(G-1/32) ≤ -(499999/1000000)*L ∧ 20*(L/1000000) ≤ G := by
  rw [abs_le] at hc
  have hs := h.pow_ge (i:=90) (by decide)
  have hr := h.reserve
  have hb := h.big
  have ht := h.tbound
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma Ambient.window (h : Ambient k t m z s L) (hc : |2*G-L| ≤ s^90) :
    Real.exp (20*(L/1000000)) ≤ giantWindow G := by
  obtain ⟨hg,_,_,_,hl⟩ := h.central hc
  refine (Real.exp_le_exp.mpr hl).trans ((cut_lower (by linarith)).trans ?_)
  rw [giantWindow,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma giant_high_bound {R : ℝ} {q : ℕ} (hr : 1 ≤ R) (hp : 0 < q)
    (hh : G/2-1/32 < Real.log q) (hv : 100*R ≤ G) : cut (6*R)^2 < q := by
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_pow]
  refine (power (cut_upper (6*R)) (by positivity) 2).trans_lt ?_
  rw [←Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hp)]
  push_cast
  linarith

namespace PairCell
variable (h : PairCell G t Γ ν)
include h

lemma balanced : Balanced Γ (cut (G/2+1)) 2 := by
  refine ⟨?_,?_⟩
  · intro w hw
    have hd : w.d ≤ cut (G/2+1) := Nat.le_floor
      ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr w.dprime.pos)).mp
        (by linarith [(h.right _ hw).2]))
    exact ⟨(h.order _ hw).le.trans hd,hd⟩
  · intro w hw
    exact ⟨drift_below_two (by linarith [h.left _ hw,h.right _ hw]) w.pprime.pos w.dprime.pos,
      drift_below_two (by linarith [h.left _ hw,h.right _ hw]) w.dprime.pos w.pprime.pos⟩

lemma high (hs : Ambient k t m z s L) (hc : |2*G-L| ≤ s^90) {w : Giant} (hw : w ∈ Γ) :
    High w (netHeight s) := by
  have hv := (hs.central hc).2.1
  have hl := (h.left _ hw).1
  have he : netHeight s ^ 2 < w.p :=
    giant_high_bound (hs.one.trans (hs.pow_ge (i:=90) (by decide))) w.pprime.pos hl hv
  exact ⟨he,he.trans (h.order _ hw)⟩

lemma weight {w : Giant} (hw : w ∈ Γ) :
    ν.onSet w ≤ Real.exp (4*t-(G-1/32)) := by
  have hh := h.cost ⟨w,hw⟩
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (giant_size_pos w)
  rw [Law.onSet,dite_eq_left hw]
  refine product_scaled (le_trans (mul_le_mul_of_nonneg_left ?_ (ν.nn _)) hh)
  exact (Real.le_log_iff_exp_le hp).mp (h.near hw).1

end PairCell

end
end Inverse47

-- GiantDiffuse
/-!
The giant prior meets the original diffusion, size and positivity requirements.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

variable {G : ℝ} {X W : ℕ} {A : MasksFamily} {U : Finset ℕ} {ν : Law Γ}

namespace PairCell
variable (h : PairCell G t Γ ν)
include h

lemma short (hG : 4 ≤ G) (w : Γ) : w.val.size < giantWindow G := by
  have he := (h.plateau hG w).2
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (giant_size_pos w.val)
  exact (Nat.cast_lt (α:=ℝ)).mp (by linarith)

lemma window_pos (hG : 4 ≤ G) : 0 < giantWindow G := by
  obtain ⟨w⟩ := ν.toNonempty
  exact (giant_size_pos w.val).trans (h.short hG w)

lemma atom_window (hG : 4 ≤ G) (ht : 8 ≤ (t:ℝ)) (w : Γ) :
    ν.wt w * giantWindow G ≤ regularPrice t := by
  refine (mul_le_mul_of_nonneg_left (h.plateau hG w).1 (ν.nn _)).trans ?_
  rw [mul_comm (8:ℝ),←mul_assoc]
  exact up (times (h.cost w) (Rates.small (u:=8) (by norm_num)) (by norm_num)) (by linarith)

lemma diffuse (hs : Ambient k t m z s (Real.log X))
    (hc : |2*G-Real.log X| ≤ s^90) :
    Diffuse X (cut (G/2+1)) 2 (netHeight s) Γ ν.onSet := by
  obtain ⟨hg,_,hb,ht,_⟩ := hs.central hc
  refine ⟨h.balanced,(by decide : 1 ≤ 3).trans (cut_large (by linarith)),
    h.order,fun _ hw => h.high hs hc hw,?_,?_,up (cut_upper _) hb,?_,?_⟩
  · intro w hw
    rw [Law.onSet,dite_eq_left hw];exact ν.nn _
  · exact fun _ hw => up (h.weight hw) ht
  · rw [Nat.cast_ofNat]
    refine Rates.small ?_
    linarith only [hs.height_space,hs.pow_ge (i:=72) (by decide),hs.big]
  · simpa only [one_div,inv_mul_eq_div] using hs.height_upper

lemma window_mix_of (hs : Ambient k t m z s (Real.log X)) (hc : |2*G-Real.log X| ≤ s^90)
    (hm : MixAt X U A) : WindowMix ν A X (netHeight s) (giantWindow G) := by
  have hd := h.diffuse hs hc
  exact window_mix (hm hd) hd (fun w => (h.short (hs.central hc).1 w).le)

end PairCell

end
end Inverse47

-- GiantPlan
/-!
Every central giant pair supplies Settings for the quantitative estimate. Hence the only additional data for an upper bound are an initial roster and a checked initial weight.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

variable {G : ℝ} {X W : ℕ} {A : MasksFamily} {U : Finset ℕ} {ν : Law Γ}

variable {K₀ D₀ : ℝ} (p : Plan k t m z s X D₀ K₀)
    (hg : PairCell G t Γ ν) (hc : |2*G-Real.log X| ≤ s^90)
    (hs : Sieved X U A) (hm : MixAt X U A)

namespace Plan

def run : Survey (freqSet (treeRange k z)) Γ (bulkLo s) (bulkHi s) m :=
  p.survey hs.masks (hg.window_mix_of p.env hc hm)

lemma platform : Platform (p.run hg hc hs hm) (regularPrice t) := by
  have hl := (p.env.central hc).1
  have hp := hg.window_pos hl
  have ht : 8 ≤ (t:ℝ) := by linarith [p.env.ell,p.env.round.1]
  have he (w : Γ) := hg.plateau hl w
  refine ⟨⟨(Real.exp_pos _).le,hp,hg.short hl,hg.inj,hg.residues,
    hg.atom_window hl ht,?_⟩,⟨hp,fun _ => rfl⟩,fun w => (he w).1⟩
  intro w
  change ν.wt w * giantWindow G ≤ regularPrice t * pulse (giantWindow G) w.val.size
  rw [pulse_full hp (he w).1 (he w).2,mul_one]
  exact hg.atom_window hl ht w

lemma ready : Settings (p.run hg hc hs hm) k t z (Real.exp (s^66)) (Real.exp (s^89)) :=
  p.settings _ _ (p.env.window hc) (p.platform hg hc hs hm)

end Plan

end
end Inverse47

-- InitialGoal
/-!
The inverse-sieve statement now reduces to a single lower-bound construction on initial lists.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

variable {G : ℝ} {X W : ℕ} {A : MasksFamily} {U : Finset ℕ} {ν : Law Γ}

variable {K₀ D₀ : ℝ} (p : Plan k t m z s X D₀ K₀)
    (hg : PairCell G t Γ ν) (hc : |2*G-Real.log X| ≤ s^90)
    (hs : Sieved X U A) (hm : MixAt X U A)

abbrev LeafStage (k m : ℕ) (z s : ℝ) (gs : List RoundBox) :=
  Stage (freqSet (treeRange k z)) (bulkLo s) (bulkHi s) 0 m
    PrimeBox.nil PrimeBox.nil (pool gs)

def Opening (p : Plan k t m z s X D₀ K₀) (hs : Sieved X U A) (hm : MixAt X U A) :=
  ∃ (G : ℝ) (Γ : Finset Giant) (ν : Law Γ) (hg : PairCell G t Γ ν)
    (hc : |2*G-Real.log X| ≤ s^90) (gs : List RoundBox) (c : Scale) (F : LeafStage k m z s gs),
    let d := p.run hg hc hs hm
    gs.length = k ∧ Roster d k t 0 (Real.exp (s^66)) (Real.exp (s^89)) gs ∧
      LocatedScale k 0 z c gs ∧ Checked d c gs F ∧ Real.exp (-(55*z)) < ‖F.value d‖

def InitialGoal : Prop :=
  ∀ {k t m : ℕ} {z s : ℝ} {X : ℕ} {D K : ℝ} {U : Finset ℕ} {A : MasksFamily}
    (p : Plan k t m z s X D K) (hs : Sieved X U A) (hm : MixAt X U A)
    (P : Fin k → Finset ℕ), Supply k (Real.log X) A (smallMoment k) P → Opening p hs hm

theorem transfer_of_initial (h : InitialGoal) : TransferGoal := by
  obtain ⟨k,hk⟩ := deep_exists
  have hk' : 0 < k := (Nat.cast_pos (α:=ℝ)).mp (by linarith [hk.size])
  refine ⟨k,hk',smallMoment k,smallMoment_pos _,?_⟩
  filter_upwards [choose_plan hk] with X hp U A hu hm P hP
  obtain ⟨t,m,z,s,D,K,p⟩ := hp
  obtain ⟨G,Γ,ν,hg,hc,gs,c,F,he,hr,hl,hf,h₁⟩ := h p hu hm P hP
  exact h₁.not_ge ((p.ready hg hc hu hm).estimate he hr hl hf)

theorem via_initial (h : InitialGoal) : by
  classical
  exact
    ∀ A : Set ℕ, (∀ᶠ p : ℕ in Filter.atTop, p.Prime → (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2) → Asymptotics.IsBigO Filter.atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) (fun X : ℕ => Real.sqrt X / (Real.log X)^100) ∨ ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite :=
  via_transfer (transfer_of_initial h)

end
end Inverse47

-- ArithWave
/-!
Represent periodic functions on the integers by tables modulo a chosen period. The CRT splits the Fourier coefficient even with an additional outside denominator.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

def Period (q : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ i j : ℤ, (i:ZMod q) = j → f i = f j

def table (q : ℕ) (f : ℤ → ℂ) (a : ZMod q) := f a.val

lemma Period.read [NeZero q] (h : Period q f) (i : ℤ) : table q f i = f i := by
  exact h _ i (by rw [Int.cast_natCast,ZMod.natCast_zmod_val])

lemma Period.extend (h : Period m f) (hm : m ∣ n) : Period n f := by
  intro i j he
  exact h _ _ (by simpa only [map_intCast] using congrArg (ZMod.castHom hm (ZMod m)) he)

lemma Period.mul (hf : Period q f) (hg : Period q g) : Period q (fun i => f i*g i) :=
  fun i j he => congrArg₂ (·*·) (hf i j he) (hg i j he)

lemma Period.block (hf : Period m f) (hg : Period n g) : Period (m*n) (fun i => f i*g i) :=
  (hf.extend (dvd_mul_right _ _)).mul (hg.extend (dvd_mul_left _ _))

variable [NeZero m] [NeZero n] [NeZero q]

lemma table_mul (hf : Period m f) (hg : Period n g) (h : m.Coprime n) :
    table (m*n) (fun i => f i*g i) = fun x =>
      table m f ((ZMod.chineseRemainder h) x).1 * table n g ((ZMod.chineseRemainder h) x).2 := by
  funext x
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [(hf.block hg).read,map_intCast]
  exact congrArg₂ (·*·) (hf.read i).symm (hg.read i).symm

def wave (q : ℕ) [NeZero q] (f : ℤ → ℂ) (d : ℕ) (j : ℤ) :=
  additiveFourier (table q f) (fracClass q j d)

omit [NeZero m] in
lemma restrict_frac (hd : d.Coprime q) (hm : m ∣ q) (j : ℤ) :
    (((fracClass q j d).val:ℕ):ZMod m) = fracClass m j d := by
  have hh := frac_lift (Nat.coprime_one_left q) hd (Nat.coprime_one_left m)
    hm (frac_represent (H:=d) j)
  simpa only [one_mul,fracClass,Int.cast_natCast,Nat.cast_one,ZMod.inv_one,mul_one] using hh

omit [NeZero m] [NeZero n] in
lemma shift_frac (hn : n.Coprime m) (hd : d.Coprime m) (j : ℤ) :
    (n:ZMod m)⁻¹ * fracClass m j d = fracClass m j (n*d) := by
  rw [mul_comm,fracClass,fracClass,Nat.mul_comm n d]
  exact step_mul _ ((ZMod.isUnit_iff_coprime _ _).mpr hd) ((ZMod.isUnit_iff_coprime _ _).mpr hn)

lemma wave_mul (hf : Period m f) (hg : Period n g) (h : m.Coprime n)
    (hd : d.Coprime (m*n)) (j : ℤ) :
    wave (m*n) (fun i => f i*g i) d j = wave m f (n*d) j * wave n g (m*d) j := by
  unfold wave
  rw [table_mul hf hg h,additiveFourier_crt]
  let y := fracClass (m*n) j d
  have hv : ZMod.chineseRemainder h y =
      (fracClass m j d,fracClass n j d) := by
    rw [← ZMod.natCast_zmod_val y,map_natCast]
    exact Prod.ext (restrict_frac hd (dvd_mul_right m n) j)
      (restrict_frac hd (dvd_mul_left n m) j)
  rw [hv]
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_right.mp hd
  rw [shift_frac h.symm hl,shift_frac h hr]

end Arithmetic

end
end Inverse47

-- SignalWave
/-!
Fourier coefficients on large moduli, normalized so the Chinese remainder formula is multiplicative.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

def normalized (q : ℕ) (f : ℤ → ℂ) (d : ℕ) (j : ℤ) : ℂ :=
  if h : 0 < q then
    have : NeZero q := ⟨h.ne'⟩
    Real.sqrt q * wave q f d j
  else 0

lemma norm_eq [NeZero q] :
    normalized q f d j = Real.sqrt q * wave q f d j :=
  by rw [normalized,dite_eq_left (NeZero.pos q)]

lemma norm_mul_eq (hm : 0 < m) (hn : 0 < n) (hf : Period m f) (hg : Period n g)
    (h : m.Coprime n) (hd : d.Coprime (m*n)) (j : ℤ) :
    normalized (m*n) (fun i => f i*g i) d j =
    normalized m f (n*d) j * normalized n g (m*d) j := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [norm_eq,norm_eq,norm_eq,wave_mul hf hg h hd,Nat.cast_mul,Real.sqrt_mul
    (by positivity),Complex.ofReal_mul]
  ring

lemma period_signal : Period w.size (signal A w δ) := by
  intro i j he
  rw [signal,signal,he]

lemma recover [NeZero q] (F : ZMod q → ℂ) (t : ZMod q) :
    additiveFourier (fun x => ∑ a, F a * ZMod.stdAddChar (a * x)) t = F t := by
  have h : (fun x => ∑ a, F a * ZMod.stdAddChar (a * x)) =
      fun x => (q:ℂ) * additiveFourier F (-x) := by
    funext x
    rw [additiveFourier_apply,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne q),
      one_mul]
    simp only [mul_neg,neg_neg]
  rw [h,additiveFourier_const_mul,additiveFourier_reflection,additiveFourier_twice,
    neg_neg,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne q),one_mul]

lemma signal_wave (t : ZMod w.size) :
    additiveFourier (table w.size (signal A w δ)) t = kept A w δ t := by
  have he : table w.size (signal A w δ) =
      fun x => ∑ a, kept A w δ a * ZMod.stdAddChar (a*x) := by
    funext x
    simp only [table,signal,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,recover]

lemma giant_wave :
    normalized w.size (signal A w δ) d j = giantFT A δ w d j := by
  rw [norm_eq,wave,signal_wave,giantFT]

end Arithmetic
end
end Inverse47

-- MaskWave
/-!
Integer evaluations of the test functions, with their complete Fourier factors.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

def mask (A : MasksFamily) (p : ℕ) (i : ℤ) : ℂ := test (A p) i
def active (A : MasksFamily) (C : Finset ℕ) (i : ℤ) := ∏ p ∈ C, mask A p i

lemma mask_real : conj (mask A p i) = mask A p i := by
  unfold mask test
  split <;> simp

lemma mask_one (h : Masks U A) (hp : p.Prime) {a : ℕ} (ha : a ∈ U) :
    mask A p a = 1 := by
  have he : (a:ZMod p) ∈ A p := (h p hp).1 (mem_image_of_mem _ ha)
  rw [mask,test,Int.cast_natCast,ite_eq_left he]

lemma mask_norm (h : Masks U A) (hp : p.Prime) (hl : 3 ≤ p) : ‖mask A p i‖ ≤ 2 := by
  obtain ⟨h₀,h₁,_⟩ := ratio_control hl (h p hp).2
  unfold mask test
  split
  · norm_num
  rwa [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]

lemma period_mask : Period p (mask A p) :=
  fun _ _ he => congrArg (test (A p)) he

lemma period_active : Period (massOf C) (active A C) := by
  intro i j he
  exact prod_congr rfl fun p hp => (period_mask.extend (massOf_dvd hp)) i j he

lemma mask_table [NeZero p] : table p (mask A p) = test (A p) := by
  funext x
  rw [table,mask,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma mask_dc (h : Masks U A) (hp : p.Prime) [NeZero p] :
    wave p (mask A p) d 0 = 0 := by
  rw [wave,mask_table,fracClass,Int.cast_zero,zero_mul]
  exact coeff_zero (masks_card h hp)

lemma mask_wave (hp : p.Prime) (h : p ∈ G) :
    normalized p (mask A p) d j = smallFT A {p} G d j := by
  have := Fact.mk hp
  simp only [norm_eq,wave,mask_table,smallFT,prod_singleton,erase_singleton,
    massOf,prod_empty,one_mul,smallAtom_eq,ite_eq_left h,spectrum,coeff]

lemma empty_wave : normalized 1 (fun _ => 1) d j = 1 := by
  simp [norm_eq,wave,table,additiveFourier_apply]
  exact (congrArg (fun t : ZMod 1 => ZMod.stdAddChar t)
    (Subsingleton.elim _ 0)).trans (by simp)

end Arithmetic
end
end Inverse47

-- FullWave
/-!
Fourier expansion at every regular initial list, including the normalization of the full product.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

lemma outside (hp : p.Prime) (hc : primeList C) (hn : p ∉ C) :
    p.Coprime (massOf C) := by
  have := Fact.mk hp
  exact Nat.Coprime.symm ((ZMod.isUnit_iff_coprime _ _).mp
    (isUnit_iff_ne_zero.mpr (massOf_nz hc hn)))

lemma active_wave (hp : primeList C) (hc : C ⊆ G) (hd : d.Coprime (massOf C)) :
    normalized (massOf C) (active A C) d j = smallFT A C G d j := by
  induction C using Finset.induction_on generalizing d with
  | empty =>
    have he : active A ∅ = fun _ => 1 := funext fun _ => prod_empty
    rw [he,massOf,prod_empty,empty_wave,smallFT,prod_empty]
  | @insert p C hn ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hc
    have ht := hp p (mem_insert_self ..)
    have hu := hp.mono (subset_insert p C)
    have hf : massOf (insert p C) = p * massOf C := prod_insert hn
    have hm : active A (insert p C) = fun i => mask A p i * active A C i :=
      funext fun _ => prod_insert hn
    rw [hf] at hd
    have he : (p*d).Coprime (massOf C) :=
      Nat.coprime_mul_iff_left.mpr ⟨outside ht hu hn,(Nat.coprime_mul_iff_right.mp hd).2⟩
    rw [hf,hm,norm_mul_eq ht.pos (massOf_pos hu) period_mask period_active
      (outside ht hu hn) hd,mask_wave ht h₁,ih hu h₂ he,← singleton_union,
      small_union (disjoint_singleton_left.mpr hn)]
    simp only [massOf,prod_singleton]

def rawSignal (A : MasksFamily) (δ : ℝ) (w w' : Giant) (C : Finset ℕ) (i : ℤ) :=
  signal A w δ i * (signal A w' δ i * active A C i)

lemma raw_period : Period (w.size * (w'.size * massOf C)) (rawSignal A δ w w' C) :=
  period_signal.block (period_signal.block period_active)

lemma raw_wave (hp : primeList C) (hc : C ⊆ G)
    (hx : w.size.Coprime (massOf C)) (hy : w'.size.Coprime (massOf C))
    (hz : w.size.Coprime w'.size) :
    normalized (w.size * (w'.size * massOf C)) (rawSignal A δ w w' C) 1 j =
    fullFT A δ w w' C G j := by
  have hyx := Nat.coprime_mul_iff_right.mpr ⟨hz,hx⟩
  unfold rawSignal
  rw [norm_mul_eq (NeZero.pos _) (Nat.mul_pos (NeZero.pos _) (massOf_pos hp))
    period_signal (period_signal.block period_active) hyx (Nat.coprime_one_left _)]
  simp only [mul_one]
  rw [giant_wave,norm_mul_eq (NeZero.pos _) (massOf_pos hp) period_signal period_active hy hyx,
    giant_wave,mul_comm w'.size w.size,active_wave hp hc (Nat.coprime_mul_iff_left.mpr ⟨hx,hy⟩),
    mul_comm (massOf C) w.size,fullFT]

end Arithmetic
end
end Inverse47

-- CompleteMean
/-!
Complete means and cancellation by shifts over a common period.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

def dc (q : ℕ) (f : ℤ → ℂ) : ℂ :=
  if h : 0 < q then
    have : NeZero q := ⟨h.ne'⟩
    wave q f 1 0
  else 0

lemma dc_wave [NeZero q] : dc q f = wave q f d 0 := by
  rw [dc,dite_eq_left (NeZero.pos q)]
  simp only [wave,fracClass,Int.cast_zero,zero_mul]

lemma dc_sum [NeZero q] :
    dc q f = (q:ℂ)⁻¹ * ∑ x, table q f x := by
  rw [dc_wave (d:=1),wave,additiveFourier_apply]
  simp [fracClass]

lemma dc_mul (hm : 0 < m) (hn : 0 < n) (hf : Period m f) (hg : Period n g)
    (h : m.Coprime n) :
    dc (m*n) (fun i => f i*g i) = dc m f * dc n g := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [dc_wave (d:=1),wave_mul hf hg h (Nat.coprime_one_left _),
    dc_wave (d:=n*1),dc_wave (d:=m*1)]

lemma dc_bound [NeZero q] {B : ℝ} (hf : ∀ i, ‖f i‖ ≤ B) : ‖dc q f‖ ≤ B := by
  rw [dc_sum,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀
    (Nat.cast_pos.mpr (NeZero.pos _))]
  exact (norm_sum_le _ _).trans (by
    simpa only [table,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using
      sum_le_sum (s:=(univ : Finset (ZMod q))) (fun x _ => hf x.val))

lemma dc_shift [NeZero q] (hf : Period q f) (k : ℤ) (z : ℂ) (hz : z ≠ 1)
    (he : ∀ i, f (i+k) = z*f i) : dc q f = 0 := by
  have hc : dc q f = z * dc q f := by
    rw [dc_sum,mul_left_comm z, mul_sum _ _ z]
    refine congrArg (fun t : ℂ => (q:ℂ)⁻¹ * t) ?_
    symm
    apply Fintype.sum_equiv (Equiv.addRight (k:ZMod q))
    intro x
    change z * f x.val = f (x + (k:ZMod q)).val
    rw [← he]
    exact (hf _ _ (by simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_add])).symm
  exact (mul_eq_zero.mp (show (z-1)*dc q f = 0 by rw [sub_mul,one_mul,←hc,sub_self])).resolve_left
    (sub_ne_zero.mpr hz)

end Arithmetic
end
end Inverse47

-- SignalShift
/-!
Primitivity of the large frequencies forces two moduli contributing to a complete mean to coincide.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

lemma dc_add [NeZero q] {ι : Type} [Fintype ι] (u : ι → ℤ → ℂ) :
    dc q (fun i => ∑ t, u t i) = ∑ t, dc q (u t) := by
  simp only [dc_sum,table]
  rw [sum_comm,mul_sum]

lemma periodic_add (h : Period n f) (i : ℤ) : f (i+n) = f i :=
  h _ _ (by rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero])

lemma signal_shift [NeZero q] (h : Masks U A) (hg : Period n g)
    (hx : w.size ∣ q) (hy : n ∣ q) (hne : ¬ w.size ∣ n) :
    dc q (fun i => signal A w δ i * g i) = 0 := by
  let b (t : ZMod w.size) (i : ℤ) := kept A w δ t * ZMod.stdAddChar (t * (i:ZMod w.size))
  change dc q (fun i => (∑ t, b t i) * g i) = 0
  simp only [sum_mul]
  rw [dc_add (fun t i => b t i * g i)]
  refine sum_eq_zero fun t _ => ?_
  by_cases ht : IsUnit t
  · have hn : ZMod.stdAddChar (t * (n:ZMod w.size)) ≠ 1 := by
      rw [← (ZMod.stdAddChar (N:=w.size)).map_zero_eq_one,Ne,ZMod.injective_stdAddChar.eq_iff,
        ht.mul_right_eq_zero,ZMod.natCast_eq_zero_iff]
      exact hne
    have hb : Period w.size (b t) := by
      intro i j e
      rw [show b t i = b t j by unfold b; rw [e]]
    refine dc_shift ((hb.extend hx).mul (hg.extend hy)) n _ hn fun i => ?_
    rw [periodic_add hg]
    unfold b
    rw [Int.cast_add,Int.cast_natCast,mul_add,AddChar.map_add_eq_mul]
    ring
  · simp only [b,kept_nonunit h w δ ht,zero_mul,dc_sum,table,sum_const_zero,mul_zero]

lemma signal_mismatch [NeZero q] (h : Masks U A) (hx : w.size ∣ q) (hy : w'.size ∣ q)
    (hne : w.size ≠ w'.size) :
    dc q (fun i => signal A w δ i * signal A w' δ i) = 0 := by
  by_cases ht : w.size ∣ w'.size
  · have hf : ¬ w'.size ∣ w.size := fun he => hne (Nat.dvd_antisymm ht he)
    simp_rw [mul_comm (signal A w δ _)]
    exact signal_shift h period_signal hy hx hf
  exact signal_shift h period_signal hx hy ht

end Arithmetic
end
end Inverse47

-- SignalPairMean
/-!
Parseval bounds the surviving diagonal mean on the large pair. Distinct sampled sizes contribute zero.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

def dual (A : MasksFamily) (δ : ℝ) (w w' : Giant) (i : ℤ) :=
  signal A w δ i * signal A w' δ i

def pairSize (w w' : Giant) := Nat.lcm w.size w'.size

lemma pair_pos : 0 < pairSize w w' :=
  Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)

lemma pair_le : pairSize w w' ≤ w.size * w'.size :=
  Nat.le_of_dvd (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) (Nat.lcm_dvd_mul _ _)

lemma dual_period : Period (pairSize w w') (dual A δ w w') :=
  (period_signal.extend (Nat.dvd_lcm_left ..)).mul
    (period_signal.extend (Nat.dvd_lcm_right ..))

lemma dc_dual (h : Masks U A) (he : w.size ≠ w'.size) :
    dc (pairSize w w') (dual A δ w w') = 0 := by
  have : NeZero (pairSize w w') := ⟨pair_pos.ne'⟩
  exact signal_mismatch h (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..) he

lemma dc_square (h : Masks U A) :
    ‖dc (pairSize w w) (dual A δ w w)‖ ≤ 4 := by
  rw [pairSize,Nat.lcm_self,dc_sum,norm_mul,norm_inv,Complex.norm_natCast]
  have he := kept_energy h w δ
  conv at he =>
    lhs
    arg 2
    ext t
    rw [← signal_wave]
  rw [additiveFourier_parseval] at he
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  simpa only [table,dual,norm_mul,sq] using he

end Arithmetic
end
end Inverse47

-- SignalBox
/-!
Group the sampled positions by prime. Keep the full multiplicities in the signal and use the radical as period.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

def positions (P : PrimeBox) (u : P.Ω) (p : ℕ) := univ.filter (fun i => P.label u i = p)

def pile (A : MasksFamily) (P : PrimeBox) (u : P.Ω) (i : ℤ) :=
  ∏ j, mask A (P.label u j) i

lemma pile_add (A : MasksFamily) (u : P.Ω) (v : T.Ω) (i : ℤ) :
    pile A (P.add T) (u,v) i = pile A P u i * pile A T v i := by
  rw [pile,Fintype.prod_sum_type]
  rfl

lemma pile_clean (h : P.clean u) : pile A P u = active A (P.values u) := by
  funext i
  rw [active,PrimeBox.values,prod_image (fun _ _ _ _ he => h he)]
  rfl

lemma pile_period : Period (massOf (P.values u)) (pile A P u) := by
  intro i j he
  exact prod_congr rfl fun k hk =>
    (period_mask.extend (massOf_dvd (mem_image_of_mem _ hk))) i j he

lemma pile_norm (h : Masks U A) (hl : ∀ p ∈ P.values u, 3 ≤ p) :
    ‖pile A P u i‖ ≤ 2^P.count := by
  rw [pile,norm_prod,PrimeBox.count,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj =>
    mask_norm h (P.prime u j) (hl _ (mem_image_of_mem _ hj))

lemma by_prime {M : Type} [CommMonoid M] (u : P.Ω) (f : ℕ → M) :
    (∏ j, f (P.label u j)) = ∏ p ∈ P.values u, f p ^ (positions P u p).card := by
  rw [← prod_fiberwise_of_maps_to (t:=P.values u) (g:=P.label u)
    (fun j hj => mem_image_of_mem _ hj)]
  refine prod_congr rfl fun p _ => ?_
  rw [← prod_const]
  exact prod_congr rfl fun j hj => congrArg f (mem_filter.mp hj).2

lemma grouped (u : P.Ω) :
    P.total u = ∏ p ∈ P.values u, p ^ (positions P u p).card := by_prime u id

lemma occurs (hp : p ∈ P.values u) : 1 ≤ (positions P u p).card := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩

lemma extra (h : ¬P.clean u) : ∃ p ∈ P.values u, 2 ≤ (positions P u p).card := by
  obtain ⟨j,k,he,hne⟩ := Function.not_injective_iff.mp h
  exact ⟨_,mem_image_of_mem _ (mem_univ k),
    one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,
      k,mem_filter.mpr ⟨mem_univ _,rfl⟩,hne⟩⟩

end Arithmetic
end
end Inverse47

-- SingleMask
/-!
A single occurrence kills the complete mean. The square of the radical divides the product on every surviving list.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

lemma times_dvd (u : P.Ω) (C : Finset ℕ) (hc : C ⊆ P.values u) :
    massOf C ∣ ∏ p ∈ C, p ^ (positions P u p).card := by
  refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  exact dvd_pow_self p (Nat.ne_of_gt (occurs (hc hp)))

lemma radical_le (u : P.Ω) : massOf (P.values u) ≤ P.total u := by
  refine Nat.le_of_dvd (P.total_pos u) ?_
  rw [grouped]
  exact times_dvd _ _ (Subset.refl _)

lemma repeated_le (hp : p ∈ P.values u) (hm : 2 ≤ (positions P u p).card) :
    p * massOf (P.values u) ≤ P.total u := by
  refine Nat.le_of_dvd (P.total_pos u) ?_
  rw [grouped,←mul_prod_erase _ _ hp,massOf,←mul_prod_erase _ (fun a => a) hp,
    ←mul_assoc,←sq]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ hm) (times_dvd _ _ (erase_subset ..))

def packet (A : MasksFamily) (P : PrimeBox) (u : P.Ω) (C : Finset ℕ) (i : ℤ) :=
  ∏ p ∈ C, mask A p i ^ (positions P u p).card

lemma packet_period : Period (massOf C) (packet A P u C) := by
  intro i j he
  exact prod_congr rfl fun p hp =>
    congrArg (· ^ (positions P u p).card) ((period_mask.extend (massOf_dvd hp)) i j he)

lemma singleton_dc (h : Masks U A) (hp : p ∈ P.values u) (hm : (positions P u p).card = 1) :
    dc (massOf (P.values u)) (pile A P u) = 0 := by
  let C := (P.values u).erase p
  have hp' := P.primes u p hp
  have hc := (P.primes u).mono (erase_subset p _)
  have hz : massOf (P.values u) = p * massOf C :=
    (mul_prod_erase _ _ hp).symm
  have he : pile A P u = fun i => mask A p i * packet A P u C i := by
    funext i
    rw [pile,by_prime u (fun q => mask A q i),←mul_prod_erase _ _ hp,hm,pow_one]
    rfl
  have := Fact.mk hp'
  rw [hz,he,dc_mul hp'.pos (massOf_pos hc) period_mask packet_period
    (outside hp' hc (notMem_erase _ _)),dc_wave (d:=1) (q:=p),mask_dc h hp',zero_mul]

lemma square_le (h : Masks U A) (hz : dc (massOf (P.values u)) (pile A P u) ≠ 0) :
    massOf (P.values u) ^ 2 ≤ P.total u := by
  refine Nat.le_of_dvd (P.total_pos u) ?_
  rw [grouped,massOf,←prod_pow]
  refine prod_dvd_prod_of_dvd _ _ fun p hp => Nat.pow_dvd_pow p ?_
  exact Nat.lt_of_le_of_ne (occurs hp) (fun e => hz (singleton_dc h hp e.symm))

end Arithmetic
end
end Inverse47

-- Physical
/-!
Actual period and nominal product of a full labelled list. On the diagonal the ratio total/radical pays for the square root of the small-prime product.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

def joint (A : MasksFamily) (δ : ℝ) (w w' : Giant) (P : PrimeBox) (u : P.Ω) (i : ℤ) :=
  dual A δ w w' i * pile A P u i

def actual (w w' : Giant) (P : PrimeBox) (u : P.Ω) :=
  pairSize w w' * massOf (P.values u)

def extent (w w' : Giant) (P : PrimeBox) (u : P.Ω) :=
  w.size * (w'.size * P.total u)

lemma actual_pos : 0 < actual w w' P u :=
  Nat.mul_pos pair_pos (massOf_pos (P.primes u))

lemma extent_pos : 0 < extent w w' P u :=
  Nat.mul_pos (NeZero.pos _) (Nat.mul_pos (NeZero.pos _) (P.total_pos u))

lemma joint_period : Period (actual w w' P u) (joint A δ w w' P u) :=
  dual_period.block pile_period

lemma joint_clean (hc : P.clean u) : joint A δ w w' P u = rawSignal A δ w w' (P.values u) := by
  funext i
  rw [joint,dual,pile_clean hc,mul_assoc,rawSignal]

lemma joint_dc (hx : w.size.Coprime (massOf (P.values u)))
    (hy : w'.size.Coprime (massOf (P.values u))) :
    dc (actual w w' P u) (joint A δ w w' P u) =
    dc (pairSize w w') (dual A δ w w') * dc (massOf (P.values u)) (pile A P u) :=
  dc_mul pair_pos (massOf_pos (P.primes u)) dual_period pile_period
    (Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul ..) (Nat.coprime_mul_iff_left.mpr ⟨hx,hy⟩))

lemma pile_factor (h : Masks U A) (hz : dc (massOf (P.values u)) (pile A P u) ≠ 0) :
    Real.sqrt (P.total u) ≤ P.factor ∅ u := by
  have hpos := Nat.cast_pos (α:=ℝ) |>.mpr (massOf_pos (P.primes u))
  have h₁ : (massOf (P.values u):ℝ) ≤ Real.sqrt (P.total u) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast square_le h hz)
  rw [PrimeBox.factor,empty_union,show massOf ∅ = 1 from prod_empty,Nat.cast_one,mul_one,
    le_div_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

def diagonal (w w' : Giant) := if w = w' then (w.size:ℝ) else 0

lemma diagonal_nn : 0 ≤ diagonal w w' := by unfold diagonal; split <;> positivity

end Arithmetic
end
end Inverse47

-- CompleteBound
/-!
A complete-mean estimate whose costs integrate separately over the large diagonal and the small boxes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

lemma diag_case (h : Masks U A) (hl : ∀ p ∈ P.values u, 3 ≤ p)
    (hx : w.size.Coprime (massOf (P.values u))) :
    Real.sqrt (extent w w P u) * ‖dc (actual w w P u) (joint A δ w w P u)‖ ≤
      4 * 2^P.count * diagonal w w * P.factor ∅ u := by
  have : NeZero (massOf (P.values u)) := ⟨(massOf_pos (P.primes u)).ne'⟩
  rw [joint_dc hx hx,norm_mul,diagonal,ite_eq_left rfl,extent,←Nat.mul_assoc,←sq,Nat.cast_mul,
    Nat.cast_pow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  by_cases hz : dc (massOf (P.values u)) (pile A P u) = 0
  · rw [hz,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (P.factor_nn ..)
  have hc := dc_bound (f:=pile A P u) (q:=massOf (P.values u)) (fun _ => pile_norm h hl)
  calc
    _ ≤ (w.size * P.factor ∅ u) * (4 * 2^P.count) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pile_factor h hz) (by positivity))
        (mul_le_mul (dc_square h) hc (norm_nonneg _) (by norm_num)) (by positivity)
        (mul_nonneg (by positivity) (P.factor_nn ..))
    _ = _ := by ring

lemma complete_bound (h : Masks U A) (hl : ∀ p ∈ P.values u, 3 ≤ p)
    (hx : w.size.Coprime (massOf (P.values u))) (hy : w'.size.Coprime (massOf (P.values u)))
    (he : w.size = w'.size → w = w') :
    Real.sqrt (extent w w' P u) * ‖dc (actual w w' P u) (joint A δ w w' P u)‖ ≤
      4 * 2^P.count * diagonal w w' * P.factor ∅ u := by
  by_cases he' : w.size = w'.size
  · cases he he'
    exact diag_case h hl hx
  rw [joint_dc hx hy,dc_dual h he',zero_mul,norm_zero,mul_zero]
  exact mul_nonneg (mul_nonneg (by positivity) diagonal_nn) (P.factor_nn ..)

end Arithmetic
end
end Inverse47

-- DropPeriod
/-!
Either sort of collision removes a large divisor from the period. Consequently only the constant frequency survives on those lists.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

def Distinct (w w' : Giant) (P : PrimeBox) (u : P.Ω) : Prop :=
  w.size.Coprime w'.size ∧ P.clean u

lemma drop_pair (hx : B ≤ w.p) (hy : B ≤ w.d) (he : ¬ w.size.Coprime w'.size) :
    B ≤ Nat.gcd w.size w'.size := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr he)
  have hh : B ≤ (p:ℝ) := by
    rcases hp.dvd_mul.mp (hd.trans (Nat.gcd_dvd_left ..)) with hl|hr
    · rwa [(Nat.prime_dvd_prime_iff_eq hp w.pprime).mp hl]
    · rwa [(Nat.prime_dvd_prime_iff_eq hp w.dprime).mp hr]
  exact hh.trans (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos _)) hd))

lemma drop_period (hx : B ≤ w.p) (hy : B ≤ w.d) (hl : ∀ p ∈ P.values u, B ≤ p)
    (he : ¬ Distinct w w' P u) : B * actual w w' P u ≤ extent w w' P u := by
  have h (k : ℕ) (hk : B ≤ k) (hn : k * actual w w' P u ≤ extent w w' P u) :
      B * actual w w' P u ≤ extent w w' P u :=
    le_trans (mul_le_mul_of_nonneg_right hk (by positivity)) (by exact_mod_cast hn)
  by_cases ha : w.size.Coprime w'.size
  · obtain ⟨p,hp,hr⟩ := extra (fun h' => he ⟨ha,h'⟩)
    apply h p (hl p hp)
    rw [actual,extent,←Nat.mul_assoc w.size,Nat.mul_left_comm p]
    exact Nat.mul_le_mul pair_le (repeated_le hp hr)
  apply h _ (drop_pair hx hy ha)
  rw [actual,pairSize,extent,←Nat.mul_assoc, Nat.gcd_mul_lcm, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (radical_le u))

lemma short_period {X : ℝ} (hx : B ≤ w.p) (hy : B ≤ w.d) (hl : ∀ p ∈ P.values u, B ≤ p)
    (he : ¬ Distinct w w' P u) (ht : 9*(extent w w' P u:ℝ) < B*X) (hb : 0 < B) :
    9 * (actual w w' P u:ℝ) < X := by
  apply lt_of_mul_lt_mul_left _ hb.le
  rw [mul_left_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (drop_period hx hy hl he) (by norm_num)) ht

end Arithmetic
end
end Inverse47

-- WideWindow
/-!
Rescale a fixed positive Schwartz cutoff to unit Fourier norm and Lipschitz bound. Its lower bound on [0,1] remains a positive absolute constant.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

structure Band where
  ψ : 𝓢(ℝ, ℂ)
  c : ℝ
  pos : 0 < c
  real : ∀ x, conj (ψ x) = ψ x
  nn : ∀ x, 0 ≤ (ψ x).re
  cover : ∀ x ∈ Set.Icc (0:ℝ) 1, c ≤ (ψ x).re
  vanish : ∀ x : ℝ, 9 < |x| → 𝓕 ψ x = 0
  bound : ∀ x : ℝ, ‖𝓕 ψ x‖ ≤ 1
  lip : ∀ x y : ℝ, ‖𝓕 ψ x - 𝓕 ψ y‖ ≤ |x-y|

theorem band_exists : Nonempty Band := by
  obtain ⟨c,ψ,hc,hr,hn,hh,hv,_⟩ := exists_positive_even_fourier_cutoff
  let D := max 1 (max (SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ)) (SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ)))
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ha : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ) ≤ D :=
    le_trans (le_max_left ..) (le_max_right ..)
  have hb : SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ) ≤ D :=
    le_trans (le_max_right ..) (le_max_right ..)
  obtain ⟨hu,hl⟩ := schwartz_profile_bounds (𝓕 ψ)
  refine ⟨⟨((D⁻¹:ℝ):ℂ) • ψ,D⁻¹*c,by positivity,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    rw [smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,hr]
  · intro x
    rw [smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (hn _)
  · intro x hx
    rw [smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hh x hx) (by positivity)
  · intro x hx
    rw [FourierTransform.fourier_smul,smul_apply,hv x (by norm_num;exact hx),smul_zero]
  · intro x
    rw [FourierTransform.fourier_smul,smul_apply,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd,mul_one]
    exact (hu _).trans ha
  · intro x y
    rw [FourierTransform.fourier_smul,smul_apply,smul_apply,
      ← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd]
    exact (hl x y).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

end Arithmetic
end
end Inverse47

-- WindowSum
/-!
Poisson summation expressed in the frequency orientation of the iteration, with a separate summability statement for finite averages.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

variable {X V : ℝ}
namespace Band
variable (b : Band)

def sample (X : ℝ) (f : ℤ → ℂ) :=
  (Real.sqrt X:ℂ)⁻¹ * ∑' i : ℤ, f i * b.ψ (i/X)

lemma summable [NeZero q] (hx : 0 < X) (hf : Period q f) :
    Summable (fun i : ℤ => f i * b.ψ (i/X)) := by
  have hs : Summable (fun i : ℤ => ‖b.ψ (i/X)‖) := by
    simpa only [positiveDilate_apply,div_eq_mul_inv,mul_comm] using
      schwartz_int_norm_summable (positiveDilate b.ψ X⁻¹ (inv_pos.mpr hx))
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : ZMod q => ‖table q f x‖)).bddAbove
  refine Summable.of_norm_bounded (hs.mul_left C) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (by rw [← hf.read i]; exact hC ⟨_,rfl⟩) (norm_nonneg _)

lemma root_mul (hx : 0 < X) : (Real.sqrt X:ℂ)⁻¹ * (X:ℂ) = Real.sqrt X := by
  have hs := Real.sqrt_pos.mpr hx
  conv =>
    lhs
    arg 2
    rw [← Real.mul_self_sqrt hx.le,Complex.ofReal_mul]
  rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')]

def harmonic (X : ℝ) (q : ℕ) [NeZero q] (f : ℤ → ℂ) (j : ℤ) :=
  𝓕 b.ψ (-(j:ℝ)*X/q) * additiveFourier (table q f) j

lemma poisson [NeZero q] (hx : 0 < X) (hf : Period q f) :
    b.sample X f = Real.sqrt X * ∑' j : ℤ, b.harmonic X q f j := by
  have hs := scaled_periodic_poisson (table q f) b.ψ X hx
  simp_rw [hf.read] at hs
  rw [sample,hs,← mul_assoc,root_mul hx,← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply,Int.cast_neg,neg_neg,harmonic]

lemma outside [NeZero q] (hx : 0 < X) (ht : 9*(q:ℝ) < |(j:ℝ)| * X) :
    b.harmonic X q f j = 0 := by
  have hq := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos q)
  have hv : 9 < |-(j:ℝ)*X/q| := by
    rwa [abs_div,abs_mul,abs_neg,abs_of_pos hx,abs_of_pos hq,lt_div_iff₀ hq]
  rw [harmonic,b.vanish _ hv,zero_mul]

lemma short [NeZero q] (hx : 0 < X) (hf : Period q f) (h : 9 * (q:ℝ) < X) :
    b.sample X f = Real.sqrt X * (𝓕 b.ψ 0 * dc q f) := by
  have he (j : ℤ) (hj : j ≠ 0) : b.harmonic X q f j = 0 := by
    have h₁ : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| by have := abs_pos.mpr hj; omega)
    exact b.outside hx (h.trans_le (le_mul_of_one_le_left hx.le h₁))
  rw [poisson b hx hf,tsum_eq_single 0 he,dc_wave (d:=1),wave,harmonic]
  simp [fracClass]

end Band
end Arithmetic
end
end Inverse47

-- BandProfile
/-!
Apply the normalized profile of Ostmann to real sizes, extended below ratio one for the regularity conditions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

variable {X V : ℝ}
namespace Band
variable (b : Band)

def profile (X R : ℝ) (j : ℤ) :=
  normalizedFourierProfile (fun t => 𝓕 b.ψ t) j (max 1 (R/X))

lemma profile_bound {R : ℝ} : ‖b.profile X R j‖ ≤ 1 :=
  normalizedFourierProfile_norm (fun t => 𝓕 b.ψ t) _ _ _ b.bound (le_max_left ..)

lemma profile_diff {R R' : ℝ} :
    ‖b.profile X R j - b.profile X R' j‖ ≤ (1+|(j:ℝ)|) * |R/X-R'/X| := by
  have hl (s t : ℝ) := (b.lip s t).trans_eq (one_mul _).symm
  have h := normalizedFourierProfile_lipschitz (fun t => 𝓕 b.ψ t) (j:ℝ) 1 1 (max 1 (R/X)) (max 1 (R'/X))
    b.bound zero_le_one hl (le_max_left ..) (le_max_left ..)
  rw [one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by rw [sub_self,abs_zero]; exact abs_nonneg _) le_rfl)

lemma profile_eq {R : ℝ} (hx : 0 < X) (hr : X ≤ R) :
    b.profile X R j = (Real.sqrt (X/R):ℂ) * 𝓕 b.ψ (-(j:ℝ)*X/R) := by
  rw [profile,max_eq_right ((one_le_div hx).mpr hr),
    normalizedFourierProfile_original _ _ _ _ hx.ne' (hx.trans_le hr).ne',
    archimedeanLeafFactor,mul_one]

lemma profile_zero {R : ℝ} (hx : 0 < X) (hr : X ≤ R) (hv : 9*R < |(j:ℝ)| * X) :
    b.profile X R j = 0 := by
  rw [profile_eq b hx hr,b.vanish,mul_zero]
  rwa [abs_div,abs_mul,abs_neg,abs_of_pos hx,abs_of_pos (hx.trans_le hr),
    lt_div_iff₀ (hx.trans_le hr)]

lemma normalized_harmonic [NeZero q] (hx : 0 < X) (hr : X ≤ q) :
    Real.sqrt X * b.harmonic X q f j = normalized q f 1 j * b.profile X q j := by
  rw [profile_eq b hx hr,norm_eq,wave,fracClass,Nat.cast_one,ZMod.inv_one,mul_one,harmonic,
    Real.sqrt_div hx.le,Complex.ofReal_div]
  have hq := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hx.trans_le hr)).ne'
  field_simp

end Band
end Arithmetic
end
end Inverse47

-- BandFinite
/-!
The zero mode is absent and the profile vanishes off the finite set of test frequencies.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

variable {X V : ℝ}
namespace Band
variable (b : Band)

lemma finite_sum [NeZero q] {N : ℕ} (hx : 0 < X) (hr : X ≤ q)
    (hf : Period q f) (hz : normalized q f 1 0 = 0) (hh : 9*(q:ℝ) ≤ N*X) :
    b.sample X f = ∑ j : freqSet N, normalized q f 1 j.val * b.profile X q j.val := by
  rw [b.poisson hx hf,← tsum_mul_left]
  have h (j : ℤ) (hj : j ∉ freqSet N) : normalized q f 1 j * b.profile X q j = 0 := by
    by_cases he : j = 0
    · rw [he,hz,zero_mul]
    have hlt : N < j.natAbs := lt_of_not_ge fun e => hj (freqSet_mem.mpr ⟨he,e⟩)
    have hv : (N:ℝ) < |(j:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast hlt
    rw [b.profile_zero hx hr (hh.trans_lt (mul_lt_mul_of_pos_right hv hx)),mul_zero]
  simp_rw [b.normalized_harmonic hx hr]
  rw [tsum_eq_sum h,← sum_attach (freqSet N), attach_eq_univ]

lemma nonunit (w : Giant) : ¬ IsUnit (0:ZMod w.size) := by
  intro h
  have he := (ZMod.isUnit_iff_coprime 0 w.size).mp (by simpa only [Nat.cast_zero] using h)
  have hs : 1 < w.size := w.pprime.one_lt.trans_le (Nat.le_mul_of_pos_right _ w.dprime.pos)
  rw [Nat.coprime_zero_left] at he
  exact hs.ne' he

lemma ft_zero (h : Masks U A) :
    fullFT A δ w w' C G 0 = 0 := by
  rw [fullFT,giantFT,fracClass,Int.cast_zero,zero_mul,kept_nonunit h w δ (nonunit w),
    mul_zero,zero_mul]

end Band
end Arithmetic
end
end Inverse47

-- BandList
/-!
Exact contribution of a distinct list, and a pointwise majorant for a colliding list.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Arithmetic

variable {m n q d : ℕ} {f g : ℤ → ℂ} {j i : ℤ}

variable {A : MasksFamily} {δ : ℝ} {C G : Finset ℕ} {w w' : Giant} {p : ℕ} {U : Finset ℕ}

variable {P T : PrimeBox} {u : P.Ω} {v : T.Ω} {B : ℝ}

variable {X V : ℝ}
namespace Band
variable (b : Band)

lemma list_exact {N : ℕ} (h : Masks U A) (ha : P.values u ⊆ G)
    (h₁ : w.size.Coprime (massOf (P.values u))) (h₂ : w'.size.Coprime (massOf (P.values u)))
    (hd : Distinct w w' P u) (hx : 0 < X) (hr : X ≤ extent w w' P u)
    (hv : 9*(extent w w' P u:ℝ) ≤ N*X) :
    b.sample X (joint A δ w w' P u) =
      ∑ j : freqSet N, fullFT A δ w w' (P.values u) G j.val *
        b.profile X (extent w w' P u) j.val := by
  have : NeZero (massOf (P.values u)) := ⟨(massOf_pos (P.primes u)).ne'⟩
  rw [joint_clean hd.2]
  rw [extent,← P.mass_clean hd.2] at hr hv ⊢
  have he (j : ℤ) := raw_wave (A:=A) (δ:=δ) (j:=j) (P.primes u) ha h₁ h₂ hd.1
  rw [b.finite_sum hx hr raw_period ((he 0).trans (ft_zero h)) hv]
  simp_rw [he]

lemma list_bound {E : ℝ} (h : Masks U A) (hl : ∀ p ∈ P.values u, 3 ≤ p)
    (h₁ : w.size.Coprime (massOf (P.values u))) (h₂ : w'.size.Coprime (massOf (P.values u)))
    (he : w.size = w'.size → w = w') (hx : 0 < X) (hs : 9*(actual w w' P u:ℝ) < X)
    (hn : 0 ≤ E) (hr : Real.sqrt X ≤ E * Real.sqrt (extent w w' P u)) :
    ‖b.sample X (joint A δ w w' P u)‖ ≤
    E * (4 * 2^P.count * diagonal w w' * P.factor ∅ u) := by
  have : NeZero (actual w w' P u) := ⟨actual_pos.ne'⟩
  rw [b.short hx joint_period hs,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine le_trans (mul_le_mul hr (mul_le_of_le_one_left (norm_nonneg _) (b.bound _))
    (by positivity) (mul_nonneg hn (by positivity))) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (complete_bound h hl h₁ h₂ he) hn

end Band
end Arithmetic
end
end Inverse47

-- BoxStack
/-!
Put the independent small-prime labels in a box while retaining their exact product distribution and power cost.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
namespace PrimeBox
variable {P T : PrimeBox} {F H : Finset ℕ} {B D Z : ℝ} {n : ℕ}
    {I : Type} [Fintype I] [DecidableEq I]

abbrev stack (I : Type) [Fintype I] [DecidableEq I] (F : Finset ℕ) (hp : primeList F)
    (ν : Law F) : PrimeBox where
  Ω := I → F
  fin := inferInstance
  Pos := I
  len := inferInstance
  prior := Law.iid I ν
  label x i := (x i).val
  inject := fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  prime x i := hp _ (x i).property

lemma stack_count (hp : primeList F) (ν : Law F) :
    (stack I F hp ν).count = Fintype.card I := rfl

lemma stack_all {f : ℕ → Prop} (hp : primeList F) (ν : Law F) (hf : ∀ p ∈ F, f p) :
    (stack I F hp ν).All f := by
  intro x p h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact hf _ (x i).property

lemma stack_cap (hp : primeList F) (ν : Law F) (h : ∀ x, ν.wt x * x.val ≤ B) :
    (stack I F hp ν).Cap (B ^ Fintype.card I) := by
  intro x
  change (∏ i : I, ν.wt (x i)) * ((∏ i : I, (x i).val : ℕ):ℝ) ≤ _
  rw [Nat.cast_prod,←prod_mul_distrib,←card_univ,←prod_const]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (ν.nn _) (by positivity)) fun i _ => h _

def partialCost (H : Finset ℕ) (J : Finset I) (x : I → F) :=
  (∏ i ∈ J, ((x i).val:ℝ)) * massOf H / massOf (H ∪ J.image (fun i => (x i).val))

omit [Fintype I] [DecidableEq I] in
lemma partial_nn (H : Finset ℕ) (J : Finset I) (x : I → F) :
    0 ≤ partialCost H J x := by unfold partialCost; positivity

omit [Fintype I] in
lemma partial_update (hp : primeList F) (H : Finset ℕ) {J : Finset I} {i : I} (hi : i ∉ J)
    (x : I → F) (a : F) :
    partialCost H (insert i J) (Function.update x i a) =
    repeatFactor (H ∪ J.image (fun j => (x j).val)) a.val * partialCost H J x := by
  have hz := Nat.cast_ne_zero (R:=ℝ) |>.mpr (hp _ a.property).ne_zero
  have he (j : I) (hj : j ∈ J) : (Function.update x i a j).val = (x j).val := by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  rw [partialCost,partialCost,prod_insert hi,image_insert,Function.update_self,image_congr he,
    prod_congr rfl (fun j hj => congrArg Nat.cast (he j hj)),union_insert,repeatFactor]
  split
  next h => rw [insert_eq_of_mem h,mul_assoc,mul_div_assoc]
  next h =>
    unfold massOf
    rw [prod_insert h,Nat.cast_mul,one_mul,mul_assoc,mul_div_mul_left _ _ hz]

end PrimeBox
end
end Inverse47

-- StackBudget
/-!
A uniform product bound for the cost of a stack, conditional on arbitrary primes already present.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
namespace PrimeBox
variable {P T : PrimeBox} {F H : Finset ℕ} {B D Z : ℝ} {n : ℕ}
    {I : Type} [Fintype I] [DecidableEq I]

lemma partial_avg (hp : primeList F) (ν : Law F) (hv : 0 ≤ B)
    (h : ∀ x, ν.wt x * x.val ≤ B) (hh : primeList H) (hn : H.card + Fintype.card I ≤ n)
    (J : Finset I) :
    (Law.dpi (U:=fun _ : I => F) (fun _ => ν)).avg (partialCost (F:=F) H J) ≤
      (1 + n*B)^J.card := by
  induction J using Finset.induction_on with
  | empty =>
    have hm := Nat.cast_ne_zero (R:=ℝ) |>.mpr (massOf_pos hh).ne'
    have he : partialCost (F:=F) (I:=I) H ∅ = fun _ => 1 := by
      funext x
      simp [partialCost,hm]
    rw [he,Law.avg_const,card_empty,pow_zero]
  | @insert i J hi ih =>
    rw [Law.resample _ i,card_insert_of_notMem hi,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [←Law.avg_mul_const]
    refine Law.avg_mono _ (fun x => ?_)
    simp only [partial_update hp H hi]
    let P := H ∪ J.image (fun j => (x j).val)
    have hc : P.card ≤ n :=
      (card_union_le ..).trans ((Nat.add_le_add_left
        (card_image_le.trans (card_le_univ _)) _).trans hn)
    have he := (repeatFactor_avg ν _ Subtype.val_injective hv h P).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hv) _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (partial_nn H J x))
    exact le_of_eq (by simp only [Law.avg,sum_mul,mul_assoc,P])

lemma stack_sparse (hp : primeList F) (ν : Law F) (hv : 0 ≤ B)
    (h : ∀ x, ν.wt x * x.val ≤ B) :
    (stack I F hp ν).Sparse B := by
  intro n H hh hn
  have he := partial_avg (I:=I) hp ν hv h hh hn univ
  rw [card_univ] at he
  have hm : (stack I F hp ν).factor H = partialCost (F:=F) (I:=I) H univ := by
    funext x
    simp only [factor,total,Nat.cast_prod,partialCost,values]
  rw [hm]
  exact he

def Budget (P : PrimeBox) (n : ℕ) (B : ℝ) :=
  ∀ H : Finset ℕ, primeList H → H.card + P.count ≤ n → P.prior.avg (P.factor H) ≤ B

lemma Budget.add (h : P.Budget n B) (g : T.Budget n D) (hd : 0 ≤ D) :
    (P.add T).Budget n (B*D) := by
  intro H hp hn
  rw [count_add] at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h H hp (by omega)) hd)
  change (P.prior.prod T.prior).avg ((P.add T).factor H) ≤ _
  rw [Law.prod_avg,mul_comm _ D,←P.prior.avg_mul_const]
  refine P.prior.avg_mono fun x => ?_
  simp_rw [factor_add P T hp,Law.avg_mul_const]
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (g _ (hp.union (P.primes x)) (by
    have := P.count_le x
    have := card_union_le H (P.values x)
    omega)) (P.factor_nn _ _)

lemma Budget.total (h : P.Budget n B) (hc : P.count ≤ n) :
    P.prior.avg (P.factor ∅) ≤ B :=
  h ∅ (by simp [primeList]) (by simpa only [card_empty,zero_add])

end PrimeBox
end
end Inverse47

-- RepeatRates
/-!
Two costs for the two kinds of labels. The harmonic cost cancels the full factor of log t.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}

namespace Rates.Calibration
variable (h : Calibration k t m z)
include h

lemma double_m : ((2*m:ℕ):ℝ) ≤ Real.exp (5*Real.log k + Real.log t) := by
  have hk := h.kpos
  have ht := h.tpos
  rw [Nat.cast_mul,Nat.cast_ofNat,h.count]
  have ha := times (times two (power (self hk) hk.le 4) (by positivity)) (self ht) ht.le
  rw [←mul_assoc]
  exact up ha (by push_cast; linarith only [h.log])

lemma stack_rate :
    1 + ((2*m:ℕ):ℝ)*Real.exp (scarcity k t) ≤ Real.exp (9*Real.log k) := by
  have ha := times h.double_m (le_refl (Real.exp (scarcity k t))) (Real.exp_pos _).le
  have he : 5*Real.log k + Real.log t + scarcity k t = 8*Real.log k := by
    unfold scarcity;ring
  rw [he] at ha
  exact up (plus (one (by linarith only [h.log])) ha) (by linarith only [h.log])

lemma comp_rate :
    1 + ((2*m:ℕ):ℝ)*regularPrice t ≤ Real.exp (12*t) := by
  have hc := times h.double_m (le_refl (regularPrice t)) (Real.exp_pos _).le
  have hm : ((2*m:ℕ):ℝ)*regularPrice t ≤ Real.exp (11*t) := by
    refine up hc ?_
    linarith only [Real.log_le_self (Nat.cast_nonneg (α:=ℝ) k),
      Real.log_le_self (Nat.cast_nonneg (α:=ℝ) t),h.kl]
  exact up (plus (one (by positivity)) hm) (by linarith only [h.t_one])

lemma stack_budget (hs : P.Sparse (Real.exp (scarcity k t))) :
    P.Budget (2*m) (Real.exp (P.count * (9*Real.log k))) := by
  intro H hh hn
  exact (hs _ H hh hn).trans (power h.stack_rate (by positivity) _)

lemma comp_budget (hs : P.Sparse (regularPrice t)) :
    P.Budget (2*m) (Real.exp (P.count * (12*t))) := by
  intro H hh hn
  exact (hs _ H hh hn).trans (power h.comp_rate (by unfold regularPrice;positivity) _)

end Rates.Calibration
end
end Inverse47

-- PoolBudget
/-!
Aggregate the two sampling costs without charging the expensive compensation rate to bulk or spectator positions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


def Economical (k t : ℕ) (gs : List RoundBox) :=
  ∀ g ∈ gs, g.D.Sparse (Real.exp (scarcity k t))

lemma Roster.pool_count (h : Roster d k t 0 σ υ gs) :
    ((pool gs).count:ℝ) = gs.length * ((t:ℝ)+2) := by
  induction gs with
  | nil => simp [pool,PrimeBox.nil_count]
  | cons g gs ih =>
    obtain ⟨hb,_,hr⟩ := h
    rw [count_cons,List.length_cons,Nat.cast_succ,Nat.cast_add,Nat.cast_add,
      hb.dnum,hb.unum,ih hr]
    ring

lemma Roster.budget (h : Roster d k t 0 σ υ gs)
    (hh : Calibration k t m z) (hs : Economical k t gs) :
    (pool gs).Budget (2*m) (Real.exp (gs.length*(t*(9*Real.log k)+2*(12*t)))) := by
  induction gs with
  | nil =>
    simpa only [List.length_nil,Nat.cast_zero,zero_mul,pool,PrimeBox.nil_count] using
      hh.stack_budget (PrimeBox.sparse_nil _)
  | cons g gs ih =>
    obtain ⟨hb,_,hr⟩ := h
    have hd := hh.stack_budget (hs g (List.mem_cons_self ..))
    have hu := hh.comp_budget hb.comp.sparse
    have ht := ih hr (fun _ hg => hs _ (List.mem_cons_of_mem _ hg))
    have he := (hd.add hu (Real.exp_pos _).le).add ht (Real.exp_pos _).le
    rw [←Real.exp_add,←Real.exp_add,hb.dnum,hb.unum] at he
    rw [List.length_cons,Nat.cast_succ,pool]
    convert he using 2
    ring

namespace Rates.Calibration
variable (h : Calibration k t m z)
include h

lemma total_count (hr : Roster d k t 0 σ υ gs) (hk : gs.length = k)
    (hp : P.count = m) : ((pool gs).add P).count ≤ 2*m := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [PrimeBox.count_add,hp,Nat.cast_add,hr.pool_count,hk,Nat.cast_mul,Nat.cast_ofNat]
  have ht := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) k) h.t_one
  linarith only [h.ample',ht,Nat.cast_nonneg (α:=ℝ) k]

lemma payment (hr : Roster d k t 0 σ υ gs) (hk : gs.length = k)
    (hs : Economical k t gs) (hp : P.count = m) (hb : P.Sparse (Real.exp (scarcity k t))) :
    ((pool gs).add P).prior.avg (((pool gs).add P).factor ∅) ≤ Real.exp (19*z) := by
  have he := ((hr.budget h hs).add (h.stack_budget hb) (Real.exp_pos _).le).total
    (h.total_count hr hk hp)
  rw [← Real.exp_add,hp,hk] at he
  refine up he ?_
  have hv := mul_le_mul_of_nonneg_right h.ample' h.log_pos
  rw [h.base] at *
  linarith only [hv,h.ample',mul_le_mul_of_nonneg_left h.log
    (show 0 ≤ (m:ℝ) by positivity),Nat.cast_nonneg (α:=ℝ) m]

end Rates.Calibration
end
end Inverse47

-- BulkStack
/-!
The bulk slots as an independent box. Tie the abstract payment inequality to the actual measure used by a leaf.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open PrimeBox

lemma band_prime (a b : ℕ) : primeList (primeBand a b) :=
  fun _ hp => (primeBand_mem.mp hp).2.2

abbrev bulkStack (m : ℕ) (ha : BulkRange a b) : PrimeBox :=
  stack (Slots 0 m) _ (band_prime a b) (bulkLaw ha)

lemma stack_size (m : ℕ) (ha : BulkRange a b) : (bulkStack m ha).count = m := by
  rw [bulkStack,stack_count,card_slots,pow_zero,one_mul]

lemma stack_values (ha : BulkRange a b) (x : Bulk a b 0 m) :
    (bulkStack m ha).values x = bulkValues x := rfl

lemma stack_clean (ha : BulkRange a b) (x : Bulk a b 0 m) :
    (bulkStack m ha).clean x ↔ Function.Injective x := by
  exact ⟨fun h _ _ he => h (congrArg Subtype.val he),
    fun h _ _ he => h (Subtype.ext he)⟩

lemma stack_sparse_bulk (ha : BulkRange a b)
    (hb : (harmonic (primeBand a b))⁻¹ ≤ Real.exp (scarcity k t)) :
    (bulkStack m ha).Sparse (Real.exp (scarcity k t)) := by
  refine stack_sparse _ _ (Real.exp_pos _).le fun x => ?_
  rw [bulkLaw,harmonic_eq (band_prime a b)]
  exact hb

abbrev smallBox (m : ℕ) (ha : BulkRange a b) (gs : List RoundBox) :=
  (pool gs).add (bulkStack m ha)

lemma Settings.small_count (h : Settings d k t z σ υ)
    (hr : Roster d k t 0 σ υ gs) (hk : gs.length = k) :
    (smallBox m d.band gs).count ≤ 2*m :=
  h.scalar.total_count hr hk (stack_size ..)

lemma Settings.small_avg (h : Settings d k t z σ υ)
    (hr : Roster d k t 0 σ υ gs) (hk : gs.length = k) (hs : Economical k t gs) :
    (smallBox m d.band gs).prior.avg ((smallBox m d.band gs).factor ∅) ≤ Real.exp (19*z) :=
  h.scalar.payment hr hk hs (stack_size ..) (stack_sparse_bulk _ h.bulk)
end
end Inverse47

-- RepeatAverage
/-!
The complete cost for all repeats is exponentially small, with the diagonal of the two independent giant draws charged only once.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic

abbrev Tuple (P : PrimeBox) (Γ : Finset Giant) := P.Ω × Γ × Γ
abbrev draws (P : PrimeBox) (ν : Law Γ) := P.prior.prod (ν.prod ν)

variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ}

def bill (z : ℝ) (r : Tuple P Γ) :=
  Real.exp (-(45*z)) * (4 * 2^P.count * diagonal r.2.1.val r.2.2.val * P.factor ∅ r.1)

lemma bill_nn : 0 ≤ bill z r :=
  mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (by positivity) diagonal_nn) (P.factor_nn ..))

lemma diag_avg (hg : PairCell G t Γ ν) :
    (ν.prod ν).avg (fun r => diagonal r.1.val r.2.val) ≤ Real.exp (4*t) := by
  rw [Law.prod_avg]
  refine ν.avg_le fun x => ?_
  have h : ν.avg (fun y => diagonal x.val y.val) = ν.wt x * x.val.size := by
    rw [Law.avg,sum_eq_single x]
    · rw [diagonal,ite_eq_left rfl]
    · intro y _ he
      rw [diagonal,ite_eq_right (fun e => he (Subtype.ext e.symm)),mul_zero]
    · simp
  exact h.trans_le (hg.cost _)

lemma avg_post {α : Type} [Fintype α] (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.avg (fun a => f a*c) = μ.avg f * c := by
  simp only [Law.avg,sum_mul,mul_assoc]

lemma bill_avg (hg : PairCell G t Γ ν) (h : Calibration k t m z)
    (hc : P.count ≤ 2*m) (hp : P.prior.avg (P.factor ∅) ≤ Real.exp (19*z)) :
    (draws P ν).avg (bill z) ≤ Real.exp (-(20*z)) := by
  let D (r : Γ × Γ) := diagonal r.1.val r.2.val
  have he : (draws P ν).avg (bill z) =
      Real.exp (-(45*z)) * (4 * 2^P.count * (ν.prod ν).avg D * P.prior.avg (P.factor ∅)) := by
    rw [Law.prod_avg]
    simp only [bill,Law.avg_mul_const,avg_post,D]
  have hd : 0 ≤ (ν.prod ν).avg D :=
    sum_nonneg fun _ _ => mul_nonneg ((ν.prod ν).nn _) diagonal_nn
  have hu : 0 ≤ P.prior.avg (P.factor ∅) :=
    sum_nonneg fun _ _ => mul_nonneg (P.prior.nn _) (P.factor_nn ..)
  rw [he]
  have ha := times (times (times four (power two (by norm_num) P.count) (by positivity))
    (diag_avg hg) hd) hp hu
  have hn := times (le_refl (Real.exp (-(45*z)))) ha
    (mul_nonneg (mul_nonneg (by positivity) hd) hu)
  refine up hn ?_
  have hj := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hj
  linarith only [hj,h.mil,h.unit,h.ample'',h.t_one]

end Arithmetic
end
end Inverse47

-- ListEnvelope
/-!
A list envelope separates numerical choices from the pointwise Poisson computations.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

def span (r : Tuple P Γ) : ℝ := extent r.2.1.val r.2.2.val P r.1

structure Envelope (P : PrimeBox) (Γ : Finset Giant) (J : Finset ℕ)
    (X z : ℝ) (N : ℕ) (W : Tuple P Γ → ℝ) : Prop where
  xpos : 0 < X
  bound : ∀ r, |W r| ≤ 1
  cover : ∀ u, P.values u ⊆ J
  big : ∀ u, ∀ p ∈ P.values u, 3 ≤ p
  cop : ∀ u, ∀ x : Γ, x.val.size.Coprime (massOf (P.values u))
  lower : ∀ r, W r ≠ 0 → X ≤ span r
  paid : ∀ r, W r ≠ 0 → Real.sqrt X ≤ Real.exp (-(45*z)) * Real.sqrt (span r)
  upper : ∀ r, W r ≠ 0 → 9 * span r ≤ N * X
  drop : ∀ r, W r ≠ 0 → ¬ Distinct r.2.1.val r.2.2.val P r.1 →
    9 * (actual r.2.1.val r.2.2.val P r.1 : ℝ) < X

namespace Band
variable (b : Band)

def physical (A : MasksFamily) (δ X : ℝ) (W : Tuple P Γ → ℝ) (r : Tuple P Γ) :=
  (W r:ℂ) * b.sample X (joint A δ r.2.1.val r.2.2.val P r.1)

def series (A : MasksFamily) (δ X : ℝ) (N : ℕ) (J : Finset ℕ) (W : Tuple P Γ → ℝ)
    (r : Tuple P Γ) : ℂ :=
  if Distinct r.2.1.val r.2.2.val P r.1 then
    (W r:ℂ) * ∑ j : freqSet N,
      fullFT A δ r.2.1.val r.2.2.val (P.values r.1) J j.val * b.profile X (span r) j.val
  else 0

lemma point_gap {U : Finset ℕ} (hg : PairCell G t Γ ν) (h : Masks U A)
    (he : Envelope P Γ J X z N W) (r : Tuple P Γ) :
    ‖b.physical A δ X W r - b.series A δ X N J W r‖ ≤ bill z r := by
  rw [physical,series]
  by_cases hz : W r = 0
  · simp only [hz,Complex.ofReal_zero,zero_mul,ite_self,sub_self,norm_zero]
    exact bill_nn
  split
  next hd =>
    rw [b.list_exact h (he.cover _) (he.cop _ _) (he.cop _ _) hd he.xpos (he.lower r hz)
      (he.upper r hz),span,sub_self,norm_zero]
    exact bill_nn
  next hd =>
    rw [sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (he.bound r)).trans ?_
    exact b.list_bound h (he.big _) (he.cop _ _) (he.cop _ _)
      (fun e => congrArg Subtype.val (hg.inj (a₁:=r.2.1) (a₂:=r.2.2) e))
      he.xpos (he.drop r hz hd) (Real.exp_pos _).le (he.paid r hz)

end Band
end Arithmetic
end
end Inverse47

-- ListLower
/-!
If the physical second moment is large then the clean-list Fourier series violates the quantitative iteration bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

namespace Band
variable (b : Band)

lemma integral_gap {U : Finset ℕ} (hg : PairCell G t Γ ν) (h : Masks U A)
    (he : Envelope P Γ J X z N W) (hc : Calibration k t m z) (hn : P.count ≤ 2*m)
    (hp : P.prior.avg (P.factor ∅) ≤ Real.exp (19*z)) :
    ‖(draws P ν).integral (b.physical A δ X W) -
      (draws P ν).integral (b.series A δ X N J W)‖ ≤ Real.exp (-(20*z)) :=
  (Law.norm_integral_gap _ (b.point_gap hg h he)).trans (bill_avg hg hc hn hp)

lemma series_lower {U : Finset ℕ} (hg : PairCell G t Γ ν) (h : Masks U A)
    (he : Envelope P Γ J X z N W) (hc : Calibration k t m z) (hn : P.count ≤ 2*m)
    (hp : P.prior.avg (P.factor ∅) ≤ Real.exp (19*z))
    (hl : Real.exp (-(10*z)) ≤ ‖(draws P ν).integral (b.physical A δ X W)‖) :
    Real.exp (-(55*z)) < ‖(draws P ν).integral (b.series A δ X N J W)‖ := by
  by_contra! hh
  have hg' := b.integral_gap (δ:=δ) hg h he hc hn hp
  have hu := plus hg' (up hh (v:=-(20*z)) (by linarith [hc.unit]))
  have hs := (hl.trans (norm_le_norm_sub_add _ _)).trans hu
  exact (Real.exp_lt_exp.mpr (show -(20*z)+1 < -(10*z) by linarith only [hc.unit])).not_ge hs

end Band
end Arithmetic
end
end Inverse47

