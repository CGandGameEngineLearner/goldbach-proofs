import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup050

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerSmall
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {α β γ : Type*} [DecidableEq γ] {T : Finset α} {U : Finset β} {f g : α → β} {tag : β → γ}
  {D : ℕ}

theorem pair_fiber (hf : ∀ p∈T,f p∈U) (hg : ∀ p∈T,g p∈U)
    (hi : ∀ p q, f p=f q → g p=g q → p=q)
    (he : ∀ p∈T,∀ q∈T, f p=f q → tag (g p)=tag (g q))
    (ht : ∀ y,(U.filter (tag · = y)).card ≤ D) (z : β → ℂ) :
    (∑ p∈T, ‖z (f p)‖^2) ≤ (D:ℝ)*(∑ p∈U, ‖z p‖^2) := by
  rw [←sum_fiberwise_of_maps_to hf,mul_sum]
  apply sum_le_sum
  intro y _
  let S := T.filter (f · = y)
  have hc : S.card ≤ D := by
    rcases S.eq_empty_or_nonempty with hs|⟨p,hp⟩
    · simp [hs]
    apply le_trans _ (ht (tag (g p)))
    apply card_le_card_of_injOn g
    · intro q hq
      obtain ⟨hq',heq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hg _ hq',he q hq' _ (mem_filter.mp hp).1
        (heq.trans (mem_filter.mp hp).2.symm)⟩
    · exact fun a ha b hb h => hi a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  calc
    _ = ∑ _∈S, ‖z y‖^2 := sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2]
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];gcongr

theorem short_sum {V : Finset (β × β)} (h : ∀ p∈V,p.1∈U ∧ p.2∈U)
    (hl : ∀ p∈V,∀ q∈V,p.1=q.1 → tag p.2=tag q.2)
    (hr : ∀ p∈V,∀ q∈V,p.2=q.2 → tag p.1=tag q.1)
    (ht : ∀ y,(U.filter (tag · = y)).card ≤ D) (z : β → ℂ) :
    ‖∑ p∈V,pairTerm z p‖≤(D:ℝ)*(∑ p∈U,‖z p‖^2) := by
  have h₁ := pair_fiber (f:=Prod.fst) (g:=Prod.snd)
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2) (fun _ _ => Prod.ext) hl ht z
  have h₂ := pair_fiber (f:=Prod.snd) (g:=Prod.fst)
    (fun p hp => (h p hp).2) (fun p hp => (h p hp).1) (fun _ _ a b => Prod.ext b a) hr ht z
  have ha := add_le_add h₁ h₂
  rw [←sum_add_distrib] at ha
  apply le_trans (norm_sum_le _ _)
  have hq : 2*(∑ p∈V,‖pairTerm z p‖) ≤
      ∑ p∈V,(‖z p.1‖^2+‖z p.2‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [pairTerm,norm_mul,RCLike.norm_conj]
    linarith only [sq_nonneg (‖z p.1‖-‖z p.2‖)]
  linarith only [ha,hq]
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerBill
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {G : Grid} {r : Ranges} {k H N Y : ℕ} {X h Z A P E : ℝ} {d : ℤ}

def basic (r : Ranges) (A : ℝ) :=
  let D := tau (r.y+2)
  (D:ℝ)*((D:ℝ)^3*(3*((10*r.y:ℕ):ℝ)*A))

def Bid (r : Ranges) (k N : ℕ) (d : ℤ) (X h A P E : ℝ) :=
  0≤E ∧ ((k:ℝ)*basic r A ≤ r.stepK*E ∨ Fit r k N d X h A P E)

def bill (r : Ranges) (A E : ℝ) :=
  basic r A+2*(r.stepK*E+r.stepK*E)

theorem Bid.mono {E' : ℝ} (he : E≤E') (h₀ : Bid r k N d X h A P E) :
    Bid r k N d X h A P E' := by
  refine ⟨h₀.1.trans he,h₀.2.imp (fun h => h.trans (by gcongr)) ?_⟩
  rintro ⟨Y,c,hy⟩
  refine ⟨Y,c,hy.trans ?_⟩
  have := h₀.1
  gcongr

theorem split_any {K : ℕ} {B : ℝ} (hs : 0≤B) (he : 0≤E) (f : ℕ → ℂ)
    (h : ∀ k∈Icc 1 K, ‖f k‖≤B)
    (ha : ∀ k∈Icc 1 K, (k:ℝ)*B ≤ K*E ∨ ‖f k‖≤E) :
    ‖∑ k∈Icc 1 K,f k‖ ≤ K*E+K*E := by
  let S : Finset ℕ := insert 0 ((Icc 1 K).filter (fun k : ℕ => (k:ℝ)*B ≤ K*E))
  have hv : S.Nonempty := ⟨0,mem_insert_self ..⟩
  let L := S.max' hv
  have hl : (L:ℝ)*B≤K*E := by
    have hL : L∈S := max'_mem _ _
    rcases mem_insert.mp hL with h₁|h₂
    · rw [h₁,Nat.cast_zero,zero_mul]
      positivity
    · exact (mem_filter.mp h₂).2
  apply le_trans _ (add_le_add_left hl _)
  apply Bal.split_cost hs he f h
  intro k hk he
  exact (ha k hk).resolve_left fun ha => he.not_ge
    (le_max' S k (mem_insert_of_mem (mem_filter.mpr ⟨hk,ha⟩)))
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerTiny
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

namespace Plus
open Hit

theorem tiny {U : Finset Hit} {k D Y : ℕ}
    (hg : ∀ p∈U,good p) (hx : ∀ p∈U,p.prod+2≤Y) (hd : Mat.tauBound Y D) (z : Hit → ℂ) :
    ‖∑ p∈Hit.layer U k,pairTerm z p‖≤(D:ℝ)*(∑ p∈U,‖z p‖^2) := by
  have desc (p : Hit×Hit) (hp : p∈Hit.layer U k) :
      p.1∈U ∧ p.2∈U ∧ p.1.out=p.2.out ∧ p.2.n=p.1.n+k*p.1.r := by
    obtain ⟨hh,he⟩ := mem_filter.mp hp
    obtain ⟨l,t,g,_⟩ := mem_off.mp hh
    have hw := (ord hg hh).1
    rw [he] at hw
    exact ⟨l,t,g,hw.symm⟩
  apply short_sum (tag:=fun p : Hit => (p.out,p.n)) (fun p hp => ⟨(desc p hp).1,(desc p hp).2.1⟩) _ _ (diag_count hg hx hd) z
  · intro p hp q hq he
    obtain ⟨_,_,hl,hn⟩ := desc p hp
    obtain ⟨_,_,hl',hn'⟩ := desc q hq
    exact Prod.ext (by rw [←hl,←hl',he]) (by rw [hn,hn',he])
  · intro p hp q hq he
    obtain ⟨_,_,hl,hn⟩ := desc p hp
    obtain ⟨_,_,hl',hn'⟩ := desc q hq
    have hr : p.1.r=q.1.r := (Prod.mk.inj (show p.1.out=q.1.out by rw [hl,hl',he])).2
    rw [hr,he] at hn
    exact Prod.ext (by rw [hl,hl',he]) (add_right_cancel (hn.symm.trans hn'))
end Plus
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerPay
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

namespace Plus
open Hit
theorem save {r : Ranges} {X h A P E ξ : ℝ} {H N : ℕ}
    (hr : r.Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (hmesh : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hy : 0<r.y) (hb : 0<fine r) (hfb : fine r ≤ h)
    (hc : ∀ k∈Icc 1 r.stepK,Bid r k N (-2) X h A P E)
    (hsmall : ((r.outer H).card:ℝ)*bill r A E ≤ (X^(1-ξ/4))^2) :
    Saving r H X h A P ξ := by
  intro U F a w z f hen hf ho ht hw hz hw' ha
  have hlo : 2*r.m₀≤H := hr.lowM
  have hl : X ≤ ((H*r.n₀:ℕ):ℝ) := hr.low.trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
  have hj : fine r*((10*r.y:ℕ):ℝ)=2*π := div_mul_cancel₀ _ (by positivity)
  have hp := hen.locate hf hl hx hr.log
  have ha' : band F (fine r) := fun n hn =>
    (mul_le_mul_of_nonneg_right hfb (abs_nonneg _)).trans (hw' n hn)
  have hd' : Hit.bulk F a X U ≤ 3*((10*r.y:ℕ):ℝ)*A :=
    (hp.cost hx hb hj (fine_size hy) ha' a).trans
      (mul_le_mul_of_nonneg_left ha.l2 (by positivity))
  have hg (p) (h' : p∈U) := hf.good h'
  have hd := tau_bound (r.y+2)
  have hq (p) (hp' : p∈U) := (hp _ (mem_image_of_mem Hit.prod hp')).2.1
  have hmo (p) (hp : p∈U) := (hen.bounds hf hp).1
  have hK (p) (hp : p∈U) : p.n≤r.stepK*p.r := by
    have a := hen.bounds hf hp
    exact (mem_Icc.mp a.2).2.trans (r.stepK_ok.trans (Nat.mul_le_mul_left _
      (mem_Icc.mp (mem_product.mp a.1).2).1))
  have hi := (inner_cost hg hq hd (fun p h => hw _ _ _ ((hf p).mp h).1)).trans
    (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hi' := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) (tau (r.y+2)))
  have hbasic : 0≤basic r A :=
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))).trans hi'
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans _ hsmall
  apply (bilinear (g:=Hit.n) hmo (inner F a X w) z hz
    (diag_count hg (fun p hp => Nat.add_le_add_right (hq p hp) 2) hd)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add hi' ?_
  rw [hf.off_eq hK]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply split_any hbasic he (layerSum U F a X w)
  · intro k _
    exact (tiny (k:=k) hg (fun p hp => Nat.add_le_add_right (hq p hp) 2) hd _).trans hi'
  · intro k hk
    exact (hc k hk).2.imp_right (layer hr hu hn hmesh hs hm ht (mem_Icc.mp hk).1
      hx hh he hf ho hw hw' ha hen)
end Plus
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerDebit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower
namespace Minus
open Back.Hit

theorem tiny {U : Finset Back.Hit} {k D Y : ℕ}
    (hg : ∀ p∈U,good p) (hx : ∀ p∈U,p.prod+2≤Y) (hd : Mat.tauBound Y D) (z : Back.Hit → ℂ) :
    ‖∑ p∈Back.Hit.layer U k,pairTerm z p‖≤(D:ℝ)*(∑ p∈U,‖z p‖^2) := by
  have desc (p : Back.Hit×Back.Hit) (hp : p∈Back.Hit.layer U k) :
      p.1∈U ∧ p.2∈U ∧ p.1.out=p.2.out ∧ p.2.n=p.1.n+k*p.1.r := by
    obtain ⟨hh,he⟩ := mem_filter.mp hp
    obtain ⟨l,t,g,_⟩ := mem_off.mp hh
    have hw := (ord hg hh).1
    rw [he] at hw
    exact ⟨l,t,g,hw.symm⟩
  apply short_sum (tag:=fun p : Back.Hit => (p.out,p.n)) (fun p hp => ⟨(desc p hp).1,(desc p hp).2.1⟩) _ _ (diag_count hg hx hd) z
  · intro p hp q hq he
    obtain ⟨_,_,hl,hn⟩ := desc p hp
    obtain ⟨_,_,hl',hn'⟩ := desc q hq
    exact Prod.ext (by rw [←hl,←hl',he]) (by rw [hn,hn',he])
  · intro p hp q hq he
    obtain ⟨_,_,hl,hn⟩ := desc p hp
    obtain ⟨_,_,hl',hn'⟩ := desc q hq
    have hr : p.1.r=q.1.r := (Prod.mk.inj (show p.1.out=q.1.out by rw [hl,hl',he])).2
    rw [hr,he] at hn
    exact Prod.ext (by rw [hl,hl',he]) (add_right_cancel (hn.symm.trans hn'))

theorem save {r : Ranges} {X h A P E ξ : ℝ} {H N : ℕ}
    (hr : (flip r).Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (hmesh : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hy : 0<r.y) (hb : 0<Back.fine (flip r)) (hfb : Back.fine (flip r) ≤ h)
    (hc : ∀ k∈Icc 1 r.stepK,Bid r k N 2 X h A P E)
    (hsmall : (((flip r).outer H).card:ℝ)*bill r A E ≤ (X^(1-ξ/4))^2) :
    Back.Saving (flip r) H X h A P ξ := by
  intro U F a w z f hen hf ho ht hw hz hw' ha
  have hlo : 2*r.m₀≤H := hr.lowM
  have hl : X ≤ ((H*r.n₀:ℕ):ℝ) := hr.low.trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (show r.m₀≤H by omega)))
  have hj : Back.fine (flip r)*((10*r.y:ℕ):ℝ)=2*π := div_mul_cancel₀ _ (by have : 0<(flip r).y := hy; positivity)
  have hp := Back.Ranges.Encloses.locate (d:=flip r) hen hf hl hx hr.log
  have ha' : band F (Back.fine (flip r)) := fun n hn =>
    (mul_le_mul_of_nonneg_right hfb (abs_nonneg _)).trans (hw' n hn)
  have hd' : Back.Hit.bulk F a X U ≤ 3*((10*r.y:ℕ):ℝ)*A :=
    (hp.cost hx hb hj (Back.fine_size (r:=flip r) hy) ha' a).trans
      (mul_le_mul_of_nonneg_left ha.l2 (by positivity))
  have hg (p) (h' : p∈U) := hf.good h'
  have hd := tau_bound (r.y+2)
  have hq (p) (hp' : p∈U) := (hp _ (mem_image_of_mem Back.Hit.prod hp')).2.1
  have hmo (p) (hp : p∈U) := (hen.bounds hf hp).1
  have hK (p) (hp : p∈U) : p.n≤r.stepK*p.r := by
    have a := hen.bounds hf hp
    exact (mem_Icc.mp a.2).2.trans (r.stepK_ok.trans (Nat.mul_le_mul_left _
      (mem_Icc.mp (mem_product.mp a.1).2).1))
  have hi := (inner_cost hg hq hd (fun p h => hw _ _ _ ((hf p).mp h).1)).trans
    (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hi' := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) (tau (r.y+2)))
  have hbasic : 0≤basic r A :=
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))).trans hi'
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans _ hsmall
  apply (bilinear (g:=Back.Hit.n) hmo (inner F a X w) z hz
    (diag_count hg (fun p hp => Nat.add_le_add_right (hq p hp) 2) hd)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add hi' ?_
  rw [hf.off_eq hK]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply split_any hbasic he (layerSum U F a X w)
  · intro k _
    exact (tiny (k:=k) hg (fun p hp => Nat.add_le_add_right (hq p hp) 2) hd _).trans hi'
  · intro k hk
    exact (hc k hk).2.imp_right (layer hr hu hn hmesh hs hm ht (mem_Icc.mp hk).1
      hx hh he hf ho hw hw' ha hen)
end Minus
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerForm
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

structure Zone (b x y : ℝ) : Prop where
  base : 1/3 ≤ b
  lo : 0 ≤ x
  lt : x<b
  high : b ≤ x+y
  room : 0<1-b-x-2*y

variable {ι : Type*}

structure Form (s : Scale ι) (r : ι → Ranges) (b x y : ℝ) : Prop extends Zone b x y where
  m₀ : Count s (fun i => (r i).m₀) (1-b)
  m₁ : Count s (fun i => (r i).m₁) (1-b)
  n₀ : Count s (fun i => (r i).n₀) b
  n₁ : Count s (fun i => (r i).n₁) b
  r₀ : Count s (fun i => (r i).r₀) x
  r₁ : Count s (fun i => (r i).r₁) x
  s₀ : Count s (fun i => (r i).s₀) y
  s₁ : Count s (fun i => (r i).s₁) y

structure Test (s : Scale ι) (r : ι → Ranges) (H N : ι → ℕ)
    (h A P : ι → ℝ) (b x y u : ℝ) : Prop extends Form s r b x y where
  loc : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i)
  mesh : ∀ᶠ i in s.l,h i*N i=2*π
  inverse : Rate s h (-(1/3))
  gridN : Count s N (1/3)
  l2 : Rate s A 0
  peak : Rate s P (-u)

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}
namespace Zone
variable (a : Zone b x y)
include a
theorem yp : 0<y := by linarith only [a.lt,a.high]
theorem xp : 0<x := by linarith only [a.room,a.high,a.base]
theorem max : b<1/2 := by linarith only [a.room,a.high,a.lt]
theorem small : b-x<1/3 := by linarith only [a.room,a.high,a.base]
theorem level : x+y<1/2 := by linarith only [a.room,a.lt]
end Zone

namespace Form
variable (a : Form s r b x y)
include a

theorem ysize : Count s (fun i => (r i).y) 1 := (a.m₁.mul a.n₁).adjust (by ring)
theorem sites : Count s (fun i => Tower.sites (r i)) 1 :=
  (a.ysize.mul (((a.ysize.add (s.c 2)).tau_rate).pow 4)).adjust (by norm_num)
theorem low : Count s (fun i => (r i).lo) (x+2*y) :=
  ((a.r₀.mul a.s₀).mul a.s₀).adjust (by ring)
theorem upper : Count s (fun i => (r i).hi) (x+2*y) :=
  ((a.r₁.mul a.s₁).mul a.s₁).adjust (by ring)
theorem depth : Count s (fun i => 2^(r i).depth) (1-b-x-2*y) :=
  (a.m₀.div a.upper (by linarith only [a.room])).dyadic.adjust (by ring)
theorem span : Rate s (fun i => (r i).span) (-(1-b-x-2*y)) :=
  (a.upper.rate.div a.m₀.rate).adjust (by ring)
theorem stepK : Count s (fun i => (r i).stepK) (b-x) :=
  (a.n₁.rate.div a.r₀.rate).integer (sub_nonneg.mpr a.lt.le)
theorem length : Count s (fun i => (r i).length) (1-x-y) := by
  have h₂ := s.fixed (by norm_num : (0:ℝ)<2)
  exact (((a.ysize.rate.add h₂).div (a.r₀.rate.mul a.s₀.rate)).adjust
    (show max (1:ℝ) 0-(x+y)=1-x-y by rw [max_eq_left (by norm_num)];ring)).integer
    (by linarith only [a.toZone.level])

theorem index : Count s (fun i => (r i).index 1) (1-b-x-2*y) := by
  have h₂ := s.fixed (by norm_num : (0:ℝ)<2)
  have hu := (h₂.mul (s.c 1).rate).mul a.length.rate
  exact ((hu.div (a.n₀.rate.mul a.s₀.rate)).adjust (by ring)).integer a.room.le

theorem limit : Count s (fun i => (r i).limit) (1+b-x+y) := by
  have hd := a.n₁.mul a.s₁
  refine ((hd.pow 2).maximum (hd.mul (a.s₁.mul a.length))).adjust ?_
  push_cast
  rw [max_eq_right (by linarith only [a.room,a.toZone.yp])]
  ring
end Form
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerCover
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}

def Known (s : Scale ι) (r : ι → Ranges) (h : ι → ℝ) (b x y u : ℝ) (d : ℤ) :=
  ∀ k : ι → ℕ, Count s k (b-x) →
    ∃ (v : ℝ) (Y : ι → ℕ), v<1+min (1-b-x-2*y) (2*u) ∧ Count s Y v ∧
      ∀ᶠ i in s.l, Nonempty (Plan (r i) (k i) d (s.X i) (h i) (Y i))

namespace Test
variable (a : Test s r H N h A P b x y u)
include a

theorem basic_rate : Rate s (fun i => basic (r i) (A i)) 1 := by
  have hd := (a.toForm.ysize.add (s.c 2)).tau_rate
  have hc := (((s.c 10).mul a.toForm.ysize).rate.smul (by norm_num : (0:ℝ)<3)).mul a.l2
  exact (hd.rate.mul ((hd.rate.pow 3).mul hc)).adjust (by norm_num)

theorem full (hk : Count s k (b-x)) (ht : Known s r h b x y u d) :
    Economy s (fun i => Bid (r i) (k i) (N i) d (s.X i) (h i) (A i) (P i)) := by
  obtain ⟨v,Y,hv,hY,hp⟩ := ht k hk
  let f := min (1-b-x-2*y) (2*u)
  let t := (1+f-v)/4
  have hh : v<1+f := hv
  have he : 0<t := by unfold t;linarith
  have hc := s.rpower (1-t)
  have hf := flex_rate a.toForm.depth a.toForm.span (a.toForm.span.div a.gridN.rate)
    a.inverse a.l2 a.peak
  have hj : Rate s (fun i => (2:ℝ)^(r i).depth) (1-b-x-2*y) := by
    simpa using a.toForm.depth.rate
  have hq := (hj.mul hc).pow 2
  have hgain : v+(1+2*(1-b-x-2*y)-f)<(2:ℕ)*((1-b-x-2*y)+(1-t)) := by
    unfold t
    push_cast
    linarith only [hh]
  refine ⟨1-t,_,by linarith,hc,?_⟩
  filter_upwards [hc.pos,hp,(hY.rate.mul hf).lt hq hgain] with i hi ht hv
  exact ⟨hi.le,Or.inr ⟨Y i,ht,hv.le⟩⟩

theorem all_bids (hs : s.Ultra) (ht : Known s r h b x y u d) :
    Economy s (fun i E => ∀ k∈Icc 1 (r i).stepK,
      Bid (r i) k (N i) d (s.X i) (h i) (A i) (P i) E) := by
  have hK := a.toForm.stepK
  refine Economy.every (q:=fun i k => Bid (r i) k (N i) d (s.X i) (h i) (A i) (P i))
    (hK.pos.mono fun i hi => nonempty_Icc.mpr hi) (fun i j _ _ he => Bid.mono he) ?_
  intro j hj
  obtain ⟨c,_,hc,hj'⟩ := hs.between (v:=fun i => (j i:ℝ)) (s.c 1).rate hK.rate
    (hj.mono fun i hi => Nat.cast_le.mpr (mem_Icc.mp hi).1)
    (hj.mono fun i hi => Nat.cast_le.mpr (mem_Icc.mp hi).2)
  rcases hc.eq_or_lt with rfl|hc
  · exact a.full hj' ht
  · let z := (hj'.mul a.basic_rate).div hK.rate
    refine ⟨_,_,by show c+1-(b-x)<1;linarith,z,?_⟩
    filter_upwards [z.pos,hK.pos] with i hi hp
    exact ⟨hi.le,Or.inl (by rw [mul_div_cancel₀ _ (by positivity)])⟩

end Test
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerSave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}

def sign (σ : Bool) : ℤ := if σ then 2 else -2

def Saved (σ : Bool) (r : Ranges) (H : ℕ) (X h A P ξ : ℝ) : Prop :=
  if σ then Back.Saving (flip r) H X h A P ξ else Saving r H X h A P ξ

namespace Test
variable (a : Test s r H N h A P b x y u)
include a

theorem charge (he : Rate s E t) (ht : t<1) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ᶠ i in s.l,
      (((r i).outer (H i)).card:ℝ)*bill (r i) (A i) (E i)≤(s.X i^(1-ξ/4))^2 := by
  have hj := a.toForm.stepK.rate.mul he
  have hv := a.basic_rate.add ((hj.add hj).smul (by norm_num : (0:ℝ)<2))
  have hu := (a.m₁.mul (a.r₁.inc a.lo)).rate
  let ξ := min (b-x) (1-t)
  have hp : 0<ξ := lt_min (sub_pos.mpr a.lt) (by linarith)
  have hh : 1-b+x+max 1 (b-x+t)<(2:ℕ)*(1-ξ/4) := by
    have hl : ξ≤b-x := min_le_left .. 
    have hr : ξ≤1-t := min_le_right ..
    push_cast
    rw [add_max]
    exact max_lt (by linarith) (by linarith)
  have hbound := (hu.mul hv).lt ((s.rpower (1-ξ/4)).pow 2) (by simpa only [max_self] using hh)
  refine ⟨ξ,hp,?_⟩
  filter_upwards [hv.pos,hbound] with i hv hi
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Ranges.size_le _ _)) hv.le).trans hi.le

theorem finer : Rate s (fun i => fine (r i)) (-1) :=
  ((s.fixed (by positivity : (0:ℝ)<2*π)).div ((s.c 10).mul a.toForm.ysize).rate).adjust
    (by norm_num)

theorem save (hs : s.Ultra) {σ : Bool} (ht : Known s r h b x y u (sign σ)) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ᶠ i in s.l,Saved σ (r i) (H i) (s.X i) (h i) (A i) (P i) ξ := by
  obtain ⟨t,E,ht,hE,hb⟩ := a.all_bids hs ht
  obtain ⟨ξ,hξ,hq⟩ := a.charge hE ht
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [hE.pos,hb,hq,a.loc,a.n₀.pos,a.gridN.pos,a.mesh,a.toForm.upper.pos,
    a.toForm.upper.le a.m₀ (by linarith only [a.room]),s.rate.pos,a.inverse.pos,
    a.toForm.ysize.pos,a.finer.pos,a.finer.lt a.inverse (by norm_num)] with
    i he hb hq hl hn hu hm hh hg hx ha hy h₁ h₂
  cases σ
  · exact Plus.save hl hn hu hm hh hg hx ha he.le hy h₁ h₂.le hb hq
  · have hw : (flip (r i)).Positioned (H i) (s.X i) := ⟨hl.lowM,hl.low,hl.log⟩
    exact Minus.save hw hn hu hm hh hg hx ha he.le hy h₁ h₂.le hb hq
end Test
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerGoal
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

open Rect Kernel
variable {ι : Type*} {s : Scale ι} {D : ι → Domain} {V : ι → Finset ℕ} {N : ι → ℕ}
  {Q : ι → Factors} {σ : Bool} {A P : ι → ℝ} {b x y u : ℝ}

theorem test (h : Work s D V σ N A P b u) (hq : Split s V Q x y)
    (hz : Zone b x y) :
    Test s (fun i => Plus.box (D i) (Q i)) (fun i => (D i).H)
      (fun i => finer (N i)) (fun i => delta (N i)) A P b x y u := by
  refine ⟨⟨hz,h.left,h.right,h.lo,h.hi,hq.lo,hq.hi,hq.low,hq.high⟩,?_,
    h.mesh_eq,(fine_rate h.freq).2,(fine_rate h.freq).1,h.l2,h.peak⟩
  filter_upwards [h.fit] with i hi
  cases σ
  · exact Plus.positioned hi _
  · have hp := Minus.positioned hi (Q i)
    exact ⟨hp.lowM,hp.low,hp.log⟩

theorem goal (hs : s.Ultra) (h : Work s D V σ N A P b u)
    (hq : Split s V Q x y) (hz : Zone b x y)
    (ht : Known s (fun i => Plus.box (D i) (Q i)) (fun i => delta (N i))
      b x y u (sign σ)) : Goal s D V σ N A P := by
  obtain ⟨ξ,hξ,hh⟩ := (Tower.test h hq hz).save hs ht
  refine h.finish hξ ?_
  filter_upwards [hh,hq.valid,h.fit] with i hi hv hf
  cases σ
  · exact Plus.bilinear hv hf hi
  · exact Minus.bilinear hv hf hi
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerGrid
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}
variable {G : ι → Grid} {v : ℝ}

structure Sizes (s : Scale ι) (G : ι → Grid) (b y v : ℝ) : Prop where
  amp : Count s (fun i => (G i).A.natAbs) 0
  row : Count s (fun i => (G i).R.natAbs) b
  col : Count s (fun i => (G i).S.natAbs) y
  up : Count s (fun i => (G i).K.natAbs) (b-1/3)
  down : Count s (fun i => (G i).V.natAbs) v

def amp (r : Ranges) (k : ℕ) (X : ℝ) :=
  ⌈max (max ((r.n₁:ℝ)/r.n₀) ((r.s₁:ℝ)/r.s₀)) (Bal.amp r X k)+1⌉₊

theorem frame {r : Ranges} {k : ℕ} {X : ℝ} {G : Grid}
    (hn : 0<r.n₀) (ha : G.A=(amp r k X:ℤ)) (hr : G.R=(r.n₀:ℤ))
    (hs : G.S=(r.s₀:ℤ)) : Frame r k X G := by
  have hv := max_le_iff.mp (ceil_large (max (max ((r.n₁:ℝ)/r.n₀)
    ((r.s₁:ℝ)/r.s₀)) (Bal.amp r X k)))
  have hh := max_le_iff.mp hv.1
  refine ⟨hr,hs,?_,?_,?_⟩
  · rw [ha,hr]
    exact_mod_cast (div_le_iff₀ (by positivity)).mp hh.1
  · rw [ha,hs]
    have := r.spos
    exact_mod_cast (div_le_iff₀ (by positivity)).mp hh.2
  · rw [ha,Int.cast_natCast]
    exact hv.2

theorem Form.amp (a : Form s r b x y) (hk : Count s k (b-x)) :
    Count s (fun i => Tower.amp (r i) (k i) (s.X i)) 0 := by
  have hg := ((a.m₀.mul hk).mul a.r₀).adjust (show 1-b+(b-x)+x=1 by ring)
  have hs := ((a.span.mul a.m₁.rate).div a.low.rate).adjust
    (show -(1-b-x-2*y)+(1-b)-(x+2*y)=0 by ring)
  have ha : Rate s (fun i => Bal.amp (r i) (s.X i) (k i)) 0 :=
    ((((s.fixed zero_lt_one).add (s.rate.div hg.rate)).add (a.ysize.rate.div s.rate)).add
      hs).adjust (by norm_num)
  have hm := (a.n₁.rate.div a.n₀.rate).maximum (a.s₁.rate.div a.s₀.rate)
  exact ((hm.maximum ha).adjust (by simp)).integer le_rfl

theorem Form.grid (a : Form s r b x y) (hk : Count s k (b-x))
    (hh : Rate s h (-(1/3))) (h₁ : b-1/3<v) (h₂ : v<b) :
    ∃ G : ι → Grid, Sizes s G b y v ∧ ∀ᶠ i in s.l, Frame (r i) (k i) (s.X i) (G i) := by
  let W := fun i => Tower.amp (r i) (k i) (s.X i)
  let T := fun i => (r i).widthK (h i)
  let V := fun i => ⌈s.X i^v+1⌉₊
  have hw : Count s W 0 := a.amp hk
  have ht : Count s T (b-1/3) := ((a.n₀.rate.mul hh).adjust (by ring)).integer
    (sub_nonneg.mpr a.base)
  have hv : Count s V v := (s.rpower _).integer (by linarith only [a.base,h₁])
  let P := fun i (g : Grid) => g.A=(W i:ℤ) ∧ g.R=(↑(r i).n₀:ℤ) ∧
    g.S=(↑(r i).s₀:ℤ) ∧ g.K=(T i:ℤ) ∧ g.V=(V i:ℤ)
  have hex : ∀ᶠ i in s.l,∃ g,P i g := by
    filter_upwards [hw.pos,a.n₀.pos,a.s₀.pos,ht.pos,ht.le hv h₁,hv.le a.n₀ h₂]
      with i hw hn hs ht htv hvn
    exact ⟨⟨W i,(r i).n₀,(r i).s₀,T i,V i,by omega,by omega,by omega,by omega,
      by omega,by omega⟩,rfl,rfl,rfl,rfl,rfl⟩
  let G := fun i => if j : ∃ g,P i g then Classical.choose j else
    (⟨1,1,1,1,1,le_rfl,by decide,by decide,by decide,le_rfl,le_rfl⟩ : Grid)
  have hp : ∀ᶠ i in s.l,P i (G i) := by
    filter_upwards [hex] with i hi
    rw [show G i=Classical.choose hi by simp [G,hi]]
    exact Classical.choose_spec hi
  refine ⟨G,⟨hw.equiv ?_,a.n₀.equiv ?_,a.s₀.equiv ?_,ht.equiv ?_,hv.equiv ?_⟩,?_⟩
  · filter_upwards [hp] with i hi using by rw [hi.1,Int.natAbs_natCast]
  · filter_upwards [hp] with i hi using by rw [hi.2.1,Int.natAbs_natCast]
  · filter_upwards [hp] with i hi using by rw [hi.2.2.1,Int.natAbs_natCast]
  · filter_upwards [hp] with i hi using by rw [hi.2.2.2.1,Int.natAbs_natCast]
  · filter_upwards [hp] with i hi using by rw [hi.2.2.2.2,Int.natAbs_natCast]
  · filter_upwards [hp,a.n₀.pos] with i hi hn using frame hn hi.1 hi.2.1 hi.2.2.1
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerNarrow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}
variable {G : ι → Grid} {o : Bool} {v : ℝ} {B D : ι → ℕ}

def needed (g : Grid) (o : Bool) (L : ℕ) (h : ℝ) (k : ℤ) :=
  max (max (((highD g:ℝ)^2*width g h)/((g.K:ℝ)*g.R*g.S*g.S))
    ((highD g:ℝ)*L*width g h/((g.R:ℝ)*(Pin.radius g o:ℝ))))
    ((highD g:ℝ)*L*width g h*(g.K:ℝ)^2/(|(k:ℝ)| * (g.R:ℝ)^2))

def allowance (g : Grid) (o : Bool) (L : ℕ) (h : ℝ) (k : ℤ) :=
  ⌈needed g o L h k+1⌉₊

theorem allow {g : Grid} {L : ℕ} {k : ℤ} {h : ℝ} (hp : 0< |(k:ℝ)|)
    (he : |(k:ℝ)| *(((highD g:ℝ)^2)*width g h) < (lowD g:ℝ)^2) :
    Narrow g o k (allowance g o L h k) L h := by
  have hr := g.pr;have hk := g.pk;have hs := g.ps
  have hv : 0<Pin.radius g o := by cases o;exact mul_pos hr hs;exact g.pv
  have hl : needed g o L h k ≤ (allowance g o L h k:ℝ) := ceil_large _
  unfold needed at hl
  obtain ⟨ht,hx⟩ := max_le_iff.mp hl
  obtain ⟨hu,hw⟩ := max_le_iff.mp ht
  constructor
  · push_cast
    rw [mul_assoc (↑(allowance g o L h k):ℝ)]
    exact (div_le_iff₀ (by positivity)).mp hu
  · push_cast
    exact he
  · push_cast
    exact (div_le_iff₀ (by positivity)).mp hw
  · push_cast
    rw [mul_assoc (↑(allowance g o L h k):ℝ)]
    exact (div_le_iff₀ (by positivity)).mp hx

theorem shift_rate (hk : Count s k (b-x)) (hd : |d|=2) :
    Rate s (fun i => |((↑(k i)*d:ℤ):ℝ)|) (b-x) := by
  apply (hk.rate.smul (by norm_num : (0:ℝ)<2)).congr
  exact Eventually.of_forall fun i => by
    dsimp only
    rw [Int.cast_mul,abs_mul,←Int.cast_abs,←Int.cast_abs,hd,abs_of_nonneg
      (Int.natCast_nonneg _),Int.cast_natCast,Int.cast_ofNat,mul_comm]

namespace Sizes
variable (g : Sizes s G b y v)
include g

theorem reA : Rate s (fun i => ((G i).A:ℝ)) 0 :=
  g.amp.of_int_pos fun i => (G i).pt
theorem reR : Rate s (fun i => ((G i).R:ℝ)) b :=
  g.row.of_int_pos fun i => (G i).pr
theorem reS : Rate s (fun i => ((G i).S:ℝ)) y :=
  g.col.of_int_pos fun i => (G i).ps
theorem reK : Rate s (fun i => ((G i).K:ℝ)) (b-1/3) :=
  g.up.of_int_pos fun i => (G i).pk
theorem reV : Rate s (fun i => ((G i).V:ℝ)) v :=
  g.down.of_int_pos fun i => (G i).pv

theorem bottom : Rate s (fun i => (lowD (G i):ℝ)) (b+y) := by
  simp only [lowD,Int.cast_mul]
  exact g.reR.mul g.reS

theorem ceiling : Rate s (fun i => (highD (G i):ℝ)) (b+y) := by
  simp only [highD,Int.cast_mul]
  exact ((g.reA.mul g.reR).mul (g.reA.mul g.reS)).adjust (by ring)

theorem width_rate (hh : Rate s h (-(1/3))) :
    Rate s (fun i => width (G i) (h i)) (-(1/3)) := by
  have hx := (g.reA.pow 2).smul (by norm_num : (0:ℝ)<2)
  have hu := (g.reA.add hx).add (s.fixed (by norm_num : (0:ℝ)<2))
  exact (hu.mul hh).adjust (by norm_num)

theorem radius (o : Bool) :
    Rate s (fun i => (Pin.radius (G i) o:ℝ)) (if o then v else b+y) := by
  cases o
  · simpa only [Pin.radius,Bool.false_eq_true,ite_false,Int.cast_mul] using g.reR.mul g.reS
  · exact g.reV

theorem budget (a : Form s r b x y) (hk : Count s k (b-x)) (hd : |d|=2)
     (ho : o=true → 2/3-x≤v) (hh : Rate s h (-(1/3))) :
    Count s (fun i => allowance (G i) o (r i).length (h i) ((k i:ℤ)*d)) 0 := by
  have hv := g.width_rate hh
  have hw := ((g.ceiling.pow 2).mul hv).div (((g.reK.mul g.reR).mul g.reS).mul g.reS)
  have hq := ((g.ceiling.mul a.length.rate).mul hv).div (g.reR.mul (g.radius o))
  have hl := (((g.ceiling.mul a.length.rate).mul hv).mul (g.reK.pow 2)).div
    ((shift_rate hk hd).mul (g.reR.pow 2))
  refine (((hw.maximum hq).maximum hl).adjust ?_).integer le_rfl
  push_cast
  rw [show 2*(b+y)+-(1/3)-(b-1/3+b+y+y)=0 by ring]
  rw [show b+y+(1-x-y)+-(1/3)+2*(b-1/3)-(b-x+2*b)=0 by ring]
  rw [max_assoc]
  apply max_eq_left
  apply max_le _ le_rfl
  split_ifs with hl
  · linarith only [ho hl]
  · linarith only [a.high,a.base]

theorem narrow (a : Form s r b x y) (hk : Count s k (b-x))
    (hh : Rate s h (-(1/3))) (hd : |d|=2) :
    ∀ᶠ i in s.l,Narrow (G i) o ((k i:ℤ)*d)
      (allowance (G i) o (r i).length (h i) ((k i:ℤ)*d)) (r i).length (h i) := by
  have ht := shift_rate hk hd
  have hu := ht.mul ((g.ceiling.pow 2).mul (g.width_rate hh))
  filter_upwards [hu.lt (g.bottom.pow 2) (by push_cast;linarith only [a.toZone.small]),ht.pos]
    with i hi hk using allow hk hi

end Sizes
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TowerCheap
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Tower

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}
variable {G : ι → Grid} {o : Bool} {v : ℝ} {B D : ι → ℕ}
open Pin

theorem reach_rate {A B : ι → ℕ} (ha : Count s A x)
    (hb : Count s B y) (h : x≤y) : Count s (fun i => A i/B i+1) 0 := by
  have hh := ((ha.rate.div hb.rate).add (s.fixed zero_lt_one)).adjust
    (max_eq_right (sub_nonpos.mpr h))
  apply (s.fixed zero_lt_one).squeeze hh
  · exact Eventually.of_forall fun i => Nat.one_le_cast.mpr (Nat.le_add_left _ _)
  filter_upwards [hb.pos] with i hi
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (A i) (B i)

namespace Sizes
variable (g : Sizes s G b y v)
include g

theorem top : Count s (fun i => (G i).top) b := by
  simp only [Grid.top,Int.natAbs_mul]
  exact (g.amp.mul g.row).adjust (zero_add _)

theorem label : Count s (fun i => (G i).labelBound) y := by
  simp only [Grid.labelBound,Int.natAbs_mul]
  exact (g.amp.mul g.col).adjust (zero_add _)

theorem cheap (a : Zone b x y) (hk : Count s k (b-x)) (hu : x≤1/3) :
    Count s (fun i => Pin.cheap (G i) (k i)) (2*b+x-1/3) := by
  have ht := ((g.top.div hk (by linarith only [a.xp])).adjust
    (show b-(b-x)=x by ring)).inc a.lo
  have hr := reach_rate g.up.twice hk (by linarith)
  simp only [Pin.cheap,short,reach,Int.natAbs_natCast]
  exact (((g.top.cube (by linarith only [a.base])).mul (ht.cube a.lo)).mul
    ((g.up.cube (sub_nonneg.mpr a.base)).mul (hr.cube le_rfl))).adjust (by ring)

theorem tag : Count s (fun i => (G i).tagMax.natAbs) (2*b-1/3) := by
  simp only [Grid.tagMax,Int.natAbs_mul]
  exact ((((s.c 7).mul g.amp).mul g.row).mul g.up).adjust (by ring)

theorem movement : Count s (fun i => (G i).width.natAbs) v := by
  have he (g : Grid) : g.width.natAbs=g.A.natAbs*(g.A.natAbs^3+10)*g.V.natAbs := by
    rw [Grid.width,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_add_of_nonneg
      (pow_nonneg g.pt.le _) (by norm_num),Int.natAbs_pow]
    rfl
  simp only [he]
  have hu := ((g.amp.pow 3).add (s.c 10)).adjust (show max ((3:ℕ)*(0:ℝ)) 0=0 by simp)
  exact ((g.amp.mul hu).mul g.down).adjust (by ring)

theorem limit (a : Zone b x y) (hk : Count s k (b-x)) :
    Count s (fun i => Pin.limit (G i) (k i)) (b+x-1/3) := by
  simp only [Pin.limit,Int.natAbs_natCast]
  exact ((g.tag.div hk (by linarith only [a.xp,a.base])).adjust
    (show 2*b-1/3-(b-x)=b+x-1/3 by ring)).inc (by linarith only [a.xp,a.base])
end Sizes
end Tower

end ChenMoving.Mellin
end
end
