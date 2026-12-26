import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup060

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothTransfer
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

theorem near {j : Index} (hp : Back.Physical G k Z C α β L p t)
    (hq : Back.Physical G k Z C α β L q u) (hw : Narrow G o k B L h)
    (hh : 0<h) (hd : δ≤Z*h)
    (hi : ChenMoving.Mellin.Cell δ h j t.pt) (hi' : ChenMoving.Mellin.Cell δ h j u.pt) :
    Next (lateral G B) (depth G B k) p q := by
  obtain ⟨_,hm,_,_⟩ := Back.near_chart hp.reg hq.reg hd hp.room hq.room (by exact_mod_cast G.pa) hh hi hi'
  obtain ⟨⟨hx,hy,_⟩,hs⟩ := Tower.close hp hq hw hh hd hi hi'
  have hz := int_log hp.toData.sz hq.toData.sz (sizeHigh hp.toInside) (sizeHigh hq.toInside)
    hp.mid hq.mid hm
  obtain ⟨hl,hr⟩ := angle hp.toInside hq.toInside hs
  refine ⟨?_,?_,?_,hl,hr⟩
  · unfold Chisel.fst lateral
    exact_mod_cast hx
  · unfold Chisel.snd lateral
    exact_mod_cast hy
  · unfold Chisel.mid lateral
    rw [←Int.cast_sub,←Int.cast_abs]
    exact hz.trans hw.shape

abbrev side (G : Grid) := G.S.natAbs

theorem stacked (hp : Lift.Inside G (k*d) p) (hn : Pin.Natural k d R p)
    (hj : |d*p.c|≤(J:ℤ)*p.a) (hd : d≠0)
    (hs : Chunks P n p.s ∧ Chunks P n p.t) :
    Stack k d R (Low G) G.top (side G) G.labelBound (side G) G.labelBound J P n n p := by
  have hh := G.pt
  refine ⟨⟨⟨hn,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,hs⟩
  all_goals try simp only [side,Low,Grid.top,Grid.labelBound,Int.natCast_natAbs,abs_of_pos G.pr,
    abs_of_pos G.ps,abs_of_pos (mul_pos hh G.ps),abs_of_pos (mul_pos hh G.pr),
    abs_of_pos hp.s,abs_of_pos hp.t]
  · exact hp.sa
  · exact hp.ta
  · rw [abs_mul] at hj
    exact (le_mul_of_one_le_left (abs_nonneg _) (show 1≤|d| by have := abs_pos.mpr hd;omega)).trans hj
  · exact hp.nr
  · exact hp.vr
  · exact hp.na
  · exact hp.va
  · exact hp.ss
  · exact hp.ts

structure Raw (n P : ℕ) (G : Grid) (k d R : ℤ) (B J Y : ℕ) : Prop where
  dn : d≠0
  lat : 0<lateral G B
  ang : 0<depth G B (k*d)
  pay : MaxPairs k d R (Low G) G.top (side G) G.labelBound (side G) G.labelBound J P n n
    (lateral G B) (depth G B (k*d)) Y

theorem transfer {γ : Type*} {U : Finset γ} {y : γ → Chart} {f : γ → Lift}
    (hf : Set.InjOn f U)
    (ht : Raw n P G k d R B J Y)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G o (k*d) B L h)
    (hp : ∀ a∈U,Back.Physical G (k*d) Z C α β L (f a) (y a))
    (hn : ∀ a∈U, Pin.Natural k d R (f a))
    (hj : ∀ a∈U, |d*(f a).c|≤(J:ℤ)*(f a).a)
    (hs : ∀ a∈U,Chunks P n (f a).s ∧ Chunks P n (f a).t) :
    (pairs U (fun a => tile δ h (y a).pt)).card≤Y*3125 := by
  let g (z : γ × γ) := (f z.1,f z.2)
  let V := pairs U (fun a => tile δ h (y a).pt)
  have hi : Set.InjOn g (↑V) := by
    intro a ha b hb hh
    obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp ha
    obtain ⟨h₃,h₄,_⟩ := mem_pairs.mp hb
    exact Prod.ext (hf h₁ h₃ (Prod.mk.inj hh).1) (hf h₂ h₄ (Prod.mk.inj hh).2)
  have hc (w) (h : w∈V.image g) : Next (lateral G B) (depth G B (k*d)) w.1 w.2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,ht⟩ := mem_pairs.mp hz
    have hy (a) (ha : a∈U) := (tile_ok hh he hδ he' (hp a ha).reg.inside).2
    apply near (hp _ h₁) (hp _ h₂) hw hh (mesh he hδ he') (hy _ h₁)
    rw [ht]
    exact hy _ h₂
  rw [←card_image_of_injOn hi]
  apply (Chisel.nearby ht.lat ht.ang hc).trans
  apply Nat.mul_le_mul_right _ (ht.pay _ ?_)
  intro p hp'
  apply ends_all _ hp'
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp hz
  have ok (a) (ha : a∈U) :=
    stacked (hp _ ha).toInside (hn _ ha) (hj _ ha) ht.dn (hs _ ha)
  exact ⟨ok _ h₁,ok _ h₂⟩

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothPlan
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
structure Plan (n Z : ℕ) (r : Ranges) (k : ℕ) (d : ℤ) (X h : ℝ) (Y : ℕ) where
  G : Grid
  o : Bool
  B : ℕ
  frame : Frame r k X G
  narrow : Narrow G o (k*d) B r.length h
  allowance : ℕ
  raw : Raw n Z G k d r.r₀ B (r.index 1) allowance
  le : allowance*3125≤Y

def Fit (n Z : ℕ) (r : Ranges) (k N : ℕ) (d : ℤ) (X h A P E : ℝ) :=
  ∃ Y : ℕ, Nonempty (Plan n Z r k d X h Y) ∧
    (Y:ℝ)*flexCost (r.span/N) h r.depth r.span A P ≤ ((2:ℝ)^r.depth*E)^2

def Bid (n Z : ℕ) (r : Ranges) (k N : ℕ) (d : ℤ) (X h A P E : ℝ) :=
  0≤E ∧ ((k:ℝ)*basic r A ≤ r.stepK*E ∨ Fit n Z r k N d X h A P E)

variable {r : Ranges} {k H N Y n Z : ℕ} {X h A P E : ℝ} {d : ℤ}
theorem Bid.mono {E' : ℝ} (he : E≤E') (h₀ : Bid n Z r k N d X h A P E) :
    Bid n Z r k N d X h A P E' := by
  refine ⟨h₀.1.trans he,h₀.2.imp (fun h => h.trans (by gcongr)) ?_⟩
  rintro ⟨Y,c,hy⟩
  refine ⟨Y,c,hy.trans ?_⟩
  have := h₀.1
  gcongr
end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothPlus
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
namespace Plus
open Hit

open Tower.Plus

theorem layer {n Z : ℕ} {U : Finset Hit} {r : Ranges} {H k N : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E h A P : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} (hr : r.Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (he' : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (ht : H≤r.m₁) (hk : 0<k) (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hf : Family U H r.m₁ f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (hw' : band F h) (ha : Budget F A P a)
    (hb : r.Encloses f) (hsmooth : ∀ n' r s, f n' r s → Chunks Z n s) (hc : Fit n Z r k N (-2) X h A P E) :
    ‖layerSum U F a X w k‖≤E := by
  obtain ⟨V,hv,hi⟩ := hb.rows k
  have hl (p) (h : p∈V) : ‖Dot.weight (coeff k w) p‖≤1 := by
    obtain ⟨⟨hp,hq⟩,_⟩ := (hv _).mp h
    unfold Dot.weight coeff
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _ _ _ hq)).trans (hw _ _ _ hp)
  obtain ⟨Y,⟨c⟩,hc⟩ := hc
  have hp (p) (h : p∈V) := fit (hi p h) hr c.frame hk hx (hs.trans_le hm) hs
  have hz : 0<r.span := by have := hs.trans_le hm; unfold Ranges.span; positivity
  have hd : 0<r.span/N := by positivity
  have hd' := div_mul_cancel₀ r.span (by positivity : (N:ℝ)≠0)
  have hin : Set.InjOn (Dot.lift k) (↑V) := fun p h q g =>
    Dot.lift_inj hk (hi p h).toValid (hi q g).toValid
  have hphys (p) (h : p∈V) :
      Back.Physical c.G ((k:ℤ)*(-2)) r.span (2/X) (log k+log X) 0 r.length
        (p.lift k) (p.chart X k) := by
    rw [mul_comm (k:ℤ)]
    exact Tower.convert (by positivity) ((hp p h).physical hx hk)
  have hen := Smooth.transfer hin c.raw hh he' hd hd' c.narrow hphys
    (fun p h => fixed (hi p h)) (fun p h => at_level (hi p h) hu)
    (fun p h => ⟨hsmooth _ _ _ ((hv _).mp h).1.1,hsmooth _ _ _ ((hv _).mp h).1.2⟩)
  have hm' := hr.lowM
  have hj (p) (h : p∈V) : r.m₀+p.step*2^r.depth≤H := by
    have h₀ := (Nat.mul_le_mul_right _ (hi p h).rstep).trans (Ranges.shifts hs hm)
    omega
  have e := (Bal.weighted hx hh he' hd hd' (fun p h => ⟨(hp p h).toValid,(hp p h).reg.inside⟩)
    (hen.trans c.le) (Ranges.span_le hs hm) hw' ha ha ht hv hj (coeff k w) hl).trans hc
  unfold layerSum
  rw [hf.layer_eq hv ho hk (by omega)]
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^r.depth by positivity)
  exact le_of_sq_le_sq e (by positivity)


end Plus
end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothPayPlus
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
namespace Plus
open Hit
def Saving (i Z : ℕ) (r : Ranges) (H : ℕ) (X h A P ξ : ℝ) :=
  ∀ (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (w : ℕ → ℕ → ℕ → ℂ)
      (z : ℕ×ℕ → ℂ) (f : ℕ → ℕ → ℕ → Prop),
    r.Encloses f → (∀ n r s, f n r s → Chunks Z i s) → Hit.Family U H r.m₁ f → (∀ n r s, f n r s → r.Coprime 2) →
    H≤r.m₁ → (∀ n r s,f n r s → ‖w n r s‖≤1) →
    (∀ y∈r.outer H,‖z y‖≤1) → band F h → Budget F A P a →
    ‖Hit.total U F a X w z‖ ≤ X^(1-ξ/4)

theorem save {i Z : ℕ} {r : Ranges} {X h A P E ξ : ℝ} {H N : ℕ}
    (hr : r.Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (hmesh : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hy : 0<r.y) (hb : 0<fine r) (hfb : fine r ≤ h)
    (hc : ∀ k∈Icc 1 r.stepK,Bid i Z r k N (-2) X h A P E)
    (hsmall : ((r.outer H).card:ℝ)*bill r A E ≤ (X^(1-ξ/4))^2) :
    Saving i Z r H X h A P ξ := by
  intro U F a w z f hen hsmooth hf ho ht hw hz hw' ha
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
    exact (Tower.Plus.tiny (k:=k) hg (fun p hp => Nat.add_le_add_right (hq p hp) 2) hd _).trans hi'
  · intro k hk
    exact (hc k hk).2.imp_right (layer hr hu hn hmesh hs hm ht (mem_Icc.mp hk).1
      hx hh he hf ho hw hw' ha hen hsmooth)
end Plus
end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothMinus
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
namespace Minus
open Back.Hit

open Tower.Minus

theorem layer {n Z : ℕ} {U : Finset Back.Hit} {r : Ranges} {H k N : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E h A P : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} (hr : (flip r).Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (he' : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (ht : H≤r.m₁) (hk : 0<k) (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hf : Family U H r.m₁ f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (hw' : band F h) (ha : Budget F A P a)
    (hb : (flip r).Encloses f) (hsmooth : ∀ n' r s, f n' r s → Chunks Z n s) (hc : Fit n Z r k N 2 X h A P E) :
    ‖layerSum U F a X w k‖≤E := by
  obtain ⟨V,hv,hi⟩ := hb.rows k
  have hl (p) (h : p∈V) : ‖Back.Dot.weight (coeff k w) p‖≤1 := by
    obtain ⟨⟨hp,hq⟩,_⟩ := (hv _).mp h
    unfold Back.Dot.weight coeff
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _ _ _ hq)).trans (hw _ _ _ hp)
  obtain ⟨Y,⟨c⟩,hc⟩ := hc
  have hp (p) (h : p∈V) := fit (hi p h) hr c.frame hk hx (hs.trans_le hm) hs
  have hz : 0<r.span := by have := hs.trans_le hm; unfold Ranges.span; positivity
  have hd : 0<r.span/N := by positivity
  have hd' := div_mul_cancel₀ r.span (by positivity : (N:ℝ)≠0)
  have hin : Set.InjOn (Back.Dot.lift k) (↑V) := fun p h q g =>
    Back.Dot.lift_inj hk (hi p h).toValid (hi q g).toValid
  have hphys (p) (h : p∈V) :
      Back.Physical c.G ((k:ℤ)*2) r.span (-2/X) (log k+log X) 0 r.length
        (p.lift k) (p.chart X k) := by
    rw [mul_comm (k:ℤ)]
    exact ((hp p h).physical hx hk)
  have hen := Smooth.transfer hin c.raw hh he' hd hd' c.narrow hphys
    (fun p h => fixed (hi p h)) (fun p h => at_level (hi p h) hu)
    (fun p h => ⟨hsmooth _ _ _ ((hv _).mp h).1.1,hsmooth _ _ _ ((hv _).mp h).1.2⟩)
  have hm' : 2*r.m₀≤H := hr.lowM
  have hj (p) (h : p∈V) : r.m₀+p.step*2^r.depth≤H := by
    have h₀ := (Nat.mul_le_mul_right _ (hi p h).rstep).trans (Ranges.shifts hs hm)
    omega
  have e := (Back.Bal.weighted hx hh he' hd hd' (fun p h => ⟨(hp p h).toValid,(hp p h).reg.inside⟩)
    (hen.trans c.le) (Ranges.span_le hs hm) hw' ha ha ht hv hj (coeff k w) hl).trans hc
  unfold layerSum
  rw [hf.layer_eq hv ho hk (show r.m₀≤H by omega)]
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^r.depth by positivity)
  exact le_of_sq_le_sq e (by positivity)


end Minus
end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothPayMinus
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
namespace Minus
open Back.Hit
def Saving (i Z : ℕ) (r : Back.Ranges) (H : ℕ) (X h A P ξ : ℝ) :=
  ∀ (U : Finset Back.Hit) (F : Finset ℤ) (a : ℤ → ℂ) (w : ℕ → ℕ → ℕ → ℂ)
      (z : ℕ×ℕ → ℂ) (f : ℕ → ℕ → ℕ → Prop),
    r.Encloses f → (∀ n r s, f n r s → Chunks Z i s) → Back.Hit.Family U H r.m₁ f → (∀ n r s, f n r s → r.Coprime 2) →
    H≤r.m₁ → (∀ n r s,f n r s → ‖w n r s‖≤1) →
    (∀ y∈r.outer H,‖z y‖≤1) → band F h → Budget F A P a →
    ‖Back.Hit.total U F a X w z‖ ≤ X^(1-ξ/4)

theorem save {i Z : ℕ} {r : Ranges} {X h A P E ξ : ℝ} {H N : ℕ}
    (hr : (flip r).Positioned H X) (hu : 0<r.n₀)
    (hn : 0<N) (hmesh : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hy : 0<r.y) (hb : 0<Back.fine (flip r)) (hfb : Back.fine (flip r) ≤ h)
    (hc : ∀ k∈Icc 1 r.stepK,Bid i Z r k N 2 X h A P E)
    (hsmall : (((flip r).outer H).card:ℝ)*bill r A E ≤ (X^(1-ξ/4))^2) :
    Saving i Z (flip r) H X h A P ξ := by
  intro U F a w z f hen hsmooth hf ho ht hw hz hw' ha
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
    exact (Tower.Minus.tiny (k:=k) hg (fun p hp => Nat.add_le_add_right (hq p hp) 2) hd _).trans hi'
  · intro k hk
    exact (hc k hk).2.imp_right (layer hr hu hn hmesh hs hm ht (mem_Icc.mp hk).1
      hx hh he hf ho hw hw' ha hen hsmooth)
end Minus
end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothCover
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
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}

def Verified (n : ℕ) (Z : ι → ℕ) (s : Scale ι) (r : ι → Ranges) (h : ι → ℝ) (b x y u : ℝ) (d : ℤ) :=
  ∀ k : ι → ℕ, Count s k (b-x) →
    ∃ (v : ℝ) (Y : ι → ℕ), v<1+min (1-b-x-2*y) (2*u) ∧ Count s Y v ∧
      ∀ᶠ i in s.l, Nonempty (Plan n (Z i) (r i) (k i) d (s.X i) (h i) (Y i))

variable {n : ℕ} {Z : ι → ℕ}
variable (a : Test s r H N h A P b x y u)
include a

theorem full (hk : Count s k (b-x)) (ht : Verified n Z s r h b x y u d) :
    Economy s (fun i => Bid n (Z i) (r i) (k i) (N i) d (s.X i) (h i) (A i) (P i)) := by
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

theorem all_bids (hs : s.Ultra) (ht : Verified n Z s r h b x y u d) :
    Economy s (fun i E => ∀ k∈Icc 1 (r i).stepK,
      Bid n (Z i) (r i) k (N i) d (s.X i) (h i) (A i) (P i) E) := by
  have hK := a.toForm.stepK
  refine Economy.every (q:=fun i k => Bid n (Z i) (r i) k (N i) d (s.X i) (h i) (A i) (P i))
    (hK.pos.mono fun i hi => nonempty_Icc.mpr hi) (fun i j _ _ he => Bid.mono he) ?_
  intro j hj
  obtain ⟨c,_,hc,hj'⟩ := hs.between (v:=fun i => (j i:ℝ)) (s.c 1).rate hK.rate
    (hj.mono fun i hi => Nat.cast_le.mpr (mem_Icc.mp hi).1)
    (hj.mono fun i hi => Nat.cast_le.mpr (mem_Icc.mp hi).2)
  rcases hc.eq_or_lt with rfl|hc
  · exact full a hj' ht
  · let z := (hj'.mul a.basic_rate).div hK.rate
    refine ⟨_,_,by show c+1-(b-x)<1;linarith,z,?_⟩
    filter_upwards [z.pos,hK.pos] with i hi hp
    exact ⟨hi.le,Or.inl (by rw [mul_div_cancel₀ _ (by positivity)])⟩
end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothSave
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
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t : ℝ} {d : ℤ}

variable {n : ℕ} {Z : ι → ℕ}

def Paid (n Z : ℕ) (σ : Bool) (r : Ranges) (H : ℕ) (X h A P ξ : ℝ) : Prop :=
  if σ then Minus.Saving n Z (flip r) H X h A P ξ else Plus.Saving n Z r H X h A P ξ


variable (a : Test s r H N h A P b x y u)
include a

theorem save (hs : s.Ultra) {σ : Bool} (ht : Verified n Z s r h b x y u (sign σ)) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ᶠ i in s.l,Paid n (Z i) σ (r i) (H i) (s.X i) (h i) (A i) (P i) ξ := by
  obtain ⟨t,E,ht,hE,hb⟩ := all_bids a hs ht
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
end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothTop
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
include g

theorem lat (hB : Count s B 0) :
    Rate s (fun j => lateral (G j) (B j)) (2*b+y+y-1/3) := by
  have ht := (hB.mul ((g.sizes.up.mul g.sizes.row).mul g.sizes.col)).mul g.sizes.col
  apply (ht.rate.adjust (show 0+(b-1/3+b+y)+y=2*b+y+y-1/3 by ring)).congr
  exact Eventually.of_forall fun j => by
    simp [lateral,abs_of_pos (show 0<((G j).K:ℝ) by exact_mod_cast (G j).pk),
      abs_of_pos (show 0<((G j).R:ℝ) by exact_mod_cast (G j).pr),
      abs_of_pos (show 0<((G j).S:ℝ) by exact_mod_cast (G j).ps)]

theorem angle_rate (hB : Count s B 0) :
    Rate s (fun j => depth (G j) (B j) (K j*d)) (2/3-b-x-y-y) := by
  have hd := (g.factors.mul (const_d s g.shift)).adjust (add_zero _)
  have h₁ : Rate s (fun j => (|((K j:ℤ)*d)|:ℝ)) (b-x) :=
    hd.rate.congr (Eventually.of_forall fun j => by simp [abs_mul])
  have h₂ : Rate s (fun j => ((G j).R:ℝ)) b :=
    g.sizes.row.rate.congr (Eventually.of_forall fun j => by simp [(G j).pr.le])
  have h₃ : Rate s (fun j => ((G j).K:ℝ)) (b-1/3) :=
    g.sizes.up.rate.congr (Eventually.of_forall fun j => by simp [(G j).pk.le])
  have h₄ : Rate s (fun j => (lowD (G j):ℝ)) (b+y) :=
    (g.sizes.row.mul g.sizes.col).rate.congr (Eventually.of_forall fun j =>
      by simp [lowD,abs_of_pos (show 0<((G j).R:ℝ) by exact_mod_cast (G j).pr),
        abs_of_pos (show 0<((G j).S:ℝ) by exact_mod_cast (G j).ps)])
  have hm := (((hB.rate.mul h₁).mul (h₂.pow 2)).div (h₃.pow 2)).add
    (h₁.smul (by norm_num : (0:ℝ)<2))
  refine ((hm.div (h₄.pow 2)).adjust ?_).congr ?_
  · push_cast;rw [max_eq_left (by linarith)];ring
  exact Eventually.of_forall fun j => by simp only [depth,crossMax];push_cast;ring

theorem start (hB : Count s B 0) (hj : Count s J (1-b-x-2*y)) (n : ℕ) (hn : 0<n) :
    Stage s K (fun j => (K j:ℤ)) (fun j => side (G j)) (fun j => (G j).labelBound)
      (fun j => side (G j)) (fun j => (G j).labelBound) J
      (fun j => lateral (G j) (B j)) (fun j => depth (G j) (B j) (K j*d))
      b x y y y (1-b-x-2*y) z n n := by
  have hh : 2/3-b-x-y-y≤0 := by linarith only [g.base,g.high,g.lt]
  exact ⟨Eventually.of_forall (fun _ => .inl ⟨rfl,rfl⟩),g.sizes.col,g.sizes.label,
    g.sizes.col,g.sizes.label,hj,lat g hB,angle_rate g hB,g.toZone.yp.le,g.toZone.yp.le,
    le_rfl,le_rfl,g.room.le,hh.trans g.zp,fun h => (hh.not_gt h).elim,
    fun h => (hn.ne' h).elim⟩

theorem raw (hB : Count s B 0) (hj : Count s J (1-b-x-2*y)) (n : ℕ) (hn : 0<n)
    (ht : 1+(b-x+z)<t) (hy : Count s Y t) :
    ∀ᶠ j in s.l,Raw n (Z j) (G j) (K j) d (R j) (B j) (J j) (Y j) := by
  have hw := start g hB hj n hn
  have hh : 2/3-b-x-y-y≤0 := by linarith only [g.base,g.high,g.lt]
  have hp := iterate g (n+n) n n rfl hw (t:=t) (by
    rw [fee,if_pos hh] 
    unfold priceAt
    linarith only [ht]) hy
  filter_upwards [hp,hw.width.pos,hw.angle.pos] with j h h₁ h₂
  exact ⟨abs_pos.mp (by rw [g.shift];norm_num),h₁,h₂,h⟩

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmoothComplete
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

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N J Y Z : ι → ℕ}
  {h A P E : ι → ℝ} {b x y u t z : ℝ} {d : ℤ} {n : ℕ}

theorem verified (a : Form s r b x y) (hs : s.Ultra) (hz : Count s Z z)
    (hn : 0<n) (hd : |d|=2) (hh : Rate s h (-(1/3))) (hp : 0≤z)
    (hx : b-x+y<1/3) (hg : b-x+z< min (1-b-x-2*y) (2*u)) :
    Verified n Z s r h b x y u d := by
  intro k hk
  obtain ⟨v,G,o,g,ho,⟨D,hD,hq,hst⟩,hf⟩ := obtain_grid a hk hd hh
  have hW : World s G o k (fun j => (r j).r₀) Z d b x y v z :=
    ⟨a.toZone,hs,hx,g,ho,hk,a.r₀,hz,hp,hd,D,hD,hq,hst.mono fun _ h => h.1⟩
  obtain ⟨t,h₁,h₂⟩ := exists_between (add_lt_add_right hg (1:ℝ))
  have ht := (s.rpower t).integer (by linarith only [a.lt,hp,h₁])
  have hb := g.budget a hk hd ho hh
  refine ⟨t,_,h₂,(ht.mul (s.c 3125)).adjust (add_zero _),?_⟩
  filter_upwards [hf,g.narrow (o:=o) a hk hh hd,raw hW hb a.index n hn h₁ ht]
    with j hf hq hr
  exact ⟨⟨_,_,_,hf,hq,_,hr,le_rfl⟩⟩

open Rect Kernel
section Local
variable {d : Domain} {V : Finset ℕ} {q : Factors}
  {X h A P : ℝ} {i Z : ℕ}

theorem forward {ξ : ℝ} (hl : ∀ j∈V,Chunks Z i (q.right j))
    (hv : Rect.Valid q V) (hd : Rect.Fit d false X)
    (hh : Plus.Saving i Z (Rect.Plus.box d q) d.H X h A P ξ) :
    II d V false X h A P (X^(1-ξ/4)) := by
  intro F a z w hz hw hb ha
  rw [Rect.Plus.tally hv]
  have he := hh (Rect.Plus.hits d V q) F a (fun n r s => w n (r*s))
    (fun y => z y.1) _ (Rect.Plus.enclosed hv _) (fun _ _ _ h => h.2.2.2 ▸ hl _ h.2.1) (Rect.Plus.family hv hd) (fun _ _ _ => hv.odd_left)
    hd.range (fun _ _ _ h => hw _ _ h.2.1) (fun _ _ => hz _) hb ha
  simpa only [Hit.total,Hit.out,Hit.inner,ChenMoving.Mellin.test,mul_assoc] using he

theorem backward {ξ : ℝ} (hl : ∀ j∈V,Chunks Z i (q.right j))
    (hv : Rect.Valid q V) (hd : Rect.Fit d true X)
    (hh : Minus.Saving i Z (Rect.Minus.box d q) d.H X h A P ξ) :
    II d V true X h A P (X^(1-ξ/4)) := by
  intro F a z w hz hw hb ha
  rw [Rect.Minus.tally hv]
  have he := hh (Rect.Minus.hits d V q) F a (fun n r s => w n (r*s))
    (fun y => z y.1) _ (Rect.Minus.enclosed hv _) (fun _ _ _ h => h.2.2.2 ▸ hl _ h.2.1) (Rect.Minus.family hv hd) (fun _ _ _ => hv.odd_left)
    hd.range (fun _ _ _ h => hw _ _ h.2.1) (fun _ _ => hz _) hb ha
  simpa only [Back.Hit.total,Back.Hit.out,Back.Hit.inner,Back.test,ChenMoving.Mellin.test,mul_assoc] using he
end Local

variable {D : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}

theorem complete (hs : s.Ultra) (h : Work s D V σ N A P b u)
    (hq : Split s V Q x y) (hz : Zone b x y) (ha : Count s Z z) (hn : 0<n) (hp : 0≤z)
    (hx : b-x+y<1/3) (hg : b-x+z< min (1-b-x-2*y) (2*u))
    (hv : ∀ᶠ j in s.l,∀ t∈V j,Chunks (Z j) n ((Q j).right t)) :
    Goal s D V σ N A P := by
  have a := Tower.test h hq hz
  have hd : |sign σ|=2 := by cases σ <;> norm_num [sign]
  obtain ⟨ξ,hξ,hh⟩ := save a hs (verified a.toForm hs ha hn hd a.inverse hp hx hg)
  refine h.finish hξ ?_
  filter_upwards [hh,hq.valid,h.fit,hv] with i hi hh' hf hv
  cases σ
  · exact forward hv hh' hf hi
  · exact backward hv hh' hf hi

end Smooth
end Tower

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GrainGroup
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
variable {j n Z R S : ℕ}

def room (n Z j R S : ℕ) := ∃ a b : ℕ,a*b=j ∧ a≤R ∧ b≤S ∧ Chunks Z n b

def choose (n Z R S j : ℕ) :=
  if h : room n Z j R S then h.choose else 1

theorem chosen (h : room n Z j R S) (hj : 0<j) :
    choose n Z R S j * (j/choose n Z R S j)=j ∧ 1≤choose n Z R S j ∧ choose n Z R S j≤R ∧
       1≤j/choose n Z R S j ∧ j/choose n Z R S j≤S ∧ Chunks Z n ((j/choose n Z R S j : ℕ) : ℤ) := by
  rw [choose,dite_eq_left h]
  obtain ⟨v,he,h₁,h₂,h₃⟩ := h.choose_spec
  have hp := Nat.pos_of_ne_zero (left_ne_zero_of_mul (he.trans_ne hj.ne'))
  have hq := Nat.pos_of_ne_zero (right_ne_zero_of_mul (he.trans_ne hj.ne'))
  have hv : j/h.choose=v := by
    have hh := Nat.mul_div_cancel_left v hp
    rw [he] at hh
    exact hh
  rw [hv]
  exact ⟨he,hp,h₁,hq,h₂,h₃⟩

def parts (n Z R S : ℕ) (x : ℕ × ℕ) : Factors :=
  ⟨choose n Z R S,fun j => j/choose n Z R S j,2^x.1,2^x.1*2,2^x.2,2^x.2*2,
    pow_pos (by decide) _,pow_pos (by decide) _⟩

def code (n Z R S j : ℕ) := (Nat.log 2 (choose n Z R S j),Nat.log 2 (j/choose n Z R S j))

def cells (n Z R S : ℕ) (V : Finset ℕ) (x : ℕ × ℕ) := V.filter fun j => code n Z R S j=x

structure Good (n Z : ℕ) (V : Finset ℕ) (R S : ℕ) : Prop where
  pack : ∀ j∈V,room n Z j R S
  pos : ∀ j∈V,0<j
  odd : ∀ j∈V,j.Coprime 2

variable {V : Finset ℕ}

theorem Good.maps (h : Good n Z V R S) :
    ∀ j∈V,code n Z R S j ∈ bins R ×ˢ bins S := by
  intro j hj
  obtain ⟨_,hp,hr,ht,hs,_⟩ := chosen (h.pack _ hj) (h.pos _ hj)
  have le {a b : ℕ} (h : a≤b) : Nat.log 2 a∈bins b :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h))
  exact mem_product.mpr
    ⟨le hr,le hs⟩

theorem Good.valid (h : Good n Z V R S) (x : ℕ × ℕ) :
    Valid (parts n Z R S x) (cells n Z R S V x) := by
  have ht : ∀ j∈cells n Z R S V x,
      (parts n Z R S x).left j * (parts n Z R S x).right j=j ∧
      (parts n Z R S x).left j∈Icc (parts n Z R S x).lo (parts n Z R S x).hi ∧
      (parts n Z R S x).right j∈Icc (parts n Z R S x).low (parts n Z R S x).high := by
    intro j hj
    obtain ⟨hu,rfl⟩ := mem_filter.mp hj
    obtain ⟨he,h₁,_,h₂,_⟩ := chosen (h.pack _ hu) (h.pos _ hu)
    have ha {v : ℕ} (hv : 0<v) : v∈Icc (2^Nat.log 2 v) (2^Nat.log 2 v*2) := by
      refine mem_Icc.mpr ⟨Nat.pow_log_le_self 2 hv.ne',?_⟩
      simpa only [pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1<2) v).le
    exact ⟨he,ha h₁,ha h₂⟩
  exact ⟨fun _ hj => (ht _ hj).1,fun _ hj => (ht _ hj).2.1,fun _ hj => (ht _ hj).2.2,
    fun _ hj => h.odd _ (mem_filter.mp hj).1⟩

theorem combine {d : Domain} {σ : Bool} {X H A P B : ℝ}
    (h : Good n Z V R S)
    (hh : ∀ x∈bins R ×ˢ bins S,II d (cells n Z R S V x) σ X H A P B) :
    II d V σ X H A P ((bins R ×ˢ bins S).card * B) := by
  intro F a z w hz hw hb ha
  have he : Rect.sum d V σ F a X (fun m n j => z m*w n j) =
      ∑ x∈bins R ×ˢ bins S,
        Rect.sum d (cells n Z R S V x) σ F a X (fun m n j => z m*w n j) := by
    simp only [sum_eq]
    rw [sum_comm (s:=bins R ×ˢ bins S)]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_comm (s:=bins R ×ˢ bins S)]
    refine sum_congr rfl fun n hn => ?_
    exact (sum_fiberwise_of_maps_to h.maps _).symm
  rw [he,←nsmul_eq_mul]
  exact (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ (fun x hx =>
    hh x hx F a z w hz (fun _ _ hj => hw _ _ (mem_filter.mp hj).1) hb ha))
end Grain
end Pack
end Local
end ChenMoving.Tw
end
end
