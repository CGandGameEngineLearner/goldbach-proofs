import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup007

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinSlab
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
def slab (G : Grid) (W : ℤ) (e : Ticket) : ℤ × ℤ × ℤ :=
  (e.n^2*e.t/(G.K*G.R*G.S), e.v^2*e.t/(G.K*G.R*G.S), e.w*(G.R*G.S)/(e.a*W))

theorem of_slab {G : Grid} {k : ℤ} {e f : Ticket} {W : ℤ} (hpw : 0<W)
    (he : Fits G k e) (hf : Fits G k f)
    (ht : e.t=f.t) (h : slab G W e=slab G W f) :
    |e.n-f.n|≤G.K ∧ |e.v-f.v|≤G.K ∧
    |e.n*f.w-f.n*e.w| ≤ G.A^3*G.R*W := by
  simp only [slab,Prod.mk.injEq,ht] at h
  refine ⟨same_square G.pr G.ps G.pk he.nr hf.nr hf.ts h.1,
    same_square G.pr G.ps G.pk he.vr hf.vr hf.ts h.2.1,?_⟩
  have hr := G.pr
  have hs := G.ps
  have hv := hpw
  have ht' := hf.t
  have ha := G.pt
  have hh := same_gap (mul_pos he.toGood.pa hv) (mul_pos hf.toGood.pa hv) h.2.2
  unfold Ticket.a at hh
  rw [ht,show e.w*(G.R*G.S)*(f.n*f.t*W)-f.w*(G.R*G.S)*(e.n*f.t*W) =
      -(e.n*f.w-f.n*e.w)*(G.R*G.S*W*f.t) by ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0<G.R*G.S*W*f.t)] at hh
  have hmul : e.n*f.n*f.t ≤ (G.A*G.R)*(G.A*G.R)*(G.A*G.S) := by
    have := he.n;have := hf.n
    gcongr
    · exact he.na
    · exact hf.na
    · exact hf.ta
  apply le_of_mul_le_mul_right _ (by positivity : 0<G.R*G.S*W*f.t)
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right hmul (by positivity : 0≤W^2*f.t)]

theorem slab_distance {G : Grid} {k B : ℤ} {e f : Ticket} {W : ℤ} (hpw : 0<W)
    (he : Fits G k e) (hf : Fits G k f) (hb : 0≤B)
    (hn : |e.n^2*e.t-f.n^2*f.t|≤B*(G.K*G.R*G.S))
    (hv : |e.v^2*e.t-f.v^2*f.t|≤B*(G.K*G.R*G.S))
    (hw : |e.sep f|≤B*(G.R*G.S*W)) :
    let d := slab G W e - slab G W f
    |d.1|≤B ∧ |d.2.1|≤B ∧ |d.2.2|≤B := by
  have hr := G.pr
  have hs := G.ps
  have hp := hpw
  have hk := G.pk
  refine ⟨div_same (by positivity) hn,div_same (by positivity) hv,
    div_gap (mul_pos he.toGood.pa hp) (mul_pos hf.toGood.pa hp) ?_⟩
  rw [show e.w*(G.R*G.S)*(f.a*W)-f.w*(G.R*G.S)*(e.a*W) =
      -e.sep f * (G.R*G.S*W) by unfold sep;ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0<G.R*G.S*W)]
  apply (mul_le_mul_of_nonneg_right hw (by positivity)).trans
  have ha := he.lo
  have hb' := hf.lo
  have h₁ := mul_le_mul_of_nonneg_right ha hp.le
  have h₂ := mul_le_mul_of_nonneg_right hb' hp.le
  rw [mul_assoc B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
    (mul_nonneg he.toGood.pa.le hp.le)) hb

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {u j : ℤ} {U : Finset Ticket} {V : Finset (Ticket × Ticket)}
variable {W : ℤ} {a b : Ticket × Ticket}


theorem slab_thin (h : slab G W e=slab G W f) : smallCell G e=smallCell G f := by
  simp only [smallCell,slab,cell,Prod.mk.injEq] at h ⊢
  exact ⟨h.1,h.2.1,trivial⟩

def paired (G : Grid) (W d : ℤ) (e : Ticket) := (slab G W e,e.t,tier d e)

theorem make_bond (hw : 0<W) (he : Clean G k d R a.1) (hf : Clean G k d R a.2)
    (h : paired G W d a.1=paired G W d a.2) (ha : a.1≠a.2) :
    Bond G k d R a ∧ slab G W a.1=slab G W a.2 := by
  obtain ⟨hh,ht,hz⟩ : slab G W a.1=slab G W a.2 ∧ a.1.t=a.2.t ∧ tier d a.1=tier d a.2 :=
    by simpa only [paired,Prod.mk.injEq] using h
  obtain ⟨h₁,h₂,_⟩ := of_slab hw he.1 hf.1 ht hh
  exact ⟨⟨he,hf,ht,hz,h₁,h₂,ha⟩,hh⟩
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinWedgeSize
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {u j : ℤ} {U : Finset Ticket} {V : Finset (Ticket × Ticket)}
variable {W : ℤ} {a b : Ticket × Ticket}

theorem w_identity (he : Good u e) (hf : Good u f) :
    e.n*f.n*wedge (matrices u (e,f)) = u*(e.n*e.v-f.n*f.v) +
      (e.v*f.v)*(e.n*f.w-f.n*e.w) := by
  let l := e.normIndex
  let a := (e.mat u l).d
  let b := (f.mat u l).d
  change e.n*f.n*(e.v*b-f.v*a)=_
  have h₁ := valid_mat he l
  have h₂ := valid_mat hf l
  change e.n*a-e.v*(e.w-l*e.n)=u at h₁
  change f.n*b-f.v*(f.w-l*f.n)=u at h₂
  linear_combination e.v*e.n*h₂-f.v*f.n*h₁

def topGap (G : Grid) (W : ℤ) := G.A^3*G.R*W
def wedgeSize (G : Grid) (W u : ℤ) :=
  (2*u.natAbs+(topGap G W).natAbs)*(G.top*G.top)

theorem wedge_size (h : Bond G k d R (e,f)) (hw : 0<W) (hs : slab G W e=slab G W f) :
    (wedgeAt k (frames k d (e,f))).natAbs ≤ wedgeSize G W (k*d) := by
  have he : Fits G (k*d) e := h.fst.1
  have hf : Fits G (k*d) f := h.snd.1
  have hh := (of_slab hw he hf h.label hs).2.2
  rw [wedge_eq h.fst.2 h.snd.2]
  apply Int.ofNat_le.mp
  have hq : 0<e.n*f.n := mul_pos he.n hf.n
  rw [Int.natCast_natAbs]
  apply (le_mul_of_one_le_left (abs_nonneg _) hq).trans
  rw [←abs_of_pos hq,←abs_mul,w_identity he.toGood hf.toGood]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul (e.v*f.v),abs_of_pos (mul_pos he.v hf.v)]
  have hg : 0<G.A*G.R := mul_pos G.pt G.pr
  have hv : |e.n*e.v-f.n*f.v|≤2*((G.A*G.R)*(G.A*G.R)) := by
    apply (abs_sub ..).trans
    rw [abs_of_pos (mul_pos he.n he.v),abs_of_pos (mul_pos hf.n hf.v),two_mul]
    exact add_le_add (mul_le_mul he.na he.va he.v.le hg.le)
      (mul_le_mul hf.na hf.va hf.v.le hg.le)
  have hr := mul_le_mul_of_nonneg_left hv (abs_nonneg (k*d))
  have ht := mul_le_mul (mul_le_mul he.va hf.va hf.v.le hg.le) hh (abs_nonneg _)
    (mul_nonneg hg.le hg.le)
  apply (add_le_add hr ht).trans
  apply le_of_eq
  have hp : 0<G.A^3*G.R*W := mul_pos (mul_pos (pow_pos G.pt _) G.pr) hw
  unfold wedgeSize topGap Grid.top
  push_cast
  rw [abs_of_pos hp,abs_of_pos hg]
  ring
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinHeights
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {u j : ℤ} {U : Finset Ticket} {V : Finset (Ticket × Ticket)}
variable {W : ℤ} {a b : Ticket × Ticket}

def shelf (d : ℤ) (m : Mat) := d*m.c/m.a

theorem shelf_inj {m n : Mat} (hd : d≠0)
    (hm : m.det=d) (hn : n.det=d) (ha : m.a=n.a)
    (hb : m.b=n.b) (hc : shelf d m=shelf d n) (hp : 0< m.a) : m=n := by
  unfold Mat.det at hm hn
  unfold shelf at hc
  rw [←ha] at hc
  rw [←ha,←hb] at hn
  have he : m.a ∣ d*m.c-d*n.c := by
    refine ⟨n.d*m.c-m.d*n.c,?_⟩
    linear_combination n.c*hm-m.c*hn
  have h₁ := mul_left_cancel₀ hd (restore he hc)
  rw [←h₁] at hn
  exact Mat.ext ha hb h₁ (mul_left_cancel₀ hp.ne' (sub_left_inj.mp (hm.trans hn.symm)))

def span (G : Grid) (W d : ℤ) :=
  d.natAbs*(topGap G W).natAbs/(G.R.natAbs*G.R.natAbs)+1

theorem span_le (G : Grid) (W d : ℤ) :
    |d| *topGap G W≤(span G W d:ℤ)*(G.R*G.R) := by
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg d)).trans
  simp only [span,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Int.natCast_natAbs,Int.natCast_ediv,
    abs_of_pos G.pr]
  have hp := mul_pos G.pr G.pr
  exact (Int.lt_ediv_add_one_mul_self _ hp).le

theorem left_le (he : Mark k d R e) :
    |shelf d (frame k d e e.normIndex)| ≤ (↑(3*d.natAbs:ℕ):ℤ) := by
  obtain ⟨h₁,h₂⟩ := lower_bounds he.main
  apply ediv_bound he.main.n
  change |d*e.lower e.normIndex|≤_
  rw [abs_mul,abs_of_pos (show 0<e.lower e.normIndex by have := he.main.n;omega)]
  apply (mul_le_mul_of_nonneg_left h₂ (abs_nonneg d)).trans
  push_cast
  exact le_of_eq (by ring)

theorem step_le (h : Bond G k d R (e,f)) (hw : 0<W) (he : slab G W e=slab G W f) :
    |shelf d (frame k d e e.normIndex) - shelf d (frame k d f e.normIndex)| ≤
       (span G W d:ℤ) := by
  have a : Fits G (k*d) e := h.fst.1
  have b : Fits G (k*d) f := h.snd.1
  have hh := (of_slab hw a b h.label he).2.2
  unfold shelf
  apply div_gap a.n b.n
  change |d*e.lower e.normIndex*f.n-d*f.lower e.normIndex*e.n|≤(span G W d:ℤ)*(e.n*f.n)
  rw [show d*e.lower e.normIndex*f.n-d*f.lower e.normIndex*e.n =
    -(d*(e.n*f.w-f.n*e.w)) by unfold lower;ring,abs_neg,abs_mul]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg d)).trans
  exact (span_le G W d).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul a.nr b.nr G.pr.le a.n.le) (Nat.cast_nonneg _))
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinShelf
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {u j : ℤ} {U : Finset Ticket} {V : Finset (Ticket × Ticket)}
variable {W : ℤ} {a b : Ticket × Ticket}

def listCost (G : Grid) (W k d : ℤ) :=
  cheap G k*((2*(3*d.natAbs)+1)*(2*span G W d+1))

def listIndex (d : ℤ) (p : Mat × Mat) :=
  (((p.1.a,p.1.b),(p.1.a-p.2.a,p.1.b-p.2.b)), (shelf d p.1,shelf d p.1-shelf d p.2))

theorem list_inj {p q : Mat × Mat} (hd : d≠0) (hp : p.1.det=d ∧ p.2.det=d)
    (hq : q.1.det=d ∧ q.2.det=d) (hn : 0<p.1.a ∧ 0<p.2.a) (h : listIndex d p=listIndex d q) :
    p=q := by
  simp only [listIndex,Prod.mk.injEq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩ := h
  rw [h₁] at h₃
  rw [h₂] at h₄
  rw [h₅] at h₆
  exact Prod.ext (shelf_inj hd hp.1 hq.1 h₁ h₂ h₅ hn.1)
    (shelf_inj hd hp.2 hq.2 (sub_right_inj.mp h₃) (sub_right_inj.mp h₄)
       (sub_right_inj.mp h₆) hn.2)

theorem frame_coarse (hk : 0<k) (hd : d≠0) (hr : 0<R) (hw : 0<W)
    (h : ∀ p∈V,Bond G k d R p ∧ slab G W p.1=slab G W p.2) :
    (V.image (frames k d)).card ≤ listCost G W k d := by
  unfold listCost cheap
  simp only [←card_cube,←card_product]
  apply card_le_card_of_injOn (listIndex d)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hh,he⟩ := h q hq
    have hb := hh.fst.1
    have hc := hh.fst.2
    have hn := reach_le hb hh.snd.1 hc hh.snd.2 hk hh.label (slab_thin he)
    simp only [Finset.mem_coe,mem_product,listIndex,mem_cube]
    refine ⟨⟨⟨?_,short_le hb hc hk hr⟩,hn⟩,left_le hc,step_le hh hw he⟩
    change |q.1.n|≤(G.top:ℤ)
    rw [Grid.top,Int.natCast_natAbs,abs_of_pos hb.n]
    exact hb.na.trans (le_abs_self _)
  · intro _ ha' _ hb' he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb'
    have ha := (h p hp).1
    have hb := (h q hq).1
    exact list_inj hd ⟨ha.fst.2.det _,ha.snd.2.det _⟩ ⟨hb.fst.2.det _,hb.snd.2.det _⟩
      ⟨ha.fst.1.n,ha.snd.1.n⟩ he
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinShelfFine
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {u j : ℤ} {U : Finset Ticket} {V : Finset (Ticket × Ticket)}
variable {W : ℤ} {a b : Ticket × Ticket}

theorem frame_fine (hk : 0<k) (hd : d≠0) (hr : 0<R)
    (hg : large G d R) (hj : |k*d|≤G.R)
    (hu : 2*G.K.natAbs≤G.top) (hD : Mat.tauBound (need G k d) D)
    (h : ∀ p∈V,Bond G k d R p ∧ slab G G.V p.1=slab G G.V p.2) :
    (V.image (frames k d)).card ≤ far G k d D := by
  have hm (p) (hp : p∈V) :=
    motion (h p hp).1.fst.1 (h p hp).1.snd.1 hj (h p hp).1.label (h p hp).2
  have hh (p) (hp : p∈V) :=
    movement hk (h p hp).1.fst.2 (h p hp).1.snd.2 (hm p hp)
  unfold far
  apply le_trans _ (Nat.le_add_left ..)
  apply Mat.off_bound hd hu hD
  all_goals
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have H := (h p hp).1
    have he := H.fst.1
  · exact H.fst.2.det _
  · exact H.snd.2.det _
  · intro hj
    have ha := congrArg (stretch k) hj
    simp only [frames,H.fst.2.stretch,H.snd.2.stretch] at ha
    exact H.diff (Mark.inj hd H.fst.2 H.snd.2 (congrArg Mat.a ha) (congrArg Mat.b ha)
      H.label H.grade)
  · change |p.1.n|≤(G.top:ℤ)
    rw [Grid.top,Int.natCast_natAbs,abs_of_pos he.n]
    exact he.na.trans (le_abs_self _)
  · exact distant he hr hg H.fst.2
  · exact hh p hp
  · exact movement_label hk H.fst.2 H.snd.2 (label_le he hj (hm p hp))
  · exact Mat.cost_det (hh p hp)

def Quote (G : Grid) (W k d R : ℤ) (Q : ℕ) :=
  ∀ V : Finset (Ticket × Ticket),
    (∀ p∈V,Bond G k d R p ∧ slab G W p.1=slab G W p.2) →
      (V.image (frames k d)).card ≤ Q

theorem coarse (hk : 0<k) (hd : d≠0) (hr : 0<R) (hw : 0<W) :
    Quote G W k d R (listCost G W k d) :=
  fun _ => frame_coarse hk hd hr hw

theorem fine (hk : 0<k) (hd : d≠0) (hr : 0<R)
    (hg : large G d R) (hj : |k*d|≤G.R)
    (hu : 2*G.K.natAbs≤G.top) (hD : Mat.tauBound (need G k d) D) :
    Quote G G.V k d R (far G k d D) :=
  fun _ => frame_fine hk hd hr hg hj hu hD
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinPaired
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {u j : ℤ} {U : Finset Ticket} {V : Finset (Ticket × Ticket)}
variable {W : ℤ} {a b : Ticket × Ticket}

variable {Q : ℕ}

def brick (G : Grid) (L : ℕ) := cube G.labelBound ×ˢ cube L

theorem in_brick (he : Fits G u e) (hz : |tier d e|≤(L:ℤ)) :
    (e.t,tier d e)∈brick G L :=
  mem_product.mpr ⟨mem_cube.mpr (by
    rw [abs_of_pos he.t,Grid.labelBound,Int.natCast_natAbs]
    exact he.ta.trans (le_abs_self _)),mem_cube.mpr hz⟩

def baseCost (G : Grid) (k : ℤ) (L : ℕ) :=
  ((2*G.top+1)*(2*short G k+1))*(brick G L).card

theorem diagonal (hk : 0<k) (hd : d≠0) (hr : 0<R)
    (h : ∀ e∈U,Clean G k d R e ∧ |tier d e|≤(L:ℤ)) :
    U.card ≤ baseCost G k L := by
  unfold baseCost
  rw [←card_cube,←card_cube,←card_product,←card_product]
  apply card_le_card_of_injOn (fun e : Ticket => ((e.n,root k e),(e.t,tier d e)))
  · intro e he
    obtain ⟨⟨hh,hm⟩,hz⟩ := h _ he
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_cube.mpr (by
      rw [Grid.top,Int.natCast_natAbs,abs_of_pos hh.n]
      exact hh.na.trans (le_abs_self _)),mem_cube.mpr (short_le hh hm hk hr)⟩,in_brick hh hz⟩
  · intro e he f hf hl
    have a := (h e he).1.2
    have b := (h f hf).1.2
    obtain ⟨⟨hn,hv⟩,ht,hz⟩ : (e.n=f.n ∧ root k e=root k f) ∧ e.t=f.t ∧
        tier d e=tier d f := by simpa only [Prod.mk.injEq] using hl
    exact Mark.inj hd a b hn (by rw [a.shift,b.shift,hn,hv]) ht hz

def slabCost (G : Grid) (k : ℤ) (L D Q : ℕ) :=
  (brick G L).card*(baseCost G k L+((2*L+1)*(2*D))*Q)

theorem slab_bound (hk : 0<k) (hd : d≠0) (hr : 0<R) (hw : 0<W)
    (hl : |k*d| *G.K<G.R) (hD : Mat.tauBound (wedgeSize G W (k*d)) D)
    (hQ : Quote G W k d R Q)
    (h : ∀ e∈U,Clean G k d R e ∧ |tier d e|≤(L:ℤ)) :
    (pairs U (slab G W)).card ≤ slabCost G k L D Q := by
  apply (pair_refine U (slab G W) (fun e => (e.t,tier d e)) (brick G L)
    (fun e he => in_brick (h _ he).1.1 (h _ he).2)).trans
  apply Nat.mul_le_mul_left
  let X := pairs U (paired G W d)
  let Y := X.filter (fun p => ¬p.1=p.2)
  change X.card ≤ _
  rw [←card_filter_add_card_filter_not (s:=X) (fun p => p.1=p.2)]
  apply Nat.add_le_add
  · apply le_trans _ (diagonal hk hd hr h)
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_pairs.mp (mem_filter.mp hp).1).1
    · exact fun _ hp _ hq he => Prod.ext he ((mem_filter.mp hp).2.symm.trans
        (he.trans (mem_filter.mp hq).2))
  have hf (p) (hp : p∈Y) : Bond G k d R p ∧ slab G W p.1=slab G W p.2 := by
    obtain ⟨h₁,h₂,he⟩ := mem_pairs.mp (mem_filter.mp hp).1
    exact make_bond hw (h _ h₁).1 (h _ h₂).1 he (mem_filter.mp hp).2
  refine (wedge_charge (V:=Y) (L:=L) hk hd hl hD (fun p hp => (hf p hp).1)
    (fun p hp => wedge_size (hf p hp).1 hw (hf p hp).2) ?_).trans
      (Nat.mul_le_mul_left _ (hQ _ hf))
  exact fun p hp => (h _ (mem_pairs.mp (mem_filter.mp hp).1).1).2
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinSlabNear
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {u j : ℤ} {U : Finset Ticket} {V : Finset (Ticket × Ticket)}
variable {W : ℤ} {a b : Ticket × Ticket}

variable {Q : ℕ}

def rightCost (G : Grid) (k : ℤ) (D L B Q : ℕ) :=
  slabCost G k L D Q*(2*B+1)^3

def nearbyRows (G : Grid) (W : ℤ) (B : ℕ) (e f : Ticket) :=
  |e.n^2*e.t-f.n^2*f.t|≤(B:ℤ)*(G.K*G.R*G.S) ∧
  |e.v^2*e.t-f.v^2*f.t|≤(B:ℤ)*(G.K*G.R*G.S) ∧
  |e.sep f|≤(B:ℤ)*(G.R*G.S*W)

theorem nearbyRows.rev (hn : nearbyRows G W B e f) : nearbyRows G W B f e := by
  unfold nearbyRows sep at *
  rw [abs_sub_comm (f.n^2*f.t),abs_sub_comm (f.v^2*f.t),abs_sub_comm (f.a*e.w)]
  exact hn

theorem close_count (hk : 0<k) (hd : d≠0) (hr : 0<R) (hw : 0<W)
    (ha : |k*d| *G.K<G.R) (hD : Mat.tauBound (wedgeSize G W (k*d)) D)
    (hQ : Quote G W k d R Q)
    (h : ∀ p∈V, Clean G k d R p.1 ∧ Clean G k d R p.2)
    (hl : ∀ p∈V, |tier d p.1|≤(L:ℤ) ∧ |tier d p.2|≤(L:ℤ))
    (hn : ∀ p∈V, nearbyRows G W B p.1 p.2) :
    V.card ≤ rightCost G k D L B Q := by
  let U := V.image Prod.fst ∪ V.image Prod.snd
  have hu (e) (he : e∈U) : Clean G k d R e ∧ |tier d e|≤(L:ℤ) := by
    rcases mem_union.mp he with h₁|h₂
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
      exact ⟨(h p hp).1,(hl p hp).1⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₂
      exact ⟨(h p hp).2,(hl p hp).2⟩
  let H := cube B ×ˢ (cube B ×ˢ cube B)
  have hz (p) (hp : p∈V) : slab G W p.2-slab G W p.1∈H := by
    obtain ⟨h₁,h₂,h₃⟩ := (hn p hp).rev
    obtain ⟨h₄,h₅,h₆⟩ := slab_distance hw (h p hp).2.1 (h p hp).1.1 (Nat.cast_nonneg _) h₁ h₂ h₃
    exact mem_product.mpr ⟨mem_cube.mpr h₄,mem_product.mpr ⟨mem_cube.mpr h₅,mem_cube.mpr h₆⟩⟩
  apply (nearby U (slab G W) H V (fun p hp => ⟨mem_union_left _ (mem_image_of_mem _ hp),
    mem_union_right _ (mem_image_of_mem _ hp)⟩) hz).trans
  apply (Nat.mul_le_mul_right H.card (slab_bound hk hd hr hw ha hD hQ hu)).trans_eq
  simp only [H,card_product,card_cube,rightCost]
  ring

def Join (G : Grid) (W u : ℤ) (B : ℕ) (p : Lift × Lift) :=
  Touch G false u B p ∧ |cross p|≤(B:ℤ)*(G.R*W)

theorem project_join {z : Lift × Lift} (hw : 0<W)
    (h : Inside G u z.1) (hs : z.1.s=z.2.s) (hc : Join G W u B z) :
    nearbyRows G W (enlarge G B) (project z).1 (project z).2 := by
  refine ⟨cancel_s h hs _ _ hc.1.1,cancel_s h hs _ _ hc.1.2.1,?_⟩
  rw [project_sep,scaled hs,abs_mul,abs_of_pos h.s,enlarge,Nat.cast_mul,
    Int.natCast_natAbs,abs_of_pos G.pt]
  exact (mul_le_mul h.sa hc.2 (abs_nonneg _) (mul_nonneg G.pt.le G.ps.le)).trans_eq (by ring)
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinCombined
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {W : ℤ} {Q P : ℕ} {β : Type*}

def second (G : Grid) (k d : ℤ) (D B Q : ℕ) :=
  rightCost G k D (d.natAbs*(enlarge G B+1)) (enlarge G B) Q

theorem second_project {U : Finset (Lift × Lift)}
    (hk : 0<k) (hd : d≠0) (hr : 0<R) (hw : 0<W)
    (hl : |k*d| *G.K<G.R) (hD : Mat.tauBound (wedgeSize G W (k*d)) D)
    (hQ : Quote G W k d R Q)
    (h : ∀ p∈U, Valid G k d R p.1 ∧ Valid G k d R p.2 ∧ p.1.s=p.2.s ∧ Join G W (k*d) B p) :
    (U.image both).card ≤ second G k d D B Q := by
  apply (both_le U).trans
  apply Pin.close_count hk hd hr hw hl hD hQ
  all_goals
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨⟨h₁,ha⟩,⟨h₂,hb⟩,hs,hc⟩ := h p hp
  · exact ⟨⟨h₁.fits _,ha.view hk _⟩,⟨h₂.fits _,hb.view hk _⟩⟩
  · refine ⟨tier_le h₁.toData.pa ?_, tier_le h₂.toData.pa
      (view_right h₁.toData h₂.toData (touch_mult h₁ h₂ hs hc.1))⟩
    exact (view_le h₁.toData).trans (le_mul_of_one_le_left h₁.toData.pa.le
      (by push_cast;omega))
  · exact project_join hw h₁ hs hc

def finalCost (G : Grid) (k d : ℤ) (D B J P Q : ℕ) :=
  D^2 * cost G.labelBound J D (enlarge G B) (second G k d D B Q) P

variable {U : Finset Lift}
theorem both_labels (f : Lift → β) (hk : 0<k) (hd : d≠0) (hr : 0<R)
    (hw : 0<W)
    (hl : |k*d| *G.K<G.R) (ht : Mat.tauBound (wedgeSize G W (k*d)) D)
    (hQ : Quote G W k d R Q)
    (hD : Mat.tauBound M D)
    (hK : (k*d).natAbs≤M) (hu : U.card≤P)
    (h : ∀ p∈U,Valid G k d R p)
    (hm : ∀ p∈U,p.size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U,(multiple (p,q)).natAbs≤M)
    (hj : ∀ p∈U, |d*p.c|≤(J:ℤ)*p.a)
    (hc : ∀ p∈U,∀ q∈U, f p=f q → Join G W (k*d) B (p,q)) :
    (pairs U f).card≤finalCost G k d D B J P Q := by
  have hv₀ : (k*d).natAbs≠0 := (Int.natAbs_pos.mpr (mul_ne_zero hk.ne' hd)).ne'
  have hg (p) (hp : p∈U) : group p∈(k*d).natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨(h p hp).2.group_dvd,hv₀⟩
  unfold finalCost
  refine le_trans (pair_cost U f group _ hg ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hD _ hK) _))
  intro g _
  let V := U.filter (group · = g)
  have sub : V⊆U := filter_subset ..
  have hp (p) (hx : p∈together V f) :
      Valid G k d R p.1 ∧ Valid G k d R p.2 ∧ p.1.s=p.2.s ∧ Join G W (k*d) B p := by
    obtain ⟨h₁,h₂,he,hs⟩ := together_iff.mp hx
    exact ⟨h _ (sub h₁),h _ (sub h₂),hs,hc _ (sub h₁) _ (sub h₂) he⟩
  refine joint V f hk.ne' hd hD (fun p hx => (h _ (sub hx)).2)
    ((card_le_card sub).trans hu) (g:=g) (fun _ hx => (mem_filter.mp hx).2) ?_
    (fun p hx => (hp _ hx).2.2.2.1.2.2.2) (fun p hx => hm _ (sub hx)) ?_ ?_
    (fun p hx => scale_level (h p (sub hx)).2 (hj _ (sub hx))) (second_project hk hd hr hw hl ht hQ hp)
  · intro p hx
    have hh := (h p (sub hx)).1
    rw [Grid.labelBound, Int.natCast_natAbs,abs_of_pos hh.s]
    exact hh.sa.trans (le_abs_self _)
  · intro p hx
    obtain ⟨hl,hr,_⟩ := together_iff.mp hx
    exact hv p.1 (sub hl) p.2 (sub hr)
  · intro p hx
    obtain ⟨⟨hl,_⟩,⟨hr,_⟩,hs,hh⟩ := hp _ hx
    exact ediv_bound (mul_pos hl.toData.pa hr.toData.pa) (touch_mult hl hr hs hh.1)
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselPeel
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}

def rev (p : Lift) : Lift := ⟨p.v,p.n,p.s,p.t,p.d,p.c⟩

@[simp] theorem rev_rev (p : Lift) : rev (rev p)=p := rfl
theorem rev_inj : Function.Injective rev := Function.LeftInverse.injective (g:=rev) rev_rev
theorem turn (hp : Natural k d R p) : Natural (-k) d R (rev p) := by
  obtain ⟨r,m,hr,hv,hm,hu⟩ := hp.cert
  have he := hp.det
  refine ⟨⟨hp.v,hp.n,hp.s,hp.t,?_⟩,r,m,hr,?_,?_,?_⟩
  · change p.b*p.c-p.a*p.d= _
    unfold value at he
    linear_combination -he
  · change p.n=p.v+ -k*r
    linear_combination -hv
  · change p.v*m-r*(p.t*p.d)=d
    linear_combination m*hv+hm-r*hu
  · change p.s*p.c=p.t*p.d+ -k*m
    linear_combination -hu

def peel (p : Lift) (h j : ℤ) : Lift :=
  ⟨p.n,p.v,p.t,p.s/h,h*p.c-p.a*j,p.d-(p.v*(p.s/h))*j⟩

theorem peel_s (hh : h∣p.s) (j : ℤ) : h*(peel p h j).s=p.s := Int.mul_ediv_cancel' hh
theorem peel_b (hh : h∣p.s) (j : ℤ) : h*(peel p h j).b=p.b := by
  unfold b
  rw [show (peel p h j).v=p.v from rfl,mul_left_comm,peel_s hh]

theorem whole (hp : Natural k d R p) (hl : 0<h) (hh : h∣p.s) (j : ℤ) :
    Natural k d R (peel p h j) := by
  have hs := peel_s hh j
  have hb := peel_b hh j
  have he := hp.det
  obtain ⟨r,m,hr,hv,hm,hu⟩ := hp.cert
  let a := peel p h j
  have hw : a.s*a.c=p.s*p.c-a.s*p.a*j := by
    change a.s*(h*p.c-p.a*j)=_
    linear_combination p.c*hs
  refine ⟨⟨hp.n,hp.v,hp.t,?_,?_⟩,r,m-r*a.s*p.t*j,hr,hv,?_,?_⟩
  · apply pos_of_mul_pos_right _ hl.le
    rw [hs];exact hp.s
  · change p.a*(p.d-a.b*j)-a.b*(h*p.c-p.a*j)=_
    unfold value at he
    linear_combination he-p.c*hb
  · change p.n*(m-r*a.s*p.t*j)-r*(a.s*a.c)=d
    unfold Lift.a at hw
    linear_combination hm - r*hw
  · change p.t*(p.d-(p.v*a.s)*j)=a.s*a.c+k*(m-r*a.s*p.t*j)
    unfold Lift.a at hw
    linear_combination hu - hw - a.s*p.t*j*hv

def mark (h : ℤ) (p : Lift) := h*p.c/p.a
def project (h : ℤ) (z : Lift × Lift) :=
  (peel z.1 h (mark h z.1),peel z.2 h (mark h z.1))

theorem project_cross (h : ℤ) (z : Lift × Lift) :
    cross (project h z)=h*cross z := by
  simp only [project,cross,peel,Lift.a]
  ring

end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselRecover
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}

def part (h : ℤ) (p : Lift) := h.gcd p.a

theorem part_pos (hl : 0<h) : 0<part h p := by
  have ha : (↑(part h p):ℤ)∣h := Int.gcd_dvd_left _ _
  by_contra! he
  rw [show part h p=0 by omega,Nat.cast_zero,zero_dvd_iff] at ha
  exact hl.ne' ha

theorem part_dvd (hp : Data k p) (hh : h∣p.s) : part h p ∣ k.natAbs := by
  apply Int.natCast_dvd.mp
  rw [←hp.det]
  apply dvd_sub
  · exact dvd_mul_of_dvd_left (Int.gcd_dvd_right h p.a) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (Int.gcd_dvd_left h p.a) hh) _) _

theorem gcd_multiple {a h x : ℤ} (hm : a∣h*x) : a∣(h.gcd a:ℤ)*x := by
  rw [Int.gcd_eq_gcd_ab]
  obtain ⟨z,hz⟩ := hm
  refine ⟨h.gcdA a*z+h.gcdB a*x,?_⟩
  linear_combination h.gcdA a*hz

theorem basic_restore (hp : Data k p) (hq : Data k q) (hl : 0<h)
    (hh : h∣p.s) (hh' : h∣q.s)
    (he : peel p h j=peel q h l)
    (hx : level (part h p) p=level (part h p) q) : p=q := by
  obtain ⟨hn,hv,ht,hs,hc,_⟩ := Lift.mk.inj he
  have ha : p.a=q.a := by rw [a,a,hn,ht]
  have hb : p.s=q.s := by
    rw [←Int.mul_ediv_cancel' hh,←Int.mul_ediv_cancel' hh',hs]
  unfold level at hx
  rw [←ha] at hx hc
  have hw : p.a ∣ h * (p.c-q.c) := by
    refine ⟨j-l,?_⟩
    linear_combination hc
  have ht' : p.c=q.c := by
    apply mul_left_cancel₀ (show (part h p:ℤ)≠0 by exact_mod_cast (part_pos hl).ne')
    apply Pin.restore _ hx
    rw [←mul_sub]
    exact gcd_multiple hw
  have hd := hp.det.trans hq.det.symm
  rw [value,value,b,b,ha,hv,hb,ht'] at hd
  exact Lift.ext hn hv ht hb ht' (mul_left_cancel₀ hq.pa.ne' (sub_left_inj.mp hd))

def Divides (h : ℤ) (z : Lift × Lift) := h∣z.1.s ∧ h∣z.2.s

theorem restore (hp : Data k z.1) (hq : Data k w.1)
    (hp' : Data k z.2) (hq' : Data k w.2) (hl : 0<h)
    (hz : Divides h z) (hw : Divides h w) (he : project h z=project h w)
    (hx : level (part h z.1) z.1=level (part h z.1) w.1) : z=w := by
  obtain ⟨hf,hs⟩ := Prod.mk.inj he
  have hh := basic_restore hp hq hl hz.1 hw.1 hf hx
  rw [hh] at hs
  obtain ⟨hn,hv,ht,hu,hc,_⟩ := Lift.mk.inj hs
  have ha : z.2.a=w.2.a := by rw [a,a,hn,ht]
  have hb : z.2.s=w.2.s := by
    rw [←Int.mul_ediv_cancel' hz.2,←Int.mul_ediv_cancel' hw.2,hu]
  rw [ha] at hc
  have ht' := mul_left_cancel₀ hl.ne' (sub_left_inj.mp hc)
  have hd := hp'.det.trans hq'.det.symm
  rw [value,value,b,b,ha,hv,hb,ht'] at hd
  exact Prod.ext hh (Lift.ext hn hv ht hb ht' (mul_left_cancel₀ hq'.pa.ne' (sub_left_inj.mp hd)))

end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselFiber
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}

variable {f : Lift → ℤ} {U : Finset (Lift × Lift)}

def flow (f : Lift → ℤ) (z : Lift × Lift) := project (f z.1) z
def edge (f : Lift → ℤ) (g : ℕ) (z : Lift × Lift) := level (g:ℤ) z.1

theorem moving (hD : Mat.tauBound M D)
    (hu : ∀ z∈U,Data k z.1 ∧ Data k z.2 ∧ 0<f z.1 ∧ Divides (f z.1) z)
    (hg : ∀ z∈U,part (f z.1) z.1=g)
    (hc : ∀ z∈U,cross z≠0)
    (hm : ∀ z∈U,(cross (flow f z)).natAbs≤M)
    (hj : ∀ z∈U,|edge f g z|≤(J:ℤ)) :
    U.card≤((2*J+1)*(2*D))*(U.image (flow f)).card := by
  apply image_cost U _ le_rfl
  intro V hv he
  have ha : (V.image (fun p => f p.1)).card≤2*D := by
    rcases V.eq_empty_or_nonempty with h₀|⟨z,hz⟩
    · simp [h₀]
    have hn : cross (flow f z)≠0 := by
      rw [flow,project_cross]
      exact mul_ne_zero (hu _ (hv hz)).2.2.1.ne' (hc _ (hv hz))
    apply image_div V _ hD hn (hm z (hv hz))
    intro w hw
    rw [he z hz w hw,flow,project_cross]
    exact dvd_mul_right _ _
  apply image_cost V _ ha
  intro W hw hf
  have ht := hw.trans hv
  have hi : Set.InjOn (edge f g) (↑W) := by
    intro z hz w hw' h
    obtain ⟨a,b,c,d⟩ := hu z (ht hz)
    obtain ⟨a',b',_,d'⟩ := hu w (ht hw')
    have hh := he z (hw hz) w (hw hw')
    unfold flow at hh
    rw [←hf z hz w hw'] at d' hh
    apply restore a a' b b' c d d' hh
    rw [hg z (ht hz)]
    exact h
  rw [←card_image_of_injOn hi]
  exact image_abs W _ fun z hz => hj z (ht hz)

theorem zero_unique (hp : Data k p) (hq : Data k q) (hr : Data k r)
    (h₁ : cross (p,q)=0) (h₂ : cross (p,r)=0)
    (hz : q.size=r.size) (hn : q.n=r.n) (ht : q.t=r.t) (hs : q.s=r.s) : q=r :=
  zero_inj hp hq hr h₁ h₂ hs hz hn ht

theorem stalled (hk : k≠0) (hD : Mat.tauBound M D)
    (hu : ∀ z∈U,Data k z.1 ∧ Data k z.2)
    (hc : ∀ z∈U,cross z=0)
    (hn : ∀ z∈U,|k*(z.1.size-z.2.size)|<z.1.a*z.2.a)
    (hm : ∀ z∈U,z.1.size.natAbs≤M) :
    U.card≤(2*D*(2*D)*(2*D))*(U.image Prod.fst).card := by
  apply image_cost U Prod.fst le_rfl
  intro V hv he
  rcases V.eq_empty_or_nonempty with hem|⟨z,hz⟩
  · simp [hem]
  have hh := (hu z (hv hz)).1
  have hs (w) (hw : w∈V) : z.1.size=w.2.size := by
    rw [he z hz w hw]
    exact common_size hk (hu _ (hv hw)).1 (hu _ (hv hw)).2 (hc _ (hv hw)) (hn _ (hv hw))
  apply image_cost V (fun w => w.2.n) (image_div V _ hD hh.sz.ne' (hm _ (hv hz))
    (fun w hw => by rw [hs _ hw]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  intro W hw he'
  apply image_cost W (fun w => w.2.t) (image_div W _ hD hh.sz.ne' (hm _ (hv hz))
    (fun w h => by rw [hs _ (hw h)]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  intro S ht ht'
  have hsub := ht.trans hw
  have hi : Set.InjOn (fun w : Lift × Lift => w.2.s) (↑S) := by
    intro w h₁ r h₂ heq
    have h₃ := hsub h₁
    have h₄ := hsub h₂
    have hf := he w h₃ r h₄
    refine Prod.ext hf (zero_unique (hu _ (hv h₃)).1 (hu _ (hv h₃)).2
      (hu _ (hv h₄)).2 (hc _ (hv h₃)) ?_ ((hs _ h₃).symm.trans (hs _ h₄))
      (he' _ (ht h₁) _ (ht h₂)) (ht' _ h₁ _ h₂) heq)
    rw [hf]
    exact hc _ (hv h₄)
  rw [←card_image_of_injOn hi]
  exact image_div S _ hD hh.sz.ne' (hm _ (hv hz)) fun w h => by
    rw [hs _ (hsub h)]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselOne
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}

variable {β : Type*} {f : Lift → ℤ} {U : Finset Lift} {tag : Lift → β}

noncomputable def same (U : Finset Lift) (tag : Lift → β) (f : Lift → ℤ) :=
  pairs U (fun p => (tag p,f p))

noncomputable def steps (U : Finset Lift) (tag : Lift → β) (f : Lift → ℤ) :=
  (same U tag f).filter (fun z => cross z≠0)

def StepBound (U : Finset Lift) (tag : Lift → β) (f : Lift → ℤ) (Y : ℕ) :=
  ∀ V : Finset (Lift × Lift), V ⊆ steps U tag f → (V.image (flow f)).card≤Y

def firstCost (H J M D Y : ℕ) :=
  3*H*((2*D*(2*D)*(2*D))*M+((2*J+1)*(2*D))*Y)

theorem one (hk : k≠0) (hD : Mat.tauBound M D)
    (hu : ∀ p∈U,Data k p ∧ 0<f p ∧ f p∣p.s ∧ |f p|≤(H:ℤ))
    (hg : ∀ p∈U,part (f p) p=g)
    (hm : ∀ p∈U,p.size.natAbs≤M)
    (hv : ∀ z∈steps U tag f,(cross (flow f z)).natAbs≤M)
    (hn : ∀ p∈U,∀ q∈U,tag p=tag q → |k*(p.size-q.size)|<p.a*q.a)
    (hj : ∀ p∈U,|p.c|≤(J:ℤ)*p.a)
    (hb : StepBound U tag f Y) :
    (pairs U tag).card ≤ firstCost H J U.card D Y := by
  rcases U.eq_empty_or_nonempty with hz|⟨p,hp⟩
  · simp [hz,pairs]
  have hpos : 0<g := hg p hp ▸ part_pos (hu _ hp).2.1
  have hl (q) (hq : q∈U) : (g:ℤ) ∣ f q := by
    rw [←hg _ hq]
    exact Int.gcd_dvd_left _ _
  have hs : g≤H := by
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (hu _ hp).2.1.ne')
      (Int.natCast_dvd.mp (hl p hp))).trans
      (Int.ofNat_le.mp (by rw [Int.natCast_natAbs];exact (hu _ hp).2.2.2))
  have ha (q) (hq : q∈U) : f q∈labels g H := by
    have hg : 0<(g:ℤ) := by positivity
    refine mem_image.mpr ⟨f q/g,mem_cube.mpr ?_,Int.mul_ediv_cancel' (hl q hq)⟩
    rw [Int.natCast_ediv,abs_of_nonneg (Int.ediv_nonneg (hu _ hq).2.1.le hg.le)]
    exact Int.ediv_le_ediv hg ((le_abs_self _).trans (hu _ hq).2.2.2)
  have hb' : (same U tag f).card ≤
      ((2*D*(2*D)*(2*D))*U.card+((2*(g*J)+1)*(2*D))*Y) := by
    let V := (same U tag f).filter (fun z => cross z=0)
    let W := steps U tag f
    have h (z) (hz : z∈same U tag f) :
        z.1∈U ∧ z.2∈U ∧ tag z.1=tag z.2 ∧ f z.1=f z.2 := by
      simpa only [same,mem_pairs,Prod.mk.injEq] using hz
    have h₀ : V.image Prod.fst ⊆ U := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (h _ (mem_filter.mp hz).1).1
    rw [←card_filter_add_card_filter_not (s:=same U tag f) (fun z => cross z=0)]
    apply Nat.add_le_add
    · refine le_trans (stalled hk hD ?_ (fun z hz => (mem_filter.mp hz).2) ?_ ?_)
        (Nat.mul_le_mul_left _ (card_le_card h₀))
      all_goals
        intro z hz
        obtain ⟨hl,hr,he,_⟩ := h z (mem_filter.mp hz).1
      · exact ⟨(hu _ hl).1,(hu _ hr).1⟩
      · exact hn _ hl _ hr he
      · exact hm _ hl
    · refine le_trans (moving (k:=k) (g:=g) (J:=g*J) (U:=W) hD ?_ ?_
        (fun z hz => (mem_filter.mp hz).2) hv ?_) (Nat.mul_le_mul_left _ (hb W (Subset.refl _)))
      all_goals
        intro z hz
        obtain ⟨hl,hr,_,he⟩ := h z (mem_filter.mp hz).1
      · exact ⟨(hu _ hl).1,(hu _ hr).1,(hu _ hl).2.1,(hu _ hl).2.2.1,
          he.symm ▸ (hu _ hr).2.2.1⟩
      · exact hg _ hl
      · apply ediv_bound (hu _ hl).1.pa
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hj _ hl) (Int.natCast_nonneg _)
  apply (pair_refine U tag f _ ha).trans
  apply (Nat.mul_le_mul_left _ hb').trans
  have h₁ := le_mul_of_one_le_left (Nat.zero_le (2*D*(2*D)*(2*D)*U.card)) hpos
  have h₂ : 2*(g*J)+1≤g*(2*J+1) := by rw [mul_add,mul_one,mul_left_comm];omega
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add h₁
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂))))
  rw [mul_assoc g (2*J+1),mul_assoc g,←mul_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (labels_le hpos hs)

end Chisel

end ChenMoving.Box
end
