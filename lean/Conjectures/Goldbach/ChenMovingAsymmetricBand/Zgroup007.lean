import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup006

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinCount
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift
theorem nonzero_count {U : Finset (Lift × Lift)} {k d R : ℤ} {M D J Q g : ℕ}
    (hd₀ : d≠0) (hD : Mat.tauBound M D)
    (h : ∀ p∈U, Natural k d R p.1 ∧ Natural k d R p.2 ∧ p.1.s=p.2.s)
    (hg : ∀ p∈U,group p.1=g)
    (hc : ∀ p∈U, cross p≠0)
    (hm : ∀ p∈U, (multiple p).natAbs≤M)
    (hq : ∀ p∈U, |quotient p|≤(Q:ℤ)) (hj : ∀ p∈U, |level ((g:ℤ)*d) p.1|≤(J:ℤ)) :
    U.card ≤ ((2*J+1)*(2*D)*(2*Q+1))*(U.image both).card := by
  apply image_cost U both le_rfl
  intro V hv ht
  apply image_cost V quotient (image_abs _ _ (fun p hp => hq p (hv hp)))
  intro W hw he
  have hw' := hw.trans hv
  have hd : (W.image (fun p => p.1.s)).card ≤ 2*D := by
    rcases W.eq_empty_or_nonempty with ht'|⟨q,hq⟩
    · simp [ht']
    have H := h q (hw' hq)
    have hn : multiple q≠0 := by rw [scaled H.2.2];exact mul_ne_zero H.1.s.ne' (hc q (hw' hq))
    apply image_div W _ hD hn (hm q (hw' hq))
    intro p hp
    rw [←recover_multiple (ht p (hw hp) q (hw hq)) (he p hp q hq),scaled (h p (hw' hp)).2.2]
    exact dvd_mul_right _ _
  apply image_cost W (fun p => p.1.s) hd
  intro A ha hs
  have hu := ha.trans hw'
  have hin : Set.InjOn (fun p : Lift × Lift => level ((g:ℤ)*d) p.1) (↑A) := by
    intro p hp q hq hl
    obtain ⟨h₁,h₂,h₃⟩ := h p (hu hp)
    obtain ⟨h₄,h₅,h₆⟩ := h q (hu hq)
    apply recover hd₀ h₁ h₄ h₂ h₅ h₃ h₆
      (ht p (hw (ha hp)) q (hw (ha hq))) (he p (ha hp) q (ha hq)) (hs p hp q hq)
    rw [hg p (hu hp)]
    exact hl
  rw [←card_image_of_injOn hin]
  exact image_abs A _ (fun p hp => hj p (hu hp))

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {S Q P : ℕ}

def labels (g S : ℕ) := (cube (S/g)).image fun j => (g:ℤ)*j

theorem inside (h : Natural k d R p) (hg : group p=g)
    (hs : |p.s|≤(S:ℤ)) : p.s∈labels g S := by
  subst g
  have hp : 0<(group p:ℤ) := by exact_mod_cast h.group_pos
  have hd : (group p:ℤ) ∣ p.s := Int.gcd_dvd_left _ _
  refine mem_image.mpr ⟨p.s/(group p:ℤ),mem_cube.mpr ?_, Int.mul_ediv_cancel' hd⟩
  rw [Int.natCast_ediv,abs_of_nonneg (Int.ediv_nonneg h.s.le hp.le)]
  exact Int.ediv_le_ediv hp ((le_abs_self _).trans hs)

def cost (S J D Q B P : ℕ) :=
  3*S*(((2*D)*(2*D))*P+((2*J+1)*(2*D)*(2*Q+1))*B)

theorem labels_le (hg : 0<g) (hu : g≤S) : (labels g S).card*g≤3*S := by
  apply (Nat.mul_le_mul_right g card_image_le).trans
  rw [card_cube,add_mul,one_mul,mul_assoc]
  have h := Nat.div_mul_le_self S g
  omega

theorem uniform_cost (hg : 0<g) (hu : g≤S) :
    (labels g S).card * (((2*D)*(2*D))*P+((2*(g*J)+1)*(2*D)*(2*Q+1))*B) ≤
      cost S J D Q B P := by
  have hh : ((2*D)*(2*D))*P ≤ g*(((2*D)*(2*D))*P) :=
    le_mul_of_one_le_left (Nat.zero_le _) hg
  have he : 2*(g*J)+1 ≤ g*(2*J+1) := by rw [mul_add,mul_one,mul_left_comm];omega
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add hh
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)))))
  rw [mul_assoc g (2*J+1),mul_assoc g,mul_assoc g,←mul_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (labels_le hg hu)
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinCombine
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {β : Type*} {S Q P : ℕ}

theorem joint (U : Finset Lift) (f : Lift → β)
    (hk : k≠0) (hd₀ : d≠0) (hD : Mat.tauBound M D)
    (h : ∀ p∈U,Natural k d R p) (hu : U.card≤P)
    (hg : ∀ p∈U, group p=g) (hs : ∀ p∈U, |p.s|≤(S:ℤ))
    (hn : ∀ p∈together U f, |k*d*(p.1.size-p.2.size)| < p.1.a*p.2.a)
    (hm : ∀ p∈U, p.size.natAbs≤M)
    (hv : ∀ p∈together U f, (multiple p).natAbs≤M)
    (hq : ∀ p∈together U f, |quotient p|≤(Q:ℤ))
    (hj : ∀ p∈U, |level ((g:ℤ)*d) p|≤(↑(g*J:ℕ):ℤ))
    (hb : ((together U f).image both).card ≤ B) :
    (pairs U f).card ≤ cost S J D Q B P := by
  rcases U.eq_empty_or_nonempty with h₀|⟨p,hp⟩
  · simp [h₀,pairs]
  have hgp : 0<g := hg p hp ▸ (h _ hp).group_pos
  have hgu : g≤S := by
    rw [←hg p hp]
    have H : group p ∣ p.s.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_left _ _)
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (h _ hp).s.ne') H).trans
      (Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hs p hp))
  let V := together U f
  let W := V.filter (fun p => cross p=0)
  let Z := V.filter (fun p => ¬cross p=0)
  have hd : ∀ p∈V, Natural k d R p.1 ∧ Natural k d R p.2 ∧ p.1.s=p.2.s := by
    intro p hp
    obtain ⟨h₁,h₂,_,h₃⟩ := together_iff.mp hp
    exact ⟨h _ h₁,h _ h₂,h₃⟩
  have hW : W⊆V := filter_subset ..
  have hZ : Z⊆V := filter_subset ..
  have hf (p) (hp : p∈V) : p.1∈U := (together_iff.mp hp).1
  have hi : W.image Prod.fst ⊆ U := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hf p (hW hp)
  apply (pair_refine U f Lift.s (labels g S)
    (fun p hp => inside (h p hp) (hg p hp) (hs p hp))).trans
  refine le_trans (Nat.mul_le_mul_left _ ?_) (uniform_cost hgp hgu)
  change V.card ≤ _
  rw [←card_filter_add_card_filter_not (s:=V) (fun p => cross p=0)]
  exact Nat.add_le_add
    ((zero_count (U:=W) (mul_ne_zero hk hd₀) hD (fun p hp =>
      ⟨(hd p (hW hp)).1.toData,(hd p (hW hp)).2.1.toData,(hd p (hW hp)).2.2⟩)
      (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp => hn p (hW hp)) (fun p hp => hm _ (hf p (hW hp)))).trans
      (Nat.mul_le_mul_left _ ((card_le_card hi).trans hu)))
    ((Pin.nonzero_count (U:=Z) hd₀ hD (fun p hp => hd p (hZ hp))
      (fun p hp => hg _ (hf p (hZ hp))) (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp => hv p (hZ hp)) (fun p hp => hq p (hZ hp)) (fun p hp => hj _ (hf p (hZ hp)))).trans
      (Nat.mul_le_mul_left _ ((card_le_card (image_mono both hZ)).trans hb)))
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinMatrix
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}

def stretch (k : ℤ) (A : Mat) : Mat := ⟨A.a,A.a+k*A.b,A.c,A.c+k*A.d⟩
def frame (k d : ℤ) (e : Ticket) (j : ℤ) : Mat :=
  ⟨e.n,root k e,e.lower j,(d+root k e*e.lower j)/e.n⟩
def frames (k d : ℤ) (p : Ticket × Ticket) :=
  (frame k d p.1 p.1.normIndex,frame k d p.2 p.1.normIndex)

theorem Mark.det (h : Mark k d R e) (j : ℤ) : (frame k d e j).det=d := by
  have he : e.n ∣ d+root k e*e.lower j := by
    obtain ⟨x,hx⟩ := h.reduced
    refine ⟨x-root k e*j,?_⟩
    unfold lower
    linear_combination hx
  simp only [frame,Mat.det]
  rw [Int.mul_ediv_cancel' he]
  ring

theorem Mark.stretch (h : Mark k d R e) (j : ℤ) :
    Pin.stretch k (frame k d e j) = e.mat (k*d) j := by
  have hf := h.det j
  have hm := valid_mat h.main j
  change e.n*(frame k d e j).d-root k e*e.lower j=d at hf
  change e.n*(e.mat (k*d) j).d-e.v*e.lower j=k*d at hm
  rw [h.shift] at hm
  refine Mat.ext rfl h.shift.symm rfl ?_
  change e.lower j+k*(frame k d e j).d=(e.mat (k*d) j).d
  apply mul_left_cancel₀ h.main.n.ne'
  linear_combination k*hf-hm

theorem Mark.lower (h : Mark k d R e) (hr : 0<R) (hd : |d|≤e.n) :
    R≤(frame k d e e.normIndex).d := by
  have hh := h.det e.normIndex
  change e.n*(frame k d e e.normIndex).d-root k e*e.lower e.normIndex=d at hh
  have hx := (lower_bounds h.main).1
  apply le_of_mul_le_mul_left _ h.main.n
  have h₁ := mul_le_mul_of_nonneg_left hx (hr.trans_le h.lo).le
  have h₂ := mul_le_mul_of_nonneg_left h.lo h.main.n.le
  have h₃ : e.n≤e.n*R := le_mul_of_one_le_right h.main.n.le hr
  linarith only [h₁,h₂,h₃,hh,(abs_le.mp hd).1]

theorem stretch_label (A B : Mat) (k : ℤ) :
    ((stretch k A).rel (stretch k B)).a=k*(A.rel B).a := by
  simp only [stretch,Mat.rel,Mat.diff,Mat.mul,Mat.adj]
  ring

theorem stretch_det (A B : Mat) (k : ℤ) :
    ((stretch k B).diff (stretch k A)).det=k*(B.diff A).det := by
  simp only [stretch,Mat.diff,Mat.det]
  ring
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinMotion
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}

def limit (G : Grid) (k : ℤ) := G.tagMax.natAbs/k.natAbs+1

theorem stretch_abs {a b c e t : ℤ} (hk : 0<k) (ha : |a-b|≤t)
    (hc : |a+k*c-(b+k*e)|≤t) : |c-e|≤2*t := by
  have h := le_mul_of_one_le_left (abs_nonneg (c-e)) (show 1≤k by omega)
  have hs : |k*(c-e)|≤2*t := by
    rw [abs_le] at *
    constructor <;> linarith
  rw [abs_mul,abs_of_pos hk] at hs
  exact h.trans hs

theorem movement (hk : 0<k) (he : Mark k d R e) (hf : Mark k d R f)
    (hm : Mat.rows G.K.natAbs G.width.natAbs (Mat.delta (matrices (k*d) (e,f)))) :
    Mat.rows (2*G.K.natAbs) (2*G.width.natAbs) (Mat.delta (frames k d (e,f))) := by
  rw [matrices,←he.stretch,←hf.stretch] at hm
  simp only [Mat.rows,Mat.delta,Mat.diff,stretch,frames,Nat.cast_mul,Nat.cast_ofNat] at *
  obtain ⟨ha,hb,hc,hd⟩ := hm
  exact ⟨by omega,stretch_abs hk ha hb,by omega,stretch_abs hk hc hd⟩

theorem movement_label (hk : 0<k) (he : Mark k d R e) (hf : Mark k d R f)
    (hm : |(Mat.label (matrices (k*d) (e,f))).a|≤(G.tagMax.natAbs:ℤ)) :
    |(Mat.label (frames k d (e,f))).a|≤(limit G k:ℤ) := by
  rw [matrices,←he.stretch,←hf.stretch,Mat.label,stretch_label,abs_mul,abs_of_pos hk] at hm
  unfold limit
  rw [Nat.cast_add,Int.natCast_ediv,Int.natCast_natAbs k,abs_of_pos hk]
  exact le_trans ((Int.le_ediv_iff_mul_le hk).mpr
    ((mul_comm ..).le.trans hm)) (le_add_of_nonneg_right (by norm_num))

def large (G : Grid) (d R : ℤ) := |d| *(2*G.width)<R ∧ R≤G.R

theorem distant (h : Fits G (k*d) e) (hr : 0<R) (hl : large G d R)
    (he : Mark k d R e) :
    Mat.away d (2*G.K.natAbs) (2*G.width.natAbs) (frame k d e e.normIndex) := by
  have hh : |d|≤e.n := le_trans
    (le_mul_of_one_le_right (abs_nonneg d) (show 1≤2*G.width by
      have := G.pk.trans_le G.kw
      omega)) (hl.1.le.trans (hl.2.trans h.nr))
  unfold Mat.away
  push_cast
  rw [abs_of_pos G.pk,abs_of_pos (G.pk.trans_le G.kw),
    max_eq_right (by have := G.kw;omega)]
  exact lt_min (hl.1.trans_le (hl.2.trans (h.nr.trans (le_abs_self _))))
    (hl.1.trans_le ((he.lower hr hh).trans (le_abs_self _)))
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinStratum
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {U : Finset Ticket}

def detSize (G : Grid) := 2*(2*G.K.natAbs)*(2*G.width.natAbs)
def need (G : Grid) (k d : ℤ) :=
  max (Mat.costArg (limit G k) (detSize G) d)
    (Mat.singularArg d (2*G.K.natAbs) (2*G.width.natAbs))

def far (G : Grid) (k d : ℤ) (D : ℕ) :=
  (2*G.top+1)^2+Mat.offCost d (limit G k) (detSize G) D
    G.top (2*G.K.natAbs) (2*G.width.natAbs)

structure Stable (G : Grid) (k d R : ℤ) (U : Finset Ticket) : Prop where
  mark : ∀ e∈U, Mark k d R e
  fits : ∀ e∈U, Fits G (k*d) e
  label : ∀ e∈U,∀ f∈U, e.t=f.t ∧ tier d e=tier d f

theorem Stable.inj (h : Stable G k d R U) (hd : d≠0)
    (he : e∈U) (hf : f∈U) (hn : e.n=f.n) (hr : root k e=root k f) : e=f := by
  have hv : e.v=f.v := by rw [(h.mark e he).shift,(h.mark f hf).shift,hn,hr]
  exact Mark.inj hd (h.mark _ he) (h.mark _ hf) hn hv (h.label _ he _ hf).1 (h.label _ he _ hf).2

theorem Stable.single (h : Stable G k d R U) (hd : d≠0) : U.card≤(2*G.top+1)^2 := by
  rw [sq,←card_cube,←card_product]
  apply card_le_card_of_injOn (fun e : Ticket => (e.n,e.v))
  · intro e he
    have hx := h.fits _ he
    change (e.n,e.v)∈cube G.top ×ˢ cube G.top
    simp only [mem_product,mem_cube,Grid.top,Int.natCast_natAbs,abs_of_pos hx.n,abs_of_pos hx.v]
    exact ⟨hx.na.trans (le_abs_self _),hx.va.trans (le_abs_self _)⟩
  · intro e he f hf heq
    obtain ⟨hn,hv⟩ := Prod.mk.inj heq
    exact h.inj hd he hf hn (by rw [root,root,hn,hv])

theorem Stable.far (h : Stable G k d R U) (hk : 0<k) (hd : d≠0) (hr : 0<R)
    (hg : large G d R) (hj : |k*d|≤G.R)
    (hu : 2*G.K.natAbs≤G.top) (hD : Mat.tauBound (need G k d) D) :
    (pairs U (cell G)).card ≤ Pin.far G k d D := by
  let V := pairs U (cell G)
  let W := V.filter (fun p => ¬p.1=p.2)
  have hf (p) (hp : p∈W) := mem_pairs.mp (mem_filter.mp hp).1
  unfold Pin.far
  rw [←card_filter_add_card_filter_not (s:=pairs U (cell G)) (fun p => p.1=p.2)]
  apply Nat.add_le_add
  · refine le_trans ?_ (h.single hd)
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_pairs.mp (mem_filter.mp hp).1).1
    · exact fun _ hp _ g he => Prod.ext he ((mem_filter.mp hp).2.symm.trans
        (he.trans (mem_filter.mp g).2))
  change W.card ≤ _
  have hin : Set.InjOn (frames k d) (↑W) := by
    intro p hp q hq he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext
      (h.inj hd (hf p hp).1 (hf q hq).1 (congrArg Mat.a h₁) (congrArg Mat.b h₁))
      (h.inj hd (hf p hp).2.1 (hf q hq).2.1 (congrArg Mat.a h₂) (congrArg Mat.b h₂))
  rw [←card_image_of_injOn hin]
  have hm (p) (hp : p∈W) :=
    motion (h.fits _ (hf p hp).1) (h.fits _ (hf p hp).2.1) hj
      (h.label _ (hf p hp).1 _ (hf p hp).2.1).1 (hf p hp).2.2
  have hh (p) (hp : p∈W) :=
    movement hk (h.mark _ (hf p hp).1) (h.mark _ (hf p hp).2.1) (hm p hp)
  apply Mat.off_bound hd hu hD
  all_goals
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,_⟩ := hf p hp
  · exact (h.mark _ h₁).det _
  · exact (h.mark _ h₂).det _
  · intro he
    exact (mem_filter.mp hp).2 (h.inj hd h₁ h₂ (congrArg Mat.a he) (congrArg Mat.b he))
  · change |p.1.n|≤(G.top:ℤ)
    rw [Grid.top,Int.natCast_natAbs,abs_of_pos (h.fits _ h₁).n]
    exact (h.fits _ h₁).na.trans (le_abs_self _)
  · exact distant (h.fits _ h₁) hr hg (h.mark _ h₁)
  · exact hh p hp
  · exact movement_label hk (h.mark _ h₁) (h.mark _ h₂) (label_le (h.fits _ h₁) hj (hm p hp))
  · exact Mat.cost_det (hh p hp)
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinCoarse
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {U : Finset Ticket}

def smallCell (G : Grid) (e : Ticket) := ((cell G e).1,(cell G e).2.1,(0:ℤ))
def short (G : Grid) (k : ℤ) := G.top/k.natAbs+1
def reach (G : Grid) (k : ℤ) := 2*G.K.natAbs/k.natAbs+1
def cheap (G : Grid) (k : ℤ) :=
  ((2*G.top+1)*(2*short G k+1))*((2*G.K.natAbs+1)*(2*reach G k+1))

theorem short_le (h : Fits G (k*d) e) (hh : Mark k d R e)
    (hk : 0<k) (hr : 0<R) : |root k e| ≤ (short G k:ℤ) := by
  have hq := hh.shift
  have h₁ : root k e*k≤(G.top:ℤ) := by
    rw [Grid.top, Int.natCast_natAbs, mul_comm]
    exact (by linarith only [hq,h.n,h.va] : k*root k e≤G.A*G.R).trans (le_abs_self _)
  rw [short, Nat.cast_add, Int.natCast_ediv, Int.natCast_natAbs k, abs_of_pos hk,
    abs_of_pos (hr.trans_le hh.lo)]
  exact ((Int.le_ediv_iff_mul_le hk).mpr h₁).trans (le_add_of_nonneg_right (by norm_num))

theorem reach_le (h : Fits G (k*d) e) (hf : Fits G (k*d) f)
    (he : Mark k d R e) (hg : Mark k d R f)
    (hk : 0<k) (ht : e.t=f.t) (hc : smallCell G e=smallCell G f) :
    |e.n-f.n|≤(G.K.natAbs:ℤ) ∧ |root k e-root k f|≤(reach G k:ℤ) := by
  simp only [smallCell,cell,Prod.mk.injEq,ht] at hc
  have hn := same_square G.pr G.ps G.pk h.nr hf.nr hf.ts hc.1
  have hv := same_square G.pr G.ps G.pk h.vr hf.vr hf.ts hc.2.1
  have h₁ : |k*(root k e-root k f)|≤2*G.K := by
    rw [show k*(root k e-root k f)=(e.v-f.v)-(e.n-f.n) by
      linear_combination hg.shift-he.shift]
    apply (abs_sub _ _).trans
    linarith
  rw [abs_mul,abs_of_pos hk,mul_comm] at h₁
  rw [reach,Nat.cast_add,Int.natCast_ediv,Nat.cast_mul,Nat.cast_ofNat,
    Int.natCast_natAbs,abs_of_pos G.pk,Int.natCast_natAbs,abs_of_pos hk]
  exact ⟨hn,((Int.le_ediv_iff_mul_le hk).mpr h₁).trans (le_add_of_nonneg_right (by norm_num))⟩

def record (k : ℤ) (z : Ticket × Ticket) :=
  ((z.1.n, root k z.1),(z.1.n-z.2.n, root k z.1-root k z.2))

theorem Stable.cheap (h : Stable G k d R U) (hk : 0<k) (hd : d≠0) (hr : 0<R) :
    (pairs U (smallCell G)).card ≤ Pin.cheap G k := by
  unfold Pin.cheap
  simp only [←card_cube,←card_product]
  apply card_le_card_of_injOn (record k)
  · intro p hp
    obtain ⟨he,hf,hc⟩ := mem_pairs.mp hp
    have hq := h.fits _ he
    have hm := h.mark _ he
    have hh := reach_le hq (h.fits _ hf) hm (h.mark _ hf) hk (h.label _ he _ hf).1 hc
    simp only [Finset.mem_coe,mem_product,record,mem_cube]
    exact ⟨⟨by rw [Grid.top,Int.natCast_natAbs,abs_of_pos hq.n]
               exact hq.na.trans (le_abs_self _),short_le hq hm hk hr⟩,hh⟩
  · intro p hp q hq he
    obtain ⟨ha,hb,_⟩ := mem_pairs.mp hp
    obtain ⟨hc,hd',_⟩ := mem_pairs.mp hq
    simp only [record,Prod.mk.injEq] at he
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := he
    rw [h₁] at h₃
    rw [h₂] at h₄
    exact Prod.ext (h.inj hd ha hc h₁ h₂) (h.inj hd hb hd' (sub_right_inj.mp h₃)
      (sub_right_inj.mp h₄))
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinCells
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}

def radius (G : Grid) (o : Bool) := if o then G.V else G.R*G.S
def mesh (G : Grid) (o : Bool) := if o then cell G else smallCell G
def quote (G : Grid) (o : Bool) (k d : ℤ) (D : ℕ) := if o then far G k d D else cheap G k

def Allowed (G : Grid) (o : Bool) (k d R : ℤ) (D : ℕ) :=
  o=true → large G d R ∧ |k*d|≤G.R ∧ 2*G.K.natAbs≤G.top ∧ Mat.tauBound (need G k d) D

def Near (G : Grid) (o : Bool) (B : ℕ) (e f : Ticket) : Prop :=
  |e.n^2*e.t-f.n^2*f.t|≤(B:ℤ)*(G.K*G.R*G.S) ∧
  |e.v^2*e.t-f.v^2*f.t|≤(B:ℤ)*(G.K*G.R*G.S) ∧
  |e.sep f|≤(B:ℤ)*(G.R*G.S*radius G o)

theorem near_diff (he : Fits G (k*d) e) (hf : Fits G (k*d) f) (h : Near G o B e f) :
    mesh G o f-mesh G o e∈cube B ×ˢ (cube B ×ˢ cube B) := by
  have hr := G.pr
  have hs := G.ps
  have hk := G.pk
  cases o
  · simp only [mesh,Bool.false_eq_true,if_false,smallCell,cell,Prod.mk_sub_mk,
      mem_product,mem_cube,sub_self,abs_zero]
    refine ⟨?_,?_,Nat.cast_nonneg _⟩
    · rw [abs_sub_comm];exact div_same (by positivity) h.1
    · rw [abs_sub_comm];exact div_same (by positivity) h.2.1
  · have hn : Ticket.Near G B e f := h
    obtain ⟨ha,hb,hc⟩ := hn.symm
    obtain ⟨ha,hb,hc⟩ := cell_distance hf he (Nat.cast_nonneg _) ha hb hc
    exact mem_product.mpr ⟨mem_cube.mpr ha,mem_product.mpr ⟨mem_cube.mpr hb,mem_cube.mpr hc⟩⟩

theorem selection {U : Finset Ticket} (h : Stable G k d R U) (hk : 0<k) (hd : d≠0)
    (hr : 0<R) (ha : Allowed G o k d R D) :
    (pairs U (mesh G o)).card≤quote G o k d D := by
  cases o
  · exact h.cheap hk hd hr
  · obtain ⟨hg,hj,hu,ht⟩ := ha rfl
    exact h.far hk hd hr hg hj hu ht

def Touch (G : Grid) (o : Bool) (K : ℤ) (B : ℕ) (p : Lift × Lift) : Prop :=
  |p.1.n^2*p.1.t*p.1.s-p.2.n^2*p.2.t*p.2.s|≤(B:ℤ)*(G.K*G.R*G.S)*G.S ∧
  |p.1.v^2*p.1.t*p.1.s-p.2.v^2*p.2.t*p.2.s|≤(B:ℤ)*(G.K*G.R*G.S)*G.S ∧
  |cross p|≤(B:ℤ)*(G.R*radius G o) ∧
  |K*(p.1.size-p.2.size)|<p.1.a*p.2.a

theorem touch_project {z : Lift × Lift}
    (h : Inside G k z.1) (hs : z.1.s=z.2.s) (hc : Touch G o k B z) :
    Pin.Near G o (enlarge G B) (project z).1 (project z).2 := by
  refine ⟨cancel_s h hs _ _ hc.1,cancel_s h hs _ _ hc.2.1,?_⟩
  rw [project_sep,scaled hs,abs_mul,abs_of_pos h.s,enlarge,Nat.cast_mul,
    Int.natCast_natAbs,abs_of_pos G.pt]
  exact (mul_le_mul h.sa hc.2.2.1 (abs_nonneg _) (mul_nonneg G.pt.le G.ps.le)).trans_eq (by ring)

theorem touch_mult {z : Lift × Lift}
    (h : Inside G k z.1) (h' : Inside G k z.2) (hs : z.1.s=z.2.s) (hc : Touch G o k B z) :
    |multiple z| ≤ (↑(enlarge G B):ℤ)*(z.1.a*z.2.a) := by
  have hw := (touch_project h hs hc).2.2
  rw [project_sep] at hw
  apply hw.trans
  have ha : G.R*G.S≤z.1.a := (h.fits 0).lo
  have hb : G.R*G.S≤z.2.a := (h'.fits 0).lo
  have h₁ : G.R≤G.R*G.S := le_mul_of_one_le_right G.pr.le (by have := G.ps;omega)
  have hh : radius G o≤G.R*G.S := by cases o;exact le_rfl;exact G.vr.trans h₁
  have hp : 0<radius G o := by cases o;exact mul_pos G.pr G.ps;exact G.pv
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha (hh.trans hb) hp.le h.toData.pa.le)
    (Nat.cast_nonneg _)
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinProject
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}

def gridCost (G : Grid) (o : Bool) (k d : ℤ) (D L B : ℕ) :=
  ((2*G.labelBound+1)*(2*L+1))^2*quote G o k d D*(2*B+1)^3

def Clean (G : Grid) (k d R : ℤ) (e : Ticket) := Fits G (k*d) e ∧ Mark k d R e

theorem nearby_count {Z : Finset (Ticket × Ticket)}
    (hk : 0<k) (hd : d≠0) (hr : 0<R) (ha : Allowed G o k d R D)
    (h : ∀ p∈Z, Clean G k d R p.1 ∧ Clean G k d R p.2)
    (hl : ∀ p∈Z, |tier d p.1|≤(L:ℤ) ∧ |tier d p.2|≤(L:ℤ))
    (hn : ∀ p∈Z, Pin.Near G o B p.1 p.2) :
    Z.card ≤ gridCost G o k d D L B := by
  let U := Z.image Prod.fst ∪ Z.image Prod.snd
  have hu (e) (he : e∈U) : Clean G k d R e ∧ |tier d e|≤(L:ℤ) := by
    rcases mem_union.mp he with h₁|h₂
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
      exact ⟨(h p hp).1,(hl p hp).1⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₂
      exact ⟨(h p hp).2,(hl p hp).2⟩
  let H := cube B ×ˢ (cube B ×ˢ cube B)
  let C := cube G.labelBound ×ˢ cube L
  have hC (e) (he : e∈U) : (e.t,tier d e)∈C := by
    obtain ⟨⟨hs,_⟩,ht⟩ := hu e he
    apply mem_product.mpr
    exact ⟨mem_cube.mpr (by rw [abs_of_pos hs.t,Grid.labelBound,Int.natCast_natAbs]
                            exact hs.ta.trans (le_abs_self _)),mem_cube.mpr ht⟩
  have he : (pairs U (mesh G o)).card ≤ C.card^2 * quote G o k d D := by
    apply pair_cost U (mesh G o) (fun e => (e.t,tier d e)) C hC
    intro c _
    exact selection ⟨fun e he => (hu _ (mem_filter.mp he).1).1.2,
      fun e he => (hu _ (mem_filter.mp he).1).1.1,fun _ he _ hf =>
        Prod.mk.inj ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)⟩ hk hd hr ha
  have hz (p) (hp : p∈Z) : mesh G o p.2-mesh G o p.1∈H :=
    near_diff (h p hp).1.1 (h p hp).2.1 (hn p hp)
  apply (nearby U (mesh G o) H Z (fun p hp => ⟨mem_union_left _ (mem_image_of_mem _ hp),
    mem_union_right _ (mem_image_of_mem _ hp)⟩) hz).trans
  apply (Nat.mul_le_mul_right H.card he).trans_eq
  simp only [H,C,card_product,card_cube,gridCost]
  ring

theorem tier_le {L : ℕ} (h : 0<e.a) (hw : |e.w|≤(L:ℤ)*e.a) :
    |tier d e| ≤ (↑(d.natAbs*L:ℕ):ℤ) := by
  apply ediv_bound h
  rw [abs_mul,Nat.cast_mul,Int.natCast_natAbs,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg d)

def projection (G : Grid) (o : Bool) (k d : ℤ) (D B : ℕ) :=
  gridCost G o k d D (d.natAbs*(enlarge G B+1)) (enlarge G B)
def Valid (G : Grid) (k d R : ℤ) (p : Lift) := Inside G (k*d) p ∧ Natural k d R p

theorem projection_bound {U : Finset (Lift × Lift)}
    (hk : 0<k) (hd : d≠0) (hr : 0<R) (ha : Allowed G o k d R D)
    (h : ∀ p∈U, Valid G k d R p.1 ∧ Valid G k d R p.2 ∧ p.1.s=p.2.s ∧ Touch G o (k*d) B p) :
    (U.image both).card ≤ projection G o k d D B := by
  apply (both_le U).trans
  apply Pin.nearby_count hk hd hr ha
  all_goals
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨⟨h₁,ha⟩,⟨h₂,hb⟩,hs,hc⟩ := h p hp
  · exact ⟨⟨h₁.fits _,ha.view hk _⟩,⟨h₂.fits _,hb.view hk _⟩⟩
  · refine ⟨tier_le h₁.toData.pa ?_, tier_le h₂.toData.pa
      (view_right h₁.toData h₂.toData (touch_mult h₁ h₂ hs hc))⟩
    exact (view_le h₁.toData).trans (le_mul_of_one_le_left h₁.toData.pa.le
      (by push_cast;omega))
  · exact touch_project h₁ hs hc
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinEnergy
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}
variable {o : Bool}
variable {P : ℕ} {β : Type*} {U : Finset Lift}

def price (G : Grid) (o : Bool) (k d : ℤ) (D B J P : ℕ) :=
  D^2 * cost G.labelBound J D (enlarge G B) (projection G o k d D B) P

theorem scale_level (h : Natural k d R p) (hc : |d*p.c|≤(J:ℤ)*p.a) :
    |level ((g:ℤ)*d) p|≤(↑(g*J:ℕ):ℤ) := by
  apply ediv_bound h.toData.pa
  rw [mul_assoc,abs_mul,abs_of_nonneg (show 0≤(g:ℤ) by positivity),Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- For two lifts in one cell, retain a single common label by Cauchy.
    Grouping by the gcd of the labels pays for the extra fibers in recovery. -/
theorem energy (f : Lift → β) (hk : 0<k) (hd : d≠0) (hr : 0<R)
    (ha : Allowed G o k d R D) (hD : Mat.tauBound M D)
    (hK : (k*d).natAbs≤M) (hu : U.card≤P)
    (h : ∀ p∈U,Valid G k d R p)
    (hm : ∀ p∈U,p.size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U,(multiple (p,q)).natAbs≤M)
    (hj : ∀ p∈U, |d*p.c|≤(J:ℤ)*p.a)
    (hc : ∀ p∈U,∀ q∈U, f p=f q → Touch G o (k*d) B (p,q)) :
    (pairs U f).card≤price G o k d D B J P := by
  have hv₀ : (k*d).natAbs≠0 := (Int.natAbs_pos.mpr (mul_ne_zero hk.ne' hd)).ne'
  have hg (p) (hp : p∈U) : group p∈(k*d).natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨(h p hp).2.group_dvd,hv₀⟩
  unfold price
  refine le_trans (pair_cost U f group _ hg ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hD _ hK) _))
  intro g _
  let V := U.filter (group · = g)
  have sub : V⊆U := filter_subset ..
  have hp (p) (hx : p∈together V f) :
      Valid G k d R p.1 ∧ Valid G k d R p.2 ∧ p.1.s=p.2.s ∧ Touch G o (k*d) B p := by
    obtain ⟨h₁,h₂,he,hs⟩ := together_iff.mp hx
    exact ⟨h _ (sub h₁),h _ (sub h₂),hs,hc _ (sub h₁) _ (sub h₂) he⟩
  refine joint V f hk.ne' hd hD (fun p hx => (h _ (sub hx)).2)
    ((card_le_card sub).trans hu) (g:=g) (fun _ hx => (mem_filter.mp hx).2) ?_
    (fun p hx => (hp _ hx).2.2.2.2.2.2) (fun p hx => hm _ (sub hx)) ?_ ?_
    (fun p hx => scale_level (h p (sub hx)).2 (hj _ (sub hx))) (projection_bound hk hd hr ha hp)
  · intro p hx
    have hh := (h p (sub hx)).1
    rw [Grid.labelBound, Int.natCast_natAbs,abs_of_pos hh.s]
    exact hh.sa.trans (le_abs_self _)
  · intro p hx
    obtain ⟨hl,hr,_⟩ := together_iff.mp hx
    exact hv p.1 (sub hl) p.2 (sub hr)
  · intro p hx
    obtain ⟨⟨hl,_⟩,⟨hr,_⟩,hs,hh⟩ := hp _ hx
    exact ediv_bound (mul_pos hl.toData.pa hr.toData.pa) (touch_mult hl hr hs hh)
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinSecond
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


def wedge (p : Mat × Mat) := p.1.b*p.2.d-p.2.b*p.1.d
def wedgeAt (k : ℤ) (p : Mat × Mat) := wedge (stretch k p.1,stretch k p.2)

theorem wedge_eq (he : Mark k d R e) (hf : Mark k d R f) :
    wedgeAt k (frames k d (e,f)) = wedge (matrices (k*d) (e,f)) := by
  unfold wedgeAt frames matrices
  simp only [he.stretch,hf.stretch]

theorem right_factor (he : Good u e) (j : ℤ) : e.t ∣ (e.mat u j).d+e.v*j := by
  obtain ⟨a,ha⟩ := he.main
  have hh := valid_mat he j
  change e.n*(e.mat u j).d-e.v*(e.w-j*e.n)=u at hh
  refine ⟨a, mul_left_cancel₀ he.n.ne' ?_⟩
  unfold Ticket.a at ha
  linear_combination ha+hh

theorem wedge_factor (he : Good u e) (hf : Good u f) (ht : e.t=f.t) :
    e.t ∣ wedge (matrices u (e,f)) := by
  obtain ⟨x,hx⟩ := right_factor he e.normIndex
  obtain ⟨y,hy⟩ := right_factor hf e.normIndex
  rw [←ht] at hy
  change e.t ∣ e.v*(f.mat u e.normIndex).d-f.v*(e.mat u e.normIndex).d
  refine ⟨e.v*y-f.v*x,?_⟩
  linear_combination e.v*hy-f.v*hx

theorem small_dvd {a b c : ℤ} (ha : a≠0) (hb : |b|≤G.K) (hc : G.R≤c)
    (hl : |a| *G.K<G.R) (hd : c∣a*b) : b=0 := by
  by_contra hn
  have hm := abs_of_dvd_nonzero hd (mul_ne_zero ha hn)
  apply (not_le.mpr hl)
  apply hc.trans ((le_abs_self c).trans (hm.trans ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem zero_wedge (he : Fits G u e) (hf : Fits G u f)
    (hu : u≠0) (hl : |u| *G.K<G.R) (hn : |e.n-f.n|≤G.K) (hv : |e.v-f.v|≤G.K)
    (hw : wedge (matrices u (e,f))=0) : e.n=f.n ∧ e.v=f.v := by
  let l := e.normIndex
  let a := (e.mat u l).d
  let b := (f.mat u l).d
  change e.v*b-f.v*a=0 at hw
  have h₁ := valid_mat he.toGood l
  have h₂ := valid_mat hf.toGood l
  change e.n*a-e.v*e.lower l=u at h₁
  change f.n*b-f.v*f.lower l=u at h₂
  have heq : e.v=f.v := by
    refine sub_eq_zero.mp (small_dvd hu hv hf.vr hl ?_)
    refine ⟨f.n*a-e.v*f.lower l-u,?_⟩
    linear_combination f.n*hw-e.v*h₂
  rw [←heq] at hw h₂
  have hb := mul_left_cancel₀ he.v.ne' (sub_eq_zero.mp hw)
  rw [hb] at h₂
  refine ⟨sub_eq_zero.mp (small_dvd hu hn he.vr hl ?_),heq⟩
  refine ⟨f.n*e.lower l-e.n*f.lower l,?_⟩
  linear_combination f.n*h₁-e.n*h₂
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinWedge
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

structure Bond (G : Grid) (k d R : ℤ) (p : Ticket × Ticket) : Prop where
  fst : Clean G k d R p.1
  snd : Clean G k d R p.2
  label : p.1.t=p.2.t
  grade : tier d p.1=tier d p.2
  shift : |p.1.n-p.2.n|≤G.K
  move : |p.1.v-p.2.v|≤G.K
  diff : p.1≠p.2

variable {a b : Ticket × Ticket}

theorem Bond.factor (h : Bond G k d R a) : a.1.t ∣ wedgeAt k (frames k d a) := by
  rw [show a=(a.1,a.2) from rfl,wedge_eq h.fst.2 h.snd.2]
  exact wedge_factor h.fst.1.toGood h.snd.1.toGood h.label

theorem Bond.nonzero (h : Bond G k d R a) (hk : 0<k) (hd : d≠0)
    (hl : |k*d| *G.K<G.R) : wedgeAt k (frames k d a)≠0 := by
  intro he
  rw [show a=(a.1,a.2) from rfl,wedge_eq h.fst.2 h.snd.2] at he
  obtain ⟨hn,hv⟩ := zero_wedge h.fst.1 h.snd.1 (mul_ne_zero hk.ne' hd) hl h.shift h.move he
  exact h.diff (Mark.inj hd h.fst.2 h.snd.2 hn hv h.label h.grade)

theorem Bond.same (h : Bond G k d R a) (h' : Bond G k d R b)
    (hd : d≠0) (hf : frames k d a=frames k d b) (ht : a.1.t=b.1.t)
    (hh : tier d a.1=tier d b.1) : a=b := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj hf
  have hv := congrArg (stretch k) hl
  have hv' := congrArg (stretch k) hr
  rw [h.fst.2.stretch,h'.fst.2.stretch] at hv
  rw [h.snd.2.stretch,h'.snd.2.stretch] at hv'
  apply Prod.ext
  · exact Mark.inj hd h.fst.2 h'.fst.2 (congrArg Mat.a hv) (congrArg Mat.b hv) ht hh
  · exact Mark.inj hd h.snd.2 h'.snd.2 (congrArg Mat.a hv') (congrArg Mat.b hv')
      (h.label.symm.trans (ht.trans h'.label)) (h.grade.symm.trans (hh.trans h'.grade))

theorem wedge_charge (hk : 0<k) (hd : d≠0) (hl : |k*d| *G.K<G.R)
    (hD : Mat.tauBound M D) (h : ∀ p∈V,Bond G k d R p)
    (hm : ∀ p∈V,(wedgeAt k (frames k d p)).natAbs≤M)
    (hz : ∀ p∈V,|tier d p.1|≤(L:ℤ)) :
    V.card ≤ ((2*L+1)*(2*D))*(V.image (frames k d)).card := by
  apply image_cost V (frames k d) le_rfl
  intro W hw he
  have ht : (W.image (fun p => p.1.t)).card ≤2*D := by
    rcases W.eq_empty_or_nonempty with h₀|⟨q,hq⟩
    · simp [h₀]
    apply image_div W _ hD ((h q (hw hq)).nonzero hk hd hl) (hm q (hw hq))
    intro p hp
    rw [←he p hp q hq]
    exact (h p (hw hp)).factor
  apply image_cost W (fun p => p.1.t) ht
  intro A ha hh
  have hu := ha.trans hw
  have hin : Set.InjOn (fun p : Ticket × Ticket => tier d p.1) (↑A) :=
    fun p hp q hq hi => (h p (hu hp)).same (h q (hu hq)) hd
      (he p (ha hp) q (ha hq)) (hh p hp q hq) hi
  rw [←card_image_of_injOn hin]
  exact image_abs A _ (fun p hp => hz p (hu hp))
end Pin

end ChenMoving.Box
end
