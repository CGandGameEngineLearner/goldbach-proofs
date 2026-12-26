import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup012
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup010

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlexSample
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

def localCost (δ h : ℝ) (J : ℕ) (Z A P : ℝ) :=
  54*cost {0} J Z A P/(δ*h^2)

def corrStep (F : Finset ℤ) (a b : ℤ → ℂ) (p : Point) (j : ℕ) :=
  term F a b (move p.1 j) p.2.1 p.2.2

theorem cost_Ico {l r : ℕ} (hl : l≤r) (J : ℕ) (Z A P : ℝ) :
    cost (Ico l r) J Z A P = cost {0} J Z A P*(r-l:ℝ) := by
  simp only [cost,Nat.card_Ico,card_singleton,Nat.cast_sub hl,Nat.cast_one]
  ring

theorem blocks {α : Type*} {U : Finset α} {y : α → Point}
    {Z h δ : ℝ} {N J : ℕ} {F : Finset ℤ} {a b : ℤ → ℂ} {A P : ℝ}
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hp : ∀ p∈U,InBox Z (y p)) (hz : Z*J≤1) (hw : band F h)
    (ha : Budget F A P a) (hb : Budget F A P b) :
    Blocks U (fun p => tile δ h (y p)) (fun p => corrStep F a b (y p))
      (localCost δ h J Z A P) J := by
  intro V hv l r hl hr
  have hZ : 0≤Z := by rw [←he']; positivity
  have hu (p) (h : p∈V) := tile_ok hh he hδ he' (hp p (hv h))
  have hs (j) (h : j∈Ico l r) : j≤J := (mem_Ico.mp h).2.le.trans hr
  have hz' (j) (h : j∈Ico l r) : Z*j≤1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs j h)) hZ).trans hz
  have hj (j) (hs : j∈Ico l r) : δ*j≤h := by
    calc
      _ ≤ Z*h*j := mul_le_mul_of_nonneg_right (mesh he hδ he') (by positivity)
      _ = Z*j*h := by ring
      _ ≤ h := mul_le_of_le_one_left hh.le (hz' j hs)
  have hee := sample_box V y (fun p => tile δ h (y p)) (c:=fun _ => 1)
    hZ hs hz' hw hh he hδ he' hj ha hb (fun _ _ => by simp)
    (fun p h => (hu p h).1) (fun p h => (hu p h).2)
  simp only [eval,foldSum,one_mul,cost_Ico hl] at hee
  rw [localCost,div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold pref corrStep
  linarith only [hee]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlexMean
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

def flexCost (δ h : ℝ) (s : ℕ) (Z A P : ℝ) :=
  (localCost δ h (2^s) Z A P*2^s)*(((s:ℝ)+1)^2*4)

theorem flexible {G : Grid} {k : ℤ} {U : Finset Lift} {y : Lift → Chart}
    {Z C α β L h δ : ℝ} {D M N I B : ℕ}
    {F : Finset ℤ} {a b : ℤ → ℂ} {s : ℕ} {A P : ℝ}
    (hk : k≠0) (hg : G.admissible k)
    (hd : Mat.tauBound (max (G.need k) M) D)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G k B L h) (hc : 0≤C)
    (hp : ∀ p∈U,Physical G k Z C α β L p (y p))
    (hi : ∀ p∈U, |Lift.level k p|≤(I:ℤ))
    (hm : ∀ p∈U, p.size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U, (Lift.multiple (p,q)).natAbs≤M)
    (hz : Z*((2^s:ℕ):ℝ)≤1) (hw' : band F h)
    (ha : Budget F A P a) (hb : Budget F A P b)
    (l r : Lift → ℕ) (hl : ∀ p∈U,l p≤r p) (hr : ∀ p∈U,r p≤2^s) :
    window U (fun p => corrStep F a b (y p).pt) l r ^ 2 ≤
      (Lift.complexity G k B D I U.card:ℝ)*flexCost δ h s Z A P := by
  have hZ : 0≤Z := by rw [←he']; positivity
  have hk' : 0≤localCost δ h (2^s) Z A P := by
    unfold localCost
    have := cost_nonneg hZ ((show 0≤ mass F a by unfold mass; positivity).trans ha.l2)
      {0} (2^s) P
    positivity
  have hu := blocks (y:=fun p => (y p).pt) hh he hδ he'
    (fun p hp' => (hp p hp').reg.inside) hz hw' ha hb
  have ht := window_bound hk' hu l r hl hr
  rw [mul_assoc,mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (chart_energy hk hg hd hh he hδ he' hw hc hp hi hm hv))
    (show 0≤flexCost δ h s Z A P by unfold flexCost; positivity))

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotMove
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

def test (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (n : ℕ) :=
  poly F a (log (n/X))

namespace Dot

def shift (p : Dot) (j : ℕ) : Dot := {p with m:=p.m+p.step*j}

def value (F : Finset ℤ) (a b : ℤ → ℂ) (k : ℕ) (X : ℝ) (p : Dot) :=
  test F a X (p.m*p.n) * conj (test F b X (p.m*p.v k))

variable {k : ℕ} {p : Dot} {X : ℝ}

theorem Valid.shift (hp : Valid k p) (j : ℕ) : Valid k (p.shift j) := by
  refine ⟨hp.m.trans_le (Nat.le_add_right _ _),hp.n,hp.r,hp.s,hp.t,?_,?_⟩
  · change p.r*p.s∣(p.m+p.step*j)*p.n+2
    rw [show (p.m+p.step*j)*p.n+2=p.m*p.n+2+p.r*p.s*(p.t*j*p.n) by unfold step; ring]
    exact dvd_add hp.left (dvd_mul_right ..)
  · change p.r*p.t∣(p.m+p.step*j)*p.v k+2
    rw [show (p.m+p.step*j)*p.v k+2=p.m*p.v k+2+p.r*p.t*(p.s*j*p.v k) by unfold step; ring]
    exact dvd_add hp.right (dvd_mul_right ..)

theorem shifted_log (hx : 0<X) (hm : 0<p.m) {w : ℕ} (hw : 0<w) (j : ℕ) :
    log ((p.m:ℝ)*w/X)+move ((p.step:ℝ)/p.m) j =
      log (((p.shift j).m*w:ℕ)/X) := by
  unfold move
  rw [←log_mul (by positivity) (by positivity)]
  congr 1
  simp only [shift,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem Valid.corr (F : Finset ℤ) (a b : ℤ → ℂ) (hx : 0<X) (hp : Valid k p) (j : ℕ) :
    corrStep F a b (p.chart X k).pt j = value F a b k X (p.shift j) := by
  simp only [corrStep,term,Chart.pt,chart,value,test]
  rw [shifted_log hx hp.m hp.n,shifted_log hx hp.m hp.pv]
  rfl

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotEndpoint
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

namespace Dot

def cutoff (J M : ℕ) (p : Dot) :=
  min J (if p.m≤M then (M-p.m)/p.step+1 else 0)

variable {k j J M B : ℕ} {p q : Dot}

theorem step_pos (h : Valid k p) : 0<p.step := Nat.mul_pos (Nat.mul_pos h.r h.s) h.t

theorem cutoff_le (J M : ℕ) (p : Dot) : cutoff J M p≤J := min_le_left _ _

theorem cutoff_mono (h : M≤B) (J : ℕ) (p : Dot) :
    cutoff J M p ≤ cutoff J B p := by
  apply min_le_min le_rfl
  split_ifs with h₁ h₂
  · exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right h _))
  · omega
  all_goals exact Nat.zero_le _

theorem cutoff_iff (h : Valid k p) (M : ℕ) (hj : j<J) :
    cutoff J M p≤j ↔ M<(p.shift j).m := by
  rw [cutoff,min_le_iff,or_iff_right (not_le.mpr hj)]
  simp only [shift]
  split_ifs with hn
  · rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (step_pos h),mul_comm j]
    omega
  · omega

theorem cutoff_pair (h : Valid k p) (J M B : ℕ) (j : ℕ) :
    j∈Ico (cutoff J M p) (cutoff J B p) ↔
      j∈range J ∧ M<(p.shift j).m ∧ (p.shift j).m≤B := by
  rw [mem_Ico,mem_range]
  by_cases hj : j<J
  · have hw := cutoff_iff h M hj
    have ht := cutoff_iff h B hj
    omega
  · have := cutoff_le J B p
    omega

theorem shift_inj (j : ℕ) : Function.Injective (fun p : Dot => p.shift j) := by
  intro p q he
  simp only [shift,Dot.mk.injEq] at he
  obtain ⟨hm,hn,hr,hs,ht⟩ := he
  unfold step at hm
  rw [hr,hs,ht] at hm
  exact Dot.ext (Nat.add_right_cancel hm) hn hr hs ht

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotSum
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

namespace Dot

instance : Nonempty Dot := ⟨⟨0,0,0,0,0⟩⟩

def det (k : ℕ) : ℤ := -2*(k:ℤ)

def localSum (F : Finset ℤ) (a b : ℤ → ℂ) (k : ℕ) (X : ℝ)
    (l r : Dot → ℕ) (p : Dot) :=
  ∑ j ∈ Ico (l p) (r p), value F a b k X (p.shift j)

theorem mean {G : Grid} {k : ℕ} {U : Finset Dot}
    {X Z L h δ : ℝ} {D M N I B : ℕ}
    {F : Finset ℤ} {a b : ℤ → ℂ} {s : ℕ} {A P : ℝ}
    (hk : 0<k) (hx : 0<X) (hg : G.admissible (det k))
    (hd : Mat.tauBound (max (G.need (det k)) M) D)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G (det k) B L h)
    (hp : ∀ p∈U,Fit G k X Z L p)
    (hi : ∀ p∈U, |Lift.level (det k) (p.lift k)|≤(I:ℤ))
    (hm : ∀ p∈U, (p.lift k).size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U, (Lift.multiple (p.lift k,q.lift k)).natAbs≤M)
    (hz : Z*((2^s:ℕ):ℝ)≤1) (hw' : band F h)
    (ha : Budget F A P a) (hb : Budget F A P b)
    (l r : Dot → ℕ) (hl : ∀ p∈U,l p≤r p) (hr : ∀ p∈U,r p≤2^s) :
    (∑ p∈U,‖localSum F a b k X l r p‖) ^ 2 ≤
      (Lift.complexity G (det k) B D I U.card:ℝ)*flexCost δ h s Z A P := by
  let V := U.image (lift k)
  let u := Function.invFunOn (lift k) (U:Set Dot)
  have hin : Set.InjOn (lift k) (U:Set Dot) :=
    fun p a q b h => lift_inj hk (hp _ a).toValid (hp _ b).toValid h
  have hlift (p) (hu : p∈U) : u (p.lift k) = p := hin.leftInvOn_invFunOn hu
  have hj (p) (hu : p∈V) : u p∈U ∧ (u p).lift k=p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [hlift x hx]
    exact ⟨hx,rfl⟩
  let y (p : Lift) := (u p).chart X k
  have hfit (p) (hu : p∈V) : Physical G (det k) Z (2/X) (log k + log X) 0 L p (y p) := by
    have h := (hp _ (hj p hu).1).physical hx hk
    rw [(hj p hu).2] at h
    exact h
  have hi' (p) (hu : p∈V) : |Lift.level (det k) p|≤(I:ℤ) := (hj p hu).2 ▸ hi _ (hj p hu).1
  have hm' (p) (hu : p∈V) : p.size.natAbs≤M := (hj p hu).2 ▸ hm _ (hj p hu).1
  have hv' (p) (hu : p∈V) (q) (hq : q∈V) : (Lift.multiple (p,q)).natAbs≤M := by
    have e := hv _ (hj p hu).1 _ (hj q hq).1
    rwa [(hj p hu).2,(hj q hq).2] at e
  have ht := flexible (U:=V) (y:=y) (C:=2/X) (α:=log k + log X) (β:=0) (s:=s) (F:=F) (a:=a) (b:=b) (show det k≠0 by unfold det; positivity) hg hd hh he hδ he'
    hw (by positivity) hfit hi' hm' hv' hz hw' ha hb (l ∘ u) (r ∘ u)
    (fun p hu => hl _ (hj p hu).1) (fun p hu => hr _ (hj p hu).1)
  unfold window V at ht
  rw [card_image_of_injOn hin,sum_image hin] at ht
  refine le_trans ?_ ht
  apply le_of_eq
  refine congrArg (fun x : ℝ => x^2) ?_
  refine sum_congr rfl fun p hu => ?_
  simp only [Function.comp_apply,y,hlift _ hu,localSum]
  refine congrArg (fun z : ℂ => ‖z‖) ?_
  exact sum_congr rfl fun j _ => ((hp _ hu).toValid.corr F a b hx j).symm

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotSlide
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

namespace Dot

structure Slide (U : Finset Dot) (J M B : ℕ) : Prop where
  up : ∀ p∈U,∀ j<J, M<(p.shift j).m → (p.shift j).m≤B → p.shift j∈U
  down : ∀ q∈U,M<q.m → ∀ j<J,∃ p∈U,p.shift j=q
  high : ∀ p∈U,p.m≤B

variable {k j J M B : ℕ} {U : Finset Dot} {p q : Dot}

def mainRange (U : Finset Dot) (M : ℕ) := U.filter (fun p => M<p.m)
def source (U : Finset Dot) (M B j : ℕ) :=
  U.filter (fun p => M<(p.shift j).m ∧ (p.shift j).m≤B)

theorem Slide.image (h : Slide U J M B) (hj : j<J) :
    (source U M B j).image (fun p => p.shift j) = mainRange U M := by
  ext q
  simp only [source,mainRange,mem_image,mem_filter]
  constructor
  · rintro ⟨p,⟨hp,ha,hb⟩,rfl⟩
    exact ⟨h.up p hp j hj ha hb,ha⟩
  · rintro ⟨hq,hl⟩
    obtain ⟨p,hp,rfl⟩ := h.down _ hq hl _ hj
    exact ⟨p,⟨hp,hl,h.high _ hq⟩,rfl⟩

theorem Slide.expand (h : Slide U J M B) (hp : ∀ p∈U,Valid k p)
    (f w : Dot → ℂ)
    (hw : ∀ p∈U,∀ j<J,w (p.shift j)=w p) :
    (J:ℂ)*(∑ p∈mainRange U M,w p*f p) =
      ∑ p∈U,w p*(∑ j∈Ico (cutoff J M p) (cutoff J B p),f (p.shift j)) := by
  have hs (j) (hj : j∈range J) :
      (∑ q∈mainRange U M,w q*f q) =
      ∑ p∈U, if j∈Ico (cutoff J M p) (cutoff J B p) then w p*f (p.shift j) else 0 := by
    rw [←h.image (mem_range.mp hj),sum_image (shift_inj j).injOn,source,sum_filter]
    refine sum_congr rfl fun p hu => ?_
    simp only [cutoff_pair (hp p hu),hw p hu j (mem_range.mp hj),and_iff_right hj]
  rw [←show (∑ _j∈range J, ∑ p∈mainRange U M,w p*f p) =
    (J:ℂ)*(∑ p∈mainRange U M,w p*f p) by simp]
  rw [sum_congr rfl hs,sum_comm]
  refine sum_congr rfl fun p hu => ?_
  rw [←sum_filter,mul_sum]
  have he : (range J).filter (fun j => j∈Ico (cutoff J M p) (cutoff J B p)) =
      Ico (cutoff J M p) (cutoff J B p) := by
    ext j
    rw [mem_filter,and_iff_right_of_imp]
    intro hj
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (cutoff_le ..))
  rw [he]

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotRows
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

namespace Dot

def undo (p : Dot) (j : ℕ) := {p with m := p.m-p.step*j}

variable {k j J R M B : ℕ} {U : Finset Dot} {p : Dot}

theorem Valid.undo (hp : Valid k p) (hj : p.step*j < p.m) :
    Valid k (p.undo j) := by
  refine ⟨Nat.sub_pos_of_lt hj,hp.n,hp.r,hp.s,hp.t,?_,?_⟩
  · change p.r*p.s∣(p.m-p.step*j)*p.n+2
    apply (Nat.dvd_add_iff_left (dvd_mul_right (p.r*p.s) (p.t*j*p.n))).mpr
    rw [show p.r*p.s*(p.t*j*p.n) = p.step*j*p.n by unfold step;ring, add_right_comm,←add_mul,Nat.sub_add_cancel hj.le]
    exact hp.left
  · change p.r*p.t∣(p.m-p.step*j)*p.v k+2
    apply (Nat.dvd_add_iff_left (dvd_mul_right (p.r*p.t) (p.s*j*p.v k))).mpr
    rw [show p.r*p.t*(p.s*j*p.v k) = p.step*j*p.v k by unfold step;ring, add_right_comm,←add_mul,Nat.sub_add_cancel hj.le]
    exact hp.right

theorem shift_undo (hj : p.step*j < p.m) : (p.undo j).shift j=p := by
  simp only [undo,shift,step] at *
  rw [Nat.sub_add_cancel hj.le]

def Rows (U : Finset Dot) (k R B : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
  ∀ p, p∈U ↔ f p.n p.r p.s p.t ∧ R<p.m ∧ p.m≤B ∧ Valid k p

theorem Rows.canSlide {f} (hu : Rows U k R B f)
    (h : ∀ p∈U,R+p.step*J≤M) : Slide U J M B := by
  constructor
  · intro p hp j _ _ hb
    obtain ⟨hf,hr,_,hv⟩ := (hu p).mp hp
    exact (hu _).mpr ⟨hf,hr.trans_le (Nat.le_add_right ..),hb,hv.shift j⟩
  · intro p hp hm j hj
    have he := h p hp
    have hl : R+p.step*j≤M :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left p.step hj.le) R).trans he
    have ht : p.step*j < p.m := by omega
    obtain ⟨hf,hr,hb,hv⟩ := (hu p).mp hp
    refine ⟨p.undo j,(hu _).mpr ⟨hf,?_,?_,hv.undo ht⟩,shift_undo ht⟩
    · change R<p.m-p.step*j
      omega
    · exact (Nat.sub_le ..).trans hb
  · exact fun p hp => ((hu p).mp hp).2.2.1

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DotEstimate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

namespace Dot

def weight (w : ℕ → ℕ → ℕ → ℕ → ℂ) (p : Dot) := w p.n p.r p.s p.t

theorem weighted {G : Grid} {k : ℕ} {U : Finset Dot}
    {X Z L h δ : ℝ} {D M N I B : ℕ}
    {F : Finset ℤ} {a b : ℤ → ℂ} {s : ℕ} {A P : ℝ}
    (hk : 0<k) (hx : 0<X) (hg : G.admissible (det k))
    (hd : Mat.tauBound (max (G.need (det k)) M) D)
    (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hw : Narrow G (det k) B L h)
    (hp : ∀ p∈U,Fit G k X Z L p)
    (hi : ∀ p∈U, |Lift.level (det k) (p.lift k)|≤(I:ℤ))
    (hm : ∀ p∈U, (p.lift k).size.natAbs≤M)
    (hv : ∀ p∈U,∀ q∈U, (Lift.multiple (p.lift k,q.lift k)).natAbs≤M)
    (hz : Z*((2^s:ℕ):ℝ)≤1) (hw' : band F h)
    (ha : Budget F A P a) (hb : Budget F A P b)
    {R H T : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Prop}
    (ht : H≤T) (hr : Rows U k R T f) (hj : ∀ p∈U,R+p.step*2^s≤H)
    (w : ℕ → ℕ → ℕ → ℕ → ℂ) (hw'' : ∀ p∈U,‖weight w p‖≤1) :
    ((2:ℝ)^s*‖∑ p∈mainRange U H,weight w p * value F a b k X p‖)^2 ≤
      (Lift.complexity G (det k) B D I U.card:ℝ)*flexCost δ h s Z A P := by
  have ht' := mean hk hx hg hd hh he hδ he' hw hp hi hm hv hz hw' ha hb
    (cutoff (2^s) H) (cutoff (2^s) T) (fun p _ => cutoff_mono ht _ p)
    (fun p _ => cutoff_le ..)
  have heq := (hr.canSlide hj).expand (fun p hu => (hp p hu).toValid)
    (value F a b k X) (weight w) (fun _ _ _ _ => rfl)
  have ho := congrArg (fun z : ℂ => ‖z‖) heq
  rw [norm_mul,Complex.norm_natCast] at ho
  push_cast at ho
  rw [ho]
  apply le_trans _ ht'
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum (fun p hu => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw'' p hu)

end Dot

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveHit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

structure Hit where
  m : ℕ
  n : ℕ
  r : ℕ
  s : ℕ
  deriving DecidableEq

theorem Hit.ext {x y : Hit} (h0 : x.m=y.m) (h1 : x.n=y.n) (h2 : x.r=y.r) (h3 : x.s=y.s) : x=y := by
  cases x
  cases y
  simp_all

namespace Hit

def out (x : Hit) := (x.m,x.r)
def den (x : Hit) := x.r*x.s
def good (x : Hit) := 0<x.m ∧ 0<x.n ∧ 0<x.r ∧ 0<x.s ∧
  x.r.Coprime x.m ∧ x.den ∣ x.m*x.n+2

def Family (U : Finset Hit) (H T : ℕ) (f : ℕ → ℕ → ℕ → Prop) :=
  ∀ x, x∈U ↔ f x.n x.r x.s ∧ H<x.m ∧ x.m≤T ∧ good x

def offset (p : Hit × Hit) := (p.2.n-p.1.n)/p.1.r

def dot (p : Hit × Hit) : Dot := ⟨p.1.m,p.1.n,p.1.r,p.1.s,p.2.s⟩

def inner (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (w : ℕ → ℕ → ℕ → ℂ) (p : Hit) :=
  w p.n p.r p.s * test F a X (p.m*p.n)

def coeff (k : ℕ) (w : ℕ → ℕ → ℕ → ℂ) (n r s t : ℕ) :=
  w n r s * conj (w (n+k*r) r t)

variable {p : Hit × Hit} {U : Finset Hit}

theorem good.div {x : Hit} (h : good x) : x.r ∣ x.m*x.n+2 :=
  dvd_trans (dvd_mul_right ..) h.2.2.2.2.2

theorem ord {U : Finset Hit} (h : ∀ x∈U,good x) (hp : p∈off U out Hit.n) :
    p.1.n+offset p*p.1.r=p.2.n ∧ 0<offset p := by
  obtain ⟨h₁,h₂,ho,hn⟩ := mem_off.mp hp
  have hd := (h _ h₂).div
  simp only [out,Prod.mk.injEq] at ho
  rw [←ho.1,←ho.2] at hd
  have hdiff : p.1.r∣p.2.n-p.1.n := by
    apply (h _ h₁).2.2.2.2.1.dvd_of_dvd_mul_left
    rw [Nat.mul_sub]
    have ht := Nat.dvd_sub hd (h _ h₁).div
    rwa [Nat.add_sub_add_right] at ht
  have he : offset p*p.1.r = p.2.n-p.1.n := by
    unfold offset
    rw [mul_comm]
    exact Nat.mul_div_cancel' hdiff
  refine ⟨by omega,?_⟩
  by_contra! ht
  rw [Nat.eq_zero_of_le_zero ht,zero_mul] at he
  omega

theorem dot_term {k : ℕ} (h : ∀ x∈U,good x) (hp : p∈off U out Hit.n) (hk : offset p=k)
    (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (w : ℕ → ℕ → ℕ → ℂ) :
    pairTerm (inner F a X w) p =
      Dot.weight (coeff k w) (dot p) * Dot.value F a a k X (dot p) := by
  have he := (ord h hp).1
  rw [hk] at he
  obtain ⟨hm,hr⟩ := Prod.mk.inj (mem_off.mp hp).2.2.1
  simp only [pairTerm,inner,Dot.weight,coeff,Dot.value,Dot.v,dot,map_mul,he]
  rw [←hm,←hr]
  ring

end Hit

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.HitOffset
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

namespace Hit

def layer (U : Finset Hit) (k : ℕ) := (off U out Hit.n).filter (offset · = k)

def unpack (k : ℕ) (p : Dot) : Hit × Hit :=
  (⟨p.m,p.n,p.r,p.s⟩,⟨p.m,p.v k,p.r,p.t⟩)

def same (k : ℕ) (f : ℕ → ℕ → ℕ → Prop) (n r s t : ℕ) :=
  f n r s ∧ f (n+k*r) r t

variable {k R H T : ℕ} {U : Finset Hit} {V : Finset Dot} {f : ℕ → ℕ → ℕ → Prop}

theorem Family.good {x : Hit} (h : Family U H T f) (hx : x∈U) :
    good x := ((h x).mp hx).2.2.2

theorem Family.unpack_dot (h : Family U H T f) (p : Hit × Hit) (hp : p∈layer U k) :
    unpack k (dot p)=p := by
  obtain ⟨hu,he⟩ := mem_filter.mp hp
  obtain ⟨hm,hr⟩ := Prod.mk.inj (mem_off.mp hu).2.2.1
  have hv := (ord (fun _ => h.good) hu).1
  rw [he] at hv
  simp only [unpack,dot,Dot.v,hv]
  cases p with
  | mk a b =>
    cases a; cases b
    simp only [Prod.mk.injEq,Hit.mk.injEq] at *
    simp only [hm,hr,and_self]

theorem Family.toLayer (h : Family U H T f) (hv : Dot.Rows V k R T (same k f))
    (hR : R≤H) (p : Hit × Hit) (hp : p∈layer U k) :
    dot p∈Dot.mainRange V H := by
  obtain ⟨hu,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,hout,hn⟩ := mem_off.mp hu
  have hv' := (ord (fun _ => h.good) hu).1
  rw [he] at hv'
  obtain ⟨hm,hr⟩ := Prod.mk.inj hout
  rw [hr] at hv'
  obtain ⟨hf,hx,hy,hp'⟩ := (h _).mp ha
  obtain ⟨hg,_,_,hq⟩ := (h _).mp hb
  refine mem_filter.mpr ⟨(hv _).mpr ⟨⟨hf,?_⟩,hR.trans_lt hx,hy,?_,?_,?_,?_,?_,?_,?_⟩,hx⟩
  · simp only [dot,hv',hr,hg]
  · exact hp'.1
  · exact hp'.2.1
  · exact hp'.2.2.1
  · exact hp'.2.2.2.1
  · exact hq.2.2.2.1
  · exact hp'.2.2.2.2.2
  · simp only [dot,Dot.v,hv',hm,hr]; exact hq.2.2.2.2.2

theorem cop {r m n : ℕ} (ho : r.Coprime 2) (hd : r ∣ m*n+2) :
    r.Coprime m := by
  have he := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left r m) hd)
    (dvd_trans (Nat.gcd_dvd_right r m) (dvd_mul_right m n))
  rw [Nat.add_sub_cancel_left] at he
  exact Nat.eq_one_of_dvd_one (ho ▸ Nat.dvd_gcd (Nat.gcd_dvd_left r m) he)

end Hit

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.HitLayer
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

namespace Hit

variable {k R H T : ℕ} {U : Finset Hit} {V : Finset Dot} {f : ℕ → ℕ → ℕ → Prop}

theorem Family.ofLayer (h : Family U H T f) (hv : Dot.Rows V k R T (same k f))
    (ho : ∀ n r s, f n r s → r.Coprime 2) (hk : 0<k)
    (p : Dot) (hp : p∈Dot.mainRange V H) : unpack k p ∈ layer U k := by
  obtain ⟨hu,hm⟩ := mem_filter.mp hp
  obtain ⟨⟨h₁,h₂⟩,_,ht,hp'⟩ := (hv p).mp hu
  have hc := cop (ho _ _ _ h₁) (dvd_trans (dvd_mul_right ..) hp'.left)
  have hr := hp'.r
  apply mem_filter.mpr
  constructor
  · refine mem_off.mpr ⟨(h _).mpr ⟨h₁,hm,ht,hp'.m,hp'.n,hr,hp'.s,hc,hp'.left⟩,
      (h _).mpr ⟨h₂,hm,ht,hp'.m,hp'.pv,hr,hp'.t,hc,hp'.right⟩,rfl,?_⟩
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hk hr)
  · simp only [offset,unpack,Dot.v,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hr]

theorem Family.layer_eq (h : Family U H T f) (hv : Dot.Rows V k R T (same k f))
    (ho : ∀ n r s, f n r s → r.Coprime 2) (hk : 0<k) (hr : R≤H)
    (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (w : ℕ → ℕ → ℕ → ℂ) :
    (∑ p∈layer U k,pairTerm (inner F a X w) p) =
      ∑ p∈Dot.mainRange V H,Dot.weight (coeff k w) p * Dot.value F a a k X p := by
  refine sum_bij' (fun p _ => dot p) (fun p _ => unpack k p)
    (h.toLayer hv hr) (h.ofLayer hv ho hk) (h.unpack_dot) (fun _ _ => rfl) ?_
  intro p hp
  exact dot_term (fun _ => h.good) (mem_filter.mp hp).1 (mem_filter.mp hp).2 F a X w

theorem Family.off_eq {K : ℕ} (h : Family U H T f)
    (hw : ∀ p∈U,p.n ≤ K*p.r)
    (z : Hit → ℂ) :
    (∑ p∈off U out Hit.n, pairTerm z p) =
    ∑ k∈Icc 1 K,∑ p∈layer U k,pairTerm z p := by
  symm
  refine sum_fiberwise_of_maps_to (g:=offset) ?_ _
  intro p hp
  obtain ⟨ha,hb,he,_⟩ := mem_off.mp hp
  obtain ⟨hv,ho⟩ := ord (fun _ => h.good) hp
  refine mem_Icc.mpr ⟨ho,?_⟩
  have hu := hw _ hb
  rw [←(Prod.mk.inj he).2] at hu
  exact Nat.le_of_mul_le_mul_right (by omega : offset p * p.1.r ≤ K * p.1.r)
    (h.good ha).2.2.1

end Hit

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.HitCost
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
namespace Hit

def prod (p : Hit) := p.m*p.n

variable {U : Finset Hit} {H T X D : ℕ} {f : ℕ → ℕ → ℕ → Prop}

theorem diag_count (h : ∀ p∈U,good p) (hx : ∀ p∈U,p.prod+2≤X)
    (hd : Mat.tauBound X D) (y : (ℕ×ℕ)×ℕ) :
    (U.filter (fun p => (p.out,p.n)=y)).card ≤ D := by
  by_cases hy : y.1.1*y.2+2≤X
  · apply le_trans _ (hd _ hy)
    apply card_le_card_of_injOn Hit.s
    · intro p hp
      obtain ⟨hu,rfl⟩ := mem_filter.mp hp
      exact Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left ..) (h _ hu).2.2.2.2.2,by omega⟩
    · intro p hp q hq hs
      obtain ⟨ho,hn⟩ := Prod.mk.inj ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      exact Hit.ext (Prod.mk.inj ho).1 hn (Prod.mk.inj ho).2 hs
  · have he : (U.filter (fun p => (p.out,p.n)=y)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hu,rfl⟩ := mem_filter.mp hp
      exact hy (hx _ hu)
    simp [he]

theorem prod_count (h : ∀ p∈U,good p) (x : ℕ) :
    (U.filter (prod · = x)).card ≤ x.divisors.card*((x+2).divisors.card*(x+2).divisors.card) := by
  rw [←card_product,←card_product]
  apply card_le_card_of_injOn (fun p : Hit => (p.n,p.r,p.s))
  · intro p hp
    obtain ⟨hu,rfl⟩ := mem_filter.mp hp
    have ht := h p hu
    have he : p.prod≠0 := (Nat.mul_pos ht.1 ht.2.1).ne'
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left ..,he⟩,mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ht.div,by omega⟩,Nat.mem_divisors.mpr
        ⟨dvd_trans (dvd_mul_left ..) ht.2.2.2.2.2,by omega⟩⟩⟩
  · intro p hp q hq he
    have eq := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    simp only [Prod.mk.injEq] at he
    unfold prod at eq
    rw [←he.1] at eq
    exact Hit.ext (Nat.eq_of_mul_eq_mul_right (h _ (mem_filter.mp hp).1).2.1 eq)
      he.1 he.2.1 he.2.2

end Hit

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.HitMass
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
namespace Hit

variable {U : Finset Hit} {Y D : ℕ} {F : Finset ℤ} {a : ℤ → ℂ} {X : ℝ}
  {w : ℕ → ℕ → ℕ → ℂ}

def bulk (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (U : Finset Hit) :=
  ∑ n∈U.image prod, ‖test F a X n‖^2

theorem inner_cost (h : ∀ p∈U,good p) (hx : ∀ p∈U,p.prod≤Y)
    (hd : Mat.tauBound (Y+2) D) (hw : ∀ p∈U,‖w p.n p.r p.s‖≤1) :
    (∑ p∈U, ‖inner F a X w p‖^2) ≤ (D:ℝ)^3 * bulk F a X U := by
  have hf (p) (hp : p∈U) : p.prod∈U.image prod :=
    mem_image_of_mem _ hp
  rw [←sum_fiberwise_of_maps_to hf,bulk,mul_sum]
  refine sum_le_sum fun x hu => ?_
  have hxy : x≤Y := by obtain ⟨p,hp,rfl⟩ := mem_image.mp hu;exact hx p hp
  have hc : ((U.filter (prod · = x)).card:ℝ)≤(D:ℝ)^3 := by
    have h₁ := hd x (by omega)
    have h₂ := hd (x+2) (by omega)
    have htc := (prod_count h x).trans (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₂))
    rw [show D*(D*D)=D^3 by ring] at htc
    exact_mod_cast htc
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨hu',rfl⟩ := mem_filter.mp hp
  unfold inner prod
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hw _ hu')) 2

end Hit

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.HitBill
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

namespace Hit

def total (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : ℕ → ℕ → ℕ → ℂ) (u : ℕ×ℕ → ℂ) :=
  ∑ p∈U,u p.out * inner F a X w p

def layerSum (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : ℕ → ℕ → ℕ → ℂ) (k : ℕ) :=
  ∑ p∈layer U k,pairTerm (inner F a X w) p

theorem Family.estimate {U : Finset Hit} {V : Finset (ℕ×ℕ)} {Y D H T K : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} {u : ℕ×ℕ → ℂ}
    (h : Family U H T f) (hout : ∀ p∈U,p.out∈V)
    (hK : ∀ p∈U,p.n≤K*p.r) (hx : ∀ p∈U,p.prod≤Y)
    (hd : Mat.tauBound (Y+2) D)
    (hw : ∀ p∈U,‖w p.n p.r p.s‖≤1) (hu : ∀ y∈V,‖u y‖≤1)
    (he : ∀ k∈Icc 1 K,‖layerSum U F a X w k‖≤E) :
    ‖total U F a X w u‖^2 ≤ (V.card:ℝ)*((D:ℝ)^4*bulk F a X U+2*(K*E)) := by
  have hg (p) (hp : p∈U) := h.good hp
  apply (bilinear (g:=Hit.n) hout (inner F a X w) u hu
    (diag_count hg (fun p hp => Nat.add_le_add_right (hx p hp) 2) hd)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · rw [show (D:ℝ)^4=D*(D:ℝ)^3 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left (inner_cost hg hx hd hw) (by positivity)
  · rw [h.off_eq hK]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ((norm_sum_le _ _).trans (sum_le_sum he)).trans_eq (by
      simp [Nat.card_Icc])

end Hit

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LayerControl
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
namespace Hit

def Control (f : ℕ → ℕ → ℕ → Prop) (k H T : ℕ) (X h A P E : ℝ) :=
  ∃ (U : Finset Dot) (G : Grid) (R D M N I B s : ℕ) (Z L δ : ℝ),
    R≤H ∧ Dot.Rows U k R T (same k f) ∧
    (∀ p∈U,R+p.step*2^s≤H) ∧
    G.admissible (Dot.det k) ∧ Mat.tauBound (max (G.need (Dot.det k)) M) D ∧
    h*N=2*π ∧ 0<δ ∧ δ*N=Z ∧ Narrow G (Dot.det k) B L h ∧
    (∀ p∈U,Dot.Fit G k X Z L p) ∧
    (∀ p∈U, |Lift.level (Dot.det k) (p.lift k)|≤(I:ℤ)) ∧
    (∀ p∈U, (p.lift k).size.natAbs≤M) ∧
    (∀ p∈U,∀ q∈U, (Lift.multiple (p.lift k,q.lift k)).natAbs≤M) ∧
    Z*((2^s:ℕ):ℝ)≤1 ∧
    (Lift.complexity G (Dot.det k) B D I U.card:ℝ)*flexCost δ h s Z A P ≤ ((2:ℝ)^s*E)^2

variable {U : Finset Hit} {k Y D H T K : ℕ}
  {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E h A P : ℝ}
  {w : ℕ → ℕ → ℕ → ℂ} {u : ℕ×ℕ → ℂ}

theorem Control.estimate (c : Control f k H T X h A P E)
    (ht : H≤T) (hk : 0<k) (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hf : Family U H T f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (hw' : band F h) (ha : Budget F A P a) :
    ‖layerSum U F a X w k‖≤E := by
  obtain ⟨V,G,R,D,M,N,I,B,s,Z,L,δ,hR,hr,hj,hg,hd,hn,hδ,he',hb,hp,hi,hm,hv,hz,hc⟩ := c
  have hl (p) (hu : p∈V) : ‖Dot.weight (coeff k w) p‖≤1 := by
    obtain ⟨⟨hp,hq⟩,_⟩ := (hr _).mp hu
    unfold Dot.weight coeff
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _ _ _ hq)).trans (hw _ _ _ hp)
  have e := (Dot.weighted hk hx hg hd hh hn hδ he' hb hp hi hm hv hz hw'
    ha ha ht hr hj (coeff k w) hl).trans hc
  unfold layerSum
  rw [hf.layer_eq hr ho hk hR]
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^s by positivity)
  exact le_of_sq_le_sq e (by positivity)

end Hit

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ShortSamples
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real

variable {F : Finset ℤ} {a : ℤ → ℂ} {X h : ℝ} {N Y : ℕ} {U : Finset ℕ}

def index (X h : ℝ) (n : ℕ) := ⌊log (n/X)/h⌋₊

def Positioned (U : Finset ℕ) (X : ℝ) (Y : ℕ) :=
  ∀ n∈U,X≤n ∧ n≤Y ∧ log (n/X) < 2*π

theorem Positioned.cell (hu : Positioned U X Y) (hx : 0<X)
    (hh : 0<h) (he : h*N=2*π) (n : ℕ) (hn : n∈U) :
    index X h n∈range N ∧ log (n/X)∈slot h (index X h n) := by
  obtain ⟨hX,_,hb⟩ := hu n hn
  have hl := log_nonneg ((one_le_div hx).mpr hX)
  exact ⟨floor_range hl hh (hb.trans_eq he.symm),floor_mem hl hh⟩

theorem Positioned.inj (hu : Positioned U X Y) (hx : 0<X)
    (hh : 0<h) (he : h*N=2*π) (hs : Y*h<1) :
    Set.InjOn (index X h) (U:Set ℕ) := by
  intro m hm n hn eq
  have hm' := (hu.cell hx hh he m hm).2
  rw [eq] at hm'
  obtain ⟨hm₀,hm₁,_⟩ := hu _ hm
  obtain ⟨hn₀,hn₁,_⟩ := hu _ hn
  have hq := log_scale (hx.trans_le hm₀) (hx.trans_le hn₀)
    (Nat.cast_le.mpr hm₁) (Nat.cast_le.mpr hn₁) hx
    (slot_dist hm' (hu.cell hx hh he n hn).2)
  have hv := abs_lt.mp (hq.trans_lt hs)
  have h₁ : (m:ℝ)<n+1 := by linarith only [hv]
  have h₂ : (n:ℝ)< m+1 := by linarith only [hv]
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₁))
    (Nat.le_of_lt_succ (by exact_mod_cast h₂))

theorem Positioned.cost (hu : Positioned U X Y) (hx : 0<X)
    (hh : 0<h) (he : h*N=2*π) (hs : Y*h<1) (hb : band F h) (a : ℤ → ℂ) :
    (∑ n∈U, ‖test F a X n‖^2) ≤ 3*N*mass F a := by
  have hin := hu.inj hx hh he hs
  let x (i : ℕ) := if hi : i∈U.image (index X h) then
    log ((mem_image.mp hi).choose / X) else h*i
  have hx' (i) (_ : i∈range N) : x i ∈ slot h i := by
    unfold x
    split_ifs with hi
    · obtain ⟨hu',heq⟩ := (mem_image.mp hi).choose_spec
      have htemp := (hu.cell hx hh he _ hu').2
      rw [heq] at htemp
      exact htemp
    · exact low hh _
  have hx'' (n) (hn : n∈U) : x (index X h n) = log (n/X) := by
    unfold x
    rw [dite_eq_left (mem_image_of_mem _ hn)]
    obtain ⟨hu',heq⟩ := (mem_image.mp (mem_image_of_mem (index X h) hn)).choose_spec
    rw [hin hu' hn heq]
  have hm : U.image (index X h) ⊆ range N := image_subset_iff.mpr
    (fun n hn => (hu.cell hx hh he n hn).1)
  have hee := sample a hb hh he x hx'
  rw [parseval,←he] at hee
  have hw := sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖poly F a (x i)‖^2)
    hm (by intros;positivity)
  rw [sum_image hin] at hw
  apply le_of_mul_le_mul_left _ hh
  apply le_trans _ (show h*(∑ i∈range N, ‖poly F a (x i)‖^2) ≤ h*(3*N*mass F a) by
    linarith only [hee])
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply le_trans _ hw
  exact le_of_eq (sum_congr rfl fun n hn => by rw [hx'' n hn];rfl)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BilinearSieve
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
namespace Hit

theorem bilinear_sieve {U : Finset Hit} {V : Finset (ℕ×ℕ)} {Y D H T K N : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E h A P b : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} {u : ℕ×ℕ → ℂ}
    (ht : H≤T) (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hf : Family U H T f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hout : ∀ p∈U,p.out∈V) (hK : ∀ p∈U,p.n≤K*p.r)
    (hy : Positioned (U.image prod) X Y) (hd : Mat.tauBound (Y+2) D)
    (hb : 0<b) (hn : b*N=2*π) (hs : Y*b<1) (hl : b≤h)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1) (hu : ∀ y∈V,‖u y‖≤1)
    (hw' : band F h) (ha : Budget F A P a)
    (hc : ∀ k∈Icc 1 K,Control f k H T X h A P E) :
    ‖total U F a X w u‖^2 ≤ (V.card:ℝ)*((D:ℝ)^4*(3*N*A)+2*(K*E)) := by
  have hm (p) (hp : p∈U) := (hy _ (mem_image_of_mem prod hp)).2.1
  have ha' : band F b := fun n hn =>
    (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (hw' n hn)
  have hd' : bulk F a X U ≤ 3*N*A := (hy.cost hx hb hn hs ha' a).trans
    (mul_le_mul_of_nonneg_left ha.l2 (by positivity))
  exact (hf.estimate hout hK hm hd (fun p h => hw _ _ _ ((hf p).mp h).1) hu
    (fun k h => (hc _ h).estimate ht (mem_Icc.mp h).1 hx hh he hf ho hw hw' ha)).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hd' (by positivity)) le_rfl) (by positivity))

end Hit

end ChenMoving.Mellin
end
end
