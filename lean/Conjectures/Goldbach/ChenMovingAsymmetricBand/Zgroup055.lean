import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup054
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup014

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundPay
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}

theorem pay_from (hy : 0<y) (hr : 0<r)
    (hb : Below s (line W (!u) d (fun i => m i*p i) p) (sg (!u) * b/(r*y)))
    (hc : sg (!u)*b < (-sg u*grad P z)*r) :
    Pay s W u d m p y z P := by
  refine ⟨_,hb,?_⟩
  rw [← div_div,div_lt_div_iff_of_pos_right hy]
  exact (div_lt_iff₀ hr).mpr hc

theorem Book.up_pay (h : Book s W)
    (hm : Count s m t) (ht : t≤border) (hy : 1/100≤y) (hp : Count s p y)
    (hf : Frame s (fun i => m i*p i) p (t+y) y)
    (hr : 1≤r) (he : mid-t=(r+3/2)*y)
    (hb : (r≤3 ∧ b=2) ∨ (3≤r ∧ r≤4 ∧ b=big r))
    (hc : b<grad P z*r) : Pay s W false d m p y z P := by
  have heq : t+y+r*y=mid-y/2 := by linarith only [he]
  have hfit := fit_cross hm ht hp (by nlinarith only [heq,hf.xpos,hr])
  apply pay_from (b:=b) hf.xpos (by linarith : 0<r)
  · simp only [Bool.not_false,sgt,one_mul]
    rcases hb with ⟨hl,rfl⟩|⟨hl,hl',rfl⟩
    · exact h.quick hf hfit hy hr hl heq
    · rw [← amount_big hl (by linarith)]
      exact h.once hf hfit hy le_rfl ⟨by linarith,by simp⟩ heq
  · simpa using hc

theorem Book.down_pay (h : Book s W)
    (hm : Count s m t) (ht : t≤border) (hy : 1/100≤y) (hp : Count s p y)
    (hf : Frame s (fun i => m i*p i) p (t+y) y)
    (hr : 2≤r) (hr' : r≤4) (he : mid-t=(r+3/2)*y)
    (hc : grad P z*r< small r) : Pay s W true d m p y z P := by
  have heq : t+y+r*y=mid-y/2 := by linarith only [he]
  have hfit := fit_cross hm ht hp (by nlinarith only [heq,hf.xpos,hr])
  apply pay_from (b:=small r) hf.xpos (by linarith : 0<r)
  · simp only [Bool.not_true,sgf,neg_one_mul]
    rw [← amount_small hr hr']
    exact h.once hf hfit hy le_rfl ⟨by linarith,fun _ => hr⟩ heq
  · simp only [Bool.not_true,sgt,sgf,one_mul,neg_mul,neg_lt_neg_iff]
    exact hc

theorem Book.next_pay (h : Book s W)
    (hy : 1/100≤y) (hr : 0<r) (he : mid-t=(r+1)*y)
    (hh : Result s W (!u) e (fun i => m i*p i) p (t+y) b) (hd : e≤d)
    (hc : sg (!u)*b < (-sg u*grad P z)*r) : Pay s W u d m p y z P := by
  apply pay_from (b:=b) (by linarith : 0<y) hr _ hc
  rw [←show mid-(t+y)=r*y by linarith only [he]]
  exact h.lift hd hh


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundFirst
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}
theorem Book.run_u15 (h : Book s W) (hr : Here s m k t x (9/2) v) :
    Result s W true 1 m k t (val u15 v) := by
  refine h.follow (d:=0) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.seed hl hr.2.1 (by linarith only [hl']) true 0
    apply hb.ease hr.2.1
    simpa using cert_u15.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_u15.1 z hz
  rw [show fac 7 z = 3+z by norm_num [fac]] at hc
  apply h.down_pay hr.1.mark hr.2.1 hy hp hf (r:=3+z) (by linarith [hz.1]) (by linarith [hz.2])
    (by linarith only [he])
  exact hc.trans_le (boxf3 z hz).1

theorem Book.run_u14 (h : Book s W) (hr : Here s m k t x (7/2) v) :
    Result s W true 2 m k t (val u14 v) := by
  refine h.follow (d:=1) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.run_u15 (v:=0) ⟨hl,hr.2.1,by simp,by linarith only [hl']⟩
    apply hb.ease hr.2.1
    simpa using cert_u14.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_u14.1 z hz
  rw [show fac 5 z = 2+z by norm_num [fac]] at hc
  apply h.down_pay hr.1.mark hr.2.1 hy hp hf (r:=2+z) (by linarith [hz.1]) (by linarith [hz.2])
    (by linarith only [he])
  exact hc.trans_le (boxf2 z hz).1

theorem Book.run_l15 (h : Book s W) (hr : Here s m k t x (9/2) v) :
    Result s W false 1 m k t (val l15 v) := by
  refine h.follow (d:=0) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.seed hl hr.2.1 (by linarith only [hl']) false 0
    apply hb.ease hr.2.1
    simpa using cert_l15.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_l15.1 z hz
  rw [show fac 7 z = 3+z by norm_num [fac]] at hc
  apply h.up_pay hr.1.mark hr.2.1 hy hp hf (r:=3+z) (b:=big (3+z)) (by linarith [hz.1])
    (by linarith only [he])
  · exact .inr ⟨by linarith [hz.1],by linarith [hz.2],rfl⟩
  exact (boxF3 z hz).2.trans_lt hc

theorem Book.run_l14 (h : Book s W) (hr : Here s m k t x (7/2) v) :
    Result s W false 2 m k t (val l14 v) := by
  refine h.follow (d:=1) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.run_l15 (v:=0) ⟨hl,hr.2.1,by simp,by linarith only [hl']⟩
    apply hb.ease hr.2.1
    simpa using cert_l14.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_l14.1 z hz
  rw [show fac 5 z = 2+z by norm_num [fac]] at hc
  apply h.up_pay hr.1.mark hr.2.1 hy hp hf (r:=2+z) (b:=2) (by linarith [hz.1])
    (by linarith only [he])
  · exact .inl ⟨by linarith [hz.2],rfl⟩
  rwa [two_val] at hc

theorem Book.run_l13 (h : Book s W) (hr : Here s m k t x (5/2) v) :
    Result s W false 3 m k t (val l13 v) := by
  refine h.follow (d:=2) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.run_l14 (v:=0) ⟨hl,hr.2.1,by simp,by linarith only [hl']⟩
    apply hb.ease hr.2.1
    simpa using cert_l13.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_l13.1 z hz
  rw [show fac 3 z = 1+z by norm_num [fac]] at hc
  apply h.up_pay hr.1.mark hr.2.1 hy hp hf (r:=1+z) (b:=2) (by linarith [hz.1])
    (by linarith only [he])
  · exact .inl ⟨by linarith [hz.2],rfl⟩
  rwa [two_val] at hc
theorem Book.run_u1c (h : Book s W) (hf : Frame s m k t x) (ht : t≤border)
    (hl : mid-t≤7/2*x) (z : ℝ) :
    Result s W true 2 m k t (val u1c z) := by
  apply h.truncate hf ht hl
  intro l y hg he
  have hb := h.run_u14 (v:=0) ⟨hg,ht,by simp,by linarith only [he]⟩
  apply hb.ease ht
  rw [flat_u1c z]
  simpa using cert_u1c.le

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundSecond
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}
theorem Book.run_u25 (h : Book s W) (hr : Here s m k t x (9/2) v) (hh : t+x≤border) :
    Result s W true 3 m k t (val u25 v) := by
  refine h.follow (d:=2) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.seed hl hr.2.1 (by linarith only [hl']) true 2
    apply hb.ease hr.2.1
    simpa using cert_u25.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_u25.1 z hz
  rw [show fac 8 z = 7/2+z by norm_num [fac]] at hc
  have hb := h.run_l14 (v:=z)
    ⟨hf,by linarith only [hy',hh,hr.1.xpos],hz,by linarith only [he]⟩
  refine h.next_pay (m:=m) (p:=p) (u:=true) (t:=t) (P:=u25) (d:=2) (z:=z) hy (r:=7/2+z) (by linarith [hz.1]) (by linarith only [he]) hb (by decide) ?_
  simpa using hc

theorem Book.run_u24 (h : Book s W) (hr : Here s m k t x (7/2) v) (hh : t+x≤border) :
    Result s W true 4 m k t (val u24 v) := by
  refine h.follow (d:=3) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.run_u25 (v:=0) ⟨hl,hr.2.1,by simp,by linarith only [hl']⟩ (by have h₁ := hr.2.2.2; nlinarith only [hl',h₁,hr.2.2.1.2,hr.1.xpos,hh])
    apply hb.ease hr.2.1
    simpa using cert_u24.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_u24.1 z hz
  rw [show fac 6 z = 5/2+z by norm_num [fac]] at hc
  have hb := h.run_l13 (v:=z)
    ⟨hf,by linarith only [hy',hh,hr.1.xpos],hz,by linarith only [he]⟩
  refine h.next_pay (m:=m) (p:=p) (u:=true) (t:=t) (P:=u24) (d:=3) (z:=z) hy (r:=5/2+z) (by linarith [hz.1]) (by linarith only [he]) hb (by decide) ?_
  simpa using hc

theorem Book.run_l25 (h : Book s W) (hr : Here s m k t x (9/2) v) (hh : t+x≤border) :
    Result s W false 3 m k t (val l25 v) := by
  refine h.follow (d:=2) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.seed hl hr.2.1 (by linarith only [hl']) false 2
    apply hb.ease hr.2.1
    simpa using cert_l25.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_l25.1 z hz
  rw [show fac 8 z = 7/2+z by norm_num [fac]] at hc
  have hb := h.run_u14 (v:=z)
    ⟨hf,by linarith only [hy',hh,hr.1.xpos],hz,by linarith only [he]⟩
  refine h.next_pay (m:=m) (p:=p) (u:=false) (t:=t) (P:=l25) (d:=2) (z:=z) hy (r:=7/2+z) (by linarith [hz.1]) (by linarith only [he]) hb (by decide) ?_
  simpa using hc

theorem Book.run_l24 (h : Book s W) (hr : Here s m k t x (7/2) v) (hh : t+x≤border) :
    Result s W false 4 m k t (val l24 v) := by
  refine h.follow (d:=3) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.run_l25 (v:=0) ⟨hl,hr.2.1,by simp,by linarith only [hl']⟩ (by have h₁ := hr.2.2.2; nlinarith only [hl',h₁,hr.2.2.1.2,hr.1.xpos,hh])
    apply hb.ease hr.2.1
    simpa using cert_l24.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_l24.1 z hz
  rw [show fac 6 z = 5/2+z by norm_num [fac]] at hc
  have hb := h.run_u1c hf (by linarith only [hy',hh]) (by nlinarith only [he,hz.2,hf.xpos]) z
  refine h.next_pay (m:=m) (p:=p) (u:=false) (t:=t) (P:=l24) (d:=3) (z:=z) hy (r:=5/2+z) (by linarith [hz.1]) (by linarith only [he]) hb (by decide) ?_
  simpa using hc

theorem Book.run_l23 (h : Book s W) (hr : Here s m k t x (5/2) v) (hh : t+x≤border) :
    Result s W false 5 m k t (val l23 v) := by
  refine h.follow (d:=4) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.run_l24 (v:=0) ⟨hl,hr.2.1,by simp,by linarith only [hl']⟩ (by have h₁ := hr.2.2.2; nlinarith only [hl',h₁,hr.2.2.1.2,hr.1.xpos,hh])
    apply hb.ease hr.2.1
    simpa using cert_l23.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_l23.1 z hz
  rw [show fac 4 z = 3/2+z by norm_num [fac]] at hc
  have hb := h.run_u1c hf (by linarith only [hy',hh]) (by nlinarith only [he,hz.2,hf.xpos]) z
  refine h.next_pay (m:=m) (p:=p) (u:=false) (t:=t) (P:=l23) (d:=4) (z:=z) hy (r:=3/2+z) (by linarith [hz.1]) (by linarith only [he]) hb (by decide) ?_
  simpa using hc
theorem Book.run_u2c (h : Book s W) (hf : Frame s m k t x) (ht : t≤border)
    (hl : mid-t≤7/2*x) (ht' : t≤133/500) (z : ℝ) :
    Result s W true 4 m k t (val u2c z) := by
  apply h.truncate hf ht hl
  intro l y hg he
  have hb := h.run_u24 (v:=0) ⟨hg,ht,by simp,by linarith only [he]⟩ (by
    norm_num [mid,border] at he ⊢
    linarith only [ht',he])
  apply hb.ease ht
  rw [flat_u2c z]
  simpa using cert_u2c.le

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundThird
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}
theorem Book.run_u35 (h : Book s W) (hr : Here s m k t x (9/2) v) (hh : t+x+x≤border) :
    Result s W true 5 m k t (val u35 v) := by
  refine h.follow (d:=4) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.seed hl hr.2.1 (by linarith only [hl']) true 4
    apply hb.ease hr.2.1
    simpa using cert_u35.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_u35.1 z hz
  rw [show fac 8 z = 7/2+z by norm_num [fac]] at hc
  have hb := h.run_l24 (v:=z)
    ⟨hf,by linarith only [hy',hh,hr.1.xpos],hz,by linarith only [he]⟩ (by linarith only [hy',hh])
  refine h.next_pay (m:=m) (p:=p) (u:=true) (t:=t) (P:=u35) (d:=4) (z:=z) hy (r:=7/2+z) (by linarith [hz.1]) (by linarith only [he]) hb (by decide) ?_
  simpa using hc

theorem Book.run_u34 (h : Book s W) (hr : Here s m k t x (7/2) v) (hh : t+x+x≤border) :
    Result s W true 6 m k t (val u34 v) := by
  refine h.follow (d:=5) hr (by norm_num) (by norm_num) ?_ ?_
  · intro l y hl hl'
    have hb := h.run_u35 (v:=0) ⟨hl,hr.2.1,by simp,by linarith only [hl']⟩ (by have h₁ := hr.2.2.2; nlinarith only [hl',h₁,hr.2.2.1.2,hr.1.xpos,hh])
    apply hb.ease hr.2.1
    simpa using cert_u34.2.le
  intro p y z hy hy' hz he hp hf
  have hc := cert_u34.1 z hz
  rw [show fac 6 z = 5/2+z by norm_num [fac]] at hc
  have hb := h.run_l23 (v:=z)
    ⟨hf,by linarith only [hy',hh,hr.1.xpos],hz,by linarith only [he]⟩ (by linarith only [hy',hh])
  refine h.next_pay (m:=m) (p:=p) (u:=true) (t:=t) (P:=u34) (d:=5) (z:=z) hy (r:=5/2+z) (by linarith [hz.1]) (by linarith only [he]) hb (by decide) ?_
  simpa using hc

theorem left_pos : 0<left := by norm_num [left]

theorem endpoint_frame (s : Scale ι) {p : ι → ℕ} (hp : Count s p t)
    (hf : ∀ᶠ i in s.l,(p i).Prime ∧ endpoint s left i≤p i) :
    Frame s p (endpoint s left) t left := by
  refine ⟨hp,size s left_pos.le,left_pos,?_⟩
  filter_upwards [hf] with i hi q hq hd
  rw [(Nat.prime_dvd_prime_iff_eq hq hi.1).mp hd]
  exact hi.2

theorem one_frame (s : Scale ι) :
    Frame s (fun _ => 1) (endpoint s left) 0 left :=
  ⟨s.c 1,size s left_pos.le,left_pos,Eventually.of_forall fun _ _ hq hd => (hq.not_dvd_one hd).elim⟩

theorem Book.main_term (h : Book s W) :
    Below s (line W false 0 (fun _ => 1) (endpoint s left)) (-bottom/mid) := by
  have hh := h.seed (one_frame s) (by norm_num [border]) (by norm_num [left,mid]) false 0
  simpa only [Result,sgf,neg_one_mul,sub_zero,Bool.false_eq_true,↓reduceIte] using hh


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundOuter
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}

variable {j lo hi cost : ℤ}

def point (j : ℤ) (v : ℝ) := mid-fac (2*j) v*left
def arg (j : ℤ) (t : ℝ) := (mid-t)/left-((j:ℝ)-1/2)
def rim (j : ℤ) (Q : Jet) (t : ℝ) := -val Q (arg j t)
def outer (j : ℤ) (Q : Jet) (t : ℝ) := grad Q (arg j t)/left

theorem rim_path (j : ℤ) (Q : Jet) : Path (rim j Q) (outer j Q) := by
  constructor
  · intro t _
    have h := ((((hasDerivAt_id' t).const_sub mid).div_const left).sub_const ((j:ℝ)-1/2))
    have he := ((deriv_val Q (arg j t)).comp t h).neg
    convert he using 1
    · rfl
    dsimp only [outer,arg]
    ring
  · intro t _
    have hh : ContinuousAt (arg j) t := by unfold arg;fun_prop
    exact ((grad_cont Q).continuousAt.comp hh).div_const _

theorem rim_at (j : ℤ) (Q : Jet) (x : ℝ) : rim j Q (point j x) = -val Q x := by
  have he : arg j (point j x)=x := by
    unfold arg point fac
    push_cast
    have hh := left_pos
    field_simp
    ring
  rw [rim,he]

theorem point_arg (j : ℤ) (t : ℝ) : point j (arg j t)=t := by
  unfold point arg fac
  push_cast
  have hh := left_pos
  field_simp
  ring

theorem point_anti (j : ℤ) : StrictAnti (point j) := by
  intro a b hab
  unfold point fac
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right (by linarith) left_pos) _

theorem point_range (hl : (0:ℝ)≤lo/200) (hh : (hi:ℝ)/200≤1)
    (ha : point j (hi/200)≤t) (hb : t≤point j (lo/200)) :
    arg j t∈Set.Icc (0:ℝ) 1 := by
  rw [←point_arg j t] at ha hb
  exact ⟨hl.trans ((point_anti j).le_iff_ge.mp hb),
    ((point_anti j).le_iff_ge.mp ha).trans hh⟩

theorem outer_compare (hc : Price j P Q) (ht : t≤border)
    (hv : arg j t∈Set.Icc (0:ℝ) 1) :
    1/2*(val P (arg j t)/(mid-t)) < t*outer j Q t := by
  have hh := hc.strict hv
  have he : fac (2*j) (arg j t)=(mid-t)/left := by
    norm_num [fac,arg]
    ring
  rw [he,show 11/2-(mid-t)/left=t/left by norm_num [mid,left];ring] at hh
  have hm := remains ht
  have hp := left_pos
  unfold outer
  field_simp at hh ⊢
  linarith only [hh]

def sumCost (s : Scale ι) (W : Values ι) (a b : ℝ) (i : ι) :=
  ∑ p∈marks (endpoint s a i) (endpoint s b i),
    (1/2*W i true 6 p (endpoint s left i))/((p:ℝ)-1)

theorem ends (s : Scale ι) (hab : a≤b) :
    ∀ᶠ i in s.l,endpoint s a i ≤ endpoint s b i := by
  filter_upwards [s.high] with i hi
  exact Nat.ceil_mono (rpow_le_rpow_of_exponent_le hi.le hab)

theorem sum_join (h : Below s (sumCost s W a b) x) (h' : Below s (sumCost s W b c) y)
    (hab : a≤b) (hbc : b≤c) : Below s (sumCost s W a c) (x+y) := by
  refine (h.add h').le ?_
  filter_upwards [ends s hab,ends s hbc] with i h₁ h₂
  simp only [sumCost,marks,sum_filter]
  exact (sum_Ico_consecutive _ h₁ h₂).ge


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundBill
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}

variable {j lo hi cost : ℤ}

theorem Book.bill (h : Book s W) (hb : Bill j P Q lo hi cost)
    (hx : (0:ℝ)≤lo/200) (hy : (hi:ℝ)/200≤1)
    (ha : a=point j (hi/200)) (hb' : b=point j (lo/200))
    (hal : left≤a) (hab : a≤b) (hbr : b≤border)
    (d : ℕ) (hd : d≤6)
    (hrow : ∀ p : ι → ℕ,∀ t : ℝ,a≤t → t≤b → t≤border →
      Frame s p (endpoint s left) t left → arg j t ∈ Set.Icc (0:ℝ) 1 →
      mid-t=fac (2*j) (arg j t)*left →
      Result s W true d p (endpoint s left) t (val P (arg j t))) :
    Below s (sumCost s W a b) (cost/1000000) := by
  have h₁ := left_pos.trans_le hal
  have h₂ := h₁.trans_le hab
  have hh := (rim_path j Q).integrate h.ultra (size s h₁.le) (size s h₂.le) h₁ h₂ (ends s hab)
    (F:=fun i p => 1/2*W i true 6 p (endpoint s left i)) (by
      intro p hp t hta htb hc
      have hf := endpoint_frame s hc (by
        filter_upwards [hp,ends s hal] with i hi hl
        exact ⟨(mem_filter.mp hi).2,hl.trans (mem_Ico.mp (mem_filter.mp hi).1).1⟩)
      have hv := point_range hx hy (ha.ge.trans hta) (htb.trans hb'.le)
      have ht := htb.trans hbr
      have hq : mid-t=fac (2*j) (arg j t)*left := by
        have he := point_arg j t
        unfold point at he
        linarith only [he]
      have hu := hrow p t hta htb ht hf hv hq
      have hh' := h.lift hd (show Below s _ _ from hu)
      rw [sgt,one_mul] at hh'
      exact ⟨_,hh'.smul (by norm_num : (0:ℝ)<1/2),outer_compare hb.1 ht hv⟩)
  refine hh.relax ?_
  rw [ha,hb',rim_at,rim_at]
  linarith only [hb.2.bound]


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundDue
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open Jet
variable {k l p Z : ι → ℕ} {t x y r A : ℝ} {u : Bool} {d e : ℕ}
variable {W : Values ι} {P Q : Jet} {v z : ℝ}
theorem Book.due0 (h : Book s W) :
    Below s (sumCost s W (3*left) edge) ((578441:ℤ)/1000000:ℝ) := by
  apply h.bill bill0 (by norm_num) (by norm_num) (by norm_num [point,fac,left,mid])
    (by norm_num [point,fac,left,mid,edge]) (by norm_num [left]) (by norm_num [left,edge])
    (by norm_num [border,left,edge]) 2 (by decide)
  intro p t ha hb ht hf hv he
  apply h.run_u1c hf ht
  · norm_num [mid,left] at ha ⊢
    linarith only [ha]

theorem Book.due1 (h : Book s W) :
    Below s (sumCost s W (117/40*left) (3*left)) ((125199:ℤ)/1000000:ℝ) := by
  apply h.bill bill1 (by norm_num) (by norm_num) (by norm_num [point,fac,left,mid])
    (by norm_num [point,fac,left,mid,edge]) (by norm_num [left]) (by norm_num [left,edge])
    (by norm_num [border,left,edge]) 2 (by decide)
  intro p t ha hb ht hf hv he
  apply h.run_u1c hf ht
  · norm_num [mid,left] at ha ⊢
    linarith only [ha]

theorem Book.due2 (h : Book s W) :
    Below s (sumCost s W (2*left) (117/40*left)) ((1531454:ℤ)/1000000:ℝ) := by
  apply h.bill bill2 (by norm_num) (by norm_num) (by norm_num [point,fac,left,mid])
    (by norm_num [point,fac,left,mid,edge]) (by norm_num [left]) (by norm_num [left,edge])
    (by norm_num [border,left,edge]) 4 (by decide)
  intro p t ha hb ht hf hv he
  apply h.run_u2c hf ht
  · norm_num [mid,left] at ha ⊢
    linarith only [ha]
  · norm_num [left] at hb
    linarith only [hb]

theorem Book.due3 (h : Book s W) :
    Below s (sumCost s W (33/20*left) (2*left)) ((650883:ℤ)/1000000:ℝ) := by
  apply h.bill bill3 (by norm_num) (by norm_num) (by norm_num [point,fac,left,mid])
    (by norm_num [point,fac,left,mid,edge]) (by norm_num [left]) (by norm_num [left,edge])
    (by norm_num [border,left,edge]) 4 (by decide)
  intro p t ha hb ht hf hv he
  refine h.run_u24 ⟨hf,ht,hv,?_⟩ ?_
  · norm_num [fac] at he
    exact he
  · norm_num [left,border] at hb ⊢
    linarith only [hb]

theorem Book.due4 (h : Book s W) :
    Below s (sumCost s W left (33/20*left)) ((1592346:ℤ)/1000000:ℝ) := by
  apply h.bill bill4 (by norm_num) (by norm_num) (by norm_num [point,fac,left,mid])
    (by norm_num [point,fac,left,mid,edge]) (by norm_num [left]) (by norm_num [left,edge])
    (by norm_num [border,left,edge]) 6 (by decide)
  intro p t ha hb ht hf hv he
  refine h.run_u34 ⟨hf,ht,hv,?_⟩ ?_
  · norm_num [fac] at he
    exact he
  · norm_num [left,border] at hb ⊢
    linarith only [hb]

theorem Book.debit (h : Book s W) :
    Below s (sumCost s W left edge) (4478323/1000000) := by
  have h₁ := sum_join h.due4 h.due3 (by norm_num [left]) (by norm_num [left])
  have h₂ := sum_join h₁ h.due2 (by norm_num [left]) (by norm_num [left])
  have h₃ := sum_join h₂ h.due1 (by norm_num [left]) (by norm_num [left])
  have h₄ := sum_join h₃ h.due0 (by norm_num [left]) (by norm_num [edge,left])
  exact h₄.relax (by norm_num)

theorem Book.margin (h : Book s W) :
    ∀ᶠ i in s.l,sumCost s W left edge i + W i false 0 1 (endpoint s left i) < -1687/1000 := by
  apply (h.debit.add h.main_term) _ 
  norm_num [bottom,mid]


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveGate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet

abbrev Mass := (ℕ → ℝ) →ₗ[ℝ] ℝ

def safe (z k n : ℕ) := (bandModulus (z+1) k).Coprime n
def gate (z m k : ℕ) := fun q : ℕ => ind (m∣q+2 ∧ safe z k (q+2))
def part (m : ℕ) := fun q : ℕ => ind (m∣q+2)
def total (μ : Mass) (z m k : ℕ) := μ (gate z m k)

variable {m k z p n l : ℕ} {μ : Mass}

theorem safe_iff : safe z k n ↔ ∀ p : ℕ,p.Prime → z<p → p<k → ¬p∣n := by
  let r : Row := ⟨1,k⟩
  change (r.modulus z).Coprime n ↔ _
  rw [← (not_not : (¬¬(r.modulus z).Coprime n) ↔ _),Nat.Prime.not_coprime_iff_dvd]
  constructor
  · exact fun h p hp hl hk hd => h ⟨p,hp,
      Nat.dvd_of_mem_primeFactors ((r.factors _ _).mpr ⟨hl,hk,hp⟩),hd⟩
  · rintro h ⟨p,hp,hp',hd⟩
    obtain ⟨ha,hb,_⟩ := (r.factors z p).mp
      (Nat.mem_primeFactors.mpr ⟨hp,hp',(r.squarefree z).ne_zero⟩)
    exact h p hp ha hb hd

theorem safe_mono (h : safe z k n) (hl : l≤k) : safe z l n :=
  safe_iff.mpr fun p hp h₁ h₂ => safe_iff.mp h p hp h₁ (h₂.trans_le hl)

theorem safe_next (hz : z<p) :
    safe z (p+1) n ↔ safe z p n ∧ (p.Prime → ¬p∣n) := by
  refine ⟨fun h => ⟨safe_mono h (by omega),fun hp =>
    safe_iff.mp h p hp hz (by omega)⟩,?_⟩
  intro h
  apply safe_iff.mpr
  intro q hq h₁ h₂
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ h₂) with hlt|rfl
  · exact safe_iff.mp h.1 q hq h₁ hlt
  exact h.2 hq

theorem total_mono (hm : Monotone μ) (hl : l≤k) :
    total μ z m k ≤ total μ z m l := by
  apply hm
  intro q
  have hh : safe z k (q+2) → safe z l (q+2) := fun h => safe_mono h hl
  simp only [gate,ind]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto

theorem prime_clear (hf : Free m k) (hp : p.Prime) (hk : p<k) : m.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hd => hk.not_ge (hf p hp hd)).symm

theorem total_step (hz : z<p) (hf : Free m k) (hk : p<k) (μ : Mass) :
    total μ z m p - total μ z m (p+1) =
      if p.Prime then total μ z (m*p) p else 0 := by
  rw [total,total,← map_sub]
  split
  · next hp =>
    apply congrArg μ
    funext q
    have hh : m*p∣q+2 ↔ m∣q+2 ∧ p∣q+2 :=
      ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,fun h =>
      (prime_clear hf hp hk).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [Pi.sub_apply,gate,ind,safe_next hz,hp,true_implies,hh]
    split_ifs <;> first | ring1 | tauto
  · next hp =>
    have h : gate z m p = gate z m (p+1) := by
      funext q
      simp only [gate,safe_next hz,hp,false_implies,and_true]
    rw [h,sub_self,map_zero]

theorem total_sum (hz : z<l) (hf : Free m k) (hl : l≤k) (μ : Mass) :
    total μ z m l - total μ z m k =
      ∑ p∈marks l k,total μ z (m*p) p := by
  rw [← neg_sub,← sum_Ico_sub (total μ z m) hl,← sum_neg_distrib,marks,sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [neg_sub]
  exact total_step (hz.trans_le (mem_Ico.mp hp).1) hf (mem_Ico.mp hp).2 μ


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveLoss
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

def rowSum (X : ℕ) (R : ℕ → ℝ) (m : ℕ) :=
  ∑ j∈(Icc 1 X).filter (m∣·),R j
def loss (X : ℕ) (R : ℕ → ℝ) (d m : ℕ) := ((tau X:ℝ)+1)^d*rowSum X R m

theorem row_nonneg (hr : ∀ j,0≤R j) (m X : ℕ) : 0≤rowSum X R m :=
  sum_nonneg fun _ _ => hr _

theorem loss_nonneg (hr : ∀ j,0≤R j) (d m X : ℕ) : 0≤loss X R d m :=
  mul_nonneg (by positivity) (row_nonneg hr _ _)

theorem loss_inc (hr : ∀ j,0≤R j) (m X : ℕ) (hd : d≤e) :
    loss X R d m ≤ loss X R e m :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hd) (row_nonneg hr _ _)

theorem split_sum (m X : ℕ) (R : ℕ → ℝ) (U : Finset ℕ) :
    (∑ p∈U,rowSum X R (m*p)) =
    ∑ j∈Icc 1 X,((U.filter fun p => m*p∣j).card:ℝ)*R j := by
  simp only [rowSum,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem row_sum_le (hr : ∀ j,0≤R j) (m X : ℕ) (U : Finset ℕ) :
    (∑ p∈U,rowSum X R (m*p)) ≤ (tau X:ℝ)*rowSum X R m := by
  rw [split_sum,rowSum,sum_filter,mul_sum]
  apply sum_le_sum
  intro j hj
  have hn : 0<j := (mem_Icc.mp hj).1
  by_cases h : m∣j
  · have hsub : U.filter (fun p => m*p∣j) ⊆ j.divisors := by
      intro p hp
      exact Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans (mem_filter.mp hp).2,hn.ne'⟩
    rw [if_pos h]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hsub).trans
      (tau_bound X _ (mem_Icc.mp hj).2))) (hr j)
  · have he : U.filter (fun p => m*p∣j)=∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun hp => h ((dvd_mul_right ..).trans hp.2)
    simp [he,h]

theorem loss_next (hr : ∀ j,0≤R j) (m X d : ℕ) (U : Finset ℕ) :
    loss X R d m + (∑ p∈U,loss X R d (m*p)) ≤ loss X R (d+1) m := by
  simp only [loss,←mul_sum]
  have he := mul_le_mul_of_nonneg_left (row_sum_le hr m X U)
    (show 0≤((tau X:ℝ)+1)^d by positivity)
  rw [pow_succ]
  linarith only [he]

def value (μ : Mass) (X z : ℕ) (R : ℕ → ℝ) (u : Bool) (d m k : ℕ) :=
  (m.totient:ℝ)*(sg u * total μ z m k - loss X R d m)

theorem value_inc (hr : ∀ j,0≤R j) (hd : d≤e) :
    value μ X z R u e m k ≤ value μ X z R u d m k :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (loss_inc hr m X hd) _) (Nat.cast_nonneg _)

theorem value_mono (hm : Monotone μ) (hl : l≤k) :
    value μ X z R true d m k ≤ value μ X z R true d m l := by
  unfold value
  rw [sgt,one_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (total_mono hm hl) le_rfl) (Nat.cast_nonneg _)


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveValue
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

theorem value_prime (hp : p.Prime) (hm : m.Coprime p) :
    value μ X z R u d (m*p) n / ((p:ℝ)-1) =
      (m.totient:ℝ)*(sg u*total μ z (m*p) n-loss X R d (m*p)) := by
  rw [value,Nat.totient_mul hm,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one]
  have hh : (p:ℝ)-1≠0 := (sub_pos.mpr (by exact_mod_cast hp.one_lt : (1:ℝ)<p)).ne'
  field_simp

theorem value_remove (hz : z<l) (hf : Free m k) (hl : l≤k)
    (hr : ∀ j,0≤R j) (μ : Mass) (X d : ℕ) (u : Bool) :
    value μ X z R u (d+1) m k ≤ value μ X z R u d m l +
      ∑ p∈marks l k,value μ X z R (!u) d (m*p) p / ((p:ℝ)-1) := by
  have hh := total_sum hz hf hl μ
  have hq : (∑ p∈marks l k,value μ X z R (!u) d (m*p) p / ((p:ℝ)-1)) =
      (m.totient:ℝ)*(sg (!u)*(total μ z m l-total μ z m k) -
        ∑ p∈marks l k,loss X R d (m*p)) := by
    rw [hh,mul_sum,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro p hp
    exact value_prime (mem_filter.mp hp).2 (prime_clear hf (mem_filter.mp hp).2
      (mem_Ico.mp (mem_filter.mp hp).1).2)
  rw [hq,value,value,←mul_add,opposite]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [loss_next hr m X d (marks l k)]

def score (z k b : ℕ) (q : ℕ) :=
  gate z 1 k q - ∑ p∈marks k b,1/2*gate z p k q

theorem score_eq (μ : Mass) (z k b : ℕ) :
    μ (score z k b) = total μ z 1 k - ∑ p∈marks k b,1/2*total μ z p k := by
  have h : score z k b=gate z 1 k - ∑ p∈marks k b,(1/2:ℝ) • gate z p k := by
    funext q
    simp only [score,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,map_sub,map_sum]
  simp only [map_smul,smul_eq_mul,total]

theorem value_score (hr : ∀ j,0≤R j) (μ : Mass) (X z k b : ℕ) :
    - μ (score z k b) ≤
      (∑ p∈marks k b, (1/2*value μ X z R true 6 p k)/((p:ℝ)-1)) +
        value μ X z R false 0 1 k + loss X R 7 1 := by
  have hh : (∑ p∈marks k b, (1/2*value μ X z R true 6 p k)/((p:ℝ)-1)) =
      (∑ p∈marks k b,1/2*total μ z p k) - 1/2*∑ p∈marks k b,loss X R 6 p := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have he := value_prime (m:=1) (μ:=μ) (z:=z) (R:=R) (X:=X) (u:=true) (d:=6)
      (n:=k) (mem_filter.mp hp).2 (Nat.coprime_one_left _)
    simp only [one_mul,Nat.totient_one,Nat.cast_one,sgt] at he
    rw [mul_div_assoc,he,mul_sub]
  have he := loss_next hr 1 X 6 (marks k b)
  simp only [one_mul] at he
  rw [hh,score_eq,value,Nat.totient_one,Nat.cast_one,one_mul,sgf]
  linarith only [he,loss_inc hr 1 X (show 0≤6 by decide),
    sum_nonneg (s:=marks k b) (fun p _ => loss_nonneg hr 6 p X)]


end ChenMoving.Bound
end
end
