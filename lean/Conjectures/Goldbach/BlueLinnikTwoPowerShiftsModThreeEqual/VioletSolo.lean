import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletVerifier
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletBook
-- SPDX-License-Identifier: Apache-2.0

/- YfDispersion -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (plus minus prod sq_read decimal)
variable {a : Point} {o : Leaf} {q₀ v : ℝ} {i : ℕ} {D : Bed}

lemma picked (E : Rules D o) :
    (1.1+125/351*D.x)*Lotus.Violet.Z D o 1.1 = 1.1*o.V+o.w+125/351*o.X := by
  have hx := E.range.1.trans E.range.2
  have hd : 0 < (1.1:ℝ)+125/351*D.x := by positivity
  unfold Lotus.Violet.Z
  rw [show Aspen.pad 1.1 = (125:ℝ)/351 by norm_num [Aspen.pad],mul_div_cancel₀ _ hd.ne']

lemma rd_drift (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) (k : ℕ) :
    (drift i).read a k = o.X-D.x*Lotus.Violet.Z D o 1.1 := by
  simp only [drift,minus,prod,decimal,rd_j h d,w,Form.id_read,h.w]
  linarith only [picked E]

lemma rd_X (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) (k : ℕ) :
    (X i).read a k = o.X := by
  rw [X,plus,prod,rd_drift h d E,rd_pick h d,Base.x,Form.id_read,d.x,sub_add_cancel]

lemma density_ok (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) :
    All a (densityCuts i) := by
  simp only [All,densityCuts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,prod,minus,sq_read,rd_pick h d,rd_X h d E,rd_R h,rd_T h,
    Form.r1,V,m,S,Base.x,Form.id_read,h.V,h.m,h.S,d.x]
  have H := pick_range E
  exact ⟨H.1,sub_nonneg.mpr H.2,E.range.1,sub_nonneg.mpr E.range.2,sub_nonneg.mpr E.x₁,
    sub_nonneg.mpr E.x₂,sub_nonneg.mpr (E.x₃.trans_eq (mul_comm ..)),
    sub_nonneg.mpr (E.x₄.trans_eq (mul_comm ..)),sub_nonneg.mpr E.x₅⟩

lemma corner (E : Rules D o) : Positive2 o.S (o.T-o.m*o.R) (o.X-o.R^2) :=
  positive2 (sub_nonneg.mpr E.crown.profile.moment) (sub_nonneg.mpr E.x₁) E.x₅

lemma triangle (E : Rules D o) (a b c : ℝ) :
    0 ≤ 1*a^2+2*o.m*a*b+o.V*b^2+o.X*c^2+2*o.R*a*c+2*o.T*b*c := by
  have t := corner E b c
  unfold Leaf.S at t
  linarith only [t,sq_nonneg (a+o.m*b+o.R*c)]

lemma grams_ok (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) :
    Grams a (densityGrams i) := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have hm : 0 ≤ 1-o.m := by linarith only [P.last]
  have hu : 0 ≤ 1-o.V := by linarith only [P.second]
  simp only [Grams,densityGrams,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,tri_read,bil_read,prod,minus,sq_read,rd_X h d E,rd_R h,rd_T h,
    Form.r1,V,m,S,Base.x,Form.id_read,h.V,h.m,h.S,d.x]
  exact ⟨fun _ => triangle E _ _ _,fun _ => corner E _ _,
    fun _ => positive2 hm (sub_nonneg.mpr E.range.2) E.x₂ _ _,
    fun _ => positive2 hu (sub_nonneg.mpr E.range.2) E.x₄ _ _,
    fun _ => positive2 hv E.range.1 E.x₃ _ _,
    fun _ => positive2 zero_le_one E.range.1 (by rw [one_mul];exact E.x₁) _ _⟩

end
end Linnik2.VioletLedger.Stem
end

/- YfOffset -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
variable {D : Bed} {o : Leaf} {n c e p y x t : ℝ}

def shift₀ (o : Leaf) := o.V+10/11*o.w₀
def dist (x y e : ℝ) := x*e^2+y*(1-2*e)

lemma dist_nonneg (h : y ∈ Set.Icc 0 x) (e : ℝ) : 0 ≤ dist x y e := by
  unfold dist
  linarith only [mul_nonneg h.1 (sq_nonneg (1-e)),mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg e)]

lemma dist_le (h : y ∈ Set.Icc 0 x) (he : e ∈ Set.Icc (0:ℝ) 1) : dist x y e ≤ x := by
  have ha := pow_le_one₀ he.1 he.2 (n:=2)
  have hb := pow_le_one₀ (sub_nonneg.mpr he.2) (sub_le_self 1 he.1) (n:=2)
  unfold dist
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.2),mul_le_mul_of_nonneg_left hb h.1]

lemma dist_balance (h : y ∈ Set.Icc 0 x) (hk : t^2 ≤ n*x)
    (he : (1.1+125/351*x)*(p-e) = t+125/351*(y-x*e)) :
    0 ≤ 10/11*x*n+125/351*dist x y e-(1.1+125/351*x)*(p-e)^2 := by
  have g := congrArg (fun v : ℝ => (p-e)*v) he
  have r := dist_nonneg h p
  unfold dist at r ⊢
  linarith only [g,r,hk,sq_nonneg (t-1.1*(p-e))]

lemma offset_balance (E : Rules D o) :
    0 ≤ 10/11*D.x*(o.K-o.V^2)+125/351*dist D.x o.X (shift₀ o)-
      (1.1+125/351*D.x)*(Lotus.Violet.Z D o 1.1-shift₀ o)^2 := by
  apply dist_balance E.range (planes E).lesser
  unfold Leaf.T shift₀
  linarith only [picked E]

lemma shift₀_mem (E : Rules D o) : shift₀ o ∈ Set.Icc (0:ℝ) 1 := by
  have h := E.crown.profile
  have hv := (sq_nonneg _).trans h.moment
  unfold shift₀
  constructor <;> linarith only [E.sq.1,E.sq.2,hv,h.second]

lemma offset_limit (E : Rules D o) :
    0 ≤ (10/44+125/351)*D.x-1.1*(Lotus.Violet.Z D o 1.1-shift₀ o)^2 := by
  have hx := E.range.1.trans E.range.2
  have hk : o.K-o.V^2 ≤ 1/4 := by linarith only [E.seq.mid,E.seq.tail,sq_nonneg (o.V-1/2)]
  linarith only [offset_balance E,dist_le E.range (shift₀_mem E),
    mul_le_mul_of_nonneg_left hk hx,mul_nonneg hx (sq_nonneg (Lotus.Violet.Z D o 1.1-shift₀ o))]

lemma drift_limits (E : Rules D o) :
    0 ≤ D.x+(o.X-D.x*Lotus.Violet.Z D o 1.1) ∧
    0 ≤ D.x-(o.X-D.x*Lotus.Violet.Z D o 1.1) ∧
    0 ≤ D.x^2-(o.X-D.x*Lotus.Violet.Z D o 1.1)^2 := by
  have hx := E.range.1.trans E.range.2
  have h := pick_range E
  have hu := mul_le_mul_of_nonneg_left h.2 hx
  have hv := mul_nonneg hx h.1
  have a : 0 ≤ D.x+(o.X-D.x*Lotus.Violet.Z D o 1.1) := by linarith only [hu,E.range.1]
  have b : 0 ≤ D.x-(o.X-D.x*Lotus.Violet.Z D o 1.1) := by linarith only [hv,E.range.2]
  exact ⟨a,b,by linarith only [mul_nonneg a b]⟩

end
end Linnik2.VioletLedger.Stem
end

/- YfWitness -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (plus minus prod sq_read decimal finer frac_read)
variable {a : Point} {o : Leaf} {q₀ v : ℝ} {i : ℕ} {D : Bed}

lemma rd_step (h : Reads a o q₀ i) (d : Base.AtRow a D v) (k : ℕ) :
    (step i).read a k = Lotus.Violet.Z D o 1.1-shift₀ o := by
  simp only [step,minus,rd_j h d,adjust,prod,frac_read,wo,Form.id_read,h.wo,shift₀]
  norm_num [d11]
  ring

lemma rd_radius (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) (k : ℕ) :
    (radius i).read a k = dist D.x o.X (shift₀ o) := by
  simp only [radius,plus,prod,Base.x,sq_read,ref,adjust,frac_read,minus,Form.r1,Form.r2,
    rd_X h d E,V,wo,Form.id_read,h.V,h.wo,d.x,dist,shift₀]
  norm_num [d11]

lemma pad_read (a : Point) (k : ℕ) : pad.read a k = 125/351 := by
  norm_num [pad,frac_read,d2808]

lemma scatter_nn (E : Rules D o) : 0 ≤ o.K-o.V^2 := by
  have h := E.gram 0 1 0 0
  linarith only [h]

lemma normal_cut (E : Rules D o) : 0 ≤ o.X-2*o.m*o.T+o.m^2*o.V := by
  have h := positive2 ((sq_nonneg _).trans E.crown.profile.moment) E.range.1 E.x₃ (-o.m) 1
  linarith only [h]

set_option maxHeartbeats 700000 in
lemma pressure_ok (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) :
    All a (pressure i) := by
  have u := drift_limits E
  have v := padded_pair E
  have hx := E.range
  have he := shift₀_mem E
  simp only [All,pressure,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,prod,minus,plus,sq_read,rd_pick h d,rd_X h d E,rd_T h,rd_drift h d E,
    rd_step h d,rd_radius h d E,scatter,pad_read,decimal,frac_read,finer,Form.r1,Form.r2,Form.r4,
    V,m,K,wo,w,Base.x,Form.id_read,h.V,h.m,h.K,h.wo,h.w,d.x]
  refine ⟨u.1,u.2.1,?_,?_,?_,u.2.2,?_,?_,?_,?_,scatter_nn E,?_,normal_cut E,
    dist_nonneg hx _,sub_nonneg.mpr (dist_le hx he)⟩
  · norm_num [d44]
    linarith only [offset_limit E]
  · norm_num [d11]
    linarith only [offset_balance E]
  · exact add_nonneg (mul_nonneg hx.1 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _))
  · linarith only [v.1]
  · linarith only [v.2]
  · linarith only [E.seq.tail,E.seq.mid]
  · linarith only [E.seq.tail,E.seq.mid,sq_nonneg (o.V-1/2)]
  linarith only [(planes E).lesser]

end
end Linnik2.VioletLedger.Stem
end

/- YfPrice -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read cb_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma cubic_square {k x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : w ≤ k*x*Real.sqrt x) :
    w^2 ≤ k^2*x^3 := by
  apply (pow_le_pow_left₀ hw h 2).trans
  rw [mul_pow,Real.sq_sqrt hx]
  exact le_of_eq (by ring)

lemma cubic_gram {k x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : w ≤ k*x*Real.sqrt x) :
    Positive2 x w (k^2*x^2) :=
  positive2 hx (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((cubic_square hx hw h).trans_eq (by ring))

lemma irisC_ok (h : Reads a o r i) (E : Crown D o) :
    Grams a (irisC i) := by
  have hs : 0 ≤ o.S := E.profile.range.2.1.1
  have hj := E.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp E.third
  have h₃ := E.filtered
  simp only [Grams,irisC,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,sq_read,decimal,rd_G h,J,S,C,Form.id_read,h.J,h.S,h.C]
  norm_num at h₁ h₂ h₃ ⊢
  have t := cubic_gram hs E.abs h₁
  have u := cubic_gram hg E.abs h₃
  have v := cubic_gram hj E.abs h₂
  norm_num at t u v
  exact ⟨fun j => t _ _,fun j => u _ _,fun j => v _ _⟩

end
end Linnik2.VioletLedger.Stem
end

/- YfRest -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read cb_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma resid_gram {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z^2 ≤ x*y^3) :
    Positive2 x z (y^3) ∧ Positive2 (x*y) z (y^2) :=
  ⟨positive2 hx (pow_nonneg hy _) h,positive2 (mul_nonneg hx hy) (sq_nonneg _)
    (h.trans_eq (by ring))⟩
lemma quad_gram {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x*y) : Positive2 (x^2) z (y^2) :=
  positive2 (sq_nonneg _) (sq_nonneg _) ((pow_le_pow_left₀ hz h 2).trans_eq (mul_pow ..))

lemma resid_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (E : IrisDual.Layer D o r) : Grams a (residual i) := by
  have ho := E.base.crown
  have hs : 0 ≤ o.S := ho.profile.range.2.1.1
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) ho.profile.nonneg)
  have H₁ := resid_gram hD.c hs ho.cubes.1
  have H₂ := resid_gram hD.q hg ho.cubes.2
  have H₃ := quad_gram E.sq.1 (le_min_iff.mp E.sq.2).1
  have H₄ := quad_gram E.sq.1 (le_min_iff.mp E.sq.2).2
  simp only [Grams,residual,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,sq_read,cb_read,rd_G h,Base.b,Base.e,Base.c,Base.f,
    S,L,q,Form.id_read,h.S,h.L,h.q,d.b,d.e,d.c,d.f]
  exact ⟨fun j => H₁.1 _ _,fun j => H₂.1 _ _,fun j => H₁.2 _ _,fun j => H₂.2 _ _,
    fun j => H₃ _ _,fun j => H₄ _ _⟩

lemma flat_bound {x y s z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y ≤ s) (h : z^2 ≤ x*y^3) :
    z^2 ≤ s^2*y*x := by
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hs 2) (mul_nonneg hy hx)
  linarith only [h,ht]

lemma curves_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (F : p.Fits o) (E : Crown D o) : All a (curves i p) := by
  have hs : 0 ≤ o.S := E.profile.range.2.1.1
  have hj := E.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨u,t⟩ := E.cubes
  have e := cubic_square hs E.abs (le_min_iff.mp E.third).1
  have f := cubic_square hg E.abs E.filtered
  have g := cubic_square hj E.abs (le_min_iff.mp E.third).2
  simp only [All,curves,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,minus,sq_read,cb_read,Form.scale_read,rd_G h,Base.c,Base.f,
    S,J,L,C,Form.id_read,h.S,h.J,h.L,h.C,d.c,d.f]
  refine ⟨sub_nonneg.mpr u,sub_nonneg.mpr t,?_,?_,?_,
    sub_nonneg.mpr (flat_bound hD.c hs F.sm u),sub_nonneg.mpr (flat_bound hD.q hg F.gm t)⟩
  · unfold scaled
    linarith only [e]
  · unfold scaled
    linarith only [f]
  unfold scaled
  linarith only [g]

end
end Linnik2.VioletLedger.Stem
end

/- YfBend -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read cb_read decimal)

lemma spike_max {p : Plot} {o : Leaf} (F : p.Fits o) {k : ℕ} (e : Point) :
    max (2*scaled k*o.m) (2-2*scaled k*o.m) ≤ (spike p k).read e 0 := by
  have h₁ : 2*k*p.hi ≤ Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo) := le_max_left _ _
  have h₂ : 2000000000000 ≤ Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo) + 2*k*p.lo :=
    Nat.sub_le_iff_le_add.mp (le_max_right _ _)
  let b := Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo)
  have ht : 2*(k:ℝ)*p.hi ≤ b := by exact_mod_cast h₁
  have hu : (2000000000000:ℝ) ≤ b+2*(k:ℝ)*p.lo := by exact_mod_cast h₂
  have hi := mul_le_mul_of_nonneg_left F.hi (scaled_nn k)
  have lo := mul_le_mul_of_nonneg_left F.lo (scaled_nn k)
  rw [spike,Form.frac_read]
  change max _ _ ≤ (b:ℝ)/↑(1000000000000:ℕ)
  unfold scaled at hi lo ⊢
  exact max_le (by linarith only [hi,ht]) (by linarith only [lo,hu])

lemma bend_bound {o : Leaf} {D : Bed} {s t u : ℝ} (hD : D.Legal)
    (hj : 0 ≤ o.J) (hm : max t (2-t) ≤ u) (he : s = o.span t) :
    o.bend D t ≤ min (0.7346*s) (0.184*(u^2*o.J)) +
      min (D.B*s) (min (4*D.P*s) (D.P*(s+0.75*(u^2*o.J)))) := by
  subst s
  have hp : 0 ≤ max t (2-t) := by linarith only [le_max_left t (2-t),le_max_right t (2-t)]
  have h₁ : o.motion t ≤ 4*o.span t := min_le_left _ _
  have h₂ : o.motion t ≤ u^2*o.J := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hm 2) hj)
  refine add_le_add (min_le_min le_rfl (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (le_min (min_le_left _ _) ((min_le_right _ _).trans ?_))
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left h₁ hD.p]
  linarith only [mul_le_mul_of_nonneg_left h₂ hD.p]

lemma six_form {A Z w f g b e u : ℝ} (hw : 0 ≤ w)
    (ha : Z ≤ A+w*(min f g+min b (min e u))) :
    0 ≤ A+w*(f+b)-Z ∧ 0 ≤ A+w*(f+e)-Z ∧ 0 ≤ A+w*(f+u)-Z ∧
    0 ≤ A+w*(g+b)-Z ∧ 0 ≤ A+w*(g+e)-Z ∧ 0 ≤ A+w*(g+u)-Z := by
  have t {x y : ℝ} (hx : min f g ≤ x) (hy : min b (min e u) ≤ y) :
      0 ≤ A+w*(x+y)-Z := sub_nonneg.mpr
    (ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hx hy) hw) A))
  have hb := min_le_left b (min e u)
  have he := (min_le_right b (min e u)).trans (min_le_left _ _)
  have hu := (min_le_right b (min e u)).trans (min_le_right _ _)
  exact ⟨t (min_le_left _ _) hb,t (min_le_left _ _) he,t (min_le_left _ _) hu,
    t (min_le_right _ _) hb,t (min_le_right _ _) he,t (min_le_right _ _) hu⟩

lemma six_ok {a : Point} {D : Bed} {v : ℝ} {o : Leaf} {A c w S T : Form} {t u : ℝ}
    (d : Base.AtRow a D v) (hD : D.Legal) (hc : c.read a 0 ≤ o.Y)
    (hw : 0 ≤ w.read a 0) (hy : o.Y ≤ A.read a 0+w.read a 0*o.bend D t)
    (hj : 0 ≤ o.J) (hm : max t (2-t) ≤ u)
    (hs : S.read a 0 = o.span t) (ht : T.read a 0 = u^2*o.J) :
    All a (six A c w S T) := by
  have hb := bend_bound hD hj hm hs
  have h := six_form hw (hc.trans (hy.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb hw) _)))
  simp only [All,six,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,minus,plus,Form.r4,decimal,Base.b,Base.e,Form.id_read,d.b,d.e,ht]
  norm_num at h ⊢
  exact h

end
end Linnik2.VioletLedger
end

/- YfBill -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read cb_read decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone} {t : Task} {f : Bool}

def price (D : Bed) (o : Leaf) (v : ℝ) (t : Task) (f : Bool) :=
  match t with
  | .single => Lupin.rate D
  | .high => Lotus.Violet.Z D o 1.1*Lupin.rate D
  | .low => 0
  | .pair => if f then Lupin.rate D-(1-Lotus.Violet.Z D o 1.1)*v else Lotus.Violet.Z D o 1.1*v

lemma rd_bid (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (hz : Zone.Right D z)
    (t : Task) (f : Bool) : (bid i z t f).read a 0 = price D o v t f := by
  cases t <;> cases f <;>
    simp only [bid,price,↓reduceIte,Bool.false_eq_true,prod,minus,Base.rd_rate d hD hz,
      rd_pick h d,Base.r,Form.id_read,d.r,Form.r1,Form.r0]

lemma fare_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (hz : Zone.Right D z)
    (w : price D o v t f ≤ Lupin.duty D o) : (fare i z t f).read a 0 ≤ o.Y := by
  simp only [fare,prod,minus,plus,Base.rd_slope d hD hz,Base.rd_rebate d,
    rd_Z h d hz,rd_bid h d hD hz,decimal]
  unfold Lupin.duty at w
  linarith only [w]

lemma rd_bin (h : Reads a o r i) : (bin i).read a 0 = max o.B (-0.051*o.S)+r := by
  simp only [bin,plus,B,q,Form.id_read,h.B,h.q]

lemma rd_cube (h : Reads a o r i) : (cube i).read a 0 = o.total := by
  simp only [cube,plus,C,L,Form.id_read,h.C,h.L,Leaf.total]

lemma rd_cut (h : Reads a o r i) (x : Form) :
    (cut i x).read a 0 = o.span (x.read a 0) := by
  simp only [cut,prod,plus,minus,sq_read,Form.r2,K,V,m,H,Form.id_read,h.K,h.V,h.m,h.H,Leaf.span]

lemma rd_static (h : Reads a o r i) (d : Base.AtRow a D v) (x : Form) (W : ℝ) :
    (static i x).read a 0 + (Form.inv d6s).read a 0*W =
    Larch.fourPay D.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+r) o.total W (x.read a 0) := by
  simp only [static,plus,prod,minus,sq_read,cb_read,Form.r2,Form.inv,Form.frac_read,d2,d6s,
    rd_bin h,rd_cube h,Base.rd_D d,S,m,y,w,Form.id_read,h.S,h.m,h.y,h.w,Larch.fourPay,Leaf.S]
  norm_num
  ring

lemma fourth_ok {c : Form} (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hc : c.read a 0 ≤ o.Y) (F : p.Fits o) (hj : 0 ≤ o.J) (n k : ℕ) (nk : n+k = 1000000)
    (w : o.Y ≤ IrisDual.four D o r (scaled n)) :
    All a (fourth i p c n k) := by
  have hx : (m i*dec n).read a 0 = o.m*scaled n := by
    simp only [prod,scale_read,m,Form.id_read,h.m]
  have ht : (2*(m i-m i*dec n)).read a 0 = 2*(o.m-o.m*scaled n) := by
    rw [prod,Form.r2,minus,hx,m,Form.id_read,h.m]
  have hh : scaled n+scaled k = 1 := by
    have g : (n:ℝ)+k = 1000000 := by exact_mod_cast nk
    unfold scaled
    linarith only [g]
  have hq : 2*(o.m-o.m*scaled n) = 2*scaled k*o.m := by
    linarith only [congrArg (fun s => s*o.m) hh]
  apply six_ok (u:=(spike p k).read a 0) (t:=2*(o.m-o.m*scaled n)) d hD hc _ _ hj
  · rw [hq]
    exact spike_max F a
  · rw [rd_cut h,ht]
  · simp only [prod,sq_read,J,Form.id_read,h.J]
  · norm_num [Form.inv,Form.frac_read,d6s]
  rw [rd_static h d,hx]
  exact w

end
end Linnik2.VioletLedger.Stem
end

/- YfStencil -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read cb_read decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone} {t : Task} {f : Bool} {c : Form}

lemma rd_third (h : Reads a o r i) (d : Base.AtRow a D v) :
    (third i).read a 0 =
    Larch.threePay D.D o.m o.y (max o.B (-0.051*o.S)+r) o.total := by
  simp only [third,plus,prod,sq_read,cb_read,decimal,rd_bin h,rd_cube h,Base.rd_D d,
    m,y,Form.id_read,h.m,h.y,Larch.threePay]
  norm_num;ring

lemma rd_more (h : Reads a o r i) (d : Base.AtRow a D v) :
    (more i).read a 0 =
    Larch.extraPay D.D o.m o.y (max o.B (-0.051*o.S)+r) o.total := by
  simp only [more,plus,minus,prod,sq_read,cb_read,Form.r1,Form.r3,decimal,
    rd_bin h,rd_cube h,Base.rd_D d,m,y,Form.id_read,h.m,h.y,Larch.extraPay]
  norm_num;ring

lemma rd_rise (h : Reads a o r i) (d : Base.AtRow a D v) (W : ℝ) :
    (rise i).read a 0+(Form.inv d12).read a 0*W =
    Larch.plusPay D.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+r) o.total W := by
  simp only [rise,plus,minus,prod,sq_read,cb_read,Form.r1,Form.r3,decimal,Form.inv,
    Form.frac_read,d12,d6s,rd_bin h,rd_cube h,Base.rd_D d,m,V,y,w,Form.id_read,
    h.m,h.V,h.y,h.w,Larch.plusPay]
  norm_num;ring

lemma extra_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hc : c.read a 0 ≤ o.Y)
    (F : p.Fits o) (w : IrisDual.Limit D o r) : 0 ≤ (extra i p c).read a 0 := by
  unfold extra
  split
  next g =>
    have hm : (1000000:ℝ) ≤ 3*p.lo := by exact_mod_cast g
    have hl := F.lo
    unfold scaled at hl
    have ht : 1/3 ≤ o.m := by linarith only [hl,hm]
    rw [minus,rd_more h d]
    exact sub_nonneg.mpr (hc.trans (w.edge ht))
  exact (Form.r0 ..).ge

lemma last_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hc : c.read a 0 ≤ o.Y) (F : p.Fits o) (E : IrisDual.Layer D o r) : All a (last i p c) := by
  unfold last
  split
  next g =>
    have hm : (375000:ℝ) ≤ p.lo := by exact_mod_cast g
    have hl := F.lo
    unfold scaled at hl
    have ht : 3/8 ≤ o.m := by linarith only [hl,hm]
    apply six_ok (t:=-1/2) (u:=2.5) d hD hc _ _ E.base.crown.profile.nonneg
    · norm_num
    · rw [rd_cut h,Form.opp,decimal];norm_num
    · simp only [prod,sq_read,decimal,J,Form.id_read,h.J];norm_num
    · norm_num [Form.inv,Form.frac_read,d12]
    rw [rd_rise h d]
    exact E.high.plus ht
  simp [All,Form.r0]

lemma menu_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hz : Zone.Right D z) (F : p.Fits o) (E : IrisDual.Layer D o r)
    (w : price D o v t f ≤ Lupin.duty D o) : All a (menu i p z t f) := by
  have hc := fare_ok h d hD hz w
  have hj := E.base.crown.profile.nonneg
  have u := fourth_ok h d hD hc F hj
  unfold menu
  refine ((((((u 0 1000000 (by decide) ?_).append
    (u 160000 840000 (by decide) ?_)).append (u 330000 670000 (by decide) ?_)).append
    (u 500000 500000 (by decide) ?_)).append ?_).append (last_ok h d hD hc F E)).append ?_
  · norm_num [scaled];exact E.high.a
  · have h₁ := E.high.b
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · have h₁ := E.high.c
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · have h₁ := E.high.d
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      minus,rd_third h d]
    exact ⟨sub_nonneg.mpr (hc.trans E.high.three),extra_ok h d hc F E.high⟩
  simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    minus,Base.rd_D d]
  exact sub_nonneg.mpr (hc.trans E.high.cap)

end
end Linnik2.VioletLedger.Stem
end

/- YfReal -/
section
namespace Linnik2.VioletLedger
noncomputable section
namespace Band

def mid : Band → ℝ
  | .centered _ => 0
  | .interval l u => ((l:ℝ)+u)/2000000

def radius : Band → ℝ
  | .centered n => scaled n
  | .interval l u => (↑(u-l : ℕ) : ℝ)/2000000

def origin (z : Zone) (p q : Plot) (i : ℕ) := (block z p q i).mid
def width (z : Zone) (p q : Plot) (i : ℕ) :=
  if i=47 then (1:ℝ)/10000000000 else (block z p q i).radius

def clamp (y : ℝ) := max (-1) (min 1 y)
def xval (z : Zone) (p q : Plot) (e : Point) : Point :=
  fun i => if i < 64 then clamp ((e i-origin z p q i)/width z p q i) else 0

def seen (z : Zone) (p q : Plot) (e : Point) : Point :=
  fun i => (chart z p q i).read (xval z p q e) 0

variable {z : Zone} {p q : Plot} {e : Point} {i n l u : ℕ}

lemma open_box (z : Zone) (p q : Plot) (e : Point) : Free (xval z p q e) := by
  intro i
  unfold xval
  split
  · exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  simp

lemma mapped (z : Zone) (p q : Plot) (e : Point) : Models (xval z p q e) (seen z p q e) (axis z p q) := by
  intro i
  apply Form.holds
  intro j
  unfold atoms
  split
  next h => exact Holds.atom h
  next h =>
    rw [show xval z p q e j = 0 from ite_eq_right h]
    exact Holds.zero

lemma clamp_law {v r x : ℝ} (h : |v-x| ≤ r) : x+r*clamp ((v-x)/r) = v := by
  have hv := abs_le.mp h
  rcases ((abs_nonneg _).trans h).eq_or_lt with hr | hr
  · rw [←hr,zero_mul,add_zero]
    linarith only [hv.1,hv.2,hr]
  have h₁ : -1 ≤ (v-x)/r := (le_div_iff₀ hr).mpr (by linarith only [hv.1])
  have h₂ : (v-x)/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith only [hv.2])
  rw [clamp,min_eq_right h₂,max_eq_right h₁,mul_div_cancel₀ _ hr.ne',add_sub_cancel]

lemma unscaled (z : Zone) (p q : Plot) (e : Point) (i : ℕ) :
    (raw z p q i).read (xval z p q e) 0 =
    origin z p q i + width z p q i*xval z p q e i := by
  unfold raw origin width
  split
  next h =>
    subst i
    have he : (block z p q 47).mid = 0 := rfl
    rw [he,Form.prod,Form.finer,Form.id_read]
    norm_num
  next h =>
    cases block z p q i with
    | centered n => rw [form,Form.prod,Form.id_read,Form.scale_read,mid,radius,zero_add]
    | interval n m =>
      rw [form,Form.plus,Form.prod,Form.id_read,Form.frac_read,Form.frac_read,mid,radius]
      norm_num [dMid]

lemma restore (hi : i < 64) (h : |e i-origin z p q i| ≤ width z p q i) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  rw [unscaled,show xval z p q e i = _ from ite_eq_left hi]
  exact clamp_law h

lemma raw_centered (hi : i < 64) (hn : i ≠ 47) (hb : block z p q i = .centered n)
    (h : |e i| ≤ scaled n) : (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore hi
  rw [origin,width,ite_eq_right hn,hb,mid,radius,sub_zero]
  exact h

lemma raw_interval (hi : i < 64) (hn : i ≠ 47) (hb : block z p q i = .interval l u)
    (hl : scaled l ≤ e i) (hu : e i ≤ scaled u) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore hi
  rw [origin,width,ite_eq_right hn,hb,mid,radius]
  unfold scaled at hl hu
  have h : l ≤ u := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hl,hu])
  rw [Nat.cast_sub h,abs_le]
  constructor <;> linarith only [hl,hu]

lemma primary (hi : i < 64) (h₁ : i ≠ 1) (h₂ : i ≠ 12) (h₃ : i ≠ 26)
    (hn : i ≠ 47) (hb : block z p q i = .centered n)
    (h : |e i| ≤ scaled n) : seen z p q e i = e i := by
  simp only [seen,chart,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]
  exact raw_centered hi hn hb h

end Band
end
end Linnik2.VioletLedger
end

/- YfRack -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet
namespace Band
variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ}

def rad (z : Zone) (i : ℕ) := ((base z).getD i (.centered 0)).radius

structure Rack (D : Bed) (z : Zone) (v : ℝ) : Prop where
  d : |D.delta| ≤ rad z 0
  x : D.x ≤ rad z 2
  l : |D.l| ≤ rad z 3
  b : D.B ≤ rad z 4
  P : D.P ≤ rad z 5
  c : D.C ≤ rad z 6
  f : D.Q ≤ rad z 7
  u : D.U ≤ rad z 8
  r : v ≤ rad z 9

lemma rate_bound (hD : D.Legal) (hz : Zone.Right D z) :
    Lupin.rate D ≤ rad z 9 := by
  have he := Base.box_ok (fun _ => 0) hD hz
  have hl := (he.bounds hD).2.2.2.1
  have hd := he.right
  have hq := (he.bounds hD).2.2.2.2
  have hx := he.ex
  cases z with
  | center =>
    rw [Lupin.rate,max_eq_left (Lupin.core_range hD hz).2.2.2.2]
    unfold Lupin.high
    change D.l ≤ (dec 748332).read (fun _ => 0) 0 at hl
    change D.delta ≤ (dec 550000).read (fun _ => 0) 0 at hd
    change D.delta^2 ≤ ((dec 550000).read (fun _ => 0) 0)^2 at hq
    change D.x ≤ (dec 560000).read (fun _ => 0) 0 at hx
    change _ ≤ scaled 250000
    simp only [Form.decimal] at hl hd hq hx
    unfold scaled
    linarith only [hl,hd,hq,hx,hD.inner.charge]
  | first | second =>
    change D.l ≤ (dec 5291503).read (fun _ => 0) 0 at hl
    change D.delta ≤ (dec 5622000).read (fun _ => 0) 0 at hd
    change D.delta^2 ≤ ((dec 5622000).read (fun _ => 0) 0)^2 at hq
    change _ ≤ scaled 12000000
    simp only [Form.decimal] at hl hd hq
    unfold scaled Lupin.rate Lupin.high Lupin.low
    apply max_le <;> linarith only [hl,hd,hq,hD.inner.first,hD.inner.charge,hD.inner.high]

lemma row_box (hD : D.Legal) (hz : Zone.Right D z) (hv : v ≤ Lupin.rate D) :
    Rack D z v := by
  have E := Base.box_ok (fun _ => 0) hD hz
  obtain ⟨hb,hp,hl,hr,_⟩ := E.bounds hD
  have hd := abs_le.mpr ⟨E.norm.trans E.left,E.right⟩
  have hw := abs_le.mpr ⟨hl,hr⟩
  have hc := Stem.cube_max hD hz
  have hf : D.Q ≤ (512/12)*scaled z.cap := by
    linarith only [hD.sum,sq_nonneg D.B,sq_nonneg D.P,hD.c,Stem.bed_max hD hz]
  have hu := E.eu
  have hx := E.ex
  refine ⟨hd.trans ?_,hx.trans ?_,hw.trans ?_,hb.trans ?_,hp.trans ?_,hc.trans ?_,hf.trans ?_,
    hu.trans ?_,hv.trans (rate_bound hD hz)⟩
  all_goals cases z <;> norm_num [Base.dh,Base.xm,Base.lm,Base.bm,Base.em,Base.um,Base.wider,
    Form.decimal,Form.r28,rad,base,List.getD,radius,scaled,Zone.cap]

lemma raw_row {i : ℕ} (hi : i < 10) (hz : ((base z).getD i (.centered 0)).mid = 0)
    (h : |e i| ≤ rad z i) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore (by omega)
  rw [origin,width,ite_eq_right (by omega : i ≠ 47),block,ite_eq_left hi,hz,sub_zero]
  exact h

lemma row_seen (p q : Plot) (hD : D.Legal) (hz : Zone.Right D z) (h : Base.AtRow e D v)
    (hv : 0 ≤ v) (hr : v ≤ Lupin.rate D) : Base.AtRow (seen z p q e) D v := by
  have E := row_box hD hz hr
  have hd : (raw z p q 0).read (xval z p q e) 0 = D.delta :=
    (raw_row (z:=z) (e:=e) (i:=0) (by decide) (by cases z <;> rfl) (by rw [h.d];exact E.d)).trans h.d
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (raw z p q 0).sq.read (xval z p q e) 0 = _
    rw [Form.sq_read,hd]
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=2) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.x,abs_of_nonneg ((sq_nonneg _).trans hD.inner.corr)];exact E.x)).trans h.x
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=3) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.l];exact E.l)).trans h.l
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=4) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.b,abs_of_nonneg (hD.b)];exact E.b)).trans h.b
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=5) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.e,abs_of_nonneg (hD.p)];exact E.P)).trans h.e
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=6) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.c,abs_of_nonneg (hD.c)];exact E.c)).trans h.c
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=7) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.f,abs_of_nonneg (hD.q)];exact E.f)).trans h.f
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=8) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.u,abs_of_nonneg (hD.inner.charge)];exact E.u)).trans h.u
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=9) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.r,abs_of_nonneg (hv)];exact E.r)).trans h.r

end Band
end
end Linnik2.VioletLedger
end

/- YfPot -/
section
namespace Linnik2.VioletLedger
noncomputable section
namespace Band
open Lotus.Violet
variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ} {o : Leaf} {r : ℝ}

structure Pot (o : Leaf) (z : Zone) (r : ℝ) : Prop where
  J : |o.J| ≤ scaled 1000000
  H : |o.H| ≤ scaled 530000
  K : |o.K| ≤ scaled 530000
  yo : |o.y₀| ≤ scaled 138000
  wo : |o.w₀| ≤ scaled 138000
  y : |o.y| ≤ scaled (norm z)
  w : |o.w| ≤ scaled (norm z)
  B : |max o.B (-0.051*o.S)| ≤ scaled 184000
  C : |o.C| ≤ scaled 36000
  L : |o.L| ≤ scaled (tail z)
  q : |r| ≤ scaled (top z)

lemma pot_ranges (hD : D.Legal) (hz : Zone.Right D z) :
    D.A ≤ 4*(scaled (norm z))^2 ∧ D.C ≤ 64*(scaled (tail z))^2 ∧ D.B ≤ 4*scaled (top z) := by
  have E := row_box hD hz (le_refl _)
  have h₁ := E.x
  have h₂ := (abs_le.mp E.l).2
  have h₃ := E.c
  have h₄ := E.b
  unfold Bed.A
  cases z <;> norm_num [rad,base,List.getD,radius,scaled,norm,tail,top] at h₁ h₂ h₃ h₄ ⊢ <;>
    exact ⟨by linarith only [h₁,h₂],by linarith only [h₃],by linarith only [h₄]⟩

lemma pot_aux {b T x : ℝ} {n : ℕ} (h : x^2 ≤ T*b) (ht : T ≤ 4*scaled n^2)
    (hb : b ≤ 1/4) (hn : 0 ≤ T) : |x| ≤ scaled n := by
  apply abs_le.mpr
  apply abs_le_of_sq_le_sq' _ (scaled_nn _)
  linarith only [h,ht,mul_le_mul_of_nonneg_left hb hn]

lemma pot (hD : D.Legal) (hz : Zone.Right D z) (E : IrisDual.Layer D o r) : Pot o z r := by
  obtain ⟨ha,hc,hb⟩ := pot_ranges hD hz
  have h := E.base.crown
  have P := h.profile
  have U := E.base.seq
  have M := Stem.planes E.base
  have hs : 0 ≤ o.S := P.range.2.1.1
  have ht : o.S ≤ 1/4 := P.range.2.1.2
  have hK : o.K-o.V^2 ≤ 1/4 := by linarith only [U.tail,U.mid,sq_nonneg (o.V-1/2)]
  have hA : 0 ≤ D.A := by unfold Bed.A;linarith only [hD.inner.corr,sq_nonneg (D.l+0.17240)]
  have hr : 0.17240^2 ≤ 4*(scaled 138000)^2 := by norm_num [scaled]
  refine ⟨?_,?_,?_,pot_aux (le_min_iff.mp h.first).2 hr ht (sq_nonneg _),
    pot_aux M.root hr hK (sq_nonneg _),pot_aux M.field ha ht hA,
    pot_aux (M.second.trans_eq (mul_comm ..)) ha hK hA,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg P.nonneg]
    norm_num [scaled]
    exact P.range.2.2.2.2
  · rw [abs_of_nonneg (U.low.trans U.tail)]
    unfold scaled
    linarith only [U.mid,P.second]
  · rw [abs_of_nonneg U.low]
    unfold scaled
    linarith only [U.tail,U.mid,P.second]
  · rw [abs_le]
    unfold scaled
    exact ⟨by linarith only [ht,le_max_right o.B (-0.051*o.S)],
      by linarith only [ht,(le_min_iff.mp h.second).1,h.floor,show max o.B (-0.051*o.S) = o.B by rw [max_eq_left (by linarith only [h.floor])] ]⟩
  · have H := Stem.cubic_square hs h.abs (le_min_iff.mp h.third).1
    apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (scaled_nn _)
    unfold scaled
    linarith only [H,pow_le_pow_left₀ hs ht 3]
  · apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (scaled_nn _)
    linarith only [h.cubes.1,hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht 3) hD.c]
  rw [abs_of_nonneg E.sq.1]
  linarith only [(le_min_iff.mp E.sq.2).1,hb,mul_le_mul_of_nonneg_left ht hD.b]

end Band
end
end Linnik2.VioletLedger
end

/- YfStem -/
section
namespace Linnik2.VioletLedger
noncomputable section
namespace Band
open Lotus.Violet
variable {z : Zone} {p q b : Plot} {e : Point} {D : Bed} {v : ℝ} {o : Leaf} {r : ℝ} {i : ℕ}

def Place (p q b : Plot) (i : ℕ) := (i=10 ∧ b=p) ∨ (i=24 ∧ b=q)

lemma at_start (pos : Place p q b i) (h : Stem.Reads e o r i) (F : b.Fits o) (z : Zone) :
    seen z p q e i = o.m ∧ seen z p q e (i+1) = o.V ∧ seen z p q e (i+2) = o.S := by
  have hi : i=10 ∨ i=24 := pos.imp And.left And.left
  have hm : (raw z p q i).read (xval z p q e) 0 = o.m := by
    rw [←h.m]
    exact raw_interval (l:=b.lo) (u:=b.hi) (by omega) (by omega)
      (by rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
      (by rw [h.m]; exact F.lo) (by rw [h.m]; exact F.hi)
  have hv : (raw z p q (i+1)).read (xval z p q e) 0 = o.V := by
    rw [←h.V]
    exact raw_interval (l:=b.vl) (u:=b.vh) (by omega) (by omega)
      (by rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
      (by rw [h.V]; exact F.vl) (by rw [h.V]; exact F.vh)
  have c : chart z p q i = raw z p q i := by rcases hi with rfl|rfl <;> rfl
  have d : chart z p q (i+1) = raw z p q (i+1) := by rcases hi with rfl|rfl <;> rfl
  have g : chart z p q (i+2) = raw z p q (i+1)-(raw z p q i).sq := by
    rcases hi with rfl|rfl <;> rfl
  simp only [seen,c,d,g,Form.minus,Form.sq_read,hm,hv,Leaf.S,and_self]

set_option maxHeartbeats 1200000 in
lemma stem_seen (pos : Place p q b i) (h : Stem.Reads e o r i) (F : b.Fits o)
    (hD : D.Legal) (hz : Zone.Right D z) (E : IrisDual.Layer D o r)
    (hx : e 2 = D.x) (hx' : seen z p q e 2 = D.x) :
    Stem.Reads (seen z p q e) o r i := by
  have hi : i=10 ∨ i=24 := pos.imp And.left And.left
  have W := pot hD hz E
  obtain ⟨hm,hv,hs⟩ := at_start pos h F z
  refine ⟨hm,hv,hs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine (primary (n:=1000000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.J
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.J]
    exact W.J
  · refine (primary (n:=530000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.H
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.H]
    exact W.H
  · refine (primary (n:=530000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.K
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.K]
    exact W.K
  · refine (primary (n:=138000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.yo
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.yo]
    exact W.yo
  · refine (primary (n:=138000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.wo
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.wo]
    exact W.wo
  · refine (primary (n:=norm z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.y
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.y]
    exact W.y
  · refine (primary (n:=norm z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.w
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.w]
    exact W.w
  · refine (primary (n:=184000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.B
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.B]
    exact W.B
  · refine (primary (n:=36000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.C
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.C]
    exact W.C
  · refine (primary (n:=tail z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.L
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.L]
    exact W.L
  · refine (primary (n:=top z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.q
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.q]
    exact W.q

  · have a : |e (Stem.slot i)| ≤ scaled 1000000 := by
      rw [h.adj_eq,hx]
      change |Z D o 1.1 - o.V| ≤ _
      have H := E.base.crown.profile
      have b := (sq_nonneg _).trans H.moment
      have w := pick_range E.base
      unfold scaled
      rw [abs_le]
      constructor <;> linarith only [b,H.second,w.1,w.2]
    rw [hx',←hx,←h.adj_eq]
    rcases hi with rfl | rfl
    · exact primary (by decide) (by decide) (by decide) (by decide) (by decide) rfl a
    exact primary (by decide) (by decide) (by decide) (by decide) (by decide) rfl a

end Band
end
end Linnik2.VioletLedger
end

/- YfSolo -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet

def rowValues (D : Bed) (v : ℝ) :=
  [D.delta,D.delta^2,D.x,D.l,D.B,D.P,D.C,D.Q,D.U,v]
def leafValues (o : Leaf) (r : ℝ) :=
  [o.m,o.V,o.S,o.J,o.H,o.K,o.y₀,o.w₀,o.y,o.w,max o.B (-0.051*o.S),o.C,o.L,r]
def point (D : Bed) (v : ℝ) (o o' : Leaf) (r r' : ℝ) (l : List ℝ) : Point :=
  fun i => if i<10 then (rowValues D v).getD i 0 else
    if i<24 then (leafValues o r).getD (i-10) 0 else
    if i<38 then (leafValues o' r').getD (i-24) 0 else
    if i=55 then Stem.adj D.x o else if i=56 then Stem.adj D.x o' else l.getD (i-38) 0

variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ} {o o' : Leaf} {r r' : ℝ}
variable {l : List ℝ} {t : Task} {i : ℕ} {f : Bool}

lemma at_point : Base.AtRow (point D v o o' r r' l) D v := by constructor <;> rfl
lemma left_point : Stem.Reads (point D v o o' r r' l) o r 10 := by constructor <;> rfl
lemma right_point : Stem.Reads (point D v o o' r r' l) o' r' 24 := by constructor <;> rfl

lemma Base.cut_ok (h : AtRow e D v) (hD : D.Legal) (hz : Zone.Right D z)
    (hv : 0 ≤ v) (hr : v ≤ Lupin.rate D) (t : Task) : All e (cut z t) := by
  refine (((common_ok h hD).append (limits_ok h hD hz)).append (priced_ok h hD hz)).append ?_
  cases t <;> simp [chargeRows,All,r,Form.id_read,h.r,hv,Form.minus,rd_rate h hD hz,hr]

namespace Stem
lemma tests_ok (h : Reads e o r i) (d : Base.AtRow e D v) (hD : D.Legal)
    (hz : Zone.Right D z) (E : IrisDual.Layer D o r) (H : p.Safe z) (F : p.Fits o)
    (w : price D o v t f ≤ Lupin.duty D o) : All e (tests i p z t f) := by
  have c := E.base.crown
  exact (((((((((((fields_ok h F c.profile).append (lines_ok h c.profile)).append (ash_ok h c.extra)).append
    (iris_ok h E.cuts)).append (square_ok h d E)).append (shapes_ok h d E.base hz)).append
    (bounds_ok h hD hz c F H.2.2)).append (planar_ok h d E.base)).append
    (curves_ok h d hD F c)).append (menu_ok h d hD hz F E w)).append (density_ok h d E.base)).append (pressure_ok h d E.base)

lemma matrices_ok (h : Reads e o r i) (d : Base.AtRow e D v) (hD : D.Legal)
    (E : IrisDual.Layer D o r) : Grams e (matrices i) := by
  have c := E.base.crown
  exact ((((core_ok h d E.base).append (irisC_ok h c)).append (resid_ok h d hD E)).append (blends_ok h d hD E.base.gram)).append (grams_ok h d E.base)

end Stem

def Excluded (z : Zone) (t : Task) (c : Cell) :=
  ∀ D : Bed, D.Legal → Zone.Right D z → ∀ (o : Leaf) (r : ℝ), IrisDual.Layer D o r →
    c.Has o → Stem.price D o 0 t true ≤ Lupin.duty D o → False

lemma solo_check {n k : ℕ} (hp : p.Safe z) (hk : (soloBook z t p).check n k = true) :
    Excluded z t p.toCell := by
  intro D hD hz o r E C w
  have F := Plot.fits hp C E.base.crown.profile
  let a := point D 0 o o r r []
  let b := Band.seen z p p a
  have hr := (Lupin.positive hD).le
  have d : Base.AtRow b D 0 := Band.row_seen p p hD hz at_point le_rfl hr
  have h : Stem.Reads b o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point F hD hz E rfl d.x
  have g : Register.Sound b (solo z t p) :=
    ⟨(Base.cut_ok d hD hz le_rfl hr t).append (Stem.tests_ok h d hD hz E hp F w),
      Base.rd_energy d hD,(Base.gram_ok d hD).append (Stem.matrices_ok h d hD E)⟩
  exact (g.valid (Band.mapped z p p a)).reject (Band.open_box z p p a) hk

end
end Linnik2.VioletLedger
end

/- YfFrame -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet

lemma Excluded.join {z : Zone} {t : Task} {a b c d e : ℕ}
    (h : Excluded z t ⟨a,b,d,e⟩) (k : Excluded z t ⟨b,c,d,e⟩) :
    Excluded z t ⟨a,c,d,e⟩ := by
  intro D hD hz o r E F w
  rcases le_total o.m (scaled b) with ht|ht
  · exact h D hD hz o r E ⟨F.lo,ht,F.vl,F.vh⟩ w
  exact k D hD hz o r E ⟨ht,F.hi,F.vl,F.vh⟩ w

def floorHigh : Zone → ℕ
  | .second => 200000
  | _ => 280000
def floorLow : Zone → ℕ
  | .second => 160000
  | _ => 240000

structure Series : Prop where
  full_exclusion : ∀ z, Excluded z .single ⟨0,716520,0,522060⟩
  high_exclusion : ∀ z, Excluded z .high ⟨0,716520,0,floorHigh z⟩
  low_exclusion : ∀ z, Excluded z .low ⟨0,716520,0,floorLow z⟩

lemma Excluded.shrink {z : Zone} {t : Task} {a b c d l u r s : ℕ}
    (H : Excluded z t ⟨a,b,c,d⟩) (ha : a ≤ l) (hb : u ≤ b) (hc : c ≤ r) (hd : s ≤ d) :
    Excluded z t ⟨l,u,r,s⟩ := by
  have up {x y : ℕ} (h : x ≤ y) : scaled x ≤ scaled y := by unfold scaled;gcongr
  intro D hD hz o q E F w
  exact H D hD hz o q E ⟨(up ha).trans F.lo,F.hi.trans (up hb),(up hc).trans F.vl,F.vh.trans (up hd)⟩ w

lemma frame {o : Leaf} (h : Aspen.Profile o.m o.V o.J) :
    Cell.Has ⟨0,716520,0,522060⟩ o := by
  have hm := h.last
  have hv := h.second
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [scaled] at hm hv ⊢
  · exact h.start
  · exact hm
  · exact h.range.1.1
  exact hv

namespace Series
theorem single (a : Series) : IrisDual.Single := by
  intro D hD o r E
  obtain ⟨z,hz⟩ := zones D
  exact le_of_not_gt fun w =>
    a.full_exclusion z D hD hz o r E (frame E.base.crown.profile) w.le

theorem eligible (a : Series) {D : Bed} {o o' : Leaf} {r s v : ℝ} {z : Zone} (hD : D.Legal)
    (hz : Zone.Right D z) (E : IrisDual.Layer D o r) (E' : IrisDual.Layer D o' s)
    (hv : 0 ≤ v) (h : v < Lupin.rate D)
    (u : Lupin.rate D-(1-Z D o 1.1)*v ≤ Lupin.duty D o)
    (w : Z D o' 1.1*v < Lupin.duty D o') :
    scaled (floorHigh z) < o.V ∧ scaled (floorLow z) < o'.V := by
  have P := E.base.crown.profile
  have Q := E'.base.crown.profile
  have F := frame P
  have G := frame Q
  constructor
  · apply lt_of_not_ge
    intro ha
    apply a.high_exclusion z D hD hz o r E ⟨F.lo,F.hi,F.vl,ha⟩
    change Z D o 1.1*Lupin.rate D ≤ _
    have hb : 0 ≤ 1-Z D o 1.1 := sub_nonneg.mpr (pick_range E.base).2
    linarith only [u,mul_le_mul_of_nonneg_left h.le hb]
  apply lt_of_not_ge
  intro ha
  exact a.low_exclusion z D hD hz o' s E' ⟨G.lo,G.hi,G.vl,ha⟩
    ((mul_nonneg (pick_range E'.base).1 hv).trans w.le)

end Series
end
end Linnik2.VioletLedger
end
