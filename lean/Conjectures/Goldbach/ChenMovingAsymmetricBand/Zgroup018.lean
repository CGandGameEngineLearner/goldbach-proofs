import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup017
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.KusminLandau

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleGrad
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ}

def run (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (z u : ℝ) :=
  ∑ j∈S,poly F a (u+move z j)

def grad (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (z u : ℝ) :=
  ∑ j∈S,(vel z j:ℂ)*poly F (slope a) (u+move z j)

theorem run_d (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (u : ℝ) {z : ℝ} (hz : 0≤z) :
    HasDerivAt (fun y => run F a S y u) (grad F a S z u) z := by
  unfold run grad
  exact HasDerivAt.fun_sum fun j _ => shifted_deriv F a u j hz

theorem grad_cont (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (u : ℝ) (hZ : 0≤Z) :
    ContinuousOn (fun z => grad F a S z u) (Set.Icc 0 Z) := by
  unfold grad
  apply continuousOn_finsetSum
  intro j _
  have hm := move_cont hZ j
  rw [Set.uIcc_of_le hZ] at hm
  exact (Complex.continuous_ofReal.comp_continuousOn (vel_cont j)).mul
    ((poly_cont _ _).comp_continuousOn (continuousOn_const.add hm))

theorem run_eq (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (z u : ℝ) :
    run F a S z u=combine F a false 0 S z u := by
  simp [run,combine,mulAt]

theorem grad_eq (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (z u δ : ℝ)
    {h : ℝ} (hh : 0<h) :
    (δ:ℂ)*grad F a S z u=combine F (damp h a) true (δ/h) S z u := by
  have hp : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [grad,combine,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mulAt,ite_true,poly_damp,Complex.ofReal_div,Complex.ofReal_mul]
  field_simp

def env (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (h δ z : ℝ) :=
  (2*(3*(2*π*normSq F a false 0 S z))+
    3*(2*π*normSq F (damp h a) true (δ/h) S z))/h

theorem sum_point {h : ℝ} {N : ℕ} (hb : band F h) (hh : 0<h) (he : h*N=2*π)
    (a : ℤ → ℂ) (S : Finset ℕ) (z δ : ℝ)
    (u : ℕ → ℝ) (hu : ∀ n∈range N,u n ∈ slot h n) :
    (∑ n∈range N, (2*‖run F a S z (u n)‖^2+δ^2*‖grad F a S z (u n)‖^2)) ≤
      env F a S h δ z := by
  simp_rw [run_eq,←amp,grad_eq F a S z _ δ hh]
  rw [sum_add_distrib,←mul_sum,env,le_div_iff₀ hh]
  linarith only [sum_poly hb hh he a false 0 S z u hu,
    sum_poly hb hh he (damp h a) true (δ/h) S z u hu]

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleTrace
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ} {h δ A P : ℝ} {N : ℕ}

theorem env_cont (hZ : 0≤Z) (F : Finset ℤ) (a : ℤ → ℂ) (S : Finset ℕ) (h δ : ℝ) :
    ContinuousOn (env F a S h δ) (Set.Icc 0 Z) := by
  rw [←Set.uIcc_of_le hZ]
  exact ((continuousOn_const.mul (continuousOn_const.mul
    (continuousOn_const.mul (norm_cont F a false 0 S hZ)))).add
      (continuousOn_const.mul (continuousOn_const.mul
        (norm_cont F (damp h a) true (δ/h) S hZ)))).div_const h

theorem env_cost (hZ : 0≤Z) (hd : 0<δ) (hh : 0<h)
    (hs : ∀ j∈S,j≤J) (hz : ∀ j∈S,Z*j≤1) (hw : ∀ j∈S,δ*j≤h)
    (hm : high F Z) (ha : Budget F A P a) (hb : band F h) :
    h*(∫ z in (0:ℝ)..Z,env F a S h δ z) ≤ 9*(2*π)*A*(S.card*amount J Z) := by
  have hv : ∀ j∈S,(δ/h)*j≤1 := fun j hj => by
    rw [div_mul_eq_mul_div,div_le_one hh];exact hw j hj
  have h₁ := norm_cost hZ (le_refl (0:ℝ)) hs hz (fun _ _ => by simp) false hm ha.l2
  have h₂ := norm_cost hZ (div_pos hd hh).le hs hz hv true hm (ha.damp_ok hb hh).l2
  have i₁ := (norm_cont F a false 0 S hZ).intervalIntegrable (μ:=volume)
  have i₂ := (norm_cont F (damp h a) true (δ/h) S hZ).intervalIntegrable (μ:=volume)
  unfold env
  rw [intervalIntegral.integral_div,mul_div_cancel₀ _ hh.ne',
    intervalIntegral.integral_add (((i₁.const_mul _).const_mul _).const_mul _)
      ((i₂.const_mul _).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ pi_pos.le,mul_le_mul_of_nonneg_left h₂ pi_pos.le]

theorem lattice (hZ : 0≤Z) (hd : 0<δ) (he' : δ*N=Z) (hh : 0<h)
    (he : h*N=2*π) (hs : ∀ j∈S,j≤J) (hz : ∀ j∈S,Z*j≤1) (hw : ∀ j∈S,δ*j≤h)
    (hm : high F Z) (ha : Budget F A P a) (hb : band F h)
    (u v : ℕ → ℕ → ℝ) (hu : ∀ i∈range N,∀ n∈range N,u i n∈slot h n)
    (hv : ∀ i∈range N,∀ n∈range N,v i n∈slot δ i) :
    h*(δ*(∑ i∈range N,∑ n∈range N,‖run F a S (v i n) (u i n)‖^2)) ≤
      9*(2*π)*A*(S.card*amount J Z) := by
  have hsi i (hi : i∈range N) := slots hd he' hi
  have ht := sum_trace (range N) hd he' v
    (fun i n t => run F a S t (u i n)) (fun i n t => grad F a S t (u i n))
    (env F a S h δ) hv
    (fun i hi n _ _ h => run_d F a S (u i n) (hsi i hi h).1)
    (fun i hi n _ => (grad_cont F a S (u i n) hZ).mono (hsi i hi))
    (env_cont hZ F a S h δ)
    (fun i hi z _ => sum_point hb hh he a S z δ (u i) (hu i hi))
  exact (mul_le_mul_of_nonneg_left ht hh.le).trans (env_cost hZ hd hh hs hz hw hm ha hb)

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleSample
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ} {h δ A P : ℝ} {N : ℕ}

theorem triple_sum (N : ℕ) (f : Index → ℝ) :
    (∑ x∈range N ×ˢ square N,f x) = ∑ y∈range N,∑ z∈range N,∑ u∈range N,f (z,u,y) := by
  rw [sum_product]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [square,sum_product,sum_comm]

def block (F : Finset ℤ) (a : ℤ → ℂ) (p : Point) (j : ℕ) :=
  poly F a (p.2.1+move p.1 j)

def price (h δ : ℝ) (N J : ℕ) (A Z : ℝ) :=
  ((N:ℝ)*(9*(2*π)*A*amount J Z))/(h*δ)

theorem sample {α : Type*} (U : Finset α) (y : α → Point)
    (hd : 0<δ) (he' : δ*N=Z) (hh : 0<h) (he : h*N=2*π)
    (hp : ∀ x∈U,InBox Z (y x)) (hJ : Z*J≤1)
    (hm : high F Z) (ha : Budget F A P a) (hb : band F h) :
    Blocks U (fun p => tile δ h (y p)) (fun p => block F a (y p)) (price h δ N J A Z) J := by
  intro V hV l r hl hr
  have hZ : 0≤Z := by rw [←he']; positivity
  have hs (j) (h : j∈Ico l r) : j≤J := (mem_Ico.mp h).2.le.trans hr
  have hz (j) (h : j∈Ico l r) : Z*j≤1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs j h)) hZ).trans hJ
  have hj (j) (hs : j∈Ico l r) : δ*j≤h := by
    calc
      _ ≤ Z*h*j := mul_le_mul_of_nonneg_right (mesh he hd he') (by positivity)
      _ = Z*j*h := by ring
      _ ≤ h := mul_le_of_le_one_left hh.le (hz j hs)
  have hu (p) (hp' : p∈V) := tile_ok hh he hd he' (hp p (hV hp'))
  rw [price,div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  apply compress V (range N ×ˢ square N) _ (Cell δ h) y
    (fun p => ‖run F a (Ico l r) p.1 p.2.1‖)
    (by positivity) (fun _ => norm_nonneg _)
    (fun i => ⟨(δ*i.1,h*i.2.1,h*i.2.2),low hd _,low hh _,low hh _⟩)
    (fun p h => (hu p h).1) (fun p h => (hu p h).2)
  intro w hw
  have h₁ (v) (hv : v∈range N) (z) (hz : z∈range N) (u) (hu : u∈range N) :=
    hw (z,u,v) (mem_product.mpr ⟨hz,mem_product.mpr ⟨hu,hv⟩⟩)
  have ht := sum_le_sum (s:=range N) fun v hv =>
    lattice hZ hd he' hh he hs hz hj hm ha hb
      (fun z u => (w (z,u,v)).2.1) (fun z u => (w (z,u,v)).1)
      (fun z h u g => (h₁ v hv z h u g).2.1) (fun z h u g => (h₁ v hv z h u g).1)
  rw [←mul_sum,←mul_sum,sum_const,nsmul_eq_mul,card_range,Nat.card_Ico,Nat.cast_sub hl] at ht
  rw [triple_sum]
  linarith only [ht]

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleSlide
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
open Dot

def loc (X : ℝ) (r : Ranges) (p : Dot) : Point :=
  ((p.chart X 0).z,log (p.chart X 0).x,log (p.n/r.n₀:ℝ))

def pixel (h δ X : ℝ) (r : Ranges) (p : Dot) := tile δ h (loc X r p)

def wt (w : ℕ → ℕ → ℕ → ℂ) (p : Dot) := w p.n p.r p.s

def val (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (p : Dot) := test F a X (p.m*p.n)

def sumOn (U : Finset Dot) (H : ℕ) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : ℕ → ℕ → ℕ → ℂ) :=
  ∑ p∈mainRange U H,wt w p*val F a X p

variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ}

theorem envelope {J : ℕ} (hx : 0<X) (hr : ∀ p∈U,r.InRow 0 p) (_ht : H≤r.m₁)
    (hs : Slide U J H r.m₁) (hw : ∀ p∈U,‖wt w p‖≤1)
    (F : Finset ℤ) (a : ℤ → ℂ) :
    J*‖sumOn U H F a X w‖ ≤ window U (fun p => block F a (loc X r p))
      (cutoff J H) (cutoff J r.m₁) := by
  have heq := hs.expand (fun p hu => (hr p hu).toValid)
    (val F a X) (wt w) (fun _ _ _ _ => rfl)
  have ho := congrArg (fun z : ℂ => ‖z‖) heq
  rw [norm_mul,Complex.norm_natCast] at ho
  rw [sumOn,ho]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun p hu => ?_))
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hw p hu)).trans_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  apply sum_congr rfl
  intro j _
  simp only [val,test,block,loc,chart]
  rw [shifted_log hx (hr p hu).m (hr p hu).n]
  rfl

def totalPrice (h δ : ℝ) (N s : ℕ) (A Z : ℝ) :=
  (price h δ N (2^s) A Z*2^s)*(((s:ℝ)+1)^2*4)

theorem high_sum {s Y : ℕ} (hx : 0<X) (hr : ∀ p∈U,r.InRow 0 p) (ht : H≤r.m₁)
    (hs : Slide U (2^s) H r.m₁) (hw : ∀ p∈U,‖wt w p‖≤1)
    (hd : 0<δ) (he' : δ*N=Z) (hh : 0<h) (he : h*N=2*π)
    (hp : ∀ p∈U,InBox Z (loc X r p)) (hJ : Z*((2^s:ℕ):ℝ)≤1)
    (hm : high F Z) (ha : Budget F A P a) (hb : band F h)
    (hen : (pairs U (pixel h δ X r)).card≤Y) :
    ((2:ℝ)^s*‖sumOn U H F a X w‖)^2 ≤ (Y:ℝ)*totalPrice h δ N s A Z := by
  have hZ : 0≤Z := by rw [←he'];positivity
  have ht' : 0≤price h δ N (2^s) A Z := by
    unfold price
    have := amount_nn (2^s) hZ
    have := (show 0≤ mass F a by unfold mass; positivity).trans ha.l2
    positivity
  have hwin := window_bound ht' (sample U _ hd he' hh he hp hJ hm ha hb)
    (cutoff (2^s) H) (cutoff (2^s) r.m₁) (fun p _ => cutoff_mono ht _ p)
    (fun p _ => cutoff_le ..)
  have heq := envelope hx hr ht hs hw F a
  push_cast at heq
  rw [mul_assoc,mul_assoc] at hwin
  exact (pow_le_pow_left₀ (by positivity) heq 2).trans
    (hwin.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hen)
      (show 0≤totalPrice h δ N s A Z by unfold totalPrice;positivity)))

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleFit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
structure Geo (r : Ranges) (X Z A : ℝ) : Prop where
  unit : Bal.Unit r
  xp : 0<X
  zp : 0<Z
  np : 0<r.n₀
  amp : 1≤A
  lower : X≤((r.m₀*r.n₀:ℕ):ℝ)
  log : Real.log (r.y/X)<2*π
  high : (r.y:ℝ) ≤ A*X
  zlow : Z*r.m₁ ≤ A*(r.lo:ℝ)
  zhigh : (r.hi:ℝ) ≤ Z*r.m₀

variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ}

theorem Geo.z (g : Geo r X Z A) (hp : r.InRow 0 p) :
    0<(p.chart X 0).z ∧ (p.chart X 0).z<Z ∧ Z≤A*(p.chart X 0).z := by
  have hm := hp.m
  have hs := Dot.step_pos hp.toValid
  have ha := zero_lt_one.trans_le g.amp
  simp only [Dot.chart]
  refine ⟨by positivity,?_,?_⟩
  · exact (div_lt_iff₀ (by positivity)).mpr
      (((Nat.cast_le.mpr hp.rstep).trans g.zhigh).trans_lt
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (mem_Ioc.mp hp.mIn).1) g.zp))
  · rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hp.mIn).2) g.zp.le).trans
      (g.zlow.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp.lstep) ha.le))

theorem Geo.x (g : Geo r X Z A) (hp : r.InRow 0 p) :
    1≤(p.chart X 0).x ∧ (p.chart X 0).x≤r.y/X ∧ (p.chart X 0).x≤A := by
  have ht : (p.m:ℝ)*p.n≤r.y := by exact_mod_cast hp.base
  exact ⟨(one_le_div g.xp).mpr (g.lower.trans (by exact_mod_cast hp.small)),
    div_le_div_of_nonneg_right ht g.xp.le,(div_le_iff₀ g.xp).mpr (ht.trans g.high)⟩

theorem Geo.inside (g : Geo r X Z A) (hp : r.InRow 0 p) :
    InBox Z (loc X r p) := by
  obtain ⟨a,b,_⟩ := g.z hp
  obtain ⟨l,t,_⟩ := g.x hp
  have hn := hp.n
  have ho := g.np
  have h₁ : (1:ℝ)≤p.n/r.n₀ := (one_le_div (by positivity)).mpr
    (Nat.cast_le.mpr (mem_Icc.mp hp.nIn).1)
  have h₂ : (p.n:ℝ)/r.n₀≤(p.chart X 0).x := by
    apply (div_le_div_iff₀ (by positivity) g.xp).mpr
    have h₀ : X≤(p.m:ℝ)*r.n₀ := g.lower.trans (by
      exact_mod_cast Nat.mul_le_mul_right r.n₀ (mem_Ioc.mp hp.mIn).1.le)
    exact (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg p.n)).trans_eq (by ring)
  have ht := (log_le_log (zero_lt_one.trans_le l) t).trans_lt g.log
  exact ⟨⟨a.le,b⟩,⟨log_nonneg l,ht⟩,log_nonneg h₁,
    (log_le_log (zero_lt_one.trans_le h₁) h₂).trans_lt ht⟩

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleNear
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ}

def tolerance (A h : ℝ) := 5*A*h

structure Close (B : ℝ) (p q : Dot) : Prop where
  n : |log q.n-log p.n|≤B
  r : |log q.r-log p.r|≤B
  c : |log q.c-log p.c|≤B
  m : |log q.m-log p.m|≤B

theorem Geo.near {i : Index} (g : Geo r X Z A) (hp : r.InRow 0 p) (hq : r.InRow 0 q)
    (hh : 0<h) (hd : δ≤Z*h)
    (hi : Cell δ h i (loc X r p)) (hj : Cell δ h i (loc X r q)) :
    Close (tolerance A h) p q := by
  obtain ⟨hz,hx,hn⟩ := cell_dist hj hi
  simp only [loc] at hz hx hn
  have lo {w} (hw : Z≤A*w) : 1≤A/Z*w := by rw [div_mul_eq_mul_div,one_le_div g.zp];exact hw
  have hw := log_diff (g.z hq).1 (g.z hp).1 (lo (g.z hq).2.2) (lo (g.z hp).2.2)
    (hz.trans hd)
  rw [←mul_assoc,div_mul_cancel₀ _ g.zp.ne',Bal.flat_z hq.toValid (g.unit.flat hq),
    Bal.flat_z hp.toValid (g.unit.flat hp)] at hw
  have pq := (g.x hq).1
  have pp := (g.x hp).1
  have ht := diff_log (zero_lt_one.trans_le pq) (zero_lt_one.trans_le pp)
    (g.x hq).2.2 (g.x hp).2.2 hx
  have h₀ := g.xp
  have hc : 0≤2/X := by positivity
  have hg := log_diff (B:=1) (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le pq) hc)
    (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le pp) hc) (by linarith only [pq,hc])
    (by linarith only [pp,hc]) (show |((q.chart X 0).x+2/X)-((p.chart X 0).x+2/X)|≤A*h by
      rwa [add_sub_add_right_eq_sub])
  rw [hq.toValid.logC h₀,hp.toValid.logC h₀,(g.unit.flat hq).1,(g.unit.flat hp).1,
    Nat.cast_one,log_one] at hg
  rw [hq.toValid.logX h₀,hp.toValid.logX h₀] at hx
  have hh₀ := g.np
  have hp₀ := hp.n
  have hq₀ := hq.n
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)] at hn
  have ha := le_mul_of_one_le_left hh.le g.amp
  simp only [abs_le] at hw hg hn hx
  refine ⟨?_,?_,?_,?_⟩ <;> rw [tolerance,abs_le] <;> constructor <;>
    linarith only [hw,hg,hn,hx,ha,hh]

theorem Geo.close (g : Geo r X Z A) (hp : r.InRow 0 p) (hq : r.InRow 0 q)
    (hh : 0<h) (he : h*N=2*π) (hd : 0<δ) (he' : δ*N=Z)
    (ht : pixel h δ X r p=pixel h δ X r q) :
    Close (tolerance A h) p q := by
  have hi := (tile_ok hh he hd he' (g.inside hp)).2
  unfold pixel at ht
  rw [ht] at hi
  exact g.near hp hq hh (mesh he hd he') hi (tile_ok hh he hd he' (g.inside hq)).2

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleWidth
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
def mat (p : Dot) : Mat := ⟨p.r,p.n,p.m,p.c⟩
def size (r : Ranges) := r.r₁*r.length + r.n₁*r.m₁
def lab (r : Ranges) (B : ℝ) := Bal.width (size r) B
def det (r : Ranges) (B : ℝ) := Bal.width (size r) (B*B)
def divs (r : Ranges) (B : ℝ) :=
  tau (max (Mat.costArg (lab r B) (det r B) 2)
    (Mat.singularArg 2 (Bal.top r B) (Bal.bot r B)))
def cost (r : Ranges) (B : ℝ) :=
  Mat.offCost 2 (lab r B) (det r B) (divs r B) r.r₁ (Bal.top r B) (Bal.bot r B)

variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ} {B : ℝ}

theorem Geo.determinant (g : Geo r X Z A) (hp : r.InRow 0 p) : (mat p).det=2 := by
  have he := Bal.determinant hp.toValid (g.unit.flat hp)
  simp only [mat,Bal.mat,Mat.det] at he ⊢
  linarith

theorem Geo.inj (g : Geo r X Z A) (hp : r.InRow 0 p) (hq : r.InRow 0 q)
    (he : mat p=mat q) : p=q := by
  apply Bal.mat_inj (g.unit.flat hp) (g.unit.flat hq)
  simp only [mat,Bal.mat,Mat.mk.injEq] at he ⊢
  exact ⟨he.2.1,he.1,he.2.2.2,he.2.2.1⟩

theorem Close.rows (hc : Close B p q) (hp : r.InRow 0 p) (hq : r.InRow 0 q) :
    Mat.rows (Bal.top r B) (Bal.bot r B) (Mat.delta (mat p,mat q)) := by
  have hb : Bal.Bounds r B p q :=
    ⟨Bal.discrete hq.n hp.n (mem_Icc.mp hq.nIn).2 (mem_Icc.mp hp.nIn).2 hc.n (Bal.up_width ..),
     Bal.discrete hq.r hp.r (mem_Icc.mp hq.rIn).2 (mem_Icc.mp hp.rIn).2 hc.r (Bal.up_width ..),
     Bal.discrete hq.toValid.pc hp.toValid.pc (Bal.cbound hq) (Bal.cbound hp) hc.c (Bal.up_width ..),
     Bal.discrete hq.m hp.m (mem_Ioc.mp hq.mIn).2 (mem_Ioc.mp hp.mIn).2 hc.m (Bal.up_width ..)⟩
  obtain ⟨a,b,c,d⟩ := hb.rows
  exact ⟨b,a,d,c⟩

theorem Close.real (hc : Close B p q) (hp : r.InRow 0 p) (hq : r.InRow 0 q) :
    |(q.r:ℝ)-p.r|≤r.r₁*B ∧ |(q.n:ℝ)-p.n|≤r.n₁*B ∧
    |(q.m:ℝ)-p.m|≤r.m₁*B ∧ |(q.c:ℝ)-p.c|≤r.length*B :=
  ⟨diff_log (Nat.cast_pos.mpr hq.r) (Nat.cast_pos.mpr hp.r)
    (Nat.cast_le.mpr (mem_Icc.mp hq.rIn).2) (Nat.cast_le.mpr (mem_Icc.mp hp.rIn).2) hc.r,
   diff_log (Nat.cast_pos.mpr hq.n) (Nat.cast_pos.mpr hp.n)
    (Nat.cast_le.mpr (mem_Icc.mp hq.nIn).2) (Nat.cast_le.mpr (mem_Icc.mp hp.nIn).2) hc.n,
   diff_log (Nat.cast_pos.mpr hq.m) (Nat.cast_pos.mpr hp.m)
    (Nat.cast_le.mpr (mem_Ioc.mp hq.mIn).2) (Nat.cast_le.mpr (mem_Ioc.mp hp.mIn).2) hc.m,
   diff_log (Nat.cast_pos.mpr hq.toValid.pc) (Nat.cast_pos.mpr hp.toValid.pc)
    (Nat.cast_le.mpr (Bal.cbound hq)) (Nat.cast_le.mpr (Bal.cbound hp)) hc.c⟩

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleDelta
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ} {B : ℝ}

theorem Close.det_bound (hc : Close B p q) (hp : r.InRow 0 p) (hq : r.InRow 0 q) :
    |(Mat.delta (mat p,mat q)).det|≤(det r B:ℤ) := by
  obtain ⟨u,v,t,g⟩ := hc.real hp hq
  apply (Int.cast_le (R:=ℝ)).mp
  simp only [Mat.det,Mat.delta,mat,Mat.diff,det]
  push_cast
  apply le_trans _ (Bal.up_width ..)
  rw [size]
  push_cast
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul u g (abs_nonneg _) ((abs_nonneg _).trans u))
    (mul_le_mul v t (abs_nonneg _) ((abs_nonneg _).trans v))).trans_eq (by ring)

theorem Close.lab_bound (hc : Close B p q) (hp : r.InRow 0 p) (hq : r.InRow 0 q) :
    |(Mat.label (mat p,mat q)).a|≤(lab r B:ℤ) := by
  obtain ⟨u,v,_,_⟩ := hc.real hp hq
  apply (Int.cast_le (R:=ℝ)).mp
  simp only [Mat.label,Mat.rel,Mat.diff,Mat.adj,Mat.mul,mat,lab]
  push_cast
  apply le_trans _ (Bal.up_width ..)
  rw [size]
  push_cast
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.c),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.m)]
  exact (add_le_add (mul_le_mul u (Nat.cast_le.mpr (Bal.cbound hp))
    (by positivity) ((abs_nonneg _).trans u))
    (mul_le_mul v (Nat.cast_le.mpr (mem_Ioc.mp hp.mIn).2)
      (by positivity) ((abs_nonneg _).trans v))).trans_eq (by ring)

structure Thin (r : Ranges) (B : ℝ) : Prop where
  upper : Bal.top r B ≤ r.r₁
  low : 2*max (Bal.top r B) (Bal.bot r B)<r.r₀
  small : r.r₀*r.r₁ ≤ r.m₀*r.n₀

theorem Thin.away (h : Thin r B) (hp : r.InRow 0 p) (hs : Bal.Flat p) :
    Mat.away 2 (Bal.top r B) (Bal.bot r B) (mat p) := by
  have he := hp.toValid.ec
  rw [hs.1,mul_one,mul_comm] at he
  have hc : r.r₀≤p.c := by
    apply Nat.le_of_mul_le_mul_right _ hp.r
    rw [he]
    exact ((Nat.mul_le_mul_left _ (mem_Icc.mp hp.rIn).2).trans
      (h.small.trans hp.small)).trans (Nat.le_add_right _ _)
  simp only [Mat.away,mat,abs_of_nonneg (by norm_num : (0:ℤ)≤2),
    abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h.low.trans_le (le_min (mem_Icc.mp hp.rIn).1 hc)

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleEnergy
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ}

theorem energy {V : Finset Dot} {N : ℕ} (hv : ∀ p∈V,r.InRow 0 p)
    (g : Geo r X Z A) (hh : 0<h) (he : h*N=2*π) (hd : 0<δ) (he' : δ*N=Z)
    (ht : Thin r (tolerance A h)) :
    (pairs V (pixel h δ X r)).card≤V.card+cost r (tolerance A h) := by
  let W := pairs V (pixel h δ X r)
  let f : Dot × Dot → Mat × Mat := fun p => (mat p.1,mat p.2)
  have hi : Set.InjOn mat (↑V : Set Dot) :=
    fun p h q hq he => g.inj (hv _ h) (hv _ hq) he
  have hj : Set.InjOn f (↑W : Set (Dot × Dot)) := by
    intro p h q g he
    exact Prod.ext (hi (mem_pairs.mp h).1 (mem_pairs.mp g).1 (congrArg Prod.fst he))
      (hi (mem_pairs.mp h).2.1 (mem_pairs.mp g).2.1 (congrArg Prod.snd he))
  change W.card≤_
  rw [←card_image_of_injOn hj,←card_image_of_injOn hi]
  have b (p) (hw : p∈W) : Close (tolerance A h) p.1 p.2 := by
    obtain ⟨l,t,e⟩ := mem_pairs.mp hw
    exact g.close (hv _ l) (hv _ t) hh he hd he' e
  refine Mat.box_energy (by norm_num) ht.upper (tau_bound _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    obtain ⟨l,t,_⟩ := mem_pairs.mp h
    exact mem_product.mpr ⟨mem_image_of_mem _ l,mem_image_of_mem _ t⟩
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact g.determinant (hv _ h)
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    simpa [mat] using (mem_Icc.mp (hv _ h).rIn).2
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact ht.away (hv _ h) (g.unit.flat (hv _ h))
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).rows (hv _ (mem_pairs.mp h).1) (hv _ (mem_pairs.mp h).2.1)
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).lab_bound (hv _ (mem_pairs.mp h).1) (hv _ (mem_pairs.mp h).2.1)
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).det_bound (hv _ (mem_pairs.mp h).1) (hv _ (mem_pairs.mp h).2.1)

def volume (r : Ranges) (A h : ℝ) :=
  r.y*tau (r.y+2)^4 + cost r (tolerance A h)

theorem high_estimate {M L E : ℝ} (g : Geo r X r.span A)
    (hr : ∀ p∈U,r.InRow 0 p) (ht : H≤r.m₁)
    (ho : ∀ p∈U,p.r.Coprime 2)
    (hs : Dot.Slide U (2^r.depth) H r.m₁) (hw : ∀ p∈U,‖wt w p‖≤1)
    (hn : 0<N) (hh : 0<h) (he : h*N=2*π) (hp : 0<r.hi) (hm : r.hi≤r.m₀)
    (hf : high F r.span) (ha : Budget F M L a) (hb : band F h)
    (hthin : Thin r (tolerance A h)) (hE : 0≤E)
    (hc : (volume r A h:ℝ)*totalPrice h (r.span/N) N r.depth M r.span ≤
      ((2:ℝ)^r.depth*E)^2) :
    ‖sumOn U H F a X w‖≤E := by
  have hz := g.zp
  have hd := div_pos hz (Nat.cast_pos.mpr hn)
  have hd' := div_mul_cancel₀ r.span (by positivity : (N:ℝ)≠0)
  have hen := (energy hr g hh he hd hd' hthin).trans
    (Nat.add_le_add (Ranges.count hr ho (tau_bound _)) le_rfl)
  have h := high_sum g.xp hr ht hs hw hd hd' hh he
    (fun p hu => g.inside (hr p hu)) (Ranges.span_le hp hm) hf ha hb hen
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^r.depth by positivity)
  exact le_of_sq_le_sq (h.trans hc) (by positivity)

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleStep
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {x z : ℝ} {m : ℤ} {i j l r J : ℕ}

def changeLog (z : ℝ) (j : ℕ) := move z (j+1)-move z j

theorem change_eq (hz : 0<z) (j : ℕ) :
    changeLog z j = log (1+z/(1+z*j)) := by
  rw [changeLog,move,move,←log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

theorem change_anti (hz : 0<z) (hij : i≤j) : changeLog z j≤changeLog z i := by
  rw [change_eq hz,change_eq hz]
  exact log_le_log (by positivity) (add_le_add le_rfl
    (div_le_div_of_nonneg_left hz.le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hz.le))))

theorem change_lo (hz : 0<z) (hj : z*(j+1:ℕ)≤1) : z/2≤changeLog z j := by
  rw [change_eq hz]
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
  rw [show 1-(1+z/(1+z*j))⁻¹=z/(1+z*(j+1:ℕ)) by push_cast;field_simp;ring]
  exact div_le_div_of_nonneg_left hz.le (by positivity) (by linarith)

theorem change_hi (hz : 0<z) (j : ℕ) : changeLog z j≤z := by
  rw [change_eq hz]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [add_sub_cancel_left]
  exact div_le_self hz.le (le_add_of_nonneg_right (by positivity))

def phase (x z : ℝ) (m : ℤ) (j : ℕ) := (m:ℝ)*(x+move z j)/(2*π)

theorem diff_eq (x z : ℝ) (m : ℤ) (j : ℕ) :
    phase x z m (j+1)-phase x z m j = (m:ℝ)*changeLog z j/(2*π) := by
  unfold phase changeLog
  ring

theorem wave_neg (m : ℤ) (x : ℝ) : wave (-m) x=conj (wave m x) := by
  simp only [wave,Int.cast_neg,←Complex.exp_conj,map_mul,map_intCast,Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  ring

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleLandau
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {x z : ℝ} {m : ℤ} {i j l r J : ℕ}

open CircleMethod

theorem std_wave (x z : ℝ) (m : ℤ) (j : ℕ) :
    stdExp (phase x z m j)=wave m (x+move z j) := by
  rw [stdExp_def,phase,wave]
  congr 1
  push_cast
  have hp : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem pos_sum (x : ℝ) (hz : 0<z) (hm : 0<(m:ℝ)) (h : (m:ℝ)*z≤1)
    (hr : z*r≤1) (l : ℕ) :
    ‖∑ j∈Ico l r,wave m (x+move z j)‖≤1+1/((m:ℝ)*z/(4*π)) := by
  let f := fun j : ℕ => phase x z m (j-1)
  have he : (∑ j∈Ico l r,wave m (x+move z j))=∑ j∈Ioc l r,stdExp (f j) := by
    refine sum_bij' (fun j _ => j+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Ico] at hj; rw [mem_Ioc];omega
    · intro j hj; rw [mem_Ioc] at hj; rw [mem_Ico];omega
    · exact fun j _ => by omega
    · intro j hj;rw [mem_Ioc] at hj;omega
    · intro j hj;rw [show f (j+1)=phase x z m j from rfl,std_wave]
  have hd (j) (hj : j∈Ico (l+1) r) :
      f (j+1)-f j = (m:ℝ)*changeLog z (j-1)/(2*π) := by
    rw [mem_Ico] at hj
    unfold f
    conv_lhs => lhs;arg 4;rw [show j+1-1=(j-1)+1 by omega]
    exact diff_eq ..
  rw [he]
  have ht : (m:ℝ)*z/(4*π)≤1/2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [h,pi_gt_three])
  apply norm_sum_Ioc_stdExp_le_kusminLandau (k:=0) (by positivity) ht
  · intro j hj
    rw [hd j hj,Int.cast_zero,zero_add,zero_add]
    have hl : z*(j-1+1:ℕ)≤1 := (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by rw [mem_Ico] at hj; omega : j-1+1≤r)) hz.le).trans hr
    constructor
    · rw [show (m:ℝ)*z/(4*π)=(m:ℝ)*(z/2)/(2*π) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (change_lo hz hl) hm.le)
        (by positivity)
    · apply le_trans _ (show (1:ℝ)/2≤1-(m:ℝ)*z/(4*π) by linarith only [ht])
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (change_hi hz _) hm.le).trans
        (by linarith only [h,pi_gt_three])
  · right
    intro i hi j hj hij
    rw [hd i hi,hd j hj]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (change_anti hz (Nat.sub_le_sub_right hij _)) hm.le) (by positivity)

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanDifference
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

def diff (f : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [],x => f x
  | h::u,x => diff f u x - diff f u (x+h)

def Positive (u : List ℕ) := ∀ h∈u,0<h

theorem deriv (f g : ℝ → ℝ) (hd : ∀ y,0<y → HasDerivAt f (g y) y)
    (u : List ℕ) {x : ℝ} (hx : 0<x) : HasDerivAt (diff f u) (diff g u x) x := by
  induction u generalizing x with
  | nil => exact hd _ hx
  | cons h u ih =>
    exact (ih hx).sub ((ih (show 0<x+h by positivity)).comp_add_const x h)

def recip (p : ℕ) (x : ℝ) := (p.factorial:ℝ)/(x^(p+1))

theorem recip_deriv (p : ℕ) (y : ℝ) (hy : 0<y) :
    HasDerivAt (recip p) (-recip (p+1) y) y := by
  have hd := (hasDerivAt_id' y).pow (p+1)
  have hi := hd.fun_inv (by dsimp;positivity)
  have h := hi.const_mul (p.factorial:ℝ)
  convert h using 1
  · ext x; simp [recip,div_eq_mul_inv]
  · simp only [recip,Pi.pow_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    rw [pow_succ y (p+1),pow_succ y p]
    field_simp

theorem diff_neg (f : ℝ → ℝ) (u : List ℕ) (x : ℝ) :
    diff (fun t => -f t) u x = -diff f u x := by
  induction u generalizing x with
  | nil => rfl
  | cons h u ih => rw [diff,diff,ih,ih];ring

theorem gap_eq (f g : ℝ → ℝ) (hd : ∀ y,0<y → HasDerivAt f (g y) y)
    {x h : ℝ} (hx : 0<x) (hh : 0<h) :
    ∃ c∈Set.Ioo x (x+h),f (x+h)-f x=g c*h := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g (show x<x+h by linarith)
    (fun y hy => (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hx.trans hy.1))
  rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
  exact ⟨c,hc,he.symm⟩

theorem recip_value {u : List ℕ} (hu : Positive u) (p : ℕ) {x : ℝ} (hx : 0<x) :
    ∃ y∈Set.Icc x (x+u.sum),diff (recip p) u x=u.prod*recip (p+u.length) y := by
  induction u generalizing p x with
  | nil => exact ⟨x,by simp,by simp [diff]⟩
  | cons h u ih =>
    have hh : 0<(h:ℝ) := Nat.cast_pos.mpr (hu _ (by simp))
    obtain ⟨c,hc,he⟩ := gap_eq _ _ (fun z hz =>
      deriv _ _ (recip_deriv p) u hz) hx hh
    obtain ⟨y,hy,hy'⟩ := ih (fun j hj => hu j (List.mem_cons_of_mem _ hj))
      (p+1) (hx.trans hc.1)
    refine ⟨y,?_,?_⟩
    · rw [List.sum_cons,Nat.cast_add]
      exact ⟨(hc.1.le.trans hy.1),by linarith [hy.2,hc.2]⟩
    rw [diff_neg,hy'] at he
    rw [diff,List.prod_cons,Nat.cast_mul,List.length_cons,
      show p+(u.length+1) = p+1+u.length by omega]
    linarith

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanSlope
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

def inc (u : List ℕ) (x : ℝ) := diff log u (x+1) - diff log u x

theorem slope {u : List ℕ} (hu : Positive u) {x : ℝ} (hx : 0<x) :
    ∃ y∈Set.Icc x (x+1+u.sum),inc u x = u.prod*recip u.length y := by
  have h (y : ℝ) (hy : 0<y) : HasDerivAt log (recip 0 y) y := by
    simpa [recip] using Real.hasDerivAt_log hy.ne'
  obtain ⟨c,hc,he⟩ := gap_eq _ _ (fun y hy => deriv _ _ h u hy) hx one_pos
  obtain ⟨y,hy,hf⟩ := recip_value hu 0 (hx.trans hc.1)
  rw [zero_add] at hf
  refine ⟨y,⟨hc.1.le.trans hy.1,hy.2.trans (by linarith [hc.2])⟩,?_⟩
  exact he.trans ((mul_one _).trans hf)

theorem inc_nn {u : List ℕ} (hu : Positive u) {x : ℝ} (hx : 0<x) : 0≤ inc u x := by
  obtain ⟨y,hy,he⟩ := slope hu hx
  have : 0<y := hx.trans_le hy.1
  rw [he,recip]
  positivity

theorem inc_anti {u : List ℕ} (hu : Positive u) {x : ℝ} (hx : 0<x)
    {a b : ℕ} (h : a≤b) : inc u (x+b) ≤ inc u (x+a) := by
  rcases eq_or_lt_of_le h with h|h
  · rw [h]
  have hp : Positive ((b-a)::u) := by
    intro j hj
    rcases List.mem_cons.mp hj with ht|ht
    · rw [ht];omega
    · exact hu j ht
  have he := inc_nn hp (show 0<x+a by positivity)
  simp only [inc,diff,Nat.cast_sub h.le,show x+(a:ℝ)+1+(b-a)=x+b+1 by ring,
    show x+(a:ℝ)+(b-a)=x+b by ring] at he
  unfold inc
  linarith

def rateAt (t : ℝ) (k : ℕ) (P x : ℝ) := t * (P*recip k x)

theorem inc_bounds {u : List ℕ} (hu : Positive u) {t x R S A B : ℝ}
    (ht : 0<t) (hx : 0<x) (hr : 0<R) (hx' : R≤x)
    (hy : x+1+u.sum≤S) (ha : A≤u.prod) (hb : (u.prod:ℝ)≤B) :
    rateAt t u.length A S ≤ t*inc u x ∧ t*inc u x ≤ rateAt t u.length B R := by
  obtain ⟨y,h,he⟩ := slope hu hx
  have h₁ := hx'.trans h.1
  have h₂ := h.2.trans hy
  have hp := hr.trans_le h₁
  have hs := hp.trans_le h₂
  have hu' := (Nat.cast_nonneg (α:=ℝ) u.prod).trans hb
  rw [he]
  unfold rateAt recip
  constructor <;> gcongr

end Van

end ChenMoving.Mellin
end
end
