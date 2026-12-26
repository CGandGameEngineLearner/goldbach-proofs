import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup015

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ShiftRegime
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}
variable {ξ : ℝ}

structure Shifted (s : Scale ι) (r : ι → Ranges) (H N : ι → ℕ)
    (h A P : ι → ℝ) (b d u ξ : ℝ) : Prop where
  m₀ : Count s (fun i => (r i).m₀) (1-b)
  m₁ : Count s (fun i => (r i).m₁) (1-b)
  n₀ : Count s (fun i => (r i).n₀) b
  n₁ : Count s (fun i => (r i).n₁) b
  r₀ : Count s (fun i => (r i).r₀) (b-ξ)
  r₁ : Count s (fun i => (r i).r₁) (b-ξ)
  s₀ : Count s (fun i => (r i).s₀) (d-b+ξ)
  s₁ : Count s (fun i => (r i).s₁) (d-b+ξ)
  loc : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i)
  mesh : ∀ᶠ i in s.l,h i*N i=2*π
  inverse : Rate s h (-(1/3))
  gridN : Count s N (1/3)
  l2 : Rate s A 0
  peak : Rate s P (-u)

def Ranges.stepK (r : Ranges) := ⌈(r.n₁:ℝ)/r.r₀+1⌉₊

theorem Ranges.stepK_ok (r : Ranges) : r.n₁≤r.stepK*r.r₀ := by
  have hr := r.rpos
  have hn : (r.n₁:ℝ)≤(r.stepK:ℝ)*r.r₀ := (div_le_iff₀ (by positivity)).mp (ceil_large _)
  exact_mod_cast hn

theorem Shifted.shifts (hr : Shifted s r H N h A P b d u ξ) (hx : 0<ξ) :
    Count s (fun i => (r i).stepK) ξ :=
  ((hr.n₁.rate.div hr.r₀.rate).adjust (show b-(b-ξ)=ξ by ring)).integer hx.le

theorem Rate.near {a : ℝ} {ε : ℝ} (hf : Rate s A a) (he : 0<ε) :
    ∀ᶠ i in s.l,Near (s.X i) ε (A i) a := by
  filter_upwards [hf.pos,hf.lim.eventually (Metric.ball_mem_nhds a he)] with i hi hj
  exact ⟨hi,(Real.dist_eq .. ▸ (Metric.mem_ball.mp hj) : |log (A i)/log (s.X i)-a|<ε).le⟩

theorem Shifted.y (hr : Shifted s r H N h A P b d u ξ) :
    Count s (fun i => (r i).y) 1 :=
  (hr.m₁.mul hr.n₁).adjust (by ring)

def caseAt (d : Ranges) (X : ℝ) (H N : ℕ) (h A P E : ℝ) : TestCase :=
  ⟨d,X,H,N,d.stepK,h,A,P,E⟩

theorem Shifted.test {ε : ℝ} (hr : Shifted s r H N h A P b d u ξ)
    (hξ : 0<ξ) (hε : ξ<ε) (he : Rate s E (1-e)) :
    ∀ᶠ i in s.l, Tests (caseAt (r i) (s.X i) (H i) (N i) (h i) (A i) (P i) (E i))
      ε b d u e := by
  have ht := sub_pos.mpr hε
  have hp := hξ.trans hε
  have hl : |b-ξ-b|+(ε-ξ)≤ ε := by rw [show b-ξ-b= -ξ by ring,abs_neg,abs_of_pos hξ];linarith
  have hu : |d-b+ξ-(d-b)|+(ε-ξ)≤ε := by
    rw [show d-b+ξ-(d-b)=ξ by ring,abs_of_pos hξ];linarith
  filter_upwards [hr.m₀.rate.near hp,hr.m₁.rate.near hp,hr.n₀.rate.near hp,hr.n₁.rate.near hp,
    hr.r₀.rate.near ht,hr.r₁.rate.near ht,hr.s₀.rate.near ht,hr.s₁.rate.near ht,
    hr.loc,hr.mesh,hr.inverse.near hp,hr.gridN.rate.near hp,(hr.shifts hξ).rate.near ht,
    hr.l2.near hp,hr.peak.near hp,he.near hp] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
      h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
  exact ⟨h₁,h₂,h₃,h₄,h₅.of_dist hl,h₆.of_dist hl,h₇.of_dist hu,h₈.of_dist hu,
    h₉,h₁₀,h₁₁,h₁₂,h₁₃.of_dist (b:=0) (by rw [sub_zero,abs_of_pos hξ];linarith),
    h₁₄,h₁₅,h₁₆⟩

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ShiftSaving
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}
variable {ξ : ℝ}

def Ranges.diag (r : Ranges) (A E : ℝ) :=
  (tau (r.y+2):ℝ)^4*(3*((10*r.y:ℕ):ℝ)*A)+2*(r.stepK*E)

def Ranges.support (r : Ranges) := r.m₁*(r.r₁+1)

theorem Ranges.size_le (r : Ranges) (H : ℕ) : (r.outer H).card ≤ r.support := by
  simp only [outer,card_product,Nat.card_Ioc,Nat.card_Icc,support]
  exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)

namespace Shifted

theorem diagonal (hr : Shifted s r H N h A P b d u ξ) (hξ : 0<ξ) (hx : ξ<e)
    (he : Rate s E (1-e)) :
    Rate s (fun i => (r i).diag (A i) (E i)) 1 := by
  have hd := (hr.y.add (s.c 2)).tau_rate
  have hc := (((s.c 10).mul hr.y).rate.smul (show (0:ℝ)<3 by norm_num)).mul hr.l2
  have hs := ((hr.shifts hξ).rate.mul he).smul (show (0:ℝ)<2 by norm_num)
  refine (((hd.rate.pow 4).mul hc).add hs).adjust ?_
  push_cast
  rw [max_eq_left (by linarith)]
  ring

theorem support (hr : Shifted s r H N h A P b d u ξ) (hξ : ξ<b) :
    Count s (fun i => (r i).support) (1-ξ) :=
  (hr.m₁.mul (hr.r₁.inc (sub_nonneg.mpr hξ.le))).adjust (by ring)

theorem saving (hr : Shifted s r H N h A P b d u ξ) (hξ : 0<ξ) (hl : ξ<b)
    (hx : ξ<e) (he : Rate s E (1-e)) :
    ∀ᶠ i in s.l, (((r i).outer (H i)).card:ℝ)*(r i).diag (A i) (E i) ≤
      (s.X i ^ (1-ξ/4))^2 := by
  have hd := hr.diagonal hξ hx he
  have hs := (hr.support hl).rate.mul hd
  have hh := (s.rpower (1-ξ/4)).pow 2
  filter_upwards [hd.pos,hs.lt hh (by push_cast;linarith)] with i hi ht
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Ranges.size_le _ _)) hi.le).trans ht.le

end Shifted

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Unbalanced
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box

def Saving (r : Ranges) (H : ℕ) (X h A P ξ : ℝ) :=
  ∀ (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (w : ℕ → ℕ → ℕ → ℂ)
      (z : ℕ×ℕ → ℂ) (f : ℕ → ℕ → ℕ → Prop),
    r.Encloses f → Hit.Family U H r.m₁ f → (∀ n r s, f n r s → r.Coprime 2) →
    H≤r.m₁ → (∀ n r s,f n r s → ‖w n r s‖≤1) →
    (∀ y∈r.outer H,‖z y‖≤1) → band F h → Budget F A P a →
    ‖Hit.total U F a X w z‖ ≤ X^(1-ξ/4)

theorem saving_info {r : Ranges} {H : ℕ} {X h A P E ξ : ℝ}
    (hx : 0<X) (hi : info r H r.stepK X h A P E)
    (hb : ((r.outer H).card:ℝ)*r.diag A E≤(X^(1-ξ/4))^2) :
    Saving r H X h A P ξ := by
  intro U F a w z f hf hu ho ht hw hz hy ha
  exact le_of_sq_le_sq ((hi U F a w z f hf hu ho ht r.stepK_ok hw hz hy ha).trans hb)
    (by positivity)

/-- A bilinear sum with a variable logarithmic polynomial, factored divisor and odd first
factor. Here b is the logarithmic size of the smaller variable and d is the combined
level of the two factors of the divisor. The first divisor factor is smaller by ξ. -/
theorem unbalanced {b d u : ℝ} (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2)
    (h₁ : d<(1+b)/3) (h₂ : (d-b)/2<u) :
    ∃ η : ℝ, 0<η ∧ ∀ ξ : ℝ,0<ξ → ξ<η →
      ∀ {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H N : ι → ℕ} {h A P : ι → ℝ},
      Shifted s r H N h A P b d u ξ →
      ∀ᶠ i in s.l,Saving (r i) (H i) (s.X i) (h i) (A i) (P i) ξ := by
  have hpos := gap_pos h₁ h₂
  let e := gap b d u/2
  have he : 0<e := half_pos hpos
  obtain ⟨ε,hε,Y,hY⟩ := uniform_info hb hd hd' (show e<gap b d u from half_lt_self hpos)
  have hb' : 0<b := by linarith
  refine ⟨min b (min ε e),by positivity,?_⟩
  intro ξ hξ hx ι s r H N h A P hr
  obtain ⟨hl,hx⟩ := lt_min_iff.mp hx
  obtain ⟨hu,he'⟩ := lt_min_iff.mp hx
  let E := fun i => s.X i ^ (1-e)
  have hc : Rate s E (1-e) := s.rpower _
  filter_upwards [hr.test hξ hu hc,hr.saving hξ hl he' hc,s.rate.pos,
    s.big.eventually (eventually_ge_atTop Y)] with i ht hs hp hy
  exact saving_info hp (hY _ hy ht) hs

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Flat
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal

def Flat (p : Dot) := p.s=1 ∧ p.t=1

def mat (p : Dot) : Mat := ⟨p.n,p.r,p.c,p.m⟩

def bins (δ h X : ℝ) (k : ℕ) (p : Dot) := tile δ h (p.chart X k).pt

variable {p q : Dot} {k : ℕ} {A X Z h δ : ℝ}

theorem determinant (hp : Dot.Valid k p) (hf : Flat p) : (mat p).det = -2 := by
  have h := hp.ec
  rw [hf.1,mul_one] at h
  have ht : (p.r:ℤ)*p.c=(p.m:ℤ)*p.n+2 := by exact_mod_cast h
  simp only [mat,Mat.det]
  linarith

theorem mat_inj (hp : Flat p) (hq : Flat q) (he : mat p=mat q) : p=q := by
  simp only [mat,Mat.mk.injEq,Int.natCast_inj] at he
  exact Dot.ext he.2.2.2 he.1 he.2.1 (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)

theorem flat_z (hp : Dot.Valid k p) (hf : Flat p) (X : ℝ) :
    log (p.chart X k).z = log p.r-log p.m := by
  rw [hp.logZ,hf.1,hf.2]
  simp

theorem flat_l (hp : Dot.Valid k p) (hf : Flat p) (hk : 0<k) (hx : 0<X) :
    (p.chart X k).l = 2*log p.n-log k-log X := by
  rw [Chart.l,hp.logR hx hk,hp.logX hx,hf.1,hf.2]
  simp only [Nat.cast_one,Real.log_one]
  ring

theorem flat_tail (hp : Dot.Valid k p) (hf : Flat p) (hx : 0<X) :
    (p.chart X k).tail (2/X) = log p.c-log p.n := by
  rw [Chart.tail,hp.logC hx,hp.logX hx,flat_z hp hf,hf.1]
  simp only [Nat.cast_one,Real.log_one]
  ring

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatNear
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal

def diffCost (A h : ℝ) := 4*Chart.ratio A*h

structure Data (k : ℕ) (A X Z : ℝ) (p : Dot) : Prop extends Dot.Valid k p where
  flat : Flat p
  reg : Chart.Regular A Z (p.chart X k)

variable {p q : Dot} {k : ℕ} {A X Z h δ : ℝ}

theorem near_log {i : Index} (hp : Data k A X Z p) (hq : Data k A X Z q)
    (hk : 0<k) (hx : 0<X) (ha : 1≤A) (hh : 0<h) (hd : δ≤Z*h)
    (hi : Cell δ h i (p.chart X k).pt) (hj : Cell δ h i (q.chart X k).pt) :
    |log p.n-log q.n|≤diffCost A h ∧ |log p.r-log q.r|≤diffCost A h ∧
      |log p.c-log q.c|≤diffCost A h ∧ |log p.m-log q.m|≤diffCost A h := by
  obtain ⟨h₁,_,_,h₂⟩ := Chart.near hp.reg hq.reg hd
    (show 0≤2/X by positivity) ha hh hi hj
  obtain ⟨hz,hu,_⟩ := cell_dist hi hj
  simp only [Chart.pt] at hz hu
  have h₃ := Chart.z_near hp.reg hq.reg hd hz
  rw [flat_l hp.toValid hp.flat hk hx,flat_l hq.toValid hq.flat hk hx] at h₁
  rw [flat_tail hp.toValid hp.flat hx,flat_tail hq.toValid hq.flat hx] at h₂
  rw [flat_z hp.toValid hp.flat,flat_z hq.toValid hq.flat] at h₃
  rw [hp.toValid.logX hx,hq.toValid.logX hx] at hu
  have hs : A*h≤Chart.ratio A*h :=
    mul_le_mul_of_nonneg_right (by unfold Chart.ratio; nlinarith) hh.le
  have hs' := le_mul_of_one_le_left hh.le ha
  simp only [diffCost,abs_le] at h₁ h₂ h₃ hu ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [h₁,h₂,h₃,hu,hs,hs',hh]

theorem discrete {x y n v : ℕ} {B : ℝ} (hx : 0<x) (hy : 0<y)
    (hl : x≤n) (hr : y≤n) (h : |log x-log y|≤B) (hb : n*B≤v) :
    |(x:ℤ)-y|≤(v:ℤ) := by
  have ht := (diff_log (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)
    (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hr) h).trans hb
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  exact ht

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatDiff
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
def width (x : ℕ) (w : ℝ) := ⌈x*w+1⌉₊

structure Bounds (r : Ranges) (w : ℝ) (p q : Dot) : Prop where
  dn : |(q.n:ℤ)-p.n|≤(width r.n₁ w:ℤ)
  dr : |(q.r:ℤ)-p.r|≤(width r.r₁ w:ℤ)
  dc : |(q.c:ℤ)-p.c|≤(width r.length w:ℤ)
  dm : |(q.m:ℤ)-p.m|≤(width r.m₁ w:ℤ)

variable {p q : Dot} {k : ℕ} {A X Z h δ : ℝ} {r : Ranges}

theorem cbound (hp : r.InRow k p) : p.c≤r.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp.r hp.s)
  rw [hp.toValid.ec]
  exact (Nat.add_le_add_right hp.base 2).trans (r.length_ok.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (mem_Icc.mp hp.rIn).1 (mem_Icc.mp hp.sIn).1)))

theorem up_width (x : ℕ) (w : ℝ) : (x:ℝ)*w≤width x w :=
  (le_add_of_nonneg_right zero_le_one).trans (Nat.le_ceil _)

theorem bounds {N : ℕ} (hp : r.InRow k p) (hq : r.InRow k q)
    (hp' : Data k A X Z p) (hq' : Data k A X Z q) (hk : 0<k) (hx : 0<X)
    (ha : 1≤A) (hh : 0<h) (he : h*N=2*π) (hd : 0<δ) (he' : δ*N=Z)
    (ht : bins δ h X k p=bins δ h X k q) : Bounds r (diffCost A h) p q := by
  have hi := (tile_ok hh he hd he' hp'.reg.inside).2
  have hj := (tile_ok hh he hd he' hq'.reg.inside).2
  unfold bins at ht
  rw [ht] at hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := near_log hq' hp' hk hx ha hh (mesh he hd he') hj hi
  exact ⟨discrete hq.n hp.n (mem_Icc.mp hq.nIn).2 (mem_Icc.mp hp.nIn).2 h₁ (up_width ..),
    discrete hq.r hp.r (mem_Icc.mp hq.rIn).2 (mem_Icc.mp hp.rIn).2 h₂ (up_width ..),
    discrete hq.toValid.pc hp.toValid.pc (cbound hq) (cbound hp) h₃ (up_width ..),
    discrete hq.m hp.m (mem_Ioc.mp hq.mIn).2 (mem_Ioc.mp hp.mIn).2 h₄ (up_width ..)⟩

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatMatrix
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
def top (r : Ranges) (w : ℝ) := max (width r.n₁ w) (width r.r₁ w)
def bot (r : Ranges) (w : ℝ) := max (width r.length w) (width r.m₁ w)
def detW (r : Ranges) (w : ℝ) :=
  width r.n₁ w*width r.m₁ w+width r.r₁ w*width r.length w
def labW (r : Ranges) (w : ℝ) :=
  width r.n₁ w*r.m₁+width r.r₁ w*r.length
def divisors (r : Ranges) (w : ℝ) :=
  tau (max (Mat.costArg (labW r w) (detW r w) (-2)) (Mat.singularArg (-2) (top r w) (bot r w)))
def cost (r : Ranges) (w : ℝ) :=
  Mat.offCost (-2) (labW r w) (detW r w) (divisors r w) r.n₁ (top r w) (bot r w)

variable {p q : Dot} {k : ℕ} {w : ℝ} {r : Ranges}

theorem Bounds.rows (hb : Bounds r w p q) :
    Mat.rows (top r w) (bot r w) (Mat.delta (mat p,mat q)) := by
  simp only [Mat.rows,top,bot,Mat.delta,mat,Mat.diff,Nat.cast_max]
  exact ⟨hb.dn.trans (le_max_left _ _), hb.dr.trans (le_max_right _ _),
    hb.dc.trans (le_max_left _ _),hb.dm.trans (le_max_right _ _)⟩

theorem Bounds.det (hb : Bounds r w p q) :
    |(Mat.delta (mat p,mat q)).det|≤(detW r w:ℤ) := by
  simp only [Mat.det,Mat.delta,Mat.diff,mat,detW,Nat.cast_add,Nat.cast_mul]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hb.dn hb.dm (abs_nonneg _) (by positivity))
    (mul_le_mul hb.dr hb.dc (abs_nonneg _) (by positivity))

theorem Bounds.lab (hb : Bounds r w p q) (hp : r.InRow k p) :
    |(Mat.label (mat p,mat q)).a|≤(labW r w:ℤ) := by
  simp only [Mat.label,Mat.rel,Mat.diff,Mat.adj,Mat.mul,mat,labW,Nat.cast_add,Nat.cast_mul]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (Int.natCast_nonneg p.m),
    abs_of_nonneg (Int.natCast_nonneg p.c)]
  exact add_le_add (mul_le_mul hb.dn (by exact_mod_cast (mem_Ioc.mp hp.mIn).2)
    (by positivity) (by positivity))
    (mul_le_mul hb.dr (by exact_mod_cast cbound hp) (by positivity) (by positivity))

structure Thin (r : Ranges) (w : ℝ) : Prop where
  upper : top r w ≤ r.n₁
  low : 2*max (top r w) (bot r w)< min r.n₀ r.m₀

theorem Thin.away (h : Thin r w) (hp : r.InRow k p) :
    Mat.away (-2) (top r w) (bot r w) (mat p) := by
  simp only [Mat.away,mat,abs_neg,abs_of_nonneg (by norm_num : (0:ℤ)≤2),
    abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h.low.trans_le (min_le_min (mem_Icc.mp hp.nIn).1 (mem_Ioc.mp hp.mIn).1.le)

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatEnergy
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
variable {p q : Dot} {k : ℕ} {A X Z h δ : ℝ} {r : Ranges}

theorem energy {V : Finset Dot} {N : ℕ} (hv : ∀ p∈V,r.InRow k p)
    (hp : ∀ p∈V,Data k A X Z p) (hk : 0<k) (hx : 0<X)
    (ha : 1≤A) (hh : 0<h) (he : h*N=2*π) (hd : 0<δ) (he' : δ*N=Z)
    (ht : Thin r (diffCost A h)) :
    (pairs V (bins δ h X k)).card≤V.card+cost r (diffCost A h) := by
  let W := pairs V (bins δ h X k)
  let f : Dot × Dot → Mat × Mat := fun p => (mat p.1,mat p.2)
  have hi : Set.InjOn mat (↑V : Set Dot) :=
    fun p h q g he => mat_inj (hp p h).flat (hp q g).flat he
  have hj : Set.InjOn f (↑W : Set (Dot × Dot)) := by
    intro p h q g he
    exact Prod.ext (hi (mem_pairs.mp h).1 (mem_pairs.mp g).1 (congrArg Prod.fst he))
      (hi (mem_pairs.mp h).2.1 (mem_pairs.mp g).2.1 (congrArg Prod.snd he))
  change W.card≤_
  rw [←card_image_of_injOn hj,←card_image_of_injOn hi]
  have b (p) (hw : p∈W) : Bounds r (diffCost A h) p.1 p.2 := by
    obtain ⟨l,t,e⟩ := mem_pairs.mp hw
    exact bounds (hv _ l) (hv _ t) (hp _ l) (hp _ t) hk hx ha hh he hd he' e
  refine Mat.box_energy (by norm_num) ht.upper (tau_bound _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    obtain ⟨l,t,_⟩ := mem_pairs.mp h
    exact mem_product.mpr ⟨mem_image_of_mem _ l,mem_image_of_mem _ t⟩
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact determinant (hp _ h).toValid (hp _ h).flat
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    simpa [mat] using (mem_Icc.mp (hv _ h).nIn).2
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact ht.away (hv _ h)
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).rows
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).lab (hv _ (mem_pairs.mp h).1)
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).det

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatSample
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
open Dot
theorem weighted {k : ℕ} {U : Finset Dot} {X Z h δ : ℝ} {N Y : ℕ}
    {F : Finset ℤ} {a b : ℤ → ℂ} {s : ℕ} {A P : ℝ}
    (hx : 0<X) (hh : 0<h) (he : h*N=2*π) (hδ : 0<δ) (he' : δ*N=Z)
    (hp : ∀ p∈U,Valid k p ∧ InBox Z (p.chart X k).pt)
    (hen : (pairs U (bins δ h X k)).card≤Y)
    (hz : Z*((2^s:ℕ):ℝ)≤1) (hw' : band F h)
    (ha : Budget F A P a) (hb : Budget F A P b)
    {R H T : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Prop}
    (ht : H≤T) (hr : Rows U k R T f) (hj : ∀ p∈U,R+p.step*2^s≤H)
    (w : ℕ → ℕ → ℕ → ℕ → ℂ) (hw'' : ∀ p∈U,‖weight w p‖≤1) :
    ((2:ℝ)^s*‖∑ p∈mainRange U H,weight w p * value F a b k X p‖)^2 ≤
      (Y:ℝ)*flexCost δ h s Z A P := by
  have hZ : 0≤Z := by rw [←he']; positivity
  have hk' : 0≤localCost δ h (2^s) Z A P := by
    unfold localCost
    have := cost_nonneg hZ ((show 0≤ mass F a by unfold mass; positivity).trans ha.l2)
      {0} (2^s) P
    positivity
  have hu := blocks (y:=fun p : Dot => (p.chart X k).pt) hh he hδ he'
    (fun p hp' => (hp p hp').2) hz hw' ha hb
  have ht' := window_bound hk' hu
    (cutoff (2^s) H) (cutoff (2^s) T) (fun p _ => cutoff_mono ht _ p)
    (fun p _ => cutoff_le ..)
  rw [mul_assoc,mul_assoc] at ht'
  have ht'' := ht'.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hen)
    (show 0≤flexCost δ h s Z A P by unfold flexCost; positivity))
  have heq := (hr.canSlide hj).expand (fun p hu => (hp p hu).1)
    (value F a b k X) (weight w) (fun _ _ _ _ => rfl)
  have ho := congrArg (fun z : ℂ => ‖z‖) heq
  rw [norm_mul,Complex.norm_natCast] at ho
  push_cast at ho
  rw [ho]
  apply le_trans _ ht''
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum (fun p hu => ?_))
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hw'' p hu)).trans
  apply le_of_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  exact sum_congr rfl fun j _ => ((hp _ hu).1.corr F a b hx j).symm


end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatReg
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
def gapDen (r : Ranges) (k : ℕ) := r.m₀*k*r.r₀

def amp (r : Ranges) (X : ℝ) (k : ℕ) :=
  1+X/gapDen r k+(r.y:ℝ)/X+r.span*r.m₁/r.lo

structure Unit (r : Ranges) : Prop where
  l : r.s₀=1
  h : r.s₁=1

variable {r : Ranges} {k H : ℕ} {X : ℝ} {p : Dot}

theorem Unit.flat (hu : Unit r) (hp : r.InRow k p) : Flat p := by
  have hs := mem_Icc.mp hp.sIn
  have ht := mem_Icc.mp hp.tIn
  simp only [hu.l,hu.h] at hs ht
  exact ⟨le_antisymm hs.2 hs.1,le_antisymm ht.2 ht.1⟩

theorem amp_lb (r : Ranges) (k : ℕ) (hx : 0<X) : 1≤amp r X k := by
  unfold amp Ranges.span
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

theorem reg (hp : r.InRow k p) (he : r.Positioned H X)
    (hk : 0<k) (hx : 0<X) (hm' : 0<r.m₀) (hu : 0<r.hi) :
    Chart.Regular (amp r X k) r.span (p.chart X k) := by
  have hm := hp.m
  have hr := hp.r
  have ha := zero_lt_one.trans_le (amp_lb r k hx)
  have hs := Dot.step_pos hp.toValid
  have hg := r.rpos
  have hl := r.spos
  have hz : 0<r.span := by unfold Ranges.span;positivity
  have h₁ : X≤amp r X k*(gapDen r k:ℝ) := by
    rw [←div_le_iff₀ (by unfold gapDen; positivity)]
    unfold amp
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_add_of_nonneg_left zero_le_one
  have h₂ : (r.y:ℝ) ≤ amp r X k*X := by
    rw [←div_le_iff₀ hx]
    unfold amp
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)
  have h₃ : r.span*r.m₁≤amp r X k*(r.lo:ℝ) := by
    rw [←div_le_iff₀ (by unfold Ranges.lo; positivity)]
    unfold amp
    exact le_add_of_nonneg_left (by positivity)
  have h₄ : (r.hi:ℝ) ≤ r.span*r.m₀ := by
    rw [Ranges.span,div_mul_cancel₀ _ (by positivity)]
  have h₅ : gapDen r k≤p.m*k*p.r := Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (mem_Ioc.mp hp.mIn).1.le) (mem_Icc.mp hp.rIn).1
  have hu : (p.m:ℝ)*(p.v k:ℝ)≤r.y := by exact_mod_cast hp.large
  constructor
  · exact (one_le_div hx).mpr (he.low.trans (by exact_mod_cast hp.small))
  · rw [Dot.chart_gap];positivity
  · rw [Dot.chart_gap,←mul_div_assoc,one_le_div hx]
    apply h₁.trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₅) ha.le
  · exact (div_le_iff₀ hx).mpr (hu.trans h₂)
  · simp only [Dot.chart]; positivity
  · simp only [Dot.chart]
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hp.mIn).2) hz.le).trans
      (h₃.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp.lstep) ha.le))
  · exact (div_lt_iff₀ (by positivity)).mpr
      (((Nat.cast_le.mpr hp.rstep).trans h₄).trans_lt
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (mem_Ioc.mp hp.mIn).1) hz))
  · have hv := hp.toValid.pv
    exact (log_le_log (by positivity)
      (div_le_div_of_nonneg_right hu hx.le)).trans_lt he.log


end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatLayer
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
def widthAt (r : Ranges) (X h : ℝ) (k : ℕ) := diffCost (amp r X k) h

def volume (r : Ranges) (X h : ℝ) (k : ℕ) :=
  r.y * tau (r.y+2)^4+cost r (widthAt r X h k)

def Fits (r : Ranges) (k N : ℕ) (X h A P E : ℝ) :=
  Thin r (widthAt r X h k) ∧
  (volume r X h k:ℝ)*flexCost (r.span/N) h r.depth r.span A P ≤ ((2:ℝ)^r.depth*E)^2

open Hit

theorem layer {U : Finset Hit} {r : Ranges} {H k N : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X E h A P : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} (hr : r.Positioned H X) (hu : Unit r)
    (hn : 0<N) (he' : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (ht : H≤r.m₁) (hk : 0<k) (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hf : Family U H r.m₁ f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (hw' : band F h) (ha : Budget F A P a)
    (hb : r.Encloses f) (hc : Fits r k N X h A P E) :
    ‖layerSum U F a X w k‖≤E := by
  obtain ⟨V,hv,hi⟩ := hb.rows k
  have hl (p) (h : p∈V) : ‖Dot.weight (coeff k w) p‖≤1 := by
    obtain ⟨⟨hp,hq⟩,_⟩ := (hv _).mp h
    unfold Dot.weight coeff
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _ _ _ hq)).trans (hw _ _ _ hp)
  have hp (p) (h : p∈V) : Data k (amp r X k) X r.span p :=
    ⟨(hi p h).toValid,hu.flat (hi p h),reg (hi p h) hr hk hx (hs.trans_le hm) hs⟩
  have hz : 0<r.span := by have := hs.trans_le hm; unfold Ranges.span; positivity
  have hd : 0<r.span/N := by positivity
  have hd' := div_mul_cancel₀ r.span (by positivity : (N:ℝ)≠0)
  have hen := (energy hi hp hk hx (amp_lb r k hx) hh he' hd hd' hc.1).trans
    (Nat.add_le_add (Ranges.count hi
      (fun p h => ho _ _ _ ((hv _).mp h).1.1) (tau_bound _)) le_rfl)
  have hm' := hr.lowM
  have hj (p) (h : p∈V) : r.m₀+p.step*2^r.depth≤H := by
    have h₀ := (Nat.mul_le_mul_right _ (hi p h).rstep).trans (Ranges.shifts hs hm)
    omega
  have e := (weighted hx hh he' hd hd' (fun p h => ⟨(hp p h).toValid,(hp p h).reg.inside⟩)
    hen (Ranges.span_le hs hm) hw' ha ha ht hv hj (coeff k w) hl).trans hc.2
  unfold layerSum
  rw [hf.layer_eq hv ho hk (by omega)]
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^r.depth by positivity)
  exact le_of_sq_le_sq e (by positivity)

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatForm
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

variable {ι : Type*}

structure Form (s : Scale ι) (r : ι → Ranges) (b d : ℝ) : Prop where
  m₀ : Count s (fun i => (r i).m₀) (1-b)
  m₁ : Count s (fun i => (r i).m₁) (1-b)
  n₀ : Count s (fun i => (r i).n₀) b
  n₁ : Count s (fun i => (r i).n₁) b
  r₀ : Count s (fun i => (r i).r₀) d
  r₁ : Count s (fun i => (r i).r₁) d
  simple : ∀ᶠ i in s.l,Unit (r i)
  low : 1/3 ≤ d
  mid : d<b
  high : b≤1/2

namespace Form
theorem s₀ (hr : Form s r b d) : Count s (fun i => (r i).s₀) 0 :=
  (s.c 1).equiv (hr.simple.mono fun _ hu => hu.l.symm)
theorem s₁ (hr : Form s r b d) : Count s (fun i => (r i).s₁) 0 :=
  (s.c 1).equiv (hr.simple.mono fun _ hu => hu.h.symm)
theorem y (hr : Form s r b d) : Count s (fun i => (r i).y) 1 :=
  (hr.m₁.mul hr.n₁).adjust (by ring)
theorem lo (hr : Form s r b d) : Count s (fun i => (r i).lo) d :=
  ((hr.r₀.mul hr.s₀).mul hr.s₀).adjust (by ring)
theorem hi (hr : Form s r b d) : Count s (fun i => (r i).hi) d :=
  ((hr.r₁.mul hr.s₁).mul hr.s₁).adjust (by ring)
theorem depth (hr : Form s r b d) : Count s (fun i => 2^(r i).depth) (1-b-d) :=
  (hr.m₀.div hr.hi (by linarith only [hr.high,hr.mid])).dyadic
theorem span (hr : Form s r b d) : Rate s (fun i => (r i).span) (-(1-b-d)) :=
  (hr.hi.rate.div hr.m₀.rate).adjust (by ring)
theorem length (hr : Form s r b d) : Count s (fun i => (r i).length) (1-d) := by
  have h₂ := (s.fixed (by norm_num : (0:ℝ)<2))
  exact (((hr.y.rate.add h₂).div (hr.r₀.rate.mul hr.s₀.rate)).adjust
    (show max (1:ℝ) 0-(d+0)=1-d by norm_num)).integer (by linarith only [hr.high,hr.mid])

theorem amp_rate (hr : Form s r b d) (hk : Count s k (b-d)) :
    Rate s (fun i => amp (r i) (s.X i) (k i)) 0 := by
  have hg := ((hr.m₀.mul hk).mul hr.r₀).adjust (show 1-b+(b-d)+d=1 by ring)
  have hs := ((hr.span.mul hr.m₁.rate).div hr.lo.rate).adjust
    (show -(1-b-d)+(1-b)-d=0 by ring)
  exact ((((s.fixed zero_lt_one).add (s.rate.div hg.rate)).add
    (hr.y.rate.div s.rate)).add hs).adjust (by norm_num)

theorem width_rate (hr : Form s r b d) (hk : Count s k (b-d))
    (hh : Rate s h (-(1/3))) :
    Rate s (fun i => widthAt (r i) (s.X i) (h i) (k i)) (-(1/3)) := by
  have ha := hr.amp_rate hk
  have hq := (ha.add ((ha.pow 2).smul (by norm_num : (0:ℝ)<2))).add
    (s.fixed (by norm_num : (0:ℝ)<2))
  exact ((hq.smul (by norm_num : (0:ℝ)<4)).mul hh).adjust (by norm_num)
end Form

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatWidth
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

theorem width_count {n : ι → ℕ} (hn : Count s n b) (hw : Rate s w (-(1/3)))
    (hb : 1/3≤b) : Count s (fun i => width (n i) (w i)) (b-1/3) :=
  ((hn.rate.mul hw).adjust (show b+-(1/3)=b-1/3 by ring)).integer (by linarith)

namespace Form
theorem top_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => top (r i) (w i)) (b-1/3) :=
  ((width_count hr.n₁ hw (hr.low.trans hr.mid.le)).maximum
    (width_count hr.r₁ hw hr.low)).adjust (max_eq_left (by linarith only [hr.mid]))

theorem bot_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => bot (r i) (w i)) (2/3-d) := by
  have hc := width_count hr.length hw (by linarith only [hr.high,hr.mid])
  have hm := width_count hr.m₁ hw (by linarith only [hr.high])
  exact (hc.maximum hm).adjust (by rw [max_eq_left (by linarith only [hr.mid])];ring)

theorem thin (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    ∀ᶠ i in s.l,Thin (r i) (w i) := by
  have hn := hr.top_rate hw
  have hl := (hn.maximum (hr.bot_rate hw)).twice
  have hu : max (b-1/3) (2/3-d) < b :=
    max_lt (by linarith) (by linarith only [hr.mid,hr.low])
  filter_upwards [hn.le hr.n₁ (by linarith),hl.lt hr.n₀ hu,
    hl.lt hr.m₀ (by linarith only [hr.high,hu])] with i ht hx hy
  exact ⟨ht,lt_min hx hy⟩

theorem det_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => detW (r i) (w i)) (1/3) := by
  have hn := width_count hr.n₁ hw (hr.low.trans hr.mid.le)
  have hm := width_count hr.m₁ hw (by linarith only [hr.high])
  have hc := width_count hr.length hw (by linarith only [hr.high,hr.mid])
  have hy := width_count hr.r₁ hw hr.low
  exact ((hn.mul hm).add (hy.mul hc)).adjust
    (by rw [max_eq_left (by linarith)];ring)

theorem lab_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => labW (r i) (w i)) (2/3) := by
  have hn := width_count hr.n₁ hw (hr.low.trans hr.mid.le)
  have hy := width_count hr.r₁ hw hr.low
  exact ((hn.mul hr.m₁).add (hy.mul hr.length)).adjust
    (by rw [max_eq_left (by linarith)];ring)
end Form

end Bal

end ChenMoving.Mellin
end
end
