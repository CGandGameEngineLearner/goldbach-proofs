import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup043

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackUnbalanced
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}

structure Regime (s : Scale ι) (r : ι → Ranges) (H N : ι → ℕ)
    (h A P E : ι → ℝ) (b d u e : ℝ) : Prop extends Shape s r b d where
  location : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i)
  mesh : ∀ᶠ i in s.l,h i*N i=2*π
  inverse : Rate s h (-(1/3))
  gridN : Count s N (1/3)
  l2 : Rate s A 0
  peak : Rate s P (-u)
  cost : Rate s E (1-e)
  saving : e<gap b d u

namespace Regime

theorem works (r₀ : Regime s r H N h A P E b d u e) (hk : Count s k 0) :
    ∀ᶠ i in s.l, Ranges.Works ((r i).plan (k i) (N i) (s.X i) (h i))
      (r i) (k i) (H i) (s.X i) (h i) (A i) (P i) (E i) := by
  have hr := r₀.toShape
  have hh := r₀.inverse
  have hg := hr.nominal hk hh r₀.gridN
  have hw := (hr.grid hk hh).narrow hk (fun i => (r i).length) hh
  have hb := hg.gain hk hr.y hh r₀.l2 r₀.peak r₀.cost r₀.saving
  have he := hr.hi.le hr.m₀ (by linarith only [hr.high])
  filter_upwards [r₀.location,hr.spec hk hh,hk.pos,s.rate.pos,hr.n₀.pos,hr.hi.pos,he,
    r₀.l2.pos,hh.pos,r₀.gridN.pos,r₀.mesh,hw,hb] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      h₁₀ h₁₁ h₁₂ h₁₃
  exact h₁.prepare h₂ h₃ h₄ h₅ h₆ h₇ h₈.le h₉ h₁₀ h₁₁ h₁₂ h₁₃

theorem all {K : ι → ℕ} (r₀ : Regime s r H N h A P E b d u e)
    (hk : Count s K 0) :
    ∀ᶠ i in s.l, ∀ j∈Icc 1 (K i), Ranges.Works ((r i).plan j (N i) (s.X i) (h i))
      (r i) j (H i) (s.X i) (h i) (A i) (P i) (E i) := by
  let good := fun i j => Ranges.Works ((r i).plan j (N i) (s.X i) (h i))
    (r i) j (H i) (s.X i) (h i) (A i) (P i) (E i)
  have pick (i) : ∃ j : ℕ,1≤j ∧ j≤ max (K i) 1 ∧
      (good i j → ∀ a∈Icc 1 (K i),good i a) := by
    by_cases he : ∀ a∈Icc 1 (K i),good i a
    · exact ⟨1,le_rfl,le_max_right ..,fun _ => he⟩
    push Not at he
    obtain ⟨j,hj,hn⟩ := he
    exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (le_max_left ..),fun h => (hn h).elim⟩
  choose z hz hw he using pick
  have hc : Count s z 0 := by
    apply (s.c 1).rate.squeeze ((hk.maximum (s.c 1)).adjust (max_self _)).rate
    · exact Eventually.of_forall fun i => Nat.cast_le.mpr (hz i)
    · exact Eventually.of_forall fun i => Nat.cast_le.mpr (hw i)
  exact (r₀.works hc).mono he

end Regime

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
open ChenMoving.Box

def fine (r : Ranges) := 2*π/(10*r.y:ℕ)

def info (r : Ranges) (H K : ℕ) (X h A P E : ℝ) :=
  ∀ (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (w : ℕ → ℕ → ℕ → ℂ)
      (z : ℕ×ℕ → ℂ) (f : ℕ → ℕ → ℕ → Prop),
    r.Encloses f → Hit.Family U H r.m₁ f → (∀ n r s, f n r s → r.Coprime 2) →
    H≤r.m₁ → r.n₁≤K*r.r₀ → (∀ n r s,f n r s → ‖w n r s‖≤1) →
    (∀ y∈r.outer H,‖z y‖≤1) → band F h → Budget F A P a →
    ‖Hit.total U F a X w z‖^2 ≤ ((r.outer H).card:ℝ)*
      ((tau (r.y+2):ℝ)^4*(3*((10*r.y:ℕ):ℝ)*A)+2*(K*E))

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ}

theorem Shape.finer (hr : Shape s r b d) :
    Rate s (fun i => fine (r i)) (-1) :=
  ((s.fixed (by positivity : (0:ℝ)<2*π)).div ((s.c 10).mul hr.y).rate).adjust (by norm_num)

theorem fine_size {r : Ranges} (hy : 0<r.y) : r.y*fine r<1 := by
  rw [fine,←mul_div_assoc,div_lt_one (by positivity)]
  push_cast
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (show 2*π<10 by linarith only [Real.pi_lt_four]) (by positivity : (0:ℝ)<r.y))
  exact (mul_comm ..).le

theorem Regime.estimate {K : ι → ℕ} (hr : Regime s r H N h A P E b d u e)
    (hk : Count s K 0) :
    ∀ᶠ i in s.l, info (r i) (H i) (K i) (s.X i) (h i) (A i) (P i) (E i) := by
  have hs := hr.toShape.finer
  filter_upwards [hr.all hk,hr.toShape.y.pos,hr.location,hs.pos,
    hs.lt hr.inverse (by norm_num),s.rate.pos,hr.inverse.pos,hr.cost.pos]
    with i hc hy hloc hb hf hx hh he
  intro U F a w z f hen hu ho ht hn hw hz hy' ha
  have hlo := hloc.lowM
  have hl : s.X i ≤ ((H i*(r i).n₀:ℕ):ℝ) := hloc.low.trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
  have hj : fine (r i)*((10*(r i).y:ℕ):ℝ)=2*π := div_mul_cancel₀ _ (by positivity)
  exact Ranges.sieve hen hu ho ht hn hx hl hloc.log hh he.le (tau_bound _) hb hj
    (fine_size hy) hf.le hw hz hy' ha (fun a h => ⟨_,hc a h⟩)

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real


structure TestCase where
  r : Ranges
  X : ℝ
  H : ℕ
  N : ℕ
  K : ℕ
  h : ℝ
  A : ℝ
  P : ℝ
  E : ℝ

structure Tests (x : TestCase) (ε b d u e : ℝ) : Prop where
  m₀ : Near x.X ε x.r.m₀ (1-b)
  m₁ : Near x.X ε x.r.m₁ (1-b)
  n₀ : Near x.X ε x.r.n₀ b
  n₁ : Near x.X ε x.r.n₁ b
  r₀ : Near x.X ε x.r.r₀ b
  r₁ : Near x.X ε x.r.r₁ b
  s₀ : Near x.X ε x.r.s₀ (d-b)
  s₁ : Near x.X ε x.r.s₁ (d-b)
  location : x.r.Positioned x.H x.X
  mesh : x.h*x.N=2*π
  inverse : Near x.X ε x.h (-(1/3))
  gridN : Near x.X ε x.N (1/3)
  shifts : Near x.X ε x.K 0
  l2 : Near x.X ε x.A 0
  peak : Near x.X ε x.P (-u)
  cost : Near x.X ε x.E (1-e)

def TestCase.ok (x : TestCase) := info x.r x.H x.K x.X x.h x.A x.P x.E

variable {ι : Type*} {s : Scale ι} {ε y : ι → ℝ} {a b d u e : ℝ}

theorem rate_of_near (he : Tendsto ε s.l (𝓝 0))
    (h : ∀ i, Near (s.X i) (ε i) (y i) a) : Rate s y a := by
  refine ⟨Eventually.of_forall (fun i => (h i).1),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => a-ε i) s.l (𝓝 a) by simpa using he.const_sub a)
    (show Tendsto (fun i => a+ε i) s.l (𝓝 a) by simpa using he.const_add a)
  · exact Eventually.of_forall fun i => by linarith only [(abs_le.mp (h i).2).1]
  · exact Eventually.of_forall fun i => by linarith only [(abs_le.mp (h i).2).2]

theorem eventual_info {x : ι → TestCase} {l : Filter ι} (hx : Tendsto (fun i => (x i).X) l atTop)
    (he : Tendsto ε l (𝓝 0)) (ht : ∀ i,Tests (x i) (ε i) b d u e)
    (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2) (hg : e<gap b d u) :
    ∀ᶠ i in l,(x i).ok := by
  let S : Scale ι := ⟨l,_,hx⟩
  have h {f : ι → ℝ} {c : ℝ} (hf : ∀ i, Near (x i).X (ε i) (f i) c) : Rate S f c :=
    rate_of_near he hf
  have rg : Regime S (fun i => (x i).r) (fun i => (x i).H) (fun i => (x i).N)
      (fun i => (x i).h) (fun i => (x i).A) (fun i => (x i).P) (fun i => (x i).E) b d u e :=
    ⟨⟨h (fun i => (ht i).m₀),h (fun i => (ht i).m₁),
      h (fun i => (ht i).n₀),h (fun i => (ht i).n₁),
      h (fun i => (ht i).r₀),h (fun i => (ht i).r₁),
      h (fun i => (ht i).s₀),h (fun i => (ht i).s₁),hb,hd,hd'⟩,
      Eventually.of_forall (fun i => (ht i).location),
      Eventually.of_forall (fun i => (ht i).mesh),
      h (fun i => (ht i).inverse),h (fun i => (ht i).gridN),
      h (fun i => (ht i).l2),h (fun i => (ht i).peak),h (fun i => (ht i).cost),hg⟩
  exact rg.estimate (K:=fun i => (x i).K) (h (fun i => (ht i).shifts))

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
variable {a b d u e : ℝ} {ε θ : ℝ}

theorem uniform_info (hb : 1/3≤b) (hd : b≤d) (hd' : d<1/2) (hg : e<gap b d u) :
    ∃ ε : ℝ,0<ε ∧ ∃ Y : ℝ,∀ x : TestCase,Y≤x.X → Tests x ε b d u e → x.ok := by
  by_contra! h
  choose x hx ht hn using fun n : ℕ =>
    h (1/((n:ℝ)+1)) (by positivity) (n:ℝ)
  have hu : Tendsto (fun n => (x n).X) atTop atTop := tendsto_atTop_mono hx
    tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  obtain ⟨n,hk⟩ := (eventual_info hu hw ht hb hd hd' hg).exists
  exact hn n hk

theorem Near.mono {X y : ℝ} (hx : Near X ε y a) (he : ε≤θ) : Near X θ y a :=
  ⟨hx.1,hx.2.trans he⟩

theorem Near.of_dist {X y : ℝ} (hx : Near X ε y a) (hab : |a-b|+ε≤θ) :
    Near X θ y b := by
  refine ⟨hx.1,(abs_sub_le _ a _).trans ?_⟩
  linarith only [hab,hx.2]

theorem Tests.mono {x : TestCase} (ht : Tests x ε b d u e) (he : ε≤θ) :
    Tests x θ b d u e :=
  ⟨ht.m₀.mono he,ht.m₁.mono he,ht.n₀.mono he,ht.n₁.mono he,
    ht.r₀.mono he,ht.r₁.mono he,ht.s₀.mono he,ht.s₁.mono he,
    ht.location,ht.mesh,ht.inverse.mono he,ht.gridN.mono he,ht.shifts.mono he,
    ht.l2.mono he,ht.peak.mono he,ht.cost.mono he⟩

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end
end
