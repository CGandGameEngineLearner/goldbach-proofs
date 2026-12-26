import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup013
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup010
import Conjectures.Cuts.Task7f8e9af21a4b2d0d31b4f289

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Region
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

structure Ranges where
  m₀ : ℕ
  m₁ : ℕ
  n₀ : ℕ
  n₁ : ℕ
  r₀ : ℕ
  r₁ : ℕ
  s₀ : ℕ
  s₁ : ℕ
  rpos : 0<r₀
  spos : 0< s₀

namespace Ranges
def lo (d : Ranges) := d.r₀*d.s₀*d.s₀
def hi (d : Ranges) := d.r₁*d.s₁*d.s₁
def y (d : Ranges) := d.m₁*d.n₁
def Encloses (d : Ranges) (f : ℕ → ℕ → ℕ → Prop) :=
  ∀ n r s,f n r s → n∈Icc d.n₀ d.n₁ ∧ r∈Icc d.r₀ d.r₁ ∧ s∈Icc d.s₀ d.s₁

structure InRow (d : Ranges) (k : ℕ) (p : Dot) : Prop extends Dot.Valid k p where
  mIn : p.m∈Ioc d.m₀ d.m₁
  nIn : p.n∈Icc d.n₀ d.n₁
  vIn : p.v k∈Icc d.n₀ d.n₁
  rIn : p.r∈Icc d.r₀ d.r₁
  sIn : p.s∈Icc d.s₀ d.s₁
  tIn : p.t∈Icc d.s₀ d.s₁

variable {d : Ranges} {f : ℕ → ℕ → ℕ → Prop} {k : ℕ} {p : Dot}

theorem InRow.lstep (hp : InRow d k p) : d.lo≤p.step :=
  Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp hp.rIn).1 (mem_Icc.mp hp.sIn).1)
    (mem_Icc.mp hp.tIn).1
theorem InRow.rstep (hp : InRow d k p) : p.step≤d.hi :=
  Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp hp.rIn).2 (mem_Icc.mp hp.sIn).2)
    (mem_Icc.mp hp.tIn).2
theorem InRow.small (hp : InRow d k p) : d.m₀*d.n₀≤p.m*p.n :=
  Nat.mul_le_mul (mem_Ioc.mp hp.mIn).1.le (mem_Icc.mp hp.nIn).1
theorem InRow.large (hp : InRow d k p) : p.m*p.v k≤d.y :=
  Nat.mul_le_mul (mem_Ioc.mp hp.mIn).2 (mem_Icc.mp hp.vIn).2
theorem InRow.base (hp : InRow d k p) : p.m*p.n≤d.y :=
  Nat.mul_le_mul (mem_Ioc.mp hp.mIn).2 (mem_Icc.mp hp.nIn).2
theorem InRow.diff (hp : InRow d k p) (hk : 0<k) : d.m₀*d.r₀≤p.m*k*p.r :=
  Nat.mul_le_mul ((mem_Ioc.mp hp.mIn).1.le.trans (Nat.le_mul_of_pos_right _ hk))
    (mem_Icc.mp hp.rIn).1

theorem Encloses.rows (hf : Encloses d f) (k : ℕ) :
    ∃ U, Dot.Rows U k d.m₀ d.m₁ (Hit.same k f) ∧ ∀ p∈U,InRow d k p := by
  let V := (Ioc d.m₀ d.m₁) ×ˢ (Icc d.n₀ d.n₁) ×ˢ (Icc d.r₀ d.r₁) ×ˢ
    (Icc d.s₀ d.s₁) ×ˢ (Icc d.s₀ d.s₁)
  let j : ℕ×ℕ×ℕ×ℕ×ℕ → Dot := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  let P := fun p : Dot => Hit.same k f p.n p.r p.s p.t ∧ d.m₀<p.m ∧ p.m≤d.m₁ ∧ Dot.Valid k p
  have aux (p : Dot) (h : P p) : InRow d k p := by
    obtain ⟨⟨h₁,h₂⟩,l,r,v⟩ := h
    have hu := hf _ _ _ h₁
    have hw := hf _ _ _ h₂
    exact ⟨v,mem_Ioc.mpr ⟨l,r⟩,hu.1,hw.1,hu.2.1,hu.2.2,hw.2.2⟩
  refine ⟨(V.image j).filter P,?_,fun p hp => aux p (mem_filter.mp hp).2⟩
  intro p
  rw [mem_filter]
  refine and_iff_right_of_imp (fun h => ?_)
  have a := aux p h
  exact mem_image.mpr ⟨(p.m,p.n,p.r,p.s,p.t),mem_product.mpr ⟨a.mIn,mem_product.mpr
    ⟨a.nIn,mem_product.mpr ⟨a.rIn,mem_product.mpr ⟨a.sIn,a.tIn⟩⟩⟩⟩,rfl⟩

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RegionFit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box

namespace Ranges

structure Geometry (d : Ranges) (G : Grid) (X Z : ℝ) (L : ℕ) : Prop where
  xp : 0<X
  zp : 0<Z
  nr : G.R≤(d.n₀:ℤ)
  ns : (d.n₁:ℤ)≤G.A*G.R
  sl : G.S≤(d.s₀:ℤ)
  sr : (d.s₁:ℤ)≤G.A*G.S
  low : X ≤ ((d.m₀*d.n₀:ℕ):ℝ)
  gap : X ≤ G.A*((d.m₀*d.r₀:ℕ):ℝ)
  high : (d.y:ℝ) ≤ G.A*X
  small : log (d.y/X) < 2*π
  zlow : Z*d.m₁ ≤ G.A*(d.lo:ℝ)
  zhigh : (d.hi:ℝ) ≤ Z*d.m₀
  length : d.y+2≤d.r₀*d.s₀*L

variable {d : Ranges} {G : Grid} {X Z : ℝ} {k L : ℕ} {p : Dot}

theorem Geometry.reg (e : Geometry d G X Z L) (hp : InRow d k p) (hk : 0<k) :
    Chart.Regular G.A Z (p.chart X k) := by
  have hx := e.xp
  have hm := hp.m
  have hr := hp.r
  have ha : 0<(G.A:ℝ) := by exact_mod_cast G.pt
  have hs := Dot.step_pos hp.toValid
  have hu : (p.m:ℝ)*(p.v k:ℝ)≤d.y := by exact_mod_cast hp.large
  constructor
  · exact (one_le_div hx).mpr (e.low.trans (by exact_mod_cast hp.small))
  · rw [Dot.chart_gap];positivity
  · rw [Dot.chart_gap,←mul_div_assoc,one_le_div hx]
    apply e.gap.trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp.diff hk) ha.le
  · exact (div_le_iff₀ hx).mpr (hu.trans e.high)
  · simp only [Dot.chart]; positivity
  · simp only [Dot.chart]
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hp.mIn).2) e.zp.le).trans
      (e.zlow.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp.lstep) ha.le))
  · exact (div_lt_iff₀ (by positivity)).mpr
      (((Nat.cast_le.mpr hp.rstep).trans e.zhigh).trans_lt
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (mem_Ioc.mp hp.mIn).1) e.zp))
  · have hv := hp.toValid.pv
    exact (log_le_log (by positivity)
      (div_le_div_of_nonneg_right hu hx.le)).trans_lt e.small

theorem Geometry.cbound (e : Geometry d G X Z L) (hp : InRow d k p) : p.c≤L := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp.r hp.s)
  rw [hp.toValid.ec]
  exact (Nat.add_le_add_right hp.base 2).trans (e.length.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (mem_Icc.mp hp.rIn).1 (mem_Icc.mp hp.sIn).1)))

theorem Geometry.fit (e : Geometry d G X Z L) (hp : InRow d k p) (hk : 0<k) :
    Dot.Fit G k X Z L p := by
  refine ⟨⟨hp.toValid,e.nr.trans ?_,le_trans ?_ e.ns,e.sl.trans ?_,e.sl.trans ?_,
    le_trans ?_ e.sr,le_trans ?_ e.sr⟩,e.reg hp hk,by exact_mod_cast e.cbound hp⟩
  · exact_mod_cast (mem_Icc.mp hp.nIn).1
  · exact_mod_cast (mem_Icc.mp hp.vIn).2
  · exact_mod_cast (mem_Icc.mp hp.tIn).1
  · exact_mod_cast (mem_Icc.mp hp.sIn).1
  · exact_mod_cast (mem_Icc.mp hp.tIn).2
  · exact_mod_cast (mem_Icc.mp hp.sIn).2

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RegionLevel
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
namespace Ranges

variable {d : Ranges} {G : Grid} {X Z : ℝ} {k L I M : ℕ} {p q : Dot}

theorem Geometry.level (e : Geometry d G X Z L) (hp : InRow d k p)
    (hi : 2*k*L ≤ I*(d.n₀*d.s₀)) :
    |Lift.level (Dot.det k) (p.lift k)|≤(I:ℤ) := by
  apply ediv_bound hp.toValid.data.pa
  have h := (Nat.mul_le_mul_left (2*k) (e.cbound hp)).trans
    (hi.trans (Nat.mul_le_mul_left I
      (Nat.mul_le_mul (mem_Icc.mp hp.nIn).1 (mem_Icc.mp hp.tIn).1)))
  simp only [Dot.det,Dot.lift,Lift.a]
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℤ)≤2),
    abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h

theorem InRow.size (hp : InRow d k p) (hm : (d.n₁*d.s₁)^2≤M) :
    (p.lift k).size.natAbs≤M := by
  simp only [Dot.lift,Lift.size,Lift.a,Lift.b,Int.natAbs_mul,Int.natAbs_natCast]
  rw [sq] at hm
  exact (Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp hp.nIn).2 (mem_Icc.mp hp.tIn).2)
    (Nat.mul_le_mul (mem_Icc.mp hp.vIn).2 (mem_Icc.mp hp.sIn).2)).trans hm

theorem Geometry.mult (e : Geometry d G X Z L) (hp : InRow d k p)
    (hq : InRow d k q) (hm : d.n₁*d.s₁*(d.s₁*L)≤M) :
    (Lift.multiple (p.lift k,q.lift k)).natAbs≤M := by
  have hi (p q) (hp : InRow d k p) (hq : InRow d k q) :
      (p.lift k).a*((q.lift k).s*(q.lift k).c)≤(M:ℤ) := by
    simp only [Dot.lift,Lift.a]
    exact_mod_cast (Nat.mul_le_mul
      (Nat.mul_le_mul (mem_Icc.mp hp.nIn).2 (mem_Icc.mp hp.tIn).2)
      (Nat.mul_le_mul (mem_Icc.mp hq.sIn).2 (e.cbound hq))).trans hm
  have hn (p q : Dot) : 0≤(p.lift k).a*((q.lift k).s*(q.lift k).c) := by
    simp only [Dot.lift,Lift.a]
    positivity
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,abs_le]
  simp only [Lift.multiple]
  constructor <;> linarith only [hn p q,hn q p,hi p q hp hq,hi q p hq hp]

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RegionCount
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

namespace Hit

theorem count {U : Finset Hit} {Y D : ℕ}
    (h : ∀ p∈U,good p) (hx : ∀ p∈U,p.prod≤Y) (hd : Mat.tauBound (Y+2) D) :
    U.card ≤ Y*D^3 := by
  have hf (p) (hp : p∈U) : p.prod∈Icc 1 Y :=
    mem_Icc.mpr ⟨Nat.mul_pos (h _ hp).1 (h _ hp).2.1,hx p hp⟩
  rw [card_eq_sum_card_fiberwise hf]
  have he : Y*D^3=∑ _∈Icc 1 Y,D^3 := by simp
  rw [he]
  apply sum_le_sum
  intro x hx
  have h₀ := (mem_Icc.mp hx).2
  apply (prod_count h x).trans
  rw [show D^3=D*(D*D) by ring]
  exact Nat.mul_le_mul (hd _ (by omega)) (Nat.mul_le_mul (hd _ (by omega))
    (hd _ (by omega)))

end Hit

namespace Ranges
variable {d : Ranges} {k D : ℕ} {U : Finset Dot}

def proj (p : Dot) : Hit := ⟨p.m,p.n,p.r,p.s⟩

theorem count (h : ∀ p∈U,InRow d k p) (ho : ∀ p∈U,p.r.Coprime 2)
    (hd : Mat.tauBound (d.y+2) D) : U.card ≤ d.y*D^4 := by
  have hc : (U.image proj).card ≤ d.y*D^3 := by
    apply Hit.count _ _ hd
    · intro p hu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      have ht := (h _ hp).toValid
      exact ⟨ht.m,ht.n,ht.r,ht.s,Hit.cop (ho _ hp) (dvd_trans (dvd_mul_right ..) ht.left),ht.left⟩
    · intro p hu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      exact (h _ hp).base
  rw [show d.y*D^4=D*(d.y*D^3) by ring]
  apply image_cost U proj hc
  intro V hv he
  by_cases hn : V.Nonempty
  · obtain ⟨p,hp⟩ := hn
    apply le_trans _ (hd (p.m*p.v k+2) (Nat.add_le_add_right (h _ (hv hp)).large _))
    apply card_le_card_of_injOn Dot.t
    · intro q hq
      have hx := he p hp q hq
      simp only [proj,Hit.mk.injEq] at hx
      apply Nat.mem_divisors.mpr
      simp only [Dot.v,hx.1,hx.2.1,hx.2.2.1]
      exact ⟨dvd_trans (dvd_mul_left ..) (h _ (hv hq)).right,by omega⟩
    · intro x hx y hy ht
      have hu := he x hx y hy
      simp only [proj,Hit.mk.injEq] at hu
      exact Dot.ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 ht
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RegionControl
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
namespace Ranges

structure Plan where
  G : Grid
  Z : ℝ
  δ : ℝ
  s : ℕ
  D : ℕ
  M : ℕ
  N : ℕ
  I : ℕ
  B : ℕ
  L : ℕ

def Plan.volume (p : Plan) (d : Ranges) (k : ℕ) :=
  Lift.complexity p.G (Dot.det k) p.B p.D p.I (d.y*p.D^4)

structure Works (p : Plan) (d : Ranges) (k H : ℕ) (X h A P E : ℝ) : Prop where
  geom : Geometry d p.G X p.Z p.L
  space : d.m₀+d.hi*2^p.s≤H
  adj : p.G.admissible (Dot.det k)
  tau : Mat.tauBound (max (d.y+2) (max (p.G.need (Dot.det k)) p.M)) p.D
  base : 0≤A
  step : 0<h
  mesh : h*p.N=2*π
  delta : 0<p.δ
  size : p.δ*p.N=p.Z
  close : Narrow p.G (Dot.det k) p.B p.L h
  hi : 2*k*p.L ≤ p.I*(d.n₀*d.s₀)
  hm : (d.n₁*d.s₁)^2≤p.M
  hv : d.n₁*d.s₁*(d.s₁*p.L)≤p.M
  span : p.Z*((2^p.s:ℕ):ℝ)≤1
  total : (p.volume d k:ℝ)*flexCost p.δ h p.s p.Z A P ≤ ((2:ℝ)^p.s*E)^2

theorem Works.control {p : Plan} {d : Ranges} {k H : ℕ} {X h A P E : ℝ}
    {f : ℕ → ℕ → ℕ → Prop} (hw : Works p d k H X h A P E)
    (hk : 0<k) (hf : Encloses d f) (ho : ∀ n r s,f n r s → r.Coprime 2) :
    Hit.Control f k H d.m₁ X h A P E := by
  obtain ⟨U,hr,hu⟩ := hf.rows k
  have hc := count hu (fun a ha => ho _ _ _ ((hr _).mp ha).1.1)
    (show Mat.tauBound (d.y+2) p.D from fun n hn => hw.tau n (le_max_of_le_left hn))
  have hc' : Lift.complexity p.G (Dot.det k) p.B p.D p.I U.card ≤ p.volume d k := by
    unfold Plan.volume Lift.complexity Lift.collisionCost
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _)
  have hp : 0≤flexCost p.δ h p.s p.Z A P := by
    have := cost_nonneg hw.geom.zp.le hw.base {0} (2^p.s) P
    have := hw.step
    have := hw.delta
    unfold flexCost localCost
    positivity
  refine ⟨U,p.G,d.m₀,p.D,p.M,p.N,p.I,p.B,p.s,p.Z,p.L,p.δ,
    (Nat.le_add_right ..).trans hw.space,hr,?_,hw.adj,
    (fun n hn => hw.tau n (le_max_of_le_right hn)),hw.mesh,hw.delta,hw.size,hw.close,
    (fun a ha => hw.geom.fit (hu _ ha) hk),(fun a ha => hw.geom.level (hu _ ha) hw.hi),
    (fun a ha => (hu _ ha).size hw.hm),
    (fun a ha b hb => hw.geom.mult (hu _ ha) (hu _ hb) hw.hv),
    hw.span,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hp).trans hw.total⟩
  intro a ha
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hu _ ha).rstep) _).trans hw.space

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RegionSieve
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real ChenMoving.Box
namespace Ranges

variable {d : Ranges} {f : ℕ → ℕ → ℕ → Prop} {H : ℕ} {X : ℝ} {U : Finset Hit}

def outer (d : Ranges) (H : ℕ) := Ioc H d.m₁ ×ˢ Icc d.r₀ d.r₁

theorem Encloses.bounds (hf : Encloses d f) (hu : Hit.Family U H d.m₁ f)
    {p : Hit} (hp : p∈U) :
    p.out∈d.outer H ∧ p.n∈Icc d.n₀ d.n₁ := by
  obtain ⟨a,b,c,_⟩ := (hu p).mp hp
  have h := hf _ _ _ a
  exact ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨b,c⟩,h.2.1⟩,h.1⟩

theorem Encloses.locate (hf : Encloses d f) (hu : Hit.Family U H d.m₁ f)
    (hl : X ≤ ((H*d.n₀:ℕ):ℝ)) (hx : 0<X) (hm : log (d.y/X)<2*π) :
    Positioned (U.image Hit.prod) X d.y := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨ho,hn⟩ := hf.bounds hu hp
  obtain ⟨hg,hj⟩ := mem_Ioc.mp (mem_product.mp ho).1
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have hl' : X≤(p.prod:ℝ) :=
    hl.trans (Nat.cast_le.mpr (Nat.mul_le_mul hg.le ha))
  have hu' : p.prod≤d.y := Nat.mul_le_mul hj hb
  exact ⟨hl',hu',(log_le_log (div_pos (hx.trans_le hl') hx)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu') hx.le)).trans_lt hm⟩

theorem sieve {F : Finset ℤ} {a : ℤ → ℂ}
    {w : ℕ → ℕ → ℕ → ℂ} {u : ℕ×ℕ → ℂ} {E h A P b : ℝ} {K D N : ℕ}
    (hf : Encloses d f) (hu : Hit.Family U H d.m₁ f)
    (ho : ∀ n r s, f n r s → r.Coprime 2)
    (ht : H≤d.m₁) (hk : d.n₁ ≤ K*d.r₀)
    (hx : 0<X) (hl : X ≤ ((H*d.n₀:ℕ):ℝ)) (hm : log (d.y/X)<2*π)
    (hh : 0<h) (he : 0≤E) (hd : Mat.tauBound (d.y+2) D)
    (hb : 0<b) (hn : b*N=2*π) (hs : d.y*b<1) (hb' : b≤h)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1) (hz : ∀ y∈d.outer H,‖u y‖≤1)
    (hy : band F h) (ha : Budget F A P a)
    (hc : ∀ k∈Icc 1 K,∃ p,Works p d k H X h A P E) :
    ‖Hit.total U F a X w u‖^2 ≤ ((d.outer H).card:ℝ)*((D:ℝ)^4*(3*N*A)+2*(K*E)) := by
  apply Hit.bilinear_sieve ht hx hh he hu ho (fun _ hp => (hf.bounds hu hp).1) _
    (hf.locate hu hl hx hm) hd hb hn hs hb' hw hz hy ha
  · intro k hk
    obtain ⟨p,hp⟩ := hc k hk
    exact hp.control (mem_Icc.mp hk).1 hf ho
  · intro p hp
    have a := hf.bounds hu hp
    exact (mem_Icc.mp a.2).2.trans (hk.trans (Nat.mul_le_mul_left K
      (mem_Icc.mp (mem_product.mp a.1).2).1))

end Ranges

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EnergyRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {m n : ι → ℕ} {f : ι → ℝ} {a b : ℝ}
variable {k : ι → ℤ}

theorem Count.twice (hm : Count s m a) : Count s (fun i => 2*m i) a :=
  ((s.c 2).mul hm).adjust (zero_add _)

theorem Count.inc (hm : Count s m a) (ha : 0≤a) : Count s (fun i => m i+1) a :=
  (hm.add (s.c 1)).adjust (max_eq_left ha)

theorem Count.cube (hm : Count s m a) (ha : 0≤a) : Count s (fun i => 2*m i+1) a :=
  hm.twice.inc ha

theorem Count.sqzero (hm : Count s m 0) : Count s (fun i => m i*m i) 0 :=
  (hm.mul hm).adjust (zero_add _)

theorem Count.parallel (hk : Count s (fun i => (k i).natAbs) 0) :
    Count s (fun i => Mat.parallelCost (k i)) 0 := by
  simp only [Mat.parallelCost,Int.natAbs_mul]
  exact ((hk.sqzero.cube le_rfl).mul ((hk.sqzero.twice.cube le_rfl).mul
    (hk.sqzero.cube le_rfl))).adjust (by norm_num)

theorem off_rate {L Z D R x y : ι → ℕ}
    (hk : Count s (fun i => (k i).natAbs) 0) (hd : Count s D 0)
    (hl : Count s L (2*b-1/3)) (hz : Count s Z (1/3))
    (hr : Count s R b) (hx : Count s x (b-1/3)) (hy : Count s y (2/3-b))
    (hb : 1/3≤b) :
    Count s (fun i => Mat.offCost (k i) (L i) (Z i) (D i) (R i) (x i) (y i)) (2*b) := by
  have hp := (s.c 4).mul hk.parallel
  have hq := (((hz.log2 2).mul ((hk.mul hx).mul hy)).twice).add (hz.mul (s.c 3))
  have hq' := hq.adjust (show max (0+(0+(b-1/3)+(2/3-b))) (1/3+0)=(1:ℝ)/3 by
    rw [show (0:ℝ)+(0+(b-1/3)+(2/3-b))=1/3 by ring,max_eq_left (by linarith)])
  have ho : Count s (fun i => Mat.nonsingularCost (k i) (L i) (Z i) (D i)
      (x i) (y i)) (2*b) :=
    (((hp.mul hq').mul (hd.twice.mul (hl.cube (by linarith)))).twice).adjust (by ring)
  have hs : Count s (fun i => Mat.singularCost (x i) (R i) (y i) (D i)) (2/3) := by
    have h₀ := ((s.c 8).mul hd.twice).mul hd.twice
    have h₁ := (hx.log2 2).mul ((s.c 3).mul hr)
    exact ((h₀.mul h₁).mul ((hx.log2 2).mul hy)).adjust (by ring)
  exact (ho.add hs).adjust (max_eq_left (by linarith))

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GridRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {b d : ℝ} {k : ι → ℤ} {D : ι → ℕ}

structure GridRate (s : Scale ι) (G : ι → Grid) (b d : ℝ) : Prop where
  amp : Count s (fun i => (G i).A.natAbs) 0
  row : Count s (fun i => (G i).R.natAbs) b
  col : Count s (fun i => (G i).S.natAbs) (d-b)
  up : Count s (fun i => (G i).K.natAbs) (b-1/3)
  down : Count s (fun i => (G i).V.natAbs) (2/3-b)
  low : 1/3≤b
  mid : b≤d
  high : d<1/2

namespace GridRate

theorem top (h : GridRate s G b d) : Count s (fun i => (G i).top) b := by
  simp only [Grid.top,Int.natAbs_mul]
  exact (h.amp.mul h.row).adjust (zero_add _)

theorem label (h : GridRate s G b d) : Count s (fun i => (G i).labelBound) (d-b) := by
  simp only [Grid.labelBound,Int.natAbs_mul]
  exact (h.amp.mul h.col).adjust (zero_add _)

theorem tag (h : GridRate s G b d) : Count s (fun i => (G i).tagMax.natAbs) (2*b-1/3) := by
  simp only [Grid.tagMax,Int.natAbs_mul]
  exact ((((s.c 7).mul h.amp).mul h.row).mul h.up).adjust (by ring)

theorem size (h : GridRate s G b d) : Count s (fun i => (G i).width.natAbs) (2/3-b) := by
  have he (g : Grid) : g.width.natAbs=g.A.natAbs*(g.A.natAbs^3+10)*g.V.natAbs := by
    rw [Grid.width,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_add_of_nonneg
      (pow_nonneg g.pt.le _) (by norm_num),Int.natAbs_pow]
    rfl
  simp only [he]
  have hu := ((h.amp.pow 3).add (s.c 10)).adjust (show max ((3:ℕ)*(0:ℝ)) 0=0 by simp)
  exact ((h.amp.mul hu).mul h.down).adjust (by ring)

theorem det (h : GridRate s G b d) : Count s (fun i => (G i).detMax) (1/3) :=
  (h.up.twice.mul h.size).adjust (by ring)

theorem main (h : GridRate s G b d) (hk : Count s (fun i => (k i).natAbs) 0)
    (hd : Count s D 0) : Count s (fun i => (G i).basic (k i) (D i)) (2*b) := by
  have ho := off_rate hk hd h.tag h.det h.top h.up h.size h.low
  have hs := ((h.top.cube (by linarith only [h.low])).pow 2).adjust
    (show (2:ℕ)*b=(2:ℝ)*b by norm_num)
  exact (hs.add ho).adjust (max_self _)

theorem need (h : GridRate s G b d) (hk : Count s (fun i => (k i).natAbs) 0) :
    Count s (fun i => (G i).need (k i)) (4*b-2/3) := by
  have h₁ := (h.tag.mul (h.det.add h.tag)).add (h.det.mul hk)
  have h₂ := (h.up.mul h.size).add ((h.up.pow 2).mul hk)
  refine (h₁.maximum h₂).adjust ?_
  have := h.low
  have := h.mid
  have := h.high
  push_cast
  simp only [max_def]
  split_ifs <;> linarith

end GridRate

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CollisionRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box

variable {ι : Type*} {s : Scale ι} {G : ι → Grid} {b d : ℝ} {k : ι → ℤ} {D B I Y : ι → ℕ}

namespace GridRate

theorem bound (h : GridRate s G b d) (hk : Count s (fun i => (k i).natAbs) 0)
    (hd : Count s D 0) (hb : Count s B 0) :
    Count s (fun i => (G i).gridCost (k i) (D i) ((k i).natAbs*(B i+1)) (B i)) (2*d) := by
  have ht := (hk.mul (hb.inc le_rfl)).adjust (zero_add _)
  have hf := ((h.label.cube (sub_nonneg.mpr h.mid)).mul (ht.cube le_rfl)).pow 2
  have hs := (hb.cube le_rfl).pow 3
  exact ((hf.mul (h.main hk hd)).mul hs).adjust (by push_cast;ring)

theorem complexity (h : GridRate s G b d) (hk : Count s (fun i => (k i).natAbs) 0)
    (hd : Count s D 0) (hb : Count s B 0) (hi : Count s I (1-2*d)) (hy : Count s Y 1) :
    Count s (fun i => Lift.complexity (G i) (k i) (B i) (D i) (I i) (Y i)) (1+d-b) := by
  have hq : Count s (fun i => Lift.enlarge (G i) (B i)) 0 :=
    (hb.mul h.amp).adjust (zero_add _)
  have hx := h.bound hk hd hq
  have hl := ((hd.twice.mul hd.twice).mul hy).adjust
    (show (0:ℝ)+0+1=1 by norm_num)
  have hr := (((hi.cube (by linarith only [h.high])).mul hd.twice).mul
    (hq.cube le_rfl)).mul hx
  have hr' := hr.adjust (show 1-2*d+0+0+2*d=1 by ring)
  exact ((h.label.cube (sub_nonneg.mpr h.mid)).mul ((hl.add hr').adjust
    (max_self _))).adjust (by ring)

end GridRate

theorem volume_rate {p : ι → Ranges.Plan} {r : ι → Ranges} {t : ι → ℕ}
    (hg : GridRate s (fun i => (p i).G) b d)
    (hk : Count s t 0) (hd : Count s (fun i => (p i).D) 0)
    (hb : Count s (fun i => (p i).B) 0) (hi : Count s (fun i => (p i).I) (1-2*d))
    (hy : Count s (fun i => (r i).y) 1) :
    Count s (fun i => (p i).volume (r i) (t i)) (1+d-b) := by
  have ht : Count s (fun i => (Dot.det (t i)).natAbs) 0 := by
    simp only [Dot.det,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact hk.twice
  have hu := (hy.mul (hd.pow 4)).adjust (show (1:ℝ)+(4:ℕ)*(0:ℝ)=1 by ring)
  exact hg.complexity ht hd hb hi hu

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CostRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
variable {ι : Type*} {s : Scale ι} {J t : ι → ℕ}
  {Z δ h A P : ι → ℝ} {j u : ℝ}

theorem singleton_cost (hj : Count s J j)
    (hz : Rate s Z (-j)) (ha : Rate s A 0) (hp : Rate s P (-u)) :
    Rate s (fun i => cost {0} (J i) (Z i) (A i) (P i)) (-min j (2*u)) := by
  simp only [cost,card_singleton,Nat.cast_one,one_mul,mul_one]
  have hl := (hz.mul (ha.pow 2)).adjust (show -j+(2:ℕ)*(0:ℝ)=-j by ring)
  have hr := (((hp.pow 2).mul ha).smul (show (0:ℝ)<2*π by positivity)).smul
    (show (0:ℝ)<4 by norm_num)
  have hq := (hr.mul (hj.harmonic.smul (by norm_num : (0:ℝ)<2))).adjust
    (show (2:ℕ)*(-u)+0+0=-(2*u) by push_cast;ring)
  exact ((hl.add hq).smul (show (0:ℝ)<(2*π)^2 by positivity)).adjust (by simp only [min_def,max_def];split_ifs <;> linarith)

theorem flex_rate (hj : Count s (fun i => 2^(t i)) j) (hz : Rate s Z (-j))
    (hd : Rate s δ (-j-1/3)) (hh : Rate s h (-(1/3))) (ha : Rate s A 0)
    (hp : Rate s P (-u)) :
    Rate s (fun i => flexCost (δ i) (h i) (t i) (Z i) (A i) (P i))
      (1+2*j-min j (2*u)) := by
  have ht : Rate s (fun i => (t i:ℝ)+1) 0 := by
    simpa only [Nat.log_pow (by decide : 1<2),Nat.cast_add,Nat.cast_one] using
      (hj.log2 1).rate
  have hw : Rate s (fun i => (2:ℝ)^(t i)) j := by simpa using hj.rate
  have hc := (singleton_cost hj hz ha hp).smul (show (0:ℝ)<54 by norm_num)
  have hm := hc.div (hd.mul (hh.pow 2))
  have hq := (ht.pow 2).mul (s.fixed (by norm_num : (0:ℝ)<4))
  exact ((hm.mul hw).mul hq).adjust (by push_cast;ring)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ExponentGain
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
variable {ι : Type*} {s : Scale ι} {p : ι → Ranges.Plan} {r : ι → Ranges}
  {t : ι → ℕ} {h A P E : ι → ℝ} {b d u e : ℝ}

structure Nominal (s : Scale ι) (p : ι → Ranges.Plan) (b d : ℝ) : Prop where
  grid : GridRate s (fun i => (p i).G) b d
  div : Count s (fun i => (p i).D) 0
  close : Count s (fun i => (p i).B) 0
  length : Count s (fun i => (p i).I) (1-2*d)
  span : Count s (fun i => 2^(p i).s) (1-2*d)
  upper : Rate s (fun i => (p i).Z) (-(1-2*d))
  delta : Rate s (fun i => (p i).δ) (-(1-2*d)-1/3)

def gap (b d u : ℝ) := (min (1-2*d) (2*u) - (d-b))/2

theorem gap_pos (h₁ : d<(1+b)/3) (h₂ : (d-b)/2<u) : 0<gap b d u := by
  unfold gap
  have : d-b< min (1-2*d) (2*u) := lt_min (by linarith) (by linarith)
  linarith

theorem Nominal.gain (hn : Nominal s p b d) (ht : Count s t 0)
    (hr : Count s (fun i => (r i).y) 1) (hh : Rate s h (-(1/3)))
    (ha : Rate s A 0) (hp : Rate s P (-u)) (he : Rate s E (1-e))
    (hx : e<gap b d u) :
    ∀ᶠ i in s.l, ((p i).volume (r i) (t i):ℝ)*
      flexCost (p i).δ (h i) (p i).s (p i).Z (A i) (P i) ≤ ((2:ℝ)^(p i).s*E i)^2 := by
  have hv := volume_rate hn.grid ht hn.div hn.close hn.length hr
  have hf := flex_rate hn.span hn.upper hn.delta hh ha hp
  have hj : Rate s (fun i => (2:ℝ)^(p i).s) (1-2*d) := by simpa using hn.span.rate
  have hq := (hj.mul he).pow 2
  apply Eventually.mono ((hv.rate.mul hf).lt hq ?_) (fun _ h => le_of_lt h)
  unfold gap at hx
  push_cast
  linarith only [hx]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TauRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box

def tau (n : ℕ) := (range (n+1)).sup (fun m => m.divisors.card)

theorem tau_bound (n : ℕ) : Mat.tauBound n (tau n) := by
  intro m hm
  exact le_sup (f:=fun m : ℕ => m.divisors.card) (mem_range.mpr (by omega))

theorem tau_one {n : ℕ} (hn : 0<n) : 1≤tau n := by
  simpa using tau_bound n 1 hn

theorem tau_small {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, (tau n:ℝ) ≤ C * (n : ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := GoldbachPolynomialDivisors.divisor_bound he
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨x,hx,heq⟩ := exists_mem_eq_sup (s:=range (n+1)) (by simp)
    (fun m : ℕ => m.divisors.card)
  unfold tau
  rw [heq]
  by_cases hx' : x=0
  · simp [hx']
    positivity
  have hu : x≤n := Nat.le_of_lt_succ (mem_range.mp hx)
  exact (h x (Nat.pos_of_ne_zero hx')).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hu) he.le) hC.le)

variable {ι : Type*} {s : Scale ι} {m n : ι → ℕ} {f : ι → ℝ} {a b : ℝ}

theorem Count.tau_rate (hn : Count s n a) : Count s (fun i => tau (n i)) 0 := by
  have hp : ∀ᶠ i in s.l,1≤(tau (n i):ℝ) := by
    filter_upwards [hn.pos] with i h using by exact_mod_cast tau_one h
  refine ⟨hp.mono fun _ h => zero_lt_one.trans_le h,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    filter_upwards [s.high,hp] with i hi ht
    exact hx.trans_le (div_nonneg (log_nonneg ht) (log_pos hi).le)
  intro x hx
  let ε := x/(|a|+1)
  have he : 0<ε := by unfold ε;positivity
  have ht : ε*a<x := by
    rw [show ε=x/(|a|+1) from rfl,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith only [le_abs_self a]) hx
  obtain ⟨C,hc,hb⟩ := tau_small he
  have hw := ((hn.rate.real ε).smul hc).lim.eventually (gt_mem_nhds ht)
  filter_upwards [hw,hp,s.high] with i h h₁ h₂
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (log_le_log (zero_lt_one.trans_le h₁) (hb _)) (log_pos h₂).le) h

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoundRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
variable {ι : Type*} {s : Scale ι} {m n : ι → ℕ} {f : ι → ℝ} {a b : ℝ}

theorem Count.div (hm : Count s m a) (hn : Count s n b)
    (h : b<a) : Count s (fun i => m i / n i) (a-b) := by
  have ht := hm.rate.div hn.rate
  have he := ht.floor ((ht.grow (sub_pos.mpr h)).eventually (eventually_ge_atTop 1))
  apply he.equiv
  filter_upwards [hn.pos] with i hi
  exact Nat.floor_div_eq_div _ _

theorem Count.dyadic (hm : Count s m a) :
    Count s (fun i => 2^Nat.log 2 (m i)) a := by
  apply (hm.rate.smul (show (0:ℝ)<1/2 by norm_num)).squeeze hm.rate
  · exact Eventually.of_forall fun i => by
      have hu := Nat.lt_pow_succ_log_self (by decide : 1<2) (m i)
      rw [pow_succ] at hu
      have hp : (m i:ℝ) < ((2^Nat.log 2 (m i):ℕ):ℝ)*2 := by exact_mod_cast hu
      linarith
  · filter_upwards [hm.pos] with i hi using Nat.cast_le.mpr (Nat.pow_log_le_self _ hi.ne')

theorem Rate.integer (hf : Rate s f a) (ha : 0≤a) :
    Count s (fun i => ⌈f i+1⌉₊) a := by
  have h₁ := (hf.add (s.fixed (by norm_num : (0:ℝ)<1))).adjust (max_eq_left ha)
  apply h₁.ceil
  filter_upwards [hf.pos] with i hi using by linarith

theorem ceil_large (x : ℝ) : x ≤ (⌈x+1⌉₊:ℝ) := (le_add_of_nonneg_right zero_le_one).trans
  (Nat.le_ceil _)

theorem Count.le (hm : Count s m a) (hn : Count s n b) (hab : a<b) : ∀ᶠ i in s.l,m i≤n i :=
  (hm.lt hn hab).mono fun _ h => h.le

end ChenMoving.Mellin
end
end
