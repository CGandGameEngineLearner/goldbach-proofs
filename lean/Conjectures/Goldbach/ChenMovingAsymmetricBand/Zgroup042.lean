import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup041

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackRegion
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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
  exact (Nat.sub_le ..).trans ((Nat.le_add_right ..).trans ((Nat.add_le_add_right hp.base 2).trans (e.length.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (mem_Icc.mp hp.rIn).1 (mem_Icc.mp hp.sIn).1)))))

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ)≤2),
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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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
      exact ⟨ht.m,ht.n,ht.r,ht.s,Hit.cop (ho _ hp) (dvd_trans (dvd_mul_right ..) ht.left) ht.big,ht.left,ht.thick⟩
    · intro p hu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      exact (h _ hp).base
  rw [show d.y*D^4=D*(d.y*D^3) by ring]
  apply image_cost U proj hc
  intro V hv he
  by_cases hn : V.Nonempty
  · obtain ⟨p,hp⟩ := hn
    apply le_trans _ (hd (p.m*p.v k-2) ((Nat.sub_le ..).trans ((h _ (hv hp)).large.trans (Nat.le_add_right ..))))
    apply card_le_card_of_injOn Dot.t
    · intro q hq
      have hx := he p hp q hq
      simp only [proj,Hit.mk.injEq] at hx
      apply Nat.mem_divisors.mpr
      simp only [Dot.v,hx.1,hx.2.1,hx.2.2.1]
      exact ⟨dvd_trans (dvd_mul_left ..) (h _ (hv hq)).right,(Nat.sub_pos_of_lt (h _ (hv hq)).toValid.bigger).ne'⟩
    · intro x hx y hy ht
      have hu := he x hx y hy
      simp only [proj,Hit.mk.injEq] at hu
      exact Dot.ext hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 ht
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Ranges

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end
end
