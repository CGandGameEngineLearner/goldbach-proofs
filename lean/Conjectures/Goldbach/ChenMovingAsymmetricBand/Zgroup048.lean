import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup047

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackSave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}

def innerL (r : Ranges) := 1/r.span-1
def innerB (r : Ranges) (J : ℕ) (X : ℝ) := 2*Bal.amp r X 0/r.span + J
def meshWidth (r : Ranges) (X b : ℝ) := Single.tolerance (Bal.amp r X 0) b

structure Plan (r : Ranges) (H J N K T Q Q' l : ℕ)
    (X L h δ b E E' : ℝ) : Prop extends Site r J H X where
  npos : 0<r.n₀
  xpos : 1<X
  nbound : (r.n₁:ℝ)≤X
  rbound : ((r.r₁*(r.stepK+1):ℕ):ℝ)≤X
  Jpos : 0<J
  Kpos : 0<K
  Tpos : 0<T
  Llarge : log X≤L
  Lgrid : L*Arc.step K=h
  hpos : 0<h
  hgrid : h*N=2*π
  halign : h≤log 2
  hband : h≤b
  dpos : 0<δ
  dgrid : δ*N=r.span
  small : δ≤r.span/(2*Bal.amp r X 0)
  sp : r.span<1
  Tbig : 2*r.n₁≤T*r.r₀*(l+1)
  Thin : Bal.Thin r (meshWidth r X b)
  inPos : 0≤E
  outPos : 0≤E'
  inWave : ∀ m : ℤ,(Q:ℤ)< |m| → b*|(m:ℝ)|≤2 →
    Van.Estimate (innerL r) (innerB r J X) (|(m:ℝ)|/(2*π)) E
  outWave : Arc.good Q' K (Ioc l r.stepK) (bandShift L) E'

def sites (r : Ranges) := r.y*(tau (r.y+2))^4
def density (r : Ranges) (X b : ℝ) := sites r + Bal.cost r (meshWidth r X b)

variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem lpos : 0<L := (log_pos s.xpos).trans_le s.Llarge

theorem geometry : Single.Geo r X r.span (Bal.amp r X 0) := geo s.toSite s.npos

theorem config (ha : Budget F A P a) (hb : band F b) : Setting F a J N h δ r.span A P := by
  have hp := s.size
  refine ⟨s.hpos,s.hgrid,s.dpos,s.dgrid,?_,coarsen hb s.hband,ha⟩
  rw [Ranges.span,div_mul_eq_mul_div,div_le_one (by positivity : (0:ℝ)<r.m₀)]
  exact_mod_cast s.short

theorem rangeWide : 2*log X<h*(4*K:ℕ) := by
  have hp := s.Kpos
  have he : h*(4*K:ℕ)=L*(2*π) := by
    rw [←s.Lgrid,Arc.step];push_cast;field_simp
  rw [he,mul_comm (2:ℝ)]
  exact (mul_le_mul_of_nonneg_right s.Llarge (by norm_num : (0:ℝ)≤2)).trans_lt
    (mul_lt_mul_of_pos_left (by linarith [pi_gt_three]) s.lpos)

end Plan

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}
variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem wp (hp : r.InRow 0 p) : 0≤locW (log X) p := by
  have hx := s.pos
  have hn := hp.n
  have hr := hp.r
  rw [locW,←log_mul hx.ne' (by positivity),←mul_div_assoc]
  apply log_nonneg
  rw [one_le_div (by positivity)]
  have hl : (p.n:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hp.nIn).2).trans s.nbound
  exact hl.trans (le_mul_of_one_le_right hx.le (by exact_mod_cast hr))

theorem wide (hp : r.InRow 0 p) (hk : k≤r.stepK) :
    bump (locW (log X) p) k<h*(4*K:ℕ) := by
  apply lt_of_le_of_lt _ s.rangeWide
  have hn := hp.n
  have hr := hp.r
  rw [bump,locW,two_mul,add_assoc,←log_mul (by positivity) (by positivity)]
  apply add_le_add le_rfl
  apply log_le_log (by positivity)
  rw [div_mul_eq_mul_div]
  refine (div_le_self (by positivity) (show 1≤(p.n:ℝ) by exact_mod_cast hn)).trans ?_
  exact le_trans (by exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hp.rIn).2 (Nat.succ_le_succ hk))
    s.rbound

theorem lower (hp : r.InRow 0 p) (hk : l<k) :
    log X-log T+h≤bump (locW (log X) p) k := by
  have ht := s.Tpos
  have hn := hp.n
  have hr := hp.r
  have hc : 2*p.n≤T*p.r*(k+1) :=
    (Nat.mul_le_mul_left _ (mem_Icc.mp hp.nIn).2).trans (s.Tbig.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Icc.mp hp.rIn).1) (Nat.succ_le_succ hk.le)))
  have hm : log 2≤ log T + (log ((p.r:ℝ)/p.n)+log (k+1:ℕ)) := by
    rw [←log_mul (by positivity) (by positivity),←log_mul (by positivity) (by positivity)]
    apply log_le_log (by norm_num)
    rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity),←mul_assoc]
    exact_mod_cast hc
  unfold bump locW
  linarith only [hm,s.halign]

theorem frame (hu : ∀ p∈U,r.InRow 0 p) :
    Frame U (Ioc l r.stepK) (locX X) locZ (locW (log X)) N K T h δ (log X) L := by
  refine ⟨s.Kpos,s.Tpos,s.lpos,s.Lgrid,?_,?_,fun p hp => (s.toSite.loc (hu p hp)).1,
    fun p hp => s.wp (hu p hp),?_,fun p hp k hk => s.lower (hu p hp) (mem_Ioc.mp hk).1⟩
  · intro p hp
    have hz := s.geometry.z (hu p hp)
    have hx := s.toSite.loc (hu p hp)
    exact mem_product.mpr ⟨floor_range hz.1.le s.dpos (hz.2.1.trans_eq s.dgrid.symm),
      floor_range hx.1 s.hpos (hx.2.trans_eq s.hgrid.symm)⟩
  · intro p hp
    refine floor_range (s.wp (hu p hp)) s.hpos ?_
    simpa [bump] using s.wide (hu p hp) (Nat.zero_le r.stepK)
  · intro p hp k hk
    have hw := s.wp (hu p hp)
    exact floor_range (add_nonneg hw (log_nonneg (by exact_mod_cast Nat.succ_pos k)))
      s.hpos (s.wide (hu p hp) (mem_Ioc.mp hk).2)

end Plan
end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}
variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem zrange (hp : r.InRow 0 p) :
    r.span/(2*Bal.amp r X 0)≤δ*ix δ (locZ p) ∧ δ*ix δ (locZ p)<r.span := by
  obtain ⟨ha,hb,hc⟩ := s.geometry.z hp
  change 0<locZ p at ha
  have hm : locZ p∈slot δ (ix δ (locZ p)) := floor_mem ha.le s.dpos
  refine ⟨?_,hm.1.trans_lt hb⟩
  have ht := hm.2
  push_cast at ht
  have h₀ : 0<Bal.amp r X 0 := zero_lt_one.trans_le s.geometry.amp
  have he : 2*(r.span/(2*Bal.amp r X 0))≤locZ p := by
    rw [←mul_div_assoc,show 2*r.span/(2*Bal.amp r X 0) = r.span/Bal.amp r X 0 by field_simp]
    exact (div_le_iff₀ h₀).mpr (by rw [mul_comm];exact hc)
  linarith only [he,s.small,ht]

theorem inner (hp : r.InRow 0 p) (hb : band F b) :
    Gram.Sparse F Q J (move (δ*ix δ (locZ p))) E := by
  let z : ℝ := δ*ix δ (locZ p)
  obtain ⟨hz,hz'⟩ := s.zrange hp
  have hA := zero_lt_one.trans_le s.geometry.amp
  have hZ := s.geometry.zp
  have hp : 0<z := lt_of_lt_of_le (by positivity) hz
  have h₀ : innerL r≤1/z-1 := sub_le_sub_right
    (one_div_le_one_div_of_le hp hz'.le) _
  have h₁ : 1/z-1+J≤ innerB r J X := by
    have ht := one_div_le_one_div_of_le (by positivity : 0<r.span/(2*Bal.amp r X 0)) hz
    rw [one_div,one_div,inv_div] at ht
    unfold innerB
    rw [one_div]
    exact add_le_add ((sub_le_self _ zero_le_one).trans ht) le_rfl
  refine Gram.from_wave hp (hz'.trans s.sp) h₀ h₁ ?_
  intro m hm n hn h
  apply s.inWave _ h
  have hh := s.hpos.trans_le s.hband
  rw [Int.cast_sub]
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) hh.le).trans
  rw [mul_add]
  linarith only [hb _ hm,hb _ hn]

theorem pair (hu : ∀ p∈U,r.InRow 0 p) (hs : U.card ≤ sites r) :
    (pairs U (cell h δ (locX X) locZ (locW (log X)))).card≤density r X b := by
  have ha := zero_lt_one.trans_le s.geometry.amp
  have hb : Single.tolerance (Bal.amp r X 0) h≤ meshWidth r X b := by
    unfold meshWidth Single.tolerance
    gcongr
    exact s.hband
  exact (pair_bound s.geometry hu s.hpos s.dpos (mesh s.hgrid s.dpos s.dgrid)
    (fun p hp => s.wp (hu p hp)) hb s.Thin).trans (Nat.add_le_add hs le_rfl)

end Plan
end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}

def baseTrace (r : Ranges) (J N : ℕ) (h A : ℝ) := (J:ℝ)*tax (2*r.y) (mult r) N h A
def shiftedLoss (r : Ranges) (J N : ℕ) (S : Finset ℕ) (h b A : ℝ) :=
  (J:ℝ)*loss (2*r.y) (mult r*S.card) N h b A

def charges (r : Ranges) (N K T Q Q' J : ℕ) (S : Finset ℕ)
    (X h δ b A P E E' : ℝ) :=
  (budget N K T Q Q' J S h δ r.span A P E E' (density r X b) (sites r)
    (baseTrace r J N h A) + shiftedLoss r J N S h b A)/J

variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem model (hv : Rows r f V) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (ha : Budget F A P a) (hb : band F b) :
    Model F a (V 0) (Ioc l r.stepK) (locX X) locZ (locW (log X)) J N K T Q Q'
      h δ (log X) L r.span A P E E' (density r X b) (sites r) (baseTrace r J N h A) := by
  have hc : (V 0).card ≤ sites r := Ranges.count (hv.info 0)
    (fun p hp => ho _ _ _ ((hv.rows 0 p).mp hp).1.1) (tau_bound _)
  exact ⟨s.frame (hv.info 0), s.config ha hb,s.Jpos,s.outWave,s.outPos,s.inPos,
    fun _ hp => s.inner (hv.info _ _ hp) hb,
    Nat.cast_le.mpr (s.pair (hv.info 0) hc),Nat.cast_le.mpr hc,
    trace_bound (s.config ha hb) (fun _ hp => (s.toSite.loc (hv.info 0 _ hp)).1)
      (fun _ hp => (s.geometry.z (hv.info 0 _ hp)).1.le)
      (s.toSite.trace_cloud (hv.info 0))⟩

theorem layers (hen : r.Encloses f) (hf : Hit.Family R H r.m₁ f)
    (ho : ∀ n r s, f n r s → r.Coprime 2) (ht : H≤r.m₁)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (ha : Budget F A P a) (hb : band F b) :
    (∑ k∈Ioc l r.stepK,‖Hit.layerSum R F a X w (k+1)‖) ≤
      charges r N K T Q Q' J (Ioc l r.stepK) X h δ b A P E E' := by
  choose V hv hr using hen.rows
  have hu : Rows r f V := ⟨hv,hr⟩
  let S := Ioc l r.stepK
  have he := (s.model hu ho ha hb).reduce (hu.sub s.flat S)
    (fun _ hp => (s.geometry.z (hr 0 _ hp)).1.le) (s.toSite.clouds hu S (log X))
    hb s.hband (l:=fun p => Dot.cutoff J H p.1) (r:=fun p => Dot.cutoff J r.m₁ p.1)
    (fun _ _ => Dot.cutoff_mono ht _ _) (fun _ _ => Dot.cutoff_le ..)
  have hj := s.Jpos
  rw [charges,le_div_iff₀ (by positivity : (0:ℝ)<J),mul_comm]
  exact (shifted s.toSite hu hf ho hw F a (log X) S).trans he

end Plan

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box Hit

theorem split {K l : ℕ} {B E : ℝ} (f : ℕ → ℂ)
    (hs : ∀ k,‖f k‖≤B) (hl : (∑ k∈Ioc l K,‖f (k+1)‖)≤E) :
    ‖∑ k∈Icc 1 K,f k‖ ≤ ((l+1:ℕ):ℝ)*B + E := by
  have he : ∑ k∈Icc 1 K,f k = ∑ k∈range K,f (k+1) := by
    refine sum_bij' (fun k _ => k-1) (fun k _ => k+1) ?_ ?_ ?_ ?_ ?_
    all_goals intro k hk; simp only [mem_range,mem_Icc] at *;first | omega | rw [Nat.sub_add_cancel hk.1]
  rw [he]
  apply (norm_sum_le ..).trans
  have h₁ : range K ⊆ range (l+1) ∪ Ioc l K := by
    intro k hk;simp only [mem_range,mem_union,mem_Ioc] at *;omega
  have hd : Disjoint (range (l+1)) (Ioc l K) := by
    apply disjoint_left.mpr; intro k hk h';simp only [mem_range,mem_Ioc] at *;omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => norm_nonneg _))
  rw [sum_union hd]
  exact add_le_add ((sum_le_sum fun k _ => hs _).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])) hl

def bill (r : Ranges) (l : ℕ) (A E : ℝ) :=
  let B := (tau (r.y+2):ℝ)^3*(3*((10*r.y:ℕ):ℝ)*A)
  (tau (r.y+2):ℝ)*B+2*(((l+1:ℕ):ℝ)*B+E)

theorem estimate {U : Finset Hit} {r : Ranges} {H L : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X A E : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} {u : ℕ×ℕ → ℂ}
    (h : Family U H r.m₁ f) (hb : r.Encloses f) (hr : Bal.Unit r)
    (hw : ∀ p∈U,‖w p.n p.r p.s‖≤1) (hu : ∀ y∈r.outer H,‖u y‖≤1)
    (hp : Positioned (U.image Hit.prod) X r.y)
    (ha : bulk F a X U≤3*((10*r.y:ℕ):ℝ)*A)
    (hl : (∑ k∈Ioc L r.stepK,‖layerSum U F a X w (k+1)‖) ≤ E) :
    ‖Hit.total U F a X w u‖^2 ≤ ((r.outer H).card:ℝ)*bill r L A E := by
  have hg (p) (h' : p∈U) := h.good h'
  have hd := tau_bound (r.y+2)
  have hx (p) (hp' : p∈U) := (hp _ (mem_image_of_mem Hit.prod hp')).2.1
  have ho (p) (hp : p∈U) := (hb.bounds h hp).1
  have hK (p) (hp : p∈U) : p.n≤r.stepK*p.r := by
    have a := hb.bounds h hp
    exact (mem_Icc.mp a.2).2.trans (r.stepK_ok.trans (Nat.mul_le_mul_left _
      (mem_Icc.mp (mem_product.mp a.1).2).1))
  have hi := (inner_cost hg hx hd hw).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  apply (bilinear (g:=Hit.n) ho (inner F a X w) u hu
    (diag_count hg (fun p hp => Nat.add_le_add_right (hx p hp) 2) hd)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) ?_
  rw [h.off_eq hK]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact split (layerSum U F a X w)
    (fun k => (Bal.layer_small hr h hb k _).trans hi) hl

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge
open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}
variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem save {ξ : ℝ} (hy : 0<r.y) (hb : 0<fine r) (hfb : fine r ≤ b)
    (htax : ((r.outer H).card:ℝ)*bill r l A
      (charges r N K T Q Q' J (Ioc l r.stepK) X h δ b A P E E') ≤ (X^(1-ξ/4))^2) :
    Saving r H X b A P ξ := by
  intro U F a w z f hen hf ho ht hw hz hw' ha
  have hx := s.pos
  have hlo := s.fit.lowM
  have hl : X ≤ ((H*r.n₀:ℕ):ℝ) := s.fit.low.trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
  have hj : fine r*((10*r.y:ℕ):ℝ)=2*π := div_mul_cancel₀ _ (by positivity)
  have hp := hen.locate hf hl hx s.fit.log
  have ha' := coarsen hw' hfb
  have hd' : Hit.bulk F a X U ≤ 3*((10*r.y:ℕ):ℝ)*A :=
    (hp.cost hx hb hj (fine_size hy) ha' a).trans
      (mul_le_mul_of_nonneg_left ha.l2 (by positivity))
  have hi := estimate hf hen s.flat (fun p h => hw _ _ _ ((hf p).mp h).1) hz
    hp hd' (s.layers hen hf ho ht hw ha hw')
  exact le_of_sq_le_sq (hi.trans htax) (by positivity)

end Plan
end Edge

end ChenMoving.Mellin.Back
end
end
