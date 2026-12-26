import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup016

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatBill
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

namespace Form

theorem divisors_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => divisors (r i) (w i)) 0 := by
  have hl := hr.lab_rate hw
  have hz := hr.det_rate hw
  have hx := hr.top_rate hw
  have hy := hr.bot_rate hw
  have hk : Count s (fun _ => (-2:ℤ).natAbs) 0 := s.c 2
  have hc := (hl.mul (hz.add hl)).add (hz.mul hk)
  have ht := (hx.mul hy).add ((hx.pow 2).mul hk)
  exact (hc.maximum ht).tau_rate

theorem cost_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => cost (r i) (w i)) (1+b-d) := by
  have hl := hr.lab_rate hw
  have hz := hr.det_rate hw
  have hx := hr.top_rate hw
  have hy := hr.bot_rate hw
  have hd := hr.divisors_rate hw
  have hk : Count s (fun _ => (-2:ℤ).natAbs) 0 := s.c 2
  have hp := (s.c 4).mul (s.c (Mat.parallelCost (-2)))
  have hq := (((hz.log2 2).mul ((hk.mul hx).mul hy)).twice).add (hz.mul (s.c 3))
  have hq' := hq.adjust (show max (0+(0+(b-1/3)+(2/3-d))) (1/3+0)=1/3+b-d by
    rw [max_eq_left (by linarith only [hr.mid])]; ring)
  have ho := (((hp.mul hq').mul (hd.twice.mul (hl.cube (by norm_num)))).twice).adjust
    (show 0+0+(1/3+b-d)+(0+2/3)=1+b-d by ring)
  have h₀ := ((s.c 8).mul hd.twice).mul hd.twice
  have h₁ := (hx.log2 2).mul ((s.c 3).mul hr.n₁)
  have hs := ((h₀.mul h₁).mul ((hx.log2 2).mul hy)).adjust
    (show 0+0+0+(0+(0+b))+(0+(2/3-d))=2/3+b-d by ring)
  exact (ho.add hs).adjust (max_eq_left (by linarith))

theorem volume_rate (hr : Form s r b d) (hk : Count s k (b-d))
    (hh : Rate s h (-(1/3))) :
    Count s (fun i => volume (r i) (s.X i) (h i) (k i)) (1+b-d) := by
  have ht := (hr.y.add (s.c 2)).tau_rate
  have hu : Count s (fun i => (r i).y*tau ((r i).y+2)^4) 1 :=
    (hr.y.mul (ht.pow 4)).adjust (by norm_num)
  exact (hu.add (hr.cost_rate (hr.width_rate hk hh))).adjust
    (max_eq_right (by linarith only [hr.mid]))
end Form

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatGain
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

def gap (b d u : ℝ) := (min (1-b-d) (2*u) - (b-d))/2

theorem gap_pos (h₁ : b<1/2) (h₂ : (b-d)/2<u) : 0<gap b d u := by
  unfold gap
  have : b-d< min (1-b-d) (2*u) := lt_min (by linarith) (by linarith)
  linarith

theorem Form.gain (hr : Form s r b d) (hk : Count s k (b-d)) (hn : Count s N (1/3))
    (hh : Rate s h (-(1/3))) (ha : Rate s A 0) (hp : Rate s P (-u))
    (he : Rate s E (1-e)) (hx : e<gap b d u) :
    ∀ᶠ i in s.l,Fits (r i) (k i) (N i) (s.X i) (h i) (A i) (P i) (E i) := by
  have hv := hr.volume_rate hk hh
  have hf := flex_rate hr.depth hr.span (hr.span.div hn.rate) hh ha hp
  have hj : Rate s (fun i => (2:ℝ)^(r i).depth) (1-b-d) := by simpa using hr.depth.rate
  have hq := (hj.mul he).pow 2
  have hi : 1+b-d+(1+2*(1-b-d)-min (1-b-d) (2*u)) < (2:ℕ)*((1-b-d)+(1-e)) := by
    unfold gap at hx
    push_cast
    linarith only [hx]
  filter_upwards [hr.thin (hr.width_rate hk hh), (hv.rate.mul hf).lt hq (by
    push_cast at hi ⊢;linarith only [hi])] with i ht hu
  exact ⟨ht,hu.le⟩

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatTest
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
structure Check (x : TestCase) (ε b d u e : ℝ) : Prop where
  m₀ : Near x.X ε x.r.m₀ (1-b)
  m₁ : Near x.X ε x.r.m₁ (1-b)
  n₀ : Near x.X ε x.r.n₀ b
  n₁ : Near x.X ε x.r.n₁ b
  r₀ : Near x.X ε x.r.r₀ d
  r₁ : Near x.X ε x.r.r₁ d
  unit : Unit x.r
  location : x.r.Positioned x.H x.X
  mesh : x.h*x.N=2*π
  inverse : Near x.X ε x.h (-(1/3))
  gridN : Near x.X ε x.N (1/3)
  shifts : Near x.X ε x.K (b-d)
  l2 : Near x.X ε x.A 0
  peak : Near x.X ε x.P (-u)
  cost : Near x.X ε x.E (1-e)

def valid (x : TestCase) := Fits x.r x.K x.N x.X x.h x.A x.P x.E

variable {ι : Type*} {s : Scale ι} {ε : ι → ℝ} {b d u e : ℝ}

theorem eventual_fit {x : ι → TestCase} {l : Filter ι} (hx : Tendsto (fun i => (x i).X) l atTop)
    (he : Tendsto ε l (𝓝 0)) (ht : ∀ i,Check (x i) (ε i) b d u e)
    (hb : 1/3≤d) (hd : d<b) (hd' : b<1/2) (hg : e<gap b d u) :
    ∀ᶠ i in l,valid (x i) := by
  let S : Scale ι := ⟨l,_,hx⟩
  have h {f : ι → ℝ} {c : ℝ} (hf : ∀ i, Near (x i).X (ε i) (f i) c) : Rate S f c :=
    rate_of_near he hf
  have hr : Form S (fun i => (x i).r) b d :=
    ⟨h (fun i => (ht i).m₀),h (fun i => (ht i).m₁),
      h (fun i => (ht i).n₀),h (fun i => (ht i).n₁),
      h (fun i => (ht i).r₀),h (fun i => (ht i).r₁),
      Eventually.of_forall (fun i => (ht i).unit),hb,hd,hd'.le⟩
  exact hr.gain (k:=fun i => (x i).K) (N:=fun i => (x i).N)
    (h (fun i => (ht i).shifts)) (h (fun i => (ht i).gridN))
    (h (fun i => (ht i).inverse)) (h (fun i => (ht i).l2))
    (h (fun i => (ht i).peak)) (h (fun i => (ht i).cost)) hg

theorem uniform_fit (hb : 1/3≤d) (hd : d<b) (hd' : b<1/2) (hg : e<gap b d u) :
    ∃ ε : ℝ,0<ε ∧ ∃ Y : ℝ,∀ x : TestCase,Y≤x.X → Check x ε b d u e → valid x := by
  by_contra! h
  choose x hx ht hn using fun n : ℕ =>
    h (1/((n:ℝ)+1)) (by positivity) (n:ℝ)
  have hu : Tendsto (fun n => (x n).X) atTop atTop := tendsto_atTop_mono hx
    tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  obtain ⟨n,hk⟩ := (eventual_fit hu hw ht hb hd hd' hg).exists
  exact hn n hk



end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatSmall
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
open Hit
variable {U : Finset Hit} {r : Ranges} {H k : ℕ} {f : ℕ → ℕ → ℕ → Prop}

theorem layer_desc (hu : Unit r) (hf : Family U H r.m₁ f) (hb : r.Encloses f)
    {p : Hit×Hit} (hp : p∈Hit.layer U k) :
    p.1∈U ∧ p.2∈U ∧ p.1.m=p.2.m ∧ p.1.r=p.2.r ∧ p.1.s=1 ∧ p.2.s=1 ∧
      p.2.n=p.1.n+k*p.1.r := by
  obtain ⟨hh,he⟩ := mem_filter.mp hp
  obtain ⟨l,t,g,_⟩ := mem_off.mp hh
  obtain ⟨hm,hr⟩ := Prod.mk.inj g
  have hs (q) (h : q∈U) : q.s=1 := by
    have hj := mem_Icc.mp (hb _ _ _ ((hf _).mp h).1).2.2
    simp only [hu.l,hu.h] at hj
    exact le_antisymm hj.2 hj.1
  have hx := (ord (fun _ => hf.good) hh).1
  rw [he] at hx
  exact ⟨l,t,hm,hr,hs _ l,hs _ t,hx.symm⟩

theorem layer_small (hu : Unit r) (hf : Family U H r.m₁ f) (hb : r.Encloses f)
    (k : ℕ) (z : Hit → ℂ) :
    ‖∑ p∈Hit.layer U k,pairTerm z p‖≤∑ p∈U,‖z p‖^2 := by
  have h (p : Hit × Hit) (hp : p∈Hit.layer U k) := layer_desc hu hf hb hp
  have aux (j : Hit×Hit → Hit) (hj : ∀ p∈Hit.layer U k,j p∈U)
      (hi : Set.InjOn j (↑(Hit.layer U k):Set (Hit×Hit))) :
      (∑ p∈Hit.layer U k,‖z (j p)‖^2) ≤ ∑ p∈U,‖z p‖^2 := by
    rw [←sum_image (f:=fun p => ‖z p‖^2) hi]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hj) (by intros; positivity)
  have hl := aux Prod.fst (fun p hp => (h _ hp).1) (by
    intro p hp q hq he
    obtain ⟨_,_,hm,hr,_,hs,hn⟩ := h p hp
    obtain ⟨_,_,hm',hr',_,hs',hn'⟩ := h q hq
    exact Prod.ext he (Hit.ext (by rw [←hm,←hm',he]) (by rw [hn,hn',he])
      (by rw [←hr,←hr',he]) (hs.trans hs'.symm)))
  have hr := aux Prod.snd (fun p hp => (h _ hp).2.1) (by
    intro p hp q hq he
    obtain ⟨_,_,hm,hr,hs,_,hn⟩ := h p hp
    obtain ⟨_,_,hm',hr',hs',_,hn'⟩ := h q hq
    rw [hr,he] at hn
    rw [hr'] at hn'
    exact Prod.ext (Hit.ext (by rw [hm,hm',he]) (add_right_cancel (hn.symm.trans hn'))
      (by rw [hr,hr',he]) (hs.trans hs'.symm)) he)
  have ha := add_le_add hl hr
  rw [←sum_add_distrib] at ha
  apply le_trans (norm_sum_le _ _)
  have hq : 2*(∑ p∈Hit.layer U k,‖pairTerm z p‖) ≤
      ∑ p∈Hit.layer U k,(‖z p.1‖^2+‖z p.2‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [pairTerm,norm_mul,RCLike.norm_conj]
    linarith only [sq_nonneg (‖z p.1‖-‖z p.2‖)]
  linarith only [ha,hq]

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatSplit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
open Hit

theorem split_cost {K L : ℕ} {B E : ℝ} (hb : 0≤B) (he : 0≤E) (f : ℕ → ℂ)
    (hs : ∀ k∈Icc 1 K,‖f k‖≤B) (hl : ∀ k∈Icc 1 K,L<k → ‖f k‖≤E) :
    ‖∑ k∈Icc 1 K,f k‖≤L*B+K*E := by
  have h (k) (hk : k∈Icc 1 K) : ‖f k‖≤(if k≤L then B else 0)+E := by
    split_ifs with h
    · exact (hs k hk).trans (le_add_of_nonneg_right he)
    · simpa using hl k hk (lt_of_not_ge h)
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hs' : (Icc 1 K).filter (·≤L) ⊆ Icc 1 L := by
    intro x hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have h₀ := card_le_card hs'
  simp [Nat.card_Icc] at h₀ ⊢
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀) hb

def bill (r : Ranges) (L : ℕ) (A E : ℝ) :=
  let B := (tau (r.y+2):ℝ)^3*(3*((10*r.y:ℕ):ℝ)*A)
  (tau (r.y+2):ℝ)*B+2*(L*B+r.stepK*E)

theorem estimate {U : Finset Hit} {r : Ranges} {H L : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X A E : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} {u : ℕ×ℕ → ℂ}
    (h : Family U H r.m₁ f) (hb : r.Encloses f) (hr : Unit r)
    (hw : ∀ p∈U,‖w p.n p.r p.s‖≤1) (hu : ∀ y∈r.outer H,‖u y‖≤1)
    (he : 0≤E) (hp : Positioned (U.image Hit.prod) X r.y)
    (ha : bulk F a X U≤3*((10*r.y:ℕ):ℝ)*A)
    (hl : ∀ k∈Icc 1 r.stepK,L<k → ‖layerSum U F a X w k‖≤E) :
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
  exact split_cost ((sum_nonneg (fun _ _ => sq_nonneg _)).trans hi) he
    (layerSum U F a X w) (fun k _ => (layer_small hr h hb k _).trans hi) hl

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatWindow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ} {ξ ε : ℝ}

theorem step_near {X a ε : ℝ} {n k m : ℕ} (hx : 1<X)
    (hl : Near X ε n a) (hu : Near X ε m a)
    (ha : n≤k) (hb : k≤ m) : Near X ε k a := by
  have hk : (0:ℝ)<k := hl.1.trans_le (Nat.cast_le.mpr ha)
  refine ⟨hk,abs_le.mpr ⟨?_,?_⟩⟩
  · exact (abs_le.mp hl.2).1.trans (sub_le_sub (div_le_div_of_nonneg_right
      (log_le_log hl.1 (Nat.cast_le.mpr ha)) (log_pos hx).le) le_rfl)
  · exact (sub_le_sub (div_le_div_of_nonneg_right
      (log_le_log hk (Nat.cast_le.mpr hb)) (log_pos hx).le) le_rfl).trans (abs_le.mp hu.2).2

structure Setting (s : Scale ι) (r : ι → Ranges) (H N : ι → ℕ)
    (h A P : ι → ℝ) (b d u : ℝ) : Prop extends Form s r b d where
  loc : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i)
  mesh : ∀ᶠ i in s.l,h i*N i=2*π
  inverse : Rate s h (-(1/3))
  gridN : Count s N (1/3)
  l2 : Rate s A 0
  peak : Rate s P (-u)

theorem Form.shifts (hr : Form s r b d) : Count s (fun i => (r i).stepK) (b-d) :=
  (hr.n₁.rate.div hr.r₀.rate).integer (sub_nonneg.mpr hr.mid.le)

theorem Setting.cover {L : ι → ℕ} (hr : Setting s r H N h A P b d u)
    (hξ : 0<ξ) (hε : ξ<ε) (he : Rate s E (1-e)) (hl : Count s L (b-d-ξ)) :
    ∀ᶠ i in s.l, ∀ k∈Icc 1 (r i).stepK,L i<k →
      Check ⟨r i,s.X i,H i,N i,k,h i,A i,P i,E i⟩ ε b d u e := by
  have ht := sub_pos.mpr hε
  have hp := hξ.trans hε
  have hu : |b-d-ξ-(b-d)|+(ε-ξ)≤ε := by
    rw [show b-d-ξ-(b-d)= -ξ by ring,abs_neg,abs_of_pos hξ];linarith
  filter_upwards [hr.m₀.rate.near hp,hr.m₁.rate.near hp,hr.n₀.rate.near hp,hr.n₁.rate.near hp,
    hr.r₀.rate.near hp,hr.r₁.rate.near hp,hr.simple,hr.loc,hr.mesh,hr.inverse.near hp,
    hr.gridN.rate.near hp,hr.l2.near hp,hr.peak.near hp,he.near hp,hl.rate.near ht,
    hr.toForm.shifts.rate.near hp,s.high]
    with i hm hn h₀ h₁ hr₀ hr₁ hq hloc mesh hh grid ll peak hc hle hs hx k hk hk'
  exact ⟨hm,hn,h₀,h₁,hr₀,hr₁,hq,hloc,mesh,hh,grid,
    step_near hx (hle.of_dist hu) hs hk'.le (mem_Icc.mp hk).2,ll,peak,hc⟩

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FlatSaving
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
theorem save {r : Ranges} {X h A P E ξ : ℝ} {H N L : ℕ}
    (hr : r.Positioned H X) (hu : Unit r)
    (hn : 0<N) (hmesh : h*N=2*π) (hs : 0<r.hi) (hm : r.hi≤r.m₀)
    (hx : 0<X) (hh : 0<h) (he : 0≤E)
    (hy : 0<r.y) (hb : 0<fine r) (hfb : fine r ≤ h)
    (hc : ∀ k∈Icc 1 r.stepK,L<k → Fits r k N X h A P E)
    (hsmall : ((r.outer H).card:ℝ)*bill r L A E ≤ (X^(1-ξ/4))^2) :
    Saving r H X h A P ξ := by
  intro U F a w z f hen hf ho ht hw hz hw' ha
  have hlo := hr.lowM
  have hl : X ≤ ((H*r.n₀:ℕ):ℝ) := hr.low.trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
  have hj : fine r*((10*r.y:ℕ):ℝ)=2*π := div_mul_cancel₀ _ (by positivity)
  have hp := hen.locate hf hl hx hr.log
  have ha' : band F (fine r) := fun n hn =>
    (mul_le_mul_of_nonneg_right hfb (abs_nonneg _)).trans (hw' n hn)
  have hd' : Hit.bulk F a X U ≤ 3*((10*r.y:ℕ):ℝ)*A :=
    (hp.cost hx hb hj (fine_size hy) ha' a).trans
      (mul_le_mul_of_nonneg_left ha.l2 (by positivity))
  have hi := estimate hf hen hu (fun p h => hw _ _ _ ((hf p).mp h).1) hz
    he hp hd' (L:=L) (fun k hk h => layer hr hu hn hmesh hs hm ht (mem_Icc.mp hk).1
      hx hh he hf ho hw hw' ha hen (hc k hk h))
  exact le_of_sq_le_sq (hi.trans hsmall) (by positivity)

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ} {L : ι → ℕ} {ξ : ℝ}

theorem Setting.bill_rate (hr : Setting s r H N h A P b d u)
    (hl : Count s L (b-d-ξ)) (he : Rate s E (1-e)) (hξ : ξ<b-d) (hx : ξ<e) :
    Rate s (fun i => bill (r i) (L i) (A i) (E i)) (1+(b-d-ξ)) := by
  have hd := (hr.toForm.y.add (s.c 2)).tau_rate
  have hc := (((s.c 10).mul hr.toForm.y).rate.smul (show (0:ℝ)<3 by norm_num)).mul hr.l2
  have hb := ((hd.rate.pow 3).mul hc).adjust
    (show (3:ℕ)*(0:ℝ)+(0+1+0)=1 by norm_num)
  have hs := ((hl.rate.mul hb).add (hr.toForm.shifts.rate.mul he)).smul
    (show (0:ℝ)<2 by norm_num)
  refine ((hd.rate.mul hb).add hs).adjust ?_
  rw [max_eq_left (show b-d+(1-e)≤b-d-ξ+1 by linarith),max_eq_right (by linarith)]
  ring

theorem Setting.bill_le (hr : Setting s r H N h A P b d u)
    (hl : Count s L (b-d-ξ)) (he : Rate s E (1-e)) (hξ : ξ<b-d)
    (hx : ξ<e) (hξ' : 0<ξ) :
    ∀ᶠ i in s.l, (((r i).outer (H i)).card:ℝ)*bill (r i) (L i) (A i) (E i) ≤
      (s.X i ^ (1-ξ/4))^2 := by
  have hd := hr.bill_rate hl he hξ hx
  have ht := (hr.m₁.mul (hr.r₁.inc (by linarith only [hr.low]))).rate
  have hs := ht.mul hd
  have hh := (s.rpower (1-ξ/4)).pow 2
  filter_upwards [hd.pos,hs.lt hh (by push_cast;linarith)] with i hi ht
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Ranges.size_le _ _)) hi.le).trans ht.le

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Balanced
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Bal
/-- A bilinear bound with a single odd divisor variable smaller than both
factors. The exponent of the first factor is b and of the divisor is d. -/
theorem balanced {b d u : ℝ} (hd : 1/3≤d) (hb : d<b) (hb' : b<1/2)
    (hu : (b-d)/2<u) :
    ∃ ξ : ℝ,0<ξ ∧ ∀ {ι : Type*} {s : Scale ι} {r : ι → Ranges}
      {H N : ι → ℕ} {h A P : ι → ℝ},
      Setting s r H N h A P b d u →
      ∀ᶠ i in s.l,Saving (r i) (H i) (s.X i) (h i) (A i) (P i) ξ := by
  have hpos := gap_pos hb' hu
  let e := gap b d u/2
  have he : 0<e := half_pos hpos
  obtain ⟨ε,hε,Y,hY⟩ := uniform_fit hd hb hb' (show e<gap b d u from half_lt_self hpos)
  let ξ := min (b-d) (min ε e)/2
  have hv : 0< min (b-d) (min ε e) := lt_min (sub_pos.mpr hb) (lt_min hε he)
  have hξ : 0<ξ := half_pos hv
  have ht : ξ< min (b-d) (min ε e) := half_lt_self hv
  obtain ⟨hl,hq⟩ := lt_min_iff.mp ht
  obtain ⟨hε',he'⟩ := lt_min_iff.mp hq
  refine ⟨ξ,hξ,?_⟩
  intro ι s r H N h A P hr
  let E := fun i => s.X i ^ (1-e)
  have hc : Rate s E (1-e) := s.rpower _
  have hL := (s.rpower (b-d-ξ)).integer (sub_nonneg.mpr hl.le)
  have hf : Rate s (fun i => fine (r i)) (-1) :=
    ((s.fixed (by positivity : (0:ℝ)<2*π)).div
      ((s.c 10).mul hr.toForm.y).rate).adjust (by norm_num)
  filter_upwards [hr.loc,hr.simple,hr.gridN.pos,hr.mesh, hr.toForm.hi.pos,
    hr.toForm.hi.le hr.m₀ (by linarith),s.rate.pos,hr.inverse.pos,hc.pos,
    hr.toForm.y.pos,hf.pos,hf.lt hr.inverse (by norm_num),
    hr.cover hξ hε' hc hL,hr.bill_le hL hc hl he' hξ,
    s.big.eventually (eventually_ge_atTop Y)]
    with i loc simple n mesh hs hm hx hh hp hy hf hfb cov ht hy'
  exact save loc simple n mesh hs hm hx hh hp.le hy hf hfb.le
    (fun k hk hl => hY _ hy' (cov k hk hl)) ht

end Bal

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleParts
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
open intervalIntegral

variable {Z : ℝ}

theorem by_parts {w w' : ℝ → ℝ} {v v' : ℝ → ℂ}
    (hZ : 0≤Z) (hw : ∀ z∈Set.uIcc 0 Z,0≤w z ∧ w z≤4)
    (hp : ∀ z∈Set.uIcc 0 Z,0≤w' z)
    (hu : ∀ z∈Set.uIcc 0 Z,HasDerivAt w (w' z) z)
    (hc : ContinuousOn w' (Set.uIcc 0 Z))
    (ht : ∀ z∈Set.uIcc 0 Z,HasDerivAt v (v' z) z)
    (hd : ContinuousOn v' (Set.uIcc 0 Z)) (hv : ∀ z,‖v z‖=1) :
    ‖∫ z in (0:ℝ)..Z,(w z:ℂ)*v' z‖≤8 := by
  have hx : ∀ z∈Set.uIcc 0 Z, HasDerivAt (fun z => (w z:ℂ)) (w' z:ℂ) z :=
    fun z h => (hu z h).ofReal_comp
  have he := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=fun z => (w z:ℂ)) (u':=fun z => (w' z:ℂ)) (v:=v) (v':=v') (a:=0) (b:=Z)
    (fun z hz => (hx z hz).continuousAt.continuousWithinAt)
    (fun z hz => (ht z hz).continuousAt.continuousWithinAt)
    (fun z hz => hx z ⟨hz.1.le,hz.2.le⟩)
    (fun z hz => ht z ⟨hz.1.le,hz.2.le⟩)
    (Complex.continuous_ofReal.comp_continuousOn hc).intervalIntegrable hd.intervalIntegrable
  rw [he]
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (norm_sub_le _ _) (intervalIntegral.norm_integral_le_integral_norm hZ))
  have hs : (∫ z in (0:ℝ)..Z, ‖(w' z:ℂ)*v z‖) = w Z - w 0 := by
    rw [←integral_eq_sub_of_hasDerivAt hu hc.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [norm_mul,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp z hz)]
  rw [hs,norm_mul,norm_mul,hv,hv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (hw _ Set.right_mem_uIcc).1,
    abs_of_nonneg (hw _ Set.left_mem_uIcc).1]
  linarith only [(hw _ Set.right_mem_uIcc).2]

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleWeight
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
def mulAt (b : Bool) (t : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  if b then t*vel z j else 1

def fac (b : Bool) (t : ℝ) (j : ℕ) (z : ℝ) :=
  if b then t*j else 1+z*j

def rate (b : Bool) (j : ℕ) := if b then (0:ℝ) else j

variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ}

theorem fac_eq (b : Bool) (t : ℝ) (j : ℕ) {z : ℝ} (hz : 0≤z) :
    fac b t j z=mulAt b t j z*(1+z*j) := by
  cases b
  · simp [fac,mulAt]
  simp only [fac,mulAt,vel,ite_true]
  field_simp

theorem fac_d (b : Bool) (t : ℝ) (j : ℕ) (z : ℝ) :
    HasDerivAt (fac b t j) (rate b j) z := by
  cases b
  · change HasDerivAt (fun x : ℝ => 1+x*j) (j:ℝ) z
    simpa using (((hasDerivAt_id' z).mul_const (j:ℝ)).const_add 1)
  exact hasDerivAt_const z (t*j)

theorem fac_le (b : Bool) {z : ℝ} (ht : 0≤t) (hj : t*j≤1)
    (hz : 0≤z) (hu : z*j≤1) :
    0≤fac b t j z ∧ fac b t j z≤2 := by
  cases b <;> simp only [fac,Bool.false_eq_true,ite_false,ite_true] <;>
    exact ⟨by positivity,by linarith⟩

theorem mul_le (b : Bool) {z : ℝ} (ht : 0≤t) (hj : t*j≤1) (hz : 0≤z) :
    0≤ mulAt b t j z ∧ mulAt b t j z≤1 := by
  cases b
  · simp [mulAt]
  have hv : vel z j≤j := div_le_self (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))
  exact ⟨show 0≤t*vel z j by unfold vel; positivity,(mul_le_mul_of_nonneg_left hv ht).trans hj⟩

theorem mul_cont (b : Bool) (t : ℝ) (j : ℕ) (hZ : 0≤Z) :
    ContinuousOn (mulAt b t j) (Set.uIcc 0 Z) := by
  rw [Set.uIcc_of_le hZ]
  cases b
  · exact continuousOn_const
  exact continuousOn_const.mul (vel_cont j)

def product (b : Bool) (t : ℝ) (i j : ℕ) (z : ℝ) := fac b t j z*fac b t i z

def dprod (b : Bool) (t : ℝ) (i j : ℕ) (z : ℝ) :=
  rate b j * fac b t i z + fac b t j z*rate b i

theorem product_d (b : Bool) (t : ℝ) (i j : ℕ) (z : ℝ) :
    HasDerivAt (product b t i j) (dprod b t i j z) z :=
  (fac_d b t j z).mul (fac_d b t i z)

theorem speed_eq (b : Bool) (t : ℝ) (i j : ℕ) {z : ℝ} (hz : 0≤z) :
    product b t i j z * speed i j z = ((j:ℝ)-i)*mulAt b t j z*mulAt b t i z := by
  rw [product,speed,fac_eq b t j hz,fac_eq b t i hz]
  field_simp

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SinglePhase
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ}

def relative (m : ℤ) (i j : ℕ) (z : ℝ) := wave m (move z j - move z i)

def slopePhase (m : ℤ) (i j : ℕ) (z : ℝ) :=
  (speed i j z:ℂ)*((m*Complex.I)*relative m i j z)

theorem phase_d (m : ℤ) (i j : ℕ) {z : ℝ} (hz : 0≤z) :
    HasDerivAt (relative m i j) (slopePhase m i j z) z := by
  unfold slopePhase
  rw [←Complex.real_smul]
  exact (wave_deriv m _).scomp z (move_deriv hz)

theorem phase_cont (hZ : 0≤Z) (m : ℤ) (i j : ℕ) :
    ContinuousOn (relative m i j) (Set.uIcc 0 Z) :=
  (wave_cont m).comp_continuousOn ((move_cont hZ j).sub (move_cont hZ i))

theorem proj_cont (hZ : 0≤Z) (m : ℤ) (i j : ℕ) :
    ContinuousOn (slopePhase m i j) (Set.uIcc 0 Z) :=
  (Complex.continuous_ofReal.comp_continuousOn (speed_cont hZ i j)).mul
    (continuousOn_const.mul (phase_cont hZ m i j))

theorem dbound (hZ : 0≤Z) (ht : 0≤t) (hi : Z*i≤1) (hj : Z*j≤1)
    (hi' : t*i≤1) (hj' : t*j≤1) (b : Bool) (m : ℤ) :
    ‖∫ z in (0:ℝ)..Z,(product b t i j z:ℂ)*slopePhase m i j z‖≤8 := by
  have he (z) (hz : z∈Set.uIcc 0 Z) : z∈Set.Icc 0 Z := by rwa [Set.uIcc_of_le hZ] at hz
  have hf (z) (hz : z∈Set.uIcc 0 Z) (n : ℕ) (ha : Z*n≤1) (hc : t*n≤1) :=
    fac_le b ht hc (he z hz).1 ((mul_le_mul_of_nonneg_right (he z hz).2
      (Nat.cast_nonneg n)).trans ha)
  refine by_parts (w':=dprod b t i j) (v:=relative m i j) hZ ?_ ?_
    (fun z _ => product_d b t i j z) ?_ (fun z h => phase_d m i j (he z h).1)
    (proj_cont hZ m i j) (fun _ => wave_unit ..)
  · intro z hz
    obtain ⟨a,c⟩ := hf z hz j hj hj'
    obtain ⟨d,e⟩ := hf z hz i hi hi'
    exact ⟨mul_nonneg a d,(mul_le_mul c e d (by norm_num)).trans_eq (by norm_num)⟩
  · intro z hz
    have hu (n) : 0≤rate b n := by unfold rate; split <;> positivity
    exact add_nonneg (mul_nonneg (hu j) (hf z hz i hi hi').1)
      (mul_nonneg (hf z hz j hj hj').1 (hu i))
  · unfold dprod fac
    split <;> fun_prop

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleOsc
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ}

def value (m : ℤ) (b : Bool) (t : ℝ) (j : ℕ) (z : ℝ) :=
  (mulAt b t j z:ℂ)*wave m (move z j)

theorem vcont (b : Bool) (t : ℝ) (j : ℕ) (m : ℤ) (hZ : 0≤Z) :
    ContinuousOn (value m b t j) (Set.uIcc 0 Z) :=
  (Complex.continuous_ofReal.comp_continuousOn (mul_cont b t j hZ)).mul
    ((wave_cont m).comp_continuousOn (move_cont hZ j))

theorem vnorm (b : Bool) (m : ℤ) {z : ℝ} (ht : 0≤t) (hj : t*j≤1) (hz : 0≤z) :
    ‖value m b t j z‖≤1 := by
  rw [value,norm_mul,wave_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_le b ht hj hz).1]
  exact (mul_le b ht hj hz).2

theorem veq (b : Bool) (t : ℝ) (m : ℤ) (i j : ℕ) {z : ℝ} (hz : 0≤z) :
    (product b t i j z:ℂ)*slopePhase m i j z =
      (((j:ℂ)-i)*(m*Complex.I))*(value m b t j z * conj (value m b t i z)) := by
  have he := congrArg Complex.ofReal (speed_eq b t i j hz)
  push_cast at he
  simp only [slopePhase,relative,value,wave_sub,map_mul,Complex.conj_ofReal]
  rw [←mul_assoc,he]
  ring

theorem sep_eq (i j : ℕ) : sep i j=|(j:ℝ)-i|⁻¹ := by
  rcases le_total i j with h|h
  · simp only [sep,Nat.sub_eq_zero_of_le h,Nat.cast_zero,inv_zero,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [abs_sub_comm]
    simp only [sep,Nat.sub_eq_zero_of_le h,Nat.cast_zero,inv_zero,zero_add,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem vpair (hZ : 0≤Z) (ht : 0≤t) (hi : Z*i≤1) (hj : Z*j≤1)
    (hi' : t*i≤1) (hj' : t*j≤1) (b : Bool) (hm : 1≤Z*|(m:ℝ)|) :
    ‖∫ z in (0:ℝ)..Z,value m b t j z * conj (value m b t i z)‖≤
      diag i j*Z+(8*Z)*sep i j := by
  by_cases he : i=j
  · subst j
    simp only [diag,ite_true,one_mul,sep,Nat.sub_self,Nat.cast_zero,inv_zero,add_zero,mul_zero]
    apply intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_ |>.trans
    · simp [abs_of_nonneg hZ]
    intro z hz
    rw [Set.uIoc_of_le hZ] at hz
    rw [norm_mul,RCLike.norm_conj]
    simpa using mul_le_mul (vnorm b m ht hi' hz.1.le) (vnorm b m ht hi' hz.1.le)
      (norm_nonneg _) zero_le_one
  have hd := dbound hZ ht hi hj hi' hj' b m
  rw [intervalIntegral.integral_congr (g:=fun z =>
    (((j:ℂ)-i)*(m*Complex.I))*(value m b t j z * conj (value m b t i z)))
    (fun z hz => veq b t m i j (by rw [Set.uIcc_of_le hZ] at hz;exact hz.1)),
    intervalIntegral.integral_const_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    ←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,←Complex.ofReal_intCast,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hd
  rw [diag,ite_eq_right he,zero_mul,zero_add,sep_eq,←div_eq_mul_inv,
    le_div_iff₀ (abs_pos.mpr (by exact sub_ne_zero.mpr (by exact_mod_cast (Ne.symm he))))]
  have hh := mul_le_mul_of_nonneg_left hd hZ
  apply (le_mul_of_one_le_left (by positivity) hm).trans
  linarith only [hh]

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleFold
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ}

def single (m : ℤ) (b : Bool) (t : ℝ) (S : Finset ℕ) (z : ℝ) :=
  ∑ j∈S,value m b t j z

theorem single_cont (b : Bool) (t : ℝ) (S : Finset ℕ) (m : ℤ) (hZ : 0≤Z) :
    ContinuousOn (single m b t S) (Set.uIcc 0 Z) :=
  continuousOn_finsetSum _ (fun j _ => vcont b t j m hZ)

def amount (J : ℕ) (Z : ℝ) := Z*(1+16*(harmonic J:ℝ))

theorem amount_nn (J : ℕ) (hZ : 0≤Z) : 0≤amount J Z := by
  have : 0≤(harmonic J:ℝ) := by unfold harmonic;positivity
  unfold amount;positivity

theorem single_le (hZ : 0≤Z) (ht : 0≤t)
    (hs : ∀ j∈S,j≤J) (hz : ∀ j∈S,Z*j≤1) (hw : ∀ j∈S,t*j≤1)
    (b : Bool) (hm : 1≤Z*|(m:ℝ)|) :
    (∫ z in (0:ℝ)..Z,‖single m b t S z‖^2) ≤ S.card*amount J Z := by
  let D (p : ℕ×ℕ) (z : ℝ) := value m b t p.1 z * conj (value m b t p.2 z)
  have he (z) : (↑(‖single m b t S z‖^2):ℂ)=∑ p∈S ×ˢ S,D p z := by
    rw [←eval_pair,single,map_sum,sum_mul,sum_product]
    exact sum_congr rfl fun _ _ => mul_sum ..
  have hc (p : ℕ×ℕ) (_ : p∈ S ×ˢ S) : IntervalIntegrable (D p) volume 0 Z :=
    ((vcont b t p.1 m hZ).mul (vcont b t p.2 m hZ).star).intervalIntegrable
  apply le_trans (le_abs_self _)
  rw [←Real.norm_eq_abs,←Complex.norm_real,←intervalIntegral.integral_ofReal]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum hc]
  apply (norm_sum_le ..).trans
  apply le_trans (sum_le_sum fun p hp => vpair hZ ht (hz p.2 (mem_product.mp hp).2)
    (hz p.1 (mem_product.mp hp).1) (hw p.2 (mem_product.mp hp).2)
    (hw p.1 (mem_product.mp hp).1) b hm)
  rw [sum_add_distrib,←sum_mul,←mul_sum,diag_total]
  have ha := mul_le_mul_of_nonneg_left (sep_total hs) (show 0≤8*Z by positivity)
  unfold amount
  linarith only [ha]

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SinglePoly
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ}

def high (F : Finset ℤ) (Z : ℝ) := ∀ m∈F,1≤Z*|(m:ℝ)|

def coeff (a : ℤ → ℂ) (b : Bool) (t : ℝ) (S : Finset ℕ) (z : ℝ) (m : ℤ) :=
  a m * single m b t S z

def combine (F : Finset ℤ) (a : ℤ → ℂ) (b : Bool) (t : ℝ) (S : Finset ℕ) (z u : ℝ) :=
  ∑ j∈S,(mulAt b t j z:ℂ)*poly F a (u+move z j)

theorem combine_eq (F : Finset ℤ) (a : ℤ → ℂ) (b : Bool) (t : ℝ) (S : Finset ℕ) (z u : ℝ) :
    combine F a b t S z u = poly F (coeff a b t S z) u := by
  simp only [combine,poly,coeff,single,value,wave_add,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def normSq (F : Finset ℤ) (a : ℤ → ℂ) (b : Bool) (t : ℝ) (S : Finset ℕ) (z : ℝ) :=
  mass F (coeff a b t S z)

theorem norm_eq (F : Finset ℤ) (a : ℤ → ℂ) (b : Bool) (t : ℝ) (S : Finset ℕ) (z : ℝ) :
    normSq F a b t S z = ∑ m∈F,‖a m‖^2*‖single m b t S z‖^2 := by
  simp only [normSq,mass,coeff,norm_mul,mul_pow]

theorem norm_cont (F : Finset ℤ) (a : ℤ → ℂ) (b : Bool) (t : ℝ) (S : Finset ℕ)
    (hZ : 0≤Z) : ContinuousOn (normSq F a b t S) (Set.uIcc 0 Z) :=
  continuousOn_finsetSum _ fun _ _ =>
    ((continuousOn_const.mul (single_cont b t S _ hZ)).norm.pow 2)

theorem norm_cost {A : ℝ} (hZ : 0≤Z) (ht : 0≤t)
    (hs : ∀ j∈S,j≤J) (hz : ∀ j∈S,Z*j≤1) (hw : ∀ j∈S,t*j≤1)
    (b : Bool) (hm : high F Z) (ha : mass F a≤A) :
    (∫ z in (0:ℝ)..Z,normSq F a b t S z) ≤ A*(S.card*amount J Z) := by
  simp_rw [norm_eq]
  rw [intervalIntegral.integral_finsetSum]
  · apply le_trans _ (mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg _)
      (amount_nn J hZ)))
    rw [mass,sum_mul]
    apply sum_le_sum
    intro m h
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (single_le hZ ht hs hz hw b (hm m h)) (by positivity)
  exact fun m _ => (continuousOn_const.mul ((single_cont b t S m hZ).norm.pow 2)).intervalIntegrable

theorem sum_poly {h : ℝ} {N : ℕ} (hb : band F h) (hh : 0<h) (he : h*N=2*π)
    (a : ℤ → ℂ) (b : Bool) (t : ℝ) (S : Finset ℕ) (z : ℝ)
    (u : ℕ → ℝ) (hu : ∀ n∈range N,u n ∈ slot h n) :
    h*(∑ n∈range N,‖combine F a b t S z (u n)‖^2) ≤ 3*(2*π*normSq F a b t S z) := by
  simp_rw [combine_eq]
  exact (sample _ hb hh he u hu).trans_eq (by rw [parseval];rfl)

end Single

end ChenMoving.Mellin
end
end
