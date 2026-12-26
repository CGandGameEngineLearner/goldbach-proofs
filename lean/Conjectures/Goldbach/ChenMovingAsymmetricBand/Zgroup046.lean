import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup045

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackBalanced
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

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

end ChenMoving.Mellin.Back
end
end
