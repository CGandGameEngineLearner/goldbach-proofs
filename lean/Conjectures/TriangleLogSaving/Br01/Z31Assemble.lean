import Conjectures.TriangleLogSaving.Br01.Z07Unit
import Conjectures.TriangleLogSaving.Br01.Z30BalancePrice
import Conjectures.TriangleLogSaving.Br01.Z17Tone

section PartAssemble
noncomputable section
namespace Osc
open Filter Topology Complex
open PrimeRows (X angle)
variable {K : ℕ} {G : ℂ → ℂ} {h c : ℝ} {D : Set ℂ}

lemma ct_sum {A : Type} [TopologicalSpace A] {u : A} {s : Finset ℕ}
    {f : ℕ → A → ℂ} (ha : ∀ n ∈ s, ContinuousAt (f n) u) :
    ContinuousAt (fun a => ∑ n ∈ s, f n a) u :=
  tendsto_finsetSum _ ha

lemma chart_ct (h c : ℝ) : Continuous (chart h c) := continuous_iff_continuousAt.mpr
  fun z => (chart_an h c z).continuousAt

lemma local_joint (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ)
    (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    ContinuousOn (Function.uncurry (localF G K d h c)) (Set.univ ×ˢ D) := by
  let b : X K × ℂ → ℂ := fun u => chart h c u.2
  have hb : Continuous b := (chart_ct _ _).comp continuous_snd
  intro u hu
  have hw := hz _ hu.2
  have ha : ContinuousAt (fun u => Rsv.th G (b u)) u :=
    (Rsv.theta_analytic G hg _ hw.thin).continuousAt.comp' (f := b) (x := u) hb.continuousAt
  have hr : ContinuousAt (fun u => remTerm K (b u)) u := hw.rem_an.continuousAt.comp' (f := b) (x := u) hb.continuousAt
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun u => remTerm K (b u) +
    ∑ n ∈ Finset.Icc 1 K, term G (angle 2 u.1 + d) (b u) n) u
  apply hr.add
  apply ct_sum
  intro n hn
  have hi : Continuous (fun u : X K × ℂ => angle 2 u.1 n) := (angle_cont _).comp continuous_fst
  simp only [term,Pi.add_apply]
  have hz' := (ha.add (continuous_ofReal.comp (hi.add (continuous_const (y := d n)))).continuousAt).sub
    ((hb.mul (continuous_const (y := (Real.log n:ℂ)))).continuousAt)
  exact (continuousAt_const.mul (Complex.continuous_cos.continuousAt.comp hz')).div_const _

lemma local_derivs (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ)
    (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    ContinuousOn (fun u : X K × ℂ => deriv (localF G K d h c u.1) u.2) (Set.univ ×ˢ D) := by
  let b : X K × ℂ → ℂ := fun u => chart h c u.2
  have hb : Continuous b := (chart_ct _ _).comp continuous_snd
  let J := fun u => (deriv (remTerm K) (b u) +
    ∑ n ∈ Finset.Icc 1 K, slopeTerm G (angle 2 u.1 + d) (b u) n) * (1/(h:ℂ))
  refine ContinuousOn.congr (f := J) ?_ (fun u hu => by
    rw [localF_der hg d u.1 (hz _ hu.2),rnd,slope_eq hg (hz _ hu.2)])
  intro u hu
  have hw := hz _ hu.2
  have ha : ContinuousAt (fun u => Rsv.th G (b u)) u :=
    (Rsv.theta_analytic G hg _ hw.thin).continuousAt.comp' (f := b) (x := u) hb.continuousAt
  have ht : ContinuousAt (fun u => deriv (Rsv.th G) (b u)) u :=
    (Rsv.theta_analytic G hg _ hw.thin).deriv.continuousAt.comp' (f := b) (x := u) hb.continuousAt
  have hr : ContinuousAt (fun u => deriv (remTerm K) (b u)) u :=
    hw.rem_an.deriv.continuousAt.comp' (f := b) (x := u) hb.continuousAt
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul _ continuousAt_const
  apply hr.add
  apply ct_sum
  intro n hn
  have hi : Continuous (fun u : X K × ℂ => angle 2 u.1 n) := (angle_cont _).comp continuous_fst
  simp only [slopeTerm,Pi.add_apply]
  have hz' := (ha.add (continuous_ofReal.comp (hi.add (continuous_const (y := d n)))).continuousAt).sub
    ((hb.mul (continuous_const (y := (Real.log n:ℂ)))).continuousAt)
  exact (continuousAt_const.mul ((Complex.continuous_sin.continuousAt.comp hz').neg.mul
    (ht.sub continuousAt_const))).div_const _

lemma pack_local (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) (hK : 16 ≤ K)
    (hc : IsCompact D) (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    Pack D (localF G K d h c) where
  comp := hc
  hol x z hs := localF_an hg d x (hz z hs)
  joint := local_joint hg d hz
  derivs := local_derivs hg d hz
  nz z _ := (rnd_negative hK G d (chart h c z)).1
  inverse z _ := (rnd_negative hK G d (chart h c z)).2
end Osc
end
end PartAssemble

section PartTables
noncomputable section
namespace Osc
open Filter Topology Complex MeasureTheory
open PrimeRows (X angle)
open scoped Classical

def zeros (D : Set ℂ) (F : ℂ → ℂ) := {z | z ∈ D ∧ F z = 0}

structure Table {ι : Type} (D : Set ℂ) (F : (ι → ℝ) → ℂ → ℂ) : Prop where
  finite : ∀ x, (zeros D (F x)).Finite
  order : ∀ x z, z ∈ zeros D (F x) → 0 < analyticOrderNatAt (F x) z

def tally {ι : Type} (D : Set ℂ) (F : (ι → ℝ) → ℂ → ℂ) (f : ℂ → ℂ) (x : ι → ℝ) :=
  ∑ᶠ z ∈ zeros D (F x), (analyticOrderNatAt (F x) z:ℂ) * f z

variable {K : ℕ} {G : ℂ → ℂ} {h c : ℝ} {D : Set ℂ}

lemma table_local (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) (hh : 0 < h)
    (hc : IsCompact D) (hz : ∀ z ∈ D, Inner K (chart h c z)) :
    Table D (localF G K d h c) where
  finite x := localF_finite hg d x hh hc (fun z hs => (hz _ hs).zone)
  order x z hZ := by
    rw [localF,chart_ord hh]
    exact (hz z hZ.1).order hg (a := angle 2 x + d) hZ.2

namespace Table
variable {ι : Type} {F : (ι → ℝ) → ℂ → ℂ} {f g : ℂ → ℂ} (t : Table D F)
include t

lemma eq (f : ℂ → ℂ) (x : ι → ℝ) : tally D F f x = trace (F x) f (t.finite x).toFinset :=
  finsum_mem_eq_finite_toFinset_sum _ (t.finite x)

lemma rooted (hs : tsupport f ⊆ D) : Rooted F f (tally D F f) := by
  refine fun x => ⟨(t.finite x).toFinset, ?_, ?_, t.eq f x⟩
  · intro z hz
    rw [Set.Finite.mem_toFinset]; exact and_iff_right (hs hz)
  intro z hz
  exact t.order x z ((t.finite x).mem_toFinset.mp hz)

lemma congr (he : Set.EqOn f g D) : tally D F f = tally D F g := by
  ext1 x
  rw [t.eq,t.eq,trace,trace]
  exact Finset.sum_congr rfl fun z hz => by rw [he ((t.finite x).mem_toFinset.mp hz).1]

lemma add (f g : ℂ → ℂ) : tally D F (fun w => f w + g w) =
    fun x => tally D F f x + tally D F g x := by
  ext1 x
  rw [t.eq,t.eq,t.eq]
  simp only [trace,mul_add,Finset.sum_add_distrib]

lemma sub (f g : ℂ → ℂ) : tally D F (fun w => f w - g w) =
    fun x => tally D F f x - tally D F g x := by
  ext1 x
  rw [t.eq,t.eq,t.eq]
  simp only [trace,mul_sub,Finset.sum_sub_distrib]

lemma dominated {A : ℝ} (ha : 0 ≤ A) (hb : ∀ z ∈ D, ‖f z‖ ≤ A * (g z).re) (x : ι → ℝ) :
    ‖tally D F f x‖ ≤ A * ‖tally D F g x‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (re_le_norm _) ha)
  rw [t.eq,t.eq,trace,trace,re_sum,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  simp only [norm_mul,norm_natCast,mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
  rw [mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hb z ((t.finite x).mem_toFinset.mp hz).1) (by positivity)

lemma limit {a : ℕ → ℂ → ℂ} (ha : ∀ z ∈ D, Tendsto (fun n => a n z) atTop (𝓝 (f z)))
    (x : ι → ℝ) : Tendsto (fun n => tally D F (a n) x) atTop (𝓝 (tally D F f x)) := by
  simp only [t.eq,trace]
  apply tendsto_finsetSum
  intro z hz
  exact (ha z ((t.finite x).mem_toFinset.mp hz).1).const_mul _
end Table
end Osc
end
end PartTables

section PartConst
noncomputable section
namespace Osc
open MeasureTheory Filter Complex
variable {D : Set ℂ} {q A B : ℝ} {f : ℂ → ℂ}

lemma const_gain (h : 1 ≤ A*q) : Gain D (fun _ => q) A where
  sm _ _ := contDiffAt_const
  pos _ _ := h
  budget z _ := by
    have hd : lift (fun _ => q) = (fun _ => (q:ℂ)) := rfl
    simpa [dirD,hd] using (zero_le_one.trans h)

lemma unit_gain (h : 1 ≤ A) : Gain D (fun _ => 1) A := const_gain (by rwa [mul_one])

lemma Test.weak (h : Test D f A) (he : A ≤ B) : Test D f B :=
  ⟨h.comp,h.sm,h.sub,h.one.trans he,fun z hz => (h.bound z hz).trans he,fun z w =>
    (h.lip z w).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

def countCost (B : ℝ) := ((10000:ℝ) + 4*10000^2*(Real.log B + 1) +
  3072*10000^3) * planeCost / mass

lemma countCost_pos (hb : 1 ≤ B) : 0 < countCost B := by
  have := mass_pos
  have := Real.log_nonneg hb
  have := zero_lt_one.trans_le planeCost_one
  unfold countCost;positivity

lemma countCost_le (hb : 1 ≤ B) {H : ℝ} (hH : 100 ≤ H) (j : ℝ) :
    ((10000:ℝ)+4*10000^2*Real.log (B*H)+3072*10000^3)*volume.real (tile j 4)/mass ≤
      countCost B * Real.log H := by
  have hp : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  have ht : 0 < H := by linarith
  have hl := Real.log_nonneg hb
  rw [countCost,div_mul_eq_mul_div,Real.log_mul (by linarith) ht.ne',mul_right_comm _ planeCost]
  apply div_le_div_of_nonneg_right _ mass_pos.le
  refine mul_le_mul ?_ (tile_vol j) measureReal_nonneg ?_
  · nlinarith [mul_nonneg hl (sub_nonneg.mpr hp)]
  positivity
end Osc
end
end PartConst

section PartCell
noncomputable section
namespace Osc
open Complex MeasureTheory
open PrimeRows (X)

def model (G : ℂ → ℂ) (K : ℕ) (d : ℕ → ℝ) (c : ℝ) :=
  localF G K d (Real.log K) c

structure Cell (K : ℕ) (c j : ℝ) : Prop where
  large : 1000 ≤ K
  log : 100 ≤ Real.log K
  close : ∀ z ∈ tile j 4, Close K (chart (Real.log K) c z)

variable {G : ℂ → ℂ} {K : ℕ} {c j : ℝ}

lemma Cell.pack (h : Cell K c j) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) :
    Pack (tile j 4) (model G K d c) :=
  pack_local hg d (by have := h.large;omega) (tile_comp _ _) (fun z hz => (h.close z hz).zone)

lemma Cell.table (h : Cell K c j) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) :
    Table (tile j 4) (model G K d c) :=
  table_local hg d (by linarith [h.log]) (tile_comp _ _) (fun z hz => (h.close z hz).inner)

lemma count_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : ℂ → ℂ} {K : ℕ} {c j : ℝ},
    Rsv.IsLogGamma G → Cell K c j → ∀ d : ℕ → ℝ, Mom (cube (Fin (K+1))) 4
      (tally (tile j 4) (model G K d c) (cover j)) (C * Real.log (Real.log K)) := by
  obtain ⟨B,hb,he⟩ := readout_mom (p := 4) (by decide)
  refine ⟨countCost B,countCost_pos hb,?_⟩
  intro G K c j hg hc d
  have ht := cover_test j
  have hr := (hc.table hg d).rooted (ht.sub.trans interior_subset)
  have ha : 1 ≤ B*Real.log K := one_le_mul_of_one_le_of_one_le hb (by linarith [hc.log])
  refine ((hc.pack hg d).local_moment (unit_gain ht.one) ht hr ha ?_).weak (countCost_le hb hc.log j)
  intro z hz
  have hm := he hg (hc.close z hz) d true
  simp only [Real.sqrt_one,one_mul,model,localF_der hg d _ (hc.close z hz).zone]
  exact hm.to_norm
end Osc
end
end PartCell

section PartFreeze
noncomputable section
namespace Osc
open Complex MeasureTheory Finset
open PrimeRows (X coord)
variable {G : ℂ → ℂ} {K : ℕ} {c j : ℝ}

def lock (x y : X K) := renew (axes K) x y

lemma lock_ct (x : X K) : Continuous (lock x) :=
  (choose_cont ((axes K).image (ix K))).comp (continuous_const.prodMk continuous_id)

lemma lock_upper (hK : 16 ≤ K) {i : Fin (K+1)} (hi : i ∈ upperOdd K)
    (x y : X K) (t : ℝ) : lock x (Function.update y i t) = Function.update (lock x y) i t := by
  have hm : i ∈ (axes K).image (ix K) := by
    have hh := upperOdd_large hK hi
    refine mem_image.mpr ⟨i.val,axes_mem.mpr ⟨by omega,hh.2,((upperOdd_mem i).mp hi).2⟩,?_⟩
    exact Fin.ext (num_eq hh.2)
  ext i'
  by_cases he : i' = i
  · subst i';simp [lock,renew,choose,hm]
  simp [lock,renew,choose,he]

def held (G : ℂ → ℂ) (K : ℕ) (d : ℕ → ℝ) (c : ℝ) (x y : X K) := model G K d c (lock x y)

def fixedPatches (hK : 16 ≤ K) (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) (x : X K) :
    Tiny.Patch (fun y => (rnd G K d (lock x y) z).re) where
  ids := upperOdd K
  ne := (patches hK G d z).ne
  f := (patches hK G d z).f.comp (lock_ct x)
  c := (patches hK G d z).c
  a := (patches hK G d z).a
  pos := (patches hK G d z).pos
  size := (patches hK G d z).size
  wave i hi y := by
    obtain ⟨b,hb⟩ := (patches hK G d z).wave i hi (lock x y)
    refine ⟨b,fun t => ?_⟩
    rw [lock_upper hK hi]; exact hb t

lemma fixed_negative (hK : 16 ≤ K) (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) (x : X K) :
    (∀ᵐ y ∂cube (Fin (K+1)), rnd G K d (lock x y) z ≠ 0) ∧
    Integrable (fun y => ‖rnd G K d (lock x y) z‖^(-(1/12):ℝ)) (cube (Fin (K+1))) ∧
    (∫ y, ‖rnd G K d (lock x y) z‖^(-(1/12):ℝ) ∂cube (Fin (K+1))) ≤ 130 :=
  (fixedPatches hK G d z x).negative ((rnd_cont G K d z).comp (lock_ct x)) (fun _ => rfl)
end Osc
end
end PartFreeze

section PartHeld
noncomputable section
namespace Osc
open Complex MeasureTheory Finset
open PrimeRows (X coord)
variable {G : ℂ → ℂ} {K : ℕ} {c j : ℝ}

lemma Pack.pull {ι : Type} [Fintype ι] {D : Set ℂ} {F : (ι → ℝ) → ℂ → ℂ}
    (ha : Pack D F) {f : (ι → ℝ) → (ι → ℝ)} (hf : Continuous f)
    (he : ∀ z ∈ D, (∀ᵐ y ∂cube ι, F (f y) z ≠ 0) ∧
      Integrable (fun y => ‖F (f y) z‖^(-(1/12):ℝ)) (cube ι) ∧
      (∫ y, ‖F (f y) z‖^(-(1/12):ℝ) ∂cube ι) ≤ 130) :
    Pack D (fun y => F (f y)) := by
  have hu : Continuous (fun u : (ι → ℝ) × ℂ => (f u.1,u.2)) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  have hm : Set.MapsTo (fun u : (ι → ℝ) × ℂ => (f u.1,u.2)) (Set.univ ×ˢ D) (Set.univ ×ˢ D) :=
    fun _ hv => ⟨Set.mem_univ _,hv.2⟩
  exact ⟨ha.comp,fun y => ha.hol (f y),ha.joint.comp hu.continuousOn hm,
    ha.derivs.comp hu.continuousOn hm,fun z hz => (he z hz).1,fun z hz => (he z hz).2⟩

lemma Cell.held_pack (h : Cell K c j) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) (x : X K) :
    Pack (tile j 4) (held G K d c x) := by
  have hk : 16 ≤ K := by have := h.large; omega
  exact (h.pack hg d).pull (lock_ct x) (fun z _ =>
    fixed_negative hk G d (chart (Real.log K) c z) x)

lemma Cell.held_table (h : Cell K c j) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) (x : X K) :
    Table (tile j 4) (held G K d c x) :=
  ⟨fun y => (h.table hg d).finite (lock x y),fun y => (h.table hg d).order (lock x y)⟩

lemma held_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : ℂ → ℂ} {K : ℕ} {c j : ℝ},
    Rsv.IsLogGamma G → Cell K c j → ∀ (d : ℕ → ℝ) (x : X K), Mom (cube (Fin (K+1))) 4
      (tally (tile j 4) (held G K d c x) (cover j)) (C * Real.log (Real.log K)) := by
  obtain ⟨B,hb,he⟩ := fixed_readout_mom (p := 4) (by decide)
  refine ⟨countCost B,countCost_pos hb,?_⟩
  intro G K c j hg hc d x
  have ht := cover_test j
  have hr := (hc.held_table hg d x).rooted (ht.sub.trans interior_subset)
  have ha : 1 ≤ B*Real.log K := one_le_mul_of_one_le_of_one_le hb (by linarith [hc.log])
  refine ((hc.held_pack hg d x).local_moment (unit_gain ht.one) ht hr ha ?_).weak
    (countCost_le hb hc.log j)
  intro z hz
  have hm := he hg (hc.close z hz) d true x
  simp only [Real.sqrt_one,one_mul,held,model,localF_der hg d _ (hc.close z hz).zone]
  exact hm.to_norm
end Osc
end
end PartHeld
