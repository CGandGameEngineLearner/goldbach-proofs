import Mathlib
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency
import Conjectures.EdgePublic.TothOrientedCircleSpacingLaw
import Conjectures.EdgePublic.TothHiddenClockThreshold.NecAtom

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel Mark783 MeasureTheory Filter Topology
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace Bl491
abbrev Mat (r : ℕ) := Fin r → Fin r → ℕ
abbrev View (r : ℕ) :=
  (Fin r → Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) × (ℕ → ℝ)
abbrev Test (m : ℕ) := (Fin m → ℝ) → (ℕ → ℝ) → ℝ
def valid {r : ℕ} (f : View r → ℝ) : Prop :=
  (∀ y, |f y| ≤ 1) ∧
  (∀ (x y : View r) (h : ℝ), 0 ≤ h →
    (∀ i v, |x.1 i v-y.1 i v| ≤ h) → (∀ i, |x.2.1 i-y.2.1 i| ≤ h) →
    (∀ i, |x.2.2.1 i-y.2.2.1 i| ≤ h) → (∀ i, |x.2.2.2 i-y.2.2.2 i| ≤ h) →
      |f x-f y| ≤ h)
def good {m : ℕ} (f : Test m) : Prop :=
  (∀ x y, |f x y| ≤ 1) ∧
  (∀ x y z w (h : ℝ), 0 ≤ h → (∀ i, |x i-y i| ≤ h) → (∀ i, |z i-w i| ≤ h) →
    |f x z-f y w| ≤ h)
def region {m : ℕ} (x : Fin m → ℝ) (z : ℕ → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 2/((i:ℝ)+1))
def obs {d l r : ℕ} (root : Fin r → X d l) (σ : Perm (X d l)) : View r :=
  ((fun i j => if ends root σ i j then 1 else 0), (fun i => 1/(gap root σ i:ℝ)),
    (fun i => (gap root σ i:ℝ)/V d l), residual root σ)
def feed {r m : ℕ} (a b : Fin m → Fin r) (τ : Perm (Fin m)) (j : Mat r)
    (x : Fin m → ℝ) (z : ℕ → ℝ) : View r :=
  ((fun i k => if 0 < j i k ∨ (∃ h, a h = i ∧ b (τ h) = k) then 1 else 0),
   (fun i => 1/((∑ k, j i k : ℕ):ℝ)), (fun i => ∑ h, if a h = i then x h else 0), z)
def compView {d l r m : ℕ} (η : ℝ) (root : Fin r → X d l) (cut : ℕ)
    (a b : Fin m → Fin r) (σ : Perm (X d l)) (τ : Perm (Fin m))
    (t : Fin m → ℝ) (p : ℕ → ℝ) : View r :=
  ((fun i j => if 0 < J root cut σ i j ∨ (∃ h, a h = i ∧ b (τ h) = j) then 1 else 0),
  (fun i => if gap root σ i ≤ cut then 1/(gap root σ i:ℝ) else 0),
  (fun i => ∑ h, if a h = i then η*Spacing485.q t h else 0),
  fun j => η*(1-Spacing485.u t m)*p j)
def full {d : ℕ} {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    (P : Θ → ℕ → ℝ) (η : ℝ)
    {W : Type} [MeasurableSpace W] (ρ : Measure W) (N : ℕ → W → ℕ)
    (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ) (B : ∀ l, E d l → Set ℝ) : Prop :=
  ∀ (r m : ℕ) (a b : Fin m → Fin r), Function.Injective a → Function.Injective b →
  ∀ (L : ℕ) (root : ∀ l, Fin r → X d l), (∀ l, L ≤ l → Function.Injective (root l)) →
  ∀ cut : ℕ → ℕ, Tendsto cut atTop atTop →
    Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0) →
  ∀ (k : ℕ → ℕ) (edge : ∀ l, Fin (k l) → E d l) (A : ∀ l, Fin (k l) → Set ℝ),
  (∀ l j, MeasurableSet (A l j)) →
  ∀ F : ∀ l, (Fin (k l) → ℕ) → Mat r → View r → ℝ,
  (∀ l n j y, |F l n j y| ≤ 1) →
  (∀ l n j (x y : View r) (h : ℝ), 0 ≤ h →
    (∀ i v, |x.1 i v-y.1 i v| ≤ h) → (∀ i, |x.2.1 i-y.2.1 i| ≤ h) →
    (∀ i, |x.2.2.1 i-y.2.2.1 i| ≤ h) → (∀ i, |x.2.2.2 i-y.2.2.2 i| ≤ h) →
      |F l n j x-F l n j y| ≤ h) →
  Tendsto (fun l => ∫ w,
    let σ := Hide801.endp (N l) (e l) w
    let f := F l (fun i => Hide801.num (N l) (e l) (t l) w (edge l i) (A l i \ B l (edge l i)))
      (J (root l) (cut l) σ)
    if event (root l) (cut l) a b σ then f (obs (root l) σ) -
      (∑ τ : Perm (Fin m), ∫ v in Spacing485.cube m, ∫ θ,
        f (compView η (root l) (cut l) a b σ τ v (P θ)) ∂ν)/(m.factorial:ℝ)
    else 0 ∂ρ) atTop (𝓝 0)

abbrev NetPoint (m : ℕ) := (Fin m → ℝ) × (ℕ → ℝ)

def netClip (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  min (2 / ((i : ℝ)+1)) (max 0 (z i))

def netExtend {m : ℕ} (f : Test m) : Test m := fun x z => f x (netClip z)

lemma netClip_bounds (z : ℕ → ℝ) (i : ℕ) :
    0 ≤ netClip z i ∧ netClip z i ≤ 2 / ((i : ℝ)+1) :=
  ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩

lemma netExtend_eq {m : ℕ} (f : Test m) {x : Fin m → ℝ} {z : ℕ → ℝ} (h : region x z) :
    netExtend f x z = f x z := by
  have hz : netClip z = z := by
    funext i
    rw [netClip, max_eq_right (h.2 i).1, min_eq_right (h.2 i).2]
  rw [netExtend, hz]

lemma netNearby {m : ℕ} (x : NetPoint m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ f : Test m, good f →
      |netExtend f y.1 y.2 - netExtend f x.1 x.2| ≤ δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / δ)
  have ha : ∀ᶠ y in 𝓝 x, ∀ i, |y.1 i - x.1 i| < δ := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous (fun p : NetPoint m => |p.1 i - x.1 i|) := by fun_prop
    exact hc.continuousAt.tendsto.eventually_lt_const (by simpa using hd)
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, |netClip y.2 i - netClip x.2 i| < δ := by
    refine (Finset.eventually_all _).mpr fun i _ => ?_
    have hc : Continuous (fun p : NetPoint m => |netClip p.2 i - netClip x.2 i|) := by
      unfold netClip
      fun_prop
    exact hc.continuousAt.tendsto.eventually_lt_const (by simpa using hd)
  filter_upwards [ha,hb] with y hy hy'
  intro f hf
  refine hf.2 _ _ _ _ δ hd.le (fun i => (hy i).le) ?_
  intro i
  by_cases hi : i < N
  · exact (hy' i (Finset.mem_range.mpr hi)).le
  have hδ : 2 / ((i : ℝ)+1) ≤ δ := by
    rw [div_le_iff₀' (by positivity : (0 : ℝ) < (i : ℝ)+1)]
    refine ((div_lt_iff₀ hd).mp hN).le.trans (mul_le_mul_of_nonneg_right ?_ hd.le)
    exact (Nat.cast_le.mpr (le_of_not_gt hi)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hx0,hx1⟩ := netClip_bounds x.2 i
  obtain ⟨hy0,hy1⟩ := netClip_bounds y.2 i
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hx0).trans (hy1.trans hδ), (sub_le_self _ hy0).trans (hx1.trans hδ)⟩

lemma netContinuous {m : ℕ} {f : Test m} (hf : good f) :
    Continuous (Function.uncurry (netExtend f)) := by
  refine continuous_iff_continuousAt.mpr (fun x => Metric.continuousAt_iff'.mpr ?_)
  intro ε he
  filter_upwards [netNearby x (half_pos he)] with y hy
  rw [Real.dist_eq]
  exact (hy f hf).trans_lt (half_lt_self he)

theorem netMeas {m : ℕ} {f : Test m} (hf : good f) :
    ∃ g : Test m, Measurable (Function.uncurry g) ∧ (∀ x z, |g x z| ≤ 1) ∧
      ∀ x z, region x z → g x z = f x z :=
  ⟨netExtend f, (netContinuous hf).measurable, fun x z => hf.1 x (netClip z),
    fun _ _ h => netExtend_eq f h⟩

lemma netSample (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ D : Finset (NetPoint m), ∀ x z, region x z → ∃ y ∈ D, ∀ f : Test m, good f →
      |netExtend f x z - netExtend f y.1 y.2| ≤ δ := by
  let R : Set (NetPoint m) := Set.Icc (0 : Fin m → ℝ) (fun _ => 1) ×ˢ
    Set.Icc (0 : ℕ → ℝ) (fun i => 2 / ((i : ℝ)+1))
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  let U := fun p : NetPoint m => {q : NetPoint m | ∀ f : Test m, good f →
    |netExtend f q.1 q.2 - netExtend f p.1 p.2| ≤ δ}
  obtain ⟨D,_,hD⟩ := hR.elim_nhds_subcover U (fun p _ => netNearby p hd)
  refine ⟨D, fun x z hx => ?_⟩
  have h : (x,z) ∈ R :=
    ⟨⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩, fun i => (hx.2 i).1, fun i => (hx.2 i).2⟩
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hD h)
  exact ⟨y,hy,hy'⟩

theorem finiteNet (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset (Test m)), (∀ f ∈ s, Continuous (Function.uncurry f) ∧ ∀ x z, |f x z| ≤ 1) ∧
      ∀ g : Test m, good g → ∃ f ∈ s, ∀ x z, region x z → |g x z - f x z| ≤ ε := by
  let δ := ε / 3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨D,hD⟩ := netSample m hd
  let v : {g : Test m // good g} → (↥D → ℝ) :=
    fun g y => netExtend g.val y.val.1 y.val.2
  have hc : IsCompact (Set.Icc (fun _ : ↥D => (-1 : ℝ)) (fun _ => 1)) := isCompact_Icc
  have hv : TotallyBounded (Set.range v) := by
    apply hc.totallyBounded.subset
    rintro _ ⟨g,rfl⟩
    have b (y : ↥D) : |v g y| ≤ 1 := g.property.1 _ _
    exact ⟨fun y => (abs_le.mp (b y)).1, fun y => (abs_le.mp (b y)).2⟩
  obtain ⟨S,hS,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded hv δ hd
  let _ := hfin.fintype
  choose rep hrep using fun u : S => show ∃ g, v g = u.val from hS u.property
  let H : S → Test m := fun u => netExtend (rep u).val
  refine ⟨Finset.univ.image H, ?_, ?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨netContinuous (rep u).property, fun x z => (rep u).property.1 x (netClip z)⟩
  intro g hg
  let G : {g : Test m // good g} := ⟨g,hg⟩
  obtain ⟨w,hw,hnear⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self (f := v) G))
  let u : S := ⟨w,hw⟩
  have hdist : dist (v G) (v (rep u)) < δ := by
    rw [hrep]
    exact Metric.mem_ball.mp hnear
  refine ⟨H u, Finset.mem_image.mpr ⟨u,Finset.mem_univ u,rfl⟩, ?_⟩
  intro x z hz
  obtain ⟨y,hy,hy'⟩ := hD x z hz
  have hmid := (dist_le_pi_dist (v G) (v (rep u)) ⟨y,hy⟩).trans hdist.le
  rw [Real.dist_eq] at hmid
  have hlast : |H u y.1 y.2 - H u x z| ≤ δ := by
    rw [abs_sub_comm]
    exact hy' _ (rep u).property
  rw [← netExtend_eq g hz]
  calc
    _ ≤ |netExtend g x z - netExtend g y.1 y.2| +
        |netExtend g y.1 y.2 - H u x z| := abs_sub_le _ _ _
    _ ≤ δ + (δ + δ) := add_le_add (hy' g hg) ((abs_sub_le _ (H u y.1 y.2) _).trans (add_le_add hmid hlast))
    _ = ε := by unfold δ; ring


theorem adapt {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {m : ℕ} {C : ℕ → Type} [∀ l, MeasurableSpace (C l)] [∀ l, Countable (C l)]
    [∀ l, MeasurableSingletonClass (C l)]
    (c : ∀ l, W → C l) (hc : ∀ l, Measurable (c l))
    (R : ℕ → W → Test m → ℝ) (hm : ∀ l f, Measurable (fun w => R l w f))
    (hb : ∀ l w f, (∀ x z, |f x z| ≤ 1) → |R l w f| ≤ 2)
    (he : ∀ l w f g, good f → Continuous (Function.uncurry g) → (∀ x z, |g x z| ≤ 1) →
      ∀ ε : ℝ, 0 < ε → (∀ x z, region x z → |f x z - g x z| ≤ ε) →
      |R l w f - R l w g| ≤ 2*ε)
    (ht : ∀ f : Test m, Continuous (Function.uncurry f) → (∀ x z, |f x z| ≤ 1) →
      ∀ g : ℕ → W → ℝ, (∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1) →
      (∀ l w v, c l w = c l v → g l w = g l v) →
      Tendsto (fun l => ∫ w, g l w * R l w f ∂ρ) atTop (𝓝 0))
    (F : ∀ l, C l → Test m) (hF : ∀ l p, good (F l p)) :
    (∀ l, Integrable (fun w => R l w (F l (c l w))) ρ) ∧
    Tendsto (fun l => ∫ w, R l w (F l (c l w)) ∂ρ) atTop (𝓝 0) := by
  have hint (l : ℕ) (G : C l → Test m) (hG : ∀ p x z, |G p x z| ≤ 1) :
      Integrable (fun w => R l w (G (c l w))) ρ := by
    have Hj : Measurable (fun p : C l × W => R l p.2 (G p.1)) :=
      measurable_from_prod_countable_right (fun p => hm l (G p))
    have H : Measurable (fun w => R l w (G (c l w))) :=
      Hj.comp ((hc l).prodMk measurable_id)
    exact Integrable.of_bound H.aestronglyMeasurable 2 (Eventually.of_forall fun w =>
      (Real.norm_eq_abs _).trans_le (hb l w (G (c l w)) (hG _)))
  have hFi (l : ℕ) := hint l (F l) (fun p => (hF l p).1)
  refine ⟨hFi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hgood,hnet⟩ := finiteNet m hd
  choose G hmem hclose using fun l p => hnet (F l p) (hF l p)
  let g := fun (f : Test m) (l : ℕ) (w : W) => if f = G l (c l w) then (1:ℝ) else 0
  have hg (f : Test m) (l : ℕ) : Measurable (g f l) ∧ ∀ w, |g f l w| ≤ 1 := by
    refine ⟨(measurable_of_countable
      (fun p : C l => if f = G l p then (1 : ℝ) else 0)).comp (hc l), ?_⟩
    intro w
    unfold g
    split <;> simp
  let A := fun (f : Test m) (l : ℕ) (w : W) => g f l w * R l w f
  have hAi (l : ℕ) (f : Test m) (hf : f ∈ s) : Integrable (A f l) ρ := by
    refine Integrable.of_bound (((hg f l).1.mul (hm l f)).aestronglyMeasurable) 2 ?_
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hg f l).2 w)).trans
      (hb l w f (hgood f hf).2)
  have hlim (f : Test m) (hf : f ∈ s) :
      Tendsto (fun l => ∫ w, A f l w ∂ρ) atTop (𝓝 0) := by
    refine ht f (hgood f hf).1 (hgood f hf).2 (g f) (hg f) ?_
    intro l w v hv
    simp only [g,hv]
  have hsum : Tendsto (fun l => ∫ w, R l w (G l (c l w)) ∂ρ) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (f := fun f l => ∫ w, A f l w ∂ρ)
      (a := fun _ => (0:ℝ)) s hlim
    rw [Finset.sum_const_zero] at hs
    refine hs.congr' (Eventually.of_forall fun l => ?_)
    rw [← integral_finsetSum s (hAi l)]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    simp only [A,g,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',ite_eq_left (hmem l (c l w))]
  have hdiff (l : ℕ) :
      |(∫ w, R l w (F l (c l w)) ∂ρ) - ∫ w, R l w (G l (c l w)) ∂ρ| ≤ 2*δ := by
    have hGi := hint l (G l) (fun p => (hgood _ (hmem l p)).2)
    rw [← integral_sub (hFi l) hGi]
    have hw (w : W) :
        ‖R l w (F l (c l w)) - R l w (G l (c l w))‖ ≤ 2*δ := by
      rw [Real.norm_eq_abs]
      have h := hgood _ (hmem l (c l w))
      exact he l w _ _ (hF l _) h.1 h.2 δ hd (hclose l _)
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
      using norm_integral_le_of_norm_le_const (μ := ρ)
        (f := fun w => R l w (F l (c l w)) - R l w (G l (c l w)))
        (Eventually.of_forall hw)
  filter_upwards [Metric.tendsto_nhds.mp hsum (ε/2) (half_pos hε)] with l hl
  rw [Real.dist_eq] at hl ⊢
  apply (abs_sub_le _ (∫ w, R l w (G l (c l w)) ∂ρ) _).trans_lt
  exact (add_lt_add_of_le_of_lt (hdiff l) hl).trans_eq (by unfold δ; ring)



theorem obsSum {r m : ℕ} {a : Fin m → Fin r} (ha : Function.Injective a)
    (x : Fin m → ℝ) (i : Fin m) :
    (∑ h, if a h = a i then x h else 0) = x i := by
  simp [ha.eq_iff]

theorem obsZero {r m : ℕ} {a : Fin m → Fin r} {i : Fin r}
    (hi : ¬ ∃ h, a h = i) (x : Fin m → ℝ) :
    (∑ h, if a h = i then x h else 0) = 0 :=
  Finset.sum_eq_zero (fun h _ => ite_eq_right (fun he => hi ⟨h, he⟩))

theorem feedGood {r m : ℕ} {a : Fin m → Fin r} (ha : Function.Injective a)
    (b : Fin m → Fin r) (τ : Perm (Fin m)) (j : Mat r) {f : View r → ℝ} (hf : valid f) :
    good (fun x z => f (feed a b τ j x z)) := by
  refine ⟨fun _ _ => hf.1 _, ?_⟩
  intro x y z w h hh hxy hzw
  refine hf.2 _ _ h hh (fun _ _ => ?_) (fun _ => ?_) (fun i => ?_) hzw
  · simp [feed, hh]
  · simp [feed, hh]
  · change |(∑ u, if a u = i then x u else 0) - (∑ u, if a u = i then y u else 0)| ≤ h
    by_cases hi : ∃ u, a u = i
    · obtain ⟨u, rfl⟩ := hi
      rw [obsSum ha, obsSum ha]
      exact hxy u
    · rw [obsZero hi, obsZero hi, sub_zero, abs_zero]
      exact hh

theorem actualRegion {d l r m : ℕ} (root : Fin r → X d l) (σ : Perm (X d l))
    (a : Fin m → Fin r) :
    region (fun i => (gap root σ (a i):ℝ)/V d l) (residual root σ) := by
  refine ⟨fun i => gap_mem root σ (a i), fun i => ⟨(residual_mem root σ i).1, ?_⟩⟩
  let t := 2 / ((i:ℝ)+1)
  let S := Mask847.heavy root σ t
  have ht : 0 ≤ t := by unfold t; positivity
  by_contra! h
  have hi : i < S.card := (Mask847.residual_lt ht i).mp h
  have hmem (C : Finset (X d l)) (hc : C ∈ S) : C ∈ SegmentSwapRanks.cyclesOfX σ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
  have hd : Set.PairwiseDisjoint (S : Set (Finset (X d l))) id :=
    fun C hC D hD hne =>
      SegmentSwapRanks.cycleFinset_disjoint_of_ne (hmem C hC) (hmem D hD) hne
  have hc : (∑ C ∈ S, C.card) ≤ V d l := by
    have hh := (Finset.card_le_univ (S.biUnion id)).trans (card_X d l).le
    rw [Finset.card_biUnion hd] at hh
    exact hh
  have hv : (0 : ℝ) < V d l := Nat.cast_pos.mpr (V_pos d l)
  have hcard : (i:ℝ) + 1 ≤ S.card := by exact_mod_cast hi
  have hbad : (2:ℝ) ≤ 1 := calc
    (2:ℝ) = ((i:ℝ)+1)*t := by unfold t; field_simp
    _ ≤ (S.card:ℝ)*t := mul_le_mul_of_nonneg_right hcard ht
    _ = ∑ _C ∈ S, t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ C ∈ S, (C.card:ℝ) / V d l :=
      Finset.sum_le_sum (fun _ hC => (Finset.mem_filter.mp hC).2.le)
    _ ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hv]
      exact_mod_cast hc
  norm_num at hbad

theorem matchUnique {d l r m : ℕ} {root : Fin r → X d l} {a b : Fin m → Fin r}
    {σ : Perm (X d l)} {τ υ : Perm (Fin m)} (hr : Function.Injective root)
    (hb : Function.Injective b) (he : ∀ i, ends root σ (a i) (b (τ i)))
    (he' : ∀ i, ends root σ (a i) (b (υ i))) : τ = υ :=
  (match_ends hr hb τ he υ).mp he'

theorem obsRow {d l r : ℕ} {root : Fin r → X d l} (hr : Function.Injective root)
    (cut : ℕ) (σ : Perm (X d l)) (i : Fin r) :
    1 / ((∑ j, J root cut σ i j : ℕ) : ℝ) =
      if gap root σ i ≤ cut then 1 / (gap root σ i : ℝ) else 0 := by
  by_cases hi : gap root σ i ≤ cut
  · obtain ⟨k, hk⟩ := (gap_spec root σ i).2.2.1
    have hsum : (∑ j, J root cut σ i j) = gap root σ i := by
      rw [Finset.sum_eq_single k]
      · simp [J, ends, hi, hk]
      · intro j _ hj
        have hne : ¬ ends root σ i j := fun he => hj (hr (he.symm.trans hk))
        simp [J, hne]
      · simp
    rw [hsum, ite_eq_left hi]
  · simp [J, hi]

theorem sameComp {d l r m : ℕ} (η : ℝ) {root : Fin r → X d l}
    (hr : Function.Injective root) (cut : ℕ) (a b : Fin m → Fin r)
    (σ : Perm (X d l)) (τ : Perm (Fin m)) (t : Fin m → ℝ) (p : ℕ → ℝ) :
    compView η root cut a b σ τ t p =
    feed a b τ (J root cut σ) (fun i => η*Spacing485.q t i)
      (fun j => η*(1-Spacing485.u t m)*p j) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact funext (fun i => (obsRow hr cut σ i).symm)

theorem obsEnds {d l r m : ℕ} {root : Fin r → X d l} {cut : ℕ}
    {a b : Fin m → Fin r} {σ : Perm (X d l)} {τ : Perm (Fin m)}
    (hr : Function.Injective root) (hev : event root cut a b σ)
    (he : ∀ i, ends root σ (a i) (b (τ i))) (i j : Fin r) :
    ends root σ i j ↔ 0 < J root cut σ i j ∨ (∃ h, a h = i ∧ b (τ h) = j) := by
  constructor
  · intro hej
    by_cases hi : gap root σ i ≤ cut
    · left
      unfold J
      rw [ite_eq_left ⟨hi, hej⟩]
      exact (gap_spec root σ i).1
    · obtain ⟨h, rfl⟩ := (hev.1 i).mp (lt_of_not_ge hi)
      exact Or.inr ⟨h, rfl, hr ((he h).symm.trans hej)⟩
  · rintro (h | ⟨k, rfl, rfl⟩)
    · by_contra hn
      simp [J, hn] at h
    · exact he k

theorem closeObs {d l r m : ℕ} {root : Fin r → X d l} {cut : ℕ}
    {a b : Fin m → Fin r} {σ : Perm (X d l)} {τ : Perm (Fin m)} {f : View r → ℝ}
    (hr : Function.Injective root) (ha : Function.Injective a)
    (hev : event root cut a b σ) (he : ∀ i, ends root σ (a i) (b (τ i))) (hf : valid f) :
    |f (obs root σ) - f (feed a b τ (J root cut σ)
      (fun i => (gap root σ (a i):ℝ)/V d l) (residual root σ))| ≤
       1/((cut:ℝ)+1) + (cut:ℝ)/V d l := by
  have h₁ : 0 ≤ 1/((cut:ℝ)+1) := by positivity
  have h₂ : 0 ≤ (cut:ℝ)/V d l := by positivity
  have h₃ := add_nonneg h₁ h₂
  refine hf.2 _ _ _ h₃ (fun i j => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · by_cases ho : ends root σ i j
    · simpa only [obs, feed, ite_eq_left ho, ite_eq_left ((obsEnds hr hev he i j).mp ho),
        sub_self, abs_zero] using h₃
    · simpa only [obs, feed, ite_eq_right ho, ite_eq_right (mt (obsEnds hr hev he i j).mpr ho),
        sub_self, abs_zero] using h₃
  · simp only [obs, feed]
    rw [obsRow hr cut σ i]
    split
    · rw [sub_self, abs_zero]
      exact h₃
    · rename_i hi
      have hge : (cut:ℝ) + 1 ≤ gap root σ i := by exact_mod_cast (lt_of_not_ge hi)
      rw [sub_zero, abs_of_nonneg (by positivity)]
      exact (one_div_le_one_div_of_le (by positivity) hge).trans (le_add_of_nonneg_right h₂)
  · simp only [obs, feed]
    by_cases hi : ∃ h, a h = i
    · obtain ⟨h, rfl⟩ := hi
      rw [obsSum ha, sub_self, abs_zero]
      exact h₃
    · have hle : gap root σ i ≤ cut := le_of_not_gt (fun hg => hi ((hev.1 i).mp hg))
      rw [obsZero hi, sub_zero, abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans
        (le_add_of_nonneg_left h₁)
  · simpa only [obs, feed, sub_self, abs_zero] using h₃

 
def part {m : ℕ} (t : Fin m → ℝ) : Fin (m+1) → ℝ :=
  if t ∈ Spacing485.cube m then
    Fin.snoc (α := fun _ => ℝ) (Spacing485.q t) (1-Spacing485.u t m)
  else Fin.snoc (α := fun _ => ℝ) (fun _ => 0) 1

theorem partMeas (m : ℕ) : Measurable (part (m := m)) := by
  apply Measurable.ite (show MeasurableSet (Spacing485.cube m) from measurableSet_Icc)
  · apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_const.sub (Spacing485.quantMeas m m)
    · simp only [Fin.snoc_castSucc]
      exact (Spacing485.quantMeas m (j.val+1)).sub (Spacing485.quantMeas m j.val)
  · exact measurable_const

theorem partSum {m : ℕ} (t : Fin m → ℝ) : (∀ i, 0 ≤ part t i) ∧ ∑ i, part t i = 1 := by
  unfold part
  split
  next ht =>
    obtain ⟨h,hu⟩ := Spacing485.quantRange ht
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hu.1
      · rw [Fin.snoc_castSucc]
        exact h.1 j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [show (∑ i, Spacing485.q t i) = Spacing485.u t m - Spacing485.u t 0 from
        (Fin.sum_univ_eq_sum_range (fun j => Spacing485.u t (j+1)-Spacing485.u t j) m).trans
          (Finset.sum_range_sub _ _)]
      rw [show Spacing485.u t 0 = 0 by rfl]
      ring
  next =>
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    · rw [Fin.sum_univ_castSucc]
      simp

theorem partMom {m : ℕ} (k : Fin (m+1) → ℕ) :
    (∫ t in Spacing485.cube m, ∏ i, (part t i)^(k i)) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ) := by
  refine Eq.trans (b := ∫ t in Spacing485.cube m, (∏ i : Fin m,
      Spacing485.q t i ^ k i.castSucc) * (1-Spacing485.u t m)^k (Fin.last m)) ?_ ?_
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [Fin.prod_univ_castSucc]
    change t ∈ Spacing485.cube m at ht
    simp only [part, ite_eq_left ht, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Spacing485.idealMoment (fun i : Fin m => k i.castSucc) (k (Fin.last m)),
    Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Spacing485.numer, mul_assoc, add_assoc]

def avgTest {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    (P : Θ → ℕ → ℝ) (η : ℝ) {m : ℕ} (f : Test m) : ℝ :=
  (∫ t in Spacing485.cube m, ∫ θ, f (fun i => η*part t i.castSucc)
    (fun j => η*part t (Fin.last m)*P θ j) ∂ν) / (m.factorial:ℝ)

lemma avgBound {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → ℕ → ℝ} {η : ℝ} {m : ℕ} {f : Test m}
    (hb : ∀ x z, |f x z| ≤ 1) : |avgTest ν P η f| ≤ 1 := by
  have := Spacing485.cubeProb m
  exact ideal_le (ν:=ν) (κ:=volume.restrict (Spacing485.cube m)) (P:=P) (q:=part) (η:=η) hb

lemma avgOne {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    (P : Θ → ℕ → ℝ) (η : ℝ) (m : ℕ) : avgTest ν P η (fun (_ : Fin m → ℝ) _ => 1) =
      1/(m.factorial:ℝ) := by
  have := Spacing485.cubeProb m
  unfold avgTest
  rw [integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul]

lemma unitMul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem idealRegion {m : ℕ} (t : Fin m → ℝ) {η : ℝ} (he : η ∈ Set.Icc (0:ℝ) 1)
    {p : ℕ → ℝ} (hp : p ∈ RefreshPath.simplex) :
    region (fun i => η*part t i.castSucc) (fun j => η*part t (Fin.last m)*p j) := by
  obtain ⟨hn,hs⟩ := partSum t
  have hu (i) : part t i ∈ Set.Icc (0:ℝ) 1 := ⟨hn i,
    (Finset.single_le_sum (f:=part t) (fun i _ => hn i) (Finset.mem_univ i)).trans hs.le⟩
  have had := Spacing485.scaledGood hp (unitMul he (hu (Fin.last m)))
  refine ⟨fun i => unitMul he (hu _), fun j => ⟨had.2.1 j, ?_⟩⟩
  exact (TothP3.simplex_coord_le_inv had j j le_rfl).trans
    (div_le_div_of_nonneg_right one_le_two (by positivity))


def subTest {r m : ℕ} (a b : Fin m → Fin r) (τ : Perm (Fin m)) (j : Mat r)
    (f : View r → ℝ) : Test m := fun x z => f (feed a b τ j x z)
def devTerm {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) (P : Θ → ℕ → ℝ)
    (η : ℝ) {d l r m : ℕ} (root : Fin r → X d l) (cut : ℕ) (a b : Fin m → Fin r)
    (σ : Perm (X d l)) (τ : Perm (Fin m)) (f : Test m) :=
  Mark783.err root cut a b τ f (avgTest ν P η f) σ
def result {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) (P : Θ → ℕ → ℝ)
    (η : ℝ) {d l r m : ℕ} (root : Fin r → X d l) (cut : ℕ) (a b : Fin m → Fin r)
    (σ : Perm (X d l)) (f : View r → ℝ) :=
  if event root cut a b σ then f (obs root σ) -
    (∑ τ : Perm (Fin m), ∫ v in Spacing485.cube m, ∫ θ,
      f (compView η root cut a b σ τ v (P θ)) ∂ν)/(m.factorial:ℝ)
  else 0


theorem pointMatch {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    (P : Θ → ℕ → ℝ) (η : ℝ) {d l r m : ℕ} {root : Fin r → X d l}
    (hr : Function.Injective root) (cut : ℕ) {a b : Fin m → Fin r}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (σ : Perm (X d l)) {f : View r → ℝ} (hf : valid f) :
    |result ν P η root cut a b σ f -
      ∑ τ : Perm (Fin m), devTerm ν P η root cut a b σ τ
        (subTest a b τ (J root cut σ) f)| ≤
    1/((cut:ℝ)+1) + (cut:ℝ)/V d l -
      ∑ τ : Perm (Fin m), devTerm ν P η root cut a b σ τ (fun _ _ => 1) := by
  have hpos : 0 ≤ 1/((cut:ℝ)+1) + (cut:ℝ)/V d l := by positivity
  by_cases hev : event root cut a b σ
  case neg =>
    simpa only [result, devTerm, Mark783.err, ite_eq_right hev, Finset.sum_const_zero,
      sub_zero, abs_zero] using hpos
  let g (τ : Perm (Fin m)) := subTest a b τ (J root cut σ) f
  let x := fun i => (gap root σ (a i):ℝ)/V d l
  let z := residual root σ
  have hid (τ : Perm (Fin m)) :
      (∫ v in Spacing485.cube m, ∫ θ, f (compView η root cut a b σ τ v (P θ)) ∂ν)
        / (m.factorial:ℝ) = avgTest ν P η (g τ) := by
    unfold avgTest
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    change v ∈ Spacing485.cube m at hv
    simp only [sameComp η hr, g, subTest, part, ite_eq_left hv, Fin.snoc_castSucc, Fin.snoc_last]
  have hr₀ : result ν P η root cut a b σ f =
      f (obs root σ) - ∑ τ, avgTest ν P η (g τ) := by
    unfold result
    rw [ite_eq_left hev, Finset.sum_div]
    simp_rw [hid]
  have hsum (w : Perm (Fin m) → Test m) :
      (∑ τ, devTerm ν P η root cut a b σ τ (w τ)) =
      (∑ τ, if ∀ i, ends root σ (a i) (b (τ i)) then w τ x z else 0) -
        ∑ τ, avgTest ν P η (w τ) := by
    simp only [devTerm, Mark783.err, ite_eq_left hev, Finset.sum_sub_distrib, x, z]
  have hc : (∑ _τ : Perm (Fin m), avgTest ν P η (fun (_ : Fin m → ℝ) _ => 1)) = 1 := by
    rw [avgOne, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div, div_self (by positivity)]
  rw [hr₀, hsum g, hsum (fun _ _ _ => 1), hc, sub_sub_sub_cancel_right]
  by_cases hm : ∃ τ : Perm (Fin m), ∀ i, ends root σ (a i) (b (τ i))
  · obtain ⟨τ, he⟩ := hm
    have hs (w : Perm (Fin m) → ℝ) :
        (∑ υ, if ∀ i, ends root σ (a i) (b (υ i)) then w υ else 0) = w τ := by
      rw [Finset.sum_eq_single τ]
      · exact ite_eq_left he
      · intro υ _ hne
        exact ite_eq_right (fun hu => hne (matchUnique hr hb hu he))
      · simp
    rw [hs (fun υ => g υ x z), hs (fun _ => 1), sub_self, sub_zero]
    exact closeObs hr ha hev he hf
  · have hnone (τ : Perm (Fin m)) : ¬ ∀ i, ends root σ (a i) (b (τ i)) :=
      fun h => hm ⟨τ, h⟩
    simp only [ite_eq_right (hnone _), Finset.sum_const_zero, sub_zero, zero_sub, sub_neg_eq_add]
    exact (hf.1 _).trans (le_add_of_nonneg_left hpos)


theorem sumLimit {W K : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    [Fintype K] (F : ℕ → W → ℝ) (R S : K → ℕ → W → ℝ) (v : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0))
    (hF : ∀ l, Measurable (F l))
    (hR : ∀ i, (∀ l, Integrable (R i l) ρ) ∧ Tendsto (fun l => ∫ w, R i l w ∂ρ) atTop (𝓝 0))
    (hS : ∀ i, (∀ l, Integrable (S i l) ρ) ∧ Tendsto (fun l => ∫ w, S i l w ∂ρ) atTop (𝓝 0))
    (h : ∀ᶠ l in atTop, ∀ w, |F l w - ∑ i, R i l w| ≤ v l - ∑ i, S i l w) :
    Tendsto (fun l => ∫ w, F l w ∂ρ) atTop (𝓝 0) := by
  let total := fun (U : K → ℕ → W → ℝ) (l : ℕ) (w : W) => ∑ i, U i l w
  have htotal (U : K → ℕ → W → ℝ)
      (hU : ∀ i, (∀ l, Integrable (U i l) ρ) ∧
        Tendsto (fun l => ∫ w, U i l w ∂ρ) atTop (𝓝 0)) :
      (∀ l, Integrable (total U l) ρ) ∧
      Tendsto (fun l => ∫ w, total U l w ∂ρ) atTop (𝓝 0) := by
    refine ⟨fun l => integrable_finsetSum (f := fun i => U i l) Finset.univ
      (fun i _ => (hU i).1 l), ?_⟩
    have ht := tendsto_finsetSum (f := fun i l => ∫ w, U i l w ∂ρ)
      (a := fun _ => (0 : ℝ)) Finset.univ (fun i _ => (hU i).2)
    rw [Finset.sum_const_zero] at ht
    exact ht.congr' (Eventually.of_forall fun l =>
      (integral_finsetSum (f := fun i => U i l) Finset.univ (fun i _ => (hU i).1 l)).symm)
  obtain ⟨mR,tR⟩ := htotal R hR
  obtain ⟨mS,tS⟩ := htotal S hS
  have hlim : Tendsto (fun l => v l - ∫ w, total S l w ∂ρ) atTop (𝓝 0) := by
    simpa using hv.sub tS
  have hdiff : Tendsto (fun l => (∫ w, F l w ∂ρ) - ∫ w, total R l w ∂ρ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
    filter_upwards [h] with l hl
    have hdom : ∀ᵐ w ∂ρ, ‖F l w - total R l w‖ ≤ v l - total S l w :=
      Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (hl w)
    have hmaj : Integrable (fun w => v l - total S l w) ρ :=
      (integrable_const (v l)).sub (mS l)
    have hres : Integrable (fun w => F l w - total R l w) ρ :=
      hmaj.mono' ((hF l).aestronglyMeasurable.sub (mR l).aestronglyMeasurable) hdom
    have hi : Integrable (F l) ρ := by
      change Integrable (F l - total R l) ρ at hres
      simpa only [sub_add_cancel] using hres.add (mR l)
    rw [← integral_sub hi (mR l)]
    refine (norm_integral_le_of_norm_le hmaj hdom).trans_eq ?_
    rw [integral_sub (integrable_const (v l)) (mS l)]
    simp [integral_const, measureReal_def]
  simpa only [sub_add_cancel, add_zero] using hdiff.add tR



lemma boundedIntegral {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {f : W → ℝ} {a : ℝ} (h : ∀ w, |f w| ≤ a) : |∫ w, f w ∂ρ| ≤ a := by
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (f:=f) (μ:=ρ)
      (Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (h w))

lemma boundedInt {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {f : W → ℝ} (hm : Measurable f) {a : ℝ} (h : ∀ w, |f w| ≤ a) : Integrable f ρ :=
  Integrable.of_bound hm.aestronglyMeasurable a
    (.of_forall fun w => (Real.norm_eq_abs _).trans_le (h w))

lemma nestedGap {W Θ : Type} [MeasurableSpace W] [MeasurableSpace Θ]
    {ρ : Measure W} [IsProbabilityMeasure ρ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    (f g : W → Θ → ℝ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (bf : ∀ t θ, |f t θ| ≤ 1) (bg : ∀ t θ, |g t θ| ≤ 1)
    {ε : ℝ} (h : ∀ t θ, |f t θ-g t θ| ≤ ε) :
    |(∫ t, ∫ θ, f t θ ∂ν ∂ρ)-(∫ t, ∫ θ, g t θ ∂ν ∂ρ)| ≤ ε := by
  have int (u : W → Θ → ℝ) (hu : Measurable (Function.uncurry u)) (b : ∀ t θ, |u t θ| ≤ 1) :
      Integrable (fun t => ∫ θ, u t θ ∂ν) ρ :=
    boundedInt (StronglyMeasurable.integral_prod_right (ν:=ν) hu.stronglyMeasurable).measurable
      (fun t => boundedIntegral (b t))
  rw [← integral_sub (int f hf bf) (int g hg bg)]
  refine boundedIntegral fun t => ?_
  have m₁ : Measurable (f t) := hf.comp (measurable_const.prodMk measurable_id)
  have m₂ : Measurable (g t) := hg.comp (measurable_const.prodMk measurable_id)
  rw [← integral_sub (boundedInt m₁ (bf t)) (boundedInt m₂ (bg t))]
  exact boundedIntegral (h t)

lemma avgGap {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → ℕ → ℝ} (hm : Measurable P) (hp : ∀ θ, P θ ∈ RefreshPath.simplex)
    {η : ℝ} (he : η ∈ Set.Icc (0:ℝ) 1) {m : ℕ} {f g : Test m}
    (hf : good f) (hg : Continuous (Function.uncurry g))
    (bg : ∀ x z, |g x z| ≤ 1) {ε : ℝ} (h : ∀ x z, region x z → |f x z - g x z| ≤ ε) :
    |avgTest ν P η f - avgTest ν P η g| ≤ ε := by
  have := Spacing485.cubeProb m
  let x := fun t : Fin m → ℝ => fun i : Fin m => η*part t i.castSucc
  let y := fun t : Fin m → ℝ => fun θ : Θ => fun j : ℕ => η*part t (Fin.last m)*P θ j
  have mv : Measurable (fun q : (Fin m → ℝ) × Θ => (x q.1, y q.1 q.2)) := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i =>
        measurable_const.mul ((measurable_pi_apply i.castSucc).comp ((partMeas m).comp measurable_fst))
    · exact Measurable.of_eval fun j => (measurable_const.mul
        ((measurable_pi_apply (Fin.last m)).comp ((partMeas m).comp measurable_fst))).mul
        ((measurable_pi_apply j).comp (hm.comp measurable_snd))
  have H (t θ) : netExtend f (x t) (y t θ) = f (x t) (y t θ) :=
    netExtend_eq _ (idealRegion t he (hp θ))
  have u := nestedGap (ρ:=volume.restrict (Spacing485.cube m)) (ν:=ν)
    (fun t θ => netExtend f (x t) (y t θ)) (fun t θ => g (x t) (y t θ))
    ((netContinuous hf).measurable.comp mv) (hg.measurable.comp mv)
    (fun t θ => hf.1 _ _) (fun t θ => bg _ _)
    (ε:=ε) (fun t θ => by rw [H]; exact h _ _ (idealRegion t he (hp θ)))
  simp only [H] at u
  rw [avgTest, avgTest, ← sub_div, abs_div, Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos m)).trans u


theorem recover {η : ℝ} (he : η ∈ Set.Icc (0:ℝ) 1)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {m : ℕ} {f : Test m} (hf : Continuous (Function.uncurry f)) (hb : ∀ x z, |f x z| ≤ 1) :
    Mask847.REst m η f (avgTest ν P η f) := by
  have := Spacing485.cubeProb m
  intro ε hε
  obtain ⟨L,hL,hmod⟩ := exists_mod f hf hb hε
  refine ⟨L,hL,?_⟩
  intro d l r k root hr a b ha hb' cut σ T hT hs he' τ
  exact safe_unif (κ:=volume.restrict (Spacing485.cube m)) (partMeas m) partSum partMom
    hU hP hu hlaw hp he.1 he.2 hf hb hε.le hL hmod hr ha hb' hT hs he' τ

lemma devBound {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → ℕ → ℝ} {η : ℝ} {d l r m : ℕ} {root : Fin r → X d l} {cut : ℕ}
    {a b : Fin m → Fin r} {σ : Perm (X d l)} {τ : Perm (Fin m)} {f : Test m}
    (hb : ∀ x z, |f x z| ≤ 1) : |devTerm ν P η root cut a b σ τ f| ≤ 2 := by
  have hi : |avgTest ν P η f| ≤ 1 := avgBound hb
  unfold devTerm Mark783.err
  split
  · refine (abs_sub _ _).trans ?_
    split
    · exact (add_le_add (hb _ _) hi).trans (by norm_num)
    · simpa using hi.trans one_le_two
  · norm_num

lemma devGap {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → ℕ → ℝ} (hm : Measurable P) (hp : ∀ θ, P θ ∈ RefreshPath.simplex)
    {η : ℝ} (he : η ∈ Set.Icc (0:ℝ) 1) {d l r m : ℕ}
    {root : Fin r → X d l} {cut : ℕ} {a b : Fin m → Fin r}
    {σ : Perm (X d l)} {τ : Perm (Fin m)} {f g : Test m}
    (hf : good f) (hg : Continuous (Function.uncurry g)) (bg : ∀ x z, |g x z| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ x z, region x z → |f x z - g x z| ≤ ε) :
    |devTerm ν P η root cut a b σ τ f - devTerm ν P η root cut a b σ τ g| ≤ 2*ε := by
  have hi := avgGap (ν:=ν) hm hp he hf hg bg h
  have hx := h _ _ (actualRegion root σ a)
  unfold devTerm Mark783.err
  split
  · rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    refine add_le_add ?_ hi
    split
    · exact hx
    · simpa using hε.le
  · rw [sub_self,abs_zero]
    positivity


lemma endp_meas {d l : ℕ} {W A : Type} [MeasurableSpace W] [MeasurableSpace A] {β : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    (ht : Hide801.Sorted β N t)
    (hm : ∀ u S, MeasurableSet S → Measurable (fun w => Hide801.num N e t w u S))
    (F : Perm (X d l) → A) : Measurable (fun w => F (Hide801.endp N e w)) := by
  let C (k : ℕ) (w : W) (u : E d l) (j : Fin k) :=
    Hide801.num N e t w u (Usha409.slot β k j)
  have hC (k) : Measurable (C k) :=
    measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun j => hm u _ measurableSet_Ioc
  refine Usha409.measurable_eventual _ (fun k => (F ∘ Usha409.decode hd k) ∘ C k)
    (fun k => (measurable_of_countable _).comp (hC k)) ?_
  intro w
  exact (Usha409.eventual_decode hd hβ _ (e w) (t w) (ht w)).mono fun _ h => congrArg F h

def necTent (δ a x : ℝ) := max 0 (δ - |x-a|)

lemma necTentBounds {δ : ℝ} (hδ : 0 < δ) (a x : ℝ) :
    0 ≤ necTent δ a x ∧ necTent δ a x ≤ δ :=
  ⟨le_max_left _ _, max_le hδ.le (sub_le_self _ (abs_nonneg _))⟩

lemma necTentLip (δ a x y : ℝ) : |necTent δ a x - necTent δ a y| ≤ |x-y| := by
  have hh := abs_abs_sub_abs_le_abs_sub (x-a) (y-a)
  rw [sub_sub_sub_cancel_right] at hh
  unfold necTent
  rw [abs_le] at hh ⊢
  constructor
  · rw [le_sub_iff_add_le, add_max]
    exact max_le ((by linarith [abs_nonneg (x-y)] : -|x-y| + 0 ≤ 0).trans (le_max_left _ _))
      (le_max_of_le_right (by linarith))
  · rw [sub_le_iff_le_add, add_max]
    exact max_le ((by linarith [abs_nonneg (x-y)] : (0:ℝ) ≤ |x-y| + 0).trans (le_max_left _ _))
      (le_max_of_le_right (by linarith))

lemma necTentSmall {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {Y : Θ → ℝ} (hY : Measurable Y) (h0 : ∀ a, ν {θ | Y θ = a} = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
      (∫ θ, necTent δ a (Y θ) ∂ν) ≤ 2 * δ * ε := by
  choose f hc hr hf hi using Hide801.tiny_test hY h0 he
  let U (z : ℝ) := {y : ℝ | 1/2 < f z y}
  have cover : Set.Icc (0:ℝ) 1 ⊆ ⋃ z, U z :=
    fun y _ => Set.mem_iUnion.mpr ⟨y, show 1/2 < f y y by rw [hf]; norm_num⟩
  obtain ⟨r,hr0,hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun z => isOpen_lt continuous_const (hc z)) cover
  let δ := min r 1
  have hδ : 0 < δ := lt_min hr0 zero_lt_one
  refine ⟨δ,hδ,min_le_right _ _,?_⟩
  intro a ha
  obtain ⟨z,hz⟩ := hball a ha
  have hfint : Integrable (fun θ => f z (Y θ)) ν := by
    apply Integrable.of_bound ((hc z).measurable.comp hY).aestronglyMeasurable 1
    exact ae_of_all _ fun θ => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hr z _).1]
      exact (hr z _).2
  have htint : Integrable (fun θ => necTent δ a (Y θ)) ν := by
    refine Integrable.of_bound (by unfold necTent; fun_prop) δ (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (necTentBounds hδ a _).1]
    exact (necTentBounds hδ a _).2
  have hle (θ : Θ) : necTent δ a (Y θ) ≤ 2 * δ * f z (Y θ) := by
    by_cases h : |Y θ-a| < δ
    · have h' : 1/2 < f z (Y θ) :=
        hz (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact h.trans_le (min_le_left _ _)))
      exact (necTentBounds hδ a _).2.trans (by nlinarith)
    · rw [necTent, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
      exact mul_nonneg (by positivity) (hr z _).1
  refine (integral_mono htint (hfint.const_mul (2*δ)) hle).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hi z) (by positivity)

lemma necEventMass {W : Type} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (Q : Set W) (S : ℕ → Set W) (h : ∀ w ∈ Q, ∀ᶠ k in atTop, w ∈ S k)
    {ε : ℝ} (he : 0 < ε) : ∃ k, ρ.real Q ≤ ρ.real (S k) + ε := by
  let A (n : ℕ) := {w | ∀ k ≥ n, w ∈ S k}
  have hinc : Monotone A := fun _ _ hab _ ha k hk => ha k (hab.trans hk)
  have hQ : Q ⊆ ⋃ n, A n := fun w hw => Set.mem_iUnion.mpr (eventually_atTop.1 (h w hw))
  have ht : Tendsto (fun n => ρ.real (A n)) atTop (𝓝 (ρ.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp (tendsto_measure_iUnion_atTop hinc)
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds
    ((sub_lt_self _ he).trans_le (measureReal_mono (μ := ρ) hQ)))).exists
  exact ⟨n, (sub_le_iff_le_add.mp hn.le).trans
    (add_le_add_left (measureReal_mono (fun _ hw => hw n le_rfl : A n ⊆ S n)) _)⟩

def necGuess {d l : ℕ} {W : Type} (hd : 0 < d) (β : ℝ)
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    (B : E d l → Set ℝ) (k : ℕ) (w : W) :=
  ranks d l (Usha409.decode hd k (fun u j =>
    Hide801.num N e t w u (Usha409.slot β k j \ B u))) 0

lemma necGuessMeas {d l : ℕ} {W : Type} [MeasurableSpace W] (hd : 0 < d) (β : ℝ)
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) (B : E d l → Set ℝ)
    (hm : ∀ u A, MeasurableSet A → Measurable (fun w => Hide801.num N e t w u A))
    (hB : ∀ u, MeasurableSet (B u)) (k : ℕ) :
    Measurable (necGuess hd β N e t B k) := by
  let C (w : W) (u : E d l) (j : Fin k) := Hide801.num N e t w u (Usha409.slot β k j \ B u)
  have hC : Measurable C := measurable_pi_iff.mpr fun u =>
    measurable_pi_iff.mpr fun j => hm u _ (measurableSet_Ioc.diff (hB u))
  exact (measurable_of_countable (fun a => ranks d l (Usha409.decode hd k a) 0)).comp hC

lemma necGuessMass {d l : ℕ} {W : Type} [MeasurableSpace W] {β : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (ρ : Measure W) [IsProbabilityMeasure ρ]
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    (ht : Hide801.Sorted β N t) (hl : Usha409.countLaw β ρ (Hide801.num N e t))
    (B : E d l → Set ℝ) (hB : ∀ u, MeasurableSet (B u) ∧ B u ⊆ Set.Ioc 0 β)
    {ε : ℝ} (he : 0 < ε) :
    ∃ k, Real.exp (-(∑ u, (volume (B u)).toReal)) ≤
      ρ.real {w | ranks d l (Hide801.endp N e w) 0 = necGuess hd β N e t B k w} + ε := by
  let Q := {w | ∀ u, Hide801.num N e t w u (B u) = 0}
  have hQ : ρ.real Q = Real.exp (-(∑ u, (volume (B u)).toReal)) := by
    have h := Usha409.clockAtom hl id B (fun _ => 0) hB
      (fun _ _ hne heq => (hne heq).elim)
    simpa only [Q, id_eq, Usha409.poisMass, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, ← Real.exp_sum, Finset.sum_neg_distrib, measureReal_def] using h
  rw [← hQ]
  refine necEventMass ρ Q _ ?_ he
  intro w hw
  have hcounts (u : E d l) (A : Set ℝ) :
      Hide801.num N e t w u (A \ B u) = Hide801.num N e t w u A := by
    have hnone := Finset.card_eq_zero.mp (hw u)
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
    refine and_congr_right fun hj => ?_
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    rintro ⟨hju,hjt⟩
    refine ⟨hju,hjt,fun hbad => ?_⟩
    exact Finset.notMem_empty j (hnone ▸
      (Finset.mem_filter.mpr ⟨hj,hju,hbad⟩ :
        j ∈ (Finset.range (N w)).filter (fun i => e w i = u ∧ t w i ∈ B u)))
  filter_upwards [Usha409.eventual_decode hd hβ _ (e w) (t w) (ht w)] with k hk
  unfold necGuess
  simp only [hcounts]
  exact congrArg (fun σ => ranks d l σ 0) hk.symm

lemma necEmptyRes {d l : ℕ} (root : Fin 0 → X d l) (σ : Perm (X d l)) :
    residual root σ = ranks d l σ := by
  funext j
  simp [Mark783.residual, ranks, above]

lemma necRank {d l : ℕ} (σ : Perm (X d l)) : ranks d l σ 0 ∈ Set.Icc (0:ℝ) 1 := by
  rw [← necEmptyRes (root := Fin.elim0)]
  exact residual_mem _ _ _

lemma necCut {d : ℕ} (hd : 3 ≤ d) :
    ∃ c : ℕ → ℕ, Tendsto c atTop atTop ∧
      Tendsto (fun l => (c l : ℝ)/V d l) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (volInf hd)
  refine ⟨fun l => ⌊(V d l:ℝ)/Real.sqrt (V d l : ℝ)⌋₊, ?_,
    floor_ratio (fun l => Real.sqrt_pos.mpr (volP d l)) hs d⟩
  refine tendsto_nat_floor_atTop.comp (hs.congr ?_)
  intro l
  exact ((div_eq_iff (Real.sqrt_pos.mpr (volP d l)).ne').mpr
    (Real.mul_self_sqrt (volP d l).le).symm).symm

lemma necFullTest {d : ℕ} (hd : 3 ≤ d) {Θ W : Type}
    [MeasurableSpace Θ] [MeasurableSpace W] {ν : Measure Θ} {ρ : Measure W}
    {P : Θ → ℕ → ℝ} {η : ℝ} {N : ℕ → W → ℕ}
    {e : ∀ l, W → ℕ → E d l} {t : ℕ → W → ℕ → ℝ} {B : ∀ l, E d l → Set ℝ}
    (h : full ν P η ρ N e t B) {δ : ℝ} (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (k : ℕ → ℕ) (u : ∀ l, Fin (k l) → E d l)
    (A : ∀ l, Fin (k l) → Set ℝ) (hA : ∀ l i, MeasurableSet (A l i))
    (read : ∀ l, (Fin (k l) → ℕ) → ℝ) :
    Tendsto (fun l => ∫ w,
      let a := read l (fun j => Hide801.num (N l) (e l) (t l) w (u l j) (A l j \ B l (u l j)))
      necTent δ a (ranks d l (Hide801.endp (N l) (e l) w) 0) -
        ∫ θ, necTent δ a (η*P θ 0) ∂ν ∂ρ) atTop (𝓝 0) := by
  let F (l : ℕ) (n : Fin (k l) → ℕ) (_ : Mat 0) (y : View 0) :=
    necTent δ (read l n) (y.2.2.2 0)
  have hv (l n j) : valid (F l n j) := by
    constructor
    · intro y
      unfold F
      rw [abs_of_nonneg (necTentBounds hδ _ _).1]
      exact (necTentBounds hδ _ _).2.trans hd1
    intro x y a _ _ _ _ hf
    exact (necTentLip _ _ _ _).trans (hf 0)
  obtain ⟨c,hc,hcv⟩ := necCut hd
  have h0 := h 0 0 id id Function.injective_id Function.injective_id 0
    (fun _ => Fin.elim0) (fun _ _ => Function.injective_of_subsingleton _)
    c hc hcv k u A hA F (fun l n j => (hv l n j).1) (fun l n j => (hv l n j).2)
  refine h0.congr fun l => integral_congr_ae (ae_of_all _ fun w => ?_)
  have hu (v : Fin 0 → ℝ) : Spacing485.u v 0 = 0 := rfl
  have hev : event (Fin.elim0 : Fin 0 → X d l) (c l) id id
      (Hide801.endp (N l) (e l) w) := ⟨fun i => i.elim0, fun i => i.elim0⟩
  let _ := Spacing485.cubeProb 0
  simp only [hev, ite_true, F, obs, compView, necEmptyRes, hu, sub_zero, mul_one,
    integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero, Nat.cast_one, div_one]

lemma necGridLimit {d : ℕ} (hd : 3 ≤ d) {Θ W : Type}
    [MeasurableSpace Θ] [MeasurableSpace W] {ν : Measure Θ} {ρ : Measure W}
    {P : Θ → ℕ → ℝ} {η : ℝ} {N : ℕ → W → ℕ}
    {e : ∀ l, W → ℕ → E d l} {t : ℕ → W → ℕ → ℝ} {B : ∀ l, E d l → Set ℝ}
    (h : full ν P η ρ N e t B) {δ : ℝ} (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (β : ℝ) (K : ℕ → ℕ) :
    Tendsto (fun l => ∫ w,
      let a := necGuess (by omega : 0 < d) β (N l) (e l) (t l) (B l) (K l) w
      necTent δ a (ranks d l (Hide801.endp (N l) (e l) w) 0) -
        ∫ θ, necTent δ a (η*P θ 0) ∂ν ∂ρ) atTop (𝓝 0) := by
  let I (l : ℕ) := E d l × Fin (K l)
  let size := fun l => Fintype.card (I l)
  let enc (l : ℕ) : E d l × Fin (K l) ≃ Fin (size l) := Fintype.equivFin _
  let read (l : ℕ) (n : Fin (size l) → ℕ) :=
    ranks d l (Usha409.decode (by omega : 0 < d) (K l) (fun u j => n (enc l (u,j)))) 0
  have H := necFullTest hd h hδ hd1 size (fun l i => ((enc l).symm i).1)
    (fun l i => Usha409.slot β (K l) ((enc l).symm i).2)
    (fun _ _ => measurableSet_Ioc) read
  apply H.congr
  intro l
  exact integral_congr_ae (ae_of_all _ fun w => by
    simp only [read, Equiv.symm_apply_apply, necGuess])

lemma necPredict {Θ W : Type} [MeasurableSpace Θ] [MeasurableSpace W]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {Y : Θ → ℝ} (hY : Measurable Y) (h0 : ∀ a, ν {θ | Y θ = a} = 0)
    {Z A : ℕ → W → ℝ} (hZ : ∀ l, Measurable (Z l)) (hA : ∀ l, Measurable (A l))
    (ha : ∀ l w, A l w ∈ Set.Icc (0:ℝ) 1)
    (hlim : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto (fun l => ∫ w,
      necTent δ (A l w) (Z l w) - ∫ θ, necTent δ (A l w) (Y θ) ∂ν ∂ρ) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in atTop, ρ.real {w | Z l w = A l w} ≤ 3 * ε := by
  obtain ⟨δ,hδ,h1,hi⟩ := necTentSmall hY h0 he
  filter_upwards [(hlim δ hδ h1).eventually (gt_mem_nhds (mul_pos hδ he))] with l hl
  let S := {w | Z l w = A l w}
  have hS : MeasurableSet S := measurableSet_eq_fun (hZ l) (hA l)
  let J (w : W) := ∫ θ, necTent δ (A l w) (Y θ) ∂ν
  have hj : Integrable J ρ := by
    have hm : Measurable (fun z : W × Θ => necTent δ (A l z.1) (Y z.2)) := by
      unfold necTent
      fun_prop
    refine Integrable.of_bound (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (2 * δ * ε) (ae_of_all _ fun w => ?_)
    have hn : 0 ≤ J w := integral_nonneg (fun _ => (necTentBounds hδ _ _).1)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hi _ (ha l w)
  have hT : Integrable (fun w => necTent δ (A l w) (Z l w)) ρ := by
    refine Integrable.of_bound (by unfold necTent; fun_prop) δ (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (necTentBounds hδ _ _).1]
    exact (necTentBounds hδ _ _).2
  have hscore : S.indicator (fun _ => δ) ≤ fun w => necTent δ (A l w) (Z l w) := by
    intro w
    by_cases hw : w ∈ S
    · simp [Set.indicator_of_mem hw, show Z l w = A l w from hw, necTent, hδ.le]
    · rw [Set.indicator_of_notMem hw]
      exact (necTentBounds hδ _ _).1
  have hlow := integral_mono ((integrable_const (μ := ρ) δ).indicator hS) hT hscore
  rw [integral_indicator_const _ hS, smul_eq_mul] at hlow
  have hupp := integral_mono hj (integrable_const (2 * δ * ε)) (fun w => hi _ (ha l w))
  rw [integral_const, probReal_univ, one_smul] at hupp
  rw [integral_sub hT hj] at hl
  apply le_of_mul_le_mul_right _ hδ
  change ρ.real S * δ ≤ 3 * ε * δ
  linarith only [hlow, hupp, hl]

theorem necessary {d : ℕ} (hd : 3 ≤ d) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E d l) (t : ℕ → W0 → ℕ → ℝ) :
    let num := fun l w (u : E d l) (A : Set ℝ) =>
      ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
    let _endp := fun l w => ((List.range (N l w)).map (fun j => step d l (e l w j))).reverse.prod
    (∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧ (∀ j, j < k → t l w j < t l w k)) →
    (∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
    (∀ l, Usha409.countLaw β ρ (num l)) →
    ∀ B : ∀ l, E d l → Set ℝ, (∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β) →
    full ν P η ρ N e t B →
    Tendsto (fun l => ∑ u : E d l, (volume (B l u)).toReal) atTop atTop := by
  intro num endp ht hm hl B hB hfull
  have hd0 : 0 < d := by omega
  let Y (θ : Θ) := η * P θ 0
  have hY : Measurable Y := measurable_const.mul ((measurable_pi_apply 0).comp hP)
  let Z (l : ℕ) (w : W0) := ranks d l (endp l w) 0
  have hZ (l) : Measurable (Z l) :=
    endp_meas hd0 hβ (N l) (e l) (t l) (ht l) (hm l) (fun σ => ranks d l σ 0)
  have h0 : ∀ a, ν {θ | Y θ = a} = 0 := by
    have : NullSingletonClass TothMixing.unif1 := by unfold TothMixing.unif1; infer_instance
    exact Hide801.no_atom_max hU TothMixing.unif1 (TothMixing.law_U_fin hU hu hlaw) hu hp hη
  apply tendsto_atTop.2
  intro C
  let ε := η * Real.exp (-C) / 4
  have he : 0 < ε := by unfold ε; positivity
  choose K hk using fun l =>
    necGuessMass hd0 hβ ρ (N l) (e l) (t l) (ht l) (hl l) (B l) (hB l) he
  let A (l : ℕ) := necGuess hd0 β (N l) (e l) (t l) (B l) (K l)
  have hA (l) : Measurable (A l) := necGuessMeas hd0 β (N l) (e l) (t l) (B l) (hm l)
    (fun u => (hB l u).1) (K l)
  have ha (l w) : A l w ∈ Set.Icc (0:ℝ) 1 := necRank _
  have bound := necPredict (ρ := ρ) hY h0 hZ hA ha
    (fun δ hδ hd1 => necGridLimit hd hfull hδ hd1 β K) he
  filter_upwards [bound] with l hsucc
  have hs : Real.exp (-(∑ u, (volume (B l u)).toReal)) ≤ 3 * ε + ε :=
    (hk l).trans (add_le_add_left hsucc ε)
  apply neg_le_neg_iff.mp
  rw [← Real.exp_le_exp]
  exact hs.trans ((by unfold ε; ring_nf; exact le_rfl : 3 * ε + ε ≤ η * Real.exp (-C)).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le hη1))


theorem posRatio {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun l : ℕ => ((l + 2 : ℕ):ℝ) / V d l) atTop (𝓝 0) := by
  have hinf : Tendsto (fun l : ℕ => ((l + 3 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hinf) (fun l => by positivity) ?_
  intro l
  rw [div_le_div_iff₀ (volP d l) (by positivity), one_mul]
  have hsq : (l + 2) * (l + 3) ≤ V d l := calc
    _ ≤ (l + 3)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ V d l := Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ d)
  exact_mod_cast hsq

theorem posLower {d : ℕ} (hd : 3 ≤ d) {β η : ℝ}
    (hh : HitSmall d β) (hsp : ∃ D c : ℝ, ∃ K : ℕ, ∀ l : ℕ, K ≤ l →
      WindowParamsQ31.WindowParamsSpec d l hd β (β+1) D c)
    (ht : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η)) :
    0 < η ∧ η ≤ 1 := by
  obtain ⟨D,c,K,hK⟩ := hsp
  have he := eta_zero hd hh ht
  constructor
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 4)
      (ge_of_tendsto he ((eventually_ge_atTop K).mono (fun l hl => (hK l hl).heta_lo)))
  · exact le_of_tendsto he ((eventually_ge_atTop K).mono (fun l hl => (hK l hl).heta_hi))

theorem longMass : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let _hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal


0 < η ∧ η ≤ 1 ∧ Tendsto (fun l => avg d l β
  (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η))) := by
  intro d hd
  obtain ⟨u, hu, hcut⟩ := Conjectures.EdgePublic.TothTorusCutoffError d hd
  obtain ⟨v, _, hh⟩ := Mark783.hits hd
  obtain ⟨w, _, hw⟩ := WindowParamsQ31.exists_window_params_spec hd
  refine ⟨max u (max v w), hu.trans_le (le_max_left _ _), ?_⟩
  intro β hb
  obtain ⟨huβ,hvw⟩ := max_le_iff.mp hb
  obtain ⟨hvβ,hwβ⟩ := max_le_iff.mp hvw
  obtain ⟨C, _, hbound⟩ := hcut (β+1) (by linarith)
  obtain ⟨D,c,K,_,_,_,hspec⟩ := hw (M := β+1) (by linarith)
  intro X E tip touches Ω _ μ _ bells count hR hm hp quiet step π hπ hpath orbit hit free η
  have ht : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η) := by
    have hφ : Tendsto (fun l : ℕ => CycleWindowQ14.Φ_fn d ((l+2:ℕ):ℝ))
        atTop (𝓝 0) := (phiZero hd).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hz := (hφ.add (posRatio hd)).const_mul C
    rw [zero_add, mul_zero] at hz
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => dist_nonneg) ?_
    intro l
    simp only [Real.dist_eq]
    have hn : l+2 ≤ V d l := calc
      _ ≤ (l+3)^1 := by rw [pow_one]; omega
      _ ≤ V d l := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ d)
    exact (hbound β huβ (by linarith) Ω μ bells hR hm hp π hπ hpath
      l (l+2) 1 0 (by omega) hn le_rfl (by omega)).1
  have hpos := posLower hd (hh β hvβ)
    ⟨D,c,K,fun l h => hspec l β h hwβ (by linarith)⟩ ht
  exact ⟨hpos.1, hpos.2, ht⟩


theorem aligned {d : ℕ} (hd : 3 ≤ d) {β η : ℝ} (hβ : 0 < β) (he : η ∈ Set.Icc (0:ℝ) 1)
    (hh : HitSmall d β) (hmix : Mask847.MixClaim d β η)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Hide801.Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => Hide801.num (N l) (e l) (t l) w u A))
    (hl : ∀ l, Usha409.countLaw β ρ (Hide801.num (N l) (e l) (t l)))
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop)

    {r m : ℕ} {a b : Fin m → Fin r} (ha : Function.Injective a) (hb : Function.Injective b)
    (root : ∀ l, Fin r → X d l) (hir : ∀ᶠ l in atTop, Function.Injective (root l))
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) (hcv : Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0))
    {k : ℕ → ℕ} (u : ∀ l, Fin (k l) → E d l) (A : ∀ l, Fin (k l) → Set ℝ)
    (hA : ∀ l i, MeasurableSet (A l i)) :
  let Q (l) := Hide801.endp (N l) (e l)
  let C (l) := (Fin (k l) → ℕ) × Mat r
  let z (l) (w : W) (i : Fin (k l)) :=
    Hide801.num (N l) (e l) (t l) w (u l i) (A l i \ B l (u l i))
  let c : ∀ l, W → C l := fun l w => (z l w, J (root l) (cut l) (Q l w))
  let R := fun (τ : Perm (Fin m)) l w =>
    devTerm ν P η (root l) (cut l) a b (Q l w) τ
  ∀ (τ : Perm (Fin m)) (G : ∀ l, C l → Test m) (_hG : ∀ l p, good (G l p)),
      (∀ l, Integrable (fun w => R τ l w (G l (c l w))) ρ) ∧
      Tendsto (fun l => ∫ w, R τ l w (G l (c l w)) ∂ρ) atTop (𝓝 0) := by
    have hd0 : 0 < d := by omega
    intro Q C z c R τ G hG
    have hmz (l) : Measurable (z l) :=
      Measurable.of_eval fun i => hm l _ _ ((hA l i).diff (hB l _).1)
    have hmc (l) : Measurable (c l) :=
      (hmz l).prodMk (endp_meas hd0 hβ (N l) (e l) (t l) (ht l) (hm l) (J (root l) (cut l)))
    have hg := Spacing485.pGood U P hu hp
    refine adapt c hmc (R τ) ?_ (fun _ _ _ hf => devBound hf) ?_ ?_ G hG
    · intro l f
      exact endp_meas hd0 hβ (N l) (e l) (t l) (ht l) (hm l)
        (fun σ => devTerm ν P η (root l) (cut l) a b σ τ f)
    · intro l w f g hf hg' bg ε hε h
      exact devGap hP hg he hf hg' bg hε h
    · intro f hf bf g hbg hvis
      refine Mask847.transfer hd hβ hh hmix N e t ht hm hl B hB hv root hir τ
        ha hb hc hcv hf bf (avgBound bf) (recover he hU hP hu hlaw hp hf bf)
        u A hA g hbg ?_
      intro l w v hnum hj
      exact hvis l w v (Prod.ext (funext hnum) hj)


theorem sufficient {d : ℕ} (hd : 3 ≤ d) {β η : ℝ} (hβ : 0 < β) (he : η ∈ Set.Icc (0:ℝ) 1)
    (hh : HitSmall d β) (hmix : Mask847.MixClaim d β η)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Hide801.Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => Hide801.num (N l) (e l) (t l) w u A))
    (hl : ∀ l, Usha409.countLaw β ρ (Hide801.num (N l) (e l) (t l)))
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop)
    : full ν P η ρ N e t B := by
  intro r m a b ha hb L root hr cut hc hcv k u A hA F hF hF'
  have hd0 : 0 < d := by omega
  let Q (l) := Hide801.endp (N l) (e l)
  let C (l) := (Fin (k l) → ℕ) × Mat r
  let z (l) (w : W) (i : Fin (k l)) :=
    Hide801.num (N l) (e l) (t l) w (u l i) (A l i \ B l (u l i))
  let c : ∀ l, W → C l := fun l w => (z l w, J (root l) (cut l) (Q l w))
  have hmz (l) : Measurable (z l) :=
    Measurable.of_eval fun i => hm l _ _ ((hA l i).diff (hB l _).1)
  have hmc (l) : Measurable (c l) :=
    (hmz l).prodMk (endp_meas hd0 hβ (N l) (e l) (t l) (ht l) (hm l) (J (root l) (cut l)))
  have hir : ∀ᶠ l in atTop, Function.Injective (root l) := (eventually_ge_atTop L).mono hr
  let R := fun (τ : Perm (Fin m)) l w =>
    devTerm ν P η (root l) (cut l) a b (Q l w) τ
  have core := aligned hd hβ he hh hmix hU hP hu hlaw hp N e t ht hm hl B hB hv
    ha hb root hir cut hc hcv u A hA
  let G (τ : Perm (Fin m)) (l) (p : C l) := subTest a b τ p.2 (F l p.1 p.2)
  let H (l : ℕ) (w : W) :=
    result ν P η (root l) (cut l) a b (Q l w) (F l (c l w).1 (c l w).2)
  have mh (l) : Measurable (H l) := by
    have m' : Measurable (fun p : C l × W =>
        result ν P η (root l) (cut l) a b (Q l p.2) (F l p.1.1 p.1.2)) :=
      measurable_from_prod_countable_right fun p =>
        endp_meas hd0 hβ (N l) (e l) (t l) (ht l) (hm l)
          (fun σ => result ν P η (root l) (cut l) a b σ (F l p.1 p.2))
    have H' := m'.comp ((hmc l).prodMk measurable_id)
    exact H'
  let v := fun l => 1 / ((cut l : ℝ) + 1) + (cut l : ℝ) / V d l
  have hv' : Tendsto v atTop (𝓝 0) := by
    have hi : Tendsto (fun l => (cut l:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hc
    have h := ((tendsto_atTop_add_const_right atTop 1 hi).const_div_atTop (1:ℝ)).add hcv
    rw [zero_add] at h
    exact h
  refine sumLimit H (fun τ l w => R τ l w (G τ l (c l w)))
    (fun τ l w => R τ l w (fun _ _ => 1)) v hv' mh
    (fun τ => core τ (G τ) (fun l p => feedGood ha b τ p.2 ⟨hF l p.1 p.2,hF' l p.1 p.2⟩))
    (fun τ => core τ (fun _ _ _ _ => 1) (fun _ _ => ?_)) ?_
  · exact ⟨fun _ _ => by norm_num, fun _ _ _ _ _ h _ _ => by simpa using h⟩
  · filter_upwards [hir] with l hroot
    intro w
    exact pointMatch P η hroot (cut l) ha hb (Q l w) ⟨hF _ _ _,hF' _ _ _⟩

end Bl491
end

open Bl491 WindowParamsQ31

theorem Conjectures.EdgePublic.TothFullMarkedConditionalBlThreshold : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let run := fun l w n =>
 ((List.range n).map (fun j => step l (e l w j))).reverse.prod
let endp := fun l w => run l w (N l w)

∀ B : ∀ l, E l → Set ℝ, (∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β) →
let vol := fun l => ∑ u : E l, (MeasureTheory.volume (B l u)).toReal
(Filter.Tendsto vol Filter.atTop Filter.atTop ↔ (
∀ (r m : ℕ) (a b : Fin m → Fin r), Function.Injective a → Function.Injective b →
∀ (L : ℕ) (root : ∀ l, Fin r → X l), (∀ l, L ≤ l → Function.Injective (root l)) →
∀ cut : ℕ → ℕ, Filter.Tendsto cut Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => (cut l:ℝ)/V l) Filter.atTop (nhds 0) →
let d0 := fun (l : ℕ) (σ : Equiv.Perm (X l)) x j =>
 Nat.iterate (σ : X l → X l) j x
let gap := fun (l : ℕ) (σ : Equiv.Perm (X l)) i =>
 ((List.range (V l+1)).filter (fun k => decide (0 < k ∧
  ∃ j, d0 l σ (root l i) k = root l j))).headD 0
let ends := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 d0 l σ (root l i) (gap l σ i) = root l j
let J := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 if gap l σ i ≤ cut l ∧ ends l σ i j then gap l σ i else 0
let event := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 (∀ i, cut l < gap l σ i ↔ ∃ u, a u = i) ∧
 (∀ j, (∀ i, J l σ i j = 0) ↔ ∃ u, b u = j)
let residual := fun (l : ℕ) (σ : Equiv.Perm (X l)) (n : ℕ) =>
 let cnt := fun k : ℕ => ∑ x : X l, if k ≤ len l σ x ∧
   (∀ j : Fin r, ∀ u : Fin (V l), d0 l σ x u.val ≠ root l j)
   then (1:ℝ)/len l σ x else 0
 ((((Finset.range (V l+1)).filter (fun k => (n:ℝ) < cnt k)).sup id:ℕ):ℝ)/V l
let cube := Set.Icc (0:Fin m → ℝ) (fun _ => 1)
let u := fun (t : Fin m → ℝ) (n : ℕ) =>
 ((0::(List.ofFn t).mergeSort (fun x y => decide (x ≤ y)))[n]?).getD 1
let q := fun t (i : Fin m) => u t (i.val+1)-u t i.val
let S := Fin r → Fin r → ℝ
let Y := (S × (Fin r → ℝ) × (Fin r → ℝ) × (ℕ → ℝ))
let obs := fun (l : ℕ) (σ : Equiv.Perm (X l)) => (((fun i j => if ends l σ i j then 1 else 0),
 (fun i => 1/(gap l σ i:ℝ)), (fun i => (gap l σ i:ℝ)/V l), residual l σ) : Y)
let complete := fun (l : ℕ) (σ : Equiv.Perm (X l)) (τ : Equiv.Perm (Fin m)) t θ =>
 (((fun i j => if 0 < J l σ i j ∨ (∃ h, a h = i ∧ b (τ h) = j) then 1 else 0),
 (fun i => if gap l σ i ≤ cut l then 1/(gap l σ i:ℝ) else 0),
 (fun i => ∑ h, if a h = i then η*q t h else 0),
 fun j => η*(1-u t m)*P θ j) : Y)
∀ (k : ℕ → ℕ) (edge : ∀ l, Fin (k l) → E l) (A : ∀ l, Fin (k l) → Set ℝ),
 (∀ l j, MeasurableSet (A l j)) →
∀ F : ∀ l, (Fin (k l) → ℕ) → (Fin r → Fin r → ℕ) → Y → ℝ,
 (∀ l n j y, |F l n j y| ≤ 1) →
 (∀ l n j (x y : Y) (h : ℝ), 0 ≤ h →
  (∀ i v, |x.1 i v-y.1 i v| ≤ h) → (∀ i, |x.2.1 i-y.2.1 i| ≤ h) →
  (∀ i, |x.2.2.1 i-y.2.2.1 i| ≤ h) → (∀ i, |x.2.2.2 i-y.2.2.2 i| ≤ h) →
   |F l n j x-F l n j y| ≤ h) →
Filter.Tendsto (fun l => ∫ w,
 let σ := endp l w
 let f := F l (fun i => num l w (edge l i) (A l i \ B l (edge l i))) (J l σ)
 if event l σ then f (obs l σ) -
  (∑ τ : Equiv.Perm (Fin m), ∫ t in cube, ∫ θ, f (complete l σ τ t θ) ∂ν)/(m.factorial:ℝ)
 else 0 ∂ρ) Filter.atTop (nhds 0))))) := by
  classical
  intro d hd
  obtain ⟨w,hw,hLong⟩ := longMass d hd
  obtain ⟨u,_,hHit⟩ := Mark783.hits hd
  obtain ⟨v,_,hWin⟩ := exists_window_params_spec hd
  refine ⟨max w (max u v), hw.trans_le (le_max_left _ _), ?_⟩
  intro β hβ X₀ E₀ tip touches Ω m μ hμ bells count hr hm hpois quiet st
    π hπ hpath orbit hit free η X₁ E₁ V₁ st₁ len₁
    Θ mθ ν hν U P hU hP hu hlaw hp W mW ρ hρ N e t num ht hn hl run endp B hB vol
  obtain ⟨hwβ,huv⟩ := max_le_iff.mp hβ
  obtain ⟨huβ,hvβ⟩ := max_le_iff.mp huv
  have hβ0 : 0 < β := by linarith only [hw,hwβ]
  obtain ⟨he, he', htend⟩ := hLong β hwβ Ω μ bells hr hm hpois π hπ hpath
  obtain ⟨D,c,K,hD,hc,_,hs⟩ := hWin (M:=β+1) (by linarith only [hvβ])
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) D c :=
    (eventually_ge_atTop K).mono fun l h => hs l β h hvβ (by linarith)
  have hh := hHit β huβ
  have hmix : Mask847.MixClaim d β η := Mask847.maskedMix hd hβ0.le hh hD.le hc sp htend
  have hmain : Tendsto vol atTop atTop ↔ full ν P η ρ N e t B :=
    ⟨sufficient (η:=η) (ν:=ν) (ρ:=ρ) hd hβ0 ⟨he.le,he'⟩ hh hmix hU hP hu hlaw hp N e t ht hn hl B hB,
    necessary (ν:=ν) hd hβ0 he he' hU hP hu hlaw hp ρ N e t ht hn hl B hB⟩
  rw [hmain]
  simp only [full, Hide801.endp, Hide801.num, Bl491.obs, compView, Mark783.event,
    Mark783.J, Mark783.ends, Mark783.gap, Mark783.d0, V, step, Spacing485.q, Spacing485.u,
    Spacing485.cube, X₁, E₁, V₁, st₁, len₁, num, run, endp]
  have hite {α : Type} {p : Prop} {a b : Decidable p} : @ite α p a = @ite α p b :=
    congrArg (fun s => @ite α p s) (Subsingleton.elim _ _)
  have hcond {α : Type} {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p = q) :
      @ite α p a = @ite α q b := by
    subst q
    exact hite
  congr! <;> try exact hite
  all_goals try simp only [Mark783.J, Mark783.ends, Mark783.gap, Mark783.d0, V]
  all_goals congr!; try exact hite
  all_goals apply hcond
  all_goals congr!; exact hite
