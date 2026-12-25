import Mathlib.LinearAlgebra.Vandermonde
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice2
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B02
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B03
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B05
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B06
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B07

/-!
Coarse module `B08` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.Transcendence.TensorRate.Recession
  OAI.NumberTheory.Transcendence.TensorRate.PlaneProfile
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Interpolation
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Estimates
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Packing
  OAI.NumberTheory.Transcendence.TensorRate.Copy.OperatorBounds
  OAI.NumberTheory.Transcendence.TensorRate.Copy.SeparableMask
  OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Readings
-/


/-! ### OAI.NumberTheory.Transcendence.TensorRate.Recession -/
/-!
# Dilation

Compare `ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.Plane` (esp. affine combinations,
zoom) and, for tangent prices, OAI SpectralBooks.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical
open Filter Topology

variable {K E F S : Type} [Field K] [Field F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Price K E}

namespace Expand

lemma convex [PriceHull] (hd : p.d = dist) (x : Obj K S) (f g : S → E)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    p (Obj.map (fun i => (1-t) • f i + t • g i) x) ≤
      (1-t) * p (Obj.map f x) + t * p (Obj.map g x) := by
  refine PriceHull.joint _ _ _ _ _ _ ht (fun i => ?_) (fun i => ?_)
  · rw [hd, ← AffineMap.lineMap_apply_module,
      dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [hd, ← AffineMap.lineMap_apply_module,
      dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

lemma tip [PriceHull] (hd : p.d = dist) (x : Obj K S) (f : S → E) (v : E)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    p (Obj.map (fun i => (1-t) • f i + t • v) x) ≤ (1-t) * p (Obj.map f x) := by
  simpa only [p.colocate,mul_zero,add_zero] using convex hd x f (fun _ => v) ht

lemma add_le [PriceHull] (hd : p.d = dist) (x : Obj K S) (f : S → E) (v : E) :
    p (Obj.map (fun i => f i + v) x) ≤ p (Obj.map f x) := by
  apply le_of_tendsto (Crossing.tendsto_place p x (l := 𝓝[>] (0:ℝ))
    (fun t i => (1-t) • f i + v) _ (fun i => ?_))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    have h := tip hd x f (t⁻¹ • v) ⟨ht.1.le,ht.2.le⟩
    simp_rw [smul_inv_smul₀ ht.1.ne'] at h
    exact h.trans (mul_le_of_le_one_left (p.nonneg _) (sub_le_self _ ht.1.le))
  · rw [hd,← tendsto_iff_dist_tendsto_zero]
    have h : Continuous (fun t : ℝ => (1-t) • f i + v) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

lemma add [PriceHull] (hd : p.d = dist) (v : E) (x : Obj K E) :
    p (Obj.map (· + v) x) = p x :=
  le_antisymm (by simpa [Obj.map_id] using add_le hd x id v)
    (by simpa only [add_neg_cancel_right,show (fun i : E => i) = id from rfl, Obj.map_id] using add_le hd x (· + v) (-v))

def ratio (p : Price K E) (r : ℝ) (x : Obj K E) : ℝ :=
  p (Obj.map (r • ·) x) / r

lemma zoom (hd : p.d = dist) {r : ℝ} (hr : 0 < r) :
    ∃ q : Price K E, (q : Obj K E → ℝ) = ratio p r ∧ q.d = dist := by
  refine ⟨(p.pull (r • ·)).scale r⁻¹ (by positivity), funext fun x => ?_, ?_⟩
  · rw [Price.scale_apply,Price.pull_apply,inv_mul_eq_div,ratio]
  funext a b
  rw [Price.d_scale, Price.d_pull, hd, dist_smul₀, Real.norm_of_nonneg hr.le,
    inv_mul_cancel_left₀ hr.ne']

lemma mono [PriceHull] (hd : p.d = dist) (x : Obj K E) :
    MonotoneOn (fun r => ratio p r x) (Set.Ioi 0) := by
  intro r (hr : 0 < r) s (hs : 0 < s) h
  have g := tip hd x (s • ·) 0 (t := 1 - r/s)
    ⟨sub_nonneg.mpr ((div_le_one hs).mpr h),sub_le_self _ (by positivity)⟩
  simp only [smul_zero, add_zero, sub_sub_cancel, smul_smul, div_mul_cancel₀ _ hs.ne'] at g
  unfold ratio
  rw [div_le_iff₀ hr]
  exact g.trans_eq (by ring)

lemma one (p : Price K E) (x : Obj K E) : ratio p 1 x = p x := by
  rw [ratio,show ((1:ℝ) • ·) = id from funext (one_smul ℝ), Obj.map_id, div_one]

lemma system (hd : p.d = dist) {l : Filter ℝ} [l.NeBot] (pos : ∀ᶠ r in l, 0 < r)
    (hom : ∀ t : ℝ, 0 < t → Tendsto (t * ·) l l)
    (lim : ∀ x, ∃ z, Tendsto (fun r => ratio p r x) l (𝓝 z)) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      ∀ x, Tendsto (fun r => ratio p r x) l (𝓝 (q x)) := by
  choose q h using lim
  have : IsPrice q := by
    refine Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr h) ?_
    filter_upwards [pos] with r hr
    obtain ⟨w,e,_⟩ := zoom hd hr
    rw [← e]
    exact w.spec
  refine ⟨⟨q,this⟩,?_,?_,h⟩
  · funext a b
    refine tendsto_nhds_unique (h _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [pos] with r hr
    obtain ⟨w,e,d⟩ := zoom hd hr
    rw [← e,← d]
    rfl
  intro t ht x
  refine tendsto_nhds_unique (h _) ((((h x).comp (hom t ht)).const_mul t).congr ?_)
  intro r
  simp only [Function.comp_apply,ratio,Obj.map_map,Function.comp_def,smul_smul,
    mul_comm r t,mul_div_assoc',mul_div_mul_left _ _ ht.ne']

lemma gloss (σ : F →+* K) (hc : ConeRates (p : Obj K E → ℝ)) :
    ConeRates (back σ p : Obj F E → ℝ) := by
  intro t ht x
  rw [back_obj,← Obj.map_base,hc t ht]; rfl

end Expand

open Expand

theorem Recession.of_prerequisites [PriceHull] : Recession where
  translate _ := add
  ratio _ := mono
  up {K E} _ _ _ p hd := by
    have lim (x) : ∃ z, Tendsto (fun r => Expand.ratio p r x) atTop (𝓝 z) := by
      have h : Monotone (fun r => Expand.ratio p (max r 1) x) :=
        fun _ _ k => mono hd x (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by positivity)) (by gcongr)
      refine ⟨_,(tendsto_atTop_ciSup h ?_).congr' ?_⟩
      · obtain ⟨M,s,k⟩ := Price.bound dist x
        refine ⟨M,?_⟩
        rintro _ ⟨r,rfl⟩
        obtain ⟨w,e,d⟩ := zoom hd (r := max r 1) (by positivity)
        dsimp only
        rw [← e]; exact k w (by rw [d]; exact fun _ _ _ _ => le_rfl)
      · filter_upwards [eventually_ge_atTop 1] with r hr using by rw [max_eq_left hr]
    obtain ⟨q,d,c,h⟩ := system hd (eventually_gt_atTop 0)
      (fun t ht => tendsto_id.const_mul_atTop ht) lim
    refine ⟨q,d,c,fun x => ge_of_tendsto (h x) ?_,h⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    simpa only [one] using mono hd x (Set.mem_Ioi.mpr zero_lt_one) (zero_lt_one.trans_le hr) hr
  down p hd := by
    obtain ⟨q,d,c,h⟩ := system hd (l := 𝓝[>] 0) self_mem_nhdsWithin
      (fun t ht => tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge)
      (fun x => ⟨_,(mono hd x).tendsto_nhdsGT ⟨0,by
        rintro _ ⟨r,hr,rfl⟩
        exact div_nonneg (p.nonneg _) (le_of_lt hr)⟩⟩)
    refine ⟨q,d,c,fun x => le_of_tendsto (h x) ?_,h⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    simpa only [one] using mono hd x hr.1 (Set.mem_Ioi.mpr zero_lt_one) hr.2.le

theorem FlatDilation.of_prerequisites [Recession] [ModularLaws] : FlatDilation := by
  intro K E _ _ _ p hd
  obtain ⟨_,_,σ,q,rfl,m⟩ := serve p
  rw [back_d] at hd
  refine ⟨fun v x => ?_,fun x => ?_,?_⟩
  · rw [back_obj,← Obj.map_base,Recession.translate q hd]; rfl
  · simp only [back_obj,← Obj.map_base]
    exact Recession.ratio q hd _
  obtain ⟨w,d,c,k,h⟩ := Recession.up q hd
  have l (x) :
      Tendsto (fun r : ℝ => back σ q (Obj.map (r • ·) x) / r)
        atTop (𝓝 (back σ w x)) := by
    simp only [back_obj,← Obj.map_base]
    exact h _
  refine ⟨back σ w,(back_d ..).trans d,gloss _ c,fun _ => k _,l,?_,?_,m _⟩
  · intro x r hr
    simp only [back_obj,← Obj.map_base]
    apply (div_le_iff₀' hr).mpr
    rw [← c r hr]
    exact k _
  · intro I x y hy f
    apply le_of_tendsto_of_tendsto (l _) (l _)
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [Obj.map_map,Obj.map_map]
    exact div_le_div_of_nonneg_right (hy _) hr

theorem LowerDilation.of_prerequisites [Recession] [ModularLaws] : LowerDilation := by
  intro K E _ _ _ p hd
  obtain ⟨_,_,σ,q,rfl,m⟩ := serve p
  rw [back_d] at hd
  obtain ⟨w,d,c,k,h⟩ := Recession.down q hd
  refine ⟨back σ w,(back_d ..).trans d,gloss _ c,fun _ => k _,fun x => ?_,m _⟩
  simp only [back_obj,← Obj.map_base]
  exact h _

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.PlaneProfile -/
/-!
# Profile correspondence

Builds closely on Tensor.Flat.Profile (sharp direct-sum rule),
TensorPrice (profile associated to a price), etc.
Compare ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.Base.profile (TensorPrice to conic profile,
given plane geometry and minimality). Here also the reverse
direction, and matching all exacts.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor Flat
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K : Type} [Field K]

/-- Exponential rates criterion. -/
structure ProfileLaws (f : Obj K Plane → ℝ) (w : Finset Plane → ℝ) : Prop where
  zero : f 0 = 0
  pos {x} : x ≠ 0 → 0 < f x
  mul (x y) : f (x*y) = f x * f y
  res {x y} : x.Res y → f y ≤ f x
  pair (a b) : w {a,b} = dist a b
  scale (s : Finset Plane) : 2 ≤ s.card → 0 < w s
  direct {J X : Type} [Fintype J] [Finite X] [Nonempty X]
    (s : Finset Plane) (hs : 2 ≤ s.card)
    (L : Layout Plane X) (hL : L.supp ⊆ s)
    (t : J → X → K) (ht : ∀ a ∈ s, Reads L t a) :
    SoftEq (w s) (f (Raw.of L (∑ j, t j)).obj) (fun j => f (Raw.of L (t j)).obj)

section

variable {f : Obj K Plane → ℝ} {w : Finset Plane → ℝ}

lemma ProfileLaws.nn (h : ProfileLaws f w) (x) : 0 ≤ f x := by
  by_cases hx : x = 0
  · rw [hx,h.zero]
  exact (h.pos hx).le

lemma ProfileLaws.one (h : ProfileLaws f w) : f 1 = 1 :=
  mul_left_cancel₀ (h.pos one_ne_zero).ne' (by rw [← h.mul,one_mul,mul_one])

lemma ProfileLaws.settings [WidthScale] (h : ProfileLaws f w) (s : Finset Plane) :
    Scaled (fun x => Real.logb 2 (f (Obj.map (Subtype.val : s → Plane) x))) ∧
      (2 ≤ s.card → Real.logb 2 (f (Raw.label K (Subtype.val : s → Plane) (Fin 2)).obj) =
        w s) := by
  let i : s → Plane := Subtype.val
  by_cases hs : 2 ≤ s.card
  · have hz := h.scale s hs
    have : Nontrivial (↥s) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
    let g (x : Obj K s) := f (Obj.map i x) ^ (w s)⁻¹
    have hp : IsPoint g := {
      nonneg := fun x => Real.rpow_nonneg (h.nn _) _
      zero := by simp [g,h.zero,Real.zero_rpow (inv_pos.mpr hz).ne']
      one := by simp [g,h.one]
      mul := fun x y => by simp only [g,map_mul,h.mul, Real.mul_rpow (h.nn _) (h.nn _)]
      res := fun e => Real.rpow_le_rpow (h.nn _) (h.res (e.map i)) (by positivity)
      direct := by
        intro J X _ _ L t hr
        cases isEmpty_or_nonempty X
        · have (u : X → K) : (Raw.of L u).obj = 0 :=
            Raw.obj_zero.mpr (Subsingleton.elim _ _)
          simp [this,g,h.zero,Real.zero_rpow (inv_pos.mpr hz).ne']
        have hsupp : (L.map i).supp ⊆ s := by
          rw [Layout.supp_map]
          rintro _ ⟨a,_,rfl⟩
          exact a.property
        have hr' : ∀ a ∈ s, Reads (L.map i) t a := fun a ha _ _ _ _ hm hn he =>
          hr ⟨a,ha⟩ _ _ _ _ hm hn (he ⟨a,ha⟩ rfl)
        have d := h.direct s hs _ hsupp t hr'
        rw [SoftEq, ite_eq_left hz] at d
        exact d
    }
    have log (x) : Real.logb 2 (f (Obj.map i x)) = w s * Real.logb 2 (g x) := by
      by_cases hx : x = 0
      · simp [hx,h.zero,hp.zero]
      have hp : 0 < f (Obj.map i x) := h.pos (by simpa)
      unfold g
      rw [Real.logb_rpow_eq_mul_logb_of_pos hp, mul_inv_cancel_left₀ hz.ne']
    refine ⟨Or.inr ⟨⟨g,hp⟩, _, hz, log⟩, fun _ => ?_⟩
    have := log (Raw.label K id (Fin 2)).obj
    rw [← Raw.map_obj, Raw.map_label, Function.comp_id] at this
    exact this.trans (WidthScale.of_point ⟨g,hp⟩ hz.le).2
  · refine ⟨Or.inl fun x => ?_, fun e => (hs e).elim⟩
    have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Fintype.card_coe]; omega)
    by_cases hx : x = 0
    · simp [hx,h.zero]
    have e := le_antisymm (h.res ((res_lone one_ne_zero x).map i))
      (h.res ((res_lone hx 1).map i))
    change Real.logb 2 (f (Obj.map i x)) = 0
    rw [e,map_one,h.one,Real.logb_one]

lemma ProfileLaws.rates [WidthScale] [Placements] (h : ProfileLaws f w) :
    ∃ p : Rates K Plane, p.d = dist ∧ ∀ x, p x = Real.logb 2 (f x) := by
  let p : Rates K Plane := ⟨fun x => Real.logb 2 (f x), fun s => (h.settings s).1⟩
  refine ⟨p, ?_, fun _ => rfl⟩
  funext a b
  have hr := Placements.rules p
  by_cases he : a = b
  · rw [he,hr.d_self, dist_self]
  let s : Finset Plane := {a,b}
  rw [← hr.width_pair, ← h.pair]
  have e : Set.range (cond · a b) = Set.range (Subtype.val : s → Plane) := by
    ext x
    simp [s, eq_comm, or_comm]
  refine Eq.trans (le_antisymm (hr.width_mono _ _ e.subset)
    (hr.width_mono _ _ e.symm.subset)) ((h.settings s).2 (by simp [s,he]))

end

lemma width_pos_pair (s : Finset Plane) (hs : 2 ≤ s.card) : 0 < Flat.width s := by
  obtain ⟨a,ha,b,hb,he⟩ := Finset.one_lt_card.mp hs
  have hp : 0 < Flat.width {a,b} := by rw [Flat.Cap.width_pair]; exact dist_pos.mpr he
  exact hp.trans_le (ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_mono (Finset.insert_nonempty ..)
    (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)))

lemma Exact.cal {H : Obj K Plane → ℝ} (h : Exact H) :
    ProfileLaws (expPrice H) Flat.width where
  zero := by simp [expPrice]
  pos := fun hx => by simp [expPrice,hx,Real.exp_pos]
  mul x y := by
    by_cases hx : x = 0
    · simp [expPrice,hx]
    by_cases hy : y = 0
    · simp [expPrice,hy]
    simp [expPrice,hx,hy,h.mul hx hy,Real.exp_add]
  res {x y} e := by
    by_cases hy : y = 0
    · simp [expPrice,hy]
      split <;> positivity
    simpa [expPrice,hy,e.ne hy] using h.res e hy
  pair := Flat.Cap.width_pair
  scale := width_pos_pair
  direct s hs := h.direct s (Finset.card_pos.mp (by omega))

theorem ExactProfile.of_prerequisites [WidthScale] [Placements] (flat : FlatLaw) :
    ExactProfile := by
  intro K _ H
  constructor
  · intro h
    obtain ⟨p, hd, hp⟩ := h.cal.rates
    have hp' (x) : p x = H x / Real.log 2 := by
      by_cases hx : x = 0
      · simp [hp,expPrice,hx,h.zero]
      rw [hp, expPrice, ite_eq_right hx, Real.logb, Real.log_exp]
    refine ⟨p, hd, fun r hr x => ?_, fun x => (eq_div_iff
      (Real.log_pos (by norm_num)).ne').mp (hp' x)⟩
    rw [hp',hp',h.cone r hr x,mul_div_assoc]
  · rintro ⟨p, hd, hc, hm⟩
    obtain ⟨F, _, σ, _, _, q, h⟩ := p.big
    have hc' (x) : expPrice H x = p.ρ x := by
      simp [expPrice, Rates.ρ, ← hm,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm]
    constructor
    · rw [← hm, ← h,map_zero]
      simp
    · intro x y e hy
      rw [← hm, ← hm, ← h, ← h]
      exact mul_le_mul_of_nonneg_right (q.res (e.base σ)) (Real.log_nonneg (by norm_num))
    · intro r hr x
      rw [← hm, hc r hr, mul_assoc,hm]
    · intro x y hx hy
      rw [← hm, ← hm, ← hm, ← h, ← h, ← h,map_mul,q.mul (by simpa) (by simpa), add_mul]
    · intro J X _ _ s hs L hL t ht
      have := hs.to_subtype
      have e : p.width (Subtype.val : s → Plane) = W s := by
        simpa [Function.comp_def] using flat p (Set.univ : Set Plane) (convex_univ) Subtype.val
          (fun _ _ => by rw [hd]; rfl) (fun a : s => ⟨a.1,trivial⟩)
      simp only [hc', show Flat.width s = W s from rfl, ← e]
      exact (Placements.rules p).direct Subtype.val L
        (fun a ha => ⟨⟨a,hL ha⟩,rfl⟩) t (fun a => ht a a.property)

namespace Evaluate

-- Compare ThermalPrice.Cold chip_ind.
lemma rep (x : Obj K Plane) :
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X)
      (L : Layout Plane X) (t : X → K), x = (Raw.of L t).obj := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  cases isEmpty_or_nonempty r.X
  · rw [Raw.obj_zero.mpr (Subsingleton.elim _ _)]
    exact ⟨Unit,inferInstance,inferInstance,.subsingle ..,0,(Raw.obj_zero.mpr rfl).symm⟩
  · exact ⟨_,_,‹Nonempty r.X›,r.lay,r.val,rfl⟩

lemma quoted (v : Profile) (hv : v.Tight) :
    ∃ f : Obj ℂ Plane → ℝ, ProfileLaws f v.overhead ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        f (Raw.of L t).obj = v.ρ L t := by
  choose A fin ne M m e using fun (x : Obj ℂ Plane) => rep x
  let f : Obj ℂ Plane → ℝ := fun x => v.ρ (M x) (m x)
  have eq {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) :
      f (Raw.of L t).obj = v.ρ L t := by
    let x := (Raw.of L t).obj
    have e₁ : (Raw.of L t).obj.Res (Raw.of (M x) (m x)).obj := by
      rw [← e]; exact Obj.Res.refl _
    have e₂ : (Raw.of (M x) (m x)).obj.Res (Raw.of L t).obj := by
      rw [← e]; exact Obj.Res.refl _
    exact le_antisymm (v.mono (Obj.res_obj.mp e₁)) (v.mono (Obj.res_obj.mp e₂))
  refine ⟨f, { zero := ?_
               pos := ?_
               mul := ?_
               res := ?_
               pair := hv
               scale := fun _ => hv.pos
               direct := ?_ }, eq⟩
  · let L : Layout Plane Unit := .subsingle ..
    simpa [Raw.obj_zero.mpr (show (Raw.of L (0 : Unit → ℂ)).val = 0 from rfl),
      v.zero] using eq L 0
  · intro x hx
    exact zero_lt_one.trans_le (v.one_le _ (Raw.obj_ne.mp ((e x) ▸ hx)))
  · intro x y
    rw [e x,e y,eq,eq]
    exact (eq _ _).trans (v.mul ..)
  · intro x y h
    have g : (Raw.of (M x) (m x)).obj.Res (Raw.of (M y) (m y)).obj := by
      rwa [← e, ← e]
    exact v.mono (Obj.res_obj.mp g)
  · intro J X _ _ _ s hs L hL t ht
    simp only [SoftEq, ite_eq_left (hv.pos hs), eq]
    exact v.direct (fun a ha _ _ _ _ he hi hj => ht a ha _ _ _ _ hi hj he)
      (Finset.card_pos.mp (by omega)) hL (hv.pos hs)

def Tracks (v : Profile) (p : Price ℂ Plane) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
    p.ρ (Raw.of L t).obj = v.ρ L t

lemma priced [WidthScale] [Placements] [PriceCorrespondence] (v : Profile) (hv : v.Tight) :
    ∃ p : Price ℂ Plane, p.d = dist ∧ Tracks v p := by
  obtain ⟨f,h,g⟩ := quoted v hv
  obtain ⟨q,d,hq⟩ := h.rates
  let p : Price ℂ Plane := ⟨_, PriceCorrespondence.price (WidthScale.notNF ℂ) q⟩
  have this (x) : p.ρ x = f x := by
    by_cases hx : x = 0
    · simp [hx,h.zero]
    rw [Price.ρ_of _ hx]
    change (2:ℝ) ^ q x = _
    rw [hq, Real.rpow_logb (by norm_num) (by norm_num) (h.pos hx)]
  exact ⟨p,d,fun L t => (this _).trans (g L t)⟩

variable {p : Price ℂ Plane} {v : Profile}

/- Compare/adapt Cube.Plane. -/
lemma Tracks.log (h : Tracks v p)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) :
    v.log L t = p (Raw.of L t).obj := by
  rw [Profile.log, ← h, Full.log]

lemma Tracks.nats (h : Tracks v p) (σ : K →+* ℂ)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K) :
    p (Obj.base σ (Raw.of L t).obj) * Real.log 2 = Real.log (v.ρ L (σ ∘ t)) := by
  rw [ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.Score.logρ_eq, h.log]; rfl

lemma profiled (p : Price ℂ Plane) (hd : p.d = dist) :
    ∃ v : Profile, v.Tight ∧ Tracks v p := by
  obtain ⟨v,g⟩ := TensorPrice.profile p
  have h : Tracks v p := fun L t => (g L t).symm
  refine ⟨v, ?_, h⟩
  intro a b
  rw [← hd]
  have e := h.log (Layout.wire a b (Fin 2)) (wire _ ℂ)
  rw [Profile.log, v.wire_eq, Real.logb_rpow (by norm_num) (by norm_num),
    show bits (Fin 2) = 1 by norm_num [bits], mul_one] at e
  exact e

-- Semitrivial decomposition, as in the comment on Score.Conic.
lemma Tracks.cone (h : Tracks v p) (hc : ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.Score.Conic v) :
    ConeRates (p : Obj ℂ Plane → ℝ) := by
  have le {r : ℝ} (hr : 0 < r) (x) : p (Obj.map (r • ·) x) ≤ r * p x := by
    obtain ⟨X,_,_,L,t,rfl⟩ := rep x
    have a := hc L t id id hr.le (le_refl 0)
    simp only [id_eq, zero_smul, add_zero, Layout.map_id, zero_mul, h.log] at a
    exact a
  intro r hr x
  refine le_antisymm (le hr x) ((le_inv_mul_iff₀ hr).mp ?_)
  have e := le (inv_pos.mpr hr) (Obj.map (r • ·) x)
  simpa [Obj.map_map, show (r⁻¹ • ·) ∘ (r • ·) = (id : Plane → Plane) from
    funext fun _ => inv_smul_smul₀ hr.ne' _, Obj.map_id] using e

lemma Tracks.conic [PriceHull] (h : Tracks v p) (hd : p.d = dist)
    (hc : ConeRates (p : Obj ℂ Plane → ℝ)) :
    ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.Score.Conic v := by
  intro S X _ _ L t f g a b ha hb
  rw [h.log,h.log,h.log]
  let x := (Raw.of L t).obj
  have d (j : S → Plane) {r : ℝ} (hr : 0 ≤ r) :
      p (Obj.map (fun i => r • j i) x) = r * p (Obj.map j x) := by
    rcases hr.eq_or_lt with e|hr
    · simp [← e,p.colocate]
    rw [← hc r hr, Obj.map_map]; rfl
  have e := Expand.convex hd x (fun i => a • f i) (fun i => b • g i)
    (t := 1/2) ⟨by norm_num,by norm_num⟩
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,d f ha,d g hb,← mul_add] at e
  simp only [← smul_add] at e
  rw [d _ (by norm_num)] at e
  exact le_of_mul_le_mul_left e (show (0:ℝ) < 1/2 by norm_num)

open Filter Topology

lemma extension [WidthScale] [Recession] (σ : K →+* ℂ)
    (r : Rates K Plane) (hd : r.d = dist)
    (hc : ConeRates (r : Obj K Plane → ℝ)) :
    ∃ q : Price ℂ Plane, q.d = dist ∧ ConeRates (q : Obj ℂ Plane → ℝ) ∧
      ∀ x, q (Obj.base σ x) = r x := by
  obtain ⟨p,ph⟩ := r.2.lift σ (WidthScale.notNF ℂ)
  have pd : p.d = dist := by rw [← hd]; funext a b; exact ph.d a b
  obtain ⟨q,qd,qc,_,lim⟩ := Recession.up p pd
  refine ⟨q,qd,qc,fun x => tendsto_nhds_unique (lim _) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Obj.map_base,ph,hc _ ht,mul_div_cancel_left₀ _ ht.ne']

end Evaluate
open Evaluate

theorem ProfileSpan.of_prerequisites [WidthScale] [PriceCorrespondence] [Placements]
    [Recession] [PriceHull] (meaning : ExactProfile) : ProfileSpan where
  price := priced
  profile := profiled
  restrict {K} _ σ v hv hc := by
    obtain ⟨p,pd,t⟩ := priced v hv
    let r : Rates K Plane := ⟨_, (PriceCorrespondence.rates p).base σ⟩
    refine ⟨(fun x => r x * Real.log 2),
      (meaning _).mpr ⟨r,?_,?_,fun _ => rfl⟩, fun L u => t.nats σ L u⟩
    · rw [← pd]
      have lift : PriceLift σ (r : Obj K Plane → ℝ) p := fun _ => rfl
      funext a b; exact (lift.d a b).symm
    · intro d hd x
      change p (Obj.base _ _) = _
      rw [← Obj.map_base,t.cone hc d hd]
  extend σ H h := by
    obtain ⟨r,hd,hc,hm⟩ := (meaning H).mp h
    obtain ⟨p,pd,pc,ph⟩ := extension σ r hd hc
    obtain ⟨v,hv,t⟩ := profiled p pd
    refine ⟨v,hv,t.conic pd pc,?_⟩
    intro X _ _ L u
    rw [← hm, ← ph, t.nats]
  nats p hd hc := (meaning _).mpr ⟨⟨_,PriceCorrespondence.rates p⟩,hd,hc,fun _ => rfl⟩

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Interpolation -/
/-!
# Operational details of moving and copying

Including more explicit supply certificates. In particular for
the interpolation operation by local maps, we can use integral
local maps. Even branch-by-branch and with any endpoint choice:
one tensor to act on all endpoint inputs of that alternative, by
contracting against them, with an average charge estimate measuring
the needed resources (wires).
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

namespace Interpolation

variable {E K X Y J Ω : Type}

/-! ## Interpolation -/

/-- Labels with at most two ports. -/
def TwoPort (w : Bundle E) : Prop := ∀ j, Nat.card (w.P j) ≤ 2

/-- Act on an input with an integral kernel (one branch). -/
def act [Field K] [Fintype X] (f : Y → X → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, (f y x : K) * v x

/-- Stack the branches. -/
def stack [Fintype J] (f : J → Y → X → ℤ) (sel : J → Ω)
    (y : Y) (e : Ω) (x : X) : ℤ :=
  ∑ j, if sel j = e then f j y x else 0

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  [Fintype X] [Fintype J] [Fintype Ω]
variable (s : Finset E) (cap : ℕ) (err : ℝ) (μ : Ω → ℝ)
  (L : Layout E X) (src : Ω → Layout E X)
  (r : Bundle E) (f : J → X × r.Index → X → ℤ)
  (w : J → Ω → Bundle E)

/-- Interpolation resources. Kernel supply: obtain the integral
kernel itself by local restriction (`Res`), so action is contraction. -/
structure KernelBounds : Prop where
  returned : Returned s cap r
  ports : TwoPort r
  size : bits J ≤ err
  unity (y x) : ∑ j, f j y x = if x = y.1 then r.Y ℤ y.2 else 0
  bound (y) : ∑ j, ∑ x, ‖f j y x‖ ≤ 2 ^ cap
  supply (j e) :
    (w j e).On s ∧ TwoPort (w j e) ∧
      (w j e).layout.Res ((w j e).Y ℤ)
        ((L.prod r.layout).prod (src e)) (Function.uncurry (f j))
  average (j) :
    W s * bits J + ∑ e, μ e * (w j e).charge W ≤ err + r.charge W

variable (K) [RCLike K]

/-- Also the resulting operators and cost. -/
structure KernelCost : Prop extends KernelBounds s cap err μ L src r f w where
  stack_mass (sel : J → Ω) (y) : mass (stack f sel y) ≤ 2 ^ cap
  identity (sel : J → Ω) (x) : mix (stack f sel) (fun _ => x) = tmul x (r.Y K)
  expand (sel) (x : Ω → X → K) : mix (stack f sel) x = ∑ j, act (f j) (x (sel j))
  choose (c : Ω → ℝ) :
    ∃ sel : J → Ω,
      (∀ j, W s * bits J + c (sel j) + (w j (sel j)).charge W ≤
        (∑ e, μ e * c e) + err + r.charge W) ∧
      ∀ (p : Price K E), distortion W s p = 1 →
      ∀ (x : Ω → X → K) (u : ℝ),
        (∀ e, Fits p (tensorObj (src e) (x e)) (c e + u)) →
        Fits p (tensorObj (L.prod r.layout) (mix (stack f sel) x))
          ((∑ e, μ e * c e) + u + err + r.charge W)

end

/-- Interpolation theorem. -/
def InterpolationBound (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] : Prop :=
  ∀ (s : Finset E) (I : Type) [Fintype I] (R ε : ℝ), 0 < ε →
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (D : I → Type) [∀ i, Fintype (D i)], (∑ i, bits (D i)) ≤ R * n →
    ∀ (Ω : Type) [Fintype Ω] (choice : Ω → I → Bool)
      (μ : Ω → ℝ), (∀ e, 0 ≤ μ e) → (∑ e, μ e) = 1 →
    ∀ a b : I → E,
    let t i := ∑ e, if choice e i then μ e else 0
    let z i := (1 - t i) • a i + t i • b i
    let loc e i := if choice e i then b i else a i
    let X := ∀ i, D i
    (∀ i, a i ∈ s ∧ b i ∈ s ∧ z i ∈ s) →
    ∃ (r : Bundle E) (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (f : J → X × r.Index → X → ℤ) (w : J → Ω → Bundle E),
      KernelCost K s (C*n) (ε*n) μ (legs D z) (fun e => legs D (loc e)) r f w

/-! ## Copying -/

/-- Place a leg at y and also append catalyst legs. -/
abbrev output (L : Layout E X) (y : E) (J : Type) (r : Bundle E) :=
  (L.prod (Layout.atom y J)).prod r.layout

/-- Table specifying a mask given readings. -/
abbrev Lookup (a : Finset E) (J : Type) (r : Bundle E) :=
  ((a → J) × J) × r.Index → Bool

def mask {a : Finset E} {r : Bundle E} (q : Lookup a J r)
    (g : a → X → J) (v : (X × J) × r.Index) : Bool :=
  q (((fun i => g i v.1.1), v.1.2), v.2)

abbrev stations (a : Finset E) (D : Type) :=
  Layout.shared ((↑) : a → E) D

section
variable (K) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
variable (s a : Finset E) (y : E) (cap err : ℝ)
  (j : X → J) (r : Bundle E) (q : Lookup a J r)
  (D : Type)

/-- Copying resources. The mask itself is a local restriction of
a single shared label on `insert y a`, with readings as legs
(so it needn't depend on original indices by any other pathway). -/
structure MaskBounds : Prop where
  returned : Returned s cap r
  at_readers (i) : r.ends i = a
  good (x d k) :
    q (((fun _ => j x),d),k) = true ↔ d = j x ∧ r.Agree k
  sparse (v) : q v = true → v.1.2 ∈ Set.range j
  supply :
    (stations (insert y a) D).Res (shared _ D K) (output (stations a J) y J r)
      (fun v => if q v then 1 else 0)
  charge :
    W (insert y a) * bits D ≤
      (W (insert y a) - W a) * bits J + err + r.charge W
  local_case (h : y ∈ a) :
    IsEmpty r.J ∧ Subsingleton D ∧
      ∀ v, q v = true ↔ v.1.2 = v.1.1 ⟨y, h⟩ ∧ v.1.2 ∈ Set.range j
  wire_case : a.card = 1 → IsEmpty r.J ∧ Nat.card D ≤ Nat.card J

variable [Fintype X] [Fintype J]

/-- With the resulting cost bounds for the operator. -/
structure MaskCost : Prop extends MaskBounds K s a y cap err j r q D where
  size (g : a → X → J) : bits {v // mask q g v = true} ≤ 2 * bits X + bits r.Index
  identity (g : a → X → J) (x : X → K) (read : ∀ i : a, ∀ v, x v ≠ 0 → g i v = j v) :
    masked (mask q g) x = tmul (copied j x) (r.Y K)
  cost (L : Layout E X) (g : a → X → J) (hg : ∀ i : a, L.At i (g i))
      (x : X → K) (c : ℝ) (h : Cost W s (tensorObj L x) c) :
    Cost W s (tensorObj (output L y J r) (masked (mask q g) x)) (c + W (insert y a) * bits D)

end

def CopyAtSite (K : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (s a : Finset E) (y : E) (limit cap err : ℝ) : Prop :=
  ∀ (X J : Type) [Fintype X] [Fintype J] [Nonempty J],
    min (bits X) (bits J) ≤ limit →
    ∀ (j : X → J), ∃ (r : Bundle E) (q : Lookup a J r)
      (D : Type) (_ : Fintype D) (_ : Nonempty D),
      MaskCost K s a y cap err j r q D

/-- Copying theorem. -/
def CopyBound (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] : Prop :=
  ∀ (s : Finset E) (R ε : ℝ), 0 < ε →
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (a : Finset E), a.Nonempty → a ⊆ s → ∀ y ∈ s,
      CopyAtSite K s a y (R*n) (C*(n:ℝ)) (ε*n)

/-- Extract a reading at a site whenever the label is determined
there on the relevant inputs. -/
def Readable : Prop :=
  ∀ (S X J : Type) (L : Layout S X) (i : S) (z : J) (P : X → J → Prop),
    (∀ x y j k, P x j → P y k → L.rel i x y → j = k) →
    ∃ g, L.At i g ∧ (∀ x j, P x j → g x = j) ∧
      (∀ y, (∀ x j, P x j → ¬ L.rel i x y) → g y = z)

/-- Zero-test expansion, including a separated version. -/
structure Detector : Prop where
  stencil (K : Type) [Field K] (r : ℕ) (z : Fin (2*r+1) → K)
      (inj : Function.Injective z) (nz : ∀ i, z i ≠ 0) :
    ∃ a : Fin (2*r+1) → K, ∀ t : ℤ, |t| ≤ r →
      ∑ i, a i * z i ^ t = if t = 0 then 1 else 0
  separate (K : Type) [Field K] [Infinite K]
      (I : Type) [Fintype I] [Nonempty I] (r : ℕ) :
    ∃ f : Fin (2*r+1) → I → ℤ → K, ∀ x : I → ℤ, |∑ i, x i| ≤ r →
       ∑ j, ∏ i, f j i (x i) = if ∑ i, x i = 0 then 1 else 0

end Interpolation
open Interpolation

/-- Interpolation, operational certificate. -/
def MixOp : Prop :=
  ∀ (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E], InterpolationBound K E

/-- Copying, operational certificate. -/
structure CopyOp : Prop where
  copy (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : CopyBound K E
  read : Readable
  detector : Detector

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Estimates -/
/-!
# Price-test bookkeeping

Basic sum/product accounting and testing at distortion one.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y : Type} [Field K]
variable {s u : Finset S} {p : Price K S} {x y : Obj K S} {c d : ℝ}

section tensorObj
variable [Finite X]

@[simp]
lemma tensorObj_zero {L : Layout S X} {t : X → K} : tensorObj L t = 0 ↔ t = 0 := Raw.obj_zero
lemma tensorObj_ne {L : Layout S X} {t : X → K} : tensorObj L t ≠ 0 ↔ t ≠ 0 := Raw.obj_ne

lemma tensorObj_supp {L : Layout S X} {t : X → K} : (tensorObj L t).supp ⊆ L.supp :=
  Obj.supp_obj_le _

lemma tensorObj_prod [Finite Y] (L : Layout S X) (M : Layout S Y) (t : X → K) (v : Y → K) :
    tensorObj (L.prod M) (tmul t v) = tensorObj L t * tensorObj M v := rfl

lemma tensorObj_pi {D : I → Type} [Fintype I] [∀ i, Finite (D i)]
    (L : ∀ i, Layout S (D i)) (t : ∀ i, D i → K) :
    tensorObj (Layout.pi L) (tpi t) = ∏ i, tensorObj (L i) (t i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (t i))

lemma tensorObj_power (L : Layout S X) (t : X → K) (n : ℕ) :
    tensorObj (L.pow n) (tpow t n) = tensorObj L t ^ n :=
  (Raw.of L t).power_obj n

lemma tensorObj_map (f : S → T) (L : Layout S X) (t : X → K) :
    tensorObj (L.map f) t = Obj.map f (tensorObj L t) := rfl

end tensorObj

lemma pull_extend {i : S → T} (hi : Function.Injective i) [Nonempty S]
    (p : Price K S) : ∃ q : Price K T, q.pull i = p := by
  obtain ⟨f,h⟩ := hi.hasLeftInverse
  refine ⟨p.pull f, ?_⟩
  refine Price.ext fun _ => ?_
  rw [←Price.pull_comp, h.comp_eq_id, Price.pull_apply, Obj.map_id]

/-! ## Width and distance -/

lemma wid_nonneg (p : Price K S) (s : Finset S) : 0 ≤ wid p s := p.width_nonneg _

lemma wid_mono (p : Price K S) (hs : s ⊆ u) : wid p s ≤ wid p u := by
  apply p.width_mono
  simpa using (show (s : Set S) ⊆ u from hs)

lemma width_value (p : Price K S) [Finite I] {g : I → S} {s : Finset S}
    (h : Set.range g = s) : p.width g = wid p s := by
  apply le_antisymm <;> apply p.width_mono <;> simp [h]

lemma wid_pair [DecidableEq S] (p : Price K S) (a b : S) : wid p {a,b} = p.d a b := by
  rw [Price.d, Raw.edge_label]
  exact (width_value p (by ext; simp [eq_comm])).symm

lemma d_self (p : Price K S) (a : S) : p.d a a = 0 := by
  have h := p.colocate (Raw.edge K a a (Fin 2)).obj a
  rw [← Raw.map_obj, Raw.map_edge] at h
  exact h

lemma wid_single (p : Price K S) (a : S) : wid p {a} = 0 := by
  simpa [d_self] using wid_pair p a a

lemma wid_empty (p : Price K S) : wid p ∅ = 0 := by
  cases isEmpty_or_nonempty S with
  | inl _ => exact p.empty_sites _
  | inr h =>
    obtain ⟨a⟩ := h
    exact (wid_nonneg p ∅).antisymm' <| (wid_mono p (Finset.empty_subset _)).trans
      (wid_single p a).le

lemma price_Y (p : Price K S) (b : Bundle S) :
    p (tensorObj b.layout (b.Y K)) = b.charge (wid p) := by
  rw [Bundle.layout, Bundle.Y, tensorObj_pi, Price.prod]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← width_value p (b.coe_ends j).symm]
    exact p.label _
  · exact fun _ _ => Raw.label_ne _ _ _

/-! ## Sums and products -/

lemma fits_self (p : Price K S) (x : Obj K S) : Fits p x (p x) := fun _ => le_rfl
lemma fits_zero (p : Price K S) (c : ℝ) : Fits p 0 c := fun h => (h rfl).elim

namespace Fits

lemma mono (h : Fits p x c) (he : c ≤ d) : Fits p x d := fun z => (h z).trans he

lemma res (h : Fits p x c) (g : x.Res y) : Fits p y c :=
  fun z => (p.res g).trans (h (g.ne z))

lemma mul (h : Fits p x c) (g : Fits p y d) : Fits p (x*y) (c+d) :=
  fun z => (p.mul_le x y).trans <| add_le_add (h (left_ne_zero_of_mul z))
    (g (right_ne_zero_of_mul z))

lemma cancel {y : Obj K S} (h : Fits p (x*y) c) (hy : y ≠ 0) :
    Fits p x (c - p y) :=
  fun z => le_sub_iff_add_le.mpr (p.mul z hy ▸ h (mul_ne_zero z hy))

lemma apply (h : Fits p x c) (he : 0 ≤ c) : p x ≤ c := by
  by_cases z : x = 0
  · simpa [z]
  · exact h z

lemma pow (h : Fits p x c) (n : ℕ) : Fits p (x^n) (n*c) := by
  intro z
  cases n with
  | zero => simp
  | succ n =>
    rw [p.pow]
    gcongr
    exact h (right_ne_zero_of_mul (pow_succ x n ▸ z))

lemma prod [Fintype I] {x : I → Obj K S} {c : I → ℝ}
    (h : ∀ i, Fits p (x i) (c i)) :
    Fits p (∏ i, x i) (∑ i, c i) :=
  fun z => (p.prod_le _ _).trans (Finset.sum_le_sum fun i hi =>
    h i (Finset.prod_ne_zero_iff.mp z i hi))

lemma sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Fits p (tensorObj L (t i)) c) (hL : L.supp ⊆ s) :
    Fits p (tensorObj L (∑ i, t i)) (c + wid p s * bits I) := by
  intro z
  have : Nonempty I := by
    by_contra! hi
    simp at z
  obtain ⟨i,zi,g⟩ := p.sum_hit L t ((↑) : s → S) (by simpa) z
  exact g.trans (add_le_add_left (h i zi) _)

lemma scale (h : Fits p x c) (r) (hr : 0 ≤ r) : Fits (p.scale r hr) x (r*c) :=
  fun z => mul_le_mul_of_nonneg_left (h z) hr

lemma unscale {r} (hr : 0 < r) (h : Fits (p.scale r hr.le) x (r*c)) :
    Fits p x c :=
  fun z => le_of_mul_le_mul_left (h z) hr

end Fits

lemma fits_pull {f : S → T} {p : Price K T} :
    Fits (p.pull f) x c ↔ Fits p (Obj.map f x) c := by simp [Fits]

lemma Cost.mul {w} (h : Cost w s x c) (g : Cost w s y d) :
    Cost w s (x*y) (c+d) :=
  fun p hp => (h p hp).mul (g p hp)

lemma Cost.res {w} (h : Cost w s x c) (g : x.Res y) : Cost w s y c :=
  fun p hp => (h p hp).res g

lemma Uniform.lipschitz [Dist S] (h : Uniform s x c) {r} (hr : 0 < r)
    (hLip : ∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ r * dist a b) :
    Fits p x (r*c) := by
  apply Fits.unscale (inv_pos.mpr hr)
  rw [inv_mul_cancel_left₀ hr.ne']
  exact h _ fun a ha b hb => (inv_mul_le_iff₀ hr).mpr (hLip a ha b hb)

/-! ## Distortion -/

lemma distort_scale (w) (s : Finset S) (p : Price K S) (r hr) :
    distortion w s (p.scale r hr) = r * distortion w s p := by
  simp only [distortion, wid, Price.width_scale, mul_div_assoc]
  rw [Finset.mul₀_sup' hr]

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

lemma two_W_pos (hs : 1 < s.card) : 0 < W s := by
  obtain ⟨a,ha,b,hb,h⟩ := Finset.one_lt_card.mp hs
  exact (show 0 < W {a,b} by rw [W_pair]; exact dist_pos.mpr h).trans_le <|
    W_mono (by simp [Finset.insert_subset_iff, ha,hb])

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [MeasurableSpace S] [BorelSpace S] in
lemma two_of_wid_pos (hs : 0 < wid p s) : 1 < s.card := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [wid_empty] at hs
  apply lt_of_le_of_ne (Finset.card_pos.mpr ne)
  intro e
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp e.symm
  simp [wid_single] at hs

omit [BorelSpace S] in
lemma ratio_le (p : Price K S) (hu : u ⊆ s) : wid p u / W u ≤ distortion W s p :=
  Finset.le_sup' (fun t => wid p t / W t) (Finset.mem_powerset.mpr hu)

lemma distortion_nonneg (p : Price K S) (s : Finset S) : 0 ≤ distortion W s p :=
  (div_nonneg (wid_nonneg p s) (W_nonneg _)).trans (ratio_le p (by rfl))

lemma distortion_fee (p : Price K S) (hu : u ⊆ s) : wid p u ≤ distortion W s p * W u := by
  rcases le_or_gt (wid p u) 0 with h|h
  · exact h.trans (mul_nonneg (distortion_nonneg ..) (W_nonneg _))
  exact (div_le_iff₀ (two_W_pos (two_of_wid_pos h))).mp (ratio_le p hu)

lemma distortion_d (p : Price K S) {a b : S} (ha : a ∈ s) (hb : b ∈ s) :
    p.d a b ≤ distortion W s p * dist a b := by
  rw [← wid_pair, ← W_pair]
  exact distortion_fee p (by simp [Finset.insert_subset_iff, ha,hb])

omit [BorelSpace S] in
lemma distortion_hit (h : 0 < distortion W s p) :
    ∃ u ⊆ s, 0 < wid p u ∧ distortion W s p = wid p u / W u := by
  obtain ⟨u,hu,e⟩ := Finset.exists_mem_eq_sup' (Finset.powerset_nonempty s)
    (fun u => wid p u / W u)
  refine ⟨u,Finset.mem_powerset.mp hu, ?_, e⟩
  by_contra! g
  have := h.trans_eq e
  simp [(wid_nonneg p u).antisymm' g] at this

lemma distortion_pos_iff : 0 < distortion W s p ↔ 0 < wid p s := by
  constructor
  · intro h
    obtain ⟨u,hu,g,_⟩ := distortion_hit h
    exact g.trans_le (wid_mono p hu)
  · intro h
    exact pos_of_mul_pos_left (h.trans_le (distortion_fee p (by rfl))) (W_nonneg s)

lemma distortion_test (h : wid p s = 1) :
    0 < distortion W s p ∧
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ distortion W s p * dist a b) ∧
      (∃ u ⊆ s, 2 ≤ u.card ∧ distortion W s p = wid p u / W u) := by
  have d := distortion_pos_iff.mpr (h.symm ▸ zero_lt_one)
  obtain ⟨u,hu,g,e⟩ := distortion_hit d
  exact ⟨d,fun _ ha _ hb => distortion_d p ha hb, u,hu,two_of_wid_pos g,e⟩

omit [BorelSpace S] in
lemma Cost.distorted (h : Cost W s x c) (hp : 0 < distortion W s p) :
    Fits p x (distortion W s p * c) := by
  apply Fits.unscale (inv_pos.mpr hp)
  rw [inv_mul_cancel_left₀ hp.ne']
  apply h
  rw [distort_scale, inv_mul_cancel₀ hp.ne']

lemma units :
    Cost W s x c ↔ ∀ p, wid p s = 1 → Fits p x (distortion W s p * c) := by
  refine ⟨fun h _ hp => h.distorted (distortion_test hp).1, ?_⟩
  intro h p hp
  have hw : 0 < wid p s := distortion_pos_iff.mp (by rw [hp]; exact zero_lt_one)
  have r := inv_pos.mpr hw
  apply Fits.unscale r
  specialize h (p.scale _ r.le) (inv_mul_cancel₀ hw.ne')
  rwa [distort_scale,hp,mul_one] at h

-- Shorter shorthand for the test condition.
abbrev Test (s : Finset S) (p : Price K S) := distortion W s p = 1

lemma Test.fee (hp : Test s p) (hu : u ⊆ s) : wid p u ≤ W u := by
  simpa only [hp,one_mul] using distortion_fee p hu

lemma Test.short (hp : Test s p) : ShortOn s p := by
  intro a ha b hb
  simpa only [hp,one_mul] using distortion_d p ha hb

lemma Test.ideal (hp : Test s p) {b : Bundle S} (hb : b.On s) :
    p (tensorObj b.layout (b.Y K)) ≤ b.charge W := by
  rw [price_Y]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hp.fee (hb.ends j)) (bits_nonneg _)

lemma Cost.sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Cost W s (tensorObj L (t i)) c) (hu : u ⊆ s) (hL : L.supp ⊆ u) :
    Cost W s (tensorObj L (∑ i, t i)) (c + W u * bits I) := by
  intro p hp
  exact (Fits.sum (fun i => h i p hp) hL).mono (by
    gcongr
    · exact bits_nonneg _
    · exact Test.fee hp hu)

lemma Uniform.cost (h : Uniform s x c) (hs : s ⊆ u) :
    Cost W u x c := fun p hp =>
  h p fun a ha b hb => Test.short hp a (hs ha) b (hs hb)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Packing -/
/-!
# Formats, packing and preparing shared-label products

Including a modification of TensorPrice.Labels `relay`: dependent alphabets.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y Z : Type} [Field K]

namespace Copy

/-! ## Working with Raw and Obj -/

section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
  {x : X → K} {y : Y → K}

lemma tensorObj_equiv (e : X ≃ Y) (he : L.Local M e) (h : ∀ i, x i = y (e i)) :
    tensorObj L x = tensorObj M y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma res_pull {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (tensorObj L x).Res (tensorObj M y) := by
  rw [funext h]
  exact Layout.res_pull x hf

lemma res_mask {f : Y → X} (hf : M.Local L f) {m : Y → K}
    (hm : M.Pure m) (h : ∀ j, y j = x (f j) * m j) :
    (tensorObj L x).Res (tensorObj M y) := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm

lemma res_sum [Fintype Z] {N : Layout S Z}
    {f : Y × Z → X} (hf : (M.prod N).Local L f)
    (h : ∀ j, y j = ∑ z, x (f (j,z))) :
    (tensorObj L x).Res (tensorObj M y) := by
  rw [funext h]
  change L.Res x M _
  simpa only [mul_one] using Layout.res_pull_contract x hf ((M.prod N).pure_const 1)

end

/-- Moving all coordinates. -/
lemma dep_relay [Finite X] [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)] (t : X → K)
    (L M : Layout S X)
    (c : ∀ i, X → Y i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) (Y i)).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) (Y i)
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

lemma Fits.relay [Finite X] [Fintype I] {D : I → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {p : Price K S} {r} {t : X → K} {L M : Layout S X} (h : Fits p (tensorObj L t) r)
    (c : ∀ i, X → D i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    Fits p (tensorObj M t) (r + ∑ i, p.d (a i) (b i) * bits (D i)) :=
  (h.mul (Fits.prod (fun _ _ => (p.edge ..).le))).res
    (dep_relay t _ _ c a b hold hnew hsep)

section legs
variable {D : I → Type}

lemma legs_at (x : I → S) (i : I) : (legs D x).At (x i) (fun u => u i) :=
  fun _ _ h => h i rfl

lemma legs_supp {x : I → S} {s : Set S} (h : ∀ i, x i ∈ s) : (legs D x).supp ⊆ s := by
  rintro z ⟨_,_,g⟩
  by_contra n
  exact g (fun i e => (n (e ▸ h i)).elim)

lemma legs_map (x : I → S) (f : S → T) :
    (legs D x).map f = legs D (f ∘ x) := by simp [legs]

lemma Fits.move [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {x : I → S} {p : Price K S} {r} {t : (∀ i, D i) → K}
    (h : Fits p (tensorObj (legs D x) t) r) (y : I → S) :
    Fits p (tensorObj (legs D y) t) (r + ∑ i, p.d (y i) (x i) * bits (D i)) :=
  h.relay _ y x (legs_at _) (legs_at _) (fun _ _ => funext)

end legs

end Copy
open Copy

namespace Bundle

/-! ## Operations on bundles -/

variable (b : Bundle S) {s : Finset S}

def sites : Finset S := Finset.univ.biUnion b.ends
lemma on_sites : b.On b.sites :=
  fun j i => Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _, b.mem_ends j i⟩

lemma load_nonneg : 0 ≤ b.load := Finset.sum_nonneg fun _ _ => bits_nonneg _

lemma charge_le_of_width {w₁ w₂ : Finset S → ℝ} (h : ∀ j, w₁ (b.ends j) ≤ w₂ (b.ends j)) :
    b.charge w₁ ≤ b.charge w₂ :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (bits_nonneg _)

lemma bits_index :
    bits b.Index = ∑ j, (Fintype.card (b.P j) : ℝ) * bits (b.A j) := by
  rw [Index,bits_pi]
  simp_rw [bits_fun,Nat.card_eq_fintype_card]

lemma at_port (j) (i) : b.layout.At (b.loc j i) (fun x => x j i) :=
  fun _ _ h => h j i rfl

lemma On.mono {b : Bundle S} (hb : b.On s) {t} (h : s ⊆ t) : b.On t :=
  fun j i => h (hb j i)

/-- Concatenate bundles. -/
def batch [Fintype I] (B : I → Bundle S) : Bundle S where
  J := Σ i, (B i).J
  P j := (B j.1).P j.2
  A j := (B j.1).A j.2
  loc j := (B j.1).loc j.2

section
variable [Fintype I] (B : I → Bundle S)

lemma batch_on (h : ∀ i, (B i).On s) : (batch B).On s := fun j => h j.1 j.2
lemma batch_load : (batch B).load = ∑ i, (B i).load := Fintype.sum_sigma _
lemma batch_charge (w) : (batch B).charge w = ∑ i, (B i).charge w := Fintype.sum_sigma _

def unpack : (batch B).Index ≃ ∀ i, (B i).Index where
  toFun x i j := x ⟨i,j⟩
  invFun y j := y j.1 j.2

lemma unpack_local : (batch B).layout.Local (Layout.pi fun i => (B i).layout) (unpack B) :=
  fun _ _ _ h i j => h ⟨i,j⟩

lemma batch_Y (x : (batch B).Index) :
    (batch B).Y K x = tpi (fun i => (B i).Y K) (unpack B x) :=
  Fintype.prod_sigma _

end

/-- Concatenate two bundles. -/
def append (c : Bundle S) : Bundle S where
  J := b.J ⊕ c.J
  P := Sum.elim b.P c.P
  A := Sum.elim b.A c.A
  loc := Sum.rec b.loc c.loc
  finP := Sum.rec b.finP c.finP
  finA := Sum.rec b.finA c.finA
  neP := Sum.rec b.neP c.neP
  neA := Sum.rec b.neA c.neA

section
variable (c : Bundle S)

lemma On.append {b c : Bundle S} (hb : b.On s) (hc : c.On s) : (b.append c).On s :=
  Sum.rec hb hc

lemma append_load : (b.append c).load = b.load + c.load := Fintype.sum_sum_type _
lemma append_charge (w) : (b.append c).charge w = b.charge w + c.charge w := Fintype.sum_sum_type _

def split : (b.append c).Index ≃ b.Index × c.Index where
  toFun x := (fun j => x (.inl j), fun j => x (.inr j))
  invFun y := Sum.rec y.1 y.2
  left_inv x := by funext j; cases j <;> rfl

lemma split_local : (b.append c).layout.Local (b.layout.prod c.layout) (b.split c) :=
  fun _ _ _ h => ⟨fun j => h (.inl j), fun j => h (.inr j)⟩

lemma append_Y (x : (b.append c).Index) :
    (b.append c).Y K x = tmul (b.Y K) (c.Y K) (b.split c x) :=
  Fintype.prod_sum_type _

end

/-- Single shared label. -/
def single [Fintype I] [Nonempty I] (a : I → S) (D : Type) [Fintype D] [Nonempty D] :
    Bundle S where
  J := Unit
  P _ := I
  A _ := D
  loc _ := a

section
variable [Fintype I] [Nonempty I] (a : I → S) (D : Type) [Fintype D] [Nonempty D]

lemma single_on (h : ∀ i, a i ∈ s) : (single a D).On s := fun _ => h
lemma single_load : (single a D).load = bits D :=
  Fintype.sum_unique (fun _ : Unit => bits D)
lemma single_charge (w) :
    (single a D).charge w = w (Finset.univ.image a) * bits D :=
  Fintype.sum_unique (fun _ : Unit => w (Finset.univ.image a) * bits D)

def unwrap : (single a D).Index ≃ (I → D) where
  toFun x := x ()
  invFun y _ := y

lemma unwrap_local : (single a D).layout.Local (Layout.shared a D) (unwrap a D) :=
  fun _ _ _ h => h ()

lemma single_Y (x : (single a D).Index) :
    (single a D).Y K x = shared I D K (unwrap a D x) :=
  Fintype.prod_unique (fun j : Unit => shared I D K (x j))

end

end Bundle

namespace Copy

/-! ## Euclidean geometry -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (b : Bundle E)

lemma charge_nonneg : 0 ≤ b.charge W :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (W_nonneg _) (bits_nonneg _)

lemma charge_le {s} (hb : b.On s) : b.charge W ≤ W s * b.load := by
  rw [Bundle.load,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (W_mono (hb.ends j)) (bits_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma star (p : Spatial K E) (x : b.Index → K) (o : E) :
    p.1 (tensorObj b.layout x) ≤ gather b o := by
  let L := Layout.atom o b.Index
  have h : Fits p.1 (tensorObj L x) 0 :=
    fun _ => (p.1.pure_cost _ (Layout.at_atom o x).pure).le
  have g := Fits.relay (I := Σ j, b.P j) (M := b.layout) (D := fun j => b.A j.1)
    h (fun j u => u j.1 j.2) (fun j => b.loc j.1 j.2) (fun _ => o)
    (fun _ => Layout.at_atom _ _) (fun _ => b.at_port _ _)
    (fun _ _ e => funext fun j => funext fun i => e ⟨j,i⟩)
  simp only [zero_add, p.2, Fintype.sum_sigma, ← Finset.sum_mul] at g
  simp_rw [mul_comm _ (bits _)] at g
  exact g.apply (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (bits_nonneg _) (Finset.sum_nonneg fun _ _ => dist_nonneg))

omit [MeasurableSpace E] [BorelSpace E] in
lemma gather_min (s : Finset E) (hb : b.On s) :
    ∃ o, (∀ y, gather b o ≤ gather b y) ∧
      gather b o ≤ Metric.diam (s : Set E) * bits b.Index := by
  let r := Metric.diam (s : Set E)
  obtain ⟨z,hz⟩ : ∃ z : E, ∀ x ∈ s, dist x z ≤ r := by
    rcases s.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact ⟨0,by simp⟩
    exact ⟨z,fun _ hx => Metric.dist_le_diam_of_mem s.finite_toSet.isBounded hx hz⟩
  have : Continuous (gather b) := by unfold gather; fun_prop
  have hr : z ∈ Metric.closedBall z (2*r) := Metric.mem_closedBall_self (mul_nonneg
    (by norm_num) Metric.diam_nonneg)
  obtain ⟨o,_,g⟩ := (isCompact_closedBall z (2*r)).exists_isMinOn ⟨z,hr⟩ this.continuousOn
  refine ⟨o,fun y => ?_, (g hr).trans ?_⟩
  · by_cases h : dist y z ≤ 2*r
    · exact g h
    apply (g hr).trans
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => by
        linarith [hz _ (hb j i), dist_triangle_left y z (b.loc j i)])
      (bits_nonneg _)
  rw [Bundle.bits_index, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : (∑ i, dist (b.loc j i) z) ≤ ∑ _ : b.P j, r :=
    Finset.sum_le_sum (fun i _ => hz _ (hb j i))
  apply (mul_le_mul_of_nonneg_left h (bits_nonneg _)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change _ ≤ r * _
  exact le_of_eq (by ring)

lemma geometry {F : Type} [RCLike F] (laws : Calculus F E)
    (flat : AdmitsRationalPrice E) (s : Finset E) (hb : b.On s) :
    (∀ (x : b.Index → F) (o : E), excess b x ≤ gather b o - b.charge W) ∧
    excess b (0 : b.Index → F) = 0 ∧
    ∃ o : E, (∀ y, gather b o ≤ gather b y) ∧
      gather b o - b.charge W ≤ Metric.diam (s : Set E) * bits b.Index := by
  have h := laws.exists_spatial flat
  obtain ⟨o,g,k⟩ := gather_min b s hb
  have c := charge_nonneg b
  refine ⟨?_, ?_, o,g, (sub_le_self _ c).trans k⟩
  · intro x a
    obtain ⟨p,hp⟩ := laws.attains h (tensorObj b.layout x)
    apply max_le
    · exact sub_nonneg.mpr ((laws.ideal p b).symm.trans_le (star b p (b.Y F) a))
    · exact sub_le_sub (hp.symm.trans_le (star b p x a)) le_rfl
  · obtain ⟨p,hp⟩ := laws.attains h (tensorObj b.layout 0)
    rw [excess,←hp, tensorObj_zero.mpr rfl, Price.zero, max_eq_left]
    exact sub_nonpos.mpr c

end Copy
end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.OperatorBounds -/
/-!
# Costs via movement certificates

Includes code moved/generalized from Fleet.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.Interpolation

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {E K X J Ω : Type} [RCLike K] [Fintype X] [Fintype J] [Fintype Ω]

lemma expand {Y : Type} (f : J → Y → X → ℤ) (sel : J → Ω) (v : Ω → X → K) :
    mix (stack f sel) v = ∑ j, act (f j) (v (sel j)) := by
  funext y
  simp only [mix, finsum_eq_sum_of_fintype, stack, Int.cast_sum, Finset.sum_mul,
    Finset.sum_apply, act]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

namespace KernelBounds

variable {s : Finset E} {cap : ℕ} {err : ℝ} {μ : Ω → ℝ}
  {L : Layout E X} {src : Ω → Layout E X}
  {r : Bundle E} {f : J → X × r.Index → X → ℤ}
  {w : J → Ω → Bundle E} (b : KernelBounds s cap err μ L src r f w)
include b

lemma stock (sel : J → Ω) (y) : mass (stack f sel y) ≤ 2 ^ cap := by
  apply le_trans _ (b.bound y)
  simp only [mass,finsum_eq_sum_of_fintype,stack]
  refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  simp [apply_ite norm]

lemma identity (sel : J → Ω) (v : X → K) :
    mix (stack f sel) (fun _ => v) = tmul v (r.Y K) := by
  rw [expand]
  funext y
  simp only [act, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Int.cast_sum, b.unity]
  simp [tmul, Bundle.Y_apply, mul_comm]

lemma select (hm : ∀ e, 0 ≤ μ e) (h₁ : ∑ e, μ e = 1) (c : Ω → ℝ) (j : J) :
    ∃ e, W s * bits J + c e + (w j e).charge W ≤
      (∑ d, μ d * c d) + err + r.charge W := by
  have : Nonempty Ω := by by_contra!; simp at h₁
  let score (e) := W s * bits J + c e + (w j e).charge W
  obtain ⟨e,-,h⟩ := Finset.exists_min_image _ score Finset.univ_nonempty
  refine ⟨e, ?_⟩
  calc
    _ = ∑ d, μ d * score e := by rw [← Finset.sum_mul,h₁,one_mul]
    _ ≤ ∑ d, μ d * score d := Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left (h d hd) (hm d)
    _ ≤ _ := by
      simp only [score,mul_add,Finset.sum_add_distrib, ← Finset.sum_mul,h₁]
      linarith only [b.average j]

variable [BorelSpace E]

lemma fee {p : Price K E} (hp : Test s p)
    (j : J) (e : Ω) {x : X → K} {c : ℝ} (h : Fits p (tensorObj (src e) x) c) :
    Fits p (tensorObj (L.prod r.layout) (act (f j) x)) ((w j e).charge W + c) := by
  obtain ⟨hw,-,g⟩ := b.supply j e
  have h₀ : Fits p (tensorObj (w j e).layout ((w j e).Y K)) ((w j e).charge W) :=
    fun _ => hp.ideal hw
  have res := g.hom (Int.castRingHom K)
  have cast : (fun x => Int.castRingHom K ((w j e).Y ℤ x)) = (w j e).Y K := by
    funext
    simp [Bundle.Y_apply]
  rw [cast] at res
  let M := (L.prod r.layout).prod (src e)
  let t (v : (X × r.Index) × X) := (f j v.1 v.2 : K)
  have affineBudget : Fits p (tensorObj M t) _ := h₀.res res
  refine (affineBudget.mul h).res ?_
  rw [← tensorObj_prod]
  refine res_sum (N := src e) (f := fun v => (v,v.2)) ?_ (fun _ => rfl)
  exact fun _ _ _ hv => ⟨hv,hv.2⟩

variable (K)

lemma receipt (hm : ∀ e, 0 ≤ μ e) (h₁ : ∑ e, μ e = 1)
    (hL : L.supp ⊆ s) :
    KernelCost K s cap err μ L src r f w where
  toKernelBounds := b
  stack_mass := b.stock
  identity := b.identity
  expand := expand f
  choose c := by
    choose sel hs using b.select hm h₁ c
    refine ⟨sel,hs,fun p hp x u hx => ?_⟩
    have supp := (Layout.supp_prod ..).trans (Set.union_subset hL b.returned.1.supp)
    have term (j) : Fits p (tensorObj (L.prod r.layout) (act (f j) (x (sel j))))
        ((∑ e, μ e * c e) + u + err + r.charge W - W s * bits J) :=
      (b.fee hp j _ (hx _)).mono (by linarith only [hs j])
    rw [expand]
    refine (Fits.sum term supp).mono ?_
    rw [sub_add, sub_le_self_iff, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (Test.fee hp (by rfl)) (bits_nonneg _)

end KernelBounds

namespace MaskBounds

variable {s a : Finset E} {y : E} {cap err : ℝ}
  {j : X → J} {r : Bundle E} {q : Lookup a J r} {D : Type}
  (b : MaskBounds K s a y cap err j r q D)
include b

lemma size (g : a → X → J) :
    bits {v // mask q g v = true} ≤ 2 * bits X + bits r.Index := by
  let V := {v // mask q g v = true}
  cases isEmpty_or_nonempty V with
  | inl h =>
    rw [bits_subsingleton]
    exact add_nonneg (mul_nonneg (by norm_num) (bits_nonneg _)) (bits_nonneg _)
  | inr h =>
    let v : V := Classical.ofNonempty
    have : Nonempty X := ⟨v.1.1.1⟩
    have : Fintype.card V ≤ Fintype.card ((X × X) × r.Index) := by
      choose z hz using show ∀ u : V, ∃ z, j z = u.1.1.2 from fun u => b.sparse _ u.2
      refine Fintype.card_le_of_injective (fun u => ((u.1.1.1, z u),u.1.2)) ?_
      intro u v e
      simp only [Prod.mk.injEq] at e
      exact Subtype.ext (Prod.ext (Prod.ext e.1.1 (by rw [← hz,← hz,e.1.2])) e.2)
    rw [two_mul, ← bits_prod, ← bits_prod, bits_le_iff, rpow_bits]
    exact_mod_cast this

lemma slip [BorelSpace E] [Fintype D] [Nonempty D]
    (ha : insert y a ⊆ s) :
    MaskCost K s a y cap err j r q D where
  toMaskBounds := b
  size := b.size
  identity g x read := by
    funext v
    rw [masked, mask, tmul_apply, Bundle.Y_apply, copied]
    by_cases hx : x v.1.1 = 0
    · simp [hx]
    simp [read _ _ hx, b.good, ← ite_and, and_comm]
  cost L g hg x c h := by
    intro p hp
    have affineBudget : Fits p (tensorObj (stations (insert y a) D) (shared _ D K))
        (W (insert y a) * bits D) := by
      intro _
      refine (p.label _).trans_le ?_
      exact mul_le_mul_of_nonneg_right (Test.fee hp ha) (bits_nonneg D)
    have hq : Fits p (tensorObj (output (stations a J) y J r)
        (fun v => if q v then (1:K) else 0)) _ := affineBudget.res b.supply
    apply ((h p hp).mul hq).res
    rw [← tensorObj_prod]
    apply res_pull (f := fun v => (v.1.1, ((fun i => g i v.1.1),v.1.2), v.2))
    · intro z v w e
      refine ⟨e.1.1, ⟨?_,e.1.2⟩, e.2⟩
      rintro i rfl; exact hg i _ _ e.1.1
    · intro v; simp [masked, mask]; rfl

end MaskBounds

lemma moves (ship : InterpolationBound K E) (gift : CopyBound K E)
    (read : Readable) : Moves K E where
  interpolate s I _ R ε hp := by
    obtain ⟨C,n₀,h⟩ := ship s I R ε hp
    use C, n₀
    intro n hn D _ hD Ω _ g μ c hm h₁ a b t z loc X hu
    obtain ⟨r,J,_,_,f,w,d⟩ := h n hn D hD Ω g μ hm h₁ a b hu
    obtain ⟨sel,-,hs⟩ := d.choose c
    rw [← Nat.cast_mul]
    exact ⟨r,d.returned,stack f sel,d.stack_mass sel,d.identity sel,hs⟩
  clone s R ε hp := by
    obtain ⟨C,n₀,h⟩ := gift s R ε hp
    use C, n₀
    intro n hn a ha hsa y hy X J _ _ _ hX L _ x j hj
    obtain ⟨r,q,D,_,_,d⟩ := h n hn a ha hsa y hy X J ((min_le_left ..).trans hX) j
    choose g hg eg _ using fun i : a =>
      read E X J L i Classical.ofNonempty (fun u k => x u ≠ 0 ∧ j u = k)
        (by rintro u v _ _ ⟨hu,rfl⟩ ⟨hv,rfl⟩; exact hj i i.property u v hu hv)
    refine ⟨r,d.returned,mask q g,d.identity g x (fun i u hu => eg i u _ ⟨hu,rfl⟩),
      fun _ hm => d.sparse _ hm, fun x' c hx p hp => ?_⟩
    apply (d.cost L g hg x' c hx p hp).mono
    linarith only [d.charge]

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.Interpolation

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.SeparableMask -/
/-!
# Separable masks and diagonal supply

Parts moved/generalized from LabelMask (where see credits).
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

open Tensor Interpolation
open scoped Classical

def SeparableMask (K : Type) [Field K] {S X : Type}
    (L : Layout S X) (P : X → Prop) (c : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (f : D → X → K),
    bits D ≤ c ∧ (∀ i, L.Pure (f i)) ∧
      ∀ x, ∑ i, f i x = if P x then 1 else 0

variable {K S X I : Type} [Field K]

namespace SeparableMask

variable {L : Layout S X} {P Q : X → Prop} {c d : ℝ}

lemma mono (h : SeparableMask K L P c) (e : c ≤ d) : SeparableMask K L P d := by
  obtain ⟨D,t,n,f,m,h⟩ := h
  exact ⟨D,t,n,f,m.trans e,h⟩

lemma and (h : SeparableMask K L P c) (g : SeparableMask K L Q d) :
    SeparableMask K L (fun x => P x ∧ Q x) (c+d) := by
  obtain ⟨D,_,_,f,m,h,e⟩ := h
  obtain ⟨D',_,_,f',m',h',e'⟩ := g
  refine ⟨D × D',inferInstance,inferInstance,
    fun v x => f v.1 x * f' v.2 x, by rw [bits_prod]; gcongr,
    fun v => (h _).mul (h' _), fun x => ?_⟩
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  by_cases hx : P x <;> simp [e,e',hx]

lemma all [Fintype I] {P : I → X → Prop}
    (h : ∀ i, SeparableMask K L (P i) c) :
    SeparableMask K L (fun x => ∀ i, P i x) (Fintype.card I * c) := by
  suffices ∀ s : Finset I, SeparableMask K L (fun x => ∀ i ∈ s, P i x) (s.card * c) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ _ => 1,
      by simp [bits_subsingleton], fun _ => L.pure_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm _ c]
    exact (h i).and ih

variable [Finite X] {s : Finset S}

lemma supply (h : SeparableMask K L P c) (hL : L.supp ⊆ s) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
      bits D ≤ c ∧ (stations s D).Res (shared _ _ K) L (fun x => if P x then 1 else 0) := by
  obtain ⟨D,t,n,f,m,h,e⟩ := h
  refine ⟨D,t,n,m,?_⟩
  have u (i) : L.Res (fun _ => 1) L (f i) := by
    simpa using Layout.res_pull_mul (fun _ => 1) L.local_id (h i)
  have g := Layout.res_sum_shared s hL hL u
  rw [funext e] at g
  apply Layout.Res.trans _ g
  have := Layout.res_pull (shared _ _ K) (Layout.local_snd L (stations s D))
  convert this using 1
  ext; simp

open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

lemma cost (h : SeparableMask K L P c) (hL : L.supp ⊆ s) (p : Price K S) :
    Fits p (tensorObj L (fun x => if P x then 1 else 0)) (wid p s * c) := by
  obtain ⟨D,_,_,m,g⟩ := h.supply hL
  apply Fits.res _ (show (tensorObj (stations s D) (shared _ _ K)).Res
    (tensorObj L _) from g)
  intro _
  exact (p.label _).trans_le (mul_le_mul_of_nonneg_left m (wid_nonneg p s))

end SeparableMask

lemma stencil (r : ℕ) (z : Fin (2*r+1) → K) (inj : Function.Injective z)
    (nz : ∀ i, z i ≠ 0) :
    ∃ a : Fin (2*r+1) → K, ∀ t : ℤ, |t| ≤ r →
      ∑ i, a i * z i ^ t = if t = 0 then 1 else 0 := by
  let M := Matrix.vandermonde z
  have hM : M⁻¹ * M = 1 := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  let a : Fin (2*r+1) := ⟨r,by omega⟩
  refine ⟨fun i => M⁻¹ a i * z i ^ (r:ℤ), fun t ht => ?_⟩
  rw [abs_le] at ht
  let b : Fin (2*r+1) := ⟨(r+t).toNat,by omega⟩
  have hb : (b.val : ℤ) = r + t := by simp [b]; omega
  simp only [mul_assoc, ← zpow_add₀ (nz _)]
  simp only [← hb, zpow_natCast]
  change (M⁻¹ * M) a b = _
  rw [hM, Matrix.one_apply]
  congr 1
  rw [Fin.ext_iff]
  change (r = b.val) = _
  exact propext (by omega)

lemma array (K : Type) [Field K] [Infinite K] (r : ℕ) :
    ∃ z a : Fin (2*r+1) → K, (∀ i, z i ≠ 0) ∧ ∀ t : ℤ, |t| ≤ r →
      ∑ i, a i * z i ^ t = if t = 0 then 1 else 0 := by
  let R := ({0} : Set K)ᶜ
  have : Infinite R := (Set.finite_singleton _).infinite_compl.to_subtype
  let e := Infinite.natEmbedding R
  obtain ⟨a,h⟩ := stencil r (fun i => (e i).1)
    (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)) (fun i => (e i).2)
  exact ⟨_,a,fun i => (e i).2,h⟩

lemma detector : Detector where
  stencil _ _ := stencil
  separate K _ _ I _ _ r := by
    let o : I := Classical.ofNonempty
    obtain ⟨z,a,nz,h⟩ := array K r
    refine ⟨fun j i l => (if i = o then a j else 1) * z j ^ l, fun x hx => ?_⟩
    rw [← h _ hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_mul_distrib]
    have e (s : Finset I) : ∏ i ∈ s, z j ^ x i = z j ^ ∑ i ∈ s, x i := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ (nz _),ih]
    simp [e]

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask -/
/-!
# A copying mask

Over any infinite field. The primary equations impose scalar linear relations
coordinatewise. Two pooled quadratic equations tighten them, first forcing the
new copies to match and then forcing the catalyst to agree.

C.f. Tensor.Flat.Mask (two readers, one recipient; single pooled equation
then suffices), ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.TensorCost.Copy (similar mask, exact versions).
Related two-reader copying in OAI.LinearAlgebra.SpectralBooks.
Parts adapted from the gap calculations in ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.TensorCost.Copy.
The mask is a sum of separable terms.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

open Tensor
open scoped Classical

variable {K S X I : Type} [Field K]

-- local-exponential separability with a size bound
def PureExponent (L : Layout S X) (f : X → ℤ) (r : ℕ) : Prop :=
  (∀ K : Type, ∀ [Field K], ∀ z : K, z ≠ 0 → L.Pure (fun x => z ^ (f x))) ∧
  ∀ x, |f x| ≤ r

namespace PureExponent

variable {L : Layout S X} {f g : X → ℤ} {r s : ℕ}

lemma mono (h : PureExponent L f r) (hrs : r ≤ s) : PureExponent L f s :=
  ⟨h.1, fun x => (h.2 x).trans (by exact_mod_cast hrs)⟩

lemma site {a} (hf : L.At a f) (hr : ∀ x, |f x| ≤ r) : PureExponent L f r :=
  ⟨fun _ _ z _ => (hf.then_apply (z ^ ·)).pure, hr⟩

lemma add (hf : PureExponent L f r) (hg : PureExponent L g s) : PureExponent L (fun x => f x + g x) (r+s) :=
  ⟨fun _ _ _ hz => ((hf.1 _ _ hz).mul (hg.1 _ _ hz)).congr
    fun _ => (zpow_add₀ hz ..).symm, fun x => by
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hf.2 x) (hg.2 x))⟩

lemma sub (hf : PureExponent L f r) (hg : PureExponent L g s) : PureExponent L (fun x => f x - g x) (r+s) := by
  simp only [sub_eq_add_neg]
  refine hf.add ⟨fun _ _ z hz => ?_, by simpa only [abs_neg] using hg.2⟩
  simpa only [inv_zpow, zpow_neg] using hg.1 _ _ (inv_ne_zero hz)

lemma sum [Fintype I] {f : I → X → ℤ} (hf : ∀ i, PureExponent L (f i) r) :
    PureExponent L (fun x => ∑ i, f i x) (Fintype.card I * r) := by
  rw [← Finset.card_univ]
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact ⟨fun _ _ _ _ => L.pure_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul]
    rw [add_comm _ r]
    exact (hf i).add ih

lemma stamp [Infinite K] (hf : PureExponent L f r) :
    SeparableMask K L (fun x => f x = 0) (bits (Fin (2*r+1))) := by
  obtain ⟨z,a,nz,h⟩ := array K r
  exact ⟨_,inferInstance,inferInstance,fun i x => a i * z i ^ f x,le_rfl,
    fun i => (L.pure_const _).mul (hf.1 _ _ (nz i)), fun x =>
      (h _ (hf.2 x)).trans (by congr)⟩

end PureExponent
/-! ## The test -/

variable {A B J : Type}
abbrev Table (A B J : Type) := (A → J) × (B → J) × (A → J)
abbrev sites (a : A → S) (b : B → S) (J : Type) : Layout S (Table A B J) :=
  (Layout.shared a J).prod ((Layout.shared b J).prod (Layout.shared a J))

lemma sites_supp {a : A → S} {b : B → S} {s : Finset S}
    (ha : ∀ i, a i ∈ s) (hb : ∀ j, b j ∈ s) : (sites a b J).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset (legs_supp ha)
    ((Layout.supp_prod ..).trans (Set.union_subset (legs_supp hb) (legs_supp ha))))

lemma zero_variance {k : ℕ} [Fintype I] {g : Fin k → I → ℤ} {f : Fin k → ℤ}
    (h : (∑ d, ((∑ i, (g d i ^ 2 - f d ^ 2)) - 2*f d * ∑ i, (g d i - f d))) = 0) :
    ∀ d i, g d i = f d := by
  have : ∑ d, ∑ i, (g d i - f d)^2 = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  intro d i
  simpa [sub_eq_zero] using
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (this d (Finset.mem_univ _)) i (Finset.mem_univ _)

variable [Fintype A] [Fintype B]

section
variable (o : A) {k : ℕ} (v : J ↪ (Fin k → ℤ))

def test (x : Table A B J) : Prop :=
  let r i d := v (x.1 i) d
  let g j d := v (x.2.1 j) d
  let u i d := v (x.2.2 i) d
  (∀ d, (∑ j, (g j d - r o d)) - (∑ i, (u i d - u o d)) = 0) ∧
  (∑ d, ((∑ j, (g j d ^ 2 - r o d ^ 2)) -
      ∑ i, (2 * r i d * u i d - 2 * r o d * u o d))) = 0 ∧
  (∑ d, ∑ i, (u i d ^ 2 - u o d ^ 2)) = 0

lemma check (r : J) (g : B → J) (u : A → J) :
    test o v ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i' := by
  constructor
  · rintro ⟨hl, hm, hu⟩
    dsimp at hl hm hu
    simp only [sub_eq_zero] at hl
    have hg : ∀ d j, v (g j) d = v r d := by
      apply zero_variance
      simp_rw [hl, Finset.mul_sum, mul_sub]
      exact hm
    have he : ∀ d i, v (u i) d = v (u o) d := by
      apply zero_variance
      simpa [← hl,hg] using hu -- simp target also
    exact ⟨fun j => v.injective (funext fun d => hg d j),
      fun i l => v.injective <| funext fun d => (he d i).trans (he d l).symm⟩
  · rintro ⟨g0,u0⟩
    have h : u = fun _ => u o := funext fun _ => u0 _ _
    rw [h]
    simp [test,g0]

-- Label size for an equation
omit [Fintype A] [Fintype B] in
lemma priced [Infinite K] {L : Layout S X}
    (C h : ℕ) {f : X → ℤ} (hf : PureExponent L f (C * 2^h)) :
    SeparableMask K L (fun x => f x = 0) (Real.logb 2 (2*C+1) + h) := by
  apply hf.stamp.mono
  rw [bits_eq,Fintype.card_fin]
  push_cast
  have e : (h:ℝ) = Real.logb 2 (2^h) := by
    rw [Real.logb_pow,Real.logb_self_eq_one,mul_one]; norm_num
  rw [e,← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]

lemma account [Infinite K] (a : A → S) (b : B → S)
    (h : ℕ) (hv : ∀ j d, |v j d| ≤ 2 ^ h) :
    let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
    SeparableMask K (sites a b J) (test o v)
      ((k+2)*Real.logb 2 (2*C+1) + (k+4)*h) := by
  intro C
  let L := sites a b J
  let l := Real.logb 2 (2*C+1)
  have cost : (k+2)*l + (k+4)*h =
      (Fintype.card (Fin k) : ℝ) * (l+h) +
        ((l + ((h+h : ℕ):ℝ)) + (l + ((h+h : ℕ):ℝ))) := by
    rw [Fintype.card_fin,Nat.cast_add]
    ring
  rw [cost]
  have r (i : A) : L.At (a i) (fun x => x.1 i) := fun _ _ e => e.1 i rfl
  have g (i : B) : L.At (b i) (fun x => x.2.1 i) := fun _ _ e => e.2.1 i rfl
  have u (i : A) : L.At (a i) (fun x => x.2.2 i) := fun _ _ e => e.2.2 i rfl
  have lin {s f} (d) (e : L.At s f) : PureExponent L (fun x => v (f x) d) (2^h) :=
    .site (e.then_apply (fun j => v j d)) (by push_cast; exact fun _ => hv ..)
  have quad {s f} (d) (e : L.At s f) : PureExponent L (fun x => v (f x) d ^ 2) (2^(h+h)) :=
    .site (e.then_apply (fun j => v j d ^ 2)) (fun x => by
      push_cast
      rw [pow_add, sq, abs_mul]
      gcongr <;> exact hv ..)
  have cross (i d) : PureExponent L (fun x => 2 * v (x.1 i) d * v (x.2.2 i) d) (2 * 2^(h+h)) :=
    .site (a := a i) (fun x y e => congrArg₂ (fun j l => 2 * v j d * v l d)
      (r i x y e) (u i x y e)) (fun x => by
      push_cast
      rw [mul_assoc, abs_mul, abs_mul, pow_add, abs_of_pos (by norm_num : (0:ℤ)<2)]
      gcongr <;> exact hv ..)
  unfold test
  refine SeparableMask.and (.all fun d => priced C h ?_) (.and
    (priced C (h+h) ?_) (priced C (h+h) ?_))
  · apply ((PureExponent.sum fun i => (lin d (g i)).sub (lin d (r o))).sub
      (PureExponent.sum fun i => (lin d (u i)).sub (lin d (u o)))).mono
    unfold C
    ring_nf
    omega
  · apply (PureExponent.sum fun d => (PureExponent.sum fun i => (quad d (g i)).sub (quad d (r o))).sub
      (PureExponent.sum fun i => (cross i d).sub (cross o d))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega
  · apply (PureExponent.sum fun d => PureExponent.sum fun i => (quad d (u i)).sub (quad d (u o))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega

end

lemma masks (K : Type) [Field K] [Infinite K]
    (a : A → S) (b : B → S) [Nonempty A] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (J : Type) [Fintype J] [Nonempty J], ∃ P : Table A B J → Prop,
      (∀ r g u, P ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i') ∧
      SeparableMask K (sites a b J) P ((1+ε)*bits J + c) := by
  obtain ⟨o⟩ := ‹Nonempty A›
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have pos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
  let l := Real.logb 2 (2*C+1)
  refine ⟨(k+2)*l + (k+4), fun J _ _ => ?_⟩
  let h := ⌈bits J / k⌉₊
  obtain ⟨e⟩ : Nonempty (J ↪ (Fin k → Fin (2^h))) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have hk' : bits J ≤ ((h*k : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
    rw [bits_le_iff,Real.rpow_natCast] at hk'
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin, ← pow_mul]
    exact_mod_cast hk'
  let v : J ↪ (Fin k → ℤ) :=
    ⟨fun x d => (e x d).val, fun x y hxy =>
      e.injective <| funext fun d => Fin.ext (Int.ofNat_inj.mp (congrFun hxy d))⟩
  refine ⟨_,check o v,?_⟩
  have hv : ∀ j d, |v j d| ≤ 2^h := by
    intro j d
    change |((e j d).val:ℤ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (e j d).isLt.le
  apply (account o v a b h hv).mono
  change (k+2)*l + _ ≤ _
  calc
    _ ≤ (k+2)*l + (k+4)*(bits J / k + 1) := by
      gcongr
      exact (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg J) pos.le)).le
    _ ≤ _ := by
      have hlin : (k+4:ℝ) / k ≤ 1+ε :=
        (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ hε).mp hk])
      simp only [div_eq_mul_inv] at hlin ⊢
      linarith only [mul_le_mul_of_nonneg_right hlin (bits_nonneg J)]

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Readings -/
/-!
# Copying: edge cases and extracting readings

Parts generalized from Copy.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

open Tensor Interpolation
open scoped Classical

lemma readable : Readable := by
  intro S X J L s z P h
  have e (i : L.Leg s) : ∃ j,
      (∀ x k, P x k → L.coord s x = i → j = k) ∧
        ((∀ x k, P x k → L.coord s x ≠ i) → j = z) := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm),
        fun g => (g x j hx rfl).elim⟩
    exact ⟨z,fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim, fun _ => rfl⟩
  choose f hf hz using e
  refine ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl,
    fun y g => hz _ (fun x j hp he => g x j hp ((L.coord_eq_iff ..).mp he))⟩

variable {E : Type}

def vacant : Bundle E where
  J := Empty
  P _ := Unit
  A _ := Unit
  loc i := Empty.elim i

lemma restrict {S X Y F : Type} [CommSemiring F] [Finite X]
    {L : Layout S X} {M : Layout S Y} {x : X → F} {y : Y → F}
    {f : Y → X} (hf : M.Local L f) {m : Y → F} (hm : M.Pure m)
    (h : ∀ v, y v = x (f v) * m v) : L.Res x M y := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm

variable (K : Type) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma simple {s a : Finset E} {y : E} (ha : insert y a ⊆ s)
    (h : y ∈ a ∨ a.card = 1) {R cap err : ℝ} (hc : 0 ≤ cap) (he : 0 ≤ err) :
    CopyAtSite K s a y R cap err := by
  intro X J _ _ _ _ j
  let r : Bundle E := vacant
  have : IsEmpty r.J := inferInstanceAs (IsEmpty Empty)
  obtain ⟨o,ho⟩ : ∃ o : a, y ∈ a → o.1 = y := by
    by_cases hy : y ∈ a
    · exact ⟨⟨y,hy⟩,fun _ => rfl⟩
    have hne : a.Nonempty := Finset.card_pos.mp (by rw [h.resolve_left hy];decide)
    exact ⟨hne.to_subtype.some, fun hy' => (hy hy').elim⟩
  let q : Lookup a J r := fun v => decide (v.1.2 = v.1.1 o ∧ v.1.2 ∈ Set.range j)
  let L := output (stations a J) y J r
  obtain ⟨D,t,n,supply,charge,hD,card⟩ :
      ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
        (stations (insert y a) D).Res (shared _ _ K) L (fun v => if q v then 1 else 0) ∧
        W (insert y a) * bits D = (W (insert y a) - W a) * bits J ∧
        (y ∈ a → Subsingleton D) ∧ Nat.card D ≤ Nat.card J := by
    by_cases hy : y ∈ a
    · refine ⟨Unit,inferInstance,inferInstance,?_, by simp [Finset.insert_eq_of_mem hy,bits_subsingleton],
        fun _ => inferInstance, by simpa using (show 1 ≤ Nat.card J from Nat.card_pos)⟩
      refine restrict (L.local_const _ (fun _ => ())) (m := fun v => if q v then 1 else 0)
        (Layout.At.pure (s := y) ?_) (by simp [shared])
      intro v w e
      simp only [q,e.1.2 rfl,e.1.1 o (ho hy).symm]
    have h₁ := h.resolve_left hy
    have singleton : a = {o.val} := by
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h₁
      have e : o.val = x := Finset.mem_singleton.mp (hx ▸ o.property)
      rwa [e]
    have hw : W a = 0 := by rw [singleton,W_singleton]
    refine ⟨J,inferInstance,inferInstance,?_, by rw [hw,sub_zero], fun h => (hy h).elim, le_rfl⟩
    refine restrict
      (f := fun v i => if i.val = y then v.1.2 else v.1.1 o) ?_
      (m := fun v => if v.1.2 ∈ Set.range j then 1 else 0) (Layout.At.pure (s := y) ?_) ?_
    · rintro x v w e i rfl
      dsimp only
      split
      next h => exact e.1.2 h
      next h =>
        have g := (Finset.mem_insert.mp i.property).resolve_left h
        exact e.1.1 o (Finset.mem_singleton.mp (singleton ▸ g))
    · intro v w e; simp only [e.1.2 rfl]
    · intro v
      by_cases g : v.1.2 = v.1.1 o
      · simp [q,shared,g]
      simp only [q, decide_eq_true_eq, g, false_and, ite_false, shared]
      rw [ite_eq_right,zero_mul]
      intro k
      have ne : o.val ≠ y := fun e => hy (e ▸ o.property)
      specialize k ⟨y,by simp⟩ ⟨o.val,Finset.mem_insert_of_mem o.property⟩
      exact g (by simpa [ne] using k)
  refine ⟨r,q,D,t,n,MaskBounds.slip ?_ ha⟩
  exact {
    returned := ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,
      by simpa [Bundle.load]⟩
    at_readers i := isEmptyElim i
    good x d k := by
      by_cases h : d = j x <;> simp [q,h,Bundle.Agree]
    sparse _ h := (of_decide_eq_true h).2
    supply := supply
    charge := by rw [charge]; simpa [Bundle.charge]
    local_case hy := by
      have : (⟨y,hy⟩ : a) = o := Subtype.ext (ho hy).symm
      exact ⟨inferInstance,hD hy,by simp [q,this]⟩
    wire_case _ := ⟨inferInstance,card⟩
  }

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
