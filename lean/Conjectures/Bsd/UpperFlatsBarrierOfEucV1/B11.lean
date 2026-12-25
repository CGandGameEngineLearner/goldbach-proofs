import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ArithPlace2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.PriceTangent
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B01
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B02
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B05
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B10

/-!
Coarse module `B11` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.HeckeWeil.T.Parity.Test
  OAI.NumberTheory.HeckeWeil.T.Cloud.Mean
  OAI.NumberTheory.HeckeWeil.T.Extract.Minor
  OAI.NumberTheory.HeckeWeil.T.Extract.Fair
  OAI.NumberTheory.HeckeWeil.T.Cloud.Contract
  OAI.NumberTheory.HeckeWeil.T.Extract.Hull
  OAI.NumberTheory.HeckeWeil.T.Core.Marginal
  OAI.NumberTheory.HeckeWeil.T.Extract.Ultra
  OAI.NumberTheory.HeckeWeil.T.Extract.Rules
  OAI.NumberTheory.HeckeWeil.T.Extract.Descend
  OAI.NumberTheory.HeckeWeil.T.Extract.Package
  OAI.NumberTheory.HeckeWeil.T.Cloud.Feasible
  OAI.NumberTheory.HeckeWeil.T.Cloud.Sys
  OAI.NumberTheory.HeckeWeil.T.Parity.Upper
  OAI.NumberTheory.HeckeWeil.T.Cloud.Arithmetic
  OAI.NumberTheory.HeckeWeil.T.Cloud.Close
-/


/-! ### OAI.NumberTheory.HeckeWeil.T.Parity.Test -/
/-!
# The parity-check tensor test and its disjoint aliases
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Parity

variable {I : Type} [Fintype I] {n : ℕ}

/-- Grids with zero checks. -/
abbrev Board (I : Type) [Fintype I] (n : ℕ) := {g : Grid I n // checks g = 0}

section
variable {E : Type} [AddCommGroup E] (x : I → E)

/-- Layout of one origin's bits before offset. -/
def oneRow : Layout E (I → Bit) := Layout.pi (fun i => Layout.atom (x i) Bit)

/-- All origins. -/
def raw (n : ℕ) : Layout E (Grid I n) :=
  Layout.pi (fun o => (oneRow x).map (· + loc x o))

lemma rel_raw (a : E) (g h : Grid I n) :
    (raw x n).rel a g h ↔ ∀ o i, x i + loc x o = a → g o i = h o i := by
  simp [raw, oneRow]
  simp only [eq_comm]

/-- Restrict to the board, still rectangular since checks are local. -/
def test (n : ℕ) : Layout E (Board I n) where
  rel a g h := (raw x n).rel a g h
  equivalence a := ((raw x n).equivalence a).comap _
  separate h := Subtype.ext ((raw x n).separate h)
  glue d f := by
    obtain ⟨g, h⟩ := (raw x n).glue d (fun a => (f a).val)
    refine ⟨⟨g, ?_⟩, h⟩
    funext y
    have e := (rel_raw ..).mp (h (checkLoc x y))
    refine Eq.trans ?_ (congrFun (f (checkLoc x y)).property y)
    exact Finset.sum_congr rfl fun i _ => e _ i (loc_touch x i y)

variable {K : Type} [Field K]

/-- Equality tensor. -/
def delta (g : I → Bit) : K := if ∀ i j, g i = g j then 1 else 0

/-- Repeat at all origins. -/
def sync (g : Grid I n) : K := if ∀ o i j, g o i = g o j then 1 else 0

lemma sync_as : sync = (tpi (fun _ => delta) : Grid I n → K) := by
  ext g
  simp [sync, delta, Finset.prod_ite_zero]

/-- Synchronization on the board: our arithmetic probe. -/
def probe (g : Board I n) : K := sync g.val

lemma probe_ne : (probe : Board I n → K) ≠ 0 := by
  intro h
  simpa [probe, sync] using congrFun h ⟨0, checks_zero⟩

lemma probe_int (g : Board I n) : IsIntegral ℤ (probe g : K) := by
  unfold probe sync; split
  · exact isIntegral_one
  · exact isIntegral_zero

variable [Nonempty I]

/-- Translate from zero syndrome; embeds probe as subtensor of sync. -/
def mask (s : Syndrome I n) (g : Board I n) : Grid I n :=
  g.val + repeatBit (parity_surj s).choose

lemma mask_local (s : Syndrome I n) : (test x n).Local (raw x n) (mask s) := by
  intro a g h r
  refine (rel_raw ..).mpr fun o i hi => ?_
  simp [mask, (rel_raw ..).mp r o i hi]

lemma checks_mask (s : Syndrome I n) (g : Board I n) : checks (mask s g) = s := by
  rw [mask, checks_add, g.property, zero_add]
  exact (parity_surj s).choose_spec

lemma mask_inj : Function.Injective (Function.uncurry (mask (I := I) (n := n))) := by
  rintro ⟨s, g⟩ ⟨t, h⟩ (e : mask s g = mask t h)
  have st : s = t := by rw [← checks_mask s g, e, checks_mask]
  subst t
  exact Prod.ext rfl (Subtype.ext (add_right_cancel e))

lemma mask_sync (s : Syndrome I n) (g : Board I n) :
    (sync (mask s g) : K) = probe g := by simp [mask, sync, probe, repeatBit]

/-- From codewords to grid indices. -/
def writeCode (b : Code I n) : Board I n := ⟨repeatBit b.val, b.property⟩

lemma write_inj : Function.Injective (writeCode (I := I) (n := n)) :=
  fun _ _ h => Subtype.ext (funext fun o =>
    congrFun (congrFun (congrArg Subtype.val h) o) Classical.ofNonempty)

lemma probe_push : View.push writeCode 1 = (probe : Board I n → K) := by
  ext g
  by_cases h : g ∈ Set.range writeCode
  · obtain ⟨b, rfl⟩ := h
    rw [View.push_injective _ write_inj]
    simp [probe, sync, writeCode, repeatBit]
  · rw [View.push_of_notMem _ _ h, probe, sync, ite_eq_right]
    intro e
    let b : Word I n := fun o => g.val o Classical.ofNonempty
    have eq : repeatBit b = g.val := funext fun o => funext fun i => e o _ i
    exact h ⟨⟨b, by rw [parity, eq]; exact g.property⟩, Subtype.ext eq⟩

end

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

lemma exact_probe [Nonempty I] [DecidableEq E] {H : ExactPrice E K} (ha : Anchor H)
    (x : I → E) (n : ℕ) :
    Nat.card (Cell I (n + 1)) * (width (Finset.univ.image x) * Real.log 2) ≤
      H.real (test x n) probe := by
  let y (i : I) (o : Free n i) := x i + loc x o.val
  have h := wired_bound H free ha x y _ _ (sum_free x)
  rw [show (Nat.card Bit : ℝ) = 2 by simp [Bit, Nat.card_eq_fintype_card, ZMod.card]] at h
  rw [← WithBot.coe_le_coe, ← Price.book_real, H.rules.coe_real _ probe_ne]
  rw [← H.rules.vval_view, ← probe_push, ← H.rules.vval_comap]
  refine h.trans (H.rules.vmono (by simp [Tariff.cold]) ?_ 1)
  intro a b c hr
  refine (rel_wired ..).mpr fun i o hi => ?_
  change (raw x n).rel a (repeatBit b.val) (repeatBit c.val) at hr
  exact (rel_raw ..).mp hr o.val i hi

end Parity

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Cloud.Mean -/
/-!
# A stationary mean by separation
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open MeasureTheory Filter Topology
open scoped Classical

namespace Mean

universe u

variable {X : Type u} [TopologicalSpace X]
variable {E : Type} [AddCommMonoid E]

/-- Action by continuous maps. -/
structure Action (E X : Type*) [AddCommMonoid E] [TopologicalSpace X] where
  τ : E → C(X, X)
  zero (x) : τ 0 x = x
  add (a b x) : τ (a + b) x = τ a (τ b x)

variable (A : Action E X) (S : AddSubmonoid C(X, ℝ))

/-- Positivity desiderata closed under shift/addition, and feasible singly. -/
structure Good : Prop where
  pos {f} : 0 ≤ f → f ∈ S
  feasible {f} : f ∈ S → ∃ x, 0 ≤ f x
  stable {f} : f ∈ S → ∀ a, f.comp (A.τ a) ∈ S

/-- Saturate by admitting any function with a sum of translates in `S`. -/
def sat : Set C(X, ℝ) :=
  {f | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → E), (∑ i, f.comp (A.τ (a i))) ∈ S}

lemma sat_of_mem {f} (hf : f ∈ S) : f ∈ sat A S := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, ?_⟩
  dsimp only
  rw [show f.comp (A.τ 0) = f by ext; simp [A.zero]]
  simpa

lemma sat_scale {f} (hf : f ∈ sat A S) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ((m : ℝ) / n) • f ∈ sat A S := by
  obtain ⟨I, _, _, a, ha⟩ := hf
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨Fin n × I, inferInstance, inferInstance, fun i => a i.2, ?_⟩
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [show ∀ i, (((m : ℝ) / n) • f).comp (A.τ (a i)) = ((m : ℝ) / n) • f.comp (A.τ (a i))
    from fun _ => rfl]
  rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
    mul_div_cancel₀ _ (by positivity),
    Nat.cast_smul_eq_nsmul]
  exact S.nsmul_mem ha _

lemma scale_cl {f} (hf : f ∈ closure (sat A S)) {r : ℝ} (hr : 0 ≤ r) :
    r • f ∈ closure (sat A S) := by
  have h := (tendsto_nat_floor_mul_div_atTop hr).comp tendsto_natCast_atTop_atTop
  apply isClosed_closure.mem_of_tendsto (h.smul (tendsto_const_nhds (x := f)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact map_mem_closure (continuous_const_smul _) hf fun g hg =>
    sat_scale A S hg _ hn

variable {A S} (h : Good A S)
include h

lemma add_sat {f g} (hf : f ∈ sat A S) (hg : g ∈ sat A S) : f + g ∈ sat A S := by
  obtain ⟨I, _, _, a, u⟩ := hf
  obtain ⟨J, _, _, b, v⟩ := hg
  refine ⟨I × J, inferInstance, inferInstance, fun i => a i.1 + b i.2, ?_⟩
  have h1 := S.sum_mem (t := Finset.univ) fun j _ => h.stable u (b j)
  have h2 := S.sum_mem (t := Finset.univ) fun i _ => h.stable v (a i)
  convert S.add_mem h1 h2 using 1
  ext x
  simp only [Fintype.sum_prod_type, ContinuousMap.sum_apply, ContinuousMap.add_apply,
    ContinuousMap.comp_apply, Finset.sum_add_distrib, ← A.add]
  rw [Finset.sum_comm]
  simp [add_comm]

lemma convex : Convex ℝ (closure (sat A S)) :=
  fun _ hx _ hy _ _ ha hb _ =>
    map_mem_closure₂ continuous_add (scale_cl A S hx ha) (scale_cl A S hy hb)
      (fun _ h₁ _ h₂ => add_sat h h₁ h₂)

variable [CompactSpace X]

lemma disj : (-1 : C(X, ℝ)) ∉ closure (sat A S) := by
  intro bad
  obtain ⟨f, hf, ⟨I, _, _, a, ha⟩⟩ := mem_closure_iff.mp bad (Metric.ball (-1) 1)
    Metric.isOpen_ball (Metric.mem_ball_self one_pos)
  have g (x : X) : f x < 0 := by
    have k : dist (f x) (-1) < 1 :=
      (ContinuousMap.dist_apply_le_dist (x := x) (f := f) (g := -1)).trans_lt hf
    rw [Real.dist_eq, abs_lt] at k
    linarith only [k.2]
  obtain ⟨x, hx⟩ := h.feasible ha
  rw [ContinuousMap.sum_apply] at hx
  exact hx.not_gt (Finset.sum_neg (fun _ _ => g _) Finset.univ_nonempty)

lemma coboundary (f : C(X, ℝ)) (a : E) :
    f.comp (A.τ a) - f ∈ closure (sat A S) := by
  let g := f.comp (A.τ a) - f
  have hg : Tendsto (fun r : ℝ => g + r • (1 : C(X, ℝ))) (𝓝[>] 0) (𝓝 g) := by
    nth_rw 2 [show g = g + (0 : ℝ) • (1 : C(X, ℝ)) by simp]
    exact tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul tendsto_const_nhds))
  apply mem_closure_of_tendsto hg
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖f‖ / r)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by
    exact_mod_cast (show (0 : ℝ) < n from lt_of_le_of_lt (by positivity) hn))
  refine ⟨Fin n, inferInstance, inferInstance, fun i => i.val • a, h.pos ?_⟩
  intro x
  change 0 ≤ (∑ i : Fin n, (g + r • 1).comp (A.τ (i.val • a))) x
  simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, g,
    ContinuousMap.sub_apply, ← A.add,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have tel := Finset.sum_range_sub (fun i => f (A.τ (i • a) x)) n
  rw [← Fin.sum_univ_eq_sum_range] at tel
  simp only [succ_nsmul'] at tel
  rw [tel]
  have g1 (y) : |f y| ≤ ‖f‖ := f.norm_coe_le_norm y
  linarith only [(abs_le.mp (g1 (A.τ (n • a) x))).1, (abs_le.mp (g1 (A.τ (0 • a) x))).2,
    (div_lt_iff₀ hr).mp hn]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- A stationary Radon probability simultaneously meeting those desiderata. -/
theorem stationary :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ a, μ.map (A.τ a) = μ) ∧
      ∀ f ∈ S, 0 ≤ ∫ x, f x ∂μ := by
  obtain ⟨L, b, hb, hL⟩ := geometric_hahn_banach_point_closed (convex h) isClosed_closure (disj h)
  have inc {f} (hf : f ∈ S) := subset_closure (sat_of_mem A S hf)
  have b0 := hL 0 (inc S.zero_mem)
  rw [map_neg] at hb
  rw [map_zero] at b0
  have L1 : 0 < L 1 := by linarith
  let l := (L 1)⁻¹ • L
  have pos {f} (hf : f ∈ closure (sat A S)) : 0 ≤ l f := by
    apply mul_nonneg (inv_nonneg.mpr L1.le)
    by_contra! neg
    change L f < 0 at neg
    have k := hL _ (scale_cl _ _ hf (div_nonneg_of_nonpos b0.le neg.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ neg.ne] at k
    exact k.false
  have mono : Monotone l := by
    intro f g le
    rw [← sub_nonneg, ← map_sub]
    exact pos (inc (h.pos (fun x => sub_nonneg.mpr (le x))))
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := {
    toFun := fun f => l f.toContinuousMap
    map_add' := fun _ _ => map_add l _ _
    map_smul' := fun _ _ => map_smul l _ _
    monotone' := fun _ _ e => mono e }
  let μ := RealRMK.rieszMeasure Λ
  have int (f : C(X, ℝ)) : ∫ x, f x ∂μ = l f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  have reg : μ.Regular := by dsimp [μ]; infer_instance
  have prob : IsProbabilityMeasure μ := by
    have t := int 1
    rw [show l 1 = 1 from inv_mul_cancel₀ L1.ne'] at t
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at t
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← Measure.real_def, t, ENNReal.ofReal_one]
  refine ⟨μ, prob, reg, ?_, fun f hf => (int f).symm ▸ pos (inc hf)⟩
  intro a
  have ir : (μ.map (A.τ a)).InnerRegular := .map_of_continuous (A.τ a).continuous
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  change (∫ x, f.toContinuousMap x ∂_) = _
  rw [integral_map (A.τ a).continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let g := f.toContinuousMap
  change (∫ x, g.comp (A.τ a) x ∂μ) = ∫ x, g x ∂μ
  rw [int, int]
  have lo := pos (coboundary h g a)
  have hi := pos (coboundary h (-g) a)
  rw [show (-g).comp (A.τ a) = -(g.comp (A.τ a)) from rfl, map_sub, map_neg, map_neg] at hi
  rw [map_sub] at lo
  linarith only [hi, lo]

end Mean

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Extract.Minor -/
/-!
# Minorizing a soft price

Adapted from ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant, abstracting the extraction step.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft logBot scaleBot)
open Filter
open scoped Classical

variable {E K : Type} [Field K]

/-- Soft triangle inequality, all sites. -/
def Soft (w : ℝ) (p : Book E K) : Prop :=
  ∀ {X I : Type} [Finite X] [Fintype I] (L : Layout E X) (T : I → X → K),
    p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))

/-- Constraints to start spectralization. -/
structure Shape (p : Book E K) (w : ℝ) : Prop where
  pos : 0 < w
  soft : Soft w p
  unit : p.val (Layout.subsingle E Unit) 1 = 0
  pull {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      (f : Y ≃ X) (hf : M.Local L f) (T) :
    p.val M (T ∘ f) ≤ p.val L T
  submul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) ≤ p.val L T + p.val M U

/-- Spectralized minorant that respects contextual inequalities. -/
structure Minor (p : Book E K) (w : ℝ) (q : Book E K) : Prop where
  soft : Soft w q
  unit : q.val (Layout.subsingle E Unit) 1 = 0
  le {X : Type} [Finite X] (L : Layout E X) (T) : q.val L T ≤ p.val L T
  mul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    q.val (L.prod M) (tmul T U) = q.val L T + q.val M U
  lift {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {T U} {a b : WithBot ℝ}
      (h : ∀ {Z : Type} [Finite Z] (N : Layout E Z) (V),
        p.val (L.prod N) (tmul T V) + a ≤ p.val (M.prod N) (tmul U V) + b) :
    q.val L T + a ≤ q.val M U + b

variable {X : Type} [Finite X] {w : ℝ} {p : Book E K}

lemma Soft.zero (hs : Soft w p) (L : Layout E X) : p.val L 0 = ⊥ := by
  simpa using hs L (fun _ : Empty => 0)

open Schanuel.TensorPrice (Obj Raw)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.Envelope

lemma normOut_zero (w) : normOut w 0 = 1 := by simp [normOut]

lemma normOut_bot (w) : normOut w ⊥ = 0 := by simp [normOut]

lemma normOut_nsmul (w) (n : ℕ) (x) : normOut w (n • x) = normOut w x ^ n := by
  induction n with
  | zero => rw [zero_smul, normOut_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, normOut_add, ih, pow_succ]

theorem Shape.exists_minor (hp : Shape p w) (L : Layout E X) (T : X → K) :
    ∃ q, Minor p w q ∧ ∀ b, q.val L T < b → ∀ᶠ n : ℕ in atTop,
      p.val (L.pow n) (tpow T n) < n • b := by
  have he := normOut_strictMono hp.pos
  have hw := hp.pos
  have rel {r s : Raw K E} (h : r.Rel s) : p.val r.lay r.val ≤ p.val s.lay s.val := by
    rcases h with ⟨e, hf, h⟩ | ⟨hr, -⟩
    · rw [funext h]
      exact hp.pull e hf _
    · rw [hr, Soft.zero hp.soft]; exact bot_le
  let F : Obj K E → ℝ := Quotient.lift (fun r => normOut w (p.val r.lay r.val)) fun _ _ h =>
    congrArg _ (le_antisymm (rel h) (rel (Raw.Rel.symm h)))
  have hn (x) : 0 ≤ F x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    exact normOut_nonneg ..
  have hu : F 1 = 1 := by
    change normOut w (p.val (Layout.subsingle E Unit) 1) = _
    rw [hp.unit, normOut_zero]
  have hb (x y) : F (x * y) ≤ F x * F y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact (he.monotone (hp.submul r.lay s.lay r.val s.val)).trans (normOut_add ..).le
  obtain ⟨G, hc, hg⟩ := OrbitCone.extract hn hu (fun x => ⟨_, hb x⟩) (Raw.of L T).obj
  let q : Book E K := ⟨fun M U => scaleBot w (logBot (G (Raw.of M U).obj))⟩
  have e {Y : Type} [Finite Y] (M : Layout E Y) (U) :
      normOut w (q.val M U) = G (Raw.of M U).obj := by
    simp only [q, normOut, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, inv_mul_cancel₀ hw.ne', ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one,
      ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_logBot (hc.nonneg hn _)]
  refine ⟨q, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro Y I _ _ M U
    rw [← he.le_iff_le, normOut_soft hw]
    simp only [e]
    apply hc.le_sum
    intro z
    obtain ⟨r, rfl⟩ := z.exists_rep
    change normOut w (p.val (M.prod r.lay) (tmul (∑ i, U i) r.val)) ≤
      ∑ i, normOut w (p.val (M.prod r.lay) (tmul (U i) r.val))
    rw [← normOut_soft hw, he.le_iff_le, show tmul (∑ i, U i) r.val = ∑ i, tmul (U i) r.val
      by ext; simp [Finset.sum_mul]]
    exact hp.soft _ _
  · apply he.injective
    rw [normOut_zero, e]
    exact map_one G
  · intro Y _ M U
    rw [← he.le_iff_le, e]
    exact hc.bound (map_one G) (hb _)
  · intros
    apply he.injective
    rw [normOut_add, e, e, e, ← map_mul]
    rfl
  · intro X Y _ _ M N U V a b h
    rw [← he.le_iff_le, normOut_add, normOut_add, e, e,
      mul_comm _ (normOut w a), mul_comm _ (normOut w b)]
    apply hc.coeff_le
    intro z
    obtain ⟨r, rfl⟩ := z.exists_rep
    have g := he.monotone (h r.lay r.val)
    rw [normOut_add, normOut_add, mul_comm _ (normOut w a), mul_comm _ (normOut w b)] at g
    exact g
  · intro b h
    rw [← he.lt_iff_lt, e] at h
    filter_upwards [hg _ h] with n hn
    rw [← he.lt_iff_lt, normOut_nsmul]
    rw [← (Raw.of L T).power_obj] at hn
    exact hn

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Extract.Fair -/
/-!
# Constraints preserved under extraction
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)

/-- Upper bounds, cost inheritance and a burst rule: local extraction of
many disjoint identical copies yields a lower bound (at infinity the copies
pay a bonus reflecting the thermal Euclidean size). -/
structure Fair (p : Book E k.F) : Prop where
  upper {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
    p.val L (k.emb ∘ T) ≤ H.val L T + ((k.tariff ht)).mass (k.emb ∘ T)
  inherit_bound {X Y : Type} [Finite X] [Finite Y]
      {L : Layout E X} {M : Layout E Y} {A a} (h : H.Cost L M A a) (T) :
    p.val M (mv (A.map k.emb) T) ≤ p.val L T + (a + ((k.tariff ht)).feeOp (A.map k.emb))
  burst {X Y I : Type} [Finite X] [Finite Y] [Fintype I] [Nonempty I]
      {L : Layout E X} {M : Layout E Y} (f : I → Y → X)
      (hf : ∀ i, M.Local L (f i))
      (inj : Function.Injective (Function.uncurry f))
      {T U} (eq : ∀ i, T ∘ f i = U) :
    p.val M U + ↑(((k.tariff ht)).c * Real.log (Fintype.card I)) ≤ p.val L T
  scalar {X : Type} [Finite X] (L : Layout E X) (a : k.F) (T) :
    p.val L (a • T) ≤ p.val L T + ((k.tariff ht)).scalar a

namespace Fair

open scoped Kronecker
variable {H k ht} {p : Book E k.F} (h : Fair H k ht p)
include h
variable {X Y : Type} [Finite X] [Finite Y]

lemma stable {L : Layout E X} {M : Layout E Y} {A a} (ha : H.Cost L M A a)
    {Z : Type} [Finite Z] [DecidableEq Z] (N : Layout E Z) (T) :
    p.val (M.prod N) (mv (A.map k.emb ⊗ₖ (1 : Matrix Z Z k.F)) T) ≤
      p.val (L.prod N) T + (a + ((k.tariff ht)).feeOp (A.map k.emb)) := by
  have b := h.inherit_bound (ha.kron_one N) T
  rw [show (A ⊗ₖ (1 : Matrix Z Z K)).map k.emb =
      A.map k.emb ⊗ₖ (1 : Matrix Z Z k.F) by ext; simp [Matrix.one_apply, apply_ite k.emb]] at b
  exact b.trans (add_le_add le_rfl (add_le_add le_rfl (((k.tariff ht)).feeOp_kron_one _)))

lemma minor {w : ℝ} {q} (hq : Minor p w q) : Fair H k ht q where
  upper L T := (hq.le _ _).trans (h.upper L T)
  inherit_bound ha T := by
    rw [← add_zero (q.val _ _)]
    apply hq.lift
    intro Z _ N V
    simpa only [mv_kron_tmul, one_mv, add_zero] using h.stable ha N (tmul T V)
  scalar L a T := by
    rw [← add_zero (q.val _ _)]
    apply hq.lift
    intro Z _ N V
    rw [add_zero, show tmul (a • T) V = a • tmul T V from funext fun _ => mul_assoc ..]
    exact h.scalar ..
  burst := by
    intro X Y I _ _ _ _ L M f hf inj T U eq
    rw [← add_zero (q.val L T)]
    apply hq.lift
    intro Z _ N V
    rw [add_zero]
    refine h.burst (L := L.prod N) (M := M.prod N) (fun i yz => (f i yz.1, yz.2))
      (fun i _ _ _ e => ⟨hf i _ e.1, e.2⟩) ?_ ?_
    · rintro ⟨i, y, z⟩ ⟨j, y', z'⟩ he
      obtain ⟨g, rfl⟩ : f i y = f j y' ∧ z = z' := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (inj (a₁ := (i, y)) (a₂ := (j, y')) g)
      rfl
    · intro i
      rw [← eq i]; rfl

lemma pull {L : Layout E X} {M : Layout E Y} {f} (hf : M.Local L f)
    (inj : Function.Injective f) (T) :
    p.val M (T ∘ f) ≤ p.val L T := by
  simpa using h.burst (fun _ : Unit => f) (fun _ => hf)
    (fun _ _ e => Prod.ext (by subsingleton) (inj e)) (T := T) (fun _ => rfl)

lemma val_smul (L : Layout E X) (a : k.F) (T) :
    p.val L (a • T) = ((k.tariff ht)).scalar a + p.val L T := by
  rw [add_comm]
  apply le_antisymm (h.scalar ..)
  by_cases ha : a = 0
  · simp [ha]
  have g := add_le_add (h.scalar L a⁻¹ (a • T)) (le_refl (((k.tariff ht)).scalar a))
  rwa [inv_smul_smul₀ ha, add_assoc, ← Tariff.scalar_mul, inv_mul_cancel₀ ha, Tariff.scalar_one, add_zero] at g

lemma val_zero (L : Layout E X) : p.val L 0 = ⊥ := by
  simpa using h.val_smul L 0 0

lemma eq_bot (hu : p.val (Layout.subsingle E Unit) 1 = 0) {L : Layout E X} {T} :
    p.val L T = ⊥ ↔ T = 0 := by
  refine ⟨fun hz => funext fun x => ?_, by rintro rfl; exact h.val_zero _⟩
  have le := h.pull ((Layout.subsingle E Unit).local_const L x)
    (Function.injective_of_subsingleton _) T
  rw [hz, show T ∘ (fun _ : Unit => x) = T x • (1 : Unit → k.F)
      from funext fun _ => (mul_one _).symm, h.val_smul, hu, add_zero] at le
  simpa using le

lemma free {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (ha : IsLocal L M A) (T) :
    p.val M (mv (A.map k.emb) T) ≤ p.val L T + ((k.tariff ht)).feeOp (A.map k.emb) := by
  simpa using h.inherit_bound (H.cost_free ha) T

lemma move (L : Layout E Y) (a b : E) (T) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X)) := by
  have e := h.inherit_bound (H.cost_move L a b) T
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mv] at e
  exact e.trans (add_le_add le_rfl (add_le_of_nonpos_right ((k.tariff ht)).feeOp_one))

end Fair

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Cloud.Contract -/
/-!
# Candidates for arithmetic laws
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

section

variable {K X : Type} [Field K] [Finite X]

lemma Tariff.mass_push (C : Tariff K) {Y : Type} [Finite Y] {f : X → Y}
    (hf : Function.Injective f) (T : X → K) :
    C.mass (View.push f T) = C.mass T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq]
  apply le_antisymm
  · refine soft_inj C.c_nonneg (fun y x => f x = y) ?_ (fun _ _ _ e d => e.symm.trans d)
    intro y hy
    have : y ∈ Set.range f := by
      by_contra e
      rw [View.push_of_notMem _ _ e, scalar_zero] at hy
      exact hy rfl
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl, by rw [View.push_injective _ hf]⟩
  · exact soft_inj C.c_nonneg (fun x y => f x = y)
      (fun _ _ => ⟨_, rfl, by rw [View.push_injective _ hf]⟩)
      (fun _ _ _ e d => hf (e.trans d.symm))

end

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)

/-- Provisional price: GHZ rates and direct sums still to certify;
compact, translation-stable constraints. -/
structure Candidate (p : Book E k.F) : Prop where
  rules : Rules (k.tariff ht) p
  fair : Fair H k ht p
  fold {s : Finset E} (hs : s.Nonempty) : Fold p s (((k.tariff ht)).pad s)

variable {H k ht} {p : Book E k.F}

lemma Fair.vupper (h : Fair H k ht p) {X : Type} [Finite X] {V : View E X} (hv : V.Separates)
    (T : X → K) :
    p.vval V (k.emb ∘ T) ≤ H.vval V T + ((k.tariff ht)).mass (k.emb ∘ T) := by
  rw [← ((k.tariff ht)).mass_push hv.injective, ← View.expand, Book.vval, V.expand_hom]
  exact h.upper _ _

lemma Fair.rate (h : Fair H k ht p) (r : Rules (k.tariff ht) p) {s : Finset E} (hs : s.Nonempty) :
    p.rate s ≤ width s + ((k.tariff ht)).c := by
  let X := Fin 2
  have u := h.vupper (ghz_sep hs) (1 : X → K)
  rw [show k.emb ∘ (1 : X → K) = 1 by ext; simp, Tariff.mass_eq] at u
  change p.ghz s X ≤ H.book.ghz s X + _ at u
  rw [r.ghz_eq hs, H.rules.ghz_eq hs, (H.split hs).rate H.rules] at u
  apply (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
  rw [add_mul]
  simpa [X, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, ← WithBot.coe_add, -WithBot.coe_mul] using u

lemma candidate (r : Rules (k.tariff ht) p) (h : Fair H k ht p)
    (c : ∀ s : Finset E, s.Nonempty → ∃ w, Crude p s w) :
    Candidate H k ht p :=
  ⟨r, h, fun {s} hs => by
    obtain ⟨w, hw⟩ := c s hs
    exact (r.endogenous_fold hs hw).mono (add_le_add (h.rate r hs) le_rfl)⟩

lemma Fair.shift (h : Fair H k ht p) (e : E) : Fair H k ht (p.shift e) where
  upper L T := by rw [← H.transl L T e]; exact h.upper _ T
  inherit_bound g T := h.inherit_bound (H.cost_shift g e) T
  scalar L := h.scalar _
  burst f hf inj _ _ eq := h.burst f (fun i => (hf i).map _) inj eq

lemma Candidate.shift (h : Candidate H k ht p) (e : E) : Candidate H k ht (p.shift e) :=
  candidate (h.rules.shift e) (h.fair.shift e)
    (fun _ hs => ⟨_, (h.fold (hs.image (· + e))).map.crude⟩)

open scoped ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis

lemma Candidate.of_limit {A : Type*} {f : A → Book E k.F} {l : Filter A} [l.NeBot]
    (hf : Tendsto f l (𝓝 p)) (h : ∀ᶠ a in l, Candidate H k ht (f a)) :
    Candidate H k ht p where
  rules := Rules.of_limit (k.tariff ht) hf (h.mono fun _ g => g.rules)
  fair := {
    upper L T := le_of_tendsto (Book.tendsto_val hf _ _) (h.mono fun _ g => g.fair.upper L T)
    inherit_bound b T := le_of_tendsto_of_tendsto (Book.tendsto_val hf _ _)
      ((Book.tendsto_val hf _ _).add tendsto_const_nhds)
      (h.mono fun _ g => g.fair.inherit_bound b T)
    scalar L a T := le_of_tendsto_of_tendsto (Book.tendsto_val hf _ _)
      ((Book.tendsto_val hf _ _).add tendsto_const_nhds)
      (h.mono fun _ g => g.fair.scalar L a T)
    burst b hb inj _ _ eq := le_of_tendsto_of_tendsto
      ((Book.tendsto_val hf _ _).add tendsto_const_nhds) (Book.tendsto_val hf _ _)
      (h.mono fun _ g => g.fair.burst b hb inj eq) }
  fold hs := by
    obtain ⟨a, ha⟩ := h.exists
    have nn := (ha.fold hs).nonneg
    exact ⟨nn, fun hv T => le_of_tendsto_of_tendsto (Book.tendsto_val hf _ _)
      (((ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_soft nn).tendsto _).comp
        (tendsto_pi_nhds.mpr fun _ => Book.tendsto_val hf _ _))
      (h.mono fun _ g => (g.fold hs).bound hv T)⟩

variable (H k ht)

lemma Candidate.compact : IsCompact {p | Candidate H k ht p} := by
  apply (compact_rules (k.tariff ht)).of_isClosed_subset _ (fun _ h => Candidate.rules h)
  refine isClosed_iff_clusterPt.mpr fun p hp => ?_
  let l := 𝓝 p ⊓ 𝓟 {x | Candidate H k ht x}
  have : l.NeBot := hp
  exact Candidate.of_limit (l := l) (tendsto_id.mono_left inf_le_left)
    (mem_inf_of_right (mem_principal_self _))

/-- Space of candidates. -/
abbrev Candidates := {p // Candidate H k ht p}

instance : CompactSpace (Candidates H k ht) :=
  isCompact_iff_compactSpace.mp (Candidate.compact H k ht)

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Extract.Hull -/
/-!
# Soft envelope
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis

namespace Pan

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)

variable {X : Type} (w : ℝ)

/-- An atom: scalar times global tensor. -/
def piece (T : X → K) (a : k.F) : X → k.F := a • (k.emb ∘ T)

variable [Finite X]

/-- Asking price: exact price plus thermal size. -/
def bid (L : Layout E X) (T : X → K) (a : k.F) :=
  H.val L T + ((k.tariff ht)).mass (piece k T a)

/-- Assemble atoms by addition, charging via softmax. -/
def offers (L : Layout E X) (T : X → k.F) : Set (WithBot ℝ) :=
  {b | ∃ (I : Type) (_ : Fintype I) (U : I → X → K) (a : I → k.F),
    (∑ i, piece k (U i) (a i)) = T ∧
    soft w (fun i => bid H k ht L (U i) (a i)) = b}

/-- Envelope pricing. -/
def book : Book E k.F where
  val L T := sInf (offers H k ht w L T)


lemma offers_ne (L : Layout E X) (T) : (offers H k ht w L T).Nonempty := by
  let := Fintype.ofFinite X
  refine ⟨_, X, inferInstance, fun i x => if x = i then 1 else 0, T, ?_, rfl⟩
  ext
  simp [piece, apply_ite k.emb]

lemma mem_closure (L : Layout E X) (T) :
    ((book H k ht w)).val L T ∈ closure (offers H k ht w L T) :=
  csInf_mem_closure (offers_ne ..) (OrderBot.bddBelow _)

lemma le_bid (L : Layout E X) (T) (a) : ((book H k ht w)).val L (piece k T a) ≤ (bid H k ht) L T a :=
  csInf_le (OrderBot.bddBelow (offers H k ht w _ _))
    ⟨Unit, inferInstance, fun _ => T, fun _ => a,
      by simp, by rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const]; simp⟩

variable {w}

lemma softBook (hw : 0 ≤ w) : Soft w (book H k ht w) := by
  intro X I _ _ L T
  let s := Set.pi Set.univ (fun i => offers H k ht w L (T i))
  have hc : (fun i => ((book H k ht w)).val L (T i)) ∈ closure s := by
    rw [show closure s = _ from closure_pi_set _ _]
    exact fun _ _ => mem_closure H k ht w L _
  refine (isClosed_le continuous_const (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_soft hw)).closure_subset_iff.mpr ?_ hc
  intro b hb
  choose J _ U a eq cost using fun i => hb i (Set.mem_univ i)
  refine csInf_le (OrderBot.bddBelow (offers H k ht w _ _))
    ⟨Sigma J, inferInstance, fun i => U i.1 i.2, fun i => a i.1 i.2, ?_, ?_⟩
  · simp only [Fintype.sum_sigma, eq]
  · rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_sigma]
    simp only [cost]

lemma induction (hw : 0 ≤ w) (L : Layout E X) (f : (X → k.F) → WithBot ℝ)
    (a : WithBot ℝ)
    (hs : ∀ {I : Type} [Fintype I] (T), f (∑ i : I, T i) ≤ soft w (f ∘ T))
    (ha : ∀ T b, f (piece k T b) ≤ (bid H k ht) L T b + a)
    (T) :
    f T ≤ ((book H k ht w)).val L T + a := by
  refine (isClosed_le continuous_const (continuous_id.add continuous_const)).closure_subset_iff.mpr
    ?_ (mem_closure H k ht w L T)
  rintro _ ⟨I, _, U, b, rfl, rfl⟩
  apply (hs _).trans
  rw [Pi.add_apply, id_eq, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun _ => ha _ _

lemma submul (hw : 0 ≤ w) {Y : Type} [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    ((book H k ht w)).val (L.prod M) (tmul T U) ≤ ((book H k ht w)).val L T + ((book H k ht w)).val M U := by
  refine induction H k ht hw L (fun V => ((book H k ht w)).val (L.prod M) (tmul V U)) _ ?_ ?_ T
  · intro I _ V
    rw [show tmul (∑ i, V i) U = ∑ i, tmul (V i) U by ext; simp [Finset.sum_mul]]
    exact softBook H k ht hw _ _
  intro V a
  rw [add_comm]
  refine induction H k ht hw M (fun W => ((book H k ht w)).val (L.prod M) (tmul (piece k V a) W)) _ ?_ ?_ U
  · intro I _ W
    rw [show tmul (piece k V a) (∑ i, W i) = ∑ i, tmul (piece k V a) (W i) by
      ext; simp [Finset.mul_sum]]
    exact softBook H k ht hw _ _
  intro W b
  have e : tmul (piece k V a) (piece k W b) = piece k (tmul V W) (a * b) := by
    ext; simp [piece]; ring
  rw [e, add_comm]
  refine (le_bid ..).trans ?_
  rw [bid, H.val_tmul, ← e, Tariff.mass_tmul, add_add_add_comm]
  exact le_rfl

lemma fair (hc : ((k.tariff ht)).c ≤ w) : Fair H k ht (book H k ht w) := by
  have hw := ((k.tariff ht)).c_nonneg.trans hc
  refine {upper := ?_, scalar := ?scale, inherit_bound := ?lin, burst := ?burst}
  · intro X _ L T
    simpa [bid, piece] using le_bid H k ht w L T 1
  case scale =>
    intro X _ L a T
    refine induction H k ht hw L (fun V => ((book H k ht w)).val L (a • V)) _ ?_ ?_ T
    · intro I _ V
      rw [Finset.smul_sum]
      exact softBook H k ht hw _ _
    intro V b
    have e : a • piece k V b = piece k V (a * b) := (mul_smul ..).symm
    rw [e]
    refine (le_bid ..).trans ?_
    rw [bid, bid, ← e, Tariff.mass_smul, add_comm (((k.tariff ht)).scalar a), ← add_assoc]
  case lin =>
    intro X Y _ _ L M A a ha T
    refine induction H k ht hw L (fun V => ((book H k ht w)).val M (mv (A.map k.emb) V)) _ ?_ ?_ T
    · intro I _ V
      rw [mv_sum]
      exact softBook H k ht hw _ _
    intro V b
    have e : mv (A.map k.emb) (piece k V b) = piece k (mv A V) b := by
      rw [piece, piece, mv_smul]
      let := Fintype.ofFinite X
      congr 1
      ext y
      simp [mv, finsum_eq_sum_of_fintype]
    rw [e]
    refine (le_bid ..).trans ?_
    rw [bid, bid, ← e, add_add_add_comm (H.val L V)]
    exact add_le_add (ha.bound _) (((k.tariff ht)).mass_mv ..)
  case burst =>
    intro X Y I _ _ _ _ L M f hf inj T U eq
    have c := ((k.tariff ht)).c_nonneg
    let := Fintype.ofFinite X
    let := Fintype.ofFinite Y
    rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, show (fun _ : I => ((book H k ht w)).val M U) = fun i => ((book H k ht w)).val M (T ∘ f i) by
      funext i; rw [eq], ← add_zero (((book H k ht w)).val L T)]
    refine induction H k ht hw L (fun V => soft _ (fun i => ((book H k ht w)).val M (V ∘ f i))) _ ?_ ?_ T
    · intro J _ V
      refine le_trans ?_ (soft_mix c hc (fun i j => ((book H k ht w)).val M (V j ∘ f i)))
      refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono c fun i => ?_
      rw [show (∑ j, V j) ∘ f i = ∑ j, V j ∘ f i by ext; simp]
      exact softBook H k ht hw _ _
    intro V a
    rw [add_zero, bid]
    calc
      _ ≤ soft ((k.tariff ht)).c (fun i => H.val L V + ((k.tariff ht)).mass (piece k V a ∘ f i)) := by
        refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono c fun i => (le_bid H k ht w M (V ∘ f i) a).trans
          (add_le_add ?_ le_rfl)
        have g := Price.Cost.bound (H.cost_free ((IsLocal.one L).submatrix (hf i) L.local_id)) V
        unfold mv at g
        simpa [Matrix.one_apply, finsum_eq_sum_of_fintype, Function.comp_def] using! g
      _ ≤ _ := by
        rw [soft_const_add]
        refine add_le_add le_rfl ?_
        simp_rw [Tariff.mass_eq]
        rw [← soft_prod _ (fun z : I × Y => ((k.tariff ht)).scalar ((piece k V a ∘ f z.1) z.2))]
        exact soft_inj c (fun i x => f i.1 i.2 = x) (fun i _ => ⟨_, rfl, le_rfl⟩)
          (fun _ _ _ e d => inj (e.trans d.symm))

lemma mass_le (hc : ((k.tariff ht)).c + ((k.tariff ht)).c ≤ w) (L : Layout E X) (T) :
    ((k.tariff ht)).mass T ≤ ((book H k ht w)).val L T := by
  let := Fintype.ofFinite X
  have hn := add_nonneg ((k.tariff ht)).c_nonneg ((k.tariff ht)).c_nonneg
  rw [← add_zero (((book H k ht w)).val L T)]
  refine induction H k ht (hn.trans hc) L _ _ ?_ ?_ T
  · intro I _ V
    exact (((k.tariff ht)).mass_sum V).trans (soft_mono_width hn hc _)
  intro V a
  rw [bid, add_zero]
  by_cases h : V = 0
  · rw [show piece k V a = 0 by ext; simp [piece, h], Tariff.mass_zero]; exact bot_le
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  apply le_add_of_nonneg_left
  exact (Tariff.cold_scalar hx).symm.le.trans (H.rules.entry L V x)

lemma shape (hw : 0 < w) (hc : ((k.tariff ht)).c + ((k.tariff ht)).c ≤ w) : Shape (book H k ht w) w := by
  have hf := fair H k ht ((le_add_of_nonneg_right ((k.tariff ht)).c_nonneg).trans hc)
  refine ⟨hw, softBook H k ht hw.le, ?_, fun e h => hf.pull h e.injective,
    submul H k ht hw.le⟩
  let L := Layout.subsingle E Unit
  have ex : H.val L 1 = 0 := by
    rw [show (1 : Unit → K) = Pi.single () 1 by ext ⟨⟩; simp]
    exact (H.rules.val_single L () 1).trans (Tariff.scalar_one _)
  have em : ((k.tariff ht)).mass (1 : Unit → k.F) = 0 := by
    rw [show (1 : Unit → k.F) = Pi.single () 1 by ext ⟨⟩; simp,
      Tariff.mass_single, Tariff.scalar_one]
  have u := hf.upper L 1
  rw [show k.emb ∘ (1 : Unit → K) = 1 by ext; simp, ex, em, add_zero] at u
  exact le_antisymm u (em.symm.le.trans (mass_le H k ht hc L _))

end Pan

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Marginal -/
/-!
# Local type partition

Same-marginals partition into boxes, preserving scores, with subexponentially
many classes.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {S X : Type} {n : ℕ}

/-- Same counts marginally at each site. -/
def Same (V : View S X) (x y : Fin n → X) : Prop :=
  ∀ a, ∃ e : Equiv.Perm (Fin n), ∀ i, V.rel a (x i) (y (e i))

namespace Same

variable {V : View S X} {x y z : Fin n → X}

lemma refl (x : Fin n → X) : Same V x x :=
  fun _ => ⟨Equiv.refl _, fun _ => V.refl ..⟩

lemma symm (h : Same V x y) : Same V y x := by
  intro a
  obtain ⟨e, g⟩ := h a
  exact ⟨e.symm, fun i => V.symm (by simpa using g (e.symm i))⟩

lemma trans (h : Same V x y) (k : Same V y z) : Same V x z := by
  intro a
  obtain ⟨e, g⟩ := h a
  obtain ⟨f, j⟩ := k a
  exact ⟨e.trans f, fun i => V.trans (g _) (j _)⟩

lemma of_type (h : wordType x = wordType y) : Same V x y := by
  obtain ⟨e, k⟩ := perm_of_wordType_eq h
  intro a
  exact ⟨e, fun i => by rw [k i]; exact V.refl _ _⟩

lemma score (h : Same V x y) {s} (hs : V.Score s) :
    ∑ i, s (x i) = ∑ i, s (y i) := by
  induction hs with
  | const => rfl
  | site a g =>
    obtain ⟨e, k⟩ := h a
    exact Fintype.sum_equiv e _ _ fun i => g (k i)
  | add _ _ hx hy => simp only [Finset.sum_add_distrib, hx, hy]

lemma pure [Finite X] {L : Layout S X} {K : Type} [CommMonoid K]
    (h : Same L.view x y) {f : X → K} (hf : L.Pure f) :
    ∏ i, f (x i) = ∏ i, f (y i) := by
  obtain ⟨s, c, g, hg, hf⟩ := hf
  simp_rw [hf, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ)]
  refine Finset.prod_congr rfl fun a _ => ?_
  obtain ⟨e, k⟩ := h a
  exact Fintype.prod_equiv e _ _ fun i => hg a _ _ (k i)

end Same

/-- Marginal equivalence. -/
def margSetoid (V : View S X) (n : ℕ) : Setoid (Fin n → X) :=
  ⟨Same V, Same.refl, Same.symm, Same.trans⟩

/-- Class of words up to sitewise counts. -/
def Marginal (V : View S X) (n : ℕ) := Quotient (margSetoid V n)

/-- Marginal type of a word. -/
def marginal (V : View S X) (x : Fin n → X) : Marginal V n :=
  Quotient.mk _ x

namespace Marginal

variable {V : View S X}

/-- Some word of that type. -/
def rep (m : Marginal V n) : Fin n → X := Quotient.out m

lemma eq_iff {x y : Fin n → X} : marginal V x = marginal V y ↔ Same V x y :=
  Quotient.eq

@[simp] lemma rep_margin (m : Marginal V n) : marginal V m.rep = m :=
  Quotient.out_eq _

/-- At most as many types as full count lists. -/
def embed (V : View S X) (n : ℕ) : Marginal V n ↪ Counts X n where
  toFun m := wordType m.rep
  inj' := by
    intro x y e
    simpa using eq_iff.mpr (Same.of_type (V := V) e)

instance [Finite X] : Finite (Marginal V n) :=
  Finite.of_injective _ (embed V n).injective

instance [Finite X] : Fintype (Marginal V n) :=
  Fintype.ofFinite _

lemma log_le [Finite X] (V : View S X) (n : ℕ) :
    Real.log (Fintype.card (Marginal V n)) ≤ Real.log (Nat.card (Counts X n)) := by
  rcases isEmpty_or_nonempty (Marginal V n) with h | h
  · simpa using log_natCard_nonneg (Counts X n)
  · refine Real.log_le_log (by positivity) ?_
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Nat.card_le_card_of_injective _ (embed V n).injective

/-- Words with that marginal type. -/
def cell (m : Marginal V n) := {x | marginal V x = m}

lemma same {m : Marginal V n} {x} (hx : x ∈ m.cell) : Same V x m.rep :=
  eq_iff.mp (hx.trans m.rep_margin.symm)

lemma box (m : Marginal V n) : Box (V.pow n) m.cell := by
  intro x h
  suffices Same V x m.rep from (eq_iff.mpr this).trans m.rep_margin
  intro a
  obtain ⟨y, hy, e⟩ := h a
  obtain ⟨d, g⟩ := same hy a
  exact ⟨d, fun i => V.trans (e i) (g i)⟩

end Marginal

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Extract.Ultra -/
/-!
# Extending nonarchimedean local operations by marginal type
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical

variable {E F : Type} [Field F]
variable {X Y : Type} [Finite X] [Finite Y]

/-- Matrix tensor power. -/
def tpowMat (A : Matrix Y X F) (n : ℕ) : Matrix (Fin n → Y) (Fin n → X) F :=
  Matrix.of fun y x => ∏ i, A (y i) (x i)

omit [Finite Y] in
lemma mv_tpowMat (A : Matrix Y X F) (T : X → F) (n : ℕ) :
    mv (tpowMat A n) (tpow T n) = tpow (mv A T) n := by
  let := Fintype.ofFinite X
  ext y
  simp [tpowMat, mv_apply, tpow, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma ultra_mv {C : Tariff F} {p : Book E F} {w : ℝ} (hw : 0 ≤ w)
    (ht : Times p)
    (hs : Soft w p)
    (smul : ∀ {X : Type} [Finite X] (L : Layout E X) (a : F) (T),
      p.val L (a • T) ≤ p.val L T + C.scalar a)
    (bit : ∀ {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y} {B},
      Box (M.prod L).view B → ∀ T,
      p.val M (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) ≤ p.val L T)
    {L : Layout E X} {M : Layout E Y} {A : Matrix Y X F} (h : IsLocal L M A) (T) :
    p.val M (mv A T) ≤ p.val L T + C.feeOp A := by
  let := Fintype.ofFinite X
  refine le_of_counts (Y × X) w fun n => ?_
  let V := (M.prod L).view
  let g (z : (Fin n → Y) × (Fin n → X)) : Fin n → Y × X := fun i => (z.1 i, z.2 i)
  let B (m : Marginal V n) := g ⁻¹' m.cell
  let a (m : Marginal V n) := ∏ i, A (m.rep i).1 (m.rep i).2
  let U (m : Marginal V n) (y) := ∑ᶠ x, (B m).indicator (fun _ => tpow T n x) (y, x)
  have e : tpow (mv A T) n = ∑ m, a m • U m := by
    rw [← mv_tpowMat]
    ext y
    simp only [mv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U,
      finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    let d := marginal V (g (y, x))
    rw [Finset.sum_eq_single d]
    · have hx : (y, x) ∈ B d := rfl
      rw [Set.indicator_of_mem hx]
      exact congrArg (· * _) ((Marginal.same (x := g (y, x)) hx).pure h)
    · intro m _ hm
      rw [Set.indicator_of_notMem (show (y, x) ∉ B m from Ne.symm hm), mul_zero]
    · simp
  rw [← ht.val_tpow, e]
  apply (hs _ _).trans
  refine le_trans (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw ?_) (add_le_add le_rfl
    (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (Marginal.log_le V n) hw)))
  intro m
  rw [nsmul_add, ← ht.val_tpow]
  refine (smul _ _ _).trans (add_le_add ?_ ?_)
  · have hb : Box ((M.pow n).prod (L.pow n)).view (B m) :=
      m.box.pull fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
    exact bit hb (tpow T n)
  · dsimp only [a]
    rw [C.scalar_prod]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => C.le_feeOp A (m.rep i).1 (m.rep i).2)

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Extract.Rules -/
/-!
# A fair minor obeys the pricing rules
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter
open scoped Classical

lemma IsLocal.induction {K F : Type} [Field K] [Field F] [TopologicalSpace F] [ContinuousMul F]
    (ι : K →+* F) (hd : DenseRange ι) {E X Y : Type} {L : Layout E X} {M : Layout E Y}
    {A : Matrix Y X F} (ha : IsLocal L M A)
    {P : Matrix Y X F → Prop} (hc : IsClosed {B | P B})
    (h : ∀ B : Matrix Y X K, IsLocal L M B → P (B.map ι)) : P A := by
  obtain ⟨s, c, f, hf, he⟩ := ha
  let g (z : F → F) := Matrix.of fun y x => z c * ∏ i ∈ s, z (f i (y, x))
  have hg : Continuous g := by dsimp [g]; fun_prop
  rw [show A = g id by ext y x; exact he (y, x)]
  refine (DenseRange.piMap (fun _ : F => hd)).induction_on (p := fun z => P (g z))
    id (hc.preimage hg) fun a => ?_
  let B := Matrix.of fun y x => a c * ∏ i ∈ s, a (f i (y, x))
  change P (g (ι ∘ a))
  rw [show g (ι ∘ a) = B.map ι by ext; simp [g, B]]
  exact h B ⟨s, a c, fun i => a ∘ f i, fun i _ _ e => congrArg a (hf i _ _ e), fun _ => rfl⟩

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)

lemma Coeff.continuous_scalar : Continuous ((k.tariff ht)).scalar :=
  ((k.tariff ht)).continuous_charge.comp continuous_norm

namespace Fair
open scoped ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis

variable {H k ht} {q : Book E k.F} (h : Fair H k ht q)
include h
variable {X Y : Type} [Finite X] [Finite Y]

lemma iso {L : Layout E X} {M : Layout E Y} {T U} (e : X ≃ Y)
    (r : ∀ a x y, L.rel a x y ↔ M.rel a (e x) (e y))
    (hm : ∀ x, T x = U (e x)) : q.val L T = q.val M U := by
  rw [show T = U ∘ e from funext hm]
  apply le_antisymm
  · exact h.pull (fun _ _ _ => (r ..).mp) e.injective U
  · have f : M.Local L e.symm := fun _ _ _ v => (r ..).mpr (by simpa)
    simpa [Function.comp_def] using h.pull f e.symm.injective (U ∘ e)

lemma bits (hc : ¬((k.tariff ht)).arch) {L : Layout E X} {M : Layout E Y} {B}
    (hb : Box (M.prod L).view B) (T) :
    q.val M (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) ≤ q.val L T := by
  let A : Matrix Y X K := Matrix.of fun y x => B.indicator (fun _ => 1) (y, x)
  have e : (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) = mv (A.map k.emb) T := by
    ext y
    unfold mv
    refine finsum_congr fun x => ?_
    by_cases d : (y, x) ∈ B <;> simp [A, d]
  rw [e]
  refine (h.free (A := A) (box_pure hb) T).trans (add_le_of_nonpos_right ?_)
  refine ((k.tariff ht)).feeOp_ultra hc fun y x => ?_
  by_cases d : (y, x) ∈ B <;> simp [A, d]

theorem rules (hd : v.IsInf → DenseRange k.emb) {p w} (hw : 0 ≤ w) (hm : Minor p w q) :
    Rules (k.tariff ht) q where
  val_eq_bot := h.eq_bot hm.unit
  val_tmul := hm.mul
  val_smul := h.val_smul
  move := h.move
  val_mv := by
    intro X Y _ _ L M A ha T
    by_cases hc : ((k.tariff ht)).arch
    · refine ha.induction k.emb (hd hc)
        (P := fun B => q.val M (mv B T) ≤ q.val L T + ((k.tariff ht)).feeOp B) ?_ (fun _ e => h.free e T)
      have cs := k.continuous_scalar ht
      have cq : Continuous (q.val M) :=
        continuous_of_sum_rule cs hw (hm.soft M) fun _ _ => (h.val_smul ..).le
      refine isClosed_le (cq.comp ?_) (continuous_const.add (Tariff.continuous_feeOp cs))
      let := Fintype.ofFinite X
      exact continuous_pi fun y => by simp_rw [mv_apply]; fun_prop
    · refine ultra_mv hw ?_ hm.soft h.scalar (h.bits hc) ha T
      refine ⟨h.iso, hm.mul, ?_⟩
      intro X _ _ L
      refine (h.iso (M := Layout.subsingle E Unit) (U := 1)
        (Equiv.equivPUnit X) ?_ (fun _ => rfl)).trans hm.unit
      intro a x y
      rw [Subsingleton.elim x y]
      simp

end Fair

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Extract.Descend -/
/-!
# Local field extension does not lower distance to a finitely generated span
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Arith
open scoped Classical

variable {K F X I : Type} [Field K] [Field F] [Finite X]

namespace Descent

-- Remove a column by residual projection.
theorem ultra (e : K →+* F) (C : Tariff F) (hc : ¬C.arch)
    (a : I → F) (s : Finset I) (T : X → K) (U : I → X → K) :
    ∃ b : I → K,
      C.mass (e ∘ T - ∑ i ∈ s, e (b i) • (e ∘ U i)) ≤
      C.mass (e ∘ T - ∑ i ∈ s, a i • (e ∘ U i)) := by
  let := Fintype.ofFinite X
  induction s using Finset.induction_on generalizing T U with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    let V := e ∘ U j
    by_cases hv : V = 0
    · simp only [show e ∘ U j = 0 from hv, smul_zero, zero_add]
      exact ih T U
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    obtain ⟨y, -, hy⟩ := Finset.univ.exists_max_image (fun x => C.abv (V x))
      ⟨x, Finset.mem_univ x⟩
    have pos : 0 < C.abv (V y) := (C.abv.pos hx).trans_le (hy x (Finset.mem_univ x))
    have nz : V y ≠ 0 := mt (C.abv.eq_zero.mpr) pos.ne'
    let red (R : X → K) := R - (R y / U j y) • U j
    let k (R : X → K) := R y / U j y
    let rhs (c : I → F) := e ∘ T - ∑ i ∈ s, c i • (e ∘ U i)
    have eqn (c : I → F) :
        e ∘ red T - ∑ i ∈ s, c i • (e ∘ red (U i)) =
        rhs c - (e (k T) - ∑ i ∈ s, c i * e (k (U i))) • V := by
      have r (R : X → K) : e ∘ red R = e ∘ R - e (k R) • V := by
        ext; simp [red, V, k]
      simp_rw [r, smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul, mul_smul]
      unfold rhs
      abel
    obtain ⟨b, hb⟩ := ih (red T) (fun i => red (U i))
    change C.mass (e ∘ red T - ∑ i ∈ s, (e ∘ b) i • (e ∘ red (U i))) ≤ _ at hb
    rw [eqn (e ∘ b), eqn a] at hb
    let d := k T - ∑ i ∈ s, b i * k (U i)
    refine ⟨Function.update b j d, ?_⟩
    rw [Function.update_self, Finset.sum_congr (g := fun i => e (b i) • (e ∘ U i)) rfl
      (fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]), add_comm, ← sub_sub, show e d = e (k T) - ∑ i ∈ s, (e ∘ b) i * e (k (U i)) by simp [d]]
    apply hb.trans
    rw [add_comm (a j • _), ← sub_sub]
    let D := rhs a - a j • V
    have g : e (k T) - ∑ i ∈ s, a i * e (k (U i)) = D y / V y + a j := by
      simp only [k, D, rhs, map_div₀, ← mul_div_assoc, ← Finset.sum_div,
        Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, sub_div, mul_div_cancel_right₀ _ nz, sub_add_cancel]
      rfl
    rw [g, add_smul, add_comm (_ • V), ← sub_sub]
    change C.mass (D - (D y / V y) • V) ≤ C.mass D
    rw [Tariff.mass_eq, C.c_nonarch hc, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    refine Finset.sup_le fun i _ => ?_
    change C.scalar (D i - D y / V y * V i) ≤ C.mass D
    rw [Tariff.mass, sub_eq_add_neg]
    refine C.charge_mono (C.abv.nonneg _) ((C.ultra hc _ _).trans (max_le (C.le_F D i) ?_))
    rw [C.abv.map_neg, map_mul, map_div₀]
    refine le_trans (mul_le_mul_of_nonneg_left (hy i (Finset.mem_univ i))
      (div_nonneg (C.abv.nonneg _) pos.le)) ?_
    rw [div_mul_cancel₀ _ pos.ne']
    exact C.le_F D y

variable [NumberField K] {v : Place K} (k : Coeff v) {t : ℝ} (ht : 0 < t)

lemma descend [Fintype I] (hd : v.IsInf → DenseRange k.emb)
    (T : X → K) (U : I → X → K) (a : I → k.F) {r : WithBot ℝ}
    (h : ((k.tariff ht)).mass (k.emb ∘ T - ∑ i, a i • (k.emb ∘ U i)) < r) :
    ∃ b : I → K, ((k.tariff ht)).mass (k.emb ∘ (T - ∑ i, b i • U i)) < r := by
  let f (a : I → k.F) := ((k.tariff ht)).mass (k.emb ∘ T - ∑ i, a i • (k.emb ∘ U i))
  suffices ∃ b : I → K, f (k.emb ∘ b) < r by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by rw [show k.emb ∘ (T - ∑ i, b i • U i) =
      k.emb ∘ T - ∑ i, (k.emb ∘ b) i • (k.emb ∘ U i) by ext; simp]; exact hb⟩
  by_cases hv : v.IsInf
  · by_contra! bad
    have hf : Continuous f := (Tariff.continuous_mass (k.continuous_scalar ht)).comp (by fun_prop)
    have g := DenseRange.piMap (fun _ : I => hd hv)
    exact h.not_ge (g.induction_on (p := fun b => r ≤ f b) a
      (isClosed_le continuous_const hf) bad)
  · obtain ⟨b, hb⟩ := ultra k.emb (k.tariff ht) hv a Finset.univ T U
    exact ⟨b, hb.trans_lt h⟩

end Descent

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Extract.Package -/
/-!
# A soft bid split in two
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft scaleBot)
open scoped Classical

namespace Pan

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)

variable {X : Type} [Finite X]

/-- Low envelope price implies approximation: cheap terms (relative to
their soft-budget shares) make a globally cheap combination once coefficients
are descended; the others must be small instead, hence a small error. -/
lemma package (hd : v.IsInf → DenseRange k.emb) {s : Finset E} (hs : s.Nonempty)
    {w} (hw : (Tariff.cold K).pad s + (((k.tariff ht)).c + ((k.tariff ht)).c) ≤ w)
    {L : Layout E X} (hL : L.supp ⊆ s) (T : X → K)
    {A B B' : ℝ}
    (h : (book H k ht w).val L (k.emb ∘ T) < ↑(A + B)) (hB : B < B') :
    ∃ Z, H.val L Z ≤ ↑A ∧ ((k.tariff ht)).mass (k.emb ∘ (T - Z)) ≤ ↑B' := by
  let := Fintype.ofFinite X
  let u := (Tariff.cold K).pad s
  let r := ((k.tariff ht)).c + ((k.tariff ht)).c
  have hf := H.fold hs
  have hr : 0 ≤ r := add_nonneg ((k.tariff ht)).c_nonneg ((k.tariff ht)).c_nonneg
  have wn := (add_nonneg hf.nonneg hr).trans hw
  obtain ⟨_, ⟨I, _, U, a, eq, rfl⟩, cost⟩ :=
    exists_lt_of_csInf_lt (offers_ne ..) h
  obtain ⟨p, hp, h⟩ := soft_budget wn (fun i => bid H k ht L (U i) (a i))
  let cheap (i : I) := H.val L (U i) ≤ ↑A + scaleBot u (p i)
  have low (i : I) (hi : ¬ cheap i) :
      ((k.tariff ht)).mass (piece k (U i) (a i)) ≤ ↑B + scaleBot r (p i) := by
    have hj : ↑A + scaleBot u (p i) < H.val L (U i) := not_le.mp hi
    by_contra! bad
    apply (h i).not_gt
    have nz : H.val L (U i) ≠ ⊥ := (bot_le.trans_lt hj).ne'
    apply lt_of_le_of_lt _ (WithBot.add_lt_add_left nz bad)
    apply le_trans _ (add_le_add hj.le le_rfl)
    rw [add_add_add_comm (↑A : WithBot ℝ), ← WithBot.coe_add, ← scale_add]
    exact add_le_add cost.le (scale_antitone (hp.nonpos i) hw)
  let V i := if cheap i then U i else 0
  let D i := piece k (U i) (a i) - a i • (k.emb ∘ V i)
  have dle : ((k.tariff ht)).mass (k.emb ∘ T - ∑ i, a i • (k.emb ∘ V i)) ≤ ↑B := by
    rw [← eq, ← Finset.sum_sub_distrib]
    refine (((k.tariff ht)).mass_sum D).trans (hp.bound hr fun i => ?_)
    by_cases hi : cheap i
    · simp [D, V, piece, hi]
    · simpa [D, V, hi, show k.emb ∘ (0 : X → K) = 0 by ext; simp] using low i hi
  obtain ⟨b, hb⟩ := Descent.descend k ht hd T V a
    (dle.trans_lt (WithBot.coe_lt_coe.mpr hB))
  refine ⟨_, (hf.bound hL _).trans (hp.bound hf.nonneg fun i => ?_), hb.le⟩
  rw [Price.book_val, H.val_smul]
  by_cases hi : cheap i
  · exact le_trans (add_le_of_nonpos_left (Tariff.cold_scalar_nonpos _))
      (by rw [show V i = U i from ite_eq_left hi]; exact hi)
  · rw [show V i = 0 from ite_eq_right hi, H.val_eq_bot.mpr rfl, WithBot.add_bot]
    exact bot_le

end Pan

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Cloud.Feasible -/
/-!
# Arithmetic feasibility for a single target
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

section
variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)

lemma candidate_for (hd : v.IsInf → DenseRange k.emb) {X : Type} [Finite X]
    (L : Layout E X) (T : X → K) :
    ∃ q : Candidates H k ht,
      ∀ A B : ℝ, q.val.val L (k.emb ∘ T) < ↑(A + B) →
        ∀ᶠ n : ℕ in atTop, ∃ Z,
          H.val (L.pow n) Z ≤ ↑(n * A) ∧
          ((k.tariff ht)).mass (k.emb ∘ (tpow T n - Z)) ≤ ↑(n * B) := by
  let s := insert (0 : E) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have nn := (H.fold hs).nonneg
  obtain ⟨w, hw⟩ := exists_gt ((Tariff.cold K).pad s + (((k.tariff ht)).c + ((k.tariff ht)).c))
  have cw := lt_of_le_of_lt (le_add_of_nonneg_left nn) hw
  have cn := ((k.tariff ht)).c_nonneg
  have wn := lt_of_le_of_lt (add_nonneg cn cn) cw
  obtain ⟨q, hq, h⟩ := (Pan.shape H k ht wn cw.le).exists_minor L (k.emb ∘ T)
  have hf := (Pan.fair H k ht ((le_add_of_nonneg_right cn).trans cw.le)).minor hq
  have hc : Candidate H k ht q := candidate (hf.rules hd wn.le hq) hf (by
    intro u _
    have f : Fold q u w := ⟨wn.le, fun _ _ => hq.soft _ _⟩
    exact ⟨_, f.crude⟩)
  refine ⟨⟨q, hc⟩, fun A B g => ?_⟩
  obtain ⟨b, gb, ble⟩ := exists_between g
  lift b to ℝ using (bot_le.trans_lt gb).ne'
  filter_upwards [eventually_gt_atTop 0, h _ gb] with n hn e
  have hsupp : (L.pow n).supp ⊆ s := by
    intro x hx
    exact Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr (L.supp_pow n hx))
  refine Pan.package H k ht hd hs hw.le hsupp _ (B := n * (b - A)) ?_
    (mul_lt_mul_of_pos_left (by have := WithBot.coe_lt_coe.mp ble; linarith) (by positivity))
  rw [show k.emb ∘ tpow T n = tpow (k.emb ∘ T) n by ext; simp [tpow],
    ← mul_add, add_sub_cancel]
  rwa [← WithBot.coe_nsmul, nsmul_eq_mul] at e

end

variable {t : ℝ} (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v) (ht : 0 < t)

/-- Joint space of individual candidates. -/
abbrev Cloud := ∀ v, Candidates H (k v) ht

variable {H k ht} {X : Type} [Finite X]

/-- Product-formula surplus contribution, including weight. -/
def surplus (L : Layout E X) (T : X → K) (q : Cloud H k ht) (v : Place K) :=
  v.weight * ((q v).val.real L ((k v).emb ∘ T) - H.real L T)

lemma feasible (h : Anchor H) (hd : ∀ v : Place K, v.IsInf → DenseRange (k v).emb)
    (L : Layout E X) {T : X → K} (nz : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s) :
    ∃ q : Cloud H k ht, 0 ≤ ∑ v ∈ s, surplus L T q v := by
  choose q hq using fun v => candidate_for H (k v) ht (hd v) L T
  let b (ε : ℝ) (v : Place K) :=
    (q v).val.real L ((k v).emb ∘ T) - H.real L T + ε
  let f (ε : ℝ) := ∑ v ∈ s, v.weight * b ε v
  suffices hf : 0 ≤ f 0 by
    exact ⟨q, by simpa [f, b, surplus] using hf⟩
  have c : Continuous f := by unfold f b; fun_prop
  apply ge_of_tendsto ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  apply h.height k ht L nz hi s hs (b ε) (half_pos hε)
  apply Eventually.frequently
  refine (eventually_all_finset s).mpr fun v _ => hq v _ _ ?_
  have g (z : WithBot ℝ) : z ≤ ↑(z.unbotD 0) := by cases z <;> simp
  apply lt_of_le_of_lt (g _)
  rw [WithBot.coe_lt_coe]
  unfold b Book.real
  linarith

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Cloud.Sys -/
/-!
# Stationary arithmetic laws on the cloud
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open MeasureTheory
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {t : ℝ} (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v) (ht : 0 < t)

lemma Coeff.emb_ne {v : Place K} (j : Coeff v) {X : Type} {T : X → K} (hn : T ≠ 0) :
    j.emb ∘ T ≠ 0 := fun e => hn (funext fun x => j.emb.injective (by simpa using congrFun e x))

lemma Coeff.integral_mass {v : Place K} (j : Coeff v) (hv : ¬v.IsInf) {X : Type} [Finite X]
    {T : X → K} (hi : ∀ x, IsIntegral ℤ (T x)) :
    (j.tariff ht).mass (j.emb ∘ T) ≤ 0 := by
  let := Fintype.ofFinite X
  let D := j.tariff ht
  rw [Tariff.mass_eq, D.c_nonarch hv, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  refine Finset.sup_le fun x _ => ?_
  change D.charge ‖j.emb (T x)‖ ≤ 0
  rw [j.isom, ← D.charge_one]
  apply D.charge_mono (v.abv.nonneg _)
  cases v with
  | inf => exact (hv rfl).elim
  | fin w => exact w.abv_le_one ⟨_, hi x⟩

namespace Cloud

/-- Shift placement. -/
def action : Mean.Action E (Cloud H k ht) where
  τ a := {
    toFun := fun q v => ⟨(q v).val.shift a, (q v).property.shift a⟩
    continuous_toFun := continuous_pi fun v =>
      ((Book.continuous_shift a).comp
        (continuous_subtype_val.comp (continuous_apply v))).subtype_mk _ }
  zero _ := funext fun _ => Subtype.ext (Book.shift_zero _)
  add _ _ _ := funext fun _ => Subtype.ext (Book.shift_add ..)

/-- Positivity test: dominates a surplus sum up to finite place set. -/
def tested (f : C((Cloud H k ht), ℝ)) : Prop :=
  ∃ (s : Finset (Place K)), (∀ σ, Place.inf σ ∈ s) ∧
  ∃ (X : Type) (_ : Finite X) (L : Layout E X) (T : X → K), T ≠ 0 ∧
    (∀ x, IsIntegral ℤ (T x)) ∧ ∀ q, ∑ v ∈ s, surplus L T q v ≤ f q

variable {H k ht}
variable {X Y : Type} [Finite X] [Finite Y]

lemma surplus_nonpos (q : (Cloud H k ht)) (v : Place K) (hv : ¬ v.IsInf)
    (L : Layout E X) {T : X → K} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    surplus L T q v ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le (sub_nonpos.mpr ?_)
  rw [← WithBot.coe_le_coe, (q v).property.rules.coe_real _ ((k v).emb_ne hn),
    ← Price.book_real, H.rules.coe_real _ hn]
  exact ((q v).property.fair.upper ..).trans
    (add_le_of_nonpos_right ((k v).integral_mass ht hv hi))

lemma enlarge (q : (Cloud H k ht)) {s u : Finset (Place K)} (hs : ∀ σ, Place.inf σ ∈ s) (e : s ⊆ u)
    (L : Layout E X) {T : X → K} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∑ v ∈ u, surplus L T q v ≤ ∑ v ∈ s, surplus L T q v := by
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg e fun v _ hv =>
    neg_nonneg.mpr (surplus_nonpos q v ?_ L hn hi)
  cases v with
  | inf => exact (hv (hs _)).elim
  | fin => simp [Place.IsInf]

lemma tested_pos {f : C((Cloud H k ht), ℝ)} (hf : 0 ≤ f) : tested H k ht f := by
  refine ⟨Finset.univ.image Place.inf, fun _ => by simp,
    Unit, inferInstance, Layout.subsingle E Unit, 1, one_ne_zero,
    fun _ => isIntegral_one, fun q => ?_⟩
  apply le_trans _ (hf q)
  change _ ≤ 0
  refine Finset.sum_nonpos fun v _ => ?_
  rw [surplus, show (k v).emb ∘ (1 : Unit → K) = 1 by ext; simp,
    ← Price.book_real, Book.real, Book.real, (q v).property.rules.times.one, H.rules.times.one,
    sub_self, mul_zero]

lemma surplus_prod (q : (Cloud H k ht)) (v : Place K) (L : Layout E X) (M : Layout E Y)
    {T : X → K} {U : Y → K} (hn : T ≠ 0) (hm : U ≠ 0) :
    surplus (L.prod M) (tmul T U) q v = surplus L T q v + surplus M U q v := by
  unfold surplus
  simp_rw [← Price.book_real]
  rw [show (k v).emb ∘ tmul T U = tmul ((k v).emb ∘ T) ((k v).emb ∘ U) by ext; simp,
    (q v).property.rules.real_tmul _ _ ((k v).emb_ne hn) ((k v).emb_ne hm),
    H.rules.real_tmul _ _ hn hm]
  ring

variable (H k ht) in
/-- Additive closure follows from tensor additivity. -/
def tests : AddSubmonoid C((Cloud H k ht), ℝ) :=
  ⟨⟨{f | tested H k ht f}, by
    rintro f g ⟨s, hs, X, _, L, T, hn, hi, hf⟩ ⟨u, hu, Y, _, M, U, hm, hj, hg⟩
    refine ⟨s ∪ u, fun _ => Finset.mem_union_left _ (hs _), X × Y, inferInstance, L.prod M,
      tmul T U, ?_, fun i => (hi i.1).mul (hj i.2), fun q => ?_⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hm
      exact fun e => mul_ne_zero hx hy (congrFun e (x, y))
    · simp_rw [surplus_prod q _ L M hn hm, Finset.sum_add_distrib]
      exact add_le_add ((enlarge q hs Finset.subset_union_left L hn hi).trans (hf q))
        ((enlarge q hu Finset.subset_union_right M hm hj).trans (hg q))⟩, tested_pos le_rfl⟩

lemma good (h : Anchor H) (hd : ∀ v : Place K, v.IsInf → DenseRange (k v).emb) :
    Mean.Good (action H k ht) (tests H k ht) where
  pos := tested_pos
  feasible := by
    rintro f ⟨s, hs, X, _, L, T, hn, hi, hf⟩
    obtain ⟨q, g⟩ := feasible (ht := ht) h hd L hn hi s hs
    exact ⟨q, g.trans (hf q)⟩
  stable := by
    rintro f ⟨s, hs, X, _, L, T, hn, hi, hf⟩ a
    refine ⟨s, hs, X, inferInstance, L.map (· + a), T, hn, hi, fun q => ?_⟩
    apply le_trans _ (hf ((action H k ht).τ a q))
    refine Finset.sum_le_sum fun v _ => le_of_eq ?_
    rw [surplus, surplus, Price.real, H.transl]
    rfl

lemma real_continuous (v : Place K) (L : Layout E X) (T) :
    Continuous (fun q : (Cloud H k ht) => (q v).val.real L T) :=
  continuous_real _ (continuous_subtype_val.comp (continuous_apply v))
    (fun q => (q v).property.rules) L T

lemma surplus_continuous (v : Place K) (L : Layout E X) (T) :
    Continuous (fun q : (Cloud H k ht) => surplus L T q v) :=
  continuous_const.mul ((real_continuous v L _).sub continuous_const)

variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]

/-- Expected price minus exact. -/
def gain (μ : Measure (Cloud H k ht)) (L : Layout E X) (T : X → K) (v : Place K) : ℝ :=
  (∫ q, (q v).val.real L ((k v).emb ∘ T) ∂μ) - H.real L T

lemma integrable_real (μ : Measure (Cloud H k ht)) [IsFiniteMeasure μ]
    (v : Place K) (L : Layout E X) (T) :
    Integrable (fun q => (q v).val.real L T) μ :=
  (real_continuous v L T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_surplus (μ : Measure (Cloud H k ht)) [IsProbabilityMeasure μ]
    (v : Place K) (L : Layout E X) (T : X → K) :
    ∫ q, surplus L T q v ∂μ = v.weight * gain μ L T v := by
  simp only [surplus]
  rw [integral_const_mul, integral_sub (integrable_real ..) (integrable_const _),
    integral_const, probReal_univ, one_smul, gain]

/-- Stationary cloud law with arithmetic inequality for integral tensors. -/
structure Climate (μ : Measure (Cloud H k ht)) : Prop where
  prob : IsProbabilityMeasure μ
  reg : μ.Regular
  stationary (e : E) : μ.map ((action H k ht).τ e) = μ
  integral {X : Type} [Finite X] (L : Layout E X) {T : X → K}
      (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
      (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s) :
    0 ≤ ∑ v ∈ s, v.weight * gain μ L T v

theorem exists_climate (h : Anchor H) (hd : ∀ v : Place K, v.IsInf → DenseRange (k v).emb) :
    ∃ μ : Measure (Cloud H k ht), Climate μ := by
  obtain ⟨μ, hp, hr, hs, htest⟩ := Mean.stationary (good (ht := ht) h hd)
  refine ⟨μ, hp, hr, hs, ?_⟩
  intro X _ L T hn hi s hs'
  simp_rw [← integral_surplus]
  rw [← integral_finsetSum s (fun v _ =>
    (surplus_continuous v L T).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _))]
  exact htest ⟨_, continuous_finsetSum s (fun v _ => surplus_continuous v L T)⟩
    ⟨s, hs', X, inferInstance, L, T, hn, hi, fun _ => le_rfl⟩

end Cloud

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Parity.Upper -/
/-!
# Thermal upper bound with potential diagonal rate deficit
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open MeasureTheory
open scoped Classical

namespace Parity

variable {I : Type} [Fintype I] {n : ℕ}

section
variable {E K : Type} [NormedAddCommGroup E] [Field K]
variable {p : Book E K} {C : Tariff K}

lemma delta_ne : (delta : (I → Bit) → K) ≠ 0 := by
  intro h; simpa [delta] using congrFun h 0

lemma one_real [Nonempty I] [DecidableEq E] (x : I → E) (h : Rules C p) :
    p.real (oneRow x) delta = p.rate (Finset.univ.image x) * Real.log 2 := by
  rw [← WithBot.coe_eq_coe, h.coe_real _ delta_ne]
  convert h.ghz_eq (Finset.univ_nonempty.image x) Bit using 1
  · rw [← h.vval_view]
    symm
    obtain ⟨i⟩ := ‹Nonempty I›
    refine h.vval_embed (fun b _ => b) (fun _ _ h => congrFun h i) ?_ ?_ ?_
    · simp [oneRow, ghzView]
      simp [eq_comm]
    · simp [delta]
    · intro g hg
      have h : ∀ a b, g a = g b := by simpa [delta] using hg
      exact ⟨g i, funext (h i)⟩
  · simp [Bit, Nat.card_eq_fintype_card, ZMod.card]

lemma raw_real (x : I → E) (h : Rules C p) :
    p.real (raw x n) sync =
      ∑ o : Cell I (n + 1), p.real ((oneRow x).map (· + loc x o)) delta := by
  rw [raw, sync_as]
  exact h.real_tpi _ (fun _ => delta_ne)

end

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v}
variable {t : ℝ} {ht : 0 < t}
variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]
variable {μ : Measure (Cloud H k ht)}

open Cloud

variable (h : Climate μ) (x : I → E) (v : Place K)

omit [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)] in
lemma probe_upper [Nonempty I] (q : Cloud H k ht) :
    (q v).val.real (test x n) ((k v).emb ∘ probe) ≤
      (q v).val.real (raw x n) sync - (Tariff.c (Coeff.tariff (k v) ht)) * (Nat.card (Cell I n) * Real.log 2) := by
  have hn : (sync : Grid I n → (k v).F) ≠ 0 := by
    intro e
    simpa [sync] using congrFun e 0
  rw [le_sub_iff_add_le, ← WithBot.coe_le_coe, WithBot.coe_add,
    (q v).property.rules.coe_real _ ((k v).emb_ne probe_ne),
    (q v).property.rules.coe_real _ hn]
  convert! (q v).property.fair.burst mask (mask_local x) mask_inj
      (T := sync) (U := (k v).emb ∘ probe) (fun s : Syndrome I n => by
        ext g
        simp only [Function.comp_apply, mask_sync]
        unfold probe sync
        split <;> simp) using 1
  simp [Syndrome, Bit, ZMod.card, Nat.card_eq_fintype_card, Real.log_pow]

include h

lemma shift_expect {X : Type} [Finite X] (L : Layout E X) (T) (e : E) :
    (∫ q, (q v).val.real (L.map (· + e)) T ∂μ) = ∫ q, (q v).val.real L T ∂μ := by
  conv_rhs => rw [← h.stationary e]
  rw [integral_map (Continuous.aemeasurable (ContinuousMap.continuous _))
    (real_continuous v L T).aestronglyMeasurable]
  rfl

/-- Expected quote of one binary GHZ. -/
def expected (μ : Measure (Cloud H k ht)) (x : I → E) (v : Place K) :=
  ∫ q, (q v).val.real (oneRow x) delta ∂μ

lemma raw_expect :
    (∫ q, (q v).val.real (raw x n) sync ∂μ) =
      Nat.card (Cell I (n + 1)) * expected μ x v := by
  have := h.prob
  simp_rw [fun q : Cloud H k ht => raw_real (n := n) x (q v).property.rules]
  rw [integral_finsetSum _ (fun _ _ => integrable_real ..)]
  simp [shift_expect h, Nat.card_eq_fintype_card, expected]

/-- Checks to origins ratio. -/
def ratio (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  Nat.card (Cell I n) / (Nat.card (Cell I (n + 1)) : ℝ)

lemma probe_gain [Nonempty I] [DecidableEq E] (ha : Anchor H) :
    gain μ (test x n) probe v / Nat.card (Cell I (n + 1)) ≤
      expected μ x v - (width (Finset.univ.image x) + (Tariff.c (Coeff.tariff (k v) ht)) * ratio I n) * Real.log 2 := by
  have := h.prob
  have hm : (0 : ℝ) < Nat.card (Cell I (n + 1)) := by exact_mod_cast Nat.card_pos
  have he := integral_mono (integrable_real μ v (test x n) ((k v).emb ∘ probe))
    ((integrable_real ..).sub (integrable_const _)) (probe_upper x v)
  rw [integral_sub' (integrable_real ..) (integrable_const _),
    integral_const, probReal_univ, one_smul, raw_expect h] at he
  rw [div_le_iff₀ hm, gain, ratio]
  refine (sub_le_sub he (exact_probe ha x n)).trans (le_of_eq ?_)
  field_simp
  ring

end Parity

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Cloud.Arithmetic -/
/-!
# Arithmetic on all tensors
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (logBot scaleBot)
open MeasureTheory Filter
open scoped Classical

namespace Cloud

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v}
variable {t : ℝ} {ht : 0 < t}
variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]
variable {μ : Measure (Cloud H k ht)}

variable {X : Type} [Finite X]

lemma Climate.arithmetic_int (h : Climate μ) (L : Layout E X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∃ s, 0 ≤ s ∧ HasSum (fun v : Place K => v.weight * gain μ L T v) s := by
  have := h.prob
  let D := Finset.univ.image (Place.inf (K := K))
  let f (A : Finset (Place K)) := ∑ v ∈ D ∪ A, v.weight * gain μ L T v
  have nn (A) : 0 ≤ f A :=
    h.integral L hn hi _ fun σ => Finset.mem_union_left _ (by simp [D])
  have g : Antitone f := by
    intro A B le
    unfold f
    rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset_union_right le)
      (fun v _ hv => neg_nonneg.mpr ?_)
    rw [← integral_surplus]
    have hv' : ¬v.IsInf := by
      cases v with
      | inf => exact (hv (by simp [D])).elim
      | fin => simp [Place.IsInf]
    exact integral_nonpos (fun q => surplus_nonpos q v hv' L hn hi)
  refine ⟨⨅ A, f A, le_ciInf nn, ?_⟩
  refine (tendsto_atTop_ciInf g ⟨0, Set.forall_mem_range.mpr nn⟩).congr' ?_
  filter_upwards [eventually_ge_atTop D] with A hA
  exact Finset.sum_congr (Finset.union_eq_right.mpr hA) (fun _ _ => rfl)

lemma Climate.gain_smul (h : Climate μ) (L : Layout E X) {T : X → K}
    (hn : T ≠ 0) {a : K} (ha : a ≠ 0) (v : Place K) :
    gain μ L (a • T) v = gain μ L T v + t * Real.log (v.abv a) := by
  have := h.prob
  have eh : H.real L (a • T) = H.real L T := by
    unfold Price.real
    rw [H.val_smul, Tariff.cold_scalar ha, zero_add]
  have scalar : ((k v).tariff ht).scalar ((k v).emb a) = ↑(t * Real.log (v.abv a)) := by
    change scaleBot t (logBot ‖(k v).emb a‖) = _
    rw [(k v).isom, logBot, ite_eq_right (v.abv.pos ha).ne']
    rfl
  have eq (q : Cloud H k ht) :
      (q v).val.real L ((k v).emb ∘ (a • T)) =
        t * Real.log (v.abv a) + (q v).val.real L ((k v).emb ∘ T) := by
    have r := (q v).property.rules
    apply WithBot.coe_injective
    rw [WithBot.coe_add, r.coe_real _ ((k v).emb_ne (smul_ne_zero ha hn)),
      r.coe_real _ ((k v).emb_ne hn),
      show (k v).emb ∘ (a • T) = (k v).emb a • ((k v).emb ∘ T) by ext; simp,
      r.val_smul, scalar]
  unfold gain
  simp_rw [eh, eq]
  rw [integral_add (integrable_const _) (integrable_real ..), integral_const, probReal_univ,
    one_smul]
  ring

open scoped NumberField

theorem Climate.arithmetic (h : Climate μ) (L : Layout E X) {T : X → K} (hn : T ≠ 0) :
    ∃ s, 0 ≤ s ∧ HasSum (fun v : Place K => v.weight * gain μ L T v) s := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) T
  let a := algebraMap (𝓞 K) K d.val
  have ha : a ≠ 0 := fun g => nonZeroDivisors.ne_zero d.property (Subtype.ext g)
  have hi (x) : IsIntegral ℤ ((a • T) x) := by
    obtain ⟨z, hz⟩ := hd x
    rw [Algebra.smul_def] at hz
    rw [Pi.smul_apply, smul_eq_mul, ← hz]
    exact z.property
  obtain ⟨s, h0, g⟩ := h.arithmetic_int L (smul_ne_zero ha hn) hi
  let f (v : Place K) := v.weight * Real.log (v.abv a)
  have hf : Function.HasFiniteSupport f :=
    (Place.hasFiniteMulSupport ha).subset (fun v hv (e : v.abv a = 1) => hv (by simp [f, e]))
  refine ⟨s, h0, g.congr' ?_⟩
  filter_upwards [eventually_ge_atTop hf.toFinset] with A hA
  have pf := Place.product_formula a
  change ∑ᶠ v, f v = 0 at pf
  rw [finsum_eq_sum_of_support_subset (f := f) (s := A)
    (fun _ hv => hA (hf.mem_toFinset.mpr hv))] at pf
  dsimp only [f] at pf
  simp only [h.gain_smul L hn ha, mul_add, mul_left_comm _ t,
    Finset.sum_add_distrib, ← Finset.mul_sum, pf, mul_zero, add_zero]

end Cloud

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Cloud.Close -/
/-!
# Closing with correct marginal rates
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Arith
open MeasureTheory Topology
open scoped Classical

namespace Cloud

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v}
variable {t : ℝ} {ht : 0 < t}
variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]
variable {μ : Measure (Cloud H k ht)}

/-- Exact GHZ rates on support. -/
def Correct (μ : Measure (Cloud H k ht)) : Prop :=
  ∀ q ∈ μ.support, ∀ v (s : Finset E), s.Nonempty →
    (q v).val.rate s = width s + ((k v).tariff ht).c

namespace Correct

variable (h : Correct μ)

include h

section
omit [BorelSpace (Cloud H k ht)]

lemma direct (q) (hq : q ∈ μ.support) (v) :
    Direct ((k v).tariff ht) (q v).val :=
  ⟨fun hs hL hT => by
    have p := (q v).property
    rw [← h q hq v _ hs]
    exact (p.rules.split hs (p.fold hs).crude).direct hL hT⟩

/-- Upgrade candidate to price there. -/
def price (v : Place K) (q : μ.support) :=
  (q.val v).property.rules.price (h.direct q.val q.2 v)

lemma continuous (v : Place K) : Continuous (h.price v) :=
  Price.continuous_of_book _ (continuous_subtype_val.comp
    ((continuous_apply v).comp continuous_subtype_val))

lemma compatible (v : Place K) (q : μ.support) :
    Compatible H (k v) ht (h.price v q) where
  continuous L := ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_expBot.comp
    ((h.price v q).continuous_tensor ((k v).continuous_scalar ht) L)
  upper L T := by
    rw [← Tariff.mass]
    exact (q.val v).property.fair.upper L T
  inherit_cost ha _ _ N T := by
    rw [← mv_kron_one, ← Tariff.feeOp]
    exact (q.val v).property.fair.stable ha N T

end

lemma station (m : Climate μ) (e : E) (v : Place K) :
    ((onSupport μ).map (h.price v)).map (fun p => p.shift e) = (onSupport μ).map (h.price v) := by
  have := m.reg
  let τ := (action H k ht).τ e
  have hs : μ.support ⊆ τ ⁻¹' μ.support := by
    refine Measure.support_subset_of_isClosed
      (Measure.isClosed_support.preimage τ.continuous) ?_
    have g : μ.support ∈ ae (μ.map τ) := by
      rw [show μ.map τ = μ from m.stationary e]
      exact support_ae _
    exact mem_ae_of_mem_ae_map τ.continuous.measurable.aemeasurable g
  let g (q : μ.support) : μ.support := ⟨τ q, hs q.2⟩
  have cg : Continuous g := (τ.continuous.comp continuous_subtype_val).subtype_mk _
  have mapg : (onSupport μ).map g = onSupport μ := by
    have closed := Measure.isClosed_support (μ := μ)
    apply closed.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    rw [Measure.map_map continuous_subtype_val.measurable cg.measurable,
      show Subtype.val ∘ g = τ ∘ Subtype.val from rfl,
      ← Measure.map_map τ.continuous.measurable continuous_subtype_val.measurable, map_onSupport]
    exact m.stationary e
  rw [Measure.map_map (Price.continuous_shift _ e).measurable (h.continuous v).measurable]
  change (onSupport μ).map (h.price v ∘ g) = _
  rw [← Measure.map_map (h.continuous v).measurable cg.measurable, mapg]

theorem thermal (m : Climate μ) : Nonempty (Thermal H k ht) := by
  have := m.prob
  have := m.reg
  have := isCompact_iff_compactSpace.mp (Measure.isClosed_support (μ := μ)).isCompact
  let ν v := (onSupport μ).map (h.price v)
  have hp (v) : IsProbabilityMeasure (ν v) :=
    (Measure.isProbabilityMeasure_map_iff (h.continuous v).measurable.aemeasurable).2 inferInstance
  refine ⟨{
    μ := ν
    prob := hp
    radon := ?_
    compatible := ?_
    stationary := fun v e => ⟨fun p => p.shift e, Price.continuous_shift ..,
      h.station m e v, fun _ _ _ _ _ => rfl⟩
    integrable := fun v _ _ L T => (Price.continuous_real _ L T).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    arithmetic := ?_ }⟩
  · intro v
    have ir : (ν v).InnerRegular := .map_of_continuous (h.continuous v)
    infer_instance
  · intro v P hP
    have hc := (isCompact_range (h.continuous v)).isClosed
    have full : Set.range (h.price v) ∈ ae (ν v) := by
      apply (mem_ae_map_iff (h.continuous v).measurable.aemeasurable hc.measurableSet).mpr
      simp
    obtain ⟨q, rfl⟩ := Measure.support_subset_of_isClosed hc full hP
    exact h.compatible v q
  · intro X _ L T hn
    have eq (v : Place K) (U) :
        ∫ p, p.real L U ∂(ν v) = ∫ q, (q v).val.real L U ∂μ := by
      calc
        _ = ∫ q, (h.price v q).real L U ∂(onSupport μ) :=
          integral_map (h.continuous v).measurable.aemeasurable
            (Price.continuous_real _ L U).aestronglyMeasurable
        _ = ∫ q, (q v).val.real L U ∂((onSupport μ).map Subtype.val) :=
          (integral_map continuous_subtype_val.measurable.aemeasurable
            (real_continuous v L U).aestronglyMeasurable).symm
        _ = _ := by rw [map_onSupport]
    simp_rw [eq]
    exact m.arithmetic L hn

end Correct

end Cloud

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
