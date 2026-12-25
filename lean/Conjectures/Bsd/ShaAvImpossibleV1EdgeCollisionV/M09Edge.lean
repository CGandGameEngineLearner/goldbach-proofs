import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M08Edge

/-!
ShaAV EdgeCollisionV port part 9/20 (9 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.PatchLaw ===
/-!
# Stone model for scores

A maximal flat in flag geometry uses a distributive patch D of the
rank lattice L. Its length valuation gives a finite measure on a
compactum of truth assignments (filters), compatible (mod null) with
lattice expressions in D.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Stone

/-- Filters in L; allowing improper. -/
def World (L : Type*) [RankLat L] :=
  {f : L → Bool // f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)}

variable {L : Type*} [RankLat L]

instance : TopologicalSpace (World L) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : CompactSpace (World L) := by
  refine (isCompact_iff_compactSpace (s := {f : L → Bool | f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)})).mp ?_
  apply IsClosed.isCompact
  change IsClosed ({f : L → Bool | f ⊤ = true} ∩ {f | ∀ x y, f (x ⊓ y) = (f x && f y)})
  apply IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
  change IsClosed {f : L → Bool | ∀ x y, f (x ⊓ y) = (f x && f y)}
  simp only [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (continuous_apply _) ?_
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
    (((continuous_apply x) : Continuous (fun f : L → Bool => f x)).prodMk (continuous_apply y))

instance : T2Space (World L) := inferInstanceAs (T2Space (Subtype _))

instance : MeasurableSpace (World L) := borel _
instance : BorelSpace (World L) := ⟨rfl⟩

def holds (x : L) : Set (World L) := {f | f.1 x = true}

lemma clopen (x : L) : IsClopen (holds x) :=
  (isClopen_discrete (s := {true})).preimage
    ((continuous_apply x).comp continuous_subtype_val)

lemma meas (x : L) : MeasurableSet (holds x) := (clopen x).1.measurableSet

lemma holds_top : holds (⊤ : L) = univ :=
  eq_univ_of_forall fun f => f.2.1

lemma holds_inf (x y : L) : holds (x ⊓ y) = holds x ∩ holds y := by
  ext f
  simp [holds, f.2.2]

lemma mono_holds : Monotone (holds (L := L)) := fun x y h =>
  calc
    holds x = holds x ∩ holds y := by rw [← holds_inf, inf_eq_left.mpr h]
    _ ⊆ holds y := inter_subset_right

variable {D : Set L}

lemma split (d : Patch D) {a b x : L} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) :
    gap (a ⊓ x) b + gap a (b ⊔ x) = gap a b := by
  rw [gap_eq, gap_eq, gap_eq, d.distrib ha hb hx]
  have e := len_val (a ⊓ b) (a ⊓ x)
  rw [inf_comm (a ⊓ b), ← inf_assoc, inf_eq_left.mpr inf_le_left] at e
  linarith

/-- On any list of coordinates we can realize their masses. Recursively
branch in each cell (a required true, b required false). -/
lemma finite_law (d : Patch D) (s : Finset D) {a b : L} (ha : a ∈ D) (hb : b ∈ D) :
    ∃ μ : FiniteMeasure (World L), ∀ u : D, (u ∈ s ∨ a ≤ u.val ∨ u.val ≤ b) →
      μ.toMeasure.real (holds u.val) = gap (u.val ⊓ a) b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    let f : World L := ⟨fun x => decide (a ≤ x), by simp, by simp⟩
    refine ⟨⟨ENNReal.ofReal (gap a b) • Measure.dirac f, ⟨by simp⟩⟩, fun u hu => ?_⟩
    change (ENNReal.ofReal (gap a b) • Measure.dirac f).real _ = _
    by_cases h : a ≤ u.val
    · have k : f ∈ holds u.val := decide_eq_true h
      simp [Measure.real, k, gap_nonneg, inf_eq_right.mpr h]
    · have k : f ∉ holds u.val := fun q => h (of_decide_eq_true q)
      have g : u.val ≤ b := by simpa [h] using hu
      simp [Measure.real, k, gap_of_le (inf_le_left.trans g)]
  | @insert x s _ ih =>
    obtain ⟨μ, hμ⟩ := ih (d.inf_mem ha x.property) hb
    obtain ⟨ν, hν⟩ := ih ha (d.sup_mem hb x.property)
    refine ⟨μ + ν, fun u hu => ?_⟩
    rw [Finset.mem_insert] at hu
    change (μ.toMeasure + ν.toMeasure).real _ = _
    rw [measureReal_add_apply, hμ, hν, ← inf_assoc,
      split d (d.inf_mem u.property ha) hb x.property]
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inr le_sup_right)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h.trans le_sup_left))
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inl inf_le_right)
      · exact .inl h
      · exact .inr (.inl (inf_le_left.trans h))
      · exact .inr (.inr h)

lemma continuous_mass (x : L) :
    Continuous (fun μ : FiniteMeasure (World L) => μ.toMeasure.real (holds x)) := by
  let f : C(World L, ℝ) := ⟨(holds x).indicator (fun _ => 1),
    (clopen x).continuous_indicator continuous_const⟩
  apply (FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)).congr
  intro μ
  change (∫ w, (holds x).indicator (fun _ => (1 : ℝ)) w ∂μ.toMeasure) = _
  simp [integral_indicator (meas x)]

/-- Stone model for any patch, via compactness. -/
lemma law (d : Patch D) :
    ∃ μ : FiniteMeasure (World L), ∀ x ∈ D, μ.toMeasure.real (holds x) = len x := by
  have kc := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace (World L)
    ⟨total L, total_nonneg L⟩
  refine (kc.inter_iInter_nonempty
    (fun x : D => {μ | μ.toMeasure.real (holds x.1) = len x.1})
    (fun x => isClosed_eq (continuous_mass x.val) continuous_const) ?_).elim
    fun μ hm => ⟨μ, fun x hx => mem_iInter.mp hm.2 ⟨x, hx⟩⟩
  intro s
  obtain ⟨μ, h⟩ := finite_law d s d.top_mem d.bot_mem
  simp only [inf_top_eq, gap_eq, inf_bot_eq, len_bot, sub_zero] at h
  refine ⟨μ, ?_, mem_iInter₂.mpr fun x hx => h x (.inl hx)⟩
  apply Subtype.ext
  change μ.toMeasure.real univ = total L
  rw [← holds_top]
  exact h ⟨_, d.top_mem⟩ (.inr (.inl le_rfl))

/-- A representing measure on the compactum (at scale c). -/
structure Model (D : Set L) (μ : Measure (World L)) (c : ℝ) : Prop extends Patch D where
  nonneg : 0 ≤ c
  finite : IsFiniteMeasure μ
  seen {x} : x ∈ D → μ.real (holds x) = c * len x

lemma model (d : Patch D) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, Model D μ c := by
  obtain ⟨μ, h⟩ := law d
  exact ⟨c.toNNReal • μ.toMeasure, d, hc, by infer_instance,
    fun hx => by simp [measureReal_nnreal_smul_apply, h _ hx, hc]⟩

variable {μ : Measure (World L)} {c : ℝ} (h : Model D μ c)
include h

lemma Model.ae_bot : ∀ᵐ w ∂μ, w ∉ holds ⊥ := by
  have := h.finite
  have g := h.seen h.bot_mem
  simp [ae_iff] at g ⊢
  simpa using congrArg ENNReal.ofReal g

lemma Model.ae_sup {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    holds (x ⊔ y) =ᵐ[μ] (holds x ∪ holds y : Set _) := by
  have := h.finite
  exact (ae_eq_of_subset_of_measure_ge
    (union_subset (mono_holds le_sup_left) (mono_holds le_sup_right))
    (by
      rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := μ) (s := _ ∪ _)]
      apply ENNReal.ofReal_le_ofReal
      have k := measureReal_union_add_inter (μ := μ) (s := holds x) (meas y)
      rw [← holds_inf, h.seen (h.inf_mem hx hy), h.seen hx, h.seen hy] at k
      rw [← mul_add, ← len_val] at k
      rw [h.seen (h.sup_mem hx hy)]
      linarith)
    ((meas x).union (meas y)).nullMeasurableSet (measure_ne_top μ _)).symm

end OAI.NumberTheory.HeckeWeil.AR.Stone
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.PatchLaw ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Basic ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR
universe u

/-- Witness to existence of a geometry of flags on L. -/
structure HasFlags (L : Type u) [RankLat L] where
  X : Type u
  [cone : BTCone X]
  cut : X → ℝ → L
  ind : L → X
  reads : ReadsCuts cut ind

class FlagTheory : Prop extends CutAPI.{u}, DisplAPI.{u}, ScoreAPI.{u} where
  has (L : Type u) [RankLat L] : Nonempty (HasFlags L)

/-- Type-indexed synonym (delays universe instantiation). Usually it suffices to
assume `[FlagTheory.{u}]` in downstream proofs. -/
class FTh (X : Type u) : Prop where
  theory : FlagTheory.{u}

instance (X : Type u) [FlagTheory.{u}] : FTh X := ⟨inferInstance⟩

variable (L : Type u) [RankLat L] [FTh L]

theorem hasFlags_nonempty : Nonempty (HasFlags L) :=
  (FTh.theory L).has L

/-- The cone of flags on L. `Obj (F L)` is definitionally L. -/
def F : Type u := (hasFlags_nonempty L).some.X

instance : Flags (F L) := by
  letI : BTCone (hasFlags_nonempty L).some.X := (hasFlags_nonempty L).some.cone
  exact (hasFlags_nonempty L).some.reads.toFlags

lemma obj_F : Obj (F L) = L := rfl

lemma rate_F : rate (F L) = total L := by
  let := FTh.theory L
  exact (total_obj (X := F L)).symm

variable {L}

/-- Shorthand `ind (X := F L)`. -/
abbrev indic (U : L) : F L := ind U

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Basic ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Displ ===
/-!
# Discharge displacement law interface

Proof of `DisplAPI`.
The call properties, including tail decay as shown in `Escape`, give a `PricePair`
and thus a law, unique by strikes. Second moment conclusions by the area results
of `Strike` and `Escape`; the other formulas follow from call calculations
(e.g., for meet/join, the two gap formulas give strike transforms of min/max).
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped unitInterval

variable {X : Type*} [WBT X]

lemma call_convex (x y : X) : ConvexOn ℝ univ (call x y) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb he
  have h := call_chord_le x x y y ⟨b, hb, by linarith⟩ s t
  rw [chord_same, chord_same] at h
  rw [show a = 1 - b by linarith]
  exact h

lemma pricePair (x y : X) :
    PricePair (call x y) (call y x) (rate X) (len y - len x) where
  rate := rate_nonneg
  call_nonneg := call_nonneg x y
  put_nonneg := call_nonneg y x
  anti_call := antitone_call ..
  anti_put := antitone_call ..
  parity := call_sub_rev x y
  cont := call_cont ..
  convex := call_convex ..
  call_tail := tendsto_call_tail ..
  put_tail := tendsto_call_tail ..

lemma displ_eq_law (x y : X) : displ x y = PricePair.law (call x y) (rate X) := by
  have h := pricePair x y
  obtain ⟨_, hi, hs⟩ : IsFiniteMeasure (displ x y) ∧
      Integrable (fun t => t) (displ x y) ∧ ∀ s, call x y s = strike (displ x y) s :=
    Classical.epsilon_spec (p := fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call x y s = strike μ s)
      ⟨_, inferInstance, h.int, fun s => (h.call s).symm⟩
  exact Strike.ext hi h.int fun s => by rw [h.call, hs]

namespace Displ

variable (x y : X)

lemma finite : IsFiniteMeasure (displ x y) := by rw [displ_eq_law]; infer_instance

local instance _displ_finite (x y : X) : IsFiniteMeasure (displ x y) := finite x y

lemma mass : (displ x y).real univ = rate X := by
  rw [displ_eq_law]; exact (pricePair x y).mass

lemma int : Integrable (fun t => t) (displ x y) := by
  rw [displ_eq_law]; exact (pricePair x y).int

lemma strike_call (s : ℝ) : strike (displ x y) s = call x y s := by
  rw [displ_eq_law]; exact (pricePair x y).call s

lemma put (s : ℝ) : strike (Strike.rev (displ x y)) s = call y x s := by
  rw [displ_eq_law]; exact (pricePair x y).put s

lemma both : Strike.both (displ x y) = fun s => 2 * (call x y s + call y x s) := by
  ext
  rw [Strike.both, strike_call, put]

lemma sq : Integrable (fun t => t ^ 2) (displ x y) := by
  rw [Strike.sq_integrable_iff (int x y), both]
  exact ((integrableCall x y 0).integrable.add (integrableCall y x 0)).const_mul _

lemma unique {ν : Measure ℝ} [IsFiniteMeasure ν] (hi : Integrable (fun t => t) ν)
    (hc : ∀ s, call x y s = strike ν s) :
    displ x y = ν := Strike.ext (int x y) hi fun s => by rw [strike_call, hc]

lemma of_map {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hi : Integrable f μ)
    (hc : ∀ s, call x y s = ∫ t, max (f t - s) 0 ∂μ) :
    displ x y = μ.map f :=
  unique x y (Strike.int_map hi) fun s => by
    rw [hc, strike, integral_map hi.aemeasurable (by fun_prop)]

lemma self : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0 := by
  have : IsFiniteMeasure (ENNReal.ofReal (rate X) • Measure.dirac (0 : ℝ)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply unique
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · intro s
    rw [call_self, strike, integral_smul_measure, integral_dirac, zero_sub,
      ENNReal.toReal_ofReal rate_nonneg, smul_eq_mul]

lemma shift_right (r : ℝ) : displ x (shift y r) = (displ x y).map (· + r) := by
  apply of_map
  · exact (int x y).add (integrable_const _)
  · intro s
    rw [call_shift_right, ← strike_call, strike]
    congr 1
    ext t
    rw [show t - (s - r) = t + r - s by ring]

lemma scale {x' y' : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, call x' y' (r * s) = r * call x y s)
    (h₀ : r = 0 → y' = x') :
    displ x' y' = (displ x y).map (r * ·) := by
  apply of_map
  · exact (int x y).const_mul _
  · intro t
    rcases hr.eq_or_lt with rfl | hp
    · rw [h₀ rfl, call_self]
      simp only [zero_mul, zero_sub, integral_const, mass, smul_eq_mul]
    rw [← mul_div_cancel₀ t hp.ne', h, ← strike_call, strike, ← integral_const_mul]
    congr 1
    ext s
    rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_sub]

lemma max_map (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s) := by
  apply of_map
  · exact (integrable_const s).sup (int x y)
  · intro t
    have e : call x (y ⊔ shift x s) t =
        call x y (max s t) + rate X * (max s t - t) := by
      have he : shift x s ⊔ shift x t = shift x (max s t) :=
        ((monotone_shift x).map_sup s t).symm
      rw [call, gap_eq_sup, sup_assoc, he, call, gap_eq_sup, len_shift x t, len_shift x (max s t)]
      ring
    rw [e, ← strike_call, strike, ← mass x y, ← smul_eq_mul, ← integral_const,
      ← integral_add (Strike.payoff (int ..) _) (integrable_const _)]
    congr 1
    ext
    grind

lemma min_map (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s) := by
  apply of_map
  · exact (integrable_const s).inf (int x y)
  · intro t
    have e : call x (y ⊓ shift x s) t = call x y (min s t) - call x y s := by
      have he : shift x s ⊓ shift x t = shift x (min s t) :=
        ((monotone_shift x).map_inf s t).symm
      rw [call, gap_eq, inf_assoc, he, call, gap_eq, call, gap_eq]
      ring
    rw [e, ← strike_call, ← strike_call, Strike.strike_sub (int ..)]
    congr 1
    ext
    unfold Strike.spread
    grind

lemma theory : LawTheory X where
  displ_finite := finite
  displ_mass := mass
  displ_int := int
  displ_sq := sq
  displ_call := strike_call
  displ_mean x y := by rw [displ_eq_law]; exact (pricePair x y).mean
  displ_abs x y := by
    rw [Strike.abs_moment (int ..), put, strike_call, call_zero, call_zero, d1, add_comm]
  displ_area x y := by
    rw [Strike.sq_integral (sq ..), both, integral_const_mul, area]
  integrableOn_call := integrableCall
  area_le := area_bound
  area_eq_iff := area_exact_iff
  displ_self := self
  displ_rev x y := (unique y x (Strike.rev_int (int ..)) (fun s => (put ..).symm)).symm
  displ_shift_right := shift_right
  displ_chord x y t := scale x y t.2.1 (call_chord x y t) fun h => by
    rw [show t = 0 from Subtype.ext h]; simp
  displ_le h := (Strike.ae_le_iff (int ..) _).mp ((strike_call ..).trans (gap_of_le h))
  displ_inf := min_map
  displ_sup := max_map

end Displ

lemma displAPI : DisplAPI where
  laws _ _ := Displ.theory

lemma displ_scale_dil {C : Type*} [WBTCone C] (x y : C) {s : ℝ} (hs : 0 ≤ s) :
    displ (dil s x) (dil s y) = (displ x y).map (s * ·) :=
  Displ.scale x y hs (call_dil x y hs) fun h => by simp [h]

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Displ ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Tiles ===
/-!
# The primitive coupling

This interface is just the event laws, before moments and Boolean calculus.

To construct the coupling, take in the Stone model (`PatchLaw`)
the highest level observed in each coordinate, and push forward.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X]

/-- Representation of a closed patch with compatible levels on the supported flags. -/
structure Tiles (D : Set (Obj X)) (μ : Measure (X → ℝ)) (c : ℝ) : Prop extends Panel D where
  finite : IsFiniteMeasure μ
  nonneg : 0 ≤ c
  mass {U} : U ∈ D → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ supported D → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : U ∈ D → V ∈ D → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : U ∈ D → V ∈ D → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)

namespace Stone

def high (w : World (Obj X)) (x : X) : EReal :=
  ⨆ t : ℝ, ⨆ (_ : w ∈ holds (cut x t)), (t : EReal)

def score (w : World (Obj X)) (x : X) : ℝ := (high w x).toReal

lemma measurable_high (x : X) : Measurable (fun w => high w x) := by
  apply measurable_of_Ioi
  intro t
  refine IsOpen.measurableSet ?_
  simp only [preimage, mem_Ioi, high, lt_iSup_iff, exists_prop, Set.ofPred_exists]
  exact isOpen_iUnion fun _ => (clopen _).2.inter isOpen_const

lemma measurable_score : Measurable (score (X := X)) :=
  Measurable.of_eval fun x => (measurable_high x).ereal_toReal

lemma le_high {x : X} {t} {w} (hw : w ∈ holds (cut x t)) : (t : EReal) ≤ high w x :=
  le_iSup₂_of_le t hw le_rfl

lemma of_lt_high {x : X} {t : ℝ} {w} (hw : (t : EReal) < high w x) :
    w ∈ holds (cut x t) := by
  simp only [high, lt_iSup_iff] at hw
  obtain ⟨s, h, hs⟩ := hw
  exact mono_holds ((isFil_cut x).anti (EReal.coe_lt_coe_iff.mp hs).le) h

variable {D : Set (Obj X)} {ν : Measure (World (Obj X))} {c : ℝ} (h : Model D ν c) {x : X}
include h

lemma Model.tail (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | (t : EReal) ≤ high w x} := by
  have := h.finite
  refine ae_eq_of_subset_of_measure_ge (fun _ => le_high) ?_
    (meas _).nullMeasurableSet (measure_ne_top ν _)
  rw [← ofReal_measureReal, ← ofReal_measureReal (s := holds _), h.seen (hx t)]
  apply ENNReal.ofReal_le_ofReal
  apply ge_of_tendsto ((continuous_len.tendsto _).comp
    ((isFil_cut x).left t |>.mono Iio_subset_Iic_self) |>.const_mul c)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, ← h.seen (hx s)]
  exact measureReal_mono fun w hw => of_lt_high ((EReal.coe_lt_coe_iff.mpr hs).trans_le hw)

variable [CutTheory X]

lemma Model.ae_lt_top (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊤ := by
  have := h.finite
  rw [ae_iff, ← ofReal_measureReal, ENNReal.ofReal_eq_zero]
  rw [← mul_zero c, ← len_bot (L := Obj X)]
  apply ge_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_top x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  refine measureReal_mono ?_
  intro w hw
  exact of_lt_high (by rw [not_not.mp hw]; exact EReal.coe_lt_top _)

lemma Model.ae_gt_bot (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊥ := by
  have := h.finite
  suffices ({w | high w x ≠ ⊥} : Set _) =ᵐ[ν] univ from this.symm.mono
    fun w hw => (hw.mp trivial)
  refine ae_eq_of_subset_of_measure_ge (subset_univ _) ?_
    (measurable_high x (measurableSet_singleton _).compl |>.nullMeasurableSet)
    (measure_ne_top ν _)
  rw [← holds_top, ← ofReal_measureReal, ← ofReal_measureReal (s := {w | high w x ≠ ⊥}),
    h.seen h.top_mem]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_bot x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  exact measureReal_mono fun w hw => ((EReal.bot_lt_coe _).trans_le (le_high hw)).ne'

lemma Model.iff_score (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | t ≤ score w x} := by
  refine (h.tail hx t).trans ?_
  filter_upwards [h.ae_gt_bot hx, h.ae_lt_top hx] with w bw tw

  rw [score, ← EReal.coe_le_coe_iff, EReal.coe_toReal tw bw]

omit [CutTheory X] in
lemma Model.preimage_seen (U : Obj X) : score ⁻¹' AR.seen U =ᵐ[ν] holds U := by
  classical
  filter_upwards [h.ae_bot] with w bw
  let t : ℝ := if _ : w ∈ holds U then 1 else 0
  have e : high w (ind U) = (t : EReal) := by
    apply le_antisymm
    · refine iSup₂_le fun s hs => EReal.coe_le_coe_iff.mpr ?_
      rw [cut_ind] at hs
      split_ifs at hs with h0 h1
      · exact h0.trans (by unfold t; split <;> norm_num)
      · simpa [t, hs] using h1
      · exact False.elim (bw hs)
    · apply le_high
      rw [cut_ind]
      unfold t
      split <;> norm_num [*, holds_top]
  change (score w (ind U) = 1) ↔ (w ∈ holds U)
  simp [score, e, t]

omit h [CutTheory X] in
lemma lift {A B : Set (X → ℝ)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (g : score ⁻¹' A =ᵐ[ν] score ⁻¹' B) : A =ᵐ[ν.map score] B := by
  exact (ae_map_iff measurable_score.aemeasurable (ha.iff hb)).mpr g
    

lemma Model.tiles (d : Panel D) : Tiles D (ν.map score) c where
  toPanel := d
  finite := by have := h.finite; infer_instance
  nonneg := h.nonneg
  mass hu := by
    rw [map_measureReal_apply measurable_score (measurableSet_seen _),
      measureReal_congr (h.preimage_seen _), h.seen hu]
  seen_cut hx t := lift (measurableSet_seen _)
    (measurableSet_le measurable_const (measurable_pi_apply _))
    ((h.preimage_seen _).trans (h.iff_score hx t))
  seen_bot := lift (measurableSet_seen _) .empty <|
    (h.preimage_seen _).trans (h.ae_bot.mono fun _ h => by simp [h])
  seen_top := lift (measurableSet_seen _) .univ <| (h.preimage_seen _).trans (by simp [holds_top])
  seen_inf _ _ :=
    lift (measurableSet_seen _) ((measurableSet_seen _).inter (measurableSet_seen _)) <|
    (h.preimage_seen _).trans (by
      rw [holds_inf, preimage_inter]
      exact ((h.preimage_seen _).inter (h.preimage_seen _)).symm)
  seen_sup hu hv :=
    lift (measurableSet_seen _) ((measurableSet_seen _).union (measurableSet_seen _)) <|
    (h.preimage_seen _).trans <| (h.ae_sup hu hv).trans (by
      rw [preimage_union]
      exact ((h.preimage_seen _).union (h.preimage_seen _)).symm)

end Stone

lemma Panel.tiles [CutTheory X] {D : Set (Obj X)} (d : Panel D) {c : ℝ} (hc : 0 ≤ c) :
    ∃ μ, Tiles D μ c := by
  obtain ⟨ν, h⟩ := Stone.model d.toPatch hc
  exact ⟨_, h.tiles d⟩

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Tiles ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.CutAdd ===
/-!
# Upper cuts of a cone sum

On a maximal flat we can test inequalities between cuts in a classical
probability space (or here, a finite measure space). We use this to compute
the thresholds of a two-flag sum.
-/

section
noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] {S : Set X}

/-- The (distributive) complete sublattice corresponding to a maximal flat. -/
def MaxFlat.lattice [CutTheory X] (h : MaxFlat S) : CompleteSublattice (Obj X) :=
  SubLat.ofClosed {U | ind U ∈ S} h.patch.bot_mem h.patch.top_mem
    (fun {_ _} => h.patch.sup_mem) (fun {_ _} => h.patch.inf_mem) (h.closed.preimage continuous_ind)

lemma MaxFlat.mem_lattice [CutTheory X] (h : MaxFlat S) {U : Obj X} :
    U ∈ h.lattice ↔ ind U ∈ S := Iff.rfl

namespace ScoreLaw

variable {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw S μ c)
include h

lemma seen_mono {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (le : U ≤ V) :
    seen U ≤ᵐ[μ] seen V := by
  have e := h.seen_inf hu hv
  rw [inf_eq_left.mpr le] at e
  exact e.mono fun _ hω hw => (hω.mp hw).2

lemma seen_le_iff [CutTheory X] (hs : MaxFlat S)
    {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (hc : c ≠ 0 := by exact one_ne_zero) :
    seen U ≤ᵐ[μ] seen V ↔ U ≤ V := by
  refine ⟨fun le => ?_, h.seen_mono hu hv⟩
  apply inf_eq_left.mp
  apply eq_of_len_eq inf_le_left
  apply mul_left_cancel₀ hc
  rw [← h.measure_seen (hs.patch.inf_mem hu hv), ← h.measure_seen hu]
  apply measureReal_congr
  refine (h.seen_inf hu hv).trans ?_
  filter_upwards [le] with ω hω
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, hω hw⟩⟩

end ScoreLaw

end OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma inf_le_cut_cadd (x y : X) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  have hu := hs.cut_mem hx a
  have hv := hs.cut_mem hy b
  apply (h.seen_le_iff hs (hs.patch.inf_mem hu hv) (hs.cut_mem hz _)).mp
  filter_upwards [h.seen_inf hu hv, h.seen_cut hx a, h.seen_cut hy b, h.seen_cut hz _, h.ae_cadd hx hy]
    with ω h1 h2 h3 h4 e hw
  have h1' := h1.mp hw
  exact h4.mpr ((add_le_add (h2.mp h1'.1) (h3.mp h1'.2)).trans_eq e.symm)

lemma cut_cadd_le (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  let U a := cut x a ⊓ cut y (s - a)
  let V := ⨆ a, U a
  have hu a : ind (U a) ∈ S := hs.patch.inf_mem (hs.cut_mem hx a) (hs.cut_mem hy _)
  have hv : ind V ∈ S := SubLat.iSup_mem hs.lattice (f := U) hu
  have hr : ∀ᵐ ω ∂μ, ∀ a : ℚ, (a : ℝ) ≤ ω x → s - a ≤ ω y → ω ∈ seen V := by
    rw [ae_all_iff]
    intro a
    have repr := (h.seen_inf (hs.cut_mem hx (a : ℝ)) (hs.cut_mem hy (s - a))).trans
      ((h.seen_cut hx _).inter (h.seen_cut hy _))
    filter_upwards [repr, h.seen_mono (hu _) hv (le_iSup U _)] with ω h1 h2 ha hb
    exact h2 (h1.mpr ⟨ha, hb⟩)
  apply (h.seen_le_iff hs (hs.cut_mem hz t) hv).mp
  filter_upwards [h.seen_cut hz t, hr, h.ae_cadd hx hy] with ω h1 hr e hw
  have ht : t ≤ ω (cadd x y) := h1.mp hw
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show s - ω y < ω x by linarith)
  exact hr a hb.le (by linarith)

omit [CutTheory X] [ScoreTheory X] in
lemma le_cut_of_forall_lt {x : X} {U : Obj X} {t : ℝ} (h : ∀ s, s < t → U ≤ cut x s) :
    U ≤ cut x t :=
  ge_of_tendsto ((isFil_cut x).left t |>.mono Set.Iio_subset_Iic_self)
    (mem_of_superset self_mem_nhdsWithin h)

lemma cut_cadd (x y : X) (t : ℝ) :
    cut (cadd x y) t = ⨅ s < t, ⨆ a, cut x a ⊓ cut y (s - a) := by
  refine le_antisymm (le_iInf₂ fun s hs => cut_cadd_le x y hs) ?_
  refine le_cut_of_forall_lt fun s hs => iInf₂_le_of_le s hs <| iSup_le fun a => ?_
  simpa using inf_le_cut_cadd x y a (s - a)

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.CutAdd ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip ===
/-!
# A crude clipping-error estimate

Control tails in `d₂` by a coarse eighth-moment estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {X : Type u} [Flags X] [FlagTheory.{u}]

lemma dist_sq_clip (x : X) (a b : ℝ) : dist x (clip x a b) ^ 2 =
    ∫ t, (max (min t b) a - t) ^ 2 ∂displ 0 x := by
  obtain ⟨S, h, hx, hy⟩ := exists_maxFlat_pair x (clip x a b)
  obtain ⟨μ, k⟩ := h.scores
  have ex : μ.map (fun ω ↦ ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω ↦ ω (clip x a b) - ω x) = displ x (clip x a b) := by
    simpa using k.map_diff hx hy
  rw [← displ_second (bt_tight _) (bt_tight _), ← ey, ← ex,
    integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  have hb := h.anchor_mem b
  filter_upwards [k.ae_inf hx hb, k.ae_sup (h.inf_mem hx hb) (h.anchor_mem a),
    k.ae_anchor a, k.ae_anchor b] with ω h₁ h₂ h₃ h₄
  rw [clip, h₂, h₁, h₃, h₄]

omit [FlagTheory.{u}] in
private lemma clip_point {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (max (min t a) (-a) - t) ^ 2 ≤ t ^ 8 / a ^ 6 := by
  rcases le_total t (-a) with ht|ht
  · rw [max_eq_right (le_trans (min_le_left ..) ht)]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (-t)^2 * (-t)^6 := by gcongr <;> linarith
      _ = _ := by ring
  rw [max_eq_left (le_min ht (by linarith))]
  rcases le_total t a with h|h
  · rw [min_eq_left h, sub_self]
    norm_num
    positivity
  · rw [min_eq_right h, show (a-t)^2 = (t-a)^2 by ring, le_div_iff₀ (by positivity)]
    calc
      _ ≤ t^2 * t^6 := by gcongr; linarith
      _ = _ := by ring

omit [FlagTheory.{u}] in
private lemma tail_point (x : ℝ) :
    x ^ 8 ≤ 40320 * (Real.exp x + Real.exp (-x)) := by
  have h (x : ℝ) (hx : 0 ≤ x) : x ^ 8 ≤ 40320 * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp x hx 8
    norm_num [Nat.factorial] at h
    linarith
  rcases le_total 0 x with hx|hx
  · linarith [h x hx, Real.exp_pos (-x)]
  · linarith [h (-x) (by linarith), Real.exp_pos x]

omit [FlagTheory.{u}] in
private lemma clip_bound (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    ∫ t, (max (min t a) (-a) - t)^2 ∂gaussianReal 0 v ≤
      1e6 * (v : ℝ)^4 / a^6 := by
  rcases eq_or_ne v 0 with rfl|hv
  · simp [min_eq_left ha.le, max_eq_left (neg_nonpos.mpr ha.le)]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let r := (Real.sqrt v)⁻¹
  have hr : (v : ℝ) * r^2 = 1 := by rw [inv_pow, Real.sq_sqrt hv'.le, mul_inv_cancel₀ hv'.ne']
  have hm (x : ℝ) : (∫ t, Real.exp (x*t) ∂gaussianReal 0 v) =
      Real.exp (0*x + v*x^2/2) := congrFun mgf_fun_id_gaussianReal x
  refine le_trans (b := ∫ t, (v : ℝ)^4 *
      (40320 * (Real.exp (r*t) + Real.exp (-r*t))) / a^6 ∂gaussianReal 0 v) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · exact ((((integrable_exp_mul_gaussianReal r).add
        (integrable_exp_mul_gaussianReal (-r))).const_mul _).const_mul _).div_const _
    · exact .of_forall fun t ↦ (clip_point ha t).trans
        (div_le_div_of_nonneg_right (by
          rw [neg_mul]
          refine le_trans (b := (v : ℝ)^4 * (r*t)^8) ?_
            (mul_le_mul_of_nonneg_left (tail_point _) (by positivity))
          rw [mul_pow, ← mul_assoc, show 8 = 2*4 from rfl, pow_mul r, ← mul_pow,
            hr, one_pow, one_mul]) (by positivity))
  · rw [integral_div, integral_const_mul, integral_const_mul,
      integral_add (integrable_exp_mul_gaussianReal r) (integrable_exp_mul_gaussianReal (-r)),
      hm, hm, neg_sq, hr, zero_mul, zero_mul, zero_add]
    have h : Real.exp (1/2) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      simpa [show (1 : ℝ)-2⁻¹ = 1/2 by norm_num] using
        Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    rw [mul_comm (1e6:ℝ)]
    gcongr
    linarith

lemma gaussian_clip {x : X} {a : ℝ} {v : ℝ≥0}
    (h : displ 0 x = gaussianReal 0 v) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ 1e6 * (v : ℝ)^4 / a^6 := by
  rw [dist_sq_clip, h]
  exact clip_bound _ ha


lemma gaussian_clip_weighted {x : X} {a c : ℝ} {v : ℝ≥0}
    (h : displ 0 x = ENNReal.ofReal c • gaussianReal 0 v)
    (hc : 0 ≤ c) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ c * (1e6 * (v : ℝ)^4 / a^6) := by
  rw [dist_sq_clip, h, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (clip_bound _ ha) hc

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Maps ===
/-!
# Maps on cuts and flags
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]

/-- Pushable on flags with length cost c. -/
structure Push (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  gap_le (U V : L) : gap (f U) (f V) ≤ c * gap U V

/-- Length-scaling (preserves single score laws up to scaling). -/
structure Grade (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  top : f ⊤ = ⊤
  mono : Monotone f
  len_eq (U : L) : len (f U) = c * len U

/-- Embedding up to scaling. -/
structure Embed (c : ℝ) (f : L → M) : Prop extends Grade c f where
  inf (U V : L) : f (U ⊓ V) = f U ⊓ f V

/-- Flag push by a cut map, via assembly of target cuts. -/
def push {X Y : Type*} [Flags X] [Flags Y] (f : Obj X → Obj Y) (x : X) : Y :=
  assemble Y (fun t => f (cut x t))

universe u v

/-- Same on canonical flag types, to help checkoration. -/
abbrev pushF [FTh L] [FTh M] (f : L → M) : F L → F M := push f

/-- Length-preserving order isomorphism. -/
structure RIso (L M : Type*) [RankLat L] [RankLat M] where
  toOrderIso : L ≃o M
  len_eq : ∀ U, len (toOrderIso U) = len U

namespace RIso

instance : CoeFun (RIso L M) (fun _ => L → M) := ⟨fun e => e.toOrderIso⟩

lemma ext {f g : RIso L M} (h : ∀ U, f U = g U) : f = g := by
  cases f
  cases g
  congr
  exact DFunLike.ext _ _ h

def refl (L : Type*) [RankLat L] : RIso L L :=
  ⟨OrderIso.refl L, fun _ => rfl⟩

def symm (e : RIso L M) : RIso M L :=
  ⟨e.toOrderIso.symm, fun V => (e.len_eq _).symm.trans
    (congrArg len (e.toOrderIso.apply_symm_apply V))⟩

def trans {N : Type*} [RankLat N] (e : RIso L M) (f : RIso M N) : RIso L N :=
  ⟨e.toOrderIso.trans f.toOrderIso, fun U => (f.len_eq _).trans (e.len_eq U)⟩

instance : Group (RIso L L) where
  one := refl L
  mul e f := f.trans e
  inv := symm
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel e := ext e.toOrderIso.symm_apply_apply

end RIso
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Maps ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Simple ===
/-!
# Simple flags and layer integral
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

/-- A flag is simple when it takes only finitely many cuts. -/
def Simple (x : X) : Prop := (range (cut x)).Finite

/-- Spread a function on cuts to flags by layer integration. Used for
functions vanishing at bottom. -/
def spread (f : Obj X → ℝ) (x : X) : ℝ := ∫ t, layer f x t

theorem Simple.finite (h : Simple x) : (range (cut x)).Finite := h

@[simp] theorem simple_zero : Simple (0 : X) :=
  (finite_singleton (⊤ : Obj X)).insert (⊥ : Obj X) |>.subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_zero]; split <;> simp)

@[simp] theorem simple_ind (U : Obj X) : Simple (ind U) :=
  ((finite_singleton U).insert ⊤ |>.insert ⊥).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_ind]; split_ifs <;> simp)

theorem Simple.shift (h : Simple x) (a : ℝ) : Simple (shift x a) :=
  h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_shift]; exact mem_range_self _)

@[simp] theorem simple_anchor (a : ℝ) : Simple (anchor a : X) := simple_zero.shift a

theorem Simple.dil (h : Simple x) (a : ℝ) : Simple (dil a x) := by
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha]; exact simple_zero
  · exact h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_dil ha]; exact mem_range_self _)

variable [CutTheory X]

theorem Simple.inf (hx : Simple x) (hy : Simple y) : Simple (x ⊓ y) :=
  (hx.finite.image2 (· ⊓ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_inf]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.sup (hx : Simple x) (hy : Simple y) : Simple (x ⊔ y) :=
  (hx.finite.image2 (· ⊔ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_sup]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.top_mem (hx : Simple x) : ⊤ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_bot x) (.of_forall mem_range_self)

theorem Simple.bot_mem (hx : Simple x) : ⊥ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_top x) (.of_forall mem_range_self)

theorem Simple.capped (h : Simple x) : Capped x := by
  obtain ⟨a,ha⟩ := h.top_mem
  obtain ⟨b,hb⟩ := h.bot_mem
  exact ⟨a,b, anchor_le_iff.mpr ha, le_anchor_iff.mpr fun _ ht =>
    le_bot_iff.mp ((antitone_cut x ht.le).trans hb.le)⟩

def Simple.cutFunc (hx : Simple x) : SimpleFunc ℝ (Obj X) :=
  ⟨cut x, fun _ => (measurable_cut x).measurableSet_eq_fun stronglyMeasurable_const, hx⟩

@[simp] theorem Simple.cutFunc_apply (hx : Simple x) (t : ℝ) :
    hx.cutFunc t = cut x t := rfl

theorem Simple.integrableOn (hx : Simple x) (f : Obj X → ℝ) {a b : ℝ} :
    IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure

theorem Simple.integrable₂ (hx : Simple x) (hy : Simple y)
    {f : Obj X → Obj X → ℝ} (hb : f ⊥ ⊥ = 0) (ht : f ⊤ ⊤ = 0) :
    Integrable (fun t => f (cut x t) (cut y t)) := by
  obtain ⟨a,b,l,h⟩ := hx.capped
  obtain ⟨c,d,m,k⟩ := hy.capped
  have i : IntegrableOn (fun t => f (cut x t) (cut y t)) (Ioc (min a c) (max b d)) volume :=
    ((hx.cutFunc.pair hy.cutFunc).map (Function.uncurry f)).integrable_of_isFiniteMeasure
  apply i.integrable_of_forall_notMem_eq_zero
  intro t ht'
  rcases not_and_or.mp ht' with lt|gt
  · obtain ⟨lt₁, lt₂⟩ := le_min_iff.mp (not_lt.mp lt)
    rw [anchor_le_iff.mp ((anchor_mono lt₁).trans l),
      anchor_le_iff.mp ((anchor_mono lt₂).trans m), ht]
  · obtain ⟨gt₁, gt₂⟩ := max_lt_iff.mp (not_le.mp gt)
    rw [le_anchor_iff.mp h _ gt₁, le_anchor_iff.mp k _ gt₂, hb]

theorem Simple.integrable (hx : Simple x)
    {f : Obj X → ℝ} (hb : f ⊥ = 0) (ht : f ⊤ = 0) :
    Integrable (fun t => f (cut x t)) :=
  hx.integrable₂ hx (f := fun a _ => f a) hb ht

omit [CutTheory X] in
theorem layer_eq {f : Obj X → ℝ} (hb : f ⊥ = 0) (x : X) (t : ℝ) :
    layer f x t = f (cut x t) - f (cut 0 t) := by
  simp [layer, cut_zero, apply_ite f, hb]

theorem Simple.integrable_layer (hx : Simple x)
    {f : Obj X → ℝ} (hb : f ⊥ = 0) : Integrable (layer f x) := by
  rw [funext (layer_eq hb x)]
  exact hx.integrable₂ simple_zero (f := fun a b => f a - f b) (sub_self _) (sub_self _)

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Simple ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Ramp ===
/-!
# Read indicators intrinsically by zooming

Steps toward `RecognitionAPI`.

* Ramp limit exists by monotone convergence (`tendsto_ramp`).
* Scalar ramp on the displacement law gives moment convergence, hence
  formula for length and that the limit is an indicator.
* Clipping commutes with lattice operations by distributivity of maximal flats,
  so ramps (hence their limits) do too.
* On intrinsic indicators get the expected limits, via their two-point laws.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

local instance _ramp_displ : DisplAPI := displAPI
local instance _ramp_intrinsic {Y : Type*} [BTCone Y] : RankLat (IndicatorObj Y) := IndicatorObj.intrinsic

variable {X : Type*} [BTCone X] {x y : X} {t r : ℝ}

/-- Ramp ending at `t`, of slope `r` (for `r ≥ 0`), clipped to `[0,1]`. -/
def ramp (x : X) (t r : ℝ) := clip (shift (dil r x) (1 - r * t)) 0 1

lemma ramp_cap (x : X) (t r : ℝ) : InCap 0 1 (ramp x t r) :=
  inCap_clip _ zero_le_one

lemma ramp_repr (x : X) (t : ℝ) (hr : 0 ≤ r) :
    ramp x t r = shift (dil r (shift x (-t) ⊓ 0)) 1 ⊔ 0 := by
  rw [ramp, clip, dil_inf, dil_shift hr, dil_zero, shift_inf, shift_origin,
    shift_shift, anchor_zero, show r * -t + 1 = 1 - r * t by ring]

lemma dil_anti_of_nonpos (hx : x ≤ 0) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    dil s x ≤ dil r x := by
  have e : dil (s - r) x ≤ 0 := by simpa using dil_mono (s - r) hx
  simpa [← dil_add (sub_nonneg.mpr hrs) hr] using cadd_mono e (le_refl (dil r x))

lemma ramp_anti (x : X) (t : ℝ) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ramp x t s ≤ ramp x t r := by
  rw [ramp_repr _ _ (hr.trans hrs), ramp_repr _ _ hr]
  exact sup_le_sup (shift_mono _ (dil_anti_of_nonpos inf_le_right hr hrs)) le_rfl

lemma clip_sup_cone (x y : X) (a b : ℝ) :
    clip (x ⊔ y) a b = clip x a b ⊔ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, inf_comm, h.distrib (h.anchor_mem b) hx hy,
    inf_comm _ x, inf_comm _ y, clip, clip, sup_sup_sup_comm _ (anchor a), sup_idem]

lemma MaxFlat.codistrib {Z : Type*} [WBTCone Z] {S : Set Z} (h : MaxFlat S)
    {x y z : Z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z) := by
  symm
  rw [h.distrib (h.sup_mem hx hy) hx hz, inf_eq_right.mpr le_sup_left,
    inf_comm, h.distrib hz hx hy, ← sup_assoc,
    sup_eq_left.mpr (show z ⊓ x ≤ x from inf_le_right), inf_comm]

lemma clip_inf_cone (x y : X) (a b : ℝ) :
    clip (x ⊓ y) a b = clip x a b ⊓ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, clip, clip, sup_comm, sup_comm (x ⊓ _), sup_comm (y ⊓ _),
    ← h.codistrib (h.anchor_mem _) (h.inf_mem hx (h.anchor_mem _)) (h.inf_mem hy (h.anchor_mem _)),
    inf_inf_inf_comm x (anchor b), inf_idem]

/-- Intrinsic break at t. -/
def breakPoint (x : X) (t : ℝ) : X :=
  letI := WBT.cond X
  ⨅ r, ramp x t (max r 0)

lemma tendsto_ramp (x : X) (t : ℝ) :
    Tendsto (ramp x t) atTop (𝓝 (breakPoint x t)) := by
  let := WBT.cond X
  have h : Antitone (fun r => ramp x t (max r 0)) :=
    fun _ _ hrs => ramp_anti x t (le_max_right ..) (max_le_max hrs le_rfl)
  refine (tendsto_atTop_ciInf h ⟨_, forall_mem_range.mpr fun _ => (ramp_cap ..).1⟩).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [max_eq_left hr]

lemma break_cap (x : X) (t : ℝ) : InCap 0 1 (breakPoint x t) :=
  isClosed_Icc.mem_of_tendsto (tendsto_ramp ..) (.of_forall (ramp_cap x t))

namespace Ramp

def real (t r x : ℝ) : ℝ := max 0 (min 1 (r * x + (1 - r * t)))

lemma continuous (t r : ℝ) : Continuous (real t r) := by unfold real; fun_prop

lemma map (x : X) (t : ℝ) (hr : 0 ≤ r) :
    displ 0 (ramp x t r) = (displ 0 x).map (real t r) := by
  have h := displ_scale_dil 0 x hr
  rw [dil_zero] at h
  rw [ramp, clip, anchor, anchor, displ_sup, displ_inf, displ_shift_right, h,
    Measure.map_map, Measure.map_map, Measure.map_map]
  · rfl
  all_goals fun_prop

lemma real_mem (t r x : ℝ) : real t r x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma real_eventually (t x : ℝ) :
    ∀ᶠ r in atTop, real t r x = if t ≤ x then 1 else 0 := by
  rcases le_or_gt t x with h | h
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [real, ite_eq_left h, min_eq_left (by linarith [mul_le_mul_of_nonneg_left h hr]),
      max_eq_right zero_le_one]
  · filter_upwards [eventually_ge_atTop (1 / (t - x))] with r hr
    rw [real, ite_eq_right h.not_ge]
    exact max_eq_left (min_le_of_right_le (by linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hr]))

lemma moment (x : X) (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r => ∫ s, s ^ n ∂displ 0 (ramp x t r)) atTop
      (𝓝 ((displ 0 x).real (Ici t))) := by
  have h : Tendsto (fun r => ∫ s, real t r s ^ n ∂displ 0 x) atTop
      (𝓝 (∫ s, (Ici t).indicator (fun _ => (1 : ℝ)) s ∂displ 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun r => ((continuous t r).pow n).aestronglyMeasurable)
      ?_ (integrable_const _) (.of_forall fun s => ?_)
    · filter_upwards with r
      filter_upwards with s
      obtain ⟨hp, hq⟩ := real_mem t r s
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
      exact pow_le_one₀ hp hq
    · apply tendsto_const_nhds.congr'
      filter_upwards [real_eventually t s] with r hr
      rw [hr, indicator_apply]
      simp only [mem_Ici]
      split_ifs
      · rw [one_pow]
      · rw [zero_pow hn]
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [map x t hr, integral_map (continuous ..).measurable.aemeasurable (by fun_prop)]

end Ramp

lemma break_len (x : X) (t : ℝ) :
    len (breakPoint x t) = (displ 0 x).real (Ici t) := by
  apply tendsto_nhds_unique (ar_tendsto_len (tendsto_ramp x t))
  simpa only [pow_one, displ_mean, len_zero, sub_zero] using Ramp.moment x t 1 (by decide)

lemma break_ind (x : X) (t : ℝ) : IsInd (breakPoint x t) := by
  refine ⟨anchor_zero.symm.trans_le (break_cap ..).1, (break_cap ..).2, ?_⟩
  rw [break_len]
  apply tendsto_nhds_unique ((ar_tendsto_size (tendsto_ramp x t)).pow 2)
  simpa only [displ_area, area_bt, dist_origin_left] using Ramp.moment x t 2 (by decide)

lemma break_sup (x y : X) (t : ℝ) :
    breakPoint (x ⊔ y) t = breakPoint x t ⊔ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).sup_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_sup, shift_sup, clip_sup_cone])

lemma break_inf (x y : X) (t : ℝ) :
    breakPoint (x ⊓ y) t = breakPoint x t ⊓ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).inf_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_inf, shift_inf, clip_inf_cone])

lemma break_anti (x : X) : Antitone (breakPoint x) := by
  intro s t h
  apply le_of_tendsto_of_tendsto (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact clip_mono _ _ (monotone_shift _ (sub_le_sub_left (mul_le_mul_of_nonneg_left h hr) _))

lemma break_shift (x : X) (s t : ℝ) :
    breakPoint (shift x s) t = breakPoint x (t - s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [ramp, ramp, dil_shift hr, shift_shift, show r * s + (1 - r * t) = 1 - r * (t - s) by ring]

lemma break_dil (x : X) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    breakPoint (dil s x) t = breakPoint x (t / s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).comp (tendsto_id.atTop_mul_const hs))
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [Function.comp_apply, id_eq, ramp, ramp, dil_dil hr hs.le, mul_assoc, mul_div_cancel₀ t hs.ne']

lemma displ_nonneg (h : 0 ≤ x) : ∀ᵐ t ∂displ 0 x, 0 ≤ t := by
  have e := displ_le (show 0 ≤ shift x 0 by simpa)
  rw [← displ_rev] at e
  simpa using ae_of_ae_map measurable_neg.aemeasurable e

lemma IsInd.bernoulli (h : IsInd x) : ∀ᵐ t ∂displ 0 x, t = 0 ∨ t = 1 := by
  have e : (fun t : ℝ => t ^ 2) =ᵐ[displ 0 x] (fun t => t) := by
    apply (integral_eq_iff_of_ae_le (displ_sq ..) (displ_int ..) _).mp
    · rw [displ_area, area_bt, dist_origin_left, h.2.2, displ_mean, len_zero, sub_zero]
    · filter_upwards [displ_nonneg h.1, displ_le h.2.1] with t hp hq
      nlinarith
  filter_upwards [e] with t ht
  rw [show t = 1 ↔ t - 1 = 0 from sub_eq_zero.symm, ← mul_eq_zero]
  linarith

lemma IsInd.len_break_of_mem (h : IsInd x) (ht : 0 < t) (ht' : t ≤ 1) :
    len (breakPoint x t) = len x := by
  rw [break_len]
  have e : (∫ z, (Ici t).indicator (fun _ => (1 : ℝ)) z ∂displ 0 x) =
      ∫ z, z ∂displ 0 x := by
    apply integral_congr_ae
    filter_upwards [h.bernoulli] with z hz
    rcases hz with rfl | rfl
    · rw [indicator_of_notMem (mt mem_Ici.mp ht.not_ge)]
    · rw [indicator_of_mem (mem_Ici.mpr ht')]
  rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one, displ_mean,
    len_zero, sub_zero] at e

/-- Zooming at `1` returns the indicator itself: length unchanged,
ramp decreasing from `r=1`. -/
lemma IsInd.break_one (h : IsInd x) : breakPoint x 1 = x := by
  apply eq_of_len_eq _ (h.len_break_of_mem zero_lt_one le_rfl)
  apply le_of_tendsto (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine (ramp_anti _ _ zero_le_one hr).trans_eq ?_
  rw [ramp, mul_one, sub_self, dil_one, shift_zero, h.cap.clip_eq]

lemma IsInd.break_eq (h : IsInd x) (t : ℝ) :
    breakPoint x t = if t ≤ 0 then anchor 1 else if t ≤ 1 then x else 0 := by
  split_ifs with htt ht
  · apply eq_of_len_eq (break_ind x t).2.1
    rw [break_len, len_anchor, mul_one, ← displ_mass 0 x]
    unfold Measure.real
    rw [measure_congr (show Ici t =ᵐ[displ 0 x] univ from by
      filter_upwards [displ_nonneg h.1] with z hz
      exact (iff_of_true (htt.trans hz) trivial))]
  · exact (eq_of_len_eq (h.break_one.symm.trans_le (break_anti x ht))
      (h.len_break_of_mem (not_le.mp htt) ht).symm).symm
  · symm
    apply eq_of_len_eq (break_ind x t).1
    rw [len_zero, break_len,
      Measure.real, measure_congr (show Ici t =ᵐ[displ 0 x] (∅ : Set ℝ) from by
        filter_upwards [displ_le h.2.1] with z hz
        exact (iff_of_false (hz.trans_lt (not_le.mp ht)).not_ge (fun h => h))),
      measure_empty, ENNReal.toReal_zero]

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Ramp ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
