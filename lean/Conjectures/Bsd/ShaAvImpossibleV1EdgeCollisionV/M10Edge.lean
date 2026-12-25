import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M09Edge

/-!
ShaAV EdgeCollisionV port part 10/20 (7 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.TileScore ===
/-!
# Recovering scores

From the primitive event coupling `Tiles`, we get the full arithmetic:
meet/join etc. interpreted pointwise (mod null), score laws by levels,
thus also displacement laws by calls (which just use shift, lattice
operations and length). Thus distances and pairings via scores.
Consequently cone addition is pointwise too. This in turn shows
flatness, cf. `Panel.flat`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Tiles

variable {X : Type*} [Flags X] [CutTheory X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c) {x y : X}
include h

lemma total : μ.real univ = c * rate X := by
  rw [← measureReal_congr h.seen_top, h.mass h.top_mem, ← total_obj (X := X)]
  rfl

omit [CutTheory X] in
lemma ae_eq (hx : x ∈ supported D) {f : (X → ℝ) → ℝ}
    (k : ∀ t : ℝ, seen (cut x t) =ᵐ[μ] {ω | t ≤ f ω}) :
    ∀ᵐ ω ∂μ, ω x = f ω := by
  have p : ∀ᵐ ω ∂μ, ∀ t : ℚ, (t : ℝ) ≤ ω x ↔ t ≤ f ω :=
    ae_all_iff.mpr fun t => ((h.seen_cut hx t).symm.trans (k t)).mono fun _ h => h
  filter_upwards [p] with ω hw
  apply le_antisymm
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mp hq'.le)
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mpr hq'.le)

lemma ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0 := by
  apply h.ae_eq h.zero_supported
  intro t
  rw [cut_zero]
  split_ifs with ht
  · simpa [ht] using h.seen_top
  · simpa [ht] using h.seen_bot

lemma ae_shift (hx : x ∈ supported D) (s : ℝ) :
    ∀ᵐ ω ∂μ, ω (shift x s) = ω x + s := by
  apply h.ae_eq (h.shift_supported hx s)
  intro t
  rw [cut_shift]
  simpa only [sub_le_iff_le_add] using h.seen_cut hx (t - s)

lemma ae_anchor (s : ℝ) : ∀ᵐ ω ∂μ, ω (anchor s) = s := by
  filter_upwards [h.ae_shift h.zero_supported s, h.ae_zero] with ω hw h0
  simpa [anchor, h0] using hw

lemma ae_dil (hx : x ∈ supported D) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, ω (dil s x) = s * ω x := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using h.ae_zero
  apply h.ae_eq (h.dil_supported hx s)
  intro t
  rw [cut_dil hs]
  simpa only [div_le_iff₀' hs] using h.seen_cut hx (t / s)

lemma ae_inf (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y) := by
  apply h.ae_eq (h.inf_supported hx hy)
  intro t
  rw [cut_inf]
  refine (h.seen_inf (hx t) (hy t)).trans ?_
  simp only [le_min_iff]
  exact (h.seen_cut hx t).inter (h.seen_cut hy t)

lemma ae_sup (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y) := by
  apply h.ae_eq (h.sup_supported hx hy)
  intro t
  rw [cut_sup]
  refine (h.seen_sup (hx t) (hy t)).trans ?_
  simp only [le_max_iff]
  exact (h.seen_cut hx t).union (h.seen_cut hy t)

lemma ae_ind {U} (hu : U ∈ D) :
    ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1 := by
  classical
  have k : ∀ᵐ ω ∂μ, ω (ind U) = if ω ∈ seen U then 1 else 0 := by
    apply h.ae_eq (h.ind_supported hu)
    intro t
    filter_upwards [h.seen_bot, h.seen_top] with ω hb ht
    rw [cut_ind]

    have : ω ∉ seen (⊥ : Obj X) := hb.not.mpr id
    have : ω ∈ seen (⊤ : Obj X) := ht.mpr trivial
    split_ifs <;> grind
  filter_upwards [k] with ω hw
  split_ifs at hw <;> simp [hw]

variable [LawTheory X]

lemma map_eval (hx : x ∈ supported D) :
    μ.map (fun ω => ω x) = c.toNNReal • displ 0 x := by
  have := h.finite
  apply Measure.ext_of_Ici
  intro a
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := _ • _),
    measureReal_nnreal_smul_apply, Real.coe_toNNReal _ h.nonneg, tail_displ,
    map_measureReal_apply (measurable_pi_apply _) measurableSet_Ici]
  change ENNReal.ofReal (μ.real {ω | a ≤ ω x}) = _
  rw [← measureReal_congr (h.seen_cut hx a), h.mass (hx a)]

lemma lp (hx : x ∈ supported D) : MemLp (fun ω => ω x) 2 μ := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable]
  have k : Integrable (fun t => t ^ 2) (μ.map (fun ω => ω x)) := by
    rw [h.map_eval hx]
    exact (displ_sq ..).smul_measure_nnreal
  exact k.comp_measurable (measurable_pi_apply _)

lemma integrable (hx : x ∈ supported D) : Integrable (fun ω => ω x) μ := by
  have := h.finite
  exact (h.lp hx).integrable (by norm_num)

lemma mean (hx : x ∈ supported D) : (∫ ω, ω x ∂μ) = c * len x := by
  have k := integral_map (μ := μ) (measurable_pi_apply x).aemeasurable
    (measurable_id'.aestronglyMeasurable)
  rw [h.map_eval hx, integral_smul_nnreal_measure, displ_mean] at k
  simpa [NNReal.smul_def, h.nonneg] using k.symm

variable [StrikeAPI]

lemma map_diff (hx : x ∈ supported D) (hy : y ∈ supported D) :
    μ.map (fun ω => ω y - ω x) = c.toNNReal • displ x y := by
  have := h.finite
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  refine strike_ext ((integrable_map_measure measurable_id'.aestronglyMeasurable
    k.aemeasurable).mpr ((h.integrable hy).sub (h.integrable hx)))
    (displ_int x y).smul_measure_nnreal fun s => ?_
  rw [strike, strike, integral_map k.aemeasurable (by fun_prop), integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ h.nonneg, smul_eq_mul, ← strike, displ_call]
  have hw := h.shift_supported hx s
  have hz := h.inf_supported hy hw
  rw [call, gap_eq, mul_sub, ← h.mean hy, ← h.mean hz,
    ← integral_sub (h.integrable hy) (h.integrable hz)]
  apply integral_congr_ae
  filter_upwards [h.ae_inf hy hw, h.ae_shift hx s] with ω hi hs
  rw [hi, hs]
  grind

lemma second (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, (ω y - ω x) ^ 2 ∂μ) = c * dist x y ^ 2 := by
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) := by fun_prop
  have g := integral_map (μ := μ) k.aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable
  rw [h.map_diff hx hy, integral_smul_nnreal_measure, displ_area, area_bt] at g
  simpa [NNReal.smul_def, h.nonneg] using g.symm

lemma sq (hx : x ∈ supported D) :
    (∫ ω, ω x ^ 2 ∂μ) = c * size x ^ 2 := by
  rw [← dist_origin_left, ← h.second h.zero_supported hx]
  apply integral_congr_ae
  filter_upwards [h.ae_zero] with ω hw
  simp [hw]

omit [StrikeAPI] in
lemma integrable_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    Integrable (fun ω => ω x * ω y) μ := (h.lp hx).integrable_mul (h.lp hy)

lemma integral_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, ω x * ω y ∂μ) = c * pair x y := by
  have e := h.second hx hy
  have ix := (h.lp hx).integrable_sq
  have iy := (h.lp hy).integrable_sq
  have ixy := (h.integrable_mul hx hy).const_mul 2
  erw [show (fun ω : X → ℝ => (ω y - ω x) ^ 2) =
      fun ω => (ω x ^ 2 + ω y ^ 2) - 2 * (ω x * ω y) from funext fun ω => by ring,
    integral_sub (ix.add iy) ixy, integral_add ix iy, integral_const_mul,
    h.sq hx, h.sq hy] at e
  rw [pair]
  linarith

lemma ae_cadd (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y := by
  let f (ω : X → ℝ) := ω (cadd x y) - (ω x + ω y)
  have hz := h.cadd_supported hx hy
  have k {w : X} (hw : w ∈ supported D) :
      (∫ ω, f ω * ω w ∂μ) = c * (pair (cadd x y) w - (pair x w + pair y w)) := by
    have hmul : (fun ω => f ω * ω w) = fun ω => ω (cadd x y) * ω w - (ω x * ω w + ω y * ω w) :=
      funext fun ω => by dsimp [f]; ring
    rw [hmul, integral_sub (h.integrable_mul hz hw) ((h.integrable_mul hx hw).fun_add
      (h.integrable_mul hy hw)), integral_add (h.integrable_mul hx hw) (h.integrable_mul hy hw),
      h.integral_mul hz hw, h.integral_mul hx hw, h.integral_mul hy hw]
    ring
  have pf : MemLp f 2 μ := (h.lp hz).sub ((h.lp hx).add (h.lp hy))
  have i {w : X} (hw : w ∈ supported D) : Integrable (fun ω => f ω * ω w) μ :=
    pf.integrable_mul (h.lp hw)
  have nz : (∫ ω, (f ω) ^ 2 ∂μ) = 0 := by
    have hsq : (fun ω => (f ω) ^ 2) = fun ω => f ω * ω (cadd x y) - (f ω * ω x + f ω * ω y) :=
      funext fun ω => by dsimp [f]; ring
    rw [hsq, integral_sub (i hz) ((i hx).fun_add (i hy)), integral_add (i hx) (i hy),
      k hx, k hy, k hz, pair_comm x (cadd x y), pair_comm y (cadd x y),
      pair_cadd_left, pair_cadd_right, pair_comm y x]
    simp only [pair_self, size_sq_cadd]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => sq_nonneg _) pf.integrable_sq).mp nz] with ω hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

open scoped unitInterval

lemma ae_chord (hx : x ∈ supported D) (hy : y ∈ supported D) (s : I) :
    ∀ᵐ ω ∂μ, ω (chord x y s) = (1 - (s : ℝ)) * ω x + s * ω y := by
  rw [chord_eq_cadd]
  filter_upwards [h.ae_cadd (h.dil_supported hx (1 - s)) (h.dil_supported hy s),
    h.ae_dil hx (sub_nonneg.mpr s.2.2), h.ae_dil hy s.2.1] with ω a b c
  rw [a, b, c]

end Tiles

variable {X : Type*} [Flags X] [CutTheory X] [StrikeAPI] [LawTheory X]

lemma Panel.flat {D : Set (Obj X)} (d : Panel D) : ConeFlat (supported D) where
  zero_mem := d.zero_supported
  dil_mem := d.dil_supported
  cadd_mem := d.cadd_supported
  linear {x y z} hx hy hz := by
    obtain ⟨μ, h⟩ := d.tiles zero_le_one
    rw [← one_mul (pair (cadd x y) z), ← one_mul (pair x z), ← one_mul (pair y z),
      ← h.integral_mul (d.cadd_supported hx hy) hz, ← h.integral_mul hx hz,
      ← h.integral_mul hy hz, ← integral_add (h.integrable_mul hx hz) (h.integrable_mul hy hz)]
    apply integral_congr_ae
    filter_upwards [h.ae_cadd hx hy] with ω hw
    rw [hw, add_mul]

lemma MaxFlat.eq_supported {S : Set X} (h : MaxFlat S) : S = supported {U | ind U ∈ S} :=
  have k : S ⊆ supported {U | ind U ∈ S} := fun _ hx t => h.cut_mem hx t
  k.antisymm (h.2 h.panel.flat k)

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.TileScore ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Lives ===
/-!
# Flags living on a complete sublattice
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X]

/-- All upper cuts of the flag are in the sublattice. -/
def Lives (D : CompleteSublattice (Obj X)) (x : X) : Prop :=
  ∀ t, cut x t ∈ D

variable {D E : CompleteSublattice (Obj X)} {x y : X}

lemma Lives.mono (h : D ≤ E) (hx : Lives D x) : Lives E x :=
  fun t => h (hx t)

lemma lives_ind {U : Obj X} : Lives D (ind U) ↔ U ∈ D := by
  constructor
  · intro hx; simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using hx 1
  · intro hx t; rw [cut_ind]
    split_ifs
    · exact D.top_mem
    · exact hx
    · exact D.bot_mem

lemma lives_zero (D : CompleteSublattice (Obj X)) : Lives D (0 : X) := by
  intro t
  rw [cut_zero]; split
  · exact D.top_mem
  · exact D.bot_mem

lemma Lives.shift (hx : Lives D x) (s : ℝ) : Lives D (shift x s) := by
  intro t
  rw [cut_shift]
  exact hx _

lemma lives_anchor (D : CompleteSublattice (Obj X)) (s : ℝ) : Lives D (anchor s : X) :=
  (lives_zero D).shift s

lemma Lives.dil (hx : Lives D x) (s : ℝ) : Lives D (dil s x) := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact lives_zero _
  intro t; rw [cut_dil h]; exact hx _

variable [CutTheory X]

lemma Lives.inf (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊓ y) := by
  intro t; rw [cut_inf]
  exact D.inf_mem (hx t) (hy t)

lemma Lives.sup (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊔ y) := by
  intro t; rw [cut_sup]
  exact D.sup_mem (hx t) (hy t)

lemma lives_closed (D : CompleteSublattice (Obj X)) : IsClosed {x : X | Lives D x} :=
  closed_supported (SubLat.isClosed D)

variable [ScoreTheory X]

lemma Lives.cadd (hx : Lives D x) (hy : Lives D y) : Lives D (cadd x y) := by
  intro t
  rw [cut_cadd]
  exact SubLat.iInf_mem D fun _ => SubLat.iInf_mem D fun _ => SubLat.iSup_mem D fun _ => D.inf_mem (hx _) (hy _)

lemma Lives.chord (hx : Lives D x) (hy : Lives D y) (t) : Lives D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

lemma lives_indic {D : CompleteSublattice L} {U : L} : Lives D (indic U) ↔ U ∈ D :=
  lives_ind

lemma lives_closed_F (D : CompleteSublattice L) : IsClosed {x : F L | Lives D x} :=
  lives_closed (X := F L) D

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Lives ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Meter ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal

abbrev Vec := ℕ →₀ ℝ

def varianceBits (a : Vec) : ℝ := Real.log 2 * ∑ i ∈ a.support, (a i) ^ 2

def ones (S : Finset ℕ) : Vec := ∑ i ∈ S, Finsupp.single i (1 : ℝ)

/-- form for chambers, evaluated in any meter. Includes the recoding gate. -/
structure Chamber where
  gate : Gate
  vec : Vec

/-- Supported on addresses I. -/
structure Chamber.On (z : Chamber) (I : Set ℕ) : Prop where
  gate : z.gate.On I
  support : ↑z.vec.support ⊆ I

/-- Action on cut lattice L. -/
abbrev GateAction (L : Type*) [RankLat L] := Gate →* RIso L L

/-- Action on flags induced by action on cuts. -/
def gateAct {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) : X → X :=
  push (ρ g)

structure Meter (X : Type*) [Flags X] where
  action : GateAction (Obj X)
  dial : Vec → X
  dial_zero : dial 0 = 0
  dial_dist_sq (a b) : dist (dial a) (dial b) ^ 2 = rate X * varianceBits (a - b)
  dial_law (a) : displ 0 (dial a) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits a).toNNReal
  pos (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree S x y ↔ Agree T (g x) (g y)) →
      gateAct action g (dial (ones S)) = dial (ones T)
  neg (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree (S : Set ℕ)ᶜ x y ↔ Agree (T : Set ℕ)ᶜ (g x) (g y)) →
      gateAct action g (dial (-ones S)) = dial (-ones T)

variable {α : Type*}

/-- A gate recoding presents the reading fiber partition as a coordinate partition. -/
def Presents (r : TapeBits → α) (g : Gate) (S : Finset ℕ) : Prop :=
  ∀ x y, Agree S x y ↔ r (g x) = r (g y)

/-- form for the reading ray. Arbitrary if no such presentation. -/
def reading (r : TapeBits → α) : Chamber := by
  classical
  exact if h : ∃ g S, Presents r g S ∧
      ∀ I, DependsOn r I → Chamber.On ⟨g,ones S⟩ I then
    ⟨h.choose, ones h.choose_spec.choose⟩
  else ⟨1,0⟩

namespace Meter
variable {X : Type*} [Flags X] (m : Meter X)

abbrev act : Gate → X → X := gateAct m.action

def eval (z : Chamber) : X := m.act z.gate (m.dial z.vec)

/-- Reading flag of a balanced reading. -/
def read (r : TapeBits → α) : X := m.eval (reading r)

/-- The part of tensorization needed for the rare-bit bound. -/
def Tensor : Prop :=
  ∀ ⦃I J : Set ℕ⦄, Disjoint I J →
  ∀ ⦃x x' y y' : Chamber⦄, x.On I → x'.On I → y.On J → y'.On J →
    dist (cadd (m.eval x) (m.eval y)) (cadd (m.eval x') (m.eval y')) ^ 2 =
      dist (m.eval x) (m.eval x') ^ 2 + dist (m.eval y) (m.eval y') ^ 2

end Meter
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Meter ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Coalesce ===
/-!
# Exact midpoint by folding simple flags

For any finite collection of pairs of simple flags there is a
common list of folds (opposite scalar shifts followed by sorting)
that collapses every pair to two copies of its midpoint.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}


theorem Simple.finite_score (hx : Simple x)
    {D : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw D μ c) (xm : x ∈ D) :
    ∃ S : Finset ℝ, ∀ᵐ ω ∂μ, ω x ∈ S := by
  -- Recover the score from which of the finitely many cuts we see.
  let read (A : Set (Obj X)) :=
    sSup ((fun q : ℚ => (q : ℝ)) '' {q | cut x q ∈ A})
  have ae : ∀ᵐ ω ∂μ, ∀ q : ℚ, ω ∈ seen (cut x q) ↔ q ≤ ω x :=
    ae_all_iff.mpr fun q => (h.seen_cut xm q).mono fun _ h => h
  refine ⟨(hx.finite.powerset.image read).toFinset, ?_⟩
  filter_upwards [ae] with ω hω
  rw [Finite.mem_toFinset]
  refine ⟨range (cut x) ∩ {U | ω ∈ seen U}, inter_subset_left, ?_⟩
  have hq (q : ℚ) :
      cut x q ∈ range (cut x) ∩ {U | ω ∈ seen U} ↔ q ≤ ω x :=
    (and_iff_right (mem_range_self _)).trans (hω q)
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨q,h',rfl⟩
      exact (hq q).mp h'
    · intro b hb
      by_contra! he
      obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn he
      exact h₁.not_ge (hb ⟨q,(hq q).mpr h₂.le,rfl⟩)
  · obtain ⟨q,h'⟩ := exists_rat_lt (ω x)
    exact ⟨_,q,(hq q).mpr h'.le,rfl⟩

theorem Simple.finite_displ [ScoreTheory X] (hx : Simple x) :
    ∃ S : Finset ℝ, ∀ᵐ a ∂displ 0 x, a ∈ S := by
  obtain ⟨D,hD,xm,-⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,h⟩ := hD.scores
  obtain ⟨S,hS⟩ := hx.finite_score h xm
  have e : μ.map (fun ω => ω x) = displ 0 x := by simpa using h.map_eval xm
  refine ⟨S, ?_⟩
  rw [← e]
  exact (ae_map_iff (measurable_pi_apply x).aemeasurable S.measurableSet).mpr hS

theorem Simple.of_finite_displ [CutTheory X] {S : Set ℝ} (hs : S.Finite)
    (h : ∀ᵐ a ∂displ 0 x, a ∈ S) : Simple x := by
  apply Set.Finite.of_finite_image (f := len)
  · refine (hs.powerset.image (displ 0 x).real).subset ?_
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    rw [← tail_displ]
    refine ⟨S ∩ Ici t, inter_subset_left, measureReal_congr ?_⟩
    filter_upwards [h] with a ha
    exact (and_iff_right ha)
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ he
    by_contra ne
    rcases le_total s t with hst|hts
    · exact (strictMono_len ((antitone_cut x hst).lt_of_ne (Ne.symm ne))).ne he.symm
    · exact (strictMono_len ((antitone_cut x hts).lt_of_ne ne)).ne he

namespace Coalesce
open Fold

/-- Effect of a schedule of folds on a single displacement value. -/
def effect : List ℝ → ℝ → ℝ
  | [], d => d
  | r :: l, d => |effect l d - 2 * r|

theorem effect_append_singleton (l : List ℝ) (d r : ℝ) :
    effect (l ++ [r]) d = effect l |d - 2 * r| := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, effect, ih]; rfl

theorem exists_schedule (S : Finset ℝ) :
    ∃ l, ∀ d ∈ S, effect l d = 0 := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
    · obtain ⟨a,ha,b,hb,ne⟩ := h
      let r := (a+b)/4
      let f := fun d => |d - 2*r|
      have eq : f a = f b := by
        dsimp [f,r]
        rw [abs_eq_abs]
        right; ring
      have lt : (S.image f).card < S.card :=
        Finset.card_image_le.lt_of_ne (fun e => ne (Finset.card_image_iff.mp e ha hb eq))
      obtain ⟨l, hl⟩ := ih _ (by omega : (S.image f).card < _) _ rfl
      exact ⟨l ++ [r], fun d hd =>
        (effect_append_singleton ..).trans (hl _ (Finset.mem_image_of_mem f hd))⟩
    · push Not at h
      rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
      · exact ⟨[], by simp [e]⟩
      · refine ⟨[a/2], fun b hb => ?_⟩
        rw [h b hb a ha, effect, effect, abs_eq_zero]; ring


theorem run_effect {D : Set X} {μ : Measure (X → ℝ)} (hD : MaxFlat D)
    (h : ScoreLaw D μ) (xm : x ∈ D) (ym : y ∈ D) (l : List ℝ) :
    (run l (x,y)).1 ∈ D ∧ (run l (x,y)).2 ∈ D ∧
    (∀ᵐ ω ∂μ, ω (run l (x,y)).2 - ω (run l (x,y)).1 = effect l (ω y - ω x)) := by
  induction l with
  | nil => exact ⟨xm,ym,.of_forall fun _ => rfl⟩
  | cons r l ih =>
    obtain ⟨a,b,e⟩ := ih
    have u := hD.shift_mem a r
    have v := hD.shift_mem b (-r)
    refine ⟨hD.inf_mem u v, hD.sup_mem u v, ?_⟩
    simp only [run, step, effect]
    filter_upwards [h.ae_sup u v, h.ae_inf u v,
      h.ae_shift a r, h.ae_shift b (-r), e] with ω h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, max_sub_min_eq_abs, ← h5]
    congr 1; ring

theorem eq_of_score_ae {D : Set X} {μ : Measure (X → ℝ)}
    (h : ScoreLaw D μ) (xm : x ∈ D) (ym : y ∈ D)
    (e : ∀ᵐ ω ∂μ, ω x = ω y) : x = y := by
  have same (z : X) (zm : z ∈ D) : pair x z = pair y z := by
    have i : (∫ ω, ω x * ω z ∂μ) = ∫ ω, ω y * ω z ∂μ :=
      integral_congr_ae (e.mono fun _ e => congrArg (· * _) e)
    rwa [h.integral_mul xm zm, h.integral_mul ym zm, one_mul, one_mul] at i
  apply dist_eq_zero.mp
  rw [← sq_eq_zero_iff, dist_sq_eq, ← pair_self, ← pair_self,
    same _ xm, OAI.NumberTheory.HeckeWeil.AR.pair_comm y x, ← same _ ym]
  ring

theorem exists_spectrum [ScoreTheory X] (hx : Simple x) (hy : Simple y) :
    ∃ S : Finset ℝ, ∀ l, (∀ d ∈ S, effect l d = 0) →
      run l (x,y) = (halfChord x y, halfChord x y) := by
  obtain ⟨D,hD,xm,ym⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,h⟩ := hD.scores
  obtain ⟨S,hS⟩ := hx.finite_score h xm
  obtain ⟨T,hT⟩ := hy.finite_score h ym
  refine ⟨Finset.image₂ (· - ·) T S, fun l hl => ?_⟩
  obtain ⟨a,b,e⟩ := run_effect hD h xm ym l
  have pab := eq_of_score_ae h b a (by
    filter_upwards [e,hS,hT] with ω e' xs ys
    rw [← sub_eq_zero, e']
    exact hl _ (Finset.mem_image₂_of_mem ys xs))
  have m := Fold.mid l (x,y)
  rw [pab] at m
  have m' : _ = halfChord x y := m
  have m'' : (run l (x,y)).1 = halfChord x y := by simpa [halfChord] using m'
  exact Prod.ext m'' (pab.trans m'')

/-- One list of folds carries each of finitely many pairs exactly to its midpoint. -/
theorem exists_run [ScoreTheory X] {ι : Type*} [Finite ι] {a b : ι → X}
    (ha : ∀ i, Simple (a i)) (hb : ∀ i, Simple (b i)) :
    ∃ l, ∀ i, run l (a i, b i) = (halfChord (a i) (b i), halfChord (a i) (b i)) := by
  classical
  let := Fintype.ofFinite ι
  choose S hS using fun i => exists_spectrum (ha i) (hb i)
  obtain ⟨l,hl⟩ := exists_schedule (Finset.univ.biUnion S)
  exact ⟨l, fun i => hS i _ fun d hd =>
    hl d (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hd⟩)⟩

theorem exists_run_one [ScoreTheory X] (hx : Simple x) (hy : Simple y) :
    ∃ l, run l (x,y) = (halfChord x y, halfChord x y) :=
  (exists_run (fun _ : Unit => hx) (fun _ => hy)).imp fun _ h => h ()

end Coalesce

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Coalesce ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Levels ===
/-!
# Finite grids of scores

`g : Levels` is a grid. A flag `x` lives on this grid (`g.Supports x`) if
the upper sets (cut filtration) change only at its points. Equivalently the
score law is concentrated on its points.

`g.flag a` makes a flag on this grid from an antitone list of cuts, one per
gap: the flag has this cut at thresholds in the gap (open-left, closed-right).
`g.round x` uses the cuts of the given flag at gap right endpoints; it clips
then rounds down scores. Both endpoints can carry mass just like any other
grid point.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

/-- Telescoping along a finite chain. -/
lemma sum_steps {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (.last _) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)

lemma sum_rises {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (.last _) - f 0 := by
  simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_steps f)

/-- A nonempty finite increasing list of real scores. -/
structure Levels where
  n : ℕ
  val : Fin (n+1) → ℝ
  strictMono : StrictMono val

namespace Levels

instance : CoeFun Levels (fun g => Fin (g.n+1) → ℝ) := ⟨val⟩

variable (g : Levels)

def lo := g 0
def hi := g (.last _)

@[simp] lemma val_zero : g 0 = g.lo := rfl
@[simp] lemma val_last : g (.last _) = g.hi := rfl

lemma lo_le (i) : g.lo ≤ g i := g.strictMono.monotone (Fin.zero_le _)

lemma le_hi (i) : g i ≤ g.hi := g.strictMono.monotone (Fin.le_last _)

lemma lo_le_hi : g.lo ≤ g.hi := g.lo_le _

def jump (i : Fin g.n) : ℝ := g i.succ - g i.castSucc

lemma lt_succ (i : Fin g.n) : g i.castSucc < g i.succ :=
  g.strictMono Fin.castSucc_lt_succ

lemma jump_pos (i) : 0 < g.jump i := sub_pos.mpr (g.lt_succ i)

lemma sum_jump : ∑ i, g.jump i = g.hi - g.lo := sum_rises g.val

lemma exists_Ioc {t} (hl : g.lo < t) (hr : t ≤ g.hi) :
    ∃ i : Fin g.n, g i.castSucc < t ∧ t ≤ g i.succ := by
  by_contra! h
  exact hr.not_gt (Fin.induction (motive := fun j => g j < t) hl h (.last _))

lemma exists_Ico {t} (hl : g.lo ≤ t) (hr : t < g.hi) :
    ∃ i : Fin g.n, g i.castSucc ≤ t ∧ t < g i.succ := by
  by_contra! h
  exact hr.not_ge (Fin.induction (motive := fun j => g j ≤ t) hl h (.last _))

lemma cases {P : ℝ → Prop} (t : ℝ)
    (lo : ∀ {t}, t ≤ g.lo → P t)
    (hi : ∀ {t}, g.hi < t → P t)
    (gap : ∀ {t} (i : Fin g.n), g i.castSucc < t → t ≤ g i.succ → P t) : P t := by
  rcases le_or_gt t g.lo with h|h
  · exact lo h
  rcases lt_or_ge g.hi t with k|k
  · exact hi k
  obtain ⟨i,u,v⟩ := g.exists_Ioc h k
  exact gap i u v

lemma succ_le {i : Fin g.n} {j} (h : g i.castSucc < g j) : g i.succ ≤ g j :=
  g.strictMono.monotone ((g.strictMono.lt_iff_lt).mp h)

variable {X : Type*} [Flags X]

/-- Upper cuts change only at the score levels, i.e. are determined
by the comparisons of these finitely many scores to the threshold. -/
def Supports (x : X) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g i ↔ t ≤ g i) → cut x s = cut x t

/-- Extend a list of cuts, one per gap, to all thresholds. -/
def extend {L : Type*} [CompleteLattice L] (f : Fin g.n → L) (t : ℝ) : L :=
  ⨆ i, ⨆ (_ : t ≤ g i), Fin.cons (α := fun _ => L) ⊤ f i

/-- Make a step flag from an antitone list of cuts. -/
def flag (f : Fin g.n → Obj X) : X := assemble X (g.extend f)

abbrev flagF {L : Type*} [RankLat L] [FTh L] (f : Fin g.n → L) : F L :=
  g.flag f

/-- List of cuts at the right endpoints. -/
def sample (x : X) (i : Fin g.n) : Obj X := cut x (g i.succ)

/-- Clip scores to the grid interval and round down to grid points. -/
def round (x : X) : X := g.flag (g.sample x)

lemma sample_anti (x : X) : Antitone (g.sample x) :=
  fun _ _ h => antitone_cut x (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr h))

section
variable {L : Type*} [CompleteLattice L] (f : Fin g.n → L)

lemma extend_anti : Antitone (g.extend f) :=
  fun _ _ h => iSup_mono fun _ => iSup_le fun k => le_iSup_of_le (h.trans k) le_rfl

lemma extend_eq {s t : ℝ} (h : ∀ i, s ≤ g i ↔ t ≤ g i) :
    g.extend f s = g.extend f t := by simp_rw [extend, h]

lemma extend_lo {t} (ht : t ≤ g.lo) : g.extend f t = ⊤ :=
  top_unique <| le_iSup_of_le 0 <| le_iSup_of_le ht <| by simp

lemma extend_hi {t} (ht : g.hi < t) : g.extend f t = ⊥ :=
  bot_unique <| iSup_le fun i => iSup_le fun k => (ht.not_ge (k.trans (g.le_hi i))).elim

variable {f}

lemma extend_gap (h : Antitone f) (i : Fin g.n) {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    g.extend f t = f i := by
  refine le_antisymm ?_ (le_iSup_of_le i.succ <| le_iSup_of_le r <| by simp)
  apply iSup_le
  intro j
  apply iSup_le
  intro k
  have ij : i.succ ≤ j := g.strictMono.lt_iff_lt.mp (l.trans_le k)
  cases j using Fin.cases with
  | zero => exact False.elim ((Fin.succ_pos i).not_ge ij)
  | succ j => simpa using h (Fin.succ_le_succ_iff.mp ij)
end

lemma eventually_left (t : ℝ) :
    ∀ᶠ s in 𝓝[≤] t, (∀ i, s ≤ g i ↔ t ≤ g i) := by
  refine eventually_all.mpr fun i => ?_
  rcases le_or_gt t (g i) with h|h
  · exact (eventually_mem_nhdsWithin).mono fun _ k => iff_of_true (le_trans k h) h
  · filter_upwards [Ioc_mem_nhdsLE h] with s hs using iff_of_false hs.1.not_ge h.not_ge

namespace Supports
variable {g} {x : X}

lemma mono {g' : Levels} (h : g.Supports x) (h' : range g ⊆ range g') :
    g'.Supports x := by
  intro s t hst
  apply h
  intro i
  obtain ⟨j, he⟩ := h' (mem_range_self i)
  rw [← he]
  exact hst j

lemma gap (h : g.Supports x) (i : Fin g.n)
    {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    cut x t = cut x (g i.succ) :=
  h fun _ => ⟨fun k => g.succ_le (l.trans_le k), r.trans⟩

variable [CutTheory X]

lemma lo (h : g.Supports x) {t} (ht : t ≤ g.lo) : cut x t = ⊤ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_le_atBot g.lo).mono fun _ hs =>
        h fun i => iff_of_true (ht.trans (g.lo_le i)) (hs.trans (g.lo_le i))))
    (tendsto_cut_bot x)

lemma hi (h : g.Supports x) {t} (ht : g.hi < t) : cut x t = ⊥ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop g.hi).mono fun _ hs =>
        h fun i => iff_of_false (not_le.mpr ((g.le_hi i).trans_lt ht))
          (not_le.mpr ((g.le_hi i).trans_lt hs))))
    (tendsto_cut_top x)

lemma cap (h : g.Supports x) : InCap g.lo g.hi x :=
  ⟨anchor_le_iff.mpr (h.lo le_rfl), le_anchor_iff.mpr (fun _ => h.hi)⟩

lemma cases_cut {P : Obj X → Prop} (h : g.Supports x)
    (top : P ⊤) (bot : P ⊥) (sample : ∀ i : Fin g.n, P (cut x (g i.succ))) (t : ℝ) :
    P (cut x t) := by
  cases t using g.cases with
  | lo k => rwa [h.lo k]
  | hi k => rwa [h.hi k]
  | gap i l r => rw [h.gap i l r]; exact sample i

lemma simple (h : g.Supports x) : Simple x :=
  (((finite_range (g.sample x)).insert ⊥).insert ⊤).subset
    (range_subset_iff.mpr <| h.cases_cut (.inl rfl) (.inr (.inl rfl))
      (fun i => .inr (.inr ⟨i, rfl⟩)))

lemma le {y : X} (hx : g.Supports x) (hy : g.Supports y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) ≤ cut y (g i.succ)) : x ≤ y := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k => rw [hx.lo k, hy.lo k]
  | hi k => rw [hx.hi k, hy.hi k]
  | gap i l r => rw [hx.gap i l r, hy.gap i l r]; exact h i

lemma ext {y : X} (hx : g.Supports x) (hy : g.Supports y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) = cut y (g i.succ)) : x = y :=
  le_antisymm (hx.le hy (fun i => (h i).le)) (hy.le hx (fun i => (h i).ge))

end Supports

variable [CutTheory X] {f : Fin g.n → Obj X}

lemma cut_flag_eq (f : Fin g.n → Obj X) : cut (g.flag f) = g.extend f :=
  cut_assemble <| isFil_bounded _ (g.extend_anti f)
    (fun t => tendsto_const_nhds.congr'
      ((g.eventually_left t).mono fun _ h => (g.extend_eq f h).symm))
    _ _ (fun _ => g.extend_lo f) (fun _ => g.extend_hi f)

lemma supports_flag (f : Fin g.n → Obj X) : g.Supports (g.flag f) := by
  intro s t h
  rw [cut_flag_eq, g.extend_eq f h]

lemma cut_flag (h : Antitone f) (i : Fin g.n) : cut (g.flag f) (g i.succ) = f i := by
  rw [cut_flag_eq]
  exact g.extend_gap h i (g.lt_succ i) le_rfl

lemma supports_round (x : X) : g.Supports (g.round x) := g.supports_flag _

lemma cut_round (x : X) (i : Fin g.n) : cut (g.round x) (g i.succ) = cut x (g i.succ) :=
  g.cut_flag (g.sample_anti x) i

lemma Supports.round {g : Levels} {x : X} (h : g.Supports x) : g.round x = x :=
  (g.supports_round x).ext h (g.cut_round x)

end Levels

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Levels ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Spread ===
/-!
# Layer extension
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

variable {f g : Obj X → ℝ} {a b : ℝ}

theorem spread_pair [ScoreTheory X] (x y : X) :
    spread (fun U => pair (ind U) y) x = pair x y :=
  integral_layer_pair ..

theorem spread_len (x : X) : spread len x = len x :=
  (len_eq_cut x).symm

theorem spread_zero (hf : f ⊥ = 0) : spread f 0 = 0 := by
  simp [spread, layer_eq hf]

theorem spread_eq_integral (ht : f ⊤ = 0) (x : X) :
    spread f x = ∫ t, f (cut x t) := by
  simp [spread, layer, ht]

theorem spread_neg (f : Obj X → ℝ) (x : X) :
    spread (fun a => -f a) x = -spread f x := by
  rw [spread, spread, ← integral_neg]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem spread_mul (c : ℝ) (f : Obj X → ℝ) (x : X) :
    spread (fun a => c * f a) x = c * spread f x := by
  rw [spread, spread, ← integral_const_mul]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem spread_anchor (hf : f ⊥ = 0) (a : ℝ) :
    spread f (anchor a) = a * f ⊤ := by
  unfold spread
  rcases le_total 0 a with ha|ha
  · have e : layer f (anchor a) = (Ioc 0 a).indicator (fun _ => f ⊤) := by
      funext t
      simp only [layer, cut_anchor, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp [ha]
  · have e : layer f (anchor a) = (Ioc a 0).indicator (fun _ => -f ⊤) := by
      funext t
      simp only [layer, cut_anchor, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp [ha]

theorem spread_dil (hf : f ⊥ = 0) (ha : 0 ≤ a) (x : X) :
    spread f (dil a x) = a * spread f x := by
  rcases ha.eq_or_lt with e|h
  · rw [← e, dil_nonpos le_rfl, spread_zero hf, zero_mul]
  have e : layer f (dil a x) = fun t => layer f x (t / a) := by
    funext t
    simp [layer, cut_dil h, div_le_iff₀ h]
  rw [spread, e, Measure.integral_comp_div, abs_of_pos h, smul_eq_mul, spread]

variable [CutTheory X]

theorem Simple.spread_sub_spread (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0) :
    spread f x - spread f y = ∫ t, f (cut x t) - f (cut y t) := by
  rw [spread, spread, ← integral_sub (hx.integrable_layer hf) (hy.integrable_layer hf)]
  simp [layer]

theorem Simple.spread_shift (hx : Simple x) (hf : f ⊥ = 0) (a : ℝ) :
    spread f (OAI.NumberTheory.HeckeWeil.AR.shift x a) = spread f x + a * f ⊤ := by
  rw [← sub_eq_iff_eq_add, ← spread_anchor hf, anchor,
    (hx.shift a).spread_sub_spread (simple_zero.shift a) hf]
  simp_rw [cut_shift, ← layer_eq hf]
  exact integral_sub_right_eq_self _ _

theorem Simple.spread_eq (hx : Simple x) (hf : f ⊥ = 0) (h : InCap a b x) :
    spread f x = a * f ⊤ + ∫ t in Ioc a b, f (cut x t) := by
  rw [← sub_eq_iff_eq_add', ← spread_anchor hf,
    hx.spread_sub_spread (simple_anchor _) hf,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  simp only [cut_anchor, indicator_apply, mem_Ioc]
  by_cases ht : t ≤ a
  · simp [ht, h.cut_top ht, ht.not_gt]
  by_cases ht' : t ≤ b
  · simp [ht, not_le.mp ht, ht', hf]
  simp [ht, ht', hf, h.cut_bot (not_le.mp ht')]

theorem spread_ind (hf : f ⊥ = 0) (U : Obj X) :
    spread f (ind U) = f U := by
  rw [(simple_ind _).spread_eq hf (inCap_ind _)]
  have e : (∫ t in Ioc 0 1, f (cut (ind U) t)) = ∫ _t : ℝ in Ioc 0 1, f U :=
    setIntegral_congr_fun measurableSet_Ioc (by
      intro t ht; simp only [cut_ind_of_mem _ ht.1 ht.2])
  rw [e]
  simp [Real.volume_real_Ioc]

theorem Simple.spread_add (hx : Simple x) (hf : f ⊥ = 0) (hg : g ⊥ = 0) :
    spread (fun a => f a + g a) x = spread f x + spread g x := by
  unfold spread
  rw [← integral_add (hx.integrable_layer hf) (hx.integrable_layer hg)]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem Simple.spread_mono (hx : Simple x) (hf : f ⊥ = 0) (hg : g ⊥ = 0)
    (ht : f ⊤ = g ⊤) (hle : ∀ t, f (cut x t) ≤ g (cut x t)) :
    spread f x ≤ spread g x :=
  integral_mono (hx.integrable_layer hf) (hx.integrable_layer hg)
    (fun _ => by simp [layer, ht, hle])

/-- Pointwise submodularity of the layer extension. -/
theorem Simple.spread_inf_sup (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0)
    (h : ∀ t, f (cut x t ⊓ cut y t) + f (cut x t ⊔ cut y t)
      ≤ f (cut x t) + f (cut y t)) :
    spread f (x ⊓ y) + spread f (x ⊔ y) ≤ spread f x + spread f y := by
  have i := (hx.inf hy).integrable_layer hf
  have j := (hx.sup hy).integrable_layer hf
  have u := hx.integrable_layer hf
  have v := hy.integrable_layer hf
  unfold spread
  rw [← integral_add i j, ← integral_add u v]
  refine integral_mono (i.add j) (u.add v) ?_
  intro t
  simp only [layer, cut_inf, cut_sup]
  linarith [h t]

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Spread ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.CutProof ===
/-!
# Cut calculus

Cuts in any flag presentation agree with the intrinsic zoom,
by sandwiching a two-sided clip between indicators using level comparisons.

Thus get lattice formulas and distributional properties via the intrinsic results.
Proof of `CutAPI`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CutProof

variable {X : Type*} [Flags X]

lemma clip_lower (x : X) : ind (cut x 1) ≤ clip x 0 1 := by
  rw [clip_eq_inf _ zero_le_one, anchor_zero]
  refine le_inf (le_iff_cut.mpr fun t => ?_) (ind_le_one _)
  rw [cut_ind]
  split_ifs with h h'
  · exact (anchor_le_iff.mp ((anchor_nonpos h).trans le_sup_right)).ge
  · exact (antitone_cut x h').trans (cut_mono le_sup_left _)
  · exact bot_le

lemma clip_upper (x : X) : clip x 0 1 ≤ ind (cut x 0) := by
  rw [clip, anchor_zero]
  refine sup_le (le_iff_cut.mpr fun t => ?_) (ind_nonneg _)
  rw [cut_ind]
  split_ifs with h h'
  · exact le_top
  · exact (cut_mono inf_le_left _).trans (antitone_cut x (not_le.mp h).le)
  · exact (le_anchor_iff.mp inf_le_right _ (not_le.mp h')).le

lemma sandwich (x : X) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ind (cut x t) ≤ ramp x t r ∧ ramp x t r ≤ ind (cut x (t - r⁻¹)) := by
  let y := shift (dil r x) (1 - r * t)
  have e (s : ℝ) : cut y s = cut x (t + (s - 1) * r⁻¹) := by
    rw [cut_shift, cut_dil hr]
    congr 1
    field_simp
    ring
  change ind (cut x t) ≤ clip y 0 1 ∧ clip y 0 1 ≤ _
  constructor
  · simpa [e] using clip_lower y
  · simpa [e, sub_eq_add_neg] using clip_upper y

lemma indicator (U : Obj X) : IsInd (ind U) :=
  ⟨ind_nonneg U, ind_le_one U, (ind_size_sq U).trans (ind_len U).symm⟩

lemma gap_eq (U V : Obj X) : gap (ind U) (ind V) = gap U V := by
  rw [AR.gap_eq, ← ind_meet, ind_len, ind_len, AR.gap_eq]

lemma dist_eq (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V := by
  rw [(indicator U).dist_sq (indicator V), d1, gap_eq, gap_eq, dist_eq_d1, d1]

lemma continuous : Continuous (ind : Obj X → X) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have e (y : Obj X) : dist (ind y) (ind x) = √(dist y x) := by
    rw [← dist_eq, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using
    ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).dist (tendsto_const_nhds (x := x))).sqrt

lemma inv_lim (t : ℝ) : Tendsto (fun r => t - r⁻¹) atTop (𝓝[≤] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_inv_atTop_zero.const_sub t,
    (eventually_ge_atTop 0).mono fun _ h => sub_le_self _ (inv_nonneg.mpr h)⟩

lemma agrees (x : X) (t : ℝ) : breakPoint x t = ind (cut x t) := by
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (tendsto_ramp ..)
      ((continuous.tendsto _).comp ((cut_left x t).tendsto.comp (inv_lim t)))
    exact (eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).2
  · exact ge_of_tendsto (tendsto_ramp ..)
      ((eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).1)

/-- Joint continuity at continuity cuts. Upper bound on distance to base cut via
gaps of two ramps, continuous at finite zoom; upper bound at base point tends to zero. -/
lemma joint {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let k := ind (cut x t)
  let g (r : ℝ) (p : X × ℝ) := gap (ramp p.1 p.2 r) k + gap k (ramp p.1 (p.2 + r⁻¹) r)
  have upper (p : X × ℝ) (r : ℝ) (hr : 0 < r) :
      dist (cut p.1 p.2) (cut x t) ≤ g r p := by
    rw [dist_eq_d1, d1, ← gap_eq, ← gap_eq (cut x t)]
    have b := (sandwich p.1 (p.2 + r⁻¹) hr).2
    rw [add_sub_cancel_right] at b
    exact add_le_add (gap_mono_left (sandwich _ _ hr).1 _) (gap_anti_right _ b)
  have cont (r : ℝ) : Continuous (g r) := by
    dsimp [g, ramp]
    exact (ar_cont_gap (ar_cont_clip (ar_cont_shift (ar_cont_dil continuous_const continuous_fst)
      (continuous_const.sub (continuous_const.mul continuous_snd))) continuous_const continuous_const) continuous_const).add
      (ar_cont_gap continuous_const (ar_cont_clip (ar_cont_shift (ar_cont_dil continuous_const continuous_fst)
        (continuous_const.sub (continuous_const.mul (continuous_snd.add continuous_const)))) continuous_const continuous_const))
  have hlim : Tendsto (fun r => gap (cut x (t - r⁻¹)) (cut x t) +
      gap (cut x t) (cut x (t + r⁻¹))) atTop (𝓝 0) := by
    have hl : Tendsto (fun r => t + r⁻¹) atTop (𝓝 t) := by
      simpa using tendsto_inv_atTop_zero.const_add t
    simpa [Function.comp_def] using
      (ar_tendsto_gap ((cut_left x t).tendsto.comp (inv_lim t)) (tendsto_const_nhds (x := cut x t))).add
        (ar_tendsto_gap (tendsto_const_nhds (x := cut x t)) (h.tendsto.comp hl))
  obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const he)).exists
  rw [← gap_eq, ← gap_eq (cut x t)] at he
  have hh : g r (x, t) < ε :=
    lt_of_le_of_lt (add_le_add (gap_mono_left (sandwich _ _ hr).2 _)
      (gap_anti_right _ (sandwich _ _ hr).1)) he
  exact (((cont r).tendsto _).eventually_lt_const hh).mono fun p => lt_of_le_of_lt (upper p r hr)

lemma countable (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable := by
  apply ((len_mono.comp_antitone (antitone_cut x)).countable_not_continuousAt).mono
  intro t ht h
  apply ht
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have g (s : ℝ) : dist (cut x s) (cut x t) = |len (cut x s) - len (cut x t)| := by
    rcases le_total s t with k | k
    · rw [dist_comm, dist_rank_of_le (antitone_cut x k), abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
    · rw [dist_rank_of_le (antitone_cut x k), abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
  simp only [g]
  simpa [Function.comp_def] using (h.tendsto.sub_const (len (cut x t))).abs

lemma meet (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t :=
  ind_inj.mp (by rw [ind_meet, ← agrees, break_inf, agrees, agrees])

lemma join (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t :=
  ind_inj.mp (by rw [ind_join, ← agrees, break_sup, agrees, agrees])

local instance _cp_displ : DisplAPI := displAPI

lemma tail (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t) := by
  rw [← break_len, agrees, ind_len]

lemma tail_int (x : X) : Integrable (tailLen (cut x)) := by
  have h : tailLen (cut x) = Layers.tail (displ 0 x) := by
    ext
    rw [tailLen, obj_total, Layers.tail, tail, displ_mass]
  rw [h]
  exact (Layers.tail_mean (displ_int ..)).1

lemma gap_tail (x y : X) (t : ℝ) :
    gap (cut x t) (cut y t) = tailLen (cut x) t - tailLen (cut (x ⊓ y)) t := by
  rw [AR.gap_eq, tailLen, tailLen, meet]
  ring

lemma gap_int (x y : X) : Integrable (fun t => gap (cut x t) (cut y t)) := by
  simp only [gap_tail]
  exact (tail_int x).sub (tail_int _)

lemma gap_value (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y := by
  simp only [gap_tail]
  rw [integral_sub (tail_int _) (tail_int _), ← len_eq_cut, ← len_eq_cut, AR.gap_eq]

lemma tail_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥) := by
  have e : (⋂ t : ℝ, Ici t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t h => by
      obtain ⟨s, hs⟩ := exists_gt t
      exact hs.not_ge (mem_iInter.mp h s)
  have k := tendsto_measure_iInter_atTop (μ := displ 0 x) (s := Ici)
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ => Ici_subset_Ici.mpr) ⟨0, measure_ne_top _ _⟩
  rw [e, measure_empty] at k
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_bot, ← tail, Measure.real]
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp k

lemma tail_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤) := by
  have k := tendsto_measure_iUnion_atBot (μ := displ 0 x) (s := Ici)
    (fun _ _ => Ici_subset_Ici.mpr)
  rw [iUnion_Ici] at k
  have h : Tendsto (fun t => (displ 0 x).real (Ici t)) atBot (𝓝 ((displ 0 x).real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp k
  simp only [tail, displ_mass] at h
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_top, obj_total, sub_self] using h.const_sub (rate X)

lemma bounded {L : Type*} [RankLat L] (f : ℝ → L) (ha : Antitone f)
    (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
    (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f := by
  refine ⟨ha, hl, ?_⟩
  have m : Measurable (tailLen f) :=
    (len_mono.comp_antitone ha).measurable.sub
      (.ite measurableSet_Iic measurable_const measurable_const)
  let s := Ioc (min 0 l) (max 0 u)
  have i : Integrable (s.indicator (fun t => (1 + |t|) * total L)) :=
    Continuous.integrableOn_Ioc (by fun_prop) |>.integrable_indicator measurableSet_Ioc
  apply i.mono' (by fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 1 + |t| by positivity)]
  by_cases lo : t ≤ min 0 l
  · rw [indicator_of_notMem (show t ∉ s from fun h => lo.not_gt h.1),
      tailLen, h₁ _ (le_min_iff.mp lo).2, len_top, ite_eq_left (le_min_iff.mp lo).1]
    simp
  by_cases hi : max 0 u < t
  · rw [indicator_of_notMem (show t ∉ s from fun h => hi.not_ge h.2),
      tailLen, h₂ _ (max_lt_iff.mp hi).2, len_bot, ite_eq_right (max_lt_iff.mp hi).1.not_ge]
    simp
  rw [indicator_of_mem (show t ∈ s from ⟨not_le.mp lo, not_lt.mp hi⟩)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [tailLen, abs_le]
  split <;> constructor <;> linarith [len_nonneg (f t), len_le_total (f t)]

lemma theory : CutTheory X where
  isFil_bounded := bounded
  countable_cut := countable
  measurable_cut x := .of_countable_not_continuousAt (countable x)
  tendsto_cut_top := tail_top
  tendsto_cut_bot := tail_bot
  continuousAt_cut := joint
  cut_inf := meet
  cut_sup := join
  cut_clip x a b t := by
    rw [clip, join, meet, cut_anchor, cut_anchor]
    split_ifs <;> simp
  ind_inf := ind_meet
  ind_sup := ind_join
  len_ind := ind_len
  size_sq_ind := ind_size_sq
  pair_ind U V := by rw [(indicator U).pair_len (indicator V), ← ind_meet, ind_len]
  dist_sq_ind := dist_eq
  gap_ind := gap_eq
  continuous_ind := continuous
  isInd_ind := indicator
  ind_cut_one h := by rw [← agrees, h.break_one]
  total_obj := obj_total
  tail_displ := tail
  integrable_tail := tail_int
  integrable_gap_cut := gap_int
  integral_gap_cut := gap_value
  integrable_dist_cut x y := by
    simp only [dist_eq_d1, d1]
    exact (gap_int x y).add (gap_int y x)
  integral_dist_cut x y := by
    simp only [dist_eq_d1, d1]
    rw [integral_add (gap_int ..) (gap_int ..), gap_value, gap_value]
  tendsto_clip_cut x t := by rw [← agrees]; exact tendsto_ramp x t

end CutProof

lemma cutAPI : CutAPI where
  cuts _ _ := CutProof.theory

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.CutProof ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
