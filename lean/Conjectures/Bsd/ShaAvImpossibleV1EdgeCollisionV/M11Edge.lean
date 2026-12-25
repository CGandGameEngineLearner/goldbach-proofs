import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M10Edge

/-!
ShaAV EdgeCollisionV port part 11/20 (14 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Boolean ===
/-!
# Boolean subfield

Complemented coordinates generate a σ-algebra of events representable
by cuts. The distance–mass identity is crucial for countable operations.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped symmDiff

namespace Tiles

variable {X : Type*} [Flags X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c)

/-- Event is represented by a patch object, mod null. -/
def Represents (_ : Tiles D μ c) (A : Set (X → ℝ)) : Prop :=
  ∃ U ∈ D, seen U =ᵐ[μ] A

include h

lemma empty : h.Represents ∅ := ⟨_, h.bot_mem, h.seen_bot⟩

lemma whole : h.Represents univ := ⟨_, h.top_mem, h.seen_top⟩

lemma union {A B} : h.Represents A → h.Represents B → h.Represents (A ∪ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.sup_mem hu hv, (h.seen_sup hu hv).trans (eu.union ev)⟩

lemma inter {A B} : h.Represents A → h.Represents B → h.Represents (A ∩ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.inf_mem hu hv, (h.seen_inf hu hv).trans (eu.inter ev)⟩

lemma delta {U V} (hu : U ∈ D) (hv : V ∈ D) :
    μ.real (seen U ∆ seen V) = c * dist U V := by
  have := h.finite
  have sub : seen U ∩ seen V ⊆ seen U ∪ seen V :=
    inter_subset_left.trans subset_union_left
  erw [symmDiff_eq_sup_sdiff_inf, measureReal_sdiff sub
    ((measurableSet_seen _).inter (measurableSet_seen _)),
    ← measureReal_congr (h.seen_sup hu hv), ← measureReal_congr (h.seen_inf hu hv),
    h.mass (h.sup_mem hu hv), h.mass (h.inf_mem hu hv), dist_eq_d1, d1_eq_sub, mul_sub]

lemma limit {A : Set (X → ℝ)} (ma : MeasurableSet A)
    (B : ℕ → Set (X → ℝ)) (r : ∀ n, h.Represents (B n))
    (lim : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ A) : h.Represents A := by
  have := h.finite
  choose U hu e using r
  let S n := seen (U n) ∆ A
  have ms n : MeasurableSet (S n) := (measurableSet_seen _).symmDiff ma
  have p : Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) := by
    simp_rw [← integral_indicator_one (ms _)]
    rw [← integral_zero (α := X → ℝ) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((measurable_const (a := (1 : ℝ))).indicator (ms n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun ω => by by_cases g : ω ∈ S n <;> simp [g])
    filter_upwards [lim, ae_all_iff.mpr e] with ω k j
    refine tendsto_const_nhds.congr' (k.mono fun n hn => (indicator_of_notMem ?_ _).symm)
    have z : ω ∈ seen (U n) ↔ ω ∈ A := (j n).trans hn
    simp [S, mem_symmDiff, z]
  obtain ⟨V, hv, t⟩ : ∃ V ∈ D, Tendsto (fun n => c * dist V (U n)) atTop (𝓝 0) := by
    rcases h.nonneg.eq_or_lt with k | k
    · exact ⟨_, h.top_mem, by simp [← k]⟩
    have ca : CauchySeq U := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
      refine squeeze_zero (fun _ => dist_nonneg) ?_
        (show Tendsto (fun n : ℕ × ℕ => (μ.real (S n.1) + μ.real (S n.2)) / c) _ _ from ?_)
      · intro n
        rw [le_div_iff₀' k, ← h.delta (hu _) (hu _)]
        dsimp only [S]
        rw [symmDiff_comm (seen (U n.2))]
        exact measureReal_symmDiff_le _
      · simpa using ((p.comp tendsto_fst).add (p.comp tendsto_snd)).div_const c
    obtain ⟨V, t⟩ := cauchySeq_tendsto_of_complete ca
    exact ⟨V, h.closed.mem_of_tendsto t (.of_forall hu),
      by simpa using ((tendsto_const_nhds (x := V)).dist t).const_mul c⟩
  have z : μ.real (seen V ∆ A) ≤ 0 + 0 :=
    ge_of_tendsto' (t.add p) fun n => by
      rw [← h.delta hv (hu n)]
      exact measureReal_symmDiff_le _
  have zz : μ (seen V ∆ A) = 0 := by
    rw [← ofReal_measureReal, ENNReal.ofReal_eq_zero]
    simpa using z
  exact ⟨V, hv, by simpa using zz⟩

omit h in
/-- Events for which both the event itself and its complement are representable. -/
def σ (h : Tiles D μ c) : MeasurableSpace (X → ℝ) where
  MeasurableSet' A := MeasurableSet A ∧ h.Represents A ∧ h.Represents Aᶜ
  measurableSet_empty := ⟨.empty, h.empty, by rw [compl_empty]; exact h.whole⟩
  measurableSet_compl A ha := ⟨ha.1.compl, ha.2.2, by rw [compl_compl]; exact ha.2.1⟩
  measurableSet_iUnion A ha := by
    have ma := MeasurableSet.iUnion fun i => (ha i).1
    let B (n : ℕ) := ⋃ i < n, A i
    have r n : h.Represents (B n) ∧ h.Represents (B n)ᶜ := by
      induction n with
      | zero => simpa [B] using And.intro h.empty h.whole
      | succ n ih =>
        rw [show B (n + 1) = B n ∪ A n by ext; simp [B, le_iff_lt_or_eq, or_and_right, exists_or],
          compl_union]
        exact ⟨h.union ih.1 (ha n).2.1, h.inter ih.2 (ha n).2.2⟩
    have l : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ ⋃ i, A i := by
      refine .of_forall fun ω => ?_
      simp only [B, mem_iUnion, exists_prop]
      by_cases p : ∃ i, ω ∈ A i
      · obtain ⟨i, hi⟩ := p
        filter_upwards [eventually_gt_atTop i] with n hn
        exact iff_of_true ⟨i, hn, hi⟩ ⟨i, hi⟩
      · push Not at p
        simp [p]
    exact ⟨ma, h.limit ma B (fun n => (r n).1) l,
      h.limit ma.compl _ (fun n => (r n).2)
        (l.mono fun _ he => he.mono fun _ hn => hn.not)⟩

variable [LawTheory X] [StrikeAPI] [CutTheory X]

/-- Coordinates with opposites have representable superlevel events *and* (by
taking increasing limits of superlevel events of the opposite) representable
complements. -/
lemma boolean_le : booleanEvents (supported D) ≤ h.σ := by
  refine measurable_iff_comap_le.mp (@Measurable.of_eval _ _ _ h.σ _ _ fun x => ?_)
  rcases x with ⟨x, hx, y, hy, e⟩
  apply measurable_of_Ici
  intro t
  have ma := measurableSet_le (measurable_const (a := t)) (measurable_pi_apply (X := fun _ => ℝ) x)
  obtain ⟨s, _, ls, ts⟩ := exists_seq_strictAnti_tendsto (-t)
  refine ⟨ma, ⟨_, hx t, h.seen_cut hx t⟩, h.limit ma.compl (fun n => {ω | s n ≤ ω y})
    (fun n => ⟨_, hy (s n), h.seen_cut hy (s n)⟩) ?_⟩
  filter_upwards [h.ae_cadd hx hy, h.ae_zero] with ω k z
  rw [e, z] at k
  change ∀ᶠ n in atTop, s n ≤ ω y ↔ ¬ t ≤ ω x
  rcases le_or_gt (ω y) (-t) with p | p
  · exact .of_forall fun n => iff_of_false (by linarith [ls n]) (not_not.mpr (by linarith))
  · exact (ts.eventually (ge_mem_nhds p)).mono fun n hn => iff_of_true hn (by linarith)

lemma law : ScoreLaw (supported D) μ c where
  finite := h.finite
  mass := h.total
  lp := h.lp
  integral := h.mean
  integral_mul := h.integral_mul
  map_eval := h.map_eval
  map_diff := h.map_diff
  ae_zero := h.ae_zero
  ae_anchor := h.ae_anchor
  ae_inf := h.ae_inf
  ae_sup := h.ae_sup
  ae_shift := h.ae_shift
  ae_dil := h.ae_dil
  ae_cadd := h.ae_cadd
  ae_chord := h.ae_chord
  seen_cut := h.seen_cut
  seen_bot := h.seen_bot
  seen_top := h.seen_top
  ae_ind hu := h.ae_ind (h.ind_mem_iff.mp hu)
  measure_seen hu := h.mass (h.ind_mem_iff.mp hu)
  seen_inf hu hv := h.seen_inf (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  seen_sup hu hv := h.seen_sup (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  boolean ha := by
    obtain ⟨U, hu, e⟩ := (h.boolean_le _ ha).2.1
    exact ⟨U, h.ind_supported hu, e⟩

end Tiles

lemma MaxFlat.law {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]
    {S : Set X} (h : MaxFlat S) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, ScoreLaw S μ c := by
  obtain ⟨μ, k⟩ := h.panel.tiles hc
  rw [h.eq_supported]
  exact ⟨μ, k.law⟩

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Boolean ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Tensor.Block ===
/-!
# Blocks of independent cuts

Interface between tensorization, the edge argument and thermal packing.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

universe u

/-- To each set of addresses, a closed sublattice of 'cuts supported on those addresses';
independence means multiplicativity of rank of intersection for disjoint supports. -/
structure BlockSystem (L : Type u) [RankLat L] where
  total_eq : total L = 1
  lattice : Set ℕ → CompleteSublattice L
  mono : Monotone lattice
  indep {A B : Set ℕ} (h : Disjoint A B) {x y : L} (hx : x ∈ lattice A) (hy : y ∈ lattice B) :
    len (x ⊓ y) = len x * len y

namespace BlockSystem

variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

/-- A flag is supported on `A` iff all its upper cuts are. -/
abbrev On (A : Set ℕ) (x : F L) : Prop := Lives (S.lattice A) x

lemma On.mono {S : BlockSystem L} {A B : Set ℕ} (h : A ⊆ B) {x : F L} (hx : S.On A x) :
    S.On B x := fun t => S.mono h (hx t)

lemma on_indic {A : Set ℕ} {x : L} : S.On A (indic x) ↔ x ∈ S.lattice A := lives_indic

lemma on_closed (A : Set ℕ) : IsClosed {x | S.On A x} := lives_closed_F _

lemma on_zero (A : Set ℕ) : S.On A 0 := lives_zero _

lemma on_anchor (A : Set ℕ) (s : ℝ) : S.On A (anchor s) := lives_anchor _ _

namespace On
variable {S} {A : Set ℕ} {x y : F L}

lemma shift (hx : S.On A x) (s : ℝ) : S.On A (shift x s) := Lives.shift hx s

lemma dil (hx : S.On A x) (s : ℝ) : S.On A (dil s x) := Lives.dil hx s

lemma inf (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊓ y) := Lives.inf hx hy

lemma sup (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊔ y) := Lives.sup hx hy

lemma cadd (hx : S.On A x) (hy : S.On A y) : S.On A (cadd x y) := Lives.cadd hx hy

lemma chord (hx : S.On A x) (hy : S.On A y) (t) : S.On A (chord x y t) := Lives.chord hx hy t

end On
end BlockSystem
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Tensor.Block ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Ch ===
/-!
# Local chambers

Predicate that a flag is obtained by evaluating a chamber on a given set of addresses.
-/

section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

def Meter.Ch {X : Type*} [Flags X] (m : Meter X) (I : Set ℕ) (x : X) : Prop :=
  ∃ c : Chamber, c.On I ∧ m.eval c = x

end OAI.NumberTheory.ShaFiniteness
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Ch ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Rename ===
/-!
# Renaming addresses
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Set Function

namespace Gate

variable (e : ℕ ↪ ℕ)

def renameFn (g : Gate) (w : TapeBits) : TapeBits :=
  extend e (g (w ∘ e)) w

@[simp] lemma renameFn_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    renameFn e g w (e i) = g (w ∘ e) i :=
  e.injective.extend_apply ..

lemma renameFn_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    renameFn e g w i = w i :=
  extend_apply' _ _ _ h

lemma renameFn_one (w : TapeBits) : renameFn e 1 w = w := by
  funext i
  by_cases h : i ∈ range e
  · obtain ⟨j,rfl⟩ := h; simp
  · exact renameFn_out _ _ _ h

lemma renameFn_mul (g h : Gate) (w : TapeBits) :
    renameFn e (g * h) w = renameFn e g (renameFn e h w) := by
  funext i
  by_cases hi : i ∈ range e
  · obtain ⟨j,rfl⟩ := hi
    rw [renameFn_eval, renameFn_eval, mul_apply, show renameFn e h w ∘ e = h (w ∘ e) from
      funext (renameFn_eval e h w)]
  · rw [renameFn_out _ _ _ hi, renameFn_out _ _ _ hi, renameFn_out _ _ _ hi]

lemma based_renameFn {g : Gate} {I} (h : g.On I) : Based (renameFn e g) (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j,rfl⟩ := him
      rw [renameFn_eval]
      exact h.out _ fun hj => hi ⟨j,hj,rfl⟩
    · exact renameFn_out _ _ _ him
  agree x y a := by
    rintro _ ⟨i,hi,rfl⟩
    rw [renameFn_eval, renameFn_eval]
    exact h.agree (fun j hj => a _ ⟨j,hj,rfl⟩) _ hi

/-- Map gate addresses through an embedding. -/
def rename : Gate →* Gate where
  toFun g := {
    perm := {
      toFun := renameFn e g
      invFun := renameFn e g⁻¹
      left_inv w := by rw [← renameFn_mul, inv_mul_cancel, renameFn_one]
      right_inv w := by rw [← renameFn_mul, mul_inv_cancel, renameFn_one] }
    finite := by
      obtain ⟨I,h⟩ := g.finite
      refine ⟨I.map e, ?_⟩
      rw [Finset.coe_map]
      exact based_renameFn e h }
  map_one' := ext (renameFn_one e)
  map_mul' g h := ext (renameFn_mul e g h)

@[simp] lemma rename_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    rename e g w (e i) = g (w ∘ e) i := renameFn_eval ..

lemma rename_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    rename e g w i = w i := renameFn_out _ _ _ h

lemma On.rename {g : Gate} {I} (h : g.On I) :
    (rename e g).On (e '' I) := based_renameFn e h

end Gate

namespace Chamber

variable (e : ℕ ↪ ℕ)

/-- Rename both gate and vector. -/
def rename (z : Chamber) : Chamber :=
  ⟨Gate.rename e z.gate, z.vec.embDomain e⟩

@[simp] lemma gate_rename (z : Chamber) : (z.rename e).gate = Gate.rename e z.gate := rfl
@[simp] lemma vec_rename (z : Chamber) : (z.rename e).vec = z.vec.embDomain e := rfl

lemma On.mono {z : Chamber} {I J} (h : z.On I) (le : I ⊆ J) : z.On J :=
  ⟨h.gate.mono le, h.support.trans le⟩

lemma On.rename {z : Chamber} {I} (h : z.On I) :
    (z.rename e).On (e '' I) where
  gate := h.gate.rename e
  support := by simpa using image_mono (f := e) h.support

lemma on_univ (z : Chamber) : z.On univ := by
  obtain ⟨I,h⟩ := z.gate.finite
  exact ⟨h.mono (subset_univ _), subset_univ _⟩

lemma rename_range (z : Chamber) : (z.rename e).On (range e) := by
  simpa using z.on_univ.rename e

end Chamber

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Rename ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Ops.Site ===
section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Ops
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

/-- Common price rules; shared also by certain averaged prices. -/
structure PriceLaw {V X : Type*} [Fintype V] [Flags X]
    (w : V → ℝ) (meter : Meter X) (price : (V → X) → X) : Prop where
  zero : price 0 = 0
  lip (x y) : dist (price x) (price y) ≤ ∑ v, w v * dist (x v) (y v)
  mono : Monotone price
  cash (x : V → X) (r : V → ℝ) :
    price (fun v => shift (x v) (r v)) = shift (price x) (∑ v, w v * r v)
  trace (x) : len (price x) = ∑ v, w v * len (x v)
  act (x : V → X) (g : Gate) :
    price (fun v => meter.act g (x v)) = meter.act g (price x)
  diag (z : Chamber) : price (fun _ => meter.eval z) = meter.eval z

variable [FlagTheory.{1}]

/-- Interface between operations on folded squares and tensorization.
The site is a projection of a model — we will simultaneously retain
the entire model for arithmetic use. `X` consists of all the flags
of a normalized rank lattice `L`. -/
structure Site {V : Type} [Fintype V] (w : V → ℝ) (B : Type) where
  w_pos : ∀ v, 0 < w v
  w_sum : ∑ v, w v = 1
  budget : B → ℝ
  budget_nonneg : ∀ b, 0 ≤ budget b
  L : Type 1
  [rankLat : RankLat L]
  total_one : total L = 1
  meter : Meter (F L)
  price : (V → F L) → F L
  aux : F L → F L

  law : PriceLaw w meter price
  /-- Derived form of the increment bound on disjoint blocks. -/
  price_inc {I J : Set ℕ} (h : Disjoint I J) (c d : V → Chamber)
      (hc : ∀ v, (c v).On I) (hd : ∀ v, (d v).On J) :
    size (price (meter.eval ∘ c)) ^ 2 ≤
      pair (price (fun v => cadd (meter.eval (c v)) (meter.eval (d v))))
        (price (meter.eval ∘ c))

  aux_act (x) (g : Gate) : aux (meter.act g x) = meter.act g (aux x)
  aux_size (x) : size (aux x) ≤ size x
  aux_asymptote (x) : Tendsto (fun t : ℝ => dil t⁻¹ (aux (dil t x))) atTop (𝓝 x)

instance instSiteRankLat {V : Type} [Fintype V] {w : V → ℝ} {B : Type} (s : Site w B) : RankLat s.L := s.rankLat

namespace Site
variable {V : Type} [Fintype V] {w : V → ℝ} {B : Type}
variable (s : Site w B)

/-- Flags at this site. -/
abbrev X := F s.L

theorem normalized : rate s.X = 1 := (rate_F s.L).trans s.total_one

/-- The price of a chamber tuple. -/
def atom (c : V → Chamber) : s.X := s.price (s.meter.eval ∘ c)

/-- The auxiliary twists will be required for these terms. -/
inductive Term (I : Set ℕ) : s.X → Prop
  | zero : Term I 0
  | atom (c : V → Chamber) (hc : ∀ v, (c v).On I) : Term I (s.atom c)
  | shift {x} : Term I x → (a : ℝ) → Term I (shift x a)
  | dil {x} : Term I x → (a : ℝ) → Term I (dil a x)
  | sup {x y} : Term I x → Term I y → Term I (x ⊔ y)
  | inf {x y} : Term I x → Term I y → Term I (x ⊓ y)

end Site
end OAI.NumberTheory.ShaFiniteness.Ops
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Ops.Site ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox ===
/-!
# Rounding error and approximating flags on finite grids
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Levels
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

variable (g : Levels)

/-- Maximum gap, or zero in the singleton case. -/
def mesh : ℝ := sSup (insert 0 (range g.jump))

lemma mesh_nonneg : 0 ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (mem_insert _ _)

lemma jump_le (i) : g.jump i ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (Or.inr (mem_range_self i))

lemma mesh_le {r} (hr : 0 ≤ r) (h : ∀ i, g.jump i ≤ r) : g.mesh ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl|⟨i,rfl⟩)
  · exact hr
  · exact h i

/-- Arithmetic grid, with given left endpoint and step. -/
def uniform (n : ℕ) (a d : ℝ) (hd : 0 < d) : Levels where
  n := n
  val i := a + i.val * d
  strictMono := fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) a

section
variable (n : ℕ) (a d : ℝ) (hd : 0 < d)

lemma uniform_val (i) : uniform n a d hd i = a + i.val * d := rfl

@[simp] lemma uniform_lo : (uniform n a d hd).lo = a := by rw [lo, uniform_val]; simp

@[simp] lemma uniform_hi : (uniform n a d hd).hi = a + n * d := rfl

@[simp] lemma uniform_jump (i) : (uniform n a d hd).jump i = d := by
  simp only [jump, uniform_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

end

lemma exists_uniform {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε ∧ ∀ i, g.jump i = g.mesh := by
  rcases h.eq_or_lt with rfl|hab
  · let g := uniform 0 a ε he
    exact ⟨g, uniform_lo .., by simp [g], g.mesh_le he.le (fun _ => (uniform_jump ..).le),
      fun i => Fin.elim0 i⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/ε)
  have ha : 0 < b-a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := (div_pos ha he).trans hn
  let d := (b-a)/n
  have hd : 0 < d := div_pos ha hn'
  let g := uniform n a d hd
  have hm : g.mesh ≤ d := g.mesh_le hd.le fun _ => (uniform_jump ..).le
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  refine ⟨g, uniform_lo .., ?_, hm.trans hme.le, fun i =>
    le_antisymm (g.jump_le i) (hm.trans (uniform_jump ..).ge)⟩
  change a + (n : ℝ) * ((b-a)/n) = b
  field_simp
  ring

lemma exists_fine {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε := by
  obtain ⟨g,ga,gb,hg,_⟩ := exists_uniform h he
  exact ⟨g,ga,gb,hg⟩

lemma exists_approx (n : ℕ) :
    ∃ g : Levels, g.lo = -n ∧ g.hi = n ∧ g.mesh ≤ 1 / (n + 1 : ℝ) :=
  exists_fine ((neg_nonpos.mpr (by positivity)).trans (by positivity)) (by positivity)

/-- A sequence of grids approximating all flags by rounding. -/
def approx (n : ℕ) : Levels := (exists_approx n).choose

@[simp] lemma approx_lo (n : ℕ) : (approx n).lo = -n := (exists_approx n).choose_spec.1

@[simp] lemma approx_hi (n : ℕ) : (approx n).hi = n := (exists_approx n).choose_spec.2.1

lemma approx_mesh (n : ℕ) : (approx n).mesh ≤ 1 / (n + 1 : ℝ) :=
  (exists_approx n).choose_spec.2.2

lemma tendsto_approx_mesh : Tendsto (fun n => (approx n).mesh) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mesh_nonneg _) approx_mesh tendsto_one_div_add_atTop_nhds_zero_nat

variable {X : Type*} [Flags X] [CutTheory X]

lemma round_clip (x : X) : g.round (clip x g.lo g.hi) = g.round x := by
  apply (g.supports_round _).ext (g.supports_round _)
  intro i
  rw [cut_round, cut_round, cut_clip,
    ite_eq_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i))), ite_eq_left (g.le_hi _)]

lemma round_le {x : X} (h : anchor g.lo ≤ x) : g.round x ≤ x := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k =>
    rw [anchor_le_iff.mp ((anchor_mono k).trans h)]
    exact le_top
  | hi k => rw [(g.supports_round x).hi k]; exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    exact antitone_cut x r

lemma le_shift_round {x : X} (h : x ≤ anchor g.hi) : x ≤ shift (g.round x) g.mesh := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift]
  obtain ⟨t, rfl⟩ := (Equiv.addRight g.mesh).surjective t
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  cases t using g.cases with
  | lo k => rw [(g.supports_round x).lo k]; exact le_top
  | hi k =>
    rw [le_anchor_iff.mp h _ (k.trans_le (le_add_of_nonneg_right g.mesh_nonneg))]
    exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    apply antitone_cut
    have h := g.jump_le i
    unfold jump at h
    linarith

lemma dist_round {x : X} (h : InCap g.lo g.hi x) :
    dist (g.round x) x ≤ √(rate X) * g.mesh := by
  apply (dist_mono_left (g.round_le h.1) (g.le_shift_round h.2)).trans_eq
  rw [dist_comm, dist_to_shift, abs_of_nonneg g.mesh_nonneg]

lemma dist_round_clip (x : X) :
    dist (g.round x) (clip x g.lo g.hi) ≤ √(rate X) * g.mesh := by
  simpa only [round_clip] using g.dist_round (inCap_clip x g.lo_le_hi)

lemma tendsto_round_of_clip {ι : Type*} {l : Filter ι} {s : ι → Levels}
    (hm : Tendsto (fun i => (s i).mesh) l (𝓝 0)) {x : ι → X} {a : X}
    (h : Tendsto (fun i => clip (x i) (s i).lo (s i).hi) l (𝓝 a)) :
    Tendsto (fun i => (s i).round (x i)) l (𝓝 a) := by
  apply h.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (dist_comm ..).trans_le (dist_round_clip ..)) ?_
  simpa only [mul_zero] using hm.const_mul (√(rate X))

lemma tendsto_round_approx (x : X) : Tendsto (fun n => (approx n).round x) atTop (𝓝 x) := by
  apply tendsto_round_of_clip tendsto_approx_mesh
  simp only [approx_lo, approx_hi]
  exact (bt_tight x).tendsto_clip.comp tendsto_natCast_atTop_atTop

end OAI.NumberTheory.ShaFiniteness.Levels
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw ===
/-!
# Grids: jumps and law

Layer-pairing formula; distributional support; common grids for
finite families of simple flags.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory

variable {X : Type*} [Flags X]

namespace Levels
variable (g : Levels)

lemma iUnion_Ioc :
    (⋃ i : Fin g.n, Ioc (g i.castSucc) (g i.succ)) = Ioc g.lo g.hi :=
  subset_antisymm (iUnion_subset fun _ => Ioc_subset_Ioc (g.lo_le _) (g.le_hi _))
    fun _ h => mem_iUnion.mpr (g.exists_Ioc h.1 h.2)

lemma integral_eq {f : ℝ → ℝ} {a : Fin g.n → ℝ}
    (h : ∀ (i : Fin g.n), ∀ t ∈ Ioc (g i.castSucc) (g i.succ), f t = a i) :
    (∫ t in Ioc g.lo g.hi, f t) = ∑ i, g.jump i * a i := by
  rw [← g.iUnion_Ioc, integral_iUnion_fintype (fun _ => measurableSet_Ioc)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn f (fun _ => a i) _
          from fun t ht => h i t ht),
      setIntegral_const, Real.volume_real_Ioc, ← jump, max_eq_left (g.jump_pos i).le]
    rfl
  · rw [pairwise_disjoint_on]
    exact fun _ _ h => Ioc_disjoint_Ioc_of_le (g.strictMono.monotone h)
  · intro i
    exact (integrable_const (a i)).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (h i t ht).symm)

namespace Supports
variable [CutTheory X] {g} {x : X}

lemma spread_eq (h : g.Supports x) {f : Obj X → ℝ} (hf : f ⊥ = 0) :
    spread f x = g.lo * f ⊤ + ∑ i, g.jump i * f (cut x (g i.succ)) := by
  rw [h.simple.spread_eq hf h.cap]
  congr 1
  apply g.integral_eq
  intro i t ht
  rw [h.gap i ht.1 ht.2]

lemma len_eq (h : g.Supports x) :
    len x = g.lo * rate X + ∑ i, g.jump i * len (cut x (g i.succ)) := by
  rw [← spread_len, h.spread_eq len_bot, ← total_obj]
  rfl

lemma pair_eq [ScoreTheory X] (h : g.Supports x) (y : X) :
    pair x y = g.lo * len y + ∑ i, g.jump i * pair (ind (cut x (g i.succ))) y := by
  rw [← spread_pair, h.spread_eq (by simp)]
  simp

lemma pair_ind_eq [ScoreTheory X] (h : g.Supports x) (a : Obj X) :
    pair x (ind a) = g.lo * len a + ∑ i, g.jump i * len (cut x (g i.succ) ⊓ a) := by
  simp only [h.pair_eq, len_ind, pair_ind]
end Supports

/-- Index of last point not above `t`, after clipping. -/
def index (t : ℝ) : Fin (g.n+1) :=
  ({i | g i ≤ max g.lo t} : Finset _).max' ⟨0, by simp⟩

lemma le_index {i} {t} : i ≤ g.index t ↔ g i ≤ max g.lo t :=
  ⟨fun h => (g.strictMono.monotone h).trans (Finset.mem_filter.mp
    (show g.index t ∈ ({i | g i ≤ max g.lo t} : Finset _) from Finset.max'_mem ..)).2,
    fun h => Finset.le_max' _ i (by simpa using h)⟩

/-- Score after clipping and rounding down. -/
def snap (t : ℝ) : ℝ := g (g.index t)

lemma snap_mem (t) : g.snap t ∈ range g := mem_range_self _

lemma lo_le_snap (t) : g.lo ≤ g.snap t := g.lo_le _

lemma snap_le_hi (t) : g.snap t ≤ g.hi := g.le_hi _

lemma le_snap_iff (i : Fin g.n) {s t} (l : g i.castSucc < s) (r : s ≤ g i.succ) :
    s ≤ g.snap t ↔ g i.succ ≤ t := by
  calc
    s ≤ g.snap t ↔ g i.succ ≤ g.snap t :=
      ⟨fun h => g.succ_le (l.trans_le h), fun h => r.trans h⟩
    _ ↔ _ := by
      rw [snap, g.strictMono.le_iff_le, le_index, le_max_iff,
        or_iff_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i)))]

lemma monotone_snap : Monotone g.snap :=
  fun _ _ h => g.strictMono.monotone (g.le_index.mpr
    ((g.le_index.mp le_rfl).trans (by gcongr)))

variable [CutTheory X] {D : Set X} {x : X}

lemma round_mem [ScoreTheory X] (h : MaxFlat D) (hx : x ∈ D) : g.round x ∈ D := by
  apply h.of_cuts
  exact (g.supports_round x).cases_cut h.patch.top_mem h.patch.bot_mem
    fun i => by rw [cut_round]; exact h.cut_mem hx _

lemma round_score {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw D μ c)
    (hx : x ∈ D) (hy : g.round x ∈ D) :
    ∀ᵐ ω ∂μ, ω (g.round x) = g.snap (ω x) := by
  have e (t : ℝ) : ∀ᵐ ω ∂μ, t ≤ ω (g.round x) ↔ t ≤ g.snap (ω x) := by
    have k := h.seen_cut hy t
    cases t using g.cases with
    | lo l =>
      rw [(g.supports_round x).lo l] at k
      filter_upwards [h.seen_top.symm.trans k] with ω hw using
        iff_of_true (hw.mp (mem_univ ω)) (l.trans (g.lo_le_snap _))
    | hi l =>
      rw [(g.supports_round x).hi l] at k
      filter_upwards [k.symm.trans h.seen_bot] with ω hw using
        iff_of_false (fun hm => hw.mp hm) (not_le.mpr ((g.snap_le_hi _).trans_lt l))
    | gap i l r =>
      rw [(g.supports_round x).gap i l r, cut_round] at k
      filter_upwards [k.symm.trans (h.seen_cut hx _)] with ω hw using
        hw.trans (g.le_snap_iff i l r).symm
  filter_upwards [ae_all_iff.mpr fun q : ℚ => e q] with ω hw
  apply le_antisymm <;> by_contra! lt <;> obtain ⟨q,l,r⟩ := exists_rat_btwn lt
  · exact l.not_ge ((hw q).mp r.le)
  · exact l.not_ge ((hw q).mpr r.le)

variable {g}

lemma Supports.score_mem (p : g.Supports x) {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw D μ c) (hx : x ∈ D) : ∀ᵐ ω ∂μ, ω x ∈ range g := by
  have e := g.round_score h hx (p.round.symm ▸ hx)
  rw [p.round] at e
  exact e.mono fun ω h => h.symm ▸ g.snap_mem _

lemma Supports.ae_mem [ScoreTheory X] (p : g.Supports x) :
    ∀ᵐ t ∂displ 0 x, t ∈ range g := by
  obtain ⟨D,hd,hx,_⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,h⟩ := hd.scores
  rw [← show μ.map (fun ω => ω x) = displ 0 x by simpa using h.map_eval hx]
  rw [ae_map_iff]
  · exact p.score_mem h hx
  · exact (measurable_pi_apply x).aemeasurable
  · exact (finite_range g.val).measurableSet

lemma supports_of_ae (h : ∀ᵐ t ∂displ 0 x, t ∈ range g) :
    g.Supports x := by
  intro s t hst
  have e : len (cut x s) = len (cut x t) := by
    simp only [← tail_displ]
    apply measureReal_congr
    filter_upwards [h] with r hr
    obtain ⟨i,rfl⟩ := hr
    exact hst i
  rcases le_total s t with k|k
  · exact (eq_of_len_eq (antitone_cut x k) e.symm).symm
  · exact eq_of_len_eq (antitone_cut x k) e

lemma exists_range {S : Set ℝ} (hs : S.Finite) (hn : S.Nonempty) : ∃ g : Levels, range g = S := by
  let := hs.fintype
  have := hn.coe_sort
  obtain ⟨n, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := Fintype.orderIsoFinOfCardEq S hk
  refine ⟨⟨n, fun i => e i, e.strictMono⟩, subset_antisymm (range_subset_iff.mpr
    (fun i => (e i).property)) (fun x hx => ⟨e.symm ⟨x,hx⟩, ?_⟩)⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)

end Levels

variable [CutTheory X] [ScoreTheory X]

lemma Simple.levels {x : X} (h : Simple x) : ∃ g : Levels, g.Supports x := by
  obtain ⟨S, hs⟩ := h.finite_displ
  obtain ⟨g, hg⟩ := Levels.exists_range (S.finite_toSet.insert 0) (insert_nonempty ..)
  exact ⟨g, Levels.supports_of_ae (by rw [hg]; exact hs.mono fun _ => Or.inr)⟩

lemma exists_common_levels {ι : Type*} [Finite ι] {x : ι → X} (h : ∀ i, Simple (x i)) :
    ∃ g : Levels, ∀ i, g.Supports (x i) := by
  choose f hf using fun i => (h i).levels
  obtain ⟨g, hg⟩ := Levels.exists_range
    ((finite_iUnion fun i => finite_range (f i)).insert 0) (insert_nonempty ..)
  exact ⟨g, fun i => (hf i).mono (by
    rw [hg]
    exact (subset_iUnion (fun j => range (f j)) i).trans (subset_insert ..))⟩

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.ScoreProof ===
/-!
# Joint score interface discharge
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

section
variable {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]

/-- The pairing itself satisfies a layer formula. Just use the scores representing
a common maximal flat; use layers of the first score in the product. -/
lemma layer_pair_eq (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x) ∧
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y := by
  obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := d.law zero_le_one
  have := h.finite
  let K (ω : X → ℝ) := Layers.ker (fun _ => ω y) (ω x)
  have k (ω : X → ℝ) := Layers.ker_integral (continuous_const (y := ω y)) (ω x)
  have i ω : (∫ t, K ω t) = ω x * ω y := by simpa using (k ω).2
  have n ω : (∫ t, ‖K ω t‖) = |ω x * ω y| := by
    have e t : ‖K ω t‖ = ((Ioc 0 (ω x)).indicator (fun _ => |ω y|) t +
        (Ioc (ω x) 0).indicator (fun _ => |ω y|) t) := by
      simp only [K, Layers.ker, indicator_apply, mem_Ioc, Real.norm_eq_abs]
      grind
    simp only [e]
    have f (a b : ℝ) := (Continuous.integrableOn_Ioc (a := a) (b := b)
      (μ := volume) (continuous_const (y := |ω y|))).integrable_indicator measurableSet_Ioc
    rw [integral_add (f ..) (f ..)]
    simp [integral_indicator_const _ measurableSet_Ioc, abs_mul, ← add_mul]
  -- Fubini.
  have im {w} (hw : w ∈ S) : Integrable (fun ω => ω w * ω y) μ :=
    (h.lp hw).integrable_mul (h.lp hy)
  have j : Integrable (Function.uncurry K) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall fun ω => (k ω).1, ?_⟩
      simpa only [Function.uncurry, n] using (im hx).abs
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry K Layers.ker
      apply Measurable.sub <;> apply Measurable.ite
      all_goals first | (apply measurableSet_le <;> fun_prop) | fun_prop
  have u t : layer (fun U => pair (ind U) y) x t = ∫ ω, K ω t ∂μ := by
    have a := d.cut_mem hx t
    have b := d.anchor_mem 1
    have s : ∀ᵐ ω ∂μ, (ω (ind (cut x t)) = 1) ↔ (t ≤ ω x) := h.seen_cut hx t
    rw [layer, ind_top, ← one_mul (pair (ind _) y), ← one_mul (pair (anchor 1) y),
      ← h.integral_mul a hy, ← h.integral_mul b hy]
    split
    · rw [← integral_sub (im a) (im b)]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a, h.ae_anchor 1] with ω
      unfold K Layers.ker; grind
    · rw [sub_zero]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a] with ω
      unfold K Layers.ker; grind
  rw [funext u]
  exact ⟨j.integral_prod_right,
    by simp_rw [← integral_integral_swap j, i, h.integral_mul hx hy, one_mul]⟩

lemma scoreTheory : ScoreTheory X where
  patch_flat d := d.panel_closure.flat
  scores_scale d := d.law
  chains_flat h k := by
    obtain ⟨x, p⟩ := encode_chain h
    obtain ⟨y, q⟩ := encode_chain k
    obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
    exact ⟨S, d, fun U h => p U h ▸ d.cut_mem hx _, fun U h => q U h ▸ d.cut_mem hy _⟩
  integrable_layer_pair x y := (layer_pair_eq x y).1
  integral_layer_pair x y := (layer_pair_eq x y).2

end

local instance _sp_strike : StrikeAPI := strikeAPI
local instance _sp_cut : CutAPI := cutAPI
local instance _sp_displ : DisplAPI := displAPI

lemma scoreAPI : ScoreAPI := ⟨fun _ _ => scoreTheory⟩

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.ScoreProof ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Interface ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR

universe u

/-- Register scores and block admissibility for thermal packing.

* `S` is the independent block system indexed here by registers.
* `probe` is the fresh register family (`none` is the root). Copies via `copy j`
  have support on register `j`.
* An admissible block is specified by variance budget `B` (sum of squared weights),
  register count `k`, and a flag `X l` per leg.
-/
structure Input (p : Param) (ι : Type) (L : Type u) [FlagTheory.{u}] [RankLat L] where
  S : BlockSystem L
  probe : Option ι → F L
  centered (l) : len (probe l) = 0
  bounded (l) : InCap (-(p.P ^ 2)) (p.P ^ 2) (probe l)
  step (l) : (Set.range (cut (probe l))).Finite
  radius (i) : 1 - 1 / p.P ^ 1000 ≤ dist (probe none) (probe (some i)) ^ 2
  copy : ℕ → RIso L L
  copy_on (j l) : S.On {j} (pushF (copy j) (probe l))
  adm : ℝ → ℕ → (Option ι → F L) → Prop
  eta : ℝ
  eta_pos : 0 < eta
  empty : adm 0 0 (fun _ => 0)
  extend {B k X} {j : ℕ} {w : ℝ} :
    adm B k X → k ≤ j → 0 < w → w ≤ eta → B + w^2 ≤ p.P ^ 2000 →
      adm (B + w^2) (j+1) (fun l => cadd (X l) (dil w (pushF (copy j) (probe l))))
  data {B k X} :
    adm B k X →
    0 ≤ B ∧
    (∀ l, S.On (Set.Iio k) (X l)) ∧
    (∀ l, Capped (X l)) ∧
    ∃ J : F L, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, Real.exp t ∂(displ (X none) J)) ≤ Real.exp (B/2 + p.P ^ 2)

/-- Collision for the fresh family itself. -/
class Packing : Prop where
  collision :
    ∀ {p : Param} {ι : Type} [Fintype ι] [Nonempty ι]
      {L : Type u} [FlagTheory.{u}] [RankLat L] (D : Input p ι L),
    Real.log (Fintype.card ι) ∈ Set.Icc (p.P^95) (p.P^105) →
    ∃ i j : ι, i ≠ j ∧ dist (D.probe (some i)) (D.probe (some j)) ≤ 1 / p.P ^ 6

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Interface ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Address ===
/-!
# Renaming gates and chambers; address permutations
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Set

variable {I J : Set ℕ} {e f : ℕ ↪ ℕ}

namespace Based

lemma agree_iff {g : Equiv.Perm TapeBits} (h : Based g I) (x y : TapeBits) :
    Agree I x y ↔ Agree I (g x) (g y) :=
  ⟨fun e => h.agree e, fun k => by simpa using h.symm.agree k⟩

end Based

namespace Gate

lemma rename_trans (e f : ℕ ↪ ℕ) (g : Gate) :
    rename (e.trans f) g = rename f (rename e g) := by
  refine ext fun x => funext fun k => ?_
  by_cases hf : k ∈ range f
  · obtain ⟨j,rfl⟩ := hf
    rw [rename_eval]
    by_cases he : j ∈ range e
    · obtain ⟨i,rfl⟩ := he
      rw [rename_eval e]
      exact rename_eval (e.trans f) _ _ _
    · rw [rename_out e _ _ he]
      exact rename_out _ _ _ fun ⟨i,hi⟩ => he ⟨i,f.injective hi⟩
  · rw [rename_out f _ _ hf]
    exact rename_out _ _ _ fun ⟨i,hi⟩ => hf ⟨_,hi⟩

@[simp] lemma rename_refl (g : Gate) : rename (.refl ℕ) g = g :=
  ext fun x => funext fun i => rename_eval (.refl ℕ) g x i

lemma On.rename_congr {g : Gate} (h : g.On I) (ef : EqOn e f I) :
    Gate.rename e g = Gate.rename f g := by
  refine ext fun x => funext fun j => ?_
  by_cases hj : j ∈ e '' I
  · obtain ⟨i,hi,rfl⟩ := hj
    rw [rename_eval, ef hi, rename_eval]
    exact h.agree (fun _ hk => congrArg x (ef hk)) _ hi
  · rw [(h.rename e).out _ hj, (h.rename f).out]
    rwa [← ef.image_eq]

/-- g acts by sending address i to p i. -/
def Addr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

lemma Addr.mul_eq {g : Gate} {p : Equiv.Perm ℕ} (a : g.Addr p) (h : Gate) :
    g * h = rename p.toEmbedding h * g := by
  refine ext fun x => funext fun j => ?_
  obtain ⟨i,rfl⟩ := (show Function.Surjective p.toEmbedding from p.surjective) j
  rw [mul_apply, mul_apply, rename_eval,
    show g x ∘ p.toEmbedding = x from funext (a x)]
  exact a _ _

lemma exists_addr (p : Equiv.Perm ℕ) (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, g.On I ∧ g.Addr p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} e i hi => e (p.symm i) (by
      by_contra hn
      have eq := h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi))
  }

  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

/-- Implement a part address permutation by a gate. -/
lemma exists_addr_between (e f : ℕ ↪ ℕ) (fin : I.Finite) :
    ∃ g : Gate, g.On (e '' I ∪ f '' I) ∧
      ∃ p : Equiv.Perm ℕ, g.Addr p ∧ ∀ i ∈ I, p (e i) = f i := by
  classical
  let S := e '' I ∪ f '' I
  let E : I → S := fun i => ⟨e i,.inl ⟨i,i.property,rfl⟩⟩
  let F : I → S := fun i => ⟨f i,.inr ⟨i,i.property,rfl⟩⟩
  have := fin.fintype
  obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair E F
    (fun _ _ k => Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k => Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g,on,addr⟩ := exists_addr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g,on,_,addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i,hi⟩) = _
  simp [h,F]

end Gate

namespace Chamber

private lemma ext' {a b : Chamber} (hg : a.gate = b.gate) (hv : a.vec = b.vec) : a = b := by
  cases a; cases b; congr

lemma rename_trans (z : Chamber) (e f : ℕ ↪ ℕ) :
    z.rename (e.trans f) = (z.rename e).rename f :=
  Chamber.ext' (Gate.rename_trans ..) (Finsupp.embDomain_trans_apply ..)

@[simp] lemma rename_refl (z : Chamber) : z.rename (.refl ℕ) = z :=
  Chamber.ext' (Gate.rename_refl _) (by simp [Finsupp.embDomain_refl])

lemma On.rename_congr {z : Chamber} (h : z.On I) (ef : EqOn e f I) :
    z.rename e = z.rename f := by
  refine Chamber.ext' (h.gate.rename_congr ef) ?_
  simp only [vec_rename, Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr (fun _ hi => ef (h.support hi))

lemma On.rename_eq {z : Chamber} (h : z.On I) (he : EqOn e id I) :
    z.rename e = z :=
  (h.rename_congr (f := .refl _) he).trans (rename_refl _)

def bits (z : Chamber) : Finset ℕ := z.gate.bits ∪ z.vec.support

lemma on_iff (z : Chamber) : z.On I ↔ ↑z.bits ⊆ I := by
  rw [bits, Finset.coe_union, union_subset_iff, ← Gate.on_iff]
  exact ⟨fun h => ⟨h.gate,h.support⟩, fun h => ⟨h.1,h.2⟩⟩

lemma on_bits (z : Chamber) : z.On z.bits :=
  z.on_iff.mpr (Subset.refl _)

end Chamber
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Address ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Ops.Space ===
section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Ops

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable [FlagTheory.{1}]
variable {V B : Type} [Fintype V] {w : V → ℝ}

/-- Limit relation for evaluating terms pointwise along an ultrafilter,
including the atoms at the same chamber tuples in each space. -/
structure Transfer (u : Filter ℕ) (s : ℕ → Site w B) (t : Site w B) where
  budget (b : B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in u, t.budget b ≤ (s n).budget b + ε
  Rel : ((n : ℕ) → (s n).X) → t.X → Prop
  atom (c : V → Chamber) : Rel (fun n => (s n).atom c) (t.atom c)
  zero : Rel (fun _ => 0) 0
  shift {X x} : Rel X x → ∀ a, Rel (fun n => shift (X n) a) (shift x a)
  dil {X x} : Rel X x → ∀ a, Rel (fun n => dil a (X n)) (dil a x)

  sup {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊔ Y n) (x ⊔ y)
  inf {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊓ Y n) (x ⊓ y)
  trace {X x} : Rel X x → Tendsto (fun n => len (X n)) u (𝓝 (len x))
  size_limit {X x} : Rel X x → Tendsto (fun n => size (X n)) u (𝓝 (size x))

/-- Comparison to a pair of sites after grading. A chosen cut `H`
will be an arbitrary threshold cut of the twisting price `l`. -/
structure Comparison (s : Site w B) (t : Bool → Site w B)
    (l : s.X) (H : s.L) where
  wt : Bool → ℝ
  pos (i) : 0 < wt i
  sum_one : ∑ i, wt i = 1
  budget (b) : ∑ i, wt i * (t i).budget b ≤ s.budget b
  g (i : Bool) : s.X → (t i).X
  mono (i) : Monotone (g i)
  zero (i) : g i 0 = 0
  g_shift (i) (x) (a) : g i (shift x a) = shift (g i x) a
  g_dil (i) (x) (a) : g i (dil a x) = dil a (g i x)
  g_len (x) : ∑ i, wt i * len (g i x) = len x
  g_size (x) : ∑ i, wt i * size (g i x) ^ 2 = size x ^ 2
  conditional (x) : pair (indic H) x = len H * len (g true x)
  /-- Tests against the outputs' priced atoms see no part of `l`
  (variant used to bound the change of energy under comparison). -/
  upper (x) (c : V → Chamber) :
    pair l x ≤ size l * √(∑ i, wt i * dist (g i x) ((t i).atom c) ^ 2)

def readdr (e : ℕ ↪ ℕ) (c : V → Chamber) : V → Chamber :=
  fun v => (c v).rename e

namespace Comparison

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}

/-- Pairing surplus against graded atom. -/
def surplus (f : Comparison s t l H) (e : ℕ ↪ ℕ) (c : V → Chamber) : ℝ :=
  let x := s.atom (readdr e c)
  (∑ i, f.wt i * pair ((t i).atom c) (f.g i x)) - size x ^ 2

/-- Twist by a chamber tuple at main prime. -/
structure Main (f : Comparison s t l H) (e : ℕ ↪ ℕ) (d : V → Chamber) : Prop where
  lower (c : V → Chamber) :
    -pair l (s.atom (readdr e c)) ≤ f.surplus e c
  energy (c : V → Chamber) :
    size (s.price (fun v => cadd (s.meter.eval (readdr e c v)) (s.meter.eval (d v)))) ^ 2 ≤
      (∑ i, f.wt i * size ((t i).atom c) ^ 2) + size l ^ 2

/-- Twist by a diagonal tuple at auxiliary prime. -/
structure Auxiliary (f : Comparison s t l H) (e : ℕ ↪ ℕ) (x : s.X) : Prop where
  lower (c : V → Chamber) :
    pair x (s.atom (readdr e c)) - pair l (s.atom (readdr e c)) ≤ f.surplus e c

end Comparison

/-- Stability under compactness and twists, on indexing set `M`. -/
structure Space {M : Type*} (s : M → Site w B) : Prop where
  compact :
    ∃ need : Set B, need.Countable ∧ ∀ m : ℕ → M,
      (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        (s (m n)).budget b ≤ C) →
      ∃ m' : M, Nonempty (Transfer (Filter.hyperfilter ℕ : Filter ℕ) (s ∘ m) (s m'))
  main (m : M) (e : ℕ ↪ ℕ) (d : V → Chamber)
      (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := (s m).atom d
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r), f.Main e d
  auxiliary (m : M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := (s m).aux x
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r), f.Auxiliary e x

end OAI.NumberTheory.ShaFiniteness.Ops
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Ops.Space ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Calculus ===
/-!
# Instances of geometry APIs (on given flag spaces)
-/

section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness

instance : CutAPI := cutAPI
instance : StrikeAPI := strikeAPI
instance : DisplAPI := displAPI
instance : ScoreAPI := scoreAPI

end OAI.NumberTheory.ShaFiniteness
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Calculus ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Read ===
/-!
## Finite expectation symbol
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

structure Read (Ω : Type*) where
  weight : Ω → ℝ
  pos : ∀ x, 0 ≤ weight x

namespace Read
open MeasureTheory Filter
open scoped BigOperators Topology

variable {Ω : Type*} [Fintype Ω] (r : Read Ω)

def run (f : Ω → ℝ) := ∑ x, r.weight x * f x

instance : CoeFun (Read Ω) (fun _ => (Ω → ℝ) → ℝ) := ⟨run⟩

lemma mono {f g} (h : ∀ x, f x ≤ g x) : r f ≤ r g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (r.pos x)

lemma congr {f g} (h : ∀ x, f x = g x) : r f = r g := congrArg r.run (funext h)

lemma zero : r (fun _ => 0) = 0 := by simp [run]

lemma nn {f} (h : ∀ x, 0 ≤ f x) : 0 ≤ r f := r.zero ▸ r.mono h

lemma add (f g) : r (fun x => f x + g x) = r f + r g := by
  simp [run, mul_add, Finset.sum_add_distrib]

lemma sub (f g) : r (fun x => f x - g x) = r f - r g := by
  simp [run, mul_sub, Finset.sum_sub_distrib]

lemma mul (c : ℝ) (f) : r (fun x => c * f x) = c * r f := by
  simp only [run, mul_left_comm _ c, Finset.mul_sum]

lemma div (f) (c : ℝ) : r (fun x => f x / c) = r f / c := by
  simp only [run, ← mul_div_assoc, Finset.sum_div]

lemma sum {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) :
    r (fun x => ∑ i, f i x) = ∑ i, r (f i) := by
  simp only [run, Finset.mul_sum]; rw [Finset.sum_comm]

lemma limit {B : Type*} {u : Filter B} {f : B → Ω → ℝ} {a : Ω → ℝ}
    (h : ∀ x, Tendsto (fun b => f b x) u (𝓝 (a x))) :
    Tendsto (fun b => r (f b)) u (𝓝 (r a)) :=
  tendsto_finsetSum _ fun x _ => (h x).const_mul _

lemma continuous {B : Type*} [TopologicalSpace B] {f : B → Ω → ℝ}
    (h : ∀ x, Continuous fun b => f b x) :
    Continuous fun b => r (f b) :=
  continuous_iff_continuousAt.mpr fun _ => r.limit fun x => (h x).continuousAt

lemma integrable {f : ℝ → Ω → ℝ} (h : ∀ x, Integrable (fun z => f z x)) :
    Integrable fun z => r (f z) :=
  integrable_finsetSum _ fun x _ => (h x).const_mul _

lemma integral {f : ℝ → Ω → ℝ} (h : ∀ x, Integrable (fun z => f z x)) :
    (∫ z, r (f z)) = r (fun x => ∫ z, f z x) := by
  unfold run
  rw [integral_finsetSum _ (fun x _ => (h x).const_mul _)]
  simp_rw [integral_const_mul]

section
variable {ι : Type*} [Fintype ι] (F : ι → Read Ω) {w : ι → ℝ} (h : ∀ i, 0 ≤ w i)

def mixture : (∀ i, 0 ≤ w i) → Read Ω := fun p =>
  ⟨fun x => 𝔼 i, w i * (F i).weight x, fun x => avg_nn fun i => mul_nonneg (p i) ((F i).pos x)⟩

lemma mixture_run (f) : mixture F h f = 𝔼 i, w i * F i f := by
  simp only [run, mixture, Finset.mul_sum, Finset.expect_sum_comm, Finset.expect_mul, mul_assoc]

end

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {A : Type*} [MeasurableSpace A] (μ : Measure A)

def ofMap (f : A → Ω) : Read Ω :=
  ⟨fun x => (μ.map f).real {x}, fun _ => measureReal_nonneg⟩

lemma ofMap_run [IsFiniteMeasure μ] {f : A → Ω} (h : Measurable f) (g) :
    ofMap μ f g = ∫ x, g (f x) ∂μ := by
  rw [← integral_map h.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

end Read
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Read ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Tensor.Interface ===
/-!
# Tensorization interface

For a site (the part of a model seen in operations), `TensorModel` records a
system of independent blocks of flags containing the meter and relevant prices,
and a homogeneous mean with the product identity for chambers. The mean is
defined for *all* entries of the site, not only cheap ones.

Tensorization will choose a model, tensor structure for its site, and give
approximability by blends of actual prices with control of a given fee bill
(testing goodness at each scale).
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Ops

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure TensorModel (s : Site w B) where
  block : BlockSystem s.L
  /-- `Φ`. -/
  phi : (V → s.X) → s.X
  law : PriceLaw w s.meter phi
  dilate (x : V → s.X) (r : ℝ) : phi (fun v => dil r (x v)) = dil r (phi x)
  /-- Chambers and both prices respect block support. -/
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  phi_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (phi x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  phi_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    phi (fun v => cadd (x v) (y v)) = cadd (phi x) (phi y)
  /-- For convenience; also a consequence of `ch_on`. -/
  tensor : s.meter.Tensor

/-- Actual price at scale `scale q`, rescaled to the original units. -/
def Ops.Site.leaf (s : Site w B) (x : V → s.X) (q : ℚ) : s.X :=
  dil (scale q)⁻¹ (s.price (fun v => dil (scale q) (x v)))

/-- Approximation property (single-tuple form for assembly). -/
def TensorModel.Approx {s : Site w B} (T : TensorModel s) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ (x : V → s.X) (ε : ℝ), 0 < ε → ∃ t : Blend ℚ,
    dist (t.eval (s.leaf x)) (T.phi x) ≤ ε ∧
    9 / 10 ≤ t.avg (fun q => if bill q s.budget ≤ 21 then 1 else 0)

universe u

class Tensorization : Prop where
  tensorize [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {M : Type u}
      {s : M → Site w B} (space : Space s) (bill : ℚ → (B → ℝ) → ℝ)
      (fee : ∀ q, IsFee (bill q))
      (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), T.Approx bill

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Tensor.Interface ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
