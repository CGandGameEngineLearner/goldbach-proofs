import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M04Edge

/-!
ShaAV EdgeCollisionV port part 5/20 (6 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Game.Band ===
/-!
## Localization and test estimates

Bands for the likelihood score. Includes an estimate that will let us
use guessing success in place of entropy bookkeeping: test against
a dominating outgoing mass and divide the resulting value by `N ^ θ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Game
open Real MeasureTheory

variable {p : Param} {L : Type*} [Lattice L]
variable {g g' : Game p L} {I : Seg L} {s t z : ℝ}

/-- A band containing all threshold changes. -/
structure Band (g : Game p L) (I : Seg L) (s t : ℝ) : Prop where
  low : g.Opt I s I.snd
  high : g.Opt I t I.fst

lemma Band.widen (b : g.Band I s t) {s' t' : ℝ} (hs : s' ≤ s) (ht : t ≤ t') :
    g.Band I s' t' := ⟨b.low.lower hs, b.high.higher ht⟩

lemma Band.left (b : g.Band I s t) {x} (h : g.Opt I z x) :
    g.Band (I.left h.mem) z t :=
  ⟨h.left, b.high.restrict (I.left_le h.mem) (I.left h.mem).fst_mem⟩

lemma Band.right (b : g.Band I s t) {x} (h : g.Opt I z x) :
    g.Band (I.right h.mem) s z :=
  ⟨b.low.restrict (I.right_le h.mem) (I.right h.mem).snd_mem, h.right⟩

lemma Band.lower (b : g.Band I s t) : exp (K p * s) * I.d g.a ≤ I.d g.b := by
  rw [← sub_nonpos, ← d_obj]
  exact sub_nonpos.mpr (b.low.le I.fst_mem)

lemma Band.upper (b : g.Band I s t) : I.d g.b ≤ exp (K p * t) * I.d g.a := by
  rw [← sub_nonneg, ← d_obj]
  exact sub_nonneg.mpr (b.high.le I.snd_mem)

lemma Band.upper_zero (b : g.Band I s 0) : I.d g.b ≤ I.d g.a := by simpa using b.upper

/-- A perturbation bounded by `e` in score. -/
structure Near (g g' : Game p L) (e : ℝ) : Prop where
  a_lo (J : Seg L) : exp (-e / ρ p) * J.d g.a ≤ J.d g'.a
  a_hi (J : Seg L) : J.d g'.a ≤ exp (e / ρ p) * J.d g.a
  b_lo (J : Seg L) : exp (-e / θ p) * J.d g.b ≤ J.d g'.b
  b_hi (J : Seg L) : J.d g'.b ≤ exp (e / θ p) * J.d g.b

lemma Band.perturb (b : g.Band I s t) {e} (h : Near g g' e) :
    g'.Band I (s-e) (t+e) := by
  constructor
  · refine (opt_snd _ _).mpr fun x hx => ?_
    have hn := (opt_snd _ _).mp b.low x hx
    rw [d_obj, sub_nonpos] at hn ⊢
    refine (mul_le_mul_of_nonneg_left (h.a_hi _) (exp_pos _).le).trans (le_trans ?_ (h.b_lo _))
    rw [← mul_assoc, ← exp_add, show K p * (s-e) + e / ρ p = -e / θ p + K p * s by
        unfold K; ring, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le
  · refine (opt_fst _ _).mpr fun x hx => ?_
    have hn := (opt_fst _ _).mp b.high x hx
    rw [d_obj, sub_nonneg] at hn ⊢
    refine (h.b_hi _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.a_lo _) (exp_pos _).le))
    rw [← mul_assoc, ← exp_add, show K p * (t+e) + -e / ρ p = e / θ p + K p * t by
        unfold K; ring, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le

lemma band_zero (h : g.a = g.b) : g.Band I 0 0 := by
  constructor <;> [rw [opt_snd]; rw [opt_fst]] <;> simp [d_obj, h]

/-- Change of normalization: moving the score origin to r
and scaling both masses by c. -/
structure Rebase (g g' : Game p L) (r c : ℝ) : Prop where
  pos : 0 < c
  a (J : Seg L) : J.d g'.a = c * exp (r / ρ p) * J.d g.a
  b (J : Seg L) : J.d g'.b = c * exp (-r / θ p) * J.d g.b

variable {r c : ℝ}

lemma Rebase.cost (h : Rebase g g' r c) {x} (hx : x ∈ I) (z : ℝ) :
    g'.cost I z x = c * g.cost I (z+r) x := by
  rw [g'.cost_eq _ _ hx, g.cost_eq _ _ hx, h.a, h.b]
  rw [add_div, exp_add, neg_add, add_div, exp_add]
  ring

lemma Rebase.risk (h : Rebase g g' r c) (I) (z : ℝ) :
    g'.risk I z = c * g.risk I (z+r) := by
  apply le_antisymm
  · refine (div_le_iff₀' h.pos).mp (g.le_risk _ fun x hx => (div_le_iff₀' h.pos).mpr ?_)
    rw [← h.cost hx]
    exact g'.risk_le_cost _ _ hx
  · refine g'.le_risk _ fun x hx => ?_
    rw [h.cost hx]
    exact mul_le_mul_of_nonneg_left (g.risk_le_cost _ _ hx) h.pos.le

lemma Rebase.value (h : Rebase g g' r c) (I) : g'.value I = c * g.value I := by
  unfold Game.value
  simp_rw [h.risk, integral_const_mul, integral_add_right_eq_self]

lemma Rebase.opt (h : Rebase g g' r c) {x} (ho : g.Opt I z x) :
    g'.Opt I (z-r) x := by
  refine ⟨ho.mem, fun hy => (g'.cost_cmp I).mp ?_⟩
  rw [h.cost ho.mem, h.cost hy, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left ((g.cost_cmp I).mpr (ho.le hy)) h.pos.le

lemma Band.rebase (b : g.Band I s t) (h : Rebase g g' r c) :
    g'.Band I (s-r) (t-r) := ⟨h.opt b.low, h.opt b.high⟩

lemma lower_test {n v : ℝ} (hn : 0 < n)
    (h : ∀ x (hx : x ∈ I), v ≤ (I.left hx).d g.a + (I.right hx).d g.b / n) :
    v ≤ g.value I / n ^ (θ p) := by
  rw [rpow_def_of_pos hn, le_div_iff₀ (exp_pos _), mul_comm v]
  have htent := integrable_tent p 0 (log n * θ p)
  rw [show exp (log n * θ p) = _ from
      (by simpa using (integral_tent p 0 (log n * θ p)).symm :
        _ = ∫ z, tent p 0 (log n * θ p) z), ← integral_mul_const]
  refine integral_mono (htent.mul_const v) (g.risk_int I) fun z =>
    g.le_risk _ fun x hx => ?_
  refine (mul_le_mul_of_nonneg_left (h x hx) (tent_nn ..)).trans ?_
  rw [g.cost_eq _ _ hx, mul_add, tent, sub_zero]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..)
    ((I.left hx).d_nonneg g.mono_a)) ?_
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (div_nonneg
    ((I.right hx).d_nonneg g.mono_b) hn.le)).trans ?_
  rw [show (log n * θ p - z) / θ p = log n + -z / θ p by
        have := θ_pos p; field_simp; ring,
    exp_add, exp_log hn]
  exact le_of_eq (by field_simp)

lemma value_diag (h : g.a = g.b) : g.value I = I.d g.a := by
  refine le_antisymm (g.value_le I le_rfl (by rw [h])) ?_
  have hi : I.d g.a ≤ g.value I / (1 : ℝ) ^ θ p := by
    apply lower_test one_pos
    simp [h, Seg.d_split]
  simpa using hi

/-- Guessing budget on a subinterval of a bin with upper threshold zero.

Here g' is the auxiliary game against an upper bound. A mass `f` corresponding
to any one hypothesis contributes `Δf / n` to the outgoing increments of g. -/
lemma Band.guess (b : g.Band I s 0) {n : ℝ} (hn : 0 < n) (f : L → ℝ)
    (hf : ∀ U : Seg L, U.d f / n ≤ U.d g.b) (ha : g'.a = g.a)
    (hb : ∀ U : Seg L, U.d f ≤ U.d g'.b)
    {J : Seg L} (hJ : J ≤ I) :
    J.d f / n ≤ g'.value J / n ^ (θ p) + (g.obj 0 J.fst - g.obj 0 I.fst) := by
  rw [← sub_le_iff_le_add]
  refine lower_test hn fun x hx => ?_
  rw [← J.d_split hx f, add_div, add_sub_right_comm, ha]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (hb _) hn.le)
  rw [sub_le_iff_le_add]
  refine (hf _).trans ?_
  have hs := b.high.le (I.mem_mono hJ hx)
  simp only [Seg.d, Seg.left_fst, Seg.left_snd, obj, mul_zero, exp_zero, one_mul] at hs ⊢
  linarith

end OAI.NumberTheory.ShaFiniteness.Thermal.Game
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Game.Band ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Local ===
/-!
## Local error as a budget

Restriction to two sides of a split can only reduce the total
error by lattice sorting.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter

namespace Seg
variable {L : Type*} [Lattice L] (I : Seg L) {x : L}

lemma left_res [IsModularLattice L] (h : x ∈ I) (a) :
    (I.left h).res a = I.res a ⊓ x := by
  rw [res, res, sup_inf_assoc_of_le _ h.1, inf_assoc, inf_eq_right.mpr h.2]
  rfl

lemma right_res (h : x ∈ I) (a) : (I.right h).res a = I.res a ⊔ x := by
  rw [res, res, sup_comm _ x, ← sup_assoc, sup_eq_left.mpr h.1]
  rfl

end Seg

variable {L : Type*} [Lattice L] [BoundedOrder L]
  (v : Val L) (X Y : Track L) (I : Seg L)

/-- Prediction error in a subinterval. -/
def localErr := ∫ z, v.d1 (I.res (X z)) (I.res (Y z))

lemma int_localErr : Integrable fun z => v.d1 (I.res (X z)) (I.res (Y z)) :=
  X.cross Y (fun x y => v.d1 (I.res x) (I.res y)) (by simp) (by simp)

lemma localErr_nn : 0 ≤ localErr v X Y I := integral_nonneg fun _ => v.d1_nonneg ..

@[simp] lemma localErr_top : localErr v X Y ⊤ = error v X Y := by
  simp [localErr, error, Seg.res, Seg.top_fst, Seg.top_snd]

lemma localErr_comm : localErr v X Y I = localErr v Y X I :=
  integral_congr_ae (Eventually.of_forall fun _ => v.d1_comm ..)

lemma localErr_triangle (Z) :
    localErr v X Z I ≤ localErr v X Y I + localErr v Y Z I := by
  unfold localErr
  rw [← integral_add (int_localErr ..) (int_localErr ..)]
  exact integral_mono (int_localErr ..) ((int_localErr ..).add (int_localErr ..))
    fun _ => v.d1_triangle ..

lemma localErr_budget [IsModularLattice L] : Budget (localErr v X Y) where
  nn := localErr_nn v X Y
  split I x h := by
    unfold localErr
    rw [← integral_add (int_localErr ..) (int_localErr ..)]
    refine integral_mono ((int_localErr ..).fun_add (int_localErr ..)) (int_localErr ..) ?_
    intro z
    simp only [I.left_res h, I.right_res h]
    simpa using v.d1_sort (I.res (X z)) x (I.res (Y z)) x

lemma localErr_change {p : Param} {X Y : Track L} (bx : Boxed p X) (by' : Boxed p Y)
    (w : Val L) {b c e : ℝ} (h : ∀ J ≤ I, b * J.d v ≤ J.d w / c + e) :
    b * localErr v X Y I ≤ localErr w X Y I / c + 4 * M p * e := by
  have hi : Integrable ((strip p).indicator fun _ => e) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  rw [localErr, localErr, ← strip_const, ← integral_indicator measurableSet_Icc,
    ← integral_const_mul, ← integral_div, ← integral_add ((int_localErr ..).div_const _) hi]
  refine integral_mono ((int_localErr ..).const_mul _)
    (((int_localErr ..).div_const _).fun_add hi) ?_
  intro z
  dsimp only
  by_cases hz : z ∈ strip p
  · rw [Set.indicator_of_mem hz, Val.d1_eq_sub, Val.d1_eq_sub]
    exact h (Seg.mk (show I.res (X z) ⊓ I.res (Y z) ≤ I.res (X z) ⊔ I.res (Y z)
      from inf_le_left.trans le_sup_left))
      ⟨le_inf (I.res_mem _).1 (I.res_mem _).1, sup_le (I.res_mem _).2 (I.res_mem _).2⟩
  · simp [hz, bx.agree by' hz]

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Local ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Prob ===
/-!
# Bit probability

All predicates are assigned probabilities finitely additively and invariant
under every gate. In particular, every register is uniform and independent
of any predicate on remaining bits.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Function Filter Topology

variable {α β : Type*}

section Frac

lemma frac_congr {p q : α → Prop} (h : ∀ x, p x ↔ q x) : frac p = frac q :=
  congrArg frac (funext fun x => propext (h x))

lemma frac_equiv (e : α ≃ β) (p : β → Prop) : frac (fun x => p (e x)) = frac p := by
  unfold frac
  rw [Nat.card_congr e, Nat.card_congr (e.subtypeEquiv (q := p) fun _ => Iff.rfl)]

lemma frac_nonneg (p : α → Prop) : 0 ≤ frac p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[simp] lemma frac_false : frac (fun _ : α => False) = 0 := by simp [frac]

lemma frac_card [Fintype α] (p : α → Prop) [DecidablePred p] :
    frac p = (Finset.univ.filter p).card / (Fintype.card α : ℝ) := by
  simp [frac, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma frac_sum [Fintype α] (p : α → Prop) [DecidablePred p] :
    frac p = ∑ x, (if p x then 1 else 0) / (Nat.card α : ℝ) := by
  rw [frac_card, ← Finset.sum_div, Finset.sum_boole, Nat.card_eq_fintype_card]

variable [Finite α]

lemma frac_mono {p q : α → Prop} (h : ∀ x, p x → q x) : frac p ≤ frac q := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (Set.inclusion h) (Set.inclusion_injective _))) (Nat.cast_nonneg _)

@[simp] lemma frac_true [Nonempty α] : frac (fun _ : α => True) = 1 := by
  classical
  let := Fintype.ofFinite α
  simp [frac_card, Fintype.card_ne_zero]

lemma frac_le_one [Nonempty α] (p : α → Prop) : frac p ≤ 1 :=
  (frac_mono (q := fun _ => True) (fun _ _ => trivial)).trans_eq frac_true

lemma frac_or {p q : α → Prop} (h : ∀ x, p x → ¬ q x) :
    frac (fun x => p x ∨ q x) = frac p + frac q := by
  classical
  let := Fintype.ofFinite α
  rw [frac_sum, frac_sum, frac_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : p x
  · simp [hp, h x hp]
  · simp [hp]

end Frac

private def cylinder (p : TapeBits → Prop) (I : Finset ℕ) :=
  frac (fun x : I → Bool => p (truncBits x))

variable {p q : TapeBits → Prop}

private lemma tendsto_prob (p : TapeBits → Prop) :
    Tendsto (cylinder p) (Ultrafilter.of atTop).toFilter (𝓝 (prob p)) := by
  apply tendsto_nhds_limUnder
  have h : Set.Icc 0 1 ∈ (Ultrafilter.of atTop).map (cylinder p) := by
    change ∀ᶠ I in (Ultrafilter.of atTop).toFilter, cylinder p I ∈ Set.Icc 0 1
    exact .of_forall fun _ => ⟨frac_nonneg _,frac_le_one _⟩
  obtain ⟨x, -, k⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨x, k⟩

lemma prob_congr (h : ∀ w, p w ↔ q w) : prob p = prob q :=
  congrArg prob (funext fun x => propext (h x))

@[simp] lemma prob_true : prob (fun _ => True) = 1 :=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _ => frac_true.symm))

@[simp] lemma prob_false : prob (fun _ => False) = 0 :=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _ => frac_false.symm))

lemma prob_const (a : Prop) [Decidable a] : prob (fun _ => a) = if a then 1 else 0 := by
  by_cases h : a <;> simp [h]

lemma prob_mono (h : ∀ w, p w → q w) : prob p ≤ prob q :=
  le_of_tendsto_of_tendsto' (tendsto_prob p) (tendsto_prob q)
    fun _ => frac_mono fun _ => h _

lemma prob_nonneg (p : TapeBits → Prop) : 0 ≤ prob p :=
  prob_false ▸ prob_mono (fun _ => False.elim)

lemma prob_le_one (p : TapeBits → Prop) : prob p ≤ 1 :=
  prob_true ▸ prob_mono (fun _ _ => trivial)

lemma prob_or (h : ∀ w, p w → ¬ q w) :
    prob (fun w => p w ∨ q w) = prob p + prob q :=
  tendsto_nhds_unique (tendsto_prob _)
    (((tendsto_prob p).add (tendsto_prob q)).congr' (.of_forall fun _ =>
      (frac_or (fun _ => h _)).symm))

lemma prob_split (p q : TapeBits → Prop) :
    prob (fun w => p w ∧ q w) + prob (fun w => p w ∧ ¬ q w) = prob p := by
  rw [← prob_or (fun _ a b => b.2 a.2)]
  exact prob_congr fun w => by by_cases q w <;> simp [*]

lemma prob_not (p : TapeBits → Prop) : prob (fun w => ¬ p w) = 1 - prob p := by
  rw [eq_sub_iff_add_eq, ← prob_or (fun _ h => h), ← prob_true]
  exact prob_congr fun _ => iff_true_intro (not_or_of_imp (fun h => h))

lemma prob_or_le (p q : TapeBits → Prop) :
    prob (fun w => p w ∨ q w) ≤ prob p + prob q := by
  rw [← prob_split (fun w => p w ∨ q w) p]
  exact add_le_add (prob_mono fun _ h => h.2) (prob_mono fun _ h => h.1.resolve_left h.2)

lemma prob_exists_finset (s : Finset α) (p : α → TapeBits → Prop)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ w, p i w → p j w → i = j) :
    prob (fun w => ∃ i ∈ s, p i w) = ∑ i ∈ s, prob (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi] at *
      rw [prob_or, ih]
      · exact fun _ hj _ hk => h _ (.inr hj) _ (.inr hk)
      · rintro w hw ⟨j,hj,hjw⟩
        exact hi (h j (.inr hj) i (.inl rfl) w hjw hw ▸ hj)

lemma prob_exists [Fintype α] (p : α → TapeBits → Prop)
    (h : ∀ i j w, p i w → p j w → i = j) :
    prob (fun w => ∃ i, p i w) = ∑ i, prob (p i) := by
  simpa using prob_exists_finset Finset.univ p fun _ _ _ _ => h _ _

lemma prob_exists_finset_le (s : Finset α) (p : α → TapeBits → Prop) :
    prob (fun w => ∃ i ∈ s, p i w) ≤ ∑ i ∈ s, prob (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi]
      exact (prob_or_le ..).trans (add_le_add le_rfl ih)

lemma prob_exists_le [Fintype α] (p : α → TapeBits → Prop) :
    prob (fun w => ∃ i, p i w) ≤ ∑ i, prob (p i) := by
  simpa using prob_exists_finset_le Finset.univ p

lemma prob_partition [Fintype α] (r : TapeBits → α) (p : α → TapeBits → Prop) :
    prob (fun w => p (r w) w) = ∑ a, prob (fun w => r w = a ∧ p a w) := by
  rw [← prob_exists _ (fun _ _ _ h k => h.1.symm.trans k.1)]
  simp

lemma Reg.raw_truncBits {I : Finset ℕ} (x : I → Bool) :
    raw I (truncBits x) = x :=
  funext fun i => dite_eq_left i.property

lemma Gate.apply_truncBits {I : Finset ℕ} {g : Gate} (h : g.On I) (x : I → Bool) :
    g (truncBits x) = truncBits ((Reg.raw I).lower h x) := by
  refine (Reg.raw I).eq_of_eq_and_out ?_ ?_
  · rw [Reg.raw_truncBits, ← Reg.lower_apply (Reg.raw I) h, Reg.raw_truncBits]
  · intro i hi
    rw [h.out _ hi]
    change i ∉ I at hi
    simp [truncBits, hi]

lemma prob_gate (p : TapeBits → Prop) (g : Gate) :
    prob (fun w => p (g w)) = prob p := by
  refine tendsto_nhds_unique ((tendsto_prob _).congr' ?_) (tendsto_prob p)
  apply Ultrafilter.of_le atTop
  filter_upwards [eventually_ge_atTop g.bits] with I hI
  have h := g.on_bits.mono (Finset.coe_subset.mpr hI)
  unfold cylinder
  simp_rw [Gate.apply_truncBits h]
  exact frac_equiv _ (fun x => p (truncBits x))

lemma prob_gate_congr (g : Gate) (h : ∀ w, p (g w) ↔ q w) : prob p = prob q :=
  (prob_gate p g).symm.trans (prob_congr h)

lemma prob_uniform_of_symm [Finite α] (r : TapeBits → α) (p : TapeBits → Prop)
    (h : ∀ a b, prob (fun w => r w = a ∧ p w) = prob (fun w => r w = b ∧ p w))
    (a : α) :
    prob (fun w => r w = a ∧ p w) = (Nat.card α : ℝ)⁻¹ * prob p := by
  let := Fintype.ofFinite α
  have : Nonempty α := ⟨a⟩
  rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      prob_partition r (fun _ => p)]
  rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ _ => h _ _

lemma prob_frac_mul [Finite α] (r : TapeBits → α) (p : TapeBits → Prop)
    (h : ∀ a, prob (fun w => r w = a ∧ p w) = (Nat.card α : ℝ)⁻¹ * prob p)
    (q : α → Prop) :
    prob (fun w => q (r w) ∧ p w) = frac q * prob p := by
  classical
  let := Fintype.ofFinite α
  rw [prob_partition r (fun a w => q a ∧ p w), frac_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : q a <;> simp [ha, h]

lemma Balanced.prob_eq_frac {r : TapeBits → α} (h : Balanced r) (q : α → Prop) :
    prob (fun w => q (r w)) = frac q := by
  have := h.finite
  simpa using prob_frac_mul r (fun _ => True) (by simp [h.prob_eq]) q

lemma Reg.prob_eq_and (r : Reg α) (hp : DependsOn p (r.bits : Set ℕ)ᶜ) (a : α) :
    prob (fun w => r w = a ∧ p w) = (Nat.card α : ℝ)⁻¹ * prob p := by
  classical
  have := r.finite
  refine prob_uniform_of_symm r p (fun a b =>
    prob_gate_congr (r.gate (Equiv.swap b a)) fun w => ?_) a
  rw [dep_gate_eq hp (r.gate_on _) disjoint_compl_left, gate_apply,
    ← Equiv.eq_symm_apply]
  simp

lemma Reg.balanced (r : Reg α) : Balanced r where
  isLocal := r.isLocal
  finite := r.finite
  prob_eq a := by simpa using r.prob_eq_and (p := fun _ => True) (fun _ _ _ => rfl) a

lemma prob_and_disjoint {I J : Set ℕ} (lp : Local p) (hp : DependsOn p I)
    (hq : DependsOn q J) (d : Disjoint I J) :
    prob (fun w => p w ∧ q w) = prob p * prob q := by
  obtain ⟨B,hB,bi⟩ := lp.shrink hp
  obtain ⟨P,rfl⟩ := (Reg.raw B).factor hB
  unfold Function.comp
  rw [prob_frac_mul _ _ ((Reg.raw B).prob_eq_and
    (hq.mono (fun _ hj hb => Set.disjoint_left.mp d (bi hb) hj))) P,
    (Reg.raw B).balanced.prob_eq_frac P]

lemma prob_rename (h : Local p) (e : ℕ ↪ ℕ) :
    prob (fun w => p (w ∘ e)) = prob p := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨P,rfl⟩ := (Reg.raw B).factor hB
  exact (((Reg.raw B).rename e).balanced.prob_eq_frac P).trans
    ((Reg.raw B).balanced.prob_eq_frac P).symm

lemma prob_trunc {I : Finset ℕ} (h : DependsOn p I) :
    prob p = frac (fun x : I → Bool => p (truncBits x)) := by
  rw [← (Reg.raw I).balanced.prob_eq_frac]
  exact prob_congr fun _ => (h ((Reg.raw I).eq_iff.mp (Reg.raw_truncBits _).symm)).to_iff

lemma prob_trunc_card {I : Finset ℕ} (h : DependsOn p I) :
    prob p * 2 ^ I.card = Nat.card {x : I → Bool // p (truncBits x)} := by
  rw [prob_trunc h, frac, (Reg.raw I).card_eq, Reg.raw_bits, Nat.cast_pow, Nat.cast_ofNat]
  exact div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)

lemma prob_pos_iff (h : Local p) : 0 < prob p ↔ ∃ w, p w := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨P,rfl⟩ := (Reg.raw B).factor hB
  unfold Function.comp
  rw [(Reg.raw B).balanced.prob_eq_frac P, frac,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr Nat.card_pos),
    Nat.cast_pos, Nat.card_pos_iff, and_iff_left (inferInstanceAs (Finite _)),
    nonempty_subtype, (Reg.raw B).surjective.exists]

lemma prob_zero_iff (h : Local p) : prob p = 0 ↔ ∀ w, ¬ p w := by
  rw [← not_exists, ← prob_pos_iff h, not_lt]
  exact ⟨le_of_eq, fun k => k.antisymm (prob_nonneg p)⟩

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Prob ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Axial ===
/-!
# Splitting off an axis

The Euclidean axis formulas for `Axial`, including the affine laws `len_chord`
and `chord_shift`. Also covers zero-speed axes (all formulas work; then shifts are
trivial). And their interactions with cone arithmetic for `AxialCone`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {X : Type*} [Axial X]

lemma size_sq_shift (x : X) (s : ℝ) :
    size (shift x s) ^ 2 = size x ^ 2 + 2 * s * len x + rate X * s ^ 2 := by
  rw [size, dist_sq_shift, len_zero, sub_zero, dist_origin]

lemma size_sq_anchor (t : ℝ) :
    size (anchor t : X) ^ 2 = rate X * t ^ 2 := by
  rw [anchor, size_sq_shift, size_zero, len_zero]
  ring

lemma pair_shift_left (x y : X) (s : ℝ) :
    pair (shift x s) y = pair x y + s * len y := by
  rw [pair, size_sq_shift, dist_sq_shift, pair]
  ring

lemma pair_shift_right (x y : X) (s : ℝ) :
    pair x (shift y s) = pair x y + s * len x := by
  rw [pair_comm, pair_shift_left, pair_comm]

@[simp] lemma pair_anchor (x : X) (s : ℝ) :
    pair x (anchor s) = s * len x := by
  rw [anchor, pair_shift_right, pair_zero_right, zero_add]

@[simp] lemma pair_anchor_left (s : ℝ) (x : X) :
    pair (anchor s) x = s * len x := by rw [pair_comm, pair_anchor]

lemma size_anchor (t : ℝ) :
    size (anchor t : X) = Real.sqrt (rate X) * |t| := by
  apply (sq_eq_sq₀ (size_nonneg _) (by positivity)).mp
  rw [size_sq_anchor, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]

lemma abs_len_sub (x y : X) :
    |len x - len y| ≤ Real.sqrt (rate X) * dist x y := by
  simpa [size_anchor] using abs_pair_sub_right (anchor 1) x y

lemma abs_len_le (x : X) :
    |len x| ≤ Real.sqrt (rate X) * size x := by
  simpa [dist_origin] using abs_len_sub x 0

lemma axialLen_lipschitz :
    LipschitzWith ⟨_, Real.sqrt_nonneg (rate X)⟩ (len : X → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    exact abs_len_sub x y

instance : ContinuousLen X := ⟨axialLen_lipschitz.continuous⟩

lemma dist_sq_shift_right (x y : X) (s : ℝ) :
    dist x (shift y s) ^ 2 = dist x y ^ 2 + 2 * s * (len y - len x) + rate X * s ^ 2 := by
  rw [dist_comm, dist_sq_shift, dist_comm]

lemma dist_sq_shift_both (x y : X) (s t : ℝ) :
    dist (shift x s) (shift y t) ^ 2 =
      dist x y ^ 2 + 2 * (s - t) * (len x - len y) + rate X * (s - t) ^ 2 := by
  rw [dist_sq_shift, dist_sq_shift_right, len_shift]
  ring

@[simp] lemma dist_shift (x y : X) (s : ℝ) :
    dist (shift x s) (shift y s) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_shift_both]

lemma shift_isometry (s : ℝ) : Isometry (fun x : X => shift x s) :=
  Isometry.of_dist_eq fun x y => dist_shift x y s

lemma dist_shift_left (x y : X) (s : ℝ) : dist (shift x s) y = dist x (shift y (-s)) := by
  rw [← dist_shift _ _ (-s), shift_shift_neg]

lemma dist_shift_self (x : X) (s t : ℝ) :
    dist (shift x s) (shift x t) = Real.sqrt (rate X) * |s - t| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_sq_shift_both, dist_self, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]
  ring

lemma dist_to_shift (x : X) (s : ℝ) :
    dist (shift x s) x = Real.sqrt (rate X) * |s| := by
  simpa using dist_shift_self x s 0

lemma dist_anchor (s t : ℝ) :
    dist (anchor s : X) (anchor t) = Real.sqrt (rate X) * |s - t| :=
  dist_shift_self _ _ _

lemma lipschitz_shift :
    LipschitzWith (1 + ⟨_, Real.sqrt_nonneg (rate X)⟩)
      (fun p : X × ℝ => shift p.1 p.2) := by
  refine LipschitzWith.uncurry (f := shift) (fun s => (shift_isometry s).lipschitzWith) ?_
  exact fun x => .of_dist_le_mul fun s t => by rw [dist_shift_self, Real.dist_eq]; exact le_rfl

lemma continuous_shift :
    Continuous (fun p : X × ℝ => shift p.1 p.2) :=
  lipschitz_shift.continuous

lemma ar_tendsto_shift {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {a : X} {b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => shift (f i) (g i)) l (𝓝 (shift a b)) :=
  tendsto_op AR.shift continuous_shift hf hg

lemma ar_cont_shift {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => shift (f i) (g i)) :=
  continuous_op AR.shift continuous_shift hf hg

lemma continuous_anchor : Continuous (anchor : ℝ → X) :=
  ar_cont_shift continuous_const continuous_id

lemma slope_zero {m b : ℝ} (h : ∀ s : ℝ, s * m ≤ b) : m = 0 := by
  by_contra hm
  have := h ((b + 1) / m)
  rw [div_mul_cancel₀ _ hm] at this
  linarith

/-- Length is affine: test CN against every anchor to force a zero slope. -/
lemma len_chord (x y : X) (t : I) :
    len (chord x y t) = (1 - (t : ℝ)) * len x + t * len y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply slope_zero (b :=
    (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 - (1 - (t : ℝ)) * t * dist x y ^ 2 -
      size (chord x y t) ^ 2)
  intro s
  have h := cn x y t (shift 0 (s / 2))
  simp only [dist_sq_shift, dist_origin_left, len_zero] at h
  linarith

lemma chord_shift (x y : X) (s t : ℝ) (u : I) :
    chord (shift x s) (shift y t) u =
      shift (chord x y u) ((1 - (u : ℝ)) * s + u * t) := by
  symm
  have h₁ := unitInterval.nonneg u
  have h₂ := unitInterval.one_minus_nonneg u
  apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [dist_sq_shift_both, len_chord, mul_pow, dist_sq_shift_both]
  · rw [dist_chord_left]; exact le_of_eq (by ring)
  · rw [dist_chord_right]; exact le_of_eq (by ring)

lemma shift_chord (x y : X) (t : I) (s : ℝ) :
    shift (chord x y t) s = chord (shift x s) (shift y s) t :=
  OAI.NumberTheory.Transcendence.Schanuel.CAT.map_chord (shift_isometry s) x y t

lemma chord_anchor (s t : ℝ) (u : I) :
    chord (anchor s : X) (anchor t) u = anchor ((1 - (u : ℝ)) * s + u * t) := by
  simpa [anchor] using chord_shift (0 : X) 0 s t u

lemma len_halfChord (x y : X) :
    len (halfChord x y) = (len x + len y) / 2 := by
  rw [halfChord_eq, len_chord, coe_halfTime]
  ring

end

section
variable {X : Type*} [AxialCone X]

lemma len_dil {t : ℝ} (ht : 0 ≤ t) (x : X) : len (dil t x) = t * len x := by
  simpa using pair_dil_left ht x (anchor 1)

lemma dil_shift {t : ℝ} (ht : 0 ≤ t) (x : X) (s : ℝ) :
    dil t (shift x s) = shift (dil t x) (t * s) := by
  apply pair_ext
  intro z
  rw [pair_dil_left ht, pair_shift_left, pair_shift_left, pair_dil_left ht]
  ring

lemma dil_anchor {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    dil t (anchor s : X) = anchor (t * s) := by
  simp [anchor, dil_shift ht]

@[simp] lemma len_cadd (x y : X) : len (cadd x y) = len x + len y := by
  rw [cadd, len_dil (by norm_num), len_halfChord]
  ring

lemma cadd_shift (x y : X) (s t : ℝ) :
    cadd (shift x s) (shift y t) = shift (cadd x y) (s + t) := by
  rw [cadd_eq, chord_shift, dil_shift (by norm_num), cadd_eq, coe_halfTime]
  congr 1
  ring

lemma cadd_shift_left (x y : X) (s : ℝ) : cadd (shift x s) y = shift (cadd x y) s := by
  simpa using cadd_shift x y s 0

lemma cadd_shift_right (x y : X) (s : ℝ) : cadd x (shift y s) = shift (cadd x y) s := by
  simpa using cadd_shift x y 0 s

@[simp] lemma cadd_anchor (x : X) (s : ℝ) : cadd x (anchor s) = shift x s := by
  rw [anchor, cadd_shift_right, cadd_zero]

@[simp] lemma anchor_cadd (s : ℝ) (x : X) : cadd (anchor s) x = shift x s := by
  rw [cadd_comm, cadd_anchor]

end
end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Axial ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.ConvexCost ===
/-!
# Convex minimization on CAT(0) spaces

For a convex l.s.c. cost (values in `WithTop ℝ`): minimizing after adding half
squared distance to origin, with quadratic gap inequality, by strong convexity
(`GeoConvex.hn`, `IsHN.quad`). See `ConeCost` for the next step.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X] {f g : X → WithTop ℝ}

lemma GeoConvex.bound (hf : GeoConvex f) {x y : X} {a b : ℝ}
    (hx : f x ≤ a) (hy : f y ≤ b) (t : I) :
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ) := by
  rw [WithTop.coe_add, WithTop.coe_mul, WithTop.coe_mul]
  exact (hf x y t).trans (add_le_add (WT.mul_le (sub_nonneg.mpr t.property.2) hx)
    (WT.mul_le t.property.1 hy))

/-- Convexity by testing the real epigraph. -/
lemma GeoConvex.of_bound
    (h : ∀ {x y : X} {a b : ℝ}, f x ≤ a → f y ≤ b → ∀ t : I,
      f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ)) :
    GeoConvex f := by
  intro x y t
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t 1 with rfl | hs
  · simp
  cases hx : f x with
  | top =>
    rw [WithTop.mul_top (show (↑(1 - (t : ℝ) : ℝ) : WithTop ℝ) ≠ 0 by
      intro e
      exact hs (Subtype.ext (sub_eq_zero.mp (WithTop.coe_inj.mp e)).symm)), WithTop.top_add]
    exact le_top
  | coe a =>
    cases hy : f y with
    | top =>
      rw [WithTop.mul_top (by simpa using ht), WithTop.add_top]
      exact le_top
    | coe b =>
      rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add]
      exact h hx.le hy.le t

lemma geoConvex_coe {f : X → ℝ} : GeoConvex (fun x => ↑(f x)) ↔
    ∀ x y (t : I), f (chord x y t) ≤ (1 - (t : ℝ)) * f x + t * f y := by
  simp only [GeoConvex, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]

lemma GeoConvex.level (hf : GeoConvex f) (a : WithTop ℝ) :
    Geoconvex {x | f x ≤ a} := by
  intro x hx y hy t
  change f _ ≤ a
  cases a with
  | top => exact le_top
  | coe a =>
    exact (hf.bound hx hy t).trans (WithTop.coe_le_coe.mpr (by linarith))

lemma GeoConvex.add (hf : GeoConvex f) (hg : GeoConvex g) :
    GeoConvex (fun x => f x + g x) := by
  intro x y t
  rw [WT.mul_add, WT.mul_add, add_add_add_comm]
  exact add_le_add (hf ..) (hg ..)

lemma GeoConvex.mul (hf : GeoConvex f) {c : ℝ} (hc : 0 ≤ c) :
    GeoConvex (fun x => ↑c * f x) := by
  intro x y t
  apply (WT.mul_le hc (hf x y t)).trans
  rw [WT.mul_add, mul_left_comm, mul_left_comm _ _ (f y)]

/-- 1-strong convexity. -/
def StrongCost (f : X → WithTop ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃a b : ℝ⦄, f x ≤ a → f y ≤ b → ∀ t : I,
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b - (1 - (t : ℝ)) * t * dist x y ^ 2 / 2 : ℝ)

lemma GeoConvex.strong_add_dist (hf : GeoConvex f) (z : X) :
    StrongCost (fun x => f x + ↑(dist x z ^ 2 / 2 : ℝ)) := by
  intro x y a b hx hy t
  rw [WT.slide_le, ← WithTop.coe_add] at hx hy ⊢
  apply (hf.bound hx hy t).trans
  rw [WithTop.coe_le_coe, dist_comm x z, dist_comm y z, dist_comm _ z]
  linarith [cn x y t z]

lemma GeoConvex.strong_objective (hf : GeoConvex f) : StrongCost (objective f) :=
  hf.strong_add_dist 0

lemma lsc_objective (hf : LowerSemicontinuous f) : LowerSemicontinuous (objective f) :=
  hf.add (WithTop.continuous_coe.comp (continuous_size.pow 2 |>.div_const 2)).lowerSemicontinuous

namespace StrongCost

/-- Quadratic lower bound: apply strong convexity and let `t → 0+`. -/
lemma quad (hf : StrongCost f) {x : X} (hx : ∀ y, f x ≤ f y) (y : X) :
    f x + ↑(dist x y ^ 2 / 2 : ℝ) ≤ f y := by
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (((hx y).trans_eq hb).trans_lt
      (WithTop.coe_lt_top _)).ne
    rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe]
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have g : Tendsto (fun t : ℝ => a + (1 - t) * (dist x y ^ 2 / 2))
        (𝓝[>] 0) (𝓝 (a + dist x y ^ 2 / 2)) := by
      simpa using (((h.const_sub 1).mul_const (dist x y ^ 2 / 2)).const_add a)
    apply le_of_tendsto g
    filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const zero_lt_one] with t ht ht'
    change 0 < t at ht
    have w := WithTop.coe_le_coe.mp ((ha.le.trans (hx _)).trans
      (hf ha.ge hb.le ⟨t, ht.le, ht'.le⟩))
    dsimp at w
    rw [← mul_le_mul_iff_right₀ ht]
    linarith

lemma unique (hf : StrongCost f) {x y : X} (hx : ∀ z, f x ≤ f z)
    (hy : f y ≤ f x) (hx' : f x ≠ ⊤) : x = y := by
  have h : (↑(dist x y ^ 2 / 2 : ℝ) : WithTop ℝ) ≤ 0 :=
    (WithTop.add_le_add_iff_left hx').mp (by rw [add_zero]; exact (hf.quad hx y).trans hy)
  have g := WithTop.coe_le_coe.mp (show _ ≤ (↑(0 : ℝ) : WithTop ℝ) from h)
  exact dist_le_zero.mp (by nlinarith)

/-- A local lower bound around a point of finite cost gives a global lower bound,
by strong convexity (test on chord from `x` to `y` with `t` on inverse distance scale). -/
lemma bounded (hf : StrongCost f) (hl : LowerSemicontinuous f) {x : X} {a : ℝ}
    (ha : f x = a) :
    ∃ c : ℝ, ∀ y, (c : WithTop ℝ) ≤ f y := by
  have h₀ : (↑(a - 1 : ℝ) : WithTop ℝ) < f x := ha.ge.trans_lt' (WithTop.coe_lt_coe.mpr
    (by linarith))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hl x _ h₀)
  let k := r⁻¹
  have hk : 0 < k := inv_pos.mpr hr
  refine ⟨a - 2 - k ^ 2, fun y => ?_⟩
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    let t := (2 + k * dist x y)⁻¹
    have hd := mul_nonneg hk.le (dist_nonneg (x := x) (y := y))
    have hp : 0 < 2 + k * dist x y := by linarith
    have ht : 0 < t := inv_pos.mpr hp
    have he : t * (2 + k * dist x y) = 1 := inv_mul_cancel₀ hp.ne'
    have ht' : t ≤ 1 / 2 := by nlinarith
    let u : I := ⟨t, ht.le, by linarith⟩
    have hm : dist (chord x y u) x < r := by
      rw [dist_chord_left, ← mul_lt_mul_iff_right₀ hk,
        show k * r = 1 from inv_mul_cancel₀ hr.ne']
      change k * (t * _) < _
      linarith
    have w := WithTop.coe_le_coe.mp ((h hm).le.trans (hf ha.le hb.le u))
    change a - 1 ≤ (1 - t) * a + t * b - (1 - t) * t * dist x y ^ 2 / 2 at w
    rw [WithTop.coe_le_coe, ← mul_le_mul_iff_right₀ ht]
    linarith [mul_le_mul_of_nonneg_right ht' (mul_nonneg ht.le (sq_nonneg (dist x y))),
      mul_nonneg ht.le (sq_nonneg (k - dist x y / 2))]

/-- Minimum attained (including for improper cost). -/
lemma exists_min (hf : StrongCost f) (hl : LowerSemicontinuous f) :
    ∃ x, ∀ y, f x ≤ f y := by
  let S := {a : ℝ | ∃ x, f x ≤ a}
  by_cases h : ∃ x, f x ≠ ⊤
  · obtain ⟨x, hx⟩ := h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
    obtain ⟨c, hc⟩ := hf.bounded hl ha.symm
    have hb : BddBelow S := ⟨c, by
      rintro _ ⟨y, hy⟩
      exact WithTop.coe_le_coe.mp ((hc y).trans hy)⟩
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_tendsto_sInf (S := S) ⟨a, x, ha.ge⟩ hb
    change ∀ n, ∃ x, f x ≤ ↑(u n) at hu'
    choose z hz using hu'
    have hc : CauchySeq z := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hu.eventually_lt_const (lt_add_of_pos_right (sInf S)
          (show 0 < ε ^ 2 / 8 by positivity)))
      refine ⟨N, fun i hi j hj => ?_⟩
      have w := csInf_le hb (show _ ∈ S from ⟨_, hf (hz i) (hz j) halfTime⟩)
      rw [coe_halfTime] at w
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [hN i hi, hN j hj])
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
    have he : f p ≤ ↑(sInf S) := hl.isClosed_epigraph.mem_of_tendsto
      (hp.prodMk_nhds (WT.ar_tendsto_wt hu)) (.of_forall hz)
    exact ⟨p, fun y => WT.upper fun b hy =>
      he.trans (WithTop.coe_le_coe.mpr (csInf_le hb ⟨y, hy.le⟩))⟩
  · push Not at h
    exact ⟨0, fun y => by rw [h y]; exact le_top⟩

end StrongCost

lemma GeoConvex.hn (hf : GeoConvex f) (hl : LowerSemicontinuous f) :
    IsHN f (hn f) := by
  have h : ∃ x, IsHN f x := hf.strong_objective.exists_min (lsc_objective hl)
  rw [AR.hn, dite_eq_left h]
  exact h.choose_spec

lemma IsHN.quad {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    objective f p + ↑(dist p x ^ 2 / 2 : ℝ) ≤ objective f x :=
  hf.strong_objective.quad hp x

lemma IsHN.support_rel {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    f p + ↑(size p ^ 2 - pair p x : ℝ) ≤ f x := by
  have h := hp.quad hf x
  rw [objective, objective, WT.le_slide, add_assoc, add_assoc, ← WithTop.coe_add,
    ← WithTop.coe_add, dist_sq_eq] at h
  convert h using 1
  congr 2
  ring

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.ConvexCost ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Balanced ===
/-!
# Uniform readings and recoding
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

variable {α β : Type*} {I J : Set ℕ} {r s : TapeBits → α}

lemma exists_gate_on_of_law
    (lr : Local r) (ls : Local s) (dr : DependsOn r I) (ds : DependsOn s I)
    (h : ∀ a, prob (fun w => r w = a) = prob (fun w => s w = a)) :
    ∃ g : Gate, g.On I ∧ ∀ w, r (g w) = s w := by
  obtain ⟨B,d,bi⟩ := (lr.prod ls).shrink (dep_prod dr ds)
  let q := Reg.raw B
  obtain ⟨u,he⟩ := q.factor d
  let R := fun b => (u b).1
  let S := fun b => (u b).2
  have er (w) : r w = R (q w) := congrArg Prod.fst (congrFun he w)
  have es (w) : s w = S (q w) := congrArg Prod.snd (congrFun he w)
  have card (a) : Nat.card {b // S b = a} = Nat.card {b // R b = a} := by
    specialize h a
    simp_rw [er, es] at h
    rw [q.balanced.prob_eq_frac (fun b => R b = a),
      q.balanced.prob_eq_frac (fun b => S b = a), frac, frac,
      div_left_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
    exact Nat.cast_injective h.symm
  let e := fun a => (Finite.card_eq.mp (card a)).some

  refine ⟨q.gate (Equiv.ofFiberEquiv e), (q.gate_on _).mono bi, fun w => ?_⟩
  rw [er, es, Reg.gate_apply, Equiv.ofFiberEquiv_map e]

lemma exists_gate_of_law (lr : Local r) (ls : Local s)
    (h : ∀ a, prob (fun w => r w = a) = prob (fun w => s w = a)) :
    ∃ g : Gate, ∀ w, r (g w) = s w := by
  obtain ⟨g, -, e⟩ := exists_gate_on_of_law lr ls (dependsOn_univ _) (dependsOn_univ _) h
  exact ⟨g,e⟩

namespace Balanced

variable (hr : Balanced r)
include hr

lemma exists_gate_on (hs : Balanced s) (dr : DependsOn r I) (ds : DependsOn s I) :
    ∃ g : Gate, g.On I ∧ ∀ w, r (g w) = s w :=
  exists_gate_on_of_law hr.isLocal hs.isLocal dr ds fun _ =>
    (hr.prob_eq _).trans (hs.prob_eq _).symm

lemma exists_gate (hs : Balanced s) : ∃ g : Gate, ∀ w, r (g w) = s w :=
  exists_gate_of_law hr.isLocal hs.isLocal fun _ => (hr.prob_eq _).trans (hs.prob_eq _).symm

omit hr in
lemma nonempty (_ : Balanced r) : Nonempty α := ⟨r default⟩

lemma card_pos : 0 < Nat.card α := Nat.card_pos_iff.mpr ⟨hr.nonempty, hr.finite⟩

lemma surjective : Function.Surjective r := fun a =>
  (prob_pos_iff (Local.map hr.isLocal (· = a))).mp
    (by rw [hr.prob_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr hr.card_pos))

lemma dvd_card {B : Finset ℕ} (d : DependsOn r B) : Nat.card α ∣ 2 ^ B.card := by
  have h := prob_trunc_card (dep_map d (· = r default))
  rw [hr.prob_eq, inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hr.card_pos.ne')] at h
  refine ⟨Nat.card {x : B → Bool // r (truncBits x) = r default}, ?_⟩
  exact_mod_cast h

lemma card_pow_two : ∃ n, Nat.card α = 2 ^ n := by
  obtain ⟨_,h⟩ := hr.isLocal
  obtain ⟨n,-,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hr.dvd_card h)
  exact ⟨n,e⟩

lemma exists_reg (d : DependsOn r I) : ∃ q : Reg α, ↑q.bits ⊆ I := by
  obtain ⟨B,dB,hB⟩ := hr.isLocal.shrink d
  obtain ⟨n,hn,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hr.dvd_card dB)
  obtain ⟨C,-,hc,rfl⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset B) (by simp) hn
  obtain ⟨q,rfl⟩ := Reg.exists_bits C e
  exact ⟨q,(Finset.coe_subset.mpr hc).trans hB⟩

lemma exists_reg_fresh (B : Finset ℕ) : ∃ q : Reg α, Disjoint q.bits B := by
  obtain ⟨_,e⟩ := hr.card_pow_two
  exact Reg.exists_disjoint e B

lemma gate (g : Gate) : Balanced (fun w => r (g w)) where
  isLocal := hr.isLocal.gate _
  finite := hr.finite
  prob_eq a := (prob_gate (fun w => r w = a) g).trans (hr.prob_eq a)

lemma rename (e : ℕ ↪ ℕ) : Balanced (fun w => r (w ∘ e)) where
  isLocal := hr.isLocal.rename _
  finite := hr.finite
  prob_eq a := (prob_rename (Local.map hr.isLocal (· = a)) e).trans (hr.prob_eq a)

lemma equiv (e : α ≃ β) : Balanced (fun w => e (r w)) where
  isLocal := hr.isLocal.map e
  finite := letI := hr.finite; Finite.of_equiv α e
  prob_eq b := by
    simp_rw [← e.eq_symm_apply]
    rw [hr.prob_eq, Nat.card_congr e]

lemma map_of_balanced (f : α → β) (hs : Balanced s)
    (h : Balanced (fun w => f (s w))) : Balanced (fun w => f (r w)) := by
  obtain ⟨g,e⟩ := hs.exists_gate hr
  simp_rw [← e]
  exact h.gate g

lemma prod {u : TapeBits → β} (hu : Balanced u)
    (dr : DependsOn r I) (du : DependsOn u J) (d : Disjoint I J) :
    Balanced (fun w => (r w, u w)) where
  isLocal := hr.isLocal.prod hu.isLocal
  finite := letI := hr.finite; letI := hu.finite; inferInstance
  prob_eq := by
    rintro ⟨a,b⟩
    simp only [Prod.mk.injEq]
    rw [prob_and_disjoint (Local.map hr.isLocal (· = a)) (dep_map dr (· = a)) (dep_map du (· = b)) d,
      hr.prob_eq, hu.prob_eq, Nat.card_prod, Nat.cast_mul, mul_inv]

end Balanced

lemma balanced_of_prob_constant [Finite α] (lr : Local r)
    (h : ∀ a b, prob (fun w => r w = a) = prob (fun w => r w = b)) :
    Balanced r where
  isLocal := lr
  finite := inferInstance
  prob_eq a := by
    simpa using prob_uniform_of_symm r (fun _ => True) (by simpa using h) a

lemma balanced_subsingleton [Subsingleton α] (r : TapeBits → α) :
    Balanced r :=
  balanced_of_prob_constant ⟨∅, fun _ _ _ => Subsingleton.elim ..⟩
    fun a b => by rw [Subsingleton.elim a b]

lemma balanced_bit (i : ℕ) : Balanced (fun w => w i) :=
  (Reg.bit i).balanced

namespace Balanced

lemma map (hr : Balanced r) (f : α → β) (h : ∀ b c,
    Nat.card {a // f a = b} = Nat.card {a // f a = c}) : Balanced (fun w => f (r w)) := by
  have := hr.finite
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨e⟩ := Finite.card_eq.mp (h (f (r default)) b)
    exact ⟨_,(e ⟨_,rfl⟩).property⟩
  have := Finite.of_surjective _ onto
  refine balanced_of_prob_constant (hr.isLocal.map f) fun b c => ?_
  rw [hr.prob_eq_frac (fun a => f a = b), hr.prob_eq_frac (fun a => f a = c),
    frac, frac, h b c]

lemma map_symm (hr : Balanced r) (f : α → β)
    (h : ∀ b c, ∃ e : Equiv.Perm α, ∀ a, f a = b ↔ f (e a) = c) :
    Balanced (fun w => f (r w)) := by
  refine hr.map f fun b c => ?_
  obtain ⟨e,he⟩ := h b c
  exact Nat.card_congr (e.subtypeEquiv he)

lemma fst {u : TapeBits → α × β} (hu : Balanced u) :
    Balanced (fun w => (u w).1) := by
  classical
  exact hu.map_symm Prod.fst fun b c =>
    ⟨Equiv.prodCongr (Equiv.swap b c) (Equiv.refl _), fun a => by
      change a.1 = b ↔ (Equiv.swap b c) a.1 = c
      rw [← Equiv.eq_symm_apply]
      simp⟩

lemma snd {u : TapeBits → α × β} (hu : Balanced u) :
    Balanced (fun w => (u w).2) :=
  (hu.equiv (Equiv.prodComm ..)).fst

lemma apply {γ : α → Type*} {u : TapeBits → ∀ i, γ i} (hu : Balanced u) (i : α) :
    Balanced (fun w => u w i) := by
  classical
  refine hu.map_symm (fun f => f i) fun b c => ?_
  let e := Function.update (fun j => Equiv.refl (γ j)) i (Equiv.swap b c)
  exact ⟨Equiv.piCongrRight e, fun f => by
    change f i = b ↔ e i (f i) = c
    rw [← Equiv.eq_symm_apply]; simp [e]⟩

end Balanced

lemma prob_forall_finset {p : α → TapeBits → Prop} (lp : ∀ i, Local (p i))
    {B : α → Set ℕ} (dp : ∀ i, DependsOn (p i) (B i))
    (d : Pairwise (fun i j => Disjoint (B i) (B j))) (t : Finset α) :
    prob (fun w => ∀ i ∈ t, p i w) = ∏ i ∈ t, prob (p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      simp only [Finset.forall_mem_insert, Finset.prod_insert hi]
      rw [← ih]
      refine prob_and_disjoint (lp i) (dp i) ?_ disjoint_compl_right
      intro x y e
      apply propext
      refine forall_congr' fun j => imp_congr_ctx Iff.rfl fun hj => ?_
      have ne : i ≠ j := by rintro rfl; contradiction
      exact (dp j fun _ hk => e _ fun h => Set.disjoint_left.mp (d ne) h hk).to_iff

namespace Balanced

lemma pi [Finite α] {γ : α → Type*} {u : ∀ i, TapeBits → γ i}
    (h : ∀ i, Balanced (u i)) {B : α → Set ℕ}
    (hu : ∀ i, DependsOn (u i) (B i)) (d : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Balanced (fun w i => u i w) where
  isLocal := Local.pi fun i => (h i).isLocal
  finite := by have hf (i) := (h i).finite; infer_instance
  prob_eq a := by
    let := Fintype.ofFinite α
    have k := prob_forall_finset (fun i => (h i).isLocal.map (· = a i))
      (fun i => dep_map (hu i) (· = a i)) d Finset.univ
    simp only [Finset.mem_univ, forall_true_left] at k
    simp_rw [funext_iff]
    rw [k, Nat.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => (h i).prob_eq _

lemma fiber_card {f : α → β} (hr : Balanced r)
    (h : Balanced (fun w => f (r w))) (b : β) :
    Nat.card {a // f a = b} * Nat.card β = Nat.card α := by
  have k := h.prob_eq b
  rw [hr.prob_eq_frac (fun a => f a = b), frac, ← one_div,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hr.card_pos.ne')
      (Nat.cast_ne_zero.mpr h.card_pos.ne'), one_mul] at k
  exact_mod_cast k

lemma eq_of_finer {u : TapeBits → β} (hr : Balanced r) (hu : Balanced u)
    (h : ∀ x y, r x = r y → u x = u y) :
    ∃ e : α ≃ β × Fin (Nat.card α / Nat.card β), ∀ w, (e (r w)).1 = u w := by
  have ne := hu.nonempty
  have := hr.finite
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff _).mp
    (show Function.FactorsThrough u r from fun x y => h x y)
  have card (b : β) : Nat.card {a // f a = b} = Nat.card (Fin (Nat.card α / Nat.card β)) := by
    rw [Nat.card_fin, ← hr.fiber_card hu b, Nat.mul_div_cancel _ hu.card_pos]
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun b => (Finite.card_eq.mp (card b)).some).trans
      (Equiv.sigmaEquivProd ..)), fun _ => rfl⟩

end Balanced
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Balanced ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
