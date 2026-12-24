import Mathlib
import Conjectures.Bsd.ClosureExportShaPackA
import Conjectures.Bsd.ClosureShaThermalPacking

/-!
Adapted from OpenAI/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
under lean/OAI/NumberTheory/ShaFiniteness.
SPDX-License-Identifier: Apache-2.0. See lean/LICENSE in the upstream repository.
Each section names its source module. This version works directly with
the approved register, meter and tensor interfaces.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.ShaPackA


/- Flags/Reg -/
namespace OAI.NumberTheory.ShaFiniteness

namespace Reg
variable {α β : Type*} (r : Reg α)

lemma dep : DependsOn r r.bits :=
  fun _ _ h => congrArg r.code (funext fun i => h i i.prop)

theorem eq_iff {x y : TapeBits} : r x = r y ↔ Agree r.bits x y :=
  ⟨fun e i hi => congrFun (r.code.injective e) ⟨i, hi⟩, fun h => r.dep h⟩

@[simp] theorem put_apply (w : TapeBits) (a : α) : r (r.put w a) = a := by
  apply r.code.eq_symm_apply.mp
  funext i
  exact dite_eq_left i.property

theorem put_out (w : TapeBits) (a : α) {i : ℕ} (hi : i ∉ r.bits) : r.put w a i = w i :=
  dite_eq_right hi

theorem eq_of_eq_and_out {x y : TapeBits} (e : r x = r y)
    (out : ∀ i ∉ r.bits, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ r.bits
  · exact r.eq_iff.mp e i hi
  · exact out i hi

theorem put_disjoint {s : Reg β} (h : Disjoint r.bits s.bits) (w : TapeBits) (b : β) :
    r (s.put w b) = r w :=
  r.dep (fun _ hi => s.put_out _ _ (Finset.disjoint_left.mp h hi))

theorem surjective : Function.Surjective r :=
  fun a => ⟨_, r.put_apply (fun _ => false) a⟩

include r in
theorem finite : Finite α := Finite.of_equiv _ r.code

theorem card_eq : Nat.card α = 2 ^ r.bits.card := by
  rw [← Nat.card_congr r.code, Nat.card_fun]
  simp

theorem isLocal : Local r := ⟨_, r.dep⟩

theorem bits_subset {I : Set ℕ} (h : DependsOn r I) : ↑r.bits ⊆ I := by
  classical
  let x : TapeBits := fun _ => false
  let y : TapeBits := fun i => if i ∈ I then false else true
  have h' : r x = r y := h (fun _ hi => (ite_eq_left hi).symm)
  intro i hi
  simpa [x, y] using (r.eq_iff.mp h' i hi).symm

theorem ext {r s : Reg α} (h : ∀ w, r w = s w) : r = s := by
  have hb : r.bits = s.bits := Finset.coe_injective (Set.Subset.antisymm
    (r.bits_subset (funext h ▸ s.dep))
    (s.bits_subset ((funext h).symm ▸ r.dep)))
  obtain ⟨b, c⟩ := r
  obtain ⟨d, k⟩ := s
  change b = d at hb
  subst d
  congr
  apply Equiv.ext; intro x
  have e : (fun i : b => truncBits x i) = x := funext fun i => dite_eq_left i.property
  rw [← e]
  exact h _

theorem based (f : α → α) : Based (fun w => r.put w (f (r w))) r.bits where
  out w _ hi := r.put_out w _ hi
  agree x y h := r.eq_iff.mp (by rw [put_apply, put_apply, r.eq_iff.mpr h])

theorem gate_eq (g : Equiv.Perm α) (w : TapeBits) : r.gate g w = r.put w (g (r w)) := rfl

theorem gate_on (g : Equiv.Perm α) : (r.gate g).On r.bits := r.based g

@[simp] theorem gate_apply (g : Equiv.Perm α) (w : TapeBits) : r (r.gate g w) = g (r w) :=
  r.put_apply ..

@[simp] theorem gate_inv_apply (g : Equiv.Perm α) (w : TapeBits) :
    r ((r.gate g)⁻¹ w) = g⁻¹ (r w) := r.put_apply ..

@[simp] theorem raw_bits (I : Finset ℕ) : (raw I).bits = I := rfl

@[simp] theorem raw_apply (I : Finset ℕ) (w : TapeBits) :
    raw I w = (fun i : I => w i) := rfl

@[simp] theorem relabel_bits (e : α ≃ β) : (r.relabel e).bits = r.bits := rfl

@[simp] theorem relabel_apply (e : α ≃ β) (w : TapeBits) : r.relabel e w = e (r w) := rfl

@[simp] theorem bit_bits (i : ℕ) : (bit i).bits = {i} := rfl

@[simp] theorem bit_apply (i : ℕ) (w : TapeBits) : bit i w = w i := rfl

@[simp] theorem rename_bits (e : ℕ ↪ ℕ) : (r.rename e).bits = r.bits.map e := rfl

@[simp] theorem rename_apply (e : ℕ ↪ ℕ) (w : TapeBits) :
    r.rename e w = r (w ∘ e) := rfl

variable (s : Reg β)

@[simp] theorem prod_bits (h : Disjoint r.bits s.bits) :
    (r.prod s h).bits = r.bits ∪ s.bits := rfl

@[simp] theorem prod_apply (h : Disjoint r.bits s.bits) (w : TapeBits) :
    r.prod s h w = (r w, s w) := rfl

section
variable {ι : Type*} [Fintype ι] {γ : ι → Type*} (q : ∀ i, Reg (γ i))
  (h : Pairwise (fun i j => Disjoint (q i).bits (q j).bits))

include h in
def pi : Reg (∀ i, γ i) :=
  let f : ((i : ι) × (q i).bits) ≃ ↥(Finset.univ.biUnion fun i => (q i).bits) :=
    Equiv.ofBijective (fun p => ⟨p.2, Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, p.2.prop⟩⟩) <| by
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ e
        have e' : x.val = y.val := by exact (congrArg Subtype.val e)
        have hij : i = j := by
          by_contra ne
          exact (Finset.disjoint_left.mp (h ne) x.prop) (e'.symm ▸ y.prop)
        subst j
        cases Subtype.ext e'
        rfl
      · rintro ⟨z, hz⟩
        obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hz
        exact ⟨⟨i, z, hi⟩, rfl⟩
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans <|
      (Equiv.piCurry _).trans <|
      Equiv.piCongrRight (fun i => (q i).code)⟩

@[simp] theorem pi_bits : (pi q h).bits = Finset.univ.biUnion fun i => (q i).bits := rfl

@[simp] theorem pi_apply (w : TapeBits) : pi q h w = (fun i => q i w) := rfl

end

theorem exists_bits (I : Finset ℕ) (h : Nat.card α = 2 ^ I.card) :
    ∃ r : Reg α, r.bits = I := by
  have : 0 < Nat.card α := h.symm ▸ Nat.two_pow_pos _
  have := (Nat.card_pos_iff.mp this).2
  obtain ⟨e⟩ := Finite.card_eq.mp ((raw I).card_eq.trans h.symm)
  exact ⟨⟨I,e⟩,rfl⟩

theorem exists_subset {n : ℕ} (h : Nat.card α = 2 ^ n) {I : Set ℕ} (hI : I.Infinite) :
    ∃ r : Reg α, ↑r.bits ⊆ I := by
  obtain ⟨J, sub, rfl⟩ := hI.exists_subset_card_eq n
  obtain ⟨r,rfl⟩ := exists_bits J h
  exact ⟨r, sub⟩

theorem exists_disjoint {n : ℕ} (h : Nat.card α = 2 ^ n) (I : Finset ℕ) :
    ∃ r : Reg α, Disjoint r.bits I := by
  obtain ⟨r, hr⟩ := exists_subset h I.finite_toSet.infinite_compl
  exact ⟨r, Finset.disjoint_left.mpr (fun _ hi => hr hi)⟩

end Reg
end OAI.NumberTheory.ShaFiniteness

/- Flags/GateTools -/
section
open Set

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {I J : Set ℕ}

theorem DependsOn.map (h : DependsOn r I) (f : α → β) :
    DependsOn (fun x => f (r x)) I := fun _ _ e => congrArg f (h e)

theorem DependsOn.prod (h : DependsOn r I) (k : DependsOn s I) :
    DependsOn (fun x => (r x, s x)) I := fun _ _ e => Prod.ext (h e) (k e)

theorem DependsOn.rename (h : DependsOn r I) (f : ℕ → ℕ) :
    DependsOn (fun x => r (x ∘ f)) (f '' I) :=
  fun _ _ e => h (fun i hi => e _ ⟨i, hi, rfl⟩)

theorem DependsOn.gate {g : Gate} (h : DependsOn r I) (k : g.On I) :
    DependsOn (fun x => r (g x)) I :=
  fun _ _ e => h (k.agree e)
theorem DependsOn.gate_eq {g : Gate} (h : DependsOn r I) (k : g.On J)
    (d : Disjoint I J) (x : TapeBits) : r (g x) = r x :=
  h (k.disjoint d.symm x)

end

namespace OAI.NumberTheory.ShaFiniteness
open Set

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {I J : Set ℕ}

namespace Local

theorem minimal (h : Local r) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ∀ I, DependsOn r I → ↑B ⊆ I :=
  exists_min_bits h fun _ _ => inter_support

theorem shrink (h : Local r) (k : DependsOn r I) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ↑B ⊆ I := by
  obtain ⟨B, hB, hmin⟩ := h.minimal
  exact ⟨B,hB,hmin I k⟩

theorem const (a : α) : Local (fun _ => a) := ⟨∅, fun _ _ _ => rfl⟩

theorem map (h : Local r) (f : α → β) : Local (fun x => f (r x)) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.map f⟩

theorem prod (h : Local r) (k : Local s) : Local (fun x => (r x, s x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := k
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact (h.mono subset_union_left).prod (k.mono subset_union_right)

theorem rename (h : Local r) (f : ℕ → ℕ) : Local (fun x => r (x ∘ f)) := by
  obtain ⟨I,h⟩ := h
  exact ⟨I.image f, by rw [Finset.coe_image]; exact h.rename _⟩

theorem pi [Finite α] {γ : α → Type*} {f : ∀ i, TapeBits → γ i} (h : ∀ i, Local (f i)) :
    Local (fun x i => f i x) := by
  have := Fintype.ofFinite α
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun _ _ e => funext fun i =>
    hI i fun j hj => e j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hj⟩)⟩

theorem gate (h : Local r) (g : Gate) : Local (fun x => r (g x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := g.finite
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact fun _ _ e => h.mono subset_union_left ((k.mono subset_union_right).agree e)

end Local
namespace Reg

variable (q : Reg α) {g : Gate}

lemma factor {f : TapeBits → β} (h : DependsOn f q.bits) : ∃ F : α → β, f = F ∘ q :=
  ⟨fun a => f (q.put default a), funext fun _ => h (q.eq_iff.mp (q.put_apply ..).symm)⟩

lemma exists_gate (h : g.On q.bits) : ∃ p, q.gate p = g := by
  obtain ⟨f,e⟩ := q.factor (q.dep.gate h)
  have onto := q.surjective.comp g.perm.surjective
  change Function.Surjective (fun x => q (g x)) at onto
  rw [e] at onto
  have := q.finite
  let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto.of_comp)
  refine ⟨p, Gate.ext fun x => q.eq_of_eq_and_out ?_ ?_⟩
  · rw [gate_apply]; exact (congrFun e x).symm
  · intro i hi; rw [(q.gate_on p).out _ hi, h.out _ hi]

def lower (h : g.On q.bits) : Equiv.Perm α := (q.exists_gate h).choose

@[simp] lemma gate_lower (h : g.On q.bits) : q.gate (q.lower h) = g :=
  (q.exists_gate h).choose_spec

lemma lower_apply (h : g.On q.bits) (x : TapeBits) : q.lower h (q x) = q (g x) := by
  rw [← gate_apply, gate_lower]

end Reg
end OAI.NumberTheory.ShaFiniteness

/- Flags/Prob -/
namespace OAI.NumberTheory.ShaFiniteness

open Function Filter Topology

variable {α β : Type*}

section Frac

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

lemma prob_mono (h : ∀ w, p w → q w) : prob p ≤ prob q :=
  le_of_tendsto_of_tendsto' (tendsto_prob p) (tendsto_prob q)
    fun _ => frac_mono fun _ => h _

lemma prob_nonneg (p : TapeBits → Prop) : 0 ≤ prob p :=
  prob_false ▸ prob_mono (fun _ => False.elim)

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
  rw [hp.gate_eq (r.gate_on _) disjoint_compl_left, gate_apply,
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

/- Flags/Balanced -/
namespace OAI.NumberTheory.ShaFiniteness

variable {α β : Type*} {I J : Set ℕ} {r s : TapeBits → α}

lemma exists_gate_on_of_law
    (lr : Local r) (ls : Local s) (dr : DependsOn r I) (ds : DependsOn s I)
    (h : ∀ a, prob (fun w => r w = a) = prob (fun w => s w = a)) :
    ∃ g : Gate, g.On I ∧ ∀ w, r (g w) = s w := by
  obtain ⟨B,d,bi⟩ := (lr.prod ls).shrink (dr.prod ds)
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
      div_left_inj₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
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
  (prob_pos_iff (hr.isLocal.map (· = a))).mp
    (by rw [hr.prob_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr hr.card_pos))

lemma dvd_card {B : Finset ℕ} (d : DependsOn r B) : Nat.card α ∣ 2 ^ B.card := by
  have h := prob_trunc_card (d.map (· = r default))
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
  prob_eq a := (prob_rename (hr.isLocal.map (· = a)) e).trans (hr.prob_eq a)

lemma equiv (e : α ≃ β) : Balanced (fun w => e (r w)) where
  isLocal := hr.isLocal.map e
  finite := letI := hr.finite; Finite.of_equiv α e
  prob_eq b := by
    simp_rw [← e.eq_symm_apply]
    rw [hr.prob_eq, Nat.card_congr e]

lemma prod {u : TapeBits → β} (hu : Balanced u)
    (dr : DependsOn r I) (du : DependsOn u J) (d : Disjoint I J) :
    Balanced (fun w => (r w, u w)) where
  isLocal := hr.isLocal.prod hu.isLocal
  finite := letI := hr.finite; letI := hu.finite; inferInstance
  prob_eq := by
    rintro ⟨a,b⟩
    simp only [Prod.mk.injEq]
    rw [prob_and_disjoint (hr.isLocal.map (· = a)) (dr.map (· = a)) (du.map (· = b)) d,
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
      (fun i => (hu i).map (· = a i)) d Finset.univ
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

/- Flags/Reading -/
namespace OAI.NumberTheory.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {g : Gate} {S : Finset ℕ} {I : Set ℕ}

lemma Reg.variance {α : Type*} (q : Reg α) :
    varianceBits (ones q.bits) = Real.log (Nat.card α) := by
  rw [varianceBits_ones,
    q.card_eq,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

lemma Reg.presents (q : Reg α) (e : ∀ x, r (g x) = q x) : Presents r g q.bits :=
  fun _ _ => by rw [e, e, q.eq_iff]

lemma Balanced.reading_spec (h : Balanced r) :
    ∃ g S, Presents r g S ∧ reading r = ⟨g, ones S⟩ ∧
      ∀ I, DependsOn r I → (reading r).On I := by
  unfold reading
  split
  next e =>
    obtain ⟨hp,ho⟩ := e.choose_spec.choose_spec
    exact ⟨_, _, hp, rfl, ho⟩
  next e =>
    exfalso
    obtain ⟨B, hB, hmin⟩ := h.isLocal.minimal
    obtain ⟨q,hq⟩ := h.exists_reg hB
    obtain ⟨g, hg, p⟩ := h.exists_gate_on q.balanced hB (q.dep.mono hq)
    exact e ⟨g, q.bits, q.presents p, fun I hi => Chamber.On.mono
      ⟨hg, by simpa using hq⟩ (hmin I hi)⟩

lemma Balanced.reading_on (h : Balanced r) (d : DependsOn r I) : (reading r).On I := by
  obtain ⟨_,_,_,_,p⟩ := h.reading_spec
  exact p _ d

end OAI.NumberTheory.ShaFiniteness

namespace Conjectures.Bsd.ShaPackA
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {g : Gate} {S : Finset ℕ} {I : Set ℕ}

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

lemma ch_read (h : Balanced r) (d : DependsOn r I) : m.Ch I (m.read r) :=
  m.ch_eval (h.reading_on d)

lemma read_eq (h : Balanced r) (p : Presents r g S) :
    m.read r = m.act g (m.dial (ones S)) := by
  obtain ⟨k,T,q,e,-⟩ := h.reading_spec
  have a : m.act (g⁻¹ * k) (m.dial (ones T)) = m.dial (ones S) := by
    apply m.pos
    intro x y
    rw [q, p]
    simp
  rw [read, e, ← a, act, ← gateAct_mul, mul_inv_cancel_left]
  rfl

lemma act_read (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    m.act g (m.read r) = m.read s := by
  obtain ⟨k,T,p,-⟩ := hr.reading_spec
  have q : Presents s (g * k) T := fun x y => (p x y).trans (h ..)
  rw [m.read_eq hr p, m.read_eq hs q]
  exact (gateAct_mul ..).symm

lemma read_congr (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s x = s y) : m.read r = m.read s :=
  (gateAct_one ..).symm.trans (m.act_read 1 hr hs h)

lemma read_equiv (h : Balanced r) (e : α ≃ β) :
    m.read (fun w => e (r w)) = m.read r :=
  m.read_congr (h.equiv e) h fun _ _ => e.injective.eq_iff

lemma read_gate (h : Balanced r) (g : Gate) :
    m.read (fun w => r (g w)) = m.act g⁻¹ (m.read r) :=
  (m.act_read g⁻¹ h (h.gate g) (by simp)).symm

lemma act_read_eq (h : Balanced r) (g : Gate) :
    m.act g (m.read r) = m.read (fun w => r (g⁻¹ w)) :=
  m.act_read g h (h.gate _) (by simp)

lemma read_reg (q : Reg α) : m.read q = m.dial (ones q.bits) :=
  (m.read_eq q.balanced (g := 1) (q.presents (fun _ => rfl))).trans (gateAct_one ..)

lemma exists_read_reg (h : Balanced r) :
    ∃ g : Gate, ∃ q : Reg α, m.read r = m.act g (m.dial (ones q.bits)) := by
  obtain ⟨q,-⟩ := h.exists_reg (dependsOn_univ _)
  obtain ⟨g,hg⟩ := h.exists_gate q.balanced
  exact ⟨g,q,m.read_eq h (q.presents hg)⟩

@[simp] lemma len_read (r : TapeBits → α) : len (m.read r) = 0 :=
  m.len_eval _

lemma size_read_sq (h : Balanced r) :
    size (m.read r) ^ 2 = rate X * Real.log (Nat.card α) := by
  obtain ⟨_,q,e⟩ := m.exists_read_reg h
  rw [e, size_gateAct, m.size_dial_sq, q.variance]

lemma law_read (h : Balanced r) :
    displ 0 (m.read r) =
      ENNReal.ofReal (rate X) • gaussianReal 0 (Real.log (Nat.card α)).toNNReal := by
  obtain ⟨_,q,e⟩ := m.exists_read_reg h
  rw [e, marginal_gateAct, m.dial_law, q.variance]

lemma read_subsingleton [Subsingleton α] (r : TapeBits → α) : m.read r = 0 := by
  have h := balanced_subsingleton r
  have hc : Nat.card α = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, h.nonempty⟩
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← size, m.size_read_sq h, hc]
  simp

lemma read_rename (h : Balanced r) (e : ℕ ↪ ℕ) :
    m.read (fun w => r (w ∘ e)) = m.eval ((reading r).rename e) := by
  obtain ⟨k,S,p,eq,-⟩ := h.reading_spec
  have q : Presents (fun w => r (w ∘ e)) (Gate.rename e k) (S.map e) := by
    intro x y
    have comp (w) : Gate.rename e k w ∘ e = k (w ∘ e) := funext fun _ =>
      Gate.rename_eval ..
    dsimp only
    rw [comp, comp, ← p, Finset.coe_map]
    exact ⟨fun hx i hi => hx _ ⟨i,hi,rfl⟩, fun hx _ ⟨i,hi,e⟩ => e ▸ hx i hi⟩
  rw [m.read_eq (h.rename e) q, eq, eval, Chamber.gate_rename, Chamber.vec_rename]
  dsimp only
  rw [embDomain_ones]

lemma dist_read_rename (hr : Balanced r) (hs : Balanced s) (e : ℕ ↪ ℕ) :
    dist (m.read (fun w => r (w ∘ e))) (m.read (fun w => s (w ∘ e))) =
      dist (m.read r) (m.read s) := by
  rw [m.read_rename hr, m.read_rename hs, m.dist_eval_rename]
  rfl

lemma read_prod (h : Balanced (fun w => (r w, s w))) :
    m.read (fun w => (r w, s w)) = cadd (m.read r) (m.read s) := by
  obtain ⟨q,-⟩ := h.fst.exists_reg (dependsOn_univ _)
  obtain ⟨p,d⟩ := h.snd.exists_reg_fresh q.bits
  obtain ⟨g,hg⟩ := h.exists_gate (q.prod p d.symm).balanced
  have r' : ∀ w, r (g w) = q w := fun w => congrArg Prod.fst (hg w)
  have s' : ∀ w, s (g w) = p w := fun w => congrArg Prod.snd (hg w)
  have hr : Balanced r := h.fst
  have hs : Balanced s := h.snd
  rw [m.read_eq h ((q.prod p d.symm).presents hg), m.read_eq hr (q.presents r'),
    m.read_eq hs (p.presents s'), Reg.prod_bits, ones_union d.symm,
    m.dial_add]
  exact gateAct_cadd ..

lemma pair_read_zero (h : Balanced (fun w => (r w, s w))) :
    pair (m.read r) (m.read s) = 0 := by
  have hr : Balanced r := h.fst
  have hs : Balanced s := h.snd
  have e := m.size_read_sq h
  rw [m.read_prod h, size_sq_cadd, m.size_read_sq hr, m.size_read_sq hs,
    Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hr.card_pos.ne')
      (Nat.cast_ne_zero.mpr hs.card_pos.ne')] at e
  linarith

lemma pair_read (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    pair (m.read r) (m.read s) = rate X * Real.log (Nat.card β) := by
  obtain ⟨e,he⟩ := hr.eq_of_finer hs h
  let t := fun w => (e (r w)).2
  have eq : (fun w => e (r w)) = (fun w => (s w, t w)) :=
    funext fun w => Prod.ext (he w) rfl
  have k : Balanced (fun w => (s w, t w)) := eq ▸ hr.equiv e
  rw [← m.read_equiv hr e, eq, m.read_prod k, pair_cadd_left, m.pair_read_zero k,
    m.size_read_sq hs, add_zero]

lemma dist_read_sq (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    dist (m.read r) (m.read s) ^ 2 =
      rate X * (Real.log (Nat.card α) - Real.log (Nat.card β)) := by
  rw [dist_sq_eq, m.pair_read hr hs h, m.size_read_sq hr, m.size_read_sq hs]
  ring

end Meter
end Conjectures.Bsd.ShaPackA

/- Flags/Rare/Middle -/
namespace OAI.NumberTheory.ShaFiniteness

lemma exists_prob_between {p q r : TapeBits → Prop}
    (lp : Local p) (lq : Local q) (lr : Local r) (h : p ≤ q)
    (hp : prob p ≤ prob r) (hq : prob r ≤ prob q) :
    ∃ c, Local c ∧ p ≤ c ∧ c ≤ q ∧ prob c = prob r := by
  classical
  obtain ⟨B,d⟩ := lp.prod (lq.prod lr)
  obtain ⟨u,e⟩ := (Reg.raw B).factor d
  let P x := (u x).1
  let Q x := (u x).2.1
  let R x := (u x).2.2
  let s := Reg.raw B
  have ep : p = fun w => P (s w) := congrArg (fun z w => (z w).1) e
  have eq : q = fun w => Q (s w) := congrArg (fun z w => (z w).2.1) e
  have er : r = fun w => R (s w) := congrArg (fun z w => (z w).2.2) e
  rw [ep, eq] at h ⊢
  rw [ep, er] at hp
  rw [eq, er] at hq
  rw [er]
  have inc : (Finset.univ.filter P) ⊆ Finset.univ.filter Q := by
    intro x
    obtain ⟨w,rfl⟩ := s.surjective x
    simpa using h w
  rw [s.balanced.prob_eq_frac, s.balanced.prob_eq_frac, frac_card, frac_card,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos), Nat.cast_le] at hp hq
  obtain ⟨C,hC1,hC2,card⟩ := Finset.exists_subsuperset_card_eq inc hp hq
  refine ⟨_, s.isLocal.map (· ∈ C), fun w hw => hC1 (by simpa),
    fun w hw => by simpa using hC2 hw, ?_⟩
  rw [s.balanced.prob_eq_frac (· ∈ C), s.balanced.prob_eq_frac, frac_card, frac_card]
  simp [card]

namespace Balanced
variable {r s r' s' : TapeBits → Bool}

lemma prob_bit (hr : Balanced r) (i : Bool) : prob (fun w => r w = i) = 1 / 2 := by
  rw [hr.prob_eq, Nat.card_eq_fintype_card]
  simp

private lemma prob_off (hr : Balanced r) (hs : Balanced s) (i : Bool) :
    prob (fun w => r w = i ∧ ¬ s w = i) = prob (fun w => r w ≠ s w) / 2 := by
  have h := prob_split (fun w => r w = i) (fun w => s w = i)
  have k := prob_split (fun w => s w = i) (fun w => r w = i)
  rw [hr.prob_bit] at h
  rw [hs.prob_bit, prob_congr (fun _ => and_comm)] at k
  have e (w) : r w ≠ s w ↔ (r w = i ∧ ¬ s w = i) ∨ (s w = i ∧ ¬ r w = i) := by
    cases i <;> cases r w <;> cases s w <;> decide
  rw [prob_congr e, prob_or (fun _ h1 h2 => h2.2 h1.1)]
  linarith

lemma prob_joint_bit (hr : Balanced r) (hs : Balanced s) (i j : Bool) :
    prob (fun w => r w = i ∧ s w = j) =
    if i = j then 1 / 2 - prob (fun w => r w ≠ s w) / 2
    else prob (fun w => r w ≠ s w) / 2 := by
  split
  next h =>
    subst j
    rw [eq_sub_iff_add_eq, ← prob_off hr hs i, prob_split, hr.prob_bit]
  next h =>
    rw [← prob_off hr hs i]
    refine prob_congr fun w => and_congr Iff.rfl ?_
    cases i <;> cases j <;> cases s w <;> simp_all

lemma exists_gate_bit (hr : Balanced r) (hs : Balanced s)
    (hr' : Balanced r') (hs' : Balanced s')
    (h : prob (fun w => r w ≠ s w) = prob (fun w => r' w ≠ s' w)) :
    ∃ g : Gate, (∀ w, r (g w) = r' w) ∧ (∀ w, s (g w) = s' w) := by
  obtain ⟨g,hg⟩ := exists_gate_of_law (hr.isLocal.prod hs.isLocal)
    (hr'.isLocal.prod hs'.isLocal) (by
      rintro ⟨i,j⟩
      simp only [Prod.mk.injEq]
      rw [prob_joint_bit hr hs, prob_joint_bit hr' hs', h])
  exact ⟨g,fun w => congrArg Prod.fst (hg w), fun w => congrArg Prod.snd (hg w)⟩

private lemma off_to_prob {p : ℝ} (hr : Balanced r) (ls : Local s)
    (h : ∀ i, prob (fun w => r w = i ∧ s w ≠ i) = p / 2) :
    Balanced s ∧ prob (fun w => r w ≠ s w) = p := by
  have eq (i : Bool) : prob (fun w => s w = i) = 1 / 2 := by
    have e (w) : (s w = i ∧ ¬ r w = i) ↔ r w = !i ∧ s w ≠ !i := by
      cases i <;> cases r w <;> cases s w <;> decide
    rw [← prob_split _ (fun w => r w = i), prob_congr e, h,
      prob_congr (fun _ => and_comm), ← h i, prob_split, hr.prob_bit]
  have k : Balanced s := balanced_of_prob_constant ls fun i j => (eq i).trans (eq j).symm
  exact ⟨k, (div_left_inj₀ two_ne_zero).mp ((prob_off hr k false).symm.trans (h _))⟩

lemma exists_middle_bit (hr : Balanced r) (hs : Balanced s)
    {q : TapeBits → Prop} (lq : Local q) (hq : prob q ≤ 1 / 2)
    (h : prob (fun w => r w ≠ s w) ≤ 2 * prob q) :
    ∃ t, Balanced t ∧ prob (fun w => r w ≠ t w) = prob q ∧
      prob (fun w => s w ≠ t w) = prob q := by
  classical
  have carve (i : Bool) :=
    exists_prob_between ((hr.isLocal.prod hs.isLocal).map (fun z => z.1 = i ∧ ¬ z.2 = i))
      (hr.isLocal.map (· = i)) lq (fun _ => And.left)
      (by rw [prob_off hr hs]; linarith)
      (by rwa [hr.prob_bit])
  choose f lf lo hi pr using carve
  let c w := f (r w) w
  have lc : Local c := (hr.isLocal.prod (Local.pi lf)).map (fun z => z.2 z.1)
  have es (w) (hw : ¬ c w) : r w = s w :=
    Eq.symm (by_contra fun h => hw (lo (r w) w ⟨rfl,h⟩))
  have out (i : Bool) : prob (fun w => r w = i ∧ ¬ c w) = 1 / 2 - prob q := by
    have e (w) : (r w = i ∧ c w) ↔ f i w :=
      ⟨by rintro ⟨rfl,hw⟩; exact hw, fun h => ⟨hi i w h, by simpa [c, hi i w h]⟩⟩
    rw [eq_sub_iff_add_eq, add_comm, ← pr i, ← prob_congr e, prob_split, hr.prob_bit]
  obtain ⟨B,d⟩ := (hr.isLocal.prod hs.isLocal).prod lc
  have dr : DependsOn r B := d.map (fun z => z.1.1)
  have ds : DependsOn s B := d.map (fun z => z.1.2)
  have dc : DependsOn c B := d.map Prod.snd
  obtain ⟨u,du⟩ := hr.exists_reg_fresh B
  let t w := if c w then u w else r w
  have lt : Local t := (lc.prod (u.isLocal.prod hr.isLocal)).map
    (fun z => if z.1 then z.2.1 else z.2.2)
  have step (a : TapeBits → Bool) (ha : Balanced a) (da : DependsOn a B)
      (ea : ∀ w, ¬ c w → r w = a w) :
      Balanced t ∧ prob (fun w => a w ≠ t w) = prob q := by
    refine off_to_prob ha lt fun i => ?_
    have e (w) : (a w = i ∧ t w ≠ i) ↔ (u w ≠ i ∧ (a w = i ∧ c w)) := by
      by_cases hc : c w
      · simp [t, hc, and_comm]
      · simp [t, hc, ea w hc]
    rw [prob_congr e, prob_and_disjoint (u.isLocal.map (· ≠ i)) (u.dep.map (· ≠ i))
      ((da.prod dc).map (fun z => z.1 = i ∧ z.2)) (Finset.disjoint_coe.mpr du),
      prob_not, u.balanced.prob_bit]
    have e' (w) : (a w = i ∧ ¬ c w) ↔ (r w = i ∧ ¬ c w) := by
      by_cases hc : c w
      · simp [hc]
      · rw [ea w hc]
    have hh := prob_split (fun w => a w = i) c
    rw [ha.prob_bit, prob_congr e', out] at hh
    linarith
  obtain ⟨ht,prt⟩ := step r hr dr (fun _ _ => rfl)
  exact ⟨t,ht,prt,(step s hs ds es).2⟩

end Balanced
end OAI.NumberTheory.ShaFiniteness

/- Flags/Rare/Bridge -/
namespace Conjectures.Bsd.ShaPackA.Rare

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {X : Type*} [Flags X] (m : Meter X)
variable {P R C : Type*} {x y : TapeBits → P} {r : TapeBits → R} {c : TapeBits → C}

private lemma recoded (q : Reg P) (g : Gate) (e : ∀ w, x (g w) = q w) :
    m.read x = gateAct m.action g (m.dial (ones q.bits)) := by
  have e' : x = fun w => q (g⁻¹ w) := funext fun w => by rw [← e]; simp
  exact m.read_eq (e'.symm ▸ q.balanced.gate g⁻¹) (q.presents e)

lemma dist_payload (h : Balanced (fun w => (x w, r w, c w)))
    (p : Equiv.Perm (P × R × C))
    (ep : ∀ w, (y w, r w, c w) = p (x w, r w, c w)) :
    dist (m.read x) (m.read y) ≤
      dist (m.read (fun w => (x w, r w))) (m.read (fun w => (y w, r w))) +
      dist (m.read (fun w => (x w, c w))) (m.read (fun w => (y w, c w))) := by
  obtain ⟨b,-⟩ := h.snd.fst.exists_reg_fresh ∅
  obtain ⟨d,hdb⟩ := h.snd.snd.exists_reg_fresh b.bits
  obtain ⟨a,ha⟩ := h.fst.exists_reg_fresh (b.bits ∪ d.bits)
  obtain ⟨hb,hd⟩ := Finset.disjoint_union_right.mp ha
  let q := a.prod (b.prod d hdb.symm) ha
  let z := m.dial (-ones q.bits)
  have recover (v : TapeBits → P) (g : Gate)
      (e : ∀ w, (v (g w), r (g w), c (g w)) = q w) :
      m.read v = cadd
        (cadd (m.read (fun w => (v w, r w))) (m.read (fun w => (v w, c w))))
        (gateAct m.action g z) := by
    rw [recoded m a g (fun w => congrArg Prod.fst (e w)),
      recoded m (a.prod b hb) g (fun w => congrArg (fun t => (t.1, t.2.1)) (e w)),
      recoded m (a.prod d hd) g (fun w => congrArg (fun t => (t.1, t.2.2)) (e w)),
      ← gateAct_cadd, ← gateAct_cadd]
    have eq : q.bits = a.bits ∪ (b.bits ∪ d.bits) := rfl
    simp only [z, eq, ← m.dial_add, Reg.prod_bits, ones_union hb, ones_union hd,
      ones_union ha, ones_union hdb.symm]
    apply congrArg
    apply congrArg
    abel
  obtain ⟨g,hg⟩ := h.exists_gate q.balanced
  let k := q.gate p.symm
  have hy (w) : (y ((g*k) w), r ((g*k) w), c ((g*k) w)) = q w := by
    rw [ep, Gate.mul_apply, hg (k w)]
    simp [k]
  have hz : gateAct m.action k z = z := by
    apply m.neg
    intro x y
    unfold Agree
    refine forall₂_congr fun i hi => ?_
    rw [(q.gate_on _).out _ hi, (q.gate_on _).out _ hi]
  rw [recover _ _ hg, recover _ _ hy, gateAct_mul, hz]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact dist_cadd_le ..

lemma dist_involution (hx : Balanced x) (hy : Balanced y)
    (f : P → P) (i : Function.Involutive f) (n : ∀ a, a ≠ f a)
    (h : ∀ w, y w = x w ∨ y w = f (x w)) :
    dist (m.read x) (m.read y) ≤ 2 * √(rate X) := by
  let q a := ({a, f a} : Set P)
  let p a : Set.range q := ⟨q a, a, rfl⟩
  have fp a : p (f a) = p a := by simp [p, q, i a, Set.pair_comm]
  have card (s : Set.range q) : Nat.card {a // p a = s} = 2 := by
    obtain ⟨_,b,rfl⟩ := s
    have e : {a | p a = p b} = {b, f b} := by
      ext a
      constructor
      · intro (eq : p a = p b)
        show a ∈ (p b).val
        rw [← eq]
        exact Or.inl rfl
      · rintro (rfl|rfl)
        · exact Eq.refl _
        · exact fp b
    change Nat.card ↥{a | p a = p b} = 2
    rw [e]
    simp [n]
  have est {z} (hz : Balanced z) :
      dist (m.read z) (m.read (fun w => p (z w))) ≤ √(rate X) := by
    have hp := hz.map p (by simp [card])
    apply Real.le_sqrt_of_sq_le
    rw [m.dist_read_sq hz hp (fun _ _ => congrArg p),
      ← hz.fiber_card hp (p (z default)), card, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hp.card_pos.ne'), add_sub_cancel_right]
    exact mul_le_of_le_one_right rate_nonneg
      ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  rw [two_mul]
  refine (dist_triangle ..).trans (add_le_add (est hx) ?_)
  have e : (fun w => p (x w)) = (fun w => p (y w)) := by
    funext w
    rcases h w with e|e <;> simp [e, fp]
  rw [dist_comm, e]
  exact est hy

end Conjectures.Bsd.ShaPackA.Rare

/- Flags/Rare/Marker -/
namespace Conjectures.Bsd.ShaPackA.Rare

private lemma pow_est {n m : ℕ} (h : 2 * n ≤ m) :
    (m + 1) ^ n ≤ 2 * m ^ n := by
  have h' : (2:ℝ) * n ≤ m := by exact_mod_cast h
  have p : 0 < (m:ℝ) + 1 := by positivity
  have e : 1 + (-1) / ((m:ℝ) + 1) = m / ((m:ℝ) + 1) := by field_simp; ring
  have k : (1:ℝ) / 2 ≤ (1 + (-1) / ((m:ℝ) + 1)) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow ((le_div_iff₀ p).mpr (by linarith)) n)
    field_simp
    linarith
  rw [e, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos p _), one_mul, mul_comm] at k
  exact_mod_cast k

variable {n : ℕ} {A : Type*}

private lemma embed [Finite A] (h : 2 * n ≤ Nat.card A) :
    Nonempty ({x : Fin n → Option A // ¬ ∀ i, x i ≠ none} ↪ (Fin n → A)) := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at h
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype_compl, Nat.sub_le_iff_le_add]
  calc
    _ ≤ Fintype.card (Fin n → A) + Fintype.card (Fin n → A) := by
      rw [← two_mul, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_option, Fintype.card_fin]
      exact pow_est h
    _ ≤ _ := by
      refine Nat.add_le_add_left (Fintype.card_le_of_injective
        (fun x => ⟨fun i => some (x i), fun _ => Option.some_ne_none _⟩) ?_) _
      intro x y e
      exact funext fun i => Option.some.inj (congrFun (congrArg Subtype.val e) i)

lemma packing [Finite A] (a : A) (h : 2 * n ≤ Nat.card A)
    (D : ((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd : ∀ x i, D x i = true → x.1 i = a ∧ x.2 i = a) :
    ∃ p : Equiv.Perm ((Fin n → A) × (Fin n → A)),
    ∃ g : (Fin n → A) → Fin n → Bool,
      ∀ x, D x ≠ (fun _ => false) → g (p x).1 = D x ∧ g (p x).2 = D x := by
  obtain ⟨e⟩ := embed h
  let S := {x // D x ≠ fun _ => false}
  let T := {x : Fin n → Option A // ¬ ∀ i, x i ≠ none}
  let c (x : S) (r : Fin n → A) : T :=
    ⟨fun i => if D x.val i then none else some (r i),
      fun k => x.property (funext fun i => by simpa using k i)⟩
  let f (x : S) := (e (c x x.val.1), e (c x x.val.2))
  let b (t : T) (i) := (t.val i).getD a
  have inv (x : S) (r) (hr : ∀ i, D x.val i = true → r i = a) : b (c x r) = r := by
    funext i
    cases hi : D x.val i with
    | true => simp [b,c,hi,hr i hi]
    | false => simp [b,c,hi]
  have hf : Function.Injective f := by
    intro x y xy
    have h1 (x : S) := inv x x.val.1 (fun _ hi => (hd _ _ hi).1)
    have h2 (x : S) := inv x x.val.2 (fun _ hi => (hd _ _ hi).2)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← h1 x, ← h1 y]
      exact congrArg b (e.injective (congrArg Prod.fst xy))
    · rw [← h2 x, ← h2 y]
      exact congrArg b (e.injective (congrArg Prod.snd xy))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  let g := Function.extend e (fun (t : T) i => (t.val i).isNone) (fun _ _ => false)
  have hg (x : S) (r) : g (e (c x r)) = D x.val := by
    unfold g
    rw [ e.injective.extend_apply]
    funext i
    cases hi : D x.val i <;> simp [c,hi]
  refine ⟨p,g,fun x hx => ?_⟩
  rw [show p x = f ⟨x,hx⟩ from hp ⟨x,hx⟩]
  exact ⟨hg ⟨x,hx⟩ _, hg ⟨x,hx⟩ _⟩

end Conjectures.Bsd.ShaPackA.Rare

/- Flags/Rare/Amp -/
namespace Conjectures.Bsd.ShaPackA.Rare

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {X : Type*} [Flags X] {m : Meter X}

lemma amplify (ht : m.Tensor) {A B : Type*} {z : TapeBits → A} (hz : Balanced z)
    (f g : A → B) (hf : Balanced (fun w => f (z w))) (hg : Balanced (fun w => g (z w)))
    (n : ℕ) :
    ∃ v : TapeBits → Fin n → A, Balanced v ∧
      Balanced (fun w i => f (v w i)) ∧ Balanced (fun w i => g (v w i)) ∧
      dist (m.read (fun w i => f (v w i))) (m.read (fun w i => g (v w i))) ^ 2 =
        n * dist (m.read (fun w => f (z w))) (m.read (fun w => g (z w))) ^ 2 := by
  induction n with
  | zero =>
      refine ⟨fun _ => Fin.elim0, balanced_subsingleton _, balanced_subsingleton _,
        balanced_subsingleton _, ?_⟩
      simp [m.read_subsingleton]
  | succ n ih =>
      obtain ⟨v,hv,hfv,hgv,e⟩ := ih
      let a : ℕ ↪ ℕ := ⟨(2*·), by intro i j eq; dsimp at eq; omega⟩
      let b : ℕ ↪ ℕ := ⟨(2*·+1), by intro i j eq; dsimp at eq; omega⟩
      have d : Disjoint (a '' Set.univ) (b '' Set.univ) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
        change 2*j+1=2*i at eq
        omega
      have ez := (dependsOn_univ z).rename a
      have ev := (dependsOn_univ v).rename b
      let p w : Fin (n+1) → A := Fin.cons (z (w ∘ a)) (v (w ∘ b))
      let k := Fin.consEquiv (fun _ : Fin (n+1) => B)
      have ek (u : A → B) :
          (fun w i => u (p w i)) =
          (fun w => k (u (z (w ∘ a)), fun i => u (v (w ∘ b) i))) := by
        funext w i
        cases i using Fin.cases <;> simp [p,k]
      refine ⟨p, ((hz.rename a).prod (hv.rename b) ez ev d).equiv
        (Fin.consEquiv (fun _ => A)), ?_⟩
      have fa := ez.map f
      have ga := ez.map g
      have fb := ev.map (fun t i => f (t i))
      have gb := ev.map (fun t i => g (t i))
      have fp := (hf.rename a).prod (hfv.rename b) fa fb d
      have gp := (hg.rename a).prod (hgv.rename b) ga gb d
      rw [ek, ek g]
      refine ⟨fp.equiv k, gp.equiv k, ?_⟩
      rw [m.read_equiv fp, m.read_equiv gp, m.read_prod fp, m.read_prod gp,
        ht.dist_sq d (m.ch_read fp.fst fa) (m.ch_read gp.fst ga)
          (m.ch_read fp.snd fb) (m.ch_read gp.snd gb),
        m.dist_read_rename hf hg, m.dist_read_rename hfv hgv, e, Nat.cast_succ]
      ring

private def flip (d : Bool) : Equiv.Perm Bool where
  toFun x := x ^^ d
  invFun x := x ^^ d
  left_inv x := by cases x <;> cases d <;> decide
  right_inv x := by cases x <;> cases d <;> decide

variable {n : ℕ}

private def xor (d : Fin n → Bool) : Equiv.Perm (Fin n → Bool) :=
  Equiv.piCongrRight (fun i => flip (d i))

private lemma row {A : Type*} {r : TapeBits → A} {x y : TapeBits → Fin n → Bool}
    (m : Meter X) (hn : 0 < n)
    (hx : Balanced (fun w => (x w, r w))) (hy : Balanced (fun w => (y w, r w)))
    (g : A → Fin n → Bool)
    (h : ∀ w, y w = x w ∨ y w = xor (g (r w)) (x w)) :
    dist (m.read (fun w => (x w, r w))) (m.read (fun w => (y w, r w))) ≤
      2 * √(rate X) := by
  classical
  let d a := if g a = fun _ => false then fun _ => true else g a
  have hd (a) : d a ≠ fun _ => false := by
    unfold d
    split
    · intro e
      simpa using congrFun e ⟨0, hn⟩
    · assumption
  refine dist_involution m hx hy (fun t => (xor (d t.2) t.1, t.2)) ?_ ?_ ?_
  · rintro ⟨v,a⟩
    exact Prod.ext ((xor (d a)).symm_apply_apply v) rfl
  · rintro ⟨v,a⟩ e
    refine hd a (funext fun i => ?_)
    have l : v i = (v i ^^ d a i) := congrFun (congrArg Prod.fst e) i
    cases hv : v i <;> simpa [hv] using l.symm
  · intro w
    rcases h w with e|e
    · left; simp [e]
    by_cases k : g (r w) = fun _ => false
    · left
      rw [e, k]
      exact Prod.ext (funext fun i => Bool.xor_false _) rfl
    · right; simpa [d,k]

variable {A : Type*}

private lemma block [Finite A] (m : Meter X)
    (a : A) (hn : 0 < n) (hn' : 2 * n ≤ Nat.card A)
    {x y : TapeBits → Fin n → Bool} (rc : TapeBits → (Fin n → A) × (Fin n → A))
    (hx : Balanced (fun w => (x w, rc w)))
    (D : ((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd : ∀ z i, D z i = true → z.1 i = a ∧ z.2 i = a)
    (e : ∀ w, y w = xor (D (rc w)) (x w)) :
    dist (m.read x) (m.read y) ≤ 4 * √(rate X) := by
  obtain ⟨p,g,hg⟩ := packing a hn' D hd
  let r w := (p (rc w)).1
  let c w := (p (rc w)).2
  have bx : Balanced (fun w => (x w,r w,c w)) :=
    hx.equiv (Equiv.prodCongr (Equiv.refl _) p)
  let k := Equiv.prodCongrLeft (fun z => xor (D (p.symm z)))
  have ek (w) : (y w,r w,c w) = k (x w,r w,c w) := by
    refine Prod.ext ?_ rfl
    change y w = xor (D (p.symm (p (rc w)))) (x w)
    rw [p.symm_apply_apply,e]
  have fy : Balanced (fun w => (y w,r w,c w)) := (funext ek).symm ▸ bx.equiv k
  have eq (w) : y w = x w ∨
      (y w = xor (g (r w)) (x w) ∧ y w = xor (g (c w)) (x w)) := by
    rw [e]
    by_cases h : D (rc w) = fun _ => false
    · left
      rw [h]
      exact funext fun _ => Bool.xor_false _
    · right
      simp [r,c,(hg _ h).1,(hg _ h).2]
  rw [show (4:ℝ) = 2 + 2 by norm_num, add_mul]
  refine (dist_payload m bx k ek).trans (add_le_add ?_ ?_)
  · exact row m hn (bx.equiv (Equiv.prodAssoc ..).symm).fst
      (fy.equiv (Equiv.prodAssoc ..).symm).fst g fun w => (eq w).imp_right And.left
  · let swap := Equiv.prodCongr (Equiv.refl (Fin n → Bool))
      (Equiv.prodComm (Fin n → A) (Fin n → A))
    exact row m hn ((bx.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst
      ((fy.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst g
      fun w => (eq w).imp_right And.right

lemma square_pair (ht : m.Tensor) (k : ℕ) (hn : 0 < n) (hn' : 2 * n ≤ 2 ^ k) :
    ∃ x y : TapeBits → Bool, Balanced x ∧ Balanced y ∧
      prob (fun w => x w ≠ y w) = ((2^k)^2)⁻¹ ∧
      n * dist (m.read x) (m.read y) ^ 2 ≤ (4 * √(rate X)) ^ 2 := by
  let A := Fin (2 ^ k)
  let a : A := ⟨0, pow_pos (by decide) _⟩
  have ca : Nat.card A = 2 ^ k := Nat.card_fin _
  have card : Nat.card (Bool × A × A) = 2 ^ (1 + (k + k)) := by
    rw [Nat.card_prod, Nat.card_prod, ca, pow_add, pow_add, pow_one,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  obtain ⟨z,-⟩ := Reg.exists_disjoint card ∅
  let d (t : A × A) := decide (t = (a,a))
  let g (t : Bool × A × A) := flip (d t.2) t.1
  have hy : Balanced (fun w => g (z w)) :=
    (z.balanced.equiv (Equiv.prodCongrLeft fun t => flip (d t))).fst
  refine ⟨_,_,z.balanced.fst,hy,?_,?_⟩
  · have e (t : Bool × A × A) : t.1 ≠ g t ↔ t.2 = (a,a) := by
      rcases t with ⟨b,t⟩
      by_cases h : t = (a,a) <;> cases b <;> simp [g,d,h,flip]
    rw [prob_congr (fun w => e (z w)), z.balanced.snd.prob_eq, Nat.card_prod, ca]
    simp [sq]
  obtain ⟨v,hv,-,-,e⟩ := amplify ht z.balanced Prod.fst g z.balanced.fst hy n
  rw [← e]
  let rc (w) := (fun i => (v w i).2.1, fun i => (v w i).2.2)
  refine pow_le_pow_left₀ dist_nonneg (block m a hn (ca.symm ▸ hn') rc ?_
    (fun t i => d (t.1 i,t.2 i)) ?_ (fun _ => rfl)) _
  · exact (hv.equiv (Equiv.arrowProdEquivProdArrow ..)).equiv
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow ..))
  · simp [d]

end Conjectures.Bsd.ShaPackA.Rare

/- Flags/Rare -/
namespace Conjectures.Bsd.ShaPackA

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {X : Type*} [Flags X] {m : Meter X} {ρ : ℝ} {ι α : Type*}

namespace Rare

private lemma target (ht : m.Tensor) (h : 0 < ρ) (h' : ρ ≤ 1 / 4) :
    ∃ x y : TapeBits → Bool, Balanced x ∧ Balanced y ∧
      ρ ≤ prob (fun w => x w ≠ y w) ∧ prob (fun w => x w ≠ y w) ≤ 1 / 2 ∧
      dist (m.read x) (m.read y) ≤ 8 * √(rate X) * √√ρ := by
  have a : 1 ≤ 1 / (2 * √ρ) := by
    rw [le_div_iff₀ (by positivity)]
    have : √ρ ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨k,hk,k'⟩ := exists_nat_pow_near a (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ (by positivity), ← mul_assoc, ← pow_succ] at hk
  rw [div_lt_iff₀ (by positivity), pow_succ] at k'
  obtain ⟨x,y,hx,hy,p,d⟩ := square_pair ht (k+1) (n := 2^k) (by positivity)
    (by rw [pow_succ'])
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · rw [p, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← Real.sq_sqrt h.le,
      ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hk 2).trans (by norm_num)
  · rw [p, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hh : (2:ℝ) ≤ 2^(k+1) := le_self_pow₀ (by norm_num) (by simp)
    nlinarith
  · rw [Nat.cast_pow, Nat.cast_ofNat] at d
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
    refine d.trans ?_
    rw [mul_pow (8*_ : ℝ), Real.sq_sqrt (Real.sqrt_nonneg _)]
    convert mul_le_mul_of_nonneg_left k'.le (sq_nonneg (4 * √(rate X))) using 1 <;> ring

structure Mixer (m : Meter X) (mix : (ι → X) → X) : Prop where
  add : ∀ {x y : ι → X}, (∀ i, m.Ch Set.univ (x i)) → (∀ i, m.Ch Set.univ (y i)) →
    mix (fun i => cadd (x i) (y i)) = cadd (mix x) (mix y)
  gates : ∀ (g : ι → Gate) {x y : X}, m.Ch Set.univ x → m.Ch Set.univ y →
    dist (mix (fun i => m.act (g i) x)) (mix (fun i => m.act (g i) y)) = dist x y

variable {mix : (ι → X) → X} (hm : Mixer m mix)

include hm

private lemma mixer_bit (ht : m.Tensor)
    {r s : ι → TapeBits → Bool} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      16 * √(rate X) * √√ρ := by
  rcases le_or_gt ρ 0 with h0 | h0
  · have e : r = s := by
      ext i w
      exact (not_not.mp ((prob_zero_iff
        (((hr i).isLocal.prod (hs i).isLocal).map (fun z => z.1 ≠ z.2))).mp
        (((h i).trans h0).antisymm (prob_nonneg _)) w))
    rw [e, dist_self]
    positivity
  rw [show (16:ℝ) = 8 + 8 by norm_num, add_mul, add_mul]
  rcases le_or_gt ρ (1/4) with h1 | h1
  · obtain ⟨x,y,hx,hy,p,p',d⟩ := target ht h0 h1
    choose t bt et et' using fun i => (hr i).exists_middle_bit (hs i)
      ((hx.isLocal.prod hy.isLocal).map (fun z => z.1 ≠ z.2)) p'
      ((h i).trans (by linarith))
    have step (r : ι → TapeBits → Bool) (hr : ∀ i, Balanced (r i))
        (e : ∀ i, prob (fun w => r i w ≠ t i w) = prob (fun w => x w ≠ y w)) :
        dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (t i))) ≤
          8 * √(rate X) * √√ρ := by
      choose g eg eg' using fun i => (hr i).exists_gate_bit (bt i) hx hy (e i)
      rw [← hm.gates g (m.ch_read hx (dependsOn_univ _))
        (m.ch_read hy (dependsOn_univ _))] at d
      simp_rw [fun i => m.act_read (g i) hx (hr i) (by simp [eg]),
        fun i => m.act_read (g i) hy (bt i) (by simp [eg'])] at d
      exact d
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr et) (step _ hs et'))
  · have step (r : ι → TapeBits → Bool) (hr : ∀ i, Balanced (r i)) :
        dist (mix (fun i => m.read (r i))) (mix (fun _ => 0)) ≤
          8 * √(rate X) * √√ρ := by
      have hx := balanced_bit 0
      choose g eg using fun i => (hr i).exists_gate hx
      have d := hm.gates g (m.ch_read hx (dependsOn_univ _)) (m.ch_zero _)
      simp_rw [fun i => m.act_read (g i) hx (hr i) (by simp [eg]),
        Meter.act, gateAct_zero] at d
      rw [d]
      refine le_trans (b := √(rate X)) ?_ ?_
      · apply Real.le_sqrt_of_sq_le
        rw [← size, m.size_read_sq hx, Nat.card_eq_fintype_card,
          Fintype.card_bool, Nat.cast_ofNat]
        exact mul_le_of_le_one_right rate_nonneg
          ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      · have hh : 1 / 8 ≤ √√ρ :=
          Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by linarith))
        rw [mul_right_comm]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr) (step _ hs))

private lemma mixer_bits (ht : m.Tensor) (n : ℕ)
    {r s : ι → TapeBits → Fin n → Bool} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      n * (16 * √(rate X) * √√ρ) := by
  induction n with
  | zero => simp [m.read_subsingleton]
  | succ n ih =>
      let e := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm
      have eq (r : ι → TapeBits → Fin (n+1) → Bool) (hr : ∀ i, Balanced (r i)) :
          mix (fun i => m.read (r i)) =
            cadd (mix (fun i => m.read (fun w => (e (r i w)).1)))
                 (mix (fun i => m.read (fun w => (e (r i w)).2))) := by
        rw [← hm.add
          (fun i => m.ch_read ((hr i).equiv e).fst (dependsOn_univ _))
          (fun i => m.ch_read ((hr i).equiv e).snd (dependsOn_univ _))]
        refine congrArg mix (funext fun i => (m.read_equiv (hr i) e).symm.trans ?_)
        exact m.read_prod (r := fun w => (e (r i w)).1) (s := fun w => (e (r i w)).2)
          ((hr i).equiv e)
      rw [eq _ hr, eq _ hs, Nat.cast_succ, add_mul, one_mul, add_comm (↑n * _ : ℝ)]
      refine (dist_cadd_le ..).trans (add_le_add
        (mixer_bit hm ht (fun i => ((hr i).equiv e).fst) (fun i => ((hs i).equiv e).fst) ?_)
        (ih (fun i => ((hr i).equiv e).snd) (fun i => ((hs i).equiv e).snd) ?_))
      all_goals
        intro i
        refine le_trans (prob_mono ?_) (h i)
        intro w ne eq
        exact ne (by rw [eq])

lemma Mixer.dist_le [Nonempty ι] (ht : m.Tensor)
    {r s : ι → TapeBits → α} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      100 * √(rate X) * Real.log (Nat.card α) * √√ρ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨n,hn⟩ := (hr i).card_pow_two
  have := (hr i).finite
  obtain ⟨e⟩ : Nonempty (α ≃ (Fin n → Bool)) :=
    Finite.card_eq.mp (by simp [hn])
  simp_rw [← fun i => m.read_equiv (hr i) e, ← fun i => m.read_equiv (hs i) e]
  refine (mixer_bits hm ht n (fun i => (hr i).equiv e) (fun i => (hs i).equiv e)
    (by simpa)).trans ?_
  rw [hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have le : 16 ≤ 100 * Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  convert mul_le_mul_of_nonneg_right le
    (show 0 ≤ n * √(rate X) * √√ρ by positivity) using 1 <;> ring

end Rare

lemma Meter.Tensor.dist_read_le (ht : m.Tensor)
    {r s : TapeBits → α} (hr : Balanced r) (hs : Balanced s)
    (h : prob (fun w => r w ≠ s w) ≤ ρ) :
    dist (m.read r) (m.read s) ≤
      100 * √(rate X) * Real.log (Nat.card α) * √√ρ := by
  have hm : Rare.Mixer m (fun x : Unit → X => x ()) := {
    add := fun _ _ => rfl
    gates := fun _ {_ _} _ _ => dist_gateAct .. }
  exact hm.dist_le ht (r := fun _ => r) (s := fun _ => s) (fun _ => hr) (fun _ => hs) (fun _ => h)

end Conjectures.Bsd.ShaPackA

/- Flags/GaussianClip -/
namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {X : Type u} [Flags X]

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

end Conjectures.Bsd.SeedC03.ShaFiniteness

/- Ops/Cash -/
namespace Conjectures.Bsd.ShaPackA.Ops
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set MeasureTheory

variable {X I : Type*} [Flags X] [Fintype I]

structure CashLaw (w : I → ℝ) (D : Set X) (p : (I → X) → X) : Prop where
  pos : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  sup_mem : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ⊔ y ∈ D
  shift_mem : ∀ ⦃x⦄, x ∈ D → ∀ r, shift x r ∈ D
  mono : ∀ ⦃x y⦄, (∀ i, x i ∈ D) → (∀ i, y i ∈ D) → x ≤ y → p x ≤ p y
  cash : ∀ ⦃x⦄, (∀ i, x i ∈ D) → ∀ r : I → ℝ,
    p (fun i => shift (x i) (r i)) = shift (p x) (∑ i, w i * r i)
  trace : ∀ ⦃x⦄, (∀ i, x i ∈ D) → len (p x) = ∑ i, w i * len (x i)

namespace CashLaw

variable {w : I → ℝ} {D : Set X} {p : (I → X) → X}
variable {x y : I → X} (q : CashLaw w D p)
include q

lemma gap_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) :
    gap (p x) (p y) ≤ ∑ i, w i * gap (x i) (y i) := by
  have hz : ∀ i, (x ⊔ y) i ∈ D := fun i => q.sup_mem (hx i) (hy i)
  rw [gap_eq_sup]
  refine (sub_le_sub (len_mono (sup_le (q.mono hx hz le_sup_left)
    (q.mono hy hz le_sup_right))) le_rfl).trans_eq ?_
  rw [q.trace hz, q.trace hy]
  simp only [gap_eq_sup, mul_sub, Finset.sum_sub_distrib, Pi.sup_apply]

lemma call_le (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) (r : I → ℝ) :
    call (p x) (p y) (∑ i, w i * r i) ≤ ∑ i, w i * call (x i) (y i) (r i) := by
  rw [call, ← q.cash hx]
  exact q.gap_le hy fun i => q.shift_mem (hx i) (r i)

end CashLaw
end Conjectures.Bsd.ShaPackA.Ops

/- Base -/
namespace Conjectures.Bsd.ShaPackA.Param

variable (u : Param)

theorem X_gt : 1 < u.X := lt_trans (by norm_num) u.X_large
theorem X_pos : 0 < u.X := zero_lt_one.trans u.X_gt
theorem h_pos : 0 < u.h := Real.log_pos u.X_gt

theorem card_Γ : Nat.card u.Γ = u.D ^ 2 := by
  rw [Γ, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, pow_two]

theorem natural_level {m k : ℕ} (h : m = 2 ^ (k*u.t)) : m = u.r ^ k := by
  rw [r_eq, ← pow_mul, mul_comm u.t k, h]

theorem g_eq : u.g = 40000000000 * u.h := by
  have log_eq {m k : ℕ} (h : m = 2 ^ (k*u.t)) :
      Real.log (m : ℝ) = k * u.h := by
    rw [u.natural_level h, Nat.cast_pow, Real.log_pow]
    rfl
  rw [g, card_Γ, Nat.cast_pow, Real.log_pow, log_eq u.D_dyadic]
  norm_num [B]
  ring

theorem g_pos : 0 < u.g := by
  rw [u.g_eq]
  exact mul_pos (by norm_num) u.h_pos

theorem regular_ratio {c : ℝ} (h : c ≤ 1e100) : (c*u.h)/u.h ≤ u.P := by
  rw [mul_div_cancel_right₀ _ u.h_pos.ne']
  with_reducible exact h.trans u.P_large.le

end Conjectures.Bsd.ShaPackA.Param

/- Flags/ScaledRead -/
namespace Conjectures.Bsd.ShaPackA

open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory

variable (u : Param)

def Param.ratio := (Real.sqrt u.h)⁻¹

lemma Param.ratio_pos : 0 < u.ratio := inv_pos.mpr (Real.sqrt_pos.mpr u.h_pos)

lemma Param.ratio_sq : u.ratio ^ 2 = u.h⁻¹ := by
  rw [Param.ratio, inv_pow, Real.sq_sqrt u.h_pos.le]

namespace Meter

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {X : Type*} [Flags X] (m : Meter X)

lemma size_dil_read_sq (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    size (dil c (m.read r)) ^ 2 = rate X * (c ^ 2 * Real.log (Nat.card α)) := by
  rw [size_dil hc, mul_pow, m.size_read_sq hr, mul_left_comm]

lemma law_dil_read (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    displ 0 (dil c (m.read r)) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (c ^ 2 * Real.log (Nat.card α)).toNNReal := by
  obtain ⟨g, q, e⟩ := m.exists_read_reg hr
  rw [e, act, ← gateAct_dil, marginal_gateAct, ← m.dial_smul hc, m.dial_law,
    varianceBits_smul, q.variance]

def f (m : Meter X) (u : Param) (r : TapeBits → α) : X :=
  dil u.ratio (m.read r)

lemma size_f_sq (hr : Balanced r) :
    size (m.f u r) ^ 2 = rate X * (Real.log (Nat.card α) / u.h) := by
  rw [f, m.size_dil_read_sq hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

lemma law_f (hr : Balanced r) :
    displ 0 (m.f u r) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (Real.log (Nat.card α) / u.h).toNNReal := by
  rw [f, m.law_dil_read hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

@[simp] lemma len_f (r : TapeBits → α) : len (m.f u r) = 0 := by
  simp [f, len_dil u.ratio_pos.le]

lemma dist_f (r : TapeBits → α) (s : TapeBits → β) :
    dist (m.f u r) (m.f u s) = u.ratio * dist (m.read r) (m.read s) := by
  rw [f, f, dist_dil u.ratio_pos.le]

lemma dist_f_sq (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    dist (m.f u r) (m.f u s) ^ 2 =
      rate X * ((Real.log (Nat.card α) - Real.log (Nat.card β)) / u.h) := by
  rw [dist_f, mul_pow, m.dist_read_sq hr hs h, u.ratio_sq]
  ring

lemma pair_f (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    pair (m.f u r) (m.f u s) =
      rate X * (Real.log (Nat.card β) / u.h) := by
  rw [f, f, pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le, m.pair_read hr hs h,
    ← mul_assoc, ← sq, u.ratio_sq]
  ring

lemma ch_f (hr : Balanced r) {I : Set ℕ} (d : DependsOn r I) : m.Ch I (m.f u r) :=
  (m.ch_read hr d).dil _

lemma f_congr (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s x = s y) : m.f u r = m.f u s :=
  congrArg _ (m.read_congr hr hs h)

lemma f_reg (q : Reg α) : m.f u q = dil u.ratio (m.dial (ones q.bits)) := by
  rw [f, m.read_reg]

lemma act_f (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    m.act g (m.f u r) = m.f u s := by
  rw [f, f, ← m.act_read g hr hs h, act, gateAct_dil]

lemma act_f_eq (hr : Balanced r) (g : Gate) :
    m.act g (m.f u r) = m.f u (fun w => r (g⁻¹ w)) :=
  m.act_f u g hr (hr.gate _) (by simp)

lemma f_prod (h : Balanced (fun w => (r w, s w))) :
    m.f u (fun w => (r w, s w)) = cadd (m.f u r) (m.f u s) := by
  rw [f, f, f, m.read_prod h, dil_cadd]

end Meter
end Conjectures.Bsd.ShaPackA

/- Edge/Packet -/
namespace Conjectures.Bsd.ShaPackA
namespace Packet
variable {u : Param} (p : Packet u)
lemma bits_eq : p.bits = p.m.bits ∪ p.b.bits := rfl

lemma m_subset : p.m.bits ⊆ p.bits := Finset.subset_union_left

lemma b_subset : p.b.bits ⊆ p.bits := Finset.subset_union_right

lemma full_apply (w : TapeBits) : p.full w = (p.m w, p.b w) := rfl

lemma tag_dep (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : DependsOn (p.tag q e) p.bits := by
  intro x y hxy
  have h := p.full.dep hxy
  rw [full_apply, full_apply, Prod.mk.injEq] at h
  rw [tag, tag, h.1, h.2]

def retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    ((u.Box × u.Γ) × Fin u.r) ≃ u.Box × (u.Γ × Fin u.r) where
  toFun r := (r.1.1, Conjectures.Bsd.ShaPackA.tag q e r.1.1 r.1.2 r.2, r.2)
  invFun s := ((s.1, s.2.1 - Conjectures.Bsd.ShaPackA.tag q e s.1 0 s.2.2), s.2.2)
  left_inv := by intro r; simp [Conjectures.Bsd.ShaPackA.tag]
  right_inv := by intro s; simp [Conjectures.Bsd.ShaPackA.tag]

lemma balanced_retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    Balanced (fun w => ((p.m w).1, p.tag q e w, p.b w)) :=
  p.full.balanced.equiv (retag q e)

lemma balanced_tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : Balanced (p.tag q e) :=
  (p.balanced_retag q e).snd.fst

lemma exists_subset (u : Param) {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : Packet u, ↑p.bits ⊆ I := by
  obtain ⟨b, hb⟩ := Reg.exists_subset ((Nat.card_fin u.r).trans u.r_eq) hI
  have hm : ∃ n : ℕ, Nat.card (u.Box × u.Γ) = 2 ^ n := by
    rw [Nat.card_prod, u.card_Γ, Param.Box, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      u.D_dyadic, u.W_dyadic, ← pow_mul, ← pow_mul, ← pow_add]
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := Reg.exists_subset hm.choose_spec (hI.sdiff b.bits.finite_toSet)
  refine ⟨⟨m, b, Finset.disjoint_left.mpr (fun _ hi => (hm hi).2)⟩, ?_⟩
  rw [bits_eq, Finset.coe_union]
  exact Set.union_subset (hm.trans Set.sdiff_subset) hb

instance : Nonempty (Packet u) := ⟨(exists_subset u Set.infinite_univ).choose⟩

lemma exists_disjoint (u : Param) (S : Finset ℕ) : ∃ p : Packet u, Disjoint p.bits S := by
  obtain ⟨p, hp⟩ := exists_subset u S.finite_toSet.infinite_compl
  exact ⟨p, Finset.disjoint_left.mpr (fun _ hi => hp hi)⟩

lemma exists_family (u : Param) (ι : Type*) [Countable ι] {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : ι → Packet u, Pairwise (fun i j => Disjoint (p i).bits (p j).bits) ∧
      ∀ i, ↑(p i).bits ⊆ I := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι × ℕ)
  let f (i : ι) (n : ℕ) := ((hI.natEmbedding I) (e (i, n))).1
  have inj {i j : ι} {n m} (h : f i n = f j m) : i = j ∧ n = m :=
    Prod.mk.inj <| he <| (hI.natEmbedding I).injective <| Subtype.ext h
  choose p hp using fun (i : ι) => exists_subset u (Set.infinite_range_of_injective
    (f := f i) (fun _ _ h => (inj h).2))
  refine ⟨p, ?_, fun i => (hp i).trans ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n, rfl⟩ := hp i hx
    obtain ⟨m, h⟩ := hp j hx'
    exact hij (inj h.symm).1
  · rintro _ ⟨_, rfl⟩
    exact Subtype.property _

end Packet
end Conjectures.Bsd.ShaPackA

/- Edge/Rays -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory

abbrev Dir (u : Param) := Fin u.d → ℤ
abbrev Key (u : Param) := Fin u.d → u.Γ

variable {u : Param} {X : Type*} [Flags X]
  (m : Meter X) (p : Packet u) (q : Key u) (e : Dir u)

def joint (w : TapeBits) := (p.tag q e w, p.b w)

lemma balanced : Balanced (joint p q e) := (p.balanced_retag q e).snd

lemma joint_dep : DependsOn (joint p q e) p.bits :=
  (p.tag_dep q e).prod (p.b.dep.mono p.b_subset)

def code : u.Γ := ∑ i, e i • q i

lemma tag_code (w) :
    p.tag q e w = p.tag q 0 w + (p.b w : ℤ) • code q e := by
  simp only [Packet.tag, tag, Pi.zero_apply, mul_zero, add_zero, add_smul, mul_smul,
    Finset.sum_add_distrib, code, Finset.smul_sum]
  abel

lemma tag_base : DependsOn (p.tag q 0) p.m.bits := by
  intro x y h
  simp [Packet.tag, tag, p.m.dep h]

def root := m.f u (joint p q 0)

def point := m.f u (p.tag q e)

def bit := m.f u p.b

def cell : Option u.Γ → X
  | none => root m p q
  | some c => point m p q (Function.invFun (code q) c)

lemma point_ch : m.Ch p.bits (point m p q e) :=
  m.ch_f u (p.balanced_tag q e) (p.tag_dep q e)

lemma base_ch : m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u (p.balanced_tag q 0) (tag_base p q)

lemma bit_ch : m.Ch p.b.bits (bit m p) :=
  m.ch_f u p.b.balanced p.b.dep

lemma cell_ch : ∀ c, m.Ch p.bits (cell m p q c)
  | none => m.ch_f u (balanced ..) (joint_dep ..)
  | some _ => point_ch ..

lemma cell_center (c) : len (cell m p q c) = 0 := by
  cases c <;> exact m.len_f ..

lemma cell_code : cell m p q (some (code q e)) = point m p q e := by
  rw [cell, point, point]
  refine congrArg (m.f u) (funext fun w => ?_)
  rw [tag_code _ _ e, tag_code, Function.apply_invFun_apply (f := code q)]

lemma split : root m p q = cadd (point m p q e) (bit m p) := by
  have eq := m.f_congr u (balanced p q 0) (balanced p q e) (fun x y => by
    rw [joint, joint, joint, joint, tag_code p q e x, tag_code p q e y]
    simp only [Prod.mk.injEq, and_congr_left_iff]
    intro h; rw [h, add_left_inj])
  exact eq.trans (m.f_prod u (balanced ..))

lemma bit_size (hn : rate X = 1) : size (bit m p) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit, m.size_f_sq u p.b.balanced, hn, one_mul, one_pow, Nat.card_fin]
  exact div_self u.h_pos.ne'

lemma bit_law (hn : rate X = 1) : displ 0 (bit m p) = gaussianReal 0 1 := by
  rw [bit, m.law_f u p.b.balanced, hn, ENNReal.ofReal_one, one_smul, Nat.card_fin,
    show Real.log u.r = u.h from rfl, div_self u.h_pos.ne', Real.toNNReal_one]

lemma cell_law (hn : rate X = 1) (c) :
    ∃ V : NNReal, (V:ℝ) ≤ u.P ∧ displ 0 (cell m p q c) = gaussianReal 0 V := by
  cases c with
  | some _ =>
    rw [cell, point, m.law_f u (p.balanced_tag ..), hn, ENNReal.ofReal_one, one_smul]
    refine ⟨_, ?_, rfl⟩
    change ((u.g/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (div_nonneg u.g_pos.le u.h_pos.le), u.g_eq]
    exact u.regular_ratio (by norm_num)
  | none =>
    rw [cell, root, m.law_f u (balanced ..), hn, ENNReal.ofReal_one, one_smul, Nat.card_prod,
      Nat.card_fin, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := u.Γ)).ne')
        (by exact_mod_cast u.r_pos.ne')]
    refine ⟨_, ?_, rfl⟩
    change (((u.g + u.h)/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (div_nonneg (add_pos u.g_pos u.h_pos).le u.h_pos.le),
      u.g_eq, ← add_one_mul]
    exact u.regular_ratio (by norm_num)

lemma displ_add_left [ScoreTheory X] (x y : X) :
    displ x (cadd x y) = displ 0 y := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, law⟩ := h.scores
  have e := law.map_diff hx (h.flat.cadd_mem hx hy)
  have f := law.map_eval hy
  rw [ENNReal.ofReal_one, one_smul] at e f
  rw [← e, ← f]
  refine MeasureTheory.Measure.map_congr ((law.ae_cadd hx hy).mono fun ω hw => ?_)
  dsimp only
  rw [hw, add_sub_cancel_left]

lemma point_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) :
    displ (root m p q) (point m p q e) = gaussianReal 0 1 := by
  rw [← displ_rev, split m p q e, displ_add_left, bit_law _ _ hn, gaussianReal_map_neg, neg_zero]

lemma cell_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) (c) :
    displ (cell m p q none) (cell m p q (some c)) = gaussianReal 0 1 :=
  point_diff m p q _ hn

end Conjectures.Bsd.ShaPackA.Edge

namespace Conjectures.Bsd.ShaPackA.Thermal.Level

open Real

variable (l : Level)

lemma card_bounds :
    l.val 95 ≤ l.val 100 * log 2 ∧ l.val 100 * log 2 ≤ l.val 105 := by
  have a := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at a
  have b := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  constructor
  · have he := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith only [a])
      (l.pos 100).le
    linarith only [he, l.gap (i := 95) (j := 100) (a := 2) (by decide) (by norm_num)]
  · exact (mul_le_of_le_one_right (l.pos _).le (by linarith only [b])).trans
      (l.increasing.monotone (by decide))

lemma shift_bound {x : ℝ} (hx : x ≤ l.val 1) :
    l.val 100 * (x / l.val 60001) ≤ 1 / l.val 59000 := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (l.pos 60001) (l.pos 59000)).mpr
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (l.pos _).le)
    (l.pos _).le).trans ?_
  rw [l.mul, l.mul]
  exact l.increasing.monotone (by decide)

lemma inverse_sqrt (n : ℕ) :
    √(1 / l.val (n+n)) = 1 / l.val n := by
  rw [l.add n n, ← sq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (l.pos _).le]

lemma price_bound {h r : ℝ} (hh : 0 < h) (hh' : h ≤ l.val 1) (hr' : r ≤ 1) :
    r * (100 * √1 * (40000000000 * h) * √√(1 / l.val 59000)) ≤ 1 / l.val 10000 := by
  rw [Real.sqrt_one, mul_one, l.inverse_sqrt 29500, l.inverse_sqrt 14750]
  have hi := l.inv_pos 14750
  refine (mul_le_of_le_one_left (by positivity) hr').trans ?_
  have ht := l.gap (i := 1+10000) (j := 14750) (a := 4000000000000)
    (by decide) (by norm_num)
  rw [l.add] at ht
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (l.pos _) (l.pos _)).mpr
  linarith only [ht, mul_le_mul_of_nonneg_right hh' (l.pos 10000).le]

lemma two_inv {n m : ℕ} (h : m < n) :
    1 / l.val n + 1 / l.val n ≤ 1 / l.val m := by
  linarith only [l.compare_inv n m h, l.inv_pos n]

lemma digit_bound {h : ℝ} (hh : h ≤ l.val 1) :
    h * (1 / l.val 10000 + 2 / l.val 6 + 1 / l.val 10000) ≤ 1 / l.val 4 := by
  rw [show 2 / l.val 6 = 2 * (1 / l.val 6) by ring]
  have := l.inv_pos 6
  have := l.inv_pos 10000
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  linarith only [l.compare 1 10000 4 (by decide), l.compare 1 6 4 (by decide), l.inv_pos 4]

end Conjectures.Bsd.ShaPackA.Thermal.Level

namespace Conjectures.Bsd.ShaPackA.Param

open Real

variable (u : Param)

def seq : Thermal.Level := Thermal.levels u

lemma P_eq : u.P = u.seq.val 1 := by
  change u.P = u.P ^ (1:ℕ)
  rw [pow_one]

lemma X_le : u.X ≤ u.seq.val 1 := by
  have h (n : ℕ) (hn : n ≠ 0) : u.X ≤ u.X ^ n := le_self_pow₀ u.X_gt.le hn
  rw [← P_eq]
  unfold P
  with_reducible exact h 100 (by decide)

lemma h_le : u.h ≤ u.seq.val 1 :=
  (log_le_sub_one_of_pos u.X_pos).trans ((sub_le_self _ zero_le_one).trans u.X_le)

lemma ratio_le : u.ratio ≤ 1 := by
  have he : Real.exp 1 < u.X := lt_trans Real.exp_one_lt_d9 (lt_trans (by norm_num) u.X_large)
  have hh : 1 < u.h := (Real.lt_log_iff_exp_lt u.X_pos).mpr he
  unfold ratio
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh.le)

lemma seq_eq (n : ℕ) : u.seq.val n = (u.r : ℝ) ^ (100*n) :=
  (pow_mul (u.r : ℝ) 100 n).symm

lemma read_count {z n : ℕ} (h : z = 2 ^ ((100*n)*u.t)) :
    (z:ℝ) = u.seq.val n := by
  rw [u.seq_eq, u.natural_level h, Nat.cast_pow]

lemma d_size : (u.d : ℝ) = u.seq.val 100 := u.read_count u.d_dyadic

lemma W_size : (u.W : ℝ) = u.seq.val 60001 := u.read_count u.W_dyadic

end Conjectures.Bsd.ShaPackA.Param

/- Edge/Shift -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

abbrev Vertex (u : Param) := Fin u.d → Fin 2

variable {u : Param}

def dir (i : Vertex u) : Dir u := fun k => i k

lemma edge {i j : Vertex u} (h : i ≠ j) : IsEdge (dir i - dir j) := by
  refine ⟨fun k => ?_, sub_ne_zero.mpr (fun eq => h ?_)⟩
  · change |(i k:ℤ) - j k| ≤ 1
    rw [abs_le]
    omega
  · funext k
    apply Fin.ext
    exact_mod_cast show (i k:ℤ) = (j k:ℤ) from congrFun eq k

lemma log_card : Real.log (Fintype.card (Vertex u)) ∈ Set.Icc (u.P^95) (u.P^105) := by
  unfold Vertex
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [u.d_size]
  exact u.seq.card_bounds

lemma r_lt_W : u.r < u.W := by
  have ht : 0 < u.t := by
    have hp := (Real.exp_pos _).trans_le u.t_big
    exact_mod_cast hp
  rw [u.r_eq, u.W_dyadic]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma step_lt (i : Vertex u) (b : Fin u.r) (k : Fin u.d) : (b:ℕ) * (i k:ℕ) < u.r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (i k:ℕ) ≤ 1 by omega))
    (by rw [mul_one]; exact b.isLt)

def step (i : Vertex u) (b : Fin u.r) : u.Box :=
  fun k => ⟨_, (step_lt i b k).trans r_lt_W⟩

lemma tag_sub (q : Key u) (i : Vertex u) (e : Dir u) (x : u.Box) (z : u.Γ)
    (b : Fin u.r) (hx : ∀ k, u.r ≤ (x k:ℕ)) :
    tag q e (x - step i b) z b = tag q (e - dir i) x z b := by
  rw [tag, tag]
  refine congrArg (· + z) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg (fun c : ℤ => c • q k) ?_
  have h : step i b k ≤ x k := (step_lt i b k).le.trans (hx k)
  rw [Pi.sub_apply, Fin.sub_val_of_le h, Nat.cast_sub h, Pi.sub_apply]
  simp only [step, dir, Nat.cast_mul]
  ring

def rotate (i : Vertex u) : Equiv.Perm ((u.Box × u.Γ) × Fin u.r) where
  toFun w := ((w.1.1 - step i w.2, w.1.2), w.2)
  invFun w := ((w.1.1 + step i w.2, w.1.2), w.2)
  left_inv := by intro w; simp
  right_inv := by intro w; simp

variable (p : Packet u)

lemma boundary :
    prob (fun w => ∃ k, ((p.m w).1 k:ℕ) < u.r) ≤ 1/u.P^59000 := by
  refine (prob_exists_le (fun k w => ((p.m w).1 k:ℕ) < u.r)).trans ?_
  have e (k : Fin u.d) : prob (fun w => ((p.m w).1 k:ℕ) < u.r) = (u.r:ℝ)/u.W := by
    let b : Fin u.W := ⟨u.r, r_lt_W⟩
    have he : Finset.univ.filter (· < b) = Finset.Iio b := by ext; simp
    refine ((p.m.balanced.fst.apply k).prob_eq_frac (· < b)).trans ?_
    rw [frac_card, he, Fin.card_Iio, Fintype.card_fin]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [u.d_size, u.W_size]
  exact u.seq.shift_bound u.X_le

lemma gate (i : Vertex u) : ∃ g : Gate,
    (∀ w, p.b (g⁻¹ w) = p.b w) ∧
    ∀ (q : Key u) (e : Dir u),
      prob (fun w => p.tag q e (g⁻¹ w) ≠ p.tag q (e - dir i) w) ≤ 1/u.P^59000 := by
  obtain ⟨g, hg⟩ := p.full.balanced.exists_gate (p.full.balanced.equiv (rotate i))
  have hm (w) : p.m (g w) = ((p.m w).1 - step i (p.b w), (p.m w).2) :=
    congrArg Prod.fst (hg w)
  have hb (w) : p.b (g w) = p.b w := congrArg Prod.snd (hg w)
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv]
  refine ⟨hb, fun q e => (prob_mono ?_).trans (boundary p)⟩
  intro w h
  by_contra! hx
  rw [Packet.tag, hm, hb, Packet.tag] at h
  exact h (tag_sub _ _ _ _ _ _ hx)

end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Price -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Real

variable {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : Param} (p : Packet u) (q : V → Key u)

def R := T.phi (fun v => root s.meter p (q v))

def E (e) := T.phi (fun v => point s.meter p (q v) e)

lemma phi_bit : T.phi (fun _ => bit s.meter p) = bit s.meter p := by
  obtain ⟨c,_,hc⟩ := bit_ch s.meter p
  rw [←hc, T.law.diag]

lemma R_eq : R T p q = cadd (E T p q 0) (bit s.meter p) := by
  unfold R E
  simp_rw [fun v => split s.meter p (q v) 0]
  rw [T.phi_add (Finset.disjoint_coe.mpr p.disj) (fun _ => base_ch ..) (fun _ => bit_ch ..),
    phi_bit]

lemma base_dist : dist (R T p q) (E T p q 0) = 1 := by
  rw [R_eq, dist_cadd_left, bit_size _ _ s.normalized]

lemma phi_gate (g : Gate) {x y : V → s.X} {a : ℝ}
    (h : ∀ v, dist (s.meter.act g (x v)) (y v) ≤ a) :
    dist (s.meter.act g (T.phi x)) (T.phi y) ≤ a := by
  rw [← T.law.act]
  refine (T.law.lip ..).trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul, s.w_sum, one_mul]

lemma translate (i : Vertex u) : ∃ g : Gate,
    dist (s.meter.act g (R T p q)) (R T p q) ≤ 1/u.P^10000 ∧
    ∀ e, dist (s.meter.act g (E T p q e)) (E T p q (e - dir i)) ≤ 1/u.P^10000 := by
  obtain ⟨g, hb, hg⟩ := gate p i
  have hbit : s.meter.act g (bit s.meter p) = bit s.meter p := by
    rw [bit, s.meter.act_f_eq _ p.b.balanced, funext hb]
  have pointwise (v e) : dist (s.meter.act g (point s.meter p (q v) e))
      (point s.meter p (q v) (e - dir i)) ≤ 1/u.P^10000 := by
    rw [point, point, s.meter.act_f_eq _ (p.balanced_tag ..), s.meter.dist_f]
    refine (mul_le_mul_of_nonneg_left (T.tensor.dist_read_le ((p.balanced_tag ..).gate _)
      (p.balanced_tag ..) (hg (q v) e)) u.ratio_pos.le).trans ?_
    rw [s.normalized, ← Param.g, u.g_eq]
    exact u.seq.price_bound u.h_pos u.h_le u.ratio_le
  refine ⟨g, phi_gate T g (fun v => ?_), fun e => phi_gate T g (fun v => pointwise v e)⟩
  nth_rw 1 [split s.meter p (q v) 0]
  unfold Meter.act at hbit ⊢
  rw [gateAct_cadd, hbit, split s.meter p (q v) (0 - dir i)]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact pointwise v 0

lemma radius (i : Vertex u) :
    1 - 1/u.P^2000 ≤ dist (R T p q) (E T p q (dir i)) := by
  obtain ⟨g, hr, he⟩ := translate T p q i
  have h := dist_triangle4 (R T p q) (s.meter.act g (R T p q))
    (s.meter.act g (E T p q (dir i))) (E T p q 0)
  rw [base_dist, dist_comm (R ..), dist_gateAct] at h
  specialize he (dir i)
  rw [sub_self] at he
  have : 1 / u.P^10000 + 1 / u.P^10000 ≤ 1/u.P^2000 := u.seq.two_inv (n := 10000) (m := 2000) (by decide)
  linarith

lemma digit (e) : T.digit q p e = u.h * (
    pair (E T p q e) (s.meter.f u p.full) - pair (E T p q e) (s.meter.f u p.m)) := by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y : s.X) : u.h * pair (dil u.ratio x) (dil u.ratio y) = pair x y := by
    rw [pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le,
      ← mul_assoc u.ratio, ← sq, u.ratio_sq, mul_inv_cancel_left₀ u.h_pos.ne']
  rw [mul_sub, eq, eq]
  rfl

lemma full : s.meter.f u p.full = cadd (s.meter.f u p.m) (s.meter.f u p.b) :=
  s.meter.f_prod _ p.full.balanced

lemma base_pair :
    pair (E T p q 0) (s.meter.f u p.full) = pair (E T p q 0) (s.meter.f u p.m) := by
  have on : T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _ => base_ch ..)
  have h := T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u p.b.balanced p.b.dep))
  rw [full]
  simpa using h

lemma digit_le (e) : |T.digit q p e| ≤ u.h * dist (E T p q e) (E T p q 0) := by
  have h := four_point (E T p q e) (E T p q 0) (s.meter.f u p.full) (s.meter.f u p.m)
  have k := four_point (E T p q 0) (E T p q e) (s.meter.f u p.full) (s.meter.f u p.m)
  have d : dist (s.meter.f u p.full) (s.meter.f u p.m) = 1 := by
    rw [full, dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d, base_pair] at h k
  rw [digit, abs_mul, abs_of_pos u.h_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) u.h_pos.le

lemma digit_small (i j : Vertex u)
    (h : dist (E T p q (dir i)) (E T p q (dir j)) ≤ 2/u.P^6) :
    |T.digit q p (dir i - dir j)| ≤ 1/u.P^4 := by
  obtain ⟨g, -, hg⟩ := translate T p q j
  have tri := dist_triangle4 (E T p q (dir i - dir j)) (s.meter.act g (E T p q (dir i)))
    (s.meter.act g (E T p q (dir j))) (E T p q 0)
  rw [dist_gateAct] at tri
  have hj := hg (dir j)
  rw [sub_self] at hj
  have b := tri.trans (add_le_add (add_le_add ((dist_comm ..).trans_le (hg (dir i))) h) hj)
  refine (digit_le ..).trans ((mul_le_mul_of_nonneg_left b u.h_pos.le).trans ?_)
  exact u.seq.digit_bound u.h_le

end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Moment -/
namespace Conjectures.Bsd.ShaPackA.Edge

open MeasureTheory ProbabilityTheory Real

structure Bill (μ : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  int : Integrable f μ
  bound : ∫ x, f x ∂μ ≤ a

def Moment (μ : Measure ℝ) (t c : ℝ) : Prop :=
  Bill μ (fun x => exp (t*x)) (exp c)

variable {μ ν : Measure ℝ} {a b : ℝ}

namespace Bill
variable {f g : ℝ → ℝ}

lemma weaken (h : Bill μ f a) (h' : a ≤ b) : Bill μ f b :=
  ⟨h.int, h.bound.trans h'⟩

lemma add (h : Bill μ f a) (k : Bill μ g b) : Bill μ (fun x => f x + g x) (a+b) :=
  ⟨h.int.add k.int, (integral_add h.int k.int).trans_le (add_le_add h.bound k.bound)⟩

lemma scale (h : Bill μ f a) (hb : 0 ≤ b) : Bill μ (fun x => b * f x) (b*a) :=
  ⟨h.int.const_mul _, (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left h.bound hb)⟩

lemma scale_iff (hb : 0 < b) : Bill μ (fun x => b * f x) (b*a) ↔ Bill μ f a := by
  refine ⟨fun h => ?_, (·.scale hb.le)⟩
  simpa only [inv_mul_cancel_left₀ hb.ne'] using h.scale (inv_nonneg.mpr hb.le)

lemma mono (h : Bill μ f a) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ f x) :
    Bill μ g a where
  int := h.int.mono' hg.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  bound := (integral_mono_of_nonneg (.of_forall h0) h.int (.of_forall hle)).trans h.bound

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a : ι → ℝ} (h : ∀ i, Bill μ (f i) (a i)) :
    Bill μ (fun x => ∑ i, f i x) (∑ i, a i) where
  int := integrable_finsetSum _ (fun i _ => (h i).int)
  bound := (integral_finsetSum _ (fun i _ => (h i).int)).trans_le
    (Finset.sum_le_sum fun i _ => (h i).bound)

lemma swap [SFinite μ] [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hn : ∀ x y, 0 ≤ f x y)
    (hint : ∀ x, Integrable (f x) ν) (h : Bill μ (fun x => ∫ y, f x y ∂ν) a) :
    Bill ν (fun y => ∫ x, f x y ∂μ) a := by
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨.of_forall hint, ?_⟩
    simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hn ..)] using h.int
  exact ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans_le h.bound⟩

lemma swap_iff [SFinite μ] [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hn : ∀ x y, 0 ≤ f x y)
    (hint : ∀ x, Integrable (f x) ν) (hint' : ∀ y, Integrable (fun x => f x y) μ) :
    Bill μ (fun x => ∫ y, f x y ∂ν) a ↔ Bill ν (fun y => ∫ x, f x y ∂μ) a :=
  ⟨swap f hc hn hint, swap (fun y x => f x y) (hc.comp continuous_swap) (fun _ _ => hn ..) hint'⟩

end Bill

namespace Moment

lemma weaken {t} (h : Moment μ t a) (h' : a ≤ b) : Moment μ t b :=
  Bill.weaken h (exp_le_exp.mpr h')

lemma conv [SFinite μ] [SFinite ν] {t} (h : Moment μ t a) (k : Moment ν t b) :
    Moment (μ.conv ν) t (a+b) := by
  rw [Moment, Measure.conv, exp_add]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, mul_add, exp_add]
    exact h.int.mul_prod k.int
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_add, exp_add]
    rw [integral_prod_mul (fun x => exp (t*x)) (fun x => exp (t*x))]
    exact mul_le_mul h.bound k.bound (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le

lemma gaussian (v : NNReal) (t : ℝ) : Moment (gaussianReal 0 v) t (v * t^2/2) := by
  refine ⟨integrable_exp_mul_gaussianReal t, le_of_eq ?_⟩
  rw [← show (0*t+v*t^2/2) = (v*t^2/2) by ring]
  exact congrFun mgf_fun_id_gaussianReal t

lemma spread {t s} (h : Moment μ (t*s) a) : Moment (μ.map (s * ·)) t a where
  int := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_assoc]
    exact h.int
  bound := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [← mul_assoc]
    exact h.bound

end Moment
end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Bound -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Real

private lemma kernel (x d : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun s => exp s * max (x - (r*s+d)) 0) ∧
    ∫ s, exp s * max (x - (r*s+d)) 0 = (r * exp (-d/r)) * exp (r⁻¹*x) := by
  let f := (Set.Ioi (0:ℝ)).indicator (fun t => exp (-t) * t)
  have hf : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    simpa using GammaIntegral_convergent (by norm_num : (0:ℝ)<1+1)
  have h1 : ∫ t, f t = 1 := by
    rw [integral_indicator measurableSet_Ioi]
    have h := Gamma_nat_eq_factorial 1
    rw [Gamma_eq_integral (by norm_num)] at h
    simpa using h
  let u := -d/r+r⁻¹*x
  have e (s) : exp s * max (x - (r*s+d)) 0 = (r * exp u) * f (u-s) := by
    rw [show x - (r*s+d) = r*(u-s) by unfold u; field_simp; ring]
    unfold f
    rcases lt_or_ge 0 (u-s) with hs | hs
    · rw [max_eq_left (mul_nonneg hr.le hs.le), Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
        ← show exp u * exp (-(u-s)) = exp s by rw [← exp_add]; ring_nf]
      ring
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le hs),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr hs), mul_zero, mul_zero]
  simp only [e]
  refine ⟨(hf.comp_sub_left u).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_left_eq_self, h1, mul_one, mul_assoc, ← exp_add]

structure Bnd {X : Type*} [WBT X] (x y : X) (r d : ℝ) : Prop where
  pos : 0 < r
  moment : Moment (displ x y) r⁻¹ (d/r)

variable {X : Type*} [WBT X] {x y z : X} {r d : ℝ}

def tent (x y : X) (r d s : ℝ) : ℝ := exp s * call x y (r*s+d)

lemma tent_meas (x y : X) (r d : ℝ) : Measurable (tent x y r d) :=
  (continuous_exp.mul (continuous_call.comp (show Continuous
    (fun s => (x,y,r*s+d)) by fun_prop))).measurable

lemma tent_nonneg (x y : X) (r d s : ℝ) : 0 ≤ tent x y r d s :=
  mul_nonneg (exp_pos _).le (call_nonneg ..)

namespace Bnd

lemma weaken (h : Bnd x y r d) {a} (ha : d ≤ a) : Bnd x y r a :=
  ⟨h.pos, h.moment.weaken (div_le_div_of_nonneg_right ha h.pos.le)⟩

variable [LawTheory X]

lemma tent_iff (hr : 0 < r) (a) :
    Bnd x y r d ↔ Bill volume (tent x y r a) (r * exp ((d-a)/r)) := by
  have e : tent x y r a = fun s => ∫ t, exp s * max (t - (r*s+a)) 0 ∂displ x y := by
    funext s
    rw [tent, integral_const_mul, ← displ_call, strike]
  rw [e, ← Bill.swap_iff (fun t s => exp s * max (t - (r*s+a)) 0)
    (by unfold Function.uncurry; fun_prop) (by intros; positivity)
    (fun t => (kernel t a hr).1)
    (fun s => (((displ_int x y).sub (integrable_const _)).sup
      (integrable_const _)).const_mul _)]
  simp only [(kernel _ _ hr).2]
  rw [show (d-a)/r = -a/r + d/r by ring, exp_add, ← mul_assoc, Bill.scale_iff (by positivity)]
  exact ⟨(·.moment), (fun h => ⟨hr,h⟩)⟩

lemma bill_iff (hr : 0 < r) : Bnd x y r d ↔ Bill volume (tent x y r d) r := by
  simpa using tent_iff (x := x) (y := y) (d := d) hr d

lemma bill (h : Bnd x y r d) : Bill volume (tent x y r d) r :=
  (bill_iff h.pos).mp h

lemma trans {s a} (h : Bnd x y r d) (k : Bnd y z s a) : Bnd x z (r+s) (d+a) := by
  refine (bill_iff (add_pos h.pos k.pos)).mpr
    ((h.bill.add k.bill).mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, tent, ← mul_add, show (r+s)*u+(d+a) = (r*u+d)+(s*u+a) by ring]
  exact mul_le_mul_of_nonneg_left (call_triangle ..) (exp_pos _).le

lemma mono_left (h : Bnd x y r d) (hle : x ≤ z) : Bnd z y r d := by
  refine (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, call_left, call_left]
  exact mul_le_mul_of_nonneg_left (gap_anti_right _ hle) (exp_pos _).le

omit [LawTheory X] in
private lemma union_call {ι : Type*} (x : X) (y : ι → X) {s : Finset ι} (hs : s.Nonempty)
    (t : ℝ) : call x (s.sup' hs y) t ≤ ∑ i ∈ s, call x (y i) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := call_sort x x (y a) (s.sup' hs y) t
    rw [inf_idem, sup_idem] at h
    exact (le_add_of_nonneg_left (call_nonneg ..)).trans h

lemma union {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → X} (h : ∀ i, Bnd x (y i) r d) :
    Bnd x (Finset.univ.sup' Finset.univ_nonempty y) r (d + r * log (Nat.card ι)) := by
  have hr := (h (Classical.arbitrary ι)).pos
  rw [tent_iff hr d, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne',
    Nat.card_eq_fintype_card, exp_log (by positivity)]
  have k := Bill.sum (fun i => (h i).bill)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at k
  refine k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_
  simp only [tent, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (union_call ..) (exp_pos _).le

lemma of_le (hn : rate X = 1) (hr : 0 < r) (h : y ≤ shift x d) : Bnd x y r d := by
  have ae : ∀ᵐ t ∂displ x y, exp (r⁻¹*t) ≤ exp (d/r) := by
    rw [div_eq_inv_mul]
    exact (displ_le h).mono fun _ ht => exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht (by positivity))
  refine ⟨hr, ⟨(integrable_const (exp (d/r))).mono' (by fun_prop) (by simpa using ae), ?_⟩⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    (integrable_const _) ae).trans_eq ?_
  rw [integral_const, displ_mass, hn, one_smul]

lemma self (hn : rate X = 1) (hr : 0 < r) (x : X) : Bnd x x r 0 :=
  of_le hn hr (by rw [shift_zero])

omit [LawTheory X] in
lemma gaussian (hr : 0 < r) {v : NNReal} (h : displ x y = gaussianReal 0 v) :
    Bnd x y r (v / (2*r)) := by
  refine ⟨hr, ?_⟩
  rw [h, show (v:ℝ)/(2*r)/r = v * r⁻¹^2 / 2 by ring]
  exact Moment.gaussian ..

end Bnd
end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Tiny -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Real Filter Topology

private lemma tiny {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : 0 ∈ interior (integrableExpSet id μ)) (hz : ∫ x, x ∂μ = 0)
    {c : ℝ} (hc : ∫ x, x^2 ∂μ < 2*c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Moment μ t (c * t^2) := by
  let f := mgf id μ - fun t => c * t^2
  have hd (n : ℕ) : iteratedDeriv n f 0 =
      (∫ x, x^n ∂μ) - c * ((2:ℕ).descFactorial n * (0:ℝ)^(2-n)) := by
    rw [iteratedDeriv_sub (analyticAt_mgf h).contDiffAt (by fun_prop),
      iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow, iteratedDeriv_mgf_zero h]
    rfl
  have hl : IsLocalMax f 0 := by
    apply isLocalMax_of_deriv_deriv_neg
    · rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ, hd]
      norm_num [Nat.descFactorial]
      linarith
    · rw [← iteratedDeriv_one, hd]
      simp [hz]
    · exact (analyticAt_mgf h).continuousAt.sub (by fun_prop)
  filter_upwards [hl, mem_interior_iff_mem_nhds.mp h] with t ht hi
  refine ⟨hi, le_trans ?_ (add_one_le_exp _)⟩
  simp only [f, Pi.sub_apply, mgf_zero] at ht
  change mgf id μ t ≤ _
  linarith

variable {X : Type*} [Flags X] {x y : X} {r r' d d' : ℝ}

lemma moment_dil {w t a} (hw : 0 ≤ w) (h : Moment (displ x y) (t*w) a) :
    Moment (displ (dil w x) (dil w y)) t a := by
  rw [displ_scale_dil _ _ hw]
  exact h.spread

variable [LawTheory X]

lemma Bnd.reverse (h : Bnd x y r d) : Moment (displ y x) (-r⁻¹) (d/r) := by
  have hm : Moment (displ x y) (-r⁻¹ * -1) (d/r) := by simpa using h.moment
  simpa only [neg_one_mul, displ_rev] using hm.spread

lemma Bnd.interior (h : Bnd x y r d) (k : Bnd y x r' d') :
    0 ∈ interior (integrableExpSet id (displ x y)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have l : -r'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr k.pos)
  exact mem_of_superset (Icc_mem_nhds l (inv_pos.mpr h.pos))
    (convex_integrableExpSet.ordConnected.out k.reverse.int h.moment.int)

lemma Bnd.eventually (h : Bnd x y r d) (k : Bnd y x r' d')
    (hn : rate X = 1) (hl : len x = len y) {s : ℝ} (hs : 0 < s) (hd : dist x y ≤ s) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w → Bnd (dil w x) (dil w y) s (s * w^2) := by
  have : (displ x y).real Set.univ = 1 := (displ_mass x y).trans hn
  have : IsProbabilityMeasure (displ x y) := ⟨by simpa using congrArg ENNReal.ofReal this⟩
  have hz : ∫ t, t ∂displ x y = 0 := by rw [displ_mean, hl, sub_self]
  have hc : ∫ t, t^2 ∂displ x y < 2 * s^2 := by
    rw [displ_second (bt_tight _) (bt_tight _)]
    exact (pow_le_pow_left₀ dist_nonneg hd _).trans_lt (by nlinarith)
  have ht : Tendsto (s⁻¹ * ·) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.const_mul s⁻¹
  filter_upwards [ht.eventually (tiny (h.interior k) hz hc)] with w hw hw'
  refine ⟨hs, moment_dil hw' ?_⟩
  rwa [show s * w^2 / s = s^2 * (s⁻¹*w)^2 by field_simp]

end Conjectures.Bsd.ShaPackA.Edge

namespace Conjectures.Bsd.ShaPackA.Thermal.Level

open Real
variable (l : Level)

lemma exp_reserve :
    2 * 2 * exp (-(l.val 1)) ≤ (1 / l.val 3000 / 2)^2 := by
  have hs : 13000 ≤ √(l.val 1) := (Real.le_sqrt (by norm_num) (l.pos 1).le).mpr
    (le_trans (by norm_num) l.large.le)
  have hlo : log (l.val 1) ≤ 2 * √(l.val 1) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (l.pos 1))
    rw [Real.log_sqrt (l.pos 1).le] at h
    linarith only [h]
  have h : 16 * (l.val 3000)^2 ≤ exp (l.val 1) := by
    have hp := l.pos 3000
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_mul (by norm_num)
      (by positivity), log_pow, l.log_eq 3000]
    norm_num
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
    have hk := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (l.val 1))
    rw [← sq, Real.sq_sqrt (l.pos _).le] at hk
    linarith only [he, hk, hs, hlo]
  rw [exp_neg]
  field_simp [l.pos 3000]
  linarith only [h]

lemma round_error :
    2 * (1 / l.val 2000 + 2 * (1 / l.val 3000)) ≤ 1 / l.val 1000 := by
  linarith only [l.compare_inv 2000 1000 (by decide), l.compare_inv 3000 1000 (by decide),
    l.inv_pos 1000]

lemma allowance_bound {h : ℝ} (hh : h ≤ l.val 1) :
    4 * (1 / l.val 3000 * l.val 2000) + 1 / l.val 3000 * l.val 105 +
      40000000000 * h ≤ l.val 2 := by
  have h1 := l.compare 2000 3000 0 (by decide)
  have h2 := l.compare 105 3000 0 (by decide)
  rw [l.unit, div_one] at h1 h2
  linarith only [hh, h1, h2, l.large, l.gap (i := 1) (j := 2)
    (a := 40000000001) (by decide) (by norm_num)]

end Conjectures.Bsd.ShaPackA.Thermal.Level

namespace Conjectures.Bsd.ShaPackA.Edge

/- Any nonempty finite alphabet within the entropy budget will do. -/
structure Alphabet where
  Γ : Type
  letters : Fintype Γ
  inhabited : Nonempty Γ
  seq : Thermal.Level
  bound : Real.log (Nat.card Γ) ≤ 40000000000 * seq.val 1

namespace Alphabet

variable (p : Alphabet)

instance : Fintype p.Γ := p.letters
instance : Nonempty p.Γ := p.inhabited

def g : ℝ := Real.log (Nat.card p.Γ)
def P : ℝ := p.seq.val 1

lemma g_nn : 0 ≤ p.g := Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := p.Γ))
lemma P_pos : 0 < p.P := p.seq.pos 1
lemma P_sq : 4*p.P ≤ p.seq.val 2 := (p.seq.gap (show 1 < 2 by decide) (by norm_num)).le

def ofParam (u : Param) : Alphabet where
  Γ := u.Γ
  letters := inferInstance
  inhabited := inferInstance
  seq := u.seq
  bound := by
    change u.g ≤ 40000000000 * u.seq.val 1
    rw [u.g_eq]
    exact mul_le_mul_of_nonneg_left u.h_le (by norm_num)

lemma ofParam_P (u : Param) : (ofParam u).P = u.P := u.P_eq.symm

end Alphabet

end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Round -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Real Filter Topology

universe u
variable (p : Alphabet)

def δ : ℝ := 1 / (p.seq.val 3000)

lemma δ_pos : 0 < δ p := p.seq.inv_pos 3000

lemma hasGrid :
    ∃ g : Levels, g.lo = -(2*p.P) ∧ g.hi = 2*p.P ∧ g.mesh ≤ δ p / 2 :=
  Levels.exists_fine (neg_le_self (mul_nonneg zero_le_two p.P_pos.le)) (half_pos (δ_pos p))

def grid := (hasGrid p).choose

variable {X : Type u} [Flags X]

def mesh (x : X) : X :=
  shift ((grid p).round x) (-len ((grid p).round x))

lemma mesh_len (hn : rate X = 1) (x : X) : len (mesh p x) = 0 := by
  simp [mesh, len_shift, hn]

lemma mesh_simple (x : X) : Simple (mesh p x) :=
  ((grid p).supports_round x).simple.shift _

lemma mesh_cut (x : X) (P : Obj X → Prop) (ht : P ⊤) (hb : P ⊥)
    (hx : ∀ t, P (cut x t)) (t) : P (cut (mesh p x) t) := by
  rw [mesh, cut_shift]
  exact ((grid p).supports_round x).cases_cut ht hb (fun i => by rw [Levels.cut_round]; apply hx) _

lemma grid_spec :
    (grid p).lo = -(2*p.P) ∧ (grid p).hi = 2*p.P ∧ (grid p).mesh ≤ δ p / 2 :=
  (hasGrid p).choose_spec

lemma mesh_cap (hn : rate X = 1) (x : X) : InCap (-((p.seq.val 2))) ((p.seq.val 2)) (mesh p x) := by
  have h := ((grid p).supports_round x).cap
  rw [(grid_spec p).1, (grid_spec p).2.1] at h
  have l := len_mono h.1
  have r := len_mono h.2
  rw [len_anchor, hn] at l r
  have : 4*p.P ≤ (p.seq.val 2) := p.P_sq
  refine (h.shift _).mono ?_ ?_ <;> linarith

private lemma clip_point {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (max (min t a) (-a) - t)^2 ≤ 2 * exp (-a) * (exp t + exp (-t)) := by
  have h (s) (hs : a ≤ s) : (s-a)^2 ≤ 2 * exp (-a) * exp s := by
    have k := pow_div_factorial_le_exp _ (sub_nonneg.mpr hs) 2
    norm_num [Nat.factorial] at k
    rw [mul_assoc, ←exp_add, neg_add_eq_sub]
    linarith
  rw [mul_add]
  rcases le_total a t with ht|ht
  · rw [min_eq_right ht, max_eq_left (by linarith), show (a-t)^2 = (t-a)^2 by ring]
    exact (h t ht).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left ht]
  rcases le_total (-a) t with h'|h'
  · rw [max_eq_left h', sub_self]
    rw [zero_pow (by decide)]
    positivity
  · rw [max_eq_right h', show -a-t = -t-a by ring]
    exact (h (-t) (by linarith)).trans (le_add_of_nonneg_left (by positivity))

variable {p} {x : X}

structure Regular (p : Alphabet) (x : X) : Prop where
  norm : rate X = 1
  center : len x = 0
  upper : Bnd 0 x 1 p.P
  lower : Bnd x 0 1 p.P

lemma Regular.clip_dist (h : Regular p x) :
    dist x (clip x (-(2*p.P)) (2*p.P)) ≤ δ p / 2 := by
  apply le_of_sq_le_sq _ (half_pos (δ_pos p)).le
  rw [dist_sq_clip]
  have plus : Bill (displ 0 x) (fun t => exp t) (exp p.P) := by
    simpa [Moment] using h.upper.moment
  have minus : Bill (displ 0 x) (fun t => exp (-t)) (exp p.P) := by
    simpa [Moment] using h.lower.reverse
  refine (((plus.add minus).scale (by positivity)).mono (by fun_prop)
    (fun _ => sq_nonneg _) (clip_point (mul_nonneg zero_le_two p.P_pos.le))).bound.trans ?_
  rw [← two_mul, mul_mul_mul_comm, ← exp_add, show -(2*p.P)+p.P = -p.P by ring]
  exact p.seq.exp_reserve

lemma Regular.dist_mesh (h : Regular p x) : dist x (mesh p x) ≤ δ p := by
  rw [dist_comm]
  have dc : dist (mesh p x) x ≤ dist ((grid p).round x) x := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [mesh, dist_sq_shift, h.norm, h.center]
    nlinarith
  have k := (grid p).dist_round_clip x
  rw [(grid_spec p).1, (grid_spec p).2.1, h.norm, sqrt_one, one_mul] at k
  exact dc.trans ((dist_triangle_right ..).trans ((add_le_add
    (k.trans (grid_spec p).2.2) h.clip_dist).trans_eq (add_halves _)))

lemma Regular.cost_mesh (h : Regular p x) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w →
      Bnd (dil w x) (dil w (mesh p x)) (δ p) (δ p * w^2) ∧
      Bnd (dil w (mesh p x)) (dil w x) (δ p) (δ p * w^2) := by
  have l : len x = len (mesh p x) := h.center.trans (mesh_len p h.norm x).symm
  have cap := mesh_cap p h.norm x
  have f := h.lower.trans (Bnd.of_le h.norm one_pos cap.2)
  have g : 0 ≤ shift (mesh p x) ((p.seq.val 2)) := by
    refine le_trans ?_ (shift_le_shift cap.1 (le_refl ((p.seq.val 2))))
    rw [anchor, shift_shift, neg_add_cancel, shift_zero]
  have g' := (Bnd.of_le h.norm one_pos g).trans h.upper
  have go {a : ℝ} (ha : 0 < a) (hb : dist x (mesh p x) ≤ a) :=
    (f.eventually g' h.norm l ha hb).and
      (g'.eventually f h.norm l.symm ha ((dist_comm ..).trans_le hb))
  filter_upwards [(go (δ_pos p) h.dist_mesh).mono (fun _ h => h.1),
    (go (δ_pos p) h.dist_mesh).mono (fun _ h => h.2)]
    with w h₁ h₂ hw using ⟨h₁ hw, h₂ hw⟩

end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Stars -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops

variable {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Alphabet} {ι : Type}

def star (T : TensorModel s) (code : V → ι → p.Γ) (x : V → Option p.Γ → s.X)
    (l : Option ι) : s.X :=
  T.phi (fun v => x v (l.map (code v)))

structure Stars (T : TensorModel s) (p : Alphabet) (ι : Type) where
  code : V → ι → p.Γ
  x : V → Option p.Γ → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ V : NNReal, (V:ℝ) ≤ p.P ∧ displ 0 (x v c) = gaussianReal 0 V
  diff (v c) : displ (x v none) (x v (some c)) = gaussianReal 0 1
  radius (i) : 1 - 1/(p.seq.val 2000) ≤ dist (star T code x none) (star T code x (some i))
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

lemma cashLaw (T : TensorModel s) : CashLaw w Set.univ T.phi where
  pos := s.w_pos
  sum_one := s.w_sum
  sup_mem _ _ _ _ := trivial
  shift_mem _ _ _ := trivial
  mono _ _ _ _ := fun h => T.law.mono h
  cash {_} _ := T.law.cash _
  trace {_} _ := T.law.trace _

namespace Bnd
variable {r d d' : ℝ}

lemma phi (T : TensorModel s) (hr : 0 < r)
    {x y : V → s.X} (h : ∀ v, Bnd (x v) (y v) r d) :
    Bnd (T.phi x) (T.phi y) r d := by
  have k := Bill.sum fun v => (h v).bill.scale (s.w_pos v).le
  rw [← Finset.sum_mul, s.w_sum, one_mul] at k
  refine (bill_iff hr).mpr (k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  have g := (cashLaw T).call_le (x := x) (y := y) (fun _ => trivial) (fun _ => trivial)
    (fun _ => r*u+d)
  rw [← Finset.sum_mul, s.w_sum, one_mul] at g
  refine (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable {x y x' y' : s.X}

lemma add {A D : Set ℕ} (h : Bnd x y r d) (k : Bnd x' y' r d') (hd : Disjoint A D)
    (hx : T.block.On A x) (hy : T.block.On A y)
    (hx' : T.block.On D x') (hy' : T.block.On D y') :
    Bnd (cadd x x') (cadd y y') r (d+d') := by
  refine ⟨h.pos, ?_⟩
  rw [T.block.displ_add hd hx hx' hy hy', add_div]
  exact h.moment.conv k.moment

lemma act (h : Bnd x y r d) (g : Gate) : Bnd (s.meter.act g x) (s.meter.act g y) r d :=
  ⟨h.pos, by rw [displ_gateAct]; exact h.moment⟩

end Bnd

namespace Stars
variable (D : Stars T p ι)

abbrev ray := star T D.code D.x

lemma regular (l) : Regular p (D.ray l) where
  norm := s.normalized
  center := by simp [ray, star, T.law.trace, D.center]
  upper := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    exact (Bnd.gaussian one_pos hg).weaken (by linarith [p.P_pos])
  lower := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    have hg' : displ (D.x v (l.map (D.code v))) 0 = gaussianReal 0 V := by
      rw [← displ_rev, hg, gaussianReal_map_neg, neg_zero]
    exact (Bnd.gaussian one_pos hg').weaken (by linarith [p.P_pos])

def probe (l) := mesh p (D.ray l)

lemma dist_probe (l) : dist (D.ray l) (D.probe l) ≤ δ p :=
  (D.regular l).dist_mesh

lemma cap (l) : InCap (-((p.seq.val 2))) ((p.seq.val 2)) (D.probe l) :=
  mesh_cap p s.normalized _

lemma ray_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.ray l)) := by
  rw [ray, star, ← T.law.act]
  exact T.phi_on (fun v => D.ch j v _)

lemma probe_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.probe l)) := by
  intro t
  rw [cut_gateAct]
  let A := T.block.lattice (D.bits j)
  let e := s.meter.action (D.copy j)
  refine mesh_cut p (D.ray l) (fun U => e U ∈ A) ?_ ?_ ?_ t
  · rw [e.toPush.top]
    exact A.top_mem
  · rw [e.toPush.bot]
    exact A.bot_mem
  · intro s
    have h := D.ray_on j l s
    rw [cut_gateAct] at h
    exact h

lemma probe_act_cap (j l) : Capped (s.meter.act (D.copy j) (D.probe l)) := by
  apply Simple.capped
  refine ((mesh_simple p (D.ray l)).finite.image (s.meter.action (D.copy j))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [cut_gateAct]
  exact ⟨_,⟨_,rfl⟩,rfl⟩

lemma probe_radius (i) :
    1 - 1/(p.seq.val 1000) ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := by
  have h := (D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have : 2 * (1/(p.seq.val 2000) + 2 * δ p) ≤ 1/(p.seq.val 1000) := p.seq.round_error
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]

end Stars
end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Cluster -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops Filter Topology

def θ (p : Alphabet) : ℝ := 1 - 2 * δ p

lemma θ_half (p : Alphabet) : 1/2 ≤ θ p := by
  have ht : 1/(p.seq.val 3000) ≤ 1/4 :=
    (one_div_lt_one_div_of_lt (by norm_num) (lt_trans (by norm_num) (p.seq.big (by decide)))).le
  change 1/2 ≤ 1 - 2 * (1 / p.seq.val 3000)
  linarith only [ht]

lemma θ_pos (p : Alphabet) : 0 < θ p := lt_of_lt_of_le (by norm_num) (θ_half p)

namespace Stars
variable {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Alphabet} {ι : Type}

structure Cluster (D : Stars T p ι) (B : ℝ) (A : Set ℕ) (X : Option ι → s.X) where
  x : V → Option p.Γ → s.X
  nn : 0 ≤ B
  ch (v c) : s.meter.Ch A (x v c)
  diff (v c) : Bnd (x v none) (x v (some c)) (θ p) (B/(2*θ p))
  cap (l) : Capped (X l)
  supp (l) : T.block.On A (X l)
  upper (l) : Bnd (star T D.code x l) (X l) (δ p) (δ p * B)
  lower (l) : Bnd (X l) (star T D.code x l) (δ p) (δ p * B)

variable {D : Stars T p ι} {B B' : ℝ} {A A' : Set ℕ} {X X' : Option ι → s.X}

lemma empty (D : Stars T p ι) (A) : Nonempty (D.Cluster 0 A (fun _ => 0)) := by
  have e (l) : star T D.code (fun _ _ => 0) l = 0 := T.law.zero
  exact ⟨{
    x := fun _ _ => 0
    nn := le_rfl
    ch _ _ := s.meter.ch_zero _
    diff _ _ := by rw [zero_div]; exact Bnd.self s.normalized (θ_pos p) _
    cap _ := capped_zero
    supp _ := T.block.on_zero _
    upper _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
    lower _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
  }⟩

lemma Cluster.cell_on (C : D.Cluster B A X) (v c) : T.block.On A (C.x v c) :=
  T.ch_on (C.ch v c)

lemma Cluster.star_on (C : D.Cluster B A X) (l) : T.block.On A (star T D.code C.x l) :=
  T.phi_on (fun v => C.ch v _)

lemma Cluster.add (C : D.Cluster B A X) (C' : D.Cluster B' A' X') (hd : Disjoint A A')
    {E} (hA : A ⊆ E) (hA' : A' ⊆ E) :
    Nonempty (D.Cluster (B+B') E (fun l => cadd (X l) (X' l))) := by
  have e (l) : star T D.code (fun v c => cadd (C.x v c) (C'.x v c)) l =
      cadd (star T D.code C.x l) (star T D.code C'.x l) :=
    T.phi_add hd (fun v => C.ch v _) (fun v => C'.ch v _)
  exact ⟨{
    x v c := cadd (C.x v c) (C'.x v c)
    nn := add_nonneg C.nn C'.nn
    ch v c := ((C.ch v c).cadd (C'.ch v c) hd).mono (Set.union_subset hA hA')
    diff v c := by
      rw [add_div]
      exact (C.diff v c).add (C'.diff v c) hd (C.cell_on v _) (C.cell_on v _)
        (C'.cell_on v _) (C'.cell_on v _)
    cap l := (C.cap l).cadd (C'.cap l)
    supp l := ((C.supp l).mono hA).cadd ((C'.supp l).mono hA')
    upper l := by
      rw [e, mul_add]
      exact (C.upper l).add (C'.upper l) hd (C.star_on l) (C.supp l) (C'.star_on l) (C'.supp l)
    lower l := by
      rw [e, mul_add]
      exact (C.lower l).add (C'.lower l) hd (C.supp l) (C.star_on l) (C'.supp l) (C'.star_on l)
  }⟩

lemma scaled (D : Stars T p ι) (v c) {a : ℝ} (ha : 0 ≤ a) :
    Bnd (dil a (D.x v none)) (dil a (D.x v (some c))) (θ p) (a^2/(2*θ p)) := by
  refine ⟨θ_pos p, moment_dil ha ?_⟩
  rw [D.diff, show a^2/(2*θ p)/θ p = ((1:NNReal):ℝ) * ((θ p)⁻¹ * a)^2/2 by
    rw [NNReal.coe_one]; ring]
  exact Moment.gaussian ..

lemma fresh [Finite ι] (D : Stars T p ι) :
    ∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) {a}, 0 < a → a ≤ η →
      Nonempty (D.Cluster (a^2) (D.bits j) (fun l => dil a (s.meter.act (D.copy j) (D.probe l)))) := by
  obtain ⟨η, hη, hk⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_all.mpr (fun l => (D.regular l).cost_mesh))
  refine ⟨η, hη, fun j a ha ha' => ?_⟩
  have k := hk (x := a) (by simpa [Real.dist_eq, abs_of_pos ha])
  have e (l) : star T D.code (fun v c => dil a (s.meter.act (D.copy j) (D.x v c))) l =
      s.meter.act (D.copy j) (dil a (D.ray l)) := by
    rw [star, T.dilate, T.law.act, ← gateAct_dil]
    rfl
  exact ⟨{
    x v c := dil a (s.meter.act (D.copy j) (D.x v c))
    nn := sq_nonneg _
    ch v c := (D.ch j v c).dil _
    diff v c := by
      rw [←gateAct_dil, ←gateAct_dil]
      exact (D.scaled v c ha.le).act _
    cap l := (D.probe_act_cap j l).dil _
    supp l := (D.probe_on j l).dil _
    upper l := by rw [e, ← gateAct_dil]; exact (k l ha.le).1.act _
    lower l := by rw [e, ← gateAct_dil]; exact (k l ha.le).2.act _
  }⟩

end Stars
end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Packing -/
namespace Conjectures.Bsd.ShaPackA.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Real Ops

namespace Stars

private lemma allowance {p : Alphabet} {N B : ℝ} (hN : N ≤ (p.seq.val 105))
    (hB : 0 ≤ B) (hB' : B ≤ (p.seq.val 2000)) :
    δ p*B + (B/(2*θ p) + θ p*p.g) + (δ p*B + δ p*N) ≤ B/2 + (p.seq.val 2) := by
  have hd := δ_pos p
  have ht := θ_pos p
  have ht' : θ p ≤ 1 := by unfold θ; linarith
  have h : B/(2*θ p) ≤ B/2 + 2*δ p*B := by
    rw [div_le_iff₀ (by positivity)]
    have k := mul_nonneg (sub_nonneg.mpr (θ_half p)) (mul_nonneg hd.le hB)
    unfold θ at *
    linarith
  have i : θ p * p.g ≤ p.g := mul_le_of_le_one_left p.g_nn ht'
  have m := mul_le_mul_of_nonneg_left hN hd.le
  have b := mul_le_mul_of_nonneg_left hB' hd.le
  have : 4 * (δ p * (p.seq.val 2000)) + δ p * (p.seq.val 105) + p.g ≤ (p.seq.val 2) := by
    exact (add_le_add_right p.bound _).trans (p.seq.allowance_bound le_rfl)
  linarith

variable {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Alphabet} {ι : Type}

variable [Fintype ι] [Nonempty ι]

lemma Cluster.witness {D : Stars T p ι} {B A X} (C : D.Cluster B A X)
    (hN : log (Nat.card ι) ≤ (p.seq.val 105)) (hB : B ≤ (p.seq.val 2000)) :
    ∃ J, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, exp t ∂displ (X none) J) ≤ exp (B/2 + (p.seq.val 2)) := by
  let J := Finset.univ.sup' Finset.univ_nonempty (fun i => X (some i))
  refine ⟨J, (fun i => Finset.le_sup' (fun j => X (some j)) (Finset.mem_univ i)),
    Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb) (fun i _ => C.cap (some i)), ?_⟩
  let y (v) := Finset.univ.sup' Finset.univ_nonempty (fun c => C.x v (some c))
  have h : Bnd (star T D.code C.x none) (T.phi y) (θ p) (B/(2*θ p) + θ p*p.g) :=
    Bnd.phi T (θ_pos p) (fun v => Bnd.union (C.diff v))
  have k : Bnd (T.phi y) J (δ p) (δ p*B + δ p*log (Nat.card ι)) :=
    Bnd.union (fun i => (C.upper (some i)).mono_left (T.law.mono fun v =>
      Finset.le_sup' (fun c => C.x v (some c)) (Finset.mem_univ (D.code v i))))
  have m := (((C.lower none).trans h).trans k).weaken (allowance hN C.nn hB)
  rw [show δ p + θ p + δ p = 1 by unfold θ; ring] at m
  simpa using m.moment.bound

theorem collision (D : Stars T p ι)
    (hN : log (Fintype.card ι) ∈ Set.Icc ((p.seq.val 95)) ((p.seq.val 105))) :
    ∃ i j : ι, i ≠ j ∧ dist (D.ray (some i)) (D.ray (some j)) ≤ 2 / (p.seq.val 6) := by
  obtain ⟨η, hη, fresh⟩ := D.fresh
  let A (I : Set ℕ) := ⋃ j ∈ I, D.bits j
  have mono : Monotone A := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have sub {I} {j} (hj : j ∈ I) : D.bits j ⊆ A I := Set.subset_biUnion_of_mem hj
  have disj {I J} (h : Disjoint I J) : Disjoint (A I) (A J) := by
    simp only [A, Set.disjoint_iUnion_left]
    simp only [Set.disjoint_iUnion_right]
    exact fun _ hi _ hj => D.disj (h.ne_of_mem hi hj)
  let S : BlockSystem s.L := {
    total_eq := s.total_one
    lattice I := T.block.lattice (A I)
    mono := T.block.mono.comp mono
    indep h := T.block.indep (disj h)
  }
  let inp : Thermal.Model p.seq ι s.L := {
    S := S
    probe := D.probe
    centered l := mesh_len p s.normalized _
    bounded := D.cap
    step l := mesh_simple p _
    radius := D.probe_radius
    copy j := s.meter.action (D.copy j)
    copy_on j l := (D.probe_on j l).mono (sub (Set.mem_singleton j))
    adm B k X := B ≤ (p.seq.val 2000) ∧ Nonempty (D.Cluster B (A (Set.Iio k)) X)
    eta := η
    eta_pos := hη
    empty := ⟨(p.seq.pos 2000).le, D.empty _⟩
    extend {B k X j a} h hj ha ha' h' := by
      obtain ⟨C⟩ := h.2
      obtain ⟨C'⟩ := fresh j ha ha'
      have dis : Disjoint (Set.Iio k) ({j} : Set ℕ) := by simpa
      exact ⟨h', C.add C' ((disj dis).mono_right (sub (Set.mem_singleton j)))
        (mono (Set.Iio_subset_Iio (by omega))) (sub (Nat.lt_succ_self j))⟩
    data h := by
      obtain ⟨C⟩ := h.2
      exact ⟨C.nn, C.supp, C.cap, C.witness (by simpa using hN.2) h.1⟩
  }
  obtain ⟨i,j,hij,h⟩ := (inp.frame hN).some.collision
  change dist (D.probe _) (D.probe _) ≤ _ at h
  refine ⟨i,j,hij, (dist_triangle4 _ (D.probe (some i)) (D.probe (some j)) _).trans
    ((add_le_add (add_le_add (D.dist_probe _) h)
      ((dist_comm ..).trans_le (D.dist_probe _))).trans ?_)⟩
  suffices δ p + δ p ≤ 1 / (p.seq.val 6) by linear_combination this
  exact p.seq.two_inv (n := 3000) (m := 6) (by decide)

end Stars
end Conjectures.Bsd.ShaPackA.Edge

/- Edge/Collision -/
namespace Conjectures.Bsd.ShaPackA
namespace Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops

private structure Copy {u : Param} (p p' : Packet u) (g : Gate) : Prop where
  m (x) : p'.m (g x) = p.m x
  b (x) : p'.b (g x) = p.b x

private lemma copy {u : Param} (p p' : Packet u) : ∃ g, Copy p p' g := by
  obtain ⟨g, h⟩ := p'.full.balanced.exists_gate p.full.balanced
  exact ⟨g, fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩

section
variable {u : Param} {p p' : Packet u} {g : Gate} (h : Copy p p' g)
  {X : Type*} [Flags X] (m : Meter X) (q : Key u)
include h

private lemma copy_point (e) : m.act g (point m p q e) = point m p' q e :=
  m.act_f u g (p.balanced_tag q e) (p'.balanced_tag q e)
    (by simp [Packet.tag, h.m, h.b])

private lemma copy_cell : ∀ c, m.act g (cell m p q c) = cell m p' q c
  | none => m.act_f u g (balanced p q 0) (balanced p' q 0)
      (by simp [joint, Packet.tag, h.m, h.b])
  | some _ => copy_point h m q _

end

variable {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : Param} (p : Packet u) (q : V → Key u)

private lemma invariant (p' : Packet u) (e : Dir u) : T.digit q p e = T.digit q p' e := by
  obtain ⟨g,h⟩ := copy p p'
  have act : s.meter.act g (E T p q e) = E T p' q e := by
    simp only [E, ← T.law.act, copy_point h]
  rw [digit, digit, ← act, ← s.meter.act_f u g p.m.balanced p'.m.balanced (by simp [h.m]),
    ← s.meter.act_f u g p.full.balanced p'.full.balanced (by simp [Packet.full_apply, h.m, h.b]),
    pair_gateAct, pair_gateAct]

private lemma collide :
    ∃ e : Dir u, IsEdge e ∧ |T.digit q p e| ≤ 1 / u.P ^ 4 := by
  obtain ⟨fam, disj, -⟩ := Packet.exists_family u ℕ Set.infinite_univ
  choose g hg using fun j => copy p (fam j)
  let c (v : V) (i : Vertex u) := code (q v) (dir i)
  let x (v : V) := cell s.meter p (q v)
  have ray (i) : star (p := Alphabet.ofParam u) T c x (some i) = E T p q (dir i) :=
    congrArg T.phi (funext fun _ => cell_code ..)
  let D : Stars T (Alphabet.ofParam u) (Vertex u) := {
    code := c
    x := x
    center _ _ := cell_center ..
    gaussian v := by rw [Alphabet.ofParam_P]; exact cell_law s.meter p (q v) s.normalized
    diff v := cell_diff s.meter p (q v) s.normalized
    radius i := by rw [ray]; exact radius T p q i
    bits j := (fam j).bits
    disj := fun _ _ hij => Finset.disjoint_coe.mpr (disj hij)
    copy := g
    ch j v k := (copy_cell (hg j) s.meter (q v) k).symm ▸ cell_ch _ (fam j) _ _
  }
  obtain ⟨i,j,hij,h⟩ := D.collision log_card
  exact ⟨_, edge hij, digit_small T p q i j (by rw [← ray, ← ray]; exact h)⟩

end Edge

theorem edgeCollision : EdgeCollision where
  digit_eq T _ q p := Edge.invariant T p q
  collision T _ q p := Edge.collide T p q

end Conjectures.Bsd.ShaPackA

end

theorem Conjectures.Bsd.ClosureShaEdgeCollision : (Conjectures.Bsd.ShaPackA.EdgeCollision) := by
  exact Conjectures.Bsd.ShaPackA.edgeCollision
