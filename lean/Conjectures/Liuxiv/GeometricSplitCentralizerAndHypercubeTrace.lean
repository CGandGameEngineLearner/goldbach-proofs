import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Frobenius on a geometric centralizer, specialization factor, and hypercube trace

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`. This module isolates the group theory and linear algebra behind the
non-vanishing of the trace function of a Hecke family:

* Lemma 22.1(1)(b)-(c) (p. 326): the automorphism `Fr_Z` of the centralizer of the geometric
  monodromy group `Mg`, its finite order (from the finiteness of `Ma / Mg`), and the finiteness of
  its fixed points after dividing by the central torus. The isogeny statement itself is not proved.
* Proposition 24.4 (p. 373): the factor `q ^ d₀ * ∏ (q ^ c - 1)` is nonzero.
* Proposition 24.6, Step 2 (p. 376): the trace of an operator permuting direct summands, and the
  existence of a fixed vertex of `{0, 1} ^ n` with nonzero supertrace, which is eq. (24.9).
* Proposition 25.2, Step 7 (pp. 382 and 387): the functional `L_f` stays nonzero on every space of
  functions that contains the complex conjugate of `f`, in particular on cuspidal functions.
-/

namespace Liuxiv.GeometricSplitCentralizerAndHypercubeTrace

universe u v u₁ u₂

section Lemma221Centralizer

/-- The automorphism `Fr_Z : z ↦ frob⁻¹ * z * frob` of `Z := H ⊓ centralizer Mg`
(v2 Lemma 22.1(1)(b), p. 326). In the application `H` is the dual group `Ĵ`, and `Mg` is the
Zariski closure of the image `Qg` of the geometric fundamental group. -/
def frZAut {L : Type u} [Group L] (H Mg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg) :
    MulAut ↥(H ⊓ Subgroup.centralizer (Mg : Set L)) where
  toFun := fun z =>
    ⟨frob⁻¹ * z.1 * frob, (hH z.1 z.2.1).1, by
      show frob⁻¹ * z.1 * frob ∈ Subgroup.centralizer (Mg : Set L)
      rw [Subgroup.mem_centralizer_iff]
      intro g hg
      have hcomm : (frob * g * frob⁻¹) * z.1 = z.1 * (frob * g * frob⁻¹) :=
        Subgroup.mem_centralizer_iff.mp z.2.2 _ (hMg g hg).2
      calc g * (frob⁻¹ * z.1 * frob)
          = frob⁻¹ * ((frob * g * frob⁻¹) * z.1) * frob := by group
        _ = frob⁻¹ * (z.1 * (frob * g * frob⁻¹)) * frob := by rw [hcomm]
        _ = (frob⁻¹ * z.1 * frob) * g := by group⟩
  invFun := fun z =>
    ⟨frob * z.1 * frob⁻¹, (hH z.1 z.2.1).2, by
      show frob * z.1 * frob⁻¹ ∈ Subgroup.centralizer (Mg : Set L)
      rw [Subgroup.mem_centralizer_iff]
      intro g hg
      have hcomm : (frob⁻¹ * g * frob) * z.1 = z.1 * (frob⁻¹ * g * frob) :=
        Subgroup.mem_centralizer_iff.mp z.2.2 _ (hMg g hg).1
      calc g * (frob * z.1 * frob⁻¹)
          = frob * ((frob⁻¹ * g * frob) * z.1) * frob⁻¹ := by group
        _ = frob * (z.1 * (frob⁻¹ * g * frob)) * frob⁻¹ := by rw [hcomm]
        _ = (frob * z.1 * frob⁻¹) * g := by group⟩
  left_inv := fun z => by
    apply Subtype.ext
    change frob * (frob⁻¹ * z.1 * frob) * frob⁻¹ = z.1
    group
  right_inv := fun z => by
    apply Subtype.ext
    change frob⁻¹ * (frob * z.1 * frob⁻¹) * frob = z.1
    group
  map_mul' := fun z₁ z₂ => by
    apply Subtype.ext
    change frob⁻¹ * (z₁.1 * z₂.1) * frob = (frob⁻¹ * z₁.1 * frob) * (frob⁻¹ * z₂.1 * frob)
    group

theorem frZAut_apply {L : Type u} [Group L] (H Mg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg)
    (z : ↥(H ⊓ Subgroup.centralizer (Mg : Set L))) :
    (frZAut H Mg frob hH hMg z).1 = frob⁻¹ * z.1 * frob :=
  rfl

/-- Lemma 22.1(1)(b), formal part: `Fr_Z` intertwines as in eq. (25.1), it does not change when
`frob` is multiplied on either side by an element of `Mg`, and its fixed points are the elements
of `Z` commuting with `frob`. No finiteness is claimed here: `Z` may contain a torus. -/
theorem lemma22_1_frZ_properties {L : Type u} [Group L] (H Mg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg) :
    (∀ z, frob * (frZAut H Mg frob hH hMg z).1 = z.1 * frob) ∧
    (∀ g ∈ Mg, ∀ z,
      (g * frob)⁻¹ * z.1 * (g * frob) = (frZAut H Mg frob hH hMg z).1 ∧
      (frob * g)⁻¹ * z.1 * (frob * g) = (frZAut H Mg frob hH hMg z).1) ∧
    (∀ z, frZAut H Mg frob hH hMg z = z ↔
      z.1 ∈ Subgroup.centralizer ((Mg : Set L) ∪ {frob})) := by
  refine ⟨fun z => ?_, fun g hg z => ⟨?_, ?_⟩, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [frZAut_apply]
    group
  · have hc : g * z.1 = z.1 * g := Subgroup.mem_centralizer_iff.mp z.2.2 g hg
    rw [frZAut_apply]
    calc (g * frob)⁻¹ * z.1 * (g * frob) = frob⁻¹ * g⁻¹ * (z.1 * g) * frob := by group
      _ = frob⁻¹ * g⁻¹ * (g * z.1) * frob := by rw [hc]
      _ = frob⁻¹ * z.1 * frob := by group
  · have hc : g * (frZAut H Mg frob hH hMg z).1 = (frZAut H Mg frob hH hMg z).1 * g :=
      Subgroup.mem_centralizer_iff.mp (frZAut H Mg frob hH hMg z).2.2 g hg
    calc (frob * g)⁻¹ * z.1 * (frob * g) = g⁻¹ * ((frob⁻¹ * z.1 * frob) * g) := by group
      _ = g⁻¹ * (g * (frZAut H Mg frob hH hMg z).1) := by rw [hc, frZAut_apply]
      _ = (frZAut H Mg frob hH hMg z).1 := by group
  · have hv : frob⁻¹ * z.1 * frob = z.1 := congrArg Subtype.val h
    rw [Subgroup.mem_centralizer_iff]
    rintro x (hx | hx)
    · exact Subgroup.mem_centralizer_iff.mp z.2.2 x hx
    · rw [Set.mem_singleton_iff.mp hx]
      calc frob * z.1 = frob * (frob⁻¹ * z.1 * frob) := by rw [hv]
        _ = z.1 * frob := by group
  · have hc : frob * z.1 = z.1 * frob :=
      Subgroup.mem_centralizer_iff.mp h frob (Or.inr (Set.mem_singleton frob))
    apply Subtype.ext
    rw [frZAut_apply, mul_assoc, ← hc]
    group

/-- `Fr_Z ^ m = 1` as soon as the `m`-th power of `frob` lies in the geometric subgroup `Mg`. -/
theorem frZAut_pow_eq_one {L : Type u} [Group L] (H Mg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg)
    (m : ℕ) (hm : frob ^ m ∈ Mg) : frZAut H Mg frob hH hMg ^ m = 1 := by
  have hpow : ∀ (n : ℕ) (z : ↥(H ⊓ Subgroup.centralizer (Mg : Set L))),
      ((frZAut H Mg frob hH hMg ^ n) z).1 = (frob ^ n)⁻¹ * z.1 * frob ^ n := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ', MulAut.mul_apply, frZAut_apply, ih z, pow_succ]
      group
  refine MulEquiv.ext fun z => Subtype.ext ?_
  have hc : frob ^ m * z.1 = z.1 * frob ^ m := Subgroup.mem_centralizer_iff.mp z.2.2 _ hm
  rw [hpow m z, mul_assoc, ← hc, MulAut.one_apply]
  group

/-- Lemma 22.1(1)(b), finite order. As in the paper, `frob` lies in the closure `Ma` of the full
image and `Ma / Mg` is finite. This gives a positive power of `frob` in `Mg`, hence a positive
power of `Fr_Z` equal to `1`. -/
theorem lemma22_1_frZ_isOfFinOrder {L : Type u} [Group L] (H Mg Ma : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg)
    (hfrob : frob ∈ Ma) (hfin : Mg.relIndex Ma ≠ 0) :
    (∃ m : ℕ, 0 < m ∧ frob ^ m ∈ Mg ∧ frZAut H Mg frob hH hMg ^ m = 1) ∧
      IsOfFinOrder (frZAut H Mg frob hH hMg) := by
  obtain ⟨m, hpos, _, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hfin hfrob
  have h1 := frZAut_pow_eq_one H Mg frob hH hMg m hm.1
  exact ⟨⟨m, hpos, hm.1, h1⟩, isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hpos, h1⟩⟩

/-- The automorphism induced by `Fr_Z` on the image `Z̄ = π(Z)`. For `π` the quotient by the
central torus `A ⊆ Z` this is the action on `Z / A` used in Lemma 22.1(1)(c). -/
def frZBarAut {L : Type u} {L' : Type v} [Group L] [Group L'] (π : L →* L')
    (H Mg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg) :
    MulAut ↥((H ⊓ Subgroup.centralizer (Mg : Set L)).map π) where
  toFun := fun z =>
    ⟨(π frob)⁻¹ * z.1 * π frob, by
      obtain ⟨x, hx, hxz⟩ := z.2
      refine ⟨frob⁻¹ * x * frob, (frZAut H Mg frob hH hMg ⟨x, hx⟩).2, ?_⟩
      rw [map_mul, map_mul, map_inv, hxz]⟩
  invFun := fun z =>
    ⟨π frob * z.1 * (π frob)⁻¹, by
      obtain ⟨x, hx, hxz⟩ := z.2
      refine ⟨frob * x * frob⁻¹, ((frZAut H Mg frob hH hMg).symm ⟨x, hx⟩).2, ?_⟩
      rw [map_mul, map_mul, map_inv, hxz]⟩
  left_inv := fun z => by
    apply Subtype.ext
    change π frob * ((π frob)⁻¹ * z.1 * π frob) * (π frob)⁻¹ = z.1
    group
  right_inv := fun z => by
    apply Subtype.ext
    change (π frob)⁻¹ * (π frob * z.1 * (π frob)⁻¹) * π frob = z.1
    group
  map_mul' := fun z₁ z₂ => by
    apply Subtype.ext
    change (π frob)⁻¹ * (z₁.1 * z₂.1) * π frob =
      ((π frob)⁻¹ * z₁.1 * π frob) * ((π frob)⁻¹ * z₂.1 * π frob)
    group

theorem frZBarAut_apply {L : Type u} {L' : Type v} [Group L] [Group L'] (π : L →* L')
    (H Mg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg)
    (z : ↥((H ⊓ Subgroup.centralizer (Mg : Set L)).map π)) :
    (frZBarAut π H Mg frob hH hMg z).1 = (π frob)⁻¹ * z.1 * π frob :=
  rfl

/-- `π` intertwines `Fr_Z` with the induced automorphism of `π(Z)`. -/
theorem frZBarAut_map {L : Type u} {L' : Type v} [Group L] [Group L'] (π : L →* L')
    (H Mg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg)
    (z : ↥(H ⊓ Subgroup.centralizer (Mg : Set L))) :
    (frZBarAut π H Mg frob hH hMg ⟨π z.1, Subgroup.mem_map_of_mem π z.2⟩).1 =
      π (frZAut H Mg frob hH hMg z).1 := by
  rw [frZBarAut_apply, frZAut_apply, map_mul, map_mul, map_inv]

/-- A subgroup that is only topologically generated by `S` has the same centralizer as `S`.
This supplies the hypothesis `hcent` of `lemma22_1_frZBar_fixed_finite`: the arithmetic image is
topologically, not abstractly, generated by the geometric image and one Frobenius element. -/
theorem centralizer_eq_of_topologically_generated {T : Type u} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] (S : Set T) (P : Subgroup T) (hS : S ⊆ (P : Set T))
    (hP : (P : Set T) ⊆ closure (Subgroup.closure S : Set T)) :
    Subgroup.centralizer S = Subgroup.centralizer (P : Set T) := by
  refine le_antisymm (fun z hz => ?_) (Subgroup.centralizer_le hS)
  rw [Subgroup.mem_centralizer_iff]
  have hclosed : IsClosed {x : T | x * z = z * x} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hsub : (Subgroup.closure S : Set T) ⊆ {x : T | x * z = z * x} := by
    intro x hx
    rw [← Subgroup.centralizer_closure] at hz
    exact Subgroup.mem_centralizer_iff.mp hz x hx
  exact fun x hx => closure_minimal hsub hclosed (hP hx)

/-- Lemma 22.1(1)(c), group-theoretic part. The finiteness hypothesis concerns the centralizer of
the arithmetic image `P` inside `π(H)`, that is, after dividing by the central torus. Then the
fixed points of the induced automorphism on `π(Z)` are exactly the elements centralizing `P`, and
there are finitely many of them. That `1 - Fr_Z` is an isogeny of the torus `Z° / A` is not
proved here. -/
theorem lemma22_1_frZBar_fixed_finite {L : Type u} {L' : Type v} [Group L] [Group L']
    (π : L →* L') (H Mg Qg : Subgroup L) (frob : L)
    (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
    (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg)
    (hQg : Qg ≤ Mg) (P : Subgroup L')
    (hcent : Subgroup.centralizer (π '' (Qg : Set L) ∪ {π frob}) =
      Subgroup.centralizer (P : Set L'))
    (hfin : Finite ↥(H.map π ⊓ Subgroup.centralizer (P : Set L'))) :
    (∀ z, frZBarAut π H Mg frob hH hMg z = z ↔ z.1 ∈ Subgroup.centralizer (P : Set L')) ∧
      Finite {z // frZBarAut π H Mg frob hH hMg z = z} := by
  have hiff : ∀ z, frZBarAut π H Mg frob hH hMg z = z ↔
      z.1 ∈ Subgroup.centralizer (P : Set L') := by
    intro z
    rw [← hcent, Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      rcases hy with ⟨g, hg, rfl⟩ | hy
      · obtain ⟨x, hx, hxz⟩ := z.2
        rw [← hxz, ← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hx.2 g (hQg hg)]
      · have hv : (π frob)⁻¹ * z.1 * π frob = z.1 := congrArg Subtype.val h
        rw [Set.mem_singleton_iff.mp hy]
        calc π frob * z.1 = π frob * ((π frob)⁻¹ * z.1 * π frob) := by rw [hv]
          _ = z.1 * π frob := by group
    · intro h
      have hc : π frob * z.1 = z.1 * π frob := h _ (Or.inr (Set.mem_singleton _))
      apply Subtype.ext
      rw [frZBarAut_apply, mul_assoc, ← hc]
      group
  refine ⟨hiff, ?_⟩
  let emb : {z // frZBarAut π H Mg frob hH hMg z = z} →
      ↥(H.map π ⊓ Subgroup.centralizer (P : Set L')) :=
    fun z => ⟨z.1.1, Subgroup.map_mono inf_le_left z.1.2, (hiff z.1).mp z.2⟩
  exact Finite.of_injective emb fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg (fun w => w.1) hab))

/-- Why the finiteness has to be stated after dividing by the centre. In
`L = ℤ × S₃` with `π` the projection to `S₃`, `H = L`, `Mg = 1 × A₃` and `frob = (0, (0 1))`, the
automorphism `Fr_Z` is nontrivial of order two. It has infinitely many fixed points on `Z`, but
its only fixed point on `π(Z)` is `1`. -/
theorem sample_lemma22_1_fixed_points_mod_center :
    let L := Multiplicative ℤ × Equiv.Perm (Fin 3)
    let H : Subgroup L := ⊤
    let Mg : Subgroup L := (⊥ : Subgroup (Multiplicative ℤ)).prod (alternatingGroup (Fin 3))
    let frob : L := (1, Equiv.swap 0 1)
    ∃ (hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H)
      (hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg),
      frZAut H Mg frob hH hMg ^ 2 = 1 ∧ frZAut H Mg frob hH hMg ≠ 1 ∧
      Infinite {z // frZAut H Mg frob hH hMg z = z} ∧
      ∀ z, frZBarAut (MonoidHom.snd (Multiplicative ℤ) (Equiv.Perm (Fin 3))) H Mg frob hH hMg z = z →
        z.1 = 1 := by
  intro L H Mg frob
  have hnormal : Mg.Normal := Subgroup.prod_normal _ _
  have hH : ∀ x ∈ H, frob⁻¹ * x * frob ∈ H ∧ frob * x * frob⁻¹ ∈ H :=
    fun _ _ => ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
  have hMg : ∀ g ∈ Mg, frob⁻¹ * g * frob ∈ Mg ∧ frob * g * frob⁻¹ ∈ Mg := fun g hg =>
    ⟨by simpa using hnormal.conj_mem g hg frob⁻¹, hnormal.conj_mem g hg frob⟩
  have hrot : ∀ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g = 1 →
      g * finRotate 3 = finRotate 3 * g := by decide
  have hfixed : ∀ x : Equiv.Perm (Fin 3),
      (∀ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g = 1 → g * x = x * g) →
      (Equiv.swap 0 1)⁻¹ * x * Equiv.swap 0 1 = x → x = 1 := by decide
  refine ⟨hH, hMg, ?_, ?_, ?_, ?_⟩
  · refine frZAut_pow_eq_one H Mg frob hH hMg 2 ?_
    have h2 : frob ^ 2 = 1 := by
      refine Prod.ext rfl ?_
      change (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1
      rw [sq, Equiv.swap_mul_self]
    rw [h2]
    exact Mg.one_mem
  · intro h
    have hz : ((1, finRotate 3) : L) ∈ H ⊓ Subgroup.centralizer (Mg : Set L) := by
      refine ⟨Subgroup.mem_top _, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
      exact Prod.ext (mul_comm _ _) (hrot g.2 (Equiv.Perm.mem_alternatingGroup.mp hg.2))
    have h1 := congrArg (fun φ => (φ ⟨_, hz⟩).1.2) h
    change (Equiv.swap (0 : Fin 3) 1)⁻¹ * finRotate 3 * Equiv.swap 0 1 = finRotate 3 at h1
    exact absurd h1 (by decide)
  · have hz : ∀ n : Multiplicative ℤ,
        ((n, 1) : L) ∈ H ⊓ Subgroup.centralizer (Mg : Set L) := by
      refine fun n => ⟨Subgroup.mem_top _, Subgroup.mem_centralizer_iff.mpr fun g _ => ?_⟩
      exact Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm)
    refine Infinite.of_injective
      (fun n : Multiplicative ℤ => ⟨⟨(n, 1), hz n⟩, Subtype.ext ?_⟩) ?_
    · rw [frZAut_apply]
      refine Prod.ext ?_ ?_
      · change (1 : Multiplicative ℤ)⁻¹ * n * 1 = n
        simp
      · change (Equiv.swap (0 : Fin 3) 1)⁻¹ * 1 * Equiv.swap 0 1 = 1
        simp
    · intro a b hab
      exact congrArg (fun w => w.1.1.1) hab
  · intro z hzfix
    refine hfixed z.1 ?_ (congrArg Subtype.val hzfix)
    intro g hg
    obtain ⟨x, hx, hxz⟩ := z.2
    have hmem : ((1, g) : L) ∈ Mg :=
      ⟨Subgroup.mem_bot.mpr rfl, Equiv.Perm.mem_alternatingGroup.mpr hg⟩
    have hc := congrArg Prod.snd (Subgroup.mem_centralizer_iff.mp hx.2 _ hmem)
    rw [← hxz]
    exact hc

end Lemma221Centralizer

section Prop244SpecializationFactor

/-- **Proposition 24.4 specialization factor non-vanishing** (v2, p. 373):
in any integral domain `k`, if `q : k` satisfies `q ≠ 0` and `∀ m : ℕ, 0 < m → q ^ m ≠ 1`,
then for any `d₀ : ℕ` and positive cycle lengths `c : Fin r → ℕ`,
`q ^ d₀ * ∏ i : Fin r, (q ^ c i - 1) ≠ 0`, and multiplying a non-zero trace `tr_star` by this
factor preserves non-vanishing. -/
theorem prop24_4_specialization_factor_ne_zero {k : Type u} [CommRing k] [IsDomain k]
    {r : ℕ} (q : k) (hq0 : q ≠ 0) (hqpow : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (d₀ : ℕ) (c : Fin r → ℕ) (hc : ∀ i : Fin r, 0 < c i) :
    (q ^ d₀ * ∏ i : Fin r, (q ^ c i - 1) ≠ 0) ∧
    (∀ tr_s tr_star : k,
      tr_s = (q ^ d₀ * ∏ i : Fin r, (q ^ c i - 1)) * tr_star → tr_star ≠ 0 → tr_s ≠ 0) := by
  have hprod : ∏ i : Fin r, (q ^ c i - 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact sub_ne_zero.mpr (hqpow (c i) (hc i))
  have hfac : q ^ d₀ * ∏ i : Fin r, (q ^ c i - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero d₀ hq0) hprod
  refine ⟨hfac, fun tr_s tr_star heq hne => ?_⟩
  rw [heq]
  exact mul_ne_zero hfac hne

end Prop244SpecializationFactor

section BlockPermutedTrace

/-- Coordinate embedding `V i →ₗ[k] (∀ j : I, V j)` defined explicitly without `Pi.single`. -/
def coordEmbed {k : Type u} {I : Type u₁} [CommSemiring k] [DecidableEq I]
    (V : I → Type v) [∀ i : I, AddCommMonoid (V i)] [∀ i : I, Module k (V i)] (i : I) :
    V i →ₗ[k] (∀ j : I, V j) where
  toFun := fun v j => if h : j = i then h ▸ v else 0
  map_add' := fun v w => by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_smul' := fun c v => by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem coordEmbed_apply {k : Type u} {I : Type u₁} [CommSemiring k] [DecidableEq I]
    (V : I → Type v) [∀ i : I, AddCommMonoid (V i)] [∀ i : I, Module k (V i)] (i : I) (x : V i) :
    coordEmbed (k := k) V i x i = x ∧ ∀ j : I, j ≠ i → coordEmbed (k := k) V i x j = 0 := by
  refine ⟨?_, fun j hj => ?_⟩
  · change (if h : i = i then h ▸ x else 0) = x
    simp
  · change (if h : j = i then h ▸ x else 0) = 0
    simp [hj]

/-- Diagonal block `(proj i) ∘ₗ T ∘ₗ (coordEmbed V i) : Module.End k (V i)`. -/
def blockDiag {k : Type u} {I : Type u₁} [CommSemiring k] [DecidableEq I]
    (V : I → Type v) [∀ i : I, AddCommMonoid (V i)] [∀ i : I, Module k (V i)]
    (T : Module.End k (∀ j : I, V j)) (i : I) : Module.End k (V i) :=
  (LinearMap.proj i).comp (T.comp (coordEmbed V i))

theorem blockDiag_apply {k : Type u} {I : Type u₁} [CommSemiring k] [DecidableEq I]
    (V : I → Type v) [∀ i : I, AddCommMonoid (V i)] [∀ i : I, Module k (V i)]
    (T : Module.End k (∀ j : I, V j)) (i : I) (x : V i) :
    blockDiag V T i x = T (coordEmbed (k := k) V i x) i :=
  rfl

/-- **Block-permuted trace formula** (v2 Proposition 24.6 Step 2, p. 376):
for any finite family of finite-dimensional vector spaces `V : I → Type v` over a field `k`,
any permutation `σ : Equiv.Perm I`, and any endomorphism `T : Module.End k (∀ i : I, V i)`
sending the `i`-th summand into the `σ i`-th summand, the total trace equals the sum of the
diagonal block traces over the `σ`-fixed indices:
`LinearMap.trace k (∀ i : I, V i) T = ∑ i ∈ Finset.univ.filter (fun i => σ i = i), LinearMap.trace k (V i) (blockDiag V T i)`. -/
theorem block_permuted_trace_eq_fixed_sum {k : Type u} {I : Type u₁} {V : I → Type v}
    [Field k] [Fintype I] [DecidableEq I]
    [∀ i : I, AddCommGroup (V i)] [∀ i : I, Module k (V i)] [∀ i : I, FiniteDimensional k (V i)]
    (σ : Equiv.Perm I) (T : Module.End k (∀ i : I, V i))
    (hperm : ∀ (i : I) (v : V i) (j : I), j ≠ σ i → T (coordEmbed (k := k) V i v) j = 0) :
    LinearMap.trace k (∀ i : I, V i) T =
      ∑ i ∈ Finset.univ.filter (fun i : I => σ i = i),
        LinearMap.trace k (V i) (blockDiag V T i) := by
  have hid : ∑ i : I, (coordEmbed V i).comp (LinearMap.proj (R := k) (φ := V) i) =
      (LinearMap.id : Module.End k (∀ j : I, V j)) := by
    refine LinearMap.ext fun f => funext fun j => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.id_apply, Finset.sum_apply]
    change ∑ i : I, (if h : j = i then h ▸ f i else 0) = f j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hT : T = ∑ i : I, (T.comp (coordEmbed V i)).comp (LinearMap.proj (R := k) (φ := V) i) := by
    refine LinearMap.ext fun f => ?_
    have hf : f = (∑ i : I, (coordEmbed V i).comp (LinearMap.proj (R := k) (φ := V) i)) f := by
      rw [hid]; rfl
    conv_lhs => rw [hf]
    simp [LinearMap.sum_apply, map_sum]
  conv_lhs => rw [hT]
  rw [map_sum]
  have hterm : ∀ i : I,
      LinearMap.trace k (∀ j : I, V j)
        ((T.comp (coordEmbed V i)).comp (LinearMap.proj (R := k) (φ := V) i)) =
      LinearMap.trace k (V i) (blockDiag V T i) := by
    intro i
    exact (LinearMap.trace_comp_comm'
      (T.comp (coordEmbed V i))
      (LinearMap.proj (R := k) (φ := V) i)).symm
  simp_rw [hterm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hfix : σ i = i
  · simp [hfix]
  · simp only [hfix, ↓reduceIte]
    have hzero : blockDiag V T i = 0 := by
      ext v
      exact hperm i v i (Ne.symm hfix)
    rw [hzero, map_zero]

/-- Corollary of `block_permuted_trace_eq_fixed_sum`: if the total trace of a block-permuted
endomorphism `T` is non-zero, then there exists a `σ`-fixed index `i` whose diagonal block trace
is non-zero. -/
theorem block_permuted_trace_ne_zero_exists_fixed {k : Type u} {I : Type u₁} {V : I → Type v}
    [Field k] [Fintype I] [DecidableEq I]
    [∀ i : I, AddCommGroup (V i)] [∀ i : I, Module k (V i)] [∀ i : I, FiniteDimensional k (V i)]
    (σ : Equiv.Perm I) (T : Module.End k (∀ i : I, V i))
    (hperm : ∀ (i : I) (v : V i) (j : I), j ≠ σ i → T (coordEmbed (k := k) V i v) j = 0)
    (hne : LinearMap.trace k (∀ i : I, V i) T ≠ 0) :
    ∃ i : I, σ i = i ∧ LinearMap.trace k (V i) (blockDiag V T i) ≠ 0 := by
  rw [block_permuted_trace_eq_fixed_sum σ T hperm] at hne
  obtain ⟨i, hi, hti⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨i, (Finset.mem_filter.mp hi).2, hti⟩

end BlockPermutedTrace

section Prop246HypercubeTrace

/-- Induced action of a diagram permutation `u : Equiv.Perm (Fin n)` on the hypercube vertices
`{0, 1}^n = (Fin n → Bool)` (v2 Proposition 24.6 Step 2, p. 376). -/
def hypercubeAction {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n → Bool) where
  toFun := fun u =>
    { toFun := fun ε i => ε (u⁻¹ i)
      invFun := fun ε i => ε (u i)
      left_inv := fun ε => funext fun i => by simp
      right_inv := fun ε => funext fun i => by simp }
  map_one' := by ext ε i; simp
  map_mul' := fun u v => by
    ext ε i
    change ε ((u * v)⁻¹ i) = ε (v⁻¹ (u⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

theorem hypercubeAction_apply {n : ℕ} (u : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (i : Fin n) :
    hypercubeAction u ε i = ε (u⁻¹ i) :=
  rfl

/-- Hamming weight `|ε|` of a hypercube vertex `ε : Fin n → Bool`. -/
def hypercubeWeight {n : ℕ} (ε : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ε i = true)).card

/-- Induced permutation of `u : Equiv.Perm (Fin n)` on the zero-coordinates `{i // ε i = false}`
of a `u`-fixed vertex `ε` (`hypercubeAction u ε = ε`), used for `sgn(ε)` in the sum before v2 eq. (24.9) (p. 376). -/
def zeroCoordPerm {n : ℕ} (u : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (hfix : hypercubeAction u ε = ε) : Equiv.Perm {i : Fin n // ε i = false} where
  toFun := fun i =>
    ⟨u i.1, by
      have h := congrFun hfix (u i.1)
      change ε (u⁻¹ (u i.1)) = ε (u i.1) at h
      have hinv : u⁻¹ (u i.1) = i.1 := u.symm_apply_apply i.1
      rw [hinv] at h
      rw [← h, i.2]⟩
  invFun := fun i =>
    ⟨u⁻¹ i.1, by
      have h := congrFun hfix i.1
      change ε (u⁻¹ i.1) = ε i.1 at h
      rw [h, i.2]⟩
  left_inv := fun i => Subtype.ext (u.symm_apply_apply i.1)
  right_inv := fun i => Subtype.ext (u.apply_symm_apply i.1)

theorem zeroCoordPerm_apply {n : ℕ} (u : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (hfix : hypercubeAction u ε = ε) (i : {i : Fin n // ε i = false}) :
    (zeroCoordPerm u ε hfix i).1 = u i.1 :=
  rfl

/-- **Proposition 24.6, Step 2** (v2 p. 376). The hypothesis `hsum` is the displayed formula for the
supertrace of `W(M)` as a signed sum over the fixed vertices. The conclusion is eq. (24.9): some
vertex is fixed by `u` and has nonzero supertrace. -/
theorem prop24_6_step2_fixed_vertex_exists {k : Type u} [CommRing k] {n : ℕ}
    (u : Equiv.Perm (Fin n)) (StrW : k) (StrM : (Fin n → Bool) → k)
    (hStrW_ne : StrW ≠ 0)
    (hsum : StrW =
      ∑ ε ∈ (Finset.univ.filter (fun ε : Fin n → Bool => hypercubeAction u ε = ε)).attach,
        ((-1 : k) ^ (n - hypercubeWeight ε.1)) *
        ((Equiv.Perm.sign (zeroCoordPerm u ε.1 (Finset.mem_filter.mp ε.2).2) : ℤ) : k) *
        StrM ε.1) :
    ∃ ε : Fin n → Bool, hypercubeAction u ε = ε ∧ StrM ε ≠ 0 := by
  rw [hsum] at hStrW_ne
  obtain ⟨⟨ε, hε⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hStrW_ne
  refine ⟨ε, (Finset.mem_filter.mp hε).2, ?_⟩
  intro h0
  rw [h0, mul_zero] at hterm
  exact hterm rfl

/-- The functional `L_f(h) = ∑ h(y) f(y) / #Aut(y)` on finitely supported functions (v2 p. 382). -/
noncomputable def traceFunctional {K : Type u} [Field K] {Y : Type v} (f : Y →₀ K) (aut : Y → ℕ) :
    (Y →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun y => f y * (aut y : K)⁻¹

theorem traceFunctional_apply {K : Type u} [Field K] {Y : Type v} (f h : Y →₀ K) (aut : Y → ℕ) :
    traceFunctional f aut h = ∑ y ∈ h.support, h y * (f y * (aut y : K)⁻¹) := by
  simp [traceFunctional, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The complex conjugate of `f`, transported along an isomorphism `ι` with `ℂ` (v2 p. 387). -/
noncomputable def conjFunction {K : Type u} [Field K] {Y : Type v} (ι : K ≃+* ℂ) (f : Y →₀ K) :
    Y →₀ K :=
  f.mapRange (fun a => ι.symm (star (ι a))) (by simp)

theorem conjFunction_apply {K : Type u} [Field K] {Y : Type v} (ι : K ≃+* ℂ) (f : Y →₀ K) (y : Y) :
    ι (conjFunction ι f y) = star (ι (f y)) := by
  simp [conjFunction]

/-- The value of `L_f` at the conjugate of `f` is the weighted sum of `|f(y)| ^ 2`. -/
theorem traceFunctional_conjFunction {K : Type u} [Field K] {Y : Type v} (ι : K ≃+* ℂ) (f : Y →₀ K)
    (aut : Y → ℕ) :
    ι (traceFunctional f aut (conjFunction ι f)) =
      ((∑ y ∈ f.support, ‖ι (f y)‖ ^ 2 / (aut y : ℝ) : ℝ) : ℂ) := by
  have hsub : (conjFunction ι f).support ⊆ f.support := Finsupp.support_mapRange
  have hsum : traceFunctional f aut (conjFunction ι f) =
      ∑ y ∈ f.support, conjFunction ι f y * (f y * (aut y : K)⁻¹) := by
    rw [traceFunctional_apply]
    refine Finset.sum_subset hsub fun y _ hy => ?_
    rw [Finsupp.notMem_support_iff.mp hy, zero_mul]
  rw [hsum, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul, map_mul, map_inv₀, map_natCast, conjFunction_apply, ← mul_assoc, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    div_eq_mul_inv]

/-- **Proposition 25.2, Step 7** (v2 p. 387). If `f` is nonzero and the space `V` of cuspidal
functions contains the conjugate of `f`, then `L_f` is nonzero on `V`. That the trace function and
its conjugate are cuspidal is an input, not proved here. -/
theorem prop25_2_step7_traceFunctional_ne_zero {K : Type u} [Field K] {Y : Type v} (ι : K ≃+* ℂ)
    (f : Y →₀ K) (hf : f ≠ 0) (aut : Y → ℕ) (haut : ∀ y, 0 < aut y) (V : Submodule K (Y →₀ K))
    (hV : conjFunction ι f ∈ V) : ∃ h : V, traceFunctional f aut h.1 ≠ 0 := by
  refine ⟨⟨conjFunction ι f, hV⟩, fun h0 => ?_⟩
  have h1 := traceFunctional_conjFunction ι f aut
  rw [h0, map_zero] at h1
  have hpos : 0 < ∑ y ∈ f.support, ‖ι (f y)‖ ^ 2 / (aut y : ℝ) := by
    refine Finset.sum_pos (fun y hy => ?_) (Finsupp.support_nonempty_iff.mpr hf)
    have hne : ι (f y) ≠ 0 := fun h => Finsupp.mem_support_iff.mp hy (by simpa using h)
    exact div_pos (pow_pos (norm_pos_iff.mpr hne) 2) (Nat.cast_pos.mpr (haut y))
  exact hpos.ne (by exact_mod_cast h1)

/-- The conjugate is needed: for `f = (1, i)` on two points of weight one, `L_f` vanishes on the
line spanned by `f`, but not at the conjugate of `f`. -/
theorem sample_conjugate_needed :
    let f : Fin 2 →₀ ℂ := Finsupp.single 0 1 + Finsupp.single 1 Complex.I
    traceFunctional f (fun _ => 1) f = 0 ∧
      traceFunctional f (fun _ => 1) (conjFunction (RingEquiv.refl ℂ) f) = 2 := by
  intro f
  have hL : ∀ h : Fin 2 →₀ ℂ, traceFunctional f (fun _ => 1) h = h 0 + h 1 * Complex.I := by
    intro h
    have hsum : traceFunctional f (fun _ => 1) h =
        ∑ y, h y * (f y * ((1 : ℕ) : ℂ)⁻¹) := by
      rw [traceFunctional_apply]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      rw [Finsupp.notMem_support_iff.mp hy, zero_mul]
    rw [hsum, Fin.sum_univ_two]
    simp [f]
  have hc : ∀ y, conjFunction (RingEquiv.refl ℂ) f y = star (f y) := fun y =>
    conjFunction_apply (RingEquiv.refl ℂ) f y
  refine ⟨?_, ?_⟩
  · rw [hL]
    simp [f]
  · rw [hL, hc, hc]
    simp [f]
    norm_num

/-- The triality rotation `(0 1 2)` of the diagram `D₄`, with central node `3`. -/
def trialityPerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

theorem trialityPerm_fixes_zero :
    hypercubeAction trialityPerm (fun _ => false) = (fun _ => false) :=
  rfl

/-- Triality fixes four of the sixteen vertices, and its sign on the zero coordinates of the
vertex `0` is `+1`. -/
theorem sample_triality_vertices :
    (Finset.univ.filter (fun ε : Fin 4 → Bool => hypercubeAction trialityPerm ε = ε)).card = 4 ∧
      Equiv.Perm.sign (zeroCoordPerm trialityPerm (fun _ => false) trialityPerm_fixes_zero) = 1 := by
  refine ⟨by decide, ?_⟩
  let p := zeroCoordPerm trialityPerm (fun _ => false) trialityPerm_fixes_zero
  have hcube : p ^ 3 = 1 := by
    ext ⟨i, hi⟩
    rw [pow_succ, pow_succ, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change (p (p (p ⟨i, hi⟩))).1.1 = i.1
    simp only [p, zeroCoordPerm_apply]
    fin_cases i <;> decide
  have hsign3 : (Equiv.Perm.sign p) ^ 3 = 1 := by
    rw [← map_pow, hcube, map_one]
  have hsign2 : (Equiv.Perm.sign p) ^ 2 = 1 := Int.units_sq _
  calc Equiv.Perm.sign p
      = (Equiv.Perm.sign p) ^ 2 * Equiv.Perm.sign p := by rw [hsign2, one_mul]
    _ = (Equiv.Perm.sign p) ^ 3 := by rw [← pow_succ]
    _ = 1 := hsign3

/-- The specialization factor for `q = 7`, `d₀ = 2` and cycles of length `3` and `1`. -/
theorem sample_specialization_factor :
    (7 : ℚ) ^ 2 * ∏ i : Fin 2, ((7 : ℚ) ^ (![3, 1] i) - 1) ≠ 0 := by
  refine (prop24_4_specialization_factor_ne_zero (7 : ℚ) (by norm_num) (fun m hm => ?_)
    2 ![3, 1] (fun i => by fin_cases i <;> decide)).1
  have hp : (7 : ℚ) ^ 1 ≤ (7 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have h1 : (1 : ℚ) < (7 : ℚ) ^ m := by linarith [pow_one (7 : ℚ)]
  exact ne_of_gt h1

/-- The operator `(x₀, x₁, x₂) ↦ (2 x₁, 5 x₀, 7 x₂)` on `ℚ³`. -/
def samplePermutedOperator : Module.End ℚ (Fin 3 → ℚ) where
  toFun := fun x => ![2 * x 1, 5 * x 0, 7 * x 2]
  map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
  map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring

/-- The operator exchanges the first two summands, so its trace is the block at the fixed one. -/
theorem sample_permuted_trace : LinearMap.trace ℚ (Fin 3 → ℚ) samplePermutedOperator = 7 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hperm : ∀ (i : Fin 3) (v : ℚ) (j : Fin 3),
      j ≠ σ i → samplePermutedOperator (coordEmbed (k := ℚ) (fun _ : Fin 3 => ℚ) i v) j = 0 := by
    intro i v j hj
    fin_cases i <;> fin_cases j <;>
      simp [σ, samplePermutedOperator, coordEmbed, Equiv.swap_apply_def] at hj ⊢
  rw [block_permuted_trace_eq_fixed_sum (V := fun _ : Fin 3 => ℚ) σ samplePermutedOperator hperm]
  have hfilt : Finset.univ.filter (fun i : Fin 3 => σ i = i) = {2} := by decide
  rw [hfilt, Finset.sum_singleton]
  have hblk : blockDiag (fun _ : Fin 3 => ℚ) samplePermutedOperator 2 =
      (7 : ℚ) • (LinearMap.id : Module.End ℚ ℚ) := by
    refine LinearMap.ext fun x => ?_
    simp [blockDiag, samplePermutedOperator, coordEmbed]
  rw [hblk, map_smul, LinearMap.trace_id]
  simp

end Prop246HypercubeTrace

end Liuxiv.GeometricSplitCentralizerAndHypercubeTrace
