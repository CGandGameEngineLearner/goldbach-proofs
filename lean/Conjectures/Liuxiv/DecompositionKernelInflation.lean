import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Inflation and decomposition subgroups

Jihao Liu, 2612.0205v1, pp. 31 and 34, proof of Theorem 4.3.
The density of the union of conjugate decomposition subgroups is an input.
We work on the full preimage of an arbitrary subgroup of the finite quotient.
-/

noncomputable section
namespace Liuxiv.DecompositionKernelInflation
open groupCohomology

variable {Γ Δ V : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group Δ] (q : Γ →* Δ) (D : V → Subgroup Γ) (A : Rep.{0} ℤ Δ) (S : Subgroup Δ)

abbrev upper := Rep.of (A.ρ.comp (q.comp (S.comap q).subtype))
abbrev lower := Rep.of (A.ρ.comp S.subtype)

def Above (c : cocycles₁ (upper q A S)) : Prop :=
  ∀ v r, ∃ a : A, ∀ g : S.comap q, r⁻¹ * g.val * r ∈ D v →
    c.val g = A.ρ (q g.val) a - a

def Below (b : cocycles₁ (lower A S)) : Prop :=
  ∀ v r, ∃ a : A, ∀ h : S, r⁻¹ * h.val * r ∈ (D v).map q →
    b.val h = A.ρ h.val a - a

open CategoryTheory

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- Local trivializations pass through the quotient in both directions.
To lift an element of the intersection, lift inside the decomposition group
first, then conjugate back into the preimage of S. -/
private theorem local_iff (sur : Function.Surjective q)
    (c : cocycles₁ (upper q A S)) (b : cocycles₁ (lower A S))
    (hb : ∀ g, c.val g = b.val (q.subgroupComap S g)) :
    Above q D A S c ↔ Below q D A S b := by
  constructor
  · intro h v t
    obtain ⟨r, rfl⟩ := sur t
    obtain ⟨a, ha⟩ := h v r
    refine ⟨a, fun x hx => ?_⟩
    obtain ⟨d, hd, he⟩ := Subgroup.mem_map.mp hx
    have eq : q (r * d * r⁻¹) = x.val := by
      simp [he, mul_assoc]
    let g : S.comap q := ⟨r * d * r⁻¹, show q _ ∈ S from eq.symm ▸ x.property⟩
    have hg : r⁻¹ * g.val * r ∈ D v := by
      simpa [g, mul_assoc] using hd
    have eg : q.subgroupComap S g = x := Subtype.ext eq
    rw [← eg, ← hb]
    exact ha g hg
  · intro h v r
    obtain ⟨a, ha⟩ := h v (q r)
    refine ⟨a, fun g hg => ?_⟩
    rw [hb]
    apply ha
    exact ⟨_, hg, by simp; rfl⟩

omit [IsTopologicalGroup Γ] in
/-- Inside the open kernel the action is trivial. A nonzero value would
give an open set meeting one of the conjugate decomposition groups. -/
private theorem vanishes [TopologicalSpace A] [T2Space A]
    (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (c : cocycles₁ (upper q A S)) (hc : Continuous (c.val : S.comap q → A))
    (loc : Above q D A S c) (g : S.comap q) (hg : q g.val = 1) :
    c.val g = 0 := by
  have hS : IsOpen (S.comap q : Set Γ) := op (S : Set Δ)
  have hn : IsOpen {x : S.comap q | c.val x ≠ (0 : A)} :=
    (isClosed_eq hc (continuous_const (y := (0 : A)))).isOpen_compl
  have ho := (op.isOpen_fiber 1).inter (hS.isOpenMap_subtype_val _ hn)
  by_contra h
  obtain ⟨_, ⟨v, r, hr⟩, hx, y, hy, rfl⟩ :=
    den.exists_mem_open ho ⟨g.val, hg, g, h, rfl⟩
  obtain ⟨a, ha⟩ := loc v r
  change q y.val = 1 at hx
  apply hy
  rw [ha y hr, hx, map_one]
  exact sub_self a

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- Vanishing on the kernel makes the representative itself constant
on the fibres, without any change by a coboundary. -/
private theorem factor (sur : Function.Surjective q)
    (c : cocycles₁ (upper q A S)) (hz : ∀ g : S.comap q, q g.val = 1 → c.val g = 0) :
    ∃ b : cocycles₁ (lower A S), ∀ g, c.val g = b.val (q.subgroupComap S g) := by
  have hs := q.subgroupComap_surjective S sur
  have mul (g h : S.comap q) : c.val (g * h) = A.ρ (q g.val) (c.val h) + c.val g :=
    (mem_cocycles₁_iff (A := upper q A S) c.val).mp c.property g h
  have same (g h : S.comap q) (e : q.subgroupComap S g = q.subgroupComap S h) :
      c.val g = c.val h := by
    have eh : q g.val = q h.val := congrArg Subtype.val e
    have hk : q (g⁻¹ * h).val = 1 := by simp [eh]
    simpa only [mul_inv_cancel_left, hz _ hk, map_zero, zero_add] using
      (mul g (g⁻¹ * h)).symm
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let b : S → A := fun x => c.val (s x)
  have lift (g : S.comap q) : b (q.subgroupComap S g) = c.val g :=
    same _ _ (hs' _)
  refine ⟨⟨b, ?_⟩, fun g => (lift g).symm⟩
  apply (mem_cocycles₁_iff (A := lower A S) b).mpr
  intro x y
  obtain ⟨g, rfl⟩ := hs x
  obtain ⟨h, rfl⟩ := hs y
  rw [← map_mul, lift, lift, lift]
  exact mul g h

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- Functoriality of H¹, expressed on actual representatives. -/
private theorem inflation (sur : Function.Surjective q) :
    ∃ F : H1 (lower A S) →ₗ[ℤ] H1 (upper q A S), Function.Injective F ∧
      ∀ (b : cocycles₁ (lower A S)) (c : cocycles₁ (upper q A S)),
        (∀ g, c.val g = b.val (q.subgroupComap S g)) → F (H1π _ b) = H1π _ c := by
  let f := q.subgroupComap S
  let φ : Rep.res f (lower A S) ⟶ upper q A S := 𝟙 _
  let F := (groupCohomology.map (A := lower A S) (B := upper q A S) f φ 1).hom
  have form (b : cocycles₁ (lower A S)) :
      F (H1π _ b) = H1π _ (mapCocycles₁ (A := lower A S) (B := upper q A S) f φ b) :=
    H1π_comp_map_apply (A := lower A S) (B := upper q A S) f φ b
  refine ⟨F, (injective_iff_map_eq_zero F).mpr ?_, ?_⟩
  · intro x
    induction x using H1_induction_on with
    | h b =>
      intro hx
      rw [form] at hx
      obtain ⟨a, ha⟩ := (H1π_eq_zero_iff _).mp hx
      refine (H1π_eq_zero_iff _).mpr ⟨a, funext fun h => ?_⟩
      obtain ⟨g, rfl⟩ := q.subgroupComap_surjective S sur h
      exact congrFun ha g
  · intro b c h
    rw [form]
    exact congrArg (H1π (upper q A S)) (Subtype.ext (funext fun g => (h g).symm))

/-- Inflation embeds the finite-layer cohomology. Every continuous, locally trivial
representative descends uniquely and has finite image. The topological group
assumption is retained as in the task statement, though openness of the fibres
and the supplied density suffice for the argument. -/
theorem descent [Finite Δ] [TopologicalSpace A] [T2Space A]
    (sur : Function.Surjective q) (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v}) :
    ∃ F : H1 (lower A S) →ₗ[ℤ] H1 (upper q A S), Function.Injective F ∧
      (∀ b : cocycles₁ (lower A S), ∃ c : cocycles₁ (upper q A S),
        (∀ g, c.val g = b.val (q.subgroupComap S g)) ∧ Continuous (c.val : S.comap q → A) ∧
        F (H1π _ b) = H1π _ c ∧ (Above q D A S c ↔ Below q D A S b)) ∧
      ∀ c : cocycles₁ (upper q A S), Continuous (c.val : S.comap q → A) →
        Above q D A S c → Set.Finite (Set.range c.val) ∧
          ∃! b : cocycles₁ (lower A S), Below q D A S b ∧
            (∀ g, c.val g = b.val (q.subgroupComap S g)) ∧ F (H1π _ b) = H1π _ c := by
  obtain ⟨F, hinj, form⟩ := inflation q A S sur
  refine ⟨F, hinj, ?_, ?_⟩
  · intro b
    let c := mapCocycles₁ (A := lower A S) (B := upper q A S) (q.subgroupComap S) (𝟙 _) b
    have hb (g : S.comap q) : c.val g = b.val (q.subgroupComap S g) := rfl
    refine ⟨c, hb, ?_, form b c hb, local_iff q D A S sur c b hb⟩
    have hl : IsLocallyConstant (q.subgroupComap S) := by
      apply IsLocallyConstant.iff_isOpen_fiber.mpr
      intro y
      have he : q.subgroupComap S ⁻¹' {y} = {g : S.comap q | q g.val = y.val} := by
        ext g
        exact Subtype.ext_iff
      rw [he]
      exact (op.isOpen_fiber y.val).preimage continuous_subtype_val
    exact (hl.comp (b.val : S → A)).continuous
  · intro c hc loc
    obtain ⟨b, hb⟩ := factor q A S sur c (vanishes q D A S op den c hc loc)
    refine ⟨(Set.finite_range b.val).subset ?_, b,
      ⟨(local_iff q D A S sur c b hb).mp loc, hb, form b c hb⟩, ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨_, (hb g).symm⟩
    · intro b' h'
      apply Subtype.ext
      funext h
      obtain ⟨g, rfl⟩ := q.subgroupComap_surjective S sur h
      exact (h'.2.1 g).symm.trans (hb g)

/-- On the inverse image of a decomposition subgroup, the prescribed local
primitive already trivializes the cocycle on the whole group. -/
theorem fixedField [Finite Δ] [TopologicalSpace A] [T2Space A]
    (sur : Function.Surjective q) (op : IsLocallyConstant q)
    (den : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (v : V) (c : cocycles₁ (upper q A ((D v).map q)))
    (hc : Continuous (c.val : ((D v).map q).comap q → A))
    (loc : Above q D A ((D v).map q) c) :
    ∀ a : A, (∀ g : ((D v).map q).comap q, g.val ∈ D v →
      c.val g = A.ρ (q g.val) a - a) →
      (∀ g, c.val g = A.ρ (q g.val) a - a) ∧ H1π _ c = 0 := by
  intro a ha
  obtain ⟨_, _, _, down⟩ := descent q D A ((D v).map q) sur op den
  obtain ⟨_, b, ⟨_, hb, _⟩, _⟩ := down c hc loc
  have all (g : ((D v).map q).comap q) : c.val g = A.ρ (q g.val) a - a := by
    obtain ⟨d, hd, he⟩ := Subgroup.mem_map.mp g.property
    let y : ((D v).map q).comap q := ⟨d, d, hd, rfl⟩
    have eq : q.subgroupComap ((D v).map q) y = q.subgroupComap ((D v).map q) g :=
      Subtype.ext he
    rw [hb g, ← eq, ← hb y, ha y hd, ← he]
  exact ⟨all, (H1π_eq_zero_iff _).mpr ⟨a, funext fun g => (all g).symm⟩⟩

end Liuxiv.DecompositionKernelInflation
