
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.GeoCorr.Lattice
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.GeoCorr.IteratedHecke

/-! Index-one modifications with the central translation retained. -/
noncomputable section
namespace LFInfra.GeoCorr.GL2
open PowerSeries
variable {k : Type*} [Field k]

def endpoint (a b : Option k) : Lattice k := (frame a ∘ₗ frame b).range

theorem inside (a b : Option k) : endpoint a b ≤ branch a := by
  rintro _ ⟨w, rfl⟩
  exact ⟨frame b w, rfl⟩

/-- The local infinity branch in each of our adapted frames goes back. -/
theorem back (a : Option k) : endpoint a none = scalar X := by
  apply le_antisymm
  · rintro _ ⟨⟨u,v⟩, rfl⟩
    cases a with
    | none => exact ⟨(u,v), rfl⟩
    | some t =>
      refine ⟨(v, C t * v + u), Prod.ext rfl ?_⟩
      change X * (C t * v + u) = C t * (X * v) + X * u
      ring
  · rintro _ ⟨⟨u,v⟩, rfl⟩
    cases a with
    | none => exact ⟨(u,v), rfl⟩
    | some t =>
      refine ⟨(v - C t * u,u), Prod.ext rfl ?_⟩
      change C t * (X * u) + X * (v - C t * u) = X * v
      ring

theorem central_shift : scalar (X : k⟦X⟧) ≠ ⊤ := by
  intro e
  have h : scalar (X : k⟦X⟧) ≤ branch none := by
    rw [← back (none : Option k)]
    exact inside _ _
  exact scalar_imprimitive h (show frame (none : Option k) (1,0) ∈ scalar X by
    rw [e]; trivial) (column _)

theorem forward (a : Option k) (b : k) :
    ∃ w ∈ endpoint a (some b), Primitive w := by
  refine ⟨_, ⟨(1,0),rfl⟩, ?_⟩
  cases a <;> simp [Primitive, frame]

theorem return_iff (a b : Option k) : Homothetic (endpoint a b) ↔ b = none := by
  constructor
  · rintro ⟨r, _, e⟩
    cases b with
    | none => rfl
    | some t =>
      obtain ⟨w, hw, hp⟩ := forward a t
      rw [e] at hw
      exact (scalar_imprimitive (a := a) (e ▸ inside a (some t)) hw hp).elim
  · rintro rfl
    exact ⟨X, X_ne_zero, back _⟩

theorem forward_injective :
    Function.Injective (fun p : Option k × k => endpoint p.1 (some p.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  change endpoint a (some b) = endpoint c (some d) at e
  obtain ⟨w, hw, hp⟩ := forward a b
  have h : a = c := line_unique hp (inside _ _ hw) (inside _ _ (e ▸ hw))
  subst c
  unfold endpoint at e
  rw [LinearMap.range_comp, LinearMap.range_comp] at e
  have eb := Submodule.map_injective_of_injective (frame_injective a) e
  exact Prod.ext rfl (Option.some.inj (branch_injective eb))

variable (k)

def first : Span Unit (Option k) (Option k) := ⟨fun _ => (), id⟩

def second : Span (Option k) (Lattice k) (Option k × Option k) :=
  ⟨Prod.fst, fun r => endpoint r.1 r.2⟩

abbrev Paths := (first k).Pull (second k)
def finish := ((first k).comp (second k)).q

def pairPaths : (Option k × Option k) ≃ Paths k where
  toFun p := ⟨(p.1,p),rfl⟩
  invFun r := r.val.2
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨⟨a,b,c⟩,h⟩
    change a = b at h
    subst b
    rfl

/-- One genuine fiber-product path over each first branch. -/
def returns : Option k ≃ {r : Paths k // Homothetic (finish k r)} where
  toFun a := ⟨pairPaths k (a,none), (return_iff a none).mpr rfl⟩
  invFun r := r.val.val.1
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨⟨⟨a,b,c⟩,h⟩,e⟩
    change a = b at h
    subst b
    have hc : c = none := (return_iff a c).mp e
    subst c
    rfl

theorem returns_central (r : Paths k) (h : Homothetic (finish k r)) :
    finish k r = scalar X := by
  obtain ⟨a,e⟩ := (returns k).surjective ⟨r,h⟩
  exact (congrArg (finish k) (congrArg Subtype.val e)).symm.trans (back a)

variable [Fintype k]

omit [Field k] in
theorem branch_count : Fintype.card (Option k) = Fintype.card k + 1 :=
  Fintype.card_option

theorem distinct_branches :
    Nat.card (Set.range (branch (k := k))) = Fintype.card k + 1 := by
  rw [← Nat.card_congr (Equiv.ofInjective _ branch_injective),
    Nat.card_eq_fintype_card, branch_count]

theorem index_one (a : Option k) :
    Nat.card (Plane k ⧸ (branch a).toAddSubgroup) = Fintype.card k := by
  rw [Nat.card_congr (quotient a).toEquiv, Nat.card_eq_fintype_card]

theorem return_count :
    Nat.card {r : Paths k // Homothetic (finish k r)} = Fintype.card k + 1 := by
  rw [← Nat.card_congr (returns k), Nat.card_eq_fintype_card, branch_count]

variable {k} {M : Type*} [AddCommMonoid M]

abbrev Frame (k : Type*) [Field k] := Module.End k⟦X⟧ (Plane k)

def T₁ (f : Frame k → M) (g : Frame k) : M := ∑ a, f (g ∘ₗ frame a)

/-- The q(q+1) primitive branches, each taken once by forward_injective. -/
def T₂ (f : Lattice k → M) (g : Frame k) : M :=
  ∑ a : Option k, ∑ b : k, f ((endpoint a (some b)).map g)

def S (f : Lattice k → M) (g : Frame k) : M := f ((scalar X).map g)

theorem quadratic (f : Lattice k → M) (g : Frame k) :
    T₁ (T₁ (fun h => f h.range)) g =
      T₂ f g + (Fintype.card k + 1) • S f g := by
  have h (a b : Option k) :
      ((g ∘ₗ frame a) ∘ₗ frame b).range = (endpoint a b).map g := by
    rw [LinearMap.comp_assoc, LinearMap.range_comp]
    rfl
  unfold T₁
  simp only [h]
  conv_lhs =>
    arg 2
    ext a
    rw [Fintype.sum_option, back, add_comm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, branch_count]
  rfl

theorem paths_operator [DecidableEq (Option k)] (f : Lattice k → M) :
    (∑ r : Paths k, f (finish k r)) =
      T₁ (T₁ (fun h => f h.range)) (LinearMap.id : Frame k) := by
  rw [← (pairPaths k).sum_comp, Fintype.sum_prod_type]
  rfl


/-- Evaluation on the actual path set. The second term is supported at XΛ. -/
theorem paths_quadratic [DecidableEq (Option k)] (f : Lattice k → M) :
    (∑ r : Paths k, f (finish k r)) =
    (∑ a : Option k, ∑ b : k, f (endpoint a (some b))) +
      (Fintype.card k + 1) • f (scalar X) := by
  rw [paths_operator, quadratic]
  simp [T₂, S]

/-- Forgetting the intermediate step on the primitive part loses no multiplicity. -/
theorem primitive_sum [DecidableEq (Lattice k)] (f : Lattice k → M) :
    T₂ f LinearMap.id =
      ∑ L ∈ Finset.univ.image (fun r : Option k × k => endpoint r.1 (some r.2)), f L := by
  rw [Finset.sum_image forward_injective.injOn, Fintype.sum_prod_type]
  simp [T₂]

end LFInfra.GeoCorr.GL2
