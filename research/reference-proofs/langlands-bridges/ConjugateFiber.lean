import Mathlib
namespace V1Assembly.TraceRoute
variable {G N : Type*} [Group G] [Group N]

def orbitStab (P : Subgroup G) (e : N →* G) (w : G) : Subgroup N :=
  P.comap ((MulAut.conj w).toMonoidHom.comp e)

theorem mem_orbitStab (P : Subgroup G) (e : N →* G) (w : G) (x : N) :
    x ∈ orbitStab P e w ↔ w * e x * w⁻¹ ∈ P := Iff.rfl

def stabInto (P : Subgroup G) (e : N →* G) (w : G) : ↥(orbitStab P e w) →* ↥P :=
  (((MulAut.conj w).toMonoidHom.comp e).comp (orbitStab P e w).subtype).codRestrict P
    (fun x => x.property)

@[simp] theorem stabInto_val (P : Subgroup G) (e : N →* G) (w : G) (x : ↥(orbitStab P e w)) :
    (stabInto P e w x).val = w * e x.val * w⁻¹ := rfl

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace N]

theorem continuous_stabInto (P : Subgroup G) (e : N →* G) (w : G) (he : Continuous e) :
    Continuous (stabInto P e w) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (he.comp continuous_subtype_val)).mul continuous_const

theorem isClosed_orbitStab (P : Subgroup G) (e : N →* G) (w : G)
    (he : Continuous e) (hp : IsClosed (P : Set G)) :
    IsClosed (orbitStab P e w : Set N) := by
  exact hp.preimage (show Continuous (fun x => w * e x * w⁻¹) from
    (continuous_const.mul he).mul continuous_const)
end

def stabLattice (Λ B : Subgroup N) : Subgroup B := Λ.comap B.subtype

def stabEmbed (Λ B : Subgroup N) : ↥(stabLattice Λ B) →* ↥Λ :=
  (B.subtype.comp (stabLattice Λ B).subtype).codRestrict Λ (fun l => l.property)

@[simp] theorem stabEmbed_val (Λ B : Subgroup N) (l : ↥(stabLattice Λ B)) :
    (stabEmbed Λ B l).val = l.val.val := rfl

theorem stabEmbed_injective (Λ B : Subgroup N) : Function.Injective (stabEmbed Λ B) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥Λ => t.val) h))

theorem mem_iff_stabEmbed (P : Subgroup G) (e : N →* G) (w : G) (Λ : Subgroup N) (n : ↥Λ) :
    w * e n.val * w⁻¹ ∈ P ↔ ∃ l, stabEmbed Λ (orbitStab P e w) l = n := by
  constructor
  · intro h
    exact ⟨⟨⟨n.val,h⟩,n.property⟩,rfl⟩
  · rintro ⟨l,rfl⟩
    exact l.val.property

#print axioms stabInto_val
#print axioms continuous_stabInto
#print axioms isClosed_orbitStab
#print axioms stabEmbed_val
#print axioms stabEmbed_injective
#print axioms mem_iff_stabEmbed
end V1Assembly.TraceRoute
