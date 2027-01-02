import Conjectures.LanglandsBridges.Assembly.LiuV4.FormOrigin
namespace LiuGlobalTransfer.Form
noncomputable section
set_option maxHeartbeats 4000000
variable {A : Type} [Group A] [TopologicalSpace A] {rat : A → Prop}
  {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}

def rightReg (A : Type) [Group A] : Representation ℂ A (A → ℂ) where
  toFun a := {
    toFun := fun y x => y (x*a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by ext y x; exact congrArg y (mul_one x)
  map_mul' a b := by ext y x; exact congrArg y (mul_assoc x a b).symm

def cyclic (f : A → ℂ) : Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (Set.range fun a => rightReg A a f)

omit [TopologicalSpace A] in
theorem cyclic_self (f : A → ℂ) : f ∈ cyclic f :=
  Submodule.subset_span ⟨1, by change rightReg A 1 f = f; rw [map_one]; rfl⟩

omit [TopologicalSpace A] in
theorem cyclic_shift (a : A) {y : A → ℂ} (hy : y ∈ cyclic f) :
    rightReg A a y ∈ cyclic f := by
  have hh : cyclic f ≤ (cyclic f).comap (rightReg A a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨a*b,by change rightReg A (a*b) f = rightReg A a (rightReg A b f); rw [map_mul];rfl⟩
  exact hh hy

namespace Automorphic
variable (h : Automorphic rat f N)

def relations (h : Automorphic rat f N) : Subrepresentation (rightReg A) :=
  ⟨N,fun a _ hy => h.2.2.1 _ hy a⟩

def orbit (h : Automorphic rat f N) : Subrepresentation h.relations.quotient where
  toSubmodule := (cyclic f).map N.mkQ
  apply_mem_toSubmodule a := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨rightReg A a y,cyclic_shift a hy,rfl⟩

abbrev Space (h : Automorphic rat f N) := ↥h.orbit.toSubmodule
def rep (h : Automorphic rat f N) : Representation ℂ A h.Space := h.orbit.toRepresentation
def vec (h : Automorphic rat f N) : h.Space := ⟨N.mkQ f, f,cyclic_self f,rfl⟩

theorem nonzero (h : Automorphic rat f N) : h.vec ≠ 0 := by
  intro e
  have eq : N.mkQ f = 0 := congrArg Subtype.val e
  exact h.2.1 ((Submodule.Quotient.mk_eq_zero N).mp eq)

theorem irreducible (h : Automorphic rat f N) : h.rep.IsIrreducible := by
  have ne : (⊤ : Subrepresentation h.rep) ≠ ⊥ := by
    intro he
    have hh : h.vec ∈ (⊤ : Subrepresentation h.rep) := Submodule.mem_top
    rw [he] at hh
    exact h.nonzero hh
  refine { toNontrivial := ⟨⊤,⊥,ne⟩, eq_bot_or_eq_top := ?_ }
  intro Y
  by_cases hz : ∀ y ∈ Y, y = 0
  · left
    exact bot_unique (fun y hy => hz y hy)
  push Not at hz
  obtain ⟨y,hy,hne⟩ := hz
  obtain ⟨g,hg,eg⟩ := (show y.val ∈ (cyclic f).map N.mkQ from y.property)
  have ng : g ∉ N := by
    intro hgn
    apply hne
    exact Subtype.ext (eg.symm.trans ((Submodule.Quotient.mk_eq_zero N).mpr hgn))
  have gen : cyclic g ⊔ N = cyclic f := (h.2.2.2.2.1 g hg).2 ng
  let L := (Y.toSubmodule.map h.orbit.toSubmodule.subtype).comap N.mkQ
  have hs : cyclic f ≤ L := by
    rw [← gen]
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨a,rfl⟩
      refine ⟨h.rep a y,Y.apply_mem_toSubmodule a hy,?_⟩
      change h.relations.quotient a y.val = N.mkQ (rightReg A a g)
      rw [← eg]
      rfl
    · intro x hx
      exact ⟨0,Y.toSubmodule.zero_mem,((Submodule.Quotient.mk_eq_zero N).mpr hx).symm⟩
  right
  apply top_unique
  intro z _
  obtain ⟨b,hb,eb⟩ := (show z.val ∈ (cyclic f).map N.mkQ from z.property)
  obtain ⟨v,hv,ev⟩ := hs hb
  exact (show v = z from Subtype.ext (ev.trans eb)) ▸ hv

theorem smooth (h : Automorphic rat f N) (y : h.Space) :
    IsLocallyConstant (fun a => h.rep a y) := by
  obtain ⟨g,hg,eg⟩ := (show y.val ∈ (cyclic f).map N.mkQ from y.property)
  have eq : (fun a => (h.rep a y).val) = fun a => N.mkQ (rightReg A a g) := by
    funext a
    change h.relations.quotient a y.val = _
    rw [← eg]
    rfl
  have hc : IsLocallyConstant (fun a => (h.rep a y).val) := eq.symm ▸
    (show IsLocallyConstant (fun a => N.mkQ (rightReg A a g)) from
      (h.2.2.2.2.1 g hg).1.comp N.mkQ)
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun a =>
    ((IsLocallyConstant.iff_eventually_eq _).mp hc a).mono fun _ e => Subtype.ext e

#print axioms irreducible
#print axioms smooth
end Automorphic
end
end LiuGlobalTransfer.Form
