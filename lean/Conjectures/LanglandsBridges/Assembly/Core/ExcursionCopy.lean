import Conjectures.LanglandsBridges.Assembly.Core.TupleParameter
noncomputable section
namespace ExcLabel
variable {k R V Z I : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

def post (S : R →ₐ[k] Module.End k V) : R →ₐ[k] Module.End k (Z →ₗ[k] V) where
  toFun r := (S r).compRight k
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' a b := by ext; simp
  map_mul' a b := by ext; simp
  commutes' c := by ext; simp

def intertwining (A : I → Module.End k Z) (T : I → Module.End k V) :
    Submodule k (Z →ₗ[k] V) where
  carrier := {f | ∀ i z, f (A i z) = T i (f z)}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg i z => by simp [hf i z,hg i z]
  smul_mem' := fun c f hf i z => by simp [hf i z]

/-- Excursions can mix different copies of one simple Hecke module. -/
structure IsoBlock (A : I → Module.End k Z) (T : I → Module.End k V)
    (S : R →ₐ[k] Module.End k V) : Prop where
  simple : ∀ B : Submodule k Z, (∀ i z, z ∈ B → A i z ∈ B) → B = ⊥ ∨ B = ⊤
  copy : ∃ f ∈ intertwining A T, f ≠ 0
  comm : ∀ r i, Commute (S r) (T i)

variable [IsAlgClosed k] [FiniteDimensional k Z] [FiniteDimensional k V]
    {A : I → Module.End k Z} {T : I → Module.End k V} {S : R →ₐ[k] Module.End k V}

theorem IsoBlock.eigenCopy (D : IsoBlock A T S) :
    ∃ (χ : R →ₐ[k] k) (f : Z →ₗ[k] V), f ≠ 0 ∧ Function.Injective f ∧
      (∀ i z, f (A i z) = T i (f z)) ∧ ∀ r z, S r (f z) = χ r • f z := by
  have stable (r : R) (f : Z →ₗ[k] V) (hf : f ∈ intertwining A T) :
      post S r f ∈ intertwining A T := by
    intro i z
    change S r (f (A i z)) = T i (S r (f z))
    rw [hf i z]
    exact DFunLike.congr_fun (D.comm r i).eq (f z)
  obtain ⟨χ,f,hf,hm,he⟩ := common (post S) (intertwining A T)
    (by obtain ⟨f,hf,hn⟩ := D.copy; intro e;rw [e] at hf;exact hn hf) stable
  refine ⟨χ,f,hf,?_,hm,fun r z => DFunLike.congr_fun (he r) z⟩
  apply LinearMap.ker_eq_bot.mp
  rcases D.simple (LinearMap.ker f) (by
    intro i z hz
    rw [LinearMap.mem_ker,hm i z,LinearMap.mem_ker.mp hz,map_zero]) with h|h
  · exact h
  · exact (hf (LinearMap.ker_eq_top.mp h)).elim
end ExcLabel
#print axioms ExcLabel.IsoBlock.eigenCopy
