import LocalError125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field DegreeRoot
noncomputable section
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (δ : absoluteGaloisGroup F →* ℂ)

def constantKernel (F : Type) [Field F] : Subgroup (absoluteGaloisGroup F) where
  carrier := {g | FixesConstants g}
  one_mem' := fun _ _ _ _ _ _ => rfl
  mul_mem' := by
    intro a b ha hb q n _ hn x hx
    change galAct a (galAct b x) = x
    rw [hb q n hn x hx,ha q n hn x hx]
  inv_mem' := by
    intro a ha q n _ hn x hx
    apply (galAct a).injective
    rw [ha q n hn x hx]
    exact (galAct a).apply_symm_apply x

theorem geom_exponent (h : Set.Finite (δ '' {g | FixesConstants g})) :
    ∃ m : ℕ, 0 < m ∧ ∀ g, FixesConstants g → δ g ^ m = 1 := by
  let H := (constantKernel F).map δ.toHomUnits
  have hi : Function.Injective (fun z : H => (z.val : ℂ)) :=
    fun _ _ e => Subtype.ext (Units.ext e)
  have hm : ∀ z : H, (z.val : ℂ) ∈ δ '' {g | FixesConstants g} := by
    rintro ⟨z,g,hg,rfl⟩
    exact ⟨g,hg,rfl⟩
  let _ : Finite (δ '' {g | FixesConstants g}) := h
  let _ : Finite H := Finite.of_injective (fun z : H => (⟨_,hm z⟩ : δ '' {g | FixesConstants g}))
    (fun _ _ e => hi (congrArg Subtype.val e))
  refine ⟨Nat.card H,Nat.card_pos,fun g hg => ?_⟩
  let x : H := ⟨δ.toHomUnits g,g,hg,rfl⟩
  have he := congrArg (fun z : H => (z.val : ℂ)) (show x ^ Nat.card H = 1 from pow_card_eq_one')
  exact (Units.val_pow_eq_pow_val (δ.toHomUnits g) (Nat.card H)).symm.trans he

#print axioms geom_exponent
