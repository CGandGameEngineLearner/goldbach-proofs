import InnerMixed
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ K : Subgroup A)

def orbitFiber (g : A) := {a : ↥(Γ ⊔ Ξ) // a.val * g ∈ K}

theorem fiber_nonempty (hz : Ξ ≤ Subgroup.center A) (g : A) :
    Nonempty (orbitFiber Γ Ξ K g) ↔ cell Γ Ξ K 1 g := by
  let : Ξ.Normal := Subgroup.normal_of_le_center hz
  constructor
  · rintro ⟨⟨a,h⟩⟩
    obtain ⟨b,hb,c,hc,e⟩ := Subgroup.mem_sup_of_normal_right.mp a⁻¹.property
    refine ⟨b,hb,c,hc,_,h,?_⟩
    rw [e,mul_one,Subgroup.coe_inv,inv_mul_cancel_left]
  · rintro ⟨b,hb,c,hc,u,hu,rfl⟩
    let a : ↥(Γ ⊔ Ξ) := ⟨b*c,Subgroup.mul_mem_sup hb hc⟩
    exact ⟨⟨a⁻¹,by change (b*c)⁻¹*(b*c*1*u) ∈ K;rw [mul_one,inv_mul_cancel_left];exact hu⟩⟩

def fiberEquiv (g : A) (a : orbitFiber Γ Ξ K g) :
    cellStab Γ Ξ K ≃ orbitFiber Γ Ξ K g where
  toFun b := ⟨⟨b.val*a.val.val,Subgroup.mul_mem _ b.property.1 a.val.property⟩, by
    change b.val*a.val.val*g ∈ K
    rw [mul_assoc]
    exact K.mul_mem b.property.2 a.property⟩
  invFun c := ⟨c.val.val*a.val.val⁻¹,Subgroup.mul_mem _ c.val.property
    (Subgroup.inv_mem _ a.val.property),by
      simpa [mul_assoc] using K.mul_mem c.property (K.inv_mem a.property)⟩
  left_inv b := Subtype.ext (mul_inv_cancel_right _ _)
  right_inv c := Subtype.ext (Subtype.ext (inv_mul_cancel_right _ _))

theorem fiber_formula (hz : Ξ ≤ Subgroup.center A) (g : A) :
    (Nat.card (orbitFiber Γ Ξ K g) : ℂ) =
      (Nat.card (cellStab Γ Ξ K) : ℂ) * deltaCell Γ Ξ K 1 g := by
  by_cases h : cell Γ Ξ K 1 g
  · obtain ⟨a⟩ := (fiber_nonempty Γ Ξ K hz g).mpr h
    rw [Nat.card_congr (fiberEquiv Γ Ξ K g a).symm]
    simp [deltaCell,h]
  · let : IsEmpty (orbitFiber Γ Ξ K g) := not_nonempty_iff.mp (mt (fiber_nonempty Γ Ξ K hz g).mp h)
    simp [deltaCell,h]
