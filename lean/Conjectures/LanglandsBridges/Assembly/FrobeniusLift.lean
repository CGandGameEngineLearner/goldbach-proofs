import Conjectures.LanglandsBridges.Assembly.InertiaCriterion
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure ArithmeticLift (v : Valuation (AlgebraicClosure F) Γ) (d : ℕ) where
  σ : Gal(AlgebraicClosure F/F)
  preserves : ∀ x, v (σ x) = v x
  residue : ∀ x, v x ≤ 1 → v (σ x - x ^ (Fintype.card k ^ d)) < 1

namespace ArithmeticLift
variable {k F} {v : Valuation (AlgebraicClosure F) Γ} {d : ℕ}
variable (a : ArithmeticLift k F v d)
theorem restriction : res k F a.σ = (phi k)⁻¹ ^ d := by
  let τ : Gal(AlgebraicClosure k/k) := res k F a.σ
  let ψ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  change τ = (ψ⁻¹)⁻¹ ^ d
  rw [inv_inv]
  apply AlgEquiv.ext
  intro x
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  by_contra hne
  have hx : v (emb k F x) ≤ 1 := by
    by_cases hz : x = 0
    · simp [hz]
    · exact (constant_unit k F v x hz).le
  have eq : emb k F (τ x) = a.σ (emb k F x) := by
    let _ := (emb k F).toAlgebra
    exact (a.σ.restrictScalars k).restrictNormal_commutes (AlgebraicClosure k) x
  have hd := constant_unit k F v _ (sub_ne_zero.mpr hne)
  rw [map_sub,eq,map_pow] at hd
  exact (a.residue _ hx).ne hd

def geometric : W k F :=
  ⟨(a.σ⁻¹,Multiplicative.ofAdd (d : ℤ)),by
    change res k F (a.σ : G F)⁻¹ = phi k ^ (d : ℤ)
    exact (map_inv (res k F) a.σ).trans ((congrArg Inv.inv a.restriction).trans
      (by rw [inv_pow,inv_inv,zpow_natCast]))⟩
theorem degree : (deg k F a.geometric).toAdd = d := rfl

variable {P : Type} {Δ : P → Type} [∀ i, LinearOrderedCommGroupWithZero (Δ i)]
variable (ν : ∀ i, Valuation (AlgebraicClosure F) (Δ i)) (i : P)
theorem difference (b c : ArithmeticLift k F (ν i) d) :
    b.geometric * c.geometric⁻¹ ∈ inertia k F ν i := by
  apply (inertia_iff k F ν i _).mpr
  constructor
  · intro x
    change ν i (b.σ.symm (c.σ x)) = ν i x
    simpa using (b.preserves (b.σ.symm (c.σ x))).symm.trans
      (show ν i (b.σ (b.σ.symm (c.σ x))) = ν i x by simp [c.preserves])
  · intro x hx
    change ν i (b.σ.symm (c.σ x) - x) < 1
    rw [← b.preserves, map_sub,AlgEquiv.apply_symm_apply]
    rw [← sub_add_sub_cancel _ (x ^ (Fintype.card k ^ d)) _]
    apply (ν i).map_add_lt (c.residue x hx)
    rw [Valuation.map_sub_swap]
    exact b.residue x hx

theorem independent {A : Type} [Group A] (r : W k F →* A)
    (h : inertia k F ν i ≤ r.ker) (b c : ArithmeticLift k F (ν i) d) :
    r b.geometric = r c.geometric := by
  have e := h (difference ν i b c)
  rwa [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at e
end ArithmeticLift
#print axioms ArithmeticLift.geometric
#print axioms ArithmeticLift.independent
end DanusWeil.Places
