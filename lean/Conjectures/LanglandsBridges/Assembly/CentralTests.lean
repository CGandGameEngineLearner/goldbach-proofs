import Conjectures.LanglandsBridges.Assembly.DiscreteCentral
namespace V1Assembly
open LiuAssembly LiuSynthesis
set_option maxHeartbeats 4600000
variable {G W I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W]

def CentralTests (S : Set G) (J : Subgroup G) (n : I → ℕ)
    (p : ∀ i, Fin (n i) → G) (c : I → ℂ) (b : G →* ℂˣ) : Prop :=
  ∀ z ∈ S, ∃ i, n i = 1 ∧ (∀ a, z⁻¹ * p i a ∈ J) ∧ ‖c i‖ = ‖(b z : ℂ)‖

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem centralTests (S : Set G) (J : Subgroup G) (n : I → ℕ)
    (p : ∀ i, Fin (n i) → G) (c : I → ℂ) (b : G →* ℂˣ) (f : G → ℂ)
    (fix : ∀ j ∈ J, rightTranslate G j f = f)
    (eig : ∀ i, ∑ a, rightTranslate G (p i a) f = c i • f)
    (cent : Subgroup.closure S ≤ Subgroup.center G)
    (test : CentralTests S J n p c b) :
    ∀ z ∈ Subgroup.closure S, ∃ u : ℂˣ, ‖(u : ℂ)‖ = ‖(b z : ℂ)‖ ∧
      ∀ x, f (z*x) = (u : ℂ) * f x := by
  intro z hz
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i,hi,hp,hm⟩ := test z hz
    have nz : c i ≠ 0 := norm_ne_zero_iff.mp (hm.trans_ne (norm_ne_zero_iff.mpr (b z).ne_zero))
    refine ⟨Units.mk0 (c i) nz,hm,?_⟩
    intro x
    have he := congrFun (eig i) x
    rw [Finset.sum_apply] at he
    have e (a : Fin (n i)) : rightTranslate G (p i a) f x = f (z*x) := by
      have eq := congrFun (fix _ (hp a)) (x*z)
      change f (x*z*(z⁻¹*p i a)) = f (x*z) at eq
      rw [mul_assoc,mul_inv_cancel_left] at eq
      rw [← Subgroup.mem_center_iff.mp (cent (Subgroup.subset_closure hz)) x]
      exact eq
    simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hi,one_smul] at he
    exact he
  | one => exact ⟨1,by simp,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu,a⟩ := hx
    obtain ⟨v,hv,d⟩ := hy
    refine ⟨u*v,by simp [hu,hv],fun z => ?_⟩
    rw [mul_assoc,a,d,Units.val_mul,mul_assoc]
  | inv x _ hx =>
    obtain ⟨u,hu,a⟩ := hx
    refine ⟨u⁻¹,by simp [hu],fun y => ?_⟩
    have e := a (x⁻¹*y)
    rw [mul_inv_cancel_left] at e
    conv_rhs => rw [e,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
def ArithmeticLift (Γ J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (V : Submodule ℂ (G → ℂ))
    (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W) : Prop :=
  ∀ (D : Type) (d : D → RadicalData Γ) (ho : IsOpen (J : Set G)),
    (∀ i, (d i).average J ho f = 0) →
    ∀ [LocallyCompactSpace G] [SecondCountableTopology G], TwoSidedHaar G →
    ∀ (Λ : Type) [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
      (deg : G →* Λ) (χ : Λ →* ℂˣ) (S : Set G),
    let Ξ := Subgroup.closure S
    Continuous deg → Γ ≤ deg.ker → Ξ ≤ Subgroup.center G →
    (∀ z ∈ Ξ, deg z = 1 → z = 1) →
    CentralTests S J n p c (χ.comp deg) →
    (∃ B : Finset G, ∀ x, f x ≠ 0 → ∃ t : ↥(Γ ⊔ Ξ), ∃ y ∈ B, ∃ j ∈ J, x = t.val*y*j) →
    ∃ s : W →ₗ[ℂ] V,
      (∀ w, q (s w) = w) ∧
      (∀ g w, (s (π g w)).val = rightTranslate G g (s w).val) ∧
      let A := LinearMap.range (V.subtype.comp s)
      A ≤ periodKernel (fun i => (d i).period) ∧
      (∀ h ∈ A, ∀ g, rightTranslate G g h ∈ A) ∧
      (∀ h ∈ A, h ≠ 0 → Submodule.span ℂ (Set.range fun g => rightTranslate G g h) = A) ∧
      (s v).val ≠ 0 ∧ (∀ j ∈ J, rightTranslate G j (s v).val = (s v).val) ∧
      (∀ i, ∑ j, rightTranslate G (p i j) (s v).val = c i • (s v).val)

theorem arithmeticLift [T2Space G] (Γ J : Subgroup G) [DiscreteTopology Γ]
    (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (V : Submodule ℂ (G → ℂ))
    (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W)
    (fix : ∀ j ∈ J, rightTranslate G j f = f)
    (eig : ∀ i, ∑ a, rightTranslate G (p i a) f = c i • f)
    (lift : CuspLift Γ J n p c f V π q v) :
    ArithmeticLift Γ J n p c f V π q v := by
  unfold ArithmeticLift
  intro D d ho vanish _ _ haar Λ _ _ _ deg χ S Ξ hd hr hc hi test support
  have continuous : Continuous (χ.comp deg) :=
    (continuous_of_discreteTopology (f := χ)).comp hd
  have unit (γ) (hg : γ ∈ Γ) : ‖((χ.comp deg) γ : ℂ)‖ = 1 := by
    have e : deg γ = 1 := hr hg
    simp [e]
  exact lift D d ho vanish Ξ (χ.comp deg) (centralVolume Γ Ξ deg hd hr hc hi haar)
    continuous unit (centralTests S J n p c _ f fix eig hc test) support
#print axioms arithmeticLift
#print axioms centralTests
end V1Assembly
