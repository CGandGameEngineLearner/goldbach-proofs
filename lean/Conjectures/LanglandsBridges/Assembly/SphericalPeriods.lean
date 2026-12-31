import Conjectures.LanglandsBridges.Assembly.LeviPeriodLaw
namespace V1Assembly
open LiuAssembly LiuSynthesis
set_option maxHeartbeats 4800000
def RingLaw : Prop :=
  (by
  classical
  exact
    ∀ (X W J : Type) [CommGroup X] [Group W] [Fintype W]
      (σ : W →* MulAut X) (P : J → MonoidAlgebra ℂ X) (ht : X → ℕ),
    (∀ w m, ht (σ w m) = ht m) →
    (∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P j) = P j) →
    (∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m) →
    let T := MonoidAlgebra ℂ X
    let A := MvPolynomial J ℂ
    ∃ (_ : Algebra A T) (_ : MulSemiringAction W T),
      IsScalarTower ℂ A T ∧ SMulCommClass W A T ∧ Algebra.IsInvariant A T W ∧
      (∀ w (t : T), w • t = MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom t) ∧
      (∀ j, algebraMap A T (MvPolynomial.X j) = P j) ∧
      (∀ t : T, (∀ w : W, w • t = t) ↔ t ∈ Submodule.span ℂ (Set.range P)) ∧
      ∀ B : Subalgebra ℂ T, (∀ j, P j ∈ B) →
        ∃ (_ : Algebra A B), IsScalarTower ℂ A B ∧
          (∀ j, (algebraMap A B (MvPolynomial.X j)).val = P j) ∧
          (∀ b : B, IsIntegral A b) ∧
          ∃ i : B →ₐ[A] T, Function.Injective i ∧ ∀ b, i b = b.val)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def SphericalPeriods (Γ J : Subgroup G) (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
    {X : Type} [CommGroup X] (P : S → MonoidAlgebra ℂ X) (f : G → ℂ) (c : S → ℂ) : Prop := by
  classical
  exact ∀ (d : RadicalData Γ) (ho : IsOpen (J : Set G)),
    let C := d.period.term f
    ∀ M : Subgroup G, M ≤ Γ → M ≤ Subgroup.normalizer (d.N : Set G) →
    let H := d.N ⊔ M
    let Y := DoubleCoset.Quotient (H : Set G) (J : Set G)
    let cl := DoubleCoset.mk H J
    (∀ a ∈ H, ∀ x, C (a*x) = C x) ∧
    (∀ a ∈ H, ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ x, d.period.term y (a*x) = d.period.term y x) ∧
    d.average J ho f = C ∧
    (∀ x, C (cl x).out = C x) ∧
    (∀ j x, (∑ l, C (x * gs j l)) = c j * C x) ∧
    ∀ (B : Subalgebra ℂ (MonoidAlgebra ℂ X)) (hp : ∀ j, P j ∈ B)
      (ρ : B →ₐ[ℂ] Module.End ℂ (Y → ℂ)) (r : ℕ) (L : Multiplicative (Fin r → ℤ) →* B)
      (δ : Multiplicative (Fin r → ℤ) →* ℝ) (_ : ∀ a, 0 < δ a)
      (z : Multiplicative (Fin r → ℤ) →* G),
    (∀ a F x, ρ (L a) F (cl x) = F (cl (z a*x))) →
    (∀ j F x, ρ ⟨P j,hp j⟩ F (cl x) =
      ∑ l, F (cl (x * gs j l))) →
    (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => C (z a * x)) ∈ D) ∧
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ z (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (d.period.term y) = 0


theorem sphericalPeriods (law : RingLaw) (Γ J : Subgroup G)
    {S X W : Type} [CommGroup X] [Group W] [Fintype W]
    (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (σ : W →* MulAut X)
    (P : S → MonoidAlgebra ℂ X) (ht : X → ℕ)
    (stable : ∀ w m, ht (σ w m) = ht m)
    (inv : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P j) = P j)
    (tri : ∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m)
    (f : G → ℂ) (c : S → ℂ) (h : LeviPeriodLaw Γ J S ns gs f c) :
    SphericalPeriods Γ J S ns gs P f c := by
  classical
  unfold SphericalPeriods
  intro d ho C M hm hn H Y cl
  obtain ⟨a,b,u,v,e,rest⟩ := h d ho M hm hn
  refine ⟨a,b,u,v,e,?_⟩
  intro B hp ρ r L δ pos z trans op
  obtain ⟨alg,act,tower,comm,fixed,_,_,_,sub⟩ := law X W S σ P ht stable inv tri
  obtain ⟨ab,tb,ev,_,i,hi,_⟩ := sub B hp
  refine rest B (MonoidAlgebra ℂ X) W i hi ρ r L δ pos z trans ?_
  intro j F x
  have eq : algebraMap (MvPolynomial S ℂ) B (MvPolynomial.X j) = ⟨P j,hp j⟩ :=
    Subtype.ext (ev j)
  rw [eq]
  exact op j F x
#print axioms sphericalPeriods
end V1Assembly
