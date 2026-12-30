import InnerComponent
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Matrix.GeneralLinearGroup Field
noncomputable section
variable {F K E : Type} [Field F] [Field K] [Field E] {n : ℕ} (H : GroupModel F n)

variable {H} {a : InnerCocycle H} (P : InnerPresentation a)


variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem inner_principal (g : H.adelic) (hg : g ∈ P.rational k) (c : RationalCharacter H) :
    ∃ r : Fˣ, ∀ v, c.component v (g v) = Units.map (embedLocal v).toMonoidHom r := by
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hg
  obtain ⟨r,hr⟩ := inner_scalar P x c
  exact ⟨r,fun v => inner_component P x c r hr v _ (P.coordinates _ v)⟩

theorem inner_degree_zero (g : H.adelic) (hg : g ∈ P.rational k)
    (o : NormalizedOrders F) (c : RationalCharacter H) :
    characterDegree k o c g = 0 := by
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨r,hr⟩ := inner_principal P k g hg c
  unfold characterDegree orderAt
  simp_rw [hr]
  exact GRPeriods.principal_product k o r

theorem inner_twist {η : H.adelic →* ℂˣ} (h : UnitaryDegreeCharacter k η) :
    P.rational k ≤ η.ker := by
  obtain ⟨_,_,o,d,c,z,_,_,hz⟩ := h
  intro g hg
  change η g = 1
  rw [hz]
  exact Finset.prod_eq_one fun i _ => by rw [inner_degree_zero P k g hg o (c i),zpow_zero]
