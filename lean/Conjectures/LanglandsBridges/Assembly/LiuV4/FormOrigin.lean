import Conjectures.LanglandsBridges.Assembly.LiuV4.FormCarries
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
variable {F : Type} [Field F] {m n : ℕ}
  {σ : G F →* Equiv.Perm (Fin n)}
  {H : Subgroup (U (Fin m) (B F))} {Q : Subgroup (U (Fin n) (B F))}
  {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)}

def Automorphic {A : Type} [Group A] [TopologicalSpace A] (rat : A → Prop)
    (f : A → ℂ) (N : Submodule ℂ (A → ℂ)) : Prop :=
  let tr := fun (a : A) (g : A → ℂ) (x : A) => g (x*a)
  let span := fun g => Submodule.span ℂ (Set.range fun a => tr a g)
  N ≤ span f ∧ f∉N ∧ (∀ g∈N, ∀ a, tr a g∈N) ∧
  (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
  (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g∉N → span g ⊔ N=span f)) ∧
  ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ (A → ℂ),
    FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y

def Origin (H : Subgroup (U (Fin m) (B F))) (t : H ≃* Q)
    (V : Place F → ValuationSubring (B F)) (j : ∀ v, U (Fin n) (E (V v)))
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (rat : Restricted (fun v => ↥(D v)) K → Prop)
    (R : (Restricted (fun v => ↥(D v)) K → ℂ) → Submodule ℂ (Restricted (fun v => ↥(D v)) K → ℂ) → Prop) := by
  classical
  exact
    ∃ hH : ClosedModel H,
    let A := Original V hH
    let C := fun v => cut (A v) (O (V v))
    let X := Restricted (fun v => ↥(A v)) C
    let Y := Restricted (fun v => ↥(D v)) K
    ∃ (u : ∀ v, A v ≃ₜ* D v) (w : X ≃ₜ* Y),
      (∀ x v, w x v = u v (x v)) ∧
      (∀ᶠ v in cofinite, ∀ x, x ∈ C v ↔ u v x ∈ K v) ∧
      (∀ v (x : H) (a : A v), a.val = ICv.mp (coeV (V v)) x.val ↔
        (u v a).val = j v * ICv.mp (coeV (V v)) (t x).val * (j v)⁻¹) ∧
      (∀ x : X, (∃ a : H, (∀ i j, ∃ b : F, algebraMap F (B F) b = a.val.val i j) ∧
        ∀ v, (x v).val = ICv.mp (coeV (V v)) a.val) ↔
      rat (w x)) ∧

      Carries _ _ _ C K u w ∧
      ∃ T : (X → ℂ) ≃ₗ[ℂ] (Y → ℂ), (∀ f x, T f (w x) = f x) ∧
        ∀ (f : X → ℂ) (N : Submodule ℂ (X → ℂ)),
        let diag := fun x : X => ∃ a : H, (∀ i j, ∃ b : F, algebraMap F (B F) b = a.val.val i j) ∧
          ∀ v, (x v).val = ICv.mp (coeV (V v)) a.val
        Automorphic diag f N →
        Automorphic rat (T f) (N.map T.toLinearMap) ∧ R (T f) (N.map T.toLinearMap)

theorem origin {t : H ≃* Q}
    {V : Place F → ValuationSubring (B F)} {j : ∀ v, U (Fin n) (E (V v))}
    {D : ∀ v, Subgroup (U (Fin n) (E (V v)))} {K : ∀ v, Subgroup ↥(D v)}
    {rat : Restricted (fun v => ↥(D v)) K → Prop}
    (R : (Restricted (fun v => ↥(D v)) K → ℂ) → Submodule ℂ (Restricted (fun v => ↥(D v)) K → ℂ) → Prop)
    (eq : Link H t V j D K rat)
    (go : ∀ f N, Automorphic rat f N → R f N) :
    Origin H t V j D K rat R := by
  classical
  obtain ⟨h,u,w,hw,lv,nat,diag⟩ := eq
  have tr := carries _ _ _ _ _ u w hw
  refine ⟨h,u,w,hw,lv,nat,diag,tr,?_⟩
  obtain ⟨T,_,_,_,_,ht,_,all⟩ := tr
  refine ⟨T,ht,?_⟩
  intro f N r hf
  have test := all (fun v => (K v).comap (u v).toMulEquiv.toMonoidHom) K (fun _ _ => Iff.rfl) f N
  have hs := (test.2.2.2.2.2.2.1 r rat diag).mp hf
  exact ⟨hs,go _ _ hs⟩
#print axioms origin
end LiuGlobalTransfer.Form
