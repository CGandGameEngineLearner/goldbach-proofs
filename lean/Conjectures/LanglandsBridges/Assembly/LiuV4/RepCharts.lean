import Conjectures.LanglandsBridges.Assembly.LiuV4.RepHecke
import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetCharts
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
variable {F : Type} [Field F] {m n : ℕ}
  {σ : G F →* Equiv.Perm (Fin n)}
  {H : Subgroup (U (Fin m) (B F))} {Q : Subgroup (U (Fin n) (B F))}
  {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)}


def ReturnedRep (H : Subgroup (U (Fin m) (B F))) (t : H ≃* Q)
    (V : Place F → ValuationSubring (B F))
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (f : Restricted (fun v => ↥(D v)) K → ℂ)
    (N : Submodule ℂ (Restricted (fun v => ↥(D v)) K → ℂ)) :=
  ∃ hH : ClosedModel H,
  let A := Original V hH
  let C := fun v => cut (A v) (O (V v))
  let X := Restricted (fun v => ↥(A v)) C
  let Y := Restricted (fun v => ↥(D v)) K
  let diag := fun x : X => ∃ a : H, (∀ i j, ∃ b : F, algebraMap F (B F) b = a.val.val i j) ∧
    ∀ v, (x v).val = ICv.mp (coeV (V v)) a.val
  ∃ (u : ∀ v, A v ≃ₜ* D v) (w : X ≃ₜ* Y),
    let L := fun v => (K v).comap (u v).toMulEquiv.toMonoidHom
    (∀ x v, w x v = u v (x v)) ∧
    (∀ᶠ v in cofinite, C v = L v) ∧
    (∀ v (a : H) (x : A v), x.val = ICv.mp (coeV (V v)) a.val ↔
      (u v x).val = ICv.mp (coeV (V v)) (t a).val) ∧
    ∃ (T : (X → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (g : X → ℂ) (M : Submodule ℂ (X → ℂ)),
      (∀ y x, T y (w x) = y x) ∧ T g = f ∧ M.map T.toLinearMap = N ∧
      RealizedQuotient C diag g M ∧ (M = ⊥ ↔ N = ⊥) ∧
      (∀ U, Invariant C L U g ↔ Invariant K K U f) ∧
      (∀ R, Vanishes (R ∘ w) g ↔ Vanishes R f) ∧
      ∀ v φ, Spherical C v (L v) g M (φ ∘ u v) ↔ Spherical K v (K v) f N φ

def RepCharts (Q : Subgroup (U (Fin n) (B F))) (σ : G F →* Equiv.Perm (Fin n))
    (V : Place F → ValuationSubring (B F))
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (f : Restricted (fun v => ↥(D v)) K → ℂ)
    (N : Submodule ℂ (Restricted (fun v => ↥(D v)) K → ℂ)) :=
  ∀ (m : ℕ) (H : Subgroup (U (Fin m) (B F))) (t : H ≃* Q),
    QuasiChart σ t → ReturnedRep H t V D K f N


theorem repCharts {V : Place F → ValuationSubring (B F)}
    {D : ∀ v, Subgroup (U (Fin n) (E (V v)))} {K : ∀ v, Subgroup ↥(D v)}
    {f : Restricted (fun v => ↥(D v)) K → ℂ}
    {N : Submodule ℂ (Restricted (fun v => ↥(D v)) K → ℂ)}
    (h : InEveryChart Q σ V D K f N) : RepCharts Q σ V D K f N := by
  intro m H t ht
  obtain ⟨hH,u,w,ev,co,nat,T,g,M,app,fg,mn,aut,bot,inv,van,sp⟩ := h m H t ht
  exact ⟨hH,u,w,ev,co,nat,T,g,M,app,fg,mn,realizeQuotient aut,bot,inv,van,sp⟩
#print axioms repCharts
end LiuGlobalTransfer.Form
