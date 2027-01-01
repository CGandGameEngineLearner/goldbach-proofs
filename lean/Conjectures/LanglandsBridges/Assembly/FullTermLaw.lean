import Conjectures.LanglandsBridges.Assembly.PeriodLaw
import Conjectures.LanglandsBridges.Assembly.ConstantTermLaw
namespace V1Assembly
set_option maxHeartbeats 3600000

def FullTermLaw (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ J : Subgroup G)
    (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (rev : S → S) (f : G → ℂ) (c : S → ℂ) : Prop :=
  ConstantTermLaw G Γ J S ns gs rev f c ∧ PeriodLaw Γ J S ns gs f c

theorem fullTermLaw {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (Γ J : Subgroup G) (hJ : IsOpen (J : Set G))
    (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (rev : S → S)
    (f : G → ℂ) (c : S → ℂ)
    (hf : (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, rightTranslate G j f = f)
    (eig : ∀ j, (∑ l, rightTranslate G (gs j l) f) = c j • f) :
    FullTermLaw G Γ J S ns gs rev f c := by
  exact ⟨constantTermLaw Γ J hJ S ns gs rev f c hf eig,periodLaw Γ J hJ S ns gs f c hf eig⟩
#print axioms fullTermLaw
end V1Assembly
