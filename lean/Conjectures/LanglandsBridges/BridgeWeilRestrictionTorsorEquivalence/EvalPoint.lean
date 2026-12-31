import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Recover
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Points
open CategoryTheory
open scoped TensorProduct
namespace WRT
noncomputable section
variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    (P : CommAlgCat.{0} R ⥤ Type)
def ev (f : A →ₐ[R] B) (x : P.obj (.of R A)) : P.obj (.of R B) :=
  P.map (CommAlgCat.ofHom f) x

lemma ev_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (x : P.obj (.of R A)) :
    ev P (g.comp f) x = ev P g (ev P f x) := by
  simp only [ev,CommAlgCat.ofHom_comp,Functor.map_comp_apply]
lemma ev_id (x : P.obj (.of R A)) : ev P (AlgHom.id R A) x = x := by
  simp [ev]

variable [Algebra B C] [IsScalarTower R B C]
def RepPoint (B : Type) [CommRing B] [Algebra R B] [Algebra B C] (x : P.obj (.of R C)) :=
  ∀ (D : Type) [CommRing D] [Algebra R D] (φ : B →ₐ[R] D) (y : P.obj (.of R D)),
    ∃! k : C →ₐ[R] D, (∀ b, k (algebraMap B C b) = φ b) ∧ ev P k x = y

variable (x : P.obj (.of R C)) (hx : RepPoint P B x)
include hx in
theorem rep_inj (f g : C →ₐ[R] A)
    (hb : ∀ b : B, f (algebraMap B C b) = g (algebraMap B C b))
    (he : ev P f x = ev P g x) : f = g := by
  exact (hx A (g.comp (IsScalarTower.toAlgHom R B C)) (ev P g x)).unique
    ⟨hb,he⟩ ⟨fun _ => rfl,rfl⟩

include hx in
theorem coact : ∃ ρ : C →ₐ[B] B ⊗[R] C,
    ev P (ρ.restrictScalars R) x = ev P (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C) x := by
  obtain ⟨k,⟨hb,he⟩,_⟩ := hx (B ⊗[R] C) Algebra.TensorProduct.includeLeft
    (ev P Algebra.TensorProduct.includeRight x)
  exact ⟨⟨k.toRingHom,hb⟩, he⟩

variable (ρ : C →ₐ[B] B ⊗[R] C)
    (hρ : ev P (ρ.restrictScalars R) x = ev P (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C) x)

include hx hρ in
theorem counit (c : C) : tensorTargetDiagonal R B C (ρ c) = c := by
  let L := (tensorTargetDiagonal R B C).restrictScalars R
  have hL : L.comp Algebra.TensorProduct.includeRight = AlgHom.id R C := by
    ext a
    simp [L,tensorTargetDiagonal]
  have he : L.comp (ρ.restrictScalars R) = AlgHom.id R C := by
    apply rep_inj P x hx
    · intro b
      change tensorTargetDiagonal R B C (ρ (algebraMap B C b)) = algebraMap B C b
      rw [ρ.commutes,AlgHom.commutes]
    · rw [ev_comp,hρ,← ev_comp,hL]
  exact DFunLike.congr_fun he c

include hx hρ in
theorem coassoc (c : C) :
    Algebra.TensorProduct.map (.id R B) (ρ.restrictScalars R) (ρ c) =
      Algebra.TensorProduct.map (.id R B)
        (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C) (ρ c) := by
  let i : C →ₐ[R] B ⊗[R] C := Algebra.TensorProduct.includeRight
  let j : B ⊗[R] C →ₐ[R] B ⊗[R] (B ⊗[R] C) := Algebra.TensorProduct.includeRight
  let L := Algebra.TensorProduct.map (.id R B) (ρ.restrictScalars R)
  let K := Algebra.TensorProduct.map (.id R B) i
  have hL : L.comp i = j.comp (ρ.restrictScalars R) := by ext; simp [L,i,j]
  have hK : K.comp i = j.comp i := by ext; simp [K,i,j]
  have he : L.comp (ρ.restrictScalars R) = K.comp (ρ.restrictScalars R) := by
    apply rep_inj P x hx
    · intro b
      change L (ρ (algebraMap B C b)) = K (ρ (algebraMap B C b))
      rw [ρ.commutes]
      change L (b ⊗ₜ[R] (1:C)) = K (b ⊗ₜ[R] (1:C))
      simp [L,K]
    · change ev P (ρ.restrictScalars R) x = ev P i x at hρ
      rw [ev_comp,ev_comp,hρ,← ev_comp,← ev_comp,hL,hK,ev_comp,ev_comp,hρ]
  exact DFunLike.congr_fun he c
end
end WRT
