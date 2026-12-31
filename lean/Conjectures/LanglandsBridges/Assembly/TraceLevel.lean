import Conjectures.LanglandsBridges.Assembly.SpectralInput
import Conjectures.LanglandsBridges.BridgeV2FullLevelCharacterObstruction
namespace V1Assembly.TraceRoute
open Conjectures.LanglandsBridges
set_option maxHeartbeats 3000000
variable {E Q Γ B k P I : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group B] [TopologicalSpace B]
    [Field k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] [IsAlgClosed k]

def FiniteTwist (χ : Q →* ℂˣ) : Prop :=
  IsLocallyConstant χ ∧ ∃ m : ℕ, 0 < m ∧ ∀ z, χ z ^ m = 1

def PeriodsFrom (β : E →* Q) (f h : E → ℂ) : Prop :=
  (∀ a, β a = 1 → (∀ x, f (a*x) = f x) → ∀ x, h (a*x) = h x) ∧
  (∀ (A : Type) [MeasurableSpace A] (μ : MeasureTheory.Measure A) (u : A → E),
    (∀ a, β (u a) = 1) →
    (∀ x, MeasureTheory.Integrable (fun a => f (u a*x)) μ) →
    (∀ x, (∫ a, f (u a*x) ∂μ) = 0) →
    ∀ x, (∫ a, h (u a*x) ∂μ) = 0)

theorem fullLevel (K : Subgroup E) (β : E →* Q) (f : E → ℂ)
    (kc : IsCompact (K : Set E)) (cb : Continuous β) (lc : IsLocallyConstant f)
    (ne : f ≠ 0) (der : ∀ a ∈ K, β a = 1 → ∀ x, f (x*a) = f x)
    (op : ∃ J : Subgroup E, IsOpen (J : Set E) ∧ ∀ a ∈ J, ∀ x, f (x*a) = f x)
    (fr : P → Γ) (v : P) (Iv : Subgroup Γ) (s : (Q →* ℂˣ) → Γ →* B)
    (reg : I → B → k) (ι : ℂ ≃+* k)
    (T : P → I → Module.End k (E → k))
    (n : P → I → ℕ) (r : ∀ w i, Fin (n w i) → E)
    (c : ∀ w i, Fin (n w i) → ℂ) (z : P → I → Q)
    (formula : ∀ w i (h : E → ℂ) x, T w i (ι ∘ h) x =
      ι (∑ j, c w i j * h (x * r w i j)))
    (S : (Q →* ℂˣ) → Finset P)
    (away : ∀ χ, FiniteTwist χ → ∀ w, w ∉ S χ → ∀ i,
      (∀ j, β (r w i j) = z w i) ∧
      (∀ j, ∀ a ∈ K, Commute (r w i j) a) ∧
      reg i (s χ (fr w)) = ι (χ (z w i) : ℂ) * reg i (s 1 (fr w)) ∧
      ∀ x, ∑ j, c w i j * f (x*r w i j) = ι.symm (reg i (s 1 (fr w))) * f x)
    (spectral : ∀ χ, FiniteTwist χ → ∀ g ∈ Submodule.span ℂ
        (Set.range (fun a : K => fun x : E => f (x*a.val))),
      let h := fun x => (χ (β x) : ℂ) * g x
      h ≠ 0 → IsLocallyConstant h → (∀ a ∈ K, ∀ x, h (x*a) = h x) →
      PeriodsFrom β f h → SpectralInput fr v Iv (s χ) reg T (ι ∘ h) (S χ))
    (recip : ∀ χ, FiniteTwist χ → Iv ≤ (s χ).ker → ∀ a ∈ K, χ (β a) = 1) :
    (∀ a ∈ K, ∀ x, f (x*a) = f x) ∧ Iv ≤ (s 1).ker ∧
    ∀ i x, ∑ j, c v i j * f (x*r v i j) = ι.symm (reg i (s 1 (fr v))) * f x := by
  classical
  have nz : ∀ h : E → ℂ, h ≠ 0 → ι ∘ h ≠ 0 := by
    intro h hn e
    apply hn
    funext x
    apply ι.injective
    simpa using congrFun e x
  have fixed : ∀ a ∈ K, ∀ x, f (x*a) = f x := by
    by_contra! fail
    obtain ⟨χ,g,cl,fin,⟨a,ha,diff⟩,span,_,hn,hl,hk,left,test,per⟩ :=
      BridgeV2FullLevelCharacterObstruction E Q K β f kc cb lc der op fail
    have ok : FiniteTwist χ := ⟨cl,fin⟩
    apply diff
    apply recip χ ok _ a ha
    apply (SpectralInput.recover (spectral χ ok g span hn hl hk ⟨left,per⟩) (nz _ hn) _).1
    intro w hw i
    obtain ⟨rz,comm,val,eig⟩ := away χ ok w hw i
    funext x
    rw [formula, test _ _ _ _ _ rz comm eig, val]
    simp [mul_assoc]
  have ok : FiniteTwist (1 : Q →* ℂˣ) :=
    ⟨IsLocallyConstant.of_constant _ (fun _ _ => rfl),1,by decide,by simp⟩
  have span : f ∈ Submodule.span ℂ (Set.range (fun a : K => fun x : E => f (x*a.val))) :=
    Submodule.subset_span ⟨1,by simp⟩
  have per : PeriodsFrom β f f := ⟨fun _ _ h => h, fun _ _ _ _ _ _ h => h⟩
  have hs : SpectralInput fr v Iv (s 1) reg T (ι ∘ f) (S 1) := by
    have hs := spectral 1 ok f span
    simp only [MonoidHom.one_apply, Units.val_one, one_mul] at hs
    exact hs ne lc fixed per
  have far : ∀ w, w ∉ S 1 → ∀ i, T w i (ι ∘ f) = reg i (s 1 (fr w)) • (ι ∘ f) := by
    intro w hw i
    funext x
    rw [formula, (away 1 ok w hw i).2.2.2]
    simp
  obtain ⟨ur,atv⟩ := hs.recover (nz f ne) far
  refine ⟨fixed,ur,?_⟩
  intro i x
  apply ι.injective
  rw [← formula,atv]
  simp
#print axioms fullLevel
end V1Assembly.TraceRoute
