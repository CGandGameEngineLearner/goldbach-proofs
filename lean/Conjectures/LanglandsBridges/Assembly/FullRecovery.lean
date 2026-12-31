import Mathlib
import Conjectures.LanglandsBridges.V23Part2RecoverRamificationAndSphericalAction
namespace V1Assembly
open Conjectures.LanglandsBridges
variable {Γ B k P I V : Type} [Group Γ] [TopologicalSpace Γ] [Group B] [TopologicalSpace B]
    [Field k] [TopologicalSpace k] [T2Space k] [AddCommGroup V] [Module k V]

def HasSpectrum (fr : P → Γ) (v : P) (Iv : Subgroup Γ) (s : Γ →* B)
    (reg : I → B → k) (T : P → I → Module.End k V) (f : V) (S : Finset P) : Prop :=
  ∃ (K : Subgroup B) (ss : B → B) (n : ℕ) (R : B →* Matrix (Fin n) (Fin n) k),
      let eq := fun x y : B => ∃ h ∈ K, ss x = h * ss y * h⁻¹
      let sem := fun t : Γ →* B =>
        let stable := fun C : Submodule k (Fin n → k) =>
          ∀ g : Γ, ∀ x ∈ C, (R (t g)).mulVec x ∈ C
        ∀ C, stable C → ∃ D, stable D ∧ IsCompl C D
      let compat := fun t : Γ →* B =>
        Continuous t ∧ sem t ∧ ∀ g, s g * (t g)⁻¹ ∈ K
      (∀ S : Finset P, Dense {x : Γ | ∃ w, w ∉ S ∧
        ∃ g : Γ, x = g * fr w * g⁻¹}) ∧
      K.Normal ∧ Continuous s ∧ sem s ∧ Function.Injective R ∧
      (∀ i, Continuous (reg i)) ∧
      (∀ x y, x * y⁻¹ ∈ K → (eq x y ↔ ∀ i, reg i x = reg i y)) ∧
      (∀ g x, ss (g*x*g⁻¹) = g * ss x * g⁻¹) ∧
      (∀ x y, eq x y → (R x).trace = (R y).trace) ∧
      (∀ t, compat t → (∀ g, (R (s g)).trace = (R (t g)).trace) →
        ∃ A : Matrix (Fin n) (Fin n) k, IsUnit A ∧
          ∀ g, R (s g) * A = A * R (t g)) ∧

      ∃ (J : Type) (A : Finset J) (t : J → Γ →* B) (π : J → Module.End k V),
        (∑ j ∈ A, π j f) = f ∧ (∀ j ∈ A, compat (t j)) ∧
        (∀ j ∈ A, π j f ≠ 0 → ∀ w, w = v ∨ w ∉ S →
          Iv ≤ (t j).ker ∧ ∀ i,
            π j (T w i f) = T w i (π j f) ∧
            T w i (π j f) = reg i (t j (fr w)) • π j f)

theorem HasSpectrum.recover {fr : P → Γ} {v : P} {Iv : Subgroup Γ} {s : Γ →* B}
    {reg : I → B → k} {T : P → I → Module.End k V} {f : V} {S : Finset P}
    (D : HasSpectrum fr v Iv s reg T f S) (ne : f ≠ 0)
    (far : ∀ w, w ∉ S → ∀ i, T w i f = reg i (s (fr w)) • f) :
    Iv ≤ s.ker ∧ ∀ i, T v i f = reg i (s (fr v)) • f := by
  obtain ⟨K,ss,n,R,dense,norm,cs,sem,inj,cr,sep,conj,tr,bn,J,A,t,π,sum,comp,acts⟩ := D
  obtain ⟨ur,h,_⟩ := (V23Part2RecoverRamificationAndSphericalAction Γ B k P I
    K fr v Iv s ss reg n R dense norm cs sem inj cr sep conj tr bn).2
      V J A t π T f S ne sum comp far acts
  exact ⟨ur,h⟩
#print axioms HasSpectrum.recover
end V1Assembly
