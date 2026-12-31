import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Chunks
open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4
def sign (S T : Finset ℕ) (j : ℕ) : ℤ :=
  (if j ∈ S then 1 else 0) - (if j ∈ T then 1 else 0)

structure Hyp (S T : Finset ℕ) : Prop where
  hs : S ⊆ A
  ht : T ⊆ A
  hd : same S T
  hc : ∀ h ∈ range k, C S h = C T h

def tracked (d : ℕ) (ks : List ℕ) : Prop :=
  ∀ S T : Finset ℕ, Hyp S T → ∀ j ∈ U S T, ∀ i < 3, d ∣ cell j i → j ∈ ks

end JD4
end
