import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Joint
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Specialize

open Filter

theorem HFD.glue {C : Subring ℂ} (J : Type) [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (k : J → Type) [∀ i, Field (k i)] (σ : ∀ i, C →+* k i)
    (inj : ∀ a : C, a ≠ 0 → ∀ᶠ i in atTop, σ i a ≠ 0)
    (ι : Type) [Countable ι] (x : ι → ∀ i, k i) :
    ∃ (T : Subring (∀ i, k i)) (π : T →+* ℂ), (∀ u, x u ∈ T) ∧
      (∀ a : C, ∃ h : (fun i => σ i a) ∈ T, π ⟨_,h⟩ = a.val) ∧
      ∀ a b : T, (∀ᶠ i in atTop, a.val i = b.val i) → π a = π b := by
  obtain ⟨K, hK, q, he, hi⟩ := HFD.joint J k σ inj
  obtain ⟨S, ψ, hx, hc⟩ := HFD.specialize (q.comp (Pi.ringHom σ)) hi ι (fun u => q (x u))
  let T := S.comap q
  let p : T →+* S := (q.comp T.subtype).codRestrict S (fun t => t.property)
  refine ⟨T, ψ.comp p, fun u => hx u, ?_, ?_⟩
  · intro a
    obtain ⟨ha, eq⟩ := hc a
    exact ⟨ha, eq⟩
  · intro a b h
    exact congrArg ψ (show p a = p b from Subtype.ext (he a.val b.val h))
