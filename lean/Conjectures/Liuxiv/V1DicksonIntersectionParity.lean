import Mathlib
import Conjectures.Liuxiv.V1DicksonIntersectionParity.Graphs
import Conjectures.Liuxiv.V1DicksonIntersectionParity.Reflect

open DickInt Module

theorem Conjectures.Liuxiv.V1DicksonIntersectionParity : (∀ (K V : Type) [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V),
  (∀ x, (∀ y, Q (x + y) - Q x - Q y = 0) → x = 0) →
  let G := V ≃ₗ[K] V
  let iso := fun g : G => ∀ x, Q (g x) = Q x
  let d := fun g : G => Module.finrank K
    (LinearMap.range (g.toLinearMap - LinearMap.id)) % 2
  (∀ g h, iso g → iso h → d (g * h) = (d g + d h) % 2) ∧
  (0 < Module.finrank K V ↔ ∃ s, iso s ∧ s * s = (1 : G) ∧ d s = 1) ∧
  ∀ L : Submodule K V, (∀ x ∈ L, Q x = 0) →
    2 * Module.finrank K L = Module.finrank K V →
    ∀ g, iso g → d g =
      (Module.finrank K L - Module.finrank K (L ⊓ L.map g.toLinearMap : Submodule K V)) % 2) := by
  intro K V _ _ _ _ _ Q hn G iso d
  have hnd := nd Q hn
  have hm : finrank K (V × V) = 2 * finrank K V := by rw [Module.finrank_prod, two_mul]
  have h1 := graphLag Q (1 : V ≃ₗ[K] V) (fun _ => rfl)
  have h0 (g : V ≃ₗ[K] V) :
      finrank K (gr (1 : V ≃ₗ[K] V) ⊓ gr g : Submodule K (V × V)) +
      finrank K (LinearMap.range (g.toLinearMap - LinearMap.id)) = finrank K V := by
    have hh := graphInf (1 : V ≃ₗ[K] V) g
    have ee : gr ((1 : V ≃ₗ[K] V) * g) = gr g := by ext z; rfl
    rw [ee] at hh
    exact hh
  refine ⟨?_, reflExist Q hn, ?_⟩
  · intro g h hg hh
    have hgh : iso (g*h) := fun x => (hg (h x)).trans (hh x)
    have he := triple hnd hm h1 (graphLag Q g hg) (graphLag Q (g*h) hgh)
    have ea := h0 g
    have eb := h0 (g*h)
    have ec := graphInf g h
    unfold d
    omega
  · intro L hl hd g hg
    have he := triple hnd hm h1 (graphLag Q g hg) (prodLag Q L hl hd)
    have hi : L.map (1 : V ≃ₗ[K] V).toLinearMap = L := by
      change L.map LinearMap.id = L
      rw [Submodule.map_id]
    rw [graphProd, graphProd, hi, inf_idem] at he
    have ea := h0 g
    have eb := Submodule.finrank_mono
      (show (L ⊓ L.map g.toLinearMap : Submodule K V) ≤ L from inf_le_left)
    unfold d
    omega

