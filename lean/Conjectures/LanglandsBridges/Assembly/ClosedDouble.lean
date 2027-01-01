import Mathlib
namespace V1Assembly.TraceRoute

theorem closedDouble {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (hp : IsClosed (P : Set G))
    (Δ : Subgroup (↥P)) (hd : IsClosed (Δ : Set (↥P)))
    {n : ℕ} (h : ↥P →* Multiplicative (Fin n → ℤ))
    (lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j)) (a : ↥P) (ha : a ∈ Δ) :
    let Q := (Δ ⊓ h.ker).map P.subtype
    IsClosed {x | ∃ q ∈ Q, ∃ q' ∈ Q, x = q * a.val * q'} := by
  intro Q
  have hc : IsClosed {p : ↥P | h p = h a} := by
    have eq : {p : ↥P | h p = h a} = ⋂ j, {p | (h p).toAdd j = (h a).toAdd j} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun e j => by rw [e],fun e => Multiplicative.toAdd.injective (funext e)⟩
    rw [eq]
    exact isClosed_iInter fun j => (lc j).isClosed_fiber _
  have eq : {x | ∃ q ∈ Q, ∃ q' ∈ Q, x = q * a.val * q'} =
      Subtype.val '' ((Δ : Set (↥P)) ∩ {p | h p = h a}) := by
    ext x
    constructor
    · rintro ⟨_,⟨q,⟨hq,hq'⟩,rfl⟩,_,⟨r,⟨hr,hr'⟩,rfl⟩,rfl⟩
      refine ⟨q*a*r,⟨Δ.mul_mem (Δ.mul_mem hq ha) hr,?_⟩,rfl⟩
      change h (q*a*r) = h a
      rw [map_mul,map_mul,MonoidHom.mem_ker.mp hq',MonoidHom.mem_ker.mp hr',one_mul,mul_one]
    · rintro ⟨p,⟨hp',he⟩,rfl⟩
      refine ⟨(p*a⁻¹).val,⟨p*a⁻¹,⟨Δ.mul_mem hp' (Δ.inv_mem ha),?_⟩,rfl⟩,1,Q.one_mem,?_⟩
      · change h p = h a at he
        exact MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel])
      · simp
  rw [eq]
  exact hp.isClosedEmbedding_subtypeVal.isClosedMap _ (hd.inter hc)

#print axioms closedDouble
end V1Assembly.TraceRoute
