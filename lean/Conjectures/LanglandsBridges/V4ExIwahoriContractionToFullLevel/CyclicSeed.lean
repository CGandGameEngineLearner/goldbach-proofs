import Mathlib

namespace IW

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma seed (B K I : Subgroup G) (χ : B →* ℂˣ)
    (hIK : I ≤ K) (hχ : ∀ b : B, b.val ∈ K → χ b = 1) :
    ∃ e : G → ℂ, (∀ b : B, ∀ i : I, e (b.val * i.val) = (χ b : ℂ)) ∧
      (∀ x, e x ≠ 0 → ∃ b : B, ∃ i : I, x = b.val * i.val) ∧
      (∀ b : B, ∀ x, e (b.val * x) = (χ b : ℂ) * e x) ∧
      (∀ i : I, ∀ x, e (x * i.val) = e x) := by
  classical
  let P (x : G) := ∃ b : B, ∃ i : I, x = b.val * i.val
  let e (x : G) := if h : P x then (χ h.choose : ℂ) else 0
  have hs (x) (h : e x ≠ 0) : P x := by
    by_contra h'
    exact h (dif_neg h')
  have ep (b : B) (i : I) : e (b.val*i.val) = (χ b : ℂ) := by
    have hx : P (b.val*i.val) := ⟨b,i,rfl⟩
    obtain ⟨j,hj⟩ := hx.choose_spec
    have hk : (b⁻¹*hx.choose).val ∈ K := by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,
        show b.val⁻¹ * hx.choose.val = i.val * j.val⁻¹ by
          calc
            _ = b.val⁻¹ * (hx.choose.val * j.val) * j.val⁻¹ := by group
            _ = _ := by rw [← hj]; group]
      exact hIK (I.mul_mem i.property (I.inv_mem j.property))
    have he := hχ _ hk
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    unfold e
    rw [dif_pos hx,he]
  refine ⟨e,ep,hs,?_,?_⟩
  · intro b x
    by_cases hx : P x
    · obtain ⟨c,i,rfl⟩ := hx
      rw [← mul_assoc,← Subgroup.coe_mul,ep,ep,map_mul,Units.val_mul]
    · have hz : e (b.val*x) = 0 := by
        by_contra h
        obtain ⟨c,i,hi⟩ := hs _ h
        apply hx
        refine ⟨b⁻¹*c,i,?_⟩
        rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,← hi,inv_mul_cancel_left]
      rw [hz,show e x = 0 from dif_neg hx,mul_zero]
  · intro i x
    by_cases hx : P x
    · obtain ⟨c,j,rfl⟩ := hx
      rw [mul_assoc,← Subgroup.coe_mul,ep,ep]
    · rw [show e x = 0 from dif_neg hx]
      by_contra h
      obtain ⟨c,j,hj⟩ := hs _ h
      apply hx
      refine ⟨c,j*i⁻¹,?_⟩
      rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,← hj,mul_inv_cancel_right]

lemma shrink (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (f : G → ℂ) (L : Subgroup G) (hLo : IsOpen (L : Set G))
    (hf : ∀ j ∈ L, ∀ x, f (x*j) = f x) :
    ∃ J : Subgroup G, J ≤ K ∧ IsOpen (J : Set G) ∧
      ∀ j : J, ∀ k : K, f (j.val*k.val) = f k.val := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let H := L.subgroupOf K
  have ho : IsOpen (H : Set K) := hLo.preimage continuous_subtype_val
  have : Finite (K ⧸ H) := H.quotient_finite_of_isOpen ho
  have : H.FiniteIndex := H.finiteIndex_of_finite_quotient
  have h : IsOpen (H.normalCore : Set K) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.normalCore_isClosed (H.isClosed_of_isOpen ho))
  refine ⟨H.normalCore.map K.subtype,?_,hKo.isOpenMap_subtype_val _ h,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro ⟨_,x,hx,rfl⟩ k
    have h' : k.val⁻¹*x.val*k.val ∈ L := by
      have hmem : k⁻¹ * x * (k⁻¹)⁻¹ ∈ H := hx k⁻¹
      rw [inv_inv] at hmem
      exact hmem
    have he := hf _ h' k.val
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at he
    exact he

end IW
