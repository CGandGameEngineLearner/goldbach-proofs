import Conjectures.LanglandsBridges.Assembly.Central.Twisted

open LiuSynthesis LiuAssembly

namespace LiuCentral
noncomputable section
variable {G : Type} [Group G] (H L : Subgroup G)

/-- A finite list of double cosets and a reduction procedure. Redundancy is allowed. -/
structure Chart where
  S : Finset G
  left : G → H
  index : G → S
  right : G → L
  decompose : ∀ g, g = (left g).val * (index g).val * (right g).val

variable {H L} (D : Chart H L) (χ : H →* ℂˣ)

def Compatible (c : D.S → ℂ) : Prop :=
  ∀ (s t : D.S) (h : H) (k : L), s.val = h.val * t.val * k.val →
    c s = (χ h).val * c t

def extend (c : D.S → ℂ) (g : G) : ℂ := (χ (D.left g)).val * c (D.index g)

lemma evaluate {c : D.S → ℂ} (hc : Compatible D χ c) (h : H) (s : D.S) (k : L) :
    extend D χ c (h.val * s.val * k.val) = (χ h).val * c s := by
  let g := h.val * s.val * k.val
  have he : (D.index g).val =
      ((D.left g)⁻¹ * h).val * s.val * (k * (D.right g)⁻¹).val := by
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    calc
      _ = (D.left g).val⁻¹ * g * (D.right g).val⁻¹ := by
        conv => rhs; arg 1; arg 2; rw [D.decompose g]
        group
      _ = _ := by unfold g; group
  change (χ (D.left g)).val * c (D.index g) = _
  rw [hc _ _ _ _ he, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem atLevel (ho : IsOpen (L : Set G)) (c : D.S → ℂ) (hc : Compatible D χ c) :
    ∃ f : Forms H χ, f.val = extend D χ c ∧ (∀ s : D.S, f.val s.val = c s) ∧
      ∀ k ∈ L, act H χ k f = f := by
  have hmul (h : H) (g : G) (k : L) :
      extend D χ c (h.val * g * k.val) = (χ h).val * extend D χ c g := by
    have he : h.val * g * k.val =
        (h * D.left g).val * (D.index g).val * (D.right g * k).val := by
      simp only [Subgroup.coe_mul]
      conv => lhs; arg 1; arg 2; rw [D.decompose g]
      group
    rw [he,evaluate D χ hc,map_mul,Units.val_mul,mul_assoc]
    rfl
  have hf : extend D χ c ∈ Forms H χ := by
    refine ⟨fun h g => ?_,L,ho,fun k hk g => ?_⟩
    · simpa using hmul h g 1
    · simpa using hmul 1 g ⟨k,hk⟩
  refine ⟨⟨_,hf⟩,rfl,fun s => ?_,fun k hk => Subtype.ext (funext fun g => ?_)⟩
  · simpa using evaluate D χ hc 1 s 1
  · simpa [eval_act] using hmul 1 g ⟨k,hk⟩

theorem determined {f g : Forms H χ}
    (hf : ∀ k ∈ L, act H χ k f = f) (hg : ∀ k ∈ L, act H χ k g = g)
    (he : ∀ s : D.S, f.val s.val = g.val s.val) : f = g := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨a,s,k,hx⟩ : ∃ (a : H) (s : D.S) (k : L), x = a.val*s.val*k.val :=
    ⟨_,_,_,D.decompose x⟩
  rw [hx,← eval_act, ← eval_act H χ _ g,hf k.val k.property,hg k.val k.property,
    f.property.1 a,g.property.1 a,he]

theorem chartExists (H L : Subgroup G)
    [WeaklyLocallyCompactSpace G] [CompactSpace (G ⧸ H)] (ho : IsOpen (L : Set G)) :
    Nonempty (Chart H L) := by
  obtain ⟨S,hs⟩ := repsFinite H L ho
  choose h s k e using hs
  exact ⟨⟨S,h,s,k,e⟩⟩

end
end LiuCentral
#print axioms LiuCentral.chartExists
#print axioms LiuCentral.atLevel
#print axioms LiuCentral.determined
