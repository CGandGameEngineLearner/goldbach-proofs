import V1Graph130
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

variable (P : LocalWD p.frame (localDual B p))
  (c : (End ℂ V)ˣ)

theorem matching_transport (hz : ∀ g ∈ B.J, Commute c g)
    (hm : Matches P Q)
    (ht : TwistedMatch s p t c (fun w => (Q.r w).val) Q.N) :
    TwistedMatch s p t c (fun w => (P.r w).val) P.N := by
  obtain ⟨g,hg,hr,hn⟩ := hm
  obtain ⟨u,hu,hf,n,h2,hN,ha⟩ := ht
  have hw (w) : (Q.r w).val = g.val * (P.r w).val * g.val⁻¹ :=
    congrArg Subtype.val (hr w).symm
  refine ⟨u*(show B.G from g),B.J.mul_mem hu hg,?_,n,h2,?_,?_⟩
  · have e : (c * (Q.r p.geometricFrob).val).val =
        conjMap g.val (c * (P.r p.geometricFrob).val).val := by
      rw [hw,← mul_assoc,← mul_assoc,(hz _ hg).eq,mul_assoc g.val c]
      rfl
    rw [e,Integration.conj_mul] at hf
    exact hf
  · apply conjugate_injective g.val
    rw [conjugate_power,hn,hN,map_zero]
  · intro a
    have e : (Q.r a.val).val.val = conjMap g.val (P.r a.val).val.val := congrArg Units.val (hw _)
    rw [ha,e,← hn,← conjugate_truncated,← conjugate_product,Integration.conj_mul]
    rfl

#print axioms matching_transport
