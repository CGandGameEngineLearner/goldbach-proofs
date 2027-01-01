import TameStable121
namespace ResearchSupport.Defs.Ramanujan.C3
open Field ResearchSupport.Defs.Ramanujan.Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s z : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {P Q : LocalWD p.frame (localDual B p)}

def LabelTransport (p : PlaceLift v) (s z : GlobalLabel F ℓ ι B) (g : B.G) : Prop :=
  g.val ∈ B.J ∧
  (∀ a, g * s.inertiaRep p a * g⁻¹ = z.inertiaRep p a) ∧
  ∀ (u : TameSystem p ℓ) (X Y : LocalWD p.frame (localDual B p)),
    WDRestriction s p u X → WDRestriction z p u Y →
    (∀ w, g * (show B.G from X.r w) * g⁻¹ = Y.r w) ∧ conjMap g.val X.N = Y.N

theorem transport_of_one_match [Module.Finite ℂ V]
    (hp : WDRestriction s p t P) (hq : WDRestriction z p t Q)
    (g : B.G) (hg : g.val ∈ B.J)
    (hr : ∀ w, g * (show B.G from P.r w) * g⁻¹ = Q.r w)
    (hN : conjMap g.val P.N = Q.N) : LabelTransport p s z g := by
  have hi := raw_inertia_of_match hp hq g hr hN
  refine ⟨hg,hi,?_⟩
  intro u X Y hx hy
  apply match_from_frob_inertia hx hy g hg _ hi
  have e : X.r p.geometricFrob = P.r p.geometricFrob :=
    Subtype.ext (Units.ext (frobeniusUnique hx.1 hp.1))
  have f : Y.r p.geometricFrob = Q.r p.geometricFrob :=
    Subtype.ext (Units.ext (frobeniusUnique hy.1 hq.1))
  rw [e,f]
  exact hr _

theorem transport_iff_match [Module.Finite ℂ V]
    (hp : WDRestriction s p t P) (hq : WDRestriction z p t Q) :
    (∃ g, LabelTransport p s z g) ↔ Matches P Q := by
  constructor
  · rintro ⟨g,hg,_,h⟩
    exact ⟨g,hg,h t P Q hp hq⟩
  rintro ⟨g,hg,hr,hN⟩
  exact ⟨g,transport_of_one_match hp hq g hg hr hN⟩

#print axioms transport_iff_match
