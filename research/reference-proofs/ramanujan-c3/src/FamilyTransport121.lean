import LabelTransport121
namespace ResearchSupport.Defs.Ramanujan.C3
open Field ResearchSupport.Defs.Ramanujan.Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s z : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {P Q : LocalWD p.frame (localDual B p)}

def CoherentTransport (p : PlaceLift v) (Z : Set (GlobalLabel F ℓ ι B)) : Prop :=
  ∃ c : Z → Z → B.G,
    (∀ i, c i i = 1) ∧
    (∀ i j k, c j k * c i j = c i k) ∧
    (∀ i j, c j i = (c i j)⁻¹) ∧
    ∀ i j, LabelTransport p i.val j.val (c i j)

lemma link_conj {A : Type} [Group A] {a b x y r : A} (ha : a*x*a⁻¹=r) (hb : b*y*b⁻¹=r) :
    (b⁻¹*a)*x*(b⁻¹*a)⁻¹=y := by
  calc
    _ = b⁻¹ * (a*x*a⁻¹) * b := by group
    _ = y := by rw [ha,← hb]; group

theorem common_target [Module.Finite ℂ V] (Z : Set (GlobalLabel F ℓ ι B))
    (t : TameSystem p ℓ) (r : p.weil → B.G) (N : Module.End ℂ V)
    (h : ∀ i : Z, ∃ (X : LocalWD p.frame (localDual B p)) (g : B.G),
      WDRestriction i.val p t X ∧ g.val ∈ B.J ∧
      (∀ w, g * (show B.G from X.r w) * g⁻¹ = r w) ∧ conjMap g.val X.N = N) :
    CoherentTransport p Z := by
  choose X g hx hg hr hn using h
  refine ⟨fun i j => (g j)⁻¹ * g i,fun i => inv_mul_cancel _,?_,?_,?_⟩
  · intro i j k
    group
  · intro i j
    rw [mul_inv_rev,inv_inv]
  intro i j
  apply transport_of_one_match (hx i) (hx j)
  · exact B.J.mul_mem (B.J.inv_mem (hg j)) (hg i)
  · intro w
    exact link_conj (hr i w) (hr j w)
  · change conjMap ((g j).val⁻¹ * (g i).val) (X i).N = (X j).N
    rw [← Integration.conj_mul,hn i,← hn j,conjugate_cancel]

#print axioms common_target
