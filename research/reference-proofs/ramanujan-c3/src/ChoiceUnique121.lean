import CoherentAgreement121
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D)
  {v : Place F} (p : PlaceLift v) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


lemma common_source_cancel {A : Type} [Group A] {a b x y z d : A}
    (h : a*x*a⁻¹=d*y) (k : b*x*b⁻¹=d*z) (hc : d*(b*a⁻¹)=(b*a⁻¹)*d) :
    (b*a⁻¹)*y*(b*a⁻¹)⁻¹=z := by
  apply mul_left_cancel (a := d)
  rw [← mul_assoc,← mul_assoc,hc,mul_assoc (b*a⁻¹) d,← h,← k]
  group

theorem degree_agreement_unique (R : LocalWD p.frame (localDual B p))
    (h : FullDegreeAgreement d C p s t Q)
    (k' : FullDegreeAgreement d C p s t R) : Matches Q R := by
  obtain ⟨X,⟨hx,⟨a,ha,ea,na⟩,_⟩,_⟩ := h
  obtain ⟨Y,⟨hy,⟨b,hb,eb,nb⟩,_⟩,_⟩ := k'
  obtain ⟨eN,er⟩ := restrictionUnique s p t (KummerInertiaNonzero F v p ℓ t ι) X Y hx hy
  let g : B.G := b * a⁻¹
  have hg : g.val ∈ B.J := B.J.mul_mem hb (B.J.inv_mem ha)
  refine ⟨g,hg,?_,?_⟩
  · intro w
    have e := ea w
    rw [er] at e
    have cm : d.shift p w * g = g * d.shift p w :=
      Subtype.ext (d.shift_central (Reynolds.based_orbit D).generates p w g.val hg).eq
    exact common_source_cancel (y := (Q.r w : B.G)) (z := (R.r w : B.G)) e (eb w) cm
  · change conjMap (b.val * a.val⁻¹) Q.N = R.N
    rw [← Integration.conj_mul,← na,conjugate_cancel,eN,nb]

#print axioms degree_agreement_unique
