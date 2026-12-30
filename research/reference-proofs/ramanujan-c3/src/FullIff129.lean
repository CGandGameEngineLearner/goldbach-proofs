import CentralIff129
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η) (p : PlaceLift v)

variable (C : PinnedAction D) (Q : LocalWD p.frame (localDual B p))
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)

theorem full_iff_twisted :
    FullDegreeAgreement d C p s t Q ↔
      TwistedMatch s p t (d.element ^ (placeDegree k v : ℤ)) (fun w => (Q.r w).val) Q.N := by
  constructor
  · rintro ⟨_,⟨_,_,h⟩,_⟩
    exact h
  intro ht
  let z : B.G := ⟨d.element ^ (placeDegree k v : ℤ),B.sub (B.J.zpow_mem d.neutral_mem _)⟩
  have hc (a : B.G) : Commute z a :=
    Subtype.ext ((d.commutes C (Reynolds.based_orbit D).generates a).zpow_left _).eq
  have hm := (central_iff s p t Q z hc (B.J.zpow_mem d.neutral_mem _)).mpr ht
  obtain ⟨P,⟨hw,g,hg,hr,hn⟩,_⟩ := hm
  refine ⟨P,⟨hw,⟨g,hg,?_,hn⟩,ht⟩,fun R h => same_restriction s p t P R h.1 hw⟩
  intro w
  rw [hr]
  have e : z ^ (p.frame.degree w).toAdd = d.shift p w := by
    apply Subtype.ext
    change (d.element ^ (placeDegree k v : ℤ)) ^ (p.frame.degree w).toAdd =
      d.element ^ ((placeDegree k v : ℤ) * (p.frame.degree w).toAdd)
    rw [zpow_mul]
  rw [e]
  rfl

#print axioms full_iff_twisted
