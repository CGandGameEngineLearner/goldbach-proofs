import PinnedPeriodAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} {d : DualDegreeData k D η}
  {C : PinnedAction D}
  {v : Place F} {p : PlaceLift v} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {t : TameSystem p ℓ}
  {Q : LocalWD p.frame (localDual B p)}

def InertiaComparison (d : DualDegreeData k D η) (C : PinnedAction D)
    (p : PlaceLift v) (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
    (Q : LocalWD p.frame (localDual B p)) : Prop :=
  ∃ (P : LocalWD p.frame (localDual B p)) (g : B.G),
    WDRestriction s p t P ∧ g.val ∈ B.J ∧
    (∀ w, g * (show B.G from P.r w) * g⁻¹ =
      d.shiftedWeil p C (Reynolds.based_orbit D).generates Q.r w) ∧
    conjMap g.val P.N = Q.N ∧
    (∀ a : p.frame.degree.ker, g * s.inertiaRep p a * g⁻¹ = Q.r a.val ↔
      tameValue t ι a = 0 ∨ Q.N = 0) ∧
    ((∃ a, tameValue t ι a ≠ 0) → (Finite (s.inertiaRep p).range ↔ Q.N = 0))

theorem compare_inertia (h : FullDegreeAgreement d C p s t Q) :
    InertiaComparison d C p s t Q := by
  obtain ⟨P,⟨hp,⟨g,hg,hw,hn⟩,_⟩,_⟩ := h
  have hz : P.N = 0 ↔ Q.N = 0 := by
    rw [← hn,← map_zero (conjMap g.val), (conjugate_injective g.val).eq_iff,map_zero]
  refine ⟨P,g,hp,hg,hw,hn,?_,fun ht => (finite_inertia_monodromy s p t P hp ht).trans hz⟩
  intro a
  have hu : d.shift p a.val = 1 := by
    apply Subtype.ext
    have ha : p.frame.degree a.val = 1 := a.property
    simp [DualDegreeData.shift,DualDegreeData.weilValue,ha]
  have e := hw a.val
  change g * (show B.G from P.r a.val) * g⁻¹ = d.shift p a.val * (show B.G from Q.r a.val) at e
  rw [hu,one_mul] at e
  refine Iff.trans (show (g * s.inertiaRep p a * g⁻¹ = Q.r a.val) ↔ g * s.inertiaRep p a * g⁻¹ = g * (show B.G from P.r a.val) * g⁻¹ from (congrArg (fun x => g * s.inertiaRep p a * g⁻¹ = x) e.symm).to_iff) ?_
  rw [mul_right_cancel_iff,mul_left_cancel_iff,← hz]
  constructor
  · intro he
    by_cases ha : tameValue t ι a = 0
    · exact Or.inl ha
    exact Or.inr (inertia_detects_monodromy s p t P hp a ha he)
  · rintro (ha|ha)
    · exact inertia_read_zero_time s p t P hp a ha
    exact DFunLike.congr_fun (inertia_read_zero_monodromy s p t P hp ha) a

#print axioms compare_inertia
