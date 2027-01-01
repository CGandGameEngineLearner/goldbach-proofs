import BlockCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {G : QuasiSplitModel F n} {D : BasedDual G B r} {C : PinnedAction D}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : G.group.adelic →* End ℂ V}
    (s : GlobalLabel F ℓ ι B)
    (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

def FiniteGeomDet : Prop :=
  ∀ (L : Submodule ℂ (Fin m → ℂ)) (hl : SimpleBlock (labelAction s) L),
    Set.Finite (blockCharacter s hl.1 '' {g | FixesConstants g})

def OpenRadius : Prop :=
  ∀ (L : Submodule ℂ (Fin m → ℂ)) (hl : SimpleBlock (labelAction s) L),
    {w | ¬ SameRadius (blockAction hl.1 (frobFamily Y w))}.Finite

def MonodromyRadius : Prop :=
  ∀ w ∈ ExceptionalPlaces s Y, ∀ (t : TameSystem (Y w).place ℓ) R,
    WDRestriction s (Y w).place t R →
      ∃ n : ℕ, 2 ≤ n ∧ R.N ^ n = 0 ∧
        ∀ L : Submodule ℂ (Fin m → ℂ), SimpleBlock (labelAction s) L →
          ∃ f : BlockLift R n L, SameRadius (f.linear ((Y w).place.frame.frob,1))

include k in
theorem exceptional_finite (hf : FiniteGeomDet s)
    (a : Ramanujan.Place F) (ha : UnitRoots (labelAction s (frobFamily Y a)))
    (hr : OpenRadius s Y) : (ExceptionalPlaces s Y).Finite := by
  apply finite_exceptions _ _ s.semisimple
  intro L hl
  apply (hr L hl).subset
  intro w hw he
  apply hw
  exact radius_unit (A := blockAction hl.1 (frobFamily Y w)) he
    (character_places k (blockCharacter s hl.1) (hf L hl) (Y w).place (Y a).place
      (unit_det (restrict_roots ha L (hl.1 _))))

include k in
theorem radius_restriction_pure (hf : FiniteGeomDet s)
    (a : Ramanujan.Place F) (ha : UnitRoots (labelAction s (frobFamily Y a)))
    (hr : MonodromyRadius s Y) (w : Ramanujan.Place F) (t : TameSystem (Y w).place ℓ)
    (R : LocalWD (Y w).place.frame (localDual B (Y w).place))
    (h : WDRestriction s (Y w).place t R) : PureZero R := by
  by_cases he : UnitRoots (labelAction s (frobFamily Y w))
  · exact (good_restriction s _ t R h he).2
  obtain ⟨n,hn,hz,hf'⟩ := hr w he t R h
  refine (based_linear_iff D _ R).mpr (global_lift R n hn hz
    (lift_all R n (labelAction s) s.semisimple ?_ ⊤ (fun _ _ _ => Submodule.mem_top)))
  intro L hl
  obtain ⟨f,hu⟩ := hf' L hl
  have hunit := lift_radius_unit s _ t R hl.1 k h f (hf L hl) (Y a).place ha hu
  refine ⟨f,?_⟩
  intro x hx hne z he'
  exact hunit ⟨x,hx⟩ (fun e => hne (congrArg Subtype.val e)) z (Subtype.ext he')
