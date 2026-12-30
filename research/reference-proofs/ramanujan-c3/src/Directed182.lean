import Finite182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {R L E : Type} [CommRing R] [IsDomain R] [Field L] [Field E]
  [Algebra R L] [IsFractionRing R L] [Algebra L E] [Algebra R E] [IsScalarTower R L E]
  {F G : IntermediateField L E}

variable (p : ℕ) [Fact p.Prime] [CharP R p] [Algebra.IsAlgebraic L E]

variable (H : ∀ F : IntermediateField L E, [FiniteDimensional L F] → FiniteRing R F)
variable {K B : Type} [NormedField K] [IsAlgClosed K] [Field B] [IsAlgClosed B]
  [Algebra (ZMod p) B] [Algebra.IsAlgebraic (ZMod p) B]
  (c : B →+* E) (j : B →+* K) (r : LocalModel.Interval K)

def initial := modelOf p H ⊥
def ground := (initial p H).extended (coord (initial p H).k)

def parameterOf (F : IntermediateField L E) [FiniteDimensional L F] :
    (modelOf p H F).Parameter (ground p H) :=
  let A := extensionOf p H (show (⊥ : IntermediateField L E) ≤ F from bot_le)
  ⟨_,A.positive,A.commute _⟩

def allLayers : AbsoluteFamily c j where
  I := {F : IntermediateField L E // FiniteDimensional L F}
  base := ⟨⊥,inferInstance⟩
  level i := by
    let _ := i.property
    exact LocalModel.frame c j r (parameterOf p H i.val)
  common := by
    intro i k
    let _ := i.property
    let _ := k.property
    refine ⟨⟨i.val ⊔ k.val,inferInstance⟩,?_,?_⟩
    · exact ⟨LocalModel.above c j r _ _ (extensionOf p H le_sup_left)⟩
    exact ⟨LocalModel.above c j r _ _ (extensionOf p H le_sup_right)⟩
#print axioms allLayers
