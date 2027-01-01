import SplitTangent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
open Module Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {F : Type} [Field F] {m n r : ℕ} (B : MatrixFrame F m)
  {G : QuasiSplitModel F n}

def derivedAction : inside B.G B.J →* End ℂ (derivedLie B.J) where
  toFun a := (inducedAdjoint (derivedLie B.J) B.G
    (fun u hu => derivedConjugation B.J u (B.normal u hu)) a.val).toLinearEquiv.toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change conjMap 1 x.val = x.val
    simp [conj_apply]
  map_mul' a b := LinearMap.ext fun x => (adjMultiplication (derivedLie B.J) B.G (fun u hu => derivedConjugation B.J u (B.normal u hu)) a.val b.val x).symm

theorem conjugation_read (X : End ℂ (Fin m → ℂ)) (l : Dual ℂ (End ℂ (Fin m → ℂ))) :
    ∃ f : regularTuples B.G 1, ∀ a : B.G, f.val (fun _ => a) = l (conjMap a.val X) := by
  let b := finBasis ℂ (End ℂ (Fin m → ℂ))
  let p : TuplePolynomial (End ℂ (Fin m → ℂ)) 1 := ∑ i,
    MvPolynomial.X (0,true,b.coord i) *
    MvPolynomial.X (0,false,l.comp (LinearMap.mulLeft ℂ (b i * X)))
  refine ⟨⟨tupleFunction B.G p,⟨p,rfl⟩⟩,fun a => ?_⟩
  change tupleEval p (fun _ => a.val) = _
  simp only [p,tupleEval,map_sum,map_mul,MvPolynomial.eval_X,ite_true,Bool.false_eq_true,
    ite_false,LinearMap.comp_apply,LinearMap.mulLeft_apply,conj_apply]
  refine Eq.trans ?_ (congrArg (fun u => l (u * X * (a.val⁻¹).val)) (b.sum_repr a.val.val))
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rfl

theorem derived_rational : RationalSingle (derivedAction B) := by
  intro x l
  let L := derivedSpace B.J
  obtain ⟨M,e⟩ := exists_isCompl L
  let p := L.projectionOnto M e
  obtain ⟨f,hf⟩ := conjugation_read B x.val (l.comp p)
  refine ⟨f,fun a => (hf a.val).trans ?_⟩
  exact congrArg l (Submodule.projectionOnto_apply_left e (derivedAction B a x))
