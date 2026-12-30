import InfinitePlaces124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)




theorem det_anchor (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w) (h : UnramifiedImageInput)
    (a : PlaceLift u) (ha : ‖LinearMap.det (labelAction s (a.toGlobal a.frame.frob))‖ = 1) :
    ‖LinearMap.det (labelAction s (p.toGlobal p.frame.frob))‖ = 1 := by
  let : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  have ht : StableAt (labelAction s) ⊤ := fun _ _ _ => Submodule.mem_top
  have e (g : absoluteGaloisGroup F) : blockCharacter s ht g = LinearMap.det (labelAction s g) :=
    LinearMap.det_conj (labelAction s g) Submodule.topEquiv.symm
  rw [← e]
  apply character_places k (blockCharacter s ht) _ p a (by rw [e];exact ha)
  obtain ⟨d,hd,he⟩ := uniform_block_power s ht k Y
  apply finite_of_power _ _ d hd
  apply h F k ℓ s.different ι ((blockCharacter s ht)^d)
  · simp only [MonoidHom.pow_apply,map_pow]
    exact (block_continuous s ht).pow d
  · exact fun w => ⟨Y w,he w⟩


theorem good_anchor (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w)
    (hd : ∃ a, ‖LinearMap.det (labelAction s ((Y a).toGlobal (Y a).frame.frob))‖ = 1)
    (hb : ∀ w, ¬ UnitRoots (labelAction s ((Y w).toGlobal (Y w).frame.frob)) → CoverWeight s (Y w)) :
    ∃ w, UnitRoots (labelAction s ((Y w).toGlobal (Y w).frame.frob)) := by
  obtain ⟨a,ha⟩ := hd
  let _ : Infinite (Place F) := infinite_places a k Y
  obtain ⟨w,hw⟩ := Set.infinite_univ.exists_notMem_finset s.ramification.toFinset
  have hu : UnramifiedAt s.σ w := by
    by_contra hn
    exact hw.2 (s.ramification.mem_toFinset.mpr hn)
  refine ⟨w,?_⟩
  by_contra he
  exact he (anchor_weight s (Y w) hu (hb w he)
    (det_anchor s (Y w) k Y Conjectures.GeneralizedRamanujan.UnramifiedGeometricImage (Y a) ha))

#print axioms good_anchor
