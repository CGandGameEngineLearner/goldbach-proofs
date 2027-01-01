import TensorPure
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)




theorem det_everywhere (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w) (h : UnramifiedImageInput)
    (a : PlaceLift u) (ha : UnitRoots (labelAction s (a.toGlobal a.frame.frob))) :
    ‖LinearMap.det (labelAction s (p.toGlobal p.frame.frob))‖ = 1 := by
  let : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  have ht : StableAt (labelAction s) ⊤ := fun _ _ _ => Submodule.mem_top
  have e (g : absoluteGaloisGroup F) : blockCharacter s ht g = LinearMap.det (labelAction s g) :=
    LinearMap.det_conj (labelAction s g) Submodule.topEquiv.symm
  rw [← e]
  apply character_places k (blockCharacter s ht) _ p a (by rw [e];exact unit_det ha)
  obtain ⟨d,hd,he⟩ := uniform_block_power s ht k Y
  apply finite_of_power _ _ d hd
  apply h F k ℓ s.different ι ((blockCharacter s ht)^d)
  · simp only [MonoidHom.pow_apply,map_pow]
    exact (block_continuous s ht).pow d
  · exact fun w => ⟨Y w,he w⟩

theorem tensor_restriction (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] {G : QuasiSplitModel F n} (D : BasedDual G B r)
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w) (h : UnramifiedImageInput)
    (a : PlaceLift u) (ha : UnitRoots (labelAction s (a.toGlobal a.frame.frob)))
    (hw : WDRestriction s p t P) (hb : TensorBoundary P) : PureZero P := by
  apply tensor_pure P (based_completion D _ P) hb
  have hd := det_everywhere s p k Y h a ha
  obtain ⟨_,u',hn,_,he⟩ := hw.1
  change ‖LinearMap.det (s.σ (p.toGlobal p.geometricFrob)).val.val‖ = 1 at hd
  rw [he,map_mul,norm_mul,unit_det (unipotent_roots hn),mul_one] at hd
  exact hd
