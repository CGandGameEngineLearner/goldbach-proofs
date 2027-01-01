import UniformBlockPower
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)


theorem block_continuous :
    Continuous (fun g => ι.symm (blockCharacter s hl g)) := by
  let b := Module.finBasis ℂ U
  let f := ι.symm.toRingHom
  change Continuous (fun g => f (LinearMap.det (blockAction hl g)))
  simp_rw [← LinearMap.det_toMatrix b, RingHom.map_det]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  obtain ⟨l,he⟩ := (b.coord i).exists_extend
  apply (s.continuous (b j).val l).congr
  intro g
  apply congrArg ι.symm
  rw [LinearMap.toMatrix_apply]
  exact LinearMap.congr_fun he (blockAction hl g (b j))

open Polynomial in
theorem finite_of_power {T : Type} (δ : T → ℂ) (S : Set T) (d : ℕ) (hd : 0 < d)
    (hf : Set.Finite ((fun x => (δ x)^d) '' S)) : Set.Finite (δ '' S) := by
  apply (hf.biUnion (fun a _ => finite_setOfPred_isRoot (X_pow_sub_C_ne_zero hd a))).subset
  rintro _ ⟨x,hx,rfl⟩
  exact Set.mem_biUnion ⟨x,hx,rfl⟩ (by simp [Polynomial.IsRoot.def])
