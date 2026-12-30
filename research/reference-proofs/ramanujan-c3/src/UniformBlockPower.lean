import LocalBlockPower
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)


theorem uniform_block_power (k : Type) [Field k] [Finite k] [Algebra k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w) [Algebra (RatFunc k) F] [FunctionField k F] :
    ∃ d : ℕ, 0 < d ∧ ∀ w, ∀ a : (Y w).frame.degree.ker,
      blockCharacter s hl ((Y w).toGlobal a.val) ^ d = 1 := by
  classical
  have hw (w : Ramanujan.Place F) : ∃ d : ℕ, 0 < d ∧ ∀ a : (Y w).frame.degree.ker,
      blockCharacter s hl ((Y w).toGlobal a.val) ^ d = 1 := by
    obtain ⟨t⟩ := Conjectures.GeneralizedRamanujan.TameKummerTower F k w (Y w) ℓ s.different
    obtain ⟨P,hP,_⟩ := local_monodromy (Y w) t s k
    exact local_block_power s _ t P hl hP
  choose d hd h using hw
  let S := s.ramification.toFinset
  refine ⟨S.prod d,Finset.prod_pos (fun w _ => hd w),?_⟩
  intro w a
  by_cases hu : UnramifiedAt s.σ w
  · have he : blockAction hl ((Y w).toGlobal a.val) = 1 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (s.σ ((Y w).toGlobal a.val)).val.val x.val = x.val
      rw [(Y w).unramifiedRestriction s.σ hu a]
      rfl
    change LinearMap.det (blockAction hl _) ^ _ = 1
    rw [he,map_one,one_pow]
  have hm : w ∈ S := s.ramification.mem_toFinset.mpr hu
  obtain ⟨e,he⟩ := Finset.dvd_prod_of_mem d hm
  exact (congrArg (fun j : ℕ => blockCharacter s hl ((Y w).toGlobal a.val) ^ j) he).trans
    (by simp only [pow_mul,h w a,one_pow])
