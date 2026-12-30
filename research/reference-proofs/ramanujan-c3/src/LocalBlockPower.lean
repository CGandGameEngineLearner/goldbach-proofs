import TruncEigen
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)

theorem local_block_power (h : WDRestriction s p t P) :
    ∃ d : ℕ, 0 < d ∧ ∀ a : p.frame.degree.ker, blockCharacter s hl (p.toGlobal a.val) ^ d = 1 := by
  let H := inertiaImage P.r p.frame.degree.ker
  let _ : Finite H := P.inertiaFinite
  let d := Nat.card H
  refine ⟨d,Nat.card_pos,?_⟩
  intro a
  let b : H := ⟨P.r a.val, ⟨a,rfl⟩⟩
  have hb : P.r a.val ^ d = 1 := congrArg Subtype.val (show b ^ d = 1 from pow_card_eq_one')
  obtain ⟨j,hj,hz,he⟩ := h.2
  have e := he (a^d)
  rw [Subgroup.coe_pow,map_pow P.r,hb,Subgroup.coe_one,Units.val_one,one_mul] at e
  rw [← map_pow,← map_pow]
  apply trunc_det P.N (tameValue t ι (a^d)) j hj hz U (blockAction hl (p.toGlobal (a.val ^ d)))
  exact fun x => congrArg (fun A : End ℂ (Fin m → ℂ) => A x.val) e
