-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.LimitFields

noncomputable section
namespace RankTwoForms.Arithmetic.Legs.Residue
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable {Λ : Legs} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {P : SubField L}
  {𝒱 : Ultrafilter (ℕ × PrimePlace L)} (R : Λ.Residue Q P 𝒱) {ι : Type} [Finite ι]

instance : IsRich R.near.lin := R.near_isRich.isRich_lin

theorem near_red {X : (FieldUltrapower Λ.𝒰 L).Sub ι} (x : Λ.rational Q P X) : R.near (R.red X) := R.near_iff.2 (subset_closure ⟨X, x, rfl⟩)

theorem far_toFar (X : (Λ.base Q P).lin.Sub ι) : R.far (Λ.toFar Q P X) = R.red ((Λ.base Q P).incl X) :=
  (R.far_eq _).trans (congrArg (R.red ·) (SubField.incl_inclusion ..))

def toNear : SitedFieldEmbedding (Λ.base Q P).lin R.near.lin :=
  (R.far.comp (Λ.toFar Q P)).codRestrict _ fun _ _ X => by rw [SitedFieldEmbedding.comp_apply, far_toFar]; exact R.near_red ((Λ.base Q P).incl_mem X).1

theorem incl_toNear : R.near.incl.comp R.toNear = R.far.comp (Λ.toFar Q P) := SitedFieldEmbedding.ext fun _ _ _ => SitedFieldEmbedding.incl_codRestrict ..

variable [HasCopies L] [IsRich (Λ.base Q P).lin] {S : Surf (Λ.base Q P).lin} {T : Surf (Λ.far L).lin} (c : S.IsChange T (Λ.toFar Q P))

abbrev ground : Algebraicity₂.Residue (K := ⟨_, S⟩) (F := ⟨_, T⟩) ⟨_, c⟩ where
  N := ⟨_, S.map R.toNear⟩
  Ω := ⟨_, T.map R.far⟩
  base := ⟨_, S.isChange R.toNear⟩
  near := ⟨_, (S.isChange R.toNear).cancel (c.trans (T.isChange R.far)) R.incl_toNear⟩
  far := ⟨_, T.isChange R.far⟩
  comm := Ground.Hom.ext R.incl_toNear

end RankTwoForms.Arithmetic.Legs.Residue
