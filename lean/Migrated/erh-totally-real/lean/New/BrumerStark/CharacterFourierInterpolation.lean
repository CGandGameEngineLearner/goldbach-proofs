import New.BrumerStark.IntegralFourierDescent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.RingTheory.IntegralDomain

/-!
# Integral interpolation on a character component

Silliman §8.5 and Dasgupta–Kakde §8.3 use the integral numerators of
the character idempotents. On a fixed prime-to-`p` component we sum
over the Sylow subgroup alone. This puts its order times every tuple
in the character image ring, even after discarding trivial-zero
characters. The same construction interpolates normalized expansions
and prescribes integral boundary data with the loss in DK 8.15.
-/

noncomputable section
open scoped Classical TensorProduct

namespace New.BrumerStark

variable {G O X : Type*} [CommGroup G] [CommRing O]

/-- The evaluation whose range is the character quotient of the group ring. -/
def characterEvaluation (χ : X → G →* Oˣ) : MonoidAlgebra O G →+* (X → O) :=
  RingHom.pi fun i ↦ (MonoidAlgebra.lift O O G ((Units.coeHom O).comp (χ i))).toRingHom

/-- All the characters with fixed restriction to a complement are distinguished
by their restriction to the other factor. The generating condition also permits
an intersection of the two subgroups. -/
theorem characterRestriction_injective (P H : Subgroup G) (htop : P ⊔ H = ⊤)
    (χ₀ : H →* Oˣ) :
    Function.Injective (fun χ : {χ : G →* Oˣ // χ.comp H.subtype = χ₀} ↦ χ.val.comp P.subtype) := by
  intro a b hab
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have hx : x ∈ P ⊔ H := htop ▸ Subgroup.mem_top _
  obtain ⟨u,v,rfl⟩ := Subgroup.mem_sup'.mp hx
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hab u)
    (DFunLike.congr_fun (a.property.trans b.property.symm) v)

/-- The integral numerator of a single idempotent in the ambient group ring. -/
def characterNumerator (P : Subgroup G) [Fintype P] (χ : G →* Oˣ) : MonoidAlgebra O G :=
  ∑ g : P, MonoidAlgebra.single (g : G) (↑((χ g)⁻¹) : O)

variable [IsDomain O] (P : Subgroup G) [Fintype P] (χ : X → G →* Oˣ)
variable (hχ : Function.Injective fun i ↦ (χ i).comp P.subtype)
include hχ

/-- Its specializations are zero off the selected character and exactly
the group order there. -/
theorem characterEvaluation_numerator (i j : X) :
    characterEvaluation χ (characterNumerator P (χ i)) j =
      if i = j then (Fintype.card P : O) else 0 := by
  let r := (Units.coeHom O).comp (((χ i).comp P.subtype)⁻¹ * (χ j).comp P.subtype)
  have he : characterEvaluation χ (characterNumerator P (χ i)) j = ∑ g : P, r g := by
    change MonoidAlgebra.lift O O G _ (∑ g : P, _) = _
    simp [r, MonoidAlgebra.lift_single, smul_eq_mul]
  rw [he]
  split_ifs with h
  · subst j
    simp [r]
  · apply sum_hom_units_eq_zero
    intro hr
    apply h
    apply hχ
    apply MonoidHom.ext
    intro g
    have hh := DFunLike.congr_fun hr g
    change (↑((χ i g)⁻¹ * χ j g) : O) = 1 at hh
    exact inv_mul_eq_one.mp (Units.ext hh)

variable [Fintype X]

/-- An explicit preimage of the order times a tuple in the product of
character coefficient rings. -/
def characterInterpolate (a : X → O) : MonoidAlgebra O G :=
  ∑ i, a i • characterNumerator P (χ i)

theorem characterEvaluation_interpolate (a : X → O) (j : X) :
    characterEvaluation χ (characterInterpolate P χ a) j = (Fintype.card P : O) * a j := by
  change MonoidAlgebra.lift O O G _ (∑ i, _) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ i, a i * characterEvaluation χ (characterNumerator P (χ i)) j) = _
  simp [characterEvaluation_numerator P χ hχ, mul_ite, mul_comm]

/-- The precise coefficient denominator for DK 8.15. If `#P = p^d` and
each scalar constant is divisible by `p^m`, one can prescribe a single
boundary tuple in the integral character image; multiplying it by
`p^(m-d)` recovers the original constants at every character. -/
theorem exists_boundary_characterInterpolation {B : Type*} (p d m : ℕ)
    (hcard : Fintype.card P = p ^ d) (hd : d ≤ m) (c : B → X → O)
    (hc : ∀ b i, (p : O) ^ m ∣ c b i) :
    ∃ z : B → (characterEvaluation χ).range, ∀ b i,
      (p : O) ^ (m - d) * (z b).val i = c b i := by
  choose a ha using hc
  refine ⟨fun b ↦ ⟨_, RingHom.mem_range_self _ (characterInterpolate P χ (a b))⟩, ?_⟩
  intro b i
  change (p : O) ^ (m - d) * characterEvaluation χ (characterInterpolate P χ (a b)) i = _
  rw [characterEvaluation_interpolate P χ hχ, hcard, Nat.cast_pow, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel hd, ← ha]

/-- On a chosen finite character set, multiplying any tuple of scalar
integral expansions by the order of the separating subgroup gives the
specializations of a unique family over the actual character image. -/
theorem existsUnique_card_smul_characterFamily {J : Type*} (V : Submodule ℂ (J → ℂ))
    (f : X → integralFourierLattice V ⊗[ℤ] O) :
    let R := (characterEvaluation χ).range.toAddSubgroup.toIntSubmodule
    ∃! u : integralFourierLattice V ⊗[ℤ] R, ∀ i : X,
      (((LinearMap.proj i : (X → O) →ₗ[ℤ] O).comp R.subtype).lTensor _ u) =
        Fintype.card P • f i := by
  apply existsUnique_characterFamily V (characterEvaluation χ).range
  intro j
  refine ⟨characterInterpolate P χ (fun i ↦ tensorFourierCoeff V O j (f i)), ?_⟩
  funext i
  rw [characterEvaluation_interpolate P χ hχ, map_nsmul, nsmul_eq_mul]

omit hχ in
/-- The prime-to-`p` complementary subgroup for a Sylow subgroup of a
finite abelian group. -/
noncomputable def sylowComplement [Finite G] {p : ℕ} [Fact p.Prime] (S : Sylow p G) :
    Subgroup G :=
  (Subgroup.exists_right_complement'_of_coprime S.card_coprime_index).choose

omit hχ in
/-- On the actual Sylow component of a finite abelian ray quotient the
exponent lost is `vₚ(#G)`. One may keep any finite set of characters
of the fixed complementary character, including the trivial-zero-free set. -/
theorem exists_sylow_boundary_characterInterpolation [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) (χ₀ : sylowComplement S →* Oˣ)
    (T : Finset {η : G →* Oˣ // η.comp (sylowComplement S).subtype = χ₀})
    {B : Type*} (m : ℕ) (hm : (Nat.card G).factorization p ≤ m) (c : B → T → O)
    (hc : ∀ b i, (p : O) ^ m ∣ c b i) :
    ∃ z : B → (characterEvaluation (fun i : T ↦ i.val.val)).range, ∀ b i,
      (p : O) ^ (m - (Nat.card G).factorization p) * (z b).val i = c b i := by
  let : Fintype ↥S.toSubgroup := Fintype.ofFinite _
  have hcomp : S.toSubgroup.IsComplement' (sylowComplement S) :=
    (Subgroup.exists_right_complement'_of_coprime S.card_coprime_index).choose_spec
  apply exists_boundary_characterInterpolation S.toSubgroup (fun i : T ↦ i.val.val)
    ((characterRestriction_injective _ _ hcomp.sup_eq_top χ₀).comp Subtype.val_injective) p _ m _ hm c hc
  rw [← Nat.card_eq_fintype_card]
  exact S.card_eq_multiplicity

end New.BrumerStark
