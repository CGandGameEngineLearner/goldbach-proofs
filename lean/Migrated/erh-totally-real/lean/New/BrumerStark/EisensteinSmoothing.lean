import New.BrumerStark.EisensteinCoefficients
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.IntegralDomain

/-!
# The inertia norm in the modified Eisenstein coefficients

The term of Dasgupta–Kakde (102) from a reduced level carries the norm
of its inertia kernel. Transfer the quotient-group coefficient before
specialization. Ramified characters kill it, while at unramified characters
the order of the kernel cancels the denominator in the smoothing factor.
-/

noncomputable section

namespace New.BrumerStark

open scoped Classical NumberField
open DedekindZetaZeroFree.AbelianQuotient

variable {G Q O L : Type*} [CommGroup G] [CommGroup Q] [CommRing O]

/-- The norm of a finite subgroup in the integral group ring. -/
def inertiaNorm (O : Type*) [CommRing O] (I : Subgroup G) [Fintype I] : MonoidAlgebra O G :=
  ∑ i : I, MonoidAlgebra.of O G (i : G)

private lemma mul_inertiaNorm (I : Subgroup G) [Fintype I] (a : I) :
    MonoidAlgebra.of O G (a : G) * inertiaNorm O I = inertiaNorm O I := by
  simpa only [inertiaNorm, Finset.mul_sum, ← map_mul, Equiv.coe_mulLeft, Subgroup.coe_mul] using
    Equiv.sum_comp (Equiv.mulLeft a) (fun i : I ↦ MonoidAlgebra.of O G (i : G))

/-- Transfer from a quotient group ring. The basis element at a coset
maps to the sum of its lifts. -/
def inertiaTransfer (O : Type*) [CommRing O] (π : G →* Q) (hπ : Function.Surjective π)
    [Fintype π.ker] : MonoidAlgebra O Q →ₗ[O] MonoidAlgebra O G :=
  (MonoidAlgebra.basis Q O).constr O fun y ↦
    MonoidAlgebra.of O G (hπ y).choose * inertiaNorm O π.ker

/-- The image is independent of the chosen lift. -/
theorem inertiaTransfer_of (π : G →* Q) (hπ : Function.Surjective π) [Fintype π.ker] (g : G) :
    inertiaTransfer O π hπ (MonoidAlgebra.of O Q (π g)) =
      MonoidAlgebra.of O G g * inertiaNorm O π.ker := by
  change inertiaTransfer O π hπ ((MonoidAlgebra.basis Q O) (π g)) = _
  rw [inertiaTransfer, Module.Basis.constr_basis]
  let t := (hπ (π g)).choose
  have ht : π t = π g := (hπ (π g)).choose_spec
  let u : π.ker := ⟨g⁻¹ * t, by simp [MonoidHom.mem_ker, ht]⟩
  have hu : g * (u : G) = t := by simp [u]
  change MonoidAlgebra.of O G t * _ = _
  rw [← hu, map_mul, mul_assoc, mul_inertiaNorm]

variable [CommRing L] [Algebra O L]

/-- A character nontrivial on inertia annihilates the norm. -/
theorem specialize_inertiaNorm_ramified [IsDomain L] (I : Subgroup G) [Fintype I] (χ : G →* L)
    (hχ : χ.comp I.subtype ≠ 1) :
    MonoidAlgebra.lift O L G χ (inertiaNorm O I) = 0 := by
  simpa [inertiaNorm, MonoidAlgebra.lift_of, MonoidHom.comp_apply] using
    sum_hom_units_eq_zero (χ.comp I.subtype) hχ

/-- A character factoring through the quotient reads the full inertia order. -/
theorem specialize_inertiaNorm_unramified (π : G →* Q) [Fintype π.ker] (χ : Q →* L) :
    MonoidAlgebra.lift O L G (χ.comp π) (inertiaNorm O π.ker) = (Fintype.card π.ker : L) := by
  simp [inertiaNorm, MonoidHom.comp_apply, MonoidHom.mem_ker.mp]

private lemma transfer_specialize_eq (π : G →* Q) (hπ : Function.Surjective π) [Fintype π.ker]
    (χ : G →* L) (ψ : Q →* L) (c : L)
    (he : ∀ g, χ g * MonoidAlgebra.lift O L G χ (inertiaNorm O π.ker) = ψ (π g) * c)
    (a : MonoidAlgebra O Q) :
    MonoidAlgebra.lift O L G χ (inertiaTransfer O π hπ a) = MonoidAlgebra.lift O L Q ψ a * c := by
  have h : (MonoidAlgebra.lift O L G χ).toLinearMap.comp (inertiaTransfer O π hπ) =
      (LinearMap.mulRight O c).comp (MonoidAlgebra.lift O L Q ψ).toLinearMap := by
    apply (MonoidAlgebra.basis Q O).ext
    intro y
    obtain ⟨g,rfl⟩ := hπ y
    change MonoidAlgebra.lift O L G χ (inertiaTransfer O π hπ (MonoidAlgebra.of O Q (π g))) =
      MonoidAlgebra.lift O L Q ψ (MonoidAlgebra.of O Q (π g)) * c
    simpa only [inertiaTransfer_of, map_mul, MonoidAlgebra.lift_of] using he g
  exact LinearMap.congr_fun h a

theorem specialize_inertiaTransfer_ramified [IsDomain L] (π : G →* Q) (hπ : Function.Surjective π) [Fintype π.ker]
    (χ : G →* L) (hχ : χ.comp π.ker.subtype ≠ 1) (a : MonoidAlgebra O Q) :
    MonoidAlgebra.lift O L G χ (inertiaTransfer O π hπ a) = 0 := by
  simpa using transfer_specialize_eq π hπ χ 1 0
    (fun g ↦ by simp [specialize_inertiaNorm_ramified π.ker χ hχ]) a

theorem specialize_inertiaTransfer_unramified (π : G →* Q) (hπ : Function.Surjective π) [Fintype π.ker]
    (χ : Q →* L) (a : MonoidAlgebra O Q) :
    MonoidAlgebra.lift O L G (χ.comp π) (inertiaTransfer O π hπ a) =
      MonoidAlgebra.lift O L Q χ a * (Fintype.card π.ker : L) :=
  transfer_specialize_eq π hπ (χ.comp π) χ _ (fun g ↦ by simp [specialize_inertiaNorm_unramified]) a

variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} {h𝔫 : 𝔫 ≠ 0}

/-- The modified Eisenstein coefficient at one smoothing prime, expressed
using a quotient character at the smaller modulus as in (102). The scalar
`b` is the integral quotient of `1 - Nq^k` by the inertia order. -/
def smoothedEisensteinCoeff (q : Ideal (𝓞 F)) (hq : Prime q) (k : ℕ)
    (π : G →* Q) (hπ : Function.Surjective π) [Fintype π.ker] (b : O)
    (upper : RayIdealClass F (q * 𝔫) (mul_ne_zero hq.ne_zero h𝔫) →* G)
    (lower : RayIdealClass F 𝔫 h𝔫 →* Q) (m : Ideal (𝓞 F)) : MonoidAlgebra O G :=
  let ψ := (MonoidAlgebra.of O Q).comp lower
  eisensteinCoeff ((MonoidAlgebra.of O G).comp upper) k m +
    b • inertiaTransfer O π hπ (rayWeight ψ q * levelShift q (eisensteinCoeff ψ k) m)

omit [Algebra O L] in
private lemma map_rayWeight (f : MonoidAlgebra O Q →+* L) (lower : RayIdealClass F 𝔫 h𝔫 →* Q)
    (m : Ideal (𝓞 F)) :
    f (rayWeight ((MonoidAlgebra.of O Q).comp lower) m) =
      rayWeight ((f.toMonoidHom.comp (MonoidAlgebra.of O Q)).comp lower) m := by
  cases h : rayIdealClass F 𝔫 h𝔫 m <;> simp [rayWeight, h]

omit [NumberField F] in
private lemma map_levelShift {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (q : Ideal (𝓞 F)) (c : Ideal (𝓞 F) → A) (m : Ideal (𝓞 F)) :
    f (levelShift q c m) = levelShift q (fun n ↦ f (c n)) m := by
  unfold levelShift
  split <;> simp

private lemma lift_of_comp (χ : Q →* L) :
    (MonoidAlgebra.lift O L Q χ).toRingHom.toMonoidHom.comp (MonoidAlgebra.of O Q) = χ :=
  MonoidHom.ext (MonoidAlgebra.lift_of χ)

/-- If the character is ramified at the added prime, only the depleted
upper-level series survives in the modified family. -/
theorem smoothedEisensteinCoeff_ramified [IsDomain L] (q : Ideal (𝓞 F)) (hq : Prime q) (k : ℕ)
    (π : G →* Q) (hπ : Function.Surjective π) [Fintype π.ker] (b : O)
    (upper : RayIdealClass F (q * 𝔫) (mul_ne_zero hq.ne_zero h𝔫) →* G)
    (lower : RayIdealClass F 𝔫 h𝔫 →* Q) (χ : G →* L) (hχ : χ.comp π.ker.subtype ≠ 1)
    (m : Ideal (𝓞 F)) :
    MonoidAlgebra.lift O L G χ (smoothedEisensteinCoeff q hq k π hπ b upper lower m) =
      eisensteinCoeff (χ.comp upper) k m := by
  simp only [smoothedEisensteinCoeff, map_add, map_smul, specialize_inertiaTransfer_ramified π hπ χ hχ,
    smul_zero, add_zero]
  change (MonoidAlgebra.lift O L G χ).toRingHom (eisensteinCoeff _ _ _) = _
  rw [map_eisensteinCoeff, ← MonoidHom.comp_assoc, lift_of_comp]

/-- At characters unramified at the added prime the inertia order cancels
inside the coefficient ring. Specialization gives precisely
`E_k − χ(q) N(q)^k V_q E_k`. -/
theorem smoothedEisensteinCoeff_unramified (q : Ideal (𝓞 F)) (hq : Prime q) (k : ℕ)
    (π : G →* Q) (hπ : Function.Surjective π) [Fintype π.ker] (b : O)
    (hb : b * (Fintype.card π.ker : O) = 1 - (q.absNorm : O)^k)
    (upper : RayIdealClass F (q * 𝔫) (mul_ne_zero hq.ne_zero h𝔫) →* G)
    (lower : RayIdealClass F 𝔫 h𝔫 →* Q)
    (hcompat : π.comp upper = lower.comp (rayProjection q hq.ne_zero 𝔫 h𝔫))
    (χ : Q →* L) {m : Ideal (𝓞 F)} (hm : m ≠ 0) :
    MonoidAlgebra.lift O L G (χ.comp π) (smoothedEisensteinCoeff q hq k π hπ b upper lower m) =
      eisensteinCoeff (χ.comp lower) k m - (q.absNorm : L)^k * rayWeight (χ.comp lower) q *
        levelShift q (eisensteinCoeff (χ.comp lower) k) m := by
  let eval := (MonoidAlgebra.lift O L Q χ).toRingHom
  have heval : ∀ n, eval (eisensteinCoeff ((MonoidAlgebra.of O Q).comp lower) k n) =
      eisensteinCoeff (χ.comp lower) k n := fun n ↦ by
    rw [map_eisensteinCoeff, ← MonoidHom.comp_assoc, lift_of_comp]
  have hw : eval (rayWeight ((MonoidAlgebra.of O Q).comp lower) q) = rayWeight (χ.comp lower) q := by
    rw [map_rayWeight, lift_of_comp]
  have hupper : MonoidAlgebra.lift O L G (χ.comp π)
      (eisensteinCoeff ((MonoidAlgebra.of O G).comp upper) k m) =
      eisensteinCoeff ((χ.comp lower).comp (rayProjection q hq.ne_zero 𝔫 h𝔫)) k m := by
    change (MonoidAlgebra.lift O L G (χ.comp π)).toRingHom (eisensteinCoeff _ _ _) = _
    rw [map_eisensteinCoeff, ← MonoidHom.comp_assoc, lift_of_comp, MonoidHom.comp_assoc, hcompat, MonoidHom.comp_assoc]
  simp only [smoothedEisensteinCoeff, map_add, hupper, Algebra.smul_def]
  rw [map_mul, AlgHom.commutes, specialize_inertiaTransfer_unramified]
  change _ + _ * (eval (_ * _) * _) = _
  rw [map_mul, hw, map_levelShift]
  simp_rw [heval]
  have hb' := congrArg (algebraMap O L) hb
  simp only [map_mul, map_natCast, map_sub, map_one, map_pow] at hb'
  have H := eisensteinCoeff_depletion (χ.comp lower) k hq hm
  linear_combination H + (rayWeight (χ.comp lower) q * levelShift q (eisensteinCoeff (χ.comp lower) k) m) * hb'

end New.BrumerStark
