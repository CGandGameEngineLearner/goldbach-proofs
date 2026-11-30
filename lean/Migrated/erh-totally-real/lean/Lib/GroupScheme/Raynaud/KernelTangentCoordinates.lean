import Lib.GroupScheme.Raynaud.PrimeKernel
import Lib.Shimura.AbelianScheme.MarkedTangentCoordinates

/-! # Infinitesimal points of the CM ideal kernel

In an étale Lie chart the ideal kernel cuts out the simultaneous kernels of
the matrices of the ideal. On a primitive marked direction its ideal of
definition is the image of the ideal under the marked character.
-/

noncomputable section

namespace New.Raynaud

open CategoryTheory CategoryTheory.Over AlgebraicGeometry CommRingCat Matrix TrivSqZeroExt
open scoped TensorProduct

variable {O R ι : Type} [CommRing O] [CommRing R] [Fintype ι]
  {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj O A]
  {C : CommAlgCat R} {j : specOver R C ⟶ A} {I : Ideal O}
  {B D D' : CommRingCat} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {s : Spec B ⟶ Spec (CommRingCat.of R)} {m : O → Matrix ι ι B}

/-- Factorisation of an infinitesimal point through the closed ideal kernel
can be tested on the coordinates of the ambient group, at any order ideal. -/
theorem RepresentsIdealKernel.factors_iff_tangent (h : RepresentsIdealKernel I j)
    (H : IsLieChart A s V z m) (φ : B ⟶ D) (ψ : D ⟶ D') [IsSqZeroExt ψ]
    {y : mk (Spec.map φ ≫ s) ⟶ A} (hy : IsInfinitesimal ψ y) :
    (∃ x, x ≫ j = y) ↔ ∀ a : I, (m a.val).map φ *ᵥ tangentCoords z y = 0 := by
  rw [h y, Submodule.mem_torsionBySet_iff]
  constructor
  · intro hz a
    rw [← H.tangentCoords_smul (φ := φ) rfl hy, hz a, tangentCoords_zero]
  · intro hz a
    apply H.isEtaleChart.eq_zero_of_tangentCoords_eq_zero (H.zero_landsIn (φ := φ) rfl) (hy.smul a.val)
    rw [H.tangentCoords_smul (φ := φ) rfl hy, hz a]

/-- Every square-zero column killed by the tangent matrices of the ideal
lifts uniquely to the actual kernel. -/
theorem RepresentsIdealKernel.existsUnique_tangent_point [Mono j] (h : RepresentsIdealKernel I j)
    (H : IsLieChart A s V z m) (φ : B ⟶ D) (ψ : D ⟶ D') [IsSqZeroExt ψ]
    (v : ι → D) (hv : ∀ i, ψ (v i) = 0) (hI : ∀ a : I, (m a.val).map φ *ᵥ v = 0) :
    ∃! x : mk (Spec.map φ ≫ s) ⟶ specOver R C,
      IsInfinitesimal ψ (x ≫ j) ∧ tangentCoords z (x ≫ j) = v := by
  obtain ⟨y, ⟨hy, eq⟩, unique⟩ := H.isEtaleChart.existsUnique_tangentCoords_eq
    (H.zero_landsIn (φ := φ) rfl) inferInstance v hv
  obtain ⟨x, rfl⟩ := (h.factors_iff_tangent H φ ψ hy).mpr (eq ▸ hI)
  exact ⟨x, ⟨hy, eq⟩, fun x' hx' ↦ (cancel_mono j).mp (unique _ hx')⟩

/-- A primitive marked tangent factors through the ideal kernel after a
coefficient map exactly when that map kills the marked ideal. Pairing to
one with an integral cotangent proves the reverse implication over any
test ring, including rings containing zero divisors. -/
theorem RepresentsIdealKernel.marked_point_iff (h : RepresentsIdealKernel I j)
    (H : IsLieChart A s V z m) (χ : O →+* B) (v w : ι → B) (φ : B ⟶ D)
    (pair : (φ ∘ w) ⬝ᵥ (φ ∘ v) = 1)
    {y : mk (Spec.map (φ ≫ ofHom (inlHom D D)) ≫ s) ⟶ A}
    (hy : IsInfinitesimal (ofHom (fstHom D D D).toRingHom) y)
    (coords : ∀ a : O, tangentCoords z (a • y) = fun i ↦ inr (φ (χ a * v i))) :
    (∃ x, x ≫ j = y) ↔ ∀ a ∈ I, φ (χ a) = 0 := by
  rw [h y, Submodule.mem_torsionBySet_iff]
  constructor
  · intro killed a ha
    have col : φ (χ a) • (φ ∘ v) = 0 := by
      ext i
      have eq := congrFun (coords a) i
      rw [killed ⟨a, ha⟩, tangentCoords_zero] at eq
      simpa [Function.comp_apply, map_mul] using (congrArg TrivSqZeroExt.snd eq).symm
    have eq := congrArg ((φ ∘ w) ⬝ᵥ ·) col
    simpa [dotProduct_smul, pair] using eq
  · intro kills a
    apply H.isEtaleChart.eq_zero_of_tangentCoords_eq_zero
      (H.zero_landsIn (φ := φ ≫ ofHom (inlHom D D)) rfl) (hy.smul a.val)
    rw [coords]
    funext i
    change inr (φ (χ a.val * v i)) = 0
    rw [map_mul, kills a.val a.property, zero_mul, inr_zero]

/-- A single primitive quotient-dual column over a DVR satisfies the marked
kernel criterion at every base change. The column and its integral unit
pairing come from the generic multiplicity of the chart. -/
theorem RepresentsIdealKernel.exists_primitive_kernel_readings (h : RepresentsIdealKernel I j)
    (H : IsLieChart A s V z m) [DecidableEq ι] [IsDomain B] [IsPrincipalIdealRing B]
    (K : Type*) [Field K] [Algebra B K] [IsFractionRing B K] (χ : O →+* B)
    (rank : Module.finrank K (K ⊗[B] MarkedCotangent.Raw (chartCotangentAction m) χ) = 1) :
    ∃ v w : ι → B,
      Module.Dual.eval B _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
      ∀ (D : CommRingCat) (φ : B ⟶ D),
        (φ ∘ w) ⬝ᵥ (φ ∘ v) = 1 ∧
        ∃ y : mk (Spec.map (φ ≫ ofHom (inlHom D D)) ≫ s) ⟶ A,
          IsInfinitesimal (ofHom (fstHom D D D).toRingHom) y ∧
          tangentCoords z y = (fun i ↦ inr (φ (v i))) ∧
          ((∃ x, x ≫ j = y) ↔ ∀ a ∈ I, φ (χ a) = 0) := by
  obtain ⟨v, w, prim, lift⟩ := H.exists_primitive_marked_point K χ rank
  refine ⟨v, w, prim, fun D φ ↦ ?_⟩
  obtain ⟨pair, y, ⟨hy, coords, act⟩, -⟩ := lift D φ
  exact ⟨pair, y, hy, coords, h.marked_point_iff H χ v w φ pair hy act⟩

/-- A quotient-dual chart column with unit pairing and its exact
factorisation locus in coefficient quotients, for the given immersion. -/
def IsMarkedKernelColumn (I : Ideal O) (j : specOver R C ⟶ A)
    (s : Spec B ⟶ Spec (CommRingCat.of R)) (z : ι → Γ(A.left, V))
    (m : O → Matrix ι ι B) (χ : O →+* B) [IsDomain B] (v w : ι → B) : Prop :=
      Module.Dual.eval B _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
      ∀ J : Ideal B, J ≠ ⊤ →
        let D := CommRingCat.of (B ⧸ J)
        let φ : B ⟶ D := ofHom (Ideal.Quotient.mk J)
        (φ ∘ w) ⬝ᵥ (φ ∘ v) = 1 ∧
        ∃ y : mk (Spec.map (φ ≫ ofHom (inlHom D D)) ≫ s) ⟶ A,
          IsInfinitesimal (ofHom (fstHom D D D).toRingHom) y ∧
          tangentCoords z y = (fun i ↦ inr (φ (v i))) ∧ y ≠ 0 ∧
          ((∃ x, x ≫ j = y) ↔ I.map χ ≤ J)

/-- Existence of a primitive quotient-dual column on this chart. -/
def HasMarkedKernelReadings (I : Ideal O) (j : specOver R C ⟶ A)
    (s : Spec B ⟶ Spec (CommRingCat.of R)) (z : ι → Γ(A.left, V))
    (m : O → Matrix ι ι B) (χ : O →+* B) [IsDomain B] : Prop :=
  ∃ v w : ι → B, IsMarkedKernelColumn I j s z m χ v w

/-- The marked quotient test on a specified primitive column, also over a
nondiscrete valuation ring. The dual-number point stays nonzero modulo
every proper coefficient ideal. -/
theorem RepresentsIdealKernel.isMarkedKernelColumn (h : RepresentsIdealKernel I j)
    (H : IsLieChart A s V z m) [DecidableEq ι] [IsDomain B] (χ : O →+* B) {v w : ι → B}
    (prim : Module.Dual.eval B _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range)
    (pair : w ⬝ᵥ v = 1) (eig : ∀ a, m a *ᵥ v = χ a • v) :
    IsMarkedKernelColumn I j s z m χ v w := by
  refine ⟨prim,fun J hJ ↦ ?_⟩
  let D := CommRingCat.of (B ⧸ J)
  let φ : B ⟶ D := ofHom (Ideal.Quotient.mk J)
  have one : (φ ∘ w) ⬝ᵥ (φ ∘ v) = 1 := by
    simpa only [φ.hom.map_dotProduct, map_one] using congrArg φ.hom pair
  obtain ⟨y,⟨hy,coords,act⟩,_⟩ := H.existsUnique_marked_point χ v eig D φ
  refine ⟨one,y,hy,coords,?_,?_⟩
  · have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
    intro hz
    rw [hz, tangentCoords_zero] at coords
    have hv : φ ∘ v = 0 := funext fun i ↦ (congrArg TrivSqZeroExt.snd (congrFun coords i)).symm
    exact zero_ne_one (by simpa only [hv,dotProduct_zero] using one)
  · rw [h.marked_point_iff H χ v w φ one hy act, Ideal.map_le_iff_le_comap]
    exact forall_congr' fun a ↦ forall_congr' fun _ ↦ Ideal.Quotient.eq_zero_iff_mem

/-- Over a quotient of the coefficient ring the chosen marked infinitesimal
point lifts precisely when the extended order ideal vanishes. The unit
pairing makes its ambient image nonzero over every proper quotient. -/
theorem RepresentsIdealKernel.exists_primitive_quotient_readings (h : RepresentsIdealKernel I j)
    (H : IsLieChart A s V z m) [DecidableEq ι] [IsDomain B] [IsPrincipalIdealRing B]
    (K : Type*) [Field K] [Algebra B K] [IsFractionRing B K] (χ : O →+* B)
    (rank : Module.finrank K (K ⊗[B] MarkedCotangent.Raw (chartCotangentAction m) χ) = 1) :
    HasMarkedKernelReadings I j s z m χ := by
  obtain ⟨v,w,pair,prim,eig⟩ := exists_primitive_chart_column m χ rank
  exact ⟨v,w,h.isMarkedKernelColumn H χ prim pair eig⟩

end New.Raynaud
