import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.CM.FormalGroup.MarkedCotangentQuotient

/-!
# Primitive CM directions in the integral Lie chart

A geometric CM eigenline over an extension of the fraction field of a
valuation ring supplies a primitive integral tangent in the marked
quotient dual. Its unit coordinate reads the scalar of every integral
eigentangent. An étale Lie chart realizes it over the dual numbers after
every coefficient map.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat Over Matrix
open scoped TensorProduct

variable {O ι : Type} [Fintype ι] [DecidableEq ι]

/-- The action on cotangent vectors is precomposition with the tangent matrix. -/
abbrev chartCotangentAction {R : Type*} [CommRing R] (m : O → Matrix ι ι R) (b : O) :
    Module.End R (Module.Dual R (ι → R)) := (m b).mulVecLin.dualMap

/-- In matrix coordinates, the quotient-dual generator has an integral row
pairing to one. Every CM matrix acts on its column by the marked character. -/
theorem exists_primitive_chart_column {R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (m : O → Matrix ι ι R) (χ : O → R)
    (h : Module.finrank K (K ⊗[R] MarkedCotangent.Raw (chartCotangentAction m) χ) = 1) :
    ∃ v w : ι → R, w ⬝ᵥ v = 1 ∧
      Module.Dual.eval R _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
      ∀ b, m b *ᵥ v = χ b • v := by
  rw [MarkedCotangent.genericMultiplicity] at h
  obtain ⟨D, ω, hone, heig, _⟩ := MarkedCotangent.exists_primitive_tangent _ _ h
  let v := (Module.evalEquiv R (ι → R)).symm D
  have hread (f : Module.Dual R (ι → R)) : f v = D f :=
    Module.apply_evalEquiv_symm_apply _ _ _ _
  refine ⟨v, fun i ↦ ω (Pi.basisFun R ι i), ?_, ?_, ?_⟩
  · have hω := congrArg ω ((Pi.basisFun R ι).sum_repr v)
    simpa [dotProduct, map_sum, Pi.basisFun_repr, mul_comm, hread, hone] using hω
  · apply (MarkedCotangent.mem_dual_range_iff _ _ _).mpr
    simpa only [Module.Dual.eval_apply, hread] using heig
  · intro b
    ext i
    let f : Module.Dual R (ι → R) := LinearMap.proj i
    exact (hread (chartCotangentAction m b f)).trans <|
      (heig b f).trans (congrArg (χ b * ·) (hread f).symm)

omit [DecidableEq ι] in
/-- Integral normalization of a nonzero column on a line over the fraction
field. Choose a coordinate of largest valuation; all ratios are integral,
and that coordinate becomes exactly one. No uniformizer is involved. -/
theorem exists_valuation_chart_column {R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (X : ι → K) (hX : X ≠ 0) :
    ∃ (j : ι) (v : ι → R), v j = 1 ∧ X j ≠ 0 ∧
      ∀ i, algebraMap R K (v i) * X j = X i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hX
  let ν := ValuationRing.valuation R K
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ν (X i)) ⟨k, by simp⟩
  have hpos : 0 < ν (X j) := (zero_lt_iff.mpr ((map_ne_zero ν).mpr hk)).trans_le (hj k (by simp))
  have hj0 : X j ≠ 0 := fun h ↦ hpos.ne' (h ▸ map_zero ν)
  have hrat (i : ι) : ∃ r : R, algebraMap R K r = X i / X j := by
    apply (ValuationRing.mem_integer_iff R K _).mp
    change ν (X i / X j) ≤ 1
    rw [map_div₀, div_le_one₀ hpos]
    exact hj i (by simp)
  choose v hv using hrat
  refine ⟨j, v, IsFractionRing.injective R K ?_, hj0, fun i ↦ ?_⟩
  · rw [hv, div_self hj0, map_one]
  · rw [hv, div_mul_cancel₀ _ hj0]

omit [DecidableEq ι] in
/-- Simultaneous eigen-equations with coefficients in K descend from any
field extension L. Normalize one coordinate to one, then apply a K-linear
retraction of L onto K to every coordinate. -/
theorem exists_eigencolumn_of_fieldExtension {K L : Type*} [Field K] [Field L] [Algebra K L]
    (m : O → Matrix ι ι K) (χ : O → K) {Z : ι → L} (hZ : Z ≠ 0)
    (he : ∀ a, (m a).map (algebraMap K L) *ᵥ Z = algebraMap K L (χ a) • Z) :
    ∃ X : ι → K, X ≠ 0 ∧ ∀ a, m a *ᵥ X = χ a • X := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hZ
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have r_one : r 1 = 1 := by
    simpa using LinearMap.congr_fun hr 1
  let Z' := (Z j)⁻¹ • Z
  have hj' : Z' j = 1 := inv_mul_cancel₀ hj
  have he' (a : O) : (m a).map (algebraMap K L) *ᵥ Z' = algebraMap K L (χ a) • Z' := by
    change _ *ᵥ ((Z j)⁻¹ • Z) = _ • ((Z j)⁻¹ • Z)
    rw [mulVec_smul, he, smul_comm]
  refine ⟨r ∘ Z', fun hz ↦ one_ne_zero (α := K) ?_, fun a ↦ ?_⟩
  · simpa [Function.comp_apply, hj', r_one] using congrFun hz j
  · funext i
    have h := congrArg r (congrFun (he' a) i)
    change r (∑ t, algebraMap K L (m a i t) * Z' t) = r (algebraMap K L (χ a) * Z' i) at h
    change (∑ t, m a i t * r (Z' t)) = χ a * r (Z' i)
    simpa only [← Algebra.smul_def, map_sum, map_smul, smul_eq_mul] using h

omit [DecidableEq ι] in
/-- An eigenline over any extension of the fraction field cuts out the whole
primitive integral quotient-dual line. The witnessing coordinate at j splits
this line inside the original tangent lattice. -/
theorem exists_valuation_column_of_geometric_line {R K L : Type} [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    (m : O → Matrix ι ι R) (χ : O → R) (Z : ι → L) (hZ : Z ≠ 0)
    (hline : ∀ Y : ι → L,
      (∀ a, (m a).map ((algebraMap K L).comp (algebraMap R K)) *ᵥ Y =
        (algebraMap K L) (algebraMap R K (χ a)) • Y) ↔ ∃ c : L, Y = c • Z) :
    ∃ (j : ι) (v : ι → R), v j = 1 ∧
      Module.Dual.eval R _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
      ∀ u : ι → R, (∀ a, m a *ᵥ u = χ a • u) ↔ u = u j • v := by
  let f := algebraMap R K
  let g := (algebraMap K L).comp f
  have hf := IsFractionRing.injective R K
  have hg : Function.Injective g := (algebraMap K L).injective.comp hf
  have hZe := (hline Z).mpr ⟨1, (one_smul _ _).symm⟩
  obtain ⟨X, hX, he⟩ := exists_eigencolumn_of_fieldExtension
    (fun a ↦ (m a).map f) (f ∘ χ) hZ hZe
  obtain ⟨j, v, hvj, hj, hv⟩ := exists_valuation_chart_column (R := R) X hX
  have hver : f ∘ v = (X j)⁻¹ • X := by
    funext i
    exact (eq_div_iff hj).mpr (hv i) |>.trans (div_eq_inv_mul ..)
  have hve (a : O) : m a *ᵥ v = χ a • v := by
    funext i
    apply hf
    rw [f.map_mulVec, hver, mulVec_smul, he]
    change (X j)⁻¹ * (f (χ a) * X i) = f (χ a * v i)
    rw [map_mul, show f (v i) = (X j)⁻¹ * X i from congrFun hver i]
    ring
  have mult (u : ι → R) (hu : ∀ a, m a *ᵥ u = χ a • u) : ∃ c : L, g ∘ u = c • Z := by
    apply (hline _).mp
    intro a
    funext i
    rw [← g.map_mulVec, hu]
    exact map_mul _ _ _
  obtain ⟨d, hd⟩ := mult v hve
  refine ⟨j, v, hvj, (MarkedCotangent.mem_dual_range_iff _ _ _).mpr ?_, fun u ↦ ⟨?_, ?_⟩⟩
  · intro a ω
    change ω (m a *ᵥ v) = _
    rw [hve, map_smul]
    rfl
  · intro hu
    obtain ⟨c, hc⟩ := mult u hu
    have hdj : 1 = d * Z j := by simpa [hvj] using congrFun hd j
    ext i
    apply hg
    change g (u i) = g (u j * v i)
    rw [map_mul, show g (u i) = c * Z i from congrFun hc i,
      show g (u j) = c * Z j from congrFun hc j, show g (v i) = d * Z i from congrFun hd i]
    linear_combination (c * Z i) * hdj
  · intro hu a
    calc m a *ᵥ u = m a *ᵥ (u j • v) := congrArg (_ *ᵥ ·) hu
      _ = χ a • (u j • v) := by rw [mulVec_smul, hve, smul_comm]
      _ = χ a • u := congrArg (χ a • ·) hu.symm

/-- The rank-one matrix identity in the existing generic signature forces all
marked eigencolumns to be proportional, provided the two characters differ
on its separating element. -/
private theorem signature_column_multiple {K : Type*} [Field K] {m : O → Matrix ι ι K}
    {χ : O → K} {b b' : O} {X ξ : ι → K}
    (hsep : χ b ≠ χ b') (houter : m b - χ b' • 1 = vecMulVec X ξ)
    (u : ι → K) (hu : m b *ᵥ u = χ b • u) : ∃ c : K, u = c • X := by
  have h := congrArg (fun M : Matrix ι ι K ↦ M *ᵥ u) houter
  change (m b - χ b' • 1) *ᵥ u = vecMulVec X ξ *ᵥ u at h
  rw [sub_mulVec, hu, smul_mulVec, one_mulVec, ← sub_smul, vecMulVec_mulVec, op_smul_eq_smul] at h
  refine ⟨(χ b - χ b')⁻¹ * (ξ ⬝ᵥ u), ?_⟩
  simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hsep), one_smul] using
    congrArg ((χ b - χ b')⁻¹ • ·) h

/-- A generic signature supplies the full integral marked line even over a
nondiscrete valuation ring. The coordinate `j` reads off the scalar of
every integral eigentangent; its selection does not require a unit
difference between the separating eigenvalues in the valuation ring. -/
theorem HasSignature.primitive_valuation_column {R K : Type} [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Ring O]
    {m : O → Matrix ι ι R} {χ : O →+* R} {b b' : O}
    (hs : HasSignature ((algebraMap R K).comp χ) b b' (fun c ↦ (m c).map (algebraMap R K)))
    (hsep : χ b ≠ χ b') :
    ∃ (j : ι) (v : ι → R), v j = 1 ∧
      Module.Dual.eval R _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
      ∀ u : ι → R, (∀ c, m c *ᵥ u = χ c • u) ↔ u = u j • v := by
  obtain ⟨X, ξ, k, hk, hX, hout⟩ := hs
  have hf := IsFractionRing.injective R K
  refine exists_valuation_column_of_geometric_line (K := K) m χ X
    (fun h ↦ hk.ne_zero (by simp [h])) (fun Y ↦ ⟨?_, ?_⟩)
  · intro hY
    exact signature_column_multiple (m := fun t ↦ (m t).map (algebraMap R K))
      (χ := fun t ↦ algebraMap R K (χ t)) (b := b) (b' := b') (hf.ne hsep) hout Y (hY b)
  · rintro ⟨q, rfl⟩ a
    change (m a).map (algebraMap R K) *ᵥ (q • X) = algebraMap R K (χ a) • q • X
    rw [mulVec_smul, hX, RingHom.comp_apply, smul_comm]

variable {S : Scheme} {A : Over S} [AddObj A] [Ring O] [ModuleObj O A]
    {B : CommRingCat} {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B}

/-- The matrices of an actual Lie chart give a ring action on its tangent coordinates.
Test the ring identities on square-zero points with arbitrary infinitesimal coordinates. -/
def IsLieChart.tangentAction (H : IsLieChart A s V z m) : O →+* Module.End B (ι → B) := by
  let φ := ofHom (inlHom B B)
  let ψ := ofHom (fstHom B B B).toRingHom
  let t := Spec.map φ ≫ s
  let read (y : mk t ⟶ A) (i : ι) : B := (tangentCoords z y i).snd
  have lift (v : ι → B) : ∃ y : mk t ⟶ A, IsInfinitesimal ψ y ∧ read y = v := by
    obtain ⟨y, ⟨hy, hcoord⟩, _⟩ := H.isEtaleChart.existsUnique_tangentCoords_eq
      (H.zero_landsIn (φ := φ) rfl) isSqZeroExt_fstHom (fun i ↦ inr (v i)) (by simp)
    exact ⟨y, hy, funext fun i ↦ congrArg TrivSqZeroExt.snd (congrFun hcoord i)⟩
  have act (a : O) {y : mk t ⟶ A} (hy : IsInfinitesimal ψ y) : read (a • y) = m a *ᵥ read y := by
    funext i
    simpa [read, φ, mulVec, dotProduct, snd_sum] using
      congrArg TrivSqZeroExt.snd (congrFun (H.tangentCoords_smul (φ := φ) rfl hy a) i)
  refine { toFun := fun a ↦ (m a).mulVecLin
           map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ }
  · apply LinearMap.ext
    intro v
    obtain ⟨y, hy, rfl⟩ := lift v
    change m 1 *ᵥ read y = read y
    rw [← act 1 hy, one_smul]
  · intro a b
    apply LinearMap.ext
    intro v
    obtain ⟨y, hy, rfl⟩ := lift v
    change m (a * b) *ᵥ read y = m a *ᵥ (m b *ᵥ read y)
    rw [← act (a * b) hy, ← act b hy, ← act a (hy.smul b), mul_smul]
  · apply LinearMap.ext
    intro v
    obtain ⟨y, hy, rfl⟩ := lift v
    change m 0 *ᵥ read y = 0
    rw [← act 0 hy, zero_smul]
    funext i
    simp [read, tangentCoords_zero]
  · intro a b
    apply LinearMap.ext
    intro v
    obtain ⟨y, hy, rfl⟩ := lift v
    change m (a + b) *ᵥ read y = m a *ᵥ read y + m b *ᵥ read y
    rw [← act (a + b) hy, ← act a hy, ← act b hy, add_smul]
    exact funext fun i ↦ congrArg TrivSqZeroExt.snd (congrFun
      (H.tangentCoords_add (φ := φ) rfl (hy.smul a) (hy.smul b)) i)

omit [DecidableEq ι] in
/-- Realize an integral CM eigencolumn on the actual square-zero point functor,
functorially in the coefficient ring. -/
theorem IsLieChart.existsUnique_marked_point (H : IsLieChart A s V z m)
    (χ : O →+* B) (v : ι → B) (hv : ∀ b, m b *ᵥ v = χ b • v)
    (C : CommRingCat) (φ : B ⟶ C) :
    ∃! y : mk (Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s) ⟶ A,
      IsInfinitesimal (ofHom (fstHom C C C).toRingHom) y ∧
      tangentCoords z y = (fun i ↦ inr (φ (v i))) ∧
      ∀ b : O, tangentCoords z (b • y) = (fun i ↦ inr (φ (χ b * v i))) := by
  let ψ := φ ≫ ofHom (inlHom C C)
  obtain ⟨y, ⟨hy, hcoords⟩, huniq⟩ := H.isEtaleChart.existsUnique_tangentCoords_eq
    (H.zero_landsIn (φ := ψ) rfl) isSqZeroExt_fstHom (fun i ↦ inr (φ (v i))) (by simp)
  refine ⟨y, ⟨hy, hcoords, fun b ↦ ?_⟩, fun y' hy' ↦ huniq y' ⟨hy'.1, hy'.2.1⟩⟩
  rw [H.tangentCoords_smul (φ := ψ) rfl hy, hcoords]
  funext i
  apply TrivSqZeroExt.ext
  · simp [ψ, mulVec, dotProduct, fst_sum]
  · simpa [ψ, mulVec, dotProduct, snd_sum, map_sum, map_mul, mul_comm] using
      congrArg (fun t : ι → B ↦ φ (t i)) (hv b)

/-- Over a valuation ring the generic signature gives a marked point with a
coordinate equal to ε after every base change. This coordinate also reads the
coefficient of every integral eigentangent in the original chart. -/
theorem IsLieChart.exists_valuation_marked_point (H : IsLieChart A s V z m)
    [IsDomain B] [ValuationRing B] {K : Type} [Field K] [Algebra B K] [IsFractionRing B K]
    (χ : O →+* B) {b b' : O}
    (hs : HasSignature ((algebraMap B K).comp χ) b b' (fun c ↦ (m c).map (algebraMap B K)))
    (hsep : χ b ≠ χ b') :
    ∃ (j : ι) (v : ι → B), v j = 1 ∧
      Module.Dual.eval B _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
      (∀ u : ι → B, (∀ c, m c *ᵥ u = χ c • u) ↔ u = u j • v) ∧
      ∀ (C : CommRingCat) (φ : B ⟶ C),
        ∃! y : mk (Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s) ⟶ A,
          IsInfinitesimal (ofHom (fstHom C C C).toRingHom) y ∧
          tangentCoords z y = (fun i ↦ inr (φ (v i))) ∧
          ∀ c : O, tangentCoords z (c • y) = (fun i ↦ inr (φ (χ c * v i))) := by
  obtain ⟨j, v, hj, hq, hline⟩ := hs.primitive_valuation_column hsep
  exact ⟨j, v, hj, hq, hline, H.existsUnique_marked_point χ v ((hline v).mpr (by simp [hj]))⟩

/-- Carry a primitive quotient-dual column to square-zero points of the
actual group scheme. Both the unit pairing and the CM eigen-equations hold
after arbitrary coefficient maps, including residue maps at wild primes. -/
theorem IsLieChart.exists_primitive_marked_point (H : IsLieChart A s V z m)
    [IsDomain B] [IsPrincipalIdealRing B] (K : Type*) [Field K] [Algebra B K]
    [IsFractionRing B K] (χ : O →+* B)
    (h : Module.finrank K (K ⊗[B] MarkedCotangent.Raw (chartCotangentAction m) χ) = 1) :
    ∃ v w : ι → B,
      Module.Dual.eval B _ v ∈ (MarkedCotangent.quotientMap (chartCotangentAction m) χ).dualMap.range ∧
      ∀ (C : CommRingCat) (φ : B ⟶ C),
        (φ ∘ w) ⬝ᵥ (φ ∘ v) = 1 ∧
        ∃! y : mk (Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s) ⟶ A,
          IsInfinitesimal (ofHom (fstHom C C C).toRingHom) y ∧
          tangentCoords z y = (fun i ↦ inr (φ (v i))) ∧
          ∀ b : O, tangentCoords z (b • y) = (fun i ↦ inr (φ (χ b * v i))) := by
  obtain ⟨v, w, hw, hq, hv⟩ := exists_primitive_chart_column m χ h
  refine ⟨v, w, hq, fun C φ ↦ ⟨?_, ?_⟩⟩
  · simpa only [φ.hom.map_dotProduct, map_one] using congrArg φ.hom hw
  · exact H.existsUnique_marked_point χ v hv C φ

section CommutativeOrder

variable {O' : Type} [CommRing O'] [ModuleObj O' A] {n : O' → Matrix ι ι B}

/-- The commuting order acts on chart differentials by precomposition with the
actual tangent action. -/
def IsLieChart.cotangentAction (H : IsLieChart A s V z n) :
    O' →+* Module.End B (Module.Dual B (ι → B)) where
  toFun a := (H.tangentAction a).dualMap
  map_one' := by rw [map_one]; rfl
  map_zero' := by rw [map_zero]; ext f v; exact map_zero f
  map_add' a b := by rw [map_add]; ext f v; exact map_add f _ _
  map_mul' a b := by rw [mul_comm, map_mul]; rfl

/-- Cotangent module of the chosen Lie chart, with the scalar action of its CM order. -/
abbrev IsLieChart.cotangentModule (H : IsLieChart A s V z n) : Module O' (Module.Dual B (ι → B)) :=
  Module.compHom _ H.cotangentAction

/-- The order acts by endomorphisms linear over the coefficient ring. -/
theorem IsLieChart.cotangent_smulComm (H : IsLieChart A s V z n) :
    letI := H.cotangentModule
    SMulCommClass B O' (Module.Dual B (ι → B)) :=
  letI := H.cotangentModule
  ⟨fun b a f ↦ ((H.cotangentAction a).map_smul b f).symm⟩

end CommutativeOrder

end New
