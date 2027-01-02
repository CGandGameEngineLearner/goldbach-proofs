-- Adapted from community proof Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.BlockDegree.
-- Source revision 5e523a54c5ddaa4a4edeeb699cae2b2a4b769e27, original SHA256 3eb0d75ef5c2cb448dc4fe4ef817c51228aa8418d98f6cb5f17c21c32cf84e3b.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.PicardFinite
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.CenterTorus

namespace V4ICCDL
noncomputable section

open Filter Topology MvPolynomial
open scoped BigOperators Classical RestrictedProduct
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.FunctionFieldPrincipalDegree
open V4WTDU.GlobalNormCenter

/-!
Block-determinant degree map `degRaw`, Galois-transitive `L₀`-divisor assembly,
and compact degree-zero center cover `T₀` for `V4InnerCenterCompactDegreeLattice`.

Provides:
1. `V4ICCDL.blockDet` and block-diagonal multiplicativity / conjugation /
   permutation-conjugation invariance lemmas.
2. `V4ICCDL.exists_placeAbove_eq`: Galois transitivity on places of `L₀` lying
   over a place of `F` via weak approximation.
3. `V4ICCDL.ordAtPlaceL0`: valuation order on `closure (coeV (V v) '' L₀)` matching
   `ordAt h₀ (placeAbove h₀ v (V v) (hV v) 1)`.
4. `V4ICCDL.build_degRaw_and_compact_cover`: constructs `d0`, `degRaw : A →* Multiplicative (Fin d0 → ℤ)`,
   and a compact subset `T₀ ⊆ {c : Subgroup.center A | degRaw c.val = 1}` such that
   every `a ∈ Subgroup.center A` with `degRaw a.val = 1` factors as `a = b * c` with
   `rat b.val` and `c ∈ T₀`.
-/

section BlockDet

/-- Determinant of the `S × S` principal submatrix of `M`. -/
def blockDet {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) R) : R :=
  (M.submatrix (Subtype.val : S → Fin n) Subtype.val).det

lemma blockDet_one {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n)) :
    blockDet S (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  have h : (1 : Matrix (Fin n) (Fin n) R).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [Matrix.one_apply]
  rw [blockDet, h, Matrix.det_one]

lemma blockDet_mul {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n))
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h1 : ∀ i ∈ S, ∀ j, j ∉ S → M₁ i j = 0) :
    blockDet S (M₁ * M₂) = blockDet S M₁ * blockDet S M₂ := by
  have hsub : (M₁ * M₂).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
      M₁.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) *
      M₂.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact (Finset.sum_attach S (fun k => M₁ i k * M₂ k j)).symm
    · intro k _ hk
      rw [h1 i hi k hk, zero_mul]
  rw [blockDet, blockDet, blockDet, hsub, Matrix.det_mul]

lemma blockDet_isUnit {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n))
    (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (hg : ∀ i ∈ S, ∀ j, j ∉ S → g.val i j = 0)
    (hgi : ∀ i ∈ S, ∀ j, j ∉ S → g.inv i j = 0) :
    IsUnit (blockDet S g.val) := by
  refine ⟨⟨blockDet S g.val, blockDet S g.inv, ?_, ?_⟩, rfl⟩
  · rw [← blockDet_mul S hg, g.val_inv, blockDet_one]
  · rw [← blockDet_mul S hgi, g.inv_val, blockDet_one]

lemma blockDet_inv_eq {n : ℕ} {R : Type*} [Field R] (S : Finset (Fin n))
    (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (hg : ∀ i ∈ S, ∀ j, j ∉ S → g.val i j = 0) :
    blockDet S g.inv = (blockDet S g.val)⁻¹ := by
  have hmul : blockDet S g.val * blockDet S g.inv = 1 := by
    rw [← blockDet_mul S hg, g.val_inv, blockDet_one]
  have hne : blockDet S g.val ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)

lemma blockDet_conj {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n))
    (a : (Matrix (Fin n) (Fin n) R)ˣ) (M : Matrix (Fin n) (Fin n) R)
    (ha : ∀ i ∈ S, ∀ j, j ∉ S → a.val i j = 0)
    (_hai : ∀ i ∈ S, ∀ j, j ∉ S → a.inv i j = 0)
    (hM : ∀ i ∈ S, ∀ j, j ∉ S → M i j = 0) :
    blockDet S (a.val * M * a.inv) = blockDet S M := by
  have hprod : ∀ i ∈ S, ∀ j, j ∉ S → (a.val * M) i j = 0 := by
    intro i hi j hj
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ S
    · rw [hM k hk j hj, mul_zero]
    · rw [ha i hi k hk, zero_mul]
  rw [blockDet_mul S hprod, blockDet_mul S ha, mul_right_comm, ← blockDet_mul S ha,
    a.val_inv, blockDet_one, one_mul]

lemma blockDet_perm_conj {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i ∈ S ↔ i ∈ S)
    (M : Matrix (Fin n) (Fin n) R) :
    blockDet S (Matrix.of fun i j => M (π i) (π j)) = blockDet S M := by
  let πS : Equiv.Perm S :=
    { toFun := fun x => ⟨π x.val, (hπ x.val).mpr x.property⟩
      invFun := fun x => ⟨π⁻¹ x.val, (hπ (π⁻¹ x.val)).mp (by simp [x.property])⟩
      left_inv := fun x => Subtype.ext (π.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (π.apply_symm_apply x.val) }
  have hsub : (Matrix.of fun i j => M (π i) (π j)).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
      (M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).submatrix πS πS := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rfl
  let A : Matrix S S R := M.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)
  have htr : A.submatrix πS πS = ((A.submatrix id πS).transpose.submatrix id πS).transpose := by
    ext i j; rfl
  rw [blockDet, blockDet, hsub]
  change (A.submatrix πS πS).det = A.det
  rw [htr, Matrix.det_transpose, Matrix.det_permute', Matrix.det_transpose, Matrix.det_permute']
  rw [← mul_assoc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign πS) with h | h <;> simp [h]

lemma blockDet_map {n : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    blockDet S (f.mapMatrix M) = f (blockDet S M) := by
  have hsub : (f.mapMatrix M).submatrix (Subtype.val : S → Fin n) Subtype.val =
      f.mapMatrix (M.submatrix (Subtype.val : S → Fin n) Subtype.val) := by
    ext i j; rfl
  rw [blockDet, blockDet, hsub, RingHom.map_det]

lemma blockDet_diag {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n)) (u : Fin n → R) :
    blockDet S (Matrix.diagonal u) = ∏ i ∈ S, u i := by
  have hsub : (Matrix.diagonal u).submatrix (Subtype.val : S → Fin n) Subtype.val =
      Matrix.diagonal (fun x : S => u x.val) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [Matrix.diagonal_apply]
  rw [blockDet, hsub, Matrix.det_diagonal]
  exact Finset.prod_attach S u

lemma blockDet_mem_subring {n : ℕ} {R : Type*} [CommRing R] (O : Subring R)
    (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) R) (hM : ∀ i j, M i j ∈ O) :
    blockDet S M ∈ O := by
  let MO : Matrix S S O := Matrix.of fun i j => ⟨M i.val j.val, hM i.val j.val⟩
  have hdet : blockDet S M = O.subtype MO.det := by
    rw [blockDet, RingHom.map_det]
    congr 1
  rw [hdet]
  exact MO.det.property

lemma blockDet_continuous {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (S : Finset (Fin n)) :
    Continuous (blockDet S : Matrix (Fin n) (Fin n) R → R) := by
  have h : (blockDet S : Matrix (Fin n) (Fin n) R → R) = fun M =>
      ∑ π : Equiv.Perm S, ((Equiv.Perm.sign π : ℤ) : R) * ∏ i : S, M (π i).val i.val := by
    funext M
    simp only [blockDet, Matrix.det_apply', Matrix.submatrix_apply]
  rw [h]
  have hsum : ∀ (s : Finset (Equiv.Perm S)),
      Continuous (fun M : Matrix (Fin n) (Fin n) R =>
        ∑ π ∈ s, ((Equiv.Perm.sign π : ℤ) : R) * ∏ i : S, M (π i).val i.val) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert π s hπ ih =>
      simp_rw [Finset.sum_insert hπ]
      refine (continuous_const.mul ?_).add ih
      have hprod : ∀ (t : Finset S),
          Continuous (fun M : Matrix (Fin n) (Fin n) R => ∏ i ∈ t, M (π i).val i.val) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact continuous_const
        | insert i t hi iht =>
          simp_rw [Finset.prod_insert hi]
          have hentry : Continuous (fun M : Matrix (Fin n) (Fin n) R => M (π i).val i.val) :=
            (continuous_apply i.val).comp (continuous_apply (π i).val)
          exact hentry.mul iht
      exact hprod Finset.univ
  exact hsum Finset.univ

/-- Determinant of a principal `S × S` submatrix of a matrix triangular with
respect to an arbitrary key `key : Fin n → ℤ` equals the product of its diagonal entries. -/
lemma blockDet_of_preorder_triangular {n : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin n)) (key : Fin n → ℤ) (diag : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, key i ≤ key j → M i j = if i = j then diag i else 0) :
    blockDet S M = ∏ i ∈ S, diag i := by
  unfold blockDet
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm S)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
      Matrix.submatrix_apply]
    have hdiag : ∀ i : S, M i.val i.val = diag i.val := fun i => by
      simpa using hM i.val i.val le_rfl
    simp_rw [hdiag]
    exact Finset.prod_attach S diag
  · intro π _ hπ1
    have hne : (Finset.univ.filter fun i : S => π i ≠ i).Nonempty := by
      by_contra hempty
      apply hπ1
      apply Equiv.ext
      intro i
      by_contra hi
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun i : S => π i ≠ i) (fun i : S => key i.val) hne
    have hπi₀_ne : π i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hπi₀_mem : π i₀ ∈ Finset.univ.filter (fun i : S => π i ≠ i) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hπi₀_ne (π.injective h)⟩
    have hle : key (π i₀).val ≤ key i₀.val := hi₀_max (π i₀) hπi₀_mem
    have hne_val : (π i₀).val ≠ i₀.val := fun h => hπi₀_ne (Subtype.ext h)
    have hzero : M (π i₀).val i₀.val = 0 := by
      rw [hM (π i₀).val i₀.val hle, ite_eq_right_iff]
      intro h; exact (hne_val h).elim
    have hprod0 : (∏ i : S, M (π i).val i.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    simp only [Matrix.submatrix_apply, hprod0, mul_zero]
  · intro h1; exact (h1 (Finset.mem_univ 1)).elim

end BlockDet

section PlacesAndOrders

/-- Pullback of a place of `L₀` along a Galois automorphism `γ : L₀ ≃ₐ[F] L₀`. -/
def actPlace
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (γ : L₀ ≃ₐ[F] L₀) (w : GlobalFunctionFieldPlace k₀ L₀) :
    GlobalFunctionFieldPlace k₀ L₀ where
  valSubring := w.valSubring.comap γ.toRingHom
  ne_top := by
    intro htop
    apply w.ne_top
    rw [eq_top_iff]
    intro x _
    have hmem : γ.symm x ∈ w.valSubring.comap γ.toRingHom := by rw [htop]; trivial
    simpa using hmem
  isTrivialOn := by
    have : Finite k₀ := h₀.1
    infer_instance

set_option maxHeartbeats 1600000 in
/-- Every place `w₀` of `L₀` restricts to a DVR of `F` and equals `placeAbove h₀ v (V v) (hV v) γ`
for some `v : PlaceF F` and `γ : L₀ ≃ₐ[F] L₀`. -/
theorem exists_placeAbove_eq
    (p : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {L₀ : IntermediateField F (BF F)} [FiniteDimensional F L₀] [IsGalois F L₀]
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (V : PlaceF F → ValuationSubring (BF F))
    (hV : ∀ v, (V v).comap (algebraMap F (BF F)) = v.val)
    (w₀ : GlobalFunctionFieldPlace k₀ L₀) :
    ∃ (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀), placeAbove h₀ v (V v) (hV v) γ = w₀ := by
  classical
  obtain ⟨kF, _, _, _, hF⟩ := V4WTDU.exists_isGlobalFunctionField_const p F
  let v₀ : ValuationSubring F := w₀.valSubring.comap (algebraMap F L₀)
  -- Show `v₀ ≠ ⊤`: if `v₀ = ⊤`, every element of `L₀` (integral over `F`) would be integral over `w₀.valSubring`
  have hv₀_ne_top : v₀ ≠ ⊤ := by
    intro htop
    apply w₀.ne_top
    rw [eq_top_iff]
    intro x _
    have hint_F : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    obtain ⟨P, hP_monic, hP_root⟩ := hint_F
    -- Lift `P` to a monic polynomial over `w₀.valSubring` since `v₀ = ⊤`
    have hint_w : IsIntegral w₀.valSubring x := by
      refine ⟨P.map (RingHom.codRestrict (algebraMap F L₀) w₀.valSubring fun a => by
        have hmem : a ∈ v₀ := by rw [htop]; trivial
        exact hmem), hP_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap w₀.valSubring L₀).comp
          ((algebraMap F L₀).codRestrict w₀.valSubring fun a => by
            have hmem : a ∈ v₀ := by rw [htop]; trivial
            exact hmem) = algebraMap F L₀ := by
        ext a; rfl
      rw [hcomp]
      exact hP_root
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w₀.valSubring) (K := L₀)).mp hint_w
    exact hy ▸ y.property
  -- Show `v₀` is trivial on `kF` (since `kF` is finite!)
  have : Finite kF := hF.1
  let wF : GlobalFunctionFieldPlace kF F :=
    { valSubring := v₀
      ne_top := hv₀_ne_top
      isTrivialOn := inferInstance }
  obtain ⟨v, hv_val⟩ : ∃ v : PlaceF F, v.val = v₀ := ⟨⟨v₀, isDiscreteValuationRing wF hF⟩, rfl⟩
  refine ⟨v, ?_⟩
  -- Galois transitivity on places above `v` via weak approximation
  by_contra hnot
  push Not at hnot
  let Sv : Finset (GlobalFunctionFieldPlace k₀ L₀) :=
    Finset.univ.image fun γ : L₀ ≃ₐ[F] L₀ => placeAbove h₀ v (V v) (hV v) γ
  let Ow : Finset (GlobalFunctionFieldPlace k₀ L₀) :=
    Finset.univ.image fun γ : L₀ ≃ₐ[F] L₀ => actPlace h₀ γ w₀
  have hdisj : Disjoint Sv Ow := by
    rw [Finset.disjoint_left]
    intro w hwS hwO
    obtain ⟨γ₁, _, rfl⟩ := Finset.mem_image.mp hwS
    obtain ⟨γ₂, _, hγ2⟩ := Finset.mem_image.mp hwO
    apply hnot (γ₁ * γ₂⁻¹)
    apply GlobalFunctionFieldPlace.ext_valSubring
    ext x
    have h1 := congrArg (fun p : GlobalFunctionFieldPlace k₀ L₀ => (γ₂⁻¹ x) ∈ p.valSubring) hγ2
    change (γ₁ (γ₂⁻¹ x) : BF F) ∈ V v ↔ x ∈ w₀.valSubring
    have hL : γ₂⁻¹ x ∈ (placeAbove h₀ v (V v) (hV v) γ₁).valSubring ↔ (γ₁ (γ₂⁻¹ x) : BF F) ∈ V v :=
      Iff.rfl
    have hR : γ₂⁻¹ x ∈ (actPlace h₀ γ₂ w₀).valSubring ↔ x ∈ w₀.valSubring := by
      change γ₂ (γ₂⁻¹ x) ∈ w₀.valSubring ↔ x ∈ w₀.valSubring
      simp
    exact hL.symm.trans ((iff_of_eq h1.symm).trans hR)
  let S_all : Finset (GlobalFunctionFieldPlace k₀ L₀) := Sv ∪ Ow
  let P_all : ↥S_all → GlobalFunctionFieldPlace k₀ L₀ := Subtype.val
  -- Target local units: `1` on `Sv`, `π_w⁻¹` (valuation > 1) on `Ow`
  have hpick_target : ∀ w : ↥S_all, ∃ u : w.val.localFieldˣ,
      (w.val ∈ Sv → u ∈ localUnits w.val) ∧
      (w.val ∈ Ow → ordAt h₀ w.val u < 0) := by
    intro w
    by_cases hw : w.val ∈ Sv
    · refine ⟨1, fun _ => (localUnits w.val).one_mem, fun hO => (Finset.disjoint_left.mp hdisj hw hO).elim⟩
    · obtain ⟨π, hπ⟩ := exists_ordAt_one h₀ w.val
      refine ⟨π⁻¹, fun hS => (hw hS).elim, fun _ => ?_⟩
      have hinv : ordAt h₀ w.val π⁻¹ = -1 := by
        have h1 := ordAt_mul h₀ w.val π π⁻¹
        rw [mul_inv_cancel, ordAt_one, hπ] at h1
        omega
      omega
  choose target htarget using hpick_target
  -- Approximate `target` closely enough in `∏_{w ∈ S_all} w.localFieldˣ` by some `x : L₀ˣ`
  have hopen : ∀ w : ↥S_all, IsOpen {u : w.val.localFieldˣ | ordAt h₀ w.val u = ordAt h₀ w.val (target w)} := by
    intro w
    let U : Set w.val.localFieldˣ := (fun z => target w * z) '' (localUnits w.val : Set w.val.localFieldˣ)
    have hU_eq : {u : w.val.localFieldˣ | ordAt h₀ w.val u = ordAt h₀ w.val (target w)} = U := by
      ext u
      simp only [Set.mem_ofPred_eq, U, Set.mem_image, SetLike.mem_coe]
      constructor
      · intro hord
        refine ⟨(target w)⁻¹ * u, ?_, by simp⟩
        rw [← ordAt_eq_zero_iff h₀ w.val, ordAt_mul]
        have hinv : ordAt h₀ w.val (target w)⁻¹ = -ordAt h₀ w.val (target w) := by
          have h1 := ordAt_mul h₀ w.val (target w) (target w)⁻¹
          rw [mul_inv_cancel, ordAt_one] at h1; omega
        omega
      · rintro ⟨z, hz, rfl⟩
        rw [ordAt_mul, (ordAt_eq_zero_iff h₀ w.val z).mpr hz, add_zero]
    rw [hU_eq]
    have hloc_open : IsOpen (localUnits w.val : Set w.val.localFieldˣ) := localUnits_open w.val
    exact (Homeomorph.mulLeft (target w)).isOpenMap _ hloc_open
  let U_prod : Set (∀ w : ↥S_all, w.val.localFieldˣ) :=
    Set.pi Set.univ fun w => {u | ordAt h₀ w.val u = ordAt h₀ w.val (target w)}
  have hU_open : IsOpen U_prod := isOpen_set_pi Set.finite_univ fun w _ => hopen w
  have ht_mem : target ∈ U_prod := fun w _ => rfl
  have hdense := FunctionFieldWeakApproximation.dense_diagonalUnits P_all h₀ Subtype.val_injective target
  obtain ⟨_, ⟨hxU, x, rfl⟩⟩ := mem_closure_iff.mp hdense U_prod hU_open ht_mem
  -- Take norm `N = ∏ γ, γ x`
  let N_L : L₀ˣ := ∏ γ : L₀ ≃ₐ[F] L₀, Units.map γ.toRingHom.toMonoidHom x
  have hN_gal : ∀ τ : L₀ ≃ₐ[F] L₀, τ N_L.val = N_L.val := by
    intro τ
    have h1 : N_L.val = ∏ γ : L₀ ≃ₐ[F] L₀, γ x.val := by
      simp [N_L, Units.coe_prod]
    rw [h1, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun γ => rfl
  have hN_F : ∃ c : F, algebraMap F L₀ c = N_L.val := by
    have hmem : N_L.val ∈ IntermediateField.fixedField (⊤ : Subgroup (L₀ ≃ₐ[F] L₀)) :=
      fun τ => hN_gal τ.val
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  obtain ⟨c, hc⟩ := hN_F
  -- On one hand `N_L.val ∈ V v`, so `c ∈ v.val = v₀`, hence `N_L.val ∈ w₀.valSubring`
  have hN_mem_w0 : N_L.val ∈ w₀.valSubring := by
    have hc_mem_V : algebraMap F (BF F) c ∈ V v := by
      have h1 : algebraMap F (BF F) c = (N_L.val : BF F) := by
        rw [← hc]; rfl
      rw [h1]
      have hprod : (N_L.val : BF F) = ∏ γ : L₀ ≃ₐ[F] L₀, (γ x.val : BF F) := by
        simp [N_L, Units.coe_prod]
      rw [hprod]
      refine prod_mem fun γ _ => ?_
      let wγ : ↥S_all := ⟨placeAbove h₀ v (V v) (hV v) γ, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ γ))⟩
      have hord0 : ordAt h₀ wγ.val (Units.map (algebraMap L₀ wγ.val.localField).toMonoidHom x) = 0 := by
        have h2 := hxU wγ (Set.mem_univ wγ)
        have h3 := (ordAt_eq_zero_iff h₀ wγ.val (target wγ)).mpr
          ((htarget wγ).1 (Finset.mem_image_of_mem _ (Finset.mem_univ γ)))
        exact h2.trans h3
      have hmem_int := (ordAt_nonneg_iff h₀ wγ.val
        (Units.map (algebraMap L₀ wγ.val.localField).toMonoidHom x)).mp hord0.ge
      have hmem_sub : x.val ∈ wγ.val.valSubring := (wγ.val.mem_localIntegers_iff x.val).mp hmem_int
      exact hmem_sub
    have hc_v : c ∈ v.val := by
      have hc_comap : c ∈ (V v).comap (algebraMap F (BF F)) := hc_mem_V
      rwa [hV v] at hc_comap
    have hN_w : algebraMap F L₀ c ∈ w₀.valSubring := by
      rw [hv_val] at hc_v
      exact hc_v
    rwa [hc] at hN_w
  -- On the other hand, at `w₀`, `ordAt h₀ w₀ (N_L) = ∑ γ, ordAt h₀ (actPl γ w₀) x < 0`, contradicting `N_L ∈ w₀.valSubring`!
  have hord_N_nonneg : 0 ≤ ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom N_L) :=
    (ordAt_nonneg_iff h₀ w₀ _).mpr ((w₀.mem_localIntegers_iff N_L.val).mpr hN_mem_w0)
  have hord_N_neg : ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom N_L) < 0 := by
    have hprod_ord : ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom N_L) =
        ∑ γ : L₀ ≃ₐ[F] L₀, ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom
          (Units.map γ.toRingHom.toMonoidHom x)) := by
      simp only [N_L, map_prod]
      let φ : w₀.localFieldˣ →* Multiplicative ℤ :=
        { toFun := fun u => Multiplicative.ofAdd (ordAt h₀ w₀ u)
          map_one' := congrArg Multiplicative.ofAdd (ordAt_one h₀ w₀)
          map_mul' := fun u₁ u₂ => congrArg Multiplicative.ofAdd (ordAt_mul h₀ w₀ u₁ u₂) }
      have h1 := congrArg Multiplicative.toAdd
        (map_prod φ (fun γ : L₀ ≃ₐ[F] L₀ => Units.map (algebraMap L₀ w₀.localField).toMonoidHom
          (Units.map γ.toRingHom.toMonoidHom x)) Finset.univ)
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_prod, toAdd_ofAdd] at h1
      exact h1
    rw [hprod_ord]
    have hneg_each : ∀ γ : L₀ ≃ₐ[F] L₀,
        ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom
          (Units.map γ.toRingHom.toMonoidHom x)) < 0 := by
      intro γ
      -- Show `ordAt h₀ w₀ (γ x) < 0` using `actPlace h₀ γ w₀ ∈ Ow`
      let wγ : ↥S_all := ⟨actPlace h₀ γ w₀, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ γ))⟩
      have hord_wγ : ordAt h₀ wγ.val (Units.map (algebraMap L₀ wγ.val.localField).toMonoidHom x) < 0 := by
        have h2 : ordAt h₀ wγ.val (Units.map (algebraMap L₀ wγ.val.localField).toMonoidHom x) =
            ordAt h₀ wγ.val (target wγ) := hxU wγ (Set.mem_univ wγ)
        have h3 := (htarget wγ).2 (Finset.mem_image_of_mem _ (Finset.mem_univ γ))
        omega
      -- `ordAt h₀ w₀ (γ x) < 0 ↔ (γ x)⁻¹ has val < 1 in w₀ ↔ x⁻¹ has val < 1 in actPl γ w₀ ↔ ordAt h₀ (actPl γ w₀) x < 0`
      have hinv_pos : 0 < ordAt h₀ wγ.val (Units.map (algebraMap L₀ wγ.val.localField).toMonoidHom x⁻¹) := by
        have h1 := ordAt_mul h₀ wγ.val
          (Units.map (algebraMap L₀ wγ.val.localField).toMonoidHom x)
          (Units.map (algebraMap L₀ wγ.val.localField).toMonoidHom x⁻¹)
        rw [← map_mul, mul_inv_cancel, map_one, ordAt_one] at h1
        omega
      have hlt_wγ : wγ.val.valSubring.valuation x⁻¹.val < 1 := by
        have h1 := (ordAt_pos_iff h₀ wγ.val _).mp hinv_pos
        simpa [wγ.val.valuation_algebraMap] using h1
      have hnot_mem : x.val ∉ wγ.val.valSubring := by
        intro hm
        have hle : wγ.val.valSubring.valuation x.val ≤ 1 := (wγ.val.valSubring.valuation_le_one_iff _).mpr hm
        have hmul : wγ.val.valSubring.valuation x.val * wγ.val.valSubring.valuation x⁻¹.val = 1 := by
          rw [← map_mul]; change wγ.val.valSubring.valuation (x * x⁻¹).val = 1; rw [mul_inv_cancel, Units.val_one, map_one]
        have hlt1 : wγ.val.valSubring.valuation x.val * wγ.val.valSubring.valuation x⁻¹.val < 1 :=
          (mul_le_of_le_one_left zero_le hle).trans_lt hlt_wγ
        exact hlt1.ne hmul
      have hnot_mem_w0 : γ x.val ∉ w₀.valSubring := hnot_mem
      have hnot_nonneg : ¬ (0 ≤ ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom
          (Units.map γ.toRingHom.toMonoidHom x))) := by
        intro hge
        have hint := (ordAt_nonneg_iff h₀ w₀ _).mp hge
        exact hnot_mem_w0 ((w₀.mem_localIntegers_iff (γ x.val)).mp hint)
      omega
    calc ∑ γ : L₀ ≃ₐ[F] L₀, ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom
            (Units.map γ.toRingHom.toMonoidHom x))
        < ∑ _γ : L₀ ≃ₐ[F] L₀, (0 : ℤ) :=
          Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_univ 1⟩ fun γ _ => hneg_each γ
      _ = 0 := by simp
  omega

lemma exists_L0_val_eq
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    (V : ValuationSubring (BF F))
    (u : (Ev V)ˣ)
    (hu : u.val ∈ closure (Set.range fun y : L₀ => incV V y.val)) :
    ∃ a : L₀ˣ, Valued.v (R := Ev V) (incV V a.val.val) = Valued.v (R := Ev V) u.val := by
  have hu_ne : Valued.v (R := Ev V) u.val ≠ 0 := by simp [u.ne_zero]
  obtain ⟨_, ha_val, a₀, rfl⟩ :=
    mem_closure_iff_nhds.mp hu {y : Ev V | Valued.v (R := Ev V) y = Valued.v (R := Ev V) u.val}
      (Valued.locally_const hu_ne)
  have ha_ne : a₀ ≠ 0 := by
    intro h0
    rw [h0] at ha_val
    change Valued.v (R := Ev V) (incV V 0) = _ at ha_val
    rw [show incV V 0 = 0 from map_zero (LB4.inc V), map_zero] at ha_val
    exact hu_ne ha_val.symm
  exact ⟨Units.mk0 a₀ ha_ne, ha_val⟩

/-- Valuation order on `u : (Ev (V v))ˣ` lying in `closure (coeV (V v) '' L₀)`,
agreeing with `ordAt h₀ (placeAbove h₀ v (V v) (hV v) 1)` on `L₀ˣ`. -/
lemma exists_ordAtL0
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    (u : (Ev V)ˣ)
    (hu : u.val ∈ closure (Set.range fun y : L₀ => incV V y.val)) :
    ∃! m : ℤ, ∀ a : L₀ˣ, Valued.v (R := Ev V) (incV V a.val.val) = Valued.v (R := Ev V) u.val →
      ordAt h₀ (placeAbove h₀ v V hV 1) (Units.map (algebraMap L₀ _).toMonoidHom a) = m := by
  let w₁ := placeAbove h₀ v V hV 1
  have hu_pos : 0 < Valued.v (R := Ev V) u.val := by
    simp [pos_iff_ne_zero, u.ne_zero]
  obtain ⟨aU, ha_val⟩ := exists_L0_val_eq V u hu
  let m₀ : ℤ := ordAt h₀ w₁ (Units.map (algebraMap L₀ w₁.localField).toMonoidHom aU)
  refine ⟨m₀, ?_, ?_⟩
  · intro a ha
    have hquot_val : Valued.v (R := Ev V) (incV V (a * aU⁻¹).val.val) = 1 := by
      change Valued.v (R := Ev V) (LB4.inc V (a.val.val * (aU⁻¹).val.val)) = 1
      rw [map_mul, map_mul]
      have hinv : Valued.v (R := Ev V) (LB4.inc V (aU⁻¹).val.val) = (Valued.v (R := Ev V) (incV V aU.val.val))⁻¹ := by
        have h1 : (aU⁻¹).val.val = (aU.val.val)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          have hmul : ((aU⁻¹).val : BF F) * (aU.val : BF F) = (((aU⁻¹ * aU).val : L₀) : BF F) := rfl
          rw [hmul, inv_mul_cancel, Units.val_one]; rfl
        rw [h1, map_inv₀, map_inv₀]; rfl
      change Valued.v (R := Ev V) (incV V a.val.val) * Valued.v (R := Ev V) (LB4.inc V (aU⁻¹).val.val) = 1
      rw [hinv, ha, ha_val, mul_inv_cancel₀ hu_pos.ne']
    have hquot_mem : (a * aU⁻¹).val ∈ w₁.valSubring ∧ (a * aU⁻¹)⁻¹.val ∈ w₁.valSubring := by
      constructor
      · change ((a * aU⁻¹).val : BF F) ∈ V
        rw [← V.valuation_le_one_iff, ← LB4.val_inc V, show LB4.inc V _ = incV V _ from rfl, hquot_val]
      · change (((a * aU⁻¹)⁻¹).val : BF F) ∈ V
        rw [← V.valuation_le_one_iff, ← LB4.val_inc V]
        have hinv2 : (((a * aU⁻¹)⁻¹).val : BF F) = (((a * aU⁻¹).val : BF F))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          have h1 : (((a * aU⁻¹)⁻¹).val : BF F) * (((a * aU⁻¹).val : BF F)) =
              ((((a * aU⁻¹)⁻¹ * (a * aU⁻¹)).val : L₀) : BF F) := rfl
          rw [h1, inv_mul_cancel, Units.val_one]
          rfl
        rw [hinv2, map_inv₀, map_inv₀, show LB4.inc V _ = incV V _ from rfl, hquot_val, inv_one]
    have hord_zero : ordAt h₀ w₁ (Units.map (algebraMap L₀ w₁.localField).toMonoidHom (a * aU⁻¹)) = 0 := by
      rw [ordAt_eq_zero_iff h₀ w₁]
      exact ⟨(w₁.mem_localIntegers_iff _).mpr hquot_mem.1, (w₁.mem_localIntegers_iff _).mpr hquot_mem.2⟩
    rw [map_mul, ordAt_mul] at hord_zero
    have hinv_ord : ordAt h₀ w₁ (Units.map (algebraMap L₀ w₁.localField).toMonoidHom aU⁻¹) = -m₀ := by
      have h1 := ordAt_mul h₀ w₁
        (Units.map (algebraMap L₀ w₁.localField).toMonoidHom aU)
        (Units.map (algebraMap L₀ w₁.localField).toMonoidHom aU⁻¹)
      rw [← map_mul, mul_inv_cancel, map_one, ordAt_one] at h1
      dsimp only [w₁, m₀] at *
      omega
    dsimp only [w₁, m₀] at *
    omega
  · intro m hm
    exact (hm aU ha_val).symm

/-- Order of a nonzero element `u ∈ closure (incV V '' L₀)` at `placeAbove h₀ v V hV 1`. -/
def ordAtL0
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    (u : (Ev V)ˣ)
    (hu : u.val ∈ closure (Set.range fun y : L₀ => incV V y.val)) : ℤ :=
  (exists_ordAtL0 h₀ v V hV u hu).choose

lemma ordAtL0_spec
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    (u : (Ev V)ˣ)
    (hu : u.val ∈ closure (Set.range fun y : L₀ => incV V y.val))
    (a : L₀ˣ) (ha : Valued.v (R := Ev V) (incV V a.val.val) = Valued.v (R := Ev V) u.val) :
    ordAt h₀ (placeAbove h₀ v V hV 1) (Units.map (algebraMap L₀ _).toMonoidHom a) =
      ordAtL0 h₀ v V hV u hu :=
  (exists_ordAtL0 h₀ v V hV u hu).choose_spec.1 a ha

lemma ordAtL0_inc
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    (a : L₀ˣ)
    (hu : (Units.map (LB4.inc V).toMonoidHom (Units.map L₀.val.toRingHom.toMonoidHom a)).val ∈
      closure (Set.range fun y : L₀ => incV V y.val)) :
    ordAtL0 h₀ v V hV (Units.map (LB4.inc V).toMonoidHom (Units.map L₀.val.toRingHom.toMonoidHom a)) hu =
      ordAt h₀ (placeAbove h₀ v V hV 1) (Units.map (algebraMap L₀ _).toMonoidHom a) :=
  (ordAtL0_spec h₀ v V hV _ hu a rfl).symm

lemma ordAtL0_eq_of_val_eq
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    {u₁ u₂ : (Ev V)ˣ}
    (hu₁ : u₁.val ∈ closure (Set.range fun y : L₀ => incV V y.val))
    (hu₂ : u₂.val ∈ closure (Set.range fun y : L₀ => incV V y.val))
    (hval : Valued.v (R := Ev V) u₁.val = Valued.v (R := Ev V) u₂.val) :
    ordAtL0 h₀ v V hV u₁ hu₁ = ordAtL0 h₀ v V hV u₂ hu₂ := by
  obtain ⟨aU, ha_val⟩ := exists_L0_val_eq V u₁ hu₁
  rw [← ordAtL0_spec h₀ v V hV u₁ hu₁ aU ha_val,
      ← ordAtL0_spec h₀ v V hV u₂ hu₂ aU (ha_val.trans hval)]

lemma ordAtL0_mul
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    {u₁ u₂ : (Ev V)ˣ}
    (hu₁ : u₁.val ∈ closure (Set.range fun y : L₀ => incV V y.val))
    (hu₂ : u₂.val ∈ closure (Set.range fun y : L₀ => incV V y.val))
    (hu₁₂ : (u₁ * u₂).val ∈ closure (Set.range fun y : L₀ => incV V y.val)) :
    ordAtL0 h₀ v V hV (u₁ * u₂) hu₁₂ = ordAtL0 h₀ v V hV u₁ hu₁ + ordAtL0 h₀ v V hV u₂ hu₂ := by
  obtain ⟨a₁, ha₁⟩ := exists_L0_val_eq V u₁ hu₁
  obtain ⟨a₂, ha₂⟩ := exists_L0_val_eq V u₂ hu₂
  have ha₁₂ : Valued.v (R := Ev V) (incV V (a₁ * a₂).val.val) = Valued.v (R := Ev V) (u₁ * u₂).val := by
    change Valued.v (R := Ev V) (LB4.inc V (a₁.val.val * a₂.val.val)) = _
    rw [map_mul, map_mul, Units.val_mul, map_mul]
    exact congrArg₂ (· * ·) ha₁ ha₂
  rw [← ordAtL0_spec h₀ v V hV (u₁ * u₂) hu₁₂ (a₁ * a₂) ha₁₂,
      ← ordAtL0_spec h₀ v V hV u₁ hu₁ a₁ ha₁,
      ← ordAtL0_spec h₀ v V hV u₂ hu₂ a₂ ha₂,
      map_mul, ordAt_mul]

lemma ordAtL0_eq_zero_iff
    {F : Type} [Field F]
    {L₀ : IntermediateField F (BF F)}
    {k₀ : Type} [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    {u : (Ev V)ˣ}
    (hu : u.val ∈ closure (Set.range fun y : L₀ => incV V y.val)) :
    ordAtL0 h₀ v V hV u hu = 0 ↔ Valued.v (R := Ev V) u.val = 1 := by
  have h1_mem : (1 : (Ev V)ˣ).val ∈ closure (Set.range fun y : L₀ => incV V y.val) :=
    subset_closure ⟨1, by change incV V 1 = 1; exact map_one (LB4.inc V)⟩
  have h1_ord : ordAtL0 h₀ v V hV 1 h1_mem = 0 := by
    have h := ordAtL0_spec h₀ v V hV 1 h1_mem 1 (by
      change Valued.v (R := Ev V) (LB4.inc V 1) = Valued.v (R := Ev V) 1
      rw [map_one])
    simpa [ordAt_one] using h.symm
  constructor
  · intro h0
    obtain ⟨aU, hv⟩ := exists_L0_val_eq V u hu
    have hord_a := (ordAtL0_spec h₀ v V hV u hu aU hv).trans h0
    have hloc := (ordAt_eq_zero_iff h₀ (placeAbove h₀ v V hV 1) _).mp hord_a
    have hmem1 : (aU.val : BF F) ∈ V := ((placeAbove h₀ v V hV 1).mem_localIntegers_iff aU.val).mp hloc.1
    have hmem2 : ((aU⁻¹).val : BF F) ∈ V := ((placeAbove h₀ v V hV 1).mem_localIntegers_iff aU⁻¹.val).mp hloc.2
    rw [← hv]
    change Valued.v (R := Ev V) (LB4.inc V (aU.val : BF F)) = 1
    rw [LB4.val_inc V]
    have hle1 : V.valuation (aU.val : BF F) ≤ 1 := (V.valuation_le_one_iff _).mpr hmem1
    have hle2 : V.valuation ((aU⁻¹).val : BF F) ≤ 1 := (V.valuation_le_one_iff _).mpr hmem2
    have hinv : ((aU⁻¹).val : BF F) = ((aU.val : BF F))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have hmul : ((aU⁻¹).val : BF F) * (aU.val : BF F) = (((aU⁻¹ * aU).val : L₀) : BF F) := rfl
      rw [hmul, inv_mul_cancel, Units.val_one]; rfl
    have haU_ne : (aU.val : BF F) ≠ 0 := by
      intro h'; exact aU.ne_zero (Subtype.ext h')
    rw [hinv, map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, haU_ne])] at hle2
    exact le_antisymm hle1 hle2
  · intro hval
    rw [ordAtL0_eq_of_val_eq h₀ v V hV hu h1_mem (hval.trans (map_one _).symm), h1_ord]

end PlacesAndOrders

end
end V4ICCDL
