import Mathlib
import Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient
import Conjectures.EdgePublic.HcUnitCharacterOrbitDistributions
import Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.Characters
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.HaarLinear
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.GroupHaar
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.OrbitMeasure
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.FourierTransform

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix Classical

namespace HcNilCoadj

section MainHelpers

lemma nilpotent_pow_eq_zero {F : Type} [Field F] {a : ℕ} {X : Mat F a}
    (hX : IsNilpotent X) : X ^ a = 0 := by
  let L : Module.End F (Fin a → F) := Matrix.toLinAlgEquiv' X
  have hL : IsNilpotent L := hX.map Matrix.toLinAlgEquiv'
  suffices hLa : L ^ a = 0 by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow, map_zero]
    exact hLa
  by_contra hne
  have hmono : ∀ k : ℕ, LinearMap.ker (L ^ k) ≤ LinearMap.ker (L ^ (k + 1)) := by
    intro k v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
  have hstrict : ∀ k : ℕ, k < a → LinearMap.ker (L ^ k) < LinearMap.ker (L ^ (k + 1)) := by
    intro k hk
    refine lt_of_le_of_ne (hmono k) ?_
    intro heq
    have hstab : ∀ m : ℕ, LinearMap.ker (L ^ (k + m)) = LinearMap.ker (L ^ k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        apply le_antisymm
        · intro v hv
          rw [← ih, LinearMap.mem_ker]
          have h1 : (L ^ (k + 1)) ((L ^ m) v) = 0 := by
            rw [← mul_apply_eq_comp, ← pow_add, show k + 1 + m = k + (m + 1) by omega]
            exact hv
          have h2 : (L ^ m) v ∈ LinearMap.ker (L ^ k) := heq.symm ▸ h1
          rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add] at h2
          exact h2
        · exact ih ▸ hmono (k + m)
    obtain ⟨n, hn⟩ := hL
    have hkn : L ^ (k + n) = 0 := by rw [pow_add, hn, mul_zero]
    have htop : LinearMap.ker (L ^ k) = ⊤ := by
      rw [← hstab n, hkn, LinearMap.ker_zero]
    have hLk : L ^ k = 0 := LinearMap.ker_eq_top.mp htop
    have hLa : L ^ a = 0 := by
      have hsplit : L ^ a = L ^ (a - k) * L ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
      rw [hsplit, hLk, mul_zero]
    exact hne hLa
  have hrank : ∀ k : ℕ, k ≤ a → k ≤ Module.finrank F (LinearMap.ker (L ^ k)) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 : k ≤ Module.finrank F (LinearMap.ker (L ^ k)) := ih (by omega)
      have h2 : Module.finrank F (LinearMap.ker (L ^ k)) <
          Module.finrank F (LinearMap.ker (L ^ (k + 1))) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      omega
  have htop : LinearMap.ker (L ^ a) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle : Module.finrank F (LinearMap.ker (L ^ a)) ≤ Module.finrank F (Fin a → F) :=
      Submodule.finrank_le _
    have hge : a ≤ Module.finrank F (LinearMap.ker (L ^ a)) := hrank a le_rfl
    have hdim : Module.finrank F (Fin a → F) = a := by simp
    omega
  exact hne (LinearMap.ker_eq_top.mp htop)

/-- Diagonal matrix `diag(u, 1, ..., 1)` in `GL_a(F)`. -/
def diagUnit {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (u : Fˣ) : (Mat F a)ˣ where
  val := Matrix.diagonal fun i : Fin a => if i = ⟨0, ha⟩ then (u : F) else 1
  inv := Matrix.diagonal fun i : Fin a => if i = ⟨0, ha⟩ then (↑u⁻¹ : F) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    split_ifs <;> simp

lemma diagUnit_det {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (u : Fˣ) :
    Matrix.det (diagUnit a ha u : Mat F a) = (u : F) := by
  change Matrix.det (Matrix.diagonal _) = (u : F)
  rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, ha⟩]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma diagUnit_glDet {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (u : Fˣ) :
    Matrix.GeneralLinearGroup.det (diagUnit a ha u) = u := by
  apply Units.ext
  exact diagUnit_det a ha u

lemma diagUnit_one {F : Type} [Field F] (a : ℕ) (ha : 0 < a) :
    diagUnit (F := F) a ha 1 = 1 := by
  apply Units.ext; ext i j
  change Matrix.diagonal (fun k : Fin a => if k = ⟨0, ha⟩ then (1 : F) else 1) i j = (1 : Mat F a) i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

lemma diagUnit_mul {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (u v : Fˣ) :
    diagUnit a ha (u * v) = diagUnit a ha u * diagUnit a ha v := by
  apply Units.ext
  change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

lemma diagUnit_inv {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (u : Fˣ) :
    diagUnit a ha u⁻¹ = (diagUnit a ha u)⁻¹ := by
  apply Units.ext; rfl

lemma continuous_diagUnit {F : Type} [NontriviallyNormedField F] (a : ℕ) (ha : 0 < a) :
    Continuous (diagUnit (F := F) a ha) := by
  rw [Units.isInducing_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun u : Fˣ => Matrix.diagonal (fun k : Fin a => if k = ⟨0, ha⟩ then (u : F) else 1) i j)
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = ⟨0, ha⟩
      · simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte]; exact Units.continuous_val
      · simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte]; exact continuous_const
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  · refine MulOpposite.continuous_op.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    change Continuous (fun u : Fˣ => Matrix.diagonal (fun k : Fin a => if k = ⟨0, ha⟩ then (↑u⁻¹ : F) else 1) i j)
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = ⟨0, ha⟩
      · simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte]; exact Units.continuous_val.comp continuous_inv
      · simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte]; exact continuous_const
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const

lemma AdMat_diagUnit_apply {F : Type} [NontriviallyNormedField F] (a : ℕ) (ha : 0 < a) (u : Fˣ)
    (X : Mat F a) (i k : Fin a) :
    AdMat (diagUnit a ha u) X i k =
      (if i = ⟨0, ha⟩ then (u : F) else 1) * X i k * (if k = ⟨0, ha⟩ then (↑u⁻¹ : F) else 1) := by
  change (Matrix.diagonal (fun r : Fin a => if r = ⟨0, ha⟩ then (u : F) else 1) * X *
    Matrix.diagonal (fun r : Fin a => if r = ⟨0, ha⟩ then (↑u⁻¹ : F) else 1)) i k = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Entrywise weight for `AdMat (diagUnit a ha u)` on coordinates `IdxE a i₀`. -/
def diagWeight {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (i₀ : Fin a) (u : Fˣ) (p : IdxE a i₀) : Fˣ :=
  (if p.1.1 = ⟨0, ha⟩ then u else 1) * (if p.1.2 = ⟨0, ha⟩ then u⁻¹ else 1)

lemma diagWeight_one {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (i₀ : Fin a) (p : IdxE a i₀) :
    diagWeight (F := F) a ha i₀ 1 p = 1 := by
  simp [diagWeight]

lemma diagWeight_mul {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (i₀ : Fin a) (u v : Fˣ)
    (p : IdxE a i₀) :
    diagWeight a ha i₀ (u * v) p = diagWeight a ha i₀ u p * diagWeight a ha i₀ v p := by
  simp only [diagWeight, mul_inv]
  split_ifs <;> simp [mul_assoc, mul_comm]

lemma diagWeight_inv {F : Type} [Field F] (a : ℕ) (ha : 0 < a) (i₀ : Fin a) (u : Fˣ)
    (p : IdxE a i₀) :
    diagWeight a ha i₀ u⁻¹ p = (diagWeight a ha i₀ u p)⁻¹ := by
  simp only [diagWeight, mul_inv_rev, inv_inv]
  split_ifs <;> simp

lemma diagWeight_norm_eq_one {F : Type} [NontriviallyNormedField F] (a : ℕ) (ha : 0 < a)
    (i₀ : Fin a) (u : unitSub F) (p : IdxE a i₀) :
    ‖(diagWeight a ha i₀ u.1 p : F)‖ = 1 := by
  have hu : ‖(u.1 : F)‖ = 1 := u.2
  simp only [diagWeight, Units.val_mul, norm_mul]
  split_ifs <;> simp [hu]

lemma diagWeight_sub_one_norm_le {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    (a : ℕ) (ha : 0 < a) (i₀ : Fin a) {π : F} {k : ℕ} (u : unitSub F) (hu : u ∈ congSub π k)
    (p : IdxE a i₀) :
    ‖(diagWeight a ha i₀ u.1 p : F) - 1‖ ≤ ‖π‖ ^ k := by
  have hui : u⁻¹ ∈ congSub π k := (congSub π k).inv_mem hu
  have hu' : ‖(u.1 : F) - 1‖ ≤ ‖π‖ ^ k := hu
  have hui' : ‖(↑u.1⁻¹ : F) - 1‖ ≤ ‖π‖ ^ k := hui
  simp only [diagWeight]
  split_ifs
  · simp [pow_nonneg (norm_nonneg π)]
  · simpa using hu'
  · simpa using hui'
  · simp [pow_nonneg (norm_nonneg π)]

/-- Coordinate quotient map `jCoord : Mat F a →L[F] (IdxE a i₀ → F)`. -/
def jCoord {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) :
    Mat F a →L[F] (IdxE a i₀ → F) where
  toFun X p := if p.1.1 = p.1.2 then X p.1.1 p.1.2 - X i₀ i₀ else X p.1.1 p.1.2
  map_add' X Y := by
    funext p
    by_cases h : p.1.1 = p.1.2 <;> simp [h, sub_add_sub_comm]
  map_smul' c X := by
    funext p
    by_cases h : p.1.1 = p.1.2 <;> simp [h, mul_sub]
  cont := by
    refine continuous_pi fun p => ?_
    by_cases h : p.1.1 = p.1.2
    · simp only [h, ↓reduceIte]
      exact ((continuous_apply p.1.2).comp (continuous_apply p.1.2 : Continuous (fun X : Mat F a => X p.1.2))).sub
        ((continuous_apply i₀).comp (continuous_apply i₀ : Continuous (fun X : Mat F a => X i₀)))
    · simp only [h, ↓reduceIte]
      exact (continuous_apply p.1.2).comp (continuous_apply p.1.1 : Continuous (fun X : Mat F a => X p.1.1))

/-- Section `sCoord : (IdxE a i₀ → F) →L[F] Mat F a` of `jCoord`. -/
def sCoord {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) :
    (IdxE a i₀ → F) →L[F] Mat F a where
  toFun v := Matrix.of fun i k => if h : (i, k) = (i₀, i₀) then 0 else v ⟨(i, k), h⟩
  map_add' u v := by
    ext i k
    by_cases h : (i, k) = (i₀, i₀)
    · simp only [Matrix.add_apply, Matrix.of_apply, h, ↓reduceDIte, add_zero]
    · simp only [Matrix.add_apply, Matrix.of_apply, h, ↓reduceDIte, Pi.add_apply]
  map_smul' c v := by
    ext i k
    by_cases h : (i, k) = (i₀, i₀)
    · simp only [Matrix.smul_apply, Matrix.of_apply, h, ↓reduceDIte, smul_zero, RingHom.id_apply]
    · simp only [Matrix.smul_apply, Matrix.of_apply, h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
  cont := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    change Continuous (fun v : IdxE a i₀ → F => if h : (i, k) = (i₀, i₀) then (0 : F) else v ⟨(i, k), h⟩)
    by_cases h : (i, k) = (i₀, i₀)
    · simp only [h, ↓reduceDIte]; exact continuous_const
    · simp only [h, ↓reduceDIte]; exact continuous_apply (⟨(i, k), h⟩ : IdxE a i₀)

lemma jCoord_sCoord {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a)
    (v : IdxE a i₀ → F) : jCoord i₀ (sCoord i₀ v) = v := by
  funext p
  have hp : (p.1.1, p.1.2) ≠ (i₀, i₀) := p.2
  have h0 : sCoord i₀ v i₀ i₀ = 0 := by simp [sCoord]
  have hpval : sCoord i₀ v p.1.1 p.1.2 = v p := by
    change (if h : (p.1.1, p.1.2) = (i₀, i₀) then 0 else v ⟨(p.1.1, p.1.2), h⟩) = v p
    simp only [hp, ↓reduceDIte]
  change (if p.1.1 = p.1.2 then sCoord i₀ v p.1.1 p.1.2 - sCoord i₀ v i₀ i₀ else sCoord i₀ v p.1.1 p.1.2) = v p
  rw [h0, hpval, sub_zero, ite_self]

lemma surjective_jCoord {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) :
    Function.Surjective (jCoord (F := F) i₀) := fun v => ⟨sCoord i₀ v, jCoord_sCoord i₀ v⟩

lemma ker_jCoord {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) :
    (jCoord (F := F) i₀).ker = Submodule.span F ({(1 : Mat F a)} : Set (Mat F a)) := by
  ext X
  change jCoord i₀ X = 0 ↔ X ∈ Submodule.span F ({(1 : Mat F a)} : Set (Mat F a))
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hX
    refine ⟨X i₀ i₀, ?_⟩
    ext i k
    by_cases h0 : (i, k) = (i₀, i₀)
    · have hi : i = i₀ := congr_arg Prod.fst h0
      have hk : k = i₀ := congr_arg Prod.snd h0
      rw [hi, hk]; simp
    · have hp := congr_fun hX ⟨(i, k), h0⟩
      change (if i = k then X i k - X i₀ i₀ else X i k) = 0 at hp
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, sub_eq_zero] at hp
        simp [hp]
      · simp only [hik, ↓reduceIte] at hp
        simp [hik, hp]
  · rintro ⟨c, rfl⟩
    funext p
    change (if p.1.1 = p.1.2 then (c • (1 : Mat F a)) p.1.1 p.1.2 - (c • (1 : Mat F a)) i₀ i₀
      else (c • (1 : Mat F a)) p.1.1 p.1.2) = 0
    split_ifs with h
    · rw [h]; simp
    · simp [h]

lemma jCoord_one {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) :
    jCoord (F := F) i₀ (1 : Mat F a) = 0 := by
  funext p
  change (if p.1.1 = p.1.2 then (1 : Mat F a) p.1.1 p.1.2 - (1 : Mat F a) i₀ i₀
    else (1 : Mat F a) p.1.1 p.1.2) = 0
  split_ifs with h
  · rw [h]; simp
  · simp [h]

lemma sCoord_jCoord_eq {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) (X : Mat F a) :
    sCoord i₀ (jCoord i₀ X) = X - X i₀ i₀ • (1 : Mat F a) := by
  ext i k
  change (if h : (i, k) = (i₀, i₀) then 0 else jCoord i₀ X ⟨(i, k), h⟩) =
    X i k - (X i₀ i₀ • (1 : Mat F a)) i k
  by_cases h0 : (i, k) = (i₀, i₀)
  · simp only [h0, ↓reduceDIte]
    have hi : i = i₀ := congr_arg Prod.fst h0
    have hk : k = i₀ := congr_arg Prod.snd h0
    rw [hi, hk]; simp
  · simp only [h0, ↓reduceDIte]
    change (if i = k then X i k - X i₀ i₀ else X i k) = X i k - (X i₀ i₀ • (1 : Mat F a)) i k
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]

/-- Induced adjoint action `ACoord` of `GL_a(F)` on `IdxE a i₀ → F`. -/
def ACoord {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) (g : (Mat F a)ˣ) :
    (IdxE a i₀ → F) ≃L[F] (IdxE a i₀ → F) where
  toFun v := jCoord i₀ (AdMat g (sCoord i₀ v))
  invFun v := jCoord i₀ (AdMat g⁻¹ (sCoord i₀ v))
  map_add' u v := by
    simp only [map_add, AdMat, mul_add, add_mul]
  map_smul' c v := by
    simp only [map_smul, AdMat, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv v := by
    dsimp only
    have h1 : sCoord i₀ (jCoord i₀ (AdMat g (sCoord i₀ v))) =
        AdMat g (sCoord i₀ v) - (AdMat g (sCoord i₀ v) i₀ i₀) • (1 : Mat F a) :=
      sCoord_jCoord_eq i₀ _
    rw [h1]
    have h2 : AdMat g⁻¹ (AdMat g (sCoord i₀ v) - (AdMat g (sCoord i₀ v) i₀ i₀) • (1 : Mat F a)) =
        sCoord i₀ v - (AdMat g (sCoord i₀ v) i₀ i₀) • (1 : Mat F a) := by
      simp [AdMat, mul_sub, sub_mul, mul_assoc]
    rw [h2, map_sub, map_smul, jCoord_sCoord, jCoord_one, smul_zero, sub_zero]
  right_inv v := by
    dsimp only
    have h1 : sCoord i₀ (jCoord i₀ (AdMat g⁻¹ (sCoord i₀ v))) =
        AdMat g⁻¹ (sCoord i₀ v) - (AdMat g⁻¹ (sCoord i₀ v) i₀ i₀) • (1 : Mat F a) :=
      sCoord_jCoord_eq i₀ _
    rw [h1]
    have h2 : AdMat g (AdMat g⁻¹ (sCoord i₀ v) - (AdMat g⁻¹ (sCoord i₀ v) i₀ i₀) • (1 : Mat F a)) =
        sCoord i₀ v - (AdMat g⁻¹ (sCoord i₀ v) i₀ i₀) • (1 : Mat F a) := by
      simp [AdMat, mul_sub, sub_mul, mul_assoc]
    rw [h2, map_sub, map_smul, jCoord_sCoord, jCoord_one, smul_zero, sub_zero]
  continuous_toFun := (jCoord i₀).continuous.comp
    (((continuous_const.mul (sCoord i₀).continuous).mul continuous_const))
  continuous_invFun := (jCoord i₀).continuous.comp
    (((continuous_const.mul (sCoord i₀).continuous).mul continuous_const))

lemma ACoord_jCoord {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a)
    (g : (Mat F a)ˣ) (X : Mat F a) :
    ACoord i₀ g (jCoord i₀ X) = jCoord i₀ (AdMat g X) := by
  change jCoord i₀ (AdMat g (sCoord i₀ (jCoord i₀ X))) = jCoord i₀ (AdMat g X)
  rw [sCoord_jCoord_eq]
  have h : AdMat g (X - X i₀ i₀ • (1 : Mat F a)) = AdMat g X - X i₀ i₀ • (1 : Mat F a) := by
    simp [AdMat, mul_sub, sub_mul, mul_assoc]
  rw [h, map_sub, map_smul, jCoord_one, smul_zero, sub_zero]

lemma ACoord_one {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a) (v : IdxE a i₀ → F) :
    ACoord i₀ 1 v = v := by
  rw [← jCoord_sCoord i₀ v, ACoord_jCoord]; simp [AdMat]

lemma ACoord_mul {F : Type} [NontriviallyNormedField F] {a : ℕ} (i₀ : Fin a)
    (g₁ g₂ : (Mat F a)ˣ) (v : IdxE a i₀ → F) :
    ACoord i₀ (g₁ * g₂) v = ACoord i₀ g₁ (ACoord i₀ g₂ v) := by
  rw [← jCoord_sCoord i₀ v, ACoord_jCoord, ACoord_jCoord, ACoord_jCoord]
  simp [AdMat, mul_assoc]

lemma ACoord_diagUnit {F : Type} [NontriviallyNormedField F] {a : ℕ} (ha : 0 < a) (i₀ : Fin a)
    (u : Fˣ) (v : IdxE a i₀ → F) (p : IdxE a i₀) :
    ACoord i₀ (diagUnit a ha u) v p = (diagWeight a ha i₀ u p : F) * v p := by
  change jCoord i₀ (AdMat (diagUnit a ha u) (sCoord i₀ v)) p = _
  have hdiag0 : AdMat (diagUnit a ha u) (sCoord i₀ v) i₀ i₀ = 0 := by
    rw [AdMat_diagUnit_apply]
    simp [sCoord]
  have hval : AdMat (diagUnit a ha u) (sCoord i₀ v) p.1.1 p.1.2 = (diagWeight a ha i₀ u p : F) * v p := by
    rw [AdMat_diagUnit_apply]
    have hsp : (sCoord i₀ v) p.1.1 p.1.2 = v p := by
      change (if h : (p.1.1, p.1.2) = (i₀, i₀) then 0 else v ⟨(p.1.1, p.1.2), h⟩) = v p
      have hp : (p.1.1, p.1.2) ≠ (i₀, i₀) := p.2
      simp only [hp, ↓reduceDIte]
    rw [hsp]
    simp only [diagWeight, Units.val_mul]
    split_ifs <;> (try simp only [Units.val_one]) <;> ring
  change (if p.1.1 = p.1.2 then AdMat (diagUnit a ha u) (sCoord i₀ v) p.1.1 p.1.2 -
      AdMat (diagUnit a ha u) (sCoord i₀ v) i₀ i₀
    else AdMat (diagUnit a ha u) (sCoord i₀ v) p.1.1 p.1.2) = _
  rw [hdiag0, hval, sub_zero, ite_self]

/-- Wrapper around `unitSub F` with no preexisting `SMul` on `IdxE a i₀ → F`. -/
def KGrp (F : Type) [NontriviallyNormedField F] : Type := unitSub F

instance instGroupKGrp (F : Type) [NontriviallyNormedField F] : Group (KGrp F) :=
  inferInstanceAs (Group (unitSub F))

instance instTopologicalSpaceKGrp (F : Type) [NontriviallyNormedField F] :
    TopologicalSpace (KGrp F) :=
  inferInstanceAs (TopologicalSpace (unitSub F))

instance instIsTopologicalGroupKGrp (F : Type) [NontriviallyNormedField F] :
    IsTopologicalGroup (KGrp F) :=
  inferInstanceAs (IsTopologicalGroup (unitSub F))

instance instT2SpaceKGrp (F : Type) [NontriviallyNormedField F] : T2Space (KGrp F) :=
  inferInstanceAs (T2Space (unitSub F))

/-- Special linear subgroup `SL_a(F)` inside `GL_a(F)`. -/
def slSub (F : Type) [Field F] (a : ℕ) : Subgroup (Mat F a)ˣ where
  carrier := {g | Matrix.det (g : Mat F a) = 1}
  mul_mem' := fun {g₁ g₂} h₁ h₂ => by
    change Matrix.det ((g₁ : Mat F a) * (g₂ : Mat F a)) = 1
    rw [Matrix.det_mul, h₁, h₂, mul_one]
  one_mem' := by change Matrix.det (1 : Mat F a) = 1; exact Matrix.det_one
  inv_mem' := fun {g} hg => by
    change Matrix.det (↑g⁻¹ : Mat F a) = 1
    have h : Matrix.det ((g : Mat F a) * (↑g⁻¹ : Mat F a)) = 1 := by simp
    rw [Matrix.det_mul, hg, one_mul] at h
    exact h

/-- Equivalence between `Submodule.span ℂ` test functions and `IsLocallyConstant ∧ HasCompactSupport`. -/
lemma mem_testSpan_iff {α : Type*} [TopologicalSpace α] (f : α → ℂ) :
    f ∈ Submodule.span ℂ
      {g : α → ℂ | (∀ x, ∃ S : Set α, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, g y = g x) ∧
        IsCompact (tsupport g)} ↔
      IsLocallyConstant f ∧ HasCompactSupport f := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro g hg
      exact ⟨(IsLocallyConstant.iff_exists_open _).mpr hg.1, hg.2⟩
    · exact ⟨IsLocallyConstant.const (0 : ℂ), HasCompactSupport.zero⟩
    · intro g₁ g₂ _ _ h₁ h₂
      exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
    · intro c g _ h
      exact ⟨(IsLocallyConstant.const c).mul h.1, h.2.mul_left⟩
  · rintro ⟨hlc, hcs⟩
    exact Submodule.subset_span ⟨(IsLocallyConstant.iff_exists_open _).mp hlc, hcs⟩

end MainHelpers

end HcNilCoadj

open HcNilCoadj

set_option maxHeartbeats 2400000 in
theorem Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample : (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 [CompleteSpace F] [ProperSpace F] [SecondCountableTopology F]
 (π : F) (q : ℝ), 1 < q → ‖π‖ = q⁻¹ →
 (∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k) →
 ∀ (p a : ℕ), Nat.Prime p → ringChar F=p → p ∣ a → 3 ≤ a → ∀ i₀ : Fin a,
 let M := Matrix (Fin a) (Fin a) F
 let V := LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)
 let E := {X : M // X i₀ i₀ = 0}
 let j : M → E := fun X => ⟨Matrix.of fun i k =>
    if i=k then X i k - X i₀ i₀ else X i k, by
     change (if i₀=i₀ then X i₀ i₀ - X i₀ i₀ else X i₀ i₀)=0
     simp⟩
 letI : MeasurableSpace V := borel V
 ∀ (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] [MeasureTheory.SigmaFinite μ]
 (ψ : F → ℂ), Continuous ψ → (∀ x, ‖ψ x‖ = 1) →
 (∀ x y, ψ (x+y) = ψ x * ψ y) → (∃ x, ψ x ≠ 1) →
 let ft := fun (φ : V → ℂ) (X : E) =>
   ∫ y : V, φ y * ψ (Matrix.trace (X.val * y.val)) ∂μ
 ∃ (W : (E → ℂ) →ₗ[ℂ] ℂ) (C : Set M),
 IsCompact C ∧ (∀ X ∈ C, X^a=0) ∧
 (∀ (f : E → ℂ), IsLocallyConstant f → HasCompactSupport f →
   (∀ g : Mˣ, Matrix.det (g:M)=1 →
    W (fun x => f (j ((g:M) * x.val * (↑(g⁻¹):M)))) = W f) ∧
   ((∀ (X : M), X ∈ C → ∀ g : Mˣ, Matrix.det (g:M)=1 →
     f (j ((g:M) * X * (↑(g⁻¹):M)))=0) → W f = 0)) ∧
 (∀ φ : V → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
   IsLocallyConstant (ft φ) ∧ HasCompactSupport (ft φ)) ∧
 ∀ U : Set V, IsOpen U → 0 ∈ U → ∀ A : ℝ, 0<A →
   ∃ φ : V → ℂ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
     Function.support φ ⊆ U ∧ (∀ y, ‖φ y‖ ≤ 1) ∧ A < ‖W (ft φ)‖)) := by
  classical
  intro F _ _ _ _ _ π q hq hπ hval p a hp hring hpa ha3 i₀ M V E j μ _ _ ψ hψ_cont hψ_unit hψ_add hψ_nontriv ft
  have ha0 : 0 < a := by omega
  have ha1 : 1 ≤ a := by omega
  have hπpos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπlt1 : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  have hπ0 : π ≠ 0 := norm_pos_iff.mp hπpos
  let πu : Fˣ := Units.mk0 π hπ0
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := by rw [← hring]; exact ringChar.charP F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let Ec := IdxE a i₀ → F
  let P := (powMonoidHom (α := Fˣ) a).range
  let Q := Fˣ ⧸ P
  let J : M := fun i k => if k.val = i.val + 1 then 1 else 0
  let Ad : Mˣ → M → M := fun g X => (g : M) * X * (↑g⁻¹ : M)
  let O : Set M := Set.range (fun g : Mˣ => Ad g J)
  -- Step 1: Orbit determinant descent & closed embedding of nilpotent cone
  have hDet := Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient
    F p a ha3 hpa Ec (jCoord i₀) (surjective_jCoord i₀) (ker_jCoord i₀)
  obtain ⟨_, _, ⟨δO, hδO_cont, hδO_Ad, _, hδO_b2⟩, ⟨_, hnj_closed, _, _⟩, _⟩ := hDet
  let δ : M → Q := fun X => if h : X ∈ O then δO ⟨X, h⟩ else 1
  have hδ_cont : ContinuousOn δ O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : O.domRestrict δ = δO := by
      funext X; simp [Set.domRestrict, δ, X.2]
    rw [heq]; exact hδO_cont
  have hδ_Ad : ∀ g : Mˣ, δ (Ad g J) = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g) := fun g => by
    have hmem : Ad g J ∈ O := ⟨g, rfl⟩
    simp only [δ, hmem, ↓reduceDIte]
    exact hδO_Ad g
  have hδ_b2 : ∀ (b : Fˣ) (X : M), X ∈ O → δ ((b : F) ^ 2 • X) = δ X := by
    intro b X hX
    obtain ⟨hmem, heq⟩ := hδO_b2 b ⟨X, hX⟩
    dsimp only [δ]
    rw [dite_eq_left hmem, dite_eq_left hX]
    exact heq
  -- Step 2: Uniformizer decomposition for Fˣ
  have hπu_lt : ‖(πu : F)‖ < 1 := hπlt1
  have hπu_decomp : ∀ u : Fˣ, ∃ z : ℤ, ∃ v : Fˣ, ‖(v : F)‖ = 1 ∧ u = πu ^ z * v := by
    intro u
    obtain ⟨z, hz⟩ := hval (u : F) u.ne_zero
    let v : Fˣ := πu ^ (-z) * u
    refine ⟨z, v, ?_, ?_⟩
    · have hnorm : ‖(v : F)‖ = ‖π‖ ^ (-z) * ‖(u : F)‖ := by
        simp only [v, Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow]; rfl
      rw [hnorm, hz, ← zpow_add₀ hπpos.ne', neg_add_cancel, zpow_zero]
    · simp [v, ← mul_assoc]
  -- Step 3: Orbit measure & Unit character orbit distributions
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let μO : Measure M := orbitMeasure (F := F) a
  have hUnit := Conjectures.EdgePublic.HcUnitCharacterOrbitDistributions
    F p a ha3 hpa Ec (jCoord i₀) (ACoord i₀) δ μO πu
    (surjective_jCoord i₀) (ker_jCoord i₀) hnj_closed (ACoord_jCoord i₀)
    hδ_cont hδ_Ad
    (orbitMeasure_compl_regOrbit (F := F) ha1)
    (fun K hK => orbitMeasure_compact_lt_top (F := F) hK)
    (fun U hU hne => orbitMeasure_open_pos (F := F) hU hne)
    (fun g => orbitMeasure_map_Ad (F := F) g)
    hπu_lt hπu_decomp
  obtain ⟨Tnil, Runit, _, hTnil_nil, hTnil_cov, hR_comp, hR_cov, _, _, _, hW_of_char⟩ := hUnit
  -- Step 4: Infinite smooth characters on Q
  obtain ⟨χQ, eCond, uWit, he_ge, hu_mem, hχQ_lc, hχQ_unit, hχQ_ne, hχQ_lt⟩ :=
    exists_infinite_smooth_chars (F := F) π q hq hπ hval p a hpa
  -- Extract orbit distributions W_n : DE →ₗ[ℂ] ℂ
  let DE := Submodule.span ℂ
    {f : Ec → ℂ | (∀ x, ∃ U : Set Ec, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = f x) ∧
      IsCompact (tsupport f)}
  have hW_all : ∀ n : ℕ, ∃ Wn : DE →ₗ[ℂ] ℂ,
      (∀ f : DE,
        MeasureTheory.Integrable (fun X : M => f.val (jCoord i₀ X) * (χQ n (δ X) : ℂ)) μO ∧
        Wn f = MeasureTheory.integral μO
          (fun X : M => f.val (jCoord i₀ X) * (χQ n (δ X) : ℂ))) ∧
      (∀ K : Set Ec, IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
        ∀ (f : DE) (r : ℝ), 0 ≤ r → tsupport f.val ⊆ K →
          (∀ y, ‖f.val y‖ ≤ r) → ‖Wn f‖ ≤ B * r) ∧
      (∃ B : Set Ec, IsOpen B ∧ IsCompact B ∧
        ∃ f : DE, (∀ y ∈ B, f.val y = 1) ∧
          (∀ y, y ∉ B → f.val y = 0) ∧ Wn f ≠ 0) ∧
      (∀ (g : Mˣ) (f h : DE), Matrix.GeneralLinearGroup.det g = 1 →
        (∀ y, h.val y = f.val (ACoord i₀ g⁻¹ y)) → Wn h = Wn f) ∧
      (∀ f : DE, (∀ X : M, IsNilpotent X → f.val (jCoord i₀ X) = 0) → Wn f = 0) :=
    fun n => hW_of_char (χQ n) (hχQ_lc n) (hχQ_unit n)
  choose W_seq hW_int hW_est hW_nz hW_sl hW_nil using hW_all
  -- Equivariance of W_seq n under general g : Mˣ
  have hW_gl : ∀ (n : ℕ) (g : Mˣ) (f h : DE),
      (∀ y, h.val y = f.val (ACoord i₀ g⁻¹ y)) →
      W_seq n h = (χQ n (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) * W_seq n f := by
    intro n g f h hh
    rw [(hW_int n h).2, (hW_int n f).2]
    have hAd_cont : Continuous (Ad g) := (continuous_const.mul continuous_id).mul continuous_const
    have hmap : Measure.map (Ad g) μO = μO := orbitMeasure_map_Ad (F := F) g
    have hInt_h : Integrable (fun X : M => h.val (jCoord i₀ X) * (χQ n (δ X) : ℂ)) μO :=
      (hW_int n h).1
    have hae : AEStronglyMeasurable (fun X : M => h.val (jCoord i₀ X) * (χQ n (δ X) : ℂ))
        (Measure.map (Ad g) μO) := by
      rw [hmap]; exact hInt_h.aestronglyMeasurable
    have hchg := integral_map hAd_cont.measurable.aemeasurable hae
    rw [hmap] at hchg
    rw [hchg, ← integral_const_mul]
    refine integral_congr_ae ?_
    have haeO : ∀ᵐ X ∂μO, X ∈ O := ae_iff.mpr (orbitMeasure_compl_regOrbit (F := F) ha1)
    filter_upwards [haeO] with X hXO
    obtain ⟨k, rfl⟩ := hXO
    have hAd_eq : Ad g (Ad k J) = Ad (g * k) J := by simp [Ad, mul_assoc]
    have hj_eq : ACoord i₀ g⁻¹ (jCoord i₀ (Ad g (Ad k J))) = jCoord i₀ (Ad k J) := by
      change ACoord i₀ g⁻¹ (jCoord i₀ (AdMat g (Ad k J))) = jCoord i₀ (Ad k J)
      rw [ACoord_jCoord]; simp [AdMat, Ad, mul_assoc]
    have hδ_eq : δ (Ad g (Ad k J)) =
        QuotientGroup.mk (Matrix.GeneralLinearGroup.det g) * δ (Ad k J) := by
      rw [hAd_eq, hδ_Ad, hδ_Ad, map_mul, QuotientGroup.mk_mul]
    rw [hh, hj_eq, hδ_eq, (χQ n).map_mul, Units.val_mul]
    ring
  -- Step 5: Coordinate Fourier equivalence 𝓕 : DE ≃ₗ[ℂ] DE
  obtain ⟨k₀, hgood, w₀, hw₀_norm, hw₀_ne⟩ :=
    psi_exists_conductor hq hπ hval hψ_cont hψ_unit hψ_add hψ_nontriv
  obtain ⟨cμ, hcμ_pos, hmap_μ⟩ := haar_map_eV_coord (F := F) i₀ μ
  have hcμ_ne : (cμ : ℂ) ≠ 0 := by exact_mod_cast hcμ_pos.ne'
  have hC0_pos : 0 < ftConst1 (F := F) π hπ0 k₀ := ftConst1_pos hπ0 k₀
  let Ctot : ℂ := (cμ : ℂ) * ((ftConst1 (F := F) π hπ0 k₀ : ℂ) ^ Fintype.card (IdxE a i₀))
  have hCtot_ne : Ctot ≠ 0 := by
    apply mul_ne_zero hcμ_ne
    apply pow_ne_zero
    exact_mod_cast hC0_pos.ne'
  let 𝓕 : DE ≃ₗ[ℂ] DE :=
    { toFun := fun φ =>
        ⟨fun x => (cμ : ℂ) * ftPi ψ φ.val x,
          (mem_testSpan_iff _).mpr (by
            have h := (mem_testSpan_iff φ.val).mp φ.property
            have hft := ftPi_lc_cs hq hπ hval hψ_cont hψ_unit hψ_add hψ_nontriv h.1 h.2
            exact ⟨(IsLocallyConstant.const _).mul hft.1, hft.2.mul_left⟩)⟩
      invFun := fun f =>
        ⟨fun y => Ctot⁻¹ * ftPiInv ψ f.val y,
          (mem_testSpan_iff _).mpr (by
            have h := (mem_testSpan_iff f.val).mp f.property
            have hft := ftPiInv_lc_cs hq hπ hval hψ_cont hψ_unit hψ_add hψ_nontriv h.1 h.2
            exact ⟨(IsLocallyConstant.const _).mul hft.1, hft.2.mul_left⟩)⟩
      map_add' := fun φ₁ φ₂ => by
        apply Subtype.ext; funext x
        have h₁ := (mem_testSpan_iff φ₁.val).mp φ₁.property
        have h₂ := (mem_testSpan_iff φ₂.val).mp φ₂.property
        change (cμ : ℂ) * ftPi ψ (fun y => φ₁.val y + φ₂.val y) x =
          (cμ : ℂ) * ftPi ψ φ₁.val x + (cμ : ℂ) * ftPi ψ φ₂.val x
        rw [ftPi_add hψ_cont h₁.1 h₁.2 h₂.1 h₂.2, mul_add]
      map_smul' := fun z φ => by
        apply Subtype.ext; funext x
        change (cμ : ℂ) * ftPi ψ (fun y => z * φ.val y) x = z * ((cμ : ℂ) * ftPi ψ φ.val x)
        rw [ftPi_const_mul]; ring
      left_inv := fun φ => by
        apply Subtype.ext; funext y
        have h := (mem_testSpan_iff φ.val).mp φ.property
        change Ctot⁻¹ * ftPiInv ψ (fun x => (cμ : ℂ) * ftPi ψ φ.val x) y = φ.val y
        rw [ftPiInv, ftPi_const_mul, show ftPi (fun t => ψ (-t)) _ y = ftPiInv ψ (ftPi ψ φ.val) y from rfl,
          ftPiInv_ftPi hq hπ hval hψ_cont hψ_unit hψ_add hgood hw₀_norm hw₀_ne h.1 h.2]
        have hmul : Ctot⁻¹ * ((cμ : ℂ) * (((ftConst1 (F := F) π hπ0 k₀ : ℂ) ^ Fintype.card (IdxE a i₀)) * φ.val y)) =
            (Ctot⁻¹ * Ctot) * φ.val y := by simp only [Ctot]; ring
        rw [hmul, inv_mul_cancel₀ hCtot_ne, one_mul]
      right_inv := fun f => by
        apply Subtype.ext; funext x
        have h := (mem_testSpan_iff f.val).mp f.property
        change (cμ : ℂ) * ftPi ψ (fun y => Ctot⁻¹ * ftPiInv ψ f.val y) x = f.val x
        rw [ftPi_const_mul, ftPi_ftPiInv hq hπ hval hψ_cont hψ_unit hψ_add hgood hw₀_norm hw₀_ne h.1 h.2]
        have hmul : (cμ : ℂ) * (Ctot⁻¹ * (((ftConst1 (F := F) π hπ0 k₀ : ℂ) ^ Fintype.card (IdxE a i₀)) * f.val x)) =
            (Ctot⁻¹ * Ctot) * f.val x := by simp only [Ctot]; ring
        rw [hmul, inv_mul_cancel₀ hCtot_ne, one_mul] }
  -- Step 6: Setup for HcFrequencyAmplificationAndCentralizer
  let K := KGrp F
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_unitSub (F := F))
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let η : Measure K := Measure.haarMeasure K0
  have : IsProbabilityMeasure η := ⟨Measure.haarMeasure_self⟩
  let actK : MulAction K Ec :=
    { smul := fun u v p => (↑(diagWeight a ha0 i₀ (u : unitSub F).1 p)⁻¹ : F) * v p
      one_smul := fun v => by
        funext p
        change (↑(diagWeight a ha0 i₀ (1 : Fˣ) p)⁻¹ : F) * v p = v p
        rw [diagWeight_one, inv_one, Units.val_one, one_mul]
      mul_smul := fun u₁ u₂ v => by
        funext p
        change (↑(diagWeight a ha0 i₀ ((u₁ : unitSub F).1 * (u₂ : unitSub F).1) p)⁻¹ : F) * v p =
          (↑(diagWeight a ha0 i₀ (u₁ : unitSub F).1 p)⁻¹ : F) *
            ((↑(diagWeight a ha0 i₀ (u₂ : unitSub F).1 p)⁻¹ : F) * v p)
        rw [diagWeight_mul, mul_inv_rev, Units.val_mul]
        ring }
  have hcontK : ContinuousSMul K Ec := by
    refine ⟨continuous_pi fun p => Continuous.mul ?_ ((continuous_apply p).comp continuous_snd)⟩
    have h1 : Continuous (fun u : K => (↑(diagWeight a ha0 i₀ (u : unitSub F).1 p)⁻¹ : F)) := by
      have hval1 : Continuous (fun u : K => ((u : unitSub F).1 : F)) :=
        Units.continuous_val.comp (continuous_subtype_val : Continuous (fun u : unitSub F => u.1))
      have hval2 : Continuous (fun u : K => (↑(u : unitSub F).1⁻¹ : F)) :=
        Units.continuous_val.comp (continuous_inv.comp (continuous_subtype_val : Continuous (fun u : unitSub F => u.1)))
      simp only [diagWeight]
      split_ifs
      · simpa using (continuous_const : Continuous (fun _ : K => (1 : F)))
      · simpa using hval2
      · simpa using hval1
      · simpa using (continuous_const : Continuous (fun _ : K => (1 : F)))
    exact h1.comp continuous_fst
  let G := slSub F a
  let actG : MulAction G Ec :=
    { smul := fun g v => ACoord i₀ g.1 v
      one_smul := fun v => ACoord_one i₀ v
      mul_smul := fun g₁ g₂ v => ACoord_mul i₀ g₁.1 g₂.1 v }
  let χK : ℕ → K →* ℂˣ := fun n => (χQ n).comp
    ((QuotientGroup.mk' P).comp (unitSub F).subtype)
  have hχK_unit : ∀ n k, ‖(χK n k : ℂ)‖ = 1 := fun n k => hχQ_unit n _
  have hχK_lc : ∀ n k, ∃ S : Set K, IsOpen S ∧ k ∈ S ∧ ∀ h ∈ S, χK n h = χK n k := by
    intro n k
    obtain ⟨U, hU_open, hk_U, hU_eq⟩ := hχQ_lc n (QuotientGroup.mk (k : unitSub F).1)
    have hcont : Continuous (fun u : K => (QuotientGroup.mk (u : unitSub F).1 : Q)) :=
      continuous_quot_mk.comp (continuous_subtype_val : Continuous (fun u : unitSub F => u.1))
    exact ⟨(fun u : K => (QuotientGroup.mk (u : unitSub F).1 : Q)) ⁻¹' U, hU_open.preimage hcont, hk_U,
      fun h hh => hU_eq _ hh⟩
  have hχK_inj : Function.Injective χK := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hχQ_lt m n hlt
      have h2 := hχQ_ne n
      have heq : χK m (uWit n : K) = χK n (uWit n : K) := congr_arg (fun f => f (uWit n : K)) hmn
      exact h2 (heq.symm.trans h1)
    · have h1 := hχQ_lt n m hgt
      have h2 := hχQ_ne m
      have heq : χK m (uWit m : K) = χK n (uWit m : K) := congr_arg (fun f => f (uWit m : K)) hmn
      exact h2 (heq.trans h1)
  let Cball : ℕ → Set Ec := fun n => ballPi π (n : ℤ)
  have hCball : ∀ n, IsOpen (Cball n) ∧ IsCompact (Cball n) ∧ (0 : Ec) ∈ Cball n := fun n =>
    ⟨isOpen_ballPi hπ0 n, isCompact_ballPi π n, ballPi_zero_mem hπ0 n⟩
  have hCball_dec : ∀ n, Cball (n + 1) ⊆ Cball n := fun n =>
    ballPi_mono hq hπ (by omega)
  have hCball_basis : ∀ S : Set Ec, IsOpen S → (0 : Ec) ∈ S → ∃ n, Cball n ⊆ S := by
    intro S hS h0S
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hS 0 h0S
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hπlt1
    refine ⟨n, fun v hv => hsub ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖v‖ ≤ ‖π‖ ^ n := by
      rw [pi_norm_le_iff_of_nonneg (pow_nonneg hπpos.le n)]
      intro p
      simpa [Cball, ballPi, Metric.mem_closedBall, dist_zero_right] using hv p (Set.mem_univ p)
    exact lt_of_le_of_lt hle hn
  have hCball_K : ∀ (n : ℕ) (k : K) (x : Ec), k • x ∈ Cball n ↔ x ∈ Cball n := by
    intro n k x
    have hnorm : ∀ p : IdxE a i₀, ‖(↑(diagWeight a ha0 i₀ (k : unitSub F).1 p)⁻¹ : F)‖ = 1 := fun p => by
      have hmul := congr_arg norm (Units.mul_inv (diagWeight a ha0 i₀ (k : unitSub F).1 p))
      rw [norm_mul, diagWeight_norm_eq_one a ha0 i₀ (k : unitSub F) p, one_mul, norm_one] at hmul
      exact hmul
    constructor <;> intro hx p _
    · have h0 := hx p (Set.mem_univ p)
      rw [Metric.mem_closedBall, dist_zero_right] at h0 ⊢
      change ‖(↑(diagWeight a ha0 i₀ (k : unitSub F).1 p)⁻¹ : F) * x p‖ ≤ ‖π‖ ^ (n : ℤ) at h0
      rwa [norm_mul, hnorm p, one_mul] at h0
    · have h0 := hx p (Set.mem_univ p)
      rw [Metric.mem_closedBall, dist_zero_right] at h0 ⊢
      change ‖(↑(diagWeight a ha0 i₀ (k : unitSub F).1 p)⁻¹ : F) * x p‖ ≤ ‖π‖ ^ (n : ℤ)
      rwa [norm_mul, hnorm p, one_mul]
  -- Equivariance of W_seq n ∘ 𝓕 under K
  have hW_K : ∀ (n : ℕ) (k : K) (φ h : DE), (∀ x, h.val x = φ.val (k⁻¹ • x)) →
      W_seq n (𝓕 h) = (χK n k : ℂ) * W_seq n (𝓕 φ) := by
    intro n k φ h hh
    let ku : unitSub F := k
    have hφ := (mem_testSpan_iff φ.val).mp φ.property
    have hft_eq : ∀ y : Ec, (𝓕 h).val y = (𝓕 φ).val (ACoord i₀ (diagUnit a ha0 ku.1)⁻¹ y) := by
      intro y
      change (cμ : ℂ) * ftPi ψ h.val y =
        (cμ : ℂ) * ftPi ψ φ.val (ACoord i₀ (diagUnit a ha0 ku.1)⁻¹ y)
      congr 1
      have hh' : h.val = fun z => φ.val (fun p => (↑((diagWeight a ha0 i₀ ku.1 p)⁻¹)⁻¹ : F) * z p) := by
        funext z
        rw [hh z]
        refine congr_arg φ.val (funext fun p => ?_)
        change (↑(diagWeight a ha0 i₀ (ku⁻¹).1 p)⁻¹ : F) * z p = _
        rw [Subgroup.coe_inv, diagWeight_inv, inv_inv]
      rw [hh', ftPi_diag_unit hψ_cont hφ.1 hφ.2 (fun p => (diagWeight a ha0 i₀ ku.1 p)⁻¹) (fun p => by
        have hmul := congr_arg norm (Units.mul_inv (diagWeight a ha0 i₀ ku.1 p))
        rw [norm_mul, diagWeight_norm_eq_one a ha0 i₀ ku p, one_mul, norm_one] at hmul
        exact hmul) y]
      congr 1; funext p
      rw [← diagUnit_inv, ACoord_diagUnit ha0 i₀ ku.1⁻¹ y p, diagWeight_inv]
    rw [hW_gl n (diagUnit a ha0 ku.1) (𝓕 φ) (𝓕 h) hft_eq, diagUnit_glDet]
    rfl
  -- Nearness: every W_seq n ∘ 𝓕 is nonzero near 0
  have hNear : ∀ (n : ℕ) (S : Set Ec), IsOpen S → (0 : Ec) ∈ S →
      ∃ φ : DE, tsupport φ.val ⊆ S ∧ W_seq n (𝓕 φ) ≠ 0 := by
    intro n S hS h0S
    obtain ⟨_, _, _, f₀, _, _, hf₀_ne⟩ := hW_nz n
    obtain ⟨φ₀, hφ₀_eq⟩ : ∃ φ₀ : DE, 𝓕 φ₀ = f₀ := ⟨𝓕.symm f₀, 𝓕.apply_symm_apply f₀⟩
    have hφ₀_prop := (mem_testSpan_iff φ₀.val).mp φ₀.property
    have hW₀_ne : W_seq n (𝓕 φ₀) ≠ 0 := hφ₀_eq.symm ▸ hf₀_ne
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hS 0 h0S
    obtain ⟨R, hR⟩ := hφ₀_prop.2.isBounded.subset_closedBall (0 : Ec)
    let R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε_pos) hR'_pos) hπlt1
    let b : Fˣ := πu ^ (-(m : ℤ))
    let c : Fˣ := b ^ 2
    let φc_fun : Ec → ℂ := fun y => φ₀.val ((c : F) • y)
    have hsc_cont : Continuous (fun y : Ec => (c : F) • y) :=
      continuous_pi fun p => continuous_const.mul (continuous_apply p)
    have hφc_supp : Function.support φc_fun ⊆ Metric.closedBall (0 : Ec) (ε / 2) := by
      intro y hy
      rw [Function.mem_support] at hy
      have hcy : (c : F) • y ∈ tsupport φ₀.val := subset_tsupport φ₀.val hy
      have hcy_le : ‖(c : F) • y‖ ≤ R' := by
        have h1 : ‖(c : F) • y‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hcy
        exact h1.trans (le_max_left _ _)
      have hc_inv_norm : ‖(↑c⁻¹ : F)‖ = ‖π‖ ^ (2 * m) := by
        have hc_eq : (c⁻¹ : Fˣ) = πu ^ (2 * m) := by
          simp only [c, b, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
          congr 1; push_cast; ring
        rw [hc_eq, Units.val_pow_eq_pow_val, norm_pow]; rfl
      have hy_eq : y = (↑c⁻¹ : F) • ((c : F) • y) := by simp [smul_smul]
      rw [Metric.mem_closedBall, dist_zero_right, hy_eq, norm_smul, hc_inv_norm]
      have hpow_le : ‖π‖ ^ (2 * m) ≤ ‖π‖ ^ m := pow_le_pow_of_le_one hπpos.le hπlt1.le (by omega)
      have h1 : ‖π‖ ^ (2 * m) * ‖(c : F) • y‖ ≤ ‖π‖ ^ m * R' :=
        mul_le_mul hpow_le hcy_le (norm_nonneg _) (pow_nonneg hπpos.le m)
      have h2 : ‖π‖ ^ m * R' < ε / 2 := (lt_div_iff₀ hR'_pos).mp hm
      linarith
    have hφc_lc : IsLocallyConstant φc_fun := hφ₀_prop.1.comp_continuous hsc_cont
    have hφc_cs : HasCompactSupport φc_fun :=
      HasCompactSupport.intro' (isCompact_closedBall (0 : Ec) (ε / 2)) Metric.isClosed_closedBall
        fun y hy => by by_contra hne; exact hy (hφc_supp hne)
    let φc : DE := ⟨φc_fun, (mem_testSpan_iff φc_fun).mpr ⟨hφc_lc, hφc_cs⟩⟩
    refine ⟨φc, ?_, ?_⟩
    · refine (closure_minimal hφc_supp Metric.isClosed_closedBall).trans fun y hy => hε_sub ?_
      rw [Metric.mem_ball]
      have : dist y 0 ≤ ε / 2 := Metric.mem_closedBall.mp hy
      linarith
    · rw [(hW_int n (𝓕 φc)).2]
      have hft_scale : ∀ X : M, (𝓕 φc).val (jCoord i₀ X) =
          (((modF c) ^ Fintype.card (IdxE a i₀) : ℝ≥0) : ℂ)⁻¹ *
            (𝓕 φ₀).val (jCoord i₀ ((↑c⁻¹ : F) • X)) := fun X => by
        change (cμ : ℂ) * ftPi ψ φc_fun (jCoord i₀ X) =
          (((modF c) ^ Fintype.card (IdxE a i₀) : ℝ≥0) : ℂ)⁻¹ *
            ((cμ : ℂ) * ftPi ψ φ₀.val (jCoord i₀ ((↑c⁻¹ : F) • X)))
        rw [ftPi_scale hψ_cont hφ₀_prop.1 hφ₀_prop.2 c (jCoord i₀ X), map_smul]
        ring
      have hfn : (fun X : M => (𝓕 φc).val (jCoord i₀ X) * (χQ n (δ X) : ℂ)) =
          (fun X : M => (((modF c) ^ Fintype.card (IdxE a i₀) : ℝ≥0) : ℂ)⁻¹ *
            ((𝓕 φ₀).val (jCoord i₀ ((↑c⁻¹ : F) • X)) * (χQ n (δ X) : ℂ))) := by
        funext X; rw [hft_scale X]; ring
      rw [hfn, integral_const_mul]
      have hsmul_cont : Continuous (fun X : M => (↑c⁻¹ : F) • X) :=
        continuous_pi fun i => continuous_pi fun k =>
          continuous_const.mul ((continuous_apply k).comp (continuous_apply i))
      have hmap_smul : Measure.map (fun X : M => (↑c⁻¹ : F) • X) μO =
          (((modF c⁻¹) ^ Fintype.card (IdxN a) : ℝ≥0) : ℝ≥0∞)⁻¹ • μO :=
        orbitMeasure_map_smul (F := F) c⁻¹
      have hInt0 : Integrable (fun Y : M => (𝓕 φ₀).val (jCoord i₀ Y) * (χQ n (δ Y) : ℂ)) μO :=
        (hW_int n (𝓕 φ₀)).1
      have hae0 : AEStronglyMeasurable (fun Y : M => (𝓕 φ₀).val (jCoord i₀ Y) * (χQ n (δ Y) : ℂ))
          (Measure.map (fun X : M => (↑c⁻¹ : F) • X) μO) := by
        rw [hmap_smul]; exact hInt0.aestronglyMeasurable.smul_measure _
      have hδ_ae : (∫ X : M, (𝓕 φ₀).val (jCoord i₀ ((↑c⁻¹ : F) • X)) * (χQ n (δ X) : ℂ) ∂μO) =
          ∫ X : M, (𝓕 φ₀).val (jCoord i₀ ((↑c⁻¹ : F) • X)) * (χQ n (δ ((↑c⁻¹ : F) • X)) : ℂ) ∂μO := by
        refine integral_congr_ae ?_
        have haeO : ∀ᵐ X ∂μO, X ∈ O := ae_iff.mpr (orbitMeasure_compl_regOrbit (F := F) ha1)
        filter_upwards [haeO] with X hXO
        have hc_inv_sq : (↑c⁻¹ : F) = (↑b⁻¹ : F) ^ 2 := by
          have : c⁻¹ = (b⁻¹) ^ 2 := by simp [c, inv_pow]
          rw [this, Units.val_pow_eq_pow_val]
        rw [hc_inv_sq, hδ_b2 b⁻¹ X hXO]
      rw [hδ_ae, ← integral_map hsmul_cont.measurable.aemeasurable hae0, hmap_smul,
        integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal, Complex.real_smul,
        ← (hW_int n (𝓕 φ₀)).2]
      apply mul_ne_zero
      · exact inv_ne_zero (by exact_mod_cast pow_ne_zero _ (modF_ne_zero c))
      · apply mul_ne_zero
        · exact_mod_cast inv_ne_zero (by exact_mod_cast pow_ne_zero _ (modF_ne_zero c⁻¹))
        · exact hW₀_ne
  -- Step 7: Unified vanishing lemma for high-conductor characters on compactly supported L-invariant f
  have hHighVanish : ∀ (S : Set Ec) (L : AddSubgroup Ec), IsCompact S → IsOpen (L : Set Ec) →
      ∃ N₀ : ℕ, ∀ (f : DE), tsupport f.val ⊆ S → (∀ y, ∀ t ∈ L, f.val (y + t) = f.val y) →
        ∀ n : ℕ, N₀ ≤ n → W_seq n f = 0 := by
    intro S L hS_comp hL_open
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hL_open 0 L.zero_mem
    obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall (0 : Ec)
    let R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos hR'_pos) hπlt1
    refine ⟨N₀, fun f hfS hfL n hn => ?_⟩
    have hfix : ∀ y : Ec, f.val (ACoord i₀ (diagUnit a ha0 (uWit n).1)⁻¹ y) = f.val y := by
      intro y
      let y' : Ec := ACoord i₀ (diagUnit a ha0 (uWit n).1)⁻¹ y
      have hdiff_mem : ∀ (w : Ec) (u : unitSub F), u ∈ congSub π (eCond n) → w ∈ S →
          ACoord i₀ (diagUnit a ha0 u.1) w - w ∈ L := by
        intro w u hu hwS
        apply hε_sub
        rw [Metric.mem_ball, dist_zero_right]
        have hwR : ‖w‖ ≤ R' := by
          have h1 : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hwS
          exact h1.trans (le_max_left _ _)
        have hle : ‖ACoord i₀ (diagUnit a ha0 u.1) w - w‖ ≤ ‖π‖ ^ (eCond n) * R' := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hπpos.le _) hR'_pos.le)]
          intro p
          change ‖ACoord i₀ (diagUnit a ha0 u.1) w p - w p‖ ≤ ‖π‖ ^ (eCond n) * R'
          rw [ACoord_diagUnit ha0 i₀ u.1 w p]
          rw [show (diagWeight a ha0 i₀ u.1 p : F) * w p - w p =
            ((diagWeight a ha0 i₀ u.1 p : F) - 1) * w p by ring, norm_mul]
          exact mul_le_mul (diagWeight_sub_one_norm_le a ha0 i₀ u hu p)
            ((norm_le_pi_norm w p).trans hwR) (norm_nonneg _) (pow_nonneg hπpos.le _)
        have he_ge' : N₀ ≤ eCond n := le_trans hn (le_trans (Nat.le_succ n) (he_ge n))
        have hpow_le : ‖π‖ ^ (eCond n) ≤ ‖π‖ ^ N₀ :=
          pow_le_pow_of_le_one hπpos.le hπlt1.le he_ge'
        have h1 : ‖π‖ ^ (eCond n) * R' ≤ ‖π‖ ^ N₀ * R' :=
          mul_le_mul_of_nonneg_right hpow_le hR'_pos.le
        have h2 : ‖π‖ ^ N₀ * R' < ε := (lt_div_iff₀ hR'_pos).mp hN₀
        linarith
      by_cases hyS : y ∈ S
      · have hdiff : y' - y ∈ L := by
          have h1 : y' = ACoord i₀ (diagUnit a ha0 ((uWit n)⁻¹).1) y := by
            dsimp only [y']
            rw [Subgroup.coe_inv, diagUnit_inv]
          rw [h1]
          exact hdiff_mem y (uWit n)⁻¹ ((congSub π (eCond n)).inv_mem (hu_mem n)) hyS
        have heq : y' = y + (y' - y) := by abel
        rw [show ACoord i₀ (diagUnit a ha0 (uWit n).1)⁻¹ y = y' from rfl, heq]
        exact hfL y (y' - y) hdiff
      · by_cases hy'S : y' ∈ S
        · have hy_eq : y = ACoord i₀ (diagUnit a ha0 (uWit n).1) y' := by
            dsimp only [y']
            rw [← ACoord_mul, mul_inv_cancel, ACoord_one]
          have hdiff : y - y' ∈ L := by
            rw [hy_eq]; exact hdiff_mem y' (uWit n) (hu_mem n) hy'S
          have heq : y = y' + (y - y') := by abel
          rw [show ACoord i₀ (diagUnit a ha0 (uWit n).1)⁻¹ y = y' from rfl]
          conv_rhs => rw [heq]
          exact (hfL y' (y - y') hdiff).symm
        · have h1 : f.val y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyS (hfS h))
          have h2 : f.val y' = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy'S (hfS h))
          rw [show ACoord i₀ (diagUnit a ha0 (uWit n).1)⁻¹ y = y' from rfl, h1, h2]
    have hinv := hW_gl n (diagUnit a ha0 (uWit n).1) f f (fun y => (hfix y).symm)
    rw [diagUnit_glDet] at hinv
    have hne1 : (χQ n (QuotientGroup.mk (uWit n).1) : ℂ) ≠ 1 := fun h1 =>
      hχQ_ne n (Units.ext h1)
    have h0 : ((χQ n (QuotientGroup.mk (uWit n).1) : ℂ) - 1) * W_seq n f = 0 := by
      linear_combination -hinv
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)
  have hFin : ∀ f : DE, Set.Finite {n : ℕ | W_seq n f ≠ 0} := by
    intro f
    have hf := (mem_testSpan_iff f.val).mp f.property
    obtain ⟨m, S, hf_sum⟩ := lc_cs_eq_finset_sum_ballPi hq hπ hf.1 hf.2
    let L : AddSubgroup Ec :=
      ⟨⟨⟨ballPi π m, fun hx hy => ballPi_sum_mem hx hy⟩, ballPi_zero_mem hπ0 m⟩, fun hx => ballPi_neg_mem hx⟩
    have hL_open : IsOpen (L : Set Ec) := isOpen_ballPi hπ0 m
    have hfL : ∀ y, ∀ t ∈ L, f.val (y + t) = f.val y := by
      intro y t ht
      rw [hf_sum (y + t), hf_sum y]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have hiff : y + t ∈ (fun z => a + z) '' ballPi π m ↔ y ∈ (fun z => a + z) '' ballPi π m := by
        constructor
        · rintro ⟨z, hz, heq⟩
          have heq' : a + z = y + t := heq
          refine ⟨z - t, ballPi_sub_mem hz ht, ?_⟩
          change a + (z - t) = y
          calc a + (z - t) = (a + z) - t := by abel
            _ = (y + t) - t := by rw [heq']
            _ = y := by abel
        · rintro ⟨z, hz, heq⟩
          have heq' : a + z = y := heq
          refine ⟨z + t, ballPi_sum_mem hz ht, ?_⟩
          change a + (z + t) = y + t
          rw [← add_assoc, heq']
      by_cases hy : y ∈ (fun z => a + z) '' ballPi π m
      · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (fun h => hy (hiff.mp h)), Set.indicator_of_notMem hy]
    obtain ⟨N₀, hN₀⟩ := hHighVanish (tsupport f.val) L hf.2 hL_open
    refine (Finset.range N₀).finite_toSet.subset fun n hn => ?_
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hn (hN₀ f Set.Subset.rfl hfL n (le_of_not_gt hge))
  -- Define T_seq c f = ∑' n, c n * W_seq n f
  let T_seq : (ℕ → ℂ) → DE →ₗ[ℂ] ℂ := fun c =>
    { toFun := fun f => ∑' n : ℕ, c n * W_seq n f
      map_add' := fun f₁ f₂ => by
        have hs₁ : Summable (fun n => c n * W_seq n f₁) :=
          summable_of_ne_finset_zero (s := (hFin f₁).toFinset) fun n hn => by
            have h0 : W_seq n f₁ = 0 := by
              by_contra hne; exact hn ((hFin f₁).mem_toFinset.mpr hne)
            simp [h0]
        have hs₂ : Summable (fun n => c n * W_seq n f₂) :=
          summable_of_ne_finset_zero (s := (hFin f₂).toFinset) fun n hn => by
            have h0 : W_seq n f₂ = 0 := by
              by_contra hne; exact hn ((hFin f₂).mem_toFinset.mpr hne)
            simp [h0]
        simp_rw [map_add, mul_add]
        exact hs₁.tsum_add hs₂
      map_smul' := fun z f => by
        have hfn : (fun n : ℕ => c n * (z * W_seq n f)) = fun n => z * (c n * W_seq n f) := by
          funext n; ring
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [hfn, tsum_mul_left] }
  -- Step 8: Compact set C_M ⊆ M of nilpotent matrices covering nilpotent cone under SL_a
  let C_M : Set M := (fun p : M × Fˣ => Ad (diagUnit a ha0 p.2) p.1) '' ((Tnil : Set M) ×ˢ Runit)
  have hCM_comp : IsCompact C_M := by
    have hcont : Continuous (fun p : M × Fˣ => Ad (diagUnit a ha0 p.2) p.1) :=
      ((Units.continuous_val.comp ((continuous_diagUnit a ha0).comp continuous_snd)).mul continuous_fst).mul
        (Units.continuous_val.comp (continuous_inv.comp ((continuous_diagUnit a ha0).comp continuous_snd)))
    exact (Tnil.finite_toSet.isCompact.prod hR_comp).image hcont
  have hCM_pow : ∀ X ∈ C_M, X ^ a = 0 := by
    rintro X ⟨⟨Y, r⟩, ⟨hYT, _⟩, rfl⟩
    have hnil : IsNilpotent (Ad (diagUnit a ha0 r) Y) := by
      obtain ⟨k, hk⟩ := hTnil_nil Y hYT
      refine ⟨k, ?_⟩
      have hpow : ∀ m : ℕ, (Ad (diagUnit a ha0 r) Y) ^ m = Ad (diagUnit a ha0 r) (Y ^ m) := by
        intro m
        induction m with
        | zero => simp [Ad]
        | succ m ih => rw [pow_succ, ih, pow_succ]; simp [Ad, mul_assoc]
      rw [hpow, hk]; simp [Ad]
    exact nilpotent_pow_eq_zero hnil
  have hCM_sl_cov : ∀ X : M, IsNilpotent X → ∃ Y ∈ C_M, ∃ g : G, Ad g.1 Y = X := by
    intro X hX
    obtain ⟨Y₀, hY₀T, g, rfl⟩ := hTnil_cov X hX
    obtain ⟨v, r, hrR, hdet_eq⟩ := hR_cov (Matrix.GeneralLinearGroup.det g)
    let sc : Mˣ :=
      { val := (↑v⁻¹ : F) • (1 : M)
        inv := (v : F) • (1 : M)
        val_inv := by simp
        inv_val := by simp }
    let g₁ : Mˣ := g * (diagUnit a ha0 r)⁻¹ * sc
    have hg₁_det : Matrix.det (g₁ : M) = 1 := by
      have hdet_g : Matrix.det (g : M) = (v : F) ^ a * (r : F) := by
        have := congr_arg Units.val hdet_eq
        simpa [Units.val_pow_eq_pow_val] using this
      have hdet_dr : Matrix.det (↑(diagUnit a ha0 r)⁻¹ : M) = (↑r⁻¹ : F) := by
        rw [← diagUnit_inv, diagUnit_det]
      have hdet_sc : Matrix.det (sc : M) = (↑v⁻¹ : F) ^ a := by
        change Matrix.det ((↑v⁻¹ : F) • (1 : M)) = _
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      change Matrix.det ((g : M) * (↑(diagUnit a ha0 r)⁻¹ : M) * (sc : M)) = 1
      rw [Matrix.det_mul, Matrix.det_mul, hdet_g, hdet_dr, hdet_sc]
      have h1 : (v : F) ^ a * (↑v⁻¹ : F) ^ a = 1 := by rw [← mul_pow]; simp
      calc (v : F) ^ a * (r : F) * (↑r⁻¹ : F) * (↑v⁻¹ : F) ^ a
          = ((v : F) ^ a * (↑v⁻¹ : F) ^ a) * ((r : F) * (↑r⁻¹ : F)) := by ring
        _ = 1 := by rw [h1, Units.mul_inv, mul_one]
    refine ⟨Ad (diagUnit a ha0 r) Y₀, ⟨(Y₀, r), ⟨hY₀T, hrR⟩, rfl⟩, ⟨g₁, hg₁_det⟩, ?_⟩
    have hAd_sc : ∀ Z : M, Ad sc Z = Z := fun Z => by simp [Ad, sc]
    calc Ad g₁ (Ad (diagUnit a ha0 r) Y₀)
        = Ad (g * (diagUnit a ha0 r)⁻¹) (Ad sc (Ad (diagUnit a ha0 r) Y₀)) := by
          simp [g₁, Ad, mul_assoc]
      _ = Ad (g * (diagUnit a ha0 r)⁻¹) (Ad (diagUnit a ha0 r) Y₀) := by rw [hAd_sc]
      _ = Ad g Y₀ := by simp [Ad, mul_assoc]
  let B_E : Set Ec := jCoord i₀ '' C_M
  have hBE_comp : IsCompact B_E := hCM_comp.image (jCoord i₀).continuous
  have hT_inv : ∀ (c : ℕ → ℂ) (g : G) (f h : DE),
      (∀ y, h.val y = f.val (g⁻¹ • y)) → T_seq c h = T_seq c f := by
    intro c g f h hh
    change ∑' n, c n * W_seq n h = ∑' n, c n * W_seq n f
    refine tsum_congr fun n => ?_
    congr 1
    have hdet1 : Matrix.GeneralLinearGroup.det g.1 = 1 := Units.ext g.2
    exact hW_sl n g.1 f h hdet1 hh
  have hT_van : ∀ (c : ℕ → ℂ) (f : DE),
      (∀ g : G, ∀ y ∈ B_E, f.val (g • y) = 0) → T_seq c f = 0 := by
    intro c f hf
    change ∑' n, c n * W_seq n f = 0
    have hall0 : ∀ n, W_seq n f = 0 := fun n => hW_nil n f fun X hX => by
      obtain ⟨Y, hY, g, rfl⟩ := hCM_sl_cov X hX
      change f.val (jCoord i₀ (AdMat g.1 Y)) = 0
      rw [← ACoord_jCoord i₀ g.1 Y]
      exact hf g (jCoord i₀ Y) ⟨Y, hY, rfl⟩
    simp [hall0]
  have hT_semi : ∀ (c : ℕ → ℂ) (S : Set Ec) (L : AddSubgroup Ec), IsCompact S →
      IsOpen (L : Set Ec) → IsCompact (L : Set Ec) →
      ∃ b : ℝ, 0 ≤ b ∧ ∀ (f : DE) (r : ℝ), 0 ≤ r → tsupport f.val ⊆ S →
        (∀ y, ‖f.val y‖ ≤ r) → (∀ y, ∀ t ∈ L, f.val (y + t) = f.val y) →
        ‖T_seq c f‖ ≤ b * r := by
    intro c S L hS_comp hL_open _
    obtain ⟨N₀, hN₀⟩ := hHighVanish S L hS_comp hL_open
    have hBn : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : DE) (r : ℝ), 0 ≤ r → tsupport f.val ⊆ S →
        (∀ y, ‖f.val y‖ ≤ r) → ‖W_seq n f‖ ≤ B * r := fun n => hW_est n S hS_comp
    choose B_seq hB_nn hB_bd using hBn
    refine ⟨∑ n ∈ Finset.range N₀, ‖c n‖ * B_seq n,
      Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (hB_nn n),
      fun f r hr hfS hfr hfL => ?_⟩
    have htsum : T_seq c f = ∑ n ∈ Finset.range N₀, c n * W_seq n f := by
      change ∑' n, c n * W_seq n f = _
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [hN₀ f hfS hfL n hn, mul_zero]
    rw [htsum, Finset.sum_mul]
    calc ‖∑ n ∈ Finset.range N₀, c n * W_seq n f‖
        ≤ ∑ n ∈ Finset.range N₀, ‖c n * W_seq n f‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N₀, ‖c n‖ * ‖W_seq n f‖ := by simp_rw [norm_mul]
      _ ≤ ∑ n ∈ Finset.range N₀, ‖c n‖ * B_seq n * r := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hB_bd n f r hr hfS hfr) (norm_nonneg _)
  -- Step 9: Apply HcFrequencyAmplificationAndCentralizer.1
  have hAmp := (Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer.{0, 0, 0, 0, 0, 0}.1
    K Ec Ec G η 𝓕 W_seq T_seq χK (0 : @Measure Ec (borel Ec)) Cball B_E
    hχK_unit hχK_lc hχK_inj hCball hCball_dec hCball_basis hCball_K
    hW_K hNear hFin (fun _ _ => rfl) hBE_comp hT_inv hT_van hT_semi)
  obtain ⟨_, φ0, c_seq, hφ0_prop, _, _, hc_inv, hc_van⟩ := hAmp
  -- Step 10: Extend T_seq c_seq from DE to all of (Ec → ℂ)
  obtain ⟨Wc, hWc_ext_raw⟩ := (T_seq c_seq).exists_extend
  have hWc_ext : ∀ x : DE, Wc x.val = T_seq c_seq x := fun x => DFunLike.congr_fun hWc_ext_raw x
  -- Transport Wc from (Ec → ℂ) to (E → ℂ) via eE_coord i₀
  let pullE : (E → ℂ) →ₗ[ℂ] (Ec → ℂ) :=
    { toFun := fun f v => f ((eE_coord i₀).symm v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W : (E → ℂ) →ₗ[ℂ] ℂ := Wc.comp pullE
  have hj_eq_coord : ∀ X : M, eE_coord i₀ (j X) = jCoord i₀ X := fun X => by
    funext p
    simp [eE_coord, j, jCoord]
  refine ⟨W, C_M, hCM_comp, hCM_pow, ?_, ?_, ?_⟩
  · -- SL_a invariance and vanishing off SL_a-saturation of C_M
    intro f hf_lc hf_cs
    let fc : DE := ⟨pullE f, (mem_testSpan_iff (pullE f)).mpr
      ⟨hf_lc.comp_continuous (eE_coord i₀).symm.continuous, hf_cs.comp_homeomorph (eE_coord i₀).symm⟩⟩
    have hWf : W f = T_seq c_seq fc := hWc_ext fc
    constructor
    · intro g hg_det
      let gs : G := ⟨g, hg_det⟩
      let hfun : E → ℂ := fun x => f (j ((g : M) * x.val * (↑g⁻¹ : M)))
      have hpull : ∀ v : Ec, pullE hfun v = fc.val (gs • v) := fun v => by
        change f (j (Ad g ((eE_coord i₀).symm v).val)) = f ((eE_coord i₀).symm (ACoord i₀ g v))
        congr 1
        apply (eE_coord i₀).injective
        rw [(eE_coord i₀).apply_symm_apply, hj_eq_coord]
        have hval : ((eE_coord i₀).symm v).val = sCoord i₀ v := rfl
        rw [hval]
        rfl
      have hh_mem : pullE hfun ∈ DE := (mem_testSpan_iff (pullE hfun)).mpr (by
        have hfc := (mem_testSpan_iff fc.val).mp fc.property
        have heq : pullE hfun = fun v => fc.val (ACoord i₀ g v) := funext hpull
        rw [heq]
        exact ⟨hfc.1.comp_continuous (ACoord i₀ g).continuous,
          hfc.2.comp_homeomorph (ACoord i₀ g).toHomeomorph⟩)
      let hc : DE := ⟨pullE hfun, hh_mem⟩
      have hWh : W hfun = T_seq c_seq hc := hWc_ext hc
      rw [hWh, hWf]
      exact hc_inv gs⁻¹ fc hc (fun v => by simpa [inv_inv] using hpull v)
    · intro hvan
      rw [hWf]
      apply hc_van fc
      intro g y hyB
      obtain ⟨X, hXCM, rfl⟩ := hyB
      change f ((eE_coord i₀).symm (ACoord i₀ g.1 (jCoord i₀ X))) = 0
      rw [ACoord_jCoord, ← hj_eq_coord, (eE_coord i₀).symm_apply_apply]
      exact hvan X hXCM g.1 g.2
  · -- ft preserves IsLocallyConstant ∧ HasCompactSupport
    intro φ hφ_lc hφ_cs
    let φc : DE := ⟨fun v => φ ((eV_coord i₀).symm v), (mem_testSpan_iff _).mpr
      ⟨hφ_lc.comp_continuous (eV_coord i₀).symm.continuous,
        hφ_cs.comp_homeomorph (eV_coord i₀).symm⟩⟩
    have hft_eq : ft φ = fun X : E => (𝓕 φc).val (eE_coord i₀ X) := by
      funext X
      exact ft_eq_const_mul_ftPi i₀ μ cμ hmap_μ hψ_cont hφ_lc hφ_cs X
    have h𝓕 := (mem_testSpan_iff (𝓕 φc).val).mp (𝓕 φc).property
    rw [hft_eq]
    exact ⟨h𝓕.1.comp_continuous (eE_coord i₀).continuous, h𝓕.2.comp_homeomorph (eE_coord i₀)⟩
  · -- Escaping frequency witness near 0 in V
    intro U hU h0U A _
    let Uc : Set Ec := (eV_coord i₀).symm ⁻¹' U
    have hUc_open : IsOpen Uc := hU.preimage (eV_coord i₀).symm.continuous
    have h0Uc : (0 : Ec) ∈ Uc := by
      change (eV_coord i₀).symm 0 ∈ U
      have h0 : (eV_coord (F := F) i₀).symm 0 = 0 := by
        apply (eV_coord i₀).injective
        rw [(eV_coord i₀).apply_symm_apply, eV_coord_zero]
      rwa [h0]
    obtain ⟨n₁, hn₁⟩ := hCball_basis Uc hUc_open h0Uc
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt A
    let n : ℕ := max n₁ n₂
    have hn₁_le : n₁ ≤ n := le_max_left _ _
    have hn₂_le : n₂ ≤ n := le_max_right _ _
    have hCn_sub : Cball n ⊆ Uc := (ballPi_mono hq hπ (by omega)).trans hn₁
    have hφ0_n := (mem_testSpan_iff (φ0 n).val).mp (φ0 n).property
    let φ : V → ℂ := fun y => (φ0 n).val (eV_coord i₀ y)
    have hφ_lc : IsLocallyConstant φ := hφ0_n.1.comp_continuous (eV_coord i₀).continuous
    have hφ_cs : HasCompactSupport φ := hφ0_n.2.comp_homeomorph (eV_coord i₀)
    refine ⟨φ, hφ_lc, hφ_cs, ?_, ?_, ?_⟩
    · intro y hy
      rw [Function.mem_support] at hy
      have hmem : eV_coord i₀ y ∈ Cball n := (hφ0_prop n).2.2.2.2.1 (subset_tsupport _ hy)
      have hUc_mem : eV_coord i₀ y ∈ Uc := hCn_sub hmem
      change (eV_coord i₀).symm (eV_coord i₀ y) ∈ U at hUc_mem
      rwa [(eV_coord i₀).symm_apply_apply] at hUc_mem
    · intro y
      exact (hφ0_prop n).2.2.2.2.2.1 (eV_coord i₀ y)
    · have hpull_ft : pullE (ft φ) = (𝓕 (φ0 n)).val := by
        funext v
        change ft φ ((eE_coord i₀).symm v) = (𝓕 (φ0 n)).val v
        dsimp only [ft]
        rw [ft_eq_const_mul_ftPi i₀ μ cμ hmap_μ hψ_cont hφ_lc hφ_cs ((eE_coord i₀).symm v),
          (eE_coord i₀).apply_symm_apply]
        have hcomp : (fun w => φ ((eV_coord i₀).symm w)) = (φ0 n).val := by
          funext w; simp [φ]
        rw [hcomp]; rfl
      have hW_eq : W (ft φ) = (n + 1 : ℂ) := by
        change Wc (pullE (ft φ)) = (n + 1 : ℂ)
        rw [hpull_ft, hWc_ext (𝓕 (φ0 n)), (hφ0_prop n).2.2.2.2.2.2.2.2.2]
      rw [hW_eq]
      have hnorm : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
        rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hnorm]
      have hle : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂_le
      linarith
