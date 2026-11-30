import Lib.ClassField.Places.DecompositionCompletion
import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.ClassField.Places.ValuationSubrings
import Lib.General.NumberTheory.CMFields
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Totally real base fields: discriminant radical, maximal abelian subfield, Frobenius and averaging

Basic invariants of a totally real number field `k` used in the ERH generalisation:

* `New.discrRad k`: the radical `rad(d_k)` of the absolute discriminant of `k` (`1` for `k = ℚ`).
* `New.abelianSubfield k`: the maximal cyclotomic/abelian subfield `k^ab` of `k` (`⊤` for `k = ℚ`).
* `New.abelianConductor k`: the least positive conductor `f(k^ab)` with `k^ab ⊆ ℚ(ζ_{f(k^ab)})`
  (`1` for `k = ℚ`).
* `New.galoisClosureC k`: the Galois closure `k̃` of `k` inside `ℂ`.
* `New.frobAt k`, `New.frobPlace k`: the Frobenius automorphism `Frob_ι ∈ Gal(k̃/ℚ)` at a `p`-adic
  place `ιₚ : ℂ →+* ℂ_[p]`, and its action on the real places of `k`.
* `New.SplitsCompletely L p`: every finite place of `L` above `p` has norm `p` and is unramified.
* `New.primeBelow ς₀`: the prime `𝔮_ι` of `k` at which a real place `ς₀` meets a `p`-adic place `ιₚ`.
* `New.finPlacesAbove k p`, `New.avgOverPrimesAbove k p g`: the finite set of places of `k` above a
  rational prime `p`, and the weighted average `∑_{𝔮 ∣ p} (e(𝔮) f(𝔮) / [k : ℚ]) g(𝔮)`.
* `New.minkowskiNormBound k`, `New.gainScalarConst k`: explicit constants depending only on `k`
  controlling ideal-class representatives and the Minkowski box bound `C_k = log |d_k| / (2 n_k)`
  in Lemma `lem:cB` (`New.exists_invGainFactor`).
-/

noncomputable section

namespace New

open NumberField InfinitePlace Ideal Module Algebra Finset
open scoped Classical

/-! ## Discriminant radical -/

section DiscrRad

variable (k : Type) [Field k] [NumberField k]

/-- The radical `rad(d_k)` of the discriminant of a number field `k`: the product of the distinct
rational primes dividing `|discr k|`. Equals `1` for `k = ℚ`. -/
def discrRad : ℕ := (NumberField.discr k).natAbs.primeFactors.prod id

lemma discrRad_pos : 0 < discrRad k :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

instance : NeZero (discrRad k) := ⟨(discrRad_pos k).ne'⟩

lemma discrRad_dvd_natAbs_discr : discrRad k ∣ (NumberField.discr k).natAbs :=
  Nat.prod_primeFactors_dvd _

lemma prime_dvd_discrRad_iff {p : ℕ} (hp : p.Prime) :
    p ∣ discrRad k ↔ (p : ℤ) ∣ NumberField.discr k := by
  have h_ne : (NumberField.discr k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
  rw [Int.ofNat_dvd_left, discrRad]
  constructor
  · intro h
    exact h.trans (Nat.prod_primeFactors_dvd _)
  · intro h
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.2 ⟨hp, h, h_ne⟩)

@[simp]
lemma discrRad_rat : discrRad ℚ = 1 := by
  simp [discrRad]

end DiscrRad

/-! ## Maximal abelian (cyclotomic) subfield and its conductor -/

section AbelianSubfield

open IsCyclotomicExtension

lemma cycloField_mono_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    cycloField m ≤ cycloField n := by
  intro x hx g
  have h_mem : g.1 ∈ cycloGalGroup m := by
    change cyclotomicCharMod Ω m g.1 = 1
    ext
    simpa using cyclotomicCharMod_eq_of_dvd (a := 1) h
      (by simp [show cyclotomicCharMod Ω n g.1 = 1 from g.2])
  exact hx ⟨g.1, h_mem⟩

lemma map_mem_cycloField_iff (N : ℕ) [NeZero N] (σ : Gal(Ω/ℚ)) (x : Ω) :
    σ x ∈ cycloField N ↔ x ∈ cycloField N := by
  have h_fwd (τ : Gal(Ω/ℚ)) {y : Ω} (hy : y ∈ cycloField N) : τ y ∈ cycloField N := by
    intro g
    have h_conj : τ⁻¹ * g.1 * τ ∈ cycloGalGroup N := by
      change cyclotomicCharMod Ω N (τ⁻¹ * g.1 * τ) = 1
      rw [map_mul, map_mul, map_inv, show cyclotomicCharMod Ω N g.1 = 1 from g.2, mul_one,
        inv_mul_cancel]
    have h_fix : (τ⁻¹ * g.1 * τ) y = y := hy ⟨τ⁻¹ * g.1 * τ, h_conj⟩
    change g.1 (τ y) = τ y
    calc g.1 (τ y) = τ ((τ⁻¹ * g.1 * τ) y) := by simp [AlgEquiv.mul_apply]
      _ = τ y := by rw [h_fix]
  exact ⟨fun h ↦ by simpa using h_fwd σ⁻¹ h, h_fwd σ⟩

lemma exists_gal_comp_eq {k : Type} [Field k] [NumberField k] (φ ψ : k →+* Ω) :
    ∃ σ : Gal(Ω/ℚ), ∀ x : k, σ (φ x) = ψ x := by
  let φₐ : k →ₐ[ℚ] Ω := φ.toRatAlgHom
  let ψₐ : k →ₐ[ℚ] Ω := ψ.toRatAlgHom
  let e : φₐ.fieldRange ≃ₐ[ℚ] ψₐ.fieldRange :=
    (AlgEquiv.ofInjectiveField φₐ).symm.trans (AlgEquiv.ofInjectiveField ψₐ)
  let σ : Gal(Ω/ℚ) := e.liftNormal Ω
  refine ⟨σ, fun x ↦ ?_⟩
  have hx := e.liftNormal_commutes Ω ⟨φₐ x, ⟨x, rfl⟩⟩
  have he : (e ⟨φₐ x, ⟨x, rfl⟩⟩ : Ω) = ψₐ x := by
    have h1 : (AlgEquiv.ofInjectiveField φₐ) x = ⟨φₐ x, ⟨x, rfl⟩⟩ := rfl
    have h2 : (AlgEquiv.ofInjectiveField φₐ).symm ⟨φₐ x, ⟨x, rfl⟩⟩ = x := by
      rw [← h1, AlgEquiv.symm_apply_apply]
    change ((AlgEquiv.ofInjectiveField ψₐ)
      ((AlgEquiv.ofInjectiveField φₐ).symm ⟨φₐ x, ⟨x, rfl⟩⟩) : Ω) = ψₐ x
    rw [h2]
    rfl
  exact hx.trans he

variable (k : Type) [Field k] [NumberField k]

/-- The maximal cyclotomic/abelian subfield `k^ab = k ∩ ℚ^ab` of a number field `k`. -/
def abelianSubfield : IntermediateField ℚ k where
  carrier := {x : k | ∃ (N : ℕ) (_ : NeZero N), Ω.fieldEmb k x ∈ cycloField N}
  mul_mem' := by
    rintro x y ⟨N, hN, hx⟩ ⟨M, hM, hy⟩
    refine ⟨N * M, inferInstance, ?_⟩
    rw [map_mul]
    exact mul_mem (cycloField_mono_of_dvd (dvd_mul_right N M) hx)
      (cycloField_mono_of_dvd (dvd_mul_left M N) hy)
  one_mem' := ⟨1, inferInstance, by simp⟩
  add_mem' := by
    rintro x y ⟨N, hN, hx⟩ ⟨M, hM, hy⟩
    refine ⟨N * M, inferInstance, ?_⟩
    rw [map_add]
    exact add_mem (cycloField_mono_of_dvd (dvd_mul_right N M) hx)
      (cycloField_mono_of_dvd (dvd_mul_left M N) hy)
  zero_mem' := ⟨1, inferInstance, by simp⟩
  inv_mem' := by
    rintro x ⟨N, hN, hx⟩
    exact ⟨N, hN, by simpa using inv_mem hx⟩
  algebraMap_mem' q := ⟨1, inferInstance, by simp [map_ratCast]⟩

lemma mem_abelianSubfield_iff {k : Type} [Field k] [NumberField k] (φ : k →+* Ω) (x : k) :
    x ∈ abelianSubfield k ↔ ∃ (N : ℕ) (_ : NeZero N), φ x ∈ cycloField N := by
  obtain ⟨σ, hσ⟩ := exists_gal_comp_eq (Ω.fieldEmb k) φ
  constructor
  · rintro ⟨N, hN, hx⟩
    exact ⟨N, hN, by rw [← hσ x]; exact (map_mem_cycloField_iff N σ _).2 hx⟩
  · rintro ⟨N, hN, hx⟩
    exact ⟨N, hN, (map_mem_cycloField_iff N σ _).1 (by rwa [hσ x])⟩

lemma exists_pos_forall_mem_cycloField :
    ∃ (f : ℕ), 0 < f ∧ ∀ (_ : NeZero f) (x : abelianSubfield k),
      Ω.fieldEmb k x.1 ∈ cycloField f := by
  let b := Module.finBasis ℚ (abelianSubfield k)
  have h_each (i : _) : ∃ N : ℕ, 0 < N ∧ ∀ (_ : NeZero N), Ω.fieldEmb k (b i).1 ∈ cycloField N := by
    obtain ⟨N, hN, hmem⟩ := (b i).2
    exact ⟨N, NeZero.pos N, fun _ ↦ hmem⟩
  choose N hN_pos hN_mem using h_each
  let f : ℕ := ∏ i, N i
  have hf_pos : 0 < f := Finset.prod_pos fun i _ ↦ hN_pos i
  refine ⟨f, hf_pos, fun _ x ↦ ?_⟩
  have hx_eq : (x : k) = ∑ i, (b.repr x i) • (b i : k) := by
    have := congrArg (abelianSubfield k).val (b.sum_repr x)
    simpa only [map_sum, map_smul, IntermediateField.coe_val] using this.symm
  rw [hx_eq, map_sum]
  refine sum_mem fun i _ ↦ ?_
  have h_smul : Ω.fieldEmb k ((b.repr x i) • (b i : k)) =
      algebraMap ℚ Ω (b.repr x i) * Ω.fieldEmb k (b i : k) := by
    simp [Algebra.smul_def, map_mul, map_ratCast]
  rw [h_smul]
  have : NeZero (N i) := ⟨(hN_pos i).ne'⟩
  exact mul_mem ((cycloField f).algebraMap_mem _)
    (cycloField_mono_of_dvd (Finset.dvd_prod_of_mem N (mem_univ i)) (hN_mem i inferInstance))

/-- The conductor `f(k^ab)` of the maximal abelian subfield of `k`: the least positive integer `f`
such that `k^ab` embeds into `ℚ(ζ_f)`. Equals `1` for `k = ℚ`. -/
def abelianConductor : ℕ := Nat.find (exists_pos_forall_mem_cycloField k)

lemma abelianConductor_pos : 0 < abelianConductor k :=
  (Nat.find_spec (exists_pos_forall_mem_cycloField k)).1

instance : NeZero (abelianConductor k) := ⟨(abelianConductor_pos k).ne'⟩

lemma map_mem_cycloField_abelianConductor {k : Type} [Field k] [NumberField k] (φ : k →+* Ω)
    {x : k} (hx : x ∈ abelianSubfield k) :
    φ x ∈ cycloField (abelianConductor k) := by
  obtain ⟨σ, hσ⟩ := exists_gal_comp_eq (Ω.fieldEmb k) φ
  rw [← hσ x, map_mem_cycloField_iff]
  exact (Nat.find_spec (exists_pos_forall_mem_cycloField k)).2
    (inferInstance : NeZero (abelianConductor k)) ⟨x, hx⟩

lemma map_mem_cycloField_of_abelianConductor_dvd {k : Type} [Field k] [NumberField k] {N : ℕ}
    [NeZero N] (h : abelianConductor k ∣ N) (φ : k →+* Ω) {x : k} (hx : x ∈ abelianSubfield k) :
    φ x ∈ cycloField N :=
  cycloField_mono_of_dvd h (map_mem_cycloField_abelianConductor φ hx)

@[simp]
lemma abelianSubfield_rat : abelianSubfield ℚ = ⊤ := by
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  exact ⟨1, inferInstance, by simp⟩

@[simp]
lemma abelianConductor_rat : abelianConductor ℚ = 1 := by
  have h1 : 0 < (1 : ℕ) ∧ ∀ (_ : NeZero 1) (x : abelianSubfield ℚ),
      Ω.fieldEmb ℚ x.1 ∈ cycloField 1 :=
    ⟨one_pos, fun _ x ↦ by simp⟩
  have h_le : abelianConductor ℚ ≤ 1 := Nat.find_min' (exists_pos_forall_mem_cycloField ℚ) h1
  have h_pos : 0 < abelianConductor ℚ := abelianConductor_pos ℚ
  omega

@[simp]
lemma finrank_abelianSubfield_rat : Module.finrank (abelianSubfield ℚ) ℚ = 1 := by
  have h_mul := Module.finrank_mul_finrank ℚ (abelianSubfield ℚ) ℚ
  rw [Module.finrank_self] at h_mul
  exact Nat.eq_one_of_mul_eq_one_left h_mul

@[simp]
lemma finrank_rat_abelianSubfield_rat : Module.finrank ℚ (abelianSubfield ℚ) = 1 := by
  have h_mul := Module.finrank_mul_finrank ℚ (abelianSubfield ℚ) ℚ
  rw [Module.finrank_self] at h_mul
  exact Nat.eq_one_of_mul_eq_one_right h_mul

/-- If `abelianSubfield k = ⊤`, then `[k : k^ab] = 1`. -/
lemma finrank_abelianSubfield_eq_one_of_eq_top {k : Type} [Field k] [NumberField k]
    (hk : abelianSubfield k = ⊤) : Module.finrank (abelianSubfield k) k = 1 := by
  have e : abelianSubfield k ≃ₐ[ℚ] k :=
    (IntermediateField.equivOfEq hk).trans IntermediateField.topEquiv
  have h1 : Module.finrank ℚ (abelianSubfield k) = Module.finrank ℚ k := e.toLinearEquiv.finrank_eq
  have h_mul := Module.finrank_mul_finrank ℚ (abelianSubfield k) k
  rw [h1] at h_mul
  exact mul_left_cancel₀ (Module.finrank_pos (R := ℚ) (M := k)).ne' (h_mul.trans (mul_one _).symm)

/-- Every abelian number field (`abelianSubfield k = ⊤`) is Galois over `ℚ`, since it embeds as a
subfield of the abelian cyclotomic extension `cycloField (abelianConductor k) / ℚ`. -/
lemma isGalois_of_abelianSubfield_eq_top {k : Type} [Field k] [NumberField k]
    (hk : abelianSubfield k = ⊤) : IsGalois ℚ k := by
  set N : ℕ := abelianConductor k
  let f : k →ₐ[ℚ] cycloField N :=
    (Ω.fieldEmb k).toRatAlgHom.codRestrict (cycloField N).toSubalgebra fun x ↦
      map_mem_cycloField_abelianConductor (Ω.fieldEmb k) (hk.symm ▸ trivial)
  let F : IntermediateField ℚ (cycloField N) := f.fieldRange
  have h_gal_N : IsGalois ℚ (cycloField N) := IsCyclotomicExtension.isGalois {N} ℚ (cycloField N)
  have h_comm (σ τ : Gal(cycloField N / ℚ)) : σ * τ = τ * σ := by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : cycloField N, IsPrimitiveRoot ζ N :=
      ⟨_, IsCyclotomicExtension.zeta_spec N ℚ _⟩
    have hσζ : IsPrimitiveRoot (σ ζ) N := hζ.map_of_injective σ.injective
    have hτζ : IsPrimitiveRoot (τ ζ) N := hζ.map_of_injective τ.injective
    obtain ⟨a, -, -, ha⟩ := hζ.isPrimitiveRoot_iff.1 hσζ
    obtain ⟨b, -, -, hb⟩ := hζ.isPrimitiveRoot_iff.1 hτζ
    have h_eq : (σ * τ) ζ = (τ * σ) ζ := by
      change σ (τ ζ) = τ (σ ζ)
      rw [← hb, ← ha, map_pow, map_pow, ← ha, ← hb, ← pow_mul, ← pow_mul, mul_comm]
    have h_top : Algebra.adjoin ℚ ({ζ} : Set (cycloField N)) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    let S : Subalgebra ℚ (cycloField N) := AlgHom.equalizer (σ * τ).toAlgHom (τ * σ).toAlgHom
    have hle : Algebra.adjoin ℚ ({ζ} : Set (cycloField N)) ≤ S := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact h_eq
    exact AlgEquiv.ext fun x ↦ hle (h_top.symm ▸ Algebra.mem_top)
  have h_closed (σ : Gal(cycloField N / ℚ)) {y : cycloField N} (hy : y ∈ F) : σ y ∈ F := by
    rw [← IsGalois.fixedField_fixingSubgroup F] at hy ⊢
    intro h
    change (h.1 * σ) y = σ y
    rw [h_comm h.1 σ]
    exact congrArg σ (hy h)
  have h_normal_F : Normal ℚ F := by
    refine ⟨fun x ↦ ?_⟩
    have h_split := Normal.splits (F := ℚ) (K := cycloField N) inferInstance (x : cycloField N)
    have h_mp : minpoly ℚ x = minpoly ℚ (x : cycloField N) := IntermediateField.minpoly_eq x
    rw [h_mp]
    have h_split' :
        ((minpoly ℚ (x : cycloField N)).map (algebraMap ℚ F)).map F.val.toRingHom |>.Splits := by
      rwa [Polynomial.map_map]
    refine h_split'.of_splits_map_of_injective F.val.injective fun r hr ↦ ?_
    have hr' : Polynomial.aeval r (minpoly ℚ (x : cycloField N)) = 0 := by
      rw [Polynomial.map_map] at hr
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact Polynomial.isRoot_of_mem_roots hr
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) hr'
    exact ⟨⟨σ x, h_closed σ x.2⟩, rfl⟩
  have h_gal_F : IsGalois ℚ F := {}
  let e : F ≃ₐ[ℚ] k := (AlgEquiv.ofInjectiveField f).symm
  exact IsGalois.of_algEquiv e

end AbelianSubfield

/-! ## Galois closure inside `ℂ` and Frobenius at a `p`-adic place -/

section GaloisClosureAndFrobenius

/-- If a monic polynomial `p` over `K` splits over `K`, then every root of `p.map f` in `L` is
the image under `f` of a root in `K`. -/
lemma exists_map_eq_of_splits {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {p : Polynomial K} (hp : p.Monic) (hs : p.Splits) {a : L} (ha : (p.map f).eval a = 0) :
    ∃ b : K, f b = a := by
  have hprod : p = (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    hs.eq_prod_roots_of_monic hp
  have h0 : (0 : L) ∈ (p.roots.map fun r ↦ a - f r) := by
    rw [hprod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at ha
    simpa [Multiset.map_map, Function.comp_def] using ha
  obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 h0
  exact ⟨b, (sub_eq_zero.1 hb).symm⟩

variable (k : Type) [Field k] [NumberField k]

/-- The Galois closure of `k` inside `Ω = AlgebraicClosure ℚ`. -/
def galoisClosureΩ : IntermediateField ℚ Ω :=
  IntermediateField.normalClosure ℚ (Ω.fieldEmb k).toRatAlgHom.fieldRange Ω

instance : FiniteDimensional ℚ (galoisClosureΩ k) := by
  have : FiniteDimensional ℚ (Ω.fieldEmb k).toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).toLinearEquiv.finiteDimensional
  exact normalClosure.is_finiteDimensional ℚ _ Ω

instance : Normal ℚ (galoisClosureΩ k) :=
  normalClosure.normal ℚ _ Ω

/-- The Galois closure `k̃ ⊂ ℂ` of a number field `k`: the image in `ℂ` of `galoisClosureΩ k`,
containing the image of every complex embedding `k →+* ℂ`. -/
def galoisClosureC : IntermediateField ℚ ℂ :=
  ((IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).comp (galoisClosureΩ k).val).fieldRange

instance : FiniteDimensional ℚ (galoisClosureC k) :=
  (AlgEquiv.ofInjectiveField ((IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).comp
    (galoisClosureΩ k).val)).toLinearEquiv.finiteDimensional

instance : NumberField (galoisClosureC k) where

instance : Normal ℚ (galoisClosureC k) :=
  Normal.of_algEquiv (AlgEquiv.ofInjectiveField
    ((IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).comp (galoisClosureΩ k).val))

instance : IsGalois ℚ (galoisClosureC k) where

lemma mem_galoisClosureC (σ : k →+* ℂ) (x : k) : σ x ∈ galoisClosureC k := by
  let K₀ : IntermediateField ℚ Ω := (Ω.fieldEmb k).toRatAlgHom.fieldRange
  let x₀ : K₀ := ⟨Ω.fieldEmb k x, ⟨x, rfl⟩⟩
  have hx₀_mem : (x₀ : Ω) ∈ galoisClosureΩ k :=
    IntermediateField.le_normalClosure K₀ x₀.2
  let y₀ : galoisClosureΩ k := ⟨x₀.1, hx₀_mem⟩
  let P : Polynomial ℚ := minpoly ℚ x
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hmin : minpoly ℚ y₀ = P := by
    have h1 : minpoly ℚ (Ω.fieldEmb k x) = minpoly ℚ y₀ :=
      minpoly.algHom_eq (galoisClosureΩ k).val (galoisClosureΩ k).val.injective y₀
    have h2 : minpoly ℚ (Ω.fieldEmb k x) = minpoly ℚ x :=
      minpoly.algHom_eq (Ω.fieldEmb k).toRatAlgHom (Ω.fieldEmb k).toRatAlgHom.injective x
    exact h1.symm.trans h2
  have hsplits : (P.map (algebraMap ℚ (galoisClosureΩ k))).Splits := by
    rw [← hmin]
    exact Normal.splits (F := ℚ) (K := galoisClosureΩ k) inferInstance y₀
  let emb : galoisClosureΩ k →+* ℂ :=
    ((IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).comp (galoisClosureΩ k).val).toRingHom
  have h_eval : ((P.map (algebraMap ℚ (galoisClosureΩ k))).map emb).eval (σ x) = 0 := by
    rw [Polynomial.map_map, show emb.comp (algebraMap ℚ (galoisClosureΩ k)) = algebraMap ℚ ℂ from
      RingHom.ext fun q ↦ by simp [emb], Polynomial.eval_map, ← Polynomial.aeval_def]
    have h0 : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
    have h1 : σ (Polynomial.aeval x P) = 0 := by rw [h0, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    rw [Polynomial.aeval_def]
    have hcomp : σ.comp (algebraMap ℚ k) = algebraMap ℚ ℂ := RingHom.ext fun q ↦ by simp
    rwa [hcomp] at h1
  obtain ⟨z, hz⟩ := exists_map_eq_of_splits emb (hP_monic.map _) hsplits h_eval
  exact ⟨z, hz⟩

/-- Lift a complex embedding `σ : k →+* ℂ` to a `ℚ`-algebra map into `galoisClosureC k`. -/
def toGaloisClosureC (σ : k →+* ℂ) : k →ₐ[ℚ] galoisClosureC k :=
  σ.toRatAlgHom.codRestrict (galoisClosureC k).toSubalgebra (mem_galoisClosureC k σ)

/-- Every element of a number field `F ⊆ ℂ`, mapped into `ℂ_[p]` by `ιₚ : ℂ →+* ℂ_[p]`, lands in
the algebraic closure `PadicAlgCl p ⊆ ℂ_[p]`. -/
lemma exists_padicAlgCl_eq {F : IntermediateField ℚ ℂ} [NumberField F] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (x : F) :
    ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y = ιₚ (x : ℂ) := by
  let P : Polynomial ℚ := minpoly ℚ x
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hsplits : (P.map (algebraMap ℚ (PadicAlgCl p))).Splits := IsAlgClosed.splits _
  have h_eval : ((P.map (algebraMap ℚ (PadicAlgCl p))).map
      (algebraMap (PadicAlgCl p) ℂ_[p])).eval (ιₚ (x : ℂ)) = 0 := by
    rw [Polynomial.map_map, show (algebraMap (PadicAlgCl p) ℂ_[p]).comp
        (algebraMap ℚ (PadicAlgCl p)) = algebraMap ℚ ℂ_[p] from RingHom.ext fun q ↦ by simp,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    have h0 : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
    have h1 : (ιₚ.comp F.val.toRingHom) (Polynomial.aeval x P) = 0 := by rw [h0, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    rw [Polynomial.aeval_def]
    have hcomp : (ιₚ.comp F.val.toRingHom).comp (algebraMap ℚ F) = algebraMap ℚ ℂ_[p] :=
      RingHom.ext fun q ↦ by simp
    rwa [hcomp] at h1
  exact exists_map_eq_of_splits (algebraMap (PadicAlgCl p) ℂ_[p]) (hP_monic.map _) hsplits h_eval

/-- Restriction of `ιₚ : ℂ →+* ℂ_[p]` to a number field `F ⊆ ℂ`, landing in `PadicAlgCl p`. -/
def padicEmbOfPlace (F : IntermediateField ℚ ℂ) [NumberField F] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] : F →ₐ[ℚ] PadicAlgCl p where
  toFun x := (exists_padicAlgCl_eq x).choose
  map_one' := (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by
    rw [map_one, (exists_padicAlgCl_eq (1 : F)).choose_spec]; simp)
  map_mul' a b := (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by
    rw [map_mul, (exists_padicAlgCl_eq (a * b)).choose_spec,
      (exists_padicAlgCl_eq a).choose_spec, (exists_padicAlgCl_eq b).choose_spec]
    simp)
  map_zero' := (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by
    rw [map_zero, (exists_padicAlgCl_eq (0 : F)).choose_spec]; simp)
  map_add' a b := (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by
    rw [map_add, (exists_padicAlgCl_eq (a + b)).choose_spec,
      (exists_padicAlgCl_eq a).choose_spec, (exists_padicAlgCl_eq b).choose_spec]
    simp)
  commutes' q := (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by
    rw [(exists_padicAlgCl_eq (algebraMap ℚ F q)).choose_spec]
    simp)

lemma algebraMap_padicEmbOfPlace (F : IntermediateField ℚ ℂ) [NumberField F] {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (x : F) :
    algebraMap (PadicAlgCl p) ℂ_[p] (padicEmbOfPlace F x) = ιₚ (x : ℂ) :=
  (exists_padicAlgCl_eq x).choose_spec

lemma frobAtEmb_mem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} [Fact p.Prime]
    (e : L →ₐ[ℚ] PadicAlgCl p) (φ : Gp p) (x : L) :
    (φ.toAlgHom.restrictScalars ℚ) (e x) ∈ e.fieldRange := by
  let φ_rat : PadicAlgCl p →ₐ[ℚ] PadicAlgCl p := φ.toAlgHom.restrictScalars ℚ
  let P : Polynomial ℚ := minpoly ℚ x
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hsplits : (P.map (algebraMap ℚ L)).Splits := Normal.splits (F := ℚ) (K := L) inferInstance x
  have h_eval : ((P.map (algebraMap ℚ L)).map e.toRingHom).eval (φ_rat (e x)) = 0 := by
    rw [Polynomial.map_map, show e.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ (PadicAlgCl p)
      from RingHom.ext fun q ↦ by simp, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h0 : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
    have h1 : (φ_rat.comp e) (Polynomial.aeval x P) = 0 := by rw [h0, map_zero]
    simpa [Polynomial.aeval_algHom_apply] using h1
  obtain ⟨z, hz⟩ := exists_map_eq_of_splits e.toRingHom (hP_monic.map _) hsplits h_eval
  exact ⟨z, hz⟩

/-- A chosen Frobenius automorphism `Frob_e ∈ Gal(L/ℚ)` of any Galois number field `L` along an
embedding `e : L →ₐ[ℚ] PadicAlgCl p`, obtained by restricting the chosen `p`-Frobenius of
`Gal(ℚ̄_p/ℚ_p)` along `e`. -/
def frobAtEmb {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} [Fact p.Prime]
    (e : L →ₐ[ℚ] PadicAlgCl p) : Gal(L/ℚ) :=
  let φ : Gp p := (IsLocalGalois.exists_isFrob (Γ := Gp p) (K := ℚ_[p]) (A := intQpBar p)).choose
  let f : L →ₐ[ℚ] L := (AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp
    (((φ.toAlgHom.restrictScalars ℚ).comp e).codRestrict e.fieldRange.toSubalgebra
      (frobAtEmb_mem e φ))
  AlgEquiv.ofBijective f ⟨f.injective, LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective⟩

lemma frobAtEmb_apply {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} [Fact p.Prime]
    (e : L →ₐ[ℚ] PadicAlgCl p) (x : L) :
    e (frobAtEmb e x) =
      (IsLocalGalois.exists_isFrob (Γ := Gp p) (K := ℚ_[p]) (A := intQpBar p)).choose (e x) := by
  let φ : Gp p := (IsLocalGalois.exists_isFrob (Γ := Gp p) (K := ℚ_[p]) (A := intQpBar p)).choose
  let hm := frobAtEmb_mem e φ x
  change e ((AlgEquiv.ofInjectiveField e).symm ⟨φ (e x), hm⟩) = φ (e x)
  have h_eq : (AlgEquiv.ofInjectiveField e)
      ((AlgEquiv.ofInjectiveField e).symm ⟨φ (e x), hm⟩) = ⟨φ (e x), hm⟩ :=
    AlgEquiv.apply_symm_apply _ _
  exact congrArg Subtype.val h_eq

lemma frobAtEmb_spec {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} [Fact p.Prime]
    (e : L →ₐ[ℚ] PadicAlgCl p) (x : 𝓞 L) :
    ‖e (frobAtEmb e (x : L)) - e (x : L) ^ p‖ < 1 := by
  let φ : Gp p := (IsLocalGalois.exists_isFrob (Γ := Gp p) (K := ℚ_[p]) (A := intQpBar p)).choose
  have hφ : IsFrob (intQpBar p) p φ := by
    have h0 := (IsLocalGalois.exists_isFrob (Γ := Gp p) (K := ℚ_[p]) (A := intQpBar p)).choose_spec
    convert h0
    exact Selmer.residueCard_padic.symm
  rw [frobAtEmb_apply]
  change ‖φ (e (x : L)) - e (x : L) ^ p‖ < 1
  have h_int : (intQpBar p).valuation (e (x : L)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    exact norm_le_one_of_isIntegral e.toRingHom x.prop
  have h_lt : (intQpBar p).valuation (φ (e (x : L)) - e (x : L) ^ p) < 1 :=
    hφ.valuation_sub_pow_lt_one h_int
  by_cases hz : φ (e (x : L)) - e (x : L) ^ p = 0
  · simp [hz]
  · have h_not_inv : (φ (e (x : L)) - e (x : L) ^ p)⁻¹ ∉ intQpBar p := by
      intro hmem
      have hle : (intQpBar p).valuation (φ (e (x : L)) - e (x : L) ^ p)⁻¹ ≤ 1 :=
        (ValuationSubring.valuation_le_one_iff _ _).2 hmem
      have hval_ne : (intQpBar p).valuation (φ (e (x : L)) - e (x : L) ^ p) ≠ 0 := by
        simpa using hz
      have hge : 1 ≤ (intQpBar p).valuation (φ (e (x : L)) - e (x : L) ^ p) := by
        rw [map_inv₀] at hle
        exact (inv_le_one_iff₀.1 hle).resolve_left (not_le.2 (zero_lt_iff.2 hval_ne))
      exact not_lt_of_ge hge h_lt
    have hgt : 1 < ‖(φ (e (x : L)) - e (x : L) ^ p)⁻¹‖ := not_le.1 h_not_inv
    rw [_root_.norm_inv] at hgt
    exact (one_lt_inv₀ (norm_pos_iff.2 hz)).1 hgt

/-- Exact conjugation covariance of `frobAtEmb` (valid at every prime `p`, ramified or unramified):
precomposing `e : L →ₐ[ℚ] PadicAlgCl p` with `σ ∈ Gal(L/ℚ)` conjugates `frobAtEmb e` to
`σ⁻¹ * frobAtEmb e * σ`. -/
lemma frobAtEmb_comp_algEquiv {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ}
    [Fact p.Prime] (e : L →ₐ[ℚ] PadicAlgCl p) (σ : Gal(L/ℚ)) :
    frobAtEmb (e.comp σ.toAlgHom) = σ⁻¹ * frobAtEmb e * σ := by
  ext x
  apply e.injective
  have h1 := frobAtEmb_apply (e.comp σ.toAlgHom) x
  have h2 := frobAtEmb_apply e (σ x)
  change e (σ (frobAtEmb (e.comp σ.toAlgHom) x)) = _ at h1
  have h3 : σ (frobAtEmb (e.comp σ.toAlgHom) x) = frobAtEmb e (σ x) :=
    e.injective (h1.trans h2.symm)
  have h4 := congrArg σ.symm h3
  rw [AlgEquiv.symm_apply_apply] at h4
  change e (frobAtEmb (e.comp σ.toAlgHom) x) = e (σ.symm (frobAtEmb e (σ x)))
  exact congrArg e h4

/-- A chosen Frobenius automorphism `Frob_ι ∈ Gal(F/ℚ)` of a Galois number field `F ⊆ ℂ` at a
`p`-adic place `ιₚ : ℂ →+* ℂ_[p]`, obtained by restricting a `p`-Frobenius of `Gal(ℚ̄_p/ℚ_p)` along
`padicEmbOfPlace F`. -/
def frobAtGal (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] : Gal(F/ℚ) :=
  frobAtEmb (padicEmbOfPlace F)

lemma frobAtGal_spec (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F] {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (x : 𝓞 F) :
    ‖ιₚ ((frobAtGal F (x : F) : ℂ) - (x : ℂ) ^ p)‖ < 1 := by
  have h_map : algebraMap (PadicAlgCl p) ℂ_[p]
      (padicEmbOfPlace F (frobAtGal F (x : F)) - padicEmbOfPlace F (x : F) ^ p) =
      ιₚ ((frobAtGal F (x : F) : ℂ) - (x : ℂ) ^ p) := by
    rw [map_sub, map_pow, algebraMap_padicEmbOfPlace, algebraMap_padicEmbOfPlace, map_sub, map_pow]
  rw [← h_map, norm_algebraMap']
  exact frobAtEmb_spec (padicEmbOfPlace F) x

/-- The Frobenius automorphism `Frob_ι ∈ Gal(k̃/ℚ)` of the Galois closure of `k` at `ιₚ`. -/
def frobAt {p : ℕ} [Fact p.Prime] [PadicPlace p] : Gal(galoisClosureC k / ℚ) :=
  frobAtGal (galoisClosureC k)

/-- The action `ς ↦ Frob_ι^e ∘ ς` of `Frob_ι^e` on the real places of a totally real field `k`. -/
def frobPlace {p : ℕ} [Fact p.Prime] [PadicPlace p] (e : ℕ) (ς : InfinitePlace k) :
    InfinitePlace k :=
  InfinitePlace.mk ((galoisClosureC k).val.comp ((frobAt k ^ e).toAlgHom.comp
    (toGaloisClosureC k ς.embedding))).toRingHom

@[simp]
lemma frobPlace_rat {p : ℕ} [Fact p.Prime] [PadicPlace p] (e : ℕ) (ς : InfinitePlace ℚ) :
    frobPlace ℚ e ς = ς :=
  Subsingleton.elim _ _

end GaloisClosureAndFrobenius

/-! ## Complete splitting, prime below a `p`-adic place, and weighted averaging -/

section PlacesAndAveraging

/-- A rational prime `p` splits completely in a number field `L`: every finite place `w` of `L`
above `p` has absolute norm `p` and is unramified over `p`. -/
def SplitsCompletely (L : Type) [Field L] [NumberField L] (p : ℕ) : Prop :=
  ∀ w : FinPlace L, (p : 𝓞 L) ∈ w.asIdeal → w.q = p ∧ (p : 𝓞 L) ∉ w.asIdeal ^ 2

lemma SplitsCompletely.q_eq {L : Type} [Field L] [NumberField L] {p : ℕ}
    (h : SplitsCompletely L p) {w : FinPlace L} (hw : (p : 𝓞 L) ∈ w.asIdeal) : w.q = p :=
  (h w hw).1

lemma SplitsCompletely.notMem_sq {L : Type} [Field L] [NumberField L] {p : ℕ}
    (h : SplitsCompletely L p) {w : FinPlace L} (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    (p : 𝓞 L) ∉ w.asIdeal ^ 2 :=
  (h w hw).2

/-- The prime ideal `𝔮_ι = {x ∈ 𝓞 k | ‖ιₚ (ς₀ x)‖ < 1}` of `k` at which a real embedding `ς₀` meets
a `p`-adic place `ιₚ : ℂ →+* ℂ_[p]`. -/
def primeBelow {k : Type} [Field k] [NumberField k] (ς₀ : InfinitePlace k)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] : FinPlace k where
  asIdeal :=
    { carrier := {x : 𝓞 k | ‖ιₚ (ς₀.embedding (x : k))‖ < 1}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx ↦ by
        simp only [smul_eq_mul, Set.mem_ofPred_eq, map_mul, norm_mul] at hx ⊢
        have hc : ‖ιₚ (ς₀.embedding (c : k))‖ ≤ 1 :=
          norm_le_one_of_isIntegral (ιₚ.comp ς₀.embedding) c.prop
        calc ‖ιₚ (ς₀.embedding (c : k))‖ * ‖ιₚ (ς₀.embedding (x : k))‖
            ≤ 1 * ‖ιₚ (ς₀.embedding (x : k))‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          _ < 1 := by simpa using hx }
  isPrime := by
    refine ⟨?_, fun {x y} hxy ↦ ?_⟩
    · intro htop
      have h1 : ‖ιₚ (ς₀.embedding ((1 : 𝓞 k) : k))‖ < 1 := (Ideal.eq_top_iff_one _).1 htop
      simp at h1
    · by_contra h
      push Not at h
      obtain ⟨hx, hy⟩ := h
      have hmul : ‖ιₚ (ς₀.embedding ((x * y : 𝓞 k) : k))‖ < 1 := hxy
      simp only [map_mul, norm_mul] at hmul
      have hge : 1 ≤ ‖ιₚ (ς₀.embedding (x : k))‖ * ‖ιₚ (ς₀.embedding (y : k))‖ :=
        one_le_mul_of_one_le_of_one_le (not_lt.1 hx) (not_lt.1 hy)
      linarith
  ne_bot := by
    intro hbot
    have hp_mem : (p : 𝓞 k) ∈ ({x : 𝓞 k | ‖ιₚ (ς₀.embedding (x : k))‖ < 1} : Set (𝓞 k)) := by
      simp [norm_p_eq_inv, inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt : (1 : ℝ) < p)]
    have hp_zero : (p : 𝓞 k) = 0 := by
      have : (p : 𝓞 k) ∈ (⊥ : Ideal (𝓞 k)) := hbot ▸ hp_mem
      simpa using this
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hp_zero)

lemma natCast_mem_primeBelow {k : Type} [Field k] [NumberField k] (ς₀ : InfinitePlace k)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] :
    (p : 𝓞 k) ∈ (primeBelow ς₀ (p := p)).asIdeal := by
  change ‖ιₚ (ς₀.embedding ((p : 𝓞 k) : k))‖ < 1
  simp [norm_p_eq_inv, inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt : (1 : ℝ) < p)]

lemma finite_finPlacesAbove (k : Type) [Field k] [NumberField k] {p : ℕ} (hp : p.Prime) :
    {w : FinPlace k | (p : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have hp0 : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hfin : ((UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {(p : 𝓞 k)})).toFinset : Set (Ideal (𝓞 k))).Finite :=
    Finset.finite_toSet _
  refine (hfin.preimage (fun a _ b _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
  intro w hw
  have hdvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 k)} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)
  have hne : Ideal.span {(p : 𝓞 k)} ≠ 0 := by simp [hp0]
  obtain ⟨q, hq_mem, hq_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne w.irreducible hdvd
  have h_eq : q = w.asIdeal := (associated_iff_eq.1 hq_assoc).symm
  subst h_eq
  exact Multiset.mem_toFinset.2 hq_mem

/-- The finite set of finite places of a number field `k` dividing a rational prime `p`. -/
def finPlacesAbove (k : Type) [Field k] [NumberField k] (p : ℕ) : Finset (FinPlace k) :=
  if hp : p.Prime then (finite_finPlacesAbove k hp).toFinset else ∅

lemma mem_finPlacesAbove_iff {k : Type} [Field k] [NumberField k] {p : ℕ} (hp : p.Prime)
    {w : FinPlace k} : w ∈ finPlacesAbove k p ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  simp [finPlacesAbove, hp]

/-- Local degree `e(w) * f(w) = [k_w : ℚ_p]` of a finite place `w` of `k`. -/
def FinPlace.localDeg {k : Type} [Field k] (w : FinPlace k) : ℕ :=
  w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ

/-- Weighted average `∑_{w ∣ p} (e(w) f(w) / [k : ℚ]) g(w)` over the finite places of `k` above a
rational prime `p`. For `k = ℚ` this is simply `g (p)`. -/
def avgOverPrimesAbove (k : Type) [Field k] [NumberField k] (p : ℕ) (g : FinPlace k → ℝ) : ℝ :=
  ∑ w ∈ finPlacesAbove k p, ((w.localDeg : ℝ) / Module.finrank ℚ k) * g w

/-- Explicit Minkowski norm bound `2^[k:ℚ] * |discr k|` (bounding norms of ideal-class
representatives, matching `New.minkowski_bound_le_two_pow_mul_discr`). -/
def minkowskiNormBound (k : Type) [Field k] [NumberField k] : ℕ :=
  2 ^ Module.finrank ℚ k * (NumberField.discr k).natAbs

/-- Explicit Minkowski box constant `C_k = log |discr k| / (2 * [k : ℚ])` from Lemma `lem:cB`
(`New.exists_invGainFactor`). Equals `0` for `k = ℚ`. -/
def gainScalarConst (k : Type) [Field k] [NumberField k] : ℝ :=
  Real.log |(NumberField.discr k : ℝ)| / (2 * Module.finrank ℚ k)

lemma gainScalarConst_nonneg (k : Type) [Field k] [NumberField k] :
    0 ≤ gainScalarConst k := by
  have h1 : (1 : ℝ) ≤ |(NumberField.discr k : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)
  exact div_nonneg (Real.log_nonneg h1) (by positivity)

@[simp]
lemma gainScalarConst_rat : gainScalarConst ℚ = 0 := by
  simp [gainScalarConst]

/-! ## Complete-splitting arithmetic for CM fields (replaces `p ≡ 1 [MOD q₁ d]` in `WeilData`/`LiftChains`/`Columns`) -/

section SplitsCompletelyCM

open IsDedekindDomain

/-- If `p` splits completely in `L` and `w` lies above `p`, then `p` is a uniformiser at `w`:
`w.intValuation p = exp (-1)`. -/
lemma SplitsCompletely.intValuation_natCast {L : Type} [Field L] [NumberField L] {p : ℕ}
    (hp_split : SplitsCompletely L p) {w : FinPlace L} (hp_mem : (p : 𝓞 L) ∈ w.asIdeal) :
    w.intValuation (p : 𝓞 L) = WithZero.exp (-1) := by
  have hp_ne : (p : 𝓞 L) ≠ 0 := fun h0 ↦ hp_split.notMem_sq hp_mem (by rw [h0]; exact zero_mem _)
  have h_le : w.intValuation (p : 𝓞 L) ≤ WithZero.exp (-1) :=
    (w.intValuation_le_pow_iff_mem (p : 𝓞 L) 1).2 (by simpa using hp_mem)
  have h_not_le : ¬w.intValuation (p : 𝓞 L) ≤ WithZero.exp (-(2 : ℕ) : ℤ) := by
    rw [w.intValuation_le_pow_iff_mem]
    exact hp_split.notMem_sq hp_mem
  have h_eq : w.intValuation (p : 𝓞 L) =
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) : ℤ)) :=
    w.intValuation_eq_exp_neg_multiplicity hp_ne
  rw [h_eq] at h_le h_not_le ⊢
  have h1 : (1 : ℤ) ≤ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) := by
    have := WithZero.exp_le_exp.1 h_le
    omega
  have h2 : ¬(2 : ℤ) ≤ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) := by
    intro hge
    exact h_not_le (WithZero.exp_le_exp.2 (by omega))
  have hm : (multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) : ℤ) = 1 := by omega
  rw [hm]

/-- If a prime `p` splits completely in a number field `L`, the number of finite places of `L`
above `p` equals `[L : ℚ]`. -/
lemma SplitsCompletely.card_finPlacesAbove {L : Type} [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) (hp_split : SplitsCompletely L p) :
    #(finPlacesAbove L p) = Module.finrank ℚ L := by
  have hp_ne : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hI_ne : Ideal.span {(p : 𝓞 L)} ≠ 0 := by simp [hp_ne]
  -- Every prime factor of `(p)` in `𝓞 L` appears with multiplicity `1`.
  have h_count (q : Ideal (𝓞 L)) (hq : q ∈ UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {(p : 𝓞 L)})) :
      Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)})) = 1 := by
    have hq_prime : q.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
    have hq_ne_bot : q ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).ne_zero
    let w : FinPlace L := ⟨q, hq_prime, hq_ne_bot⟩
    have hw_dvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 L)} :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
    have hp_mem : (p : 𝓞 L) ∈ w.asIdeal :=
      (Ideal.span_singleton_le_iff_mem w.asIdeal).1 (Ideal.dvd_iff_le.1 hw_dvd)
    have h_pos : 1 ≤ Multiset.count q
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)})) :=
      Multiset.one_le_count_iff_mem.2 hq
    have h_not_two : ¬2 ≤ Multiset.count q
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)})) := by
      intro h2
      have h_pow_dvd : q ^ 2 ∣ Ideal.span {(p : 𝓞 L)} := by
        have h_rep : Multiset.replicate 2 q ≤
            UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)}) :=
          Multiset.le_count_iff_replicate_le.1 h2
        have h_prod_dvd := Multiset.prod_dvd_prod_of_le h_rep
        rw [Multiset.prod_replicate] at h_prod_dvd
        exact h_prod_dvd.trans
          (UniqueFactorizationMonoid.prod_normalizedFactors hI_ne).dvd
      exact hp_split.notMem_sq hp_mem
        ((Ideal.span_singleton_le_iff_mem (w.asIdeal ^ 2)).1 (Ideal.dvd_iff_le.1 h_pow_dvd))
    omega
  -- Hence `Ideal.span {(p)}` is the product of the distinct primes `w.asIdeal` for `w ∈ finPlacesAbove`.
  have h_map : (finPlacesAbove L p).val.map HeightOneSpectrum.asIdeal =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)}) := by
    refine Multiset.ext.2 fun q ↦ ?_
    have h_lhs_nodup : ((finPlacesAbove L p).val.map HeightOneSpectrum.asIdeal).Nodup :=
      (finPlacesAbove L p).nodup.map (fun _ _ h ↦ HeightOneSpectrum.ext h)
    by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)})
    · have hq_prime : q.IsPrime := Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
      have hq_ne_bot : q ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).ne_zero
      let w : FinPlace L := ⟨q, hq_prime, hq_ne_bot⟩
      have hw_mem : w ∈ finPlacesAbove L p := (mem_finPlacesAbove_iff hp).2 <|
        (Ideal.span_singleton_le_iff_mem w.asIdeal).1 <|
          Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
      have hq_in : q ∈ (finPlacesAbove L p).val.map HeightOneSpectrum.asIdeal :=
        Multiset.mem_map.2 ⟨w, hw_mem, rfl⟩
      rw [h_count q hq, Multiset.count_eq_one_of_mem h_lhs_nodup hq_in]
    · have hq_not_in : q ∉ (finPlacesAbove L p).val.map HeightOneSpectrum.asIdeal := by
        intro hq_in
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hq_in
        have hp_mem : (p : 𝓞 L) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp).1 hw
        have hdvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 L)} :=
          Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_mem)
        obtain ⟨q', hq'_mem, hq'_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI_ne w.irreducible hdvd
        exact hq ((associated_iff_eq.1 hq'_assoc) ▸ hq'_mem)
      rw [Multiset.count_eq_zero.2 hq_not_in, Multiset.count_eq_zero.2 hq]
  have h_prod : ∏ w ∈ finPlacesAbove L p, w.asIdeal = Ideal.span {(p : 𝓞 L)} := by
    have h_assoc : (∏ w ∈ finPlacesAbove L p, w.asIdeal) =
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 L)})).prod := by
      rw [Finset.prod_eq_multiset_prod, h_map]
    rw [h_assoc]
    exact associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI_ne)
  -- Compare `Ideal.absNorm` on both sides: `p ^ #(finPlacesAbove L p) = p ^ [L : ℚ]`.
  have h_norm_eq : p ^ #(finPlacesAbove L p) = p ^ Module.finrank ℚ L := by
    calc p ^ #(finPlacesAbove L p)
      _ = ∏ w ∈ finPlacesAbove L p, w.q := by
          rw [← Finset.prod_const]
          refine Finset.prod_congr rfl fun w hw ↦ (hp_split.q_eq ((mem_finPlacesAbove_iff hp).1 hw)).symm
      _ = Ideal.absNorm (∏ w ∈ finPlacesAbove L p, w.asIdeal) := by rw [map_prod]
      _ = Ideal.absNorm (Ideal.span {(p : 𝓞 L)}) := by rw [h_prod]
      _ = p ^ Module.finrank ℚ L := by
          rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast]
          simp [RingOfIntegers.rank]
  exact Nat.pow_right_injective hp.two_le h_norm_eq

/-- Let `E` be a CM field and `p` a prime splitting completely in `E`. If `a ∈ 𝓞 E` satisfies
`a * star a = p * c` with `p.Coprime c`, then every place `w` above `p` contains exactly one of
`a` and `star a`. -/
lemma SplitsCompletely.star_mem_iff_notMem {E : Type} [Field E] [NumberField E] [IsCMField E]
    {p : ℕ} (hp_split : SplitsCompletely E p) {w : FinPlace E} (hp_mem : (p : 𝓞 E) ∈ w.asIdeal)
    {a : 𝓞 E} {c : ℕ} (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    star a ∈ w.asIdeal ↔ a ∉ w.asIdeal := by
  have norm_mem : a * star a ∈ w.asIdeal := by simpa [h_norm] using mul_mem_right _ _ hp_mem
  refine ⟨fun h_star h_mem ↦ ?_, (w.isPrime.mem_or_mem norm_mem).resolve_left⟩
  have h_sq : (p * c : 𝓞 E) ∈ w.asIdeal ^ 2 := by
    simpa [← h_norm, sq] using mul_mem_mul h_mem h_star
  rcases w.isPrime.mem_pow_mul _ h_sq with hp_sq | hc_mem
  · exact hp_split.notMem_sq hp_mem hp_sq
  · exact w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem hc_mem

/-- Let `E` be a CM field and `p` a prime splitting completely in `E`. If `a ∈ 𝓞 E` satisfies
`a * star a = p * c` with `p.Coprime c`, then every place `w` above `p` dividing `a` divides `a`
to order `1`: `w.intValuation a = exp (-1)`. -/
lemma SplitsCompletely.intValuation_eq_of_mul_star {E : Type} [Field E] [NumberField E]
    [IsCMField E] {p : ℕ} (hp_split : SplitsCompletely E p) {w : FinPlace E}
    (hp_mem : (p : 𝓞 E) ∈ w.asIdeal) {a : 𝓞 E} {c : ℕ} (h_norm : a * star a = p * c)
    (h_coprime : p.Coprime c) (ha_mem : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by
  have val_star : w.intValuation (star a) = 1 := by
    rwa [HeightOneSpectrum.intValuation_eq_one_iff,
      hp_split.star_mem_iff_notMem hp_mem h_norm h_coprime, not_not]
  have val_c : w.intValuation (c : 𝓞 E) = 1 :=
    HeightOneSpectrum.intValuation_eq_one_iff.2
      (w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem)
  calc w.intValuation a = w.intValuation (a * star a) := by simp [val_star]
    _ = w.intValuation (p : 𝓞 E) := by simp [h_norm, val_c]
    _ = WithZero.exp (-1) := hp_split.intValuation_natCast hp_mem

/-- Let `E` be a CM field and `p` a prime splitting completely in `E`. If `a ∈ 𝓞 E` satisfies
`a * star a = p * c` with `p.Coprime c`, then the infinite places of `E` are in bijection with the
finite places of `E` above `p` dividing `a` (with zero Galois/cyclotomic assumption on `E/ℚ`). -/
lemma SplitsCompletely.nonempty_infinitePlace_equiv_finPlace {E : Type} [Field E] [NumberField E]
    [IsCMField E] {p : ℕ} (hp : p.Prime) (hp_split : SplitsCompletely E p) {a : 𝓞 E} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    Nonempty (InfinitePlace E ≃ {w : FinPlace E // a ∈ w.asIdeal ∧ (p : 𝓞 E) ∈ w.asIdeal}) := by
  let A : Finset (FinPlace E) := (finPlacesAbove E p).filter fun w ↦ a ∈ w.asIdeal
  let B : Finset (FinPlace E) := (finPlacesAbove E p).filter fun w ↦ a ∉ w.asIdeal
  have h_disj : Disjoint A B := Finset.disjoint_filter.2 fun _ _ ha hna ↦ hna ha
  have h_union : A ∪ B = finPlacesAbove E p := Finset.filter_union_filter_not_eq _ _
  have h_bij : #A = #B := by
    refine Finset.card_bij (fun w _ ↦ star w) (fun w hw ↦ ?_) (fun u _ v _ h ↦ star_injective h)
      (fun w hw ↦ ?_)
    · rw [Finset.mem_filter] at hw ⊢
      have hp_mem : (p : 𝓞 E) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp).1 hw.1
      refine ⟨(mem_finPlacesAbove_iff hp).2 ?_, ?_⟩
      · simpa [mem_star_place] using hp_mem
      · rw [mem_star_place]
        exact (hp_split.star_mem_iff_notMem hp_mem h_norm h_coprime).not.2 (not_not.2 hw.2)
    · rw [Finset.mem_filter] at hw
      have hp_mem : (p : 𝓞 E) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp).1 hw.1
      refine ⟨star w, Finset.mem_filter.2 ⟨(mem_finPlacesAbove_iff hp).2 ?_, ?_⟩, star_star w⟩
      · simpa [mem_star_place] using hp_mem
      · rw [mem_star_place]
        exact (hp_split.star_mem_iff_notMem hp_mem h_norm h_coprime).2 hw.2
  have h_two : 2 * #A = Module.finrank ℚ E := by
    calc 2 * #A = #A + #B := by omega
      _ = #(A ∪ B) := (Finset.card_union_of_disjoint h_disj).symm
      _ = #(finPlacesAbove E p) := by rw [h_union]
      _ = Module.finrank ℚ E := hp_split.card_finPlacesAbove hp
  have h_card_inf : 2 * Fintype.card (InfinitePlace E) = Module.finrank ℚ E :=
    (finrank_eq_two_mul_card_infinitePlace E).symm
  have h_card_A : Fintype.card (InfinitePlace E) = #A := by omega
  let e_sub : {w : FinPlace E // w ∈ A} ≃ {w : FinPlace E // a ∈ w.asIdeal ∧ (p : 𝓞 E) ∈ w.asIdeal} :=
    Equiv.subtypeEquivRight fun w ↦ by
      simp [A, Finset.mem_filter, mem_finPlacesAbove_iff hp, and_comm]
  exact ⟨(Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using h_card_A)).trans e_sub⟩

/-- If `p` splits completely in `E`, then any completion group `IsCompletionGroup e j` for `E` at `p`
is surjective onto `Gp p = Gal(ℚ̄_p/ℚ_p)`. -/
lemma SplitsCompletely.mem_range {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {e : E →+* PadicAlgCl p} {j : Γ →* Gp p}
    (hj : Selmer.IsCompletionGroup e j) (hp_split : SplitsCompletely E p) (g : Gp p) :
    g ∈ j.range :=
  hj.mem_range_of_splits hp_split g

end SplitsCompletelyCM

/-! ## Local degrees and weighted averaging over primes above `p` -/

/-- The sum of the local degrees `e(w) f(w)` over the finite places of `k` above a rational prime
`p` equals `[k : ℚ]`. -/
lemma sum_localDeg_eq_finrank (k : Type) [Field k] [NumberField k] {p : ℕ} (hp : p.Prime) :
    ∑ w ∈ finPlacesAbove k p, w.localDeg = Module.finrank ℚ k := by
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_max : pZ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).irreducible
  have hpZ_prime : pZ.IsPrime := hpZ_max.isPrime
  have hpZ_ne : pZ ≠ ⊥ := by simp [pZ, hp.ne_zero]
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank pZ (𝓞 k)]
  refine Finset.sum_bij (fun w hw ↦ ⟨w.asIdeal, ?_⟩) ?_
    (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)) ?_ ?_
  · have hmem : (p : 𝓞 k) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp).1 hw
    refine ⟨w.isPrime, ⟨?_⟩⟩
    have hle : pZ ≤ Ideal.under ℤ w.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hmem)
    exact hpZ_max.eq_of_le (Ideal.IsPrime.comap _).ne_top hle
  · intro _ _
    exact Finset.mem_univ _
  · intro P _
    obtain ⟨hP_prime, hP_over⟩ := P.2
    have hP_ne : P.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ_ne P.1
    refine ⟨⟨P.1, hP_prime, hP_ne⟩, (mem_finPlacesAbove_iff hp).2 ?_, rfl⟩
    have hp_mem : (p : ℤ) ∈ Ideal.under ℤ P.1 := by
      rw [← hP_over.over]
      exact Ideal.subset_span rfl
    simpa using hp_mem
  · intro w _
    rfl

lemma avgOverPrimesAbove_const (k : Type) [Field k] [NumberField k] {p : ℕ} (hp : p.Prime)
    (c : ℝ) : avgOverPrimesAbove k p (fun _ ↦ c) = c := by
  have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [avgOverPrimesAbove, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
    sum_localDeg_eq_finrank k hp, div_self hn, one_mul]

lemma avgOverPrimesAbove_nonneg (k : Type) [Field k] [NumberField k] (p : ℕ)
    {g : FinPlace k → ℝ} (hg : ∀ w : FinPlace k, 0 ≤ g w) :
    0 ≤ avgOverPrimesAbove k p g :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (by positivity) (hg w)

lemma avgOverPrimesAbove_add (k : Type) [Field k] [NumberField k] (p : ℕ)
    (g₁ g₂ : FinPlace k → ℝ) :
    avgOverPrimesAbove k p (g₁ + g₂) = avgOverPrimesAbove k p g₁ + avgOverPrimesAbove k p g₂ := by
  simp [avgOverPrimesAbove, mul_add, Finset.sum_add_distrib]

lemma avgOverPrimesAbove_mono (k : Type) [Field k] [NumberField k] (p : ℕ)
    {g₁ g₂ : FinPlace k → ℝ} (h_le : ∀ w ∈ finPlacesAbove k p, g₁ w ≤ g₂ w) :
    avgOverPrimesAbove k p g₁ ≤ avgOverPrimesAbove k p g₂ :=
  Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (h_le w hw) (by positivity)

/-- For any number field `L`, rational prime `p`, and finite place `w` of `L` above `p`,
the ramification index `w.asIdeal.ramificationIdx ℤ` equals the ideal multiplicity of `w.asIdeal`
in `(p : 𝓞 L)`. -/
lemma ramificationIdx_eq_multiplicity_natCast {L : Type} [Field L] [NumberField L]
    {p : ℕ} [hp : Fact p.Prime] {w : FinPlace L} (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ = multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) := by
  have h_under : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    have hle : Ideal.span {(p : ℤ)} ≤ w.asIdeal.under ℤ :=
      (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hw)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.2 (by simpa using hp.out)).irreducible
    exact (hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top hle).symm
  have h_map : Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 L)} := by
    simp [Ideal.map_span]
  have h1 := Ideal.ramificationIdx'_eq_ramificationIdx (R := ℤ) (S := 𝓞 L) (w.asIdeal.under ℤ)
    w.asIdeal (by rw [h_under]; simp [hp.out.ne_zero])
  rw [← h1, h_under]
  symm
  apply multiplicity_eq_of_emultiplicity_eq_some
  have hpZ_irr : Irreducible (Ideal.span {(p : ℤ)}) :=
    (Ideal.prime_of_isPrime (by simp [hp.out.ne_zero])
      ((Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.out.ne_zero)).2
        (Int.prime_iff_natAbs_prime.2 (by simpa using hp.out)))).irreducible
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under.symm⟩
  have h_self : emultiplicity (Ideal.span {(p : ℤ)}) (Ideal.span {(p : ℤ)}) = 1 := by
    have hf : FiniteMultiplicity (Ideal.span {(p : ℤ)}) (Ideal.span {(p : ℤ)}) :=
      FiniteMultiplicity.of_prime_left hpZ_irr.prime (by simp [hp.out.ne_zero])
    rw [hf.emultiplicity_eq_multiplicity, multiplicity_self hf]
    rfl
  rw [← h_map, IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul _ hpZ_irr w.irreducible,
    h_self, mul_one]
  · exact w.ne_bot
  · simp [hp.out.ne_zero]

lemma SplitsCompletely.ramificationIdx_eq_one {L : Type} [Field L] [NumberField L]
    {p : ℕ} [hp : Fact p.Prime] (h : SplitsCompletely L p) {w : FinPlace L}
    (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ = 1 := by
  have hp_ne : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have h_eq := ramificationIdx_eq_multiplicity_natCast hw
  have h_val := h.intValuation_natCast hw
  rw [w.intValuation_eq_exp_neg_multiplicity hp_ne] at h_val
  have hm : (-(multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) : ℤ)) = -1 :=
    WithZero.exp_injective h_val
  omega

lemma SplitsCompletely.inertiaDeg_eq_one {L : Type} [Field L] [NumberField L]
    {p : ℕ} [hp : Fact p.Prime] (h : SplitsCompletely L p) {w : FinPlace L}
    (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    w.asIdeal.inertiaDeg ℤ = 1 := by
  have h_pow : p ^ w.asIdeal.inertiaDeg ℤ = p ^ 1 := by
    rw [pow_one, ← w.q_eq_pow_inertiaDeg hw, h.q_eq hw]
  exact Nat.pow_right_injective hp.out.two_le h_pow

lemma SplitsCompletely.localDeg_eq_one {L : Type} [Field L] [NumberField L]
    {p : ℕ} [hp : Fact p.Prime] (h : SplitsCompletely L p) {w : FinPlace L}
    (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    w.localDeg = 1 := by
  rw [FinPlace.localDeg, h.ramificationIdx_eq_one hw, h.inertiaDeg_eq_one hw, mul_one]

/-! ## Decomposition-group characterisation and compositum closure of `SplitsCompletely` -/

section SplitsCompletelyCompositum

open IsDedekindDomain

/-- A prime `p` splits completely in a number field `L` if and only if for every place `A` of `Ω`
above `p` and every `ℚ`-embedding `φ : L →ₐ[ℚ] Ω`, the decomposition group `decompGroup Gal(Ω/ℚ) A`
fixes `φ x` for all `x : L`. -/
lemma splitsCompletely_iff_decompGroup_fixes {L : Type} [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) :
    SplitsCompletely L p ↔
      ∀ (A : ClosurePlace), A p < 1 → ∀ (φ : L →ₐ[ℚ] Ω) (g : Gal(Ω/ℚ)),
        g ∈ decompGroup Gal(Ω/ℚ) A → ∀ x : L, g (φ x) = φ x := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h_split A hA φ g hg x
    let E' : IntermediateField ℚ Ω := φ.fieldRange
    have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
    let U : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
    have hU_open : Fact U.IsOpen := ⟨E'.fixingSubgroup_isOpen⟩
    let L' : IntermediateField ℚ Ω := fixedFieldOf U
    have hL'_eq : L' = E' := fixedFieldOf_fixingSubgroup E'
    let eEquiv : L ≃ₐ[ℚ] L' :=
      (AlgEquiv.ofInjectiveField φ).trans (IntermediateField.equivOfEq hL'_eq.symm)
    have : FiniteDimensional ℚ L' := eEquiv.toLinearEquiv.finiteDimensional
    have : NumberField L' := {}
    have hA_rat : IsPlaceOver A (ratPlace hp) := isPlaceOver_ratPlace_of_valuation_lt_one hp hA
    obtain ⟨w', hw', -⟩ : ∃ w' : FinPlace L', IsPlaceOver A w' ∧ w'.below ℚ = ratPlace hp :=
      hA_rat.exists_above (L := L')
    let ringEquiv : 𝓞 L ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
    let wIdeal : Ideal (𝓞 L) := w'.asIdeal.comap ringEquiv.toRingHom
    have hw_ne_bot : wIdeal ≠ ⊥ := by
      intro h_bot
      apply w'.ne_bot
      have : w'.asIdeal = wIdeal.map ringEquiv.toRingHom :=
        (Ideal.map_comap_of_surjective ringEquiv.toRingHom ringEquiv.surjective w'.asIdeal).symm
      rw [this, h_bot, Ideal.map_bot]
    let w : FinPlace L := ⟨wIdeal, Ideal.IsPrime.comap ringEquiv.toRingHom, hw_ne_bot⟩
    have hp_mem' : (p : 𝓞 L') ∈ w'.asIdeal := hw'.valuation_natCast_lt_one_iff.mp hA
    have hp_mem : (p : 𝓞 L) ∈ w.asIdeal := by simpa [w, wIdeal] using hp_mem'
    obtain ⟨hq_w, hsq_w⟩ := h_split w hp_mem
    have hq_w' : w'.q = p := by
      have h_card : Nat.card (𝓞 L' ⧸ w'.asIdeal) = Nat.card (𝓞 L ⧸ w.asIdeal) :=
        Nat.card_congr (Ideal.quotientEquiv w.asIdeal w'.asIdeal ringEquiv
          (Ideal.map_comap_of_surjective ringEquiv.toRingHom ringEquiv.surjective w'.asIdeal).symm).symm.toEquiv
      rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, h_card,
        ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact hq_w
    have hsq_w' : (p : 𝓞 L') ∉ w'.asIdeal ^ 2 := by
      intro h_in
      apply hsq_w
      have h_eq : w'.asIdeal ^ 2 = (w.asIdeal ^ 2).map ringEquiv.toRingHom := by
        rw [Ideal.map_pow, Ideal.map_comap_of_surjective ringEquiv.toRingHom ringEquiv.surjective]
      rw [h_eq] at h_in
      obtain ⟨y, hy, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).mp h_in
      have : y = (p : 𝓞 L) := ringEquiv.injective (by simpa using hy_eq)
      rwa [← this]
    have h_below : ratPlace hp = w'.below ℚ := hA_rat.unique hw'.isPlaceOver_below
    have : w'.asIdeal.LiesOver (ratPlace hp).asIdeal := by rw [h_below]; exact ⟨rfl⟩
    have hf_one : w'.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
      have h_pow : (ratPlace hp).q ^ w'.asIdeal.inertiaDeg (𝓞 ℚ) = w'.q :=
        Ideal.absNorm_pow_inertiaDeg (ratPlace hp).asIdeal w'.asIdeal
      rw [q_ratPlace hp, hq_w'] at h_pow
      exact Nat.pow_right_injective hp.one_lt (by simpa using h_pow)
    have he_one : w'.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
      have h_pos : 0 < w'.asIdeal.ramificationIdx (𝓞 ℚ) := w'.asIdeal.ramificationIdx_pos (𝓞 ℚ)
      have h_val : w'.intValuation (p : 𝓞 L') =
          WithZero.exp (-(w'.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ)) := by
        have h1 : w'.valuation L' (algebraMap ℚ L' (p : ℚ)) =
            ((ratPlace hp).valuation ℚ (p : ℚ)) ^ w'.asIdeal.ramificationIdx (𝓞 ℚ) := by
          simpa [h_below] using ((ratPlace hp).valuation_liesOver L' w' (p : ℚ)).symm
        rw [valuation_ratPlace hp, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one] at h1
        rw [← w'.valuation_of_algebraMap (K := L') (p : 𝓞 L')]
        simpa using h1
      have h_lt : w'.asIdeal.ramificationIdx (𝓞 ℚ) < 2 := by
        by_contra h_ge
        push Not at h_ge
        have h_le : w'.intValuation (p : 𝓞 L') ≤ WithZero.exp (-(2 : ℤ)) := by
          rw [h_val, WithZero.exp_le_exp]
          omega
        exact hsq_w' (Ideal.dvd_span_singleton.mp ((w'.intValuation_le_pow_iff_dvd (p : 𝓞 L') 2).mp h_le))
      omega
    have h_decomp_le : decompGroup Gal(Ω/ℚ) A ≤ U :=
      hA_rat.decompGroup_le_of_ramificationIdx_eq_one_of_inertiaDeg_eq_one U hw' he_one hf_one
    exact (_root_.mem_fixingSubgroup_iff Gal(Ω/ℚ)).mp (h_decomp_le hg) (φ x) ⟨x, rfl⟩
  · intro h_fix w hp_mem
    let ι₀ : L →ₐ[ℚ] Ω := IsAlgClosed.lift
    let E' : IntermediateField ℚ Ω := ι₀.fieldRange
    have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField ι₀).toLinearEquiv.finiteDimensional
    let U : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
    have hU_open : Fact U.IsOpen := ⟨E'.fixingSubgroup_isOpen⟩
    let L' : IntermediateField ℚ Ω := fixedFieldOf U
    have hL'_eq : L' = E' := fixedFieldOf_fixingSubgroup E'
    let eEquiv : L ≃ₐ[ℚ] L' :=
      (AlgEquiv.ofInjectiveField ι₀).trans (IntermediateField.equivOfEq hL'_eq.symm)
    have : FiniteDimensional ℚ L' := eEquiv.toLinearEquiv.finiteDimensional
    have : NumberField L' := {}
    let ringEquiv : 𝓞 L ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
    let w'Ideal : Ideal (𝓞 L') := w.asIdeal.comap ringEquiv.symm.toRingHom
    have hw'_ne_bot : w'Ideal ≠ ⊥ := by
      intro h_bot
      apply w.ne_bot
      have h_eq : w.asIdeal = w'Ideal.comap ringEquiv.toRingHom := by
        ext y
        simp [w'Ideal]
      rw [h_eq, h_bot]
      exact Ideal.comap_bot_of_injective ringEquiv.toRingHom ringEquiv.injective
    have hw'_prime : w'Ideal.IsPrime := Ideal.IsPrime.comap ringEquiv.symm.toRingHom
    let w' : FinPlace L' := ⟨w'Ideal, hw'_prime, hw'_ne_bot⟩
    have hp_mem' : (p : 𝓞 L') ∈ w'.asIdeal := by
      change ringEquiv.symm (p : 𝓞 L') ∈ w.asIdeal
      simpa using hp_mem
    let A : ClosurePlace := placeOver w'
    have hw' : IsPlaceOver A w' := w'.isPlaceOver_placeOver
    have hA : A p < 1 := hw'.valuation_natCast_lt_one_iff.mpr hp_mem'
    have hA_rat : IsPlaceOver A (ratPlace hp) := isPlaceOver_ratPlace_of_valuation_lt_one hp hA
    have h_decomp_le : decompGroup Gal(Ω/ℚ) A ≤ U := by
      intro g hg
      rw [_root_.mem_fixingSubgroup_iff]
      rintro y ⟨x, rfl⟩
      exact h_fix A hA ι₀ g hg x
    have h_rel_one : U.relIndex (decompGroup Gal(Ω/ℚ) A) = 1 :=
      Subgroup.relIndex_eq_one.mpr h_decomp_le
    have h_ef : w'.asIdeal.ramificationIdx (𝓞 ℚ) * w'.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
      rw [← hA_rat.relIndex_decompGroup_eq U hw', h_rel_one]
    have he_one : w'.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := Nat.eq_one_of_mul_eq_one_right h_ef
    have hf_one : w'.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := Nat.eq_one_of_mul_eq_one_left h_ef
    have h_below : ratPlace hp = w'.below ℚ := hA_rat.unique hw'.isPlaceOver_below
    have : w'.asIdeal.LiesOver (ratPlace hp).asIdeal := by rw [h_below]; exact ⟨rfl⟩
    have hq_w' : w'.q = p := by
      have h_pow : (ratPlace hp).q ^ w'.asIdeal.inertiaDeg (𝓞 ℚ) = w'.q :=
        Ideal.absNorm_pow_inertiaDeg (ratPlace hp).asIdeal w'.asIdeal
      rw [q_ratPlace hp, hf_one, pow_one] at h_pow
      exact h_pow.symm
    have hsq_w' : (p : 𝓞 L') ∉ w'.asIdeal ^ 2 := by
      intro h_in
      have h_le : w'.intValuation (p : 𝓞 L') ≤ WithZero.exp (-(2 : ℤ)) :=
        (w'.intValuation_le_pow_iff_mem (p : 𝓞 L') 2).mpr h_in
      have h_val : w'.intValuation (p : 𝓞 L') = WithZero.exp (-1) := by
        have h1 : w'.valuation L' (algebraMap ℚ L' (p : ℚ)) =
            ((ratPlace hp).valuation ℚ (p : ℚ)) ^ w'.asIdeal.ramificationIdx (𝓞 ℚ) := by
          simpa [h_below] using ((ratPlace hp).valuation_liesOver L' w' (p : ℚ)).symm
        rw [he_one, pow_one, valuation_ratPlace hp] at h1
        rw [← w'.valuation_of_algebraMap (K := L') (p : 𝓞 L')]
        simpa using h1
      rw [h_val, WithZero.exp_le_exp] at h_le
      omega
    have hw'_map : w.asIdeal.map ringEquiv.toRingHom = w'.asIdeal := by
      ext y
      change y ∈ Ideal.map ringEquiv.toRingHom w.asIdeal ↔ ringEquiv.symm y ∈ w.asIdeal
      constructor
      · intro hy
        obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).1 hy
        simpa using ha
      · intro hy
        exact (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).2 ⟨ringEquiv.symm y, hy, by simp⟩
    constructor
    · have h_card : Nat.card (𝓞 L ⧸ w.asIdeal) = Nat.card (𝓞 L' ⧸ w'.asIdeal) :=
        Nat.card_congr (Ideal.quotientEquiv w.asIdeal w'.asIdeal ringEquiv hw'_map.symm).toEquiv
      rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, h_card,
        ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact hq_w'
    · intro h_sq
      apply hsq_w'
      have h_map : ringEquiv (p : 𝓞 L) ∈ (w.asIdeal ^ 2).map ringEquiv.toRingHom :=
        Ideal.mem_map_of_mem _ h_sq
      rw [Ideal.map_pow, hw'_map] at h_map
      simpa using h_map

/-- Every rational prime splits completely in `ℚ`. -/
lemma splitsCompletely_rat {p : ℕ} (hp : p.Prime) : SplitsCompletely ℚ p :=
  (splitsCompletely_iff_decompGroup_fixes hp).2 fun _ _ φ g _ x ↦ by
    have : φ x = algebraMap ℚ Ω x := φ.commutes x
    rw [this, g.commutes x]

/-- Complete splitting descends along any `ℚ`-algebra homomorphism. -/
lemma SplitsCompletely.of_algHom {L₁ L₂ : Type} [Field L₁] [NumberField L₁] [Field L₂]
    [NumberField L₂] {p : ℕ} (hp : p.Prime) (f : L₁ →ₐ[ℚ] L₂) (h : SplitsCompletely L₂ p) :
    SplitsCompletely L₁ p :=
  (splitsCompletely_iff_decompGroup_fixes hp).2 fun A hA φ g hg x ↦ by
    let lift₂ : L₂ →ₐ[ℚ] Ω := IsAlgClosed.lift
    let ψ : L₁ →ₐ[ℚ] Ω := lift₂.comp f
    obtain ⟨σ, hσ⟩ := exists_gal_comp_eq ψ.toRingHom φ.toRingHom
    have h_comp : ∀ y : L₁, (σ.toAlgHom.comp lift₂) (f y) = φ y := fun y ↦ hσ y
    rw [← h_comp x]
    exact (splitsCompletely_iff_decompGroup_fixes hp).1 h A hA (σ.toAlgHom.comp lift₂) g hg (f x)

/-- Complete splitting is closed under compositum of intermediate fields. -/
lemma SplitsCompletely.sup {M : Type} [Field M] [CharZero M] (A B : IntermediateField ℚ M)
    [NumberField A] [NumberField B] [NumberField (A ⊔ B : IntermediateField ℚ M)]
    {p : ℕ} (hp : p.Prime) (hA : SplitsCompletely A p) (hB : SplitsCompletely B p) :
    SplitsCompletely (A ⊔ B : IntermediateField ℚ M) p := by
  refine (splitsCompletely_iff_decompGroup_fixes hp).2 fun C hC φ g hg ⟨x, hx⟩ ↦ ?_
  let F : IntermediateField ℚ M :=
    { carrier := {y : M | ∃ hy : y ∈ (A ⊔ B : IntermediateField ℚ M), g (φ ⟨y, hy⟩) = φ ⟨y, hy⟩}
      mul_mem' := fun {a b} ⟨ha, hga⟩ ⟨hb, hgb⟩ ↦
        ⟨mul_mem ha hb, by
          have hm : (⟨a * b, mul_mem ha hb⟩ : ↥(A ⊔ B)) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [hm, map_mul, map_mul, hga, hgb]⟩
      one_mem' := ⟨one_mem _, by
        have h1 : (⟨1, one_mem _⟩ : ↥(A ⊔ B)) = 1 := rfl
        rw [h1, map_one, map_one]⟩
      add_mem' := fun {a b} ⟨ha, hga⟩ ⟨hb, hgb⟩ ↦
        ⟨add_mem ha hb, by
          have ha' : (⟨a + b, add_mem ha hb⟩ : ↥(A ⊔ B)) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [ha', map_add, map_add, hga, hgb]⟩
      zero_mem' := ⟨zero_mem _, by
        have h0 : (⟨0, zero_mem _⟩ : ↥(A ⊔ B)) = 0 := rfl
        rw [h0, map_zero, map_zero]⟩
      algebraMap_mem' := fun r ↦ ⟨algebraMap_mem _ r, by
        have : (⟨algebraMap ℚ M r, algebraMap_mem _ r⟩ : (A ⊔ B : IntermediateField ℚ M)) =
            algebraMap ℚ _ r := rfl
        rw [this, φ.commutes, g.commutes]⟩
      inv_mem' := fun {a} ⟨ha, hga⟩ ↦
        ⟨inv_mem ha, by
          have hi : (⟨a⁻¹, inv_mem ha⟩ : ↥(A ⊔ B)) = ⟨a, ha⟩⁻¹ := rfl
          rw [hi, map_inv₀, map_inv₀, hga]⟩ }
  have hA_le : A ≤ F := fun a ha ↦
    ⟨(le_sup_left : A ≤ A ⊔ B) ha, (splitsCompletely_iff_decompGroup_fixes hp).1 hA C hC
      (φ.comp (IntermediateField.inclusion le_sup_left)) g hg ⟨a, ha⟩⟩
  have hB_le : B ≤ F := fun b hb ↦
    ⟨(le_sup_right : B ≤ A ⊔ B) hb, (splitsCompletely_iff_decompGroup_fixes hp).1 hB C hC
      (φ.comp (IntermediateField.inclusion le_sup_right)) g hg ⟨b, hb⟩⟩
  exact ((sup_le hA_le hB_le) hx).2

/-- A prime `p ≡ 1 [MOD n]` splits completely in the cyclotomic field `cycloField n`. -/
lemma splitsCompletely_cycloField {n p : ℕ} [NeZero n] (hp : p.Prime) (h_mod : p ≡ 1 [MOD n]) :
    SplitsCompletely (cycloField n) p := by
  have : Fact p.Prime := ⟨hp⟩
  have h_ndvd : ¬p ∣ n := by
    intro hdvd
    have h1 : p ≡ 1 [MOD p] := h_mod.of_dvd hdvd
    have h0 : p % p = 0 := Nat.mod_self p
    have h2 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    rw [Nat.ModEq, h0, h2] at h1
    omega
  refine (splitsCompletely_iff_decompGroup_fixes hp).2 fun A hA φ g hg x ↦ ?_
  have hA_rat : IsPlaceOver A (ratPlace hp) := isPlaceOver_ratPlace_of_valuation_lt_one hp hA
  have hAn : A n = 1 := by
    have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.2 h_ndvd
    have h_ne_lt : ¬A n < 1 := by
      intro hlt
      have h_mem_p : (p : 𝓞 ℚ) ∈ (ratPlace hp).asIdeal :=
        hA_rat.valuation_natCast_lt_one_iff.mp hA
      have h_mem_n : (n : 𝓞 ℚ) ∈ (ratPlace hp).asIdeal :=
        hA_rat.valuation_natCast_lt_one_iff.mp hlt
      exact (ratPlace hp).isPrime.notMem_of_isCoprime_of_mem hcop.cast h_mem_p h_mem_n
    exact le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A n)) (not_lt.mp h_ne_lt)
  obtain ⟨σ, hσ⟩ := exists_gal_comp_eq (cycloField n).val.toRingHom φ.toRingHom
  obtain ⟨frob, hfrob⟩ := hA_rat.exists_isFrob Gal(Ω/ℚ)
  have hfrob_mem : frob ∈ cycloGalGroup n := by
    rw [cycloGalGroup, IsFrob.mem_ker_cyclotomicCharMod_iff (h_frob := hfrob) (hN := hAn),
      q_ratPlace hp]
    exact h_mod
  have h_inertia : inertiaGroup Gal(Ω/ℚ) A ≤ cycloGalGroup n := fun τ hτ ↦
    cyclotomicCharMod_eq_one_of_mem_inertiaGroup hτ hAn
  have h_open : (cycloGalGroup n).IsOpen := Fact.out
  have h_decomp_le : decompGroup Gal(Ω/ℚ) A ≤ cycloGalGroup n :=
    hA_rat.decompGroup_le hfrob h_open h_inertia hfrob_mem
  have hg_mem : g ∈ cycloGalGroup n := h_decomp_le hg
  have h_fix : g (σ x.1) = σ x.1 := by
    have hx_mem : σ x.1 ∈ cycloField n := (map_mem_cycloField_iff n σ x.1).2 x.2
    exact hx_mem ⟨g, hg_mem⟩
  have hσx : σ x.1 = φ x := hσ x
  rw [← hσx]
  exact h_fix

/-- If `p` splits completely in `K` and `p ≡ 1 [MOD n]`, then `p` splits completely in any
`n`-th cyclotomic extension `L` of `K`. -/
lemma SplitsCompletely.of_isCyclotomicExtension {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {n p : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} K L] (hp : p.Prime)
    (hK : SplitsCompletely K p) (h_mod : p ≡ 1 [MOD n]) :
    SplitsCompletely L p := by
  refine (splitsCompletely_iff_decompGroup_fixes hp).2 fun A hA φ g hg x ↦ ?_
  have h_fix_K : ∀ a : K, g (φ (algebraMap K L a)) = φ (algebraMap K L a) :=
    (splitsCompletely_iff_decompGroup_fixes hp).1 hK A hA
      (φ.comp (IsScalarTower.toAlgHom ℚ K L)) g hg
  have h_fix_root : ∀ ζ : L, ζ ^ n = 1 → g (φ ζ) = φ ζ := by
    intro ζ hζ
    have h_pow : (φ ζ) ^ n = 1 := by rw [← map_pow, hζ, map_one]
    have h_mem : φ ζ ∈ cycloField n := by
      intro u
      rcases eq_or_ne n 1 with rfl | hn1
      · have h1 : φ ζ = 1 := by simpa using h_pow
        change u.1 (φ ζ) = φ ζ
        rw [h1, map_one]
      · have : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
        have h_smul := smul_eq_pow_cyclotomicCharMod (Γ := Gal(Ω/ℚ)) u.1 h_pow
        change u.1 (φ ζ) = φ ζ
        have h_u1 : (cyclotomicCharMod Ω n u.1 : (ZMod n)ˣ) = 1 := u.2
        have h_val : ((cyclotomicCharMod Ω n u.1 : (ZMod n)ˣ) : ZMod n).val = 1 := by
          rw [h_u1, Units.val_one]
          exact ZMod.val_one n
        simpa [h_val] using h_smul
    exact (splitsCompletely_iff_decompGroup_fixes hp).1 (splitsCompletely_cycloField hp h_mod)
      A hA (cycloField n).val g hg ⟨φ ζ, h_mem⟩
  let S : IntermediateField K L :=
    { carrier := {y : L | g (φ y) = φ y}
      mul_mem' := fun {a b} ha hb ↦ by
        change g (φ (a * b)) = φ (a * b)
        change g (φ a) = φ a at ha
        change g (φ b) = φ b at hb
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by change g (φ 1) = φ 1; rw [map_one, map_one]
      add_mem' := fun {a b} ha hb ↦ by
        change g (φ (a + b)) = φ (a + b)
        change g (φ a) = φ a at ha
        change g (φ b) = φ b at hb
        rw [map_add, map_add, ha, hb]
      zero_mem' := by change g (φ 0) = φ 0; rw [map_zero, map_zero]
      algebraMap_mem' := h_fix_K
      inv_mem' := fun {a} ha ↦ by
        change g (φ a⁻¹) = φ a⁻¹
        change g (φ a) = φ a at ha
        rw [map_inv₀, map_inv₀, ha] }
  have h_top : S.toSubalgebra = ⊤ := by
    rw [_root_.eq_top_iff]
    have h_gen : Algebra.adjoin K {b : L | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ b ^ m = 1} = ⊤ :=
      Algebra.eq_top_iff.2 IsCyclotomicExtension.adjoin_roots
    rw [← h_gen, Algebra.adjoin_le_iff]
    rintro ζ ⟨m, hm, -, hζm⟩
    rw [Set.mem_singleton_iff] at hm
    subst hm
    exact h_fix_root ζ hζm
  have hxS : x ∈ S.toSubalgebra := h_top ▸ Algebra.mem_top
  exact hxS

/-- A prime `p ≡ 1 [MOD d]` splits completely in `QuadField d` (for `d ≡ 7 [MOD 8]` prime). -/
lemma splitsCompletely_quadField {d p : ℕ} [PrimeSevenModEight d] (hp : p.Prime)
    (h_mod : p ≡ 1 [MOD d]) : SplitsCompletely (QuadField d) p :=
  (splitsCompletely_cycloField hp h_mod).of_algHom hp
    (QuadField.embOfPrimitiveRoot d (IsCyclotomicExtension.zeta_spec d ℚ (cycloField d)))

end SplitsCompletelyCompositum

/-! ## Frobenius row action (`prop:frob-row`(a)) and additional averaging helpers -/

section FrobRowAndAveraging

lemma frobAtGal_pow_spec (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (e : ℕ) (x : 𝓞 F) :
    ‖ιₚ (((frobAtGal F ^ e) (x : F) : ℂ) - (x : ℂ) ^ (p ^ e))‖ < 1 := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    let y : 𝓞 F := ⟨(frobAtGal F) (x : F), x.2.map (frobAtGal F).toRingHom.toIntAlgHom⟩
    have hy : ‖ιₚ (((frobAtGal F ^ e) (y : F) : ℂ) - ((y : F) : ℂ) ^ (p ^ e))‖ < 1 := ih y
    have h1 : ‖ιₚ (((y : F) : ℂ) - (x : ℂ) ^ p)‖ < 1 := frobAtGal_spec F x
    have h_diff_pow : ‖ιₚ (((y : F) : ℂ) ^ (p ^ e) - ((x : ℂ) ^ p) ^ (p ^ e))‖ < 1 := by
      let S : 𝓞 F := ∑ j ∈ Finset.range (p ^ e), y ^ j * (x ^ p) ^ (p ^ e - 1 - j)
      have h_fact : ((y : F) : ℂ) ^ (p ^ e) - ((x : ℂ) ^ p) ^ (p ^ e) =
          (((y : F) : ℂ) - (x : ℂ) ^ p) * ((S : F) : ℂ) := by
        rw [mul_comm]
        simpa [S, map_sum, map_mul, map_pow] using
          (geom_sum₂_mul ((y : F) : ℂ) ((x : ℂ) ^ p) (p ^ e)).symm
      rw [h_fact, map_mul, norm_mul]
      have h_sum_le : ‖ιₚ ((S : F) : ℂ)‖ ≤ 1 :=
        norm_le_one_of_isIntegral (ιₚ.comp F.val.toRingHom) S.2
      calc ‖ιₚ (((y : F) : ℂ) - (x : ℂ) ^ p)‖ * ‖ιₚ ((S : F) : ℂ)‖
          ≤ ‖ιₚ (((y : F) : ℂ) - (x : ℂ) ^ p)‖ * 1 :=
            mul_le_mul_of_nonneg_left h_sum_le (norm_nonneg _)
        _ < 1 := by simpa using h1
    have h_split : (((frobAtGal F ^ (e + 1)) (x : F) : ℂ) - (x : ℂ) ^ (p ^ (e + 1))) =
        (((frobAtGal F ^ e) (y : F) : ℂ) - ((y : F) : ℂ) ^ (p ^ e)) +
          (((y : F) : ℂ) ^ (p ^ e) - ((x : ℂ) ^ p) ^ (p ^ e)) := by
      have h_pow : (frobAtGal F ^ (e + 1)) (x : F) = (frobAtGal F ^ e) (y : F) := by
        rw [pow_succ, AlgEquiv.mul_apply]; rfl
      rw [h_pow, pow_succ', pow_mul]
      ring
    rw [h_split, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy h_diff_pow)

lemma frobPlace_embedding {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (e : ℕ) (ς : InfinitePlace k) :
    (frobPlace k e ς).embedding =
      ((galoisClosureC k).val.comp ((frobAt k ^ e).toAlgHom.comp
        (toGaloisClosureC k ς.embedding))).toRingHom :=
  InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)

lemma frobPlace_zero {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (ς : InfinitePlace k) :
    frobPlace k 0 ς = ς := by
  have h : ((galoisClosureC k).val.comp ((frobAt k ^ 0).toAlgHom.comp
      (toGaloisClosureC k ς.embedding))).toRingHom = ς.embedding := by
    ext x; rfl
  rw [frobPlace, h, InfinitePlace.mk_embedding]

lemma frobPlace_add {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (e₁ e₂ : ℕ) (ς : InfinitePlace k) :
    frobPlace k (e₁ + e₂) ς = frobPlace k e₁ (frobPlace k e₂ ς) := by
  have h_emb : toGaloisClosureC k (frobPlace k e₂ ς).embedding =
      (frobAt k ^ e₂).toAlgHom.comp (toGaloisClosureC k ς.embedding) := by
    ext x
    change (frobPlace k e₂ ς).embedding x = ((frobAt k ^ e₂) (toGaloisClosureC k ς.embedding x) : ℂ)
    rw [frobPlace_embedding]
    rfl
  conv_rhs => rw [frobPlace]
  rw [h_emb, frobPlace, pow_add]
  congr 1

lemma frobPlace_eq_iterate {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (e : ℕ) (ς : InfinitePlace k) :
    frobPlace k e ς = (frobPlace k 1)^[e] ς := by
  induction e with
  | zero => exact frobPlace_zero ς
  | succ e ih =>
    rw [Function.iterate_succ_apply', ← ih, ← frobPlace_add, add_comm]

lemma frobPlace_bijective {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (e : ℕ) :
    Function.Bijective (frobPlace k e) := by
  have h_inj : Function.Injective (frobPlace k e) := by
    intro ς₁ ς₂ h_eq
    have h_emb := congrArg InfinitePlace.embedding h_eq
    rw [frobPlace_embedding, frobPlace_embedding] at h_emb
    have h_same : ς₁.embedding = ς₂.embedding := by
      ext x
      have hx := RingHom.congr_fun h_emb x
      have hx' : (frobAt k ^ e) (toGaloisClosureC k ς₁.embedding x) =
          (frobAt k ^ e) (toGaloisClosureC k ς₂.embedding x) := Subtype.ext hx
      exact congrArg Subtype.val ((frobAt k ^ e).injective hx')
    rw [← InfinitePlace.mk_embedding ς₁, ← InfinitePlace.mk_embedding ς₂, h_same]
  exact ⟨h_inj, Finite.injective_iff_surjective.mp h_inj⟩

/-- **Roadmap Proposition `prop:frob-row`(a):** For a totally real field `k`, a real place `ς₀` of
`k`, a prime `p` not dividing `NumberField.discr k`, and a `p`-adic place `ιₚ`, the Frobenius
action `frobPlace k e ς₀` fixes `ς₀` if and only if the residue degree `f(𝔮_ι)` of
`𝔮_ι = primeBelow ς₀` divides `e`. -/
lemma frobPlace_eq_self_iff {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (ς₀ : InfinitePlace k) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (e : ℕ) :
    frobPlace k e ς₀ = ς₀ ↔ (primeBelow ς₀ (p := p)).asIdeal.inertiaDeg ℤ ∣ e := by
  let q : FinPlace k := primeBelow ς₀ (p := p)
  let f : ℕ := q.asIdeal.inertiaDeg ℤ
  have hf_pos : 0 < f := q.asIdeal.inertiaDeg_pos ℤ
  have hq_max : q.asIdeal.IsMaximal := q.isMaximal
  let _ : Field (𝓞 k ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  have hq_card : Nat.card (𝓞 k ⧸ q.asIdeal) = p ^ f := by
    have hp_mem : (p : 𝓞 k) ∈ q.asIdeal := natCast_mem_primeBelow ς₀
    have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).irreducible
    have h_under : q.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
      have h_le : Ideal.span {(p : ℤ)} ≤ q.asIdeal.under ℤ :=
        Ideal.span_singleton_le_iff_mem _ |>.mpr (by simpa using hp_mem)
      exact (hp_max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h_le).symm
    have : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under.symm⟩
    have h_abs : q.q = p ^ f := by
      have h_pow := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) q.asIdeal
      simpa [Ideal.absNorm_span_singleton, Int.natAbs_natCast] using h_pow.symm
    rw [← h_abs, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have h_mem_q (x : 𝓞 k) : x ∈ q.asIdeal ↔ ‖ιₚ (ς₀.embedding (x : k))‖ < 1 := Iff.rfl
  let F := galoisClosureC k
  have h_frob_on_k (x : 𝓞 k) :
      ‖ιₚ (((frobPlace k e ς₀).embedding (x : k)) - (ς₀.embedding (x : k)) ^ (p ^ e))‖ < 1 := by
    let y : 𝓞 F := ⟨toGaloisClosureC k ς₀.embedding (x : k),
      x.2.map (toGaloisClosureC k ς₀.embedding).toRingHom.toIntAlgHom⟩
    have hy := frobAtGal_pow_spec F e y
    rw [frobPlace_embedding]
    exact hy
  constructor
  · -- `(→)`: if `frobPlace k e ς₀ = ς₀`, then `a ^ (p ^ e) = a` for all `a ∈ 𝓞 k ⧸ q`, so `f ∣ e`.
    intro h_fix
    by_cases he : e = 0
    · simp [he]
    have h_quot (a : 𝓞 k ⧸ q.asIdeal) : a ^ (p ^ e) = a := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, h_mem_q]
      have hx := h_frob_on_k x
      rw [h_fix] at hx
      simpa [map_sub, map_pow] using hx
    let _ : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
    have h_fcard : Fintype.card (𝓞 k ⧸ q.asIdeal) = p ^ f := by
      rw [← Nat.card_eq_fintype_card]; exact hq_card
    obtain ⟨g, hg⟩ : ∃ g : (𝓞 k ⧸ q.asIdeal)ˣ, orderOf g = Fintype.card (𝓞 k ⧸ q.asIdeal)ˣ :=
      IsCyclic.exists_ofOrder_eq_natCard.imp fun g hg ↦ by rwa [Nat.card_eq_fintype_card] at hg
    have hg_ord : orderOf g = p ^ f - 1 := by
      rw [hg, Fintype.card_units, h_fcard]
    have hg_pow : g ^ (p ^ e - 1) = 1 := by
      apply Units.ext
      have h1 : (g : 𝓞 k ⧸ q.asIdeal) ^ (p ^ e) = g := h_quot g
      have h_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
      have h2 : (g : 𝓞 k ⧸ q.asIdeal) ^ (p ^ e - 1) * g = 1 * g := by
        rw [← pow_succ, Nat.sub_add_cancel h_pos, one_mul, h1]
      exact mul_right_cancel₀ g.ne_zero h2
    have h_dvd_sub : p ^ f - 1 ∣ p ^ e - 1 := by
      rw [← hg_ord]
      exact orderOf_dvd_of_pow_eq_one hg_pow
    -- Elementary: for `p ≥ 2`, `p ^ f - 1 ∣ p ^ e - 1` implies `f ∣ e`.
    have h_mod : e % f = 0 := by
      by_contra h_rem
      set r := e % f
      have hr_pos : 0 < r := Nat.pos_of_ne_zero h_rem
      have hr_lt : r < f := Nat.mod_lt e hf_pos
      have h_eq : e = f * (e / f) + r := (Nat.div_add_mod e f).symm
      have h_congr : p ^ e ≡ p ^ r [MOD p ^ f - 1] := by
        rw [h_eq, pow_add, pow_mul]
        have h1 : p ^ f ≡ 1 [MOD p ^ f - 1] :=
          ((Nat.modEq_iff_dvd' (Nat.one_le_pow f p hp.out.pos)).2 dvd_rfl).symm
        simpa using (h1.pow (e / f)).mul_right (p ^ r)
      have h_zero : p ^ e ≡ 1 [MOD p ^ f - 1] := by
        have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
        exact (Nat.modEq_iff_dvd' hpe).2 h_dvd_sub |>.symm
      have h_r1 : p ^ r ≡ 1 [MOD p ^ f - 1] := h_congr.symm.trans h_zero
      have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.out.pos
      have h_dvd_r : p ^ f - 1 ∣ p ^ r - 1 := (Nat.modEq_iff_dvd' hpr_pos).1 h_r1.symm
      have h_lt_sub : p ^ r - 1 < p ^ f - 1 := by
        have h_pow_lt : p ^ r < p ^ f := Nat.pow_lt_pow_right hp.out.one_lt hr_lt
        omega
      have h_pos_r : 0 < p ^ r - 1 := by
        have : 1 < p ^ r := one_lt_pow₀ hp.out.one_lt hr_pos.ne'
        omega
      exact (Nat.le_of_dvd h_pos_r h_dvd_r).not_gt h_lt_sub
    exact Nat.dvd_of_mod_eq_zero h_mod
  · -- `(←)`: if `f ∣ e`, then `x ^ (p ^ e) ≡ x (mod q)` for all `x : 𝓞 k`, so the two embeddings
    -- `frobPlace k e ς₀` and `ς₀` agree mod `maximalIdeal (intQpBar p)` on `𝓞 k`; since
    -- `p ∤ discr k`, our discriminant lemma forces them equal.
    rintro ⟨m, rfl⟩
    have h_fermat (a : 𝓞 k ⧸ q.asIdeal) : a ^ (p ^ (f * m)) = a := by
      let _ : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
      have h_fcard : Fintype.card (𝓞 k ⧸ q.asIdeal) = p ^ f := by
        rw [← Nat.card_eq_fintype_card]; exact hq_card
      have h_step (b : 𝓞 k ⧸ q.asIdeal) : b ^ (p ^ f) = b := by
        rw [← h_fcard]
        exact FiniteField.pow_card b
      rw [pow_mul]
      clear h_frob_on_k
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, ih, h_step]
    let e₁ : k →+* PadicAlgCl p :=
      (padicEmbOfPlace F).toRingHom.comp (toGaloisClosureC k (frobPlace k (f * m) ς₀).embedding).toRingHom
    let e₂ : k →+* PadicAlgCl p :=
      (padicEmbOfPlace F).toRingHom.comp (toGaloisClosureC k ς₀.embedding).toRingHom
    have h_cong (x : 𝓞 k) : (intQpBar p).valuation (e₁ x - e₂ x) < 1 := by
      have h_norm_lt : ‖e₁ x - e₂ x‖ < 1 := by
        rw [← norm_algebraMap' ℂ_[p] (e₁ x - e₂ x), map_sub]
        have h_map1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) =
            ιₚ ((frobPlace k (f * m) ς₀).embedding (x : k)) :=
          algebraMap_padicEmbOfPlace F _
        have h_map2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
            ιₚ (ς₀.embedding (x : k)) :=
          algebraMap_padicEmbOfPlace F _
        rw [h_map1, h_map2, ← map_sub]
        have h_frob := h_frob_on_k x
        have h_qx : x ^ (p ^ (f * m)) - x ∈ q.asIdeal := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h_fermat, sub_self]
        have h_ferm : ‖ιₚ ((ς₀.embedding (x : k)) ^ (p ^ (f * m)) - ς₀.embedding (x : k))‖ < 1 := by
          simpa [map_sub, map_pow] using (h_mem_q _).1 h_qx
        have h_add : (frobPlace k (f * m) ς₀).embedding (x : k) - ς₀.embedding (x : k) =
            ((frobPlace k (f * m) ς₀).embedding (x : k) - (ς₀.embedding (x : k)) ^ (p ^ (f * m))) +
              ((ς₀.embedding (x : k)) ^ (p ^ (f * m)) - ς₀.embedding (x : k)) := by ring
        rw [h_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h_frob h_ferm)
      by_cases hz : e₁ x - e₂ x = 0
      · simp [hz]
      · have h_not_inv : (e₁ x - e₂ x)⁻¹ ∉ intQpBar p := by
          intro hmem
          have hle : ‖(e₁ x - e₂ x)⁻¹‖ ≤ 1 := hmem
          rw [_root_.norm_inv] at hle
          exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 hle) h_norm_lt
        exact lt_of_not_ge fun hge ↦ h_not_inv <| by
          rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
    have h_eq := ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr
      (A := intQpBar p) (by simp [intQpBar, norm_p_lt_one]) hp_discr h_cong
    have h_emb : (frobPlace k (f * m) ς₀).embedding = ς₀.embedding := by
      ext x
      have hx := RingHom.congr_fun h_eq x
      have hx' := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) hx
      dsimp only [e₁, e₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hx'
      rw [algebraMap_padicEmbOfPlace F, algebraMap_padicEmbOfPlace F] at hx'
      exact ιₚ.injective hx'
    rw [← InfinitePlace.mk_embedding (frobPlace k (f * m) ς₀), h_emb, InfinitePlace.mk_embedding]

lemma avgOverPrimesAbove_sub (k : Type) [Field k] [NumberField k] (p : ℕ)
    (g₁ g₂ : FinPlace k → ℝ) :
    avgOverPrimesAbove k p (fun w ↦ g₁ w - g₂ w) =
      avgOverPrimesAbove k p g₁ - avgOverPrimesAbove k p g₂ := by
  simp [avgOverPrimesAbove, mul_sub, Finset.sum_sub_distrib]

lemma avgOverPrimesAbove_const_mul (k : Type) [Field k] [NumberField k] (p : ℕ) (c : ℝ)
    (g : FinPlace k → ℝ) :
    avgOverPrimesAbove k p (fun w ↦ c * g w) = c * avgOverPrimesAbove k p g := by
  simp [avgOverPrimesAbove, Finset.mul_sum, mul_left_comm]

lemma avgOverPrimesAbove_rat {p : ℕ} (hp : p.Prime) (g : FinPlace ℚ → ℝ) :
    avgOverPrimesAbove ℚ p g = g (ratPlace hp) := by
  have h_eq : finPlacesAbove ℚ p = {ratPlace hp} := by
    ext w
    rw [mem_finPlacesAbove_iff hp, Finset.mem_singleton]
    constructor
    · intro hw
      have h_dvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 ℚ)} := Ideal.dvd_span_singleton.2 hw
      exact w.ext ((prime_dvd_prime_iff_eq w.prime (ratPlace hp).prime).mp h_dvd)
    · rintro rfl
      exact Ideal.subset_span rfl
  have h_deg : (ratPlace hp).localDeg = 1 := by
    have h_sum := sum_localDeg_eq_finrank ℚ hp
    simpa [h_eq] using h_sum
  simp [avgOverPrimesAbove, h_eq, h_deg]

end FrobRowAndAveraging

section Equidistribution

open PadicAlgCl
open scoped Pointwise

/-- `New.primeBelow ς₀` is the finite place `New.placeOfEmb (ιₚ.comp ς₀.embedding)` induced by the
composite `p`-adic embedding `ιₚ ∘ ς₀`. -/
lemma primeBelow_eq_placeOfEmb {k : Type} [Field k] [NumberField k] (ς₀ : InfinitePlace k)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    primeBelow ς₀ (p := p) = placeOfEmb (ιₚ.comp ς₀.embedding) := by
  ext x
  change ‖ιₚ (ς₀.embedding (x : k))‖ < 1 ↔ x ∈ (placeOfEmb (ιₚ.comp ς₀.embedding)).asIdeal
  rw [mem_placeOfEmb]
  rfl

/-- For a totally real field `k` and a real embedding `ς₀ : k → ℂ`, composing a `p`-adic place
`ιₚ : ℂ →+* ℂ_[p]` with complex conjugation does not change `New.primeBelow ς₀`. -/
lemma primeBelow_conj {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (ς₀ : InfinitePlace k) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p) :
    @primeBelow k _ _ ς₀ p _ ⟨ι.ιₚ.comp starRingAut.toRingHom⟩ =
      @primeBelow k _ _ ς₀ p _ ι := by
  ext x
  change ‖ι.ιₚ (starRingEnd ℂ (ς₀.embedding (x : k)))‖ < 1 ↔ ‖ι.ιₚ (ς₀.embedding (x : k))‖ < 1
  have hreal : starRingEnd ℂ (ς₀.embedding (x : k)) = ς₀.embedding (x : k) := by
    have h := InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal ς₀)
    exact RingHom.congr_fun h (x : k)
  rw [hreal]

private lemma localDeg_eq_ramificationIdx_mul_inertiaDeg_rat {L : Type} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) {w : FinPlace L} (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    w.localDeg = w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
  have h_under_Z : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    have hmem : (p : ℤ) ∈ w.asIdeal.under ℤ := by simpa [Ideal.mem_under] using hw
    have hle : Ideal.span {(p : ℤ)} ≤ w.asIdeal.under ℤ :=
      (Ideal.span_singleton_le_iff_mem _).2 hmem
    exact (Ideal.IsMaximal.eq_of_le inferInstance
      (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ w.asIdeal)) hle).symm
  have h_under_Q : w.asIdeal.under (𝓞 ℚ) = (ratPlace hp).asIdeal := by
    have hmem : (p : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) := by simpa [Ideal.mem_under] using hw
    have hle : (ratPlace hp).asIdeal ≤ w.asIdeal.under (𝓞 ℚ) :=
      (Ideal.span_singleton_le_iff_mem _).2 hmem
    exact (Ideal.IsMaximal.eq_of_le (ratPlace hp).isMaximal
      (Ideal.IsPrime.ne_top (Ideal.IsPrime.under (𝓞 ℚ) w.asIdeal)) hle).symm
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under_Z.symm⟩
  have : w.asIdeal.LiesOver (ratPlace hp).asIdeal := ⟨h_under_Q.symm⟩
  have hf : w.asIdeal.inertiaDeg ℤ = w.asIdeal.inertiaDeg (𝓞 ℚ) := by
    have h1 : (Ideal.absNorm (Ideal.span {(p : ℤ)})) ^ w.asIdeal.inertiaDeg ℤ = w.q :=
      Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) w.asIdeal
    have h2 : (ratPlace hp).q ^ w.asIdeal.inertiaDeg (𝓞 ℚ) = w.q :=
      Ideal.absNorm_pow_inertiaDeg (ratPlace hp).asIdeal w.asIdeal
    have hp_norm : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
      rw [Ideal.absNorm_span_singleton, Algebra.norm_self]
      simp
    rw [hp_norm] at h1
    rw [q_ratPlace hp] at h2
    exact Nat.pow_right_injective hp.one_lt (h1.trans h2.symm)
  have he : w.asIdeal.ramificationIdx ℤ = w.asIdeal.ramificationIdx (𝓞 ℚ) := by
    have hZ_ne : w.asIdeal.under ℤ ≠ ⊥ := by rw [h_under_Z]; simp [hp.ne_zero]
    have hQ_ne : w.asIdeal.under (𝓞 ℚ) ≠ ⊥ := by rw [h_under_Q]; exact (ratPlace hp).ne_bot
    rw [← (w.asIdeal.under ℤ).ramificationIdx'_eq_ramificationIdx w.asIdeal hZ_ne,
      ← (w.asIdeal.under (𝓞 ℚ)).ramificationIdx'_eq_ramificationIdx w.asIdeal hQ_ne,
      h_under_Z, h_under_Q]
    simp only [Ideal.ramificationIdx', ratPlace, IsDedekindDomain.HeightOneSpectrum.ofPrime,
      Ideal.map_span, Set.image_singleton, map_natCast]
  rw [FinPlace.localDeg, he, hf]

/-- **Equidistribution of `p`-adic embeddings over primes above `p` (Roadmap `prop:frob-row`(c)).**
For any number field `k`, rational prime `p`, and finite place `w` of `k` above `p`, the number of
`ℚ`-algebra embeddings `τ : k →ₐ[ℚ] ℚ̄_p` inducing `w` equals the local degree
`w.localDeg = e(w) * f(w)`. -/
lemma card_filter_placeOfEmb_eq_localDeg (k : Type) [Field k] [NumberField k]
    {p : ℕ} [hp : Fact p.Prime] {w : FinPlace k} (hw : w ∈ finPlacesAbove k p) :
    #(Finset.univ.filter fun τ : k →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb τ.toRingHom = w) =
      w.localDeg := by
  have h_le (v : FinPlace k) (hv : v ∈ finPlacesAbove k p) :
      v.localDeg ≤
        #(Finset.univ.filter fun τ : k →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb τ.toRingHom = v) := by
    let ι₀ : k →ₐ[ℚ] Ω := IsAlgClosed.lift
    let E' : IntermediateField ℚ Ω := ι₀.fieldRange
    have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField ι₀).toLinearEquiv.finiteDimensional
    let U : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
    have hU_open : Fact U.IsOpen := ⟨E'.fixingSubgroup_isOpen⟩
    let L' : IntermediateField ℚ Ω := fixedFieldOf U
    have hL'_eq : L' = E' := fixedFieldOf_fixingSubgroup E'
    let eEquiv : k ≃ₐ[ℚ] L' :=
      (AlgEquiv.ofInjectiveField ι₀).trans (IntermediateField.equivOfEq hL'_eq.symm)
    have : FiniteDimensional ℚ L' := eEquiv.toLinearEquiv.finiteDimensional
    have : NumberField L' := ⟨⟩
    let ringEquiv : 𝓞 k ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
    let v'Ideal : Ideal (𝓞 L') := v.asIdeal.map ringEquiv.toRingHom
    have hv'_comap : v'Ideal = v.asIdeal.comap ringEquiv.symm.toRingHom := by
      ext x
      simp only [v'Ideal, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).1 hx
        simpa using hy
      · intro hx
        exact (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).2 ⟨ringEquiv.symm x, hx,
          ringEquiv.apply_symm_apply x⟩
    have hv'_prime : v'Ideal.IsPrime := hv'_comap ▸ Ideal.IsPrime.comap _
    have hv'_ne_bot : v'Ideal ≠ ⊥ := fun hbot ↦ v.ne_bot <| by
      have h_cm : Ideal.comap ringEquiv.toRingHom v'Ideal = v.asIdeal :=
        Ideal.comap_map_of_bijective ringEquiv.toRingHom ringEquiv.bijective
      rw [← h_cm, hbot]
      exact Ideal.comap_bot_of_injective _ ringEquiv.injective
    let v' : FinPlace L' := ⟨v'Ideal, hv'_prime, hv'_ne_bot⟩
    have hp_mem_v : (p : 𝓞 k) ∈ v.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hv
    have hp_mem_v' : (p : 𝓞 L') ∈ v'.asIdeal := by
      have h1 := Ideal.mem_map_of_mem ringEquiv.toRingHom hp_mem_v
      simpa only [v', v'Ideal, map_natCast] using h1
    have hv'_localDeg : v'.localDeg = v.localDeg := by
      have hq : v'.q = v.q := by
        have h_card : Nat.card (𝓞 L' ⧸ v'.asIdeal) = Nat.card (𝓞 k ⧸ v.asIdeal) :=
          Nat.card_congr (Ideal.quotientEquiv v.asIdeal v'.asIdeal ringEquiv rfl).symm.toEquiv
        rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, h_card,
          ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      have hp_norm : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
        rw [Ideal.absNorm_span_singleton, Algebra.norm_self]
        simp
      have : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
      have hv_under : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} :=
        (Ideal.IsMaximal.eq_of_le inferInstance
          (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ v.asIdeal))
          ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_under] using hp_mem_v))).symm
      have hv'_under : v'.asIdeal.under ℤ = Ideal.span {(p : ℤ)} :=
        (Ideal.IsMaximal.eq_of_le inferInstance
          (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ v'.asIdeal))
          ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_under] using hp_mem_v'))).symm
      have hf : v'.asIdeal.inertiaDeg ℤ = v.asIdeal.inertiaDeg ℤ := by
        have : v'.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hv'_under.symm⟩
        have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hv_under.symm⟩
        have h1 : (Ideal.absNorm (Ideal.span {(p : ℤ)})) ^ v'.asIdeal.inertiaDeg ℤ = v'.q :=
          Ideal.absNorm_pow_inertiaDeg _ _
        have h2 : (Ideal.absNorm (Ideal.span {(p : ℤ)})) ^ v.asIdeal.inertiaDeg ℤ = v.q :=
          Ideal.absNorm_pow_inertiaDeg _ _
        rw [hp_norm] at h1 h2
        exact Nat.pow_right_injective hp.out.one_lt (h1.trans (hq.trans h2.symm))
      have he : v'.asIdeal.ramificationIdx ℤ = v.asIdeal.ramificationIdx ℤ := by
        have hv'_ne : v'.asIdeal.under ℤ ≠ ⊥ := by rw [hv'_under]; simp [hp.out.ne_zero]
        have hv_ne : v.asIdeal.under ℤ ≠ ⊥ := by rw [hv_under]; simp [hp.out.ne_zero]
        have hv'_eq := (v'.asIdeal.under ℤ).ramificationIdx'_eq_ramificationIdx v'.asIdeal hv'_ne
        have hv_eq := (v.asIdeal.under ℤ).ramificationIdx'_eq_ramificationIdx v.asIdeal hv_ne
        rw [← hv'_eq, ← hv_eq, hv'_under, hv_under]
        simp only [Ideal.ramificationIdx', Ideal.map_span, Set.image_singleton, map_natCast]
        congr 1
        ext n
        simp only [Set.mem_ofPred_eq]
        have h_pow : v'.asIdeal ^ n = (v.asIdeal ^ n).map ringEquiv.toRingHom := by
          simp [v', v'Ideal, Ideal.map_pow]
        have h_p : Ideal.span {(p : 𝓞 L')} = (Ideal.span {(p : 𝓞 k)}).map ringEquiv.toRingHom := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
        rw [h_pow, h_p]
        constructor
        · intro h x hx
          have hx' : ringEquiv x ∈ (v.asIdeal ^ n).map ringEquiv.toRingHom :=
            h (Ideal.mem_map_of_mem ringEquiv.toRingHom hx)
          obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).1 hx'
          rwa [← ringEquiv.injective hyx]
        · intro h
          exact Ideal.map_mono h
      rw [FinPlace.localDeg, FinPlace.localDeg, he, hf]
    let A_v : ValuationSubring Ω := placeOver v'
    have hAv : IsPlaceOver A_v v' := FinPlace.isPlaceOver_placeOver v'
    have hAv_p : A_v p < 1 := hAv.valuation_natCast_lt_one_iff.2 hp_mem_v'
    have hAv_rat : IsPlaceOver A_v (ratPlace hp.out) :=
      isPlaceOver_ratPlace_of_valuation_lt_one hp.out hAv_p
    let j : Ω →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
    let A : ValuationSubring Ω := (intQpBar p).comap j.toRingHom
    have hA_p : A p < 1 := valuation_comap_intQpBar_lt_one j.toRingHom
    have hA_rat : IsPlaceOver A (ratPlace hp.out) :=
      isPlaceOver_ratPlace_of_valuation_lt_one hp.out hA_p
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Gal(Ω/ℚ), g₀ • A_v = A := hAv_rat.exists_smul Gal(Ω/ℚ) hA_rat
    have h_relIndex : U.relIndex (decompGroup Gal(Ω/ℚ) A_v) = v.localDeg := by
      have h_rt := (hAv_rat.ramification_in_tower U hAv).2.2
      rw [h_rt, ← localDeg_eq_ramificationIdx_mul_inertiaDeg_rat hp.out hp_mem_v', hv'_localDeg]
    let D_v := decompGroup Gal(Ω/ℚ) A_v
    let embOf (h : D_v) : k →ₐ[ℚ] PadicAlgCl p :=
      j.comp ((g₀ * h.1).toAlgHom.comp (L'.val.comp eEquiv.toAlgHom))
    have h_emb_mem (h : D_v) : placeOfEmb (embOf h).toRingHom = v := by
      ext x
      rw [mem_placeOfEmb]
      have h1 : ‖(embOf h) (x : k)‖ < 1 ↔ A (g₀ (h.1 (eEquiv (x : k) : Ω))) < 1 := by
        set y : Ω := g₀ (h.1 (eEquiv (x : k) : Ω))
        change ‖j y‖ < 1 ↔ A.valuation y < 1
        by_cases hy : y = 0
        · simp [hy]
        · have hjy : j y ≠ 0 := (map_ne_zero j).2 hy
          have hA_inv : A.valuation y < 1 ↔ y⁻¹ ∉ A := by
            rw [← not_le, ← A.valuation_le_one_iff, map_inv₀, inv_le_one₀
              (by simpa [zero_lt_iff] using hy)]
          have hj_inv : ‖j y‖ < 1 ↔ (j y)⁻¹ ∉ intQpBar p := by
            rw [← not_le]
            change ¬ 1 ≤ ‖j y‖ ↔ ¬ ‖(j y)⁻¹‖ ≤ 1
            rw [_root_.norm_inv, inv_le_one_iff₀]
            simp [hjy]
          rw [hA_inv, hj_inv]
          simp [A, ValuationSubring.mem_comap]
      have h2 : A (g₀ (h.1 (eEquiv (x : k) : Ω))) < 1 ↔ A_v (eEquiv (x : k) : Ω) < 1 := by
        have hg' : (g₀ * h.1) • A_v = A := by rw [mul_smul, h.2, hg₀]
        rw [← hg']
        simpa [mul_smul] using
          (smul_apply_smul_lt_one_iff (g := g₀ * h.1) (A := A_v) (x := (eEquiv (x : k) : Ω)))
      have h3 : A_v (eEquiv (x : k) : Ω) < 1 ↔ ringEquiv x ∈ v'.asIdeal := hAv (ringEquiv x)
      have h4 : ringEquiv x ∈ v'.asIdeal ↔ x ∈ v.asIdeal := by
        have h_cm : Ideal.comap ringEquiv.toRingHom v'.asIdeal = v.asIdeal :=
          Ideal.comap_map_of_bijective ringEquiv.toRingHom ringEquiv.bijective
        exact SetLike.ext_iff.1 h_cm x
      exact h1.trans (h2.trans (h3.trans h4))
    let f_quot : D_v ⧸ U.subgroupOf D_v →
        {τ : k →ₐ[ℚ] PadicAlgCl p // placeOfEmb τ.toRingHom = v} :=
      Quotient.lift (fun h : D_v ↦ ⟨embOf h, h_emb_mem h⟩) fun h₁ h₂ hrel ↦ by
        apply Subtype.ext
        ext x
        have h_mem : h₁⁻¹ * h₂ ∈ U.subgroupOf D_v := QuotientGroup.leftRel_apply.1 hrel
        have h_fix : (h₁.1⁻¹ * h₂.1) (eEquiv x : Ω) = (eEquiv x : Ω) := by
          have hE' : (eEquiv x : Ω) ∈ (E' : Set Ω) := hL'_eq ▸ (eEquiv x).2
          exact h_mem ⟨(eEquiv x : Ω), hE'⟩
        have h_eq : h₁.1 (eEquiv x : Ω) = h₂.1 (eEquiv x : Ω) := by
          have := congrArg h₁.1 h_fix
          simpa using this.symm
        simp [embOf, h_eq]
    have h_inj : Function.Injective f_quot := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h h₁ =>
      induction q₂ using Quotient.inductionOn with | h h₂ =>
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.2 ?_
      rintro ⟨y, hy⟩
      have hyL : y ∈ L' := hL'_eq.symm ▸ hy
      let x : k := eEquiv.symm ⟨y, hyL⟩
      have hx : (eEquiv x : Ω) = y := by simp [x]
      have heq : embOf h₁ x = embOf h₂ x := congrArg (fun p ↦ p.1 x) hq
      have heq' : h₁.1 y = h₂.1 y := g₀.injective (j.injective (by simpa [embOf, hx] using heq))
      change (h₁.1⁻¹ * h₂.1) y = y
      simp [← heq']
    have h_card_quot : Nat.card (D_v ⧸ U.subgroupOf D_v) = v.localDeg := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card] at h_relIndex
      exact h_relIndex
    have h_le_card : Nat.card (D_v ⧸ U.subgroupOf D_v) ≤
        Nat.card {τ : k →ₐ[ℚ] PadicAlgCl p // placeOfEmb τ.toRingHom = v} :=
      Nat.card_le_card_of_injective f_quot h_inj
    rw [h_card_quot, Nat.card_eq_fintype_card, Fintype.card_subtype] at h_le_card
    exact h_le_card
  have h_sum_eq :
      ∑ v ∈ finPlacesAbove k p, v.localDeg =
        ∑ v ∈ finPlacesAbove k p,
          #(Finset.univ.filter fun τ : k →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb τ.toRingHom = v) := by
    rw [sum_localDeg_eq_finrank k hp.out, ← Finset.card_biUnion]
    · have h_univ : (finPlacesAbove k p).biUnion
          (fun v ↦ Finset.univ.filter fun τ : k →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb τ.toRingHom = v) =
          Finset.univ := by
        ext τ
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨placeOfEmb τ.toRingHom,
          (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb (σ := τ.toRingHom)), rfl⟩
      rw [h_univ, Finset.card_univ, AlgHom.card ℚ k (PadicAlgCl p)]
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  exact ((Finset.sum_eq_sum_iff_of_le h_le).1 h_sum_eq w hw).symm

end Equidistribution

/-! ## Unramifiedness away from `discr k`, total reality of `galoisClosureC k`, and Galois pullbacks -/

section UnramifiedAndGaloisPullback

open IsDedekindDomain HeightOneSpectrum

/-- If a prime `p` does not divide `NumberField.discr k`, then no finite place of `k` ramifies
above `p`: `p ∉ w.asIdeal ^ 2` for every `w : FinPlace k`. -/
lemma natCast_notMem_sq_of_not_dvd_discr {k : Type*} [Field k] [NumberField k] {p : ℕ}
    [hp : Fact p.Prime] (h_ndvd : ¬(p : ℤ) ∣ NumberField.discr k) (w : FinPlace k) :
    (p : 𝓞 k) ∉ w.asIdeal ^ 2 := by
  intro h_sq
  have h_dvd_diff : w.asIdeal ∣ differentIdeal ℤ (𝓞 k) := dvd_differentIdeal_of_mem_sq h_sq
  have h_norm_dvd : w.q ∣ (NumberField.discr k).natAbs := by
    rw [← absNorm_differentIdeal k (𝓞 k)]
    exact absNorm_dvd_absNorm_of_le (le_of_dvd h_dvd_diff)
  have h_p_mem : (p : 𝓞 k) ∈ w.asIdeal := Ideal.pow_le_self two_ne_zero h_sq
  have h_f_pos : 0 < w.asIdeal.inertiaDeg ℤ := by
    have hq : 1 < w.q := w.one_lt_q
    rw [w.q_eq_pow_inertiaDeg h_p_mem] at hq
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hq
  have h_p_dvd_q : p ∣ w.q := by
    rw [w.q_eq_pow_inertiaDeg h_p_mem]
    exact dvd_pow_self p h_f_pos.ne'
  exact h_ndvd (Int.natCast_dvd.2 (h_p_dvd_q.trans h_norm_dvd))

/-- If a prime `p` does not divide `NumberField.discr k`, then every finite place `w` of `k` above
`p` has ramification index `1` over `ℤ`. -/
lemma ramificationIdx_eq_one_of_not_dvd_discr {k : Type*} [Field k] [NumberField k] {p : ℕ}
    [hp : Fact p.Prime] (h_ndvd : ¬(p : ℤ) ∣ NumberField.discr k) {w : FinPlace k}
    (hw : (p : 𝓞 k) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ = 1 := by
  have h_ndvd_diff : ¬w.asIdeal ∣ differentIdeal ℤ (𝓞 k) := by
    intro h_dvd_diff
    have h_norm_dvd : w.q ∣ (NumberField.discr k).natAbs := by
      rw [← absNorm_differentIdeal k (𝓞 k)]
      exact absNorm_dvd_absNorm_of_le (le_of_dvd h_dvd_diff)
    have h_f_pos : 0 < w.asIdeal.inertiaDeg ℤ := by
      have hq : 1 < w.q := w.one_lt_q
      rw [w.q_eq_pow_inertiaDeg hw] at hq
      by_contra h0
      simp [Nat.eq_zero_of_not_pos h0] at hq
    have h_p_dvd_q : p ∣ w.q := by
      rw [w.q_eq_pow_inertiaDeg hw]
      exact dvd_pow_self p h_f_pos.ne'
    exact h_ndvd (Int.natCast_dvd.2 (h_p_dvd_q.trans h_norm_dvd))
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 h_ndvd_diff)

/-- The Galois closure `galoisClosureC k` of a totally real number field `k` is totally real. -/
instance isTotallyReal_galoisClosureC (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : NumberField.IsTotallyReal (galoisClosureC k) where
  isReal φ := by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    let liftΩ : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let K₀ : IntermediateField ℚ Ω := (Ω.fieldEmb k).toRatAlgHom.fieldRange
    let EΩ : IntermediateField ℚ Ω :=
      { carrier := {y : Ω | ∃ hy : y ∈ galoisClosureΩ k,
          let z : galoisClosureC k := ⟨liftΩ y, ⟨⟨y, hy⟩, rfl⟩⟩
          starRingEnd ℂ (φ.embedding z) = φ.embedding z}
        mul_mem' := by
          rintro a b ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
          refine ⟨mul_mem ha hb, ?_⟩
          have h_mul : (⟨liftΩ (a * b), ⟨⟨a * b, mul_mem ha hb⟩, rfl⟩⟩ : galoisClosureC k) =
              ⟨liftΩ a, ⟨⟨a, ha⟩, rfl⟩⟩ * ⟨liftΩ b, ⟨⟨b, hb⟩, rfl⟩⟩ :=
            Subtype.ext (map_mul liftΩ a b)
          dsimp only
          rw [h_mul, map_mul, map_mul, ha_eq, hb_eq]
        one_mem' := ⟨one_mem _, by
          have h1 : (⟨liftΩ 1, ⟨⟨1, one_mem _⟩, rfl⟩⟩ : galoisClosureC k) = 1 :=
            Subtype.ext (map_one liftΩ)
          dsimp only; rw [h1, map_one, map_one]⟩
        add_mem' := by
          rintro a b ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
          refine ⟨add_mem ha hb, ?_⟩
          have h_add : (⟨liftΩ (a + b), ⟨⟨a + b, add_mem ha hb⟩, rfl⟩⟩ : galoisClosureC k) =
              ⟨liftΩ a, ⟨⟨a, ha⟩, rfl⟩⟩ + ⟨liftΩ b, ⟨⟨b, hb⟩, rfl⟩⟩ :=
            Subtype.ext (map_add liftΩ a b)
          dsimp only
          rw [h_add, map_add, map_add, ha_eq, hb_eq]
        zero_mem' := ⟨zero_mem _, by
          have h0 : (⟨liftΩ 0, ⟨⟨0, zero_mem _⟩, rfl⟩⟩ : galoisClosureC k) = 0 :=
            Subtype.ext (map_zero liftΩ)
          dsimp only; rw [h0, map_zero, map_zero]⟩
        inv_mem' := by
          rintro a ⟨ha, ha_eq⟩
          refine ⟨inv_mem ha, ?_⟩
          have h_inv : (⟨liftΩ a⁻¹, ⟨⟨a⁻¹, inv_mem ha⟩, rfl⟩⟩ : galoisClosureC k) =
              (⟨liftΩ a, ⟨⟨a, ha⟩, rfl⟩⟩ : galoisClosureC k)⁻¹ :=
            Subtype.ext (map_inv₀ liftΩ a)
          dsimp only
          rw [h_inv, map_inv₀, map_inv₀, ha_eq]
        algebraMap_mem' r := ⟨(galoisClosureΩ k).algebraMap_mem r, by
          have hr : (⟨liftΩ (algebraMap ℚ Ω r),
              ⟨⟨algebraMap ℚ Ω r, (galoisClosureΩ k).algebraMap_mem r⟩, rfl⟩⟩ : galoisClosureC k) =
              algebraMap ℚ (galoisClosureC k) r :=
            Subtype.ext (liftΩ.commutes r)
          dsimp only
          rw [hr, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩ }
    have h_le : galoisClosureΩ k ≤ EΩ := by
      rw [galoisClosureΩ, normalClosure_def]
      refine iSup_le fun σ ↦ ?_
      rintro _ ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      have h_mem : σ (⟨Ω.fieldEmb k x, ⟨x, rfl⟩⟩ : K₀) ∈ galoisClosureΩ k :=
        le_iSup (fun τ : K₀ →ₐ[ℚ] Ω ↦ τ.fieldRange) σ ⟨⟨Ω.fieldEmb k x, ⟨x, rfl⟩⟩, rfl⟩
      refine ⟨h_mem, ?_⟩
      let ψ : k →+* ℂ :=
        φ.embedding.comp
          (toGaloisClosureC k (liftΩ.toRingHom.comp
            (σ.toRingHom.comp (AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).toRingHom))).toRingHom
      have h_real : ComplexEmbedding.IsReal ψ := NumberField.IsTotallyReal.complexEmbedding_isReal ψ
      exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h_real) x
    ext z
    obtain ⟨⟨y, hy⟩, hyz⟩ := z.property
    obtain ⟨hy', h_eq⟩ := h_le hy
    have hz_eq : z = ⟨liftΩ y, ⟨⟨y, hy'⟩, rfl⟩⟩ := Subtype.ext hyz.symm
    rw [hz_eq]
    exact h_eq

/-- The sum of `h (placeOfEmb φ)` over all `ℚ`-embeddings `φ : k →ₐ[ℚ] PadicAlgCl l` equals
`[k : ℚ] * avgOverPrimesAbove k l h`. -/
lemma sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove (k : Type)
    [Field k] [NumberField k] {l : ℕ} [hl : Fact l.Prime] (h : FinPlace k → ℝ) :
    ∑ φ : k →ₐ[ℚ] PadicAlgCl l, h (placeOfEmb φ.toRingHom) =
      Module.finrank ℚ k * avgOverPrimesAbove k l h := by
  classical
  have hpos : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [avgOverPrimesAbove, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
    (t := finPlacesAbove k l)
    (g := fun φ : k →ₐ[ℚ] PadicAlgCl l ↦ placeOfEmb φ.toRingHom)
    (fun φ _ ↦ (mem_finPlacesAbove_iff hl.out).2 (natCast_mem_placeOfEmb (σ := φ.toRingHom)))]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.1 hφ).2],
    Finset.sum_const, nsmul_eq_mul, card_filter_placeOfEmb_eq_localDeg k hw]
  field_simp [hpos]

/-- **Roadmap Proposition `prop:frob-row`(c) (pullback invariance along any number-field
extension):** pulling back `h : FinPlace k → ℝ` along any ring homomorphism `f : k →+* F` of number
fields preserves `avgOverPrimesAbove` for every `l : ℕ` (ramified or unramified). -/
lemma avgOverPrimesAbove_comap {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    (f : k →+* F) (l : ℕ) (h : FinPlace k → ℝ) :
    avgOverPrimesAbove F l (fun w ↦ h (FinPlace.comap f w)) = avgOverPrimesAbove k l h := by
  classical
  by_cases hl : l.Prime
  · have : Fact l.Prime := ⟨hl⟩
    let incl : k →ₐ[ℚ] F := f.toRatAlgHom
    let : Algebra k F := incl.toAlgebra
    have : IsScalarTower ℚ k F := .of_algebraMap_eq' incl.comp_algebraMap.symm
    let res : (F →ₐ[ℚ] PadicAlgCl l) → (k →ₐ[ℚ] PadicAlgCl l) := fun ψ ↦ ψ.comp incl
    have h_fiber (φ : k →ₐ[ℚ] PadicAlgCl l) :
        (Finset.univ.filter fun ψ : F →ₐ[ℚ] PadicAlgCl l ↦ res ψ = φ).card =
          Module.finrank k F := by
      let : Algebra k (PadicAlgCl l) := φ.toAlgebra
      have : IsScalarTower ℚ k (PadicAlgCl l) := .of_algebraMap_eq' φ.comp_algebraMap.symm
      let e : {ψ : F →ₐ[ℚ] PadicAlgCl l // res ψ = φ} ≃ (F →ₐ[k] PadicAlgCl l) :=
        { toFun ψ := { ψ.1 with commutes' := fun x ↦ AlgHom.congr_fun ψ.2 x }
          invFun ψ := ⟨ψ.restrictScalars ℚ, AlgHom.ext fun x ↦ ψ.commutes x⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, AlgHom.card k F (PadicAlgCl l)]
    have h_comp (ψ : F →ₐ[ℚ] PadicAlgCl l) :
        FinPlace.comap f (placeOfEmb ψ.toRingHom) = placeOfEmb (res ψ).toRingHom := by
      ext x
      simp [FinPlace.mem_comap, mem_placeOfEmb, res, incl]
    have h_sum :
        ∑ ψ : F →ₐ[ℚ] PadicAlgCl l, h (FinPlace.comap f (placeOfEmb ψ.toRingHom)) =
          Module.finrank k F * ∑ φ : k →ₐ[ℚ] PadicAlgCl l, h (placeOfEmb φ.toRingHom) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      have h_const :
          ∀ ψ ∈ Finset.univ.filter (fun ψ : F →ₐ[ℚ] PadicAlgCl l ↦ res ψ = φ),
            h (FinPlace.comap f (placeOfEmb ψ.toRingHom)) = h (placeOfEmb φ.toRingHom) := by
        intro ψ hψ
        rw [h_comp ψ, (Finset.mem_filter.1 hψ).2]
      rw [Finset.sum_congr rfl h_const, Finset.sum_const, h_fiber φ, nsmul_eq_mul]
    have hF_pos : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have h_mul : (Module.finrank ℚ F : ℝ) = Module.finrank k F * Module.finrank ℚ k := by
      rw [mul_comm]
      exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
    apply mul_left_cancel₀ hF_pos
    rw [← sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove F, h_sum,
      sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove k, ← mul_assoc, h_mul]
  · simp [avgOverPrimesAbove, finPlacesAbove, hl]

private lemma exists_invGainFactor_aux {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (ς₀ : InfinitePlace k) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) (g' : FinPlace k → ℤ) :
    ∃ c : k, c ≠ 0 ∧
      (∀ (l : ℕ) [Fact l.Prime] [PadicPlace l],
        ‖ιₚ (ς₀.embedding c)‖ ≤
          if l ∈ U then
            (l : ℝ) ^ ((g' (primeBelow ς₀ (p := l)) : ℝ) /
              ((primeBelow ς₀ (p := l)).asIdeal.ramificationIdx ℤ : ℝ))
          else 1) ∧
      ∀ σ : ℂ ≃+* ℂ, Real.log ‖σ (ς₀.embedding c)‖ ≤
        Real.log |(NumberField.discr k : ℝ)| / (2 * Module.finrank ℚ k) -
          ∑ l ∈ U, avgOverPrimesAbove k l
            (fun q ↦ (g' q : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ)) * Real.log l := by
  let S : Finset (FinPlace k) := U.biUnion (finPlacesAbove k)
  obtain ⟨c, hc_ne, hc_in, hc_out, hc_arch⟩ := New.exists_gainScalar_at_places S g'
  have h_le_one (l : ℕ) [Fact l.Prime] [PadicPlace l] (x : k)
      (hx : (primeBelow ς₀ (p := l)).valuation k x ≤ 1) : ‖ιₚ (ς₀.embedding x)‖ ≤ 1 := by
    have h_pb : primeBelow ς₀ (p := l) = placeOfEmb (ιₚ.comp ς₀.embedding) :=
      IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a ↦ by simp [primeBelow, mem_placeOfEmb])
    have h_eq := isEquiv_placeOfEmb (σ := ιₚ.comp ς₀.embedding)
    have h1 : (NormedField.valuation.comap (ιₚ.comp ς₀.embedding)) x ≤
        (NormedField.valuation.comap (ιₚ.comp ς₀.embedding)) 1 :=
      h_eq.le_iff_le.2 (by simpa [h_pb] using hx)
    have h2 : (‖ιₚ (ς₀.embedding x)‖₊ : NNReal) ≤ 1 := by
      simpa [Valuation.comap_apply, NormedField.valuation_apply] using h1
    exact_mod_cast h2
  refine ⟨c, hc_ne, fun l hl _ ↦ ?_, fun σ ↦ ?_⟩
  · set q : FinPlace k := primeBelow ς₀ (p := l)
    split_ifs with hlU
    · have hl_prime : l.Prime := hU l hlU
      have hq_l : (l : 𝓞 k) ∈ q.asIdeal := natCast_mem_primeBelow ς₀
      have hq_mem : q ∈ S := Finset.mem_biUnion.2 ⟨l, hlU, (mem_finPlacesAbove_iff hl_prime).2 hq_l⟩
      have hq_e_eq : q.asIdeal.ramificationIdx ℤ = multiplicity q.asIdeal (Ideal.span {(l : 𝓞 k)}) :=
        ramificationIdx_eq_multiplicity_natCast hq_l
      set e : ℕ := q.asIdeal.ramificationIdx ℤ
      have he_pos : 0 < e := q.asIdeal.ramificationIdx_pos ℤ
      have hq_val_l : q.valuation k (l : k) = WithZero.exp (-(e : ℤ)) := by
        have h_eq : q.valuation k (l : k) = q.intValuation (l : 𝓞 k) := by
          simpa using q.valuation_of_algebraMap (l : 𝓞 k)
        rw [h_eq, q.intValuation_eq_exp_neg_multiplicity (Nat.cast_ne_zero.2 hl_prime.ne_zero),
          ← hq_e_eq]
      have hq_mul : q.valuation k (c ^ e * (l : k) ^ (g' q)) ≤ 1 := by
        rw [map_mul, map_pow, map_zpow₀, hq_val_l, ← WithZero.exp_zsmul, zsmul_eq_mul]
        calc q.valuation k c ^ e * WithZero.exp (g' q * -(e : ℤ))
            ≤ WithZero.exp (g' q) ^ e * WithZero.exp (g' q * -(e : ℤ)) :=
              mul_le_mul' (pow_le_pow_left' (hc_in q hq_mem) e) le_rfl
          _ = WithZero.exp ((e : ℤ) * g' q + g' q * -(e : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]
          _ = 1 := by
              rw [show (e : ℤ) * g' q + g' q * -(e : ℤ) = 0 by ring, WithZero.exp_zero]
      have h_prod_le : ‖ιₚ (ς₀.embedding c)‖ ^ e * ‖(l : ℂ_[l])‖ ^ (g' q) ≤ 1 := by
        have h := h_le_one l (c ^ e * (l : k) ^ (g' q)) hq_mul
        simpa [map_mul, map_pow, map_zpow₀, norm_mul, _root_.norm_pow, _root_.norm_zpow] using h
      have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.2 hl_prime.pos
      have h_norm_l : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := norm_p_eq_inv
      have h_pow_le : ‖ιₚ (ς₀.embedding c)‖ ^ e ≤ ((l : ℝ) ^ ((g' q : ℝ) / (e : ℝ))) ^ e := by
        rw [h_norm_l, inv_zpow, ← zpow_neg] at h_prod_le
        have hpos_zpow : (0 : ℝ) < (l : ℝ) ^ (-g' q) := zpow_pos hl_pos _
        calc ‖ιₚ (ς₀.embedding c)‖ ^ e
            ≤ 1 / (l : ℝ) ^ (-g' q) := (le_div_iff₀ hpos_zpow).2 h_prod_le
          _ = (l : ℝ) ^ (g' q : ℝ) := by
              rw [one_div, zpow_neg, inv_inv, Real.rpow_intCast]
          _ = ((l : ℝ) ^ ((g' q : ℝ) / (e : ℝ))) ^ e := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hl_pos.le,
                div_mul_cancel₀ _ (Nat.cast_ne_zero.2 he_pos.ne')]
      exact le_of_pow_le_pow_left₀ he_pos.ne' (Real.rpow_nonneg hl_pos.le _) h_pow_le
    · have hq_not : q ∉ S := by
        intro hmem
        obtain ⟨p, hpU, hqp⟩ := Finset.mem_biUnion.1 hmem
        have hp_prime : p.Prime := hU p hpU
        have hp_ne : p ≠ l := fun h ↦ hlU (h ▸ hpU)
        have h_cop : Nat.Coprime p l := (Nat.coprime_primes hp_prime hl.out).2 hp_ne
        exact q.isPrime.notMem_of_isCoprime_of_mem h_cop.cast
          ((mem_finPlacesAbove_iff hp_prime).1 hqp) (natCast_mem_primeBelow ς₀)
      exact h_le_one l c (hc_out q hq_not)
  · have h_disj : Set.PairwiseDisjoint (U : Set ℕ) (finPlacesAbove k) := by
      intro p hp l hl hne
      refine Finset.disjoint_left.2 fun q hqp hql ↦ ?_
      have h_cop : Nat.Coprime p l := (Nat.coprime_primes (hU p hp) (hU l hl)).2 hne
      exact q.isPrime.notMem_of_isCoprime_of_mem h_cop.cast
        ((mem_finPlacesAbove_iff (hU p hp)).1 hqp) ((mem_finPlacesAbove_iff (hU l hl)).1 hql)
    have h_sum : (∑ q ∈ S, (g' q : ℝ) * Real.log q.q) / Module.finrank ℚ k =
        ∑ l ∈ U, avgOverPrimesAbove k l
          (fun q ↦ (g' q : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ)) * Real.log l := by
      rw [Finset.sum_biUnion h_disj, Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_prime : l.Prime := hU l hl
      have : Fact l.Prime := ⟨hl_prime⟩
      rw [avgOverPrimesAbove, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_l : (l : 𝓞 k) ∈ q.asIdeal := (mem_finPlacesAbove_iff hl_prime).1 hq
      have he_ne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (q.asIdeal.ramificationIdx_pos ℤ).ne'
      rw [q.q_eq_pow_inertiaDeg hq_l, Nat.cast_pow, Real.log_pow, FinPlace.localDeg, Nat.cast_mul]
      field_simp [he_ne]
    simpa [h_sum] using hc_arch (σ.toRingHom.comp ς₀.embedding)

/-- **Lemma `lem:cB` (`erh-roadmap.tex` §3.5): all-reading gain-normalising scalar `c_B ∈ kˣ`
(allowing ramified primes).**
For any totally real number field `k`, any embedding `ς₀ : InfinitePlace k`, any finite set `U` of
rational primes (ramified or unramified — no `¬p ∣ discr k` assumption), and any integer profile
`g : FinPlace k → ℤ`, choosing the ideal exponents `e_𝔮 · g 𝔮` yields a nonzero `c : k` such that:
* for every prime `l` and `l`-adic place `ιₚ`, `‖ιₚ (ς₀ c)‖ ≤ ‖(l : ℂ_[l])‖ ^ (-g 𝔮_ι)` if
  `l ∈ U` and `‖ιₚ (ς₀ c)‖ ≤ 1` if `l ∉ U` (where `𝔮_ι = primeBelow ς₀`),
* for every `σ : ℂ ≃+* ℂ`,
  `log ‖σ (ς₀ c)‖ ≤ log |discr k| / (2 [k : ℚ]) - ∑ l ∈ U, avgOverPrimesAbove k l (g ·) * log l`. -/
lemma exists_invGainFactor {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (ς₀ : InfinitePlace k) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) (g : FinPlace k → ℤ) :
    ∃ c : k, c ≠ 0 ∧
      (∀ (l : ℕ) [Fact l.Prime] [PadicPlace l],
        ‖ιₚ (ς₀.embedding c)‖ ≤
          if l ∈ U then ‖(l : ℂ_[l])‖ ^ (-g (primeBelow ς₀ (p := l))) else 1) ∧
      ∀ σ : ℂ ≃+* ℂ, Real.log ‖σ (ς₀.embedding c)‖ ≤
        Real.log |(NumberField.discr k : ℝ)| / (2 * Module.finrank ℚ k) -
          ∑ l ∈ U, avgOverPrimesAbove k l (fun q ↦ (g q : ℝ)) * Real.log l := by
  obtain ⟨c, hc_ne, hc_fin, hc_arch⟩ :=
    exists_invGainFactor_aux ς₀ U hU (fun q ↦ (q.asIdeal.ramificationIdx ℤ : ℤ) * g q)
  have h_div (q : FinPlace k) :
      (((q.asIdeal.ramificationIdx ℤ : ℤ) * g q : ℤ) : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ) =
        (g q : ℝ) := by
    have he_ne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (q.asIdeal.ramificationIdx_pos ℤ).ne'
    push_cast
    exact mul_div_cancel_left₀ _ he_ne
  refine ⟨c, hc_ne, fun l hl _ ↦ ?_, fun σ ↦ by simpa only [h_div] using hc_arch σ⟩
  have h := hc_fin l
  split_ifs at h ⊢ with hlU
  · rw [h_div, Real.rpow_intCast] at h
    simpa [norm_p_eq_inv, inv_zpow, zpow_neg] using h
  · exact h

/-- **All-reading Minkowski scalar allowing ramified primes and real-valued gain profiles (R13
`auxiliary-upper-assembly.md` §4 eqs. (13)–(14)).**
For any totally real number field `k` (in particular `D = maximalRealSubfield (galoisClosureC F)`),
any embedding `ς₀ : InfinitePlace k`, any finite set `U` of rational primes (ramified or
unramified — no `¬p ∣ discr k` assumption), and any real-valued profile `b : FinPlace k → ℝ`,
choosing the inverse ideal `𝔗 = ∏_{v ∣ l ∈ U} v ^ ⌈e_v b_v⌉` yields a nonzero `c : k` such that:
* at every prime `l ∈ U` and `l`-adic reading `ιₚ` inducing `v = primeBelow ς₀`:
  `‖ιₚ (ς₀ c)‖ ≤ l ^ (b v + 1)` (i.e., normalized valuation `v_l(c) ≥ -b v - 1`, eq. (14));
* at every prime `l ∉ U` and `l`-adic reading `ιₚ`: `‖ιₚ (ς₀ c)‖ ≤ 1` (integral away from `U`);
* at every archimedean embedding `σ : ℂ ≃+* ℂ`:
  `log ‖σ (ς₀ c)‖ ≤ log |discr k| / (2 [k : ℚ]) - ∑ l ∈ U, avgOverPrimesAbove k l b * log l`
  (equivalently `2 log |σ c| ≤ -2 ∑ l ∈ U, ⟨b_l⟩ log l + log rd(k)`, eq. (13)). -/
lemma exists_invGainFactor_real {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (ς₀ : InfinitePlace k) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) (b : FinPlace k → ℝ) :
    ∃ c : k, c ≠ 0 ∧
      (∀ (l : ℕ) [Fact l.Prime] [PadicPlace l],
        ‖ιₚ (ς₀.embedding c)‖ ≤
          if l ∈ U then (l : ℝ) ^ (b (primeBelow ς₀ (p := l)) + 1) else 1) ∧
      ∀ σ : ℂ ≃+* ℂ, Real.log ‖σ (ς₀.embedding c)‖ ≤
        Real.log |(NumberField.discr k : ℝ)| / (2 * Module.finrank ℚ k) -
          ∑ l ∈ U, avgOverPrimesAbove k l b * Real.log l := by
  obtain ⟨c, hc_ne, hc_fin, hc_arch⟩ :=
    exists_invGainFactor_aux ς₀ U hU (fun q ↦ ⌈(q.asIdeal.ramificationIdx ℤ : ℝ) * b q⌉)
  refine ⟨c, hc_ne, fun l hl _ ↦ ?_, fun σ ↦ ?_⟩
  · have h := hc_fin l
    split_ifs at h ⊢ with hlU
    · set q := primeBelow ς₀ (p := l)
      have he_pos : (0 : ℝ) < (q.asIdeal.ramificationIdx ℤ : ℝ) :=
        Nat.cast_pos.2 (q.asIdeal.ramificationIdx_pos ℤ)
      have he_ge_one : (1 : ℝ) ≤ (q.asIdeal.ramificationIdx ℤ : ℝ) :=
        mod_cast q.asIdeal.ramificationIdx_pos ℤ
      have h_exp : (⌈(q.asIdeal.ramificationIdx ℤ : ℝ) * b q⌉ : ℝ) /
          (q.asIdeal.ramificationIdx ℤ : ℝ) ≤ b q + 1 := by
        rw [div_le_iff₀ he_pos]
        linarith [Int.ceil_lt_add_one ((q.asIdeal.ramificationIdx ℤ : ℝ) * b q)]
      exact h.trans (Real.rpow_le_rpow_of_exponent_le (mod_cast hl.out.one_le) h_exp)
    · exact h
  · have h_sum : ∑ l ∈ U, avgOverPrimesAbove k l b * Real.log l ≤
        ∑ l ∈ U, avgOverPrimesAbove k l
          (fun q ↦ (⌈(q.asIdeal.ramificationIdx ℤ : ℝ) * b q⌉ : ℝ) /
            (q.asIdeal.ramificationIdx ℤ : ℝ)) * Real.log l := by
      refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right ?_
        (Real.log_nonneg (mod_cast (hU l hl).one_le))
      refine avgOverPrimesAbove_mono k l fun q _ ↦ ?_
      have he_pos : (0 : ℝ) < (q.asIdeal.ramificationIdx ℤ : ℝ) :=
        Nat.cast_pos.2 (q.asIdeal.ramificationIdx_pos ℤ)
      rw [le_div_iff₀ he_pos, mul_comm]
      exact Int.le_ceil _
    exact (hc_arch σ).trans (by linarith)

/-- The Galois closure `galoisClosureC F ⊂ ℂ` of a number field `F` is generated over `ℚ` by the
ranges of all complex embeddings `σ : F →+* ℂ`. -/
lemma galoisClosureC_eq_iSup_fieldRange (F : Type) [Field F] [NumberField F] :
    galoisClosureC F = ⨆ σ : F →+* ℂ, σ.toRatAlgHom.fieldRange := by
  refine le_antisymm ?_ (iSup_le fun σ _ ⟨x, hx⟩ ↦ hx ▸ mem_galoisClosureC F σ x)
  let liftΩ : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K₀ : IntermediateField ℚ Ω := (Ω.fieldEmb F).toRatAlgHom.fieldRange
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  change liftΩ y ∈ ⨆ σ : F →+* ℂ, σ.toRatAlgHom.fieldRange
  have h_le : galoisClosureΩ F ≤
      (⨆ σ : F →+* ℂ, σ.toRatAlgHom.fieldRange).comap liftΩ := by
    rw [galoisClosureΩ, normalClosure_def]
    refine iSup_le fun f ↦ ?_
    rintro _ ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
    let σ : F →+* ℂ := (liftΩ.comp (f.comp ((Ω.fieldEmb F).toRatAlgHom.codRestrict K₀.toSubalgebra
      fun a ↦ ⟨a, rfl⟩))).toRingHom
    exact le_iSup (fun τ : F →+* ℂ ↦ τ.toRatAlgHom.fieldRange) σ ⟨x, rfl⟩
  exact h_le hy

/-- **The Galois closure `galoisClosureC F ⊂ ℂ` of any CM field `F` is a CM field.**
Complex conjugation on `ℂ` stabilizes `galoisClosureC F` and commutes with every complex embedding
`galoisClosureC F →+* ℂ` (checked on the generating ranges `σ(F)` via `map_star_complex`), so
`New.isCMField_of_forall_exists_conj` applies. -/
instance isCMField_galoisClosureC (F : Type) [Field F] [NumberField F] [IsCMField F] :
    IsCMField (galoisClosureC F) := by
  -- Step 1: complex conjugation on `ℂ` stabilizes `galoisClosureC F`.
  have h_star_mem : ∀ z ∈ galoisClosureC F, star z ∈ galoisClosureC F := by
    let S : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | star z ∈ galoisClosureC F}
        mul_mem' := fun {a b} ha hb ↦ by
          change star (a * b) ∈ galoisClosureC F
          rw [star_mul, mul_comm]
          exact (galoisClosureC F).mul_mem ha hb
        one_mem' := by
          change star (1 : ℂ) ∈ galoisClosureC F
          rw [star_one]
          exact (galoisClosureC F).one_mem
        add_mem' := fun {a b} ha hb ↦ by
          change star (a + b) ∈ galoisClosureC F
          rw [star_add]
          exact (galoisClosureC F).add_mem ha hb
        zero_mem' := by
          change star (0 : ℂ) ∈ galoisClosureC F
          rw [star_zero]
          exact (galoisClosureC F).zero_mem
        algebraMap_mem' := fun r ↦ by
          change star (algebraMap ℚ ℂ r) ∈ galoisClosureC F
          have hq : star (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r := by
            rw [Complex.star_def, RingHom.map_rat_algebraMap]
          rw [hq]
          exact (galoisClosureC F).algebraMap_mem r
        inv_mem' := fun {x} hx ↦ by
          change star x⁻¹ ∈ galoisClosureC F
          rw [star_inv₀]
          exact (galoisClosureC F).inv_mem hx }
    have h_le : galoisClosureC F ≤ S := by
      rw [galoisClosureC_eq_iSup_fieldRange]
      refine iSup_le fun σ _ ⟨x, hx⟩ ↦ ?_
      change star _ ∈ galoisClosureC F
      rw [← hx]
      change star (σ x) ∈ galoisClosureC F
      rw [← map_star_complex σ x]
      exact mem_galoisClosureC F σ (star x)
    exact fun z hz ↦ h_le hz
  -- Step 2: `z ↦ ⟨star z, h_star_mem z.2⟩` intertwines complex conjugation under EVERY embedding.
  have h_conj : ∀ x : galoisClosureC F, ∃ y : galoisClosureC F,
      ∀ φ : galoisClosureC F →+* ℂ, φ y = star (φ x) := by
    let conjG : galoisClosureC F →+* galoisClosureC F :=
      { toFun := fun x ↦ ⟨star x.1, h_star_mem x.1 x.2⟩
        map_one' := Subtype.ext (star_one ℂ)
        map_mul' := fun x y ↦ Subtype.ext (by simp [star_mul, mul_comm])
        map_zero' := Subtype.ext (star_zero ℂ)
        map_add' := fun x y ↦ Subtype.ext (star_add x.1 y.1) }
    let T : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ galoisClosureC F,
          ∀ φ : galoisClosureC F →+* ℂ, φ (conjG ⟨z, hz⟩) = star (φ ⟨z, hz⟩)}
        mul_mem' := by
          rintro _ _ ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
          refine ⟨(galoisClosureC F).mul_mem ha hb, fun φ ↦ ?_⟩
          have hmul : (⟨_ * _, (galoisClosureC F).mul_mem ha hb⟩ : galoisClosureC F) =
              ⟨_, ha⟩ * ⟨_, hb⟩ := rfl
          rw [hmul, map_mul, map_mul, map_mul, ha_eq φ, hb_eq φ, star_mul, mul_comm]
        one_mem' := ⟨(galoisClosureC F).one_mem, fun φ ↦ by
          change φ (conjG 1) = star (φ 1)
          rw [map_one, map_one, star_one]⟩
        add_mem' := by
          rintro _ _ ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
          refine ⟨(galoisClosureC F).add_mem ha hb, fun φ ↦ ?_⟩
          have hadd : (⟨_ + _, (galoisClosureC F).add_mem ha hb⟩ : galoisClosureC F) =
              ⟨_, ha⟩ + ⟨_, hb⟩ := rfl
          rw [hadd, map_add, map_add, map_add, ha_eq φ, hb_eq φ, star_add]
        zero_mem' := ⟨(galoisClosureC F).zero_mem, fun φ ↦ by
          change φ (conjG 0) = star (φ 0)
          rw [map_zero, map_zero, star_zero]⟩
        inv_mem' := by
          rintro _ ⟨ha, ha_eq⟩
          refine ⟨(galoisClosureC F).inv_mem ha, fun φ ↦ ?_⟩
          have hinv : (⟨_⁻¹, (galoisClosureC F).inv_mem ha⟩ : galoisClosureC F) =
              (⟨_, ha⟩ : galoisClosureC F)⁻¹ := rfl
          rw [hinv, map_inv₀, map_inv₀, map_inv₀, ha_eq φ, star_inv₀]
        algebraMap_mem' := fun r ↦ ⟨(galoisClosureC F).algebraMap_mem r, fun φ ↦ by
          have h_rat_star : star (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r := by
            rw [Complex.star_def, RingHom.map_rat_algebraMap]
          have hq : conjG ⟨algebraMap ℚ ℂ r, (galoisClosureC F).algebraMap_mem r⟩ =
              ⟨algebraMap ℚ ℂ r, (galoisClosureC F).algebraMap_mem r⟩ :=
            Subtype.ext h_rat_star
          rw [hq]
          have hφq : φ ⟨algebraMap ℚ ℂ r, (galoisClosureC F).algebraMap_mem r⟩ =
              algebraMap ℚ ℂ r := by
            change φ (algebraMap ℚ (galoisClosureC F) r) = _
            exact map_ratCast φ r
          rw [hφq, h_rat_star]⟩ }
    have h_le : galoisClosureC F ≤ T := by
      rw [galoisClosureC_eq_iSup_fieldRange]
      refine iSup_le fun σ _ ⟨x, hx⟩ ↦ ?_
      subst hx
      have hmem : σ.toRatAlgHom.toRingHom x ∈ galoisClosureC F := mem_galoisClosureC F σ x
      refine ⟨hmem, fun φ ↦ ?_⟩
      have h_star_eq : conjG ⟨σ.toRatAlgHom.toRingHom x, hmem⟩ = toGaloisClosureC F σ (star x) :=
        Subtype.ext (map_star_complex σ x).symm
      rw [h_star_eq]
      change (φ.comp (toGaloisClosureC F σ).toRingHom) (star x) =
        star ((φ.comp (toGaloisClosureC F σ).toRingHom) x)
      exact map_star_complex _ x
    intro x
    obtain ⟨_, hx_eq⟩ := h_le x.2
    exact ⟨conjG x, hx_eq⟩
  -- Step 3: embed `F` into `galoisClosureC F` via any `σ₀ : F →+* ℂ` and invoke the CM criterion.
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  let _ : Algebra F (galoisClosureC F) := (toGaloisClosureC F σ₀).toRingHom.toAlgebra
  exact New.isCMField_of_forall_exists_conj F h_conj

/-- **The maximal real subfield `D = maximalRealSubfield (galoisClosureC F)` of the Galois closure
of any CM field `F` is Galois over `ℚ`** (R13 `auxiliary-upper-assembly.md` §4 & M9 Stage-2
`K_norm^+`). -/
instance isGalois_maximalRealSubfield_galoisClosureC (F : Type) [Field F] [NumberField F]
    [IsCMField F] : IsGalois ℚ (NumberField.maximalRealSubfield (galoisClosureC F)) := by
  let L := galoisClosureC F
  let D := NumberField.maximalRealSubfield L
  have h_norm : Normal ℚ D := ⟨fun x ↦ by
    -- `minpoly ℚ (x : L) = minpoly ℚ x` splits over `L`; every root in `L` is `g (x : L)` for
    -- some `g ∈ Gal(L/ℚ)`, hence fixed by `star` (centrality of `star` on `L`), so lies in `D`.
    have h_min : minpoly ℚ (x : L) = minpoly ℚ x :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ D L) (Subtype.val_injective) x
    have h_splits_L : ((minpoly ℚ x).map (algebraMap ℚ L)).Splits := by
      rw [← h_min]
      exact Normal.splits (F := ℚ) (K := L) inferInstance (x : L)
    have h_roots_in_D : ∀ r ∈ ((minpoly ℚ x).map (algebraMap ℚ L)).roots, r ∈ D := by
      intro r hr
      have hr_root : Polynomial.aeval r (minpoly ℚ (x : L)) = 0 := by
        rw [h_min]
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using Polynomial.isRoot_of_mem_roots hr
      let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (x : L))
      have h_pb_root : Polynomial.aeval r (minpoly ℚ pb.gen) = 0 := by
        have h_gen : minpoly ℚ pb.gen = minpoly ℚ (x : L) := by
          have h1 := minpoly.algHom_eq (IntermediateField.adjoin ℚ {(x : L)}).val
            Subtype.val_injective pb.gen
          simpa [pb, IntermediateField.adjoin.powerBasis_gen] using h1.symm
        rwa [h_gen]
      let f : IntermediateField.adjoin ℚ {(x : L)} →ₐ[ℚ] L := pb.lift r h_pb_root
      let g : L →ₐ[ℚ] L := f.liftNormal L
      have hg : g (x : L) = r := by
        have h1 := AlgHom.liftNormal_commutes f L pb.gen
        have h2 : f pb.gen = r := pb.lift_gen r h_pb_root
        have h3 : (pb.gen : L) = (x : L) := by
          simp [pb, IntermediateField.adjoin.powerBasis_gen]
        rw [← h3]
        exact h1.trans h2
      rw [← hg, New.mem_maximalRealSubfield_iff_star_eq]
      -- `star` on the CM field `L` commutes with every `g : L →ₐ[ℚ] L`.
      have h_comm : star (g (x : L)) = g (star (x : L)) := by
        obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
        apply φ.injective
        rw [map_star_complex φ]
        exact (map_star_complex (φ.comp g.toRingHom) (x : L)).symm
      rw [h_comm, New.mem_maximalRealSubfield_iff_star_eq.1 x.2]
    have h_eq : ((minpoly ℚ x).map (algebraMap ℚ D)).map (IsScalarTower.toAlgHom ℚ D L).toRingHom =
        (minpoly ℚ x).map (algebraMap ℚ L) := by
      rw [Polynomial.map_map]
      rfl
    let R : Multiset D := ((minpoly ℚ x).map (algebraMap ℚ L)).roots.pmap
      (fun r (hr : r ∈ ((minpoly ℚ x).map (algebraMap ℚ L)).roots) ↦ ⟨r, h_roots_in_D r hr⟩)
      (fun _ hr ↦ hr)
    let f_D : Polynomial D :=
      Polynomial.C ((minpoly ℚ x).map (algebraMap ℚ D)).leadingCoeff *
        (R.map fun d : D ↦ Polynomial.X - Polynomial.C d).prod
    have hf_map : f_D.map (IsScalarTower.toAlgHom ℚ D L).toRingHom =
        ((minpoly ℚ x).map (algebraMap ℚ D)).map (IsScalarTower.toAlgHom ℚ D L).toRingHom := by
      rw [h_eq, h_splits_L.eq_prod_roots]
      simp only [f_D, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X]
      congr 1
      · congr 1
        rw [← h_eq, Polynomial.leadingCoeff_map_of_injective
          (f := (IsScalarTower.toAlgHom ℚ D L).toRingHom) Subtype.val_injective]
      · congr 1
        simp only [R, Multiset.map_pmap]
        exact Multiset.pmap_eq_map (p := fun a ↦ a ∈ ((minpoly ℚ x).map (algebraMap ℚ L)).roots)
          (f := fun a : L ↦ Polynomial.X - Polynomial.C a) _ _
    have hf_eq : (minpoly ℚ x).map (algebraMap ℚ D) = f_D :=
      (Polynomial.map_injective _ Subtype.val_injective hf_map).symm
    rw [hf_eq]
    refine Polynomial.Splits.mul (Polynomial.Splits.C _)
      (Polynomial.Splits.multisetProd fun p hp ↦ ?_)
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 hp
    exact Polynomial.Splits.X_sub_C d⟩
  exact {}

/-! ### Compositum different, `K_norm^+` discriminant bound, and real-place pullback (M-6) -/

private lemma sum_map_mul_traceDual_eq_ite {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℚ K) (φ ψ : K →ₐ[ℚ] ℂ) :
    ∑ i : ι, ψ (B.traceDual i) * φ (B i) = if ψ = φ then 1 else 0 := by
  have h_li : LinearIndependent ℂ (fun η : K →ₐ[ℚ] ℂ ↦ (η : K → ℂ)) :=
    (linearIndependent_monoidHom K ℂ).comp
      (fun η : K →ₐ[ℚ] ℂ ↦ (η : K →* ℂ))
      (fun _ _ h ↦ AlgHom.ext fun x ↦ DFunLike.congr_fun h x)
  let c : (K →ₐ[ℚ] ℂ) → ℂ := fun η ↦ (∑ i : ι, η (B.traceDual i) * φ (B i)) - if η = φ then 1 else 0
  have h_sum_zero : ∑ η : K →ₐ[ℚ] ℂ, c η • (η : K → ℂ) = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h_repr : x = ∑ i : ι, Algebra.trace ℚ K (B.traceDual i * x) • B i := by
      conv_lhs => rw [← B.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • B i) ?_
      conv_rhs => rw [← B.sum_repr x]
      simp_rw [Finset.mul_sum, map_sum, mul_smul_comm, LinearMap.map_smul]
      simp [apply_ite]
    have h_phi : φ x = ∑ η : K →ₐ[ℚ] ℂ, (∑ i : ι, η (B.traceDual i) * φ (B i)) * η x := by
      conv_lhs => rw [h_repr]
      rw [map_sum]
      have h_term (i : ι) :
          φ (Algebra.trace ℚ K (B.traceDual i * x) • B i) =
            (∑ η : K →ₐ[ℚ] ℂ, η (B.traceDual i) * η x) * φ (B i) := by
        rw [AlgHom.map_smul_of_tower, Algebra.smul_def, trace_eq_sum_embeddings ℂ]
        congr 1
        refine Finset.sum_congr rfl fun η _ ↦ map_mul η _ _
      simp_rw [h_term, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h_ite : ∑ η : K →ₐ[ℚ] ℂ, (if η = φ then (1 : ℂ) else 0) * η x = φ x := by
      simp
    have h_sub : ∑ η : K →ₐ[ℚ] ℂ, c η * η x =
        (∑ η : K →ₐ[ℚ] ℂ, (∑ i : ι, η (B.traceDual i) * φ (B i)) * η x) -
          ∑ η : K →ₐ[ℚ] ℂ, (if η = φ then (1 : ℂ) else 0) * η x := by
      simp [c, sub_mul, Finset.sum_sub_distrib]
    rw [h_sub, ← h_phi, h_ite, sub_self]
  have h_coeff := Fintype.linearIndependent_iff.1 h_li c h_sum_zero ψ
  exact sub_eq_zero.1 h_coeff

private lemma isIntegral_mul_traceDual_of_mem_differentIdeal {K : Type} [Field K] [NumberField K]
    {c : ℕ} (hc : (c : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K))
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    IsIntegral ℤ ((c : K) * (NumberField.integralBasis K).traceDual i) := by
  let B := NumberField.integralBasis K
  have hmem_td : B.traceDual i ∈
      Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := by
    rw [Submodule.mem_traceDual_iff_isIntegral]
    intro y hy
    rw [Submodule.mem_one] at hy
    obtain ⟨y₀, rfl⟩ := hy
    have hrepr : (algebraMap (𝓞 K) K y₀) =
        ∑ k, (algebraMap ℤ ℚ ((NumberField.RingOfIntegers.basis K).repr y₀ k)) • B k := by
      have h0 := ((NumberField.RingOfIntegers.basis K).sum_repr y₀).symm
      have h1 := congrArg (algebraMap (𝓞 K) K) h0
      simpa [B, map_sum, map_zsmul, Algebra.smul_def, NumberField.integralBasis_apply] using h1
    rw [Algebra.traceForm_apply, hrepr, Finset.mul_sum, map_sum]
    have h_tr : ∑ k, Algebra.trace ℚ K
        (B.traceDual i * (algebraMap ℤ ℚ ((NumberField.RingOfIntegers.basis K).repr y₀ k) • B k)) =
          algebraMap ℤ ℚ ((NumberField.RingOfIntegers.basis K).repr y₀ i) := by
      simp_rw [mul_smul_comm, LinearMap.map_smul]
      simp [apply_ite]
    rw [h_tr]
    exact isIntegral_algebraMap
  have hc_mem : ((c : K)) ∈
      (IsLocalization.coeSubmodule K (differentIdeal ℤ (𝓞 K)) : Submodule (𝓞 K) K) :=
    ⟨(c : 𝓞 K), hc, by simp⟩
  rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at hc_mem
  have h1 := hc_mem (B.traceDual i) hmem_td
  rw [Submodule.mem_one] at h1
  obtain ⟨w, hw⟩ := h1
  rw [← hw]
  exact w.2

/-- **Compositum different bound (arbitrary finite extensions inside `ℂ`):**
if `(c₁ : 𝓞 L₁) ∈ differentIdeal ℤ (𝓞 L₁)` and `(c₂ : 𝓞 L₂) ∈ differentIdeal ℤ (𝓞 L₂)`, then
`((c₁ * c₂ : ℕ) : 𝓞 (L₁ ⊔ L₂)) ∈ differentIdeal ℤ (𝓞 (L₁ ⊔ L₂))` (without assuming linear
disjointness or tameness). -/
lemma mul_mem_differentIdeal_sup (L₁ L₂ : IntermediateField ℚ ℂ)
    [NumberField L₁] [NumberField L₂]
    {c₁ c₂ : ℕ}
    (hc₁ : (c₁ : 𝓞 L₁) ∈ differentIdeal ℤ (𝓞 L₁))
    (hc₂ : (c₂ : 𝓞 L₂) ∈ differentIdeal ℤ (𝓞 L₂))
    [NumberField (L₁ ⊔ L₂ : IntermediateField ℚ ℂ)] :
    ((c₁ * c₂ : ℕ) : 𝓞 (L₁ ⊔ L₂ : IntermediateField ℚ ℂ)) ∈
      differentIdeal ℤ (𝓞 (L₁ ⊔ L₂ : IntermediateField ℚ ℂ)) := by
  let L : IntermediateField ℚ ℂ := L₁ ⊔ L₂
  let inc₁ : L₁ →ₐ[ℚ] L := IntermediateField.inclusion le_sup_left
  let inc₂ : L₂ →ₐ[ℚ] L := IntermediateField.inclusion le_sup_right
  let B₁ := NumberField.integralBasis L₁
  let B₂ := NumberField.integralBasis L₂
  have hB₁_int (i) : IsIntegral ℤ (B₁ i) := by
    rw [show B₁ i = NumberField.integralBasis L₁ i from rfl, NumberField.integralBasis_apply]
    exact (NumberField.RingOfIntegers.basis L₁ i).2
  have hB₂_int (j) : IsIntegral ℤ (B₂ j) := by
    rw [show B₂ j = NumberField.integralBasis L₂ j from rfl, NumberField.integralBasis_apply]
    exact (NumberField.RingOfIntegers.basis L₂ j).2
  have hdual₁ (i) : IsIntegral ℤ ((c₁ : L₁) * B₁.traceDual i) :=
    isIntegral_mul_traceDual_of_mem_differentIdeal hc₁ i
  have hdual₂ (j) : IsIntegral ℤ ((c₂ : L₂) * B₂.traceDual j) :=
    isIntegral_mul_traceDual_of_mem_differentIdeal hc₂ j
  -- Show `(c₁ * c₂ : L) ∈ coeSubmodule L (differentIdeal ℤ (𝓞 L))` via `traceDual`.
  suffices h_coe : (((c₁ * c₂ : ℕ) : L)) ∈
      (IsLocalization.coeSubmodule L (differentIdeal ℤ (𝓞 L)) : Submodule (𝓞 L) L) by
    obtain ⟨x, hx_mem, hx_eq⟩ := h_coe
    have hx : x = ((c₁ * c₂ : ℕ) : 𝓞 L) :=
      (IsFractionRing.injective (𝓞 L) L) (by simpa using hx_eq)
    rwa [← hx]
  rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem]
  intro z hz
  -- Express `z` as a double sum over `B₁` and `B₂` using embedding orthogonality.
  have hz_eq : z = ∑ i, ∑ j,
      (Algebra.trace ℚ L (z * (inc₁ (B₁ i) * inc₂ (B₂ j)))) •
        (inc₁ (B₁.traceDual i) * inc₂ (B₂.traceDual j)) := by
    apply L.val.injective
    rw [map_sum]
    have h_inner (i) :
        L.val.toRingHom (∑ j, Algebra.trace ℚ L (z * (inc₁ (B₁ i) * inc₂ (B₂ j))) •
          (inc₁ (B₁.traceDual i) * inc₂ (B₂.traceDual j))) =
        ∑ j, (∑ σ : L →ₐ[ℚ] ℂ, σ z * (σ (inc₁ (B₁ i)) * σ (inc₂ (B₂ j)))) *
          ((B₁.traceDual i : ℂ) * (B₂.traceDual j : ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change L.val (Algebra.trace ℚ L (z * (inc₁ (B₁ i) * inc₂ (B₂ j))) •
          (inc₁ (B₁.traceDual i) * inc₂ (B₂.traceDual j))) = _
      rw [AlgHom.map_smul_of_tower, Algebra.smul_def, trace_eq_sum_embeddings ℂ]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ by rw [map_mul, map_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ h_inner i]
    have h_swap :
        ∑ i, ∑ j, (∑ σ : L →ₐ[ℚ] ℂ, σ z * (σ (inc₁ (B₁ i)) * σ (inc₂ (B₂ j)))) *
            ((B₁.traceDual i : ℂ) * (B₂.traceDual j : ℂ)) =
        ∑ σ : L →ₐ[ℚ] ℂ, σ z *
          ((∑ i, L₁.val (B₁.traceDual i) * (σ.comp inc₁) (B₁ i)) *
            (∑ j, L₂.val (B₂.traceDual j) * (σ.comp inc₂) (B₂ j))) := by
      have h1 (i) :
          ∑ j, (∑ σ : L →ₐ[ℚ] ℂ, σ z * (σ (inc₁ (B₁ i)) * σ (inc₂ (B₂ j)))) *
              ((B₁.traceDual i : ℂ) * (B₂.traceDual j : ℂ)) =
          ∑ σ : L →ₐ[ℚ] ℂ, σ z * (L₁.val (B₁.traceDual i) * (σ.comp inc₁) (B₁ i)) *
            (∑ j, L₂.val (B₂.traceDual j) * (σ.comp inc₂) (B₂ j)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change σ z * (σ (inc₁ (B₁ i)) * σ (inc₂ (B₂ j))) *
            ((B₁.traceDual i : ℂ) * (B₂.traceDual j : ℂ)) =
          σ z * ((B₁.traceDual i : ℂ) * σ (inc₁ (B₁ i))) *
            ((B₂.traceDual j : ℂ) * σ (inc₂ (B₂ j)))
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    rw [h_swap]
    have h_term (σ : L →ₐ[ℚ] ℂ) :
        σ z * ((∑ i, L₁.val (B₁.traceDual i) * (σ.comp inc₁) (B₁ i)) *
          (∑ j, L₂.val (B₂.traceDual j) * (σ.comp inc₂) (B₂ j))) =
        if σ = L.val then L.val z else 0 := by
      rw [sum_map_mul_traceDual_eq_ite B₁ (σ.comp inc₁) L₁.val,
        sum_map_mul_traceDual_eq_ite B₂ (σ.comp inc₂) L₂.val]
      by_cases hσ : σ = L.val
      · subst hσ
        have h1 : L₁.val = L.val.comp inc₁ := AlgHom.ext fun _ ↦ rfl
        have h2 : L₂.val = L.val.comp inc₂ := AlgHom.ext fun _ ↦ rfl
        simp [h1, h2]
      · rw [ite_eq_right hσ]
        by_cases h1 : L₁.val = σ.comp inc₁
        · by_cases h2 : L₂.val = σ.comp inc₂
          · exfalso
            apply hσ
            ext ⟨x, hx⟩
            have h_eq : {y : ℂ | ∃ hy : y ∈ L, σ ⟨y, hy⟩ = y} = (L : Set ℂ) := by
              let S : IntermediateField ℚ ℂ :=
                { carrier := {y : ℂ | ∃ hy : y ∈ L, σ ⟨y, hy⟩ = y}
                  mul_mem' := by
                    rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
                    refine ⟨L.mul_mem ha hb, ?_⟩
                    change σ (⟨_, ha⟩ * ⟨_, hb⟩) = _
                    rw [map_mul, ha', hb']
                  one_mem' := ⟨L.one_mem, map_one σ⟩
                  add_mem' := by
                    rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
                    refine ⟨L.add_mem ha hb, ?_⟩
                    change σ (⟨_, ha⟩ + ⟨_, hb⟩) = _
                    rw [map_add, ha', hb']
                  zero_mem' := ⟨L.zero_mem, map_zero σ⟩
                  algebraMap_mem' := fun r ↦ ⟨L.algebraMap_mem r, by
                    change σ (algebraMap ℚ L r) = algebraMap ℚ ℂ r
                    exact σ.commutes r⟩
                  inv_mem' := by
                    rintro _ ⟨ha, ha'⟩
                    refine ⟨L.inv_mem ha, ?_⟩
                    change σ (⟨_, ha⟩⁻¹) = _
                    rw [map_inv₀, ha'] }
              have hL_le : L ≤ S := sup_le
                (fun y hy ↦ ⟨(le_sup_left : L₁ ≤ L) hy, AlgHom.congr_fun h1.symm ⟨y, hy⟩⟩)
                (fun y hy ↦ ⟨(le_sup_right : L₂ ≤ L) hy, AlgHom.congr_fun h2.symm ⟨y, hy⟩⟩)
              exact Set.Subset.antisymm (fun _ ⟨hy, _⟩ ↦ hy) hL_le
            have hmem : x ∈ {y : ℂ | ∃ hy : y ∈ L, σ ⟨y, hy⟩ = y} := h_eq.symm ▸ hx
            exact hmem.2
          · simp [h1, h2]
        · simp [h1]
    simp_rw [h_term]
    simp
  -- Multiply by `c₁ * c₂`: every trace coefficient is in `ℤ` and every dual vector clears into `𝓞 L`.
  rw [Submodule.mem_one]
  suffices h_int : IsIntegral ℤ ((((c₁ * c₂ : ℕ) : L)) * z) from ⟨⟨_, h_int⟩, rfl⟩
  have h_mul : (((c₁ * c₂ : ℕ) : L)) * z =
      ∑ i, ∑ j, (Algebra.trace ℚ L (z * (inc₁ (B₁ i) * inc₂ (B₂ j)))) •
        (inc₁ ((c₁ : L₁) * B₁.traceDual i) * inc₂ ((c₂ : L₂) * B₂.traceDual j)) := by
    conv_lhs => rw [hz_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm]
    congr 1
    simp only [Nat.cast_mul, map_mul, map_natCast]
    ring
  rw [h_mul]
  refine IsIntegral.sum _ fun i _ ↦ IsIntegral.sum _ fun j _ ↦ ?_
  have htr_int : IsIntegral ℤ (Algebra.trace ℚ L (z * (inc₁ (B₁ i) * inc₂ (B₂ j)))) := by
    have hprod_int : IsIntegral ℤ (inc₁ (B₁ i) * inc₂ (B₂ j)) :=
      (hB₁_int i).map inc₁ |>.mul ((hB₂_int j).map inc₂)
    exact (Submodule.mem_traceDual_iff_isIntegral.1 hz) _
      (Submodule.mem_one.2 ⟨⟨_, hprod_int⟩, rfl⟩)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 htr_int
  have h_smul_eq : (Algebra.trace ℚ L (z * (inc₁ (B₁ i) * inc₂ (B₂ j)))) •
      (inc₁ ((c₁ : L₁) * B₁.traceDual i) * inc₂ ((c₂ : L₂) * B₂.traceDual j)) =
      m • (inc₁ ((c₁ : L₁) * B₁.traceDual i) * inc₂ ((c₂ : L₂) * B₂.traceDual j)) := by
    rw [← hm, algebraMap_smul]
  rw [h_smul_eq]
  exact IsIntegral.zsmul (((hdual₁ i).map inc₁).mul ((hdual₂ j).map inc₂)) m

/-- **Galois-closure different bound:** for any number field `F` and any `c : ℕ` with
`(c : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F)`, the integer `c ^ [F : ℚ]` lies in
`differentIdeal ℤ (𝓞 (galoisClosureC F))`. -/
lemma pow_mem_differentIdeal_galoisClosureC {F : Type} [Field F] [NumberField F]
    {c : ℕ} (hc : (c : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F)) :
    ((c ^ Module.finrank ℚ F : ℕ) : 𝓞 (galoisClosureC F)) ∈
      differentIdeal ℤ (𝓞 (galoisClosureC F)) := by
  have h_range (σ : F →+* ℂ) :
      let : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange :=
        (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finiteDimensional
      let : NumberField σ.toRatAlgHom.fieldRange := {}
      (c : 𝓞 σ.toRatAlgHom.fieldRange) ∈ differentIdeal ℤ (𝓞 σ.toRatAlgHom.fieldRange) := by
    let : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange :=
      (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finiteDimensional
    let : NumberField σ.toRatAlgHom.fieldRange := {}
    let e : F ≃ₐ[ℚ] σ.toRatAlgHom.fieldRange := AlgEquiv.ofInjectiveField σ.toRatAlgHom
    suffices h_coe : ((c : σ.toRatAlgHom.fieldRange)) ∈
        (IsLocalization.coeSubmodule σ.toRatAlgHom.fieldRange
          (differentIdeal ℤ (𝓞 σ.toRatAlgHom.fieldRange)) :
            Submodule (𝓞 σ.toRatAlgHom.fieldRange) σ.toRatAlgHom.fieldRange) by
      obtain ⟨x, hx_mem, hx_eq⟩ := h_coe
      have hx : x = (c : 𝓞 σ.toRatAlgHom.fieldRange) :=
        (IsFractionRing.injective (𝓞 σ.toRatAlgHom.fieldRange) σ.toRatAlgHom.fieldRange)
          (by simpa using hx_eq)
      rwa [← hx]
    rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem]
    intro z hz
    have h_pre_td : e.symm z ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) := by
      rw [Submodule.mem_traceDual_iff_isIntegral]
      intro y hy
      rw [Submodule.mem_one] at hy
      obtain ⟨y₀, rfl⟩ := hy
      have he_tr : Algebra.trace ℚ F (e.symm z * algebraMap (𝓞 F) F y₀) =
          Algebra.trace ℚ σ.toRatAlgHom.fieldRange (z * e (algebraMap (𝓞 F) F y₀)) := by
        rw [← Algebra.trace_eq_of_algEquiv e.symm, map_mul e.symm, e.symm_apply_apply]
      rw [Algebra.traceForm_apply, he_tr]
      exact (Submodule.mem_traceDual_iff_isIntegral.1 hz) _
        (Submodule.mem_one.2 ⟨⟨_, y₀.2.map e⟩, rfl⟩)
    have hc_mem : ((c : F)) ∈
        (IsLocalization.coeSubmodule F (differentIdeal ℤ (𝓞 F)) : Submodule (𝓞 F) F) :=
      ⟨(c : 𝓞 F), hc, by simp⟩
    rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at hc_mem
    have h1 := hc_mem (e.symm z) h_pre_td
    rw [Submodule.mem_one] at h1
    obtain ⟨w, hw⟩ := h1
    rw [Submodule.mem_one]
    refine ⟨⟨_, w.2.map e⟩, ?_⟩
    change e (algebraMap (𝓞 F) F w) = (c : σ.toRatAlgHom.fieldRange) * z
    rw [hw, map_mul, map_natCast, e.apply_symm_apply]
  have h_ind : ∀ (S : Finset (F →+* ℂ)) (B : IntermediateField ℚ ℂ) [NumberField B],
      B = (⨆ σ ∈ S, σ.toRatAlgHom.fieldRange : IntermediateField ℚ ℂ) →
      ((c ^ S.card : ℕ) : 𝓞 B) ∈ differentIdeal ℤ (𝓞 B) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro B _ hB
      have hB_bot : B = ⊥ := hB.trans (by simp)
      subst hB_bot
      simp only [Finset.card_empty, pow_zero, Nat.cast_one]
      suffices h_coe : (1 : (⊥ : IntermediateField ℚ ℂ)) ∈
          (IsLocalization.coeSubmodule (⊥ : IntermediateField ℚ ℂ)
            (differentIdeal ℤ (𝓞 (⊥ : IntermediateField ℚ ℂ))) :
              Submodule (𝓞 (⊥ : IntermediateField ℚ ℂ)) (⊥ : IntermediateField ℚ ℂ)) by
        obtain ⟨x, hx_mem, hx_eq⟩ := h_coe
        have hx : x = 1 :=
          (IsFractionRing.injective (𝓞 (⊥ : IntermediateField ℚ ℂ)) (⊥ : IntermediateField ℚ ℂ))
            (by simpa using hx_eq)
        rwa [← hx]
      rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem]
      intro z hz
      rw [one_mul, Submodule.mem_one]
      let e : (⊥ : IntermediateField ℚ ℂ) ≃ₐ[ℚ] ℚ := IntermediateField.botEquiv ℚ ℂ
      have htr : IsIntegral ℤ (e z) := by
        have h1 := (Submodule.mem_traceDual_iff_isIntegral.1 hz) 1 (Submodule.mem_one.2 ⟨1, by simp⟩)
        rw [Algebra.traceForm_apply, mul_one, ← Algebra.trace_eq_of_algEquiv e] at h1
        simpa [Algebra.trace_self] using h1
      have hz_eq : z = e.symm (e z) := (e.symm_apply_apply z).symm
      exact ⟨⟨z, hz_eq ▸ htr.map e.symm⟩, rfl⟩
    | @insert σ S hσ ih =>
      intro B _ hB
      have h_fdS : FiniteDimensional ℚ
          (⨆ τ ∈ S, τ.toRatAlgHom.fieldRange : IntermediateField ℚ ℂ) := by
        let sub : (⨆ τ ∈ S, τ.toRatAlgHom.fieldRange : IntermediateField ℚ ℂ) →ₐ[ℚ] B :=
          IntermediateField.inclusion (by
            rw [hB]
            exact iSup_le fun τ ↦ iSup_le fun hτ ↦
              le_iSup₂_of_le τ (Finset.mem_insert_of_mem hτ) le_rfl)
        exact FiniteDimensional.of_injective sub.toLinearMap sub.injective
      let : NumberField (⨆ τ ∈ S, τ.toRatAlgHom.fieldRange : IntermediateField ℚ ℂ) :=
        { to_finiteDimensional := h_fdS }
      let : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange :=
        (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finiteDimensional
      let : NumberField σ.toRatAlgHom.fieldRange := {}
      have hsup : B = σ.toRatAlgHom.fieldRange ⊔ (⨆ τ ∈ S, τ.toRatAlgHom.fieldRange) := by
        rw [hB]
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
      subst hsup
      rw [Finset.card_insert_of_notMem hσ, pow_succ']
      exact mul_mem_differentIdeal_sup σ.toRatAlgHom.fieldRange
        (⨆ τ ∈ S, τ.toRatAlgHom.fieldRange) (h_range σ) (ih _ rfl)
  have h_eq : galoisClosureC F =
      (⨆ σ ∈ (Finset.univ : Finset (F →+* ℂ)), σ.toRatAlgHom.fieldRange : IntermediateField ℚ ℂ) := by
    rw [galoisClosureC_eq_iSup_fieldRange]
    simp
  have h_card : (Finset.univ : Finset (F →+* ℂ)).card = Module.finrank ℚ F := by
    rw [Finset.card_univ]
    exact NumberField.Embeddings.card F ℂ
  rw [← h_card]
  exact h_ind Finset.univ (galoisClosureC F) h_eq

/-- **Monotonicity of `gainScalarConst` in a tower of number fields `K / L`:**
`gainScalarConst K ≤ gainScalarConst L` (since `|discr K| ^ [L : K] ∣ |discr L|`). -/
lemma gainScalarConst_le_of_algebra (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    gainScalarConst K ≤ gainScalarConst L := by
  have h_tower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have h_diff_pos : 0 < (differentIdeal (𝓞 K) (𝓞 L)).absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 differentIdeal_ne_bot)
  have h_le : (NumberField.discr K).natAbs ^ Module.finrank K L ≤ (NumberField.discr L).natAbs := by
    calc (NumberField.discr K).natAbs ^ Module.finrank K L
        = 1 * (NumberField.discr K).natAbs ^ Module.finrank K L := (one_mul _).symm
      _ ≤ (differentIdeal (𝓞 K) (𝓞 L)).absNorm * (NumberField.discr K).natAbs ^ Module.finrank K L :=
          Nat.mul_le_mul_right _ h_diff_pos
      _ = (NumberField.discr L).natAbs := h_tower.symm
  have h_le_real : |(NumberField.discr K : ℝ)| ^ Module.finrank K L ≤ |(NumberField.discr L : ℝ)| := by
    simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).2 h_le
  have hK_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.2 (NumberField.discr_ne_zero K)
  have hlog : (Module.finrank K L : ℝ) * Real.log |(NumberField.discr K : ℝ)| ≤
      Real.log |(NumberField.discr L : ℝ)| := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hK_pos _) h_le_real
  have h_fin : (Module.finrank ℚ L : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
  have hK_deg : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hLK_deg : (0 : ℝ) < Module.finrank K L := Nat.cast_pos.2 Module.finrank_pos
  rw [gainScalarConst, gainScalarConst, h_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Any positive integer `c` lying in `differentIdeal ℤ (𝓞 L)` bounds `gainScalarConst L ≤ log c / 2`. -/
lemma gainScalarConst_le_half_log_of_mem_differentIdeal {L : Type} [Field L] [NumberField L]
    {c : ℕ} (hc : c ≠ 0) (h_mem : (c : 𝓞 L) ∈ differentIdeal ℤ (𝓞 L)) :
    gainScalarConst L ≤ Real.log c / 2 := by
  have h_dvd : (NumberField.discr L).natAbs ∣ c ^ Module.finrank ℚ L := by
    rw [← NumberField.absNorm_differentIdeal L (𝓞 L), ← RingOfIntegers.rank,
      ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h_mem)
  have h_le : |(NumberField.discr L : ℝ)| ≤ (c : ℝ) ^ Module.finrank ℚ L := by
    have hnat : (NumberField.discr L).natAbs ≤ c ^ Module.finrank ℚ L :=
      Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hc) _) h_dvd
    simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).2 hnat
  have hL_pos : (0 : ℝ) < |(NumberField.discr L : ℝ)| := by
    exact_mod_cast abs_pos.2 (NumberField.discr_ne_zero L)
  have hlog : Real.log |(NumberField.discr L : ℝ)| ≤ (Module.finrank ℚ L : ℝ) * Real.log c := by
    rw [← Real.log_pow]
    exact Real.log_le_log hL_pos h_le
  have hdeg : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  rw [gainScalarConst, div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- **Explicit Minkowski box constant bound for `K_norm^+ = maximalRealSubfield (galoisClosureC F)`:**
for any number field `F` and any positive integer `c ∈ differentIdeal ℤ (𝓞 F)`,
`gainScalarConst (maximalRealSubfield (galoisClosureC F)) ≤ ([F : ℚ] / 2) * log c`. -/
lemma gainScalarConst_maximalRealSubfield_galoisClosureC_le {F : Type} [Field F] [NumberField F]
    {c : ℕ} (hc : c ≠ 0) (h_mem : (c : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F)) :
    gainScalarConst (NumberField.maximalRealSubfield (galoisClosureC F)) ≤
      (Module.finrank ℚ F : ℝ) / 2 * Real.log c := by
  calc gainScalarConst (NumberField.maximalRealSubfield (galoisClosureC F))
      ≤ gainScalarConst (galoisClosureC F) :=
        gainScalarConst_le_of_algebra _ (galoisClosureC F)
    _ ≤ Real.log ((c ^ Module.finrank ℚ F : ℕ) : ℝ) / 2 :=
        gainScalarConst_le_half_log_of_mem_differentIdeal (pow_ne_zero _ hc)
          (pow_mem_differentIdeal_galoisClosureC h_mem)
    _ = (Module.finrank ℚ F : ℝ) / 2 * Real.log c := by
        rw [Nat.cast_pow, Real.log_pow]
        ring

/-- The canonical real infinite place of `maximalRealSubfield (galoisClosureC F)` given by the
inclusion `maximalRealSubfield (galoisClosureC F) ↪ galoisClosureC F ↪ ℂ`. -/
def realPlaceGaloisClosureC (F : Type) [Field F] [NumberField F] :
    InfinitePlace (NumberField.maximalRealSubfield (galoisClosureC F)) :=
  InfinitePlace.mk ((galoisClosureC F).val.toRingHom.comp
    (NumberField.maximalRealSubfield (galoisClosureC F)).subtype)

lemma realPlaceGaloisClosureC_embedding (F : Type) [Field F] [NumberField F]
    (x : NumberField.maximalRealSubfield (galoisClosureC F)) :
    (realPlaceGaloisClosureC F).embedding x = ((x : galoisClosureC F) : ℂ) := by
  have hreal : ComplexEmbedding.IsReal
      ((galoisClosureC F).val.toRingHom.comp
        (NumberField.maximalRealSubfield (galoisClosureC F)).subtype) :=
    IsTotallyReal.complexEmbedding_isReal _
  have h_eq := InfinitePlace.embedding_mk_eq_of_isReal hreal
  exact RingHom.congr_fun h_eq x

/-- For any totally real field `k` inside a number field `F` (`[Algebra k F]`) and any complex
embedding `σ : F →+* ℂ`, the canonical `ℚ`-algebra embedding
`k →ₐ[ℚ] maximalRealSubfield (galoisClosureC F)` lifting `σ ∘ algebraMap k F`. -/
def toMaximalRealGaloisClosureC {k F : Type} [Field k] [NumberField k] [IsTotallyReal k]
    [Field F] [NumberField F] [Algebra k F] (σ : F →+* ℂ) :
    k →ₐ[ℚ] NumberField.maximalRealSubfield (galoisClosureC F) where
  toFun x := ⟨toGaloisClosureC F σ (algebraMap k F x), fun φ ↦
    RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal
      (φ.comp ((toGaloisClosureC F σ).toRingHom.comp (algebraMap k F))))) x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' r := Subtype.ext (by
    change toGaloisClosureC F σ (algebraMap k F (algebraMap ℚ k r)) =
      algebraMap ℚ (galoisClosureC F) r
    rw [← IsScalarTower.algebraMap_apply ℚ k F, AlgHom.commutes])

lemma realPlaceGaloisClosureC_embedding_toMaximalReal {k F : Type} [Field k] [NumberField k]
    [IsTotallyReal k] [Field F] [NumberField F] [Algebra k F] (σ : F →+* ℂ) (x : k) :
    (realPlaceGaloisClosureC F).embedding (toMaximalRealGaloisClosureC (k := k) σ x) =
      σ (algebraMap k F x) := by
  rw [realPlaceGaloisClosureC_embedding]
  rfl

/-- Pullback compatibility of `primeBelow` from `K_norm^+ = maximalRealSubfield (galoisClosureC F)`
down to a totally real subfield `k`: if `σ : F →+* ℂ` extends `ς₀.embedding`, then
`FinPlace.comap (toMaximalRealGaloisClosureC σ) (primeBelow (realPlaceGaloisClosureC F)) = primeBelow ς₀`. -/
lemma primeBelow_realPlaceGaloisClosureC_comap {k F : Type} [Field k] [NumberField k]
    [IsTotallyReal k] [Field F] [NumberField F] [Algebra k F]
    {ς₀ : InfinitePlace k} {σ : F →+* ℂ} (hσ : σ.comp (algebraMap k F) = ς₀.embedding)
    {l : ℕ} [Fact l.Prime] [PadicPlace l] :
    FinPlace.comap (toMaximalRealGaloisClosureC (k := k) σ).toRingHom
        (primeBelow (realPlaceGaloisClosureC F) (p := l)) =
      primeBelow ς₀ (p := l) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext a
  simp only [FinPlace.comap, primeBelow]
  change ‖ιₚ ((realPlaceGaloisClosureC F).embedding
    (toMaximalRealGaloisClosureC (k := k) σ (a : k)))‖ < 1 ↔ ‖ιₚ (ς₀.embedding (a : k))‖ < 1
  rw [realPlaceGaloisClosureC_embedding_toMaximalReal, ← RingHom.congr_fun hσ (a : k)]
  rfl

/-- Inclusion of Galois closures in `ℂ` induced by any `ℚ`-algebra homomorphism `K₁ →ₐ[ℚ] K₂`. -/
lemma galoisClosureC_le_of_algHom {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (f : K₁ →ₐ[ℚ] K₂) :
    galoisClosureC K₁ ≤ galoisClosureC K₂ := by
  rw [galoisClosureC_eq_iSup_fieldRange K₁]
  refine iSup_le fun σ _ ⟨x, hx⟩ ↦ ?_
  let : Algebra K₁ K₂ := f.toAlgebra
  let : Algebra K₁ ℂ := σ.toRatAlgHom.toAlgebra
  have : IsScalarTower ℚ K₁ K₂ := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower ℚ K₁ ℂ := .of_algebraMap_eq' σ.toRatAlgHom.comp_algebraMap.symm
  let ψ : K₂ →ₐ[K₁] ℂ := IsAlgClosed.lift
  rw [← hx, show σ.toRatAlgHom.toRingHom x = ψ (f x) from (ψ.commutes x).symm]
  exact mem_galoisClosureC K₂ ψ.toRingHom (f x)

/-- If a prime `p` does not divide `NumberField.discr F`, then `p` does not divide
`NumberField.discr (galoisClosureC F)` (unramifiedness passes to the Galois closure). -/
lemma not_dvd_discr_galoisClosureC_of_not_dvd_discr {F : Type} [Field F] [NumberField F]
    {p : ℕ} [hp : Fact p.Prime] (h_ndvd : ¬(p : ℤ) ∣ NumberField.discr F) :
    ¬(p : ℤ) ∣ NumberField.discr (galoisClosureC F) := by
  let c : ℕ := (NumberField.discr F).natAbs
  have hc_mem : (c : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F) := by
    rw [show c = (differentIdeal ℤ (𝓞 F)).absNorm from (NumberField.absNorm_differentIdeal F (𝓞 F)).symm]
    exact Ideal.absNorm_mem _
  have h_pow_mem : ((c ^ Module.finrank ℚ F : ℕ) : 𝓞 (galoisClosureC F)) ∈
      differentIdeal ℤ (𝓞 (galoisClosureC F)) :=
    pow_mem_differentIdeal_galoisClosureC hc_mem
  have h_dvd : (NumberField.discr (galoisClosureC F)).natAbs ∣
      (c ^ Module.finrank ℚ F) ^ Module.finrank ℚ (galoisClosureC F) := by
    have h_span :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h_pow_mem)
    rw [NumberField.absNorm_differentIdeal (galoisClosureC F) (𝓞 (galoisClosureC F)),
      Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h_span
    exact h_span
  intro h_p_dvd
  have h_p_nat : p ∣ (NumberField.discr (galoisClosureC F)).natAbs := Int.natCast_dvd.1 h_p_dvd
  have h_p_c : p ∣ c := hp.out.dvd_of_dvd_pow (hp.out.dvd_of_dvd_pow (h_p_nat.trans h_dvd))
  exact h_ndvd (Int.natCast_dvd.2 h_p_c)

/-- **Trivial inertia at unramified primes:** for any Galois number field `L`, prime `p ∤ discr L`,
embedding `e : L →ₐ[ℚ] PadicAlgCl p`, and `σ ∈ Gal(L/ℚ)`, if `‖e (σ x) - e x‖ < 1` for every
`x : 𝓞 L`, then `σ = 1`. (Two columns of the discriminant matrix become congruent modulo the prime
ideal below `e`, forcing `p ∣ discr L`.) -/
lemma algEquiv_eq_one_of_sub_lt_one_of_not_dvd_discr {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] {p : ℕ} [hp : Fact p.Prime] (h_ndvd : ¬(p : ℤ) ∣ NumberField.discr L)
    (e : L →ₐ[ℚ] PadicAlgCl p) {σ : Gal(L/ℚ)}
    (hσ : ∀ x : 𝓞 L, ‖e (σ (x : L)) - e (x : L)‖ < 1) : σ = 1 := by
  by_contra hne
  let w : FinPlace L := placeOfEmb e.toRingHom
  let τInt (τ : Gal(L/ℚ)) : 𝓞 L →+* 𝓞 L := RingOfIntegers.mapRingHom τ.toRingHom
  have h_sub_mem (x : 𝓞 L) : τInt σ x - x ∈ w.asIdeal := by
    rw [mem_placeOfEmb]
    simpa [τInt, map_sub] using hσ x
  let b := NumberField.RingOfIntegers.basis L
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 L)) = Fintype.card Gal(L/ℚ) := by
    rw [← Module.finrank_eq_card_basis b, RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let b' : Basis Gal(L/ℚ) ℤ (𝓞 L) := b.reindex (Fintype.equivOfCardEq hcard)
  let M : Matrix Gal(L/ℚ) Gal(L/ℚ) (𝓞 L) := Matrix.of fun i j ↦ τInt j (b' i)
  have hMMT : M * M.transpose = (Algebra.traceMatrix ℤ b').map (algebraMap ℤ (𝓞 L)) := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
      Algebra.traceMatrix, Algebra.traceForm_apply, M]
    rw [show ((∑ j : Gal(L/ℚ), τInt j (b' i) * τInt j (b' k) : 𝓞 L) : L) =
        ∑ j : Gal(L/ℚ), ((τInt j (b' i) * τInt j (b' k) : 𝓞 L) : L) from
      map_sum (algebraMap (𝓞 L) L) _ _]
    have h_sum : (∑ j : Gal(L/ℚ), ((τInt j (b' i) * τInt j (b' k) : 𝓞 L) : L)) =
        ∑ j : Gal(L/ℚ), j ((b' i * b' k : 𝓞 L) : L) :=
      Finset.sum_congr rfl fun j _ ↦ by
        change j (b' i : L) * j (b' k : L) = j ((b' i : L) * (b' k : L))
        exact (map_mul j _ _).symm
    change (∑ j : Gal(L/ℚ), ((τInt j (b' i) * τInt j (b' k) : 𝓞 L) : L)) =
      ((Algebra.trace ℤ (𝓞 L) (b' i * b' k) : ℤ) : L)
    rw [h_sum, ← trace_eq_sum_automorphisms (K := ℚ) (L := L),
      ← Algebra.coe_trace_int (b' i * b' k)]
    simp
  have h_det_sq : M.det ^ 2 = (NumberField.discr L : 𝓞 L) := by
    have h1 : (M * M.transpose).det = M.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← h1, hMMT]
    change ((algebraMap ℤ (𝓞 L)).mapMatrix (Algebra.traceMatrix ℤ b')).det = _
    rw [← RingHom.map_det, ← Algebra.discr_def]
    have hb' : Algebra.discr ℤ b' = NumberField.discr L := by
      simp [b', Algebra.discr_reindex, b, NumberField.discr]
    rw [hb']
    simp
  let q : 𝓞 L →+* 𝓞 L ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  have h_col_eq : ∀ i : Gal(L/ℚ), (M.map q) i σ = (M.map q) i 1 := fun i ↦ by
    change q (τInt σ (b' i)) = q (τInt 1 (b' i))
    have h1 : τInt 1 (b' i) = b' i := Subtype.ext rfl
    rw [h1, Ideal.Quotient.eq]
    exact h_sub_mem (b' i)
  have h_qdet : q M.det = 0 := by
    rw [RingHom.map_det]
    exact Matrix.det_zero_of_column_eq hne h_col_eq
  have h_det_mem : M.det ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 h_qdet
  have h_discr_mem : (NumberField.discr L : 𝓞 L) ∈ w.asIdeal := by
    rw [← h_det_sq, sq]
    exact Ideal.mul_mem_left _ _ h_det_mem
  have h_norm_lt : ‖(NumberField.discr L : PadicAlgCl p)‖ < 1 := by
    have h1 := (mem_placeOfEmb (σ := e.toRingHom) (NumberField.discr L : 𝓞 L)).1 h_discr_mem
    simpa [map_intCast] using h1
  have h_cop : p.Coprime (NumberField.discr L).natAbs :=
    hp.out.coprime_iff_not_dvd.2 fun hd ↦ h_ndvd (Int.natCast_dvd.2 hd)
  have h_norm_one : ‖(NumberField.discr L : PadicAlgCl p)‖ = 1 := by
    rcases Int.natAbs_eq (NumberField.discr L) with h | h
    · rw [h, Int.cast_natCast]; exact h_cop.norm_natCast_eq_one (PadicAlgCl p)
    · rw [h, Int.cast_neg, norm_neg, Int.cast_natCast]; exact h_cop.norm_natCast_eq_one (PadicAlgCl p)
  linarith

/-- **Unconditional Frobenius congruence invariance on `K_norm^+ = maximalRealSubfield (galoisClosureC F)`:**
for ANY CM field `F`, ANY prime `p` (ramified or unramified!), and ANY two embeddings
`e₁, e₂ : galoisClosureC F →ₐ[ℚ] PadicAlgCl p` whose restrictions to `K_norm^+` induce the same
finite place of `K_norm^+`, the Frobenii `frobAtEmb e₁` and `frobAtEmb e₂` agree modulo the prime
ideal below `e₁` on all of `𝓞 (galoisClosureC F)`. -/
lemma frobAtEmb_sub_lt_one_of_placeOfEmb_maxReal_eq {F : Type} [Field F] [NumberField F]
    [IsCMField F] {p : ℕ} [Fact p.Prime]
    (e₁ e₂ : galoisClosureC F →ₐ[ℚ] PadicAlgCl p)
    (h_eq : placeOfEmb (e₁.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC F)) (galoisClosureC F))).toRingHom =
      placeOfEmb (e₂.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC F)) (galoisClosureC F))).toRingHom)
    (x : 𝓞 (galoisClosureC F)) :
    ‖e₁ (frobAtEmb e₁ (x : galoisClosureC F)) - e₁ (frobAtEmb e₂ (x : galoisClosureC F))‖ < 1 := by
  let L := galoisClosureC F
  let Kplus := NumberField.maximalRealSubfield L
  let incl : Kplus →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ Kplus L
  let w₁ : FinPlace L := placeOfEmb e₁.toRingHom
  let w₂ : FinPlace L := placeOfEmb e₂.toRingHom
  have h_mul_star_mem (y : 𝓞 L) (hy : y ∈ w₂.asIdeal) : y * star y ∈ w₁.asIdeal := by
    have h_real : ((y * star y : 𝓞 L) : L) ∈ Kplus := by
      rw [New.mem_maximalRealSubfield_iff_star_eq]
      simp [mul_comm]
    let z : 𝓞 Kplus := ⟨⟨((y * star y : 𝓞 L) : L), h_real⟩, by
      have h_int : IsIntegral ℤ (incl.toRingHom.toIntAlgHom ⟨((y * star y : 𝓞 L) : L), h_real⟩) :=
        (y * star y).2
      exact (isIntegral_algHom_iff incl.toRingHom.toIntAlgHom Subtype.val_injective).1 h_int⟩
    have hz_w2 : z ∈ (placeOfEmb (e₂.comp incl).toRingHom).asIdeal := by
      rw [mem_placeOfEmb]
      exact (mem_placeOfEmb (σ := e₂.toRingHom) (y * star y)).1 (Ideal.mul_mem_right _ _ hy)
    have hz_w1 : z ∈ (placeOfEmb (e₁.comp incl).toRingHom).asIdeal := h_eq ▸ hz_w2
    rw [mem_placeOfEmb]
    exact (mem_placeOfEmb (σ := (e₁.comp incl).toRingHom) z).1 hz_w1
  have h_dich : (∀ y : 𝓞 L, y ∈ w₂.asIdeal → y ∈ w₁.asIdeal) ∨
      (∀ y : 𝓞 L, y ∈ w₂.asIdeal → star y ∈ w₁.asIdeal) := by
    by_contra h_neither
    push Not at h_neither
    obtain ⟨⟨a, ha2, ha1⟩, ⟨b, hb2, hsb1⟩⟩ := h_neither
    have hsa1 : star a ∈ w₁.asIdeal :=
      (w₁.isPrime.mem_or_mem (h_mul_star_mem a ha2)).resolve_left ha1
    have hb1 : b ∈ w₁.asIdeal :=
      (w₁.isPrime.mem_or_mem (h_mul_star_mem b hb2)).resolve_right hsb1
    have hab2 : a + b ∈ w₂.asIdeal := Ideal.add_mem _ ha2 hb2
    rcases w₁.isPrime.mem_or_mem (h_mul_star_mem (a + b) hab2) with hab1 | hsab1
    · exact ha1 (by simpa using Ideal.sub_mem _ hab1 hb1)
    · rw [star_add] at hsab1
      exact hsb1 (by simpa using Ideal.sub_mem _ hsab1 hsa1)
  have h_comm (g : Gal(L/ℚ)) (y : L) : star (g y) = g (star y) := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    apply φ.injective
    rw [map_star_complex φ]
    exact (map_star_complex (φ.comp g.toRingHom) y).symm
  let g₁ := frobAtEmb e₁
  let g₂ := frobAtEmb e₂
  let d₁ : 𝓞 L := RingOfIntegers.mapRingHom g₁.toRingHom x - x ^ p
  let d₂ : 𝓞 L := RingOfIntegers.mapRingHom g₂.toRingHom x - x ^ p
  have hd₁ : d₁ ∈ w₁.asIdeal := by
    rw [mem_placeOfEmb]
    simpa [d₁, map_sub, map_pow] using frobAtEmb_spec e₁ x
  have hd₂ : d₂ ∈ w₁.asIdeal := by
    rcases h_dich with h_le | h_star
    · apply h_le
      rw [mem_placeOfEmb]
      simpa [d₂, map_sub, map_pow] using frobAtEmb_spec e₂ x
    · let d₂s : 𝓞 L := RingOfIntegers.mapRingHom g₂.toRingHom (star x) - (star x) ^ p
      have hd₂s_w2 : d₂s ∈ w₂.asIdeal := by
        rw [mem_placeOfEmb]
        simpa [d₂s, map_sub, map_pow] using frobAtEmb_spec e₂ (star x)
      have h_eq_star : star d₂s = d₂ := by
        apply Subtype.ext
        change star (g₂ (star (x : L)) - (star (x : L)) ^ p) = g₂ (x : L) - (x : L) ^ p
        rw [star_sub, star_pow, h_comm g₂ (star (x : L)), star_star]
      rw [← h_eq_star]
      exact h_star d₂s hd₂s_w2
  have h_diff : d₁ - d₂ ∈ w₁.asIdeal := Ideal.sub_mem _ hd₁ hd₂
  have h_lt := (mem_placeOfEmb (σ := e₁.toRingHom) (d₁ - d₂)).1 h_diff
  simpa [d₁, d₂, map_sub, map_pow, sub_sub_sub_cancel_right] using h_lt

/-- **Frobenius invariance on `K_norm^+` at unramified primes:** for any CM field `F` and prime
`p ∤ discr F`, `frobAtEmb e ∈ Gal(galoisClosureC F / ℚ)` depends ONLY on the finite place of
`K_norm^+ = maximalRealSubfield (galoisClosureC F)` induced by `e`. -/
lemma frobAtEmb_eq_of_placeOfEmb_maxReal_eq {F : Type} [Field F] [NumberField F] [IsCMField F]
    {p : ℕ} [Fact p.Prime] (h_ndvd : ¬(p : ℤ) ∣ NumberField.discr F)
    (e₁ e₂ : galoisClosureC F →ₐ[ℚ] PadicAlgCl p)
    (h_eq : placeOfEmb (e₁.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC F)) (galoisClosureC F))).toRingHom =
      placeOfEmb (e₂.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC F)) (galoisClosureC F))).toRingHom) :
    frobAtEmb e₁ = frobAtEmb e₂ := by
  have h_ndvd_L : ¬(p : ℤ) ∣ NumberField.discr (galoisClosureC F) :=
    not_dvd_discr_galoisClosureC_of_not_dvd_discr h_ndvd
  have h_one : frobAtEmb e₁ * (frobAtEmb e₂)⁻¹ = 1 := by
    refine algEquiv_eq_one_of_sub_lt_one_of_not_dvd_discr h_ndvd_L e₁ fun x ↦ ?_
    let y : 𝓞 (galoisClosureC F) :=
      RingOfIntegers.mapRingHom (frobAtEmb e₂)⁻¹.toRingHom x
    have h := frobAtEmb_sub_lt_one_of_placeOfEmb_maxReal_eq e₁ e₂ h_eq y
    simpa [y, AlgEquiv.mul_apply] using h
  exact eq_of_mul_inv_eq_one h_one

/-- `[PadicPlace p]` specialization of `frobAtEmb_eq_of_placeOfEmb_maxReal_eq`: for any CM field
`F` and prime `p ∤ discr F`, `frobAtGal (galoisClosureC F)` depends ONLY on
`primeBelow (realPlaceGaloisClosureC F)`. -/
lemma frobAtGal_eq_of_primeBelow_realPlace_eq {F : Type} [Field F] [NumberField F] [IsCMField F]
    {p : ℕ} [Fact p.Prime] (h_ndvd : ¬(p : ℤ) ∣ NumberField.discr F)
    (ι₁ ι₂ : PadicPlace p)
    (h_eq : @primeBelow (NumberField.maximalRealSubfield (galoisClosureC F)) _ _
        (realPlaceGaloisClosureC F) p _ ι₁ =
      @primeBelow (NumberField.maximalRealSubfield (galoisClosureC F)) _ _
        (realPlaceGaloisClosureC F) p _ ι₂) :
    @frobAtGal (galoisClosureC F) _ _ p _ ι₁ = @frobAtGal (galoisClosureC F) _ _ p _ ι₂ := by
  refine frobAtEmb_eq_of_placeOfEmb_maxReal_eq h_ndvd _ _ ?_
  have h_pb (ι : PadicPlace p) :
      placeOfEmb ((@padicEmbOfPlace (galoisClosureC F) _ p _ ι).comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC F)) (galoisClosureC F))).toRingHom =
      @primeBelow (NumberField.maximalRealSubfield (galoisClosureC F)) _ _
        (realPlaceGaloisClosureC F) p _ ι := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    rw [mem_placeOfEmb]
    change ‖(@padicEmbOfPlace (galoisClosureC F) _ p _ ι)
      ((a : NumberField.maximalRealSubfield (galoisClosureC F)) : galoisClosureC F)‖ < 1 ↔
      ‖ι.ιₚ ((realPlaceGaloisClosureC F).embedding a)‖ < 1
    rw [← norm_algebraMap' ℂ_[p], algebraMap_padicEmbOfPlace, realPlaceGaloisClosureC_embedding]
  rw [h_pb ι₁, h_pb ι₂, h_eq]

/-- **Odd-prime Frobenius-power invariance on square-root generators (covers ramified `p = P.d` at
all unramified places `q_τ ≠ (δ)`):** for any number field `k` inside a CM field `F`
(`[Algebra k F]`), odd prime `p ≠ 2` with `¬(p : ℤ) ∣ discr k`, embeddings
`e₁, e₂ : galoisClosureC F →ₐ[ℚ] PadicAlgCl p` inducing the same finite place of
`K_norm^+ = maximalRealSubfield (galoisClosureC F)`, and any `x : 𝓞 (galoisClosureC F)` with
`(x : ℂ) ^ 2 ∈ galoisClosureC k` and `‖e₁ x‖ = 1`, we have
`(frobAtEmb e₁ ^ m) x = (frobAtEmb e₂ ^ m) x` for every `m : ℕ`. -/
lemma frobAtEmb_pow_eq_of_sq_mem_of_placeOfEmb_maxReal_eq {k F : Type} [Field k] [NumberField k]
    [Field F] [NumberField F] [IsCMField F] [Algebra k F]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h_ndvd_k : ¬(p : ℤ) ∣ NumberField.discr k)
    (e₁ e₂ : galoisClosureC F →ₐ[ℚ] PadicAlgCl p)
    (h_eq : placeOfEmb (e₁.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC F)) (galoisClosureC F))).toRingHom =
      placeOfEmb (e₂.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC F)) (galoisClosureC F))).toRingHom)
    {x : 𝓞 (galoisClosureC F)} (hx_sq : ((x : galoisClosureC F) : ℂ) ^ 2 ∈ galoisClosureC k)
    (hx_norm : ‖e₁ (x : galoisClosureC F)‖ = 1) (m : ℕ) :
    (frobAtEmb e₁ ^ m) (x : galoisClosureC F) = (frobAtEmb e₂ ^ m) (x : galoisClosureC F) := by
  let K₀ := galoisClosureC k
  let L := galoisClosureC F
  have h_le : K₀ ≤ L := galoisClosureC_le_of_algHom (IsScalarTower.toAlgHom ℚ k F)
  let incl : K₀ →ₐ[ℚ] L := IntermediateField.inclusion h_le
  -- Every `g ∈ Gal(L/ℚ)` restricts to `Gal(K₀/ℚ)` since `K₀` is normal over `ℚ`.
  have h_stab (g : Gal(L/ℚ)) (y : K₀) : (g (incl y) : ℂ) ∈ K₀ := by
    let P : Polynomial ℚ := minpoly ℚ y
    have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
    have hsplits : (P.map (algebraMap ℚ K₀)).Splits := Normal.splits (F := ℚ) (K := K₀) inferInstance y
    have h_eval : ((P.map (algebraMap ℚ K₀)).map K₀.val.toRingHom).eval (g (incl y) : ℂ) = 0 := by
      rw [Polynomial.map_map, show K₀.val.toRingHom.comp (algebraMap ℚ K₀) = algebraMap ℚ ℂ
        from RingHom.ext fun q ↦ by simp, Polynomial.eval_map, ← Polynomial.aeval_def]
      have h0 : Polynomial.aeval (incl y) P = 0 := by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      have h1 : (L.val.comp g.toAlgHom) (Polynomial.aeval (incl y) P) = 0 := by rw [h0, map_zero]
      simpa [Polynomial.aeval_algHom_apply] using h1
    obtain ⟨z, hz⟩ := exists_map_eq_of_splits K₀.val.toRingHom (hP_monic.map _) hsplits h_eval
    exact hz ▸ z.2
  let resGal (g : Gal(L/ℚ)) : Gal(K₀/ℚ) :=
    let f : K₀ →ₐ[ℚ] K₀ :=
      { toFun := fun y ↦ ⟨(g (incl y) : ℂ), h_stab g y⟩
        map_one' := Subtype.ext (by simp [incl])
        map_mul' := fun a b ↦ Subtype.ext (by simp [incl])
        map_zero' := Subtype.ext (by simp [incl])
        map_add' := fun a b ↦ Subtype.ext (by simp [incl])
        commutes' := fun r ↦ Subtype.ext (by
          change (g (incl (algebraMap ℚ K₀ r)) : ℂ) = algebraMap ℚ ℂ r
          rw [AlgHom.commutes, AlgEquiv.commutes]; rfl) }
    AlgEquiv.ofBijective f ⟨f.injective, LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective⟩
  have h_resGal_eq (g : Gal(L/ℚ)) (y : K₀) : incl (resGal g y) = g (incl y) := Subtype.ext rfl
  -- `frobAtEmb e₁` and `frobAtEmb e₂` agree identically on `K₀` because `p ∤ discr K₀`.
  have h_agree_K₀ : resGal (frobAtEmb e₁) = resGal (frobAtEmb e₂) := by
    have h_ndvd_K₀ : ¬(p : ℤ) ∣ NumberField.discr K₀ :=
      not_dvd_discr_galoisClosureC_of_not_dvd_discr h_ndvd_k
    have h_one : resGal (frobAtEmb e₁) * (resGal (frobAtEmb e₂))⁻¹ = 1 := by
      refine algEquiv_eq_one_of_sub_lt_one_of_not_dvd_discr h_ndvd_K₀ (e₁.comp incl) fun y ↦ ?_
      let y' : 𝓞 K₀ := RingOfIntegers.mapRingHom (resGal (frobAtEmb e₂))⁻¹.toRingHom y
      let yL : 𝓞 L := RingOfIntegers.mapRingHom incl.toRingHom y'
      have h := frobAtEmb_sub_lt_one_of_placeOfEmb_maxReal_eq e₁ e₂ h_eq yL
      have h1 : (frobAtEmb e₁) (yL : L) = incl (resGal (frobAtEmb e₁) (y' : K₀)) :=
        (h_resGal_eq (frobAtEmb e₁) (y' : K₀)).symm
      have h2 : (frobAtEmb e₂) (yL : L) = incl (y : K₀) := by
        rw [show (yL : L) = incl (y' : K₀) from rfl, ← h_resGal_eq (frobAtEmb e₂) (y' : K₀)]
        congr 1
        exact AlgEquiv.apply_symm_apply (resGal (frobAtEmb e₂)) (y : K₀)
      rw [h1, h2] at h
      simpa [y', AlgEquiv.mul_apply] using h
    exact eq_of_mul_inv_eq_one h_one
  have h_agree_K₀_apply (y : K₀) : frobAtEmb e₁ (incl y) = frobAtEmb e₂ (incl y) := by
    rw [← h_resGal_eq, ← h_resGal_eq, h_agree_K₀]
  -- Induct on `m`, tracking `(g₁^m x) = (g₂^m x)`, `(g₁^m x)^2 ∈ K₀`, and `‖e₁ (g₁^m x)‖ = 1`.
  suffices h_all : ∀ n : ℕ,
      (frobAtEmb e₁ ^ n) (x : L) = (frobAtEmb e₂ ^ n) (x : L) ∧
      (((frobAtEmb e₁ ^ n) (x : L) : ℂ) ^ 2 ∈ K₀) ∧
      ‖e₁ ((frobAtEmb e₁ ^ n) (x : L))‖ = 1 from (h_all m).1
  intro n
  induction n with
  | zero => exact ⟨rfl, hx_sq, hx_norm⟩
  | succ n ih =>
    obtain ⟨h_eq_n, h_sq_n, h_norm_n⟩ := ih
    let yInt : 𝓞 L := RingOfIntegers.mapRingHom (frobAtEmb e₁ ^ n).toRingHom x
    have hy_coe : (yInt : L) = (frobAtEmb e₁ ^ n) (x : L) := rfl
    have h_next_sq : (frobAtEmb e₁ (yInt : L)) ^ 2 = (frobAtEmb e₂ (yInt : L)) ^ 2 := by
      have hy_sq : (yInt : L) ^ 2 = incl ⟨((yInt : L) : ℂ) ^ 2, h_sq_n⟩ := Subtype.ext rfl
      rw [← map_pow (frobAtEmb e₁), ← map_pow (frobAtEmb e₂), hy_sq]
      exact h_agree_K₀_apply ⟨((yInt : L) : ℂ) ^ 2, h_sq_n⟩
    have h_norm_next : ‖e₁ (frobAtEmb e₁ (yInt : L))‖ = 1 := by
      have h_spec := frobAtEmb_spec e₁ yInt
      have h_pow_one : ‖e₁ (yInt : L) ^ p‖ = 1 := by rw [norm_pow, hy_coe, h_norm_n, one_pow]
      have h_lt : ‖e₁ (frobAtEmb e₁ (yInt : L)) - e₁ (yInt : L) ^ p‖ < ‖e₁ (yInt : L) ^ p‖ :=
        h_pow_one ▸ h_spec
      have h_add := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h_lt)
      rw [sub_add_cancel, max_eq_right h_lt.le, h_pow_one] at h_add
      exact h_add
    have h_step : frobAtEmb e₁ (yInt : L) = frobAtEmb e₂ (yInt : L) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_next_sq with h_pos | h_neg
      · exact h_pos
      · exfalso
        have h_lt := frobAtEmb_sub_lt_one_of_placeOfEmb_maxReal_eq e₁ e₂ h_eq yInt
        have h_sub_eq : e₁ (frobAtEmb e₁ (yInt : L)) - e₁ (frobAtEmb e₂ (yInt : L)) =
            2 * e₁ (frobAtEmb e₁ (yInt : L)) := by
          have h2 : frobAtEmb e₂ (yInt : L) = -frobAtEmb e₁ (yInt : L) := by
            rw [h_neg, neg_neg]
          rw [h2, map_neg]
          ring
        rw [h_sub_eq, norm_mul, h_norm_next, mul_one] at h_lt
        have h2_cop : p.Coprime 2 :=
          hp.out.coprime_iff_not_dvd.2 fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)
        have h2_one : ‖(2 : PadicAlgCl p)‖ = 1 := by
          simpa using h2_cop.norm_natCast_eq_one (PadicAlgCl p)
        linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ' (frobAtEmb e₁) n, pow_succ' (frobAtEmb e₂) n,
        AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← h_eq_n]
      exact h_step
    · rw [pow_succ' (frobAtEmb e₁) n, AlgEquiv.mul_apply]
      have hy_sq : (yInt : L) ^ 2 = incl ⟨((yInt : L) : ℂ) ^ 2, h_sq_n⟩ := Subtype.ext rfl
      have h_sq_eq : (frobAtEmb e₁ (yInt : L)) ^ 2 = frobAtEmb e₁ (incl ⟨((yInt : L) : ℂ) ^ 2, h_sq_n⟩) := by
        rw [← map_pow (frobAtEmb e₁), hy_sq]
      change (((frobAtEmb e₁ (yInt : L)) ^ 2 : L) : ℂ) ∈ K₀
      rw [h_sq_eq]
      exact h_stab (frobAtEmb e₁) ⟨((yInt : L) : ℂ) ^ 2, h_sq_n⟩
    · rw [pow_succ' (frobAtEmb e₁) n, AlgEquiv.mul_apply]
      exact h_norm_next

/-- **Galois-average identity for `avgOverPrimesAbove`:** for any number field `K`, any Galois
number field `L` with `incl : K →ₐ[ℚ] L`, any prime `p`, any embedding `e₀ : L →ₐ[ℚ] PadicAlgCl p`,
and any `f : FinPlace K → ℝ`,
`avgOverPrimesAbove K p f = |Gal(L/ℚ)|⁻¹ * ∑ σ : Gal(L/ℚ), f (placeOfEmb ((e₀ ∘ σ) ∘ incl))`. -/
lemma avgOverPrimesAbove_eq_div_card_gal {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ L] (incl : K →ₐ[ℚ] L) {p : ℕ} [Fact p.Prime]
    (e₀ : L →ₐ[ℚ] PadicAlgCl p) (f : FinPlace K → ℝ) :
    avgOverPrimesAbove K p f =
      (∑ σ : Gal(L/ℚ), f (placeOfEmb ((e₀.comp σ.toAlgHom).comp incl).toRingHom)) /
        Fintype.card Gal(L/ℚ) := by
  let G : Gal(L/ℚ) → (L →ₐ[ℚ] PadicAlgCl p) := fun σ ↦ e₀.comp σ.toAlgHom
  have hG_inj : Function.Injective G := fun σ₁ σ₂ h ↦ by
    ext x
    exact e₀.injective (AlgHom.congr_fun h x)
  have h_card : Fintype.card Gal(L/ℚ) = Fintype.card (L →ₐ[ℚ] PadicAlgCl p) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, AlgHom.card ℚ L (PadicAlgCl p)]
  let eqv : Gal(L/ℚ) ≃ (L →ₐ[ℚ] PadicAlgCl p) :=
    Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG_inj, h_card⟩)
  have h_sum_eq :
      ∑ σ : Gal(L/ℚ), f (placeOfEmb ((e₀.comp σ.toAlgHom).comp incl).toRingHom) =
        ∑ φ : L →ₐ[ℚ] PadicAlgCl p, f (FinPlace.comap incl.toRingHom (placeOfEmb φ.toRingHom)) := by
    refine Fintype.sum_equiv eqv _ _ fun σ ↦ ?_
    congr 1
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    simp [FinPlace.mem_comap, mem_placeOfEmb, eqv, G]
  have h_avg := sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove L (l := p)
    (fun w ↦ f (FinPlace.comap incl.toRingHom w))
  rw [h_sum_eq, h_avg, avgOverPrimesAbove_comap incl.toRingHom p f,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hpos : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  field_simp [hpos]

/-- **Conjugation-average identity for Frobenius-indexed functions:** whenever `f : FinPlace K → ℝ`
matches `g (frobAtEmb e)` at every embedding `e : L →ₐ[ℚ] PadicAlgCl p`,
`avgOverPrimesAbove K p f = |Gal(L/ℚ)|⁻¹ * ∑ σ : Gal(L/ℚ), g (σ⁻¹ * frobAtEmb e₀ * σ)`. -/
lemma avgOverPrimesAbove_eq_div_card_gal_of_frob {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ L] (incl : K →ₐ[ℚ] L) {p : ℕ} [Fact p.Prime]
    (e₀ : L →ₐ[ℚ] PadicAlgCl p) (f : FinPlace K → ℝ) (g : Gal(L/ℚ) → ℝ)
    (h_fg : ∀ e : L →ₐ[ℚ] PadicAlgCl p, f (placeOfEmb (e.comp incl).toRingHom) = g (frobAtEmb e)) :
    avgOverPrimesAbove K p f =
      (∑ σ : Gal(L/ℚ), g (σ⁻¹ * frobAtEmb e₀ * σ)) / Fintype.card Gal(L/ℚ) := by
  rw [avgOverPrimesAbove_eq_div_card_gal incl e₀ f]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [h_fg (e₀.comp σ.toAlgHom), frobAtEmb_comp_algEquiv]

/-- **Subgroup-coset conjugation averaging:** for any finite group `G`, subgroup `H ≤ G`, `φ₀ : G`,
and `g : G → ℝ`, averaging `g (σ⁻¹ * φ₀ * σ)` over `G` equals averaging the `H`-conjugation mean
`|H|⁻¹ ∑ τ : H, g (τ⁻¹ * (σ⁻¹ * φ₀ * σ) * τ)` over `σ : G`. -/
lemma avg_conj_eq_avg_subgroup_conj {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (φ₀ : G) (g : G → ℝ) :
    (∑ σ : G, g (σ⁻¹ * φ₀ * σ)) / Fintype.card G =
      (∑ σ : G, (∑ τ : H, g ((τ : G)⁻¹ * (σ⁻¹ * φ₀ * σ) * (τ : G))) / Fintype.card H) /
        Fintype.card G := by
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  rw [← Finset.sum_div, Finset.sum_comm]
  have h_inner (τ : H) :
      ∑ σ : G, g ((τ : G)⁻¹ * (σ⁻¹ * φ₀ * σ) * (τ : G)) = ∑ σ : G, g (σ⁻¹ * φ₀ * σ) := by
    refine Fintype.sum_equiv (Equiv.mulRight (τ : G)) _ _ fun σ ↦ ?_
    simp [mul_assoc]
  simp_rw [h_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hH_ne]

end UnramifiedAndGaloisPullback

end PlacesAndAveraging

section TotallyRealFrames

/-- Rational Schur-complement diagonalisation of a symmetric positive-definite matrix over `ℚ`:
`G = ∑ l, d l • (u l ⊗ u l)` with `d l > 0` in `ℚ`. -/
lemma exists_rat_posDef_sum_rankOne : ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ},
    G.IsSymm → (∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (G.mulVec v)) →
    ∃ (d : Fin n → ℚ) (u : Fin n → Fin n → ℚ),
      (∀ l : Fin n, 0 < d l) ∧ ∀ i j : Fin n, G i j = ∑ l : Fin n, d l * u l i * u l j
  | 0, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun l ↦ Fin.elim0 l, fun i ↦ Fin.elim0 i⟩
  | n + 1, G, hsymm, hpos => by
    have hg0 : 0 < G 0 0 := by
      have h := hpos (Pi.single 0 1) (by simp)
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    let u₀ : Fin (n + 1) → ℚ := fun i ↦ G i 0 / G 0 0
    let S : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j ↦ G i.succ j.succ - G i.succ 0 * G j.succ 0 / G 0 0
    have hS_symm : S.IsSymm := by
      ext i j
      have hij : G j.succ i.succ = G i.succ j.succ := congrFun (congrFun hsymm i.succ) j.succ
      simp [S, hij, mul_comm]
    have hS_pos : ∀ w : Fin n → ℚ, w ≠ 0 → 0 < dotProduct w (S.mulVec w) := by
      intro w hw
      let t : ℚ := -(∑ i : Fin n, G i.succ 0 * w i) / G 0 0
      let v : Fin (n + 1) → ℚ := Fin.cons t w
      have hv : v ≠ 0 := fun hv0 ↦ hw (funext fun i ↦ by
        simpa [v] using congrFun hv0 i.succ)
      have hv_pos : 0 < dotProduct v (G.mulVec v) := hpos v hv
      have h_eq : dotProduct w (S.mulVec w) = dotProduct v (G.mulVec v) := by
        have hG0 (j : Fin n) : G 0 j.succ = G j.succ 0 :=
          congrFun (congrFun hsymm j.succ) 0
        have h_lhs : dotProduct w (S.mulVec w) =
            (∑ i : Fin n, ∑ j : Fin n, w i * (G i.succ j.succ * w j)) -
              (∑ i : Fin n, G i.succ 0 * w i) * (∑ j : Fin n, G j.succ 0 * w j) / G 0 0 := by
          simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply]
          have h1 : ∀ i : Fin n,
              w i * ∑ j : Fin n, (G i.succ j.succ - G i.succ 0 * G j.succ 0 / G 0 0) * w j =
                (∑ j : Fin n, w i * (G i.succ j.succ * w j)) -
                  (G i.succ 0 * w i) * (∑ j : Fin n, G j.succ 0 * w j) / G 0 0 := by
            intro i
            rw [mul_sum, mul_sum, sum_div, ← sum_sub_distrib]
            refine sum_congr rfl fun j _ ↦ ?_
            ring
          simp_rw [h1, sum_sub_distrib, ← sum_div, ← sum_mul]
        have h_rhs : dotProduct v (G.mulVec v) =
            t * (G 0 0 * t + ∑ j : Fin n, G j.succ 0 * w j) +
              t * (∑ i : Fin n, G i.succ 0 * w i) +
              ∑ i : Fin n, ∑ j : Fin n, w i * (G i.succ j.succ * w j) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
            hG0]
          have h2 : ∑ i : Fin n, w i * (G i.succ 0 * t + ∑ j : Fin n, G i.succ j.succ * w j) =
              t * (∑ i : Fin n, G i.succ 0 * w i) +
                ∑ i : Fin n, ∑ j : Fin n, w i * (G i.succ j.succ * w j) := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ ↦ ?_
            rw [mul_add, mul_sum]
            ring
          rw [h2, add_assoc]
        rw [h_lhs, h_rhs]
        simp only [t]
        field_simp [hg0.ne']
        ring
      rwa [h_eq]
    obtain ⟨d', u', hd', hS_eq⟩ := exists_rat_posDef_sum_rankOne hS_symm hS_pos
    refine ⟨Fin.cons (G 0 0) d', Fin.cons u₀ (fun l ↦ Fin.cons 0 (u' l)),
      Fin.cases hg0 hd', fun i j ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [u₀, hg0.ne']
    · have hj : G 0 j'.succ = G j'.succ 0 := congrFun (congrFun hsymm j'.succ) 0
      simp [u₀, hj, mul_div_cancel₀ _ hg0.ne']
    · simp only [Fin.cons_zero, Fin.cons_succ, u₀, mul_zero, sum_const_zero, add_zero]
      field_simp [hg0.ne']
    · have hij := hS_eq i' j'
      simp only [S, Matrix.of_apply] at hij
      simp only [Fin.cons_zero, Fin.cons_succ, u₀]
      rw [← hij]
      field_simp [hg0.ne']
      ring

private lemma totallyReal_gram_inv {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {n : ℕ} (hn : n = Module.finrank ℚ k)
    (b : Module.Basis (Fin n) ℚ k) :
    let B : Matrix (InfinitePlace k) (Fin n) ℝ := Matrix.of fun σ i ↦ (σ.embedding (b i)).re
    let H : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j ↦ Algebra.trace ℚ k (b i * b j)
    let G : Matrix (Fin n) (Fin n) ℚ := H⁻¹
    (∀ x : k, (Algebra.trace ℚ k x : ℝ) = ∑ σ : InfinitePlace k, (σ.embedding x).re) ∧
      Fintype.card (InfinitePlace k) = n ∧
      H.IsSymm ∧ H.map (algebraMap ℚ ℝ) = B.transpose * B ∧
      (∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) ∧
      H.det ≠ 0 ∧ H * G = 1 ∧ G * H = 1 ∧ G.IsSymm ∧
      (∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (G.mulVec v)) ∧
      B * G.map (algebraMap ℚ ℝ) * B.transpose = 1 := by
  classical
  have h_real (σ : InfinitePlace k) (x : k) : (σ.embedding x).im = 0 :=
    Complex.conj_eq_iff_im.1 (by
      have h_eq := ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal σ.embedding)
      exact congrArg (fun f : k →+* ℂ ↦ f x) h_eq)
  have h_coe_re (σ : InfinitePlace k) (x : k) : ((σ.embedding x).re : ℂ) = σ.embedding x :=
    Complex.ext rfl (by simp [h_real σ x])
  let embEquiv : InfinitePlace k ≃ (k →+* ℂ) :=
    { toFun := InfinitePlace.embedding
      invFun := InfinitePlace.mk
      left_inv := fun σ ↦ InfinitePlace.mk_embedding σ
      right_inv := fun φ ↦
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ) }
  have h_card_places : Fintype.card (InfinitePlace k) = n := by
    have h1 : Fintype.card (InfinitePlace k) = Fintype.card (k →+* ℂ) := Fintype.card_congr embEquiv
    have h2 : Fintype.card (k →+* ℂ) = Module.finrank ℚ k := NumberField.Embeddings.card k ℂ
    omega
  have h_trace (x : k) : (Algebra.trace ℚ k x : ℝ) = ∑ σ : InfinitePlace k, (σ.embedding x).re := by
    have h_sum : ((Algebra.trace ℚ k x : ℚ) : ℂ) = ∑ φ : k →+* ℂ, φ x :=
      (trace_eq_sum_embeddings ℂ).trans
        ((RingHom.equivRatAlgHom k ℂ).sum_comp fun σ ↦ σ x).symm
    have h_sum' : ((Algebra.trace ℚ k x : ℚ) : ℂ) = ∑ σ : InfinitePlace k, σ.embedding x :=
      h_sum.trans (embEquiv.sum_comp fun φ ↦ φ x).symm
    simpa [Complex.re_sum] using congrArg Complex.re h_sum'
  let B : Matrix (InfinitePlace k) (Fin n) ℝ := Matrix.of fun σ i ↦ (σ.embedding (b i)).re
  let H : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j ↦ Algebra.trace ℚ k (b i * b j)
  have hH_symm : H.IsSymm := by ext i j; simp [H, mul_comm]
  have hH_map : H.map (algebraMap ℚ ℝ) = B.transpose * B := by
    ext i j
    simp only [Matrix.map_apply, H, B, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      eq_ratCast]
    rw [h_trace]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, Complex.mul_re, h_real σ (b i), h_real σ (b j)]
    ring
  have hH_pos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (H.mulVec v) := by
    intro v hv
    let x : k := ∑ i, v i • b i
    have hx : x ≠ 0 := fun hx0 ↦
      hv (funext fun i ↦ Fintype.linearIndependent_iff.1 b.linearIndependent v hx0 i)
    have h_cast : ((dotProduct v (H.mulVec v) : ℚ) : ℝ) =
        ∑ σ : InfinitePlace k, (σ.embedding x).re ^ 2 := by
      have h_mul : ((dotProduct v (H.mulVec v) : ℚ) : ℝ) =
          ∑ i, (v i : ℝ) * ∑ j, (B.transpose * B) i j * (v j : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        have hij : (H i j : ℝ) = (B.transpose * B) i j := by
          simpa only [Matrix.map_apply, eq_ratCast] using congrFun (congrFun hH_map i) j
        rw [hij]
      have h_sq (σ : InfinitePlace k) :
          (σ.embedding x).re ^ 2 =
            ∑ i, ∑ j, ((v i : ℝ) * (σ.embedding (b i)).re) * ((v j : ℝ) * (σ.embedding (b j)).re) := by
        have hre : (σ.embedding x).re = ∑ i, (v i : ℝ) * (σ.embedding (b i)).re := by
          simp only [x, map_sum, Complex.re_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast,
            Complex.re_ofReal_mul]
        rw [hre, sq, Finset.sum_mul]
        exact sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [h_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
      calc ∑ i, (v i : ℝ) * ∑ j, (∑ σ : InfinitePlace k,
              (σ.embedding (b i)).re * (σ.embedding (b j)).re) * (v j : ℝ)
          = ∑ i, ∑ j, ∑ σ : InfinitePlace k,
              ((v i : ℝ) * (σ.embedding (b i)).re) * ((v j : ℝ) * (σ.embedding (b j)).re) := by
              refine sum_congr rfl fun i _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [sum_mul, mul_sum]
              exact sum_congr rfl fun σ _ ↦ by ring
        _ = ∑ i, ∑ σ : InfinitePlace k, ∑ j,
              ((v i : ℝ) * (σ.embedding (b i)).re) * ((v j : ℝ) * (σ.embedding (b j)).re) :=
              sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ σ : InfinitePlace k, ∑ i, ∑ j,
              ((v i : ℝ) * (σ.embedding (b i)).re) * ((v j : ℝ) * (σ.embedding (b j)).re) :=
              Finset.sum_comm
        _ = ∑ σ : InfinitePlace k, (σ.embedding x).re ^ 2 :=
              sum_congr rfl fun σ _ ↦ (h_sq σ).symm
    have h_pos_real : (0 : ℝ) < ∑ σ : InfinitePlace k, (σ.embedding x).re ^ 2 := by
      obtain ⟨σ₀⟩ : Nonempty (InfinitePlace k) := inferInstance
      have hσ₀ : 0 < (σ₀.embedding x).re ^ 2 := by
        apply sq_pos_of_ne_zero
        intro hre
        apply hx
        have hzero : σ₀.embedding x = 0 := by rw [← h_coe_re, hre, Complex.ofReal_zero]
        exact σ₀.embedding.injective (by simpa using hzero)
      exact Finset.sum_pos' (fun σ _ ↦ sq_nonneg _) ⟨σ₀, mem_univ σ₀, hσ₀⟩
    exact_mod_cast h_cast.symm ▸ h_pos_real
  have hH_det : H.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact (hH_pos v hv).ne' (by simp [hHv])
  let G : Matrix (Fin n) (Fin n) ℚ := H⁻¹
  have hHG : H * G = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.2 hH_det)
  have hGH : G * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH_det)
  have hG_symm : G.IsSymm := by
    have h1 : G.transpose * H = 1 := by
      have := congrArg Matrix.transpose hHG
      rwa [Matrix.transpose_mul, Matrix.transpose_one, hH_symm.eq] at this
    calc G.transpose = G.transpose * (H * G) := by rw [hHG, Matrix.mul_one]
      _ = (G.transpose * H) * G := by rw [Matrix.mul_assoc]
      _ = G := by rw [h1, Matrix.one_mul]
  have hG_pos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (G.mulVec v) := by
    intro v hv
    have hGv : G.mulVec v ≠ 0 := fun h0 ↦ hv (by
      have := congrArg H.mulVec h0
      simpa [Matrix.mulVec_mulVec, hHG] using this)
    have h_eq : dotProduct v (G.mulVec v) = dotProduct (G.mulVec v) (H.mulVec (G.mulVec v)) := by
      rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec, dotProduct_comm]
    rw [h_eq]
    exact hH_pos (G.mulVec v) hGv
  have hBGB : B * G.map (algebraMap ℚ ℝ) * B.transpose = 1 := by
    have hB_left : (G.map (algebraMap ℚ ℝ) * B.transpose) * B = 1 := by
      rw [Matrix.mul_assoc, ← hH_map, ← Matrix.map_mul, hGH,
        Matrix.map_one _ (map_zero _) (map_one _)]
    let e : InfinitePlace k ≃ Fin n := (Fintype.equivFin (InfinitePlace k)).trans (finCongr h_card_places)
    let B' : Matrix (Fin n) (Fin n) ℝ := B.submatrix e.symm id
    let C' : Matrix (Fin n) (Fin n) ℝ := (G.map (algebraMap ℚ ℝ) * B.transpose).submatrix id e.symm
    have hCB' : C' * B' = 1 := by
      ext i j
      have h := congrFun (congrFun hB_left i) j
      simp only [C', B', Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h ⊢
      exact (e.symm.sum_comp (fun x ↦
        (∑ r, G.map (algebraMap ℚ ℝ) i r * B.transpose r x) * B x j)).trans h
    have hBC' : B' * C' = 1 := mul_eq_one_comm.1 hCB'
    ext σ τ
    have h := congrFun (congrFun hBC' (e σ)) (e τ)
    simp only [B', C', Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      Matrix.one_apply, e.apply_eq_iff_eq] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
    exact h
  exact ⟨h_trace, h_card_places, hH_symm, hH_map, hH_pos, hH_det, hHG, hGH, hG_symm, hG_pos, hBGB⟩

/-- For any totally real number field `k`, there is a tight frame `w : Fin (n_k + 1) → 𝓞 k` with
`w 0 = 1`, positive integer multiplicities `c`, and a positive integer frame bound `L` such that
`∑ i, c i * Re(σ (w i)) * Re(τ (w i)) = L δ_{σ, τ}` for all infinite places `σ, τ` of `k`.
Tensoring this fixed `k`-frame with `(ζ^j)` produces a tight frame of `𝓞 E_k` of length `L * q₁`
whose vectors have archimedean norm bounded purely in terms of `k`. -/
lemma exists_totallyReal_frame_with_one
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ∃ (w : Fin (Module.finrank ℚ k + 1) → 𝓞 k)
      (c : Fin (Module.finrank ℚ k + 1) → ℕ) (L : ℕ),
      0 < L ∧ (∀ i, 0 < c i) ∧ w 0 = 1 ∧
      ∀ σ τ : InfinitePlace k,
        ∑ i, (c i : ℝ) * (σ.embedding (w i : k)).re * (τ.embedding (w i : k)).re =
          if σ = τ then (L : ℝ) else 0 := by
  classical
  suffices ∀ (n : ℕ) (hn : n = Module.finrank ℚ k),
      ∃ (w : Fin (n + 1) → 𝓞 k) (c : Fin (n + 1) → ℕ) (L : ℕ),
        0 < L ∧ (∀ i, 0 < c i) ∧ w 0 = 1 ∧
        ∀ σ τ : InfinitePlace k,
          ∑ i, (c i : ℝ) * (σ.embedding (w i : k)).re * (τ.embedding (w i : k)).re =
            if σ = τ then (L : ℝ) else 0 from
    this (Module.finrank ℚ k) rfl
  intro n hn
  have hn_pos : 0 < n := hn.symm ▸ Module.finrank_pos (R := ℚ) (M := k)
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have h_exists_basis : ∃ b : Module.Basis (Fin n) ℚ k, b i₀ = 1 := by
    have h1_indep : LinearIndepOn ℚ id ({(1 : k)} : Set k) := by
      rw [linearIndepOn_iff]
      intro l hl hsum
      ext x
      by_cases hx : x = 1
      · subst hx
        have hsupp : l.support ⊆ {1} := fun y hy ↦ Finset.mem_singleton.2 (Set.mem_singleton_iff.1 (hl hy))
        have h1 : l 1 • (1 : k) = 0 := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l hsupp] using hsum
        simpa using h1
      · exact Finsupp.notMem_support_iff.1 (fun h ↦ hx (hl h))
    let t : Set k := h1_indep.extend (Set.subset_univ _)
    let b₀ : Module.Basis t ℚ k := Module.Basis.extend h1_indep
    have h1_mem : (1 : k) ∈ t := h1_indep.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)
    have h_fin_t : Fintype t := Fintype.ofFinite t
    have h_card_t : Fintype.card t = n := by
      rw [← Module.finrank_eq_card_basis b₀, hn]
    let e₀ : t ≃ Fin n := (Fintype.equivFin t).trans (finCongr h_card_t)
    let e_t : t ≃ Fin n := e₀.trans (Equiv.swap (e₀ ⟨1, h1_mem⟩) i₀)
    refine ⟨b₀.reindex e_t, ?_⟩
    have he_inv : e_t.symm i₀ = ⟨1, h1_mem⟩ := by
      simp [e_t, Equiv.swap_apply_right]
    rw [Module.Basis.reindex_apply, he_inv]
    exact congrFun (Module.Basis.coe_extend h1_indep) ⟨1, h1_mem⟩
  obtain ⟨b, hb0⟩ := h_exists_basis
  let B : Matrix (InfinitePlace k) (Fin n) ℝ := Matrix.of fun σ i ↦ (σ.embedding (b i)).re
  let H : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j ↦ Algebra.trace ℚ k (b i * b j)
  let G : Matrix (Fin n) (Fin n) ℚ := H⁻¹
  obtain ⟨h_trace, h_card_places, -, -, -, -, -, hGH, hG_symm, hG_pos, hBGB⟩ :=
    totallyReal_gram_inv hn b
  have hH00 : H i₀ i₀ = n := by
    have h_real_eq : ((H i₀ i₀ : ℚ) : ℝ) = (n : ℝ) := by
      simp only [H, Matrix.of_apply, hb0, mul_one, h_trace 1, map_one, Complex.one_re, sum_const,
        card_univ, nsmul_eq_mul, mul_one, h_card_places]
    exact_mod_cast h_real_eq
  let c₀ : ℚ := 1 / (n + 1 : ℚ)
  have hc₀_pos : 0 < c₀ := by positivity
  let G' : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j ↦ G i j - if i = i₀ ∧ j = i₀ then c₀ else 0
  have hG'_symm : G'.IsSymm := by
    ext i j
    have hij : G j i = G i j := congrFun (congrFun hG_symm i) j
    simp [G', hij, and_comm]
  have hG'_pos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (G'.mulVec v) := by
    intro v hv
    have hG_quad : dotProduct v (G'.mulVec v) = dotProduct v (G.mulVec v) - c₀ * (v i₀) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, G', Matrix.of_apply, sub_mul, sum_sub_distrib,
        mul_sub]
      congr 1
      have h_single : ∀ i : Fin n,
          v i * ∑ j : Fin n, (if i = i₀ ∧ j = i₀ then c₀ else 0) * v j =
            if i = i₀ then c₀ * (v i₀) ^ 2 else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [true_and, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ]
          ring
        · simp [hi]
      simp_rw [h_single]
      simp
    let e_vec : Fin n → ℚ := Pi.single i₀ 1
    let he : Fin n → ℚ := H.mulVec e_vec
    let t : ℚ := v i₀ / n
    let y : Fin n → ℚ := v - t • he
    have hGy_nonneg : 0 ≤ dotProduct y (G.mulVec y) := by
      by_cases hy : y = 0
      · simp [hy]
      · exact (hG_pos y hy).le
    have hG_he : G.mulVec he = e_vec := by
      rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec]
    have h_dot_ve : dotProduct v e_vec = v i₀ := by simp [dotProduct, e_vec, Pi.single_apply]
    have h_dot_he_e : dotProduct he e_vec = n := by
      simp [dotProduct, he, e_vec, Pi.single_apply, hH00]
    have h_dot_he_Gv : dotProduct he (G.mulVec v) = v i₀ := by
      calc dotProduct he (G.mulVec v) = dotProduct (G.transpose.mulVec he) v := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct (G.mulVec he) v := by rw [hG_symm.eq]
        _ = dotProduct v e_vec := by rw [hG_he, dotProduct_comm]
        _ = v i₀ := h_dot_ve
    have h_expand : dotProduct y (G.mulVec y) = dotProduct v (G.mulVec v) - (v i₀) ^ 2 / n := by
      have h_Gy : G.mulVec y = G.mulVec v - t • e_vec := by
        simp [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hG_he]
      rw [h_Gy, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, h_dot_ve, h_dot_he_Gv, h_dot_he_e]
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
      simp only [t, smul_eq_mul]
      field_simp [hn_ne]
      ring
    have h_cs : (v i₀) ^ 2 / n ≤ dotProduct v (G.mulVec v) := sub_nonneg.1 (h_expand ▸ hGy_nonneg)
    rw [hG_quad]
    by_cases hv0 : v i₀ = 0
    · simp only [hv0, zero_pow two_ne_zero, mul_zero, sub_zero]
      exact hG_pos v hv
    · have h_strict : c₀ * (v i₀) ^ 2 < (v i₀) ^ 2 / n := by
        have h_inv : c₀ < 1 / (n : ℚ) := by
          simp only [c₀]
          exact one_div_lt_one_div_of_lt (Nat.cast_pos.2 hn_pos) (by linarith)
        have hsq : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hv0
        calc c₀ * (v i₀) ^ 2 < (1 / (n : ℚ)) * (v i₀) ^ 2 := mul_lt_mul_of_pos_right h_inv hsq
          _ = (v i₀) ^ 2 / n := by ring
      linarith
  obtain ⟨d, u, hd, hG'_eq⟩ := exists_rat_posDef_sum_rankOne hG'_symm hG'_pos
  let w₀ : Fin (n + 1) → k := Fin.cons 1 (fun l ↦ ∑ i, u l i • b i)
  let d₀ : Fin (n + 1) → ℚ := Fin.cons c₀ d
  have hd₀ : ∀ j : Fin (n + 1), 0 < d₀ j := Fin.cases hc₀_pos hd
  have h_w₀_frame (σ τ : InfinitePlace k) :
      ∑ j : Fin (n + 1), (d₀ j : ℝ) * (σ.embedding (w₀ j)).re * (τ.embedding (w₀ j)).re =
        if σ = τ then 1 else 0 := by
    have h_entry (l : Fin n) (ρ : InfinitePlace k) :
        (ρ.embedding (w₀ l.succ)).re = ∑ i, (u l i : ℝ) * B ρ i := by
      simp only [w₀, Fin.cons_succ, map_sum, Complex.re_sum, B, Matrix.of_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast,
        Complex.re_ofReal_mul]
    have h_zero (ρ : InfinitePlace k) : (ρ.embedding (w₀ 0)).re = B ρ i₀ := by
      simp [w₀, B, hb0]
    have hG_decomp (i j : Fin n) :
        (G i j : ℝ) = (if i = i₀ ∧ j = i₀ then (c₀ : ℝ) else 0) +
          ∑ l : Fin n, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ) := by
      have h1 := hG'_eq i j
      simp only [G', Matrix.of_apply] at h1
      have h2 : G i j = (if i = i₀ ∧ j = i₀ then c₀ else 0) + ∑ l : Fin n, d l * u l i * u l j :=
        eq_add_of_sub_eq' h1
      have h3 := congrArg (Rat.cast (K := ℝ)) h2
      simpa [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast (K := ℝ))] using h3
    rw [Fin.sum_univ_succ]
    simp only [d₀, Fin.cons_zero, Fin.cons_succ, h_zero, h_entry]
    have h_rhs : (B * G.map (algebraMap ℚ ℝ) * B.transpose) σ τ = if σ = τ then 1 else 0 := by
      rw [hBGB, Matrix.one_apply]
    rw [← h_rhs]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, eq_ratCast]
    have h_c0_term : ∑ j : Fin n, (∑ i : Fin n, B σ i *
        (if i = i₀ ∧ j = i₀ then (c₀ : ℝ) else 0)) * B τ j =
        (c₀ : ℝ) * B σ i₀ * B τ i₀ := by
      have h_in (j : Fin n) :
          ∑ i : Fin n, B σ i * (if i = i₀ ∧ j = i₀ then (c₀ : ℝ) else 0) =
            if j = i₀ then B σ i₀ * (c₀ : ℝ) else 0 := by
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj]
      simp_rw [h_in]
      simp [mul_comm, mul_left_comm]
    have h_d_term :
        ∑ l : Fin n, (d l : ℝ) * (∑ i, (u l i : ℝ) * B σ i) * (∑ j, (u l j : ℝ) * B τ j) =
          ∑ j : Fin n, (∑ i : Fin n, B σ i *
            (∑ l : Fin n, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ))) * B τ j := by
      calc _ = ∑ l, ∑ i, ∑ j, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ) * B σ i * B τ j := by
              refine sum_congr rfl fun l _ ↦ ?_
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ∑ i, ∑ j, (∑ l, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ)) * B σ i * B τ j := by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
        _ = _ := by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine sum_congr rfl fun i _ ↦ ?_
              ring
    rw [h_d_term, ← h_c0_term, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hG_decomp i j, mul_add]
  have h_mult (j : Fin (n + 1)) :
      ∃ (m : ℕ) (a : 𝓞 k), 0 < m ∧ (j = 0 → a = 1) ∧ (a : k) = (m : k) * w₀ j := by
    refine Fin.cases ?_ (fun l ↦ ?_) j
    · exact ⟨1, 1, one_pos, fun _ ↦ rfl, by simp [w₀]⟩
    · obtain ⟨⟨a₁, ha₁_nz⟩, ha₁_int⟩ := IsLocalization.exist_integer_multiples
        (nonZeroDivisors (𝓞 k)) ({w₀ l.succ} : Finset k) id
      obtain ⟨b₁, hb₁⟩ := ha₁_int (w₀ l.succ) (by simp)
      have ha₁_ne : a₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 ha₁_nz
      have hspan_ne : Ideal.span ({a₁} : Set (𝓞 k)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 ha₁_ne
      let m : ℕ := (Ideal.span ({a₁} : Set (𝓞 k))).absNorm
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hspan_ne)
      obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.1 (Ideal.span ({a₁} : Set (𝓞 k))).absNorm_mem
      refine ⟨m, c₁ * b₁, hm_pos, fun h ↦ absurd h (Fin.succ_ne_zero l), ?_⟩
      have hb₁' : (a₁ : k) * w₀ l.succ = (b₁ : k) := by simpa [Algebra.smul_def] using hb₁.symm
      have hm_coe : (m : k) = (a₁ : k) * (c₁ : k) := by
        simpa [m] using congrArg (algebraMap (𝓞 k) k) hc₁
      rw [hm_coe, mul_comm (a₁ : k) (c₁ : k), mul_assoc, hb₁']
      simp
  choose m a hm_pos ha0 ha_eq using h_mult
  let q : Fin (n + 1) → ℚ := fun j ↦ d₀ j / ((m j : ℚ) ^ 2)
  have hq_pos (j : Fin (n + 1)) : 0 < q j :=
    div_pos (hd₀ j) (sq_pos_of_pos (Nat.cast_pos.2 (hm_pos j)))
  let L : ℕ := ∏ j : Fin (n + 1), (q j).den
  have hL_pos : 0 < L := Finset.prod_pos fun j _ ↦ (q j).pos
  have h_c_exists (j : Fin (n + 1)) : ∃ c : ℕ, 0 < c ∧ (c : ℚ) = (L : ℚ) * q j := by
    have h_dvd : (q j).den ∣ L := Finset.dvd_prod_of_mem _ (mem_univ j)
    obtain ⟨r, hr⟩ := h_dvd
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp [hr] at hL_pos
      · exact hpos
    have hnum_pos : 0 < (q j).num := Rat.num_pos.2 (hq_pos j)
    have hnum_nat_pos : 0 < (q j).num.toNat := by
      have := Int.toNat_of_nonneg hnum_pos.le
      omega
    refine ⟨r * (q j).num.toNat, Nat.mul_pos hr_pos hnum_nat_pos, ?_⟩
    have hnum_eq : ((q j).num.toNat : ℚ) = (q j).num := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    have hden_ne : ((q j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q j).den_nz
    calc ((r * (q j).num.toNat : ℕ) : ℚ)
        = (r : ℚ) * (q j).num := by rw [Nat.cast_mul, hnum_eq]
      _ = ((q j).den : ℚ) * (r : ℚ) * ((q j).num / ((q j).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (L : ℚ) * q j := by rw [← Nat.cast_mul, ← hr, Rat.num_div_den]
  choose c hc_pos hc_eq using h_c_exists
  refine ⟨a, c, L, hL_pos, hc_pos, ha0 0 rfl, fun σ τ ↦ ?_⟩
  have h_term (j : Fin (n + 1)) :
      (c j : ℝ) * (σ.embedding (a j : k)).re * (τ.embedding (a j : k)).re =
        (L : ℝ) * ((d₀ j : ℝ) * (σ.embedding (w₀ j)).re * (τ.embedding (w₀ j)).re) := by
    have hc_r : (c j : ℝ) = (L : ℝ) * (d₀ j : ℝ) / ((m j : ℝ) ^ 2) := by
      have := congrArg (Rat.cast (K := ℝ)) (hc_eq j)
      simpa [q, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, mul_div_assoc] using this
    have hm_ne : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm_pos j).ne'
    have h_emb (ρ : InfinitePlace k) :
        (ρ.embedding (a j : k)).re = (m j : ℝ) * (ρ.embedding (w₀ j)).re := by
      rw [ha_eq j, map_mul, map_natCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [h_emb σ, h_emb τ, hc_r]
    field_simp [hm_ne]
  simp_rw [h_term, ← Finset.mul_sum, h_w₀_frame σ τ]
  split_ifs <;> simp

private def ratMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p)⁻¹)

private lemma coprime_den_add {p : ℕ} {a b : ℚ} (ha : p.Coprime a.den) (hb : p.Coprime b.den) :
    p.Coprime (a + b).den :=
  (ha.mul_right hb).coprime_dvd_right (Rat.add_den_dvd a b)

private lemma coprime_den_neg {p : ℕ} {a : ℚ} (ha : p.Coprime a.den) :
    p.Coprime (-a).den := by
  simpa using ha

private lemma coprime_den_sub {p : ℕ} {a b : ℚ} (ha : p.Coprime a.den) (hb : p.Coprime b.den) :
    p.Coprime (a - b).den := by
  rw [sub_eq_add_neg]
  exact coprime_den_add ha (coprime_den_neg hb)

private lemma coprime_den_mul {p : ℕ} {a b : ℚ} (ha : p.Coprime a.den) (hb : p.Coprime b.den) :
    p.Coprime (a * b).den :=
  (ha.mul_right hb).coprime_dvd_right (Rat.mul_den_dvd a b)

private lemma coprime_den_sum {ι : Type*} {p : ℕ} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, p.Coprime (f i).den) :
    p.Coprime (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coprime_den_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coprime_den_prod {ι : Type*} {p : ℕ} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, p.Coprime (f i).den) :
    p.Coprime (∏ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coprime_den_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coprime_den_det {n p : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : ∀ i j, p.Coprime (M i j).den) :
    p.Coprime M.det.den := by
  rw [Matrix.det_apply]
  refine coprime_den_sum fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact coprime_den_mul (by simp) (coprime_den_prod fun i _ ↦ hM (σ i) i)

private lemma zmod_cast_den_ne_zero {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : p.Coprime q.den) :
    (q.den : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact hp.out.ne_one (Nat.eq_one_of_dvd_one (hq ▸ Nat.dvd_gcd dvd_rfl h0))

private lemma ratMod_mul_den {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : p.Coprime q.den) :
    ratMod p q * (q.den : ZMod p) = (q.num : ZMod p) := by
  rw [ratMod, mul_assoc, inv_mul_cancel₀ (zmod_cast_den_ne_zero hq), mul_one]

private lemma ratMod_eq_zero_iff {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : p.Coprime q.den) :
    ratMod p q = 0 ↔ (p : ℤ) ∣ q.num := by
  rw [ratMod, mul_eq_zero, inv_eq_zero, or_iff_left (zmod_cast_den_ne_zero hq),
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma coprime_den_inv {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : p.Coprime q.den)
    (hne : ratMod p q ≠ 0) :
    p.Coprime q⁻¹.den := by
  have hndvd : ¬(p : ℤ) ∣ q.num := mt (ratMod_eq_zero_iff hq).2 hne
  have hnum_ne : q.num ≠ 0 := fun h0 ↦ hndvd (by simp [h0])
  have hq_ne : q ≠ 0 := Rat.num_ne_zero.1 hnum_ne
  have hmul_rat : (q⁻¹.num : ℚ) * q.num = (q⁻¹.den : ℚ) * q.den := by
    have h1 := Rat.num_div_den q⁻¹
    have h2 := Rat.num_div_den q
    have hd1 : (q⁻¹.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q⁻¹.den_nz
    have hd2 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    field_simp [hd1, hd2, hq_ne] at h1 h2 ⊢
    rw [h2, ← mul_assoc, mul_comm ((1 / q).num : ℚ) q, h1]
  have hmul_int : q⁻¹.num * q.num = (q⁻¹.den : ℤ) * q.den := by exact_mod_cast hmul_rat
  have hdvd_prod : q⁻¹.den ∣ q⁻¹.num.natAbs * q.num.natAbs := by
    rw [← Int.natAbs_mul, hmul_int, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact dvd_mul_right _ _
  have hdvd_num : q⁻¹.den ∣ q.num.natAbs := q⁻¹.reduced.symm.dvd_of_dvd_mul_left hdvd_prod
  exact (hp.out.coprime_iff_not_dvd.2 fun hd ↦ hndvd (Int.natCast_dvd.2 hd)).coprime_dvd_right
    hdvd_num

private lemma ratMod_add {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : p.Coprime a.den)
    (hb : p.Coprime b.den) :
    ratMod p (a + b) = ratMod p a + ratMod p b := by
  have hab := coprime_den_add ha hb
  have h_rat : ((a + b).num : ℚ) * (a.den * b.den) =
      (a.num * b.den + b.num * a.den) * (a + b).den := by
    have h1 := Rat.num_div_den (a + b)
    have h2 := Rat.num_div_den a
    have h3 := Rat.num_div_den b
    have hd1 : ((a + b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (a + b).den_nz
    have hd2 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
    have hd3 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.den_nz
    field_simp [hd1, hd2, hd3] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    ring
  have h_int : (a + b).num * ((a.den : ℤ) * b.den) =
      (a.num * b.den + b.num * a.den) * (a + b).den := by exact_mod_cast h_rat
  have h_mod := congrArg (Int.cast (R := ZMod p)) h_int
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at h_mod
  have hda := zmod_cast_den_ne_zero ha
  have hdb := zmod_cast_den_ne_zero hb
  have hdab := zmod_cast_den_ne_zero hab
  have h_eq : ratMod p (a + b) * ((a + b).den * (a.den * b.den)) =
      (ratMod p a + ratMod p b) * ((a + b).den * (a.den * b.den)) := by
    calc ratMod p (a + b) * ((a + b).den * (a.den * b.den))
        = (ratMod p (a + b) * (a + b).den) * (a.den * b.den) := by ring
      _ = ((a + b).num : ZMod p) * (a.den * b.den) := by rw [ratMod_mul_den hab]
      _ = ((a.num : ZMod p) * b.den + (b.num : ZMod p) * a.den) * (a + b).den := h_mod
      _ = ((ratMod p a * a.den) * b.den + (ratMod p b * b.den) * a.den) * (a + b).den := by
          rw [ratMod_mul_den ha, ratMod_mul_den hb]
      _ = (ratMod p a + ratMod p b) * ((a + b).den * (a.den * b.den)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hdab (mul_ne_zero hda hdb)) h_eq

private lemma ratMod_mul {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : p.Coprime a.den)
    (hb : p.Coprime b.den) :
    ratMod p (a * b) = ratMod p a * ratMod p b := by
  have hab := coprime_den_mul ha hb
  have h_rat : ((a * b).num : ℚ) * (a.den * b.den) = (a.num * b.num) * (a * b).den := by
    have h1 := Rat.num_div_den (a * b)
    have h2 := Rat.num_div_den a
    have h3 := Rat.num_div_den b
    have hd1 : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (a * b).den_nz
    have hd2 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
    have hd3 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.den_nz
    field_simp [hd1, hd2, hd3] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    ring
  have h_int : (a * b).num * ((a.den : ℤ) * b.den) = (a.num * b.num) * (a * b).den := by
    exact_mod_cast h_rat
  have h_mod := congrArg (Int.cast (R := ZMod p)) h_int
  simp only [Int.cast_mul, Int.cast_natCast] at h_mod
  have hda := zmod_cast_den_ne_zero ha
  have hdb := zmod_cast_den_ne_zero hb
  have hdab := zmod_cast_den_ne_zero hab
  have h_eq : ratMod p (a * b) * ((a * b).den * (a.den * b.den)) =
      (ratMod p a * ratMod p b) * ((a * b).den * (a.den * b.den)) := by
    calc ratMod p (a * b) * ((a * b).den * (a.den * b.den))
        = (ratMod p (a * b) * (a * b).den) * (a.den * b.den) := by ring
      _ = ((a * b).num : ZMod p) * (a.den * b.den) := by rw [ratMod_mul_den hab]
      _ = ((a.num : ZMod p) * (b.num : ZMod p)) * (a * b).den := h_mod
      _ = ((ratMod p a * a.den) * (ratMod p b * b.den)) * (a * b).den := by
          rw [ratMod_mul_den ha, ratMod_mul_den hb]
      _ = (ratMod p a * ratMod p b) * ((a * b).den * (a.den * b.den)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hdab (mul_ne_zero hda hdb)) h_eq

private lemma ratMod_intCast {p : ℕ} (z : ℤ) : ratMod p (z : ℚ) = (z : ZMod p) := by
  simp [ratMod]

private lemma ratMod_sum {ι : Type*} {p : ℕ} [Fact p.Prime] {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, p.Coprime (f i).den) :
    ratMod p (∑ i ∈ s, f i) = ∑ i ∈ s, ratMod p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ratMod]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ratMod_add (hf a (Finset.mem_insert_self a s))
        (coprime_den_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ratMod_prod {ι : Type*} {p : ℕ} [Fact p.Prime] {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, p.Coprime (f i).den) :
    ratMod p (∏ i ∈ s, f i) = ∏ i ∈ s, ratMod p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ratMod]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ratMod_mul (hf a (Finset.mem_insert_self a s))
        (coprime_den_prod fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ratMod_det {n p : ℕ} [Fact p.Prime] {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : ∀ i j, p.Coprime (M i j).den) :
    ratMod p M.det = (M.map (ratMod p)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, ratMod_sum]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      ratMod_mul (by simp) (coprime_den_prod fun i _ ↦ hM (σ i) i),
      ratMod_intCast, ratMod_prod fun i _ ↦ hM (σ i) i]
    rfl
  · intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    exact coprime_den_mul (by simp) (coprime_den_prod fun i _ ↦ hM (σ i) i)

/-- `p`-integral Schur-complement diagonalisation over `ℚ` for an odd prime `p`:
if `G : Matrix (Fin n) (Fin n) ℚ` is symmetric positive-definite with `p`-coprime denominators
and `p`-coprime determinant (`ratMod p G.det ≠ 0`), then `G = ∑ l, d l • (u l ⊗ u l)` with
`d l > 0` and every `d l` and `u l i` having denominator coprime to `p`. -/
lemma exists_rat_posDef_sum_rankOne_coprime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ},
      G.IsSymm →
      (∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (G.mulVec v)) →
      (∀ i j : Fin n, p.Coprime (G i j).den) →
      ratMod p G.det ≠ 0 →
      ∃ (d : Fin n → ℚ) (u : Fin n → Fin n → ℚ),
        (∀ l : Fin n, 0 < d l) ∧
        (∀ l : Fin n, p.Coprime (d l).den) ∧
        (∀ l i : Fin n, p.Coprime (u l i).den) ∧
        ∀ i j : Fin n, G i j = ∑ l : Fin n, d l * u l i * u l j
  | 0, _, _, _, _, _ =>
      ⟨Fin.elim0, Fin.elim0, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l,
        fun l ↦ Fin.elim0 l, fun i ↦ Fin.elim0 i⟩
  | n + 1, G, hsymm, hpos, hden, hdet => by
    -- Find a unimodular integer matrix `U` (`U * Uinv = 1`) such that
    -- `G' := Uᵀ * G * U` has `ratMod p (G' 0 0) ≠ 0`.
    have h_exists_U : ∃ (U Uinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
        U * Uinv = 1 ∧ Uinv * U = 1 ∧
        ratMod p (((U.map (Int.castRingHom ℚ)).transpose * G *
          U.map (Int.castRingHom ℚ)) 0 0) ≠ 0 := by
      have hG_mod_ne : ∃ a b : Fin (n + 1), ratMod p (G a b) ≠ 0 := by
        by_contra h_all
        push Not at h_all
        have hzero : G.map (ratMod p) = 0 := by ext a b; exact h_all a b
        have hdet0 : (G.map (ratMod p)).det = 0 := by rw [hzero, Matrix.det_zero]
        exact hdet ((ratMod_det hden).trans hdet0)
      by_cases hdiag : ∃ a : Fin (n + 1), ratMod p (G a a) ≠ 0
      · obtain ⟨a, ha⟩ := hdiag
        let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a
        let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
        have hUU : U * U = 1 := by
          ext i j
          simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
            mul_zero]
          rw [Finset.sum_eq_single (σ i)]
          · simp [σ]
          · intro r _ hr
            have hne : i ≠ σ r := fun h ↦ hr (by simpa [σ] using (congrArg σ h).symm)
            simp [hne]
          · simp
        refine ⟨U, U, hUU, hUU, ?_⟩
        have h00 : (((U.map (Int.castRingHom ℚ)).transpose * G *
            U.map (Int.castRingHom ℚ)) 0 0) = G a a := by
          simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
            Matrix.of_apply, apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul,
            mul_one]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · simp [σ]
            · intro r _ hr; simp [σ, hr]
            · simp
          · intro r _ hr; simp [σ, hr]
          · simp
        rw [h00]
        exact ha
      · push Not at hdiag
        obtain ⟨a, b, hab⟩ := hG_mod_ne
        have hne : a ≠ b := fun h ↦ hab (h ▸ hdiag a)
        let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a
        let b' : Fin (n + 1) := σ b
        have hb'_ne : b' ≠ 0 := by
          intro h0
          have : b = σ 0 := by simpa [b', σ] using congrArg σ h0
          exact hne (by simpa [σ] using this.symm)
        let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
          Matrix.of fun i j ↦ if i = σ j then 1 else 0
        let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
          Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = b' ∧ j = 0 then 1 else 0)
        let Einv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
          Matrix.of fun i j ↦ (if i = j then 1 else 0) - (if i = b' ∧ j = 0 then 1 else 0)
        have hE_mul : E * Einv = 1 := by
          ext i j
          simp only [E, Einv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_sub,
            Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          by_cases hi : i = b' <;> by_cases hj : j = 0 <;> simp [hi, hj, hb'_ne]
        have hEinv_mul : Einv * E = 1 := by
          ext i j
          simp only [E, Einv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_add,
            Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          by_cases hi : i = b' <;> by_cases hj : j = 0 <;> simp [hi, hj, hb'_ne]
        have hP_mul : P * P = 1 := by
          ext i j
          simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
            mul_zero]
          rw [Finset.sum_eq_single (σ i)]
          · simp [σ]
          · intro r _ hr
            have hne' : i ≠ σ r := fun h ↦ hr (by simpa [σ] using (congrArg σ h).symm)
            simp [hne']
          · simp
        refine ⟨P * E, Einv * P, ?_, ?_, ?_⟩
        · calc P * E * (Einv * P) = P * (E * Einv) * P := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hE_mul, Matrix.mul_one, hP_mul]
        · calc Einv * P * (P * E) = Einv * (P * P) * E := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hP_mul, Matrix.mul_one, hEinv_mul]
        · have hcol (i : Fin (n + 1)) :
              ((P * E).map (Int.castRingHom ℚ)) i 0 =
                (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
            have h_int : (P * E) i 0 = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
              simp only [Matrix.mul_apply, P, E, Matrix.of_apply, and_true, mul_add,
                Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
                ↓reduceIte, b', σ]
              simp
            simp [Matrix.map_apply, h_int]
          have h_entry :
              (((P * E).map (Int.castRingHom ℚ)).transpose * G *
                (P * E).map (Int.castRingHom ℚ)) 0 0 =
                G a a + G a b + G b a + G b b := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol, add_mul, mul_add,
              Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', mem_univ, ↓reduceIte]
            ring
          have hsym_ab : G b a = G a b := congrFun (congrFun hsymm a) b
          have h2_ne : (2 : ZMod p) ≠ 0 := by
            intro h2
            rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, ZMod.natCast_eq_zero_iff] at h2
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)
          rw [h_entry, hsym_ab,
            ratMod_add (coprime_den_add (coprime_den_add (hden a a) (hden a b)) (hden a b)) (hden b b),
            ratMod_add (coprime_den_add (hden a a) (hden a b)) (hden a b),
            ratMod_add (hden a a) (hden a b),
            hdiag a, hdiag b, zero_add, add_zero, ← two_mul]
          exact mul_ne_zero h2_ne hab
    obtain ⟨U, Uinv, hUUinv, hUinvU, hG'00_mod⟩ := h_exists_U
    let UQ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := U.map (Int.castRingHom ℚ)
    let UinvQ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Uinv.map (Int.castRingHom ℚ)
    have hUQ_mul : UQ * UinvQ = 1 := by
      have h := congrArg (Matrix.map · (Int.castRingHom ℚ)) hUUinv
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    have hUinvQ_mul : UinvQ * UQ = 1 := by
      have h := congrArg (Matrix.map · (Int.castRingHom ℚ)) hUinvU
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    let G' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := UQ.transpose * G * UQ
    have hG'_symm : G'.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hsymm.eq, ← Matrix.mul_assoc]
    have hG'_pos : ∀ v : Fin (n + 1) → ℚ, v ≠ 0 → 0 < dotProduct v (G'.mulVec v) := by
      intro v hv
      have hUv : UQ.mulVec v ≠ 0 := fun h0 ↦ hv (by
        have := congrArg UinvQ.mulVec h0
        simpa [Matrix.mulVec_mulVec, hUinvQ_mul] using this)
      have h_eq : dotProduct v (G'.mulVec v) = dotProduct (UQ.mulVec v) (G.mulVec (UQ.mulVec v)) := by
        simp only [G', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [h_eq]
      exact hpos _ hUv
    have hG'_den : ∀ i j, p.Coprime (G' i j).den := fun i j ↦ by
      simp only [G', Matrix.mul_apply, Matrix.transpose_apply, UQ, Matrix.map_apply,
        Int.coe_castRingHom]
      refine coprime_den_sum fun k _ ↦ coprime_den_mul ?_ (by simp)
      refine coprime_den_sum fun r _ ↦ coprime_den_mul (by simp) (hden r k)
    have hUdet_sq : UQ.det * UinvQ.det = 1 := by
      rw [← Matrix.det_mul, hUQ_mul, Matrix.det_one]
    have hG'_det_mod : ratMod p G'.det ≠ 0 := by
      have hdet_eq : G'.det = UQ.det * UQ.det * G.det := by
        simp [G', Matrix.det_mul, Matrix.det_transpose]
        ring
      have hUdet_den : p.Coprime UQ.det.den := coprime_den_det fun i j ↦ by simp [UQ]
      have hUinv_den : p.Coprime UinvQ.det.den := coprime_den_det fun i j ↦ by simp [UinvQ]
      have hUdet_mod : ratMod p UQ.det ≠ 0 := fun h0 ↦ by
        have h1 := ratMod_mul hUdet_den hUinv_den
        rw [hUdet_sq, h0, zero_mul, show ratMod p 1 = 1 by simp [ratMod]] at h1
        exact one_ne_zero h1
      rw [hdet_eq, ratMod_mul (coprime_den_mul hUdet_den hUdet_den) (coprime_den_det hden),
        ratMod_mul hUdet_den hUdet_den]
      exact mul_ne_zero (mul_ne_zero hUdet_mod hUdet_mod) hdet
    have hg0 : 0 < G' 0 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hG'_pos (Pi.single 0 1) (by simp)
    have hg0_inv_den : p.Coprime (G' 0 0)⁻¹.den := coprime_den_inv (hG'_den 0 0) hG'00_mod
    let u₀ : Fin (n + 1) → ℚ := fun i ↦ G' i 0 / G' 0 0
    have hu₀_den : ∀ i, p.Coprime (u₀ i).den := fun i ↦
      coprime_den_mul (hG'_den i 0) hg0_inv_den
    let S : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j ↦ G' i.succ j.succ - G' i.succ 0 * G' j.succ 0 / G' 0 0
    have hS_symm : S.IsSymm := by
      ext i j
      have hij : G' j.succ i.succ = G' i.succ j.succ := congrFun (congrFun hG'_symm i.succ) j.succ
      simp [S, hij, mul_comm]
    have hS_den : ∀ i j, p.Coprime (S i j).den := fun i j ↦
      coprime_den_sub (hG'_den i.succ j.succ)
        (coprime_den_mul (coprime_den_mul (hG'_den i.succ 0) (hG'_den j.succ 0)) hg0_inv_den)
    have hS_pos : ∀ w : Fin n → ℚ, w ≠ 0 → 0 < dotProduct w (S.mulVec w) := by
      intro w hw
      let t : ℚ := -(∑ i : Fin n, G' i.succ 0 * w i) / G' 0 0
      let v : Fin (n + 1) → ℚ := Fin.cons t w
      have hv : v ≠ 0 := fun hv0 ↦ hw (funext fun i ↦ by simpa [v] using congrFun hv0 i.succ)
      have hG0 (j : Fin n) : G' 0 j.succ = G' j.succ 0 := congrFun (congrFun hG'_symm j.succ) 0
      have h_eq : dotProduct w (S.mulVec w) = dotProduct v (G'.mulVec v) := by
        have h_lhs : dotProduct w (S.mulVec w) =
            (∑ i : Fin n, ∑ j : Fin n, w i * (G' i.succ j.succ * w j)) -
              (∑ i : Fin n, G' i.succ 0 * w i) * (∑ j : Fin n, G' j.succ 0 * w j) / G' 0 0 := by
          simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply]
          have h1 : ∀ i : Fin n,
              w i * ∑ j : Fin n, (G' i.succ j.succ - G' i.succ 0 * G' j.succ 0 / G' 0 0) * w j =
                (∑ j : Fin n, w i * (G' i.succ j.succ * w j)) -
                  (G' i.succ 0 * w i) * (∑ j : Fin n, G' j.succ 0 * w j) / G' 0 0 := by
            intro i
            rw [mul_sum, mul_sum, sum_div, ← sum_sub_distrib]
            exact sum_congr rfl fun j _ ↦ by ring
          simp_rw [h1, sum_sub_distrib, ← sum_div, ← sum_mul]
        have h_rhs : dotProduct v (G'.mulVec v) =
            t * (G' 0 0 * t + ∑ j : Fin n, G' j.succ 0 * w j) +
              t * (∑ i : Fin n, G' i.succ 0 * w i) +
              ∑ i : Fin n, ∑ j : Fin n, w i * (G' i.succ j.succ * w j) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
            hG0]
          have h2 : ∑ i : Fin n, w i * (G' i.succ 0 * t + ∑ j : Fin n, G' i.succ j.succ * w j) =
              t * (∑ i : Fin n, G' i.succ 0 * w i) +
                ∑ i : Fin n, ∑ j : Fin n, w i * (G' i.succ j.succ * w j) := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun i _ ↦ by rw [mul_add, mul_sum]; ring
          rw [h2, add_assoc]
        rw [h_lhs, h_rhs]
        simp only [t]
        field_simp [hg0.ne']
        ring
      rw [h_eq]
      exact hG'_pos v hv
    have hS_det_mod : ratMod p S.det ≠ 0 := by
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
        Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then u₀ i else 0
      let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
        Matrix.of (Fin.cases (Fin.cases (G' 0 0) fun _ ↦ 0) (fun i ↦ Fin.cases 0 fun j ↦ S i j))
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular]
        · simp [L]
        · intro i j hij
          have hij' : i < j := OrderDual.ofDual_lt_ofDual.1 hij
          have hne : i ≠ j := hij'.ne
          have hj0 : j ≠ 0 := fun h0 ↦ (h0 ▸ hij').not_ge (Fin.zero_le i)
          simp [L, hne, hj0]
      have hD_det : D.det = G' 0 0 * S.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hrest : ∑ i : Fin n, (-1 : ℚ) ^ (i.succ : ℕ) * D 0 i.succ *
            (D.submatrix Fin.succ i.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [D]
        rw [hrest, add_zero]
        have hsub : D.submatrix Fin.succ (0 : Fin (n + 1)).succAbove = S := by
          ext i j
          simp [D, Fin.succAbove_zero]
        rw [hsub]
        simp [D]
      have hLDL : L * D * L.transpose = G' := by
        have hLD (i k : Fin (n + 1)) : (L * D) i k =
            Fin.cases (G' i 0) (fun k' ↦ Fin.cases 0 (fun i' ↦ S i' k') i) k := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases ?_ (fun k' ↦ ?_) k
          · have hrest : ∑ r : Fin n, L i r.succ * D r.succ 0 = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by simp [D]
            rw [hrest, add_zero]
            refine Fin.cases ?_ (fun i' ↦ ?_) i
            · simp [L, D]
            · simp [L, D, u₀, div_mul_cancel₀ _ hg0.ne']
          · have h0 : L i 0 * D 0 k'.succ = 0 := by simp [D]
            rw [h0, zero_add]
            refine Fin.cases ?_ (fun i' ↦ ?_) i
            · exact Finset.sum_eq_zero fun r _ ↦ by simp [L, (Fin.succ_ne_zero r).symm]
            · rw [Finset.sum_eq_single i']
              · simp [L, D]
              · intro r _ hr
                simp [L, Fin.succ_injective _ |>.ne hr.symm]
              · simp
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [hLD, Matrix.transpose_apply]
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [L]
        · have hj : G' 0 j'.succ = G' j'.succ 0 := congrFun (congrFun hG'_symm j'.succ) 0
          simp [L, u₀, hj, mul_div_cancel₀ _ hg0.ne']
        · simp [L, (Fin.succ_ne_zero _).symm]
        · rw [Finset.sum_eq_single j']
          · simp [L, u₀, S, mul_div_assoc]
          · intro r _ hr
            simp [L, Fin.succ_injective _ |>.ne hr.symm]
          · simp
      have hG'_det_eq : G'.det = G' 0 0 * S.det := by
        have h1 := congrArg Matrix.det hLDL
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, hD_det] at h1
        linarith
      intro hS0
      apply hG'_det_mod
      rw [hG'_det_eq, ratMod_mul (hG'_den 0 0) (coprime_den_det hS_den), hS0, mul_zero]
    obtain ⟨d', u', hd', hd'_den, hu'_den, hS_eq⟩ :=
      exists_rat_posDef_sum_rankOne_coprime hp2 hS_symm hS_pos hS_den hS_det_mod
    let d : Fin (n + 1) → ℚ := Fin.cons (G' 0 0) d'
    let w : Fin (n + 1) → Fin (n + 1) → ℚ := Fin.cons u₀ (fun l ↦ Fin.cons 0 (u' l))
    have hG'_decomp (i j : Fin (n + 1)) : G' i j = ∑ l : Fin (n + 1), d l * w l i * w l j := by
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [d, w, u₀, hg0.ne']
      · have hj : G' 0 j'.succ = G' j'.succ 0 := congrFun (congrFun hG'_symm j'.succ) 0
        simp [d, w, u₀, hj, mul_div_cancel₀ _ hg0.ne']
      · simp only [d, w, Fin.cons_zero, Fin.cons_succ, u₀, mul_zero, sum_const_zero, add_zero]
        field_simp [hg0.ne']
      · have hij := hS_eq i' j'
        simp only [S, Matrix.of_apply] at hij
        simp only [d, w, Fin.cons_zero, Fin.cons_succ, u₀]
        rw [← hij]
        field_simp [hg0.ne']
        ring
    -- Transform back via `G = (UinvQ)ᵀ * G' * UinvQ`.
    let u : Fin (n + 1) → Fin (n + 1) → ℚ := fun l i ↦ ∑ r : Fin (n + 1), UinvQ r i * w l r
    have hw_den : ∀ l r, p.Coprime (w l r).den :=
      Fin.cases hu₀_den fun l ↦ Fin.cases (by change p.Coprime (0 : ℚ).den; simp) (hu'_den l)
    refine ⟨d, u, Fin.cases hg0 hd', Fin.cases (hG'_den 0 0) hd'_den, fun l i ↦ ?_, fun i j ↦ ?_⟩
    · exact coprime_den_sum fun r _ ↦ coprime_den_mul
        (by
          show p.Coprime ((Uinv r i : ℚ)).den
          rw [Rat.den_intCast]
          exact Nat.coprime_one_right p) (hw_den l r)
    · have hG_back : G = UinvQ.transpose * G' * UinvQ := by
        calc G = 1 * G * 1 := by simp
          _ = (UQ * UinvQ).transpose * G * (UQ * UinvQ) := by
              rw [hUQ_mul, Matrix.transpose_one]
          _ = (UinvQ.transpose * UQ.transpose) * G * (UQ * UinvQ) := by
              rw [Matrix.transpose_mul]
          _ = UinvQ.transpose * G' * UinvQ := by simp [G', Matrix.mul_assoc]
      calc G i j = (UinvQ.transpose * G' * UinvQ) i j := congrFun (congrFun hG_back i) j
        _ = ∑ s : Fin (n + 1), (∑ r : Fin (n + 1), UinvQ r i * G' r s) * UinvQ s j := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ s : Fin (n + 1), ∑ r : Fin (n + 1), ∑ l : Fin (n + 1),
              UinvQ r i * (d l * w l r * w l s) * UinvQ s j := by
            refine sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul]
            refine sum_congr rfl fun r _ ↦ ?_
            rw [hG'_decomp r s, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ l : Fin (n + 1), d l * (∑ r : Fin (n + 1), UinvQ r i * w l r) *
              (∑ s : Fin (n + 1), UinvQ s j * w l s) := by
            rw [Finset.sum_comm]
            calc ∑ r, ∑ s, ∑ l, UinvQ r i * (d l * w l r * w l s) * UinvQ s j
                = ∑ r, ∑ l, ∑ s, UinvQ r i * (d l * w l r * w l s) * UinvQ s j :=
                  sum_congr rfl fun r _ ↦ Finset.sum_comm
              _ = ∑ l, ∑ r, ∑ s, UinvQ r i * (d l * w l r * w l s) * UinvQ s j :=
                  Finset.sum_comm
              _ = _ := by
                  refine sum_congr rfl fun l _ ↦ ?_
                  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                  refine sum_congr rfl fun r _ ↦ ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  exact sum_congr rfl fun s _ ↦ by ring
        _ = ∑ l : Fin (n + 1), d l * u l i * u l j := rfl

/-- For any totally real number field `k` and any odd prime `p` not dividing `NumberField.discr k`,
there is an integral tight frame `w : Fin n_k → 𝓞 k` with positive integer multiplicities `c` and
positive integer frame bound `L` **coprime to `p`** (`p.Coprime L`). -/
lemma exists_totallyReal_frame_coprime
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) :
    ∃ (w : Fin (Module.finrank ℚ k) → 𝓞 k)
      (c : Fin (Module.finrank ℚ k) → ℕ) (L : ℕ),
      0 < L ∧ p.Coprime L ∧ (∀ i, 0 < c i) ∧
      ∀ σ τ : InfinitePlace k,
        ∑ i, (c i : ℝ) * (σ.embedding (w i : k)).re * (τ.embedding (w i : k)).re =
          if σ = τ then (L : ℝ) else 0 := by
  classical
  suffices ∀ (n : ℕ) (hn : n = Module.finrank ℚ k),
      ∃ (w : Fin n → 𝓞 k) (c : Fin n → ℕ) (L : ℕ),
        0 < L ∧ p.Coprime L ∧ (∀ i, 0 < c i) ∧
        ∀ σ τ : InfinitePlace k,
          ∑ i, (c i : ℝ) * (σ.embedding (w i : k)).re * (τ.embedding (w i : k)).re =
            if σ = τ then (L : ℝ) else 0 from
    this (Module.finrank ℚ k) rfl
  intro n hn
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) = n := by
    have h1 := Module.finrank_eq_card_basis (NumberField.integralBasis k)
    omega
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 k) ≃ Fin n :=
    (Fintype.equivFin _).trans (finCongr hcard_idx)
  let bInt : Module.Basis (Fin n) ℤ (𝓞 k) := (NumberField.RingOfIntegers.basis k).reindex eIdx
  let b : Module.Basis (Fin n) ℚ k := (NumberField.integralBasis k).reindex eIdx
  have hb_coe (i : Fin n) : b i = (bInt i : k) := by
    simp [b, bInt, NumberField.integralBasis_apply]
  let B : Matrix (InfinitePlace k) (Fin n) ℝ := Matrix.of fun σ i ↦ (σ.embedding (b i)).re
  let H : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j ↦ Algebra.trace ℚ k (b i * b j)
  let G : Matrix (Fin n) (Fin n) ℚ := H⁻¹
  obtain ⟨-, -, -, -, -, -, hHG, -, hG_symm, hG_pos, hBGB⟩ :=
    totallyReal_gram_inv hn b
  have hH_eq_traceMatrix : H = Algebra.traceMatrix ℚ b := by
    ext i j
    simp [H, Algebra.traceMatrix, Algebra.traceForm_apply]
  have hH_int (i j : Fin n) : ∃ z : ℤ, H i j = (z : ℚ) := by
    have hint : IsIntegral ℤ (Algebra.trace ℚ k (b i * b j)) :=
      Algebra.isIntegral_trace (IsIntegral.mul (by rw [hb_coe]; exact (bInt i).2)
        (by rw [hb_coe]; exact (bInt j).2))
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    exact ⟨z, hz.symm⟩
  have hH_den (i j : Fin n) : p.Coprime (H i j).den := by
    obtain ⟨z, hz⟩ := hH_int i j
    simp [hz]
  have hH_det_eq : H.det = (NumberField.discr k : ℚ) := by
    rw [hH_eq_traceMatrix, ← Algebra.discr_def]
    have h1 : Algebra.discr ℚ b = Algebra.discr ℚ (NumberField.integralBasis k) := by
      simp [b, Algebra.discr_reindex]
    rw [h1]
    change Algebra.discr ℚ (NumberField.integralBasis k) =
      algebraMap ℤ ℚ (Algebra.discr ℤ (NumberField.RingOfIntegers.basis k))
    rw [← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) k
      (NumberField.RingOfIntegers.basis k)]
    rfl
  have hH_det_mod : ratMod p H.det ≠ 0 := by
    rw [hH_det_eq, ratMod_intCast]
    intro h0
    exact hp_discr ((ZMod.intCast_zmod_eq_zero_iff_dvd (NumberField.discr k) p).1 h0)
  have hG_den (i j : Fin n) : p.Coprime (G i j).den := by
    have hG_eq : G = H.det⁻¹ • H.adjugate := by
      dsimp only [G]
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hG_eq, Matrix.smul_apply, smul_eq_mul]
    refine coprime_den_mul (coprime_den_inv (coprime_den_det hH_den) hH_det_mod) ?_
    rw [Matrix.adjugate_apply]
    refine coprime_den_det fun r s ↦ ?_
    by_cases hr : r = j
    · subst hr
      by_cases hs : s = i <;> simp [Matrix.updateRow_apply, hs]
    · simpa [Matrix.updateRow_apply, hr] using hH_den r s
  have hG_det_mod : ratMod p G.det ≠ 0 := by
    have hmul : H.det * G.det = 1 := by rw [← Matrix.det_mul, hHG, Matrix.det_one]
    intro h0
    have h1 := ratMod_mul (coprime_den_det hH_den) (coprime_den_det hG_den)
    rw [hmul, h0, mul_zero, show ratMod p 1 = 1 by simp [ratMod]] at h1
    exact one_ne_zero h1
  obtain ⟨d, u, hd, hd_den, hu_den, hG_eq⟩ :=
    exists_rat_posDef_sum_rankOne_coprime hp2 hG_symm hG_pos hG_den hG_det_mod
  -- Clear denominators of each `u l` using `m l = ∏ i, (u l i).den`, which is coprime to `p`.
  let m : Fin n → ℕ := fun l ↦ ∏ i : Fin n, (u l i).den
  have hm_pos (l : Fin n) : 0 < m l := Finset.prod_pos fun i _ ↦ (u l i).pos
  have hm_cop (l : Fin n) : p.Coprime (m l) := Nat.Coprime.prod_right fun i _ ↦ hu_den l i
  have h_coeff_int (l i : Fin n) : ∃ z : ℤ, (z : ℚ) = (m l : ℚ) * u l i := by
    have hdvd : (u l i).den ∣ m l := Finset.dvd_prod_of_mem _ (mem_univ i)
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨(r : ℤ) * (u l i).num, ?_⟩
    have hden_ne : ((u l i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (u l i).den_nz
    calc (((r : ℤ) * (u l i).num : ℤ) : ℚ)
        = (r : ℚ) * (u l i).num := by push_cast; rfl
      _ = ((u l i).den : ℚ) * (r : ℚ) * ((u l i).num / ((u l i).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (m l : ℚ) * u l i := by rw [← Nat.cast_mul, ← hr, Rat.num_div_den]
  choose coeff hcoeff using h_coeff_int
  let a : Fin n → 𝓞 k := fun l ↦ ∑ i : Fin n, coeff l i • bInt i
  have ha_eq (l : Fin n) : (a l : k) = (m l : k) * ∑ i : Fin n, u l i • b i := by
    change algebraMap (𝓞 k) k (∑ i : Fin n, coeff l i • bInt i) = _
    rw [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, ← RingOfIntegers.coe_eq_algebraMap, ← hb_coe i,
      Algebra.smul_def, ← mul_assoc]
    congr 1
    have h1 := congrArg (Rat.cast (K := k)) (hcoeff l i)
    simpa [eq_ratCast] using h1
  let q : Fin n → ℚ := fun l ↦ d l / ((m l : ℚ) ^ 2)
  have hq_pos (l : Fin n) : 0 < q l := div_pos (hd l) (sq_pos_of_pos (Nat.cast_pos.2 (hm_pos l)))
  have hq_den (l : Fin n) : p.Coprime (q l).den := by
    have hm_sq : p.Coprime ((m l : ℚ) ^ 2).num.natAbs := by
      have : ((m l : ℚ) ^ 2).num.natAbs = m l ^ 2 := by
        rw [← Nat.cast_pow, Rat.num_natCast, Int.natAbs_natCast]
      rw [this]
      exact (hm_cop l).pow_right 2
    have hmod_ne : ratMod p ((m l : ℚ) ^ 2) ≠ 0 := by
      intro h0
      have hdvd := (ratMod_eq_zero_iff (by rw [← Nat.cast_pow]; simp)).1 h0
      rw [← Nat.cast_pow, Rat.num_natCast, Int.natCast_dvd_natCast] at hdvd
      exact hp.out.ne_one (Nat.eq_one_of_dvd_one
        (((hm_cop l).pow_right 2) ▸ Nat.dvd_gcd dvd_rfl hdvd))
    exact coprime_den_mul (hd_den l) (coprime_den_inv (by rw [← Nat.cast_pow]; simp) hmod_ne)
  let L : ℕ := ∏ l : Fin n, (q l).den
  have hL_pos : 0 < L := Finset.prod_pos fun l _ ↦ (q l).pos
  have hL_cop : p.Coprime L := Nat.Coprime.prod_right fun l _ ↦ hq_den l
  have h_c_exists (l : Fin n) : ∃ c : ℕ, 0 < c ∧ (c : ℚ) = (L : ℚ) * q l := by
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun j : Fin n ↦ (q j).den) (mem_univ l)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr; omega
    have hnum_pos : 0 < (q l).num := Rat.num_pos.2 (hq_pos l)
    have hnum_nat_pos : 0 < (q l).num.toNat := by
      have := Int.toNat_of_nonneg hnum_pos.le; omega
    refine ⟨r * (q l).num.toNat, Nat.mul_pos hr_pos hnum_nat_pos, ?_⟩
    have hnum_eq : ((q l).num.toNat : ℚ) = (q l).num := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    have hden_ne : ((q l).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q l).den_nz
    calc ((r * (q l).num.toNat : ℕ) : ℚ)
        = (r : ℚ) * (q l).num := by rw [Nat.cast_mul, hnum_eq]
      _ = ((q l).den : ℚ) * (r : ℚ) * ((q l).num / ((q l).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (L : ℚ) * q l := by rw [← Nat.cast_mul, ← hr, Rat.num_div_den]
  choose c hc_pos hc_eq using h_c_exists
  refine ⟨a, c, L, hL_pos, hL_cop, hc_pos, fun σ τ ↦ ?_⟩
  have h_w_frame :
      ∑ l : Fin n, (d l : ℝ) * (σ.embedding (∑ i, u l i • b i)).re *
          (τ.embedding (∑ i, u l i • b i)).re =
        if σ = τ then 1 else 0 := by
    have h_entry (l : Fin n) (ρ : InfinitePlace k) :
        (ρ.embedding (∑ i, u l i • b i)).re = ∑ i, (u l i : ℝ) * B ρ i := by
      simp only [map_sum, Complex.re_sum, B, Matrix.of_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast,
        Complex.re_ofReal_mul]
    have h_rhs : (B * G.map (algebraMap ℚ ℝ) * B.transpose) σ τ = if σ = τ then 1 else 0 := by
      rw [hBGB, Matrix.one_apply]
    rw [← h_rhs]
    simp only [h_entry, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, eq_ratCast]
    calc ∑ l : Fin n, (d l : ℝ) * (∑ i, (u l i : ℝ) * B σ i) * (∑ j, (u l j : ℝ) * B τ j)
        = ∑ l, ∑ i, ∑ j, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ) * B σ i * B τ j := by
          refine sum_congr rfl fun l _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i, ∑ j, (∑ l, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ)) * B σ i * B τ j := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ j, (∑ i, B σ i * (G i j : ℝ)) * B τ j := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          have hGij : (G i j : ℝ) = ∑ l, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ) := by
            simpa [Rat.cast_sum, Rat.cast_mul] using congrArg (Rat.cast (K := ℝ)) (hG_eq i j)
          rw [hGij]
          ring
  have h_term (l : Fin n) :
      (c l : ℝ) * (σ.embedding (a l : k)).re * (τ.embedding (a l : k)).re =
        (L : ℝ) * ((d l : ℝ) * (σ.embedding (∑ i, u l i • b i)).re *
          (τ.embedding (∑ i, u l i • b i)).re) := by
    have hc_r : (c l : ℝ) = (L : ℝ) * (d l : ℝ) / ((m l : ℝ) ^ 2) := by
      have := congrArg (Rat.cast (K := ℝ)) (hc_eq l)
      simpa [q, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, mul_div_assoc] using this
    have hm_ne : (m l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm_pos l).ne'
    have h_emb (ρ : InfinitePlace k) :
        (ρ.embedding (a l : k)).re = (m l : ℝ) * (ρ.embedding (∑ i, u l i • b i)).re := by
      rw [ha_eq l, map_mul, map_natCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [h_emb σ, h_emb τ, hc_r]
    field_simp [hm_ne]
  simp_rw [h_term, ← Finset.mul_sum, h_w_frame]
  split_ifs <;> simp

end TotallyRealFrames

/-!
## Stage-2 Target 5(b) commutator theorem: `F ∩ ℚ^ab = k ∩ ℚ^ab` for `F = k(√d₀)`

For any number field `k` with `[k : ℚ] > 1`, any `d₀ : 𝓞 k` whose norm has odd prime absolute value
`P = (Algebra.norm ℤ d₀).natAbs` not dividing `NumberField.discr k`, and any quadratic extension
`F / k` generated by `α : F` with `α ^ 2 = algebraMap k F d₀` (in particular the Stage-2 intrinsic
CM host `F = k(√−δ)` with `d₀ = -δ` and `Nm(δ) = P ∤ discr k`), adjoining `α` introduces no new
abelian subextension over `ℚ`: `abelianSubfield F = (abelianSubfield k).map ...` and
`abelianConductor F = abelianConductor k`.
-/

section AbelianSubfieldCommutator

open IsDedekindDomain HeightOneSpectrum NumberField

/-- **Stage-2 Target 5(b) abelian-subfield commutator theorem (`erh-5` Page 1 §2).**
Let `k` be a number field with `[k : ℚ] > 1`, let `d₀ : 𝓞 k` have odd prime norm
`P = (Algebra.norm ℤ d₀).natAbs` not dividing `NumberField.discr k`, and let `F / k` be a
quadratic extension with an element `α : F` satisfying `α ^ 2 = algebraMap k F (d₀ : k)`. Then
`F ∩ ℚ^ab = k ∩ ℚ^ab`, i.e. `abelianSubfield F` is the image of `abelianSubfield k` under
`k →ₐ[ℚ] F`. -/
theorem abelianSubfield_eq_map_of_sq_eq_primeNorm
    {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_deg : 1 < Module.finrank ℚ k) (hF_deg : Module.finrank k F = 2)
    {d₀ : 𝓞 k} {P : ℕ} (hP : P.Prime) (hP_odd : P ≠ 2)
    (hP_ndvd : ¬(P : ℤ) ∣ NumberField.discr k)
    (h_norm : (Algebra.norm ℤ d₀).natAbs = P)
    {α : F} (hα : α ^ 2 = algebraMap k F (d₀ : k)) :
    abelianSubfield F = (abelianSubfield k).map (IsScalarTower.toAlgHom ℚ k F) := by
  have : Fact P.Prime := ⟨hP⟩
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    have : P = 0 := by simpa [h0] using h_norm.symm
    exact hP.ne_zero this
  have hα_ne : α ≠ 0 := by
    intro h0
    have : algebraMap k F (d₀ : k) = 0 := by simpa [h0] using hα.symm
    exact hd₀_ne (Subtype.ext ((map_eq_zero_iff (algebraMap k F) (algebraMap k F).injective).1 this))
  -- Step 1: `I₀ = (d₀)` has prime norm `P`, so `I₀` is a prime ideal `v₀ : FinPlace k` above `P`.
  let I₀ : Ideal (𝓞 k) := Ideal.span ({d₀} : Set (𝓞 k))
  have hI₀_norm : Ideal.absNorm I₀ = P := by
    rw [Ideal.absNorm_span_singleton, h_norm]
  have hI₀_ne_bot : I₀ ≠ ⊥ := by
    intro hbot
    exact hd₀_ne ((Ideal.span_singleton_eq_bot).1 hbot)
  have hI₀_ne_top : I₀ ≠ ⊤ := by
    intro htop
    rw [htop, Ideal.absNorm_top] at hI₀_norm
    exact hP.ne_one hI₀_norm.symm
  have hI₀_prime : I₀.IsPrime := by
    obtain ⟨𝔭, h𝔭_max, hI₀_le⟩ := Ideal.exists_le_maximal I₀ hI₀_ne_top
    have h𝔭_dvd : 𝔭 ∣ I₀ := Ideal.dvd_iff_le.2 hI₀_le
    obtain ⟨J, hJ⟩ := h𝔭_dvd
    have h_mul : Ideal.absNorm 𝔭 * Ideal.absNorm J = P := by
      rw [← map_mul, ← hJ, hI₀_norm]
    have h𝔭_gt : 1 < Ideal.absNorm 𝔭 := by
      have hne : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.1 h1)
      have hpos : 0 < Ideal.absNorm 𝔭 :=
        Nat.pos_of_ne_zero fun h0 ↦ hP.ne_zero (by rw [← h_mul, h0, zero_mul])
      omega
    have hJ_one : Ideal.absNorm J = 1 := by
      rcases (Nat.dvd_prime hP).1 ⟨Ideal.absNorm J, h_mul.symm⟩ with h1 | hEq
      · omega
      · exact Nat.eq_of_mul_eq_mul_left hP.pos (by simpa [hEq] using h_mul)
    have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.1 hJ_one
    have hEq : I₀ = 𝔭 := by rw [hJ, hJ_top, Ideal.mul_top]
    rw [hEq]
    exact h𝔭_max.isPrime
  let v₀ : FinPlace k := ⟨I₀, hI₀_prime, hI₀_ne_bot⟩
  have hP_mem_v₀ : (P : 𝓞 k) ∈ v₀.asIdeal := by
    have hcard : Nat.card (𝓞 k ⧸ v₀.asIdeal) = P := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact hI₀_norm
    have hfin : Finite (𝓞 k ⧸ v₀.asIdeal) := Nat.finite_of_card_ne_zero (hcard.symm ▸ hP.ne_zero)
    let _ := Fintype.ofFinite (𝓞 k ⧸ v₀.asIdeal)
    have hzero : (P : 𝓞 k ⧸ v₀.asIdeal) = 0 := by
      rw [← nsmul_one, ← hcard, Nat.card_eq_fintype_card, card_nsmul_eq_zero]
    rwa [← map_natCast (Ideal.Quotient.mk v₀.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at hzero
  have hP_not_sq_v₀ : (P : 𝓞 k) ∉ v₀.asIdeal ^ 2 :=
    natCast_notMem_sq_of_not_dvd_discr hP_ndvd v₀
  obtain ⟨u, hu_eq⟩ : d₀ ∣ (P : 𝓞 k) := Ideal.mem_span_singleton.1 hP_mem_v₀
  have hu_not_v₀ : u ∉ v₀.asIdeal := by
    intro hu_mem
    apply hP_not_sq_v₀
    rw [hu_eq, sq]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hu_mem
  -- Step 2: `α ∉ k`, so `{1, α}` spans `F` over `k`, and `α ∈ 𝓞 F`.
  have hα_not_mem_k : ∀ a : k, algebraMap k F a ≠ α := by
    intro a ha
    have ha_sq : a ^ 2 = (d₀ : k) := (algebraMap k F).injective (by rw [map_pow, ha, hα])
    have ha_int : IsIntegral ℤ a := IsIntegral.of_pow two_pos (ha_sq.symm ▸ d₀.2)
    let aInt : 𝓞 k := ⟨a, ha_int⟩
    have haInt_sq : aInt ^ 2 = d₀ := Subtype.ext ha_sq
    have haInt_mem : aInt ∈ v₀.asIdeal :=
      v₀.isPrime.mem_of_pow_mem 2 (haInt_sq.symm ▸ (Ideal.subset_span rfl : d₀ ∈ v₀.asIdeal))
    have hd₀_sq : d₀ ∈ v₀.asIdeal ^ 2 := by
      rw [← haInt_sq, sq, sq]
      exact Ideal.mul_mem_mul haInt_mem haInt_mem
    have hP_sq : (P : 𝓞 k) ∈ v₀.asIdeal ^ 2 := by
      rw [hu_eq]
      exact Ideal.mul_mem_right u _ hd₀_sq
    exact hP_not_sq_v₀ hP_sq
  have h_span_F : ∀ y : F, ∃ a b : k, y = algebraMap k F a + algebraMap k F b * α := by
    have hli : LinearIndependent k ![((1 : F)), α] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • (1 : F) + g 1 • α = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have h_eq : algebraMap k F (-(g 0 / g 1)) = α := by
          have h1' : algebraMap k F (g 1) ≠ 0 := by
            simpa [map_eq_zero_iff] using h1
          have hsm : algebraMap k F (g 0) + algebraMap k F (g 1) * α = 0 := by
            simpa [Algebra.smul_def] using hsum
          rw [map_neg, map_div₀]
          field_simp [h1']
          linear_combination -hsm
        exact hα_not_mem_k _ h_eq
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hsum
        exact (map_eq_zero_iff (algebraMap k F) (algebraMap k F).injective).1 hsum
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    have hbasis : Submodule.span k (Set.range ![((1 : F)), α]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hF_deg])
    intro y
    have hy : y ∈ Submodule.span k (Set.range ![((1 : F)), α]) := hbasis ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    refine ⟨c 0, c 1, ?_⟩
    simpa [Fin.sum_univ_two, Algebra.smul_def] using hc.symm
  have hα_int : IsIntegral ℤ α :=
    IsIntegral.of_pow two_pos (hα.symm ▸ d₀.2.map (algebraMap k F).toIntAlgHom)
  let αInt : 𝓞 F := ⟨α, hα_int⟩
  -- Step 3: Embed `F ↪ Ω`, construct a place `A` of `Ω` above `v₀` (and `w'` of `L' ≃ F`).
  let φ : F →ₐ[ℚ] Ω := (Ω.fieldEmb F).toRatAlgHom
  let φ₀ : k →ₐ[ℚ] Ω := φ.comp (IsScalarTower.toAlgHom ℚ k F)
  let E' : IntermediateField ℚ Ω := φ.fieldRange
  have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  let U : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
  have hU_open : Fact U.IsOpen := ⟨E'.fixingSubgroup_isOpen⟩
  let L' : IntermediateField ℚ Ω := fixedFieldOf U
  have hL'_eq : L' = E' := fixedFieldOf_fixingSubgroup E'
  let eEquiv : F ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofInjectiveField φ).trans (IntermediateField.equivOfEq hL'_eq.symm)
  have : FiniteDimensional ℚ L' := eEquiv.toLinearEquiv.finiteDimensional
  have : NumberField L' := {}
  let ringEquiv : 𝓞 F ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
  let kE' : IntermediateField ℚ Ω := φ₀.fieldRange
  have : FiniteDimensional ℚ kE' := (AlgEquiv.ofInjectiveField φ₀).toLinearEquiv.finiteDimensional
  let Uk : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (kE' : Set Ω)
  have hUk_open : Fact Uk.IsOpen := ⟨kE'.fixingSubgroup_isOpen⟩
  let k' : IntermediateField ℚ Ω := fixedFieldOf Uk
  have hk'_eq : k' = kE' := fixedFieldOf_fixingSubgroup kE'
  let ekEquiv : k ≃ₐ[ℚ] k' :=
    (AlgEquiv.ofInjectiveField φ₀).trans (IntermediateField.equivOfEq hk'_eq.symm)
  have : FiniteDimensional ℚ k' := ekEquiv.toLinearEquiv.finiteDimensional
  have : NumberField k' := {}
  let ringEquivK : 𝓞 k ≃+* 𝓞 k' := NumberField.RingOfIntegers.mapRingEquiv ekEquiv.toRingEquiv
  let v₀'Ideal : Ideal (𝓞 k') := v₀.asIdeal.comap ringEquivK.symm.toRingHom
  have hv₀'_ne_bot : v₀'Ideal ≠ ⊥ := by
    intro h_bot
    apply v₀.ne_bot
    have h_eq : v₀.asIdeal = v₀'Ideal.comap ringEquivK.toRingHom := by ext y; simp [v₀'Ideal]
    rw [h_eq, h_bot]
    exact Ideal.comap_bot_of_injective ringEquivK.toRingHom ringEquivK.injective
  let v₀' : FinPlace k' := ⟨v₀'Ideal, Ideal.IsPrime.comap ringEquivK.symm.toRingHom, hv₀'_ne_bot⟩
  let A : ClosurePlace := placeOver v₀'
  have hv₀' : IsPlaceOver A v₀' := v₀'.isPlaceOver_placeOver
  have hP_mem_v₀' : (P : 𝓞 k') ∈ v₀'.asIdeal := by
    change ringEquivK.symm (P : 𝓞 k') ∈ v₀.asIdeal
    simpa using hP_mem_v₀
  have hA_P : A P < 1 := hv₀'.valuation_natCast_lt_one_iff.mpr hP_mem_v₀'
  have hA_rat : IsPlaceOver A (ratPlace hP) := isPlaceOver_ratPlace_of_valuation_lt_one hP hA_P
  obtain ⟨w', hw', -⟩ : ∃ w' : FinPlace L', IsPlaceOver A w' ∧ w'.below ℚ = ratPlace hP :=
    hA_rat.exists_above (L := L')
  -- Helper: `eEquiv` and `ekEquiv` agree with `φ` and `φ₀` in `Ω`.
  have heEquiv_val (x : F) : (eEquiv x : Ω) = φ x := rfl
  have hekEquiv_val (x : k) : (ekEquiv x : Ω) = φ₀ x := rfl
  -- Step 4: `A.valuation (φ₀ d₀) = A.valuation P` and `(P : 𝓞 L') ∈ w'.asIdeal ^ 2`.
  have hA_u_one : A.valuation (φ₀ (u : k)) = 1 := by
    have hu'_not : ringEquivK u ∉ v₀'.asIdeal := by
      change ringEquivK.symm (ringEquivK u) ∉ v₀.asIdeal
      simpa using hu_not_v₀
    have hval_u : A.valuation ((ringEquivK u : 𝓞 k') : Ω) = 1 := by
      have hle : A.valuation ((ringEquivK u : 𝓞 k') : Ω) ≤ 1 :=
        (A.valuation_le_one_iff _).mpr (Subring.isIntegrallyClosedIn_iff.mp inferInstance
          ((ringEquivK u).2.map (algebraMap k' Ω).toIntAlgHom).tower_top)
      have hnot_lt : ¬A.valuation ((ringEquivK u : 𝓞 k') : Ω) < 1 :=
        fun hlt ↦ hu'_not ((hv₀' (ringEquivK u)).1 hlt)
      exact le_antisymm hle (not_lt.1 hnot_lt)
    have hcoe : ((ringEquivK u : 𝓞 k') : Ω) = φ₀ (u : k) := by
      change (ekEquiv (u : k) : Ω) = φ₀ (u : k)
      exact hekEquiv_val (u : k)
    rwa [hcoe] at hval_u
  have hA_d₀_eq_P : A.valuation (φ₀ (d₀ : k)) = A.valuation (P : Ω) := by
    have hP_eq : (P : Ω) = φ₀ (d₀ : k) * φ₀ (u : k) := by
      have h1 : (P : k) = (d₀ : k) * (u : k) := by
        exact_mod_cast congrArg ((↑) : 𝓞 k → k) hu_eq
      rw [← map_mul, ← h1, map_natCast]
    rw [hP_eq, map_mul, hA_u_one, mul_one]
  have hP_mem_w'_sq : (P : 𝓞 L') ∈ w'.asIdeal ^ 2 := by
    have hα'_val : A.valuation ((ringEquiv αInt : 𝓞 L') : Ω) < 1 := by
      have hcoe : ((ringEquiv αInt : 𝓞 L') : Ω) = φ α := heEquiv_val α
      rw [hcoe]
      have hsq : A.valuation (φ α) ^ 2 = A.valuation (P : Ω) := by
        rw [← map_pow, ← map_pow, hα, ← hA_d₀_eq_P]; rfl
      by_contra h_ge
      have h1 : 1 ≤ A.valuation (φ α) := not_lt.1 h_ge
      have hsq1 : 1 ≤ A.valuation (φ α) ^ 2 := by
        rw [sq]
        simpa only [one_mul] using mul_le_mul' h1 h1
      exact not_lt_of_ge (hsq ▸ hsq1) hA_P
    have hα'_mem : ringEquiv αInt ∈ w'.asIdeal := (hw' (ringEquiv αInt)).1 hα'_val
    have hP_eq' : (P : 𝓞 L') = ringEquiv αInt ^ 2 * ringEquiv (algebraMap (𝓞 k) (𝓞 F) u) := by
      apply ringEquiv.symm.injective
      rw [map_natCast, map_mul, map_pow, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      apply Subtype.ext
      have h1 : (P : k) = (d₀ : k) * (u : k) := by
        exact_mod_cast congrArg ((↑) : 𝓞 k → k) hu_eq
      have h2 := congrArg (algebraMap k F) h1
      change (P : F) = α ^ 2 * algebraMap k F (u : k)
      rw [hα]
      simpa [map_natCast, map_mul] using h2
    rw [hP_eq', sq, sq]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hα'_mem hα'_mem)
  -- Step 5: `w'` is ramified over `ℚ`, so some `τ ∈ inertiaGroup Gal(Ω/ℚ) A` satisfies `τ (φ α) = -φ α`.
  have h_e_ne_one : w'.asIdeal.ramificationIdx (𝓞 ℚ) ≠ 1 := by
    intro he_one
    have h_below : ratPlace hP = w'.below ℚ := hA_rat.unique hw'.isPlaceOver_below
    have : w'.asIdeal.LiesOver (ratPlace hP).asIdeal := by rw [h_below]; exact ⟨rfl⟩
    have h_le : w'.intValuation (P : 𝓞 L') ≤ WithZero.exp (-(2 : ℤ)) :=
      (w'.intValuation_le_pow_iff_mem (P : 𝓞 L') 2).mpr hP_mem_w'_sq
    have h_val : w'.intValuation (P : 𝓞 L') = WithZero.exp (-1) := by
      have h1 : w'.valuation L' (algebraMap ℚ L' (P : ℚ)) =
          ((ratPlace hP).valuation ℚ (P : ℚ)) ^ w'.asIdeal.ramificationIdx (𝓞 ℚ) := by
        simpa [h_below] using ((ratPlace hP).valuation_liesOver L' w' (P : ℚ)).symm
      rw [he_one, pow_one, valuation_ratPlace hP] at h1
      rw [← w'.valuation_of_algebraMap (K := L') (P : 𝓞 L')]
      simpa using h1
    rw [h_val, WithZero.exp_le_exp] at h_le
    omega
  have h_not_le : ¬inertiaGroup Gal(Ω/ℚ) A ≤ U := fun hle ↦
    h_e_ne_one (hA_rat.ramificationIdx_eq_one_of_inertiaGroup_le U hw' hle)
  rw [IsConcreteLE.not_le_iff_exists] at h_not_le
  obtain ⟨τ, hτ_mem, hτ_not_U⟩ := h_not_le
  have hτ_fix_k : ∀ (ψ : k →+* Ω) (x : k), τ (ψ x) = ψ x := fun ψ x ↦
    apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hA_P hP_ndvd ψ hτ_mem x
  have hτ_inv_fix_k : ∀ (ψ : k →+* Ω) (x : k), τ⁻¹ (ψ x) = ψ x := fun ψ x ↦
    apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hA_P hP_ndvd ψ
      ((inertiaGroup Gal(Ω/ℚ) A).inv_mem hτ_mem) x
  have hτ_α_ne : τ (φ α) ≠ φ α := by
    intro hfix
    apply hτ_not_U
    rw [_root_.mem_fixingSubgroup_iff]
    rintro z ⟨y, rfl⟩
    obtain ⟨a, b, rfl⟩ := h_span_F y
    have ha : τ (φ₀ a) = φ₀ a := hτ_fix_k φ₀.toRingHom a
    have hb : τ (φ₀ b) = φ₀ b := hτ_fix_k φ₀.toRingHom b
    change τ (φ (algebraMap k F a + algebraMap k F b * α)) =
      φ (algebraMap k F a + algebraMap k F b * α)
    simp only [map_add, map_mul]
    change τ (φ₀ a) + τ (φ₀ b) * τ (φ α) = φ₀ a + φ₀ b * φ α
    rw [ha, hb, hfix]
  have hτ_α : τ (φ α) = -φ α := by
    have hsq : τ (φ α) ^ 2 = (φ α) ^ 2 := by
      rw [← map_pow, ← map_pow, hα]
      exact hτ_fix_k φ₀.toRingHom (d₀ : k)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
    · exact absurd hpos hτ_α_ne
    · exact hneg
  have hτ_inv_α : τ⁻¹ (φ α) = -φ α := by
    have h1 : τ⁻¹ (τ (φ α)) = τ⁻¹ (-φ α) := congrArg (fun z ↦ τ⁻¹ z) hτ_α
    have h2 : τ⁻¹ (τ (φ α)) = φ α := τ.symm_apply_apply (φ α)
    rw [h2, map_neg] at h1
    exact neg_eq_iff_eq_neg.1 h1.symm
  -- Step 6: Since `[k : ℚ] > 1`, pick `σ : k →ₐ[ℚ] Ω` with `σ ≠ φ₀`; `A.valuation (σ d₀) = 1`.
  have hcard_emb : 1 < Fintype.card (k →ₐ[ℚ] Ω) := by
    rw [AlgHom.card ℚ k Ω]
    exact h_deg
  obtain ⟨σ, hσ_ne⟩ : ∃ σ : k →ₐ[ℚ] Ω, σ ≠ φ₀ := by
    by_contra h_all
    push Not at h_all
    have hsub : Subsingleton (k →ₐ[ℚ] Ω) := ⟨fun a b ↦ (h_all a).trans (h_all b).symm⟩
    have hle : Fintype.card (k →ₐ[ℚ] Ω) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    omega
  have hA_σd₀_one : A.valuation (σ (d₀ : k)) = 1 := by
    have hprod_emb : algebraMap ℚ Ω (Algebra.norm ℚ (d₀ : k)) = ∏ ψ : k →ₐ[ℚ] Ω, ψ (d₀ : k) :=
      Algebra.norm_eq_prod_embeddings ℚ Ω (d₀ : k)
    have hnorm_rat : Algebra.norm ℚ (d₀ : k) = (Algebra.norm ℤ d₀ : ℚ) :=
      (Algebra.coe_norm_int d₀).symm
    have hval_norm : A.valuation (algebraMap ℚ Ω (Algebra.norm ℚ (d₀ : k))) = A.valuation (P : Ω) := by
      rw [hnorm_rat, map_intCast]
      rcases Int.natAbs_eq (Algebra.norm ℤ d₀) with hpos | hneg
      · rw [h_norm] at hpos
        rw [hpos, Int.cast_natCast]
      · rw [h_norm] at hneg
        rw [hneg, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
    have hval_prod : ∏ ψ : k →ₐ[ℚ] Ω, A.valuation (ψ (d₀ : k)) = A.valuation (φ₀ (d₀ : k)) := by
      rw [hA_d₀_eq_P, ← hval_norm, hprod_emb, map_prod]
    have hval_le_one : ∀ ψ : k →ₐ[ℚ] Ω, A.valuation (ψ (d₀ : k)) ≤ 1 := fun ψ ↦
      (A.valuation_le_one_iff _).mpr (Subring.isIntegrallyClosedIn_iff.mp inferInstance
        (d₀.2.map ψ.toRingHom.toIntAlgHom).tower_top)
    have hφ₀_ne_zero : A.valuation (φ₀ (d₀ : k)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact map_ne_zero_of_mem_nonZeroDivisors _ φ₀.injective
        (mem_nonZeroDivisors_of_ne_zero (Subtype.coe_ne_coe.2 hd₀_ne))
    have hprod_erase : ∏ ψ ∈ Finset.univ.erase φ₀, A.valuation (ψ (d₀ : k)) = 1 := by
      have hsplit := Finset.mul_prod_erase Finset.univ (fun ψ : k →ₐ[ℚ] Ω ↦ A.valuation (ψ (d₀ : k)))
        (Finset.mem_univ φ₀)
      rw [hval_prod] at hsplit
      exact mul_left_cancel₀ hφ₀_ne_zero (by simpa using hsplit)
    have hle_rest : ∏ ψ ∈ (Finset.univ.erase φ₀).erase σ, A.valuation (ψ (d₀ : k)) ≤ 1 :=
      Finset.prod_le_one fun ψ _ ↦ hval_le_one ψ
    have hσ_mem : σ ∈ Finset.univ.erase φ₀ := Finset.mem_erase.2 ⟨hσ_ne, Finset.mem_univ σ⟩
    have hsplit2 := Finset.mul_prod_erase (Finset.univ.erase φ₀)
      (fun ψ : k →ₐ[ℚ] Ω ↦ A.valuation (ψ (d₀ : k))) hσ_mem
    rw [hprod_erase] at hsplit2
    have h1_le : 1 ≤ A.valuation (σ (d₀ : k)) := by
      calc (1 : _) = A.valuation (σ (d₀ : k)) *
              ∏ ψ ∈ (Finset.univ.erase φ₀).erase σ, A.valuation (ψ (d₀ : k)) := hsplit2.symm
        _ ≤ A.valuation (σ (d₀ : k)) * 1 := mul_le_mul' le_rfl hle_rest
        _ = A.valuation (σ (d₀ : k)) := mul_one _
    exact le_antisymm (hval_le_one σ) h1_le
  -- Lift `σ` to `g : Gal(Ω/ℚ)` with `g ∘ φ₀ = σ`; then `τ (g (φ α)) = g (φ α)` since `P ≠ 2`.
  obtain ⟨g, hg⟩ := exists_gal_comp_eq φ₀.toRingHom σ.toRingHom
  have hg' (x : k) : g (φ₀ x) = σ x := hg x
  have hA_gα_one : A.valuation (g (φ α)) = 1 := by
    have hsq : A.valuation (g (φ α)) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_pow, hα]
      change A.valuation (g (φ₀ (d₀ : k))) = 1
      rw [hg' (d₀ : k)]
      exact hA_σd₀_one
    have hle : A.valuation (g (φ α)) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr (Subring.isIntegrallyClosedIn_iff.mp inferInstance
        (hα_int.map (g.toRingHom.comp φ.toRingHom).toIntAlgHom).tower_top)
    by_contra hne
    have hlt : A.valuation (g (φ α)) < 1 := lt_of_le_of_ne hle hne
    have hsq_lt : A.valuation (g (φ α)) ^ 2 < 1 := by
      rw [sq]
      exact mul_lt_one_of_lt_of_le hlt hle
    exact hsq_lt.ne hsq
  have hτ_gα : τ (g (φ α)) = g (φ α) := by
    have hsq : τ (g (φ α)) ^ 2 = (g (φ α)) ^ 2 := by
      rw [← map_pow, ← map_pow, ← map_pow, hα]
      change τ (g (φ₀ (d₀ : k))) = g (φ₀ (d₀ : k))
      rw [hg' (d₀ : k)]
      exact hτ_fix_k σ.toRingHom (d₀ : k)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
    · exact hpos
    · exfalso
      have h_sub : A.valuation (τ (g (φ α)) - g (φ α)) < 1 := by
        simpa [pow_one] using hτ_mem.valuation_sub_pow_lt_one (le_of_eq hA_gα_one)
      have h_two : τ (g (φ α)) - g (φ α) = -(((2 : ℕ) : Ω) * g (φ α)) := by
        rw [hneg]; push_cast; ring
      rw [h_two, Valuation.map_neg, map_mul, hA_gα_one, mul_one] at h_sub
      have h2_mem : (2 : 𝓞 ℚ) ∈ (ratPlace hP).asIdeal :=
        hA_rat.valuation_natCast_lt_one_iff.1 h_sub
      have hP_mem_q : (P : 𝓞 ℚ) ∈ (ratPlace hP).asIdeal :=
        hA_rat.valuation_natCast_lt_one_iff.1 hA_P
      have hcop : Nat.Coprime P 2 := (hP.coprime_iff_not_dvd).2 fun h2 ↦
        hP_odd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 h2)
      exact (ratPlace hP).isPrime.notMem_of_isCoprime_of_mem hcop.cast hP_mem_q h2_mem
  -- Step 7: Commutator `c = g⁻¹ * τ * g * τ⁻¹` fixes `cycloField N` and `φ₀(k)`, sends `φ α ↦ -φ α`.
  let c : Gal(Ω/ℚ) := g⁻¹ * τ * g * τ⁻¹
  have hc_cyclo (N : ℕ) [NeZero N] {z : Ω} (hz : z ∈ cycloField N) : c z = z := by
    have hc_mem : c ∈ cycloGalGroup N := by
      change cyclotomicCharMod Ω N (g⁻¹ * τ * g * τ⁻¹) = 1
      simp [map_mul, map_inv, mul_comm, mul_left_comm]
    exact hz ⟨c, hc_mem⟩
  have hc_k (x : k) : c (φ₀ x) = φ₀ x := by
    change g⁻¹ (τ (g (τ⁻¹ (φ₀ x)))) = φ₀ x
    have h1 : τ⁻¹ (φ₀ x) = φ₀ x := hτ_inv_fix_k φ₀.toRingHom x
    have h2 : τ (σ x) = σ x := hτ_fix_k σ.toRingHom x
    rw [h1, hg' x, h2, ← hg' x]
    exact g.symm_apply_apply (φ₀ x)
  have hc_α : c (φ α) = -φ α := by
    change g⁻¹ (τ (g (τ⁻¹ (φ α)))) = -φ α
    rw [hτ_inv_α, map_neg, map_neg, hτ_gα, map_neg]
    exact congrArg Neg.neg (g.symm_apply_apply (φ α))
  -- Step 8: Every `y ∈ abelianSubfield F` lies in `k`, hence in `(abelianSubfield k).map ...`.
  ext y
  constructor
  · intro hy
    obtain ⟨N, hN, hφy⟩ := (mem_abelianSubfield_iff φ.toRingHom y).1 hy
    obtain ⟨a, b, rfl⟩ := h_span_F y
    have hc_y : c (φ (algebraMap k F a + algebraMap k F b * α)) =
        φ (algebraMap k F a + algebraMap k F b * α) := hc_cyclo N hφy
    have hc_calc : c (φ (algebraMap k F a + algebraMap k F b * α)) = φ₀ a - φ₀ b * φ α := by
      simp only [map_add, map_mul]
      change c (φ₀ a) + c (φ₀ b) * c (φ α) = φ₀ a - φ₀ b * φ α
      rw [hc_k a, hc_k b, hc_α]
      ring
    have h_eq : φ₀ a - φ₀ b * φ α = φ₀ a + φ₀ b * φ α := by
      rw [← hc_calc, hc_y, map_add, map_mul]; rfl
    have h2bα : (2 : Ω) * φ₀ b * φ α = 0 := by linear_combination -h_eq
    have hφb_zero : φ₀ b = 0 := by
      rcases mul_eq_zero.1 h2bα with h2b | hφα0
      · rcases mul_eq_zero.1 h2b with h2 | hb0
        · exact absurd h2 two_ne_zero
        · exact hb0
      · exact absurd hφα0 (map_ne_zero_of_mem_nonZeroDivisors _ φ.injective
          (mem_nonZeroDivisors_of_ne_zero hα_ne))
    have hb_zero : b = 0 := (map_eq_zero_iff φ₀ φ₀.injective).1 hφb_zero
    subst hb_zero
    simp only [map_zero, zero_mul, add_zero] at hφy ⊢
    refine ⟨a, (mem_abelianSubfield_iff φ₀.toRingHom a).2 ⟨N, hN, hφy⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨N, hN, hφa⟩ := (mem_abelianSubfield_iff φ₀.toRingHom a).1 ha
    exact (mem_abelianSubfield_iff φ.toRingHom _).2 ⟨N, hN, hφa⟩

/-- **Stage-2 Target 5(b) abelian-conductor invariance (`erh-5` Page 1 §2).**
Under the hypotheses of `abelianSubfield_eq_map_of_sq_eq_primeNorm`, `abelianConductor F =
abelianConductor k`: adjoining `√d₀` with `|Norm(d₀)| = P ∤ discr k` (`P` odd prime, `[k : ℚ] > 1`)
does not increase the conductor of the maximal abelian subfield. -/
theorem abelianConductor_eq_of_sq_eq_primeNorm
    {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_deg : 1 < Module.finrank ℚ k) (hF_deg : Module.finrank k F = 2)
    {d₀ : 𝓞 k} {P : ℕ} (hP : P.Prime) (hP_odd : P ≠ 2)
    (hP_ndvd : ¬(P : ℤ) ∣ NumberField.discr k)
    (h_norm : (Algebra.norm ℤ d₀).natAbs = P)
    {α : F} (hα : α ^ 2 = algebraMap k F (d₀ : k)) :
    abelianConductor F = abelianConductor k := by
  have h_sub := abelianSubfield_eq_map_of_sq_eq_primeNorm h_deg hF_deg hP hP_odd hP_ndvd h_norm hα
  have h_le₁ : abelianConductor F ≤ abelianConductor k := by
    refine Nat.find_min' (exists_pos_forall_mem_cycloField F)
      ⟨abelianConductor_pos k, fun _ y ↦ ?_⟩
    have hy : y.1 ∈ (abelianSubfield k).map (IsScalarTower.toAlgHom ℚ k F) := h_sub ▸ y.2
    obtain ⟨a, ha, ha_eq⟩ := hy
    rw [← ha_eq]
    exact map_mem_cycloField_abelianConductor
      ((Ω.fieldEmb F).comp (algebraMap k F)) ha
  have h_le₂ : abelianConductor k ≤ abelianConductor F := by
    refine Nat.find_min' (exists_pos_forall_mem_cycloField k)
      ⟨abelianConductor_pos F, fun _ a ↦ ?_⟩
    have haF : algebraMap k F a.1 ∈ abelianSubfield F := by
      rw [h_sub]
      exact ⟨a.1, a.2, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_gal_comp_eq
      ((Ω.fieldEmb F).comp (algebraMap k F)) (Ω.fieldEmb k)
    rw [← hσ a.1, map_mem_cycloField_iff]
    exact map_mem_cycloField_abelianConductor (Ω.fieldEmb F) haF
  exact le_antisymm h_le₁ h_le₂

open scoped Pointwise in
/-- Every element of `Gal(Ω/ℚ)` fixing `A ⊓ cycloField N` factors as `h_A * h_N` with `h_A` fixing
`A` and `h_N ∈ cycloGalGroup N` (second isomorphism theorem for profinite Galois groups). -/
lemma exists_fixing_of_fixing_inf_cycloField (A : IntermediateField ℚ Ω)
    (N : ℕ) [NeZero N] {g : Gal(Ω/ℚ)}
    (hg : ∀ x : Ω, x ∈ (A ⊓ cycloField N : IntermediateField ℚ Ω) → g x = x) :
    ∃ hA : Gal(Ω/ℚ),
      (∀ x : Ω, x ∈ A → hA x = x) ∧
      cyclotomicCharMod Ω N hA = cyclotomicCharMod Ω N g := by
  let HA : Subgroup Gal(Ω/ℚ) := _root_.fixingSubgroup Gal(Ω/ℚ) (A : Set Ω)
  let HN : Subgroup Gal(Ω/ℚ) := cycloGalGroup N
  have hHN_normal : HN.Normal := (cyclotomicCharMod Ω N).normal_ker
  have hHN_open : HN.IsOpen := (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/ℚ)) (N := N)).out
  let Hsup : Subgroup Gal(Ω/ℚ) := HA ⊔ HN
  have hsup_open : Hsup.IsOpen := Subgroup.isOpen_mono le_sup_right hHN_open
  have : IsClosed (Hsup : Set Gal(Ω/ℚ)) := Hsup.isClosed_of_isOpen hsup_open
  have hfixed : fixedFieldOf Hsup = A ⊓ cycloField N := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [← fixedFieldOf_fixingSubgroup (Γ := Gal(Ω/ℚ)) A]
        exact fun h ↦ hx ⟨h.1, (le_sup_left : HA ≤ Hsup) h.2⟩
      · exact fun h ↦ hx ⟨h.1, (le_sup_right : HN ≤ Hsup) h.2⟩
    · rintro ⟨hxA, hxN⟩ ⟨h, hh⟩
      have h_mul : h ∈ (HA : Set Gal(Ω/ℚ)) * (HN : Set Gal(Ω/ℚ)) := by
        rwa [← Subgroup.mul_normal HA HN]
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 h_mul
      change a (b x) = x
      have hbx : b x = x := hxN ⟨b, hb⟩
      have hax : a x = x := (mem_fixingSubgroup_iff Gal(Ω/ℚ)).1 ha x hxA
      rw [hbx, hax]
  have hg_mem : g ∈ Hsup := by
    have hfix : fixingSubgroup Gal(Ω/ℚ) (fixedFieldOf Hsup : Set Ω) = Hsup :=
      fixingSubgroup_fixedFieldOf Hsup
    rw [← hfix, hfixed]
    exact (mem_fixingSubgroup_iff Gal(Ω/ℚ)).2 hg
  have h_mul : g ∈ (HA : Set Gal(Ω/ℚ)) * (HN : Set Gal(Ω/ℚ)) := by
    rwa [← Subgroup.mul_normal HA HN]
  obtain ⟨hA, hhA, hN, hhN, rfl⟩ := Set.mem_mul.1 h_mul
  refine ⟨hA, (mem_fixingSubgroup_iff Gal(Ω/ℚ)).1 hhA, ?_⟩
  rw [map_mul, show cyclotomicCharMod Ω N hN = 1 from hhN, mul_one]

/-- **Cyclotomic Galois surjectivity over a cyclotomic tower `E = F(ζ_q)` capturing `F ∩ ℚ^ab`.**
Let `F` be a number field with `abelianConductor F ∣ q`, and let `E / F` be an embedded number
field generated over `F` by a primitive `q`-th root of unity `ζ` (`Algebra.adjoin F {ζ} = ⊤`).
Then for every `N` divisible by `q` and every `u : (ZMod N)ˣ` with `ZMod.unitsMap hN u = 1`,
there exists `g : Gal(Ω / E)` with `cyclotomicCharMod Ω N g = u`. -/
theorem exists_gal_cyclotomicCharMod_eq_of_abelianConductor_dvd
    {F E : Type} [Field F] [NumberField F] [Field E] [EmbeddedNumberField E] [Algebra F E]
    {q : ℕ} [NeZero q] (hab : abelianConductor F ∣ q)
    {ζ : E} (hζ : IsPrimitiveRoot ζ q) (h_top : Algebra.adjoin F ({ζ} : Set E) = ⊤)
    {N : ℕ} [NeZero N] (hN : q ∣ N) (u : (ZMod N)ˣ) (hu : ZMod.unitsMap hN u = 1) :
    ∃ g : Gal(Ω / E), cyclotomicCharMod Ω N g = u := by
  have h_unitsMap {M : ℕ} [NeZero M] (h_dvd : M ∣ N) (g : Gal(Ω / ℚ)) :
      ZMod.unitsMap h_dvd (cyclotomicCharMod Ω N g) = cyclotomicCharMod Ω M g := by
    ext
    change ZMod.castHom h_dvd (ZMod M) (cyclotomicCharMod Ω N g).val =
      (cyclotomicCharMod Ω M g).val
    let a : ℕ := (cyclotomicCharMod Ω N g).val.val
    have ha : (cyclotomicCharMod Ω N g).val = (a : ZMod N) := by simp [a]
    have hM : (cyclotomicCharMod Ω M g).val = (a : ZMod M) :=
      cyclotomicCharMod_eq_of_dvd h_dvd ha
    rw [ha, hM, map_natCast]
  obtain ⟨g₀, hg₀⟩ := cyclotomicCharMod_surjective N u
  have hg₀_q : cyclotomicCharMod Ω q g₀ = 1 := by
    rw [← h_unitsMap hN g₀, hg₀, hu]
  let φF : F →+* Ω := (algebraMap E Ω).comp (algebraMap F E)
  let FInΩ : IntermediateField ℚ Ω := φF.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ FInΩ :=
    (AlgEquiv.ofInjectiveField φF.toRatAlgHom).toLinearEquiv.finiteDimensional
  have hg₀_fix : ∀ x : Ω, x ∈ (FInΩ ⊓ cycloField N : IntermediateField ℚ Ω) → g₀ x = x := by
    rintro x ⟨⟨a, rfl⟩, hxN⟩
    have ha_ab : a ∈ abelianSubfield F :=
      (mem_abelianSubfield_iff φF a).2 ⟨N, inferInstance, hxN⟩
    have hx_q : φF a ∈ cycloField q := map_mem_cycloField_of_abelianConductor_dvd hab φF ha_ab
    exact hx_q ⟨g₀, hg₀_q⟩
  obtain ⟨h, hh_F, hh_N⟩ := exists_fixing_of_fixing_inf_cycloField FInΩ N hg₀_fix
  have hh_u : cyclotomicCharMod Ω N h = u := hh_N.trans hg₀
  have hh_q : cyclotomicCharMod Ω q h = 1 := by
    rw [← h_unitsMap hN h, hh_u, hu]
  have hh_E : ∀ x : E, h (algebraMap E Ω x) = algebraMap E Ω x := by
    let S : Subalgebra F E :=
      { carrier := {x : E | h (algebraMap E Ω x) = algebraMap E Ω x}
        mul_mem' := fun {a b} ha hb ↦ by
          change h (algebraMap E Ω (a * b)) = _
          simp only [map_mul]; rw [ha, hb]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change h (algebraMap E Ω (a + b)) = _
          simp only [map_add]; rw [ha, hb]
        zero_mem' := by simp
        algebraMap_mem' := fun a ↦ hh_F (φF a) ⟨a, rfl⟩ }
    have hζ_mem : ζ ∈ S := by
      have hpow : (algebraMap E Ω ζ) ^ q = 1 := by
        rw [← map_pow, hζ.pow_eq_one, map_one]
      have h1 : (cyclotomicCharMod Ω q h).val = (1 : ℕ) := by simp [hh_q]
      change h (algebraMap E Ω ζ) = algebraMap E Ω ζ
      simpa [AlgEquiv.smul_def] using cyclotomicCharMod_eq_iff.1 h1 _ hpow
    have hle : Algebra.adjoin F ({ζ} : Set E) ≤ S := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hζ_mem
    exact fun x ↦ hle (h_top.symm ▸ Algebra.mem_top)
  exact ⟨{ h with commutes' := hh_E }, hh_u⟩

/-- **Stage-2 Target 5(b) Galois surjectivity on `E = k(√d₀, ζ_q)` with exact modulus `q` (no `* P`
factor; `erh-5` Page 1 §1).**
For any number field `k` with `[k : ℚ] > 1`, any quadratic extension `F = k(α)` with
`α ^ 2 = d₀ ∈ 𝓞 k`, `|Norm(d₀)| = P` an odd prime `P ∤ discr k`, any modulus `q` divisible by
`abelianConductor k`, and any embedded cyclotomic extension `E = F(ζ_q)`, every `u : (ZMod N)ˣ`
(`q ∣ N`) reducing to `1` modulo `q` lifts to `g : Gal(Ω / E)` with `cyclotomicCharMod Ω N g = u`. -/
theorem exists_gal_cyclotomicCharMod_eq_of_sq_eq_primeNorm
    {k F E : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field E] [EmbeddedNumberField E] [Algebra F E]
    (h_deg : 1 < Module.finrank ℚ k) (hF_deg : Module.finrank k F = 2)
    {d₀ : 𝓞 k} {P : ℕ} (hP : P.Prime) (hP_odd : P ≠ 2)
    (hP_ndvd : ¬(P : ℤ) ∣ NumberField.discr k)
    (h_norm : (Algebra.norm ℤ d₀).natAbs = P)
    {α : F} (hα : α ^ 2 = algebraMap k F (d₀ : k))
    {q : ℕ} [NeZero q] (hab : abelianConductor k ∣ q)
    {ζ : E} (hζ : IsPrimitiveRoot ζ q) (h_top : Algebra.adjoin F ({ζ} : Set E) = ⊤)
    {N : ℕ} [NeZero N] (hN : q ∣ N) (u : (ZMod N)ˣ) (hu : ZMod.unitsMap hN u = 1) :
    ∃ g : Gal(Ω / E), cyclotomicCharMod Ω N g = u :=
  exists_gal_cyclotomicCharMod_eq_of_abelianConductor_dvd
    ((abelianConductor_eq_of_sq_eq_primeNorm h_deg hF_deg hP hP_odd hP_ndvd h_norm hα).symm ▸ hab)
    hζ h_top hN u hu

end AbelianSubfieldCommutator

end New

end
