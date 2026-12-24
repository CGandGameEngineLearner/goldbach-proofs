import Mathlib

/- Adapted from Conjectures.CenterManuscripts.PlaceUniformizerInverse,
   FieldPlaceConstantField, pole-options, and
   PlaceSimplePoleEmbedding in CGandGameEngineLearner/goldbach-proofs
   (Apache License 2.0), generalized from Q to an arbitrary field K of
   characteristic zero. -/

noncomputable section
namespace Conjectures.CenterManuscripts.PointedChartFunctionField

open IsDedekindDomain

abbrev Place (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}

def LocalParam {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (t : F) : Prop :=
  t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z * t ∈ v.1

def Pole {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (t : F) (n : ℕ) (x : F) : Prop :=
  (∀ w : Place K F, w ≠ v → x ∈ w.1) ∧ x / t ^ n ∈ v.1 ∧
    (x = t ^ n ∨ (x / t ^ n - 1)⁻¹ ∉ v.1)

/-! ### Constant field and uniformizer inverse over a general base field K -/

theorem constFieldKey {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) (hA : ∀ x : F, x ∈ A ∨ x⁻¹ ∈ A) (φ : A →ₐ[K] K) :
    algebraicClosure K F = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have haA : a ∈ A := by
    rcases hA a with h | h
    · exact h
    · have hi : a⁻¹ ∈ algebraicClosure K F := (algebraicClosure K F).inv_mem ha
      have := A.inv_mem_of_algebraic (x := ⟨a⁻¹, h⟩) (mem_algebraicClosure_iff.mp hi)
      simpa using this
  by_contra hne
  have hb : a - algebraMap K F (φ ⟨a, haA⟩) ≠ 0 := by
    intro h
    apply hne
    rw [sub_eq_zero] at h
    rw [h]
    exact IntermediateField.algebraMap_mem _ _
  have hbmem : a - algebraMap K F (φ ⟨a, haA⟩) ∈ A := A.sub_mem haA (A.algebraMap_mem _)
  have hbalg : IsAlgebraic K (a - algebraMap K F (φ ⟨a, haA⟩)) :=
    mem_algebraicClosure_iff.mp
      ((algebraicClosure K F).sub_mem ha (IntermediateField.algebraMap_mem _ _))
  have hinv := A.inv_mem_of_algebraic (x := ⟨_, hbmem⟩) hbalg
  have h1 : (⟨_, hbmem⟩ : A) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hb)
  have h2 : φ ⟨_, hbmem⟩ = 0 := by
    have e : (⟨_, hbmem⟩ : A) = ⟨a, haA⟩ - algebraMap K A (φ ⟨a, haA⟩) := Subtype.ext rfl
    rw [e, map_sub, AlgHom.commutes]
    simp
  have h3 := congrArg φ h1
  rw [map_mul, h2, zero_mul, map_one] at h3
  exact zero_ne_one h3

theorem centerK {F : Type} [Field F] (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra A F] [IsFractionRing A F] (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ v : HeightOneSpectrum A, V = (v.valuation F).valuationSubring := by
  let i : A →+* V := (algebraMap A F).codRestrict V incl
  let P := Ideal.comap i (IsLocalRing.maximalIdeal V)
  have invert (a : A) (h : a ∉ P) : (algebraMap A F a)⁻¹ ∈ V := by
    have u : IsUnit (i a) := of_not_not h
    obtain ⟨z, hz⟩ := u.exists_right_inv
    have eq : algebraMap A F a * z.val = 1 := congrArg Subtype.val hz
    rw [← eq_inv_of_mul_eq_one_right eq]
    exact z.property
  have hP : P ≠ ⊥ := by
    intro z
    apply nt
    apply top_unique
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    have nn : b ∉ P := by simpa [z] using nonZeroDivisors.ne_zero hb
    rw [div_eq_mul_inv]
    exact V.toSubring.mul_mem (incl a) (invert b nn)
  let v : HeightOneSpectrum A := ⟨P, inferInstance, hP⟩
  have le : v.valuationSubringAtPrime F ≤ V := by
    intro x hx
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    have nz : algebraMap A F b.val ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp
      (nonZeroDivisors.ne_zero (v.asIdeal.primeCompl_le_nonZeroDivisors b.property))
    rw [(eq_div_iff nz).mpr e, div_eq_mul_inv]
    exact V.toSubring.mul_mem (incl a) (invert b.val b.property)
  exact ⟨v, (ValuationSubring.eq_of_le_of_ne_top _ le nt).symm.trans
    v.valuationSubringAtPrime_eq_valuationSubring⟩

private lemma parameterK {F : Type} [Field F] (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra A F] [IsFractionRing A F] (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z * t ∈ V := by
  obtain ⟨v, rfl⟩ := centerK A V nt incl
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  refine ⟨π⁻¹, ?_, ?_⟩
  · rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, WithZero.exp_neg, inv_inv,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    decide
  intro z _ hz
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hz
  rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀, hπ, WithZero.exp_neg, inv_inv]
  have hn : v.valuation F z ≠ 0 := by intro e; simp [e] at hz
  rw [← WithZero.exp_log hn, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_le_exp]
  rw [← WithZero.exp_log hn, ← WithZero.exp_neg, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at hz
  omega

theorem finiteCoverK (A L : Type) [CommRing A] [IsDedekindDomain A]
    [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L]
    {F : Type} [Field F] [Algebra L F] [FiniteDimensional L F]
    [Algebra A F] [IsScalarTower A L F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z * t ∈ V := by
  let C := integralClosure A F
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A L F C
  have : IsFractionRing C F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A L F C
  apply parameterK C V nt
  intro x
  let i : A →+* V := (algebraMap A F).codRestrict V incl
  let : Algebra A V := i.toAlgebra
  have : IsScalarTower A V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : IsIntegral V x.val := IsIntegral.tower_top (R := A) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  change x.val ∈ V
  rw [← hy]
  exact y.property

private lemma extendK (A L : Type) [CommRing A] [IsDedekindDomain A]
    [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L]
    {F : Type} [Field F] [Algebra L F] [FiniteDimensional L F]
    (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap L F (algebraMap A L x) ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z * t ∈ V := by
  let : Algebra A F := ((algebraMap L F).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact finiteCoverK A L V nt incl

private theorem affineChartK (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero L]
    {F : Type} [Field F] [Algebra L F] [FiniteDimensional L F]
    [Algebra K F] [IsScalarTower K L F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (R : Subalgebra K F) (inc : ∀ x ∈ R, x ∈ V)
    (b : L) (gen : IntermediateField.adjoin K ({b} : Set L) = ⊤)
    (hb : algebraMap L F b ∈ R) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z * t ∈ V := by
  let A := Algebra.adjoin K ({b} : Set L)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := K) b).rangeRestrict_surjective
  have : IsFractionRing A L := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin K ({b} : Set L) := by rw [gen]; trivial
    obtain ⟨x, hx, y, hy, e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, e⟩
  apply extendK A L V nt
  have le : A ≤ R.comap (IsScalarTower.toAlgHom K L F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)
  exact fun x => inc _ (le x.property)

theorem uniformizerInverseK (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    (v : Place K F) : ∃ t : F, LocalParam v t := by
  let W : ValuationSubring F := ⟨v.1.toSubring, v.2.2⟩
  have nt : W ≠ ⊤ := by
    intro h
    apply v.2.1
    apply top_unique
    intro z _
    change z ∈ W
    rw [h]
    trivial
  have : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  let X : RatFunc K := RatFunc.X
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ :=
    RatFunc.adjoin_X (K := K)
  rcases v.2.2 (algebraMap (RatFunc K) F X) with h | h
  · exact affineChartK K (RatFunc K) W nt v.1 (fun _ hz => hz) X gen h
  have gen' : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at a
  exact affineChartK K (RatFunc K) W nt v.1 (fun _ hz => hz) X⁻¹ gen' (by rwa [map_inv₀])

/-! ### Pole options over a general base field K -/

private lemma leading_unitK {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Subalgebra K F) {t x : F} (ht : t ∉ R) (hi : t⁻¹ ∈ R)
    (n : ℕ) (c : K) (hc : c = 0 ∨ n ≠ 0)
    (hx : t ^ (n + 1) - c • t - x ∈ R) :
    x / t ^ (n + 1) ∈ R ∧ (x = t ^ (n + 1) ∨ (x / t ^ (n + 1) - 1)⁻¹ ∉ R) := by
  have nz : t ≠ 0 := fun h => ht (h.symm ▸ R.zero_mem)
  have small : (c • t) / t ^ n ∈ R := by
    rcases hc with rfl | h
    · simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [Algebra.smul_def, pow_succ, mul_div_mul_right _ _ nz, div_eq_mul_inv, ← inv_pow]
    exact R.mul_mem (R.algebraMap_mem _) (R.pow_mem hi _)
  let z := (x - t ^ (n + 1)) / t ^ n
  have mem : z ∈ R := by
    have e : z = -((t ^ (n + 1) - c • t - x) / t ^ n + (c • t) / t ^ n) := by
      rw [← add_div, ← neg_div]
      unfold z
      congr 1
      abel
    rw [e]
    apply R.neg_mem
    apply R.add_mem _ small
    rw [div_eq_mul_inv, ← inv_pow]
    exact R.mul_mem hx (R.pow_mem hi _)
  have eq : x / t ^ (n + 1) - 1 = z * t⁻¹ := by
    unfold z
    field_simp
    ring
  constructor
  · rw [← sub_add_cancel (x / t ^ (n + 1)) 1, eq]
    exact R.add_mem (R.mul_mem mem hi) R.one_mem
  by_cases zz : z = 0
  · left
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp zz).resolve_right (pow_ne_zero _ nz))
  right
  rw [eq]
  intro h
  apply ht
  have e : z * (z * t⁻¹)⁻¹ = t := by field_simp
  exact e ▸ R.mul_mem mem h

theorem poleOptionsK (K F : Type) [Field K] [Field F] [Algebra K F]
    (hfin : let A := Submodule.span K {f : Place K F → F | {w | f w ∉ w.1}.Finite}
            let B := Submodule.span K {f : Place K F → F | ∃ c : F, ∀ w, f w - c ∈ w.1}
            FiniteDimensional K (A ⧸ B.comap A.subtype))
    (v : Place K F) (t : F) (ht : LocalParam v t)
    (hg : let A := Submodule.span K {f : Place K F → F | {w | f w ∉ w.1}.Finite}
          let B := Submodule.span K {f : Place K F → F | ∃ c : F, ∀ w, f w - c ∈ w.1}
          Module.finrank K (A ⧸ B.comap A.subtype) ≤ 1) :
    (∃ x : F, Pole v t 1 x) ∨ (∃ x y : F, Pole v t 2 x ∧ Pole v t 3 y) := by
  classical
  let A := Submodule.span K {f : Place K F → F | {w | f w ∉ w.1}.Finite}
  let B := Submodule.span K {f : Place K F → F | ∃ c : F, ∀ w, f w - c ∈ w.1}
  let M := B.comap A.subtype
  have : FiniteDimensional K (A ⧸ M) := hfin
  let p (n : ℕ) : A := ⟨fun w => if w = v then t ^ n else 0, by
    apply Submodule.subset_span
    apply (Set.finite_singleton v).subset
    intro w hw
    by_contra ne
    have h : w ≠ v := ne
    exact hw (by simp [h])⟩
  have descend {f : Place K F → F} (h : f ∈ B) : ∃ c : F, ∀ w, f w - c ∈ w.1 := by
    induction h using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, fun w => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨x, hx⟩ := hf
      obtain ⟨y, hy⟩ := hg
      exact ⟨x + y, fun w => by
        rw [Pi.add_apply, add_sub_add_comm]
        exact w.1.add_mem (hx w) (hy w)⟩
    | smul a f _ hf =>
      obtain ⟨x, hx⟩ := hf
      exact ⟨a • x, fun w => by
        rw [Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, ← mul_sub]
        exact w.1.mul_mem (w.1.algebraMap_mem _) (hx w)⟩
  have recover (n : ℕ) (c : K) (hc : c = 0 ∨ n ≠ 0)
      (eq : c • M.mkQ (p 1) = M.mkQ (p (n + 1))) : ∃ x, Pole v t (n + 1) x := by
    have ez : M.mkQ (p (n + 1) - c • p 1) = 0 := by
      rw [map_sub, map_smul, eq, sub_self]
    obtain ⟨x, hx⟩ := descend (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero M).mp ez))
    refine ⟨x, fun w hw => ?_, leading_unitK v.1 ht.1 ((v.2.2 t).resolve_left ht.1) n c hc ?_⟩
    · have g := hx w
      change ((if w = v then t ^ (n + 1) else 0) - c • (if w = v then t ^ 1 else 0)) - x ∈ w.1 at g
      simpa [hw, Algebra.smul_def] using g
    · have g := hx v
      change ((if v = v then t ^ (n + 1) else 0) - c • (if v = v then t ^ 1 else 0)) - x ∈ v.1 at g
      simpa using g
  by_cases eq : M.mkQ (p 1) = 0
  · exact .inl (recover 0 0 (.inl rfl) (by rw [zero_smul]; exact eq.symm))
  have : Nontrivial (A ⧸ M) := ⟨_, _, eq⟩
  have dim : Module.finrank K (A ⧸ M) = 1 :=
    le_antisymm hg Module.finrank_pos
  have get (n : ℕ) (hn : n ≠ 0) : ∃ x, Pole v t (n + 1) x := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one dim eq (M.mkQ (p (n + 1)))
    exact recover n c (.inr hn) hc
  obtain ⟨x, hx⟩ := get 1 (by decide)
  obtain ⟨y, hy⟩ := get 2 (by decide)
  exact .inr ⟨x, y, hx, hy⟩

/-! ### Simple pole embedding over a general base field K -/

private theorem algebraic_paramK {K F : Type} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] {x : F} (hx : Transcendental K x) :
    Algebra.IsAlgebraic (Algebra.adjoin K ({x} : Set F)) F := by
  have h₁ : Algebra.trdeg K (RatFunc K) = 1 := by
    have : Algebra.IsAlgebraic (Polynomial K) (RatFunc K) :=
      ⟨fun z => (IsFractionRing.isAlgebraic_iff (Polynomial K) (RatFunc K) (RatFunc K)).mpr
        (isAlgebraic_algebraMap (R := RatFunc K) z)⟩
    rw [← trdeg_add_eq K (Polynomial K) (A := RatFunc K),
      Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]
  have h₂ : Algebra.trdeg K F = 1 := by
    rw [← trdeg_add_eq K (RatFunc K) (A := F), h₁, trdeg_eq_zero, add_zero]
  have hi : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have ht := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h₂])
  have he : Set.range (fun _ : Unit => x) = {x} := Set.range_const
  have ha := ht.isAlgebraic
  rw [he] at ha
  exact ha

private lemma constantK {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (φ : v.1 →ₐ[K] K) {z : F} (h : ∀ w : Place K F, z ∈ w.1) :
    z ∈ (⊥ : IntermediateField K F) := by
  rw [← constFieldKey v.1 v.2.2 φ, mem_algebraicClosure_iff, isAlgebraic_iff_isIntegral]
  change z ∈ (integralClosure K F).toSubring
  by_contra hn
  obtain ⟨W, hle, hz⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  let R : Subalgebra K F := { W.toSubring with
    algebraMap_mem' := fun q => hle ((integralClosure K F).algebraMap_mem q) }
  have nt : R ≠ ⊤ := fun he => hz (show z ∈ R by rw [he]; trivial)
  exact hz (h ⟨R, nt, W.mem_or_inv_mem⟩)

private lemma subtractK {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (φ : v.1 →ₐ[K] K) {x : F}
    (lower : ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z * x ∈ v.1)
    (z : F) (hz : z ∈ v.1) :
    ∃ c : K, (z - algebraMap K F c) * x ∈ v.1 := by
  let c := φ ⟨z, hz⟩
  refine ⟨c, ?_⟩
  by_cases eq : z - algebraMap K F c = 0
  · rw [eq, zero_mul]; exact v.1.zero_mem
  have hd := v.1.sub_mem hz (v.1.algebraMap_mem c)
  apply lower _ hd
  intro hi
  let a : v.1 := ⟨_, hd⟩
  let b : v.1 := ⟨_, hi⟩
  have ha : φ a = 0 := by
    change φ (⟨z, hz⟩ - algebraMap K v.1 c) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  have e : a * b = 1 := Subtype.ext (mul_inv_cancel₀ eq)
  have q := congrArg φ e
  rw [map_mul, ha, zero_mul, map_one] at q
  exact zero_ne_one q

private lemma integral_memK {K F : Type} [Field K] [Field F] [Algebra K F]
    {x z : F} (hi : IsIntegral (Algebra.adjoin K ({x} : Set F)) z)
    (R : Subalgebra K F) (hr : ∀ u : F, u ∈ R ∨ u⁻¹ ∈ R) (hx : x ∈ R) :
    z ∈ R := by
  let A := Algebra.adjoin K ({x} : Set F)
  have h : A ≤ R := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  let W : ValuationSubring F := ⟨R.toSubring, hr⟩
  let i : A →+* W := (algebraMap A F).codRestrict W (fun a => h a.property)
  let : Algebra A W := i.toAlgebra
  have : IsScalarTower A W F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hz : IsIntegral W z := IsIntegral.tower_top (R := A) hi
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  exact y.property

private lemma integral_boundedK {K F : Type} [Field K] [Field F] [Algebra K F]
    {x z : F} (hi : IsIntegral (Algebra.adjoin K ({x} : Set F)) z)
    (R : Subalgebra K F) (hr : ∀ u : F, u ∈ R ∨ u⁻¹ ∈ R) (hx : x ∉ R) :
    ∃ n : ℕ, z / x ^ n ∈ R := by
  have h0 : x ≠ 0 := fun e => hx (e.symm ▸ R.zero_mem)
  have h1 := (hr x).resolve_left hx
  have inc (a : F) (ha : a ∈ R) : ∃ n : ℕ, a / x ^ n ∈ R := ⟨0, by simpa using ha⟩
  let S := insert x (R : Set F)
  let B := Algebra.adjoin K S
  have le (a : F) (ha : a ∈ R) : a ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem x ha)
  have hv (a : F) : a ∈ B ∨ a⁻¹ ∈ B := (hr a).imp (le _) (le _)
  have hB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert x _)
  have bound (y : F) (hy : y ∈ Algebra.adjoin K S) : ∃ n : ℕ, y / x ^ n ∈ R := by
    induction hy using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with h | h
      · subst a
        exact ⟨1, by rw [pow_one, div_self h0]; exact R.one_mem⟩
      · exact inc _ h
    | algebraMap a => exact inc _ (R.algebraMap_mem a)
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      rw [add_div, pow_add, div_mul_eq_div_div, mul_comm (x ^ n), div_mul_eq_div_div]
      exact R.add_mem
        (by rw [div_eq_mul_inv, ← inv_pow]; exact R.mul_mem hn (R.pow_mem h1 _))
        (by rw [div_eq_mul_inv, ← inv_pow]; exact R.mul_mem hm (R.pow_mem h1 _))
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      rw [pow_add, ← div_mul_div_comm]
      exact R.mul_mem hn hm
  exact bound _ (integral_memK hi B hv hB)

private theorem bounded_expansionK {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (φ : v.1 →ₐ[K] K) (x : F) (hx : x ∉ v.1)
    (away : ∀ w : Place K F, w ≠ v → x ∈ w.1)
    (lower : ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z * x ∈ v.1)
    (n : ℕ) (z : F) (hz : ∀ w : Place K F, w ≠ v → z ∈ w.1)
    (bound : z / x ^ n ∈ v.1) :
    z ∈ IntermediateField.adjoin K ({x} : Set F) := by
  induction n generalizing z with
  | zero =>
    apply (bot_le : (⊥ : IntermediateField K F) ≤ IntermediateField.adjoin K {x})
    apply constantK v φ
    intro w
    by_cases h : w = v
    · subst w
      simpa using bound
    · exact hz w h
  | succ n ih =>
    have h0 : x ≠ 0 := fun h => hx (h.symm ▸ v.1.zero_mem)
    obtain ⟨c, hc⟩ := subtractK v φ lower _ bound
    have he : (z - algebraMap K F c * x ^ (n + 1)) / x ^ n =
        (z / x ^ (n + 1) - algebraMap K F c) * x := by
      rw [pow_succ]
      field_simp
    have h' := ih (z - algebraMap K F c * x ^ (n + 1)) (fun w hw =>
      w.1.sub_mem (hz w hw) (w.1.mul_mem (w.1.algebraMap_mem c)
        (w.1.pow_mem (away w hw) _))) (he.symm ▸ hc)
    let L := IntermediateField.adjoin K ({x} : Set F)
    have ht := L.add_mem h' (L.mul_mem (L.algebraMap_mem c)
      (L.toSubalgebra.pow_mem (IntermediateField.mem_adjoin_simple_self K x) (n + 1)))
    rwa [sub_add_cancel] at ht

theorem generatesK {K F : Type} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F]
    (v : Place K F) (φ : v.1 →ₐ[K] K) (x : F) (hx : x ∉ v.1)
    (away : ∀ w : Place K F, w ≠ v → x ∈ w.1)
    (lower : ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z * x ∈ v.1) :
    Transcendental K x ∧ IntermediateField.adjoin K ({x} : Set F) = ⊤ := by
  have tr : Transcendental K x := by
    intro ha
    have h := (mem_algebraicClosure_iff (F := K)).mpr ha
    rw [constFieldKey v.1 v.2.2 φ] at h
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp h
    exact hx (v.1.algebraMap_mem q)
  refine ⟨tr, top_unique ?_⟩
  intro a _
  let L := IntermediateField.adjoin K ({x} : Set F)
  obtain ⟨b, hb, hi⟩ := ((algebraic_paramK tr).1 a).exists_integral_multiple
  have nz : b.val ≠ 0 := fun e => hb (Subtype.ext e)
  have mem : b.val ∈ L := (Algebra.adjoin_le (S := L.toSubalgebra)
    (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self K x))) b.property
  obtain ⟨n, hn⟩ := integral_boundedK hi v.1 v.2.2 hx
  have ht := bounded_expansionK v φ x hx away lower n _ (fun w hw =>
    integral_memK hi w.1 w.2.2 (away w hw)) hn
  change b.val * a ∈ L at ht
  have h := L.mul_mem (L.inv_mem mem) ht
  rwa [inv_mul_cancel_left₀ nz] at h

theorem simplePoleEmbeddingK (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    (v : Place K F) (hv : Nonempty (↥v.1 →ₐ[K] K)) (t : F) (ht : LocalParam v t)
    (hp : ∃ x : F, Pole v t 1 x) :
    let L := AlgebraicClosure K
    ∃ (E : WeierstrassCurve L) (_e : E.IsElliptic) (i : F →+* E.toAffine.FunctionField),
      ∀ z : K, i (algebraMap K F z) = algebraMap L E.toAffine.FunctionField (algebraMap K L z) := by
  classical
  intro L
  obtain ⟨φ⟩ := hv
  obtain ⟨x, away, hxt, hlead⟩ := hp
  rw [pow_one] at hxt hlead
  have tn : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  have small : x - t ∈ v.1 := by
    rcases hlead with eq | unit
    · rw [eq, sub_self]
      exact v.1.zero_mem
    · have hh := ht.2 _ (v.1.sub_mem hxt v.1.one_mem) unit
      rwa [sub_mul, div_mul_cancel₀ _ tn, one_mul] at hh
  have nx : x ∉ v.1 := by
    intro hx
    have h := v.1.sub_mem hx small
    rw [sub_sub_cancel] at h
    exact ht.1 h
  have lower (z : F) (hz : z ∈ v.1) (hn : z⁻¹ ∉ v.1) : z * x ∈ v.1 := by
    have h := v.1.add_mem (v.1.mul_mem hz small) (ht.2 z hz hn)
    rwa [mul_sub, sub_add_cancel] at h
  obtain ⟨tr, gen⟩ := generatesK v φ x nx away lower
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let E : WeierstrassCurve L := ⟨0, 0, 0, 1, 0⟩
  have hE : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  let W := E.toAffine
  let R := W.CoordinateRing
  let xR : R := algebraMap (Polynomial L) R Polynomial.X
  have htrR : Transcendental L xR := by
    apply transcendental_iff_injective.mpr
    have eq : ⇑(Polynomial.aeval (R := L) xR) = ⇑(algebraMap (Polynomial L) R) := by
      funext p
      unfold xR
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left]
      rfl
    rw [eq]
    exact FaithfulSMul.algebraMap_injective _ _
  let u : W.FunctionField := algebraMap R W.FunctionField xR
  have htrL : Transcendental L u := by
    apply transcendental_iff_injective.mpr
    intro p q h
    rw [Polynomial.aeval_algebraMap_apply W.FunctionField xR p,
      Polynomial.aeval_algebraMap_apply W.FunctionField xR q] at h
    exact transcendental_iff_injective.mp htrR (IsFractionRing.injective R W.FunctionField h)
  have htrK : Transcendental K u := Transcendental.of_tower_top K htrL
  let eF : RatFunc K ≃ₐ[K] F :=
    (RatFunc.algEquivOfTranscendental x tr).trans
      ((IntermediateField.equivOfEq gen).trans (IntermediateField.topEquiv (F := K) (E := F)))
  let g : RatFunc K →ₐ[K] W.FunctionField :=
    (IntermediateField.adjoin K ({u} : Set W.FunctionField)).val.comp
      (RatFunc.algEquivOfTranscendental u htrK).toAlgHom
  let i : F →ₐ[K] W.FunctionField := g.comp eF.symm.toAlgHom
  exact ⟨E, hE, i.toRingHom, fun z =>
    (i.commutes z).trans (IsScalarTower.algebraMap_apply K L W.FunctionField z)⟩

end Conjectures.CenterManuscripts.PointedChartFunctionField
end
