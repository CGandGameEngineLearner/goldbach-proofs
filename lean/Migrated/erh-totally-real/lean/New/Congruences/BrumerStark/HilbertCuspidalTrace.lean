import New.Congruences.BrumerStark.HilbertWeightAttachment

/-! # The commutator trace at a classical cuspidal weight -/

open New Matrix NumberField Polynomial

namespace ERH.DKRibet

/-- Moving both eigenlines of a regular diagonal matrix makes the commutator trace differ from two. -/
private theorem commutator_trace_regular {K : Type} [Field K] [CharZero K]
    (C H : GL (Fin 2) K) {x y : K} (sep : x ≠ y) (hC : C.val = !![x, 0; 0, y])
    (h₀₁ : H.val 0 1 ≠ 0) (h₁₀ : H.val 1 0 ≠ 0) :
    (C * H * C⁻¹ * H⁻¹).val.trace ≠ 2 := by
  intro htr
  let U := C * H * C⁻¹ * H⁻¹
  have hd : U.val.det = 1 :=
    congrArg Units.val (show GeneralLinearGroup.det U = 1 by simp [U, mul_assoc])
  have hzero : (U.val - 1).det = 0 := by
    change U.val.trace = 2 at htr
    simp [Matrix.det_fin_two, Matrix.trace_fin_two] at hd htr ⊢
    linear_combination hd - htr
  have hmul : (U.val - 1) * (H * C).val = C.val * H.val - H.val * C.val := by
    rw [sub_mul, ← Units.val_mul, one_mul]
    simp [U, mul_assoc]
  have hv := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hzero, zero_mul, hC] at hv
  have prod : 0 = (x - y)^2 * H.val 0 1 * H.val 1 0 := by
    rw [hv]
    simp [Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr sep)) h₀₁) h₁₀) prod.symm

/-- Every regular diagonalizable matrix detects an irreducible plane representation
by the trace of its commutator with a member of the image. -/
theorem exists_commutator_trace_ne_two_of_regular {G K : Type}
    [Group G] [Field K] [CharZero K] (ρ : G →* GL (Fin 2) K)
    (hirr : ∀ V : Submodule K (Fin 2 → K),
      (∀ g x, x ∈ V → (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤)
    (C P : GL (Fin 2) K) {x y : K} (sep : x ≠ y) (hP : (P⁻¹*C*P).val = !![x, 0; 0, y]) :
    ∃ g : G, (C * ρ g * C⁻¹ * (ρ g)⁻¹).val.trace ≠ 2 := by
  classical
  let σ := (MulAut.conj P⁻¹).toMonoidHom.comp ρ
  have conj (g : G) : σ g = P⁻¹ * ρ g * P := by simp [σ]
  let e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := (GeneralLinearGroup.toLin P).toLinearEquiv
  have move (j : Fin 2) : ∃ g : G, (σ g).val j (1 - j) ≠ 0 := by
    by_contra! hz
    let V : Submodule K (Fin 2 → K) := (LinearMap.proj j).ker
    have stable (g : G) (x : Fin 2 → K) (hx : x ∈ V) : (σ g).val *ᵥ x ∈ V := by
      change x j = 0 at hx
      change ((σ g).val *ᵥ x) j = 0
      have z := hz g
      fin_cases j <;> simp_all [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have prohibited := hirr (V.map e.toLinearMap) (by
      rintro g _ ⟨x, hx, rfl⟩
      refine ⟨_, stable g x hx, ?_⟩
      change P.val *ᵥ ((σ g).val *ᵥ x) = (ρ g).val *ᵥ (P.val *ᵥ x)
      rw [conj, Matrix.mulVec_mulVec, ← Units.val_mul, Matrix.mulVec_mulVec, ← Units.val_mul]
      simp [mul_assoc])
    have inj := Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
    rcases prohibited with h | h
    · have h' : V = ⊥ := inj (h.trans (Submodule.map_bot _).symm)
      have hzmem : Pi.single (1 - j) (1 : K) ∈ V := by
        change (Pi.single (1 - j) (1 : K) : Fin 2 → K) j = 0
        fin_cases j <;> simp
      rw [h', Submodule.mem_bot] at hzmem
      have H := congrFun hzmem (1 - j)
      simp at H
    · have full : (⊤ : Submodule K (Fin 2 → K)).map e.toLinearMap = ⊤ := by
        rw [Submodule.map_top, LinearMap.range_eq_top_of_surjective _ e.surjective]
      have h' : V = ⊤ := inj (h.trans full.symm)
      have hm : Pi.single j (1 : K) ∈ V := h'.symm ▸ Submodule.mem_top
      change (Pi.single j (1 : K) : Fin 2 → K) j = 0 at hm
      simp at hm
  have both : ∃ g : G, (σ g).val 0 1 ≠ 0 ∧ (σ g).val 1 0 ≠ 0 := by
    by_contra! sep
    obtain ⟨s, hs⟩ := move 0
    obtain ⟨t, ht⟩ := move 1
    change (σ s).val 0 1 ≠ 0 at hs
    change (σ t).val 1 0 ≠ 0 at ht
    have zero g : (σ g).val 0 1 * (σ g).val 1 0 = 0 := by
      by_cases hb : (σ g).val 0 1 = 0
      · rw [hb, zero_mul]
      · rw [sep g hb, mul_zero]
    have diag g : (σ g).val 0 0 ≠ 0 := by
      have hd : (σ g).val.det ≠ 0 := (GeneralLinearGroup.det (σ g)).ne_zero
      rw [Matrix.det_fin_two, zero, sub_zero] at hd
      exact (mul_ne_zero_iff.mp hd).1
    have lt := (mul_eq_zero.mp (zero t)).resolve_right ht
    have ls := sep s hs
    have impossible := zero (t*s)
    simp only [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, lt, ls,
      zero_mul, mul_zero, add_zero] at impossible
    exact (mul_ne_zero (mul_ne_zero (diag t) hs) (mul_ne_zero ht (diag s))) impossible
  obtain ⟨g, h₀₁, h₁₀⟩ := both
  refine ⟨g, fun h ↦ ?_⟩
  apply commutator_trace_regular (P⁻¹*C*P) (σ g) sep hP h₀₁ h₁₀
  let ϕ := (MulAut.conj P⁻¹).toMonoidHom
  have eq : P⁻¹*C*P = ϕ C := by simp [ϕ]
  rw [eq,show σ g = ϕ (ρ g) from rfl,← map_inv,← map_inv,← map_mul,← map_mul,← map_mul]
  exact (Matrix.trace_units_conj' P _).trans h

/-- For an irreducible odd rank-two representation, complex conjugation can be used
as the first element of a commutator detecting irreducibility. -/
theorem exists_commutator_trace_ne_two_of_odd_irreducible {G K : Type}
    [Group G] [Field K] [CharZero K] (ρ : G →* GL (Fin 2) K)
    (hirr : ∀ V : Submodule K (Fin 2 → K),
      (∀ g x, x ∈ V → (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤)
    (c : G) (hc : c*c = 1) (hodd : (ρ c).val.det = -1) :
    ∃ g : G, (ρ (c*g*c⁻¹*g⁻¹)).val.trace ≠ 2 := by
  classical
  obtain ⟨P, hP⟩ := conjugate_odd_involution (ρ c) (by rw [← map_mul, hc, map_one]) hodd
  obtain ⟨g,h⟩ := exists_commutator_trace_ne_two_of_regular ρ hirr (ρ c) P (by norm_num : (1 : K) ≠ -1) hP
  exact ⟨g,by simpa only [map_mul,map_inv] using h⟩

/-- A common trace at an involution detects oddness from separating weight points. -/
theorem odd_at_weight_of_separating_traces {ι R K : Type} [CommRing R] [Field K] [CharZero K]
    (point : ι → R →+* K) (sep : Function.Injective fun t : R ↦ fun i ↦ point i t)
    (C : ι → GL (Fin 2) K) (square : ∀ i, C i * C i = 1) (odd : ∀ i, (C i).val.det = -1)
    (t : R) (tr : ∀ i, point i t = (C i).val.trace) (w : R →+* K)
    (M : GL (Fin 2) K) (hM : M * M = 1) (ht : w t = M.val.trace) : M.val.det = -1 := by
  have zero : t = 0 := by
    apply sep
    funext i
    obtain ⟨P, hP⟩ := conjugate_odd_involution (C i) (square i) (odd i)
    have h := congrArg Matrix.trace hP
    rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj' P] at h
    change point i t = point i 0
    rw [map_zero]
    exact (tr i).trans (h.trans (by simp [Matrix.trace_fin_two]))
  have trM : M.val.trace = 0 := ht.symm.trans (by rw [zero, map_zero])
  have sq : M.val * M.val = 1 := by rw [← Units.val_mul, hM, Units.val_one]
  have cayley := Matrix.aeval_self_charpoly M.val
  rw [Matrix.charpoly_fin_two, trM, map_zero, zero_mul, sub_zero] at cayley
  have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) K ↦ A 0 0) cayley
  simp [Polynomial.aeval_def, Polynomial.eval₂_add, sq, pow_two, Algebra.algebraMap_eq_smul_one] at e
  linear_combination e

/-- Good-prime Hecke traces at a classical cuspidal point and the auxiliary weights
supply the family-ring commutator and its nonzero test for Wiles's new-weight chart.
The classical point can be outside the auxiliary set. -/
theorem exists_hecke_commutator_at_classical_weight
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun t : R ↦ fun i ↦ point i t)
    (r : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (bad : ι → Finset (FinPlace F)) (a : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ s : Gal(Ω/F), IsFrob A v.q s → (r i s).val.trace = point i (a v))
    (w : R →+* PadicAlgCl p) (hw : Continuous w)
    (ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hρ : Continuous ρ)
    (badW : Finset (FinPlace F))
    (hgoodW : ∀ v ∉ badW, ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ s : Gal(Ω/F), IsFrob A v.q s → (ρ s).val.trace = w (a v))
    (hirr : ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤)
    (c : Gal(Ω/F)) (hc : c*c = 1) (hodd : ∀ i, (r i c).val.det = -1) :
    ∃ (g : Gal(Ω/F)) (t : R),
      (∀ i, point i t = (r i (c*g*c⁻¹*g⁻¹)).val.trace) ∧ w t ≠ 2 := by
  let points := fun i : Option ι ↦ i.elim w point
  let reps := fun i : Option ι ↦ i.elim ρ r
  let excluded := fun i : Option ι ↦ i.elim badW bad
  have continuous_points (i) : Continuous (points i) := by
    cases i with
    | none => exact hw
    | some j => exact hpoint j
  have separate : Function.Injective fun t : R ↦ fun i ↦ points i t :=
    fun _ _ e ↦ hsep (funext fun i ↦ congrFun e (some i))
  have continuous_reps (i) : Continuous (reps i) := by
    cases i with
    | none => exact hρ
    | some j => exact hr j
  obtain ⟨T, -, hT, -⟩ := exists_continuous_frobenius_interpolant points continuous_points
    separate (fun i s ↦ (reps i s).val.trace)
    (fun i ↦ (Units.continuous_val.comp (continuous_reps i)).matrix_trace) excluded a (by
      intro i v hv A hA s hs
      cases i with
      | none => exact (hgoodW v hv A hA s hs).symm
      | some j => exact (hgood j v hv A hA s hs).symm)
  have det := odd_at_weight_of_separating_traces point hsep (fun i ↦ r i c)
    (fun i ↦ by rw [← map_mul, hc, map_one]) hodd (T c) (fun i ↦ hT (some i) c)
    w (ρ c) (by rw [← map_mul, hc, map_one]) (hT none c)
  obtain ⟨g, hg⟩ := exists_commutator_trace_ne_two_of_odd_irreducible ρ hirr c hc det
  exact ⟨g, T _, fun i ↦ hT (some i) _, fun h ↦ hg ((hT none _).symm.trans h)⟩

/-- The classical cuspidal attachment supplies the receiving commutator in Wiles's
construction. The resulting chart on the new representation is the one used to
specialize the ordinary quotient at primes above the coefficient prime. -/
theorem exists_global_hilbert_representation_of_cuspidal_weight
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [TopologicalSpace R] [CompactSpace R]
    (p weight : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F))
    (ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hψ : Continuous ψ)
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (height : ∀ i, (RingHom.ker (point i)).height = 1)
    (distinct : (Set.range fun i ↦ RingHom.ker (point i)).Infinite)
    (r : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (c : Gal(Ω/F)) (hc : c*c = 1) (hodd : ∀ i, (r i c).val.det = -1)
    (badAt : ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ badAt i → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      (∀ h ∈ inertiaGroup Gal(Ω/F) A, r i h = 1) ∧
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r i g).val.charpoly = X^2 - C (point i (a v)) * X + C (point i (b v)))
    (outside : ∀ v ∉ bad, ¬ p ∣ v.q →
      (Set.range fun i : {i // v ∉ badAt i} ↦ RingHom.ker (point i.1)).Infinite)
    (w : R →+* PadicAlgCl p) (hw : Continuous w)
    (hdet : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        w (b v) = ((ψ * (cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p) ^ (weight - 1)) g : PadicAlgCl p))
    (ρ₀ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hρ₀ : Continuous ρ₀)
    (hirr : ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (ρ₀ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤)
    (badW : Finset (FinPlace F))
    (hgoodW : ∀ v ∉ badW, ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ s : Gal(Ω/F), IsFrob A v.q s → (ρ₀ s).val.trace = w (a v)) :
    ∃ ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p), Continuous ρ ∧
      (∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
        ∀ s i j, (ρ s).val i j ∈ E) ∧
      HasWilesWeightChart (fun i ↦ liftWeightPoint (point i)) r (liftWeightPoint w) ρ ∧
      (∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
        (∀ s x, x ∈ V → (ρ s).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
      (∀ s, (ρ s).val.det = ((ψ * (cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p) ^ (weight - 1)) s :
        PadicAlgCl p)) ∧
      ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
        (∀ s ∈ inertiaGroup Gal(Ω/F) A, ρ s = 1) ∧
        ∀ s : Gal(Ω/F), IsFrob A v.q s → (ρ s).val.trace = w (a v) := by
  obtain ⟨g, t, htrace, hne⟩ := exists_hecke_commutator_at_classical_weight point hpoint
    (weight_points_separate_of_infinite_height_one point height distinct) r hr badAt a (by
      intro i v hv A hA s hs
      have e := congrArg (fun f : (PadicAlgCl p)[X] ↦ f.coeff 1) ((hgood i v hv A hA).2 s hs)
      simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using e)
    w hw ρ₀ hρ₀ badW hgoodW hirr c hc hodd
  exact exists_global_hilbert_representation_at_weight p weight bad ψ hψ point hpoint height
    distinct r hr c hc hodd badAt a b hgood outside w hw hdet c g t htrace hne

end ERH.DKRibet
