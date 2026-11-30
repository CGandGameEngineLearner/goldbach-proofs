import New.Congruences.BrumerStark.HilbertRankOneRealization
import New.Congruences.BrumerStark.HilbertCharacterWeight
import New.Congruences.BrumerStark.HilbertCyclotomicInertia
import New.Congruences.BrumerStark.HilbertRayAvatar
import New.Congruences.BrumerStark.HilbertInertiaSpecialization

/-! # Irreducibility of the ordinary Hilbert representation

A stable line gives two continuous diagonal characters. The square of their
quotient comes from an even-weight algebraic Hecke character. Strict
cuspidal bounds on Frobenius roots force that quotient to have finite order. The root one on ordinary inertia,
together with the cyclotomic determinant, then contradicts unbounded
cyclotomic order at a place over the coefficient prime.
-/

open New NumberField Matrix Polynomial DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField

namespace ERH.DKRibet

/-- The two characters on a stable line and its quotient are continuous and
factor the characteristic polynomial in the original basis. -/
theorem characters_of_stable_hilbert_line {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [NormedField K]
    (r : Γ →* GL (Fin 2) K) (hc : Continuous r) (W : Submodule K (Fin 2 → K))
    (hW : ∀ g x, x ∈ W → (r g).val *ᵥ x ∈ W) (hne : W ≠ ⊥ ∧ W ≠ ⊤) :
    ∃ c d : Γ →* Kˣ, Continuous c ∧ Continuous d ∧ ∀ s,
      (r s).val.charpoly = (X - C (c s : K)) * (X - C (d s : K)) := by
  classical
  have h2 : Module.finrank K W < 2 := by simpa using Submodule.finrank_lt hne.2
  have h0 : Module.finrank K W ≠ 0 := fun h ↦ hne.1 (Submodule.finrank_eq_zero.mp h)
  obtain ⟨v, hv, hall⟩ := finrank_eq_one_iff'.mp (show Module.finrank K W = 1 by omega)
  have hv0 : (v : Fin 2 → K) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  choose c₀ hc₀ using fun g ↦ hall ⟨_, hW g v v.2⟩
  have hc1 : ∀ g, (r g : Matrix (Fin 2) (Fin 2) K) *ᵥ (v : Fin 2 → K) = c₀ g • (v : Fin 2 → K) := fun g ↦
    (congrArg Subtype.val (hc₀ g)).symm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  let c₁ : Γ →* K :=
    { toFun := c₀
      map_one' := smul_left_injective K hv0 (by simpa using (hc1 1).symm)
      map_mul' := fun s t ↦ smul_left_injective K hv0 (by
        simp only
        rw [← hc1, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hc1, Matrix.mulVec_smul, hc1, smul_smul, mul_comm]) }
  have hcc : Continuous c₁.toHomUnits := by
    refine Units.isEmbedding_val₀.continuous_iff.2 ?_
    have : Continuous fun g ↦ ((r g : Matrix (Fin 2) (Fin 2) K) *ᵥ (v : Fin 2 → K)) i / (v : Fin 2 → K) i :=
      ((continuous_apply i).comp ((Units.continuous_val.comp hc).matrix_mulVec continuous_const)).div_const _
    refine this.congr fun g ↦ ?_
    rw [hc1, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]; rfl
  have hdet : Continuous (Matrix.GeneralLinearGroup.det.comp r : Γ →* Kˣ) :=
    Units.isEmbedding_val₀.continuous_iff.2 (Units.continuous_val.comp hc).matrix_det
  refine ⟨c₁.toHomUnits, Matrix.GeneralLinearGroup.det.comp r / c₁.toHomUnits, hcc, hdet.div' hcc, fun s ↦ ?_⟩
  have n0 : c₀ s ≠ 0 := (c₁.toHomUnits s).ne_zero
  have e1 : ((c₁.toHomUnits s : Kˣ) : K) = c₀ s := rfl
  have e2 : (((Matrix.GeneralLinearGroup.det.comp r / c₁.toHomUnits) s : Kˣ) : K) =
      (r s : Matrix (Fin 2) (Fin 2) K).det / c₀ s := by
    rw [MonoidHom.div_apply, Units.val_div_eq_div_val, e1]; rfl
  have root : (r s).val.charpoly.IsRoot (c₀ s) := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hc1 s), hv0⟩)
  have q : c₀ s ^ 2 - (r s).val.trace * c₀ s + (r s).val.det = 0 := by
    simpa [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] using root
  have t : (r s : Matrix (Fin 2) (Fin 2) K).trace = c₀ s + (r s : Matrix (Fin 2) (Fin 2) K).det / c₀ s := by
    field_simp
    linear_combination -q
  have u : (r s : Matrix (Fin 2) (Fin 2) K).det = c₀ s * ((r s : Matrix (Fin 2) (Fin 2) K).det / c₀ s) := by
    field_simp
  rw [e1, e2, Matrix.charpoly_fin_two, t]
  conv_lhs => rw [u]
  rw [← u, map_add (f := _)]
  conv_lhs => enter [2]; rw [u, map_mul]
  ring

/-- A Frobenius ratio in the strict cuspidal range has finite order when its
square is realized by an even-weight algebraic Hecke character. -/
theorem finite_order_of_hilbert_frobenius_ratio
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p →+* ℂ)
    (δ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hδ : Continuous δ) (θ : AlgHeckeChar F)
    (evenWeight : ∀ σ, Even (θ.infinityType σ)) (bad : Finset (FinPlace F))
    (matchFrob : ∀ v ∉ bad, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ι (δ g : PadicAlgCl p) ^ 2 = (θ.character (locIdele v (uniformizer v)) : ℂ))
    (bounds : ∀ v ∉ bad, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      (v.q : ℝ)⁻¹ < ‖ι (δ g : PadicAlgCl p)‖ ∧ ‖ι (δ g : PadicAlgCl p)‖ < v.q) :
    IsOfFinOrder δ := by
  obtain ⟨v, hv, -, A, hA, g, -, hg, -⟩ := New.chebotarev (K := F) isOpen_univ Set.univ_nonempty bad.finite_toSet
  have hnorm : finIdeleAbs (locIdele v (uniformizer v)) = (v.q : ℝ)⁻¹ := by
    rw [finIdeleAbs_locIdele, norm_locField_eq_q_zpow (Units.ne_zero _), v_uniformizer]
    simp
  have hB := bounds v hv A hA g hg
  have em := matchFrob v hv A hA g hg
  have hq : (1 : ℝ) < v.q := by exact_mod_cast v.one_lt_q
  have hh := finite_order_hilbert_character_of_root_ratio θ (locIdele v (uniformizer v)) (RingHom.id ℂ)
    (by rw [hnorm]; exact inv_lt_one_of_one_lt₀ hq) evenWeight
    (by rw [RingHom.id_apply, ← em, norm_pow, hnorm]; exact pow_lt_pow_left₀ hB.1 (by positivity) (by decide))
    (by rw [RingHom.id_apply, ← em, norm_pow, hnorm, inv_inv]; exact pow_lt_pow_left₀ hB.2 (norm_nonneg _) (by decide))
  obtain ⟨N, hN, hθ⟩ := hh.2.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * N, Nat.mul_pos (by decide) hN, MonoidHom.ext fun s ↦ ?_⟩
  by_contra hne
  have ho := isOpen_ne_fun (hδ.pow (2 * N)) (continuous_const (y := (1 : (PadicAlgCl p)ˣ)))
  obtain ⟨w, hw, -, B, hB, t, ht, hf, -⟩ := New.chebotarev ho ⟨s, hne⟩ bad.finite_toSet
  apply ht
  apply Units.ext
  apply ι.injective
  change ι ((δ t : PadicAlgCl p) ^ (2 * N)) = ι 1
  rw [map_pow, map_one, pow_mul, matchFrob w hw B hB t hf]
  exact congrArg (fun f : (𝔸f F)ˣ →* ℂˣ ↦ (f (locIdele w (uniformizer w)) : ℂ)) hθ

/-- If the determinant is a finite character times a cyclotomic power and the
two constituents have a root one on inertia after a power, their ratio has a
single signed cyclotomic weight on the entire inertia group after a power. -/
theorem hilbert_diagonal_inertial_weight {G K : Type*} [Group G] [Field K]
    (I : Subgroup G) (r : G →* GL (Fin 2) K) (ψ ε c d : G →* Kˣ) (w : ℕ)
    (hψ : IsOfFinOrder ψ) (det : ∀ t, (r t).val.det = (ψ t : K) * (ε t : K) ^ w)
    (split : ∀ t, (r t).val.charpoly = (X - C (c t : K)) * (X - C (d t : K)))
    {e : ℕ} (he : 0 < e) (hroot : ∀ t ∈ I, (r (t ^ e)).val.charpoly.IsRoot 1) :
    ∃ (m : ℤ) (E : ℕ), 0 < E ∧ (m = w ∨ m = -(w : ℤ)) ∧
      ∀ t ∈ I, ((c / d) t / ε t ^ m) ^ E = 1 := by
  have roots (t : G) (ht : t ∈ I) : c t ^ e = 1 ∨ d t ^ e = 1 := by
    have H := hroot t ht
    rw [split] at H
    simp only [Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, map_pow] at H
    exact H.imp (fun h ↦ Units.ext h.symm) fun h ↦ Units.ext h.symm
  have same : (∀ t ∈ I, c t ^ e = 1) ∨ ∀ t ∈ I, d t ^ e = 1 := by
    by_contra! h
    obtain ⟨⟨s, hs, hc⟩, t, ht, hd⟩ := h
    have hds := (roots s hs).resolve_left hc
    have hct := (roots t ht).resolve_right hd
    rcases roots (s * t) (I.mul_mem hs ht) with H | H
    · exact hc (by simpa [map_mul, mul_pow, hct] using H)
    · exact hd (by simpa [map_mul, mul_pow, hds] using H)
  obtain ⟨J, hJ, hkill⟩ := hψ.exists_pow_eq_one
  have prod (t : G) : c t ^ (e * J) * d t ^ (e * J) = (ε t ^ w) ^ (e * J) := by
    have poly := congrArg (fun f : K[X] ↦ f.eval 0) (split t)
    have eqn : ψ t * ε t ^ w = c t * d t := by
      apply Units.ext
      simpa [Matrix.charpoly_fin_two, det, Polynomial.eval_mul] using poly
    have kill : ψ t ^ J = 1 := DFunLike.congr_fun hkill t
    rw [← mul_pow, ← eqn, mul_pow, show ψ t ^ (e * J) = 1 by rw [Nat.mul_comm, pow_mul, kill, one_pow], one_mul]
  rcases same with hc | hd
  · refine ⟨-(w : ℤ), e * J, Nat.mul_pos he hJ, Or.inr rfl, fun t ht ↦ ?_⟩
    have h : c t ^ (e * J) = 1 := by rw [pow_mul, hc t ht, one_pow]
    have H := prod t
    rw [h, one_mul] at H
    simp only [MonoidHom.div_apply, div_pow, h, H, _root_.zpow_neg, zpow_natCast, inv_pow, one_div, div_self']
  · refine ⟨(w : ℤ), e * J, Nat.mul_pos he hJ, Or.inl rfl, fun t ht ↦ ?_⟩
    have h : d t ^ (e * J) = 1 := by rw [pow_mul, hd t ht, one_pow]
    have H := prod t
    rw [h, mul_one] at H
    simp only [MonoidHom.div_apply, div_pow, h, H, zpow_natCast, div_one, div_self']

/-- The local root one and the Hilbert determinant exclude a finite-order
ratio between the two diagonal characters. Only an inertia polynomial is
needed at the classical point, before constructing its ordinary filtration. -/
theorem no_finite_hilbert_diagonal_ratio
    {F : Type} [Field F] [NumberField F] [Algebra F Ω] {p w : ℕ} [Fact p.Prime] (hw : 0 < w)
    (r : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hψ : IsOfFinOrder ψ)
    (det : ∀ g, (r g).val.det = (ψ g : PadicAlgCl p) * (cyclotomicCharIn (PadicAlgCl p) Ω p g : PadicAlgCl p) ^ w)
    (inert : ∀ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal → ∃ e : ℕ, 0 < e ∧
      ∀ t ∈ inertiaGroup Gal(Ω/F) (placeOver v), (r (t ^ e)).val.charpoly.IsRoot 1)
    (c d : Gal(Ω/F) →* (PadicAlgCl p)ˣ)
    (split : ∀ g, (r g).val.charpoly = (X - C (c g : PadicAlgCl p)) * (X - C (d g : PadicAlgCl p))) :
    ¬ IsOfFinOrder (c / d) := by
  rintro hcd
  obtain ⟨N, hN, h⟩ := hcd.exists_pow_eq_one
  obtain ⟨J, hJ, ψkill⟩ := hψ.exists_pow_eq_one
  obtain ⟨v, hv, hlarge⟩ := exists_hilbert_inertia_of_unbounded_cyclotomic_order F p
  obtain ⟨e, he, hroot⟩ := inert v hv
  obtain ⟨t, ht, hne⟩ := hlarge (J * e * w * N) (by positivity)
  let s := (t ^ J) ^ e
  have ψone : ψ s = 1 := by
    have H : ψ t ^ J = 1 := DFunLike.congr_fun ψkill t
    simp [s, H]
  have roots : (1 : PadicAlgCl p) = c s ∨ (1 : PadicAlgCl p) = d s := by
    have H := hroot (t ^ J) ((inertiaGroup Gal(Ω/F) (placeOver v)).pow_mem ht J)
    change (r s).val.charpoly.IsRoot 1 at H
    simpa [split, Polynomial.IsRoot.def, sub_eq_zero] using H
  have equal : (c s : PadicAlgCl p) ^ N = (d s : PadicAlgCl p) ^ N := by
    have eqn : (c s / d s) ^ N = 1 := DFunLike.congr_fun h s
    rw [div_pow, div_eq_one] at eqn
    exact congrArg Units.val eqn
  have factors : (r s).val.det = (c s : PadicAlgCl p) * (d s : PadicAlgCl p) := by
    have eqn := congrArg (fun f : (PadicAlgCl p)[X] ↦ f.eval 0) (split s)
    simpa [Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul] using eqn
  have killed : (r s).val.det ^ N = 1 := by
    rw [factors, mul_pow]
    rcases roots with H | H
    · rw [← equal, ← H, one_pow, one_mul]
    · rw [equal, ← H, one_pow, one_mul]
  rw [det, ψone, Units.val_one, one_mul] at killed
  let z : PadicAlgCl p := cyclotomicCharIn (PadicAlgCl p) Ω p t
  have zpow : z ^ (J * e * w * N) = 1 := by
    simpa only [s, map_pow, Units.val_pow_eq_pow_val, pow_mul] using killed
  apply hne
  apply Units.ext
  apply Subtype.ext
  apply (algebraMap ℚ_[p] (PadicAlgCl p)).injective
  change (algebraMap ℚ_[p] (PadicAlgCl p)) (((cyclotomicChar Ω p t : ℤ_[p]) : ℚ_[p]) ^ (J * e * w * N)) = (algebraMap ℚ_[p] (PadicAlgCl p)) 1
  rw [map_pow, map_one]
  exact zpow

/-- The native cuspidal irreducibility test. A strict Frobenius root-ratio bound
excludes every stable line. Its diagonal quotient is locally cyclotomic, so
its square has an even-weight algebraic Hecke realization. -/
theorem irreducible_hilbert_representation_of_cuspidal_ratios
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p w : ℕ} [Fact p.Prime] (hw : 0 < w) (ι : PadicAlgCl p →+* ℂ)
    (r : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : Continuous r)
    (ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hψ : IsOfFinOrder ψ)
    (det : ∀ g, (r g).val.det = (ψ g : PadicAlgCl p) * (cyclotomicCharIn (PadicAlgCl p) Ω p g : PadicAlgCl p) ^ w)
    (inert : ∀ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal → ∃ e : ℕ, 0 < e ∧
      ∀ t ∈ inertiaGroup Gal(Ω/F) (placeOver v), (r (t ^ e)).val.charpoly.IsRoot 1)
    (bad : Finset (FinPlace F))
    (bound : ∀ v ∉ bad, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ∀ x y : (PadicAlgCl p)ˣ, (r g).val.charpoly.IsRoot (x : PadicAlgCl p) →
        (r g).val.charpoly.IsRoot (y : PadicAlgCl p) → ‖ι (x : PadicAlgCl p)‖ < v.q * ‖ι (y : PadicAlgCl p)‖) :
    ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (r g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  classical
  intro V hV
  by_contra! hproper
  obtain ⟨c, d, hc, hd, split⟩ := characters_of_stable_hilbert_line r hr V hV hproper
  obtain ⟨θ, S, hEven, hmatch⟩ := hilbert_rank_one_realization ι (c / d) (hc.div' hd) (by
    intro v hv
    obtain ⟨e, he, ei⟩ := inert v hv
    obtain ⟨m, M, hM, -, hin⟩ := hilbert_diagonal_inertial_weight _ r ψ _ c d w hψ det split he ei
    exact ⟨m, M, hM, hin⟩)
  apply no_finite_hilbert_diagonal_ratio hw r ψ hψ det inert c d split
  apply finite_order_of_hilbert_frobenius_ratio ι (c / d) (hc.div' hd) θ hEven (bad ∪ S)
    (fun v hv ↦ hmatch v (fun h ↦ hv (Finset.mem_union_right _ h)))
  intro v hv A hA g hg
  have bd := bound v (fun h ↦ hv (Finset.mem_union_left _ h)) A hA g hg
  have h₁ : (r g).val.charpoly.IsRoot (c g : PadicAlgCl p) := by simp [split, Polynomial.IsRoot.def]
  have h₂ : (r g).val.charpoly.IsRoot (d g : PadicAlgCl p) := by simp [split, Polynomial.IsRoot.def]
  have hd0 : 0 < ‖ι (d g : PadicAlgCl p)‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr (d g).ne_zero)
  have hq : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
  rw [MonoidHom.div_apply, Units.val_div_eq_div_val, map_div₀, norm_div]
  constructor
  · rw [← one_div, div_lt_div_iff₀ hq hd0, one_mul, mul_comm]
    exact bd _ _ h₂ h₁
  · exact (div_lt_iff₀ hd0).mpr (bd _ _ h₁ h₂)

end ERH.DKRibet
