import Lib.ClassField.GaloisCohomology.ContinuousCocycles

/-! # The upper-right cocycle of the ordinary Hilbert family

In Dasgupta–Kakde §9.2–9.3 the representation is over the product of coefficient
fields. Only its traces are initially in the integral Hecke algebra. The distinguished
element has two integrally separated eigenvalues. Its two trace equations therefore
recover both diagonal entries in the Hecke algebra and compute their residues.
-/

namespace ERH.DKRibet

open Matrix New

variable {G T K W : Type*} [Group G] [CommRing T] [CommRing K] [Algebra T K] [CommRing W]

/-- Equations (117)–(120), simultaneously in the coefficient algebra and its congruence
quotient. No integrality of the individual matrix entries is assumed. -/
theorem diagonal_of_traces (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (trace : G → T) (htrace : ∀ g, algebraMap T K (trace g) = (ρ g).trace)
    (τ : G) (l₁ l₂ : T) (hτ : ρ τ = !![algebraMap T K l₁, 0; 0, algebraMap T K l₂])
    (hunit : IsUnit (l₁ - l₂)) (φ : T →+* W) (α δ : G →* Tˣ)
    (hl₁ : φ l₁ = φ (α τ)) (hl₂ : φ l₂ = φ (δ τ))
    (hres : ∀ g, φ (trace g) = φ (α g) + φ (δ g)) :
    ∃ a d : G → T, ∀ g,
      algebraMap T K (a g) = ρ g 0 0 ∧ algebraMap T K (d g) = ρ g 1 1 ∧
      φ (a g) = φ (α g) ∧ φ (d g) = φ (δ g) := by
  obtain ⟨u, hu⟩ := hunit
  let a (g : G) : T := ↑u⁻¹ * (trace (g * τ) - l₂ * trace g)
  refine ⟨a, fun g ↦ trace g - a g, fun g ↦ ?_⟩
  have hsolve (g : G) : (l₁-l₂) * a g = trace (g * τ) - l₂ * trace g := by
    rw [← hu]; simp [a, ← mul_assoc]
  have hk : algebraMap T K (a g) = ρ g 0 0 := by
    apply (IsUnit.map (algebraMap T K) (hu ▸ u.isUnit)).mul_right_inj.mp
    have h := congrArg (algebraMap T K) (hsolve g)
    simp only [map_mul, map_sub, htrace, hτ, trace_fin_two] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [map_sub]
    linear_combination h
  have hw : φ (a g) = φ (α g) := by
    apply (IsUnit.map φ (hu ▸ u.isUnit)).mul_right_inj.mp
    have h := congrArg φ (hsolve g)
    simp only [map_mul, map_sub, hres, hl₁, hl₂, Units.val_mul] at h
    rw [map_sub, hl₁, hl₂]
    linear_combination h
  exact ⟨hk, by simp [htrace, trace_fin_two, hk], hw, by simp [hres, hw]⟩

/-- Equation (121). The quotient map need only kill `I B₀` on the actual upper-right
generators. The ambient B may also contain the local ordinary ratios. -/
theorem upperRight_cocycle (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (B : Submodule T K) (hb : ∀ g, ρ g 0 1 ∈ B) {V : Type*} [AddCommGroup V] [Module T V]
    (q : B →ₗ[T] V) (α δ : G →* Tˣ) (φ : T →+* W)
    (hkill : ∀ t : T, φ t = 0 → ∀ g, t • q ⟨ρ g 0 1, hb g⟩ = 0)
    {a d : G → T} (had : ∀ g, algebraMap T K (a g) = ρ g 0 0 ∧
      algebraMap T K (d g) = ρ g 1 1 ∧ φ (a g) = φ (α g) ∧ φ (d g) = φ (δ g)) :
    let κ (g : G) := ((↑(δ g)⁻¹ : T) • q ⟨ρ g 0 1, hb g⟩)
    ∀ g h, κ (g * h) = κ g + (↑((α / δ) g) : T) • κ h := by
  let b (g : G) : B := ⟨ρ g 0 1, hb g⟩
  have hm (g h : G) : b (g * h) = a g • b h + d h • b g := by
    apply Subtype.ext
    change ρ (g * h) 0 1 = a g • ρ h 0 1 + d h • ρ g 0 1
    simp only [Algebra.smul_def]
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (had g).1, (had h).2.1]
    ring
  have ha (g h : G) : a g • q (b h) = (↑(α g) : T) • q (b h) :=
    sub_eq_zero.mp (by rw [← sub_smul]; exact hkill _ (by simp [(had g).2.2.1]) h)
  have hd (g h : G) : d h • q (b g) = (↑(δ h) : T) • q (b g) :=
    sub_eq_zero.mp (by rw [← sub_smul]; exact hkill _ (by simp [(had h).2.2.2]) g)
  intro κ g h
  change (↑(δ (g * h))⁻¹ : T) • q (b (g * h)) = _
  rw [hm, map_add, map_smul, map_smul, ha g h, hd g h]
  change _ = (↑(δ g)⁻¹ : T) • q (b g) +
    (↑(α g / δ g) : T) • ((↑(δ h)⁻¹ : T) • q (b h))
  rw [map_mul, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
  congr 2
  · exact congrArg Units.val (show (δ g * δ h)⁻¹ * δ h = (δ g)⁻¹ by simp [mul_comm])
  · exact congrArg Units.val (show (δ g * δ h)⁻¹ * α g = (α g / δ g) * (δ h)⁻¹ by
      simp [div_eq_mul_inv, mul_assoc, mul_comm])

/-- The normalized class is unramified on every subgroup on which the original
representation is trivial. This remains true after passage to any quotient. -/
theorem upperRight_eq_zero_of_trivial (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (B : Submodule T K) (hb : ∀ g, ρ g 0 1 ∈ B) {V : Type*} [AddCommGroup V] [Module T V]
    (q : B →ₗ[T] V) (δ : G →* Tˣ) {g : G} (hg : ρ g = 1) :
    (↑(δ g)⁻¹ : T) • q ⟨ρ g 0 1, hb g⟩ = 0 := by
  have h : (⟨ρ g 0 1, hb g⟩ : B) = 0 := Subtype.ext (by simp [hg])
  rw [h, map_zero, smul_zero]

/-- The upper-right class as an element of the library's continuous cocycle module. The
finite quotient reads the upper-right entry after normalization inside the coefficient algebra.
Only continuity of this quotient map and the two original coefficient functions is used. -/
theorem exists_ribet_cocycle [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (trace : G → T)
    (htrace : ∀ g, algebraMap T K (trace g) = (ρ g).trace)
    (τ : G) (l₁ l₂ : T) (hτ : ρ τ = !![algebraMap T K l₁, 0; 0, algebraMap T K l₂])
    (hunit : IsUnit (l₁ - l₂)) (φ : T →+* W) (α δ : G →* Tˣ)
    (hl₁ : φ l₁ = φ (α τ)) (hl₂ : φ l₂ = φ (δ τ))
    (hres : ∀ g, φ (trace g) = φ (α g) + φ (δ g))
    (B : Submodule T K) (hb : ∀ g, ρ g 0 1 ∈ B) {V : Type*} [AddCommGroup V] [Module T V]
    [TopologicalSpace V] [DiscreteTopology V] (q : B →ₗ[T] V) (hq : Continuous q)
    (hkill : ∀ t : T, φ t = 0 → ∀ g, t • q ⟨ρ g 0 1, hb g⟩ = 0)
    (hρ : Continuous fun g ↦ ρ g 0 1)
    (hδ : Continuous fun g ↦ algebraMap T K (↑(δ g)⁻¹ : T)) :
    ∃ κ : Z1 (charRep V (α / δ)), ∀ g, κ.val g = (↑(δ g)⁻¹ : T) • q ⟨ρ g 0 1, hb g⟩ := by
  obtain ⟨a, d, had⟩ := diagonal_of_traces ρ trace htrace τ l₁ l₂ hτ hunit φ α δ hl₁ hl₂ hres
  let b (g : G) : B := ⟨ρ g 0 1, hb g⟩
  refine ⟨⟨fun g ↦ (↑(δ g)⁻¹ : T) • q (b g), ?_, ?_⟩, fun _ ↦ rfl⟩
  · simp_rw [← q.map_smul]
    apply hq.comp
    apply continuous_induced_rng.2
    change Continuous (fun g ↦ (↑(δ g)⁻¹ : T) • ρ g 0 1)
    simp only [Algebra.smul_def]
    exact hδ.mul hρ
  · exact upperRight_cocycle ρ B hb q α δ φ hkill had

/-- The identity (116) from the first column of the ordinary basis. The lower entry of the
first column is a unit in the *product* of fields. The matrix representation itself need
not be integral, and neither does the change of basis. -/
theorem ordinary_upperRight {D M : Matrix (Fin 2) (Fin 2) K} {eigen : K}
    (v : Kˣ) (hv : M 1 0 = v)
    (hline : (D * M) 0 0 = eigen * M 0 0) :
    D 0 1 = (M 0 0 * ↑v⁻¹) * (eigen - D 0 0) := by
  apply v.mul_left_inj.1
  rw [Matrix.mul_apply, Fin.sum_univ_two, hv] at hline
  calc D 0 1 * (v : K) = eigen * M 0 0 - D 0 0 * M 0 0 := by linear_combination hline
       _ = M 0 0 * (eigen - D 0 0) := by ring
       _ = M 0 0 * (eigen - D 0 0) * (↑v⁻¹ * (v : K)) := by simp
       _ = _ := by ring

/-- If τ has zero upper-right coefficient, its commutators produce the full span
of the normalized cocycle on the kernel of any abelian quotient. This is the
surjectivity argument for the class group in Corollary 9.6. At complex conjugation
the multiplier is −2, hence a unit at the odd primes. -/
theorem span_restricted_cocycle {V Q : Type*} [AddCommGroup V] [Module T V] [CommGroup Q]
    (π : G →* Q) (χ : G →* Tˣ) (κ : G → V)
    (hm : ∀ g h, κ (g*h) = κ g + (χ g : T) • κ h) (τ : G)
    (hτ : κ τ = 0) (hu : IsUnit ((χ τ : T) - 1)) :
    Submodule.span T (κ '' (π.ker : Set G)) = Submodule.span T (Set.range κ) := by
  apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
  apply Submodule.span_le.2
  rintro _ ⟨g, rfl⟩
  let c := (τ * g) * (g * τ)⁻¹
  have hc : π c = 1 := by simp only [c, map_mul, map_inv]; rw [mul_comm (π g) (π τ), mul_inv_cancel]
  have hχ : χ c = 1 := by simp only [c, map_mul, map_inv]; rw [mul_comm (χ g) (χ τ), mul_inv_cancel]
  have hcg : c * (g * τ) = τ * g := by dsimp only [c]; rw [mul_assoc, inv_mul_cancel, mul_one]
  have hval : κ c = ((χ τ : T) - 1) • κ g := by
    have h := congrArg κ hcg
    rw [hm c, hm g τ, hm τ g, hτ, hχ] at h
    simp only [Units.val_one, one_smul, smul_zero, add_zero, zero_add] at h
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq h
  have hmem := Submodule.subset_span (R := T)
    (show κ c ∈ κ '' (π.ker : Set G) from ⟨c, hc, rfl⟩)
  obtain ⟨v, hv⟩ := hu
  rw [hval, ← hv] at hmem
  simpa [smul_smul] using
    (Submodule.span T (κ '' (π.ker : Set G))).smul_mem (↑v⁻¹ : T) hmem

/-- The congruence, exceptional inertia and precision relations defining B_p in §9.4.
The ambient B is allowed to contain the ordinary ratios at primes in Σ. -/
def ordinaryRelations {B : Type*} [AddCommGroup B] [Module T B]
    (φ : T →+* W) (exceptional : Set B) (precision : T) : Submodule T B :=
  (RingHom.ker φ • (⊤ : Submodule T B)) ⊔ Submodule.span T exceptional ⊔
    (Ideal.span {precision} • (⊤ : Submodule T B))

/-- For the physical quotient the congruence kernel kills every generator. -/
theorem ordinaryRelations_kill {B : Type*} [AddCommGroup B] [Module T B]
    (φ : T →+* W) (exceptional : Set B) (precision : T) {t : T} (ht : φ t = 0) (b : B) :
    t • (ordinaryRelations φ exceptional precision).mkQ b = 0 := by
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact (le_sup_left.trans le_sup_left : RingHom.ker φ • (⊤ : Submodule T B) ≤
    ordinaryRelations φ exceptional precision) (Submodule.smul_mem_smul ht Submodule.mem_top)

/-- The local images used to define B_p really are unramified after quotienting.
They may be nonzero in the unreduced upper-right module. -/
theorem ordinaryRelations_kill_exceptional {B : Type*} [AddCommGroup B] [Module T B]
    (φ : T →+* W) (exceptional : Set B) (precision : T) {b : B} (hb : b ∈ exceptional) :
    (ordinaryRelations φ exceptional precision).mkQ b = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    ((le_sup_right.trans le_sup_left : Submodule.span T exceptional ≤
      ordinaryRelations φ exceptional precision) (Submodule.subset_span hb))

/-- Local triviality in (123). If v belongs to Σ, its ordinary line ratio r is in B.
The upper-left character in the ordinary basis and the global upper-left matrix entry
reduce respectively to δ and 1. The normalized class is the coboundary of −r. -/
theorem ordinary_local_coboundary {B : Type*} [AddCommGroup B] [Module T B]
    (φ : T →+* W) (exceptional : Set B) (precision : T) (r : B) (η a : T) (δ : Tˣ)
    (hη : φ η = φ δ) (ha : φ a = 1) :
    let q := (ordinaryRelations φ exceptional precision).mkQ
    (↑δ⁻¹ : T) • q ((η - a) • r) = (↑δ⁻¹ : T) • (-q r) - (-q r) := by
  intro q
  have heq : (η - a) • q r = (↑δ - 1 : T) • q r := sub_eq_zero.mp (by
    rw [← sub_smul]
    exact ordinaryRelations_kill φ exceptional precision (by simp [hη, ha]) r)
  rw [map_smul, heq, sub_smul, one_smul, smul_sub, smul_smul]
  simp
  abel

end ERH.DKRibet
