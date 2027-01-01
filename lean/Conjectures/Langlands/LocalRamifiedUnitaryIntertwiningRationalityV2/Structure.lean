import Mathlib

namespace LocalV2

open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open Submodule

/-- A weakly finitely supported family of nonzero vectors has finite index set.
The first functional controls an independent spanning subfamily. Positivity
then makes the finitely many pairings with that subfamily separate the rest. -/
theorem finite_of_dual_support {ι V : Type} [AddCommGroup V] [Module ℂ V]
    (x : ι → V) (hx : ∀ i, x i ≠ 0)
    (B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ)) (hB : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hs : ∀ φ : V →ₗ[ℂ] ℂ, Set.Finite {i | φ (x i) ≠ 0}) : Finite ι := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ x
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hli.linearIndepOn_univ
  have hk : Finite κ := by
    apply Set.finite_univ_iff.mp
    refine (hs f).of_injOn (f := a) ?_ ha.injOn
    intro j _
    exact (hf j (Set.mem_univ j)).trans_ne one_ne_zero
  apply Set.finite_univ_iff.mp
  refine (Set.finite_iUnion (fun j : κ => hs (B.flip (x (a j))))).subset ?_
  intro i _
  by_contra hout
  have hle : span ℂ (Set.range (x ∘ a)) ≤ LinearMap.ker (B (x i)) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      by_contra h
      exact hout (Set.mem_iUnion.mpr ⟨j, h⟩))
  rw [hspan] at hle
  have hz := LinearMap.mem_ker.mp (hle (subset_span (Set.mem_range_self i)))
  have hp := hB _ (hx i)
  rw [hz] at hp
  exact lt_irrefl _ hp

theorem finite_cosets {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (τ : G →* (V ≃ₗ[ℂ] V)) (hne : Nontrivial V)
    (B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ)) (hB : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hs : ∀ (v : V) (φ : V →ₗ[ℂ] ℂ),
      Set.Finite {c : G ⧸ H | φ (τ (Quotient.out c) v) ≠ 0}) : H.FiniteIndex := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr
    (finite_of_dual_support (fun c : G ⧸ H => τ c.out v)
      (fun c => (τ c.out).map_ne_zero_iff.mpr hv) B hB (hs v))

section Diagonal

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

/-- An integral inverse in an extension would turn a nonunit of the
power-series ring into a unit, since injective integral maps reflect units. -/
theorem uniformizer (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :
    ∃ t : LaurentSeries k, algebraMap (LaurentSeries k) K t ≠ 0 ∧
      ¬ IsIntegral (LaurentSeries.powerSeries_as_subring k)
        ((algebraMap (LaurentSeries k) K t)⁻¹) := by
  let R := LaurentSeries.powerSeries_as_subring k
  let e := LaurentSeries.powerSeriesEquivSubring k
  let T : R := e PowerSeries.X
  have hT : T ≠ 0 := e.map_ne_zero_iff.mpr PowerSeries.X_ne_zero
  have hn : ¬ IsUnit T := by
    intro h
    have hu : IsUnit (PowerSeries.X : PowerSeries k) := by
      simpa only [T, RingEquiv.symm_apply_apply] using h.map e.symm
    simpa using hu.map PowerSeries.constantCoeff
  have ht : algebraMap (LaurentSeries k) K T ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap (LaurentSeries k) K).injective).mpr
      (fun h => hT (Subtype.ext h))
  refine ⟨T, ht, fun hi => hn ?_⟩
  let S := integralClosure R K
  let y : S := ⟨_, (mem_integralClosure_iff R K).mpr hi⟩
  have hfaith : FaithfulSMul R S := by
    apply (faithfulSMul_iff_algebraMap_injective R S).mpr
    intro a b hab
    exact Subtype.ext ((algebraMap (LaurentSeries k) K).injective
      (congrArg (fun x : S => (x : K)) hab))
  let : Algebra.IsIntegral R S := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
  let : IsLocalHom (algebraMap R S) := Algebra.IsIntegral.isLocalHom R S
  apply isUnit_of_map_unit (algebraMap R S) T
  exact IsUnit.of_mul_eq_one y (Subtype.ext (mul_inv_cancel₀ ht))

abbrev anti (n : ℕ) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => if i.val + j.val + 1 = n then 1 else 0)

abbrev smallGroup (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :=
  Subgroup.closure {g : Matrix.GeneralLinearGroup (Fin n) K |
    (g.val.map σ).transpose * anti n K * g.val = anti n K}

noncomputable abbrev smallCompact (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (smallGroup σ n) :=
  ((Matrix.GeneralLinearGroup.map
    (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring.subtype).range).comap
      (smallGroup σ n).subtype

theorem rank_lt_two (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ)
    (hi : (smallCompact σ n).FiniteIndex) : n < 2 := by
  by_contra! hn
  obtain ⟨t, ht, hni⟩ := uniformizer k K
  let z := algebraMap (LaurentSeries k) K t
  let d : Fin n → K := fun i =>
    if i.val = 0 then z⁻¹ else if i.val + 1 = n then z else 1
  have hz : z ≠ 0 := ht
  have hd (i : Fin n) : d i ≠ 0 := by unfold d; split_ifs <;> simp [hz]
  let g : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨diagonal d, diagonal (fun i => (d i)⁻¹), by
      rw [diagonal_mul_diagonal]
      simp [hd, diagonal_one], by
      rw [diagonal_mul_diagonal]
      simp [hd, diagonal_one]⟩
  have hg : g ∈ smallGroup σ n := by
    apply Subgroup.subset_closure
    change ((diagonal d).map σ).transpose * anti n K * diagonal d = anti n K
    rw [diagonal_map (map_zero σ), diagonal_transpose]
    ext i j
    rw [mul_diagonal, diagonal_mul, anti, Matrix.of_apply]
    by_cases hij : i.val + j.val + 1 = n
    · have hs : σ z = z := σ.commutes t
      simp only [hij, ↓reduceIte, mul_one]
      unfold d
      split_ifs <;> first | omega | simp [hs, hz]
    · simp [hij]
  let u : smallGroup σ n := ⟨g, hg⟩
  obtain ⟨m, hm, _, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi.index_ne_zero u
  obtain ⟨A, hA⟩ := hmem
  let i : Fin n := ⟨0, by omega⟩
  have he := congrArg (fun b : Matrix.GeneralLinearGroup (Fin n) K => b.val i i) hA
  change (A.val i i : K) = (g ^ m).val i i at he
  rw [Units.val_pow_eq_pow_val] at he
  change (A.val i i : K) = (diagonal d ^ m) i i at he
  rw [diagonal_pow, diagonal_apply_eq, Pi.pow_apply] at he
  apply hni
  apply IsIntegral.of_pow hm
  change IsIntegral _ ((d i) ^ m)
  rw [← he]
  exact (A.val i i).property

end Diagonal

theorem small_commute {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (σ : K ≃ₐ[LaurentSeries k] K) {n : ℕ} (hn : n < 2) (g h : smallGroup σ n) :
    g * h = h * g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (g.val.val * h.val.val) i j = (h.val.val * g.val.val) i j
  have he : ∀ x y : Fin n, x = y := by intro x y; omega
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [he x i, he j i, mul_comm]

section Representation

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Smoothness plus admissibility in the frozen, finite-index sense suffice
for finite dimension when the acting group is abelian. -/
theorem scalar_representation (H : Subgroup G) (τ : G →* (V ≃ₗ[ℂ] V))
    (hc : ∀ g h : G, g * h = h * g)
    (hs : ∀ v : V, ∃ L : Subgroup G, L ≤ H ∧ (L.subgroupOf H).FiniteIndex ∧
      ∀ h ∈ L, τ h v = v)
    (ha : ∀ L : Subgroup G, L ≤ H → (L.subgroupOf H).FiniteIndex →
      Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker
        ((τ h.1).toLinearMap - LinearMap.id)) : Submodule ℂ V)))
    (hirr : Nontrivial V ∧ ∀ W : Submodule ℂ V,
      (∀ h : G, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank ℂ V = 1 ∧ ∀ g : G, ∃ c : ℂ, ∀ v : V, τ g v = c • v := by
  have hn := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have comm (g h : G) (w : V) : τ g (τ h w) = τ h (τ g w) := by
    change (τ g * τ h) w = (τ h * τ g) w
    rw [← map_mul, hc, map_mul]
  obtain ⟨L, hL, hidx, hfix⟩ := hs v
  let W : Submodule ℂ V := ⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)
  have hw (x : V) : x ∈ W ↔ ∀ h : L, τ h.1 x = x := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearEquiv.coe_coe, LinearMap.id_apply, sub_eq_zero]
  have htop : W = ⊤ := by
    refine (hirr.2 W ?_).resolve_left ?_
    · intro g x hx
      exact (hw _).mpr fun h => by rw [comm, (hw _).mp hx h]
    · intro hb
      have hm := (hw v).mpr fun h => hfix h h.property
      rw [hb] at hm
      exact hv (by simpa using hm)
  have hfinite : Module.Finite ℂ W := ha L hL hidx
  have hfd : Module.Finite ℂ V :=
    Module.Finite.of_surjective W.subtype (fun x => ⟨⟨x, htop.symm ▸ mem_top⟩, rfl⟩)
  have hscalar (g : G) : ∃ c : ℂ, ∀ x, τ g x = c • x := by
    obtain ⟨c, hμ⟩ := Module.End.exists_eigenvalue (τ g).toLinearMap
    let E := Module.End.eigenspace (τ g).toLinearMap c
    have he (x : V) : x ∈ E ↔ τ g x = c • x := Module.End.mem_eigenspace_iff
    have het : E = ⊤ := by
      refine (hirr.2 E ?_).resolve_left (Module.End.hasEigenvalue_iff.mp hμ)
      intro h x hx
      exact (he _).mpr (by rw [comm, (he _).mp hx, map_smul])
    exact ⟨c, fun x => (he _).mp (by rw [het]; exact mem_top)⟩
  refine ⟨(finrank_eq_one_iff_of_ne_zero v hv).mpr ?_, hscalar⟩
  refine (hirr.2 _ ?_).resolve_left (by simpa using hv)
  intro g x hx
  obtain ⟨c, h⟩ := hscalar g
  rw [h]
  exact Submodule.smul_mem _ _ hx

end Representation

/-- The representation factors through a finite quotient. The scalar
character is unitary without any continuity assumption on that quotient. -/
theorem finite_character {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) [H.FiniteIndex] (τ : G →* (V ≃ₗ[ℂ] V)) (hne : Nontrivial V)
    (hs : ∀ v : V, ∃ L : Subgroup G, L ≤ H ∧ (L.subgroupOf H).FiniteIndex ∧
      ∀ h ∈ L, τ h v = v)
    (hc : ∀ g : G, ∃ c : ℂ, ∀ v : V, τ g v = c • v) :
    ∃ ξ : G →* ℂˣ, ξ.ker.FiniteIndex ∧ (∀ g, ‖(ξ g : ℂ)‖ = 1) ∧
      ∀ g v, τ g v = (ξ g : ℂ) • v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  choose c h using hc
  have hn (g : G) : c g ≠ 0 := by
    intro h0
    exact ((τ g).map_ne_zero_iff.mpr hv) (by rw [h, h0, zero_smul])
  let ξ : G →* ℂˣ := {
    toFun := fun g => Units.mk0 (c g) (hn g)
    map_one' := by
      apply Units.ext
      change c 1 = 1
      apply (smul_left_inj hv).mp
      rw [← h, map_one, one_smul]
      rfl
    map_mul' := by
      intro g g'
      apply Units.ext
      change c (g * g') = c g * c g'
      apply (smul_left_inj hv).mp
      rw [← h, map_mul, mul_smul, ← h, ← h]
      rfl }
  obtain ⟨L, hl, hfi, hfix⟩ := hs v
  have hl' : L.FiniteIndex := by
    apply Subgroup.finiteIndex_iff.mpr
    rw [← Subgroup.relIndex_mul_index hl]
    exact mul_ne_zero hfi.index_ne_zero H.index_ne_zero
  have hk : ξ.ker.FiniteIndex := by
    refine Subgroup.finiteIndex_of_le (H := L) ?_
    intro g hg
    change ξ g = 1
    apply Units.ext
    change c g = 1
    exact (smul_left_inj hv).mp (by rw [← h, hfix g hg, one_smul])
  refine ⟨ξ, hk, ?_, h⟩
  intro g
  obtain ⟨m, hm, _, hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hk.index_ne_zero g
  change ξ (g ^ m) = 1 at hg
  rw [map_pow] at hg
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
  rw [← norm_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, norm_one, one_pow]

section Quadratic

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem fixed_base (hdeg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (hσ : σ ≠ AlgEquiv.refl) {z : K} (hz : σ z = z) :
    ∃ a : F, algebraMap F K a = z := by
  let E : IntermediateField F K :=
    { σ.toRingHom.eqLocusField (RingHom.id K) with
      algebraMap_mem' := fun x => σ.commutes x }
  have : IsSimpleOrder (IntermediateField F K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F K (by rw [hdeg]; exact Nat.prime_two)
  rcases IsSimpleOrder.eq_bot_or_eq_top E with he | he
  · exact IntermediateField.mem_bot.mp (he ▸ (show z ∈ E from hz))
  · exfalso
    apply hσ
    ext x
    exact show x ∈ E from (by rw [he]; exact IntermediateField.mem_top)

theorem aut_involutive [Module.Finite F K] [Algebra.IsSeparable F K]
    (hdeg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K) : Function.Involutive σ := by
  have : Algebra.IsQuadraticExtension F K := ⟨hdeg⟩
  have h : σ ^ 2 = 1 := by
    rw [← hdeg, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  rw [sq] at h
  intro x
  exact congrArg (fun g : K ≃ₐ[F] K => g x) h

end Quadratic

section Integers

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

noncomputable abbrev ints (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :=
  (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring

theorem base_integral {a : LaurentSeries k} (ha : Valued.v a ≤ 1) :
    algebraMap (LaurentSeries k) K a ∈ ints k K := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k a).mp ha
  exact (integralClosure (LaurentSeries.powerSeries_as_subring k) K).algebraMap_mem
    (LaurentSeries.powerSeriesEquivSubring k f)

open Polynomial in
theorem hensel_small {x : LaurentSeries k} (hx : Valued.v x < 1) :
    ∃ a : LaurentSeries k, a ^ 2 - a + x = 0 := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x).mp hx.le
  let i := HahnSeries.ofPowerSeries ℤ k
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have hI : f ∈ I := by
    rw [show I = IsLocalRing.maximalIdeal (PowerSeries k) from
      PowerSeries.maximalIdeal_eq_span_X.symm]
    change ¬ IsUnit f
    rintro ⟨u, rfl⟩
    have hu : Valued.v (i (↑u⁻¹)) ≤ 1 :=
      (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨_, rfl⟩
    have hlt := (mul_le_of_le_one_right zero_le hu).trans_lt hx
    change Valued.v (i (u : PowerSeries k)) * Valued.v (i (↑u⁻¹)) < 1 at hlt
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one] at hlt
    exact lt_irrefl _ hlt
  let p : Polynomial (PowerSeries k) := X ^ 2 - X + C f
  have hm : p.Monic := by unfold p; monicity; decide
  have hz : p.eval 0 ∈ I := by simpa [p] using hI
  have hd : IsUnit (Ideal.Quotient.mk I (p.derivative.eval 0)) := by
    apply IsUnit.map
    simp [p]
  obtain ⟨a, ha, _⟩ := HenselianRing.is_henselian p hm 0 hz hd
  have h : a ^ 2 - a + f = 0 := by simpa [Polynomial.IsRoot, p] using ha
  exact ⟨i a, by simpa [i] using congrArg i h⟩

open Polynomial in
theorem root_integral {x : K} {t b : LaurentSeries k}
    (ht : Valued.v t ≤ 1) (hb : Valued.v b ≤ 1)
    (hx : x ^ 2 - algebraMap (LaurentSeries k) K t * x + algebraMap (LaurentSeries k) K b = 0) :
    x ∈ ints k K := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k t).mp ht
  obtain ⟨g, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k b).mp hb
  let e := LaurentSeries.powerSeriesEquivSubring k
  change IsIntegral (LaurentSeries.powerSeries_as_subring k) x
  refine ⟨X ^ 2 - C (e f) * X + C (e g), by monicity <;> decide, ?_⟩
  simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
  exact hx

theorem base_or_inv (z : LaurentSeries k) :
    algebraMap (LaurentSeries k) K z ∈ ints k K ∨
    (algebraMap (LaurentSeries k) K z)⁻¹ ∈ ints k K := by
  rcases le_total (Valued.v z) 1 with h | h
  · exact Or.inl (base_integral h)
  · right
    rw [← map_inv₀]
    exact base_integral (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

/-- In degree two the only obstruction to integral coefficients for either
the element or its inverse would put the trace strictly above both 1 and
the norm. Hensel lifting would then split its quadratic over the base. -/
theorem integral_or_inv (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (z : K) :
    z ∈ ints k K ∨ z⁻¹ ∈ ints k K := by
  by_cases hfix : σ z = z
  · obtain ⟨r, rfl⟩ := fixed_base hdeg σ hσ hfix
    exact base_or_inv r
  have hz : z ≠ 0 := fun h => hfix (by rw [h, map_zero])
  have hs := aut_involutive hdeg σ z
  obtain ⟨t, ht⟩ := fixed_base hdeg σ hσ (z := z + σ z) (by rw [map_add, hs, add_comm])
  obtain ⟨b, hb⟩ := fixed_base hdeg σ hσ (z := z * σ z) (by rw [map_mul, hs, mul_comm])
  have hsz : σ z ≠ 0 := σ.map_ne_zero_iff.mpr hz
  by_cases h₁ : Valued.v t ≤ 1 ∧ Valued.v b ≤ 1
  · exact Or.inl (root_integral h₁.1 h₁.2 (by rw [ht, hb]; ring))
  by_cases h₂ : Valued.v t ≤ Valued.v b ∧ 1 ≤ Valued.v b
  · right
    have hp := lt_of_lt_of_le zero_lt_one h₂.2
    refine root_integral (t := t / b) (b := b⁻¹) ?_ ?_ ?_
    · rw [map_div₀]; exact (div_le_one₀ hp).mpr h₂.1
    · rw [map_inv₀]; exact inv_le_one_of_one_le₀ h₂.2
    · rw [map_div₀, map_inv₀, ht, hb]
      field_simp [hz, hsz]
      ring
  have hlarge : 1 < Valued.v t ∧ Valued.v b < Valued.v t := by
    rcases le_total (Valued.v b) 1 with h | h
    · have hu := lt_of_not_ge (fun h' => h₁ ⟨h', h⟩)
      exact ⟨hu, h.trans_lt hu⟩
    · have hu := lt_of_not_ge (fun h' => h₂ ⟨h', h⟩)
      exact ⟨h.trans_lt hu, hu⟩
  have hsmall : Valued.v (b / t ^ 2) < 1 := by
    rw [map_div₀, map_pow]
    have hsq := pow_lt_pow_right₀ hlarge.1 (show 1 < (2 : ℕ) by decide)
    rw [pow_one] at hsq
    exact (div_lt_one₀ (zero_lt_one.trans (hlarge.1.trans hsq))).mpr (hlarge.2.trans hsq)
  obtain ⟨a, ha⟩ := hensel_small hsmall
  have ht0 : t ≠ 0 := by
    intro h
    have h' := hlarge.1
    rw [h, map_zero] at h'
    exact not_lt_of_ge zero_le_one h'
  have hroot : (a * t) ^ 2 - t * (a * t) + b = 0 := by
    field_simp at ha
    linear_combination ha
  let r := algebraMap (LaurentSeries k) K (a * t)
  have hr : σ r = r := σ.commutes _
  have hprod : (r - z) * (r - σ z) = 0 := by
    have he := congrArg (algebraMap (LaurentSeries k) K) hroot
    rw [map_add, map_sub, map_pow, map_mul _ t, ht, hb, map_zero] at he
    change r ^ 2 - (z + σ z) * r + z * σ z = 0 at he
    linear_combination he
  exfalso
  apply hfix
  rcases mul_eq_zero.mp hprod with h | h
  · rw [← sub_eq_zero.mp h, hr]
  · have e := sub_eq_zero.mp h
    have he : z = r := σ.injective (by rw [hr, e])
    exact e.symm.trans he.symm

end Integers

section Unitary

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

abbrev form (n : ℕ) (K : Type) [Field K] : Matrix (Fin (n + 2)) (Fin (n + 2)) K :=
  Matrix.of (fun i j => if i.val + j.val = n + 1 then 1 else 0)

abbrev bigU (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :=
  Subgroup.closure {g : Matrix.GeneralLinearGroup (Fin (n + 2)) K |
    (g.val.map σ).transpose * form n K * g.val = form n K}

noncomputable abbrev bigK (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (bigU σ n) :=
  ((Matrix.GeneralLinearGroup.map (ints k K).subtype).range).comap (bigU σ n).subtype

abbrev parabolic (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (bigU σ n) :=
  Subgroup.closure {g : bigU σ n | ∀ i : Fin (n + 2), 0 < i.val → g.val.val i 0 = 0}

theorem preserves {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : K ≃ₐ[LaurentSeries k] K) (J : Matrix ι ι K)
    {A : Matrix.GeneralLinearGroup ι K}
    (ha : A ∈ Subgroup.closure {g : Matrix.GeneralLinearGroup ι K |
      (g.val.map σ).transpose * J * g.val = J}) :
    (A.val.map σ).transpose * J * A.val = J := by
  induction ha using Subgroup.closure_induction with
  | mem a h => exact h
  | one =>
    change (Matrix.map 1 σ).transpose * J * 1 = J
    rw [Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one, one_mul, mul_one]
  | mul a b _ _ h₁ h₂ =>
    rw [GeneralLinearGroup.coe_mul, Matrix.map_mul, transpose_mul,
      mul_assoc _ _ J, ← mul_assoc _ _ b.val, mul_assoc _ _ a.val, h₁, h₂]
  | inv a _ h =>
    have he : ((a⁻¹).val.map σ).transpose * (a.val.map σ).transpose = 1 := by
      rw [← transpose_mul, ← Matrix.map_mul, show a.val * (a⁻¹).val = 1 from a.val_inv,
        Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one]
    calc
      _ = ((a⁻¹).val.map σ).transpose * ((a.val.map σ).transpose * J * a.val) *
          (a⁻¹).val := by rw [h]
      _ = J := by
        rw [← mul_assoc, ← mul_assoc, he, one_mul, mul_assoc,
          show a.val * (a⁻¹).val = 1 from a.val_inv, mul_one]

theorem compact_matrix {n : ℕ} (σ : K ≃ₐ[LaurentSeries k] K)
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (ha : ∀ i j, A i j ∈ ints k K) (hb : ∀ i j, B i j ∈ ints k K)
    (hab : A * B = 1) (hu : (A.map σ).transpose * form n K * A = form n K) :
    ∃ h ∈ bigK σ n, h.val.val = A := by
  let R := ints k K
  let a : Matrix (Fin (n + 2)) (Fin (n + 2)) R := of fun i j => ⟨_, ha i j⟩
  let b : Matrix (Fin (n + 2)) (Fin (n + 2)) R := of fun i j => ⟨_, hb i j⟩
  have he : a * b = 1 := by
    ext i j
    change ((a * b).map R.subtype) i j = ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).map R.subtype) i j
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg (fun m : Matrix (Fin (n + 2)) (Fin (n + 2)) K => m i j) hab
  let g : Matrix.GeneralLinearGroup (Fin (n + 2)) R := ⟨a, b, he, mul_eq_one_comm.mp he⟩
  let h := Matrix.GeneralLinearGroup.map R.subtype g
  have hh : h ∈ bigU σ n := Subgroup.subset_closure hu
  exact ⟨⟨h, hh⟩, ⟨g, rfl⟩, rfl⟩

theorem iwasawa_of_reduction {G : Type} [Group G] (P H : Subgroup G)
    (hr : ∀ g : G, ∃ k ∈ H, k * g ∈ P) (g : G) :
    ∃ p ∈ P, ∃ k ∈ H, g = p * k := by
  obtain ⟨k, hk, hp⟩ := hr g⁻¹
  exact ⟨_, P.inv_mem hp, k, hk, by group⟩

theorem reduce_by_swap {G : Type} [Group G] (P H : Subgroup G)
    (w : G) (hw : w ∈ H) (C : G → Prop) (hor : ∀ g, C g ∨ C (w * g))
    (hred : ∀ g, C g → ∃ k ∈ H, k * g ∈ P) (g : G) :
    ∃ k ∈ H, k * g ∈ P := by
  rcases hor g with h | h
  · exact hred g h
  · obtain ⟨k, hk, hp⟩ := hred _ h
    exact ⟨k * w, H.mul_mem hk hw, by rwa [mul_assoc]⟩

theorem choice_of_endpoints [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (a b : K) :
    (a ≠ 0 ∧ b / a ∈ ints k K) ∨ (b ≠ 0 ∧ a / b ∈ ints k K) ∨ (a = 0 ∧ b = 0) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, by rw [ha, zero_div]; exact Subring.zero_mem _⟩)
  by_cases hb : b = 0
  · exact Or.inl ⟨ha, by rw [hb, zero_div]; exact Subring.zero_mem _⟩
  rcases integral_or_inv hdeg σ hσ (b / a) with h | h
  · exact Or.inl ⟨ha, h⟩
  · exact Or.inr (Or.inl ⟨hb, by rwa [inv_div] at h⟩)

theorem swap_two (σ : K ≃ₐ[LaurentSeries k] K) :
    ∃ w ∈ bigK σ 0, w.val.val = !![0, 1; 1, 0] := by
  let A : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
  have ha : ∀ i j, A i j ∈ ints k K := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  refine compact_matrix (n := 0) σ A A ha ha ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, form, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_two (σ : K ≃ₐ[LaurentSeries k] K) (z : K) (hz : z ∈ ints k K)
    (hiso : σ z + z = 0) :
    ∃ h ∈ bigK σ 0, h.val.val = !![1, 0; -z, 1] := by
  refine compact_matrix (n := 0) σ !![1, 0; -z, 1] !![1, 0; z, 1] ?_ ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hz]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hz]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have h : σ z = -z := eq_neg_of_add_eq_zero_left hiso
    ext i j
    fin_cases i <;> fin_cases j <;> simp [form, Matrix.mul_apply, Fin.sum_univ_two, h]

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

theorem iwasawa_two (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ 0) :
    ∃ p ∈ parabolic σ 0, ∃ h ∈ bigK σ 0, g = p * h := by
  obtain ⟨w, hw, hwv⟩ := swap_two σ
  let C := fun u : bigU σ 0 => u.val.val 1 0 = 0 ∨
    (u.val.val 0 0 ≠ 0 ∧ u.val.val 1 0 / u.val.val 0 0 ∈ ints k K)
  refine iwasawa_of_reduction _ _ (reduce_by_swap _ _ w hw C ?_ ?_) g
  · intro u
    rcases choice_of_endpoints hdeg σ hσ (u.val.val 0 0) (u.val.val 1 0) with h | h | h
    · exact Or.inl (Or.inr h)
    · right
      change (w.val.val * u.val.val) 1 0 = 0 ∨ _
      right
      change (w.val.val * u.val.val) 0 0 ≠ 0 ∧
        (w.val.val * u.val.val) 1 0 / (w.val.val * u.val.val) 0 0 ∈ ints k K
      simpa [hwv, Matrix.mul_apply, Fin.sum_univ_two] using h
    · exact Or.inl (Or.inl h.2)
  · intro u hu
    have hp (v : bigU σ 0) (h : v.val.val 1 0 = 0) : v ∈ parabolic σ 0 := by
      apply Subgroup.subset_closure
      intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl 0 hi).elim
      · exact h
    rcases hu with h | ⟨ha, hz⟩
    · exact ⟨1, (bigK σ 0).one_mem, by rw [one_mul]; exact hp u h⟩
    have he := congrArg (fun A => A 0 0) (preserves σ (form 0 K) u.property)
    simp [form, Matrix.mul_apply, Fin.sum_univ_two] at he
    have hsa : σ (u.val.val 0 0) ≠ 0 := σ.map_ne_zero_iff.mpr ha
    have hiso : σ (u.val.val 1 0 / u.val.val 0 0) + u.val.val 1 0 / u.val.val 0 0 = 0 := by
      rw [map_div₀]
      field_simp
      linear_combination he
    obtain ⟨h, hh, hhv⟩ := lower_two σ _ hz hiso
    refine ⟨h, hh, hp _ ?_⟩
    change (h.val.val * u.val.val) 1 0 = 0
    simp [hhv, Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ ha]

omit [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem conjugate_integral (σ : K ≃ₐ[LaurentSeries k] K) {z : K} (hz : z ∈ ints k K) :
    σ z ∈ ints k K := by
  change IsIntegral (LaurentSeries.powerSeries_as_subring k) z at hz
  exact IsIntegral.map σ hz

theorem integral_of_prod (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (x : K)
    (hx : σ x * x ∈ ints k K) : x ∈ ints k K := by
  rcases integral_or_inv hdeg σ hσ x with h | h
  · exact h
  by_cases hx0 : x = 0
  · rw [hx0]; exact Subring.zero_mem _
  have hs : σ x ≠ 0 := σ.map_ne_zero_iff.mpr hx0
  have hm := (ints k K).mul_mem (conjugate_integral σ h) hx
  rwa [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hs, one_mul] at hm

omit [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem swap_three (σ : K ≃ₐ[LaurentSeries k] K) :
    ∃ w ∈ bigK σ 1, w.val.val = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  let A : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  have ha : ∀ i j, A i j ∈ ints k K := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  refine compact_matrix (n := 1) σ A A ha ha ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, form, Matrix.mul_apply, Fin.sum_univ_three]

theorem lower_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    (x z : K) (hz : z ∈ ints k K) (hiso : σ z + σ x * x + z = 0) :
    ∃ h ∈ bigK σ 1, h.val.val = !![1, 0, 0; -x, 1, 0; σ z, σ x, 1] := by
  have hx : x ∈ ints k K := by
    refine integral_of_prod hdeg σ hσ x ?_
    rw [show σ x * x = -(σ z + z) by linear_combination hiso]
    exact (ints k K).neg_mem ((ints k K).add_mem (conjugate_integral σ hz) hz)
  have hsx := conjugate_integral σ hx
  have hsz := conjugate_integral σ hz
  have hi := aut_involutive hdeg σ
  refine compact_matrix (n := 1) σ !![1, 0, 0; -x, 1, 0; σ z, σ x, 1]
    !![1, 0, 0; x, 1, 0; z, -σ x, 1] ?_ ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hx, hsx, hsz]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hx, hz, hsx]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination hiso
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [form, Matrix.mul_apply, Fin.sum_univ_three, hi x, hi z]
    linear_combination hiso

theorem iwasawa_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ 1) :
    ∃ p ∈ parabolic σ 1, ∃ h ∈ bigK σ 1, g = p * h := by
  obtain ⟨w, hw, hwv⟩ := swap_three σ
  let C := fun u : bigU σ 1 => (u.val.val 0 0 = 0 ∧ u.val.val 2 0 = 0) ∨
    (u.val.val 0 0 ≠ 0 ∧ u.val.val 2 0 / u.val.val 0 0 ∈ ints k K)
  refine iwasawa_of_reduction _ _ (reduce_by_swap _ _ w hw C ?_ ?_) g
  · intro u
    rcases choice_of_endpoints hdeg σ hσ (u.val.val 0 0) (u.val.val 2 0) with h | h | h
    · exact Or.inl (Or.inr h)
    · right
      right
      change (w.val.val * u.val.val) 0 0 ≠ 0 ∧
        (w.val.val * u.val.val) 2 0 / (w.val.val * u.val.val) 0 0 ∈ ints k K
      simpa [hwv, Matrix.mul_apply, Fin.sum_univ_three] using h
    · exact Or.inl (Or.inl h)
  · intro u hu
    have hp (v : bigU σ 1) (h : v.val.val 1 0 = 0) (h' : v.val.val 2 0 = 0) :
        v ∈ parabolic σ 1 := by
      apply Subgroup.subset_closure
      intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl 0 hi).elim
      · exact h
      · exact h'
    have he := congrArg (fun A => A 0 0) (preserves σ (form 1 K) u.property)
    simp [form, Matrix.mul_apply, Fin.sum_univ_three] at he
    rcases hu with ⟨ha, hc⟩ | ⟨ha, hz⟩
    · have hb : u.val.val 1 0 = 0 := by
        by_contra hb
        have hsb : σ (u.val.val 1 0) ≠ 0 := σ.map_ne_zero_iff.mpr hb
        simp [ha, hc, hb, hsb] at he
      exact ⟨1, (bigK σ 1).one_mem, by rw [one_mul]; exact hp u hb hc⟩
    have hsa : σ (u.val.val 0 0) ≠ 0 := σ.map_ne_zero_iff.mpr ha
    let x := u.val.val 1 0 / u.val.val 0 0
    let z := u.val.val 2 0 / u.val.val 0 0
    have hiso : σ z + σ x * x + z = 0 := by
      unfold z x
      rw [map_div₀, map_div₀]
      field_simp
      linear_combination he
    obtain ⟨h, hh, hhv⟩ := lower_three hdeg σ hσ x z hz hiso
    refine ⟨h, hh, hp _ ?_ ?_⟩
    · change (h.val.val * u.val.val) 1 0 = 0
      simp [hhv, x, Matrix.mul_apply, Fin.sum_univ_three, div_mul_cancel₀ _ ha]
    · change (h.val.val * u.val.val) 2 0 = 0
      have h₁ : x * u.val.val 0 0 = u.val.val 1 0 := div_mul_cancel₀ _ ha
      have h₂ : z * u.val.val 0 0 = u.val.val 2 0 := div_mul_cancel₀ _ ha
      simp [hhv, Matrix.mul_apply, Fin.sum_univ_three]
      rw [← h₁, ← h₂]
      linear_combination u.val.val 0 0 * hiso

theorem iwasawa (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {n : ℕ} (hn : n < 2) (g : bigU σ n) :
    ∃ p ∈ parabolic σ n, ∃ h ∈ bigK σ n, g = p * h := by
  interval_cases n
  · exact iwasawa_two hdeg σ hσ g
  · exact iwasawa_three hdeg σ hσ g

end Unitary

section Congruence

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

open Polynomial in
theorem infinite_order_unit (σ : K ≃ₐ[LaurentSeries k] K) :
    ∃ a : K, a ≠ 0 ∧ a ∈ ints k K ∧ a⁻¹ ∈ ints k K ∧ σ a = a ∧
      ∀ m : ℕ, 0 < m → a ^ m ≠ 1 := by
  let f := (PowerSeries.X + 1 : PowerSeries k)
  have hu : IsUnit f := by simp [f, PowerSeries.isUnit_iff_constantCoeff]
  let j := (algebraMap (LaurentSeries k) K).comp (HahnSeries.ofPowerSeries ℤ k)
  have hj : Function.Injective j :=
    (algebraMap (LaurentSeries k) K).injective.comp HahnSeries.ofPowerSeries_injective
  have hjm (g : PowerSeries k) : j g ∈ ints k K :=
    base_integral ((LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨g, rfl⟩)
  refine ⟨j f, (hu.map j).ne_zero, hjm f, ?_, σ.commutes _, ?_⟩
  · obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hu
    have he : (j f)⁻¹ = j g := inv_eq_of_mul_eq_one_right (by rw [← map_mul, hg, map_one])
    rw [he]
    exact hjm g
  · intro m hm he
    rw [← map_pow, ← map_one j] at he
    have hp : (X + 1 : Polynomial k) ^ m = 1 := by
      apply Polynomial.coe_eq_one_iff.mp
      simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one]
        using hj he
    have hd := congrArg Polynomial.natDegree hp
    rw [natDegree_pow, ← C_1 (R := k), natDegree_X_add_C, natDegree_C, mul_one] at hd
    exact hm.ne' hd

def torus (n : ℕ) (a : K) (i : Fin (n + 2)) : K :=
  if i.val = 0 then a⁻¹ else if i.val = n + 1 then a else 1

theorem core_torus (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ)
    (H : Subgroup (bigK σ n)) [H.FiniteIndex] :
    ∃ a : K, a ≠ 0 ∧ a ∈ ints k K ∧ σ a = a ∧ a ^ 2 ≠ 1 ∧
      ∃ d ∈ H, d.val.val.val = diagonal (torus n a) := by
  obtain ⟨b, hb, hbi, hb', hs, hpow⟩ := infinite_order_unit σ
  have hdi (i : Fin (n + 2)) : torus n b i ∈ ints k K := by
    unfold torus
    split_ifs <;> simp [hbi, hb']
  have hdj (i : Fin (n + 2)) : (torus n b i)⁻¹ ∈ ints k K := by
    unfold torus
    split_ifs <;> simp [hbi, hb']
  have hunit : ∃ g ∈ bigK σ n, g.val.val = diagonal (torus n b) := by
    refine compact_matrix σ _ (diagonal fun i => (torus n b i)⁻¹) ?_ ?_ ?_ ?_
    · intro i j
      rw [diagonal_apply]
      split <;> simp [hdi]
    · intro i j
      rw [diagonal_apply]
      split <;> simp [hdj]
    · have hne (i) : torus n b i ≠ 0 := by unfold torus; split_ifs <;> simp [hb]
      rw [diagonal_mul_diagonal]
      simp [hne, diagonal_one]
    · rw [diagonal_map (map_zero σ), diagonal_transpose]
      ext i j
      rw [mul_diagonal, diagonal_mul, form, Matrix.of_apply]
      by_cases hij : i.val + j.val = n + 1
      · simp only [hij, ↓reduceIte, mul_one]
        unfold torus
        split_ifs <;> first | omega | simp [hs, hb]
      · simp [hij]
  obtain ⟨g, hg, hgv⟩ := hunit
  obtain ⟨m, hm, _, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero H.index_ne_zero
    (⟨g, hg⟩ : bigK σ n)
  refine ⟨b ^ m, pow_ne_zero m hb, (ints k K).pow_mem hbi m,
    by rw [map_pow, hs], ?_, _, hmem, ?_⟩
  · rw [← pow_mul]
    exact hpow _ (by omega)
  · change (g.val ^ m).val = _
    rw [Units.val_pow_eq_pow_val, hgv, diagonal_pow]
    congr 1
    funext i
    rw [Pi.pow_apply]
    unfold torus
    split_ifs <;> simp [inv_pow]

theorem core_commutator {G : Type} [Group G] {H : Subgroup G} [hn : H.Normal]
    {d : G} (hd : d ∈ H) (u : G) : d * u * d⁻¹ * u⁻¹ ∈ H := by
  rw [mul_assoc d u, mul_assoc d]
  exact H.mul_mem hd (hn.conj_mem _ (H.inv_mem hd) u)

theorem commutator_matrix {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
    (H : Subgroup (bigK σ n)) [H.Normal]
    {d : bigK σ n} (hd : d ∈ H) (u : bigK σ n)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (he : d.val.val.val * u.val.val.val = A * u.val.val.val * d.val.val.val) :
    ∃ h ∈ H, h.val.val.val = A := by
  refine ⟨_, core_commutator hd u, ?_⟩
  let D := d.val.val
  let U := u.val.val
  change D.val * U.val * D.inv * U.inv = A
  change D.val * U.val = A * U.val * D.val at he
  rw [he, mul_assoc _ D.val D.inv, D.val_inv, mul_one, mul_assoc, U.val_inv, mul_one]

theorem deep_two (σ : K ≃ₐ[LaurentSeries k] K)
    (H : Subgroup (bigK σ 0)) [H.FiniteIndex] [H.Normal] :
    ∃ r ∈ ints k K, r ≠ 0 ∧ ∀ z ∈ ints k K, σ (r * z) + r * z = 0 →
      ∃ h ∈ H, h.val.val.val = !![1, 0; r * z, 1] := by
  obtain ⟨a, ha, hai, hsa, hsq, d, hd, hdv⟩ := core_torus σ 0 H
  let r := a ^ 2 - 1
  have hr : r ≠ 0 := sub_ne_zero.mpr hsq
  have hsr : σ r = r := by simp [r, hsa]
  refine ⟨r, (ints k K).sub_mem ((ints k K).pow_mem hai 2) (Subring.one_mem _), hr, ?_⟩
  intro z hz hiso
  rw [map_mul, hsr, ← mul_add] at hiso
  have he := (mul_eq_zero.mp hiso).resolve_left hr
  obtain ⟨u, hu, huv⟩ := lower_two σ (-z) ((ints k K).neg_mem hz)
    (by rw [map_neg, ← neg_add, he, neg_zero])
  refine commutator_matrix H hd ⟨u, hu⟩ _ ?_
  change d.val.val.val * u.val.val = _ * u.val.val * d.val.val.val
  rw [hdv, huv, neg_neg]
  ext i j
  rw [diagonal_mul, mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [torus, r]
  field_simp
  ring

theorem deep_three [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    (H : Subgroup (bigK σ 1)) [H.FiniteIndex] [H.Normal] :
    ∃ r ∈ ints k K, r ≠ 0 ∧ ∀ x ∈ ints k K, ∀ z ∈ ints k K,
      σ (r * z) + σ (r * x) * (r * x) + r * z = 0 →
      ∃ h ∈ H, h.val.val.val = !![1, 0, 0; r * x, 1, 0; r * z, -σ (r * x), 1] := by
  obtain ⟨a, ha, hai, hsa, hsq, d, hd, hdv⟩ := core_torus σ 1 H
  let b := a ^ 2 - 1
  have hb : b ≠ 0 := sub_ne_zero.mpr hsq
  have hsb : σ b = b := by simp [b, hsa]
  have hbi : b ∈ ints k K :=
    (ints k K).sub_mem ((ints k K).pow_mem hai 2) (Subring.one_mem _)
  refine ⟨b ^ 2, (ints k K).pow_mem hbi 2, pow_ne_zero _ hb, ?_⟩
  intro x hx z hz hiso
  let y := b * ((a + 1) * x)
  let w := b * z - b * σ x * y
  have hy : y ∈ ints k K := (ints k K).mul_mem hbi
    ((ints k K).mul_mem ((ints k K).add_mem hai (Subring.one_mem _)) hx)
  have hw : w ∈ ints k K := (ints k K).sub_mem ((ints k K).mul_mem hbi hz)
    ((ints k K).mul_mem ((ints k K).mul_mem hbi (conjugate_integral σ hx)) hy)
  have he₁ : b ^ 2 * x = (a - 1) * y := by unfold y b; ring
  have he₂ : b ^ 2 * z = (a ^ 2 - 1) * w + σ (b ^ 2 * x) * y := by
    rw [map_mul, map_pow, hsb]
    change _ = b * w + _
    unfold w
    ring
  have hi := aut_involutive hdeg σ
  have hu_iso : σ w + σ y * y + w = 0 := by
    apply (mul_eq_zero.mp (show b * (σ w + σ y * y + w) = 0 from ?_)).resolve_left hb
    rw [he₂, he₁] at hiso
    simp only [map_add, map_mul, map_sub, map_pow, map_one, hsa, hi y] at hiso
    unfold b
    linear_combination hiso
  obtain ⟨u, hu, huv⟩ := lower_three hdeg σ hσ (-y) (σ w) (conjugate_integral σ hw)
    (by rw [hi, map_neg, neg_mul_neg]; linear_combination hu_iso)
  refine commutator_matrix H hd ⟨u, hu⟩ _ ?_
  change d.val.val.val * u.val.val = _ * u.val.val * d.val.val.val
  rw [hdv, huv, neg_neg, hi, map_neg, he₂, he₁,
    show σ ((a - 1) * y) = (a - 1) * σ y by rw [map_mul, map_sub, hsa, map_one]]
  ext i j
  rw [diagonal_mul, mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [torus]
  all_goals (field_simp; ring)

/-- For the right stabilizer from the question this applies to the normal
core *inside K0*. Conjugating by the integral Weyl element gives the opposite
unipotents with the very same bound, even for a non-open stabilizer. -/
theorem core_right_invariant {G V : Type} [Group G] (K₀ L : Subgroup G)
    (f : ℂ → G → V) (hf : ∀ s g, ∀ h ∈ L, f s (g * h) = f s g)
    {h : K₀} (hh : h ∈ (L.subgroupOf K₀).normalCore) (v : K₀)
    (s : ℂ) (g : G) : f s (g * (v.val * h.val * v.val⁻¹)) = f s g := by
  apply hf
  exact (L.subgroupOf K₀).normalCore_le
    ((L.subgroupOf K₀).normalCore_normal.conj_mem h hh v)

theorem stable_roots_two (σ : K ≃ₐ[LaurentSeries k] K)
    (L : Subgroup (bigU σ 0)) (hL : (L.subgroupOf (bigK σ 0)).FiniteIndex)
    {V : Type} (f : ℂ → bigU σ 0 → V) (hf : ∀ s g, ∀ h ∈ L, f s (g * h) = f s g) :
    ∃ r ∈ ints k K, r ≠ 0 ∧ ∀ z ∈ ints k K, σ (r * z) + r * z = 0 →
      ∃ h : bigK σ 0, h.val.val.val = !![1, 0; r * z, 1] ∧
        ∀ (v : bigK σ 0) s g, f s (g * (v.val * h.val * v.val⁻¹)) = f s g := by
  obtain ⟨r, hr, hr0, H⟩ := deep_two σ (L.subgroupOf (bigK σ 0)).normalCore
  refine ⟨r, hr, hr0, ?_⟩
  intro z hz he
  obtain ⟨h, hh, hmat⟩ := H z hz he
  exact ⟨h, hmat, core_right_invariant _ L f hf hh⟩

theorem stable_roots_three [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    (L : Subgroup (bigU σ 1)) (hL : (L.subgroupOf (bigK σ 1)).FiniteIndex)
    {V : Type} (f : ℂ → bigU σ 1 → V) (hf : ∀ s g, ∀ h ∈ L, f s (g * h) = f s g) :
    ∃ r ∈ ints k K, r ≠ 0 ∧ ∀ x ∈ ints k K, ∀ z ∈ ints k K,
      σ (r * z) + σ (r * x) * (r * x) + r * z = 0 →
      ∃ h : bigK σ 1, h.val.val.val = !![1, 0, 0; r * x, 1, 0; r * z, -σ (r * x), 1] ∧
        ∀ (v : bigK σ 1) s g, f s (g * (v.val * h.val * v.val⁻¹)) = f s g := by
  obtain ⟨r, hr, hr0, H⟩ := deep_three hdeg σ hσ (L.subgroupOf (bigK σ 1)).normalCore
  refine ⟨r, hr, hr0, ?_⟩
  intro x hx z hz he
  obtain ⟨h, hh, hmat⟩ := H x hx z hz he
  exact ⟨h, hmat, core_right_invariant _ L f hf hh⟩

end Congruence

section Reindex

variable {G : Type} [Group G]

/-- The stabilizer used by the series in the frozen statement. -/
abbrev fiber (N L : Subgroup G) (g : G) : Subgroup N :=
  (L.map (MulAut.conj g).toMonoidHom).comap N.subtype

theorem fiber_rel (N L : Subgroup G) (w g : G) (x y : N) :
    x⁻¹ * y ∈ fiber N L g ↔
    (w * x.val * g)⁻¹ * (w * y.val * g) ∈ L := by
  rw [show (w * x.val * g)⁻¹ * (w * y.val * g) = g⁻¹ * (x.val⁻¹ * y.val) * g by group]
  constructor
  · rintro ⟨a, ha, he⟩
    change g * a * g⁻¹ = x.val⁻¹ * y.val at he
    rw [← he, show g⁻¹ * (g * a * g⁻¹) * g = a by group]
    exact ha
  · intro h
    refine ⟨_, h, ?_⟩
    change g * (g⁻¹ * (x.val⁻¹ * y.val) * g) * g⁻¹ = x.val⁻¹ * y.val
    group

theorem fiber_congr (N L : Subgroup G) {V : Type} (F : G → V)
    (hF : ∀ g, ∀ h ∈ L, F (g * h) = F g) (w g : G) (x y : N)
    (he : (x : N ⧸ fiber N L g) = y) : F (w * x.val * g) = F (w * y.val * g) := by
  have h := (fiber_rel N L w g x y).mp (QuotientGroup.eq.mp he)
  exact (hF (w * x.val * g) _ h).symm.trans (by rw [mul_inv_cancel_left])

/-- Translation of the unipotent variable, including the non-normal
quotients and the arbitrary representatives chosen by Quotient.out. -/
theorem reindex (N L : Subgroup G) (w m k : G) (u : N)
    (hm : m ∈ Subgroup.normalizer (N : Set G)) :
    ∃ E : (N ⧸ fiber N L (m * u.val * k)) ≃ (N ⧸ fiber N L k),
      ∀ {V : Type} (F : G → V), (∀ g, ∀ h ∈ L, F (g * h) = F g) →
      ∀ c, F (w * (Quotient.out c).val * (m * u.val * k)) =
        F ((w * m * w⁻¹) * (w * (Quotient.out (E c)).val * k)) := by
  have hm' := Subgroup.mem_normalizer_iff.mp
    ((Subgroup.normalizer (N : Set G)).inv_mem hm)
  let e : N ≃ N := {
    toFun := fun x => ⟨m⁻¹ * x.val * m * u.val, N.mul_mem (by
      simpa only [inv_inv] using (hm' x.val).mp x.property) u.property⟩
    invFun := fun x => ⟨m * (x.val * u.val⁻¹) * m⁻¹,
      (Subgroup.mem_normalizer_iff.mp hm _).mp (N.mul_mem x.property (N.inv_mem u.property))⟩
    left_inv := by intro x; apply Subtype.ext; dsimp; group
    right_inv := by intro x; apply Subtype.ext; dsimp; group }
  have he (x : N) : w * x.val * (m * u.val * k) =
      (w * m * w⁻¹) * (w * (e x).val * k) := by
    simp only [e, Equiv.coe_fn_mk]
    group
  have heq (x y : N) : QuotientGroup.leftRel (fiber N L (m * u.val * k)) x y ↔
      QuotientGroup.leftRel (fiber N L k) (e x) (e y) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, fiber_rel N L w,
      fiber_rel N L w, he, he, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let E := Quotient.congr e heq
  refine ⟨E, ?_⟩
  intro V F hF c
  rw [he]
  let F' : G → V := fun a => F ((w * m * w⁻¹) * a)
  have hF' : ∀ g, ∀ h ∈ L, F' (g * h) = F' g := by
    intro g h hh
    unfold F'
    rw [← mul_assoc, hF _ _ hh]
  apply fiber_congr N L F' hF' w k (e c.out) (E c).out
  rw [QuotientGroup.out_eq']
  exact congrArg E (QuotientGroup.out_eq' c)

/-- A compact-side unweighted sum transports to the original weighted sum
at every translate. The scalar vol is arbitrary, including zero. -/
theorem reindex_hasSum (N L : Subgroup G) (w m k : G) (u : N)
    (hm : m ∈ Subgroup.normalizer (N : Set G))
    (F : G → ℂ) (hF : ∀ g, ∀ h ∈ L, F (g * h) = F g)
    (vol a S : ℂ) (ha : ∀ g, F ((w * m * w⁻¹) * g) = a * F g)
    (hs : HasSum (fun c : N ⧸ fiber N L k => F (w * (Quotient.out c).val * k)) S) :
    HasSum (fun c : N ⧸ fiber N L (m * u.val * k) =>
      vol * F (w * (Quotient.out c).val * (m * u.val * k))) (vol * (a * S)) := by
  obtain ⟨E, he⟩ := reindex N L w m k u hm
  have ht := ((E.hasSum_iff.mpr hs).mul_left a).mul_left vol
  convert ht using 1
  funext c
  rw [he F hF, ha]
  rfl

end Reindex

section Denominator

open Polynomial

noncomputable def factor (a : ℂ) : Polynomial ℂ := 1 - C a * X ^ 4

theorem factor_ne_zero (a : ℂ) : factor a ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.eval 0) h
  simp [factor] at e

theorem factor_simple (a z : ℂ) : (factor a).rootMultiplicity z ≤ 1 := by
  by_contra! h
  have hr := Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity
    (show 0 < (factor a).rootMultiplicity z by omega)
  have hd := Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h
  have he : 1 - a * z ^ 4 = 0 := by simpa [factor, IsRoot.def] using hr
  have ha : a ≠ 0 := by intro ha; simp [ha] at he
  have hz : z ≠ 0 := by intro hz; simp [hz] at he
  norm_num [IsRoot.def, factor, ha, hz] at hd

/-- The two geometric factors share a root only if their coefficients agree. -/
theorem common_denominator (a b : ℂ) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ factor a ∣ Q ∧ factor b ∣ Q ∧
      ∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1 := by
  by_cases hab : a = b
  · subst b
    exact ⟨factor a, factor_ne_zero a, dvd_refl _, dvd_refl _,
      fun z _ => (factor_simple a z).trans (Nat.le_add_left _ _)⟩
  have hn := mul_ne_zero (factor_ne_zero a) (factor_ne_zero b)
  refine ⟨factor a * factor b, hn, dvd_mul_right _ _, dvd_mul_left _ _, ?_⟩
  intro z P
  rw [Polynomial.rootMultiplicity_mul hn]
  apply le_trans _ (Nat.le_add_left 1 (P.rootMultiplicity z))
  by_cases h : (factor a).IsRoot z
  · have h' : ¬ (factor b).IsRoot z := by
      intro hb
      simp only [factor, IsRoot.def, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X,
        sub_eq_zero] at h hb
      have hz : z ≠ 0 := by intro hz; simp [hz] at h
      exact hab (mul_right_cancel₀ (pow_ne_zero 4 hz) (h.symm.trans hb))
    rw [rootMultiplicity_eq_zero h', Nat.add_zero]
    exact factor_simple a z
  · rw [rootMultiplicity_eq_zero h, Nat.zero_add]
    exact factor_simple b z

end Denominator

/-- The remaining assertion is confined to the two low ranks. All the
representation and decomposition facts added here are proved above. -/
def LowRankCases : Prop := (∀ (k : Type) [Field k] [Fintype k] (hodd : Fintype.card k % 2 = 1)
  (K : Type) [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) [Algebra.IsSeparable (LaurentSeries k) K]
  (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (n : ℕ),
let F := LaurentSeries k
let q : ℕ := Fintype.card k
let O_F : Subring F := LaurentSeries.powerSeries_as_subring k
let O_K : Subring K := (integralClosure O_F K).toSubring
let J : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (fun i j => if i.1 + j.1 = n + 1 then (1 : K) else 0)
let U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 2)) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * J * g.val = J }
let K0 : Subgroup U := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap U.subtype
let Jn : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => if i.1 + j.1 + 1 = n then (1 : K) else 0)
let Un : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * Jn * g.val = Jn }
let Un0 : Subgroup Un := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap Un.subtype
let P : Subgroup U := Subgroup.closure { g : U | ∀ i : Fin (n + 2), 0 < i.1 → g.1.val i ⟨0, Nat.zero_lt_succ _⟩ = 0 }
let midIdx : Fin n → Fin (n + 2) := fun i => ⟨i.1 + 1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n + 1))⟩
let N : Subgroup U := Subgroup.closure { g : U | g ∈ P ∧ (∀ i : Fin (n + 2), g.1.val i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → g.1.val (midIdx i) (midIdx j) = 0) }
let N0 : Subgroup N := K0.comap N.subtype
let normK : Kˣ → ℝ := fun a =>
  let x : F := Algebra.norm F (a : K)
  (q : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop x) (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))
let isLevi : U → Kˣ → Un → Prop := fun m a h =>
  m.1.val ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = (a : K) ∧
  m.1.val ⟨n + 1, Nat.lt_succ_self _⟩ ⟨n + 1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.1.val (midIdx i) (midIdx j) = h.1.val i j) ∧
  (∀ i j : Fin (n + 2), (i.1 = 0 ∧ j.1 ≠ 0) ∨ (i.1 ≠ 0 ∧ j.1 = 0) ∨ (i.1 = n + 1 ∧ j.1 ≠ n + 1) ∨ (i.1 ≠ n + 1 ∧ j.1 = n + 1) → m.1.val i j = 0)
let isW0 : U → Prop := fun w =>
  ∀ i j : Fin (n + 2), w.1.val i j =
    if (i.1 = 0 ∧ j.1 = n + 1) ∨ (i.1 = n + 1 ∧ j.1 = 0) ∨ (0 < i.1 ∧ i.1 < n + 1 ∧ i = j) then 1 else 0
∀ (χ : Kˣ →* ℂˣ),
  (∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1) →
  (∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ, (∃ y ∈ O_K, (a : K) = 1 + (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → χ a = 1) →
∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Un →* (V ≃ₗ[ℂ] V)),
  (∀ v : V, ∃ L : Subgroup Un, L ≤ Un0 ∧ (L.subgroupOf Un0).FiniteIndex ∧ ∀ h ∈ L, τ h v = v) →
  (∀ L : Subgroup Un, L ≤ Un0 → (L.subgroupOf Un0).FiniteIndex →
    Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) : Submodule ℂ V))) →
  (Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ h : Un, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∃ B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ), (∀ v : V, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0) ∧
    (∀ h : Un, ∀ v w : V, B (τ h v) (τ h w) = B v w)) →
  (∀ (v : V) (φ : V →ₗ[ℂ] ℂ), Set.Finite { c : Un ⧸ Un0 | φ (τ (Quotient.out c) v) ≠ 0 }) →
n < 2 →
  Module.finrank ℂ V = 1 →
  (∃ ξ : Un →* ℂˣ, ξ.ker.FiniteIndex ∧ (∀ g, ‖(ξ g : ℂ)‖ = 1) ∧
    ∀ g v, τ g v = (ξ g : ℂ) • v) →
  (∀ g : U, ∃ p ∈ P, ∃ h ∈ K0, g = p * h) →
∀ (w0 : U), isW0 w0 →
let FlatSec : (Kˣ →* ℂˣ) → (ℂ → U → V) → Prop := fun ψ f =>
  (∃ Kf : Subgroup U, Kf ≤ K0 ∧ (Kf.subgroupOf K0).FiniteIndex ∧ ∀ s : ℂ, ∀ g : U, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
  (∀ s : ℂ, ∀ (m : U) (a : Kˣ) (h : Un), isLevi m a h → ∀ u ∈ N, ∀ g : U,
    f s (m * u * g) = ((ψ a : ℂ) * ((normK a : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h (f s g)) ∧
  (∀ s₁ s₂ : ℂ, ∀ h ∈ K0, f s₁ h = f s₂ h)
let χdual : Kˣ →* ℂˣ :=
  { toFun := fun a => (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
let IsIntertwiner : (Kˣ →* ℂˣ) → Polynomial ℂ → ((ℂ → U → V) → (ℂ → U → V)) → Prop := fun ψ Q M =>
  ∀ f : ℂ → U → V, FlatSec ψ f →
    (∃ Kf : Subgroup U, Kf ≤ K0 ∧ (Kf.subgroupOf K0).FiniteIndex ∧ (∀ s g, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ g : U,
        let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
        let vol : ℂ := ((Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) / (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ))
        ∀ φ : V →ₗ[ℂ] ℂ,
          Summable (fun u : N ⧸ Ng => vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
          φ (M f s g) = ∑' u : N ⧸ Ng, vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
    (∀ g : U, ∀ φ : V →ₗ[ℂ] ℂ,
      ∃ (kfg : ℤ) (Pfg : Polynomial ℂ),
        (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
          φ (M f s g) = ((q : ℂ) ^ (-s)) ^ kfg * (Polynomial.eval ((q : ℂ) ^ (-s)) Pfg / Polynomial.eval ((q : ℂ) ^ (-s)) Q)) ∧
        (∀ s₀ : ℂ, s₀.re = 0 →
          Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Pfg + 1))
((∃ f, FlatSec χ f ∧ f ≠ 0) ∨ (∃ f, FlatSec χdual f ∧ f ≠ 0)) →
∃ (Q : Polynomial ℂ) (M Mdual : (ℂ → U → V) → (ℂ → U → V)) (kγ : ℤ) (Pγ Qγ : Polynomial ℂ),
  Q ≠ 0 ∧ Pγ ≠ 0 ∧ Qγ ≠ 0 ∧
  IsIntertwiner χ Q M ∧
  IsIntertwiner χdual Q Mdual ∧
  (∀ f : ℂ → U → V, FlatSec χ f →
    ∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
      Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ (-s)) Qγ ≠ 0 →
      ∀ f' : ℂ → U → V, FlatSec χdual f' → (∀ h ∈ K0, f' (-s) h = M f s h) →
        ∀ g : U, Mdual f' (-s) g =
          (((q : ℂ) ^ (-s)) ^ kγ * (Polynomial.eval ((q : ℂ) ^ (-s)) Pγ / Polynomial.eval ((q : ℂ) ^ (-s)) Qγ)) • f s g))

/-- Frozen statement from the task, without any changed hypotheses. -/
def FrozenStatement : Prop := (∀ (k : Type) [Field k] [Fintype k] (hodd : Fintype.card k % 2 = 1)
  (K : Type) [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) [Algebra.IsSeparable (LaurentSeries k) K]
  (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (n : ℕ),
let F := LaurentSeries k
let q : ℕ := Fintype.card k
let O_F : Subring F := LaurentSeries.powerSeries_as_subring k
let O_K : Subring K := (integralClosure O_F K).toSubring
let J : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (fun i j => if i.1 + j.1 = n + 1 then (1 : K) else 0)
let U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 2)) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * J * g.val = J }
let K0 : Subgroup U := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap U.subtype
let Jn : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => if i.1 + j.1 + 1 = n then (1 : K) else 0)
let Un : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * Jn * g.val = Jn }
let Un0 : Subgroup Un := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap Un.subtype
let P : Subgroup U := Subgroup.closure { g : U | ∀ i : Fin (n + 2), 0 < i.1 → g.1.val i ⟨0, Nat.zero_lt_succ _⟩ = 0 }
let midIdx : Fin n → Fin (n + 2) := fun i => ⟨i.1 + 1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n + 1))⟩
let N : Subgroup U := Subgroup.closure { g : U | g ∈ P ∧ (∀ i : Fin (n + 2), g.1.val i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → g.1.val (midIdx i) (midIdx j) = 0) }
let N0 : Subgroup N := K0.comap N.subtype
let normK : Kˣ → ℝ := fun a =>
  let x : F := Algebra.norm F (a : K)
  (q : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop x) (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))
let isLevi : U → Kˣ → Un → Prop := fun m a h =>
  m.1.val ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = (a : K) ∧
  m.1.val ⟨n + 1, Nat.lt_succ_self _⟩ ⟨n + 1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.1.val (midIdx i) (midIdx j) = h.1.val i j) ∧
  (∀ i j : Fin (n + 2), (i.1 = 0 ∧ j.1 ≠ 0) ∨ (i.1 ≠ 0 ∧ j.1 = 0) ∨ (i.1 = n + 1 ∧ j.1 ≠ n + 1) ∨ (i.1 ≠ n + 1 ∧ j.1 = n + 1) → m.1.val i j = 0)
let isW0 : U → Prop := fun w =>
  ∀ i j : Fin (n + 2), w.1.val i j =
    if (i.1 = 0 ∧ j.1 = n + 1) ∨ (i.1 = n + 1 ∧ j.1 = 0) ∨ (0 < i.1 ∧ i.1 < n + 1 ∧ i = j) then 1 else 0
∀ (χ : Kˣ →* ℂˣ),
  (∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1) →
  (∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ, (∃ y ∈ O_K, (a : K) = 1 + (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → χ a = 1) →
∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Un →* (V ≃ₗ[ℂ] V)),
  (∀ v : V, ∃ L : Subgroup Un, L ≤ Un0 ∧ (L.subgroupOf Un0).FiniteIndex ∧ ∀ h ∈ L, τ h v = v) →
  (∀ L : Subgroup Un, L ≤ Un0 → (L.subgroupOf Un0).FiniteIndex →
    Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) : Submodule ℂ V))) →
  (Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ h : Un, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∃ B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ), (∀ v : V, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0) ∧
    (∀ h : Un, ∀ v w : V, B (τ h v) (τ h w) = B v w)) →
  (∀ (v : V) (φ : V →ₗ[ℂ] ℂ), Set.Finite { c : Un ⧸ Un0 | φ (τ (Quotient.out c) v) ≠ 0 }) →
∀ (w0 : U), isW0 w0 →
let FlatSec : (Kˣ →* ℂˣ) → (ℂ → U → V) → Prop := fun ψ f =>
  (∃ Kf : Subgroup U, Kf ≤ K0 ∧ (Kf.subgroupOf K0).FiniteIndex ∧ ∀ s : ℂ, ∀ g : U, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
  (∀ s : ℂ, ∀ (m : U) (a : Kˣ) (h : Un), isLevi m a h → ∀ u ∈ N, ∀ g : U,
    f s (m * u * g) = ((ψ a : ℂ) * ((normK a : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h (f s g)) ∧
  (∀ s₁ s₂ : ℂ, ∀ h ∈ K0, f s₁ h = f s₂ h)
let χdual : Kˣ →* ℂˣ :=
  { toFun := fun a => (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
let IsIntertwiner : (Kˣ →* ℂˣ) → Polynomial ℂ → ((ℂ → U → V) → (ℂ → U → V)) → Prop := fun ψ Q M =>
  ∀ f : ℂ → U → V, FlatSec ψ f →
    (∃ Kf : Subgroup U, Kf ≤ K0 ∧ (Kf.subgroupOf K0).FiniteIndex ∧ (∀ s g, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ g : U,
        let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
        let vol : ℂ := ((Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) / (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ))
        ∀ φ : V →ₗ[ℂ] ℂ,
          Summable (fun u : N ⧸ Ng => vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
          φ (M f s g) = ∑' u : N ⧸ Ng, vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
    (∀ g : U, ∀ φ : V →ₗ[ℂ] ℂ,
      ∃ (kfg : ℤ) (Pfg : Polynomial ℂ),
        (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
          φ (M f s g) = ((q : ℂ) ^ (-s)) ^ kfg * (Polynomial.eval ((q : ℂ) ^ (-s)) Pfg / Polynomial.eval ((q : ℂ) ^ (-s)) Q)) ∧
        (∀ s₀ : ℂ, s₀.re = 0 →
          Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Pfg + 1))
∃ (Q : Polynomial ℂ) (M Mdual : (ℂ → U → V) → (ℂ → U → V)) (kγ : ℤ) (Pγ Qγ : Polynomial ℂ),
  Q ≠ 0 ∧ Pγ ≠ 0 ∧ Qγ ≠ 0 ∧
  IsIntertwiner χ Q M ∧
  IsIntertwiner χdual Q Mdual ∧
  (∀ f : ℂ → U → V, FlatSec χ f →
    ∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
      Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ (-s)) Qγ ≠ 0 →
      ∀ f' : ℂ → U → V, FlatSec χdual f' → (∀ h ∈ K0, f' (-s) h = M f s h) →
        ∀ g : U, Mdual f' (-s) g =
          (((q : ℂ) ^ (-s)) ^ kγ * (Polynomial.eval ((q : ℂ) ^ (-s)) Pγ / Polynomial.eval ((q : ℂ) ^ (-s)) Qγ)) • f s g))

/-- Conditional reduction only. No assertion of the open low-rank analytic result. -/
theorem reduction (solve : LowRankCases) : FrozenStatement := by
  intro k _ _ hodd K _ _ _ hdeg _ σ hσ n F q O_F O_K J U K0 Jn Un Un0 P
    midIdx N N0 normK isLevi isW0 χ hχ hχs V _ _ τ hs ha hi hB hc
  obtain ⟨B, hp, hu⟩ := hB
  have hindex := finite_cosets Un0 τ hi.1 B (fun v hv => (hp v hv).1) hc
  have hn : n < 2 := rank_lt_two σ n hindex
  obtain ⟨hd, hscalar⟩ := scalar_representation Un0 τ (small_commute σ hn) hs ha hi
  intro w0 hw0 FlatSec χdual IsIntertwiner
  by_cases hsec : (∃ f, FlatSec χ f ∧ f ≠ 0) ∨ (∃ f, FlatSec χdual f ∧ f ≠ 0)
  · exact solve k hodd K hdeg σ hσ n χ hχ hχs V τ hs ha hi ⟨B, hp, hu⟩ hc
      hn hd (finite_character Un0 τ hi.1 hs hscalar) (iwasawa hdeg σ hσ hn) w0 hw0 hsec
  have hzero (ψ : Kˣ →* ℂˣ) (hψ : ψ = χ ∨ ψ = χdual) (f : ℂ → U → V)
      (hf : FlatSec ψ f) : f = 0 := by
    by_contra h
    rcases hψ with rfl | rfl
    · exact hsec (Or.inl ⟨f, hf, h⟩)
    · exact hsec (Or.inr ⟨f, hf, h⟩)
  have hM (ψ : Kˣ →* ℂˣ) (hψ : ψ = χ ∨ ψ = χdual) : IsIntertwiner ψ 1 0 := by
    intro f hf
    obtain ⟨L, hL, hfi, hright⟩ := hf.1
    have hf0 := hzero ψ hψ f hf
    constructor
    · refine ⟨L, hL, hfi, hright, 0, ?_⟩
      intro s _ g Ng vol φ
      simp [hf0]
    · intro g φ
      refine ⟨0, 0, ?_, ?_⟩
      · intro s _
        simp
      · intro s _
        rw [Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def])]
        exact Nat.zero_le _
  refine ⟨1, 0, 0, 0, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero,
    hM _ (Or.inl rfl), hM _ (Or.inr rfl), ?_⟩
  intro f hf s _ _ _ f' _ _ g
  simp [hzero _ (Or.inl rfl) f hf]

section SpecialTorus

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

/-- Entrywise divisibility in the integer ring, written without subtype coercions. -/
def Deep (k : Type) [Field k] {K : Type} [Field K] [Algebra (LaurentSeries k) K]
    (d x : K) : Prop := ∃ y ∈ ints k K, x = d * y

namespace Deep
variable {d x y : K}
theorem self (d : K) : Deep k d d := ⟨1, Subring.one_mem _, (mul_one d).symm⟩
theorem zero (d : K) : Deep k d 0 := ⟨0, Subring.zero_mem _, (mul_zero d).symm⟩
theorem mem (hx : Deep k d x) (hd : d ∈ ints k K) : x ∈ ints k K := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact (ints k K).mul_mem hd hx'
theorem mul (hx : Deep k d x) (hy : y ∈ ints k K) : Deep k d (x * y) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨x' * y, (ints k K).mul_mem hx' hy, mul_assoc _ _ _⟩
theorem mul' (hx : Deep k d x) (hy : y ∈ ints k K) : Deep k d (y * x) := by
  rw [mul_comm]
  exact hx.mul hy
theorem neg (hx : Deep k d x) : Deep k d (-x) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨-x', (ints k K).neg_mem hx', (mul_neg _ _).symm⟩
theorem sub (hx : Deep k d x) (hy : Deep k d y) : Deep k d (x - y) := by
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨x' - y', (ints k K).sub_mem hx' hy', (mul_sub _ _ _).symm⟩
theorem trans (hx : Deep k d x) (hy : Deep k x y) : Deep k d y := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact hx.mul hz
theorem conj (hx : Deep k d x) (σ : K ≃ₐ[LaurentSeries k] K)
    (hd : σ d = d) : Deep k d (σ x) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨σ x', conjugate_integral σ hx', by rw [map_mul, hd]⟩
end Deep

def low3 (σ : K ≃ₐ[LaurentSeries k] K) (x z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; x, 1, 0; z, -σ x, 1]
def up3 (σ : K ≃ₐ[LaurentSeries k] K) (x z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, -σ x, z; 0, 1, x; 0, 0, 1]
def special3 (σ : K ≃ₐ[LaurentSeries k] K) (a : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a, 0, 0; 0, σ a / a, 0; 0, 0, (σ a)⁻¹]

def InCore {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
    (H : Subgroup (bigK σ n)) (A : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : Prop :=
  ∃ h ∈ H, h.val.val.val = A

theorem InCore.mul {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
    {H : Subgroup (bigK σ n)} {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) K}
    (hA : InCore H A) (hB : InCore H B) : InCore H (A * B) := by
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  exact ⟨a * b, H.mul_mem ha hb, rfl⟩

theorem InCore.middle {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
    {H : Subgroup (bigK σ n)} {L D R : Matrix (Fin (n + 2)) (Fin (n + 2)) K}
    (h : InCore H (L * D * R)) (hl : InCore H L) (hr : InCore H R) :
    InCore H D := by
  obtain ⟨l, hl, rfl⟩ := hl
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨g, hg, he⟩ := h
  refine ⟨l⁻¹ * g * r⁻¹, H.mul_mem (H.mul_mem (H.inv_mem hl) hg) (H.inv_mem hr), ?_⟩
  change l.val.val.inv * g.val.val.val * r.val.val.inv = D
  rw [he, ← mul_assoc, ← mul_assoc, Units.inv_val, one_mul, mul_assoc, Units.val_inv, mul_one]

theorem InCore.upper {σ : K ≃ₐ[LaurentSeries k] K}
    {H : Subgroup (bigK σ 1)} [hn : H.Normal] {x z : K}
    (h : InCore H (low3 σ x z)) : InCore H (up3 σ x z) := by
  obtain ⟨w, hw, he⟩ := swap_three σ
  let W : bigK σ 1 := ⟨w, hw⟩
  have hww : W * W = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change w.val.val * w.val.val = 1
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨l, hl, hL⟩ := h
  refine ⟨_, hn.conj_mem l hl W, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hww]
  change w.val.val * l.val.val.val * w.val.val = _
  rw [he, hL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [low3, up3, Matrix.mul_apply, Fin.sum_univ_three]

/-- A central upper root and one lower root suffice. With a trace-zero
parameter z the pivot a = 1 - 2*r^2*z is affine in z. -/
theorem pivot_factorization (σ : K ≃ₐ[LaurentSeries k] K)
    {r z a : K} (hr : σ r = r) (hz : σ z = -z)
    (he : a = 1 - 2 * r ^ 2 * z) (ha : a ≠ 0) :
    up3 σ 0 z * low3 σ (2*r) (-2*r^2) =
      low3 σ (2*r/a) (-2*r^2/a) * special3 σ a * up3 σ (-z*(2*r)/σ a) (z/a) := by
  have hs : σ a = 1 + 2 * r ^ 2 * z := by rw [he]; simp [hr, hz, map_ofNat, sub_eq_add_neg]
  have hsa : σ a ≠ 0 := σ.map_ne_zero_iff.mpr ha
  have hss : σ (σ a) = a := by rw [hs]; simp [hr, hz, he, map_ofNat, sub_eq_add_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [low3, up3, special3, Matrix.mul_apply, Fin.sum_univ_three, hr, hz, hss, map_ofNat]
  all_goals field_simp
  all_goals (try rw [hs])
  all_goals rw [he]
  all_goals ring

theorem core_pivot (σ : K ≃ₐ[LaurentSeries k] K)
    (H : Subgroup (bigK σ 1)) [H.Normal] {r : K} (hri : r ∈ ints k K) (hr : σ r = r)
    (hl : ∀ x z : K, Deep k r x → Deep k r z → σ z + σ x * x + z = 0 →
      InCore H (low3 σ x z))
    {z a : K} (hd : Deep k r z) (hz : σ z = -z) (he : a = 1 - 2 * r ^ 2 * z)
    (ha : a ≠ 0) (hai : a⁻¹ ∈ ints k K) : InCore H (special3 σ a) := by
  have hsa : σ a ≠ 0 := σ.map_ne_zero_iff.mpr ha
  have hss : σ (σ a) = a := by rw [he]; simp [hr, hz, map_ofNat, sub_eq_add_neg]
  have hs : σ a = 1 + 2 * r ^ 2 * z := by rw [he]; simp [hr, hz, map_ofNat, sub_eq_add_neg]
  have hsi : (σ a)⁻¹ ∈ ints k K := by rw [← map_inv₀]; exact conjugate_integral σ hai
  have hb : Deep k r (2*r) := (Deep.self r).mul' (by norm_num [two_mul, ← one_add_one_eq_two])
  have hv : Deep k r (-2*r^2) := by
    rw [show -2*r^2 = -(2*r*r) by ring]
    exact (hb.mul hri).neg
  have h₁ := (hl 0 z (Deep.zero _) hd (by simp [hz])).upper
  have h₂ := hl _ _ hb hv (by simp [hr, map_ofNat]; ring)
  have h := h₁.mul h₂
  rw [pivot_factorization σ hr hz he ha] at h
  refine h.middle (hl _ _ ?_ ?_ ?_) (hl _ _ ?_ ?_ ?_).upper
  · rw [div_eq_mul_inv]; exact hb.mul hai
  · rw [div_eq_mul_inv]; exact hv.mul hai
  · simp only [map_div₀, map_mul, map_neg, map_pow, map_ofNat, hr]
    field_simp
    rw [hs, he]
    ring
  · rw [div_eq_mul_inv]; exact (hb.mul' ((ints k K).neg_mem (hd.mem hri))).mul hsi
  · rw [div_eq_mul_inv]; exact hd.mul hai
  · simp only [map_div₀, map_mul, map_neg, map_ofNat, hr, hz, hss]
    field_simp
    rw [hs, he]
    ring
end SpecialTorus

section Cayley

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

theorem odd_two [Fintype k] (ho : Fintype.card k % 2 = 1) :
    (2 : K) ≠ 0 ∧ (2 : K)⁻¹ ∈ ints k K := by
  have hc : ringChar k ≠ 2 := by
    intro hh
    have := FiniteField.even_card_of_char_two hh
    omega
  let j := ((algebraMap (LaurentSeries k) K).comp (HahnSeries.ofPowerSeries ℤ k)).comp
    (PowerSeries.C : k →+* PowerSeries k)
  have hm (x : k) : j x ∈ ints k K :=
    base_integral ((LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨PowerSeries.C x, rfl⟩)
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hc
  have he : j 2 = 2 := map_ofNat _ _
  exact ⟨he ▸ (map_ne_zero_iff j j.injective).mpr h2, by
    rw [← he, ← map_inv₀]; exact hm _⟩

theorem Deep.nonsmall {r x : K} (h : Deep k r x) (hr : r⁻¹ ∉ ints k K)
    (hx : x ≠ 0) : x⁻¹ ∉ ints k K := by
  obtain ⟨y, hy, rfl⟩ := h
  intro hxy
  have h' := (ints k K).mul_mem hxy hy
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul hx), mul_one] at h'
  exact hr h'

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

/-- A unit plus an element of a proper principal ideal is again a unit. -/
theorem perturb_unit (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {r x a : K} (hr : r⁻¹ ∉ ints k K) (hx : Deep k r x)
    (ha : a ≠ 0) (hi : a⁻¹ ∈ ints k K) :
    a + x ≠ 0 ∧ (a + x)⁻¹ ∈ ints k K := by
  by_cases hx0 : x = 0
  · simpa [hx0] using And.intro ha hi
  have hh := hx.nonsmall hr hx0
  have hu : (a + x) / x ∉ ints k K := by
    intro h
    apply hh
    have h' := (ints k K).mul_mem hi ((ints k K).sub_mem h (Subring.one_mem _))
    rw [add_div, div_self hx0, add_sub_cancel_right, ← mul_div_assoc,
      inv_mul_cancel₀ ha, one_div] at h'
    exact h'
  have hne : a + x ≠ 0 := by
    intro he
    apply hu
    rw [he, zero_div]
    exact Subring.zero_mem _
  have h' := (integral_or_inv hdeg σ hσ ((a+x)/x)).resolve_left hu
  rw [inv_div] at h'
  refine ⟨hne, ?_⟩
  have he : (a+x)⁻¹ = a⁻¹ * (1 - x / (a+x)) := by field_simp; ring
  rw [he]
  exact (ints k K).mul_mem hi ((ints k K).sub_mem (Subring.one_mem _) h')

/-- Shrink the bound to a Galois-fixed nonunit, simultaneously imposing
the given conductor and the bound obtained from the normal core. -/
theorem common_depth (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {d c : K} (hd : d ∈ ints k K) (hd0 : d ≠ 0) (hc : c ∈ ints k K)
    (hc0 : c ≠ 0) (hsc : σ c = c) :
    ∃ r ∈ ints k K, r ≠ 0 ∧ r⁻¹ ∉ ints k K ∧ σ r = r ∧ Deep k d r ∧ Deep k c r := by
  obtain ⟨t, ht, hti⟩ := uniformizer k K
  let u := algebraMap (LaurentSeries k) K t
  have hu : u⁻¹ ∉ ints k K := hti
  have hui := (integral_or_inv hdeg σ hσ u).resolve_right hu
  have hsu : σ u = u := σ.commutes t
  have hsd := conjugate_integral σ hd
  let r := d * σ d * c * u
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hd0
    (σ.map_ne_zero_iff.mpr hd0)) hc0) ht
  have hrd : Deep k d r := ((Deep.self d).mul hsd |>.mul hc).mul hui
  have hrc : Deep k c r := ((Deep.self c).mul' ((ints k K).mul_mem hd hsd)).mul hui
  have hru : Deep k u r := (Deep.self u).mul' ((ints k K).mul_mem
    ((ints k K).mul_mem hd hsd) hc)
  refine ⟨r, hrd.mem hd, hr, hru.nonsmall hu hr, ?_, hrd, hrc⟩
  simp only [r, map_mul, aut_involutive hdeg σ d, hsu, hsc]
  ring

/-- Cayley coordinates reduce the torus lifting problem to one affine
pivot. There is no need for an iterative limit inside the abstract core. -/
theorem cayley_lift [Fintype k] (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {r h : K} (hr : r ∈ ints k K) (hr0 : r ≠ 0) (hrn : r⁻¹ ∉ ints k K)
    (hsr : σ r = r) (hh : σ h * h = 1) (hd : Deep k (r^3) (h-1)) :
    ∃ z a : K, Deep k r z ∧ σ z = -z ∧ a = 1 - 2*r^2*z ∧ a ≠ 0 ∧
      a⁻¹ ∈ ints k K ∧ Deep k r (a-1) ∧ σ a / a = h := by
  obtain ⟨h2, hi2⟩ := odd_two (K := K) ho
  have hrd : Deep k r (r^3) := ⟨r^2, (ints k K).pow_mem hr 2, by ring⟩
  have hu := perturb_unit hdeg σ hσ hrn (hrd.trans hd) h2 hi2
  rw [show (2:K) + (h-1) = h+1 by ring] at hu
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hh.trans_ne one_ne_zero)
  have hsh : σ h = h⁻¹ := eq_inv_of_mul_eq_one_left hh
  let y := (h-1)/(h+1)
  have hy : Deep k (r^3) y := by
    unfold y
    rw [div_eq_mul_inv]
    exact hd.mul hu.2
  have hsy : σ y = -y := by
    have h' : h⁻¹ + 1 ≠ 0 := by
      rw [← hsh, ← map_one σ, ← map_add]
      exact σ.map_ne_zero_iff.mpr hu.1
    unfold y
    rw [map_div₀, map_sub, map_add, map_one, hsh, div_eq_iff h']
    have := hu.1
    field_simp
    ring
  let z := y / (2*r^2)
  have hz : Deep k r z := by
    obtain ⟨v, hv, he⟩ := hy
    refine ⟨v * 2⁻¹, (ints k K).mul_mem hv hi2, ?_⟩
    unfold z
    rw [he]
    field_simp
  have haz := perturb_unit hdeg σ hσ hrn (hrd.trans hy).neg one_ne_zero
    (by rw [inv_one]; exact Subring.one_mem _)
  rw [← sub_eq_add_neg] at haz
  refine ⟨z, 1-y, hz, ?_, ?_, haz.1, haz.2, ?_, ?_⟩
  · simp only [z, map_div₀, map_mul, map_ofNat, map_pow, hsr, hsy, neg_div]
  · unfold z
    rw [mul_div_cancel₀ _ (mul_ne_zero h2 (pow_ne_zero 2 hr0))]
  · rw [sub_right_comm, sub_self, zero_sub]
    exact (hrd.trans hy).neg
  · rw [map_sub, map_one, hsy, div_eq_iff haz.1]
    unfold y
    have := hu.1
    field_simp
    ring
end Cayley

section Setup

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

abbrev mid (n : ℕ) (i : Fin n) : Fin (n+2) :=
  ⟨i.1+1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n+1))⟩

abbrev unip (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (bigU σ n) :=
  Subgroup.closure {g : bigU σ n | g ∈ parabolic σ n ∧ (∀ i, g.val.val i i = 1) ∧
    (∀ i j : Fin n, i ≠ j → g.val.val (mid n i) (mid n j) = 0)}

def Levi {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
    (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n) : Prop :=
  m.val.val 0 0 = (a : K) ∧
  m.val.val ⟨n+1, Nat.lt_succ_self _⟩ ⟨n+1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.val.val (mid n i) (mid n j) = h.val.val i j) ∧
  (∀ i j : Fin (n+2), (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0) ∨
    (i.val = n+1 ∧ j.val ≠ n+1) ∨ (i.val ≠ n+1 ∧ j.val = n+1) → m.val.val i j = 0)

noncomputable def absK (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) : ℝ :=
  (Fintype.card k : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop
    (Algebra.norm (LaurentSeries k) (a : K)))
    (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))

def Flat [Fintype k] [Module.Finite (LaurentSeries k) K]
    {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (ψ : Kˣ →* ℂˣ) (f : ℂ → bigU σ n → V) : Prop :=
  (∃ L : Subgroup (bigU σ n), L ≤ bigK σ n ∧ (L.subgroupOf (bigK σ n)).FiniteIndex ∧
    ∀ s g, ∀ h ∈ L, f s (g * h) = f s g) ∧
  (∀ s m a h, Levi m a h → ∀ u ∈ unip σ n, ∀ g,
    f s (m * u * g) = ((ψ a : ℂ) * ((absK k a : ℂ) ^ (s + ((↑(n + 1 : ℕ) : ℂ) / 2)))) •
      τ h (f s g)) ∧
  (∀ s₁ s₂, ∀ h ∈ bigK σ n, f s₁ h = f s₂ h)

def SmoothAt (k : Type) [Field k] {K : Type} [Field K] [Algebra (LaurentSeries k) K]
    (ψ : Kˣ →* ℂˣ) (c : K) : Prop :=
  ∀ a : Kˣ, Deep k c ((a : K) - 1) → ψ a = 1

theorem smooth_conductor (σ : K ≃ₐ[LaurentSeries k] K) (χ : Kˣ →* ℂˣ)
    (hs : ∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ, (∃ y ∈ ints k K, (a : K) =
      1 + algebraMap (LaurentSeries k) K (HahnSeries.single (r : ℤ) (1 : k)) * y) → χ a = 1) :
    ∃ c ∈ ints k K, c ≠ 0 ∧ σ c = c ∧ SmoothAt k χ c := by
  obtain ⟨r, _, hf⟩ := hs
  let t : LaurentSeries k := HahnSeries.single (r : ℤ) (1 : k)
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  refine ⟨algebraMap (LaurentSeries k) K t, base_integral ?_,
    (map_ne_zero_iff _ (algebraMap (LaurentSeries k) K).injective).mpr ht, σ.commutes _, ?_⟩
  · apply (LaurentSeries.val_le_one_iff_eq_coe k t).mpr
    refine ⟨PowerSeries.X ^ r, ?_⟩
    simp [t, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]
  · rintro a ⟨y, hy, he⟩
    exact hf a ⟨y, hy, by rw [add_comm]; exact sub_eq_iff_eq_add.mp he⟩

theorem smooth_dual {σ : K ≃ₐ[LaurentSeries k] K} {χ ψ : Kˣ →* ℂˣ}
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    {c : K} (hc : σ c = c) (hs : SmoothAt k χ c) : SmoothAt k ψ c := by
  intro a ha
  rw [hψ, hs _ ?_, inv_one]
  change Deep k c (σ (a : K) - 1)
  rw [← map_one σ, ← map_sub]
  exact ha.conj σ hc

theorem small_norm (σ : K ≃ₐ[LaurentSeries k] K) (h : smallGroup σ 1) :
    σ (h.val.val 0 0) * h.val.val 0 0 = 1 := by
  have he := congrArg (fun A => A 0 0) (preserves σ (anti 1 K) h.property)
  simpa [anti, Matrix.mul_apply, Fin.sum_univ_one] using he

theorem levi_three {σ : K ≃ₐ[LaurentSeries k] K} {m : bigU σ 1} {a : Kˣ}
    {h : smallGroup σ 1}
    (he : m.val.val = !![(a:K), 0, 0; 0, h.val.val 0 0, 0; 0, 0, (σ (a:K))⁻¹]) :
    Levi m a h := by
  unfold Levi
  rw [he]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i j
    fin_cases i; fin_cases j; rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

theorem levi_two {σ : K ≃ₐ[LaurentSeries k] K} {m : bigU σ 0} {a : Kˣ}
    (he : m.val.val = !![(a:K), 0; 0, (σ (a:K))⁻¹]) : Levi m a 1 := by
  unfold Levi
  rw [he]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i; exact Fin.elim0 i
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

end Setup

section Tau

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

theorem special_core [Fintype k] (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    (H : Subgroup (bigK σ 1)) [H.Normal] [H.FiniteIndex] {c : K}
    (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) :
    ∃ r ∈ ints k K, r ≠ 0 ∧ r⁻¹ ∉ ints k K ∧ σ r = r ∧ Deep k c r ∧
      (∀ x z : K, Deep k r x → Deep k r z → σ z + σ x * x + z = 0 →
        InCore H (low3 σ x z)) ∧
      ∀ h : smallGroup σ 1, Deep k (r^3) (h.val.val 0 0 - 1) →
        ∃ a : Kˣ, Deep k c ((a : K)-1) ∧ ∃ m ∈ H, Levi m.val a h := by
  obtain ⟨d, hd, hd0, hl⟩ := deep_three hdeg σ hσ H
  obtain ⟨r, hr, hr0, hrn, hsr, hrd, hrc⟩ := common_depth hdeg σ hσ hd hd0 hc hc0 hsc
  have hlow (x z : K) (hx : Deep k r x) (hz : Deep k r z)
      (he : σ z + σ x * x + z = 0) : InCore H (low3 σ x z) := by
    obtain ⟨v, hv, rfl⟩ := hrd.trans hx
    obtain ⟨w, hw, rfl⟩ := hrd.trans hz
    exact hl v hv w hw he
  refine ⟨r, hr, hr0, hrn, hsr, hrc, hlow, ?_⟩
  intro h hh
  obtain ⟨z, a, hz, hsz, he, ha, hai, had, hah⟩ :=
    cayley_lift ho hdeg σ hσ hr hr0 hrn hsr (small_norm σ h) hh
  obtain ⟨m, hm, hm'⟩ := core_pivot σ H hr hsr hlow hz hsz he ha hai
  refine ⟨Units.mk0 a ha, hrc.trans had, m, hm, levi_three ?_⟩
  rw [hm', special3, hah]
  rfl

theorem core_left {G W : Type} [Group G] (C L : Subgroup G)
    (F : G → W) (hf : ∀ g, ∀ l ∈ L, F (g*l) = F g)
    {m : C} (hm : m ∈ (L.subgroupOf C).normalCore) (k₀ : C) :
    F (m.val * k₀.val) = F k₀.val := by
  have h := (L.subgroupOf C).normalCore_normal.conj_mem m hm k₀⁻¹
  have hl : k₀.val⁻¹ * m.val * k₀.val ∈ L := by
    change k₀⁻¹ * m * (k₀⁻¹)⁻¹ ∈ _ at h
    rw [inv_inv] at h
    exact (L.subgroupOf C).normalCore_le h
  rw [← hf k₀.val _ hl, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

variable [Fintype k] {V : Type} [AddCommGroup V] [Module ℂ V]

/-- At the parameter cancelling the modulus the diagonal acts through
the two unitary characters alone. Compact flatness moves any witness to it. -/
theorem smooth_tau_of_compact (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {τ : smallGroup σ 1 →* (V ≃ₗ[ℂ] V)}
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c)
    {ψ : Kˣ →* ℂˣ} (hs : SmoothAt k ψ c)
    {f : ℂ → bigU σ 1 → V} (hf : Flat τ ψ f)
    (hne : ∃ s, ∃ u ∈ bigK σ 1, f s u ≠ 0) :
    ∃ d ∈ ints k K, d ≠ 0 ∧ σ d = d ∧
      ∀ h : smallGroup σ 1, Deep k d (h.val.val 0 0 - 1) → ∀ v, τ h v = v := by
  obtain ⟨s, u, hu, hv⟩ := hne
  obtain ⟨L, _, hfi, hR⟩ := hf.1
  let H := (L.subgroupOf (bigK σ 1)).normalCore
  obtain ⟨r, hr, hr0, _, hsr, _, _, hl⟩ := special_core ho hdeg σ hσ H hc hc0 hsc
  refine ⟨r^3, (ints k K).pow_mem hr 3, pow_ne_zero 3 hr0, by rw [map_pow, hsr], ?_⟩
  intro h hh
  obtain ⟨a, ha, m, hm, he⟩ := hl h hh
  let s₀ : ℂ := -((↑(1+1 : ℕ) : ℂ)/2)
  have hv' : f s₀ u ≠ 0 := (hf.2.2 s₀ s u hu).trans_ne hv
  have ht := hf.2.1 s₀ m.val a h he 1 (unip σ 1).one_mem u
  rw [mul_one, core_left _ L _ (hR s₀) hm ⟨u, hu⟩, hs a ha] at ht
  have hfix : f s₀ u = τ h (f s₀ u) := by simpa [s₀] using ht
  obtain ⟨b, hb⟩ := hscalar h
  rw [hb] at hfix
  have hb1 : b = 1 := smul_left_injective ℂ hv' (hfix.symm.trans (one_smul ℂ _).symm)
  intro v
  rw [hb, hb1, one_smul]

end Tau

section Parabolic

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

theorem mul_first (g h : bigU σ n) (hh : ∀ i : Fin (n+2), 0 < i.val → h.val.val i 0 = 0)
    (i : Fin (n+2)) :
    (g * h).val.val i 0 = g.val.val i 0 * h.val.val 0 0 := by
  change (g.val.val * h.val.val) i 0 = _
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · intro j _ hj
    rw [hh j (Nat.pos_of_ne_zero fun he => hj (Fin.ext he)), mul_zero]
  · simp

theorem parabolic_col {p : bigU σ n} (hp : p ∈ parabolic σ n) :
    ∀ i : Fin (n+2), 0 < i.val → p.val.val i 0 = 0 := by
  induction hp using Subgroup.closure_induction with
  | mem g h => exact h
  | one =>
    intro i hi
    change (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i 0 = 0
    exact Matrix.one_apply_ne (fun he => by subst i; exact (Nat.lt_irrefl 0 hi))
  | mul g h _ _ hg hh =>
    intro i hi
    rw [mul_first g h hh, hg i hi, zero_mul]
  | inv g _ hg =>
    have he (i) := mul_first g⁻¹ g hg i
    simp only [inv_mul_cancel, Subgroup.coe_one, Units.val_one] at he
    have hu := he 0
    rw [Matrix.one_apply_eq] at hu
    have hne := right_ne_zero_of_mul (hu.symm.trans_ne one_ne_zero)
    intro i hi
    have h := he i
    rw [Matrix.one_apply_ne (show i ≠ 0 from fun e => by subst i; exact Nat.lt_irrefl 0 hi)] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hne

theorem parabolic_diagonal (hn : n < 2) {g : bigU σ n} (hg : g ∈ parabolic σ n)
    (hd : ∀ i j : Fin (n+2), i.val + j.val = n+1 →
      σ (g.val.val i i) * g.val.val j j = 1) :
    ∃ m : bigU σ n, m.val.val = diagonal (fun i => g.val.val i i) ∧
      ∃ u ∈ unip σ n, g = m * u := by
  let d := fun i => g.val.val i i
  have hnz (i) : d i ≠ 0 := by
    let j : Fin (n+2) := ⟨n+1-i.val, by omega⟩
    exact right_ne_zero_of_mul ((hd j i (by dsimp [j]; omega)).trans_ne one_ne_zero)
  let M : Matrix.GeneralLinearGroup (Fin (n+2)) K :=
    ⟨diagonal d, diagonal (fun i => (d i)⁻¹), by
      rw [diagonal_mul_diagonal]; simp [hnz, diagonal_one], by
      rw [diagonal_mul_diagonal]; simp [hnz, diagonal_one]⟩
  have hM : M ∈ bigU σ n := by
    apply Subgroup.subset_closure
    change ((diagonal d).map σ).transpose * form n K * diagonal d = form n K
    rw [diagonal_map (map_zero σ), diagonal_transpose]
    ext i j
    rw [mul_diagonal, diagonal_mul, form, Matrix.of_apply]
    by_cases hij : i.val + j.val = n+1
    · simp only [hij, ↓reduceIte, mul_one]
      exact hd i j hij
    · simp [hij]
  let m : bigU σ n := ⟨M, hM⟩
  have hm : m ∈ parabolic σ n := by
    apply Subgroup.subset_closure
    intro i hi
    exact diagonal_apply_ne d (show i ≠ 0 from fun e => by subst i; exact Nat.lt_irrefl 0 hi)
  let u := m⁻¹ * g
  have he : g = m * u := (mul_inv_cancel_left m g).symm
  refine ⟨m, rfl, u, Subgroup.subset_closure ?_, he⟩
  refine ⟨(parabolic σ n).mul_mem ((parabolic σ n).inv_mem hm) hg, ?_, ?_⟩
  · intro i
    have h := congrArg (fun b : bigU σ n => b.val.val i i) he
    change d i = (diagonal d * u.val.val) i i at h
    rw [diagonal_mul] at h
    exact mul_left_cancel₀ (hnz i) (h.symm.trans (mul_one _).symm)
  · intro i j hij; omega

theorem small_of_norm (σ : K ≃ₐ[LaurentSeries k] K) (b : K) (hb : σ b * b = 1) :
    ∃ h : smallGroup σ 1, h.val.val 0 0 = b := by
  let A : Matrix.GeneralLinearGroup (Fin 1) K := ⟨!![b], !![σ b], by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm b, hb], by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, hb]⟩
  refine ⟨⟨A, Subgroup.subset_closure ?_⟩, rfl⟩
  change ((!![b] : Matrix (Fin 1) (Fin 1) K).map σ).transpose * anti 1 K * !![b] = _
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, anti, hb]

theorem split_parabolic [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hn : n < 2) {g : bigU σ n} (hg : g ∈ parabolic σ n) :
    ∃ (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n), Levi m a h ∧
      (∀ i, m.val.val i i = g.val.val i i) ∧ ∃ u ∈ unip σ n, g = m * u := by
  have hcol := parabolic_col hg
  have he (i j) := congrArg (fun A => A i j) (preserves σ (form n K) g.property)
  interval_cases n
  · have hc := hcol 1 (by decide)
    have ht := he 0 1
    simp [form, Matrix.mul_apply, Fin.sum_univ_two, hc] at ht
    have ha := σ.map_ne_zero_iff.mp (left_ne_zero_of_mul (ht.trans_ne one_ne_zero))
    have ht' := congrArg σ ht
    rw [map_mul, aut_involutive hdeg σ, map_one, mul_comm] at ht'
    obtain ⟨m, hm, hu⟩ := parabolic_diagonal (by decide) hg (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ht, ht'])
    refine ⟨m, Units.mk0 _ ha, 1, levi_two ?_, by intro i; rw [hm, diagonal_apply_eq], hu⟩
    rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eq_inv_of_mul_eq_one_right ht]
  · have hc := hcol 1 (by decide)
    have hd := hcol 2 (by decide)
    have ht := he 0 2
    have hx := he 0 1
    have hb := he 1 1
    simp [form, Matrix.mul_apply, Fin.sum_univ_three, hc, hd] at ht hx
    have ha' := left_ne_zero_of_mul (ht.trans_ne one_ne_zero)
    have ha := σ.map_ne_zero_iff.mp ha'
    have hy := hx.resolve_left ha
    simp [form, Matrix.mul_apply, Fin.sum_univ_three, hy] at hb
    have ht' := congrArg σ ht
    rw [map_mul, aut_involutive hdeg σ, map_one, mul_comm] at ht'
    obtain ⟨m, hm, hu⟩ := parabolic_diagonal (by decide) hg (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ht, ht', hb])
    obtain ⟨h, hh⟩ := small_of_norm σ _ hb
    refine ⟨m, Units.mk0 _ ha, h, levi_three ?_, by intro i; rw [hm, diagonal_apply_eq], hu⟩
    rw [hm, hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eq_inv_of_mul_eq_one_right ht]

end Parabolic

section Compact

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  [Fintype k] {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type}
  [AddCommGroup V] [Module ℂ V] {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)}
  {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}

omit [Fintype k] in
theorem iwasawa_levi (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (g : bigU σ n) :
    ∃ (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n), Levi m a h ∧
      ∃ u ∈ unip σ n, ∃ v ∈ bigK σ n, g = m * u * v := by
  obtain ⟨p, hp, v, hv, rfl⟩ := iwasawa hdeg σ hσ hn g
  obtain ⟨m, a, h, he, _, u, hu, rfl⟩ := split_parabolic hdeg hn hp
  exact ⟨m, a, h, he, u, hu, v, hv, rfl⟩

theorem Flat.compact_nonzero (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hne : f ≠ 0) :
    ∃ s, ∃ v ∈ bigK σ n, f s v ≠ 0 := by
  by_contra! hz
  apply hne
  funext s g
  obtain ⟨m, a, h, hm, u, hu, v, hv, rfl⟩ := iwasawa_levi hdeg hσ hn g
  rw [hf.2.1 s m a h hm u hu, hz s v hv, map_zero, smul_zero]
  rfl

theorem Flat.smooth_tau (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {τ : smallGroup σ 1 →* (V ≃ₗ[ℂ] V)}
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c)
    (hs : SmoothAt k ψ c) {f : ℂ → bigU σ 1 → V}
    (hf : Flat τ ψ f) (hne : f ≠ 0) :
    ∃ d ∈ ints k K, d ≠ 0 ∧ σ d = d ∧
      ∀ h : smallGroup σ 1, Deep k d (h.val.val 0 0 - 1) → ∀ v, τ h v = v :=
  smooth_tau_of_compact ho hdeg σ hσ hscalar hc hc0 hsc hs hf
    (hf.compact_nonzero hdeg hσ (by decide) hne)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem Flat.parabolic_fix (hf : Flat τ ψ f)
    {m : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (he : Levi m a h)
    {u : bigU σ n} (hu : u ∈ unip σ n) (ha : ψ a = 1) (hh : ∀ v, τ h v = v)
    (hp : m*u ∈ bigK σ n) {v : bigU σ n} (hv : v ∈ bigK σ n) (s : ℂ) :
    f s (m*u*v) = f s v := by
  let s₀ : ℂ := -((↑(n+1 : ℕ) : ℂ)/2)
  rw [hf.2.2 s s₀ _ ((bigK σ n).mul_mem hp hv), hf.2.1 _ _ _ _ he u hu, ha, hh,
    hf.2.2 s₀ s v hv]
  simp [s₀]

end Compact

section Entrywise

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {r : K}

theorem Deep.add {x y : K} (hx : Deep k r x) (hy : Deep k r y) : Deep k r (x+y) := by
  rw [← sub_neg_eq_add]; exact hx.sub hy.neg

theorem deep_sum {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, Deep k r (f i)) : Deep k r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Deep.zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem integral_entries {g : bigU σ n} (hg : g ∈ bigK σ n) (i j : Fin (n+2)) :
    g.val.val i j ∈ ints k K := by
  obtain ⟨A, hA⟩ := hg
  change Matrix.GeneralLinearGroup.map (ints k K).subtype A = g.val at hA
  rw [← hA]
  exact (A.val i j).property

def Near {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} (r : K) (g : bigU σ n) : Prop :=
  ∀ i j, Deep k r ((g.val.val - 1) i j)

theorem Near.diag {g : bigU σ n} (hg : Near r g) (i) :
    Deep k r (g.val.val i i - 1) := by
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq] using hg i i

theorem Near.off {g : bigU σ n} (hg : Near r g) {i j} (hij : i ≠ j) :
    Deep k r (g.val.val i j) := by
  simpa only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] using hg i j

theorem Near.weaken {g : bigU σ n} {d : K} (hg : Near r g) (hd : Deep k d r) :
    Near d g := fun i j => hd.trans (hg i j)

theorem Near.mul {g h : bigU σ n} (hg : Near r g) (hh : Near r h) (hi : h ∈ bigK σ n) :
    Near r (g*h) := by
  intro i j
  change Deep k r ((g.val.val * h.val.val - 1) i j)
  rw [show g.val.val * h.val.val - 1 =
      (g.val.val - 1) * h.val.val + (h.val.val - 1) by rw [sub_mul, one_mul]; abel,
    Matrix.add_apply, Matrix.mul_apply]
  exact (deep_sum _ _ (fun l _ => (hg i l).mul (integral_entries hi l j))).add (hh i j)

theorem Near.inv {g : bigU σ n} (hg : Near r g) (hi : g ∈ bigK σ n) :
    Near r g⁻¹ := by
  intro i j
  have he : (g⁻¹).val.val - 1 = -((g.val.val-1)*(g⁻¹).val.val) := by
    rw [sub_mul, one_mul, show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv, neg_sub]
  rw [he, Matrix.neg_apply, Matrix.mul_apply]
  exact (deep_sum _ _ (fun l _ =>
    (hg i l).mul (integral_entries ((bigK σ n).inv_mem hi) l j))).neg

theorem Near.conjugate {g v : bigU σ n} (hg : Near r g) (hv : v ∈ bigK σ n) :
    Near r (v*g*v⁻¹) := by
  intro i j
  change Deep k r ((v.val.val * g.val.val * (v⁻¹).val.val - 1) i j)
  rw [show v.val.val * g.val.val * (v⁻¹).val.val - 1 =
      v.val.val * (g.val.val - 1) * (v⁻¹).val.val by
      rw [mul_sub, mul_one, sub_mul, show v.val.val * (v⁻¹).val.val = 1 from v.val.val_inv],
    Matrix.mul_apply]
  apply deep_sum
  intro l _
  apply Deep.mul _ (integral_entries ((bigK σ n).inv_mem hv) l j)
  rw [Matrix.mul_apply]
  exact deep_sum _ _ fun t _ => (hg t l).mul' (integral_entries hv i t)

def congruence (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) (r : K) : Subgroup (bigU σ n) where
  carrier := {g | g ∈ bigK σ n ∧ Near r g}
  one_mem' := ⟨(bigK σ n).one_mem, by
    intro i j
    change Deep k r (((1 : Matrix (Fin (n+2)) (Fin (n+2)) K) - 1) i j)
    rw [sub_self, Matrix.zero_apply]; exact Deep.zero _⟩
  mul_mem' := fun hg hh => ⟨(bigK σ n).mul_mem hg.1 hh.1, hg.2.mul hh.2 hh.1⟩
  inv_mem' := fun hg => ⟨(bigK σ n).inv_mem hg.1, hg.2.inv hg.1⟩

theorem congruence_le (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) (r : K) :
    congruence σ n r ≤ bigK σ n := fun _ hg => hg.1

theorem congruence_normal (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) (r : K) :
    ((congruence σ n r).subgroupOf (bigK σ n)).Normal := by
  constructor
  intro g hg v
  have hh : Near r g.val := (show g.val ∈ congruence σ n r from hg).2
  exact ⟨(v*g*v⁻¹).property, hh.conjugate v.property⟩

end Entrywise

section Elimination

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {r : K}

theorem eliminate_two (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (H : Subgroup (bigK σ 0)) (hrn : r⁻¹ ∉ ints k K)
    (hl : ∀ z, Deep k r z → σ z + z = 0 → InCore H !![1, 0; z, 1])
    {g : bigU σ 0} (hg : Near r g) (hi : g ∈ bigK σ 0) :
    ∃ l ∈ H, l.val * g ∈ parabolic σ 0 ∧ Near r (l.val * g) := by
  have h := perturb_unit hdeg σ hσ hrn (hg.diag 0) one_ne_zero
    (by rw [inv_one]; exact Subring.one_mem _)
  rw [add_comm, sub_add_cancel] at h
  let a := g.val.val 0 0
  have ha : a ≠ 0 := h.1
  have hsa : σ a ≠ 0 := σ.map_ne_zero_iff.mpr ha
  let z := g.val.val 1 0 / a
  have hz : Deep k r z := by
    unfold z
    rw [div_eq_mul_inv]
    exact (hg.off (by decide : (1 : Fin 2) ≠ 0)).mul h.2
  have he := congrArg (fun A => A 0 0) (preserves σ (form 0 K) g.property)
  simp [form, Matrix.mul_apply, Fin.sum_univ_two] at he
  have he' : σ (-z) + -z = 0 := by
    unfold z
    rw [map_neg, map_div₀]
    field_simp
    unfold a
    linear_combination -he
  obtain ⟨l, hl, hm⟩ := hl _ hz.neg he'
  refine ⟨l, hl, Subgroup.subset_closure ?_, Near.mul ?_ hg hi⟩
  · intro i hi'
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi').elim
    · change (l.val.val.val * g.val.val) 1 0 = 0
      rw [hm]
      simp [Matrix.mul_apply, Fin.sum_univ_two, z, a, div_mul_cancel₀ _ h.1]
  · intro i j
    rw [hm]
    fin_cases i <;> fin_cases j <;> simp [Deep.zero, hz.neg]

theorem eliminate_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (H : Subgroup (bigK σ 1)) (hrn : r⁻¹ ∉ ints k K)
    (hsr : σ r = r)
    (hl : ∀ x z, Deep k r x → Deep k r z → σ z + σ x * x + z = 0 →
      InCore H (low3 σ x z))
    {g : bigU σ 1} (hg : Near r g) (hi : g ∈ bigK σ 1) :
    ∃ l ∈ H, l.val * g ∈ parabolic σ 1 ∧ Near r (l.val * g) := by
  have h := perturb_unit hdeg σ hσ hrn (hg.diag 0) one_ne_zero
    (by rw [inv_one]; exact Subring.one_mem _)
  rw [add_comm, sub_add_cancel] at h
  let a := g.val.val 0 0
  have ha : a ≠ 0 := h.1
  have hsa : σ a ≠ 0 := σ.map_ne_zero_iff.mpr ha
  let x := g.val.val 1 0 / a
  let z := g.val.val 2 0 / a
  have hx : Deep k r x := by
    unfold x
    rw [div_eq_mul_inv]
    exact (hg.off (by decide : (1 : Fin 3) ≠ 0)).mul h.2
  have hz : Deep k r z := by
    unfold z
    rw [div_eq_mul_inv]
    exact (hg.off (by decide : (2 : Fin 3) ≠ 0)).mul h.2
  have he := congrArg (fun A => A 0 0) (preserves σ (form 1 K) g.property)
  simp [form, Matrix.mul_apply, Fin.sum_univ_three] at he
  have he' : σ z + σ x * x + z = 0 := by
    unfold z x
    rw [map_div₀, map_div₀]
    field_simp
    unfold a
    linear_combination he
  have hl' : σ (σ z) + σ (-x) * (-x) + σ z = 0 := by
    rw [aut_involutive hdeg σ, map_neg, neg_mul_neg]
    linear_combination he'
  obtain ⟨l, hl, hm⟩ := hl _ _ hx.neg (hz.conj σ hsr) hl'
  rw [low3, map_neg, neg_neg] at hm
  refine ⟨l, hl, Subgroup.subset_closure ?_, Near.mul ?_ hg hi⟩
  · intro i hi'
    have hx' : g.val.val 1 0 = x * a := (div_mul_cancel₀ _ ha).symm
    have hz' : g.val.val 2 0 = z * a := (div_mul_cancel₀ _ ha).symm
    change (l.val.val.val * g.val.val) i 0 = 0
    rw [hm]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi').elim
    · simp [Matrix.mul_apply, Fin.sum_univ_three, hx', a]
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, hx', hz']
      change σ z * a + σ x * (x * a) + 1 * (z*a) = 0
      linear_combination a * he'
  · intro i j
    rw [hm]
    fin_cases i <;> fin_cases j <;>
      simp [Deep.zero, hx.neg, hz.conj σ hsr, hx.conj σ hsr]

end Elimination

section FiniteCongruence

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

theorem finite_base_quotients (k : Type) [Field k] [Fintype k] :
    Ring.HasFiniteQuotients (LaurentSeries.powerSeries_as_subring k) := by
  let e := LaurentSeries.powerSeriesEquivSubring k
  have : Finite (IsLocalRing.ResidueField (PowerSeries k)) :=
    Finite.of_injective _ (PowerSeries.residueFieldOfPowerSeries (k := k)).injective
  constructor
  intro I hI
  let J := Ideal.comap e.toRingHom I
  have hIJ : I = Ideal.map e.toRingHom J :=
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm
  have hJ : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at hIJ
    exact hI hIJ
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (PowerSeries k)
    (by rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance) J hJ
  have : Finite (PowerSeries k ⧸ J) := by rw [hn]; infer_instance
  exact Finite.of_surjective _ (Ideal.quotientEquiv J I e hIJ).surjective

theorem finite_integer_quotients (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] : Ring.HasFiniteQuotients (ints k K) := by
  let R := LaurentSeries.powerSeries_as_subring k
  let e := LaurentSeries.powerSeriesEquivSubring k
  let S := integralClosure R K
  have : Ring.HasFiniteQuotients R := finite_base_quotients k
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing R (LaurentSeries k) :=
    IsFractionRing.of_ringEquiv_left e.symm (by
      intro x
      exact congrArg (fun a : R => (a : LaurentSeries k)) (e.apply_symm_apply x).symm)
  have : Module.Finite R S := IsIntegralClosure.finite R (LaurentSeries k) K S
  exact Ring.HasFiniteQuotients.of_module_finite R S

theorem near_quotient {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {r : K}
    (g h : bigK σ n)
    (hd : ∀ i j, Deep k r (h.val.val.val i j - g.val.val.val i j)) :
    Near r (g.val⁻¹ * h.val) := by
  intro i j
  change Deep k r (((g.val⁻¹).val.val * h.val.val.val - 1) i j)
  rw [show (g.val⁻¹).val.val * h.val.val.val - 1 =
      (g.val⁻¹).val.val * (h.val.val.val - g.val.val.val) by
      rw [mul_sub, show (g.val⁻¹).val.val * g.val.val.val = 1 from g.val.val.inv_val],
    Matrix.mul_apply]
  exact deep_sum _ _ fun l _ =>
    (hd l j).mul' (integral_entries ((bigK σ n).inv_mem g.property) i l)

theorem congruence_finite_index [Fintype k] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] (σ : K ≃ₐ[LaurentSeries k] K)
    (n : ℕ) {r : K} (hr : r ∈ ints k K) (hr0 : r ≠ 0) :
    ((congruence σ n r).subgroupOf (bigK σ n)).FiniteIndex := by
  let R := ints k K
  let t : R := ⟨r, hr⟩
  let I := Ideal.span ({t} : Set R)
  have ht : t ≠ 0 := fun h => hr0 (congrArg Subtype.val h)
  have : Ring.HasFiniteQuotients R := finite_integer_quotients k K
  have : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp ht)
  let H := (congruence σ n r).subgroupOf (bigK σ n)
  let code (g : bigK σ n) (i j : Fin (n+2)) :=
    Ideal.Quotient.mk I (⟨_, integral_entries g.property i j⟩ : R)
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  refine Finite.of_injective (fun x : bigK σ n ⧸ H => code x.out) ?_
  intro x y he
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
  refine ⟨(x.out⁻¹ * y.out).property, near_quotient x.out y.out ?_⟩
  intro i j
  have hd : code y.out i j = code x.out i j := congrFun (congrFun he.symm i) j
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd)
  exact ⟨v, v.property, congrArg Subtype.val hv⟩

end FiniteCongruence

section Stability

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

theorem elimination_bound (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    (H : Subgroup (bigK σ n)) [H.FiniteIndex] [H.Normal]
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) :
    ∃ r ∈ ints k K, r ≠ 0 ∧ σ r = r ∧ Deep k c r ∧
      ∀ g ∈ congruence σ n r, ∃ l ∈ H, l.val * g ∈ parabolic σ n ∧ Near r (l.val * g) := by
  interval_cases n
  · obtain ⟨d, hd, hd0, hl⟩ := deep_two σ H
    obtain ⟨r, hr, hr0, hrn, hsr, hrd, hrc⟩ := common_depth hdeg σ hσ hd hd0 hc hc0 hsc
    refine ⟨r, hr, hr0, hsr, hrc, fun g hg => eliminate_two hdeg hσ H hrn ?_ hg.2 hg.1⟩
    intro z hz he
    obtain ⟨v, hv, rfl⟩ := hrd.trans hz
    exact hl v hv he
  · obtain ⟨d, hd, hd0, hl⟩ := deep_three hdeg σ hσ H
    obtain ⟨r, hr, hr0, hrn, hsr, hrd, hrc⟩ := common_depth hdeg σ hσ hd hd0 hc hc0 hsc
    refine ⟨r, hr, hr0, hsr, hrc, fun g hg => eliminate_three hdeg hσ H hrn hsr ?_ hg.2 hg.1⟩
    intro x z hx hz he
    obtain ⟨v, hv, rfl⟩ := hrd.trans hx
    obtain ⟨w, hw, rfl⟩ := hrd.trans hz
    exact hl v hv w hw he

variable [Fintype k] {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)}
  {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}

def TorusFix {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V] (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (d : K) : Prop :=
  ∀ h : smallGroup σ n, (∀ i, Deep k d (h.val.val i i - 1)) → ∀ v, τ h v = v

theorem Flat.torus_fix (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c)
    (hs : SmoothAt k ψ c) (hf : Flat τ ψ f) (hne : f ≠ 0) :
    ∃ d ∈ ints k K, d ≠ 0 ∧ σ d = d ∧ TorusFix τ d := by
  interval_cases n
  · refine ⟨1, Subring.one_mem _, one_ne_zero, map_one σ, ?_⟩
    intro h _ v
    have he : h = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i
      exact Fin.elim0 i
    rw [he, map_one]; rfl
  · obtain ⟨d, hd, hd0, hsd, ht⟩ := Flat.smooth_tau ho hdeg hσ hscalar hc hc0 hsc hs hf hne
    exact ⟨d, hd, hd0, hsd, fun h hh => ht h (hh 0)⟩

theorem Flat.stable_congruence (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    {c d : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c)
    (hs : SmoothAt k ψ c) (hd : d ∈ ints k K) (hd0 : d ≠ 0) (hsd : σ d = d)
    (ht : TorusFix τ d) :
    ∃ r ∈ ints k K, r ≠ 0 ∧ σ r = r ∧
      ((congruence σ n r).subgroupOf (bigK σ n)).FiniteIndex ∧
      ∀ s g, ∀ l ∈ congruence σ n r, f s (g*l) = f s g := by
  obtain ⟨L, _, hfi, hR⟩ := hf.1
  let H := (L.subgroupOf (bigK σ n)).normalCore
  obtain ⟨r, hr, hr0, hsr, hcr, hel⟩ := elimination_bound hdeg hσ hn H
    ((ints k K).mul_mem hc hd) (mul_ne_zero hc0 hd0) (by rw [map_mul, hsc, hsd])
  have hrc : Deep k c r := ((Deep.self c).mul hd).trans hcr
  have hrd : Deep k d r := ((Deep.self d).mul' hc).trans hcr
  have hleft (s : ℂ) (l : bigU σ n) (hl : l ∈ congruence σ n r)
      (v : bigU σ n) (hv : v ∈ bigK σ n) : f s (l*v) = f s v := by
    obtain ⟨b, hb, hp, hnear⟩ := hel l hl
    have hbl := (bigK σ n).mul_mem b.property hl.1
    obtain ⟨m, a, h, he, hm, u, hu, heu⟩ := split_parabolic hdeg hn hp
    have ha : ψ a = 1 := hs a (hrc.trans (by rw [← he.1, hm]; exact hnear.diag _))
    have hh : ∀ v, τ h v = v := ht h (fun i => hrd.trans (by
      rw [← he.2.2.1 i i, hm]; exact hnear.diag _))
    have hfix := core_left _ L _ (hR s) hb ⟨l*v, (bigK σ n).mul_mem hl.1 hv⟩
    change f s (b.val * (l*v)) = f s (l*v) at hfix
    rw [← hfix, ← mul_assoc, heu]
    exact hf.parabolic_fix he hu ha hh (heu ▸ hbl) hv s
  refine ⟨r, hr, hr0, hsr, congruence_finite_index σ n hr hr0, ?_⟩
  intro s g l hl
  obtain ⟨m, a, h, he, u, hu, v, hv, rfl⟩ := iwasawa_levi hdeg hσ hn g
  have hcon : v*l*v⁻¹ ∈ congruence σ n r :=
    ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hv hl.1) ((bigK σ n).inv_mem hv),
      hl.2.conjugate hv⟩
  have hvl := hleft s _ hcon v hv
  rw [inv_mul_cancel_right] at hvl
  rw [mul_assoc (m*u), hf.2.1 s m a h he u hu, hvl, hf.2.1 s m a h he u hu]

end Stability

section Power

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

noncomputable def tpow (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) := algebraMap (LaurentSeries k) K (HahnSeries.single (m : ℤ) (1 : k))

theorem tpow_ne (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) : tpow k K m ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (LaurentSeries k) K).injective).mpr
    (HahnSeries.single_ne_zero one_ne_zero)

theorem tpow_mem (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) : tpow k K m ∈ ints k K := by
  apply base_integral
  apply (LaurentSeries.val_le_one_iff_eq_coe k _).mpr
  exact ⟨PowerSeries.X ^ m, by simp [HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]⟩

theorem tpow_add (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m l : ℕ) : tpow k K (m+l) = tpow k K m * tpow k K l := by
  rw [tpow, tpow, tpow, ← map_mul, HahnSeries.single_mul_single, Nat.cast_add, one_mul]

theorem tpow_dvd {m l : ℕ} (h : m ≤ l) : Deep k (tpow k K m) (tpow k K l) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, tpow_mem k K j, tpow_add k K _ _⟩

variable [Fintype k] [Module.Finite (LaurentSeries k) K]
  [Algebra.IsSeparable (LaurentSeries k) K]

/-- The powers of the parameter of the base are cofinal among all
nonzero principal integral ideals, including in the ramified case. -/
theorem depth_power {r : K} (hr : r ∈ ints k K) (hr0 : r ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ Deep k r (tpow k K m) := by
  let R := LaurentSeries.powerSeries_as_subring k
  let S := integralClosure R K
  let e := LaurentSeries.powerSeriesEquivSubring k
  let t : S := ⟨r, hr⟩
  let I := Ideal.span ({t} : Set S)
  have ht : t ≠ 0 := fun h => hr0 (congrArg Subtype.val h)
  have : Ring.HasFiniteQuotients S := finite_integer_quotients k K
  have : Finite (S ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp ht)
  let j := (algebraMap R S).comp e.toRingHom
  let φ := (Ideal.Quotient.mk I).comp j
  have : Finite (PowerSeries k ⧸ RingHom.ker φ) :=
    Finite.of_injective _ (RingHom.quotientKerEquivRange φ).injective
  have : Finite (IsLocalRing.ResidueField (PowerSeries k)) :=
    Finite.of_injective _ (PowerSeries.residueFieldOfPowerSeries (k := k)).injective
  obtain ⟨n, hn⟩ := IsLocalRing.finite_quotient_iff.mp
    (inferInstance : Finite (PowerSeries k ⧸ RingHom.ker φ))
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem] at hn
  have hv : j (PowerSeries.X^n) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hn
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hv
  have hd : Deep k r (tpow k K n) := by
    refine ⟨y, y.property, ?_⟩
    have he := congrArg (fun a : S => (a : K)) hy
    change algebraMap (LaurentSeries k) K ((HahnSeries.ofPowerSeries ℤ k) (PowerSeries.X^n)) =
      r * (y : K) at he
    simpa [tpow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow] using he
  exact ⟨n+1, by omega, hd.trans (tpow_dvd (by omega))⟩

theorem Flat.open_stabilizer {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)}
    {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V} (hf : Flat τ ψ f)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hs : SmoothAt k ψ c) :
    ∃ m : ℕ, 1 ≤ m ∧
      ((congruence σ n (tpow k K m)).subgroupOf (bigK σ n)).FiniteIndex ∧
      ∀ s g, ∀ l ∈ congruence σ n (tpow k K m), f s (g*l) = f s g := by
  have hfi (m : ℕ) := congruence_finite_index σ n (tpow_mem k K m) (tpow_ne k K m)
  by_cases hzero : f = 0
  · exact ⟨1, le_rfl, hfi 1, by simp [hzero]⟩
  obtain ⟨d, hd, hd0, hsd, ht⟩ := Flat.torus_fix ho hdeg hσ hn hscalar hc hc0 hsc hs hf hzero
  obtain ⟨r, hr, hr0, _, _, hfix⟩ := hf.stable_congruence hdeg hσ hn hc hc0 hsc hs hd hd0 hsd ht
  obtain ⟨m, hm, hm'⟩ := depth_power hr hr0
  exact ⟨m, hm, hfi m, fun s g l hl => hfix s g l ⟨hl.1, hl.2.weaken hm'⟩⟩

end Power

section Series

variable {ι : Type} {p : ι → ι} {d : ℕ}

/-- A finite set of classes may always be enlarged to one closed under
contraction, since each orbit eventually reaches the central class. -/
theorem contraction_hull {o : ι} (ho : p o = o)
    (hp : ∀ x, ∃ n : ℕ, p^[n] x = o) (s : Finset ι) :
    ∃ t : Finset ι, s ⊆ t ∧ ∀ x ∈ t, p x ∈ t := by
  classical
  have horbit (x : ι) : ∃ t : Finset ι, x ∈ t ∧ ∀ y ∈ t, p y ∈ t := by
    obtain ⟨n, hn⟩ := hp x
    refine ⟨(Finset.range (n+1)).image (fun m => p^[m] x), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    · intro y hy
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      have hle := Finset.mem_range.mp hm
      by_cases he : m = n
      · subst m
        exact Finset.mem_image.mpr ⟨n, hm, by rw [hn, ho]⟩
      · exact Finset.mem_image.mpr ⟨m+1, Finset.mem_range.mpr (by omega),
          Function.iterate_succ_apply' p m x⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    obtain ⟨u, hu, hu'⟩ := horbit x
    refine ⟨u ∪ t, Finset.insert_subset (Finset.mem_union_left _ hu)
      (ht.trans Finset.subset_union_right), ?_⟩
    intro y hy
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp (hu' y) (ht' y))

theorem contraction_bound (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    (f : ι → ℂ) (t : Finset ι) (ht : ∀ x ∈ t, p x ∈ t) :
    ∑ i ∈ t, ‖f (p i)‖ ≤ (d : ℝ) * ∑ i ∈ t, ‖f i‖ := by
  classical
  have hi : t.image e ⊆ t ×ˢ (Finset.univ : Finset (Fin d)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨by rw [he]; exact ht x hx, Finset.mem_univ _⟩
  calc
    _ = ∑ y ∈ t.image e, ‖f y.1‖ := by rw [Finset.sum_image e.injective.injOn]; simp_rw [he]
    _ ≤ ∑ y ∈ t ×ˢ (Finset.univ : Finset (Fin d)), ‖f y.1‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => norm_nonneg _)
    _ = _ := by simp [Finset.sum_product_right]

theorem contraction_summable (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {o : ι} (ho : p o = o) (hp : ∀ x, ∃ n : ℕ, p^[n] x = o)
    (f : ι → ℂ) (a : ℂ) (ha : ‖a‖ * d < 1)
    (s : Finset ι) (hs : ∀ i ∉ s, f i = a * f (p i)) : Summable f := by
  classical
  let b := fun i => f i - a * f (p i)
  have hb (i : ι) (hi : i ∉ s) : b i = 0 := sub_eq_zero.mpr (hs i hi)
  apply Summable.of_norm
  refine summable_of_sum_le (c := (∑ i ∈ s, ‖b i‖) / (1 - ‖a‖ * d))
    (fun i => norm_nonneg _) ?_
  intro u
  obtain ⟨t, hut, hpt⟩ := contraction_hull ho hp (u ∪ s)
  have hst : s ⊆ t := Finset.subset_union_right.trans hut
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left.trans hut)
    (fun _ _ _ => norm_nonneg _)).trans ?_
  have heq : ∑ i ∈ s, ‖b i‖ = ∑ i ∈ t, ‖b i‖ :=
    Finset.sum_subset hst fun i _ hi => by rw [hb i hi, norm_zero]
  have hh : ∑ i ∈ t, ‖f i‖ ≤ ∑ i ∈ t, (‖b i‖ + ‖a‖ * ‖f (p i)‖) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := norm_add_le (b i) (a * f (p i))
    rw [norm_mul, show b i + a * f (p i) = f i from sub_add_cancel _ _] at h
    exact h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [le_div_iff₀ (sub_pos.mpr ha), heq]
  have h' := mul_le_mul_of_nonneg_left (contraction_bound e he f t hpt) (norm_nonneg a)
  linarith

theorem repeated_sum (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {f : ι → ℂ} (hf : Summable f) :
    HasSum (fun i => f (p i)) ((d : ℂ) * ∑' i, f i) := by
  let F : ι × Fin d → ℂ := fun y => f y.1
  have hF : Summable F := by
    have h := (summable_norm_iff.mpr hf).mul_of_nonneg
      (hasSum_fintype (fun _ : Fin d => (1 : ℝ))).summable (fun _ => norm_nonneg _)
      (fun _ => zero_le_one)
    apply Summable.of_norm
    simpa only [F, mul_one] using h
  have hs : HasSum F ((d : ℂ) * ∑' i, f i) := by
    convert hF.hasSum using 1
    rw [hF.tsum_prod]
    simp [F, tsum_fintype, tsum_mul_left]
  convert e.hasSum_iff.mpr hs using 1
  funext i
  simp only [Function.comp_apply, F, he]

/-- Sum the annuli using the first difference under contraction. This
telescopes the entire tail without any choice of coset representatives. -/
theorem geometric_defect (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {o : ι} (ho : p o = o) (hp : ∀ x, ∃ n : ℕ, p^[n] x = o)
    (f : ι → ℂ) (a : ℂ) (ha : ‖a‖ * d < 1)
    (s : Finset ι) (hs : ∀ i ∉ s, f i = a * f (p i)) :
    HasSum f ((∑ i ∈ s, (f i - a * f (p i))) / (1 - a * d)) := by
  have hf := contraction_summable e he ho hp f a ha s hs
  have hh := hf.hasSum.sub ((repeated_sum e he hf).mul_left a)
  have hb : HasSum (fun i => f i - a * f (p i)) (∑ i ∈ s, (f i - a * f (p i))) :=
    hasSum_sum_of_ne_finset_zero fun i hi => sub_eq_zero.mpr (hs i hi)
  have hne : 1 - a * (d : ℂ) ≠ 0 := by
    intro hx
    have h := congrArg norm (sub_eq_zero.mp hx)
    rw [norm_mul, norm_one, Complex.norm_natCast] at h
    exact ha.ne h.symm
  rw [← hh.unique hb, show (∑' i, f i) - a * (d * ∑' i, f i) =
    (∑' i, f i) * (1 - a * d) by ring, mul_div_cancel_right₀ _ hne]
  exact hf.hasSum

end Series

section Rational

open Polynomial

noncomputable def parameter (q : ℕ) (s : ℂ) : ℂ := (q : ℂ) ^ (-s)

theorem parameter_ne {q : ℕ} (hq : 1 < q) (s : ℂ) : parameter q s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (show q ≠ 0 by omega)))

theorem parameter_lt {q : ℕ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖parameter q s‖ < 1 := by
  have hr : (1 : ℝ) < q := by exact_mod_cast hq
  rw [parameter, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hr), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hr (neg_neg_of_pos hs)

theorem parameter_zpow {q : ℕ} (hq : 1 < q) (j : ℤ) (s : ℂ) :
    (((q : ℝ)^(-j) : ℝ) : ℂ) ^ s = parameter q s ^ j := by
  have ha : (q : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
  rw [Complex.ofReal_zpow, Complex.ofReal_natCast,
    ← Complex.cpow_int_mul' (x := (q:ℂ)) (n := -j)
      (by rw [ha, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [ha, mul_zero]; exact Real.pi_pos.le), Int.cast_neg, neg_mul, ← mul_neg,
    Complex.cpow_int_mul]
  rfl

def Laurent (q : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, F s = parameter q s ^ j * P.eval (parameter q s)

namespace Laurent

variable {q : ℕ} {F G : ℂ → ℂ}

theorem const (q : ℕ) (a : ℂ) : Laurent q (fun _ => a) :=
  ⟨0, C a, by simp⟩

theorem power (q : ℕ) (j : ℤ) : Laurent q (fun s => parameter q s ^ j) :=
  ⟨j, 1, by simp⟩

theorem mul (hF : Laurent q F) (hG : Laurent q G) (hq : 1 < q) :
    Laurent q (fun s => F s * G s) := by
  obtain ⟨j, P, hP⟩ := hF
  obtain ⟨l, Q, hQ⟩ := hG
  exact ⟨j+l, P*Q, fun s => by dsimp only; rw [hP, hQ, eval_mul, zpow_add₀ (parameter_ne hq s)]; ring⟩

theorem shift (hF : Laurent q F) (hq : 1 < q) :
    ∃ j : ℤ, ∀ l : ℤ, l ≤ j → ∃ P : Polynomial ℂ, ∀ s,
      F s = parameter q s ^ l * P.eval (parameter q s) := by
  obtain ⟨j, P, hP⟩ := hF
  refine ⟨j, fun l hl => ⟨X ^ (j-l).toNat * P, ?_⟩⟩
  intro s
  rw [hP, eval_mul, eval_pow, eval_X, ← mul_assoc,
    ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hl),
    ← zpow_add₀ (parameter_ne hq s), add_sub_cancel]

theorem add (hF : Laurent q F) (hG : Laurent q G) (hq : 1 < q) :
    Laurent q (fun s => F s + G s) := by
  obtain ⟨j, hj⟩ := hF.shift hq
  obtain ⟨l, hl⟩ := hG.shift hq
  obtain ⟨P, hP⟩ := hj _ (min_le_left j l)
  obtain ⟨Q, hQ⟩ := hl _ (min_le_right j l)
  exact ⟨min j l, P+Q, fun s => by dsimp only; rw [hP, hQ, eval_add, mul_add]⟩

theorem sub (hF : Laurent q F) (hG : Laurent q G) (hq : 1 < q) :
    Laurent q (fun s => F s - G s) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hF.add ((const q (-1)).mul hG hq) hq

theorem sum {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i, Laurent q (f i)) (hq : 1 < q) :
    Laurent q (fun s => ∑ i ∈ t, f i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const q 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih hq

theorem divide (hF : Laurent q F) {D Q : Polynomial ℂ} (hd : D ∣ Q) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter q s) ≠ 0 →
      F s / D.eval (parameter q s) =
        parameter q s ^ j * (P.eval (parameter q s) / Q.eval (parameter q s)) := by
  obtain ⟨j, P, hP⟩ := hF
  obtain ⟨R, rfl⟩ := hd
  refine ⟨j, P*R, ?_⟩
  intro s hs
  rw [eval_mul] at hs
  rw [hP, eval_mul, eval_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul hs), mul_div_assoc]

end Laurent

variable {ι V : Type} [AddCommGroup V] [Module ℂ V]

noncomputable def annularValue (q d : ℕ) (a : ℂ) (p : ι → ι) (t : Finset ι)
    (F : ℂ → ι → V) (s : ℂ) : V :=
  ((factor a).eval (parameter q s))⁻¹ •
    ∑ i ∈ t, (F s i - (a * parameter q s ^ 4 / d) • F s (p i))

theorem annular_apply (q d : ℕ) (a : ℂ) (p : ι → ι) (t : Finset ι)
    (F : ℂ → ι → V) (s : ℂ) (φ : V →ₗ[ℂ] ℂ) :
    φ (annularValue q d a p t F s) =
      (∑ i ∈ t, (φ (F s i) - (a * parameter q s ^ 4 / d) * φ (F s (p i)))) /
        (factor a).eval (parameter q s) := by
  simp only [annularValue, map_smul, map_sum, map_sub, smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]

theorem annular_rational {q d : ℕ} (hq : 1 < q) (a : ℂ)
    (p : ι → ι) (t : Finset ι) (F : ℂ → ι → V) (φ : V →ₗ[ℂ] ℂ)
    (hF : ∀ i, Laurent q fun s => φ (F s i)) {Q : Polynomial ℂ} (hQ : factor a ∣ Q) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter q s) ≠ 0 →
      φ (annularValue q d a p t F s) =
        parameter q s ^ j * (P.eval (parameter q s) / Q.eval (parameter q s)) := by
  have hr : Laurent q (fun s => a * parameter q s ^ 4 / d) := by
    simpa only [zpow_ofNat, div_eq_mul_inv] using
      ((Laurent.const q a).mul (Laurent.power q 4) hq).mul (Laurent.const q (d : ℂ)⁻¹) hq
  simp_rw [annular_apply]
  exact (Laurent.sum t (fun i s => φ (F s i) - (a * parameter q s ^ 4 / d) * φ (F s (p i)))
    (fun i => (hF i).sub (hr.mul (hF (p i)) hq) hq) hq).divide hQ

theorem annular_hasSum {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    {a : ℂ} (ha : ‖a‖ = 1) {p : ι → ι}
    (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {o : ι} (ho : p o = o) (hp : ∀ x, ∃ n : ℕ, p^[n] x = o)
    (t : Finset ι) (F : ℂ → ι → V) (s : ℂ) (hs : 0 < s.re)
    (ht : ∀ i ∉ t, F s i = (a * parameter q s ^ 4 / d) • F s (p i))
    (φ : V →ₗ[ℂ] ℂ) :
    HasSum (fun i => φ (F s i)) (φ (annularValue q d a p t F s)) := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : ‖a * parameter q s ^ 4 / d‖ * d < 1 := by
    rw [norm_div, Complex.norm_natCast, div_mul_cancel₀ _ hdr, norm_mul, norm_pow, ha, one_mul]
    exact pow_lt_one₀ (norm_nonneg _) (parameter_lt hq hs) (by decide)
  have H := geometric_defect e he ho hp (fun i => φ (F s i)) _ hc t
    (fun i hi => by rw [ht i hi, map_smul, smul_eq_mul])
  rw [div_mul_cancel₀ _ hdc] at H
  rw [annular_apply, factor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  exact H

end Rational

end LocalV2
