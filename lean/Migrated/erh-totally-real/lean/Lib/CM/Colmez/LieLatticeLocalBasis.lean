import Lib.CM.Colmez.LieLatticeSmooth
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# The coordinates of a chart at the zero section are a local basis of the Lie lattice

Let `A` be a smooth commutative group scheme of relative dimension `n` over `Spec 𝓞 K`, `z` a
chart at the origin of the generic fibre and `Q` a maximal ideal of `𝓞 K`. There are `g ∉ Q` and
a chart `w` at the origin with the zero section over `S = 𝓞 K[1/g]` in its domain such that, with
`C` the change of chart from `z` to `w`:

* `c ∈ lieLattice A z ⟹ C c ∈ S^n`;
* `C c ∈ S^n ⟹ d • c ∈ lieLattice A z` for some `d ∉ Q`

(`New.Arakelov.exists_local_basis_lieLattice`). So the localisation of the Lie lattice at `Q` is
`C⁻¹ (𝓞_{K,Q}^n)`: it is free of rank `n`, and its reduction modulo `Q` is `(𝓞 K / Q)^n` in the
coordinates `w`.

Proof. Cover `Spec 𝓞 K` by charts at the zero section (`exists_chart_at_prime`), choosing for
every prime `x ≠ Q` a localisation `𝓞 K[1/g_x]` with `g_x ∈ Q`: then `Q` lies in one member of
the cover only. The Lie lattice is cut out by the conditions `C_j c ∈ S_j^n`
(`mem_lieLattice_iff_of_isChartCover`); the conditions at the members other than the one of `Q`
hold for `d c` with `d ∉ Q`, because in `𝓞 K[1/g]` with `g ∈ Q` every element of `K` has a
denominator outside `Q` (`New.exists_notMem_mul_mem_range`).
-/

noncomputable section

namespace New

/-- **Denominators outside `Q` in a localisation away from an element of `Q`.** Let `R` be a
domain with finite quotients by nonzero ideals, `Q` a prime ideal, `g ∈ Q` and `S = R[1/g]` with
its map `ρ` to the fraction field `K`. For finitely many `x k ∈ K` there is `d ∉ Q` with all
`d * x k` in `S`. -/
theorem exists_notMem_mul_mem_range {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (hfin : ∀ I : Ideal R, I ≠ ⊥ → Finite (R ⧸ I))
    (Q : Ideal R) [hQ : Q.IsPrime] {g : R} (hg : g ∈ Q) {S : Type*} [CommRing S] [Algebra R S]
    [IsLocalization.Away g S] (ρ : S →+* K) (hρ : ρ.comp (algebraMap R S) = algebraMap R K)
    {κ : Type*} [Finite κ] (x : κ → K) :
    ∃ d : R, d ∉ Q ∧ ∀ k, algebraMap R K d * x k ∈ Set.range ρ := by
  have hρ' (a : R) : ρ (algebraMap R S a) = algebraMap R K a := RingHom.congr_fun hρ a
  -- the ideal of the `d` that work
  let E : Ideal R :=
    { carrier := {d | ∀ k, algebraMap R K d * x k ∈ Set.range ρ}
      add_mem' := by
        intro a b ha hb k
        obtain ⟨s, hs⟩ := ha k
        obtain ⟨s', hs'⟩ := hb k
        exact ⟨s + s', by rw [map_add, hs, hs', map_add, add_mul]⟩
      zero_mem' := fun k ↦ ⟨0, by rw [map_zero, map_zero, zero_mul]⟩
      smul_mem' := by
        intro a d hd k
        obtain ⟨s, hs⟩ := hd k
        exact ⟨algebraMap R S a * s, by rw [map_mul, hρ', hs, smul_eq_mul, map_mul, mul_assoc]⟩ }
  have hE (d : R) : d ∈ E ↔ ∀ k, algebraMap R K d * x k ∈ Set.range ρ := Iff.rfl
  -- it is not zero
  have hE0 : E ≠ ⊥ := by
    obtain ⟨⟨b, hb⟩, hbx⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
    intro hbot
    have h1 : b ∈ E := by
      rw [hE]
      intro k
      obtain ⟨r, hr⟩ := hbx k
      exact ⟨algebraMap R S r, by rw [hρ', hr, Algebra.smul_def]⟩
    rw [hbot, Ideal.mem_bot] at h1
    exact nonZeroDivisors.ne_zero hb h1
  -- it is saturated for `g`
  have hsat (d : R) (hd : g * d ∈ E) : d ∈ E := by
    rw [hE] at hd ⊢
    intro k
    obtain ⟨s, hs⟩ := hd k
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := S) g).exists_left_inv
    refine ⟨u * s, ?_⟩
    rw [map_mul, hs, map_mul, ← mul_assoc, ← mul_assoc, ← hρ' g, ← map_mul, hu, map_one, one_mul]
  by_contra hcon
  push Not at hcon
  have hEQ : E ≤ Q := fun d hd ↦ by
    by_contra hdQ
    obtain ⟨k, hk⟩ := hcon d hdQ
    exact hk ((hE d).1 hd k)
  have := hfin E hE0
  -- multiplication by `g` on the finite ring `R ⧸ E` is injective, hence surjective
  have hinj : Function.Injective (fun y : R ⧸ E ↦ Ideal.Quotient.mk E g * y) := by
    intro y y' hyy'
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective y'
    have h1 : Ideal.Quotient.mk E (g * (a - a')) = 0 := by
      rw [mul_sub, map_sub, map_mul, map_mul]
      exact sub_eq_zero.2 hyy'
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    exact Ideal.Quotient.eq.2 (hsat _ h1)
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) 1
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h1 : g * h - 1 ∈ E := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
    exact sub_eq_zero.2 hy
  have h2 : (1 : R) ∈ Q := by
    have h3 := Q.sub_mem (Q.mul_mem_right h hg) (hEQ h1)
    rwa [sub_sub_cancel] at h3
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h2)

end New

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A]

/-- **A chart at a prime, on a localisation away from a multiple of a given element.** For a
prime `x` of `𝓞 K` and `q ∉ x` there are a multiple `g ∉ x` of `q`, an algebra map
`ρ : 𝓞 K[1/g] → K` and a chart `w` of `A` at the origin of the generic fibre with the zero section
over `𝓞 K[1/g]` in its domain. -/
lemma exists_chart_at_prime_mul {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (x : PrimeSpectrum (𝓞 K)) {q : 𝓞 K} (hq : q ∉ x.asIdeal) :
    ∃ (g : 𝓞 K) (ρ : Localization.Away g →+* K) (W : A.left.Opens) (w : Fin n → Γ(A.left, W))
      (m' : O → Matrix (Fin n) (Fin n) (of K)), g ∉ x.asIdeal ∧ q ∣ g ∧
      ρ.comp (algebraMap (𝓞 K) (Localization.Away g)) = algebraMap (𝓞 K) K ∧
      IsLieChart A (genericBase K) W w m' ∧
      LandsIn (0 : Over.mk (algDualBase K (Localization.Away g)) ⟶ A).left W := by
  obtain ⟨g₁, ρ₁, W, w, m', hg₁, hρ₁, hw, h0⟩ := exists_chart_at_prime (O := O) hsm x
  have hg : g₁ * q ∉ x.asIdeal := fun h ↦ (x.isPrime.mem_or_mem h).elim hg₁ hq
  have hgK : IsUnit (algebraMap (𝓞 K) K (g₁ * q)) := by
    refine IsUnit.mk0 _ fun h0' ↦ hg ?_
    have : g₁ * q = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by rw [h0', map_zero])
    rw [this]
    exact zero_mem _
  -- the map `𝓞 K[1/g₁] → 𝓞 K[1/(g₁ q)]`
  have hu : IsUnit (algebraMap (𝓞 K) (Localization.Away (g₁ * q)) g₁) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g₁ * q)) (g₁ * q)
    rw [map_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  let α : Localization.Away g₁ →+* Localization.Away (g₁ * q) := IsLocalization.Away.lift g₁ hu
  have hα : α.comp (algebraMap (𝓞 K) (Localization.Away g₁)) =
      algebraMap (𝓞 K) (Localization.Away (g₁ * q)) := IsLocalization.Away.lift_comp g₁ hu
  have hα_t : Spec.map (ofHom (dualMap α)) ≫ algDualBase K (Localization.Away g₁) =
      algDualBase K (Localization.Away (g₁ * q)) := by
    rw [algDualBase, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hα]
  exact ⟨g₁ * q, IsLocalization.Away.lift (g₁ * q) hgK, W, w, m', hg, Dvd.intro_left _ rfl,
    IsLocalization.Away.lift_comp (g₁ * q) hgK, hw, zero_landsIn_of_dualMap α hα_t h0⟩

variable {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)}

/-- **The coordinates of a chart at the zero section at `Q` are a basis of the Lie lattice at
`Q`.** For `A` smooth of relative dimension `n` over `Spec 𝓞 K`, a chart `z` at the origin of
the generic fibre and a maximal ideal `Q`: there are `g ∉ Q` and a chart `w` at the origin, with
the zero section over `S = 𝓞 K[1/g]` in its domain, such that the change of chart from `z` to
`w` sends the Lie lattice into `S^n`, and every `c` that it sends into `S^n` has a multiple
`d • c`, `d ∉ Q`, in the Lie lattice. -/
theorem exists_local_basis_lieLattice {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (hz : IsLieChart A (genericBase K) V z m) (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] :
    ∃ (g : 𝓞 K) (ρ : Localization.Away g →+* K) (W : A.left.Opens) (w : Fin n → Γ(A.left, W))
      (m' : O → Matrix (Fin n) (Fin n) (of K)) (_ : IsLieChart A (genericBase K) W w m'),
      g ∉ Q ∧ ρ.comp (algebraMap (𝓞 K) (Localization.Away g)) = algebraMap (𝓞 K) K ∧
      LandsIn (0 : Over.mk (algDualBase K (Localization.Away g)) ⟶ A).left W ∧
      (∀ c ∈ lieLattice A z, ∀ k, chartChange w hz (genDualBase_eq K) c k ∈ Set.range ρ) ∧
      ∀ c : ι → K, (∀ k, chartChange w hz (genDualBase_eq K) c k ∈ Set.range ρ) →
        ∃ d : 𝓞 K, d ∉ Q ∧ d • c ∈ lieLattice A z := by
  classical
  have hQp : Q.IsPrime := hQ.isPrime
  let Qx : PrimeSpectrum (𝓞 K) := ⟨Q, hQp⟩
  -- for every prime `x ≠ Q` an element of `Q` outside `x`
  have hq (x : PrimeSpectrum (𝓞 K)) : ∃ q : 𝓞 K, q ∉ x.asIdeal ∧ (x ≠ Qx → q ∈ Q) := by
    by_cases hx : x = Qx
    · exact ⟨1, fun h ↦ x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), fun h ↦ (h hx).elim⟩
    · have hle : ¬ Q ≤ x.asIdeal := fun hle ↦
        hx (PrimeSpectrum.ext (hQ.eq_of_le x.isPrime.ne_top hle).symm)
      obtain ⟨q, hqQ, hqx⟩ := IsConcreteLE.not_le_iff_exists.1 hle
      exact ⟨q, hqx, fun _ ↦ hqQ⟩
  choose q hqx hqQ using hq
  choose g ρ W w m' hg hdvd hρ hw h0 using
    fun x ↦ exists_chart_at_prime_mul (O := O) hsm x (hqx x)
  have hgQ (x : PrimeSpectrum (𝓞 K)) (hx : x ≠ Qx) : g x ∈ Q := by
    obtain ⟨c, hc⟩ := hdvd x
    rw [hc]
    exact Q.mul_mem_right c (hqQ x hx)
  -- the `g x` generate the unit ideal; a finite subfamily does
  have h_span : Ideal.span (Set.range g) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact hg ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨T, hT, h1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).1 h_span)
  choose x hx using fun r : T ↦ hT r.2
  have hc : IsChartCover A (fun r : T ↦ g (x r)) (fun r ↦ Localization.Away (g (x r)))
      (fun r ↦ ρ (x r)) (fun r ↦ W (x r)) (fun r ↦ w (x r)) (fun r ↦ m' (x r)) := by
    refine ⟨?_, fun r ↦ hρ (x r), fun r ↦ hw (x r), fun r ↦ h0 (x r)⟩
    rw [Ideal.eq_top_iff_one]
    refine Ideal.span_mono ?_ h1
    intro r hr
    exact ⟨⟨r, hr⟩, hx ⟨r, hr⟩⟩
  -- the member of `Q` is in the subfamily
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : T, x r₀ = Qx := by
    by_contra hcon
    push Not at hcon
    have hTQ : (T : Set (𝓞 K)) ⊆ Q := fun r hr ↦ by
      have h2 := hgQ (x ⟨r, hr⟩) (hcon ⟨r, hr⟩)
      rwa [hx ⟨r, hr⟩] at h2
    exact hQp.ne_top ((Ideal.eq_top_iff_one Q).2 (Ideal.span_le.2 hTQ h1))
  refine ⟨g Qx, ρ Qx, W Qx, w Qx, m' Qx, hw Qx, hg Qx, hρ Qx, h0 Qx, fun c hc' k ↦ ?_,
    fun c hc' ↦ ?_⟩
  · have h2 := (mem_lieLattice_iff_of_isChartCover hc hz).1 hc' r₀ k
    rwa [hr₀] at h2
  · -- at every member of the cover, a multiple by an element outside `Q` passes the test
    have hd (r : T) : ∃ d : 𝓞 K, d ∉ Q ∧ ∀ k,
        algebraMap (𝓞 K) K d * chartChange (w (x r)) hz (genDualBase_eq K) c k ∈
          Set.range (ρ (x r)) := by
      by_cases hr : x r = Qx
      · refine ⟨1, fun h ↦ hQp.ne_top ((Ideal.eq_top_iff_one Q).2 h), fun k ↦ ?_⟩
        rw [map_one, one_mul, hr]
        exact hc' k
      · exact exists_notMem_mul_mem_range
          (fun I hI ↦ Ideal.finiteQuotientOfFreeOfNeBot I hI) Q (hgQ (x r) hr) (ρ (x r))
          (hρ (x r)) (fun k ↦ chartChange (w (x r)) hz (genDualBase_eq K) c k)
    choose d hdQ hd using hd
    refine ⟨∏ r : T, d r, fun h ↦ ?_, ?_⟩
    · obtain ⟨r, -, hr⟩ := (hQp.prod_mem_iff).1 h
      exact hdQ r hr
    · rw [mem_lieLattice_iff_of_isChartCover hc hz]
      intro r k
      have h_smul : ((∏ r : T, d r) • c : ι → K) =
          algebraMap (𝓞 K) K (∏ r : T, d r) • c := by
        funext i
        rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
      rw [h_smul, chartChange_smul (w (x r)) hz (hw (x r)) (genDualBase_eq K), Pi.smul_apply,
        smul_eq_mul, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ r), map_mul,
        mul_comm (algebraMap (𝓞 K) K (d r)), mul_assoc]
      obtain ⟨s, hs⟩ := hd r k
      refine ⟨algebraMap (𝓞 K) (Localization.Away (g (x r))) (∏ r' ∈ Finset.univ.erase r, d r') * s,
        ?_⟩
      rw [map_mul, hs]
      exact congrArg (· * _) (RingHom.congr_fun (hρ (x r)) _)

end New.Arakelov
