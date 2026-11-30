import New.Derivatives.Vacuum.ComplexThetaAbelianScheme
import New.Derivatives.Vacuum.ClosedSubgroupUniformisation

/-!
# The quotient of the abelian variety of a theta torus by the torsion of an ideal

A theta torus `x` with frame `g` is the complex torus of an abelian variety `A` with an action of
`𝓞 E` (`New.ThetaTori.ThetaTorus.exists_abelianVariety`); its period lattice is the image of the
lattice `L = Eⁿ ∩ g Ôⁿ`. For a nonzero ideal `I` of `𝓞 E` this file constructs the abelian variety
whose period lattice is the image of `I⁻¹ L = {y | I y ⊆ L}`, on the same complex space: the
quotient of `A` by its `I`-torsion. No quotient is formed: with `I = (c₀, c₁)` the variety is the
closed subgroup of `A × A` spanned by the points `(c₀ z, c₁ z)`
(`New.exists_closedSubgroup_uniformisation`).

This is how a complex torus `ℂ^Φ / Φ(𝔞)` with CM by `𝓞 E` whose lattice is not in the genus of
the frames of the theta engine (the norm of `𝔞` to the real subfield need not have a totally
positive generator) is obtained from the torus of `𝓞 E`.

## Main statements

* `New.ThetaTori.PeriodMap.fieldAction`: the action of `E` on the space of a period map.
* `New.ThetaTori.ThetaTorus.exists_idealQuotient`: the abelian variety with period lattice the
  image of `{y | ∀ c ∈ I, c y ∈ L}`, with its projective embedding, its dimension, the action of
  `𝓞 E` and its uniformisation.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  LineBundle PointFn AddObj Variety ThetaNull Scheme ThetaTori ThetaTorus PeriodMap Over

local notation "ℂS" => Spec (CommRingCat.of ℂ)

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {g : GL D.Index (𝔸f E)}
  {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]

/-- Multiplication by the elements of `E` on the space of a period map. -/
def ThetaTori.PeriodMap.fieldAction (x : PeriodMap D g ℓ V) : E →+* V →L[ℂ] V :=
  x.isPeriodMap.complexMul.comp cmEmbedding

/-- The action of `a ∈ E` carries the period point of `y ∈ Eⁿ` to the period point of `a y`. -/
lemma ThetaTori.PeriodMap.fieldAction_periodPoint (x : PeriodMap D g ℓ V) (a : E)
    (y : D.Index → E) :
    x.fieldAction a (x.realEquiv (toRealVectors y)) =
      x.realEquiv (toRealVectors fun i ↦ a * y i) := by
  simp only [fieldAction, RingHom.comp_apply, IsPeriodMap.complexMul_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, toRealVectors]
  congr 1
  funext i
  exact (cmEmbedding.map_mul a (y i)).symm

/-- The action of `𝓞 E` is the restriction of the action of `E`. -/
lemma ThetaTori.PeriodMap.intAction_eq_fieldAction (x : PeriodMap D g ℓ V) (c : 𝓞 E) :
    x.intAction c = x.fieldAction c := rfl

/-- **The quotient by the torsion of an ideal.** Let `x` be a theta torus with frame `g` on the
complex space `V`, and `I` a nonzero ideal of `𝓞 E`. There is an abelian scheme `K` over `ℂ` with
an action of `𝓞 E`, a projective embedding `M` whose class satisfies the parallelogram law,
relative dimension `dim V`, and a uniformisation
`u` by `V` that commutes with the action of `𝓞 E` and whose lattice is the image, under the period
map of `x`, of the vectors `y` of `Eⁿ` such that `c y` lies in the lattice of the frame `g` for
every `c` in `I`. -/
theorem ThetaTori.ThetaTorus.exists_idealQuotient (x : ThetaTorus D g ℓ V) {I : Ideal (𝓞 E)}
    (hI : I ≠ ⊥) :
    ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 E) K)
      (M : LineBundle K.left (Fin 2 → D.dualTorsion)) (u : Uniformisation K V),
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Module.finrank ℂ V) K.hom ∧
      (∀ (d : 𝓞 E) (z : V), u.expMap (x.intAction d z) = d • u.expMap z) ∧
      ∀ z : V, z ∈ u.lattice ↔ ∃ y : D.Index → E,
        (∀ c ∈ I, frameTorsionClass g (c • y) = 0) ∧ x.realEquiv (toRealVectors y) = z := by
  obtain ⟨A, hA, hO, N, u, hN, hN_par, -, hu_L, hu_theta, hu_smul⟩ := x.exists_abelianVariety
  -- generators `c₀ ≠ 0`, `c₁` of `I`, and `j₀, j₁` with `c₀ j₀ + c₁ j₁ = c₀`, `I * J = (c₀)`
  obtain ⟨c₀, hc₀I, hc₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨c₁, hc⟩ := IsDedekindDomain.exists_eq_span_pair hc₀I hc₀
  obtain ⟨J, hJ⟩ : I ∣ Ideal.span {c₀} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hc₀I)
  have h_mem : ∀ a ∈ I * J, ∃ j₀ ∈ J, ∃ j₁ ∈ J, a = c₀ * j₀ + c₁ * j₁ := by
    intro a ha
    refine Submodule.mul_induction_on ha (fun m hm n hn ↦ ?_) fun a b ha hb ↦ ?_
    · rw [hc] at hm
      obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hm
      exact ⟨p * n, J.mul_mem_left _ hn, q * n, J.mul_mem_left _ hn, by ring⟩
    · obtain ⟨j₀, hj₀, j₁, hj₁, rfl⟩ := ha
      obtain ⟨k₀, hk₀, k₁, hk₁, rfl⟩ := hb
      exact ⟨j₀ + k₀, J.add_mem hj₀ hk₀, j₁ + k₁, J.add_mem hj₁ hk₁, by ring⟩
  obtain ⟨j₀, hj₀, j₁, hj₁, h_one⟩ := h_mem c₀ (hJ ▸ Ideal.mem_span_singleton_self c₀)
  let c : Fin 2 → 𝓞 E := ![c₀, c₁]
  let j : Fin 2 → 𝓞 E := ![j₀, j₁]
  have hcI (i : Fin 2) : c i ∈ I := by
    rw [hc]
    fin_cases i
    · exact Ideal.subset_span (by simp [c])
    · exact Ideal.subset_span (by simp [c])
  have hjJ (k : Fin 2) : j k ∈ J := by fin_cases k <;> simpa [j]
  have h_r (i k : Fin 2) : ∃ r : 𝓞 E, c i * j k = c₀ * r := by
    have h : c i * j k ∈ Ideal.span {c₀} := hJ ▸ Ideal.mul_mem_mul (hcI i) (hjJ k)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨r, by rw [← hr, mul_comm]⟩
  choose r hr using h_r
  have hc₀E : ((c₀ : 𝓞 E) : E) ≠ 0 := by simpa using hc₀
  -- the action of `𝓞 E`, and the action of `j k / c₀` on `V`
  let F : 𝓞 E →+* V →L[ℂ] V := x.intAction
  let β (k : Fin 2) : V →ₗ[ℂ] V := (x.fieldAction ((j k : E) / c₀)).toLinearMap
  have hrβ (i k : Fin 2) (z : V) : F (r i k) z = F (c i) (β k z) := by
    have h_E : ((r i k : 𝓞 E) : E) = (c i : E) * ((j k : E) / c₀) := by
      have h := congrArg (fun a : 𝓞 E ↦ (a : E)) (hr i k)
      simp only [map_mul] at h
      field_simp
      linear_combination -h
    show x.fieldAction (r i k) z = x.fieldAction (c i) (x.fieldAction ((j k : E) / c₀) z)
    rw [h_E, map_mul]
    rfl
  have hrc (i : Fin 2) : r i 0 * c 0 + r i 1 * c 1 = c i := by
    have h0 : c i * j 0 = c 0 * r i 0 := hr i 0
    have h1 : c i * j 1 = c 0 * r i 1 := hr i 1
    have h_one' : c 0 = c 0 * j 0 + c 1 * j 1 := h_one
    refine mul_left_cancel₀ (show c 0 ≠ 0 from hc₀) ?_
    linear_combination (-(c 0)) * h0 - (c 1) * h1 - (c i) * h_one'
  have h_inv : x.fieldAction ((c₀ : E)⁻¹) * x.fieldAction (c₀ : E) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc₀E, map_one]
  have h_left (z : V) : x.fieldAction ((c₀ : E)⁻¹) (F (c 0) z) = z := congr($h_inv z)
  have h_inj : Function.Injective (F (c 0)) := Function.LeftInverse.injective h_left
  obtain ⟨K, hK, hOK, i, M, uK, hi, hM, hM_par, h_dim, huK_e, huK_smul, huK_L, -⟩ :=
    exists_closedSubgroup_uniformisation hN hN_par u.expMap u.surjective F hu_smul c r β hrβ hrc
      (fun k z ↦ x.thetaCoord k z)
      (fun k z ↦ analyticAt_of_eventually_differentiableAt
        (.of_forall (hu_theta.mem_thetaSpace k).1))
      (fun z ↦ hu_theta.hasFieldCoords z) u.lattice (fun z ↦ (u.eq_zero_iff z).symm) h_inj
  refine ⟨K, hK, hOK, M, uK, hM, hM_par, h_dim, huK_smul, fun z ↦ ?_⟩
  rw [huK_L, hu_L]
  have h_act (a : 𝓞 E) (y : D.Index → E) :
      F a (x.realEquiv (toRealVectors y)) = x.realEquiv (toRealVectors (a • y)) :=
    x.fieldAction_periodPoint a y
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨y₀, hy₀, hQ₀⟩ := mem_classLattice.mp h0
    obtain ⟨y₁, hy₁, hQ₁⟩ := mem_classLattice.mp h1
    let y : D.Index → E := fun i ↦ (c₀ : E)⁻¹ * y₀ i
    have hy_z : x.realEquiv (toRealVectors y) = z := by
      rw [← x.fieldAction_periodPoint, hQ₀]
      exact h_left z
    have hc0y : c 0 • y = y₀ := funext fun i ↦ by
      show ((c₀ : 𝓞 E) : E) * ((c₀ : E)⁻¹ * y₀ i) = y₀ i
      rw [← mul_assoc, mul_inv_cancel₀ hc₀E, one_mul]
    have hc1y : c 1 • y = y₁ :=
      toRealVectors_injective (x.realEquiv.injective (by rw [hQ₁, ← hy_z, h_act]))
    refine ⟨y, fun a ha ↦ ?_, hy_z⟩
    rw [hc] at ha
    obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp ha
    have h_split : (p * c₀ + q * c₁) • y = p • (c 0 • y) + q • (c 1 • y) := by
      rw [add_smul, mul_smul, mul_smul]
      rfl
    rw [h_split, hc0y, hc1y, map_add, map_smul, map_smul, (AddSubgroup.mem_bot.mp hy₀),
      (AddSubgroup.mem_bot.mp hy₁), smul_zero, smul_zero, add_zero]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_classLattice.mpr ⟨c 0 • y, AddSubgroup.mem_bot.mpr (hy _ (hcI 0)), (h_act _ _).symm⟩,
      mem_classLattice.mpr ⟨c 1 • y, AddSubgroup.mem_bot.mpr (hy _ (hcI 1)), (h_act _ _).symm⟩⟩

end New
