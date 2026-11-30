import New.Derivatives.Vacuum.IntrinsicWeilObstructions
import New.Derivatives.Vacuum.MarkedThetaSeparation

/-!
# A unitary change of frame detected by the marked order-zero values

The universal target-Weil-datum clause keeps every normalized adelic
label fixed. Its three admissibility tests are invariant under twisting
the frame by a unitary idele, whereas its order-zero conclusion detects
this twist on all the labelled vectors.
-/

noncomputable section

namespace ERH.IntrinsicWeil

open New New.Space New.stdLattice NumberField

variable {E : Type} [Field E] [CMType E]

/-- The Weil datum with `α` replaced by `u α`, `u ū = 1`. -/
@[implicit_reducible] private def twist (W : WeilData E) (u : (𝔸f E)ˣ) (hu : u.1 * star u.1 = 1) : WeilData E :=
  { W with
    α := u * W.α
    self_dual := fun w ↦ by
      have h := W.self_dual w
      have e : algebraMap E (𝔸f E) W.j * (u * W.α).1 * star (u * W.α).1 =
          algebraMap E (𝔸f E) W.j * W.α.1 * star W.α.1 := by
        simp only [Units.val_mul, star_mul]
        linear_combination (algebraMap E (𝔸f E) W.j * W.α.1 * star W.α.1) * hu
      rw [e]; exact h }

private theorem twist_selfDualAddChar (W : WeilData E) (u : (𝔸f E)ˣ) (hu : u.1 * star u.1 = 1) (z : 𝔸f E) :
    @stdLattice.selfDualAddChar E _ _ (twist W u hu) z = @stdLattice.selfDualAddChar E _ _ W z := by
  have e : algebraMap E (𝔸f E) W.j * (u * W.α).1 * star (u * W.α).1 =
      algebraMap E (𝔸f E) W.j * W.α.1 * star W.α.1 := by
    simp only [Units.val_mul, star_mul]
    linear_combination (algebraMap E (𝔸f E) W.j * W.α.1 * star W.α.1) * hu
  rw [@stdLattice.selfDualAddChar_apply E _ _ (twist W u hu), @stdLattice.selfDualAddChar_apply E _ _ W]
  exact congrArg (fun a : 𝔸f E ↦ ((ψf E (a * z) : Circle) : ℂ)) e

private theorem twist_semichar (W : WeilData E) (u : (𝔸f E)ˣ) (hu : u.1 * star u.1 = 1)
    {n : Type} [Fintype n] (x : n → 𝔸f E) :
    @stdLattice.semichar E n _ _ (twist W u hu) _ x = @stdLattice.semichar E n _ _ W _ x :=
  twist_selfDualAddChar W u hu _


private def twistChange (W : WeilData E) (u : unitary (𝔸f E)) :
    WeilDataChange W (twist W (Unitary.toUnits u) (Unitary.mul_star_self_of_mem u.prop)) 1 where
  j_eq := by change W.j * (1 : E) * star (1 : E) = W.j; simp
  u := u
  alpha_eq := by
    change W.α.val * u.val = algebraMap E (𝔸f E) (1 : E) * (u.val * W.α.val)
    rw [map_one, one_mul, mul_comm]
  selfDualAddChar_eq z := (twist_selfDualAddChar ..).symm
  semichar_eq z _ := (twist_semichar ..).symm

/-- The constant coefficients of a rank-one conjugate vacuum record the
values on the entire finite Heisenberg orbit, independently of its scales. -/
private theorem readings_of_rankOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ} {hmk : ∀ w, InfinitePlace.mk (Φ' w) = w}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk⟩)}
    [W : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk⟩)]
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk⟩) → ℂ}
    (h : IsRankOneVacuumJetConj P s s₀ σ Φ' hmk e t) :
    let V := stdSpace (P.E s) Unit
    let V' := stdSpace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk⟩) Unit
    ∃ f : 𝒮 V', ∀ x : Unit → 𝔸f (P.E s),
      σ (V.θ (V.ϱ (finVec (E := P.E s) x) V.vacElem)) =
        V'.θ (V'.ϱ (finVec (E := WithPlaceEmbedding (P.E s) ⟨Φ', hmk⟩) x) f) := by
  obtain ⟨f, hf, hj⟩ := h
  refine ⟨f, fun x ↦ ?_⟩
  have he := congrArg MvPowerSeries.constantCoeff (hj x)
  let x' : Unit → 𝔸f (WithPlaceEmbedding (P.E s) ⟨Φ', hmk⟩) := x
  have hpf := Space.projReal_eq_self_of_mem_finitePart (Space.rho_finVec_mem_finitePart x' hf)
  simpa [Space.constantCoeff_jetSeriesPi, hpf, x', Space.rho_finVec_mem_finitePart, hf,
    Space.vacElem_mem_finitePart] using he

private theorem unitary_eq_one_of_two_frame_readings (W₁ W₂ : WeilData E) (D : WeilDataChange W₁ W₂ 1)
    {S : Set (FinPlace E)} (hS : S.Nonempty) (hfix : D.u.val * idem S = idem S)
    (values : (Unit → 𝔸f E) → ℂ) (hne : ∃ x, values x ≠ 0)
    (h₁ : ∃ f : @𝒮 E _ _ W₁ Unit _ _ 1 (stdSpace E Unit), ∀ x, values x =
      @Space.θ E _ _ W₁ Unit _ _ 1 _ (@Space.ϱ E _ _ W₁ Unit _ _ 1 _ (@finVec E _ _ W₁ Unit x) f))
    (h₂ : ∃ g : @𝒮 E _ _ W₂ Unit _ _ 1 (stdSpace E Unit), ∀ x, values x =
      @Space.θ E _ _ W₂ Unit _ _ 1 _ (@Space.ϱ E _ _ W₂ Unit _ _ 1 _ (@finVec E _ _ W₂ Unit x) g)) :
    D.u.val = 1 := by
  let : WeilData E := W₁
  let V := stdSpace E Unit
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  have hne' : f ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hne
    exact hx (by simpa using hf x)
  obtain ⟨c, _, hc⟩ := D.exists_theta_eq V V rfl rfl
  apply PhysicalTransport.unitary_eq_one_of_theta_finVec V hne'
    (Unitary.star_mul_self_of_mem D.u.prop) hS hfix (g := c • D.modelMap V V g)
  intro x
  rw [← hf, hg, hc, D.map_finVec, map_smul, map_smul, smul_eq_mul]

/-- The three admissibility tests permit two incompatible unitary frames.
The obstruction already appears at the constant term of the translates. -/
theorem not_singleSigmaCMThetaConjugation
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) :
    ¬SingleSigmaCMThetaConjugation P s s₀ F μ := by
  intro hall
  let σ := RingEquiv.refl ℂ
  obtain ⟨π₀, b₀, hnorm₀, him₀⟩ :=
    ERH.PhysicalTransport.exists_actualClass_base_reciprocity_of_cyclotomic P σ
      (cyclotomicUnit σ) (map_ψf_eq_cyclotomicUnit σ P.F)
  let Φ' := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ
  let hmk := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.mk_Φ
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk⟩
  let e := placeEquivOfRingEquiv (P.E s) σ
  obtain ⟨_, _, W, _, _, _, _, _, _, _, hsd, hsemi, hrate⟩ :=
    exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField P s σ Φ' hmk e
      (CMType.conjBy_Phi σ) hnorm₀ him₀
  obtain ⟨u, S, hS, hfix, hu⟩ := PhysicalTransport.exists_unitary_fix_places_ne_one E'
  let W' := twist W (Unitary.toUnits u) (Unitary.mul_star_self_of_mem u.prop)
  obtain ⟨_, _, _, hJ⟩ := hall σ W hsd hsemi hrate
  obtain ⟨_, _, _, hJ'⟩ := hall σ W'
    (fun z ↦ (hsd z).trans (twist_selfDualAddChar ..).symm)
    (fun x hx ↦ (hsemi x hx).trans (twist_semichar ..).symm) hrate
  let V := stdSpace (P.E s) Unit
  let values (x : Unit → 𝔸f E') := σ (V.θ (V.ϱ (finVec (E := P.E s) x) V.vacElem))
  have hne : ∃ x, values x ≠ 0 := by
    by_contra! h
    have zero : V.vacElem = 0 := by
      apply PhysicalTransport.eq_of_theta_finVec_on_places V (S := Set.univ) Set.univ_nonempty
      intro x
      have hz := σ.injective ((h (idem (E := P.E s) Set.univ • x)).trans (map_zero σ).symm)
      simpa using hz
    exact one_ne_zero (by simpa only [zero, map_zero] using V.dataInner_vacElem_vacElem.symm)
  apply hu
  exact unitary_eq_one_of_two_frame_readings W W' (twistChange W u) hS hfix values hne
    (@readings_of_rankOne _ _ _ _ _ _ _ _ _ _ _ W _ hJ)
    (@readings_of_rankOne _ _ _ _ _ _ _ _ _ _ _ W' _ hJ')

end ERH.IntrinsicWeil
