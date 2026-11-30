import New.Derivatives.Vacuum.MarkedFrameComparisons

/-! # The translated-frame supplier for native marked jets

The cube, Rosati and norm-one comparisons live on different powers of the
smooth formal group. Their differential rings can be restricted and dilated
before adjoining the independent smooth factor of the translated section.
-/

noncomputable section
namespace New.MarkedFrame

open MvPowerSeries NumberField

variable {p : ℕ} [Fact p.Prime] {X Y : Type}

private theorem rescale_const (a : X → ℂ_[p]) (c : ℂ_[p]) : rescale a (C c) = C c := by
  rw [rescale_eq_subst, subst_C]

/-- Restriction along a coordinate face sends a smooth differential ring to a
differential ring, allowing dependent tangent vectors at the closed point. -/
def SmoothChart.restrict (A : SmoothChart p Y) (e : X ↪ Y) : SmoothChart p X where
  ring := A.ring.map (killCompl e).toRingHom
  const_mem c hc := ⟨C c, A.const_mem c hc, killCompl_C c⟩
  eval_integral := by
    rintro _ ⟨G,hG,rfl⟩
    change ‖coeff 0 (killCompl e G)‖ ≤ 1
    simpa only [coeff_killCompl, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply] using A.eval_integral G hG
  deriv_mem := by
    rintro _ ⟨G,hG,rfl⟩ i
    refine ⟨pderiv (e i) G, A.deriv_mem _ hG _, ?_⟩
    ext d
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_killCompl, coeff_pderiv,
      Finsupp.embDomain_apply_self, Finsupp.embDomain_add, Finsupp.embDomain_single]

/-- The image of a smooth ring under integral diagonal dilation remains differential. -/
def SmoothChart.rescaled [Fintype X] (A : SmoothChart p X) (a : X → ℂ_[p])
    (ha : ∀ i, ‖a i‖ ≤ 1) : SmoothChart p X where
  ring := A.ring.map (rescale a)
  const_mem c hc := ⟨C c, A.const_mem c hc, rescale_const a c⟩
  eval_integral := by
    rintro _ ⟨G,hG,rfl⟩
    simpa only [origin_rescale] using A.eval_integral G hG
  deriv_mem := by
    rintro _ ⟨G,hG,rfl⟩ i
    refine ⟨C (a i) * pderiv i G, A.ring.mul_mem (A.const_mem _ (ha i)) (A.deriv_mem _ hG i), ?_⟩
    rw [pderiv_rescale, map_mul, rescale_const, smul_eq_C_mul]

/-- Independent translated factors and restricted comparison germs may be
combined because the ring they generate is stable under every marked derivative. -/
def SmoothChart.sup (A B : SmoothChart p X) : SmoothChart p X where
  ring := A.ring ⊔ B.ring
  const_mem _ hc := (show A.ring ≤ A.ring ⊔ B.ring from le_sup_left) (A.const_mem _ hc)
  eval_integral := by
    have h : A.ring ⊔ B.ring ≤ (valRingCp p).comap constantCoeff :=
      sup_le (fun _ h ↦ A.eval_integral _ h) (fun _ h ↦ B.eval_integral _ h)
    exact fun _ hG ↦ h hG
  deriv_mem := by
    let S := A.ring ⊔ B.ring
    intro G hG i
    let T : Subring (MvPowerSeries X ℂ_[p]) :=
      { carrier := {g | g ∈ S ∧ pderiv i g ∈ S}
        zero_mem' := ⟨S.zero_mem, by simp⟩
        one_mem' := ⟨S.one_mem, by simp⟩
        add_mem' := fun ha hb ↦ ⟨S.add_mem ha.1 hb.1, by simpa using S.add_mem ha.2 hb.2⟩
        neg_mem' := fun ha ↦ ⟨S.neg_mem ha.1, by simpa using S.neg_mem ha.2⟩
        mul_mem' := fun ha hb ↦ ⟨S.mul_mem ha.1 hb.1, by
          rw [Derivation.leibniz]
          exact S.add_mem (S.mul_mem ha.1 hb.2) (S.mul_mem hb.1 ha.2)⟩ }
    have hA : A.ring ≤ S := le_sup_left
    have hB : B.ring ≤ S := le_sup_right
    have hAT : A.ring ≤ T := fun g hg ↦ ⟨hA hg, hA (A.deriv_mem g hg i)⟩
    have hBT : B.ring ≤ T := fun g hg ↦ ⟨hB hg, hB (B.deriv_mem g hg i)⟩
    exact (show G ∈ T from sup_le hAT hBT hG).2

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s : ℕ} [PadicPlace p] [Fintype X]

/-- Cubical, Rosati and rotation comparisons on the unscaled native frame.
The two sides of the Rosati unit are pulled back by the indicated characters of
the primitive field. Cross-block vanishing is needed only for coincident characters. -/
structure Comparisons (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (χ : X → P.E s →+* ℂ) (f : (MvPowerSeries X ℂ_[p])ˣ) where
  normalized : constantCoeff (f : MvPowerSeries X ℂ_[p]) = 1
  singleChart : SmoothChart p X
  pairChart : SmoothChart p (Fin 2 × X)
  cubeChart : SmoothChart p (Fin 3 × X)
  cubeUnit : (MvPowerSeries (Fin 3 × X) ℂ_[p])ˣ
  cube_eq : WildThetaDisc.CubeEquation (WildThetaDisc.cubeValue (f : MvPowerSeries X ℂ_[p])) ↑cubeUnit
  cube_integral : cubeChart.unitMem cubeUnit
  rotation : ∃ r : 𝓞 (P.E s), IsUnit (r - 1) ∧
    singleChart.unitMem (dilate (fun i ↦ ιₚ (χ i (r : P.E s))) f / f)
  adjoint : ∀ b : 𝓞 P.F,
    pairChart.unitMem (poincare f (fun i ↦ ιₚ (χ i (algebraMap P.F (P.E s) (b : P.F)))) 1 /
      poincare f 1 (fun j ↦ ιₚ (star (χ j (algebraMap P.F (P.E s) (b : P.F))))))
  separated : ∀ i j, constantCoeff (hessian f i j) ≠ 0 →
    (χ i).comp (algebraMap P.F (P.E s)) ≠
      (starRingEnd ℂ).comp ((χ j).comp (algebraMap P.F (P.E s)))

/-- The centered Hessian and its constant part are used independently, so the
centered part can also be constructed from the trace-one CM endomorphisms. -/
def factorization_of_centered (P : Parameters k) (f : (MvPowerSeries X ℂ_[p])ˣ)
    (h0 : ‖constantCoeff (f : MvPowerSeries X ℂ_[p])‖ ≤ 1)
    (hlin : ∀ i, ‖constantCoeff (gradient f i)‖ ≤ 1) (B : SmoothChart p X)
    (hcent : ∀ i j, hessian f i j - C (constantCoeff (hessian f i j)) ∈ B.ring)
    (hadj : ∀ i j, constantCoeff (hessian f i j) ≠ 0 → ∃ σ ρ : P.F →+* ℂ, σ ≠ ρ ∧
      ∀ b : 𝓞 P.F, ‖constantCoeff (hessian f i j) * ιₚ (σ (b : P.F) - ρ (b : P.F))‖ ≤ 1)
    (u : X → ℂ_[p]) (hu : ∀ i, ‖u i‖ ≤ 1)
    (A : SmoothChart p X) (V : MvPowerSeries X ℂ_[p]) (hV : V ∈ A.ring) :
    IntegralFrameFactorization (rescale (fun i ↦ (P.markedDiscrClearer : ℂ_[p]) * u i)
      (f : MvPowerSeries X ℂ_[p]) * V) := by
  let a (i : X) := (P.markedDiscrClearer : ℂ_[p]) * u i
  have ha (i : X) : ‖a i‖ ≤ 1 := by
    dsimp only [a]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (hu i)
  let T := (B.rescaled a ha).sup A
  have hl : (B.rescaled a ha).ring ≤ T.ring := le_sup_left
  have hr : A.ring ≤ T.ring := le_sup_right
  refine IntegralFrameFactorization.ofCenteredHessian P T.ring T.const_mem T.eval_integral T.deriv_mem
    (rescale a (f : MvPowerSeries X ℂ_[p])) V (gradient (dilate a f)) (hr hV)
    (by simpa only [origin_rescale] using h0)
    ?_ (pderiv_eq_mul_gradient (dilate a f)) u hu (fun i j ↦ constantCoeff (hessian f i j)) ?_ ?_
  · intro i
    rw [gradient_dilate, smul_eq_C_mul, map_mul, constantCoeff_C, origin_rescale, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hlin i)
  · intro i j
    have hres : rescale a (hessian f i j - C (constantCoeff (hessian f i j))) ∈ T.ring :=
      hl ⟨_, hcent i j, rfl⟩
    have hcoeff : ‖a i * a j‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (ha j)
    have h := T.ring.mul_mem (T.const_mem _ hcoeff) hres
    change hessian (dilate a f) i j - _ ∈ T.ring
    rw [hessian_dilate, smul_eq_C_mul]
    rw [map_sub, rescale_const, mul_sub, ← map_mul] at h
    convert h using 2
    congr 1
    dsimp only [a]
    ring
  · exact hadj

/-- The comparison units and a smooth translated factor supply the earlier
frame factorization, after scaling the axes by D times their individual integral
weights. No derivative estimate or compatibility of the smooth rings is assumed. -/
def Comparisons.factorization {χ : X → P.E s →+* ℂ} {f : (MvPowerSeries X ℂ_[p])ˣ}
    (G : Comparisons P s p χ f) (u : X → ℂ_[p]) (hu : ∀ i, ‖u i‖ ≤ 1)
    (A : SmoothChart p X) (V : MvPowerSeries X ℂ_[p]) (hV : V ∈ A.ring) :
    IntegralFrameFactorization (rescale (fun i ↦ (P.markedDiscrClearer : ℂ_[p]) * u i)
      (f : MvPowerSeries X ℂ_[p]) * V) := by
  let B := G.cubeChart.restrict (Function.Embedding.sectR (0 : Fin 3) X)
  refine factorization_of_centered P f (by rw [G.normalized, norm_one]) ?_ B ?_ ?_ u hu A V hV
  · obtain ⟨r, hunit, hrot⟩ := G.rotation
    exact G.singleChart.norm_gradient_le_one_of_rotation f (fun i ↦ ιₚ.comp (χ i)) r hunit hrot
  · exact B.centeredHessian_mem G.cubeChart (fun g hg ↦ ⟨g,hg,rfl⟩) f G.cubeUnit
      G.cube_eq G.cube_integral
  · intro i j hij
    refine ⟨_, _, G.separated i j hij, fun b ↦ ?_⟩
    rw [map_sub]
    exact G.pairChart.norm_adjoint_mul_hessian_le_one f _ _ (G.adjoint b) i j

end New.MarkedFrame

namespace New.Parameters

open MvPowerSeries NumberField MarkedFrame

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [Fact p.Prime] [PadicPlace p] {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} (V : Space (P.E s) n ε)

/-- Equation (2) on the actual finite translates, before inserting the discriminant
clearer. The smooth factor may depend on the translate and may vanish at zero. -/
def HasSmoothMarkedTranslates (t : P.Φ s → ℂ) (δ : 𝓞 (P.E s))
    (f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ) (A : SmoothChart p (P.Φ s × n)) : Prop :=
  ∀ x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal),
    ∃ H ∈ A.ring, (V.jetSeriesPi (fun τ ↦ Φ τ (star (δ : P.E s)) * t τ)
      (V.finHeisenbergOp x (intVacuum V))).map ιₚ =
        rescale (fun z : P.Φ s × n ↦ ιₚ (Φ z.1 (star (δ : P.E s)))) (f : _) * H

/-- The translated-section comparison is required only on rational signed
translates whose denominators are cleared by mδ for some m prime to p. Passing
back to the given adelic vector changes the smooth factor by a local unit. -/
theorem hasSmoothMarkedTranslates_of_rational {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)}
    {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ} (A : SmoothChart p (P.Φ s × n))
    (hsections : ∀ (γ : n → P.E s) (m : ℕ), p.Coprime m →
      (∀ c : n, finiteImage id (m * ((δ : P.E s) * γ c)) ∈ Ô (P.E s)) →
      ∃ H ∈ A.ring, (V.jetSeriesPi (fun τ ↦ Φ τ (star (δ : P.E s)) * t τ)
        (V.finHeisenbergOp (finiteImage γ) (intVacuum V))).map ιₚ =
        rescale (fun z : P.Φ s × n ↦ ιₚ (Φ z.1 (star (δ : P.E s)))) (f : _) * H) :
    HasSmoothMarkedTranslates V t δ f A := by
  intro x hx
  have hfinite : intVacuum V ∈ V.finitePart := V.finitePart.smul_mem _ V.vacElem_mem_finitePart
  obtain ⟨γ,m,hγ,hm,hclear⟩ := exists_rho_finiteImage_eq_and_coprime_mul_mem hfinite hx
  obtain ⟨H,hH,hsec⟩ := hsections γ m hm hclear
  let c := stdLattice.semichar x / stdLattice.semichar (finiteImage γ)
  have hθ : V.finHeisenbergOp x (intVacuum V) =
      c • V.finHeisenbergOp (finiteImage γ) (intVacuum V) := by
    simp only [Space.finHeisenbergOp, _root_.smul_apply, smul_smul, hγ]
    dsimp only [c]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mp ((stdLattice.isOfFinOrder_semichar _).norm_eq_one.trans_ne one_ne_zero))]
  have hc : ‖ιₚ c‖ = 1 := by
    have hnorm (v : n → 𝔸f (P.E s)) : ‖ιₚ (stdLattice.semichar v)‖ = 1 :=
      ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (stdLattice.isOfFinOrder_semichar v)).norm_eq_one
    simp only [c, map_div₀, norm_div, hnorm, div_one]
  refine ⟨C (ιₚ c) * H, A.ring.mul_mem (A.const_mem _ hc.le) hH, ?_⟩
  rw [hθ, map_smul, smul_eq_C_mul, map_mul, map_C, hsec, mul_left_comm]

/-- Absorb the smooth section of the signed CM translate after the discriminant dilation. -/
theorem nonempty_integralFrameFactorization_of_smooth_section {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)}
    {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ}
    (hframe : ∀ (u : P.Φ s × n → ℂ_[p]), (∀ i, ‖u i‖ ≤ 1) →
      ∀ (B : SmoothChart p _) (H : MvPowerSeries _ ℂ_[p]), H ∈ B.ring →
      IntegralFrameFactorization (rescale (fun i ↦ (P.markedDiscrClearer : ℂ_[p]) * u i) (f : _) * H))
    (A : SmoothChart p (P.Φ s × n))
    (hsections : HasSmoothMarkedTranslates V t δ f A)
    (x : n → 𝔸f (P.E s)) (hx : x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal)) :
    Nonempty (IntegralFrameFactorization
      ((V.jetSeriesPi (markedDerivativeScale t δ P.markedDiscrClearer)
        (V.finHeisenbergOp x (intVacuum V))).map ιₚ)) := by
  obtain ⟨H,hH,heq⟩ := hsections x hx
  let d : P.Φ s × n → ℂ_[p] := fun _ ↦ P.markedDiscrClearer
  let u (z : P.Φ s × n) : ℂ_[p] := ιₚ (Φ z.1 (star (δ : P.E s)))
  have hd (z) : ‖d z‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have hu (z) : ‖u z‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp (Φ z.1)) (star δ)
  have hs (τ : P.Φ s) : markedDerivativeScale t δ P.markedDiscrClearer τ =
      (P.markedDiscrClearer : ℂ) * (Φ τ (star (δ : P.E s)) * t τ) := mul_assoc _ _ _
  rw [funext hs, V.jetSeriesPi_mul_eq_rescale (fun _ ↦ (P.markedDiscrClearer : ℂ)), map_rescale]
  change Nonempty (IntegralFrameFactorization
    (rescale (fun _ ↦ ιₚ (P.markedDiscrClearer : ℂ)) _))
  simp only [map_natCast]
  change Nonempty (IntegralFrameFactorization (rescale d _))
  rw [heq, map_mul, rescale_rescale]
  have hscale : u * d = (fun z ↦ (P.markedDiscrClearer : ℂ_[p]) * u z) := by
    funext z
    exact mul_comm _ _
  change Nonempty (IntegralFrameFactorization (rescale (u * d) (f : _) * rescale d H))
  rw [hscale]
  exact ⟨hframe u hu (A.rescaled d hd) _ ⟨H,hH,rfl⟩⟩

/-- The actual finite signed section, after the marked discriminant dilation,
has a frame factorization in a differential ring with integral evaluations. -/
theorem nonempty_integralFrameFactorization_of_comparisons {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)}
    {χ : P.Φ s × n → P.E s →+* ℂ} {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ}
    (G : Comparisons P s p χ f) (A : SmoothChart p (P.Φ s × n))
    (hsections : HasSmoothMarkedTranslates V t δ f A)
    (x : n → 𝔸f (P.E s)) (hx : x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal)) :
    Nonempty (IntegralFrameFactorization
      ((V.jetSeriesPi (markedDerivativeScale t δ P.markedDiscrClearer)
        (V.finHeisenbergOp x (intVacuum V))).map ιₚ)) := by
  exact nonempty_integralFrameFactorization_of_smooth_section V G.factorization A hsections x hx

/-- The three unscaled comparison units on a single marked frame and the smooth
representatives of its actual translates prove the first divisibility field.
The derivative integer is the native marked clearer, independent of the level. -/
theorem integralMarkedTranslateDerivatives_of_comparisons {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)}
    {χ : P.Φ s × n → P.E s →+* ℂ} {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ}
    (G : Comparisons P s p χ f) (A : SmoothChart p (P.Φ s × n))
    (hsections : HasSmoothMarkedTranslates V t δ f A) :
    IntegralMarkedTranslateDerivatives (p := p) V t δ P.markedDiscrClearer :=
  integralMarkedTranslateDerivatives_of_frame V
    (nonempty_integralFrameFactorization_of_comparisons V G A hsections)

end New.Parameters
