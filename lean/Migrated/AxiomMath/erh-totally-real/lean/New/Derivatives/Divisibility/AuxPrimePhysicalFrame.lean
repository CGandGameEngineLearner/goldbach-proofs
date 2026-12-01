import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Divisibility.AuxPrimeWeightedContract
import New.Derivatives.Vacuum.RankOneMarkedTranslates

/-! # Translated common frames from the rank-one physical theta sections -/

noncomputable section

open New New.Space New.Parameters New.stdLattice NumberField MvPowerSeries Finset
open scoped Classical

namespace New

/-- Multiplication by integral row scales contracts each Schur matrix entry. -/
lemma norm_schurJet_rescale_pi_le {p : ℕ} [Fact p.Prime] {Φ n n' : Type}
    [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : Φ → ℕ → ℕ} (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)
    {a : Φ → ℂ_[p]} (ha : ∀ τ, ‖a τ‖ ≤ 1) (F : MvPowerSeries (Φ × n' × n) ℂ_[p])
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    ‖schurJet κ (F.rescale (fun x ↦ a x.1)) i' i‖ ≤ ‖schurJet κ F i' i‖ := by
  rw [schurJet_rescale_pi hκ a F, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_)
  exact fun τ _ ↦ (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (ha τ))

end New

namespace ERH

private theorem map_rename_cell {Φ I R S : Type} [Finite Φ] [Finite I] [CommRing R] [CommRing S]
    (φ : R →+* S) (i : I) (F : MvPowerSeries (Φ × Unit) R) :
    (rename (fun z : Φ × Unit ↦ (z.1, i)) F).map φ =
      rename (fun z : Φ × Unit ↦ (z.1, i)) (F.map φ) := by
  rw [rename_eq_subst, map_subst (.X_comp _), rename_eq_subst]
  simp only [Function.comp_def, map_X]

private theorem rescale_rename_cell {Φ I R : Type} [Finite Φ] [Finite I] [CommRing R]
    (a : Φ → R) (i : I) (F : MvPowerSeries (Φ × Unit) R) :
    (rename (fun z : Φ × Unit ↦ (z.1, i)) F).rescale (fun z : Φ × I ↦ a z.1) =
      rename (fun z : Φ × Unit ↦ (z.1, i)) (F.rescale (fun z ↦ a z.1)) := by
  simp only [rescale_eq_subst, rename_eq_subst]
  rw [subst_comp_subst_apply (.X_comp _) (.smul_X _),
    subst_comp_subst_apply (.smul_X _) (.X_comp _)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [subst_X (.smul_X _)]
  simp [smul_eq_C_mul, subst_mul (.X_comp _), subst_C, subst_X (.X_comp _)]

/-- An adelic translate integral over `p` acts on the finite part by exactly the
same normalized Heisenberg operator as a rational point of prime-to-`p` order
modulo the theta lattice. Both the finite phase and the vector are preserved. -/
theorem _root_.New.Parameters.exists_finHeisenbergOp_primeTo_torsion
    {k n : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (P.E s) n ε} {f : 𝒮 V} (hf : f ∈ V.finitePart) {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter (1 : 𝓞 (P.E s)) fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    ∃ (γ : n → P.E s) (m : ℕ), p.Coprime m ∧ m • γ ∈ idealLattice (P.E s) n ∧
      V.finHeisenbergOp x f = V.finHeisenbergOp (finiteImage γ) f := by
  have hphase : IsLocallyConstant (stdLattice.semichar : (n → 𝔸f (P.E s)) → ℂ) :=
    isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)
  obtain ⟨γ, ⟨hnear, htranslate⟩, hphase_eq⟩ := denseRange_finiteImage.exists_mem_open
    (((isOpen_stdLattice.preimage (continuous_sub_right x)).inter
      ((isLocallyConstant_rho_finVec hf).isOpen_fiber _)).inter (hphase.isOpen_fiber _))
    (show ∃ y : n → 𝔸f (P.E s), (y - x ∈ stdLattice (P.E s) n ∧
        V.ϱ (finVec y) f = V.ϱ (finVec x) f) ∧ stdLattice.semichar y = stdLattice.semichar x
      from ⟨x, ⟨by simp, rfl⟩, rfl⟩)
  have hint : finiteImage γ ∈ integralAfter (1 : 𝓞 (P.E s)) fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal :=
    sub_add_cancel (finiteImage γ) x ▸ add_mem (integralAfter.stdLattice_le hnear) hx
  obtain ⟨m, hm, hclear⟩ := Parameters.exists_coprime_mul_mem_of_mem_integralAfter hint
  refine ⟨γ, m, hm, mem_idealLattice.2 (fun i ↦ by
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    exact hclear i), ?_⟩
  change stdLattice.semichar x • V.ϱ (finVec x) f =
    stdLattice.semichar (finiteImage γ) • V.ϱ (finVec (finiteImage γ)) f
  exact congrArg₂ (fun (z : ℂ) (v : 𝒮 V) ↦ z • v) hphase_eq.symm htranslate.symm

/-- Jets of rational translates pulled back by a prime-to-`p` integer clearing
their period denominator. The profile is multiplied by this same integer. -/
def primeToTorsionJets {k I : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p] [Fintype I] [DecidableEq I]
    {ε : I → ℤˣ} (V : Space (P.E s) I ε) (M : ThetaModel P s) (a : P.Φ s → ℂ) :
    Set (MvPowerSeries (P.Φ s × I) ℂ_[p]) :=
  {F | ∃ (γ : I → P.E s) (m : ℕ), p.Coprime m ∧ m • γ ∈ idealLattice (P.E s) I ∧
    F = (V.jetSeriesPi (fun τ ↦ m * a τ)
      (V.ϱ (finVec (finiteImage γ)) (M.a ^ Fintype.card I • V.vacElem))).map ιₚ}

/-- An entry bound on cleared rational torsion jets gives the bound on every
physical generator at the original profile. The clearing integer can vary
with the generator, since it is a unit at the chosen reading. -/
theorem WeightedSchurDivisibility.of_primeToTorsionJets
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε) (M : ThetaModel P s) (a : P.Φ s → ℂ)
    {S : P.Φ s → Set ℕ} {pr : ℕ → P.Φ s → P.Φ s} {wt : P.Φ s → ℕ → ℝ} {w₀ : P.Φ s → ℝ}
    (h : WeightedSchurDivisibility S pr wt w₀ (primeToTorsionJets (p := p) V M a)) :
    WeightedSchurDivisibility S pr wt w₀
      {F | ∃ f ∈ thetaModelGenSet (p := p) P V M 1, F = (V.jetSeriesPi a f).map ιₚ} := by
  rintro F ⟨f, ⟨x, hx, rfl⟩, rfl⟩ κ hκ cut w hw i' i
  have hint : x ∈ integralAfter (1 : 𝓞 (P.E s)) fun v ↦ (p : 𝓞 (P.E s)) ∈ v.asIdeal :=
    fun j v hv ↦ by simpa using hx j v hv
  obtain ⟨γ, m, hm, hlat, hγ⟩ := Parameters.exists_finHeisenbergOp_primeTo_torsion
    V.vacElem_mem_finitePart hint
  let f := V.ϱ (finVec (finiteImage γ)) (M.a ^ Fintype.card (n' × n) • V.vacElem)
  let ζ := stdLattice.semichar (finiteImage γ)
  have hζ : ‖ιₚ ζ‖ = 1 := (ιₚ.isOfFinOrder (isOfFinOrder_semichar _)).norm_eq_one
  have hnorm : M.a ^ Fintype.card (n' × n) • V.finHeisenbergOp x V.vacElem = ζ • f := by
    rw [hγ]
    simp only [f, ζ, finHeisenbergOp, _root_.smul_apply, map_smul]
    exact smul_comm _ _ _
  have hmap : (V.jetSeriesPi a (ζ • f)).map ιₚ = ιₚ ζ • (V.jetSeriesPi a f).map ιₚ := by
    ext d
    simp [map_smul]
  rw [hnorm, hmap, map_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, hζ, one_mul]
  have hj := h (F := (V.jetSeriesPi (fun τ ↦ m * a τ) f).map ιₚ)
    ⟨γ, m, hm, hlat, rfl⟩ hκ cut w hw i' i
  rw [V.jetSeriesPi_mul_eq_rescale (fun _ ↦ (m : ℂ)) a, map_rescale] at hj
  have hm1 := hm.norm_natCast_eq_one ℂ_[p]
  simpa only [Function.comp_def, map_natCast, schurJet_rescale_pi hκ (fun _ ↦ (m : ℂ_[p])),
    Matrix.smul_apply, smul_eq_mul, norm_mul, norm_prod, norm_pow, hm1, one_pow,
    Finset.prod_const_one, one_mul] using hj

/-- The pulled-back analytic section in the cubical frame has an integral
prefactor on the marked disk for every prime-to-`p` torsion point. -/
def HasClearedTorsionFactors {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ThetaModel P s) (a : P.Φ s → ℂ) (b t : P.Φ s → ℂ_[p])
    (u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) : Prop :=
  ∀ (γ : Unit → P.E s) (m : ℕ), p.Coprime m → m • γ ∈ idealLattice (P.E s) Unit →
      ∃ H : MvPowerSeries (P.Φ s × Unit) ℂ_[p],
        H.rescale (fun z ↦ t z.1) ∈ seriesToCp.range ∧
        let W := stdSpace (P.E s) Unit
        ((W.jetSeriesPi (fun τ ↦ m * a τ) (W.ϱ (finVec (finiteImage γ)) (M.a • W.vacElem))).map
          ιₚ).rescale (fun z ↦ b z.1) = u ^ (m ^ 2) * H

/-- Clearing a rational torsion translate pulls its section back to the
`m²`th tensor power of the principal line. One rank-one integral prefactor
in this pulled-back line suffices to construct the common frame in every
matrix rank. -/
def TranslatedCommonFrame.of_primeToTorsionJets {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ThetaModel P s) (a : P.Φ s → ℂ) (b t : P.Φ s → ℂ_[p])
    (hb : ∀ τ, ‖b τ‖ = 1) (u : MvPowerSeries (P.Φ s × Unit) ℂ_[p])
    (hline : HasClearedTorsionFactors M a b t u)
    {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n]
    {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε) [V.IsStd] :
    TranslatedCommonFrame p u t (primeToTorsionJets (p := p) V M a) where
  s_scale := b
  hs_unit := hb
  h_rep := by
    rintro F ⟨γ, m, hm, hlat, rfl⟩
    let W := stdSpace (P.E s) Unit
    let a' (τ : P.Φ s) : ℂ := m * a τ
    let J (i : n' × n) := W.jetSeriesPi a'
      (W.ϱ (finVec (finiteImage (fun _ : Unit ↦ γ i))) (M.a • W.vacElem))
    have hprod : V.jetSeriesPi a' (V.ϱ (finVec (finiteImage γ))
        (M.a ^ Fintype.card (n' × n) • V.vacElem)) =
        ∏ i, rename (fun z : P.Φ s × Unit ↦ (z.1, i)) (J i) :=
      jetSeriesPi_rho_finVec_vacuum_prod V M.a a' (finiteImage γ)
    have hi (i : n' × n) := hline (fun _ : Unit ↦ γ i) m hm
      (mem_idealLattice.2 (fun _ ↦ mem_idealLattice.1 hlat i))
    choose H hH he using hi
    refine ⟨m ^ 2, ∏ i, rename (fun z : P.Φ s × Unit ↦ (z.1, i)) (H i), ?_, ?_⟩
    · choose K hK using hH
      refine ⟨∏ i, rename (fun z : P.Φ s × Unit ↦ (z.1, i)) (K i), ?_⟩
      rw [map_prod, map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [rescale_rename_cell, ← hK i]
      exact map_rename_cell _ _ _
    · rw [hprod, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_rename_cell, rescale_rename_cell, show ((J i).map ιₚ).rescale (fun z ↦ b z.1) =
        u ^ (m ^ 2) * H i from he i, map_mul, map_pow, rename_eq_subst]
      rfl

/-- A bound on the jets of a set of generators at one profile extends to their integral span
and to every coordinatewise integral multiple of that profile. -/
theorem WeightedSchurDivisibility.of_span_jetSeries
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (V : Space (P.E s) (n' × n) (homSigns 1 1))
    (G : Set (𝒮 V)) {a u : P.Φ s → ℂ} (hu : ∀ τ, ‖ιₚ (u τ)‖ ≤ 1)
    {S : P.Φ s → Set ℕ} {pr : ℕ → P.Φ s → P.Φ s}
    {wt : P.Φ s → ℕ → ℝ} {w0 : P.Φ s → ℝ}
    (hG : WeightedSchurDivisibility S pr wt w0
      {F | ∃ f ∈ G, F = (V.jetSeriesPi a f).map ιₚ}) :
    WeightedSchurDivisibility S pr wt w0
      {F | ∃ f ∈ Submodule.span (embValRing (p := p)) G,
        F = (V.jetSeriesPi (fun τ ↦ u τ * a τ) f).map ιₚ} := by
  rintro F ⟨f, hf, rfl⟩ κ hκ marked w hw i' i
  rw [V.jetSeriesPi_mul_eq_rescale, map_rescale]
  refine (norm_schurJet_rescale_pi_le hκ hu _ i' i).trans ?_
  induction hf using Submodule.span_induction with
  | mem f hf => exact hG ⟨f, hf, rfl⟩ hκ marked w hw i' i
  | zero => simp only [map_zero, Matrix.zero_apply, norm_zero]; positivity
  | add f g _ _ hf hg =>
    simp only [map_add, Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf hg)
  | smul r f _ hf =>
    have hmap : (V.jetSeriesPi a ((r : ℂ) • f)).map ιₚ = ιₚ (r : ℂ) • (V.jetSeriesPi a f).map ιₚ := by
      ext d
      simp [map_smul]
    rw [show r • f = (r : ℂ) • f from rfl, hmap, map_smul, Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) r.property).trans hf

/-- Rank-one geometric inputs at the auxiliary prime. All matrix sizes, Schur
bounds, powers of the line, and integral module combinations are derived. -/
def AuxPrimeRankOneForm {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} [PadicPlace P.d] (M : ThetaModel P s) (a : P.Φ s → ℂ) : Prop :=
  ∃ (t b : P.Φ s → ℂ_[P.d]) (u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d])
    (l : P.Φ s → ℕ → ℕ → valRingCp P.d),
    (∀ τ, ‖t τ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
    (∀ τ, ‖b τ‖ = 1) ∧
    HasPatternForm (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d))
      t (auxPrimeCommonKappa P.d) (fun τ e j ↦
        auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) * l τ e j) u ∧
    HasClearedTorsionFactors M a b t u

/-- The mixed count on the pulled-back rank-one torsion sections supplies the
auxiliary-prime input of the endpoint at every integral multiple of the profile. -/
theorem AuxPrimeRankOneForm.weightedSchur_at_d {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    {M : ThetaModel P s} {a c : P.Φ s → ℂ} (h : AuxPrimeRankOneForm M a)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (hc : ∀ τ, ‖ιₚ (c τ)‖ ≤ 1) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    WeightedSchurDivisibility (P.frobExitSet s P.d) (P.partner s P.d)
      (P.frobPatternWeight s P.d) (fun τ ↦ P.frobPatternWeight s P.d τ 0)
      {F | ∃ f ∈ P.standardData V 1, F = (V.jetSeriesPi (fun τ ↦ c τ * a τ) f).map ιₚ} := by
  intro V
  obtain ⟨t, b, u, l, ht, hb, hpat, hline⟩ := h
  rw [standardData_eq_thetaModelStandardSpan P V M h_vac h_prim]
  apply WeightedSchurDivisibility.of_span_jetSeries V _ hc
  apply WeightedSchurDivisibility.of_primeToTorsionJets V M a
  exact AuxPrimeMarked.weightedSchurDivisibility P s ht hpat
    (TranslatedCommonFrame.of_primeToTorsionJets M a b t hb u hline V)

end ERH
