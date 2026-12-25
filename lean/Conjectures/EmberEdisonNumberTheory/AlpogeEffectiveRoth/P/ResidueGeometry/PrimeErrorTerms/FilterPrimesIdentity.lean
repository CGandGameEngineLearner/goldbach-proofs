module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.IndepCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.AddLeCard
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LeOfLtFilterUpwards
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ExistsLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ResFilterPrimes
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.Congr

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits Ultralimits.BoundedDegreeCondition

theorem resLim {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (mvPolynomialIff naturalInProof_20 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hTendstoGtLam_3 : Tendsto (fun i => naturalInProof_20 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterPrimes, SubmoduleZModSmulOnePointData (ζ p) (mvPolynomialIff p.1) (naturalInProof_20 p.1) (S.lam p.1))
    (isOpenMemTarget : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), IsUniformLocal (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : IndepCondition R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.mvPolynomialIff = mvPolynomialIff ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ResidueGeometry.ResidueGaussianGeometry p.2, BotStepLinesCases (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterPrimes, q p _ (ζ p)) → ∀ᶠ p in R.filterPrimes, q p _ (S'.ζ p) :=
  ⟨{ S with
      mvPolynomialIff := mvPolynomialIff
      naturalInProof_20 := naturalInProof_20
      hTendstoGtLam := lim
      hTendstoGtLam_2 := hTendstoGtLam_3
      ζ := ζ
      lamInProof_3 := zeta
      rangeInProof_3 := fun _ _ _ k _ hNeInProof ha hε => SideWindowsTheory.filterPrimesLam lim isOpenMemTarget k hNeInProof ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, SideWindowsTheory.distEqFilterPrimes isOpenMemTarget hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem filterPrimesIdentity_2 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C} (hA : d.NumberFieldAlgebraMapCondition C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UltrafilterFilterAtTopUniformOnData) : ∃ S : IndepCondition R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterPrimes, ValuationSubringMvPolynomial (S.ζ p) (S.mvPolynomialIff p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := SideWindowsTheory.primesRes_3 (andLamBoundGt d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have largeImpl := R.hJImpl.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : IndepCondition R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => leCeilPrimes b (R.J i)
    tendstoGtLam_2 := tendsto_nat_ceil_atTop.comp ((tendstoGtLog_6 (by omega)).comp R.hJImpl)
    powBoundInProof_15 := largeImpl.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans logBound_17
    lamLeExp := by
      filter_upwards [largeImpl, R.hJImpl.eventually (logLePow_6 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (logBound_87 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    hValuePos_7 := by nlinarith
    mvPolynomialIff := fun i => zilberPinkHeightsIdentity (R.J i) (Λ (R.J i))
    naturalInProof_20 := fun i => subringMembership_3 (R.J i) (Λ (R.J i))
    hTendstoGtLam := hκ.comp R.tendstoFilter
    hTendstoGtLam_2 := hκ₁.comp R.tendstoFilter
    ζ := fun p => ζ (R.J p.1) p.2
    lamInProof_3 := filterPrimesSubringMembership hT
    rangeInProof_3 := fun _ _ _ k _ hNeInProof ha hε => filterPrimes_5 hT hκ k hNeInProof ha hε
    lift := fun _ hz j => exists_liftImpl hA hb hT hκ hz j }
  have lim := SideWindowsTheory.tendstoGtAtTop_36 (g := fun J => zetaInProof (subringMembership J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => SideWindowsTheory.sumBound_18 (valueNonneg_19 h.largeImpl).1 (valueNonneg_19 h.largeImpl).2 fun l hl => (h.mem l hl).1)
  have hTendstoGtLam_3 := SideWindowsTheory.tendstoGtAtTop_36 (g := fun J => zetaInProof_2 (subringMembership J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        SideWindowsTheory.sumBound_56 (valueNonneg_19 h.largeImpl).1 (valueNonneg_19 h.largeImpl).2 fun l hl => (h.mem l hl).1)
  have comapSubmodule_3 : ∀ᶠ p in R.filterPrimes, SideWindowsTheory.PrimeNeZeroLamSideData (subringMembership (R.J p.1)) (Λ (R.J p.1)) (leCeilPrimes b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [powBoundInProof_316, R.tendstoFilterPrimes.eventually (filterInProof_3 both)] with p subInProof h using h.2 p.2 subInProof.1 subInProof.2
  have small := (tendstoSubringMembership.const_mul √(2 * R.n)).comp (R.tendstoFilter.comp R.tendstoFilterPrimes)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, mvPolynomialIff, keep⟩ := resLim S (fun i => zetaInProof (subringMembership (R.J i)) (Λ (R.J i)))
    (fun i => zetaInProof_2 (subringMembership (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendstoFilter)
    (hTendstoGtLam_3.comp R.tendstoFilter) (comapSubmodule_3.mono fun _ h => h.lamInProof_3) fun ε hε => by
      filter_upwards [comapSubmodule_3, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.isOpenMemTarget E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [mvPolynomialIff]
  exact keep (fun p _ ξ => ValuationSubringMvPolynomial ξ (zetaInProof (subringMembership (R.J p.1)) (Λ (R.J p.1)))) (comapSubmodule_3.mono fun _ h => h.exact)

end ArithmeticProofFramework.PrimePowerModules
