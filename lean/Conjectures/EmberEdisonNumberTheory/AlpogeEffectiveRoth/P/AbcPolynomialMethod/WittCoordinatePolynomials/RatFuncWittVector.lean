module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem mvPolynomialIdentity_32 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin d) S)
    (Q : idealMvPowerSeries K (fun _ : Fin d => m + 1)) :
    WittVectorDegrees.ev K z (rename (fun v : elimInr (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WittVectorDegrees.ev, aeval_rename]
  rfl

theorem elimInrIffLab {d : ℕ} {P : MvPolynomial (WittVectorDegrees.V d) K} (hP : P ∈ supported K {v : WittVectorDegrees.V d | v.2 ≤ m}) :
    ∃ Q : idealMvPowerSeries K (fun _ : Fin d => m + 1), rename (fun v : elimInr (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hvImpl => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hvImpl
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

theorem polynomialDvdArithmeticAction_2 {P : MvPolynomial (WittVectorDegrees.V 2) K} (hP : WittVectorDegrees.elimInProof_2 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WittVectorDegrees.ev K (WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aevalEqEvalEval, hunit, hdvd⟩ := WittVectorDegrees.algebraMapMemPolynomial (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aevalEqEvalEval _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hWcImpl : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have dependsOnInProof_14 : ∀ a, WittVectorDegrees.AnalyticAtCondition Φ 0 m (W a) := fun a j _ => by rw [hWcImpl, zero_mul]; exact aevalEqEvalEval _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have hptImpl : (fun i => W ((WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l] + ε) i)) = WittVectorDegrees.arithmeticActionImpl (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WittVectorDegrees.arithmeticActionImpl B (fun i => W (ε i)) i) := by
    rw [WittVectorDegrees.arithmeticActionIdentity_5, WittVectorDegrees.arithmeticActionIdentity_4, hB, WittVectorDegrees.arithmeticActionEqEval]
    funext i
    rw [Pi.add_apply, map_add, hW, WittVectorDegrees.wittVectorEqArithmeticAction]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WittVectorDegrees.MemSupportedPoleTheory.centerInvariant (Z := W u) (S := ![W u', W l]) (η := WittVectorDegrees.arithmeticActionImpl B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (dependsOnInProof_14 u) (by rw [hWcImpl, hu])
    (fun i => by fin_cases i <;> exact dependsOnInProof_14 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← hptImpl] at key
    have := WittVectorDegrees.subfieldIdentity φ (WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [hWcImpl, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (aevalEqEvalEval c)
    convert h using 2
    push_cast; ring

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjectiveVarietiesCondition dep) : ℕ := Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) I

theorem polynomialDvdArithmeticAction [Infinite k] {Q : idealMvPowerSeries K (fun _ : Fin 2 => m + 1)}
    (hP : WittVectorDegrees.elimInProof_2 B' m μ₁ μ₂ T (rename (fun v : elimInr (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : ProjectiveVarietiesCondition (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : Pt p (Fin 2) k[X] := WittVectorDegrees.arithmeticActionImpl (B' b) ![u ^ e * u', l] with hx
  set w : elimInr (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (isRelPrimeBind p _ K Q)).coeff I := by
    rw [coeff_map, pderivIdentity_2]; rfl
  rw [hG]
  refine WittVectorDegrees.finsuppDvdCoeff w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : Pt p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hValuationEqValuationUnit : ∀ v : elimInr (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := polynomialDvdArithmeticAction_2 hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [mvPolynomialIdentity_32, aevalIdentity_10 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [hValuationEqValuationUnit]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
