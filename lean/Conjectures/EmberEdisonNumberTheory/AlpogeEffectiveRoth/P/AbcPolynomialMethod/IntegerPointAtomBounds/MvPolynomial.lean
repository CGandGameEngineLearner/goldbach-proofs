import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial5
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.PowBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.SubmoduleSubfield

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem pMemDep_4 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : idealMvPowerSeries K dep} (h₁ : P ∈ submoduleDep p dep K ω₁ a)
    (h₂ : P ∈ submoduleDep p dep K ω₂ b) : P ∈ submoduleDep p dep K ω (x * a + y * b) := depIffSupport.2 fun m hm => by
  have e : ∀ m : ProjectiveVarietiesCondition dep,
      asIdealEqP p (fun l => x * ω₁ l + y * ω₂ l) m = x * asIdealEqP p ω₁ m + y * asIdealEqP p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [asIdealEqP]
    | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
    | single v c => simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (supportIdentitySumLeSumLe h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (depIffSupport.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (depIffSupport.1 h₂ m hm) hy

private theorem depMembership_15 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω x := by
  refine DepZMODTheory.depBound_6 hx ?_
  simpa using powMemDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

private theorem monotoneArithmetic {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} :
    Monotone (Arithmetic.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem powBoundInProof_1613 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    explicitBounds_61 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ explicitBounds_44 n k := by
  have h1 : ⌈(explicitBounds_26 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [explicitBounds_26]
    push_cast
    ring
  have finrankEqSubmodule : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := finrankEqSubmodule 4 (by norm_num)
  have h3 := finrankEqSubmodule 3 (by norm_num)
  have h4 := finrankEqSubmodule 1 (by norm_num)
  have e : explicitBounds_44 n k = 12 * ((n + 1) * k ^ 5) := by rw [explicitBounds_44, explicitBounds_26]; ring
  have e3Impl : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [explicitBounds_61, e, e3Impl]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem mvPolynomialInProof_512 (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hJImpl : 0 < J)
    (hC : Arithmetic.ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n}
    (hP : P ∈ DepZMODTheory.submoduleSubfield_20 p n k (subfieldInProof_51 p n ρ) τ γ (subfieldInProof_62 p n u g) i) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (lexInProof (s := s) n k τ) (explicitBounds_61 n k γ i) ∧
      supportMonomial_18 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (explicitBounds_61 n k γ i)
          (mvPolynomialInProof_50 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) ∈
        Arithmetic.null p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ u)
          (inlInr_40 (s := s) n k τ u) (explicitBounds_37 k γ) (subfieldInProof_72 (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hFlag, cardInProof_147, oneLeMulOfOneLeOfOneLe_2⟩ := powBoundInProof_880 hφ hn hnk hJImpl hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(hFlag l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have hSubmoduleDistinct_2 : 4 * (explicitBounds_44 n k : ℝ) + 2 * k ≤ explicitBounds_17 k := by exact_mod_cast oneLeMulOfOneLeOfOneLe_2
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have subalgebraInProof_4 : (0 : ℝ) ≤ explicitBounds_44 n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ExplicitBoundsCarrier_3 ι φ s => n},
      F ∈ submoduleDep p _ _ (lexInProof n k τ) a → G ∈ submoduleDep p _ _ (lexInProof n k τ) b →
      supportMonomial_18 p _ n k hn τ (a + b) (F * G) =
        supportMonomial_18 p _ n k hn τ a F * supportMonomial_18 p _ n k hn τ b G := fun hF hG => by
    rw [supportMonomial_18, mul_add]
    exact addEqMul_17 ((submoduleDepIffPow _ _).1 hF) ((submoduleDepIffPow _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ExplicitBoundsCarrier_3 ι φ s => n},
      F ∈ submoduleDep p _ _ 1 d → supportMonomial_18 p _ n k hn τ a F ∈ submoduleDep p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := submoduleDepMembership_7 (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ
  have cof : ∀ A ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k,
      Φ A ∈ submoduleDep p _ _ (lexInProof n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ submoduleDep p _ _ 1 (n * k) := fun A hA => by
    have h2 := mvPolynomialInProof_324 (s := s) (φ := φ) k τ hn hA (pMemDep_4
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (hFlag l).2.2)
      hA hA)
    refine ⟨DepZMODTheory.depBound_6 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := cardInProof_147 i hi
  have hDistGtInl : (n : ℝ) * k + explicitBounds_61 n k γ i ≤ explicitBounds_44 n k := by exact_mod_cast d2
  have wt : Φ P ∈ submoduleDep p _ _ (lexInProof n k τ) (explicitBounds_61 n k γ i) := by
    refine DepZMODTheory.depBound_6 ?_ (mvPolynomialInProof_324 k τ hn hP.1.1 (pMemDep_4
      (Nat.cast_nonneg (explicitBounds_26 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hFlag l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have derivationSubmodule := DepZMODTheory.depBound_6 hDistGtInl (dg (explicitBounds_61 n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [DepZMODTheory.nullIdentity]
  refine Submodule.mem_sup_right ⟨⟨DepZMODTheory.depBound_6 (by linarith) derivationSubmodule, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : supportMonomial_18 p _ n k hn τ (explicitBounds_61 n k γ i) (Φ P) ∈
        submoduleDep p _ _ (lexInProof n k τ) (explicitBounds_61 n k γ i) :=
      (submoduleDepIffPow _ _).2 fun a ha =>
        le_of_eq (memOfPredEqProdIdentityMem ((submoduleDepIffPow _ _).1 wt) ha)
    have h3 := submoduleDepMemOfPredEq (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * explicitBounds_61 n k γ i)
      (mvPolynomialInProof_493 (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ explicitBounds_47 n k := by
      unfold explicitBounds_47 explicitBounds_49 explicitBounds_33; positivity
    refine DepZMODTheory.depBound_6 (by linarith) (pMemDep_4
      (y := ∑ l, |inlInr_40 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |inlInr_40 (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [inlInr_40, lexInProof, inrInProof_10]; ring)
    · exact le_of_eq (by simp only [inlInr_40, lexInProof, inrInProof_10]; ring)
    · simpa only [lexInProof, inrInProof_10, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {subfieldInProof_72 (s := s) p n g i f} ⊔
    Arithmetic.submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ u) ⊔
    Arithmetic.null p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ u)
      (inlInr_40 (s := s) n k τ u) (explicitBounds_37 k γ) (subfieldInProof_72 (s := s) p n g) i
  have s1 : Submodule.span _ {subfieldInProof_72 (s := s) p n g i f} ⊔
      Arithmetic.submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : Arithmetic.null p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ u)
      (inlInr_40 (s := s) n k τ u) (explicitBounds_37 k γ) (subfieldInProof_72 (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ supportMonomial_18 p _ n k hn τ (explicitBounds_44 n k) (Φ X) ∈
        S * submoduleDep p _ _ 1 (2 * (explicitBounds_44 n k : ℝ)) :=
    ⟨(S * submoduleDep p _ _ 1 (2 * (explicitBounds_44 n k : ℝ))).comap
      (({ toFun := supportMonomial_18 p _ n k hn τ (explicitBounds_44 n k)
          map_add' := addIdentity_228 _
          map_smul' := monomialIdentitySupportSmulEq _ } : _ →ₗ[ResidueGeometry.PrimeFieldClosure p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, matrixValuationSubring, -⟩ := (hC.2.2 i hi).1 f
  have toLexIdentity : ∀ j ≤ i, Arithmetic.null p _ n k (subfieldInProof_51 p n ρ) τ γ (subfieldInProof_62 p n u g) j *
      submoduleDep p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihjImpl =>
      rw [DepZMODTheory.nullIdentity, Submodule.sup_mul]
      refine sup_le (ihjImpl (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have logBound := powBoundInProof_1613 (n := n) hk (cardInProof_147 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, explicitBounds_44 n k = explicitBounds_61 n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * explicitBounds_44 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * explicitBounds_44 n k by omega)
      have e := mul w (DepZMODTheory.depBound_6 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [hZImpl, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (monotoneArithmetic hj hw))
        (DepZMODTheory.depBound_6 hb' (dg b (cof A hA).2))
  have factorialBound : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (toLexIdentity i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZImpl _).2
        (mul_le_mul' s1 le_rfl (mvPolynomialInProof_556 hn hnk ρ p hτ hi f du matrixValuationSubring hA).2))
    · exact (hZImpl _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (mvPolynomialInProof_563 hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, explicitBounds_44 n k = explicitBounds_61 n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ explicitBounds_44 n k := Nat.cast_le.2 (by omega)
  have hCastLeIdentity_2 : (g i f : ℝ) ≤ k := Nat.cast_le.2 matrixValuationSubring
  have e := mul wt (depMembership_15 (Nat.cast_nonneg a))
  have e1 : supportMonomial_18 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k hn τ a 1 =
      inlInr_70 p _ n hn ^ a := by
    rw [inlInr_70, ← pow_mul]
    exact inlInrCApply _
  rw [← ha, mul_one, e1] at e
  rw [hZImpl, e] at factorialBound
  obtain ⟨α, β, γ', hα, hβ, hγ, honeImpl⟩ := submoduleDepEqPow (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have toFunFinsupp : subfieldInProof_72 (ι := ι) (s := s) p n g i f =
      grpOver p _ _ (X (arithmeticAllDegreesForm_6 ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [subfieldInProof_72, inrInl_13, hi, ↓reduceDIte, map_X]
  rw [← toFunFinsupp] at honeImpl
  have hb := subfieldInProof_85 hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize supportMonomial_18 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (explicitBounds_61 n k γ i) (Φ P) = T at factorialBound derivationSubmodule ⊢
  rw [← mul_one T, honeImpl, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul factorialBound hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (DepZMODTheory.submoduleDepBound_16.trans (DepZMODTheory.depBound_6
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (DepZMODTheory.depBound_6 (by linarith) (mulMemDep derivationSubmodule hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (DepZMODTheory.depBound_6 (by linarith) (mulMemDep derivationSubmodule hγ))

end ExplicitBounds.IntegerPointReduction
