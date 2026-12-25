import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem pMemSubmoduleDep {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ submoduleDep_2 p dep K ω γ) (h : γ ≤ γ') : P ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport_2.1 hP a ha).le.trans h

private theorem qMemDep_3 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ submoduleDep p dep K ω γ) (h : γ ≤ γ') : P ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hP a ha).trans h

private def elimInr_52 (n : ℕ) (v : elimInr (arithmeticRoth_2 n)) : elimInr (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem injectiveElimInr_7 (n : ℕ) : Function.Injective (elimInr_52 n) := by
  rintro ⟨⟨i, j⟩, hvImpl⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem submoduleDepMembership_28 {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)}
    (hP : P ∈ submoduleDep p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 γ) :
    subfieldInProof_48 p n P ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
  refine depIffSupport.2 fun a ha => ?_
  have hs : (subfieldInProof_48 p n P).support = Finset.image
      (Finsupp.mapDomain (elimInr_52 n)) P.support :=
    support_rename_of_injective (injectiveElimInr_7 n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hdegImpl : asIdealEqP p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (elimInr_52 n) b) = asIdealEqP p (1 : Fin 2 → ℝ) b := by
    simp only [asIdealEqP, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : elimInr (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * natDegreeBound p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [hdegImpl]
  exact depIffSupport.1 hP b hb

private theorem depIdentity_4 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : grpOver p dep K (X l) = X (⟨(l, 0), hl⟩ : elimInr dep) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (FinsuppWeightTheory.aevalIdentityEqZero (p := p) (A := K) (⟨(l, 0), hl⟩ : elimInr dep))

private theorem grpOverIdentity_44 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) :
    subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) g) =
      grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (rename Fin.castSucc g) := by
  have hn0Impl : 0 < n := hn
  have h : (subfieldInProof_48 p n).comp (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) =
      (grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, depIdentity_4 i hn0Impl, depIdentity_4
        (Fin.castSucc i) hn0Impl]
    exact (map_pow (subfieldInProof_48 p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (elimInr_52 n) _))
  exact DFunLike.congr_fun h g

private theorem finsuppEqMul {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : elimInr dep) (m : ℕ) :
    asIdealEqP p ω (Finsupp.single v m) = m * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : elimInr dep) (c : ℕ) => c • (ω i.1.1 * natDegreeBound p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem grpOverMemSubmoduleDep_18 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈ submoduleDep_2 p (fun _ : Fin 3 => n)
            (ResidueGeometry.PrimeFieldClosure p) ω (ω l) := by
  have hn0Impl : 0 < n := hn
  have hb : grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), hn0Impl⟩ : elimInr (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [depIdentity_4 l hn0Impl]
    exact X_pow_eq_monomial
  refine depIffSupport_2.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (finsuppEqMul ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem grpOverMemSubmoduleDep_19 {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) g ∈ submoduleDep p (arithmeticRoth_2 n)
        (ResidueGeometry.PrimeFieldClosure p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => pMemSubmoduleDep
    (grpOverMemSubmoduleDep (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem mulBoundInProof_98 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem mulMemSubmoduleDep_6 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (idealMvPowerSeries K fun _ : Fin 3 => n)} {a b : ℝ} {N c : idealMvPowerSeries K fun _ : Fin 3 => n}
    (hN : N ∈ M * submoduleDep p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ submoduleDep p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * submoduleDep p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * submoduleDep p (fun _ : Fin 3 => n) K 1 a * submoduleDep p (fun _ : Fin 3 => n) K 1 b ≤
      M * submoduleDep p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact mulBoundInProof_98 le_rfl (Submodule.mul_le.2 fun x hx y hy => mulMemDep hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem submoduleBound_19 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : Pt p Unit (idealMvPowerSeries K fun _ : Fin 3 => n)) (h : k ≤ k') : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => qMemDep_3 hx ?_)
  exact_mod_cast h

theorem grpOverMemNull (hB : MvPolynomialIsHomogeneousCondition_54) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)}
        {f : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (rEqZero : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 e)
        (valuationSubringInProof_116 : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f ∈ idealDep p c Q)
    (h0 : ∀ I : ProjectiveVarietiesCondition (arithmeticRoth_2 n), asIdealEqP p 1 I ≤ c →
      ∃ P ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 j f)) ^ arithmeticRoth_34 K
          (3 * H) j f) 1,
        subfieldInProof_48 p n
            (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) - P ∈
          submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (K + e) (mvPolynomialInProof_33 p n F) * submoduleDep p (fun _ : Fin 3 => n)
              (ResidueGeometry.PrimeFieldClosure p) 1 (K + e))
    (inlInProof_57 : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
      null p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 j f)) ^ arithmeticRoth_34 K
          (3 * H) j f) 2 := by
  have hValueEqZero_15 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hEqImpl : ∀ ω : Fin 3 → ℝ, grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
      submoduleDep_2 p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact powMemDep_2 (mulMemDep_3 (grpOverMemSubmoduleDep_18 hn ω 0) (grpOverMemSubmoduleDep_18 hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p), a.totalDegree ≤ 4 * H →
      subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) ∈
        (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) ⊔
          null p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 j f)) ^ arithmeticRoth_34
              K (3 * H) j f) 1) *
          submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    intro a ha
    have hfe : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 δ :=
      grpOverMemSubmoduleDep (fun _ => hn) hf
    have hspanImpl := rMemSubmodule hQ hfe valuationSubringInProof_116
    set c₀ := grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f)) = c₀ * grpOver p (arithmeticRoth_2 n)
        (ResidueGeometry.PrimeFieldClosure p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f = B at hspanImpl ⊢
    induction hspanImpl using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (subfieldInProof_48 p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (subfieldInProof_48 p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (subfieldInProof_48 p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have hpowImpl : (X 1 : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : subfieldInProof_48 p n (c₀ * (D p (ResidueGeometry.PrimeFieldClosure p) I Q * A)) =
          subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q)
              * C := by
        rw [hC, ← map_mul (subfieldInProof_48 p n), hc₀, hpowImpl]
        refine congrArg (subfieldInProof_48 p n) ?_
        simp only [map_mul, map_pow]
        ring
      have connectedComponentInInProof_2 : C ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine submoduleDepMembership_28
            (qMemDep_3 (mulMemDep (grpOverMemSubmoduleDep_19 hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (subfieldInProof_48 p n
          (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mulMemSubmoduleDep_6 hR connectedComponentInInProof_2
        have h2 : submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (K + e) (mvPolynomialInProof_33 p n F) * submoduleDep p
            (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) * submoduleDep p (fun _ : Fin 3 => n)
                (ResidueGeometry.PrimeFieldClosure p) 1 k :=
          mulBoundInProof_98 (submoduleBound_19 _ (by omega)) fun x hx => qMemDep_3 hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact mulBoundInProof_98 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (qMemDep_3 connectedComponentInInProof_2 ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (ResidueGeometry.PrimeFieldClosure p) f δ H rEqZero hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (ResidueGeometry.PrimeFieldClosure p)
            {grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) ⊔
          null p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 j f)) ^ arithmeticRoth_34
              K (3 * H) j f) 1) *
          submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    intro w a b ha hb hw
    have hE : grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) =
        subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) +
          grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H) *
            subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) b) := by
      have e1 : grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) =
          subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [grpOverIdentity_44 hn]
        simp
      have e2 : subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X w ^ (3 * H))) =
          grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [grpOverIdentity_44 hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) b, map_mul
          (subfieldInProof_48 p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (mulBoundInProof_98 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (submoduleDepMembership_28 (qMemDep_3 (grpOverMemSubmoduleDep_19 hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine pMemSubmoduleDep (hEqImpl 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine pMemSubmoduleDep (hEqImpl τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add inlInProof_57 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 1 0)) ^
          arithmeticRoth_34 K (3 * H) 1 0 = grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 1 1)) ^
          arithmeticRoth_34 K (3 * H) 1 1 = grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end ExplicitBounds.RothTheorem
