import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemSubmodule2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.ArithmeticBound

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Helpers

variable {p : ℕ}

private theorem xMemArithmetic [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n}
    {j : ℕ} {x : idealMvPowerSeries K fun _ : ι => n} (h1 : x ∈ submoduleDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ submoduleDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic.submoduleInProof_15 p K n k rr ⊔
      Arithmetic.null p K n k rr τ γ U j) * submoduleDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem xMemMul {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem boxMemSubmoduleDep_3 [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (PrimeFieldClosure p) (idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m))}
    {M' : Submodule (PrimeFieldClosure p) (idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_87 d r m))}
    (hM : M.map (boxInProof_3 p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)}
    (hx : x ∈ M * submoduleDep p (arithmeticInProof_62 r m) _ 1 a) :
    boxInProof_3 p _ d r m i x ∈ M' * submoduleDep p (arithmeticInProof_87 d r m) _ 1 a := by
  have hN : (submoduleDep p (arithmeticInProof_62 r m) (PrimeFieldClosure p) 1 a).map (boxInProof_3 p _ d r m i).toLinearMap ≤
      submoduleDep p (arithmeticInProof_87 d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => boxMemSubmoduleDep p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (boxInProof_3 p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact xMemMul hM hN hx'

private theorem boxMemSubmodule_3 [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m))) (a b : ℝ) {x : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)}
    (hx : x ∈ Submodule.span _ S * submoduleDep p (arithmeticInProof_62 r m) _ 1 a ⊔
      submoduleArithmetic_3 p (PrimeFieldClosure p) r m k * submoduleDep p (arithmeticInProof_62 r m) _ 1 b) :
    boxInProof_3 p _ d r m i x ∈
      Submodule.span _ ((boxInProof_3 p _ d r m i).toLinearMap '' S) *
          submoduleDep p (arithmeticInProof_87 d r m) _ 1 a ⊔
        submoduleArithmetic_4 p (PrimeFieldClosure p) d r m k * submoduleDep p (arithmeticInProof_87 d r m) _ 1 b := by
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (boxMemSubmoduleDep_3 i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (boxMemSubmoduleDep_3 i (subfieldBound_2 p d r m k i) hvImpl))

private theorem submoduleBound_113 [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (PrimeFieldClosure p) {arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.maxLeRange ^ G} ⊔
        submoduleArithmetic_3 p (PrimeFieldClosure p) r m k).map (boxInProof_3 p _ d r m i).toLinearMap ≤
      Submodule.span (PrimeFieldClosure p) {grpOver p (arithmeticInProof_87 d r m) _ (X (Arithmetic.modularFormCard.LtImpl.maxLeRange, i)) ^ G} ⊔
        submoduleArithmetic_4 p (PrimeFieldClosure p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (subfieldBound_2 p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, arithmeticInProof_86, boxEqGrpOver, rename_X]

private theorem prodMemSubfield [Fact p.Prime] {d r s l m κ k : ℕ} (τ : Arithmetic.modularFormCard.LtImpl r → ℝ)
    (hk : d * (arithmeticSubmodule_2 r s l m + Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_87 d r m))
    (hg : ∀ i, g i ∈ submoduleDep p (arithmeticInProof_87 d r m) _ 1 (arithmeticSubmodule_2 r s l m) ∧
      g i ∈ submoduleDep p (arithmeticInProof_87 d r m) _ (fun x => τ x.1) (arithmeticSubmodule_3 r s l m τ) ∧
      g i ∈ (Submodule.span _
          {grpOver p (arithmeticInProof_87 d r m) (PrimeFieldClosure p) (X (Arithmetic.modularFormCard.LtImpl.maxLeRange, i)) ^ (Arithmetic.modularFormCard.submoduleInProof_26
              m * (l - (2 * s + 1)))} ⊔
        submoduleArithmetic_4 p _ d r m k) *
          submoduleDep p (arithmeticInProof_87 d r m) _ 1 (arithmeticSubmodule_2 r s l m)) :
    ∏ i, g i ∈ Arithmetic.modularFormCard.submoduleInProof_180 p (PrimeFieldClosure p) d r m k τ (Arithmetic.modularFormCard.gam d r s l m κ τ) (Arithmetic.modularFormCard.germFilter d s l m κ)
        1 := by
  classical
  set G := Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ arithmeticSubmodule_2 r s l m := Nat.cast_nonneg _
  have hValueEqZero_15 : (d : ℝ) * (arithmeticSubmodule_2 r s l m + G) ≤ k := by exact_mod_cast hk
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p)
      {grpOver p (arithmeticInProof_87 d r m) (PrimeFieldClosure p) (X (Arithmetic.modularFormCard.LtImpl.maxLeRange, i)) ^ G} ≤
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 G := fun i => by
    have hX : grpOver p (arithmeticInProof_87 d r m) (PrimeFieldClosure p) (X (Arithmetic.modularFormCard.LtImpl.maxLeRange, i)) ∈
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 1 := by
      simpa using grpOverMemSubmoduleDep_7 (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (PrimeFieldClosure p) (Arithmetic.modularFormCard.LtImpl.maxLeRange, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using powMemDep hX G)
  have hy : ∀ i, g i ∈ Submodule.span (PrimeFieldClosure p)
      {grpOver p (arithmeticInProof_87 d r m) (PrimeFieldClosure p) (X (Arithmetic.modularFormCard.LtImpl.maxLeRange, i)) ^ G} *
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 (arithmeticSubmodule_2 r s l m) ⊔
      submoduleArithmetic_4 p _ d r m k *
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 (arithmeticSubmodule_2 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (depMembership_23 (submoduleArithmetic_4 p _ d r m k) _ g
    (β := G + arithmeticSubmodule_2 r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine xMemArithmetic (rr := arithmeticInProof_158 p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hd0Impl hG]
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Arithmetic.modularFormCard.gam,
      arithmeticSubmodule_3]
    push_cast; ring
  · obtain ⟨u, hu, v, hvImpl, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (xMemMul ?_ (depBound (by nlinarith [mul_nonneg hd0Impl hG])) hu)
      (xMemMul (le_sup_right.trans le_sup_left) (depBound (by linarith)) hvImpl)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem grpOverMemArithmetic (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : Arithmetic.modularFormCard.powEqMul d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (hcert : grpOver p _ (PrimeFieldClosure p) h ∈ submoduleInProof_123 p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ 0) ∈
      (Arithmetic.modularFormCard.submoduleInProof_180 p (PrimeFieldClosure p) d r m k τ (Arithmetic.modularFormCard.gam d r s l m κ τ) (Arithmetic.modularFormCard.germFilter d s l m κ) 1 ⊔
          submoduleArithmetic_4 p (PrimeFieldClosure p) d r m k) *
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 ((Arithmetic.modularFormCard.powEqMul d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨hr2Impl, -, hkA⟩ := smallBound s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := grpOver p (arithmeticInProof_62 r m) _
    (aeval (![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a] : Fin 2 → MvPolynomial
        (Arithmetic.modularFormCard.LtImpl r) (PrimeFieldClosure p)) h)
  have honeImpl := grpOverMemSubmodule_10 p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    hcert
  have logHeightInProof_9 : grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ 0) =
      ∏ i, boxInProof_3 p _ d r m i y := by
    simp [mvPolynomialInProof_43, y, boxEqGrpOver, renameAeval]
  rw [logHeightInProof_9]
  have hg0 : (0 : ℝ) ≤ arithmeticSubmodule r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ arithmeticSubmodule_2 r s l m := Nat.cast_nonneg _
  have hAevalEqNeZero : (0 : ℝ) ≤ r * δ := by positivity
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (PrimeFieldClosure p) ((boxInProof_3 p _ d r m i).toLinearMap '' submoduleSpanInProof_7 p r s l m k τ) ≤
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 (arithmeticSubmodule_2 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact boxMemSubmoduleDep p d r m i 1 _ Q hQ.2.1)
  have hP := (depMembership_23 (submoduleArithmetic_4 p _ d r m k)
    (fun i => Submodule.span _ ((boxInProof_3 p _ d r m i).toLinearMap '' submoduleSpanInProof_7 p r s l m k τ))
    (fun i => boxInProof_3 p _ d r m i y)
    (β := arithmeticSubmodule_2 r s l m + (2 * arithmeticSubmodule r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => boxMemSubmodule_3 d r m k i _ _ _ honeImpl)
    (fun i => boxMemSubmoduleDep p d r m i 1 _ _ (mvPolynomialMemSubmoduleDep_3 p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (addLeArithmetic_3 d r s l m κ δ hd hr hδ)
  push_cast at hb
  have univInvFun : ∏ i, Submodule.span (PrimeFieldClosure p)
      ((boxInProof_3 p _ d r m i).toLinearMap '' submoduleSpanInProof_7 p r s l m k τ) ≤
        Arithmetic.modularFormCard.submoduleInProof_180 p (PrimeFieldClosure p) d r m k τ (Arithmetic.modularFormCard.gam d r s l m κ τ) (Arithmetic.modularFormCard.germFilter d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine prodMemSubfield τ ((arithmeticBound_11 d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, hEuclideanDomainIdentity_2⟩ := hg (Finset.mem_univ i)
    rw [← hEuclideanDomainIdentity_2]
    exact ⟨boxMemSubmoduleDep p d r m i 1 _ Q hQ.2.1, boxMemSubmoduleDep p d r m i τ _ Q hQ.2.2,
      boxMemSubmoduleDep_3 i (submoduleBound_113 d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, hvImpl, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (xMemMul (univInvFun.trans le_sup_left) (depBound ?_) hu)
    (xMemMul le_sup_right (depBound ?_) hvImpl)
  · nlinarith [mul_nonneg hd0Impl hK0]
  · nlinarith

end ExplicitBounds.DepRelTheory
