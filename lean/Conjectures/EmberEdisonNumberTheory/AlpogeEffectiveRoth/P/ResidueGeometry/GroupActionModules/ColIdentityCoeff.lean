module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
variable {A : Type} [CommRing A]

abbrev monoidAlgebraColIdentity (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def colIdentity (t : A) : monoidAlgebraColIdentity A := MonoidAlgebra.single t 1
def matrixInProof_73 (s t : A) : monoidAlgebraColIdentity A := colIdentity s + colIdentity t - colIdentity (s + t)
def colLeSpan (A : Type) [CommRing A] : Ideal (monoidAlgebraColIdentity A) := Ideal.span {x | ∃ s t, x = matrixInProof_73 s t}
def aevalIdentity_4 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : monoidAlgebraColIdentity A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem colIdentityIdentity (s t : A) : colIdentity (s * t) = colIdentity s * colIdentity t := by
  simp [colIdentity, MonoidAlgebra.single_mul_single]

theorem algEquivRefl : colIdentity (1 : A) = 1 := rfl

theorem colIdentityIdentity_2 (t : A) (k : ℕ) : colIdentity (t ^ k) = colIdentity t ^ k := by
  simp [colIdentity, MonoidAlgebra.single_pow]

theorem colIdentityEqMatrix (r s t : A) : colIdentity r * matrixInProof_73 s t = matrixInProof_73 (r * s) (r * t) := by
  simp only [matrixInProof_73, ← mul_add, colIdentityIdentity, mul_sub]

theorem matrixMembership_8 (s t : A) : matrixInProof_73 s t ∈ colLeSpan A := Ideal.subset_span ⟨s, t, rfl⟩

theorem aevalIdentityEqWittVector (p : ℕ) [Fact p.Prime] (t : A) : aevalIdentity_4 p A (colIdentity t) = WittVector.teichmuller p t := by
  simp [aevalIdentity_4, colIdentity]

private theorem hMembership_2 (H : AddSubgroup (monoidAlgebraColIdentity A)) (h : ∀ t, colIdentity t ∈ H) (χ : monoidAlgebraColIdentity A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem addSubgroupMembership_13 {χ : monoidAlgebraColIdentity A} (h : χ ∈ colLeSpan A) :
    χ ∈ AddSubgroup.closure {x : monoidAlgebraColIdentity A | ∃ s t, x = matrixInProof_73 s t} := by
  set H := AddSubgroup.closure {x : monoidAlgebraColIdentity A | ∃ s t, x = matrixInProof_73 s t}
  have hbrImpl (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (colIdentity r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, colIdentityEqMatrix r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact hMembership_2 (H.comap (AddMonoidHom.mulRight x)) (fun r => hbrImpl r hx) a

private def ev (A : Type) [CommRing A] : monoidAlgebraColIdentity A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem subringMembership_26 (t : A) : ev A (colIdentity t) = t := by simp [ev, colIdentity]

private def addMonoidHomMk_7 (A : Type) [CommRing A] : A →+ monoidAlgebraColIdentity A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colIdentity t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matrixMembership_8 s t

private theorem keyIdealMem_2 {χ : monoidAlgebraColIdentity A} (h : ev A χ = 0) : χ ∈ colLeSpan A := by
  have key : Ideal.Quotient.mk (colLeSpan A) χ = addMonoidHomMk_7 A (ev A χ) := by
    refine hMembership_2 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (colLeSpan A) : monoidAlgebraColIdentity A →+ monoidAlgebraColIdentity A ⧸ colLeSpan A)
      ((addMonoidHomMk_7 A).comp (ev A : monoidAlgebraColIdentity A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (colLeSpan A) (colIdentity t) = addMonoidHomMk_7 A (ev A (colIdentity t))
    rw [subringMembership_26]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem cardEqAdd (s t b : A) : matrixInProof_73 s t = matrixInProof_73 s b + matrixInProof_73 (s + b) t - matrixInProof_73 (s + t) b := by
  simp only [matrixInProof_73, add_right_comm s b t]
  abel

private theorem addEqMatrix_5 {ι K : Type} [Field K] [Infinite K] {χ : monoidAlgebraColIdentity (ι → K)} (h : χ ∈ colLeSpan (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixInProof_73 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (addSubgroupMembership_13 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [cardEqAdd s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem addEqMatrix_3 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : monoidAlgebraColIdentity (ι → K)} (h : χ ∈ colLeSpan (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, matrixInProof_73 (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (addEqMatrix_5 (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, matrixInProof_73 (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (addEqMatrix_5 hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (matrixInProof_73 s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem mapNatCastCharPMem : (p : monoidAlgebraColIdentity A) ∈ colLeSpan A :=
  keyIdealMem_2 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem idealBound_12 : colLeSpan A ≤ colLeSpan A * colLeSpan A ⊔ Ideal.span {(p : monoidAlgebraColIdentity A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (colIdentity a) (colIdentity b)
  obtain ⟨v, hvImpl⟩ := exists_add_pow_prime_eq hp (matrixInProof_73 a b) (colIdentity (a + b))
  have hsum : matrixInProof_73 a b + colIdentity (a + b) = colIdentity a + colIdentity b := by rw [matrixInProof_73, sub_add_cancel]
  have key : matrixInProof_73 (frobenius A p a) (frobenius A p b) =
      matrixInProof_73 a b ^ p + p * (matrixInProof_73 a b * colIdentity (a + b) * v - colIdentity a * colIdentity b * u) := by
    rw [matrixInProof_73, ← map_add]
    simp only [frobenius_def, colIdentityIdentity_2]
    rw [hsum] at hvImpl
    linear_combination hvImpl - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (matrixMembership_8 a b) p)

private theorem idealBound_11 (n : ℕ) : colLeSpan A ≤ colLeSpan A ^ n ⊔ Ideal.span {(p : monoidAlgebraColIdentity A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBound_12 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem aevalIdentityEqMatrix (χ : monoidAlgebraColIdentity A) : (aevalIdentity_4 p A χ).coeff 0 = ev A χ := by
  refine hMembership_2 (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (aevalIdentity_4 p A : monoidAlgebraColIdentity A →+ WittVector p A))
    (ev A : monoidAlgebraColIdentity A →+ A)) (fun t => ?_) χ
  change (aevalIdentity_4 p A (colIdentity t)).coeff 0 = ev A (colIdentity t)
  rw [aevalIdentityEqWittVector, subringMembership_26, WittVector.teichmuller_coeff_zero]

private theorem wittVectorDvdAevalIdentity {n : ℕ} {χ : monoidAlgebraColIdentity A} (h : χ ∈ colLeSpan A ^ n) :
    (p : WittVector p A) ^ n ∣ aevalIdentity_4 p A χ := by
  have h₁ : (colLeSpan A).map (aevalIdentity_4 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, aevalIdentityEqMatrix]
    simp [matrixInProof_73, subringMembership_26]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem powMembership_8 {n : ℕ} {χ : monoidAlgebraColIdentity A} (h : (p : WittVector p A) ^ n ∣ aevalIdentity_4 p A χ) :
    χ ∈ colLeSpan A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ colLeSpan A := by
      refine keyIdealMem_2 ?_
      rw [← aevalIdentityEqMatrix p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (idealBound_11 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (wittVectorDvdAevalIdentity p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : aevalIdentity_4 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (mapNatCastCharPMem p)

private theorem wittVectorIffCoeff_5 (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem wittVectorIdentity_42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, wittVectorIffCoeff_5,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem wittVectorEqPow_3 {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def colIdentityCoeff (n : ℕ) (h : ℤ) (ξ : WittVector p A) : monoidAlgebraColIdentity A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (colIdentity (ξ.coeff j ^ p ^ (n - 1 - j)) - colIdentity (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem aevalIdentityEqCoeff_6 (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (aevalIdentity_4 p A (colIdentityCoeff n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have hvalImpl : aevalIdentity_4 p A (colIdentityCoeff n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [colIdentityCoeff, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, aevalIdentityEqWittVector, aevalIdentityEqWittVector, ← neg_one_mul, map_mul, wittVectorIdentity_42 hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ aevalIdentity_4 p A (colIdentityCoeff n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [hvalImpl, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [wittVectorIffCoeff_5, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, wittVectorEqPow_3 τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem wittVectorDvdAevalIdentity_2 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    aevalIdentity_4 p A (colIdentityCoeff n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [wittVectorIffCoeff_5, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [aevalIdentityEqCoeff_6 hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem addMemPow (ξ ε : WittVector p A) : colIdentityCoeff n h (ξ + ε) - (colIdentityCoeff n h ξ + colIdentityCoeff n h ε) ∈ colLeSpan A ^ n := by
  refine powMembership_8 p ?_
  have hsum := (wittVectorDvdAevalIdentity_2 hp hh (ξ + ε)).sub
    ((wittVectorDvdAevalIdentity_2 hp hh ξ).add (wittVectorDvdAevalIdentity_2 hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem wittVectorMemPow (z : ℤ) : colIdentityCoeff n h (z : WittVector p A) - z • colIdentity 1 ∈ colLeSpan A ^ n := by
  refine powMembership_8 p ?_
  have hz := wittVectorDvdAevalIdentity_2 hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, algEquivRefl, map_one, zsmul_one]

end ArithmeticProofFramework.PrimePowerModules
