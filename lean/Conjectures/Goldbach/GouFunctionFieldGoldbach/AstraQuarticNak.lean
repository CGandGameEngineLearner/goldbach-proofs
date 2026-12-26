import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticForm
section
section
open MvPolynomial
namespace AstraQuarticPencil
noncomputable section

variable {k A : Type} [CommRing k] [CommRing A] {n : ℕ}
  (p : MvPolynomial (Fin n) k) (u : k →+* A) (t : A)
set_option maxHeartbeats 700000 in
abbrev V (n : ℕ) := Option (Fin n)
set_option maxHeartbeats 700000 in
abbrev R (k : Type) [CommRing k] (n : ℕ) := MvPolynomial (V n) k

set_option maxHeartbeats 700000 in
def cubic : R k n := ∑ d ∈ Finset.range (p.totalDegree + 1),
    X none ^ (3-d) * rename some (homogeneousComponent d p)
set_option maxHeartbeats 700000 in
def fermat (A : Type) [CommRing A] (n : ℕ) : R A n :=
    X none ^ 4 - ∑ i : Fin n, X (some i) ^ 4
set_option maxHeartbeats 700000 in
def quartic : R A n :=
    C (1-t) * (X none * map u (cubic p)) + C t * fermat A n
set_option maxHeartbeats 700000 in
def slice (n : ℕ) (c : A) : R A n →+* MvPolynomial (Fin n) A :=
    eval₂Hom C (fun i => Option.elim i (C c) X)

set_option maxHeartbeats 700000 in
theorem cubic_hom (hp : p.totalDegree ≤ 3) : (cubic p).IsHomogeneous 3 := by
  apply IsHomogeneous.sum
  intro d hd
  have h : 3-d+d = 3 := Nat.sub_add_cancel (by have := Finset.mem_range.mp hd; omega)
  simpa only [h] using (isHomogeneous_X_pow (none : V n) (3-d)).mul
    (IsHomogeneous.rename_isHomogeneous (f:=some) (homogeneousComponent_isHomogeneous d p))
set_option maxHeartbeats 700000 in
theorem quartic_hom (hp : p.totalDegree ≤ 3) : (quartic p u t).IsHomogeneous 4 := by
  apply IsHomogeneous.add
  · exact ((isHomogeneous_X A (none : V n)).mul ((cubic_hom p hp).map u)).C_mul _
  · exact ((isHomogeneous_X_pow (none : V n) 4).sub
      (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X_pow _ _)).C_mul _

set_option maxHeartbeats 700000 in
@[simp] theorem slice_none (c : A) : slice n c (X none) = C c := eval₂Hom_X' _ _ _
set_option maxHeartbeats 700000 in
@[simp] theorem slice_some (c : A) (i : Fin n) : slice n c (X (some i)) = X i :=
    eval₂Hom_X' _ _ _
set_option maxHeartbeats 700000 in
@[simp] theorem slice_C (c x : A) : slice n c (C x) = C x := eval₂Hom_C _ _ _

set_option maxHeartbeats 700000 in
theorem slice_rename (c : A) (q : MvPolynomial (Fin n) k) :
    slice n c (map u (rename some q)) = map u q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂,map_add]
  | mul_X _ i h => simp [map_mul,h]

set_option maxHeartbeats 700000 in
theorem affine : slice n 1 (quartic p u t) =
    (1 - C t) * map u p + C t * (1 - ∑ i : Fin n, X i ^ 4) := by
  simp only [quartic,cubic,fermat,map_add,map_sub,map_mul,map_sum,map_pow,slice_none,
    slice_some,slice_C,map_X,map_one,slice_rename,one_pow,one_mul]
  rw [← map_sum, sum_homogeneousComponent]

set_option maxHeartbeats 700000 in
theorem infinity : slice n 0 (quartic p u t) =
    -C t * ∑ i : Fin n, X i ^ 4 := by
  simp [quartic,fermat]

set_option maxHeartbeats 700000 in
theorem infinity_ideal (ht : IsUnit t) :
    Ideal.span ({slice n 0 (quartic p u t)} : Set (MvPolynomial (Fin n) A)) =
    Ideal.span ({∑ i : Fin n, X i ^ 4} : Set (MvPolynomial (Fin n) A)) := by
  rw [infinity]
  exact Ideal.span_singleton_mul_left_unit (ht.map C).neg _



end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticGradient
section
section
open MvPolynomial
namespace AstraQuarticPencil
noncomputable section

variable {k A Ω : Type} [CommRing k] [CommRing A] [Field Ω] {n : ℕ}
  (p : MvPolynomial (Fin n) k) (u : k →+* A) (t : A) (φ : R A n →+* Ω)
set_option maxHeartbeats 850000 in
lemma partialSome (j : Fin n) :
    pderiv (some j) (fermat A n) = - (4 * X (some j)^3) := by
  simp only [fermat,map_sub,map_sum,pderiv_pow,pderiv_X_of_ne (show none ≠ some j by simp),
    mul_zero,zero_sub]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    rw [pderiv_X_of_ne (by simp [h]),mul_zero]
  · simp
set_option maxHeartbeats 850000 in
lemma partialNone : pderiv none (fermat A n) = 4 * X none^3 := by
  simp [fermat,pderiv_X]
set_option maxHeartbeats 850000 in
lemma partialSome_val (j : Fin n)
    (h : φ (C t) = 1 ∨ φ (X none) = 0) :
    φ (pderiv (some j) (quartic p u t)) = φ (C t) * -(4 * φ (X (some j))^3) := by
  rw [quartic,map_add,pderiv_C_mul,pderiv_C_mul,pderiv_mul,
    pderiv_X_of_ne (by simp),zero_mul,zero_add,partialSome]
  rcases h with h|h <;> simp [h,map_ofNat]
set_option maxHeartbeats 850000 in
lemma partialNone_val (h : φ (C t) = 1) :
    φ (pderiv none (quartic p u t)) = 4 * φ (X none)^3 := by
  rw [quartic,map_add,pderiv_C_mul,pderiv_C_mul,partialNone]
  simp [h,map_ofNat]
set_option maxHeartbeats 850000 in
lemma zero_fermat (ht : φ (C t) ≠ 0) (h : φ (C t) = 1 ∨ φ (X none) = 0)
    (hz : φ (quartic p u t) = 0) :
    φ (X none)^4 = ∑ i : Fin n, φ (X (some i))^4 := by
  have e : φ (C (1-t)) * (φ (X none) * φ (map u (cubic p))) = 0 := by
    rcases h with h|h <;> simp [h]
  rw [quartic,map_add,map_mul,map_mul,e,zero_add,map_mul,mul_eq_zero] at hz
  have z := hz.resolve_left ht
  simpa only [fermat,map_sub,map_sum,map_pow,sub_eq_zero] using z
set_option maxHeartbeats 850000 in
lemma nonzero_coord (i : V n) (hi : φ (X i) ≠ 0)
    (hf : φ (X none)^4 = ∑ j : Fin n, φ (X (some j))^4) :
    ∃ j : V n, j ≠ i ∧ φ (X j) ≠ 0 := by
  by_contra! h
  cases i with
  | none =>
    apply pow_ne_zero 4 hi
    rw [hf]
    exact Finset.sum_eq_zero fun j _ => by rw [h (some j) (by simp)]; simp
  | some i =>
    rw [h none (by simp),Finset.sum_eq_single i] at hf
    · exact pow_ne_zero 4 hi (by simpa using hf.symm)
    · intro j _ hj
      rw [h (some j) (by simp [hj])]
      simp
    · simp

set_option maxHeartbeats 850000 in
theorem transverse (hn : (2:Ω) ≠ 0) (ht : φ (C t) ≠ 0) (h : φ (C t) = 1 ∨ φ (X none) = 0)
    (hz : φ (quartic p u t) = 0) (i : V n) (hi : φ (X i) ≠ 0) :
    ∃ j : V n, j ≠ i ∧ φ (X j) ≠ 0 ∧ φ (pderiv j (quartic p u t)) ≠ 0 := by
  have h4 : (4:Ω) ≠ 0 := by rw [show (4:Ω) = 2 * 2 by norm_num]; exact mul_ne_zero hn hn
  obtain ⟨j,hj,hv⟩ := nonzero_coord φ i hi (zero_fermat p u t φ ht h hz)
  refine ⟨j,hj,hv,?_⟩
  cases j with
  | none =>
    rw [partialNone_val p u t φ (h.resolve_right hv)]
    exact mul_ne_zero h4 (pow_ne_zero _ hv)
  | some j =>
    rw [partialSome_val p u t φ j h]
    exact mul_ne_zero ht (neg_ne_zero.mpr (mul_ne_zero h4 (pow_ne_zero _ hv)))

set_option maxHeartbeats 850000 in
theorem infinity_transverse (hn : (2:Ω) ≠ 0) (ht : φ (C t) ≠ 0) (h : φ (X none) = 0)
    (hz : φ (quartic p u t) = 0) (i : V n) (hi : φ (X i) ≠ 0) :
    ∃ j : Fin n, some j ≠ i ∧ φ (pderiv (some j) (quartic p u t)) ≠ 0 := by
  obtain ⟨_|j,hj,hv,hd⟩ := transverse p u t φ hn ht (.inr h) hz i hi
  · exact (hv h).elim
  · exact ⟨j,hj,hd⟩


end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticNak
section
section
open MvPolynomial
open scoped Pointwise
namespace AstraQuarticPencil
noncomputable section

variable {k : Type} [Field k] {n : ℕ}
  (p : MvPolynomial (Fin n) k)
set_option maxHeartbeats 850000 in
abbrev q := quartic p Polynomial.C Polynomial.X
set_option maxHeartbeats 850000 in
abbrev J := Ideal.span (Set.range fun i => pderiv i (q p))
set_option maxHeartbeats 850000 in
abbrev D (n : ℕ) := 2*Fintype.card (V n)+1
set_option maxHeartbeats 850000 in
abbrev W (k : Type) [Field k] (n : ℕ) := homogeneousSubmodule (V n) (Polynomial k) (D n)
set_option maxHeartbeats 850000 in
abbrev I (k : Type) [Field k] := Ideal.span ({1-Polynomial.X} : Set (Polynomial k))
set_option maxHeartbeats 850000 in
abbrev N := (J p).restrictScalars (Polynomial k)
set_option maxHeartbeats 850000 in
abbrev Q := N p ⊔ I k • W k n
set_option maxHeartbeats 850000 in
lemma high_exp (m : V n →₀ ℕ) (hm : m.degree = D n) :
    ∃ i, Finsupp.single i 3 ≤ m := by
  by_contra! h
  have b := Finset.sum_le_sum (s:=Finset.univ) (f:=fun i => m i) (g:=fun _ => 2)
    (fun i _ => show m i ≤ 2 from by have hh := mt Finsupp.single_le_iff.mpr (h i); omega)
  rw [← Finsupp.degree_eq_sum,hm,Finset.sum_const,smul_eq_mul,Finset.card_univ] at b
  unfold D at b
  omega

set_option maxHeartbeats 850000 in
lemma gradient_mem (hp : p.totalDegree ≤ 3) (i : V n)
    (r : R (Polynomial k) n) (hr : r.IsHomogeneous (D n - 3)) (hd : 3 ≤ D n) :
    pderiv i (fermat (Polynomial k) n) * r ∈ Q p := by
  let w : R (Polynomial k) n :=
    X none * map Polynomial.C (cubic p) - fermat (Polynomial k) n
  have hw : w.IsHomogeneous 4 :=
    ((isHomogeneous_X _ (none : V n)).mul ((cubic_hom p hp).map Polynomial.C)).sub
    ((isHomogeneous_X_pow (none : V n) 4).sub
      (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X_pow _ _))
  have a : pderiv i (q p) * r ∈ N p :=
    Ideal.mul_mem_right r _ (Ideal.subset_span (Set.mem_range_self i))
  have v : pderiv i w * r ∈ W k n := by
    have h := (hw.pderiv (i:=i)).mul hr
    rw [show 4-1+(D n-3) = D n by omega] at h
    exact h
  have b : (1-Polynomial.X : Polynomial k) • (pderiv i w * r) ∈ I k • W k n :=
    Submodule.smul_mem_smul (Ideal.subset_span rfl) v
  have eq : pderiv i (fermat (Polynomial k) n) * r =
      pderiv i (q p) * r - (1-Polynomial.X : Polynomial k) • (pderiv i w * r) := by
    rw [q, quartic, map_add, pderiv_C_mul, pderiv_C_mul, smul_eq_C_mul]
    dsimp only [w]
    rw [map_sub (pderiv (R:=Polynomial k) i), map_sub C, map_one]
    ring
  rw [eq]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left a) (Submodule.mem_sup_right b)

set_option maxHeartbeats 850000 in
lemma span_lift (hp : p.totalDegree ≤ 3) (hn : (2:k) ≠ 0) :
    W k n ≤ Q p := by
  intro g hg
  rw [← support_sum_monomial_coeff g]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hd : m.degree = D n := by
    by_contra h
    exact mem_support_iff.mp hm (IsHomogeneous.coeff_eq_zero hg h)
  obtain ⟨i,h⟩ := high_exp m hd
  let s := m - Finsupp.single i 3
  have e : Finsupp.single i 3 + s = m := add_tsub_cancel_of_le h
  have ed := congrArg Finsupp.degree e
  rw [map_add,Finsupp.degree_single,hd] at ed
  let r := monomial s (g.coeff m)
  have hr := isHomogeneous_monomial (g.coeff m) (show s.degree = D n - 3 by omega)
  have a := gradient_mem p hp i r hr (by omega)
  have b : (4 : Polynomial k) • ((X i)^3 * r) ∈ Q p := by
    rw [smul_eq_C_mul,← mul_assoc,map_ofNat]
    cases i with
    | none => rwa [partialNone] at a
    | some j =>
      rw [partialSome,neg_mul] at a
      exact (Submodule.neg_mem_iff _).mp a
  have h4 : (4:k) ≠ 0 := by rw [show (4:k) = 2 * 2 by norm_num]; exact mul_ne_zero hn hn
  have c := (Q p).smul_mem (Polynomial.C ((4:k)⁻¹)) b
  rw [smul_smul,← map_ofNat Polynomial.C, ← map_mul, inv_mul_cancel₀ h4, map_one,one_smul] at c
  dsimp only [r] at c
  rwa [X_pow_eq_monomial,monomial_mul_monomial,e,one_mul] at c
set_option maxHeartbeats 850000 in
theorem discriminant (hp : p.totalDegree ≤ 3) (hn : (2:k) ≠ 0) :
    ∃ H : Polynomial k, Polynomial.eval 1 H = 1 ∧ ∀ i : V n,
      C H * X i ^ D n ∈ J p := by
  obtain ⟨H, hH, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg (V n) (Polynomial k) (D n)) le_rfl (span_lift p hp hn)
  refine ⟨H, ?_, fun i => ?_⟩
  · obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hH
    have h' := congrArg (Polynomial.evalRingHom (1:k)) hu
    simpa [sub_eq_zero] using h'
  · apply h
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_,isHomogeneous_X_pow i (D n), (smul_eq_C_mul _ _)⟩


set_option maxHeartbeats 850000 in
theorem chart_shrink (hp : p.totalDegree ≤ 3) (hn : (2:k) ≠ 0) :
    ∃ H : Polynomial k, Polynomial.eval 1 H = 1 ∧
      ∀ {Ω : Type} [Field Ω] (φ : R (Polynomial k) n →+* Ω),
        φ (C H) ≠ 0 → φ (q p) = 0 → ∀ i : V n, φ (X i) ≠ 0 →
        ∃ j : V n, j ≠ i ∧ φ (pderiv j (q p)) ≠ 0 := by
  obtain ⟨H,hH,h⟩ := discriminant p hp hn
  refine ⟨H,hH,?_⟩
  intro Ω _ φ hφ hz i hi
  by_contra! bad
  have hi' : φ (pderiv i (q p)) = 0 := by
    have he := congrArg φ (quartic_hom p Polynomial.C Polynomial.X hp).sum_X_mul_pderiv
    change φ (∑ j, X j * pderiv j (q p)) = φ ((4:ℕ) • q p) at he
    rw [map_sum,map_nsmul,hz,smul_zero,Finset.sum_eq_single i] at he
    · rw [map_mul,mul_eq_zero] at he
      exact he.resolve_left hi
    · intro j _ hj
      rw [map_mul,bad j hj,mul_zero]
    · simp
  have hker : J p ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = i
    · exact hj.symm ▸ hi'
    · exact bad j hj
  have contradiction' := RingHom.mem_ker.mp (hker (h i))
  rw [map_mul,map_pow] at contradiction'
  exact mul_ne_zero hφ (pow_ne_zero _ hi) contradiction'

end
end AstraQuarticPencil

end
end
