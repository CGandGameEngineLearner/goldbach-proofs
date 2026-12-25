import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs.

Port of OAI/NumberTheory/RankCircuits/W/* (plus Over/Embeddings)
from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
to prove Conjectures.Bsd.ShaAvInitialBaseV1.BlockWapiOfPrism.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialBaseV1

section PlaceNormShim
namespace OAI.NumberTheory.RankCircuits
private instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

lemma cp_norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  change ‖(p.val : PadicComplex p.val)‖ = (p.val : ℝ)⁻¹
  have h1 : (p.val : PadicComplex p.val) =
      algebraMap (Padic p.val) (PadicComplex p.val) (p.val : Padic p.val) := by
    simp
  rw [h1, norm_algebraMap, Padic.norm_p, norm_one, mul_one]
end OAI.NumberTheory.RankCircuits
end PlaceNormShim

-- === BEGIN OAI.LinearAlgebra.TensorProduct.Induction ===
section


/-! Tensor product induction with a separate zero case. -/


open scoped TensorProduct

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- An induction principle with separate cases for zero, pure tensors, and sums. -/
theorem inductionWithZero {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (zero : motive 0) (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  classical
  by_cases hz : z = 0
  · exact hz.symm ▸ zero
  · exact TensorProduct.inductionOn z tmul add

end TensorProduct
end
-- === END OAI.LinearAlgebra.TensorProduct.Induction ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Over.Embeddings ===
section




namespace OAI.NumberTheory.RankCircuits.Over

open NumberField Module

variable {K R ι : Type*} [Field K] [NumberField K] [CommRing R]



variable {S : Type*} [CommRing S] [IsGalois ℚ K]

def atColor (f : R →+* S) (v : K →+* S) (σ : Gal(K/ℚ)) : Over K R →+* S :=
  lift f ((v.comp σ.toAlgHom.toRingHom).comp (algebraMap (𝓞 K) K))

omit [IsGalois ℚ K] in
lemma atColor_tmul (f : R →+* S) (v : K →+* S) (σ : Gal(K/ℚ)) (x y) :
    atColor f v σ (TensorProduct.tmul ℤ x y) = f x * v (σ y) :=
  lift_tmul ..


lemma coord_zero_of_colors (f : R →+* S) (v : K →+* S) (x : Over K R)
    (hx : ∀ σ, atColor f v σ x = 0) (i) :
    f (coord (RingOfIntegers.basis K) i x) = 0 := by
  classical
  let d := (integralBasis K).traceDual i
  suffices ∀ y, f (coord (RingOfIntegers.basis K) i y) =
      ∑ σ, atColor f v σ y * v (σ d) by simp [this, hx]
  intro y
  induction y using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h g => simp [h,g, add_mul, Finset.sum_add_distrib]
  | tmul a b =>
    have h := (integralBasis K).traceDual.traceDual_repr_apply
      (algebraMap (𝓞 K) K b) i
    rw [Basis.traceDual_traceDual, integralBasis_repr_apply] at h
    change _ = Algebra.trace ℚ K ((b : K) * d) at h
    have g := trace_eq_sum_automorphisms (K := ℚ) ((b : K) * d)
    rw [← h] at g
    simpa [atColor_tmul, mul_assoc, Finset.mul_sum] using congrArg (fun z => f a * v z) g


omit [IsGalois ℚ K] in
lemma regular_ofL (K : Type*) [Field K] [NumberField K] {a : R} (ha : IsRegular a) :
    IsRegular (ofL K a) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  beta_reduce at h
  exact ext (RingOfIntegers.basis K) fun i => ha.left (by
    beta_reduce
    rw [← coord_ofL_mul, ← coord_ofL_mul, h])

lemma dvd_of_color (f : R →+* S) (v : K →+* S)
    (a : R) (ha : IsRegular a) (hker : ∀ r, a ∣ r ↔ f r = 0)
    (b : Gal(K/ℚ) → Over K R) (hp : ∏ σ, b σ = ofL K a)
    (hb : ∀ σ, atColor f v σ (b σ) = 0) (σ) (x) :
    b σ ∣ x ↔ atColor f v σ x = 0 := by
  classical
  constructor
  · rintro ⟨z,rfl⟩; rw [map_mul, hb, zero_mul]
  intro h
  let c := ∏ τ ∈ Finset.univ.erase σ, b τ
  have e : c * b σ = ofL K a := by
    rw [← hp]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  have h' (τ) : atColor f v τ (c * x) = 0 := by
    rw [map_mul]
    by_cases hne : τ = σ
    · subst τ; rw [h,mul_zero]
    obtain ⟨y,hy⟩ : b τ ∣ c := Finset.dvd_prod_of_mem _ (by simp [hne])
    rw [hy,map_mul,hb,zero_mul,zero_mul]

  obtain ⟨z,hz⟩ : ofL K a ∣ c*x :=
    (ofL_dvd (RingOfIntegers.basis K) ..).mpr fun i =>
      (hker _).mpr (coord_zero_of_colors f v _ h' i)
  have hr : IsRegular (c * b σ) := e.symm ▸ regular_ofL K ha
  rw [← e, mul_assoc] at hz
  exact ⟨z,hr.of_mul_left.left hz⟩

end OAI.NumberTheory.RankCircuits.Over
end
-- === END OAI.NumberTheory.RankCircuits.Over.Embeddings ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Adic ===
section



namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A

lemma q_gt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
lemma q_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := one_pos.trans (q_gt p)
lemma log_pos (p : Nat.Primes) : 0 < log (p.val : ℝ) := Real.log_pos (q_gt p)

lemma regular : IsRegular ((p.val : W p A)) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  apply W.ext; intro i
  exact (p_unit_alg p A).mul_right_inj.mp (by simpa using congrArg (ghost i) h)

omit [WBase A] in
lemma norm_p_mul (x : A) :
    ‖(p.val : A) * x‖ = ((p.val : ℝ))⁻¹ * ‖x‖ := by
  rw [← map_natCast (algebraMap (Cp p) A), ← Algebra.smul_def, norm_smul, cp_norm_p]

lemma norm_ghost_le_of_dvd {x : W p A} {n : ℕ} (h : ((p.val : W p A)) ^ n ∣ x) (i : ℤ) :
    ‖ghost i x‖ ≤ ((p.val : ℝ))⁻¹ ^ n := by
  obtain ⟨y,rfl⟩ := h
  rw [map_mul, map_pow, map_natCast, ← map_natCast (algebraMap (Cp p) A), ← map_pow,
    ← Algebra.smul_def, norm_smul, norm_pow, cp_norm_p]
  exact mul_le_of_le_one_right (by positivity) (norm_ghost_le _ _)

lemma inv_pow_tendsto (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (p.val : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (q_gt p))

lemma separated (x : W p A) (h : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ x) : x = 0 := by
  apply W.ext; intro i
  rw [map_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto' (inv_pow_tendsto p) fun n => norm_ghost_le_of_dvd (h n) i

omit [WBase A] in
private lemma continuous_delta : Continuous (delta p (A := A)) := by
  unfold delta
  refine continuous_pi fun i => ?_
  show Continuous fun x : ℤ → A => (p.val : Cp p)⁻¹ • (x i - x (i + -1)^ p.val)
  fun_prop


private lemma ghost_limit (f : ℕ → W p A)
    (hf : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ f (n+1) - f n) :
    ∃ x : W p A, ∀ i, Tendsto (fun n => ghost i (f n)) atTop (𝓝 (ghost i x)) := by
  have h (i : ℤ) : CauchySeq fun n => ghost i (f n) := by
    apply cauchySeq_of_le_geometric ((p.val : ℝ))⁻¹ 1 (inv_lt_one_of_one_lt₀ (q_gt p))
    intro n
    rw [dist_comm, dist_eq_norm_sub, ← map_sub, one_mul]
    exact norm_ghost_le_of_dvd (hf n) _
  choose x hx using fun i => cauchySeq_tendsto_of_complete (h i)
  have ht : Tendsto (fun n => seq (f n)) atTop (𝓝 x) := by
    simpa only [tendsto_pi_nhds, ← ghost_eq] using hx
  have hv (n : ℕ) : Valid p n x := by
    intro i hi j
    have hd := ((continuous_apply j).comp (continuous_delta (p:=p) (A:=A) |>.iterate i)).norm
    exact le_of_tendsto' ((hd.tendsto x).comp ht) fun m => valid (f m) n i hi j
  exact ⟨mk x hv, by simpa using hx⟩

lemma complete (f : ℕ → W p A)
    (hf : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ f (n+1) - f n) :
    ∃ x, ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ x - f n := by
  obtain ⟨x,hx⟩ := ghost_limit f hf
  refine ⟨x,fun n => ?_⟩
  have hd (m : ℕ) : ((p.val : W p A)) ^ n ∣ f (n+m) - f n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← sub_add_sub_cancel _ (f (n+m))]
      exact dvd_add ((pow_dvd_pow ((p.val : W p A)) (Nat.le_add_right n m)).trans (hf _)) ih
  choose g hg using hd
  obtain ⟨y,hy⟩ := ghost_limit g (by
    intro m
    obtain ⟨a,ha⟩ := hf (n+m)
    refine ⟨a, (regular.pow n).left ?_⟩
    beta_reduce
    rw [mul_sub, ← hg, ← hg, sub_sub_sub_cancel_right,
      ← mul_assoc, ← pow_add]
    exact ha)
  refine ⟨y, ?_⟩
  apply W.ext; intro i
  rw [map_sub, map_mul]
  have ht : Tendsto (fun m => n+m) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id
  apply tendsto_nhds_unique (((hx i).comp ht).sub_const _)
  apply ((hy i).const_mul (ghost i (((p.val : W p A)) ^ n))).congr'
  filter_upwards with m
  rw [← map_mul, ← hg, map_sub]
  rfl

/-- Lift solution modulo p along a map that contracts on fibers. -/
lemma fixed (F : W p A → W p A)
    (hF : ∀ (x y) (n : ℕ), ((p.val : W p A)) ^ (n+1) ∣ x-y → ((p.val : W p A)) ^ (n+1+1) ∣ F x - F y)
    (x : W p A) (hx : ((p.val : W p A)) ∣ F x - x) :
    ∃ y, F y = y ∧ ((p.val : W p A)) ∣ y - x := by
  have h (n : ℕ) : ((p.val : W p A)) ^ (n+1) ∣ F (F^[n] x) - F^[n] x := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hF _ _ _ ih
  obtain ⟨y,hy⟩ := complete (fun n => F^[n] x) (by
    intro n
    rw [Function.iterate_succ_apply']
    exact (pow_dvd_pow _ n.le_succ).trans (h n))

  refine ⟨y, sub_eq_zero.mp (separated _ ?_), ?_⟩
  · intro n
    refine (pow_dvd_pow _ (Nat.le_add_right n 2)).trans ?_
    have e := hF _ _ _ (hy (n+1))
    have e' := hy (n+1+1)
    rw [Function.iterate_succ_apply'] at e'
    simpa using dvd_sub e e'
  · rw [← sub_add_sub_cancel _ (F x)]
    exact dvd_add (by simpa using hy 1) hx

lemma unit_one_add {x : W p A} (h : ((p.val : W p A)) ∣ x) : IsUnit (1 + x) := by
  obtain ⟨y,e,_⟩ := fixed (fun y => 1 - x*y) (by
    intro a b n hn
    rw [sub_sub_sub_cancel_left, ← mul_sub, ← neg_sub a, pow_succ']
    exact mul_dvd_mul h (dvd_neg.mpr hn))
    1 (by simpa using h)
  exact isUnit_iff_exists_inv.mpr ⟨y, by rw [add_mul, one_mul]; linear_combination -e⟩

lemma D_zero : D (0 : W p A) = 0 := by
  apply seq_inj
  rw [seq_D, map_zero, delta_zero]

lemma D_add (x y : W p A) :
    D (x + y) = D x + D y -
      phi (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : W p A)) := by
  apply seq_inj
  simp [seq_D, delta_add, seq_phi]

lemma D_mul (x y : W p A) :
    D (x * y) = D x * y + phi (-1) x ^ p.val * D y := by
  apply seq_inj
  simp [seq_D, delta_mul, seq_phi]

lemma D_phi (x : W p A) (i : ℤ) :
    D (phi i x) = phi i (D x) := by
  apply seq_inj
  simp only [seq_D, seq_phi, delta_shift]

lemma phi_zero (x : W p A) : phi 0 x = x := W.ext fun _ => by simp

lemma phi_phi (x : W p A) (i j : ℤ) : phi i (phi j x) = phi (i+j) x := W.ext fun _ => by simp [add_assoc]

lemma D_p_mul (x : W p A) :
    D (((p.val : W p A)) * x) = x - ((p.val : W p A)) ^ (p.val-1) * phi (-1) x ^ p.val := by
  apply regular.left
  beta_reduce
  rw [D_spec, map_mul, map_natCast, mul_pow, mul_sub, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel p.prop.pos]

lemma IsTeich.iff {x : W p A} :
    IsTeich x ↔ phi (-1) x ^ p.val = x := by
  rw [IsTeich, ← regular.left.eq_iff, mul_zero, D_spec, sub_eq_zero]
  exact eq_comm

lemma IsTeich.ghost {x : W p A} (h : IsTeich x) (i : ℤ) :
    W.ghost (i+1) x = W.ghost i x ^ p.val := by
  simpa using congrArg (W.ghost (i+1)) (iff.mp h).symm

lemma IsTeich.D_mul {x : W p A} (h : IsTeich x) (y : W p A) :
    D (x*y) = x * D y := by
  rw [W.D_mul, iff.mp h, h, zero_mul, zero_add]

lemma IsTeich.phi {x : W p A} (h : IsTeich x) (i : ℤ) : IsTeich (phi i x) := by
  rw [IsTeich, D_phi, h, map_zero]

lemma IsTeich.zero : IsTeich (0 : W p A) := D_zero
lemma IsTeich.one : IsTeich (1 : W p A) := by simp [iff]

lemma IsTeich.mul {x y : W p A} (hx : IsTeich x) (hy : IsTeich y) : IsTeich (x*y) := by
  rw [IsTeich, hx.D_mul, hy, mul_zero]

lemma IsTeich.power {x : W p A} (h : IsTeich x) (n : ℕ) : IsTeich (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma phi_scalar (x : Ainf p) (i : ℤ) :
    phi i (scalar A x) = scalar A (phi i x) := W.ext fun _ => by simp

lemma IsTeich.scalar {x : Ainf p} (h : IsTeich x) : IsTeich (scalar A x) := by
  rw [iff, phi_scalar, ← map_pow, iff.mp h]

private lemma contract (x y : W p A) (n : ℕ) (h : ((p.val : W p A)) ^ (n+1) ∣ x-y) :
    ((p.val : W p A)) ^ (n+1+1) ∣ phi (-1) x ^ p.val - phi (-1) y ^ p.val := by
  rw [← map_pow, ← map_pow, ← map_sub, ← map_natCast (phi (-1) (p:=p) (A:=A)),
    ← map_pow]
  apply map_dvd
  nth_rw 1 [← sub_add_cancel x y]
  apply p.prop.dvd_add_pow_sub_pow_of_dvd
  · exact (pow_dvd_pow _ (show n+1+1 ≤ (n+1)*p.val by
      nlinarith [p.prop.two_le])).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h _)
  · rw [pow_succ']; exact mul_dvd_mul_left _ h

private lemma exists_head (x : W p A) : ∃ y, IsTeich y ∧ ((p.val : W p A)) ∣ x - y := by
  obtain ⟨y,e,h⟩ := fixed _ contract x
    (dvd_sub_comm.mpr (by rw [← D_spec]; simp))
  exact ⟨y, IsTeich.iff.mpr e, dvd_sub_comm.mpr h⟩

def head (x : W p A) := (exists_head x).choose

lemma head_teich (x : W p A) : IsTeich (head x) := (exists_head x).choose_spec.1

lemma head_dvd (x : W p A) : ((p.val : W p A)) ∣ x - head x := (exists_head x).choose_spec.2

lemma IsTeich.eq {x y : W p A} (hx : IsTeich x) (hy : IsTeich y)
    (h : ((p.val : W p A)) ∣ x-y) : x = y := by
  apply sub_eq_zero.mp (separated _ ?_)
  rintro (_|n)
  · simp
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [iff.mp hx, iff.mp hy] using contract _ _ _ ih

lemma head_eq {x y : W p A} (hy : IsTeich y) (h : ((p.val : W p A)) ∣ x-y) : head x = y :=
  (head_teich x).eq hy ((sub_add_sub_cancel _ x _) ▸
    dvd_add (dvd_sub_comm.mpr (head_dvd _)) h)

lemma IsTeich.head {x : W p A} (h : IsTeich x) : W.head x = x := head_eq h (by simp)

lemma head_zero : head (0 : W p A) = 0 := IsTeich.zero.head
lemma head_one : head (1 : W p A) = 1 := IsTeich.one.head

lemma head_mul (x y : W p A) : head (x*y) = head x * head y := by
  apply head_eq ((head_teich x).mul (head_teich y))
  rw [← sub_add_sub_cancel _ (x * head y), ← mul_sub, ← sub_mul]
  exact dvd_add (dvd_mul_of_dvd_right (head_dvd _) _) (dvd_mul_of_dvd_left (head_dvd _) _)

lemma head_eq_zero {x : W p A} : head x = 0 ↔ ((p.val : W p A)) ∣ x := by
  constructor
  · intro h
    simpa [h] using head_dvd x
  · exact fun h => head_eq .zero (by simpa)

lemma head_phi (i) (x : W p A) : head (phi i x) = phi i (head x) :=
  head_eq ((head_teich x).phi i) (by simpa using map_dvd (phi i) (head_dvd x))

lemma ghost_head_le (x : W p A) (i) :
    ‖ghost i x - ghost i (head x)‖ ≤ ((p.val : ℝ))⁻¹ := by
  rw [← map_sub]
  simpa using norm_ghost_le_of_dvd (n:=1) (x:=x-head x) (by simpa using head_dvd x) i

lemma IsTeich.eq_zero_of_ghost {x : W p A} (h : IsTeich x) (i : ℤ) (hi : W.ghost i x = 0) :
    x = 0 := by
  apply W.ext; intro j
  rw [map_zero]
  induction j using (Int.inductionOn' (b:=i)) with
  | zero => exact hi
  | succ j _ e => rw [h.ghost, e, zero_pow p.prop.ne_zero]
  | pred j _ e =>
    have h' := congrArg norm (h.ghost (j-1))
    rw [sub_add_cancel, e, norm_zero, WBase.norm_pow _ _ p.prop.ne_zero] at h'
    simpa [p.prop.ne_zero] using h'.symm

lemma teich_div {t : Ainf p} {x : W p A} (ht : IsTeich t) (hx : IsTeich x)
    (h : ‖ghost 0 x‖ ≤ ‖ghost 0 t‖) :
    ∃ y, IsTeich y ∧ x = scalar A t * y := by
  by_cases ht0 : t = 0
  · exact ⟨0,.zero, by rw [mul_zero]; exact hx.eq_zero_of_ghost 0 (by simpa [ht0] using h)⟩

  have hne i : ghost i t ≠ 0 := fun h => ht0 (ht.eq_zero_of_ghost i h)
  obtain ⟨y,hy,e⟩ := Teich_exists_of_seq (p:=p)
    (fun i => (ghost i t)⁻¹ • ghost i x)
    (by intro i; rw [ht.ghost, hx.ghost, ← inv_pow, smul_pow])
    (by rw [norm_smul, norm_inv]; exact (inv_mul_le_one₀ (norm_pos_iff.mpr (hne _))).mpr h)
  refine ⟨y,hy,?_⟩
  apply W.ext; intro i
  rw [map_mul, ghost_scalar, ← Algebra.smul_def, ghost_eq i y, e]
  exact (smul_inv_smul₀ (hne i) _).symm

end OAI.NumberTheory.RankCircuits.W
end
-- === END OAI.NumberTheory.RankCircuits.W.Adic ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Depth ===
section



namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A

/-- Tilt valuation at least h in the first digit. -/
def High (h : ℝ) (x : W p A) : Prop := ‖ghost 0 (head x)‖ ≤ exp (-h)

lemma qpow_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j := zpow_pos (q_pos p) _

lemma exists_bound (p : Nat.Primes) (h : ℝ) :
    ∃ j : ℤ, (p.val : ℝ)^j * h ≤ log p.val := by
  have ht := (inv_pow_tendsto p).mul_const h
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (log_pos p))).exists
  use -(n:ℤ)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn.le

variable {x y : W p A} {k : ℕ} {h g : ℝ}


private lemma slope_step (p : Nat.Primes) (h : ℝ) (j : ℤ) :
    exp (-((p.val : ℝ)^(j+1)*h)) = exp (-((p.val : ℝ)^j*h)) ^ p.val := by
  rw [← exp_nat_mul, zpow_add_one₀ (q_pos p).ne']
  congr 1
  ring

lemma IsTeich.ghost_norm (hx : IsTeich x)
    (hh : ‖W.ghost 0 x‖ = exp (-h)) (j : ℤ) :
    ‖W.ghost j x‖ = exp (-(((p.val : ℝ))^j*h)) := by
  induction j using Int.induction_on with
  | zero => simpa
  | succ i ih => rw [hx.ghost, WBase.norm_pow _ _ p.prop.ne_zero, ih, slope_step]
  | pred i ih =>
    apply pow_left_inj₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero |>.mp
    rw [← slope_step, ← WBase.norm_pow _ _ p.prop.ne_zero, ← hx.ghost, sub_add_cancel]
    exact ih

lemma high_shift (j : ℤ) :
    High h x ↔ ‖ghost j (head x)‖ ≤ exp (-(((p.val : ℝ))^j*h)) := by
  have step (i : ℤ) :
      (‖ghost (i+1) (head x)‖ ≤ exp (-(((p.val : ℝ))^(i+1)*h))) ↔
      ‖ghost i (head x)‖ ≤ exp (-(((p.val : ℝ))^i*h)) := by
    rw [(head_teich x).ghost, WBase.norm_pow _ _ p.prop.ne_zero, slope_step]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero
  induction j using Int.induction_on with
  | zero => simp [High]
  | succ i ih => rwa [step]
  | pred i ih => rwa [← step, sub_add_cancel]


lemma high_ghost {j : ℤ} (hj : ((p.val : ℝ))^j*h ≤ log ((p.val : ℝ))) :
    High h x ↔ ‖ghost j x‖ ≤ exp (-(((p.val : ℝ))^j*h)) := by
  rw [high_shift j]
  have h' : ((p.val : ℝ))⁻¹ ≤ exp (-(((p.val : ℝ))^j*h)) := by
    simpa [exp_neg, exp_log (q_pos p)] using (exp_le_exp.mpr (neg_le_neg hj))
  have d := (ghost_head_le x j).trans h'
  constructor
  · intro hh
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)
  · intro hh
    rw [norm_sub_rev] at d
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)

lemma High.add (hx : High h x) (hy : High h y) : High h (x+y) := by
  obtain ⟨j,hj⟩ := exists_bound p h
  rw [high_ghost hj] at *
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma High.mul (hx : High h x) (hy : High g y) : High (h+g) (x*y) := by
  rw [High, head_mul, map_mul, neg_add, exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le)

lemma High.mono (hx : High h x) (hle : g ≤ h) : High g x :=
  hx.trans (exp_le_exp.mpr (neg_le_neg hle))

lemma deep_iff :
    Deep k h x ↔ ∀ i < k, High h (D^[i] x) := by
  constructor
  · intro hx i hi
    obtain ⟨j,hj⟩ := exists_bound p h
    exact (high_ghost hj).mpr (hx i hi j hj)
  · exact fun hx i hi _ hj => (high_ghost hj).mp (hx i hi)


lemma deep_succ :
    Deep (k+1) h x ↔ High h x ∧ Deep k h (D x) := by
  simp only [deep_iff]
  constructor
  · exact fun hx => ⟨hx 0 (Nat.zero_lt_succ _), fun i hi => hx (i+1) (by omega)⟩
  · rintro ⟨a,b⟩ (_|i) hi
    · exact a
    · exact b i (by omega)

lemma deep_ghost {j : ℤ} (hj : ((p.val : ℝ))^j*h ≤ log ((p.val : ℝ))) :
    Deep k h x ↔ ∀ i < k, ‖ghost j (D^[i] x)‖ ≤ exp (-(((p.val : ℝ))^j*h)) := by
  simp only [deep_iff, high_ghost hj]

lemma deep_empty : Deep 0 h x := by simp [deep_iff]

lemma Deep.shorten (hx : Deep k h x) {m} (hm : m ≤ k) : Deep m h x :=
  fun i hi => hx i (lt_of_lt_of_le hi hm)

lemma Deep.prev (hx : Deep (k+1) h x) : Deep k h x := hx.shorten k.le_succ

lemma Deep.mono (hx : Deep k h x) (hle : g ≤ h) : Deep k g x :=
  deep_iff.mpr fun i hi => (deep_iff.mp hx i hi).mono hle

lemma deep_nonpos (hle : h ≤ 0) : Deep k h x :=
  deep_iff.mpr fun _ _ => (norm_ghost_le ..).trans
    (one_le_exp_iff.mpr (neg_nonneg.mpr hle))

lemma deep_closed : IsClosed {g | Deep k g x} := by
  simp only [deep_iff, High, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)


lemma deep_of_lt (hx : ∀ g < h, Deep k g x) : Deep k h x :=
  deep_closed.mem_of_tendsto (f := id) (b := 𝓝[<] h) nhdsWithin_le_nhds
    (mem_of_superset self_mem_nhdsWithin fun _ => hx _)

lemma deep_phi (j : ℤ) :
    Deep k (((p.val : ℝ))^j*h) (phi j x) ↔ Deep k h x := by
  induction k generalizing x with
  | zero => simp [deep_empty]
  | succ k ih =>
    rw [deep_succ, deep_succ, D_phi, ih, High, head_phi, ghost_phi, zero_add,
      ← high_shift]

lemma deep_zero : Deep k h (0 : W p A) := by
  induction k with
  | zero => exact deep_empty
  | succ k ih =>
    rw [deep_succ, D_zero]
    exact ⟨by simp [High, head_zero, (exp_pos _).le], ih⟩

/-- Basic closure of a family of tilted-depth predicates. -/
structure Filtered (F : ℝ → W p A → Prop) : Prop where
  zero (h : ℝ) : F h 0
  int (n : ℤ) : F 0 n
  add {h : ℝ} {x y : W p A} : F h x → F h y → F h (x+y)
  mul {h g : ℝ} {x y : W p A} : F h x → F g y → F (h+g) (x*y)
  phi {h : ℝ} {x : W p A} (j : ℤ) : F h x → F (((p.val : ℝ))^j*h) (phi j x)

namespace Filtered
variable {F : ℝ → W p A → Prop} (f : Filtered F)
include f
lemma neg (hx : F h x) : F h (-x) := by simpa using f.mul (f.int (-1)) hx
lemma sub (hx : F h x) (hy : F h y) : F h (x-y) :=
  sub_eq_add_neg x y ▸ f.add hx (f.neg hy)


lemma sum {ι : Type*} {s : Finset ι} {z : ι → W p A} (hz : ∀ i ∈ s, F h (z i)) :
    F h (∑ i ∈ s, z i) :=
  Finset.sum_induction z _ (fun _ _ => f.add) (f.zero _) hz

lemma pow (hx : F h x) (n : ℕ) : F (n*h) (x^n) := by
  induction n with
  | zero => simpa using f.int 1
  | succ n ih => simpa [pow_succ,add_mul] using f.mul ih hx

lemma down {z} (hz : F (((p.val : ℝ))*h) z) : F h (W.phi (-1) z) := by
  simpa [inv_mul_cancel_left₀ (q_pos p).ne'] using f.phi (-1) hz

lemma error_add (hx : F h x) (hy : F h y) :
    F h (D x + D y - D (x+y)) := by
  rw [D_add, sub_sub_cancel]
  apply f.down
  apply f.sum
  intro i hi
  have hz (n : ℕ) : F 0 n := by simpa using f.int n
  have hm := f.mul (f.pow hx i) (f.pow hy (p.val-i))
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le] at hm
  exact add_zero (((p.val : ℝ))*h) ▸ f.mul hm (hz _)

end Filtered


lemma deep_filtered (k : ℕ) : Filtered (Deep k (p:=p) (A:=A)) := by
  induction k with
  | zero => constructor <;> intros <;> exact deep_empty
  | succ k f =>
    refine ⟨fun _ => deep_zero, fun _ => deep_nonpos le_rfl, ?_, ?_, fun _ => (deep_phi _).mpr⟩
    · intro h x y hx hy
      obtain ⟨hx₀,hx'⟩ := deep_succ.mp hx
      obtain ⟨hy₀,hy'⟩ := deep_succ.mp hy
      refine deep_succ.mpr ⟨hx₀.add hy₀, ?_⟩
      simpa using f.sub (f.add hx' hy') (f.error_add hx.prev hy.prev)
    · intro h g x y hx hy
      obtain ⟨hx₀,hx'⟩ := deep_succ.mp hx
      obtain ⟨hy₀,hy'⟩ := deep_succ.mp hy
      refine deep_succ.mpr ⟨hx₀.mul hy₀, ?_⟩
      rw [D_mul, ← map_pow]
      exact f.add (f.mul hx' hy.prev) (f.mul (f.down (f.pow hx.prev p.val)) hy')

lemma Deep.add (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x+y) :=
  (deep_filtered k).add hx hy
lemma Deep.neg (hx : Deep k h x) : Deep k h (-x) := (deep_filtered k).neg hx
lemma Deep.sub (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x-y) :=
  (deep_filtered k).sub hx hy
lemma Deep.mul (hx : Deep k h x) (hy : Deep k g y) : Deep k (h+g) (x*y) :=
  (deep_filtered k).mul hx hy


lemma Deep.mul_right (hx : Deep k h x) (y) : Deep k h (x*y) := by
  simpa using hx.mul (deep_nonpos (x:=y) le_rfl)

lemma Deep.mul_left (hx : Deep k h x) (y) : Deep k h (y*x) :=
  mul_comm x y ▸ hx.mul_right y

lemma Deep.of_dvd (hx : Deep k h x) (hxy : x ∣ y) : Deep k h y := by
  obtain ⟨z,rfl⟩ := hxy
  exact hx.mul_right z

lemma deep_p_mul : Deep (k+1) h (((p.val : W p A))*x) ↔ Deep k h x := by
  have step {n} (hx : Deep n h x) : Deep n h (phi (-1) x ^ p.val) := by
    rw [← map_pow]
    exact (deep_filtered n).down ((deep_filtered n).pow hx _)
  have aux {x : W p A} {n} (hx : Deep n h x) : Deep (n+1) h (((p.val : W p A))*x) := by
    refine deep_succ.mpr ⟨?_, ?_⟩
    · rw [High, head_eq_zero.mpr (dvd_mul_right ..), map_zero, norm_zero]; positivity
    rw [D_p_mul, ← map_pow]
    exact hx.sub (((deep_filtered n).down ((deep_filtered n).pow hx _)).mul_left _)
  refine ⟨?_,aux⟩
  induction k with
  | zero => exact fun _ => deep_empty
  | succ k ih =>
    intro hx
    have hy := deep_succ.mp hx |>.2
    rw [D_p_mul] at hy
    obtain ⟨r,hr⟩ : ((p.val : W p A)) ∣ ((p.val : W p A)) ^ (p.val-1) :=
      dvd_pow_self _ (by have := p.prop.two_le; omega)
    rw [hr, mul_assoc] at hy
    simpa using hy.add (aux ((step (ih hx.prev)).mul_left r))


lemma deep_of_p_pow_dvd (hx : ((p.val : W p A))^k ∣ x) : Deep k h x := by
  refine Deep.of_dvd ?_ hx
  clear hx
  induction k with
  | zero => exact deep_empty
  | succ k ih => rwa [pow_succ', deep_p_mul]

variable {t : Ainf p}

lemma deep_scalar_mul (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-g)) :
    Deep k h (scalar A t * x) ↔ Deep k (h-g) x := by
  induction k generalizing x with
  | zero => simp [deep_empty]
  | succ k ih =>
    rw [deep_succ, deep_succ, ht.scalar.D_mul, ih]
    apply and_congr _ .rfl
    rw [High, High, head_mul, ht.scalar.head, map_mul, ghost_scalar, ← Algebra.smul_def,
      norm_smul, hh, neg_sub, ← neg_sub_neg h g, exp_sub,
      le_div_iff₀' (exp_pos _)]

lemma deep_teich (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h (scalar A t) := by
  rw [← mul_one (scalar A t), deep_scalar_mul ht hh]
  exact deep_nonpos (by simp)

lemma deep_factor (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) (hx : Deep k h x) :
    ∃ z w, x = scalar A t * z + ((p.val : W p A)) ^ k * w := by
  induction k generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ k ih =>
    obtain ⟨u,_,hu⟩ := teich_div ht (head_teich x) (hh.symm ▸ (deep_succ.mp hx).1)
    obtain ⟨y,hy⟩ := head_dvd x
    rw [hu] at hy

    have dy : Deep k h y := by
      rw [← deep_p_mul, ← hy]
      exact hx.sub ((deep_teich ht hh).mul_right u)
    obtain ⟨z,w,e⟩ := ih dy
    refine ⟨u + ((p.val : W p A))*z, w, ?_⟩
    rw [pow_succ']
    rw [e] at hy
    linear_combination hy

lemma deep_ideal (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h x ↔ x ∈ Ideal.span {scalar A t, ((p.val : W p A)) ^ k} := by
  rw [Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨z,w,e⟩ := deep_factor ht hh h
    exact ⟨z,w,by rw [e]; ring⟩
  · rintro ⟨z,w,rfl⟩
    exact ((deep_teich ht hh).mul_left z).add (deep_of_p_pow_dvd (by simp))


lemma exists_teich_between (p : Nat.Primes) {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ c, a < c ∧ c < b ∧ ∃ t : Ainf p, IsTeich t ∧ ‖ghost 0 t‖ = exp (-c) := by
  let q' := (p.val : ℝ)
  have ht := (inv_pow_tendsto p).mul_const (log q')
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
  let j := -(n:ℤ)
  let d := q'^j * log q'
  have hd : 0 < d := mul_pos (qpow_pos p j) (log_pos p)
  have hl : d < b - a := by simpa [d, j, q'] using hn
  let m := ⌊a/d⌋₊ + 1
  have h1 : a < m*d := (div_lt_iff₀ hd).mp (by simpa [m] using Nat.lt_floor_add_one (a/d))
  have h2 : (m-1:ℝ)*d ≤ a := (le_div_iff₀ hd).mp (by
    simpa [m] using Nat.floor_le (div_nonneg ha hd.le))
  obtain ⟨ht,h⟩ := pflat_spec p
  refine ⟨m*d,h1,by linarith, phi j (pflat p)^m, (ht.phi j).power _, ?_⟩
  rw [map_pow, ghost_phi, zero_add, norm_pow,
    show -(m*d) = (m:ℝ) * -d by ring, exp_nat_mul]
  exact congrArg (· ^ m) (ht.ghost_norm (h := log q') (by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]) j)


lemma Deep.apply {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
    (hx : Deep k h x) (f : W p A →+ W p B)
    (hf : ∀ t z, f (scalar A t * z) = scalar B t * f z) :
    Deep k h (f x) := by
  apply deep_of_lt
  intro g hg
  rcases le_total g 0 with hg0|hg0
  · exact deep_nonpos hg0
  obtain ⟨c,hc,hc',t,ht,he⟩ := exists_teich_between p hg0 hg
  obtain ⟨z,w,rfl⟩ := deep_factor ht he (hx.mono hc'.le)
  rw [map_add, hf, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, Nat.cast_pow]
  exact (((deep_teich ht he).mul_right _).add (deep_of_p_pow_dvd (dvd_mul_right ..))).mono hc.le

end OAI.NumberTheory.RankCircuits.W
end
-- === END OAI.NumberTheory.RankCircuits.W.Depth ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Xi ===
section



namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A


lemma head_congr {x y : W p A} (h : ((p.val : W p A)) ∣ x-y) : head x = head y :=
  head_eq (head_teich y) ((sub_add_sub_cancel x y (head y)) ▸ dvd_add h (head_dvd y))

lemma head_scalar (t : Ainf p) : head (scalar A t) = scalar A (head t) :=
  head_eq (head_teich t).scalar (by simpa using map_dvd (scalar A) (head_dvd t))

lemma ghost_head_unit (t : Ainf p) (i) :
    ‖ghost i t‖ = 1 ↔ ‖ghost i (head t)‖ = 1 := by
  have d := lt_of_le_of_lt (ghost_head_le t i) (inv_lt_one_of_one_lt₀ (q_gt p))
  constructor
  · intro h
    by_contra! h'
    have := IsUltrametricDist.norm_add_le_max (ghost i t - ghost i (head t)) (ghost i (head t))
    rw [sub_add_cancel, h] at this
    exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))
  · intro h
    by_contra! h'
    rw [norm_sub_rev] at d
    have := IsUltrametricDist.norm_add_le_max (ghost i (head t) - ghost i t) (ghost i t)
    rw [sub_add_cancel, h] at this
    exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))


private lemma unit_ghost_zero (t : Ainf p) (h : ‖ghost 0 t‖ = 1) : IsUnit t := by
  rw [ghost_head_unit] at h
  obtain ⟨y,_,e⟩ := teich_div (head_teich t) (x := (1 : Ainf p)) .one (by simp [h])
  rw [scalar_self] at e
  have u : IsUnit (t*y) := by
    have h' : t*y = 1 + (t-head t)*y := by rw [e]; ring
    rw [h']
    exact unit_one_add (dvd_mul_of_dvd_left (head_dvd _) _)
  exact isUnit_of_mul_isUnit_left u

lemma unit_ghost (t : Ainf p) (i) : IsUnit t ↔ ‖ghost i t‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
    refine le_antisymm (norm_ghost_le _ _) ?_
    calc
      _ = ‖ghost i t‖ * ‖ghost i y‖ := by rw [← norm_mul, ← map_mul,e,map_one,norm_one]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (norm_ghost_le ..)
  · intro h
    simpa using (unit_ghost_zero (phi i t) (by simpa)).map (phi i).symm


lemma scalar_cancel_p (t : Ainf p) (ht : head t ≠ 0) (x : W p A)
    (n : ℕ) (h : ((p.val : W p A))^n ∣ scalar A t * x) : ((p.val : W p A))^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hx := head_eq_zero.mpr ((dvd_pow_self _ n.succ_ne_zero).trans h)
    rw [head_mul, head_scalar] at hx
    have hxg := congrArg (ghost 0) hx
    rw [map_mul, ghost_scalar, map_zero] at hxg
    have hu : IsUnit (ghost 0 (head t)) :=
      isUnit_iff_ne_zero.mpr (fun h => ht ((head_teich _).eq_zero_of_ghost 0 h))
    obtain ⟨y,rfl⟩ := head_eq_zero.mp ((head_teich x).eq_zero_of_ghost 0
      ((hu.map (algebraMap _ A)).mul_right_inj.mp (by rw [hxg,mul_zero])))
    obtain ⟨z,e⟩ := h
    rw [mul_left_comm, pow_succ', mul_assoc] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨z,regular.left e⟩)

lemma scalar_regular_head (t : Ainf p) (ht : head t ≠ 0) : IsRegular (scalar A t) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  apply sub_eq_zero.mp
  beta_reduce at h
  exact separated _ fun n => scalar_cancel_p t ht _ _ (by simp [mul_sub,h])


private lemma peel (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : ((p.val : ℝ))⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) (hx : ghost 0 x = 0) :
    ∃ y z, ghost 0 z = 0 ∧ x = scalar A t * y + ((p.val : W p A))*z := by
  have h : ‖ghost 0 (head x)‖ ≤ ((p.val : ℝ))⁻¹ := by simpa [hx] using ghost_head_le x 0
  obtain ⟨y,_,he⟩ := teich_div (head_teich t) (head_teich x) (h.trans hne)
  have d : ((p.val : W p A)) ∣ scalar A (head t) - scalar A t := by
    rw [← map_sub, ← map_natCast (scalar A)]
    exact map_dvd _ (dvd_sub_comm.mpr (head_dvd _))
  obtain ⟨z,hz⟩ : ((p.val : W p A)) ∣ x - scalar A t * y := by
    rw [← sub_add_sub_cancel _ (head x)]
    apply dvd_add (head_dvd _)
    rw [he, ← sub_mul]
    exact dvd_mul_of_dvd_left d _
  refine ⟨y,z,?_,sub_eq_iff_eq_add'.mp hz⟩
  apply (p_unit_alg p A).mul_right_inj.mp
  simpa [hx,ht] using congrArg (ghost 0) hz.symm


lemma generator_zero (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : ((p.val : ℝ))⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost 0 x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩; simp [ht]
  intro hx
  have hn : head t ≠ 0 := by
    intro e
    simp [e] at hne
    exact p.prop.ne_zero hne
  have approx (n : ℕ) : ∃ y, ((p.val : W p A))^n ∣ x - scalar A t * y := by
    induction n generalizing x with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨y,z,hz,rfl⟩ := peel t ht hne x hx
      obtain ⟨w,a,ha⟩ := ih z hz
      exact ⟨y+((p.val : W p A))*w,a, by rw [pow_succ]; linear_combination ((p.val : W p A))*ha⟩
  choose f hf using approx
  obtain ⟨y,hy⟩ := complete f (by
    intro n
    apply scalar_cancel_p t hn
    rw [mul_sub]
    simpa using dvd_sub (hf n) ((pow_dvd_pow ((p.val : W p A)) n.le_succ).trans (hf (n+1))))
  refine ⟨y, sub_eq_zero.mp (separated _ fun n => ?_)⟩
  rw [← sub_add_sub_cancel _ (scalar A t * f n)]
  refine dvd_add (hf n) ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_sub_comm.mpr (hy n)) _


lemma generator (j : ℤ) (t : Ainf p) (ht : ghost j t = 0)
    (hne : ((p.val : ℝ))⁻¹ ≤ ‖ghost j (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost j x = 0 := by
  have h := generator_zero (phi j t) (by simpa) (by simpa [head_phi]) (phi j x)
  rw [← phi_scalar, ghost_phi, zero_add] at h
  rw [← h]
  exact ⟨map_dvd _, fun h' => by simpa using map_dvd (phi j).symm h'⟩

lemma xi_ghost_zero (p : Nat.Primes) : ghost 0 (xi p) = 0 := by
  simp [xi, (pflat_spec p).2]

lemma head_neg_xi (p : Nat.Primes) : head (-xi p) = pflat p :=
  head_eq (pflat_spec p).1 (by simp [xi])

lemma xi_regular : IsRegular (scalar A (xi p)) := by
  apply scalar_regular_head
  intro h
  have : pflat p = 0 := by rwa [← head_neg_xi, head_eq_zero, dvd_neg, ← head_eq_zero]
  have h' := (pflat_spec p).2
  rw [this, map_zero] at h'
  exact (p_unit p).ne_zero h'.symm

lemma xi_dvd (x : W p A) : scalar A (xi p) ∣ x ↔ ghost 0 x = 0 := by
  rw [← neg_dvd, ← map_neg]
  exact generator_zero _ (by simp [xi_ghost_zero])
    (by rw [head_neg_xi, (pflat_spec p).2, cp_norm_p]) x


lemma xi_ghost_ne {j : ℤ} (hj : j ≠ 0) : ghost j (xi p) ≠ 0 := by
  obtain ⟨ht,h⟩ := pflat_spec p
  have hh : ‖ghost 0 (pflat p)‖ = exp (-log ((p.val : ℝ))) := by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]
  intro he
  rw [xi, map_sub, map_natCast, sub_eq_zero] at he
  have hhj := ht.ghost_norm hh j
  rw [h, he, hhj, exp_eq_exp, neg_inj] at hh
  have e : ((p.val : ℝ))^j = ((p.val : ℝ))^(0:ℤ) :=
    mul_right_cancel₀ (log_pos p).ne' (by simpa)
  exact hj ((zpow_right_strictMono₀ (q_gt p)).injective e)

end OAI.NumberTheory.RankCircuits.W
end
-- === END OAI.NumberTheory.RankCircuits.W.Xi ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Branch ===
section



namespace OAI.NumberTheory.RankCircuits

open NumberField

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A] {K : Type} [Field K] [NumberField K]

namespace WPrism

variable {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma ζ_u (j : Shift J) : ‖P.ζ j P.u‖ = Real.exp (-((p.val : ℝ)^j.val * P.μ)) :=
  P.teich.ghost_norm P.teich_norm _

lemma ζ_Xi (j : Shift J) : P.ζ j (P.Xi j) = 0 := by
  have hd : P.β (j,1) ∣ Over.ofL K (P.Xi j) :=
    (P.prod_beta j) ▸ Finset.dvd_prod_of_mem (fun σ => P.β (j,σ)) (Finset.mem_univ _)
  rwa [P.beta_dvd, PrismRaw.eval_ofL] at hd

private lemma Xi_head (j : Shift J) :
    ‖W.ghost j.val (W.head (-P.map (P.Xi j)))‖ = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,b,ha,hb,e⟩ := P.Xi_eq j
  have h : (p.val : Ainf p) ∣ (-P.map (P.Xi j)) - (P.map P.u ^ P.e j * P.map b) := by
    rw [e,map_sub,map_mul,map_mul,map_pow,map_natCast]
    exact ⟨-P.map a, by ring⟩


  have hb' := (W.ghost_head_unit _ j.val).mp
    ((W.unit_ghost _ _).mp (hb.map P.map))
  rw [W.head_congr h, W.head_mul, (P.teich.power _).head,
    map_mul, map_pow, norm_mul, norm_pow, hb', mul_one, P.teich.ghost_norm P.teich_norm,
    ← Real.exp_nat_mul, mul_neg, mul_left_comm _ _ P.μ, P.e_mul,
    ← mul_assoc, zpow_neg, mul_inv_cancel₀ (W.qpow_pos _ _).ne', one_mul,
    Real.exp_neg, Real.exp_log (W.q_pos p)]

variable (A) in
def wmap : P.R →+* W p A := (W.scalar A).comp P.map

lemma Xi_regular (j : Shift J) : IsRegular (P.wmap A (P.Xi j)) := by
  apply W.scalar_regular_head
  intro h
  have he : W.head (-P.map (P.Xi j)) = 0 := by
    rwa [W.head_eq_zero, dvd_neg, ← W.head_eq_zero]
  exact (inv_pos.mpr (W.q_pos p)).ne (by simpa [he] using P.Xi_head j)

lemma Xi_dvd (j : Shift J) (x : W p A) :
    P.wmap A (P.Xi j) ∣ x ↔ W.ghost j.val x = 0 := by
  rw [wmap,RingHom.comp_apply,← neg_dvd,← map_neg]
  refine W.generator _ _ ?_ (P.Xi_head j).ge _
  rw [map_neg, neg_eq_zero]
  exact P.ζ_Xi j

variable (A) in
def overMap : P.T →+* Over K (W p A) := Over.map (P.wmap A)


def color (v : FinEmb K p) (i : Node K J) : FinEmb K p :=
  PrismRaw.changeColor v i.2

lemma color_eval (i : Node K J) (x : P.T) :
    W.branchEval (color v i) i.1.val (P.overMap A x) =
      algebraMap (Cp p) A (P.eval i x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y =>
    simp only [overMap, Over.map_tmul, W.branchEval_tmul, PrismRaw.eval, Over.lift_tmul,
      wmap, RingHom.comp_apply, W.ghost_scalar, map_mul]
    rfl
  | _ => simp_all

lemma prod_overMap_beta (j : Shift J) :
    ∏ σ, P.overMap A (P.β (j,σ)) = Over.ofL K (P.wmap A (P.Xi j)) := by
  rw [← map_prod, P.prod_beta, overMap, Over.map_ofL]

lemma overMap_beta_regular (i : Node K J) :
    IsRegular (P.overMap A (P.β i)) := by
  obtain ⟨y,hy⟩ : P.overMap A (P.β i) ∣ Over.ofL K (P.wmap A (P.Xi i.1)) := by
    rw [← P.prod_overMap_beta]
    exact Finset.dvd_prod_of_mem (fun σ => P.overMap A (P.β (i.1,σ))) (Finset.mem_univ i.2)
  exact ((hy ▸ Over.regular_ofL K (P.Xi_regular _)) :
      IsRegular (P.overMap A (P.β i) * y)).of_mul_left


private lemma color_at (i : Node K J) (x : Over K (W p A)) :
    W.branchEval (color v i) i.1.val x =
      Over.atColor (W.ghost i.1.val) ((algebraMap (Cp p) A).comp v) i.2 x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y => rw [W.branchEval_tmul, Over.atColor_tmul]; rfl
  | _ => simp_all

variable [IsGalois ℚ K]

lemma overMap_beta_dvd (i : Node K J) (x : Over K (W p A)) :
    P.overMap A (P.β i) ∣ x ↔ W.branchEval (color v i) i.1.val x = 0 := by
  rw [color_at]
  refine Over.dvd_of_color _ _ _ (P.Xi_regular _) (P.Xi_dvd _)
    _ (P.prod_overMap_beta i.1) ?_ _ _
  intro σ
  rw [← color_at (i.1,σ), P.color_eval, (P.beta_dvd ..).mp (dvd_refl _), map_zero]

lemma branch_eq (i : Node K J) :
    W.branch (color v i) i.1.val = Ideal.span {P.overMap A (P.β i)} := by
  ext
  rw [W.mem_branch, Ideal.mem_span_singleton, P.overMap_beta_dvd]

lemma mem_branch_pow (i : Node K J) (n : ℕ) (x : Over K (W p A)) :
    x ∈ W.branch (color v i) i.1.val ^ n ↔ P.overMap A (P.β i) ^ n ∣ x := by
  rw [P.branch_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]


/-- Cancel scalar not vanishing in branch. -/
lemma beta_cancel (i : Node K J) (t : P.T) (ht : P.eval i t ≠ 0)
    (n : ℕ) (x : Over K (W p A))
    (hx : P.overMap A (P.β i) ^ n ∣ P.overMap A t * x) :
    P.overMap A (P.β i) ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h := (P.overMap_beta_dvd _ _).mp ((dvd_pow_self _ n.succ_ne_zero).trans hx)
    rw [map_mul, P.color_eval] at h
    obtain ⟨y,rfl⟩ := (P.overMap_beta_dvd i x).mpr
      (((isUnit_iff_ne_zero.mpr ht).map (algebraMap _ A)).mul_right_inj.mp (by rw [h,mul_zero]))
    rw [mul_left_comm, pow_succ'] at hx
    obtain ⟨a,ha⟩ := hx
    rw [mul_assoc] at ha
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨a,(P.overMap_beta_regular i).left ha⟩)

/-- Coprimality over the fraction coefficient field shows up here by
a joint-tag test despite potentially badly colliding branch lattices. -/
lemma prod_overMap_beta_dvd (s : Finset (Node K J)) (m : Node K J → ℕ)
    (x : Over K (W p A)) :
    (∏ i ∈ s, P.overMap A (P.β i) ^ m i) ∣ x ↔
      ∀ i ∈ s, P.overMap A (P.β i) ^ m i ∣ x := by
  classical
  constructor
  · exact fun h _ hi => (Finset.dvd_prod_of_mem _ hi).trans h

  · induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      intro h
      obtain ⟨y,rfl⟩ := h i (by simp)
      rw [Finset.prod_insert hi]
      apply mul_dvd_mul_left
      apply ih
      intro k hk
      apply P.beta_cancel k ((P.β i)^m i)
      · have hne : k ≠ i := by rintro rfl; contradiction
        rw [map_pow]
        exact pow_ne_zero _ (P.eval_beta_ne_zero hne)
      · rw [map_pow]
        exact h k (by simp [hk])

end WPrism
end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.W.Branch ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Mesh ===
section



namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set
open scoped Pointwise

section
variable {E : Type} {U V : Set (FloorSpace E)}

lemma HBd.mono (hU : HBd U) (h : V ⊆ U) : HBd V :=
  let ⟨a,b,g⟩ := hU; ⟨a,b,h.trans g⟩

lemma PosBand.mono (hU : PosBand U) (h : V ⊆ U) : PosBand V :=
  let ⟨a,b,ha,g⟩ := hU; ⟨a,b,ha,h.trans g⟩

lemma PosBand.fst_pos (hU : PosBand U) {q} (hq : q ∈ U) : 0 < q.fst :=
  let ⟨_,_,ha,g⟩ := hU; ha.trans (g hq).1

variable [NormedAddCommGroup E]

lemma PosBand.zero_notMem (hU : PosBand U) : 0 ∉ U := fun h => lt_irrefl 0 (hU.fst_pos h)

variable [InnerProductSpace ℝ E]

lemma HBd.smul (hU : HBd U) {t : ℝ} (ht : 0 < t) : HBd (t • U) := by
  obtain ⟨a,b,h⟩ := hU
  refine ⟨t*a,t*b,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨mul_lt_mul_of_pos_left (h hq).1 ht, mul_lt_mul_of_pos_left (h hq).2 ht⟩

end


variable {S : Scene}

namespace Frame
variable (F : Frame S)

def below (a : ℝ) : Set F.M := {q | q.fst < a}
def above (a : ℝ) : Set F.M := {q | a < q.fst}

lemma below_eq (a : ℝ) : F.below a = half F.H a := by ext; rw [mem_half,F.inner_H]; rfl
lemma above_eq (a : ℝ) : F.above a = half (-F.H) (-a) := by ext; rw [mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]; rfl
lemma below_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.below a) :=
  F.below_eq a ▸ isCell_half _ ha
lemma above_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.above a) :=
  F.above_eq a ▸ isCell_half _ (neg_ne_zero.mpr ha)

lemma strip_cell {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCell (strip a b : Set F.M) := (F.above_cell ha).inter (F.below_cell hb)

end Frame

lemma exists_level {a b : ℝ} (h : a < b) : ∃ c ≠ 0, a < c ∧ c < b := by
  obtain ⟨c,hc,hc'⟩ := exists_between h
  by_cases h : c = 0
  · subst c
    obtain ⟨d,g,g'⟩ := exists_between hc
    exact ⟨d,g'.ne,g,g'.trans hc'⟩
  · exact ⟨c,h,hc,hc'⟩

namespace Action
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A) (F : Frame S) {U V : Set F.M} {x y : A}
  {a b ε : ℝ}


lemma e_subset (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V) (x) :
    p.e F U (p.e F V x) = p.e F U x := by rw [p.inter F hU hV, inter_eq_left.mpr h]

lemma support_mono (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V)
    (hx : p.e F U x = x) : p.e F V x = x := by
  rw [← hx,p.inter F hV hU,inter_eq_right.mpr h]

lemma project_support (hU : IsCell U) (hV : IsCell V) (hx : p.e F U x = x) :
    p.e F U (p.e F V x) = p.e F V x := by
  rw [p.inter F hU hV, inter_comm, ← p.inter F hV hU, hx]

lemma hcut (hU : IsCell U) (ha : a ≠ 0) (x) :
    p.e F (U ∩ F.below a) x + p.e F (U ∩ F.above a) x = p.e F U x := by
  rw [F.above_eq,F.below_eq]
  exact p.cut F ⟨hU,F.H_ne_zero,fun _ => ha⟩ x

lemma hsplit (ha : a ≠ 0) (x) : p.e F (F.below a) x + p.e F (F.above a) x = x := by
  simpa [p.univ] using p.hcut F IsCell.univ ha x

/-- Nonnegative horizontal support. -/
def Forward (x : A) : Prop := ∀ a < 0, p.e F (F.above a) x = x

variable {p F}


lemma Forward.add (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x+y) := by
  intro a ha; rw [map_add,hx a ha,hy a ha]

lemma Forward.project (hx : p.Forward F x) (hU : IsCell U) :
    p.Forward F (p.e F U x) :=
  fun a ha => p.project_support F (F.above_cell ha.ne) hU (hx a ha)

lemma Forward.mul (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x*y) := by
  intro a ha
  have g : a/2 < 0 := by linarith
  apply p.mul F (F.above_cell g.ne) (F.above_cell g.ne) (F.above_cell ha.ne)
    _ (hx _ g) (hy _ g)
  rintro _ ⟨q,hq,r,hr,rfl⟩
  change a < q.fst + r.fst
  simpa using add_lt_add (show a/2 < q.fst from hq) (show a/2 < r.fst from hr)

lemma forward_pos (hU : IsCell U) (h : PosBand U) (hx : p.e F U x = x) :
    p.Forward F x :=
  fun _ ha => p.support_mono F hU (F.above_cell ha.ne) (fun _ g => ha.trans (h.fst_pos g)) hx

/-- To compute bounded output of forwarded signals we may truncate. -/
lemma trunc_left (hy : p.Forward F y) (hU : IsCell U) (ha : 0 < a) (h : U ⊆ F.below a)
    (hb : a < b) :
    p.e F U (p.e F (F.below b) x * y) = p.e F U (x*y) := by
  have gd : a-b < 0 := sub_neg.mpr hb

  have gb := (ha.trans hb).ne'
  have eq : p.e F U (p.e F (F.above b) x * y) = 0 := by
    apply p.disjoint_range F hU (F.above_cell ha.ne')
      (disjoint_left.mpr fun q hq => (show q.fst < a from h hq).not_gt)
    apply p.mul F (F.above_cell gb) (F.above_cell gd.ne) (F.above_cell ha.ne')
      _ (p.idempotent F (F.above_cell gb) _) (hy _ gd)
    rintro _ ⟨q,hq,r,hr,rfl⟩
    change a < q.fst + r.fst
    simpa using add_lt_add (show b < q.fst from hq) (show a-b < r.fst from hr)
  conv => rhs; rw [← p.hsplit F gb x,add_mul,map_add,eq,add_zero]

variable (p F)

/-- To prove an additive property on horizontal slab, may check on thin subcells. -/
lemma mesh (hU : IsCell U) (hb : HBd U) (x : A) (hε : 0 < ε)
    (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (thin : ∀ (V : Set F.M), IsCell V → V ⊆ U → V.Nonempty →
      ∀ c : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → P (p.e F V x)) :
    P (p.e F U x) := by
  obtain ⟨a,b,h⟩ := hb
  suffices aux : ∀ (n : ℕ) (V : Set F.M), IsCell V → V ⊆ U →
      ∀ a, V ⊆ strip a b → b-a < (n:ℝ)*ε → P (p.e F V x) by
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ε)
    exact aux n U hU Subset.rfl a h ((div_lt_iff₀ hε).mp hn)
  intro n
  induction n with
  | zero =>
    intro V _ _ c g h
    push_cast at h
    rw [show V = ∅ from not_nonempty_iff_eq_empty.mp (by
      rintro ⟨q,hq⟩; linarith [(g hq).1,(g hq).2]), p.empty]
    exact P0
  | succ n ih =>
    intro V hV hVU a g h
    obtain ⟨c,hc,c1,c2⟩ := exists_level (show a+ε < a+2*ε by linarith)
    rw [← p.hcut F hV hc]
    apply add
    · rcases (V ∩ F.below c).eq_empty_or_nonempty with e|e
      · rwa [e,p.empty]
      apply thin _ (hV.inter (F.below_cell hc)) (inter_subset_left.trans hVU) e (a+ε)
      rintro q ⟨qv,qc⟩
      rw [abs_lt]
      change q.fst < c at qc
      constructor <;> linarith [(g qv).1]
    · apply ih _ (hV.inter (F.above_cell hc)) (inter_subset_left.trans hVU) c
        (fun _ hq => ⟨hq.2,(g hq.1).2⟩)
      push_cast at h
      linarith

/-- Horizontal convolution mesh lemma. -/
lemma mesh_mul (hx : p.Forward F x) (hy : p.Forward F y)
    (hU : IsCell U) (hb : HBd U) (hε : 0 < ε)
    (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (thin : ∀ (V W : Set F.M), IsCell V → IsCell W → HBd V → HBd W →
      ∀ c d : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → (∀ q ∈ W, |q.fst-d| < ε) →
      (∃ q ∈ U, |q.fst-(c+d)| < ε) → P (p.e F U (p.e F V x * p.e F W y))) :
    P (p.e F U (x*y)) := by
  obtain ⟨a,ha⟩ : ∃ a > 0, U ⊆ F.below a := by
    obtain ⟨_,b,h⟩ := hb
    exact ⟨max (1 : ℝ) b, lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) b),
      fun _ g => (h g).2.trans_le (le_max_right (1 : ℝ) b)⟩
  obtain ⟨ha,h⟩ := ha
  obtain ⟨b,gb⟩ := exists_gt a
  have bh := (ha.trans gb).ne'
  rw [← trunc_left hy hU ha h gb,mul_comm,
    ← trunc_left (hx.project (F.below_cell bh)) hU ha h gb,mul_comm,
    ← hx (-1) (by norm_num),← hy (-1) (by norm_num)]
  have mn : (-1 : ℝ) ≠ 0 := by norm_num
  rw [p.inter F (F.below_cell bh) (F.above_cell mn),p.inter F (F.below_cell bh) (F.above_cell mn),
    inter_comm]
  have hS : HBd (strip (-1) b : Set F.M) := ⟨_,_,Subset.rfl⟩
  have t : 0 < ε/4 := by positivity
  refine p.mesh F (F.strip_cell mn bh) hS x t (fun z =>
    P (p.e F U (z * p.e F (strip (-1) b) y))) (by simpa)
    (by intros; rw [add_mul,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
  intro V hV v _ c hc
  refine p.mesh F (F.strip_cell mn bh) hS y t (fun z =>
    P (p.e F U (p.e F V x * z))) (by simpa)
    (by intros; rw [mul_add,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
  intro W hW w _ d hd
  obtain ⟨l,hl,hl1,hl2⟩ := exists_level (show c+d-ε < c+d-ε/2 by linarith)
  obtain ⟨r,hr,hr1,hr2⟩ := exists_level (show c+d+ε/2 < c+d+ε by linarith)
  by_cases g : Disjoint U (strip l r)
  · have m : V + W ⊆ strip l r := by
      rintro _ ⟨q,hq,s,hs,rfl⟩
      change q.fst + s.fst ∈ Ioo l r
      constructor <;> linarith [abs_lt.mp (hc _ hq),abs_lt.mp (hd _ hs)]
    have hs := F.strip_cell hl hr
    rwa [p.disjoint_range F hU hs g (p.mul F hV hW hs m (p.idempotent F hV x)
      (p.idempotent F hW y))]
  · obtain ⟨q,hq,hs⟩ := not_disjoint_iff.mp g
    have t' : ε/4 < ε := by linarith
    refine thin _ _ hV hW (hS.mono v) (hS.mono w) c d (fun q h => (hc q h).trans t')
      (fun q h => (hd q h).trans t') ⟨q,hq,abs_lt.mpr ?_⟩
    constructor <;> linarith [hs.1,hs.2]

end Action

lemma mul_cont (d : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ ε > 0, ∀ a b : ℝ, |a-b| < ε → |a*d-b*d| < t := by
  have h : 0 < |d| + 1 := by positivity
  refine ⟨t / (|d|+1), by positivity, fun a b g => ?_⟩
  rw [← sub_mul, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)) ((lt_div_iff₀ h).mp g)

end OAI.NumberTheory.RankCircuits.Spectrum
end
-- === END OAI.NumberTheory.RankCircuits.W.Mesh ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Carry ===
section



namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open W Set Filter Topology
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α : Type}
  {w w' : World S p α} {F : Frame S} {U : Set F.M}
  {f : α → Ainf p} {n : ℕ} {e : ℝ}

private def con (r : Cp p) : Word S (Cp p) α := .leaf fun _ => r

private lemma eval_con (w : World S p α) (r) :
    w.x.eval (con r) = algebraMap (Cp p) w.M.A r :=
  w.x.val.commutes r

private lemma pow_word (v : Word S (Cp p) α) (k : ℕ) :
    ∃ z, ∀ w : World S p α, w.x.eval z = w.x.eval v ^ k := by
  induction k with
  | zero => exact ⟨con 1,fun w => by rw [eval_con,map_one,pow_zero]⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨.mul z v,fun w => by rw [Model.Symbol.eval,h,pow_succ]⟩

private abbrev QuotientOf (F : Frame S) (U : Set F.M) (f : α → Ainf p) (n : ℕ)
    (w : World S p α) (y : W p w.M.A) :=
  w.proj F U f = scalar w.M.A (xi p) ^ n * y


private lemma tail_word (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p)
    (n i : ℕ) (j : ℤ) (hj : j < 0) :
    ∃ v, ∀ w y, QuotientOf F U f n w y →
      w.x.eval v = ghost j (D^[i] y) := by
  induction i generalizing j with
  | zero =>
    refine ⟨.mul (con (ghost j (xi p) ^ n)⁻¹)
      (.cut F _ (hu.smul (Model.scale_pos p j)) (.leaf (fun a => ghost j (f a)))), ?_⟩
    intro w y hy
    rw [Model.Symbol.eval,eval_con,Model.Symbol.eval,Model.Symbol.eval,
      ← w.x.ghost_wval,← w.M.ghost_e F hu]
    change _ * ghost j (w.proj F U f) = _
    rw [hy,map_mul,map_pow,ghost_scalar,← map_pow (algebraMap _ _),← mul_assoc,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero n (xi_ghost_ne hj.ne)),map_one,one_mul]
    rfl
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih j hj
    obtain ⟨u,hu⟩ := ih (j + -1) (by omega)
    obtain ⟨z,hz⟩ := pow_word u p.val
    refine ⟨.mul (con (p.val : Cp p)⁻¹) (.add v (.mul (con (-1)) z)), ?_⟩
    intro w y hy
    simp only [Model.Symbol.eval,eval_con,hz,hv _ _ hy,hu _ _ hy,Function.iterate_succ_apply']
    rw [ghost_eq _ (D _),seq_D,ghost_eq,ghost_eq]
    simp [delta,shift,Algebra.smul_def,sub_eq_add_neg]



private lemma telescope (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p)
    (n m i : ℕ) :
    ∃ v, ∀ w y, QuotientOf F U f n w y →
      ‖ghost 0 (D^[i] y) - w.x.eval v‖ ≤ ((p.val : ℝ)⁻¹) ^ m := by
  induction m generalizing i with
  | zero =>
    refine ⟨con 0,fun w y hy => ?_⟩
    rw [eval_con,map_zero,sub_zero,pow_zero]
    exact norm_ghost_le ..
  | succ m ih =>
    obtain ⟨u,hu'⟩ := tail_word F hu f n i (-1) (by decide)
    obtain ⟨z,hz⟩ := pow_word u p.val
    obtain ⟨v,hv⟩ := ih (i+1)
    refine ⟨.add z (.mul (con p.val) v), ?_⟩
    intro w y hy
    have h := congrArg (ghost 0) (D_spec (D^[i] y))
    rw [map_mul,map_natCast,map_sub,map_pow,ghost_phi,zero_add] at h
    rw [Model.Symbol.eval,Model.Symbol.eval,eval_con,map_natCast,hz,hu' _ _ hy,
      ← sub_sub, ← h, ← mul_sub, norm_p_mul, ← Function.iterate_succ_apply' D, pow_succ']
    exact mul_le_mul_of_nonneg_left (hv _ _ hy) (by positivity)


private lemma quotient_support (hu : IsCell U) {y} (hy : QuotientOf F U f n w y) :
    w.M.act.e F U (ghost 0 y) = ghost 0 y := by
  have h : w.M.wact.e F U y = y := by
    apply ((xi_regular (p:=p)).pow n).left
    beta_reduce
    rw [← hy,← map_pow,← w.M.algebraMap_apply,← Algebra.smul_def,← map_smul,
      Algebra.smul_def,w.M.algebraMap_apply,map_pow,← hy]
    exact w.M.wact.idempotent F hu _
  simpa only [w.M.ghost_e F hu,zpow_zero,one_smul] using congrArg (ghost 0) h

private lemma step (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p) (n : ℕ) :
    ∃ v : ℕ → Word S (Cp p) α, ∀ (w : World S p α) (C : ℝ), 1 ≤ C →
      (w.Xi (n+1) F U f ↔ w.Xi n F U f ∧
        ∀ m : ℕ, w.N ((v m).cut F U hu) ≤ C * ((p.val : ℝ)⁻¹) ^ m) := by
  choose v hv using fun m => telescope F hu f n m 0
  refine ⟨v,fun w C hC => ?_⟩
  have approx (m : ℕ) (y) (hy : QuotientOf F U f n w y) :
      ‖ghost 0 y - w.x.eval ((v m).cut F U hu)‖ ≤ C * ((p.val : ℝ)⁻¹) ^ m := by
    rw [← quotient_support hu hy,Model.Symbol.eval,← map_sub]
    exact ((w.M.contraction F hu _).trans (hv m w y hy)).trans (le_mul_of_one_le_left
      (by positivity) hC)

  rw [Xi,pow_succ]
  constructor
  · rintro ⟨z,hz⟩
    rw [mul_assoc] at hz
    refine ⟨⟨_,hz⟩,fun m => ?_⟩
    simpa [xi_ghost_zero,N] using approx m _ hz
  · rintro ⟨⟨y,hy⟩,h⟩
    rw [hy]
    apply mul_dvd_mul_left
    rw [xi_dvd,← norm_le_zero_iff]
    have t := (inv_pow_tendsto p).const_mul C
    rw [mul_zero] at t
    apply ge_of_tendsto' t
    intro m
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (approx m y hy) (h m))

lemma Shift.bound (hs : w.Shift w' e) (hu : IsCell U) (hb : HBd U) :
    ∃ C ≥ 1, ∀ v : Word S (Cp p) α,
      w'.N (v.cut F U hu) ≤ C * w.N (v.cut F U hu) := by
  obtain ⟨a,b,h⟩ := hb
  let c := max 0 (max (e*a) (e*b))
  refine ⟨Real.exp c, Real.one_le_exp_iff.mpr (le_max_left ..), hs F U hu ⟨a,b,h⟩ c ?_⟩
  intro q hq
  apply le_max_of_le_right
  rcases le_total e 0 with g|g
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (h hq).1.le g)
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (h hq).2.le g)


lemma Shift.carry (hs : w.Shift w' e) : w.Carries id w' id where
  zero F U hu hb f := by
    rw [proj_eq_zero_iff w F hu,proj_eq_zero_iff w' F hu]
    intro h j
    have t := Model.scale_pos p j
    obtain ⟨C,hC,g⟩ := hs.bound (hu.smul t) (hb.smul t)
    exact le_antisymm ((g _).trans (by rw [h j,mul_zero])) (norm_nonneg _)
  xi n F U hu hb f := by
    induction n with
    | zero => simp [Xi]
    | succ n ih =>
      obtain ⟨v,h⟩ := step F hu (f ∘ id) n
      obtain ⟨C,hC,g⟩ := hs.bound hu hb
      rw [h w 1 le_rfl,h w' C hC]
      rintro ⟨hx,hv⟩
      exact ⟨ih hx,fun m => (g _).trans (mul_le_mul_of_nonneg_left
        (by simpa using hv m) (zero_le_one.trans hC))⟩

lemma xi_closure (hu : IsCell U) {s : Set (World S p α)} (hc : w.N ∈ closure (N '' s))
    (hs : ∀ u ∈ s, u.Xi n F U f) :
    w.Xi n F U f := by
  induction n with
  | zero => simp [Xi]
  | succ n ih =>
    obtain ⟨v,h⟩ := step F hu f n
    simp only [fun w => h w 1 le_rfl] at hs ⊢
    refine ⟨ih (fun u hu => (hs u hu).1), fun m => ?_⟩


    refine closure_minimal ?_ (isClosed_le (continuous_apply _) continuous_const) hc
    rintro _ ⟨u,hu,rfl⟩
    exact (hs u hu).2 m

lemma carries_closure {β X : Type} {x : α → X} {y : β → X} {w' : World S p β}
    (hc : w'.N ∈ closure (N '' {u | w.Carries x u y})) :
    w.Carries x w' y where
  zero F U hu hb l h := by
    rw [proj_eq_zero_iff w' F hu]
    intro j
    refine closure_minimal ?_ (isClosed_eq (continuous_apply _) continuous_const) hc
    rintro _ ⟨u,(g : w.Carries _ _ _),rfl⟩
    exact (proj_eq_zero_iff u F hu _).mp (g.zero F U hu hb l h) j
  xi n F U hu hb l h :=
    xi_closure hu hc fun _ (g : w.Carries _ _ _) => g.xi n F U hu hb l h

end OAI.NumberTheory.RankCircuits.Spectrum.World
end
-- === END OAI.NumberTheory.RankCircuits.W.Carry ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Slope ===
section



namespace OAI.NumberTheory.RankCircuits

open Set
open scoped Pointwise

variable {p : Nat.Primes} {S : Scene}

namespace Spectrum.Model
open W

variable {M : Model S (Cp p)} {F : Frame S} {U V : Set F.M}
  {k : ℕ} {h g d : ℝ} {x y : W p M.A}

lemma deep_e (F : Frame S) (U : Set F.M) (hx : Deep k h x) :
    Deep k h (M.wact.e F U x) :=
  hx.apply (M.wact.e F U).toAddMonoidHom fun _ _ => by
    rw [← M.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def]
    exact (M.wact.e F U).map_smul _ _


/-- Global slope filtration, including a forward support condition. -/
structure Slope (M : Model S (Cp p)) (F : Frame S) (k : ℕ) (d h : ℝ)
    (x : W p M.A) : Prop where
  forward : M.wact.Forward F x
  deep : ∀ (U : Set F.M), IsCell U → HBd U →
    ∀ b, (∀ q ∈ U, b ≤ h + q.fst*d) → Deep k b (M.wact.e F U x)

lemma Slope.shorten (hx : M.Slope F k d h x) {n} (hn : n ≤ k) :
    M.Slope F n d h x :=
  ⟨hx.forward,fun _ hu hb _ ht => (hx.deep _ hu hb _ ht).shorten hn⟩

lemma Slope.project (hx : M.Slope F k d h x) (hu : IsCell U) :
    M.Slope F k d h (M.wact.e F U x) := by
  refine ⟨hx.forward.project hu, ?_⟩
  intro V hv hb b ht
  rw [M.wact.inter F hv hu]
  exact hx.deep _ (hv.inter hu) (hb.mono inter_subset_left) b (fun q h => ht q h.1)

lemma clears_slope (hu : IsCell U) (hpos : PosBand U) :
    M.Clears F U k h d x ↔ M.Slope F k d h (M.wact.e F U x) := by
  constructor
  · intro hx
    refine ⟨Action.forward_pos hu hpos (M.wact.idempotent F hu _), ?_⟩
    intro V hv _ b ht
    rw [M.wact.inter F hv hu]
    exact hx _ (hv.inter hu) inter_subset_right b (fun q h => ht q h.1)
  · intro hx V hv sub b ht
    rw [← M.wact.e_subset F hv hu sub]
    exact hx.deep _ hv (hpos.hBd.mono sub) b ht


lemma slope_empty (hx : M.wact.Forward F x) : M.Slope F 0 d h x :=
  ⟨hx,fun _ _ _ _ _ => deep_empty⟩

lemma slope_zero : M.Slope F k d h 0 :=
  ⟨fun _ _ => map_zero _, fun _ _ _ _ _ => by simp [deep_zero]⟩

lemma slope_scalar (r : Ainf p) :
    M.Slope F k d 0 (scalar M.A r) := by
  rw [← M.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro a ha
    rw [map_smul,M.wact.one F (F.above_cell ha.ne) ha]
  · intro U hu _ b ht
    by_cases hz : 0 ∈ U
    · exact deep_nonpos (by simpa using ht 0 hz)
    rw [map_smul,M.wact.one_zero F hu hz,smul_zero]
    exact deep_zero

lemma Slope.add (hx : M.Slope F k d h x) (hy : M.Slope F k d h y) :
    M.Slope F k d h (x+y) :=
  ⟨hx.forward.add hy.forward,fun _ hu hb _ ht => by
    rw [map_add]
    exact (hx.deep _ hu hb _ ht).add (hy.deep _ hu hb _ ht)⟩

lemma Slope.mul (hx : M.Slope F k d h x) (hy : M.Slope F k d g y) :
    M.Slope F k d (h+g) (x*y) := by
  refine ⟨hx.forward.mul hy.forward,?_⟩
  intro U hu hb b ht
  apply deep_of_lt
  intro c hc
  let t := (b-c)/3
  obtain ⟨ε,hε,he⟩ := mul_cont d (show 0 < t by dsimp [t]; linarith)
  refine M.wact.mesh_mul F hx.forward hy.forward hu hb hε (Deep k c)
    deep_zero (fun _ _ => Deep.add) ?_
  rintro V W hV hW bV bW i j hi hj ⟨q,hq,hq'⟩
  have dx := hx.deep _ hV bV (h+i*d-t) (fun r hr => by
    linarith [abs_lt.mp (he _ _ (hi r hr))])
  have dy := hy.deep _ hW bW (g+j*d-t) (fun r hr => by
    linarith [abs_lt.mp (he _ _ (hj r hr))])
  refine deep_e F U ((dx.mul dy).mono ?_)
  linarith [abs_lt.mp (he _ _ hq'),ht q hq, show t = (b-c)/3 from rfl]

lemma Slope.phi (hx : M.Slope F k d h x) (j : ℤ) :
    M.Slope F k d ((p.val:ℝ)^j*h) (W.phi j x) := by
  let t := (p.val:ℝ)^j
  have ht : 0 < t := scale_pos p j
  constructor
  · intro a ha
    have h : F.above a = t • F.above (a/t) := by
      ext q
      obtain ⟨r,rfl⟩ : ∃ r, t • r = q := ⟨t⁻¹ • q,smul_inv_smul₀ ht.ne' _⟩
      rw [smul_mem_smul_set_iff₀ ht.ne']
      exact (div_lt_iff₀' ht).symm
    have h' := div_neg_of_neg_of_pos ha ht
    rw [h,← M.phi_e F (F.above_cell h'.ne),hx.forward _ h']
  · intro U hu hb b g
    let V := t⁻¹ • U
    have hV : IsCell V := hu.smul (inv_pos.mpr ht)
    have eq : t • V = U := smul_inv_smul₀ ht.ne' _

    rw [← eq, ← M.phi_e F hV, ← mul_div_cancel₀ b ht.ne']

    apply (deep_phi j).mpr
    apply hx.deep _ hV (hb.smul (inv_pos.mpr ht))
    intro q hq
    rw [div_le_iff₀' ht,mul_add,← mul_assoc]
    exact g (t • q) (eq ▸ smul_mem_smul_set hq)

lemma slope_filtered (M : Model S (Cp p)) (F : Frame S) (k : ℕ) (d : ℝ) :
    Filtered (M.Slope F k d) :=
  ⟨fun _ => slope_zero, fun n => by simpa using slope_scalar (M:=M) (F:=F) (k:=k) (d:=d) n,
    Slope.add,Slope.mul,fun j hx => hx.phi j⟩

/-- Commutator correction is small at unchanged digit count. -/
lemma Slope.error (hx : M.Slope F k d h x) (hu : IsCell U) :
    M.Slope F k d h (D (M.wact.e F U x) - M.wact.e F U (D x)) := by
  induction hu with
  | univ => simpa [M.wact.univ] using (slope_zero (M:=M) (F:=F) (k:=k) (d:=d) (h:=h))
  | empty =>
    rw [M.wact.empty,M.wact.empty,D_zero,sub_self]
    exact slope_zero
  | @cut U hu z a hz ha ih =>
    have c : IsCut U z a := ⟨hu,hz,ha⟩
    have s := (slope_filtered ..).error_add (hx.project c.left) (hx.project c.flip.left)
    rw [M.wact.cut F c] at s
    have t := s.add ih
    rw [sub_add_sub_cancel] at t
    have u := t.project c.left
    rw [map_sub,map_add,M.wact.e_subset F c.left hu inter_subset_left] at u

    have dy := M.D_support F c.left (M.wact.idempotent F c.left x)
    have dz := M.D_support F c.flip.left (M.wact.idempotent F c.flip.left x)
    have disj : Disjoint (U ∩ half z a) (U ∩ half (-z) (-a)) := by
      apply disjoint_left.mpr
      rintro q ⟨_,hq⟩ ⟨_,g⟩
      rw [mem_half,inner_neg_left,neg_lt_neg_iff] at g
      exact g.not_gt hq
    rwa [dy,M.wact.disjoint_range F c.left c.flip.left disj dz,add_zero] at u

lemma Slope.error_deep (hx : M.Slope F k d h x) (hu : IsCell U) (hb : HBd U)
    (b : ℝ) (ht : ∀ q ∈ U, b ≤ h + q.fst*d) :
    Deep k b (D (M.wact.e F U x) - M.wact.e F U (D x)) := by
  have s := (hx.error hu).deep U hu hb b ht
  rwa [map_sub,M.wact.idempotent F hu,M.D_support F hu (M.wact.idempotent F hu x)] at s

lemma Slope.D (hx : M.Slope F (k+1) d h x) : M.Slope F k d h (W.D x) := by
  constructor
  · intro a ha
    exact M.D_support F (F.above_cell ha.ne) (hx.forward _ ha)
  · intro U hu hb b ht
    have s := (hx.shorten k.le_succ).error_deep hu hb b ht
    simpa using (deep_succ.mp (hx.deep _ hu hb b ht)).2.sub s


lemma slope_succ :
    M.Slope F (k+1) d h x ↔ M.Slope F 1 d h x ∧ M.Slope F k d h (D x) := by
  refine ⟨fun hx => ⟨hx.shorten (by omega),hx.D⟩,?_⟩
  rintro ⟨hx,hy⟩
  induction k with
  | zero => exact hx
  | succ k ih =>
    refine ⟨hx.forward,?_⟩
    intro U hu hb b ht
    refine deep_succ.mpr ⟨(deep_succ.mp (hx.deep _ hu hb b ht)).1, ?_⟩
    have s := (ih (hy.shorten k.le_succ)).error_deep hu hb b ht
    simpa using s.add (hy.deep _ hu hb b ht)

lemma slope_iff (hf : M.wact.Forward F x) :
    M.Slope F k d h x ↔ ∀ i < k, M.Slope F 1 d h (D^[i] x) := by
  induction k generalizing x with
  | zero => simp [slope_empty hf]
  | succ k ih =>
    rw [slope_succ, ih (fun a ha => M.D_support F (F.above_cell ha.ne) (hf a ha))]
    constructor
    · rintro ⟨hx,hy⟩ (_|i) hi
      · exact hx
      · exact hy i (by omega)
    · exact fun h => ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

lemma clears_iff (hu : IsCell U) (hpos : PosBand U) :
    M.Clears F U k h d x ↔
      ∀ i < k, M.Clears F U 1 h d (D^[i] (M.wact.e F U x)) := by
  simp only [clears_slope hu hpos]

  have s (i : ℕ) :
      M.wact.e F U (D^[i] (M.wact.e F U x)) = D^[i] (M.wact.e F U x) := by
    induction i with
    | zero => exact M.wact.idempotent F hu x
    | succ i ih => rw [Function.iterate_succ_apply']; exact M.D_support F hu ih
  simp only [s]
  exact slope_iff (Action.forward_pos hu hpos (M.wact.idempotent F hu x))

lemma clears_of_deep (hu : IsCell U) (hx : Deep k g (M.wact.e F U x))
    (ht : ∀ q ∈ U, h + q.fst*d ≤ g) :
    M.Clears F U k h d x := by
  intro V hv sub b hb
  rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
  · rw [e,M.wact.empty]
    exact deep_zero
  rw [← M.wact.e_subset F hv hu sub]
  exact (deep_e F V hx).mono ((hb q hq).trans (ht q (sub hq)))

end Spectrum.Model

namespace Spectrum.World

variable {α : Type} {w : World S p α} {l : WLabel S} {f g : α → Ainf p} {h d : ℝ}

lemma hit_of_deep {b : ℝ} (hf : W.Deep l.k b (w.proj l.F l.U f))
    (ht : ∀ q ∈ l.U, h + q.fst*d ≤ b) :
    w.Hit l h d f := Model.clears_of_deep l.cell hf ht


lemma Hit.sub (hf : w.Hit l h d f) (hg : w.Hit l h d g) : w.Hit l h d (f-g) := by
  intro V hv sub b hb
  rw [map_sub,map_sub]
  exact (hf V hv sub b hb).sub (hg V hv sub b hb)

lemma Hit.add (hf : w.Hit l h d f) (hg : w.Hit l h d g) : w.Hit l h d (f+g) := by
  intro V hv sub b hb
  rw [map_add,map_add]
  exact (hf V hv sub b hb).add (hg V hv sub b hb)

lemma Hit.lower (hf : w.Hit l h d f) {k : ℕ} {h' d' : ℝ} (hk : k ≤ l.k)
    (ht : ∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) :
    w.Hit {l with k} h' d' f :=
  fun V hv sub b hb => (hf V hv sub b (fun q h => (hb q h).trans (ht q (sub h)))).shorten hk

lemma QuietThrough.hit (hf : w.QuietThrough f l.k) :
    ∃ d > 0, w.Hit l 0 d f := by
  obtain ⟨h,hh,g⟩ := hf _ _ l.cell l.pos
  obtain ⟨_,b,_,hb⟩ := l.pos
  have hp : 0 < max 1 b := lt_of_lt_of_le one_pos (le_max_left ..)
  refine ⟨h / max 1 b,by positivity, hit_of_deep g (fun q hq => ?_)⟩
  rw [zero_add]
  exact (mul_le_mul_of_nonneg_right ((hb hq).2.le.trans (le_max_right ..))
    (by positivity)).trans (mul_div_cancel₀ _ hp.ne').le

end Spectrum.World
end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.W.Slope ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Shell ===
section



namespace OAI.NumberTheory.RankCircuits.Spectrum

open W Set
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {F : Frame S} {a d : ℝ}

/-- Gluing on finitely many shells. -/
lemma Action.shell_glue {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (act : Action S K A) (ha : 0 < a) {t : ℝ} (ht : 1 < t)
    {U : Set F.M} (hu : IsCell U) (hb : PosBand U) (x : A)
    (P : A → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (shell : ∀ (V : Set F.M), IsCell V → V ⊆ U → ∀ j : ℤ,
      V ⊆ strip (t^j*a) (t^(j+1)*a) → P (act.e F V x)) :
    P (act.e F U x) := by
  obtain ⟨l,r,hl,h⟩ := hb

  have t0 : 0 < t := one_pos.trans ht
  obtain ⟨i,hi,_⟩ := exists_mem_Ico_zpow (div_pos hl ha) ht
  obtain ⟨k,_,hk⟩ := exists_mem_Ico_zpow (div_pos (show 0 < max 1 r from
    lt_of_lt_of_le one_pos (le_max_left ..)) ha) ht
  suffices g : ∀ j : ℤ, i ≤ j → ∀ V : Set F.M, IsCell V → V ⊆ U →
      V ⊆ F.below (t^(j+1)*a) → P (act.e F V x) by
    apply g (max i k) (le_max_left ..) U hu Subset.rfl
    intro q hq
    exact (((h hq).2.trans_le (le_max_right ..)).trans
      ((div_lt_iff₀ ha).mp hk)).trans_le (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ ht.le (Int.add_le_add_right (le_max_right i k) 1)) ha.le)
  intro j hj
  induction j, hj using Int.leInduction with
  | base =>
    intro V hv sub high
    exact shell V hv sub i fun q hq =>
      ⟨((le_div_iff₀ ha).mp hi).trans_lt (h (sub hq)).1,high hq⟩
  | succ j hj ih =>
    intro V hv sub high
    have e : t^(j+1)*a ≠ 0 := by positivity
    rw [← act.hcut F hv e]
    apply add
    · exact ih _ (hv.inter (F.below_cell e)) (inter_subset_left.trans sub) inter_subset_right
    · exact shell _ (hv.inter (F.above_cell e)) (inter_subset_left.trans sub) (j+1)
        fun _ hq => ⟨hq.2,high hq.1⟩


namespace World
variable {α : Type} {w : World S p α} {f : α → Ainf p} {k : ℕ}

lemma Forward.wval (h : w.Forward) (F : Frame S) (f) :
    w.M.wact.Forward F (w.x.wval f) := by
  intro a ha
  have e : w.M.wact.e F (F.below a) (w.x.wval f) = 0 :=
    h F _ (F.below_cell ha.ne) ⟨a,ha,fun _ g => g⟩ f
  simpa only [e,zero_add] using w.M.wact.hsplit F ha.ne (w.x.wval f)

lemma Hit.slope {ha : 0 < a} (h : w.Hit (.shell p F a ha k) 0 d f)
    (hw : w.Forward) (hd : 0 ≤ d) (hf : ∀ i j, phi j (f i) = f i) :
    w.M.Slope F k d 0 (w.x.wval f) := by
  let l := WLabel.shell p F a ha k
  have s := (Model.clears_slope l.cell l.pos).mp h
  refine ⟨hw.wval F f,?_⟩
  intro U hu hb b ht
  rcases le_or_gt b 0 with hb'|hb'
  · exact deep_nonpos hb'
  have hp : PosBand U := by
    obtain ⟨_,r,g⟩ := hb
    refine ⟨b/(d+1),r,by positivity,fun q hq => ⟨(div_lt_iff₀ (by positivity)).mpr ?_,(g hq).2⟩⟩
    have : 0 < q.fst := pos_of_mul_pos_left (by linarith [ht q hq]) hd
    linarith [ht q hq]

  apply w.M.wact.shell_glue ha (q_gt p) hu hp _ (Deep k b) (fun _ _ => Deep.add)
  intro V hv sub j sh
  have t := Model.scale_pos p j
  have sv : V ⊆ ((p.val:ℝ)^j) • l.U := by
    intro q hq
    obtain ⟨r,rfl⟩ : ∃ r, ((p.val:ℝ)^j) • r = q :=
      ⟨_,smul_inv_smul₀ t.ne' _⟩
    obtain ⟨g,g'⟩ := sh hq
    rw [zpow_add_one₀ (q_pos p).ne',mul_assoc] at g'
    exact smul_mem_smul_set ⟨(mul_lt_mul_iff_right₀ t).mp g,(mul_lt_mul_iff_right₀ t).mp g'⟩
  rw [← w.M.wact.e_subset F hv (l.cell.smul t) sv]
  have s' := s.phi j
  rw [mul_zero,w.M.phi_e l.F l.cell,w.x.phi_wval,show (fun i => phi j (f i)) = f from
    funext (fun i => hf i j)] at s'
  exact s'.deep V hv (hb.mono sub) b (fun q h => ht q (sub h))

end World

end OAI.NumberTheory.RankCircuits.Spectrum

namespace OAI.NumberTheory.RankCircuits.W
open Real Filter Topology
variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A] {x : W p A} {h : ℝ}


lemma Deep.norm_le {k : ℕ} (hx : Deep k h x) :
    ‖ghost 0 x‖ ≤ max (exp (-h)) (((p.val:ℝ)⁻¹)^k) := by
  induction k generalizing x with
  | zero => rw [pow_zero]; exact le_max_of_le_right (norm_ghost_le ..)
  | succ k ih =>
    obtain ⟨y,hy⟩ := head_dvd x
    have h1 := (deep_succ.mp hx).1
    have ht : Deep (k+1) h (head x) := by
      rw [deep_succ,show D (head x) = 0 from head_teich x,High,(head_teich x).head]
      exact ⟨h1,deep_zero⟩
    have hd : Deep k h y := by
      rw [← deep_p_mul,← hy]
      exact hx.sub ht
    nth_rw 1 [sub_eq_iff_eq_add'.mp hy]
    rw [map_add,map_mul,map_natCast]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (le_max_of_le_left h1) ?_)
    rw [norm_p_mul,pow_succ']
    rcases le_max_iff.mp (ih hd) with g|g
    · exact le_max_of_le_left ((mul_le_of_le_one_left (norm_nonneg _)
        (inv_lt_one_of_one_lt₀ (q_gt p)).le).trans g)
    · exact le_max_of_le_right (by gcongr)

lemma norm_le_of_deep (hx : ∀ k, Deep k h x) :
    ‖ghost 0 x‖ ≤ exp (-h) := by
  obtain ⟨k,hk⟩ := ((inv_pow_tendsto p).eventually (ge_mem_nhds (exp_pos (-h)))).exists
  exact (hx k).norm_le.trans (max_le le_rfl hk)

end OAI.NumberTheory.RankCircuits.W
end
-- === END OAI.NumberTheory.RankCircuits.W.Shell ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Digit ===
section



namespace OAI.NumberTheory.RankCircuits

namespace W

variable {p : Nat.Primes}

private lemma D_int (p : Nat.Primes) (x : ℤ) :
    ∃ y : ℤ, D (x : Ainf p) = y ∧ p.val * y = x - x ^ p.val := by

  have e : (p.val:ℤ) ∣ x - x ^ p.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (map_intCast (frobenius (ZMod p.val) p.val) x).symm
  obtain ⟨y,hy⟩ := e
  refine ⟨y,regular.left ?_,hy.symm⟩
  beta_reduce
  rw [D_spec,map_intCast]
  simpa using congrArg (Int.cast : ℤ → Ainf p) hy

lemma unit_int {x : ℤ} (hx : ¬(p.val:ℤ) ∣ x) : IsUnit (x : Ainf p) := by
  have h : Prime (p.val:ℤ) := Nat.prime_iff_prime_int.mp p.prop
  obtain ⟨a,b,e⟩ := h.coprime_iff_not_dvd.mpr hx
  have e' : (b:Ainf p) * x = 1 + -(a * (p.val:Ainf p)) := by
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq']
    simpa using congrArg (Int.cast : ℤ → Ainf p) e
  exact isUnit_of_mul_isUnit_right (show IsUnit ((b:Ainf p) * x) by
    rw [e']; exact unit_one_add (by simp))


/-- Separation of residues by δ iterates. -/
lemma digit_separate {x y : ℤ} {k : ℕ} (h : ¬x ≡ y [ZMOD (p.val:ℤ)^k]) :
    ∃ i < k, IsUnit (D^[i] (x:Ainf p) - D^[i] (y:Ainf p)) := by
  contrapose! h
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h0 : (p.val:ℤ) ∣ x-y := by
      by_contra g
      exact h 0 (by omega) (by simpa using unit_int g)
    rcases k with _|n
    · simpa using h0
    have hp : (p.val:ℤ)^(n+1) ∣ x-y := ih (fun i hi => h i (by omega))
    have he : (p.val:ℤ)^(n+1+1) ∣ x^p.val-y^p.val := by
      nth_rw 1 [← sub_add_cancel x y]
      apply p.prop.dvd_add_pow_sub_pow_of_dvd
      · exact (pow_dvd_pow _ (show n+1+1 ≤ (n+1)*p.val by nlinarith [p.prop.two_le])).trans
          (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hp _)
      · rw [pow_succ']; exact mul_dvd_mul_left _ hp
    obtain ⟨a,ha,hx⟩ := D_int p x
    obtain ⟨b,hb,hy⟩ := D_int p y

    have hx' : (p.val:ℤ)^(n+1) ∣ a-b := ih (by
      intro i hi
      rw [← ha,← hb]
      exact h (i+1) (by omega))
    rw [show x-y = (x^p.val-y^p.val) + p.val*(a-b) by linarith]
    exact dvd_add he (by rw [pow_succ']; exact mul_dvd_mul_left _ hx')

end W

namespace Spectrum

open W

/-- Elementary finite interpolation. -/
lemma interpolate {R α : Type*} [CommRing R] [Finite α] (B : Subring (α → R))
    (hc : ∀ r, (fun _ => r) ∈ B) (f : α → R)
    (sep : ∀ i j, f i ≠ f j → ∃ g ∈ B, IsUnit (g i - g j)) :
    f ∈ B := by
  classical
  let := Fintype.ofFinite α
  have localize (i : α) : ∃ g ∈ B, g i = 1 ∧ ∀ j, f i ≠ f j → g j = 0 := by
    have pair (j : α) : ∃ g ∈ B, g i = 1 ∧ (f i ≠ f j → g j = 0) := by
      by_cases h : f i = f j
      · exact ⟨1,B.one_mem,rfl,fun e => False.elim (e h)⟩
      obtain ⟨g,hg,u⟩ := sep i j h
      obtain ⟨r,e⟩ := isUnit_iff_exists_inv.mp u
      exact ⟨_,B.mul_mem (B.sub_mem hg (hc (g j))) (hc r), e,fun _ => by simp⟩

    choose g hg hi hj using pair
    refine ⟨∏ j, g j, B.prod_mem fun _ _ => hg _, by simp [hi], ?_⟩
    intro j h
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hj j h)
  have aux (s : Finset α) : ∃ z ∈ B, ∀ i ∈ s, z i = f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,B.zero_mem,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,h⟩ := ih
      obtain ⟨g,hg,hi,e⟩ := localize i
      refine ⟨_,(by simpa [sub_neg_eq_add] using B.sub_mem hz (B.neg_mem (B.mul_mem hg (B.sub_mem (hc (f i)) hz)))),?_⟩
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Finset.mem_insert]
      rintro j (rfl|hj)
      · simp [hi]
      rw [h j hj]
      by_cases h : f i = f j
      · simp [h]
      · simp [e j h]
  obtain ⟨z,hz,h⟩ := aux Finset.univ
  rwa [← show z = f from funext fun _ => h _ (Finset.mem_univ _)]

variable {S : Scene} {p : Nat.Primes} {α : Type}

lemma Model.Symbol.wval_D {M : Model S (Cp p)} (x : M.Symbol α) (f) :
    x.wval (fun i => D (f i)) = D (x.wval f) := by
  apply regular.left
  beta_reduce
  rw [D_spec,phi_wval,← map_pow,← map_sub,← map_natCast x.wval,← map_mul]
  exact congrArg _ (funext fun i => by simp [D_spec])


lemma Model.Symbol.wval_iter {M : Model S (Cp p)} (x : M.Symbol α) (f) (i : ℕ) :
    x.wval (fun a => D^[i] (f a)) = D^[i] (x.wval f) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',wval_D,ih]

namespace World

variable {w : World S p α} {F : Frame S} {d : ℝ} {k : ℕ}

private lemma slope_const (r : Ainf p) :
    w.M.Slope F k d 0 (w.x.wval (fun _ => r)) := by
  change w.M.Slope _ _ _ _ (w.x.wval (algebraMap _ _ r))
  rw [AlgHom.commutes,w.M.algebraMap_apply]
  exact Model.slope_scalar r

private def slopeRing (w : World S p α) (F : Frame S) (k : ℕ) (d : ℝ) :
    Subring (α → Ainf p) :=
  ⟨⟨⟨⟨{f | w.M.Slope F k d 0 (w.x.wval f)}, by
        simp only [Set.mem_ofPred_eq,map_mul]
        intro f g hf hg
        simpa using hf.mul hg⟩,
      slope_const 1⟩,
    by
      simp only [Set.mem_ofPred_eq,map_add]
      exact fun hf hg => Model.Slope.add hf hg,
    slope_const 0⟩,
    by
      simp only [Set.mem_ofPred_eq,map_neg]
      exact fun hf => (w.M.slope_filtered ..).neg hf⟩


/-- Integer digits slope readout on finite alphabets. -/
lemma finite_digit [Finite α] (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  rw [Model.slope_iff (hw.wval F f)]
  intro m _
  rw [← w.x.wval_iter]
  apply interpolate (w.slopeRing F 1 d) (fun _ => slope_const _)
  intro i j h
  obtain ⟨l,hl,u⟩ := digit_separate
    (show ¬x i ≡ x j [ZMOD (p.val:ℤ)^k] from fun e => h (congrArg _ (hf i j e)))
  refine ⟨fun a => D^[l] (x a:Ainf p), ?_, u⟩
  change w.M.Slope ..
  rw [w.x.wval_iter]
  exact (Model.slope_iff hx.forward).mp hx l hl

lemma Forward.mapped_digit {β : Type} (hw : w.Forward) (f : α → β) :
    (w.map f).Forward := by
  intro F U h g v
  rw [proj_map]
  exact hw F U h g _


lemma slope_dvd (hw : w.Forward) (f : α → Ainf p) (hf : ∀ i, (p.val:Ainf p)^k ∣ f i) :
    w.M.Slope F k d 0 (w.x.wval f) := by
  refine ⟨hw.wval F f,?_⟩
  choose z hz using hf
  have e : f = (p.val:α → Ainf p)^k * z := funext fun i => by simpa using hz i
  intro U _ _ b _
  apply Model.deep_e
  rw [e,map_mul,map_pow,map_natCast]
  exact deep_of_p_pow_dvd (dvd_mul_right ..)

open Set
open scoped Pointwise

lemma slope_digit (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  let r := (p.val:ℤ)^k
  have hr : 0 < r := pow_pos (by exact_mod_cast p.prop.pos) _
  let y : α → Ico 0 r := fun i => ⟨x i % r, Int.emod_nonneg _ hr.ne', Int.emod_lt_of_pos _ hr⟩
  obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff (f:=y) f).mp
    (fun i j h => hf i j (congrArg Subtype.val h))
  rw [← w.x.wval_map]
  apply finite_digit (k:=k) (hw.mapped_digit y) Subtype.val _ g _ n

  · change w.M.Slope _ _ _ _ ((w.x.map y).wval _)
    rw [Model.Symbol.wval_map]
    rw [← sub_add_cancel (w.x.wval _) (w.x.wval (fun i => x i))]
    apply Model.Slope.add _ hx
    rw [← map_sub]
    apply slope_dvd hw
    intro i
    have h : r ∣ (y i:ℤ) - x i := Int.modEq_iff_dvd.mp (Int.mod_modEq _ r).symm
    simpa [r] using map_dvd (Int.castRingHom (Ainf p)) h
  · intro i j h
    apply congrArg g
    apply Subtype.ext
    rwa [Int.ModEq,Int.emod_eq_of_lt i.prop.1 i.prop.2,Int.emod_eq_of_lt j.prop.1 j.prop.2] at h

lemma digit_readout (hw : w.Forward) (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ)
    (F : Frame S) {d} (hd : 0 ≤ d)
    (hx : w.Hit (.shell p F a ha k) 0 d (fun j => x j))
    (z : α → Bool) (hz : ∀ i j, x i ≡ x j [ZMOD (p.val : ℤ)^k] → z i = z j)
    (b : Band) :
    w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
      (F.slab_cell b)) ≤ Real.exp (-(d*b.a)) := by
  let f : α → Ainf p := fun j => if z j then 1 else 0
  have s := slope_digit hw x (hx.slope hw hd (fun _ _ => map_intCast ..)) f
    (fun i j h => by simp [f,hz i j h])

  have g := norm_le_of_deep (fun n => (s n).deep _ (F.slab_cell b)
    ⟨b.a,b.b,Subset.rfl⟩ (d*b.a) (fun q hq => by
      rw [zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right hq.1.le hd))
  rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval] at g
  simpa [N,Model.Symbol.eval,f,apply_ite] using g

end World
end Spectrum
end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.W.Digit ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Quiet ===
section



namespace OAI.NumberTheory.RankCircuits

variable {p : Nat.Primes}

namespace W

open Real Filter Topology

variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

/-- Small in tilt residue through k digits. -/
def hush (k : ℕ) : Ideal (W p A) :=
  ⟨⟨⟨{x | ∃ h > 0, Deep k h x}, by
      rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
      exact ⟨min a b,lt_min ha hb,(hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))⟩⟩,
    ⟨1,one_pos,deep_zero⟩⟩,
    by
      rintro x y ⟨b,hb,hy⟩
      exact ⟨b,hb,hy.mul_left x⟩⟩

lemma mem_hush {k : ℕ} {x : W p A} : x ∈ hush k ↔ ∃ h > 0, Deep k h x := Iff.rfl

lemma hush_one (x : W p A) : x ∈ hush 1 ↔ ‖ghost 0 x‖ < 1 := by
  rw [mem_hush]
  constructor
  · rintro ⟨h,hh,hx⟩
    exact hx.norm_le.trans_lt (max_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
      (by rw [pow_one]; exact inv_lt_one_of_one_lt₀ (q_gt p)))

  · intro hx
    have g : ∀ᶠ h in 𝓝 (0 : ℝ), ‖ghost 0 x‖ ≤ exp (-h) :=
      (show Continuous (fun h => exp (-h)) by fun_prop).continuousAt.eventually
        (le_mem_nhds (by simpa))
    have g' := g.and (ge_mem_nhds (log_pos p))
    have d : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,hx,hp⟩ := (d.and
      (g'.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨h,hh,deep_succ.mpr ⟨(high_ghost (j:=0) (by simpa using hp)).mpr (by simpa),deep_empty⟩⟩

end W

namespace Spectrum

open W Set
open scoped Pointwise

variable {S : Scene} {α : Type} {k : ℕ}

lemma Model.e_hush {M : Model S (Cp p)} (F : Frame S) (U : Set F.M)
    {x : W p M.A} (hx : x ∈ hush k) :
    M.wact.e F U x ∈ hush k :=
  let ⟨a,ha,h⟩ := mem_hush.mp hx
  mem_hush.mpr ⟨a,ha,Model.deep_e F U h⟩

namespace World

variable {w : World S p α} {f g : α → Ainf p}

lemma quiet_iff_hush :
    w.QuietThrough f k ↔
      ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
        w.proj F U f ∈ hush k := by
  simp only [QuietThrough,mem_hush]


lemma quiet_iff_slab (F : Frame S) :
    w.QuietThrough f k ↔ ∀ b : Band, w.proj F (F.slab b) f ∈ hush k := by
  rw [quiet_iff_hush]
  constructor
  · exact fun h b => h F _ (F.slab_cell b) ⟨_,_,b.pos,Subset.rfl⟩
  · intro h G U hu hb
    obtain ⟨b,sub⟩ := (hb.window hu).bounded
    change w.M.wact.e G U _ ∈ _
    rw [← w.M.wact.e_subset G hu (G.slab_cell b) sub,
      w.M.wact.cross_eq (G.slab_tandem F b)]
    exact Model.e_hush G U (h b)

private lemma quiet_const (r : Ainf p) : w.QuietThrough (fun _ => r) k := by
  rw [quiet_iff_hush]
  intro F U hu hb
  change w.M.wact.e F U (w.x.wval (algebraMap _ _ r)) ∈ _
  rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,
    w.M.wact.one_zero F hu hb.zero_notMem,smul_zero]
  exact Ideal.zero_mem _

private lemma quiet_mul (hw : w.Forward) (hf : w.QuietThrough f k) (hg : w.QuietThrough g k) :
    w.QuietThrough (f*g) k := by
  rw [quiet_iff_hush] at *
  intro F U hu hb
  change w.M.wact.e F U (w.x.wval _) ∈ _
  rw [map_mul]

  have bh := hb.hBd
  obtain ⟨a,b,ha,h⟩ := hb
  have ht : 0 < a/4 := by positivity
  refine w.M.wact.mesh_mul F (hw.wval F f) (hw.wval F g) hu bh ht
    (· ∈ hush k) (Ideal.zero_mem _) (fun _ _ hx hy => by simpa [sub_neg_eq_add] using Submodule.sub_mem _ hx (Submodule.neg_mem _ hy)) ?_
  rintro V X hV hX _ _ c d hc hd ⟨q,hq,e⟩
  apply Model.e_hush
  have test {c} {V : Set F.M} (g : ∀ r ∈ V, |r.fst-c| < a/4)
      (gt : a/4 < c) : PosBand V := by
    refine ⟨c-a/4,c+a/4,by linarith,fun r hr => ?_⟩
    constructor <;> linarith [abs_lt.mp (g r hr)]
  rcases lt_or_ge (a/4) c with hi|hi
  · exact Ideal.mul_mem_right _ _ (hf F V hV (test hc hi))
  · exact Ideal.mul_mem_left _ _ (hg F X hX (test hd (by linarith [(h hq).1,abs_lt.mp e])))

def quietRing (hw : w.Forward) (k : ℕ) : Subring (α → Ainf p) :=
  ⟨⟨⟨⟨{f | w.QuietThrough f k}, quiet_mul hw⟩,
      quiet_const 1⟩,
    by
      simp only [mem_ofPred_eq,quiet_iff_hush,map_add]
      intro _ _ hf hg F U hu hb
      simpa [sub_neg_eq_add] using Submodule.sub_mem _ (hf F U hu hb) (Submodule.neg_mem _ (hg F U hu hb)),
    quiet_const 0⟩,
    by
      simp only [mem_ofPred_eq,quiet_iff_hush,map_neg]
      intro _ hf F U hu hb
      exact Submodule.neg_mem _ (hf F U hu hb)⟩


lemma mem_quietRing (hw : w.Forward) : f ∈ quietRing hw k ↔ w.QuietThrough f k := Iff.rfl

lemma quiet_integer (hw : w.Forward) (x : α → ℤ) (hx : w.QuietThrough (fun i => x i) k)
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j)
    (n : ℕ) : w.QuietThrough f n := by
  intro F U hu hb
  obtain ⟨d,hd,h⟩ := QuietThrough.hit (l := .shell p F 1 one_pos k) hx
  have s := slope_digit hw x (h.slope hw hd.le (fun _ _ => map_intCast ..)) f hf n
  have bh := hb.hBd
  obtain ⟨a,_,ha,e⟩ := hb
  exact ⟨a*d,mul_pos ha hd,s.deep U hu bh _ (fun q hq => by
    rw [zero_add]; exact mul_le_mul_of_nonneg_right (e hq).1.le hd.le)⟩

variable [Finite α] {ι X : Type*}

lemma quiet_residue_tuple (hw : w.Forward) (x : ι → α → ℤ) (k : ι → ℕ)
    (hx : ∀ i, w.QuietThrough (fun j => x i j) (k i))
    (z : α → X)
    (hz : ∀ j j', (∀ i, x i j ≡ x i j' [ZMOD (p.val : ℤ)^(k i)]) → z j = z j') :
    w.Quiet z := by
  intro f n
  apply interpolate (quietRing hw n) (fun r => quiet_const r)
  intro j j' h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hz j j') (fun e => h (congrArg f e)))

  classical
  unfold Int.ModEq at hi
  refine ⟨fun a => if x i j % (p.val:ℤ)^k i = x i a % (p.val:ℤ)^k i then 1 else 0,
    quiet_integer hw _ (hx i) _ ?_ n, by simp [hi]⟩
  intro a b e
  unfold Int.ModEq at e
  rw [e]

lemma quiet_of_separation (hw : w.Forward) (z : α → X)
    (hz : ∀ i j, z i ≠ z j → ∃ g, w.QuietThrough g 1 ∧ IsUnit (g i - g j)) :
    w.Quiet z := by
  classical
  let x (r : X) (i : α) : ℤ := if z i = r then 1 else 0
  apply quiet_residue_tuple hw x (fun _ => 1)
  · intro r
    apply interpolate (quietRing hw 1) (fun s => quiet_const s)
    intro i j h
    exact hz i j (by rintro e; apply h; simp [x,e])
  · intro i j h
    by_contra g
    have h' := h (z j)
    rw [pow_one,Int.modEq_iff_dvd] at h'
    simp [x,g] at h'

    have d : p.val ∣ 1 := by exact_mod_cast h'
    exact p.prop.ne_one (Nat.dvd_one.mp d)

lemma quiet_residue_Cp (hw : w.Forward) (x : ι → α → Cp p) (hx : ∀ i j, ‖x i j‖ ≤ 1)
    (F : Frame S) (hs : ∀ i (b : Band),
        w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b)) < 1)
    (z : α → X)
    (hz : ∀ j j', (∀ i, ‖x i j - x i j'‖ < 1) → z j = z j') :
    w.Quiet z := by
  apply quiet_of_separation hw
  intro j j' h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hz j j') h)
  choose g _ hg using fun a => teich_exists _ (hx i a)
  refine ⟨g,(quiet_iff_slab F).mpr (fun b => ?_),?_⟩
  · rw [hush_one]
    change ‖ghost 0 (w.M.wact.e F _ (w.x.wval g))‖ < 1
    rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval]
    simp only [hg]
    exact hs i b
  · rw [unit_ghost _ 0]
    refine le_antisymm (norm_ghost_le _ _) ?_
    rw [map_sub,hg,hg]
    exact not_lt.mp hi

end World
end Spectrum
end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.W.Quiet ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Transport ===
section



namespace OAI.NumberTheory.RankCircuits.Spectrum.World
open Set Filter Topology W
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α : Type}
  {w w' : World S p α} {l : WLabel S} {j : ℤ} {h d e : ℝ}

lemma clears_accepts (hj : l.Ready p j h d) (f) (i) :
    w.M.Clears l.F l.U 1 h d (D^[i] (w.proj l.F l.U f)) ↔ l.Accepts w.N f j h d i := by
  let t := (p.val:ℝ)^j
  have ht : 0 < t := Model.scale_pos _ _
  let x := D^[i] (w.proj l.F l.U f)
  have val : w.x.eval ((WLabel.sensorWord p l.F l.U l.cell i j).map f) = ghost j x := by
    have v := WLabel.eval_word p (w.map f) l.F l.U l.cell i j
    rw [proj_map] at v
    rw [← w.x.eval_map]
    exact v
  simp only [WLabel.Accepts,WLabel.test,Meets,N,Model.Symbol.eval,val]


  have eq (V : Set l.F.M) (hv : IsCell V) (sub : V ⊆ l.U) (b : ℝ)
      (hb : ∀ q ∈ V, b ≤ h + q.fst*d) :
      Deep 1 b (w.M.wact.e l.F V x) ↔
        ‖w.M.act.e l.F (t • V) (ghost j x)‖ ≤ Real.exp (-(t*b)) := by
    rw [← w.M.ghost_e l.F hv]
    rcases V.eq_empty_or_nonempty with rfl|⟨q,hq⟩
    · simp [w.M.wact.empty,deep_zero,(Real.exp_pos _).le]
    have ht' := (mul_le_mul_of_nonneg_left (hb q hq) ht.le).trans (hj _ (sub hq))
    simp [t,deep_succ,deep_empty,high_ghost ht']
  constructor
  · intro hx V sub hv b hb
    obtain ⟨V,rfl⟩ : ∃ W, t • W = V := ⟨t⁻¹ • V,smul_inv_smul₀ ht.ne' _⟩
    change IsCell (t • V) at hv
    have hv' : IsCell V := by simpa [inv_smul_smul₀ ht.ne'] using hv.smul (inv_pos.mpr ht)
    have sub' : V ⊆ l.U := fun q hq =>
      (smul_mem_smul_set_iff₀ ht.ne' _ _).mp (sub (smul_mem_smul_set hq))
    have g : ∀ q ∈ V, b/t ≤ h + q.fst*d := by
      intro q hq
      rw [div_le_iff₀' ht,mul_add,← mul_assoc,mul_comm _ d]
      exact hb (t • q) (smul_mem_smul_set hq)
    rw [← mul_div_cancel₀ b ht.ne',← eq _ hv' sub' _ g]
    exact hx V hv' sub' _ g


  · intro hx V hv sub b hb
    refine (eq _ hv sub _ hb).mpr (hx _ (smul_set_mono sub) (hv.smul ht) _ ?_)
    rintro _ ⟨q,hq,rfl⟩
    have g := mul_le_mul_of_nonneg_left (hb q hq) ht.le
    rw [mul_add,← mul_assoc,mul_comm _ d] at g
    exact g

lemma hit_accepts (hj : l.Ready p j h d) (f) :
    w.Hit l h d f ↔ ∀ i < l.k, l.Accepts w.N f j h d i := by
  rw [Hit, Model.clears_iff l.cell l.pos]
  simp only [← clears_accepts hj]
  rfl


lemma Shift.shear (hs : w.Shift w' e) {F : Frame S} {U : Set F.M} (hb : HBd U)
    {v : Word S (Cp p) α} {g : ℝ → ℝ} (hv : Meets w.N v F U g) :
    Meets w'.N v F U (fun r => g r - e*r) := by
  intro V sub hV b ht
  have cl : IsClosed {c : ℝ | w'.N (v.cut F V hV) ≤ Real.exp (-c)} :=
    isClosed_le continuous_const (by fun_prop)
  apply cl.mem_of_tendsto (f:=id) (b:=𝓝[<] b) nhdsWithin_le_nhds
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro c (hc : c < b)
  obtain ⟨ε,hε,he⟩ := mul_cont e (show 0 < (b-c)/2 by linarith)
  refine w'.M.act.mesh F hV (hb.mono sub) (w'.x.eval v) hε
    (fun z => ‖z‖ ≤ Real.exp (-c)) (by simp [(Real.exp_pos _).le])
    (fun _ _ h h' => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')) ?_
  intro X hX sx _ a ha
  let r := a*e + (b-c)/2

  have est := hs F X hX (hb.mono (sx.trans sub)) r
    (fun q hq => by dsimp [r]; linarith [abs_lt.mp (he _ _ (ha q hq))]) v
  have ineq := hv X (sx.trans sub) hX (c+r)
    (fun q hq => by dsimp [r]; linarith [abs_lt.mp (he _ _ (ha q hq)),ht q (sx hq)])
  refine est.trans ((mul_le_mul_of_nonneg_left ineq (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma Shift.carry_hit (hs : w.Shift w' e) {f} (hf : w.Hit l h d f) :
    w'.Hit l h (d-e) f := by
  obtain ⟨j,hj,hj'⟩ := ((WLabel.eventually_ready p l h d).and
    (WLabel.eventually_ready p l h (d-e))).exists
  rw [hit_accepts hj] at hf
  rw [hit_accepts hj']
  intro i hi
  specialize hf i hi
  simp only [WLabel.Accepts,WLabel.test] at hf ⊢
  simpa only [sub_mul, ← add_sub_assoc] using
    hs.shear (l.pos.hBd.smul (Model.scale_pos p j)) hf

end OAI.NumberTheory.RankCircuits.Spectrum.World
end
-- === END OAI.NumberTheory.RankCircuits.W.Transport ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Tag ===
section




namespace OAI.NumberTheory.RankCircuits

open NumberField
open scoped TensorProduct Pointwise

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

namespace Spectrum
variable {S : Scene} {α : Type}

namespace Model

variable (M : Model S (Cp p)) (F : Frame S)

lemma oe_eq (U : Set F.M) :
    M.oe (K:=K) F U = Over.lmap (M.wact.e F U).toAddMonoidHom :=
  AddMonoidHom.ext fun _ =>
    Over.ext (RingOfIntegers.basis K) fun _ => by simp [coord_oe]

lemma oe_tmul (U : Set F.M) (x : W p M.A) (y : 𝓞 K) :
    M.oe F U (x ⊗ₜ y) = M.wact.e F U x ⊗ₜ y := by simp [M.oe_eq]

lemma oe_inter {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (x : Over K (W p M.A)) :
    M.oe F U (M.oe F V x) = M.oe F (U ∩ V) x :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    simp only [coord_oe, M.wact.inter F hU hV]


lemma oe_scalar_mul (U : Set F.M) (c : Over K (Ainf p)) (x : Over K (W p M.A)) :
    M.oe F U (Over.map (W.scalar M.A) c * x) =
      Over.map (W.scalar M.A) c * M.oe F U x := by
  induction c using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h g => simp [add_mul,h,g]
  | tmul a b =>
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ h g => simp only [map_add,mul_add,h,g]
    | tmul d e =>
      rw [Over.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        M.oe_tmul, M.oe_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have eq := (M.wact.e F U).map_smul a d
      simp only [Algebra.smul_def,M.algebraMap_apply] at eq
      rw [eq]

lemma oe_ofR_mul (U : Set F.M) (c : 𝓞 K) (x : Over K (W p M.A)) :
    M.oe F U (Over.ofR _ c * x) = Over.ofR _ c * M.oe F U x := by
  simpa using M.oe_scalar_mul F U (Over.ofR _ c) x

end Model

end Spectrum

namespace WPrism

variable {v : FinEmb K p} {J : ℤ} (P : WPrism v J)
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

lemma overMap_eq (x : P.T) :
    P.overMap A x = Over.map (W.scalar A) (Over.map P.map x) := by
  rw [Over.map_map]
  rfl


variable [IsGalois ℚ K]

lemma mem_branch_self (j : Shift J) (n : ℕ) (x : Over K (W p A)) :
    x ∈ W.branch v j.val ^ n ↔ P.overMap A (P.β (j,1)) ^ n ∣ x :=
  P.mem_branch_pow (j,1) n x

/-- A test for any one tag using station's central polynomial. -/
lemma mem_branch_self_test (j : Shift J) (n : ℕ) (c : P.T)
    (hc : Over.ofL K (P.Xi j) ^ n = P.β (j,1) ^ n * c) (x : Over K (W p A)) :
    x ∈ W.branch v j.val ^ n ↔
      Over.ofL K (P.wmap A (P.Xi j)) ^ n ∣ P.overMap A c * x := by
  rw [P.mem_branch_self]
  have e : Over.ofL K (P.wmap A (P.Xi j)) ^ n =
      P.overMap A c * P.overMap A (P.β (j,1)) ^ n := by
    rw [mul_comm, ← map_pow (P.overMap A), ← map_mul, ← hc, map_pow, overMap, Over.map_ofL]
  have hr := (Over.regular_ofL K (P.Xi_regular (A:=A) j)).pow n
  rw [e] at hr ⊢
  constructor
  · exact mul_dvd_mul_left _
  · rintro ⟨z,hz⟩
    exact ⟨z, hr.of_mul_left.left (by simpa [mul_assoc] using hz)⟩

end WPrism


namespace Spectrum
variable {S : Scene} {α γ : Type}

namespace World
variable (w : World S p α)

lemma overVal_const (c : Over K (Ainf p)) :
    w.overVal (fun _ => c) = Over.map (W.scalar w.M.A) c :=
  Over.ext (RingOfIntegers.basis K) fun i => by
    rw [coord_overVal, Over.coord_map, ← w.M.algebraMap_apply]
    exact w.x.wval.commutes _

lemma signal_eq (f : α → 𝓞 K) :
    w.signal f = w.overVal (fun a => Over.ofR _ (f a)) :=
  Over.ext (RingOfIntegers.basis K) fun _ => by simp [coord_signal, coord_overVal]

lemma signal_const (c : 𝓞 K) :
    w.signal (fun _ => c) = Over.ofR _ c := by
  rw [signal_eq,overVal_const,Over.map_ofR]

lemma signal_map (f : α → γ) (g : γ → 𝓞 K) :
    (w.map f).signal g = w.signal (g ∘ f) :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    rw [coord_signal]
    refine Eq.trans ?_ (w.coord_signal _ _ _).symm
    exact w.x.wval_map ..

lemma tag_map (f : α → γ) (g : γ → 𝓞 K) (v : FinEmb K p) (F : Frame S) (U) (n) :
    (w.map f).Tag F U v n g ↔ w.Tag F U v n (g ∘ f) := by rw [Tag,signal_map]; rfl


variable {w} {v : FinEmb K p} {F : Frame S} {U : Set F.M}
variable [IsGalois ℚ K]

private abbrev j0 : WPrism.Shift 0 := ⟨0,le_rfl⟩

private lemma tag_test (P : WPrism v 0) (n : ℕ) (c : P.T)
    (hc : Over.ofL K (P.Xi j0) ^ n = P.β (j0,1) ^ n * c)
    (f : α → 𝓞 K) :
    w.Tag F U v n f ↔ ∀ i, w.Xi n F U
      (fun a => Over.coord (RingOfIntegers.basis K) i
        (Over.map P.map c * Over.ofR _ (f a))) := by
  have h := P.mem_branch_self_test j0 n c hc (w.M.oe F U (w.signal f))
  rw [P.overMap_eq, ← w.M.oe_scalar_mul, ← w.overVal_const,
    w.signal_eq, ← map_mul, ← map_pow, Over.ofL_dvd (RingOfIntegers.basis K)] at h
  have hd (x : W p w.M.A) :
      P.wmap w.M.A (P.Xi j0) ^ n ∣ x ↔ W.scalar w.M.A (W.xi p) ^ n ∣ x := by
    have hs (z : W p w.M.A) : P.wmap _ (P.Xi j0) ∣ z ↔ W.scalar _ (W.xi p) ∣ z := by
      rw [P.Xi_dvd, W.xi_dvd]
    exact ⟨dvd_trans (pow_dvd_pow_of_dvd ((hs _).mp dvd_rfl) _),
      dvd_trans (pow_dvd_pow_of_dvd ((hs _).mpr dvd_rfl) _)⟩
  simp only [hd,Model.coord_oe,coord_overVal] at h
  rw [Tag, w.signal_eq]
  exact h


variable [PrismAPI]

lemma Carries.tag {w' : World S p γ} {n} {f : α → 𝓞 K} {g : γ → 𝓞 K}
    (h : w.Carries f w' g) (hu : IsCell U) (hb : HBd U) :
    w.Tag F U v n f → w'.Tag F U v n g := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  have hd : P.β (j0,1) ∣ Over.ofL K (P.Xi j0) := by
    rw [← P.prod_beta]
    exact Finset.dvd_prod_of_mem (fun σ => P.β (j0,σ)) (Finset.mem_univ _)
  obtain ⟨c,hc⟩ := pow_dvd_pow_of_dvd hd n
  rw [tag_test P n c hc, tag_test P n c hc]
  intro hf i
  exact h.xi n F U hu hb
    (fun y => Over.coord (RingOfIntegers.basis K) i
      (Over.map P.map c * Over.ofR _ y)) (hf i)

theorem tagRules : TagRules S p := ⟨fun h => h.tag⟩


lemma Tag.subcell {n} {f : α → 𝓞 K} (hf : w.Tag F U v n f)
    {V} (hU : IsCell U) (hV : IsCell V) (h : V ⊆ U) :
    w.Tag F V v n f := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  obtain ⟨z,hz⟩ := (P.mem_branch_self j0 n _).mp hf
  apply (P.mem_branch_self j0 n _).mpr
  rw [← Set.inter_eq_self_of_subset_left h, ← w.M.oe_inter F hV hU, hz,
    ← map_pow, P.overMap_eq, w.M.oe_scalar_mul]
  exact dvd_mul_right _ _

lemma tag_mul_cancel {c : 𝓞 K} (hc : c ≠ 0) (n) (f : α → 𝓞 K) :
    w.Tag F U v n (fun a => c * f a) ↔ w.Tag F U v n f := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  simp only [Tag]
  have h (x : Over K (W p w.M.A)) := P.mem_branch_self j0 n x
  dsimp only [j0] at h
  rw [show (fun a => c * f a) = (fun _ => c) * f from rfl, map_mul, signal_const,
    w.M.oe_ofR_mul, h, h]
  constructor
  · intro hx
    apply P.beta_cancel _ (Over.ofR _ c)
    · rw [P.eval_ofR]
      exact (map_ne_zero _).mpr ((map_ne_zero _).mpr (fun e => hc (Subtype.ext e)))
    · simpa [WPrism.overMap] using hx
  · exact fun hx => dvd_mul_of_dvd_right hx _

end World

end Spectrum


namespace W
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

def overPhi (i : ℤ) : Over K (W p A) →+* Over K (W p A) :=
  Over.map (phi i).toRingHom

omit [NumberField K] in
lemma overPhi_neg (i) (x : Over K (W p A)) :
    overPhi (-i) (overPhi i x) = x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [overPhi, phi_phi, phi_zero]
  | _ => simp_all

omit [NumberField K] in
lemma overPhi_eval (v : FinEmb K p) (i j) (x : Over K (W p A)) :
    branchEval v j (overPhi i x) = branchEval v (j+i) x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [overPhi]
  | _ => simp_all

omit [NumberField K] in
private lemma overPhi_branch_imp {v : FinEmb K p} {j n} {x : Over K (W p A)} (i)
    (h : x ∈ branch v (j+i) ^ n) :
    overPhi i x ∈ branch v j ^ n := by
  have e : Ideal.map (overPhi i) (branch (A:=A) v (j+i)) ≤ branch v j := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rwa [Ideal.mem_comap, mem_branch, overPhi_eval, ← mem_branch]
  exact (pow_le_pow_left' e n) (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)


omit [NumberField K] in
lemma overPhi_branch (v : FinEmb K p) (i j n) (x : Over K (W p A)) :
    overPhi i x ∈ branch v j ^ n ↔ x ∈ branch v (j+i) ^ n := by
  refine ⟨fun h => ?_,overPhi_branch_imp _⟩
  rw [← overPhi_neg i x]
  exact overPhi_branch_imp _ (by simpa)

end W

namespace Spectrum

variable {S : Scene} {α : Type} (M : Model S (Cp p)) (w : World S p α)

lemma Model.oe_phi (F : Frame S) {U} (h : IsCell U) (i : ℤ) (x : Over K (W p M.A)) :
    W.overPhi i (M.oe F U x) = M.oe F (((p.val:ℝ)^i) • U) (W.overPhi i x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [W.overPhi, Model.oe, M.phi_e F h]
  | _ => simp_all

lemma World.overPhi_signal (f : α → 𝓞 K) (i) :
    W.overPhi i (w.signal f) = w.signal f :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    simp [W.overPhi, coord_signal, Model.Symbol.phi_wval]

lemma World.tag_iff_shift (F : Frame S) {U} (h : IsCell U) (v : FinEmb K p)
    (n : ℕ) (i : ℤ) (f : α → 𝓞 K) :
    w.Tag F (((p.val:ℝ)^i) • U) v n f ↔
      w.M.oe F U (w.signal f) ∈ W.branch v i ^ n := by
  simpa only [w.M.oe_phi F h, overPhi_signal, Tag, zero_add] using
    W.overPhi_branch v i 0 n (w.M.oe F U (w.signal f))

end Spectrum

end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.W.Tag ===

-- === BEGIN OAI.NumberTheory.RankCircuits.W.Rules ===
section



namespace OAI.NumberTheory.RankCircuits.Spectrum

namespace World

theorem worldRules (S : Scene) (p : Nat.Primes) : Rules S p where
  accepts _ _ _ _ _ := hit_accepts
  hit_mono h := Hit.lower h
  hit_free _ _ _ _ _ := hit_of_deep (W.deep_nonpos le_rfl)
  shift_hit h := Shift.carry_hit h
  shift_carries := Shift.carry
  carries_closed := carries_closure
  digit := digit_readout
  quiet_hit _ _ := QuietThrough.hit
  quiet_residue := quiet_residue_tuple
  quiet_mod := quiet_residue_Cp

end World

theorem wapi_of_prism [PrismAPI] : WAPI where
  rules := World.worldRules
  tagRules _ _ := World.tagRules

end OAI.NumberTheory.RankCircuits.Spectrum
end
-- === END OAI.NumberTheory.RankCircuits.W.Rules ===

end Conjectures.Bsd.ShaAvInitialBaseV1

theorem Conjectures.Bsd.ShaAvInitP269WapiOfPrism :
    Conjectures.Bsd.ShaAvInitialBaseV1.BlockWapiOfPrism := by
  intro _
  exact Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Spectrum.wapi_of_prism
