import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.TeichError

/-!
# Centres from affine families

The hypothesis on a family is an evaluation identity on every finite
extension. Passing to the algebraic closure turns it into a coefficient
identity. Each lifted centre is within 1/p of the coefficient vector
obtained by lifting all roots with their multiplicities.
-/

noncomputable section
open scoped Classical BigOperators
open Dwork TgfqtShortProof Finset Polynomial

namespace RootTransfer

variable {p d s n : ℕ} [Fact p.Prime] {J : Type}

def coords (t : J → FExt p d s) (b : ℕ) := fun u => allLift (t u) ^ (p^b)

def group (A : Family p d J n) (i : Fin n) := A.u.filter fun k => A.a k = i.val

def constant (A : Family p d J n) (b : ZMod d) (k : A.α) :=
  allLift (A.c k) ^ (p^b.val)

def affine (A : Family p d J n) (b : ZMod d) (z : J → ℂ_[p]) (i : Fin n) :=
  ∑ k ∈ group A i, constant A b k * parEval (A.par k) z

def geomTerm (A : Family p d J n) (t : J → FExt p d s) (k : A.α) : Geom p :=
  (A.c k).val * (parEval (A.par k) t).val

theorem geom_polynomial (hd : 1 ≤ d) (hs : 1 ≤ s) {A : Family p d J n} {t : J → FExt p d s}
    {f : (FExt p d s)[X]} (h : A.realizes hd hs t f) :
    f.map (embed p d s) = ∑ k ∈ A.u, C (geomTerm A t k) * X^(A.a k) := by
  apply Polynomial.funext
  intro y
  obtain ⟨r,hr,hy⟩ := exists_pow_eq_self_algClosure y
  have hy' : y ∈ FqSubfield p d (s*r) := by
    rw [mem_fqSubfield_of_pos hd (Nat.mul_pos hs hr),← Nat.mul_assoc,mul_comm (d*s) r,
      pow_mul,periodic_factor hy]
  let x : FExt p d (s*r) := ⟨y,hy'⟩
  let e := embed p d (s*r)
  have he : (embed p d s) = e.comp (relIncl p hd hs hr) := rfl
  rw [he,← Polynomial.map_map,show y = e x from rfl,eval_map_apply,← h r hr x,
    Family.eval,map_sum,eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,map_pow,map_mul,eval_mul,eval_C,eval_pow,eval_X,geomTerm]
  cases A.par k <;> rfl

theorem geom_coeff (hd : 1 ≤ d) (hs : 1 ≤ s) {A : Family p d J n} {t : J → FExt p d s}
    {f : (FExt p d s)[X]} (h : A.realizes hd hs t f) (i : Fin n) :
    (f.map (embed p d s)).coeff i.val = ∑ k ∈ group A i, geomTerm A t k := by
  rw [geom_polynomial hd hs h,finsetSum_coeff,group,sum_filter]
  exact sum_congr rfl fun k _ => by rw [coeff_C_mul_X_pow]; simp [eq_comm]

theorem affine_lift (hd : 1 ≤ d) (hs : 1 ≤ s) {A : Family p d J n} {t : J → FExt p d s}
    {f : (FExt p d s)[X]} (h : A.realizes hd hs t f) (b : ℕ) (i : Fin n) :
    Lifts (affine A b (coords t b) i) ((f.map (embed p d s)).coeff i.val ^ p^b) := by
  rw [geom_coeff hd hs h,← iterateFrobenius_def p b,map_sum,affine]
  apply Lifts.sum
  intro k _
  unfold coords
  rw [constant,Family.phase_constant hd,Family.par_power,iterateFrobenius_def]
  simp only [geomTerm,allLift,← mul_pow,← teichLift_mul,← teichLift_pow]
  exact Lifts.teich _

theorem affine_error (hd : 1 ≤ d) (hs : 1 ≤ s) {A : Family p d J n} {t : J → FExt p d s}
    {f : (FExt p d s)[X]} (h : A.realizes hd hs t f)
    {v : Fin n → Geom p} (hv : f.map (embed p d s) = rootPoly v) (b : ℕ) (i : Fin n) :
    orderBound (coeffPoint (raised (teichLift p ∘ v) (p^b)) i - affine A b (coords t b) i) 1 := by
  have ha := affine_lift hd hs h b i
  rw [hv] at ha
  have ht := (root_lift v b i).sub ha
  simpa only [Lifts,sub_self,teichLift_zero,sub_zero] using ht

theorem coords_small (t : J → FExt p d s) (b : ℕ) (i : J) :
    ‖coords t b i‖ ≤ 1 := by
  rw [coords,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)

theorem coords_cycle (hd : 1 ≤ d) (hs : 1 ≤ s) (t : J → FExt p d s) :
    coords t (d*s) = coords t 0 := by
  funext i
  simp only [coords,pow_zero,pow_one,allLift]
  exact teichLift_pow_eq_self (Nat.mul_pos hd hs) ((mem_fqSubfield_of_pos hd hs).mp (t i).property)

theorem coords_next (t : J → FExt p d s) (b : ℕ) :
    (fun i => coords t b i ^ p) = coords t (b+1) := by
  funext i
  rw [coords,coords,pow_succ,pow_mul]

theorem constant_next [NeZero d] (A : Family p d J n) (b : ZMod d) (k : A.α) :
    constant A (b+1) k = constant A b k ^ p := by
  have h := Family.phase_constant (NeZero.pos d) (A.c k) (b.val+1)
  rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,pow_succ,pow_mul] at h
  exact h

theorem constant_small (A : Family p d J n) (b : ZMod d) (k : A.α) :
    ‖constant A b k‖ ≤ 1 := by
  rw [constant,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)

/-- A primitive p-th root and a scale of valuation one quarter. -/
structure Data (p : ℕ) [Fact p.Prime] where
  z : ℂ_[p]
  hz : IsPrimitiveRoot z p
  π : ℂ_[p]
  hπ : π^4 = p

theorem data_exists (p : ℕ) [Fact p.Prime] : Nonempty (Data p) := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  obtain ⟨π,hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p:ℂ_[p]) (by norm_num : 0 < 4)
  exact ⟨z,hz,π,hπ⟩

namespace Data

variable (D : Data p)

theorem unit : ‖D.z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Fact.out : p.Prime).ne_zero).mp
  rw [← norm_pow,D.hz.pow_eq_one,norm_one,one_pow]

theorem ne : D.π ≠ 0 := by
  intro h
  have he := D.hπ
  rw [h,zero_pow (by decide : (4:ℕ) ≠ 0)] at he
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) he.symm

theorem norm_scale : ‖D.π‖ = (p:ℝ)^(-(1/4:ℝ)) := by
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← norm_pow,D.hπ,norm_p_padicComplex,← Real.rpow_mul_natCast (prime_real_pos p).le,
    show -(1/4:ℝ)*(↑(4:ℕ)) = -1 by norm_num, Real.rpow_neg (prime_real_pos p).le,Real.rpow_one]

theorem scale : orderBound D.π (1/4) := D.norm_scale.le

theorem inverse : orderBound D.π⁻¹ (-(1/4)) := by
  rw [orderBound,norm_inv,D.norm_scale,Real.rpow_neg (prime_real_pos p).le,inv_inv,neg_neg]

end Data

end RootTransfer
