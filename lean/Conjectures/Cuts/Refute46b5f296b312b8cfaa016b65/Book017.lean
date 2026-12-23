import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book014
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Basic
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

def poles (s : Finset K) (d : K → ℕ) : K[X] := ∏ z ∈ s, (X - C z) ^ d z

theorem degree_poles (s : Finset K) (d : K → ℕ) :
    (poles s d).natDegree = ∑ z ∈ s, d z := by
  unfold poles
  rw [natDegree_prod_of_monic _ _ (fun z _ => (monic_X_sub_C z).pow _)]
  simp

theorem poles_eval {s : Finset K} {z : K} (d : K → ℕ) (h : z ∉ s) :
    (poles s d).eval z ≠ 0 := by
  rw [poles, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => h (he ▸ ht)))

theorem poles_split [DecidableEq K] {s : Finset K} {z : K} (d : K → ℕ) (h : z ∈ s) :
    poles s d = (X - C z) ^ d z * poles (s.erase z) d :=
  (Finset.mul_prod_erase _ _ h).symm

def jet (z : K) (q : K[X]) (i : ℕ) : K[X] →ₗ[K] K where
  toFun p := PowerSeries.coeff i ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹)
  map_add' p p' := by simp only [map_add, Polynomial.coe_add, add_mul]
  map_smul' c p := by simp only [map_smul, Polynomial.coe_smul, smul_mul_assoc, RingHom.id_apply]

theorem jet_zero (z : K) (q p : K[X]) : jet z q 0 p = p.eval z / q.eval z := by
  unfold jet
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, taylor_coeff_zero, div_eq_mul_inv]

def laurent (z : K) (p q : K[X]) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (taylor z p) / HahnSeries.ofPowerSeries ℤ K (taylor z q)

private theorem shifted_laurent (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) :
    laurent z p ((X - C z) ^ d * q) = HahnSeries.single (-(d : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹) := by
  let f := HahnSeries.ofPowerSeries ℤ K
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b⁻¹ = (f b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel b hb, map_one])
  have den : (taylor z ((X - C z) ^ d * q) : PowerSeries K) = PowerSeries.X ^ d * b := by
    simp [b]
  change laurent z p _ = _ * f (a * b⁻¹)
  unfold laurent
  rw [den, map_mul, HahnSeries.ofPowerSeries_X_pow, div_eq_mul_inv, mul_inv_rev,
    HahnSeries.inv_single, inv_one, map_mul, inv]
  change f a * ((f b)⁻¹ * _) = _
  ac_rfl

theorem coeff_below (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (j : ℤ) (hj : j < -(d : ℤ)) :
    (laurent z p ((X - C z) ^ d * q)).coeff j = 0 := by
  rw [shifted_laurent _ _ _ _ hq, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, ite_eq_left (by omega)]

theorem coeff_laurent (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (i : ℕ) :
    (laurent z p ((X - C z) ^ d * q)).coeff ((i : ℤ) - d) = jet z q i p := by
  rw [shifted_laurent _ _ _ _ hq, sub_eq_add_neg, HahnSeries.coeff_single_mul_add, one_mul,
    HahnSeries.ofPowerSeries_apply_coeff]
  rfl

theorem dvd_of_jet {z : K} {p q : K[X]} (hq : q.eval z ≠ 0) {n : ℕ}
    (hv : ∀ i < n, jet z q i p = 0) : (X - C z) ^ n ∣ p := by
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have h : PowerSeries.X ^ n ∣ a * b⁻¹ := PowerSeries.X_pow_dvd_iff.mpr hv
  have ha : PowerSeries.X ^ n ∣ a := by
    simpa only [mul_assoc, PowerSeries.inv_mul_cancel b hb, mul_one] using dvd_mul_of_dvd_left h b
  have hp : X ^ n ∣ taylor z p := by
    simpa only [X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff, a, coeff_coe] using ha
  obtain ⟨w, hw⟩ := hp
  refine ⟨taylor (-z) w, ?_⟩
  simpa [taylor_taylor, sub_eq_add_neg] using congrArg (taylor (-z)) hw

theorem zero_of_jets (s : Finset K) (n : K → ℕ) (q : K → K[X]) (hq : ∀ z ∈ s, (q z).eval z ≠ 0)
    {p : K[X]} (hp : p.natDegree < ∑ z ∈ s, n z)
    (hv : ∀ z ∈ s, ∀ i < n z, jet z (q z) i p = 0) : p = 0 := by
  by_contra h
  have hd : poles s n ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ he => (pairwise_coprime_X_sub_C Function.injective_id he).pow
    · exact fun z hz => dvd_of_jet (hq z hz) (hv z hz)
  exact (hp.not_ge (by simpa only [degree_poles] using natDegree_le_of_dvd hd h))

private theorem reconstruct {ι : Type*} [Fintype ι] (f : ι → K[X] →ₗ[K] K) (D : ℕ)
    (h : ∀ p : K[X], p.natDegree ≤ D → (∀ i, f i p = 0) → p = 0) (l : K[X] →ₗ[K] K) :
    ∃ c : ι → K, ∀ p : K[X], p.natDegree ≤ D → l p = ∑ i, c i * f i p := by
  classical
  let V := degreeLE K (D : WithBot ℕ)
  let e := LinearMap.pi (fun i => (f i).comp V.subtype)
  have hi : e.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact h x (natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp x.property)) (congrFun hx)
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective hi
  let a := (l.comp V.subtype).comp g
  refine ⟨fun i => a (Pi.single i 1), fun p hp => ?_⟩
  let x : V := ⟨p, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp)⟩
  have hx : g (e x) = x := DFunLike.congr_fun hg x
  calc
    l p = a (e x) := by change l p = l (g (e x)); rw [hx]
    _ = ∑ i, a (Pi.single i (e x i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have eqn : Pi.single i (e x i) = f i p • (Pi.single i (1 : K) : ι → K) := by
        ext j
        simp [Pi.single_apply, e, x, mul_ite]
      rw [eqn, map_smul, smul_eq_mul, mul_comm]

theorem reconstruct_regular (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (l : K[X] →ₗ[K] K) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  have h (p : K[X]) (hp : p.natDegree ≤ D) (hv : ∀ z : s, jet z.val q 0 p = 0) : p = 0 := by
    apply zero_of_jets s (fun _ => 1) (fun _ => q) hq (by simpa using hp.trans_lt hD)
    intro z hz i hi
    have : i = 0 := by omega
    subst i
    exact hv ⟨z, hz⟩
  simpa only [jet_zero] using reconstruct (fun z : s => jet z.val q 0) D h l

theorem recover_coefficient (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (y : K) (i : ℤ) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      (laurent y p q).coeff i = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  let l : K[X] →ₗ[K] K :=
    { toFun := fun p => (laurent y p q).coeff i
      map_add' := by intros; simp [laurent, add_div]
      map_smul' := by
        intro c p
        simp only [laurent, taylor_mul, taylor_C, Polynomial.smul_eq_C_mul, Polynomial.coe_mul,
          Polynomial.coe_C, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, mul_div_assoc,
          HahnSeries.coeff_single_mul, sub_zero, smul_eq_mul, RingHom.id_apply] }
  exact reconstruct_regular s q hq D hD l

theorem reconstruct_jets (s : Finset K) (n : K → ℕ) (q : K → K[X])
    (hq : ∀ z ∈ s, (q z).eval z ≠ 0) (D : ℕ) (hD : D < ∑ z ∈ s, n z) (l : K[X] →ₗ[K] K) :
    ∃ c : (Σ z : s, Fin (n z.val)) → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ i, c i * jet i.1.val (q i.1.val) i.2.val p := by
  apply reconstruct
  intro p hp hv
  exact zero_of_jets s n q hq (hp.trans_lt hD) (fun z hz i hi => hv ⟨⟨z, hz⟩, ⟨i, hi⟩⟩)

def orders [DecidableEq K] (seams : Finset K) (collector : K) (d : K → ℕ) (g L : ℕ)
    (z : K) : ℕ :=
  if z ∈ seams then d z + 1 - L else d z + if z = collector then g * L + 1 else 0

omit [Field K] in
private theorem enough_orders [DecidableEq K] {s seams : Finset K} (hs : seams ⊆ s)
    {collector : K} (hc : collector ∈ s) (hc' : collector ∉ seams) (d : K → ℕ)
    {g : ℕ} (hg : seams.card ≤ g) (L : ℕ) :
    ∑ z ∈ s, d z < ∑ z ∈ s, orders seams collector d g L z := by
  have step (z : K) : d z + (if z = collector then g * L + 1 else 0) ≤
      orders seams collector d g L z + (if z ∈ seams then L else 0) := by
    unfold orders
    by_cases h : z ∈ seams
    · have hz : z ≠ collector := fun e => hc' (e ▸ h)
      simp only [ite_eq_left h, ite_eq_right hz, add_zero]
      omega
    · simp [h]
  have h := Finset.sum_le_sum (s := s) (fun z _ => step z)
  have he : s.filter (· ∈ seams) = seams := by ext z; simp [and_iff_right_of_imp (hs ·)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hc,
    ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have := Nat.mul_le_mul_right L hg
  omega

theorem reconstruct_motion [DecidableEq K] {s seams : Finset K} (hs : seams ⊆ s)
    {collector : K} (hc : collector ∈ s) (hc' : collector ∉ seams) (d : K → ℕ)
    {g : ℕ} (hg : seams.card ≤ g) (L : ℕ) (x : K) :
    ∃ c : (Σ z : s, Fin (orders seams collector d g L z.val)) → K, ∀ p : K[X],
      p.natDegree ≤ (poles s d).natDegree →
      p.eval x / (poles s d).eval x =
        ∑ i, c i * (laurent i.1.val p (poles s d)).coeff ((i.2.val : ℤ) - d i.1.val) := by
  have hD := enough_orders hs hc hc' d hg L
  rw [← degree_poles] at hD
  obtain ⟨c, he⟩ := reconstruct_jets s _ (fun z => poles (s.erase z) d)
    (fun z _ => poles_eval d (Finset.notMem_erase z s)) _ hD (jet x (poles s d) 0)
  refine ⟨c, fun p hp => ?_⟩
  rw [← jet_zero, he p hp]
  apply Finset.sum_congr rfl
  intro i _
  rw [poles_split d i.1.property, coeff_laurent _ _ _ _ (poles_eval d (Finset.notMem_erase _ _))]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

theorem expand_taylor (P : ℕ) (hP : P ≠ 0) (z : K) (p : K[X]) :
    PowerSeries.expand P hP (taylor z p : PowerSeries K) =
      (p.comp (X ^ P + C z) : PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [PowerSeries.expand_C]

theorem jet_of_dvd (z : K) (p q w : K[X]) (hq : q.eval z ≠ 0) (N i : ℕ) (hi : 2 * i < N)
    (he : X ^ N ∣ p.comp (X ^ 2 + C z) - q.comp (X ^ 2 + C z) * w) :
    jet z q i p = w.coeff (2 * i) := by
  let f := PowerSeries.expand (R := K) 2 (by decide)
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b * f b⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel b hb, map_one]
  have dvd : PowerSeries.X ^ N ∣ f a - f b * (w : PowerSeries K) := by
    obtain ⟨v, hv⟩ := he
    refine ⟨v, ?_⟩
    simpa only [a, b, f, expand_taylor, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X] using congrArg (fun t : K[X] => (t : PowerSeries K)) hv
  have dvd' : PowerSeries.X ^ N ∣ f (a * b⁻¹) - (w : PowerSeries K) := by
    have e := dvd_mul_of_dvd_left dvd (f b⁻¹)
    rwa [sub_mul, mul_right_comm (f b), inv, one_mul, ← map_mul] at e
  have h := PowerSeries.X_pow_dvd_iff.mp dvd' (2 * i) hi
  change PowerSeries.coeff i (a * b⁻¹) = _
  simpa only [map_sub, sub_eq_zero, f, PowerSeries.coeff_expand_mul, coeff_coe] using h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

def coupled (P : ℕ) (a b : K[X]) : K[X] := a.comp (X ^ P) * b

def pairs (P d e : ℕ) (j : ℤ) : Finset (ℤ × ℤ) :=
  let n := j + P * d + e
  if n < 0 then ∅ else
    ((Finset.range (n.toNat + 1)).filter (P ∣ ·)).image
      (fun i => (((i / P : ℕ) : ℤ) - d, n - i - e))

theorem mem_pairs {P d e : ℕ} {j : ℤ} {x : ℤ × ℤ} (h : x ∈ pairs P d e j) :
    P * x.1 + x.2 = j ∧ -(d : ℤ) ≤ x.1 ∧ -(e : ℤ) ≤ x.2 := by
  unfold pairs at h
  dsimp only at h
  split_ifs at h with he
  · simp at h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have he' : (P : ℤ) * ((i / P : ℕ) : ℤ) = i := by
    exact_mod_cast Nat.mul_div_cancel' hi.2
  simp only [mul_sub, he']
  have : 0 ≤ ((i / P : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

def regular (z : K) (a b : K[X]) : PowerSeries K :=
  (taylor z a : PowerSeries K) * (taylor z b : PowerSeries K)⁻¹

theorem regular_mul (z : K) (a b : K[X]) (h : b.eval z ≠ 0) :
    regular z a b * (taylor z b : PowerSeries K) = taylor z a := by
  rw [regular, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  simpa [taylor_coeff_zero] using h

variable (p l : ℕ) [ExpChar K p]

private theorem taylor_coupled (z : K) (a b : K[X]) :
    (taylor z (coupled (p ^ l) a b) : PowerSeries K) =
      PowerSeries.expand (p ^ l) (expChar_pow_pos K p l).ne'
        (taylor (z ^ (p ^ l)) a : PowerSeries K) * (taylor z b : PowerSeries K) := by
  rw [expand_taylor, coupled, taylor_mul, Polynomial.coe_mul, taylor_apply, comp_assoc,
    pow_comp, X_comp, add_pow_expChar_pow, map_pow]

private theorem regular_coupled (z : K) (a b c d : K[X])
    (hb : b.eval (z ^ (p ^ l)) ≠ 0) (hd : d.eval z ≠ 0) :
    regular z (coupled (p ^ l) a c) (coupled (p ^ l) b d) =
      PowerSeries.expand (p ^ l) (expChar_pow_pos K p l).ne' (regular (z ^ (p ^ l)) a b) *
        regular z c d := by
  have he : (coupled (p ^ l) b d).eval z ≠ 0 := by simp [coupled, hb, hd]
  have ht : (taylor z (coupled (p ^ l) b d) : PowerSeries K) ≠ 0 := by
    intro hh
    apply he
    simpa only [constantCoeff_coe, taylor_coeff_zero, map_zero] using congrArg PowerSeries.constantCoeff hh
  apply mul_right_cancel₀ ht
  rw [regular_mul _ _ _ he, taylor_coupled p l, taylor_coupled p l,
    mul_mul_mul_comm, ← map_mul, regular_mul _ _ _ hb, regular_mul _ _ _ hd]

theorem coupled_poles (z : K) (q₁ q₂ : K[X]) (d e : ℕ) :
    coupled (p ^ l) ((X - C (z ^ (p ^ l))) ^ d * q₁) ((X - C z) ^ e * q₂) =
      (X - C z) ^ (p ^ l * d + e) * coupled (p ^ l) q₁ q₂ := by
  unfold coupled
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_pow, ← sub_pow_expChar_pow,
    ← pow_mul, mul_mul_mul_comm, ← pow_add]

theorem coupled_coeff (z : K) (a b q₁ q₂ : K[X]) (d e : ℕ)
    (h₁ : q₁.eval (z ^ (p ^ l)) ≠ 0) (h₂ : q₂.eval z ≠ 0) (j : ℤ) :
    let P := p ^ l
    let Q₁ := (X - C (z ^ P)) ^ d * q₁
    let Q₂ := (X - C z) ^ e * q₂
    (laurent z (coupled P a b) (coupled P Q₁ Q₂)).coeff j =
      ∑ v ∈ pairs P d e j, (laurent (z ^ P) a Q₁).coeff v.1 * (laurent z b Q₂).coeff v.2 := by
  intro P Q₁ Q₂
  have hq : (coupled P q₁ q₂).eval z ≠ 0 := by simp [coupled, P, h₁, h₂]
  have eqn : coupled P Q₁ Q₂ = (X - C z) ^ (P * d + e) * coupled P q₁ q₂ :=
    coupled_poles p l z q₁ q₂ d e
  rw [eqn]
  let n : ℤ := j + P * d + e
  by_cases low : n < 0
  · rw [coeff_below _ _ _ _ hq _ (by unfold n at low; push_cast; omega)]
    rw [pairs, ite_eq_left low, Finset.sum_empty]
  have hn : ((n.toNat : ℕ) : ℤ) - (P * d + e : ℕ) = j := by dsimp [n] at *; omega
  have hl := coeff_laurent z (coupled P a b) (coupled P q₁ q₂) (P * d + e) hq n.toNat
  rw [hn] at hl
  rw [hl]
  change PowerSeries.coeff n.toNat (regular z (coupled P a b) (coupled P q₁ q₂)) = _
  rw [regular_coupled p l z a q₁ b q₂ h₁ h₂, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_expand, ite_mul, zero_mul, ← Finset.sum_filter]
  have he : Function.Injective (fun i : ℕ => (((i / P : ℕ) : ℤ) - d, n - i - e)) := by
    intro x y h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    omega
  rw [pairs, ite_eq_right low, Finset.sum_image he.injOn]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  change _ = (laurent _ a Q₁).coeff (((i / P : ℕ) : ℤ) - d) * (laurent z b Q₂).coeff (n - i - e)
  have hi' : n - i = ((n.toNat - i : ℕ) : ℤ) := by omega
  rw [hi', coeff_laurent _ _ _ _ h₁, coeff_laurent _ _ _ _ h₂]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def offsets (F : Type*) [Field F] (a x : List (Mode r)) : List (Site F r) :=
  a.map (0, ·) ++ x.map (1, ·)

private def place (F : Type*) [Field F] : Mark r → Site F r ⊕ Mode r
  | (.origin, x) => .inl (0, x)
  | (.middle, x) => .inl (1, x)
  | (_, x) => .inr x

theorem translate_zero (x y : Mode r) :
    translate ((0 : F), x) y = if x = y then 1 else 0 := by
  unfold translate
  by_cases hs : x.1 = y.1
  · simp only [Prod.ext_iff, hs, true_and, ↓reduceIte]
    rcases lt_trichotomy x.2 y.2 with h | h | h
    · simp [h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
    · simp [h]
    · simp [h.ne', Nat.choose_eq_zero_of_lt h]
  · simp [Prod.ext_iff, hs]

private theorem block_place (x y : Mark r) (hx : x.1 ≠ .dual) (hy : y.1 ≠ .dual) :
    blockPair (place F x) (place F y) = pairing F x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> try contradiction
  all_goals
    simp only [place, blockPair, translate_zero]
  case middle.origin =>
    rw [fieldKernel_skew (0, y) (1, x), pairing_skew F (.origin, y) (.middle, x)]
    simp [fieldKernel, coeff, pairing]
    rfl
  all_goals
    by_cases h : x.1 = y.1 <;>
      simp [fieldKernel, coeff, translate, pairing, Prod.ext_iff, h, eq_comm, pow_succ]
  all_goals rfl

theorem blockCoeff_offsets (a x : List (Mode r)) (b : Wedge r) :
    blockCoeff (offsets F a x) b = fusion F a x b.val := by
  let xs := marks .origin a ++ marks .middle x ++ marks .infinity b.val.reverse
  have h : ∀ z ∈ xs, z.1 ≠ .dual := by
    simp only [xs, marks, List.forall_mem_append, List.forall_mem_map]
    simp
  have e : (offsets F a x).map Sum.inl ++ b.val.reverse.map Sum.inr = xs.map (place F) := by
    simp [xs, marks, offsets, List.map_map, Function.comp_def, place]
  unfold blockCoeff fusion
  rw [e, wick_map]
  exact wick_eq_on _ _ _ (fun z hz t ht => block_place z t (h z hz) (h t ht))

def collision (c : F) (u : R) (N : ℕ) (a x : List (Mode r)) (ys : List (Site F r)) : R :=
  wick (Cluster.pair u N) ((offsets F a x).map (.moving c) ++ ys.map .fused)

theorem fusion_expansion (c : F) (u : R) (N : ℕ) (hu : u ^ N = 0)
    (a x : List (Mode r)) (ys : List (Site F r)) :
    collision c u N a x ys =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) *
        algebraMap F R (wick fieldKernel (b.val.val.map (c, ·) ++ ys)) := by
  have h := Cluster.block u N c hu (offsets F a x) [] (ys.map .fused)
    (by simp) (by simp only [List.forall_mem_map, Cluster.belongs, not_false_eq_true, implies_true])
  simp only [List.nil_append, blockCoeff_offsets] at h
  rw [collision, h]
  apply Finset.sum_congr rfl
  intro b _
  have e := wick_map (Cluster.pair u N) Cluster.Leg.fused (b.val.val.map (c, ·) ++ ys)
  simpa only [List.map_append, List.map_map, Function.comp_def, Cluster.pair, wick_hom]
    using congrArg (fun t => u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) * t) e

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F : Type} {R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def trajectories (s : Finset F) : Option s → Fin 2 → F
  | none => ![1, 0]
  | some z => ![0, z.val]

def direction (z : F) := some (-z)

private theorem injective_direction : Function.Injective (direction (F := F)) :=
  fun _ _ h => neg_injective (Option.some.inj h)

theorem directions_eq (s : Finset F) :
    directions (trajectories s) = insert none (s.image direction) := by
  ext d
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · exact Finset.mem_insert.mpr (.inl he)
    obtain ⟨_, hl, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hl
    cases i <;> cases j <;> simp [trajectories, through, direction, div_neg]
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · simp [he, directions]
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    simpa [pole, through, trajectories, direction] using
      pole_mem (trajectories s) none (some ⟨z, hz⟩)

private theorem none_not_mem (s : Finset F) : none ∉ s.image direction := by
  simp [direction]

theorem denominator_eq (s : Finset F) (x : R) :
    denominator (directions (trajectories s)) x 1 =
      ∏ z ∈ s, (x - algebraMap F R z) := by
  rw [directions_eq, denominator, Finset.prod_insert (none_not_mem s),
    Finset.prod_image injective_direction.injOn]
  simp [linearFactor, direction, sub_eq_add_neg]

theorem erase_direction (s : Finset F) (x : F) :
    (directions (trajectories s)).erase (some (-x)) = directions (trajectories (s.erase x)) := by
  rw [directions_eq, directions_eq]
  ext y
  simp [direction]
  grind

def numerator (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  correlatorPoly (trajectories s) X 1 xs

def denominatorPoly (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  poles s (fun _ => weight xs / 2)

theorem degree_numerator (s : Finset F) (xs : List (Option s × Mode r)) :
    (numerator s xs).natDegree ≤ (denominatorPoly s xs).natDegree := by
  have h := (correlator_form (trajectories s) xs).1
  rw [directions_eq, Finset.card_insert_of_notMem (none_not_mem s),
    Finset.card_image_of_injective _ injective_direction] at h
  simpa [numerator, denominatorPoly, degree_poles] using h

theorem aeval_poles (s : Finset F) (e : ℕ) (x : R) :
    aeval x (poles s (fun _ => e)) = denominator (directions (trajectories s)) x 1 ^ e := by
  simp only [poles, map_prod, map_pow, map_sub, aeval_X, aeval_C, denominator_eq, Finset.prod_pow]

def atPoint {E : Type*} [Field E] [Algebra F E] {s : Finset F}
    (x : E) (j : Option s × Mode r) : Site E r :=
  (j.1.elim x (fun z => algebraMap F E z.val), j.2)

theorem eval_sphere_over {E : Type*} [Field E] [Algebra F E] (s : Finset F)
    (xs : List (Option s × Mode r)) (x : E) (hx : ∀ z ∈ s, x ≠ algebraMap F E z) :
    aeval x (numerator s xs) / aeval x (denominatorPoly s xs) =
      wick fieldKernel (xs.map (atPoint x)) := by
  have hd : denominator (directions (trajectories s)) x 1 ≠ 0 := by
    rw [denominator_eq]
    exact Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (hx z hz)
  have hp (z : Option s) : position (trajectories s z) x 1 =
      z.elim x (fun t => algebraMap F E t.val) := by
    cases z <;> simp [position, trajectories]
  rw [wick_map, numerator, denominatorPoly, aeval_poles, correlator_map, aeval_X, map_one,
    correlator_specialize _ _ _ hd, mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]
  simp only [hp, atPoint]

theorem eval_sphere (s : Finset F) (xs : List (Option s × Mode r)) (x : F) (hx : x ∉ s) :
    (numerator s xs).eval x / (denominatorPoly s xs).eval x =
      wick fieldKernel (xs.map (atPoint x)) := by
  have hr : ∀ z ∈ s, x ≠ algebraMap F F z := by
    intro z hz h
    exact hx (h ▸ hz)
  simpa only [coe_aeval_eq_eval] using eval_sphere_over s xs x hr

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {r : ℕ} {s : Finset F}

def triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    List (Option s × Mode r) :=
  a.map (some c, ·) ++ x.map (none, ·) ++ ys.map (fun y => (some y.1, y.2))

def spectators (ys : List (s × Mode r)) : List (Site F r) := ys.map (fun y => (y.1.val, y.2))

private def leg (c : s) : Option s × Mode r → Cluster.Leg F r
  | (none, i) => .moving c.val (1, i)
  | (some d, i) => if d = c then .moving c.val (0, i) else .fused (d.val, i)

private def scale (u : R) (c : s) : Option s × Mode r → R
  | (none, _) => 1
  | (some d, i) => if d = c then 1 else Cluster.weight u i

private theorem moving_fixed (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving c x) (.moving d (0, y)) =
      Cluster.weight u y * Cluster.pair u N (.moving c x) (.fused (d, y)) := by
  simp only [Cluster.pair, h, ↓reduceIte, mul_assoc, mul_left_comm]

private theorem fixed_moving (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving d (0, y)) (.moving c x) =
      Cluster.weight u y * Cluster.pair u N (.fused (d, y)) (.moving c x) := by
  rw [Cluster.pair_skew u N (.moving c x), moving_fixed _ _ _ _ _ _ h,
    Cluster.pair_skew u N (.moving c x), mul_neg]

private theorem both_fixed (u : R) (N : ℕ) (hu : u ^ N = 0) (c d : F) (x y : Mode r) :
    Cluster.pair u N (.moving c (0, x)) (.moving d (0, y)) =
      Cluster.weight u x * Cluster.weight u y * Cluster.pair u N (.fused (c, x)) (.fused (d, y)) := by
  by_cases h : c = d
  · simp [Cluster.pair, h, fieldKernel, Sphere.coeff]
  · have hs (z : R) : shifted u z 0 N = z := by simpa using shifted_mul u z 0 N hu
    simp only [Cluster.pair, h, ↓reduceIte, Cluster.sep, sub_self, map_zero, hs, fieldKernel]
    unfold Sphere.coeff
    split <;> simp only [map_pow, map_mul, map_natCast, map_zero, map_one, map_neg]

private theorem normalized_kernel (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (x y : Option s × Mode r) :
    clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
        scale u c x * scale u c y * Cluster.pair u N (leg c x) (leg c y) := by
  have eq (x y : Option s × Mode r) :
      clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
        (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
      Cluster.pair u N
        (.moving (projection (trajectories s x.1) (some (-c.val)))
          (collisionOffset (trajectories s x.1) (some (-c.val)), x.2))
        (.moving (projection (trajectories s y.1) (some (-c.val)))
          (collisionOffset (trajectories s y.1) (some (-c.val)), y.2)) :=
    by rw [Cluster.pair_moving]; rfl
  rw [eq]
  rcases x with ⟨_|d, x⟩ <;> rcases y with ⟨_|e, y⟩ <;>
    simp [collisionOffset, projection, trajectories, leg, scale]
  · split_ifs with he
    · simp [he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
  · split_ifs with hd
    · simp [hd]
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
  · by_cases hd : d = c <;> by_cases he : e = c <;> simp [hd, he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
    · exact both_fixed u N hu _ _ _ _

private theorem normalized_wick (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    wick (clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val)))) (triple c a x ys) =
      u ^ weight ys * collision c.val u N a x (spectators ys) := by
  have fixed :
      (ys.map (fun y => scale u c (some y.1, y.2))).prod = u ^ weight ys ∧
      ys.map (fun y => leg c (some y.1, y.2)) = (spectators ys).map .fused := by
    induction ys with
    | nil => simp [weight, energy, spectators]
    | cons y ys ih =>
      simp only [List.forall_mem_cons] at hy
      obtain ⟨e, t⟩ := ih hy.2
      simp only [List.map_cons, List.prod_cons, weight_cons, pow_add, e, t]
      simp [leg, scale, hy.1, spectators, Cluster.weight, pow_add]
  rw [wick_eq_on _ _ _ (fun z _ t _ => normalized_kernel u N hu c z t), wick_scale_rows,
    ← wick_map]
  simp only [triple, List.map_append, List.map_map, List.prod_append, Function.comp_def, fixed.1, fixed.2]
  simp [leg, scale, collision, offsets, List.map_map, Function.comp_def]

private theorem local_numerator (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    let xs := triple c a x ys
    let z := u ^ 2 + algebraMap F R c.val
    aeval z (numerator s xs) =
      aeval z (poles (s.erase c.val) (fun _ => weight xs / 2)) *
        (u ^ weight ys * collision c.val u N a x (spectators ys)) := by
  intro xs z
  have hd : some (-c.val) ∈ directions (trajectories s) := by
    rw [directions_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ c.property)
  have h := local_correlator (trajectories s) _ hd u N hu (triple c a x ys)
  simp only [localX, localY, map_neg, sub_neg_eq_add, erase_direction,
    normalized_wick u N hu c a x ys hy] at h
  rw [numerator, correlator_map, aeval_X, map_one, aeval_poles]
  exact h

def outcome (c : F) (a x : List (Mode r)) (ys : List (Site F r)) (b : Wedge r) : F :=
  fusion F a x b.val * wick fieldKernel (b.val.map (c, ·) ++ ys)

private def series (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) (N : ℕ) : F[X] :=
  ∑ b : LevelLE r N, X ^ (weight ys + energy b.val.val) * C (outcome c.val a x (spectators ys) b.val)

private theorem local_dvd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (N : ℕ) :
    let xs := triple c a x ys
    let z := X ^ 2 + C c.val
    X ^ N ∣ (numerator s xs).comp z -
      (poles (s.erase c.val) (fun _ => weight xs / 2)).comp z * series c a x ys N := by
  intro xs z
  let u := jetVar F N
  have hu : u ^ N = 0 := jetVar_pow F N
  have em : AdjoinRoot.mkₐ (X ^ N : F[X]) = aeval u := by ext; simp [u, jetVar]
  apply AdjoinRoot.mk_eq_mk.mp
  change AdjoinRoot.mkₐ (X ^ N) _ = AdjoinRoot.mkₐ (X ^ N) _
  rw [em, map_mul, aeval_comp, aeval_comp]
  simp only [z, map_add, map_pow, aeval_X, aeval_C]
  rw [local_numerator u N hu c a x ys hy, fusion_expansion _ _ _ hu]
  congr 1
  simp only [series, map_sum, map_mul, map_pow, aeval_X, aeval_C, outcome, Finset.mul_sum, pow_add,
    mul_assoc]

private theorem coeff_fusion_truncated (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (i N : ℕ) (hi : 2 * i < N) :
    let xs := triple c a x ys
    (laurent c.val (numerator s xs) (denominatorPoly s xs)).coeff
        ((i : ℤ) - (weight xs / 2 : ℕ)) =
      ∑ b : LevelLE r N, if weight ys + energy b.val.val = 2 * i
        then outcome c.val a x (spectators ys) b.val else 0 := by
  intro xs
  let d : F → ℕ := fun _ => weight xs / 2
  have hq : (poles (s.erase c.val) d).eval c.val ≠ 0 :=
    poles_eval d (Finset.notMem_erase _ _)
  rw [denominatorPoly, poles_split d c.property, coeff_laurent _ _ _ _ hq,
    jet_of_dvd _ _ _ _ hq N i hi (local_dvd c a x ys hy N)]
  simp [series, eq_comm]

omit [Field F] in
theorem weight_triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    weight (triple c a x ys) = energy a + energy x + weight ys := by
  simp [triple, weight, energy, List.map_map, Function.comp_def, add_assoc]

private theorem outcome_odd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (h : weight (triple c a x ys) % 2 = 1) (b : Wedge r) :
    outcome c.val a x (spectators ys) b = 0 := by
  have e := energy_mod_two ((triple c a x ys).map Prod.snd)
  change weight (triple c a x ys) % 2 = _ at e
  rw [h] at e
  simp only [triple, List.length_append, List.length_map] at e
  unfold outcome
  by_cases hb : (a.length + x.length + b.val.length) % 2 = 1
  · have : fusion F a x b.val = 0 := by
      apply wick_odd
      simpa only [marks, List.length_append, List.length_map, List.length_reverse] using hb
    rw [this, zero_mul]
  · have : wick fieldKernel (b.val.map (c.val, ·) ++ spectators ys) = 0 := by
      apply wick_odd
      simp only [spectators, List.length_append, List.length_map]
      omega
    rw [this, mul_zero]

private theorem sum_level (e N : ℕ) (he : e ≤ N) (f : Wedge r → F) :
    (∑ b : LevelLE r N, if energy b.val.val = e then f b.val else 0) =
      ∑ b : Level r e, f b.val := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro b _ d _ h
    exact Subtype.ext (congrArg (fun b : Level r e => b.val) h)
  · intro b _
    exact ⟨⟨b.val, b.property.le.trans he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩

theorem coeff_fusion (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (j : ℤ) :
    let xs := triple c a x ys
    let e := (energy a : ℤ) + energy x + 2 * j
    (laurent c.val (numerator s xs) (denominatorPoly s xs)).coeff j =
      if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val := by
  intro xs e
  have hw : weight xs = energy a + energy x + weight ys := weight_triple c a x ys
  let d := weight xs / 2
  by_cases low : j < -(d : ℤ)
  · have he : e < 0 := by dsimp [e, d] at *; omega
    rw [ite_eq_left he, denominatorPoly, poles_split _ c.property]
    exact coeff_below _ _ _ _ (poles_eval _ (Finset.notMem_erase _ _)) _ low
  let i := (j + d).toNat
  let N := 2 * i + 1
  have hj : j = (i : ℤ) - (weight xs / 2 : ℕ) := by unfold i d at *; omega
  rw [hj, coeff_fusion_truncated c a x ys hy i N (by omega)]
  by_cases odd : weight xs % 2 = 1
  · simp only [outcome_odd c a x ys odd, ite_self, Finset.sum_const_zero]
  have hE : e + weight ys = 2 * i := by unfold e; omega
  by_cases neg : e < 0
  · rw [ite_eq_left neg]
    exact Finset.sum_eq_zero (fun b _ => ite_eq_right (by omega))
  rw [ite_eq_right neg, ← sum_level _ N (by omega)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [show weight ys + energy b.val.val = 2 * i ↔ energy b.val.val = e.toNat by omega]

theorem recover_fusion (c : s) (T : Finset F) (hT : Disjoint T s) (H : ℕ)
    (hH : s.card * H < T.card) (j : ℤ) :
    ∃ f : T → F, ∀ (a x : List (Mode r)) (ys : List (s × Mode r)),
      (∀ y ∈ ys, y.1 ≠ c) → weight (triple c a x ys) / 2 = H →
      let e := (energy a : ℤ) + energy x + 2 * j
      (if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val) =
        ∑ z : T, f z * wick fieldKernel ((triple c a x ys).map (atPoint z.val)) := by
  let q := poles s (fun _ => H)
  have hq (z : F) (hz : z ∈ T) : q.eval z ≠ 0 :=
    poles_eval _ (Finset.disjoint_left.mp hT hz)
  obtain ⟨f, hf⟩ := recover_coefficient T q hq q.natDegree (by simpa [q, degree_poles] using hH)
    c.val j
  refine ⟨f, fun a x ys hy he => ?_⟩
  let xs := triple c a x ys
  have e : denominatorPoly s xs = q := by unfold denominatorPoly; rw [he]
  rw [← e] at hf
  dsimp only
  rw [← coeff_fusion c a x ys hy j, hf _ (degree_numerator s xs)]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (f z * ·) (eval_sphere s xs z.val (Finset.disjoint_left.mp hT z.property))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {F R : Type*} {n r : ℕ}

namespace Cluster

private def active (c : Fin n → F) (xs : Fin n → List (Site F r)) : List (Leg F r) :=
  (List.ofFn (fun i => (xs i).map (Leg.moving (c i)))).flatten

private def ready {N : ℕ} (c : Fin n → F) (b : Fin n → LevelLE r N) : List (Site F r) :=
  (List.ofFn (fun i => (b i).val.val.map (c i, ·))).flatten

private theorem active_succ (c : Fin (n + 1) → F) (xs : Fin (n + 1) → List (Site F r)) :
    active c xs = (xs 0).map (Leg.moving (c 0)) ++ active (Fin.tail c) (Fin.tail xs) := by
  rw [active, List.ofFn_succ, List.flatten_cons]
  rfl

private theorem ready_succ {N : ℕ} (c : Fin (n + 1) → F) (b : Fin (n + 1) → LevelLE r N) :
    ready c b = (b 0).val.val.map (c 0, ·) ++ ready (Fin.tail c) (Fin.tail b) := by
  rw [ready, List.ofFn_succ, List.flatten_cons]
  rfl

variable [Field F] [CommRing R] [Algebra F R]

private theorem all_fused (u : R) (N : ℕ) (ys : List (Site F r)) :
    wick (pair u N) (ys.map Leg.fused) = algebraMap F R (wick fieldKernel ys) := by
  rw [wick_map, wick_hom]
  rfl

private theorem all_blocks (u : R) (N : ℕ) (hu : u ^ N = 0)
    (c : Fin n → F) (hc : Function.Injective c) (xs : Fin n → List (Site F r))
    (pre : List (Site F r)) :
    wick (pair u N) (pre.map Leg.fused ++ active c xs) =
      ∑ b : Fin n → LevelLE r N, u ^ (∑ i, energy (b i).val.val) *
        algebraMap F R ((∏ i, blockCoeff (xs i) (b i).val) *
          wick fieldKernel (pre ++ ready c b)) := by
  classical
  induction n generalizing pre with
  | zero => simp [active, ready, all_fused]
  | succ n ih =>
    have htail : Function.Injective (Fin.tail c) := hc.comp (Fin.succ_injective _)
    have ha : ∀ y ∈ active (Fin.tail c) (Fin.tail xs), ¬ belongs (c 0) y := by
      simp only [active, List.mem_flatten, List.mem_ofFn]
      rintro y ⟨_, ⟨i, rfl⟩, hy⟩
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact fun e => Fin.succ_ne_zero i (hc e).symm
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => LevelLE r N)
    rw [active_succ, ← List.append_assoc, block u N (c 0) hu _ _ _ (by simp only [List.forall_mem_map, belongs, not_false_eq_true, implies_true]) ha,
      ← e.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    have he : pre.map Leg.fused ++ z.val.val.map (fun i => Leg.fused (c 0, i)) =
        (pre ++ z.val.val.map (c 0, ·)).map Leg.fused := by
      simp [Function.comp_def]
    rw [he, ih _ htail, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [show e (z, b) = Fin.cons z b from rfl, Fin.sum_univ_succ, Fin.prod_univ_succ, ready_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, List.append_assoc, pow_add, map_mul]
    dsimp only [Fin.tail]
    ring

end Cluster

open Cluster

theorem multifusion [Field F] [CommRing R] [Algebra F R] (c : Fin n → F) (xs : Fin n → List (Site F r))
    (hc : Function.Injective c) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    wick (clusterKernel u N (Prod.fst : F × F → F) Prod.snd)
        (List.ofFn (fun i => (xs i).map (fun z => ((c i, z.1), z.2)))).flatten =
      ∑ b : Fin n → LevelLE r N, u ^ (∑ i, energy (b i).val.val) *
        algebraMap F R ((∏ i, blockCoeff (xs i) (b i).val) *
          wick fieldKernel (List.ofFn (fun i => (b i).val.val.map (c i, ·))).flatten) := by
  let lab (p : (F × F) × Mode r) := Leg.moving p.1.1 (p.1.2, p.2)
  have he : active c xs =
      ((List.ofFn (fun i => (xs i).map (fun z => ((c i, z.1), z.2)))).flatten).map lab := by
    simp [active, List.map_flatten, List.map_ofFn, Function.comp_def, lab]
  have h := all_blocks u N hu c hc xs []
  simp only [List.map_nil, List.nil_append, he, wick_map, lab, pair_moving, ready] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset
open scoped Classical

variable {A F R : Type*} [Field F] [CommRing R] [Algebra F R] {r n : ℕ}

abbrev States (r : ℕ) (e : A → ℕ) := ∀ i, Level r (e i)

def marksAt {e : A → ℕ} (x : States r e) (i : A) : List (A × Mode r) :=
  (x i).val.val.map (i, ·)

theorem weight_list {e : A → ℕ} (x : States r e) (l : List A) :
    weight (l.flatMap (marksAt x)) = (l.map e).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : weight (marksAt x i) = e i := by
      simpa [weight, marksAt, Function.comp_def] using (x i).2
    simpa [weight, energy] using congrArg₂ (· + ·) h ih

private theorem sign_weight {e : A → ℕ} (x : States r e) (i j : A) :
    (-1 : R) ^ ((marksAt x i).length * (marksAt x j).length) = (-1) ^ (e i * e j) := by
  have he (a : A) : (marksAt x a).length % 2 = e a % 2 := by
    rw [marksAt, List.length_map, ← energy_mod_two, (x a).2]
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (e i * e j), Nat.mul_mod,
    he, he, ← Nat.mul_mod]

theorem wick_perm_sites (e : A → ℕ) {l l' : List A} (h : l.Perm l') :
    ∃ c : ℕ, ∀ (k : A × Mode r → A × Mode r → R), (∀ i j, k j i = -k i j) →
      ∀ (x : States r e) (p : List (A × Mode r)),
        wick k (p ++ l.flatMap (marksAt x)) =
          (-1) ^ c * wick k (p ++ l'.flatMap (marksAt x)) := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | cons i _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun k hk x p => by simpa [List.append_assoc] using hc k hk x (p ++ marksAt x i)⟩
  | swap i j l =>
    refine ⟨e j * e i, fun k hk x p => ?_⟩
    simpa only [List.flatMap_cons, List.append_assoc, sign_weight]
      using wick_swap_blocks hk p (marksAt x j) (marksAt x i) (l.flatMap (marksAt x))
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨d, hd⟩ := ih₂
    exact ⟨c + d, fun k hk x p => by rw [hc k hk, hd k hk, pow_add, mul_assoc]⟩

variable [Fintype A]

def inputs {e : A → ℕ} (x : States r e) : List (A × Mode r) :=
  univ.toList.flatMap (marksAt x)

theorem weight_inputs {e : A → ℕ} (x : States r e) : weight (inputs x) = ∑ i, e i := by
  rw [inputs, weight_list, ← List.sum_toFinset e (nodup_toList _)]
  simp

private def fiberList (f : A → Fin n) (j : Fin n) :=
  ({i | f i = j} : Finset _).toList

private theorem group_perm (f : A → Fin n) :
    univ.toList.Perm ((List.finRange n).flatMap (fiberList f)) := by
  have hd : ((List.finRange n).flatMap (fiberList f)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => nodup_toList _, (List.nodup_finRange n).imp ?_⟩
    intro i j h
    apply List.disjoint_left.mpr
    simp only [fiberList, mem_toList, mem_filter, mem_univ, true_and]
    exact fun _ hi hj => h (hi.symm.trans hj)
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) hd).mpr
  simp [fiberList]

def blockInputs {e : A → ℕ} (f : A → Fin n) (o : A → F) (x : States r e) (j : Fin n) :
    List (Site F r) :=
  (fiberList f j).flatMap fun i => (x i).val.val.map (o i, ·)

omit [Field F] in
theorem blockInputs_eq {e : A → ℕ} (f : A → Fin n) (o : A → F) (x y : States r e)
    (j : Fin n) (h : ∀ i, f i = j → x i = y i) :
    blockInputs f o x j = blockInputs f o y j := by
  apply List.flatMap_congr
  intro i hi
  rw [h i (by simpa [fiberList] using hi)]

theorem grouped_fusion {e : A → ℕ} (c : Fin n → F) (hc : Function.Injective c)
    (f : A → Fin n) (o : A → F) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    ∃ s : F, ∀ x : States r e, wick (clusterKernel u N (c ∘ f) o) (inputs x) =
      algebraMap F R s * ∑ b : Fin n → LevelLE r N, u ^ (∑ j, energy (b j).val.val) *
        algebraMap F R ((∏ j, blockCoeff (blockInputs f o x j) (b j).val) *
          wick fieldKernel (List.ofFn (fun j => (b j).val.val.map (c j, ·))).flatten) := by
  let k := clusterKernel (r := r) u N (c ∘ f) o
  have skew (i j : A × Mode r) : k j i = - k i j := by
    have h := Cluster.pair_skew u N (.moving (c (f i.1)) (o i.1, i.2))
      (.moving (c (f j.1)) (o j.1, j.2))
    rw [Cluster.pair_moving, Cluster.pair_moving] at h
    exact h
  obtain ⟨s, hs⟩ := wick_perm_sites (R := R) (r := r) e (group_perm f)
  refine ⟨(-1) ^ s, fun x => ?_⟩
  have h := hs k skew x []
  rw [map_pow, map_neg, map_one]
  simp only [List.nil_append, List.flatMap_assoc] at h
  rw [inputs, h, ← multifusion c (blockInputs f o x) hc u N hu]
  let move (i : A × Mode r) := ((c (f i.1), o i.1), i.2)
  have he : (List.ofFn (fun j =>
      (blockInputs f o x j).map (fun z => ((c j, z.1), z.2)))).flatten =
      ((List.finRange n).flatMap (fun j => (fiberList f j).flatMap (marksAt x))).map move := by
    rw [List.ofFn_eq_map, List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    simp only [blockInputs, List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    have hij : f i = j := by simpa [fiberList] using hi
    simp [marksAt, move, Function.comp_def, hij]
  rw [he, wick_map]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open scoped Classical
variable {F : Type} [Field F] {r : ℕ} {s : Finset F}

def stationary (c : s) (a : Wedge r) (ys : List (s × Mode r)) : F :=
  wick fieldKernel (a.val.map (c.val, ·) ++ spectators ys)

def moving (c : s) (a x : Wedge r) (ys : List (s × Mode r)) (z : F) : F :=
  wick fieldKernel ((triple c a.val x.val ys).map (atPoint z))

private theorem fusion_odd (a x b : Wedge r) (h : (energy a.val + energy x.val + energy b.val) % 2 = 1) :
    fusion F a.val x.val b.val = 0 := by
  apply wick_odd
  simp only [marks, List.length_append, List.length_map, List.length_reverse]
  have := energy_mod_two a.val
  have := energy_mod_two x.val
  have := energy_mod_two b.val
  omega

theorem recover_level (c : s) (T : Finset F) (hT : Disjoint T s) (e m e' w : ℕ)
    (bound : s.card * ((e + m + w) / 2) < T.card) :
    ∃ f : T → F, ∀ (a : Level r e) (x : Wedge r) (ys : List (s × Mode r)),
      energy x.val = m → (∀ y ∈ ys, y.1 ≠ c) → weight ys = w →
      (∑ b : Level r e', fusion F a.val.val x.val b.val.val * stationary c b.val ys) =
        ∑ z : T, f z * moving c a.val x ys z := by
  by_cases h : (e + m + e') % 2 = 1
  · refine ⟨0, fun a x ys hx _ _ => ?_⟩
    have hb (b : Level r e') : fusion F a.val.val x.val b.val.val = 0 :=
      fusion_odd _ _ _ (by rw [a.property, hx, b.property]; exact h)
    simp [hb]
  let j : ℤ := ((e' : ℤ) - e - m) / 2
  let H := (e + m + w) / 2
  obtain ⟨f, hf⟩ := recover_fusion (r := r) c T hT H bound j
  refine ⟨f, fun a x ys hx hy hw => ?_⟩
  have eqn := hf a.val.val x.val ys hy (by rw [weight_triple, a.property, hx, hw])
  have he : (energy a.val.val : ℤ) + energy x.val + 2 * j = e' := by
    rw [a.property, hx]
    unfold j
    omega
  dsimp only at eqn
  rw [he, ite_eq_right (by omega), Int.toNat_natCast] at eqn
  exact eqn

def lowering (F : Type) [Field F] (r : ℕ) : (Wedge r →₀ F) →ₗ[F] (Wedge r →₀ F) :=
  (seam F r).choose

theorem cross_seam (r : ℕ) :
    let S := lowering F r;
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ (s : Finset F) (c : s) (T : Finset F), Disjoint T s →
      ∀ e m e' w : ℕ, s.card * ((e' + m + w) / 2) < T.card →
      ∃ f : ℕ → T → F, ∀ (b : Level r e') (x : Level r m) (ys : List (s × Mode r)),
        (∀ y ∈ ys, y.1 ≠ c) → weight ys = w →
        (∑ a : Level r e, fusion F a.val.val x.val.val b.val.val * stationary c a.val ys) =
        (S (Finsupp.single x.val 1)).sum (fun y q =>
          q * ∑ z : T, f (energy y.val) z * moving c b.val y ys z) := by
  intro S
  obtain ⟨hs, he⟩ := (seam F r).choose_spec
  refine ⟨hs, ?_⟩
  intro s c T hd e m e' w hw
  have hb (t : ℕ) : s.card * ((e' + min t m + w) / 2) < T.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hw
  choose f hf using fun t => recover_level (r := r) c T hd e' (min t m) e w (hb t)
  refine ⟨f, fun b x ys hy hw' => ?_⟩
  let u := S (Finsupp.single x.val 1)
  have e₁ (a : Level r e) : fusion F a.val.val x.val.val b.val.val =
      ∑ y ∈ u.support, u y * fusion F b.val.val y.val a.val.val := by
    have ht := DFunLike.congr_fun (he a.val b.val) (Finsupp.single x.val 1)
    simp only [entry, Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply] at ht
    exact ht
  simp only [e₁, Finset.sum_mul, mul_assoc, Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hym
  have hle := (hs x.val y hym).1.trans_eq x.property
  rw [← Finset.mul_sum, hf (energy y.val) b y ys (min_eq_left hle).symm hy hw']

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial
open scoped Classical
variable {F : Type} [Field F] {r t : ℕ} {A B C : Finset F}

def fusedEnergy (e m : ℕ) (i : ℤ) : ℤ := (e : ℤ) + m + 2 * i

theorem seam_drop (P e m n H d : ℕ) (j : ℤ) (v : ℤ × ℤ) (hv : v ∈ pairs P d 0 j)
    (hj : (P * m + n + 2 * P * H : ℕ) ≤ -j) :
    P * fusedEnergy e m v.1 + (P * m + n + 2 * P * H : ℕ) ≤ (P : ℤ) * e := by
  obtain ⟨eq, _, pos⟩ := mem_pairs hv
  unfold fusedEnergy
  push_cast at hj pos ⊢
  have h : (0 : ℤ) ≤ (2 : ℤ) * P * H := by positivity
  linarith only [eq, pos, hj, h, Int.natCast_nonneg n]

def sphereCoeff (z : F) (xs : List (Option A × Mode r)) (i : ℤ) : F :=
  (laurent z (numerator A xs) (denominatorPoly A xs)).coeff i

def pairedCoeff (P : ℕ) (z : F) (xs : List (Option A × Mode r)) (ys : List (Option B × Mode t))
    (j : ℤ) : F :=
  (laurent z (coupled P (numerator A xs) (numerator B ys))
    (coupled P (denominatorPoly A xs) (denominatorPoly B ys))).coeff j

theorem coeff_at_seam (p l : ℕ) [ExpChar F p] (z : F) (ha : z ^ (p ^ l) ∈ A) (hb : z ∉ B)
    (xs : List (Option A × Mode r)) (ys : List (Option B × Mode t)) (j : ℤ) :
    pairedCoeff (p ^ l) z xs ys j =
      ∑ v ∈ pairs (p ^ l) (weight xs / 2) 0 j,
        sphereCoeff (z ^ (p ^ l)) xs v.1 * sphereCoeff z ys v.2 := by
  let q := poles (A.erase (z ^ (p ^ l))) (fun _ => weight xs / 2)
  have hq : q.eval (z ^ (p ^ l)) ≠ 0 := poles_eval _ (Finset.notMem_erase _ _)
  have hB : (denominatorPoly B ys).eval z ≠ 0 := poles_eval _ hb
  have h := coupled_coeff p l z (numerator A xs) (numerator B ys) q (denominatorPoly B ys)
    (weight xs / 2) 0 hq hB j
  have hA : (X - Polynomial.C (z ^ (p ^ l))) ^ (weight xs / 2) * q = denominatorPoly A xs :=
    (poles_split _ ha).symm
  simpa only [hA, pow_zero, one_mul, pairedCoeff, sphereCoeff] using h

theorem recover_sphere (V : Finset F) (hV : Disjoint V B) (d : ℕ)
    (bound : B.card * d < V.card) (z : F) (i : ℤ) :
    ∃ g : V → F, ∀ ys : List (Option B × Mode t), weight ys / 2 = d →
      sphereCoeff z ys i = ∑ y : V, g y * wick fieldKernel (ys.map (atPoint y.val)) := by
  let q := poles B (fun _ => d)
  obtain ⟨g, hg⟩ := recover_coefficient V q (fun _ hy => poles_eval _ (Finset.disjoint_left.mp hV hy))
    q.natDegree (by simpa [q, degree_poles] using bound) z i
  refine ⟨g, fun ys he => ?_⟩
  have h : denominatorPoly B ys = q := by unfold denominatorPoly; rw [he]
  rw [← h] at hg
  rw [sphereCoeff, hg _ (degree_numerator B ys)]
  exact Finset.sum_congr rfl fun y _ =>
    congrArg (g y * ·) (eval_sphere B ys y.val (Finset.disjoint_left.mp hV y.property))

def sew (r : ℕ) (e : ℤ) (left right : Wedge r → F) : F :=
  if e < 0 then 0 else ∑ a : Level r e.toNat, left a.val * right a.val

theorem sew_nat (e : ℕ) (left right : Wedge r → F) :
    sew r (e : ℤ) left right = ∑ a : Level r e, left a.val * right a.val := by
  simp [sew]

private theorem sew_fusion {m : ℕ} (c : A) (ys : List (A × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c)
    (x : Level r m) (e : ℕ) (i : ℤ) (right moved : Wedge r → F)
    (h : ∀ b : Level r (fusedEnergy e m i).toNat,
      (∑ a : Level r e, fusion F a.val.val x.val.val b.val.val * right a.val) = moved b.val) :
    sew r e (fun a => sphereCoeff c.val (triple c a.val x.val.val ys) i) right =
      sew r (fusedEnergy e m i) (fun b => stationary c b ys) moved := by
  let t := fusedEnergy e m i
  have hc (a : Level r e) :
      sphereCoeff c.val (triple c a.val.val x.val.val ys) i =
        if t < 0 then 0 else ∑ b : Level r t.toNat,
          fusion F a.val.val x.val.val b.val.val * stationary c b.val ys := by
    rw [sphereCoeff, coeff_fusion c _ _ _ hy, a.property, x.property]
    rfl
  rw [sew_nat]
  simp only [hc]
  change _ = sew r t _ _
  by_cases neg : t < 0
  · simp [sew, neg]
  simp only [sew, ite_eq_right neg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← h b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def transported (c : C) (V : Finset F) (S : (Wedge r →₀ F) →ₗ[F] (Wedge r →₀ F))
    (f : ℕ → V → F) (x : Wedge r) (ys : List (C × Mode r)) (b : Wedge r) : F :=
  (S (Finsupp.single x 1)).sum (fun y q =>
    q * ∑ z : V, f (energy y.val) z * moving c b y ys z)

theorem seam_step (p l : ℕ) [ExpChar F p] (z : F) (ha : z ^ (p ^ l) ∈ A) (hb : z ∉ B)
    (c : C) (U V : Finset F) (hU : Disjoint U B) (hV : Disjoint V C)
    (e m n H u v w : ℕ) (hB : B.card * ((n + v) / 2) < U.card)
    (hC : C.card * ((e + m + w) / 2) < V.card) :
    let P := p ^ l
    let d : A := ⟨z ^ P, ha⟩
    let S := lowering F r
    ∃ (f : ℕ → ℕ → V → F) (g : ℤ → U → F),
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ (j : ℤ), (P * m + n + 2 * P * H : ℕ) ≤ -j →
      ∀ (x : Level r m) (ys : List (A × Mode r)) (bs : List (Option B × Mode t))
        (fs : List (C × Mode r)), (∀ y ∈ ys, y.1 ≠ d) → (∀ y ∈ fs, y.1 ≠ c) →
        weight ys = u → weight bs = n + v → weight fs = w →
        sew r e (fun a => pairedCoeff P z (triple d a.val x.val.val ys) bs j)
          (fun a => stationary c a fs) =
          ∑ q ∈ pairs P ((e + m + u) / 2) 0 j,
            let E := fusedEnergy e m q.1
            sew r E (fun b => stationary d b ys) (transported c V S (f E.toNat) x.val fs) *
              ∑ y : U, g q.2 y * wick fieldKernel (bs.map (atPoint y.val)) := by
  intro P d S
  obtain ⟨hs, ht⟩ := cross_seam (F := F) r
  have hx (E : ℕ) (he : E ≤ e) : C.card * ((E + m + w) / 2) < V.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hC
  choose! f hf using fun E he => ht C c V hV e m E w (hx E he)
  choose g hg using fun j => recover_sphere (t := t) U hU ((n + v) / 2) hB z j
  refine ⟨f, g, hs, ?_⟩
  intro j hj x ys bs fs hy hfs hu hv hw
  let left (a : Wedge r) := triple d a.val x.val.val ys
  let I := pairs P ((e + m + u) / 2) 0 j
  have h (a : Level r e) : pairedCoeff P z (left a.val) bs j =
      ∑ q ∈ I, sphereCoeff d.val (left a.val) q.1 * sphereCoeff z bs q.2 := by
    rw [coeff_at_seam p l z ha hb, weight_triple, a.property, x.property, hu]
  rw [sew_nat]
  change (∑ a : Level r e, pairedCoeff P z (left a.val) bs j * stationary c a.val fs) = _
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have he : (fusedEnergy e m q.1).toNat ≤ e := by
    have drop := seam_drop P e m n H _ j q hq hj
    have hp : (0 : ℤ) < P := by exact_mod_cast expChar_pow_pos F p l
    have le : (P : ℤ) * fusedEnergy e m q.1 ≤ P * e := by omega
    have := le_of_mul_le_mul_left le hp
    omega
  have eqn := sew_fusion d ys hy x e q.1 (fun a => stationary c a fs)
    (transported c V S (f _) x.val fs) (fun b => hf _ he b x fs hfs hw)
  rw [sew_nat] at eqn
  rw [← eqn, ← hg q.2 bs (by rw [hv]), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {r t : ℕ} {A B : Finset F}

def powered (P : ℕ) (s : Finset F) : Finset F := s.image (· ^ P)

def poleOrder (P d e : ℕ) (B : Finset F) (z : F) : ℕ :=
  P * d + if z ∈ B then e else 0

variable (p l : ℕ) [ExpChar F p]

theorem power_injective : Function.Injective (fun z : F => z ^ (p ^ l)) := by
  intro x y h
  dsimp only at h
  apply sub_eq_zero.mp
  by_contra ne
  apply pow_ne_zero (p ^ l) ne
  rw [sub_pow_expChar_pow, h, sub_self]

theorem paired_poles (S B : Finset F) (h : B ⊆ S) (d e : ℕ) :
    coupled (p ^ l) (poles (powered (p ^ l) S) (fun _ => d)) (poles B (fun _ => e)) =
      poles S (poleOrder (p ^ l) d e B) := by
  have hA : (poles (powered (p ^ l) S) (fun _ => d)).comp (X ^ (p ^ l)) =
      poles S (fun _ => p ^ l * d) := by
    unfold poles powered
    rw [prod_image (power_injective p l).injOn, Polynomial.prod_comp]
    refine prod_congr rfl fun z _ => ?_
    rw [pow_comp, sub_comp, X_comp, C_comp, map_pow, ← sub_pow_expChar_pow, pow_mul]
  have hB : poles B (fun _ => e) = poles S (fun z => if z ∈ B then e else 0) := by
    unfold poles
    rw [← prod_subset h (fun z _ hz => by simp [hz])]
    exact prod_congr rfl fun z hz => by simp [hz]
  rw [coupled, hA, hB]
  unfold poles poleOrder
  simp only [pow_add, prod_mul_distrib]

private theorem degree_pair (P : ℕ) (hP : P ≠ 0) (xs : List (Option A × Mode r))
    (ys : List (Option B × Mode t)) :
    (coupled P (numerator A xs) (numerator B ys)).natDegree ≤
      (coupled P (denominatorPoly A xs) (denominatorPoly B ys)).natDegree := by
  have monic (S : Finset F) (H : ℕ) : (poles S (fun _ => H)).Monic :=
    monic_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow H
  have hA : ((denominatorPoly A xs).comp (X ^ P)).Monic :=
    (monic A _).comp (monic_X.pow P) (by simp [hP])
  have hB : (denominatorPoly B ys).Monic := monic B _
  unfold coupled
  rw [natDegree_mul hA.ne_zero hB.ne_zero]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_comp, natDegree_comp]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (degree_numerator A xs)) (degree_numerator B ys)

theorem paired_reconstruction {S seams : Finset F} (hB : B ⊆ S) (hs : seams ⊆ S)
    {collector : F} (hc : collector ∈ S) (hc' : collector ∉ seams)
    (g L : ℕ) (hg : seams.card ≤ g) (d e : ℕ) (z : F) (hz : z ∉ S) :
    let P := p ^ l
    let D := poleOrder P d e B
    ∃ c : (Σ y : S, Fin (orders seams collector D g L y.val)) → F,
      ∀ (xs : List (Option (powered P S) × Mode r)) (ys : List (Option B × Mode t)),
        weight xs / 2 = d → weight ys / 2 = e →
        wick fieldKernel (xs.map (atPoint (z ^ P))) * wick fieldKernel (ys.map (atPoint z)) =
          ∑ i, c i * pairedCoeff P i.1.val xs ys ((i.2.val : ℤ) - D i.1.val) := by
  intro P D
  obtain ⟨c, h⟩ := reconstruct_motion hs hc hc' D hg L z
  refine ⟨c, fun xs ys hd he => ?_⟩
  let A := powered P S
  have hA : z ^ P ∉ A := by
    intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp h
    exact hz (power_injective p l he ▸ hx)
  have eqn : coupled P (denominatorPoly A xs) (denominatorPoly B ys) = poles S D := by
    rw [denominatorPoly, denominatorPoly, hd, he]
    exact paired_poles p l S B hB d e
  rw [← eqn] at h
  have key := h _ (degree_pair P (expChar_pow_pos F p l).ne' xs ys)
  rw [← eval_sphere _ _ _ hA, ← eval_sphere _ _ _ (fun h => hz (hB h))]
  simpa only [pairedCoeff, coupled, eval_mul, eval_comp, eval_pow, eval_X,
    div_mul_div_comm] using key

theorem insertion_energy (P a b x y d e : ℕ) (j : ℤ) (v : ℤ × ℤ) (hv : v ∈ pairs P d e j) :
    (P : ℤ) * fusedEnergy a x v.1 + fusedEnergy b y v.2 =
      (P * a + b : ℕ) + (P * x + y : ℕ) + 2 * j := by
  unfold fusedEnergy
  push_cast
  linear_combination 2 * (mem_pairs hv).1

def fusedAt (c : A) (a x : Wedge r) (ys : List (A × Mode r)) (i : ℤ) : F :=
  sew r (fusedEnergy (energy a.val) (energy x.val) i)
    (fun b => fusion F a.val x.val b.val) (fun b => stationary c b ys)

private theorem sphereCoeff_eq (c : A) (a x : Wedge r) (ys : List (A × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (i : ℤ) :
    sphereCoeff c.val (triple c a.val x.val ys) i = fusedAt c a x ys i :=
  coeff_fusion c a.val x.val ys hy i

theorem insertion_step (z : F) (hA : z ^ (p ^ l) ∈ A) (hB : z ∈ B)
    (a x : Wedge r) (b y : Wedge t) (ys : List (A × Mode r)) (ws : List (B × Mode t))
    (hy : ∀ i ∈ ys, i.1 ≠ ⟨z ^ (p ^ l), hA⟩) (hw : ∀ i ∈ ws, i.1 ≠ ⟨z, hB⟩) (j : ℤ) :
    let c : A := ⟨z ^ (p ^ l), hA⟩
    let f : B := ⟨z, hB⟩
    let u := triple c a.val x.val ys
    let v := triple f b.val y.val ws
    pairedCoeff (p ^ l) z u v j =
      ∑ q ∈ pairs (p ^ l) (weight u / 2) (weight v / 2) j,
        fusedAt c a x ys q.1 * fusedAt f b y ws q.2 := by
  intro c f u v
  let d := weight u / 2
  let e := weight v / 2
  let q₁ := poles (A.erase (z ^ (p ^ l))) (fun _ => d)
  let q₂ := poles (B.erase z) (fun _ => e)
  have h₁ : q₁.eval (z ^ (p ^ l)) ≠ 0 := poles_eval _ (notMem_erase _ _)
  have h₂ : q₂.eval z ≠ 0 := poles_eval _ (notMem_erase _ _)
  have h := coupled_coeff p l z (numerator A u) (numerator B v) q₁ q₂ d e h₁ h₂ j
  have ha : (X - C (z ^ (p ^ l))) ^ d * q₁ = denominatorPoly A u := (poles_split _ hA).symm
  have hb : (X - C z) ^ e * q₂ = denominatorPoly B v := (poles_split _ hB).symm
  dsimp only at h
  rw [ha, hb] at h
  unfold pairedCoeff
  rw [h]
  exact sum_congr rfl fun q _ =>
    congrArg₂ (· * ·) (sphereCoeff_eq c a x ys hy q.1) (sphereCoeff_eq f b y ws hw q.2)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {S T : Finset F} {r t : ℕ}
variable {a : Option S → ℕ} {b : Option T → ℕ}

def rest (z : S) (x : States r a) : List (S × Mode r) :=
  (univ.erase z).toList.flatMap (marksAt (fun j => x (some j)))

def restWeight (z : S) (a : Option S → ℕ) := ∑ j ∈ univ.erase z, a (some j)

omit [Field F] in
theorem weight_rest (z : S) (x : States r a) : weight (rest z x) = restWeight z a := by
  rw [rest, weight_list, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

omit [Field F] in
theorem rest_avoids (z : S) (x : States r a) : ∀ y ∈ rest z x, y.1 ≠ z := by
  intro y hy
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact (mem_erase.mp (mem_toList.mp hi)).1

def front (z : S) (x : States r a) : List (Option S × Mode r) :=
  triple z (x (some z)).val.val (x none).val.val (rest z x)

omit [Field F] in
theorem weight_front (z : S) (x : States r a) : weight (front z x) = weight (inputs x) := by
  rw [front, weight_triple, (x (some z)).property, (x none).property, weight_rest,
    weight_inputs, Fintype.sum_option]
  unfold restWeight
  have := sum_erase_add univ (fun i => a (some i)) (mem_univ z)
  omega

omit [Field F] in
theorem front_update (z : S) (x : States r a) (v : Level r (a (some z))) :
    front z (Function.update x (some z) v) = triple z v.val.val (x none).val.val (rest z x) := by
  have he : rest z (Function.update x (some z) v) = rest z x := by
    apply List.flatMap_congr
    intro i hi
    have hn : some i ≠ some z := by simpa using (mem_erase.mp (mem_toList.mp hi)).1
    simp [marksAt, hn]
  rw [front, he, Function.update_self, Function.update_of_ne (by simp : none ≠ some z)]

private theorem ordered (z : S) (a : Option S → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ x : States r a, numerator S (inputs x) = C c * numerator S (front z x) := by
  let l := some z :: none :: (univ.erase z).toList.map some
  have h : univ.toList.Perm l := by
    have hl : l.Nodup := by simp [l, List.nodup_map_iff (Option.some_injective _), nodup_toList]
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) hl).mpr
    rintro (_ | i) <;> simp [l, eq_or_ne]
  obtain ⟨n, hn⟩ := wick_perm_sites (R := F[X]) (r := r) a h
  refine ⟨(-1) ^ n, by simp, fun x => ?_⟩
  have hh := hn _ (Routing.polynomial_skew (trajectories S)) x []
  simpa [l, numerator, Routing.correlatorPoly, front, triple, inputs, marksAt, rest,
    List.flatMap_map, List.map_flatMap, Function.comp_def] using hh

theorem coeff_scale (z c : F) (p q : F[X]) (j : ℤ) :
    (laurent z (C c * p) q).coeff j = c * (laurent z p q).coeff j := by
  simp only [laurent, taylor_mul, taylor_C, Polynomial.coe_mul, Polynomial.coe_C, map_mul,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, mul_div_assoc, HahnSeries.coeff_single_mul,
    sub_zero]

theorem reorder_left (z : S) (a : Option S → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ (x : States r a) (P : ℕ) (u : F) (ys : List (Option T × Mode t)) (j : ℤ),
      pairedCoeff P u (inputs x) ys j = c * pairedCoeff P u (front z x) ys j := by
  obtain ⟨c, hc, he⟩ := ordered (r := r) z a
  refine ⟨c, hc, fun x P u ys j => ?_⟩
  simp only [pairedCoeff, he, denominatorPoly, weight_front, coupled, mul_comp, C_comp, mul_assoc,
    coeff_scale]

theorem reorder_right (z : T) (b : Option T → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ (y : States t b) (P : ℕ) (u : F) (xs : List (Option S × Mode r)) (j : ℤ),
      pairedCoeff P u xs (inputs y) j = c * pairedCoeff P u xs (front z y) j := by
  obtain ⟨c, hc, he⟩ := ordered (r := t) z b
  refine ⟨c, hc, fun y P u xs j => ?_⟩
  simp only [pairedCoeff, he, denominatorPoly, weight_front, coupled]
  rw [mul_left_comm _ (C c), coeff_scale]

theorem table_seam {B : Finset F} (p l : ℕ) [ExpChar F p] (z : F) (hz : z ^ (p ^ l) ∈ S)
    (hz' : z ∉ T) (c : B) (U V : Finset F) (hU : Disjoint U T) (hV : Disjoint V B)
    (a : Option S → ℕ) (b : Option T → ℕ) (H w : ℕ)
    (ht : T.card * ((∑ i, b i) / 2) < U.card)
    (hb : B.card * ((a (some ⟨z ^ (p ^ l), hz⟩) + a none + w) / 2) < V.card) :
    let P := p ^ l
    let d : S := ⟨z ^ P, hz⟩
    let e := a (some d)
    let m := a none
    ∃ (q : F) (L : (Wedge r →₀ F) →ₗ[F] (Wedge r →₀ F)) (f : ℕ → ℕ → V → F) (g : ℤ → U → F),
      q ≠ 0 ∧ (∀ x y : Wedge r, y ∈ (L (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ (j : ℤ), (P * m + b none + 2 * P * H : ℕ) ≤ -j →
      ∀ (I : Type) (_ : Fintype I) (W : I → F) (x : I → States r a) (y : I → States t b)
        (fs : I → List (B × Mode r)), (∀ i k, k ∈ fs i → k.1 ≠ c) → (∀ i, weight (fs i) = w) →
        (∑ i, W i * ∑ h : Level r e,
          pairedCoeff P z (inputs (Function.update (x i) (some d) h)) (inputs (y i)) j *
            stationary c h.val (fs i)) =
          q * ∑ v ∈ pairs P ((e + m + restWeight d a) / 2) 0 j,
            let E := fusedEnergy e m v.1
            ∑ i, W i * (sew r E (fun h => stationary d h (rest d (x i)))
              (transported c V L (f E.toNat) (x i none).val (fs i)) *
              ∑ s : U, g v.2 s * wick fieldKernel ((inputs (y i)).map (atPoint s.val))) := by
  intro P d e m
  obtain ⟨q, hq, hr⟩ := reorder_left (r := r) (T := T) (t := t) d a
  rw [Fintype.sum_option] at ht
  let L := lowering F r
  obtain ⟨f, g, hL, h⟩ := seam_step (r := r) (t := t) p l z hz hz' c U V hU hV
    e m (b none) H (restWeight d a) _ w ht hb
  refine ⟨q, L, f, g, hq, hL, ?_⟩
  intro j hj I _ W x y fs hf hw
  have hv (i : I) := h j hj (x i none) (rest d (x i)) (inputs (y i)) (fs i)
    (rest_avoids d (x i)) (hf i) (weight_rest d (x i))
    (by rw [weight_inputs, Fintype.sum_option]) (hw i)
  simp only [hr, front_update, mul_assoc q, ← mul_sum]
  have eval (i : I) := (sew_nat e (fun a => pairedCoeff P z
    (triple d a.val (x i none).val.val (rest d (x i))) (inputs (y i)) j)
    (fun a => stationary c a (fs i))).symm.trans (hv i)
  simp only [eval, mul_left_comm _ q, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]

theorem table_insertion (p l : ℕ) [ExpChar F p] (z : F) (hz : z ^ (p ^ l) ∈ S) (hz' : z ∈ T)
    (a : Option S → ℕ) (b : Option T → ℕ) :
    let P := p ^ l
    let c : S := ⟨z ^ P, hz⟩
    let d : T := ⟨z, hz'⟩
    ∃ q : F, q ≠ 0 ∧ ∀ (j : ℤ) (I : Type) (_ : Fintype I) (W : I → F)
      (x : I → States r a) (y : I → States t b),
      (∑ i, W i * pairedCoeff P z (inputs (x i)) (inputs (y i)) j) =
        q * ∑ v ∈ pairs P ((∑ i, a i) / 2) ((∑ i, b i) / 2) j, ∑ i, W i *
          (fusedAt c (x i (some c)).val (x i none).val (rest c (x i)) v.1 *
           fusedAt d (y i (some d)).val (y i none).val (rest d (y i)) v.2) := by
  intro P c d
  obtain ⟨q, hq, hr⟩ := reorder_left (r := r) (T := T) (t := t) c a
  obtain ⟨u, hu, hs⟩ := reorder_right (r := r) (S := S) (t := t) d b
  refine ⟨q * u, mul_ne_zero hq hu, ?_⟩
  intro j I _ W x y
  have H (i : I) : pairedCoeff P z (front c (x i)) (front d (y i)) j =
      ∑ v ∈ pairs P ((∑ i, a i) / 2) ((∑ i, b i) / 2) j,
        fusedAt c (x i (some c)).val (x i none).val (rest c (x i)) v.1 *
        fusedAt d (y i (some d)).val (y i none).val (rest d (y i)) v.2 := by
    rw [← weight_inputs (x i), ← weight_inputs (y i), ← weight_front c, ← weight_front d]
    exact insertion_step p l z hz hz' _ _ _ _ _ _ (rest_avoids c _) (rest_avoids d _) j
  simp only [hr, hs, H, ← mul_assoc q u, mul_left_comm _ (q * u), ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset
open scoped Classical

variable {A F R : Type*} [Fintype A] [Field F] [CommRing R] [Algebra F R] {r n : ℕ}

abbrev Pattern (n N : ℕ) := Fin n → Fin (N + 1)

private def regroup (r n N : ℕ) :
    (Σ t : Pattern n N, States r (fun i => (t i).val)) ≃ (Fin n → LevelLE r N) := by
  let f (z : Σ t : Pattern n N, States r (fun i => (t i).val)) (j : Fin n) : LevelLE r N :=
    ⟨(z.2 j).val, (z.2 j).2.le.trans (Nat.le_of_lt_succ (z.1 j).isLt)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨s, y⟩ h
    have he (j) : (x j).val = (y j).val := congrArg Subtype.val (congrFun h j)
    have hts : t = s := by
      funext j
      apply Fin.ext
      exact (x j).2.symm.trans ((congrArg (fun w : Wedge r => energy w.val) (he j)).trans (y j).2)
    subst s
    have : x = y := funext fun j => Subtype.ext (he j)
    rw [this]
  · intro y
    let t (j : Fin n) : Fin (N + 1) := ⟨energy (y j).val.val, Nat.lt_succ_of_le (y j).2⟩
    exact ⟨⟨t, fun j => ⟨(y j).val, rfl⟩⟩, rfl⟩

def outerForm (c : Fin n → F) {g : Fin n → ℕ} (b : States r g) : F :=
  wick fieldKernel (List.ofFn (fun j => (b j).val.val.map (c j, ·))).flatten

def fusedTerm {e : A → ℕ} (c : Fin n → F) (f : A → Fin n) (o : A → F) (g : Fin n → ℕ)
    (x : States r e) : F :=
  ∑ b : States r g, (∏ j, blockCoeff (blockInputs f o x j) (b j).val) * outerForm c b

theorem fusion_terms {e : A → ℕ} (c : Fin n → F) (hc : Function.Injective c)
    (f : A → Fin n) (o : A → F) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    ∃ s : F, ∀ x : States r e, wick (clusterKernel u N (c ∘ f) o) (inputs x) =
      ∑ t : Pattern n N, u ^ (∑ j, (t j).val) *
        algebraMap F R (s * fusedTerm c f o (fun j => (t j).val) x) := by
  obtain ⟨s, hs⟩ := grouped_fusion (r := r) (e := e) c hc f o u N hu
  refine ⟨s, fun x => ?_⟩
  rw [hs, ← (regroup r n N).sum_comp, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [fusedTerm, mul_sum, map_sum, map_mul]
  refine sum_congr rfl fun b _ => ?_
  have hh (j : Fin n) : ((regroup r n N ⟨t, b⟩) j).val = (b j).val := rfl
  simp only [hh, outerForm, show ∀ j, energy (b j).val.val = (t j).val from fun j => (b j).2]
  ring

theorem fused_separates {e : A → ℕ} (c : Fin n → F)
    (f : A → Fin n) (o : A → F) (g : Fin n → ℕ) (j : Fin n) :
    ∃ L R : Level r (g j) → States r e → F,
      (∀ x, fusedTerm c f o g x = ∑ t, L t x * R t x) ∧
      (∀ t x y, (∀ i, f i = j → x i = y i) → L t x = L t y) ∧
      (∀ t x y, (∀ i, f i ≠ j → x i = y i) → R t x = R t y) := by
  let fac (i : Fin n) (w : Level r (g i)) (x : States r e) := blockCoeff (blockInputs f o x i) w.val
  let rest (b : States r g) (x : States r e) :=
    (∏ i ∈ univ.erase j, fac i (b i) x) * outerForm c b
  refine ⟨fac j, fun t x => ∑ b with b j = t, rest b x, ?_, ?_, ?_⟩
  · intro x
    rw [fusedTerm, ← sum_fiberwise univ (fun b : States r g => b j)]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [← (mem_filter.mp hb).2, ← mul_prod_erase _ _ (mem_univ j), mul_assoc]
  · intro t x y h
    unfold fac
    rw [blockInputs_eq f o x y j h]
  · intro t x y h
    refine sum_congr rfl fun b _ => ?_
    unfold rest
    congr 1
    refine prod_congr rfl fun i hi => ?_
    unfold fac
    rw [blockInputs_eq f o x y i (fun a ha => h a (ha ▸ (mem_erase.mp hi).1))]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T]

theorem ordinary_mono {D E : ℝ} (h : D ≤ E) : ordinary K S D ⊆ ordinary K S E := by
  rintro P ⟨d, ⟨hd, hd'⟩, f, hf, rfl⟩
  exact ⟨d, ⟨hd, hd'.trans h⟩, f, hf, rfl⟩

private theorem linear_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ (n + 1 : ℝ) * b ^ n) : a ≤ b :=
  TensorSpectrum.le_of_pow_le_polynomial_mul_pow b a 1 1 hb ha zero_lt_one zero_le_one
    (fun n _ => by simpa only [Real.rpow_one, one_mul] using h n)

theorem normalize_hom {R : Type*} [CommSemiring R] [PartialOrder R]
    (hadd : ∀ x y z : R, x ≤ y → x + z ≤ y + z) (hz0 : ∀ x : R, 0 ≤ x)
    (g : R →* ℝ)
    (hm : Monotone g) (hz : g 0 = 0) (ha : ∀ a b, g (a + b) ≤ g a + g b)
    {p : ℝ} (hp : 0 < p) (hn : ∀ n : ℕ, g n = (n : ℝ) ^ p) :
    ∃ f : R →+* ℝ, Monotone f ∧ ∀ a, f a = g a ^ p⁻¹ := by
  have h0 (a) : 0 ≤ g a := hz ▸ hm (hz0 a)
  let j : R →* ℝ :=
    { toFun := fun a => g a ^ p⁻¹
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' := fun a b => by rw [g.map_mul, Real.mul_rpow (h0 a) (h0 b)] }
  have j0 (a) : 0 ≤ j a := Real.rpow_nonneg (h0 a) _
  have jm : Monotone j := fun a _ h =>
    Real.rpow_le_rpow (h0 a) (hm h) (inv_nonneg.mpr hp.le)
  have jn (n : ℕ) : j n = (n : ℝ) := by
    change g n ^ p⁻¹ = _
    rw [hn, Real.rpow_rpow_inv (Nat.cast_nonneg _) hp.ne']
  have sum_le (U : Finset ℕ) (A : ℕ → R) :
      g (∑ i ∈ U, A i) ≤ ∑ i ∈ U, g (A i) := by
    induction U using Finset.induction_on with
    | empty => simp [hz]
    | insert i U hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ha _ _).trans (add_le_add le_rfl ih)
  have ja (x y : R) : j (x + y) = j x + j y := by
    let A (n i : ℕ) := x ^ i * y ^ (n - i) * (n.choose i : R)
    let U (n : ℕ) := Finset.range (n + 1)
    have e (n : ℕ) : (x + y) ^ n = ∑ i ∈ U n, A n i := add_pow x y n
    have e' (n : ℕ) : (j x + j y) ^ n = ∑ i ∈ U n, j (A n i) := by
      simp only [A, U, j.map_mul, map_pow, jn, add_pow]
    have hs := add_nonneg (j0 x) (j0 y)
    apply le_antisymm
    · apply (Real.rpow_inv_le_iff_of_pos (h0 _) hs hp).mpr
      apply linear_loss (h0 _) (Real.rpow_nonneg hs _)
      intro n
      rw [← map_pow, e, Real.rpow_pow_comm hs]
      refine (sum_le _ _).trans ?_
      have hl (i : ℕ) (hi : i ∈ U n) : g (A n i) ≤ ((j x + j y) ^ n) ^ p := by
        apply (Real.rpow_inv_le_iff_of_pos (h0 _) (pow_nonneg hs n) hp).mp
        change j (A n i) ≤ _
        rw [e']
        exact Finset.single_le_sum (fun i _ => j0 (A n i)) hi
      simpa [U, nsmul_eq_mul] using Finset.sum_le_card_nsmul (U n) _ _ hl
    · apply linear_loss hs (j0 _)
      intro n
      rw [e', ← map_pow, e]
      have hl (i : ℕ) (hi : i ∈ U n) : j (A n i) ≤ j (∑ t ∈ U n, A n t) := by
        apply jm
        rw [← Finset.add_sum_erase (U n) (A n) hi, add_comm]
        exact (zero_add _).symm.trans_le (hadd 0 _ (A n i) (hz0 _))
      simpa [U, nsmul_eq_mul] using Finset.sum_le_card_nsmul (U n) _ _ hl
  exact ⟨{ j with map_add' := ja, map_zero' := by simpa using jn 0 }, jm, fun _ => rfl⟩

open scoped NNReal in
theorem zero_ordinary [Nontrivial S] {D : ℝ} (hD : 0 ≤ D) :
    (0 : Tensor K S → ℝ) ∈ ordinary K S D := by
  have h (a b : ℕ) (hab : (a : Tensor K S) ≤ b) : (a : ℝ≥0) ≤ b :=
    Nat.cast_le.mpr ((natCast_le_iff _ _).mp hab)
  obtain ⟨g, hg, _⟩ := Spectrum.extension add_le_add_right mul_le_mul_left zero_le
    one_le exists_bound (Nat.castRingHom (Tensor K S)) (Nat.castRingHom ℝ≥0) h
  exact ⟨0, ⟨le_rfl, hD⟩, NNReal.toRealHom.comp g, hg, funext fun _ => (zero_mul _).symm⟩

variable [DecidableEq S] [DecidableEq T]

private theorem diagonal_cost [Nonempty S] (x : S → T) (c : S)
    (f : Tensor K T →+* ℝ) (hf : Monotone f) :
    Real.log (f (place x (2 : Tensor K S))) / Real.log 2 ≤ ∑ i, dist f (x i) (x c) := by
  let A := Raw.shared K (Finset.univ : Finset S) 2
  have e : ofRaw A = 2 := shared_all K 2
  have h : ofRaw A ≠ 0 := by
    have hn := natCast_le (K := K) (S := S) (by decide : 1 ≤ 2)
    rw [Nat.cast_one, Nat.cast_ofNat, ← e] at hn
    exact fun hz => one_ne_zero (le_antisymm (hn.trans_eq hz) (zero_le _))
  let y := fun _ : S => x c
  have hy : place y (ofRaw A) = 1 := by
    change place y (shared K _ _) = _
    rw [place_shared, Finset.image_const Finset.univ_nonempty (x c)]
    simpa [wire] using wire_self K (x c) (n := 2) (by decide)
  have hd := (le_abs_self _).trans (price_transport f hf A h x y)
  rw [hy, e, map_one, Real.log_one, sub_zero] at hd
  have hc (s : S) : Fintype.card (A.leg s) = 2 := Fintype.card_fin 2
  rw [div_le_iff₀ (Real.log_pos (by norm_num)), Finset.sum_mul]
  simpa only [hc, Nat.cast_ofNat, y] using hd

variable [Nontrivial S]

theorem ordinary_restrict {D E : ℝ} {P : Tensor K T → ℝ}
    (hP : P ∈ ordinary K T D) (x : S → T)
    (he : ∀ i j, P (wire K (x i) (x j) 2) ≤ E) :
    (P ∘ place x) ∈ ordinary K S (E * Fintype.card S) := by
  obtain ⟨d, ⟨hd, _⟩, f, hf, rfl⟩ := hP
  let g : Tensor K S →* ℝ :=
    { toFun := fun A => f (place x A)
      map_one' := by rw [place_one, f.map_one]
      map_mul' := fun A B => by rw [place_mul, f.map_mul] }
  have hm : Monotone g := hf.comp (place_mono x)
  have hz : g 0 = 0 := by change f (place x 0) = _; rw [place_zero, f.map_zero]
  have ha (a b) : g (a + b) ≤ g a + g b :=
    (hf (place_add_le x a b)).trans_eq (f.map_add _ _)
  have hu (n : ℕ) : g (n : Tensor K S) ≤ (n : ℝ) := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (ha _ _).trans (add_le_add ih g.map_one.le)
  obtain ⟨p, hp, _, hn⟩ := TensorSpectrum.exists_power_of_monotone_multiplicative
    (fun n => g (n : Tensor K S))
    (fun _ _ _ _ => by rw [Nat.cast_mul, g.map_mul])
    (fun _ _ _ h => hm (natCast_le h))
    (fun n h => ⟨by simpa using hm (natCast_le h), hu n⟩)
  have ep : Real.log (g 2) / Real.log 2 = p := by
    have e := hn 2 (by decide)
    simp only [Nat.cast_ofNat] at e
    rw [e, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  let c := Classical.arbitrary S
  have hb : d * p ≤ E * Fintype.card S := calc
    _ ≤ d * ∑ i, dist f (x i) (x c) :=
      mul_le_mul_of_nonneg_left (ep ▸ diagonal_cost x c f hf) hd
    _ = ∑ i, d * dist f (x i) (x c) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : S, E := Finset.sum_le_sum fun i _ => he i c
    _ = _ := by simp [mul_comm]
  rcases hp.eq_or_lt with rfl | hp
  · have ez : values d f ∘ place x = 0 := by
      funext a
      change d * (Real.log (g a) / Real.log 2) = 0
      by_cases h : a = 0
      · simp [h, hz]
      obtain ⟨n, h'⟩ := exists_bound a
      have hl : 1 ≤ g a := by simpa using hm (one_le a h)
      have hh := hm (h'.trans (natCast_le (Nat.le_succ n)))
      rw [hn (n + 1) (by omega), Real.rpow_zero] at hh
      rw [le_antisymm hh hl, Real.log_one, zero_div, mul_zero]
    rw [ez]
    exact zero_ordinary (by simpa using hb)
  · have hn' (n : ℕ) : g n = (n : ℝ) ^ p := by
      cases n with
      | zero => simp [hz, Real.zero_rpow hp.ne']
      | succ n => exact hn _ (by omega)
    obtain ⟨j, hj, ej⟩ := normalize_hom add_le_add_right zero_le g hm hz ha hp hn'
    refine ⟨d * p, ⟨mul_nonneg hd hp.le, hb⟩, j, hj, ?_⟩
    funext a
    change d * (Real.log (g a) / Real.log 2) = d * p * (Real.log (j a) / Real.log 2)
    by_cases h : a = 0
    · simp [h, hz]
    have hg : 0 < g a := price_place_pos f hf x h
    rw [ej, Real.log_rpow hg, mul_assoc, ← mul_div_assoc p, ← mul_assoc p,
      mul_inv_cancel₀ hp.ne', one_mul]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Filter Topology

def WireModels (K Y : Type) [Field K] [PseudoMetricSpace Y] : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] (z : B → Y) (D : ℝ),
    0 < D → (∀ i j, dist (z i) (z j) ≤ D) →
    ∃ P : Tensor K B → ℝ, (P = 0 ∨ P ∈ Tensor.ordinary K B (D * Fintype.card B)) ∧
      ∀ i j, P (Tensor.wire K i j 2) = dist (z i) (z j)

namespace WireModels
variable {K X Y B : Type} [Field K] [PseudoMetricSpace X] [PseudoMetricSpace Y]

private theorem point [Fintype B] [DecidableEq B] [Nontrivial B] (h : WireModels K Y) (z : B → Y) :
    ∃ d : ℝ, 0 ≤ d ∧ ∃ f : Tensor K B →+* ℝ, Monotone f ∧
      ∀ i j, dist (z i) (z j) = d * Tensor.dist f i j := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p : B × B => dist (z p.1) (z p.2))).bddAbove
  have hb (i j : B) : dist (z i) (z j) ≤ max D 1 := (hD ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  obtain ⟨P, hP, he⟩ := h B z _ (zero_lt_one.trans_le (le_max_right _ _)) hb
  have hp : P ∈ Tensor.ordinary K B (max D 1 * Fintype.card B) := by
    rcases hP with rfl | hp
    · exact Tensor.zero_ordinary (by positivity)
    · exact hp
  obtain ⟨d, hd, f, hf, rfl⟩ := hp
  exact ⟨d, hd.1, f, hf, fun i j => (he i j).symm⟩

theorem busemann (h : WireModels K Y) : Busemann Y := by
  intro t x y m a b n hx ha
  let z := ![x, y, m, a, b, n]
  obtain ⟨d, hd, f, hf, he⟩ := point h z
  change Divides t (z 0) (z 1) (z 2) at hx
  change Divides t (z 3) (z 4) (z 5) at ha
  change dist (z 2) (z 5) ≤ (1 - t.val) * dist (z 0) (z 3) + t.val * dist (z 1) (z 4)
  simp only [Divides, he] at hx ha ⊢
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have cancel {u v w : ℝ} (h : d * u = w * (d * v)) : u = w * v :=
    mul_left_cancel₀ hd.ne' (h.trans (mul_left_comm _ _ _))
  have H := Tensor.busemann f hf (cancel hx.1) (cancel hx.2) (cancel ha.1) (cancel ha.2)
  linarith only [mul_le_mul_of_nonneg_left H hd.le]

theorem cuts (h : WireModels K Y) (hc : Sphere.ShiftedCrossing K) : CutBound (dist : Y → Y → ℝ) := by
  intro x x' y y' z z' w w' t u α β ht hu ha hb hq
  let e := ![x, x', y, y', z, z', w, w']
  obtain ⟨d, hd, f, hf, he⟩ := point h e
  have H := shifted_metric hc f hf 0 1 2 3 4 5 6 7 t u α β ht hu ha hb hq
  rcases H with h | h
  · left
    change t * (dist (e 0) (e 1) - dist (e 0) (e 4) - dist (e 1) (e 5)) +
      u * (dist (e 2) (e 3) - dist (e 2) (e 4) - dist (e 3) (e 5)) ≤ α * dist (e 4) (e 5)
    simp only [he]
    linarith only [mul_le_mul_of_nonneg_left h hd]
  · right
    change t * (dist (e 0) (e 1) - dist (e 0) (e 6) - dist (e 1) (e 7)) +
      u * (dist (e 2) (e 3) - dist (e 2) (e 7) - dist (e 3) (e 6)) ≤ β * dist (e 6) (e 7)
    simp only [he]
    linarith only [mul_le_mul_of_nonneg_left h hd]

theorem limit (h : WireModels K X) (u : Ultrafilter ℕ) (x : ℕ → Y → X)
    (hh : ∀ a b, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (x n a) (x n b))
      (u : Filter ℕ) (𝓝 (dist a b))) : WireModels K Y := by
  intro B _ _ _ z D _ hz
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨0, Or.inl rfl, fun i j => ?_⟩
    rw [Subsingleton.elim i j, dist_self]
    rfl
  choose d hd f hf he using fun n => point h (x n ∘ z)
  let P (n : ℕ) := Tensor.values (((n : ℝ) + 1) * d n) (f n)
  have hp (n : ℕ) : P n ∈ Tensor.ordinary K B (((n : ℝ) + 1) * d n) :=
    ⟨_, ⟨mul_nonneg (by positivity) (hd n), le_rfl⟩, f n, hf n, rfl⟩
  have hw (i j : B) : Tendsto (fun n => P n (Tensor.wire K i j 2))
      (u : Filter ℕ) (𝓝 (dist (z i) (z j))) := by
    refine (hh _ _).congr' (Eventually.of_forall fun n => ?_)
    change ((n : ℝ) + 1) * dist ((x n ∘ z) i) ((x n ∘ z) j) =
      ((n : ℝ) + 1) * d n * Tensor.dist (f n) i j
    rw [he, mul_assoc]
  have hb : ∀ᶠ n in (u : Filter ℕ), P n ∈ Tensor.ordinary K B ((D + 1) * Fintype.card B) := by
    have hd : ∀ᶠ n in (u : Filter ℕ), ∀ i j, P n (Tensor.wire K i j 2) ≤ D + 1 :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (hw i j).eventually (eventually_le_nhds ((hz i j).trans_lt (lt_add_one D)))
    filter_upwards [hd] with n hn
    simpa only [Function.comp_def, Tensor.place_id] using Tensor.ordinary_restrict (hp n) id hn
  obtain ⟨Q, hQ, hq⟩ := (Tensor.compact_ordinary _).ultrafilter_le_nhds'
    (u.map P) (Filter.mem_map.mpr hb)
  have eq (i j : B) : Q (Tensor.wire K i j 2) = dist (z i) (z j) :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hq _) (hw i j)
  refine ⟨Q, Or.inr ?_, eq⟩
  have h' := Tensor.ordinary_restrict hQ id fun i j => (eq i j).le.trans (hz i j)
  simpa only [Function.comp_def, Tensor.place_id] using h'

end WireModels
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open scoped NNReal

variable {K L S : Type} [Field K] [Field L] [Fintype S] [DecidableEq S]

theorem map_wire (φ : K →+* L) (x y : S) (n : ℕ) :
    map φ (wire K x y n) = wire L x y n := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s j => ?_
  change Fin n at i j
  change φ (if j = Raw.port {x, y} s i then 1 else 0) = if j = Raw.port {x, y} s i then 1 else 0
  split <;> simp

omit [DecidableEq S] in
theorem extend_field_real [Nonempty S] [Algebra K L] (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    ∃ g : Tensor L S →+* ℝ, Monotone g ∧ ∀ A, g (map (algebraMap K L) A) = f A := by
  have h (A : Tensor K S) : 0 ≤ f A := by simpa using hf (zero_le A)
  let g : Tensor K S →+* ℝ≥0 :=
    { toFun := fun A => ⟨f A, h A⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b => Subtype.ext (f.map_add a b)
      map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
  obtain ⟨p, hp, he⟩ := extend_field L g hf
  exact ⟨NNReal.toRealHom.comp p, hp, fun A => congrArg NNReal.toReal (he A)⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Set

variable {K S Y : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

theorem WireModels.extend_field [PseudoMetricSpace Y] (h : WireModels K Y)
    (L : Type) [Field L] [Algebra K L] : WireModels L Y := by
  intro B _ _ _ z D hp hb
  obtain ⟨P, h | ⟨d, hd, f, hf, rfl⟩, he⟩ := h B z D hp hb
  · rw [h] at he
    exact ⟨0, Or.inl rfl, he⟩
  · obtain ⟨g, hg, eg⟩ := Tensor.extend_field_real (L := L) f hf
    refine ⟨Tensor.values d g, .inr ⟨d, hd, g, hg, rfl⟩, fun i j => ?_⟩
    rw [← he i j, Tensor.values, Tensor.values, ← eg, Tensor.map_wire]

variable [MetricSpace Y]

theorem SpectralSpace.wireModels (h : SpectralSpace K Y) : WireModels K Y := by
  intro B _ _ _ x D hd hb
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨0, .inl rfl, fun i j => by rw [Subsingleton.elim i j, dist_self]; rfl⟩
  obtain ⟨P, _, hp⟩ := h B x
  have hz (i j : B) := (hb i j).trans (show D ≤ 2 * D by linarith)
  obtain ⟨Q, hQ, _, eq⟩ := (hp D hd hb).2 B x (fun i j => by cases i <;> cases j <;> exact hz _ _)
  have he (i j : B) : Q (Tensor.wire K (.inl i) (.inl j) 2) = dist (x i) (x j) := eq _ _
  exact ⟨Q ∘ Tensor.place Sum.inl,
    .inr (Tensor.ordinary_restrict hQ Sum.inl fun i j => (he i j).le.trans (hb i j)),
    fun i j => by rw [Function.comp_apply, Tensor.place_wire, he]⟩

private structure More (Y : Type) where
  U : Type
  [finiteSites : Fintype U]
  [eqSites : DecidableEq U]
  [inh : Nonempty U]
  z : U → Y

instance proofInstance017_1 : ProjectionType (@More.finiteSites) := @More.finiteSites
instance proofInstance017_2 : ProjectionType (@More.eqSites) := @More.eqSites
instance proofInstance017_3 : ProjectionType (@More.inh) := @More.inh

private instance (s : More Y) : Nontrivial (S ⊕ s.U) :=
  ⟨.inl (Classical.arbitrary _), .inr (Classical.arbitrary _), by simp⟩

private def feasible (x : S → Y) (s : More Y) : Set (Tensor K S → ℝ) :=
  {P | ∃ D Q, Q ∈ Tensor.ordinary K (S ⊕ s.U) D ∧ (∀ A, Q (Tensor.pad s.U A) = P A) ∧
    ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j)}

private theorem feasible_bound (x : S → Y) (s : More Y) {P : Tensor K S → ℝ}
    (h : P ∈ feasible x s) (E : ℝ) (he : ∀ i j, dist (Sum.elim x s.z i) (Sum.elim x s.z j) ≤ E) :
    ∃ Q ∈ Tensor.ordinary K (S ⊕ s.U) (E * Fintype.card (S ⊕ s.U)),
      (∀ A, Q (Tensor.pad s.U A) = P A) ∧
      ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
  obtain ⟨_, Q, hQ, hp, hw⟩ := h
  refine ⟨Q, ?_, hp, hw⟩
  have h' := Tensor.ordinary_restrict hQ id fun i j => (hw i j).le.trans (he i j)
  simpa only [Function.comp_def, Tensor.place_id] using h'

omit [DecidableEq S] [Nonempty S] in
private theorem diameter_bound (z : S → Y) : ∃ D > 0, ∀ i j, dist (z i) (z j) ≤ D := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p : S × S => dist (z p.1) (z p.2))).bddAbove
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _),
    fun i j => (hD ⟨(i, j), rfl⟩).trans (le_max_left _ _)⟩

private theorem feasible_compact (x : S → Y) (s : More Y) : IsCompact (feasible (K := K) x s) := by
  let z := Sum.elim x s.z
  obtain ⟨D, _, hd⟩ := diameter_bound z
  let V := Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) ∩
    {Q | ∀ i j, Q (Tensor.wire K i j 2) = dist (z i) (z j)}
  have hc : IsCompact V := by
    apply (Tensor.compact_ordinary _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply _) continuous_const
  let p (Q : Tensor K (S ⊕ s.U) → ℝ) := Q ∘ Tensor.pad s.U
  have hp : feasible x s = p '' V := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, he, hw⟩ := feasible_bound x s h D hd
      exact ⟨Q, ⟨hQ, hw⟩, funext he⟩
    · rintro ⟨Q, ⟨hQ, hw⟩, rfl⟩
      exact ⟨_, Q, hQ, fun _ => rfl, hw⟩
  rw [hp]
  exact hc.image (continuous_pi fun _ => continuous_apply _)

private theorem feasible_mono (x : S → Y) (s t : More Y) (e : s.U → t.U)
    (he : ∀ i, t.z (e i) = s.z i) : feasible (K := K) x t ⊆ feasible x s := by
  rintro P ⟨_, Q, hQ, hp, hw⟩
  let f := Sum.map (id : S → S) e
  have hf (i) : Sum.elim x t.z (f i) = Sum.elim x s.z i := by
    cases i with
    | inl => rfl
    | inr => exact he _
  have H (i j) : Q (Tensor.wire K (f i) (f j) 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
    rw [hw, hf, hf]
  obtain ⟨D, _, hd⟩ := diameter_bound (Sum.elim x s.z)
  refine ⟨_, Q ∘ Tensor.place f, Tensor.ordinary_restrict hQ f (fun i j => (H i j).le.trans (hd i j)),
    fun A => ?_, fun i j => by rw [Function.comp_apply, Tensor.place_wire, H]⟩
  rw [Function.comp_apply, ← Tensor.place_inl, ← Tensor.place_comp,
    show f ∘ Sum.inl = Sum.inl from rfl, Tensor.place_inl, hp]

theorem WireModels.spectralSpace (h : WireModels K Y) : SpectralSpace K Y := by
  intro S _ _ _ x
  let V := feasible (K := K) x
  let _ : Nonempty (More Y) := ⟨⟨S, x⟩⟩
  have hc (s) := feasible_compact (K := K) x s
  have hn (s) : (V s).Nonempty := by
    obtain ⟨D, hd, hb⟩ := diameter_bound (Sum.elim x s.z)
    obtain ⟨Q, hQ, he⟩ := h _ _ D hd hb
    have ho : Q ∈ Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) :=
      hQ.elim (fun e => e.symm ▸ Tensor.zero_ordinary (by positivity)) id
    exact ⟨Q ∘ Tensor.pad s.U, _, Q, ho, fun _ => rfl, he⟩
  have hd : Directed (· ⊇ ·) V := by
    intro s t
    let u : More Y := ⟨s.U ⊕ t.U, Sum.elim s.z t.z⟩
    exact ⟨u, feasible_mono x s u Sum.inl fun _ => rfl, feasible_mono x t u Sum.inr fun _ => rfl⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V hd hn hc (fun s => (hc s).isClosed)
  have hp (s) := Set.mem_iInter.mp hP s
  refine ⟨P, ?_, fun D _ hD => ⟨hD, ?_⟩⟩
  · obtain ⟨_, Q, _, e, w⟩ := hp ⟨S, x⟩
    intro a b
    rw [← e, ← Tensor.place_inl, Tensor.place_wire]
    exact w _ _
  · intro U _ _ _ z hz
    exact feasible_bound x ⟨U, z⟩ (hp _) _ hz

theorem SpectralSpace.extend_field (h : SpectralSpace K Y) (L : Type) [Field L] [Algebra K L] :
    SpectralSpace L Y :=
  (h.wireModels.extend_field L).spectralSpace

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section
namespace OAI

open scoped BigOperators

namespace MatrixMultiplication.Foundation

abbrev Tensor (K X Y Z : Type*) := X → Y → Z → K

namespace Tensor

section Algebra

variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

def rankOne (a : X → K) (b : Y → K) (c : Z → K) : Tensor K X Y Z :=
  fun x y z => a x * b y * c z

def RankAtMost (T : Tensor K X Y Z) (r : ℕ) : Prop :=
  ∃ (a : Fin r → X → K) (b : Fin r → Y → K) (c : Fin r → Z → K),
    T = fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z

def restrict [Fintype X] [Fintype Y] [Fintype Z]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x' y' z' => ∑ x, ∑ y, ∑ z,
    A x' x * B y' y * C z' z * T x y z

def contract (T : Tensor K X Y Z) [Fintype X] [Fintype Y]
    (a : X → K) (b : Y → K) : Z → K :=
  fun z => ∑ x, ∑ y, T x y z * a x * b y

def product {U V W : Type*} (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor K (X × U) (Y × V) (Z × W) :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

def directSum {ι : Type*} [DecidableEq ι] (T : ι → Tensor K X Y Z) :
    Tensor K (ι × X) (ι × Y) (ι × Z) :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.1 x.2 y.2 z.2 else 0

def power (T : Tensor K X Y Z) (n : ℕ) :
    Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∏ i, T (x i) (y i) (z i)

@[simp] theorem directSum_matching {ι : Type*} [DecidableEq ι]
    (T : ι → Tensor K X Y Z) (i : ι) (x : X) (y : Y) (z : Z) :
    directSum T (i, x) (i, y) (i, z) = T i x y z := by
  simp [directSum]

theorem directSum_zero_of_left_ne {ι : Type*} [DecidableEq ι]
    (T : ι → Tensor K X Y Z) (x : ι × X) (y : ι × Y) (z : ι × Z)
    (h : x.1 ≠ y.1) : directSum T x y z = 0 := by
  simp [directSum, h]

@[simp] theorem rankAtMost_zero : RankAtMost (0 : Tensor K X Y Z) 0 := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  funext x y z
  simp

theorem rankOne_rankAtMost (a : X → K) (b : Y → K) (c : Z → K) :
    RankAtMost (rankOne a b c) 1 := by
  refine ⟨fun _ => a, fun _ => b, fun _ => c, ?_⟩
  funext x y z
  simp

theorem RankAtMost.map {L : Type*} [CommSemiring L]
    (f : K →+* L) {T : Tensor K X Y Z} {r : ℕ} (h : RankAtMost T r) :
    RankAtMost (fun x y z => f (T x y z)) r := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨fun i x => f (a i x), fun i y => f (b i y), fun i z => f (c i z), ?_⟩
  funext x y z
  simp [rankOne]

theorem RankAtMost.scale {T : Tensor K X Y Z} {r : ℕ}
    (h : RankAtMost T r) (u : K) :
    RankAtMost (fun x y z => u * T x y z) r := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨fun i x => u * a i x, b, c, ?_⟩
  funext x y z
  simp [rankOne, Finset.mul_sum, mul_assoc]

theorem rankAtMost_sum_rankOne {ι : Type*} [Fintype ι]
    (a : ι → X → K) (b : ι → Y → K) (c : ι → Z → K) :
    RankAtMost (fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z)
      (Fintype.card ι) := by
  classical
  refine ⟨fun i => a ((Fintype.equivFin ι).symm i),
    fun i => b ((Fintype.equivFin ι).symm i),
    fun i => c ((Fintype.equivFin ι).symm i), ?_⟩
  funext x y z
  exact ((Fintype.equivFin ι).symm.sum_comp
    (fun i => rankOne (a i) (b i) (c i) x y z)).symm

theorem RankAtMost.product {U V W : Type*}
    {T : Tensor K X Y Z} {S : Tensor K U V W} {r s : ℕ}
    (hT : RankAtMost T r) (hS : RankAtMost S s) :
    RankAtMost (Tensor.product T S) (r * s) := by
  rcases hT with ⟨a, b, c, rfl⟩
  rcases hS with ⟨d, e, f, rfl⟩
  let aa : (Fin r × Fin s) → (X × U) → K := fun i x => a i.1 x.1 * d i.2 x.2
  let bb : (Fin r × Fin s) → (Y × V) → K := fun i y => b i.1 y.1 * e i.2 y.2
  let cc : (Fin r × Fin s) → (Z × W) → K := fun i z => c i.1 z.1 * f i.2 z.2
  have heq : Tensor.product
      (fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z)
      (fun u v w => ∑ j, rankOne (d j) (e j) (f j) u v w) =
      fun x y z => ∑ i, rankOne (aa i) (bb i) (cc i) x y z := by
    funext x y z
    simp only [Tensor.product, Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [rankOne, aa, bb, cc]
    ring
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin] using rankAtMost_sum_rankOne aa bb cc

theorem RankAtMost.power {T : Tensor K X Y Z} {r : ℕ}
    (h : RankAtMost T r) (n : ℕ) : RankAtMost (Tensor.power T n) (r ^ n) := by
  rcases h with ⟨a, b, c, rfl⟩
  let aa : (Fin n → Fin r) → (Fin n → X) → K := fun f x => ∏ i, a (f i) (x i)
  let bb : (Fin n → Fin r) → (Fin n → Y) → K := fun f y => ∏ i, b (f i) (y i)
  let cc : (Fin n → Fin r) → (Fin n → Z) → K := fun f z => ∏ i, c (f i) (z i)
  have heq : Tensor.power (fun x y z => ∑ j, rankOne (a j) (b j) (c j) x y z) n =
      fun x y z => ∑ f, rankOne (aa f) (bb f) (cc f) x y z := by
    funext x y z
    simp only [Tensor.power, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f hf
    simp only [rankOne, aa, bb, cc, Finset.prod_mul_distrib]
  rw [heq]
  simpa only [Fintype.card_pi_const, Fintype.card_fin] using rankAtMost_sum_rankOne aa bb cc

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem restrict_rankOne (A : X' → X → K) (B : Y' → Y → K)
    (C : Z' → Z → K) (a : X → K) (b : Y → K) (c : Z → K) :
    restrict A B C (rankOne a b c) =
      rankOne (fun x' => ∑ x, A x' x * a x)
        (fun y' => ∑ y, B y' y * b y)
        (fun z' => ∑ z, C z' z * c z) := by
  funext x' y' z'
  simp only [restrict, rankOne]
  conv_rhs => rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem restrict_sum {ι : Type*} [Fintype ι]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (T : ι → Tensor K X Y Z) :
    restrict A B C (fun x y z => ∑ i, T i x y z) =
      fun x' y' z' => ∑ i, restrict A B C (T i) x' y' z' := by
  funext x' y' z'
  simp only [restrict, Finset.mul_sum]
  calc
    (∑ x, ∑ y, ∑ z, ∑ i, A x' x * B y' y * C z' z * T i x y z) =
        ∑ x, ∑ y, ∑ i, ∑ z, A x' x * B y' y * C z' z * T i x y z := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ y, ∑ z, A x' x * B y' y * C z' z * T i x y z := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, ∑ z, A x' x * B y' y * C z' z * T i x y z :=
      Finset.sum_comm

theorem RankAtMost.restrict {T : Tensor K X Y Z} {r : ℕ}
    (h : RankAtMost T r) (A : X' → X → K) (B : Y' → Y → K)
    (C : Z' → Z → K) : RankAtMost (Tensor.restrict A B C T) r := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨fun i x' => ∑ x, A x' x * a i x,
    fun i y' => ∑ y, B y' y * b i y,
    fun i z' => ∑ z, C z' z * c i z, ?_⟩
  rw [restrict_sum]
  funext x' y' z'
  apply Finset.sum_congr rfl
  intro i hi
  exact congrFun (congrFun (congrFun (restrict_rankOne A B C (a i) (b i) (c i)) x') y') z'

end Algebra

section Pullback
variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

def pullback (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z)
    (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x y z => T (fx x) (fy y) (fz z)

theorem pullback_eq_restrict [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) (T : Tensor K X Y Z) :
    pullback fx fy fz T = restrict
      (fun x' x => if x = fx x' then 1 else 0)
      (fun y' y => if y = fy y' then 1 else 0)
      (fun z' z => if z = fz z' then 1 else 0) T := by
  classical
  funext x y z
  simp [pullback, restrict, ite_mul, mul_ite]

theorem RankAtMost.pullback {T : Tensor K X Y Z} {r : ℕ}
    (h : RankAtMost T r) (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) :
    RankAtMost (pullback fx fy fz T) r := by
  rcases h with ⟨a, b, c, rfl⟩
  exact ⟨fun i x => a i (fx x), fun i y => b i (fy y),
    fun i z => c i (fz z), rfl⟩

end Pullback

section ComplexTopology

variable {X Y Z X' Y' Z' : Type*}

def BorderRankAtMost [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor ℂ X Y Z) (r : ℕ) : Prop :=
  T ∈ closure {S | RankAtMost S r}

def restrictionOrbit [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor ℂ X Y Z) : Set (Tensor ℂ X' Y' Z') :=
  {U | ∃ (A : X' → X → ℂ) (B : Y' → Y → ℂ) (C : Z' → Z → ℂ),
    U = restrict A B C T}

def DegeneratesTo [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    (T : Tensor ℂ X Y Z) (U : Tensor ℂ X' Y' Z') : Prop :=
  U ∈ closure (restrictionOrbit T)

theorem RankAtMost.borderRankAtMost [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor ℂ X Y Z} {r : ℕ} (h : RankAtMost T r) :
    BorderRankAtMost T r := subset_closure h

theorem continuous_restrict [Fintype X] [Fintype Y] [Fintype Z]
    (A : X' → X → ℂ) (B : Y' → Y → ℂ) (C : Z' → Z → ℂ) :
    Continuous (Tensor.restrict A B C) := by
  unfold restrict
  fun_prop

theorem BorderRankAtMost.restrict [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor ℂ X Y Z} {r : ℕ} (h : BorderRankAtMost T r)
    (A : X' → X → ℂ) (B : Y' → Y → ℂ) (C : Z' → Z → ℂ) :
    BorderRankAtMost (Tensor.restrict A B C T) r := by
  have hclosed : IsClosed {S : Tensor ℂ X Y Z |
      BorderRankAtMost (Tensor.restrict A B C S) r} :=
    isClosed_closure.preimage (continuous_restrict A B C)
  have hsubset : {S : Tensor ℂ X Y Z | RankAtMost S r} ⊆
      {S | BorderRankAtMost (Tensor.restrict A B C S) r} := by
    intro S hS
    exact (hS.restrict A B C).borderRankAtMost
  exact closure_minimal hsubset hclosed h

theorem continuous_product_left {U V W : Type*} (S : Tensor ℂ U V W) :
    Continuous (fun T : Tensor ℂ X Y Z => Tensor.product T S) := by
  unfold product
  fun_prop

theorem continuous_product_right {U V W : Type*} (T : Tensor ℂ X Y Z) :
    Continuous (fun S : Tensor ℂ U V W => Tensor.product T S) := by
  unfold product
  fun_prop

theorem BorderRankAtMost.product {U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor ℂ X Y Z} {S : Tensor ℂ U V W} {r s : ℕ}
    (hT : BorderRankAtMost T r) (hS : BorderRankAtMost S s) :
    BorderRankAtMost (Tensor.product T S) (r * s) := by
  have hexact : ∀ T' : Tensor ℂ X Y Z, RankAtMost T' r →
      BorderRankAtMost (Tensor.product T' S) (r * s) := by
    intro T' hT'
    have hclosed : IsClosed {S' : Tensor ℂ U V W |
        BorderRankAtMost (Tensor.product T' S') (r * s)} :=
      isClosed_closure.preimage (continuous_product_right T')
    have hsubset : {S' : Tensor ℂ U V W | RankAtMost S' s} ⊆
        {S' | BorderRankAtMost (Tensor.product T' S') (r * s)} := by
      intro S' hS'
      exact (hT'.product hS').borderRankAtMost
    exact closure_minimal hsubset hclosed hS
  have hclosed : IsClosed {T' : Tensor ℂ X Y Z |
      BorderRankAtMost (Tensor.product T' S) (r * s)} :=
    isClosed_closure.preimage (continuous_product_left S)
  exact closure_minimal (s := {T' : Tensor ℂ X Y Z | RankAtMost T' r})
    (fun T' h => hexact T' h) hclosed hT

theorem BorderRankAtMost.of_degeneration [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor ℂ X Y Z} {U : Tensor ℂ X' Y' Z'} {r : ℕ}
    (hT : BorderRankAtMost T r) (hTU : DegeneratesTo T U) :
    BorderRankAtMost U r := by
  have hsubset : restrictionOrbit T ⊆
      {S : Tensor ℂ X' Y' Z' | BorderRankAtMost S r} := by
    rintro S ⟨A, B, C, rfl⟩
    exact hT.restrict A B C
  exact closure_minimal hsubset isClosed_closure hTU

end ComplexTopology

end Tensor
end MatrixMultiplication.Foundation

end OAI
end
