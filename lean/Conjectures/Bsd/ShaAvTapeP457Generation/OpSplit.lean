import Conjectures.Bsd.ShaAvTapeP457Generation.OpBase

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Generation

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvCoarseV1 (Arch)

section ElementarySplit

open scoped NumberField

private def splitConst (K : Type) [Field K] [NumberField K] : ℝ :=
  1 + ∑ i, ∑ v : Arch K, ‖v ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)‖

private theorem one_le_splitConst (K : Type) [Field K] [NumberField K] :
    1 ≤ splitConst K := by
  unfold splitConst
  have h : 0 ≤ ∑ i, ∑ v : Arch K, ‖v ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private theorem splitConst_pos (K : Type) [Field K] [NumberField K] :
    0 < splitConst K := lt_of_lt_of_le zero_lt_one (one_le_splitConst K)

private def splitB (K : Type) [Field K] [NumberField K] (M N : ℕ) (a : K) : K := by
  classical
  exact if ha : IsIntegral ℤ a then
    let b := NumberField.RingOfIntegers.basis K
    let u : ℤ := Int.gcdA (M : ℤ) (N : ℤ)
    let x : 𝓞 K := ⟨a, ha⟩
    ∑ i, ((b.repr (u • x) i) % (N : ℤ)) • ((b i : 𝓞 K) : K)
  else 0

private def splitC (K : Type) [Field K] [NumberField K] (M N : ℕ) (a : K) : K := by
  classical
  exact if ha : IsIntegral ℤ a then
    let b := NumberField.RingOfIntegers.basis K
    let u : ℤ := Int.gcdA (M : ℤ) (N : ℤ)
    let v : ℤ := Int.gcdB (M : ℤ) (N : ℤ)
    let x : 𝓞 K := ⟨a, ha⟩
    v • a + (M : ℤ) • ∑ i, ((b.repr (u • x) i) / (N : ℤ)) • ((b i : 𝓞 K) : K)
  else 0

private theorem splitB_zero (K : Type) [Field K] [NumberField K] (M N : ℕ) :
    splitB K M N 0 = 0 := by
  classical
  unfold splitB
  rw [dif_pos isIntegral_zero]
  have hx0 : (⟨(0 : K), isIntegral_zero⟩ : 𝓞 K) = 0 := rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  have hr : ((NumberField.RingOfIntegers.basis K).repr
      (Int.gcdA (M : ℤ) (N : ℤ) • (0 : 𝓞 K)) i) = 0 := by
    rw [smul_zero, map_zero, Finsupp.zero_apply]
  change ((NumberField.RingOfIntegers.basis K).repr
      (Int.gcdA (M : ℤ) (N : ℤ) • (⟨(0 : K), isIntegral_zero⟩ : 𝓞 K)) i % (N : ℤ)) • _ = 0
  have h1 : (⟨(0 : K), isIntegral_zero⟩ : 𝓞 K) = (0 : 𝓞 K) := rfl
  convert (zero_smul ℤ ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)) using 2
  rw [show (Int.gcdA (M : ℤ) (N : ℤ) • (⟨(0 : K), isIntegral_zero⟩ : 𝓞 K)) = (0 : 𝓞 K) by
    exact smul_eq_zero_of_right _ (Subtype.ext rfl)]
  simp [Int.zero_emod]

private theorem splitC_zero (K : Type) [Field K] [NumberField K] (M N : ℕ) :
    splitC K M N 0 = 0 := by
  classical
  unfold splitC
  rw [dif_pos isIntegral_zero]
  have h0 : ∀ i, ((NumberField.RingOfIntegers.basis K).repr
      (Int.gcdA (M : ℤ) (N : ℤ) • (⟨(0 : K), isIntegral_zero⟩ : 𝓞 K)) i) = 0 := fun i => by
    rw [show (Int.gcdA (M : ℤ) (N : ℤ) • (⟨(0 : K), isIntegral_zero⟩ : 𝓞 K)) = (0 : 𝓞 K) by
      exact smul_eq_zero_of_right _ (Subtype.ext rfl)]
    simp
  have hsum : ∑ i, ((NumberField.RingOfIntegers.basis K).repr
      (Int.gcdA (M : ℤ) (N : ℤ) • (⟨(0 : K), isIntegral_zero⟩ : 𝓞 K)) i / (N : ℤ)) •
      ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h0 i, Int.zero_ediv, zero_smul]
  dsimp only
  rw [smul_zero, zero_add]
  exact smul_eq_zero_of_right (M : ℤ) hsum

private theorem splitB_integral (K : Type) [Field K] [NumberField K] (M N : ℕ) (a : K) :
    IsIntegral ℤ (splitB K M N a) := by
  classical
  unfold splitB
  split_ifs with ha
  · refine IsIntegral.sum _ fun i _ => ?_
    rw [zsmul_eq_mul]
    have h1 : IsIntegral ℤ ((((NumberField.RingOfIntegers.basis K).repr
        (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i) % (N : ℤ) : ℤ) : K) := by
      have he : ∀ z : ℤ, (z : K) = algebraMap ℤ K z := fun _ => by simp
      rw [he]; exact isIntegral_algebraMap
    exact h1.mul (NumberField.RingOfIntegers.basis K i).property
  · exact isIntegral_zero

private theorem splitC_integral (K : Type) [Field K] [NumberField K] (M N : ℕ) (a : K) :
    IsIntegral ℤ (splitC K M N a) := by
  classical
  unfold splitC
  split_ifs with ha
  · have hsum : IsIntegral ℤ
        (∑ i, ((NumberField.RingOfIntegers.basis K).repr
          (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i / (N : ℤ)) •
          ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)) := by
      refine IsIntegral.sum _ fun i _ => ?_
      rw [zsmul_eq_mul]
      have he : ∀ z : ℤ, (z : K) = algebraMap ℤ K z := fun _ => by simp
      rw [he]; exact isIntegral_algebraMap.mul (NumberField.RingOfIntegers.basis K i).property
    have h1 : IsIntegral ℤ (Int.gcdB (M : ℤ) (N : ℤ) • a) := by
      rw [zsmul_eq_mul]
      have he : (Int.gcdB (M : ℤ) (N : ℤ) : K) = algebraMap ℤ K (Int.gcdB (M : ℤ) (N : ℤ)) := by simp
      rw [he]; exact isIntegral_algebraMap.mul ha
    have h2 : IsIntegral ℤ ((M : ℤ) • ∑ i, ((NumberField.RingOfIntegers.basis K).repr
          (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i / (N : ℤ)) •
          ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)) := by
      rw [zsmul_eq_mul]
      have he : ((M : ℤ) : K) = algebraMap ℤ K (M : ℤ) := by simp
      rw [he]; exact isIntegral_algebraMap.mul hsum
    exact h1.add h2
  · exact isIntegral_zero

private theorem split_eq (K : Type) [Field K] [NumberField K] {M N : ℕ}
    (hcop : Nat.Coprime M N) {a : K} (ha : IsIntegral ℤ a) :
    a = (M : K) * splitB K M N a + (N : K) * splitC K M N a := by
  classical
  let b := NumberField.RingOfIntegers.basis K
  let u : ℤ := Int.gcdA (M : ℤ) (N : ℤ)
  let v : ℤ := Int.gcdB (M : ℤ) (N : ℤ)
  let x : 𝓞 K := ⟨a, ha⟩
  have hbez : (M : ℤ) * u + (N : ℤ) * v = 1 := by
    have h := Int.gcd_eq_gcd_ab (M : ℤ) (N : ℤ)
    have hg : Int.gcd (M : ℤ) (N : ℤ) = 1 := by exact_mod_cast hcop
    rw [hg] at h
    exact h.symm
  have hrepr : ∑ i, (b.repr (u • x) i) • ((b i : 𝓞 K) : K) = (u : K) * a := by
    have hs : ∑ i, (b.repr (u • x) i) • b i = u • x := b.sum_repr (u • x)
    have hv := congrArg (algebraMap (𝓞 K) K) hs
    rw [map_sum] at hv
    have hrhs : (algebraMap (𝓞 K) K) (u • x) = (u : K) * a := by
      rw [map_zsmul, zsmul_eq_mul]; rfl
    rw [hrhs] at hv
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hv
    rw [map_zsmul]; rfl
  have hterm : ∀ i, (M : K) * (((b.repr (u • x) i % (N : ℤ)) • ((b i : 𝓞 K) : K))) +
      (N : K) * ((M : K) * (((b.repr (u • x) i / (N : ℤ)) • ((b i : 𝓞 K) : K)))) =
      (M : K) * ((b.repr (u • x) i) • ((b i : 𝓞 K) : K)) := by
    intro i
    let c : ℤ := b.repr (u • x) i
    have hd : (N : ℤ) * (c / (N : ℤ)) + c % (N : ℤ) = c := by
      have h0 := Int.emod_add_mul_ediv c (N : ℤ)
      omega
    have hdK : (N : K) * ((c / (N : ℤ) : ℤ) : K) + ((c % (N : ℤ) : ℤ) : K) = (c : K) := by
      exact_mod_cast hd
    have heq : (M : K) * ((c % (N : ℤ)) • ((b i : 𝓞 K) : K)) +
        (N : K) * ((M : K) * ((c / (N : ℤ)) • ((b i : 𝓞 K) : K))) =
        (M : K) * (c • ((b i : 𝓞 K) : K)) := by
      simp only [zsmul_eq_mul]
      rw [show (M : K) * (((c % (N : ℤ) : ℤ) : K) * ((b i : 𝓞 K) : K)) +
          (N : K) * ((M : K) * (((c / (N : ℤ) : ℤ) : K) * ((b i : 𝓞 K) : K))) =
          (M : K) * ((N : K) * ((c / (N : ℤ) : ℤ) : K) + ((c % (N : ℤ) : ℤ) : K)) * ((b i : 𝓞 K) : K) by ring,
        hdK]
      ring
    exact heq
  unfold splitB splitC
  rw [dif_pos ha, dif_pos ha]
  change a = (M : K) * ∑ i, (b.repr (u • x) i % (N : ℤ)) • ((b i : 𝓞 K) : K) +
    (N : K) * (v • a + (M : ℤ) • ∑ i, (b.repr (u • x) i / (N : ℤ)) • ((b i : 𝓞 K) : K))
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  calc a = ((M : K) * (u : K) + (N : K) * (v : K)) * a := by
          have hbK : (M : K) * (u : K) + (N : K) * (v : K) = 1 := by exact_mod_cast hbez
          rw [hbK, one_mul]
    _ = (M : K) * ((u : K) * a) + (N : K) * ((v : K) * a) := by ring
    _ = (M : K) * (∑ i, (b.repr (u • x) i) • ((b i : 𝓞 K) : K)) + (N : K) * ((v : K) * a) := by
          rw [hrepr]
    _ = (∑ i, (M : K) * ((b.repr (u • x) i) • ((b i : 𝓞 K) : K))) + (N : K) * ((v : K) * a) := by
          rw [Finset.mul_sum]
    _ = (∑ i, ((M : K) * (((b.repr (u • x) i % (N : ℤ)) • ((b i : 𝓞 K) : K))) +
          (N : K) * ((M : K) * (((b.repr (u • x) i / (N : ℤ)) • ((b i : 𝓞 K) : K)))))) +
          (N : K) * ((v : K) * a) := by
          congr 1; exact Finset.sum_congr rfl fun i _ => (hterm i).symm
    _ = _ := by
          simp only [Finset.sum_add_distrib, zsmul_eq_mul]
          ring

private theorem norm_splitB_le (K : Type) [Field K] [NumberField K] {M N : ℕ}
    (hN : 0 < N) (a : K) (w : Arch K) :
    ‖w (splitB K M N a)‖ ≤ (N : ℝ) * splitConst K := by
  classical
  unfold splitB
  split_ifs with ha
  · calc ‖w (∑ i, ((NumberField.RingOfIntegers.basis K).repr
            (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i % (N : ℤ)) •
            ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K))‖
        ≤ ∑ i, ‖w ((((NumberField.RingOfIntegers.basis K).repr
            (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i % (N : ℤ) : ℤ) : K) *
            ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K))‖ := by
          rw [map_sum]; simpa only [zsmul_eq_mul] using norm_sum_le _ _
      _ ≤ ∑ i, (N : ℝ) * ∑ v : Arch K, ‖v ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
          have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
          have hr_nn : 0 ≤ (NumberField.RingOfIntegers.basis K).repr
              (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i % (N : ℤ) :=
            Int.emod_nonneg _ hNpos.ne'
          have hr_lt : (NumberField.RingOfIntegers.basis K).repr
              (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i % (N : ℤ) < (N : ℤ) :=
            Int.emod_lt_of_pos _ hNpos
          let r : ℤ := (NumberField.RingOfIntegers.basis K).repr
              (Int.gcdA (M : ℤ) (N : ℤ) • (⟨a, ha⟩ : 𝓞 K)) i % (N : ℤ)
          have habs : |(r : ℝ)| ≤ (N : ℝ) := by
            have hnn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nn
            rw [abs_of_nonneg hnn]
            exact_mod_cast hr_lt.le
          have hterm : ‖w ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)‖ ≤
              ∑ v : Arch K, ‖v ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)‖ :=
            Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
          exact mul_le_mul habs hterm (norm_nonneg _) (by positivity)
      _ = (N : ℝ) * ∑ i, ∑ v : Arch K, ‖v ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)‖ := by
          rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * splitConst K := by
          unfold splitConst; nlinarith
  · rw [map_zero, norm_zero]
    exact mul_nonneg (by positivity) (splitConst_pos K).le

private theorem norm_splitC_le (K : Type) [Field K] [NumberField K] {M N : ℕ}
    (hcop : Nat.Coprime M N) (hM : 0 < M) (hN : 0 < N) {a : K} (ha : IsIntegral ℤ a)
    {c : ℝ} (hc : ∀ w : Arch K, ‖w a‖ ≤ Real.exp c) (w : Arch K) :
    ‖w (splitC K M N a)‖ ≤
      Real.exp (max (c - Real.log N) (Real.log M + Real.log (splitConst K)) + Real.log 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have heq : (N : K) * splitC K M N a = a - (M : K) * splitB K M N a :=
    eq_sub_of_add_eq' (split_eq K hcop ha).symm
  have hmul : (N : ℝ) * ‖w (splitC K M N a)‖ ≤
      Real.exp c + (M : ℝ) * ((N : ℝ) * splitConst K) := by
    have h1 := congrArg (fun z : K => ‖w z‖) heq
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
    rw [h1]
    calc ‖w (a - (M : K) * splitB K M N a)‖
        = ‖w a - (M : ℂ) * w (splitB K M N a)‖ := by rw [map_sub, map_mul, map_natCast]
      _ ≤ ‖w a‖ + ‖(M : ℂ) * w (splitB K M N a)‖ := norm_sub_le _ _
      _ = ‖w a‖ + (M : ℝ) * ‖w (splitB K M N a)‖ := by rw [norm_mul, Complex.norm_natCast]
      _ ≤ Real.exp c + (M : ℝ) * ((N : ℝ) * splitConst K) := add_le_add
          (hc w) (mul_le_mul_of_nonneg_left (norm_splitB_le K hN a w) hMpos.le)
  have hdiv : ‖w (splitC K M N a)‖ ≤ Real.exp (c - Real.log N) + (M : ℝ) * splitConst K := by
    have h1 : ‖w (splitC K M N a)‖ ≤ Real.exp c / (N : ℝ) + (M : ℝ) * splitConst K := by
      have h2 := (le_div_iff₀' hNpos).mpr hmul
      calc ‖w (splitC K M N a)‖ ≤ (Real.exp c + (M : ℝ) * ((N : ℝ) * splitConst K)) / (N : ℝ) := h2
        _ = Real.exp c / (N : ℝ) + (M : ℝ) * splitConst K := by field_simp
    rwa [Real.exp_sub, Real.exp_log hNpos]
  let m := max (c - Real.log N) (Real.log M + Real.log (splitConst K))
  have hm1 : Real.exp (c - Real.log N) ≤ Real.exp m := Real.exp_le_exp.mpr (le_max_left _ _)
  have hm2 : (M : ℝ) * splitConst K ≤ Real.exp m := by
    rw [show (M : ℝ) * splitConst K = Real.exp (Real.log M + Real.log (splitConst K)) by
      rw [Real.exp_add, Real.exp_log hMpos, Real.exp_log (splitConst_pos K)]]
    exact Real.exp_le_exp.mpr (le_max_right _ _)
  calc ‖w (splitC K M N a)‖ ≤ Real.exp (c - Real.log N) + (M : ℝ) * splitConst K := hdiv
    _ ≤ Real.exp m + Real.exp m := add_le_add hm1 hm2
    _ = Real.exp m * Real.exp (Real.log 2) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
    _ = Real.exp (m + Real.log 2) := (Real.exp_add m (Real.log 2)).symm

private def mapMA {K G : Type} [Field K] [Group G] (f : K → K) (hf0 : f 0 = 0)
    (a : MonoidAlgebra K G) : MonoidAlgebra K G :=
  MonoidAlgebra.ofCoeff (a.coeff.mapRange f hf0)

private theorem mapMA_coeff {K G : Type} [Field K] [Group G] (f : K → K) (hf0 : f 0 = 0)
    (a : MonoidAlgebra K G) (g : G) :
    (mapMA f hf0 a).coeff g = f (a.coeff g) := by
  change (a.coeff.mapRange f hf0) g = f (a.coeff g)
  exact Finsupp.mapRange_apply

private theorem mapMA_single {K G : Type} [Field K] [Group G] (f : K → K) (hf0 : f 0 = 0)
    (g : G) (x : K) :
    mapMA f hf0 (MonoidAlgebra.single g x) = MonoidAlgebra.single g (f x) := by
  apply MonoidAlgebra.ext; apply Finsupp.ext; intro h
  rw [mapMA_coeff]
  change f (Finsupp.single g x h) = Finsupp.single g (f x) h
  by_cases he : g = h
  · subst he; change f (Finsupp.single g x g) = Finsupp.single g (f x) g; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · change f (Finsupp.single g x h) = Finsupp.single g (f x) h
    rw [Finsupp.single_eq_of_ne (Ne.symm he), Finsupp.single_eq_of_ne (Ne.symm he), hf0]

private theorem mapMA_zero {K G : Type} [Field K] [Group G] (f : K → K) (hf0 : f 0 = 0) :
    mapMA f hf0 (0 : MonoidAlgebra K G) = 0 := by
  apply MonoidAlgebra.ext; apply Finsupp.ext; intro h
  rw [mapMA_coeff]; exact hf0

private def mapMat {α K G : Type} [Field K] [Group G] (f : K → K) (hf0 : f 0 = 0)
    (m : Matrix α α (MonoidAlgebra K G)) : Matrix α α (MonoidAlgebra K G) :=
  fun i i' => mapMA f hf0 (m i i')

private theorem mapMat_diagonal {α K G : Type} [Field K] [Group G] [DecidableEq α]
    (f : K → K) (hf0 : f 0 = 0) (x : K) :
    mapMat f hf0 (Matrix.diagonal fun _ : α => MonoidAlgebra.single (1 : G) x) =
      Matrix.diagonal fun _ : α => MonoidAlgebra.single (1 : G) (f x) := by
  apply Matrix.ext; intro i i'
  change mapMA f hf0 _ = _
  by_cases he : i = i'
  · subst he; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, mapMA_single]
  · rw [Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ he, mapMA_zero]

private theorem hasSt_neg' {x : Hy ℝ} {a : ℝ} (hx : HasSt x a) : HasSt (-x) (-a) :=
  hasSt_iff.mpr fun ε hε => by
    have h := hasSt_iff.mp hx ε hε
    have hs : std (-a) = -std a := by
      rw [← germ_const ShelfModel.Stage.first (-a), ← germ_const ShelfModel.Stage.first a]
      exact (hyMap_germ Neg.neg ShelfModel.Stage.first (fun _ => a)).symm
    rw [show -x - std (-a) = -(x - std a) by rw [hs]; ring, abs_neg]; exact h

private theorem hasSt_sub' {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x - y) (a - b) := by
  simpa [sub_eq_add_neg] using hasSt_add hx (hasSt_neg' hy)

private theorem op_cost_nonneg' {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) {A : Op S K G}
    (hA : A.Good n) : 0 ≤ Op.cost n A :=
  sts_le_of_hasSt hasSt_zero (op_good_hasSt hn hA)
    (div_nonneg (op_logHouse_nonneg A) (cast_pos_of_fits hn).le)

private theorem op_split_core {D0 : Script}
    {A : D0.R} (hA : Op.Good D0.n A)
    (p q : Nat.Primes) (useQ : Bool) (hcop_pq : useQ = true → p ≠ q)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost D0.n A ≤ d + e) :
    let Z : D0.R := if useQ then scriptPow D0 q e else 1
    ∃ B C : D0.R, A = Z * B + scriptPow D0 p d * C ∧
      Op.Good D0.n B ∧ Op.Good D0.n C ∧ Op.cost D0.n B ≤ d ∧ Op.cost D0.n C ≤ e ∧
      (OpScalar A → OpScalar B) ∧ (OpScalar A → OpScalar C) := by
  classical
  let S := D0.S; let K := D0.K; let G := Gate; let n := D0.n
  have hn := Fits.large S (n := n)
  let hS := (inferInstance : HIdx S)
  obtain ⟨j1, α1, f1, d1, a1, hα1, hf1, hd1, ha1, hF1, hD1, hA1⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) A
  obtain ⟨j2, zvp0, zvq0, hzp0, hzq0⟩ := hy_pair (Op.qExponent n p d) (Op.qExponent n q e)
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let α k := α1 (r1 k); let f0 k := f1 (r1 k); let d0 k := d1 (r1 k); let a0 k := a1 (r1 k)
  let zvp k := zvp0 (r2 k)
  let zvq k := zvq0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hf : payload hS.idxFin = g j f0 := hf1.trans (g_reidx r1 f1).symm
  have hd0 : payload hS.idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have ha : payload A = g j a0 := ha1.trans (g_reidx r1 a1).symm
  have hzp : Op.qExponent n p d = germ j zvp :=
    hzp0.trans ((germEquiv ℤ).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hzq : Op.qExponent n q e = germ j zvq :=
    hzq0.trans ((germEquiv ℤ).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hF' := ev_reidx (r := r1) hF1
  have hD' := ev_reidx (r := r1) hD1
  have hA' := ev_reidx (r := r1) hA1
  have hzp_nn : ∀ᶠ k in base j, 0 ≤ zvp k := by
    have h0 := qExponent_nonneg hn p hd
    rw [hzp, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm] at h0
    exact (hyPred₂_iff (· ≤ ·)).mp h0
  have hzq_nn : ∀ᶠ k in base j, 0 ≤ zvq k := by
    have h0 := qExponent_nonneg hn q he
    rw [hzq, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm] at h0
    exact (hyPred₂_iff (· ≤ ·)).mp h0
  let Nv : Sample → ℕ := fun k => p.val ^ (zvp k).toNat
  let Mv : Sample → ℕ := fun k => if useQ then q.val ^ (zvq k).toNat else 1
  have hcop : ∀ k, Nat.Coprime (Mv k) (Nv k) := fun k => by
    dsimp [Mv, Nv]
    cases hu : useQ
    · simp
    · simp only [ite_true]
      exact ((Nat.coprime_primes q.property p.property).mpr
        (fun h => hcop_pq hu (Subtype.ext h.symm))).pow _ _
  have hNv_pos : ∀ k, 0 < Nv k := fun k => pow_pos p.property.pos _
  have hMv_pos : ∀ k, 0 < Mv k := fun k => by
    dsimp [Mv]; split_ifs
    · exact pow_pos q.property.pos _
    · exact Nat.one_pos
  let bv : Sample → D.{0} := fun k =>
    ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
      mapMat (splitB K (Mv k) (Nv k)) (splitB_zero K (Mv k) (Nv k))
        (dToMat (α k) (MonoidAlgebra K G) (a0 k))⟩
  let cv : Sample → D.{0} := fun k =>
    ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
      mapMat (splitC K (Mv k) (Nv k)) (splitC_zero K (Mv k) (Nv k))
        (dToMat (α k) (MonoidAlgebra K G) (a0 k))⟩
  have htb : tok (g j bv) = (opObj S K G).token := by
    rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  have htc : tok (g j cv) = (opObj S K G).token := by
    rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  let B : Op S K G := fromPayload (opObj S K G) (g j bv) htb
  let C : Op S K G := fromPayload (opObj S K G) (g j cv) htc
  have hb_pay : payload B = g j bv :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply ⟨g j bv, htb⟩)
  have hc_pay : payload C = g j cv :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply ⟨g j cv, htc⟩)
  let Z : Op S K G := if useQ then Op.qpow n q e else 1
  have hZ_pay : payload Z = g j (fun k =>
      if h : (d0 k).type = DecidableEq (α k) then
        letI := cast h (d0 k).val
        ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
          Matrix.diagonal fun _ : α k => MonoidAlgebra.single (1 : G) (Mv k : K)⟩
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
    dsimp [Z, Mv]
    cases hu : useQ
    · simp only [ite_false, Bool.false_eq_true]
      have h1 := scalar_payload_rep (S := S) (G := G) (1 : Hy K) hα hd0 (germ_const j (1 : K)).symm hD'
      rw [op_scalar_one] at h1
      simpa using h1
    · simp only [ite_true]
      have hqsc : Op.qScalar (K := K) n q e = germ j (fun k => (q.val : K) ^ zvq k) := by
        unfold Op.qScalar; rw [hzq, show std q.val = germ j (fun _ => q.val) from (germ_const j q.val).symm]
        change hyMap₂ (fun (pr : ℕ) (z : ℤ) => (pr : K) ^ z) (germ j _) (germ j _) = _
        rw [hyMap₂_germ]
      rw [show Op.qpow n q e = Op.scalar (Op.qScalar n q e) from rfl,
        scalar_payload_rep (S := S) (G := G) (Op.qScalar (K := K) n q e) hα hd0 hqsc hD']
      apply geq.mpr
      refine hzq_nn.mono fun k hzk => ?_
      dsimp only
      split_ifs with h
      · letI := cast h (d0 k).val
        congr 1; apply Matrix.ext; intro i i'; by_cases he : i = i'
        · subst he; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
          congr 1; rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hzk]
        · rw [Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ he]
      · rfl
  have hP_pay : payload (Op.qpow (S := S) (K := K) (G := G) n p d) = g j (fun k =>
      if h : (d0 k).type = DecidableEq (α k) then
        letI := cast h (d0 k).val
        ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
          Matrix.diagonal fun _ : α k => MonoidAlgebra.single (1 : G) (Nv k : K)⟩
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
    have hqsc : Op.qScalar (K := K) n p d = germ j (fun k => (p.val : K) ^ zvp k) := by
      unfold Op.qScalar; rw [hzp, show std p.val = germ j (fun _ => p.val) from (germ_const j p.val).symm]
      change hyMap₂ (fun (pr : ℕ) (z : ℤ) => (pr : K) ^ z) (germ j _) (germ j _) = _
      rw [hyMap₂_germ]
    rw [show Op.qpow n p d = Op.scalar (Op.qScalar n p d) from rfl,
      scalar_payload_rep (S := S) (G := G) (Op.qScalar (K := K) n p d) hα hd0 hqsc hD']
    apply geq.mpr
    refine hzp_nn.mono fun k hzk => ?_
    dsimp only
    split_ifs with h
    · letI := cast h (d0 k).val
      congr 1; apply Matrix.ext; intro i i'; by_cases he : i = i'
      · subst he; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        congr 1; dsimp [Nv]; rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hzk]
      · rw [Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ he]
    · rfl
  have hA_int := (op_integral_iff_at A hα ha).mp hA.integral
  have hZB_pay := payload_op_mul Z B hα hf hd0 hZ_pay hb_pay
  have hPC_pay := payload_op_mul (Op.qpow n p d) C hα hf hd0 hP_pay hc_pay
  have hA_eq : A = Z * B + Op.qpow n p d * C := by
    apply payload_inj
    rw [ha, payload_op_add (Z * B) (Op.qpow n p d * C) hα hZB_pay hPC_pay]
    apply geq.mpr
    refine (hF'.and (hD'.and (hA'.and hA_int))).mono fun k ⟨hfk, hdk, hak, hint⟩ => ?_
    dsimp only
    have hfd : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) := ⟨hfk, hdk⟩
    simp only [dif_pos hfd, dif_pos hdk]
    have ha0_eq : a0 k = ⟨Matrix (α k) (α k) (MonoidAlgebra K G), dToMat (α k) (MonoidAlgebra K G) (a0 k)⟩ := by
      have aux : ∀ (x : D.{0}), x.type = Matrix (α k) (α k) (MonoidAlgebra K G) →
          x = ⟨Matrix (α k) (α k) (MonoidAlgebra K G), dToMat (α k) (MonoidAlgebra K G) x⟩ := by
        rintro ⟨t, v⟩ ht; dsimp only at ht; subst ht; simp [dToMat_mk]
      exact aux (a0 k) hak
    rw [ha0_eq]
    congr 1
    simp only [dToMat_mk]
    apply Matrix.ext; intro i i'; apply MonoidAlgebra.ext; apply Finsupp.ext; intro g
    letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
    rw [dif_pos hdk, dif_pos hdk]
    simp only [dToMat_mk, Matrix.add_apply, Matrix.diagonal_mul, MonoidAlgebra.coeff_add]
    have hs1 : ∀ (c0 : K) (m0 : MonoidAlgebra K G),
        (MonoidAlgebra.single (1 : G) c0 * m0).coeff g = c0 * m0.coeff g := fun c0 m0 => by
      rw [ma_coeff_mul_eq]
      by_cases hc0 : c0 = 0
      · simp [hc0]
      · have hsp : (MonoidAlgebra.single (1 : G) c0).coeff.support = {1} :=
          Finsupp.support_single_ne_zero 1 hc0
        rw [hsp, Finset.sum_singleton, inv_one, one_mul]
        congr 1; change Finsupp.single (1 : G) c0 1 = c0; exact Finsupp.single_eq_same
    rw [Finsupp.add_apply, hs1, hs1]
    dsimp only [bv, cv]
    rw [dToMat_mk, dToMat_mk]
    change ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g =
      (Mv k : K) * (mapMA (splitB K (Mv k) (Nv k)) (splitB_zero K (Mv k) (Nv k))
        ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i')).coeff g +
      (Nv k : K) * (mapMA (splitC K (Mv k) (Nv k)) (splitC_zero K (Mv k) (Nv k))
        ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i')).coeff g
    rw [mapMA_coeff, mapMA_coeff]
    exact split_eq K (hcop k) (hint i i' g)
  -- Support, integrality, and logHouse bounds for B and C
  obtain ⟨tA, htA, hsupA0⟩ := hA.supp
  have hsupA := (op_supported_iff_at A tA hα ha).mp hsupA0
  have hB_supp : B.FiniteSupport := ⟨tA, htA,
    (op_supported_iff_at B tA hα hb_pay).mpr (hsupA.mono fun k hk i i' g hg => by
      rw [dToMat_mk] at hg
      change (mapMA _ _ _).coeff g ≠ 0 at hg
      rw [mapMA_coeff] at hg
      exact hk i i' g fun hz => hg (by rw [hz, splitB_zero]))⟩
  have hC_supp : C.FiniteSupport := ⟨tA, htA,
    (op_supported_iff_at C tA hα hc_pay).mpr (hsupA.mono fun k hk i i' g hg => by
      rw [dToMat_mk] at hg
      change (mapMA _ _ _).coeff g ≠ 0 at hg
      rw [mapMA_coeff] at hg
      exact hk i i' g fun hz => hg (by rw [hz, splitC_zero]))⟩
  have hB_int : B.Integral := (op_integral_iff_at B hα hb_pay).mpr
    (Eventually.of_forall fun k i i' g => by
      rw [dToMat_mk]; change IsIntegral ℤ ((mapMA _ _ _).coeff g)
      rw [mapMA_coeff]; exact splitB_integral K (Mv k) (Nv k) _)
  have hC_int : C.Integral := (op_integral_iff_at C hα hc_pay).mpr
    (Eventually.of_forall fun k i i' g => by
      rw [dToMat_mk]; change IsIntegral ℤ ((mapMA _ _ _).coeff g)
      rw [mapMA_coeff]; exact splitC_integral K (Mv k) (Nv k) _)
  have hK_nn : 0 ≤ Real.log (splitConst K) := Real.log_nonneg (one_le_splitConst K)
  let xB : Hy ℝ := hintToReal (Op.qExponent n p d) * std (Real.log p.val) + std (Real.log (splitConst K))
  have hxB_eq : xB = germ j (fun k => (zvp k : ℝ) * Real.log p.val + Real.log (splitConst K)) := by
    dsimp only [xB]
    rw [hzp,
      show std (Real.log p.val) = germ j (fun _ => Real.log p.val) from (germ_const j _).symm,
      show std (Real.log (splitConst K)) = germ j (fun _ => Real.log (splitConst K)) from (germ_const j _).symm]
    change hyMap₂ (· + ·) (hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zvp)) (germ j _)) (germ j _) = _
    simp only [hyMap_germ, hyMap₂_germ]
  have hB_le := op_logHouse_le_of_bdd B hα hb_pay hxB_eq
    (hzp_nn.mono fun k hzk => by
      have hz0 : (0 : ℝ) ≤ (zvp k : ℝ) := by exact_mod_cast hzk
      exact add_nonneg (mul_nonneg hz0 (prime_log_pos p).le) hK_nn)
    (hzp_nn.mono fun k hzk i i' g w => by
      dsimp only [bv]
      rw [dToMat_mk]
      change ‖w ((mapMA (splitB K (Mv k) (Nv k)) (splitB_zero K (Mv k) (Nv k))
        ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i')).coeff g)‖ ≤
        Real.exp ((zvp k : ℝ) * Real.log p.val + Real.log (splitConst K))
      rw [mapMA_coeff]
      refine (norm_splitB_le K (hNv_pos k) _ w).trans_eq ?_
      dsimp only [Nv]
      rw [Nat.cast_pow, Real.exp_add, Real.exp_log (splitConst_pos K),
        show (zvp k : ℝ) = ((zvp k).toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hzk).symm,
        Real.exp_nat_mul, Real.exp_log (by exact_mod_cast p.property.pos : (0 : ℝ) < p.val)])
  have hB_st : HasSt (xB / hnatToReal n) d := by
    rw [show xB = _ from rfl, add_div]
    simpa only [add_zero] using hasSt_add (qLog_hasSt hn p d) (hasSt_std_div hn (Real.log (splitConst K)))
  obtain ⟨hB_good, hB_cost⟩ := op_good_of_bdd hn B hB_supp hB_int hB_st hB_le
  -- Cost bound for C
  let cA : Sample → ℝ := fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (w : Arch K),
    ‖w (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ ≤ Real.exp c}
  have hbdA := op_bdd_logHouse_at A hα ha (op_hfin_at j α hα) hA.supp
  let yQ : Hy ℝ := if useQ then hintToReal (Op.qExponent n q e) * std (Real.log q.val) else 0
  let xC : Hy ℝ := max (A.logHouse - hintToReal (Op.qExponent n p d) * std (Real.log p.val))
    (yQ + std (Real.log (splitConst K))) + std (Real.log 2)
  have hyQ_eq : yQ = germ j (fun k => Real.log (Mv k : ℝ)) := by
    dsimp [yQ, Mv]
    cases useQ
    · simp only [if_false, Bool.false_eq_true, Nat.cast_one, Real.log_one]
      exact (germ_const j (0 : ℝ)).symm
    · simp only [if_true, hzq, show std (Real.log q.val) = germ j (fun _ => Real.log q.val) from (germ_const j _).symm]
      change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zvq)) (germ j _) = _
      rw [hyMap_germ, hyMap₂_germ, germ_eq]
      exact hzq_nn.mono fun k hzk => by
        dsimp only
        rw [Nat.cast_pow, Real.log_pow]
        congr 1; exact_mod_cast (Int.toNat_of_nonneg hzk).symm
  have hxC_eq : xC = germ j (fun k =>
      max (cA k - (zvp k : ℝ) * Real.log p.val) (Real.log (Mv k : ℝ) + Real.log (splitConst K)) + Real.log 2) := by
    dsimp only [xC]
    rw [op_logHouse_eq_at A hα ha, hzp, hyQ_eq,
      show std (Real.log p.val) = germ j (fun _ => Real.log p.val) from (germ_const j _).symm,
      show std (Real.log (splitConst K)) = germ j (fun _ => Real.log (splitConst K)) from (germ_const j _).symm,
      show std (Real.log 2) = germ j (fun _ => Real.log 2) from (germ_const j _).symm]
    change hyMap₂ (· + ·) (hyMap₂ max
      (hyMap₂ (· - ·) (germ j cA) (hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zvp)) (germ j _)))
      (hyMap₂ (· + ·) (germ j _) (germ j _))) (germ j _) = _
    simp only [hyMap_germ, hyMap₂_germ]
  have hC_le := op_logHouse_le_of_bdd C hα hc_pay hxC_eq
    (Eventually.of_forall fun k => add_nonneg (le_trans (add_nonneg (Real.log_nonneg (by exact_mod_cast hMv_pos k)) hK_nn) (le_max_right _ _)) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    ((hzp_nn.and (hA_int.and hbdA)).mono fun k ⟨hzk, hint, hbk⟩ i i' g w => by
      rw [dToMat_mk]; change ‖w ((mapMA _ _ _).coeff g)‖ ≤ Real.exp _
      rw [mapMA_coeff]
      have hlogN : Real.log (Nv k : ℝ) = (zvp k : ℝ) * Real.log p.val := by
        dsimp [Nv]; rw [Nat.cast_pow, Real.log_pow]
        congr 1; exact_mod_cast Int.toNat_of_nonneg hzk
      rw [← hlogN]
      exact norm_splitC_le K (hcop k) (hMv_pos k) (hNv_pos k) (hint i i' g) (fun v => hbk i i' g v) w)
  have hyQ_st : HasSt (yQ / hnatToReal n) (if useQ then e else 0) := by
    dsimp [yQ]; cases useQ
    · simp only [if_false, Bool.false_eq_true]; exact hasSt_zero_div n
    · simp only [if_true]; exact qLog_hasSt hn q e
  have hC_st : HasSt (xC / hnatToReal n) (max (Op.cost n A - d) (if useQ then e else 0)) := by
    rw [show xC = _ from rfl, add_div, ← max_div_div_right (cast_pos_of_fits hn).le,
      sub_div, add_div]
    have h1 := hasSt_sub' (op_good_hasSt hn hA) (qLog_hasSt hn p d)
    have h2 : HasSt ((yQ / hnatToReal n) + (std (Real.log (splitConst K)) / hnatToReal n))
        (if useQ then e else 0) := by
      simpa only [add_zero] using hasSt_add hyQ_st (hasSt_std_div hn (Real.log (splitConst K)))
    simpa only [add_zero] using hasSt_add (hasSt_max h1 h2) (hasSt_std_div hn (Real.log 2))
  obtain ⟨hC_good, hC_cost0⟩ := op_good_of_bdd hn C hC_supp hC_int hC_st hC_le
  have hC_cost : Op.cost n C ≤ e := hC_cost0.trans (max_le (by linarith) (by split_ifs <;> linarith))
  -- Scalar preservation
  have hsc_map : ∀ (f : Sample → K → K) (hf0 : ∀ k, f k 0 = 0) (M : Op S K G)
      (hM : payload M = g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
        mapMat (f k) (hf0 k) (dToMat (α k) (MonoidAlgebra K G) (a0 k))⟩)),
      OpScalar A → OpScalar M := by
    intro f hf0 M hM ⟨x, hxA⟩
    obtain ⟨jx, xv0, hxv0⟩ := hy_single x
    let j3 := j.joint jx
    let ra := Reidx.grow (ShelfModel.Stage.le_joint_left j jx)
    let rb := Reidx.grow (ShelfModel.Stage.le_joint_right j jx)
    have hα3 : S.token = g j3 (fun k => α (ra k)) := hα.trans (g_reidx ra α).symm
    have hd3 : payload hS.idxDec = g j3 (fun k => d0 (ra k)) := hd0.trans (g_reidx ra d0).symm
    have hx3 : x = germ j3 (fun k => xv0 (rb k)) :=
      hxv0.trans ((germEquiv K).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx rb _).symm))
    have hD3 := ev_reidx (r := ra) hD'
    have hpa3 := scalar_payload_rep (S := S) (G := G) x hα3 hd3 hx3 hD3
    rw [← hxA, ha, ← g_reidx ra] at hpa3
    have hea : ∀ᶠ k in base j3, a0 (ra k) = _ := geq.mp hpa3
    let yv : Sample → K := fun k => f (ra k) (xv0 (rb k))
    refine ⟨germ j3 yv, ?_⟩
    apply payload_inj
    rw [scalar_payload_rep (S := S) (G := G) (germ j3 yv) hα3 hd3 rfl hD3, hM, ← g_reidx ra]
    apply geq.mpr
    refine (hD3.and hea).mono fun k ⟨hdk, hek⟩ => ?_
    dsimp only; rw [dif_pos hdk, hek, dif_pos hdk, dToMat_mk]
    letI := cast hdk (d0 (ra k)).val
    congr 1; apply Matrix.ext; intro i i'
    by_cases he : i = i'
    · subst he; simp [mapMat, Matrix.diagonal_apply, mapMA_single, yv]
    · simp [mapMat, Matrix.diagonal_apply, he, mapMA_zero]
  exact ⟨B, C, hA_eq, hB_good, hC_good, hB_cost, hC_cost,
    hsc_map _ (fun k => splitB_zero K (Mv k) (Nv k)) B hb_pay,
    hsc_map _ (fun k => splitC_zero K (Mv k) (Nv k)) C hc_pay⟩

theorem op_good_split {D : Script}
    {A : D.R} (hA : Op.Good D.n A) {p q : Nat.Primes} (hpq : p ≠ q)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost D.n A ≤ d + e) :
    ∃ B C : D.R, A = scriptPow D q e * B + scriptPow D p d * C ∧
      Op.Good D.n B ∧ Op.Good D.n C ∧ Op.cost D.n B ≤ d ∧ Op.cost D.n C ≤ e ∧
      (OpScalar A → OpScalar B) ∧ (OpScalar A → OpScalar C) := by
  simpa using op_split_core hA p q true (fun _ => hpq) hd he hc

theorem op_good_radix {D : Script}
    {A : D.R} (hA : Op.Good D.n A) (p : Nat.Primes)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost D.n A ≤ d + e) :
    ∃ B C : D.R, A = B + scriptPow D p d * C ∧
      Op.Good D.n B ∧ Op.Good D.n C ∧ Op.cost D.n B ≤ d ∧ Op.cost D.n C ≤ e ∧
      (OpScalar A → OpScalar B) ∧ (OpScalar A → OpScalar C) := by
  simpa using op_split_core hA p p false (fun h => by cases h) hd he hc

end ElementarySplit

end Conjectures.Bsd.ShaAvTapeP457Generation
