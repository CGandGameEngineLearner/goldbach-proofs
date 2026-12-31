import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.SymProj2

/-
Polynomial approximation of the k-site symmetrizer on a cube by (k+1) ak(k, 2 L / |B|)
and L^2 concentration for single cubes and disjoint pairs of cubes.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology MeasureTheory intervalIntegral
open scoped Classical BigOperators Matrix

section SymOpApprox

def sphAvgC (f : ℝ → ℝ → ℂ) : ℂ :=
  (4 * Real.pi : ℂ)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), f z θ

def sphAvgR (f : ℝ → ℝ → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), f z θ

lemma sphAvgC_ofReal (f : ℝ → ℝ → ℝ) :
    sphAvgC (fun z θ => (f z θ : ℂ)) = ((sphAvgR f : ℝ) : ℂ) := by
  unfold sphAvgC sphAvgR
  simp_rw [intervalIntegral.integral_ofReal]
  push_cast; rfl

lemma sphAvgR_nVec_odd (m : ℕ) (hm : Odd m) (a : Fin m → Fin 3) :
    sphAvgR (fun z θ => ∏ i : Fin m, nVec z θ (a i)) = 0 := by
  unfold sphAvgR
  have hneg : ∀ z θ : ℝ, nVec (-z) (θ + Real.pi) = fun i => -nVec z θ i := fun z θ => by
    funext i; fin_cases i <;> simp [nVec, Real.cos_add_pi, Real.sin_add_pi]
  have hθ : ∀ z : ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec (-z) θ (a i)) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i))) := by
    intro z
    have hper : Function.Periodic (fun θ : ℝ => ∏ i : Fin m, nVec (-z) θ (a i)) (2 * Real.pi) :=
      fun θ => Finset.prod_congr rfl fun i _ => by
        generalize a i = c; fin_cases c <;> simp [nVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hsh := hper.intervalIntegral_add_eq Real.pi 0
    simp only [zero_add, add_comm Real.pi (2 * Real.pi)] at hsh
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun θ : ℝ => ∏ i : Fin m, nVec (-z) θ (a i)) (a := 0) (b := 2 * Real.pi) Real.pi
    simp only [zero_add] at hcomp
    rw [← hsh, ← hcomp]
    have hfn : (fun θ : ℝ => ∏ i : Fin m, nVec (-z) (θ + Real.pi) (a i)) =
        fun θ => -(∏ i : Fin m, nVec z θ (a i)) := funext fun θ => by
      simp_rw [hneg z θ]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hm.neg_one_pow, neg_one_mul]
    rw [hfn, intervalIntegral.integral_neg]
  have hz : ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i)) =
      -(∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i))) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i)))
      (a := (-1 : ℝ)) (b := 1)
    simp only [neg_neg] at hcomp
    calc ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i))
        = ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec (-z) θ (a i)) := hcomp.symm
      _ = ∫ z in (-1 : ℝ)..1, -(∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i))) :=
          intervalIntegral.integral_congr fun z _ => hθ z
      _ = -(∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i))) :=
          intervalIntegral.integral_neg
  have h0 : ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i)) = 0 := by
    linarith
  show (4 * Real.pi)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), (∏ i : Fin m, nVec z θ (a i)) = 0
  rw [h0, mul_zero]

lemma list_prod_swap_adj {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin 3 → Matrix m m ℂ) (hA : ∀ a, opLe (A a) 1)
    {δ : ℝ} (hcomm : ∀ a b, opLe (A a * A b - A b * A a) δ)
    (l₁ l₂ : List (Fin 3)) (a b : Fin 3) :
    opLe (((l₁ ++ [a, b] ++ l₂).map A).prod - ((l₁ ++ [b, a] ++ l₂).map A).prod) δ := by
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one]
  have h1 : (l₁.map A).prod * (A a * A b) * (l₂.map A).prod -
      (l₁.map A).prod * (A b * A a) * (l₂.map A).prod =
      (l₁.map A).prod * (A a * A b - A b * A a) * (l₂.map A).prod := by
    simp only [mul_sub, sub_mul]
  rw [h1]
  have op1 : opLe (l₁.map A).prod 1 :=
    opLe_list_prod _ fun M hM => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM; exact hA x
  have op2 : opLe (l₂.map A).prod 1 :=
    opLe_list_prod _ fun M hM => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM; exact hA x
  simpa using opLe_mul (opLe_mul op1 (hcomm a b)) op2

lemma list_prod_count_opLe {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin 3 → Matrix m m ℂ) (hA : ∀ a, opLe (A a) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hcomm : ∀ a b, opLe (A a * A b - A b * A a) δ)
    (w : List (Fin 3)) :
    let c := fun a : Fin 3 => w.count a
    opLe ((w.map A).prod - (A 0 ^ c 0 * A 1 ^ c 1 * A 2 ^ c 2)) ((w.length ^ 2 : ℝ) * δ) := by
  -- Bubble each `2` to the right, then each `1` to the right (≤ len swaps per element -> ≤ len^2 total)
  have hmove_end : ∀ (x : Fin 3) (l : List (Fin 3)) (l' : List (Fin 3)),
      opLe (((l' ++ [x] ++ l).map A).prod - ((l' ++ l ++ [x]).map A).prod) ((l.length : ℝ) * δ) := by
    intro x l; induction l with
    | nil =>
      intro l'; simp only [List.append_nil, sub_self, List.length_nil, Nat.cast_zero, zero_mul]
      exact opLe_zero
    | cons y l ih =>
      intro l'
      have h1 := list_prod_swap_adj A hA hcomm l' l x y
      have h2 := ih (l' ++ [y])
      have heq1 : l' ++ [x] ++ y :: l = l' ++ [x, y] ++ l := by simp
      have heq2 : l' ++ [y, x] ++ l = (l' ++ [y]) ++ [x] ++ l := by simp
      have heq3 : (l' ++ [y]) ++ l ++ [x] = l' ++ y :: l ++ [x] := by simp
      rw [heq1, ← heq3]
      have hadd := opLe_add h1 h2
      rw [heq2, sub_add_sub_cancel] at hadd
      refine opLe_mono hadd ?_
      simp [List.length_cons]; push_cast; ring_nf; linarith
  have hsort : ∀ (l : List (Fin 3)),
      let s := List.replicate (l.count 0) (0 : Fin 3) ++
        List.replicate (l.count 1) (1 : Fin 3) ++
        List.replicate (l.count 2) (2 : Fin 3)
      opLe ((l.map A).prod - (s.map A).prod) ((l.length ^ 2 : ℝ) * δ) := by
    intro l
    induction l with
    | nil =>
      simp only [List.count_nil, List.replicate_zero, List.append_nil, List.map_nil,
        List.prod_nil, sub_self, List.length_nil, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul]
      exact opLe_zero
    | cons x l ih =>
      set s := List.replicate (l.count 0) (0 : Fin 3) ++
        List.replicate (l.count 1) (1 : Fin 3) ++
        List.replicate (l.count 2) (2 : Fin 3)
      have hs_len : s.length = l.length := by
        simp only [s, List.length_append, List.length_replicate]
        have hsum : ∀ xs : List (Fin 3), ∑ a : Fin 3, xs.count a = xs.length := fun xs => by
          induction xs with
          | nil => simp
          | cons y xs ihl =>
            have hc : ∀ a : Fin 3, (y :: xs).count a = xs.count a + if y = a then 1 else 0 := fun a => by
              rw [List.count_cons]; split_ifs with h1 h2 <;> simp_all
            simp_rw [hc]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
              ite_eq_left (mem_univ y), List.length_cons, ihl]
        simpa [Fin.sum_univ_three] using hsum l
      have hstep1 : opLe (((x :: l).map A).prod - ((x :: s).map A).prod) ((l.length ^ 2 : ℝ) * δ) := by
        simp only [List.map_cons, List.prod_cons, ← mul_sub]
        simpa using opLe_mul (hA x) ih
      have hstep2 : opLe (((x :: s).map A).prod -
          ((List.replicate ((x :: l).count 0) (0 : Fin 3) ++
            List.replicate ((x :: l).count 1) (1 : Fin 3) ++
            List.replicate ((x :: l).count 2) (2 : Fin 3)).map A).prod) ((l.length : ℝ) * δ) := by
        have hmatch : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
        rcases hmatch with rfl | rfl | rfl
        · have he : ((0 : Fin 3) :: s) =
              List.replicate (((0 : Fin 3) :: l).count 0) (0 : Fin 3) ++
              List.replicate (((0 : Fin 3) :: l).count 1) (1 : Fin 3) ++
              List.replicate (((0 : Fin 3) :: l).count 2) (2 : Fin 3) := by
            simp [s, List.replicate_succ]
          rw [he, sub_self]; exact opLe_mono opLe_zero (by positivity)
        · have h := hmove_end (1 : Fin 3) (List.replicate (l.count 0) (0 : Fin 3)) []
          simp only [List.nil_append] at h
          have hmul := opLe_mul h (opLe_list_prod ((List.replicate (l.count 1) (1 : Fin 3) ++
            List.replicate (l.count 2) (2 : Fin 3)).map A) fun M hM => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hM; exact hA y)
          have hrew : ((1 : Fin 3) :: s).map A =
              ([(1 : Fin 3)] ++ List.replicate (l.count 0) (0 : Fin 3)).map A ++
              (List.replicate (l.count 1) (1 : Fin 3) ++ List.replicate (l.count 2) (2 : Fin 3)).map A := by
            simp [s, List.map_append]
          have hrew2 : (List.replicate (((1 : Fin 3) :: l).count 0) (0 : Fin 3) ++
              List.replicate (((1 : Fin 3) :: l).count 1) (1 : Fin 3) ++
              List.replicate (((1 : Fin 3) :: l).count 2) (2 : Fin 3)).map A =
              (List.replicate (l.count 0) (0 : Fin 3) ++ [(1 : Fin 3)]).map A ++
              (List.replicate (l.count 1) (1 : Fin 3) ++ List.replicate (l.count 2) (2 : Fin 3)).map A := by
            have hc0 : ((1 : Fin 3) :: l).count (0 : Fin 3) = l.count (0 : Fin 3) := by simp [List.count_cons]
            have hc1 : ((1 : Fin 3) :: l).count (1 : Fin 3) = l.count (1 : Fin 3) + 1 := by simp [List.count_cons]
            have hc2 : ((1 : Fin 3) :: l).count (2 : Fin 3) = l.count (2 : Fin 3) := by simp [List.count_cons]
            rw [hc0, hc1, hc2, List.replicate_succ]
            simp [List.map_append, List.append_assoc]
          rw [hrew, hrew2, List.prod_append, List.prod_append, ← sub_mul]
          refine opLe_mono (by simpa using hmul) ?_
          have : l.count (0 : Fin 3) ≤ l.length := List.count_le_length
          nlinarith [Nat.cast_le (α := ℝ).mpr this]
        · have h := hmove_end (2 : Fin 3) s []
          simp only [List.nil_append] at h
          have hrew : ((2 : Fin 3) :: s) = [(2 : Fin 3)] ++ s := rfl
          have hrew2 : List.replicate (((2 : Fin 3) :: l).count 0) (0 : Fin 3) ++
              List.replicate (((2 : Fin 3) :: l).count 1) (1 : Fin 3) ++
              List.replicate (((2 : Fin 3) :: l).count 2) (2 : Fin 3) =
              s ++ [(2 : Fin 3)] := by
            have hc0 : ((2 : Fin 3) :: l).count (0 : Fin 3) = l.count (0 : Fin 3) := by simp [List.count_cons]
            have hc1 : ((2 : Fin 3) :: l).count (1 : Fin 3) = l.count (1 : Fin 3) := by simp [List.count_cons]
            have hc2 : ((2 : Fin 3) :: l).count (2 : Fin 3) = l.count (2 : Fin 3) + 1 := by simp [List.count_cons]
            rw [hc0, hc1, hc2, List.replicate_succ']
            simp [s, List.append_assoc]
          rw [hrew, hrew2]
          rw [← hs_len]; exact h
      have htot := opLe_add hstep1 hstep2
      rw [sub_add_sub_cancel] at htot
      refine opLe_mono htot ?_
      simp [List.length_cons]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) l.length]
  have hs := hsort w
  dsimp only at hs
  have heq : ((List.replicate (w.count 0) (0 : Fin 3) ++
      List.replicate (w.count 1) (1 : Fin 3) ++
      List.replicate (w.count 2) (2 : Fin 3)).map A).prod =
      A 0 ^ w.count 0 * A 1 ^ w.count 1 * A 2 ^ w.count 2 := by
    simp [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, mul_assoc]
  rwa [heq] at hs

lemma sphAvgR_monomial (d0 d1 d2 : ℕ) :
    let t := (d0 + d1 + d2) / 2
    sphAvgR (fun z θ => nVec z θ 0 ^ d0 * nVec z θ 1 ^ d1 * nVec z θ 2 ^ d2) =
    if Even d0 ∧ Even d1 ∧ Even d2 then
      (1 / ((2 * t + 1 : ℕ) : ℝ)) *
      ((t.factorial : ℝ) / (((d0 / 2).factorial : ℝ) * ((d1 / 2).factorial : ℝ) * ((d2 / 2).factorial : ℝ))) /
      (((2 * t).factorial : ℝ) / ((d0.factorial : ℝ) * (d1.factorial : ℝ) * (d2.factorial : ℝ)))
    else 0 := by
  intro t
  have htrig : ∀ a b : ℕ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b =
      if Even a ∧ Even b then
        ((a.factorial : ℝ) * (b.factorial : ℝ)) /
        ((4 : ℝ) ^ (a / 2 + b / 2) * ((a / 2).factorial : ℝ) * ((b / 2).factorial : ℝ) *
          ((a / 2 + b / 2).factorial : ℝ))
      else 0 := by
    intro a b
    by_cases ha : Even a
    · by_cases hb : Even b
      · rw [ite_eq_left ⟨ha, hb⟩]
        obtain ⟨e0, rfl⟩ := ha
        obtain ⟨e1, rfl⟩ := hb
        rw [show e0 + e0 = 2 * e0 by ring, show e1 + e1 = 2 * e1 by ring,
          show 2 * e0 / 2 = e0 by omega, show 2 * e1 / 2 = e1 by omega]
        have hind : ∀ p q : ℕ,
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.cos θ ^ (2 * p) * Real.sin θ ^ (2 * q) =
            ((2 * p).factorial : ℝ) * ((2 * q).factorial : ℝ) /
            ((4 : ℝ) ^ (p + q) * (p.factorial : ℝ) * (q.factorial : ℝ) * ((p + q).factorial : ℝ)) := by
          intro p q; induction q generalizing p with
          | zero =>
            simp only [mul_zero, pow_zero, mul_one, Nat.factorial_zero, add_zero, avg_cos_even_pow]
            have hcb := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2 * p by omega)
            rw [show 2 * p - p = p by omega] at hcb
            have hfp : (p.factorial : ℝ) ≠ 0 := by positivity
            have h4 : (4 : ℝ) ^ p ≠ 0 := by positivity
            have hcr : ((2 * p).choose p : ℝ) * ((p.factorial : ℝ) * (p.factorial : ℝ)) =
                ((2 * p).factorial : ℝ) := by
              exact_mod_cast (by linarith : (2 * p).choose p * (p.factorial * p.factorial) = (2 * p).factorial)
            field_simp; linarith
          | succ q ih =>
            have hsin2 : ∀ θ : ℝ, Real.cos θ ^ (2 * p) * Real.sin θ ^ (2 * (q + 1)) =
                Real.cos θ ^ (2 * p) * Real.sin θ ^ (2 * q) -
                Real.cos θ ^ (2 * (p + 1)) * Real.sin θ ^ (2 * q) := fun θ => by
              rw [show 2 * (q + 1) = 2 * q + 2 by ring, show 2 * (p + 1) = 2 * p + 2 by ring,
                pow_add, pow_add, Real.sin_sq]; ring
            simp_rw [hsin2]
            have hsub_i : ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (Real.cos θ ^ (2 * p) * Real.sin θ ^ (2 * q) -
                  Real.cos θ ^ (2 * (p + 1)) * Real.sin θ ^ (2 * q)) =
                (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * p) * Real.sin θ ^ (2 * q)) -
                (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * (p + 1)) * Real.sin θ ^ (2 * q)) :=
              intervalIntegral.integral_sub
                (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)
                (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)
            rw [hsub_i, mul_sub, ih p, ih (p + 1)]
            rw [show p + 1 + q = (p + q) + 1 by omega, show p + (q + 1) = (p + q) + 1 by omega,
              Nat.factorial_succ (p + q), Nat.factorial_succ p, Nat.factorial_succ q,
              show 2 * (p + 1) = (2 * p + 1) + 1 by omega,
              show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
              Nat.factorial_succ (2 * p + 1), Nat.factorial_succ (2 * p),
              Nat.factorial_succ (2 * q + 1), Nat.factorial_succ (2 * q)]
            have : (4 : ℝ) ^ (p + q) ≠ 0 := by positivity
            have : (p.factorial : ℝ) ≠ 0 := by positivity
            have : (q.factorial : ℝ) ≠ 0 := by positivity
            have : ((p + q).factorial : ℝ) ≠ 0 := by positivity
            have : ((p + q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp; ring
        exact hind e0 e1
      · -- Odd b: θ ↦ -θ kills the integral
        rw [ite_eq_right (by tauto)]
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun θ : ℝ => Real.cos θ ^ a * Real.sin θ ^ b) (a := (0 : ℝ)) (b := 2 * Real.pi)
        have hper : Function.Periodic (fun θ : ℝ => Real.cos θ ^ a * Real.sin θ ^ b) (2 * Real.pi) :=
          fun θ => by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
        have hsh := hper.intervalIntegral_add_eq (-2 * Real.pi) 0
        simp only [zero_add] at hsh
        rw [show (-2 * Real.pi : ℝ) + 2 * Real.pi = 0 by ring] at hsh
        have hfn : (fun θ : ℝ => Real.cos (-θ) ^ a * Real.sin (-θ) ^ b) =
            fun θ => -(Real.cos θ ^ a * Real.sin θ ^ b) := funext fun θ => by
          rw [Real.cos_neg, Real.sin_neg, (Nat.not_even_iff_odd.mp hb).neg_pow]; ring
        rw [hfn, intervalIntegral.integral_neg] at hcomp
        rw [show -(2 * Real.pi) = -2 * Real.pi by ring, neg_zero] at hcomp
        have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b = 0 := by linarith
        rw [h0, mul_zero]
    · -- Odd a: θ ↦ θ + π kills the integral
      rw [ite_eq_right (by tauto)]
      have hper : Function.Periodic (fun θ : ℝ => Real.cos θ ^ a * Real.sin θ ^ b) (2 * Real.pi) :=
        fun θ => by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hsh := hper.intervalIntegral_add_eq Real.pi 0
      simp only [zero_add, add_comm Real.pi (2 * Real.pi)] at hsh
      have hcomp := intervalIntegral.integral_comp_add_right
        (f := fun θ : ℝ => Real.cos θ ^ a * Real.sin θ ^ b) (a := 0) (b := 2 * Real.pi) Real.pi
      simp only [zero_add] at hcomp
      have hfn : (fun θ : ℝ => Real.cos (θ + Real.pi) ^ a * Real.sin (θ + Real.pi) ^ b) =
          fun θ => (-1 : ℝ) ^ (a + b) * (Real.cos θ ^ a * Real.sin θ ^ b) := funext fun θ => by
        rw [Real.cos_add_pi, Real.sin_add_pi, neg_pow, neg_pow, pow_add]; ring
      rw [hfn, intervalIntegral.integral_const_mul] at hcomp
      by_cases hab : Even b
      · have ho : Odd (a + b) := (Nat.not_even_iff_odd.mp ha).add_even hab
        rw [ho.neg_one_pow, neg_one_mul] at hcomp
        have hcomp' : -(∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b := by
          rw [hcomp, hsh]
        have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b = 0 := by linarith
        rw [h0, mul_zero]
      · have hcomp2 := intervalIntegral.integral_comp_neg
          (f := fun θ : ℝ => Real.cos θ ^ a * Real.sin θ ^ b) (a := (0 : ℝ)) (b := 2 * Real.pi)
        have hsh2 := hper.intervalIntegral_add_eq (-2 * Real.pi) 0
        simp only [zero_add] at hsh2
        rw [show (-2 * Real.pi : ℝ) + 2 * Real.pi = 0 by ring] at hsh2
        have hfn2 : (fun θ : ℝ => Real.cos (-θ) ^ a * Real.sin (-θ) ^ b) =
            fun θ => -(Real.cos θ ^ a * Real.sin θ ^ b) := funext fun θ => by
          rw [Real.cos_neg, Real.sin_neg, (Nat.not_even_iff_odd.mp hab).neg_pow]; ring
        rw [hfn2, intervalIntegral.integral_neg, show -(2 * Real.pi) = -2 * Real.pi by ring, neg_zero] at hcomp2
        have hsh2' : ∫ θ in (-2 * Real.pi : ℝ)..0, Real.cos θ ^ a * Real.sin θ ^ b =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b := by
          simpa [zero_add] using hsh2
        rw [hsh2'] at hcomp2
        have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b = 0 := by linarith
        rw [h0, mul_zero]
  -- Now combine `htrig` with `sphZInt` closed form!
  have hθ_int : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        nVec z θ 0 ^ d0 * nVec z θ 1 ^ d1 * nVec z θ 2 ^ d2 =
      if Even d0 ∧ Even d1 then
        ((d0.factorial : ℝ) * (d1.factorial : ℝ)) /
        ((4 : ℝ) ^ (d0 / 2 + d1 / 2) * ((d0 / 2).factorial : ℝ) * ((d1 / 2).factorial : ℝ) *
          ((d0 / 2 + d1 / 2).factorial : ℝ)) *
        ((1 - z ^ 2) ^ (d0 / 2 + d1 / 2) * z ^ d2)
      else 0 := by
    intro z hz
    have hfn : (fun θ : ℝ => nVec z θ 0 ^ d0 * nVec z θ 1 ^ d1 * nVec z θ 2 ^ d2) =
        fun θ => (Real.sqrt (1 - z ^ 2) ^ (d0 + d1) * z ^ d2) *
          (Real.cos θ ^ d0 * Real.sin θ ^ d1) := funext fun θ => by
      simp [nVec, mul_pow, pow_add]; ring
    rw [hfn, intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (2 * Real.pi)⁻¹, mul_assoc, htrig d0 d1]
    by_cases h01 : Even d0 ∧ Even d1
    · rw [ite_eq_left h01, ite_eq_left h01]
      have heq : d0 + d1 = 2 * (d0 / 2 + d1 / 2) := by
        obtain ⟨e0, rfl⟩ := h01.1; obtain ⟨e1, rfl⟩ := h01.2; omega
      rw [heq, pow_mul, Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; ring
    · simp [h01]
  have hrew : sphAvgR (fun z θ => nVec z θ 0 ^ d0 * nVec z θ 1 ^ d1 * nVec z θ 2 ^ d2) =
      (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1,
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          nVec z θ 0 ^ d0 * nVec z θ 1 ^ d1 * nVec z θ 2 ^ d2 := by
    unfold sphAvgR; rw [intervalIntegral.integral_const_mul]; ring
  rw [hrew, intervalIntegral.integral_congr fun z hz =>
    hθ_int z (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz)]
  by_cases h01 : Even d0 ∧ Even d1
  · simp only [h01, true_and, ite_true]
    rw [intervalIntegral.integral_const_mul]
    by_cases h2 : Even d2
    · rw [ite_eq_left h2]
      obtain ⟨e0, rfl⟩ := h01.1
      obtain ⟨e1, rfl⟩ := h01.2
      obtain ⟨e2, rfl⟩ := h2
      have ht_eq : t = e0 + e1 + e2 := by dsimp only [t]; omega
      rw [ht_eq, show e0 + e0 = 2 * e0 by ring, show e1 + e1 = 2 * e1 by ring,
        show e2 + e2 = 2 * e2 by ring, show 2 * e0 / 2 = e0 by omega,
        show 2 * e1 / 2 = e1 by omega, show 2 * e2 / 2 = e2 by omega]
      have hcf : ∀ a' b' : ℕ, sphZInt a' b' =
          (4 : ℝ) ^ a' * (a'.factorial : ℝ) * ((2 * b').factorial : ℝ) *
          ((a' + b').factorial : ℝ) /
          ((b'.factorial : ℝ) * ((2 * (a' + b') + 1).factorial : ℝ)) := by
        intro a'; induction a' with
        | zero =>
          intro b'; simp only [sphZInt_zero, pow_zero, Nat.factorial_zero, one_mul, zero_add]
          rw [Nat.factorial_succ (2 * b')]
          have : (b'.factorial : ℝ) ≠ 0 := by positivity
          have : ((2 * b').factorial : ℝ) ≠ 0 := by positivity
          have : ((2 * b' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp
        | succ a' iha =>
          intro b'
          rw [sphZInt_succ a' b', iha b', Nat.factorial_succ a',
            show a' + 1 + b' = (a' + b') + 1 by omega, Nat.factorial_succ (a' + b'),
            show 2 * (a' + b' + 1) + 1 = (2 * (a' + b') + 1) + 2 by omega,
            Nat.factorial_succ (2 * (a' + b') + 1 + 1),
            Nat.factorial_succ (2 * (a' + b') + 1)]
          have : (b'.factorial : ℝ) ≠ 0 := by positivity
          have : ((2 * (a' + b') + 1).factorial : ℝ) ≠ 0 := by positivity
          have : ((2 * (a' + b') + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          have : ((2 * (a' + b') + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show 2 * (a' + b') + 1 + 1 = 2 * (a' + b') + 2 by omega]
          push_cast; field_simp; ring
      rw [show (2 : ℝ)⁻¹ * (((2 * e0).factorial : ℝ) * ((2 * e1).factorial : ℝ) /
            ((4 : ℝ) ^ (e0 + e1) * (e0.factorial : ℝ) * (e1.factorial : ℝ) * ((e0 + e1).factorial : ℝ)) *
            ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (e0 + e1) * z ^ (2 * e2)) =
          ((2 * e0).factorial : ℝ) * ((2 * e1).factorial : ℝ) /
            ((4 : ℝ) ^ (e0 + e1) * (e0.factorial : ℝ) * (e1.factorial : ℝ) * ((e0 + e1).factorial : ℝ)) *
            sphZInt (e0 + e1) e2 by unfold sphZInt; ring]
      rw [hcf (e0 + e1) e2, Nat.factorial_succ (2 * (e0 + e1 + e2))]
      have : (4 : ℝ) ^ (e0 + e1) ≠ 0 := by positivity
      have : (e0.factorial : ℝ) ≠ 0 := by positivity
      have : (e1.factorial : ℝ) ≠ 0 := by positivity
      have : (e2.factorial : ℝ) ≠ 0 := by positivity
      have : ((e0 + e1).factorial : ℝ) ≠ 0 := by positivity
      have : ((2 * e0).factorial : ℝ) ≠ 0 := by positivity
      have : ((2 * e1).factorial : ℝ) ≠ 0 := by positivity
      have : ((2 * e2).factorial : ℝ) ≠ 0 := by positivity
      have : ((2 * (e0 + e1 + e2)).factorial : ℝ) ≠ 0 := by positivity
      have : ((2 * (e0 + e1 + e2) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    · rw [ite_eq_right h2]
      have ho : ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (d0 / 2 + d1 / 2) * z ^ d2 = 0 := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun z : ℝ => (1 - z ^ 2) ^ (d0 / 2 + d1 / 2) * z ^ d2) (a := (-1 : ℝ)) (b := 1)
        simp only [neg_neg, neg_sq] at hcomp
        have hfn : (fun z : ℝ => (1 - z ^ 2) ^ (d0 / 2 + d1 / 2) * (-z) ^ d2) =
            fun z => -((1 - z ^ 2) ^ (d0 / 2 + d1 / 2) * z ^ d2) := funext fun z => by
          rw [(Nat.not_even_iff_odd.mp h2).neg_pow]; ring
        rw [hfn, intervalIntegral.integral_neg] at hcomp; linarith
      rw [ho, mul_zero, mul_zero]
  · rw [ite_eq_right (by intro ⟨h0, h1, _⟩; exact h01 ⟨h0, h1⟩)]
    simp_rw [ite_eq_right h01, intervalIntegral.integral_zero, mul_zero]

private lemma prod_nVec_eq_monomial {n : ℕ} (f : Fin n → Fin 3) (z θ : ℝ) :
    ∏ i : Fin n, nVec z θ (f i) =
    nVec z θ 0 ^ (univ.filter fun i => f i = 0).card *
    nVec z θ 1 ^ (univ.filter fun i => f i = 1).card *
    nVec z θ 2 ^ (univ.filter fun i => f i = 2).card := by
  have hs : (univ : Finset (Fin n)) =
      (univ.filter fun i => f i = 0) ∪ (univ.filter fun i => f i = 1) ∪
      (univ.filter fun i => f i = 2) := by
    ext i
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    generalize f i = c; fin_cases c <;> simp
  have h1 : ∀ a : Fin 3, ∏ i ∈ univ.filter (fun i => f i = a), nVec z θ (f i) =
      nVec z θ a ^ (univ.filter fun i => f i = a).card := fun a => by
    rw [Finset.prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], Finset.prod_const]
  conv_lhs => rw [hs]
  rw [Finset.prod_union (Finset.disjoint_left.mpr fun i h1' h2' => by
    simp only [mem_union, mem_filter, mem_univ, true_and] at h1' h2'
    rcases h1' with h1' | h1'
    · have hv := congrArg Fin.val (h1'.symm.trans h2'); simp at hv
    · have hv := congrArg Fin.val (h1'.symm.trans h2'); simp at hv)]
  rw [Finset.prod_union (Finset.disjoint_left.mpr fun i h1' h2' => by
    simp only [mem_filter, mem_univ, true_and] at h1' h2'
    have hv := congrArg Fin.val (h1'.symm.trans h2'); simp at hv)]
  rw [h1 0, h1 1, h1 2]

private lemma cont_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfn : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hfn]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

private def cnt3 {n : ℕ} (f : Fin n → Fin 3) (a : Fin 3) : ℕ :=
  (univ.filter fun i => f i = a).card

private lemma cnt3_list {n : ℕ} (f : Fin n → Fin 3) (a : Fin 3) :
    ((List.finRange n).map f).count a = cnt3 f a := by
  dsimp only [cnt3]
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (l.map f).count a = (l.toFinset.filter fun i => f i = a).card := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.count_cons, ih hnd.2, List.toFinset_cons, Finset.filter_insert]
      have hx : x ∉ xs.toFinset.filter fun i => f i = a :=
        fun h => hnd.1 (List.mem_toFinset.mp (mem_filter.mp h).1)
      by_cases hfx : f x = a
      · simp [hfx, Finset.card_insert_of_notMem hx]
      · simp [hfx]
  rw [haux (List.finRange n) (List.nodup_finRange n)]
  congr 1; ext i; simp

private lemma cnt3_sum {n : ℕ} (f : Fin n → Fin 3) :
    cnt3 f 0 + cnt3 f 1 + cnt3 f 2 = n := by
  have h : ∀ a : Fin 3, cnt3 f a = ∑ i : Fin n, if f i = a then 1 else 0 := fun a => by
    simp [cnt3, Finset.sum_boole]
  simp_rw [h]
  calc (∑ i, if f i = 0 then 1 else 0) + (∑ i, if f i = 1 then 1 else 0) +
        (∑ i, if f i = 2 then 1 else 0)
      = ∑ i : Fin n, ((if f i = 0 then 1 else 0) + (if f i = 1 then 1 else 0) +
          (if f i = 2 then 1 else 0)) := by rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => by generalize f i = c; fin_cases c <;> simp
    _ = n := by simp

private lemma block_cnt3 (n d0 d1 d2 : ℕ) (hsum : d0 + d1 + d2 = n) :
    let fb : Fin n → Fin 3 := fun i => if i.val < d0 then 0 else if i.val < d0 + d1 then 1 else 2
    cnt3 fb 0 = d0 ∧ cnt3 fb 1 = d1 ∧ cnt3 fb 2 = d2 := by
  intro fb
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [cnt3]; refine (Finset.card_bij (s := univ.filter fun i : Fin n => fb i = 0) (t := (univ : Finset (Fin d0)))
      (fun i hi => ⟨i.val, by
        have h := (mem_filter.mp hi).2
        by_contra hge; dsimp only [fb] at h; rw [ite_eq_right hge] at h
        split_ifs at h with hlt2
        · have hv := congrArg Fin.val h; simp at hv
        · have hv := congrArg Fin.val h; simp at hv⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := d0)) h))
      (fun j _ => ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        dsimp only [fb]; rw [ite_eq_left j.isLt]⟩, rfl⟩)).trans (Fintype.card_fin _)
  · dsimp only [cnt3]; refine (Finset.card_bij (s := univ.filter fun i : Fin n => fb i = 1) (t := (univ : Finset (Fin d1)))
      (fun i hi => ⟨i.val - d0, by
        have h := (mem_filter.mp hi).2; dsimp only [fb] at h
        split_ifs at h with hlt1 hlt2
        · have hv := congrArg Fin.val h; simp at hv
        · omega
        · have hv := congrArg Fin.val h; simp at hv⟩)
      (fun _ _ => mem_univ _)
      (fun i1 h1 i2 h2 he => by
        have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
        have ha1 : d0 ≤ i1.val := by
          by_contra hlt; dsimp only [fb] at h1'; rw [ite_eq_left (by omega)] at h1'
          have hv := congrArg Fin.val h1'; simp at hv
        have ha2 : d0 ≤ i2.val := by
          by_contra hlt; dsimp only [fb] at h2'; rw [ite_eq_left (by omega)] at h2'
          have hv := congrArg Fin.val h2'; simp at hv
        have hv := congrArg (Fin.val (n := d1)) he; dsimp at hv; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨d0 + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        dsimp only [fb]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]⟩, Fin.ext (by simp)⟩)).trans (Fintype.card_fin _)
  · dsimp only [cnt3]; refine (Finset.card_bij (s := univ.filter fun i : Fin n => fb i = 2) (t := (univ : Finset (Fin d2)))
      (fun i hi => ⟨i.val - (d0 + d1), by
        have h := (mem_filter.mp hi).2; dsimp only [fb] at h
        split_ifs at h with hlt1 hlt2
        · have hv := congrArg Fin.val h; simp at hv
        · have hv := congrArg Fin.val h; simp at hv
        · omega⟩)
      (fun _ _ => mem_univ _)
      (fun i1 h1 i2 h2 he => by
        have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
        have ha1 : d0 + d1 ≤ i1.val := by
          by_contra hlt; dsimp only [fb] at h1'
          split_ifs at h1' with hlt1 hlt2
          · have hv := congrArg Fin.val h1'; simp at hv
          · have hv := congrArg Fin.val h1'; simp at hv
          · omega
        have ha2 : d0 + d1 ≤ i2.val := by
          by_contra hlt; dsimp only [fb] at h2'
          split_ifs at h2' with hlt1 hlt2
          · have hv := congrArg Fin.val h2'; simp at hv
          · have hv := congrArg Fin.val h2'; simp at hv
          · omega
        have hv := congrArg (Fin.val (n := d2)) he; dsimp at hv; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨d0 + d1 + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        dsimp only [fb]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩, Fin.ext (by simp)⟩)).trans (Fintype.card_fin _)

private lemma count_words_card (n d0 d1 d2 : ℕ) (hsum : d0 + d1 + d2 = n) :
    ((univ.filter fun f : Fin n → Fin 3 =>
      cnt3 f 0 = d0 ∧ cnt3 f 1 = d1 ∧ cnt3 f 2 = d2).card : ℝ) =
    (n.factorial : ℝ) / ((d0.factorial : ℝ) * (d1.factorial : ℝ) * (d2.factorial : ℝ)) := by
  have hnat : (univ.filter fun f : Fin n → Fin 3 =>
      cnt3 f 0 = d0 ∧ cnt3 f 1 = d1 ∧ cnt3 f 2 = d2).card *
      (d0.factorial * d1.factorial * d2.factorial) = n.factorial := by
    let f0 : Fin n → Fin 3 := fun i =>
      if i.val < d0 then 0 else if i.val < d0 + d1 then 1 else 2
    have hf0 : cnt3 f0 0 = d0 ∧ cnt3 f0 1 = d1 ∧ cnt3 f0 2 = d2 := block_cnt3 n d0 d1 d2 hsum
    let W := univ.filter fun f : Fin n → Fin 3 => cnt3 f 0 = d0 ∧ cnt3 f 1 = d1 ∧ cnt3 f 2 = d2
    have hfiber : ∀ f ∈ W, (univ.filter fun τ : Perm (Fin n) => f0 ∘ τ = f).card =
        d0.factorial * d1.factorial * d2.factorial := by
      intro f hf
      obtain ⟨hc0, hc1, hc2⟩ := (mem_filter.mp hf).2
      let eT : {τ : Perm (Fin n) // f0 ∘ τ = f} ≃
          ({i : Fin n // f i = 0} ≃ {i : Fin n // f0 i = 0}) ×
          ({i : Fin n // f i = 1} ≃ {i : Fin n // f0 i = 1}) ×
          ({i : Fin n // f i = 2} ≃ {i : Fin n // f0 i = 2}) := {
        toFun := fun ⟨τ, hτ⟩ =>
          ({ toFun := fun ⟨i, hi⟩ => ⟨τ i, (congrFun hτ i).trans hi⟩
             invFun := fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using (congrFun hτ (τ.symm j)).symm.trans (by simpa using hj)⟩
             left_inv := fun ⟨i, _⟩ => Subtype.ext (τ.symm_apply_apply i)
             right_inv := fun ⟨j, _⟩ => Subtype.ext (τ.apply_symm_apply j) },
           { toFun := fun ⟨i, hi⟩ => ⟨τ i, (congrFun hτ i).trans hi⟩
             invFun := fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using (congrFun hτ (τ.symm j)).symm.trans (by simpa using hj)⟩
             left_inv := fun ⟨i, _⟩ => Subtype.ext (τ.symm_apply_apply i)
             right_inv := fun ⟨j, _⟩ => Subtype.ext (τ.apply_symm_apply j) },
           { toFun := fun ⟨i, hi⟩ => ⟨τ i, (congrFun hτ i).trans hi⟩
             invFun := fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using (congrFun hτ (τ.symm j)).symm.trans (by simpa using hj)⟩
             left_inv := fun ⟨i, _⟩ => Subtype.ext (τ.symm_apply_apply i)
             right_inv := fun ⟨j, _⟩ => Subtype.ext (τ.apply_symm_apply j) })
        invFun := fun ⟨e0, e1, e2⟩ =>
          ⟨{ toFun := fun i =>
               if h0 : f i = 0 then (e0 ⟨i, h0⟩).1
               else if h1 : f i = 1 then (e1 ⟨i, h1⟩).1
               else (e2 ⟨i, by generalize f i = c at h0 h1 ⊢; fin_cases c <;> simp_all⟩).1
             invFun := fun j =>
               if h0 : f0 j = 0 then (e0.symm ⟨j, h0⟩).1
               else if h1 : f0 j = 1 then (e1.symm ⟨j, h1⟩).1
               else (e2.symm ⟨j, by generalize f0 j = c at h0 h1 ⊢; fin_cases c <;> simp_all⟩).1
             left_inv := fun i => by
               by_cases h0 : f i = 0
               · simp [h0, (e0 ⟨i, h0⟩).2]
               · by_cases h1 : f i = 1
                 · simp [h1, (e1 ⟨i, h1⟩).2]
                 · have h2 : f i = 2 := by generalize f i = c at h0 h1 ⊢; fin_cases c <;> simp_all
                   simp [h2, (e2 ⟨i, h2⟩).2]
             right_inv := fun j => by
               by_cases h0 : f0 j = 0
               · simp [h0, (e0.symm ⟨j, h0⟩).2]
               · by_cases h1 : f0 j = 1
                 · simp [h1, (e1.symm ⟨j, h1⟩).2]
                 · have h2 : f0 j = 2 := by generalize f0 j = c at h0 h1 ⊢; fin_cases c <;> simp_all
                   simp [h2, (e2.symm ⟨j, h2⟩).2] },
           funext fun i => by
             by_cases h0 : f i = 0
             · simp [h0, (e0 ⟨i, h0⟩).2]
             · by_cases h1 : f i = 1
               · simp [h1, (e1 ⟨i, h1⟩).2]
               · have h2 : f i = 2 := by generalize f i = c at h0 h1 ⊢; fin_cases c <;> simp_all
                 simp [h2, (e2 ⟨i, h2⟩).2]⟩
        left_inv := fun ⟨τ, hτ⟩ => Subtype.ext (Perm.ext fun i => by
          by_cases h0 : f i = 0
          · simp
          · by_cases h1 : f i = 1
            · simp [h1]
            · simp [h1])
        right_inv := fun ⟨e0, e1, e2⟩ => Prod.ext
          (Equiv.ext fun ⟨i, h⟩ => Subtype.ext (by simp [h]))
          (Prod.ext (Equiv.ext fun ⟨i, h⟩ => Subtype.ext (by simp [h]))
            (Equiv.ext fun ⟨i, h⟩ => Subtype.ext (by simp [h])))
      }
      rw [← Fintype.card_subtype, Fintype.card_congr eT, Fintype.card_prod, Fintype.card_prod]
      have hcard_eq : ∀ a : Fin 3, (cnt3 f a = cnt3 f0 a) →
          Fintype.card ({i : Fin n // f i = a} ≃ {i : Fin n // f0 i = a}) = (cnt3 f0 a).factorial := by
        intro a ha
        have e0 : {i : Fin n // f i = a} ≃ {i : Fin n // f0 i = a} :=
          Fintype.equivOfCardEq (by
            simp only [Fintype.card_subtype]
            refine (show (univ.filter fun x : Fin n => f x = a).card = cnt3 f a from
              congrArg Finset.card (by ext x; simp)).trans (ha.trans
              (congrArg Finset.card (by ext x; simp))))
        rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl _)), Fintype.card_perm,
          Fintype.card_subtype]
        exact congrArg Nat.factorial (congrArg Finset.card (by ext x; simp))
      rw [hcard_eq 0 (by omega), hcard_eq 1 (by omega), hcard_eq 2 (by omega),
        hf0.1, hf0.2.1, hf0.2.2, mul_assoc]
    have hpart : (univ : Finset (Perm (Fin n))).card =
        ∑ f ∈ W, (univ.filter fun τ : Perm (Fin n) => f0 ∘ τ = f).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext τ; simp only [mem_univ, true_iff, mem_biUnion, mem_filter, true_and, W]
        have hcnt_comp : ∀ a : Fin 3, cnt3 (f0 ∘ τ) a = cnt3 f0 a := fun a =>
          Finset.card_bij (fun i _ => τ i)
            (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => τ.injective h)
            (fun j hj => ⟨τ.symm j, mem_filter.mpr ⟨mem_univ _, by
              simpa using (mem_filter.mp hj).2⟩, τ.apply_symm_apply j⟩)
        exact ⟨f0 ∘ τ, ⟨by rw [hcnt_comp]; exact hf0.1, by rw [hcnt_comp]; exact hf0.2.1,
          by rw [hcnt_comp]; exact hf0.2.2⟩, rfl⟩
      · intro f1 _ f2 _ hne; exact Finset.disjoint_left.mpr fun τ h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hden : ((d0.factorial : ℝ) * (d1.factorial : ℝ) * (d2.factorial : ℝ)) ≠ 0 := by positivity
  have hcast : ((univ.filter fun f : Fin n → Fin 3 =>
      cnt3 f 0 = d0 ∧ cnt3 f 1 = d1 ∧ cnt3 f 2 = d2).card : ℝ) *
      ((d0.factorial : ℝ) * (d1.factorial : ℝ) * (d2.factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast hnat
  field_simp; linarith

private lemma sphAvgR_prod_abs_le_one {n : ℕ} (f : Fin n → Fin 3) :
    |sphAvgR (fun z θ => ∏ i : Fin n, nVec z θ (f i))| ≤ 1 := by
  unfold sphAvgR
  have hpt : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |∏ i : Fin n, nVec z θ (f i)| ≤ 1 := fun z hz θ _ => by
    rw [Finset.abs_prod]
    have hcoord : ∀ i : Fin n, |nVec z θ (f i)| ≤ 1 := fun i => by
      generalize f i = c; fin_cases c
      · change |Real.sqrt (1 - z ^ 2) * Real.cos θ| ≤ 1
        rw [abs_mul]
        calc |Real.sqrt (1 - z ^ 2)| * |Real.cos θ|
            ≤ 1 * 1 := mul_le_mul (by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
              exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z]))
              (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
      · change |Real.sqrt (1 - z ^ 2) * Real.sin θ| ≤ 1
        rw [abs_mul]
        calc |Real.sqrt (1 - z ^ 2)| * |Real.sin θ|
            ≤ 1 * 1 := mul_le_mul (by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
              exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z]))
              (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
      · change |z| ≤ 1
        exact abs_le.mpr hz
    have hpl : ∀ s : Finset (Fin n), ∏ i ∈ s, |nVec z θ (f i)| ≤ 1 := fun s =>
      Finset.induction_on s (by simp) fun a s ha ih => by
        rw [Finset.prod_insert ha]
        calc |nVec z θ (f a)| * ∏ i ∈ s, |nVec z θ (f i)|
            ≤ 1 * 1 := mul_le_mul (hcoord a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
          _ = 1 := by ring
    exact hpl univ
  have hθ : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |∫ θ in (0 : ℝ)..(2 * Real.pi), ∏ i : Fin n, nVec z θ (f i)| ≤ 2 * Real.pi := by
    intro z hz
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), ∏ i : Fin n, nVec z θ (f i)|
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |∏ i : Fin n, nVec z θ (f i)| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by positivity)
            ((cont_prod _ _ fun i _ => by
              generalize f i = c; fin_cases c <;> simp only [nVec]
              · exact continuous_const.mul Real.continuous_cos
              · exact continuous_const.mul Real.continuous_sin
              · exact continuous_const).abs.intervalIntegrable _ _)
            intervalIntegrable_const (fun θ hθ => hpt z hz θ hθ)
      _ = 2 * Real.pi := by simp
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (4 * Real.pi)⁻¹ * |∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∏ i, nVec z θ (f i)|
      ≤ (4 * Real.pi)⁻¹ * ∫ z in (-1 : ℝ)..1, |∫ θ in (0 : ℝ)..(2 * Real.pi), ∏ i, nVec z θ (f i)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) (by positivity)
    _ ≤ (4 * Real.pi)⁻¹ * ∫ _z in (-1 : ℝ)..1, (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
          (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (cont_prod _ _ fun i _ => by
            generalize f i = c; fin_cases c <;> simp only [nVec]
            · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
                (Real.continuous_cos.comp continuous_snd)
            · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
                (Real.continuous_sin.comp continuous_snd)
            · exact continuous_fst) 0 (2 * Real.pi)).abs).intervalIntegrable _ _)
          intervalIntegrable_const hθ) (by positivity)
    _ = 1 := by
        simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp; ring

/-- For `t : ℕ` and almost-commuting norm-1 matrices `A`,
    `sphAvg ((n · A)^{2t})` approximates `(1/(2t+1)) (A_0^2 + A_1^2 + A_2^2)^t`. -/
lemma sphAvg_dot_pow_approx {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin 3 → Matrix m m ℂ) (hA : ∀ a, opLe (A a) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hcomm : ∀ a b, opLe (A a * A b - A b * A a) δ) (t : ℕ) :
    let lhs := Matrix.of fun i j => sphAvgC fun z θ =>
      (((∑ a : Fin 3, (nVec z θ a : ℂ) • A a) ^ (2 * t)) i j)
    let rhs := (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • ((∑ a : Fin 3, A a * A a) ^ t)
    opLe (lhs - rhs) ((2 : ℝ) * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * δ) := by
  intro lhs rhs
  have hlhs_eq : lhs = ∑ f : Fin (2 * t) → Fin 3,
      ((sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) : ℝ) : ℂ) •
      (((List.finRange (2 * t)).map f).map A).prod := by
    have hpow : ∀ z θ : ℝ, (∑ a : Fin 3, (nVec z θ a : ℂ) • A a) ^ (2 * t) =
        ∑ f : Fin (2 * t) → Fin 3,
          ((∏ i : Fin (2 * t), nVec z θ (f i) : ℝ) : ℂ) •
          (((List.finRange (2 * t)).map f).map A).prod := by
      intro z θ
      have hgen : ∀ n : ℕ, (∑ a : Fin 3, (nVec z θ a : ℂ) • A a) ^ n =
          ∑ f : Fin n → Fin 3,
            ((∏ i : Fin n, nVec z θ (f i) : ℝ) : ℂ) •
            (((List.finRange n).map f).map A).prod := by
        intro n; induction n with
        | zero => simp [List.finRange_zero]
        | succ n ih =>
          rw [pow_succ', ih, Finset.sum_mul]
          have hbij : (∑ a : Fin 3, ∑ f : Fin n → Fin 3,
              ((nVec z θ a : ℂ) • A a) * (((∏ i, nVec z θ (f i) : ℝ) : ℂ) • (((List.finRange n).map f).map A).prod)) =
              ∑ g : Fin (n + 1) → Fin 3, ((∏ i, nVec z θ (g i) : ℝ) : ℂ) •
                (((List.finRange (n + 1)).map g).map A).prod := by
            rw [← Fintype.sum_prod_type']
            let e : (Fin 3 × (Fin n → Fin 3)) ≃ (Fin (n + 1) → Fin 3) :=
              Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun ⟨a, f⟩ _ => ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_succ]
            simp [e, List.finRange_succ, List.map_cons, List.prod_cons, Complex.ofReal_mul]
          rw [← hbij]
          exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      exact hgen (2 * t)
    ext i j
    simp only [lhs, Matrix.of_apply, hpow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    unfold sphAvgC
    have hcont : ∀ f : Fin (2 * t) → Fin 3,
        Continuous (fun p : ℝ × ℝ => ((∏ i, nVec p.1 p.2 (f i) : ℝ) : ℂ)) := fun f =>
      Complex.continuous_ofReal.comp (cont_prod _ _ fun i _ => by
        generalize f i = c; fin_cases c <;> simp only [nVec]
        · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
            (Real.continuous_cos.comp continuous_snd)
        · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
            (Real.continuous_sin.comp continuous_snd)
        · exact continuous_fst)
    have hθ_sum : ∀ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ f : Fin (2 * t) → Fin 3, ((∏ i, nVec z θ (f i) : ℝ) : ℂ) *
          ((((List.finRange (2 * t)).map f).map A).prod i j) =
        ∑ f : Fin (2 * t) → Fin 3, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((∏ i, nVec z θ (f i) : ℝ) : ℂ)) *
          ((((List.finRange (2 * t)).map f).map A).prod i j) := fun z => by
      trans ∑ f : Fin (2 * t) → Fin 3, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((∏ i, nVec z θ (f i) : ℝ) : ℂ) * ((((List.finRange (2 * t)).map f).map A).prod i j)
      · exact ii_finset_sum fun f _ =>
          (((hcont f).comp (continuous_const.prodMk continuous_id)).mul_const _).intervalIntegrable _ _
      · exact Finset.sum_congr rfl fun f _ => intervalIntegral.integral_mul_const _ _
    simp_rw [hθ_sum]
    trans (4 * Real.pi : ℂ)⁻¹ * ∑ f : Fin (2 * t) → Fin 3,
        ∫ z in (-1 : ℝ)..1, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((∏ i, nVec z θ (f i) : ℝ) : ℂ)) *
          ((((List.finRange (2 * t)).map f).map A).prod i j)
    · congr 1
      exact ii_finset_sum fun f _ =>
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont f) 0 (2 * Real.pi)).mul_const _).intervalIntegrable _ _
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← sphAvgC_ofReal]; rfl
  have hrhs_eq : rhs = ∑ g : Fin t → Fin 3,
      (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
      (((List.finRange t).flatMap (fun i => [g i, g i])).map A).prod := by
    have hpow : (∑ a : Fin 3, A a * A a) ^ t =
        ∑ g : Fin t → Fin 3, (((List.finRange t).flatMap (fun i => [g i, g i])).map A).prod := by
      have hgen : ∀ n : ℕ, (∑ a : Fin 3, A a * A a) ^ n =
          ∑ g : Fin n → Fin 3, (((List.finRange n).flatMap (fun i => [g i, g i])).map A).prod := by
        intro n; induction n with
        | zero => simp [List.finRange_zero]
        | succ n ih =>
          rw [pow_succ', ih, Finset.sum_mul]
          let e : (Fin 3 × (Fin n → Fin 3)) ≃ (Fin (n + 1) → Fin 3) :=
            Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)
          rw [← e.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [e, Fin.consEquiv_apply, List.finRange_succ, List.flatMap_cons,
            List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, Fin.cons_zero, mul_one, mul_assoc, List.flatMap_map, Fin.cons_succ]
      exact hgen t
    rw [show rhs = (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • (∑ a : Fin 3, A a * A a) ^ t from rfl,
      hpow, Finset.smul_sum]
  let sorted : (Fin 3 → ℕ) → Matrix m m ℂ := fun c => A 0 ^ c 0 * A 1 ^ c 1 * A 2 ^ c 2
  have hmid_eq : ∑ f : Fin (2 * t) → Fin 3,
      ((sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) : ℝ) : ℂ) • sorted (cnt3 f) =
      ∑ g : Fin t → Fin 3, (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
        sorted (fun a => 2 * cnt3 g a) := by
    have hL_grp : ∑ f : Fin (2 * t) → Fin 3,
        ((sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) : ℝ) : ℂ) • sorted (cnt3 f) =
        ∑ c ∈ univ.image (fun f : Fin (2 * t) → Fin 3 => cnt3 f),
          ∑ f ∈ univ.filter (fun f : Fin (2 * t) → Fin 3 => cnt3 f = c),
            ((sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) : ℝ) : ℂ) • sorted c := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (fun f : Fin (2 * t) → Fin 3 => cnt3 f))
        (g := cnt3) (fun f _ => mem_image_of_mem cnt3 (mem_univ f))]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f hf => ?_
      rw [(mem_filter.mp hf).2]
    have hR_grp : ∑ g : Fin t → Fin 3, (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
        sorted (fun a => 2 * cnt3 g a) =
        ∑ e ∈ univ.image (fun g : Fin t → Fin 3 => cnt3 g),
          (((t.factorial : ℝ) / ((e 0).factorial * (e 1).factorial * (e 2).factorial : ℝ) *
            (1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • sorted (fun a => 2 * e a) := by
      have hbi : ∑ g : Fin t → Fin 3, (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
          sorted (fun a => 2 * cnt3 g a) =
          ∑ e ∈ univ.image (fun g : Fin t → Fin 3 => cnt3 g),
            ∑ g ∈ univ.filter (fun g : Fin t → Fin 3 => cnt3 g = e),
              (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • sorted (fun a => 2 * e a) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (fun g : Fin t → Fin 3 => cnt3 g))
          (g := cnt3) (fun g _ => mem_image_of_mem cnt3 (mem_univ g))]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g hg => ?_
        rw [(mem_filter.mp hg).2]
      rw [hbi]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨g0, _, rfl⟩ := mem_image.mp he
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      have hfeq : (univ.filter fun g : Fin t → Fin 3 => cnt3 g = cnt3 g0) =
          univ.filter fun g : Fin t → Fin 3 =>
            cnt3 g 0 = cnt3 g0 0 ∧ cnt3 g 1 = cnt3 g0 1 ∧ cnt3 g 2 = cnt3 g0 2 := by
        ext g; simp [funext_iff, Fin.forall_fin_succ]
      rw [hfeq, ← Complex.ofReal_natCast,
        count_words_card t (cnt3 g0 0) (cnt3 g0 1) (cnt3 g0 2) (cnt3_sum g0)]
      push_cast; rfl
    rw [hL_grp, hR_grp]
    have hL_eval : ∀ c ∈ univ.image (fun f : Fin (2 * t) → Fin 3 => cnt3 f),
        (∑ f ∈ univ.filter (fun f : Fin (2 * t) → Fin 3 => cnt3 f = c),
          ((sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) : ℝ) : ℂ) • sorted c) =
        if Even (c 0) ∧ Even (c 1) ∧ Even (c 2) then
          (((t.factorial : ℝ) / (((c 0 / 2).factorial : ℝ) * ((c 1 / 2).factorial : ℝ) *
            ((c 2 / 2).factorial : ℝ)) * (1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • sorted c
        else 0 := by
      intro c hc
      obtain ⟨f0, _, rfl⟩ := mem_image.mp hc
      have hprod_eq : ∀ f ∈ univ.filter (fun f : Fin (2 * t) → Fin 3 => cnt3 f = cnt3 f0),
          sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) =
          sphAvgR (fun z θ => nVec z θ 0 ^ cnt3 f0 0 * nVec z θ 1 ^ cnt3 f0 1 * nVec z θ 2 ^ cnt3 f0 2) := by
        intro f hf; have he := (mem_filter.mp hf).2
        refine congrArg sphAvgR (funext fun z => funext fun θ => ?_)
        rw [prod_nVec_eq_monomial f z θ]
        change nVec z θ 0 ^ cnt3 f 0 * nVec z θ 1 ^ cnt3 f 1 * nVec z θ 2 ^ cnt3 f 2 = _
        rw [he]
      rw [Finset.sum_congr rfl fun f hf => by rw [hprod_eq f hf],
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, sphAvgR_monomial]
      have hts : (cnt3 f0 0 + cnt3 f0 1 + cnt3 f0 2) / 2 = t := by
        rw [cnt3_sum f0]; omega
      rw [hts]
      by_cases hev : Even (cnt3 f0 0) ∧ Even (cnt3 f0 1) ∧ Even (cnt3 f0 2)
      · rw [ite_eq_left hev, ite_eq_left hev]
        congr 1
        have hfeq : (univ.filter fun f : Fin (2 * t) → Fin 3 => cnt3 f = cnt3 f0) =
            univ.filter fun f : Fin (2 * t) → Fin 3 =>
              cnt3 f 0 = cnt3 f0 0 ∧ cnt3 f 1 = cnt3 f0 1 ∧ cnt3 f 2 = cnt3 f0 2 := by
          ext f; simp [funext_iff, Fin.forall_fin_succ]
        rw [hfeq, ← Complex.ofReal_natCast,
          count_words_card (2 * t) (cnt3 f0 0) (cnt3 f0 1) (cnt3 f0 2) (cnt3_sum f0),
          ← Complex.ofReal_mul]
        refine congrArg Complex.ofReal ?_
        have h0 : ((2 * t).factorial : ℝ) ≠ 0 := by positivity
        have h1 : ((cnt3 f0 0).factorial : ℝ) ≠ 0 := by positivity
        have h2 : ((cnt3 f0 1).factorial : ℝ) ≠ 0 := by positivity
        have h3 : ((cnt3 f0 2).factorial : ℝ) ≠ 0 := by positivity
        have h4 : ((2 * t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h5 : ((cnt3 f0 0 / 2).factorial : ℝ) ≠ 0 := by positivity
        have h6 : ((cnt3 f0 1 / 2).factorial : ℝ) ≠ 0 := by positivity
        have h7 : ((cnt3 f0 2 / 2).factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · simp [hev]
    rw [Finset.sum_congr rfl hL_eval, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun e _ => fun a => 2 * e a)
      (fun e he => by
        obtain ⟨g, _, rfl⟩ := mem_image.mp he
        have hs : 2 * cnt3 g 0 + 2 * cnt3 g 1 + 2 * cnt3 g 2 = 2 * t := by
          have := cnt3_sum g; omega
        refine mem_filter.mpr ⟨mem_image.mpr ?_, ⟨cnt3 g 0, by ring⟩, ⟨cnt3 g 1, by ring⟩, ⟨cnt3 g 2, by ring⟩⟩
        let f : Fin (2 * t) → Fin 3 := fun i =>
          if i.val < 2 * cnt3 g 0 then 0
          else if i.val < 2 * cnt3 g 0 + 2 * cnt3 g 1 then 1 else 2
        have hfb := block_cnt3 (2 * t) (2 * cnt3 g 0) (2 * cnt3 g 1) (2 * cnt3 g 2) hs
        exact ⟨f, mem_univ f, funext fun a => by
          have hma : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
          rcases hma with rfl | rfl | rfl
          · exact hfb.1
          · exact hfb.2.1
          · exact hfb.2.2⟩)
      (fun e1 _ e2 _ heq => funext fun a => by have := congrFun heq a; omega)
      (fun c hc => by
        obtain ⟨hc1, h0, h1, h2⟩ := mem_filter.mp hc
        obtain ⟨f, _, rfl⟩ := mem_image.mp hc1
        let e : Fin 3 → ℕ := fun a => cnt3 f a / 2
        have he_sum : e 0 + e 1 + e 2 = t := by
          obtain ⟨a0, ha0⟩ := h0; obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2
          have := cnt3_sum f; dsimp only [e]; omega
        let g : Fin t → Fin 3 := fun i =>
          if i.val < e 0 then 0 else if i.val < e 0 + e 1 then 1 else 2
        have hgb := block_cnt3 t (e 0) (e 1) (e 2) he_sum
        exact ⟨e, mem_image.mpr ⟨g, mem_univ g, funext fun a => by
          have hma : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
          rcases hma with rfl | rfl | rfl
          · exact hgb.1
          · exact hgb.2.1
          · exact hgb.2.2⟩, funext fun a => by
          have hma : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
          rcases hma with rfl | rfl | rfl
          · obtain ⟨a0, ha0⟩ := h0; dsimp only [e]; omega
          · obtain ⟨a1, ha1⟩ := h1; dsimp only [e]; omega
          · obtain ⟨a2, ha2⟩ := h2; dsimp only [e]; omega⟩)
      (fun e _ => by simp [show ∀ x, 2 * x / 2 = x from fun x => by omega])
  have herrL : opLe (lhs - ∑ f : Fin (2 * t) → Fin 3,
      ((sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) : ℝ) : ℂ) • sorted (cnt3 f))
      ((3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * δ) := by
    rw [hlhs_eq, ← Finset.sum_sub_distrib]
    refine opLe_mono (opLe_sum univ _ (fun _ => ((2 * t : ℕ) : ℝ) ^ 2 * δ) fun f _ => ?_) ?_
    · rw [← smul_sub]
      have hbd := list_prod_count_opLe A hA hδ hcomm ((List.finRange (2 * t)).map f)
      simp_rw [cnt3_list, List.length_map, List.length_finRange] at hbd
      have hsc := sphAvgR_prod_abs_le_one f
      have hs := opLe_smul ((sphAvgR (fun z θ => ∏ i, nVec z θ (f i)) : ℝ) : ℂ) hbd
      refine opLe_mono hs ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [show 0 ≤ ((2 * t : ℕ) : ℝ) ^ 2 * δ by positivity]
    · simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      ring_nf; rfl
  have herrR : opLe ((∑ g : Fin t → Fin 3, (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
      sorted (fun a => 2 * cnt3 g a)) - rhs)
      ((3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * δ) := by
    rw [hrhs_eq, ← Finset.sum_sub_distrib]
    refine opLe_mono (opLe_sum univ _ (fun _ => ((2 * t : ℕ) : ℝ) ^ 2 * δ) fun g _ => ?_) ?_
    · rw [← smul_sub]
      set wl := (List.finRange t).flatMap (fun i => [g i, g i])
      have hlen : wl.length = 2 * t := by
        simp [wl, List.length_flatMap, List.sum_replicate, mul_comm]
      have hcnt_wl : ∀ a : Fin 3, wl.count a = 2 * cnt3 g a := fun a => by
        dsimp only [wl]
        rw [List.count_flatMap]
        have : ∀ i : Fin t, ([g i, g i] : List (Fin 3)).count a = if g i = a then 2 else 0 :=
          fun i => by simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
        have hmap : ((List.finRange t).map (fun i => ([g i, g i] : List (Fin 3)).count a)) =
            (List.finRange t).map (fun i => if g i = a then 2 else 0) :=
          List.map_congr_left fun i _ => this i
        change ((List.finRange t).map (fun i => ([g i, g i] : List (Fin 3)).count a)).sum = _
        rw [hmap]
        have hsum_l : ∀ l : List (Fin t), l.Nodup →
            (l.map fun i => if g i = a then 2 else 0).sum =
            ∑ i ∈ l.toFinset, if g i = a then 2 else 0 := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            intro hnd; rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.sum_cons, ih hnd.2, List.toFinset_cons,
              Finset.sum_insert (fun h => hnd.1 (List.mem_toFinset.mp h))]
        rw [hsum_l (List.finRange t) (List.nodup_finRange t)]
        have hfs : (List.finRange t).toFinset = univ := by ext i; simp
        rw [hfs]
        calc ∑ i : Fin t, (if g i = a then 2 else 0)
            = ∑ i : Fin t, 2 * (if g i = a then 1 else 0) :=
              Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
          _ = 2 * ∑ i : Fin t, (if g i = a then 1 else 0) := (Finset.mul_sum _ _ _).symm
          _ = 2 * cnt3 g a := by simp [cnt3]
      have hbd := list_prod_count_opLe A hA hδ hcomm wl
      simp_rw [hcnt_wl, hlen] at hbd
      have hbd_neg : opLe (sorted (fun a => 2 * cnt3 g a) - (wl.map A).prod)
          (((2 * t : ℕ) : ℝ) ^ 2 * δ) := by
        have := opLe_smul (-1 : ℂ) hbd
        simpa [neg_sub] using this
      have hs := opLe_smul (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) hbd_neg
      refine opLe_mono hs ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle1 : (1 : ℝ) / ((2 * t + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos (2 * t)
      nlinarith [show 0 ≤ ((2 * t : ℕ) : ℝ) ^ 2 * δ by positivity]
    · simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have h3 : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (2 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [show 0 ≤ ((2 * t : ℕ) : ℝ) ^ 2 * δ by positivity]
  have hadd := opLe_add herrL herrR
  rw [hmid_eq, sub_add_sub_cancel] at hadd
  exact opLe_mono hadd (by linarith)

end SymOpApprox

end FerroODCM
end
