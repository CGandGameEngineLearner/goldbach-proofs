import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M06
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M08
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M09
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M10
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M15
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M16

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M17.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Nebentypus.ParityHeckeModule
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
theorem exists_heckeModule_parity_raw
    (N : ℕ) [NeZero N] (hN : 5 ≤ N)
    (w : ℕ) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ (V : Type) (_ : AddCommGroup V)
      (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (Tp D : V →ₗ[ℂ] V),
      Commute Tp D ∧
      (∀ (χ : DirichletCharacter ℂ N),
        χ (-1) = centralScalar w →
        ∀ (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
          (c : ℂ),
          f.toCuspForm ≠ 0 →
          IsHeckeEigenformAtχ f p c →
          ∃ v : V, v ≠ 0 ∧
            Tp v = ((χ p)⁻¹ * c) • v ∧
            D v = (χ p)⁻¹ • v) ∧
      ∀ n : ℕ, 1 ≤ n →
        LinearMap.trace ℂ V
            (heckeSeq Tp D p ((w : ℤ) + 2) n) =
          -∑ t ∈ Finset.Icc
              (-(2 * p ^ n : ℤ)) (2 * p ^ n),
            (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
              ellNParity N w p n t +
            bdryComboParity N w p n := by
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (WNParity N w) :=
    Submodule.finiteDimensional_of_le (WNParity_le_VNParity N w)
  refine
    ⟨VModParity N w, inferInstance, inferInstance,
      inferInstance,
      opVParity N w (pzT p),
      opVParity N w (Dalg p w),
      commute_opVParity N w p hpN, ?_, ?_⟩
  · intro χ hχ f c hf he
    exact exists_eigen_opVParity
      N hN w hχ p hpN f c hf he
  · intro n hn
    exact trace_heckeSeq_parity
      N (by omega) w p hpN n hn
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityBoundaryBound
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Finset
open RamanujanPeterssonGeneral
lemma norm_centralScalar (w : ℕ) :
    ‖centralScalar w‖ = 1 := by
  simp [centralScalar]
theorem norm_fixNParity_le_fixN
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (M : Mat2) :
    ‖fixNParity N w M‖ ≤ (fixN N M : ℝ) := by
  have htwo := two_fixN_bdtr N hN M
  have hcast :
      2 * (fixN N M : ℝ) =
        (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
    exact_mod_cast htwo
  rw [fixNParity, norm_div]
  have hnum :
      ‖(fixNPos N M : ℂ) +
          centralScalar w * (fixNNeg N M : ℂ)‖ ≤
        (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
    calc
      ‖(fixNPos N M : ℂ) +
          centralScalar w * (fixNNeg N M : ℂ)‖
          ≤ ‖(fixNPos N M : ℂ)‖ +
              ‖centralScalar w * (fixNNeg N M : ℂ)‖ :=
        norm_add_le _ _
      _ = (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
        rw [norm_mul, norm_centralScalar]
        simp
  have htwoNorm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwoNorm]
  nlinarith
theorem norm_fixNParity_le
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (M : Mat2) :
    ‖fixNParity N w M‖ ≤ (N : ℝ) ^ 2 := by
  refine (norm_fixNParity_le_fixN N hN w M).trans ?_
  have hfix : fixN N M ≤ N ^ 2 := by
    unfold fixN
    calc
      _ ≤ _ := Nat.div_le_self _ _
      _ ≤ Fintype.card (PVec N) := Finset.card_le_univ _
      _ = N ^ 2 := by simp [PVec, ZMod.card]
  exact_mod_cast hfix
def muNParity
    (N : ℕ) [NeZero N] (w : ℕ) (A D : ℤ) : ℂ :=
  (∑ b ∈ Finset.range N,
      fixNParity N w !![A, (b : ℤ); 0, D]) / N
theorem norm_muNParity_le
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (A D : ℤ) :
    ‖muNParity N w A D‖ ≤ (N : ℝ) ^ 2 := by
  unfold muNParity
  rw [norm_div]
  have hsum :=
    norm_sum_le (Finset.range N)
      (fun b => fixNParity N w !![A, (b : ℤ); 0, D])
  have hsum' :
      ∑ b ∈ Finset.range N,
          ‖fixNParity N w !![A, (b : ℤ); 0, D]‖ ≤
        (N : ℝ) * (N : ℝ) ^ 2 := by
    calc
      ∑ b ∈ Finset.range N,
          ‖fixNParity N w !![A, (b : ℤ); 0, D]‖
          ≤ ∑ _b ∈ Finset.range N, (N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun b _ =>
          norm_fixNParity_le N hN w
            !![A, (b : ℤ); 0, D]
      _ = (N : ℝ) * (N : ℝ) ^ 2 := by
        simp
  have hNnorm : ‖(N : ℂ)‖ = (N : ℝ) := by
    simp
  rw [hNnorm]
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  calc
    ‖∑ b ∈ Finset.range N,
        fixNParity N w !![A, (b : ℤ); 0, D]‖ / (N : ℝ)
        ≤ ((N : ℝ) * (N : ℝ) ^ 2) / N := by
      gcongr
      exact hsum.trans hsum'
    _ = (N : ℝ) ^ 2 := by
      field_simp [ne_of_gt hNpos]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityBoundaryExact
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Finset
open RamanujanPeterssonGeneral
theorem fixNDir_congr (N : ℕ) [NeZero N] (negative : Bool)
    {M M' : Mat2} (h : matN N M = matN N M') :
    fixNDir N negative M = fixNDir N negative M' := by
  unfold fixNDir rowAct
  rw [h]
theorem fixNParity_congr (N : ℕ) [NeZero N] (w : ℕ)
    {M M' : Mat2} (h : matN N M = matN N M') :
    fixNParity N w M = fixNParity N w M' := by
  unfold fixNParity fixNPos fixNNeg
  rw [fixNDir_congr N false h, fixNDir_congr N true h]
theorem fixNDir_conj_mod (N : ℕ) [NeZero N] (negative : Bool)
    (M M' : Mat2) (G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1)
    (h : matN N M' = H * matN N M * G) :
    fixNDir N negative M' = fixNDir N negative M := by
  classical
  unfold fixNDir
  refine Finset.card_nbij' (fun v => Matrix.vecMul v H)
    (fun v => Matrix.vecMul v G) ?_ ?_ (fun v _ => ?_) (fun v _ => ?_)
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by
      rw [addOrderOf_vecMul_bdmu G H hGH hHG]
      exact hv.1, ?_⟩
    have hv' := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h v
      (if negative then -1 else 1)).1 (by
        simpa only [ite_smul, one_smul, neg_one_smul] using hv.2)
    simpa only [ite_smul, one_smul, neg_one_smul] using hv'
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by
      rw [addOrderOf_vecMul_bdmu H G hHG hGH]
      exact hv.1, ?_⟩
    have hvH : Matrix.vecMul (Matrix.vecMul v G) H = v := by
      simp [Matrix.vecMul_vecMul, hGH]
    have hv' := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h
      (Matrix.vecMul v G) (if negative then -1 else 1)).2 (by
        rw [hvH]
        simpa only [ite_smul, one_smul, neg_one_smul] using hv.2)
    simpa only [ite_smul, one_smul, neg_one_smul] using hv'
  · simp [Matrix.vecMul_vecMul, hHG]
  · simp [Matrix.vecMul_vecMul, hGH]
theorem fixNParity_shift (N : ℕ) [NeZero N] (w : ℕ)
    (A B D j : ℤ) :
    fixNParity N w !![A, B + j * (A - D); 0, D] =
      fixNParity N w !![A, B; 0, D] := by
  unfold fixNParity fixNPos fixNNeg
  have key : ∀ negative : Bool,
      fixNDir N negative !![A, B + j * (A - D); 0, D] =
        fixNDir N negative !![A, B; 0, D] := by
    intro negative
    refine fixNDir_conj_mod N negative _ _
      !![1, (j : ZMod N); 0, 1] !![1, -(j : ZMod N); 0, 1] ?_ ?_ ?_
    · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
    · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
    · rw [matN_upper_bdmu, matN_upper_bdmu]
      simp [Matrix.mul_fin_two]
      ring
  rw [key false, key true]
private theorem periodic_mul_add_complex (f : ℕ → ℂ) (L : ℕ)
    (hL : ∀ n, f (n + L) = f n) (m x : ℕ) :
    f (m * L + x) = f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : (m + 1) * L + x = (m * L + x) + L := by ring
    rw [this, hL, ih]
private theorem sum_range_mul_periodic_complex (f : ℕ → ℂ) (L : ℕ)
    (hL : ∀ n, f (n + L) = f n) (k : ℕ) :
    ∑ b ∈ Finset.range (k * L), f b =
      k * ∑ b ∈ Finset.range L, f b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [periodic_mul_add_complex f L hL]
    push_cast
    ring
private theorem sum_range_periodic_complex (f : ℕ → ℂ) (L N : ℕ)
    (hL : ∀ n, f (n + L) = f n)
    (hN : ∀ n, f (n + N) = f n) :
    (∑ b ∈ Finset.range L, f b) * N =
      L * ∑ b ∈ Finset.range N, f b := by
  have h1 := sum_range_mul_periodic_complex f L hL N
  have h2 := sum_range_mul_periodic_complex f N hN L
  rw [mul_comm N L] at h1
  rw [h1] at h2
  linear_combination h2
private theorem sum_range_zmod_complex (N : ℕ) [NeZero N]
    (H : ZMod N → ℂ) :
    ∑ b ∈ Finset.range N, H (b : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_nbij' (fun b => (b : ZMod N)) (fun x => x.val)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro b hb; simp at hb; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  · intro x _; simp
  · intro _ _; rfl
private theorem sum_scaled_complex (N : ℕ) [NeZero N] (s : ℕ)
    (hs : IsUnit ((s : ℕ) : ZMod N)) (F : ℤ → ℂ)
    (hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) → F b = F b') :
    ∑ b ∈ Finset.range N, F ((s : ℤ) * b) =
      ∑ b ∈ Finset.range N, F b := by
  let G : ZMod N → ℂ := fun x => F (x.val : ℤ)
  have hG : ∀ b : ℤ, F b = G (b : ZMod N) := by
    intro b
    apply hF
    simp
  obtain ⟨u, hu⟩ := hs
  have e1 : ∀ b : ℕ,
      F ((s : ℤ) * b) = G ((u : ZMod N) * (b : ZMod N)) := by
    intro b
    rw [hG]
    simp [← hu]
  have e2 : ∀ b : ℕ, F (b : ℤ) = G (b : ZMod N) := fun b => by
    rw [hG]
    simp
  simp only [e1, e2]
  rw [sum_range_zmod_complex N (fun x => G (u * x)),
    sum_range_zmod_complex N G]
  exact Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x => rfl)
theorem sum_fixNParity_range (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w s a d : ℕ) (hs : IsUnit ((s : ℕ) : ZMod N)) (hda : d ≤ a) :
    ∑ b ∈ Finset.range (a - d),
        fixNParity N w ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) =
      ((a : ℂ) - d) *
        muNParity N w ((s : ℤ) * a) ((s : ℤ) * d) := by
  set A : ℤ := (s : ℤ) * a
  set D : ℤ := (s : ℤ) * d
  let F : ℤ → ℂ := fun B => fixNParity N w !![A, B; 0, D]
  have hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) →
      F b = F b' := by
    intro b b' h
    simp only [F]
    apply fixNParity_congr N w
    rw [matN_upper_bdmu, matN_upper_bdmu, h]
  have e : ∀ b : ℕ,
      fixNParity N w
          ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) =
        F ((s : ℤ) * b) := by
    intro b
    simp only [F]
    apply fixNParity_congr N w
    simp only [A, D]
    ext i k
    fin_cases i <;> fin_cases k <;> simp
  simp only [e]
  have hperN : ∀ n : ℕ,
      F ((s : ℤ) * ((n + N : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n
    apply hF
    push_cast
    simp
  have hperL : ∀ n : ℕ,
      F ((s : ℤ) * ((n + (a - d) : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n
    have heq :
        (s : ℤ) * ((n + (a - d) : ℕ) : ℤ) =
          (s : ℤ) * n + 1 * (A - D) := by
      push_cast [Nat.cast_sub hda]
      simp only [A, D]
      ring
    simp only [F]
    rw [heq]
    exact fixNParity_shift N w A ((s : ℤ) * n) D 1
  have hp := sum_range_periodic_complex
    (fun n : ℕ => F ((s : ℤ) * n)) (a - d) N hperL hperN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold muNParity
  rw [← sum_scaled_complex N s hs F hF]
  simp only [F] at hp ⊢
  rw [Nat.cast_sub hda] at hp
  field_simp
  linear_combination hp
theorem cast_fixNDir_eq_Ecnt (N : ℕ) [NeZero N] (negative : Bool)
    (M : Mat2) :
    (fixNDir N negative M : ℂ) =
      ∑ v : PVec N,
        if addOrderOf v = N ∧
            rowAct N v M = (if negative then (-1 : ZMod N) else 1) • v
        then (1 : ℂ) else 0 := by
  classical
  unfold fixNDir
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro v _
  cases negative <;> simp
theorem sum_fixNDir_upper_symm (N : ℕ) [NeZero N] (negative : Bool)
    (A D : ℤ) :
    ∑ b ∈ Finset.range N,
        (fixNDir N negative !![A, (b : ℤ); 0, D] : ℂ) =
      ∑ b ∈ Finset.range N,
        (fixNDir N negative !![D, (b : ℤ); 0, A] : ℂ) := by
  let c : ZMod N := if negative then -1 else 1
  have key : ∀ A D : ℤ,
      ∑ b ∈ Finset.range N,
          (fixNDir N negative !![A, (b : ℤ); 0, D] : ℂ) =
        (Tcnt_bdmu N ((A : ZMod N) - c) ((D : ZMod N) - c) : ℂ) := by
    intro A D
    simp_rw [cast_fixNDir_eq_Ecnt]
    have hq := sum_range_Ecnt_bdmu (N := N) A D c
    have hc :
        (if negative then (-1 : ZMod N) else 1) = c := rfl
    rw [hc]
    unfold Ecnt_bdmu at hq
    have hq' := congrArg (algebraMap ℚ ℂ) hq
    simpa using hq'
  rw [key A D, key D A, Tcnt_symm_bdmu]
theorem muNParity_symm (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (A D : ℤ) :
    muNParity N w A D = muNParity N w D A := by
  unfold muNParity fixNParity
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_div]
  refine congrArg (fun x : ℂ => x / 2) ?_
  simp only [fixNPos, fixNNeg, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_fixNDir_upper_symm N false A D,
    sum_fixNDir_upper_symm N true A D]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityBdryTrace
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
def KBParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FnB_bdtr N) :=
  { carrier := {c |
      (∀ y, addOrderOf y ≠ N → c y = 0) ∧
      (∀ y, c (sigB_bdtr N 1 y) = c y) ∧
      ∀ y, c (-y) = centralScalar w * c y}, add_mem' {a b} ha hb :=
      ⟨fun y h => by simp [ha.1 y h, hb.1 y h],
        fun y => by simp [ha.2.1 y, hb.2.1 y],
        fun y => by simp [ha.2.2 y, hb.2.2 y, mul_add]⟩
    zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp⟩
    smul_mem' r {a} ha :=
      ⟨fun y h => by simp [ha.1 y h],
        fun y => by simp [ha.2.1 y],
        fun y => by simp [ha.2.2 y]; ring⟩ }
open Classical in
def projBParity (N : ℕ) [NeZero N] (w : ℕ) :
    FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := if addOrderOf y = N then
    (1 / (2 * (N : ℂ))) *
      ∑ k : ZMod N,
        (c (sigB_bdtr N k y) +
          centralScalar w * c (-sigB_bdtr N k y))
    else 0
  map_add' a b := by
    ext y
    by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.add_apply, Finset.sum_add_distrib]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    · simp [h]
  map_smul' r a := by
    ext y
    by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · simp [h]
theorem projBParity_mem (N : ℕ) [NeZero N] (w : ℕ)
    (c : FnB_bdtr N) : projBParity N w c ∈ KBParity N w := by
  classical
  refine ⟨fun y h => by simp [projBParity, h], fun y => ?_, fun y => ?_⟩
  · simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk,
      addOrderOf_sigB_bdtr]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun k => ?_
    simp [sigB_sigB_bdtr]
  · simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk,
      addOrderOf_neg]
    by_cases h : addOrderOf y = N
    · simp only [h, ite_true]
      rw [← mul_assoc, mul_comm (centralScalar w) (1 / (2 * (N : ℂ))),
        mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sigB_neg_bdtr, neg_neg]
      calc
        c (-sigB_bdtr N k y) + centralScalar w * c (sigB_bdtr N k y) =
            centralScalar w * c (sigB_bdtr N k y) +
              c (-sigB_bdtr N k y) *
                (centralScalar w * centralScalar w) := by
                  rw [centralScalar_mul_self, mul_one]
                  ring
        _ = centralScalar w *
              (c (sigB_bdtr N k y) +
                centralScalar w * c (-sigB_bdtr N k y)) := by ring
    · rw [ite_eq_right h, ite_eq_right h]
      simp
theorem KBParity_sig (N : ℕ) [NeZero N] (w : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) (k : ZMod N)
    (y : PVec N) : c (sigB_bdtr N k y) = c y := by
  have hn : ∀ n : ℕ, c (sigB_bdtr N (n : ZMod N) y) = c y := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have he := sigB_sigB_bdtr N 1 (n : ZMod N) y
      rw [add_comm] at he
      push_cast
      rw [← he, hc.2.1, ih]
  simpa using hn k.val
theorem projBParity_of_mem (N : ℕ) [NeZero N] (w : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) :
    projBParity N w c = c := by
  classical
  ext y
  by_cases h : addOrderOf y = N
  · simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true]
    simp only [KBParity_sig N w hc, hc.2.2, ← mul_assoc,
      centralScalar_mul_self, one_mul, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [projBParity, h, hc.1 y h]
theorem IndTParity_const (N : ℕ) [NeZero N] (w : ℕ)
    {Q : FunN N} (hQ : Q ∈ IndTParity N w) (x : PVec N) :
    Q x = C ((Q x).coeff 0) := by
  have hsig : ∀ z : PVec N, Q (sigB_bdtr N 1 z) =
      (Q z).comp (X + C (1 : ℂ)) := by
    intro z
    have h1 : actN N w matT Q = Q := by
      have ht := hQ.2
      simpa [sub_eq_zero] using ht
    have he := actN_matT_sig_bdtr N w Q z
    rw [h1] at he
    rw [he, polyActW_shift_bdtr w matT (by simp [matT])
      (by simp [matT]) (by simp [matT]) _ (hQ.1 z).1]
    simp [matT]
  have hn : ∀ n : ℕ,
      Q (sigB_bdtr N (n : ZMod N) x) =
        (Q x).comp (X + C (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have he := sigB_sigB_bdtr N 1 (n : ZMod N) x
      rw [add_comm] at he
      push_cast
      rw [← he, hsig, ih, comp_assoc]
      simp only [add_comp, X_comp, C_comp]
      congr 1
      simp only [map_natCast, C_add, add_assoc, C_1]
      rw [add_comm (1 : ℂ[X]) _]
  have he := hn N
  simp only [ZMod.natCast_self, sigB_zero_bdtr] at he
  exact const_of_comp_bdtr N (NeZero.ne N) _ he.symm
theorem iotaBParity_mem (N : ℕ) [NeZero N] (w : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) :
    iotaB_bdtr N c ∈ IndTParity N w := by
  classical
  have hV : iotaB_bdtr N c ∈ VNParity N w := by
    intro v
    refine ⟨?_, fun h => by simp [iotaB_apply_bdtr, h], ?_⟩
    · rw [iotaB_apply_bdtr]
      split_ifs
      · exact mem_degreeLT.2
          ((degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos w))
      · exact zero_mem _
    · simp [iotaB_apply_bdtr, hc.2.2 v, centralScalar]
  rw [mem_IndTParity_iff]
  refine ⟨hV, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, y = sigB_bdtr N 1 x :=
    ⟨sigB_bdtr N (-1) y, by
      rw [sigB_sigB_bdtr]
      simp [sigB_zero_bdtr]⟩
  rw [actN_matT_sig_bdtr,
    polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT])
      (by simp [matT]) _ (hV x).1]
  simp only [iotaB_apply_bdtr, addOrderOf_sigB_bdtr, hc.2.1]
  split_ifs <;> simp
theorem rhoBParity_mem (N : ℕ) [NeZero N] (w : ℕ)
    {Q : FunN N} (hQ : Q ∈ IndTParity N w) :
    rhoB_bdtr N Q ∈ KBParity N w := by
  refine ⟨fun y h => by simp [rhoB_apply_bdtr, (hQ.1 y).2.1 h],
    fun y => ?_, fun y => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, Q y = C a :=
      ⟨_, IndTParity_const N w hQ y⟩
    have hs : Q (sigB_bdtr N 1 y) =
        (Q y).comp (X + C (1 : ℂ)) := by
      have h1 : actN N w matT Q = Q := by
        have ht := hQ.2
        simpa [sub_eq_zero] using ht
      have he := actN_matT_sig_bdtr N w Q y
      rw [h1] at he
      rw [he, polyActW_shift_bdtr w matT (by simp [matT])
        (by simp [matT]) (by simp [matT]) _ (hQ.1 y).1]
      simp [matT]
    simp [rhoB_apply_bdtr, hs, ha]
  · simp [rhoB_apply_bdtr, (hQ.1 y).2.2]
theorem iotaB_rhoBParity (N : ℕ) [NeZero N] (w : ℕ)
    {Q : FunN N} (hQ : Q ∈ IndTParity N w) :
    iotaB_bdtr N (rhoB_bdtr N Q) = Q := by
  classical
  funext y
  by_cases hy : addOrderOf y = N
  · simp only [iotaB_apply_bdtr, hy, ite_true, rhoB_apply_bdtr]
    exact (IndTParity_const N w hQ y).symm
  · simp [iotaB_apply_bdtr, hy, (hQ.1 y).2.1 hy]
theorem iotaBParity_inj (N : ℕ) [NeZero N] (w : ℕ)
    {c c' : FnB_bdtr N} (hc : c ∈ KBParity N w)
    (hc' : c' ∈ KBParity N w)
    (h : iotaB_bdtr N c = iotaB_bdtr N c') : c = c' := by
  classical
  ext y
  by_cases hy : addOrderOf y = N
  · have he := congrFun h y
    simpa [iotaB_apply_bdtr, hy] using he
  · rw [hc.1 y hy, hc'.1 y hy]
theorem trace_IndTParity (N : ℕ) [NeZero N] (w : ℕ)
    (g : FunN N →ₗ[ℂ] FunN N)
    (hg : ∀ Q ∈ IndTParity N w, g Q ∈ IndTParity N w)
    (f : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N)
    (hρ : ∀ c ∈ KBParity N w,
      rhoB_bdtr N (g (iotaB_bdtr N c)) = f c) :
    LinearMap.trace ℂ (IndTParity N w)
        (restrictOp (IndTParity N w) g) =
      ∑ z : PVec N, f (projBParity N w (Pi.single z 1)) z := by
  classical
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (IndTParity N w) :=
    Submodule.finiteDimensional_of_le (fun _ h => h.1)
  have hK : ∀ c ∈ KBParity N w,
      f c ∈ KBParity N w ∧
        g (iotaB_bdtr N c) = iotaB_bdtr N (f c) := by
    intro c hc
    have h1 := hg _ (iotaBParity_mem N w hc)
    refine ⟨?_, ?_⟩
    · rw [← hρ c hc]
      exact rhoBParity_mem N w h1
    · rw [← hρ c hc, iotaB_rhoBParity N w h1]
  let e : KBParity N w ≃ₗ[ℂ] IndTParity N w := LinearEquiv.ofBijective
    (LinearMap.codRestrict (IndTParity N w)
      ((iotaB_bdtr N).comp (KBParity N w).subtype)
      (fun c => iotaBParity_mem N w c.2))
    ⟨fun a b h => Subtype.ext
        (iotaBParity_inj N w a.2 b.2 (congrArg Subtype.val h)),
      fun q => ⟨⟨rhoB_bdtr N q, rhoBParity_mem N w q.2⟩,
        Subtype.ext (iotaB_rhoBParity N w q.2)⟩⟩
  have he : ∀ c : KBParity N w,
      (e c : FunN N) = iotaB_bdtr N c := fun c => rfl
  let fK : KBParity N w →ₗ[ℂ] KBParity N w :=
    f.restrict (fun c hc => (hK c hc).1)
  have hres : restrictOp (IndTParity N w) g = e.conj fK := by
    apply LinearMap.ext
    intro q
    obtain ⟨c, rfl⟩ := e.surjective q
    rw [LinearEquiv.conj_apply_apply]
    simp only [restrictOp, dite_eq_left hg]
    apply Subtype.ext
    simp only [LinearMap.restrict_coe_apply, he]
    rw [(hK c c.2).2, LinearEquiv.symm_apply_apply]
    rfl
  rw [hres, LinearMap.trace_conj']
  have hfp : ∀ x, (f ∘ₗ projBParity N w) x ∈ KBParity N w :=
    fun x => (hK _ (projBParity_mem N w x)).1
  have h2 := LinearMap.trace_restrict_eq_of_forall_mem
    (KBParity N w) (f ∘ₗ projBParity N w) hfp
  have h3 : (f ∘ₗ projBParity N w).restrict (fun x _ => hfp x) = fK := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    simp [fK, projBParity_of_mem N w c.2]
  rw [h3] at h2
  rw [h2, LinearMap.trace_eq_matrix_trace ℂ
    (Pi.basisFun ℂ (PVec N)), Matrix.trace]
  simp [LinearMap.toMatrix_apply]
theorem rhoB_g_iota_Parity (N : ℕ) [NeZero N] (w s m : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) :
    rhoB_bdtr N
        (algActN N w (hk (pScal s) * heckeInfty m)
          (iotaB_bdtr N c)) =
      fB_bdtr N w s m c := by
  rw [pScal_mul_heckeInfty_bdtr, algActN_sum, LinearMap.sum_apply,
    map_sum, fB_bdtr, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algActN_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algActN_hk]
  classical
  ext y
  rw [rhoB_apply_bdtr, actN_apply, finsetSum_coeff]
  simp only [iotaB_apply_bdtr]
  have hsupp : ∀ x : PVec N,
      (polyActW w (MabB_bdtr s a b (m / a))
        (if addOrderOf x = N then C (c x) else 0)).coeff 0 =
      (((s * (m / a) : ℕ) : ℂ) ^ w) * c x := by
    intro x
    by_cases hx : addOrderOf x = N
    · rw [ite_eq_left hx, polyActW_C_upper_bdtr w _
        (by simp [MabB_bdtr]), coeff_C_zero]
      rw [mul_comm]
      rfl
    · rw [ite_eq_right hx, hc.1 x hx]
      simp
  simp only [hsupp, pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rfl
open Classical in
theorem sum_projBParity_push (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    ∑ z : PVec N,
        pushB_bdtr N M (projBParity N w (Pi.single z 1)) z =
      (1 / (N : ℂ)) *
        ∑ k : ZMod N,
          fixNParity N w (M * TnB_bdtr k.val) := by
  simp only [pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ F : PVec N → PVec N → ℂ,
      ∑ z : PVec N,
          ∑ x ∈ Finset.univ.filter (fun x => rowAct N x M = z), F z x =
        ∑ x : PVec N, F (rowAct N x M) x := by
    intro F
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [h1 (fun z x => projBParity N w (Pi.single z 1) x)]
  simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  have h2 : ∀ x : PVec N,
      (if addOrderOf x = N then
        (1 / (2 * (N : ℂ))) * ∑ k : ZMod N,
          ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
            centralScalar w *
              (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0))
       else 0) =
      ∑ k : ZMod N, (1 / (2 * (N : ℂ))) *
        (if addOrderOf x = N then
          ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
            centralScalar w *
              (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0))
         else 0) := by
    intro x
    by_cases hx : addOrderOf x = N
    · simp [hx, Finset.mul_sum]
    · simp [hx]
  simp only [h2]
  rw [Finset.sum_comm]
  have hcount : ∀ k : ZMod N,
      (∑ x : PVec N,
        if addOrderOf x = N then
          ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
            centralScalar w *
              (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0))
        else 0) =
      (fixNPos N (M * TnB_bdtr k.val) : ℂ) +
        centralScalar w *
          (fixNNeg N (M * TnB_bdtr k.val) : ℂ) := by
    intro k
    have e1 : ∀ x : PVec N,
        (sigB_bdtr N k x = rowAct N x M) ↔
          rowAct N x (M * TnB_bdtr k.val) = x := by
      intro x
      rw [rowAct_mul, eq_comm, eq_sig_iff_bdtr]
    have e2 : ∀ x : PVec N,
        (-sigB_bdtr N k x = rowAct N x M) ↔
          rowAct N x (M * TnB_bdtr k.val) = -x := by
      intro x
      rw [rowAct_mul, eq_comm, ← sigB_neg_bdtr, eq_sig_iff_bdtr]
    simp only [e1, e2]
    have hsum :
        (∑ x : PVec N,
            if addOrderOf x = N then
              (if rowAct N x (M * TnB_bdtr k.val) = x then (1 : ℂ) else 0) +
                centralScalar w *
                  (if rowAct N x (M * TnB_bdtr k.val) = -x then (1 : ℂ) else 0)
            else 0) =
          (∑ x : PVec N,
              if addOrderOf x = N ∧
                  rowAct N x (M * TnB_bdtr k.val) = x then (1 : ℂ) else 0) +
            centralScalar w *
              ∑ x : PVec N,
                if addOrderOf x = N ∧
                    rowAct N x (M * TnB_bdtr k.val) = -x then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases ho : addOrderOf x = N <;>
        by_cases hp : rowAct N x (M * TnB_bdtr k.val) = x <;>
        by_cases hn : rowAct N x (M * TnB_bdtr k.val) = -x <;>
        simp [ho, hp, hn]
    rw [hsum]
    unfold fixNPos fixNNeg fixNDir
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    simp only [Finset.sum_filter, Finset.mem_univ, true_and, ite_true]
  simp_rw [← Finset.mul_sum, hcount]
  simp only [fixNParity]
  rw [← Finset.sum_div]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
theorem sum_fixNParity_shift (N : ℕ) [NeZero N] (w : ℕ)
    (A B D : ℕ) (hA : IsUnit (A : ZMod N)) :
    ∑ k : ZMod N,
        fixNParity N w
          (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) =
      N * muNParity N w (A : ℤ) (D : ℤ) := by
  have step1 : ∀ k : ZMod N,
      fixNParity N w
          (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) =
        fixNParity N w
          !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ);
            0, (D : ℤ)] := by
    intro k
    apply fixNParity_congr N w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matN, TnB_bdtr, Matrix.mul_apply, Fin.sum_univ_two,
        ZMod.natCast_zmod_val] <;> ring
  simp_rw [step1]
  have hbij : Function.Bijective
      (fun k : ZMod N => (B : ZMod N) - k * A) := by
    apply Finite.injective_iff_bijective.1
    intro k k' h
    simp only [sub_right_inj] at h
    exact (hA.mul_left_inj).1 h
  rw [Fintype.sum_bijective _ hbij
    (fun k => fixNParity N w
      !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ); 0, (D : ℤ)])
    (fun r : ZMod N => fixNParity N w
      !![(A : ℤ), ((r.val : ℕ) : ℤ); 0, (D : ℤ)]) (fun k => rfl)]
  have hreindex :
      ∑ r : ZMod N,
          fixNParity N w
            !![(A : ℤ), ((r.val : ℕ) : ℤ); 0, (D : ℤ)] =
        ∑ b ∈ Finset.range N,
          fixNParity N w
            !![(A : ℤ), ((b : ℕ) : ℤ); 0, (D : ℤ)] := by
    refine Finset.sum_nbij' (fun r : ZMod N => r.val)
      (fun b : ℕ => (b : ZMod N)) ?_ ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_range.2 (ZMod.val_lt r)
    · intro b _
      exact Finset.mem_univ _
    · intro r _
      simp
    · intro b hb
      exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)
    · intro r _
      rfl
  rw [hreindex]
  unfold muNParity
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
theorem bdryTrParity_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    bdryTrParity N w s m =
      ∑ a ∈ m.divisors,
        ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
          muNParity N w ((s * a : ℕ) : ℤ)
            ((s * (m / a) : ℕ) : ℤ) := by
  classical
  have hcop : (s * m).Coprime N :=
    (ZMod.isUnit_iff_coprime (s * m) N).1 hs
  have hsc : s.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).1
  have hmc : m.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).2
  have hg : ∀ Q ∈ IndTParity N w,
      algActN N w (hk (pScal s) * heckeInfty m) Q ∈
        IndTParity N w :=
    fun Q hQ => scalInfty_mem_IndTParity N w m hm hmc s hsc Q hQ
  unfold bdryTrParity
  rw [trace_IndTParity N w _ hg (fB_bdtr N w s m)
    (fun c hc => rhoB_g_iota_Parity N w s m hc)]
  have e1 : ∀ z : PVec N,
      fB_bdtr N w s m (projBParity N w (Pi.single z 1)) z =
        ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
          ((s * (m / a) : ℕ) : ℂ) ^ w *
            pushB_bdtr N (MabB_bdtr s a b (m / a))
              (projBParity N w (Pi.single z 1)) z := by
    intro z
    simp [fB_bdtr, LinearMap.sum_apply, Finset.sum_apply]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  have hadvd : a ∣ m := Nat.dvd_of_mem_divisors ha
  have hA : IsUnit (((s * a : ℕ)) : ZMod N) := by
    refine isUnit_of_dvd_unit ?_ hs
    exact Nat.cast_dvd_cast (Nat.mul_dvd_mul_left s hadvd)
  have hterm : ∀ b ∈ Finset.range (m / a),
      ∑ z : PVec N,
        ((s * (m / a) : ℕ) : ℂ) ^ w *
          pushB_bdtr N (MabB_bdtr s a b (m / a))
            (projBParity N w (Pi.single z 1)) z =
      ((s * (m / a) : ℕ) : ℂ) ^ w *
        muNParity N w ((s * a : ℕ) : ℤ)
          ((s * (m / a) : ℕ) : ℤ) := by
    intro b _
    rw [← Finset.mul_sum, sum_projBParity_push N w]
    have he := sum_fixNParity_shift N w (s * a) (s * b)
      (s * (m / a)) hA
    simp only [MabB_bdtr]
    rw [he]
    have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityNonEllBound
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
private theorem hyp_term_bdry (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m d : ℕ)
    (hs : IsUnit ((s : ℕ) : ZMod N)) (hd : d ∈ m.divisors.filter (fun d => d * d < m)) :
    (symTrace w ((m / d + d : ℕ) : ℤ) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixNParity N w ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
        (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
  obtain ⟨hdm, hlt⟩ := Finset.mem_filter.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdm) (Nat.pos_of_ne_zero (Nat.mem_divisors.1 hdm).2)
  have hmul : (m / d) * d = m := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdm)
  have hda : d ≤ m / d := by nlinarith
  have h1 := sum_fixNParity_range N (by omega) w s (m / d) d hs hda
  have h1' : ∑ b ∈ Finset.range (m / d - d),
      (fixNParity N w ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) - d) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
    simpa using h1
  rw [h1', ← mul_assoc]
  congr 1
  clear h1 h1'
  generalize hA : m / d = A at *
  have h2 := RamanujanPeterssonGeneral.symTrace_mul_sub_bdry w (A : ℤ) (d : ℤ)
  have hm' : (m : ℤ) = (A : ℤ) * d := by exact_mod_cast hmul.symm
  have := congrArg (fun x : ℤ => (x : ℂ)) h2
  rw [hm']
  push_cast at this ⊢
  exact this
private theorem sum_gt_bdry (m : ℕ) (hm : 1 ≤ m) {α : Type*} [AddCommMonoid α] (G : ℕ → α) :
    ∑ a ∈ m.divisors.filter (fun a => m < a * a), G a =
      ∑ d ∈ m.divisors.filter (fun d => d * d < m), G (m / d) := by
  refine Finset.sum_nbij' (fun a => m / a) (fun d => m / d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := ha
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (m / a) * a = m := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (m / d) * d = m := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith
  · intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha
    exact Nat.div_div_self ha.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha
    rw [Nat.div_div_self ha.1.1 (by omega)]
private theorem sum_eq_bdry (m : ℕ) (hm : 1 ≤ m) {α : Type*} [AddCommMonoid α] (G : ℕ → α) :
    ∑ a ∈ m.divisors.filter (fun a => a * a = m), G a =
      if IsSquare m then G (Nat.sqrt m) else 0 := by
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
    have : m.divisors.filter (fun a => a * a = m) = {r} := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        have : a * a = r * r := by omega
        exact Nat.mul_self_inj.1 this
      · rintro rfl
        exact ⟨⟨⟨a, hr⟩, by omega⟩, hr.symm⟩
    rw [this, Finset.sum_singleton, hrr]
  · apply Finset.sum_eq_zero
    intro a ha
    exact absurd ⟨a, (Finset.mem_filter.1 ha).2.symm⟩ hsq
theorem nonEllParity_formula (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    nonEllParity N w s m =
      (s : ℂ) ^ w * scalNParity N w s m
        - 2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
        - (if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muNParity N w ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)
        + (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0) := by
  have hsu : IsUnit ((s : ℕ) : ZMod N) := by
    have : IsUnit ((s : ZMod N) * (m : ZMod N)) := by simpa using hs
    exact isUnit_of_mul_isUnit_left this
  have hN3 : 3 ≤ N := by omega
  have hm0 : m ≠ 0 := by omega
  unfold nonEllParity
  rw [bdryTrParity_eq N hN3 w s m hm hs, epsN_eq m hm]
  unfold hypNParity
  set G : ℕ → ℂ := fun a => ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
    (muNParity N w ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) with hG
  have hsplit : ∑ a ∈ m.divisors, G a =
      ∑ a ∈ m.divisors.filter (fun a => a * a < m), G a +
      ∑ a ∈ m.divisors.filter (fun a => a * a = m), G a +
      ∑ a ∈ m.divisors.filter (fun a => m < a * a), G a := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy (a * a) m with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [hsplit, sum_gt_bdry m hm, sum_eq_bdry m hm]
  have hhyp : ∑ d ∈ m.divisors.filter (fun d => d * d < m),
      (symTrace w (((m / d : ℕ) : ℤ) + (d : ℤ)) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixNParity N w ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) :=
    Finset.sum_congr rfl fun d hd => by
      simpa only [Nat.cast_add] using hyp_term_bdry N hN w s m d hsu hd
  have key : (s : ℂ) ^ w * ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G d
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G (m / d) =
      -(2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdd := (Finset.mem_filter.1 hd).1
    have hdiv : m / (m / d) = d := Nat.div_div_self (Nat.dvd_of_mem_divisors hdd) hm0
    have hsy := muNParity_symm N hN3 w ((s * d : ℕ) : ℤ) ((s * (m / d) : ℕ) : ℤ)
    simp only [hG, hdiv]
    rw [hsy]
    push_cast
    ring
  rw [hhyp]
  have hc : ((-(ArithmeticFunction.sigma 1 m : ℚ) : ℚ) : ℂ) = -(ArithmeticFunction.sigma 1 m : ℂ) := by
    push_cast; rfl
  rw [hc]
  have hmid : (if IsSquare m then G (Nat.sqrt m) else 0) = (if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muNParity N w ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0) := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have hr0 : 0 < r := by
        rcases r.eq_zero_or_pos with h | h
        · subst h; simp at hr; omega
        · exact h
      have hdiv : m / r = r := by rw [hr]; exact Nat.mul_div_cancel _ hr0
      simp only [hG, hrr, hdiv]; push_cast; ring
    · rfl
  rw [hmid]
  by_cases h0 : w = 0
  · simp only [ite_eq_left h0]; linear_combination key
  · simp only [ite_eq_right h0]; linear_combination key
theorem nonEllParity_sub_le (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    ‖nonEllParity N w s m - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0)‖ ≤
      (s : ℝ) ^ w * (N : ℝ) ^ 2 * (2 * m.divisors.card + w + 2) * Real.sqrt m ^ (w + 1) := by
  rw [nonEllParity_formula N hN w s m hm hs]
  have hN3 : 3 ≤ N := by omega
  set e : ℝ := Real.sqrt m with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he1 : 1 ≤ e := by rw [he]; exact Real.one_le_sqrt.2 (by exact_mod_cast hm)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) ^ w := by positivity
  set X : ℝ := (s : ℝ) ^ w * (N : ℝ) ^ 2 * e ^ (w + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : ‖(s : ℂ) ^ w * scalNParity N w s m‖ ≤ (w + 1) * X := by
    unfold scalNParity
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_mul, norm_div, norm_pow,
        Complex.norm_natCast]
      have hsym : symTrace w ((2 : ℤ) * (r : ℤ)) (m : ℤ) =
          ((w : ℤ) + 1) * (r : ℤ) ^ w := by
        rw [hr]
        exact RamanujanPeterssonGeneral.symTrace_diag_bdry w r
      have hsy : ‖((symTrace w ((2 : ℤ) * (r : ℤ)) (m : ℤ) : ℤ) : ℂ)‖ =
          ((w : ℝ) + 1) * (r : ℝ) ^ w := by
        rw [hsym]; push_cast
        rw [norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
          ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hfx : ‖fixNParity N w (((s * r : ℕ) : ℤ) • (1 : Mat2))‖ ≤ (N : ℝ) ^ 2 :=
        norm_fixNParity_le N hN3 w _
      have hr1 : (r : ℝ) ^ w ≤ e ^ (w + 1) := by
        rw [her]; exact (pow_le_pow_right₀ (by rw [← her]; exact he1) (Nat.le_succ w))
      rw [hsy]
      have h6 : ‖(6 : ℂ)‖ = 6 := by simp
      rw [h6, norm_one, hX]
      have hw1 : (0 : ℝ) ≤ w + 1 := by positivity
      have hprod : 0 ≤
          (s : ℝ) ^ w * ((w : ℝ) + 1) * e ^ (w + 1) * (N : ℝ) ^ 2 := by
        positivity
      have hcoef :
          (1 / 6 : ℝ) * (((w : ℝ) + 1) * (r : ℝ) ^ w) ≤
            ((w : ℝ) + 1) * e ^ (w + 1) / 6 := by
        calc
          (1 / 6 : ℝ) * (((w : ℝ) + 1) * (r : ℝ) ^ w) =
              (((w : ℝ) + 1) / 6) * (r : ℝ) ^ w := by ring
          _ ≤ (((w : ℝ) + 1) / 6) * e ^ (w + 1) := by gcongr
          _ = ((w : ℝ) + 1) * e ^ (w + 1) / 6 := by ring
      calc (s : ℝ) ^ w * ((1 / 6) *
              (((w : ℝ) + 1) * (r : ℝ) ^ w) *
              ‖fixNParity N w (((s * r : ℕ) : ℤ) • (1 : Mat2))‖)
          ≤ (s : ℝ) ^ w * (((w : ℝ) + 1) * e ^ (w + 1) / 6 * (N : ℝ) ^ 2) := by
            gcongr
        _ = ((s : ℝ) ^ w * ((w : ℝ) + 1) *
              e ^ (w + 1) * (N : ℝ) ^ 2) / 6 := by ring
        _ ≤ (s : ℝ) ^ w * ((w : ℝ) + 1) *
              e ^ (w + 1) * (N : ℝ) ^ 2 := by nlinarith
        _ = ((w : ℝ) + 1) *
              ((s : ℝ) ^ w * (N : ℝ) ^ 2 * e ^ (w + 1)) := by ring
    · simp; positivity
  have h2 : ‖2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
      (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
      2 * m.divisors.card * X := by
    have hterm : ∀ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
          (N : ℝ) ^ 2 * e ^ (w + 1) := by
      intro d hd
      have hdm := (Finset.mem_filter.1 hd).2
      have hde : (d : ℝ) ≤ e := by
        rw [he]; apply Real.le_sqrt_of_sq_le; exact_mod_cast (by nlinarith : d ^ 2 ≤ m)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc (d : ℝ) ^ (w + 1) * ‖(muNParity N w _ _ : ℂ)‖ ≤ e ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hde _) (norm_muNParity_le N hN3 w _ _) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have hsum := norm_sum_le (m.divisors.filter (fun d => d * d < m))
      (fun d => (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ))
    have hsum2 : ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
        (m.divisors.card : ℝ) * ((N : ℝ) ^ 2 * e ^ (w + 1)) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      have hc : ((m.divisors.filter (fun d => d * d < m)).card : ℝ) ≤ m.divisors.card := by
        exact_mod_cast Finset.card_filter_le _ _
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [norm_mul]
    have h2s : ‖2 * (s : ℂ) ^ w‖ = 2 * (s : ℝ) ^ w := by
      rw [norm_mul, norm_pow]; simp
    rw [h2s]
    calc 2 * (s : ℝ) ^ w * ‖∑ d ∈ m.divisors with d * d < m,
          (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖
        ≤ 2 * (s : ℝ) ^ w * ((m.divisors.card : ℝ) * ((N : ℝ) ^ 2 * e ^ (w + 1))) := by
          gcongr; exact hsum.trans hsum2
      _ = _ := by rw [hX]; ring
  have h3 : ‖(if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muNParity N w ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)‖ ≤ X := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, hX, her]
      calc (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * ‖(muNParity N w _ _ : ℂ)‖
          ≤ (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (norm_muNParity_le N hN3 w _ _) (by positivity)
        _ = _ := by ring
    · simp; positivity
  have hcard : (0 : ℝ) ≤ m.divisors.card := by positivity
  rw [add_sub_cancel_right]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)).trans
    (le_of_eq ?_)
  rw [hX]; ring
private theorem sqrt_pow_eq_radius (p : ℕ) (hp : 1 ≤ p) (w n : ℕ) :
    Real.sqrt ((p : ℝ) ^ n) ^ (w + 1) = ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  unfold ramanujanRadius
  have h1 : Real.sqrt ((p : ℝ) ^ n) = (p : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0]; congr 1; ring
  rw [h1, ← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 2)), ← Real.rpow_mul hp0,
    ← Real.rpow_natCast ((p : ℝ) ^ _) n, ← Real.rpow_mul hp0]
  congr 1
  push_cast
  ring
private theorem one_le_radius (p : ℕ) (hp : 1 ≤ p) (w : ℕ) : 1 ≤ ramanujanRadius p ((w : ℤ) + 2) := by
  unfold ramanujanRadius
  apply Real.one_le_rpow (by exact_mod_cast hp)
  push_cast
  linarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
private theorem card_divisors_prime_pow' (p : ℕ) (hp : p.Prime) (n : ℕ) : ((p ^ n).divisors.card : ℝ) = n + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring
theorem bdryComboParity_bound (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖bdryComboParity N w p n - (if w = 0 then 2 * (p : ℂ) ^ n else 0)‖ ≤
        C * (n + 1) ^ d * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hunit : ∀ k : ℕ, IsUnit (((p ^ k : ℕ)) : ZMod N) := fun k =>
    (ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN))
  refine ⟨2 * (N : ℝ) ^ 2 * (w + 4) + 2, 1, fun n hn => ?_⟩
  have hR := one_le_radius p hp1 w
  set r := ramanujanRadius p ((w : ℤ) + 2) with hr
  have hrn : 1 ≤ r ^ n := one_le_pow₀ hR
  have hσ := sigma_prime_pow_combo p hp n hn
  have hE1 := nonEllParity_sub_le N hN w 1 (p ^ n) (Nat.one_le_pow _ _ hp.pos)
    (by simpa using hunit n)
  rw [Nat.cast_pow, sqrt_pow_eq_radius p hp1, card_divisors_prime_pow' p hp] at hE1
  set E1 := nonEllParity N w 1 (p ^ n) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ n) : ℂ) else 0)
    with hE1def
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  by_cases h2 : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hE2 := nonEllParity_sub_le N hN w p (p ^ k) (Nat.one_le_pow _ _ hp.pos)
      (by rw [← pow_succ']; exact hunit _)
    rw [Nat.cast_pow, card_divisors_prime_pow' p hp] at hE2
    set E2 := nonEllParity N w p (p ^ k) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ k) : ℂ) else 0)
      with hE2def
    have key : bdryComboParity N w p (k + 2) - (if w = 0 then 2 * (p : ℂ) ^ (k + 2) else 0) =
        E1 - (p : ℂ) * E2 + (if w = 0 then 2 else 0) := by
      unfold bdryComboParity
      simp only [ite_eq_left h2, Nat.add_sub_cancel] at hσ ⊢
      rw [hE1def, hE2def]
      by_cases hw0' : w = 0
      · simp only [hw0', ite_true] at hσ ⊢
        linear_combination 2 * hσ
      · simp only [hw0', ite_false]; ring
    have hpow : (p : ℝ) * ((p : ℝ) ^ w * Real.sqrt ((p : ℝ) ^ k) ^ (w + 1)) = r ^ (k + 2) := by
      have h0 := sqrt_pow_eq_radius p hp1 w (k + 2)
      have : Real.sqrt ((p : ℝ) ^ (k + 2)) = p * Real.sqrt ((p : ℝ) ^ k) := by
        rw [pow_add, mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [this, mul_pow] at h0
      rw [hr]; rw [← h0]; ring
    have hn' : ((k + 2 : ℕ) : ℝ) = k + 2 := by push_cast; ring
    rw [key]
    have h3 : ‖E1 - (p : ℂ) * E2 + (if w = 0 then 2 else 0)‖ ≤ ‖E1‖ + p * ‖E2‖ + 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by simp)) ?_)
      split_ifs <;> simp
    have hE2' : (p : ℝ) * ‖E2‖ ≤ (N : ℝ) ^ 2 * (2 * (k + 1) + w + 2) * r ^ (k + 2) := by
      calc (p : ℝ) * ‖E2‖ ≤ (p : ℝ) * ((p : ℝ) ^ w * (N : ℝ) ^ 2 * (2 * (k + 1) + w + 2) *
            Real.sqrt ((p : ℝ) ^ k) ^ (w + 1)) := by gcongr
        _ = _ := by rw [← hpow]; ring
    simp only [Nat.cast_one, one_pow] at hE1
    rw [hn'] at hE1
    rw [hn']
    have hA : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hRn : 0 ≤ r ^ (k + 2) := by linarith
    have f1 : 0 ≤ (N : ℝ) ^ 2 * r ^ (k + 2) * (2 * w * k + 4 * w + 4 * k + 12) := by positivity
    have f2 : 0 ≤ ((k : ℝ) + 3) * r ^ (k + 2) - 1 := by nlinarith
    refine h3.trans ?_
    rw [pow_one]
    simp only [hr] at hE2' f1 f2 ⊢
    push_cast at hE1
    nlinarith [hE1, hE2', f1, f2]
  · have hn1 : n = 1 := by omega
    subst hn1
    have key : bdryComboParity N w p 1 - (if w = 0 then 2 * (p : ℂ) ^ 1 else 0) =
        E1 + (if w = 0 then 2 else 0) := by
      unfold bdryComboParity
      simp only [ite_eq_right h2] at hσ ⊢
      rw [hE1def]
      by_cases hw0' : w = 0
      · simp only [hw0', ite_true] at hσ ⊢
        linear_combination 2 * hσ
      · simp only [hw0', ite_false]; ring
    rw [key]
    have h3 : ‖E1 + (if w = 0 then 2 else 0)‖ ≤ ‖E1‖ + 2 :=
      (norm_add_le _ _).trans (add_le_add le_rfl (by split_ifs <;> simp))
    simp only [Nat.cast_one, one_pow] at hE1
    have hA : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    rw [← hr, pow_one] at hE1
    rw [pow_one] at hrn ⊢
    have f1 : 0 ≤ (N : ℝ) ^ 2 * r * (w + 4) := by positivity
    refine h3.trans ?_
    push_cast
    nlinarith [hE1, f1, hrn]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityDeuringAssembly
section
section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open RamanujanPeterssonGeneral
theorem sum_symTrace_ellNParity (N : ℕ) [NeZero N] (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N) (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (fun t => symTrace w t (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ ≤
        C * (n + 1) ^ d * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  classical
  have hN3 : 3 ≤ N := by omega
  obtain ⟨C₁, h1⟩ := exists_ord_part_le_parity N hN3 w p hpN
  obtain ⟨C₂, h2⟩ := exists_ss_class_le_parity N hN3 w p hpN
  obtain ⟨C₃, h3⟩ := exists_ss_curve_le_parity N w p hpN
  refine ⟨|C₁| + |C₂| + |C₃|, 0, fun n hn => ?_⟩
  set g : ℤ → ℤ := fun t => symTrace w t (p ^ n) with hg
  have hsplit1 := Finset.sum_filter_add_sum_filter_not (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n))
    (fun t => (p : ℤ) ∣ t) (fun t => (g t : ℂ) * (ellNParity N w p n t : ℂ))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((univ : Finset (Fin 5 → GaloisField p n)).filter (fun a => (weierstrassOfCoeffs a).Δ ≠ 0))
    (fun a => (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    (fun a => g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hell : ellSumLevel (GaloisField p n) N g = ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)).filter
      (fun a => (weierstrassOfCoeffs a).Δ ≠ 0),
      g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) := rfl
  have hdec : (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (fun t => symTrace w t (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))) =
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)) +
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ) := by
    rw [← hsplit1, hell, ← hsplit2]
    push_cast
    ring
  rw [hdec]
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hK : ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) ≤ ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    have e : ramanujanRadius p ((w : ℤ) + 2) ^ n = ((p : ℝ) ^ n) ^ (((w : ℝ) + 1) / 2) := by
      unfold ramanujanRadius
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      push_cast
      ring_nf
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hK0 : 0 ≤ ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by positivity
  calc _ ≤ ‖(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ + ‖(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ))‖ +
      ‖2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ C₁ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) + C₂ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) +
        C₃ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
        gcongr
        · exact h1 n hn
        · exact h2 n hn
        · exact h3 n hn
    _ ≤ (|C₁| + |C₂| + |C₃|) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
        have := le_abs_self C₁; have := le_abs_self C₂; have := le_abs_self C₃
        nlinarith
    _ ≤ (|C₁| + |C₂| + |C₃|) * ramanujanRadius p ((w : ℤ) + 2) ^ n :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by simp
theorem sum_symTr_ellNParity
    (N : ℕ) [NeZero N] (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N)
    (w p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
            ellNParity N w p n t
        - 2 * ((ellSumLevel (GaloisField p n) N
            (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
              (variableChangeCard (p ^ n) : ℂ))‖ ≤
        C * (n + 1) ^ d *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  obtain ⟨C, d, h⟩ := sum_symTrace_ellNParity N hN hN0 w p hpN
  refine ⟨C, d, fun n hn => ?_⟩
  have hfun :
      symTr ((w : ℤ) + 2) (p ^ n) =
        fun t => symTrace w t (p ^ n) := by
    funext t
    exact symTr_add_two_eq_symTrace w (p ^ n) t
  rw [hfun]
  exact h n hn
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityModularSide
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open CongruenceSubgroup RamanujanPetersson
open RamanujanPeterssonGeneral
theorem modular_side_parity
    (N : ℕ) [NeZero N]
    (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N)
    (w : ℕ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (V : Type) (_ : AddCommGroup V)
      (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (Tp D : V →ₗ[ℂ] V),
      Commute Tp D ∧
      (∀ (χ : DirichletCharacter ℂ N),
        χ (-1) = centralScalar w →
        ∀ (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
          (c : ℂ),
          f.toCuspForm ≠ 0 →
          IsHeckeEigenformAtχ f p c →
          ∃ v : V, v ≠ 0 ∧
            Tp v = ((χ p)⁻¹ * c) • v ∧
            D v = (χ p)⁻¹ • v) ∧
      ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ‖LinearMap.trace ℂ V
              (heckeSeq Tp D p ((w : ℤ) + 2) n) +
            2 * ((ellSumLevel (GaloisField p n) N
              (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
                (variableChangeCard (p ^ n) : ℂ)) -
            2 * ((bigMain p ((w : ℤ) + 2)).map
              (· ^ n)).sum‖ ≤
          C * (n + 1) ^ d *
            ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  obtain ⟨V, i1, i2, i3, Tp, D, hc, he, htrace⟩ :=
    exists_heckeModule_parity_raw N hN w p hpN
  obtain ⟨C₁, d₁, h₁⟩ :=
    bdryComboParity_bound N hN w p hpN
  obtain ⟨C₂, d₂, h₂⟩ :=
    sum_symTr_ellNParity N hN hN0 w p hpN
  refine
    ⟨V, i1, i2, i3, Tp, D, hc, he,
      |C₁| + |C₂|, max d₁ d₂,
      show _ from add_nonneg (abs_nonneg _) (abs_nonneg _),
      fun n hn => ?_⟩
  let E : ℂ :=
    (ellSumLevel (GaloisField p n) N
      (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
        (variableChangeCard (p ^ n) : ℂ)
  let S : ℂ :=
    ∑ t ∈ Finset.Icc
        (-(2 * p ^ n : ℤ)) (2 * p ^ n),
      (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
        ellNParity N w p n t
  have hmain :
      2 * ((bigMain p ((w : ℤ) + 2)).map
          (· ^ n)).sum =
        if w = 0 then 2 * (p : ℂ) ^ n else 0 := by
    by_cases hw : w = 0
    · subst w
      simp [bigMain]
    · have hk : ((w : ℤ) + 2) ≠ 2 := by omega
      simp [bigMain, hw, hk]
  have hid :
      LinearMap.trace ℂ V
            (heckeSeq Tp D p ((w : ℤ) + 2) n) +
          2 * E -
          2 * ((bigMain p ((w : ℤ) + 2)).map
            (· ^ n)).sum =
        (bdryComboParity N w p n -
          (if w = 0 then 2 * (p : ℂ) ^ n else 0)) -
          (S - 2 * E) := by
    rw [htrace n hn, hmain]
    ring
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  have b1 := h₁ n hn
  have b2 := h₂ n hn
  change ‖bdryComboParity N w p n -
      (if w = 0 then 2 * (p : ℂ) ^ n else 0)‖ +
      ‖S - 2 * E‖ ≤ _
  have hR :
      0 ≤ ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    unfold ramanujanRadius
    positivity
  have hx : (1 : ℝ) ≤ n + 1 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have e1 :
      (n + 1 : ℝ) ^ d₁ ≤
        (n + 1) ^ (max d₁ d₂) :=
    pow_le_pow_right₀ hx (le_max_left _ _)
  have e2 :
      (n + 1 : ℝ) ^ d₂ ≤
        (n + 1) ^ (max d₁ d₂) :=
    pow_le_pow_right₀ hx (le_max_right _ _)
  have q1 :
      0 ≤ (n + 1 : ℝ) ^ d₁ *
        ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    positivity
  have q2 :
      0 ≤ (n + 1 : ℝ) ^ d₂ *
        ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    positivity
  have b1' :
      C₁ * (n + 1) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n ≤
        |C₁| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    calc
      _ = C₁ * ((n + 1 : ℝ) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) := by ring
      _ ≤ |C₁| * ((n + 1 : ℝ) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) q1
      _ ≤ |C₁| * ((n + 1 : ℝ) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right e1 hR) (abs_nonneg _)
      _ = _ := by ring
  have b2' :
      C₂ * (n + 1) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n ≤
        |C₂| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    calc
      _ = C₂ * ((n + 1 : ℝ) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) := by ring
      _ ≤ |C₂| * ((n + 1 : ℝ) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) q2
      _ ≤ |C₂| * ((n + 1 : ℝ) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right e2 hR) (abs_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ C₁ * (n + 1) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n +
        C₂ * (n + 1) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n :=
      show _ from add_le_add b1 b2
    _ ≤ |C₁| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n +
        |C₂| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n :=
      show _ from add_le_add b1' b2'
    _ = (|C₁| + |C₂|) *
          (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
      ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Reductions.LevelRaise
section
section
namespace RamanujanPeterssonGeneral
open CongruenceSubgroup
def restrictCF {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ' ≤ Γ) (F : CuspForm Γ k) :
    CuspForm Γ' k where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (h hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h)
theorem exists_restrict {N M : ℕ} [NeZero M] (hNM : N ∣ M) {k : ℤ} (f : CuspForm (Gamma0 N) k) :
    ∃ g : CuspForm (Gamma0 M) k, ∀ n, coeff g n = coeff f n := by
  have hle : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨A, ?_, rfl⟩
    rw [SetLike.mem_coe, Gamma0_mem] at hA ⊢
    have hM : (M : ℤ) ∣ (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hA
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((Int.natCast_dvd_natCast.mpr hNM).trans hM)
  exact ⟨restrictCF hle f, fun n => rfl⟩
end RamanujanPeterssonGeneral
end
end
