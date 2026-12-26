import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M04
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M05
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M06
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M07
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M09
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M10
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M15

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M16.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Level.Trace
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem trace_opV (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) (hB : PropB ξ) (hC : PropC m ξ) :
    LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      (s : ℂ) ^ w * -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) * (HNs N s t m : ℂ) + nonEll N w s m := by
  have hsm : (s ^ 2 * m).Coprime N := Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hs) hm
  have hS' := supportedDet_hk_pScal_mul s m hs1 ξ hS
  rw [trace_opV_eq N hN w hw m hm1 hm s hs1 hs ξ hS hA hB,
    trace_restrict_VN N hN w hw (s ^ 2 * m) hsm _ hS',
    sum_support_hk_pScal_mul s hs1 ξ
      (fun M' c => (c : ℂ) * (symTrace w M'.trace M'.det : ℂ) * (fixN N M' : ℂ))]
  have key : ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
        (symTrace w ((s : ℤ) • M).trace ((s : ℤ) • M).det : ℂ) * (fixN N ((s : ℤ) • M) : ℂ) =
      (s : ℂ) ^ w * ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
        (symTrace w M.trace m : ℂ) * (fixN N ((s : ℤ) • M) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hd : ((s : ℤ) • M).det = ((s : ℤ) ^ 2 * m : ℤ) := by
      rw [Matrix.det_smul, hS M hM]; simp
    have ht : ((s : ℤ) • M).trace = (s : ℤ) * M.trace := by rw [Matrix.trace_smul, smul_eq_mul]
    rw [hd, ht, symTrace_mul_sq]
    push_cast
    ring
  have e' : ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) = (epsN m : ℂ) := by
    rw [← sum_coeff_eq_epsN m hm1 ξ hS hC]; push_cast; rfl
  rw [key, sum_coeff_fixN N hN w hw m hm1 s ξ hS hC, e']
  simp only [nonEll]
  split_ifs <;> ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundMuAux
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem fixN_congr_bdmu (N : ℕ) [NeZero N] {M M' : Mat2} (h : matN N M = matN N M') :
    fixN N M = fixN N M' := by
  unfold fixN rowAct
  rw [h]
theorem vecMul_conj_iff_bdmu {N : ℕ} (K K' G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1) (hK : K' = H * K * G) (v : PVec N) (c : ZMod N) :
    Matrix.vecMul v K' = c • v ↔
      Matrix.vecMul (Matrix.vecMul v H) K = c • Matrix.vecMul v H := by
  constructor
  · intro h
    have := congrArg (fun u => Matrix.vecMul u H) h
    simp only [Matrix.vecMul_vecMul, Matrix.smul_vecMul, hK] at this
    rw [Matrix.vecMul_vecMul]
    have e : H * K * G * H = H * K := by rw [Matrix.mul_assoc _ G H, hGH, Matrix.mul_one]
    rwa [e] at this
  · intro h
    have := congrArg (fun u => Matrix.vecMul u G) h
    simp only [Matrix.vecMul_vecMul, Matrix.smul_vecMul, hHG, Matrix.vecMul_one] at this
    rw [hK]
    exact this
theorem addOrderOf_vecMul_bdmu {N : ℕ} (G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1) (v : PVec N) :
    addOrderOf (Matrix.vecMul v H) = addOrderOf v := by
  let f : PVec N →+ PVec N :=
    { toFun := fun u => Matrix.vecMul u H
      map_zero' := by simp
      map_add' := fun a b => by simp [Matrix.add_vecMul] }
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg (fun u => Matrix.vecMul u G) hab
    simpa [f, Matrix.vecMul_vecMul, hHG] using this
  exact addOrderOf_injective f hf v
theorem fixN_conj_bdmu (N : ℕ) [NeZero N] (M M' : Mat2) (G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1) (h : matN N M' = H * matN N M * G) :
    fixN N M' = fixN N M := by
  unfold fixN
  congr 1
  refine Finset.card_nbij' (fun v => Matrix.vecMul v H) (fun v => Matrix.vecMul v G) ?_ ?_
    (fun v _ => ?_) (fun v _ => ?_)
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by rw [addOrderOf_vecMul_bdmu G H hGH hHG]; exact hv.1, ?_⟩
    rcases hv.2 with h1 | h1
    · left
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h v 1).1 (by simpa using h1)
      simpa using this
    · right
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h v (-1)).1 (by simpa using h1)
      simpa using this
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by rw [addOrderOf_vecMul_bdmu H G hHG hGH]; exact hv.1, ?_⟩
    have hvH : Matrix.vecMul (Matrix.vecMul v G) H = v := by
      simp [Matrix.vecMul_vecMul, hGH]
    rcases hv.2 with h1 | h1
    · left
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h (Matrix.vecMul v G) 1).2
        (by rw [hvH]; simpa using h1)
      simpa using this
    · right
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h (Matrix.vecMul v G) (-1)).2
        (by rw [hvH]; simpa using h1)
      simpa using this
  · simp [Matrix.vecMul_vecMul, hHG]
  · simp [Matrix.vecMul_vecMul, hGH]
theorem matN_upper_bdmu (N : ℕ) (A B D : ℤ) :
    matN N !![A, B; 0, D] = !![(A : ZMod N), (B : ZMod N); 0, (D : ZMod N)] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [matN]
theorem fixN_shift_bdmu (N : ℕ) [NeZero N] (A B D j : ℤ) :
    fixN N !![A, B + j * (A - D); 0, D] = fixN N !![A, B; 0, D] := by
  refine fixN_conj_bdmu N _ _ !![1, (j : ZMod N); 0, 1] !![1, -(j : ZMod N); 0, 1] ?_ ?_ ?_
  · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
  · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
  · rw [matN_upper_bdmu, matN_upper_bdmu]
    simp [Matrix.mul_fin_two]
    ring
theorem periodic_mul_add_bdmu (f : ℕ → ℚ) (L : ℕ) (hL : ∀ n, f (n + L) = f n) (m x : ℕ) :
    f (m * L + x) = f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : (m + 1) * L + x = (m * L + x) + L := by ring
    rw [this, hL, ih]
theorem sum_range_mul_periodic_bdmu (f : ℕ → ℚ) (L : ℕ) (hL : ∀ n, f (n + L) = f n) (k : ℕ) :
    ∑ b ∈ Finset.range (k * L), f b = k * ∑ b ∈ Finset.range L, f b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [periodic_mul_add_bdmu f L hL]; push_cast; ring
theorem sum_range_periodic_bdmu (f : ℕ → ℚ) (L N : ℕ) (hL : ∀ n, f (n + L) = f n)
    (hN : ∀ n, f (n + N) = f n) :
    (∑ b ∈ Finset.range L, f b) * N = L * ∑ b ∈ Finset.range N, f b := by
  have h1 := sum_range_mul_periodic_bdmu f L hL N
  have h2 := sum_range_mul_periodic_bdmu f N hN L
  rw [mul_comm N L] at h1
  rw [h1] at h2
  linarith
theorem sum_range_zmod_bdmu (N : ℕ) [NeZero N] (H : ZMod N → ℚ) :
    ∑ b ∈ Finset.range N, H (b : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_nbij' (fun b => (b : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro b hb; simp at hb; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  · intro x _; simp
  · intro _ _; rfl
theorem sum_scaled_bdmu (N : ℕ) [NeZero N] (s : ℕ) (hs : IsUnit ((s : ℕ) : ZMod N)) (F : ℤ → ℚ)
    (hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) → F b = F b') :
    ∑ b ∈ Finset.range N, F ((s : ℤ) * b) = ∑ b ∈ Finset.range N, F b := by
  let G : ZMod N → ℚ := fun x => F (x.val : ℤ)
  have hG : ∀ b : ℤ, F b = G (b : ZMod N) := by
    intro b; apply hF; simp
  obtain ⟨u, hu⟩ := hs
  have e1 : ∀ b : ℕ, F ((s : ℤ) * b) = G ((u : ZMod N) * (b : ZMod N)) := by
    intro b; rw [hG]; simp [← hu]
  have e2 : ∀ b : ℕ, F (b : ℤ) = G (b : ZMod N) := fun b => by rw [hG]; simp
  simp only [e1, e2]
  rw [sum_range_zmod_bdmu N (fun x => G (u * x)), sum_range_zmod_bdmu N G]
  exact Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x => rfl)
theorem fixN_upper_smul_bdmu (N : ℕ) [NeZero N] (s a b d : ℤ) :
    fixN N (s • !![a, b; 0, d]) = fixN N !![s * a, s * b; 0, s * d] := by
  congr 1
  ext i k; fin_cases i <;> fin_cases k <;> simp
theorem fixN_le_bdmu (N : ℕ) [NeZero N] (M : Mat2) : fixN N M ≤ N ^ 2 := by
  unfold fixN
  refine (Nat.div_le_self _ _).trans ?_
  calc _ ≤ (Finset.univ : Finset (PVec N)).card := Finset.card_filter_le _ _
    _ = N ^ 2 := by simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundMuAux2
section
noncomputable section
namespace RamanujanPeterssonGeneral
open Finset
section
variable {N : ℕ} [NeZero N]
theorem cnt_periodic_bdmu (P : ℕ → Prop) [DecidablePred P] (g : ℕ) (hg : g ∣ N)
    (hper : ∀ n, P (n + g) ↔ P n) :
    ∑ x : ZMod N, (if P x.val then (1 : ℚ) else 0) =
      ((N / g : ℕ) : ℚ) * ∑ k ∈ Finset.range g, (if P k then (1 : ℚ) else 0) := by
  have hN := NeZero.ne N
  obtain ⟨t, ht⟩ := hg
  have htN : N / g = t := by
    have : g ≠ 0 := by rintro rfl; simp at ht; exact hN ht
    rw [ht]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero this)
  rw [← sum_range_zmod_bdmu N (fun x => if P x.val then (1 : ℚ) else 0)]
  have h1 : ∑ b ∈ Finset.range N, (if P (b : ZMod N).val then (1 : ℚ) else 0) =
      ∑ b ∈ Finset.range N, (if P b then (1 : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hb)]
  rw [h1, htN, ht, mul_comm g t]
  exact sum_range_mul_periodic_bdmu (fun k => if P k then (1 : ℚ) else 0) g
    (fun n => by simp only [hper]) t
theorem cnt_dvd_bdmu (m : ℕ) (hm : m ∣ N) :
    ∑ x : ZMod N, (if m ∣ x.val then (1 : ℚ) else 0) = ((N / m : ℕ) : ℚ) := by
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [cnt_periodic_bdmu (fun k => m ∣ k) m hm (fun n => by simp)]
  have : ∑ k ∈ Finset.range m, (if m ∣ k then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_boole]
    have : Finset.filter (fun k => m ∣ k) (Finset.range m) = {0} := by
      ext k; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hm0, dvd_zero _⟩
    rw [this]; simp
  rw [this, mul_one]
theorem cnt_coprime_bdmu (g : ℕ) (hg : g ∣ N) :
    ∑ x : ZMod N, (if Nat.Coprime g x.val then (1 : ℚ) else 0) =
      ((N / g : ℕ) : ℚ) * (g.totient : ℚ) := by
  rw [cnt_periodic_bdmu (fun k => Nat.Coprime g k) g hg (fun n => by simp [Nat.coprime_add_self_right])]
  congr 1
  rw [Finset.sum_boole, Nat.totient]
theorem gcd_pos_bdmu (x : ZMod N) : 0 < N.gcd x.val :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne N))
theorem ideal_bdmu (x : ZMod N) : ∃ s m : ZMod N,
    ((N.gcd x.val : ℕ) : ZMod N) = x * s ∧ x = ((N.gcd x.val : ℕ) : ZMod N) * m := by
  refine ⟨((Nat.gcdB N x.val : ℤ) : ZMod N), ((x.val / N.gcd x.val : ℕ) : ZMod N), ?_, ?_⟩
  · have h := Nat.gcd_eq_gcd_ab N x.val
    have := congrArg (Int.cast : ℤ → ZMod N) h
    push_cast at this
    simpa using this
  · have h : x.val = N.gcd x.val * (x.val / N.gcd x.val) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val x, h]
    push_cast; rfl
theorem mul_eq_zero_iff_bdmu (b x : ZMod N) : b * x = 0 ↔ (N / N.gcd x.val) ∣ b.val := by
  obtain ⟨s, m, h1, h2⟩ := ideal_bdmu x
  set g := N.gcd x.val with hg
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := gcd_pos_bdmu x
  have e1 : b * x = 0 ↔ b * (g : ZMod N) = 0 := by
    constructor
    · intro h; rw [h1, ← mul_assoc, h]; simp
    · intro h
      have : b * x = (b * g) * m := by rw [mul_assoc, ← h2]
      rw [this, h]; simp
  have e2 : b * (g : ZMod N) = 0 ↔ (N / g) ∣ b.val := by
    have : b * (g : ZMod N) = ((g * b.val : ℕ) : ZMod N) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [this, ZMod.natCast_eq_zero_iff]
    have := Nat.mul_dvd_mul_iff_left (a := g) (b := N / g) (c := b.val) hg0
    rwa [Nat.mul_div_cancel' hgN] at this
  rw [e1, e2]
theorem solvable_bdmu (x c : ZMod N) : (∃ b, b * x = c) ↔ N.gcd x.val ∣ c.val := by
  obtain ⟨s, m, h1, h2⟩ := ideal_bdmu x
  set g := N.gcd x.val with hg
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  constructor
  · rintro ⟨b, rfl⟩
    have : b * x = ((g * (b * m).val : ℕ) : ZMod N) := by
      push_cast; rw [ZMod.natCast_zmod_val]
      conv_lhs => rw [h2]
      ring
    rw [this, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hgN).2 (dvd_mul_right _ _)
  · rintro ⟨t, ht⟩
    refine ⟨(t : ZMod N) * s, ?_⟩
    have : c = (c.val : ZMod N) := (ZMod.natCast_zmod_val c).symm
    rw [this, ht]; push_cast
    rw [h1]; ring
theorem cnt_sol_bdmu (x c : ZMod N) :
    ∑ b : ZMod N, (if b * x = c then (1 : ℚ) else 0) =
      if N.gcd x.val ∣ c.val then (N.gcd x.val : ℚ) else 0 := by
  have hg0 : 0 < N.gcd x.val := gcd_pos_bdmu x
  have hgN : N.gcd x.val ∣ N := Nat.gcd_dvd_left _ _
  split_ifs with h
  · obtain ⟨b0, hb0⟩ := (solvable_bdmu x c).2 h
    have : ∑ b : ZMod N, (if b * x = c then (1 : ℚ) else 0) =
        ∑ b : ZMod N, (if b * x = 0 then (1 : ℚ) else 0) := by
      refine Fintype.sum_equiv (Equiv.subRight b0) _ _ fun b => ?_
      simp only [Equiv.subRight_apply, sub_mul, hb0]
      simp [sub_eq_zero]
    rw [this]
    simp only [mul_eq_zero_iff_bdmu]
    rw [cnt_dvd_bdmu _ (Nat.div_dvd_of_dvd hgN), Nat.div_div_self hgN (NeZero.ne N)]
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    intro hb
    exact h ((solvable_bdmu x c).1 ⟨b, hb⟩)
theorem nsmul_val_bdmu (n : ℕ) (x : ZMod N) : n • x = 0 ↔ N ∣ n * x.val := by
  rw [nsmul_eq_mul]
  have : (n : ZMod N) * x = ((n * x.val : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.natCast_eq_zero_iff]
theorem nsmul_vec_zero_bdmu (n : ℕ) (v : Fin 2 → ZMod N) :
    n • v = 0 ↔ n • v 0 = 0 ∧ n • v 1 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
theorem prim_iff_bdmu (v : Fin 2 → ZMod N) :
    addOrderOf v = N ↔ Nat.Coprime (N.gcd (v 0).val) (v 1).val := by
  set g0 := N.gcd (v 0).val with hg0
  have hg0N : g0 ∣ N := Nat.gcd_dvd_left _ _
  have hg0x : g0 ∣ (v 0).val := Nat.gcd_dvd_right _ _
  have hN0 := NeZero.ne N
  constructor
  · intro hv
    set e := Nat.gcd g0 (v 1).val with he
    have heg : e ∣ g0 := Nat.gcd_dvd_left _ _
    have hex1 : e ∣ (v 1).val := Nat.gcd_dvd_right _ _
    have heN : e ∣ N := heg.trans hg0N
    have hex0 : e ∣ (v 0).val := heg.trans hg0x
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos heN (Nat.pos_of_ne_zero hN0)
    have key : ∀ x : ZMod N, e ∣ x.val → (N / e) • x = 0 := by
      intro x ⟨t, ht⟩
      rw [nsmul_val_bdmu, ht, ← mul_assoc, Nat.div_mul_cancel heN]
      exact dvd_mul_right _ _
    have h0 : (N / e) • v = 0 := (nsmul_vec_zero_bdmu _ _).2 ⟨key _ hex0, key _ hex1⟩
    have hd : addOrderOf v ∣ N / e := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hv] at hd
    have hpos : 0 < N / e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) heN) he0
    have : N / e = N := Nat.le_antisymm (Nat.div_le_self _ _) (Nat.le_of_dvd hpos hd)
    rcases Nat.div_eq_self.1 this with h | h
    · exact absurd h hN0
    · exact h
  · intro hc
    have hN : N • v = 0 := by
      rw [nsmul_vec_zero_bdmu]
      constructor <;> simp [nsmul_val_bdmu]
    refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hN) ?_
    set o := addOrderOf v
    have ho : o • v = 0 := addOrderOf_nsmul_eq_zero v
    rw [nsmul_vec_zero_bdmu, nsmul_val_bdmu, nsmul_val_bdmu] at ho
    obtain ⟨ho0, ho1⟩ := ho
    have hb1 := Nat.gcd_eq_gcd_ab g0 (v 1).val
    have hb2 := Nat.gcd_eq_gcd_ab N (v 0).val
    rw [hc] at hb1
    rw [← hg0] at hb2
    have : (N : ℤ) ∣ (o : ℤ) := by
      have e : (o : ℤ) = N * (o * Nat.gcdA N (v 0).val * Nat.gcdA g0 (v 1).val) +
          ((o * (v 0).val : ℕ) : ℤ) * (Nat.gcdB N (v 0).val * Nat.gcdA g0 (v 1).val) +
          ((o * (v 1).val : ℕ) : ℤ) * Nat.gcdB g0 (v 1).val := by
        push_cast
        calc (o : ℤ) = o * (1 : ℕ) := by simp
          _ = _ := by rw [hb1, hb2]; push_cast; ring
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (by exact_mod_cast ho0) _))
        (Dvd.dvd.mul_right (by exact_mod_cast ho1) _)
    exact_mod_cast this
theorem cnt_gcd_bdmu (g : ℕ) (hg : g ∣ N) :
    (Finset.univ.filter (fun x : ZMod N => N.gcd x.val = g)).card = (N / g).totient := by
  have hN := NeZero.ne N
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hN)
  have h := IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod N) (d := N / g)
    (by rw [ZMod.card]; exact Nat.div_dvd_of_dvd hg)
  rw [← h]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  have hx : addOrderOf x = N / N.gcd x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.addOrderOf_coe _ hN
  rw [hx]
  have hgx : N.gcd x.val ∣ N := Nat.gcd_dvd_left _ _
  constructor
  · rintro rfl; rfl
  · intro h2
    have := congrArg (fun m => N / m) h2
    simpa [Nat.div_div_self hgx hN, Nat.div_div_self hg hN] using this
theorem sum_gcd_fiber_bdmu (F : ℕ → ℚ) :
    ∑ x : ZMod N, F (N.gcd x.val) = ∑ g ∈ N.divisors, ((N / g).totient : ℚ) * F g := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := N.divisors)
    (g := fun x : ZMod N => N.gcd x.val) (f := fun x => F (N.gcd x.val))]
  · refine Finset.sum_congr rfl fun g hg => ?_
    have hgN : g ∣ N := Nat.dvd_of_mem_divisors hg
    rw [Finset.sum_congr rfl (g := fun _ => F g) (fun x hx => by rw [(mem_filter.1 hx).2]),
      Finset.sum_const, cnt_gcd_bdmu g hgN]
    simp
  · intro x _
    simp [Nat.mem_divisors, NeZero.ne N, Nat.gcd_dvd_left]
def Tcnt_bdmu (N : ℕ) [NeZero N] (a d : ZMod N) : ℚ :=
  ∑ x0 : ZMod N, ∑ x1 : ZMod N, ∑ b : ZMod N,
    if (Nat.Coprime (N.gcd x0.val) x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0
theorem inner_bdmu (a d x0 : ZMod N) :
    ∑ x1 : ZMod N, ∑ b : ZMod N,
      (if (Nat.Coprime (N.gcd x0.val) x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0) =
    (if a * x0 = 0 then (1 : ℚ) else 0) * (if N.gcd x0.val ∣ d.val then (1 : ℚ) else 0) *
      (N * (N.gcd x0.val).totient) := by
  set g := N.gcd x0.val with hg
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := gcd_pos_bdmu x0
  have step1 : ∀ x1 : ZMod N, ∑ b : ZMod N,
      (if (Nat.Coprime g x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0) =
      (if Nat.Coprime g x1.val then (1 : ℚ) else 0) * (if a * x0 = 0 then (1 : ℚ) else 0) *
        (if g ∣ d.val then (g : ℚ) else 0) := by
    intro x1
    have : ∑ b : ZMod N,
      (if (Nat.Coprime g x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0) =
      (if Nat.Coprime g x1.val then (1 : ℚ) else 0) * (if a * x0 = 0 then (1 : ℚ) else 0) *
        ∑ b : ZMod N, (if b * x0 = d * x1 then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp_all
    rw [this, cnt_sol_bdmu, ← hg]
    by_cases hc : Nat.Coprime g x1.val
    · have : g ∣ (d * x1).val ↔ g ∣ d.val := by
        rw [ZMod.val_mul, Nat.dvd_mod_iff hgN]
        exact ⟨fun h => hc.dvd_of_dvd_mul_right h, fun h => h.mul_right _⟩
      simp only [this]
    · simp [hc]
  simp only [step1]
  rw [← Finset.sum_mul, ← Finset.sum_mul, cnt_coprime_bdmu g hgN]
  have hq : ((N / g : ℕ) : ℚ) * g = N := by
    exact_mod_cast Nat.div_mul_cancel hgN
  split_ifs <;> simp <;> nlinarith [hq]
theorem Tcnt_formula_bdmu (a d : ZMod N) :
    Tcnt_bdmu N a d = N * ∑ g ∈ N.divisors, ((N / g).totient : ℚ) * (g.totient : ℚ) *
      ((if (N / g) ∣ a.val then (1 : ℚ) else 0) * (if g ∣ d.val then (1 : ℚ) else 0)) := by
  unfold Tcnt_bdmu
  simp only [inner_bdmu]
  simp only [mul_eq_zero_iff_bdmu]
  rw [sum_gcd_fiber_bdmu (N := N) (fun g => (if (N / g) ∣ a.val then (1 : ℚ) else 0) *
    (if g ∣ d.val then (1 : ℚ) else 0) * (N * g.totient)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => by ring
theorem Tcnt_symm_bdmu (a d : ZMod N) : Tcnt_bdmu N a d = Tcnt_bdmu N d a := by
  rw [Tcnt_formula_bdmu, Tcnt_formula_bdmu]
  congr 1
  rw [← Nat.sum_div_divisors N]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgN : g ∣ N := Nat.dvd_of_mem_divisors hg
  rw [Nat.div_div_self hgN (NeZero.ne N)]
  ring
end
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundMuAux3
section
noncomputable section
namespace RamanujanPeterssonGeneral
open Finset RamanujanPetersson
section
variable {N : ℕ} [NeZero N]
theorem rowAct_upper_iff_bdmu (A B D : ℤ) (v : PVec N) (c : ZMod N) :
    rowAct N v !![A, B; 0, D] = c • v ↔
      ((A : ZMod N) - c) * v 0 = 0 ∧ (B : ZMod N) * v 0 + ((D : ZMod N) - c) * v 1 = 0 := by
  unfold rowAct
  rw [matN_upper_bdmu]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; linear_combination h0
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; linear_combination h1
def Ecnt_bdmu (N : ℕ) [NeZero N] (M : Mat2) (c : ZMod N) : ℚ :=
  ∑ v : PVec N, if addOrderOf v = N ∧ rowAct N v M = c • v then (1 : ℚ) else 0
theorem ne_neg_bdmu (hN : 3 ≤ N) (v : PVec N) (hv : addOrderOf v = N) : v ≠ -v := by
  intro h
  have h2 : 2 • v = 0 := by rw [two_nsmul]; nth_rewrite 1 [h]; simp
  have := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
theorem two_fixN_bdmu (hN : 3 ≤ N) (M : Mat2) :
    2 * (fixN N M : ℚ) = Ecnt_bdmu N M 1 + Ecnt_bdmu N M (-1) := by
  classical
  set S : Finset (PVec N) := univ.filter
    (fun v => addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)) with hS
  have hfix : fixN N M = S.card / 2 := by
    unfold fixN; rw [hS]
  have hsum : Ecnt_bdmu N M 1 + Ecnt_bdmu N M (-1) = (S.card : ℚ) := by
    unfold Ecnt_bdmu
    rw [← Finset.sum_add_distrib, hS, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : addOrderOf v = N
    · by_cases h1 : rowAct N v M = v
      · have h2 : ¬ rowAct N v M = -v := fun h2 => ne_neg_bdmu hN v hv (h1.symm.trans h2)
        simp [hv, h1, h2, ne_neg_bdmu hN v hv]
      · by_cases h2 : rowAct N v M = -v <;> simp [hv, h1, h2, ne_neg_bdmu hN v hv, (ne_neg_bdmu hN v hv).symm]
    · simp [hv]
  have heven : Even S.card := by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have : ∑ v ∈ S, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun v _ => -v) (fun v _ => by decide) ?_ ?_ ?_
      · intro v hv _
        have := ne_neg_bdmu hN v (mem_filter.1 hv).2.1
        exact fun h => this h.symm
      · intro v hv
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
        · rw [addOrderOf_neg]; exact h1
        · unfold rowAct at h2 ⊢
          rcases h2 with h | h
          · left; rw [Matrix.neg_vecMul, h]
          · right; rw [Matrix.neg_vecMul, h]
      · intro v _; simp
    simpa using this
  rw [hfix, hsum]
  have := Nat.two_mul_div_two_of_even heven
  exact_mod_cast this
theorem sum_pvec_bdmu (F : PVec N → ℚ) : ∑ v : PVec N, F v = ∑ x0 : ZMod N, ∑ x1 : ZMod N, F ![x0, x1] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => ZMod N) _ _ fun v => ?_
  congr 1
  ext i; fin_cases i <;> simp [piFinTwoEquiv]
theorem Pcnt_eq_bdmu (a d : ZMod N) :
    ∑ β : ZMod N, ∑ v : PVec N,
      (if addOrderOf v = N ∧ a * v 0 = 0 ∧ β * v 0 + d * v 1 = 0 then (1 : ℚ) else 0) =
    Tcnt_bdmu N a d := by
  rw [Finset.sum_comm, sum_pvec_bdmu]
  unfold Tcnt_bdmu
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun β => ?_
  simp only [Equiv.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, prim_iff_bdmu]
  have : (-β) * x0 = d * x1 ↔ β * x0 + d * x1 = 0 := by
    constructor <;> intro h <;> linear_combination (-1 : ZMod N) * h
  simp only [this]
theorem sum_range_Ecnt_bdmu (A D : ℤ) (c : ZMod N) :
    ∑ b ∈ Finset.range N, Ecnt_bdmu N !![A, (b : ℤ); 0, D] c =
      Tcnt_bdmu N ((A : ZMod N) - c) ((D : ZMod N) - c) := by
  rw [← Pcnt_eq_bdmu, ← sum_range_zmod_bdmu N (fun β => ∑ v : PVec N,
    if addOrderOf v = N ∧ ((A : ZMod N) - c) * v 0 = 0 ∧ β * v 0 + ((D : ZMod N) - c) * v 1 = 0
      then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold Ecnt_bdmu
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [rowAct_upper_iff_bdmu]
  simp
theorem sum_fixN_upper_symm_bdmu (hN : 3 ≤ N) (A D : ℤ) :
    ∑ b ∈ Finset.range N, (fixN N !![A, (b : ℤ); 0, D] : ℚ) =
      ∑ b ∈ Finset.range N, (fixN N !![D, (b : ℤ); 0, A] : ℚ) := by
  have key : ∀ A D : ℤ, 2 * ∑ b ∈ Finset.range N, (fixN N !![A, (b : ℤ); 0, D] : ℚ) =
      Tcnt_bdmu N ((A : ZMod N) - 1) ((D : ZMod N) - 1) +
        Tcnt_bdmu N ((A : ZMod N) - (-1)) ((D : ZMod N) - (-1)) := by
    intro A D
    rw [Finset.mul_sum]
    simp only [two_fixN_bdmu hN, Finset.sum_add_distrib, sum_range_Ecnt_bdmu]
  have h := key A D
  have h' := key D A
  rw [Tcnt_symm_bdmu, Tcnt_symm_bdmu (a := ((A : ZMod N) - (-1)))] at h
  linarith
end
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundMu
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def muN (N : ℕ) [NeZero N] (A D : ℤ) : ℚ :=
  (∑ b ∈ Finset.range N, (fixN N !![A, (b : ℤ); 0, D] : ℚ)) / N
theorem fixN_congr (N : ℕ) [NeZero N] {M M' : Mat2} (h : matN N M = matN N M') :
    fixN N M = fixN N M' := fixN_congr_bdmu N h
theorem fixN_shift (N : ℕ) [NeZero N] (A B D j : ℤ) :
    fixN N !![A, B + j * (A - D); 0, D] = fixN N !![A, B; 0, D] := fixN_shift_bdmu N A B D j
theorem sum_fixN_range (N : ℕ) [NeZero N] (hN : 3 ≤ N) (s a d : ℕ) (hs : IsUnit ((s : ℕ) : ZMod N))
    (hda : d ≤ a) :
    ∑ b ∈ Finset.range (a - d), (fixN N ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℚ) =
      ((a : ℚ) - d) * muN N ((s : ℤ) * a) ((s : ℤ) * d) := by
  set A : ℤ := (s : ℤ) * a
  set D : ℤ := (s : ℤ) * d
  let F : ℤ → ℚ := fun B => (fixN N !![A, B; 0, D] : ℚ)
  have hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) → F b = F b' := by
    intro b b' h
    simp only [F]
    rw [fixN_congr_bdmu N (M' := !![A, b'; 0, D])]
    rw [matN_upper_bdmu, matN_upper_bdmu, h]
  have e : ∀ b : ℕ, (fixN N ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℚ) = F ((s : ℤ) * b) := by
    intro b; simp only [F, fixN_upper_smul_bdmu]; rfl
  simp only [e]
  have hN : ∀ n : ℕ, F ((s : ℤ) * ((n + N : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n; apply hF; push_cast; simp
  have hL : ∀ n : ℕ, F ((s : ℤ) * ((n + (a - d) : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n
    have : (s : ℤ) * ((n + (a - d) : ℕ) : ℤ) = (s : ℤ) * n + 1 * (A - D) := by
      push_cast [Nat.cast_sub hda]; simp only [A, D]; ring
    simp only [F]; rw [this]
    exact_mod_cast fixN_shift_bdmu N A ((s : ℤ) * n) D 1
  have hp := sum_range_periodic_bdmu (fun n : ℕ => F ((s : ℤ) * n)) (a - d) N hL hN
  have hNpos : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold muN
  rw [← sum_scaled_bdmu N s hs F hF] at *
  simp only [F] at *
  rw [Nat.cast_sub hda] at hp
  field_simp
  linarith
theorem muN_nonneg_le (N : ℕ) [NeZero N] (A D : ℤ) : 0 ≤ muN N A D ∧ muN N A D ≤ (N : ℚ) ^ 2 := by
  unfold muN
  have hN : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  constructor
  · positivity
  · rw [div_le_iff₀ hN]
    calc _ ≤ ∑ b ∈ Finset.range N, ((N : ℚ) ^ 2) :=
          Finset.sum_le_sum fun b _ => by exact_mod_cast fixN_le_bdmu N _
      _ = _ := by simp; ring
theorem muN_symm (N : ℕ) [NeZero N] (hN : 3 ≤ N) (A D : ℤ) : muN N A D = muN N D A := by
  unfold muN
  rw [sum_fixN_upper_symm_bdmu hN]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux9
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
open Classical in
theorem count_k_bdtr (N : ℕ) [NeZero N] (M : Mat2) (k : ZMod N) :
    (∑ x : PVec N, if addOrderOf x = N then
        ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
          (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0)) else 0) =
      (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = v} : ℂ) +
      (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = -v} : ℂ) := by
  have e1 : ∀ x : PVec N, (sigB_bdtr N k x = rowAct N x M) ↔
      rowAct N x (M * TnB_bdtr k.val) = x := by
    intro x
    rw [rowAct_mul, eq_comm, eq_sig_iff_bdtr]
  have e2 : ∀ x : PVec N, (-sigB_bdtr N k x = rowAct N x M) ↔
      rowAct N x (M * TnB_bdtr k.val) = -x := by
    intro x
    rw [rowAct_mul, eq_comm, ← sigB_neg_bdtr, eq_sig_iff_bdtr]
  simp only [e1, e2]
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : addOrderOf x = N <;> simp [h]
open Classical in
theorem sum_proj_push_bdtr (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    ∑ z : PVec N, pushB_bdtr N M (projB_bdtr N (Pi.single z 1)) z =
      (1 / (N : ℂ)) * ∑ k : ZMod N, (fixN N (M * TnB_bdtr k.val) : ℂ) := by
  simp only [pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ F : PVec N → PVec N → ℂ,
      ∑ z : PVec N, ∑ x ∈ Finset.univ.filter (fun x => rowAct N x M = z), F z x =
        ∑ x : PVec N, F (rowAct N x M) x := by
    intro F
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [h1 (fun z x => projB_bdtr N (Pi.single z 1) x)]
  simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  have h2 : ∀ x : PVec N, (if addOrderOf x = N then (1 / (2 * (N : ℂ))) * ∑ k : ZMod N,
      ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
        (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0)) else 0) =
      ∑ k : ZMod N, (1 / (2 * (N : ℂ))) * (if addOrderOf x = N then
        ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
          (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0)) else 0) := by
    intro x
    by_cases h : addOrderOf x = N
    · simp [h, Finset.mul_sum]
    · simp [h]
  simp only [h2]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, count_k_bdtr]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hk : ∀ k : ZMod N, (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = v} : ℂ) +
      (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = -v} : ℂ) =
      2 * (fixN N (M * TnB_bdtr k.val) : ℂ) := by
    intro k
    have h := two_fixN_bdtr N hN (M * TnB_bdtr k.val)
    exact_mod_cast h.symm
  simp_rw [hk]
  rw [← Finset.mul_sum]
  field_simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux10
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem sum_zmod_range_bdtr (N : ℕ) [NeZero N] (F : ℕ → ℚ) (hF : ∀ r : ZMod N, F r.val = F (r.val)) :
    ∑ r : ZMod N, F r.val = ∑ b ∈ Finset.range N, F b := by
  refine Finset.sum_nbij' (fun r : ZMod N => r.val) (fun b : ℕ => (b : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_range.2 (ZMod.val_lt r)
  · intro b _; exact Finset.mem_univ _
  · intro r _; simp
  · intro b hb; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)
  · intro r _; rfl
theorem sum_fixN_shift_bdtr (N : ℕ) [NeZero N] (A B D : ℕ) (hA : IsUnit (A : ZMod N)) :
    ∑ k : ZMod N, (fixN N (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) : ℚ) =
      N * muN N (A : ℤ) (D : ℤ) := by
  have step1 : ∀ k : ZMod N, (fixN N (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) : ℚ) =
      (fixN N !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ); 0, (D : ℤ)] : ℚ) := by
    intro k
    congr 1
    apply fixN_congr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matN, TnB_bdtr, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_zmod_val] <;> ring
  simp_rw [step1]
  have hbij : Function.Bijective (fun k : ZMod N => (B : ZMod N) - k * A) := by
    apply Finite.injective_iff_bijective.1
    intro k k' h
    simp only [sub_right_inj] at h
    exact (hA.mul_left_inj).1 h
  rw [Fintype.sum_bijective _ hbij (fun k => (fixN N !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ); 0, (D : ℤ)] : ℚ)) (fun r : ZMod N => (fixN N !![(A : ℤ), ((r.val : ℕ) : ℤ); 0, (D : ℤ)] : ℚ)) (fun k => rfl)]
  rw [sum_zmod_range_bdtr N (fun b => (fixN N !![(A : ℤ), ((b : ℕ) : ℤ); 0, (D : ℤ)] : ℚ)) (fun _ => rfl)]
  unfold muN
  have : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTr
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem bdryTr_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    bdryTr N w s m =
      ∑ a ∈ m.divisors, ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
        (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) := by
  classical
  have hcop : (s * m).Coprime N := (ZMod.isUnit_iff_coprime (s * m) N).1 hs
  have hsc : s.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).1
  have hmc : m.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).2
  have hg : ∀ Q ∈ IndT N w, algActN N w (hk (pScal s) * heckeInfty m) Q ∈ IndT N w := by
    intro Q hQ
    rw [algActN_mul N w _ _ Q hQ.1]
    exact IndT_heckeInfty_bdtr N w hw m hm hmc (IndT_pScal_bdtr N w hw s hsc hQ)
  unfold bdryTr
  rw [trace_IndT_bdtr N w _ hg (fB_bdtr N w s m) (fun c hc => rhoB_g_iota_bdtr N w s m hc)]
  have e1 : ∀ z : PVec N, fB_bdtr N w s m (projB_bdtr N (Pi.single z 1)) z =
      ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
        ((s * (m / a) : ℕ) : ℂ) ^ w *
          pushB_bdtr N (MabB_bdtr s a b (m / a)) (projB_bdtr N (Pi.single z 1)) z := by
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
      ∑ z : PVec N, ((s * (m / a) : ℕ) : ℂ) ^ w *
          pushB_bdtr N (MabB_bdtr s a b (m / a)) (projB_bdtr N (Pi.single z 1)) z =
        ((s * (m / a) : ℕ) : ℂ) ^ w * (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) := by
    intro b _
    rw [← Finset.mul_sum, sum_proj_push_bdtr N hN]
    have h := sum_fixN_shift_bdtr N (s * a) (s * b) (s * (m / a)) hA
    have h' : ∑ k : ZMod N, (fixN N (MabB_bdtr s a b (m / a) * TnB_bdtr k.val) : ℂ) =
        (N : ℂ) * (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) h
      push_cast at this
      exact this
    rw [h']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundEpsHyp
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open Finset
private theorem hurwitz_of_neg' (N : ℤ) (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  have : Finset.Icc (1 : ℤ) N = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [this]
private theorem symTrace_neg_pow (a q : ℤ) (n : ℕ) :
    symTrace n (-a) q = (-1) ^ n * symTrace n a q := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n ih1 ih2 =>
    simp only [symTrace, ih1, ih2]; ring
private theorem symTrace_even_neg (a q : ℤ) : symTrace 0 (-a) q = symTrace 0 a q := by
  rw [symTrace_neg_pow]; norm_num
private theorem symTrace_mul_sub (k : ℕ) (a d : ℤ) :
    symTrace k (a + d) (a * d) * (a - d) = a ^ (k + 1) - d ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]; ring
  | more n ih1 ih2 =>
    simp only [symTrace]
    have : (( a + d) * symTrace (n + 1) (a + d) (a * d) - a * d * symTrace n (a + d) (a * d)) * (a - d)
      = (a + d) * (symTrace (n + 1) (a + d) (a * d) * (a - d)) - a * d * (symTrace n (a + d) (a * d) * (a - d)) := by ring
    rw [this, ih1, ih2]; ring
private theorem term_val (n : ℕ) (a d : ℤ) (hd : 0 < d) (hda : d < a) (h : a * d = n) :
    (symTrace 0 (a + d) n : ℚ) *
      (hurwitzExt (4 * n - (a + d) ^ 2) - hurwitz (4 * n - (a + d) ^ 2)) =
      -(1 / 2 : ℚ) * ((a : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
  have hD : 4 * (n : ℤ) - (a + d) ^ 2 = -((a - d) * (a - d)) := by rw [← h]; ring
  have hneg : 4 * (n : ℤ) - (a + d) ^ 2 < 0 := by rw [hD]; nlinarith
  rw [hurwitz_of_neg' _ hneg]
  have hext : hurwitzExt (4 * (n : ℤ) - (a + d) ^ 2) = -((a : ℚ) - d) / 2 := by
    unfold hurwitzExt
    rw [ite_eq_right (by omega), hD, neg_neg, ite_eq_left ⟨a - d, rfl⟩, Int.sqrt_eq]
    push_cast
    rw [abs_of_nonneg (by have : (d : ℚ) < a := by exact_mod_cast hda
                          linarith)]
  rw [hext, ← h]
  have := symTrace_mul_sub 0 a d
  have hq : (symTrace 0 (a + d) (a * d) : ℚ) * ((a : ℚ) - d) = (a : ℚ) ^ 1 - (d : ℚ) ^ 1 := by
    exact_mod_cast this
  push_cast
  linear_combination (-(1 / 2 : ℚ)) * hq
private theorem exists_pair (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (h : (symTrace 0 t n : ℚ) *
      (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) ≠ 0) :
    ∃ a d : ℕ, 0 < d ∧ d < a ∧ a * d = n ∧ (t = a + d ∨ t = -((a : ℤ) + d)) := by
  by_cases h0 : 0 ≤ 4 * (n : ℤ) - t ^ 2
  · exfalso; apply h
    unfold hurwitzExt; rw [ite_eq_left h0]; simp
  rw [hurwitz_of_neg' _ (by omega)] at h
  unfold hurwitzExt at h
  rw [ite_eq_right h0] at h
  by_cases hsq : IsSquare (-(4 * (n : ℤ) - t ^ 2))
  swap
  · exfalso; apply h; rw [ite_eq_right hsq]; simp
  obtain ⟨u, hu⟩ := hsq
  have hs : |t| * |t| - |u| * |u| = 4 * n := by
    rw [abs_mul_abs_self, abs_mul_abs_self]; nlinarith
  have hw : 0 < |u| := by
    rcases (abs_nonneg u).lt_or_eq with h1 | h1
    · exact h1
    · exfalso; rw [← h1] at hs; nlinarith [abs_mul_abs_self t]
  have hst : 0 ≤ |t| := abs_nonneg t
  have hpar : Even (|t| + |u|) := by
    have h2 : Even (|t| * |t| - |u| * |u|) := ⟨2 * n, by rw [hs]; ring⟩
    simp only [Int.even_sub, Int.even_mul] at h2
    rw [Int.even_add]; tauto
  obtain ⟨a', ha'⟩ := hpar
  set d' : ℤ := |t| - a' with hd'
  have hsu : |u| = a' - d' := by omega
  have hprod : a' * d' = n := by nlinarith
  have ha0 : 0 < a' := by omega
  have hd0 : 0 < d' := by
    by_contra hc
    nlinarith
  have hda : d' < a' := by omega
  lift d' to ℕ using hd0.le with d
  lift a' to ℕ using ha0.le with a
  refine ⟨a, d, by exact_mod_cast hd0, by exact_mod_cast hda, by exact_mod_cast hprod, ?_⟩
  have : |t| = (a : ℤ) + d := by omega
  rcases abs_choice t with h1 | h1 <;> [left; right] <;> omega
private theorem F_neg (n : ℕ) (t : ℤ) :
    (symTrace 0 (-t) n : ℚ) *
      (hurwitzExt (4 * n - (-t) ^ 2) - hurwitz (4 * n - (-t) ^ 2)) =
    (symTrace 0 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) := by
  rw [symTrace_even_neg, neg_sq]
private theorem mem_P (n d : ℕ) (hn : 1 ≤ n) (hd : d ∈ n.divisors.filter (fun d => d * d < n)) :
    0 < d ∧ d < n / d ∧ (n / d) * d = n := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
  refine ⟨hd0, ?_, hmul⟩
  by_contra hc
  push Not at hc
  nlinarith
private theorem rhs_eq (n : ℕ) (hn : 1 ≤ n) :
    ((ArithmeticFunction.sigma 1 n : ℚ) - minDivSum 1 n) =
      ∑ d ∈ n.divisors.filter (fun d => d * d < n), (((n / d : ℕ) : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
  have h1 : (ArithmeticFunction.sigma 1 n : ℚ) - minDivSum 1 n =
      ∑ d ∈ n.divisors, ((d : ℚ) ^ 1 - (min d (n / d) : ℕ) ^ 1) := by
    rw [ArithmeticFunction.sigma_apply, minDivSum]; push_cast
    rw [Finset.sum_sub_distrib]
  rw [h1]
  have h2 : ∑ d ∈ n.divisors, ((d : ℚ) ^ 1 - (min d (n / d) : ℕ) ^ 1) =
      ∑ d ∈ n.divisors.filter (fun d => n < d * d), ((d : ℚ) ^ 1 - (min d (n / d) : ℕ) ^ 1) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnd
    simp only [Finset.mem_filter, not_and, not_lt] at hnd
    have hdle := hnd hd
    have hdn := (Nat.mem_divisors.1 hd).1
    have : d ≤ n / d := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hdn (by omega))]; exact hdle
    rw [min_eq_left this]; simp
  rw [h2]
  refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    have hmin : min d (n / d) = n / d := by
      apply min_eq_right
      by_contra hc
      push Not at hc
      nlinarith
    rw [hmin, Nat.div_div_self hdn (by omega)]
theorem sum_hurwitzExt_sub_w0_bdry (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 0 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) =
      -((ArithmeticFunction.sigma 1 n : ℚ) - minDivSum 1 n) := by
  set F : ℤ → ℚ := fun t => (symTrace 0 t n : ℚ) *
    (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) with hF
  set P := n.divisors.filter (fun d => d * d < n) with hP
  set g : ℕ → ℤ := fun d => ((n / d : ℕ) : ℤ) + d with hg
  have hFg : ∀ d ∈ P, F (g d) = -(1 / 2 : ℚ) * (((n / d : ℕ) : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    have := term_val n ((n / d : ℕ) : ℤ) d (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    refine this.trans ?_
    simp only [Int.cast_natCast]
  have hgpos : ∀ d ∈ P, 0 < g d := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    simp only [hg]; positivity
  have hginj : Set.InjOn g P := by
    intro d₁ h₁ d₂ h₂ he
    obtain ⟨a0, a1, a2⟩ := mem_P n d₁ hn h₁
    obtain ⟨b0, b1, b2⟩ := mem_P n d₂ hn h₂
    simp only [hg] at he
    have e1 : (((n / d₁ : ℕ) : ℤ)) * d₁ = ((n / d₂ : ℕ) : ℤ) * d₂ := by exact_mod_cast a2.trans b2.symm
    have l1 : d₁ < n / d₁ := a1
    have l2 : d₂ < n / d₂ := b1
    have : ((d₁ : ℤ) - d₂) * ((d₁ : ℤ) - ((n / d₂ : ℕ) : ℤ)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exfalso
      have : (d₁ : ℤ) = ((n / d₂ : ℕ) : ℤ) := sub_eq_zero.1 h
      have : (n / d₁ : ℕ) = d₂ := by
        have : ((n / d₁ : ℕ) : ℤ) = d₂ := by omega
        exact_mod_cast this
      omega
  have hsub : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t =
      ∑ t ∈ P.image g ∪ P.image (fun d => -g d), F t := by
    symm
    apply Finset.sum_subset
    · intro t ht
      simp only [Finset.mem_union, Finset.mem_image] at ht
      rcases ht with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        have : (n / d) * d = n := h2
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
    · intro t _ ht
      by_contra hne
      obtain ⟨a, d, h0, h1, h2, h3⟩ := exists_pair n hn t hne
      apply ht
      have hdP : d ∈ P := by
        simp only [hP, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨a, by rw [← h2]; ring⟩, by omega⟩, by nlinarith⟩
      have hnd : n / d = a := by
        apply Nat.div_eq_of_eq_mul_left h0; exact h2.symm
      have hnd' : ((n / d : ℕ) : ℤ) = a := by exact_mod_cast hnd
      simp only [Finset.mem_union, Finset.mem_image]
      rcases h3 with h3 | h3
      · left; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
      · right; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
  have hdisj : Disjoint (P.image g) (P.image (fun d => -g d)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨d, hd, rfl⟩ := h1
    obtain ⟨e, he, hee⟩ := h2
    have := hgpos d hd
    have := hgpos e he
    omega
  have hsum : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t = -∑ d ∈ P, (((n / d : ℕ) : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
    rw [hsub, Finset.sum_union hdisj, Finset.sum_image hginj,
      Finset.sum_image (fun x hx y hy h => hginj hx hy (neg_injective h))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have e : F (-g d) = F (g d) := F_neg n (g d)
    show F (g d) + F (-g d) = _
    rw [e, hFg d hd]; ring
  rw [hsum, rhs_eq n hn]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundEps
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem sum_hurwitzExt_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m), hurwitzExt (4 * m - t ^ 2) =
      (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h1 := sum_hurwitz_eq m hm
  have h2 := sum_hurwitzExt_sub_w0_bdry m hm
  have h3 : ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m), hurwitzExt (4 * m - t ^ 2) =
      ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m), hurwitz (4 * m - t ^ 2) +
      ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace 0 t m : ℚ) * (hurwitzExt (4 * m - t ^ 2) - hurwitz (4 * m - t ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [symTrace]
  rw [h3, h1, h2]
  have h4 : ∑ d ∈ m.divisors, ((max d (m / d) : ℕ) : ℚ) + ∑ d ∈ m.divisors, ((min d (m / d) : ℕ) : ℚ) =
      2 * (ArithmeticFunction.sigma 1 m : ℚ) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ d ∈ m.divisors, ((max d (m / d) : ℕ) : ℚ) + ((min d (m / d) : ℕ) : ℚ) =
        (d : ℚ) + ((m / d : ℕ) : ℚ) := by
      intro d _; rw [← Nat.cast_add, max_add_min]; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Nat.sum_div_divisors m (fun d => (d : ℚ)),
      ArithmeticFunction.sigma_apply]
    push_cast; ring
  have h5 : ∑ d ∈ m.divisors, (max (d : ℚ) ((m : ℚ) / d)) = ∑ d ∈ m.divisors, ((max d (m / d) : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    push_cast
    rw [Nat.cast_div hd' (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
  simp only [minDivSum] at *
  push_cast at *
  rw [h5]
  simp only [pow_one] at *
  linarith
theorem epsN_eq (m : ℕ) (hm : 1 ≤ m) : epsN m = -(ArithmeticFunction.sigma 1 m : ℚ) := by
  unfold epsN
  rw [sum_hurwitzExt_eq m hm]
theorem sigma_prime_pow_combo (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 (p ^ n) : ℂ) -
        (if 2 ≤ n then (p : ℂ) * (ArithmeticFunction.sigma 1 (p ^ (n - 2)) : ℂ) else 0) =
      (p : ℂ) ^ n + 1 := by
  have hs : ∀ k : ℕ, (ArithmeticFunction.sigma 1 (p ^ k) : ℂ) = ∑ j ∈ Finset.range (k + 1), (p : ℂ) ^ j := by
    intro k
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    push_cast
    simp
  by_cases h2 : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2, Nat.add_sub_cancel, hs, hs, Finset.sum_range_succ' _ (k + 2),
      Finset.mul_sum, Finset.sum_range_succ _ (k + 1)]
    simp only [pow_succ, pow_zero]
    ring_nf
  · have : n = 1 := by omega
    subst this
    rw [ite_eq_right h2, hs]
    simp [Finset.sum_range_succ]
    ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundNonEll
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem symTrace_mul_sub_bdry (k : ℕ) (a d : ℤ) :
    symTrace k (a + d) (a * d) * (a - d) = a ^ (k + 1) - d ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]; ring
  | more n ih1 ih2 =>
    simp only [symTrace]
    have : (( a + d) * symTrace (n + 1) (a + d) (a * d) - a * d * symTrace n (a + d) (a * d)) * (a - d)
      = (a + d) * (symTrace (n + 1) (a + d) (a * d) * (a - d)) - a * d * (symTrace n (a + d) (a * d) * (a - d)) := by ring
    rw [this, ih1, ih2]; ring
theorem symTrace_diag_bdry (w : ℕ) (e : ℤ) : symTrace w (2 * e) (e * e) = (w + 1) * e ^ w := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n ih1 ih2 =>
    simp only [symTrace, ih1, ih2]; push_cast; ring
private theorem hyp_term_bdry (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m d : ℕ)
    (hs : IsUnit ((s : ℕ) : ZMod N)) (hd : d ∈ m.divisors.filter (fun d => d * d < m)) :
    (symTrace w ((m / d + d : ℕ) : ℤ) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
        (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
  obtain ⟨hdm, hlt⟩ := Finset.mem_filter.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdm) (Nat.pos_of_ne_zero (Nat.mem_divisors.1 hdm).2)
  have hmul : (m / d) * d = m := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdm)
  have hda : d ≤ m / d := by nlinarith
  have h1 := sum_fixN_range N (by omega) s (m / d) d hs hda
  have h1' : ∑ b ∈ Finset.range (m / d - d),
      (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) - d) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
    have := congrArg (fun x : ℚ => (x : ℂ)) h1
    simpa using this
  rw [h1', ← mul_assoc]
  congr 1
  clear h1 h1'
  generalize hA : m / d = A at *
  have h2 := symTrace_mul_sub_bdry w (A : ℤ) (d : ℤ)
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
theorem nonEll_formula (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    nonEll N w s m =
      (s : ℂ) ^ w * scalN N w s m
        - 2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
        - (if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muN N ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)
        + (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0) := by
  have hsu : IsUnit ((s : ℕ) : ZMod N) := by
    have : IsUnit ((s : ZMod N) * (m : ZMod N)) := by simpa using hs
    exact isUnit_of_mul_isUnit_left this
  have hN3 : 3 ≤ N := by omega
  have hm0 : m ≠ 0 := by omega
  unfold nonEll
  rw [bdryTr_eq N hN3 w hw s m hm hs, epsN_eq m hm]
  unfold hypN
  set G : ℕ → ℂ := fun a => ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
    (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) with hG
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
      (symTrace w ((m / d + d : ℕ) : ℤ) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) :=
    Finset.sum_congr rfl fun d hd => hyp_term_bdry N hN w s m d hsu hd
  have key : (s : ℂ) ^ w * ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G d
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G (m / d) =
      -(2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdd := (Finset.mem_filter.1 hd).1
    have hdiv : m / (m / d) = d := Nat.div_div_self (Nat.dvd_of_mem_divisors hdd) hm0
    have hsy := muN_symm N hN3 ((s * d : ℕ) : ℤ) ((s * (m / d) : ℕ) : ℤ)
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
              (muN N ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0) := by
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
private theorem fixN_le_bdry (N : ℕ) [NeZero N] (M : Mat2) : fixN N M ≤ N ^ 2 := by
  unfold fixN
  calc _ ≤ _ := Nat.div_le_self _ _
    _ ≤ Fintype.card (PVec N) := Finset.card_le_univ _
    _ = N ^ 2 := by simp [PVec, ZMod.card]
private theorem norm_muN_le (N : ℕ) [NeZero N] (A D : ℤ) : ‖(muN N A D : ℂ)‖ ≤ (N : ℝ) ^ 2 := by
  obtain ⟨h0, h1⟩ := muN_nonneg_le N A D
  rw [Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast h0)]
  exact_mod_cast h1
theorem nonEll_sub_le (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    ‖nonEll N w s m - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0)‖ ≤
      (s : ℝ) ^ w * (N : ℝ) ^ 2 * (2 * m.divisors.card + w + 2) * Real.sqrt m ^ (w + 1) := by
  rw [nonEll_formula N hN w hw s m hm hs]
  set e : ℝ := Real.sqrt m with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he1 : 1 ≤ e := by rw [he]; exact Real.one_le_sqrt.2 (by exact_mod_cast hm)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) ^ w := by positivity
  set X : ℝ := (s : ℝ) ^ w * (N : ℝ) ^ 2 * e ^ (w + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : ‖(s : ℂ) ^ w * scalN N w s m‖ ≤ (w + 1) * X := by
    unfold scalN
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have hsym : symTrace w ((2 * r : ℕ) : ℤ) (m : ℤ) = ((w : ℤ) + 1) * (r : ℤ) ^ w := by
        rw [hr]; push_cast; exact symTrace_diag_bdry w r
      have hsy : ‖((symTrace w ((2 * r : ℕ) : ℤ) (m : ℤ) : ℤ) : ℂ)‖ = ((w : ℝ) + 1) * (r : ℝ) ^ w := by
        rw [hsym]; push_cast
        rw [norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
          ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hfx : (fixN N (((s * r : ℕ) : ℤ) • (1 : Mat2)) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast fixN_le_bdry N _
      have hr1 : (r : ℝ) ^ w ≤ e ^ (w + 1) := by
        rw [her]; exact (pow_le_pow_right₀ (by rw [← her]; exact he1) (Nat.le_succ w))
      rw [hsy]
      have h6 : ‖(6 : ℂ)‖ = 6 := by simp
      rw [h6, hX]
      have hfx0 : (0 : ℝ) ≤ (fixN N (((s * r : ℕ) : ℤ) • (1 : Mat2)) : ℝ) := by positivity
      have hw1 : (0 : ℝ) ≤ w + 1 := by positivity
      calc (s : ℝ) ^ w * (((w : ℝ) + 1) * (r : ℝ) ^ w / 6 * (fixN N (((s * r : ℕ) : ℤ) • (1 : Mat2)) : ℝ))
          ≤ (s : ℝ) ^ w * (((w : ℝ) + 1) * e ^ (w + 1) / 6 * (N : ℝ) ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hs0 hN2) (pow_nonneg he0 (w + 1))]
    · simp; positivity
  have h2 : ‖2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
      (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
      2 * m.divisors.card * X := by
    have hterm : ∀ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
          (N : ℝ) ^ 2 * e ^ (w + 1) := by
      intro d hd
      have hdm := (Finset.mem_filter.1 hd).2
      have hde : (d : ℝ) ≤ e := by
        rw [he]; apply Real.le_sqrt_of_sq_le; exact_mod_cast (by nlinarith : d ^ 2 ≤ m)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc (d : ℝ) ^ (w + 1) * ‖(muN N _ _ : ℂ)‖ ≤ e ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hde _) (norm_muN_le N _ _) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have hsum := norm_sum_le (m.divisors.filter (fun d => d * d < m))
      (fun d => (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ))
    have hsum2 : ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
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
          (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖
        ≤ 2 * (s : ℝ) ^ w * ((m.divisors.card : ℝ) * ((N : ℝ) ^ 2 * e ^ (w + 1))) := by
          gcongr; exact hsum.trans hsum2
      _ = _ := by rw [hX]; ring
  have h3 : ‖(if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muN N ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)‖ ≤ X := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, hX, her]
      calc (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * ‖(muN N _ _ : ℂ)‖
          ≤ (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (norm_muN_le N _ _) (by positivity)
        _ = _ := by ring
    · simp; positivity
  have hcard : (0 : ℝ) ≤ m.divisors.card := by positivity
  rw [add_sub_cancel_right]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)).trans
    (le_of_eq ?_)
  rw [hX]; ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Bound
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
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
theorem bdryCombo_bound (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖bdryCombo N w p n - (if w = 0 then 2 * (p : ℂ) ^ n else 0)‖ ≤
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
  have hE1 := nonEll_sub_le N hN w hw 1 (p ^ n) (Nat.one_le_pow _ _ hp.pos)
    (by simpa using hunit n)
  rw [Nat.cast_pow, sqrt_pow_eq_radius p hp1, card_divisors_prime_pow' p hp] at hE1
  set E1 := nonEll N w 1 (p ^ n) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ n) : ℂ) else 0)
    with hE1def
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  by_cases h2 : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hE2 := nonEll_sub_le N hN w hw p (p ^ k) (Nat.one_le_pow _ _ hp.pos)
      (by rw [← pow_succ']; exact hunit _)
    rw [Nat.cast_pow, card_divisors_prime_pow' p hp] at hE2
    set E2 := nonEll N w p (p ^ k) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ k) : ℂ) else 0)
      with hE2def
    have key : bdryCombo N w p (k + 2) - (if w = 0 then 2 * (p : ℂ) ^ (k + 2) else 0) =
        E1 - (p : ℂ) * E2 + (if w = 0 then 2 else 0) := by
      unfold bdryCombo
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
    have key : bdryCombo N w p 1 - (if w = 0 then 2 * (p : ℂ) ^ 1 else 0) =
        E1 + (if w = 0 then 2 else 0) := by
      unfold bdryCombo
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
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.HeckeModuleAux
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
lemma pzT_eq (k : ℕ) (hk1 : 1 ≤ k) : pzT k = pzElem k hk1 := by simp [pzT, hk1]
lemma pScal_one : pScal 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal]
lemma HNs_eq_zero (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) (h : ¬ t ^ 2 < 4 * n) :
    HNs N s t n = 0 := by
  have : (4 * (n : ℤ) - t ^ 2) ≤ 0 := by omega
  simp [HNs, Finset.Icc_eq_empty_of_lt (by omega : (4 * (n : ℤ) - t ^ 2) < 1)]
lemma trace_opV_pzT (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) :
    LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * pzT m)) =
      (s : ℂ) ^ w * -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) * (HNs N s t m : ℂ) + nonEll N w s m := by
  rw [pzT_eq m hm1]
  exact trace_opV N hN w hw m hm1 hm s hs1 hs _ (pzElem_supported m hm1) (pzElem_propA m hm1)
    (pzElem_propB m hm1) (pzElem_propC m hm1)
lemma trace_opV_pzT_one (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) :
    LinearMap.trace ℂ (VMod N w) (opV N w (pzT m)) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) * (HNs N 1 t m : ℂ) + nonEll N w 1 m := by
  have := trace_opV_pzT N hN w hw m hm1 hm 1 le_rfl (Nat.coprime_one_left N)
  rw [pScal_one, show hk (1 : Mat2) = 1 from map_one (MonoidAlgebra.of ℚ Mat2), one_mul] at this
  simpa using this
lemma sum_reindex_p (N : ℕ) [NeZero N] (p m P : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (hP : p * m ≤ P)
    (g : ℤ → ℂ) :
    ∑ t ∈ Finset.Icc (-(2 * P : ℤ)) (2 * P),
        g t * (if (p : ℤ) ∣ t then (p : ℂ) * (HNs N p (t / p) m : ℂ) else 0) =
      ∑ t' ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m), g (p * t') * ((p : ℂ) * (HNs N p t' m : ℂ)) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp
  have hPm : (p : ℤ) * m ≤ P := by exact_mod_cast hP
  have hsub : (Finset.Icc (-(2 * m : ℤ)) (2 * m)).image (fun t' => (p : ℤ) * t') ⊆
      Finset.Icc (-(2 * P : ℤ)) (2 * P) := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_Icc] at ht ⊢
    obtain ⟨t', ⟨h1, h2⟩, rfl⟩ := ht
    constructor <;> nlinarith
  rw [← Finset.sum_subset hsub, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hp0 h)]
  · refine Finset.sum_congr rfl fun t' _ => ?_
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hp0]
  · intro t ht hnt
    split_ifs with hd
    · obtain ⟨t', rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hp0, HNs_eq_zero]
      · simp
      · intro hlt
        apply hnt
        simp only [Finset.mem_image, Finset.mem_Icc]
        refine ⟨t', ⟨?_, ?_⟩, rfl⟩
        · by_contra hc; push Not at hc
          have : (2 * (m : ℤ)) < -t' := by omega
          nlinarith
        · by_contra hc; push Not at hc
          nlinarith
    · simp
lemma symTr_eq (w q : ℕ) (t : ℤ) : symTr ((w : ℤ) + 2) q t = symTrace w t q := by
  simp [symTr]
lemma trace_heckeSeq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.trace ℂ (VMod N w)
        (heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n) =
      -∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ) + bdryCombo N w p n := by
  have hpc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have := trace_opV_pzT_one N hN w hw p hp1 hpc
    simp only [heckeSeq, bdryCombo, ellN, symTr_eq, pow_one]
    simp only [show ¬ (2 ≤ 1) by omega, and_false, ite_false, sub_zero]
    simpa using this
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp1
    have e1 := trace_opV_pzT_one N hN w hw (p ^ (k + 2)) (Nat.one_le_pow _ _ hp1)
      (Nat.Coprime.pow_left _ hpc)
    have e2 := trace_opV_pzT N hN w hw (p ^ k) hpk (Nat.Coprime.pow_left _ hpc) p hp1 hpc
    rw [heckeSeq_opV N w hw p hpN (k + 2) (by omega), map_sub, map_smul, e1]
    simp only [Nat.add_sub_cancel]
    rw [e2]
    have hell : ∀ t : ℤ, (ellN N p (k + 2) t : ℂ) = (HNs N 1 t (p ^ (k + 2)) : ℂ) -
        if (p : ℤ) ∣ t then (p : ℂ) * (HNs N p (t / p) (p ^ k) : ℂ) else 0 := by
      intro t
      simp only [ellN, show 2 ≤ k + 2 by omega, and_true, Nat.add_sub_cancel]
      split_ifs <;> push_cast <;> simp
    simp only [hell, mul_sub, Finset.sum_sub_distrib, symTr_eq]
    have hre := sum_reindex_p N p (p ^ k) (p ^ (k + 2)) hp1 hpk (by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (by nlinarith))
      (fun t => (symTrace w t ((p ^ (k + 2) : ℕ) : ℤ) : ℂ))
    simp only [Nat.cast_pow] at hre e1 e2 ⊢
    rw [hre]
    simp only [bdryCombo, show 2 ≤ k + 2 by omega, ite_true, Nat.add_sub_cancel]
    have hs : ∀ t' : ℤ, (symTrace w ((p : ℤ) * t') ((p : ℤ) ^ (k + 2)) : ℂ) =
        (p : ℂ) ^ w * (symTrace w t' ((p : ℤ) ^ k) : ℂ) := by
      intro t'
      have := symTrace_mul_sq w (p : ℤ) t' ((p : ℤ) ^ k)
      rw [show ((p : ℤ) ^ 2 * (p : ℤ) ^ k) = (p : ℤ) ^ (k + 2) by ring] at this
      rw [this]; push_cast; ring
    simp only [hs, Finset.mul_sum, smul_eq_mul]
    have h3 : ∑ x ∈ Finset.Icc (-(2 * (p : ℤ) ^ k)) (2 * (p : ℤ) ^ k),
        (p : ℂ) ^ w * (symTrace w x ((p : ℤ) ^ k) : ℂ) * ((p : ℂ) * (HNs N p x (p ^ k) : ℂ)) =
        (p : ℂ) * ((p : ℂ) ^ w * ∑ x ∈ Finset.Icc (-(2 * (p : ℤ) ^ k)) (2 * (p : ℤ) ^ k),
          (symTrace w x ((p : ℤ) ^ k) : ℂ) * (HNs N p x (p ^ k) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h3]
    ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityHeckeTrace
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
lemma trace_opVParity_pzT
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * pzT m)) =
      (s : ℂ) ^ w *
        -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) *
            HNsParity N w s t m +
        nonEllParity N w s m := by
  rw [pzT_eq m hm1]
  exact trace_opVParity N hN w m hm1 hm s hs1 hs _
    (pzElem_supported m hm1)
    (pzElem_propA m hm1)
    (pzElem_propB m hm1)
    (pzElem_propC m hm1)
lemma trace_opVParity_pzT_one
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (pzT m)) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) *
            HNsParity N w 1 t m +
        nonEllParity N w 1 m := by
  have h := trace_opVParity_pzT N hN w m hm1 hm
    1 le_rfl (Nat.coprime_one_left N)
  rw [pScal_one,
    show hk (1 : Mat2) = 1 from
      map_one (MonoidAlgebra.of ℚ Mat2),
    one_mul] at h
  simpa using h
lemma sum_reindex_p_parity
    (N : ℕ) [NeZero N] (w p m P : ℕ)
    [Fact p.Prime]
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hP : p * m ≤ P)
    (g : ℤ → ℂ) :
    ∑ t ∈ Finset.Icc (-(2 * P : ℤ)) (2 * P),
        g t *
          (if (p : ℤ) ∣ t then
            (p : ℂ) *
              HNsParity N w p (t / p) m
          else 0) =
      ∑ t' ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
        g (p * t') *
          ((p : ℂ) * HNsParity N w p t' m) := by
  have hp0 : (p : ℤ) ≠ 0 := by
    exact_mod_cast (by omega : p ≠ 0)
  have hpos : (0 : ℤ) < p := by
    exact_mod_cast hp
  have hPm : (p : ℤ) * m ≤ P := by
    exact_mod_cast hP
  have hsub :
      (Finset.Icc (-(2 * m : ℤ)) (2 * m)).image
          (fun t' => (p : ℤ) * t') ⊆
        Finset.Icc (-(2 * P : ℤ)) (2 * P) := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_Icc] at ht ⊢
    obtain ⟨t', ⟨h1, h2⟩, rfl⟩ := ht
    constructor <;> nlinarith
  rw [← Finset.sum_subset hsub,
    Finset.sum_image
      (fun a _ b _ h => mul_left_cancel₀ hp0 h)]
  · refine Finset.sum_congr rfl fun t' _ => ?_
    rw [ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ hp0]
  · intro t ht hnt
    split_ifs with hd
    · obtain ⟨t', rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hp0,
        HNsParity_eq_zero]
      · simp
      · by_contra hlt
        push Not at hlt
        apply hnt
        simp only [Finset.mem_image, Finset.mem_Icc]
        refine ⟨t', ⟨?_, ?_⟩, rfl⟩
        · by_contra hc
          push Not at hc
          have : (2 * (m : ℤ)) < -t' := by omega
          nlinarith
        · by_contra hc
          push Not at hc
          nlinarith
    · simp
theorem trace_heckeSeq_parity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.trace ℂ (VModParity N w)
        (heckeSeq (opVParity N w (pzT p))
          (opVParity N w (Dalg p w)) p
          ((w : ℤ) + 2) n) =
      -∑ t ∈ Finset.Icc
          (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
          ellNParity N w p n t +
        bdryComboParity N w p n := by
  have hpc : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have ht :=
      trace_opVParity_pzT_one N hN w p hp1 hpc
    simp only [heckeSeq, bdryComboParity, ellNParity,
      symTr_add_two_eq_symTrace, pow_one]
    simp only [show ¬ (2 ≤ 1) by omega, and_false,
      ite_false, sub_zero]
    simpa using ht
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 :=
      ⟨n - 2, by omega⟩
    have hpj : 1 ≤ p ^ j :=
      Nat.one_le_pow _ _ hp1
    have e1 := trace_opVParity_pzT_one N hN w
      (p ^ (j + 2)) (Nat.one_le_pow _ _ hp1)
      (Nat.Coprime.pow_left _ hpc)
    have e2 := trace_opVParity_pzT N hN w
      (p ^ j) hpj (Nat.Coprime.pow_left _ hpc)
      p hp1 hpc
    rw [heckeSeq_opVParity N w p hpN
      (j + 2) (by omega), map_sub, map_smul, e1]
    simp only [Nat.add_sub_cancel]
    rw [e2]
    have hell : ∀ t : ℤ,
        ellNParity N w p (j + 2) t =
          HNsParity N w 1 t (p ^ (j + 2)) -
            if (p : ℤ) ∣ t then
              (p : ℂ) *
                HNsParity N w p (t / p) (p ^ j)
            else 0 := by
      intro t
      simp only [ellNParity,
        show 2 ≤ j + 2 by omega, and_true,
        Nat.add_sub_cancel]
    simp only [hell, mul_sub, Finset.sum_sub_distrib,
      symTr_add_two_eq_symTrace]
    have hre := sum_reindex_p_parity N w p
      (p ^ j) (p ^ (j + 2)) hp1 hpj
      (by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _
          (by nlinarith))
      (fun t =>
        (symTrace w t
          ((p ^ (j + 2) : ℕ) : ℤ) : ℂ))
    simp only [Nat.cast_pow] at hre e1 e2 ⊢
    rw [hre]
    simp only [bdryComboParity,
      show 2 ≤ j + 2 by omega, ite_true,
      Nat.add_sub_cancel]
    have hs : ∀ t' : ℤ,
        (symTrace w ((p : ℤ) * t')
            ((p : ℤ) ^ (j + 2)) : ℂ) =
          (p : ℂ) ^ w *
            (symTrace w t' ((p : ℤ) ^ j) : ℂ) := by
      intro t'
      have he := symTrace_mul_sq w
        (p : ℤ) t' ((p : ℤ) ^ j)
      rw [show
          (p : ℤ) ^ 2 * (p : ℤ) ^ j =
            (p : ℤ) ^ (j + 2) by ring]
        at he
      rw [he]
      push_cast
      ring
    simp only [hs, Finset.mul_sum, smul_eq_mul]
    have h3 :
        ∑ x ∈ Finset.Icc
            (-(2 * (p : ℤ) ^ j))
            (2 * (p : ℤ) ^ j),
          (p : ℂ) ^ w *
              (symTrace w x ((p : ℤ) ^ j) : ℂ) *
            ((p : ℂ) * HNsParity N w p x (p ^ j)) =
          (p : ℂ) *
            ((p : ℂ) ^ w *
              ∑ x ∈ Finset.Icc
                  (-(2 * (p : ℤ) ^ j))
                  (2 * (p : ℤ) ^ j),
                (symTrace w x ((p : ℤ) ^ j) : ℂ) *
                  HNsParity N w p x (p ^ j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h3]
    ring
end RamanujanPeterssonNebentypus
end
end
