module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.ColInl

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ClogLePowClogTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
noncomputable section

lemma valuePos_49 (w : ℕ) : 0 < logLeNatAbs w := pow_pos (Nat.succ_pos _) 3

lemma powLePowLeftSuccLeSuccLe {w w' : ℕ} (e : w ≤ w') : logLeNatAbs w ≤ logLeNatAbs w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma mulBoundInProof_92 (w : ℕ) : logLeNatAbs (2 * w) ≤ 8 * logLeNatAbs w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc logLeNatAbs (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * logLeNatAbs w := by rw [mul_pow, logLeNatAbs]; norm_num

lemma clogLeMul {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self 2 e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {frameInProof : Frame} {T h i : ℕ} {p q : AddBoxData} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma frameInProof_40 (H : HFCondition frameInProof T h i p W N τ u) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) : HFCondition frameInProof T h i q W N τ u :=
  fun Q J submoduleSubmonoidEnd Kv _ _ _ _ a b c d => (H Q J submoduleSubmonoidEnd Kv a b c d).mono e hF

lemma frameInProof_33 (H : XB frameInProof T h i p N τ u) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) : XB frameInProof T h i q N τ u :=
  fun J submoduleSubmonoidEnd Kv _ _ _ b c d => (H J submoduleSubmonoidEnd Kv b c d).mono e hF

lemma frameInProof_27 (H : HFCondition frameInProof T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    HFCondition frameInProof T h i p W' N' τ' u' :=
  fun Q J submoduleSubmonoidEnd Kv _ _ _ _ a' b' c' d' => H Q J submoduleSubmonoidEnd Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma frameInProof_54 (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    HFCondition frameInProof T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hτ hu
  refine Box.subringLinearMap ?_ fun x => SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _
  let := Val.aevalEqZero_2
  have one : submoduleInProof_14 (1002 * (N * b * (k + 1) ^ 2)) (PrImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := submoduleInProof_126 hJImpl hN (by omega)
  exact StarCastGtCondition.detLog (submoduleInProof_27 (submoduleGtProd fun q : Q => submoduleGt_5 one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma frameInProof_38 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : HFCondition frameInProof T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    HFCondition frameInProof T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hτ hvImpl
  have h5 : (card submoduleSubmonoidEnd + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card submoduleSubmonoidEnd + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have isMaximalInProof_12 : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((cardInProof_61 T η Q J submoduleSubmonoidEnd Kv (hJImpl.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ hvImpl)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card submoduleSubmonoidEnd + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ isMaximalInProof_12
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card submoduleSubmonoidEnd + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ isMaximalInProof_12
  · simpa [zMod] using hQ
  · simp [zMod]
  · simp

lemma frameInProof_48 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : HFCondition frameInProof T h i p 3 (16 * N') T u) :
    XB frameInProof T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J submoduleSubmonoidEnd Kv _ _ _ hJImpl hτ hvImpl
  have finrankEqSubmodule : ∀ e ≤ 12, (card submoduleSubmonoidEnd + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have dimInProof : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((cardInProof_55 T N' J submoduleSubmonoidEnd Kv hT (hJImpl.trans hN) h1 ?_).mono (dimInProof _ (finrankEqSubmodule 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) hvImpl)
  · exact (Nat.mul_le_mul_left _ (finrankEqSubmodule 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact dimInProof _ (by simpa using finrankEqSubmodule 1 (by norm_num))

end
end ArithmeticProofFramework.DyadicCycleBound.ClogLePowClogTheory
