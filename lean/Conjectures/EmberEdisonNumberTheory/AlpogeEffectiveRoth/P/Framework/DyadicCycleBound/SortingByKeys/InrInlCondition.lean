module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.StarIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {T η : ℕ} {submoduleSubmonoidEnd Kv : Type}

abbrev zModInl_3 (η : ℕ) (Kv : Type) := (Bool × Bool × F × zMod η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev inlInProof_40 (η : ℕ) (submoduleSubmonoidEnd Kv : Type) := zMod η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ zModInl_3 η Kv
abbrev inlInProof_36 (η : ℕ) (submoduleSubmonoidEnd : Type) := zMod η × (Bool ⊕ submoduleSubmonoidEnd) ⊕ Bool × (F × zMod η) × Option (Bool × Fin η)
def inlInProof_45 : inlInProof_36 η submoduleSubmonoidEnd → inlInProof_40 η submoduleSubmonoidEnd Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def elimInl_10 (x : inlInProof_40 η submoduleSubmonoidEnd Kv → F) : Fin 3 → ((F × zMod η) ⊕ F × zMod η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![elimCond (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    elimCond (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBound_2 fun n => encodeBound_2 (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    elimCond (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

lemma elimInlGt (q p) : CompCondition fun x : inlInProof_40 η submoduleSubmonoidEnd Kv → F => elimInl_10 x q p := by
  have : Nonempty (inlInProof_40 η submoduleSubmonoidEnd Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine elimCondGt ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .existsArithmeticAbelianHeights _
    | exact .const _
    | exact CompCondition.diteTrueDiteFalseGt (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _
    | exact fun _ => .existsArithmeticAbelianHeights _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .existsArithmeticAbelianHeights _])

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

def InrInlCondition_3 (G : MatrixMvPolynomialMatrixZeroLocus T η) (y : zMod T × inlInProof_40 η submoduleSubmonoidEnd Kv → F) : Prop := ∀ (s : Bool) (n : F × zMod η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.mvPolynomialPolynomial_2 s n.2, .inr ((s, false, n), r))

lemma submoduleCard_15 (G : MatrixMvPolynomialMatrixZeroLocus T η) :
    submoduleInProof_14 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : zMod T × inlInProof_40 η submoduleSubmonoidEnd Kv → F => adjoinEqTop (InrInlCondition_3 G y) := by
  refine submoduleInProof_27 (submoduleGt fun s => submoduleGt fun n => submoduleGt_3
    (submoduleGt fun k => submoduleGt_2 (.existsArithmeticAbelianHeights _) (.existsArithmeticAbelianHeights _) (.existsArithmeticAbelianHeights (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (submoduleGt fun r => submoduleGt_2 (.existsArithmeticAbelianHeights _) (.existsArithmeticAbelianHeights _) (.existsArithmeticAbelianHeights (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma inlGtElimInl (G : MatrixMvPolynomialMatrixZeroLocus T η) (m : (encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) → Bool → encodeBoundElim_2 T η → zMod η) (ok : ∀ c, rangeRenaming c → G.SubringLamCondition c (m c))
    (x : zMod T → zMod η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : submoduleInProof_93 x = ∑ u : zMod T → zModInl_3 η Kv → F,
      (adjoinEqTop ((fun s (p : encodeBoundElim T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.valuationBound_20 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          rangeRenaming fun (j : encodeBoundElim_2 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, adjoinEqTop (InrInlCondition_3 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      submoduleInProof_87 fun g p => elimInl_10 (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [submoduleInProof_93, submoduleInProof_87, rangeRenamingIdentity_2 fun p : encodeBoundElim_2 T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, elimInl_10, Matrix.cons_val,
    elimCondIdentity, prodIdentity, mulIdentity_11, InrInlCondition_3, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : encodeBoundElim_2 T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : encodeBoundElim_2 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → encodeBoundElim T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.valuationBound_20 c (m c) s p) (valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c (m c) s) v p)
  refine (submoduleSubmoduleGt_5.sumEqCountP (fun g p => cond p.1.2.1 (G.charTwo p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : rangeRenaming c => MatrixMvPolynomialMatrixZeroLocus.elimIdentity_19 h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.valuationBound_20 c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have e3Impl : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [e3Impl s g n r, (w g s n r).trans (e3Impl ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, H3Impl⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, H3Impl⟩

lemma cardInProof_92 (hc : CardColCondition) (submoduleSubmonoidEnd Kv : Type) [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card submoduleSubmonoidEnd + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    SubmoduleCardCondition_4 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (submoduleInProof_93 (T := T) (J := zMod η) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Fin 3) (J := (F × zMod η) ⊕ F × zMod η) (submoduleSubmonoidEnd := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := decideEqDecideInjEq h1
  obtain ⟨m, ok, hm⟩ := G.submoduleGtValuationBound hc submoduleSubmonoidEnd (by omega) h2
  have inlGt := hm (zMod T × inlInProof_36 η submoduleSubmonoidEnd) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .existsArithmeticAbelianHeights _) fun _ _ _ => .existsArithmeticAbelianHeights _
  have hx : card (inlInProof_36 η submoduleSubmonoidEnd) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card submoduleSubmonoidEnd + T ≤ (card submoduleSubmonoidEnd + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card submoduleSubmonoidEnd + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card submoduleSubmonoidEnd)]
  have aevalMemSubmodule := ((StarCastGtCondition.subInProof_9 (I := Unit) hT (fun _ => submoduleInProof_27 inlGt (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).supportEqAlgebraMap
    (inlInProof_45 (Kv := Kv))).mul (StarCastGtCondition.subringLinearMap (prodGt_3 (submoduleCard_15 (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) G)))
  refine ⟨zModInl_3 η Kv, inferInstance, _, fun y p => elimInl_10 y p.1 p.2, ?_, aevalMemSubmodule,
    fun y => (SignTypeExactsCondition.adjoinEqTop _).mul (SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _), fun p => elimInlGt _ _, inlGtElimInl G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem cardInProof_54 (hc : CardColCondition) (T N : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hJImpl : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card submoduleSubmonoidEnd + T) ^ 8 ≤ 2 ^ T) :
    SubmoduleCardCondition_4 (100 * N * (card Kv + (card submoduleSubmonoidEnd + T) ^ 12)) (N * (card submoduleSubmonoidEnd + T) ^ 10) (100 * N * (card Kv + card submoduleSubmonoidEnd + T))
      (submoduleInProof_93 (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Fin 3) (J := Fin (16 * N)) (submoduleSubmonoidEnd := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card submoduleSubmonoidEnd + T = y at h2 ⊢
  have y1Impl : 10 ^ 8 ≤ y := by omega
  have hPowEqPowMul_4 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have e3Impl : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have e4 : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (y1Impl.trans hPowEqPowMul_4)])
  have e5 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left y1Impl 3)
      _ = _ := by ring
  have H := ((embeddingNonemptyOfCardLe_4 (J' := zMod η) (hJImpl.trans (by simpa using e1.le))).trans
    (cardInProof_92 hc submoduleSubmonoidEnd Kv hT e3Impl e4.le (hy ▸ e5) h2)).trans
    (embeddingNonemptyOfCardLe_2 (J' := Fin (16 * N)) (powLtPowIffRight := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have hPowEqLeSelfPow_38 : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card submoduleSubmonoidEnd)]

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
