import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VCore
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VToWeierstrass
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VFromWeierstrass

/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (lean/Conjectures/CenterManuscripts/ModelPaddedExistence.lean) at d712b11971
with namespace renamed to avoid duplicate declaration collision with ModelMarkedDegrees. -/

open Conjectures.CenterManuscripts.MpeCoreV1
open Conjectures.CenterManuscripts.MpeToWV1
open Conjectures.CenterManuscripts.MpeFromWV1

private lemma model_padded_existence_main :
    ∀ l (B : List (ℚ × ℚ)) (T : List (Option ℚ)),
      Cpred l → B.Nodup → T.Nodup → (∀ u ∈ B, u ∈ Z l) → (∀ t, t ∈ T ↔ t ∈ Dset l) →
      0 < B.length + T.length → ∃ w p q, ok l B (max 3 (B.length + T.length)) true w p q := by
  classical
  intro l B T hC hB_nodup hT_nodup hB_mem hT_iff _hpos
  rcases hC with ⟨hl_one, hl_deg, hl_nbad⟩
  by_cases hB_empty : B = []
  · subst hB_empty
    have hT_le : T.length ≤ 3 := Dset_card_le_three hl_deg hT_nodup hT_iff
    have hmax : max 3 (([] : List (ℚ × ℚ)).length + T.length) = 3 := by simp; omega
    rw [hmax]
    refine ⟨l, idMap, idMap, hl_one, hl_nbad, hl_deg, iso_refl hl_one.1, fun _ => ?_⟩
    refine ⟨(fun _ h => nomatch h), ?_⟩
    rw [X_idMap]
    have hemp : {u : ℚ × ℚ | u ∈ (∅ : Set (ℚ × ℚ)) ∧ u ∉ ([] : List (ℚ × ℚ))} = ∅ := by
      ext u; simp
    rw [hemp]
  · have hpt : (Z l).Nonempty ∨ (Dset l).Nonempty := by
      cases B with
      | nil => exact (hB_empty rfl).elim
      | cons u0 _ => exact Or.inl ⟨u0, hB_mem u0 List.mem_cons_self⟩
    obtain ⟨E, ce, a, b, pE, qE, hce, hrat_E, hE_one, hE_deg, hdisc, hisoE, hcardE⟩ :=
      to_weierstrass hl_one hl_deg hT_nodup hT_iff hpt
    have hB_pos : 1 ≤ B.length := List.length_pos_iff.mpr hB_empty
    by_cases hN1 : B.length + T.length = 1
    · have hmax : max 3 (B.length + T.length) = 3 := by omega
      rw [hmax]
      have hcard : (X l pE).ncard = (X E qE).ncard + B.length := by omega
      obtain ⟨p', q', hiso', hbal'⟩ :=
        punch_balanced hl_one.1 hE_one.1 (by omega) hisoE hB_nodup hB_mem hcard
      exact ⟨E, p', q', hE_one, not_bad_of_one_deg3 hE_one hE_deg, hE_deg, hiso', fun _ => hbal'⟩
    · by_cases hN2 : B.length + T.length = 2
      · have hmax : max 3 (B.length + T.length) = 3 := by omega
        rw [hmax]
        obtain ⟨S, _, hS_len, hS_mem⟩ :=
          exists_distinct_points_of_iso hl_one.1 hE_one.1 hisoE hB_nodup hB_mem
            (k := 1) (by omega)
        cases S with
        | nil => simp at hS_len
        | cons P1 _ =>
          have hP1 : P1 ∈ Z E := hS_mem P1 List.mem_cons_self
          obtain ⟨w0, p2, q2, hw0_one, hw0_deg, hiso2, hcard2⟩ :=
            weierstrass_to_cubic_m2 hce hE_one hdisc hrat_E hP1
          obtain ⟨hiso_a, hcard_a⟩ := iso_comp hl_one.1 hE_one.1 hw0_one.1 hisoE hiso2
          have hcard : (X l (compMap p2 pE)).ncard = (X w0 (compMap qE q2)).ncard + B.length := by
            omega
          obtain ⟨p', q', hiso', hbal'⟩ :=
            punch_balanced hl_one.1 hw0_one.1 (by omega) hiso_a hB_nodup hB_mem hcard
          exact ⟨w0, p', q', hw0_one, not_bad_of_one_deg3 hw0_one hw0_deg, hw0_deg, hiso',
            fun _ => hbal'⟩
      · have hN3 : 3 ≤ B.length + T.length := by omega
        obtain ⟨S, hS_nodup, hS_len, hS_mem⟩ :=
          exists_distinct_points_of_iso hl_one.1 hE_one.1 hisoE hB_nodup hB_mem
            (k := 2) (by omega)
        cases S with
        | nil => simp at hS_len
        | cons P1 rest =>
          cases rest with
          | nil => simp at hS_len
          | cons P2 _ =>
            have hP1 : P1 ∈ Z E := hS_mem P1 List.mem_cons_self
            have hP2 : P2 ∈ Z E := hS_mem P2 (List.mem_cons_of_mem P1 List.mem_cons_self)
            have hP_ne : P1 ≠ P2 := fun heq =>
              (List.nodup_cons.mp hS_nodup).1 (heq ▸ List.mem_cons_self)
            obtain ⟨w0, p3, q3, hw0_one, hw0_deg, hiso3, hcard3⟩ :=
              weierstrass_to_cubic_m3 hce hE_one hE_deg hdisc hrat_E hP1 hP2 hP_ne
            obtain ⟨hiso_a, hcard_a⟩ := iso_comp hl_one.1 hE_one.1 hw0_one.1 hisoE hiso3
            have hcard_3 : (X l (compMap p3 pE)).ncard + T.length =
                (X w0 (compMap qE q3)).ncard + 3 := by omega
            by_cases hNeq3 : B.length + T.length = 3
            · have hmax : max 3 (B.length + T.length) = 3 := by omega
              rw [hmax]
              have hcard : (X l (compMap p3 pE)).ncard = (X w0 (compMap qE q3)).ncard + B.length := by
                omega
              obtain ⟨p', q', hiso', hbal'⟩ :=
                punch_balanced hl_one.1 hw0_one.1 (by omega) hiso_a hB_nodup hB_mem hcard
              exact ⟨w0, p', q', hw0_one, not_bad_of_one_deg3 hw0_one hw0_deg, hw0_deg, hiso',
                fun _ => hbal'⟩
            · let k : ℕ := B.length + T.length - 3
              have hk_pos : 1 ≤ k := by omega
              obtain ⟨B0, hB0_nodup, hB0_len, hB0_mem⟩ :=
                exists_distinct_points_of_iso hl_one.1 hw0_one.1 hiso_a hB_nodup hB_mem
                  (k := k) (by omega)
              have hB0_ne : B0 ≠ [] := by intro h0; rw [h0] at hB0_len; simp at hB0_len; omega
              obtain ⟨w, p_p, q_p, hw_one, hw_nbad, hw_deg, hiso_p, hcard_p⟩ :=
                puncture_cubic hw0_one hw0_deg hB0_nodup hB0_mem hB0_ne
              obtain ⟨hiso_tot, hcard_tot⟩ := iso_comp hl_one.1 hw0_one.1 hw_one.1 hiso_a hiso_p
              have hcard : (X l (compMap p_p (compMap p3 pE))).ncard =
                  (X w (compMap (compMap qE q3) q_p)).ncard + B.length := by omega
              obtain ⟨p', q', hiso', hbal'⟩ :=
                punch_balanced hl_one.1 hw_one.1 (by omega) hiso_tot hB_nodup hB_mem hcard
              have hmax : max 3 (B.length + T.length) = 3 + B0.length := by omega
              rw [hmax]
              exact ⟨w, p', q', hw_one, hw_nbad, hw_deg, hiso', fun _ => hbal'⟩

theorem Conjectures.CenterManuscripts.PlaneGenusOneModel.vModelPaddedExistence : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let ok := fun l (B : List (ℚ × ℚ)) (n : ℕ) (e : Bool) w p q => one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q ∧ (e = true → balanced l w p q B); ∀ l (B : List (ℚ × ℚ)) (T : List (Option ℚ)), C l → B.Nodup → T.Nodup → (∀ u ∈ B, u ∈ Z l) → (∀ t, t ∈ T ↔ t ∈ D l) → 0 < B.length + T.length → ∃ w p q, ok l B (max 3 (B.length + T.length)) true w p q) :=
  model_padded_existence_main
