import Mathlib
import Conjectures.CenterManuscripts.ModelPaddedExistence.Core
import Conjectures.CenterManuscripts.ModelPaddedExistence.FromWeierstrass
import Conjectures.CenterManuscripts.ModelOpenExistence.RatPlace
import Conjectures.CenterManuscripts.ModelOpenExistence.PointedModel
import Conjectures.CenterManuscripts.ModelOpenExistence.GeneralPuncture

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open Conjectures.CenterManuscripts.ModelPaddedExistenceFromWeierstrass
open Conjectures.CenterManuscripts.ModelOpenExistencePointed
open Conjectures.CenterManuscripts.ModelOpenExistencePuncture

private lemma model_open_existence_main :
    ∀ l (B : List (ℚ × ℚ)),
      one l → (∀ u, ¬ bad l u) → B.Nodup → (∀ u ∈ B, u ∈ Z l ∧ ¬ bad l u) →
      ∃ w p q, ok l B ((poly l).totalDegree + B.length) true w p q := by
  classical
  intro l B hl_one hl_nbad hB_nodup hB_mem'
  have hB_mem : ∀ u ∈ B, u ∈ Z l := fun u hu => (hB_mem' u hu).1
  have hd_ge3 : 3 ≤ (poly l).totalDegree := totalDegree_ge_three_of_one hl_one
  by_cases hB_empty : B = []
  · subst hB_empty
    simp only [List.length_nil, add_zero]
    refine ⟨l, idMap, idMap, hl_one, hl_nbad, rfl, iso_refl hl_one.1, fun _ => ?_⟩
    constructor
    · intro _ h; exact nomatch h
    · rw [X_idMap]
      have hemp : {u : ℚ × ℚ | u ∈ (∅ : Set (ℚ × ℚ)) ∧ u ∉ ([] : List (ℚ × ℚ))} = ∅ := by
        ext u; simp
      rw [hemp]
  · have hB_pos : 1 ≤ B.length := List.length_pos_iff.mpr hB_empty
    obtain ⟨u0, rest, hB_cons⟩ := List.exists_cons_of_ne_nil hB_empty
    have hu0 : u0 ∈ Z l := hB_mem u0 (hB_cons ▸ List.mem_cons_self)
    obtain ⟨E, ce, a, b, pE, qE, hce, hrat_E, hE_one, hE_deg, hdisc, hisoE, hineq1, hineq2⟩ :=
      pointed_to_short_weierstrass hl_one hl_nbad hu0
    let d : ℕ := (poly l).totalDegree
    let k : ℕ := B.length
    let n : ℕ := d + k
    let r_inf : ℕ := (X E qE).ncard + 1 - (X l pE).ncard
    have hr_inf_eq : (X l pE).ncard + r_inf = (X E qE).ncard + 1 := by omega
    have hr_inf_le : r_inf ≤ d := by omega
    let Δ : ℕ := d - r_inf
    by_cases hΔ0 : Δ = 0
    · -- Case Δ = 0: r_inf = d ≥ 3, s = k + d = n ≥ 4.
      obtain ⟨S, hS_nodup, hS_len, hS_mem⟩ :=
        exists_distinct_points_of_iso hl_one.1 hE_one.1 hisoE hB_nodup hB_mem
          (k := 2) (by omega)
      cases S with
      | nil => simp at hS_len
      | cons P1 tail =>
        cases tail with
        | nil => simp at hS_len
        | cons P2 _ =>
          have hP1 : P1 ∈ Z E := hS_mem P1 List.mem_cons_self
          have hP2 : P2 ∈ Z E := hS_mem P2 (List.mem_cons_of_mem P1 List.mem_cons_self)
          have hP_ne : P1 ≠ P2 := fun heq =>
            (List.nodup_cons.mp hS_nodup).1 (heq ▸ List.mem_cons_self)
          obtain ⟨w0, p3, q3, hw0_one, hw0_deg, hiso3, hcard3⟩ :=
            weierstrass_to_cubic_m3 hce hE_one hE_deg hdisc hrat_E hP1 hP2 hP_ne
          obtain ⟨hiso_a, hcard_a⟩ := iso_comp hl_one.1 hE_one.1 hw0_one.1 hisoE hiso3
          obtain ⟨B0, hB0_nodup, hB0_len, hB0_mem⟩ :=
            exists_distinct_points_of_iso hl_one.1 hw0_one.1 hiso_a hB_nodup hB_mem
              (k := n - 3) (by omega)
          have hB0_ne : B0 ≠ [] := by intro h0; rw [h0] at hB0_len; simp at hB0_len; omega
          obtain ⟨w, p_p, q_p, hw_one, hw_nbad, hw_deg, hiso_p, hcard_p⟩ :=
            puncture_cubic hw0_one hw0_deg hB0_nodup hB0_mem hB0_ne
          obtain ⟨hiso_tot, hcard_tot⟩ := iso_comp hl_one.1 hw0_one.1 hw_one.1 hiso_a hiso_p
          have hcard : (X l (compMap p_p (compMap p3 pE))).ncard =
              (X w (compMap (compMap qE q3) q_p)).ncard + B.length := by omega
          obtain ⟨p', q', hiso', hbal'⟩ :=
            punch_balanced hl_one.1 hw_one.1 hd_ge3 hiso_tot hB_nodup hB_mem hcard
          exact ⟨w, p', q', hw_one, hw_nbad, by omega, hiso', fun _ => hbal'⟩
    · by_cases hΔ1 : Δ = 1
      · -- Case Δ = 1: r_inf = d - 1 ≥ 2, s = n - 1 ≥ 3.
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
          obtain ⟨B0, hB0_nodup, hB0_len, hB0_mem⟩ :=
            exists_distinct_points_of_iso hl_one.1 hw0_one.1 hiso_a hB_nodup hB_mem
              (k := n - 3) (by omega)
          have hB0_ne : B0 ≠ [] := by intro h0; rw [h0] at hB0_len; simp at hB0_len; omega
          obtain ⟨w, p_p, q_p, hw_one, hw_nbad, hw_deg, hiso_p, hcard_p⟩ :=
            puncture_cubic hw0_one hw0_deg hB0_nodup hB0_mem hB0_ne
          obtain ⟨hiso_tot, hcard_tot⟩ := iso_comp hl_one.1 hw0_one.1 hw_one.1 hiso_a hiso_p
          have hcard : (X l (compMap p_p (compMap p2 pE))).ncard =
              (X w (compMap (compMap qE q2) q_p)).ncard + B.length := by omega
          obtain ⟨p', q', hiso', hbal'⟩ :=
            punch_balanced hl_one.1 hw_one.1 hd_ge3 hiso_tot hB_nodup hB_mem hcard
          exact ⟨w, p', q', hw_one, hw_nbad, by omega, hiso', fun _ => hbal'⟩
      · by_cases hΔ2 : Δ = 2
        · -- Case Δ = 2: r_inf = d - 2 ≥ 1, puncture E directly at n - 3 rational points!
          obtain ⟨B0, hB0_nodup, hB0_len, hB0_mem⟩ :=
            exists_distinct_points_of_iso hl_one.1 hE_one.1 hisoE hB_nodup hB_mem
              (k := n - 3) (by omega)
          have hB0_ne : B0 ≠ [] := by intro h0; rw [h0] at hB0_len; simp at hB0_len; omega
          obtain ⟨w, p_p, q_p, hw_one, hw_nbad, hw_deg, hiso_p, hcard_p⟩ :=
            puncture_cubic hE_one hE_deg hB0_nodup hB0_mem hB0_ne
          obtain ⟨hiso_tot, hcard_tot⟩ := iso_comp hl_one.1 hE_one.1 hw_one.1 hisoE hiso_p
          have hcard : (X l (compMap p_p pE)).ncard =
              (X w (compMap qE q_p)).ncard + B.length := by omega
          obtain ⟨p', q', hiso', hbal'⟩ :=
            punch_balanced hl_one.1 hw_one.1 hd_ge3 hiso_tot hB_nodup hB_mem hcard
          exact ⟨w, p', q', hw_one, hw_nbad, by omega, hiso', fun _ => hbal'⟩
        · by_cases hΔ3 : Δ = 3
          · -- Case Δ = 3: r_inf = d - 3, move E to m = 0 cubic w0 and puncture at n - 3 rational points!
            obtain ⟨w0, p0, q0, hw0_one, hw0_deg, hiso0, hcard0⟩ :=
              weierstrass_to_cubic_m0 hce hE_one hE_deg hrat_E
            obtain ⟨hiso_a, hcard_a⟩ := iso_comp hl_one.1 hE_one.1 hw0_one.1 hisoE hiso0
            obtain ⟨B0, hB0_nodup, hB0_len, hB0_mem⟩ :=
              exists_distinct_points_of_iso hl_one.1 hw0_one.1 hiso_a hB_nodup hB_mem
                (k := n - 3) (by omega)
            have hB0_ne : B0 ≠ [] := by intro h0; rw [h0] at hB0_len; simp at hB0_len; omega
            obtain ⟨w, p_p, q_p, hw_one, hw_nbad, hw_deg, hiso_p, hcard_p⟩ :=
              puncture_cubic hw0_one hw0_deg hB0_nodup hB0_mem hB0_ne
            obtain ⟨hiso_tot, hcard_tot⟩ := iso_comp hl_one.1 hw0_one.1 hw_one.1 hiso_a hiso_p
            have hcard : (X l (compMap p_p (compMap p0 pE))).ncard =
                (X w (compMap (compMap qE q0) q_p)).ncard + B.length := by omega
            obtain ⟨p', q', hiso', hbal'⟩ :=
              punch_balanced hl_one.1 hw_one.1 hd_ge3 hiso_tot hB_nodup hB_mem hcard
            exact ⟨w, p', q', hw_one, hw_nbad, by omega, hiso', fun _ => hbal'⟩
          · -- Case Δ ≥ 4: puncture E at s' = k + r_inf - 1 rational points + t = Δ - 2 ≥ 2 non-rational points!
            have hΔ4 : 4 ≤ Δ := by omega
            let s' : ℕ := k + r_inf - 1
            let t : ℕ := Δ - 2
            have ht : 2 ≤ t := by omega
            obtain ⟨B0, hB0_nodup, hB0_len, hB0_mem⟩ :=
              exists_distinct_points_of_iso hl_one.1 hE_one.1 hisoE hB_nodup hB_mem
                (k := s') (by omega)
            obtain ⟨w, p_p, q_p, hw_one, hw_nbad, hw_deg, hiso_p, hcard_p⟩ :=
              puncture_weierstrass_general hce hE_one hE_deg hdisc hrat_E hB0_nodup hB0_mem ht
            obtain ⟨hiso_tot, hcard_tot⟩ := iso_comp hl_one.1 hE_one.1 hw_one.1 hisoE hiso_p
            have hcard : (X l (compMap p_p pE)).ncard =
                (X w (compMap qE q_p)).ncard + B.length := by omega
            obtain ⟨p', q', hiso', hbal'⟩ :=
              punch_balanced hl_one.1 hw_one.1 hd_ge3 hiso_tot hB_nodup hB_mem hcard
            exact ⟨w, p', q', hw_one, hw_nbad, by omega, hiso', fun _ => hbal'⟩

theorem Conjectures.CenterManuscripts.ModelOpenExistence : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let ok := fun l (B : List (ℚ × ℚ)) (n : ℕ) (e : Bool) w p q => one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q ∧ (e = true → balanced l w p q B); ∀ l B, one l → (∀ u, ¬ bad l u) → B.Nodup → (∀ u ∈ B, u ∈ Z l ∧ ¬ bad l u) → ∃ w p q, ok l B ((poly l).totalDegree+B.length) true w p q) :=
  model_open_existence_main
