import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MeasureTVExtension
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadHelpers
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiTimeEngine
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiTimeTrackApprox

/-!
# Multi-Time Path-Space Discrete Torus Coupling (§16.5)

Assembles `MultiTimeEngine` + `MultiTimeTrackApprox` to prove `multitime_path_disc_coupling`.
-/

namespace TothJBE

open scoped Matrix Classical
open MeasureTheory

noncomputable section

/-! ## Section 3: Master Path-Space Discrete Coupling Theorem -/

private lemma gap_lt_sum_add_one {α : Type} {S : Finset α} {x : α}
    (hx : x ∈ S) (f : α → ℝ) (hf : ∀ y ∈ S, 0 ≤ f y) :
    f x < ∑ y ∈ S, (f y + 1) :=
  (lt_add_one (f x)).trans_le (Finset.single_le_sum (f := fun y => f y + 1)
    (fun y hy => add_nonneg (hf y hy) zero_le_one) hx)

private lemma refPath_right {d L N r_h : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
    {hr1 : 1 ≤ r_h} {h2 : 2 * r_h ≤ N}
    {A : Finset (Tor d L)} {φ : Tor d L → Tor d L} {j : ↥A → ℕ} {hj : ∀ a, 1 ≤ j a}
    {ωL ωR : EdgeCfg d L N hd} {B : MidBits d L N r_h A j} {a : ↥A}
    {n k : ℕ} (hn : j a = n) (hstrict : 2 * r_h < N) (hk : k ≤ 2 * d * r_h) :
    refFullPath hL hd hN r_h hr1 h2 A φ j hj ωL ωR B a (n * (2 * d * N) - k) =
      seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ a.1) k hk := by
  subst n
  have hbig : 2 * (2 * d * r_h) < j a * (2 * d * N) := by
    rw [mul_left_comm]
    exact (Nat.mul_lt_mul_of_pos_left hstrict (by positivity : 0 < 2 * d)).trans_le
      (Nat.le_mul_of_pos_left _ (hj a))
  unfold refFullPath
  rw [dite_eq_right (by omega), dite_eq_left (by unfold numLayers; omega),
    dite_eq_left (by unfold numLayers; exact Nat.sub_le _ _)]
  congr 1
  unfold numLayers
  exact Nat.sub_sub_self (by omega)

private lemma seqWalk_at_zero {d L N K : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d}
    {ωe : EdgeCfg d L N hd} {seq : Fin K → Fin (numLayers d N)} {x : Tor d L}
    {k : ℕ} {hk : k ≤ K} (h : k = 0) : seqWalk hL hd ωe seq x k hk = x := by
  subst k; rfl

private lemma edgeProb_of_disc_law {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (disc : Ω → EdgeCfg d L N hd)
    (law : ∀ e, (μ {ω | disc ω = e}).toReal = edgeMass β e ∧ MeasurableSet {ω | disc ω = e})
    (E : EdgeCfg d L N hd → Prop) : (μ {ω | E (disc ω)}).toReal = edgeProb β E := by
  have hset : {ω | E (disc ω)} = ⋃ e ∈ Finset.univ.filter E, {ω | disc ω = e} := by
    ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter E) : Set (EdgeCfg d L N hd))
      (fun e => {ω | disc ω = e}) := by
    intro x _ y _ hxy; rw [Function.onFun, Set.disjoint_left]
    intro ω hx hy; exact hxy (hx.symm.trans hy)
  rw [hset, measure_biUnion_finset hdisj (fun e _ => (law e).2),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
  simp_rw [fun e => (law e).1]
  unfold edgeProb
  rw [Finset.sum_filter]

set_option maxHeartbeats 1950000 in
/-- Simultaneous discrete torus coupling for BOTH the truncated real cylinder event `P_real(S_trunc)`
and the denominator-cancelled shifted reference sum `P_ref'(S_trunc)`, matching the exact LHS of
`PathTraceCylinder.abs_realPath_sub_refPath_le` up to arbitrary `ε > 0`. -/
theorem multitime_path_disc_coupling {d r : ℕ} (hd3 : 3 ≤ d) (hr1 : 1 ≤ r)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (h4h : 4 * h ≤ β)
    (N_ent : ℕ) (hNe1 : 1 ≤ N_ent)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a' b' : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a' i ∧ a' i < b' i ∧ b' i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b' i ≤ a' j ∨ b' j ≤ a' i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a' i < u ∧ u ≤ b' i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b' i - a' i)) * (b' i - a' i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a' : ℝ, a' ≤ t ∧
          Relation.ReflTransGen (fun (p q : ℝ × (Fin d → ℤ)) =>
            p.1 < q.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < q.1 → False) ∧
            ∃ e, q.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ q.2 = tipZ e) ∨ (p.2 = tipZ e ∧ q.2 = e.1))) (0, x) (a', y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a'))} = 0)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (N_p : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (N_p dir t))
    (hN0 : ∀ dir ξ, N_p dir 0 ξ = 0)
    (hNmono : ∀ dir ξ, Monotone (fun t => N_p dir t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a' b' : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a' i ∧ a' i < b' i) →
      (∀ i j, i ≠ j → e i = e j → b' i ≤ a' j ∨ b' j ≤ a' i) →
      (ν {ξ | ∀ i, N_p (e i) (b' i) ξ - N_p (e i) (a' i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b' i - a' i)) * (b' i - a' i) ^ k i / (Nat.factorial (k i) : ℝ))
    (T : Finset (Fin d → ℤ)) (a b : Fin r → Fin d → ℤ)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (habT : ∀ i : Fin r, a i ∈ T ∧ b i ∈ T)
    (ρ : (Fin r → ℕ) → Ω → Measure (Fin r → ℚ → Fin d → ℤ))
    (hρ_prob : ∀ j ω, IsProbabilityMeasure (ρ j ω))
    (hρ_m : ∀ j B, MeasurableSet B → Measurable (fun ω => ρ j ω B))
    (hρ_cyl : ∀ j ω (F : Fin r → Finset ℚ) (z : Fin r → ℚ → Fin d → ℤ),
      (ρ j ω {y | ∀ i, ∀ q ∈ F i, y i q = z i q}).toReal =
        ∏ i : Fin r,
          let rw := fun (x : Fin d → ℤ) ξ t' k => x k + (N_p (k, true) t' ξ : ℤ) - (N_p (k, false) t' ξ : ℤ)
          let left := fun ω i => π h ω (a i)
          let right := fun ω i (t : ℝ) => π (β - t) ω ((π β ω).symm (b i))
          let time := ((j i : ℝ) + 1) * β
          let ends := fun ξ => rw (left ω i) ξ (time - 2 * h) = right ω i h
          (ν {ξ | ends ξ ∧ ∀ q ∈ F i,
            let t := max 0 (min time (q : ℝ))
            (if t ≤ h then π t ω (a i) else if time - h ≤ t
              then right ω i (time - t) else rw (left ω i) ξ (t - h)) = z i q}).toReal /
          (ν {ξ | ends ξ}).toReal)
    (Q : Finset ℚ)
    (S_trunc : Finset ((Fin r → ℕ) × (Fin r → ↥Q → Fin d → ℤ)))
    (hS_trunc : ∀ p ∈ S_trunc, ∑ i : Fin r, (p.1 i + 1) ≤ N_ent)
    {ε : ℝ} (hε : 0 < ε) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    let hit := fun ω (T' : Finset (Fin d → ℤ)) x y (k : ℕ) =>
      0 < k ∧ orbit ω k x = y ∧ ∀ k' : ℕ, 0 < k' → k' < k → orbit ω k' x ∉ T'
    let actual := fun (ω : Ω) (j : Fin r → ℕ) (i : Fin r) (q : ℚ) =>
      let t := max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ))
      let k := Nat.floor (t / β)
      π (t - (k : ℝ) * β) ω (orbit ω k (a i))
    let rw := fun (x : Fin d → ℤ) ξ t' k => x k + (N_p (k, true) t' ξ : ℤ) - (N_p (k, false) t' ξ : ℤ)
    let left := fun ω i => π h ω (a i)
    let right := fun ω i (t : ℝ) => π (β - t) ω ((π β ω).symm (b i))
    let w_end := fun (j : Fin r → ℕ) (ω : Ω) =>
      ∏ i : Fin r, (ν {ξ | rw (left ω i) ξ (((j i : ℝ) + 1) * β - 2 * h) = right ω i h}).toReal
    let J_trunc : Finset (Fin r → ℕ) :=
      (Fintype.piFinset fun _ : Fin r => Finset.range N_ent).filter
        (fun j => ∑ i : Fin r, (j i + 1) ≤ N_ent)
    ∃ L_path : ℝ, 100 ≤ L_path ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L), L_path ≤ (L : ℝ) →
        let T₀ : Finset (Tor d L) := T.image (redT (L := L))
        let A₀ : Finset (Tor d L) := (Finset.univ.image a).image (redT (L := L))
        let φ₀ : Tor d L → Tor d L := fun u =>
          if hx : ∃ i : Fin r, redT (L := L) (a i) = u then redT (L := L) (b (Classical.choose hx)) else u
        T₀.card = T.card ∧ A₀.card = r ∧ A₀ ⊆ T₀ ∧
        Set.InjOn φ₀ (A₀ : Set (Tor d L)) ∧ (∀ u ∈ A₀, φ₀ u ∈ T₀) ∧
        ∃ N_path : ℝ, 1 ≤ N_path ∧
          ∀ {N : ℕ} (hN : 0 < N), N_path ≤ (N : ℝ) →
            let r_h : ℕ := Nat.floor (h * (N : ℝ) / β)
            ∃ (hrh2 : 2 ≤ r_h) (h4rh : 4 * r_h ≤ N),
              ∃ P_disc : (↥A₀ → ℕ) → (↥A₀ → ℕ → Tor d L) → Prop,
                |(μ {ω | ∃ j : Fin r → ℕ, (∀ i : Fin r, hit ω T (a i) (b i) (j i + 1)) ∧
                    (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal -
                 edgeProb (L := L) (N := N) (hd := by omega) β (fun ωe =>
                    ∃ jA, ∃ hjA : jA ∈ lapTuples A₀ N_ent,
                      torusWitness hL (by omega) T₀ A₀ φ₀ ωe jA ∧
                      P_disc jA (realFullPath hL (by omega) hN r_h (by omega) (by omega) A₀ φ₀ jA
                        (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωe))| ≤ ε ∧
                |(∑ j ∈ J_trunc, ∫ ω, w_end j ω *
                    (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ) -
                 ∑ jA ∈ lapTuples A₀ N_ent,
                   ∑ ωL : EdgeCfg d L N (by omega), ∑ ωR : EdgeCfg d L N (by omega),
                     ∑ B : MidBits d L N r_h A₀ jA,
                       if MatchEnd hL (by omega) hN r_h (by omega) (by omega) A₀ φ₀ jA ωL ωR B ∧
                          (∀ hjA : jA ∈ lapTuples A₀ N_ent,
                            P_disc jA (refFullPath hL (by omega) hN r_h (by omega) (by omega) A₀ φ₀ jA
                              (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B)) then
                         edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ jA B
                       else 0| ≤ ε := by
  have hd : 0 < d := by omega
  intro orbit hit actual rw left right w_end J_trunc
  have hh_lt_β : h < β := by linarith
  -- Initial radius covering `T` and all vertices in `S_trunc`
  let R_T : ℕ := T.sup fun x => Finset.univ.sup fun k : Fin d => (x k).natAbs
  let R_S : ℕ := S_trunc.sup fun p =>
    Finset.univ.sup fun i : Fin r =>
      Finset.univ.sup fun q : ↥Q =>
        Finset.univ.sup fun k : Fin d => (p.2 i q k).natAbs
  let R_init : ℕ := max R_T R_S
  have hT_init : ∀ x ∈ T, x ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    intro x hx; rw [mem_cubeZ_zero_iff]; intro k
    have h1 : (x k).natAbs ≤ R_T :=
      (Finset.le_sup (f := fun k' => (x k').natAbs) (Finset.mem_univ k)).trans
      (Finset.le_sup (f := fun x' => Finset.univ.sup fun k' => (x' k').natAbs) hx)
    omega
  have hS_init : ∀ p ∈ S_trunc, ∀ (i : Fin r) (q : ↥Q), p.2 i q ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    intro p hp i q; rw [mem_cubeZ_zero_iff]; intro k
    have h1 : (p.2 i q k).natAbs ≤ R_S :=
      (Finset.le_sup (f := fun k' => (p.2 i q k').natAbs) (Finset.mem_univ k)).trans
      ((Finset.le_sup (f := fun q' => Finset.univ.sup fun k' => (p.2 i q' k').natAbs) (Finset.mem_univ q)).trans
      ((Finset.le_sup (f := fun i' => Finset.univ.sup fun q' => Finset.univ.sup fun k' => (p.2 i' q' k').natAbs)
        (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun p' : (Fin r → ℕ) × (Fin r → ↥Q → Fin d → ℤ) =>
        Finset.univ.sup fun i' => Finset.univ.sup fun q' => Finset.univ.sup fun k' => (p'.2 i' q' k').natAbs) hp)))
    omega
  -- Finite sets of forward times `F_t` and backward times `F_u`
  let allTriples : Finset ((Fin r → ℕ) × Fin r × ℚ) := J_trunc ×ˢ (Finset.univ ×ˢ Q)
  let F_t_L : Finset ℝ :=
    (allTriples.filter fun p => max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) ≤ h).image
      fun p => max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ))
  let F_t_M : Finset ℝ :=
    (allTriples.filter fun p =>
      ¬ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) ≤ h ∧
      ¬ ((p.1 p.2.1 : ℝ) + 1) * β - h ≤ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ))).image
      fun p =>
        let t := max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ))
        t - (Nat.floor (t / β) : ℝ) * β
  let F_t : Finset ℝ := insert h (F_t_L ∪ F_t_M)
  let F_u_R : Finset ℝ :=
    (allTriples.filter fun p =>
      ¬ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) ≤ h ∧
      ((p.1 p.2.1 : ℝ) + 1) * β - h ≤ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) ∧
      max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) < ((p.1 p.2.1 : ℝ) + 1) * β).image
      fun p => ((p.1 p.2.1 : ℝ) + 1) * β - max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ))
  let F_u : Finset ℝ := insert h F_u_R
  have hFt : ∀ t ∈ F_t, 0 ≤ t ∧ t < β := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨hh.le, hh_lt_β⟩
    · rcases Finset.mem_union.mp ht' with hL_m | hM_m
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL_m
        have hle := (Finset.mem_filter.mp hp).2
        exact ⟨le_max_left _ _, lt_of_le_of_lt hle hh_lt_β⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hM_m
        have hgt := lt_of_not_ge (Finset.mem_filter.mp hp).2.1
        set t' := max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ))
        have ht'_pos : 0 < t' := lt_trans hh hgt
        have hfl1 := Nat.floor_le (show 0 ≤ t' / β by positivity)
        have hfl2 := Nat.lt_floor_add_one (t' / β)
        exact ⟨by linarith [(le_div_iff₀ hβ).mp hfl1], by linarith [(div_lt_iff₀ hβ).mp hfl2]⟩
  have hFu : ∀ u ∈ F_u, 0 < u ∧ u < β := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨hh, hh_lt_β⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu'
      have ⟨_, hge, hlt⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨by linarith, by linarith⟩
  -- Budget `M_S := S_trunc.card + 1`
  let M_S : ℝ := (S_trunc.card : ℝ) + 1
  have hMS_pos : 0 < M_S := by dsimp only [M_S]; positivity
  -- Invoke `exists_multitime_coupling_engine` with `K₀ = N_ent`, `R_init`, `F_t`, `F_u`
  obtain ⟨R_box, L_coup, hR_init_box, hLc_ge, hEng_L⟩ :=
    exists_multitime_coupling_engine hd hβ Ω μ bells hbells_ran hcount_m hcount_law
      π hπm hπdef N_ent R_init hNe1 b F_t F_u hFt hFu
      (show 0 < ε / (8 * M_S) by positivity)
  -- Choose `L_path` large enough for `L_coup` AND small `4 * (N_ent * β) / L` RW error
  let C_rw_L : ℝ := 8 * M_S * (r : ℝ) * ((Q.card : ℝ) + 1) * (d : ℝ) * (4 * ((N_ent : ℝ) * β)) / ε
  let L_path : ℝ := max L_coup (max 100 (max ((4 * (R_box + 3) : ℕ) : ℝ) (C_rw_L + 1)))
  refine ⟨L_path, (le_max_left 100 _).trans (le_max_right _ _), ?_⟩
  intro L _ hL hL4 hL_ge T₀ A₀ φ₀
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_ge_coup : L_coup ≤ (L : ℝ) := (le_max_left _ _).trans hL_ge
  have h4Rbox_lt_L : 4 * R_box < L := by
    have h1 : ((4 * (R_box + 3) : ℕ) : ℝ) ≤ (L : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
    have h2 : 4 * (R_box + 3) ≤ L := by exact_mod_cast h1
    omega
  have h2Rbox_lt_L : 2 * R_box < L := by omega
  have hT_box : ∀ x ∈ T, x ∈ cubeZ (0 : Fin d → ℤ) R_box := fun x hx => by
    rw [mem_cubeZ_zero_iff]; intro k
    have ⟨h1, h2⟩ := mem_cubeZ_zero_iff.mp (hT_init x hx) k; omega
  have hred_inj_T : Set.InjOn (redT (L := L)) (T : Set (Fin d → ℤ)) := fun x hx y hy heq =>
    redT_inj_on_cubeZ h2Rbox_lt_L (hT_box x hx) (hT_box y hy) heq
  have hT0_card : T₀.card = T.card := Finset.card_image_of_injOn hred_inj_T
  have hA_sub_T : Finset.univ.image a ⊆ T := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (habT i).1
  have hred_a_inj : Function.Injective (fun i : Fin r => redT (L := L) (a i)) := fun i₁ i₂ heq =>
    ha_inj (hred_inj_T (habT i₁).1 (habT i₂).1 heq)
  have hred_b_inj : Function.Injective (fun i : Fin r => redT (L := L) (b i)) := fun i₁ i₂ heq =>
    hb_inj (hred_inj_T (habT i₁).2 (habT i₂).2 heq)
  have hA0_eq_img : A₀ = Finset.univ.image (fun i : Fin r => redT (L := L) (a i)) := by
    dsimp only [A₀]; rw [Finset.image_image]; rfl
  have hA0_card : A₀.card = r := by
    rw [hA0_eq_img, Finset.card_image_of_injective _ hred_a_inj, Finset.card_univ, Fintype.card_fin]
  have hA0_sub_T0 : A₀ ⊆ T₀ := Finset.image_subset_image hA_sub_T
  have hφ0_a : ∀ i : Fin r, φ₀ (redT (L := L) (a i)) = redT (L := L) (b i) := by
    intro i; dsimp only [φ₀]
    have hex : ∃ i' : Fin r, redT (L := L) (a i') = redT (L := L) (a i) := ⟨i, rfl⟩
    rw [dif_pos hex]
    have hi' : Classical.choose hex = i := hred_a_inj (Classical.choose_spec hex)
    rw [hi']
  have hφ0_inj : Set.InjOn φ₀ (A₀ : Set (Tor d L)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, hA0_eq_img] at hu₁ hu₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hu₂
    rw [hφ0_a, hφ0_a] at heq
    rw [hred_b_inj heq]
  have hφ0_T0 : ∀ u ∈ A₀, φ₀ u ∈ T₀ := by
    intro u hu
    rw [hA0_eq_img] at hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    rw [hφ0_a]; exact Finset.mem_image.mpr ⟨b i, (habT i).2, rfl⟩
  refine ⟨hT0_card, hA0_card, hA0_sub_T0, hφ0_inj, hφ0_T0, ?_⟩
  -- Equivalence `eA0 : Fin r ≃ ↥A₀`
  let eA0 : Fin r ≃ ↥A₀ := Equiv.ofBijective
    (fun i => ⟨redT (L := L) (a i), by rw [hA0_eq_img]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i₁ i₂ h => hred_a_inj (congrArg Subtype.val h),
     fun ⟨u, hu⟩ => by
       rw [hA0_eq_img] at hu
       obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
       exact ⟨i, rfl⟩⟩
  -- Get `N_coup` from coupling engine
  obtain ⟨N_coup, hNc1, hEng_N⟩ := hEng_L hL hL_ge_coup
  -- Thresholds for `N_path`:
  -- (1) `r_h ≥ 2` (`3 * β / h ≤ N`), (2) gap to `h` for middle queries,
  -- (3) gap between distinct `q₁ < q₂ ∈ Q`, (4) small `O(1/N)` RW error
  let N_gap_h : ℝ :=
    (allTriples.filter fun p =>
      ¬ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) ≤ h ∧
      ¬ ((p.1 p.2.1 : ℝ) + 1) * β - h ≤ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ))).sum
      fun p => β / (max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) - h) + 1
  let N_gap_qq : ℝ :=
    ((Q ×ˢ Q).filter fun pq => pq.1 < pq.2).sum fun pq => β / ((pq.2 : ℝ) - (pq.1 : ℝ)) + 1
  let N_rw : ℝ := 8 * M_S * (r : ℝ) * ((Q.card : ℝ) + 1) * (d : ℝ) * (8 * (N_ent : ℝ) * β ^ 2 + 6 * β) / ε
  let N_path : ℝ := max (max N_coup (max 1 (3 * β / h))) (max (max N_gap_h N_gap_qq) (N_rw + 1))
  refine ⟨N_path, (le_max_left 1 _).trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN hN_ge r_h
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge_coup : N_coup ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge
  have hrh2 : 2 ≤ r_h := by
    have h1 : 3 * β / h ≤ (N : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN_ge
    have h2 : 3 ≤ h * (N : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have := (div_le_iff₀ hh).mp h1
      linarith
    exact Nat.le_floor (by norm_num; linarith only [h2])
  have hrh1 : 1 ≤ r_h := by omega
  have h4rh : 4 * r_h ≤ N := by
    have hfl : (r_h : ℝ) ≤ h * (N : ℝ) / β := Nat.floor_le (by positivity)
    have h1 : (4 : ℝ) * (r_h : ℝ) ≤ (N : ℝ) := by
      calc (4 : ℝ) * (r_h : ℝ) ≤ 4 * (h * (N : ℝ) / β) := by linarith
        _ = (4 * h) * (N : ℝ) / β := by ring
        _ ≤ β * (N : ℝ) / β := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4h hNpos.le) hβ.le
        _ = (N : ℝ) := by field_simp [hβ.ne']
    exact_mod_cast h1
  -- Invoke coupling engine at `(L, N)`
  obtain ⟨hdisc_law_raw, Bad, hBad_le, hBad_ok⟩ := hEng_N hN hN_ge_coup
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
  have hdisc_law : ∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧
      MeasurableSet {ω | disc ω = ωe} := hdisc_law_raw
  -- Gap bounds from the common threshold.
  have hgap_h_ok : ∀ j ∈ J_trunc, ∀ (i : Fin r) (q : ↥Q),
      ¬ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
      ¬ ((j i : ℝ) + 1) * β - h ≤ max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) →
      β / (max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ)) - h) < (N : ℝ) := by
    intro j hj i q h1 h2
    have hmem : (j, i, q.1) ∈ allTriples.filter fun p =>
        ¬ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) ≤ h ∧
        ¬ ((p.1 p.2.1 : ℝ) + 1) * β - h ≤ max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨Finset.mem_univ i, q.2⟩⟩, h1, h2⟩
    have hle_sum := gap_lt_sum_add_one hmem
      (fun p => β / (max 0 (min (((p.1 p.2.1 : ℝ) + 1) * β) (p.2.2 : ℝ)) - h))
      (fun p hp => div_nonneg hβ.le (sub_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hp).2.1)))
    have hNg_le : N_gap_h ≤ (N : ℝ) :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge
    exact hle_sum.trans_le hNg_le
  have hgap_qq_ok : ∀ q₁ q₂ : ↥Q, q₁.1 < q₂.1 → β / ((q₂.1 : ℝ) - (q₁.1 : ℝ)) < (N : ℝ) := by
    intro q₁ q₂ hlt
    have hmem : (q₁.1, q₂.1) ∈ (Q ×ˢ Q).filter fun pq => pq.1 < pq.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q₁.2, q₂.2⟩, hlt⟩
    have hle_sum := gap_lt_sum_add_one hmem (fun pq => β / ((pq.2 : ℝ) - (pq.1 : ℝ)))
      (fun pq hpq => by
        have hlt' : (pq.1 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpq).2
        exact div_nonneg hβ.le (sub_nonneg.mpr hlt'.le))
    have hNq_le : N_gap_qq ≤ (N : ℝ) :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge
    exact hle_sum.trans_le hNq_le
  -- Bijection between `J_trunc` and `lapTuples A₀ N_ent`
  let toLap : (Fin r → ℕ) → (↥A₀ → ℕ) := fun j u => j (eA0.symm u) + 1
  let fromLap : (↥A₀ → ℕ) → (Fin r → ℕ) := fun jA i => jA (eA0 i) - 1
  have htoLap_mem : ∀ j ∈ J_trunc, toLap j ∈ lapTuples A₀ N_ent := by
    intro j hj
    have hsum := (Finset.mem_filter.mp hj).2
    rw [mem_lapTuples]
    refine ⟨fun u => ⟨Nat.succ_pos _, ?_⟩, ?_⟩
    · exact (Finset.single_le_sum (f := fun i : Fin r => j i + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (eA0.symm u))).trans hsum
    · rw [← eA0.sum_comp]; simpa [toLap] using hsum
  have hfromLap_mem : ∀ jA ∈ lapTuples A₀ N_ent, fromLap jA ∈ J_trunc := by
    intro jA hjA
    have ⟨hpos, hsum⟩ := mem_lapTuples.mp hjA
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
    · have ⟨h1, h2⟩ := hpos (eA0 i); dsimp only [fromLap]; omega
    · have hrew : (∑ i : Fin r, (fromLap jA i + 1)) = ∑ u : ↥A₀, jA u := by
        rw [← eA0.sum_comp]
        apply Finset.sum_congr rfl; intro i _
        have := (hpos (eA0 i)).1; dsimp only [fromLap]; omega
      rw [hrew]; exact hsum
  have hfrom_to : ∀ j : Fin r → ℕ, fromLap (toLap j) = j := fun j => by
    funext i; dsimp only [fromLap, toLap]; simp
  have hto_from : ∀ jA ∈ lapTuples A₀ N_ent, toLap (fromLap jA) = jA := fun jA hjA => by
    funext u; dsimp only [toLap, fromLap]
    have h1 := ((mem_lapTuples.mp hjA).1 u).1
    simp only [Equiv.apply_symm_apply]; omega
  -- Define the common discrete path predicate `P_disc`!
  let S_j : (Fin r → ℕ) → Finset (Fin r → ↥Q → Fin d → ℤ) :=
    fun j => (S_trunc.filter fun p => p.1 = j).image Prod.snd
  let P_disc : (↥A₀ → ℕ) → (↥A₀ → ℕ → Tor d L) → Prop := fun jA path =>
    ∃ z ∈ S_j (fromLap jA), ∀ (i : Fin r) (q : ↥Q),
      path (eA0 i) (discStepIdx β h d N r_h (fromLap jA) i q.1) = redT (L := L) (z i q)
  obtain ⟨PD, hPD⟩ : ∃ P, P = P_disc := ⟨P_disc, rfl⟩
  refine ⟨hrh2, h4rh, PD, ?_, ?_⟩
  · -- ==========================================================================
    -- PART A: REAL CYLINDER COUPLING
    rw [hPD]
    let E_cont : Set Ω := {ω | ∃ j : Fin r → ℕ, (∀ i : Fin r, hit ω T (a i) (b i) (j i + 1)) ∧
      (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}
    let E_disc_cfg : EdgeCfg d L N hd → Prop := fun ωe =>
      ∃ jA, ∃ hjA : jA ∈ lapTuples A₀ N_ent,
        torusWitness hL hd T₀ A₀ φ₀ ωe jA ∧
        P_disc jA (realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ jA
          (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωe)
    have hequiv_good : ∀ ω, ω ∉ Bad → (ω ∈ E_cont ↔ E_disc_cfg (disc ω)) := by
      intro ω hnotBad
      have hok := hBad_ok ω hnotBad
      -- Helper: for any `j ∈ J_trunc`, `(∀ i, hit ω T (a i) (b i) (j i + 1)) ↔ torusWitness ... (toLap j)`
      have hhit_iff : ∀ j ∈ J_trunc,
          (∀ i : Fin r, hit ω T (a i) (b i) (j i + 1)) ↔
          torusWitness hL hd T₀ A₀ φ₀ (disc ω) (toLap j) := by
        intro j hj
        have hjsum := (Finset.mem_filter.mp hj).2
        have hji_le : ∀ i : Fin r, j i + 1 ≤ N_ent := fun i =>
          (Finset.single_le_sum (f := fun i' : Fin r => j i' + 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans hjsum
        constructor
        · intro hhit u
          let i : Fin r := eA0.symm u
          have hu_eq : u.1 = redT (L := L) (a i) := by
            have := congrArg Subtype.val (Equiv.apply_symm_apply eA0 u)
            exact this.symm
          have hφu : φ₀ u.1 = redT (L := L) (b i) := by rw [hu_eq, hφ0_a]
          have hto_u : toLap j u = j i + 1 := rfl
          have ⟨hpos, hend, havoid⟩ := hhit i
          rw [hφu, hu_eq, hto_u]
          refine ⟨hpos, ?_, ?_⟩
          · have horb := hok.1 (a i) (hT_init (a i) (habT i).1) (j i + 1) (hji_le i)
            exact horb.2.symm.trans (congrArg (redT (L := L)) hend)
          · intro k hk0 hklt hmem
            obtain ⟨y, hyT, hy_eq⟩ := Finset.mem_image.mp hmem
            have horb := hok.1 (a i) (hT_init (a i) (habT i).1) k (hklt.le.trans (hji_le i))
            rw [← horb.2] at hy_eq
            have heq_y : orbit ω k (a i) = y :=
              redT_inj_on_cubeZ h2Rbox_lt_L horb.1 (hT_box y hyT) hy_eq.symm
            exact havoid k hk0 hklt (heq_y ▸ hyT)
        · intro hwit i
          have hw := hwit (eA0 i)
          have hu_eq : (eA0 i).1 = redT (L := L) (a i) := rfl
          have hφu : φ₀ (eA0 i).1 = redT (L := L) (b i) := hφ0_a i
          have hto_i : toLap j (eA0 i) = j i + 1 := by simp [toLap]
          rw [hφu, hu_eq, hto_i] at hw
          refine ⟨Nat.succ_pos _, ?_, ?_⟩
          · have horb := hok.1 (a i) (hT_init (a i) (habT i).1) (j i + 1) (hji_le i)
            exact redT_inj_on_cubeZ h2Rbox_lt_L horb.1 (hT_box (b i) (habT i).2) (horb.2.trans hw.2.1)
          · intro k hk0 hklt hmemT
            have horb := hok.1 (a i) (hT_init (a i) (habT i).1) k (hklt.le.trans (hji_le i))
            apply hw.2.2 k hk0 hklt
            rw [← horb.2]; exact Finset.mem_image.mpr ⟨orbit ω k (a i), hmemT, rfl⟩
      -- Helper: on `torusWitness (toLap j)` (equivalently `hit`), `actual ω j i q` matches `realFullPath`!
      have hpath_eq : ∀ j ∈ J_trunc, (∀ i : Fin r, hit ω T (a i) (b i) (j i + 1)) →
          ∀ (i : Fin r) (q : ↥Q),
            actual ω j i q.1 ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
            redT (L := L) (actual ω j i q.1) =
              realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
                (fun x => Nat.succ_pos _) (disc ω) (eA0 i) (discStepIdx β h d N r_h j i q.1) := by
        intro j hj hhit i q
        have hjsum := (Finset.mem_filter.mp hj).2
        have hji_le : j i + 1 ≤ N_ent :=
          (Finset.single_le_sum (f := fun i' : Fin r => j i' + 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans hjsum
        have hwit := (hhit_iff j hj).mp hhit
        set time := ((j i : ℝ) + 1) * β
        set t := max 0 (min time (q.1 : ℝ))
        have ht_nn : 0 ≤ t := le_max_left _ _
        have ht_le_time : t ≤ time := max_le (by positivity) (min_le_left _ _)
        by_cases h1 : t ≤ h
        · -- Branch 1: Left end-piece `0 ≤ t ≤ h`
          have ht_lt_β : t < β := lt_of_le_of_lt h1 hh_lt_β
          have hk0 : Nat.floor (t / β) = 0 :=
            Nat.floor_eq_zero.mpr ((div_lt_one hβ).mpr ht_lt_β)
          have hact : actual ω j i q.1 = π t ω (a i) := by
            dsimp only [actual]; rw [hk0]; simp [orbit, t, time]
          have ht_Ft : t ∈ F_t := Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(j, i, q.1), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨Finset.mem_univ i, q.2⟩⟩, h1⟩, rfl⟩))
          have hfwd := hok.2.2.1 t ht_Ft (a i) (hT_init (a i) (habT i).1) 0 hNe1
          simp only [orbit, Function.iterate_zero_apply] at hfwd
          have hidx : discStepIdx β h d N r_h j i q.1 = 2 * d * min r_h (Nat.floor (t * (N : ℝ) / β)) := by
            dsimp only [discStepIdx]; rw [if_pos h1]
          have hmin_eq : min r_h (Nat.floor (t * (N : ℝ) / β)) =
              min (N - 1) (Nat.floor (t * (N : ℝ) / β)) := by
            have hfl_le : Nat.floor (t * (N : ℝ) / β) ≤ r_h :=
              Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hNpos.le) hβ.le)
            rw [min_eq_right hfl_le, min_eq_right (by omega)]
          have hreal_eq : realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
                (fun x => Nat.succ_pos _) (disc ω) (eA0 i) (discStepIdx β h d N r_h j i q.1) =
              segPermE hL hd (disc ω) 0 (2 * d * min (N - 1) (Nat.floor (t * (N : ℝ) / β)))
                (by unfold numLayers; have : min (N - 1) (Nat.floor (t * (N : ℝ) / β)) < N :=
                      lt_of_le_of_lt (min_le_left _ _) (by omega); nlinarith)
                (redT (L := L) (a i)) := by
            unfold realFullPath refFullPath
            rw [hidx, dif_pos (Nat.mul_le_mul_left _ (min_le_left _ _))]
            have hlen : 0 + 2 * d * r_h ≤ numLayers d N := by
              rw [zero_add]; exact Nat.mul_le_mul_left (2 * d) (show r_h ≤ N by omega)
            have hseq : fwdEndSeq hd hN r_h = fun m : Fin (2 * d * r_h) =>
                ⟨0 + m.val, by omega⟩ := by
              funext m; apply Fin.ext
              rw [fwdEndSeq_val hd hN (r_h := r_h) (by omega)]; exact (zero_add _).symm
            rw [hseq, seqWalk_fwd_eq_segPermE hL hd (disc ω) 0 (2 * d * r_h)
              hlen (eA0 i).1 _ (Nat.mul_le_mul_left _ (min_le_left _ _))]
            change segPermE hL hd (disc ω) _ _ _ (redT (L := L) (a i)) = _
            congr 2; rw [hmin_eq]
          rw [hact, hreal_eq]; exact hfwd
        · by_cases h2 : time - h ≤ t
          · -- Branch 2: Right end-piece `time - h ≤ t ≤ time`
            have hidx : discStepIdx β h d N r_h j i q.1 =
                (j i + 1) * (2 * d * N) - 2 * d * min r_h (Nat.floor ((time - t) * (N : ℝ) / β)) := by
              dsimp only [discStepIdx]; rw [if_neg h1, if_pos h2]
            have hto_i : toLap j (eA0 i) = j i + 1 := by simp [toLap]
            have hS : numLayers d N = 2 * d * N := rfl
            have hreal_R : realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
                  (fun x => Nat.succ_pos _) (disc ω) (eA0 i) (discStepIdx β h d N r_h j i q.1) =
                seqWalk hL hd (disc ω) (bwdEndSeq hd hN r_h hrh1 (by omega)) (redT (L := L) (b i))
                  (2 * d * min r_h (Nat.floor ((time - t) * (N : ℝ) / β)))
                  (Nat.mul_le_mul_left _ (min_le_left _ _)) := by
              unfold realFullPath
              have hφi : φ₀ (eA0 i).1 = redT (L := L) (b i) := hφ0_a i
              rw [hidx, refPath_right (r_h := r_h) (N := N) hto_i (by omega) (Nat.mul_le_mul_left _ (min_le_left _ _)), hφi]
            rw [hreal_R]
            rcases eq_or_lt_of_le ht_le_time with ht_eq | ht_lt
            · -- Subcase `t = time` (`u = 0`)
              have hk_eq : Nat.floor (t / β) = j i + 1 := by
                rw [ht_eq]; dsimp only [time]
                have hdiv : (((j i : ℝ) + 1) * β) / β = ((j i + 1 : ℕ) : ℝ) := by
                  push_cast; field_simp [hβ.ne']
                rw [hdiv, Nat.floor_natCast]
              have hact : actual ω j i q.1 = b i := by
                dsimp only [actual]; rw [hk_eq]
                have hzero : t - ((j i + 1 : ℕ) : ℝ) * β = 0 := by
                  rw [ht_eq]; dsimp only [time]; push_cast; ring
                rw [hzero, hok.2.1, (hhit i).2.1]
              have hsub0 : time - t = 0 := by linarith
              rw [hact]
              refine ⟨hT_box (b i) (habT i).2, (seqWalk_at_zero ?_).symm⟩
              rw [hsub0]; simp
            · -- Subcase `0 < time - t ≤ h`
              set u := time - t
              have hu_pos : 0 < u := by linarith
              have hu_le_h : u ≤ h := by linarith
              have hk_eq : Nat.floor (t / β) = j i := by
                have hlo : (j i : ℝ) ≤ t / β := by
                  rw [le_div_iff₀ hβ]; dsimp only [time] at h2; linarith only [h2, hh_lt_β]
                have hhi : t / β < (j i : ℝ) + 1 := by
                  rw [div_lt_iff₀ hβ]; exact ht_lt
                exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo, hhi⟩
              have hact : actual ω j i q.1 = right ω i u := by
                dsimp only [actual, right]
                rw [hk_eq]
                have htf : t - (j i : ℝ) * β = β - u := by dsimp only [u, time]; ring
                rw [htf]
                have horb_symm : orbit ω (j i) (a i) = (π β ω).symm (b i) := by
                  have h1 : π β ω (orbit ω (j i) (a i)) = b i := by
                    have := (hhit i).2.1
                    unfold orbit at this; rwa [Function.iterate_succ_apply'] at this
                  exact (Equiv.eq_symm_apply _).mpr h1
                rw [horb_symm]
              have hu_Fu : u ∈ F_u := Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨(j, i, q.1), Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨Finset.mem_univ i, q.2⟩⟩,
                    h1, h2, ht_lt⟩, rfl⟩)
              have hfl_le_rh : Nat.floor (u * (N : ℝ) / β) ≤ r_h :=
                Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu_le_h hNpos.le) hβ.le)
              have hbwd := hok.2.2.2 u hu_Fu r_h hrh1 (by omega) hfl_le_rh i
              rw [hact]
              refine ⟨hbwd.1, hbwd.2.trans ?_⟩
              congr 1; rw [min_eq_right hfl_le_rh]
          · -- Branch 3: Middle segment `h < t < time - h`
            have hp := discStepIdx_mid_props hβ hh hd hN rfl h4rh j i q.1 h1 h2
              (hgap_h_ok j hj i q h1 h2)
            set k := Nat.floor (t / β)
            set r_tf := min (N - 1) (Nat.floor ((t - (k : ℝ) * β) * (N : ℝ) / β))
            have htf_Ft : t - (k : ℝ) * β ∈ F_t := Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(j, i, q.1), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨Finset.mem_univ i, q.2⟩⟩, h1, h2⟩, rfl⟩))
            have hklt : k < N_ent := lt_of_le_of_lt hp.1 hji_le
            have hfwd := hok.2.2.1 (t - (k : ℝ) * β) htf_Ft (a i) (hT_init (a i) (habT i).1) k hklt
            have horb_k := hok.1 (a i) (hT_init (a i) (habT i).1) k hklt.le
            have hidx_eq : discStepIdx β h d N r_h j i q.1 = 2 * d * (k * N + r_tf) := hp.2.2.2.2.2.1
            have hidx_lt : discStepIdx β h d N r_h j i q.1 < toLap j (eA0 i) * numLayers d N := by
              rw [hidx_eq]; unfold numLayers
              have hto_i : toLap j (eA0 i) = j i + 1 := by simp [toLap]
              rw [hto_i, mul_left_comm (j i + 1)]
              exact Nat.mul_lt_mul_of_pos_left (hp.2.2.2.2.1.trans_le (Nat.sub_le _ _)) (by positivity)
            have hreal_m := realFullPath_eq_segPermE_iterate hL hd hN hrh1 (by omega) A₀ φ₀
              (toLap j) (fun x => Nat.succ_pos _) (disc ω) (eA0 i) (hwit (eA0 i)).2.1 hidx_lt.le
            rw [ite_eq_right hidx_lt.ne] at hreal_m
            have hdiv_mod : (2 * d * (k * N + r_tf)) / numLayers d N = k ∧
                (2 * d * (k * N + r_tf)) % numLayers d N = 2 * d * r_tf := by
              unfold numLayers
              have hrew : 2 * d * (k * N + r_tf) = (2 * d * N) * k + 2 * d * r_tf := by ring
              have hrem_lt : 2 * d * r_tf < 2 * d * N :=
                Nat.mul_lt_mul_of_pos_left hp.2.2.1 (by positivity)
              rw [hrew, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
              exact ⟨rfl, rfl⟩
            refine ⟨hfwd.1, ?_⟩
            rw [hreal_m]
            refine hfwd.2.trans ?_
            rw [horb_k.2]
            have hcongr_seg : ∀ (m₁ m₂ : ℕ) (hm₁ : 0 + m₁ ≤ numLayers d N) (hm₂ : 0 + m₂ ≤ numLayers d N)
                (k₁ k₂ : ℕ), m₁ = m₂ → k₁ = k₂ →
                segPermE hL hd (disc ω) 0 m₁ hm₁ (((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k₁]) (redT (L := L) (a i))) =
                segPermE hL hd (disc ω) 0 m₂ hm₂ (((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k₂]) (redT (L := L) (a i))) := by
              rintro m₁ _ hm₁ hm₂ k₁ _ rfl rfl; rfl
            exact hcongr_seg _ _ _ _ _ _ (by rw [hidx_eq, hdiv_mod.2]) (by rw [hidx_eq, hdiv_mod.1])
      -- Assemble `ω ∈ E_cont ↔ E_disc_cfg (disc ω)`!
      constructor
      · rintro ⟨j, hhit, hmemS⟩
        have hj_tr : j ∈ J_trunc := by
          have hsum := hS_trunc _ hmemS
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
          have hle := (Finset.single_le_sum (f := fun i' : Fin r => j i' + 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans hsum
          omega
        refine ⟨toLap j, htoLap_mem j hj_tr, (hhit_iff j hj_tr).mp hhit, ?_⟩
        refine ⟨fun i q => actual ω j i q.1, ?_, ?_⟩
        · rw [hfrom_to]
          exact Finset.mem_image.mpr ⟨(j, fun i q => actual ω j i q.1),
            Finset.mem_filter.mpr ⟨hmemS, rfl⟩, rfl⟩
        · intro i q; rw [hfrom_to]
          exact (hpath_eq j hj_tr hhit i q).2.symm
      · rintro ⟨jA, hjA, hwit, ⟨z, hzSj, hzpath⟩⟩
        let j := fromLap jA
        have hj_tr : j ∈ J_trunc := hfromLap_mem jA hjA
        have hto_eq : toLap j = jA := hto_from jA hjA
        have hhit : ∀ i : Fin r, hit ω T (a i) (b i) (j i + 1) :=
          (hhit_iff j hj_tr).mpr (hto_eq.symm ▸ hwit)
        obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hzSj
        have ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp_filt
        have hact_eq : (fun i (q : ↥Q) => actual ω j i q.1) = p.2 := by
          funext i q
          have ⟨hbox, hred⟩ := hpath_eq j hj_tr hhit i q
          have hzp := hzpath i q
          have hcast_path : realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
                (fun x => Nat.succ_pos _) (disc ω) (eA0 i) (discStepIdx β h d N r_h j i q.1) =
              realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ jA
                (fun x => ((mem_lapTuples.mp hjA).1 x).1) (disc ω) (eA0 i) (discStepIdx β h d N r_h j i q.1) := by
            have : ∀ (j₁ j₂ : ↥A₀ → ℕ) (h1 : ∀ x, 1 ≤ j₁ x) (h2 : ∀ x, 1 ≤ j₂ x), j₁ = j₂ →
                realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ j₁ h1 (disc ω) (eA0 i) (discStepIdx β h d N r_h j i q.1) =
                realFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ j₂ h2 (disc ω) (eA0 i) (discStepIdx β h d N r_h j i q.1) := by
              rintro j₁ _ h1 h2 rfl; rfl
            exact this (toLap j) jA _ _ hto_eq
          have hz_box : p.2 i q ∈ cubeZ (0 : Fin d → ℤ) R_box := by
            rw [mem_cubeZ_zero_iff]; intro k
            have ⟨h1, h2⟩ := mem_cubeZ_zero_iff.mp (hS_init p hpS i q) k; omega
          exact redT_inj_on_cubeZ h2Rbox_lt_L hbox hz_box ((hred.trans hcast_path).trans hzp)
        refine ⟨j, hhit, ?_⟩
        change p.1 = j at hp1
        rw [hact_eq, ← hp1]; exact hpS
    -- Convert pointwise agreement outside `Bad` to probability difference `≤ (μ Bad).toReal ≤ ε`
    have hEdisc_meas := edgeProb_of_disc_law μ disc hdisc_law E_disc_cfg
    have hsub1 : E_cont ⊆ {ω | E_disc_cfg (disc ω)} ∪ Bad := fun ω hω => by
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl ((hequiv_good ω hb).mp hω)
    have hsub2 : {ω | E_disc_cfg (disc ω)} ⊆ E_cont ∪ Bad := fun ω hω => by
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl ((hequiv_good ω hb).mpr hω)
    have hle1 : (μ E_cont).toReal ≤ (μ {ω | E_disc_cfg (disc ω)}).toReal + (μ Bad).toReal := by
      have h1 := (measure_mono (μ := μ) hsub1).trans (measure_union_le _ _)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
      rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
    have hle2 : (μ {ω | E_disc_cfg (disc ω)}).toReal ≤ (μ E_cont).toReal + (μ Bad).toReal := by
      have h1 := (measure_mono (μ := μ) hsub2).trans (measure_union_le _ _)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
      rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
    rw [hEdisc_meas] at hle1 hle2
    have habs : |(μ E_cont).toReal - edgeProb (L := L) β E_disc_cfg| ≤ (μ Bad).toReal :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hBad_eps : (μ Bad).toReal ≤ ε := hBad_le.trans (by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * M_S)]
      have hMS1 : 1 ≤ M_S := by dsimp only [M_S]; linarith [Nat.cast_nonneg (α := ℝ) S_trunc.card]
      linarith only [hε, mul_le_mul_of_nonneg_left hMS1 hε.le])
    exact habs.trans hBad_eps
  · -- ==========================================================================
    -- PART B: DENOMINATOR-CANCELLED SHIFTED REFERENCE COUPLING
    -- ==========================================================================
    -- First rewrite `w_end j ω * (ρ j ω ...).toReal` as `∑ z ∈ S_j j, ∏ i, F_cont j z i ω`!
    let F_cont : (Fin r → ℕ) → (Fin r → ↥Q → Fin d → ℤ) → Fin r → Ω → ℝ := fun j z i ω =>
      let time := ((j i : ℝ) + 1) * β
      (ν {ξ | rw (left ω i) ξ (time - 2 * h) = right ω i h ∧ ∀ q : ↥Q,
        (let t := max 0 (min time (q.1 : ℝ))
         if t ≤ h then π t ω (a i) else if time - h ≤ t
           then right ω i (time - t) else rw (left ω i) ξ (t - h)) = z i q}).toReal
    have hcont_cancel : ∀ j ∈ J_trunc, ∀ ω : Ω,
        w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal =
          ∑ z ∈ S_j j, ∏ i : Fin r, F_cont j z i ω := by
      intro j _ ω
      haveI := hρ_prob j ω
      have hset_eq : {y : Fin r → ℚ → Fin d → ℤ | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc} =
          ⋃ z ∈ S_j j, {y | ∀ i : Fin r, ∀ q ∈ Q,
            y i q = (if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)} := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_iUnion, S_j, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hy
          refine ⟨fun i q => y i q.1, ⟨(j, fun i q => y i q.1), ⟨hy, rfl⟩, rfl⟩, ?_⟩
          intro i q hq; simp [hq]
        · rintro ⟨z, ⟨⟨j', z'⟩, ⟨hpS, rfl⟩, rfl⟩, hy⟩
          have hfun : (fun i (q : ↥Q) => y i q.1) = z' := by
            funext i q; have := hy i q.1 q.2; simp [q.2] at this; exact this
          rw [hfun]; exact hpS
      have hdisj_z : Set.PairwiseDisjoint (S_j j : Set (Fin r → ↥Q → Fin d → ℤ))
          (fun z => {y : Fin r → ℚ → Fin d → ℤ | ∀ i : Fin r, ∀ q ∈ Q,
            y i q = (if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)}) := by
        intro z₁ _ z₂ _ hne
        rw [Function.onFun, Set.disjoint_left]; intro y h1 h2
        apply hne; funext i q
        have e1 := h1 i q.1 q.2; have e2 := h2 i q.1 q.2
        simp only [q.2, dif_pos] at e1 e2; exact e1.symm.trans e2
      have hmeas_z : ∀ z ∈ S_j j, MeasurableSet
          {y : Fin r → ℚ → Fin d → ℤ | ∀ i : Fin r, ∀ q ∈ Q,
            y i q = (if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)} := by
        intro z _
        have heq : {y : Fin r → ℚ → Fin d → ℤ | ∀ i : Fin r, ∀ q ∈ Q,
            y i q = (if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)} =
            ⋂ i : Fin r, ⋂ q ∈ Q, (fun y : Fin r → ℚ → Fin d → ℤ => y i q) ⁻¹'
              {if hq : q ∈ Q then z i ⟨q, hq⟩ else 0} := by
          ext y; simp
        rw [heq]
        exact MeasurableSet.iInter fun i => Finset.measurableSet_biInter Q fun q _ =>
          ((measurable_pi_apply q).comp (measurable_pi_apply i)) (MeasurableSet.singleton _)
      rw [hset_eq, measure_biUnion_finset hdisj_z hmeas_z,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top (ρ j ω) _), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [hρ_cyl j ω (fun _ => Q) (fun i q => if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)]
      dsimp only [w_end]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      have hmid_pos : 0 < ((j i : ℝ) + 1) * β - 2 * h := by
        have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j i)]
        linarith only [hh, h4h, mul_le_mul_of_nonneg_right this hβ.le]
      have hden_pos : 0 < (ν {ξ | rw (left ω i) ξ (((j i : ℝ) + 1) * β - 2 * h) = right ω i h}).toReal := by
        exact lt_of_lt_of_eq (kernel_pos hmid_pos _)
          (rw_prob_eq_kernel Ξ ν N_p hNm hN0 hNlaw (left ω i) (right ω i h) hmid_pos).symm
      rw [mul_div_cancel₀ _ hden_pos.ne']
      congr 2; ext ξ; simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨he, hq⟩; exact ⟨he, fun q => by simpa [q.2] using hq q.1 q.2⟩
      · rintro ⟨he, hq⟩; exact ⟨he, fun q hqQ => by simpa [hqQ] using hq ⟨q, hqQ⟩⟩
    -- Measurability of `F_cont j z i` (and its product over `i`)
    have hFcont_m : ∀ j ∈ J_trunc, ∀ z ∈ S_j j, Measurable (fun ω => ∏ i : Fin r, F_cont j z i ω) := by
      intro j _ z _
      -- Since `w_end j ω * (ρ j ω cyl).toReal = ∏ i, F_cont j z i ω`, use `hρ_m` + measurability of `w_end`!
      have hwend_m : Measurable (w_end j) := by
        refine Finset.measurable_prod Finset.univ fun i _ => ?_
        have hmid_pos : 0 < ((j i : ℝ) + 1) * β - 2 * h := by
          have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j i)]
          linarith only [hh, h4h, mul_le_mul_of_nonneg_right this hβ.le]
        have heq : (fun ω => (ν {ξ | rw (left ω i) ξ (((j i : ℝ) + 1) * β - 2 * h) = right ω i h}).toReal) =
            fun ω => TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h)
              (fun k => right ω i h k - left ω i k) := by
          funext ω
          exact rw_prob_eq_kernel Ξ ν N_p hNm hN0 hNlaw (left ω i) (right ω i h) hmid_pos
        rw [heq]
        have hpair : Measurable (fun ω => (left ω i, right ω i h)) :=
          (hπm h (a i)).prodMk (measurable_right_eval π hπm β h (b i))
        let g := fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
          TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h) (fun k => p.2 k - p.1 k)
        have hg : Measurable (g ∘ (fun ω => (left ω i, right ω i h))) :=
          (measurable_of_countable g).comp hpair
        exact hg
      have hcyl_m : MeasurableSet {y : Fin r → ℚ → Fin d → ℤ | ∀ i : Fin r, ∀ q ∈ Q,
          y i q = (if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)} := by
        have heq : {y : Fin r → ℚ → Fin d → ℤ | ∀ i : Fin r, ∀ q ∈ Q,
            y i q = (if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)} =
            ⋂ i : Fin r, ⋂ q ∈ Q, (fun y : Fin r → ℚ → Fin d → ℤ => y i q) ⁻¹'
              {if hq : q ∈ Q then z i ⟨q, hq⟩ else 0} := by
          ext y; simp
        rw [heq]
        exact MeasurableSet.iInter fun i => Finset.measurableSet_biInter Q fun q _ =>
          ((measurable_pi_apply q).comp (measurable_pi_apply i)) (MeasurableSet.singleton _)
      have hprod_eq : (fun ω => ∏ i : Fin r, F_cont j z i ω) =
          fun ω => w_end j ω * (ρ j ω {y | ∀ i : Fin r, ∀ q ∈ Q,
            y i q = (if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)}).toReal := by
        funext ω
        rw [hρ_cyl j ω (fun _ => Q) (fun i q => if hq : q ∈ Q then z i ⟨q, hq⟩ else 0)]
        dsimp only [w_end]; rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        have hmid_pos : 0 < ((j i : ℝ) + 1) * β - 2 * h := by
          have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j i)]
          linarith only [hh, h4h, mul_le_mul_of_nonneg_right this hβ.le]
        have hden_pos : 0 < (ν {ξ | rw (left ω i) ξ (((j i : ℝ) + 1) * β - 2 * h) = right ω i h}).toReal := by
          exact lt_of_lt_of_eq (kernel_pos hmid_pos _)
            (rw_prob_eq_kernel Ξ ν N_p hNm hN0 hNlaw (left ω i) (right ω i h) hmid_pos).symm
        rw [mul_div_cancel₀ _ hden_pos.ne']
        dsimp only [F_cont]; congr 2; ext ξ; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨he, hq⟩; exact ⟨he, fun q hqQ => by simpa [hqQ] using hq ⟨q, hqQ⟩⟩
        · rintro ⟨he, hq⟩; exact ⟨he, fun q => by simpa [q.2] using hq q.1 q.2⟩
      rw [hprod_eq]
      exact hwend_m.mul ((hρ_m j _ hcyl_m).ennreal_toReal)
    -- Per `(j, z)` integral comparison between `∫ ∏ i, F_cont j z i ω` and `∑ ωe, edgeMass ωe * ∏ i, refDiscFactor ...`
    let η_rw : ℝ := (r : ℝ) * (((Q.card : ℝ) + 1) * (d : ℝ) *
      (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ))))
    have hη_le : η_rw ≤ ε / (4 * M_S) := by
      have hL_part : (r : ℝ) * (((Q.card : ℝ) + 1) * (d : ℝ) * (4 * ((N_ent : ℝ) * β) / (L : ℝ))) ≤
          ε / (8 * M_S) := by
        have hCL : C_rw_L + 1 ≤ (L : ℝ) :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
        have h1 : 8 * M_S * (r : ℝ) * ((Q.card : ℝ) + 1) * (d : ℝ) * (4 * ((N_ent : ℝ) * β)) ≤
            ε * (L : ℝ) := by
          have := (div_le_iff₀ hε).mp (by linarith : C_rw_L ≤ (L : ℝ)); linarith
        have hrew : (r : ℝ) * (((Q.card : ℝ) + 1) * (d : ℝ) * (4 * ((N_ent : ℝ) * β) / (L : ℝ))) =
            ((r : ℝ) * ((Q.card : ℝ) + 1) * (d : ℝ) * (4 * ((N_ent : ℝ) * β))) / (L : ℝ) := by ring
        rw [hrew, div_le_div_iff₀ hLpos (by positivity)]; linarith
      have hN_part : (r : ℝ) * (((Q.card : ℝ) + 1) * (d : ℝ) *
          (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 6 * (β / (N : ℝ)))) ≤ ε / (8 * M_S) := by
        have hNR : N_rw + 1 ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
        have h1 : 8 * M_S * (r : ℝ) * ((Q.card : ℝ) + 1) * (d : ℝ) * (8 * (N_ent : ℝ) * β ^ 2 + 6 * β) ≤
            ε * (N : ℝ) := by
          have := (div_le_iff₀ hε).mp (by linarith : N_rw ≤ (N : ℝ)); linarith
        have hrew : (r : ℝ) * (((Q.card : ℝ) + 1) * (d : ℝ) *
            (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 6 * (β / (N : ℝ)))) =
            ((r : ℝ) * ((Q.card : ℝ) + 1) * (d : ℝ) * (8 * (N_ent : ℝ) * β ^ 2 + 6 * β)) / (N : ℝ) := by ring
        rw [hrew, div_le_div_iff₀ hNpos (by positivity)]; linarith
      have heps : ε / (8 * M_S) + ε / (8 * M_S) = ε / (4 * M_S) := by
        field_simp <;> ring
      dsimp only [η_rw]; linarith only [hN_part, hL_part, heps]
    have hper_jz : ∀ j ∈ J_trunc, ∀ z ∈ S_j j,
        |(∫ ω, ∏ i : Fin r, F_cont j z i ω ∂μ) -
          ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe *
            ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωe ωe| ≤
          η_rw + 2 * (μ Bad).toReal := by
      intro j hj z hz
      have hjsum := (Finset.mem_filter.mp hj).2
      obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hz
      have ⟨hpS, _⟩ := Finset.mem_filter.mp hp_filt
      have hpt : ∀ ω, ω ∉ Bad →
          |(∏ i : Fin r, F_cont j p.2 i ω) -
            ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j p.2 i (disc ω) (disc ω)| ≤ η_rw := by
        intro ω hnotBad
        have hok := hBad_ok ω hnotBad
        have htele := abs_prod_sub_prod_le_fin'
          (fun i : Fin r => F_cont j p.2 i ω)
          (fun i : Fin r => refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j p.2 i (disc ω) (disc ω))
          (fun i => ⟨ENNReal.toReal_nonneg, by
            exact measureReal_le_one (μ := ν)⟩)
          (fun i => ⟨refDiscFactor_nonneg hL hd hN hβ r_h hrh1 h4rh a b Q j p.2 i _ _,
            refDiscFactor_le_one hL hd hN hβ r_h hrh1 h4rh a b Q j p.2 i _ _⟩)
        refine htele.trans ?_
        have hper_i : ∀ i : Fin r,
            |F_cont j p.2 i ω - refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j p.2 i (disc ω) (disc ω)| ≤
              ((Q.card : ℝ) + 1) * (d : ℝ) *
                (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ))) := by
          intro i
          have hji_le : j i + 1 ≤ N_ent :=
            (Finset.single_le_sum (f := fun i' : Fin r => j i' + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)).trans hjsum
          have hL_ok := hok.2.2.1 h (Finset.mem_insert_self h _) (a i) (hT_init (a i) (habT i).1) 0 hNe1
          have hxL_cube : left ω i ∈ cubeZ (0 : Fin d → ℤ) R_box := by
            simpa [left, orbit, Function.iterate_zero_apply] using hL_ok.1
          have huL : redT (L := L) (left ω i) = uEnd hL hd hN r_h (disc ω) (redT (L := L) (a i)) := by
            have h2 := hL_ok.2; simp only [orbit, Function.iterate_zero_apply] at h2
            rw [uEnd_eq_segPermE hL hd hN (r_h := r_h) (by omega)]
            have hmin : min (N - 1) (Nat.floor (h * (N : ℝ) / β)) = r_h := min_eq_right (by omega)
            refine h2.trans ?_
            congr 2 <;> rw [hmin]
          have hR_ok := hok.2.2.2 h (Finset.mem_insert_self h _) r_h hrh1 (by omega) le_rfl i
          have hxR_cube : right ω i h ∈ cubeZ (0 : Fin d → ℤ) R_box := hR_ok.1
          have hvR : redT (L := L) (right ω i h) = vEnd hL hd hN r_h hrh1 (by omega) (disc ω) (redT (L := L) (b i)) :=
            hR_ok.2
          refine ref_single_track_approx hL hL4 hd hN hβ hh h4h hrh1 rfl h4rh h4Rbox_lt_L
            Ξ ν N_p hNm hN0 hNmono hNlaw a b Q j i hji_le p.2
            (fun q => by
              rw [mem_cubeZ_zero_iff]; intro k
              have ⟨h1, h2⟩ := mem_cubeZ_zero_iff.mp (hS_init p hpS i q) k; omega)
            (left ω i) (right ω i h) hxL_cube hxR_cube
            (fun q => π (max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ))) ω (a i))
            (fun q => right ω i (((j i : ℝ) + 1) * β - max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ))))
            (disc ω) huL hvR ?_ ?_ (hgap_h_ok j hj i) hgap_qq_ok
          · intro q ht_le
            set t := max 0 (min (((j i : ℝ) + 1) * β) (q.1 : ℝ))
            have ht_Ft : t ∈ F_t := Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(j, i, q.1), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨Finset.mem_univ i, q.2⟩⟩, ht_le⟩, rfl⟩))
            have hfwd := hok.2.2.1 t ht_Ft (a i) (hT_init (a i) (habT i).1) 0 hNe1
            simp only [orbit, Function.iterate_zero_apply] at hfwd
            refine ⟨hfwd.1, ?_⟩
            rw [hfwd.2]
            have hfl_le : Nat.floor (t * (N : ℝ) / β) ≤ r_h :=
              Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hNpos.le) hβ.le)
            have hmin : min (N - 1) (Nat.floor (t * (N : ℝ) / β)) = min r_h (Nat.floor (t * (N : ℝ) / β)) := by
              rw [min_eq_right (by omega), min_eq_right hfl_le]
            have hlen : 0 + 2 * d * r_h ≤ numLayers d N := by
              rw [zero_add]; exact Nat.mul_le_mul_left (2 * d) (show r_h ≤ N by omega)
            have hseq : fwdEndSeq hd hN r_h = fun m : Fin (2 * d * r_h) =>
                ⟨0 + m.val, by omega⟩ := by
              funext m; apply Fin.ext
              rw [fwdEndSeq_val hd hN (r_h := r_h) (by omega)]; exact (zero_add _).symm
            rw [hseq, seqWalk_fwd_eq_segPermE hL hd (disc ω) 0 (2 * d * r_h)
              hlen (redT (L := L) (a i)) _ (Nat.mul_le_mul_left _ (min_le_left _ _))]
            congr 2; rw [hmin]
          · intro q h1 h2
            set time := ((j i : ℝ) + 1) * β
            set t := max 0 (min time (q.1 : ℝ))
            have ht_le : t ≤ time := max_le (by positivity) (min_le_left _ _)
            rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
            · have hsub0 : time - t = 0 := by linarith
              rw [hsub0]
              have hr0 : right ω i 0 = b i := by dsimp only [right]; simp
              rw [hr0]
              refine ⟨hT_box (b i) (habT i).2, (seqWalk_at_zero ?_).symm⟩
              simp
            · set u := time - t
              have hu_Fu : u ∈ F_u := Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨(j, i, q.1), Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨Finset.mem_univ i, q.2⟩⟩,
                    h1, h2, ht_lt⟩, rfl⟩)
              have hfl_le : Nat.floor (u * (N : ℝ) / β) ≤ r_h :=
                Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hNpos.le) hβ.le)
              have hbwd := hok.2.2.2 u hu_Fu r_h hrh1 (by omega) hfl_le i
              refine ⟨hbwd.1, hbwd.2.trans ?_⟩
              congr 1; rw [min_eq_right hfl_le]
        calc ∑ i : Fin r, _ ≤ ∑ _ : Fin r, (((Q.card : ℝ) + 1) * (d : ℝ) *
              (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * ((N_ent : ℝ) * β) / (L : ℝ) + 6 * (β / (N : ℝ)))) :=
              Finset.sum_le_sum fun i _ => hper_i i
          _ = η_rw := by dsimp only [η_rw]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdisc_m : Measurable (fun ω =>
          ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j p.2 i (disc ω) (disc ω)) := by
        let g := fun ωe : EdgeCfg d L N hd => ∏ i : Fin r,
          refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j p.2 i ωe ωe
        have hdisc : Measurable disc := measurable_to_countable' fun ωe => (hdisc_law ωe).2
        have hg : Measurable (g ∘ disc) := (measurable_of_countable g).comp hdisc
        exact hg
      have hfc_b : ∀ ω, |∏ i : Fin r, F_cont j p.2 i ω| ≤ 1 := fun ω => by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => by
          exact measureReal_le_one (μ := ν))
      have hfd_b : ∀ ω, |∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j p.2 i (disc ω) (disc ω)| ≤ 1 :=
        fun ω => by
          rw [abs_of_nonneg (Finset.prod_nonneg fun i _ =>
            refDiscFactor_nonneg hL hd hN hβ r_h hrh1 h4rh a b Q j p.2 i _ _)]
          exact Finset.prod_le_one₀
            (fun i _ => refDiscFactor_nonneg hL hd hN hβ r_h hrh1 h4rh a b Q j p.2 i _ _)
            (fun i _ => refDiscFactor_le_one hL hd hN hβ r_h hrh1 h4rh a b Q j p.2 i _ _)
      have h1 := integral_le_of_not_bad μ (M := 1) (η := η_rw) zero_le_one (by dsimp only [η_rw]; positivity)
        (hFcont_m j hj p.2 hz) hdisc_m hfc_b hfd_b Bad
        (fun ω hnb => by linarith [(abs_le.mp (hpt ω hnb)).2])
      have h2 := integral_le_of_not_bad μ (M := 1) (η := η_rw) zero_le_one (by dsimp only [η_rw]; positivity)
        hdisc_m (hFcont_m j hj p.2 hz) hfd_b hfc_b Bad
        (fun ω hnb => by linarith [(abs_le.mp (hpt ω hnb)).1])
      rw [integral_comp_disc μ disc hdisc_law (fun ωe => ∏ i : Fin r,
        refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j p.2 i ωe ωe)] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Exact algebraic identity expanding discrete `refDiscFactor` sum to `MidBits` sum over `lapTuples`!
    have hexpand_j : ∀ j ∈ J_trunc,
        (∑ z ∈ S_j j, ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe *
          ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωe ωe) =
        ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ (toLap j),
          if MatchEnd hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j) ωL ωR B ∧
             (∀ hjA : toLap j ∈ lapTuples A₀ N_ent,
               PD (toLap j) (refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
                 (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B)) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ (toLap j) B
          else 0 := by
      intro j hj
      have hjA : toLap j ∈ lapTuples A₀ N_ent := htoLap_mem j hj
      -- Swap `∑ z` and `∑ ωe`, then apply `edgeExp_bandLR_factor`!
      rw [Finset.sum_comm]
      have hpull : (∑ ωe : EdgeCfg d L N hd, ∑ z ∈ S_j j, edgeMass β ωe *
            ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωe ωe) =
          ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe *
            (∑ z ∈ S_j j, ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωe ωe) := by
        apply Finset.sum_congr rfl; intro ωe _; rw [← Finset.mul_sum]
      rw [hpull]
      rw [edgeExp_bandLR_factor β (by omega : 2 * r_h ≤ N)
        (fun ωL ωR => ∑ z ∈ S_j j, ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωL ωR)
        (fun ω₁ ω₂ ωR hag => Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun i _ =>
          refDiscFactor_depends_L hL hd hN β h r_h hrh1 h4rh a b Q j z i hag)
        (fun ωL ω₁ ω₂ hag => Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun i _ =>
          refDiscFactor_depends_R hL hd hN β h r_h hrh1 h4rh a b Q j z i hag)]
      apply Finset.sum_congr rfl; intro ωL _
      apply Finset.sum_congr rfl; intro ωR _
      -- Expand each `z ∈ S_j j` product of sums into `∑ B : MidBits`
      have hper_z : ∀ z ∈ S_j j,
          (∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωL ωR) =
          ∑ B : MidBits d L N r_h A₀ (toLap j),
            if MatchEnd hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j) ωL ωR B ∧
               (∀ (i : Fin r) (q : ↥Q),
                 refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
                   (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B (eA0 i)
                   (discStepIdx β h d N r_h j i q.1) = redT (L := L) (z i q)) then
              midBitMass β r_h A₀ (toLap j) B
            else 0 := by
        intro z _
        -- Reindex `∏ i : Fin r` to `∏ u : ↥A₀` via `eA0` so `midLen d N r_h (toLap j u)` matches `MidBits`!
        have hrew_u : ∀ u : ↥A₀,
            refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z (eA0.symm u) ωL ωR =
            ∑ bits : Fin (midLen d N r_h (toLap j u)) → Bool,
              if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL u.1) bits
                    (midLen d N r_h (toLap j u)) le_rfl =
                  vEnd hL hd hN r_h hrh1 (by omega) ωR (φ₀ u.1) ∧
                 (∀ q : ↥Q,
                   let i := eA0.symm u
                   let time := ((j i : ℝ) + 1) * β
                   let t := max 0 (min time (q.1 : ℝ))
                   if t ≤ h then
                     seqWalk hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) (a i))
                       (2 * d * min r_h (Nat.floor (t * (N : ℝ) / β)))
                       (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)
                   else if time - h ≤ t then
                     seqWalk hL hd ωR (bwdEndSeq hd hN r_h hrh1 (by omega)) (redT (L := L) (b i))
                       (2 * d * min r_h (Nat.floor ((time - t) * (N : ℝ) / β)))
                       (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z i q)
                   else
                     ∃ hk : discStepIdx β h d N r_h j i q.1 - 2 * d * r_h ≤ midLen d N r_h (toLap j u),
                       midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL u.1) bits
                         (discStepIdx β h d N r_h j i q.1 - 2 * d * r_h) hk = redT (L := L) (z i q)) then
                singleMidMass β N bits
              else 0 := by
          intro u
          have hu_eq : u.1 = redT (L := L) (a (eA0.symm u)) := by
            have := congrArg Subtype.val (Equiv.apply_symm_apply eA0 u)
            exact this.symm
          have hφu : φ₀ u.1 = redT (L := L) (b (eA0.symm u)) := by rw [hu_eq, hφ0_a]
          dsimp only [refDiscFactor]
          rw [hφu, hu_eq]
          by_cases hend : (∀ q : ↥Q, max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
              seqWalk hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) (a (eA0.symm u)))
                (2 * d * min r_h (Nat.floor (max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) * (N : ℝ) / β)))
                (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z (eA0.symm u) q)) ∧
            (∀ q : ↥Q, ¬ max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
              ((j (eA0.symm u) : ℝ) + 1) * β - h ≤ max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) →
              seqWalk hL hd ωR (bwdEndSeq hd hN r_h hrh1 (by omega)) (redT (L := L) (b (eA0.symm u)))
                (2 * d * min r_h (Nat.floor ((((j (eA0.symm u) : ℝ) + 1) * β - max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ))) * (N : ℝ) / β)))
                (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z (eA0.symm u) q))
          · rw [if_pos hend, one_mul]
            apply Finset.sum_congr rfl; intro bits _
            have hiff : (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a (eA0.symm u)))) bits
                  (midLen d N r_h (toLap j u)) le_rfl =
                vEnd hL hd hN r_h hrh1 (by omega) ωR (redT (L := L) (b (eA0.symm u))) ∧
                ∀ q : ↥Q, ¬ max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h →
                  ¬ ((j (eA0.symm u) : ℝ) + 1) * β - h ≤ max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) →
                  ∃ hk, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a (eA0.symm u)))) bits
                    (discStepIdx β h d N r_h j (eA0.symm u) q.1 - 2 * d * r_h) hk = redT (L := L) (z (eA0.symm u) q)) ↔
              (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a (eA0.symm u)))) bits
                  (midLen d N r_h (toLap j u)) le_rfl =
                vEnd hL hd hN r_h hrh1 (by omega) ωR (redT (L := L) (b (eA0.symm u))) ∧
                ∀ q : ↥Q,
                  if max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) ≤ h then
                    seqWalk hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) (a (eA0.symm u)))
                      (2 * d * min r_h (Nat.floor (max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) * (N : ℝ) / β)))
                      (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z (eA0.symm u) q)
                  else if ((j (eA0.symm u) : ℝ) + 1) * β - h ≤ max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ)) then
                    seqWalk hL hd ωR (bwdEndSeq hd hN r_h hrh1 (by omega)) (redT (L := L) (b (eA0.symm u)))
                      (2 * d * min r_h (Nat.floor ((((j (eA0.symm u) : ℝ) + 1) * β - max 0 (min (((j (eA0.symm u) : ℝ) + 1) * β) (q.1 : ℝ))) * (N : ℝ) / β)))
                      (Nat.mul_le_mul_left _ (min_le_left _ _)) = redT (L := L) (z (eA0.symm u) q)
                  else
                    ∃ hk, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL (redT (L := L) (a (eA0.symm u)))) bits
                      (discStepIdx β h d N r_h j (eA0.symm u) q.1 - 2 * d * r_h) hk = redT (L := L) (z (eA0.symm u) q)) := by
              constructor
              · rintro ⟨hm, hq⟩; refine ⟨hm, fun q => ?_⟩
                split_ifs with h1 h2
                · exact hend.1 q h1
                · exact hend.2 q h1 h2
                · exact hq q h1 h2
              · rintro ⟨hm, hq⟩; refine ⟨hm, fun q h1 h2 => ?_⟩
                have := hq q; rw [if_neg h1, if_neg h2] at this; exact this
            exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
          · rw [if_neg hend, zero_mul]
            symm; apply Finset.sum_eq_zero; intro bits _
            rw [if_neg]; rintro ⟨_, hq⟩; apply hend
            refine ⟨fun q h1 => ?_, fun q h1 h2 => ?_⟩
            · have := hq q; rw [if_pos h1] at this; exact this
            · have := hq q; rw [if_neg h1, if_pos h2] at this; exact this
        have hcomp : (∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωL ωR) =
            ∏ u : ↥A₀, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z (eA0.symm u) ωL ωR := by
          rw [← eA0.prod_comp]; apply Finset.prod_congr rfl; intro i _; simp
        rw [hcomp]
        simp_rw [hrew_u]
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro B _
        -- Collapse `∏ u, (if P u then singleMidMass (B u) else 0)` into `if ∀ u, P u then midBitMass B else 0`
        have hprod_ite : ∀ (P : ↥A₀ → Prop) (dec : ∀ u, Decidable (P u)) (R : Prop) (decR : Decidable R),
            ((∀ u : ↥A₀, P u) ↔ R) →
            (∏ u : ↥A₀, @ite ℝ (P u) (dec u) (singleMidMass β N (B u)) 0) =
            @ite ℝ R decR (midBitMass β r_h A₀ (toLap j) B) 0 := by
          intro P dec R decR hiff
          by_cases hall : ∀ u : ↥A₀, P u
          · rw [ite_eq_left (hiff.mp hall)]; unfold midBitMass
            apply Finset.prod_congr rfl; intro u _; rw [ite_eq_left (hall u)]
          · rw [ite_eq_right (mt hiff.mpr hall)]
            obtain ⟨u₀, hu₀⟩ := not_forall.mp hall
            apply Finset.prod_eq_zero (Finset.mem_univ u₀)
            rw [ite_eq_right hu₀]
        refine hprod_ite _ _ _ _ ?_
        constructor
        · intro hall
          refine ⟨fun u => (hall u).1, fun i q => ?_⟩
          have hu := (hall (eA0 i)).2 q
          simp only [Equiv.symm_apply_apply] at hu
          set time := ((j i : ℝ) + 1) * β
          set t := max 0 (min time (q.1 : ℝ))
          by_cases h1 : t ≤ h
          · rw [if_pos h1] at hu
            have hidx : discStepIdx β h d N r_h j i q.1 = 2 * d * min r_h (Nat.floor (t * (N : ℝ) / β)) := by
              dsimp only [discStepIdx]; rw [if_pos h1]
            unfold refFullPath; rw [hidx, dif_pos (Nat.mul_le_mul_left _ (min_le_left _ _))]
            refine Eq.trans ?_ hu
            congr 1 <;> simp only [Equiv.symm_apply_apply, t, time]
          · by_cases h2 : time - h ≤ t
            · rw [if_neg h1, if_pos h2] at hu
              have hidx : discStepIdx β h d N r_h j i q.1 =
                  (j i + 1) * (2 * d * N) - 2 * d * min r_h (Nat.floor ((time - t) * (N : ℝ) / β)) := by
                dsimp only [discStepIdx]; rw [if_neg h1, if_pos h2]
              have hto_i : toLap j (eA0 i) = j i + 1 := by simp [toLap]
              have hφi : φ₀ (eA0 i).1 = redT (L := L) (b i) := hφ0_a i
              rw [hidx, refPath_right (r_h := r_h) (N := N) hto_i (by omega) (Nat.mul_le_mul_left _ (min_le_left _ _)), hφi]
              refine Eq.trans ?_ hu
              congr 1 <;> simp only [Equiv.symm_apply_apply, t, time]
            · rw [if_neg h1, if_neg h2] at hu
              obtain ⟨hk_le, hmid_eq⟩ := hu
              have hp := discStepIdx_mid_props hβ hh hd hN rfl h4rh j i q.1 h1 h2
                (hgap_h_ok j hj i q h1 h2)
              have hto_i : toLap j (eA0 i) = j i + 1 := by simp [toLap]
              have hS : numLayers d N = 2 * d * N := rfl
              have hgt1 : 2 * d * r_h < discStepIdx β h d N r_h j i q.1 := by
                rw [hp.2.2.2.2.2.1]; exact Nat.mul_lt_mul_of_pos_left hp.2.2.2.1 (by positivity)
              have hlt2 : discStepIdx β h d N r_h j i q.1 < toLap j (eA0 i) * numLayers d N - 2 * d * r_h := by
                rw [hp.2.2.2.2.2.1, hto_i, hS, mul_left_comm (j i + 1), ← Nat.mul_sub_left_distrib]
                exact Nat.mul_lt_mul_of_pos_left hp.2.2.2.2.1 (by positivity)
              unfold refFullPath; rw [dif_neg (by omega), dif_neg (by omega)]
              refine Eq.trans ?_ hmid_eq
              congr 1; rw [Equiv.symm_apply_apply]
        · rintro ⟨hmatch, hpath⟩ u
          refine ⟨hmatch u, fun q => ?_⟩
          let i := eA0.symm u
          have hu_eq : eA0 i = u := Equiv.apply_symm_apply eA0 u
          have hpi := hpath i q
          rw [hu_eq] at hpi
          set time := ((j i : ℝ) + 1) * β
          set t := max 0 (min time (q.1 : ℝ))
          split_ifs with h1 h2
          · have hidx : discStepIdx β h d N r_h j i q.1 = 2 * d * min r_h (Nat.floor (t * (N : ℝ) / β)) := by
              dsimp only [discStepIdx]; rw [if_pos h1]
            unfold refFullPath at hpi; rw [hidx, dif_pos (Nat.mul_le_mul_left _ (min_le_left _ _))] at hpi
            have hu1 : u.1 = redT (L := L) (a i) := by rw [← hu_eq]; rfl
            rwa [← hu1]
          · have hidx : discStepIdx β h d N r_h j i q.1 =
                (j i + 1) * (2 * d * N) - 2 * d * min r_h (Nat.floor ((time - t) * (N : ℝ) / β)) := by
              dsimp only [discStepIdx]; rw [if_neg h1, if_pos h2]
            have hto_u : toLap j u = j i + 1 := rfl
            have hφu : φ₀ u.1 = redT (L := L) (b i) := by rw [← hu_eq]; exact hφ0_a i
            rw [hidx, refPath_right (r_h := r_h) (N := N) hto_u (by omega) (Nat.mul_le_mul_left _ (min_le_left _ _)), hφu] at hpi
            exact hpi
          · have hp := discStepIdx_mid_props hβ hh hd hN rfl h4rh j i q.1 h1 h2
              (hgap_h_ok j hj i q h1 h2)
            have hto_u : toLap j u = j i + 1 := rfl
            have hS : numLayers d N = 2 * d * N := rfl
            have hgt1 : 2 * d * r_h < discStepIdx β h d N r_h j i q.1 := by
              rw [hp.2.2.2.2.2.1]; exact Nat.mul_lt_mul_of_pos_left hp.2.2.2.1 (by positivity)
            have hlt2 : discStepIdx β h d N r_h j i q.1 < toLap j u * numLayers d N - 2 * d * r_h := by
              rw [hp.2.2.2.2.2.1, hto_u, hS, mul_left_comm (j i + 1), ← Nat.mul_sub_left_distrib]
              exact Nat.mul_lt_mul_of_pos_left hp.2.2.2.2.1 (by positivity)
            unfold refFullPath at hpi; rw [dif_neg (by omega), dif_neg (by omega)] at hpi
            exact ⟨by unfold midLen; dsimp only [i] at hlt2; omega, hpi⟩
      rw [Finset.sum_congr rfl hper_z, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro B _
      -- Disjointness across `z ∈ S_j j` via `redT_inj_on_cubeZ`!
      have hdisj_B : ∀ z₁ ∈ S_j j, ∀ z₂ ∈ S_j j,
          (∀ (i : Fin r) (q : ↥Q),
            refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
              (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B (eA0 i)
              (discStepIdx β h d N r_h j i q.1) = redT (L := L) (z₁ i q)) →
          (∀ (i : Fin r) (q : ↥Q),
            refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
              (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B (eA0 i)
              (discStepIdx β h d N r_h j i q.1) = redT (L := L) (z₂ i q)) →
          z₁ = z₂ := by
        intro z₁ hz₁ z₂ hz₂ h1 h2
        obtain ⟨p₁, hp1, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨p₂, hp2, rfl⟩ := Finset.mem_image.mp hz₂
        funext i q
        have hbox1 : p₁.2 i q ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          rw [mem_cubeZ_zero_iff]; intro k
          have ⟨a1, a2⟩ := mem_cubeZ_zero_iff.mp (hS_init p₁ (Finset.mem_filter.mp hp1).1 i q) k; omega
        have hbox2 : p₂.2 i q ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          rw [mem_cubeZ_zero_iff]; intro k
          have ⟨a1, a2⟩ := mem_cubeZ_zero_iff.mp (hS_init p₂ (Finset.mem_filter.mp hp2).1 i q) k; omega
        exact redT_inj_on_cubeZ h2Rbox_lt_L hbox1 hbox2 ((h1 i q).symm.trans (h2 i q))
      have hPdisc_iff : (∀ hjA' : toLap j ∈ lapTuples A₀ N_ent,
            PD (toLap j) (refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
              (fun x => ((mem_lapTuples.mp hjA').1 x).1) ωL ωR B)) ↔
          ∃ z ∈ S_j j, ∀ (i : Fin r) (q : ↥Q),
            refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
              (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B (eA0 i)
              (discStepIdx β h d N r_h j i q.1) = redT (L := L) (z i q) := by
        rw [hPD]; dsimp only [P_disc]; rw [hfrom_to]
        exact ⟨fun h => h hjA, fun h _ => h⟩
      by_cases hcond : MatchEnd hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j) ωL ωR B ∧
          (∃ z ∈ S_j j, ∀ (i : Fin r) (q : ↥Q),
            refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ (toLap j)
              (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B (eA0 i)
              (discStepIdx β h d N r_h j i q.1) = redT (L := L) (z i q))
      · obtain ⟨hm, z₀, hz₀, hpath₀⟩ := hcond
        rw [if_pos ⟨hm, hPdisc_iff.mpr ⟨z₀, hz₀, hpath₀⟩⟩]
        rw [Finset.sum_eq_single z₀]
        · rw [if_pos ⟨hm, hpath₀⟩]
        · intro z hz hne
          rw [if_neg]; · ring
          rintro ⟨_, hpathz⟩; exact hne (hdisj_B z hz z₀ hz₀ hpathz hpath₀)
        · intro hnot; exact (hnot hz₀).elim
      · rw [if_neg (fun h => hcond ⟨h.1, hPdisc_iff.mp h.2⟩)]
        apply Finset.sum_eq_zero; intro z hz
        rw [if_neg (fun h => hcond ⟨h.1, z, hz, h.2⟩)]; ring
    -- Combine `hcont_cancel`, `hper_jz`, and `hexpand_j` across all `j ∈ J_trunc`!
    have hreindex_lap :
        (∑ jA ∈ lapTuples A₀ N_ent,
          ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ jA,
            if MatchEnd hL hd hN r_h hrh1 (by omega) A₀ φ₀ jA ωL ωR B ∧
               (∀ hjA : jA ∈ lapTuples A₀ N_ent,
                 PD jA (refFullPath hL hd hN r_h hrh1 (by omega) A₀ φ₀ jA
                   (fun x => ((mem_lapTuples.mp hjA).1 x).1) ωL ωR B)) then
              edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ jA B
            else 0) =
        ∑ j ∈ J_trunc, ∑ z ∈ S_j j, ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe *
          ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωe ωe := by
      symm
      refine Finset.sum_bij (fun j _ => toLap j) (fun j hj => htoLap_mem j hj)
        (fun j₁ _ j₂ _ heq => by rw [← hfrom_to j₁, ← hfrom_to j₂, heq])
        (fun jA hjA => ⟨fromLap jA, hfromLap_mem jA hjA, hto_from jA hjA⟩)
        (fun j hj => hexpand_j j hj)
    rw [hreindex_lap]
    have hcont_sum_eq : (∑ j ∈ J_trunc, ∫ ω, w_end j ω *
          (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ) =
        ∑ j ∈ J_trunc, ∑ z ∈ S_j j, ∫ ω, ∏ i : Fin r, F_cont j z i ω ∂μ := by
      apply Finset.sum_congr rfl; intro j hj
      simp_rw [hcont_cancel j hj]
      exact integral_finsetSum (μ := μ) (f := fun z ω => ∏ i : Fin r, F_cont j z i ω) (S_j j) fun z hz =>
        Integrable.of_bound (hFcont_m j hj z hz).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)]
          exact Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => by
            exact measureReal_le_one (μ := ν)))
    rw [hcont_sum_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard_sum : (∑ j ∈ J_trunc, (S_j j).card) ≤ S_trunc.card := by
      have hsub : J_trunc.biUnion (fun j => (S_j j).image (fun z => (j, z))) ⊆ S_trunc := by
        intro p hp
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hpj
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hz
        have ⟨hp'S, hp'1⟩ := Finset.mem_filter.mp hp'
        rw [← hp'1]; exact hp'S
      have hdisj_j : Set.PairwiseDisjoint (J_trunc : Set (Fin r → ℕ))
          (fun j => (S_j j).image (fun z => (j, z))) := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨z₂, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.fst h2).symm
      calc ∑ j ∈ J_trunc, (S_j j).card
          = ∑ j ∈ J_trunc, ((S_j j).image (fun z => (j, z))).card := by
            apply Finset.sum_congr rfl; intro j _
            exact (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).symm
        _ = (J_trunc.biUnion (fun j => (S_j j).image (fun z => (j, z)))).card :=
            (Finset.card_biUnion hdisj_j).symm
        _ ≤ S_trunc.card := Finset.card_le_card hsub
    calc ∑ j ∈ J_trunc, |(∑ z ∈ S_j j, ∫ ω, ∏ i : Fin r, F_cont j z i ω ∂μ) -
            (∑ z ∈ S_j j, ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe *
              ∏ i : Fin r, refDiscFactor hL hd hN β h r_h hrh1 h4rh a b Q j z i ωe ωe)|
        ≤ ∑ j ∈ J_trunc, ∑ z ∈ S_j j, (η_rw + 2 * (μ Bad).toReal) := by
          apply Finset.sum_le_sum; intro j hj
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => hper_jz j hj z hz)
      _ = ((∑ j ∈ J_trunc, (S_j j).card : ℕ) : ℝ) * (η_rw + 2 * (μ Bad).toReal) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (S_trunc.card : ℝ) * (η_rw + 2 * (μ Bad).toReal) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sum)
            (add_nonneg (by dsimp only [η_rw]; positivity) (by positivity))
      _ ≤ M_S * (ε / (4 * M_S) + 2 * (ε / (8 * M_S))) :=
          mul_le_mul (by dsimp only [M_S]; linarith) (add_le_add hη_le (by linarith))
            (add_nonneg (by dsimp only [η_rw]; positivity) (by positivity)) hMS_pos.le
      _ ≤ ε := by
          have h1 : M_S * (ε / (4 * M_S) + 2 * (ε / (8 * M_S))) = ε / 2 := by
            field_simp [hMS_pos.ne'] <;> ring
          linarith

end
end TothJBE
