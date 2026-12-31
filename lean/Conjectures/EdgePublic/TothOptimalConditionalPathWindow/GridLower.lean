import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingRateControl
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.GridRecords
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TwoPointCoupling

namespace TothOCW
open MeasureTheory
open scoped Classical

noncomputable section

def goodGridLap {d : ℕ} {Ξ : Type} (Nproc : GridDir d → ℝ → Ξ → ℕ)
    (β : ℝ) (x y : Fin d → ℤ) (B : Set (PathSpace d)) (n M K j : ℕ) : Set Ξ :=
  {ξ | GoodRW Nproc x y β n (M+2) K j ξ ∧ gridWalk Nproc x ξ ((j : ℝ)*β) = y ∧
    recYFn Nproc β x j ξ ∈ B}

section
variable {d : ℕ} {β η : ℝ} {M K n j H : ℕ}
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
  (ν : Measure Ξ) [IsProbabilityMeasure ν] (Nproc : GridDir d → ℝ → Ξ → ℕ)
  (hNm : ∀ e t, Measurable (Nproc e t))
  (h0 : ∀ δ ξ, Nproc δ 0 ξ = 0)
  (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ))
  (hNlaw : ∀ (n : ℕ) (e : Fin n → GridDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i) →
    (∀ i l, i ≠ l → e i = e l → b i ≤ a l ∨ b l ≤ a i) →
    (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
      ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
  {x y : Fin d → ℤ}
include hNm h0 hmon hNlaw

set_option maxHeartbeats 600000 in
lemma grid_lower_fixed {N L R : ℕ} [NeZero L] (hd : 0 < d) (hL : Even L) (hN : 0 < N)
    (hb : 1 ≤ β) (hM : 4 ≤ M) (hxy : x ≠ y) (hKL : 4*K < L) (hR : 2*R < L)
    (hx : rhoZ x 0 + K ≤ (R : ℝ)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hshort : 1/2 ≤ (1-q)^H) (hη : 0 ≤ η) (hη' : 2*η ≤ 1)
    (hret : ∀ γ : GoodTraj d L N j hL hd hN (redT x) (redT y) M K, γ.remReturnRateStep2 β q ≤ η)
    {S : Finset ℚ} (hS : ∀ t ∈ S,
      let v := min (j : ℝ) (max 0 (t : ℝ))
      ∃ r : ℕ, r ≤ N ∧ (v - (⌊v⌋₊ : ℝ)) * (N : ℝ) = r ∧ (⌊v⌋₊ = j → r = 0))
    (P : ℕ → (S → Fin d → ℤ) → Prop)
    (disc : Ω → EdgeCfg d L N hd)
    (hdist : ∀ z, MeasurableSet {ω | disc ω = z} ∧ (μ {ω | disc ω = z}).toReal = edgeMass β z)
    (bad : Set Ω) (ha : ∀ ω ∉ bad, GridAgrees hL hd N R (H+j+1) perm β x ω (disc ω)) :
    let B : Set (PathSpace d) := {p | P p.1 (fun t => p.2 t.val)}
    (1-2*η) * ν.real (goodGridLap Nproc β x y B n M K j) ≤
      μ.real (gridHitSet perm β x y B j H) + μ.real bad + (j : ℝ) * (2 * (d : ℝ) * β) ^ 2 / N := by
  intro B
  have hb0 : 0 < β := by linarith
  set A := goodGridLap Nproc β x y B n M K j
  let U := {ξ | ξ ∈ A ∧ GridSimple Nproc β N j ξ}
  let C := gridCounts (j := j) (N := N) Nproc β
  let E := gridHitSet perm β x y B j H
  have hm : 0 ≤ 1-2*η := by linarith
  have hv (u : U) := grid_trajectory hd hL hN hmon h0 hb u.2.1.1 u.2.1.2.1 hxy hM hKL u.2.2
  choose γ hγ using hv
  let T := fun u : U => {ω | (γ u).lateGridEvent H (disc ω)}
  have htrans : (1-2*η) * ν.real U ≤ μ.real (E ∪ bad) := by
    refine grid_disjoint_transfer μ ν U _ C
      (grid_counts_finite Nproc β U (fun _ h => h.2)) hm T ?_ ?_
    · intro u
      obtain ⟨hTm,hTe⟩ := grid_measure_disc μ disc hdist ((γ u).lateGridEvent H)
      refine ⟨hTm,?_,?_⟩
      · intro ω hω
        by_cases h : ω ∈ bad
        · exact Or.inr h
        · exact Or.inl (grid_hit_of_late (γ u) hω (ha ω h) hR hx hmon h0 hb0 u.2.1.1
            u.2.1.2.1 (hγ u).2 hS (P := P) u.2.1.2.2)
      · have hmass : ν.real {ξ | C ξ = C u.val} ≤ (γ u).ordWeight β := by
          rw [(hγ u).1]
          exact grid_pattern_mass ν Nproc hNlaw hb0 hN (C u.val) u.2.2
        exact (mul_le_mul_of_nonneg_left hmass hm).trans
          (((γ u).lateGrid_mass H hb0 hq0 hq1 hshort η (hret _)).trans_eq hTe.symm)
    · intro u v ω hu hv
      exact grid_counts_eq_of_realized hmon h0 hb hKL u.2.1.1 v.2.1.1 u.2.2 v.2.2
        (hγ u).2 (hγ v).2 (z := disc ω) hu.1 hv.1
  have hsub : A ⊆ U ∪ {ξ | ¬ GridSimple Nproc β N j ξ} := by
    intro ξ h
    by_cases h' : GridSimple Nproc β N j ξ
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr h'
  have hsum := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)
  have hbad := grid_simple_loss ν Nproc hNlaw hNm hb0 hN j
  have hle : ν.real A ≤ ν.real U + (j : ℝ) * (2 * (d : ℝ) * β)^2 / N := by
    change ν.real {ξ | ¬ GridSimple Nproc β N j ξ} ≤ _ at hbad
    linarith only [hsum,hbad]
  have hloss := mul_le_of_le_one_left
    (by positivity : 0 ≤ (j : ℝ) * (2 * (d : ℝ) * β)^2 / N) (by linarith : 1-2*η ≤ 1)
  linarith only [mul_le_mul_of_nonneg_left hle hm, htrans.trans (measureReal_union_le E bad), hloss]


set_option maxHeartbeats 600000 in
lemma grid_lower_lap (hd : 0 < d) (hb : 1 ≤ β) (hM : 4 ≤ M) (hxy : x ≠ y)
    (hη : 0 ≤ η) (hη' : 2*η ≤ 1) (hrate : RemRateControl hd β M K η)
    (hπm : ∀ t z, Measurable (fun ω => perm t ω z))
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, perm t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (B : Set (PathSpace d)) (hB : IsFinCyl B) (n j : ℕ) :
    (1-2*η) * ν.real (goodGridLap Nproc β x y B n M K j) ≤
      μ.real (gridFullHit perm β x y B j) := by
  apply gridHit_limit μ hπm (isFinCyl_measurable hB)
  intro H
  apply le_of_forall_pos_le_add
  intro ε hε
  have hb0 : 0 < β := by linarith
  let R₀ := ⌈rhoZ x 0 + K⌉₊
  have hx : rhoZ x 0 + K ≤ (R₀ : ℝ) := Nat.le_ceil _
  have hx' : x ∈ cubeZ 0 R₀ := mem_cubeZ_iff_rhoZ_le.mpr
    (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hx)
  let D := H+j+1
  obtain ⟨T,U,hT,hU,hcouple⟩ := exists_box_orbit_coupling hd hb0 Ω μ bells hbells_ran hcount_m
    hcount_law perm hπdef R₀ D (by linarith : 0 < ε/2)
  let R := R₀ + D*T*U
  obtain ⟨L₀,hL₀⟩ := hrate H
  let L := 2 * (R + 4*K + L₀ + 3)
  have hL : Even L := even_two_mul _
  letI : NeZero L := ⟨by dsimp [L]; omega⟩
  have hR : 2*(R+2) < L := by dsimp [L]; omega
  obtain ⟨q,b,hq0,hq1,hshort,hret⟩ := hL₀ hL (by dsimp [L]; omega)
  obtain ⟨b',hb',hc⟩ := hcouple hL hR
  obtain ⟨S,P,rfl⟩ := hB
  obtain ⟨m,hm,hmS⟩ := grid_denominator j S
  let C := (j : ℝ) * (2 * (d : ℝ) * β)^2
  let t := ⌈max b (max b' (C/(ε/2)))⌉₊
  let N := (t+1) * (12*m)
  have hN : 0 < N := by unfold N; positivity
  have ht : (t : ℝ) ≤ N := Nat.cast_le.mpr
    ((Nat.le_succ t).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hbN : max b (max b' (C/(ε/2))) ≤ N := (Nat.le_ceil _).trans ht
  obtain ⟨hb1,hb2,hsmall⟩ := (show b ≤ (N : ℝ) ∧ b' ≤ (N : ℝ) ∧ C/(ε/2) ≤ (N : ℝ) by
    simpa only [max_le_iff] using hbN)
  have hN12 : 12 ∣ N := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hNm' : m ∣ N := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hsmall' : C / (N : ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ε/2)] at hsmall
    linarith only [hsmall]
  obtain ⟨hdist,G,Bad,hG,_,hBad,hagree⟩ := hc hN hb2
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u =>
      (roundOf e.1.1 : ℝ) * (β / (N : ℝ)) < u ∧
      u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card)
  have hbad : μ.real (Gᶜ ∪ Bad) ≤ ε/2 := by
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def,hG,ENNReal.toReal_zero,zero_add]
    exact hBad
  have ha : ∀ ω ∉ Gᶜ ∪ Bad, GridAgrees hL hd N R D perm β x ω (disc ω) := by
    intro ω h
    have h₁ : ω ∈ G := by by_contra hn; exact h (Or.inl hn)
    have h₂ : ω ∉ Bad := fun hb => h (Or.inr hb)
    have haux := hagree ω h₁ h₂ x hx'
    have hmono {v : Fin d → ℤ} {k : ℕ} (hk : k ≤ D) (hv : v ∈ cubeZ 0 (R₀ + k*T*U)) :
        v ∈ cubeZ 0 R := by
      rw [mem_cubeZ_iff_rhoZ_le] at hv ⊢
      apply hv.trans
      unfold R
      gcongr
    refine ⟨fun k hk => hmono hk (haux k hk).1, fun k hk => (haux k hk).2.1, ?_⟩
    intro k hk r hr
    have hseg := (haux k hk.le).2.2 hk r hr
    exact ⟨hmono hk hseg.1,hseg.2⟩
  have hfix := grid_lower_fixed (n := n) μ perm ν Nproc hNm h0 hmon hNlaw hd hL hN hb hM hxy
    (by dsimp [L]; omega : 4*K < L) (by omega : 2*R < L) (hx.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
    hq0 hq1 hshort hη hη' (fun γ => hret hN hb1 hN12 γ) (hmS hN hNm') P disc hdist (Gᶜ ∪ Bad) ha
  exact hfix.trans (by linarith only [hbad,hsmall'])

end
end
end TothOCW
