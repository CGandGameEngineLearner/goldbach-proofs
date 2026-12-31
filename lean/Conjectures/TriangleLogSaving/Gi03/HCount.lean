import Conjectures.TriangleLogSaving.Gi03.HPack

/- SPDX-License-Identifier: Apache-2.0
   Based on the packing argument of Goldbach.SingleNGallagherMajorArcGrh
   at 133b0fd6fb. The compact exceptional window belongs to a single
   conductor. The total mass follows by packing at reciprocal height. -/
namespace GIB.Harmonic
open Finset
open scoped Classical

private theorem bins :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q),
      ψ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ T) → ∀ c : ℝ,
      ∑ z ∈ Z.filter (fun z => |z.im - c| ≤ 1),
        (analyticOrderNatAt ψ.LFunction z : ℝ) ≤ C * (Real.log ((Q:ℝ)*T) + 1) := by
  obtain ⟨A,hA⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset
    (1 : DirichletCharacter ℂ 1) 3
  let D := ∑ z ∈ A, (analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z:ℝ)
  have hd : 0 ≤ D := sum_nonneg fun _ _ => Nat.cast_nonneg _
  let K : ℝ := D + 5*(Real.log 312 + 1)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 312 by norm_num)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro Q _ ψ hψ T hT Z hZ c
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have ht : 1 ≤ (Q:ℝ) * T := one_le_mul_of_one_le_of_one_le hQ (by linarith)
  have hp : 0 < (Q:ℝ) * T := zero_lt_one.trans_le ht
  have hL := Real.log_nonneg ht
  let w := fun z => (analyticOrderNatAt ψ.LFunction z:ℝ)
  let S := fun t : ℝ => Z.filter (fun z => |z.im - t| ≤ 1/2)
  have half (t : ℝ) : ∑ z ∈ S t, w z ≤ K * (Real.log ((Q:ℝ)*T) + 1) := by
    by_cases hfar : T + 1/2 < |t|
    · have hem : S t = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro z hz he
        have h := abs_sub_abs_le_abs_sub t z.im
        rw [abs_sub_comm] at h
        linarith [(hZ z hz).2]
      rw [hem, sum_empty]
      positivity
    have hz (z) (h : z ∈ S t) : z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2 :=
      ⟨(hZ z (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    by_cases hs : ψ = 1 ∧ |t| < 5/2
    · obtain ⟨he,ht'⟩ := hs
      subst ψ
      have hq : Q = 1 := by simpa only [DirichletCharacter.conductor_one] using hψ.symm
      subst Q
      have hsub : (S t).filter (fun z => w z ≠ 0) ⊆ A := by
        intro z h
        obtain ⟨hh,hw⟩ := mem_filter.mp h
        obtain ⟨hre,him⟩ := hz _ hh
        apply (hA z).mpr
        refine ⟨by linarith,by linarith,?_,?_⟩
        · linarith [abs_sub_abs_le_abs_sub z.im t]
        · by_contra hn
          apply hw
          unfold w
          rw [I_order_eq_zero_of_ne_zero _ (fun e => by rw [e] at hre; norm_num at hre) hn]
          simp
      rw [← sum_filter_of_ne (s:=S t) (p:=fun z => w z ≠ 0) (fun _ _ h => h)]
      have hb : (∑ z ∈ (S t).filter (fun z => w z ≠ 0), w z) ≤ D :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      exact hb.trans ((show D ≤ K by unfold K; linarith).trans
        (le_mul_of_one_le_right hk (by linarith)))
    have hu : ∑ z ∈ S t, w z ≤ (41/10:ℝ)*Real.log (96*(Q:ℝ)*(|t|+3)) := by
      by_cases h : ψ = 1
      · exact GoldbachZeroCount.primitive_window_order_le ψ hψ t
          (le_of_not_gt fun h' => hs ⟨h,h'⟩) _ hz
      exact GoldbachZeroCount.nonprincipal_window_order_le ψ h t _ hz
    have hl' : Real.log (96*(Q:ℝ)*(|t|+3)) ≤ Real.log 312 + Real.log ((Q:ℝ)*T) := by
      rw [← Real.log_mul (by norm_num) hp.ne']
      apply Real.log_le_log (by positivity)
      have ha : |t|+3 ≤ (13/4:ℝ)*T := by linarith
      exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 96*(Q:ℝ))).trans_eq (by ring)
    unfold K
    nlinarith only [hu, hl', hL, hl, hd, mul_nonneg hd hL, mul_nonneg hl hL]
  have hsub : Z.filter (fun z => |z.im - c| ≤ 1) ⊆ S (c-1/2) ∪ S (c+1/2) := by
    intro z h
    obtain ⟨hz,hc⟩ := mem_filter.mp h
    rw [abs_le] at hc
    by_cases he : z.im ≤ c
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  have hle : ∑ z ∈ Z.filter (fun z => |z.im - c| ≤ 1), w z ≤
      ∑ z ∈ S (c-1/2) ∪ S (c+1/2), w z :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have hnon : 0 ≤ ∑ z ∈ S (c-1/2) ∩ S (c+1/2), w z :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine hle.trans ?_
  linarith only [sum_union_inter (s₁:=S (c-1/2)) (s₂:=S (c+1/2)) (f:=w), hnon, half (c-1/2), half (c+1/2)]

private lemma broad {Z : Finset ℂ} {w : ℂ → ℝ} (hw : ∀ z ∈ Z, 0 ≤ w z)
    {T M : ℝ} (ht : 2 ≤ T) (hm : 0 ≤ M)
    (hz : ∀ z ∈ Z, |z.im| ≤ T)
    (h : ∀ c : ℝ, (∑ z ∈ Z.filter (fun z => |z.im-c| ≤ 1), w z) ≤ M) :
    (∑ z ∈ Z, w z) ≤ 64 * M * T := by
  have hp : 0 < T := by linarith
  have hpack := I_poisson_packing Z (fun z : ℂ => z.im) w hw hm h
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ (by linarith)) 0
  rw [div_inv_eq_mul] at hpack
  refine le_trans ?_ (show 2 * (32*M*T) ≤ 64*M*T by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left hpack (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro z hzm
  have ha : |T⁻¹ * (0 - z.im)| ≤ 1 := by
    rw [zero_sub,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hz z hzm
  have hh : (T⁻¹ * (0 - z.im))^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [← mul_div_assoc, ← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [hw z hzm, mul_le_mul_of_nonneg_left hh (hw z hzm)]

theorem zero_pair_sum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (T : ℝ) (Z : Finset ℂ),
      ψ.IsPrimitive → 2 ≤ T → (∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ T) →
      Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2)))) ≤
        C * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by
  obtain ⟨B,hB,h⟩ := bins
  refine ⟨2048*B^2,by positivity,?_⟩
  intro Q _ ψ T Z hψ hT hZ
  let w := fun z => (analyticOrderNatAt ψ.LFunction z:ℝ)
  let M := B * (Real.log ((Q:ℝ)*T)+1)
  have hw : ∀ z ∈ Z, 0 ≤ w z := fun _ _ => Nat.cast_nonneg _
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hL := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ (show 1 ≤ T by linarith))
  have hm : 0 ≤ M := by unfold M; positivity
  have hloc := h Q ψ hψ T hT Z hZ
  have htot := broad hw hT hm (fun z hz => (hZ z hz).2) hloc
  calc
    _ ≤ (∑ z ∈ Z, w z) * (32 * M) := by
      rw [sum_mul]
      refine sum_le_sum fun z hz => ?_
      have hi := I_poisson_packing Z (fun z : ℂ => z.im) w hw hm hloc one_pos le_rfl z.im
      simp only [one_mul, div_one] at hi
      apply le_trans _ (mul_le_mul_of_nonneg_left hi (hw z hz))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun z' _ => mul_assoc (w z) (w z') _)
    _ ≤ (64 * M * T) * (32 * M) := mul_le_mul_of_nonneg_right htot (by positivity)
    _ = _ := by unfold M; ring

end GIB.Harmonic
