import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylTaylor

noncomputable section
namespace FTOD.CD
open Filter Finset Equiv Clock
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {l : ℕ} {β ε : ℝ}

def exitCost (B : Finset Z) (u : ι → X l) : ℝ :=
  if ∀ i, u i ∈ B.image (md l) then 0 else 1

theorem exit_small (hb : 0 < β) (hs : Static β) (he : 0 < ε) (y : ι → Z) :
    ∃ B : Finset Z, ∀ᶠ l in atTop, av l β (fun σ =>
      exitCost B (σ ∘ md l ∘ y)) < ε := by
  by_contra hx
  simp only [not_exists,not_eventually,not_lt,frequently_atTop] at hx
  let K := (Set.countable_univ (α:=Z)).finiteExhaustion
  let B := fun n => (K.finite n).toFinset
  choose v hv hbig using fun n => hx (B n) n
  have hv' : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  let f : ∀ n, (ι → X (v n)) → ℝ := fun n u =>
    if Even n then exitCost (B n) u else 0
  have hf : ∀ n z, |f n z| ≤ 1 := by
    intro n z
    unfold f exitCost
    split_ifs <;> norm_num
  have hc (z : ι → Z) :
      ∃ a : ℝ, Tendsto (fun n => f n (md (v n) ∘ z)) atTop (𝓝 a) := by
    have hk (i : ι) : ∀ᶠ n in atTop, z i ∈ B n := by
      obtain ⟨r,hr⟩ := Set.mem_iUnion.mp
        (show z i ∈ ⋃ n, K n by rw [K.iUnion_eq]; exact Set.mem_univ _)
      filter_upwards [eventually_ge_atTop r] with n hn
      exact (K.finite n).mem_toFinset.mpr (K.mono hn hr)
    refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_all.mpr hk] with n hn
    have hm : ∀ i, (md (v n) ∘ z) i ∈ (B n).image (md (v n)) :=
      fun i => mem_image_of_mem _ (hn i)
    unfold f exitCost
    rw [ite_eq_left hm,ite_self]
  obtain ⟨a,ha⟩ := test_limit hb hs hv' f hf hc y
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq ε he
  have h := hn (2*n) (by omega) (2*n+1) (by omega)
  have hz : ¬Even (2*n+1) := by rw [Nat.even_iff]; omega
  simp only [f,even_two_mul,ite_true,ite_eq_right hz,Real.dist_eq] at h
  have he0 : av (v (2*n+1)) β (fun _ => 0) = 0 := av_const _ hb _
  rw [he0,sub_zero] at h
  exact (hbig (2*n)).not_gt ((le_abs_self _).trans_lt h)

def stays (B : Finset Z) (k : ℕ) (σ : G l) : Prop :=
  ∀ j : ℕ, j ≤ k → (σ^j) 0 ∈ B.image (md l)

lemma risk_sum (β : ℝ) (f g : G l → ℝ) :
    av l β (fun σ => f σ + g σ) = av l β f + av l β g := by
  simp only [av_eq,mul_add,sum_add_distrib]

theorem stays_step (A B : Finset Z) (k : ℕ) (σ : G l) :
    (if stays (A ∪ B) (k+1) σ then (0:ℝ) else 1) ≤
      (if stays A k σ then 0 else 1) +
        exitCost B (σ ∘ md l ∘ (fun i : A => (i:Z))) := by
  have hh (h : stays A k σ)
      (h' : ∀ i : A, (σ ∘ md l ∘ (fun i : A => (i:Z))) i ∈ B.image (md l)) :
      stays (A ∪ B) (k+1) σ := by
    intro j hj
    rcases j with _|j
    · exact image_mono (md l) subset_union_left (h 0 (Nat.zero_le _))
    obtain ⟨z,hz,hz'⟩ := mem_image.mp (h j (by omega))
    rw [pow_succ',Perm.mul_apply,← hz']
    exact image_mono (md l) subset_union_right (h' ⟨z,hz⟩)
  unfold exitCost
  split_ifs <;> norm_num
  grind

theorem stays_small (hb : 0 < β) (hs : Static β) (k : ℕ) (he : 0 < ε) :
    ∃ B : Finset Z, ∀ᶠ l in atTop, av l β (fun σ =>
      if stays B k σ then 0 else 1) < ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨{0},Eventually.of_forall fun l => ?_⟩
    have h (σ : G l) : stays {0} 0 σ := by
      intro j hj
      obtain rfl : j = 0 := by omega
      simp only [pow_zero,Perm.one_apply,image_singleton,mem_singleton]
      funext i
      simp [md,FSM.md]
    simpa only [h,ite_true,av_const _ hb] using he
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih (half_pos he)
    obtain ⟨B,hB⟩ := exit_small hb hs (half_pos he) (fun i : A => (i:Z))
    refine ⟨A ∪ B,?_⟩
    filter_upwards [hA,hB] with l ha hb'
    refine (av_mono hb (stays_step A B k)).trans_lt ?_
    rw [risk_sum]
    exact (add_lt_add ha hb').trans_eq (add_halves ε)

end FTOD.CD
