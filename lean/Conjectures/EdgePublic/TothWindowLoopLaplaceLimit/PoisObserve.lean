import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.PoisTable

noncomputable section
open MeasureTheory TothPTL
open Classical
namespace PTLStep

variable {d m : ℕ} {β : ℝ}

def bins (c : Mark d → Fin m) (i : Fin m) : Set (Mark d) := {a | c a = i}

lemma bins_disj (c : Mark d → Fin m) (i j : Fin m) (h : i ≠ j) :
    Disjoint (bins c i) (bins c j) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => h (Eq.trans (Eq.symm h₁) h₂)

def watch (I : InterchangeData d β) (B : Finset (Lat d)) (F : Mark d → ℝ) (ω : I.Ω) : ℝ :=
  ∑ x ∈ B, ∑' n : ℕ, if hitI I ω {x} x x (n+1)
      then F (recXI I ω x (n+1)) / hitsB B (recXI I ω x (n+1)) else 0

def lap (I : InterchangeData d β) (B : Finset (Lat d)) (F : Mark d → ℝ) : ℝ :=
  ∫ ω, Real.exp (-watch I B F ω) ∂I.μ

private lemma watch_int (I : InterchangeData d β) (B : Finset (Lat d))
    {F : Mark d → ℝ} (hF : Measurable F) (hp : ∀ a, 0 ≤ F a) :
    Integrable (fun ω => Real.exp (-watch I B F ω)) I.μ := by
  have hm : Measurable (watch I B F) := by
    unfold watch
    refine Finset.measurable_sum B fun x _ => Measurable.tsum fun n => ?_
    have hr := rec_meas I x (n+1)
    exact Measurable.ite (hit_meas I x n) ((hF.comp hr).div
      ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        ((measurable_hitsB B).comp hr))) measurable_const
  refine Integrable.of_bound hm.neg.exp.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ =>
    ite_nonneg (div_nonneg (hp _) (Nat.cast_nonneg _)) le_rfl

lemma lap_anti (I : InterchangeData d β) (B : Finset (Lat d)) {F G : Mark d → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hp : ∀ a, 0 ≤ F a)
    (hle : ∀ a, F a ≤ G a) : lap I B G ≤ lap I B F := by
  refine integral_mono (watch_int I B hG (fun a => (hp _).trans (hle a)))
    (watch_int I B hF hp) fun ω => Real.exp_le_exp.mpr (neg_le_neg ?_)
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : ∃ n : ℕ, hitI I ω {x} x x (n+1)
  · obtain ⟨k,hk⟩ := h
    have hu (n : ℕ) (hne : n ≠ k) : ¬ hitI I ω {x} x x (n+1) :=
      fun h' => hne (Nat.succ.inj (hitI_unique I ω h' hk))
    rw [tsum_eq_single k (fun n hne => ite_eq_right (hu n hne)),
      tsum_eq_single k (fun n hne => ite_eq_right (hu n hne)),ite_eq_left hk,ite_eq_left hk]
    exact div_le_div_of_nonneg_right (hle _) (Nat.cast_nonneg _)
  · push Not at h
    simp [h]

private lemma watch_eq (I : InterchangeData d β) (B : Finset (Lat d))
    (c : Mark d → Fin m) (w : Fin m → ℝ) (ω : I.Ω) :
    watch I B (fun a => w (c a)) ω = ∑ i, w i * countAtI I B (bins c) ω i := by
  unfold watch countAtI
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∃ n : ℕ, hitI I ω {x} x x (n+1)
  · obtain ⟨k,hk⟩ := h
    have hu (n : ℕ) (hne : n ≠ k) : ¬ hitI I ω {x} x x (n+1) :=
      fun h' => hne (Nat.succ.inj (hitI_unique I ω h' hk))
    rw [tsum_eq_single k (fun n hne => ite_eq_right (hu n hne)),ite_eq_left hk]
    let a := recXI I ω x (k+1)
    have hc (i : Fin m) : (∑' n : ℕ, if hitI I ω {x} x x (n+1) ∧
        recXI I ω x (n+1) ∈ bins c i then (1:ℝ)/hitsB B (recXI I ω x (n+1)) else 0) =
        if c a = i then (1:ℝ)/hitsB B a else 0 := by
      rw [tsum_eq_single k (fun n hne => ite_eq_right (fun h' => hu n hne h'.1))]
      simp only [hk,true_and,bins,Set.mem_ofPred_eq,a]
    simp_rw [hc]
    simp [a,← div_eq_mul_inv]
  · push Not at h
    simp [h]

private lemma table_apply {C ε : ℝ} (hβ : 0 ≤ β) (h : Table (d := d) C ε β)
    (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d))
    (hB : (B.card:ℝ) ≤ C*β^((d:ℝ)/2)) {D : Fin m → Set (Mark d)}
    (hm : ∀ i, MeasurableSet (D i)) (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hs : Invar D) (A : Set (Fin m → ℕ)) :
    |(I.μ {ω | (fun i => ⌊countAtI I B D ω i⌋₊) ∈ A}).toReal -
      ∑' k : A, poisVec (rateR R β B D) k.val| ≤ ε := by
  have he : {ω | (fun i => ⌊countAtI I B D ω i⌋₊) ∈ A} =ᵐ[I.μ]
      {ω | ∃ k ∈ A, ∀ i, countAtI I B D ω i = (k i:ℝ)} := by
    filter_upwards [compl_mem_ae_iff.mpr (PathOK_compl_null hβ I)] with ω hω
    have hok : ω ∈ PathOK I := by simpa using hω
    have hf (i : Fin m) := (countAtI_eq_countNat I B D hs hok i).1
    change ((fun i => ⌊countAtI I B D ω i⌋₊) ∈ A) ↔
      (∃ k ∈ A, ∀ i, countAtI I B D ω i = (k i:ℝ))
    simp_rw [hf, Nat.floor_natCast]
    exact ⟨fun hA => ⟨_,hA,fun _ => rfl⟩,fun ⟨k,hk,he⟩ =>
      (show k = countNat I B D ω from funext fun i => (Nat.cast_injective (he i)).symm) ▸ hk⟩
  rw [measure_congr he]
  exact h I R B hB m D hm hd hs A

theorem lap_bins {C ε : ℝ} (hβ : 0 ≤ β) (h : Table (d := d) C ε β)
    (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d))
    (hB : (B.card:ℝ) ≤ C*β^((d:ℝ)/2)) (c : Mark d → Fin m)
    (hm : ∀ i, MeasurableSet (bins c i)) (hs : Invar (bins c))
    (hr : ∀ i, 0 ≤ rateR R β B (bins c) i)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |lap I B (fun a => w (c a)) - Real.exp (-(∑ i, rateR R β B (bins c) i * loss (w i)))| ≤ ε := by
  let Z := fun ω (i : Fin m) => ⌊countAtI I B (bins c) ω i⌋₊
  have hz : Measurable Z :=
    measurable_pi_iff.mpr fun i => Nat.measurable_floor.comp (count_meas I B hm i)
  have hleft : lap I B (fun a => w (c a)) = ∫ ω, expo w (Z ω) ∂I.μ := by
    apply integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (PathOK_compl_null hβ I)] with ω hω
    have hok : ω ∈ PathOK I := by simpa using hω
    rw [watch_eq]
    have hf (i : Fin m) : ↑(Z ω i) = countAtI I B (bins c) ω i := by
      unfold Z
      rw [(countAtI_eq_countNat I B (bins c) hs hok i).1, Nat.floor_natCast]
    simp only [expo,hf]
  rw [hleft]
  exact poisson_test hz hr w hw (table_apply hβ h I R B hB hm (bins_disj c) hs)

end PTLStep
end
