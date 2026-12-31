import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingExitKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCut

namespace TothOCW.GoodTraj
noncomputable section
open Finset Matrix
open scoped Classical Matrix

variable {d L N j M K : ℕ} [NeZero L] {hd : 0 < d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q : ℝ}
  (γ : GoodTraj d L N j hL hd hN x y M K)

lemma cutMat_add (β q : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (a b : ℕ) :
    γ.cutMat β q P ω s (a+b) = γ.cutMat β q P ω (cycLayer s a) b * γ.cutMat β q P ω s a :=
  γ.cutProd_add _ _ _ _ _

lemma cutBox_add (β q : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (a b : ℕ) :
    γ.cutBox β q P ω x₀ A s (a+b) =
      γ.cutBox β q P ω x₀ A (cycLayer s a) b * γ.cutBox β q P ω x₀ A s a :=
  γ.cutProd_add _ _ _ _ _

lemma cutBox_inside {P : Finset (VNet d L N)} {ω : SwCfg d L N hd} {s : Fin (numLayers d N)}
    {v u : Tor d L} {x₀ : Fin d → ℤ} {A : ℝ} {k : ℕ} (hk : 0 < k)
    (h : γ.cutBox β q P ω x₀ A s k v u ≠ 0) : v ∈ boxT x₀ A ∧ u ∈ boxT x₀ A := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    unfold cutBox at h
    rw [cutProd,Matrix.mul_apply] at h
    obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.diagonal_mul,remLayerBox] at hw
    split at hw
    next hm =>
      refine ⟨hm.1, ?_⟩
      by_cases hk0 : k = 0
      · subst k
        have hwu : w = u := by
          by_contra hwu
          simp [cutProd,Matrix.one_apply,hwu] at hw
        exact hwu ▸ hm.2
      · exact (ih (by omega) (right_ne_zero_of_mul hw)).2
    · simp at hw

lemma cut_substoch (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (k : ℕ) :
    let C := γ.cutMat β q P ω s k
    (∀ v u, 0 ≤ C v u) ∧ (∀ v, ∑ u, C v u ≤ 1) ∧ (∀ u, ∑ v, C v u ≤ 1) := by
  have h := γ.cut_estimates hβ hq0 hq1 P ω 0 0 s k
  obtain ⟨_,hr,hc⟩ := γ.remSegMatSeq_doubly_stoch hβ P ω (cycLayer s) k
  exact ⟨fun v u => (h v u).1.trans (h v u).2.1,
    fun v => (Finset.sum_le_sum fun u _ => (h v u).2.2.2.1).trans_eq (hr v),
    fun u => (Finset.sum_le_sum fun v _ => (h v u).2.2.2.1).trans_eq (hc u)⟩

lemma cutBox_substoch (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (k : ℕ) :
    let C := γ.cutBox β q P ω x₀ A s k
    (∀ v u, 0 ≤ C v u) ∧ (∀ v, ∑ u, C v u ≤ 1) ∧ (∀ u, ∑ v, C v u ≤ 1) := by
  have h := γ.cut_estimates hβ hq0 hq1 P ω x₀ A s k
  obtain ⟨_,hr,hc⟩ := γ.cut_substoch hβ hq0 hq1 P ω s k
  exact ⟨fun v u => (h v u).1,
    fun v => (Finset.sum_le_sum fun u _ => (h v u).2.1).trans (hr v),
    fun u => (Finset.sum_le_sum fun v _ => (h v u).2.1).trans (hc u)⟩

lemma cut_abs_mulVec {A B : Matrix (Tor d L) (Tor d L) ℝ}
    (hn : ∀ v u, 0 ≤ A v u) (hle : ∀ v u, A v u ≤ B v u)
    (g : Tor d L → ℝ) (v : Tor d L) :
    |(A *ᵥ g) v| ≤ (B *ᵥ (fun w => |g w|)) v := by
  simp only [Matrix.mulVec,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro u _
  rw [abs_mul,abs_of_nonneg (hn v u)]
  exact mul_le_mul_of_nonneg_right (hle v u) (abs_nonneg _)

lemma cut_norm_mono {A B : Matrix (Tor d L) (Tor d L) ℝ}
    (hn : ∀ v u, 0 ≤ A v u) (hle : ∀ v u, A v u ≤ B v u)
    (g : Tor d L → ℝ) (hc : ∀ w, normSqT (B *ᵥ w) ≤ normSqT w) :
    normSqT (A *ᵥ g) ≤ normSqT g := by
  have ht := hc (fun w => |g w|)
  refine le_trans (b := normSqT (B *ᵥ fun w => |g w|)) ?_ (by simpa [normSqT] using ht)
  apply Finset.sum_le_sum
  intro v _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cut_abs_mulVec hn hle g v) _

lemma cut_norm (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (k : ℕ)
    (g : Tor d L → ℝ) :
    let C := γ.cutMat β q P ω s k
    normSqT (C *ᵥ g) ≤ normSqT g ∧ normSqT (Cᵀ *ᵥ g) ≤ normSqT g := by
  have hn := (γ.cut_substoch hβ hq0 hq1 P ω s k).1
  have h := γ.cut_estimates hβ hq0 hq1 P ω 0 0 s k
  exact ⟨cut_norm_mono hn (fun v u => (h v u).2.2.2.1) g
    (γ.remSegMatSeq_normSq_le hβ P ω (cycLayer s) k),
    cut_norm_mono (A := (γ.cutMat β q P ω s k)ᵀ)
      (B := (γ.remSegMatSeq β P ω (cycLayer s) k)ᵀ)
      (fun v u => hn u v) (fun v u => (h u v).2.2.2.1) g
      (γ.remSegMatSeq_transpose_normSq_le hβ P ω (cycLayer s) k)⟩


lemma cutBox_peak (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {P : Finset (VNet d L N)} (hP : softPins d L N ⊆ P)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (a n b : ℕ) (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ w ∈ boxT x₀ A, ∀ z ∈ boxT x₀ A,
      w ∉ γ.cutObstacles P ω (cycLayer s a) →
      z ∉ γ.cutObstacles P ω (cycLayer s (a+n)) →
      γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s a)) n z w ≤ c)
    (v u : Tor d L)
    (hf : u ∉ γ.cutObstacles P ω s ∨ v ∉ γ.cutObstacles P ω (cycLayer s (a+n+b))) :
    γ.cutBox β q P ω x₀ A s (a+n+b) v u ≤ c := by
  let F := γ.cutBox β q P ω x₀ A s a
  let G := γ.cutBox β q P ω x₀ A (cycLayer s a) n
  let H := γ.cutBox β q P ω x₀ A (cycLayer s (a+n)) b
  obtain ⟨hF,_,hFc⟩ := γ.cutBox_substoch hβ hq0 hq1 P ω x₀ A s a
  obtain ⟨hH,hHr,_⟩ := γ.cutBox_substoch hβ hq0 hq1 P ω x₀ A (cycLayer s (a+n)) b
  have hGF (z : Tor d L) (hz : H v z ≠ 0) : (G * F) z u ≤ c := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ w, c * F w u := by
        apply Finset.sum_le_sum
        intro w _
        by_cases hwu : F w u = 0
        · simp [hwu]
        apply mul_le_mul_of_nonneg_right _ (hF w u)
        by_cases hzw : G z w = 0
        · exact hzw.le.trans hc
        have hw := γ.cutBox_support hP hω hwu
        have hz' := γ.cutBox_support hP hω hz
        have hm := γ.cutBox_support hP hω hzw
        rw [cycLayer_add_val] at hz' hm
        have hw0 : w ∉ γ.cutObstacles P ω (cycLayer s a) := by
          rcases hf with hu | hv
          · exact fun h => hu (hw.mp h)
          · exact fun h => hv (hz'.mpr (hm.mpr h))
        have hi := γ.cutBox_inside hn hzw
        exact (γ.cut_estimates hβ hq0 hq1 P ω x₀ A (cycLayer s a) n z w).2.2.1.trans
          (hp w hi.2 z hi.1 hw0 (fun h => hw0 (hm.mp h)))
      _ ≤ c := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hc (hFc u)
  rw [γ.cutBox_add _ _ _ _ _ _ s (a+n) b,γ.cutBox_add _ _ _ _ _ _ s a n]
  change (H * (G * F)) v u ≤ c
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ z, H v z * c := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : H v z = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (hGF z hz) (hH v z)
    _ ≤ c := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hc (hHr v)

lemma cut_exit_bound (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (u : Tor d L) {A : ℝ} (hA : 0 ≤ A)
    (lay : ℕ → Fin (numLayers d N)) {k : ℕ} (hk : k ≤ numLayers d N)
    (hinj : ∀ i < k, ∀ j < k, lay i = lay j → i = j)
    (f : SwCfg d L N hd → Tor d L → ℝ)
    (hf : ∀ ω v, f ω v ≤ γ.remSegMatSeq β P ω lay k v u -
        γ.remSegBoxSeq β P ω (liftT 0 u) A lay k v u) :
    γ.remExp β q (fun ω => ∑ v, f ω v) ≤
      (2 : ℝ) ^ K * Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K : ℝ) - A) := by
  refine le_trans (γ.remExp_mono hβ hq0 hq1 ?_)
    (γ.remExp_remExitMass_le_exp hβ hq0 hq1 P (liftT 0 u) lay hk hinj hA)
  intro ω _
  unfold remExitMassSeq
  rw [redT_liftT]
  refine (Finset.sum_le_sum fun v _ => hf ω v).trans ?_
  rw [Finset.sum_sub_distrib,(γ.remSegMatSeq_doubly_stoch hβ P ω lay k).2.2 u]
  exact sub_le_sub_left (Finset.sum_le_univ_sum_of_nonneg
    (fun v => (γ.remSegBoxSeq_nonneg_and_le hβ P ω (liftT 0 u) A lay k).1 v u)) _

end
end TothOCW.GoodTraj
