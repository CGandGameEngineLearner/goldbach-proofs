module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
open RadialMetricAction IsCompleteCAT0

section Space
variable {X : Type} [MetricSpace X] [IsCompleteCAT0 X]

theorem projMemL {D L : Set X} (hC : IsClosedConvexNonempty (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := projLeDist hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' isOpenMemTarget using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (isOpenMemTarget n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distEqProj {K : Set X} (h : IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = radius z ^ 2 - radius (proj K z) ^ 2 := by
  rw [integrableOnEqIoi, (projIdentity_6 h hs z).1]; ring

theorem foldrMemK {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldrIdentity {K : Set X} (h : SmulBoxMatrixInfixlData K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := foldrMemK h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.elimInProof hb ha hr, ← h.elimInProof ha hb hr, boxMidIdentityEq a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def OrderDualCondition (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, IsClosedConvexNonempty K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem OrderDualCondition.filterLeDist (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (distBound_14 hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem OrderDualCondition.eNNRealLeBall (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (n : ℕ) :
    dist (distLimUnder x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine distLePow_9 n (fun i _ => h.filterLeDist hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (projLeDist hK (x (i + 1))).2 _ (kMembership_4 hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem toNNRealIdentity (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem OrderDualCondition.matrixBound_258 (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    conePairing (x i) (distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      conePairing p (distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := toNNRealIdentity N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ projMembership hK _
  set β := distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := kMembership_3 _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have isOpenMemTarget : dist β β' ≤ r / (N + 1) := by
    refine (distBound_58 _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.filterLeDist hr i
  have valuationIdentity_7 : radius p ≤ r := by
    have h₁ := distEqProj hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (valueNonneg _)).trans (hr i)
  have r₀ : 0 ≤ r := (valueNonneg _).trans valuationIdentity_7
  have h₁ := (projIdentity_6 hK hs (x i)).2 _ mem
  have h₂ := (matrixLeDist (x i) β β').trans (mul_le_mul (hr i) isOpenMemTarget dist_nonneg r₀)
  have h₃ := (matrixLeDist p β' β).trans (mul_le_mul valuationIdentity_7 (dist_comm β β' ▸ isOpenMemTarget) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem OrderDualCondition.distLePow_31 (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (N : ℕ) :
    dist (distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := toNNRealIdentity N
  obtain ⟨low, self⟩ := sumEqPow _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : radius β ^ 2 ≤ conePairing p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (conePairing p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.matrixBound_258 hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : radius p ^ 2 ≤ conePairing β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (radius p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (projIdentity_6 hK hs (x i)).1]
  rw [integrableOnEqIoi, matrixIdentity p β] at *
  linarith

theorem OrderDualCondition.tendstoGtRange (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) :
    Tendsto (fun N : ℕ => distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.distLePow_31 hr N)) small)

end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
