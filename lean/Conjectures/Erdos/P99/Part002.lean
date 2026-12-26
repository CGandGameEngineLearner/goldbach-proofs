import Mathlib

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- SkeletonChain.SkeletonSecondOrderA#s0
namespace E99.SecondOrder
section Basic
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def IsSeparated (X : Finset Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y
def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)
lemma dist_le_diam {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X) :
    dist x y ≤ diam X :=
  Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy
end
end Basic
section Rows
open scoped BigOperators Real
noncomputable section
open Classical Module
def extV (X : Finset Plane) : (X → Plane) →ₗ[ℝ] (Plane → Plane) where
  toFun u p := if h : p ∈ X then u ⟨p, h⟩ else 0
  map_add' u u' := by ext p i; by_cases h : p ∈ X <;> simp [h]
  map_smul' c u := by ext p i; by_cases h : p ∈ X <;> simp [h]
lemma extV_mem (X : Finset Plane) (u : X → Plane) {p : Plane} (hp : p ∈ X) :
    extV X u p = u ⟨p, hp⟩ := by simp [extV, hp]
end
end Rows
section ConeFarkas
open scoped BigOperators
noncomputable section
open Classical
namespace Locking
section Cone
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*}
def coneOf (g : κ → F) (s : Finset κ) : Set F :=
  {x | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ x = ∑ k ∈ s, c k • g k}
theorem caratheodory_cone (g : κ → F) (s : Finset κ) (x : F) (hx : x ∈ coneOf g s) :
    ∃ t ⊆ s, LinearIndepOn ℝ g (t : Set κ) ∧ x ∈ coneOf g t := by
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hind : LinearIndepOn ℝ g (s : Set κ)
  · exact ⟨s, subset_rfl, hind, hx⟩
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨μ, hμ, i, his, hi⟩ := not_linearIndepOn_finset_iff.1 hind
  obtain ⟨μ, hμ, hpos⟩ : ∃ μ : κ → ℝ, ∑ k ∈ s, μ k • g k = 0 ∧ ∃ i ∈ s, 0 < μ i := by
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨-μ, by simp [neg_smul, Finset.sum_neg_distrib, hμ], i, his, by simp; linarith⟩
    · exact ⟨μ, hμ, i, his, h⟩
  set S := s.filter (fun k => 0 < μ k)
  have hS : S.Nonempty := by
    obtain ⟨i, his, hi⟩ := hpos; exact ⟨i, Finset.mem_filter.2 ⟨his, hi⟩⟩
  obtain ⟨i0, hi0, hmin⟩ := S.exists_min_image (fun k => c k / μ k) hS
  rw [Finset.mem_filter] at hi0
  set τ := c i0 / μ i0
  have hτ : 0 ≤ τ := div_nonneg (hc i0) hi0.2.le
  set c' : κ → ℝ := fun k => c k - τ * μ k
  have hc' : ∀ k ∈ s, 0 ≤ c' k := by
    intro k hk
    by_cases hk0 : 0 < μ k
    · have := hmin k (Finset.mem_filter.2 ⟨hk, hk0⟩)
      have : τ * μ k ≤ c k := by
        rw [div_le_div_iff₀ hi0.2 hk0] at this
        simp only [τ]; rw [div_mul_eq_mul_div, div_le_iff₀ hi0.2]; linarith
      simp only [c']; linarith
    · push_neg at hk0
      simp only [c']; nlinarith [hc k]
  have hc'0 : c' i0 = 0 := by simp only [c', τ]; rw [div_mul_cancel₀ _ hi0.2.ne', sub_self]
  have hsum : ∑ k ∈ s, c k • g k = ∑ k ∈ s.erase i0, (max 0 (c' k)) • g k := by
    have h1 : ∑ k ∈ s, c k • g k = ∑ k ∈ s, c' k • g k := by
      simp only [c', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hμ,
        smul_zero, sub_zero]
    rw [h1, ← Finset.add_sum_erase s _ hi0.1, hc'0, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [max_eq_right (hc' k (Finset.mem_of_mem_erase hk))]
  obtain ⟨t, hts, ht, hxt⟩ := ih (s.erase i0) (Finset.erase_ssubset hi0.1)
    ⟨fun k => max 0 (c' k), fun k => le_max_left _ _, hsum⟩
  exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, hxt⟩
lemma isClosed_coneOf_of_indep (g : κ → F) {t : Finset κ} (ht : LinearIndepOn ℝ g (t : Set κ)) :
    IsClosed (coneOf g t) := by
  let L : (t → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ (fun k : t => g k)
  have hL : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.1 ht
  have hemb := LinearMap.isClosedEmbedding_of_injective (f := L) (LinearMap.ker_eq_bot.2 hL)
  have hset : coneOf g t = L '' Set.Ici 0 := by
    ext x; constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun k => c k, fun k => hc k, ?_⟩
      simp [L, Fintype.linearCombination_apply, Finset.sum_attach t (fun k => c k • g k)]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun k => if h : k ∈ t then c ⟨k, h⟩ else 0, fun k => ?_, ?_⟩
      · by_cases hk : k ∈ t
        · simp only [hk, dif_pos]; exact hc ⟨k, hk⟩
        · simp [hk]
      simp only [L, Fintype.linearCombination_apply]
      rw [← Finset.sum_coe_sort t]
      exact Finset.sum_congr rfl fun k _ => by simp
  rw [hset]
  exact hemb.isClosedMap _ isClosed_Ici
lemma coneOf_mono (g : κ → F) {s t : Finset κ} (h : t ⊆ s) : coneOf g t ⊆ coneOf g s := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun k => if k ∈ t then c k else 0, fun k => by by_cases hk : k ∈ t <;> simp [hk, hc], ?_⟩
  rw [← Finset.sum_subset h (fun k _ hk => by simp [hk])]
  exact Finset.sum_congr rfl fun k hk => by simp [hk]
theorem isClosed_coneOf (g : κ → F) (s : Finset κ) : IsClosed (coneOf g s) := by
  have : coneOf g s = ⋃ (t : Finset κ) (_ : t ∈ s.powerset.filter
      (fun t : Finset κ => LinearIndepOn ℝ g (t : Set κ))), coneOf g t := by
    ext x; constructor
    · intro hx
      obtain ⟨t, hts, ht, hxt⟩ := caratheodory_cone g s x hx
      exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hts, ht⟩) hxt
    · intro hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
      exact coneOf_mono g (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1) hxt
  rw [this]
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t ht =>
    isClosed_coneOf_of_indep g (Finset.mem_filter.1 ht).2
lemma convex_coneOf (g : κ → F) (s : Finset κ) : Convex ℝ (coneOf g s) := by
  rintro x ⟨c, hc, rfl⟩ y ⟨d, hd, rfl⟩ α β hα hβ _
  refine ⟨fun k => α * c k + β * d k, fun k => by have := hc k; have := hd k; positivity, ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
lemma smul_mem_coneOf (g : κ → F) (s : Finset κ) {x : F} (hx : x ∈ coneOf g s) {r : ℝ}
    (hr : 0 ≤ r) : r • x ∈ coneOf g s := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun k => r * c k, fun k => mul_nonneg hr (hc k), ?_⟩
  simp only [Finset.smul_sum, mul_smul]
lemma zero_mem_coneOf (g : κ → F) (s : Finset κ) : (0 : F) ∈ coneOf g s :=
  ⟨0, fun _ => le_rfl, by simp⟩
lemma mem_coneOf_of_mem (g : κ → F) {s : Finset κ} {k : κ} (hk : k ∈ s) : g k ∈ coneOf g s := by
  refine ⟨Pi.single k 1, fun j => ?_, ?_⟩
  · by_cases h : j = k
    · subst h; simp
    · simp [h]
  · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd hk h)]
    simp
lemma exists_dual_of_not_mem_coneOf (g : κ → F) (s : Finset κ) {y : F} (hy : y ∉ coneOf g s) :
    ∃ f : F →L[ℝ] ℝ, (∀ x ∈ coneOf g s, 0 ≤ f x) ∧ f y < 0 := by
  obtain ⟨f, u, hfu, hfb⟩ := geometric_hahn_banach_point_closed (convex_coneOf g s)
    (isClosed_coneOf g s) hy
  have hu : u < 0 := by simpa using hfb 0 (zero_mem_coneOf g s)
  refine ⟨f, fun x hx => ?_, hfu.trans hu⟩
  by_contra hneg; push_neg at hneg
  have := hfb ((u / f x) • x) (smul_mem_coneOf g s hx (div_nonneg_of_nonpos hu.le hneg.le))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
  exact lt_irrefl _ this
lemma exists_coeff_bound [Fintype κ] (g : κ → F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : Finset κ, LinearIndepOn ℝ g (t : Set κ) → ∀ c : κ → ℝ,
      ∀ j ∈ t, |c j| ≤ K * ‖∑ k ∈ t, c k • g k‖ := by
  have h1 : ∀ t : Finset κ, ∃ K : ℝ, 0 ≤ K ∧ (LinearIndepOn ℝ g (t : Set κ) → ∀ c : κ → ℝ,
      ∀ j ∈ t, |c j| ≤ K * ‖∑ k ∈ t, c k • g k‖) := by
    intro t
    by_cases ht : LinearIndepOn ℝ g (t : Set κ)
    · let L : (t → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ (fun k : t => g k)
      have hL : Function.Injective L :=
        linearIndependent_iff_injective_fintypeLinearCombination.1 ht
      obtain ⟨K, hK0, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
      refine ⟨K, K.2, fun _ c j hj => ?_⟩
      have h := hK.le_mul_dist (fun k : t => c k) 0
      rw [dist_zero_right, map_zero, dist_zero_right] at h
      have hLc : L (fun k : t => c k) = ∑ k ∈ t, c k • g k := by
        simp [L, Fintype.linearCombination_apply, Finset.sum_attach t (fun k => c k • g k)]
      rw [hLc] at h
      have hj' : |c j| ≤ ‖(fun k : t => c k)‖ := by
        have := norm_le_pi_norm (fun k : t => c k) ⟨j, hj⟩
        simpa [Real.norm_eq_abs] using this
      exact hj'.trans h
    · exact ⟨0, le_rfl, fun h => absurd h ht⟩
  choose K hK0 hK using h1
  refine ⟨∑ t ∈ Finset.univ.powerset, K t, Finset.sum_nonneg fun t _ => hK0 t,
    fun t ht c j hj => (hK t ht c j hj).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Finset.single_le_sum (f := K) (fun t _ => hK0 t) (Finset.mem_powerset.2 (Finset.subset_univ t))
end Cone
variable {ι : Type*} [Fintype ι]
theorem farkas_finite {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a : ι → V →ₗ[ℝ] ℝ) (y : ι → ℝ)
    (h : ∀ η : ι → ℝ, (∀ i, 0 ≤ η i) → ∑ i, η i • a i = 0 → 0 ≤ ∑ i, η i * y i) :
    ∃ w, ∀ i, 0 ≤ a i w + y i := by
  set n := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let A : V →ₗ[ℝ] (ι → ℝ) := LinearMap.pi a
  let g : ι ⊕ (Fin n ⊕ Fin n) → (ι → ℝ) := fun k => match k with
    | Sum.inl i => Pi.single i 1
    | Sum.inr (Sum.inl k) => A (b k)
    | Sum.inr (Sum.inr k) => -A (b k)
  by_cases hy : y ∈ coneOf g Finset.univ
  · obtain ⟨c, hc, hyc⟩ := hy
    refine ⟨-∑ k, (c (Sum.inr (Sum.inl k)) - c (Sum.inr (Sum.inr k))) • b k, fun i => ?_⟩
    have hyi := congrFun hyc i
    simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g,
      Pi.neg_apply, A, LinearMap.pi_apply] at hyi
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)] at hyi
    simp only [map_neg, map_sum, map_smul, smul_eq_mul, Pi.single_eq_same, mul_one] at hyi ⊢
    have := hc (Sum.inl i)
    have e : ∑ x, (c (Sum.inr (Sum.inl x)) - c (Sum.inr (Sum.inr x))) * (a i) (b x) =
        ∑ x, c (Sum.inr (Sum.inl x)) * (a i) (b x) +
          ∑ x, c (Sum.inr (Sum.inr x)) * -(a i) (b x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  · exfalso
    obtain ⟨f, hf, hfy⟩ := exists_dual_of_not_mem_coneOf g Finset.univ hy
    set η : ι → ℝ := fun i => f (Pi.single i 1)
    have hη : ∀ i, 0 ≤ η i := fun i => hf _ (mem_coneOf_of_mem g (Finset.mem_univ (Sum.inl i)))
    have hfA : ∀ k, f (A (b k)) = 0 := by
      intro k
      have h1 := hf _ (mem_coneOf_of_mem g (Finset.mem_univ (Sum.inr (Sum.inl k))))
      have h2 := hf _ (mem_coneOf_of_mem g (Finset.mem_univ (Sum.inr (Sum.inr k))))
      simp only [g, map_neg] at h1 h2
      linarith
    have hfeval : ∀ z : ι → ℝ, f z = ∑ i, η i * z i := by
      intro z
      conv_lhs => rw [pi_eq_sum_univ z]
      simp only [map_sum, map_smul, smul_eq_mul, η]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
    have hsum : ∑ i, η i • a i = 0 := by
      ext w
      have : f (A w) = 0 := by
        rw [← b.sum_repr w, map_sum, map_sum]
        simp [map_smul, hfA]
      rw [hfeval] at this
      simpa [A, LinearMap.pi_apply] using this
    have := h η hη hsum
    rw [hfeval] at hfy
    linarith
theorem hoffman_euclid_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ι → E →ₗ[ℝ] ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y : ι → ℝ, (∃ w, ∀ i, 0 ≤ a i w + y i) →
      ∃ v, (∀ i, 0 ≤ a i v + y i) ∧ ‖v‖ ≤ L * ∑ i, max 0 (-y i) := by
  let g : ι → E := fun i => (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (a i))
  have hg : ∀ i w, inner ℝ (g i) w = a i w := fun i w => by
    simp [g, InnerProductSpace.toDual_symm_apply]
  obtain ⟨K, hK0, hK⟩ := exists_coeff_bound g
  refine ⟨K, hK0, fun y ⟨w0, hw0⟩ => ?_⟩
  set P : Set E := {w | ∀ i, 0 ≤ a i w + y i}
  have hPc : IsClosed P := by
    simp only [P, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (((a i).continuous_of_finiteDimensional).add continuous_const)
  have hPconv : Convex ℝ P := by
    intro u hu w hw α β hα hβ hαβ i
    have h1 := hu i; have h2 := hw i
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have : y i = α * y i + β * y i := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_nonneg hα h1, mul_nonneg hβ h2]
  obtain ⟨v, hvP, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨w0, show w0 ∈ P from hw0⟩ hPc.isComplete
    hPconv 0
  have hVI := (norm_eq_iInf_iff_real_inner_le_zero hPconv hvP).1 hvmin
  set J := Finset.univ.filter (fun i => a i v + y i = 0)
  have hcone : v ∈ coneOf g J := by
    by_contra hnot
    obtain ⟨f, hf, hfv⟩ := exists_dual_of_not_mem_coneOf g J hnot
    set d := (InnerProductSpace.toDual ℝ E).symm f
    have hd : ∀ x, inner ℝ d x = f x := fun x => by simp [d, InnerProductSpace.toDual_symm_apply]
    have hJd : ∀ j ∈ J, 0 ≤ a j d := by
      intro j hj
      have := hf _ (mem_coneOf_of_mem g hj)
      rw [← hd, real_inner_comm, hg] at this; exact this
    set m := ∑ i ∈ Finset.univ.filter (fun i => a i v + y i ≠ 0), |a i d| / (a i v + y i)
    have hm : 0 ≤ m := Finset.sum_nonneg fun i hi => div_nonneg (abs_nonneg _) (hvP i)
    set ε := 1 / (1 + m)
    have hε : 0 < ε := by positivity
    have hnew : v + ε • d ∈ P := by
      intro i
      rw [map_add, map_smul, smul_eq_mul]
      by_cases hi : a i v + y i = 0
      · have := hJd i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        nlinarith
      · have hs : 0 < a i v + y i := lt_of_le_of_ne (hvP i) (Ne.symm hi)
        have hle : |a i d| / (a i v + y i) ≤ m :=
          Finset.single_le_sum (f := fun i => |a i d| / (a i v + y i))
            (fun i _ => div_nonneg (abs_nonneg _) (hvP i))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        rw [div_le_iff₀ hs] at hle
        have h1 : ε * |a i d| ≤ a i v + y i := by
          simp only [ε]
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          nlinarith
        have := neg_abs_le (a i d)
        nlinarith
    have := hVI _ hnew
    rw [zero_sub, add_sub_cancel_left, inner_neg_left, inner_smul_right, real_inner_comm, hd] at this
    nlinarith
  obtain ⟨S, hSJ, hSind, c, hc, hvc⟩ := caratheodory_cone g J v hcone
  have hcoef : ∀ j ∈ S, c j ≤ K * ‖v‖ := by
    intro j hj
    have := hK S hSind c j hj
    rw [← hvc] at this
    exact (le_abs_self _).trans this
  refine ⟨v, hvP, ?_⟩
  have hnorm : ‖v‖ ^ 2 ≤ K * ‖v‖ * ∑ i, max 0 (-y i) := by
    have e1 : ‖v‖ ^ 2 = ∑ j ∈ S, c j * a j v := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 1 [hvc]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, hg]; simp
    have e2 : ∀ j ∈ S, a j v = -y j := fun j hj => by
      have := (Finset.mem_filter.1 (hSJ hj)).2; linarith
    rw [e1, Finset.sum_congr rfl fun j hj => by rw [e2 j hj]]
    calc ∑ j ∈ S, c j * -y j ≤ ∑ j ∈ S, (K * ‖v‖) * max 0 (-y j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := hcoef j hj
          have h2 := hc j
          have h3 : -y j ≤ max 0 (-y j) := le_max_right _ _
          have h4 : 0 ≤ max 0 (-y j) := le_max_left _ _
          calc c j * -y j ≤ c j * max 0 (-y j) := mul_le_mul_of_nonneg_left h3 h2
            _ ≤ K * ‖v‖ * max 0 (-y j) := mul_le_mul_of_nonneg_right h1 h4
      _ = K * ‖v‖ * ∑ j ∈ S, max 0 (-y j) := by rw [Finset.mul_sum]
      _ ≤ K * ‖v‖ * ∑ i, max 0 (-y i) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => le_max_left _ _
  rcases (norm_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hK0 (Finset.sum_nonneg fun i _ => le_max_left _ _)
  · have : ‖v‖ * ‖v‖ ≤ ‖v‖ * (K * ∑ i, max 0 (-y i)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
theorem hoffman_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (a : ι → V →ₗ[ℝ] ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (y : ι → ℝ) (w₀ : V), (∃ w, ∀ i, 0 ≤ a i w + y i) →
      ∃ w, (∀ i, 0 ≤ a i w + y i) ∧ ‖w - w₀‖ ≤ L * ∑ i, max 0 (-(a i w₀ + y i)) := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V := e.symm
  let a' : ι → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →ₗ[ℝ] ℝ :=
    fun i => (a i).comp f.toLinearMap
  obtain ⟨L, hL, h⟩ := hoffman_euclid_zero a'
  refine ⟨‖f‖ * L, mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hL,
    fun y w₀ ⟨w, hw⟩ => ?_⟩
  have ha' : ∀ i u, a' i u = a i (e.symm u) := fun i u => rfl
  obtain ⟨u, hu, hub⟩ := h (fun i => a i w₀ + y i) ⟨e (w - w₀), fun i => by
    rw [ha', ContinuousLinearEquiv.symm_apply_apply, map_sub]; linarith [hw i]⟩
  refine ⟨w₀ + e.symm u, fun i => ?_, ?_⟩
  · have := hu i; rw [ha'] at this; rw [map_add]; linarith
  · rw [add_sub_cancel_left]
    calc ‖f u‖ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
      _ ≤ ‖f‖ * (L * ∑ i, max 0 (-(a i w₀ + y i))) :=
          mul_le_mul_of_nonneg_left hub (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := by ring
end Locking
end
end ConeFarkas
section LockingAbstract
open scoped BigOperators
noncomputable section
open Classical
namespace Locking
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma geom_iter (w : ℕ → V) {c s : ℝ} (hc : 0 ≤ c) (h0 : w 0 = 0)
    (hstep : ∀ k, ‖w (k + 2) - w (k + 1)‖ ≤ c * (‖w (k + 1)‖ + ‖w k‖ + s) * ‖w (k + 1) - w k‖)
    (hsmall : c * (4 * ‖w 1‖ + s) ≤ 1 / 2) :
    ∀ k, ‖w (k + 1) - w k‖ ≤ (1 / 2) ^ k * ‖w 1‖ ∧
      ‖w (k + 1)‖ ≤ 2 * (1 - (1 / 2) ^ (k + 1)) * ‖w 1‖ ∧ ‖w k‖ ≤ 2 * ‖w 1‖ := by
  have hw1 := norm_nonneg (w 1)
  intro k
  induction k with
  | zero => simp [h0]; linarith
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hp : (0:ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    have hp1 : ((1:ℝ) / 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk1 : ‖w (k + 1)‖ ≤ 2 * ‖w 1‖ := by nlinarith
    have hs : 0 ≤ ‖w (k + 1)‖ + ‖w k‖ + s → c * (‖w (k + 1)‖ + ‖w k‖ + s) ≤ 1 / 2 := by
      intro _
      calc c * (‖w (k + 1)‖ + ‖w k‖ + s) ≤ c * (4 * ‖w 1‖ + s) := by
            apply mul_le_mul_of_nonneg_left _ hc; linarith
        _ ≤ 1 / 2 := hsmall
    have hd := hstep k
    have hnn := norm_nonneg (w (k + 1) - w k)
    have h1 : ‖w (k + 2) - w (k + 1)‖ ≤ (1 / 2) ^ (k + 1) * ‖w 1‖ := by
      by_cases hpos : 0 ≤ ‖w (k + 1)‖ + ‖w k‖ + s
      · have := hs hpos
        calc ‖w (k + 2) - w (k + 1)‖ ≤ c * (‖w (k + 1)‖ + ‖w k‖ + s) * ‖w (k + 1) - w k‖ := hd
          _ ≤ 1 / 2 * ((1 / 2) ^ k * ‖w 1‖) := mul_le_mul this ih1 hnn (by norm_num)
          _ = (1 / 2) ^ (k + 1) * ‖w 1‖ := by ring
      · push_neg at hpos
        have : c * (‖w (k + 1)‖ + ‖w k‖ + s) * ‖w (k + 1) - w k‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hpos.le) hnn
        nlinarith
    refine ⟨h1, ?_, hk1⟩
    have := norm_sub_norm_le (w (k + 2)) (w (k + 1))
    have e : ((1:ℝ) / 2) ^ (k + 2) = (1 / 2) ^ (k + 1) / 2 := by ring
    rw [e]
    nlinarith
omit [FiniteDimensional ℝ V] in
lemma bilin_sub_le (B : V →L[ℝ] V →L[ℝ] ℝ) (u u' : V) :
    |B u u - B u' u'| ≤ ‖B‖ * (‖u‖ + ‖u'‖) * ‖u - u'‖ := by
  have e : B u u - B u' u' = B (u - u') u + B u' (u - u') := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]; ring
  rw [e]
  have h1 : |B (u - u') u| ≤ ‖B‖ * ‖u - u'‖ * ‖u‖ := by
    have := B.le_opNorm₂ (u - u') u; rwa [Real.norm_eq_abs] at this
  have h2 : |B u' (u - u')| ≤ ‖B‖ * ‖u'‖ * ‖u - u'‖ := by
    have := B.le_opNorm₂ u' (u - u'); rwa [Real.norm_eq_abs] at this
  have := B.opNorm_nonneg
  calc |B (u - u') u + B u' (u - u')| ≤ |B (u - u') u| + |B u' (u - u')| := abs_add_le _ _
    _ ≤ _ := by nlinarith [norm_nonneg u, norm_nonneg u', norm_nonneg (u - u')]
theorem exists_secondOrder_solution (a : ι → V →ₗ[ℝ] ℝ) (B : ι → V →L[ℝ] V →L[ℝ] ℝ)
    (hstress : ∀ η : ι → ℝ, (∀ i, 0 ≤ η i) → ∑ i, η i • a i = 0 →
      ∀ z, 0 ≤ ∑ i, η i * B i z z)
    (v : V) (hv : ∀ i, 0 ≤ a i v) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ∃ z : V,
      ‖z - t • v‖ ≤ M * t ^ 2 ∧ ∀ i, 0 ≤ a i z + B i z z := by
  obtain ⟨L, hL, hhoff⟩ := hoffman_bound a
  set K := ∑ i, ‖B i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => (B i).opNorm_nonneg
  have hBK : ∀ i, ‖B i‖ ≤ K := fun i =>
    Finset.single_le_sum (f := fun i => ‖B i‖) (fun i _ => (B i).opNorm_nonneg) (Finset.mem_univ i)
  have hfeas : ∀ u : V, ∃ w, ∀ i, 0 ≤ a i w + B i u u := fun u =>
    farkas_finite a _ fun η hη hη0 => hstress η hη hη0 u
  set R := L * K * ‖v‖ ^ 2
  have hR : 0 ≤ R := by positivity
  set c := L * K
  have hc : 0 ≤ c := mul_nonneg hL hK
  set δ := min 1 (1 / (4 * (c * (4 * R + 2 * ‖v‖) + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨2 * R, δ, hδ, fun t ht => ?_⟩
  have ht0 := ht.1
  have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / (4 * (c * (4 * R + 2 * ‖v‖) + 1)) := ht.2.le.trans (min_le_right _ _)
  have hstep_ex : ∀ u : V, ∃ w, (∀ i, 0 ≤ a i w + B i (t • v + u) (t • v + u)) ∧
      ‖w - u‖ ≤ L * ∑ i, max 0 (-(a i u + B i (t • v + u) (t • v + u))) :=
    fun u => hhoff _ u (hfeas _)
  choose step hstep1 hstep2 using hstep_ex
  set w : ℕ → V := fun k => step^[k] 0
  have hw0 : w 0 = 0 := rfl
  have hwsucc : ∀ k, w (k + 1) = step (w k) := fun k => Function.iterate_succ_apply' _ _ _
  have hw1 : ‖w 1‖ ≤ R * t ^ 2 := by
    have h := hstep2 0
    rw [sub_zero] at h
    refine h.trans ?_
    simp only [map_zero, zero_add, add_zero]
    have : ∑ i, max 0 (-(B i (t • v) (t • v))) ≤ K * (t ^ 2 * ‖v‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => max_le (by positivity) ?_
      have h := (B i).le_opNorm₂ (t • v) (t • v)
      rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht0.le] at h
      have := neg_le_abs (B i (t • v) (t • v))
      have := hBK i
      have := (B i).opNorm_nonneg
      nlinarith [norm_nonneg v, sq_nonneg t]
    calc L * ∑ i, max 0 (-(B i (t • v) (t • v))) ≤ L * (K * (t ^ 2 * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left this hL
      _ = R * t ^ 2 := by ring
  have hcontr : ∀ k, ‖w (k + 2) - w (k + 1)‖ ≤
      c * (‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖ := by
    intro k
    have h := hstep2 (w (k + 1))
    rw [← hwsucc] at h
    refine h.trans ?_
    have hfe := hstep1 (w k)
    rw [← hwsucc] at hfe
    have hsum : ∑ i, max 0 (-(a i (w (k + 1)) + B i (t • v + w (k + 1)) (t • v + w (k + 1)))) ≤
        K * ((‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => max_le (by positivity) ?_
      have hb := bilin_sub_le (B i) (t • v + w k) (t • v + w (k + 1))
      have hn1 : ‖t • v + w k‖ ≤ t * ‖v‖ + ‖w k‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have hn2 : ‖t • v + w (k + 1)‖ ≤ t * ‖v‖ + ‖w (k + 1)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have hdiff : t • v + w k - (t • v + w (k + 1)) = -(w (k + 1) - w k) := by abel
      rw [hdiff, norm_neg] at hb
      have h1 := (abs_le.1 hb).2
      have h2 := hfe i
      have hnn := norm_nonneg (w (k + 1) - w k)
      have h3 : ‖B i‖ * (‖t • v + w k‖ + ‖t • v + w (k + 1)‖) * ‖w (k + 1) - w k‖ ≤
          ‖B i‖ * ((‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (B i).opNorm_nonneg) hnn
      linarith
    calc L * _ ≤ L * (K * ((‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖)) :=
          mul_le_mul_of_nonneg_left hsum hL
      _ = _ := by ring
  have hsmall : c * (4 * ‖w 1‖ + 2 * t * ‖v‖) ≤ 1 / 2 := by
    have h1 : 4 * ‖w 1‖ + 2 * t * ‖v‖ ≤ t * (4 * R + 2 * ‖v‖) := by
      have : R * t ^ 2 ≤ R * t := by
        apply mul_le_mul_of_nonneg_left _ hR; nlinarith
      nlinarith
    have h2 : c * (t * (4 * R + 2 * ‖v‖)) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at ht2
      have hX : 0 ≤ c * (4 * R + 2 * ‖v‖) := by positivity
      nlinarith
    calc c * (4 * ‖w 1‖ + 2 * t * ‖v‖) ≤ c * (t * (4 * R + 2 * ‖v‖)) :=
          mul_le_mul_of_nonneg_left h1 hc
      _ ≤ 1 / 2 := h2
  have hgeo := geom_iter w hc hw0 hcontr hsmall
  have hcauchy : CauchySeq w := by
    refine cauchySeq_of_le_geometric (1 / 2) ‖w 1‖ (by norm_num) fun k => ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub, mul_comm]
    exact (hgeo k).1
  obtain ⟨wl, hwl⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwl_norm : ‖wl‖ ≤ 2 * ‖w 1‖ :=
    le_of_tendsto hwl.norm (Filter.Eventually.of_forall fun k => (hgeo k).2.2)
  have hcontA : ∀ i, Continuous (a i) := fun i => (a i).continuous_of_finiteDimensional
  have hcontQ : ∀ i, Continuous fun u : V => B i (t • v + u) (t • v + u) := by
    intro i; fun_prop
  have hfeas_lim : ∀ i, 0 ≤ a i wl + B i (t • v + wl) (t • v + wl) := by
    intro i
    have h1 : Filter.Tendsto (fun k => a i (w (k + 1)) + B i (t • v + w k) (t • v + w k))
        Filter.atTop (nhds (a i wl + B i (t • v + wl) (t • v + wl))) := by
      refine Filter.Tendsto.add ?_ (((hcontQ i).tendsto wl).comp hwl)
      exact ((hcontA i).tendsto wl).comp ((Filter.tendsto_add_atTop_iff_nat 1).2 hwl)
    refine ge_of_tendsto h1 (Filter.Eventually.of_forall fun k => ?_)
    have := hstep1 (w k) i
    rw [← hwsucc] at this
    exact this
  refine ⟨t • v + wl, ?_, fun i => ?_⟩
  · rw [add_sub_cancel_left]
    linarith
  · have := hfeas_lim i
    have := hv i
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith
end Locking
end
end LockingAbstract
section NegativePlane
open scoped BigOperators
noncomputable section
open Classical
variable {ι : Type*}
def quadForm (S : Finset ι) (W : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, W i j * f i * f j
def bilinForm (S : Finset ι) (W : ι → ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, W i j * f i * g j
def NoNegativePlane (S : Finset ι) (W : ι → ι → ℝ) : Prop :=
  ∀ f g : ι → ℝ, ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → quadForm S W (fun i => a * f i + b * g i) < 0
lemma quadForm_comb (S : Finset ι) (W : ι → ι → ℝ) (f g : ι → ℝ) (a b : ℝ) :
    quadForm S W (fun i => a * f i + b * g i) =
      a ^ 2 * bilinForm S W f f + a * b * (bilinForm S W f g + bilinForm S W g f) +
        b ^ 2 * bilinForm S W g g := by
  unfold quadForm bilinForm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
lemma binary_neg_of_disc {A B C : ℝ} (hA : A < 0) (hD : 0 < 4 * A * C - B ^ 2) (a b : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) : A * a ^ 2 + B * a * b + C * b ^ 2 < 0 := by
  have key : 4 * A * (A * a ^ 2 + B * a * b + C * b ^ 2) =
      (2 * A * a + B * b) ^ 2 + (4 * A * C - B ^ 2) * b ^ 2 := by ring
  have hpos : 0 < (2 * A * a + B * b) ^ 2 + (4 * A * C - B ^ 2) * b ^ 2 := by
    rcases hab with ha | hb
    · by_cases hb : b = 0
      · subst hb
        have : 0 < (2 * A * a) ^ 2 := by
          have : 2 * A * a ≠ 0 := by
            have : A ≠ 0 := hA.ne
            positivity
          positivity
        simpa using this
      · have : 0 < b ^ 2 := by positivity
        have := mul_pos hD this
        nlinarith [sq_nonneg (2 * A * a + B * b)]
    · have : 0 < b ^ 2 := by positivity
      have := mul_pos hD this
      nlinarith [sq_nonneg (2 * A * a + B * b)]
  by_contra h
  push_neg at h
  nlinarith
lemma gram_of_negPlane {S : Finset ι} {W : ι → ι → ℝ} {f g : ι → ℝ}
    (h : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → quadForm S W (fun i => a * f i + b * g i) < 0) :
    bilinForm S W f f < 0 ∧
      0 < 4 * bilinForm S W f f * bilinForm S W g g -
        (bilinForm S W f g + bilinForm S W g f) ^ 2 := by
  set A := bilinForm S W f f
  set B := bilinForm S W f g + bilinForm S W g f
  set C := bilinForm S W g g
  have hq : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → A * a ^ 2 + B * a * b + C * b ^ 2 < 0 := by
    intro a b hab
    have := h a b hab
    rw [quadForm_comb] at this
    linarith
  have hA : A < 0 := by simpa using hq 1 0 (Or.inl one_ne_zero)
  refine ⟨hA, ?_⟩
  have h2 := hq B (-2 * A) (Or.inr (by intro h0; apply hA.ne; linarith))
  have : A * B ^ 2 + B * B * (-2 * A) + C * (-2 * A) ^ 2 = A * (4 * A * C - B ^ 2) := by ring
  rw [this] at h2
  by_contra hle
  push_neg at hle
  nlinarith
end
end NegativePlane
section MinkowskiPlane
open scoped BigOperators Real
noncomputable section
open Real Finset
def edgeForm (θ x y : ℝ) : ℝ := 2 * x * y / sin θ - cos θ / sin θ * (x ^ 2 + y ^ 2)
def edgeBilin (θ x y x' y' : ℝ) : ℝ :=
  (x * y' + x' * y) / sin θ - cos θ / sin θ * (x * x' + y * y')
def polyForm (k : ℕ) (θ g : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range k, edgeForm (θ m) (g m) (g ((m + 1) % k))
def polyBilin (k : ℕ) (θ g g' : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range k, edgeBilin (θ m) (g m) (g ((m + 1) % k)) (g' m) (g' ((m + 1) % k))
structure ValidGaps (k : ℕ) (θ : ℕ → ℝ) : Prop where
  three_le : 3 ≤ k
  pos : ∀ m < k, 0 < θ m
  lt_pi : ∀ m < k, θ m < π
  sum_eq : ∑ m ∈ range k, θ m = 2 * π
def NoPosPlane {α : Type*} (q : (α → ℝ) → ℝ) : Prop :=
  ∀ f g : α → ℝ, ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < q (fun m => a * f m + b * g m)
lemma edgeForm_comb (θ x y x' y' a b : ℝ) :
    edgeForm θ (a * x + b * x') (a * y + b * y') =
      a ^ 2 * edgeForm θ x y + 2 * (a * b) * edgeBilin θ x y x' y' + b ^ 2 * edgeForm θ x' y' := by
  unfold edgeForm edgeBilin
  ring
lemma polyForm_comb (k : ℕ) (θ g g' : ℕ → ℝ) (a b : ℝ) :
    polyForm k θ (fun m => a * g m + b * g' m) =
      a ^ 2 * polyForm k θ g + 2 * (a * b) * polyBilin k θ g g' + b ^ 2 * polyForm k θ g' := by
  unfold polyForm polyBilin
  simp only [edgeForm_comb, Finset.mul_sum, ← Finset.sum_add_distrib]
lemma noPosPlane_of_factor {α : Type*} (q : (α → ℝ) → ℝ) (c : ℝ) (L₁ L₂ : (α → ℝ) → ℝ)
    (hL : ∀ (a b : ℝ) (f g : α → ℝ), L₁ (fun m => a * f m + b * g m) = a * L₁ f + b * L₁ g)
    (hq : ∀ f, q f = c * L₁ f * L₂ f) : NoPosPlane q := by
  intro f g h
  by_cases hfg : L₁ g ≠ 0 ∨ -L₁ f ≠ 0
  · have := h (L₁ g) (-L₁ f) hfg
    rw [hq, hL] at this
    have h0 : L₁ g * L₁ f + -L₁ f * L₁ g = 0 := by ring
    rw [h0] at this
    simp at this
  · push_neg at hfg
    have := h 1 0 (Or.inl one_ne_zero)
    rw [hq, hL] at this
    have h0 : (1 : ℝ) * L₁ f + 0 * L₁ g = 0 := by
      have : L₁ f = 0 := by linarith [hfg.2]
      rw [this]; ring
    rw [h0] at this
    simp at this
lemma edgeForm_merge_eq (α β x y z : ℝ) (h1 : sin α ≠ 0) (h2 : sin β ≠ 0)
    (h3 : sin (α + β) ≠ 0) :
    edgeForm (α + β) x z - edgeForm α x y - edgeForm β y z =
      (sin (α + β) * y - sin β * x - sin α * z) ^ 2 / (sin (α + β) * sin α * sin β) := by
  unfold edgeForm
  have hs := sin_add α β
  have hc := cos_add α β
  field_simp
  rw [hs, hc]
  have e1 := sin_sq_add_cos_sq α
  have e2 := sin_sq_add_cos_sq β
  linear_combination (x ^ 2 * sin β ^ 2) * e1 + (z ^ 2 * sin α ^ 2) * e2
lemma edgeForm_merge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < π) (x y z : ℝ) :
    edgeForm α x y + edgeForm β y z ≤ edgeForm (α + β) x z := by
  have s1 : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have s2 : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have s3 : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  have := edgeForm_merge_eq α β x y z s1.ne' s2.ne' s3.ne'
  have : 0 ≤ (sin (α + β) * y - sin β * x - sin α * z) ^ 2 / (sin (α + β) * sin α * sin β) := by
    positivity
  linarith
lemma edgeForm_triangle (a b x y z : ℝ) (ha : sin a ≠ 0) (hb : sin b ≠ 0)
    (hc : sin (2 * π - a - b) ≠ 0) :
    edgeForm a x y + edgeForm b y z + edgeForm (2 * π - a - b) z x =
      (sin b * x + sin (2 * π - a - b) * y + sin a * z) ^ 2 /
        (sin a * sin b * sin (2 * π - a - b)) := by
  have hs : sin (2 * π - a - b) = -(sin a * cos b + cos a * sin b) := by
    rw [show 2 * π - a - b = -(a + b) + 2 * π by ring, sin_add_two_pi, sin_neg, sin_add]
  have hco : cos (2 * π - a - b) = cos a * cos b - sin a * sin b := by
    rw [show 2 * π - a - b = -(a + b) + 2 * π by ring, cos_add_two_pi, cos_neg, cos_add]
  unfold edgeForm
  rw [hco]
  rw [hs] at hc ⊢
  have hc' : sin a * cos b + cos a * sin b ≠ 0 := fun h => hc (by rw [h]; ring)
  rw [div_neg, neg_mul, mul_neg, div_neg, div_neg]
  field_simp
  have e1 := sin_sq_add_cos_sq a
  have e2 := sin_sq_add_cos_sq b
  linear_combination (-x ^ 2 * sin b ^ 2) * e1 + (-z ^ 2 * sin a ^ 2) * e2
lemma edgeForm_parallelogram (α g₀ g₁ g₂ g₃ : ℝ) (hs : sin α ≠ 0) :
    edgeForm α g₀ g₁ + edgeForm (π - α) g₁ g₂ + edgeForm α g₂ g₃ + edgeForm (π - α) g₃ g₀ =
      2 / sin α * ((g₀ + g₂) * (g₁ + g₃)) := by
  unfold edgeForm
  rw [sin_pi_sub, cos_pi_sub]
  field_simp
  ring
lemma sum_range_succ_mod (k : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range k, G ((m + 1) % k) = ∑ m ∈ range k, G m := by
  rcases k with _ | n
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ' G]
    have h1 : ∀ m ∈ range n, G ((m + 1) % (n + 1)) = G (m + 1) := by
      intro m hm
      rw [Nat.mod_eq_of_lt (by simp at hm; omega)]
    rw [Finset.sum_congr rfl h1, Nat.mod_self]
lemma sum_range_rot (k r : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range k, G ((m + r) % k) = ∑ m ∈ range k, G m := by
  induction r generalizing G with
  | zero =>
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.1 hm)]
  | succ r ih =>
    rw [← ih G, ← sum_range_succ_mod k (fun j => G ((j + r) % k))]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Nat.mod_add_mod]
    congr 2
    omega
lemma polyForm_rot (k r : ℕ) (θ g : ℕ → ℝ) :
    polyForm k (fun m => θ ((m + r) % k)) (fun m => g ((m + r) % k)) = polyForm k θ g := by
  unfold polyForm
  rw [← sum_range_rot k r (fun j => edgeForm (θ j) (g j) (g ((j + 1) % k)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Nat.mod_add_mod]
  congr 3
  omega
lemma ValidGaps.rot {k : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps k θ) (r : ℕ) :
    ValidGaps k (fun m => θ ((m + r) % k)) where
  three_le := hv.three_le
  pos m _ := hv.pos _ (Nat.mod_lt _ (by have := hv.three_le; omega))
  lt_pi m _ := hv.lt_pi _ (Nat.mod_lt _ (by have := hv.three_le; omega))
  sum_eq := by rw [sum_range_rot k r θ]; exact hv.sum_eq
lemma noPosPlane_of_rot {k r : ℕ} {θ : ℕ → ℝ}
    (h : NoPosPlane (polyForm k (fun m => θ ((m + r) % k)))) : NoPosPlane (polyForm k θ) := by
  intro f g hfg
  apply h (fun m => f ((m + r) % k)) (fun m => g ((m + r) % k))
  intro a b hab
  have := hfg a b hab
  rw [← polyForm_rot k r] at this
  exact this
lemma polyForm_le_merge (j : ℕ) (θ g : ℕ → ℝ) (hα : 0 < θ j) (hβ : 0 < θ (j + 1))
    (hαβ : θ j + θ (j + 1) < π) :
    polyForm (j + 2) θ g ≤ polyForm (j + 1) (Function.update θ j (θ j + θ (j + 1))) g := by
  unfold polyForm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : ∑ m ∈ range j, edgeForm (θ m) (g m) (g ((m + 1) % (j + 2))) =
      ∑ m ∈ range j, edgeForm (Function.update θ j (θ j + θ (j + 1)) m) (g m)
        (g ((m + 1) % (j + 1))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    rw [Function.update_of_ne (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [h1, Function.update_self, Nat.mod_eq_of_lt (by omega : j + 1 < j + 2),
    show j + 1 + 1 = j + 2 by ring, Nat.mod_self, Nat.mod_self]
  have := edgeForm_merge hα hβ hαβ (g j) (g (j + 1)) (g 0)
  linarith
lemma ValidGaps.merge {j : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps (j + 2) θ) (hj : 2 ≤ j)
    (hαβ : θ j + θ (j + 1) < π) :
    ValidGaps (j + 1) (Function.update θ j (θ j + θ (j + 1))) where
  three_le := by omega
  pos m hm := by
    rcases eq_or_ne m j with rfl | hne
    · rw [Function.update_self]; linarith [hv.pos m (by omega), hv.pos (m + 1) (by omega)]
    · rw [Function.update_of_ne hne]; exact hv.pos m (by omega)
  lt_pi m hm := by
    rcases eq_or_ne m j with rfl | hne
    · rw [Function.update_self]; exact hαβ
    · rw [Function.update_of_ne hne]; exact hv.lt_pi m (by omega)
  sum_eq := by
    have := hv.sum_eq
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at this
    rw [Finset.sum_range_succ, Function.update_self]
    have h1 : ∑ m ∈ range j, Function.update θ j (θ j + θ (j + 1)) m = ∑ m ∈ range j, θ m :=
      Finset.sum_congr rfl fun m hm => by
        rw [Function.update_of_ne (by have := Finset.mem_range.1 hm; omega)]
    rw [h1]; linarith
lemma polyForm_three (θ g : ℕ → ℝ) :
    polyForm 3 θ g = edgeForm (θ 0) (g 0) (g 1) + edgeForm (θ 1) (g 1) (g 2) +
      edgeForm (θ 2) (g 2) (g 0) := by
  simp [polyForm, Finset.sum_range_succ]
lemma polyForm_four (θ g : ℕ → ℝ) :
    polyForm 4 θ g = edgeForm (θ 0) (g 0) (g 1) + edgeForm (θ 1) (g 1) (g 2) +
      edgeForm (θ 2) (g 2) (g 3) + edgeForm (θ 3) (g 3) (g 0) := by
  simp [polyForm, Finset.sum_range_succ]
lemma noPosPlane_three {θ : ℕ → ℝ} (hv : ValidGaps 3 θ) : NoPosPlane (polyForm 3 θ) := by
  have hsum := hv.sum_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have h2 : θ 2 = 2 * π - θ 0 - θ 1 := by linarith
  have hs : ∀ m < 3, sin (θ m) ≠ 0 := fun m hm =>
    (sin_pos_of_pos_of_lt_pi (hv.pos m hm) (hv.lt_pi m hm)).ne'
  have hs2 := hs 2 (by norm_num)
  rw [h2] at hs2
  refine noPosPlane_of_factor _ (1 / (sin (θ 0) * sin (θ 1) * sin (θ 2)))
    (fun g => sin (θ 1) * g 0 + sin (θ 2) * g 1 + sin (θ 0) * g 2)
    (fun g => sin (θ 1) * g 0 + sin (θ 2) * g 1 + sin (θ 0) * g 2) ?_ ?_
  · intro a b f g; ring
  · intro g
    rw [polyForm_three, h2, edgeForm_triangle _ _ _ _ _ (hs 0 (by norm_num)) (hs 1 (by norm_num))
      hs2]
    ring
lemma noPosPlane_parallelogram {θ : ℕ → ℝ} (hv : ValidGaps 4 θ)
    (h01 : θ 1 = π - θ 0) (h12 : θ 2 = θ 0) (h23 : θ 3 = π - θ 0) :
    NoPosPlane (polyForm 4 θ) := by
  have hs : sin (θ 0) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (hv.pos 0 (by norm_num)) (hv.lt_pi 0 (by norm_num))).ne'
  refine noPosPlane_of_factor _ (2 / sin (θ 0)) (fun g => g 0 + g 2) (fun g => g 1 + g 3) ?_ ?_
  · intro a b f g; ring
  · intro g
    rw [polyForm_four, h01, h12, h23, edgeForm_parallelogram _ _ _ _ _ hs]
    ring
lemma exists_short_pair_or_parallelogram {k : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps k θ) (hk : 4 ≤ k) :
    (∃ m < k, θ m + θ ((m + 1) % k) < π) ∨
      (k = 4 ∧ θ 1 = π - θ 0 ∧ θ 2 = θ 0 ∧ θ 3 = π - θ 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hshort, hpar⟩ := hcon
  have hsum2 : ∑ m ∈ range k, (θ m + θ ((m + 1) % k)) = 4 * π := by
    rw [Finset.sum_add_distrib, sum_range_succ_mod k θ, hv.sum_eq]; ring
  have hge : ∑ m ∈ range k, (π : ℝ) ≤ ∑ m ∈ range k, (θ m + θ ((m + 1) % k)) :=
    Finset.sum_le_sum fun m hm => hshort m (Finset.mem_range.1 hm)
  rw [hsum2, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hge
  have hk4 : (k : ℝ) ≤ 4 := by nlinarith [pi_pos]
  have hk' : k = 4 := by
    have : k ≤ 4 := by exact_mod_cast hk4
    omega
  subst hk'
  have hs := hv.sum_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have a0 := hshort 0 (by norm_num)
  have a1 := hshort 1 (by norm_num)
  have a2 := hshort 2 (by norm_num)
  have a3 := hshort 3 (by norm_num)
  norm_num at a0 a1 a2 a3
  apply hpar rfl <;> linarith
theorem polyForm_noPosPlane : ∀ (k : ℕ) (θ : ℕ → ℝ), ValidGaps k θ → NoPosPlane (polyForm k θ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro θ hv
  have hk3 := hv.three_le
  rcases Nat.lt_or_ge k 4 with hk | hk
  · have : k = 3 := by omega
    subst this
    exact noPosPlane_three hv
  rcases exists_short_pair_or_parallelogram hv hk with ⟨m, hm, hshort⟩ | ⟨rfl, h1, h2, h3⟩
  ·
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    set r := m + 2 with hr
    set θ' : ℕ → ℝ := fun i => θ ((i + r) % (j + 2)) with hθ'
    have hv' : ValidGaps (j + 2) θ' := hv.rot r
    have e1 : θ' j = θ m := by
      simp only [θ', r]
      rw [show j + (m + 2) = m + (j + 2) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have e2 : θ' (j + 1) = θ ((m + 1) % (j + 2)) := by
      simp only [θ', r]
      rw [show j + 1 + (m + 2) = (m + 1) + (j + 2) by ring, Nat.add_mod_right]
    have hshort' : θ' j + θ' (j + 1) < π := by rw [e1, e2]; exact hshort
    apply noPosPlane_of_rot (r := r)
    have hmerge := ih (j + 1) (by omega) _ (hv'.merge (by omega) hshort')
    intro f g hfg
    apply hmerge f g
    intro a b hab
    exact lt_of_lt_of_le (hfg a b hab)
      (polyForm_le_merge j θ' _ (hv'.pos j (by omega)) (hv'.pos (j + 1) (by omega)) hshort')
  · exact noPosPlane_parallelogram hv h1 h2 h3
theorem polyForm_minkowski {k : ℕ} {θ : ℕ → ℝ} (hv : ValidGaps k θ) (p g : ℕ → ℝ)
    (hp : 0 < polyForm k θ p) :
    polyForm k θ p * polyForm k θ g ≤ polyBilin k θ p g ^ 2 := by
  by_contra hlt
  push_neg at hlt
  apply polyForm_noPosPlane k θ hv p g
  intro a b hab
  rw [polyForm_comb]
  set A := polyForm k θ p
  set B := polyBilin k θ p g
  set C := polyForm k θ g
  have key : A * (A * a ^ 2 + 2 * (a * b) * B + C * b ^ 2) =
      (A * a + B * b) ^ 2 + (A * C - B ^ 2) * b ^ 2 := by ring
  have hpos : 0 < (A * a + B * b) ^ 2 + (A * C - B ^ 2) * b ^ 2 := by
    rcases eq_or_ne b 0 with hb | hb
    · subst hb
      have ha : a ≠ 0 := by tauto
      have : A * a ≠ 0 := mul_ne_zero hp.ne' ha
      simpa using pow_pos (abs_pos.2 this) 2 |>.trans_eq (sq_abs _)
    · have : 0 < (A * C - B ^ 2) * b ^ 2 := mul_pos (by linarith) (by positivity)
      nlinarith [sq_nonneg (A * a + B * b)]
  have : 0 < A * (A * a ^ 2 + 2 * (a * b) * B + C * b ^ 2) := by rw [key]; exact hpos
  have := (pos_iff_pos_of_mul_pos this).1 hp
  linarith
end
end MinkowskiPlane
section HilbertLorentz
open scoped BigOperators
noncomputable section
open Classical
section Core
variable {κ : Type*} [Fintype κ]
def matBil (H : κ → κ → ℝ) (x w : κ → ℝ) : ℝ := ∑ i, ∑ j, H i j * x i * w j
def wNorm (D : κ → ℝ) (x : κ → ℝ) : ℝ := ∑ i, D i * x i ^ 2
def wInner (D : κ → ℝ) (x w : κ → ℝ) : ℝ := ∑ i, D i * x i * w i
lemma matBil_add_smul (H : κ → κ → ℝ) (x w : κ → ℝ) (t : ℝ) :
    matBil H (fun i => x i + t * w i) (fun i => x i + t * w i) =
      matBil H x x + t * (matBil H x w + matBil H w x) + t ^ 2 * matBil H w w := by
  unfold matBil
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
lemma matBil_comm (H : κ → κ → ℝ) (hs : ∀ i j, H i j = H j i) (x w : κ → ℝ) :
    matBil H x w = matBil H w x := by
  unfold matBil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]; ring
lemma wNorm_add_smul (D x w : κ → ℝ) (t : ℝ) :
    wNorm D (fun i => x i + t * w i) = wNorm D x + t * (2 * wInner D x w) + t ^ 2 * wNorm D w := by
  unfold wNorm wInner
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
lemma matBil_smul (H : κ → κ → ℝ) (x : κ → ℝ) (c : ℝ) :
    matBil H (fun i => c * x i) (fun i => c * x i) = c ^ 2 * matBil H x x := by
  unfold matBil
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
lemma wNorm_smul (D x : κ → ℝ) (c : ℝ) : wNorm D (fun i => c * x i) = c ^ 2 * wNorm D x := by
  unfold wNorm
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
lemma wNorm_nonneg {D : κ → ℝ} (hD : ∀ i, 0 < D i) (x : κ → ℝ) : 0 ≤ wNorm D x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hD i).le (sq_nonneg _)
lemma eq_zero_of_wNorm_eq_zero {D : κ → ℝ} (hD : ∀ i, 0 < D i) {x : κ → ℝ}
    (hx : wNorm D x = 0) (i : κ) : x i = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hD i).le (sq_nonneg (x i))).1
    hx i (Finset.mem_univ _)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hD i).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
lemma eq_zero_of_lin_quad_nonpos {a c : ℝ} (h : ∀ t : ℝ, a * t + c * t ^ 2 ≤ 0) : a = 0 := by
  have h1 := h (a / (1 + |c|))
  have hc : 0 < 1 + |c| := by positivity
  have h2 : a * (a / (1 + |c|)) + c * (a / (1 + |c|)) ^ 2 =
      a ^ 2 * (1 + |c| + c) / (1 + |c|) ^ 2 := by
    field_simp
  rw [h2] at h1
  have h3 : 0 < 1 + |c| + c := by have := neg_abs_le c; linarith
  have h4 : a ^ 2 * (1 + |c| + c) ≤ 0 := by
    have := div_nonpos_iff.1 h1
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · nlinarith [sq_nonneg (1 + |c|)]
    · exact h
  have : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg a))
lemma first_variation (H : κ → κ → ℝ) (D : κ → ℝ) (lam : ℝ) (y w : κ → ℝ)
    (hmax : ∀ t : ℝ, matBil H (fun i => y i + t * w i) (fun i => y i + t * w i) ≤
      lam * wNorm D (fun i => y i + t * w i))
    (hy : matBil H y y = lam * wNorm D y) :
    matBil H y w + matBil H w y = lam * (2 * wInner D y w) := by
  have := eq_zero_of_lin_quad_nonpos (a := matBil H y w + matBil H w y - lam * (2 * wInner D y w))
    (c := matBil H w w - lam * wNorm D w) fun t => by
      have h := hmax t
      rw [matBil_add_smul, wNorm_add_smul] at h
      nlinarith
  linarith
def matVec (H : κ → κ → ℝ) (x : κ → ℝ) (i : κ) : ℝ := ∑ j, H i j * x j
lemma matBil_eq_sum_matVec (H : κ → κ → ℝ) (x w : κ → ℝ) :
    matBil H x w = ∑ i, x i * matVec H w i := by
  unfold matBil matVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
lemma matBil_eq_sum_matVec' (H : κ → κ → ℝ) (hs : ∀ i j, H i j = H j i) (x w : κ → ℝ) :
    matBil H x w = ∑ j, w j * matVec H x j := by
  rw [matBil_comm H hs, matBil_eq_sum_matVec]
lemma pos_of_eigen_nonneg (H : κ → κ → ℝ) (D : κ → ℝ) (c : ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hconn : ∀ U : Finset κ, U.Nonempty → U ≠ Finset.univ → ∃ i ∈ U, ∃ j ∉ U, 0 < H i j)
    (v : κ → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hv : ∃ i, v i ≠ 0)
    (heig : ∀ i, matVec H v i = c * D i * v i) : ∀ i, 0 < v i := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  set U := Finset.univ.filter (fun i => v i = 0)
  have hU : U.Nonempty := ⟨i₀, by simp [U]; linarith [hv0 i₀]⟩
  have hU' : U ≠ Finset.univ := by
    obtain ⟨k, hk⟩ := hv
    intro h
    have : k ∈ U := h ▸ Finset.mem_univ k
    simp [U] at this
    exact hk this
  obtain ⟨i, hi, j, hj, hij⟩ := hconn U hU hU'
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hvj : 0 < v j := lt_of_le_of_ne (hv0 j) (Ne.symm hj)
  have h1 := heig i
  rw [hi, mul_zero] at h1
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  have h2 : 0 < matVec H v i := by
    unfold matVec
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have : 0 ≤ ∑ k ∈ Finset.univ.erase j, H i k * v k := by
      refine Finset.sum_nonneg fun k _ => ?_
      rcases eq_or_ne i k with rfl | hik
      · rw [hi, mul_zero]
      · exact mul_nonneg (hoff i k hik) (hv0 k)
    have : 0 < H i j * v j := mul_pos hij hvj
    linarith
  linarith
theorem nonpos_on_hyperplane_of_bochner (H : κ → κ → ℝ) (hs : ∀ i j, H i j = H j i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hconn : ∀ U : Finset κ, U.Nonempty → U ≠ Finset.univ → ∃ i ∈ U, ∃ j ∉ U, 0 < H i j)
    (h : κ → ℝ) (hh : ∀ i, 0 < h i) (hb : ∀ i, 0 < matVec H h i)
    (hboch : ∀ f, matBil H f f ≤ ∑ i, h i / matVec H h i * matVec H f i ^ 2)
    (x : κ → ℝ) (hx : ∑ i, matVec H h i * x i = 0) : matBil H x x ≤ 0 := by
  set b := matVec H h with hbdef
  set D : κ → ℝ := fun i => b i / h i with hDdef
  have hD : ∀ i, 0 < D i := fun i => div_pos (hb i) (hh i)
  have hDh : ∀ i, D i * h i = b i := fun i => div_mul_cancel₀ _ (hh i).ne'
  by_contra hpos
  push_neg at hpos
  set V : Set (κ → ℝ) := {z | ∑ i, b i * z i = 0}
  have hVlin : ∀ z w, z ∈ V → w ∈ V → ∀ t : ℝ, (fun i => z i + t * w i) ∈ V := by
    intro z w hz hw t
    simp only [V, Set.mem_setOf_eq] at hz hw ⊢
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hz]
    simp only [mul_left_comm (b _) t, ← Finset.mul_sum, hw, mul_zero, add_zero]
  have hVsmul : ∀ z, z ∈ V → ∀ c : ℝ, (fun i => c * z i) ∈ V := by
    intro z hz c
    simp only [V, Set.mem_setOf_eq] at hz ⊢
    simp only [mul_left_comm (b _) c, ← Finset.mul_sum, hz, mul_zero]
  set R : ℝ := ∑ i, (1 + 1 / D i)
  have hsphere_bdd : ∀ z, wNorm D z = 1 → ‖z‖ ≤ R := by
    intro z hz
    have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => by have := hD i; positivity
    refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
    have hzi : D i * z i ^ 2 ≤ 1 := by
      rw [← hz]
      exact Finset.single_le_sum (f := fun i => D i * z i ^ 2)
        (fun i _ => mul_nonneg (hD i).le (sq_nonneg _)) (Finset.mem_univ i)
    have h1 : z i ^ 2 ≤ 1 / D i := by rw [le_div_iff₀ (hD i)]; linarith
    have h2 : |z i| ≤ 1 + 1 / D i := by
      nlinarith [sq_abs (z i), abs_nonneg (z i), sq_nonneg (|z i| - 1)]
    rw [Real.norm_eq_abs]
    calc |z i| ≤ 1 + 1 / D i := h2
      _ ≤ R := Finset.single_le_sum (f := fun i => 1 + 1 / D i)
          (fun i _ => by have := hD i; positivity) (Finset.mem_univ i)
  have hcontQ : Continuous fun z : κ → ℝ => matBil H z z := by
    unfold matBil; fun_prop
  have hcontN : Continuous fun z : κ → ℝ => wNorm D z := by
    unfold wNorm; fun_prop
  have hcontL : Continuous fun z : κ → ℝ => ∑ i, b i * z i := by fun_prop
  have hnorm : ∀ z, z ≠ 0 → 0 < wNorm D z := by
    intro z hz
    rcases (wNorm_nonneg hD z).lt_or_eq with h | h
    · exact h
    · exact absurd (funext fun i => eq_zero_of_wNorm_eq_zero hD h.symm i) hz
  have hscale : ∀ z, z ≠ 0 → wNorm D (fun i => (wNorm D z)⁻¹ ^ (1/2 : ℝ) * z i) = 1 := by
    intro z hz
    rw [wNorm_smul]
    have := hnorm z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp
  set KV := {z : κ → ℝ | wNorm D z = 1 ∧ ∑ i, b i * z i = 0}
  have hKV : IsCompact KV := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq hcontN continuous_const).inter (isClosed_eq hcontL continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := R)).subset fun z hz => by
        simpa using hsphere_bdd z hz.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [matBil] at hpos
  set x' := fun i => (wNorm D x)⁻¹ ^ (1/2 : ℝ) * x i
  have hx'K : x' ∈ KV := ⟨hscale x hx0, hVsmul x hx _⟩
  obtain ⟨y, hyK, hymax⟩ := hKV.exists_isMaxOn ⟨x', hx'K⟩ hcontQ.continuousOn
  set lam := matBil H y y
  have hlam_pos : 0 < lam := by
    have h1 : matBil H x' x' ≤ lam := hymax hx'K
    have hq : matBil H x' x' = ((wNorm D x)⁻¹ ^ (1/2 : ℝ)) ^ 2 * matBil H x x := matBil_smul _ _ _
    have : 0 < matBil H x' x' := by
      rw [hq]
      have : 0 < (wNorm D x)⁻¹ ^ (1/2 : ℝ) := by have := hnorm x hx0; positivity
      positivity
    linarith
  have hboundV : ∀ z ∈ V, matBil H z z ≤ lam * wNorm D z := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [matBil, wNorm]
    · have hzK : (fun i => (wNorm D z)⁻¹ ^ (1/2 : ℝ) * z i) ∈ KV :=
        ⟨hscale z hz0, hVsmul z hz _⟩
      have h1 := hymax hzK
      simp only [Set.mem_setOf_eq] at h1
      rw [matBil_smul] at h1
      have hN := hnorm z hz0
      have hc : ((wNorm D z)⁻¹ ^ (1/2 : ℝ)) ^ 2 = (wNorm D z)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hc] at h1
      have := mul_le_mul_of_nonneg_left h1 hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this
      linarith
  have hyN : wNorm D y = 1 := hyK.1
  have hyV : y ∈ V := hyK.2
  have hvar : ∀ w ∈ V, matBil H y w = lam * wInner D y w := by
    intro w hw
    have := first_variation H D lam y w (fun t => hboundV _ (hVlin y w hyV hw t))
      (by rw [hyN, mul_one])
    rw [matBil_comm H hs w y] at this
    linarith
  set r : κ → ℝ := fun i => matVec H y i - lam * D i * y i
  have hr_h : ∑ i, r i * h i = 0 := by
    have h1 : ∑ i, matVec H y i * h i = ∑ i, b i * y i := by
      calc ∑ i, matVec H y i * h i = matBil H h y := by
            rw [matBil_eq_sum_matVec]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∑ i, b i * y i := by
            rw [matBil_eq_sum_matVec' H hs]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ∑ i, lam * D i * y i * h i = lam * ∑ i, b i * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hDh i]; ring
    simp only [r, sub_mul, Finset.sum_sub_distrib, h1, h2]
    rw [show ∑ i, b i * y i = 0 from hyV]; ring
  have hr_w : ∀ w ∈ V, ∑ i, r i * w i = 0 := by
    intro w hw
    have := hvar w hw
    rw [matBil_eq_sum_matVec' H hs] at this
    simp only [r, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ i, lam * D i * y i * w i = lam * wInner D y w := by
      rw [wInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, ← this, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  haveI : Nonempty κ := by
    by_contra hc
    exact hx0 (funext fun i => absurd ⟨i⟩ hc)
  have hbh : 0 < ∑ i, b i * h i :=
    Finset.sum_pos (fun i _ => mul_pos (hb i) (hh i)) ⟨Classical.arbitrary κ, Finset.mem_univ _⟩
  have hr0 : ∀ i, r i = 0 := by
    set α := (∑ i, b i * r i) / ∑ i, b i * h i
    have hwV : (fun i => r i + (-α) * h i) ∈ V := by
      simp only [V, Set.mem_setOf_eq, mul_add, Finset.sum_add_distrib]
      simp only [mul_left_comm (b _) (-α), ← Finset.mul_sum]
      simp only [α]; field_simp; ring
    have := hr_w _ hwV
    simp only [mul_add, Finset.sum_add_distrib] at this
    have h3 : ∑ i, r i * (-α * h i) = 0 := by
      simp only [mul_left_comm (r _) (-α), ← Finset.mul_sum, hr_h, mul_zero]
    rw [h3, add_zero] at this
    have hsq : ∑ i, r i ^ 2 = 0 := by rw [← this]; simp [sq]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (r i)).1 hsq i
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have heig : ∀ i, matVec H y i = lam * D i * y i := fun i => by
    have := hr0 i; simp only [r] at this; linarith
  have hlam1 : 1 ≤ lam := by
    have h1 := hboch y
    have h2 : ∑ i, h i / b i * matVec H y i ^ 2 = lam ^ 2 * wNorm D y := by
      rw [wNorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heig i]
      have := hh i; have := hb i
      simp only [D]; field_simp
    rw [h2, hyN] at h1
    nlinarith
  set K := {z : κ → ℝ | wNorm D z = 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcontN continuous_const) ?_
    exact (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := R)).subset fun z hz => by
      simpa using hsphere_bdd z hz
  obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨y, hyN⟩ hcontQ.continuousOn
  set mu := matBil H z z
  have hbound : ∀ w, matBil H w w ≤ mu * wNorm D w := by
    intro w
    by_cases hw0 : w = 0
    · subst hw0; simp [matBil, wNorm]
    · have hwK : (fun i => (wNorm D w)⁻¹ ^ (1/2 : ℝ) * w i) ∈ K := hscale w hw0
      have h1 := hzmax hwK
      simp only [Set.mem_setOf_eq] at h1
      rw [matBil_smul] at h1
      have hN := hnorm w hw0
      have hc : ((wNorm D w)⁻¹ ^ (1/2 : ℝ)) ^ 2 = (wNorm D w)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hc] at h1
      have := mul_le_mul_of_nonneg_left h1 hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this
      linarith
  have habs_ge : ∀ w : κ → ℝ, matBil H w w ≤ matBil H (fun i => |w i|) (fun i => |w i|) := by
    intro w
    unfold matBil
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [mul_assoc, mul_assoc, ← abs_mul_abs_self (w i)]
    · rw [mul_assoc, mul_assoc, ← abs_mul (w i) (w j)]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (hoff i j hij)
  have hwNorm_abs : ∀ w : κ → ℝ, wNorm D (fun i => |w i|) = wNorm D w := by
    intro w; simp [wNorm, sq_abs]
  have hglob_eig : ∀ w, matBil H w w = mu * wNorm D w → ∀ i, matVec H w i = mu * D i * w i := by
    intro w hw
    have hvar' : ∀ v, matBil H w v = mu * wInner D w v := by
      intro v
      have := first_variation H D mu w v (fun t => hbound _) hw
      rw [matBil_comm H hs v w] at this
      linarith
    set r' : κ → ℝ := fun i => matVec H w i - mu * D i * w i
    have : ∑ i, r' i * r' i = 0 := by
      have := hvar' r'
      rw [matBil_eq_sum_matVec' H hs] at this
      simp only [r', sub_mul, Finset.sum_sub_distrib]
      have h2 : ∑ i, mu * D i * w i * r' i = mu * wInner D w r' := by
        rw [wInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2, ← this, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (r' i)).1 this i
      (Finset.mem_univ _)
    have := mul_self_eq_zero.1 this
    simp only [r'] at this
    linarith
  have hmu : mu = 1 := by
    have hzabs : matBil H (fun i => |z i|) (fun i => |z i|) = mu * wNorm D (fun i => |z i|) := by
      apply le_antisymm (hbound _)
      rw [hwNorm_abs, hzK.out, mul_one]
      exact habs_ge z
    have he := hglob_eig _ hzabs
    have h1 : ∑ i, h i * matVec H (fun i => |z i|) i = ∑ i, b i * |z i| := by
      rw [← matBil_eq_sum_matVec, matBil_eq_sum_matVec' H hs]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    have h2 : ∑ i, h i * matVec H (fun i => |z i|) i = mu * ∑ i, b i * |z i| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [he i, ← hDh i]; ring
    have hz0 : ∃ i, z i ≠ 0 := by
      by_contra hc; push_neg at hc
      have : wNorm D z = 0 := by simp [wNorm, hc]
      rw [hzK.out] at this; exact one_ne_zero this
    have hpos : 0 < ∑ i, b i * |z i| := by
      obtain ⟨i, hi⟩ := hz0
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hb j).le (abs_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (hb i) (abs_pos.2 hi)⟩
    have : (mu - 1) * ∑ i, b i * |z i| = 0 := by rw [sub_mul, ← h2, h1]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hmu_ge : lam ≤ mu := hzmax hyN
  have hlam : lam = 1 := by linarith
  have hy_glob : matBil H y y = mu * wNorm D y := by rw [hyN, hmu, mul_one]; exact hlam
  have hyabs : matBil H (fun i => |y i|) (fun i => |y i|) = mu * wNorm D (fun i => |y i|) := by
    apply le_antisymm (hbound _)
    rw [hwNorm_abs, hyN, mul_one]
    calc mu = matBil H y y := by rw [hy_glob, hyN, mul_one]
      _ ≤ _ := habs_ge y
  have he1 := hglob_eig _ hy_glob
  have he2 := hglob_eig _ hyabs
  have hlin : ∀ (s : ℝ), ∀ i, matVec H (fun j => (|y j| + s * y j) / 2) i =
      mu * D i * ((|y i| + s * y i) / 2) := by
    intro s i
    have : matVec H (fun j => (|y j| + s * y j) / 2) i =
        (matVec H (fun j => |y j|) i + s * matVec H y i) / 2 := by
      unfold matVec
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, he1 i, he2 i]; ring
  have hypos : ∀ s : ℝ, (s = 1 ∨ s = -1) → (∃ i, (|y i| + s * y i) / 2 ≠ 0) →
      ∀ i, 0 < (|y i| + s * y i) / 2 := by
    intro s hs' hne
    refine pos_of_eigen_nonneg H D mu hoff hconn _ (fun i => ?_) hne (hlin s)
    rcases hs' with rfl | rfl
    · have := neg_abs_le (y i); linarith
    · have := le_abs_self (y i); linarith
  have hyV' : ∑ i, b i * y i = 0 := hyV
  have hy0 : ∃ i, y i ≠ 0 := by
    by_contra hc; push_neg at hc
    have : wNorm D y = 0 := by simp [wNorm, hc]
    rw [hyN] at this; exact one_ne_zero this
  by_cases hp : ∃ i, (|y i| + 1 * y i) / 2 ≠ 0
  · by_cases hm : ∃ i, (|y i| + (-1) * y i) / 2 ≠ 0
    · have h1 := hypos 1 (Or.inl rfl) hp
      have h2 := hypos (-1) (Or.inr rfl) hm
      obtain ⟨i⟩ : Nonempty κ := ⟨Classical.choose hy0⟩
      have a1 := h1 i
      have a2 := h2 i
      rcases le_or_gt 0 (y i) with hyi | hyi
      · rw [abs_of_nonneg hyi] at a2; linarith
      · rw [abs_of_neg hyi] at a1; linarith
    · push_neg at hm
      have hge : ∀ i, 0 ≤ y i := fun i => by
        have := hm i
        have := neg_abs_le (y i)
        have : |y i| = y i := by linarith
        rw [← this]; exact abs_nonneg _
      obtain ⟨i, hi⟩ := hy0
      have : 0 < ∑ i, b i * y i := Finset.sum_pos' (fun j _ => mul_nonneg (hb j).le (hge j))
        ⟨i, Finset.mem_univ _, mul_pos (hb i) (lt_of_le_of_ne (hge i) (Ne.symm hi))⟩
      linarith
  · push_neg at hp
    have hle : ∀ i, y i ≤ 0 := fun i => by
      have := hp i
      have : |y i| = -y i := by linarith
      have := abs_nonneg (y i)
      linarith
    obtain ⟨i, hi⟩ := hy0
    have : ∑ i, b i * y i < 0 := by
      have : 0 < ∑ i, b i * (-y i) := Finset.sum_pos'
        (fun j _ => mul_nonneg (hb j).le (by linarith [hle j]))
        ⟨i, Finset.mem_univ _, mul_pos (hb i) (by
          have := lt_of_le_of_ne (hle i) hi; linarith)⟩
      simp only [mul_neg, Finset.sum_neg_distrib] at this
      linarith
    linarith
end Core
section Finset
variable {ι : Type*}
def extS (S : Finset ι) (f : S → ℝ) (i : ι) : ℝ := if h : i ∈ S then f ⟨i, h⟩ else 0
lemma extS_coe (S : Finset ι) (f : S → ℝ) (i : S) : extS S f i = f i := by
  simp [extS, i.2]
theorem noNegativePlane_of_bochner {S : Finset ι} {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hconn : ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ W i j < 0)
    (h : ι → ℝ) (hh : ∀ i ∈ S, 0 < h i) (hb : ∀ i ∈ S, 0 < -∑ j ∈ S, W i j * h j)
    (hboch : ∀ f : ι → ℝ, -quadForm S W f ≤
      ∑ i ∈ S, h i / (-∑ j ∈ S, W i j * h j) * (∑ j ∈ S, W i j * f j) ^ 2) :
    NoNegativePlane S W := by
  intro f g hfg
  set c : ι → ℝ := fun i => -∑ j ∈ S, W i j * h j
  obtain ⟨x, hxneg, hxc⟩ : ∃ x : ι → ℝ, quadForm S W x < 0 ∧ ∑ i ∈ S, c i * x i = 0 := by
    set α := ∑ i ∈ S, c i * g i
    set β := ∑ i ∈ S, c i * f i
    by_cases hab : α ≠ 0 ∨ -β ≠ 0
    · refine ⟨_, hfg α (-β) hab, ?_⟩
      simp only [mul_add, Finset.sum_add_distrib]
      simp only [mul_left_comm (c _) α, mul_left_comm (c _) (-β), ← Finset.mul_sum]
      ring
    · push_neg at hab
      refine ⟨fun i => 1 * f i + 0 * g i, hfg 1 0 (Or.inl one_ne_zero), ?_⟩
      simp only [one_mul, zero_mul, add_zero]
      linarith [hab.2]
  set H : S → S → ℝ := fun i j => -W i j
  have hHs : ∀ i j, H i j = H j i := fun i j => by simp [H, hWs]
  have hHoff : ∀ i j, i ≠ j → 0 ≤ H i j := fun i j hij => by
    have := hneg i i.2 j j.2 (fun h => hij (Subtype.ext h))
    simp only [H]; linarith
  have hHconn : ∀ U : Finset S, U.Nonempty → U ≠ Finset.univ → ∃ i ∈ U, ∃ j ∉ U, 0 < H i j := by
    intro U hU hU'
    set U' : Finset ι := U.map (Function.Embedding.subtype _)
    have hsub : U' ⊆ S := fun i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi; exact j.2
    have hne : U'.Nonempty := hU.map
    have hne' : U' ≠ S := by
      intro heq
      apply hU'
      ext i
      simp only [Finset.mem_univ, iff_true]
      have : (i : ι) ∈ U' := by rw [heq]; exact i.2
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 this
      rwa [show j = i from Subtype.ext hji] at hj
    obtain ⟨i, hi, j, hjS, hjU, hW⟩ := hconn U' hsub hne hne'
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    refine ⟨i', hi', ⟨j, hjS⟩, fun hj => hjU (Finset.mem_map.2 ⟨_, hj, rfl⟩), ?_⟩
    simp only [H]; simpa using hW
  have hsum : ∀ F : ι → ℝ, ∑ i : S, F i = ∑ i ∈ S, F i := fun F => Finset.sum_coe_sort S F
  have hmatVec : ∀ (y : ι → ℝ) (i : S), matVec H (fun j => y j) i = -∑ j ∈ S, W i j * y j := by
    intro y i
    simp only [matVec, H, neg_mul, Finset.sum_neg_distrib]
    rw [hsum (fun j => W i j * y j)]
  have hmatBil : ∀ y : ι → ℝ, matBil H (fun j => y j) (fun j => y j) = -quadForm S W y := by
    intro y
    simp only [matBil, H, quadForm, neg_mul, Finset.sum_neg_distrib]
    rw [hsum (fun i => ∑ j : S, W i j * y i * y j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hsum (fun j => W i j * y i * y j)
  have key := nonpos_on_hyperplane_of_bochner H hHs hHoff hHconn (fun i => h i)
    (fun i => hh i i.2) (fun i => by rw [hmatVec]; exact hb i i.2) (fun f' => by
      have h1 := hboch (extS S f')
      have e2 : matBil H f' f' = -quadForm S W (extS S f') := by
        rw [← hmatBil (extS S f')]; simp only [extS_coe]
      have e3 : ∀ i, matVec H f' i = -∑ j ∈ S, W i j * extS S f' j := fun i => by
        rw [← hmatVec]; simp only [extS_coe]
      rw [e2]
      simp only [e3, hmatVec, neg_sq]
      rw [hsum (fun i => h i / (-∑ j ∈ S, W i j * h j) * (∑ j ∈ S, W i j * extS S f' j) ^ 2)]
      exact h1)
    (fun i => x i) (by
      simp only [hmatVec]
      rw [hsum (fun i => (-∑ j ∈ S, W i j * h j) * x i)]
      exact hxc)
  rw [hmatBil] at key
  linarith
lemma polyBilin_self (k : ℕ) (θ p : ℕ → ℝ) : polyBilin k θ p p = polyForm k θ p := by
  unfold polyBilin polyForm edgeBilin edgeForm
  refine Finset.sum_congr rfl fun m _ => ?_
  ring
theorem noNegativePlane_of_facetForms {S : Finset ι} {W : ι → ι → ℝ}
    (hWs : ∀ i j, W i j = W j i) (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hconn : ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ W i j < 0)
    (h : ι → ℝ) (hh : ∀ i ∈ S, 0 < h i)
    (k : ι → ℕ) (θ : ι → ℕ → ℝ) (hθ : ∀ i ∈ S, ValidGaps (k i) (θ i))
    (G : ι → (ι → ℝ) → ℕ → ℝ)
    (hrow : ∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, W i j * f j = polyBilin (k i) (θ i) (G i h) (G i f))
    (hsym : ∀ f : ι → ℝ, -quadForm S W f = ∑ i ∈ S, h i * polyForm (k i) (θ i) (G i f))
    (harea : ∀ i ∈ S, 0 < polyForm (k i) (θ i) (G i h)) :
    NoNegativePlane S W := by
  have hb : ∀ i ∈ S, -∑ j ∈ S, W i j * h j = polyForm (k i) (θ i) (G i h) := fun i hi => by
    rw [hrow h i hi, polyBilin_self]
  have hb' : ∀ i ∈ S, 0 < -∑ j ∈ S, W i j * h j := fun i hi => (hb i hi).symm ▸ harea i hi
  refine noNegativePlane_of_bochner hWs hneg hconn h hh hb' fun f => ?_
  rw [hsym f]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [hb i hi]
  have hp := harea i hi
  have hmin := polyForm_minkowski (hθ i hi) (G i h) (G i f) hp
  have hW : (∑ j ∈ S, W i j * f j) ^ 2 = polyBilin (k i) (θ i) (G i h) (G i f) ^ 2 := by
    rw [← hrow f i hi, neg_sq]
  rw [hW, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hh i hi).le
  rw [le_div_iff₀ hp]
  linarith
end Finset
end
end HilbertLorentz
section Polytope
open scoped BigOperators
noncomputable section
open Classical
abbrev Space3 := EuclideanSpace ℝ (Fin 3)
variable {ι : Type*}
def polyK (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) : Set Space3 :=
  {x | ∀ k ∈ S, inner ℝ (u k) x ≤ h k}
def polyFacet (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i : ι) : Set Space3 :=
  {x | x ∈ polyK S u h ∧ inner ℝ (u i) x = h i}
def FacetsPresent (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) : Prop :=
  ∀ i ∈ S, ∃ x : Space3, inner ℝ (u i) x = h i ∧ ∀ k ∈ S, k ≠ i → inner ℝ (u k) x < h k
def polytopeHessian (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then
    ∑ k ∈ S.erase i, Metric.diam (polyFacet S u h i ∩ polyFacet S u h k) /
      √(1 - inner ℝ (u i) (u k) ^ 2) * inner ℝ (u i) (u k)
  else
    -(Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) / √(1 - inner ℝ (u i) (u j) ^ 2))
lemma polytopeHessian_symm (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i j : ι) :
    polytopeHessian S u h i j = polytopeHessian S u h j i := by
  unfold polytopeHessian
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), Set.inter_comm, real_inner_comm]
lemma polytopeHessian_offdiag_nonpos (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) {i j : ι}
    (hij : i ≠ j) : polytopeHessian S u h i j ≤ 0 := by
  unfold polytopeHessian
  rw [if_neg hij, neg_nonpos]
  exact div_nonneg Metric.diam_nonneg (Real.sqrt_nonneg _)
end
end Polytope
section PolytopeConnected
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι : Type*}
lemma exists_orth_pair (a b : Space3) :
    ∃ n : Space3, n ≠ 0 ∧ inner ℝ n a = 0 ∧ inner ℝ n b = 0 := by
  let f : Space3 →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi (fun i : Fin 2 => (innerₛₗ ℝ (![a, b] i) : Space3 →ₗ[ℝ] ℝ))
  have hlt : Module.finrank ℝ (Fin 2 → ℝ) < Module.finrank ℝ Space3 := by simp
  have hker := LinearMap.ker_ne_bot_of_finrank_lt hlt (f := f)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h0 := congrFun (LinearMap.mem_ker.1 hn) 0
  have h1 := congrFun (LinearMap.mem_ker.1 hn) 1
  simp [f] at h0 h1
  exact ⟨n, hn0, by rw [real_inner_comm]; exact h0, by rw [real_inner_comm]; exact h1⟩
lemma polyK_isClosed (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) : IsClosed (polyK S u h) := by
  have : polyK S u h = ⋂ k ∈ S, {x | inner ℝ (u k) x ≤ h k} := by
    ext x; simp [polyK]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) continuous_const
lemma polyFacet_isClosed (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) (i : ι) :
    IsClosed (polyFacet S u h i) :=
  (polyK_isClosed S u h).inter (isClosed_eq (by fun_prop) continuous_const)
lemma eventually_affine_ne_zero (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), a + b * t ≠ 0 := by
  rcases hab with ha | hb
  · have : ∀ᶠ t in 𝓝 (0 : ℝ), a + b * t ≠ 0 := by
      have hc : Continuous fun t : ℝ => a + b * t := by fun_prop
      have := hc.continuousAt (x := 0) |>.eventually_ne (by simpa using ha)
      exact this
    exact nhdsWithin_le_nhds this
  · by_cases ha : a = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ha, zero_add]
      exact mul_ne_zero hb ht
    · have : ∀ᶠ t in 𝓝 (0 : ℝ), a + b * t ≠ 0 := by
        have hc : Continuous fun t : ℝ => a + b * t := by fun_prop
        exact hc.continuousAt (x := 0) |>.eventually_ne (by simpa using ha)
      exact nhdsWithin_le_nhds this
lemma exists_interior_point {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hfac : FacetsPresent S u h) {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ c : Space3, ∀ k ∈ S, inner ℝ (u k) c < h k := by
  choose! p hp1 hp2 using hfac
  refine ⟨(S.card : ℝ)⁻¹ • ∑ i ∈ S, p i, fun k hk => ?_⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  rw [inner_smul_right, inner_sum]
  have hlt : ∑ i ∈ S, inner ℝ (u k) (p i) < ∑ i ∈ S, h k := by
    apply Finset.sum_lt_sum
    · intro i hi
      by_cases hik : k = i
      · subst hik; rw [hp1 k hi]
      · exact (hp2 i hi k hk hik).le
    · obtain ⟨i, hi, hik⟩ : ∃ i ∈ S, k ≠ i := by
        by_cases hka : k = a
        · exact ⟨b, hb, by rw [hka]; exact hab⟩
        · exact ⟨a, ha, hka⟩
      exact ⟨i, hi, hp2 i hi k hk hik⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  calc (S.card : ℝ)⁻¹ * ∑ i ∈ S, inner ℝ (u k) (p i) < (S.card : ℝ)⁻¹ * (S.card * h k) :=
        mul_lt_mul_of_pos_left hlt (inv_pos.2 hcard)
    _ = h k := by field_simp
section Gauge
variable {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
def gaugeP (S : Finset ι) (hS : S.Nonempty) (u : ι → Space3) (h : ι → ℝ) (c d : Space3) : ℝ :=
  S.sup' hS (fun k => inner ℝ (u k) d / (h k - inner ℝ (u k) c))
def radP (S : Finset ι) (hS : S.Nonempty) (u : ι → Space3) (h : ι → ℝ) (c d : Space3) :
    Space3 :=
  c + (gaugeP S hS u h c d)⁻¹ • d
variable (hS : S.Nonempty) {c : Space3} (hc : ∀ k ∈ S, inner ℝ (u k) c < h k)
include hc
omit hc in
lemma gaugeP_continuous : Continuous (gaugeP S hS u h c) :=
  Continuous.finset_sup'_apply hS fun k _ => by fun_prop
lemma inner_le_gaugeP {k : ι} (hk : k ∈ S) (d : Space3) :
    inner ℝ (u k) d ≤ gaugeP S hS u h c d * (h k - inner ℝ (u k) c) := by
  have h1 := Finset.le_sup' (fun k => inner ℝ (u k) d / (h k - inner ℝ (u k) c)) hk
  rw [← div_le_iff₀ (sub_pos.2 (hc k hk))]
  exact h1
lemma gaugeP_pos (hbdd : Bornology.IsBounded (polyK S u h)) {d : Space3} (hd : d ≠ 0) :
    0 < gaugeP S hS u h c d := by
  by_contra hle
  push_neg at hle
  have hall : ∀ k ∈ S, inner ℝ (u k) d ≤ 0 := fun k hk => by
    have := inner_le_gaugeP hS hc hk d
    have := sub_pos.2 (hc k hk)
    nlinarith
  have hmem : ∀ s : ℝ, 0 ≤ s → c + s • d ∈ polyK S u h := fun s hs k hk => by
    rw [inner_add_right, inner_smul_right]
    nlinarith [hall k hk, hc k hk]
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hR0 : ‖c‖ ≤ R := by simpa using hR _ (hmem 0 le_rfl)
  set s := (R + ‖c‖ + 1) / ‖d‖ with hsdef
  have hs0 : 0 ≤ s := div_nonneg (by linarith [norm_nonneg c]) hdn.le
  have h1 := hR _ (hmem s hs0)
  have h2 : ‖s • d‖ ≤ ‖c + s • d‖ + ‖c‖ := by
    calc ‖s • d‖ = ‖(c + s • d) - c‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg hs0, hsdef, div_mul_cancel₀ _ hdn.ne'] at h2
  linarith
lemma radP_mem_polyK (hbdd : Bornology.IsBounded (polyK S u h)) {d : Space3} (hd : d ≠ 0) :
    radP S hS u h c d ∈ polyK S u h := fun k hk => by
  have hg := gaugeP_pos hS hc hbdd hd
  have h1 := inner_le_gaugeP hS hc hk d
  rw [radP, inner_add_right, inner_smul_right]
  have : (gaugeP S hS u h c d)⁻¹ * inner ℝ (u k) d ≤ h k - inner ℝ (u k) c := by
    rw [inv_mul_le_iff₀ hg]; exact h1
  linarith
lemma radP_mem_facet (hbdd : Bornology.IsBounded (polyK S u h)) {d : Space3} (hd : d ≠ 0) :
    ∃ k ∈ S, radP S hS u h c d ∈ polyFacet S u h k := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hS
    (fun k => inner ℝ (u k) d / (h k - inner ℝ (u k) c))
  refine ⟨k, hk, radP_mem_polyK hS hc hbdd hd, ?_⟩
  have hg := gaugeP_pos hS hc hbdd hd
  have hδ := sub_pos.2 (hc k hk)
  have hgk : gaugeP S hS u h c d = inner ℝ (u k) d / (h k - inner ℝ (u k) c) := hkeq
  rw [radP, inner_add_right, inner_smul_right, hgk]
  have hne : inner ℝ (u k) d ≠ 0 := by
    intro h0; rw [hgk, h0, zero_div] at hg; exact lt_irrefl _ hg
  field_simp
  ring
lemma gaugeP_of_mem_facet {i : ι} (hi : i ∈ S) {x : Space3} (hx : x ∈ polyFacet S u h i) :
    gaugeP S hS u h c (x - c) = 1 := by
  apply le_antisymm
  · refine Finset.sup'_le hS _ fun k hk => ?_
    rw [div_le_one (sub_pos.2 (hc k hk)), inner_sub_right]
    linarith [hx.1 k hk]
  · have hδ := sub_pos.2 (hc i hi)
    unfold gaugeP
    refine le_trans ?_ (Finset.le_sup' _ hi)
    simp only [inner_sub_right, hx.2]
    rw [div_self hδ.ne']
lemma radP_of_mem_facet {i : ι} (hi : i ∈ S) {x : Space3} (hx : x ∈ polyFacet S u h i) :
    radP S hS u h c (x - c) = x := by
  rw [radP, gaugeP_of_mem_facet hS hc hi hx, inv_one, one_smul, add_sub_cancel]
end Gauge
lemma exists_generic_facet_point {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} {b : ι}
    (hub : ‖u b‖ = 1) {q₀ : Space3} (hq₀ : inner ℝ (u b) q₀ = h b)
    (hq₀' : ∀ k ∈ S, k ≠ b → inner ℝ (u k) q₀ < h k) {c : Space3} (hcb : inner ℝ (u b) c < h b)
    (N : Finset Space3) (hN : ∀ n ∈ N, n ≠ 0) :
    ∃ q : Space3, inner ℝ (u b) q = h b ∧ (∀ k ∈ S, k ≠ b → inner ℝ (u k) q < h k) ∧
      ∀ n ∈ N, inner ℝ n (q - c) ≠ 0 := by
  have hub2 : inner ℝ (u b) (u b) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hub]; norm_num
  set Pr : Space3 → Space3 := fun v => v - inner ℝ (u b) v • u b with hPr
  have hPr_perp : ∀ v, inner ℝ (u b) (Pr v) = 0 := fun v => by
    simp only [Pr, inner_sub_right, inner_smul_right, hub2, mul_one, sub_self]
  have hPr_symm : ∀ n v, inner ℝ n (Pr v) = inner ℝ (Pr n) v := fun n v => by
    simp only [Pr, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm (u b) n, real_inner_comm v (u b)]
    ring
  set E : Fin 3 → Space3 := fun k => EuclideanSpace.single k 1
  set α : Space3 → ℝ := fun n => inner ℝ n (Pr (E 0))
  set β : Space3 → ℝ := fun n => inner ℝ n (Pr (E 1))
  set γ : Space3 → ℝ := fun n => inner ℝ n (Pr (E 2))
  have hcoef : ∀ n, Pr n ≠ 0 → α n ≠ 0 ∨ β n ≠ 0 ∨ γ n ≠ 0 := by
    intro n hn
    by_contra hcon
    push_neg at hcon
    apply hn
    ext k
    have hk : inner ℝ (Pr n) (E k) = 0 := by
      fin_cases k
      · rw [← hPr_symm]; exact hcon.1
      · rw [← hPr_symm]; exact hcon.2.1
      · rw [← hPr_symm]; exact hcon.2.2
    simpa [E, EuclideanSpace.inner_single_right] using hk
  have hs : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ n ∈ N, (α n ≠ 0 ∨ β n ≠ 0) → α n + β n * s ≠ 0 := by
    rw [eventually_all_finset]
    intro n _
    by_cases hab : α n ≠ 0 ∨ β n ≠ 0
    · filter_upwards [eventually_affine_ne_zero _ _ hab] with s hs _ using hs
    · exact Eventually.of_forall fun s h => absurd h hab
  obtain ⟨s, hs⟩ := hs.exists
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ n ∈ N, Pr n ≠ 0 → (α n + β n * s) + γ n * t ≠ 0 := by
    rw [eventually_all_finset]
    intro n hn
    by_cases hP : Pr n ≠ 0
    · have hab : α n + β n * s ≠ 0 ∨ γ n ≠ 0 := by
        by_cases h1 : α n + β n * s ≠ 0
        · exact Or.inl h1
        · right
          rcases hcoef n hP with h2 | h2 | h2
          · exact absurd (hs n hn (Or.inl h2)) h1
          · exact absurd (hs n hn (Or.inr h2)) h1
          · exact h2
      filter_upwards [eventually_affine_ne_zero _ _ hab] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hP
  obtain ⟨t, ht⟩ := ht.exists
  set w : Space3 := Pr (E 0) + s • Pr (E 1) + t • Pr (E 2) with hw
  have hw_perp : inner ℝ (u b) w = 0 := by
    simp only [w, inner_add_right, inner_smul_right, hPr_perp, mul_zero, add_zero]
  have hw_n : ∀ n ∈ N, Pr n ≠ 0 → inner ℝ n w ≠ 0 := by
    intro n hn hP
    have := ht n hn hP
    simp only [w, inner_add_right, inner_smul_right]
    simp only [α, β, γ] at this
    rw [mul_comm s, mul_comm t]
    exact this
  have hε : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∀ n ∈ N, Pr n ≠ 0 → inner ℝ n (q₀ - c) + inner ℝ n w * ε ≠ 0) ∧
      (∀ k ∈ S, k ≠ b → inner ℝ (u k) q₀ + ε * inner ℝ (u k) w < h k) := by
    refine Eventually.and ?_ ?_
    · rw [eventually_all_finset]
      intro n hn
      by_cases hP : Pr n ≠ 0
      · filter_upwards [eventually_affine_ne_zero _ _ (Or.inr (hw_n n hn hP))] with ε hε _
          using hε
      · exact Eventually.of_forall fun ε h => absurd h hP
    · rw [eventually_all_finset]
      intro k hk
      apply nhdsWithin_le_nhds
      by_cases hkb : k = b
      · exact Eventually.of_forall fun ε h => absurd hkb h
      · have hc : Continuous fun ε : ℝ => inner ℝ (u k) q₀ + ε * inner ℝ (u k) w := by fun_prop
        have := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by
          simpa using hq₀' k hk hkb))
        filter_upwards [this] with ε hε _ using hε
  obtain ⟨ε, hε1, hε2⟩ := hε.exists
  refine ⟨q₀ + ε • w, ?_, ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right, hw_perp, mul_zero, add_zero, hq₀]
  · intro k hk hkb
    rw [inner_add_right, inner_smul_right]
    exact hε2 k hk hkb
  · intro n hn
    by_cases hP : Pr n ≠ 0
    · have := hε1 n hn hP
      rw [show q₀ + ε • w - c = (q₀ - c) + ε • w by abel, inner_add_right, inner_smul_right,
        mul_comm]
      exact this
    · push_neg at hP
      have hn' : n = inner ℝ (u b) n • u b := by
        have : n - inner ℝ (u b) n • u b = 0 := hP
        exact sub_eq_zero.1 this
      have hcoef0 : inner ℝ (u b) n ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hn'
        exact hN n hn hn'
      rw [hn', inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_add_right,
        inner_smul_right, hw_perp, mul_zero, add_zero, hq₀]
      exact mul_ne_zero hcoef0 (sub_pos.2 hcb).ne'
theorem polytopeHessian_connected_aux {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ polytopeHessian S u h i j < 0 := by
  intro U hUS hU hU'
  by_contra hcon
  push_neg at hcon
  obtain ⟨a, haU⟩ := hU
  have haS := hUS haU
  obtain ⟨b, hbS, hbU⟩ : ∃ b ∈ S, b ∉ U := by
    by_contra hc
    push_neg at hc
    exact hU' (Finset.Subset.antisymm hUS hc)
  have hab : a ≠ b := fun e => hbU (e ▸ haU)
  have hSne : S.Nonempty := ⟨a, haS⟩
  obtain ⟨c, hc⟩ := exists_interior_point hfac haS hbS hab
  have hfac' := hfac
  choose! pt hpt1 hpt2 using hfac'
  have hpt_facet : ∀ i ∈ S, pt i ∈ polyFacet S u h i := fun i hi =>
    ⟨fun k hk => by
      by_cases hki : k = i
      · subst hki; exact (hpt1 k hi).le
      · exact (hpt2 i hi k hk hki).le, hpt1 i hi⟩
  have hsub : ∀ i ∈ U, ∀ j ∈ S, j ∉ U →
      (polyFacet S u h i ∩ polyFacet S u h j).Subsingleton := by
    intro i hi j hj hjU
    have hiS := hUS hi
    have hij : i ≠ j := fun e => hjU (e ▸ hi)
    have heq : polytopeHessian S u h i j = 0 :=
      le_antisymm (polytopeHessian_offdiag_nonpos S u h hij) (hcon i hi j hj hjU)
    unfold polytopeHessian at heq
    rw [if_neg hij, neg_eq_zero, div_eq_zero_iff] at heq
    rcases heq with hd | hs
    · intro x hx y hy
      have hbdd' : Bornology.IsBounded (polyFacet S u h i ∩ polyFacet S u h j) :=
        hbdd.subset fun z hz => hz.1.1
      have := Metric.dist_le_diam_of_mem hbdd' hx hy
      rw [hd] at this
      exact dist_le_zero.1 this
    · intro x hx y _
      exfalso
      rw [Real.sqrt_eq_zero'] at hs
      set cc := inner ℝ (u i) (u j) with hcc
      have hnorm : ‖u j - cc • u i‖ ^ 2 = 1 - cc ^ 2 := by
        rw [@norm_sub_sq_real, norm_smul, inner_smul_right, hu j hj, hu i hiS, real_inner_comm,
          ← hcc, Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have hzero : u j - cc • u i = 0 := by
        have : ‖u j - cc • u i‖ ^ 2 ≤ 0 := by rw [hnorm]; linarith
        exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
          (le_antisymm this (sq_nonneg _)))
      have hujc : u j = cc • u i := sub_eq_zero.1 hzero
      have e1 : h j = cc * h i := by
        rw [← hx.2.2, hujc, inner_smul_left, RCLike.conj_to_real, hx.1.2]
      have e2 := hpt2 i hiS j hj (Ne.symm hij)
      rw [hujc, inner_smul_left, RCLike.conj_to_real, hpt1 i hiS] at e2
      linarith
  set P : Set Space3 := ⋃ i ∈ U, ⋃ j ∈ S \ U, (polyFacet S u h i ∩ polyFacet S u h j) with hPdef
  have hPfin : P.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet U) fun i hi => ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun j hj => ?_
    have hj' := Finset.mem_sdiff.1 hj
    exact (hsub i hi j hj'.1 hj'.2).finite
  set p := pt a with hp
  have hpF : p ∈ polyFacet S u h a := hpt_facet a haS
  have hpc : p - c ≠ 0 := by
    intro h0
    have : p = c := sub_eq_zero.1 h0
    have := hc a haS
    rw [← ‹p = c›, hp, hpt1 a haS] at this
    exact lt_irrefl _ this
  set nrm : Space3 → Space3 := fun x => Classical.choose (exists_orth_pair (p - c) (x - c))
  have hnrm : ∀ x, nrm x ≠ 0 ∧ inner ℝ (nrm x) (p - c) = 0 ∧ inner ℝ (nrm x) (x - c) = 0 :=
    fun x => Classical.choose_spec (exists_orth_pair (p - c) (x - c))
  set N : Finset Space3 := insert (nrm p) (hPfin.toFinset.image nrm)
  have hN : ∀ n ∈ N, n ≠ 0 := by
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (hnrm p).1
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hn
      exact (hnrm x).1
  obtain ⟨q, hqb, hqk, hqN⟩ := exists_generic_facet_point (S := S) (hu b hbS) (hpt1 b hbS)
    (hpt2 b hbS) (hc b hbS) N hN
  have hqF : q ∈ polyFacet S u h b :=
    ⟨fun k hk => by
      by_cases hkb : k = b
      · subst hkb; exact hqb.le
      · exact (hqk k hk hkb).le, hqb⟩
  have hq_star : inner ℝ (nrm p) (q - c) ≠ 0 := hqN _ (Finset.mem_insert_self _ _)
  have hq_P : ∀ x ∈ P, inner ℝ (nrm x) (q - c) ≠ 0 := fun x hx =>
    hqN _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, hPfin.mem_toFinset.2 hx, rfl⟩))
  set d : ℝ → Space3 := fun t => (1 - t) • (p - c) + t • (q - c) with hd
  have hd0 : d 0 = p - c := by simp [d]
  have hd1 : d 1 = q - c := by simp [d]
  have hdne : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≠ 0 := by
    intro t ht h0
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; rw [hd0] at h0; exact hpc h0
    · have : inner ℝ (nrm p) (d t) = t * inner ℝ (nrm p) (q - c) := by
        simp only [d, inner_add_right, inner_smul_right, (hnrm p).2.1, mul_zero, zero_add]
      rw [h0, inner_zero_right] at this
      exact mul_ne_zero h.ne' hq_star this.symm
  set γ : ℝ → Space3 := fun t => radP S hSne u h c (d t) with hγ
  have hγ0 : γ 0 = p := by
    simp only [γ, hd0]; exact radP_of_mem_facet hSne hc haS hpF
  have hγ1 : γ 1 = q := by
    simp only [γ, hd1]; exact radP_of_mem_facet hSne hc hbS hqF
  have hγcont : ContinuousOn γ (Set.Icc 0 1) := by
    have hdc : Continuous d := by fun_prop
    have hgc : ContinuousOn (fun t => gaugeP S hSne u h c (d t)) (Set.Icc 0 1) :=
      ((gaugeP_continuous hSne).comp hdc).continuousOn
    have hginv : ContinuousOn (fun t => (gaugeP S hSne u h c (d t))⁻¹) (Set.Icc 0 1) :=
      hgc.inv₀ fun t ht => (gaugeP_pos hSne hc hbdd (hdne t ht)).ne'
    exact continuousOn_const.add (hginv.smul hdc.continuousOn)
  have havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ P := by
    intro t ht hP
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      rw [hγ0] at hP
      simp only [P, Set.mem_iUnion, Finset.mem_sdiff] at hP
      obtain ⟨i, hi, j, ⟨hjS, hjU⟩, hpi, hpj⟩ := hP
      have hij : i ≠ j := fun e => hjU (e ▸ hi)
      by_cases hia : i = a
      · subst hia
        have := hpt2 i haS j hjS (Ne.symm hij)
        rw [hpj.2] at this
        exact lt_irrefl _ this
      · have := hpt2 a haS i (hUS hi) hia
        rw [hpi.2] at this
        exact lt_irrefl _ this
    · set y := γ t
      have hg := gaugeP_pos hSne hc hbdd (hdne t ht)
      have hy : d t = gaugeP S hSne u h c (d t) • (y - c) := by
        simp only [y, γ, radP, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
      have : inner ℝ (nrm y) (d t) = t * inner ℝ (nrm y) (q - c) := by
        simp only [d, inner_add_right, inner_smul_right, (hnrm y).2.1, mul_zero, zero_add]
      rw [hy, inner_smul_right, (hnrm y).2.2, mul_zero] at this
      exact mul_ne_zero hpos.ne' (hq_P y hP) this.symm
  set A : Set Space3 := ⋃ i ∈ U, polyFacet S u h i
  set B : Set Space3 := ⋃ j ∈ S \ U, polyFacet S u h j
  have hA : IsClosed A := isClosed_biUnion_finset fun i _ => polyFacet_isClosed S u h i
  have hB : IsClosed B := isClosed_biUnion_finset fun j _ => polyFacet_isClosed S u h j
  have hT1 := hγcont.preimage_isClosed_of_isClosed isClosed_Icc hA
  have hT2 := hγcont.preimage_isClosed_of_isClosed isClosed_Icc hB
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ (Set.Icc 0 1 ∩ γ ⁻¹' A) ∪ (Set.Icc 0 1 ∩ γ ⁻¹' B) := by
    intro t ht
    obtain ⟨k, hk, hkF⟩ := radP_mem_facet hSne hc hbdd (hdne t ht)
    by_cases hkU : k ∈ U
    · exact Or.inl ⟨ht, Set.mem_biUnion hkU hkF⟩
    · exact Or.inr ⟨ht, Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hk, hkU⟩) hkF⟩
  have h0 : (Set.Icc (0 : ℝ) 1 ∩ (Set.Icc 0 1 ∩ γ ⁻¹' A)).Nonempty :=
    ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by
      simp only [Set.mem_preimage, hγ0]; exact Set.mem_biUnion haU hpF⟩
  have h1 : (Set.Icc (0 : ℝ) 1 ∩ (Set.Icc 0 1 ∩ γ ⁻¹' B)).Nonempty :=
    ⟨1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by
      simp only [Set.mem_preimage, hγ1]
      exact Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hbS, hbU⟩) hqF⟩
  obtain ⟨t, ht, ⟨-, htA⟩, ⟨-, htB⟩⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hT1 hT2 hcover h0 h1
  apply havoid t ht
  simp only [Set.mem_preimage, A, B, Set.mem_iUnion] at htA htB
  obtain ⟨i, hi, hti⟩ := htA
  obtain ⟨j, hj, htj⟩ := htB
  exact Set.mem_biUnion hi (Set.mem_biUnion hj ⟨hti, htj⟩)
end
end PolytopeConnected
section MixedVolume
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι : Type*}
def vol3 (x y z : Space3) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)
lemma vol3_cyc (x y z : Space3) : vol3 y z x = vol3 x y z := by
  unfold vol3; ring
def linkSupport (u : ι → Space3) (nbr : ι → ℕ → ι) (i : ι) (f : ι → ℝ) (m : ℕ) : ℝ :=
  (f (nbr i m) - inner ℝ (u i) (u (nbr i m)) * f i) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2)
def cornerTerm (cij cik cjk ai bi bj bk ci cj ck : ℝ) : ℝ :=
  ai * ((bj - cij * bi) * (ck - cik * ci) + (cj - cij * ci) * (bk - cik * bi) -
    (cjk - cij * cik) * ((bj - cij * bi) * (cj - cij * ci) / (1 - cij ^ 2) +
      (bk - cik * bi) * (ck - cik * ci) / (1 - cik ^ 2)))
lemma cornerTerm_cyc_symm (c12 c13 c23 a1 a2 a3 b1 b2 b3 x1 x2 x3 : ℝ)
    (h12 : 1 - c12 ^ 2 ≠ 0) (h13 : 1 - c13 ^ 2 ≠ 0) (h23 : 1 - c23 ^ 2 ≠ 0) :
    cornerTerm c12 c13 c23 a1 b1 b2 b3 x1 x2 x3 + cornerTerm c23 c12 c13 a2 b2 b3 b1 x2 x3 x1 +
        cornerTerm c13 c23 c12 a3 b3 b1 b2 x3 x1 x2 =
      cornerTerm c12 c13 c23 b1 a1 a2 a3 x1 x2 x3 + cornerTerm c23 c12 c13 b2 a2 a3 a1 x2 x3 x1 +
        cornerTerm c13 c23 c12 b3 a3 a1 a2 x3 x1 x2 := by
  unfold cornerTerm
  field_simp
  ring
lemma edgeBilin_link {θ cij cik cjk sij sik V bi bj bk ci cj ck : ℝ}
    (hsij : sij ^ 2 = 1 - cij ^ 2) (hsik : sik ^ 2 = 1 - cik ^ 2)
    (hsij0 : sij ≠ 0) (hsik0 : sik ≠ 0) (hsin0 : sin θ ≠ 0)
    (hsin : sin θ * (sij * sik) = V) (hcos : cos θ * (sij * sik) = cjk - cij * cik) :
    edgeBilin θ ((bj - cij * bi) / sij) ((bk - cik * bi) / sik) ((cj - cij * ci) / sij)
        ((ck - cik * ci) / sik) =
      cornerTerm cij cik cjk 1 bi bj bk ci cj ck / V := by
  have hV : V ≠ 0 := by rw [← hsin]; exact mul_ne_zero hsin0 (mul_ne_zero hsij0 hsik0)
  have h1 : 1 - cij ^ 2 ≠ 0 := by rw [← hsij]; exact pow_ne_zero 2 hsij0
  have h2 : 1 - cik ^ 2 ≠ 0 := by rw [← hsik]; exact pow_ne_zero 2 hsik0
  have hcos' : cos θ = (cjk - cij * cik) / (sij * sik) := by
    rw [eq_div_iff (mul_ne_zero hsij0 hsik0)]; exact hcos
  have hsin' : sin θ = V / (sij * sik) := by
    rw [eq_div_iff (mul_ne_zero hsij0 hsik0)]; exact hsin
  unfold edgeBilin cornerTerm
  rw [hcos', hsin']
  rw [← hsij, ← hsik]
  field_simp
structure LinkData (S : Finset ι) (u : ι → Space3) (k : ι → ℕ) (nbr : ι → ℕ → ι)
    (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)) : Prop where
  nondeg : ∀ i ∈ S, ∀ m < k i, inner ℝ (u i) (u (nbr i m)) ^ 2 < 1
  sin_ne : ∀ i ∈ S, ∀ m < k i, sin (θ i m) ≠ 0
  sin_eq : ∀ i ∈ S, ∀ m < k i,
    sin (θ i m) * (√(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) *
      √(1 - inner ℝ (u i) (u (nbr i ((m + 1) % k i))) ^ 2)) =
      vol3 (u i) (u (nbr i m)) (u (nbr i ((m + 1) % k i)))
  cos_eq : ∀ i ∈ S, ∀ m < k i,
    cos (θ i m) * (√(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) *
      √(1 - inner ℝ (u i) (u (nbr i ((m + 1) % k i))) ^ 2)) =
      inner ℝ (u (nbr i m)) (u (nbr i ((m + 1) % k i))) -
        inner ℝ (u i) (u (nbr i m)) * inner ℝ (u i) (u (nbr i ((m + 1) % k i)))
  tri_nondeg : ∀ t ∈ T, inner ℝ (u t.1) (u t.2.1) ^ 2 < 1 ∧ inner ℝ (u t.1) (u t.2.2) ^ 2 < 1 ∧
    inner ℝ (u t.2.1) (u t.2.2) ^ 2 < 1
  flags : ∀ F : ι → ι → ι → ℝ,
    ∑ i ∈ S, ∑ m ∈ range (k i), F i (nbr i m) (nbr i ((m + 1) % k i)) =
      ∑ t ∈ T, (F t.1 t.2.1 t.2.2 + F t.2.1 t.2.2 t.1 + F t.2.2 t.1 t.2.1)
def flagForm (u : ι → Space3) (a b c : ι → ℝ) (i j j' : ι) : ℝ :=
  cornerTerm (inner ℝ (u i) (u j)) (inner ℝ (u i) (u j')) (inner ℝ (u j) (u j'))
    (a i) (b i) (b j) (b j') (c i) (c j) (c j') / vol3 (u i) (u j) (u j')
lemma linkMixed_eq_flags {S : Finset ι} {u : ι → Space3} {k : ι → ℕ} {nbr : ι → ℕ → ι}
    {θ : ι → ℕ → ℝ} {T : Finset (ι × ι × ι)}
    (hL : LinkData S u k nbr θ T) (a b c : ι → ℝ) :
    ∑ i ∈ S, a i * polyBilin (k i) (θ i) (linkSupport u nbr i b) (linkSupport u nbr i c) =
      ∑ i ∈ S, ∑ m ∈ range (k i), flagForm u a b c i (nbr i m) (nbr i ((m + 1) % k i)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold polyBilin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  have hk : 0 < k i := by omega
  have hm1 : (m + 1) % k i < k i := Nat.mod_lt _ hk
  have hnd := hL.nondeg i hi m hm'
  have hnd' := hL.nondeg i hi _ hm1
  have hs : ∀ x : ℝ, x ^ 2 < 1 → √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 ∧ √(1 - x ^ 2) ≠ 0 := fun x hx =>
    ⟨Real.sq_sqrt (by linarith), (Real.sqrt_pos.2 (by linarith)).ne'⟩
  obtain ⟨hs1, hs1'⟩ := hs _ hnd
  obtain ⟨hs2, hs2'⟩ := hs _ hnd'
  unfold linkSupport flagForm
  rw [edgeBilin_link hs1 hs2 hs1' hs2' (hL.sin_ne i hi m hm') (hL.sin_eq i hi m hm')
    (hL.cos_eq i hi m hm')]
  unfold cornerTerm
  ring
theorem linkMixed_symm {S : Finset ι} {u : ι → Space3} {k : ι → ℕ} {nbr : ι → ℕ → ι}
    {θ : ι → ℕ → ℝ} {T : Finset (ι × ι × ι)}
    (hL : LinkData S u k nbr θ T) (a b c : ι → ℝ) :
    ∑ i ∈ S, a i * polyBilin (k i) (θ i) (linkSupport u nbr i b) (linkSupport u nbr i c) =
      ∑ i ∈ S, b i * polyBilin (k i) (θ i) (linkSupport u nbr i a) (linkSupport u nbr i c) := by
  rw [linkMixed_eq_flags hL, linkMixed_eq_flags hL, hL.flags, hL.flags]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨p, q, r⟩ := t
  obtain ⟨h1, h2, h3⟩ := hL.tri_nondeg _ ht
  simp only at h1 h2 h3 ⊢
  unfold flagForm
  have e1 : vol3 (u q) (u r) (u p) = vol3 (u p) (u q) (u r) := vol3_cyc _ _ _
  have e2 : vol3 (u r) (u p) (u q) = vol3 (u p) (u q) (u r) := by unfold vol3; ring
  rw [e1, e2]
  rw [real_inner_comm (u p) (u q), real_inner_comm (u p) (u r), real_inner_comm (u q) (u r)]
  rw [← add_div, ← add_div, ← add_div, ← add_div]
  congr 1
  exact cornerTerm_cyc_symm _ _ _ _ _ _ _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
theorem facetForms_sym_of_row {S : Finset ι} {u : ι → Space3} {k : ι → ℕ} {nbr : ι → ℕ → ι}
    {θ : ι → ℕ → ℝ} {T : Finset (ι × ι × ι)}
    (hL : LinkData S u k nbr θ T) (M : ι → ι → ℝ) (h : ι → ℝ)
    (hrow : ∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, M i j * f j =
      polyBilin (k i) (θ i) (linkSupport u nbr i h) (linkSupport u nbr i f))
    (f : ι → ℝ) :
    -quadForm S M f = ∑ i ∈ S, h i * polyForm (k i) (θ i) (linkSupport u nbr i f) := by
  have e1 : -quadForm S M f = ∑ i ∈ S, f i * (-∑ j ∈ S, M i j * f j) := by
    unfold quadForm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1]
  rw [Finset.sum_congr rfl fun i hi => by rw [hrow f i hi], linkMixed_symm hL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyBilin_self]
end
end MixedVolume
section FacetLinks
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι : Type*}
def edgeLen (k : ℕ) (θ p : ℕ → ℝ) (m : ℕ) : ℝ :=
  (p ((m + k - 1) % k) - p m * cos (θ ((m + k - 1) % k))) / sin (θ ((m + k - 1) % k)) +
    (p ((m + 1) % k) - p m * cos (θ m)) / sin (θ m)
theorem polyBilin_eq_sum_edgeLen (k : ℕ) (θ p g : ℕ → ℝ) :
    polyBilin k θ p g = ∑ m ∈ range k, edgeLen k θ p m * g m := by
  set A : ℕ → ℝ := fun m => p ((m + 1) % k) / sin (θ m) - cos (θ m) / sin (θ m) * p m
  set B : ℕ → ℝ := fun m => p m / sin (θ m) - cos (θ m) / sin (θ m) * p ((m + 1) % k)
  have e1 : polyBilin k θ p g =
      ∑ m ∈ range k, A m * g m + ∑ m ∈ range k, B m * g ((m + 1) % k) := by
    unfold polyBilin edgeBilin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [A, B]
    ring
  have e2 : ∑ m ∈ range k, B m * g ((m + 1) % k) =
      ∑ m ∈ range k, B ((m + k - 1) % k) * g m := by
    rw [← sum_range_succ_mod k (fun m => B ((m + k - 1) % k) * g m)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    congr 2
    rcases Nat.lt_or_ge (m + 1) k with h | h
    · rw [Nat.mod_eq_of_lt h, show m + 1 + k - 1 = m + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm']
    · have : m + 1 = k := by omega
      rw [this, Nat.mod_self, show 0 + k - 1 = m by omega, Nat.mod_eq_of_lt hm']
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  have hk : 0 < k := by omega
  have hidx : ((m + k - 1) % k + 1) % k = m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (show k - 1 < k by omega),
        Nat.sub_add_cancel hk,
        Nat.mod_self]
    · rw [show m + k - 1 = (m - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : m - 1 < k), Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hm']
  simp only [A, B, edgeLen, hidx]
  ring
theorem polytopeHessian_row (S : Finset ι) (u : ι → Space3) (h : ι → ℝ) {i : ι} (hi : i ∈ S)
    (f : ι → ℝ) :
    -∑ j ∈ S, polytopeHessian S u h i j * f j =
      ∑ j ∈ S.erase i, Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) *
        ((f j - inner ℝ (u i) (u j) * f i) / √(1 - inner ℝ (u i) (u j) ^ 2)) := by
  rw [← Finset.add_sum_erase S _ hi]
  unfold polytopeHessian
  rw [if_pos rfl, Finset.sum_mul, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  ring
theorem facetRow_of_edges {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} {k : ι → ℕ}
    {nbr : ι → ℕ → ι} {θ : ι → ℕ → ℝ} (h' : ι → ℝ) {i : ι} (hi : i ∈ S)
    (hmem : ∀ m < k i, nbr i m ∈ S.erase i)
    (hinj : ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m')
    (hlen : ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
      Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m)))
    (hzero : ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
      Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0)
    (f : ι → ℝ) :
    -∑ j ∈ S, polytopeHessian S u h i j * f j =
      polyBilin (k i) (θ i) (linkSupport u nbr i h') (linkSupport u nbr i f) := by
  rw [polytopeHessian_row S u h hi, polyBilin_eq_sum_edgeLen]
  set I := (range (k i)).image (nbr i)
  have hI : I ⊆ S.erase i := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
    exact hmem m (Finset.mem_range.1 hm)
  rw [← Finset.sum_subset hI ?_]
  · rw [Finset.sum_image fun m hm m' hm' e =>
      hinj m (Finset.mem_range.1 hm) m' (Finset.mem_range.1 hm') e]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hlen m (Finset.mem_range.1 hm)]
    rfl
  · intro j hj hjI
    rw [hzero j hj fun m hm e => hjI (Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, e⟩),
      zero_mul]
end
end FacetLinks
section SimplicialFan
open scoped BigOperators
noncomputable section
open Classical
variable {ι : Type*}
def finCone (v : ι → Space3) (τ : Finset ι) : Set Space3 :=
  {z | ∃ c : ι → ℝ, (∀ i ∈ τ, 0 ≤ c i) ∧ z = ∑ i ∈ τ, c i • v i}
structure IsSimplicialFan (S : Finset ι) (v : ι → Space3) (T : Finset (Finset ι)) : Prop where
  subset : ∀ τ ∈ T, τ ⊆ S
  card : ∀ τ ∈ T, τ.card = 3
  indep : ∀ τ ∈ T, LinearIndependent ℝ (fun i : τ => v i)
  complete : ∀ z : Space3, ∃ τ ∈ T, z ∈ finCone v τ
  inter : ∀ τ ∈ T, ∀ τ' ∈ T, finCone v τ ∩ finCone v τ' = finCone v (τ ∩ τ')
def FanEdge (T : Finset (Finset ι)) (i j : ι) : Prop :=
  i ≠ j ∧ ∃ τ ∈ T, i ∈ τ ∧ j ∈ τ
lemma finCone_smul (v : ι → Space3) (r : ι → ℝ) (τ : Finset ι) (hr : ∀ i ∈ τ, 0 < r i) :
    finCone (fun i => r i • v i) τ = finCone v τ := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c i * r i, fun i hi => mul_nonneg (hc i hi) (hr i hi).le, ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c i / r i, fun i hi => div_nonneg (hc i hi) (hr i hi).le, ?_⟩
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [smul_smul]
    rw [div_mul_cancel₀ _ (hr i hi).ne']
lemma IsSimplicialFan.smul {S : Finset ι} {v : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S v T) (r : ι → ℝ) (hr : ∀ i ∈ S, 0 < r i) :
    IsSimplicialFan S (fun i => r i • v i) T where
  subset := hfan.subset
  card := hfan.card
  indep := by
    intro τ hτ
    have hli := hfan.indep τ hτ
    have := hli.units_smul (fun i : τ => Units.mk0 (r i) (hr i (hfan.subset τ hτ i.2)).ne')
    convert this using 1
    funext i
    rfl
  complete := by
    intro z
    obtain ⟨τ, hτ, hz⟩ := hfan.complete z
    refine ⟨τ, hτ, ?_⟩
    rwa [finCone_smul v r τ fun i hi => hr i (hfan.subset τ hτ hi)]
  inter := by
    intro τ hτ τ' hτ'
    rw [finCone_smul v r τ fun i hi => hr i (hfan.subset τ hτ hi),
      finCone_smul v r τ' fun i hi => hr i (hfan.subset τ' hτ' hi),
      finCone_smul v r (τ ∩ τ') fun i hi =>
        hr i (hfan.subset τ hτ (Finset.mem_inter.1 hi).1)]
    exact hfan.inter τ hτ τ' hτ'
end
end SimplicialFan
section FanGeometry
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι : Type*}
lemma eq_zero_of_inner_three {a b c d : Space3} (hind : LinearIndependent ℝ ![a, b, c])
    (ha : inner ℝ a d = 0) (hb : inner ℝ b d = 0) (hc : inner ℝ c d = 0) : d = 0 := by
  have hspan := hind.span_eq_top_of_card_eq_finrank (by simp)
  have hd : d ∈ (Submodule.span ℝ (Set.range ![a, b, c]))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;> simp [real_inner_comm, ha, hb, hc]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro r x _ hx; rw [inner_smul_right, hx, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot] at hd
  simpa using hd
lemma indep_pair_normal {a b n : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b ^ 2 < 1) (hn : n ≠ 0) (hna : inner ℝ a n = 0) (hnb : inner ℝ b n = 0) :
    LinearIndependent ℝ ![a, b, n] := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw
  have haa : inner ℝ a a = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.2 hn
  have e1 := congrArg (fun v => inner ℝ a v) hw
  have e2 := congrArg (fun v => inner ℝ b v) hw
  have e3 := congrArg (fun v => inner ℝ n v) hw
  simp only [inner_add_right, inner_smul_right, inner_zero_right] at e1 e2 e3
  rw [real_inner_comm a b] at e2
  rw [real_inner_comm a n, real_inner_comm b n] at e3
  rw [haa, hna] at e1
  rw [hbb, hnb] at e2
  rw [hna, hnb] at e3
  have h2 : w 2 = 0 := by
    have : w 2 * inner ℝ n n = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [h2] at e1 e2
  set c := inner ℝ a b
  have h0 : w 0 * (1 - c ^ 2) = 0 := by linear_combination e1 - c * e2
  have h0' : w 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exfalso; linarith
  have h1 : w 1 = 0 := by rw [h0'] at e2; linarith
  intro i; fin_cases i <;> simp [h0', h1, h2]
lemma eq_smul_normal {a b n d : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b ^ 2 < 1) (hn : n ≠ 0) (hna : inner ℝ a n = 0) (hnb : inner ℝ b n = 0)
    (hda : inner ℝ a d = 0) (hdb : inner ℝ b d = 0) :
    d = (inner ℝ d n / ‖n‖ ^ 2) • n := by
  have hind := indep_pair_normal ha hb hab hn hna hnb
  have hn2 : ‖n‖ ^ 2 ≠ 0 := by positivity
  have := eq_zero_of_inner_three hind (d := d - (inner ℝ d n / ‖n‖ ^ 2) • n)
    (by rw [inner_sub_right, inner_smul_right, hda, hna]; ring)
    (by rw [inner_sub_right, inner_smul_right, hdb, hnb]; ring)
    (by rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
        field_simp; ring)
  exact sub_eq_zero.1 this
lemma eq_comb_of_inner_normal {a b n v : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b ^ 2 < 1) (hn : n ≠ 0) (hna : inner ℝ a n = 0) (hnb : inner ℝ b n = 0)
    (hv : inner ℝ v n = 0) : ∃ α β : ℝ, v = α • a + β • b := by
  have hind := indep_pair_normal ha hb hab hn hna hnb
  set c := inner ℝ a b with hc
  have hd : (1 - c ^ 2) ≠ 0 := by nlinarith
  have haa : inner ℝ a a = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hna' : inner ℝ n a = 0 := by rw [real_inner_comm]; exact hna
  have hnb' : inner ℝ n b = 0 := by rw [real_inner_comm]; exact hnb
  have hnv : inner ℝ n v = 0 := by rw [real_inner_comm]; exact hv
  refine ⟨(inner ℝ a v - c * inner ℝ b v) / (1 - c ^ 2),
    (inner ℝ b v - c * inner ℝ a v) / (1 - c ^ 2), ?_⟩
  have := eq_zero_of_inner_three hind (d := v - ((inner ℝ a v - c * inner ℝ b v) / (1 - c ^ 2)) • a
      - ((inner ℝ b v - c * inner ℝ a v) / (1 - c ^ 2)) • b)
    (by simp only [inner_sub_right, inner_smul_right, haa, ← hc]; field_simp; ring)
    (by simp only [inner_sub_right, inner_smul_right, hbb, real_inner_comm a b, ← hc]
        field_simp; ring)
    (by simp only [inner_sub_right, inner_smul_right, hna', hnb', hnv]; ring)
  rw [sub_sub, sub_eq_zero] at this
  exact this
lemma add_le_one_of_unit {α β c : ℝ} (hc : c < 1) (hunit : α ^ 2 + β ^ 2 + 2 * α * β * c = 1)
    (hpos : ¬ (0 < α ∧ 0 < β)) : α + β ≤ 1 := by
  by_contra h
  push_neg at h
  rcases le_or_gt α 0 with h1 | h1
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 (show (0:ℝ) ≤ β by linarith)]
  · have : β ≤ 0 := by
      by_contra h2; exact hpos ⟨h1, by linarith⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1.le this]
lemma eq_of_add_eq_one_of_unit {α β c : ℝ} (hc : c < 1)
    (hunit : α ^ 2 + β ^ 2 + 2 * α * β * c = 1) (hsum : α + β = 1) :
    (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) := by
  have hab : α * β * (1 - c) = 0 := by nlinarith
  have hab' : α * β = 0 := by
    rcases mul_eq_zero.1 hab with h | h
    · exact h
    · exfalso; linarith
  rcases mul_eq_zero.1 hab' with h | h
  · right; constructor <;> linarith
  · left; constructor <;> linarith
lemma finCone_eq_coneOf (v : ι → Space3) (τ : Finset ι) : finCone v τ = Locking.coneOf v τ := by
  ext z; constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun k => if k ∈ τ then c k else 0, fun k => ?_, ?_⟩
    · by_cases hk : k ∈ τ
      · simp only [hk, if_true]; exact hc k hk
      · simp [hk]
    · exact Finset.sum_congr rfl fun k hk => by simp [hk]
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, fun k _ => hc k, rfl⟩
lemma isClosed_finCone (v : ι → Space3) (τ : Finset ι) : IsClosed (finCone v τ) := by
  rw [finCone_eq_coneOf]; exact Locking.isClosed_coneOf v τ
lemma sum_extend_smul (v : ι → Space3) {B τ : Finset ι} (hB : B ⊆ τ) (c : ι → ℝ) :
    ∑ m ∈ τ, (if m ∈ B then c m else 0) • v m = ∑ m ∈ B, c m • v m := by
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hB]
lemma sum_indicator_smul (v : ι → Space3) {τ : Finset ι} {k : ι} (hk : k ∈ τ) :
    ∑ m ∈ τ, (if m = k then (1 : ℝ) else 0) • v m = v k := by
  simp only [ite_smul, zero_smul, one_smul]
  rw [Finset.sum_ite_eq' τ k, if_pos hk]
variable {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
lemma IsSimplicialFan.coeff_eq_zero (hfan : IsSimplicialFan S u T) {τ : Finset ι} (hτ : τ ∈ T)
    (c : ι → ℝ) (hc : ∑ k ∈ τ, c k • u k = 0) : ∀ k ∈ τ, c k = 0 := by
  have hli := hfan.indep τ hτ
  rw [Fintype.linearIndependent_iff] at hli
  intro k hk
  have := hli (fun i : τ => c i) (by rw [← hc]; exact Finset.sum_coe_sort τ (fun i => c i • u i))
  exact this ⟨k, hk⟩
lemma IsSimplicialFan.ray_not_mem_finCone (hfan : IsSimplicialFan S u T) {k : ι}
    (hk : ∃ σ ∈ T, k ∈ σ) {τ B : Finset ι} (hτ : τ ∈ T) (hB : B ⊆ τ) (hkB : k ∉ B) :
    u k ∉ finCone u B := by
  rintro ⟨c, hc, hck⟩
  obtain ⟨σ, hσ, hkσ⟩ := hk
  by_cases hkτ : k ∈ τ
  · have := hfan.coeff_eq_zero hτ
      (fun m => (if m ∈ B then c m else 0) - if m = k then 1 else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sum_extend_smul u hB, sum_indicator_smul u hkτ, ← hck, sub_self]) k hkτ
    simp [hkB] at this
  · have h1 : u k ∈ finCone u τ :=
      ⟨fun m => if m ∈ B then c m else 0, fun m _ => by
        by_cases hm : m ∈ B
        · simp only [hm, if_true]; exact hc m hm
        · simp [hm], by rw [sum_extend_smul u hB]; exact hck⟩
    have h2 : u k ∈ finCone u σ :=
      ⟨fun m => if m = k then 1 else 0, fun m _ => by dsimp only; split_ifs <;> norm_num,
        (sum_indicator_smul u hkσ).symm⟩
    have h3 : u k ∈ finCone u (τ ∩ σ) := by
      rw [← hfan.inter τ hτ σ hσ]; exact ⟨h1, h2⟩
    obtain ⟨d, _, hdk⟩ := h3
    have hsub : τ ∩ σ ⊆ σ := Finset.inter_subset_right
    have := hfan.coeff_eq_zero hσ
      (fun m => (if m ∈ τ ∩ σ then d m else 0) - if m = k then 1 else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sum_extend_smul u hsub, sum_indicator_smul u hkσ, ← hdk, sub_self]) k hkσ
    simp [hkτ] at this
lemma IsSimplicialFan.exists_cone_other_side (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) {i j : ι} (hi : i ∈ τ) (hj : j ∈ τ) (hij : i ≠ j) {n : Space3} (hn : n ≠ 0)
    (hni : inner ℝ (u i) n = 0) (hnj : inner ℝ (u j) n = 0) :
    ∃ τ' ∈ T, i ∈ τ' ∧ j ∈ τ' ∧ ∃ b ∈ τ', inner ℝ (u b) n < 0 := by
  set z := u i + u j
  set y : ℕ → Space3 := fun m => z - (1 / ((m : ℝ) + 1)) • n
  choose τf hτf hyf using fun m : ℕ => hfan.complete (y m)
  obtain ⟨⟨τ', hτ'⟩, hinf⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (⟨τf m, hτf m⟩ : T))
  have hfib : ∀ m ∈ (fun m : ℕ => (⟨τf m, hτf m⟩ : T)) ⁻¹' {⟨τ', hτ'⟩}, τf m = τ' := by
    intro m hm
    simpa using hm
  have hlim : Tendsto y atTop (𝓝 z) := by
    have : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := z)).sub (this.smul_const n)
    simpa [y] using this
  have hfreq : ∃ᶠ m in atTop, y m ∈ finCone u τ' := by
    rw [Nat.frequently_atTop_iff_infinite]
    refine (Set.infinite_coe_iff.1 hinf).mono fun m hm => ?_
    have := hyf m
    rwa [hfib m hm] at this
  have hz : z ∈ finCone u τ' := (isClosed_finCone u τ').mem_of_frequently_of_tendsto hfreq hlim
  have hzτ : z ∈ finCone u τ :=
    ⟨fun m => (if m = i then 1 else 0) + if m = j then 1 else 0,
      fun m _ => by dsimp only; split_ifs <;> norm_num, by
        simp only [add_smul, Finset.sum_add_distrib]
        rw [sum_indicator_smul u hi, sum_indicator_smul u hj]⟩
  have hzI : z ∈ finCone u (τ ∩ τ') := by rw [← hfan.inter τ hτ τ' hτ']; exact ⟨hzτ, hz⟩
  obtain ⟨d, _, hdz⟩ := hzI
  have hsub : τ ∩ τ' ⊆ τ := Finset.inter_subset_left
  have hrel : ∀ k ∈ τ, (if k ∈ τ ∩ τ' then d k else 0) -
      ((if k = i then (1:ℝ) else 0) + if k = j then 1 else 0) = 0 := by
    refine hfan.coeff_eq_zero hτ _ ?_
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_extend_smul u hsub, sum_indicator_smul u hi, sum_indicator_smul u hj, ← hdz, sub_self]
  have hiτ' : i ∈ τ' := by
    by_contra h
    have := hrel i hi
    simp [h, hij] at this
  have hjτ' : j ∈ τ' := by
    by_contra h
    have := hrel j hj
    simp [h, hij.symm] at this
  refine ⟨τ', hτ', hiτ', hjτ', ?_⟩
  obtain ⟨m, hm⟩ := (Set.infinite_coe_iff.1 hinf).nonempty
  have hym := hyf m
  rw [hfib m hm] at hym
  obtain ⟨β, hβ, hβy⟩ := hym
  by_contra hcon
  push_neg at hcon
  have h1 : inner ℝ (y m) n = -(1 / ((m : ℝ) + 1)) * ‖n‖ ^ 2 := by
    simp only [y, z, inner_sub_left, inner_add_left, inner_smul_left, hni, hnj,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    ring
  have h2 : 0 ≤ inner ℝ (y m) n := by
    rw [hβy, sum_inner]
    exact Finset.sum_nonneg fun v hv => by
      rw [inner_smul_left, RCLike.conj_to_real]; exact mul_nonneg (hβ v hv) (hcon v hv)
  have h3 : 0 < ‖n‖ := norm_pos_iff.2 hn
  have h4 : (0 : ℝ) < 1 / ((m : ℝ) + 1) * ‖n‖ ^ 2 := by positivity
  linarith
end
end FanGeometry
end E99.SecondOrder
end
