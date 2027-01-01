import Mathlib

open Set Filter
open scoped Topology

namespace PhaseTrace

variable {X : Type} [MetricSpace X] {K : Set X}

private def HasSegments (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g (dist x y) = y ∧
    ∀ s t : ℝ, dist (g s) (g t) ≤ |s - t|

private structure Stage (K : Set X) where
  T : ℝ
  z : ℝ → X
  speed : ∀ s t, s ≤ t → dist (z s) (z t) ≤ t - s
  tip : z T ∈ K

private def Follows (ε : ℝ) (p q : Stage K) : Prop :=
  p.T + 1 ≤ q.T ∧ (∀ s ≤ p.T, q.z s = p.z s) ∧
    ∀ s, p.T < s → s ≤ q.T → ∃ x ∈ K, dist (q.z s) x < ε

private theorem followsTrans {ε : ℝ} {p q r : Stage K}
    (h : Follows ε p q) (h' : Follows ε q r) : Follows ε p r := by
  have hpq : p.T ≤ q.T := by linarith only [h.1]
  refine ⟨by linarith only [h.1, h'.1], fun s hs =>
    (h'.2.1 s (hs.trans hpq)).trans (h.2.1 s hs), ?_⟩
  intro s hs ht
  rcases le_or_gt s q.T with hsq | hsq
  · rw [h'.2.1 s hsq]
    exact h.2.2 s hs hsq
  · exact h'.2.2 s hsq ht

private theorem step (H : HasSegments X) {ε : ℝ} (p : Stage K)
    {y : X} (hy : y ∈ K) (hd : dist (p.z p.T) y < ε) :
    ∃ q : Stage K, Follows ε p q ∧ q.z q.T = y := by
  obtain ⟨g, h0, h1, hg⟩ := H (p.z p.T) y
  let d := dist (p.z p.T) y
  have hn : 0 ≤ d := dist_nonneg
  let f (s : ℝ) := g (min (s - p.T) d)
  have hf (s t : ℝ) (hst : s ≤ t) : dist (f s) (f t) ≤ t - s := by
    apply (hg _ _).trans
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right d (sub_le_sub hst le_rfl)))]
    simp only [min_def]
    split_ifs <;> linarith
  have hf0 : f p.T = p.z p.T := by simpa [f, min_eq_left hn] using h0
  let z (s : ℝ) := if s ≤ p.T then p.z s else f s
  have speed (s t : ℝ) (hst : s ≤ t) : dist (z s) (z t) ≤ t - s := by
    by_cases ht : t ≤ p.T
    · simpa only [z, ite_eq_left ht, ite_eq_left (hst.trans ht)] using p.speed s t hst
    by_cases hs : s ≤ p.T
    · simp only [z, ite_eq_left hs, ite_eq_right ht]
      have hb := hf p.T t (le_of_not_ge ht)
      rw [hf0] at hb
      exact (dist_triangle _ (p.z p.T) _).trans (by linarith only [p.speed s p.T hs, hb])
    · simpa only [z, ite_eq_right ht, ite_eq_right hs] using hf s t hst
  have hend : z (p.T + d + 1) = y := by
    have ht : ¬p.T + d + 1 ≤ p.T := by linarith
    have hm : d ≤ p.T + d + 1 - p.T := by linarith
    simp only [z, ite_eq_right ht, f, min_eq_right hm]
    exact h1
  let q : Stage K := ⟨p.T + d + 1, z, speed, hend.symm ▸ hy⟩
  refine ⟨q, ⟨show p.T + 1 ≤ p.T + d + 1 by linarith,
    fun s hs => ite_eq_left hs, ?_⟩, hend⟩
  intro s hs _
  refine ⟨p.z p.T, p.tip, ?_⟩
  change dist (z s) _ < ε
  simp only [z, ite_eq_right (not_le.mpr hs), f]
  rw [← h0]
  apply (hg _ _).trans_lt
  rw [sub_zero, abs_of_nonneg (le_min (sub_nonneg.mpr hs.le) hn)]
  exact (min_le_right _ d).trans_lt hd

private theorem extendTo (H : HasSegments X) (hc : IsPreconnected K)
    {ε : ℝ} (he : 0 < ε) (p : Stage K) {y : X} (hy : y ∈ K) :
    ∃ q : Stage K, Follows ε p q ∧ q.z q.T = y := by
  let P (x y : X) := ∀ r : Stage K, r.z r.T = x →
    ∃ q : Stage K, Follows ε r q ∧ q.z q.T = y
  have near (x y : X) (hy : y ∈ K) (h : dist x y < ε) : P x y := by
    intro r hr
    exact step H r hy (hr.symm ▸ h)
  have hxy : P (p.z p.T) y := by
    refine hc.induction₂' P ?_ ?_ p.tip hy
    · intro x hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds x he)] with b hb hb'
      exact ⟨near x b hb (by rw [dist_comm]; exact hb'), near b x hx hb'⟩
    · intro a b c _ _ _ hab hbc r hr
      obtain ⟨s, hrs, hs⟩ := hab r hr
      obtain ⟨t, hst, ht⟩ := hbc s hs
      exact ⟨t, followsTrans hrs hst, ht⟩
  exact hxy p rfl

private noncomputable def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem radiusAnti : Antitone radius := by
  intro n m hnm
  unfold radius
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)

private theorem assemble [CompactSpace X] (H : HasSegments X) (hk : IsCompact K)
    (hc : IsConnected K) :
    ∃ z : ℝ → X, (∀ s t : ℝ, dist (z s) (z t) ≤ |s - t|) ∧
      ∀ x, x ∈ K ↔ ∀ R ε : ℝ, 0 < ε → ∃ t : ℝ, R ≤ t ∧ dist (z t) x < ε := by
  let : Nonempty K := hc.nonempty.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
  let a (n : ℕ) : K := u (Nat.unpair n).1
  let start : Stage K := ⟨0, fun _ => a 0, fun s t h => by
    simpa only [dist_self] using (sub_nonneg.mpr h), (a 0).property⟩
  have hstep (n : ℕ) (p : Stage K) :
      ∃ q : Stage K, Follows (radius n) p q ∧ q.z q.T = a n :=
    extendTo H hc.isPreconnected (by unfold radius; positivity) p (a n).property
  choose advance hadv using hstep
  let S : ℕ → Stage K := Nat.rec (motive := fun _ => Stage K) start advance
  have hS (n : ℕ) : Follows (radius n) (S n) (S (n+1)) ∧
      (S (n+1)).z (S (n+1)).T = a n := hadv n (S n)
  have hT : Monotone (fun n => (S n).T) :=
    monotone_nat_of_le_succ fun n => by
      change (S n).T ≤ (S (n+1)).T
      linarith only [(hS n).1.1]
  have ht (n : ℕ) : (n : ℝ) ≤ (S n).T := by
    induction n with
    | zero => exact le_of_eq (Nat.cast_zero (R := ℝ))
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add ih (le_refl (1 : ℝ))).trans (hS n).1.1
  have hstable (s : ℝ) (n m : ℕ) (hnm : n ≤ m) (hs : s ≤ (S n).T) :
      (S m).z s = (S n).z s := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact ((hS m).1.2.1 s (hs.trans (hT hnm))).trans ih
  let z (s : ℝ) := (S ⌈s⌉₊).z s
  have hz (s : ℝ) (n : ℕ) (hs : s ≤ (S n).T) : z s = (S n).z s := by
    rcases le_total n ⌈s⌉₊ with h | h
    · exact hstable s n _ h hs
    · exact (hstable s _ n h ((Nat.le_ceil s).trans (ht _))).symm
  have speed (s t : ℝ) (hst : s ≤ t) : dist (z s) (z t) ≤ t - s := by
    have h := (Nat.le_ceil t).trans (ht _)
    rw [hz s _ (hst.trans h), hz t _ h]
    exact (S _).speed s t hst
  refine ⟨z, ?_, ?_⟩
  · intro s t
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact speed s t h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), dist_comm]
      exact speed t s h
  intro x
  constructor
  · intro hx R ε hε
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu ⟨x, hx⟩ ε hε
    let n := Nat.pair i ⌈R⌉₊
    have hr : ⌈R⌉₊ ≤ n + 1 := (Nat.right_le_pair _ _).trans (Nat.le_succ n)
    refine ⟨(S (n+1)).T, (Nat.le_ceil R).trans ((Nat.cast_le.mpr hr).trans (ht _)), ?_⟩
    rw [hz _ (n+1) le_rfl, (hS n).2, dist_comm]
    simp only [a, n, Nat.unpair_pair]
    exact hi
  intro hx
  rw [← hk.isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨t, ht₁, ht₂⟩ := hx ((S n).T + 1) (ε / 2) (half_pos hε)
  have hnt : (S n).T < t := by linarith only [ht₁]
  have hnear (m : ℕ) (hnm : n ≤ m) (hm : t ≤ (S m).T) :
      ∃ y ∈ K, dist (z t) y < radius n := by
    induction m, hnm using Nat.le_induction with
    | base => exact False.elim ((not_lt_of_ge hm) hnt)
    | succ m hnm ih =>
      rcases le_or_gt t (S m).T with h | h
      · exact ih h
      rw [hz t (m+1) hm]
      obtain ⟨y, hy, hd⟩ := (hS m).1.2.2 t h hm
      exact ⟨y, hy, hd.trans_le (radiusAnti hnm)⟩
  have hm : t ≤ (S (max n ⌈t⌉₊)).T :=
    (Nat.le_ceil t).trans ((ht _).trans (hT (le_max_right _ _)))
  obtain ⟨y, hy, hd⟩ := hnear _ (le_max_left _ _) hm
  refine ⟨y, hy, (dist_triangle x (z t) y).trans_lt ?_⟩
  rw [dist_comm x]
  have hsmall : radius n < ε / 2 := hn
  linarith only [hd, hsmall, ht₂]

private theorem clusterNecessary [CompactSpace X] (z : ℝ → X)
    (hz : ∀ s t : ℝ, dist (z s) (z t) ≤ |s - t|)
    (hK : ∀ x, x ∈ K ↔ ∀ R ε : ℝ, 0 < ε → ∃ t : ℝ, R ≤ t ∧ dist (z t) x < ε) :
    IsCompact K ∧ IsConnected K := by
  have hz' : LipschitzWith 1 z := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hz s t
  have he (x : X) : x ∈ K ↔ MapClusterPt x atTop z := by
    rw [hK, mapClusterPt_atTop_iff_forall_mem_closure]
    constructor
    · intro h R
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨t, ht, hd⟩ := h R ε hε
      exact ⟨z t, ⟨t, ht, rfl⟩, (dist_comm _ _).trans_lt hd⟩
    · intro h R ε hε
      obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (h R) ε hε
      exact ⟨t, ht, (dist_comm _ _).trans_lt hd⟩
  have hclosed : IsClosed K := by
    rw [show K = {x | ClusterPt x (map z atTop)} from Set.ext he]
    exact isClosed_setOfPred_clusterPt
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map z atTop)
  refine ⟨hclosed.isCompact, ⟨x, (he x).mpr hx⟩, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hclosed]
  intro a b ha hb hab hd
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb hd
  have htail : ∀ᶠ t in atTop, z t ∈ u ∪ v := by
    by_contra h
    have hfreq : ∃ᶠ t in atTop, z t ∈ (u ∪ v)ᶜ := not_eventually.mp h
    obtain ⟨y, hy, hcy⟩ := (hu.union hv).isClosed_compl.isCompact.exists_mapClusterPt_of_frequently hfreq
    exact hy ((union_subset_union hau hbv) (hab ((he y).mpr hcy)))
  obtain ⟨R, hR⟩ := eventually_atTop.1 htail
  have hs : z '' Ici R ⊆ u ∪ v := by
    rintro _ ⟨s, hs, rfl⟩
    exact hR s hs
  have hp : IsPreconnected (z '' Ici R) := isPreconnected_Ici.image z hz'.continuous.continuousOn
  rcases hp.subset_or_subset hu hv huv hs with h | h
  · left
    intro y hy
    have hnv : y ∈ vᶜ := hv.isClosed_compl.mem_of_mapClusterPt ((he y).mp hy)
      (eventually_atTop.2 ⟨R, fun s hs => fun hvs =>
        Set.disjoint_left.mp huv (h ⟨s, hs, rfl⟩) hvs⟩)
    exact (hab hy).resolve_right (fun h' => hnv (hbv h'))
  · right
    intro y hy
    have hnu : y ∈ uᶜ := hu.isClosed_compl.mem_of_mapClusterPt ((he y).mp hy)
      (eventually_atTop.2 ⟨R, fun s hs => fun hus =>
        Set.disjoint_left.mp huv hus (h ⟨s, hs, rfl⟩)⟩)
    exact (hab hy).resolve_left (fun h' => hnu (hau h'))

end PhaseTrace

open PhaseTrace

theorem Conjectures.EdgePublic.TypeiiConnectedPhaseClusterRealization : (by
  classical
  exact (∀ (X : Type) [MetricSpace X] [CompactSpace X],
  (∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g (dist x y) = y ∧
    ∀ s t : ℝ, dist (g s) (g t) ≤ |s - t|) →
  ∀ K : Set X,
    ((IsCompact K ∧ IsConnected K) ↔
      (∃ z : ℝ → X, (∀ s t : ℝ, dist (z s) (z t) ≤ |s - t|) ∧
        ∀ x : X, (x ∈ K ↔ (∀ R ε : ℝ, 0 < ε → ∃ t : ℝ, R ≤ t ∧ dist (z t) x < ε)))))) := by
  intro X _ _ H K
  constructor
  · rintro ⟨hk, hc⟩
    exact assemble H hk hc
  · rintro ⟨z, hz, hK⟩
    exact clusterNecessary z hz hK
