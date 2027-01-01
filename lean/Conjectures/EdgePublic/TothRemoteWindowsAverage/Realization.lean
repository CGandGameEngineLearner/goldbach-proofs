import Mathlib
import Conjectures.EdgePublic.TothRemoteWindowsAverage.History
import Conjectures.EdgePublic.TothTimedInterchangeJoneWindow
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Limits
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Windows

/-! ## Permutation increments and path approximation with fixed endpoints -/

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open scoped Classical
noncomputable section
namespace Remote

lemma rinc_list_range_filter_eq_range {P : ℕ → Prop} [DecidablePred P]
    (hmono : ∀ i j, i < j → P j → P i) :
    ∀ N : ℕ, (List.range N).filter P = List.range ((List.range N).filter P).length
  | 0 => by simp
  | N+1 => by
    rw [List.range_succ, List.filter_append]
    by_cases hN : P N
    · have hprev : (List.range N).filter P = List.range N := by
        rw [List.filter_eq_self]
        intro i hi
        exact decide_eq_true (hmono i N (List.mem_range.mp hi) hN)
      have hsingle : (List.filter P [N]) = [N] := by simp [hN]
      rw [hsingle, hprev]
      simp [List.range_succ]
    · have hprev := rinc_list_range_filter_eq_range hmono N
      have hsingle : (List.filter P [N]) = [] := by simp [hN]
      rw [hsingle, List.append_nil, hprev]
      simp

lemma rinc_ordered_filter_range {N : ℕ} {t : ℕ → ℝ}
    (ht : ∀ k, k < N → ∀ j, j < k → t j < t k) (c : ℝ) :
    (List.range N).filter (fun j => t j ≤ c) =
      List.range ((List.range N).filter (fun j => t j ≤ c)).length := by
  let P : ℕ → Prop := fun j => j < N ∧ t j ≤ c
  have hmono : ∀ i j, i < j → P j → P i := by
    rintro i j hij ⟨hjN, hjc⟩
    exact ⟨lt_trans hij hjN, le_of_lt (lt_of_lt_of_le (ht j hjN i hij) hjc)⟩
  have h := rinc_list_range_filter_eq_range (P := P) hmono N
  have hfilt : (List.range N).filter P =
      (List.range N).filter (fun j => t j ≤ c) := by
    apply List.filter_congr
    intro j hj
    simp [P, List.mem_range.mp hj]
  calc (List.range N).filter (fun j => t j ≤ c)
      = (List.range N).filter P := hfilt.symm
    _ = List.range ((List.range N).filter P).length := h
    _ = List.range ((List.range N).filter (fun j => t j ≤ c)).length := by
        rw [hfilt]

lemma rinc_perm_split {d l : ℕ} {W : Type} {M : ℝ}
    (A : Data d l W) (hord : A.ordered M) {a s : ℝ} (hs : a < s) (w : W) :
    let m := ((List.range (A.N w)).filter (fun j => A.t w j ≤ a)).length
    let r := ((List.range (A.N w)).filter (fun j => A.t w j ≤ s)).length
    A.perm s w =
      ((List.range (r - m)).map (fun j => step d l (A.e w (m + j)))).reverse.prod *
        A.perm a w := by
  intro m r
  have htstrict : ∀ k, k < A.N w → ∀ j, j < k → A.t w j < A.t w k :=
    fun k hk j hj => ((hord w k hk).2.2) j hj
  have hfa := rinc_ordered_filter_range (t := A.t w) htstrict a
  have hfs := rinc_ordered_filter_range (t := A.t w) htstrict s
  have hfa' : (List.range (A.N w)).filter (fun j => A.t w j ≤ a) = List.range m := hfa
  have hfs' : (List.range (A.N w)).filter (fun j => A.t w j ≤ s) = List.range r := hfs
  have hsub : ∀ j, j < m → j < r := by
    intro j hj
    have hja : j ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ a) := by
      rw [hfa']
      exact List.mem_range.mpr hj
    have hja' : j < A.N w ∧ A.t w j ≤ a := by
      simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hja
    have hjs : j ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ s) := by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hja'.1, le_trans hja'.2 (le_of_lt hs)⟩
    rw [hfs'] at hjs
    exact List.mem_range.mp hjs
  have hmr : m ≤ r := by
    by_contra h
    have hrm : r < m := Nat.lt_of_not_ge h
    have := hsub r hrm
    omega
  have hr : r = m + (r - m) := (Nat.add_sub_of_le hmr).symm
  unfold Data.perm
  rw [hfs', hfa']
  conv_lhs => rw [hr]
  rw [List.range_add, List.map_append, List.map_map, List.reverse_append,
    List.prod_append]
  rfl

lemma rinc_perm_zero {d l : ℕ} {W : Type} {M : ℝ}
    (A : Data d l W) (hord : A.ordered M) (w : W) : A.perm 0 w = 1 := by
  unfold Data.perm
  have hf : (List.range (A.N w)).filter (fun j => decide (A.t w j ≤ (0:ℝ))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    have hpos : 0 < A.t w j := (hord w j (List.mem_range.mp hj)).1
    rintro h
    have hle : A.t w j ≤ 0 := of_decide_eq_true h
    linarith
  rw [hf]
  simp

lemma rinc_slot_disjoint {β : ℝ} (hβ : 0 < β) {K : ℕ} {i j : Fin K} (hij : i ≠ j) :
    Disjoint (Usha409.slot β K i) (Usha409.slot β K j) := by
  rcases Usha409.slot_order hβ i j hij with h | h
  · rw [Set.disjoint_left]
    intro x hx hy
    have := (Set.mem_Ioc.mp hx).2
    have := (Set.mem_Ioc.mp hy).1
    linarith
  · rw [Set.disjoint_left]
    intro x hx hy
    have := (Set.mem_Ioc.mp hx).1
    have := (Set.mem_Ioc.mp hy).2
    linarith

lemma rinc_shift_slot (a β : ℝ) (K : ℕ) (i : Fin K) :
    {x : ℝ | x - a ∈ Usha409.slot β K i} =
      Set.Ioc (a + (i.val:ℝ)*β/K) (a + (((i.val+1:ℕ):ℝ)*β/K)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Usha409.slot, Set.mem_Ioc]
  constructor <;> intro h
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩


lemma rinc_shift_volume (a : ℝ) (S : Set ℝ) :
    volume {x : ℝ | x - a ∈ S} = volume S := by
  have h : {x : ℝ | x - a ∈ S} = (fun y : ℝ => y + (-a)) ⁻¹' S := by
    ext x
    simp [sub_eq_add_neg]
  rw [h, measure_preimage_add_right volume (-a) S]

lemma rinc_g_bound {d l : ℕ} (g : PermR d l → ℝ) (π : PermR d l) :
    |g π| ≤ ∑ π' : PermR d l, |g π'| := by
  exact Finset.single_le_sum (f := fun π' => |g π'|)
    (fun x _ => abs_nonneg _) (Finset.mem_univ π)

lemma rinc_avg_zero (d l : ℕ) (g : PermR d l → ℝ) : avg d l 0 g = g 1 := by
  unfold avg
  simp only [mul_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp [TorusModel.net]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    simp [zero_pow hnpos.ne']

noncomputable def rincCell {d l : ℕ} {W : Type} (A : Data d l W)
    (a β : ℝ) (K : ℕ) (w : W) (u : E d l) (i : Fin K) : ℕ :=
  A.num w u (Set.Ioc (a + (i.val:ℝ)*β/K) (a + (((i.val+1:ℕ):ℝ)*β/K)))

lemma rinc_decode_integral {d l : ℕ} {W : Type} [MeasurableSpace W]
    {ρ : Measure W} [IsProbabilityMeasure ρ] {M : ℝ}
    (A : Data d l W) (hd : 3 ≤ d) (hg : A.Good ρ M)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (haβ : a + β ≤ M)
    (g : PermR d l → ℝ) (K : ℕ) (hK : 0 < K) :
    (∫ w, g (Usha409.decode (d := d) (l := l) (by omega : 0 < d) K
      (rincCell A a β K w)) ∂ρ) =
      TothDust.sliceAvg d l K β g := by
  obtain ⟨μ, hμ, bells, hbounds, hmeas, hpois, _, _, _⟩ :=
    Win490.realization d hd β hβ
  have : IsProbabilityMeasure μ := hμ
  let numS : W → E d l → Set ℝ → ℕ :=
    fun w u S => A.num w u {x : ℝ | x - a ∈ S}
  have hmS : ∀ u S, MeasurableSet S → Measurable (fun w => numS w u S) := by
    intro u S hS
    exact hg.meas u _ (hS.preimage (measurable_sub_const a))
  have hpS : ∀ (n : ℕ) (u : Fin n → E d l) (S : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (S i) ∧ S i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (S i) (S j)) →
      (ρ {w | ∀ i, numS w (u i) (S i) = k i}).toReal =
        ∏ i, let v := (volume (S i)).toReal
          Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ) := by
    intro n u S k hS hdisj
    have hB : ∀ i, MeasurableSet {x : ℝ | x - a ∈ S i} ∧
        {x : ℝ | x - a ∈ S i} ⊆ Set.Ioc 0 M := by
      intro i
      refine ⟨(hS i).1.preimage (measurable_sub_const a), ?_⟩
      intro x hx
      have hxi := (hS i).2 hx
      constructor
      · linarith [hxi.1]
      · linarith [hxi.2]
    have hvol : ∀ i, volume {x : ℝ | x - a ∈ S i} = volume (S i) :=
      fun i => rinc_shift_volume a (S i)
    have h := hg.law n u (fun i => {x : ℝ | x - a ∈ S i}) k hB (by
      intro i j hij heq
      exact Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp (hdisj i j hij heq) hx hy)
    simpa only [numS, hvol] using h
  have hmap : ρ.map (fun w u i => numS w u (Usha409.slot β K i)) =
      μ.map (Usha409.cells (l := l) β K bells) :=
    Usha409.cells_law hβ μ bells hmeas hpois ρ numS hmS hpS K
  have hCmeas : Measurable (fun w : W => rincCell A a β K w) :=
    Measurable.of_eval fun u => Measurable.of_eval fun i =>
      hg.meas u _ measurableSet_Ioc
  have hmapC : ρ.map (fun w : W => rincCell A a β K w) =
      μ.map (Usha409.cells (l := l) β K bells) := by
    have hfun : (fun w u i => numS w u (Usha409.slot β K i)) =
        (fun w => rincCell A a β K w) := by
      funext w u i
      simp only [numS, rincCell, rinc_shift_slot]
    rw [← hfun]
    exact hmap
  let f : (E d l → Fin K → ℕ) → ℝ :=
    fun c => g (Usha409.decode (d := d) (l := l) (by omega : 0 < d) K c)
  have hfmeas : Measurable f := measurable_of_countable f
  have hφ : AEMeasurable (fun w : W => rincCell A a β K w) ρ :=
    hCmeas.aemeasurable
  have hfm : AEStronglyMeasurable f (ρ.map (fun w : W => rincCell A a β K w)) :=
    hfmeas.aestronglyMeasurable
  have him := integral_map hφ hfm
  rw [hmapC] at hfm him
  have him2 := integral_map
    (Usha409.cells_meas (l := l) β K hmeas).aemeasurable hfm
  have hdec := Usha409.decode_integral (d := d) (l := l)
    (by omega : 0 < d) hβ μ bells hmeas hpois g K hK
  calc (∫ w, g (Usha409.decode (d := d) (l := l) (by omega : 0 < d) K
        (rincCell A a β K w)) ∂ρ)
      = ∫ w, f (rincCell A a β K w) ∂ρ := rfl
    _ = ∫ y, f y ∂(μ.map (Usha409.cells (l := l) β K bells)) := him.symm
    _ = ∫ x, f (Usha409.cells (l := l) β K bells x) ∂μ := him2
    _ = TothDust.sliceAvg d l K β g := hdec

lemma rinc_cell_eq_future_count {d l : ℕ} {W : Type} {M : ℝ}
    (A : Data d l W) (hord : A.ordered M) {a s : ℝ} (hs : a < s)
    (w : W) (K : ℕ) (u : E d l) (i : Fin K) :
    let m := ((List.range (A.N w)).filter (fun j => A.t w j ≤ a)).length
    let r := ((List.range (A.N w)).filter (fun j => A.t w j ≤ s)).length
    rincCell A a (s - a) K w u i =
      ((Finset.range (r - m)).filter (fun j => A.e w (m + j) = u ∧
        (A.t w (m + j) - a) ∈ Usha409.slot (s - a) K i)).card := by
  intro m r
  have htstrict : ∀ k, k < A.N w → ∀ j, j < k → A.t w j < A.t w k :=
    fun k hk j hj => ((hord w k hk).2.2) j hj
  have hfa := rinc_ordered_filter_range (t := A.t w) htstrict a
  have hfs := rinc_ordered_filter_range (t := A.t w) htstrict s
  have hfa' : (List.range (A.N w)).filter (fun j => A.t w j ≤ a) = List.range m := hfa
  have hfs' : (List.range (A.N w)).filter (fun j => A.t w j ≤ s) = List.range r := hfs
  have hsub : ∀ j, j < m → j < r := by
    intro j hj
    have hja : j ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ a) := by
      rw [hfa']; exact List.mem_range.mpr hj
    have hja' : j < A.N w ∧ A.t w j ≤ a := by
      simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hja
    have hjs : j ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ s) := by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hja'.1, le_trans hja'.2 (le_of_lt hs)⟩
    rw [hfs'] at hjs
    exact List.mem_range.mp hjs
  have hmr : m ≤ r := by
    by_contra h
    have hrm : r < m := Nat.lt_of_not_ge h
    exact absurd (hsub r hrm) (lt_irrefl r)
  have hrN : r ≤ A.N w := by
    change ((List.range (A.N w)).filter (fun j => A.t w j ≤ s)).length ≤ A.N w
    simpa using List.length_filter_le (fun j : ℕ => A.t w j ≤ s)
      (List.range (A.N w))
  have hKpos : 0 < K := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  let β := s - a
  have hβ : 0 < β := sub_pos.mpr hs
  have hlow : 0 ≤ (i.val:ℝ)*β/K := by positivity
  have hhigh : (((i.val+1:ℕ):ℝ)*β/K) ≤ β :=
    (Usha409.slot_bounds hβ i).2.2
  unfold rincCell Data.num
  symm
  refine Finset.card_bij (fun j _ => m + j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjlt, heq, htmem⟩ := hj
    have htslot : A.t w (m + j) ∈ {x : ℝ | x - a ∈ Usha409.slot β K i} := htmem
    rw [rinc_shift_slot a β K i] at htslot
    have hkN : m + j < A.N w := by omega
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hkN, heq, htslot⟩
  · intro j1 _ j2 _ heq
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc] at hk
    obtain ⟨hkN, heqk, hlowlt, hlehigh⟩ := hk
    have hk_a : a < A.t w k := by linarith [hlowlt, hlow]
    have hks : A.t w k ≤ s := by
      have : A.t w k ≤ a + β := by linarith [hlehigh, hhigh]
      simpa [β] using this
    have hkr : k < r := by
      have hmems : k ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ s) := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hkN, hks⟩
      rw [hfs'] at hmems
      exact List.mem_range.mp hmems
    have hkm : m ≤ k := by
      by_contra h
      have hkl : k < m := Nat.lt_of_not_ge h
      have hmema : k ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ a) := by
        rw [hfa']
        exact List.mem_range.mpr hkl
      have hkma' : k < A.N w ∧ A.t w k ≤ a := by
        simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hmema
      have : A.t w k ≤ a := hkma'.2
      linarith
    have hkj : m + (k - m) = k := by omega
    refine ⟨k - m, ?_, hkj⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hkj]; exact heqk
    · rw [hkj]
      rw [Usha409.slot]
      exact ⟨by linarith, by linarith⟩

lemma rinc_step_mid (d l : ℕ) (e : E d l) :
    step d l e =
    Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel.step d l e := by
  unfold step Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel.step
  rfl

lemma rinc_decode_eventual {d l : ℕ} {W : Type} {M : ℝ}
    (A : Data d l W) (hd : 3 ≤ d) (hord : A.ordered M) {a s : ℝ} (hs : a < s) (w : W) :
    let m := ((List.range (A.N w)).filter (fun j => A.t w j ≤ a)).length
    let r := ((List.range (A.N w)).filter (fun j => A.t w j ≤ s)).length
    ∀ᶠ K : ℕ in atTop,
      Usha409.decode (d := d) (l := l) (by omega : 0 < d) K
        (rincCell A a (s - a) K w) =
      ((List.range (r - m)).map (fun j => step d l (A.e w (m + j)))).reverse.prod := by
  intro m r
  let β := s - a
  have hβ : 0 < β := sub_pos.mpr hs
  have htstrict : ∀ k, k < A.N w → ∀ j, j < k → A.t w j < A.t w k :=
    fun k hk j hj => ((hord w k hk).2.2) j hj
  have hfa := rinc_ordered_filter_range (t := A.t w) htstrict a
  have hfs := rinc_ordered_filter_range (t := A.t w) htstrict s
  have hfa' : (List.range (A.N w)).filter (fun j => A.t w j ≤ a) = List.range m := hfa
  have hfs' : (List.range (A.N w)).filter (fun j => A.t w j ≤ s) = List.range r := hfs
  have hrN : r ≤ A.N w := by
    change ((List.range (A.N w)).filter (fun j => A.t w j ≤ s)).length ≤ A.N w
    simpa using List.length_filter_le (fun j : ℕ => A.t w j ≤ s)
      (List.range (A.N w))
  have hmr : m ≤ r := by
    by_contra h
    have hrm : r < m := Nat.lt_of_not_ge h
    have hmem_a : r ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ a) := by
      rw [hfa']; exact List.mem_range.mpr hrm
    have hmem_a' : r < A.N w ∧ A.t w r ≤ a := by
      simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hmem_a
    have hmem_s : r ∈ (List.range (A.N w)).filter (fun j => A.t w j ≤ s) := by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hmem_a'.1, le_trans hmem_a'.2 (le_of_lt hs)⟩
    rw [hfs'] at hmem_s
    exact absurd (List.mem_range.mp hmem_s) (lt_irrefl r)
  let e' : ℕ → E d l := fun j => A.e w (m + j)
  let t' : ℕ → ℝ := fun j => A.t w (m + j) - a
  have ht' : ∀ j, j < r - m → 0 < t' j ∧ t' j ≤ β ∧ ∀ i, i < j → t' i < t' j := by
    intro j hj
    have hmjr : m + j < r := by omega
    have hmjN : m + j < A.N w := lt_of_lt_of_le hmjr hrN
    have hmem_r : m + j ∈ (List.range (A.N w)).filter (fun k => A.t w k ≤ s) := by
      rw [hfs']; exact List.mem_range.mpr hmjr
    have hle_s : A.t w (m + j) ≤ s := by
      have h' : m + j < A.N w ∧ A.t w (m + j) ≤ s := by
        simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hmem_r
      exact h'.2
    have hgt_a : a < A.t w (m + j) := by
      by_contra h
      have hle_a : A.t w (m + j) ≤ a := le_of_not_gt h
      have hmem_a : m + j ∈ (List.range (A.N w)).filter (fun k => A.t w k ≤ a) := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hmjN, hle_a⟩
      rw [hfa'] at hmem_a
      have := List.mem_range.mp hmem_a
      omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [t']; linarith
    · simp only [t', β]; linarith
    · intro i hij
      have hmiN : m + i < A.N w := by omega
      have hlt := htstrict (m + j) hmjN (m + i) (by omega)
      simp only [t']
      linarith
  have hev := Usha409.eventual_decode (d := d) (l := l)
    (by omega : 0 < d) hβ (r - m) e' t' ht'
  filter_upwards [hev] with K hK
  have hfun : (fun u i => ((Finset.range (r - m)).filter
      (fun k => e' k = u ∧ t' k ∈ Usha409.slot β K i)).card) =
      (fun u i => rincCell A a (s - a) K w u i) := by
    funext u i
    exact (rinc_cell_eq_future_count A hord hs w K u i).symm
  have hK' : Usha409.decode (d := d) (l := l) (by omega : 0 < d) K
      (fun u i => rincCell A a (s - a) K w u i) =
      ((List.range (r - m)).map (fun j => step d l (A.e w (m + j)))).reverse.prod := by
    rw [← hfun]
    have hK2 := hK
    simp only [e', ← rinc_step_mid] at hK2
    exact hK2
  exact hK'


theorem rinc_window_identity
    {d l : ℕ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
    [IsProbabilityMeasure ρ] {M : ℝ}
    (A : Data d l W) (hd : 3 ≤ d) (hg : A.Good ρ M)
    {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) (ht : s ≤ M)
    (H : W → ℝ) (hh : @Measurable W ℝ (A.hist a) _ H) (hb : ∀ w, |H w| ≤ 1)
    (g : PermR d l → ℝ)
    (hle : A.hist a ≤ (inferInstance : MeasurableSpace W))
    (hperm : ∀ g' : PermR d l → ℝ,
      @Measurable W ℝ (A.hist a) _ (fun w => g' (A.perm a w)))
    (hfac : ∀ (n : ℕ) (B : Fin n → Set ℝ),
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Set.Ioc a M) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      ∀ (H0 : W → ℝ), @Measurable W ℝ (A.hist a) _ H0 →
      ∀ (G : (E d l → Fin n → ℕ) → ℝ),
        (∫ w, H0 w * G (fun e i => A.num w e (B i)) ∂ρ) =
        (∫ w, H0 w ∂ρ) * (∫ w, G (fun e i => A.num w e (B i)) ∂ρ)) :
    (∫ w, H w * g (A.perm s w) ∂ρ) =
      ∫ w, H w * avg d l (s - a) (fun τ => g (τ * A.perm a w)) ∂ρ := by
  let β : ℝ := s - a
  have hβ : 0 < β := sub_pos.mpr hs
  have hleβM : a + β ≤ M := by simp only [β]; linarith
  have hd0 : 0 < d := by omega
  let σ : W → PermR d l := fun w => A.perm a w
  let Bg : ℝ := ∑ π : PermR d l, |g π|
  have hBg0 : 0 ≤ Bg := Finset.sum_nonneg (fun π _ => abs_nonneg (g π))
  have hgb : ∀ π : PermR d l, |g π| ≤ Bg :=
    fun π => Finset.single_le_sum (fun π' _ => abs_nonneg (g π')) (Finset.mem_univ π)
  have hCmeas : ∀ K : ℕ, Measurable (fun w : W =>
      fun (e : E d l) (i : Fin K) => rincCell A a β K w e i) := by
    intro K
    apply Measurable.of_eval
    intro e
    apply Measurable.of_eval
    intro i
    simpa only [rincCell] using hg.meas e
      (Set.Ioc (a + (i.val : ℝ) * β / K) (a + (((i.val + 1 : ℕ) : ℝ) * β / K)))
      measurableSet_Ioc
  have hdec_meas : ∀ (K : ℕ) (τ : PermR d l),
      Measurable (fun w : W =>
        g (Usha409.decode hd0 K (rincCell A a β K w) * τ)) := by
    intro K τ
    have hφ : Measurable (fun c : E d l → Fin K → ℕ =>
        g (Usha409.decode hd0 K c * τ)) := measurable_of_countable _
    exact hφ.comp (hCmeas K)
  let Hτ : PermR d l → W → ℝ := fun τ w => H w * (if σ w = τ then (1 : ℝ) else 0)
  have hHτ_hist : ∀ τ : PermR d l, @Measurable W ℝ (A.hist a) _ (Hτ τ) := by
    intro τ
    exact hh.mul (hperm (fun π => if π = τ then (1 : ℝ) else 0))
  have hHτ_meas : ∀ τ : PermR d l, Measurable (Hτ τ) := by
    intro τ
    exact (hHτ_hist τ).mono hle le_rfl
  have hHτ_bound : ∀ (τ : PermR d l) (w : W), |Hτ τ w| ≤ 1 := by
    intro τ w
    simp only [Hτ]
    have hHw : |H w| ≤ 1 := hb w
    have hind : |(if σ w = τ then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc |H w * (if σ w = τ then (1 : ℝ) else 0)| =
          |H w| * |(if σ w = τ then (1 : ℝ) else 0)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hHw hind (abs_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hterm_bound : ∀ (K : ℕ) (τ : PermR d l) (w : W),
      |Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ)| ≤ Bg := by
    intro K τ w
    have hgabs : |g (Usha409.decode hd0 K (rincCell A a β K w) * τ)| ≤ Bg := hgb _
    rw [abs_mul]
    calc |Hτ τ w| * |g (Usha409.decode hd0 K (rincCell A a β K w) * τ)|
          ≤ 1 * Bg := mul_le_mul (hHτ_bound τ w) hgabs (abs_nonneg _) zero_le_one
      _ = Bg := one_mul Bg
  let c : PermR d l → ℝ := fun τ => ∫ w, Hτ τ w ∂ρ
  have hτ : ∀ (K : ℕ), 0 < K → ∀ τ : PermR d l,
      (∫ w, Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ) ∂ρ) =
      c τ * TothDust.sliceAvg d l K β (fun π => g (π * τ)) := by
    intro K hK τ
    let B : Fin K → Set ℝ := fun i =>
      Set.Ioc (a + (i.val : ℝ) * β / K) (a + (((i.val + 1 : ℕ) : ℝ) * β / K))
    have htab : ∀ w : W,
        (fun (e : E d l) (i : Fin K) => A.num w e (B i)) =
        rincCell A a β K w := by
      intro w
      funext e i
      simp only [B, rincCell]
    have hB : ∀ i : Fin K, MeasurableSet (B i) ∧ B i ⊆ Set.Ioc a M := by
      intro i
      constructor
      · exact measurableSet_Ioc
      · intro x hx
        have hbnd := Usha409.slot_bounds hβ i
        constructor
        · have hlow : 0 ≤ (i.val : ℝ) * β / K := hbnd.1
          have hx1 : a + (i.val : ℝ) * β / K < x := hx.1
          linarith [hx1, hlow, ha]
        · have hhi : ((i.val + 1 : ℕ) : ℝ) * β / K ≤ β := hbnd.2.2
          have hx2 : x ≤ a + (((i.val + 1 : ℕ) : ℝ) * β / K) := hx.2
          linarith [hx2, hhi, hleβM]
    have hBdisj : ∀ i j : Fin K, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      rcases Usha409.slot_order hβ i j hij with hordij | hordji
      · apply Set.disjoint_left.mpr
        intro x hxi hxj
        have h1 : x ≤ a + (((i.val + 1 : ℕ) : ℝ) * β / K) := hxi.2
        have h2 : a + (j.val : ℝ) * β / K < x := hxj.1
        have h3 : a + (((i.val + 1 : ℕ) : ℝ) * β / K) ≤ a + (j.val : ℝ) * β / K :=
          by linarith
        linarith
      · apply Set.disjoint_left.mpr
        intro x hxi hxj
        have h1 : x ≤ a + (((j.val + 1 : ℕ) : ℝ) * β / K) := hxj.2
        have h2 : a + (i.val : ℝ) * β / K < x := hxi.1
        have h3 : a + (((j.val + 1 : ℕ) : ℝ) * β / K) ≤ a + (i.val : ℝ) * β / K :=
          by linarith
        linarith
    have hres := hfac K B hB hBdisj (Hτ τ) (hHτ_hist τ)
      (fun c' => g (Usha409.decode hd0 K c' * τ))
    have hres' : (∫ w, Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ) ∂ρ) =
        (∫ w, Hτ τ w ∂ρ) *
          (∫ w, g (Usha409.decode hd0 K (rincCell A a β K w) * τ) ∂ρ) := by
      simpa only [htab] using hres
    rw [hres']
    rw [rinc_decode_integral (A := A) hd hg ha hβ hleβM
      (fun π => g (π * τ)) K hK]
  have hvdecomp : ∀ (K : ℕ) (w : W),
      H w * g (Usha409.decode hd0 K (rincCell A a β K w) * σ w) =
      ∑ τ : PermR d l,
        Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ) := by
    intro K w
    rw [Finset.sum_eq_single (σ w)]
    · simp [Hτ]
    · intro τ _ hne
      have hne' : σ w ≠ τ := fun h => hne h.symm
      simp [Hτ, hne']
    · intro hmem
      simp at hmem
  have hint : ∀ (K : ℕ), 0 < K → ∀ τ : PermR d l,
      Integrable (fun w => Hτ τ w *
        g (Usha409.decode hd0 K (rincCell A a β K w) * τ)) ρ := by
    intro K hK τ
    have hmeas : Measurable (fun w => Hτ τ w *
        g (Usha409.decode hd0 K (rincCell A a β K w) * τ)) :=
      (hHτ_meas τ).mul (hdec_meas K τ)
    refine Integrable.of_bound hmeas.aestronglyMeasurable Bg ?_
    exact Eventually.of_forall (fun w => by
      rw [Real.norm_eq_abs]
      exact hterm_bound K τ w)
  have hUk : ∀ (K : ℕ), 0 < K →
      (∫ w, H w * g (Usha409.decode hd0 K (rincCell A a β K w) * σ w) ∂ρ) =
      ∑ τ : PermR d l, c τ * TothDust.sliceAvg d l K β (fun π => g (π * τ)) := by
    intro K hK
    have h1 : (∫ w, H w *
        g (Usha409.decode hd0 K (rincCell A a β K w) * σ w) ∂ρ) =
        ∫ w, ∑ τ : PermR d l,
          Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ) ∂ρ := by
      apply integral_congr_ae
      exact Eventually.of_forall (hvdecomp K)
    rw [h1]
    rw [integral_finsetSum (Finset.univ : Finset (PermR d l))
      (f := fun τ w => Hτ τ w *
        g (Usha409.decode hd0 K (rincCell A a β K w) * τ))
      (fun τ _ => hint K hK τ)]
    apply Finset.sum_congr rfl
    intro τ _
    exact hτ K hK τ
  let V : ℕ → W → ℝ := fun K w => ∑ τ : PermR d l,
    Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ)
  let F : ℕ → W → ℝ := fun n => V (n + 1)
  have hVmeas : ∀ K : ℕ, Measurable (V K) := by
    intro K
    exact Finset.measurable_sum (Finset.univ : Finset (PermR d l))
      (fun τ _ => (hHτ_meas τ).mul (hdec_meas K τ))
  let Cbd : ℝ := (Fintype.card (PermR d l) : ℝ) * Bg
  have hCbd0 : 0 ≤ Cbd := mul_nonneg (Nat.cast_nonneg _) hBg0
  have hVbound : ∀ (K : ℕ) (w : W), ‖V K w‖ ≤ Cbd := by
    intro K w
    rw [Real.norm_eq_abs]
    calc |V K w| =
          |∑ τ : PermR d l,
            Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ)| := rfl
      _ ≤ ∑ τ : PermR d l,
            |Hτ τ w * g (Usha409.decode hd0 K (rincCell A a β K w) * τ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ : PermR d l, Bg :=
            Finset.sum_le_sum (fun τ _ => hterm_bound K τ w)
      _ = Cbd := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Cbd]
  have hlim_int : Tendsto (fun n : ℕ => ∫ w, F n w ∂ρ) atTop
      (𝓝 (∫ w, H w * g (A.perm s w) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (μ := ρ)
      (F := F) (f := fun w => H w * g (A.perm s w))
      (fun _ : W => Cbd) ?_ (integrable_const Cbd) ?_ ?_
    · intro n
      exact (hVmeas (n + 1)).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall (fun w => hVbound (n + 1) w)
    · apply Eventually.of_forall
      intro w
      have hev := rinc_decode_eventual (A := A) hd hg.ord hs w
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have heq : (fun _ : ℕ => H w * g (A.perm s w)) =ᶠ[atTop]
          (fun n : ℕ => F n w) := by
        change ∀ᶠ n : ℕ in atTop, H w * g (A.perm s w) = F n w
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        have hdeceq := hN (n + 1) (by omega)
        have hsplit := rinc_perm_split (A := A) hg.ord hs w
        dsimp only at hsplit
        rw [← hdeceq] at hsplit
        have hVU : F n w = H w * g (A.perm s w) := by
          have hV : F n w = H w *
              g (Usha409.decode hd0 (n + 1) (rincCell A a β (n + 1) w) * σ w) :=
            (hvdecomp (n + 1) w).symm
          rw [hV, hsplit]
        exact hVU.symm
      exact Filter.Tendsto.congr' heq tendsto_const_nhds
  have hUk_n : ∀ n : ℕ,
      (∫ w, F n w ∂ρ) =
      ∑ τ : PermR d l,
        c τ * TothDust.sliceAvg d l (n + 1) β (fun π => g (π * τ)) := by
    intro n
    have hVF : (∫ w, F n w ∂ρ) =
        ∫ w, H w * g (Usha409.decode hd0 (n + 1)
          (rincCell A a β (n + 1) w) * σ w) ∂ρ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w => (hvdecomp (n + 1) w).symm)
    rw [hVF]
    exact hUk (n + 1) (by omega)
  have hlim_sumToth : Tendsto
      (fun n : ℕ => ∑ τ : PermR d l,
        c τ * TothDust.sliceAvg d l (n + 1) β (fun π => g (π * τ))) atTop
      (𝓝 (∑ τ : PermR d l,
        c τ * TothDust.avg d l β (fun π => g (π * τ)))) := by
    classical
    let fs : PermR d l → ℕ → ℝ := fun τ n =>
      c τ * TothDust.sliceAvg d l (n + 1) β (fun π => g (π * τ))
    have hsingle : ∀ τ : PermR d l, Tendsto (fs τ) atTop
        (𝓝 (c τ * TothDust.avg d l β (fun π => g (π * τ)))) := by
      intro τ
      have h0 := TothDust.tendsto_sliceEdgePerm_avg (d := d) (l := l)
        (β := β) hβ (fun π => g (π * τ))
      exact h0.const_mul (c τ)
    change Tendsto
      (fun n : ℕ => ∑ τ ∈ (Finset.univ : Finset (PermR d l)), fs τ n) atTop
      (𝓝 (∑ τ ∈ (Finset.univ : Finset (PermR d l)),
        c τ * TothDust.avg d l β (fun π => g (π * τ))))
    induction (Finset.univ : Finset (PermR d l)) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
    | insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hsingle a).add ih
  have havg_eq : ∀ h : PermR d l → ℝ, TothDust.avg d l β h = avg d l β h := by
    intro h
    unfold TothDust.avg avg
    rfl
  have hlim_sum : Tendsto
      (fun n : ℕ => ∑ τ : PermR d l,
        c τ * TothDust.sliceAvg d l (n + 1) β (fun π => g (π * τ))) atTop
      (𝓝 (∑ τ : PermR d l, c τ * avg d l β (fun π => g (π * τ)))) := by
    simpa only [havg_eq] using hlim_sumToth
  have hlim_int_sum : Tendsto (fun n : ℕ => ∫ w, F n w ∂ρ) atTop
      (𝓝 (∑ τ : PermR d l, c τ * avg d l β (fun π => g (π * τ)))) := by
    simpa only [hUk_n] using hlim_sum
  have hmain : (∫ w, H w * g (A.perm s w) ∂ρ) =
      ∑ τ : PermR d l, c τ * avg d l β (fun π => g (π * τ)) :=
    tendsto_nhds_unique hlim_int hlim_int_sum
  have hRHS : (∫ w, H w * avg d l β (fun τ => g (τ * A.perm a w)) ∂ρ) =
      ∑ τ : PermR d l, c τ * avg d l β (fun π => g (π * τ)) := by
    have hpt : ∀ w : W,
        H w * avg d l β (fun τ => g (τ * A.perm a w)) =
        ∑ τ : PermR d l, Hτ τ w * avg d l β (fun π => g (π * τ)) := by
      intro w
      have hsum : avg d l β (fun τ => g (τ * A.perm a w)) =
          ∑ τ : PermR d l,
            (if σ w = τ then (1 : ℝ) else 0) * avg d l β (fun π => g (π * τ)) := by
        rw [Finset.sum_eq_single (σ w)]
        · simp
          rfl
        · intro τ _ hne
          have hne' : σ w ≠ τ := fun h => hne h.symm
          simp [hne']
        · intro hmem
          simp at hmem
      rw [hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      simp only [Hτ]
      ring
    have hintR : ∀ τ : PermR d l,
        Integrable (fun w => Hτ τ w * avg d l β (fun π => g (π * τ))) ρ := by
      intro τ
      have hHτ_int : Integrable (Hτ τ) ρ := by
        refine Integrable.of_bound (hHτ_meas τ).aestronglyMeasurable 1 ?_
        exact Eventually.of_forall (fun w => by
          rw [Real.norm_eq_abs]
          exact hHτ_bound τ w)
      exact hHτ_int.mul_const _
    have h1 : (∫ w, H w * avg d l β (fun τ => g (τ * A.perm a w)) ∂ρ) =
        ∫ w, ∑ τ : PermR d l,
          Hτ τ w * avg d l β (fun π => g (π * τ)) ∂ρ := by
      apply integral_congr_ae
      exact Eventually.of_forall hpt
    rw [h1]
    rw [integral_finsetSum (Finset.univ : Finset (PermR d l))
      (f := fun τ w => Hτ τ w * avg d l β (fun π => g (π * τ)))
      (fun τ _ => hintR τ)]
    apply Finset.sum_congr rfl
    intro τ _
    rw [integral_mul_const (avg d l β (fun π => g (π * τ)))
      (fun w => Hτ τ w)]
  rw [hRHS]
  exact hmain

theorem rinc_integral_perm {d l : ℕ} {W : Type} [MeasurableSpace W]
    {ρ : Measure W} [IsProbabilityMeasure ρ] {M : ℝ}
    (A : Data d l W) (hd : 3 ≤ d) (hg : A.Good ρ M) {s : ℝ}
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (g : PermR d l → ℝ)
    (hle0 : A.hist 0 ≤ (inferInstance : MeasurableSpace W))
    (hperm0 : ∀ g2 : PermR d l → ℝ,
      @Measurable W ℝ (A.hist 0) _ (fun w => g2 (A.perm 0 w)))
    (hfac0 : ∀ (n : ℕ) (B : Fin n → Set ℝ),
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Set.Ioc 0 M) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      ∀ (H0 : W → ℝ), @Measurable W ℝ (A.hist 0) _ H0 →
      ∀ (G : (E d l → Fin n → ℕ) → ℝ),
        (∫ w, H0 w * G (fun e i => A.num w e (B i)) ∂ρ) =
          (∫ w, H0 w ∂ρ) *
            (∫ w, G (fun e i => A.num w e (B i)) ∂ρ)) :
    (∫ w, g (A.perm s w) ∂ρ) = avg d l s g := by
  rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
  · subst s
    have hzero : ∀ w, A.perm 0 w = 1 := fun w => rinc_perm_zero A hg.ord w
    calc
      (∫ w, g (A.perm 0 w) ∂ρ) = ∫ w, g 1 ∂ρ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun w => by simp only [hzero w])
      _ = g 1 := by simp
      _ = avg d l 0 g := (rinc_avg_zero d l g).symm
  · have hw := rinc_window_identity (A := A) hd hg (a := 0) (s := s)
      le_rfl hs_pos hsM (fun _ : W => (1 : ℝ)) measurable_const
      (fun w => by norm_num) g hle0 hperm0 hfac0
    have h1 : (∫ w, (1 : ℝ) * g (A.perm s w) ∂ρ) =
        ∫ w, g (A.perm s w) ∂ρ := by simp
    rw [h1] at hw
    rw [hw]
    have hfun : (fun w : W =>
        (1 : ℝ) * avg d l (s - 0) (fun τ => g (τ * A.perm 0 w))) =
        fun _ => avg d l s g := by
      funext w
      simp only [rinc_perm_zero A hg.ord w, one_mul, mul_one, sub_zero]
    rw [hfun]
    simp

end Remote
end
end

section
open Finset Filter Topology
open Remote.Data
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open scoped Classical
noncomputable section
namespace Remote

private lemma rdet_filter_split {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, q x = true → p x = true)
    (hsep : List.Pairwise (fun x y => ¬ (p x = true ∧ q x = false ∧ q y = true)) l) :
    l.filter p = l.filter q ++ l.filter (fun x => p x && !q x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (by rw [List.mem_cons]; exact Or.inr hx))
      (List.pairwise_cons.mp hsep).2
    have hrel : ∀ b ∈ l, ¬ (p a = true ∧ q a = false ∧ q b = true) := (List.pairwise_cons.mp hsep).1
    have ha_mem : a ∈ a :: l := List.mem_cons_self ..
    by_cases hq : q a = true
    · have hp : p a = true := h a ha_mem hq
      simp [hq, hp, ih']
    · have hqfalse : q a = false := by cases h : q a <;> simp_all
      by_cases hp : p a = true
      · have hqnil : l.filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb hqb
          exact (hrel b hb) ⟨hp, hqfalse, hqb⟩
        simp [hqfalse, hp, ih', hqnil]
      · simp [hqfalse, hp, ih']

private lemma rdet_ceil_bounds {x T : ℝ} {K : ℕ} (hx : 0 < x) (_hxT : x ≤ T)
    (hT : 0 < T) (hK : 0 < K) :
    0 ≤ (Nat.ceil (x * (K:ℝ) / T) : ℝ) * T / (K:ℝ) - x ∧
      (Nat.ceil (x * (K:ℝ) / T) : ℝ) * T / (K:ℝ) - x ≤ T / (K:ℝ) := by
  set c := Nat.ceil (x * (K:ℝ) / T) with hc
  have hKpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast hK
  have hpos : 0 < x * (K:ℝ) / T := by positivity
  have hcne : c ≠ 0 := by
    intro h
    rw [hc] at h
    have hle := Nat.ceil_eq_zero.mp h
    linarith
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hcne
  have hceil := (Nat.ceil_eq_iff (n := c) hcne).mp hc.symm
  have hcast : ((c - 1 : ℕ):ℝ) = (c:ℝ) - 1 := by
    rw [Nat.cast_sub hc1]; norm_num
  rw [hcast] at hceil
  have h2 : ((c:ℝ) - 1) * T < x * (K:ℝ) := (lt_div_iff₀ hT).mp hceil.1
  have h1 : x * (K:ℝ) ≤ (c:ℝ) * T := (div_le_iff₀ hT).mp hceil.2
  constructor
  · apply sub_nonneg.mpr
    rw [le_div_iff₀ hKpos]
    exact h1
  · rw [sub_le_iff_le_add, div_le_iff₀ hKpos]
    rw [add_mul, div_mul_cancel₀ T hKpos.ne']
    nlinarith [h2]

private lemma rdet_abs_lt_of_mem_Ioc {a b L U : ℝ} (ha : a ∈ Set.Ioc L U) (hb : b ∈ Set.Ioc L U) :
    |a - b| < U - L := by
  rw [Set.mem_Ioc] at ha hb
  rw [abs_lt]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

set_option maxHeartbeats 800000 in
theorem det_core {d l : ℕ} (hd : 3 ≤ d) {W : Type} (A : Data d l W) {M : ℝ}
    (ho : A.ordered M) (w : W) (s : ℝ) {T : ℝ} (hT : 0 < T) (F : Test) (hf : Remote.JL T F) :
    ∀ ε > 0, ∀ᶠ K : ℕ in atTop, ∃ (v : Finset (Fin K)) (f : Fin v.card → E d l),
      A.grid s T K w = code v f ∧
        |A.obs s F w - see F (marks T v) (readWord f (A.perm s w))| ≤ ε := by
  intro ε hε
  have hVpos : 0 < V d l := V_pos d l
  have hDpos : 0 < D d l := by
    have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact mul_pos hd0 (by exact_mod_cast hVpos)
  have hDne : D d l ≠ 0 := hDpos.ne'
  let t : ℕ → ℝ := A.t w
  let e : ℕ → E d l := A.e w
  let N : ℕ := A.N w
  have hord := ho w
  let Win : Finset ℕ := (Finset.range N).filter (fun k => s < t k ∧ t k ≤ s + T / D d l)
  let n : ℕ := Win.card
  have hncard : Win.card = n := rfl
  let wIdx : Fin n → ℕ := Win.orderEmbOfFin hncard
  have hwIdx_strict : StrictMono wIdx := (Win.orderEmbOfFin hncard).strictMono
  have hwIdx_mem : ∀ i, wIdx i ∈ Win := fun i => Win.orderEmbOfFin_mem hncard i
  have hWmem : ∀ k, k ∈ Win ↔ k < N ∧ s < t k ∧ t k ≤ s + T / D d l := by
    intro k
    simp [Win]
  have hwIdx_lt : ∀ i, wIdx i < N := fun i => ((hWmem _).mp (hwIdx_mem i)).1
  have hwIdx_ord : ∀ i, s < t (wIdx i) ∧ t (wIdx i) ≤ s + T / D d l :=
    fun i => ((hWmem _).mp (hwIdx_mem i)).2
  have hrange_wIdx : Set.range wIdx = (Win : Set ℕ) := by
    show Set.range ⇑(Win.orderEmbOfFin hncard) = (Win : Set ℕ)
    exact Finset.range_orderEmbOfFin Win hncard
  let aW : Fin n → ℝ := fun i => (t (wIdx i) - s) * D d l
  have haW_pos : ∀ i, 0 < aW i := by
    intro i
    have h1 := (hwIdx_ord i).1
    exact mul_pos (by linarith) hDpos
  have haW_le : ∀ i, aW i ≤ T := by
    intro i
    have h2 := (hwIdx_ord i).2
    have hsub : t (wIdx i) - s ≤ T / D d l := by linarith
    have h3 : (t (wIdx i) - s) * D d l ≤ (T / D d l) * D d l :=
      mul_le_mul_of_nonneg_right hsub hDpos.le
    rw [div_mul_cancel₀ T hDne] at h3
    exact h3
  have haW_strict : StrictMono aW := by
    intro i j hij
    have hlt : wIdx i < wIdx j := hwIdx_strict hij
    have htj := (hord (wIdx j) (hwIdx_lt j)).2.2 (wIdx i) hlt
    have hsub : t (wIdx i) - s < t (wIdx j) - s := by linarith
    exact mul_lt_mul_of_pos_right hsub hDpos
  have haW_mono : Monotone aW := haW_strict.monotone
  let S : Finset ℝ := insert 0 (insert T (Finset.univ.image aW))
  have hS0 : (0:ℝ) ∈ S := by simp [S]
  have hST : T ∈ S := by simp [S]
  have hSaW : ∀ i : Fin n, aW i ∈ S := by
    intro i
    show aW i ∈ insert 0 (insert T (Finset.univ.image aW))
    rw [Finset.mem_insert, Finset.mem_insert]
    exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hS_cases : ∀ x ∈ S, x = 0 ∨ x = T ∨ ∃ i : Fin n, aW i = x := by
    intro x hx
    change x ∈ insert 0 (insert T (Finset.univ.image aW)) at hx
    rw [Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact Or.inr (Or.inr ⟨i, hi⟩)
  have hlim : Tendsto (fun K : ℕ => T / (K:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop T
  have hsep : ∀ᶠ K : ℕ in atTop, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * (T / (K:ℝ)) ≤ |x - y| := by
    have h1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ᶠ K : ℕ in atTop, 2 * (T / (K:ℝ)) ≤ |x - y| := by
      intro x hx y hy hxy
      have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      have hev : ∀ᶠ K : ℕ in atTop, T / (K:ℝ) < |x - y| / 2 :=
        hlim.eventually (gt_mem_nhds (half_pos hpos))
      filter_upwards [hev] with K hK
      linarith
    rw [Finset.eventually_all S]
    intro x hx
    rw [Finset.eventually_all S]
    intro y hy
    by_cases hxy : x = y
    · simp [hxy]
    · exact (h1 x hx y hy hxy).mono (fun K hK _ => hK)
  filter_upwards [eventually_gt_atTop (0:ℕ), hlim.eventually (gt_mem_nhds hε), hsep] with K hKpos hKeps hsepK
  have hKR : (0:ℝ) < (K:ℝ) := by exact_mod_cast hKpos
  have hKne : (K:ℝ) ≠ 0 := hKR.ne'
  let cf : ℝ → ℕ := fun x => Nat.ceil (x * (K:ℝ) / T)
  let mark : ℝ → ℝ := fun x => (cf x : ℝ) * T / (K:ℝ)
  let g : ℝ → ℝ := fun x => mark x - x
  have hmark0 : mark 0 = 0 := by
    show (cf 0 : ℝ) * T / (K:ℝ) = 0
    have hcf0 : cf 0 = 0 := by
      show Nat.ceil (0 * (K:ℝ) / T) = 0
      rw [zero_mul, zero_div, Nat.ceil_zero]
    rw [hcf0]; norm_num
  have hcfT : cf T = K := by
    show Nat.ceil (T * (K:ℝ) / T) = K
    have h1 : T * (K:ℝ) / T = (K:ℝ) := by field_simp
    rw [h1, Nat.ceil_natCast]
  have hmarkT : mark T = T := by
    show (cf T : ℝ) * T / (K:ℝ) = T
    rw [hcfT, mul_comm (K:ℝ) T, mul_div_assoc, div_self hKne, mul_one]
  have hcf_le : ∀ x : ℝ, 0 ≤ x → x ≤ T → cf x ≤ K := by
    intro x hx0 hxT
    show Nat.ceil (x * (K:ℝ) / T) ≤ K
    rw [Nat.ceil_le, div_le_iff₀ hT]
    have h1 : x * (K:ℝ) ≤ T * (K:ℝ) := mul_le_mul_of_nonneg_right hxT hKR.le
    simpa [mul_comm] using h1
  have hg_bounds : ∀ x ∈ S, 0 ≤ g x ∧ g x ≤ T / (K:ℝ) := by
    intro x hx
    rcases hS_cases x hx with h0 | hT' | ⟨i, hi⟩
    · rw [h0]
      have hg0 : g 0 = 0 := by
        show mark 0 - 0 = 0
        rw [hmark0]; norm_num
      rw [hg0]
      exact ⟨le_rfl, (div_pos hT hKR).le⟩
    · rw [hT']
      have hgT : g T = 0 := by
        show mark T - T = 0
        rw [hmarkT]; norm_num
      rw [hgT]
      exact ⟨le_rfl, (div_pos hT hKR).le⟩
    · rw [← hi]
      exact rdet_ceil_bounds (x := aW i) (T := T) (K := K) (haW_pos i) (haW_le i) hT hKpos
  have hg_eps : ∀ i : {x : ℝ // x ∈ S}, |g (i:ℝ)| ≤ ε := by
    intro i
    have hb := hg_bounds (i:ℝ) i.2
    rw [abs_of_nonneg hb.1]
    linarith [hb.2, hKeps]
  have hg_lip : ∀ i j : {x : ℝ // x ∈ S}, |g (i:ℝ) - g (j:ℝ)| ≤ 1 / 2 * |(i:ℝ) - (j:ℝ)| := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i:ℝ) ≠ (j:ℝ) := fun h => hij (Subtype.ext h)
      have hsp := hsepK (i:ℝ) i.2 (j:ℝ) j.2 hne
      have hi := hg_bounds (i:ℝ) i.2
      have hj := hg_bounds (j:ℝ) j.2
      have habs : |g (i:ℝ) - g (j:ℝ)| ≤ T / (K:ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
      linarith
  obtain ⟨phi, hphi_close, hphi_fix⟩ := Win490.thOrder hε
    (fun i : {x : ℝ // x ∈ S} => (i:ℝ))
    (fun i : {x : ℝ // x ∈ S} => g (i:ℝ))
    Subtype.val_injective hg_eps hg_lip
  have hphiS : ∀ x ∈ S, phi x = mark x := by
    intro x hx
    have hfix : phi x = x + g x := hphi_fix ⟨x, hx⟩
    have hgval : g x = mark x - x := rfl
    rw [hgval] at hfix
    rw [hfix]; ring
  have hphi0 : phi 0 = 0 := by rw [hphiS 0 hS0, hmark0]
  have hphiT : phi T = T := by rw [hphiS T hST, hmarkT]
  let slotOf : ℝ → ℕ := fun x => cf x - 1
  have hslot_iff : ∀ (a : ℝ) (j : Fin K), 0 < a → a ≤ T →
      (slotOf a = j.val ↔ a ∈ Set.Ioc ((j.val:ℝ) * T / (K:ℝ)) (((j.val+1:ℕ):ℝ) * T / (K:ℝ))) := by
    intro a j ha0 haT
    constructor
    · intro hsl
      have hcne : cf a ≠ 0 := by
        intro h0
        have hle : a * (K:ℝ) / T ≤ 0 := Nat.ceil_eq_zero.mp h0
        have hpos : 0 < a * (K:ℝ) / T := by positivity
        linarith
      have hcfa : cf a = j.val + 1 := by
        have h : cf a - 1 = j.val := hsl
        omega
      have hceil := (Nat.ceil_eq_iff (a := a * (K:ℝ) / T) (n := cf a) hcne).mp rfl
      rw [hcfa] at hceil
      simp only [Nat.add_sub_cancel] at hceil
      rw [Set.mem_Ioc]
      constructor
      · have h1 : (j.val:ℝ) * T < a * (K:ℝ) := (lt_div_iff₀ hT).mp hceil.1
        rw [div_lt_iff₀ hKR]
        exact h1
      · have h2 : a * (K:ℝ) ≤ ((j.val+1:ℕ):ℝ) * T := (div_le_iff₀ hT).mp hceil.2
        rw [le_div_iff₀ hKR]
        exact h2
    · intro hmem
      rw [Set.mem_Ioc] at hmem
      have hlt : (j.val:ℝ) < a * (K:ℝ) / T := by
        have h1 : (j.val:ℝ) * T < a * (K:ℝ) := (div_lt_iff₀ hKR).mp hmem.1
        rw [lt_div_iff₀ hT]
        exact h1
      have hle : a * (K:ℝ) / T ≤ ((j.val+1:ℕ):ℝ) := by
        have h2 : a * (K:ℝ) ≤ ((j.val+1:ℕ):ℝ) * T := (le_div_iff₀ hKR).mp hmem.2
        rw [div_le_iff₀ hT]
        exact h2
      have hceil : Nat.ceil (a * (K:ℝ) / T) = j.val + 1 := by
        rw [Nat.ceil_eq_iff (a := a * (K:ℝ) / T) (n := j.val + 1) (by omega)]
        constructor
        · simpa using hlt
        · simpa using hle
      show cf a - 1 = j.val
      show Nat.ceil (a * (K:ℝ) / T) - 1 = j.val
      omega
  let sl : Fin n → Fin K := fun i => ⟨slotOf (aW i), by
    show cf (aW i) - 1 < K
    have h1 := hcf_le (aW i) (haW_pos i).le (haW_le i)
    omega⟩
  have hsl_strict : StrictMono sl := by
    intro i j hij
    have hlt : aW i < aW j := haW_strict hij
    have hi0 := haW_pos i
    have hj0 := haW_pos j
    have hiT := haW_le i
    have hjT := haW_le j
    have hmem_i := (hslot_iff (aW i) (sl i) hi0 hiT).mp rfl
    have hmem_j := (hslot_iff (aW j) (sl j) hj0 hjT).mp rfl
    by_contra hcon
    have hle : (sl j).val ≤ (sl i).val := Fin.le_def.mp (not_lt.mp hcon)
    by_cases hltv : (sl j).val < (sl i).val
    · exfalso
      have hsucc : (sl j).val + 1 ≤ (sl i).val := hltv
      have hle' : (((sl j).val + 1 : ℕ):ℝ) ≤ ((sl i).val:ℝ) := by exact_mod_cast hsucc
      have hmul : (((sl j).val + 1 : ℕ):ℝ) * T / (K:ℝ) ≤ ((sl i).val:ℝ) * T / (K:ℝ) := by
        have hc := mul_le_mul_of_nonneg_right hle' (div_pos hT hKR).le
        simpa only [mul_div_assoc] using hc
      have hlt2 : aW j < aW i := by
        calc aW j ≤ (((sl j).val + 1 : ℕ):ℝ) * T / (K:ℝ) := hmem_j.2
          _ ≤ ((sl i).val:ℝ) * T / (K:ℝ) := hmul
          _ < aW i := hmem_i.1
      linarith
    · have heq : (sl j).val = (sl i).val := by omega
      have heqsl : sl j = sl i := Fin.ext heq
      have hmemj' : aW j ∈ Set.Ioc (((sl i).val:ℝ) * T / (K:ℝ)) ((((sl i).val+1:ℕ):ℝ) * T / (K:ℝ)) := by
        rw [← heqsl]
        exact hmem_j
      have habs := rdet_abs_lt_of_mem_Ioc hmem_i hmemj'
      have hdiff : ((((sl i).val+1:ℕ):ℝ) * T / (K:ℝ)) - (((sl i).val:ℝ) * T / (K:ℝ)) = T / (K:ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hdiff] at habs
      have hsp := hsepK (aW i) (hSaW i) (aW j) (hSaW j) (ne_of_lt hlt)
      have hpos := div_pos hT hKR
      linarith
  let v : Finset (Fin K) := Finset.univ.image sl
  have hsl_inj : Function.Injective sl := hsl_strict.injective
  have hvn : v.card = n := by
    show (Finset.univ.image sl).card = n
    rw [Finset.card_image_of_injective _ hsl_inj, Finset.card_univ, Fintype.card_fin]
  have hcast_id : ∀ i : Fin n, Fin.cast hvn (Fin.cast hvn.symm i) = i := by
    intro i
    apply Fin.ext
    simp
  have horderEmb : ⇑(v.orderEmbOfFin rfl) = fun i : Fin v.card => sl (Fin.cast hvn i) := by
    symm
    apply Finset.orderEmbOfFin_unique rfl
    · intro i
      show sl (Fin.cast hvn i) ∈ Finset.univ.image sl
      exact Finset.mem_image.mpr ⟨Fin.cast hvn i, Finset.mem_univ _, rfl⟩
    · exact hsl_strict.comp (Fin.cast_strictMono hvn)
  let f : Fin v.card → E d l := fun i => e (wIdx (Fin.cast hvn i))
  have hslot_mem_iff : ∀ (i : Fin n) (j : Fin K),
      t (wIdx i) ∈ slot (d:=d) (l:=l) s T j ↔ sl i = j := by
    intro i j
    constructor
    · intro hmem
      apply Fin.ext
      show slotOf (aW i) = j.val
      apply (hslot_iff (aW i) j (haW_pos i) (haW_le i)).mpr
      unfold slot at hmem
      rw [Set.mem_Ioc] at hmem ⊢
      constructor
      · have h1 : ((j.val:ℝ)*T/(K:ℝ))/D d l < t (wIdx i) - s := by linarith [hmem.1]
        exact (div_lt_iff₀ hDpos).mp h1
      · have h2 : t (wIdx i) - s ≤ (((j.val+1:ℕ):ℝ)*T/(K:ℝ))/D d l := by linarith [hmem.2]
        exact (le_div_iff₀ hDpos).mp h2
    · intro hsl
      unfold slot
      rw [Set.mem_Ioc]
      have hval : slotOf (aW i) = j.val := congrArg Fin.val hsl
      have hmem := (hslot_iff (aW i) j (haW_pos i) (haW_le i)).mp hval
      rw [Set.mem_Ioc] at hmem
      constructor
      · have h1 : ((j.val:ℝ)*T/(K:ℝ))/D d l < t (wIdx i) - s := (div_lt_iff₀ hDpos).mpr hmem.1
        linarith [h1]
      · have h2 : t (wIdx i) - s ≤ (((j.val+1:ℕ):ℝ)*T/(K:ℝ))/D d l := (le_div_iff₀ hDpos).mpr hmem.2
        linarith [h2]
  have hgrid : A.grid s T K w = code v f := by
    funext u j
    let Afin : Finset ℕ := (Finset.range N).filter (fun k => e k = u ∧ t k ∈ slot (d:=d) (l:=l) s T j)
    let Bfin : Finset (Fin v.card) := Finset.univ.filter (fun i => v.orderEmbOfFin rfl i = j ∧ f i = u)
    have hA : A.grid s T K w u j = Afin.card := rfl
    have hB : code v f u j = Bfin.card := rfl
    have hcard : Afin.card = Bfin.card := by
      symm
      refine Finset.card_bij (fun (i : Fin v.card) (_ : i ∈ Bfin) => wIdx (Fin.cast hvn i)) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨_, hord, hfu⟩ := hi
        show wIdx (Fin.cast hvn i) ∈ Afin
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (hwIdx_lt (Fin.cast hvn i)), ?_, ?_⟩
        · show e (wIdx (Fin.cast hvn i)) = u
          have : f i = e (wIdx (Fin.cast hvn i)) := rfl
          rw [← this]
          exact hfu
        · have h2 : (v.orderEmbOfFin rfl) i = sl (Fin.cast hvn i) := congrFun horderEmb i
          rw [h2] at hord
          exact (hslot_mem_iff (Fin.cast hvn i) j).mpr hord
      · intro i1 hi1 i2 hi2 heq
        have h1 : Fin.cast hvn i1 = Fin.cast hvn i2 := hwIdx_strict.injective heq
        exact (Fin.cast_inj hvn).mp h1
      · intro b hb
        rw [Finset.mem_filter] at hb
        obtain ⟨hbN, hbe, hbslot⟩ := hb
        have hbN' : b < N := Finset.mem_range.mp hbN
        unfold slot at hbslot
        rw [Set.mem_Ioc] at hbslot
        have hb_lt : s < t b := by
          have hlow : 0 ≤ ((j.val:ℝ)*T/(K:ℝ))/D d l := by positivity
          linarith [hbslot.1]
        have hstep_le : (((j.val+1:ℕ):ℝ)*T/(K:ℝ))/D d l ≤ T/D d l := by
          have hjK : (((j.val+1:ℕ):ℝ)) ≤ (K:ℝ) := by
            exact_mod_cast (by omega : j.val + 1 ≤ K)
          have h1 : (((j.val+1:ℕ):ℝ)*T/(K:ℝ)) ≤ T := by
            have h2 : (K:ℝ)*(T/(K:ℝ)) = T := by
              field_simp
            have h3 := mul_le_mul_of_nonneg_right hjK (div_pos hT hKR).le
            simpa only [mul_div_assoc, h2] using h3
          have h4 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hDpos.le)
          simpa [div_eq_mul_inv] using h4
        have hb_le : t b ≤ s + T/D d l := by linarith [hbslot.2, hstep_le]
        have hbwin : b ∈ Win := (hWmem b).mpr ⟨hbN', hb_lt, hb_le⟩
        have hrange : b ∈ Set.range wIdx := by
          rw [hrange_wIdx]
          exact hbwin
        obtain ⟨i0, hi0⟩ := hrange
        refine ⟨Fin.cast hvn.symm i0, ?_, ?_⟩
        · show Fin.cast hvn.symm i0 ∈ Bfin
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · have hord : (v.orderEmbOfFin rfl) (Fin.cast hvn.symm i0) = j := by
              rw [congrFun horderEmb (Fin.cast hvn.symm i0)]
              show sl (Fin.cast hvn (Fin.cast hvn.symm i0)) = j
              rw [hcast_id i0]
              have hmemw : t (wIdx i0) ∈ slot (d:=d) (l:=l) s T j := by
                rw [hi0]; exact hbslot
              exact (hslot_mem_iff i0 j).mp hmemw
            exact hord
          · show f (Fin.cast hvn.symm i0) = u
            show e (wIdx (Fin.cast hvn (Fin.cast hvn.symm i0))) = u
            rw [hcast_id i0, hi0]
            exact hbe
        · show wIdx (Fin.cast hvn (Fin.cast hvn.symm i0)) = b
          rw [hcast_id i0, hi0]
    rw [hA, hB, hcard]
  refine ⟨v, f, hgrid, ?_⟩
  have hcf_pos : ∀ x : ℝ, 0 < x → 0 < cf x := by
    intro x hx0
    by_contra h
    have hz : cf x = 0 := by omega
    have hle : x * (K:ℝ) / T ≤ 0 := Nat.ceil_eq_zero.mp hz
    have hpos : 0 < x * (K:ℝ) / T := by positivity
    linarith
  let bv : Fin v.card → ℝ := fun i => aW (Fin.cast hvn i)
  have hbv_mono : Monotone bv := by
    intro i j hij
    exact haW_mono ((Fin.cast_strictMono hvn).monotone hij)
  have hbv_mem : ∀ i : Fin v.card, bv i ∈ S := fun i => hSaW (Fin.cast hvn i)
  have hmark_bv : ∀ i : Fin v.card, marks T v i = mark (bv i) := by
    intro i
    have h1 : (v.orderEmbOfFin rfl) i = sl (Fin.cast hvn i) := congrFun horderEmb i
    have hval : ((v.orderEmbOfFin rfl) i).val = slotOf (bv i) := by
      rw [h1]
    have hcfpos : 0 < cf (bv i) := hcf_pos (bv i) (haW_pos (Fin.cast hvn i))
    have hidx : ((v.orderEmbOfFin rfl) i).val + 1 = cf (bv i) := by
      rw [hval]
      show slotOf (bv i) + 1 = cf (bv i)
      show cf (bv i) - 1 + 1 = cf (bv i)
      omega
    show ((((v.orderEmbOfFin rfl) i).val + 1 : ℕ) : ℝ) * T / (K : ℝ) = (cf (bv i) : ℝ) * T / (K : ℝ)
    rw [hidx]
  let z : List SeqR := readWord f (A.perm s w)
  let q : ℝ → SeqR := fun r => (z[(Finset.univ.filter (fun i : Fin v.card => marks T v i ≤ r)).card]?).getD 0
  have hq_eq : ∀ r ∈ Set.Icc (0:ℝ) T, q (phi r) = A.now (s + r / D d l) w := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hrT : r ≤ T := hr.2
    let sx : ℝ := s + r / D d l
    have hsx_ge : s ≤ sx := by
      have h1 : 0 ≤ r / D d l := div_nonneg hr0 hDpos.le
      show s ≤ s + r / D d l
      linarith
    have hsx_le : sx ≤ s + T / D d l := by
      have h1 : r / D d l ≤ T / D d l := div_le_div_of_nonneg_right hrT hDpos.le
      show s + r / D d l ≤ s + T / D d l
      linarith
    let c : ℕ := (Finset.univ.filter (fun i : Fin v.card => bv i ≤ r)).card
    have hc_le : c ≤ v.card := by
      show (Finset.univ.filter (fun i : Fin v.card => bv i ≤ r)).card ≤ v.card
      calc (Finset.univ.filter (fun i : Fin v.card => bv i ≤ r)).card
          ≤ (Finset.univ : Finset (Fin v.card)).card := Finset.card_filter_le _ _
        _ = v.card := by rw [Finset.card_univ, Fintype.card_fin]
    let p : ℕ → Bool := fun j => decide (t j ≤ sx)
    let qq : ℕ → Bool := fun j => decide (t j ≤ s)
    let newp : ℕ → Bool := fun j => p j && !qq j
    have hpair : List.Pairwise (fun x y => ¬ (p x = true ∧ qq x = false ∧ qq y = true)) (List.range N) := by
      apply List.Pairwise.imp_of_mem (l := List.range N) (R := (· < ·))
        (S := fun x y => ¬ (p x = true ∧ qq x = false ∧ qq y = true))
      · intro a b ha hb hab hcon
        have haN : a < N := List.mem_range.mp ha
        have hbN : b < N := List.mem_range.mp hb
        obtain ⟨hpa, hqa, hqb⟩ := hcon
        have hpa' : t a ≤ sx := of_decide_eq_true hpa
        have hqa' : ¬ (t a ≤ s) := of_decide_eq_false hqa
        have hqb' : t b ≤ s := of_decide_eq_true hqb
        have hlt : t a < t b := (hord b hbN).2.2 a hab
        linarith
      · exact List.pairwise_lt_range (n := N)
    have hsubset : ∀ x ∈ List.range N, qq x = true → p x = true := by
      intro x _ hx
      have hx' : t x ≤ s := of_decide_eq_true hx
      have hsx' : t x ≤ sx := le_trans hx' hsx_ge
      exact decide_eq_true_iff.mpr hsx'
    have hsplit := rdet_filter_split (List.range N) p qq hsubset hpair
    let L1 : List ℕ := (List.range N).filter newp
    let L2 : List (Fin n) := (List.finRange n).filter (fun k => decide (aW k ≤ r))
    let L4 : List (Fin v.card) := (List.finRange v.card).filter (fun i => decide (bv i ≤ r))
    let L3 : List (Fin v.card) := (List.finRange v.card).take c
    have hL1_sorted : L1.SortedLT := by
      apply List.sortedLT_iff_pairwise.mpr
      exact List.Pairwise.filter newp (List.pairwise_lt_range (n := N))
    have hL2_sorted : L2.SortedLT := by
      apply List.sortedLT_iff_pairwise.mpr
      exact List.Pairwise.filter (fun k : Fin n => decide (aW k ≤ r)) (List.pairwise_lt_finRange (n := n))
    have hL4_sorted : L4.SortedLT := by
      apply List.sortedLT_iff_pairwise.mpr
      exact List.Pairwise.filter (fun i : Fin v.card => decide (bv i ≤ r)) (List.pairwise_lt_finRange (n := v.card))
    have hmem_L2 : ∀ k : Fin n, k ∈ L2 ↔ aW k ≤ r := by
      intro k
      rw [List.mem_filter]
      constructor
      · intro h; exact of_decide_eq_true h.2
      · intro h; exact ⟨List.mem_finRange k, decide_eq_true_iff.mpr h⟩
    have hmem_L4 : ∀ i : Fin v.card, i ∈ L4 ↔ bv i ≤ r := by
      intro i
      rw [List.mem_filter]
      constructor
      · intro h; exact of_decide_eq_true h.2
      · intro h; exact ⟨List.mem_finRange i, decide_eq_true_iff.mpr h⟩
    have hmem_L1 : ∀ j : ℕ, j ∈ L1 ↔ ∃ k : Fin n, wIdx k = j ∧ aW k ≤ r := by
      intro j
      constructor
      · intro hj
        rw [List.mem_filter] at hj
        obtain ⟨hjrange, hjnew⟩ := hj
        rw [List.mem_range] at hjrange
        simp only [newp, Bool.and_eq_true, Bool.not_eq_true'] at hjnew
        obtain ⟨hpj, hqj⟩ := hjnew
        have hpj' : t j ≤ sx := of_decide_eq_true hpj
        have hqj' : s < t j := not_le.mp (of_decide_eq_false hqj)
        have hjwin : j ∈ Win := by
          rw [hWmem]
          exact ⟨hjrange, hqj', le_trans hpj' hsx_le⟩
        have hrange : j ∈ Set.range wIdx := by
          rw [hrange_wIdx]; exact hjwin
        obtain ⟨k, hk⟩ := hrange
        refine ⟨k, hk, ?_⟩
        have h1 : t (wIdx k) - s ≤ r / D d l := by
          rw [hk]
          have h2 : t j ≤ s + r / D d l := hpj'
          linarith
        have h2 : (t (wIdx k) - s) * D d l ≤ (r / D d l) * D d l :=
          mul_le_mul_of_nonneg_right h1 hDpos.le
        rw [div_mul_cancel₀ r hDne] at h2
        show aW k ≤ r
        exact h2
      · rintro ⟨k, hk, hle⟩
        rw [List.mem_filter]
        refine ⟨List.mem_range.mpr ?_, ?_⟩
        · rw [← hk]; exact hwIdx_lt k
        · have ht_gt : s < t (wIdx k) := (hwIdx_ord k).1
          have h1 : t (wIdx k) - s ≤ r / D d l := by
            apply (le_div_iff₀ hDpos).mpr
            show (t (wIdx k) - s) * D d l ≤ r
            exact hle
          have ht_le : t (wIdx k) ≤ sx := by
            show t (wIdx k) ≤ s + r / D d l
            linarith
          have hp : p (wIdx k) = true := decide_eq_true_iff.mpr ht_le
          have hq : qq (wIdx k) = false := by
            exact decide_eq_false_iff_not.mpr (not_le.mpr ht_gt)
          show newp j = true
          rw [← hk]
          show (p (wIdx k) && !qq (wIdx k)) = true
          rw [hp, hq]; rfl
    have hL1 : L1 = L2.map wIdx := by
      apply List.SortedLT.eq_of_mem_iff hL1_sorted
      · exact (StrictMono.sortedLT_listMap hwIdx_strict).mpr hL2_sorted
      · intro j
        rw [hmem_L1 j, List.mem_map]
        constructor
        · rintro ⟨k, hk, hle⟩
          exact ⟨k, (hmem_L2 k).mpr hle, hk⟩
        · rintro ⟨k, hk, hkw⟩
          exact ⟨k, hkw, (hmem_L2 k).mp hk⟩
    have hL2 : L2 = L4.map (Fin.cast hvn) := by
      apply List.SortedLT.eq_of_mem_iff hL2_sorted
      · exact (StrictMono.sortedLT_listMap (Fin.cast_strictMono hvn)).mpr hL4_sorted
      · intro k
        rw [List.mem_map]
        constructor
        · intro hk
          have hle : aW k ≤ r := (hmem_L2 k).mp hk
          refine ⟨Fin.cast hvn.symm k, ?_, ?_⟩
          · rw [hmem_L4]
            show bv (Fin.cast hvn.symm k) ≤ r
            show aW (Fin.cast hvn (Fin.cast hvn.symm k)) ≤ r
            rw [hcast_id k]; exact hle
          · exact hcast_id k
        · rintro ⟨i, hi, hik⟩
          have hle : bv i ≤ r := (hmem_L4 i).mp hi
          have hle' : aW (Fin.cast hvn i) ≤ r := hle
          have h2 : aW k ≤ r := by
            rw [← hik]; exact hle'
          exact (hmem_L2 k).mpr h2
    have hL4b : L4 = L2.map (Fin.cast hvn.symm) := by
      have h := congrArg (List.map (Fin.cast hvn.symm)) hL2
      rw [List.map_map] at h
      have hcomp : (fun i : Fin v.card => Fin.cast hvn.symm (Fin.cast hvn i)) = id := by
        funext i; apply Fin.ext; simp
      simp only [Function.comp_def] at h
      rw [hcomp] at h
      simpa using h.symm
    have hL3_sorted : L3.SortedLT := by
      apply List.sortedLT_iff_pairwise.mpr
      exact List.Pairwise.sublist (List.take_sublist c (List.finRange v.card)) (List.pairwise_lt_finRange (n := v.card))
    have hmem_L3 : ∀ i : Fin v.card, i ∈ L3 ↔ i.val < c := by
      intro i
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨j, hj, hji⟩
        have hjc : j < c := lt_of_lt_of_le hj (min_le_left _ _)
        have hjlen : j < (List.finRange v.card).length := lt_of_lt_of_le hj (min_le_right _ _)
        have hval : i.val = j := by
          rw [← hji, List.getElem_finRange (h := hjlen)]
          simp
        omega
      · intro hiv
        refine ⟨i.val, ?_, ?_⟩
        · have hlen : (List.finRange v.card).length = v.card := List.length_finRange
          rw [min_eq_left (by omega : c ≤ (List.finRange v.card).length)]
          exact hiv
        · rw [List.getElem_finRange (h := by rw [List.length_finRange]; exact i.isLt)]
          apply Fin.ext
          simp
    have hL3_eq : L3 = L4 := by
      apply List.SortedLT.eq_of_mem_iff hL3_sorted hL4_sorted
      intro i
      rw [hmem_L3 i, hmem_L4 i]
      change i.val < (Finset.univ.filter (fun i : Fin v.card => bv i ≤ r)).card ↔ bv i ≤ r
      exact Tuple.lt_card_le_iff_apply_le_of_monotone (f := bv) (a := r) (j := i) hbv_mono
    let g : ℕ → PermR d l := fun j => step d l (e j)
    let stepf : Fin v.card → PermR d l := fun i => step d l (f i)
    have hlists : ((List.range N).filter newp).map g = ((List.finRange v.card).take c).map stepf := by
      change L1.map g = L3.map stepf
      have h1 : L1.map g = (L2.map wIdx).map g := by rw [hL1]
      have h2 : (L2.map wIdx).map g = L2.map (fun k => step d l (e (wIdx k))) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k _
        rfl
      have h34 : L2.map (fun k : Fin n => step d l (e (wIdx k))) = (L2.map (Fin.cast hvn.symm)).map stepf := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k _
        show step d l (e (wIdx k)) = stepf (Fin.cast hvn.symm k)
        show step d l (e (wIdx k)) = step d l (f (Fin.cast hvn.symm k))
        show step d l (e (wIdx k)) = step d l (e (wIdx (Fin.cast hvn (Fin.cast hvn.symm k))))
        rw [hcast_id k]
      calc L1.map g = (L2.map wIdx).map g := h1
        _ = L2.map (fun k => step d l (e (wIdx k))) := h2
        _ = (L2.map (Fin.cast hvn.symm)).map stepf := h34
        _ = L3.map stepf := by rw [← hL4b, ← hL3_eq]
    have hperm_sx : A.perm sx w = ((((List.finRange v.card).take c).map stepf).reverse.prod) * (A.perm s w) := by
      show (((List.range N).filter p).map g).reverse.prod =
        ((((List.finRange v.card).take c).map stepf).reverse.prod) *
          (((List.range N).filter qq).map g).reverse.prod
      rw [hsplit, List.map_append, List.reverse_append, List.prod_append, hlists]
    let Fz : Fin (v.card + 1) → SeqR := fun j =>
      ranks d l (((((List.finRange v.card).take j.val).map (fun i => step d l (f i))).reverse.prod) * (A.perm s w))
    have hz_some : z[c]? = some (A.now sx w) := by
      have hclt : c < v.card + 1 := by omega
      have hzlist : z = List.ofFn Fz := by
        simp [z, readWord, Fz]
      rw [hzlist, List.getElem?_ofFn, dite_eq_left hclt]
      apply congrArg some
      show Fz ⟨c, hclt⟩ = A.now sx w
      show ranks d l (((((List.finRange v.card).take c).map (fun i => step d l (f i))).reverse.prod) * (A.perm s w)) = A.now sx w
      show ranks d l (((((List.finRange v.card).take c).map (fun i => step d l (f i))).reverse.prod) * (A.perm s w)) = ranks d l (A.perm sx w)
      rw [hperm_sx]
    have hidx : (Finset.univ.filter (fun i : Fin v.card => marks T v i ≤ phi r)).card = c := by
      show (Finset.univ.filter (fun i : Fin v.card => marks T v i ≤ phi r)).card =
        (Finset.univ.filter (fun i : Fin v.card => bv i ≤ r)).card
      congr 1
      apply Finset.filter_congr
      intro i _
      constructor
      · intro hle
        have h1 : phi (bv i) ≤ phi r := by
          have hm : marks T v i = phi (bv i) := by
            rw [hmark_bv i, hphiS (bv i) (hbv_mem i)]
          rwa [hm] at hle
        exact (OrderIso.le_iff_le phi).mp h1
      · intro hle
        have h1 : phi (bv i) ≤ phi r := (OrderIso.le_iff_le phi).mpr hle
        have hm : marks T v i = phi (bv i) := by
          rw [hmark_bv i, hphiS (bv i) (hbv_mem i)]
        rwa [hm]
    show (z[(Finset.univ.filter (fun i : Fin v.card => marks T v i ≤ phi r)).card]?).getD 0 = A.now (s + r / D d l) w
    rw [hidx]
    show (z[c]?).getD 0 = A.now sx w
    rw [hz_some]
    rfl
  let pfun : ℝ → SeqR := fun r => A.now (s + r / D d l) w
  have hmain : |F pfun - F q| ≤ ε := by
    apply hf.2 pfun q phi ε hε.le hphi0 hphiT
    intro r hr
    constructor
    · exact hphi_close r
    · intro i
      have h := hq_eq r hr
      show |pfun r i - q (phi r) i| ≤ ε
      have hzero : pfun r i - q (phi r) i = 0 := by
        show A.now (s + r / D d l) w i - q (phi r) i = 0
        rw [h]; ring
      rw [hzero, abs_zero]
      exact hε.le
  show |A.obs s F w - see F (marks T v) (readWord f (A.perm s w))| ≤ ε
  have hobs : A.obs s F w = F pfun := rfl
  have hsee : see F (marks T v) (readWord f (A.perm s w)) = F q := rfl
  rw [hobs, hsee]
  exact hmain

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote


variable {d l : ℕ} {W : Type} {M : ℝ} {s T : ℝ} {F : Test}

lemma measured_window (hd : 3 ≤ d) (A : Data d l W) (ho : A.ordered M)
    (hT : 0 < T) (hmesh : MeshLimit A s T F) :
    @Measurable W ℝ (A.hist (s + T / D d l)) _ (A.obs s F) := by
  let _ : MeasurableSpace W := A.hist (s + T / D d l)
  have hst : s ≤ s + T / D d l := le_add_of_nonneg_right (div_nonneg hT.le (rate_pos hd _).le)
  have hm (K) : Measurable (mesh A s T F K) := by
    refine mesh_meas ?_ (fun g => (perm_meas A ho (by omega) s g).mono
      (hist_mono A ho hst) le_rfl)
    refine Measurable.of_eval fun u => Measurable.of_eval fun i => ?_
    have hk : 0 < K := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have he : (((i.val+1:ℕ):ℝ)*T/K)/D d l ≤ T/D d l := by
      apply div_le_div_of_nonneg_right _ (rate_pos hd _).le
      apply (div_le_iff₀ (by positivity : 0 < (K:ℝ))).mpr
      rw [mul_comm T]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hT.le
    exact num_Ioc_meas A ho (s + T / D d l) _ _ (add_le_add_right he s) u
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hmesh)

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

private lemma hist_future_factor {W : Type} [MeasurableSpace W] {ρ : Measure W}
    [IsProbabilityMeasure ρ] {d l : ℕ} {A : Data d l W} {M a : ℝ}
    (hg : A.Good ρ M) (ha : 0 ≤ a) (haM : a ≤ M) (n : ℕ)
    (B : Fin n → Set ℝ)
    (hm : ∀ j, MeasurableSet (B j) ∧ B j ⊆ Set.Ioc a M)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (H : W → ℝ) (hH : @Measurable W ℝ (A.hist a) inferInstance H)
    (G : (E d l → Fin n → ℕ) → ℝ) :
    ∫ w, H w * G (fun u j => A.num w u (B j)) ∂ρ =
      (∫ w, H w ∂ρ) * (∫ w, G (fun u j => A.num w u (B j)) ∂ρ) :=
  indep_integral_factor hg ha haM n B hm hd H hH G (measurable_of_countable G)

theorem makeTimed {d l : ℕ} {W : Type} [MeasurableSpace W]
    {ρ : Measure W} [IsProbabilityMeasure ρ] {M : ℝ} (hd : 3 ≤ d)
    (A : Data d l W) (hg : A.Good ρ M) : Timed ρ A M := by
  have hd0 : 0 < d := by omega
  have he := hist_le A hg
  have hp := perm_meas A hg.ord hd0
  have hmesh (s T : ℝ) (F : Test) (hT : 0 < T) (hf : JL T F) : MeshLimit A s T F :=
    mesh_limit A s T F (fun w => det_core hd A hg.ord w s hT F hf)
  refine ⟨⟨he,hp,?_,?_⟩,hg,hist_mono A hg.ord,now_meas A hd0 hg,?_,hmesh,?_⟩
  · intro t ht hM g
    exact rinc_integral_perm A hd hg ht hM g (he 0) (hp 0)
      (hist_future_factor hg le_rfl (ht.trans hM))
  · intro a s ha has hs H hH g
    exact rinc_window_identity A hd hg ha has hs H hH.1 hH.2 g (he a) (hp a)
      (hist_future_factor hg ha (has.le.trans hs))
  · intro s T F hT hf
    exact measured_window hd A hg.ord hT (hmesh s T F hT hf)
  intro s T K hs hT hK hM
  have hsM := (le_add_of_nonneg_right (div_nonneg hT.le (rate_pos hd l).le)).trans hM
  exact hist_future_factor hg hs hsM K (Data.slot (d:=d) (l:=l) s T)
    (fun i => ⟨measurableSet_Ioc,Data.slot_subset_Ioc_s hd hs hT hK hM i⟩)
    (fun _ _ hij => Data.slot_disjoint hd hT hK hij)

end Remote
end
end
