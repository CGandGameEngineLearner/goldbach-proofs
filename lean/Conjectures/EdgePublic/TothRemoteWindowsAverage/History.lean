import Mathlib
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Limits
import Conjectures.EdgePublic.TothParameterContinuityModuli

/-! ## Counting histories and the independence of future clock tables -/

section
/-! Selected clock decoding and partition lemmas from Ushuaia05, TothLocalClockIndependence,
    https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3731d9feedb049ff5c842b80e939107938245aed
    SPDX-License-Identifier: Apache-2.0. We use the common slice identity already
    supplied by TothParameterContinuityModuli and omit the unrelated results. -/

namespace Usha409

open TothCapstone MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open scoped Classical

noncomputable def slot (β : ℝ) (K : ℕ) (i : Fin K) : Set ℝ :=
  Set.Ioc ((i.val:ℝ)*β/K) (((i.val+1 : ℕ):ℝ)*β/K)

def position {d l : ℕ} (K : ℕ) (j : Fin (nS d (l+3) K)) : Fin K :=
  ⟨j.val / nE d (l+3), Nat.div_lt_of_lt_mul (j.isLt.trans_eq (mul_comm _ _))⟩

noncomputable def records {d l : ℕ} (N : ℕ) (e : ℕ → E d l) (t : ℕ → ℝ) :
    LatEdge d → Unit → Finset ℝ :=
  fun u _ => ((range N).filter fun j => e j = (red (l+3) u.1, u.2)).image t

noncomputable def gridBits {d l : ℕ} (hd : 0 < d) (K : ℕ) (c : E d l → Fin K → ℕ) :
    Fin (nS d (l+3) K) → Bool :=
  fun j => decide (1 ≤ c (edgeAt d (l+3) K hd j) (position K j))

noncomputable def decode {d l : ℕ} (hd : 0 < d) (K : ℕ) (c : E d l → Fin K → ℕ) :
    Equiv.Perm (X d l) :=
  torusPerm d (l+3) K hd (gridBits hd K c)

lemma records_mem {d l N : ℕ} {e : ℕ → E d l} {t : ℕ → ℝ} {u : E d l} {a : ℝ} :
    a ∈ records N e t (embEdge (L := l+3) u) () ↔
    ∃ j, j < N ∧ e j = u ∧ t j = a := by
  simp [records,embEdge,red_emb,and_assoc]

lemma rec_count {d l N : ℕ} {e : ℕ → E d l} {t : ℕ → ℝ}
    (ht : ∀ k, k < N → ∀ j, j < k → t j < t k)
    (u : E d l) (a b : ℝ) :
    clockCount (records N e t) (embEdge (L := l+3) u) a b () =
      ((range N).filter fun j => e j = u ∧ t j ∈ Set.Ioc a b).card := by
  unfold clockCount records
  simp only [embEdge,red_emb,Prod.mk.eta,Finset.filter_image,Finset.filter_filter]
  refine card_image_of_injOn ?_
  intro i hi j hj heq
  have hi' := mem_range.mp (mem_filter.mp hi).1
  have hj' := mem_range.mp (mem_filter.mp hj).1
  exact le_antisymm (le_of_not_gt fun h => (ht i hi' j h).ne heq.symm)
    (le_of_not_gt fun h => (ht j hj' i h).ne heq)

lemma sorted_rec {d l N : ℕ} {e : ℕ → E d l} {t : ℕ → ℝ}
    (ht : ∀ k, k < N → ∀ j, j < k → t j < t k) :
    sortedTorusPerm (records N e t) (l+3) () =
      ((List.range N).map (fun j => step d l (e j))).reverse.prod := by
  let B := records N e t
  have allEq : allTorTimes B (l+3) () = (range N).image t := by
    ext a
    constructor
    · intro ha
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp ha
      obtain ⟨j,hj,_,hj'⟩ := records_mem.mp hu
      exact mem_image.mpr ⟨j,mem_range.mpr hj,hj'⟩
    · intro ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨e j,mem_univ _,records_mem.mpr ⟨j,mem_range.mp hj,rfl,rfl⟩⟩
  have sw (k : ℕ) (hk : k < N) : timeSwap B (l+3) () (t k) = step d l (e k) := by
    have huniq : ∀ u : E d l, t k ∈ B (embEdge (L := l+3) u) () → u = e k := by
      intro u hu
      obtain ⟨j,hj,rfl,hjk⟩ := records_mem.mp hu
      have h : j = k := le_antisymm
        (le_of_not_gt fun h => (ht j hj k h).ne hjk.symm)
        (le_of_not_gt fun h => (ht k hk j h).ne hjk)
      rw [h]
    rw [timeSwap_eq_of_unique (records_mem.mpr ⟨k,hk,rfl,rfl⟩) huniq]
    change Equiv.swap _ (torTip _) = Equiv.swap _ (TothDust.tip (e k))
    rw [TothDust.tip_eq_update]
    rfl
  change sortedTorusPerm B (l+3) () = _
  rw [sortedTorusPerm, allEq]
  suffices ∀ n, n ≤ N → (((range n).image t).sort (· ≤ ·)).foldl
      (fun σ a => timeSwap B (l+3) () a * σ) 1 =
      ((List.range n).map (fun j => step d l (e j))).reverse.prod from this N le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hgt : ∀ a ∈ (range n).image t, a < t n := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact ht n hn j (mem_range.mp hj)
    rw [Finset.range_add_one,image_insert,finset_sort_insert_gt _ hgt,List.foldl_append,
      ih (by omega),List.range_succ]
    simp [sw n hn]

lemma slots_unique {N : ℕ} (β : ℝ) (t : ℕ → ℝ)
    (ht : ∀ k, k < N → ∀ j, j < k → t j < t k) :
    ∀ᶠ K : ℕ in atTop, ∀ i : Fin K, ∀ j < N, ∀ k < N,
      t j ∈ slot β K i → t k ∈ slot β K i → j = k := by
  have hlim : Tendsto (fun K : ℕ => β / (K:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop β
  have h : ∀ᶠ K : ℕ in atTop, ∀ j ∈ range N, ∀ k ∈ range N,
      j < k → β / (K:ℝ) < t k - t j := by
    refine (eventually_all_finite (range N).finite_toSet).mpr fun j _ => ?_
    refine (eventually_all_finite (range N).finite_toSet).mpr fun k hk => ?_
    by_cases hjk : j < k
    · exact (hlim.eventually (gt_mem_nhds (sub_pos.mpr (ht k (mem_range.mp hk) j hjk)))).mono
        fun _ he _ => he
    · exact Eventually.of_forall fun _ h' => (hjk h').elim
  filter_upwards [h] with K hK i j hj k hk hx hy
  have hwidth : (((i.val+1:ℕ):ℝ)*β/K) - (i.val:ℝ)*β/K = β / (K:ℝ) := by
    push_cast
    ring
  rcases lt_trichotomy j k with hlt|he|hgt
  · linarith only [hwidth,hK j (mem_range.mpr hj) k (mem_range.mpr hk) hlt, hx.1, hy.2]
  · exact he
  · linarith only [hwidth,hK k (mem_range.mpr hk) j (mem_range.mpr hj) hgt, hy.1, hx.2]

lemma eventual_decode {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (N : ℕ)
    (e : ℕ → E d l) (t : ℕ → ℝ)
    (ht : ∀ k, k < N → 0 < t k ∧ t k ≤ β ∧ ∀ j, j < k → t j < t k) :
    ∀ᶠ K : ℕ in atTop, decode hd K
      (fun u i => ((range N).filter (fun k => e k = u ∧ t k ∈ slot β K i)).card) =
      ((List.range N).map (fun j => step d l (e j))).reverse.prod := by
  have hs := fun k (hk : k < N) => (ht k hk).2.2
  let B := records N e t
  have hr : ∀ u w, ∀ a ∈ B u w, 0 < a ∧ a ≤ β := by
    intro u w a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have h := ht j (mem_range.mp (mem_filter.mp hj).1)
    exact ⟨h.1,h.2.1⟩
  filter_upwards [slots_unique β t hs,eventually_gt_atTop 0] with K hK hpos
  let C (u : E d l) (i : Fin K) := (range N).filter (fun k => e k = u ∧ t k ∈ slot β K i)
  have counts (i : Fin K) (u : E d l) :
      clockCount B (embEdge (L := l+3) u) ((i.val:ℝ)*β/K)
        (((i.val+1:ℕ):ℝ)*β/K) () = (C u i).card := by
    unfold B C slot
    rw [rec_count hs]
    apply congrArg Finset.card
    ext j
    simp
  have hgood : () ∉ BadDisc B β (l+3) K := by
    rintro hbad
    rcases Set.mem_iUnion.mp hbad with ⟨i,h1|h2⟩
    · obtain ⟨u,hu⟩ := Set.mem_iUnion.mp h1
      have hc : 1 < (C u i).card := (counts i u) ▸ hu
      obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.mp hc
      obtain ⟨hj,_,hx⟩ := mem_filter.mp hj
      obtain ⟨hk,_,hy⟩ := mem_filter.mp hk
      exact hne (hK i j (mem_range.mp hj) k (mem_range.mp hk) hx hy)
    · obtain ⟨⟨⟨u,v⟩,hne⟩,hu,hv⟩ := Set.mem_iUnion.mp h2
      have hc : 0 < (C u i).card := (counts i u) ▸ hu
      have hc' : 0 < (C v i).card := (counts i v) ▸ hv
      obtain ⟨j,hj⟩ := Finset.card_pos.mp hc
      obtain ⟨k,hk⟩ := Finset.card_pos.mp hc'
      obtain ⟨hj,hju,hx⟩ := mem_filter.mp hj
      obtain ⟨hk,hkv,hy⟩ := mem_filter.mp hk
      have hjk := hK i j (mem_range.mp hj) k (mem_range.mp hk) hx hy
      exact hne (hju.symm.trans ((congrArg e hjk).trans hkv))
  have bits : gridBits hd K (fun u i => (C u i).card) = discEdgeBits B β (l+3) K hd () := by
    funext j
    simp only [gridBits, ← counts]
    rfl
  change torusPerm d (l+3) K hd (gridBits hd K (fun u i => (C u i).card)) = _
  rw [bits,torusPerm_discEdgeBits_eq_sorted hβ hr hd hpos hgood]
  exact sorted_rec hs

noncomputable def cells {d l : ℕ} (β : ℝ) (K : ℕ) {Ω : Type}
    (bells : LatEdge d → Ω → Finset ℝ) (ω : Ω) (u : E d l) (i : Fin K) : ℕ :=
  clockCount bells (embEdge (L := l+3) u) ((i.val:ℝ)*β/K)
    (((i.val+1:ℕ):ℝ)*β/K) ω

lemma cells_meas {d l : ℕ} (β : ℝ) (K : ℕ) {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ} (hMeas : ∀ u a b, Measurable (clockCount bells u a b)) :
    Measurable (cells (l := l) β K bells) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => hMeas _ _ _

lemma slot_bounds {β : ℝ} (hβ : 0 < β) {K : ℕ} (i : Fin K) :
    0 ≤ (i.val:ℝ)*β/K ∧ (i.val:ℝ)*β/K < ((i.val+1:ℕ):ℝ)*β/K ∧
      ((i.val+1:ℕ):ℝ)*β/K ≤ β := by
  have hK : 0 < (K:ℝ) := by exact_mod_cast i.pos
  refine ⟨by positivity, ?_, ?_⟩
  · apply div_lt_div_of_pos_right _ hK
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) hβ
  · rw [div_le_iff₀ hK, mul_comm β]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hβ.le

lemma slot_order {β : ℝ} (hβ : 0 < β) {K : ℕ} (i j : Fin K) (h : i ≠ j) :
    ((i.val+1:ℕ):ℝ)*β/K ≤ (j.val:ℝ)*β/K ∨ ((j.val+1:ℕ):ℝ)*β/K ≤ (i.val:ℝ)*β/K := by
  rcases lt_or_gt_of_ne h with h|h
  · exact Or.inl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show i.val+1 ≤ j.val from h)) hβ.le) (by positivity))
  · exact Or.inr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j.val+1 ≤ i.val from h)) hβ.le) (by positivity))

lemma cells_law {d l : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {W : Type} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (num : W → E d l → Set ℝ → ℕ)
    (hm : ∀ u A, MeasurableSet A → Measurable (fun w => num w u A))
    (hp : ∀ n (u : Fin n → E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, num w (u i) (A i) = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal
           Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) (K : ℕ) :
    ρ.map (fun w u i => num w u (slot β K i)) = μ.map (cells (l := l) β K bells) := by
  have hm' : Measurable (fun w u i => num w u (slot β K i)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => hm _ _ measurableSet_Ioc
  let n := Fintype.card (E d l × Fin K)
  let τ : Fin n ≃ E d l × Fin K := (Fintype.equivFin _).symm
  let u : Fin n → E d l := fun j => (τ j).1
  let i : Fin n → Fin K := fun j => (τ j).2
  let a (j : Fin n) := ((i j).val:ℝ)*β/K
  let b (j : Fin n) := (((i j).val+1:ℕ):ℝ)*β/K
  let A (j : Fin n) := Set.Ioc (a j) (b j)
  have hb (j : Fin n) : 0 ≤ a j ∧ a j < b j ∧ b j ≤ β := slot_bounds hβ (i j)
  have ho (j k : Fin n) (hjk : j ≠ k) (he : u j = u k) : b j ≤ a k ∨ b k ≤ a j :=
    slot_order hβ (i j) (i k) (fun h => hjk (τ.injective (Prod.ext he h)))
  apply ext_iff_measureReal_singleton.mpr
  intro c
  let v (j : Fin n) := c (u j) (i j)
  have eq {α : Type} (f : α → E d l → Fin K → ℕ) :
      f ⁻¹' {c} = {w | ∀ j, f w (u j) (i j) = v j} := by
    ext w
    constructor
    · intro h j
      change f w = c at h
      rw [h]
    · intro h
      change f w = c
      funext e k
      obtain ⟨j,hj⟩ := τ.surjective (e,k)
      simpa only [u,i,v,hj] using h j
  rw [Measure.real, Measure.real, Measure.map_apply hm' (measurableSet_singleton _),
    Measure.map_apply (cells_meas β K hMeas) (measurableSet_singleton _), eq, eq]
  have hl := hp n u A v (fun j => ⟨measurableSet_Ioc,
    Set.Ioc_subset_Ioc (hb j).1 (hb j).2.2⟩) (by
      intro j k hjk he
      exact Set.disjoint_left.mpr fun x hx hy => (ho j k hjk he).elim
        (fun h => hy.1.not_ge (hx.2.trans h)) (fun h => hx.1.not_ge (hy.2.trans h)))
  have hr := hPois n (fun j => embEdge (L := l+3) (u j)) a b v hb
    (fun j k hjk he => ho j k hjk (embEdge_injective he))
  refine hl.trans (Eq.trans ?_ hr.symm)
  apply Finset.prod_congr rfl
  intro j _
  have hvol : (volume (A j)).toReal = b j - a j :=
    Real.volume_real_Ioc_of_le (hb j).2.1.le
  dsimp only
  rw [hvol]

lemma decode_integral {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (g : Equiv.Perm (X d l) → ℝ) (K : ℕ) (hK : 0 < K) :
    (∫ ω, g (decode hd K (cells (l := l) β K bells ω)) ∂μ) =
      TothDust.sliceAvg d l K β g := by
  let D := discEdgeBits bells β (l+3) K hd
  let G (b : Fin (nS d (l+3) K) → Bool) := g (torusPerm d (l+3) K hd b)
  have hm : Measurable D := by
    change Measurable ((gridBits hd K) ∘ (cells (l := l) β K bells))
    exact (measurable_of_countable _).comp (cells_meas β K hMeas)
  change (∫ ω, G (D ω) ∂μ) = _
  rw [← integral_map hm.aemeasurable (measurable_of_countable G).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite), UshaSlice.slice_eq hd]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Measure.real, Measure.map_apply hm (measurableSet_singleton _), smul_eq_mul]
  exact congrArg (fun x : ℝ => x * G b) (discEdgeBits_law hβ μ bells hMeas hPois (l+3) K hd hK b)

lemma measurable_eventual {W T : Type} [MeasurableSpace W] [MeasurableSpace T]
    (f : W → T) (F : ℕ → W → T) (hm : ∀ K, Measurable (F K))
    (h : ∀ w, ∀ᶠ K : ℕ in atTop, F K w = f w) : Measurable f := by
  intro A hA
  have eq : f ⁻¹' A = ⋃ n : ℕ, ⋂ k : ℕ, ⋂ (_ : n ≤ k), F k ⁻¹' A := by
    ext w
    obtain ⟨m,hm'⟩ := eventually_atTop.1 (h w)
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · intro hw
      exact ⟨m,fun k hk => by rw [hm' k hk]; exact hw⟩
    · rintro ⟨n,hn⟩
      rw [← hm' (max m n) (le_max_left _ _)]
      exact hn _ (le_max_right _ _)
  rw [eq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => hm k hA

lemma integral_eventual {W T : Type} [MeasurableSpace W] [Fintype T] [Nonempty T]
    (ρ : Measure W) [IsProbabilityMeasure ρ] (g : T → ℝ)
    (f : W → T) (F : ℕ → W → T) (hm : ∀ K, Measurable (fun w => g (F K w)))
    (h : ∀ w, ∀ᶠ K : ℕ in atTop, F K w = f w) :
    Tendsto (fun n : ℕ => ∫ w, g (F (n+1) w) ∂ρ) atTop (𝓝 (∫ w, g (f w) ∂ρ)) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (univ : Finset T) (fun a => ‖g a‖) univ_nonempty
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g a‖)
    (fun n => (hm (n+1)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => Eventually.of_forall fun w => ha _ (mem_univ _)
  · refine Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (h w)] with k hk
    exact (congrArg g hk).symm

end Usha409

namespace Usha409
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Classical

variable {W E : Type} [MeasurableSpace W] {ρ : Measure W}
  {β : ℝ} {num : W → E → Set ℝ → ℕ}

noncomputable def poisMass (A : Set ℝ) (k : ℕ) : ℝ :=
  Real.exp (-volume.real A) * (volume.real A)^k / k.factorial

def countLaw (β : ℝ) (ρ : Measure W) (num : W → E → Set ℝ → ℕ) : Prop :=
  ∀ (n : ℕ) (u : Fin n → E) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
  (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
  (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
  ρ.real {w | ∀ i, num w (u i) (A i) = k i} = ∏ i, poisMass (A i) (k i)

lemma clockAtom {I : Type} [Fintype I] (hl : countLaw β ρ num)
    (u : I → E) (A : I → Set ℝ) (k : I → ℕ)
    (hA : ∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β)
    (hu : ∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) :
    ρ.real {w | ∀ i, num w (u i) (A i) = k i} = ∏ i, poisMass (A i) (k i) := by
  let e := (Fintype.equivFin I).symm
  have h := hl _ (u ∘ e) (A ∘ e) (k ∘ e) (fun i => hA (e i))
    (fun i j hij => hu _ _ (e.injective.ne hij))
  rw [show {w | ∀ i, num w (u i) (A i) = k i} =
      {w | ∀ i, num w ((u ∘ e) i) ((A ∘ e) i) = (k ∘ e) i} by
    ext w
    exact ⟨fun H i => H (e i), fun H x => by obtain ⟨i, rfl⟩ := e.surjective x; exact H i⟩, h]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

variable {I : Type} [Fintype I]

noncomputable def cellCode (A : I → Set ℝ) (t : ℝ) (i : I) : Bool := by
  classical
  exact decide (t ∈ A i)

def piece (β : ℝ) (A : I → Set ℝ) (c : I → Bool) : Set ℝ :=
  Set.Ioc 0 β ∩ {t | cellCode A t = c}

lemma pieceSpec {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (c : I → Bool) :
    MeasurableSet (piece β A c) ∧ piece β A c ⊆ Set.Ioc 0 β := by
  classical
  refine ⟨MeasurableSet.inter measurableSet_Ioc ?_, Set.inter_subset_left⟩
  rw [show {t | cellCode A t = c} = ⋂ i, {t | cellCode A t i = c i} by
    ext x; simp [funext_iff]]
  apply MeasurableSet.iInter
  intro i
  cases h : c i
  · simp only [cellCode, decide_eq_false_iff_not]; exact (hA i).compl
  · simpa [cellCode] using hA i

omit [Fintype I] in
lemma pieceDisj {A : I → Set ℝ} {c c' : I → Bool} (hne : c ≠ c') :
    Disjoint (piece β A c) (piece β A c') :=
  Set.disjoint_left.mpr fun _ hx hy => hne (hx.2.symm.trans hy.2)

def tab (num : W → E → Set ℝ → ℕ) (β : ℝ) (A : I → Set ℝ)
    (e : E) (w : W) (c : I → Bool) := num w e (piece β A c)

noncomputable def pick (v : (I → Bool) → ℕ) (i : I) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : I → Bool => c i = true), v c

lemma pick_count [DecidableEq E] (A : I → Set ℝ)
    (N : ℕ) (e : ℕ → E) (t : ℕ → ℝ)
    (ht : ∀ j < N, t j ∈ Set.Ioc 0 β) (z : E) (i : I) :
    pick (fun c => ((Finset.range N).filter
      (fun j => e j = z ∧ t j ∈ piece β A c)).card) i =
      ((Finset.range N).filter (fun j => e j = z ∧ t j ∈ A i)).card := by
  classical
  let s := (Finset.range N).filter (fun j => e j = z ∧ t j ∈ A i)
  let r := Finset.univ.filter (fun c : I → Bool => c i = true)
  have hm : Set.MapsTo (fun j => cellCode A (t j)) (s : Set ℕ) (r : Set (I → Bool)) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [cellCode] using (Finset.mem_filter.mp hj).2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro c hc
  apply congrArg Finset.card
  ext j
  simp only [s, Finset.mem_filter, Finset.mem_range, piece, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hj, he, _, h⟩
    have hh := (Finset.mem_filter.mp hc).2
    refine ⟨⟨hj, he, ?_⟩, h⟩
    simpa [cellCode] using (congrFun h i).trans hh
  · rintro ⟨⟨hj, he, _⟩, h⟩
    exact ⟨hj, he, ht j hj, h⟩


lemma tabMeas {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hm : ∀ e S, MeasurableSet S → Measurable (fun w => num w e S))
    (u : E) : Measurable (tab num β A u) :=
  Measurable.of_eval fun c => hm _ _ (pieceSpec hA c).1

end Usha409

namespace Usha409
open MeasureTheory ProbabilityTheory Filter
open scoped Classical

variable {W E : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {β : ℝ} {num : W → E → Set ℝ → ℕ} {I : Type} [Fintype I]

def sampled (β : ℝ) (num : W → E → Set ℝ → ℕ) : Prop :=
  ∀ w, ∃ (N : ℕ) (e : ℕ → E) (t : ℕ → ℝ), (∀ j < N, t j ∈ Set.Ioc 0 β) ∧
    ∀ z A, num w z A = ((Finset.range N).filter (fun j => e j = z ∧ t j ∈ A)).card

omit [MeasurableSpace W] in
lemma readTab (hs : sampled β num) (A : I → Set ℝ) (e : E) (w : W) (i : I) :
    pick (tab num β A e w) i = num w e (A i) := by
  obtain ⟨N,u,t,ht,H⟩ := hs w
  rw [show tab num β A e w = fun c => _ from funext (fun c => H e (piece β A c)), H]
  exact pick_count A N u t ht e i

variable [Fintype E]

end Usha409
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel
open scoped Classical

noncomputable section

namespace Remote

private lemma measurable_of_eventually {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {f : ℕ → α → β} {g : α → β}
    (hf : ∀ n, @Measurable α β mα mβ (f n))
    (he : ∀ x, ∀ᶠ n in atTop, f n x = g x) :
    @Measurable α β mα mβ g := by
  intro s hs
  have hpre : g ⁻¹' s = ⋃ n : ℕ, ⋂ k : {k : ℕ // n ≤ k}, (f k.1) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := eventually_atTop.mp (he x)
      exact ⟨N, fun k => by rw [hN k.1 k.2]; exact hx⟩
    · rintro ⟨N, hN⟩
      obtain ⟨M, hM⟩ := eventually_atTop.mp (he x)
      have h1 : f (max N M) x ∈ s := hN ⟨max N M, le_max_left N M⟩
      have h2 : f (max N M) x = g x := hM (max N M) (le_max_right N M)
      rwa [h2] at h1
  rw [hpre]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => hf k.1 hs

private lemma num_congr {d l : ℕ} {W : Type} (A : Data d l W) (w : W) (u : E d l)
    {B C : Set ℝ} (h : ∀ k < A.N w, A.t w k ∈ B ↔ A.t w k ∈ C) :
    A.num w u B = A.num w u C := by
  unfold Data.num
  apply congrArg Finset.card
  rw [← @Finset.filter_congr_decidable _ (Finset.range (A.N w))
    (fun k => A.e w k = u ∧ A.t w k ∈ B) (inferInstance : DecidablePred _)]
  rw [← @Finset.filter_congr_decidable _ (Finset.range (A.N w))
    (fun k => A.e w k = u ∧ A.t w k ∈ C) (inferInstance : DecidablePred _)]
  exact Finset.filter_congr (s := Finset.range (A.N w)) (fun k hk => by
    have hkN := Finset.mem_range.mp hk
    exact ⟨fun ⟨he, ht⟩ => ⟨he, (h k hkN).mp ht⟩, fun ⟨he, ht⟩ => ⟨he, (h k hkN).mpr ht⟩⟩)

private lemma num_eq_zero {d l : ℕ} {W : Type} (A : Data d l W) (w : W) (u : E d l)
    {B : Set ℝ} (h : ∀ k < A.N w, A.t w k ∉ B) : A.num w u B = 0 := by
  have hnum : A.num w u B = A.num w u ∅ := num_congr A w u (fun k hk => by
    constructor
    · intro ht; exact absurd ht (h k hk)
    · intro ht; simp at ht)
  rw [hnum]
  unfold Data.num
  simp

private lemma num_union_of_disjoint {d l : ℕ} {W : Type} (A : Data d l W) (w : W)
    (u : E d l) {B C : Set ℝ} (hd : ∀ k < A.N w, ¬(A.t w k ∈ B ∧ A.t w k ∈ C)) :
    A.num w u (B ∪ C) = A.num w u B + A.num w u C := by
  unfold Data.num
  rw [← @Finset.filter_congr_decidable _ (Finset.range (A.N w))
    (fun k => A.e w k = u ∧ A.t w k ∈ B ∪ C) (inferInstance : DecidablePred _)]
  have hsplit : (Finset.range (A.N w)).filter (fun k => A.e w k = u ∧ A.t w k ∈ B ∪ C) =
      (Finset.range (A.N w)).filter
        (fun k => (A.e w k = u ∧ A.t w k ∈ B) ∨ (A.e w k = u ∧ A.t w k ∈ C)) := by
    exact Finset.filter_congr (s := Finset.range (A.N w)) (fun k hk => by
      rw [Set.mem_union]
      exact ⟨fun ⟨he, ht⟩ => by
          rcases ht with ht | ht
          · exact Or.inl ⟨he, ht⟩
          · exact Or.inr ⟨he, ht⟩,
        fun h => by
          rcases h with ⟨he, ht⟩ | ⟨he, ht⟩
          · exact ⟨he, Or.inl ht⟩
          · exact ⟨he, Or.inr ht⟩⟩)
  rw [hsplit, Finset.filter_or]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_filter]
  intro k hk hp hq
  exact hd k (Finset.mem_range.mp hk) ⟨hp.2, hq.2⟩

lemma hist_le {d l : ℕ} {W : Type} [mW : MeasurableSpace W]
    (A : Data d l W) {ρ : Measure W} [IsProbabilityMeasure ρ] {M : ℝ}
    (hg : A.Good ρ M) (a : ℝ) :
    A.hist a ≤ mW := by
  show MeasurableSpace.comap
    (fun w (u : E d l) (q : ℚ) => A.num w u (Set.Ioc 0 (min a (q:ℝ))))
    inferInstance ≤ mW
  rw [← measurable_iff_comap_le]
  refine Measurable.of_eval fun u => Measurable.of_eval fun q => ?_
  exact hg.meas u _ measurableSet_Ioc

lemma prefix_meas {d l : ℕ} {W : Type}
    (A : Data d l W) {M : ℝ} (hord : A.ordered M) (a s : ℝ) (hs : s ≤ a) (u : E d l) :
    @Measurable W ℕ (A.hist a) _ (fun w => A.num w u (Set.Ioc 0 s)) := by
  let F : W → (E d l → ℚ → ℕ) :=
    fun w => fun (u' : E d l) (q : ℚ) => A.num w u' (Set.Ioc 0 (min a (q:ℝ)))
  have hF : @Measurable W (E d l → ℚ → ℕ) (A.hist a) _ F := by
    simpa [Data.hist, F] using (comap_measurable (m := inferInstance) F)
  have heval : ∀ (q0 : ℚ), @Measurable W ℕ (A.hist a) _ (fun w => F w u q0) := by
    intro q0
    have h1 : Measurable (fun c : E d l → ℚ → ℕ => c u q0) :=
      (measurable_pi_apply (X := fun _ : ℚ => ℕ) q0).comp
        (measurable_pi_apply (X := fun _ : E d l => ℚ → ℕ) u)
    exact h1.comp hF
  by_cases hsa : s = a
  · subst s
    obtain ⟨q0, hq0⟩ := exists_rat_gt a
    have hmin : min a (q0:ℝ) = a := min_eq_left (le_of_lt hq0)
    have hfun : (fun w => A.num w u (Set.Ioc 0 a)) = fun w => F w u q0 := by
      funext w; simp [F, hmin]
    rw [hfun]
    exact heval q0
  · have hslt : s < a := lt_of_le_of_ne hs hsa
    by_cases hs0 : s ≤ 0
    · have hnum : ∀ w, A.num w u (Set.Ioc 0 s) = 0 := by
        intro w
        apply num_eq_zero A w u
        intro k hkN ht
        have hpos : 0 < A.t w k := (hord w k hkN).1
        have hle : A.t w k ≤ s := ht.2
        linarith
      have hfun : (fun w => A.num w u (Set.Ioc 0 s)) = fun _ => (0:ℕ) := by
        funext w; exact hnum w
      rw [hfun]
      exact measurable_const
    · have hspos : 0 < s := lt_of_not_ge hs0
      have hupos : ∀ n : ℕ, s < min (s + 1 / ((n:ℝ) + 1)) a := by
        intro n
        apply lt_min
        · have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
          have h1 : 0 < 1 / ((n:ℝ) + 1) := one_div_pos.mpr hn
          linarith
        · linarith
      choose q hq using fun n => exists_rat_btwn (hupos n)
      have hqgt : ∀ n, s < (q n : ℝ) := fun n => (hq n).1
      have hqle : ∀ n, (q n : ℝ) ≤ a := fun n => le_trans (le_of_lt (hq n).2) (min_le_right _ _)
      have hqtend : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 s) := by
        have h0 : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hshift : Tendsto (fun n : ℕ => s + 1 / ((n:ℝ) + 1)) atTop (𝓝 s) := by
          simpa using h0.const_add s
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hshift
          (fun n => le_of_lt (hqgt n))
          (fun n => le_trans (le_of_lt (hq n).2) (min_le_left _ _))
      have hHmeas : ∀ n, @Measurable W ℕ (A.hist a) _ (fun w => A.num w u (Set.Ioc 0 (q n : ℝ))) := by
        intro n
        have hfun : (fun w => A.num w u (Set.Ioc 0 (q n : ℝ))) = fun w => F w u (q n) := by
          funext w; simp [F, min_eq_right (hqle n)]
        rw [hfun]
        exact heval (q n)
      have hev : ∀ w, ∀ᶠ n in atTop, A.num w u (Set.Ioc 0 (q n : ℝ)) = A.num w u (Set.Ioc 0 s) := by
        intro w
        have hsmallSet : ∀ᶠ n : ℕ in atTop,
            ∀ k ∈ (Finset.range (A.N w) : Set ℕ), s < A.t w k → (q n : ℝ) < A.t w k := by
          refine (eventually_all_finite (Finset.range (A.N w)).finite_toSet).mpr ?_
          intro k hk
          have hkN : k < A.N w := by simpa using hk
          by_cases hst : s < A.t w k
          · exact (hqtend.eventually (isOpen_Iio.mem_nhds hst)).mono (fun n hn _ => hn)
          · exact Eventually.of_forall (fun n hst' => absurd hst' hst)
        have hsmall : ∀ᶠ n : ℕ in atTop, ∀ k < A.N w, s < A.t w k → (q n : ℝ) < A.t w k :=
          hsmallSet.mono (fun n hn k hkN hst => hn k (by simpa using hkN) hst)
        filter_upwards [hsmall] with n hn
        refine num_congr A w u (fun k hkN => ?_)
        constructor
        · rintro ⟨ht0, hle⟩
          refine ⟨ht0, le_of_not_gt fun hst => ?_⟩
          exact (not_lt_of_ge hle) (hn k hkN hst)
        · rintro ⟨ht0, hle⟩
          exact ⟨ht0, le_trans hle (le_of_lt (hqgt n))⟩
      exact measurable_of_eventually hHmeas hev

lemma num_Ioc_meas {d l : ℕ} {W : Type}
    (A : Data d l W) {M : ℝ} (hord : A.ordered M) (a : ℝ) (x y : ℝ) (hy : y ≤ a)
    (u : E d l) :
    @Measurable W ℕ (A.hist a) _ (fun w => A.num w u (Set.Ioc x y)) := by
  by_cases hxy : x ≤ y
  · by_cases hy0 : y ≤ 0
    · have hnum : ∀ w, A.num w u (Set.Ioc x y) = 0 := by
        intro w
        apply num_eq_zero A w u
        intro k hkN ht
        have hpos : 0 < A.t w k := (hord w k hkN).1
        have hle : A.t w k ≤ y := ht.2
        linarith
      have hfun : (fun w => A.num w u (Set.Ioc x y)) = fun _ => (0:ℕ) := by
        funext w; exact hnum w
      rw [hfun]
      exact measurable_const
    · have hypos : 0 < y := lt_of_not_ge hy0
      by_cases hx0 : x ≤ 0
      · have hfun : (fun w => A.num w u (Set.Ioc x y)) =
            fun w => A.num w u (Set.Ioc 0 y) := by
          funext w
          refine num_congr A w u (fun k hkN => ?_)
          have hpos : 0 < A.t w k := (hord w k hkN).1
          constructor
          · rintro ⟨hx, hle⟩
            exact ⟨hpos, hle⟩
          · rintro ⟨h0, hle⟩
            exact ⟨by linarith, hle⟩
        rw [hfun]
        exact prefix_meas A hord a y hy u
      · have hxpos : 0 < x := lt_of_not_ge hx0
        have hadd : ∀ w, A.num w u (Set.Ioc 0 y) =
            A.num w u (Set.Ioc x y) + A.num w u (Set.Ioc 0 x) := by
          intro w
          have hunion : Set.Ioc (0:ℝ) y = Set.Ioc x y ∪ Set.Ioc 0 x := by
            rw [Set.union_comm]
            exact (Set.Ioc_union_Ioc_eq_Ioc (le_of_lt hxpos) hxy).symm
          calc A.num w u (Set.Ioc 0 y)
              = A.num w u (Set.Ioc x y ∪ Set.Ioc 0 x) := by rw [hunion]
            _ = A.num w u (Set.Ioc x y) + A.num w u (Set.Ioc 0 x) :=
                num_union_of_disjoint A w u (by
                  intro k hkN hmem
                  have h1 : A.t w k ≤ x := hmem.2.2
                  have h2 : x < A.t w k := hmem.1.1
                  linarith)
        have hpy : @Measurable W ℕ (A.hist a) _ (fun w => A.num w u (Set.Ioc 0 y)) :=
          prefix_meas A hord a y hy u
        have hpx : @Measurable W ℕ (A.hist a) _ (fun w => A.num w u (Set.Ioc 0 x)) :=
          prefix_meas A hord a x (hxy.trans hy) u
        have hfun : (fun w => A.num w u (Set.Ioc x y)) =
            fun w => A.num w u (Set.Ioc 0 y) - A.num w u (Set.Ioc 0 x) := by
          funext w
          have h := hadd w
          omega
        rw [hfun]
        exact hpy.sub hpx
  · have hyx : y < x := lt_of_not_ge hxy
    have hnum : ∀ w, A.num w u (Set.Ioc x y) = 0 := by
      intro w
      apply num_eq_zero A w u
      intro k hkN ht
      have hx : x < A.t w k := ht.1
      have hle : A.t w k ≤ y := ht.2
      linarith
    have hfun : (fun w => A.num w u (Set.Ioc x y)) = fun _ => (0:ℕ) := by
      funext w; exact hnum w
    rw [hfun]
    exact measurable_const

lemma hist_mono {d l : ℕ} {W : Type}
    (A : Data d l W) {M : ℝ} (hord : A.ordered M) : Monotone A.hist := by
  intro a b hab
  have hb : @Measurable W (E d l → ℚ → ℕ) (A.hist b) inferInstance
      (fun w (u : E d l) (q : ℚ) => A.num w u (Set.Ioc 0 (min a (q:ℝ)))) := by
    refine @Measurable.of_eval W (E d l) (fun _ : E d l => ℚ → ℕ) (A.hist b)
      (fun _ => inferInstance)
      (fun w (u : E d l) (q : ℚ) => A.num w u (Set.Ioc 0 (min a (q:ℝ)))) ?_
    intro u
    refine @Measurable.of_eval W ℚ (fun _ : ℚ => ℕ) (A.hist b)
      (fun _ => inferInstance) (fun w (q : ℚ) => A.num w u (Set.Ioc 0 (min a (q:ℝ)))) ?_
    intro q
    exact prefix_meas A hord b (min a (q:ℝ)) ((min_le_left _ _).trans hab) u
  simpa [Data.hist] using (measurable_iff_comap_le.mp hb)

private lemma length_filter_eq_card_filter {n : ℕ} {p : ℕ → Prop} [DecidablePred p] :
    ((List.range n).filter (fun j => decide (p j))).length =
      ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih,
        Finset.range_add_one, Finset.filter_insert]
      by_cases hp : p n
      · simp [hp, Finset.card_insert_of_notMem, Finset.mem_filter]
      · simp [hp]

private lemma lt_card_filter_iff {n : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hdown : ∀ i j, i ≤ j → j < n → p j → p i) (j : ℕ) (hj : j < n) :
    p j ↔ j < ((Finset.range n).filter p).card := by
  constructor
  · intro hpj
    have hsub : Finset.range (j + 1) ⊆ (Finset.range n).filter p := by
      intro i hi
      have hin : i < n := by
        have := Finset.mem_range.mp hi
        omega
      have hile : i ≤ j := by
        have hi' := Finset.mem_range.mp hi
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hin, hdown i j hile hj hpj⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hsub : (Finset.range n).filter p ⊆ Finset.range j := by
      intro i hi
      have hin := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hpi := (Finset.mem_filter.mp hi).2
      apply Finset.mem_range.mpr
      by_contra hge
      exact hnot (hdown j i (le_of_not_gt hge) hin hpi)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega

private lemma filter_range_eq_range {p : ℕ → Bool} :
    ∀ n m, m ≤ n → (∀ j < n, p j = true ↔ j < m) →
      (List.range n).filter p = List.range m := by
  intro n
  induction n with
  | zero =>
      intro m hmn h
      have hm : m = 0 := by omega
      subst m; simp
  | succ n ih =>
      intro m hmn h
      rw [List.range_succ, List.filter_append]
      by_cases hpn : p n = true
      · have hnm : n < m := (h n (Nat.lt_succ_self n)).mp hpn
        have hm : m = n + 1 := by omega
        have hfilt : (List.range n).filter p = List.range n := by
          apply List.filter_eq_self.mpr
          intro a ha
          have han : a < n := List.mem_range.mp ha
          exact (h a (Nat.lt_trans han (Nat.lt_succ_self n))).mpr (by omega)
        have hsingle : [n].filter p = [n] := by simp [hpn]
        rw [hm, List.range_succ, hfilt, hsingle]
      · have hnot : ¬ n < m := fun hn => hpn ((h n (Nat.lt_succ_self n)).mpr hn)
        have hrec : (List.range n).filter p = List.range m := by
          apply ih m (by omega)
          intro j hj
          exact h j (Nat.lt_trans hj (Nat.lt_succ_self n))
        simp [hpn, hrec]

private lemma slot_mem_bounds {β : ℝ} {K : ℕ} {i : Fin K} {t : ℝ}
    (ht : t ∈ Usha409.slot β K i) :
    ((i.val:ℝ)*β/K) < t ∧ t ≤ (((i.val+1:ℕ):ℝ)*β/K) := by
  simpa [Usha409.slot] using ht

private lemma num_eq_card_filter {d l : ℕ} {W : Type} (A : Data d l W) (w : W)
    (u : E d l) {B : Set ℝ} {n : ℕ} (hle : n ≤ A.N w)
    (h : ∀ k < A.N w, A.e w k = u → A.t w k ∈ B → k < n) :
    A.num w u B =
      ((Finset.range n).filter (fun k => A.e w k = u ∧ A.t w k ∈ B)).card := by
  unfold Data.num
  rw [← @Finset.filter_congr_decidable _ (Finset.range (A.N w))
    (fun k => A.e w k = u ∧ A.t w k ∈ B) (inferInstance : DecidablePred _)]
  apply congrArg Finset.card
  apply Finset.ext
  intro k
  constructor
  · intro hk
    have hk' := Finset.mem_filter.mp hk
    have hkn := Finset.mem_range.mp hk'.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (h k hkn hk'.2.1 hk'.2.2), hk'.2⟩
  · intro hk
    have hk' := Finset.mem_filter.mp hk
    have hkn : k < n := Finset.mem_range.mp hk'.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le hkn hle), hk'.2⟩

private lemma step_bridge {d l : ℕ} (e : E d l) :
    Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel.step d l e =
      Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel.step d l e := by
  unfold Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel.step
  unfold Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel.step
  rfl

lemma perm_meas {d l : ℕ} {W : Type}
    (A : Data d l W) {M : ℝ} (hord : A.ordered M) (hd : 0 < d) (a : ℝ)
    (g : PermR d l → ℝ) :
    @Measurable W ℝ (A.hist a) inferInstance (fun w => g (A.perm a w)) := by
  by_cases ha : 0 < a
  · let Np : W → ℕ := fun w =>
        ((Finset.range (A.N w)).filter (fun k => A.t w k ≤ a)).card
    have hNp_le : ∀ w, Np w ≤ A.N w := by
      intro w
      simpa [Np] using
        (Finset.card_filter_le (Finset.range (A.N w)) (fun k => A.t w k ≤ a))
    have hdown : ∀ w : W, ∀ i j, i ≤ j → j < A.N w →
        A.t w j ≤ a → A.t w i ≤ a := by
      intro w i j hij hjn hpj
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact hpj
      · exact le_trans (le_of_lt ((hord w j hjn).2.2 i hlt)) hpj
    have hseg : ∀ w : W, ∀ j < A.N w,
        (A.t w j ≤ a) ↔ j < Np w := by
      intro w j hj
      exact lt_card_filter_iff (hdown w) j hj
    have hlen : ∀ w : W,
        ((List.range (A.N w)).filter (fun j => decide (A.t w j ≤ a))).length = Np w := by
      intro w
      simpa [Np] using
        (length_filter_eq_card_filter (n := A.N w) (p := fun j => A.t w j ≤ a))
    have hlist : ∀ w : W,
        (List.range (A.N w)).filter (fun j => decide (A.t w j ≤ a)) = List.range (Np w) := by
      intro w
      apply filter_range_eq_range (A.N w) (Np w) (hNp_le w)
      intro j hj
      rw [decide_eq_true_iff]
      exact hseg w j hj
    have hcK : ∀ K : ℕ, @Measurable W (E d l → Fin K → ℕ) (A.hist a) inferInstance
        (fun w (u : E d l) (i : Fin K) => A.num w u (Usha409.slot a K i)) := by
      intro K
      refine @Measurable.of_eval W (E d l) (fun _ : E d l => Fin K → ℕ) (A.hist a)
        (fun _ => inferInstance)
        (fun w (u : E d l) (i : Fin K) => A.num w u (Usha409.slot a K i)) ?_
      intro u
      refine @Measurable.of_eval W (Fin K) (fun _ : Fin K => ℕ) (A.hist a)
        (fun _ => inferInstance)
        (fun w (i : Fin K) => A.num w u (Usha409.slot a K i)) ?_
      intro i
      exact num_Ioc_meas A hord a ((i.val:ℝ)*a/K) (((i.val+1:ℕ):ℝ)*a/K)
        (Usha409.slot_bounds ha i).2.2 u
    have hF : ∀ K : ℕ, @Measurable W ℝ (A.hist a) inferInstance
        (fun w => g (Usha409.decode hd K
          (fun u i => A.num w u (Usha409.slot a K i)))) := by
      intro K
      let c : W → (E d l → Fin K → ℕ) :=
        fun w u i => A.num w u (Usha409.slot a K i)
      have hc : @Measurable W (E d l → Fin K → ℕ) (A.hist a) inferInstance c := hcK K
      have hgdec : @Measurable (E d l → Fin K → ℕ) ℝ inferInstance inferInstance
          (fun c' => g (Usha409.decode hd K c')) := by
        exact measurable_of_countable _
      have hcomp := @Measurable.comp W (E d l → Fin K → ℕ) ℝ (A.hist a)
        inferInstance inferInstance (fun c' => g (Usha409.decode hd K c')) c hgdec hc
      exact hcomp
    have hev : ∀ w : W, ∀ᶠ K : ℕ in atTop,
        g (Usha409.decode hd K (fun u i => A.num w u (Usha409.slot a K i))) =
          g (A.perm a w) := by
      intro w
      have ht : ∀ k < Np w,
          0 < A.t w k ∧ A.t w k ≤ a ∧ ∀ j, j < k → A.t w j < A.t w k := by
        intro k hkNp
        have hkN : k < A.N w := lt_of_lt_of_le hkNp (hNp_le w)
        have hle : A.t w k ≤ a := (hseg w k hkN).mpr hkNp
        exact ⟨(hord w k hkN).1, hle, (hord w k hkN).2.2⟩
      have hdec := Usha409.eventual_decode hd ha (Np w) (A.e w) (A.t w) ht
      filter_upwards [hdec] with K hK
      have hcounts : (fun (u : E d l) (i : Fin K) =>
            A.num w u (Usha409.slot a K i)) =
          fun (u : E d l) (i : Fin K) =>
            ((Finset.range (Np w)).filter
              (fun k => A.e w k = u ∧ A.t w k ∈ Usha409.slot a K i)).card := by
        funext u i
        apply num_eq_card_filter A w u (n := Np w) (hNp_le w)
        intro k hkN he hmem
        have hle : A.t w k ≤ a := by
          have hb := slot_mem_bounds hmem
          exact le_trans hb.2 (Usha409.slot_bounds ha i).2.2
        exact (hseg w k hkN).mp hle
      calc g (Usha409.decode hd K (fun u i => A.num w u (Usha409.slot a K i)))
          = g (Usha409.decode hd K (fun u i =>
              ((Finset.range (Np w)).filter
                (fun k => A.e w k = u ∧ A.t w k ∈ Usha409.slot a K i)).card)) := by
              rw [hcounts]
        _ = g (((List.range (Np w)).map (fun j => step d l (A.e w j))).reverse.prod) := by
              rw [hK]
              apply congrArg g
              exact congrArg (fun L : List (PermR d l) => L.reverse.prod)
                (List.map_congr_left (fun j _ => (step_bridge (A.e w j)).symm))
        _ = g (A.perm a w) := by
              rw [Data.perm, hlist w]
    exact measurable_of_eventually hF hev
  · have ha0 : a ≤ 0 := le_of_not_gt ha
    have hlist : ∀ w : W,
        (List.range (A.N w)).filter (fun j => decide (A.t w j ≤ a)) = [] := by
      intro w
      have h : (List.range (A.N w)).filter (fun j => decide (A.t w j ≤ a)) = List.range 0 := by
        apply filter_range_eq_range (A.N w) 0 (Nat.zero_le _)
        intro j hj
        rw [decide_eq_true_iff]
        constructor
        · intro hle
          have hpos := (hord w j hj).1
          linarith
        · intro hlt; omega
      simpa using h
    have hperm : ∀ w : W, A.perm a w = 1 := by
      intro w
      simp [Data.perm, hlist w]
    have hfun : (fun w => g (A.perm a w)) = fun _ => g 1 := by
      funext w; rw [hperm w]
    rw [hfun]
    exact measurable_const

private def ceilDyadic (n : ℕ) (s : ℝ) : ℝ :=
  ((Int.ceil ((2:ℝ)^n * s) : ℤ) : ℝ) / (2:ℝ)^n

private lemma measurable_ceilDyadic (n : ℕ) : Measurable (ceilDyadic n) := by
  unfold ceilDyadic
  have h2 : Measurable (fun s : ℝ => ((2:ℝ)^n) * s) :=
    measurable_const.mul measurable_id
  have hc : Measurable (fun s : ℝ => Int.ceil (((2:ℝ)^n) * s)) :=
    Int.measurable_ceil.comp h2
  have hca : Measurable (fun s : ℝ => ((Int.ceil (((2:ℝ)^n) * s) : ℤ) : ℝ)) :=
    (measurable_of_countable (fun m : ℤ => (m:ℝ))).comp hc
  exact hca.div_const ((2:ℝ)^n)

private lemma ceilDyadic_ge (n : ℕ) (s : ℝ) : s ≤ ceilDyadic n s := by
  unfold ceilDyadic
  have h2 : 0 < (2:ℝ)^n := by positivity
  rw [le_div_iff₀ h2]
  have hc : (2:ℝ)^n * s ≤ ((Int.ceil ((2:ℝ)^n * s) : ℤ) : ℝ) := Int.le_ceil _
  simpa [mul_comm] using hc

private lemma ceilDyadic_lt (n : ℕ) (s : ℝ) :
    ceilDyadic n s < s + (1/2:ℝ)^n := by
  unfold ceilDyadic
  have h2 : 0 < (2:ℝ)^n := by positivity
  have hc : ((Int.ceil ((2:ℝ)^n * s) : ℤ) : ℝ) < (2:ℝ)^n * s + 1 :=
    Int.ceil_lt_add_one (((2:ℝ)^n) * s)
  have hdiv : ((Int.ceil ((2:ℝ)^n * s) : ℤ) : ℝ) / (2:ℝ)^n <
      ((2:ℝ)^n * s + 1) / (2:ℝ)^n := by
    exact div_lt_div_of_pos_right hc h2
  have hrew : ((2:ℝ)^n * s + 1) / (2:ℝ)^n = s + 1 / (2:ℝ)^n := by
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt h2)]
  rw [one_div_pow]
  exact hdiv.trans_eq hrew

private lemma ceilDyadic_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => ceilDyadic n s) atTop (𝓝 s) := by
  have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hshift : Tendsto (fun n : ℕ => s + (1/2:ℝ)^n) atTop (𝓝 s) := by
    simpa using hpow.const_add s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hshift
    (fun n => ceilDyadic_ge n s)
    (fun n => le_of_lt (ceilDyadic_lt n s))

lemma now_meas {d l : ℕ} {W : Type} [mW : MeasurableSpace W]
    (A : Data d l W) (hd : 0 < d) {ρ : Measure W} [IsProbabilityMeasure ρ]
    {M : ℝ} (hg : A.Good ρ M) :
    Measurable (fun z : ℝ × W => A.now z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  let g : PermR d l → ℝ := fun σ => ranks d l σ i
  let fn : ℕ → ℝ × W → ℝ :=
    fun n z => g (A.perm (ceilDyadic n z.1) z.2)
  have hfn : ∀ n, Measurable (fn n) := by
    intro n
    have hqmeas : Measurable (ceilDyadic n) := measurable_ceilDyadic n
    intro B hB
    have hpre : (fn n) ⁻¹' B =
        ⋃ m : ℤ,
          ((ceilDyadic n) ⁻¹' {((m:ℝ) / (2:ℝ)^n)}) ×ˢ
            ((fun w : W => g (A.perm (((m:ℝ) / (2:ℝ)^n)) w)) ⁻¹' B) := by
      ext z
      simp only [fn, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro hz
        refine ⟨Int.ceil ((2:ℝ)^n * z.1), ?_, ?_⟩
        · rfl
        · simpa [ceilDyadic] using hz
      · rintro ⟨m, hm, hz⟩
        rw [hm]
        exact hz
    rw [hpre]
    apply MeasurableSet.iUnion
    intro m
    apply MeasurableSet.prod
    · exact hqmeas (measurableSet_singleton _)
    · have hperm : @Measurable W ℝ (A.hist (((m:ℝ) / (2:ℝ)^n))) inferInstance
          (fun w => g (A.perm (((m:ℝ) / (2:ℝ)^n)) w)) :=
        perm_meas A hg.ord hd (((m:ℝ) / (2:ℝ)^n)) g
      exact (hperm.mono (hist_le A hg (((m:ℝ) / (2:ℝ)^n))) le_rfl) hB
  have hev : ∀ z : ℝ × W, ∀ᶠ n : ℕ in atTop,
      fn n z = g (A.perm z.1 z.2) := by
    intro z
    rcases z with ⟨s, w⟩
    have hsmall : ∀ᶠ n : ℕ in atTop,
        ∀ k < A.N w, s < A.t w k → ceilDyadic n s < A.t w k := by
      have hlim := ceilDyadic_tendsto s
      have hsmallSet : ∀ᶠ n : ℕ in atTop,
          ∀ k ∈ (Finset.range (A.N w) : Set ℕ),
            s < A.t w k → ceilDyadic n s < A.t w k := by
        refine (eventually_all_finite (Finset.range (A.N w)).finite_toSet).mpr ?_
        intro k hk
        have hkN : k < A.N w := by simpa using hk
        by_cases hst : s < A.t w k
        · exact (hlim.eventually (isOpen_Iio.mem_nhds hst)).mono (fun n hn _ => hn)
        · exact Eventually.of_forall (fun n hst' => absurd hst' hst)
      exact hsmallSet.mono (fun n hn k hkN hst => hn k (by simpa using hkN) hst)
    filter_upwards [hsmall] with n hn
    have hperm : A.perm (ceilDyadic n s) w = A.perm s w := by
      unfold Data.perm
      have hpred : ∀ j ∈ List.range (A.N w),
          decide (A.t w j ≤ ceilDyadic n s) = decide (A.t w j ≤ s) := by
        intro j hj
        have hjN := List.mem_range.mp hj
        have hiff : A.t w j ≤ ceilDyadic n s ↔ A.t w j ≤ s := by
          constructor
          · intro hle
            exact le_of_not_gt (fun hst => (not_lt_of_ge hle) (hn j hjN hst))
          · intro hle
            exact le_trans hle (ceilDyadic_ge n s)
        by_cases h : A.t w j ≤ s
        · have h' : A.t w j ≤ ceilDyadic n s := hiff.mpr h
          simp [h, h']
        · have h' : ¬ A.t w j ≤ ceilDyadic n s := fun hle => h (hiff.mp hle)
          simp [h, h']
      rw [List.filter_congr hpred]
    show g (A.perm (ceilDyadic n s) w) = g (A.perm s w)
    rw [hperm]
  have hcoord : Measurable (fun z : ℝ × W => g (A.perm z.1 z.2)) :=
    measurable_of_eventually hfn hev
  simpa [g, Data.now] using hcoord

end Remote

end
end

section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open scoped Classical BigOperators
noncomputable section

namespace Remote

abbrev Cyl {W ι X : Type*} (f : W → ι → X) : Set (Set W) :=
  insert ∅ (Set.range fun p : Finset ι × (ι → X) =>
    f ⁻¹' {g | ∀ i ∈ p.1, g i = p.2 i})

lemma measurableSet_pi_cyl {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : Finset ι × (ι → X)) :
    MeasurableSet {g : ι → X | ∀ i ∈ p.1, g i = p.2 i} := by
  classical
  induction p.1 using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hset : {g : ι → X | ∀ i ∈ insert a s, g i = p.2 i} =
        (fun g : ι → X => g a) ⁻¹' {p.2 a} ∩ {g : ι → X | ∀ i ∈ s, g i = p.2 i} := by
      ext g
      simp [Finset.mem_insert, forall_eq_or_imp]
    rw [hset]
    exact ((measurable_pi_apply a) (measurableSet_singleton (p.2 a))).inter ih

lemma comap_cyl {W ι X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X]
    (f : W → ι → X) :
    MeasurableSpace.comap f inferInstance =
      MeasurableSpace.generateFrom (Cyl f) := by
  classical
  have hpi : (inferInstance : MeasurableSpace (ι → X)) =
      MeasurableSpace.generateFrom {B : Set (ι → X) | ∃ i A, MeasurableSet A ∧
        (fun g : ι → X => g i) ⁻¹' A = B} :=
    MeasurableSpace.pi_eq_generateFrom_projections
  apply le_antisymm
  · conv_lhs => rw [hpi]
    rw [MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨B, ⟨i, A, hA, rfl⟩, rfl⟩
    have hset : f ⁻¹' ((fun g : ι → X => g i) ⁻¹' A) =
        ⋃ x : A, f ⁻¹' {g : ι → X | g i = x.1} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hw
        exact ⟨⟨f w i, hw⟩, rfl⟩
      · rintro ⟨x, hx⟩
        exact hx ▸ x.2
    change MeasurableSet[MeasurableSpace.generateFrom (Cyl f)] _
    rw [hset]
    apply MeasurableSet.iUnion
    intro x
    apply MeasurableSpace.measurableSet_generateFrom
    apply Or.inr
    refine ⟨({i}, fun _ => x.1), ?_⟩
    ext w
    simp
  · apply MeasurableSpace.generateFrom_le
    intro t ht
    rcases ht with rfl | ⟨p, rfl⟩
    · exact MeasurableSpace.measurableSet_comap.mpr ⟨∅, MeasurableSet.empty, rfl⟩
    · exact MeasurableSpace.measurableSet_comap.mpr
        ⟨{g : ι → X | ∀ i ∈ p.1, g i = p.2 i}, measurableSet_pi_cyl p, rfl⟩

lemma comap_cyl_curried {W ι κ X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X]
    (f : W → ι → κ → X) :
    MeasurableSpace.comap f inferInstance =
      MeasurableSpace.generateFrom
        (insert ∅ (Set.range fun p : Finset (ι × κ) × ((ι × κ) → X) =>
          f ⁻¹' {g : ι → κ → X | ∀ x ∈ p.1, g x.1 x.2 = p.2 x})) := by
  let cv := MeasurableEquiv.curry ι κ X
  let h : W → (ι × κ → X) := fun w x => f w x.1 x.2
  have hcomp : MeasurableSpace.comap f (inferInstance : MeasurableSpace (ι → κ → X)) =
      MeasurableSpace.comap h (inferInstance : MeasurableSpace (ι × κ → X)) := by
    change MeasurableSpace.comap f (inferInstance : MeasurableSpace (ι → κ → X)) =
      MeasurableSpace.comap (⇑cv.symm ∘ f) (inferInstance : MeasurableSpace (ι × κ → X))
    rw [← MeasurableSpace.comap_comp, cv.symm.measurableEmbedding.comap_eq]
  rw [hcomp, comap_cyl h]
  congr 1

lemma comap_curry {W ι κ X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    (f : W → ι → κ → X) :
    MeasurableSpace.comap f (inferInstance : MeasurableSpace (ι → κ → X)) =
      MeasurableSpace.comap (fun w x => f w x.1 x.2)
        (inferInstance : MeasurableSpace (ι × κ → X)) := by
  let cv := MeasurableEquiv.curry ι κ X
  change MeasurableSpace.comap f (inferInstance : MeasurableSpace (ι → κ → X)) =
    MeasurableSpace.comap (⇑cv.symm ∘ f) (inferInstance : MeasurableSpace (ι × κ → X))
  rw [← MeasurableSpace.comap_comp, cv.symm.measurableEmbedding.comap_eq]

lemma isPiSystem_Cyl {W ι X : Type*} (f : W → ι → X) : IsPiSystem (Cyl f) := by
  classical
  intro s hs t ht hne
  rcases hs with rfl | ⟨p, rfl⟩
  · simp at hne
  rcases ht with rfl | ⟨q, rfl⟩
  · simp at hne
  by_cases hconf : ∃ i, i ∈ p.1 ∧ i ∈ q.1 ∧ p.2 i ≠ q.2 i
  · have hempty :
        f ⁻¹' {g : ι → X | ∀ i ∈ p.1, g i = p.2 i} ∩
          f ⁻¹' {g : ι → X | ∀ i ∈ q.1, g i = q.2 i} = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, hq⟩
      rcases hconf with ⟨i, hip, hiq, hne'⟩
      exact hne' ((hp i hip).symm.trans (hq i hiq))
    rw [hempty] at hne
    exact absurd hne (by simp)
  · push Not at hconf
    let r2 : ι → X := fun i => if i ∈ p.1 then p.2 i else q.2 i
    have hset :
        f ⁻¹' {g : ι → X | ∀ i ∈ p.1, g i = p.2 i} ∩
          f ⁻¹' {g : ι → X | ∀ i ∈ q.1, g i = q.2 i} =
        f ⁻¹' {g : ι → X | ∀ i ∈ p.1 ∪ q.1, g i = r2 i} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hp, hq⟩ i hi
        rcases Finset.mem_union.mp hi with hip | hiq
        · simp [r2, hip, hp i hip]
        · by_cases hip : i ∈ p.1
          · simp [r2, hip, hp i hip, hconf i hip hiq]
          · simp [r2, hip, hq i hiq]
      · intro h
        constructor
        · intro i hip
          simpa [r2, hip] using h i (Finset.mem_union_left _ hip)
        · intro i hiq
          by_cases hip : i ∈ p.1
          · simpa [r2, hip, hconf i hip hiq] using h i (Finset.mem_union_left _ hip)
          · simpa [r2, hip] using h i (Finset.mem_union_right _ hiq)
    rw [hset]
    exact Or.inr ⟨(p.1 ∪ q.1, r2), rfl⟩

lemma good_countLaw {W : Type} [MeasurableSpace W] {ρ : Measure W}
    {d l : ℕ} {A : Data d l W} {M : ℝ} (hg : A.Good ρ M) :
    Usha409.countLaw M ρ A.num := by
  intro n u C k hC hu
  simpa [Usha409.poisMass, Measure.real, Finset.prod_div_distrib]
    using hg.law n u C k hC hu

lemma num_mono {W : Type} {d l : ℕ} (A : Data d l W) (w : W) (u : E d l)
    {C D : Set ℝ} (h : C ⊆ D) : A.num w u C ≤ A.num w u D := by
  change ((Finset.range (A.N w)).filter
    (fun k => A.e w k = u ∧ A.t w k ∈ C)).card ≤
    ((Finset.range (A.N w)).filter
      (fun k => A.e w k = u ∧ A.t w k ∈ D)).card
  apply Finset.card_le_card
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hjN, hje, hjt⟩
  exact Finset.mem_filter.mpr ⟨hjN, hje, h hjt⟩

lemma pick_tab_eq_num {W : Type} {d l : ℕ} (A : Data d l W) (τ : ℝ)
    {I : Type} [Fintype I] (Aset : I → Set ℝ)
    (hsub : ∀ i, Aset i ⊆ Set.Ioc 0 τ) (x : I) (u : E d l) (w : W) :
    A.num w u (Aset x) =
      Usha409.pick (Usha409.tab A.num τ Aset u w) x := by
  classical
  let s := (Finset.range (A.N w)).filter
    (fun j => A.e w j = u ∧ A.t w j ∈ Aset x)
  let r := Finset.univ.filter (fun c : I → Bool => c x = true)
  have hm : Set.MapsTo (fun j => Usha409.cellCode Aset (A.t w j))
      (s : Set ℕ) (r : Set (I → Bool)) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Usha409.cellCode] using (Finset.mem_filter.mp hj).2.2⟩
  have hcard : s.card =
      ∑ c ∈ Finset.univ.filter (fun c : I → Bool => c x = true),
        A.num w u (Usha409.piece τ Aset c) := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    apply Finset.sum_congr rfl
    intro c hc
    apply congrArg Finset.card
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_range, Usha409.piece,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hj, he, hx⟩, hcode⟩
      exact ⟨hj, he, hsub x hx, hcode⟩
    · rintro ⟨hj, he, _, hcode⟩
      have hh := (Finset.mem_filter.mp hc).2
      refine ⟨⟨hj, he, ?_⟩, hcode⟩
      simpa [Usha409.cellCode] using (congrFun hcode x).trans hh
  unfold Data.num
  change s.card = Usha409.pick (Usha409.tab A.num τ Aset u w) x
  rw [hcard, Usha409.pick]
  rfl


set_option maxHeartbeats 2000000 in
theorem indep_hist_future {W : Type} [MeasurableSpace W] {ρ : Measure W}
    [IsProbabilityMeasure ρ] {d l : ℕ} {A : Data d l W} {M a : ℝ}
    (hg : A.Good ρ M) (ha : 0 ≤ a) (haM : a ≤ M) (n : ℕ)
    (B : Fin n → Set ℝ)
    (hm : ∀ j, MeasurableSet (B j) ∧ B j ⊆ Set.Ioc a M)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ProbabilityTheory.Indep (A.hist a)
      (MeasurableSpace.comap
        (fun w (u : E d l) (j : Fin n) => A.num w u (B j)) inferInstance) ρ := by
  classical
  have hcount : Usha409.countLaw M ρ A.num := good_countLaw hg
  let F : W → E d l × ℚ → ℕ := fun w x =>
    A.num w x.1 (Set.Ioc 0 (min a (x.2:ℝ)))
  let T : W → E d l × Fin n → ℕ := fun w y => A.num w y.1 (B y.2)
  have hhist : A.hist a = MeasurableSpace.comap F inferInstance := by
    unfold Data.hist
    exact comap_curry (fun w (u : E d l) (q : ℚ) =>
      A.num w u (Set.Ioc 0 (min a (q:ℝ))))
  have hfuture : MeasurableSpace.comap
      (fun w (u : E d l) (j : Fin n) => A.num w u (B j)) inferInstance =
      MeasurableSpace.comap T inferInstance := by
    exact comap_curry (fun w (u : E d l) (j : Fin n) => A.num w u (B j))
  have hmeasF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro x
    exact hg.meas x.1 (Set.Ioc 0 (min a (x.2:ℝ))) measurableSet_Ioc
  have hmeasT : Measurable T := by
    apply measurable_pi_iff.mpr
    intro y
    exact hg.meas y.1 (B y.2) (hm y.2).1
  rw [hhist, hfuture]
  apply IndepSets.indep (m1 := MeasurableSpace.comap F inferInstance)
    (m2 := MeasurableSpace.comap T inferInstance)
    (p1 := Cyl F) (p2 := Cyl T)
    (Measurable.comap_le hmeasF) (Measurable.comap_le hmeasT)
    (isPiSystem_Cyl F) (isPiSystem_Cyl T)
    (comap_cyl F) (comap_cyl T)
  rw [IndepSets_iff]
  intro s t hs ht
  simp only [Cyl, Set.mem_insert_iff, Set.mem_range] at hs ht
  rcases hs with rfl | ⟨p, rfl⟩
  · simp
  rcases ht with rfl | ⟨q, rfl⟩
  · simp
  by_cases hinv : ∃ x, x ∈ p.1 ∧ min a (x.2:ℝ) ≤ 0 ∧ p.2 x ≠ 0
  · rcases hinv with ⟨x, hx, hle, hne⟩
    have hs_empty : F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x} = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hw
      apply hne
      have hempty : Set.Ioc (0:ℝ) (min a (x.2:ℝ)) = ∅ :=
        Set.Ioc_eq_empty (not_lt.mpr hle)
      have h0 : F w x = 0 := by
        change A.num w x.1 (Set.Ioc 0 (min a (x.2:ℝ))) = 0
        simp [Data.num, hempty]
      exact (hw x hx).symm.trans h0
    rw [hs_empty]
    simp
  have hno : ∀ x, x ∈ p.1 → min a (x.2:ℝ) ≤ 0 → p.2 x = 0 := by
    intro x hx hle
    by_contra hne
    exact hinv ⟨x, hx, hle, hne⟩
  let Spos : Finset (E d l × ℚ) := p.1.filter (fun x => 0 < min a (x.2:ℝ))
  have hs_eq : F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x} =
      {w | ∀ x ∈ Spos, F w x = p.2 x} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hw x hx
      exact hw x (Finset.mem_filter.mp hx).1
    · intro hw x hx
      by_cases hp : 0 < min a (x.2:ℝ)
      · exact hw x (Finset.mem_filter.mpr ⟨hx, hp⟩)
      · have hempty : Set.Ioc (0:ℝ) (min a (x.2:ℝ)) = ∅ :=
          Set.Ioc_eq_empty (not_lt.mpr (le_of_not_gt hp))
        have h0 : F w x = 0 := by
          change A.num w x.1 (Set.Ioc 0 (min a (x.2:ℝ))) = 0
          simp [Data.num, hempty]
        rw [h0, hno x hx (le_of_not_gt hp)]
  by_cases hSpos : Spos = ∅
  · have hs_univ : F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x} = Set.univ := by
      rw [hs_eq]
      ext w
      simp [hSpos]
    rw [hs_univ]
    simp
  have hneS : Spos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSpos
  let τ : ℝ := Spos.sup' hneS (fun x => min a (x.2:ℝ))
  have hτpos : 0 < τ := by
    obtain ⟨x0, hx0⟩ := hneS
    exact lt_of_lt_of_le (Finset.mem_filter.mp hx0).2
      (Finset.le_sup' (f := fun x : E d l × ℚ => min a (x.2:ℝ)) hx0)
  have hτa : τ ≤ a := by
    exact (Finset.sup'_le_iff hneS (fun x : E d l × ℚ => min a (x.2:ℝ))).mpr
      (fun x _ => min_le_left _ _)
  let I : Type := {x : E d l × ℚ // x ∈ Spos}
  let Aset : I → Set ℝ := fun i => Set.Ioc 0 (min a (i.1.2:ℝ))
  have hAmeas : ∀ i, MeasurableSet (Aset i) := fun i => measurableSet_Ioc
  have hAset_sub : ∀ i, Aset i ⊆ Set.Ioc 0 τ := by
    intro i
    exact Set.Ioc_subset_Ioc_right
      (Finset.le_sup' (f := fun x : E d l × ℚ => min a (x.2:ℝ)) i.2)
  let Ep : Finset (E d l) := Finset.univ.image (fun x : I => x.1.1)
  let Jp : Type := {z : E d l × (I → Bool) // z.1 ∈ Ep ∧
    ∃ x : I, x.1.1 = z.1 ∧ z.2 x = true}
  let Uidx : Type := {y : E d l × Fin n // y ∈ q.1}
  let l' : Uidx → ℕ := fun y => q.2 y.1
  let pickV : (Jp → ℕ) → I → ℕ := fun v x =>
    ∑ z : Jp, if z.1.1 = x.1.1 ∧ z.1.2 x = true then v z else 0
  let K : ℕ := Spos.sup' hneS (fun x => p.2 x)
  have hKbound : ∀ x, x ∈ Spos → p.2 x ≤ K := by
    intro x hx
    exact Finset.le_sup' (f := fun x : E d l × ℚ => p.2 x) hx
  have pick_eq_sum : ∀ (v : (I → Bool) → ℕ) (x : I),
      Usha409.pick v x = ∑ z : Jp,
        if z.1.1 = x.1.1 ∧ z.1.2 x = true then v z.1.2 else 0 := by
    intro v x
    rw [Usha409.pick, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun c hc => ⟨(x.1.1, c), ?_⟩) ?_ ?_ ?_ ?_
    · exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        ⟨x, rfl, (Finset.mem_filter.mp hc).2⟩⟩
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
        (Finset.mem_filter.mp hc).2⟩
    · intro a1 ha1 a2 ha2 heq
      have := congrArg (fun z : Jp => z.1.2) heq
      simpa using this
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hbe, hbt⟩
      refine ⟨b.1.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbt
      · apply Subtype.ext
        exact Prod.ext hbe.symm rfl
    · intro c hc
      rfl
  let V : Finset (Jp → ℕ) :=
    (Fintype.piFinset (fun _ : Jp => Finset.range (K + 1))).filter
      (fun v => ∀ x : I, pickV v x = p.2 x.1)
  let pastAtom : (Jp → ℕ) → Set W := fun v =>
    {w | ∀ z : Jp, A.num w z.1.1 (Usha409.piece τ Aset z.1.2) = v z}
  let futureAtom : Set W :=
    {w | ∀ y : Uidx, A.num w y.1.1 (B y.1.2) = l' y}
  have hUnionS : F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x} =
      ⋃ v ∈ V, pastAtom v := by
    rw [hs_eq]
    ext w
    constructor
    · intro hw
      let v : Jp → ℕ := fun z =>
        A.num w z.1.1 (Usha409.piece τ Aset z.1.2)
      have hvmem : v ∈ V := by
        apply Finset.mem_filter.mpr
        constructor
        · rw [Fintype.mem_piFinset]
          intro z
          rw [Finset.mem_range]
          obtain ⟨x, hxe, hxc⟩ := z.2.2
          have hsubx : Usha409.piece τ Aset z.1.2 ⊆ Aset x := by
            rintro t ⟨htIoc, hcode⟩
            have hcodex : Usha409.cellCode Aset t x = true := by
              simpa [hxc] using congrFun hcode x
            have htx : t ∈ Aset x := by
              simpa [Usha409.cellCode] using hcodex
            exact htx
          have hzx : A.num w z.1.1 (Usha409.piece τ Aset z.1.2) ≤ p.2 x.1 := by
            calc A.num w z.1.1 (Usha409.piece τ Aset z.1.2)
                ≤ A.num w z.1.1 (Aset x) := num_mono A w z.1.1 hsubx
              _ = A.num w x.1.1 (Aset x) := by rw [← hxe]
              _ = p.2 x.1 := hw x.1 x.2
          exact Nat.lt_succ_of_le (hzx.trans (hKbound x.1 x.2))
        · intro x
          let vtab : Jp → ℕ := fun z =>
            A.num w x.1.1 (Usha409.piece τ Aset z.1.2)
          have htab : pickV vtab x =
              Usha409.pick (Usha409.tab A.num τ Aset x.1.1 w) x := by
            rw [show pickV vtab x =
                ∑ z : Jp, if z.1.1 = x.1.1 ∧ z.1.2 x = true then
                  A.num w x.1.1 (Usha409.piece τ Aset z.1.2) else 0 from rfl]
            rw [← pick_eq_sum (fun c =>
              A.num w x.1.1 (Usha409.piece τ Aset c)) x]
            rfl
          have hvpv : pickV v x = pickV vtab x := by
            apply Finset.sum_congr rfl
            intro z hz
            by_cases hc : z.1.1 = x.1.1 ∧ z.1.2 x = true
            · simp only [hc]
              dsimp [v, vtab]
              rw [hc.1]
            · simp only [hc, ↓reduceIte]
          calc pickV v x = pickV vtab x := hvpv
            _ = Usha409.pick (Usha409.tab A.num τ Aset x.1.1 w) x := htab
            _ = A.num w x.1.1 (Aset x) :=
                (pick_tab_eq_num A τ Aset hAset_sub x x.1.1 w).symm
            _ = p.2 x.1 := hw x.1 x.2
      refine Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvmem, ?_⟩⟩
      intro z
      rfl
    · intro hw
      simp only [Set.mem_iUnion] at hw
      rcases hw with ⟨v, hv, hAt⟩
      have hgood := (Finset.mem_filter.mp hv).2
      intro x hx
      let i : I := ⟨x, hx⟩
      have htab : pickV (fun z : Jp =>
          A.num w i.1.1 (Usha409.piece τ Aset z.1.2)) i =
          Usha409.pick (Usha409.tab A.num τ Aset i.1.1 w) i := by
        rw [show pickV (fun z : Jp =>
            A.num w i.1.1 (Usha409.piece τ Aset z.1.2)) i =
            ∑ z : Jp, if z.1.1 = i.1.1 ∧ z.1.2 i = true then
              A.num w i.1.1 (Usha409.piece τ Aset z.1.2) else 0 from rfl]
        rw [← pick_eq_sum (fun c =>
          A.num w i.1.1 (Usha409.piece τ Aset c)) i]
        rfl
      have hvpv : pickV v i =
          pickV (fun z : Jp =>
            A.num w i.1.1 (Usha409.piece τ Aset z.1.2)) i := by
        apply Finset.sum_congr rfl
        intro z hz
        by_cases hc : z.1.1 = i.1.1 ∧ z.1.2 i = true
        · simp only [hc]
          rw [← hc.1]
          exact (hAt z).symm
        · simp only [hc, ↓reduceIte]
      calc F w x = A.num w i.1.1 (Aset i) := rfl
        _ = Usha409.pick (Usha409.tab A.num τ Aset i.1.1 w) i :=
            pick_tab_eq_num A τ Aset hAset_sub i i.1.1 w
        _ = pickV (fun z : Jp =>
              A.num w i.1.1 (Usha409.piece τ Aset z.1.2)) i := htab.symm
        _ = pickV v i := hvpv.symm
        _ = p.2 x := by simpa [i] using hgood i
  have ht_eq : T ⁻¹' {g | ∀ y ∈ q.1, g y = q.2 y} = futureAtom := by
    ext w
    constructor
    · intro h y
      exact h y.1 y.2
    · intro h y hy
      exact h ⟨y, hy⟩
  let edgeJ : Jp ⊕ Uidx → E d l := fun j => match j with
    | Sum.inl z => z.1.1
    | Sum.inr y => y.1.1
  let setJ : Jp ⊕ Uidx → Set ℝ := Sum.elim
    (fun z : Jp => Usha409.piece τ Aset z.1.2) (fun y : Uidx => B y.1.2)
  have hτM : τ ≤ M := hτa.trans haM
  have hAj : ∀ j : Jp ⊕ Uidx, MeasurableSet (setJ j) ∧
      setJ j ⊆ Set.Ioc 0 M := by
    intro j
    cases j with
    | inl z =>
      dsimp [setJ]
      have hp := Usha409.pieceSpec (β := τ) (A := Aset) hAmeas z.1.2
      exact ⟨hp.1, hp.2.trans (Set.Ioc_subset_Ioc_right hτM)⟩
    | inr y =>
      dsimp [setJ]
      have hy := hm y.1.2
      refine ⟨hy.1, ?_⟩
      intro t ht
      have ht' := hy.2 ht
      exact ⟨lt_of_le_of_lt ha ht'.1, ht'.2⟩
  have huJ : ∀ i j : Jp ⊕ Uidx, i ≠ j → edgeJ i = edgeJ j →
      Disjoint (setJ i) (setJ j) := by
    intro i j hij heq
    cases i with
    | inl z =>
      cases j with
      | inl z' =>
        dsimp [edgeJ, setJ] at heq ⊢
        have hcc : z.1.2 ≠ z'.1.2 := by
          intro hc
          apply hij
          have hz : z = z' := Subtype.ext (Prod.ext heq hc)
          exact congrArg Sum.inl hz
        exact Usha409.pieceDisj (β := τ) (A := Aset) hcc
      | inr y =>
        dsimp [setJ]
        rw [Set.disjoint_left]
        intro t htp htb
        have hta : t ≤ a := htp.1.2.trans hτa
        exact (lt_of_le_of_lt hta ((hm y.1.2).2 htb).1).false
    | inr y =>
      cases j with
      | inl z =>
        dsimp [setJ]
        rw [Set.disjoint_left]
        intro t htb htp
        have hta : t ≤ a := htp.1.2.trans hτa
        exact (lt_of_le_of_lt hta ((hm y.1.2).2 htb).1).false
      | inr y' =>
        dsimp [edgeJ, setJ] at heq ⊢
        have hjne : y.1.2 ≠ y'.1.2 := by
          intro hjeq
          apply hij
          have hy : y = y' := Subtype.ext (Prod.ext heq hjeq)
          exact congrArg Sum.inr hy
        exact hd y.1.2 y'.1.2 hjne
  have hevent_eq : ∀ (v : Jp → ℕ) (l : Uidx → ℕ),
      {w | ∀ j : Jp ⊕ Uidx,
        A.num w (edgeJ j) (setJ j) = Sum.elim v l j} =
      {w | ∀ z : Jp,
        A.num w z.1.1 (Usha409.piece τ Aset z.1.2) = v z} ∩
      {w | ∀ y : Uidx, A.num w y.1.1 (B y.1.2) = l y} := by
    intro v l
    ext w
    constructor
    · intro h
      constructor
      · intro z
        exact h (Sum.inl z)
      · intro y
        exact h (Sum.inr y)
    · rintro ⟨hp, hf⟩ j
      cases j with
      | inl z => exact hp z
      | inr y => exact hf y
  have hclock : ∀ (v : Jp → ℕ) (l : Uidx → ℕ),
      ρ.real {w | ∀ j : Jp ⊕ Uidx,
        A.num w (edgeJ j) (setJ j) = Sum.elim v l j} =
      (∏ z : Jp,
        Usha409.poisMass (Usha409.piece τ Aset z.1.2) (v z)) *
      (∏ y : Uidx, Usha409.poisMass (B y.1.2) (l y)) := by
    intro v l
    have h := Usha409.clockAtom hcount edgeJ setJ (Sum.elim v l) hAj huJ
    rw [h, Fintype.prod_sum_type]
    simp [setJ]
  let edgeP : Jp → E d l := fun z => z.1.1
  let setP : Jp → Set ℝ := fun z => Usha409.piece τ Aset z.1.2
  have hAP : ∀ z : Jp, MeasurableSet (setP z) ∧
      setP z ⊆ Set.Ioc 0 M := by
    intro z
    have hp := Usha409.pieceSpec (β := τ) (A := Aset) hAmeas z.1.2
    exact ⟨hp.1, hp.2.trans (Set.Ioc_subset_Ioc_right hτM)⟩
  have huP : ∀ i j : Jp, i ≠ j → edgeP i = edgeP j →
      Disjoint (setP i) (setP j) := by
    intro i j hij heq
    dsimp [edgeP, setP] at heq ⊢
    have hcc : i.1.2 ≠ j.1.2 := by
      intro hc
      apply hij
      exact Subtype.ext (Prod.ext heq hc)
    exact Usha409.pieceDisj (β := τ) (A := Aset) hcc
  have hclockPast : ∀ v : Jp → ℕ, ρ.real (pastAtom v) =
      ∏ z : Jp, Usha409.poisMass (Usha409.piece τ Aset z.1.2) (v z) := by
    intro v
    have h := Usha409.clockAtom hcount edgeP setP v hAP huP
    simpa [pastAtom, edgeP, setP] using h
  let edgeF : Uidx → E d l := fun y => y.1.1
  let setF : Uidx → Set ℝ := fun y => B y.1.2
  have hAF : ∀ y : Uidx, MeasurableSet (setF y) ∧
      setF y ⊆ Set.Ioc 0 M := by
    intro y
    have hy := hm y.1.2
    refine ⟨hy.1, ?_⟩
    intro t ht
    have ht' := hy.2 ht
    exact ⟨lt_of_le_of_lt ha ht'.1, ht'.2⟩
  have huF : ∀ i j : Uidx, i ≠ j → edgeF i = edgeF j →
      Disjoint (setF i) (setF j) := by
    intro i j hij heq
    have hjne : i.1.2 ≠ j.1.2 := by
      intro hjeq
      apply hij
      exact Subtype.ext (Prod.ext heq hjeq)
    exact hd i.1.2 j.1.2 hjne
  have hclockFuture : ρ.real futureAtom =
      ∏ y : Uidx, Usha409.poisMass (B y.1.2) (l' y) := by
    have h := Usha409.clockAtom hcount edgeF setF l' hAF huF
    simpa [futureAtom, edgeF, setF] using h
  have hpast_meas : ∀ v : Jp → ℕ, MeasurableSet (pastAtom v) := by
    intro v
    have hset : pastAtom v = ⋂ z : Jp,
        (fun w => A.num w z.1.1 (Usha409.piece τ Aset z.1.2)) ⁻¹' {v z} := by
      ext w
      simp only [pastAtom, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
    rw [hset]
    apply MeasurableSet.iInter
    intro z
    exact (hg.meas z.1.1 _ (Usha409.pieceSpec (β := τ) (A := Aset)
      hAmeas z.1.2).1) (measurableSet_singleton (v z))
  have hfuture_meas : MeasurableSet futureAtom := by
    have hset : futureAtom = ⋂ y : Uidx,
        (fun w => A.num w y.1.1 (B y.1.2)) ⁻¹' {l' y} := by
      ext w
      simp only [futureAtom, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
    rw [hset]
    apply MeasurableSet.iInter
    intro y
    exact (hg.meas y.1.1 _ (hm y.1.2).1)
      (measurableSet_singleton (l' y))
  have hdisjPast : Set.PairwiseDisjoint (↑V) pastAtom := by
    intro v hv v' hv' hne
    change Disjoint (pastAtom v) (pastAtom v')
    rw [Set.disjoint_left]
    intro w hw hw'
    apply hne
    funext z
    exact (hw z).symm.trans (hw' z)
  have hdisjJoint : Set.PairwiseDisjoint (↑V)
      (fun v => pastAtom v ∩ futureAtom) := by
    intro v hv v' hv' hne
    exact (hdisjPast hv hv' hne).mono Set.inter_subset_left Set.inter_subset_left
  have hsumPast : ρ.real (⋃ v ∈ V, pastAtom v) =
      ∑ v ∈ V, ∏ z : Jp,
        Usha409.poisMass (Usha409.piece τ Aset z.1.2) (v z) := by
    rw [measureReal_biUnion_finset hdisjPast (fun v hv => hpast_meas v)
      (fun v hv => measure_ne_top ρ _)]
    apply Finset.sum_congr rfl
    intro v hv
    exact hclockPast v
  have hinter_eq : F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x} ∩
      T ⁻¹' {g | ∀ y ∈ q.1, g y = q.2 y} =
      ⋃ v ∈ V, (pastAtom v ∩ futureAtom) := by
    rw [hUnionS, ht_eq]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨v, hv, hp⟩, hf⟩
      exact ⟨v, hv, hp, hf⟩
    · rintro ⟨v, hv, hp, hf⟩
      exact ⟨⟨v, hv, hp⟩, hf⟩
  have hsumJoint : ρ.real (⋃ v ∈ V, (pastAtom v ∩ futureAtom)) =
      ∑ v ∈ V, (∏ z : Jp,
        Usha409.poisMass (Usha409.piece τ Aset z.1.2) (v z)) *
        (∏ y : Uidx, Usha409.poisMass (B y.1.2) (l' y)) := by
    rw [measureReal_biUnion_finset hdisjJoint
      (fun v hv => (hpast_meas v).inter hfuture_meas)
      (fun v hv => measure_ne_top ρ _)]
    apply Finset.sum_congr rfl
    intro v hv
    have h := hclock v l'
    rwa [hevent_eq v l'] at h
  have hreal : ρ.real (F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x} ∩
      T ⁻¹' {g | ∀ y ∈ q.1, g y = q.2 y}) =
      ρ.real (F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x}) *
      ρ.real (T ⁻¹' {g | ∀ y ∈ q.1, g y = q.2 y}) := by
    calc ρ.real (F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x} ∩
          T ⁻¹' {g | ∀ y ∈ q.1, g y = q.2 y})
        = ρ.real (⋃ v ∈ V, (pastAtom v ∩ futureAtom)) := by rw [hinter_eq]
      _ = ∑ v ∈ V, (∏ z : Jp,
            Usha409.poisMass (Usha409.piece τ Aset z.1.2) (v z)) *
            (∏ y : Uidx, Usha409.poisMass (B y.1.2) (l' y)) := hsumJoint
      _ = (∑ v ∈ V, ∏ z : Jp,
            Usha409.poisMass (Usha409.piece τ Aset z.1.2) (v z)) *
            (∏ y : Uidx, Usha409.poisMass (B y.1.2) (l' y)) := by
          rw [Finset.sum_mul]
      _ = ρ.real (⋃ v ∈ V, pastAtom v) * ρ.real futureAtom := by
          rw [hsumPast, hclockFuture]
      _ = ρ.real (F ⁻¹' {g | ∀ x ∈ p.1, g x = p.2 x}) *
          ρ.real (T ⁻¹' {g | ∀ y ∈ q.1, g y = q.2 y}) := by
          rw [hUnionS, ht_eq]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ _)
    (ENNReal.mul_ne_top (measure_ne_top ρ _) (measure_ne_top ρ _))).mp ?_
  rw [ENNReal.toReal_mul]
  exact hreal

theorem indep_integral_factor {W : Type} [MeasurableSpace W] {ρ : Measure W}
    [IsProbabilityMeasure ρ] {d l : ℕ} {A : Data d l W} {M a : ℝ}
    (hg : A.Good ρ M) (ha : 0 ≤ a) (haM : a ≤ M) (n : ℕ)
    (B : Fin n → Set ℝ)
    (hm : ∀ j, MeasurableSet (B j) ∧ B j ⊆ Set.Ioc a M)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (H : W → ℝ) (hH : @Measurable W ℝ (A.hist a) inferInstance H)
    (G : (E d l → Fin n → ℕ) → ℝ) (hG : Measurable G) :
    ∫ w, H w * G (fun (u : E d l) (j : Fin n) => A.num w u (B j)) ∂ρ =
      (∫ w, H w ∂ρ) *
        (∫ w, G (fun (u : E d l) (j : Fin n) => A.num w u (B j)) ∂ρ) := by
  classical
  let table : W → (E d l → Fin n → ℕ) := fun w u j => A.num w u (B j)
  have hind : Indep (A.hist a)
      (MeasurableSpace.comap table inferInstance) ρ := by
    simpa [table] using indep_hist_future hg ha haM n B hm hd
  have htable : Measurable table := by
    rw [measurable_pi_iff]
    intro u
    rw [measurable_pi_iff]
    intro j
    exact hg.meas u (B j) (hm j).1
  have hhist_le : A.hist a ≤ (inferInstance : MeasurableSpace W) := by
    change MeasurableSpace.comap (fun w (u : E d l) (q : ℚ) =>
      A.num w u (Set.Ioc 0 (min a (q : ℝ)))) inferInstance ≤ _
    apply Measurable.comap_le
    rw [measurable_pi_iff]
    intro u
    rw [measurable_pi_iff]
    intro q
    exact hg.meas u _ measurableSet_Ioc
  have hHm : Measurable H := hH.mono hhist_le le_rfl
  have hXY : IndepFun H (fun w => G (table w)) ρ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    exact (Indep_iff _ _ ρ).mp hind _ _ (hH hs)
      ⟨G ⁻¹' t, hG ht, rfl⟩
  have hint := hXY.integral_fun_mul_eq_mul_integral hHm.aestronglyMeasurable
    (hG.comp htable).aestronglyMeasurable
  simpa [table] using hint
end Remote
end
end
