import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling
import Conjectures.EdgePublic.TothTorusCutoffError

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

lemma marginal (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (_hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (W0 : Type) [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E d l) (t : ℕ → W0 → ℕ → ℝ) :
    let num := fun l w (u : E d l) (A : Set ℝ) =>
      ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
    (∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
      (∀ j, j < k → t l w j < t l w k)) →
    (∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
    (∀ l n (u : Fin n → E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
      ∏ i, let v := (MeasureTheory.volume (A i)).toReal
           Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
    let run := fun l w n =>
      ((List.range n).map (fun j => step d l (e l w j))).reverse.prod
    let endp := fun l w => run l w (N l w)
    ∀ (l : ℕ) (g : Equiv.Perm (X d l) → ℝ), Measurable (fun w => g (endp l w)) ∧
      (∫ w, g (endp l w) ∂ρ) = avg d l β g := by
  intro num ht hm hp run endp l g
  have hd0 : 0 < d := by omega
  let C (K : ℕ) (w : W0) (u : E d l) (i : Fin K) := num l w u (slot β K i)
  let G (K : ℕ) (c : E d l → Fin K → ℕ) := g (decode hd0 K c)
  let Z (K : ℕ) (w : W0) := decode hd0 K (C K w)
  have mc (K : ℕ) : Measurable (C K) :=
    Measurable.of_eval fun u => Measurable.of_eval fun i => hm l u _ measurableSet_Ioc
  have mg (K : ℕ) : Measurable (G K) := measurable_of_countable _
  have mz (K : ℕ) : Measurable (fun w => g (Z K w)) := (mg K).comp (mc K)
  have hev (w : W0) : ∀ᶠ K : ℕ in atTop, Z K w = endp l w :=
    eventual_decode hd0 hβ (N l w) (e l w) (t l w) (ht l w)
  refine ⟨measurable_eventual _ _ mz (fun w => (hev w).mono fun K hK => congrArg g hK), ?_⟩
  have heq (n : ℕ) : (∫ w, g (Z (n+1) w) ∂ρ) = TothDust.sliceAvg d l (n+1) β g := by
    have hl : ρ.map (C (n+1)) = μ.map (cells (l := l) β (n+1) bells) :=
      cells_law hβ μ bells hMeas hPois ρ (num l) (hm l) (hp l) _
    change (∫ w, G (n+1) (C (n+1) w) ∂ρ) = _
    rw [← integral_map (mc _).aemeasurable (mg _).aestronglyMeasurable, hl,
      integral_map (cells_meas β (n+1) hMeas).aemeasurable (mg _).aestronglyMeasurable]
    exact decode_integral hd0 hβ μ bells hMeas hPois g (n+1) (Nat.succ_pos n)
  have hlim := integral_eventual ρ g (endp l) Z mz hev
  simp_rw [heq] at hlim
  exact tendsto_nhds_unique hlim (TothDust.tendsto_sliceEdgePerm_avg hβ g)

end Usha409

namespace Usha409
open MeasureTheory

lemma varianceBound {W : Type} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    {X : Type} [Fintype X] [Nonempty X] (m : ℕ) (Y : X → W → ℝ) (F : W → ℝ)
    (a c : ℝ) (hY : ∀ i, Measurable (Y i)) (hF : Measurable F)
    (hYb : ∀ i w, |Y i w| ≤ 1) (hFb : ∀ w, |F w| ≤ 1)
    (ha : ∀ i, (∫ w, Y i w ∂ρ) = a) (hc : ∀ i, (∫ w, Y i w * F w ∂ρ) = c)
    (hbad : ∀ i, ∃ B : Finset X, B.card ≤ m*m ∧
      ∀ j ∉ B, (∫ w, Y i w * Y j w ∂ρ) = a*a) :
    |c-a*(∫ w, F w ∂ρ)| ≤ 2 * (m:ℝ) / Real.sqrt (Fintype.card X : ℝ) := by
  classical
  let N := (Fintype.card X : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have integ (f : W → ℝ) (hf : Measurable f) (hb : ∀ w, |f w| ≤ 1) :
      Integrable f ρ := Integrable.of_bound hf.aestronglyMeasurable 1
        (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (hb w))
  have prod (i) (f : W → ℝ) (hf : Measurable f) (hb : ∀ w, |f w| ≤ 1) :
      Integrable (fun w => Y i w * f w) ρ := by
    refine integ _ ((hY i).mul hf) fun w => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb w)).trans (hYb i w)
  let Z (i : X) (w : W) := Y i w - a
  let S (w : W) := ∑ i, Z i w
  have centered (i j : X) :
      Integrable (fun w => Z i w * Z j w) ρ ∧
      (∫ w, Z i w * Z j w ∂ρ) = (∫ w, Y i w * Y j w ∂ρ) - a*a := by
    have hi := integ _ (hY i) (hYb i)
    have hj := integ _ (hY j) (hYb j)
    have hp := prod i _ (hY j) (hYb j)
    simp only [Z, mul_sub, sub_mul]
    constructor
    · exact (hp.sub' (hj.const_mul a)).sub' ((hi.mul_const a).sub' (integrable_const (a*a)))
    rw [integral_sub (hp.sub' (hj.const_mul a)) ((hi.mul_const a).sub' (integrable_const (a*a))),
      integral_sub hp (hj.const_mul a), integral_sub (hi.mul_const a) (integrable_const (a*a)),
      integral_const_mul, integral_mul_const, ha, ha]
    simp
  have row (i : X) :
      Integrable (fun w => Z i w * S w) ρ ∧
      (∫ w, Z i w * S w ∂ρ) ≤ (m:ℝ)^2 := by
    obtain ⟨B, hcard, good⟩ := hbad i
    simp only [S, Finset.mul_sum]
    have hi (j : X) (_ : j ∈ Finset.univ) := (centered i j).1
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi]
    calc
      _ ≤ ∑ j : X, if j ∈ B then (1:ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [(centered i j).2]
        split
        · have hb : (∫ w, Y i w * Y j w ∂ρ) ≤ 1 := by
            have h := integral_mono (prod i _ (hY j) (hYb j)) (integrable_const (1:ℝ))
              (fun w => (le_abs_self (Y i w * Y j w)).trans (by
                rw [abs_mul]
                exact (mul_le_of_le_one_right (abs_nonneg _) (hYb j w)).trans (hYb i w)))
            simpa using h
          exact (sub_le_self _ (mul_self_nonneg a)).trans hb
        · rename_i hnB
          rw [good j hnB, sub_self]
      _ ≤ _ := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, sq]
        exact_mod_cast hcard
  have var : Integrable (fun w => (S w)^2) ρ ∧
      (∫ w, (S w)^2 ∂ρ) ≤ N * (m:ℝ)^2 := by
    have eq (w : W) : (S w)^2 = ∑ i, Z i w * S w := by rw [← Finset.sum_mul, sq]
    simp only [eq]
    have hi (i : X) (_ : i ∈ Finset.univ) := (row i).1
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi]
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => (row i).2).trans_eq (by simp [N])
  let D := c - a * (∫ w, F w ∂ρ)
  let t := N * D
  have cov : Integrable (fun w => S w * F w) ρ ∧ (∫ w, S w * F w ∂ρ) = t := by
    have hfa := (integ _ hF hFb).const_mul a
    have hi (i : X) (_ : i ∈ Finset.univ) := (prod i _ hF hFb).sub' hfa
    simp only [S, Finset.sum_mul, Z, sub_mul]
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi]
    have eval (i : X) : (∫ w, Y i w * F w - a * F w ∂ρ) = D := by
      rw [integral_sub (prod i _ hF hFb) hfa, integral_const_mul, hc]
    simp only [eval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hsq : t^2 ≤ N * (m:ℝ)^2 := by
    have lo := (cov.1.const_mul (2*t)).sub' (integrable_const (t^2))
    have e : ∀ w, 2*t*(S w*F w) - t^2 ≤ (S w)^2 := by
      intro w
      have h := mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).mpr (hFb w)) (sq_nonneg t)
      nlinarith only [sq_nonneg (S w - t*F w),h]
    have hi := (integral_mono lo var.1 e).trans var.2
    rw [integral_sub (cov.1.const_mul (2*t)) (integrable_const (t^2)), integral_const_mul,
      cov.2, integral_const] at hi
    simp only [probReal_univ, one_smul] at hi
    linarith
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  change |D| ≤ 2 * (m:ℝ) / Real.sqrt N
  rw [le_div_iff₀ hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, Real.sq_sqrt hn.le]
  have h : D^2 * N ≤ (m:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hn
    exact (show N * (D^2 * N) = t^2 by unfold t; ring).le.trans hsq
  exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) m]) _)

end Usha409

namespace Usha409
open MeasureTheory RefreshPath
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
open scoped Classical

lemma stickSorted {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    ranksK k π = TothMixing.multisetToY k (TothMixing.cycMultiset π) := by
  let scale (x : ℕ) := (x : ℝ) / k
  have hmono : StrictMono scale := fun _ _ h =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (Nat.cast_pos.mpr hk)
  let M := TothMixing.cycMultiset π
  have hmap : M.map scale = (cyclesOf π).val.map (fun C => (C.card : ℝ) / k) := by
    unfold M
    rw [TothMixing.cycMultiset_eq_cycles_map, Multiset.map_map]
    rfl
  funext i
  rw [ranksK_eq_descRank_cyclesOf hk, ← hmap]
  unfold descRank
  have he := Multiset.map_sort scale M (· ≥ ·) (· ≥ ·) (fun _ _ _ _ => hmono.le_iff_le.symm)
  rw [← he]
  have hz : scale 0 = 0 := by simp [scale]
  have h := List.getD_map (M.sort (· ≥ ·)) 0 (n := i) scale
  rw [hz] at h
  exact h

lemma stickRemainder {u : ℕ → ℝ} (hu : ∀ i, 0 < u i ∧ u i < 1) (m : ℕ) :
    remainder u m ∈ Set.Icc (0:ℝ) 1 := by
  have hh (i : ℕ) : 0 ≤ 1 - u i := sub_nonneg.mpr (hu i).2.le
  refine ⟨Finset.prod_nonneg fun i _ => hh i, ?_⟩
  exact Finset.prod_le_one₀ (fun i _ => hh i) (fun i _ => sub_le_self _ (hu i).1.le)

-- The finite coupling is TothMixing.d1_stickList_gem. We only need the
-- maximum coordinate error, so use the order statistic contraction directly.
lemma stickCoordinate {k : ℕ} (hk : 0 < k) (m : ℕ) (u p : ℕ → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hp : Antitone p ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, p i = u (e i) * ∏ j ∈ Finset.range (e i), (1-u j)) (i : ℕ) :
    |TothMixing.multisetToY k (TothMixing.stickList k u) i - p i| ≤
      2 * (m:ℝ) / k + 2 * remainder u m := by
  obtain ⟨ha,e,h⟩ := hp
  let y := fun j => u j * remainder u j
  have hy (j) : y j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu j).1.le (stickRemainder hu j).1,
      (mul_le_of_le_one_right (hu j).1.le (stickRemainder hu j).2).trans (hu j).2.le⟩
  have hp' : p = rank y := by
    have pe : p = y ∘ e := funext h
    have pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1 := fun j => pe.symm ▸ hy (e j)
    exact (rank_fixed ha (fun j => (pb j).1) (fun j => (pb j).2)).symm.trans
      ((congrArg rank pe).trans (rank_perm y e))
  let l := TothMixing.stickList k u
  let x := fun j => (l.getD j 0 : ℝ)
  have hx : Summable x := by
    apply summable_of_ne_finset_zero (s := Finset.range l.length)
    intro j hj
    unfold x
    rw [List.getD_eq_default l 0 (not_lt.mp (mt Finset.mem_range.mpr hj)), Nat.cast_zero]
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hxl (j) : x j / k ≤ 1 := by
    rw [div_le_one hkr, show x j = (l.getD j 0 : ℝ) by rfl, Nat.cast_le]
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (List.le_sum_of_mem (List.getElem_mem hj)).trans_eq (TothMixing.stickList_sum k u)
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
      exact hk.le
  have hs : Summable (fun j => |x j - (k:ℝ)*y j|) :=
    (hx.sub ((TothMixing.gem_summable_and_le_one hu).1.mul_left (k:ℝ))).abs
  have hnn := (stickRemainder hu m).1
  rw [hp', ← TothMixing.rank_list_eq_multisetToY hk _ (TothMixing.stickList_sum k u)]
  apply TothMixing.rank_close_any (by positivity) hxl (fun j => (hy j).2) _ i
  intro j
  calc
    _ = |x j - (k:ℝ)*y j| / k := by
      rw [← show |(x j - (k:ℝ)*y j) / k| = |x j - (k:ℝ)*y j| / k by
        rw [abs_div, abs_of_pos hkr]]
      rw [sub_div, mul_div_cancel_left₀ _ hkr.ne']
    _ ≤ (2 * (m:ℝ) + 2 * k * remainder u m) / k :=
      div_le_div_of_nonneg_right ((hs.le_tsum j fun _ _ => abs_nonneg _).trans
        (TothMixing.d1_stickList_gem m k u hu)) hkr.le
    _ = _ := by rw [add_div]; field_simp

lemma stickMean {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {U : Θ → ℕ → ℝ} (hU : Measurable U)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) (m : ℕ) :
    Integrable (fun θ => remainder (U θ) m) ν ∧
      (∫ θ, remainder (U θ) m ∂ν) = (1 / 2 : ℝ) ^ m := by
  constructor
  · have hm : Measurable (fun θ => remainder (U θ) m) :=
      Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j).comp hU)
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact ae_of_all _ fun θ => by
      have hs := stickRemainder (hu θ) m
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
  let T := fun (θ : Θ) (i : Fin m) => U θ i.val
  let F := fun v : Fin m → ℝ => ∏ i, (1 - v i)
  have ht : Measurable T := measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hU
  have hf : Continuous F := by unfold F; fun_prop
  have hI : (∫ x : ℝ, 1 - x ∂TothMixing.unif1) = 1/2 := by
    rw [TothMixing.unif1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun x => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  calc
    _ = ∫ θ, F (T θ) ∂ν := integral_congr_ae (ae_of_all _ fun θ =>
      (Fin.prod_univ_eq_prod_range (fun i => 1 - U θ i) m).symm)
    _ = ∫ v, F v ∂(ν.map T) :=
      (integral_map ht.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [show ν.map T = TothMixing.unifN m from TothMixing.law_U_fin hU hu hlaw m]
      unfold F TothMixing.unifN
      rw [integral_fintype_prod_eq_prod (fun _ : Fin m => fun x : ℝ => 1 - x)]
      simp [hI]

lemma stickRate {k : ℕ} (hk : 0 < k) :
    let m := ⌊Real.sqrt (k:ℝ)⌋₊
    2 * (m:ℝ) / k + 2 * (1 / 2 : ℝ) ^ m ≤ 8 / Real.sqrt (k:ℝ) := by
  intro m
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hs := Real.sqrt_pos.mpr hk'
  have h1 : 2 * (m:ℝ) / k ≤ 2 / Real.sqrt (k:ℝ) := by
    rw [div_le_div_iff₀ hk' hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.floor_le hs.le) hs.le).trans_eq
        (Real.mul_self_sqrt hk'.le)) (by norm_num)
  have h2 : Real.sqrt (k:ℝ) ≤ (2:ℝ)^m := by
    refine (Nat.lt_floor_add_one (Real.sqrt (k:ℝ))).le.trans ?_
    exact_mod_cast (show m + 1 ≤ 2^m from Nat.lt_two_pow_self)
  have h3 : (1/2:ℝ)^m ≤ 1 / Real.sqrt (k:ℝ) := by
    rw [one_div, inv_pow, one_div]
    exact inv_anti₀ hs h2
  calc
    _ ≤ 2 / Real.sqrt (k:ℝ) + 2 * (1 / Real.sqrt (k:ℝ)) :=
      (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    _ = 4 / Real.sqrt (k:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hs.le

lemma stickAvg (k : ℕ) (hk : 16 ≤ k) (η : ℝ) (hη : 0 ≤ η) (huη : η ≤ 1)
    (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) (hmg : Measurable g) :
    |unifK k (fun π => g (fun i => η * ranksK k π i)) -
      ∫ θ, g (fun i => η * P θ i) ∂ν| ≤ 8 / Real.sqrt (k : ℝ) := by
  have hk0 : 0 < k := by omega
  let m := ⌊Real.sqrt (k:ℝ)⌋₊
  let F (L : Multiset ℕ) := g (fun i => η * TothMixing.multisetToY k L i)
  let A (θ : Θ) := F (TothMixing.stickList k (U θ))
  let B (θ : Θ) := g (fun i => η * P θ i)
  have HA : unifK k (fun π => g (fun i => η * ranksK k π i)) = ∫ θ, A θ ∂ν := by
    unfold A
    rw [TothMixing.integral_stickList_eq_EN hU hu hlaw k F]
    simp only [unifK, TothMixing.EN, one_div, stickSorted hk0, F]
  have ai : Integrable A ν := by
    have hm : Measurable A := by
      have hh := (TothMixing.stickListFin_measurable k F).comp
        (measurable_pi_iff.mpr (fun i : Fin k => (measurable_pi_apply i.val).comp hU))
      simpa only [Function.comp_def, TothMixing.stickListFin_eq] using hh
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun θ =>
      (Real.norm_eq_abs _).trans_le (hg.1 _))
  have bi : Integrable B ν := by
    have hm : Measurable B := hmg.comp (measurable_pi_iff.mpr fun i =>
      measurable_const.mul ((measurable_pi_apply i).comp hP))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun θ =>
      (Real.norm_eq_abs _).trans_le (hg.1 _))
  have err (θ : Θ) : |A θ - B θ| ≤ 2 * (m:ℝ) / k + 2 * remainder (U θ) m := by
    apply hg.2
    intro i
    rw [← mul_sub, abs_mul, abs_of_nonneg hη]
    exact (mul_le_of_le_one_left (abs_nonneg _) huη).trans
      (stickCoordinate hk0 m (U θ) (P θ) (hu θ) (hp θ) i)
  obtain ⟨ir, er⟩ := stickMean hU hu hlaw m
  rw [HA]
  change |(∫ θ, A θ ∂ν) - ∫ θ, B θ ∂ν| ≤ _
  rw [← integral_sub ai bi]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ θ, 2 * (m:ℝ) / k + 2 * remainder (U θ) m ∂ν :=
      integral_mono_ae (ai.sub bi).abs ((integrable_const _).add (ir.const_mul 2))
        (ae_of_all _ err)
    _ = 2 * (m:ℝ) / k + 2 * (1/2:ℝ)^m := by
      rw [integral_add (integrable_const _) (ir.const_mul 2), integral_const_mul, er]
      simp
    _ ≤ _ := stickRate hk0

end Usha409

namespace Usha409

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel SymRankBasics WindowParamsQ31 WindowCouplingQ31 LocalRateAndBoxQ3 CycleWindowQ14
open scoped Classical

lemma clockUnif (k : ℕ) (f : Equiv.Perm (Fin k) → ℝ) (a : ℝ)
    (h : ∀ σ, |f σ| ≤ a) : |unifK k f| ≤ a := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (unifK_const k (-a)).symm.le.trans (unifK_mono fun σ => (abs_le.mp (h σ)).1)
  · exact (unifK_mono fun σ => (abs_le.mp (h σ)).2).trans (unifK_const k a).le

lemma clockChange (k : ℕ) (g : (ℕ → ℝ) → ℝ) (hg : bl g) (s t : ℝ) :
    |unifK k (fun π => g (fun i => s * ranksK k π i)) -
      unifK k (fun π => g (fun i => t * ranksK k π i))| ≤ |s - t| := by
  rw [← unifK_sub]
  apply clockUnif
  intro π
  apply hg.2
  intro i
  rw [← sub_mul, abs_mul, abs_of_nonneg (ranksK_nonneg k π i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (ranksK_le_one k π i)

lemma clockVolume (v : ℕ) (hv : 1 ≤ v) :
    let n := ⌊Real.sqrt (v : ℝ)⌋₊
    1 ≤ n ∧ n ≤ v ∧ v < (n + 1)^2 ∧ (n:ℝ) / v ≤ 1 / Real.sqrt (v:ℝ) := by
  intro n
  have hvr : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hpos : 0 < (v:ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt (v:ℝ) := Real.one_le_sqrt.mpr hvr
  have hn : (n:ℝ) ≤ Real.sqrt (v:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hnn : Real.sqrt (v:ℝ) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn1 : 0 < n := Nat.cast_pos.mp (by linarith : 0 < (n:ℝ))
  have hn2 : (n:ℝ) ≤ v := by nlinarith [Real.sq_sqrt hpos.le]
  refine ⟨hn1, Nat.cast_le.mp hn2, ?_, ?_⟩
  · have hsq := pow_lt_pow_left₀ hnn (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt hpos.le] at hsq
    exact_mod_cast hsq
  · rw [div_le_div_iff₀ hpos (by linarith : 0 < Real.sqrt (v:ℝ)), one_mul]
    exact (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hpos.le)

lemma clockScale (d : ℕ) (hd : 3 ≤ d) (z y : ℝ) (hz : 1 ≤ z) (hy : 0 < y)
    (hb : z ≤ 3*y) :
    1 / y^(d-2) ≤ 3^(d-2) * z^(-(((d:ℝ)-2)/(2*((d:ℝ)+2)))) := by
  have hdz : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hχ : ((d:ℝ)-2)/(2*((d:ℝ)+2)) ≤ ((d-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    exact div_le_self (by linarith) (by linarith)
  have hpow := (Real.rpow_le_rpow_of_exponent_le hz hχ).trans
    ((Real.rpow_natCast z (d-2)).le.trans (pow_le_pow_left₀ (by linarith) hb _))
  rw [mul_pow] at hpow
  rw [Real.rpow_neg (by linarith : 0 ≤ z), ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (by linarith) _), one_mul]
  exact hpow

lemma clockSmall (d l : ℕ) (β η : ℝ) (hβ : 0 ≤ β)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    |avg d l β (fun σ => g (ranks d l σ)) -
      unifK 16 (fun π => g (fun i => η * ranksK 16 π i))| +
      8 / Real.sqrt ((16:ℕ) : ℝ) + 1 / Real.sqrt (V d l : ℝ) ≤ 11 := by
  have h1 : |avg d l β (fun σ => g (ranks d l σ))| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (avg_const d l β (-1)).symm.le.trans
        (avg_mono _ _ _ hβ _ _ fun σ => (abs_le.mp (hg.1 _)).1)
    · exact (avg_mono _ _ _ hβ _ _ fun σ => (abs_le.mp (hg.1 _)).2).trans
        (avg_const d l β 1).le
  have h2 := clockUnif 16 (fun π => g (fun i => η * ranksK 16 π i)) 1 (fun _ => hg.1 _)
  have h3 : 1 / Real.sqrt (V d l : ℝ) ≤ 1 := by
    apply div_le_self (by norm_num)
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (V_pos d l : 1 ≤ V d l))
  have h4 : 8 / Real.sqrt ((16:ℕ) : ℝ) ≤ 8 := by
    exact div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by norm_num))
  exact (add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h4) h3).trans (by norm_num)

lemma clockJoin (x y z C s r H B : ℝ) (hc : 0 < C)
    (h1 : |x-y| ≤ (3+3*C) / s)
    (h2 : |y-z| ≤ B * (H * r + C * r))
    (h3 : 1 / s ≤ C * r) {v : ℝ} (h4 : 1 / v ≤ 1 / s) :
    |x-z| + 8 / s + 1 / v ≤ ((12+3*C)*C + B*(H+C))*r := by
  calc
    _ ≤ ((3+3*C)/s + B*(H*r + C*r)) + 8 / s + 1 / s :=
      by linarith only [h1, h2, h4, abs_sub_le x y z]
    _ = (12+3*C)*(1/s) + B*(H+C)*r := by ring
    _ ≤ (12+3*C)*(C*r) + B*(H+C)*r :=
      by gcongr
    _ = _ := by ring

lemma clockFinite (N : ℕ) (D : ℕ → ℝ) (hD : ∀ l, 0 < D l) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ A ≤ C ∧ ∀ l < N, 11 ≤ C * D l := by
  obtain ⟨B, hB⟩ := ((Finset.range N).finite_toSet.image (fun l => 11 / D l)).bddAbove
  refine ⟨max 1 (max A B), zero_lt_one.trans_le (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), fun l hl => ?_⟩
  apply (div_le_iff₀ (hD l)).mp
  exact (hB ⟨l, Finset.mem_range.mpr hl, rfl⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))

lemma clockSqrt {d l k r : ℕ} (hk : 16 ≤ k) (hkr : k ≤ r^d) (hr : r ≤ l+3) :
    1 / Real.sqrt (V d l : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
  have hkv : k ≤ V d l := hkr.trans (Nat.pow_le_pow_left hr d)
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkv))

lemma clockEta {d l : ℕ} (hd : 3 ≤ d) {β M Cp c B η : ℝ}
    (spec : WindowParamsSpec d l hd β M Cp c)
    (hZ : 1 ≤ Z_fn (V d l : ℝ)) (hB : 0 < B)
    (hη : ∀ n : ℕ, 1 ≤ n → n ≤ V d l →
      |pLong d l n β - η| ≤ B * (Φ_fn d n + (n:ℝ) / V d l)) :
    |eta_L d l β - η| ≤ B * (3^(d-2) * (Z_fn (V d l : ℝ))^(-chi_exp d) +
      Cp * (Z_fn (V d l : ℝ))^(-chi_exp d)) := by
  let n := ⌊Real.sqrt (V d l : ℝ)⌋₊
  obtain ⟨hn, hnV, hvn, hfrac⟩ := clockVolume (V d l) (V_pos d l)
  have hratio : Z_fn (V d l : ℝ) ≤ 3 * Z_fn (n:ℝ) := by
    have t : Z_fn (V d l : ℝ) ≤ ((2+1:ℕ):ℝ) * Z_fn (n:ℝ) :=
      UshaScale.ratio (by decide : 1 ≤ 2) hnV hvn
    rwa [show ((2+1:ℕ):ℝ) = 3 by norm_num] at t
  have hphi : Φ_fn d n ≤ 3^(d-2) * (Z_fn (V d l : ℝ))^(-chi_exp d) := by
    have eq : Φ_fn d n = 1 / (Z_fn n)^(d-2) := UshaScale.scaledPhi hd n
    rw [eq]
    exact clockScale d hd _ _ hZ (Z_fn_pos (Nat.cast_nonneg n)) hratio
  have hroot := clockSqrt spec.hk_ge16 spec.hkr spec.hr_le
  exact (hη n hn hnV).trans (mul_le_mul_of_nonneg_left
    (add_le_add hphi (hfrac.trans (hroot.trans spec.hinv_sqrt_k))) hB.le)

lemma clockLarge {d l : ℕ} (hd : 3 ≤ d) {β M Cp c B η : ℝ}
    (hβ : 0 ≤ β) (hCp : 0 < Cp) (spec : WindowParamsSpec d l hd β M Cp c)
    (hZ : 1 ≤ Z_fn (V d l : ℝ)) (hB : 0 < B)
    (hη : ∀ n : ℕ, 1 ≤ n → n ≤ V d l →
      |pLong d l n β - η| ≤ B * (Φ_fn d n + (n:ℝ) / V d l))
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    |avg d l β (fun σ => g (ranks d l σ)) -
      unifK (k_param d l) (fun π => g (fun i => η * ranksK (k_param d l) π i))| +
      8 / Real.sqrt (k_param d l : ℝ) + 1 / Real.sqrt (V d l : ℝ) ≤
      ((12+3*Cp)*Cp + B*(3^(d-2)+Cp)) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
  have h1 := avg_at_a_sub_unifK_le hd hβ spec g hg
  have h2 := (clockChange (k_param d l) g hg (eta_L d l β) η).trans
    (clockEta hd spec hZ hB hη)
  exact clockJoin _ _ _ _ _ _ _ _ hCp h1 h2 spec.hinv_sqrt_k
    (clockSqrt spec.hk_ge16 spec.hkr spec.hr_le)

lemma staticRate (d : ℕ) (hd : 3 ≤ d) : (by
  classical
  exact (∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →
let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let _ := hit
∀ l : ℕ, ∃ k : ℕ, 16 ≤ k ∧ ∀ g : (ℕ → ℝ) → ℝ, bl g →
 |avg d l β (fun σ => g (ranks d l σ)) -
   unifK k (fun π => g (fun i => η * ranksK k π i))| +
   8 / Real.sqrt (k : ℝ) + 1 / Real.sqrt (V d l : ℝ) ≤
   C * (Z_fn (V d l : ℝ)) ^ (-chi_exp d))) := by
  obtain ⟨b₀, hb₀, cut⟩ := Conjectures.EdgePublic.TothTorusCutoffError d hd
  obtain ⟨b₁, _, params⟩ := exists_window_params_spec hd
  refine ⟨max b₀ b₁, hb₀.trans_le (le_max_left _ _), ?_⟩
  intro M hM
  obtain ⟨B, hB, hcut⟩ := cut M ((le_max_left _ _).trans_lt hM)
  obtain ⟨Cp, c, N, hCp, _, _, hspec⟩ := params ((le_max_right _ _).trans_lt hM)
  obtain ⟨Nz, hz⟩ := exists_N_Z_fn_ge d hd 1
  let D := fun l => (Z_fn (V d l : ℝ)) ^ (-chi_exp d)
  have hD : ∀ l, 0 < D l :=
    fun l => Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _
  obtain ⟨C, hC, hlarge, hsmall⟩ := clockFinite (max N Nz) D hD
    ((12+3*Cp)*Cp + B*(3^(d-2)+Cp))
  refine ⟨C, hC, ?_⟩
  intro β hb hMβ X E tip touches Ω m μ hp bells count hR hmeasure hpois quiet step π hπ hpath
    orbit hit free η _ l
  have hbβ := (le_max_left _ _).trans hb
  have hβ : 0 ≤ β := (zero_le_one.trans hb₀.le).trans hbβ
  by_cases hl : max N Nz ≤ l
  · have spec := hspec l β ((le_max_left _ _).trans hl) ((le_max_right _ _).trans hb) hMβ
    refine ⟨k_param d l, spec.hk_ge16, fun g hg => ?_⟩
    have hη : ∀ n : ℕ, 1 ≤ n → n ≤ V d l →
        |pLong d l n β - η| ≤ B * (Φ_fn d n + (n:ℝ) / V d l) := by
      intro n hn hnV
      exact (hcut β hbβ hMβ Ω μ bells hR hmeasure hpois π hπ hpath
        l n 1 0 hn hnV le_rfl (by omega)).1
    exact (clockLarge hd hβ hCp spec (hz l ((le_max_right _ _).trans hl)) hB hη g hg).trans
      (mul_le_mul_of_nonneg_right hlarge (hD l).le)
  · exact ⟨16, le_rfl, fun g hg =>
      (clockSmall d l β η hβ g hg).trans (hsmall l (lt_of_not_ge hl))⟩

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

variable [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
lemma tableLaw {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hm : ∀ e S, MeasurableSet S → Measurable (fun w => num w e S))
    (hl : countLaw β ρ num) {J : Type} [Fintype J] (v : J → E) (hv : Function.Injective v)
    (k : J → (I → Bool) → ℕ) :
    (ρ.map (fun w j => tab num β A (v j) w)).real {k} =
      ∏ j, ∏ c, poisMass (piece β A c) (k j c) := by
  have h := clockAtom hl (fun x : J × (I → Bool) => v x.1) (fun x => piece β A x.2)
    (fun x => k x.1 x.2) (fun _ => pieceSpec hA _) (by
      intro i j hij he
      exact pieceDisj (fun hc => hij (Prod.ext (hv he) hc)))
  have hme : Measurable (fun w j => tab num β A (v j) w) := Measurable.of_eval fun j => tabMeas hA hm (v j)
  rw [measureReal_def,Measure.map_apply hme
      (measurableSet_singleton k),← measureReal_def]
  rw [Fintype.prod_prod_type] at h
  refine Eq.trans ?_ h
  apply congrArg (ρ.real)
  ext w
  simp [funext_iff, tab]

lemma clockIndep [Fintype E] {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hm : ∀ e S, MeasurableSet S → Measurable (fun w => num w e S))
    (hl : countLaw β ρ num) :
    iIndepFun (tab num β A) ρ := by
  have hbt (e) : Measurable (tab num β A e) := tabMeas hA hm e
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun e => (hbt e).aemeasurable)).mpr ?_
  apply Measure.ext_of_measureReal_singleton
  intro k
  have ht := tableLaw hA hm hl id Function.injective_id k
  refine ht.trans ?_
  rw [measureReal_def,Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro e he
  rw [Measure.map_apply (hbt e) (measurableSet_singleton _)]
  have h := clockAtom hl (fun _ => e) (piece β A) (k e)
    (fun _ => pieceSpec hA _) (fun _ _ hc _ => pieceDisj hc)
  refine Eq.trans h.symm ?_
  rw [← measureReal_def]
  apply congrArg ρ.real
  ext w
  simp [funext_iff,tab]

lemma relabel [Fintype E] {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hm : ∀ e S, MeasurableSet S → Measurable (fun w => num w e S))
    (hl : countLaw β ρ num) (v : Equiv.Perm E)
    (G : (E → (I → Bool) → ℕ) → ℝ) :
    (∫ w, G (fun j => tab num β A (v j) w) ∂ρ) =
      ∫ w, G (fun j => tab num β A j w) ∂ρ := by
  have hG : Measurable G := measurable_of_countable _
  have hv (p : E → E) : Measurable (fun w j => tab num β A (p j) w) :=
    Measurable.of_eval fun j => tabMeas hA hm _
  have h : ρ.map (fun w j => tab num β A (v j) w) =
      ρ.map (fun w j => tab num β A j w) := by
    apply Measure.ext_of_measureReal_singleton
    intro k
    exact (tableLaw hA hm hl v v.injective k).trans (tableLaw hA hm hl id Function.injective_id k).symm
  exact (integral_map (hv v).aemeasurable hG.aestronglyMeasurable).symm.trans
    ((congrArg (fun μ => ∫ c, G c ∂μ) h).trans
      (integral_map (hv id).aemeasurable hG.aestronglyMeasurable))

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

lemma swapCount {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hm : ∀ e S, MeasurableSet S → Measurable (fun w => num w e S))
    (hl : countLaw β ρ num) (hs : sampled β num) (v : Equiv.Perm E)
    (G : (E → I → ℕ) → ℝ) :
    (∫ w, G (fun j i => num w (v j) (A i)) ∂ρ) =
      ∫ w, G (fun j i => num w j (A i)) ∂ρ := by
  simpa only [show ∀ w j, pick (tab num β A j w) = fun i => num w j (A i) from
    fun w j => funext (readTab hs A j w)] using
    relabel hA hm hl v (fun v => G (fun j => pick (v j)))

lemma disjointCount {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hm : ∀ e S, MeasurableSet S → Measurable (fun w => num w e S))
    (hl : countLaw β ρ num) (hs : sampled β num)
    (u v : I → E) (hd : ∀ i j, u i ≠ v j) (f : (I → ℕ) → ℝ) :
    (∫ w, f (fun i => num w (u i) (A i)) * f (fun i => num w (v i) (A i)) ∂ρ) =
    (∫ w, f (fun i => num w (u i) (A i)) ∂ρ) * (∫ w, f (fun i => num w (v i) (A i)) ∂ρ) := by
  let R (b : I → E) := Finset.univ.image b
  let F (b : I → E) (y : R b → (I → Bool) → ℕ) :=
    f (fun i => pick (y ⟨b i,Finset.mem_image_of_mem b (Finset.mem_univ i)⟩) i)
  let U (b : I → E) (w : W) (j : R b) := tab num β A j.val w
  have hh (b : I → E) : Measurable (F b) := measurable_of_countable _
  have hu (b : I → E) : Measurable (U b) := Measurable.of_eval fun j => tabMeas hA hm _
  have hr : Disjoint (R u) (R v) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hz
    exact hd i j hj.symm
  have h : IndepFun (U u) (U v) ρ :=
    (clockIndep hA hm hl).indepFun_finset _ _ hr (tabMeas hA hm)
  have h' := (h.comp (hh u) (hh v)).integral_mul_eq_mul_integral
    ((hh u).comp (hu u)).aestronglyMeasurable ((hh v).comp (hu v)).aestronglyMeasurable
  simpa only [Pi.mul_apply,Function.comp_apply,F,U,readTab hs] using h'
end Usha409

namespace Usha409
open MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology

variable {W E : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {β : ℝ} {num : W → E → Set ℝ → ℕ} {I : Type} [Fintype I] [Fintype E]

lemma int_grid (ρ : Measure W) [IsProbabilityMeasure ρ] (Y F : W → ℝ) (H : ℕ → W → ℝ)
    (hY : Measurable Y) (hYb : ∀ w, |Y w| ≤ 1)
    (hH : ∀ n, Measurable (H n)) (hHb : ∀ n w, |H n w| ≤ 1)
    (hh : ∀ w, ∀ᶠ n in atTop, H n w = F w) :
    Tendsto (fun n => ∫ w, Y w * H n w ∂ρ) atTop (𝓝 (∫ w, Y w * F w ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hY.mul (hH n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hHb n w)).trans (hYb w)
  · filter_upwards with w
    exact tendsto_const_nhds.congr' ((hh w).mono fun n hn => by simp [hn])

lemma jointInvariant {A : I → Set ℝ} (hA : ∀ i, MeasurableSet (A i))
    (hm : ∀ e S, MeasurableSet S → Measurable (fun w => num w e S))
    (hl : countLaw β ρ num) (hs : sampled β num) (v : Equiv.Perm E)
    (e : I → E) (f : (I → ℕ) → ℝ) (hf : ∀ z, |f z| ≤ 1)
    (F : W → ℝ) (B : ∀ n, Fin n → Set ℝ) (hB : ∀ n j, MeasurableSet (B n j))
    (H : ∀ n, (E → Fin n → ℕ) → ℝ) (hH : ∀ n z, |H n z| ≤ 1)
    (he : ∀ w, ∀ᶠ n in atTop, H n (fun u j => num w u (B n j)) = F w)
    (he' : ∀ w, ∀ᶠ n in atTop, H n (fun u j => num w (v u) (B n j)) = F w) :
    (∫ w, f (fun i => num w (v (e i)) (A i)) * F w ∂ρ) =
      ∫ w, f (fun i => num w (e i) (A i)) * F w ∂ρ := by
  let Y (p : E → E) (w : W) := f (fun i => num w (p (e i)) (A i))
  let G (p : E → E) (n : ℕ) (w : W) := H n (fun u j => num w (p u) (B n j))
  have hY (p : E → E) : Measurable (Y p) := (measurable_of_countable f).comp
    (show Measurable (fun w i => num w (p (e i)) (A i)) from
     Measurable.of_eval fun i => hm _ _ (hA i))
  have hG (p : E → E) (n : ℕ) : Measurable (G p n) := (measurable_of_countable (H n)).comp
    (show Measurable (fun w u j => num w (p u) (B n j)) from
      Measurable.of_eval fun u => Measurable.of_eval fun j => hm _ _ (hB n j))
  have hEq (n : ℕ) : (∫ w, Y v w * G v n w ∂ρ) = ∫ w, Y id w * G id n w ∂ρ := by
    let D : I ⊕ Fin n → Set ℝ := Sum.elim A (B n)
    have hD (i) : MeasurableSet (D i) := by
      cases i with
      | inl i => exact hA i
      | inr j => exact hB n j
    exact swapCount hD hm hl hs v (fun z =>
      f (fun i => z (e i) (.inl i)) * H n (fun u j => z u (.inr j)))
  have h1 := int_grid ρ (Y v) F (G v) (hY v) (fun _ => hf _) (hG v) (fun n _ => hH n _) he'
  have h2 := int_grid ρ (Y id) F (G id) (hY id) (fun _ => hf _) (hG id) (fun n _ => hH n _) he
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall hEq)) h2

end Usha409

namespace Usha409

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open MeasureTheory Filter
open scoped Classical

variable {d l : ℕ}

def slide (z : X d l) : Equiv.Perm (E d l) :=
  Equiv.prodCongr (Equiv.addRight z) (Equiv.refl _)

lemma ranks_inv (z : X d l) (σ : Equiv.Perm (X d l)) :
    ranks d l (shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) = ranks d l σ := by
  have ha : above d l (shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) = above d l σ := by
    funext j
    symm
    apply Fintype.sum_equiv (Equiv.addRight z)
    intro x
    simp only [Equiv.coe_addRight, len_conj_shift]
  funext n
  unfold ranks
  rw [ha]

lemma ranks_slid (z : X d l) (e : ℕ → E d l) (N : ℕ) :
    ranks d l (((List.range N).map (fun j => step d l ((slide z).symm (e j)))).reverse.prod) =
      ranks d l (((List.range N).map (fun j => step d l (e j))).reverse.prod) := by
  let σ := ((List.range N).map (fun j => step d l (e j))).reverse
  have hi (a : E d l) : MulAut.conj (shiftPerm d l (-z)) (step d l a) = step d l ((slide z).symm a) := by
    change shiftPerm d l (-z) * step d l a * (shiftPerm d l (-z))⁻¹ = _
    rw [step_shift]
    rfl
  rw [← ranks_inv (-z) σ.prod]
  change _ = ranks d l (MulAut.conj (shiftPerm d l (-z)) σ.prod)
  rw [map_list_prod]
  simp only [σ, List.map_reverse, List.map_map, Function.comp_def, hi]

lemma shifted_grid (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (z : X d l)
    (N : ℕ) (e : ℕ → E d l) (t : ℕ → ℝ)
    (ht : ∀ k < N, 0 < t k ∧ t k ≤ β ∧ ∀ j < k, t j < t k) :
    ∀ᶠ K : ℕ in atTop,
    ranks d l (decode (l := l) hd K (fun u i => ((Finset.range N).filter
      (fun j => e j = slide z u ∧ t j ∈ slot β K i)).card)) =
    ranks d l (((List.range N).map (fun j => step d l (e j))).reverse.prod) := by
  filter_upwards [eventual_decode hd hβ N ((slide z).symm ∘ e) t ht] with K hk
  rw [← ranks_slid z e N]
  refine Eq.trans ?_ (congrArg (ranks d l) hk)
  congr 2
  funext u i
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Function.comp_apply,Equiv.symm_apply_eq]

end Usha409

namespace Usha409
open MeasureTheory Filter
open scoped Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel

lemma clockCov {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {W : Type} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) :
    let num := fun w (u : E d l) (A : Set ℝ) =>
      ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card
    let endp := fun w => ((List.range (N w)).map (fun k => step d l (e w k))).reverse.prod
    (∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k) →
    (∀ u A, MeasurableSet A → Measurable (fun w => num w u A)) →
    countLaw β ρ num →
    ∀ (g : (ℕ → ℝ) → ℝ), (∀ x, |g x| ≤ 1) →
    Measurable (fun w => g (ranks d l (endp w))) →
    ∀ (m : ℕ) (S : Finset (E d l)) (n : ℕ) (e0 : Fin n → E d l) (A : Fin n → Set ℝ)
      (f : (Fin n → ℕ) → ℝ), S.card ≤ m → (∀ i, e0 i ∈ S ∧ MeasurableSet (A i)) →
      (∀ z, |f z| ≤ 1) →
    let Y := fun w => f (fun i => num w (e0 i) (A i))
    |(∫ w, Y w * g (ranks d l (endp w)) ∂ρ) -
      (∫ w, Y w ∂ρ) * (∫ w, g (ranks d l (endp w)) ∂ρ)| ≤
      2 * (m:ℝ) / Real.sqrt (V d l : ℝ) := by
  intro num endp ht hm hl g hg hmg m S n e0 A f hS he hf Y
  have hs : sampled β num := fun w =>
    ⟨N w, e w, t w, fun j hj => ⟨(ht w j hj).1,(ht w j hj).2.1⟩, fun z A => by
      apply congrArg Finset.card; ext j; simp⟩
  let F := fun w => g (ranks d l (endp w))
  let Z := fun (z : X d l) w => f (fun i => num w (slide z (e0 i)) (A i))
  let H := fun (K : ℕ) c => g (ranks d l (decode (l := l) hd K c))
  have hA : ∀ i, MeasurableSet (A i) := fun i => (he i).2
  have hZ (z : X d l) : Measurable (Z z) := (measurable_of_countable f).comp
    (show Measurable (fun w i => num w (slide z (e0 i)) (A i)) from
      Measurable.of_eval fun i => hm _ _ (hA i))
  have hmean (z : X d l) : (∫ w, Z z w ∂ρ) = ∫ w, Y w ∂ρ :=
    swapCount hA hm hl hs (slide z) (fun C => f (fun i => C (e0 i) i))
  have hprod (z : X d l) : (∫ w, Z z w * F w ∂ρ) = ∫ w, Y w * F w ∂ρ := by
    apply jointInvariant hA hm hl hs (slide z) e0 f hf F (slot β)
      (fun _ _ => measurableSet_Ioc) H (fun _ _ => hg _)
    · intro w
      filter_upwards [eventual_decode hd hβ (N w) (e w) (t w) (ht w)] with K hk
      exact congrArg (fun σ => g (ranks d l σ)) hk
    · intro w
      filter_upwards [shifted_grid hd hβ z (N w) (e w) (t w) (ht w)] with K hk
      exact congrArg g hk
  have hbad (z : X d l) : ∃ B : Finset (X d l), B.card ≤ m*m ∧
      ∀ z' ∉ B, (∫ w, Z z w * Z z' w ∂ρ) = (∫ w, Y w ∂ρ) * (∫ w, Y w ∂ρ) := by
    let B := (S ×ˢ S).image (fun ab => (ab.1.1 + z) - ab.2.1)
    refine ⟨B, Finset.card_image_le.trans ?_, ?_⟩
    · rw [Finset.card_product]
      exact Nat.mul_le_mul hS hS
    intro z' hz
    have hsep : ∀ i j, slide z (e0 i) ≠ slide z' (e0 j) := by
      intro i j h
      apply hz
      apply Finset.mem_image.mpr
      refine ⟨(e0 i,e0 j),Finset.mem_product.mpr ⟨(he i).1,(he j).1⟩,?_⟩
      have eq : (e0 i).1 + z = (e0 j).1 + z' := congrArg Prod.fst h
      change (e0 i).1 + z - (e0 j).1 = z'
      rw [eq,add_sub_cancel_left]
    exact (disjointCount hA hm hl hs _ _ hsep f).trans (congrArg₂ (· * ·) (hmean z) (hmean z'))
  have hcard : Fintype.card (X d l) = V d l := by
    simp [X,V,ZMod.card]
  have h := varianceBound ρ m Z F (∫ w, Y w ∂ρ) (∫ w, Y w * F w ∂ρ)
    hZ hmg (fun _ _ => hf _) (fun _ => hg _) hmean hprod hbad
  rw [hcard] at h
  exact h

end Usha409

namespace Usha409
lemma conclusion (x a y p q m v k bound : ℝ) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (ha : |a| ≤ 1) (h1 : |x - a*y| ≤ 2*m / v)
    (h2 : |y - p| + 8 / k + 1 / v ≤ bound) (h3 : |p - q| ≤ 8 / k) :
    |x - a*q| ≤ (1 + 2*m)*bound := by
  have he : |y-q| ≤ |y-p| + 8 / k := (abs_sub_le _ p _).trans (add_le_add_right h3 _)
  have le : 1 / v ≤ bound := by
    linarith only [he,h2,abs_nonneg (y-q)]
  calc
    _ ≤ |x - a*y| + |a*y - a*q| := abs_sub_le _ _ _
    _ ≤ 2*m / v + |y-q| := by
      rw [← mul_sub, abs_mul]
      exact add_le_add h1 (mul_le_of_le_one_left (abs_nonneg _) ha)
    _ ≤ 2*m * (1 / v) + bound := by
      rw [mul_one_div]
      exact add_le_add_right (by linarith only [he,h2,one_div_nonneg.mpr hv]) _
    _ ≤ 2*m * bound + bound := by gcongr
    _ = _ := by ring
end Usha409


theorem Conjectures.EdgePublic.TothLocalClockIndependence : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let run := fun l w n =>
 ((List.range n).map (fun j => step l (e l w j))).reverse.prod
let endp := fun l w => run l w (N l w)

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let Φ := fun t : ℝ => (Z t)^(2-(d:ℝ))

let bl := fun (f : (ℕ → ℝ) → ℝ) =>
 (∀ x, |f x| ≤ 1) ∧ ∀ x y (a : ℝ), (∀ i, |x i - y i| ≤ a) → |f x - f y| ≤ a

∀ (l : ℕ) (g : (ℕ → ℝ) → ℝ), bl g → Measurable g →
∀ (S : Finset (E l)) (n : ℕ) (e0 : Fin n → E l) (A : Fin n → Set ℝ)
 (f : (Fin n → ℕ) → ℝ),
 S.card ≤ m → (∀ i, e0 i ∈ S ∧ MeasurableSet (A i)) → (∀ v, |f v| ≤ 1) →
let Y := fun w => f (fun i => num l w (e0 i) (A i))
|(∫ w, Y w*g (ranks l (endp l w)) ∂ρ)-
 (∫ w, Y w ∂ρ)*(∫ θ, g (fun i => η*P θ i) ∂ν)| ≤ C*(Z (V l))^(-χ))) := by

  classical
  intro d hd
  obtain ⟨b,hb,H⟩ := Usha409.staticRate d hd
  refine ⟨b,hb,?_⟩
  intro M hM m
  obtain ⟨C,hC,h⟩ := H M hM
  refine ⟨(1 + 2 * (m:ℝ)) * C, by positivity, ?_⟩
  intro β hbβ hβM X E tip touches Ω _ μ _ bells count hR hmeasure hpois quiet step π hπ hpath
    orbit hit free η X' E' V step' net avg len above ranks Θ _ ν _ U P hU hP hu hlaw hp
    W0 _ ρ _ N e t num htime hnum hpoist run endp Z χ Φ bl l g hg hmg S n e0 A f hS he hf Y
  have hβ : 0 < β := by linarith
  obtain ⟨k,hk,havg⟩ := h β hbβ hβM Ω μ bells hR hmeasure hpois π hπ hpath l
  have hη : 0 ≤ η := ENNReal.toReal_nonneg
  have hη1 : η ≤ 1  := MeasureTheory.measureReal_le_one (μ := μ) (s := {ω | free ω 0})
  have hstick := Usha409.stickAvg k hk η hη hη1 Θ ν U P hU hP hu hlaw hp g hg hmg
  obtain ⟨hmg',heq⟩ := Usha409.marginal d hd β hβ Ω μ bells hR hmeasure hpois
    W0 ρ N e t htime hnum hpoist l (fun σ => g (ranks l σ))
  have hcov := Usha409.clockCov (d := d) (l := l) (by omega) hβ ρ (N l) (e l) (t l)
    (htime l) (hnum l) (hpoist l) g hg.1 hmg' m S n e0 A f hS he hf
  have hY : |∫ w, Y w ∂ρ| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa using (MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ρ) (f := Y) (C := 1) (Filter.Eventually.of_forall fun w =>
        (Real.norm_eq_abs (Y w)).le.trans (hf _)))
  have hbridge : (∫ w, g (ranks l (endp l w)) ∂ρ) = avg l β (fun σ => g (ranks l σ)) := heq
  rw [mul_assoc]
  refine Usha409.conclusion _ _ (avg l β (fun σ => g (ranks l σ))) _ _ (m:ℝ)
    (Real.sqrt (V l:ℝ)) (Real.sqrt (k:ℝ)) _ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    hY ?_ (havg g hg) hstick
  rw [← hbridge]
  exact hcov
