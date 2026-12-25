import Conjectures.Bsd.ClosureExportRadcomStServices

/-!
Coset topology, exhaustion, and tape laws.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
ST/Coset/{Topology, Exhaust, Tape}.lean and ST/CosetGauge.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.CosetTopo

open Set Function Filter Topology MeasureTheory
open scoped Quaternion ENNReal
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomSt

/-! ### Z basic helpers -/

lemma z_ext {G : QGroup} {z w : Z G} (ht : z.t = w.t) (hg : z.g = w.g) : z = w := by
  cases z; cases w; congr

lemma z_t_mul {G : QGroup} (z w : Z G) : (z * w).t = z.t + w.t := rfl
lemma z_g_mul {G : QGroup} (z w : Z G) : (z * w).g = z.g * w.g := rfl
lemma z_t_inv {G : QGroup} (z : Z G) : z⁻¹.t = -z.t := rfl
lemma z_g_inv {G : QGroup} (z : Z G) : z⁻¹.g = z.g⁻¹ := rfl
lemma z_t_div {G : QGroup} (z w : Z G) : (z / w).t = z.t - w.t := by
  rw [div_eq_mul_inv, z_t_mul, z_t_inv, sub_eq_add_neg]
lemma z_g_div {G : QGroup} (z w : Z G) : (z / w).g = z.g / w.g := by
  rw [div_eq_mul_inv, z_g_mul, z_g_inv, div_eq_mul_inv]
lemma z_t_one {G : QGroup} : (1 : Z G).t = 0 := rfl
lemma z_g_one {G : QGroup} : (1 : Z G).g = 1 := rfl
lemma z_tau_t {G : QGroup} (s : ℝ) : (Z.tau (G := G) s).t = s := rfl
lemma z_tau_g {G : QGroup} (s : ℝ) : (Z.tau (G := G) s).g = 1 := rfl

lemma z_continuous_mk {G : QGroup} {α : Type*} [TopologicalSpace α]
    {t : α → ℝ} {g : α → G} (ht : Continuous t) (hg : Continuous g) :
    Continuous (fun x => (Z.mk (t x) (g x) : Z G)) :=
  (Z.equivProd (G := G)).symm.continuous.comp (ht.prodMk hg)

lemma z_measurable_mk {G : QGroup} {α : Type*} [MeasurableSpace α]
    {t : α → ℝ} {g : α → G} (ht : Measurable t) (hg : Measurable g) :
    Measurable (fun x => (Z.mk (t x) (g x) : Z G)) :=
  (Z.equivProd (G := G)).symm.continuous.measurable.comp (ht.prodMk hg)

lemma z_continuous_tau {G : QGroup} : Continuous (Z.tau (G := G)) :=
  z_continuous_mk continuous_id continuous_const

lemma z_isCompact_t {G : QGroup} {S : Set ℝ} (hS : IsCompact S) :
    IsCompact (Z.t ⁻¹' S : Set (Z G)) :=
  Band.isCompact_preimage_t hS

lemma z_isProperMap_t {G : QGroup} : IsProperMap (Z.t : Z G → ℝ) :=
  (isProperMap_fst_of_compactSpace (X := ℝ) (Y := G)).comp
    (Z.equivProd (G := G)).toHomeomorph.isProperMap

lemma z_isTopologicalGroup (G : QGroup) : IsTopologicalGroup (Z G) where
  continuous_mul := z_continuous_mk
    ((Z.continuous_t.comp continuous_fst).add (Z.continuous_t.comp continuous_snd))
    ((Z.continuous_g.comp continuous_fst).mul (Z.continuous_g.comp continuous_snd))
  continuous_inv := z_continuous_mk Z.continuous_t.neg Z.continuous_g.inv

/-! ### CosetGauge helpers -/

def cosetSub (G H : QGroup) : Subgroup G where
  carrier := {g | (g : ℍ) ∈ H}
  one_mem' := one_mem H
  mul_mem' ha hb := H.mul_mem' ha hb
  inv_mem' ha := H.inv_mem' ha

lemma cosetSub_closed (G H : QGroup) : IsClosed (cosetSub G H : Set G) :=
  H.isClosed.preimage continuous_subtype_val

section Cosets
variable {G : Type*} [MetricSpace G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma inverse_representative (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    ∃ f : G ⧸ K → G, Measurable f ∧ ∀ g : G, f (QuotientGroup.mk g) * g ∈ K := by
  let : IsClosed (K : Set G) := hK
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨t, ht, hts⟩ := exists_nat_bool_continuous_surjective_of_compact G
  let g := t ∘ cantorSetHomeomorphNatToBool
  have hg : Continuous g := ht.comp cantorSetHomeomorphNatToBool.continuous
  let p := (QuotientGroup.mk : G → G ⧸ K) ∘ g
  have hp : Continuous p := QuotientGroup.continuous_mk.comp hg
  have hps : Surjective p := QuotientGroup.mk_surjective.comp
    (hts.comp cantorSetHomeomorphNatToBool.surjective)
  choose s hs hs' using fun y =>
    ((isClosed_singleton (x := y)).preimage hp).isCompact.exists_isMinOn (hps y)
      continuous_subtype_val.continuousOn
  have sm : Measurable s := by
    suffices Measurable (fun y => (s y).val) from this.subtype_mk
    refine measurable_of_Iic fun x => ?_
    have e : (fun y => (s y).val) ⁻¹' Iic x = p '' (Subtype.val ⁻¹' Iic x) := by
      ext y
      constructor
      · exact fun hy => ⟨s y, hy, hs y⟩
      · rintro ⟨a, ha, e⟩
        exact le_trans (show (s y).val ≤ a.val from hs' y (show a ∈ _ from e)) ha
    rw [e]
    exact ((isClosed_Iic.preimage continuous_subtype_val).isCompact.image hp).isClosed.measurableSet
  exact ⟨(Inv.inv ∘ g) ∘ s, hg.inv.measurable.comp sm,
    fun x => QuotientGroup.eq.mp (show p _ = _ from hs _)⟩

end Cosets

lemma cosetGauge_factor {G H : QGroup} (s : CosetGauge G H) :
    ∃ f : G ⧸ cosetSub G H → G, Measurable f ∧ ∀ g, f (QuotientGroup.mk g) = s.r g := by
  obtain ⟨f, hf, rep⟩ := inverse_representative (cosetSub G H) (cosetSub_closed G H)
  refine ⟨fun x => s.r (f x)⁻¹, s.measurable.comp hf.inv, ?_⟩
  intro g
  exact (s.invariant (f _)⁻¹ _ (rep g)).symm.trans (by rw [inv_mul_cancel_left])

/-! ### Uniform collar and compact-space cosets -/

lemma collar {X G A : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [T2Space G] [CompactSpace G] [TopologicalSpace A]
    {F F' : Set X} (hF : IsClosed F) (hF' : IsClosed F') (disj : Disjoint F F')
    {c : A × G → X} (hc : Continuous c) (a : A) :
    ∃ (J : Set G) (U : Set G), IsCompact J ∧ IsOpen U ∧ J ⊆ U ∧
      ∀ᶠ s in 𝓝 a, ∀ g : G, (c (s, g) ∈ F → g ∈ J) ∧ (c (s, g) ∈ F' → g ∉ U) := by
  let d : G → X := fun g => c (a, g)
  have hd : Continuous d := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨U, hU, Fsub, clsub⟩ := normal_exists_closure_subset (hF.preimage hd)
    (hF'.preimage hd).isOpen_compl (preimage_mono disj.subset_compl_right)
  obtain ⟨W, hW, FW, JW⟩ := normal_exists_closure_subset (hF.preimage hd) hU Fsub
  let S : Set (A × G) := ((c ⁻¹' F)ᶜ ∪ Prod.snd ⁻¹' W) ∩
    ((c ⁻¹' F')ᶜ ∪ Prod.snd ⁻¹' (closure U)ᶜ)
  have hS : IsOpen S :=
    ((hF.preimage hc).isOpen_compl.union (hW.preimage continuous_snd)).inter
      ((hF'.preimage hc).isOpen_compl.union
        (isClosed_closure.isOpen_compl.preimage continuous_snd))
  have h : {a} ×ˢ (univ : Set G) ⊆ S := by
    rintro ⟨s, g⟩ ⟨hs, -⟩
    obtain rfl : s = a := hs
    refine ⟨?_, ?_⟩
    · by_cases hg : d g ∈ F
      · exact .inr (FW hg)
      · exact .inl hg
    · by_cases hg : g ∈ closure U
      · exact .inl (clsub hg)
      · exact .inr hg
  obtain ⟨u, v, hou, _, hau, hv, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hS h
  refine ⟨closure W, U, isClosed_closure.isCompact, hU, JW, ?_⟩
  filter_upwards [hou.mem_nhds (hau rfl)] with s hs g
  obtain ⟨h₁, h₂⟩ : (s, g) ∈ S := hsub ⟨hs, hv trivial⟩
  exact ⟨fun h => h₁.elim (fun nh => False.elim (nh h)) (fun m => subset_closure m),
    fun h => h₂.elim (fun nh => False.elim (nh h)) (fun nm m => nm (subset_closure m))⟩

section Time
variable {G : QGroup}

lemma support_time {μ : Measure (Z G)}
    (marginal : MeasurePreserving Z.t μ volume) (s : ℝ) :
    ∃ z ∈ μ.support, Z.t z = s := by
  have hct : IsClosedMap (Z.t : Z G → ℝ) :=
    isClosedMap_fst_of_compactSpace.comp (Z.equivProd (G := G)).toHomeomorph.isClosedMap
  have hc := hct _ μ.isClosed_support
  change s ∈ Z.t '' μ.support
  apply Measure.support_subset_of_isClosed (μ := volume) hc
  · rw [← marginal.map_eq, mem_ae_map_iff marginal.measurable.aemeasurable hc.measurableSet]
    exact mem_of_superset Measure.support_mem_ae (subset_preimage_image ..)
  · rw [Measure.support_eq_univ]
    exact mem_univ _

lemma compactSpace_coset {μ : Measure (Z G)}
    (marginal : MeasurePreserving Z.t μ volume)
    (H : Subgroup (Z G)) (hs : μ.support ⊆ H) :
    CompactSpace (Z G ⧸ H) := by
  refine Surjective.compactSpace (f := fun g : G => QuotientGroup.mk (Z.mk 0 g))
    (QuotientGroup.continuous_mk.comp (z_continuous_mk continuous_const continuous_id)) ?_
  intro y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨a, ha, hat⟩ := support_time marginal z.t
  have hz : Z.mk 0 (z / a).g = z / a := z_ext (by rw [z_t_div, hat, sub_self]) rfl
  exact ⟨(z / a).g, QuotientGroup.eq.mpr (by rw [hz]; simpa using hs ha)⟩

lemma negative_collar {μ : Measure (Z G)}
    (marginal : MeasurePreserving Z.t μ volume)
    {X : Type*} [TopologicalSpace X] {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ μ.support, ∀ z, c (z / y) = c z)
    {F F' : Set X} (hF : IsClosed F) (hF' : IsClosed F') (disj : Disjoint F F') :
    ∃ (J : Set G) (U : Set G), IsCompact J ∧ IsOpen U ∧ J ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ t in atBot, ∀ z : Z G, z.t ∈ Ioo t (t + δ) →
        (c z ∈ F → z.g ∈ J) ∧ (c z ∈ F' → z.g ∉ U) := by
  choose y hy hty using support_time marginal
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace
    (Filter.map (fun t => (y t).g) atBot)
  have hc' : Continuous (fun p : (ℝ × G) × G => c ⟨p.1.1, p.2 / p.1.2⟩) :=
    hc.comp (z_continuous_mk (continuous_fst.comp continuous_fst)
      (continuous_snd.div' (continuous_snd.comp continuous_fst)))
  obtain ⟨J, U, hJ, hU, sub, h⟩ := collar hF hF' disj hc' (0, a)
  obtain ⟨I, hI, V, hV, h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l, δ, h0, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  have hfreq : ∃ᶠ t in atBot, (y t).g ∈ V := frequently_map.mp
    (ha.frequently (p := (· ∈ V)) hV)
  refine ⟨J, U, hJ, hU, sub, δ, h0.2, hfreq.mono ?_⟩
  rintro t ht z ⟨hz, hz'⟩
  rw [← inv _ (hy t) z]
  refine h (show ((z / y t).t, (y t).g) ∈ I ×ˢ V from ⟨hI ?_, ht⟩) z.g
  simp only [z_t_div, hty]
  exact ⟨by linarith [h0.1], by linarith⟩

end Time

lemma two_cores {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F ⊆ A, ∃ F' ⊆ Aᶜ, IsClosed F ∧ IsClosed F' ∧ ν.real (F ∪ F')ᶜ < ε := by
  have hs : ENNReal.ofReal ε / 2 ≠ 0 := by simp [hε.not_ge]
  obtain ⟨F, sF, cF, hF⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top ν _) hs
  obtain ⟨F', sF', cF', hF'⟩ := hA.compl.exists_isClosed_sdiff_lt (measure_ne_top ν _) hs
  refine ⟨F, sF, F', sF', cF, cF', ?_⟩
  rw [Measure.real, ← ENNReal.toReal_ofReal hε.le,
    ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top]
  refine (measure_mono ?_).trans_lt <| (measure_union_le (A \ F) (Aᶜ \ F')).trans_lt ?_
  · intro x hx
    by_cases h : x ∈ A
    · exact .inl ⟨h, fun h => hx (.inl h)⟩
    · exact .inr ⟨h, fun h => hx (.inr h)⟩
  · simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hF hF'

/-! ### Exhaustion -/

section Exhaust
variable {L : Type*} [ValLat L]

lemma many_inf (D : L) (c : ℝ) (n : ℕ) (X : Fin n → L)
    (h : ∀ i, gap D (X i) ≤ c) :
    ∃ Y, (∀ i, Y ≤ X i) ∧ gap D Y ≤ n * c := by
  induction n with
  | zero => exact ⟨D, fun i => Fin.elim0 i, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY, hgap⟩ := ih (fun i => X i.succ) (fun i => h i.succ)
    refine ⟨Y ⊓ X 0, Fin.cases inf_le_right (fun i => inf_le_of_left_le (hY i)), ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact le_trans (by simpa using gap_inf_le D D Y (X 0)) (add_le_add hgap (h 0))

lemma triple_gap (A B C X Y : L) :
    gap ((A ⊔ B) ⊓ C) (X ⊓ Y) ≤ gap A X + gap B X + gap C Y :=
  (gap_inf_le ..).trans (add_le_add_left (by simpa using gap_sup_le A B X X) _)

variable [OrderBot L] [Strict L]

lemma thin_exhaust
    (D : L) (X : ℝ → ℝ → L)
    {ℓ W : ℝ} (hℓ : 0 < ℓ) (hW : 0 < W)
    (hsep : ∀ (n : ℕ) (r : ℝ), 0 < r → n * r = W →
      ∀ t : Fin n → ℝ, (∀ i j, i < j → t i + ℓ ≤ t j) →
      ∀ Y, (∀ i, Y ≤ X r (t i)) → Y ≤ ⊥)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ᶠ t in atTop, gap D (X r t) ≤ ε * r) :
    D = ⊥ := by
  refine le_bot_iff.mp <| le_of_gap (le_of_forall_pos_le_add fun δ hδ => ?_)
  have lim : Tendsto (fun n : ℕ => W / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat W, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hW (Nat.cast_pos.mpr hn)
  obtain ⟨n, hn, happ⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (h (δ / W) (div_pos hδ hW)))).exists
  let r := W / n
  have hr : 0 < r := div_pos hW (Nat.cast_pos.mpr hn)
  have hrw : (n : ℝ) * r = W := by unfold r; field_simp
  choose f hf hfℓ using fun s => (happ.and_eventually (eventually_ge_atTop (s + ℓ))).exists
  let t : ℕ → ℝ := Nat.rec (f 0) (fun _ x => f x)
  have hm : Monotone t := monotone_nat_of_le_succ fun i =>
    le_trans (le_add_of_nonneg_right hℓ.le) (hfℓ (t i))
  have ht (i : ℕ) : gap D (X r (t i)) ≤ δ / W * r := by
    cases i <;> exact hf _
  obtain ⟨Y, hY, hgap⟩ := many_inf D _ n (fun i => X r (t i)) (fun i => ht i)
  have ybot := le_bot_iff.mp (hsep n r hr hrw (fun i => t i)
    (fun i _ hij => (hfℓ (t i)).trans (hm (Nat.succ_le_of_lt hij))) Y hY)
  rw [← ybot, zero_add]
  refine hgap.trans_eq ?_
  rw [mul_left_comm, hrw, div_mul_cancel₀ _ hW.ne']

lemma triple_limit (A B C : L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A' B' C' : L,
      gap A A' ≤ ε ∧ gap B B' ≤ ε ∧ gap C C' ≤ ε ∧ (A' ⊔ B') ⊓ C' = ⊥) :
    (A ⊔ B) ⊓ C = ⊥ := by
  refine le_bot_iff.mp <| le_of_gap (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨A', B', C', hA, hB, hC, he⟩ := h (ε / 3) (by positivity)
  rw [← he]
  exact (gap_inf_le ..).trans ((add_le_add ((gap_sup_le ..).trans (add_le_add hA hB)) hC).trans
    (by linarith))

lemma le_of_triple {A B C T : L}
    (hA : A ≤ T) (hB : B ≤ T) (hC : C ≤ T)
    (full : len T + len (⊥ : L) ≤ len A + len C)
    (transverse : (A ⊔ B) ⊓ C = ⊥) : B ≤ A := by
  apply le_of_gap
  rw [gap_eq_sup, sup_comm]
  have hv := len_val (A ⊔ B) C
  rw [transverse] at hv
  linarith [len_mono (sup_le (sup_le hA hB) hC)]

end Exhaust

/-! ### TapeLaws -/

structure TapeLaws {G : QGroup} {L : Type*} [ValLat L] [OrderBot L]
    (w ρ : ℝ) (i : Intensity G) (K : Profile G → L) : Prop where
  width_pos : 0 < w
  ρ_pos : 0 < ρ
  bot : len (⊥ : L) = 0
  sup (P Q) : K (P ⊔ Q) = K P ⊓ K Q
  lip (P Q) : d1 (K P) (K Q) ≤ ρ * i.δ P Q
  frame {B : Box} {P} (hB : B.mass = w) (hP : P ≤ B.profile) :
    len (K P) = ρ * (w - i.m P)
  separate {n : ℕ} (B : Fin n → Box) (disj : Pairwise (fun j k => (B j).Disj (B k).band))
    (mass : ∑ j, (B j).mass = w) (x : L) (hx : ∀ j, x ≤ K (B j).profile) : x ≤ ⊥

namespace TapeLaws
variable {G : QGroup} {L : Type*} [ValLat L] [OrderBot L]
  {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)
include laws

lemma anti : Antitone K := by
  intro P Q h
  have e := laws.sup P Q
  rw [sup_eq_right.mpr h] at e
  exact e.trans_le inf_le_left

lemma le_total (P : Profile G) : K P ≤ K 0 := laws.anti P.nonneg

lemma total (hzero : i.m 0 = 0) :
    len (K 0) = ρ * w := by
  let I : Band := default
  let B : Box := ⟨I, w / I.ell, (div_pos laws.width_pos I.ell_pos).le⟩
  have hw : B.mass = w := div_mul_cancel₀ _ I.ell_pos.ne'
  rw [laws.frame hw B.profile.nonneg, hzero, sub_zero]

lemma gap_le (hδ : ∀ {P Q : Profile G}, P ≤ Q → i.δ P Q = i.m Q - i.m P)
    (P Q : Profile G) :
    gap (K P) (K Q) ≤ ρ * (i.m (P ⊔ Q) - i.m P) := by
  rw [← hδ (show P ≤ P ⊔ Q from le_sup_left)]
  refine le_trans ?_ (laws.lip _ _)
  rw [laws.sup, d1_of_ge inf_le_left]
  exact le_rfl

lemma gap_div (P Q : Profile G) :
    gap (K P) (K Q) / ρ = len (K P) / ρ - len (K (P ⊔ Q)) / ρ := by
  rw [laws.sup, gap, sub_div]

lemma r_nonneg (P : Profile G) : 0 ≤ len (K P) / ρ :=
  div_nonneg (laws.bot.symm.trans_le (len_mono bot_le)) laws.ρ_pos.le

lemma r_zero (hzero : i.m 0 = 0) :
    len (K 0) / ρ = w := by
  rw [laws.total hzero, mul_div_cancel_left₀ _ laws.ρ_pos.ne']

lemma r_anti : Antitone (fun P => len (K P) / ρ) :=
  fun _ _ h => div_le_div_of_nonneg_right (len_mono (laws.anti h)) laws.ρ_pos.le

lemma r_subadd (P Q S : Profile G) (hQ : P ≤ Q) (hS : P ≤ S) :
    len (K P) / ρ - len (K (Q ⊔ S)) / ρ ≤
      (len (K P) / ρ - len (K Q) / ρ) + (len (K P) / ρ - len (K S) / ρ) := by
  rw [laws.sup, ← sub_div, ← sub_div, ← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ laws.ρ_pos.le
  linarith [len_val (K Q) (K S), len_mono (sup_le (laws.anti hQ) (laws.anti hS))]

end TapeLaws

end Conjectures.Bsd.ClosureStFinishService.CosetTopo
