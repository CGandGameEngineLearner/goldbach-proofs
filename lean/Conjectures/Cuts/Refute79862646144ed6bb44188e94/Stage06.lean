import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage05
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

section ArchiveAllScales
section PartProcessData

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

variable {I J L : Type} {a r B : ℝ} {b : ℕ}

def Interior (b : ℕ) (a : ℝ) (F : Profile B) : Prop :=
  ∃ r : ℝ, 0 < r ∧ F.Fits b a r

theorem close_zero {r : ℝ} (hr : 0 < r) : ∀ᶠ u in 𝓝[>] (0:ℝ), u < r :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)

theorem Interior.small {F : Profile B} (h : Interior b a F) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), F.Fits b a r := by
  obtain ⟨r,hr,hf⟩ := h
  filter_upwards [close_zero hr] with u hu
  exact {hf with near := hu.le.trans hf.near}

theorem common_radius [Fintype J] {F : J → Profile B} (ha : 0 < a)
    (h : ∀ j, Interior b a (F j)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ a/2 ∧ ∀ j, (F j).Fits b a r := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j, (F j).Fits b a r :=
    Filter.eventually_all.mpr fun j => (h j).small
  obtain ⟨r,hr,hr',hh⟩ := (eventually_mem_nhdsWithin.and
    ((close_zero (half_pos ha)).and he)).exists
  exact ⟨r,hr,hr'.le,hh⟩

abbrev Sample (I : Type) := I → ℝ × ℝ

def columns (x : Twin I) : Sample I := fun i => (x.1 i,x.2 i)
def eval (e : J → I) (x : Sample I) : Twin J :=
  (fun j => (x (e j)).1,fun j => (x (e j)).2)

theorem columns_meas : Measurable (columns : Twin I → Sample I) :=
  by unfold columns; fun_prop

theorem eval_meas (e : J → I) : Measurable (eval e) := by unfold eval; fun_prop

theorem restriction [Fintype J] [Fintype L] {U : L → Profile B}
    {μ : ProbabilityMeasure (Twin L)} (h : FieldLaw b U μ) (e : J → L) :
    FieldLaw b (U ∘ e) (μ.map (readTwin e)) :=
  GaussianTwin.read h e

def subsetTests (F : I → Profile B) (s : Finset I) : s → Profile B := fun i => F i.val

theorem finite_laws (hB : 0 < B) (ha : 0 < a) {F : I → Profile B}
    (h : ∀ i, Interior b a (F i)) (s : Finset I) :
    ∃! μ, FieldLaw b (subsetTests F s) μ := by
  obtain ⟨r,hr,_,hf⟩ := common_radius (F := subsetTests F s) ha (fun i => h i.val)
  exact field_exists hB hf hr

end ScaleProcess

end PeresOne.Lattice
end
end PartProcessData

section PartProcessLimit

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

variable {I J : Type} {a B : ℝ} {F : I → Profile B} {b : ℕ}

def blockMeasure (μ : ∀ s : Finset I, ProbabilityMeasure (Twin s)) (s : Finset I) :
    Measure (Sample s) := (μ s : Measure (Twin s)).map columns

instance prob_blockMeasure (μ : ∀ s : Finset I, ProbabilityMeasure (Twin s)) (s : Finset I) :
    IsProbabilityMeasure (blockMeasure μ s) :=
  ⟨by rw [blockMeasure,Measure.map_apply columns_meas MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem consistent {μ : ∀ s : Finset I, ProbabilityMeasure (Twin s)}
    (h : ∀ s, FieldLaw b (subsetTests F s) (μ s)) :
    IsProjectiveMeasureFamily (α := fun _ => ℝ × ℝ) (blockMeasure μ) := by
  intro t s hst
  let e : s → t := fun j => ⟨j.val,hst j.property⟩
  have he : μ s = (μ t).map (readTwin e) :=
    GaussianTwin.ext (h s) (restriction (h t) e)
  rw [blockMeasure,blockMeasure,he,ProbabilityMeasure.toMeasure_map,
    Measure.map_map columns_meas (read_cont e).measurable,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : I => ℝ × ℝ) hst) columns_meas]
  rfl

def Joint (b : ℕ) (F : I → Profile B) (ν : ProbabilityMeasure (Sample I)) : Prop :=
  ∀ s : Finset I, FieldLaw b (subsetTests F s) (ν.map (eval (fun i : s => i.val)))

theorem joint_iff {μ : ∀ s : Finset I, ProbabilityMeasure (Twin s)}
    (h : ∀ s, FieldLaw b (subsetTests F s) (μ s)) (ν : ProbabilityMeasure (Sample I)) :
    Joint b F ν ↔ IsProjectiveLimit (α := fun _ => ℝ × ℝ) (ν : Measure (Sample I))
      (blockMeasure μ) := by
  constructor
  · intro hn s
    have he := GaussianTwin.ext (h s) (hn s)
    rw [blockMeasure,he,ProbabilityMeasure.toMeasure_map,
      Measure.map_map columns_meas (eval_meas _)]
    rfl
  · intro hn s
    have he : ν.map (eval (fun i : s => i.val)) = μ s := by
      apply Subtype.ext
      change ((ν.map _ : ProbabilityMeasure (Twin s)) : Measure (Twin s)) = (μ s : Measure (Twin s))
      rw [ProbabilityMeasure.toMeasure_map]
      have ht := congrArg (Measure.map (eval (id : s → s))) (hn s)
      rw [blockMeasure,Measure.map_map (eval_meas _) s.measurable_restrict,
        Measure.map_map (eval_meas _) columns_meas,
        show eval (id : s → s) ∘ columns = id from rfl,Measure.map_id] at ht
      exact ht
    rw [he]
    exact h s

theorem joint_exists (hB : 0 < B) (ha : 0 < a) (h : ∀ i, Interior b a (F i)) :
    ∃! ν, Joint b F ν := by
  choose μ hμ _ using fun s => finite_laws hB ha h s
  have hp := consistent hμ
  let ν : ProbabilityMeasure (Sample I) := ⟨projectiveLimit _ hp, inferInstance⟩
  have he := isProjectiveLimit_projectiveLimit hp
  refine ⟨ν,(joint_iff hμ ν).mpr he,?_⟩
  intro ξ hξ
  exact Subtype.ext (((joint_iff hμ ξ).mp hξ).unique he)

theorem Joint.apply {ν : ProbabilityMeasure (Sample I)} (h : Joint b F ν)
    [Fintype J] (e : J → I) : FieldLaw b (F ∘ e) (ν.map (eval e)) := by
  classical
  let s := univ.image e
  let u : J → s := fun j => ⟨e j,mem_image_of_mem e (mem_univ j)⟩
  have he : ν.map (eval e) = (ν.map (eval (fun i : s => i.val))).map (readTwin u) := by
    apply Subtype.ext
    change (ν.map (eval e) : Measure (Twin J)) =
      ((ν.map (eval (fun i : s => i.val))).map (readTwin u) : Measure (Twin J))
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map (read_cont u).measurable (eval_meas _)]
    rfl
  rw [he]
  exact restriction (h s) u

end ScaleProcess

end PeresOne.Lattice
end
end PartProcessLimit

section PartProcessPlan

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

variable {I : Type} {a B C R p L : ℝ} {F : I → Profile B} {b N M : ℕ}
    {K : Set (Set ℂ)} {ν : ProbabilityMeasure (Sample I)}

structure Plan (b : ℕ) (a C : ℝ) (F : I → Profile B) (W : ℕ → Finset I) : Prop where
  positive : 0 < B
  count_nn : 0 ≤ C
  interior : ∀ i, Interior b a (F i)
  level : ∀ n, ∀ i ∈ W n, (F i).n = n
  count : ∀ n, ((W n).card : ℝ) ≤ C * ((2:ℝ)^25)^n

open scoped Classical in
def batch (W : ℕ → Finset I) (N M : ℕ) := (Icc N M).biUnion W

variable {W : ℕ → Finset I}

theorem mem_batch {i : I} :
    i ∈ batch W N M ↔ ∃ n, (N ≤ n ∧ n ≤ M) ∧ i ∈ W n := by
  classical
  simp only [batch,mem_biUnion,mem_Icc]

theorem batch_mono (W : ℕ → Finset I) (N : ℕ) : Monotone (batch W N) := by
  intro i j hij x hx
  obtain ⟨n,⟨hl,hu⟩,h⟩ := mem_batch.mp hx
  exact mem_batch.mpr ⟨n,⟨hl,hu.trans hij⟩,h⟩

theorem Plan.valid (s : Plan b a C F W) (ha : 0 < a) (hN : 0 < N) (M : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ a/2 ∧ Admissible (subsetTests F (batch W N M)) b N a r C := by
  let T := batch W N M
  obtain ⟨r,hr,hra,hf⟩ := common_radius (F := subsetTests F T) ha (fun i => s.interior i.val)
  refine ⟨r,hr,hra,s.positive,hN,s.count_nn,?_,?_,hf⟩
  · intro j
    obtain ⟨n,⟨hl,_⟩,h⟩ := mem_batch.mp j.property
    exact hl.trans_eq (s.level n _ h).symm
  · intro n _
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val ?_
      (fun x _ y _ e => Subtype.ext e))) (s.count n)
    intro j hj
    have hu : (F j.val).n = n := (mem_filter.mp hj).2
    obtain ⟨m,_,h⟩ := mem_batch.mp j.property
    rwa [←(s.level m _ h).symm.trans hu]

def region (F : I → Profile B) (u : Finset I) (L : ℝ) (z : Sample I) : Set ℂ :=
  {x | ∀ i ∈ u, (F i).watches x → -L ≤ (z i).1 ∧ -L ≤ (z i).2}

def witness (F : I → Profile B) (u : Finset I) (L : ℝ) (K : Set (Set ℂ)) : Set (Sample I) :=
  {z | ∃ A ∈ K, A ⊆ region F u L z}

theorem witness_eq (F : I → Profile B) (u : Finset I) (L : ℝ) (K : Set (Set ℂ)) :
    witness F u L K = eval (fun i : u => i.val) ⁻¹'
      MeshEvent K (trigger (subsetTests F u)) L := by
  ext z
  constructor
  · rintro ⟨A,hA,h⟩
    exact ⟨A,hA,fun _ hx i he => h hx _ i.property he⟩
  · rintro ⟨A,hA,h⟩
    exact ⟨A,hA,fun x hx i hi he => h x hx ⟨i,hi⟩ he⟩

theorem witness_bound (s : Plan b a C F W) (hj : Joint b F ν) (h : Brownian.Evidence K a R p)
    (hb : 1+R ≤ (b:ℝ)) (hN : 0 < N) (M k : ℕ) :
    (ν : Measure (Sample I)).real
      (witness F (batch W N M) (Model.allowance B (limitBound b) k) K)ᶜ ≤
    (1 - Model.factor (limitBound b) (p/8))^k + 4*C*(1/2:ℝ)^N := by
  obtain ⟨r,hr,hra,hf⟩ := s.valid h.1 hN M
  have he := field_bound h hb hr hra hf (hj (batch W N M)) k
  rw [ProbabilityMeasure.toMeasure_map,measureReal_def,Measure.map_apply
    (eval_meas _) (MeshEvent_closed _ _ _).measurableSet.compl] at he
  rw [witness_eq]
  exact he

end ScaleProcess

end PeresOne.Lattice
end
end PartProcessPlan

section PartProcessWitness

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

open TopologicalSpace
variable {I : Type} {a B C R p L : ℝ} {F : I → Profile B} {b N M : ℕ}
    {K : Set (Set ℂ)} {ν : ProbabilityMeasure (Sample I)} {W : ℕ → Finset I}

def CompactFamily (K : Set (Set ℂ)) : Prop :=
  (∀ A ∈ K, IsCompact A) ∧ IsCompact {E : Compacts ℂ | (E : Set ℂ) ∈ K}

def simultaneous (F : I → Profile B) (W : ℕ → Finset I) (N : ℕ)
    (L : ℝ) (K : Set (Set ℂ)) : Set (Sample I) :=
  {z | ∃ A ∈ K, ∀ n ≥ N, A ⊆ region F (W n) L z}

theorem region_closed (F : I → Profile B) (u : Finset I) (L : ℝ) (z : Sample I) :
    IsClosed (region F u L z) := by
  change IsClosed {x | ∀ i ∈ u, (F i).watches x → -L ≤ (z i).1 ∧ -L ≤ (z i).2}
  simp_rw [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  apply isClosed_imp
  · exact isOpen_lt (continuous_const.dist continuous_id) continuous_const
  · by_cases h : -L ≤ (z i).1 ∧ -L ≤ (z i).2 <;> simp [h]

theorem region_anti (F : I → Profile B) (L : ℝ) (z : Sample I) :
    Antitone (fun u => region F u L z) :=
  fun _ _ h _ hx i hi => hx i (h hi)

theorem one_witness (hK : CompactFamily K) (F : I → Profile B) (W : ℕ → Finset I)
    (N : ℕ) (L : ℝ) :
    simultaneous F W N L K = ⋂ M, witness F (batch W N M) L K := by
  ext z
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨A,hA,h⟩ M
    refine ⟨A,hA,?_⟩
    intro x hx i hi
    obtain ⟨n,⟨hn,_⟩,he⟩ := mem_batch.mp hi
    exact h n hn hx i he
  intro h
  let T (M : ℕ) := region F (batch W N M) L z
  let base : Set (Compacts ℂ) := {E | (E : Set ℂ) ∈ K}
  let S (M : ℕ) := base ∩ {E : Compacts ℂ | (E : Set ℂ) ⊆ T M}
  have hc : IsCompact base := hK.2
  have hs : ∀ M, IsClosed (S M) := fun M => hc.isClosed.inter
    (Compacts.isClosed_subsets_of_isClosed (region_closed _ _ _ _))
  have hd : ∀ M, S (M+1) ⊆ S M := fun M _ hx =>
    ⟨hx.1,hx.2.trans (region_anti F L z (batch_mono W N (Nat.le_succ M)))⟩
  have hn : ∀ M, (S M).Nonempty := by
    intro M
    obtain ⟨A,hA,he⟩ := h M
    exact ⟨⟨A,hK.1 A hA⟩,hA,he⟩
  obtain ⟨A,hA⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hn (hc.of_isClosed_subset (hs 0) Set.inter_subset_left) hs
  have hu := Set.mem_iInter.mp hA
  refine ⟨(A : Set ℂ),(hu 0).1,?_⟩
  intro n hn' x hx i hi
  exact (hu n).2 hx i (mem_batch.mpr ⟨n,⟨hn',le_rfl⟩,hi⟩)

theorem witness_measurable (F : I → Profile B) (u : Finset I) (L : ℝ) (K : Set (Set ℂ)) :
    MeasurableSet (witness F u L K) := by
  rw [witness_eq]
  exact (MeshEvent_closed _ _ _).measurableSet.preimage (eval_meas _)

theorem simultaneous_measurable (hK : CompactFamily K) (F : I → Profile B)
    (W : ℕ → Finset I) (N : ℕ) (L : ℝ) : MeasurableSet (simultaneous F W N L K) := by
  rw [one_witness hK]
  exact MeasurableSet.iInter fun _ => witness_measurable _ _ _ _

end ScaleProcess

end PeresOne.Lattice
end
end PartProcessWitness

section PartProcessBound

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

open ProbabilityTheory
variable {I : Type} {a B C R p L : ℝ} {F : I → Profile B} {b N : ℕ}
    {K : Set (Set ℂ)} {ν : ProbabilityMeasure (Sample I)} {W : ℕ → Finset I}

theorem simultaneous_bound (s : Plan b a C F W) (hj : Joint b F ν)
    (hK : CompactFamily K) (h : Brownian.Evidence K a R p)
    (hb : 1+R ≤ (b:ℝ)) (hN : 0 < N) (k : ℕ) :
    (ν : Measure (Sample I)).real
      (simultaneous F W N (Model.allowance B (limitBound b) k) K)ᶜ ≤
    (1 - Model.factor (limitBound b) (p/8))^k + 4*C*(1/2:ℝ)^N := by
  let L := Model.allowance B (limitBound b) k
  let bad (M : ℕ) := (witness F (batch W N M) L K)ᶜ
  have hm : Monotone bad := by
    intro i j hij
    apply Set.compl_subset_compl.mpr
    rintro z ⟨A,hA,hz⟩
    exact ⟨A,hA,hz.trans (region_anti F L z (batch_mono W N hij))⟩
  let π := (ν : Measure (Sample I))
  have ht : Tendsto (fun M => π.real (bad M)) atTop (𝓝 (π.real (⋃ M, bad M))) :=
    (ENNReal.tendsto_toReal (measure_ne_top π _)).comp (tendsto_measure_iUnion_atTop (μ := π) hm)
  rw [one_witness hK,Set.compl_iInter]
  exact le_of_tendsto ht (Eventually.of_forall fun M => witness_bound s hj h hb hN M k)

theorem high_probability (s : Plan b a C F W) (hj : Joint b F ν)
    (hK : CompactFamily K) (h : Brownian.Evidence K a R p) (hb : 1+R ≤ (b:ℝ))
    {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (L : ℝ) (N : ℕ), 0 ≤ L ∧ N₀ ≤ N ∧
      (ν : Measure (Sample I)).real (simultaneous F W N L K)ᶜ ≤ ε := by
  have hm := factor_small h (limitBound b)
  have he := Model.factor_pos (H := limitBound b) (div_pos h.2.2.1 (by norm_num : (0:ℝ)<8))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hm) (sub_lt_self 1 he)
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  obtain ⟨N,hN,hn,hc⟩ := choose_onset C N₀ (half_pos hε)
  exact ⟨_,N,Model.allowance_nn (by unfold limitBound; positivity) k,hN,
    (simultaneous_bound s hj hK h hb hn k).trans (by linarith only [hk,hc])⟩

def good (F : I → Profile B) (W : ℕ → Finset I) (K : Set (Set ℂ)) (z : Sample I) :=
  ∃ (L : ℝ) (N : ℕ), 0 ≤ L ∧ z ∈ simultaneous F W N L K

theorem almost_sure (s : Plan b a C F W) (hj : Joint b F ν)
    (hK : CompactFamily K) (h : Brownian.Evidence K a R p) (hb : 1+R ≤ (b:ℝ)) :
    ∀ᵐ z ∂(ν : Measure (Sample I)), good F W K z := by
  rw [ae_iff,←measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,N,hL,_,hh⟩ := high_probability s hj hK h hb hε 0
  rw [zero_add]
  exact (measureReal_mono (show {z | ¬good F W K z} ⊆ (simultaneous F W N L K)ᶜ from
    fun _ h' hu => h' ⟨L,N,hL,hu⟩)).trans hh

theorem pattern_all_scales {P : Measure Brownian.Path} [IsProbabilityMeasure P]
    (hP : IsBrownianReal Brownian.evaluate P)
    (hK : CompactFamily K) (ha : 0 < a)
    (hd : ∀ E ∈ K, ∃ x ∈ E, ∃ y ∈ E, 2*a ≤ dist x y)
    (hp : p < (Brownian.two P).real (Brownian.hitEvent 1 K)) (hp0 : 0 < p)
    (hb : 1 + 4/Real.sqrt p ≤ (b:ℝ)) (s : Plan b a C F W) :
    ∃! ν, Joint b F ν ∧
      (∀ k N : ℕ, 0 < N → (ν : Measure (Sample I)).real
        (simultaneous F W N (Model.allowance B (limitBound b) k) K)ᶜ ≤
        (1 - Model.factor (limitBound b) (p/8))^k + 4*C*(1/2:ℝ)^N) ∧
      ∀ᵐ z ∂(ν : Measure (Sample I)), good F W K z := by
  have hs := Brownian.evidence_of_cover hP hK.1 ha hd hp hp0
  obtain ⟨ν,hν,hu⟩ := joint_exists s.positive ha s.interior
  exact ⟨ν,⟨hν,fun k N hN => simultaneous_bound s hν hK hs hb hN k,
    almost_sure s hν hK hs hb⟩,fun _ h' => hu _ h'.1⟩

end ScaleProcess

end PeresOne.Lattice
end
end PartProcessBound
end ArchiveAllScales

section ArchiveOpposite
section PartLargeCompact

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

open TopologicalSpace Set Metric

theorem connected_limit :
    IsClosed {E : Compacts ℂ | IsPreconnected (E : Set ℂ)} := by
  apply isClosed_of_closure_subset
  intro E he
  change IsPreconnected (E : Set ℂ)
  rw [isPreconnected_closed_iff]
  intro A B ha hb hc h1 h2
  by_contra ht
  have hd : Disjoint ((E : Set ℂ) ∩ A) ((E : Set ℂ) ∩ B) :=
    Set.disjoint_left.mpr fun x hx hy => ht ⟨x,hx.1,hx.2,hy.2⟩
  obtain ⟨U,V,hu,hv,heU,heV,dh⟩ := SeparatedNhds.of_isCompact_isCompact
    (E.isCompact.inter_right ha) (E.isCompact.inter_right hb) hd
  have ho := (Compacts.isOpen_subsets_of_isOpen (hu.union hv)).inter
    ((Compacts.isOpen_inter_nonempty_of_isOpen hu).inter
      (Compacts.isOpen_inter_nonempty_of_isOpen hv))
  have hs : (E : Set ℂ) ⊆ U ∪ V := fun x hx =>
    (hc hx).imp (fun h => heU ⟨hx,h⟩) (fun h => heV ⟨hx,h⟩)
  obtain ⟨L,⟨hl,hu',hv'⟩,hp⟩ := mem_closure_iff.mp he _ ho
    ⟨hs,h1.mono (subset_inter inter_subset_left heU),h2.mono (subset_inter inter_subset_left heV)⟩
  obtain ⟨_,_,u,v⟩ := hp U V hu hv hl hu' hv'
  exact Set.disjoint_left.mp dh u v

theorem connected_closed : IsClosed {E : Compacts ℂ | IsConnected (E : Set ℂ)} := by
  have ht := (Compacts.isClosed_inter_nonempty_of_isClosed
    (isClosed_univ : IsClosed (Set.univ : Set ℂ))).inter connected_limit
  simp only [Set.inter_univ] at ht
  exact ht

theorem compact_large (m : ℕ) : CompactFamily (Brownian.large m) := by
  let pairs := {p : ℂ × ℂ | 1/((m:ℝ)+1) ≤ dist p.1 p.2}
  have hc : IsClosed pairs := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have he : Continuous (fun E : Compacts ℂ => E ×ˢ E) :=
    Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hd := (Compacts.isClosed_inter_nonempty_of_isClosed hc).preimage he
  have hb := Compacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0:ℂ) ((m:ℝ)+1))
  refine ⟨fun _ h => h.2.1,?_⟩
  apply Eq.mp (congrArg IsCompact ?_) (hb.inter_right (connected_closed.inter hd))
  ext E
  constructor
  · rintro ⟨hs,hcon,⟨x,y⟩,⟨hx,hy⟩,hp⟩
    exact ⟨hs,E.isCompact,hcon,x,hx,y,hy,hp⟩
  · rintro ⟨hs,_,hcon,x,hx,y,hy,hp⟩
    exact ⟨hs,hcon,(x,y),⟨hx,hy⟩,hp⟩

end ScaleProcess

end PeresOne.Lattice
end
end PartLargeCompact

section PartProcessSigns

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

variable {I J : Type} {s : ℝ} {a B : ℝ} {F : I → Profile B} {b : ℕ}

def mix (s : ℝ) (x : Twin J) : Twin J :=
  (fun j => s*(x.1 j+x.2 j),fun j => s*(x.1 j-x.2 j))

def turn (s : ℝ) (z : Sample I) : Sample I :=
  fun i => (s*((z i).1+(z i).2),s*((z i).1-(z i).2))

theorem mix_meas (s : ℝ) : Measurable (mix (J := J) s) := by
  unfold mix
  fun_prop

theorem turn_meas (s : ℝ) : Measurable (turn (I := I) s) := by
  unfold turn
  fun_prop

variable [Fintype J]

theorem project_mix (s : ℝ) (w : Twin J) :
    projection w ∘ mix s = projection (mix s w) := by
  ext x
  simp only [Function.comp_apply,projection,pair,mix,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem quad_mix (hs : 2*s^2 = 1) (A : J → J → ℝ) (w : Twin J) :
    twinQuad A (mix s w) = twinQuad A w := by
  simp only [mix,twinQuad,quadratic,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination ((w.1 i * w.1 j + w.2 i * w.2 j) * A i j) * hs

theorem law_mix (hs : 2*s^2 = 1) {A : J → J → ℝ} {μ : ProbabilityMeasure (Twin J)}
    (h : GaussianTwin μ (twinQuad A)) : GaussianTwin (μ.map (mix s)) (twinQuad A) := by
  intro w
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map
    (projection_continuous w).measurable (mix_meas _),project_mix]
  have hw := h (mix s w)
  rwa [quad_mix hs] at hw

theorem Joint.turn {ν : ProbabilityMeasure (Sample I)} (h : Joint b F ν)
    (hs : 2*s^2 = 1) : Joint b F (ν.map (ScaleProcess.turn s)) := by
  intro T
  let e := fun i : T => i.val
  have he : (ν.map (ScaleProcess.turn s)).map (eval e) = (ν.map (eval e)).map (mix s) := by
    apply Subtype.ext
    change ((ν.map (ScaleProcess.turn s)).map (eval e) : Measure (Twin T)) =
      ((ν.map (eval e)).map (mix s) : Measure (Twin T))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (eval_meas e) (turn_meas s),
      Measure.map_map (mix_meas s) (eval_meas e)]
    rfl
  rw [he]
  exact law_mix hs (h T)

end ScaleProcess

end PeresOne.Lattice
end
end PartProcessSigns

section PartProcessCone

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace ScaleProcess

open ProbabilityTheory
variable {I : Type} {a B C R p L : ℝ} {F : I → Profile B} {b : ℕ}
    {K : Set (Set ℂ)} {ν : ProbabilityMeasure (Sample I)} {W : ℕ → Finset I}

def cone (F : I → Profile B) (W : ℕ → Finset I) (K : Set (Set ℂ))
    (d : ℝ) (z : Sample I) :=
  ∃ (L : ℝ) (N : ℕ), 0 ≤ L ∧ ∃ A ∈ K,
    ∀ n ≥ N, ∀ x ∈ A, ∀ i ∈ W n, (F i).watches x → |(z i).2| - L ≤ d * (z i).1

theorem cone_of_good {d : ℝ} (hd : d = 1 ∨ d = -1) {z : Sample I}
    (h : good F W K (turn (d/Real.sqrt 2) z)) : cone F W K d z := by
  obtain ⟨L,N,hL,A,hA,h⟩ := h
  have hp := Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<2)
  refine ⟨L * Real.sqrt 2,N,by positivity,A,hA,?_⟩
  intro n hn x hx i hi he
  obtain ⟨hu,hv⟩ := h n hn hx i hi he
  simp only [turn,div_mul_eq_mul_div,le_div_iff₀ hp] at hu hv
  apply sub_le_iff_le_add.mpr
  rw [abs_le]
  rcases hd with rfl|rfl <;> constructor <;> linarith only [hu,hv]

theorem cone_ae (s : Plan b a C F W) (hj : Joint b F ν) (hK : CompactFamily K)
    (h : Brownian.Evidence K a R p) (hb : 1+R ≤ (b:ℝ)) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∀ᵐ z ∂(ν : Measure (Sample I)), cone F W K d z := by
  have hs : 2*(d/Real.sqrt 2)^2 = 1 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rcases hd with rfl|rfl <;> norm_num
  have ht := almost_sure s (hj.turn hs) hK h hb
  rw [ProbabilityMeasure.toMeasure_map] at ht
  exact (ae_of_ae_map (turn_meas _).aemeasurable ht).mono fun _ hz => cone_of_good hd hz

theorem opposite (s : Plan b a C F W) (hK : CompactFamily K)
    (h : Brownian.Evidence K a R p) (hb : 1+R ≤ (b:ℝ)) :
    ∃! ν, Joint b F ν ∧
      ∀ᵐ z ∂(ν : Measure (Sample I)), cone F W K 1 z ∧ cone F W K (-1) z := by
  obtain ⟨ν,hν,hu⟩ := joint_exists s.positive h.1 s.interior
  exact ⟨ν,⟨hν,(cone_ae s hν hK h hb (Or.inl rfl)).and
    (cone_ae s hν hK h hb (Or.inr rfl))⟩,fun _ h' => hu _ h'.1⟩

theorem event_opposite {P : Measure Brownian.Path} [IsProbabilityMeasure P]
    (hP : IsBrownianReal Brownian.evaluate P)
    (hp : 0 < Brownian.two P Brownian.event) :
    ∃ (m b₀ : ℕ) (a : ℝ), 0 < a ∧
      ∀ b ≥ b₀, ∀ (I : Type) (B C : ℝ) (F : I → Profile B) (W : ℕ → Finset I),
        Plan b a C F W → ∃! ν, Joint b F ν ∧
          ∀ᵐ z ∂(ν : Measure (Sample I)),
            cone F W (Brownian.large m) 1 z ∧ cone F W (Brownian.large m) (-1) z := by
  obtain ⟨m,a,R,p,h⟩ := Brownian.evidence_of_event hP hp
  obtain ⟨b₀,hb⟩ := exists_nat_gt (1+R)
  refine ⟨m,b₀,a,h.1,?_⟩
  intro b hb' I B C F W s
  exact opposite s (compact_large m) h (hb.le.trans (Nat.cast_le.mpr hb'))

end ScaleProcess

end PeresOne.Lattice
end
end PartProcessCone
end ArchiveOpposite

section ArchiveWindowPlan
section PartDyadicNodes

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

variable {K N n j q : ℕ}

abbrev Domain (K : ℕ) := ↥(Sine.solid (K:ℝ))
abbrev Slot (N : ℕ) := {p : ℕ × ℤ // N ≤ p.1 ∧ p.2 ∈ shifts p.1}
abbrev Index (K N : ℕ) := Slot N × Domain K

def stepSize (q : ℕ) := (1/2:ℝ)^q
def depth (n j : ℕ) := 12*n + 4*j
def widthAt (K q : ℕ) := K*2^q

theorem step_pos (q : ℕ) : 0 < stepSize q := by unfold stepSize; positivity

theorem step_scale (q : ℕ) : stepSize q * (2:ℝ)^q = 1 := by
  rw [stepSize,←mul_pow]
  norm_num

theorem width_scale (K q : ℕ) : stepSize q * widthAt K q = (K:ℝ) := by
  rw [widthAt,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm,step_scale,mul_one]

def vertex (K q : ℕ) (v : V (widthAt K q)) : Domain K :=
  ⟨site (stepSize q) v, by
    obtain ⟨h1,h2⟩ := (coord_in (step_pos q) v.val).mpr v.property
    rw [width_scale] at h1 h2
    exact ⟨h1,h2⟩⟩

open scoped Classical in
def nodes (K q : ℕ) : Finset (Domain K) := univ.image (vertex K q)

theorem nodes_card (K q : ℕ) :
    ((nodes K q).card : ℝ) ≤ (2*(K:ℝ)+1)^2 * (2:ℝ)^(2*q) := by
  classical
  have he := card_image_le (s := univ) (f := vertex K q)
  rw [card_univ,vertices] at he
  refine (Nat.cast_le (α := ℝ)).mpr he |>.trans ?_
  rw [pow_mul',←mul_pow]
  unfold widthAt
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := q)]

theorem floor_node (x : ℝ) (hx : |x| ≤ K) (q : ℕ) :
    ∃ i : ℤ, (-(widthAt K q:ℤ) ≤ i ∧ i ≤ widthAt K q) ∧
      |x - stepSize q*i| ≤ stepSize q := by
  have hh := step_pos q
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  let i := ⌊x / stepSize q⌋
  have hi : (i:ℝ) * stepSize q ≤ x := (le_div_iff₀ hh).mp (Int.floor_le _)
  have he := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / stepSize q))
  refine ⟨i,⟨?_,?_⟩,?_⟩
  · rw [Int.le_floor,le_div_iff₀ hh,Int.cast_neg,Int.cast_natCast,neg_mul,mul_comm,width_scale]
    exact hl
  · have hh' : (i:ℝ) ≤ (widthAt K q:ℝ) := by
      rw [←mul_le_mul_iff_left₀ hh,mul_comm (widthAt K q:ℝ),width_scale]
      exact hi.trans hu
    exact_mod_cast hh'
  · rw [abs_of_nonneg (by linarith only [hi] : 0 ≤ x - stepSize q * i)]
    change x < ((i:ℝ)+1)*stepSize q at he
    linarith only [he]

theorem near_node (x : Domain K) (q : ℕ) :
    ∃ y ∈ nodes K q, dist x.val y.val ≤ 2*stepSize q := by
  classical
  obtain ⟨i,hi,he⟩ := floor_node _ x.property.1 q
  obtain ⟨j,hj,hf⟩ := floor_node _ x.property.2 q
  let v : V (widthAt K q) := ⟨(i,j),mem_box.mpr ⟨hi,hj⟩⟩
  refine ⟨vertex K q v,mem_image_of_mem _ (mem_univ v),?_⟩
  rw [Complex.dist_eq,two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,vertex,site,coord_re,coord_im,v]
  exact add_le_add he hf

def snap (q : ℕ) (x : Domain K) : Domain K := (near_node x q).choose
theorem snap_mem (q : ℕ) (x : Domain K) : snap q x ∈ nodes K q :=
  (near_node x q).choose_spec.1
theorem snap_dist (q : ℕ) (x : Domain K) : dist x.val (snap q x).val ≤ 2*stepSize q :=
  (near_node x q).choose_spec.2

end Window

end PeresOne.Lattice
end
end PartDyadicNodes

section PartDyadicPlan

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

variable {K N b n : ℕ} {a B : ℝ} {φ : ℂ → ℝ}

def slots (N n : ℕ) : Finset (Slot N) :=
  if hn : N ≤ n then
    (shifts n).attach.image fun t => ⟨(n,t.val),hn,t.property⟩
  else ∅

theorem mem_slots {s : Slot N} : s ∈ slots N n ↔ s.val.1 = n := by
  obtain ⟨⟨m,t⟩,hm,ht⟩ := s
  change N ≤ m at hm
  constructor
  · intro h
    rw [slots] at h
    split at h
    · obtain ⟨u,_,e⟩ := mem_image.mp h
      exact (congrArg (fun p : Slot N => p.val.1) e).symm
    · simp at h
  · intro he
    change m = n at he
    subst n
    rw [slots,dite_eq_left hm]
    exact mem_image.mpr ⟨⟨t,ht⟩,mem_attach _ _,rfl⟩

theorem slots_card (hN : 0 < N) (n : ℕ) : (slots N n).card ≤ n := by
  rw [slots]
  split
  · next h =>
    exact card_image_le.trans (card_attach.trans_le (shifts_size (hN.trans_le h)))
  · simp

def windowsAt (K N n : ℕ) : Finset (Index K N) :=
  slots N n ×ˢ nodes K (depth n 0)

def cost (K : ℕ) := (2*(K:ℝ)+1)^2

theorem level_size (K : ℕ) (hN : 0 < N) (n : ℕ) :
    ((windowsAt K N n).card : ℝ) ≤ cost K * ((2:ℝ)^25)^n := by
  rw [windowsAt,card_product,Nat.cast_mul]
  have hp : 0 ≤ cost K := sq_nonneg _
  apply level_count hp
  refine (mul_le_mul (Nat.cast_le.mpr (slots_card hN n)) (nodes_card K (depth n 0))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
  rw [show 2*depth n 0 = 24*n by unfold depth; omega]
  unfold cost
  ring

def profiles (K : ℕ) (h : Kernel φ B) (hN : 0 < N) (i : Index K N) : Profile B :=
  profile h (hN.trans_le i.1.property.1) i.1.val.2 i.2.val

structure Geometry (K b N : ℕ) (a : ℝ) : Prop where
  start : 0 < N
  margin : 2*(K:ℝ) + a/3 ≤ (b:ℝ)
  small : ∀ n ≥ N, ∀ t ∈ shifts n, ∀ i, rad n t i ≤ a/12

theorem Geometry.fits (g : Geometry K b N a) (h : Kernel φ B) (i : Index K N) :
    (profiles K h g.start i).Fits b a (tol i.1.val.1) := by
  have he := (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add i.2.property.1 i.2.property.2)
  exact profile_fits h (g.start.trans_le i.1.property.1) i.1.property.2
    (g.small _ i.1.property.1 _ i.1.property.2) (by linarith only [he,g.margin])

theorem Geometry.plan (g : Geometry K b N a) (h : Kernel φ B) :
    ScaleProcess.Plan b a (cost K) (profiles K h g.start) (windowsAt K N) := by
  refine ⟨h.positive,sq_nonneg _,fun i => ⟨_,tol_pos _,g.fits h i⟩,?_,level_size K g.start⟩
  exact fun _ _ hi => mem_slots.mp (mem_product.mp hi).1

theorem watches_snap (K : ℕ) (h : Kernel φ B) (hN : 0 < N) (s : Slot N) (x : Domain K) :
    (profiles K h hN (s,snap (depth s.val.1 0) x)).watches x.val := by
  let n := s.val.1
  change dist (snap (depth n 0) x).val x.val < tol n
  rw [dist_comm]
  refine (snap_dist _ _).trans_lt ?_
  simp only [depth,mul_zero,add_zero,tol,stepSize]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

end Window

end PeresOne.Lattice
end
end PartDyadicPlan

section PartSmoothKernel

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open scoped ContDiff

def bump (z : ℂ) := Real.smoothTransition (1 - ‖z‖^2)
def total := ∫ z, bump z
def rho (z : ℂ) := bump z / total

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem bump_support (z : ℂ) (h : bump z ≠ 0) : ‖z‖ ≤ 1 := by
  by_contra! hz
  exact h (Real.smoothTransition.zero_of_nonpos (by nlinarith))

theorem bump_compact : HasCompactSupport bump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 1) fun z h =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact bump_support z h)

theorem total_pos : 0 < total :=
  bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero bump_compact
    (fun z => Real.smoothTransition.nonneg _) (x := 0)
    (by rw [bump,Real.smoothTransition.one_of_one_le (by simp)]; norm_num)

theorem rho_smooth : ContDiff ℝ ∞ rho := bump_smooth.div_const _

theorem rho_radial {x y : ℂ} (h : ‖x‖ = ‖y‖) : rho x = rho y := by
  simp only [rho,bump,h]

theorem rho_kernel : Kernel rho (1/total) := by
  refine ⟨one_div_pos.mpr total_pos,rho_smooth.continuous,
    fun z => div_nonneg (Real.smoothTransition.nonneg _) total_pos.le,
    fun z => div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) total_pos.le,?_,?_⟩
  · rw [show rho = fun z => bump z / total from rfl,integral_div]
    exact div_self total_pos.ne'
  · intro z hz
    exact bump_support z fun he => hz (by rw [rho,he,zero_div])

def Regular (φ : ℂ → ℝ) (M : ℝ) := 0 < M ∧ ∀ x y, |φ x - φ y| ≤ M * dist x y

theorem regular_of_smooth {φ : ℂ → ℝ} {B : ℝ} (h : Kernel φ B) (hc : ContDiff ℝ 1 φ) :
    ∃ M, Regular φ M := by
  have hs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 1) fun z hz =>
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.support _ hz)
  obtain ⟨M,hM⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x y => ?_⟩
  rw [←Real.norm_eq_abs,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => hc.differentiable one_ne_zero z) (fun z _ => (hM z).trans (le_max_right _ M))
    (convex_univ) (Set.mem_univ y) (Set.mem_univ x)

theorem rho_regular : ∃ M, Regular rho M :=
  regular_of_smooth rho_kernel (rho_smooth.of_le (by simp))

end Window

end PeresOne.Lattice
end
end PartSmoothKernel

section PartKernelDifference

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

variable {B a M r : ℝ} {φ : ℂ → ℝ} {b K N n : ℕ} {t : ℤ}

theorem scaled_diff (h : Regular φ M) (hr : 0 < r) (x y z : ℂ) :
    |scaled φ x r z - scaled φ y r z| ≤ M * dist x y / r^3 := by
  rw [scaled,scaled,←sub_div,abs_div,abs_of_nonneg (sq_nonneg r)]
  refine (div_le_div_of_nonneg_right (h.2 _ _) (sq_nonneg _)).trans_eq ?_
  rw [dist_eq_norm,←smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le),dist_eq_norm]
  field_simp

theorem profile_diff (h : Kernel φ B) (hl : Regular φ M) (hn : 0 < n)
    (ht : t ∈ shifts n) (x y z : ℂ) :
    |(profile h hn t x).mean z - (profile h hn t y).mean z| ≤
      M * (2:ℝ)^(9*n) * dist x y := by
  simp only [Profile.mean,profile,←sub_div,←sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [div_le_iff₀ (by positivity)]
  let d := M * (2:ℝ)^(9*n) * dist x y
  have he (i : ℕ) (hi : i ∈ range n) :
      |scaled φ x (rad n t i) z - scaled φ y (rad n t i) z| ≤ d := by
    refine (scaled_diff hl (rad_pos n t i) x y z).trans ?_
    have hp := hl.1
    refine (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < ((1/2:ℝ)^(3*n))^3)
      (pow_le_pow_left₀ (by positivity) (rad_lower ht (mem_range.mp hi)) 3)).trans_eq ?_
    rw [←pow_mul,show 3*n*3 = 9*n by omega,one_div,inv_pow,div_inv_eq_mul]
    unfold d
    ring
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]))

theorem green_diff {U V T : Profile B} (h : U.Fits b a r) (hV : V.Fits b a r)
    (hT : T.Fits b a r) (hr : 0 < r) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ z, |V.mean z - T.mean z| ≤ ε) :
    |Sine.green ((b:ℝ)+1) U.mean V.mean - Sine.green ((b:ℝ)+1) U.mean T.mean| ≤
    ε * (2 * limitBound b) :=
  le_of_tendsto (((Sine.probe_limit h hV hr).sub (Sine.probe_limit h hT hr)).abs)
    (Sine.probe_sub h hr hε fun z _ => he z)

def varianceCap (b : ℕ) (M : ℝ) := 4 * M * limitBound b

theorem difference_bound (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (s : Slot N) (x y : Domain K) :
    let A := greenMatrix b (profiles K h g.start)
    let i := (s,x)
    let j := (s,y)
    A i i - A i j - (A j i - A j j) ≤
      varianceCap b M * (2:ℝ)^(9*s.val.1) * dist x.val y.val := by
  let i := (s,x)
  let j := (s,y)
  let P := profiles K h g.start
  let ε := M * (2:ℝ)^(9*s.val.1) * dist x.val y.val
  have hp := hl.1
  have hn : 0 ≤ ε := by unfold ε; positivity
  have he : ∀ z, |(P i).mean z - (P j).mean z| ≤ ε :=
    profile_diff h hl (g.start.trans_le s.property.1) s.property.2 x.val y.val
  have hi := (abs_le.mp (green_diff (g.fits h i) (g.fits h i) (g.fits h j)
    (tol_pos _) hn he)).2
  have hj := (abs_le.mp (green_diff (g.fits h j) (g.fits h i) (g.fits h j)
    (tol_pos _) hn he)).1
  exact (sub_le_sub hi hj).trans_eq (by unfold ε varianceCap; ring)

end Window

end PeresOne.Lattice
end
end PartKernelDifference
end ArchiveWindowPlan

section ArchiveWindowTails
section PartMgfPower

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ProbabilityTheory
open scoped NNReal

variable {u t : ℝ} {v : ℝ≥0}

theorem square_exponent (ht : 0 < t) (hu : 0 < u) (hv : (v:ℝ) ≤ u) :
    -(t/u)*t + (v:ℝ)*(t/u)^2/2 ≤ -(t^2/(2*u)) := by
  refine le_trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2))) ?_
  field_simp
  linarith

theorem exp_power (ht : 0 < t) (hu : 0 < u) (p : ℕ) :
    Real.exp (-(t^2/(2*u))) ≤ p.factorial * (2*u/t^2)^p := by
  let x := t^2/(2*u)
  have hx : 0 < x := by unfold x; positivity
  have he := Real.pow_div_factorial_le_exp x hx.le p
  have hp : (0:ℝ) < p.factorial := by positivity
  rw [Real.exp_neg,show 2*u/t^2 = x⁻¹ by unfold x; rw [inv_div],inv_pow,
    ←div_eq_mul_inv,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [(div_le_iff₀ hp).mp he]

theorem gaussian_power (ht : 0 < t) (hu : 0 < u) (hv : (v:ℝ) ≤ u) (p : ℕ) :
    (gaussianReal 0 v).real {x | t < |x|} ≤ 2 * p.factorial * (2*u/t^2)^p := by
  let μ := gaussianReal 0 v
  have h₁ := measure_ge_le_exp_mul_mgf (X := id) (μ := μ) t (div_pos ht hu).le
    (integrable_exp_mul_gaussianReal _)
  have h₂ := measure_le_le_exp_mul_mgf (X := id) (μ := μ) (-t)
    (neg_nonpos.mpr (div_pos ht hu).le) (integrable_exp_mul_gaussianReal _)
  have hb : {x : ℝ | t < |x|} ⊆ {x | t ≤ id x} ∪ {x | id x ≤ -t} := by
    intro x h
    change t < |x| at h
    change t ≤ x ∨ x ≤ -t
    by_contra! hh
    exact (not_le_of_gt h) (abs_le.mpr ⟨hh.2.le,hh.1.le⟩)
  refine (measureReal_mono (μ := μ) hb).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  simp only [μ,mgf_id_gaussianReal,zero_mul,zero_add,neg_sq,neg_neg,←Real.exp_add]
  have hs := (Real.exp_le_exp.mpr (square_exponent ht hu hv)).trans (exp_power ht hu p)
  rw [show t/u * -t = -(t/u)*t by ring]
  linarith only [hs]

theorem mapped_power {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hm : Measurable X) (hl : μ.map X = gaussianReal 0 v)
    (ht : 0 < t) (hu : 0 < u) (hv : (v:ℝ) ≤ u) (p : ℕ) :
    μ.real {x | t < |X x|} ≤ 2 * p.factorial * (2*u/t^2)^p := by
  have he := gaussian_power ht hu hv p
  have hs : MeasurableSet {x : ℝ | t < |x|} :=
    (isOpen_lt continuous_const continuous_id.abs).measurableSet
  rw [←hl,measureReal_def,Measure.map_apply hm hs] at he
  exact he

end Window

end PeresOne.Lattice
end
end PartMgfPower

section PartDiffPower

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ProbabilityTheory
open scoped NNReal

open ScaleProcess

def weights₂ (c : Bool) : Twin Bool :=
  if c then (fun i => if i then 1 else -1,0) else (0,fun i => if i then 1 else -1)

def select (c : Bool) (x : ℝ × ℝ) := if c then x.1 else x.2

theorem quad₂ (A : Bool → Bool → ℝ) (c : Bool) :
    twinQuad A (weights₂ c) = A true true - A true false - (A false true - A false false) := by
  cases c <;> simp [weights₂,twinQuad,quadratic] <;> ring

variable {I : Type} {ν : ProbabilityMeasure (Sample I)} {a B u t : ℝ} {F : I → Profile B} {b : ℕ}

theorem projected₂ (e : Bool → I) (c : Bool) :
    projection (weights₂ c) ∘ ScaleProcess.eval e =
      fun z => select c (z (e true)) - select c (z (e false)) := by
  ext z
  cases c <;> simp [projection,weights₂,select,ScaleProcess.eval,pair,sub_eq_add_neg]

theorem projected_law (hj : Joint b F ν) (i j : I) (c : Bool) :
    ∃ v : ℝ≥0, (v:ℝ) = greenMatrix b F i i - greenMatrix b F i j -
        (greenMatrix b F j i - greenMatrix b F j j) ∧
      (ν : Measure (Sample I)).map (fun z => select c (z i) - select c (z j)) =
        gaussianReal 0 v := by
  let e (k : Bool) := if k then i else j
  obtain ⟨hn,he⟩ := hj.apply e (weights₂ c)
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map
    (projection_continuous _).measurable (eval_meas _),projected₂] at he
  exact ⟨⟨_,hn⟩,quad₂ (greenMatrix b (F ∘ e)) c,he⟩

theorem increment_power (hj : Joint b F ν) (i j : I) (ht : 0 < t) (hu : 0 < u)
    (hv : greenMatrix b F i i - greenMatrix b F i j -
      (greenMatrix b F j i - greenMatrix b F j j) ≤ u) (p : ℕ) :
    (ν : Measure (Sample I)).real {z | t < dist (z i) (z j)} ≤
      4 * p.factorial * (2*u/t^2)^p := by
  let E (c : Bool) := {z : Sample I | t < |select c (z i) - select c (z j)|}
  have he (c : Bool) : (ν : Measure (Sample I)).real (E c) ≤
      2 * p.factorial * (2*u/t^2)^p := by
    obtain ⟨v,hv',hl⟩ := projected_law hj i j c
    exact mapped_power (by cases c <;> simp only [select] <;> fun_prop)
      hl ht hu (hv'.trans_le hv) p
  have hsub : {z : Sample I | t < dist (z i) (z j)} ⊆ E true ∪ E false := by
    intro z hz
    change t < dist (z i) (z j) at hz
    simpa only [Prod.dist_eq,lt_max_iff,Real.dist_eq,E,Set.mem_union,Set.mem_ofPred_eq,
      select,ite_true,Bool.false_eq_true,ite_false] using hz
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (he true) (he false)).trans_eq (by ring)))

variable {K N : ℕ} {M : ℝ} {φ : ℂ → ℝ}

theorem local_power (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    {ν : ProbabilityMeasure (Sample (Index K N))} (hj : Joint b (profiles K h g.start) ν)
    (s : Slot N) (x y : Domain K) {d : ℝ} (hd : 0 < d)
    (he : dist x.val y.val ≤ d) (ht : 0 < t) (p : ℕ) :
    (ν : Measure (Sample (Index K N))).real {z | t < dist (z (s,x)) (z (s,y))} ≤
      4 * p.factorial * (2*(varianceCap b M * (2:ℝ)^(9*s.val.1) * d)/t^2)^p := by
  have hM := hl.1
  have hu : 0 < varianceCap b M := by unfold varianceCap limitBound; positivity
  exact increment_power hj (s,x) (s,y) ht (by positivity)
    ((difference_bound g h hl s x y).trans (mul_le_mul_of_nonneg_left he (by positivity))) p

end Window

end PeresOne.Lattice
end
end PartDiffPower

section PartNetCost

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ProbabilityTheory
open scoped NNReal

open ScaleProcess

open scoped Classical in
def pool (K n j : ℕ) := nodes K (depth n j) ∪ nodes K (depth n (j+1))

abbrev Edge (K N : ℕ) := Slot N × Domain K × Domain K
def edges (K N n j : ℕ) : Finset (Edge K N) :=
  slots N n ×ˢ (pool K n j ×ˢ pool K n j)

def netCost (K : ℕ) := (512 * cost K)^2

theorem pool_card (K n j : ℕ) :
    ((pool K n j).card : ℝ) ≤ (512 * cost K) * (2:ℝ)^(24*n + 8*j) := by
  classical
  have he := Nat.cast_le (α := ℝ) |>.mpr
    (card_union_le (nodes K (depth n j)) (nodes K (depth n (j+1))))
  rw [Nat.cast_add] at he
  refine he.trans ((add_le_add (nodes_card K _) (nodes_card K _)).trans ?_)
  rw [show 2*depth n j = 24*n+8*j by unfold depth; omega,
    show 2*depth n (j+1) = 24*n+8*j+8 by unfold depth; omega,
    pow_add (2:ℝ) (24*n+8*j) 8]
  unfold cost
  have hp : 0 ≤ (2*(K:ℝ)+1)^2 * (2:ℝ)^(24*n+8*j) := by positivity
  linarith only [hp]

theorem edges_card (K : ℕ) {N : ℕ} (hN : 0 < N) (n j : ℕ) :
    ((edges K N n j).card : ℝ) ≤ netCost K * (2:ℝ)^(49*n + 16*j) := by
  have hs : ((slots N n).card : ℝ) ≤ 2^n := by
    exact_mod_cast (slots_card hN n).trans (Nat.lt_two_pow_self (n := n)).le
  rw [edges,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have hc := pool_card K n j
  refine (mul_le_mul hs
    (mul_self_le_mul_self (Nat.cast_nonneg _) hc) (by positivity) (by positivity)).trans_eq ?_
  rw [show 49*n+16*j = n+(24*n+8*j)+(24*n+8*j) by omega,pow_add,pow_add]
  unfold netCost
  ring

theorem shrink (V : ℝ) (n j : ℕ) :
    2*(V * (2:ℝ)^(9*n) * (6*stepSize (depth n j))) / stepSize j ^ 2 =
      (12*V) * (1/2:ℝ)^(3*n + 2*j) := by
  have he : depth n j = 9*n + (3*n+2*j) + (j+j) := by unfold depth; omega
  rw [stepSize,he,pow_add,pow_add (1/2:ℝ) (9*n),pow_add (1/2:ℝ) j j,stepSize]
  have hp : (1/2:ℝ)^j ≠ 0 := by positivity
  rw [show (1/2:ℝ)^(9*n) = ((2:ℝ)^(9*n))⁻¹ by rw [one_div,inv_pow]]
  field_simp
  ring

def penalty (V : ℝ) := 4 * (Nat.factorial 20:ℝ) * (12*V)^20

theorem decay (V : ℝ) (K n j : ℕ) :
    (netCost K * (2:ℝ)^(49*n + 16*j)) *
      (4 * (Nat.factorial 20:ℝ) *
        (2*(V * 2^(9*n) * (6*stepSize (depth n j))) / stepSize j ^ 2)^20) ≤
      (netCost K * penalty V) * ((1/2:ℝ)^n * (1/2:ℝ)^j) := by
  have hm : (1/2:ℝ)^(11*n+24*j) ≤ (1/2:ℝ)^n * (1/2:ℝ)^j := by
    rw [←pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [shrink,mul_pow,←pow_mul,
    show (3*n+2*j)*20 = (49*n+16*j)+(11*n+24*j) by omega,pow_add (1/2:ℝ)]
  have he : (2:ℝ)^(49*n+16*j) * (1/2:ℝ)^(49*n+16*j) = 1 := by rw [←mul_pow]; norm_num
  have hp : 0 ≤ netCost K * penalty V := by unfold netCost penalty; positivity
  refine le_trans (b := netCost K * penalty V * (1/2:ℝ)^(11*n+24*j)) ?_
    (mul_le_mul_of_nonneg_left hm hp)
  exact le_of_eq (by
    unfold penalty
    linear_combination (netCost K * (4 * (Nat.factorial 20:ℝ) * (12*V)^20) *
      (1/2:ℝ)^(11*n+24*j)) * he)

end Window

end PeresOne.Lattice
end
end PartNetCost

section PartNetControl

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ProbabilityTheory
open scoped NNReal

open ScaleProcess
abbrev Data (K N : ℕ) := Sample (Index K N)

variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}

def badEdge (n j : ℕ) (u : Edge K N) : Set (Data K N) :=
  {z | dist u.2.1.val u.2.2.val ≤ 6*stepSize (depth n j) ∧
    stepSize j < dist (z (u.1,u.2.1)) (z (u.1,u.2.2))}

def badNet (K N n j : ℕ) : Set (Data K N) :=
  ⋃ u ∈ edges K N n j, badEdge n j u

theorem bad_cost (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) (n j : ℕ) :
    (ν : Measure (Data K N)).real (badNet K N n j) ≤
      (netCost K * penalty (varianceCap b M)) * ((1/2:ℝ)^n * (1/2:ℝ)^j) := by
  let V := varianceCap b M
  let D := 6*stepSize (depth n j)
  let c := 4 * (Nat.factorial 20:ℝ) * (2*(V * 2^(9*n) * D)/stepSize j ^ 2)^20
  have hc : 0 ≤ c := by unfold c; positivity
  have he (u : Edge K N) (hu : u ∈ edges K N n j) :
      (ν : Measure (Data K N)).real (badEdge n j u) ≤ c := by
    obtain ⟨s,x,y⟩ := u
    have hs : s.val.1 = n := mem_slots.mp (mem_product.mp hu).1
    by_cases hn : dist x.val y.val ≤ D
    · have hp := local_power g h hl hj s x y (show 0 < D from mul_pos (by norm_num) (step_pos _)) hn (step_pos j) 20
      rw [hs] at hp
      exact (measureReal_mono (μ := (ν : Measure (Data K N))) (s₁ := badEdge n j (s,x,y))
        (s₂ := {z | stepSize j < dist (z (s,x)) (z (s,y))}) (fun _ hz => hz.2)).trans hp
    · have hm : badEdge n j (s,x,y) = ∅ := Set.eq_empty_of_forall_notMem
        fun _ hz => hn hz.1
      rw [hm,measureReal_empty]
      exact hc
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (edges_card K g.start n j) hc).trans (decay V K n j)

def Controlled (z : Data K N) (n j : ℕ) : Prop :=
  ∀ s ∈ slots N n, ∀ x ∈ pool K n j, ∀ y ∈ pool K n j,
    dist x.val y.val ≤ 6*stepSize (depth n j) → dist (z (s,x)) (z (s,y)) ≤ stepSize j

def Stable (z : Data K N) : Prop :=
  ∃ L : ℕ, ∀ n j : ℕ, L ≤ n+j → Controlled z n j

theorem control_of_not_bad {z : Data K N} {n j : ℕ} (h : z ∉ badNet K N n j) :
    Controlled z n j := by
  intro s hs x hx y hy hd
  by_contra! he
  exact h (Set.mem_iUnion₂.mpr ⟨(s,x,y),mem_product.mpr ⟨hs,mem_product.mpr ⟨hx,hy⟩⟩,hd,he⟩)

theorem ae_stable (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), Stable z := by
  let X := netCost K * penalty (varianceCap b M)
  let u := fun p : ℕ × ℕ => X * ((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2)
  let bad := fun p : ℕ × ℕ => badNet K N p.1 p.2
  have ht := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hn : ∀ p, 0 ≤ u p := by intro p; unfold u X netCost penalty; positivity
  have hu : Summable u := (ht.mul_of_nonneg ht (fun _ => by positivity)
    (fun _ => by positivity)).mul_left X
  have hs : ∑' p, (ν : Measure (Data K N)) (bad p) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun p => ENNReal.ofReal (u p))
      (fun p => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn p)).mpr
        (bad_cost g h hl hj p.1 p.2))) ?_
    rw [←ENNReal.ofReal_tsum_of_nonneg hn hu]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_finite_setOfPred_mem (s := bad) hs] with z hz
  obtain ⟨L,hL⟩ := (hz.image (fun p => p.1 + p.2)).bddAbove
  refine ⟨L+1,fun n j hnj => control_of_not_bad ?_⟩
  intro he
  exact (not_le_of_gt hnj) (hL ⟨(n,j),he,rfl⟩)

end Window

end PeresOne.Lattice
end
end PartNetControl
end ArchiveWindowTails

section ArchiveSpatialVersion
section PartChainSample

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

def series (z : Data K N) (s : Slot N) (x : Domain K) (j : ℕ) :=
  z (s,snap (depth s.val.1 j) x)

theorem step_limit : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem step_anti : Antitone stepSize :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem snaps (n j : ℕ) (x y : Domain K)
    (h : dist x.val y.val ≤ stepSize (depth n j)) :
    dist (snap (depth n j) x).val (snap (depth n j) y).val ≤ 6 * stepSize (depth n j) := by
  let q := depth n j
  have hx := (dist_comm _ _).trans_le (snap_dist q x)
  have hy := snap_dist q y
  refine (dist_triangle4 _ x.val y.val _).trans ?_
  linarith only [hx,h,hy,step_pos q]

theorem snaps_next (n j : ℕ) (x : Domain K) :
    dist (snap (depth n j) x).val (snap (depth n (j+1)) x).val ≤ 6 * stepSize (depth n j) := by
  have hx := (dist_comm _ _).trans_le (snap_dist (depth n j) x)
  have hy := snap_dist (depth n (j+1)) x
  have he := step_anti (show depth n j ≤ depth n (j+1) by unfold depth; omega)
  exact (dist_triangle _ x.val _).trans (by linarith only [hx,hy,he,step_pos (depth n j)])

theorem snap_pool (n j : ℕ) (x : Domain K) : snap (depth n j) x ∈ pool K n j := by
  classical
  exact mem_union_left _ (snap_mem _ _)

theorem snap_pool_next (n j : ℕ) (x : Domain K) :
    snap (depth n (j+1)) x ∈ pool K n j := by
  classical
  exact mem_union_right _ (snap_mem _ _)

theorem series_step (s : Slot N) (x : Domain K) (hj : Controlled z s.val.1 j) :
    dist (series z s x j) (series z s x (j+1)) ≤ stepSize j :=
  hj s (mem_slots.mpr rfl) _ (snap_pool _ _ x) _ (snap_pool_next _ _ x) (snaps_next _ _ _)

def After (z : Data K N) (L : ℕ) := ∀ n j : ℕ, L ≤ n+j → Controlled z n j

theorem After.series_bound (h : After z L) (s : Slot N) (x : Domain K)
    (hj : L ≤ s.val.1+j) {k : ℕ} (hk : j ≤ k) :
    dist (series z s x j) (series z s x k) ≤ 2*stepSize j := by
  refine (dist_le_Ico_sum_dist _ hk).trans ((sum_le_sum ?_).trans
    (tail_half (Ico j k) j (fun i hi => (mem_Ico.mp hi).1)))
  intro i hi
  exact series_step s x (h _ _ (hj.trans (Nat.add_le_add_left (mem_Ico.mp hi).1 _)))

theorem Stable.cauchy (h : Stable z) (s : Slot N) (x : Domain K) :
    CauchySeq (series z s x) := by
  obtain ⟨L,hl⟩ := h
  change After z L at hl
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j,hj,hq⟩ := ((eventually_ge_atTop L).and
    (step_limit.eventually_lt_const (half_pos hε))).exists
  refine ⟨j,fun k hk => ?_⟩
  rw [dist_comm]
  exact (hl.series_bound s x (by omega) hk).trans_lt (by linarith only [hq])

open scoped Classical in
def interpolate (z : Data K N) (s : Slot N) (x : Domain K) : ℝ × ℝ :=
  if Stable z then limUnder atTop (series z s x) else 0

theorem Stable.tendsto (h : Stable z) (s : Slot N) (x : Domain K) :
    Tendsto (series z s x) atTop (𝓝 (interpolate z s x)) := by
  rw [interpolate,ite_eq_left h]
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (h.cauchy s x)
  rwa [hu.limUnder_eq]

theorem After.error (h : After z L) (s : Slot N) (x : Domain K) (hj : L ≤ s.val.1+j) :
    dist (series z s x j) (interpolate z s x) ≤ 2*stepSize j := by
  have ht := Stable.tendsto ⟨L,h⟩ s x
  exact le_of_tendsto (tendsto_const_nhds.dist ht)
    ((eventually_ge_atTop j).mono fun _ hk => h.series_bound s x hj hk)

end Window

end PeresOne.Lattice
end
end PartChainSample

section PartContinuousWindows

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

theorem After.modulus (h : After z L) (s : Slot N) (x y : Domain K)
    (hj : L ≤ s.val.1+j) (he : dist x.val y.val ≤ stepSize (depth s.val.1 j)) :
    dist (interpolate z s x) (interpolate z s y) ≤ 5*stepSize j := by
  have hh : dist (series z s x j) (series z s y j) ≤ stepSize j :=
    h _ _ hj s (mem_slots.mpr rfl) _ (snap_pool _ _ x) _ (snap_pool _ _ y) (snaps _ _ x y he)
  refine (dist_triangle4_right _ _ (series z s x j) (series z s y j)).trans ?_
  rw [dist_comm _ (series z s x j),dist_comm _ (series z s y j)]
  linarith only [hh,h.error s x hj,h.error s y hj]

theorem continuous_interpolate (z : Data K N) (s : Slot N) :
    Continuous (interpolate z s) := by
  by_cases hz : Stable z
  · obtain ⟨L,hL⟩ := hz
    change After z L at hL
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨j,hj,hq⟩ := ((eventually_ge_atTop L).and
      (step_limit.eventually_lt_const (show 0 < ε/5 by positivity))).exists
    exact ⟨_,step_pos (depth s.val.1 j),fun y hy =>
      (hL.modulus s y x (by omega) hy.le).trans_lt (by linarith only [hq])⟩
  · have he : interpolate z s = fun _ => 0 := by ext x <;> simp [interpolate,hz]
    rw [he]
    exact continuous_const

theorem bad_measurable (K N n j : ℕ) : MeasurableSet (badNet K N n j) := by
  apply MeasurableSet.biUnion (edges K N n j).countable_toSet
  intro u _
  have hm (i : Index K N) : Measurable (fun z : Data K N => z i) := measurable_pi_apply i
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
    ((hm (u.1,u.2.1)).dist (hm (u.1,u.2.2))))

theorem controlled_measurable (K N n j : ℕ) :
    MeasurableSet {z : Data K N | Controlled z n j} := by
  have he : {z : Data K N | Controlled z n j} = (badNet K N n j)ᶜ := by
    ext z
    constructor
    · intro hz h
      obtain ⟨⟨s,x,y⟩,hu,hd,hv⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨hs,hxy⟩ := mem_product.mp hu
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact (not_le_of_gt hv) (hz s hs x hx y hy hd)
    · exact control_of_not_bad
  rw [he]
  exact (bad_measurable K N n j).compl

theorem stable_measurable (K N : ℕ) : MeasurableSet {z : Data K N | Stable z} := by
  unfold Stable
  simp_rw [Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => controlled_measurable _ _ _ _

theorem measurable_interpolate (s : Slot N) (x : Domain K) :
    Measurable (fun z : Data K N => interpolate z s x) := by
  classical
  let f (j : ℕ) (z : Data K N) := if Stable z then series z s x j else 0
  have hm (j : ℕ) : Measurable (f j) :=
    Measurable.ite (stable_measurable K N) (measurable_pi_apply _) measurable_const
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ?_)
  intro z
  by_cases hz : Stable z
  · simpa only [f,ite_eq_left hz] using hz.tendsto s x
  · simp [f,interpolate,hz]

theorem jointly_measurable (s : Slot N) :
    Measurable (fun p : Domain K × Data K N => interpolate p.2 s p.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun x z => interpolate z s x)
    (fun z => continuous_interpolate z s) (measurable_interpolate s)

end Window

end PeresOne.Lattice
end
end PartContinuousWindows

section PartWindowVersion

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

theorem point_error (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) (s : Slot N) (x : Domain K) (j : ℕ) :
    (ν : Measure (Data K N)).real {z | stepSize j < dist (z (s,x)) (series z s x j)} ≤
      (48 * varianceCap b M) * stepSize j := by
  let q := depth s.val.1 j
  have he : dist x.val (snap q x).val ≤ 6 * stepSize q :=
    (snap_dist q x).trans (mul_le_mul_of_nonneg_right (by norm_num) (step_pos q).le)
  refine (local_power g h hl hj s x _ (mul_pos (by norm_num) (step_pos q)) he (step_pos j) 1).trans ?_
  unfold q
  rw [shrink,pow_one,Nat.factorial_one,Nat.cast_one]
  have hM := hl.1
  have hv : 0 ≤ varianceCap b M := by unfold varianceCap limitBound; positivity
  have hu := mul_le_mul_of_nonneg_left (step_anti (show j ≤ 3*s.val.1+2*j by omega)) hv
  unfold stepSize at *
  linarith only [hu]

theorem point_tendsto (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) (s : Slot N) (x : Domain K) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), Tendsto (series z s x) atTop (𝓝 (z (s,x))) := by
  let bad (j : ℕ) := {z : Data K N | stepSize j < dist (z (s,x)) (series z s x j)}
  let u := fun j => (48 * varianceCap b M) * stepSize j
  have hM := hl.1
  have hn : ∀ j, 0 ≤ u j := by intro j; unfold u stepSize varianceCap limitBound; positivity
  have hu : Summable u := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).mul_left _
  have hs : ∑' j, (ν : Measure (Data K N)) (bad j) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun j => ENNReal.ofReal (u j))
      (fun j => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn j)).mpr
        (point_error g h hl hj s x j))) ?_
    rw [←ENNReal.ofReal_tsum_of_nonneg hn hu]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem (s := bad) hs] with z hz
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hz.mono fun _ he => (dist_comm _ _).trans_le (le_of_not_gt he)) step_limit

theorem point_ae (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) (s : Slot N) (x : Domain K) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), interpolate z s x = z (s,x) := by
  filter_upwards [ae_stable g h hl hj,point_tendsto g h hl hj s x] with z hz he
  exact tendsto_nhds_unique (hz.tendsto s x) he

def version (z : Data K N) : Data K N := fun i => interpolate z i.1 i.2

theorem version_meas : Measurable (version (K := K) (N := N)) :=
  measurable_pi_iff.mpr fun i => measurable_interpolate i.1 i.2

theorem version_joint (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) :
    Joint b (profiles K h g.start) (ν.map version) := by
  intro T
  let e := fun i : T => i.val
  have he : ScaleProcess.eval e ∘ version =ᵐ[(ν : Measure (Data K N))] ScaleProcess.eval e := by
    have hu : ∀ᵐ z ∂(ν : Measure (Data K N)), ∀ i : T, version z (e i) = z (e i) :=
      ae_all_iff.mpr fun i => point_ae g h hl hj (e i).1 (e i).2
    filter_upwards [hu] with z hz
    exact Prod.ext (funext fun i => congrArg Prod.fst (hz i))
      (funext fun i => congrArg Prod.snd (hz i))
  have hm : (ν.map version).map (ScaleProcess.eval e) = ν.map (ScaleProcess.eval e) := by
    apply Subtype.ext
    change ((ν.map version).map (ScaleProcess.eval e) : Measure (Twin T)) =
      (ν.map (ScaleProcess.eval e) : Measure (Twin T))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (eval_meas e) version_meas]
    exact Measure.map_congr he
  rw [hm]
  exact hj T

theorem version_law (g : Geometry K b N a) (ha : 0 < a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) : ν.map version = ν :=
  (joint_exists h.positive ha (g.plan h).interior).unique (version_joint g h hl hj) hj

end Window

end PeresOne.Lattice
end
end PartWindowVersion
end ArchiveSpatialVersion

section ArchiveContinuousCone
section PartRealize

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

instance domain_compact (K : ℕ) : CompactSpace (Domain K) :=
  isCompact_iff_compactSpace.mp (Sine.solid_compact _)

abbrev Env (K N : ℕ) := Slot N → C(Domain K, ℝ × ℝ)

def build (z : Data K N) : Env K N := fun s => ⟨interpolate z s,continuous_interpolate z s⟩

theorem build_meas : Measurable (build (K := K) (N := N)) :=
  by
    apply Measurable.of_eval
    intro s
    apply ContinuousMap.measurable_iff_eval.mpr
    exact measurable_interpolate s

def readout (y : Env K N) : Data K N := fun i => y i.1 i.2

theorem readout_cont : Continuous (readout (K := K) (N := N)) :=
  continuous_pi fun i => (continuous_apply i.1).eval continuous_const

theorem readout_meas : Measurable (readout (K := K) (N := N)) :=
  Measurable.of_eval fun i => (ContinuousMap.measurable_eval i.2).comp (measurable_pi_apply i.1)

theorem readout_build (g : Geometry K b N a) (ha : 0 < a) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (profiles K h g.start) ν) : (ν.map build).map readout = ν := by
  apply Subtype.ext
  change ((ν.map build).map readout : Measure (Data K N)) = (ν : Measure (Data K N))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map readout_meas build_meas]
  exact congrArg Subtype.val (version_law g ha h hl hj)

def clamp (K : ℕ) (x : ℝ) := max (-(K:ℝ)) (min (K:ℝ) x)

theorem clamp_le (K : ℕ) (x : ℝ) : |clamp K x| ≤ (K:ℝ) :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by simp) (min_le_left _ _)⟩

theorem clamp_eq {x : ℝ} (h : |x| ≤ (K:ℝ)) : clamp K x = x := by
  rw [clamp,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

def clip (K : ℕ) (x : ℂ) : Domain K :=
  ⟨⟨clamp K x.re,clamp K x.im⟩,clamp_le _ _,clamp_le _ _⟩

theorem clip_eq (x : Domain K) : clip K x.val = x :=
  Subtype.ext (Complex.ext (clamp_eq x.property.1) (clamp_eq x.property.2))

theorem clip_cont (K : ℕ) : Continuous (clip K) := by
  apply Continuous.subtype_mk
  show Continuous (fun x : ℂ => Complex.equivRealProdCLM.symm (clamp K x.re,clamp K x.im))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.max (continuous_const.min Complex.continuous_re)).prodMk
      (continuous_const.max (continuous_const.min Complex.continuous_im)))

def field (y : Env K N) (n : ℕ) (t : ℤ) (x : ℂ) : ℝ × ℝ :=
  if h : N ≤ n ∧ t ∈ shifts n then y ⟨(n,t),h⟩ (clip K x) else 0

theorem field_eq (y : Env K N) (s : Slot N) (x : Domain K) :
    field y s.val.1 s.val.2 x.val = y s x := by
  simp only [field,dite_eq_left s.property,clip_eq]

theorem field_cont (n : ℕ) (t : ℤ) :
    Continuous (fun p : Env K N × ℂ => field p.1 n t p.2) := by
  unfold field
  by_cases h : N ≤ n ∧ t ∈ shifts n
  · simp only [dite_eq_left h]
    exact ((continuous_apply _).comp continuous_fst).eval ((clip_cont K).comp continuous_snd)
  · simp only [dite_eq_right h]
    exact continuous_const

end Window

end PeresOne.Lattice
end
end PartRealize

section PartSpatialCone

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

variable {D : Set (Set ℂ)} {d c c' : ℝ} {y : Env K N}

def Holds (D : Set (Set ℂ)) (d c : ℝ) (l : ℕ) (y : Env K N) :=
  ∃ A ∈ D, ∀ n ≥ l, ∀ t ∈ shifts n, ∀ x ∈ A,
    |(field y n t x).2| - c ≤ d * (field y n t x).1

theorem Holds.mono {l l' : ℕ} (h : Holds D d c l y) (hc : c ≤ c') (hl : l ≤ l') :
    Holds D d c' l' y := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨A,hA,fun n hn t ht x hx =>
    (sub_le_sub_left hc _).trans (h n (hl.trans hn) t ht x hx)⟩

theorem shift_error {w v : ℝ × ℝ} (hd : d = 1 ∨ d = -1)
    (hw : |w.2| - c ≤ d*w.1) (he : dist w v ≤ 2) :
    |v.2| - (c+4) ≤ d*v.1 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at he
  rw [sub_le_iff_le_add,abs_le] at hw ⊢
  rcases hd with rfl|rfl <;> constructor <;> linarith only [hw,he]

theorem of_cone (h : Kernel φ B) (hN : 0 < N)
    (hD : ∀ A ∈ D, A ⊆ Sine.solid (K:ℝ))
    (hd : d = 1 ∨ d = -1) (hz : Stable z)
    (hc : cone (profiles K h hN) (windowsAt K N) D d z) :
    ∃ (c : ℝ) (l : ℕ), 0 ≤ c ∧ N ≤ l ∧ Holds D d c l (build z) := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨c,l,hc,A,hA,hv⟩ := hc
  refine ⟨c+4,max N (max l k),by positivity,le_max_left _ _,A,hA,?_⟩
  intro n hn t ht x hx
  let s : Slot N := ⟨(n,t),by change N ≤ n; omega,ht⟩
  let u : Domain K := ⟨x,hD A hA hx⟩
  let i : Index K N := (s,snap (depth n 0) u)
  have hi : i ∈ windowsAt K N n := mem_product.mpr ⟨mem_slots.mpr rfl,snap_mem _ _⟩
  have hw := hv n (by omega) x hx i hi (watches_snap K h hN s u)
  have he := After.error hk s u (j := 0) (by change k ≤ n+0; omega)
  change |(field (build z) s.val.1 s.val.2 u.val).2| - (c+4) ≤
    d * (field (build z) s.val.1 s.val.2 u.val).1
  rw [field_eq]
  apply shift_error hd hw
  rw [stepSize,pow_zero,mul_one] at he
  exact he

def both (D : Set (Set ℂ)) (l : ℕ) : Set (Env K N) :=
  {y | Holds D 1 l l y ∧ Holds D (-1) l l y}

theorem both_mono (D : Set (Set ℂ)) : Monotone (both (K := K) (N := N) D) := by
  intro l m hl y hy
  exact ⟨hy.1.mono (Nat.cast_le.mpr hl) hl,hy.2.mono (Nat.cast_le.mpr hl) hl⟩

theorem both_ae {R p : ℝ} (g : Geometry K b N a) (h : Kernel φ B)
    (hl : Regular φ M) (hj : Joint b (profiles K h g.start) ν)
    (hc : CompactFamily D) (hD : ∀ A ∈ D, A ⊆ Sine.solid (K:ℝ))
    (he : Brownian.Evidence D a R p) (hb : 1+R ≤ (b:ℝ)) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), ∃ l ≥ N, build z ∈ both D l := by
  filter_upwards [ae_stable g h hl hj, cone_ae (g.plan h) hj hc he hb (Or.inl rfl),
    cone_ae (g.plan h) hj hc he hb (Or.inr rfl)] with z hz hp hm
  obtain ⟨c,l,_,hn,hx⟩ := of_cone h g.start hD (Or.inl rfl) hz hp
  obtain ⟨e,j,_,_,hy⟩ := of_cone h g.start hD (Or.inr rfl) hz hm
  obtain ⟨k,hk⟩ := exists_nat_gt (max c e)
  let r := max k (max l j)
  have hr : max c e ≤ (r:ℝ) := hk.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  exact ⟨r,by unfold r; omega,hx.mono ((le_max_left _ _).trans hr) (by unfold r; omega),
    hy.mono ((le_max_right _ _).trans hr) (by unfold r; omega)⟩

end Window

end PeresOne.Lattice
end
end PartSpatialCone

section PartClosedWindows

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

variable {D : Set (Set ℂ)} {d c c' : ℝ} {y : Env K N}

open TopologicalSpace

theorem closed_exists {X : Type*} [TopologicalSpace X] (hc : CompactFamily D)
    {S : Set (X × ℂ)} (hs : IsClosed S) :
    IsClosed {u | ∃ A ∈ D, ∀ x ∈ A, (u,x) ∈ S} := by
  let T := {E : Compacts ℂ | (E : Set ℂ) ∈ D}
  let : CompactSpace T := isCompact_iff_compactSpace.mp hc.2
  let f (p : X × T) := ({p.1} : Compacts X) ×ˢ p.2.val
  have hf : Continuous f := Compacts.continuous_prod.comp
    ((Compacts.continuous_singleton.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have he := isClosedMap_fst_of_compactSpace _
    ((Compacts.isClosed_subsets_of_isClosed hs).preimage hf)
  apply Eq.mp (congrArg IsClosed ?_) he
  ext u
  constructor
  · rintro ⟨⟨v,E⟩,hv,rfl⟩
    exact ⟨_,E.property,fun x hx =>
      hv (show (v,x) ∈ (f (v,E) : Set (X × ℂ)) from ⟨rfl,hx⟩)⟩
  · rintro ⟨A,hA,h⟩
    let E : T := ⟨⟨A,hc.1 A hA⟩,hA⟩
    refine ⟨(u,E),?_,rfl⟩
    change ({u} : Set X) ×ˢ A ⊆ S
    rintro ⟨v,x⟩ ⟨hv,hx⟩
    change v = u at hv
    subst v
    exact h x hx

theorem holds_closed (hc : CompactFamily D) (d c : ℝ) (l : ℕ) :
    IsClosed {y : Env K N | Holds D d c l y} := by
  let S : Set (Env K N × ℂ) := {p | ∀ n ≥ l, ∀ t ∈ shifts n,
    |(field p.1 n t p.2).2| - c ≤ d * (field p.1 n t p.2).1}
  have hs : IsClosed S := by
    unfold S
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_le
        ((field_cont n t).snd.abs.sub continuous_const)
        (continuous_const.mul (field_cont n t).fst)
  apply Eq.mp (congrArg IsClosed ?_) (closed_exists hc hs)
  ext z
  exact ⟨fun ⟨A,hA,h⟩ => ⟨A,hA,fun n hn t ht x hx => h x hx n hn t ht⟩,
    fun ⟨A,hA,h⟩ => ⟨A,hA,fun x hx n hn t ht => h n hn t ht x hx⟩⟩

theorem both_closed (hc : CompactFamily D) (l : ℕ) :
    IsClosed (both (K := K) (N := N) D l) :=
  (holds_closed hc 1 l l).inter (holds_closed hc (-1) l l)

def Certain (D : Set (Set ℂ)) (π : ProbabilityMeasure (Env K N)) :=
  ∀ᵐ y ∂(π : Measure (Env K N)), ∃ l, y ∈ both D l

theorem certain_build {R p : ℝ} (g : Geometry K b N a) (h : Kernel φ B)
    (hl : Regular φ M) (hj : Joint b (profiles K h g.start) ν)
    (hc : CompactFamily D) (hD : ∀ A ∈ D, A ⊆ Sine.solid (K:ℝ))
    (he : Brownian.Evidence D a R p) (hb : 1+R ≤ (b:ℝ)) :
    Certain D (ν.map build) := by
  unfold Certain
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff build_meas.aemeasurable ?_).mpr
  · exact (both_ae g h hl hj hc hD he hb).mono fun _ ⟨l,_,hl⟩ => ⟨l,hl⟩
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun l => (both_closed hc l).measurableSet

theorem Certain.limit {π : ProbabilityMeasure (Env K N)} (h : Certain D π)
    (hc : CompactFamily D) :
    Tendsto (fun l => (π : Measure (Env K N)).real (both D l)ᶜ) atTop (𝓝 0) := by
  let μ : Measure (Env K N) := π
  have hm : Antitone (fun l => (both (K := K) (N := N) D l)ᶜ) :=
    fun _ _ he => Set.compl_subset_compl.mpr (both_mono D he)
  have he : μ (⋂ l, (both D l)ᶜ) = 0 := by
    change (∀ᵐ y ∂μ, ∃ l, y ∈ both D l) at h
    rw [ae_iff] at h
    convert h using 2
    ext y
    simp
  have ht := tendsto_measure_iInter_atTop
    (μ := μ) (fun l => (both_closed hc l).measurableSet.compl.nullMeasurableSet)
    hm ⟨0,measure_ne_top μ _⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

theorem Certain.choose {π : ProbabilityMeasure (Env K N)} (h : Certain D π)
    (hc : CompactFamily D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l ≥ N, (π : Measure (Env K N)).real (both D l)ᶜ < δ :=
  ((eventually_ge_atTop N).and ((h.limit hc).eventually_lt_const hδ)).exists

end Window

end PeresOne.Lattice
end
end PartClosedWindows
end ArchiveContinuousCone

section ArchiveOneWay
section PartContinuousLaw

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

variable {D : Set (Set ℂ)} {d c c' : ℝ} {y : Env K N}

variable {π : ProbabilityMeasure (Env K N)} {R p : ℝ}

theorem snap_limit (m : ℕ) (x : Domain K) :
    Tendsto (fun j => snap (depth m j) x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_const_nhds (x := (2:ℝ))).mul step_limit
  rw [mul_zero] at ht
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro j
  rw [dist_comm]
  exact (snap_dist (depth m j) x).trans
    (mul_le_mul_of_nonneg_left (step_anti (by unfold depth; omega)) (by norm_num))

theorem build_readout (y : Env K N) (hs : Stable (readout y)) : build (readout y) = y := by
  funext s
  apply ContinuousMap.ext
  intro x
  exact tendsto_nhds_unique (hs.tendsto s x)
    (((y s).continuous.tendsto x).comp (snap_limit s.val.1 x))

def Law (b : ℕ) (h : Kernel φ B) (hN : 0 < N) (π : ProbabilityMeasure (Env K N)) :=
  Joint b (profiles K h hN) (π.map readout)

theorem Law.build_eq (g : Geometry K b N a) (h : Kernel φ B)
    (hl : Regular φ M) (hj : Law b h g.start π) :
    (π.map readout).map build = π := by
  have ht := ae_stable g h hl hj
  rw [ProbabilityMeasure.toMeasure_map] at ht
  have hs : build ∘ readout =ᵐ[(π : Measure (Env K N))] id :=
    (ae_of_ae_map readout_meas.aemeasurable ht).mono fun u hu => build_readout u hu
  apply Subtype.ext
  change ((π.map readout).map build : Measure (Env K N)) = (π : Measure (Env K N))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map build_meas readout_meas,Measure.map_congr hs,Measure.map_id]

theorem law_exists (g : Geometry K b N a) (ha : 0 < a) (h : Kernel φ B)
    (hl : Regular φ M) :
    ∃! π : ProbabilityMeasure (Env K N), Law b h g.start π := by
  obtain ⟨ν,hj,hu⟩ := joint_exists h.positive ha (g.plan h).interior
  refine ⟨ν.map build,?_,?_⟩
  · change Joint b (profiles K h g.start) ((ν.map build).map readout)
    rw [readout_build g ha h hl hj]
    exact hj
  · intro π hπ
    exact (hπ.build_eq g h hl).symm.trans (congrArg (fun u => u.map build) (hu _ hπ))

theorem Law.certain (g : Geometry K b N a) (h : Kernel φ B)
    (hl : Regular φ M) (hj : Law b h g.start π)
    (hc : CompactFamily D) (hD : ∀ A ∈ D, A ⊆ Sine.solid (K:ℝ))
    (he : Brownian.Evidence D a R p) (hb : 1+R ≤ (b:ℝ)) :
    Certain D π := by
  have ht := certain_build g h hl hj hc hD he hb
  rwa [hj.build_eq g h hl] at ht

end Window

end PeresOne.Lattice
end
end PartContinuousLaw

section PartFromEvent

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

open ScaleProcess
variable {K N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {ν : ProbabilityMeasure (Data K N)}
    {z : Data K N} {n L j : ℕ}

variable {D : Set (Set ℂ)} {d c c' : ℝ} {y : Env K N}

variable {π : ProbabilityMeasure (Env K N)} {R p : ℝ}

open ProbabilityTheory

theorem ball_solid {r : ℝ} (hr : r ≤ (K:ℝ)) :
    Metric.closedBall (0:ℂ) r ⊆ Sine.solid (K:ℝ) := by
  intro x hx
  have hn := (Metric.mem_closedBall.mp hx).trans hr
  rw [dist_zero_right] at hn
  exact ⟨(Complex.abs_re_le_norm _).trans hn,(Complex.abs_im_le_norm _).trans hn⟩

def Conclusion (D : Set (Set ℂ)) (K b N : ℕ) (hN : 0 < N) (h : Kernel φ B) :=
  ∃! π : ProbabilityMeasure (Env K N), Law b h hN π ∧ Certain D π ∧
    ∀ δ : ℝ, 0 < δ → ∃ l ≥ N, (π : Measure (Env K N)).real (both D l)ᶜ < δ

theorem from_evidence (g : Geometry K b N a) (h : Kernel φ B) (hl : Regular φ M)
    (hc : CompactFamily D) (hD : ∀ A ∈ D, A ⊆ Sine.solid (K:ℝ))
    (he : Brownian.Evidence D a R p) (hb : 1+R ≤ (b:ℝ)) :
    Conclusion D K b N g.start h := by
  obtain ⟨π,hπ,hu⟩ := law_exists g he.1 h hl
  have ht := Law.certain g h hl hπ hc hD he hb
  exact ⟨π,⟨hπ,ht,fun _ hδ => ht.choose hc hδ⟩,fun _ h' => hu _ h'.1⟩

theorem pattern {P : Measure Brownian.Path} [IsProbabilityMeasure P]
    (hP : IsBrownianReal Brownian.evaluate P)
    (hc : CompactFamily D) (hD : ∀ A ∈ D, A ⊆ Sine.solid (K:ℝ)) (ha : 0 < a)
    (hd : ∀ A ∈ D, ∃ x ∈ A, ∃ y ∈ A, 2*a ≤ dist x y)
    (hp : p < (Brownian.two P).real (Brownian.hitEvent 1 D)) (hp0 : 0 < p)
    (hb : 1 + 4/Real.sqrt p ≤ (b:ℝ)) (g : Geometry K b N a)
    (h : Kernel φ B) (hl : Regular φ M) :
    Conclusion D K b N g.start h :=
  from_evidence g h hl hc hD (Brownian.evidence_of_cover hP hc.1 ha hd hp hp0) hb

theorem size_choice (K : ℕ) (ha : 0 < a) (R : ℝ) :
    ∃ (N b₀ : ℕ), 0 < N ∧ ∀ b ≥ b₀, 1+R ≤ (b:ℝ) ∧ Geometry K b N a := by
  obtain ⟨N,hN,hs⟩ := onset ha
  obtain ⟨b₀,hb⟩ := exists_nat_gt (max (1+R) (2*(K:ℝ)+a/3))
  refine ⟨N,b₀,hN,fun b hb' => ?_⟩
  have hu := max_le_iff.mp (hb.le.trans (Nat.cast_le.mpr hb'))
  exact ⟨hu.1,hN,hu.2,hs⟩

theorem arbitrary_square (hc : CompactFamily D) (hD : ∀ A ∈ D, A ⊆ Sine.solid (K:ℝ))
    (he : Brownian.Evidence D a R p) :
    ∃ (N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
      Conclusion D K b N hN rho_kernel := by
  obtain ⟨N,b₀,hN,hb⟩ := size_choice K he.1 R
  obtain ⟨M,hM⟩ := rho_regular
  exact ⟨N,b₀,hN,fun b h => from_evidence (hb b h).2 rho_kernel hM hc hD he (hb b h).1⟩

theorem event {P : Measure Brownian.Path} [IsProbabilityMeasure P]
    (hP : IsBrownianReal Brownian.evaluate P) (hp : 0 < Brownian.two P Brownian.event) :
    ∃ (m N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
      Conclusion (Brownian.large m) (m+1) b N hN rho_kernel := by
  obtain ⟨m,a,R,p,he⟩ := Brownian.evidence_of_event hP hp
  refine ⟨m,arbitrary_square (compact_large m) (fun A hA => ?_) he⟩
  exact hA.1.trans (ball_solid (by simp))

end Window

end PeresOne.Lattice
end
end PartFromEvent
end ArchiveOneWay
