import Conjectures.Cuts.Refute79862646144ed6bb44188e94.FieldRoute
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.PatternWindows
import Mathlib.MeasureTheory.Measure.Portmanteau
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage04
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage03
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage05
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage06
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage08
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage10
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage11

section ArchiveDirectChecked
section PartBlocks

open Set Topology TopologicalSpace MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Peres.Direct
variable {X : Type*} {D : Pattern} {H G : Windows X} {L : ℝ} {N M : ℕ}

def region (H G : Windows X) (L : ℝ) (N M : ℕ) (x : X) : Set ℂ :=
  {z | ∀ n ≥ N, n ≤ M → ∀ t ∈ Residual.shifts n, |G x n t z| - L ≤ H x n t z}

def block (D : Pattern) (H G : Windows X) (L : ℝ) (N M : ℕ) : Set X :=
  {x | witnessed D (region H G L N M x)}

def Spatial (H : Windows X) := ∀ (x : X) (n : ℕ) (t : ℤ), Continuous (H x n t)

theorem region_anti (H G : Windows X) (L : ℝ) (N : ℕ) (x : X) :
    Antitone fun M => region H G L N M x := by
  intro i j hij z hz n hn hni t ht
  exact hz n hn (hni.trans hij) t ht

theorem block_anti (D : Pattern) (H G : Windows X) (L : ℝ) (N : ℕ) :
    Antitone (block D H G L N) := by
  intro i j hij x hx
  obtain ⟨C,hC,hs⟩ := hx
  exact ⟨C,hC,hs.trans (region_anti H G L N x hij)⟩

theorem region_closed (hH : Spatial H) (hG : Spatial G) (x : X) :
    IsClosed (region H G L N M x) := by
  unfold region
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le ((hG x n t).abs.sub continuous_const) (hH x n t)

theorem display_of_all_blocks (hD : IsCompactPattern D)
    (hH : Spatial H) (hG : Spatial G) {x : X}
    (hx : ∀ M, x ∈ block D H G L N M) : x ∈ display D H G L := by
  let A : Set (Compacts ℂ) := {K | (K : Set ℂ) ∈ D}
  let S : ℕ → Set (Compacts ℂ) :=
    fun M => A ∩ {K | (K : Set ℂ) ⊆ region H G L N M x}
  have ha : IsCompact A := hD.2
  have hs : ∀ M, IsClosed (S M) := fun M => ha.isClosed.inter
    (Compacts.isClosed_subsets_of_isClosed (region_closed hH hG x))
  have hm : ∀ M, S (M+1) ⊆ S M := by
    intro M K hk
    exact ⟨hk.1, hk.2.trans (region_anti H G L N x (Nat.le_succ M))⟩
  have hn : ∀ M, (S M).Nonempty := by
    intro M
    obtain ⟨C,hC,hsub⟩ := hx M
    exact ⟨⟨C,hD.1 C hC⟩,hC,hsub⟩
  obtain ⟨K,hK⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hm hn (ha.of_isClosed_subset (hs 0) inter_subset_left) hs
  have hh := mem_iInter.mp hK
  refine ⟨(K : Set ℂ), (hh 0).1, eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn' t ht z hz
  exact (hh n).2 hz n hn' le_rfl t ht

variable [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]

theorem failure_le (hD : IsCompactPattern D) (hH : Spatial H) (hG : Spatial G)
    {δ : ℝ} (hbound : ∀ M, π.real (block D H G L N M)ᶜ ≤ δ) :
    π.real (display D H G L)ᶜ ≤ δ := by
  let bad : ℕ → Set X := fun M => (block D H G L N M)ᶜ
  have hm : Monotone bad := fun _ _ h => compl_subset_compl.mpr (block_anti D H G L N h)
  have hi : (display D H G L)ᶜ ⊆ ⋃ M, bad M := by
    intro x hx
    by_contra hn
    apply hx
    apply display_of_all_blocks (N := N) hD hH hG
    intro M
    by_contra hh
    exact hn (mem_iUnion.mpr ⟨M,hh⟩)
  have ht : Tendsto (fun M => π.real (bad M)) atTop (𝓝 (π.real (⋃ M, bad M))) :=
    (ENNReal.tendsto_toReal (measure_ne_top π _)).comp (tendsto_measure_iUnion_atTop (μ := π) hm)
  exact (measureReal_mono hi).trans (le_of_tendsto ht (Eventually.of_forall hbound))

def BlockBound (π : Measure X) (D : Pattern) (H G : Windows X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧ ∃ N : ℕ,
    ∀ M, π.real (block D H G L N M)ᶜ ≤ ε

theorem BlockBound.frequent (hb : BlockBound π D H G)
    (hD : IsCompactPattern D) (hH : Spatial H) (hG : Spatial G) :
    FrequentPattern π D H G := by
  intro ε hε
  obtain ⟨L,hL,N,hh⟩ := hb (ε/2) (half_pos hε)
  exact ⟨L,hL,(failure_le hD hH hG hh).trans_lt (half_lt_self hε)⟩

omit [IsProbabilityMeasure π] in
theorem of_trials {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    {loss : ℕ → ℝ} (hl : Tendsto loss atTop (𝓝 0))
    (hc : ∀ k : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∃ N : ℕ,
      ∀ M, π.real (block D H G L N M)ᶜ ≤ (1-q)^k + loss k) :
    BlockBound π D H G := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq')
    (sub_lt_self 1 hq)).add hl
  rw [add_zero] at ht
  intro ε hε
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hε).exists
  obtain ⟨L,hL,N,hN⟩ := hc k
  exact ⟨L,hL,N,fun M => (hN M).trans hk.le⟩

omit [MeasurableSpace X] in
theorem Spatial.neg (h : Spatial H) : Spatial (-H) :=
  fun x n t => (h x n t).neg

end Peres.Direct
end
end PartBlocks

section PartDirect

open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Peres.Direct
open GridMark Frame.Grid

structure Regular (A : FieldModel) : Prop where
  h : Spatial A.H
  g : Spatial A.G
  u : Spatial A.U
  v : Spatial A.V
  meas : ∀ L, MeasurableSet (both localBand A.U A.V L)

structure Five (A : FieldModel) : Prop where
  main : BlockBound A.π central A.H A.G
  inner : BlockBound A.π innerBand (-A.H) A.G
  outer : BlockBound A.π outerBand (-A.H) A.G
  plus : BlockBound A.μ localBand A.U A.V
  minus : BlockBound A.μ localBand (-A.U) A.V

variable {A : FieldModel} (B : Five A) (C : Regular A)

include B C in
theorem localized :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ N : Limit A.π A.H A.G L,
      0 < (N.law : Measure (Raw A.E)) GridMark.interior := by
  apply GridMark.localize A.π A.H A.G A.observableH A.observableG
  exact large_scale_localization (B.main.frequent isCompactPattern_central C.h C.g) (B.inner.frequent isCompactPattern_innerBand C.h.neg C.g)
    (B.outer.frequent isCompactPattern_outerBand C.h.neg C.g) A.shifts
    (A.regularH.mono fun _ h => Macroscopic.mesh_of_gradient h)
    (A.regularG.mono fun _ h => Macroscopic.mesh_of_gradient h)

include B C in
theorem frames {L : ℝ} (hL : 0 ≤ L) (N : Limit A.π A.H A.G L)
    (F : Extension N) : Nonempty (LocalFrames A.circles.fields F.sample ℂ) := by
  have hm : ∀ l, MeasurableSet (both localBand A.U A.V l) :=
    C.meas
  obtain ⟨l, hn⟩ := A.localFields.net hm (B.plus.frequent isCompactPattern_localBand C.u C.v) (B.minus.frequent isCompactPattern_localBand C.u.neg C.v)
  let b := 25 * |A.localFields.C| + 1
  have hb : 0 < b := by unfold b; positivity
  have hC : 25 * A.localFields.C ≤ b ^ 2 := by
    unfold b
    nlinarith [le_abs_self A.localFields.C, abs_nonneg A.localFields.C]
  exact local_frames N F A.circles A.observableH A.observableG A.diffuse hL
    l.property hb hC hn (A.localFields.control hm A.regularH A.regularG l b)

include B C in
theorem obstruction (R : A.ResolutionInput) : False := by
  obtain ⟨L,hL,N,hpos⟩ := localized B C
  obtain ⟨F,hF⟩ := R L hL N
  obtain ⟨W⟩ := frames B C hL N F
  exact hpos.ne' (null_of_extensions N F A.circles.fields W hF)

def Transfer (A : FieldModel) : Prop :=
  ∀ (P : Measure PathR), BrownianLaw P → ∀ d : LongCrossingData, d.Valid →
    0 < crossingProbability P d → Five A

theorem zero_of_blocks (A : FieldModel) (C : Regular A)
    (T : Transfer A) (R : A.ResolutionInput) : ZeroProbability := by
  intro P hp
  apply (zero_iff_long hp).mpr
  intro d hd h
  exact obstruction (T P hp d hd h) C R

theorem refute_of_blocks (A : FieldModel) (C : Regular A)
    (T : Transfer A) (R : A.ResolutionInput) : ¬ Peres.Problem :=
  target_false_iff_zero.mpr (zero_of_blocks A C T R)

end Peres.Direct
end
end PartDirect

section PartMesh

noncomputable section
open Set Topology MeasureTheory Filter
open scoped ENNReal
namespace Peres.Direct

variable {Y : Type*} [TopologicalSpace Y] {D : Pattern} {U V : Windows Y}
  {N M : ℕ} {L : ℝ}

theorem block_closed (hD : IsCompactPattern D)
    (hU : ∀ n t, Continuous (fun p : Y × ℂ => U p.1 n t p.2))
    (hV : ∀ n t, Continuous (fun p : Y × ℂ => V p.1 n t p.2)) :
    IsClosed (block D U V L N M) := by
  apply hD.isClosed_witnessed (S := region U V L N M)
  change IsClosed {p : Y × ℂ | ∀ n ≥ N, n ≤ M → ∀ t ∈ Residual.shifts n,
    |V p.1 n t p.2| - L ≤ U p.1 n t p.2}
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le ((hV n t).abs.sub continuous_const) (hU n t)

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]

theorem mesh_limit (hD : IsCompactPattern D)
    (hU : ∀ n t, Continuous (fun p : Y × ℂ => U p.1 n t p.2))
    (hV : ∀ n t, Continuous (fun p : Y × ℂ => V p.1 n t p.2))
    {μ : ProbabilityMeasure Y} {μs : ℕ → ProbabilityMeasure Y}
    (hmesh : Tendsto μs atTop (𝓝 μ)) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : ∃ᶠ i in atTop, (μs i : Measure Y).real (block D U V L N M)ᶜ ≤ δ) :
    (μ : Measure Y).real (block D U V L N M)ᶜ ≤ δ := by
  have ho : IsOpen (block D U V L N M)ᶜ :=
    (block_closed hD hU hV).isOpen_compl
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmesh ho
  refine ENNReal.toReal_le_of_le_ofReal hd (h.trans ?_)
  refine Filter.liminf_le_of_frequently_le ?_
  exact hb.mono fun i hi => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mpr hi

theorem blocks_of_mesh (hD : IsCompactPattern D)
    (hU : ∀ n t, Continuous (fun p : Y × ℂ => U p.1 n t p.2))
    (hV : ∀ n t, Continuous (fun p : Y × ℂ => V p.1 n t p.2))
    (μ : ProbabilityMeasure Y)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧ ∃ N : ℕ, ∀ M : ℕ,
      ∃ μs : ℕ → ProbabilityMeasure Y, Tendsto μs atTop (𝓝 μ) ∧
        ∃ᶠ i in atTop, (μs i : Measure Y).real (block D U V L N M)ᶜ ≤ ε) :
    BlockBound (μ : Measure Y) D U V := by
  intro ε hε
  obtain ⟨l,hl,n,hn⟩ := hb ε hε
  refine ⟨l,hl,n,?_⟩
  intro m
  obtain ⟨μs,hms,hb'⟩ := hn m
  exact mesh_limit hD hU hV hms hε.le hb'

end Peres.Direct
end
end PartMesh
end ArchiveDirectChecked

section ArchiveSource
section PartLiftPattern

noncomputable section
open Set Metric MeasureTheory
namespace Peres.Direct
variable {d : LongCrossingData}

theorem connected_of_image {A : Set ℂ} {f : ℂ → ℂ} (hk : IsCompact A)
    (hf : Continuous f) (hi : InjOn f A) (hc : IsConnected (f '' A)) : IsConnected A := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hk
  let g : A → ℂ := f ∘ Subtype.val
  have he : Topology.IsClosedEmbedding g :=
    (hf.comp continuous_subtype_val).isClosedEmbedding
      (fun z w h => Subtype.ext (hi z.property w.property h))
  have hr : range g = f '' A := by rw [show g = f ∘ Subtype.val from rfl,range_comp,Subtype.range_val]
  have : ConnectedSpace (range g) := isConnected_iff_connectedSpace.mp (hr.symm ▸ hc)
  let e := he.isEmbedding.toHomeomorph
  have hh := isConnected_range (continuous_subtype_val.comp e.symm.continuous)
  rw [range_comp,e.symm.surjective.range_eq,image_univ,Subtype.range_val] at hh
  exact hh

def preimagePattern (d : LongCrossingData) : Set (Set ℂ) :=
  {A | A ⊆ d.inner ∧ IsCompact A ∧ IsConnected A ∧
    d.map '' A ⊆ d.rect.region ∧
    (d.map '' A ∩ d.rect.level d.rect.a).Nonempty ∧
    (d.map '' A ∩ d.rect.level d.rect.b).Nonempty}

theorem pullback_crossing (hd : d.Valid) {S T : Set ℂ} (ho : d.Occurs S T) :
    ∃ A ∈ preimagePattern d, A ⊆ S ∩ T := by
  obtain ⟨hs,ht,C,hC,hk,hc,hreg,hl,hr⟩ := ho
  let A := d.inner ∩ d.map ⁻¹' C
  have hin : A ⊆ d.inner := inter_subset_left
  have him : d.map '' A = C := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (hC hz).1
    exact ⟨x,⟨hs hx,hz⟩,rfl⟩
  have hA : IsCompact A :=
    (isCompact_closedBall (0:ℂ) (d.radius : ℝ)).inter_right
      (hk.isClosed.preimage d.continuous_map)
  have hcon := connected_of_image hA d.continuous_map
    (hd.injOn.mono (hin.trans d.inner_subset_disk)) (him.symm ▸ hc)
  refine ⟨A,⟨hin,hA,hcon,?_,?_,?_⟩,?_⟩
  · rwa [him]
  · rwa [him]
  · rwa [him]
  intro x hx
  obtain ⟨⟨y,hy,he⟩,⟨z,hz,he'⟩⟩ := hC hx.2
  have hxd := d.inner_subset_disk (hin hx)
  have hyx : y = x := hd.injOn (d.inner_subset_disk (hs hy)) hxd he
  have hzx : z = x := hd.injOn (d.inner_subset_disk (ht hz)) hxd he'
  exact ⟨hyx ▸ hy,hzx ▸ hz⟩

theorem projection_dist (b : Bool) (x y : ℂ) :
    projection b y - projection b x ≤ dist x y := by
  rw [dist_comm,Complex.dist_eq]
  cases b
  · simpa [projection] using (le_abs_self _).trans (Complex.abs_re_le_norm (y-x))
  · simpa [projection] using (le_abs_self _).trans (Complex.abs_im_le_norm (y-x))

theorem pattern_diameter (hd : d.Valid) :
    ∃ a : ℝ, 0 < a ∧ ∀ A ∈ preimagePattern d,
      ∃ x ∈ A, ∃ y ∈ A, 2*a ≤ dist x y := by
  obtain ⟨l,u,hl,hlu,hu⟩ := hd.dist_bounds
  have hu0 := hl.trans_le hlu
  have hw : 0 < (d.rect.b:ℝ) - (d.rect.a:ℝ) := sub_pos.mpr (by exact_mod_cast d.rect.hab)
  refine ⟨((d.rect.b:ℝ) - (d.rect.a:ℝ))/u/2,by positivity,?_⟩
  rintro A ⟨hi,_,_,_,⟨_,⟨x,hx,rfl⟩,hlx⟩,⟨_,⟨y,hy,rfl⟩,hry⟩⟩
  refine ⟨x,hx,y,hy,?_⟩
  have h := (projection_dist d.rect.vertical (d.map x) (d.map y)).trans
    (hu x (d.inner_subset_disk (hi hx)) y (d.inner_subset_disk (hi hy))).2
  change projection _ _ = _ at hlx hry
  rw [hry,hlx] at h
  linarith only [(div_le_iff₀ hu0).mpr h]

end Peres.Direct
end
end PartLiftPattern

section PartCrossOrigin

noncomputable section
open MeasureTheory PeresOne Filter Topology
namespace Peres.Direct
variable {P : Measure PathR} {d : LongCrossingData}

theorem source_event : event = Brownian.event := rfl
theorem source_law : pairLaw P = Brownian.two P := rfl

theorem long_subset (hd : d.Valid) :
    longEvent d ⊆ Brownian.hitEvent 1 (preimagePattern d) := by
  rw [Brownian.hitEvent_eq]
  intro z hz
  exact pullback_crossing hd (S := trace z.1) (T := trace z.2) hz

theorem seed_of_positive (hP : BrownianLaw P) (hp : 0 < pairLaw P event) :
    ∃ (m : ℕ) (a R p : ℝ), Brownian.Evidence (Brownian.large m) a R p := by
  have := hP.1
  exact Brownian.evidence_of_event (P := P) hP.2 hp

theorem seed_of_crossing (hP : BrownianLaw P) (hd : d.Valid) (h : 0 < crossingProbability P d) :
    ∃ a R : ℝ, Brownian.Evidence (preimagePattern d) a R (crossingProbability P d / 2) := by
  have := hP.1
  have : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hP
  obtain ⟨a,ha,hdiam⟩ := pattern_diameter hd
  have he : crossingProbability P d ≤
      (Brownian.two P).real (Brownian.hitEvent 1 (preimagePattern d)) :=
    measureReal_mono (μ := pairLaw P) (long_subset hd)
  exact ⟨a,_,Brownian.evidence_of_cover (P := P) hP.2 (fun _ hC => hC.2.1) ha hdiam
    ((half_lt_self h).trans_le he) (half_pos h)⟩

theorem crossing_seed_explicit (hP : BrownianLaw P) (hd : d.Valid)
    (h : 0 < crossingProbability P d) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ (J : Type) [Fintype J] (Ms : ℕ → Network.Model J ℂ)
        (Ls : ∀ i, (Ms i).GridTrial) (r : ℝ), 0 < r → r ≤ a/2 →
        Filter.Tendsto (fun i => (Ls i).h) Filter.atTop (nhds 0) →
        (∀ i, ((Ls i).plan 1).Square 0 1) →
        (∀ᶠ i in Filter.atTop, Nonempty ((Ls i).Inside R r a)) →
        ∀ᶠ i in Filter.atTop, crossingProbability P d / 16 ≤
          (Ms i).onePair (preimagePattern d) := by
  obtain ⟨a,R,ha,hR,_,_,hs⟩ := seed_of_crossing hP hd h
  refine ⟨a,R,ha,hR,?_⟩
  intro J _ Ms Ls r hr hra hh hU hi
  rw [show crossingProbability P d / 16 = crossingProbability P d / 2 / 8 by ring]
  exact hs J Ms Ls r hr hra hh hU hi

end Peres.Direct
end
end PartCrossOrigin
end ArchiveSource

section ArchiveBridge
section PartInterpolate

noncomputable section
open MeasureTheory Filter Topology PeresOne.Network
namespace Peres.Direct
variable {E Z J : Type*} [MeasurableSpace E] [MeasurableSpace Z] [Fintype J]
    (π : Measure E) [IsProbabilityMeasure π] (ν : ProbabilityMeasure Z)
    (D : Pattern) (H G : Peres.Windows E)

def augment : ProbabilityMeasure (E × Z) :=
  ⟨π.prod (ν : Measure Z), inferInstance⟩

theorem augment_fst (A : Set E) :
    (augment π ν : Measure (E × Z)).real (Prod.fst ⁻¹' A) = π.real A := by
  rw [←Set.prod_univ]
  change (π.prod (ν : Measure Z)).real _ = _
  rw [measureReal_prod_prod,probReal_univ,mul_one]

def Interpolates (q : J → ℂ → Prop) (Zs : E × Z → Twin J)
    (bad : Set (E × Z)) (a : ℝ) (N M : ℕ) : Prop :=
  ∀ C ∈ D, ∀ x ∈ C, ∀ n ≥ N, n ≤ M → ∀ t ∈ Residual.shifts n,
    ∃ j, q j x ∧ ∀ z ∉ bad,
      Real.sqrt 2 * (Zs z).1 j ≤ H z.1 n t x + G z.1 n t x + a ∧
      Real.sqrt 2 * (Zs z).2 j ≤ H z.1 n t x - G z.1 n t x + a

variable {π ν D H G} {q : J → ℂ → Prop} {Zs : E × Z → Twin J}
    {bad : Set (E × Z)} {N M : ℕ} {a L : ℝ}

omit [MeasurableSpace E] [MeasurableSpace Z] [Fintype J] in
theorem Interpolates.subset (hi : Interpolates D H G q Zs bad a N M) :
    Prod.fst ⁻¹' (block D H G (Real.sqrt 2 * L + a) N M)ᶜ ⊆
      (Zs ⁻¹' (MeshEvent D q L)ᶜ) ∪ bad := by
  intro z hz
  by_cases hb : z ∈ bad
  · exact Or.inr hb
  left
  rintro ⟨C,hC,he⟩
  apply hz
  refine ⟨C,hC,?_⟩
  intro x hx n hn hm t ht
  obtain ⟨j,hj,hv⟩ := hi C hC x hx n hn hm t ht
  obtain ⟨h₁,h₂⟩ := he x hx j hj
  obtain ⟨u,v⟩ := hv z hb
  have h1 := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg 2)
  have h2 := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg 2)
  apply sub_le_iff_le_add.mpr
  exact abs_le.mpr ⟨by linarith only [h1,u], by linarith only [h2,v]⟩

theorem Interpolates.transfer (hi : Interpolates D H G q Zs bad a N M)
    (hm : Measurable Zs) {δ r : ℝ}
    (hb : (augment π ν : Measure (E × Z)).real bad ≤ δ)
    (he : ((augment π ν).map Zs : Measure (Twin J)).real (MeshEvent D q L)ᶜ ≤ r) :
    π.real (block D H G (Real.sqrt 2 * L + a) N M)ᶜ ≤ r + δ := by
  rw [←augment_fst π ν]
  refine (measureReal_mono (hi.subset (L := L))).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ hb))
  rw [ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply hm (MeshEvent_closed D q L).measurableSet.compl] at he
  exact he

end Peres.Direct
end
end PartInterpolate

section PartEndGrid

noncomputable section
open MeasureTheory Filter Topology PeresOne.Network
namespace Peres.Direct

variable {E : Type} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π]
    (D : Pattern) (H G : Peres.Windows E)

structure BlockData (N M : ℕ) (B C U p a δ : ℝ) where
  Z : Type
  [measZ : MeasurableSpace Z]
  ν : ProbabilityMeasure Z
  J : Type
  [fj : Fintype J]
  q : J → ℂ → Prop
  z : E × Z → Twin J
  meas : Measurable z
  bad : Set (E × Z)
  small : (augment π ν : Measure (E × Z)).real bad ≤ δ
  interpolate : Interpolates D H G q z bad a N M
  A : J → J → ℝ
  gaussian : GaussianTwin ((augment π ν).map z) (twinQuad A)
  mesh : ℕ → Model J ℂ
  covariance : ∀ i j, Tendsto (fun n => (mesh n).matrix i j) atTop (𝓝 (A i j))
  setup : ∀ᶠ n in atTop, (mesh n).Setup q N B C U
  seed : ∃ᶠ n in atTop, p ≤ (mesh n).onePair D

def GridInput : Prop :=
  ∃ B C U p : ℝ, 0 ≤ C ∧ 0 ≤ U ∧ 0 < p ∧ Model.factor U p ≤ 1 ∧
  ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 ≤ a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ N,
    Nonempty (BlockData π D H G N M B C U p a δ)

variable {π D H G} {N M : ℕ} {B C U p a δ : ℝ}

instance BlockData.finiteRows (a₀ : BlockData π D H G N M B C U p a δ) : Fintype a₀.J := a₀.fj
instance BlockData.sampleSpace (a₀ : BlockData π D H G N M B C U p a δ) : MeasurableSpace a₀.Z := a₀.measZ

theorem BlockData.failure (F : BlockData π D H G N M B C U p a δ)
    (hC : 0 ≤ C) (hp : Model.factor U p ≤ 1) (k : ℕ) :
    π.real (block D H G (Real.sqrt 2 * Model.allowance B U k + a) N M)ᶜ ≤
      (1 - Model.factor U p)^k + 4*C*(1/2:ℝ)^N + δ :=
  F.interpolate.transfer F.meas F.small
    (Model.finite_block F.gaussian F.covariance hC hp F.setup F.seed k)

theorem GridInput.blocks (h : GridInput π D H G) : BlockBound π D H G := by
  obtain ⟨B,C,U,p,hC,hU,hp,hq,hb⟩ := h
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq)
    (sub_lt_self 1 (Model.factor_pos hp))
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hδ).exists
  obtain ⟨a,ha,N₀,hN⟩ := hb _ hδ
  obtain ⟨N,hN₀,_,hl⟩ := choose_onset C N₀ hδ
  let L := Real.sqrt 2 * Model.allowance B U k + a
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Model.allowance_nn hU k)) ha
  refine ⟨L,hL,N,?_⟩
  intro M
  obtain ⟨F⟩ := hN N hN₀ (max M N) (le_max_right _ _)
  have he := F.failure hC hq k
  have hs := Set.compl_subset_compl.mpr (block_anti D H G L N (le_max_left M N))
  exact (measureReal_mono hs).trans (he.trans (by linarith only [hk,hl]))

open GridMark Frame.Grid

structure MeshFive (A : FieldModel) : Prop where
  main : GridInput A.π central A.H A.G
  inner : GridInput A.π innerBand (-A.H) A.G
  outer : GridInput A.π outerBand (-A.H) A.G
  plus : GridInput A.μ localBand A.U A.V
  minus : GridInput A.μ localBand (-A.U) A.V

theorem MeshFive.blocks {A : FieldModel} (h : MeshFive A) : Five A :=
  ⟨h.main.blocks,h.inner.blocks,h.outer.blocks,h.plus.blocks,h.minus.blocks⟩

def FromCrossing (A : FieldModel) : Prop :=
  ∀ (P : Measure PathR), BrownianLaw P → ∀ d : LongCrossingData, d.Valid →
    0 < crossingProbability P d → MeshFive A

theorem refute_of_mesh (A : FieldModel) (C : Regular A)
    (T : FromCrossing A) (R : A.ResolutionInput) : ¬ Peres.Problem :=
  refute_of_blocks A C (fun P hp d hd he => (T P hp d hd he).blocks) R

end Peres.Direct
end
end PartEndGrid
end ArchiveBridge

section ArchiveGoldbachGrid
section PartGoldbachRows

noncomputable section
open MeasureTheory PeresOne PeresOne.Network PeresOne.Lattice Filter Topology
namespace Peres.Direct

variable {P : Measure PathR} {d : LongCrossingData}

theorem concrete_crossing (hP : BrownianLaw P) (hd : d.Valid)
    (h : 0 < crossingProbability P d) :
    ∃ (a : ℝ) (b₀ : ℕ), 0 < a ∧ ∀ b ≥ b₀,
      ∀ r : ℝ, 0 < r → r ≤ a/2 →
        ∀ᶠ n in atTop, crossingProbability P d / 16 ≤
          Lattice.mass (preimagePattern d) b n r a := by
  obtain ⟨a,R,hs⟩ := seed_of_crossing hP hd h
  obtain ⟨b₀,hb⟩ := exists_nat_gt (1+R)
  refine ⟨a,b₀,hs.1,?_⟩
  intro b hb' r hr hra
  rw [show crossingProbability P d / 16 = crossingProbability P d / 2 / 8 by ring]
  exact concrete_lower hs (hb.le.trans (Nat.cast_le.mpr hb')) hr hra

theorem crossing_field (hP : BrownianLaw P) (hd : d.Valid)
    (h : 0 < crossingProbability P d) :
    ∃ (a : ℝ) (b₀ : ℕ), 0 < a ∧ ∀ b ≥ b₀,
      ∀ (J : Type) [Fintype J] (B C r : ℝ) (N : ℕ) (F : J → Profile B),
        0 < r → r ≤ a/2 → Admissible F b N a r C →
          ∃! μ, FieldLaw b F μ ∧ ∀ k : ℕ,
            (μ : Measure (Twin J)).real
              (MeshEvent (preimagePattern d) (trigger F) (Model.allowance B (limitBound b) k))ᶜ ≤
            (1 - Model.factor (limitBound b) (crossingProbability P d / 16))^k +
              4*C*(1/2:ℝ)^N := by
  obtain ⟨a,R,hs⟩ := seed_of_crossing hP hd h
  obtain ⟨b₀,hb⟩ := exists_nat_gt (1+R)
  refine ⟨a,b₀,hs.1,?_⟩
  intro b hb' J _ B C r N F hr ha s
  rw [show crossingProbability P d / 16 = crossingProbability P d / 2 / 8 by ring]
  exact square_block hs (hb.le.trans (Nat.cast_le.mpr hb')) hr ha s

end Peres.Direct
end
end PartGoldbachRows

section PartFromWindows

noncomputable section
open MeasureTheory PeresOne PeresOne.Network PeresOne.Lattice Filter Topology
namespace Peres.Direct

variable {E : Type} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π]
    (D : Pattern) (H G : Peres.Windows E)

structure SampleData (b N M : ℕ) (B C a L δ : ℝ) where
  Z : Type
  [measZ : MeasurableSpace Z]
  ν : ProbabilityMeasure Z
  J : Type
  [fj : Fintype J]
  F : J → Profile B
  r : ℝ
  positive : 0 < r
  short : r ≤ a/2
  conditions : Admissible F b N a r C
  z : E × Z → Twin J
  meas : Measurable z
  law : FieldLaw b F ((augment π ν).map z)
  bad : Set (E × Z)
  small : (augment π ν : Measure (E × Z)).real bad ≤ δ
  interpolate : Interpolates D H G (trigger F) z bad L N M

def SampleInput (b : ℕ) (a : ℝ) : Prop :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 0 ≤ L ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ N, Nonempty (SampleData π D H G b N M B C a L δ)

variable {π D H G} {b N M : ℕ} {a B C R p L δ : ℝ}
instance SampleData.finiteRows (a₀ : SampleData π D H G b N M B C a L δ) : Fintype a₀.J := a₀.fj
instance SampleData.sampleSpace (a₀ : SampleData π D H G b N M B C a L δ) : MeasurableSpace a₀.Z := a₀.measZ

def SampleData.toBlock (A : SampleData π D H G b N M B C a L δ)
    (h : Brownian.Evidence D a R p) (hb : 1+R ≤ (b:ℝ)) :
    BlockData π D H G N M B C (limitBound b) (p/8) L δ where
  Z := A.Z
  ν := A.ν
  J := A.J
  q := trigger A.F
  z := A.z
  meas := A.meas
  bad := A.bad
  small := A.small
  interpolate := A.interpolate
  A := greenMatrix b A.F
  gaussian := A.law
  mesh := family b A.r a (tests A.F A.conditions.positive b)
  covariance := matrix_limit A.conditions.positive A.conditions.fits A.positive
  setup := A.conditions.setup A.positive h.1
  seed := (lower _ h A.positive A.short hb).frequently

theorem SampleInput.grid (s : SampleInput π D H G b a)
    (h : Brownian.Evidence D a R p) (hb : 1+R ≤ (b:ℝ)) :
    GridInput π D H G := by
  obtain ⟨B,C,hC,hS⟩ := s
  refine ⟨B,C,limitBound b,p/8,hC,by unfold limitBound; positivity,
    div_pos h.2.2.1 (by norm_num),factor_small h _,?_⟩
  intro δ hδ
  obtain ⟨L,hL,N₀,hN⟩ := hS δ hδ
  refine ⟨L,hL,N₀,?_⟩
  intro N hn M hm
  obtain ⟨A⟩ := hN N hn M hm
  exact ⟨A.toBlock h hb⟩

theorem SampleInput.blocks (s : SampleInput π D H G b a)
    {P : Measure PathR} (hP : BrownianLaw P) (hk : ∀ F ∈ D, IsCompact F)
    (ha : 0 < a) (hd : ∀ F ∈ D, ∃ x ∈ F, ∃ y ∈ F, 2*a ≤ dist x y)
    (hp : p < (pairLaw P).real (Brownian.hitEvent 1 D)) (hp0 : 0 < p)
    (hb : 1 + 4/Real.sqrt p ≤ (b:ℝ)) : BlockBound π D H G := by
  have := hP.1
  exact (s.grid (Brownian.evidence_of_cover (P := P) hP.2 hk ha hd hp hp0) hb).blocks

end Peres.Direct
end
end PartFromWindows
end ArchiveGoldbachGrid

section ArchiveApplyToOriginal
section PartCompactCrossing

noncomputable section
open MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
namespace Peres.Direct
variable {K b N : ℕ} {D : Pattern} {P : Measure PathR} {d : LongCrossingData}
    {π : ProbabilityMeasure (Env K N)}

open Set Metric

theorem image_hits {A V : Set ℂ} {f : ℂ → ℂ} :
    (A ∩ f ⁻¹' V).Nonempty ↔ (f '' A ∩ V).Nonempty := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨f x,⟨x,hx,rfl⟩,he⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,he⟩

theorem compact_crossing (d : LongCrossingData) :
    ScaleProcess.CompactFamily (preimagePattern d) := by
  have ha := Compacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0:ℂ) (d.radius:ℝ))
  have hr := Compacts.isClosed_subsets_of_isClosed
    (d.rect.isClosed_region.preimage d.continuous_map)
  have ht (r : ℚ) := Compacts.isClosed_inter_nonempty_of_isClosed
    ((d.rect.isClosed_level r).preimage d.continuous_map)
  refine ⟨fun _ h => h.2.1,?_⟩
  apply Eq.mp (congrArg IsCompact ?_)
    (ha.inter_right (ScaleProcess.connected_closed.inter
      (hr.inter ((ht d.rect.a).inter (ht d.rect.b)))))
  ext E
  constructor
  · rintro ⟨hs,hc,hr,hl,hr'⟩
    exact ⟨hs,E.isCompact,hc,image_subset_iff.mpr hr,image_hits.mp hl,image_hits.mp hr'⟩
  · rintro ⟨hs,_,hc,hr,hl,hr'⟩
    exact ⟨hs,hc,image_subset_iff.mp hr,image_hits.mpr hl,image_hits.mpr hr'⟩

theorem crossing_windows (hP : BrownianLaw P) (hd : d.Valid)
    (hp : 0 < crossingProbability P d) :
    ∃ (N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
      Conclusion (preimagePattern d) d.radius b N hN rho_kernel := by
  obtain ⟨a,R,he⟩ := seed_of_crossing hP hd hp
  exact arbitrary_square (compact_crossing d) (fun _ hA => hA.1.trans
    (ball_solid le_rfl)) he

theorem positive_windows (hP : BrownianLaw P) (hp : 0 < pairLaw P Peres.event) :
    ∃ (m N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
      Conclusion (Brownian.large m) (m+1) b N hN rho_kernel := by
  have := hP.1
  exact Window.event (P := P) hP.2 hp

end Peres.Direct
end
end PartCompactCrossing

section PartOriginalWindows

noncomputable section
open MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
namespace Peres.Direct
variable {K b N : ℕ} {D : Pattern} {P : Measure PathR} {d : LongCrossingData}
    {π : ProbabilityMeasure (Env K N)}

theorem kernel_old {φ : ℂ → ℝ} {B : ℝ} (h : Kernel φ B) : Residual.Mollifier φ B :=
  ⟨h.nn,h.height,h.mass,h.support⟩

theorem profile_old {φ : ℂ → ℝ} {B : ℝ} (h : Kernel φ B) {n : ℕ} (hn : 0 < n)
    (t : ℤ) (x : ℂ) : (profile h hn t x).mean = Residual.windowKernel φ n t x := by
  funext z
  simp only [Profile.mean,profile,Residual.windowKernel,Residual.average,rad,pow_add,
    Residual.firstRadius,div_eq_inv_mul]
  rfl

theorem slot_old {φ : ℂ → ℝ} {B : ℝ} (h : Kernel φ B) (hN : 0 < N)
    (s : Slot N) (x : Domain K) :
    (profiles K h hN (s,x)).mean = Residual.windowKernel φ s.val.1 s.val.2 x.val :=
  profile_old h (hN.trans_le s.property.1) _ _

def mainView : Windows (Env K N) := fun y n t x => (field y n t x).1
def sideView : Windows (Env K N) := fun y n t x => (field y n t x).2

theorem spatial_main : Spatial (mainView (K := K) (N := N)) :=
  fun _ n t => (field_cont n t).fst.comp (continuous_const.prodMk continuous_id)

theorem spatial_side : Spatial (sideView (K := K) (N := N)) :=
  fun _ n t => (field_cont n t).snd.comp (continuous_const.prodMk continuous_id)

theorem view_main (n : ℕ) (t : ℤ) :
    Continuous (fun p : Env K N × ℂ => mainView p.1 n t p.2) :=
  (field_cont n t).fst

theorem view_side (n : ℕ) (t : ℤ) :
    Continuous (fun p : Env K N × ℂ => sideView p.1 n t p.2) :=
  (field_cont n t).snd

theorem observe_main : GridMark.Observable (mainView (K := K) (N := N)) := by
  intro n
  apply Measurable.of_eval
  intro i
  exact ((view_main (K := K) (N := N) n 0).comp
    (continuous_id.prodMk continuous_const)).measurable

theorem observe_side : GridMark.Observable (sideView (K := K) (N := N)) := by
  intro n
  apply Measurable.of_eval
  intro i
  exact ((view_side (K := K) (N := N) n 0).comp
    (continuous_id.prodMk continuous_const)).measurable

end Peres.Direct
end
end PartOriginalWindows

section PartBothBlocks

noncomputable section
open MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
namespace Peres.Direct
variable {K b N : ℕ} {D : Pattern} {P : Measure PathR} {d : LongCrossingData}
    {π : ProbabilityMeasure (Env K N)}

def Bounds (D : Pattern) (π : ProbabilityMeasure (Env K N)) :=
  BlockBound (π : Measure (Env K N)) D mainView sideView ∧
  BlockBound (π : Measure (Env K N)) D (-mainView) sideView

theorem bounds_of_certain (hc : ScaleProcess.CompactFamily D) (h : Certain D π) : Bounds D π := by
  constructor
  · intro ε hε
    obtain ⟨l,_,hl⟩ := h.choose hc hε
    refine ⟨l,Nat.cast_nonneg _,l,fun m => ?_⟩
    refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hl.le
    intro y hy
    obtain ⟨A,hA,hv⟩ := hy.1
    refine ⟨A,hA,fun x hx n hn _ t ht => ?_⟩
    have he := hv n hn t ht x hx
    rw [one_mul] at he
    exact he
  · intro ε hε
    obtain ⟨l,_,hl⟩ := h.choose hc hε
    refine ⟨l,Nat.cast_nonneg _,l,fun m => ?_⟩
    refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hl.le
    intro y hy
    obtain ⟨A,hA,hv⟩ := hy.2
    refine ⟨A,hA,fun x hx n hn _ t ht => ?_⟩
    have he := hv n hn t ht x hx
    rw [neg_one_mul] at he
    exact he

def Success (D : Pattern) (K b N : ℕ) (hN : 0 < N) :=
  ∃! π : ProbabilityMeasure (Env K N), Law b rho_kernel hN π ∧
    Certain D π ∧ Bounds D π

theorem success_of_conclusion {hN : 0 < N} (hc : ScaleProcess.CompactFamily D)
    (h : Conclusion D K b N hN rho_kernel) : Success D K b N hN := by
  obtain ⟨π,⟨hj,ht,_⟩,hu⟩ := h
  exact ⟨π,⟨hj,ht,bounds_of_certain hc ht⟩,fun _ h' =>
    hu _ ⟨h'.1,h'.2.1,fun _ hδ => h'.2.1.choose hc hδ⟩⟩

theorem crossing_bounds (hP : BrownianLaw P) (hd : d.Valid)
    (hp : 0 < crossingProbability P d) :
    ∃ (N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
      Success (preimagePattern d) d.radius b N hN := by
  obtain ⟨N,b₀,hN,hb⟩ := crossing_windows hP hd hp
  exact ⟨N,b₀,hN,fun b hb' =>
    success_of_conclusion (compact_crossing d) (hb b hb')⟩

theorem positive_bounds (hP : BrownianLaw P) (hp : 0 < pairLaw P Peres.event) :
    ∃ (m N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
      Success (Brownian.large m) (m+1) b N hN := by
  obtain ⟨m,N,b₀,hN,hb⟩ := positive_windows hP hp
  exact ⟨m,N,b₀,hN,fun b hb' =>
    success_of_conclusion (ScaleProcess.compact_large m) (hb b hb')⟩

end Peres.Direct
end
end PartBothBlocks

section PartNecessary

noncomputable section
open MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
namespace Peres.Direct
variable {K b N : ℕ} {D : Pattern} {P : Measure PathR} {d : LongCrossingData}
    {π : ProbabilityMeasure (Env K N)}

theorem necessary (h : Peres.Problem) :
    ∃ d : LongCrossingData, d.Valid ∧
      ∃ (N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
        Success (preimagePattern d) d.radius b N hN := by
  obtain ⟨P,hP⟩ := exists_law
  obtain ⟨d,hd,hp⟩ := (positive_iff_longEvent P).mp (target_iff.mp h P hP)
  let _ : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hP
  exact ⟨d,hd,crossing_bounds hP hd (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))⟩

theorem necessary_large (h : Peres.Problem) :
    ∃ (m N b₀ : ℕ) (hN : 0 < N), ∀ b ≥ b₀,
      Success (Brownian.large m) (m+1) b N hN := by
  obtain ⟨P,hP⟩ := exists_law
  exact positive_bounds hP (target_iff.mp h P hP)

end Peres.Direct
end
end PartNecessary
end ArchiveApplyToOriginal

section ArchiveSquareTiling
section PartAffineChart

noncomputable section
open MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local Set Metric
namespace Peres.Direct
variable {b T : ℕ} {D : Pattern} {P : Measure PathR} {d : LongCrossingData}
    {π : ProbabilityMeasure (Env 4 T)} {a B M p R σ : ℝ}

theorem cube_analytic (d : LongCrossingData) : Differentiable ℂ d.map := by
  unfold LongCrossingData.map Cubic.transform Cubic.stretch Cubic.affine
  fun_prop

theorem affine_chart (hd : d.Valid) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ, Peres.Fits d.source (ball 0 4) ε φ →
      ∃ c : Chart d.radius, c.map = φ ∘ d.map ∧ c.hi ≤ 1/4 := by
  obtain ⟨l,u,hl,hu,he⟩ := hd.dist_bounds
  have hp := hl.trans_le hu
  refine ⟨(1/4)/u,by positivity,?_⟩
  rintro φ ⟨⟨α,β,hα,hs,hφ⟩,hf⟩
  let c : Chart d.radius := {
    map := φ ∘ d.map
    analytic := by
      have ha : Differentiable ℂ φ := by
        rw [show φ = fun z => α*z+β from funext hφ]
        fun_prop
      exact ha.comp (cube_analytic _)
    lo := ‖α‖ * l
    hi := ‖α‖ * u
    positive := mul_pos hα hl
    ordered := mul_le_mul_of_nonneg_left hu hα.le
    bound := by
      intro x hx y hy
      obtain ⟨h₁,h₂⟩ := he x hx y hy
      have ht : dist (φ (d.map x)) (φ (d.map y)) = ‖α‖ * dist (d.map x) (d.map y) := by
        rw [hφ,hφ,dist_add_right,dist_eq_norm,←mul_sub,norm_mul,dist_eq_norm]
      simp only [Function.comp_apply,ht]
      rw [mul_assoc,mul_comm l,mul_assoc,mul_comm u]
      exact ⟨mul_le_mul_of_nonneg_left h₁ hα.le,mul_le_mul_of_nonneg_left h₂ hα.le⟩
    range := by
      intro x hx
      have ht := mem_ball.mp (hf (mem_image_of_mem φ (mem_image_of_mem d.map hx)))
      rw [dist_zero_right] at ht
      exact ⟨(Complex.abs_re_le_norm _).trans ht.le,(Complex.abs_im_le_norm _).trans ht.le⟩ }
  exact ⟨c,rfl,((lt_div_iff₀ hp).mp hs).le⟩

theorem from_preimage {A : Set ℂ} (hA : A ∈ preimagePattern d) :
    HasCrossing d.rect (d.map '' A) := by
  obtain ⟨_,hk,hc,hr,hl,he⟩ := hA
  exact ⟨_,subset_rfl,hk.image d.continuous_map,hc.image d.map d.continuous_map.continuousOn,
    hr,hl,he⟩

end Peres.Direct
end
end PartAffineChart

section PartGlued

noncomputable section
open Filter MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local Set Metric
namespace Peres.Direct
variable {b T : ℕ} {D : Pattern} {P : Measure PathR} {d : LongCrossingData}
    {π : ProbabilityMeasure (Env 4 T)} {a B M p R σ : ℝ}

def zone (y : Env 4 T) (σ : ℝ) (l : ℕ) : Set ℂ :=
  {z | ∀ n ≥ l, ∀ t ∈ shifts n,
    |(field y n t z).2| - l ≤ σ * (field y n t z).1}

theorem provides_zone {c : Chart d.radius} {φ : ℂ → ℂ} (he : c.map = φ ∘ d.map)
    {y : Env 4 T} {L : ℝ} {j : ℕ}
    (hy : Holds (Set.image c.map '' preimagePattern d) σ L j y) :
    ∀ᶠ l in atTop, Provides d.rect (zone y σ l) φ := by
  obtain ⟨m,hm⟩ := exists_nat_gt L
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop m] with l hj hl
  obtain ⟨_,⟨A,hA,rfl⟩,hv⟩ := hy.mono (hm.le.trans (Nat.cast_le.mpr hl)) hj
  refine ⟨_,from_preimage hA,?_⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ n hn t ht
  exact hv n hn t ht _ ⟨x,hx,by rw [he]; rfl⟩

def Tileable (d : LongCrossingData) (D : Pattern) :=
  ∀ ε : ℝ, 0 < ε → CanTile d.rect d.source (ball 0 4) ε (witnessed D)

theorem tile_sign (hd : d.Valid) (hD : Tileable d D)
    (gt : Geometry 4 b T 1) (h : Kernel Radial.density B) (hl : Window.Regular Radial.density M)
    (ht : Law b h gt.start π) (he : Brownian.Evidence (preimagePattern d) a R p)
    (hs : σ = 1 ∨ σ = -1) :
    ∀ᵐ y ∂(π : Measure (Env 4 T)), ∀ᶠ l : ℕ in atTop, Holds D σ l l y := by
  obtain ⟨ε,hε,hc⟩ := affine_chart hd
  obtain ⟨S,hS,hf,hg⟩ := hD ε hε
  have hh : ∀ᵐ y ∂(π : Measure (Env 4 T)), ∀ φ ∈ S, ∀ᶠ l in atTop,
      Provides d.rect (zone y σ l) φ := by
    refine hS.eventually_all.mpr fun φ hφ => ?_
    obtain ⟨c,heq,hu⟩ := hc φ (hf φ hφ)
    have hx : ∀ A ∈ preimagePattern d, A ⊆ core d.radius := fun _ hA => hA.1
    filter_upwards [c.one_copy hu gt h hl ht (compact_crossing d) hx he hs] with y hy
    obtain ⟨L,j,_,hy⟩ := hy
    exact provides_zone heq hy
  filter_upwards [hh] with y hy
  filter_upwards [hS.eventually_all.mpr hy] with l h₁
  obtain ⟨A,hA,h₂⟩ := hg _ h₁
  exact ⟨A,hA,fun n hn t h₃ z hz => h₂ hz n hn t h₃⟩

theorem tile_both (hd : d.Valid) (hD : Tileable d D)
    (gt : Geometry 4 b T 1) (h : Kernel Radial.density B) (hl : Window.Regular Radial.density M)
    (ht : Law b h gt.start π) (he : Brownian.Evidence (preimagePattern d) a R p) :
    Certain D π := by
  filter_upwards [tile_sign hd hD gt h hl ht he (Or.inl rfl),
    tile_sign hd hD gt h hl ht he (Or.inr rfl)] with y h₁ h₂
  exact (h₁.and h₂).exists

theorem tile_local (hd : d.Valid) : Tileable d localBand := by
  intro ε hε
  obtain ⟨S,hS,hf,hg⟩ := hd.canTile_localBand hε
  exact ⟨S,hS,fun φ hφ => ⟨(hf φ hφ).1,(hf φ hφ).2.trans sdiff_subset⟩,hg⟩

end Peres.Direct
end
end PartGlued

section PartFourPatterns

noncomputable section
open Filter MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local Set Metric
namespace Peres.Direct
variable {b T : ℕ} {D : Pattern} {P : Measure PathR} {d : LongCrossingData}
    {π : ProbabilityMeasure (Env 4 T)} {a B M p R σ : ℝ}

structure Patterns (π : ProbabilityMeasure (Env 4 T)) : Prop where
  center : Certain central π
  inner : Certain innerBand π
  outer : Certain outerBand π
  band : Certain Peres.localBand π

theorem patterns_of_crossing (hd : d.Valid)
    (gt : Geometry 4 b T 1) (h : Kernel Radial.density B)
    (ht : Law b h gt.start π) (he : Brownian.Evidence (preimagePattern d) a R p) :
    Patterns π := by
  obtain ⟨M,hl⟩ := regular_of_smooth h (Radial.density_smooth.of_le (by simp))
  refine ⟨tile_both hd (fun _ => hd.canTile_central) gt h hl ht he,
    tile_both hd (fun _ => hd.canTile_innerBand) gt h hl ht he,
    tile_both hd (fun _ => hd.canTile_outerBand) gt h hl ht he,
    tile_both hd (tile_local hd) gt h hl ht he⟩

theorem patterns_of_problem (hp : Peres.Problem) (gt : Geometry 4 b T 1)
    (h : Kernel Radial.density B) (ht : Law b h gt.start π) :
    Patterns π := by
  obtain ⟨P,hP⟩ := exists_law
  obtain ⟨d,hd,hq⟩ := (positive_iff_longEvent P).mp (target_iff.mp hp P hP)
  let _ : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hP
  obtain ⟨a,R,he⟩ := seed_of_crossing hP hd (ENNReal.toReal_pos hq.ne' (measure_ne_top _ _))
  exact patterns_of_crossing hd gt h ht he

def allPatterns (T l : ℕ) : Set (Env 4 T) :=
  Window.both central l ∩ (Window.both innerBand l ∩
    (Window.both outerBand l ∩ Window.both localBand l))

theorem everywhere {D : Pattern} {y : Env 4 T} (hy : ∃ l, y ∈ Window.both D l) :
    ∀ᶠ l in atTop, y ∈ Window.both D l := by
  obtain ⟨l,hl⟩ := hy
  exact (eventually_ge_atTop l).mono fun _ he => both_mono D he hl

theorem Patterns.simultaneous (p : Patterns π) :
    ∀ᵐ y ∂(π : Measure (Env 4 T)), ∃ l ≥ T, y ∈ allPatterns T l := by
  filter_upwards [p.center,p.inner,p.outer,p.band] with y h₁ h₂ h₃ h₄
  exact ((eventually_ge_atTop T).and ((everywhere h₁).and ((everywhere h₂).and
    ((everywhere h₃).and (everywhere h₄))))).exists

theorem Patterns.blocks (p : Patterns π) :
    Bounds central π ∧ Bounds innerBand π ∧ Bounds outerBand π ∧ Bounds localBand π :=
  ⟨bounds_of_certain isCompactPattern_central p.center,
    bounds_of_certain isCompactPattern_innerBand p.inner,
    bounds_of_certain isCompactPattern_outerBand p.outer,
    bounds_of_certain isCompactPattern_localBand p.band⟩

theorem square_patterns (hp : Peres.Problem) :
    ∃ (B : ℝ) (h : Kernel Radial.density B) (T : ℕ) (hT : 0 < T),
      ∀ b : ℕ, 9 ≤ b → ∃! π : ProbabilityMeasure (Env 4 T),
        Law b h hT π ∧ Patterns π := by
  obtain ⟨B,h⟩ := Radial.density_kernel
  obtain ⟨M,hl⟩ := regular_of_smooth h (Radial.density_smooth.of_le (by simp))
  obtain ⟨T,hT,hs⟩ := onset zero_lt_one
  refine ⟨B,h,T,hT,fun b hb => ?_⟩
  have gt : Geometry 4 b T 1 := ⟨hT,by norm_num; linarith only [show (9:ℝ) ≤ b by exact_mod_cast hb],hs⟩
  obtain ⟨π,hπ,hu⟩ := law_exists gt zero_lt_one h hl
  exact ⟨π,⟨hπ,patterns_of_problem hp gt h hπ⟩,fun _ h' => hu _ h'.1⟩

end Peres.Direct
end
end PartFourPatterns
end ArchiveSquareTiling

section ArchiveAnnularTransfer
section PartFiveBlocks

noncomputable section
open Filter MeasureTheory TopologicalSpace PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings Set Metric
namespace Peres.Direct
variable {b T : ℕ} {π : ProbabilityMeasure (Env 4 T)} {B : ℝ}

theorem middle_local : Middle localBand := by
  intro A hA x hx
  obtain ⟨hl,hu⟩ := hA.2.2.1 hx
  simpa only [Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,not_lt] using And.intro hu hl

theorem Patterns.normalized (p : Patterns π) : Certain localBand (localLaw π) :=
  cut_certain isCompactPattern_localBand middle_local p.band

structure AnnularBounds (π μ : ProbabilityMeasure (Env 4 T)) : Prop where
  center : BlockBound (π : Measure (Env 4 T)) central mainView sideView
  inner : BlockBound (π : Measure (Env 4 T)) innerBand (-mainView) sideView
  outer : BlockBound (π : Measure (Env 4 T)) outerBand (-mainView) sideView
  positive : BlockBound (μ : Measure (Env 4 T)) localBand mainView sideView
  negative : BlockBound (μ : Measure (Env 4 T)) localBand (-mainView) sideView

theorem Patterns.five (p : Patterns π) : AnnularBounds π (localLaw π) := by
  have h := bounds_of_certain isCompactPattern_localBand p.normalized
  exact ⟨p.blocks.1.1,p.blocks.2.1.2,p.blocks.2.2.1.2,h.1,h.2⟩

theorem five_of_problem (hp : Peres.Problem) (gt : Geometry 4 b T 1)
    (h : Kernel Radial.density B) (ht : Law b h gt.start π) :
    AnnularBounds π (localLaw π) :=
  (patterns_of_problem hp gt h ht).five

end Peres.Direct
end
end PartFiveBlocks
end ArchiveAnnularTransfer

section ArchivePhysicalModel
section PartLayerBlocks

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings Set Metric
namespace Peres.Direct
open Annuli Frame.Grid
variable {b T : ℕ} {P : ProbabilityMeasure (Layers T)} {B : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Layers T}

theorem BlockBound.pull {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} [IsProbabilityMeasure ν] {ξ : Measure Y} {f : X → Y}
    {D : Pattern} {H G : Windows Y} (hb : BlockBound ξ D H G) (hf : HasLaw f ξ ν) :
    BlockBound ν D (H ∘ f) (G ∘ f) := by
  intro ε hε
  obtain ⟨L,hL,n,h⟩ := hb ε hε
  refine ⟨L,hL,n,fun m => ?_⟩
  have he := Measure.le_map_apply hf.aemeasurable (block D H G L n m)ᶜ
  rw [hf.map_eq] at he
  exact (ENNReal.toReal_mono (by rw [←hf.map_eq]; exact measure_ne_top _ _) he).trans (h m)

def first (U : Ω → Layers T) : Windows Ω := mainView ∘ Rings.main ∘ U
def second (U : Ω → Layers T) : Windows Ω := sideView ∘ Rings.main ∘ U

structure LayerBounds (μ : Measure Ω) (U : Ω → Layers T)
    (ξ : ProbabilityMeasure (Env 4 T)) : Prop where
  center : BlockBound μ central (first U) (second U)
  inner : BlockBound μ innerBand (-first U) (second U)
  outer : BlockBound μ outerBand (-first U) (second U)
  positive : BlockBound (ξ : Measure (Env 4 T)) localBand mainView sideView
  negative : BlockBound (ξ : Measure (Env 4 T)) localBand (-mainView) sideView

def localMeasure (P : ProbabilityMeasure (Layers T)) := Rings.localLaw (P.map Rings.main)

theorem transfer (hp : Peres.Problem) (gt : Geometry 4 b T 1) (h : Kernel Radial.density B)
    (hj : JointLayers b h gt.start P) (hu : HasLaw U (P : Measure (Layers T)) μ) :
    LayerBounds μ U (localMeasure P) := by
  have ht := five_of_problem hp gt h hj.main_law
  have hm : HasLaw (Rings.main ∘ U) (P.map Rings.main : Measure (Env 4 T)) μ :=
    (show HasLaw Rings.main (P.map Rings.main : Measure (Env 4 T)) (P : Measure (Layers T))
      from ⟨main_meas.aemeasurable,(ProbabilityMeasure.toMeasure_map _).symm⟩).comp hu
  exact ⟨ht.center.pull hm,ht.inner.pull hm,ht.outer.pull hm,ht.positive,ht.negative⟩

end Peres.Direct
end
end PartLayerBlocks

section PartRealDraw

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings Set Metric
namespace Peres.Direct
open Annuli Frame.Grid
variable {b T : ℕ} {P : ProbabilityMeasure (Layers T)} {B : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Layers T}

theorem admissible_center {j : ℕ} {y : ℂ} (hj : 6*radius j < 1/4) (hy : relevant 4 core j y) :
    Rings.good j y := by
  obtain ⟨_,x,hx,hxy⟩ := hy
  rw [Frame.Grid.core,mem_closedBall,dist_zero_right] at hx
  rw [mem_ball,dist_comm] at hxy
  change ‖y‖ + 4*radius j ≤ 4
  have hd := dist_triangle y x 0
  rw [dist_zero_right,dist_zero_right] at hd
  linarith only [hj,hxy,hx,hd]

def liftSample (U : Ω → Layers T) (x : Ω × ℝ) := U x.1

theorem lift_meas (hu : Measurable U) : Measurable (liftSample U) :=
  hu.comp measurable_fst

omit [IsProbabilityMeasure μ] in
theorem lift_law (hu : Measurable U) (hv : HasLaw U (P : Measure (Layers T)) μ) :
    (μ.prod apertureLaw).map (liftSample U) = (P : Measure (Layers T)) := by
  change (μ.prod apertureLaw).map (U ∘ Prod.fst) = _
  rw [←Measure.map_map hu measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,hv.map_eq]

def sample (U : Ω → Layers T) (j : ℕ) (y : ℂ) : Ω × ℝ → Env 4 T :=
  draw j y ∘ liftSample U

theorem sample_meas (hu : Measurable U) (j : ℕ) (y : ℂ) : Measurable (sample U j y) :=
  (draw_meas _ _).comp (lift_meas hu)

omit [IsProbabilityMeasure μ] in
theorem sample_law (gt : Geometry 4 b T 1) (h : Kernel Radial.density B)
    (hj : JointLayers b h gt.start P) (hu : Measurable U)
    (hv : HasLaw U (P : Measure (Layers T)) μ) :
    ∀ᶠ j in atTop, ∀ y, relevant 4 core j y →
      HasLaw (sample U j y) (localMeasure P : Measure (Env 4 T)) (μ.prod apertureLaw) := by
  filter_upwards [radius_small] with j ht
  intro y hy
  refine ⟨(sample_meas hu j y).aemeasurable,?_⟩
  rw [sample,←Measure.map_map (draw_meas _ _) (lift_meas hu),lift_law hu hv,
    localMeasure,←draw_law gt h hj (admissible_center ht hy),ProbabilityMeasure.toMeasure_map]

theorem sample_independent (gt : Geometry 4 b T 1) (h : Kernel Radial.density B)
    (hj : JointLayers b h gt.start P) (hu : Measurable U)
    (hv : HasLaw U (P : Measure (Layers T)) μ) :
    ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J, ∀ s ⊆ Finset.Ico J (2*J),
      (Pairwise fun i j : ↥s => Disjoint (annulus i (z i)) (annulus j (z j))) →
      iIndepFun (fun j : ↥s => sample U j (z j)) (μ.prod apertureLaw) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp radius_small
  filter_upwards [eventually_ge_atTop k] with J hJ
  intro z hz s hs hd
  have hg (j : s) : Rings.good j (z j) :=
    admissible_center (hk _ (hJ.trans (Finset.mem_Ico.mp (hs j.property)).1))
      (planarLists_relevant hz (hs j.property))
  apply Shift.independent_pull (lift_meas hu) (fun j : s => draw_meas j.val (z j))
  rw [lift_law hu hv]
  exact draw_independent gt h hj (fun j : s => j.val) (fun j => z j) hg hd

end Peres.Direct
end
end PartRealDraw

section PartReducedEnergy

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings Set Metric
namespace Peres.Direct
open Annuli Frame.Grid
variable {b T : ℕ} {P : ProbabilityMeasure (Layers T)} {B : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Layers T}

open GridMark

omit [IsProbabilityMeasure μ] in
theorem physical_remainder (h : Kernel Radial.density B) (hT : 0 < T)
    (hj : JointLayers b h hT P) (hu : Measurable U)
    (hv : HasLaw U (P : Measure (Layers T)) μ) :
    ∀ᵐ x ∂μ.prod apertureLaw, ∀ (j : ℕ) (y : ℂ), ∀ᶠ n in atTop,
      ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ 3 →
      let w := y + (radius j : ℂ)*z
      first U x.1 n 0 w - mainView (sample U j y x) n j z = (coarse (U x.1) j w).1 ∧
      second U x.1 n 0 w - sideView (sample U j y x) n j z = (coarse (U x.1) j w).2 := by
  have he := remainder_ae hj
  rw [←lift_law hu hv] at he
  filter_upwards [ae_of_ae_map (lift_meas hu).aemeasurable he] with x hx
  intro j y
  filter_upwards [hx j y] with n hn
  intro z hl hz
  have hh := hn z hl hz
  have hm : place j y z = y + (radius j : ℂ)*z := by
    rw [place,Complex.real_smul]
    rfl
  rw [hm] at hh
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

structure CoarseControl (U : Ω → Layers T) (Y : Circles μ) where
  u : (Ω × ℝ) → ℕ → ℂ → ℝ
  C : ℝ
  energy : ∀ᵐ x ∂μ.prod apertureLaw, ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J,
    (∑ j ∈ Finset.Ico J (2 * J), (u x j (z j)) ^ 2) ≤ C * J
  osc_meas : ∀ j y, Measurable (fun x => u x j y)
  first_meas : ∀ j y, Measurable (fun x => Y.H x y j)
  second_meas : ∀ j y, Measurable (fun x => Y.G x y j)
  nearby : ∀ᶠ j in atTop, ∀ y, relevant 4 core j y → ∀ᵐ x ∂μ.prod apertureLaw,
    ∀ t ∈ ball y (radius j / 4),
      |Y.H x t j - Y.H x y j| ≤ |u x j y| ∧ |Y.G x t j - Y.G x y j| ≤ |u x j y|
  coarse_error : ∀ᶠ j in atTop, ∀ y, relevant 4 core j y → ∀ᵐ x ∂μ.prod apertureLaw,
    ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ 3 →
      let w := y + (radius j : ℂ)*z
      |(coarse (U x.1) j w).1 - Y.H x y j| ≤ |u x j y| ∧
      |(coarse (U x.1) j w).2 - Y.G x y j| ≤ |u x j y|

def local_process (gt : Geometry 4 b T 1) (h : Kernel Radial.density B)
    (hj : JointLayers b h gt.start P) (hu : Measurable U)
    (hv : HasLaw U (P : Measure (Layers T)) μ) {Y : Circles μ} (hc : CoarseControl U Y) :
    AnnulusProcess μ (localMeasure P : Measure (Env 4 T)) (first U) (second U)
      mainView sideView Y where
  draw := sample U
  measurable := sample_meas hu
  localLaw := sample_law gt h hj hu hv
  independent := sample_independent gt h hj hu hv
  u := hc.u
  C := hc.C
  energy := hc.energy
  osc_meas := hc.osc_meas
  first_meas := hc.first_meas
  second_meas := hc.second_meas
  nearby := hc.nearby
  exterior := by
    filter_upwards [hc.coarse_error] with j hj'
    intro y hy
    filter_upwards [hj' y hy,physical_remainder h gt.start hj hu hv] with x hx ht
    filter_upwards [ht j y] with n hn
    intro z hl hz
    obtain ⟨hh,hg⟩ := hn z hl hz
    rw [hh,hg]
    exact hx z hl hz

end Peres.Direct
end
end PartReducedEnergy

section PartPhysicalInput

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings Set Metric
namespace Peres.Direct
open Annuli Frame.Grid
variable {b T : ℕ} {P : ProbabilityMeasure (Layers T)} {B : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Layers T}

structure Physical (P : ProbabilityMeasure (Layers T)) : Prop where
  blocks : LayerBounds (P : Measure (Layers T)) id (localMeasure P)
  observable : ∀ j y, Measurable (sample (id : Layers T → Layers T) j y)
  localLaw : ∀ᶠ j in atTop, ∀ y, relevant 4 core j y →
    HasLaw (sample (id : Layers T → Layers T) j y) (localMeasure P : Measure (Env 4 T))
      ((P : Measure (Layers T)).prod apertureLaw)
  independent : ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J, ∀ s ⊆ Finset.Ico J (2*J),
    (Pairwise fun i j : ↥s => Disjoint (annulus i (z i)) (annulus j (z j))) →
    iIndepFun (fun j : ↥s => sample (id : Layers T → Layers T) j (z j))
      ((P : Measure (Layers T)).prod apertureLaw)
  aligned : ∀ᵐ u ∂(P : Measure (Layers T)), Aligned u

theorem physical (hp : Peres.Problem) (gt : Geometry 4 b T 1) (h : Kernel Radial.density B)
    (hj : JointLayers b h gt.start P) : Physical P := by
  have he : HasLaw id (P : Measure (Layers T)) (P : Measure (Layers T)) :=
    ⟨measurable_id.aemeasurable,Measure.map_id⟩
  exact ⟨transfer hp gt h hj he,sample_meas measurable_id,
    sample_law gt h hj measurable_id he,sample_independent gt h hj measurable_id he,
    hj.simultaneous⟩

theorem physical_of_problem (hp : Peres.Problem) :
    ∃ (B : ℝ) (h : Kernel Radial.density B) (T : ℕ), ∀ b : ℕ, 9 ≤ b →
      ∃ (gt : Geometry 4 b T 1) (P : ProbabilityMeasure (Layers T)),
        JointLayers b h gt.start P ∧ Physical P := by
  obtain ⟨B,h⟩ := Radial.density_kernel
  obtain ⟨M,hl⟩ := regular_of_smooth h (Radial.density_smooth.of_le (by simp))
  obtain ⟨T,hT,hs⟩ := onset zero_lt_one
  refine ⟨B,h,T,fun b hb => ?_⟩
  have gt : Geometry 4 b T 1 := ⟨hT,by norm_num; linarith only [show (9:ℝ) ≤ b by exact_mod_cast hb],hs⟩
  obtain ⟨P,hP⟩ := layers_exist gt h hl
  exact ⟨gt,P,hP,physical hp gt h hP⟩

end Peres.Direct
end
end PartPhysicalInput
end ArchivePhysicalModel

section ArchiveSmoothCircles
section PartSiteNet

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

def enter (x : Site) : Domain 4 :=
  ⟨x.val,by
    have h := mem_square.mp x.property
    simpa [Sine.solid] using h⟩

def leave (x : Domain 4) : Site :=
  ⟨x.val,mem_square.mpr (by simpa [Sine.solid] using x.property)⟩

theorem clip_site (x : Site) : clip 4 x.val = enter x := clip_eq (enter x)

def mesh (J : ℕ) : Finset Site := (Center.net J).image leave

theorem mesh_exists (J : ℕ) (x : Site) :
    ∃ y ∈ mesh J, dist (enter x).val (enter y).val ≤ stepSize (28*J) := by
  obtain ⟨y,hy,he⟩ := Center.cover (enter x) J
  exact ⟨leave y,Finset.mem_image_of_mem _ hy,he⟩

theorem covers : Strip.Covers mesh Center.entropy := by
  constructor
  · filter_upwards [eventually_ge_atTop 1] with J hJ
    exact (Nat.cast_le.mpr (Finset.card_image_le (s := Center.net J) (f := leave))).trans
      (net_card J hJ)
  · intro J x
    obtain ⟨y,hy,he⟩ := mesh_exists J x
    exact ⟨y,hy,he.trans (net_radius J)⟩

def onSite (u : ℝ) (c : Bool) (v : World N × ℝ) (x : Site) (j : ℕ) :=
  observe allRead u c (enter x) j v.1

def spatial (u : ℝ) (c : Bool) (v : World N × ℝ) (x : ℂ) (j : ℕ) :=
  observe allRead u c (clip 4 x) j v.1

theorem spatial_meas (u : ℝ) (c : Bool) (x : ℂ) (j : ℕ) :
    Measurable (fun v : World N × ℝ => spatial u c v x j) :=
  (observe_meas all_meas u c (clip 4 x) j).comp measurable_fst

abbrev law (P : ProbabilityMeasure (World N)) := (P : Measure (World N)).prod apertureLaw

theorem base_marginal (P : ProbabilityMeasure (World N)) :
    (law P).map Prod.fst = (P : Measure (World N)) := by
  rw [law,Measure.map_fst_prod,measure_univ,one_smul]

theorem realize {h : Kernel Radial.density B} {hN : 0 < N} (hj : Full b h hN P) :
    Realizes (law P) b (testsAt h hN) (allRead ∘ Prod.fst) :=
  (all_law hj).pull measurable_fst (base_marginal P)

end Smooth
end Peres.Direct
end
end PartSiteNet

section PartSiteLaws

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

theorem walk_laws (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hj : Full b h g.start P) (hu : deviation N u = 0) :
    Strip.CircleLaws (law P) (onSite u true) (onSite u false) 1 walkStep (cap b N B u) := by
  have ht := realize hj
  constructor
  · intro x
    exact random_walk_pair g h ht u (enter x)
  · intro x i _
    exact observe_mean g h ht u true (enter x) i
  · intro x i _ j _
    exact observe_cov g h ht u true false (enter x) (enter x) i j
  · intro x
    refine ⟨_,intercept b N (enter x).val + u * offsetAt true,upper g h u (enter x),fun i hi j hij => ?_⟩
    exact ⟨random_walk_cov g h ht hu (enter x) true hi hij,
      random_walk_cov g h ht hu (enter x) false hi hij⟩

theorem meshes (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hj : Full b h g.start P) (hu : deviation N u = 0) (a : ℕ) :
    Strip.GridLaws (law P) mesh (fun v x j => onSite u true v x (j-a))
      (fun v x j => onSite u false v x (j-a)) Center.entropy walkStep
      (cap b N B u + 3*walkStep) := by
  have he := (walk_laws g h hj hu).grid_shift walkStep_pos (cap_nonneg b N h u) covers (a:ℤ)
  rw [Strip.shifted_ofNat,Strip.shifted_ofNat] at he
  exact he

theorem spatial_oscillation (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (u : ℝ) (a : ℕ) :
    Strip.Oscillation (law P) mesh (fun v x j => onSite u true v x (j-a))
      (fun v x j => onSite u false v x (j-a)) := by
  have hs := obs_uniform g h hl hj u
  rw [←base_marginal P] at hs
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs] with v hv
  intro ε hε
  filter_upwards [hv ε hε,eventually_ge_atTop (N+a)] with J hJ ha
  intro x
  obtain ⟨y,hy,he⟩ := mesh_exists J x
  refine ⟨y,hy,fun j hj' => ?_⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj'
  have hu := hJ (j-a) (by omega) (by omega) (enter x) (enter y) he
  exact ⟨hu false,hu true⟩

def centers (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P)
    (hu : deviation N u = 0) : Circles (P : Measure (World N)) where
  fields :=
    { H := onSite u true
      G := onSite u false
      K := Center.entropy
      σ := walkStep
      entropy := entropy_ge
      variance := walkStep_pos
      grids := fun a => ⟨mesh,_,add_nonneg (cap_nonneg b N h u)
        (mul_pos (by norm_num : (0:ℝ)<3) walkStep_pos).le,
        meshes g h hj hu a,spatial_oscillation g h hl hj u a⟩ }
  H := spatial u true
  G := spatial u false
  first := by intro x y j; simp only [onSite,spatial,clip_site]
  second := by intro x y j; simp only [onSite,spatial,clip_site]

end Smooth
end Peres.Direct
end
end PartSiteLaws

section PartSiteInput

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

theorem fst_law (P : ProbabilityMeasure (World N)) :
    HasLaw Prod.fst (P.map Prod.fst : Measure (Layers N)) (P : Measure (World N)) :=
  ⟨measurable_fst.aemeasurable,(ProbabilityMeasure.toMeasure_map _).symm⟩

theorem on_world (hp : Peres.Problem) (g : Geometry 4 b N 1)
    (h : Kernel Radial.density B) (hj : Full b h g.start P) :
    LayerBounds (P : Measure (World N)) Prod.fst (localMeasure (P.map Prod.fst)) :=
  transfer hp g h hj.layers (fst_law P)

theorem of_problem (hp : Peres.Problem) :
    ∃ (B : ℝ) (h : Kernel Radial.density B) (N : ℕ) (u : ℝ), deviation N u = 0 ∧
      ∀ b : ℕ, 9 ≤ b → ∃ (g : Geometry 4 b N 1) (P : ProbabilityMeasure (World N)),
        Full b h g.start P ∧ Physical (P.map Prod.fst) ∧
        LayerBounds (P : Measure (World N)) Prod.fst (localMeasure (P.map Prod.fst)) ∧
        ∃ Y : Circles (P : Measure (World N)),
          Y.H = spatial u true ∧ Y.G = spatial u false ∧ Y.fields.σ = walkStep := by
  obtain ⟨B,h⟩ := Radial.density_kernel
  obtain ⟨M,hl⟩ := regular_of_smooth h (Radial.density_smooth.of_le (by simp))
  obtain ⟨N,hN,hs⟩ := onset zero_lt_one
  have ht : Geometry 4 9 N 1 := ⟨hN,by norm_num,hs⟩
  obtain ⟨u,hu⟩ := root_exists ht
  refine ⟨B,h,N,u,hu,fun b hb => ?_⟩
  have g : Geometry 4 b N 1 := ⟨hN,by norm_num; linarith only [show (9:ℝ) ≤ b by exact_mod_cast hb],hs⟩
  obtain ⟨P,hP⟩ := world_exists g h hl
  exact ⟨g,P,hP,physical hp g h hP.layers,on_world hp g h hP,centers g h hl hP hu,rfl,rfl,rfl⟩

end Smooth
end Peres.Direct
end
end PartSiteInput
end ArchiveSmoothCircles

section ArchiveAnnulusLaw
section PartListPeaks

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

variable {J : ℕ}

abbrev Omega (N : ℕ) := World N × ℝ

def peaks (x : Omega N) (j : ℕ) (y : ℂ) := peak x.1 j y

def increments (N : ℕ) (_ _ : ℕ) (_ : ℂ) (i : Link) (x : Omega N) :=
  term allRead i x.1

theorem peak_covered (x : Omega N) (J : ℕ) (z : ℕ → ℂ) :
    Covered (options N) (increments N) peaks x J z := by
  choose s e r h using fun j : Level J => orient x.1 j.val (z j.val)
  let F (j : Level J) (t : Domain 4) :=
    direction (e j) * value x.1 j.val (z j.val) (s j) t
  apply Covered.of_nets F (fun l _ t => Window.snap l t)
  · exact fun _ => continuous_const.mul (value_cont _ _ _ _)
  · exact fun _ t => snap_limit t
  · intro j
    refine ⟨r j,?_⟩
    rw [peaks,abs_of_nonneg (peak_nn _ _ _),h j]
    exact le_add_of_nonneg_right (by norm_num)
  · exact fun j t => chain_start x.1 _ _ (s j) (e j) t
  · exact fun d j t => chain_step x.1 d _ _ (s j) (e j) t

theorem common_point {z : ℕ → ℂ} (hz : z ∈ planarLists 4 core J) :
    ∃ x : ℂ, ‖x‖ ≤ 16/5 ∧ ∀ j : Level J, dist x (z j.val) ≤ stepSize j.val/4 := by
  classical
  obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp hz).2
  rw [Frame.Grid.core,mem_closedBall,dist_zero_right] at hx
  exact ⟨x,hx,fun j => (mem_ball.mp (he j.val j.property).2).le⟩

end Smooth
end Peres.Direct
end
end PartListPeaks

section PartListRows

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

variable {J : ℕ}

theorem rows (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (ht : Late N J) :
    GaussianRows (law P) (planarLists 4 core) (options N) (increments N)
      (Annuli.rate 4) (capacity N) (budget b N M) (3/4) J := by
  classical
  refine ⟨planarLists_card 4 core ht.1,fun z hz d => ⟨fun _ => option_count _ _ _ _,?_⟩⟩
  intro w hw p hp
  have he (j : Level J) : J ≤ j.val := (Finset.mem_Ico.mp j.property).1
  obtain ⟨x,hx,hnear⟩ := common_point hz
  have hv (j : Level J) : Valid N d j.val x (p j) :=
    valid_of_mem ht (he j) hx (hnear j) (Fintype.mem_piFinset.mp hp j)
  have hc : ∑ j : Level J, (w j:ℝ)^2 ≤ 4 * (J:ℝ) := by
    have hu := mem_weights.mp hw
    rw [level_card] at hu
    exact_mod_cast hu
  let W (j : Level J) : ℝ := w j
  have hi : Function.Injective (fun j : Level J => j.val) := Subtype.val_injective
  have hr := realize hj
  exact ⟨test_gaussian g h hr W p,test_mean g h hr W p,
    test_bound g h hl hr ht hi he (fun j => Nat.cast_nonneg (w j)) hc hv⟩

def energyCost (b N : ℕ) (M : ℝ) :=
  (4 + ∑' d, Chains.cost (Annuli.rate 4 * 32 * capacity N) (budget b N M) (3/4) d)^2

theorem peak_energy (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) :
    ∀ᵐ x ∂law P, ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J,
      (∑ j ∈ Finset.Ico J (2*J), (peaks x j (z j))^2) ≤ energyCost b N M * J := by
  refine uniform_energy (rate_ge_one 4) (capacity_ge N) (budget_nn b N hl.1)
    (by norm_num : (0:ℝ) < 3/4) (by norm_num)
    ((late_eventually N).mono fun _ ht => rows g h hl hj ht) ?_
  exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun J z _ =>
    peak_covered x J z

end Smooth
end Peres.Direct
end
end PartListRows

section PartListControl

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

variable {J : ℕ}

def error (u : ℝ) (x : Omega N) (j : ℕ) (y : ℂ) := multiplier u * peaks x j y

theorem error_energy (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (u : ℝ) :
    ∀ᵐ x ∂law P, ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J,
      (∑ j ∈ Finset.Ico J (2*J), (error u x j (z j))^2) ≤
        (multiplier u)^2 * energyCost b N M * J := by
  filter_upwards [peak_energy g h hl hj] with x hx
  filter_upwards [hx] with J hJ
  intro z hz
  simp only [error,mul_pow,←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hJ z hz) (sq_nonneg _)

theorem close_observe (x : Omega N) (u : ℝ) (c : Bool) {j : ℕ} {y t : ℂ}
    (ht : t ∈ ball y (radius j / 4)) :
    |spatial u c x t j - spatial u c x y j| ≤ |error u x j y| := by
  have he : dist t y < stepSize j / 4 := mem_ball.mp ht
  exact (diff_control x.1 u c (show dist t y ≤ 4*stepSize j by
    linarith only [he,step_pos j])).trans (le_abs_self _)

theorem far_observe (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hj : Full b h g.start P) (u : ℝ) :
    ∀ᵐ x ∂law P, ∀ (j : ℕ) (y z : ℂ), ‖z‖ ≤ 3 →
      let w := y + (radius j : ℂ)*z
      |(coarse x.1.1 j w).1 - spatial u true x y j| ≤ |error u x j y| ∧
      |(coarse x.1.1 j w).2 - spatial u false x y j| ≤ |error u x j y| := by
  have he := avg_control g h hj u
  rw [←base_marginal P] at he
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable he] with x hx
  intro j y z hz
  have hd : dist (y + (radius j : ℂ)*z) y ≤ 4*stepSize j := by
    change dist (y + (stepSize j : ℂ)*z) y ≤ _
    rw [←Complex.real_smul,←place,place_dist,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hz]) (step_pos _).le
  exact ⟨(hx j true _ _ hd).trans (le_abs_self _),(hx j false _ _ hd).trans (le_abs_self _)⟩

def control (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (hu : deviation N u = 0) :
    CoarseControl Prod.fst (centers g h hl hj hu) where
  u := error u
  C := (multiplier u)^2 * energyCost b N M
  energy := error_energy g h hl hj u
  osc_meas := fun j y => measurable_const.mul ((peak_meas j y).comp measurable_fst)
  first_meas := fun j y => spatial_meas u true y j
  second_meas := fun j y => spatial_meas u false y j
  nearby := Filter.Eventually.of_forall fun _ _ _ => Filter.Eventually.of_forall fun x _ ht =>
    ⟨close_observe x u true ht,close_observe x u false ht⟩
  coarse_error := Filter.Eventually.of_forall fun j y _ =>
    (far_observe g h hj u).mono fun _ hx z _ hz => hx j y z hz

def process (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) (hu : deviation N u = 0) :
    AnnulusProcess (P : Measure (World N)) (localMeasure (P.map Prod.fst) : Measure (Env 4 N))
      (first Prod.fst) (second Prod.fst) mainView sideView (centers g h hl hj hu) :=
  local_process g h hj.layers measurable_fst (fst_law P) (control g h hl hj hu)

end Smooth
end Peres.Direct
end
end PartListControl

section PartListProcess

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark Annuli Annuli.Chains Center.Energy
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

variable {J : ℕ}

theorem process_of_problem (hp : Peres.Problem) :
    ∃ (B : ℝ) (h : Kernel Radial.density B) (N : ℕ) (u : ℝ), deviation N u = 0 ∧
      ∀ b : ℕ, 9 ≤ b → ∃ (g : Geometry 4 b N 1) (P : ProbabilityMeasure (World N)),
        Full b h g.start P ∧ Physical (P.map Prod.fst) ∧
        LayerBounds (P : Measure (World N)) Prod.fst (localMeasure (P.map Prod.fst)) ∧
        ∃ Y : Circles (P : Measure (World N)),
          Y.H = spatial u true ∧ Y.G = spatial u false ∧ Y.fields.σ = walkStep ∧
          Nonempty (AnnulusProcess (P : Measure (World N))
            (localMeasure (P.map Prod.fst) : Measure (Env 4 N))
            (first Prod.fst) (second Prod.fst) mainView sideView Y) := by
  obtain ⟨B,h,N,u,hu,H⟩ := of_problem hp
  obtain ⟨M,hl⟩ := regular_of_smooth h (Radial.density_smooth.of_le (by simp))
  refine ⟨B,h,N,u,hu,fun b hb => ?_⟩
  obtain ⟨g,P,hj,ph,hb',_⟩ := H b hb
  exact ⟨g,P,hj,ph,hb',centers g h hl hj hu,rfl,rfl,rfl,⟨process g h hl hj hu⟩⟩

end Smooth
end Peres.Direct
end
end PartListProcess
end ArchiveAnnulusLaw

section ArchiveMeshReduction
section PartWorldMesh

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

abbrev H (N : ℕ) : Windows (World N) := first Prod.fst
abbrev G (N : ℕ) : Windows (World N) := second Prod.fst

theorem observable_H (N : ℕ) : Observable (H N) := fun n =>
  (observe_main n).comp (main_meas.comp measurable_fst)

theorem observable_G (N : ℕ) : Observable (G N) := fun n =>
  (observe_side n).comp (main_meas.comp measurable_fst)

theorem spatial_H (N : ℕ) : Spatial (H N) := fun v => spatial_main (main v.1)
theorem spatial_G (N : ℕ) : Spatial (G N) := fun v => spatial_side (main v.1)

theorem step_eq (n : ℕ) : Frame.Grid.step (resolution n) = stepSize (12*n) := by
  simp [Frame.Grid.step,resolution,stepSize,one_div,inv_pow]

theorem mesh_both {v : World N} (hv : Vanishes v) :
    Macroscopic.MeshAt (H N) v ∧ Macroscopic.MeshAt (G N) v := by
  have he := hv (1/2) (by norm_num)
  constructor
  all_goals
    filter_upwards [he] with n hn
    intro w y hwy hy
    let x := (grid (resolution n)).center w
    let X : Site := ⟨x,in_window (resolution_pos n) w⟩
    let Y : Site := ⟨y,hy⟩
    have hu := hn (enter X) (enter Y) ((dist_le_step w hwy).trans_eq (step_eq n))
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hu
  · exact (max_le_iff.mp hu).1
  · exact (max_le_iff.mp hu).2

theorem mesh_ae (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hl : Window.Regular Radial.density M) (hj : Full b h g.start P) :
    ∀ᵐ v ∂(P : Measure (World N)), Macroscopic.MeshAt (H N) v ∧ Macroscopic.MeshAt (G N) v :=
  (vanishes g h hl hj).mono fun _ hv => mesh_both hv

theorem both_meas (N : ℕ) (l : ℝ≥0) :
    MeasurableSet (both localBand (mainView (K := 4) (N := N)) sideView l) := by
  have hm (n : ℕ) (t : ℤ) (z : ℂ) : Measurable (fun x : Env 4 N => mainView x n t z) :=
    ((view_main n t).comp (continuous_id.prodMk continuous_const)).measurable
  have hg (n : ℕ) (t : ℤ) (z : ℂ) : Measurable (fun x : Env 4 N => sideView x n t z) :=
    ((view_side n t).comp (continuous_id.prodMk continuous_const)).measurable
  exact (isCompactPattern_localBand.measurable_display spatial_main spatial_side hm hg l).inter
    (isCompactPattern_localBand.measurable_display spatial_main.neg spatial_side
      (fun n t z => (hm n t z).neg) hg l)

end Smooth
end Peres.Direct
end
end PartWorldMesh

section PartMeshFrames

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Annuli

abbrev π (P : ProbabilityMeasure (World N)) : Measure (World N) := P
abbrev unitLaw (P : ProbabilityMeasure (World N)) := localMeasure (P.map Prod.fst)
abbrev ProcessAt (P : ProbabilityMeasure (World N)) (Y : Circles (π P)) :=
  AnnulusProcess (π P) (unitLaw P : Measure (Env 4 N)) (H N) (G N) mainView sideView Y

theorem mesh_control {Y : Circles (π P)} (A : ProcessAt P Y)
    (hm : ∀ᵐ v ∂π P, Macroscopic.MeshAt (H N) v ∧ Macroscopic.MeshAt (G N) v)
    (l : ℝ≥0) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ y, relevant 4 core j y →
      CenterControl ((π P).prod apertureLaw) Prod.snd (readRegular (H N)) (readRegular (G N))
        Y.H Y.G (A.success localBand l) A.u B l 1 j y := by
  filter_upwards [Rescale.eventually_in_window, A.nearby, A.exterior] with j hw hn he
  intro y hy
  refine ⟨(both_meas N l).preimage (A.measurable j y), A.osc_meas j y, A.first_meas j y,
    A.second_meas j y, ?_, ?_⟩
  · filter_upwards [he y hy, Measure.quasiMeasurePreserving_fst.ae hm,
      Measure.quasiMeasurePreserving_snd.ae ae_mem_aperture] with x hx hxM hxb
    intro hs hu
    have hb : x.2 ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hxb.1, hxb.2.trans (by norm_num)⟩
    refine Rescale.framePair_of_oscillation (η := A.draw j y x) (U := mainView) (V := sideView)
      hb (hw y hy) hxM.1 hxM.2 hs ?_
    filter_upwards [hx] with n hnx
    intro z hz hz'
    exact ⟨(hnx z hz hz').1.trans hu, (hnx z hz hz').2.trans hu⟩
  · filter_upwards [hn y hy] with x hx
    exact fun hu t ht => ⟨(hx t ht).1.trans hu, (hx t ht).2.trans hu⟩

theorem mesh_frames {Y : Circles (π P)} (A : ProcessAt P Y)
    (hb : LayerBounds (π P) Prod.fst (unitLaw P))
    (hm : ∀ᵐ v ∂π P, Macroscopic.MeshAt (H N) v ∧ Macroscopic.MeshAt (G N) v)
    (hd : Diffuse (π P) (H N)) {L : ℝ} (hL : 0 ≤ L)
    (D : Limit (π P) (H N) (G N) L) (F : Extension D) :
    Nonempty (LocalFrames Y.fields F.sample ℂ) := by
  obtain ⟨l,hn⟩ := A.net (both_meas N)
    (hb.positive.frequent isCompactPattern_localBand spatial_main spatial_side)
    (hb.negative.frequent isCompactPattern_localBand spatial_main.neg spatial_side)
  let r := 25 * |A.C| + 1
  have hr : 0 < r := by unfold r; positivity
  have hC : 25 * A.C ≤ r ^ 2 := by
    unfold r
    nlinarith [le_abs_self A.C, abs_nonneg A.C]
  exact local_frames D F Y (observable_H N) (observable_G N) hd hL l.property hr hC hn
    (mesh_control A hm l r)

theorem mesh_localized (hb : LayerBounds (π P) Prod.fst (unitLaw P))
    (hm : ∀ᵐ v ∂π P, Macroscopic.MeshAt (H N) v ∧ Macroscopic.MeshAt (G N) v)
    (ht : Macroscopic.OuterShifts (π P) (H N) (G N)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ D : Limit (π P) (H N) (G N) L,
      0 < (D.law : Measure (Raw (World N))) GridMark.interior := by
  apply GridMark.localize (π P) (H N) (G N) (observable_H N) (observable_G N)
  exact large_scale_localization
    (hb.center.frequent isCompactPattern_central (spatial_H N) (spatial_G N))
    (hb.inner.frequent isCompactPattern_innerBand (spatial_H N).neg (spatial_G N))
    (hb.outer.frequent isCompactPattern_outerBand (spatial_H N).neg (spatial_G N)) ht
    (hm.mono fun _ hv => hv.1) (hm.mono fun _ hv => hv.2)

end Smooth
end Peres.Direct
end
end PartMeshFrames

section PartMeshExit

noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

def Resolves (P : ProbabilityMeasure (World N)) (Y : Circles (π P)) :=
  ∀ L : ℝ, 0 ≤ L → ∀ D : Limit (π P) (H N) (G N) L, ∃ E : Extension D,
    ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, Nonempty (Resolution Y.fields E.sample a ε)

theorem impossible (hp : Peres.Problem) (g : Geometry 4 b N 1)
    (h : Kernel Radial.density B) (hl : Window.Regular Radial.density M)
    (hj : Full b h g.start P) (hu : deviation N u = 0)
    (hd : Diffuse (π P) (H N)) (hs : Macroscopic.OuterShifts (π P) (H N) (G N))
    (hr : Resolves P (centers g h hl hj hu)) : False := by
  have hb := on_world hp g h hj
  have hm := mesh_ae g h hl hj
  obtain ⟨L,hL,D,hpos⟩ := mesh_localized (P := P) hb hm hs
  obtain ⟨E,hE⟩ := hr L hL D
  obtain ⟨A⟩ := mesh_frames (P := P) (process g h hl hj hu) hb hm hd hL D E
  exact hpos.ne' (null_of_extensions D E (centers g h hl hj hu).fields A hE)

end Smooth
end Peres.Direct
end
end PartMeshExit
end ArchiveMeshReduction
