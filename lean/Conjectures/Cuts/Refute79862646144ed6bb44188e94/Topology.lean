import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Compact continua in a pair of traces

For a compact intersection, absence of a nondegenerate continuum is equivalent
to total disconnectedness. We also prove that the event is a countable union
of closed sets for any two jointly continuous paths with compact time domain.

To prove closedness we use a compact set of *times* on the first path.
Any compact subset of the trace is the image of its full preimage. This
permits projection from a fixed compact Vietoris space, without a boundedness
assumption on the family of paths. Connectedness is imposed on the image.
-/

open Set TopologicalSpace

namespace Peres

/-- The set contains a nondegenerate compact connected subset. -/
def HasContinuum (S : Set ℂ) : Prop :=
  ∃ C : Set ℂ, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ ¬ C.Subsingleton

/-- Taking closures recovers compact witnesses in a compact ambient set. -/
theorem not_hasContinuum_iff {S : Set ℂ} (hS : IsCompact S) :
    ¬ HasContinuum S ↔ IsTotallyDisconnected S := by
  constructor
  · intro hn A hA hconn
    by_contra hnt
    have hcl := closure_minimal hA hS.isClosed
    have hne := (Set.not_subsingleton_iff.mp hnt).nonempty
    exact hn ⟨closure A, hcl, hS.of_isClosed_subset isClosed_closure hcl,
      ⟨hne.mono subset_closure, hconn.closure⟩, fun h => hnt (h.anti subset_closure)⟩
  · rintro h ⟨C, hC, _, hc, hnt⟩
    exact hnt (h C hC hc.isPreconnected)

/-- Equivalently, the component of each point in the intersection is a singleton. -/
theorem not_hasContinuum_iff_components {S : Set ℂ} (hS : IsCompact S) :
    ¬ HasContinuum S ↔ ∀ x ∈ S, connectedComponentIn S x = {x} := by
  rw [not_hasContinuum_iff hS]
  constructor
  · intro h x hx
    exact (Set.subsingleton_iff_singleton (mem_connectedComponentIn hx)).mp
      (h _ (connectedComponentIn_subset S x) isPreconnected_connectedComponentIn)
  · intro h A hA hc x hx y hy
    have hy' := hc.subset_connectedComponentIn hx hA hy
    rw [h x (hA hx)] at hy'
    exact (Set.mem_singleton_iff.mp hy').symm

/-- A witness with a fixed lower bound on its diameter. -/
def HasContinuumAtLeast (r : ℝ) (S : Set ℂ) : Prop :=
  ∃ C : Set ℂ, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ r ≤ Metric.diam C

theorem hasContinuum_iff_exists_nat {S : Set ℂ} :
    HasContinuum S ↔ ∃ n : ℕ, HasContinuumAtLeast (1 / (n + 1 : ℝ)) S := by
  constructor
  · rintro ⟨C, hC, hk, hc, hnt⟩
    have hd := Metric.diam_pos (Set.not_subsingleton_iff.mp hnt) hk.isBounded
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    exact ⟨n, C, hC, hk, hc, hn.le⟩
  · rintro ⟨n, C, hC, hk, hc, hd⟩
    refine ⟨C, hC, hk, hc, fun h => ?_⟩
    rw [Metric.diam_subsingleton h] at hd
    exact (not_le.mpr (one_div_pos.mpr (Nat.cast_add_one_pos n))) hd

/-- A separation of a compact set persists on a Vietoris neighbourhood.
The two closed parts of a separation have disjoint open neighbourhoods. -/
theorem isClosed_preconnected_compacts {Y : Type*} [TopologicalSpace Y] [T2Space Y] :
    IsClosed {K : Compacts Y | IsPreconnected (K : Set Y)} := by
  apply isClosed_of_closure_subset
  intro K hK
  change IsPreconnected (K : Set Y)
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcover ha hb
  by_contra hab
  have hd : Disjoint ((K : Set Y) ∩ A) ((K : Set Y) ∩ B) :=
    Set.disjoint_left.mpr fun x hx hy => hab ⟨x, hx.1, hx.2, hy.2⟩
  obtain ⟨U, V, hu, hv, hau, hbv, huv⟩ :=
    SeparatedNhds.of_isCompact_isCompact (K.isCompact.inter_right hA)
      (K.isCompact.inter_right hB) hd
  have hopen := (Compacts.isOpen_subsets_of_isOpen (hu.union hv)).inter
    ((Compacts.isOpen_inter_nonempty_of_isOpen hu).inter
      (Compacts.isOpen_inter_nonempty_of_isOpen hv))
  have hcov : (K : Set Y) ⊆ U ∪ V := by
    intro x hx
    exact (hcover hx).imp (fun h => hau ⟨hx, h⟩) (fun h => hbv ⟨hx, h⟩)
  obtain ⟨L, ⟨hl, hlu, hlv⟩, hc⟩ := mem_closure_iff.mp hK _ hopen
    ⟨hcov, ha.mono (subset_inter inter_subset_left hau),
      hb.mono (subset_inter inter_subset_left hbv)⟩
  obtain ⟨x, _, hx, hy⟩ := hc U V hu hv hl hlu hlv
  exact Set.disjoint_left.mp huv hx hy

/-- A compact connected set has diameter at least `r` exactly when it
contains a pair of points at distance at least `r`. The pair formulation
gives a closed condition, since products are continuous on compact sets. -/
theorem isClosed_connected_diam_ge (r : ℝ) :
    IsClosed {K : Compacts ℂ | IsConnected (K : Set ℂ) ∧ r ≤ Metric.diam (K : Set ℂ)} := by
  let E := {p : ℂ × ℂ | r ≤ dist p.1 p.2}
  have hE : IsClosed E := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hprod : Continuous (fun K : Compacts ℂ => K ×ˢ K) :=
    Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have h := (isClosed_preconnected_compacts (Y := ℂ)).inter
    ((Compacts.isClosed_inter_nonempty_of_isClosed hE).preimage hprod)
  refine Eq.mp (congrArg IsClosed ?_) h
  ext K
  change (IsPreconnected (K : Set ℂ) ∧ (((K : Set ℂ) ×ˢ (K : Set ℂ)) ∩ E).Nonempty) ↔
    IsConnected (K : Set ℂ) ∧ r ≤ Metric.diam (K : Set ℂ)
  constructor
  · rintro ⟨hc, ⟨x, y⟩, ⟨hx, hy⟩, hd⟩
    exact ⟨⟨⟨x, hx⟩, hc⟩, le_trans hd (Metric.dist_le_diam_of_mem K.isCompact.isBounded hx hy)⟩
  · rintro ⟨hc, hd⟩
    have hdist : Continuous (fun p : ℂ × ℂ => dist p.1 p.2) :=
      continuous_fst.dist continuous_snd
    obtain ⟨p, hp, hmax⟩ := (K.isCompact.prod K.isCompact).exists_isMaxOn
      (hc.nonempty.prod hc.nonempty) hdist.continuousOn
    refine ⟨hc.isPreconnected, p, hp, hd.trans ?_⟩
    exact Metric.diam_le_of_forall_dist_le dist_nonneg
      fun x hx y hy => hmax (show (x, y) ∈ (K : Set ℂ) ×ˢ (K : Set ℂ) from ⟨hx, hy⟩)

section Traces

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] [CompactSpace T]
  {f g : X → T → ℂ}

/-- A common compact witness satisfying a closed condition can be sought among
images of compact subsets of the first time domain. -/
theorem isClosed_common_compact
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    {P : Set ℂ → Prop} (hP : IsClosed {K : Compacts ℂ | P (K : Set ℂ)}) :
    IsClosed {x : X | ∃ C : Set ℂ, C ⊆ range (f x) ∩ range (g x) ∧ IsCompact C ∧ P C} := by
  let F : X × Compacts T → Compacts ℂ :=
    fun p => p.2.map (f p.1) (hf.uncurry_left p.1)
  let G : X × Compacts T → Compacts ℂ :=
    fun p => (⊤ : Compacts T).map (g p.1) (hg.uncurry_left p.1)
  have hF : Continuous F := by
    refine continuous_snd.compacts_map' (g := fun p : X × Compacts T => f p.1) ?_
    exact hf.comp (continuous_fst.fst.prodMk continuous_snd)
  have hG : Continuous G := by
    refine (continuous_const (y := (⊤ : Compacts T))).compacts_map'
      (g := fun p : X × Compacts T => g p.1) ?_
    exact hg.comp (continuous_fst.fst.prodMk continuous_snd)
  have hclosed := (isClosed_le hF hG).inter (hP.preimage hF)
  have hproject := isClosedMap_fst_of_compactSpace _ hclosed
  refine Eq.mp (congrArg IsClosed ?_) hproject
  ext x
  constructor
  · rintro ⟨⟨x, K⟩, ⟨hsub, hp⟩, rfl⟩
    have hsub' : f x '' (K : Set T) ⊆ g x '' (univ : Set T) := hsub
    rw [image_univ] at hsub'
    exact ⟨f x '' (K : Set T), subset_inter (image_subset_range _ _) hsub',
      K.isCompact.image (hf.uncurry_left x), hp⟩
  · rintro ⟨C, hsub, hk, hp⟩
    let K : Compacts T := ⟨f x ⁻¹' C, (hk.isClosed.preimage (hf.uncurry_left x)).isCompact⟩
    have heq : f x '' (K : Set T) = C :=
      image_preimage_eq_of_subset (hsub.trans inter_subset_left)
    refine ⟨(x, K), ?_, rfl⟩
    change (f x '' (K : Set T) ⊆ g x '' (univ : Set T)) ∧ P (f x '' (K : Set T))
    rw [heq, image_univ]
    exact ⟨hsub.trans inter_subset_right, hp⟩

/-- A fixed diameter threshold is closed in every jointly continuous family. -/
theorem isClosed_hasContinuumAtLeast_inter_range
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) (r : ℝ) :
    IsClosed {x : X | HasContinuumAtLeast r (range (f x) ∩ range (g x))} :=
  isClosed_common_compact hf hg (P := fun C => IsConnected C ∧ r ≤ Metric.diam C)
    (isClosed_connected_diam_ge r)

/-- The positive-diameter event is an Fσ set. -/
theorem isFσ_hasContinuum_inter_range
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    ∃ u : ℕ → Set X, (∀ n, IsClosed (u n)) ∧
      {x : X | HasContinuum (range (f x) ∩ range (g x))} = ⋃ n, u n := by
  refine ⟨fun n => {x : X | HasContinuumAtLeast (1 / (n + 1 : ℝ))
    (range (f x) ∩ range (g x))}, fun _ => isClosed_hasContinuumAtLeast_inter_range hf hg _, ?_⟩
  ext x
  rw [mem_iUnion]
  exact hasContinuum_iff_exists_nat

/-- In particular this event is Borel measurable. -/
theorem measurableSet_hasContinuum_inter_range [MeasurableSpace X] [OpensMeasurableSpace X]
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    MeasurableSet {x : X | HasContinuum (range (f x) ∩ range (g x))} := by
  obtain ⟨u, hu, h⟩ := isFσ_hasContinuum_inter_range hf hg
  rw [h]
  exact MeasurableSet.iUnion fun n => (hu n).measurableSet

end Traces

end Peres
