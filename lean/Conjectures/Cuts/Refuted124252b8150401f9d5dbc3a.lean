import Mathlib

/-
Copyright (c) 2026 Yoshito Ishiki. All rights reserved.
Released under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Authors: Yoshito Ishiki
Upstream proofs written with Codex, GPT-6, under the direction of Yoshito Ishiki.
DRMacIver/topology-by-example at b0b1d7c59e0a3b35cf52c17fec2054b8d3daee02
lean/TopologyByExample/OpenProblems/Resolved/CompactOpenFunctions
Rows, QuasiBases, Parameters, Networks, Stratification, Nagami and FunctionSpaces.
Adapted for version 4.36.0. Selected and combined the needed results, simplified imports,
and proved the final implication directly with the closed-set stratification.
The stratification argument follows the compact parameter approach inspired by
K. Tamano, Topology Proceedings 32 (2008), 277–290, section 2.
Problem statement adapted from The Formal Conjectures Authors, Apache License 2.0,
OpenProblemsInTopologyII, Chapter 15, problem 354, commit 3bc39c3ca064f803f3c959ece04039846e6b3b33.
-/

noncomputable section
namespace Book354
namespace M1M3

open Set Cardinal

variable {X : Type}

structure ClosedStratification (t : TopologicalSpace X) where

  neigh : ℕ → Set X → Set X
  open_neigh : ∀ n F, @IsClosed X t F → @IsOpen X t (neigh n F)
  contains : ∀ n F, @IsClosed X t F → F ⊆ neigh n F
  mono : ∀ n F H, @IsClosed X t F → @IsClosed X t H →
    F ⊆ H → neigh n F ⊆ neigh n H
  decreasing : ∀ n F, @IsClosed X t F → neigh (n + 1) F ⊆ neigh n F
  separates : ∀ F, @IsClosed X t F →
    (⋂ n : ℕ, @closure X t (neigh n F)) = F

end M1M3
namespace M1M3

open Set
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] {ι : Type*}
def HasSigmaCushionedPairBase (X : Type) [TopologicalSpace X] : Prop :=
  ∃ P : ℕ → Set (Set X × Set X),
    (∀ n (p : P n), IsOpen p.val.1 ∧ p.val.1 ⊆ p.val.2) ∧
    (∀ n (J : Set (P n)), closure (⋃ p ∈ J, p.val.1) ⊆ ⋃ p ∈ J, p.val.2) ∧
    ∀ x O, IsOpen O → x ∈ O → ∃ n, ∃ p : P n, x ∈ p.val.1 ∧ p.val.2 ⊆ O

theorem closedStratification_of_cushionedPairBase (h : HasSigmaCushionedPairBase X) :
    Nonempty (ClosedStratification t) := by
  classical
  obtain ⟨P, hP, cushion, captures⟩ := h
  let C (n : ℕ) (O : Set X) := ⋃ p ∈ {p : P n | p.val.2 ⊆ O}, p.val.1
  have openC n O : IsOpen (C n O) := isOpen_iUnion fun p => isOpen_iUnion fun _ => (hP n p).1
  have closureC n O : closure (C n O) ⊆ O := by
    intro x hx
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.mp (cushion n {p | p.val.2 ⊆ O} hx)
    exact hp hy
  have grows (n : ℕ) {O G : Set X} (sub : O ⊆ G) : C n O ⊆ C n G := by
    intro x hx
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨p, Subset.trans hp sub, hy⟩
  let S (n : ℕ) (F : Set X) := (⋃ k : Fin (n + 1), closure (C k.val Fᶜ))ᶜ
  refine ⟨⟨S, fun n F _ => (isClosed_iUnion_of_finite fun _ => isClosed_closure).isOpen_compl,
    ?_, ?_, ?_, ?_⟩⟩
  · intro n F _ x hx hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact closureC k.val Fᶜ hk hx
  · intro n F G _ _ sub x hx hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact hx (mem_iUnion.mpr ⟨k, closure_mono (grows k.val (compl_subset_compl.mpr sub)) hk⟩)
  · intro n F _ x hx hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact hx (mem_iUnion.mpr ⟨k.castLE (Nat.le_succ _), hk⟩)
  · intro F hF
    apply Subset.antisymm
    · intro x hx
      by_contra hxF
      obtain ⟨n, p, hxp, hp⟩ := captures x Fᶜ hF.isOpen_compl hxF
      have hxC : x ∈ C n Fᶜ := mem_iUnion₂.mpr ⟨p, hp, hxp⟩
      obtain ⟨y, hyC, hyS⟩ := mem_closure_iff.mp (mem_iInter.mp hx n) (C n Fᶜ) (openC _ _) hxC
      exact hyS (mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_self n⟩, subset_closure hyC⟩)
    · intro x hx
      apply mem_iInter.mpr
      intro n
      apply subset_closure
      intro hp
      obtain ⟨k, hk⟩ := mem_iUnion.mp hp
      exact closureC k.val Fᶜ hk hx

end M1M3

namespace M1M3.IndexedCushionedPairBase

open Set Topology

variable {X : Type} [TopologicalSpace X]

theorem assemble {I J : Type*} [Countable I] [Nonempty I]
    (inner outer : I → J → Set X)
    (opened : ∀ i j, IsOpen (inner i j))
    (enlarged : ∀ i j, inner i j ⊆ outer i j)
    (guard : ∀ i x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ j, x ∉ outer i j → Disjoint W (inner i j))
    (base : ∀ x O, IsOpen O → x ∈ O → ∃ i j, x ∈ inner i j ∧ outer i j ⊆ O) :
    HasSigmaCushionedPairBase X := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let P (n : ℕ) : Set (Set X × Set X) := range fun j => (inner (e n) j, outer (e n) j)
  refine ⟨P, ?_, ?_, ?_⟩
  · rintro n ⟨_, j, rfl⟩
    exact ⟨opened _ _, enlarged _ _⟩
  · intro n A x hx
    by_contra h
    obtain ⟨W, op, mem, avoid⟩ := guard (e n) x
    obtain ⟨z, hz, hit⟩ := mem_closure_iff.mp hx W op mem
    obtain ⟨p, hp, zp⟩ := mem_iUnion₂.mp hit
    obtain ⟨⟨_, j, rfl⟩, hA, zin⟩ := (show ∃ p : P n, p ∈ A ∧ z ∈ p.val.1 from ⟨p, hp, zp⟩)
    have out : x ∉ outer (e n) j := fun hxj =>
      h (mem_iUnion₂.mpr ⟨⟨_, ⟨j, rfl⟩⟩, hA, hxj⟩)
    exact disjoint_left.mp (avoid j out) hz zin
  · intro x O op hx
    obtain ⟨i, j, hl, hr⟩ := base x O op hx
    obtain ⟨n, rfl⟩ := he i
    exact ⟨n, ⟨_, ⟨j, rfl⟩⟩, hl, hr⟩

end M1M3.IndexedCushionedPairBase
namespace M1M3.OpenParameterTrace

open Set Filter Topology

abbrev Param := ℕ → ℕ

theorem cylinder_in_open {O : Set Param} (ho : IsOpen O) {a : Param} (ha : a ∈ O) :
    ∃ n, PiNat.cylinder a n ⊆ O := by
  obtain ⟨_, ⟨v, n, rfl⟩, hav, hv⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open ha ho
  exact ⟨n, (PiNat.mem_cylinder_iff_eq.mp hav).symm ▸ hv⟩

def principalBox (h : Param) : Set Param := {t | ∀ i, t i ≤ h i}

theorem compact_principalBox (h : Param) : IsCompact (principalBox h) := by
  exact isCompact_pi_infinite fun i => (finite_Iic (h i)).isCompact

theorem all_compacts_bounded {K : Set Param} (hk : IsCompact K) :
    ∃ h, K ⊆ principalBox h := by
  classical
  have coord (i : ℕ) : ((fun t : Param => t i) '' K).Finite :=
    (hk.image (continuous_apply i)).finite_of_discrete
  choose h hh using fun i => (coord i).bddAbove
  exact ⟨h, fun t ht i => hh i ⟨t, ht, rfl⟩⟩

theorem bounded_prefix_in_open {V : Set Param} (vo : IsOpen V) {h : Param}
    (vh : principalBox h ⊆ V) : ∃ n, ∀ t : Param, (∀ i < n, t i ≤ h i) → t ∈ V := by
  classical
  let K := principalBox h
  choose n hn using fun x : K => cylinder_in_open vo (vh x.property)
  obtain ⟨F, hF⟩ := (compact_principalBox h).elim_nhds_subcover'
    (fun x hx => PiNat.cylinder x (n ⟨x, hx⟩))
    (fun x hx => (PiNat.isOpen_cylinder (fun _ => ℕ) x _).mem_nhds
      (PiNat.self_mem_cylinder x (n ⟨x, hx⟩)))
  let N := F.sup n
  refine ⟨N, fun t ht => ?_⟩
  let u : Param := fun i => if i < N then t i else 0
  have hu : u ∈ K := by
    intro i
    by_cases hi : i < N
    · simpa [u, hi] using ht i hi
    · simp [u, hi]
  obtain ⟨v, hv, huf⟩ := mem_iUnion₂.mp (hF hu)
  apply hn v
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  have hiN : i < N := hi.trans_le (Finset.le_sup hv)
  simpa [u, hiN] using PiNat.mem_cylinder_iff.mp huf i hi

theorem open_sections_of_compact_test {V : Set Param} (vo : IsOpen V) :
    IsOpen {h | principalBox h ⊆ V} := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).isOpen_iff.mpr
  intro h hh
  obtain ⟨n, hn⟩ := bounded_prefix_in_open vo hh
  refine ⟨PiNat.cylinder h n, ⟨h, n, rfl⟩, PiNat.self_mem_cylinder h n, ?_⟩
  intro b hb t ht
  exact hn t fun i hi => (ht i).trans_eq (PiNat.mem_cylinder_iff.mp hb i hi)

end M1M3.OpenParameterTrace

namespace M1M3.PolishCompactResolution

open Set Topology TopologicalSpace M1M3.OpenParameterTrace

variable {Y : Type*} [TopologicalSpace Y]

structure Resolution (Y : Type*) [TopologicalSpace Y] where

  K : Param → Set Y
  compact : ∀ h, IsCompact (K h)
  monotone : Monotone K
  cofinal : ∀ C : Set Y, IsCompact C → ∃ h, C ⊆ K h
  upper : ∀ V : Set Y, IsOpen V → IsOpen {h | K h ⊆ V}

noncomputable def ofHyperspaceMap (q : Param → NonemptyCompacts Y) (cq : Continuous q)
    (sq : Function.Surjective q) : Resolution Y where
  K h := ⋃ L ∈ q '' principalBox h, (L : Set Y)
  compact h := NonemptyCompacts.isCompact_biUnion_coe_of_isCompact
    ((compact_principalBox h).image cq)
  monotone := by
    intro a b hab
    apply biUnion_mono
    · exact image_mono (fun _ ht i => (ht i).trans (hab i))
    · intro _ _
      exact Subset.rfl
  cofinal C hc := by
    rcases C.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 0, empty_subset _⟩
    · obtain ⟨t, ht⟩ := sq ⟨⟨C, hc⟩, hn⟩
      refine ⟨t, ?_⟩
      intro y hy
      apply mem_iUnion₂.mpr
      exact ⟨⟨⟨C, hc⟩, hn⟩, ⟨t, (fun _ => le_rfl), ht⟩, hy⟩
  upper V vo := by
    let O := q ⁻¹' {L : NonemptyCompacts Y | (L : Set Y) ⊆ V}
    have ho : IsOpen O := (NonemptyCompacts.isOpen_subsets_of_isOpen vo).preimage cq
    have eq : {h | (⋃ L ∈ q '' principalBox h, (L : Set Y)) ⊆ V} =
        {h | principalBox h ⊆ O} := by
      ext h
      simp only [mem_ofPred_eq, iUnion₂_subset_iff]
      constructor
      · intro H t ht
        exact H (q t) ⟨t, ht, rfl⟩
      · rintro H L ⟨t, ht, rfl⟩
        exact H ht
    rw [eq]
    exact open_sections_of_compact_test ho

theorem exists_resolution [PolishSpace Y] [Nonempty Y] : Nonempty (Resolution Y) := by
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨q, cq, sq⟩ := exists_nat_nat_continuous_surjective_of_completeSpace (NonemptyCompacts Y)
  exact ⟨ofHyperspaceMap q cq sq⟩

end M1M3.PolishCompactResolution

namespace M1M3.CountableTopologyNetworks

open Set Topology TopologicalSpace

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

structure Network (X : Type*) [TopologicalSpace X] where

  sets : Set (Set X)
  countable : sets.Countable
  refine : ∀ {U : Set X}, IsOpen U → ∀ x ∈ U, ∃ A ∈ sets, x ∈ A ∧ A ⊆ U

theorem of_basis (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    Nonempty (Network X) :=
  ⟨⟨countableBasis X, countable_countableBasis X,
    fun op _ hx => (isBasis_countableBasis X).exists_subset_of_mem_open hx op⟩⟩

def restrict (N : Network X) (A : Set X) : Network A where
  sets := (fun B : Set X => (Subtype.val : A → X) ⁻¹' B) '' N.sets
  countable := N.countable.image _
  refine := by
    intro U hu x hx
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨B, hB, xb, bv⟩ := N.refine hV x.val hx
    exact ⟨_, ⟨B, hB, rfl⟩, xb, preimage_mono bv⟩

def map (N : Network X) (q : X → Z) (cq : Continuous q) (onto : Function.Surjective q) :
    Network Z where
  sets := (fun B : Set X => q '' B) '' N.sets
  countable := N.countable.image _
  refine := by
    intro U hu z hz
    obtain ⟨x, rfl⟩ := onto z
    obtain ⟨B, hB, xb, bv⟩ := N.refine (hu.preimage cq) x hz
    exact ⟨_, ⟨B, hB, rfl⟩, mem_image_of_mem _ xb, image_subset_iff.mpr bv⟩

theorem separable (N : Network X) : SeparableSpace X := by
  classical
  let B := {A : N.sets // A.val.Nonempty}
  have : Countable N.sets := N.countable.to_subtype
  let s (i : B) : X := i.property.choose
  refine ⟨⟨range s, countable_range _, dense_iff_inter_open.mpr ?_⟩⟩
  intro U op hu
  obtain ⟨x, hx⟩ := hu
  obtain ⟨V, hV, xv, vu⟩ := N.refine op x hx
  let i : B := ⟨⟨V, hV⟩, x, xv⟩
  exact ⟨s i, vu i.property.choose_spec, mem_range_self i⟩

theorem subcover (N : Network X) (A : Set X) (V : A → Set X)
    (op : ∀ x, IsOpen (V x)) (mem : ∀ x : A, x.val ∈ V x) :
    ∃ S : Set A, S.Countable ∧ ∀ x : A, ∃ a ∈ S, x.val ∈ V a := by
  classical
  have : Countable N.sets := N.countable.to_subtype
  let B := {i : N.sets // ∃ a : A, i.val ⊆ V a}
  let s (i : B) : A := i.property.choose
  refine ⟨range s, countable_range _, fun x => ?_⟩
  obtain ⟨D, hD, xd, dv⟩ := N.refine (op x) x.val (mem x)
  let i : B := ⟨⟨D, hD⟩, x, dv⟩
  exact ⟨s i, mem_range_self i, i.property.choose_spec xd⟩

theorem layer_tests (N : Network X) (q : X → Z) (cq : Continuous q) (M : Set Z)
    [MetrizableSpace M] :
    ∃ D : Set (Set X), D.Countable ∧ (∀ W ∈ D, IsOpen W) ∧
      ∀ V : Set Z, IsOpen V → ∀ x, q x ∈ M → q x ∈ V →
        ∃ W ∈ D, x ∈ W ∧ ∀ y ∈ W, q y ∈ M → q y ∈ V := by
  classical
  let F := q ⁻¹' M
  let := TopologicalSpace.metrizableSpaceMetric M
  let h : F → M := fun x => ⟨q x.val, x.property⟩
  have ch : Continuous h := (cq.comp continuous_subtype_val).subtype_mk _
  let r : F → range h := rangeFactorization h
  have cr : Continuous r := ch.subtype_mk _
  let L := map (restrict N F) r cr Set.rangeFactorization_surjective
  have : SeparableSpace (range h) := separable L
  have test (B : countableBasis (range h)) : ∃ W : Set X, IsOpen W ∧
      (Subtype.val : F → X) ⁻¹' W = r ⁻¹' B.val :=
    isOpen_induced_iff.mp ((isOpen_of_mem_countableBasis B.property).preimage cr)
  choose W wo we using test
  refine ⟨range W, countable_range _, forall_mem_range.mpr wo, ?_⟩
  intro V vopen x xm xv
  let a : F := ⟨x, xm⟩
  let T : Set (range h) := (fun z : range h => z.val.val) ⁻¹' V
  have ot : IsOpen T := vopen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨B, hB, ab, bt⟩ := (isBasis_countableBasis (range h)).exists_subset_of_mem_open
    (show r a ∈ T from xv) ot
  let b : countableBasis (range h) := ⟨B, hB⟩
  have aw : a ∈ (Subtype.val : F → X) ⁻¹' W b := (we b).symm ▸ ab
  refine ⟨W b, mem_range_self b, aw, fun y yw ym => ?_⟩
  let v : F := ⟨y, ym⟩
  have vw : v ∈ (Subtype.val : F → X) ⁻¹' W b := yw
  rw [we b] at vw
  exact bt vw

end M1M3.CountableTopologyNetworks

namespace M1M3.CompactOpenPairTests

open Set Filter Topology

variable {Y E : Type*} [TopologicalSpace Y] [MetricSpace E]

abbrev Pair (Y E : Type*) [TopologicalSpace Y] [TopologicalSpace E] :=
  C(Y, E) × C(Y, E)

def near (f : C(Y, E)) (K : Set Y) (a : ℝ) : Set C(Y, E) :=
  {g | ∀ y ∈ K, dist (g y) (f y) < a}

def pairNear (K : Set Y) (a : ℝ) : Set (Pair Y E) :=
  {p | ∀ y ∈ K, dist (p.1 y) (p.2 y) < a}

theorem isOpen_pairNear {K : Set Y} (hk : IsCompact K) (a : ℝ) :
    IsOpen (pairNear K a : Set (Pair Y E)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let eval₁ : Pair Y E × K → E := fun t => t.1.1 t.2.val
  let eval₂ : Pair Y E × K → E := fun t => t.1.2 t.2.val
  have ce₁ : Continuous eval₁ :=
    continuous_eval.comp (((ContinuousMap.continuous_restrict K).comp
      (continuous_fst.comp continuous_fst)).prodMk continuous_snd :
      Continuous (fun t : Pair Y E × K => (t.1.1.restrict K, t.2)))
  have ce₂ : Continuous eval₂ :=
    continuous_eval.comp (((ContinuousMap.continuous_restrict K).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd :
      Continuous (fun t : Pair Y E × K => (t.1.2.restrict K, t.2)))
  let B : Set (Pair Y E × K) := {t | a ≤ dist (eval₁ t) (eval₂ t)}
  have closed : IsClosed (Prod.fst '' B) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const (ce₁.dist ce₂))
  have formula : pairNear K a = (Prod.fst '' B)ᶜ := by
    ext p
    constructor
    · rintro hp ⟨⟨q, y⟩, hb, rfl⟩
      exact (not_le.mpr (hp y.val y.property)) hb
    · intro hp y hy
      by_contra! bad
      exact hp ⟨(p, ⟨y, hy⟩), bad, rfl⟩
  rw [formula]
  exact closed.isOpen_compl

theorem isOpen_near (f : C(Y, E)) {K : Set Y} (hk : IsCompact K) (a : ℝ) :
    IsOpen (near f K a) :=
  (isOpen_pairNear (E := E) hk a).preimage
    (continuous_id.prodMk (continuous_const (y := f)))

theorem neighborhood_basis (f : C(Y, E)) :
    (𝓝 f).HasBasis (fun p : Set Y × ℕ => IsCompact p.1 ∧ True)
      (fun p => near f p.1 ((1/2 : ℝ)^p.2)) :=
  nhds_basis_uniformity ((Metric.uniformity_basis_dist_pow
    (α := E) (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).compactConvergenceUniformity)

end M1M3.CompactOpenPairTests

namespace M1M3.CompactTestNetworks

open Set Filter Topology TopologicalSpace Metric
open M1M3.CountableTopologyNetworks M1M3.CompactOpenPairTests

theorem compact_open_network {Y E : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MetricSpace E] [SecondCountableTopology E] : Nonempty (Network C(Y, E)) := by
  classical
  let J := countableBasis Y × countableBasis E
  let region (a : J) := {g : C(Y, E) | MapsTo g a.1.val a.2.val}
  let net (T : Finset J) := ⋂ a ∈ T, region a
  refine ⟨⟨range net, countable_range _, ?_⟩⟩
  intro U ou f fu
  obtain ⟨⟨K, n⟩, ⟨hk, _⟩, nin⟩ := (neighborhood_basis f).mem_iff.mp (ou.mem_nhds fu)
  let r := (1/2 : ℝ)^n
  have rp : 0 < r := by dsimp [r]; positivity
  have localTest (y : K) : ∃ a : J, y.val ∈ a.1.val ∧ f ∈ region a ∧
      a.2.val ⊆ ball (f y.val) (r/2) := by
    obtain ⟨V, hV, fv, small⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open
      (mem_ball_self (half_pos rp) : f y.val ∈ ball (f y.val) (r/2)) isOpen_ball
    obtain ⟨A, hA, ya, atv⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
      (show y.val ∈ f ⁻¹' V from fv) ((isOpen_of_mem_countableBasis hV).preimage f.continuous)
    exact ⟨(⟨A, hA⟩, ⟨V, hV⟩), ya, atv, small⟩
  choose a ya fa small using localTest
  obtain ⟨D, cover⟩ := hk.elim_finite_subcover (fun y : K => (a y).1.val)
    (fun y => isOpen_of_mem_countableBasis (a y).1.property)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, ya ⟨z, hz⟩⟩)
  let T := D.image a
  have fnet : f ∈ net T := by
    refine mem_iInter₂.mpr (fun b hb => ?_)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    exact fa y
  refine ⟨net T, mem_range_self T, fnet, fun g hg => nin ?_⟩
  intro z hz
  obtain ⟨y, dy, zy⟩ := mem_iUnion₂.mp (cover hz)
  have ga : g ∈ region (a y) := mem_iInter₂.mp hg (a y) (Finset.mem_image_of_mem a dy)
  have dz := mem_ball.mp (small y (ga zy))
  have df := mem_ball.mp (small y (fa y zy))
  have tri := dist_triangle (g z) (f y.val) (f z)
  rw [dist_comm (f y.val) (f z)] at tri
  change dist (g z) (f z) < r
  linarith

variable {X Y E : Type*} [TopologicalSpace X]

def Saturated (read : X → Y → E) (K : Set Y) (V : Set X) : Prop :=
  ∀ f ∈ V, ∀ g, EqOn (read f) (read g) K → g ∈ V

def HasTestBasis (read : X → Y → E) (B : Set (Set Y)) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ f ∈ U, ∃ K ∈ B,
    ∃ V : Set X, IsOpen V ∧ f ∈ V ∧ V ⊆ U ∧ Saturated read K V

theorem countable_support (N : Network X) (read : X → Y → E) (B : Set (Set Y))
    (empty : ∅ ∈ B) (join : ∀ K ∈ B, ∀ L ∈ B, K ∪ L ∈ B)
    (base : HasTestBasis read B) (D : Set (Set X)) (count : D.Countable)
    (openD : ∀ W ∈ D, IsOpen W) :
    ∃ K : ℕ → Set Y, Monotone K ∧ (∀ n, K n ∈ B) ∧
      ∀ W ∈ D, ∀ f ∈ W, ∃ n, ∀ g, EqOn (read f) (read g) (K n) → g ∈ W := by
  classical
  have : Countable D := count.to_subtype
  choose k kB v vo fv vw sat using
    fun (W : D) (f : W.val) => base W.val (openD W W.property) f.val f.property
  choose S cs cover using fun W : D => subcover N W.val (v W) (vo W) (fv W)
  let family : Set (Set Y) := insert ∅ (⋃ W : D, k W '' S W)
  have cf : family.Countable := (countable_iUnion fun W : D => (cs W).image _).insert _
  obtain ⟨d, hd⟩ := cf.exists_eq_range (insert_nonempty _ _)
  have db (i : ℕ) : d i ∈ B := by
    have hf : d i ∈ family := hd.symm ▸ mem_range_self i
    obtain h | h := mem_insert_iff.mp hf
    · exact h.symm ▸ empty
    · obtain ⟨W, f, _, eq⟩ := mem_iUnion.mp h
      exact eq ▸ kB W f
  refine ⟨accumulate d, monotone_accumulate, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simpa using db 0
    | succ n ih => rw [accumulate_succ]; exact join _ ih _ (db _)
  · intro W wh f fh
    let w : D := ⟨W, wh⟩
    obtain ⟨a, sa, fv₁⟩ := cover w ⟨f, fh⟩
    have member : k w a ∈ family :=
      Or.inr (mem_iUnion.mpr ⟨w, mem_image_of_mem _ sa⟩)
    obtain ⟨i, ei⟩ : k w a ∈ range d := hd ▸ member
    refine ⟨i, fun g eq => vw w a (sat w a f fv₁ g (eq.mono ?_))⟩
    rw [← ei]
    exact subset_accumulate

theorem actual_compact_tests {Y E : Type*} [TopologicalSpace Y] [MetricSpace E] :
    HasTestBasis (fun f : C(Y, E) => (f : Y → E)) {K | IsCompact K} := by
  intro U ou f fu
  obtain ⟨⟨K, n⟩, ⟨hk, _⟩, sub⟩ := (neighborhood_basis f).mem_iff.mp (ou.mem_nhds fu)
  let r := (1/2 : ℝ)^n
  refine ⟨K, hk, near f K r, isOpen_near f hk r, ?_, sub, ?_⟩
  · intro x _
    simp only [dist_self]
    dsimp [r]; positivity
  · intro a ha g eq y hy
    rw [← show a y = g y from eq hy]
    exact ha y hy

end M1M3.CompactTestNetworks

namespace M1M3.MetricGuardFusion

open Set Filter Topology Metric

variable {X : Type*} [MetricSpace X]

structure Guards (X : Type*) [TopologicalSpace X] where

  rel : ℕ → X → X → Prop
  refl : ∀ n x, rel n x x
  trans : ∀ n {x y z}, rel n x y → rel n y z → rel n x z
  shrink : ∀ {i j}, i ≤ j → ∀ {x y}, rel j x y → rel i x y
  closed : ∀ n x, IsClosed {y | rel n x y}

theorem open_radius {U : Set X} (op : IsOpen U) :
    ∃ a : X → ℝ, Continuous a ∧ (∀ x ∈ U, 0 < a x) ∧
      ∀ x ∈ U, ∀ y, dist x y < a x → y ∈ U := by
  by_cases ne : Uᶜ.Nonempty
  · refine ⟨fun x => infDist x Uᶜ, continuous_infDist_pt _, ?_, ?_⟩
    · intro x hx
      exact (op.isClosed_compl.notMem_iff_infDist_pos ne).mp (by simpa using hx)
    · intro x _ y h
      by_contra bad
      exact (not_lt_of_ge (infDist_le_dist_of_mem (show y ∈ Uᶜ from bad))) h
  · have all : U = univ := by simpa using Set.not_nonempty_iff_eq_empty.mp ne
    subst U
    exact ⟨fun _ => 1, continuous_const, fun _ _ => zero_lt_one, fun _ _ _ _ => trivial⟩

theorem growth_limit [CompleteSpace X] (x : ℕ → X) (v : X → ℝ)
    (upper : ∀ n, v (x n) ≤ 1)
    (step : ∀ n, dist (x n) (x (n + 1)) ≤ v (x (n + 1)) - v (x n)) :
    ∃ p, Tendsto x atTop (𝓝 p) := by
  have mono : Monotone (fun n => v (x n)) := monotone_nat_of_le_succ fun n => by
    linarith [step n, show 0 ≤ dist (x n) (x (n + 1)) from dist_nonneg]
  have bound : BddAbove (range (fun n => v (x n))) := ⟨1, by simpa [upperBounds] using upper⟩
  have realC := (tendsto_atTop_ciSup mono bound).cauchySeq
  have long (n m : ℕ) (hn : n ≤ m) : dist (x n) (x m) ≤ v (x m) - v (x n) := by
    induction m, hn using Nat.le_induction with
    | base => simp
    | succ k _ ih => linarith [dist_triangle (x n) (x k) (x (k+1)), step k]
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff'] at realC ⊢
  intro ε he
  obtain ⟨N, hN⟩ := realC ε he
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mono hn))] at h
  rw [dist_comm]
  exact lt_of_le_of_lt (long N n hn) h

theorem reach_top [CompleteSpace X] (G : Guards X) (v : X → ℝ) (cv : Continuous v)
    (upper : ∀ x, v x ≤ 1) (U : Set X) (op : IsOpen U) (inh : U.Nonempty)
    (O : ℕ → Set X) (inter : U = ⋂ n, O n)
    (localGuard : ∀ n x, x ∈ U → ∃ j, ∀ y, G.rel j x y → y ∈ O n)
    (raise : ∀ x j h, 0 ≤ h → h ≤ 1 - v x →
      ∃ y, G.rel j x y ∧ dist x y ≤ h ∧ v y = v x + h) :
    ∃ y ∈ U, v y = 1 := by
  classical
  obtain ⟨a, ca, pos, safe⟩ := open_radius op
  let inc (x : X) := min (1-v x) (a x/2)
  have nonneg (x : U) : 0 ≤ inc x := le_min (sub_nonneg.mpr (upper x))
    (by linarith [pos x x.property])
  choose idx hit using fun n (x : U) => localGuard n x x.property
  have next (n : ℕ) (s : U × ℕ) : ∃ y : U, G.rel (max s.2 (idx n s.1)) s.1 y ∧
      dist (s.1 : X) y ≤ inc s.1 ∧ v y = v s.1 + inc s.1 := by
    obtain ⟨y, hy, dy, vy⟩ := raise s.1 (max s.2 (idx n s.1))
      (inc s.1) (nonneg s.1) (min_le_left _ _)
    have small : inc s.1 < a s.1 := lt_of_le_of_lt (min_le_right _ _)
      (by linarith [pos s.1 s.1.property])
    exact ⟨⟨y, safe s.1 s.1.property y (lt_of_le_of_lt dy small)⟩, hy, dy, vy⟩
  choose move hm dm vm using next
  let s : ℕ → U × ℕ := Nat.rec (⟨inh.choose, inh.choose_spec⟩, 0)
    (fun n st => (move n st, max st.2 (idx n st.1)))
  let x (n : ℕ) : X := (s n).1
  let k (n : ℕ) : ℕ := (s n).2
  have km : Monotone k := monotone_nat_of_le_succ fun _ => le_max_left _ _
  have consec (n : ℕ) : G.rel (k (n + 1)) (x n) (x (n + 1)) := hm n (s n)
  have dv (n : ℕ) : v (x (n + 1)) = v (x n) + inc (x n) := vm n (s n)
  have ds (n : ℕ) : dist (x n) (x (n + 1)) ≤ inc (x n) := dm n (s n)
  obtain ⟨p, lim⟩ := growth_limit x v (fun n => upper (x n)) (fun n => by
    rw [dv]; simpa using ds n)
  have holds (n m : ℕ) (hmn : n + 1 ≤ m) : G.rel (k (n + 1)) (x n) (x m) := by
    induction m, hmn using Nat.le_induction with
    | base => exact consec n
    | succ j hj ih => exact G.trans _ ih (G.shrink (km (show n + 1 ≤ j+1 by omega)) (consec j))
  have pu : p ∈ U := by
    rw [inter, mem_iInter]
    intro n
    apply hit n (s n).1 p
    apply G.shrink (le_max_right (k n) (idx n (s n).1))
    exact (G.closed (k (n + 1)) (x n)).mem_of_tendsto lim
      (eventually_atTop.mpr ⟨n + 1, fun m h => holds n m h⟩)
  have ci : Continuous inc := (continuous_const.sub cv).min (ca.div_const 2)
  have lhs := (cv.tendsto p).comp (lim.comp (tendsto_add_atTop_nat 1))
  have rhs := ((cv.tendsto p).comp lim).add ((ci.tendsto p).comp lim)
  have eq : v p = v p + inc p := tendsto_nhds_unique lhs (rhs.congr fun n => (dv n).symm)
  have iz : inc p = 0 := by linarith
  refine ⟨p, pu, le_antisymm (upper p) (le_of_not_gt ?_)⟩
  intro lo
  have hp : 0 < inc p := lt_min (sub_pos.mpr lo) (by linarith [pos p pu])
  linarith

end M1M3.MetricGuardFusion

namespace M1M3.OmittedFunctionValue

open Set Topology BoundedContinuousFunction M1M3.MetricGuardFusion
open scoped unitInterval

variable {Y : Type*} [TopologicalSpace Y]

abbrev Maps (Y : Type*) [TopologicalSpace Y] := Y →ᵇ I

def guards (K : ℕ → Set Y) (mono : Monotone K) : Guards (Maps Y) where
  rel j f g := EqOn f g (K j)
  refl _ _ := fun _ _ => rfl
  trans := by intro n x y z h h'; exact h.trans h'
  shrink := by intro i j hij x y h; exact h.mono (mono hij)
  closed n f := by
    have eq : {g : Maps Y | EqOn f g (K n)} =
        ⋂ y : K n, {g : Maps Y | f y = g y} := by ext g; simp [EqOn]
    rw [eq]
    exact isClosed_iInter fun y => isClosed_eq continuous_const (continuous_eval_const y.val)

theorem raise_at [CompletelyRegularSpace Y] (p : Y) {K : Set Y}
    (hk : IsClosed K) (away : p ∉ K) (f : Maps Y) (h : ℝ) (lo : 0 ≤ h)
    (hi : h ≤ 1 - (f p : ℝ)) :
    ∃ g : Maps Y, EqOn f g K ∧ dist f g ≤ h ∧ (g p : ℝ) = (f p : ℝ) + h := by
  obtain ⟨b, cb, bp, bk⟩ := CompletelyRegularSpace.completely_regular p K hk away
  let w (y : Y) : ℝ := min 1 ((f y : ℝ) + h*(1-(b y : ℝ)))
  have lower (y : Y) : (f y : ℝ) ≤ w y := le_min (f y).property.2
    (le_add_of_nonneg_right (mul_nonneg lo (sub_nonneg.mpr (b y).property.2)))
  have cw : Continuous w := continuous_const.min ((continuous_subtype_val.comp f.continuous).add
    (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp cb))))
  let g₀ : C(Y, I) := ⟨fun y => ⟨w y, ((f y).property.1.trans (lower y)), min_le_left _ _⟩,
    cw.subtype_mk _⟩
  have wz (y : Y) : 0 ≤ w y := (f y).property.1.trans (lower y)
  have wo (y : Y) : w y ≤ 1 := min_le_left _ _
  let g : Maps Y := mkOfBound g₀ 1 (fun x y => by
    change |w x - w y| ≤ 1
    exact abs_le.mpr ⟨by linarith [wz x, wo y], by linarith [wz y, wo x]⟩)
  refine ⟨g, ?_, (BoundedContinuousFunction.dist_le lo).mpr (fun y => ?_), ?_⟩
  · intro y hy
    apply Subtype.ext
    change (f y : ℝ) = min 1 ((f y : ℝ) + h*(1-(b y : ℝ)))
    have by1 : b y = 1 := bk hy
    simp [by1, min_eq_right (f y).property.2]
  · change |(f y : ℝ) - w y| ≤ h
    rw [abs_of_nonpos (sub_nonpos.mpr (lower y))]
    have upper : w y ≤ (f y : ℝ) + h * (1 - (b y : ℝ)) := min_le_right _ _
    nlinarith [mul_nonneg lo (b y).property.1]
  · change min 1 ((f p : ℝ) + h*(1-(b p : ℝ))) = (f p : ℝ) + h
    simp [bp, min_eq_right (show (f p : ℝ)+h ≤ 1 by linarith)]

theorem reach_one [CompletelyRegularSpace Y] (p : Y) (K : ℕ → Set Y)
    (mono : Monotone K) (closed : ∀ j, IsClosed (K j)) (miss : ∀ j, p ∉ K j)
    (U : Set (Maps Y)) (op : IsOpen U) (inh : U.Nonempty) (O : ℕ → Set (Maps Y))
    (inter : U = ⋂ n, O n)
    (controls : ∀ n f, f ∈ U → ∃ j, ∀ g : Maps Y, EqOn f g (K j) → g ∈ O n) :
    ∃ g ∈ U, (g p : ℝ) = 1 :=
  reach_top (guards K mono) (fun f : Maps Y => (f p : ℝ))
    (continuous_subtype_val.comp (continuous_eval_const p)) (fun f => (f p).property.2)
    U op inh O inter controls (fun x j h lo hi => raise_at p (closed j) (miss j) x h lo hi)

end M1M3.OmittedFunctionValue

namespace M1M3.LayeredCoordinateBases

open Set Topology TopologicalSpace
open M1M3.CountableTopologyNetworks

variable {X : Type*} [TopologicalSpace X]

theorem countable_layer_base (N : Network X) (Z : ℕ → Type*) [∀ i, TopologicalSpace (Z i)]
    (q : X → ∀ i, Z i) (ind : IsInducing q) (M : (i : ℕ) → ℕ → Set (Z i))
    (closed : ∀ i j, IsClosed (M i j)) (metric : ∀ i j, MetrizableSpace (M i j))
    (cover : ∀ i z, ∃ j, z ∈ M i j) :
    ∃ D : Set (Set X), D.Countable ∧ (∀ W ∈ D, IsOpen W) ∧
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∃ O : ℕ → Set X, V = ⋂ j, O j ∧
          ∀ j y, y ∈ V → ∃ W ∈ D, y ∈ W ∧ W ⊆ O j := by
  classical
  let h (i : ℕ) (x : X) := q x i
  have ch (i : ℕ) : Continuous (h i) := (continuous_apply i).comp ind.continuous
  let F (i j : ℕ) := h i ⁻¹' M i j
  have tests (i j : ℕ) := @layer_tests _ _ _ _ N (h i) (ch i) (M i j) (metric i j)
  choose B countB openB useB using tests
  let D : Set (Set X) := insert univ ((⋃ i, ⋃ j, B i j) ∪ (⋃ i, range (fun j => (F i j)ᶜ)))
  have addB {i j : ℕ} {W : Set X} (hw : W ∈ B i j) : W ∈ D :=
    Or.inr (Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hw⟩⟩))
  have addF (i j : ℕ) : (F i j)ᶜ ∈ D :=
    Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_range_self j⟩))
  refine ⟨D, ((countable_iUnion fun i => countable_iUnion (countB i)).union
    (countable_iUnion fun _ => countable_range _)).insert _, ?_, ?_⟩
  · intro W hw
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact isOpen_univ
    rcases hw with hw | hw
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact openB i j _ hj
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      obtain ⟨j, rfl⟩ := hi
      exact ((closed i j).preimage (ch i)).isOpen_compl
  · intro U ou x hx
    obtain ⟨W, ow, rfl⟩ := ind.isOpen_iff.mp ou
    obtain ⟨t, v, hv, sub⟩ := isOpen_pi_iff.mp ow (q x) hx
    let V := q ⁻¹' (t : Set ℕ).pi v
    have oV : IsOpen V :=
      (isOpen_set_pi t.finite_toSet (fun i hi => (hv i hi).1)).preimage ind.continuous
    have inV : x ∈ V := fun i hi => (hv i hi).2
    let P (i j : ℕ) : Set X := if i ∈ t then (F i j)ᶜ ∪ h i ⁻¹' v i else univ
    let O (n : ℕ) := P n.unpair.1 n.unpair.2
    refine ⟨V, oV, inV, preimage_mono sub, O, ?_, ?_⟩
    · ext y
      rw [mem_iInter]
      constructor
      · intro hy n
        change y ∈ P n.unpair.1 n.unpair.2
        by_cases hi : n.unpair.1 ∈ t
        · simp only [P, ite_eq_left hi]
          exact Or.inr (hy _ hi)
        · simp [P, hi]
      · intro hy i hi
        obtain ⟨j, yj⟩ := cover i (h i y)
        have eq : O (Nat.pair i j) = (F i j)ᶜ ∪ h i ⁻¹' v i := by
          change P (Nat.unpair (Nat.pair i j)).1 (Nat.unpair (Nat.pair i j)).2 = _
          rw [Nat.unpair_pair]
          exact ite_eq_left (show i ∈ t from hi)
        have g : y ∈ (F i j)ᶜ ∪ h i ⁻¹' v i := eq ▸ hy (Nat.pair i j)
        exact g.resolve_left (fun hn => hn yj)
    · intro n y hy
      let i := n.unpair.1
      let j := n.unpair.2
      change ∃ A ∈ D, y ∈ A ∧ A ⊆ P i j
      by_cases hi : i ∈ t
      · simp only [P, ite_eq_left hi]
        by_cases ym : h i y ∈ M i j
        · obtain ⟨A, ab, ya, inside⟩ := useB i j (v i) (hv i hi).1 y ym (hy i hi)
          refine ⟨A, addB ab, ya, fun z za => ?_⟩
          by_cases zm : h i z ∈ M i j
          · exact Or.inr (inside z za zm)
          · exact Or.inl zm
        · exact ⟨_, addF i j, ym, subset_union_left⟩
      · exact ⟨univ, mem_insert _ _, trivial, by simp [P, hi]⟩

end M1M3.LayeredCoordinateBases

namespace M1M3.NagamiCompactTestObstruction

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped unitInterval
open M1M3.CountableTopologyNetworks M1M3.CompactTestNetworks
open M1M3.OmittedFunctionValue M1M3.LayeredCoordinateBases

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem necessary_coverage [CompletelyRegularSpace Y] (N : Network X) (read : X → Y → ℝ)
    (ev : ∀ p, Continuous fun x => read x p) (lift : Maps Y → X) (clift : Continuous lift)
    (back : ∀ f y, read (lift f) y = (f y : ℝ)) (B : Set (Set Y))
    (empty : ∅ ∈ B) (join : ∀ K ∈ B, ∀ L ∈ B, K ∪ L ∈ B)
    (closedB : ∀ K ∈ B, IsClosed K) (base : HasTestBasis read B)
    (Z : ℕ → Type*) [∀ i, TopologicalSpace (Z i)] (q : X → ∀ i, Z i) (ind : IsInducing q)
    (M : (i : ℕ) → ℕ → Set (Z i)) (closed : ∀ i j, IsClosed (M i j))
    (metric : ∀ i j, MetrizableSpace (M i j)) (cover : ∀ i z, ∃ j, z ∈ M i j) :
    ∃ K : ℕ → Set Y, (∀ n, K n ∈ B) ∧ ∀ p, ∃ n, p ∈ K n := by
  classical
  obtain ⟨D, cd, od, localBase⟩ := countable_layer_base N Z q ind M closed metric cover
  obtain ⟨K, mono, inB, test⟩ := countable_support N read B empty join base D cd od
  refine ⟨K, inB, fun p => ?_⟩
  by_contra! miss
  let A := {x : X | read x p < (1/2 : ℝ)}
  have oa : IsOpen A := isOpen_lt (ev p) continuous_const
  let z : Maps Y := BoundedContinuousFunction.const Y (0 : I)
  have za : lift z ∈ A := by change read (lift z) p < 1/2; rw [back]; norm_num [z]
  obtain ⟨V, ov, zv, va, O, inter, guard⟩ := localBase A oa (lift z) za
  have pull : lift ⁻¹' V = ⋂ n, lift ⁻¹' O n := by rw [inter, preimage_iInter]
  obtain ⟨f, fv, one⟩ := reach_one p K mono (fun n => closedB _ (inB n)) miss
    (lift ⁻¹' V) (ov.preimage clift) ⟨z, zv⟩ (fun n => lift ⁻¹' O n) pull (by
      intro n f vf
      obtain ⟨W, wd, fw, wo⟩ := guard n (lift f) vf
      obtain ⟨j, good⟩ := test W wd (lift f) fw
      refine ⟨j, fun g eq => wo (good (lift g) ?_)⟩
      intro y hy
      rw [back, back, show f y = g y from eq hy])
  have lt : read (lift f) p < 1/2 := va fv
  rw [back, one] at lt
  norm_num at lt

def forget (f : Maps Y) : C(Y, ℝ) :=
  ⟨fun y => (f y : ℝ), continuous_subtype_val.comp f.continuous⟩

theorem continuous_forget : Continuous (forget : Maps Y → C(Y, ℝ)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_subtype_val.comp continuous_eval)

theorem compact_open_domain [T2Space Y] [CompletelyRegularSpace Y] [SecondCountableTopology Y]
    (Z : ℕ → Type*) [∀ i, TopologicalSpace (Z i)] (q : C(Y, ℝ) → ∀ i, Z i) (ind : IsInducing q)
    (M : (i : ℕ) → ℕ → Set (Z i)) (closed : ∀ i j, IsClosed (M i j))
    (metric : ∀ i j, MetrizableSpace (M i j)) (cover : ∀ i z, ∃ j, z ∈ M i j) :
    SigmaCompactSpace Y := by
  obtain ⟨N⟩ := compact_open_network (Y := Y) (E := ℝ)
  obtain ⟨K, hk, all⟩ := necessary_coverage N (fun f : C(Y, ℝ) => (f : Y → ℝ))
    (fun p => continuous_eval_const p) forget continuous_forget (fun _ _ => rfl)
    {K | IsCompact K} isCompact_empty (fun _ ha _ hb => ha.union hb)
    (fun _ hc => hc.isClosed) actual_compact_tests Z q ind M closed metric cover
  exact ⟨K, hk, iUnion_eq_univ_iff.mpr all⟩

theorem baire_not_sigma_compact : ¬SigmaCompactSpace (ℕ → ℕ) := by
  intro sc
  obtain ⟨K, hk, uk⟩ := sc.isSigmaCompact_univ
  choose b hb using fun n => M1M3.OpenParameterTrace.all_compacts_bounded (hk n)
  let g (i : ℕ) := b i i + 1
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp uk g
  have no := hb n hn n
  exact Nat.not_succ_le_self _ no

theorem baire_function_not_layered (Z : ℕ → Type*) [∀ i, TopologicalSpace (Z i)]
    (q : C(ℕ → ℕ, ℝ) → ∀ i, Z i) (M : (i : ℕ) → ℕ → Set (Z i))
    (closed : ∀ i j, IsClosed (M i j)) (metric : ∀ i j, MetrizableSpace (M i j))
    (cover : ∀ i z, ∃ j, z ∈ M i j) : ¬IsInducing q :=
  fun ind => baire_not_sigma_compact (compact_open_domain Z q ind M closed metric cover)

end M1M3.NagamiCompactTestObstruction

section

open Set M1M3.OpenParameterTrace

private def escapes (A B : Set Param) (n : ℕ) (p : Param) : Prop :=
  ∀ s : Finset Param, ∃ a ∈ A, Monotone a ∧ (∀ i < n, a i = p i) ∧
    ∀ b ∈ s, b ∈ B → ¬ b ≤ a

private theorem longer {A B : Set Param}
    (hit : ∀ a ∈ A, ∃ b ∈ B, b ≤ a ∧ ∃ k : ℕ, ∀ i ≥ k, b i = 0)
    {n : ℕ} {p : Param} (h : escapes A B n p) :
    ∃ r : Param, escapes A B (n + 1) r ∧ ∀ i < n, r i = p i := by
  classical
  obtain ⟨a, ha, _, pa, _⟩ := h ∅
  obtain ⟨b, hb, ba, k, bk⟩ := hit a ha
  let m := (Finset.range k).sup b
  let r (j : Fin m) : Param := fun i => if i = n then j.val else p i
  by_contra hn
  have fail (j : Fin m) : ¬escapes A B (n + 1) (r j) :=
    fun hr => hn ⟨r j, hr, fun i hi => ite_eq_right (ne_of_lt hi)⟩
  unfold escapes at fail
  push Not at fail
  choose s hs using fail
  obtain ⟨c, hc, mc, cp, miss⟩ := h (insert b (Finset.univ.biUnion s))
  have cn : c n < m := by
    by_contra! hm
    apply miss b (Finset.mem_insert_self ..) hb
    intro i
    by_cases hi : i < n
    · rw [cp i hi, ← pa i hi]
      exact ba i
    apply le_trans _ (mc (le_of_not_gt hi))
    apply le_trans _ hm
    by_cases hi' : i < k
    · exact Finset.le_sup (f := b) (Finset.mem_range.mpr hi')
    · rw [bk i (le_of_not_gt hi')]
      exact Nat.zero_le _
  let j : Fin m := ⟨c n, cn⟩
  have agree : ∀ i < n + 1, c i = r j i := by
    intro i hi
    by_cases e : i = n
    · subst i
      simp [r, j]
    · simpa [r, e] using cp i (by omega)
  obtain ⟨v, vs, vb, vc⟩ := hs j c hc mc agree
  exact miss v (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, vs⟩)) vb vc

theorem finite_monotone_tests (A B : Set Param) (closed : IsClosed A)
    (hit : ∀ a ∈ A, ∃ b ∈ B, b ≤ a ∧ ∃ k : ℕ, ∀ i ≥ k, b i = 0) :
    ∃ s : Finset Param, ∀ a ∈ A, Monotone a → ∃ b ∈ s, b ∈ B ∧ b ≤ a := by
  classical
  by_contra! h
  have start : escapes A B 0 (fun _ => 0) := by
    intro s
    obtain ⟨a, ha, ma, miss⟩ := h s
    exact ⟨a, ha, ma, by simp, miss⟩
  let State (n : ℕ) := {p : Param // escapes A B n p}
  have step (n : ℕ) (x : State n) :
      ∃ y : State (n + 1), ∀ i < n, y.val i = x.val i := by
    obtain ⟨r, hr, e⟩ := longer hit x.property
    exact ⟨⟨r, hr⟩, e⟩
  choose nextP ag using step
  let seq : ∀ n, State n := Nat.rec ⟨_, start⟩ nextP
  let p : Param := fun i => (seq (i+1)).val i
  have stable (i n : ℕ) (hi : i < n) : (seq n).val i = p i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hi ih => exact (ag n (seq n) i hi).trans ih
  have pa : p ∈ A := by
    by_contra hn
    obtain ⟨n, hn'⟩ := cylinder_in_open closed.isOpen_compl hn
    obtain ⟨a, ha, _, e, _⟩ := (seq n).property ∅
    exact hn' (PiNat.mem_cylinder_iff.mpr (fun i hi => (e i hi).trans (stable i n hi))) ha
  obtain ⟨b, hb, bp, k, bk⟩ := hit p pa
  obtain ⟨a, _, _, e, miss⟩ := (seq k).property {b}
  apply miss b (Finset.mem_singleton_self _) hb
  intro i
  by_cases hi : i < k
  · rw [e i hi, stable i k hi]
    exact bp i
  · rw [bk i (le_of_not_gt hi)]
    exact Nat.zero_le _

end

section

open Set Filter Topology TopologicalSpace M1M3
open OpenParameterTrace PolishCompactResolution CompactOpenPairTests
open CountableTopologyNetworks CompactTestNetworks

variable {Y E : Type} [TopologicalSpace Y] [MetricSpace E]

private theorem guard_tests {Y : Type} [MetricSpace Y]
    (q : Param → NonemptyCompacts Y) (cq : Continuous q) (sq : Function.Surjective q)
    (f g : C(Y, E)) (r : ℝ) (rp : 0 < r) :
    let R := ofHyperspaceMap q cq sq
    ∃ W : Set C(Y, E), IsOpen W ∧ g ∈ W ∧ ∀ a : Param, Monotone a →
      g ∉ near f (R.K a) (3*r) → Disjoint W (near f (R.K a) r) := by
  classical
  let R := ofHyperspaceMap q cq sq
  let V := {y | 2*r < dist (g y) (f y)}
  let U := {y | dist (g y) (f y) < 3*r}
  have vo : IsOpen V := isOpen_lt continuous_const (g.continuous.dist f.continuous)
  have uo : IsOpen U := isOpen_lt (g.continuous.dist f.continuous) continuous_const
  let A := {a | R.K a ⊆ U}ᶜ
  let B := {b | ((q b : Set Y) ∩ V).Nonempty}
  have bo : IsOpen B := (Closeds.isOpen_inter_nonempty_of_isOpen vo).preimage
    (NonemptyCompacts.continuous_toCloseds.comp cq)
  have hit (a) (ha : a ∈ A) : ∃ b ∈ B, b ≤ a ∧ ∃ k : ℕ, ∀ i ≥ k, b i = 0 := by
    obtain ⟨y, hy, yn⟩ := not_subset.mp ha
    obtain ⟨_, ⟨t, ht, rfl⟩, yt⟩ := mem_iUnion₂.mp hy
    have tb : t ∈ B := by
      refine ⟨y, yt, ?_⟩
      change 2*r < dist (g y) (f y)
      change ¬dist (g y) (f y) < 3*r at yn
      linarith
    obtain ⟨k, hk⟩ := cylinder_in_open bo tb
    let b : Param := fun i => if i < k then t i else 0
    refine ⟨b, hk (PiNat.mem_cylinder_iff.mpr (fun i hi => ite_eq_left hi)), ?_, k,
      fun i hi => ite_eq_right (not_lt.mpr hi)⟩
    intro i
    dsimp [b]
    split
    · exact ht i
    · exact Nat.zero_le _
  obtain ⟨s, hs⟩ := finite_monotone_tests A B (R.upper U uo).isClosed_compl hit
  let K := ⋃ b ∈ s, (q b : Set Y)
  have ck : IsCompact K := s.finite_toSet.isCompact_biUnion fun b _ => (q b).isCompact
  refine ⟨near g K r, isOpen_near g ck _, fun y _ => by simpa using rp, ?_⟩
  intro a ma ga
  obtain ⟨b, bs, ⟨y, yb, yv⟩, ba⟩ := hs a ga ma
  apply disjoint_left.mpr
  intro z zw zn
  have hg := zw y (mem_iUnion₂.mpr ⟨b, bs, yb⟩)
  have hf := zn y (mem_iUnion₂.mpr ⟨q b, ⟨b, ba, rfl⟩, yb⟩)
  change 2*r < dist (g y) (f y) at yv
  linarith [dist_triangle (g y) (z y) (f y), dist_comm (z y) (g y)]

private theorem pairs [PolishSpace Y] [Nonempty Y] [SeparableSpace E] [Nonempty E] :
    HasSigmaCushionedPairBase C(Y, E) := by
  classical
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨q, cq, sq⟩ := exists_nat_nat_continuous_surjective_of_completeSpace (NonemptyCompacts Y)
  let R := ofHyperspaceMap q cq sq
  obtain ⟨N⟩ := compact_open_network (Y := Y) (E := E)
  let := separable N
  have : Nonempty C(Y, E) := ⟨ContinuousMap.const Y (Classical.arbitrary E)⟩
  let d := denseSeq C(Y, E)
  let r (i : ℕ × ℕ) := (1/2 : ℝ)^i.2 / 4
  let T := {a : Param // Monotone a}
  let L (i : ℕ × ℕ) (a : T) := near (d i.1) (R.K a.val) (r i)
  let U (i : ℕ × ℕ) (a : T) := near (d i.1) (R.K a.val) (3*r i)
  have rp (i) : 0 < r i := by unfold r; positivity
  apply IndexedCushionedPairBase.assemble L U
  · exact fun i a => isOpen_near _ (R.compact _) _
  · intro i a g hg y hy
    exact lt_trans (hg y hy) (by linarith [rp i])
  · intro i g
    obtain ⟨W, wo, gw, h⟩ := guard_tests q cq sq (d i.1) g (r i) (rp i)
    exact ⟨W, wo, gw, fun a => h a.val a.property⟩
  intro f O op fo
  obtain ⟨⟨K, n⟩, ⟨ck, _⟩, sub⟩ := (neighborhood_basis f).mem_iff.mp (op.mem_nhds fo)
  obtain ⟨b, bk⟩ := R.cofinal K ck
  let a : Param := fun i => (Finset.range (i+1)).sup b
  have ma : Monotone a := fun _ _ le => Finset.sup_mono (Finset.range_mono (by omega))
  have ka : K ⊆ R.K a := bk.trans (R.monotone
    (show b ≤ a from fun i => Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self i))))
  have hf : f ∈ near f (R.K a) (r (0, n)) := fun y _ => by simpa using rp (0, n)
  obtain ⟨m, hm⟩ := (denseRange_denseSeq C(Y, E)).exists_mem_open
    (isOpen_near f (R.compact a) _) ⟨f, hf⟩
  let i := (m, n)
  have hh (y) (hy : y ∈ R.K a) : dist (d m y) (f y) < r i := hm y hy
  refine ⟨i, ⟨a, ma⟩, fun y hy => ?_, ?_⟩
  · rw [dist_comm]
    exact hh y hy
  intro g hg
  apply sub
  intro y hy
  have h1 : dist (g y) (d m y) < 3 * r i := hg y (ka hy)
  have h2 := hh y (ka hy)
  change dist (g y) (f y) < (1/2 : ℝ)^n
  have eq : (1/2 : ℝ)^n = 4 * r i := by dsimp [r, i]; ring
  linarith [dist_triangle (g y) (d m y) (f y)]

theorem stratification [PolishSpace Y] [SeparableSpace E] :
    Nonempty (ClosedStratification (inferInstance : TopologicalSpace C(Y, E))) := by
  by_cases small : Subsingleton C(Y, E)
  · exact ⟨⟨fun _ F => F, fun _ _ _ => isOpen_discrete _, fun _ _ _ => Subset.rfl,
      fun _ _ _ _ _ h => h, fun _ _ _ => Subset.rfl,
      fun F cl => by simp only [cl.closure_eq, iInter_const]⟩⟩
  have : Nontrivial C(Y, E) := not_subsingleton_iff_nontrivial.mp small
  obtain ⟨a, b, ne⟩ := exists_pair_ne C(Y, E)
  have : Nonempty Y := by
    by_contra! h
    exact ne (ContinuousMap.ext fun y => isEmptyElim y)
  have : Nonempty E := ⟨a (Classical.arbitrary Y)⟩
  exact closedStratification_of_cushionedPairBase pairs

end

end Book354

open Set Book354 Book354.M1M3

theorem Conjectures.Cuts.Refuted124252b8150401f9d5dbc3a : ¬ (by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), (T1Space X ∧ ∃ U : Set X → ℕ → Set X,
        (∀ H, IsClosed H → (∀ n, IsOpen (U H n)) ∧ Antitone (U H) ∧
          H = (⋂ n, U H n) ∧ H = (⋂ n, closure (U H n))) ∧
        ∀ H K, IsClosed H → IsClosed K → H ⊆ K → ∀ n, U H n ⊆ U K n) → (∃ (Z : ℕ → Type) (_ : ∀ n, TopologicalSpace (Z n)),
        (∀ n, T2Space (Z n) ∧ ParacompactSpace (Z n) ∧
          ∃ F : ℕ → Set (Z n), (⋃ k, F k) = Set.univ ∧ ∀ k, IsClosed (F k) ∧ TopologicalSpace.MetrizableSpace (F k)) ∧
        ∃ f : X → ∀ n, Z n, Topology.IsEmbedding f)) := by
  intro h
  obtain ⟨S⟩ := stratification (Y := ℕ → ℕ) (E := ℝ)
  obtain ⟨Z, tZ, layers, f, hf⟩ := h C(ℕ → ℕ, ℝ) inferInstance
    ⟨inferInstance, fun F n => S.neigh n F, by
      intro F hF
      refine ⟨fun n => S.open_neigh n F hF, antitone_nat_of_succ_le
        (fun n => S.decreasing n F hF), ?_, (S.separates F hF).symm⟩
      apply Subset.antisymm
      · exact subset_iInter (fun n => S.contains n F hF)
      · exact (iInter_mono fun n => @subset_closure _ _ (S.neigh n F)).trans
          (S.separates F hF).le,
      fun H K hH hK sub n => S.mono n H K hH hK sub⟩
  choose M cover hm using fun i => (layers i).2.2
  exact NagamiCompactTestObstruction.baire_function_not_layered Z f M
    (fun i j => (hm i j).1) (fun i j => (hm i j).2)
    (fun i => iUnion_eq_univ_iff.mp (cover i)) hf.isInducing
