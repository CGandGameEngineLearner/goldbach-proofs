import Mathlib

/-
Copyright (c) 2026 Yoshito Ishiki. All rights reserved.
Released under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Authors: Yoshito Ishiki
Upstream proofs written with Codex, GPT-6, under the direction of Yoshito Ishiki.
DRMacIver/topology-by-example at b0b1d7c59e0a3b35cf52c17fec2054b8d3daee02
lean/TopologyByExample/OpenProblems/Resolved/CompactOpenFunctions
Rows, QuasiBases, Tamano.
Adapted to version 4.36.0, selected and combined declarations, changed imports,
namespace and library names, and specialized the result to the finite cover definition.
The compact parameter argument draws on K. Tamano, Topology Proceedings 32 (2008), 277–290.
-/

noncomputable section
namespace ClosedImage357


namespace M1M3

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

def IndexedCP (F : ι → Set X) : Prop :=
  ∀ J : Set ι, closure (⋃ i ∈ J, F i) = ⋃ i ∈ J, closure (F i)

def CPCertificate (F : ι → Set X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ i : ι, x ∉ closure (F i) → Disjoint U (F i)

theorem indexedCP_iff_certificate (F : ι → Set X) :
    IndexedCP F ↔ CPCertificate F := by
  classical
  constructor
  · intro h x
    let J : Set ι := {i | x ∉ closure (F i)}
    let U : Set X := (closure (⋃ i ∈ J, F i))ᶜ
    refine ⟨U, isClosed_closure.isOpen_compl, ?_, ?_⟩
    · change x ∉ closure (⋃ i ∈ J, F i)
      rw [h J]
      simp only [mem_iUnion, exists_prop]
      rintro ⟨i, hi, hxi⟩
      exact hi hxi
    · intro i hi
      apply Set.disjoint_left.mpr
      intro y hyU hyF
      exact hyU (subset_closure (mem_iUnion.mpr ⟨i,
        mem_iUnion.mpr ⟨hi, hyF⟩⟩))
  · intro h J
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hn
      obtain ⟨U, hU, hxU, hav⟩ := h x
      obtain ⟨y, hyU, hyUnion⟩ := mem_closure_iff.mp hx U hU hxU
      rcases mem_iUnion.mp hyUnion with ⟨i, hyi⟩
      rcases mem_iUnion.mp hyi with ⟨hiJ, hyF⟩
      have hxi : x ∉ closure (F i) := by
        intro hxi
        exact hn (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiJ, hxi⟩⟩)
      exact Set.disjoint_left.mp (hav i hxi) hyU hyF
    · intro x hx
      rcases mem_iUnion.mp hx with ⟨i, hxi⟩
      rcases mem_iUnion.mp hxi with ⟨hiJ, hxcl⟩
      apply closure_mono (s := F i) (t := ⋃ i ∈ J, F i) ?_ hxcl
      intro y hy
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiJ, hy⟩⟩

def Admissible (W : X → Set X) (E : Set X) : Prop :=
  ∀ x : X, x ∉ closure E → Disjoint (W x) E

theorem indexedCP_of_admissible (W : X → Set X)
    (hW : ∀ x, IsOpen (W x) ∧ x ∈ W x)
    (F : ι → Set X) (hF : ∀ i, Admissible W (F i)) : IndexedCP F := by
  apply (indexedCP_iff_certificate F).mpr
  intro x
  exact ⟨W x, (hW x).1, (hW x).2, fun i => hF i x⟩

def HasSigmaCPBase : Prop :=
  ∃ B : ℕ → Set (Set X),
    (∀ n, IndexedCP (fun E : B n => (E : Set X))) ∧
    (∀ n E, E ∈ B n → IsOpen E) ∧
    ∀ x O, IsOpen O → x ∈ O →
      ∃ n E, E ∈ B n ∧ x ∈ E ∧ E ⊆ O

def ClosedAdmissible (W : X → Set X) (F : Set X) : Prop :=
  ∀ x : X, x ∉ F → Disjoint (W x) F

theorem admissible_iff_closedAdmissible (W : X → Set X) (F : Set X)
    (hF : IsClosed F) : Admissible W F ↔ ClosedAdmissible W F := by
  unfold Admissible ClosedAdmissible
  rw [hF.closure_eq]

def HasSigmaCPClosedQuasiBase : Prop :=
  ∃ Q : ℕ → Set (Set X),
    (∀ n, IndexedCP (fun F : Q n => (F : Set X))) ∧
    (∀ n F, F ∈ Q n → IsClosed F) ∧
    ∀ x O, IsOpen O → x ∈ O →
      ∃ n F N, F ∈ Q n ∧ IsOpen N ∧ x ∈ N ∧ N ⊆ F ∧ F ⊆ O

def HasCompressedClosedQuasiBase : Prop :=
  ∃ W : ℕ → X → Set X,
    (∀ n x, IsOpen (W n x) ∧ x ∈ W n x) ∧
    ∀ x O, IsOpen O → x ∈ O →
      ∃ n F N, IsClosed F ∧ IsOpen N ∧ x ∈ N ∧ N ⊆ F ∧ F ⊆ O ∧
        ClosedAdmissible (W n) F

theorem sigmaCPClosedQuasiBase_iff_compressed :
    HasSigmaCPClosedQuasiBase (X := X) ↔ HasCompressedClosedQuasiBase (X := X) := by
  classical
  constructor
  · rintro ⟨Q, hCP, hClosed, hQuasi⟩
    have hCert : ∀ n : ℕ, ∀ x : X, ∃ U : Set X,
        IsOpen U ∧ x ∈ U ∧
          ∀ F : Q n, x ∉ closure (F : Set X) → Disjoint U (F : Set X) := by
      intro n
      exact (indexedCP_iff_certificate _).mp (hCP n)
    choose W hWOpen hWMem hWAvoid using hCert
    refine ⟨W, fun n x => ⟨hWOpen n x, hWMem n x⟩, ?_⟩
    intro x O hO hxO
    obtain ⟨n, F, N, hFQ, hNOpen, hxN, hNF, hFO⟩ := hQuasi x O hO hxO
    refine ⟨n, F, N, hClosed n F hFQ, hNOpen, hxN, hNF, hFO, ?_⟩
    apply (admissible_iff_closedAdmissible (W n) F (hClosed n F hFQ)).mp
    intro y hy
    exact hWAvoid n y ⟨F, hFQ⟩ hy
  · rintro ⟨W, hW, hQuasi⟩
    let Q : ℕ → Set (Set X) :=
      fun n => {F | IsClosed F ∧ ClosedAdmissible (W n) F}
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro n
      apply indexedCP_of_admissible (W n) (hW n)
      intro F
      exact (admissible_iff_closedAdmissible (W n) F.val F.property.1).mpr F.property.2
    · intro n F hF
      exact hF.1
    · intro x O hO hxO
      obtain ⟨n, F, N, hFClosed, hNOpen, hxN, hNF, hFO, hFAd⟩ := hQuasi x O hO hxO
      exact ⟨n, F, N, ⟨hFClosed, hFAd⟩, hNOpen, hxN, hNF, hFO⟩

end M1M3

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

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

theorem isClosed_subunion_of_indexedCP (F : ι → Set X)
    (hClosed : ∀ i, IsClosed (F i)) (hCP : IndexedCP F) (J : Set ι) :
    IsClosed (⋃ i ∈ J, F i) := by
  have hEq : ∀ i, closure (F i) = F i := fun i => (hClosed i).closure_eq
  have hUnion : closure (⋃ i ∈ J, F i) = ⋃ i ∈ J, F i := by
    simpa only [hEq] using hCP J
  rw [← hUnion]
  exact isClosed_closure

end M1M3

namespace M1M3

open Set

variable {X : Type} [t : TopologicalSpace X] {ι σ : Type*}

theorem indexedCP_reindex (F : ι → Set X) (hF : IndexedCP F) (r : σ → ι) :
    IndexedCP fun a => F (r a) := by
  apply (indexedCP_iff_certificate _).mpr
  intro x
  obtain ⟨V, hV, hx, hav⟩ := (indexedCP_iff_certificate _).mp hF x
  exact ⟨V, hV, hx, fun a ha => hav (r a) ha⟩

theorem indexedCP_antitone_closed (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n))
    (hdec : Antitone C) : IndexedCP C := by
  classical
  intro J
  by_cases hJ : J.Nonempty
  · let n := Nat.find hJ
    have hn : n ∈ J := Nat.find_spec hJ
    have heq : (⋃ i ∈ J, C i) = C n := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact hdec (Nat.find_min' hJ hi) hxi
      · exact fun _ hx => mem_iUnion₂.mpr ⟨n, hn, hx⟩
    simp only [(hC _).closure_eq]
    rw [heq, (hC n).closure_eq]
  · have hzero := Set.not_nonempty_iff_eq_empty.mp hJ
    simp [hzero]

end M1M3

namespace M1M3

open Set
open scoped Topology

variable {X Y : Type} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
variable {ι σ : Type*}

theorem closedStratification_of_closedQuasiBase (hQ : HasSigmaCPClosedQuasiBase (X := X)) :
    Nonempty (ClosedStratification tX) := by
  classical
  obtain ⟨Q, hcp, hclosed, hbase⟩ := hQ
  let bad (n : ℕ) (F : Set X) := ⋃ k ∈ {k : Q n | Disjoint (k.val : Set X) F}, k.val
  have badClosed (n : ℕ) (F : Set X) : IsClosed (bad n F) := by
    apply closure_eq_iff_isClosed.mp
    change closure (⋃ k ∈ {k : Q n | Disjoint (k.val : Set X) F}, k.val) = _
    rw [hcp n]
    have h (k : Q n) : closure k.val = k.val := (hclosed n _ k.property).closure_eq
    simp only [h, bad]
  let N (n : ℕ) (F : Set X) := (⋃ j : Fin (n + 1), bad j.val F)ᶜ
  have contains (n : ℕ) (F : Set X) : F ⊆ N n F := by
    intro x hx hbad
    obtain ⟨j, hj⟩ := mem_iUnion.mp hbad
    obtain ⟨k, hdis, hk⟩ := mem_iUnion₂.mp hj
    exact Set.disjoint_left.mp hdis hk hx
  refine ⟨{
    neigh := N
    open_neigh := fun n F _ =>
      (isClosed_iUnion_of_finite fun j : Fin (n + 1) => badClosed j.val F).isOpen_compl
    contains := fun n F _ => contains n F
    mono := ?_
    decreasing := ?_
    separates := ?_ }⟩
  · intro n F H _ _ hFH x hx hbad
    obtain ⟨j, hj⟩ := mem_iUnion.mp hbad
    obtain ⟨k, hdis, hk⟩ := mem_iUnion₂.mp hj
    exact hx (mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr ⟨k, Disjoint.mono_right hFH hdis, hk⟩⟩)
  · intro n F _ x hx hbad
    obtain ⟨j, hj⟩ := mem_iUnion.mp hbad
    exact hx (mem_iUnion.mpr ⟨j.castSucc, hj⟩)
  · intro F hF
    apply Subset.antisymm
    · intro x hx
      by_contra hnot
      obtain ⟨n, K, V, hK, hV, hxV, hVK, hKF⟩ := hbase x Fᶜ hF.isOpen_compl hnot
      obtain ⟨z, hzV, hzN⟩ := mem_closure_iff.mp (mem_iInter.mp hx n) V hV hxV
      have hd : Disjoint K F := Set.disjoint_left.mpr fun w hw => hKF hw
      exact hzN (mem_iUnion.mpr ⟨Fin.last n, mem_iUnion₂.mpr ⟨⟨K, hK⟩, hd, hVK hzV⟩⟩)
    · exact fun _ hx => mem_iInter.mpr fun n => subset_closure (contains n F hx)

theorem indexedCP_range (F : ι → Set X) (h : IndexedCP F) :
    IndexedCP (fun E : Set.range F => E.val) := by
  classical
  let idx (E : Set.range F) := Classical.choose E.property
  have eqn (E : Set.range F) : F (idx E) = E.val := Classical.choose_spec E.property
  simpa only [eqn] using indexedCP_reindex F h idx

theorem indexedCP_closures (F : ι → Set X) (h : IndexedCP F) :
    IndexedCP (fun i => closure (F i)) := by
  intro J
  have closedU : IsClosed (⋃ i ∈ J, closure (F i)) := by
    rw [← h J]
    exact isClosed_closure
  simp only [closure_closure, closedU.closure_eq]

end M1M3

namespace M1M3

open Set

variable {X : Type*} [TopologicalSpace X]

theorem isClosed_of_closedAdmissible (W : X → Set X)
    (hW : ∀ x, IsOpen (W x) ∧ x ∈ W x) {F : Set X}
    (hF : ClosedAdmissible W F) : IsClosed F := by
  have heq : (⋃ y ∈ Fᶜ, W y) = Fᶜ := by
    apply Set.Subset.antisymm
    · intro z hz
      rcases mem_iUnion.mp hz with ⟨y, hz⟩
      rcases mem_iUnion.mp hz with ⟨hy, hzW⟩
      intro hzF
      exact Set.disjoint_left.mp (hF y hy) hzW hzF
    · intro z hz
      exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, (hW z).2⟩⟩
  apply isOpen_compl_iff.mp
  rw [← heq]
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ => (hW y).1

end M1M3

namespace M1M3

open Set Filter
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] {ι κ : Type*}

private theorem outside_stratum (S : ClosedStratification t) {C : Set X} (hC : IsClosed C)
    {x : X} (hx : x ∉ C) : ∃ n, x ∉ closure (S.neigh n C) := by
  by_contra! h
  apply hx
  rw [← S.separates C hC]
  exact mem_iInter.mpr h

private theorem strata_anti (S : ClosedStratification t) {C : Set X} (hC : IsClosed C) :
    Antitone fun n => S.neigh n C := antitone_nat_of_succ_le fun n => S.decreasing n C hC

theorem closed_of_stratified_closed_layers (S : ClosedStratification t) (C : Set X)
    (hC : IsClosed C) (P : ℕ → Set X) (hP : ∀ n, IsClosed (P n))
    (bound : ∀ n, P n ⊆ closure (S.neigh n C)) :
    IsClosed (C ∪ ⋃ n, P n) := by
  apply closure_eq_iff_isClosed.mp
  apply Subset.antisymm _ subset_closure
  intro x hx
  by_contra h
  have hxC : x ∉ C := fun ha => h (Or.inl ha)
  obtain ⟨N, hN⟩ := outside_stratum S hC hxC
  have contain : C ∪ ⋃ n, P n ⊆ closure (S.neigh N C) ∪ ⋃ k : Fin N, P k.val := by
    rintro z (hz | hz)
    · exact Or.inl (subset_closure (S.contains N C hC hz))
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      by_cases lo : k < N
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k, lo⟩, hk⟩)
      · exact Or.inl (closure_mono (strata_anti S hC (Nat.le_of_not_gt lo)) (bound k hk))
  have hx' := closure_minimal contain (isClosed_closure.union
    (isClosed_iUnion_of_finite fun k : Fin N => hP k.val)) hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hx'.resolve_left hN)
  exact h (Or.inr (mem_iUnion.mpr ⟨k.val, hk⟩))

private theorem cp_of_closed_subunions (U : ι → Set X)
    (h : ∀ J : Set ι, IsClosed (⋃ i ∈ J, U i)) :
    IndexedCP U ∧ ∀ i, IsClosed (U i) := by
  have hU i : IsClosed (U i) := by simpa using h {i}
  refine ⟨fun J => ?_, hU⟩
  rw [(h J).closure_eq]
  simp only [(hU _).closure_eq]

private theorem layered_closed_row (S : ClosedStratification t) (F : ι → Set X)
    (hF : ∀ i, IsClosed (F i)) (closedF : ∀ J : Set ι, IsClosed (⋃ i ∈ J, F i))
    (P : ℕ → ι → Set X) (closedP : ∀ n (J : Set ι), IsClosed (⋃ i ∈ J, P n i))
    (bound : ∀ n i, P n i ⊆ closure (S.neigh n (F i))) :
    IndexedCP (fun i => F i ∪ ⋃ n, P n i) ∧ ∀ i, IsClosed (F i ∪ ⋃ n, P n i) := by
  apply cp_of_closed_subunions
  intro J
  let C := ⋃ i ∈ J, F i
  let R n := ⋃ i ∈ J, P n i
  have hR (n : ℕ) : R n ⊆ closure (S.neigh n C) := by
    intro x hx
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hx
    have sub : F i ⊆ C := fun _ h => mem_iUnion₂.mpr ⟨i, hi, h⟩
    exact closure_mono (S.mono n _ _ (hF i) (closedF J) sub) (bound n i hp)
  have eqn : (⋃ i ∈ J, (F i ∪ ⋃ n, P n i)) = C ∪ ⋃ n, R n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp hx
      rcases hit with hf | hp
      · exact Or.inl (mem_iUnion₂.mpr ⟨i, hi, hf⟩)
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hp
        exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨i, hi, hn⟩⟩)
    · rintro (hc | hp)
      · obtain ⟨i, hi, hf⟩ := mem_iUnion₂.mp hc
        exact mem_iUnion₂.mpr ⟨i, hi, Or.inl hf⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hp
        obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hn
        exact mem_iUnion₂.mpr ⟨i, hi, Or.inr (mem_iUnion.mpr ⟨n, hp⟩)⟩
  rw [eqn]
  exact closed_of_stratified_closed_layers S C (closedF J) R (fun n => closedP n J) hR

theorem closedCP_shrink_closedTargets (S : ClosedStratification t)
    (hQ : HasSigmaCPClosedQuasiBase (X := X)) (C : Set X) (hC : IsClosed C)
    (O : ι → Set X) (hO : ∀ i, IsOpen (O i)) (contains : ∀ i, C ⊆ O i) :
    ∃ E : ι → Set X, IndexedCP E ∧
      ∀ i, IsClosed (E i) ∧ C ⊆ interior (E i) ∧ E i ⊆ O i := by
  classical
  obtain ⟨Q, hcp, hclosed, hbase⟩ := hQ
  let Qpart (n : ℕ) (i : ι) := ⋃ B ∈ {B : Q n | B.val ⊆ O i}, B.val
  let P n i := closure (S.neigh n C) ∩ Qpart n i
  have fixedClosed (J : Set ι) : IsClosed (⋃ _i ∈ J, C) := by
    by_cases hJ : J.Nonempty
    · have eqn : (⋃ _i ∈ J, C) = C := by
        ext x
        simpa only [mem_iUnion, exists_const, exists_prop] using
          (show (∃ i, i ∈ J ∧ x ∈ C) ↔ x ∈ C from
            ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hJ.choose, hJ.choose_spec, h⟩⟩)
      rwa [eqn]
    · simp [not_nonempty_iff_eq_empty.mp hJ]
  have closedP n (J : Set ι) : IsClosed (⋃ i ∈ J, P n i) := by
    let L : Set (Q n) := {B | ∃ i ∈ J, B.val ⊆ O i}
    have closedL := isClosed_subunion_of_indexedCP (fun B : Q n => B.val)
      (fun B => hclosed n B.val B.property) (hcp n) L
    have eqn : (⋃ i ∈ J, P n i) = closure (S.neigh n C) ∩ ⋃ B ∈ L, B.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hx
        obtain ⟨B, hBO, hxB⟩ := mem_iUnion₂.mp hp.2
        exact ⟨hp.1, mem_iUnion₂.mpr ⟨B, ⟨i, hi, hBO⟩, hxB⟩⟩
      · rintro ⟨hs, hx⟩
        obtain ⟨B, hL, hxB⟩ := mem_iUnion₂.mp hx
        obtain ⟨i, hi, hBO⟩ := hL
        exact mem_iUnion₂.mpr ⟨i, hi, hs, mem_iUnion₂.mpr ⟨B, hBO, hxB⟩⟩
    rw [eqn]
    exact isClosed_closure.inter closedL
  let E i := C ∪ ⋃ n, P n i
  obtain ⟨hcpE, hclE⟩ := layered_closed_row S (fun _ : ι => C) (fun _ => hC) fixedClosed P
    closedP (fun _ _ => inter_subset_left)
  refine ⟨E, hcpE, fun i => ⟨hclE i, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨n, B, W, hB, hW, hxW, hWB, hBO⟩ := hbase x (O i) (hO i) (contains i hx)
    have sub : S.neigh n C ∩ W ⊆ E i := by
      rintro y ⟨hy, hyW⟩
      exact Or.inr (mem_iUnion.mpr ⟨n, subset_closure hy,
        mem_iUnion₂.mpr ⟨⟨B, hB⟩, hBO, hWB hyW⟩⟩)
    exact interior_maximal sub ((S.open_neigh n C hC).inter hW) ⟨S.contains n C hC hx, hxW⟩
  · rintro x (hx | hx)
    · exact contains i hx
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨B, hBO, hxB⟩ := mem_iUnion₂.mp hn.2
      exact hBO hxB

def closedRowProfile (F : ι → Set X) (x : X) : Set ι := {i | x ∈ F i}

def outsideClosedProfile (F : ι → Set X) (p : Set ι) : Set X := ⋃ i ∈ pᶜ, F i

def closedProfileLayer (S : ClosedStratification t) (F : ι → Set X) (n : ℕ) (p : Set ι) :=
  (⋂ i ∈ p, F i) \ S.neigh n (outsideClosedProfile F p)

theorem closedProfileLayer_spec (S : ClosedStratification t) (F : ι → Set X)
    (hF : ∀ i, IsClosed (F i)) (cp : IndexedCP F) :
    (∀ n p, IsClosed (closedProfileLayer S F n p)) ∧
    (∀ x, ∃ n, x ∈ closedProfileLayer S F n (closedRowProfile F x)) ∧
    (∀ n p x, x ∈ closedProfileLayer S F n p → closedRowProfile F x = p) ∧
    ∀ n x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ p, (closedProfileLayer S F n p ∩ V).Nonempty → p = closedRowProfile F x := by
  classical
  let H := outsideClosedProfile F
  have hH (p : Set ι) : IsClosed (H p) := isClosed_subunion_of_indexedCP F hF cp pᶜ
  have miss (x : X) : x ∉ H (closedRowProfile F x) := by
    intro h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
    exact hi hxi
  have eqProfile n p x (h : x ∈ closedProfileLayer S F n p) : closedRowProfile F x = p := by
    apply Subset.antisymm
    · intro i hi
      by_contra hn
      exact h.2 (S.contains n (H p) (hH p) (mem_iUnion₂.mpr ⟨i, hn, hi⟩))
    · exact fun i hi => mem_iInter₂.mp h.1 i hi
  refine ⟨fun n p => (isClosed_iInter fun i => isClosed_iInter fun _ => hF i).sdiff
    (S.open_neigh n (H p) (hH p)), ?_, eqProfile, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := outside_stratum S (hH _) (miss x)
    exact ⟨n, mem_iInter₂.mpr (fun i hi => hi), fun h => hn (subset_closure h)⟩
  · intro n x
    let q := closedRowProfile F x
    let C := closure ({x} : Set X)
    let V := (H q)ᶜ ∩ S.neigh n C
    refine ⟨V, (hH q).isOpen_compl.inter (S.open_neigh n C isClosed_closure),
      ⟨miss x, S.contains n C isClosed_closure (subset_closure (mem_singleton x))⟩, ?_⟩
    rintro p ⟨z, hz, hV⟩
    apply Subset.antisymm
    · intro i hip
      by_contra hn
      exact hV.1 (mem_iUnion₂.mpr ⟨i, hn, mem_iInter₂.mp hz.1 i hip⟩)
    · intro i hiq
      by_contra hn
      have sub : C ⊆ H p := closure_minimal
        (singleton_subset_iff.mpr (mem_iUnion₂.mpr ⟨i, hn, hiq⟩)) (hH p)
      exact hz.2 (S.mono n C (H p) isClosed_closure (hH p) sub hV.2)

private def strataSide (S : ClosedStratification t) (A B : Set X) :=
  ⋃ n, S.neigh n A \ closure (S.neigh n B)

private theorem open_strataSide (S : ClosedStratification t) {A B : Set X} (hA : IsClosed A) :
    IsOpen (strataSide S A B) :=
  isOpen_iUnion fun n => (S.open_neigh n A hA).sdiff isClosed_closure

private theorem subset_strataSide (S : ClosedStratification t) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (h : Disjoint A B) : A ⊆ strataSide S A B := by
  intro x hx
  obtain ⟨n, hn⟩ := outside_stratum S hB (fun hb => disjoint_left.mp h hx hb)
  exact mem_iUnion.mpr ⟨n, S.contains n A hA hx, hn⟩

private theorem disjoint_strataSides (S : ClosedStratification t) {A B D E : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hD : IsClosed D) (hE : IsClosed E)
    (hAE : A ⊆ E) (hDB : D ⊆ B) : Disjoint (strataSide S A B) (strataSide S D E) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hy
  rcases le_total n m with h | h
  · exact hn.2 (subset_closure (strata_anti S hB h (S.mono m D B hD hB hDB hm.1)))
  · exact hm.2 (subset_closure (strata_anti S hE h (S.mono n A E hA hE hAE hn.1)))

theorem stratification_expand_disjoint_closed (S : ClosedStratification t) (D : κ → Set X)
    (hD : ∀ j, IsClosed (D j)) (lf : LocallyFinite D)
    (dis : ∀ j l, j ≠ l → Disjoint (D j) (D l)) :
    ∃ V : κ → Set X, LocallyFinite V ∧ ∀ j, IsOpen (V j) ∧ D j ⊆ V j := by
  classical
  let H j := ⋃ l : {l // l ≠ j}, D l.val
  have hH j : IsClosed (H j) :=
    (lf.comp_injective (Subtype.val_injective (p := fun l => l ≠ j))).isClosed_iUnion
      fun l => hD l.val
  have sub {j l} (hjl : j ≠ l) : D j ⊆ H l :=
    fun _ hx => mem_iUnion.mpr ⟨⟨j, hjl⟩, hx⟩
  have sep j : Disjoint (D j) (H j) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨l, hl⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (dis j l.val (Ne.symm l.property)) hx hl
  let P j := strataSide S (D j) (H j)
  have op j : IsOpen (P j) := open_strataSide S (hD j)
  have inP j : D j ⊆ P j := subset_strataSide S (hD j) (hH j) (sep j)
  have pp {j l} (hjl : j ≠ l) : Disjoint (P j) (P l) :=
    disjoint_strataSides S (hD j) (hH j) (hD l) (hH l) (sub hjl) (sub hjl.symm)
  let A := ⋃ j, D j
  let G := ⋃ j, P j
  have hA : IsClosed A := lf.isClosed_iUnion hD
  have hG : IsOpen G := isOpen_iUnion op
  have incl : A ⊆ G := iUnion_mono inP
  have sepAG : Disjoint A Gᶜ := disjoint_left.mpr fun _ ha hc => hc (incl ha)
  let W := strataSide S A Gᶜ
  have hW : IsOpen W := open_strataSide S hA
  have AW : A ⊆ W := subset_strataSide S hA hG.isClosed_compl sepAG
  have clW : closure W ⊆ G := by
    have d := disjoint_strataSides S hG.isClosed_compl hA hA hG.isClosed_compl
      (Subset.rfl) (Subset.rfl)
    have d' := d.closure_right (open_strataSide S hG.isClosed_compl)
    intro x hx
    by_contra hn
    exact disjoint_left.mp d' (subset_strataSide S hG.isClosed_compl hA sepAG.symm hn) hx
  let V j := W ∩ P j
  refine ⟨V, ?_, fun j => ⟨hW.inter (op j), fun _ hx => ⟨AW (mem_iUnion.mpr ⟨j, hx⟩), inP j hx⟩⟩⟩
  intro x
  by_cases hx : x ∈ closure W
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (clW hx)
    refine ⟨P j, (op j).mem_nhds hj, (finite_singleton j).subset ?_⟩
    rintro l ⟨z, hz, hy⟩
    change l = j
    by_contra hn
    exact disjoint_left.mp (pp hn) hz.2 hy
  · refine ⟨(closure W)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx, finite_empty.subset ?_⟩
    rintro j ⟨z, hz, hnot⟩
    exact (hnot (subset_closure hz.1)).elim

end M1M3

namespace M1M3

open Set
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] {ι : Type*}

def pointStratum (S : ClosedStratification t) (n : ℕ) (x : X) : Set X :=
  S.neigh n (closure ({x} : Set X))

private theorem open_pointStratum (S : ClosedStratification t) (n : ℕ) (x : X) :
    IsOpen (pointStratum S n x) :=
  S.open_neigh n _ isClosed_closure

private theorem mem_pointStratum (S : ClosedStratification t) (n : ℕ) (x : X) :
    x ∈ pointStratum S n x :=
  S.contains n _ isClosed_closure (subset_closure (mem_singleton x))

private theorem antitone_pointStratum (S : ClosedStratification t) (x : X) :
    Antitone fun n => pointStratum S n x :=
  antitone_nat_of_succ_le fun n => S.decreasing n _ isClosed_closure

private theorem stratum_avoided (S : ClosedStratification t) {F : Set X}
    (hF : IsClosed F) {x : X} (hx : x ∉ F) : ∃ n, x ∉ closure (S.neigh n F) := by
  by_contra! h
  apply hx
  rw [← S.separates F hF]
  exact mem_iInter.mpr h

theorem pointStratum_inverse_neighborhood (S : ClosedStratification t) (x : X) (O : Set X)
    (hO : IsOpen O) (hx : x ∈ O) :
    ∃ n W, IsOpen W ∧ x ∈ W ∧ ∀ z, (pointStratum S n z ∩ W).Nonempty → z ∈ O := by
  classical
  obtain ⟨n, hn⟩ := stratum_avoided S hO.isClosed_compl (not_not.mpr hx)
  refine ⟨n, (closure (S.neigh n Oᶜ))ᶜ, isClosed_closure.isOpen_compl, hn, ?_⟩
  rintro z ⟨y, hy, hW⟩
  by_contra hz
  exact hW (subset_closure (S.mono n _ _ isClosed_closure hO.isClosed_compl
    (closure_minimal (singleton_subset_iff.mpr hz) hO.isClosed_compl) hy))

theorem stratification_closed_refinement (S : ClosedStratification t)
    (K : Set X) (hK : IsClosed K) (O : ι → Set X) (hO : ∀ a, IsOpen (O a))
    (cover : ∀ x : X, ∃ a, x ∈ O a) :
    ∃ D : ℕ → ι → Set X,
      (∀ m a, IsClosed (D m a) ∧ D m a ⊆ K ∩ O a) ∧
      (∀ x ∈ K, ∃ m a, x ∈ D m a) ∧ (∀ m, LocallyFinite (D m)) ∧
      ∀ m a b, a ≠ b → Disjoint (D m a) (D m b) := by
  classical
  let prior (a : ι) := ⋃ b ∈ {b | WellOrderingRel b a}, O b
  let D (m : ℕ) (a : ι) := (K ∩ (S.neigh m (O a)ᶜ)ᶜ) ∩ (prior a)ᶜ
  have first (x : X) : ∃ a, x ∈ O a ∧ ∀ b, x ∈ O b → ¬ WellOrderingRel b a :=
    WellOrderingRel.isWellOrder.wf.has_min {a | x ∈ O a} (cover x)
  have tooLate {x : X} {a b : ι} (ha : x ∈ O a) (hab : WellOrderingRel a b) : x ∈ prior b :=
    mem_iUnion₂.mpr ⟨a, hab, ha⟩
  have hDO (m : ℕ) (a : ι) : D m a ⊆ K ∩ O a := by
    rintro x ⟨⟨hx, hc⟩, _⟩
    refine ⟨hx, ?_⟩
    by_contra hn
    exact hc (S.contains m _ (hO a).isClosed_compl hn)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro m a
    exact ⟨(hK.inter (S.open_neigh m _ (hO a).isClosed_compl).isClosed_compl).inter
      (isOpen_iUnion fun b => isOpen_iUnion fun _ => hO b).isClosed_compl, hDO m a⟩
  · intro x hx
    obtain ⟨a, ha, least⟩ := first x
    obtain ⟨m, hm⟩ := stratum_avoided S (hO a).isClosed_compl (not_not.mpr ha)
    refine ⟨m, a, ⟨hx, fun hy => hm (subset_closure hy)⟩, ?_⟩
    intro hp
    obtain ⟨b, hba, hb⟩ := mem_iUnion₂.mp hp
    exact least b hb hba
  · intro m x
    obtain ⟨a, ha, least⟩ := first x
    refine ⟨pointStratum S m x ∩ O a,
      ((open_pointStratum S m x).inter (hO a)).mem_nhds ⟨mem_pointStratum S m x, ha⟩,
      (finite_singleton a).subset ?_⟩
    rintro b ⟨y, hy, hyV⟩
    change b = a
    rcases trichotomous_of WellOrderingRel b a with before | eq | after
    · exfalso
      have hx : x ∈ (O b)ᶜ := fun hb => least b hb before
      exact hy.1.2 (S.mono m _ _ isClosed_closure (hO b).isClosed_compl
        (closure_minimal (singleton_subset_iff.mpr hx) (hO b).isClosed_compl) hyV.1)
    · exact eq
    · exact (hy.2 (tooLate hyV.2 after)).elim
  · intro m a b ne
    apply disjoint_left.mpr
    intro x ha hb
    rcases trichotomous_of WellOrderingRel a b with ab | eq | ba
    · exact hb.2 (tooLate (hDO m a ha).2 ab)
    · exact ne eq
    · exact ha.2 (tooLate (hDO m b hb).2 ba)

def neighborhoodCube (U : X → Set X) (x : X) : Set X :=
  {z | ∃ y ∈ U x, ∃ a ∈ U y, z ∈ U a}

private theorem transitive_of_supported_layers (D E : ℕ → ι → Set X)
    (hD : ∀ k a, IsClosed (D k a)) (lfD : ∀ k, LocallyFinite (D k))
    (hE : ∀ k a, IsOpen (E k a)) (lfE : ∀ k, LocallyFinite (E k))
    (sub : ∀ k a, D k a ⊆ E k a) (cover : ∀ x : X, ∃ k a, x ∈ D k a)
    (B : X → Set X) (fits : ∀ k a x, x ∈ D k a → E k a ⊆ B x) :
    ∃ V : X → Set X, (∀ x, IsOpen (V x) ∧ x ∈ V x) ∧
      (∀ x y, y ∈ V x → V y ⊆ V x) ∧ ∀ x, V x ⊆ B x := by
  classical
  let H (k : ℕ) := ⋃ a, D k a
  have hH k : IsClosed (H k) := (lfD k).isClosed_iUnion (hD k)
  have enters x : ∃ k, x ∈ H k := by
    obtain ⟨k, a, h⟩ := cover x
    exact ⟨k, mem_iUnion.mpr ⟨a, h⟩⟩
  let rank (x : X) := Nat.find (enters x)
  let past (k : ℕ) := ⋃ j : Fin k, H j.val
  let positive (k : ℕ) (x : X) := ⋂ a ∈ {a | x ∈ E k a}, E k a
  let V (x : X) := (past (rank x))ᶜ ∩ ⋂ j : Fin (rank x + 1), positive j.val x
  have off_past x : x ∉ past (rank x) := by
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact Nat.find_min (enters x) j.isLt hj
  have raise {x y : X} (hy : y ∈ V x) : rank x ≤ rank y := by
    by_contra! h
    exact hy.1 (mem_iUnion.mpr ⟨⟨rank y, h⟩, Nat.find_spec (enters y)⟩)
  have keep {x y : X} (hy : y ∈ V x) (k : ℕ) (hk : k ≤ rank x) (a : ι)
      (hp : x ∈ E k a) : y ∈ E k a :=
    mem_iInter₂.mp (mem_iInter.mp hy.2 ⟨k, Nat.lt_succ_of_le hk⟩) a hp
  refine ⟨V, ?_, ?_, ?_⟩
  · intro x
    have posOpen k : IsOpen (positive k x) := (lfE k).point_finite x |>.isOpen_biInter
      (fun a _ => hE k a)
    refine ⟨(isClosed_iUnion_of_finite (fun j : Fin (rank x) => hH j.val)).isOpen_compl.inter
      (isOpen_iInter_of_finite fun j : Fin (rank x + 1) => posOpen j.val),
      off_past x, mem_iInter.mpr fun j => mem_iInter₂.mpr fun a ha => ha⟩
  · intro x y hy z hz
    refine ⟨?_, mem_iInter.mpr fun j => mem_iInter₂.mpr fun a ha => ?_⟩
    · intro hp
      obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      exact hz.1 (mem_iUnion.mpr ⟨j.castLE (raise hy), hj⟩)
    · have lo : j.val ≤ rank x := Nat.le_of_lt_succ j.isLt
      exact keep hz j.val (lo.trans (raise hy)) a (keep hy j.val lo a ha)
  · intro x y hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp (show x ∈ H (rank x) from Nat.find_spec (enters x))
    exact fits (rank x) a x ha (keep hy (rank x) le_rfl a (sub _ _ ha))

theorem transitive_neighborhood_subcube (S : ClosedStratification t) (U : X → Set X)
    (hU : ∀ x, IsOpen (U x) ∧ x ∈ U x) :
    ∃ V : X → Set X, (∀ x, IsOpen (V x) ∧ x ∈ V x) ∧
      (∀ x y, y ∈ V x → V y ⊆ V x) ∧ ∀ x, V x ⊆ neighborhoodCube U x := by
  classical
  let W (n : ℕ) (a : X) := U a ∩ pointStratum S n a
  have openW n a : IsOpen (W n a) := (hU a).1.inter (open_pointStratum S n a)
  have memW n x : x ∈ W n x := ⟨(hU x).2, mem_pointStratum S n x⟩
  let A (n : ℕ) := {y : X | ∀ a, y ∈ W n a → a ∈ U y}
  have covers x : ∃ n, x ∈ closure (A n) := by
    obtain ⟨n, P, _, hx, h⟩ := pointStratum_inverse_neighborhood S x (U x) (hU x).1 (hU x).2
    exact ⟨n, subset_closure (show x ∈ A n from fun a ha => h a ⟨x, ha.2, hx⟩)⟩
  have cube (n : ℕ) (a x : X) (hxc : x ∈ closure (A n)) (hx : x ∈ W n a) :
      W n a ⊆ neighborhoodCube U x := by
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff.mp hxc (U x ∩ W n a)
      ((hU x).1.inter (openW n a)) ⟨(hU x).2, hx⟩
    exact fun _ hz => ⟨y, hy.1, a, hyA a hy.2, hz.1⟩
  choose D hD covD lfD dis using fun n =>
    stratification_closed_refinement S (closure (A n)) isClosed_closure
      (W n) (openW n) (fun x => ⟨x, memW n x⟩)
  choose P lfP hP using fun n m =>
    stratification_expand_disjoint_closed S (D n m) (fun a => (hD n m a).1) (lfD n m) (dis n m)
  let E n m a := P n m a ∩ W n a
  have lfE n m : LocallyFinite (E n m) := (lfP n m).subset fun _ => inter_subset_left
  apply transitive_of_supported_layers
    (fun k => D k.unpair.1 k.unpair.2) (fun k => E k.unpair.1 k.unpair.2)
    (fun k a => (hD _ _ a).1) (fun k => lfD _ _)
    (fun k a => (hP _ _ a).1.inter (openW _ _)) (fun k => lfE _ _)
  · intro k a x hx
    exact ⟨(hP _ _ a).2 hx, ((hD _ _ a).2 hx).2⟩
  · intro x
    obtain ⟨n, hn⟩ := covers x
    obtain ⟨m, a, ha⟩ := covD n x hn
    exact ⟨Nat.pair n m, a, by simpa only [Nat.unpair_pair] using ha⟩
  · intro k a x hx
    have h := (hD _ _ _).2 hx
    exact inter_subset_right.trans (cube _ _ x h.1 h.2)

private theorem cube_inverse_neighborhood (S : ClosedStratification t) (x : X) (O : Set X)
    (hO : IsOpen O) (hx : x ∈ O) :
    ∃ n W, IsOpen W ∧ x ∈ W ∧
      ∀ z, (neighborhoodCube (pointStratum S n) z ∩ W).Nonempty → z ∈ O := by
  obtain ⟨i, P, hP, hxP, hitP⟩ := pointStratum_inverse_neighborhood S x O hO hx
  obtain ⟨j, Q, hQ, hxQ, hitQ⟩ := pointStratum_inverse_neighborhood S x P hP hxP
  obtain ⟨k, R, hR, hxR, hitR⟩ := pointStratum_inverse_neighborhood S x Q hQ hxQ
  let n := max i (max j k)
  have hi : i ≤ n := le_max_left _ _
  have hj : j ≤ n := (le_max_left j k).trans (le_max_right _ _)
  have hk : k ≤ n := (le_max_right j k).trans (le_max_right _ _)
  refine ⟨n, R, hR, hxR, ?_⟩
  rintro z ⟨w, ⟨y, hy, a, ha, hw⟩, hwR⟩
  have haQ := hitR a ⟨w, antitone_pointStratum S a hk hw, hwR⟩
  have hyP := hitQ y ⟨a, antitone_pointStratum S y hj ha, haQ⟩
  exact hitP z ⟨y, antitone_pointStratum S z hi hy, hyP⟩

theorem closedQuasiBase_of_closedStratification (S : ClosedStratification t) :
    HasSigmaCPClosedQuasiBase (X := X) := by
  classical
  choose V hV trans sub using fun n => transitive_neighborhood_subcube S (pointStratum S n)
    (fun x => ⟨open_pointStratum S n x, mem_pointStratum S n x⟩)
  apply sigmaCPClosedQuasiBase_iff_compressed.mpr
  refine ⟨V, hV, ?_⟩
  intro x O hO hx
  obtain ⟨n, W, hW, hxW, hit⟩ := cube_inverse_neighborhood S x O hO hx
  let F := {z | (V n z ∩ W).Nonempty}
  have admiss : ClosedAdmissible (V n) F := by
    intro z hz
    apply disjoint_left.mpr
    rintro y hy ⟨w, hw, hwW⟩
    exact hz ⟨w, trans n z y hy hw, hwW⟩
  refine ⟨n, F, W, isClosed_of_closedAdmissible (V n) (hV n) admiss, hW, hxW, ?_, ?_, admiss⟩
  · intro y hy
    exact ⟨y, (hV n y).2, hy⟩
  · rintro z ⟨w, hw, hwW⟩
    exact hit z ⟨w, sub n z hw, hwW⟩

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

namespace M1M3.StratifiablePunctureBands

open Set Filter
open scoped Topology

variable {X : Type} [t : TopologicalSpace X]

theorem normalSpace (G : ClosedStratification t) : NormalSpace X := by
  let side (A B : Set X) := ⋃ n, G.neigh n A \ closure (G.neigh n B)
  have op {A B : Set X} (hA : IsClosed A) : IsOpen (side A B) :=
    isOpen_iUnion fun n => (G.open_neigh n _ hA).sdiff isClosed_closure
  have within {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
      (dis : Disjoint A B) : A ⊆ side A B := by
    intro x hx
    have ex : ∃ n, x ∉ closure (G.neigh n B) := by
      by_contra! h
      exact disjoint_left.mp dis hx (G.separates B hB ▸ mem_iInter.mpr h)
    obtain ⟨n, miss⟩ := ex
    exact mem_iUnion.mpr ⟨n, G.contains n _ hA hx, miss⟩
  have anti (A : Set X) (hA : IsClosed A) : Antitone (G.neigh · A) :=
    antitone_nat_of_succ_le fun n => G.decreasing n A hA
  constructor
  intro A B hA hB dis
  refine ⟨side A B, side B A, op hA, op hB, within hA hB dis,
    within hB hA dis.symm, disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hy
  rcases le_total n m with le | le
  · exact hn.2 (subset_closure (anti B hB le hm.1))
  · exact hm.2 (subset_closure (anti A hA le hn.1))

end M1M3.StratifiablePunctureBands

namespace M1M3

open Set Filter
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] [T1Space X]

def AmbientClosedDiscrete (D : Set X) : Prop := ∀ B ⊆ D, IsClosed B

end M1M3

namespace M1M3.IrregularitySamples

open Set Filter
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] [T1Space X]

theorem sample_one_row {ι : Type} (S : ClosedStratification t) (A : Set X)
    (F : ι → Set X) (cl : ∀ i, IsClosed (F i)) (cp : IndexedCP F) :
    ∃ D : ℕ → Set X, (∀ l, D l ⊆ A ∧ AmbientClosedDiscrete (D l)) ∧
      ∀ x ∈ A, ∃ l y, y ∈ D l ∧ closedRowProfile F y = closedRowProfile F x := by
  classical
  have spec := closedProfileLayer_spec S F cl cp
  let L (l : ℕ) := closedProfileLayer S F l
  let P (l : ℕ) := {p : Set ι // (A ∩ L l p).Nonempty}
  let mark (l : ℕ) (p : P l) : X := p.property.choose
  have marked (l : ℕ) (p : P l) : mark l p ∈ A ∩ L l p.val := p.property.choose_spec
  let D (l : ℕ) := range (mark l)
  refine ⟨D, ?_, ?_⟩
  · intro l
    refine ⟨?_ , ?_⟩
    · rintro x ⟨p, rfl⟩
      exact (marked l p).1
    · intro B sub
      let E (p : P l) := B ∩ {mark l p}
      have eq : B = ⋃ p, E p := by
        ext x
        constructor
        · intro hx
          obtain ⟨p, rfl⟩ := sub hx
          exact mem_iUnion.mpr ⟨p, hx, rfl⟩
        · intro hx
          obtain ⟨p, hp⟩ := mem_iUnion.mp hx
          exact hp.1
      have lf : LocallyFinite E := by
        intro x
        obtain ⟨V, op, hx, one⟩ := spec.2.2.2 l x
        refine ⟨V, op.mem_nhds hx, Set.Subsingleton.finite ?_⟩
        intro p hp q hq
        obtain ⟨y, hy, hyV⟩ := hp
        obtain ⟨z, hz, hzV⟩ := hq
        have a : p.val = closedRowProfile F x :=
          one p.val ⟨y, (show y = mark l p from hy.2) ▸ (marked l p).2, hyV⟩
        have b : q.val = closedRowProfile F x :=
          one q.val ⟨z, (show z = mark l q from hz.2) ▸ (marked l q).2, hzV⟩
        exact Subtype.ext (a.trans b.symm)
      rw [eq]
      exact lf.isClosed_iUnion (fun p => ((finite_singleton _).subset inter_subset_right).isClosed)
  · intro x hx
    obtain ⟨l, hl⟩ := spec.2.1 x
    let p : P l := ⟨closedRowProfile F x, x, hx, hl⟩
    exact ⟨l, mark l p, mem_range_self _, spec.2.2.1 l p.val _ (marked l p).2⟩

theorem simultaneous_profile_sequences (S : ClosedStratification t) (A : Set X)
    (R : ℕ → Set (Set X)) (rcl : ∀ n F, F ∈ R n → IsClosed F)
    (rcp : ∀ n, IndexedCP (fun F : R n => F.val)) :
    ∃ D : ℕ → ℕ → Set X, (∀ k l, D k l ⊆ A ∧ AmbientClosedDiscrete (D k l)) ∧
      ∃ s : A → ℕ → X, (∀ x k, ∃ l, s x k ∈ D k l) ∧
        (∀ x, Tendsto (s x) atTop (𝓝 x.val)) ∧
        ∀ x k n, n ≤ k → ∀ F ∈ R n, (s x k ∈ F ↔ x.val ∈ F) := by
  classical
  obtain ⟨Q, qcp, qcl, base⟩ := closedQuasiBase_of_closedStratification S
  let I (k : ℕ) := (j : Fin (k+1)) × (Q j.val ⊕ R j.val)
  let F (k : ℕ) (i : I k) : Set X := Sum.elim Subtype.val Subtype.val i.2
  have closed (k : ℕ) (i : I k) : IsClosed (F k i) := by
    obtain ⟨j, b|c⟩ := i
    · exact qcl j.val b.val b.property
    · exact rcl j.val c.val c.property
  have qc (j : ℕ) := (indexedCP_iff_certificate _).mp (qcp j)
  have rc (j : ℕ) := (indexedCP_iff_certificate _).mp (rcp j)
  choose U uopen umem uavoid using qc
  choose W wopen wmem wavoid using rc
  have cp (k : ℕ) : IndexedCP (F k) := by
    apply (indexedCP_iff_certificate _).mpr
    intro x
    let V := ⋂ j : Fin (k+1), U j.val x ∩ W j.val x
    refine ⟨V, isOpen_iInter_of_finite (fun j => (uopen j.val x).inter (wopen j.val x)),
      mem_iInter.mpr (fun j => ⟨umem j.val x, wmem j.val x⟩), ?_⟩
    rintro ⟨j, b|c⟩ bad
    · exact (uavoid j.val x b bad).mono_left
        ((iInter_subset (fun h : Fin (k+1) => U h.val x ∩ W h.val x) j).trans inter_subset_left)
    · exact (wavoid j.val x c bad).mono_left
        ((iInter_subset (fun h : Fin (k+1) => U h.val x ∩ W h.val x) j).trans inter_subset_right)
  choose D ds meet using fun k => sample_one_row S A (F k) (closed k) (cp k)
  choose l s mem same using fun (x : A) k => meet k x.val x.property
  refine ⟨D, ds, s, fun x k => ⟨l x k, mem x k⟩, ?_, ?_⟩
  · intro x
    apply tendsto_nhds.mpr
    intro O op hxO
    obtain ⟨j, B, N, hB, _, hxN, NB, BO⟩ := base x.val O op hxO
    filter_upwards [eventually_ge_atTop j] with k hj
    let i : I k := ⟨⟨j, Nat.lt_succ_of_le hj⟩, Sum.inl ⟨B, hB⟩⟩
    have old : i ∈ closedRowProfile (F k) x.val := NB hxN
    have new : i ∈ closedRowProfile (F k) (s x k) := (same x k).symm ▸ old
    exact BO new
  · intro x k n hn B hB
    let i : I k := ⟨⟨n, Nat.lt_succ_of_le hn⟩, Sum.inr ⟨B, hB⟩⟩
    exact Set.ext_iff.mp (same x k) i

end M1M3.IrregularitySamples

namespace M1M3.SequentialTamano

open Set Filter Topology

variable {X : Type} [t : TopologicalSpace X] {I J : Type*}

def OpenAt (p : X) := {O : Set X // IsOpen O ∧ p ∈ O}

def TamanoAt (p : X) : Prop := ∃ U : OpenAt p → Set X,
  IndexedCP U ∧ ∀ O, IsOpen (U O) ∧ p ∈ closure (U O) ∧ U O ⊆ O.val

end M1M3.SequentialTamano

namespace M1M3.SingleClusterFattening

open Set Filter
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
variable {I J : Type*}

theorem indexedCP_of_padded_layers (S : ClosedStratification t)
    (C : I → Set X) (P A : ℕ → I → Set X) (cc : ∀ i, IsClosed (C i))
    (cp : IndexedCP C) (anchor : ∀ n i, A n i ⊆ C i)
    (bound : ∀ n i, P n i ⊆ S.neigh n (C i))
    (row : ∀ n, IndexedCP fun i => A n i ∪ P n i)
    (rc : ∀ n i, IsClosed (A n i ∪ P n i)) :
    IndexedCP (fun i => C i ∪ ⋃ n, P n i) ∧
    ∀ i, IsClosed (C i ∪ ⋃ n, P n i) := by
  classical
  have subclosed (K : Set I) : IsClosed (⋃ i ∈ K, (C i ∪ ⋃ n, P n i)) := by
    let H := ⋃ i ∈ K, C i
    let R n := ⋃ i ∈ K, (A n i ∪ P n i)
    have hc : IsClosed H := by
      apply closure_eq_iff_isClosed.mp
      rw [show closure H = ⋃ i ∈ K, closure (C i) from cp K]
      simp only [(cc _).closure_eq, H]
    have hr n : IsClosed (R n) := by
      apply closure_eq_iff_isClosed.mp
      rw [show closure (R n) = ⋃ i ∈ K, closure (A n i ∪ P n i) from row n K]
      simp only [(rc n _).closure_eq, R]
    have incl {i : I} (hi : i ∈ K) : C i ⊆ H :=
      fun _ h => mem_iUnion₂.mpr ⟨i, hi, h⟩
    have capped n : R n ⊆ closure (S.neigh n H) := by
      intro x hx
      obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp hx
      apply subset_closure
      exact hit.elim (fun h => S.contains n H hc (incl hi (anchor n i h)))
        (fun h => S.mono n (C i) H (cc i) hc (incl hi) (bound n i h))
    have eq : (⋃ i ∈ K, (C i ∪ ⋃ n, P n i)) = H ∪ ⋃ n, R n := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
        rcases hx with h | h
        · exact Or.inl (incl hi h)
        · obtain ⟨n, hn⟩ := mem_iUnion.mp h
          exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨i, hi, Or.inr hn⟩⟩)
      · rintro (hx | hx)
        · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨i, hi, Or.inl h⟩
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
          obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hn
          exact mem_iUnion₂.mpr ⟨i, hi, h.elim (fun z => Or.inl (anchor n i z))
            (fun z => Or.inr (mem_iUnion.mpr ⟨n, z⟩))⟩
    rw [eq]
    exact closed_of_stratified_closed_layers S H hc R hr capped
  have one (i : I) : IsClosed (C i ∪ ⋃ n, P n i) := by simpa using subclosed {i}
  refine ⟨fun K => ?_, one⟩
  rw [(subclosed K).closure_eq]
  simp only [(one _).closure_eq]

end M1M3.SingleClusterFattening

namespace M1M3.RelativeTamanoWindows

open Set Filter SequentialTamano
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] {I J : Type*}

def PositiveAt (D : Set X) (p : X) : Prop :=
  ∃ H : OpenAt p → Set X, IndexedCP H ∧ ∀ O,
    IsClosed (H O) ∧ p ∈ H O ∧ H O ⊆ O.val ∧ D ∩ H O ⊆ closure (interior (H O))

theorem positiveAt_univ_iff [RegularSpace X] (p : X) :
    PositiveAt univ p ↔ TamanoAt p := by
  classical
  constructor
  · rintro ⟨H, cp, prop⟩
    have eq (O : OpenAt p) : closure (interior (H O)) = H O :=
      subset_antisymm (closure_minimal interior_subset (prop O).1)
        (fun _ h => (prop O).2.2.2 ⟨mem_univ _, h⟩)
    refine ⟨fun O => interior (H O), ?_, fun O =>
      ⟨isOpen_interior, (eq O).symm ▸ (prop O).2.1, interior_subset.trans (prop O).2.2.1⟩⟩
    apply (indexedCP_iff_certificate _).mpr
    intro x
    obtain ⟨V, op, xv, avoid⟩ := (indexedCP_iff_certificate _).mp cp x
    refine ⟨V, op, xv, fun O miss => (avoid O ?_).mono_right interior_subset⟩
    rw [(prop O).1.closure_eq]
    rw [eq O] at miss
    exact miss
  · rintro ⟨U, cp, props⟩
    choose V op pin small using fun O : OpenAt p =>
      (isCompact_singleton (x := p)).exists_isOpen_closure_subset
        (O.property.1.mem_nhdsSet.mpr (singleton_subset_iff.mpr O.property.2))
    let target (O : OpenAt p) : OpenAt p := ⟨V O, op O, pin O (mem_singleton p)⟩
    refine ⟨fun O => closure (U (target O)),
      indexedCP_closures _ (indexedCP_reindex U cp target), fun O =>
      ⟨isClosed_closure, (props _).2.1, (closure_mono (props _).2.2).trans (small O), ?_⟩⟩
    intro x hx
    exact closure_mono (interior_maximal subset_closure (props _).1) hx.2

noncomputable def fillEmpty (A : Set I) (E : A → Set X) (i : I) : Set X := by
  classical
  exact if h : i ∈ A then E ⟨i, h⟩ else ∅

theorem indexedCP_fillEmpty (A : Set I) (E : A → Set X) (cp : IndexedCP E) :
    IndexedCP (fillEmpty A E) := by
  classical
  apply (indexedCP_iff_certificate _).mpr
  intro x
  obtain ⟨V, op, xv, avoid⟩ := (indexedCP_iff_certificate _).mp cp x
  refine ⟨V, op, xv, fun i miss => ?_⟩
  by_cases h : i ∈ A
  · simp only [fillEmpty, dite_eq_left h] at miss ⊢
    exact avoid ⟨i, h⟩ miss
  · simp [fillEmpty, h]

end M1M3.RelativeTamanoWindows

namespace M1M3.RelativeTamanoRows

open Set Filter SequentialTamano RelativeTamanoWindows
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] {I J : Type*}

theorem union_window_rows (W : J → Set X) (E : J → I → Set X) (lf : LocallyFinite W)
    (cp : ∀ j, IndexedCP (E j)) (cl : ∀ j i, IsClosed (E j i))
    (sub : ∀ j i, E j i ⊆ W j) :
    IndexedCP (fun i => ⋃ j, E j i) ∧ ∀ i, IsClosed (⋃ j, E j i) := by
  have closed i : IsClosed (⋃ j, E j i) :=
    (lf.subset (fun j => sub j i)).isClosed_iUnion (fun j => cl j i)
  refine ⟨fun A => ?_, closed⟩
  let F j := ⋃ i ∈ A, E j i
  have cF j : IsClosed (F j) := isClosed_subunion_of_indexedCP _ (cl j) (cp j) A
  have fW j : F j ⊆ W j := iUnion₂_subset fun i _ => sub j i
  have swap : (⋃ i ∈ A, ⋃ j, E j i) = ⋃ j, F j := by
    ext x
    simp only [F, mem_iUnion]
    tauto
  simp only [(closed _).closure_eq]
  rw [swap, ((lf.subset fW).isClosed_iUnion cF).closure_eq]

theorem sample_windows [T1Space X] (G : ClosedStratification t)
    (T : Set X) (cd : AmbientClosedDiscrete T) :
    ∃ W : T → Set X, LocallyFinite W ∧ ∀ s, IsOpen (W s) ∧ s.val ∈ W s := by
  let F (s : T) : Set X := {s.val}
  have lf : LocallyFinite F := by
    intro x
    let B := T \ {x}
    have cB : IsClosed B := cd B sdiff_subset
    refine ⟨Bᶜ, cB.isOpen_compl.mem_nhds (fun h => h.2 rfl), Set.Subsingleton.finite ?_⟩
    rintro a ⟨u, ua, ub⟩ b ⟨v, vb, vc⟩
    have eu : u = a.val := ua
    have ev : v = b.val := vb
    subst u v
    have ax : a.val = x := by
      by_contra h
      exact ub ⟨a.property, h⟩
    have bx : b.val = x := by
      by_contra h
      exact vc ⟨b.property, h⟩
    exact Subtype.ext (ax.trans bx.symm)
  have dis a b (ne : a ≠ b) : Disjoint (F a) (F b) :=
    disjoint_singleton.mpr (fun e => ne (Subtype.ext e))
  obtain ⟨W, fl, hw⟩ := stratification_expand_disjoint_closed G F
    (fun _ => isClosed_singleton) lf dis
  exact ⟨W, fl, fun s => ⟨(hw s).1, (hw s).2 (mem_singleton _)⟩⟩

theorem sample_closed_profiles [T1Space X] (G : ClosedStratification t)
    (A : Set X) (F : I → Set X) (cl : ∀ i, IsClosed (F i)) (cp : IndexedCP F) :
    ∃ T : ℕ → Set X, (∀ n, T n ⊆ A ∧ AmbientClosedDiscrete (T n)) ∧
      ∀ i, A ∩ F i ⊆ closure ((⋃ n, T n) ∩ F i) := by
  classical
  let R (_ : ℕ) := range F
  have rc n H (h : H ∈ R n) : IsClosed H := by obtain ⟨i, rfl⟩ := h; exact cl i
  obtain ⟨L, props, s, mem, lim, profile⟩ :=
    IrregularitySamples.simultaneous_profile_sequences G A R rc (fun _ => indexedCP_range F cp)
  let T (n : ℕ) := L n.unpair.1 n.unpair.2
  refine ⟨T, fun n => props _ _, fun i x hx => ?_⟩
  let a : A := ⟨x, hx.1⟩
  apply mem_closure_of_tendsto (lim a)
  apply Filter.Eventually.of_forall
  intro k
  obtain ⟨l, ml⟩ := mem a k
  refine ⟨mem_iUnion.mpr ⟨Nat.pair k l, ?_⟩,
    (profile a k 0 (Nat.zero_le k) (F i) (mem_range_self i)).2 hx.2⟩
  simpa only [T, Nat.unpair_pair] using ml

theorem repair_in_open [T1Space X] (G : ClosedStratification t)
    (D A : Set X) (positive : ∀ a ∈ A, PositiveAt (insert a D) a)
    (F O : I → Set X) (cl : ∀ i, IsClosed (F i)) (cp : IndexedCP F)
    (op : ∀ i, IsOpen (O i)) (inside : ∀ i, A ∩ F i ⊆ O i) :
    ∃ L : I → Set X, IndexedCP L ∧ ∀ i, IsClosed (L i) ∧ F i ⊆ L i ∧ L i ⊆ F i ∪ O i ∧
      D ∩ (L i \ closure (interior (L i))) ⊆
        (F i \ closure (interior (F i))) \ closure (A ∩ F i) := by
  classical
  obtain ⟨T, td, approx⟩ := sample_closed_profiles G A F cl cp
  choose W lf hw using fun n => sample_windows G (T n) (td n).2
  choose H cpH hs using fun n (s : T n) => positive s.val ((td n).1 s.property)
  let B n (s : T n) := {i | s.val ∈ F i}
  let target n (s : T n) (i : B n s) : OpenAt s.val :=
    ⟨W n s ∩ (O i.val ∩ G.neigh n (F i.val)),
      (hw n s).1.inter ((op _).inter (G.open_neigh _ _ (cl _))),
      (hw n s).2, inside _ ⟨(td n).1 s.property, i.property⟩, G.contains _ _ (cl _) i.property⟩
  let E n (s : T n) := fillEmpty (B n s) (fun i => H n s (target n s i))
  have ec n (s : T n) i : IsClosed (E n s i) := by
    by_cases h : i ∈ B n s
    · simpa only [E, fillEmpty, dite_eq_left h] using (hs n s (target n s ⟨i, h⟩)).1
    · simp [E, fillEmpty, h]
  have ecp n (s : T n) : IndexedCP (E n s) :=
    indexedCP_fillEmpty _ _ (indexedCP_reindex _ (cpH n s) (target n s))
  have ef n (s : T n) i : E n s i ⊆ W n s ∩ (O i ∩ G.neigh n (F i)) := by
    by_cases h : i ∈ B n s
    · simpa only [E, fillEmpty, dite_eq_left h] using (hs n s (target n s ⟨i, h⟩)).2.2.1
    · simp [E, fillEmpty, h]
  have er n (s : T n) i : insert s.val D ∩ E n s i ⊆ closure (interior (E n s i)) := by
    by_cases h : i ∈ B n s
    · simpa only [E, fillEmpty, dite_eq_left h] using (hs n s (target n s ⟨i, h⟩)).2.2.2
    · simp [E, fillEmpty, h]
  let P n i := ⋃ s : T n, E n s i
  have pr n := union_window_rows (W n) (E n) (lf n) (ecp n) (ec n)
    (fun s i => (ef n s i).trans inter_subset_left)
  have pt n i : P n i ⊆ O i ∩ G.neigh n (F i) :=
    iUnion_subset (fun s => (ef n s i).trans inter_subset_right)
  let L i := F i ∪ ⋃ n, P n i
  have eL n (s : T n) i : E n s i ⊆ L i :=
    (subset_iUnion (fun a : T n => E n a i) s).trans
      ((subset_iUnion (P · i) n).trans subset_union_right)
  have rL n (s : T n) i : insert s.val D ∩ E n s i ⊆ closure (interior (L i)) :=
    (er n s i).trans (closure_mono (interior_mono (eL n s i)))
  obtain ⟨row, closed⟩ := SingleClusterFattening.indexedCP_of_padded_layers G F P
    (fun _ _ => ∅) cl cp (fun _ _ => empty_subset _)
    (fun n i => (pt n i).trans inter_subset_right)
    (by simpa only [empty_union] using (fun n => (pr n).1))
    (by simpa only [empty_union] using (fun n => (pr n).2))
  have mark i : (⋃ n, T n) ∩ F i ⊆ closure (interior (L i)) := by
    rintro x ⟨xt, xf⟩
    obtain ⟨n, xn⟩ := mem_iUnion.mp xt
    let s : T n := ⟨x, xn⟩
    have h : i ∈ B n s := xf
    have inE : x ∈ E n s i := by
      simpa only [E, fillEmpty, dite_eq_left h] using (hs n s (target n s ⟨i, h⟩)).2.1
    exact rL n s i ⟨Or.inl rfl, inE⟩
  refine ⟨L, row, fun i => ⟨closed i, subset_union_left,
    union_subset_union Subset.rfl (iUnion_subset fun n => (pt n i).trans inter_subset_left), ?_⟩⟩
  rintro x ⟨xd, xL, bad⟩
  have xf : x ∈ F i := by
    rcases xL with f | tail
    · exact f
    · obtain ⟨n, xn⟩ := mem_iUnion.mp tail
      obtain ⟨s, xs⟩ := mem_iUnion.mp xn
      exact (bad (rL n s i ⟨Or.inr xd, xs⟩)).elim
  have aL : A ∩ F i ⊆ closure (interior (L i)) :=
    (approx i).trans (closure_minimal (mark i) isClosed_closure)
  exact ⟨⟨xf, fun old => bad (closure_mono
    (interior_mono (show F i ⊆ L i from subset_union_left)) old)⟩,
    fun h => bad (closure_minimal aL isClosed_closure h)⟩

theorem repair_closed_row [T1Space X] (G : ClosedStratification t)
    (D A : Set X) (ad : A ⊆ D) (positive : ∀ a ∈ A, PositiveAt D a)
    (F O : I → Set X) (cl : ∀ i, IsClosed (F i)) (cp : IndexedCP F)
    (op : ∀ i, IsOpen (O i)) (inside : ∀ i, F i ⊆ O i) :
    ∃ L : I → Set X, IndexedCP L ∧ ∀ i, IsClosed (L i) ∧ F i ⊆ L i ∧ L i ⊆ O i ∧
      D ∩ (L i \ closure (interior (L i))) ⊆
        (F i \ closure (interior (F i))) \ closure (A ∩ F i) := by
  obtain ⟨L, c, h⟩ := repair_in_open G D A (fun a ha => by
    rw [insert_eq_of_mem (ad ha)]
    exact positive a ha) F O cl cp op (fun i => inter_subset_right.trans (inside i))
  exact ⟨L, c, fun i => ⟨(h i).1, (h i).2.1,
    (h i).2.2.1.trans (union_subset (inside i) Subset.rfl), (h i).2.2.2⟩⟩

end M1M3.RelativeTamanoRows

namespace M1M3.RelativeTamanoBase

open Set Filter SequentialTamano RelativeTamanoWindows RelativeTamanoRows
open scoped Topology

variable {X : Type} [t : TopologicalSpace X] {I : Type*}

def HasLayerQuasiBase (D : Set X) : Prop :=
  ∃ Q : ℕ → Set (Set X),
    (∀ n, IndexedCP (fun F : Q n => F.val)) ∧
    (∀ n F, F ∈ Q n → IsClosed F ∧ D ∩ F ⊆ closure (interior F)) ∧
    ∀ x O, IsOpen O → x ∈ O →
      ∃ n F, F ∈ Q n ∧ x ∈ interior F ∧ F ⊆ O

theorem layerQuasiBase_of_positive [T1Space X] (G : ClosedStratification t)
    (D : Set X) (good : ∀ x ∈ D, PositiveAt D x) : HasLayerQuasiBase D := by
  classical
  obtain ⟨Q, cpQ, clQ, base⟩ := closedQuasiBase_of_closedStratification G
  let J n := {a : Q n × Set X // IsOpen a.2 ∧ a.1.val ⊆ a.2}
  let F n (i : J n) := i.val.1.val
  let O n (i : J n) := i.val.2
  choose L cp property using fun n => repair_closed_row G D D Subset.rfl good
    (F n) (O n) (fun i => clQ n _ i.val.1.property)
    (indexedCP_reindex _ (cpQ n) (fun i : J n => i.val.1))
    (fun i => i.property.1) (fun i => i.property.2)
  refine ⟨fun n => range (L n), fun n => indexedCP_range _ (cp n), ?_, ?_⟩
  · rintro n E ⟨i, rfl⟩
    refine ⟨(property n i).1, ?_⟩
    rintro x ⟨xd, xL⟩
    by_contra bad
    have hit := (property n i).2.2.2 ⟨xd, xL, bad⟩
    exact hit.2 (subset_closure ⟨xd, hit.1.1⟩)
  · intro x U op xu
    obtain ⟨n, P, N, pQ, no, xn, NP, PU⟩ := base x U op xu
    let i : J n := ⟨(⟨P, pQ⟩, U), op, PU⟩
    exact ⟨n, L n i, mem_range_self _, interior_maximal (NP.trans (property n i).2.1) no xn,
      (property n i).2.2.1⟩

theorem sigmaCPBase_of_full_layer (layer : HasLayerQuasiBase (univ : Set X)) :
    HasSigmaCPBase (X := X) := by
  classical
  obtain ⟨Q, cp, props, base⟩ := layer
  let U n (e : Q n) := interior e.val
  have eq n (e : Q n) : closure (U n e) = e.val :=
    subset_antisymm (closure_minimal interior_subset (props n _ e.property).1)
      (fun _ h => (props n _ e.property).2 ⟨mem_univ _, h⟩)
  have cu n : IndexedCP (U n) := by
    apply (indexedCP_iff_certificate _).mpr
    intro x
    obtain ⟨V, op, xv, avoid⟩ := (indexedCP_iff_certificate _).mp (cp n) x
    refine ⟨V, op, xv, fun e miss => (avoid e ?_).mono_right interior_subset⟩
    rw [(props n _ e.property).1.closure_eq]
    rwa [eq n e] at miss
  refine ⟨fun n => range (U n), fun n => indexedCP_range _ (cu n), ?_, ?_⟩
  · rintro n E ⟨i, rfl⟩
    exact isOpen_interior
  · intro x O op xo
    obtain ⟨n, F, qF, xi, fo⟩ := base x O op xo
    let e : Q n := ⟨F, qF⟩
    exact ⟨n, U n e, mem_range_self _, xi, interior_subset.trans fo⟩

theorem sigmaCPBase_of_tamanoAt [T1Space X] (G : ClosedStratification t)
    (good : ∀ p : X, TamanoAt p) : HasSigmaCPBase (X := X) := by
  let : T4Space X := { toNormalSpace := StratifiablePunctureBands.normalSpace G }
  exact sigmaCPBase_of_full_layer (layerQuasiBase_of_positive G univ
    (fun p _ => (positiveAt_univ_iff p).mpr (good p)))

end M1M3.RelativeTamanoBase


end ClosedImage357
