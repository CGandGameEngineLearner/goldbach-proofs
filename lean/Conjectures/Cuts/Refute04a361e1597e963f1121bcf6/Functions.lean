import Mathlib

/-
Copyright (c) 2026 Yoshito Ishiki. All rights reserved.
Released under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Authors: Yoshito Ishiki
Upstream proofs written with Codex, GPT-6, under the direction of Yoshito Ishiki.
DRMacIver/topology-by-example at b0b1d7c59e0a3b35cf52c17fec2054b8d3daee02
lean/TopologyByExample/OpenProblems/Resolved/CompactOpenFunctions
Parameters, Networks, Approximation, Nagami, Perfect.
Adapted to version 4.36.0, selected and combined declarations, changed imports,
namespace and library names, and specialized the result to the finite cover definition.
The compact parameter argument draws on K. Tamano, Topology Proceedings 32 (2008), 277–290.
-/

noncomputable section
namespace Book357


namespace M1M3.SequentialBoxModel

open Set Filter Topology

abbrev Cube := ℕ → ℕ∞

structure Code where

  out : Cube
  finite : ∃ n : ℕ, ∀ i, n ≤ i → out i = ⊤

theorem Code.ext_fun {x y : Code} (h : ∀ i, x.out i = y.out i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

def stage (n : ℕ) (q : Cube) : Code :=
  ⟨fun i => if i < n then q i else ⊤, n, fun _ hi => ite_eq_right (not_lt.mpr hi)⟩

def origin : Code := ⟨fun _ => ⊤, 0, fun _ _ => rfl⟩

instance : TopologicalSpace Code where
  IsOpen O := ∀ n, IsOpen (stage n ⁻¹' O)
  isOpen_univ := fun _ => isOpen_univ
  isOpen_inter := fun U V hu hv n => (hu n).inter (hv n)
  isOpen_sUnion := by
    intro S hs n
    rw [preimage_sUnion]
    exact isOpen_biUnion fun u hu => hs u hu n

theorem stage_continuous (n : ℕ) : Continuous (stage n) :=
  ⟨fun _ h => h n⟩

instance sequential : SequentialSpace Code where
  isClosed_of_seq := by
    intro A h
    apply isOpen_compl_iff.mp
    intro n
    exact ((h.preimage (stage_continuous n).seqContinuous).isClosed).isOpen_compl

def box (b : ℕ → ℕ) : Set Code := {z | ∀ i, (b i : ℕ∞) ≤ z.out i}

theorem origin_mem (b : ℕ → ℕ) : origin ∈ box b := fun _ => le_top

private theorem open_tail (k : ℕ) : IsOpen (Ici (k : ℕ∞)) := by
  cases k with
  | zero => simp
  | succ k =>
    have eq : Ici ((k+1 : ℕ) : ℕ∞) = Ioi (k : ℕ∞) := by
      ext a
      cases a using ENat.recTopCoe with
      | top => simp
      | coe j => exact
          (ENat.natCast_le_natCast.trans (Nat.succ_le_iff)).trans ENat.natCast_lt_natCast.symm
    rw [eq]
    exact isOpen_Ioi

theorem box_open (b : ℕ → ℕ) : IsOpen (box b) := by
  intro n
  have eq : stage n ⁻¹' box b =
      ⋂ i : Fin n, (fun q : Cube => q i.val) ⁻¹' Ici (b i.val : ℕ∞) := by
    ext q
    simp only [mem_preimage, mem_iInter, mem_Ici]
    constructor
    · intro h i
      simpa [stage, i.isLt] using h i.val
    · intro h i
      by_cases hi : i < n
      · simpa [stage, hi] using h ⟨i, hi⟩
      · simp [stage, hi]
  rw [eq]
  exact isOpen_iInter_of_finite fun i => (open_tail _).preimage (continuous_apply i.val)

private theorem lower_tail {V : Set ℕ∞} (vo : IsOpen V) (vt : ⊤ ∈ V) :
    ∃ k : ℕ, Ici (k : ℕ∞) ⊆ V := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (ENat.tendsto_natCast_nhds_top (vo.mem_nhds vt))
  refine ⟨k, ?_⟩
  intro a ha
  cases a using ENat.recTopCoe with
  | top => exact vt
  | coe j => exact hk j (ENat.natCast_le_natCast.mp ha)

def prefixGood (O : Set Code) (n : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ q : Cube, (∀ i < n, (b i : ℕ∞) ≤ q i) → stage n q ∈ O

private theorem extend_good {O : Set Code} (ho : IsOpen O) (n : ℕ) (b : ℕ → ℕ)
    (good : prefixGood O n b) :
    ∃ k, prefixGood O (n + 1) (Function.update b n k) := by
  let A : Set Cube := ⋂ i : Fin n, (fun q : Cube => q i.val) ⁻¹' Ici (b i.val : ℕ∞)
  have ca : IsCompact A := (isClosed_iInter fun i : Fin n =>
    isClosed_Ici.preimage (continuous_apply i.val)).isCompact
  let ins : Cube × ℕ∞ → Cube := fun p => Function.update p.1 n p.2
  have ci : Continuous ins := by
    apply continuous_pi
    intro i
    by_cases h : i = n
    · subst i
      simpa [ins] using (continuous_snd : Continuous (fun p : Cube × ℕ∞ => p.2))
    · simpa [ins, Function.update_of_ne h, Function.comp_def] using
        ((continuous_apply i).comp (continuous_fst : Continuous (fun p : Cube × ℕ∞ => p.1)))
  have fits : A ×ˢ ({⊤} : Set ℕ∞) ⊆ ins ⁻¹' (stage (n + 1) ⁻¹' O) := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    have et : t = ⊤ := ht
    subst t
    have same : stage (n + 1) (ins (q, ⊤)) = stage n q := by
      apply Code.ext_fun; intro i
      by_cases il : i < n
      · change (if i < n + 1 then ins (q, ⊤) i else ⊤) = (if i < n then q i else ⊤)
        rw [ite_eq_left (Nat.lt_succ_of_lt il), ite_eq_left il]
        exact Function.update_of_ne il.ne _ _
      · by_cases ie : i = n
        · subst i
          simp [stage, ins]
        · have ih : ¬i < n + 1 := by omega
          change (if i < n + 1 then ins (q, ⊤) i else ⊤) = (if i < n then q i else ⊤)
          rw [ite_eq_right ih, ite_eq_right il]
    change stage (n + 1) (ins (q, ⊤)) ∈ O
    rw [same]
    exact good q fun i hi => mem_iInter.mp hq ⟨i, hi⟩
  obtain ⟨U, V, _, vo, au, tv, uv⟩ := generalized_tube_lemma ca isCompact_singleton
    ((ho (n + 1)).preimage ci) fits
  obtain ⟨k, hk⟩ := lower_tail vo (tv (mem_singleton _))
  refine ⟨k, fun q hq => ?_⟩
  have qa : q ∈ A := mem_iInter.mpr fun i => by
    simpa [Function.update_of_ne i.isLt.ne] using hq i.val (Nat.lt_succ_of_lt i.isLt)
  have qn : (k : ℕ∞) ≤ q n := by simpa using hq n (Nat.lt_succ_self n)
  have z := uv (show (q, q n) ∈ U ×ˢ V from ⟨au qa, hk qn⟩)
  simpa [ins] using z

theorem open_contains_box {O : Set Code} (ho : IsOpen O) (hz : origin ∈ O) :
    ∃ b, box b ⊆ O := by
  classical
  have start : prefixGood O 0 (fun _ => 0) := by
    intro q _
    have zero : stage 0 q = origin := by apply Code.ext_fun; intro i; simp [stage, origin]
    exact zero ▸ hz
  let states : (n : ℕ) → {b : ℕ → ℕ // prefixGood O n b} :=
    Nat.rec ⟨_, start⟩ (fun n prev =>
      ⟨Function.update prev.val n (extend_good ho n prev.val prev.property).choose,
       (extend_good ho n prev.val prev.property).choose_spec⟩)
  let b (i : ℕ) := (states (i+1)).val i
  have agree (j i : ℕ) (hi : i < j) : (states j).val i = b i := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with il | rfl
      · change Function.update (states j).val j _ i = b i
        rw [Function.update_of_ne il.ne]
        exact ih il
      · rfl
  refine ⟨b, ?_⟩
  intro z hz'
  obtain ⟨n, tail⟩ := z.finite
  have ok := (states n).property z.out (fun i hi => by rw [agree n i hi]; exact hz' i)
  have same : stage n z.out = z := by
    apply Code.ext_fun; intro i
    by_cases h : i < n
    · simp [stage, h]
    · simp [stage, h, tail i (not_lt.mp h)]
  exact same ▸ ok

theorem origin_closure_iff {A : Set Code} :
    origin ∈ closure A ↔ ∀ b : ℕ → ℕ, ∃ z ∈ A, z ∈ box b := by
  rw [mem_closure_iff]
  constructor
  · intro h b
    obtain ⟨z, hb, ha⟩ := h (box b) (box_open b) (origin_mem b)
    exact ⟨z, ha, hb⟩
  · intro h O ho hz
    obtain ⟨b, hb⟩ := open_contains_box ho hz
    obtain ⟨z, za, zb⟩ := h b
    exact ⟨z, hb zb, za⟩

end M1M3.SequentialBoxModel

namespace M1M3.OpenParameterTrace

open Set Filter Topology M1M3.SequentialBoxModel

abbrev Param := ℕ → ℕ

theorem cylinder_in_open {O : Set Param} (ho : IsOpen O) {a : Param} (ha : a ∈ O) :
    ∃ n, PiNat.cylinder a n ⊆ O := by
  obtain ⟨_, ⟨v, n, rfl⟩, hav, hv⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open ha ho
  exact ⟨n, (PiNat.mem_cylinder_iff_eq.mp hav).symm ▸ hv⟩

variable {X : Type*}

def Safe (U : Param → Set X) (y : X) (a : Param) (n : ℕ) : Prop :=
  ∀ b : Param, (∀ i < n, b i ≤ a i) → y ∈ U b

theorem finite_safe {U : Param → Set X} (anti : Antitone U)
    (sections : ∀ y, IsOpen {a | y ∈ U a}) {y : X} {a : Param} (hy : y ∈ U a) :
    ∃ n, Safe U y a n := by
  obtain ⟨n, hn⟩ := cylinder_in_open (sections y) hy
  refine ⟨n, fun b hb => ?_⟩
  let c : Param := fun i => if i < n then a i else b i
  have hc : c ∈ PiNat.cylinder a n := PiNat.mem_cylinder_iff.mpr
    (fun i hi => ite_eq_left hi)
  have hb' : b ≤ c := by
    intro i
    by_cases h : i < n
    · simpa [c, h] using hb i h
    · simp [c, h]
  exact anti hb' (hn hc)

def prefixCode (a : Param) (n : ℕ) : Code := stage n (fun i => (a i : ℕ∞))

theorem prefix_mem_box {a b : Param} {n : ℕ} :
    prefixCode a n ∈ box b ↔ ∀ i < n, b i ≤ a i := by
  constructor
  · intro hb i hi
    have h := hb i
    change (b i : ℕ∞) ≤ (if i < n then (a i : ℕ∞) else ⊤) at h
    rw [ite_eq_left hi] at h
    exact ENat.natCast_le_natCast.mp h
  · intro h i
    change (b i : ℕ∞) ≤ (if i < n then (a i : ℕ∞) else ⊤)
    split_ifs with hi
    · exact ENat.natCast_le_natCast.mpr (h i hi)
    · exact le_top

def labels (U : Param → Set X) (A : Set X) : Set (Code × X) :=
  {p | p.2 ∈ A ∧ ∃ a n, p.1 = prefixCode a n ∧ Safe U p.2 a n}

theorem origin_in_label_closure {U : Param → Set X} {A : Set X} (anti : Antitone U)
    (sections : ∀ y, IsOpen {a | y ∈ U a}) (hit : ∀ a, (A ∩ U a).Nonempty) :
    origin ∈ closure (Prod.fst '' labels U A) := by
  apply origin_closure_iff.mpr
  intro b
  obtain ⟨y, ya, yb⟩ := hit b
  obtain ⟨n, hn⟩ := finite_safe anti sections yb
  have member : (prefixCode b n, y) ∈ labels U A := ⟨ya, b, n, rfl, hn⟩
  exact ⟨prefixCode b n, ⟨_, member, rfl⟩, prefix_mem_box.mpr (fun _ _ => le_rfl)⟩

theorem box_forces_label {U : Param → Set X} {A : Set X} {z : Code} {y : X}
    (label : (z, y) ∈ labels U A) {b : Param} (hz : z ∈ box b) : y ∈ A ∩ U b := by
  obtain ⟨ya, a, n, rz, hn⟩ := label
  change z = prefixCode a n at rz
  rw [rz] at hz
  exact ⟨ya, hn b (prefix_mem_box.mp hz)⟩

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

namespace M1M3.SequentialColorCapture

open Set Filter Topology

variable {Z M : Type*} [TopologicalSpace Z] [MetricSpace M]

noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

theorem narrow_union_closure {c : ℕ → M} {m : M} (hc : Tendsto c atTop (𝓝 m))
    (F : ℕ → Set M) (hf : ∀ n, F n ⊆ Metric.ball (c n) (radius n)) :
    closure (⋃ n, F n) ⊆ insert m (⋃ n, closure (F n)) := by
  intro y hy
  by_cases eq : y = m
  · exact Or.inl eq
  · right
    let r := dist y m / 3
    have hr : 0 < r := div_pos (dist_pos.mpr eq) (by norm_num)
    have hc' : ∀ᶠ n : ℕ in atTop, c n ∈ Metric.ball m r := hc (Metric.ball_mem_nhds m hr)
    have hrad : ∀ᶠ n : ℕ in atTop, radius n < r :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hr)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc'.and hrad)
    let early := ⋃ i : Fin N, closure (F i.val)
    have closed : IsClosed (Metric.closedBall m (2*r) ∪ early) :=
      Metric.isClosed_closedBall.union (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
    have bound : (⋃ n, F n) ⊆ Metric.closedBall m (2*r) ∪ early := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      by_cases hne : n < N
      · exact Or.inr (mem_iUnion.mpr ⟨⟨n, hne⟩, subset_closure hn⟩)
      · obtain ⟨cn, rn⟩ := hN n (not_lt.mp hne)
        have h1 := Metric.mem_ball.mp (hf n hn)
        have h2 : dist (c n) m < r := Metric.mem_ball.mp cn
        have h3 := dist_triangle x (c n) m
        exact Or.inl (Metric.mem_closedBall.mpr (by linarith))
    rcases closure_minimal bound closed hy with bad | he
    · have hbad := Metric.mem_closedBall.mp bad
      dsimp [r] at hbad
      exfalso
      linarith [dist_pos.mpr eq]
    · obtain ⟨i, hi⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨i.val, hi⟩

def captured (R : Set (Z × M)) : Set (Z × M) :=
  {p | ∃ S ⊆ R, p ∈ closure S ∧ (closure (Prod.snd '' S)).Countable}

theorem subset_captured (R : Set (Z × M)) : R ⊆ captured R := by
  intro p hp
  refine ⟨{p}, singleton_subset_iff.mpr hp, subset_closure (mem_singleton p), ?_⟩
  simp

theorem captured_seqClosed (R : Set (Z × M)) : IsSeqClosed (captured R) := by
  classical
  intro p a hp ht
  choose S hR hs hcount using hp
  let V (n : ℕ) := (Prod.snd : Z × M → M) ⁻¹' Metric.ball (p n).2 (radius n)
  let T (n : ℕ) := S n ∩ V n
  have ht' (n : ℕ) : p n ∈ closure (T n) :=
    (Metric.isOpen_ball.preimage continuous_snd).closure_inter
      ⟨hs n, Metric.mem_ball_self (radius_pos n)⟩
  have part (n : ℕ) : T n ⊆ S n := inter_subset_left
  have un : (⋃ n, T n) ⊆ R := iUnion_subset fun n => (part n).trans (hR n)
  have limit' : a ∈ closure (⋃ n, T n) :=
    isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n =>
      closure_mono (subset_iUnion T n) (ht' n))
  have small (n : ℕ) : Prod.snd '' T n ⊆ Metric.ball (p n).2 (radius n) := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2
  have hcnt (n : ℕ) : (closure (Prod.snd '' T n)).Countable :=
    (hcount n).mono (closure_mono (image_mono (part n)))
  refine ⟨⋃ n, T n, un, limit', ?_⟩
  rw [image_iUnion]
  exact ((countable_iUnion hcnt).insert a.2).mono
    (narrow_union_closure (continuous_snd.continuousAt.tendsto.comp ht)
      (fun n => Prod.snd '' T n) small)

theorem projection_closed [SequentialSpace Z] [CompactSpace M] (R : Set (Z × M)) :
    IsClosed (Prod.fst '' captured R) := by
  apply IsSeqClosed.isClosed
  intro z x hz hx
  choose q hq he using hz
  obtain ⟨m, φ, inc, hm⟩ := SeqCompactSpace.tendsto_subseq (fun n => (q n).2)
  have h1 : Tendsto (fun n => (q (φ n)).1) atTop (𝓝 x) := by
    simpa only [he, Function.comp_def] using hx.comp inc.tendsto_atTop
  have h2 : Tendsto (fun n => q (φ n)) atTop (𝓝 (x, m)) :=
    h1.prodMk_nhds hm
  exact ⟨(x, m), captured_seqClosed R (fun n => hq (φ n)) h2, rfl⟩

theorem capture_at_projection [SequentialSpace Z] [CompactSpace M]
    (R : Set (Z × M)) {x : Z} (hx : x ∈ closure (Prod.fst '' R)) :
    ∃ m, ∃ S ⊆ R, (x, m) ∈ closure S ∧ (closure (Prod.snd '' S)).Countable := by
  obtain ⟨⟨z, m⟩, hc, eq⟩ :=
    closure_minimal (image_mono (subset_captured R)) (projection_closed R) hx
  change z = x at eq
  subst z
  exact ⟨m, hc⟩

end M1M3.SequentialColorCapture

namespace M1M3.ScatteredTraceWitness

open Set Filter Topology M1M3.SequentialBoxModel M1M3.OpenParameterTrace
open M1M3.SequentialColorCapture

variable {X M : Type*} [TopologicalSpace X] [MetricSpace M]

def ScatteredOn (K : Set X) : Prop :=
  ∀ D ⊆ K, D.Nonempty → ∃ x ∈ D, ∃ U ∈ 𝓝 x, ∀ y ∈ D, y ∈ U → y = x

private theorem cantor_not_countable : ¬Countable (ℕ → Bool) := by
  intro h
  let := h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have bad := congrFun hn n
  cases hval : f n n <;> simp [hval] at bad

theorem countable_closed_scattered [CompleteSpace M] {K : Set M}
    (hk : IsClosed K) (hc : K.Countable) : ScatteredOn K := by
  classical
  intro D hd hne
  have np : ¬Preperfect D := by
    intro hp
    obtain ⟨f, ff, _, inj⟩ := hp.perfect_closure.exists_nat_bool_injection
      (hne.mono subset_closure)
    let g (b : ℕ → Bool) : K := ⟨f b, closure_minimal hd hk (ff (mem_range_self b))⟩
    have gi : Function.Injective g := fun _ _ eq => inj (congrArg Subtype.val eq)
    let : Countable K := hc
    exact cantor_not_countable gi.countable
  rw [preperfect_iff_nhds] at np
  push Not at np
  obtain ⟨x, hx, U, hu, iso⟩ := np
  exact ⟨x, hx, U, hu, fun y hy yu => iso y ⟨yu, hy⟩⟩

theorem scattered_pullback {K : Set M} {S : Set X} (e : X → M)
    (ce : Continuous e) (ie : Function.Injective e)
    (hs : S ⊆ e ⁻¹' K) (hk : ScatteredOn K) : ScatteredOn S := by
  intro D dd dne
  obtain ⟨_, ⟨x, dx, rfl⟩, U, hu, iso⟩ := hk (e '' D)
    (fun _ ⟨y, hy, h⟩ => h ▸ hs (dd hy)) (dne.image e)
  exact ⟨x, dx, e ⁻¹' U, ce.continuousAt hu, fun y dy uy => ie (iso (e y) ⟨y, dy, rfl⟩ uy)⟩

theorem closed_scattered_witness [CompactSpace M] (e : X → M) (ce : Continuous e)
    (ie : Function.Injective e) {U : Param → Set X} {x : X} {A : Set X}
    (anti : Antitone U) (sections : ∀ y, IsOpen {a | y ∈ U a})
    (hit : ∀ a, (A ∩ U a).Nonempty)
    (refineU : ∀ O ∈ 𝓝 x, ∃ a, U a ⊆ O) :
    ∃ S ⊆ A, x ∈ closure S ∧ (closure S).Countable ∧ ScatteredOn (closure S) := by
  classical
  let R : Set (Code × M) := {p | ∃ y, (p.1, y) ∈ labels U A ∧ e y = p.2}
  have support : Prod.fst '' labels U A ⊆ Prod.fst '' R := by
    rintro _ ⟨⟨z, y⟩, hl, rfl⟩
    exact ⟨(z, e y), ⟨y, hl, rfl⟩, rfl⟩
  have hz := closure_mono support (origin_in_label_closure anti sections hit)
  obtain ⟨c, Q, qr, hq, hc⟩ := capture_at_projection R hz
  let S : Set X := {y | ∃ z, (z, e y) ∈ Q ∧ (z, y) ∈ labels U A}
  have sa : S ⊆ A := by
    rintro y ⟨z, _, hl⟩
    exact hl.1
  have hxs : x ∈ closure S := by
    apply mem_closure_iff.mpr
    intro O ho hx
    obtain ⟨h, sub⟩ := refineU O (ho.mem_nhds hx)
    obtain ⟨⟨z, m⟩, hb, memQ⟩ := mem_closure_iff.mp hq
      (box h ×ˢ (univ : Set M)) ((box_open h).prod isOpen_univ) ⟨origin_mem h, mem_univ c⟩
    obtain ⟨y, hl, hy⟩ := qr memQ
    change e y = m at hy
    subst m
    exact ⟨y, sub (box_forces_label hl hb.1).2, z, memQ, hl⟩
  have sc : S ⊆ e ⁻¹' closure (Prod.snd '' Q) := by
    rintro y ⟨z, hz', _⟩
    exact subset_closure ⟨(z, e y), hz', rfl⟩
  have cs := closure_minimal sc (isClosed_closure.preimage ce)
  exact ⟨S, sa, hxs, (hc.preimage ie).mono cs,
    scattered_pullback e ce ie cs (countable_closed_scattered isClosed_closure hc)⟩

theorem weak_approximation [RegularSpace X] {S A : Set X} {x : X}
    (sa : S ⊆ A) (xs : x ∈ closure S) (xa : x ∉ A) (sc : ScatteredOn (closure S)) :
    ∃ B ⊆ A, ∃ q, closure B \ A = {q} := by
  obtain ⟨q, hq, U, hu, iso⟩ := sc (closure S \ A) sdiff_subset ⟨x, xs, xa⟩
  obtain ⟨V, hv, hvc, vu⟩ := exists_mem_nhds_isClosed_subset hu
  let B := S ∩ V
  have qb : q ∈ closure B := by
    obtain ⟨O, ov, ho, qo⟩ := mem_nhds_iff.mp hv
    exact closure_mono (inter_subset_inter_right _ ov) (ho.closure_inter ⟨hq.1, qo⟩)
  have bv : closure B ⊆ V := closure_minimal inter_subset_right hvc
  refine ⟨B, (inter_subset_left.trans sa), q, ?_⟩
  ext y
  constructor
  · rintro ⟨yb, ya⟩
    exact iso y ⟨closure_mono inter_subset_left yb, ya⟩ (vu (bv yb))
  · rintro rfl
    exact ⟨qb, hq.2⟩

end M1M3.ScatteredTraceWitness

namespace M1M3.CompactOpenScattered

open Set Filter Topology TopologicalSpace M1M3.OpenParameterTrace
open M1M3.PolishCompactResolution M1M3.ScatteredTraceWitness

variable {Y E : Type*} [TopologicalSpace Y] [MetricSpace E]

def tail (a : Param) : Param := fun i => a (i+1)

noncomputable def near (R : Resolution Y) (f : C(Y, E)) (a : Param) : Set C(Y, E) :=
  {u | ∀ t ∈ R.K (tail a), dist (u t) (f t) < (1/2 : ℝ)^(a 0)}

theorem near_antitone (R : Resolution Y) (f : C(Y, E)) : Antitone (near R f) := by
  intro a b hab u hu t ht
  have hs : tail a ≤ tail b := fun i => hab (i+1)
  exact (hu t (R.monotone hs ht)).trans_le
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hab 0))

theorem near_sections (R : Resolution Y) (f u : C(Y, E)) :
    IsOpen {a | u ∈ near R f a} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let V : Set Y := {t | dist (u t) (f t) < (1/2 : ℝ)^(a 0)}
  have vo : IsOpen V := isOpen_lt (u.continuous.dist f.continuous) continuous_const
  have ct : Continuous tail := continuous_pi (fun i => continuous_apply (i+1))
  have hk : {b | R.K (tail b) ⊆ V} ∈ 𝓝 a :=
    ((R.upper V vo).preimage ct).mem_nhds ha
  have hh : {b : Param | b 0 = a 0} ∈ 𝓝 a :=
    ((isOpen_discrete {n : ℕ | n = a 0}).preimage
      (continuous_apply 0 : Continuous (fun b : Param => b 0))).mem_nhds (x := a) rfl
  filter_upwards [hh, hk] with b hb hk'
  intro t ht
  change dist (u t) (f t) < (1/2 : ℝ)^(b 0)
  rw [show b 0 = a 0 from hb]
  exact hk' ht

theorem near_basis (R : Resolution Y) (f : C(Y, E)) :
    (𝓝 f).HasBasis (fun _ : Param => True) (near R f) := by
  have raw : (𝓝 f).HasBasis (fun p : Set Y × ℕ => IsCompact p.1 ∧ True)
      (fun p => {u : C(Y, E) | ∀ t ∈ p.1, dist (u t) (f t) < (1/2 : ℝ)^p.2}) :=
    nhds_basis_uniformity ((Metric.uniformity_basis_dist_pow
      (α := E) (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).compactConvergenceUniformity)
  apply raw.to_hasBasis
  · rintro ⟨K, n⟩ ⟨hc, _⟩
    obtain ⟨h, kh⟩ := R.cofinal K hc
    let a : Param := Nat.rec n (fun i _ => h i)
    refine ⟨a, trivial, ?_⟩
    intro u hu t ht
    exact hu t (kh ht)
  · intro a _
    exact ⟨(R.K (tail a), a 0), ⟨R.compact _, trivial⟩, Subset.rfl⟩

theorem subspace_closure_witness [PolishSpace Y] [SeparableSpace E]
    (H : Set C(Y, E)) (A : Set H) (f : H) (hf : f ∈ closure A) :
    ∃ S ⊆ A, f ∈ closure S ∧ (closure S).Countable ∧ ScatteredOn (closure S) := by
  classical
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    have : Subsingleton C(Y, E) := ⟨fun a b => ContinuousMap.ext (fun y => isEmptyElim y)⟩
    have hsc : ScatteredOn (closure A) := by
      intro D _ dne
      obtain ⟨x, hx⟩ := dne
      exact ⟨x, hx, univ, univ_mem, fun _ _ _ => Subsingleton.elim _ _⟩
    exact ⟨A, Subset.rfl, hf, to_countable _, hsc⟩
  | inr hy =>
    obtain ⟨R⟩ := (exists_resolution (Y := Y))
    let d := denseSeq Y
    obtain ⟨j, hj⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := E)
    let M := ℕ → ℕ → Set.Icc (0 : ℝ) 1
    let : MetricSpace M := metrizableSpaceMetric M
    let c : H → M := fun u n => j (u.val (d n))
    have cc : Continuous c := continuous_pi fun n => hj.continuous.comp
      ((continuous_eval_const (d n) : Continuous (fun g : C(Y, E) => g (d n))).comp
        continuous_subtype_val)
    have ci : Function.Injective c := by
      intro a b eq
      apply Subtype.ext
      apply DFunLike.coe_injective
      apply (denseRange_denseSeq Y).equalizer a.val.continuous b.val.continuous
      exact funext (fun n => hj.injective (congrFun eq n))
    let U : Param → Set H := fun a => Subtype.val ⁻¹' near R f.val a
    have basi : (𝓝 f).HasBasis (fun _ : Param => True) U := by
      rw [nhds_subtype_eq_comap]
      exact (near_basis R f.val).comap Subtype.val
    apply closed_scattered_witness c cc ci (U := U)
    · exact fun _ _ hab => preimage_mono (near_antitone R f.val hab)
    · exact fun u => near_sections R f.val u.val
    · intro a
      obtain ⟨y, yu, ya⟩ := mem_closure_iff_nhds.mp hf (U a) (basi.mem_of_mem trivial)
      exact ⟨y, ya, yu⟩
    · intro O ho
      obtain ⟨a, _, ha⟩ := basi.mem_iff.mp ho
      exact ⟨a, ha⟩

theorem hereditary_weak_approximation [PolishSpace Y] [SeparableSpace E]
    (H : Set C(Y, E)) (A : Set H) (hA : ¬IsClosed A) :
    ∃ B ⊆ A, ∃ q : H, closure B \ A = {q} := by
  have failure : ¬closure A ⊆ A := fun h => hA (closure_subset_iff_isClosed.mp h)
  obtain ⟨f, hf, fa⟩ := not_subset.mp failure
  obtain ⟨S, sa, hs, _, sc⟩ := subspace_closure_witness H A f hf
  exact weak_approximation sa hs fa sc

end M1M3.CompactOpenScattered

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

namespace M1M3.EncirclingNetworkBases

open Set Topology TopologicalSpace
open M1M3.CountableTopologyNetworks

variable {X : Type*} [TopologicalSpace X]

def GuardedBase (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ D : Set (Set X), D.Countable ∧ (∀ W ∈ D, IsOpen W) ∧
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ O : ℕ → Set X, V = ⋂ j, O j ∧ ∀ j y, y ∈ V → ∃ W ∈ D, y ∈ W ∧ W ⊆ O j

def ClosedSubunions (E : Set (Set X)) : Prop :=
  ∀ A ⊆ E, IsClosed (⋃₀ A)

def Encircles (E : ℕ → Set (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ A : ℕ → Set (Set X), (∀ n, A n ⊆ E n) ∧
    IsClosed (⋃ n, ⋃₀ A n) ∧ x ∈ (⋃ n, ⋃₀ A n)ᶜ ∧ (⋃ n, ⋃₀ A n)ᶜ ⊆ U

theorem row_tests (N : Network X) (E : Set (Set X)) (closed : ClosedSubunions E) :
    ∃ D : Set (Set X), D.Countable ∧ (∀ W ∈ D, IsOpen W) ∧
      ∀ A ⊆ E, ∀ x ∈ (⋃₀ A)ᶜ, ∃ W ∈ D, x ∈ W ∧ W ⊆ (⋃₀ A)ᶜ := by
  classical
  have : Countable N.sets := N.countable.to_subtype
  let bad (B : N.sets) := {F ∈ E | Disjoint F B.val}
  let hood (B : N.sets) : Set X := (⋃₀ bad B)ᶜ
  refine ⟨range hood, countable_range _, forall_mem_range.mpr
    (fun B => (closed (bad B) (fun _ h => h.1)).isOpen_compl), ?_⟩
  intro A sub x hx
  obtain ⟨V, vin, xv, va⟩ := N.refine (closed A sub).isOpen_compl x hx
  let B : N.sets := ⟨V, vin⟩
  refine ⟨hood B, mem_range_self B, ?_, ?_⟩
  · rintro ⟨F, ⟨_, df⟩, xf⟩
    exact Set.disjoint_left.mp df xf xv
  · intro y hy ya
    obtain ⟨F, fa, yf⟩ := ya
    have d : Disjoint F V := Set.disjoint_left.mpr (fun z zf zv => va zv ⟨F, fa, zf⟩)
    exact hy ⟨F, ⟨sub fa, d⟩, yf⟩

theorem guarded_of_encircling (N : Network X) (E : ℕ → Set (Set X))
    (closed : ∀ n, ClosedSubunions (E n)) (enc : Encircles E) : GuardedBase X := by
  classical
  choose D cd od test using fun n => row_tests N (E n) (closed n)
  refine ⟨⋃ n, D n, countable_iUnion cd, ?_, ?_⟩
  · intro W hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    exact od n W hn
  · intro U ou x hx
    obtain ⟨A, sub, hc, xa, inside⟩ := enc U ou x hx
    refine ⟨_, hc.isOpen_compl, xa, inside, fun j => (⋃₀ A j)ᶜ, compl_iUnion _, ?_⟩
    intro j y hy
    obtain ⟨W, wd, yw, ww⟩ := test j (A j) (sub j) y (fun h => hy (mem_iUnion.mpr ⟨j, h⟩))
    exact ⟨W, mem_iUnion.mpr ⟨j, wd⟩, yw, ww⟩

theorem countable_encircles {C : Set (Set X)} (cc : C.Countable)
    (closed : ∀ F ∈ C, IsClosed F)
    (enc : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ A ⊆ C, IsClosed (⋃₀ A) ∧
      x ∈ (⋃₀ A)ᶜ ∧ (⋃₀ A)ᶜ ⊆ U) : ∃ E : ℕ → Set (Set X),
      (∀ n, ClosedSubunions (E n)) ∧ Encircles E := by
  classical
  obtain ⟨F, hF⟩ := (cc.insert (∅ : Set X)).exists_eq_range (insert_nonempty _ _)
  let E (n : ℕ) : Set (Set X) := {F n}
  have fc (n : ℕ) : IsClosed (F n) := by
    have hm : F n ∈ insert (∅ : Set X) C := hF.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hm with h | h
    · simp [h]
    · exact closed _ h
  refine ⟨E, ?_, ?_⟩
  · intro n A sub
    by_cases h : F n ∈ A
    · have eq : A = {F n} := Subset.antisymm sub (singleton_subset_iff.mpr h)
      simpa [eq] using fc n
    · have eq : A = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun B hb => h ((mem_singleton_iff.mp (sub hb)) ▸ hb))
      simp [eq]
  · intro U ou x hx
    obtain ⟨A, sub, ca, xa, ao⟩ := enc U ou x hx
    let S (n : ℕ) := A ∩ E n
    have eq : (⋃ n, ⋃₀ S n) = ⋃₀ A := by
      ext y
      constructor
      · intro hy
        obtain ⟨n, B, ⟨ha, _⟩, yb⟩ := mem_iUnion.mp hy
        exact mem_sUnion.mpr ⟨B, ha, yb⟩
      · rintro ⟨B, ba, yb⟩
        have mem : B ∈ range F := hF ▸ (mem_insert_of_mem _ (sub ba))
        obtain ⟨n, rfl⟩ := mem
        exact mem_iUnion.mpr ⟨n, F n, ⟨ba, mem_singleton _⟩, yb⟩
    refine ⟨S, fun _ => inter_subset_right, ?_, ?_, ?_⟩ <;> rwa [eq]

end M1M3.EncirclingNetworkBases

namespace M1M3.PerfectSigmaNetworks

open Set Topology TopologicalSpace
open M1M3.CountableTopologyNetworks

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

theorem lindelof_of_compact_fibers (N : Network X) (p : Z → X) (cm : IsClosedMap p)
    (compact : ∀ x, IsCompact (p ⁻¹' {x})) : LindelofSpace Z := by
  classical
  apply isLindelof_univ_iff.mp
  apply isLindelof_iff_countable_subcover.mpr
  intro ι U ou cov
  choose t ht using fun x => (compact x).elim_finite_subcover U ou (subset_univ _ |>.trans cov)
  let V (x : X) := ⋃ i ∈ t x, U i
  have ov x : IsOpen (V x) := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => ou _))
  let W (x : X) := (p '' (V x)ᶜ)ᶜ
  have ow x : IsOpen (W x) := (cm _ (ov x).isClosed_compl).isOpen_compl
  have xw (x : X) : x ∈ W x := by
    rintro ⟨z, hz, eq⟩
    exact hz (ht x (show z ∈ p ⁻¹' {x} from eq))
  obtain ⟨S, cs, cover⟩ := subcover N univ (fun x => W x.val)
    (fun x => ow x.val) (fun x => xw x.val)
  let T : Set ι := ⋃ x ∈ S, (t x.val : Set ι)
  refine ⟨T, cs.biUnion (fun x _ => (t x.val).finite_toSet.countable), ?_⟩
  intro z _
  obtain ⟨x, xs, zw⟩ := cover ⟨p z, trivial⟩
  have zv : z ∈ V x.val := by
    by_contra hn
    exact zw ⟨z, hn, rfl⟩
  obtain ⟨i, hi, zu⟩ := mem_iUnion₂.mp zv
  exact mem_iUnion₂.mpr ⟨i, mem_iUnion₂.mpr ⟨x, xs, hi⟩, zu⟩

theorem locally_finite_countable [LindelofSpace Z] (A : Set (Set Z))
    (lf : LocallyFinite (fun c : A => c.val)) : A.Countable := by
  classical
  have localTest (z : Z) : ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      {i : A | (i.val ∩ U).Nonempty}.Finite := by
    obtain ⟨t, tn, fin⟩ := lf z
    obtain ⟨U, sub, ou, zu⟩ := mem_nhds_iff.mp tn
    exact ⟨U, ou, zu, fin.subset fun i hi => hi.mono (inter_subset_inter_right _ sub)⟩
  choose U ou zu fin using localTest
  obtain ⟨S, cs, cover⟩ := isLindelof_univ.elim_countable_subcover U ou
    (fun z _ => mem_iUnion.mpr ⟨z, zu z⟩)
  let T : Set A := ⋃ z ∈ S, {i : A | (i.val ∩ U z).Nonempty}
  have ct : T.Countable := cs.biUnion (fun z _ => (fin z).countable)
  refine ((ct.image Subtype.val).insert (∅ : Set Z)).mono ?_
  intro B hb
  by_cases emp : B = ∅
  · exact Or.inl emp
  obtain ⟨z, zb⟩ := Set.nonempty_iff_ne_empty.mpr emp
  obtain ⟨w, sw, zw⟩ := mem_iUnion₂.mp (cover (Set.mem_univ z))
  exact Or.inr ⟨⟨B, hb⟩, mem_iUnion₂.mpr ⟨w, sw, z, zb, zw⟩, rfl⟩

structure SigmaNetwork (Z : Type*) [TopologicalSpace Z] where

  rows : ℕ → Set (Set Z)
  locally_finite : ∀ n, LocallyFinite (fun c : rows n => c.val)
  refine : ∀ {U : Set Z}, IsOpen U → ∀ z ∈ U, ∃ n, ∃ B ∈ rows n, z ∈ B ∧ B ⊆ U

theorem network_of_sigma [LindelofSpace Z] (F : SigmaNetwork Z) : Nonempty (Network Z) := by
  refine ⟨⟨⋃ n, F.rows n,
    countable_iUnion (fun n => locally_finite_countable _ (F.locally_finite n)), ?_⟩⟩
  intro U ou z hz
  obtain ⟨n, B, hB, zb, sub⟩ := F.refine ou z hz
  exact ⟨B, mem_iUnion.mpr ⟨n, hB⟩, zb, sub⟩

end M1M3.PerfectSigmaNetworks

namespace M1M3.ZeroDimensionalPerfectNetworks

open Set Topology TopologicalSpace
open M1M3.CountableTopologyNetworks M1M3.EncirclingNetworkBases M1M3.PerfectSigmaNetworks

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

def HasClopenBase (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ U : Set Z, IsOpen U → ∀ z ∈ U, ∃ B : Set Z, IsClopen B ∧ z ∈ B ∧ B ⊆ U

theorem closure_network [RegularSpace Z] (N : Network Z) :
    ∀ U : Set Z, IsOpen U → ∀ z ∈ U, ∃ B ∈ N.sets, z ∈ B ∧ closure B ⊆ U := by
  intro U ou z zu
  obtain ⟨T, nt, ct, tu⟩ := exists_mem_nhds_isClosed_subset (ou.mem_nhds zu)
  obtain ⟨W, wt, ow, zw⟩ := mem_nhds_iff.mp nt
  obtain ⟨B, bn, zb, bw⟩ := N.refine ow z zw
  exact ⟨B, bn, zb, (closure_minimal (bw.trans wt) ct).trans tu⟩

theorem encircling_image [RegularSpace Z] (N : Network Z) (clop : HasClopenBase Z)
    (p : Z → X) (cp : Continuous p) (cm : IsClosedMap p) (onto : Function.Surjective p)
    (compact : ∀ x, IsCompact (p ⁻¹' {x})) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ F ∈ C, IsClosed F) ∧
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ A ⊆ C, IsClosed (⋃₀ A) ∧
        x ∈ (⋃₀ A)ᶜ ∧ (⋃₀ A)ᶜ ⊆ U := by
  classical
  let closedImage (B : Set Z) := p '' closure B
  let C := closedImage '' N.sets
  refine ⟨C, N.countable.image _, ?_ , ?_⟩
  · rintro F ⟨B, _, rfl⟩
    exact cm _ isClosed_closure
  · intro U ou x xu
    let fiber := p ⁻¹' {x}
    have fit (z : fiber) : z.val ∈ p ⁻¹' U := by
      change p z.val ∈ U
      rw [show p z.val = x from z.property]
      exact xu
    choose B bc zb bu using fun z : fiber => clop _ (ou.preimage cp) z.val (fit z)
    obtain ⟨t, cover⟩ := (compact x).elim_finite_subcover B (fun z => (bc z).isOpen)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, zb ⟨z, hz⟩⟩)
    let V := ⋃ z ∈ t, B z
    have vc : IsClopen V := isClopen_biUnion_finset (fun i _ => bc i)
    have vu : V ⊆ p ⁻¹' U := iUnion₂_subset (fun z _ => bu z)
    let A := closedImage '' {W ∈ N.sets | closure W ⊆ Vᶜ}
    have sub : A ⊆ C := image_mono (fun _ h => h.1)
    have eq : ⋃₀ A = p '' Vᶜ := by
      ext y
      constructor
      · rintro ⟨F, ⟨W, ⟨_, wv⟩, rfl⟩, z, zw, rfl⟩
        exact ⟨z, wv zw, rfl⟩
      · rintro ⟨z, zv, rfl⟩
        obtain ⟨W, wn, zw, wv⟩ := closure_network N _ vc.isClosed.isOpen_compl z zv
        exact ⟨closedImage W, ⟨W, ⟨wn, wv⟩, rfl⟩, z, subset_closure zw, rfl⟩
    refine ⟨A, sub, eq ▸ cm _ vc.isOpen.isClosed_compl, ?_, ?_⟩
    · rw [eq]
      rintro ⟨z, zv, zx⟩
      exact zv (cover (show z ∈ fiber from zx))
    · intro y hy
      obtain ⟨z, rfl⟩ := onto y
      apply vu
      by_contra bad
      exact hy (eq.symm ▸ (show p z ∈ p '' Vᶜ from ⟨z, bad, rfl⟩))

theorem guarded_image [RegularSpace Z] (N : Network X) (F : SigmaNetwork Z)
    (clop : HasClopenBase Z) (p : Z → X) (cp : Continuous p) (cm : IsClosedMap p)
    (onto : Function.Surjective p) (compact : ∀ x, IsCompact (p ⁻¹' {x})) : GuardedBase X := by
  have : LindelofSpace Z := lindelof_of_compact_fibers N p cm compact
  obtain ⟨up⟩ := network_of_sigma F
  obtain ⟨C, cc, closed, enc⟩ := encircling_image up clop p cp cm onto compact
  obtain ⟨E, rows, refine⟩ := countable_encircles cc closed enc
  exact guarded_of_encircling N E rows refine

end M1M3.ZeroDimensionalPerfectNetworks

namespace M1M3.EncirclingFunctionObstruction

open Set Topology TopologicalSpace
open scoped unitInterval
open M1M3.CountableTopologyNetworks M1M3.CompactTestNetworks M1M3.EncirclingNetworkBases
open M1M3.PerfectSigmaNetworks M1M3.ZeroDimensionalPerfectNetworks
open M1M3.OmittedFunctionValue M1M3.NagamiCompactTestObstruction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem cover_of_guarded [CompletelyRegularSpace Y] (N : Network X) (read : X → Y → ℝ)
    (ev : ∀ p, Continuous fun x => read x p) (lift : Maps Y → X) (clift : Continuous lift)
    (back : ∀ f y, read (lift f) y = (f y : ℝ)) (B : Set (Set Y))
    (empty : ∅ ∈ B) (join : ∀ K ∈ B, ∀ L ∈ B, K ∪ L ∈ B)
    (closedB : ∀ K ∈ B, IsClosed K) (base : HasTestBasis read B) (guarded : GuardedBase X) :
    ∃ K : ℕ → Set Y, (∀ n, K n ∈ B) ∧ ∀ p, ∃ n, p ∈ K n := by
  classical
  obtain ⟨D, cd, od, localBase⟩ := guarded
  obtain ⟨K, mono, inB, test⟩ := countable_support N read B empty join base D cd od
  refine ⟨K, inB, fun p => ?_⟩
  by_contra! miss
  let A := {x : X | read x p < (1/2 : ℝ)}
  have oa : IsOpen A := isOpen_lt (ev p) continuous_const
  let z : Maps Y := BoundedContinuousFunction.const Y (0 : I)
  have za : lift z ∈ A := by change read (lift z) p < 1/2; rw [back]; norm_num [z]
  obtain ⟨V, ov, zv, va, O, inter, guard⟩ := localBase A oa (lift z) za
  obtain ⟨f, fv, one⟩ := reach_one p K mono (fun n => closedB _ (inB n)) miss
    (lift ⁻¹' V) (ov.preimage clift) ⟨z, zv⟩ (fun n => lift ⁻¹' O n)
    (by rw [inter, preimage_iInter]) (by
      intro n f vf
      obtain ⟨W, wd, fw, wo⟩ := guard n (lift f) vf
      obtain ⟨j, good⟩ := test W wd (lift f) fw
      refine ⟨j, fun g eq => wo (good (lift g) ?_)⟩
      intro y hy
      rw [back, back, show f y = g y from eq hy])
  have lt : read (lift f) p < 1/2 := va fv
  rw [back, one] at lt
  norm_num at lt

theorem compact_open_guarded [T2Space Y] [CompletelyRegularSpace Y] [SecondCountableTopology Y]
    (g : GuardedBase C(Y, ℝ)) : SigmaCompactSpace Y := by
  obtain ⟨N⟩ := compact_open_network (Y := Y) (E := ℝ)
  obtain ⟨K, hk, all⟩ := cover_of_guarded N (fun f : C(Y, ℝ) => (f : Y → ℝ))
    (fun p => continuous_eval_const p) forget continuous_forget (fun _ _ => rfl)
    {K | IsCompact K} isCompact_empty (fun _ ha _ hb => ha.union hb)
    (fun _ hc => hc.isClosed) actual_compact_tests g
  exact ⟨K, hk, iUnion_eq_univ_iff.mpr all⟩

theorem baire_no_zero_dimensional_perfect_preimage {Z : Type*} [TopologicalSpace Z]
    [RegularSpace Z] (F : SigmaNetwork Z) (clop : HasClopenBase Z)
    (p : Z → C(ℕ → ℕ, ℝ)) (cp : Continuous p) (cm : IsClosedMap p)
    (onto : Function.Surjective p) : ¬∀ f, IsCompact (p ⁻¹' {f}) := by
  obtain ⟨N⟩ := compact_open_network (Y := ℕ → ℕ) (E := ℝ)
  exact fun compact => baire_not_sigma_compact
    (compact_open_guarded (guarded_image N F clop p cp cm onto compact))

end M1M3.EncirclingFunctionObstruction


end Book357
