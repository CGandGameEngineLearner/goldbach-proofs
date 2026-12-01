import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.Topology

/-!
# Kernel representatives for marked cocycle tests

Multiplication on the right by an element in the closed powers of the marked generator
preserves the value of a cocycle with closed zero set that vanishes at that generator.
-/

/-- If `γ` generates a compact group modulo the closed kernel of `κ`, choose one
kernel representative of each left coset of the closed powers of `γ`, with representative
`1` for the identity coset. Every cocycle with closed zero set vanishing at `γ` has its full
value at each representative. The choice precedes the coefficient group and its action. -/
theorem MonoidHom.IsGeneratorModKer.exists_cocycleTestRepr
    {G : Type*} {A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group A] {κ : G →* A} {γ : G} (hγ : κ.IsGeneratorModKer γ) (hκ : IsClosed (κ.ker : Set G)) :
    let C := (Subgroup.zpowers γ).topologicalClosure
    let π : G → G ⧸ C := QuotientGroup.mk
    ∃ r : (G ⧸ C) ↪ G, (∀ c, r c ∈ κ.ker) ∧ (∀ c, π (r c) = c) ∧ r (π 1) = 1 ∧
      ∀ {R : Type*} {M : Type*} [Monoid R] [AddCommGroup M] [DistribMulAction R M] (a : G →* R)
        {z : G → M}, (∀ g h, z (g * h) = z g + a g • z h) → IsClosed (z ⁻¹' {0}) →
        z γ = 0 → ∀ g, z (r (π g)) = z g := by
  classical
  intro C π
  have hrep (c : G ⧸ C) : ∃ p ∈ κ.ker, π p = c ∧ (c = π 1 → p = 1) := by
    by_cases hc : c = π 1
    · exact ⟨1, κ.ker.one_mem, hc.symm, fun _ ↦ rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨p, hp, b, hb, rfl⟩ := hγ.exists_mul_eq hκ g
    exact ⟨p, hp, QuotientGroup.eq.mpr (by simpa using hb), fun h ↦ (hc h).elim⟩
  choose p hp hclass hbase using hrep
  let r : (G ⧸ C) ↪ G := ⟨p, Function.LeftInverse.injective hclass⟩
  refine ⟨r, hp, hclass, hbase _ rfl, ?_⟩
  intro R M _ _ _ a z hz hclosed hzγ g
  have hC : C ≤ New.cocycleKer a hz :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hzγ) hclosed
  have hb : (r (π g))⁻¹ * g ∈ C := QuotientGroup.eq.mp (hclass (π g))
  have hzero : z ((r (π g))⁻¹ * g) = 0 := hC hb
  simpa only [mul_inv_cancel_left, hzero, smul_zero, add_zero] using (hz (r (π g)) ((r (π g))⁻¹ * g)).symm

open scoped Classical in
/-- Convert any prescribed finite set of lifts into kernel tests. There is exactly one
test per represented coset outside the closed powers of `γ`. The same set works for every
coefficient group, action and cocycle with closed zero set vanishing at `γ`. -/
theorem MonoidHom.IsGeneratorModKer.exists_cocycleTestPoints
    {G : Type*} {A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group A] {κ : G →* A} {γ : G} (hγ : κ.IsGeneratorModKer γ) (hκ : IsClosed (κ.ker : Set G))
    (s : Finset G) :
    let C := (Subgroup.zpowers γ).topologicalClosure
    let π : G → G ⧸ C := QuotientGroup.mk
    let classes := (s.image π).erase (π 1)
    ∃ t : Finset G, (∀ g ∈ t, g ∈ κ.ker) ∧ t.image π = classes ∧ t.card = classes.card ∧
      ∀ {R : Type*} {M : Type*} [Monoid R] [AddCommGroup M] [DistribMulAction R M] (a : G →* R)
        {z : G → M}, (∀ g h, z (g * h) = z g + a g • z h) → IsClosed (z ⁻¹' {0}) → z γ = 0 →
        ((∀ g ∈ s, z g = 0) ↔ ∀ g ∈ t, z g = 0) := by
  classical
  intro C π classes
  obtain ⟨r, hr, hclass, hbase, heval⟩ := hγ.exists_cocycleTestRepr hκ
  refine ⟨classes.map r, ?_, ?_, Finset.card_map _, ?_⟩
  · intro g hg
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hg
    exact hr c
  · ext c
    constructor
    · intro hc
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hg
      exact (congrArg (· ∈ classes) (show π (r q) = q from hclass q)).mpr hq
    · intro hc
      exact Finset.mem_image.mpr ⟨r c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, hclass c⟩
  intro R M _ _ _ a z hz hclosed hzγ
  have hval := heval a hz hclosed hzγ
  constructor
  · intro hs g hg
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hc).2
    exact (hval x).trans (hs x hx)
  · intro ht g hg
    by_cases h : π g = π 1
    · have h1 : z 1 = 0 := (New.cocycleKer a hz).one_mem
      exact (hval g).symm.trans (by change z (r (π g)) = 0; rw [h, hbase, h1])
    · have hc : π g ∈ classes := Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem π hg⟩
      exact (hval g).symm.trans (ht _ (Finset.mem_map.mpr ⟨π g, hc, rfl⟩))
