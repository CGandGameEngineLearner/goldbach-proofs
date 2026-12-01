import New.BrumerStark.HilbertLattice
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The sum over the sublattices of prime index of a cusp chart lattice

For a submodule `L` of `ℂ^ι` and an ideal `q`, `midLattices q L` is the set of the submodules `L'`
with `q L ≤ L' ≤ L`, `L' ≠ L`, `L' ≠ q L`; for a lattice `L` and `q` prime these are the
sublattices with `L / L' ≅ O / q`, over which the Hecke operator `T_q` sums (Shimura 1978, §2).

* `midLattices_chartLattice`: for `z` in the tube and representatives `S` of `𝔞⁻¹ 𝔟` modulo
  `q 𝔞⁻¹ 𝔟`, the sublattices of prime index of `𝔞 z ⊕ 𝔟` are `q 𝔞 z ⊕ 𝔟` and the
  `𝔞 (z + s) ⊕ q 𝔟`, `s ∈ S`, each once.
* `finsum_midLattices_chartLattice`: the sum of a function over them.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [Field K] [Algebra O K] (emb : ι → K →+* ℝ)

/-- The submodules strictly between `q L` and `L`. -/
def midLattices (q : Ideal O) (L : Submodule O (EmbSpace emb)) : Set (Submodule O (EmbSpace emb)) :=
  {L' | q • L ≤ L' ∧ L' ≤ L ∧ L' ≠ L ∧ L' ≠ q • L}

/-- The additive group of the `β` with `β 𝔞 ⊆ 𝔟`. -/
def colonSubgroup (𝔞 𝔟 : FractionalIdeal O⁰ K) : AddSubgroup K where
  carrier := {β | ∀ a ∈ 𝔞, β * a ∈ 𝔟}
  add_mem' := by
    intro β γ hβ hγ a ha
    rw [add_mul]
    exact fractionalIdeal_add_mem (hβ a ha) (hγ a ha)
  zero_mem' := by
    intro a _
    rw [zero_mul]
    exact Submodule.zero_mem (𝔟 : Submodule O K)
  neg_mem' := by
    intro β hβ a ha
    rw [neg_mul]
    exact Submodule.neg_mem (𝔟 : Submodule O K) (hβ a ha)

theorem mem_colonSubgroup {𝔞 𝔟 : FractionalIdeal O⁰ K} {β : K} :
    β ∈ colonSubgroup 𝔞 𝔟 ↔ ∀ a ∈ 𝔞, β * a ∈ 𝔟 := Iff.rfl

variable [IsDedekindDomain O] [IsFractionRing O K]

section Pairs

variable (q : Ideal O) [q.IsMaximal] {𝔞 𝔟 : FractionalIdeal O⁰ K}

theorem graphSub_ne_top (h𝔟 : 𝔟 ≠ 0) (β : K) : graphSub q 𝔞 𝔟 β ≠ ⊤ := by
  intro h
  obtain ⟨b, hb, hbq⟩ := exists_mem_not_mem_mul q h𝔟
  have h1 : ((0, ⟨b, hb⟩) : IdealPair 𝔞 𝔟) ∈ graphSub q 𝔞 𝔟 β := by rw [h]; trivial
  rw [mem_graphSub] at h1
  have e : (((0, ⟨b, hb⟩) : IdealPair 𝔞 𝔟).2 : K) - β * (((0, ⟨b, hb⟩) : IdealPair 𝔞 𝔟).1 : K) =
      b := by
    show b - β * (0 : K) = b
    rw [mul_zero, sub_zero]
  rw [e] at h1
  exact hbq h1

omit [IsDedekindDomain O] [IsFractionRing O K] [q.IsMaximal] in
theorem smul_top_le_graphSub {β : K} (hβ : β ∈ colonSubgroup 𝔞 𝔟) :
    q • (⊤ : Submodule O (IdealPair 𝔞 𝔟)) ≤ graphSub q 𝔞 𝔟 β := by
  intro p hp
  have h1 : (p.1 : K) ∈ (q : FractionalIdeal O⁰ K) * 𝔞 :=
    (mem_smul_top_iff q 𝔞 p.1).1 (fst_mem_smul_top hp)
  have h2 : (p.2 : K) ∈ (q : FractionalIdeal O⁰ K) * 𝔟 :=
    (mem_smul_top_iff q 𝔟 p.2).1 (snd_mem_smul_top hp)
  -- `β` maps `q 𝔞` into `q 𝔟`
  have h3 : β * (p.1 : K) ∈ (q : FractionalIdeal O⁰ K) * 𝔟 := by
    refine FractionalIdeal.mul_induction_on (C := fun v ↦ β * v ∈ (q : FractionalIdeal O⁰ K) * 𝔟)
      h1 (fun i hi j hj ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [mul_left_comm]
      exact mul_mem_mul hi (hβ j hj)
    · rw [mul_add]
      exact fractionalIdeal_add_mem hx hy
  exact fractionalIdeal_sub_mem h2 h3

theorem graphSub_ne_smul_top (h𝔞 : 𝔞 ≠ 0) {β : K} (hβ : β ∈ colonSubgroup 𝔞 𝔟) :
    graphSub q 𝔞 𝔟 β ≠ q • (⊤ : Submodule O (IdealPair 𝔞 𝔟)) := by
  intro h
  obtain ⟨a, ha, haq⟩ := exists_mem_not_mem_mul q h𝔞
  have h1 : ((⟨a, ha⟩, ⟨β * a, hβ a ha⟩) : IdealPair 𝔞 𝔟) ∈ graphSub q 𝔞 𝔟 β := by
    rw [mem_graphSub]
    show β * a - β * a ∈ (q : FractionalIdeal O⁰ K) * 𝔟
    rw [sub_self]
    exact Submodule.zero_mem (((q : FractionalIdeal O⁰ K) * 𝔟 : FractionalIdeal O⁰ K) :
      Submodule O K)
  rw [h] at h1
  exact haq ((mem_smul_top_iff q 𝔞 _).1 (fst_mem_smul_top h1))

theorem graphSub_ne_prod (h𝔞 : 𝔞 ≠ 0) {β : K} (hβ : β ∈ colonSubgroup 𝔞 𝔟) :
    graphSub q 𝔞 𝔟 β ≠ (q • (⊤ : Submodule O (𝔞 : Submodule O K))).prod ⊤ := by
  intro h
  obtain ⟨a, ha, haq⟩ := exists_mem_not_mem_mul q h𝔞
  have h1 : ((⟨a, ha⟩, ⟨β * a, hβ a ha⟩) : IdealPair 𝔞 𝔟) ∈ graphSub q 𝔞 𝔟 β := by
    rw [mem_graphSub]
    show β * a - β * a ∈ (q : FractionalIdeal O⁰ K) * 𝔟
    rw [sub_self]
    exact Submodule.zero_mem (((q : FractionalIdeal O⁰ K) * 𝔟 : FractionalIdeal O⁰ K) :
      Submodule O K)
  rw [h] at h1
  exact haq ((mem_smul_top_iff q 𝔞 _).1 h1.1)

omit [IsDedekindDomain O] [IsFractionRing O K] [q.IsMaximal] in
/-- Two graph submodules are equal only when the difference of their parameters maps `𝔞` into
`q 𝔟`. -/
theorem sub_mem_of_graphSub_eq {β γ : K} (hβ : β ∈ colonSubgroup 𝔞 𝔟)
    (h : graphSub q 𝔞 𝔟 β = graphSub q 𝔞 𝔟 γ) :
    β - γ ∈ colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) := by
  intro a ha
  have h1 : ((⟨a, ha⟩, ⟨β * a, hβ a ha⟩) : IdealPair 𝔞 𝔟) ∈ graphSub q 𝔞 𝔟 β := by
    rw [mem_graphSub]
    show β * a - β * a ∈ (q : FractionalIdeal O⁰ K) * 𝔟
    rw [sub_self]
    exact Submodule.zero_mem (((q : FractionalIdeal O⁰ K) * 𝔟 : FractionalIdeal O⁰ K) :
      Submodule O K)
  rw [h, mem_graphSub] at h1
  have e : (β - γ) * a = β * a - γ * a := sub_mul _ _ _
  rw [e]
  exact h1

theorem prod_ne_top (h𝔞 : 𝔞 ≠ 0) :
    (q • (⊤ : Submodule O (𝔞 : Submodule O K))).prod (⊤ : Submodule O (𝔟 : Submodule O K)) ≠
      ⊤ := by
  intro h
  obtain ⟨a, ha, haq⟩ := exists_mem_not_mem_mul q h𝔞
  have h1 : ((⟨a, ha⟩, 0) : IdealPair 𝔞 𝔟) ∈
      (q • (⊤ : Submodule O (𝔞 : Submodule O K))).prod (⊤ : Submodule O (𝔟 : Submodule O K)) := by
    rw [h]; trivial
  exact haq ((mem_smul_top_iff q 𝔞 _).1 h1.1)

theorem prod_ne_smul_top (h𝔟 : 𝔟 ≠ 0) :
    (q • (⊤ : Submodule O (𝔞 : Submodule O K))).prod (⊤ : Submodule O (𝔟 : Submodule O K)) ≠
      q • (⊤ : Submodule O (IdealPair 𝔞 𝔟)) := by
  intro h
  obtain ⟨b, hb, hbq⟩ := exists_mem_not_mem_mul q h𝔟
  have h1 : ((0, ⟨b, hb⟩) : IdealPair 𝔞 𝔟) ∈
      (q • (⊤ : Submodule O (𝔞 : Submodule O K))).prod (⊤ : Submodule O (𝔟 : Submodule O K)) :=
    ⟨Submodule.zero_mem _, Submodule.mem_top⟩
  rw [h] at h1
  exact hbq ((mem_smul_top_iff q 𝔟 _).1 (snd_mem_smul_top h1))

omit [q.IsMaximal] [IsDedekindDomain O] [IsFractionRing O K] in
theorem smul_top_le_prod :
    q • (⊤ : Submodule O (IdealPair 𝔞 𝔟)) ≤
      (q • (⊤ : Submodule O (𝔞 : Submodule O K))).prod (⊤ : Submodule O (𝔟 : Submodule O K)) :=
  fun _ hp ↦ ⟨fst_mem_smul_top hp, Submodule.mem_top⟩

end Pairs

variable [Nonempty ι]

/-- The sublattices of prime index of `𝔞 z ⊕ 𝔟`: `q 𝔞 z ⊕ 𝔟` and the `𝔞 (z + s) ⊕ q 𝔟` for `s`
in a set of representatives of `𝔞⁻¹ 𝔟` modulo `q 𝔞⁻¹ 𝔟`. -/
theorem midLattices_chartLattice (q : Ideal O) [q.IsMaximal] {𝔞 𝔟 : FractionalIdeal O⁰ K}
    (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) {S : Finset K}
    (hS : IsCosetReps (colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟)) (colonSubgroup 𝔞 𝔟) S) :
    midLattices emb q (chartLattice emb 𝔞 𝔟 z) =
      insert (chartLattice emb ((q : FractionalIdeal O⁰ K) * 𝔞) 𝔟 z)
        ((fun s ↦ chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s)) ''
          (S : Set K)) := by
  have hinj := chartMap_injective emb 𝔞 𝔟 hz
  have hmapinj := Submodule.map_injective_of_injective hinj
  have hrange := range_chartMap emb 𝔞 𝔟 z
  have htop : (⊤ : Submodule O (IdealPair 𝔞 𝔟)).map (chartMap emb 𝔞 𝔟 z) =
      chartLattice emb 𝔞 𝔟 z := by rw [Submodule.map_top, hrange]
  have hsmul : (q • (⊤ : Submodule O (IdealPair 𝔞 𝔟))).map (chartMap emb 𝔞 𝔟 z) =
      q • chartLattice emb 𝔞 𝔟 z := by rw [Submodule.map_smul'', htop]
  ext L'
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    -- pull back to `𝔞 × 𝔟`
    have hL' : (L'.comap (chartMap emb 𝔞 𝔟 z)).map (chartMap emb 𝔞 𝔟 z) = L' :=
      Submodule.map_comap_eq_of_le (by rw [hrange]; exact h2)
    have hM : q • (⊤ : Submodule O (IdealPair 𝔞 𝔟)) ≤ L'.comap (chartMap emb 𝔞 𝔟 z) := by
      rw [← Submodule.map_le_iff_le_comap, hsmul]
      exact h1
    rcases between_cases q h𝔞 h𝔟 hM with hc | hc | hc | ⟨β, hβ, hc⟩
    · exact absurd (by rw [← hL', hc, htop]) h3
    · exact absurd (by rw [← hL', hc, hsmul]) h4
    · left
      rw [← hL', hc, map_prod]
    · right
      have hβ' : β ∈ colonSubgroup 𝔞 𝔟 := (mem_inv_mul_iff h𝔞).1 hβ
      obtain ⟨s, ⟨hsS, hs⟩, -⟩ := hS.2 β hβ'
      refine ⟨s, hsS, ?_⟩
      show chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s) = L'
      rw [← hL', map_graph emb q z hβ' hc]
      exact (chartLattice_translate_congr emb z hs).symm
  · rintro (rfl | ⟨s, hsS, rfl⟩)
    · rw [← map_prod]
      refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← hsmul]
        exact Submodule.map_mono (smul_top_le_prod q)
      · rw [← htop]
        exact Submodule.map_mono le_top
      · rw [← htop] at h
        exact prod_ne_top q h𝔞 (hmapinj h)
      · rw [← hsmul] at h
        exact prod_ne_smul_top q h𝔟 (hmapinj h)
    · have hs : s ∈ colonSubgroup 𝔞 𝔟 := hS.1 s hsS
      show chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s) ∈ _
      rw [← map_graph emb q z hs (L' := graphSub q 𝔞 𝔟 s) (fun _ ↦ mem_graphSub)]
      refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← hsmul]
        exact Submodule.map_mono (smul_top_le_graphSub q hs)
      · rw [← htop]
        exact Submodule.map_mono le_top
      · rw [← htop] at h
        exact graphSub_ne_top q h𝔟 s (hmapinj h)
      · rw [← hsmul] at h
        exact graphSub_ne_smul_top q h𝔞 hs (hmapinj h)

/-- The sum of a function over the sublattices of prime index of `𝔞 z ⊕ 𝔟`. -/
theorem finsum_midLattices_chartLattice (q : Ideal O) [q.IsMaximal]
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {z : ι → ℂ}
    (hz : z ∈ hilbertTube ι) {S : Finset K}
    (hS : IsCosetReps (colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟)) (colonSubgroup 𝔞 𝔟) S)
    (Φ : Submodule O (EmbSpace emb) → ℂ) :
    ∑ᶠ L' ∈ midLattices emb q (chartLattice emb 𝔞 𝔟 z), Φ L' =
      Φ (chartLattice emb ((q : FractionalIdeal O⁰ K) * 𝔞) 𝔟 z) +
        ∑ s ∈ S, Φ (chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟)
          (z + realPoint emb s)) := by
  have hinj := chartMap_injective emb 𝔞 𝔟 hz
  have hmapinj := Submodule.map_injective_of_injective hinj
  -- the lattices `𝔞 (z + s) ⊕ q 𝔟` are different for different `s ∈ S`
  have hgraph : ∀ s ∈ S, chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟)
      (z + realPoint emb s) = (graphSub q 𝔞 𝔟 s).map (chartMap emb 𝔞 𝔟 z) := fun s hs ↦
    (map_graph emb q z (hS.1 s hs) (L' := graphSub q 𝔞 𝔟 s) (fun _ ↦ mem_graphSub)).symm
  have hSinj : Set.InjOn
      (fun s ↦ chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s))
      (S : Set K) := by
    intro s hs s' hs' h
    change chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s) =
      chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s') at h
    rw [hgraph s hs, hgraph s' hs'] at h
    have h1 := sub_mem_of_graphSub_eq q (hS.1 s hs) (hmapinj h)
    -- `s` and `s'` both represent `s`
    obtain ⟨t, -, hun⟩ := hS.2 s (hS.1 s hs)
    have e1 : s = t := hun s ⟨hs, by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
    have e2 : s' = t := hun s' ⟨hs', h1⟩
    exact e1.trans e2.symm
  have hnot : chartLattice emb ((q : FractionalIdeal O⁰ K) * 𝔞) 𝔟 z ∉
      (fun s ↦ chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s)) ''
        (S : Set K) := by
    rintro ⟨s, hs, h⟩
    change chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb s) =
      chartLattice emb ((q : FractionalIdeal O⁰ K) * 𝔞) 𝔟 z at h
    rw [hgraph s hs, ← map_prod] at h
    exact graphSub_ne_prod q h𝔞 (hS.1 s hs) (hmapinj h)
  rw [midLattices_chartLattice emb q h𝔞 h𝔟 hz hS,
    finsum_mem_insert _ hnot ((Finset.finite_toSet S).image _), finsum_mem_image hSinj,
    finsum_mem_coe_finset]

end New.BrumerStark
