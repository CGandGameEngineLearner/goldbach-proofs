import New.BrumerStark.HilbertHecke

/-!
# The superlattices of prime index of a cusp chart lattice

For forms with a level structure the Hecke operators are sums over the superlattices
`L ⊊ L'' ⊊ (L : q)` of a lattice `L` (a vector of `L` stays in `L''`, a sublattice may lose it).
Here `(L : q) = {v : q v ⊆ L}` (`colonLattice`), which is `q⁻¹ L` for a lattice.

* `smul_chartLattice`: `q (𝔞 z ⊕ 𝔟) = q 𝔞 z ⊕ q 𝔟`.
* `colonLattice_chartLattice`: `(𝔞 z ⊕ 𝔟 : q) = q⁻¹ 𝔞 z ⊕ q⁻¹ 𝔟`.
* `supLattices_chartLattice`, `finsum_supLattices_chartLattice`: the superlattices of prime index
  of `𝔞 z ⊕ 𝔟` are `𝔞 z ⊕ q⁻¹ 𝔟` and the `q⁻¹ 𝔞 (z + s) ⊕ 𝔟`, `s` over representatives of
  `𝔞⁻¹ 𝔟` modulo `q 𝔞⁻¹ 𝔟`, each once.
* `oneVec_mem_chartLattice`: the vector `1` lies in `𝔞 z ⊕ 𝔟` exactly when `1 ∈ 𝔟`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [Field K] [Algebra O K] (emb : ι → K →+* ℝ)

/-- `(L : q)`, the vectors that `q` maps into `L`. -/
def colonLattice (q : Ideal O) (L : Submodule O (EmbSpace emb)) : Submodule O (EmbSpace emb) where
  carrier := {v | ∀ r ∈ q, r • v ∈ L}
  add_mem' := fun hv hw r hr ↦ by
    rw [smul_add]
    exact L.add_mem (hv r hr) (hw r hr)
  zero_mem' := fun r _ ↦ by
    rw [smul_zero]
    exact L.zero_mem
  smul_mem' := fun x v hv r hr ↦ by
    rw [smul_comm]
    exact L.smul_mem x (hv r hr)

theorem mem_colonLattice {q : Ideal O} {L : Submodule O (EmbSpace emb)} {v : EmbSpace emb} :
    v ∈ colonLattice emb q L ↔ ∀ r ∈ q, r • v ∈ L := Iff.rfl

/-- The submodules strictly between `L` and `(L : q)`. -/
def supLattices (q : Ideal O) (L : Submodule O (EmbSpace emb)) :
    Set (Submodule O (EmbSpace emb)) :=
  {L'' | L ≤ L'' ∧ L'' ≤ colonLattice emb q L ∧ L'' ≠ L ∧ L'' ≠ colonLattice emb q L}

/-- The vector of `ℂ^ι` with all coordinates `1`. -/
def oneVec : EmbSpace emb := fun _ ↦ 1

theorem chartVec_zero_one (z : ι → ℂ) : chartVec emb z 0 1 = oneVec emb :=
  funext fun i ↦ by
    show (emb i 0 : ℂ) * z i + (emb i 1 : ℂ) = 1
    rw [map_zero, map_one, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, zero_add]

/-- `y (a z + b) = (y a) z + y b` for `y ∈ K`. -/
theorem realPoint_mul_chartVec (z : ι → ℂ) (y a b : K) :
    (fun i ↦ (emb i y : ℂ) * chartVec emb z a b i : EmbSpace emb) =
      chartVec emb z (y * a) (y * b) :=
  funext fun i ↦ by
    show (emb i y : ℂ) * ((emb i a : ℂ) * z i + (emb i b : ℂ)) =
      (emb i (y * a) : ℂ) * z i + (emb i (y * b) : ℂ)
    rw [map_mul, map_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring

/-- The vector `1` lies in `𝔞 z ⊕ 𝔟` exactly when `1 ∈ 𝔟`, for `z` in the tube. -/
theorem oneVec_mem_chartLattice [Nonempty ι] {𝔞 𝔟 : FractionalIdeal O⁰ K} {z : ι → ℂ}
    (hz : z ∈ hilbertTube ι) : oneVec emb ∈ chartLattice emb 𝔞 𝔟 z ↔ (1 : K) ∈ 𝔟 := by
  constructor
  · rintro ⟨a, -, b, hb, h⟩
    rw [← chartVec_zero_one emb z] at h
    obtain ⟨-, h2⟩ := chartVec_injective emb hz h
    rw [h2]
    exact hb
  · intro h
    exact ⟨0, Submodule.zero_mem (𝔞 : Submodule O K), 1, h, (chartVec_zero_one emb z).symm⟩

variable [IsDedekindDomain O] [IsFractionRing O K]

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- `q (𝔞 z ⊕ 𝔟) = q 𝔞 z ⊕ q 𝔟`. -/
theorem smul_chartLattice (q : Ideal O) (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) :
    q • chartLattice emb 𝔞 𝔟 z =
      chartLattice emb ((q : FractionalIdeal O⁰ K) * 𝔞) ((q : FractionalIdeal O⁰ K) * 𝔟) z := by
  have h1 : q • chartLattice emb 𝔞 𝔟 z =
      (q • (⊤ : Submodule O (IdealPair 𝔞 𝔟))).map (chartMap emb 𝔞 𝔟 z) := by
    rw [Submodule.map_smul'', Submodule.map_top, range_chartMap]
  rw [h1]
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, (mem_smul_top_iff q 𝔞 p.1).1 (fst_mem_smul_top hp), p.2,
      (mem_smul_top_iff q 𝔟 p.2).1 (snd_mem_smul_top hp), rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ 𝔞 := coeIdeal_mul_le_self q 𝔞 ha
    have hb' : b ∈ 𝔟 := coeIdeal_mul_le_self q 𝔟 hb
    refine ⟨(⟨a, ha'⟩, ⟨b, hb'⟩), ?_, rfl⟩
    have e : ((⟨a, ha'⟩, ⟨b, hb'⟩) : IdealPair 𝔞 𝔟) = (⟨a, ha'⟩, 0) + (0, ⟨b, hb'⟩) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [e]
    exact Submodule.add_mem _ (inl_mem_smul_top ((mem_smul_top_iff q 𝔞 _).2 ha))
      (inr_mem_smul_top ((mem_smul_top_iff q 𝔟 _).2 hb))

/-- `(𝔞 z ⊕ 𝔟 : q) = q⁻¹ 𝔞 z ⊕ q⁻¹ 𝔟`. -/
theorem colonLattice_chartLattice (q : Ideal O) (hq : q ≠ ⊥) (𝔞 𝔟 : FractionalIdeal O⁰ K)
    (z : ι → ℂ) :
    colonLattice emb q (chartLattice emb 𝔞 𝔟 z) =
      chartLattice emb ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z := by
  have h𝔮 : (q : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 hq
  ext v
  constructor
  · intro hv
    -- `u v` lies in the right-hand side for every `u ∈ q q⁻¹`, and `1 ∈ q q⁻¹`
    have key : ∀ u : K, u ∈ (q : FractionalIdeal O⁰ K) * (q : FractionalIdeal O⁰ K)⁻¹ →
        (fun i ↦ (emb i u : ℂ) * v i : EmbSpace emb) ∈
          chartLattice emb ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
            ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z := by
      intro u hu
      refine FractionalIdeal.mul_induction_on
        (C := fun u ↦ (fun i ↦ (emb i u : ℂ) * v i : EmbSpace emb) ∈
          chartLattice emb ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
            ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z) hu (fun i hi j hj ↦ ?_) (fun x y hx hy ↦ ?_)
      · obtain ⟨r, hr, rfl⟩ := (mem_coeIdeal (S := O⁰)).1 hi
        obtain ⟨a, ha, b, hb, hab⟩ := hv r hr
        have e : (fun i' ↦ (emb i' (algebraMap O K r * j) : ℂ) * v i' : EmbSpace emb) =
            chartVec emb z (j * a) (j * b) := by
          rw [← realPoint_mul_chartVec, ← hab]
          funext i'
          show (emb i' (algebraMap O K r * j) : ℂ) * v i' =
            (emb i' j : ℂ) * ((emb i' (algebraMap O K r) : ℂ) * v i')
          rw [map_mul, Complex.ofReal_mul]
          ring
        rw [e]
        exact ⟨j * a, mul_mem_mul hj ha, j * b, mul_mem_mul hj hb, rfl⟩
      · have e : (fun i ↦ (emb i (x + y) : ℂ) * v i : EmbSpace emb) =
            (fun i ↦ (emb i x : ℂ) * v i : EmbSpace emb) +
              (fun i ↦ (emb i y : ℂ) * v i : EmbSpace emb) := by
          funext i
          show (emb i (x + y) : ℂ) * v i = (emb i x : ℂ) * v i + (emb i y : ℂ) * v i
          rw [map_add, Complex.ofReal_add, add_mul]
        rw [e]
        exact Submodule.add_mem _ hx hy
    have h1 : (1 : K) ∈ (q : FractionalIdeal O⁰ K) * (q : FractionalIdeal O⁰ K)⁻¹ := by
      rw [mul_inv_cancel₀ h𝔮]
      exact one_mem_one O⁰
    have h2 := key 1 h1
    have e : (fun i ↦ (emb i 1 : ℂ) * v i : EmbSpace emb) = v := by
      funext i
      show (emb i 1 : ℂ) * v i = v i
      rw [map_one, Complex.ofReal_one, one_mul]
    rwa [e] at h2
  · rintro ⟨a, ha, b, hb, rfl⟩ r hr
    rw [← chartVec_smul]
    refine ⟨r • a, ?_, r • b, ?_, rfl⟩
    · have h1 := mul_mem_mul (mem_coeIdeal_of_mem O⁰ hr) ha
      rwa [mul_inv_cancel_left₀ h𝔮, ← Algebra.smul_def] at h1
    · have h1 := mul_mem_mul (mem_coeIdeal_of_mem O⁰ hr) hb
      rwa [mul_inv_cancel_left₀ h𝔮, ← Algebra.smul_def] at h1

/-- The superlattices of prime index of `𝔞 z ⊕ 𝔟` are the sublattices of prime index of
`q⁻¹ 𝔞 z ⊕ q⁻¹ 𝔟`. -/
theorem supLattices_chartLattice_eq_mid (q : Ideal O) (hq : q ≠ ⊥)
    (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) :
    supLattices emb q (chartLattice emb 𝔞 𝔟 z) =
      midLattices emb q (chartLattice emb ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
        ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z) := by
  have h𝔮 : (q : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 hq
  have hs : q • chartLattice emb ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
      ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z = chartLattice emb 𝔞 𝔟 z := by
    rw [smul_chartLattice, mul_inv_cancel_left₀ h𝔮, mul_inv_cancel_left₀ h𝔮]
  ext L''
  unfold supLattices midLattices
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, colonLattice_chartLattice emb q hq, hs]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h4, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h4, h3⟩

variable [Nonempty ι]

/-- The sum of a function over the superlattices of prime index of `𝔞 z ⊕ 𝔟`: the term of
`𝔞 z ⊕ q⁻¹ 𝔟` and those of the `q⁻¹ 𝔞 (z + s) ⊕ 𝔟`. -/
theorem finsum_supLattices_chartLattice (q : Ideal O) [q.IsMaximal] (hq : q ≠ ⊥)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {z : ι → ℂ}
    (hz : z ∈ hilbertTube ι) {S : Finset K}
    (hS : IsCosetReps (colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟)) (colonSubgroup 𝔞 𝔟) S)
    (Ψ : Submodule O (EmbSpace emb) → ℂ) :
    ∑ᶠ L'' ∈ supLattices emb q (chartLattice emb 𝔞 𝔟 z), Ψ L'' =
      Ψ (chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z) +
        ∑ s ∈ S, Ψ (chartLattice emb ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) 𝔟
          (z + realPoint emb s)) := by
  have h𝔮 : (q : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 hq
  have h𝔮i : (q : FractionalIdeal O⁰ K)⁻¹ ≠ 0 := inv_ne_zero h𝔮
  have hS' : IsCosetReps
      (colonSubgroup ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
        ((q : FractionalIdeal O⁰ K) * ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟)))
      (colonSubgroup ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟)) S := by
    rw [mul_left_comm (q : FractionalIdeal O⁰ K) (q : FractionalIdeal O⁰ K)⁻¹ 𝔟,
      colonSubgroup_mul_left h𝔮i h𝔞, colonSubgroup_mul_left h𝔮i h𝔞]
    exact hS
  rw [supLattices_chartLattice_eq_mid emb q hq,
    finsum_midLattices_chartLattice emb q (mul_ne_zero h𝔮i h𝔞) (mul_ne_zero h𝔮i h𝔟) hz hS' Ψ,
    mul_inv_cancel_left₀ h𝔮, mul_inv_cancel_left₀ h𝔮]

end New.BrumerStark
