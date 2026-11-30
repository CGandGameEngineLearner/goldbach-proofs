import New.BrumerStark.HilbertExpansion
import New.BrumerStark.IndexPrimeIdeals

/-!
# The lattices `𝔞 z ⊕ 𝔟` in `ℂ^ι` and their sublattices of prime index

`O` is a Dedekind domain with fraction field `K` and `emb i : K →+* ℝ`, `i : ι`, a family of real
embeddings (for a totally real field: all of them). `EmbSpace emb` is `ℂ^ι` with `O` acting
through the embeddings. For fractional ideals `𝔞`, `𝔟` and `z : ι → ℂ`,

`chartLattice emb 𝔞 𝔟 z = {a z + b : a ∈ 𝔞, b ∈ 𝔟}`

is the lattice of the cusp chart `(𝔞, 𝔟)` at `z`. A Hilbert modular form is a function of such
lattices (Katz's description; the classical components `f_λ` of Shimura and of Dasgupta–Kakde §7.2
are `z ↦ Φ(𝔱_λ 𝔡 z ⊕ O)`).

* `chartMap`: the linear map `(a, b) ↦ a z + b` from `𝔞 × 𝔟`; it is injective for `z` in the tube
  (`chartMap_injective`) and its range is the chart lattice.
* `map_graph`, `map_prod`: the two kinds of sublattices of index `q` of `IndexPrimeIdeals` are the
  chart lattices `𝔞 (z + β) ⊕ q 𝔟` and `q 𝔞 z ⊕ 𝔟`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [Field K] [Algebra O K] (emb : ι → K →+* ℝ)

/-- `ℂ^ι`, on which `O` acts through the embeddings `emb`. -/
def EmbSpace (_ : ι → K →+* ℝ) : Type _ := ι → ℂ

instance : AddCommGroup (EmbSpace emb) := inferInstanceAs (AddCommGroup (ι → ℂ))

instance : Mul (EmbSpace emb) := inferInstanceAs (Mul (ι → ℂ))

/-- The action of `O` on `ℂ^ι` through the embeddings. -/
instance : Module O (EmbSpace emb) where
  smul x v := fun i ↦ (emb i (algebraMap O K x) : ℂ) * v i
  one_smul v := funext fun i ↦ by
    show (emb i (algebraMap O K 1) : ℂ) * v i = v i
    rw [map_one, map_one, Complex.ofReal_one, one_mul]
  mul_smul x y v := funext fun i ↦ by
    show (emb i (algebraMap O K (x * y)) : ℂ) * v i =
      (emb i (algebraMap O K x) : ℂ) * ((emb i (algebraMap O K y) : ℂ) * v i)
    rw [map_mul, map_mul, Complex.ofReal_mul, mul_assoc]
  smul_zero x := funext fun i ↦ mul_zero _
  smul_add x v w := funext fun i ↦ mul_add _ _ _
  add_smul x y v := funext fun i ↦ by
    show (emb i (algebraMap O K (x + y)) : ℂ) * v i =
      (emb i (algebraMap O K x) : ℂ) * v i + (emb i (algebraMap O K y) : ℂ) * v i
    rw [map_add, map_add, Complex.ofReal_add, add_mul]
  zero_smul v := funext fun i ↦ by
    show (emb i (algebraMap O K 0) : ℂ) * v i = 0
    rw [map_zero, map_zero, Complex.ofReal_zero, zero_mul]

theorem embSpace_smul_apply (x : O) (v : EmbSpace emb) (i : ι) :
    (x • v) i = (emb i (algebraMap O K x) : ℂ) * v i := rfl

/-- The vector `a z + b` of `ℂ^ι`. -/
def chartVec (z : ι → ℂ) (a b : K) : EmbSpace emb :=
  fun i ↦ (emb i a : ℂ) * z i + (emb i b : ℂ)

theorem chartVec_add (z : ι → ℂ) (a b a' b' : K) :
    chartVec emb z (a + a') (b + b') = chartVec emb z a b + chartVec emb z a' b' :=
  funext fun i ↦ by
    show (emb i (a + a') : ℂ) * z i + (emb i (b + b') : ℂ) =
      (emb i a : ℂ) * z i + (emb i b : ℂ) + ((emb i a' : ℂ) * z i + (emb i b' : ℂ))
    rw [map_add, map_add, Complex.ofReal_add, Complex.ofReal_add]
    ring

theorem chartVec_smul (z : ι → ℂ) (x : O) (a b : K) :
    chartVec emb z (x • a) (x • b) = x • chartVec emb z a b :=
  funext fun i ↦ by
    show (emb i (x • a) : ℂ) * z i + (emb i (x • b) : ℂ) =
      (emb i (algebraMap O K x) : ℂ) * ((emb i a : ℂ) * z i + (emb i b : ℂ))
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, Complex.ofReal_mul,
      Complex.ofReal_mul]
    ring

theorem chartVec_zero (z : ι → ℂ) : chartVec emb z 0 0 = 0 :=
  funext fun i ↦ by
    show (emb i 0 : ℂ) * z i + (emb i 0 : ℂ) = 0
    rw [map_zero, Complex.ofReal_zero, zero_mul, add_zero]

/-- `a (z + β) + b = a z + (b + β a)`. -/
theorem chartVec_translate (z : ι → ℂ) (β a b : K) :
    chartVec emb (z + realPoint emb β) a b = chartVec emb z a (b + β * a) :=
  funext fun i ↦ by
    show (emb i a : ℂ) * (z i + (emb i β : ℂ)) + (emb i b : ℂ) =
      (emb i a : ℂ) * z i + (emb i (b + β * a) : ℂ)
    rw [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring

/-- For `z` in the tube, `a z + b` determines `a` and `b`, as soon as the embeddings distinguish
the elements of `K` (one embedding suffices). -/
theorem chartVec_injective [Nonempty ι] {z : ι → ℂ} (hz : z ∈ hilbertTube ι) {a b a' b' : K}
    (h : chartVec emb z a b = chartVec emb z a' b') : a = a' ∧ b = b' := by
  have i : ι := Classical.arbitrary ι
  have hi := congrFun h i
  have him : (z i).im ≠ 0 := (hz i).ne'
  change (emb i a : ℂ) * z i + (emb i b : ℂ) = (emb i a' : ℂ) * z i + (emb i b' : ℂ) at hi
  have h1 := congrArg Complex.im hi
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero] at h1
  have ha : emb i a = emb i a' := mul_right_cancel₀ him h1
  have h2 := congrArg Complex.re hi
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
  rw [ha] at h2
  have hb : emb i b = emb i b' := add_left_cancel h2
  exact ⟨(emb i).injective ha, (emb i).injective hb⟩

/-- The lattice `𝔞 z ⊕ 𝔟 = {a z + b : a ∈ 𝔞, b ∈ 𝔟}` of the cusp chart `(𝔞, 𝔟)` at `z`. -/
def chartLattice (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) : Submodule O (EmbSpace emb) where
  carrier := {v | ∃ a ∈ 𝔞, ∃ b ∈ 𝔟, v = chartVec emb z a b}
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a + a', fractionalIdeal_add_mem ha ha', b + b', fractionalIdeal_add_mem hb hb',
      (chartVec_add emb z a b a' b').symm⟩
  zero_mem' := ⟨0, Submodule.zero_mem (𝔞 : Submodule O K), 0,
    Submodule.zero_mem (𝔟 : Submodule O K), (chartVec_zero emb z).symm⟩
  smul_mem' := by
    rintro x _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨x • a, fractionalIdeal_smul_mem x ha, x • b, fractionalIdeal_smul_mem x hb,
      (chartVec_smul emb z x a b).symm⟩

theorem mem_chartLattice {𝔞 𝔟 : FractionalIdeal O⁰ K} {z : ι → ℂ} {v : EmbSpace emb} :
    v ∈ chartLattice emb 𝔞 𝔟 z ↔ ∃ a ∈ 𝔞, ∃ b ∈ 𝔟, v = chartVec emb z a b := Iff.rfl

/-- The linear map `(a, b) ↦ a z + b` on `𝔞 × 𝔟`. -/
def chartMap (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) : IdealPair 𝔞 𝔟 →ₗ[O] EmbSpace emb where
  toFun p := chartVec emb z (p.1 : K) (p.2 : K)
  map_add' _ _ := chartVec_add emb z _ _ _ _
  map_smul' x _ := chartVec_smul emb z x _ _

theorem chartMap_apply (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) (p : IdealPair 𝔞 𝔟) :
    chartMap emb 𝔞 𝔟 z p = chartVec emb z (p.1 : K) (p.2 : K) := rfl

theorem chartMap_injective [Nonempty ι] (𝔞 𝔟 : FractionalIdeal O⁰ K) {z : ι → ℂ}
    (hz : z ∈ hilbertTube ι) : Function.Injective (chartMap emb 𝔞 𝔟 z) := by
  intro p p' h
  obtain ⟨h1, h2⟩ := chartVec_injective emb hz h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem range_chartMap (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) :
    LinearMap.range (chartMap emb 𝔞 𝔟 z) = chartLattice emb 𝔞 𝔟 z := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- The sublattice `{a z + b : b - β a ∈ q 𝔟}` of `𝔞 z ⊕ 𝔟` is `𝔞 (z + β) ⊕ q 𝔟`, for `β` with
`β 𝔞 ⊆ 𝔟`. -/
theorem map_graph (q : Ideal O) {𝔞 𝔟 : FractionalIdeal O⁰ K} (z : ι → ℂ) {β : K}
    (hβ𝔞 : ∀ a ∈ 𝔞, β * a ∈ 𝔟) {L' : Submodule O (IdealPair 𝔞 𝔟)}
    (hL' : ∀ p : IdealPair 𝔞 𝔟,
      p ∈ L' ↔ (p.2 : K) - β * (p.1 : K) ∈ (q : FractionalIdeal O⁰ K) * 𝔟) :
    L'.map (chartMap emb 𝔞 𝔟 z) =
      chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) (z + realPoint emb β) := by
  have hq𝔟 : (q : FractionalIdeal O⁰ K) * 𝔟 ≤ 𝔟 := by
    have h := mul_le_mul_left (coeIdeal_le_one (I := q) (S := O⁰) (P := K)) 𝔟
    rwa [one_mul] at h
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.1, p.1.2, (p.2 : K) - β * (p.1 : K), (hL' p).1 hp, ?_⟩
    rw [chartVec_translate, sub_add_cancel]
    rfl
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hb' : b + β * a ∈ 𝔟 := fractionalIdeal_add_mem (hq𝔟 hb) (hβ𝔞 a ha)
    refine ⟨(⟨a, ha⟩, ⟨b + β * a, hb'⟩), (hL' _).2 ?_, ?_⟩
    · show b + β * a - β * a ∈ (q : FractionalIdeal O⁰ K) * 𝔟
      rw [add_sub_cancel_right]
      exact hb
    · rw [chartVec_translate]
      rfl

/-- Two translation parameters whose difference maps `𝔞` into `𝔟` give the same lattice
`𝔞 (z + β) ⊕ 𝔟`. -/
theorem chartLattice_translate_congr {𝔞 𝔟 : FractionalIdeal O⁰ K} (z : ι → ℂ) {β γ : K}
    (h : ∀ a ∈ 𝔞, (β - γ) * a ∈ 𝔟) :
    chartLattice emb 𝔞 𝔟 (z + realPoint emb β) = chartLattice emb 𝔞 𝔟 (z + realPoint emb γ) := by
  have key : ∀ {β γ : K}, (∀ a ∈ 𝔞, (β - γ) * a ∈ 𝔟) →
      chartLattice emb 𝔞 𝔟 (z + realPoint emb β) ≤ chartLattice emb 𝔞 𝔟 (z + realPoint emb γ) := by
    intro β γ h
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, b + (β - γ) * a, fractionalIdeal_add_mem hb (h a ha), ?_⟩
    rw [chartVec_translate, chartVec_translate]
    congr 1
    ring
  refine le_antisymm (key h) (key fun a ha ↦ ?_)
  have e : (γ - β) * a = -((β - γ) * a) := by ring
  rw [e]
  exact Submodule.neg_mem (𝔟 : Submodule O K) (h a ha)

/-- The sublattice `q 𝔞 z ⊕ 𝔟` of `𝔞 z ⊕ 𝔟`. -/
theorem map_prod (q : Ideal O) (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) :
    ((q • (⊤ : Submodule O (𝔞 : Submodule O K))).prod ⊤).map (chartMap emb 𝔞 𝔟 z) =
      chartLattice emb ((q : FractionalIdeal O⁰ K) * 𝔞) 𝔟 z := by
  have hq𝔞 : (q : FractionalIdeal O⁰ K) * 𝔞 ≤ 𝔞 := by
    have h := mul_le_mul_left (coeIdeal_le_one (I := q) (S := O⁰) (P := K)) 𝔞
    rwa [one_mul] at h
  ext v
  constructor
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨p.1, (mem_smul_top_iff q 𝔞 p.1).1 hp, p.2, p.2.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, hq𝔞 ha⟩, ⟨b, hb⟩),
      ⟨(mem_smul_top_iff q 𝔞 ⟨a, hq𝔞 ha⟩).2 ha, Submodule.mem_top⟩, rfl⟩

end New.BrumerStark
