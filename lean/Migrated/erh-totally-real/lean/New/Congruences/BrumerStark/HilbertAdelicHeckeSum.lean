import New.Congruences.BrumerStark.HilbertHeckeFrames
import New.Congruences.BrumerStark.HilbertLocalizedAdelic
import New.BrumerStark.HilbertOrdinaryProjector

/-!
# The marked T and U sums on finite adelic determinant components

The same set of affine neighbours occurs for both operators. At a good prime the
complementary diagonal neighbour contributes. At a prime above p its marking becomes
divisible, so the ordinary operator omits it.
-/

noncomputable section

open New New.CMType New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}

/-- The finite upper-right entry of the affine neighbour in chart u. -/
def hilbertChartOffset (u : (𝔸f F)ˣ) (s : F) : 𝔸f F :=
  -(algebraMap F (𝔸f F) s) * u⁻¹.val

/-- The affine translate in the chart of the determinant idele u corresponding to s. -/
def hilbertChartTranslate (u : (𝔸f F)ˣ) (w : FinPlace F) (s : F) :=
  diagGL ![u,1] * hilbertHeckeTranslate w (hilbertChartOffset u s)

/-- The rational translations in the u-component range over A⁻¹ modulo q A⁻¹,
where A is the ideal of the inverse determinant idele. -/
def HilbertChartReps (u : (𝔸f F)ˣ) (w : FinPlace F) (S : Finset F) : Prop :=
  let A := (ideleDivisor F u⁻¹).val
  IsCosetReps (colonSubgroup A ((w.asIdeal : FI) * 1)) (colonSubgroup A 1) S

/-- On every finite determinant component, the good T sum and the ordinary U sum
of the actual stabilized eigenvector have its own prime coefficient as eigenvalue. -/
theorem hilbertOrdinaryAdelicForm_hecke (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (u : (𝔸f F)ˣ) (w : FinPlace F) :
    ∃ S : Finset F, HilbertChartReps u w S ∧ S.card = w.q ∧
      ∀ z ∈ hilbertTube V,
        let f := fun g ↦ hilbertOrdinaryAdelicForm H hN g z
        let shifts := ∑ s ∈ S, f (hilbertChartTranslate u w s)
        let eig := ι (a w.asIdeal) * f (diagGL ![u,1])
        (¬w.asIdeal ∣ N → (w.q : ℂ)⁻¹ * (f (diagGL ![u,hilbertPrimeIdele w]) + shifts) = eig) ∧
        (w.asIdeal ∈ above F p → (w.q : ℂ)⁻¹ * shifts = eig) := by
  let A := ideleDivisor F u⁻¹
  let q := w.asIdeal
  let : q.IsMaximal := w.isPrime.isMaximal w.ne_bot
  let : Finite (𝓞 F ⧸ q) := q.finiteQuotientOfFreeOfNeBot w.ne_bot
  obtain ⟨S, hS, hc⟩ := exists_cosetReps q A.ne_zero (one_ne_zero (α := FI))
  refine ⟨S, hS, hc.trans ?_, ?_⟩
  · change Nat.card (𝓞 F ⧸ q) = Ideal.absNorm q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  intro z hz
  obtain ⟨-, c, hlev, -⟩ := H.2.2.choose_spec.1
  let Φ := H.2.2.choose
  let emb := realEmb F
  let f := fun g ↦ hilbertOrdinaryAdelicForm H hN g z
  change (¬q ∣ N → _ = ι (a q) * f _) ∧ (q ∈ above F p → _ = ι (a q) * f _)
  have hd : f (diagGL ![u,1]) = Φ (chartLattice emb A.val 1 z) (oneVec emb) :=
    hilbertAdelicValue_chart hlev hN A _ (hilbert_diagonal_chart u).1 (hilbert_diagonal_chart u).2 z
  have ha (s : F) : f (hilbertChartTranslate u w s) = Φ
      (chartLattice emb ((q : FI)⁻¹ * A.val) 1 (z + realPoint emb s)) (oneVec emb) :=
    hilbertAdelicValue_heckeTranslate hlev hN u w s hz
  constructor
  · intro hoff
    have hv := hilbertAdelicValue_vertical hlev hN u w hoff z
    have ht := H.2.2.choose_spec.2.1 q w.prime hoff A z hz
    change heckeT emb _ q Φ (chartLattice emb A.val 1 z) (oneVec emb) = _ at ht
    rw [New.BrumerStark.heckeT, finsum_supLattices_chartLattice emb q w.ne_bot A.ne_zero one_ne_zero hz hS] at ht
    change (w.q : ℂ)⁻¹ * (f (diagGL ![u,hilbertPrimeIdele w]) + ∑ s ∈ S, f (hilbertChartTranslate u w s)) = _
    rw [hd, show f (diagGL ![u,hilbertPrimeIdele w]) = _ from hv]
    simpa only [ha, mul_one] using! ht
  · intro hp
    obtain ⟨_, _, hu⟩ := H.2.2.choose_spec.2.2 q hp
    have hcusp := heckeU_apply_cusp (emb := emb) q w.ne_bot (q.absNorm : ℂ)⁻¹ Φ
      A.ne_zero (one_ne_zero (α := FI)) (a₀ := (0 : F)) (b₀ := (1 : F))
      (Submodule.zero_mem _) (one_mem_one (𝓞 F)⁰) hS hz
    have h1 : (1 : F) ∉ (q : FI) * 1 := by
      simpa only [coeIdeal_top, inv_one] using
        (one_notMem_mul_inv_coeIdeal (K := F) (q := q) (n := q) (I := ⊤) top_ne_bot (top_sup_eq q) le_rfl)
    have ht := hu A z hz
    rw [chartVec_zero_one] at hcusp
    change heckeU emb _ q Φ (chartLattice emb A.val 1 z) (oneVec emb) = _ at ht
    rw [hcusp] at ht
    change (w.q : ℂ)⁻¹ * (∑ s ∈ S, f (hilbertChartTranslate u w s)) = _
    have hzero : (0 : F) ∈ (q : FI) * A.val := zero_mem _
    simpa only [hd, ha, hzero, ite_true, mul_zero, sub_zero, h1, ite_false,
      chartVec_zero_one, zero_add] using! ht

end ERH.DKRibet
