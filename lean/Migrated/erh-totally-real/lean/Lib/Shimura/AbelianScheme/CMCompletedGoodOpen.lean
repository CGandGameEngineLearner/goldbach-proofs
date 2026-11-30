import Lib.Shimura.AbelianScheme.CMGaloisArithmeticModel
import Lib.Tate.LocalFieldAtPlace

/-! # Completed integral models at the primes of the arithmetic good open -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open IsDedekindDomain.HeightOneSpectrum GroundTheory.Global Filter
open scoped Topology WithZero
namespace New.ModelDescent

/-- The valuation topology on the integers of a finite completion is the
maximal-ideal topology. In particular compatible residue classes have a limit. -/
theorem isAdicComplete_completionIntegers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsAdicComplete (maximalIdeal (v.adicCompletionIntegers K)) (v.adicCompletionIntegers K) := by
  let V := v.adicCompletionIntegers K
  let F := v.adicCompletion K
  obtain ⟨t, ht⟩ := v.intValuation_exists_uniformizer
  let π := algebraMap (𝓞 K) F t
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := by
    exact (valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K t)).trans
      ((valuation_of_algebraMap v t).trans ht)
  have pos : 0 < ‖π‖ := norm_pos_iff.mpr fun h ↦ WithZero.exp_ne_zero (hπ.symm.trans (h ▸ map_zero _))
  have small : ‖π‖ < 1 := by rw [Valued.toNormedField.norm_lt_one_iff, hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
  have test (n : ℕ) (x y : V) :
      x ≡ y [SMOD ((maximalIdeal V) ^ n • ⊤ : Submodule V V)] ↔ ‖(x : F) - y‖ ≤ ‖π‖ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_maximalIdeal_pow_adicCompletionIntegers_iff,
      ← norm_pow, Valued.toNormedField.norm_le_iff, map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have h (n : ℕ) : ‖(x : F)‖ ≤ ‖π‖ ^ n := by simpa using (test n x 0).mp (hx n)
    exact Subtype.ext (norm_le_zero_iff.mp (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small) h))
  · intro f hf
    have hc (n : ℕ) : dist (f n : F) (f (n+1)) ≤ 1 * ‖π‖ ^ n := by
      rw [dist_eq_norm, one_mul]; exact (test n _ _).mp (hf n.le_succ)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 small hc)
    have integral : ‖z‖ ≤ 1 := le_of_tendsto' hz.norm fun n ↦ Valued.toNormedField.norm_le_one_iff.mpr (f n).2
    refine ⟨⟨z, Valued.toNormedField.norm_le_one_iff.mp integral⟩, fun n ↦ (test n _ _).mpr ?_⟩
    exact le_of_tendsto (tendsto_const_nhds.sub hz).norm (eventually_atTop.mpr ⟨n, fun m hm ↦ (test n _ _).mp (hf hm)⟩)

/-- Pull the open integral model to the actual completed DVR. Its generic
fibre is the canonical base change of the named number-field group. -/
theorem hasCompleteGoodModelAt_of_mem_open {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {W : (Spec (.of (𝓞 K))).Opens} {ne : (W : Set (Spec (.of (𝓞 K)))).Nonempty}
    (A : Over (W : Scheme.{0})) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {p : (Over.map (genericInclOfNonempty (K := K) W ne)).obj X ⟶ A} (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ W) :
    HasCompleteGoodModelAt X v := by
  let V := v.adicCompletionIntegers K
  let F := v.adicCompletion K
  let b := specMap (algebraMap (𝓞 K) V)
  have centre : b (closedPoint V) = (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum (𝓞 K)) := by
    apply PrimeSpectrum.ext
    exact Ideal.ext (GroundTheory.Global.algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff v)
  let δ : Spec (.of V) ⟶ (W : Scheme.{0}) := IsOpenImmersion.lift W.ι b (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨b x, ((specializes_closedPoint x).map b.continuous).mem_open W.isOpen (centre ▸ hv)⟩,rfl⟩)
  have hδ : δ ≫ W.ι = b := IsOpenImmersion.lift_fac _ _ _
  let η := genericInclOfNonempty (K := K) W ne
  let β := specMap (algebraMap V F)
  let γ := specMap (algebraMap K F)
  have eqn : β ≫ δ = γ ≫ η := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, hδ, Category.assoc, genericInclOfNonempty_comp]
    have tower : (algebraMap V F).comp (algebraMap (𝓞 K) V) = (algebraMap K F).comp (algebraMap (𝓞 K) K) := rfl
    exact (spMap_comp_eq tower).trans (spMap_comp_eq rfl).symm
  obtain ⟨_, compare, _⟩ := compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := X) γ) hp
  obtain ⟨q, hq, _⟩ := factor_linear_base_change β δ eqn compare
  have : IsAdicComplete (maximalIdeal V) V := isAdicComplete_completionIntegers v
  refine ⟨F,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,this,inferInstance,
    inferInstance,inferInstance,inferInstance,(Over.pullback δ).obj A,inferInstance,inferInstance,q,hq,?_⟩
  intro z
  rw [← GroundTheory.Global.algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff (K := K) v z]
  have eqz : algebraMap V F (algebraMap (𝓞 K) V z) = algebraMap K F (algebraMap (𝓞 K) K z) :=
    rfl
  exact ⟨fun h ↦ ⟨_,h,eqz⟩, fun ⟨y,hy,h⟩ ↦ (FaithfulSMul.algebraMap_injective V F (h.trans eqz.symm)) ▸ hy⟩

end New.ModelDescent
