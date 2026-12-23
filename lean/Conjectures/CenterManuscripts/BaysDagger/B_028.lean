import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_025
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_002
import Conjectures.CenterManuscripts.BaysDagger.B_025
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_026
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_009

section BaysSec_212




 





















































































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Filter
  Topology
open scoped Pointwise

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]


 
theorem toMatrix'_pi_apply [DecidableEq ι] (l : ι → Dual K (ι → K)) (i j : ι) :
    LinearMap.toMatrix' (LinearMap.pi l) i j = l i (Pi.single j 1) := by
  simp [LinearMap.toMatrix'_apply]

omit [Fintype ι] in
 
theorem det_pi_ne_zero [Finite ι] {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    LinearMap.det (LinearMap.pi l) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set ψ : Dual K (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun j ↦ Module.Dual.eval K (ι → K) (Pi.single j 1) with hψ
  have hψinj : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ℓ hℓ
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    have := congrFun hℓ j
    simpa [hψ] using this
  have hrows : LinearIndependent K fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i := by
    have : (fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i) = ψ ∘ l := by
      funext i; funext j; simp [hψ]
    rw [this]
    exact hl.map' ψ hψinj
  rw [← LinearMap.det_toMatrix']
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hrows)
    |>.ne_zero

end LinearMap

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}



 
def approxDomain (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Set (ι → K) :=
  {x | (∀ (v : InfinitePlace K) (i : ι), v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}




 
def approxModule (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule (𝓞 K) (ι → K) :=
  { carrier := {x | (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ |Q| ^ c v.1 i) ∧
      ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}
  , add_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
      · rw [map_add]
        exact (v.add_le _ _).trans (max_le (hx v hv i) (hy v hv i))
      · exact (v.add_le _ _).trans (max_le (hx' v hv j) (hy' v hv j))
  , zero_mem' := by
      refine ⟨fun v _ i ↦ ?_, fun v _ j ↦ ?_⟩
      · rw [map_zero, map_zero]; exact Real.rpow_nonneg (abs_nonneg Q) _
      · simp
  , smul_mem' := by
      rintro a x ⟨hx, hx'⟩
      have ha : ∀ v : FinitePlace K, v (a : K) ≤ 1 := fun v ↦ FinitePlace.apply_le_one v a
      refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
      · rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx v hv i)
      · rw [Pi.smul_apply, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx' v hv j) }

variable [Fintype ι]




 
def approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Set (ι → mixedSpace K) :=
  {z | ∀ (w : InfinitePlace K) (i : ι),
    normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤ Q ^ c w.1 i}

 
noncomputable def approxLattice (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    Submodule ℤ (ι → mixedSpace K) :=
  (approxModule Sfin L c Q).mixedImage


 
noncomputable def approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ℝ :=
  ∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i + ∑ v ∈ Sfin, ∑ i, c v.1 i


 
theorem approxDomain_eq (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) :
    approxDomain Sfin L c Q =
      {x | x ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ approxBody L c Q} := by
  have hform : ∀ (w : InfinitePlace K) (i : ι) (x : ι → K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * mixedEmbedding K (x j))
        = w (L w.1 i x) := by
    intro w i x
    rw [← normAtPlace_apply w]
    congr 1
    simp_rw [← map_mul, ← map_sum]
    congr 1
    conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
    simp [map_sum, mul_comm]
  ext x
  simp only [approxDomain, Set.mem_ofPred_eq, approxBody, approxModule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, hform, abs_of_nonneg hQ]
  tauto


omit [NumberField K] in
private theorem bp212_sum_mixedEmbedding_mul_eq [DecidableEq ι] (l : Dual K (ι → K))
    (z : ι → mixedSpace K) (i : ι)
    (L' : ι → Dual K (ι → K)) (hl : L' i = l) :
    ∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * z j
      = (((LinearMap.toMatrix' (LinearMap.pi L')).map (mixedEmbedding K)) *ᵥ z) i := by
  simp [Matrix.mulVec, dotProduct, hl, Pi.basisFun_apply]

omit [NumberField K] in
 
theorem convex_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Convex ℝ (approxBody L c Q) := by
  intro x hx y hy a b ha hb hab w i
  have hxy : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a • x + b • y) j
      = a • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j
        + b • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j := by
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, Finset.smul_sum,
      Finset.sum_add_distrib]
  rw [hxy]
  refine (normAtPlace_add_le _ _ _).trans ?_
  rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j) ≤
      Q ^ c w.1 i :=
    hx w i
  have h2 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j) ≤
      Q ^ c w.1 i :=
    hy w i
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  have : a * Q ^ c w.1 i + b * Q ^ c w.1 i = Q ^ c w.1 i := by rw [← add_mul, hab, one_mul]
  linarith

omit [NumberField K] in
 
theorem neg_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q) :
    -z ∈ approxBody L c Q := by
  intro w i
  simpa [Finset.sum_neg_distrib, normAtPlace_neg] using hz w i

omit [NumberField K] in
 
theorem isClosed_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : IsClosed (approxBody L c Q) := by
  have : approxBody L c Q = ⋂ (w : InfinitePlace K) (i : ι),
      {z | normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        Q ^ c w.1 i} := by
    ext z; simp [approxBody]
  rw [this]
  refine isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_apply j))

 
theorem approxBody_mem_nhds_zero (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) : approxBody L c Q ∈ nhds 0 := by
  have h : ∀ (w : InfinitePlace K) (i : ι), ∀ᶠ z in nhds (0 : ι → mixedSpace K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) < Q ^ c w.1 i := by
    intro w i
    have hcont : Continuous fun z : ι → mixedSpace K ↦
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) :=
      (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_apply j))
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using Real.rpow_pos_of_pos hQ _
  filter_upwards [Filter.eventually_all.2 fun w ↦ Filter.eventually_all.2 (h w)] with z hz
  exact fun w i ↦ (hz w i).le

omit [NumberField K] in


 
theorem mul_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q)
    {a : mixedSpace K} (ha : ∀ w, normAtPlace w a ≤ 1) :
    (fun j ↦ a * z j) ∈ approxBody L c Q := by
  intro w i
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a * z j)
      = a * ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, map_mul]
  exact (mul_le_of_le_one_left (normAtPlace_nonneg _ _) (ha w)).trans (hz w i)

omit [NumberField K] in
 
theorem mem_smul_approxBody_iff {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q t : ℝ} (ht : 0 < t) {z : ι → mixedSpace K} :
    z ∈ t • approxBody L c Q ↔ ∀ (w : InfinitePlace K) (i : ι),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        t * Q ^ c w.1 i := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  refine forall_congr' fun w ↦ forall_congr' fun i ↦ ?_
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (t⁻¹ • z) j
      = t⁻¹ • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  rw [this, normAtPlace_smul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]

omit [NumberField K] in

 
theorem normAtPlace_sum_mixedEmbedding (l : Dual K (ι → K)) (w : InfinitePlace K) (x : ι → K) :
    normAtPlace w (∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * mixedEmbedding K (x j)) =
      w (l x) := by
  rw [← normAtPlace_apply w]
  congr 1
  simp_rw [← map_mul, ← map_sum]
  congr 1
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum, mul_comm]

open scoped Classical in

 
theorem isBounded_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Bornology.IsBounded (approxBody L c Q) := by
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ LinearMap.toMatrix' (LinearMap.pi (L w.1)) with hM
  have hdet : ∀ w, (M w).det ≠ 0 := fun w ↦ by
    rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL w)
  set R : ℝ := ∑ w : InfinitePlace K, ∑ j : ι, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| with hR
  have hloc : ∀ z ∈ approxBody L c Q, ∀ (w : InfinitePlace K) (j : ι),
      normAtPlace w (z j) ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| := by
    intro z hz w j
    have hinv : (M w)⁻¹ * M w = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet w))
    have hz' : z = (((M w)⁻¹).map (mixedEmbedding K)) *ᵥ (((M w).map (mixedEmbedding K)) *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec]
    rw [hz']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine (Finset.le_sum_of_subadditive (normAtPlace w) (map_zero _).le (normAtPlace_add_le w)
      _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_mul, normAtPlace_apply]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    have := hz w i
    rw [bp212_sum_mixedEmbedding_mul_eq _ z i (L w.1) rfl] at this
    exact this.trans (le_abs_self _)
  have hR0 : ∀ (w : InfinitePlace K) (j : ι), 0 ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| :=
    fun w j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (abs_nonneg _)
  have hle : ∀ (w : InfinitePlace K) (j : ι), ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| ≤ R := by
    intro w j
    rw [hR]
    refine (Finset.single_le_sum (f := fun j ↦ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun j _ ↦ hR0 w j) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun w : InfinitePlace K ↦
      ∑ j, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j) (Finset.mem_univ w)
  have hRnn : 0 ≤ R := Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j
  refine (Metric.isBounded_closedBall (x := (0 : ι → mixedSpace K)) (r := R)).subset
    fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRnn]
  intro j
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun w _ ↦ (hloc z hz w j).trans (hle w j)


omit [Fintype ι] in

 
theorem fg_approxModule [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : (approxModule Sfin L c Q).FG := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  set M : FinitePlace K → Matrix ι ι K :=
    fun v ↦ LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
  set R : FinitePlace K → ℝ := fun v ↦ ∑ j, ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i with hR
  have hR0 : ∀ v : FinitePlace K, ∀ j, 0 ≤ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i := fun v j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (Real.rpow_nonneg (abs_nonneg Q) _)
  have hbound : ∀ x ∈ approxModule Sfin L c Q, ∀ v ∈ Sfin, ∀ j, v (x j) ≤ R v := by
    intro x hx v hv j
    have hdet : (M v).det ≠ 0 := by
      rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL v hv)
    have hinv : (M v)⁻¹ * M v = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
    set y := M v *ᵥ x with hy
    have hx' : x = (M v)⁻¹ *ᵥ y := by rw [hy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hyi : ∀ i, y i = L v.1 i x := fun i ↦ by
      rw [hy, hM, LinearMap.toMatrix'_mulVec]; rfl
    have hxj : x j = ∑ i, (M v)⁻¹ j i * y i := by
      conv_lhs => rw [hx']
      rfl
    rw [hxj]
    refine (AbsoluteValue.sum_le _ _ _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i)
      (fun j _ ↦ hR0 v j) (Finset.mem_univ j))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_mul, hyi i]
    exact mul_le_mul_of_nonneg_left (hx.1 v hv i) (apply_nonneg _ _)
  have hRnn : ∀ v, 0 ≤ R v := fun v ↦ Finset.sum_nonneg fun j _ ↦ hR0 v j
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + R v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hRnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hle : approxModule Sfin L c Q ≤
      Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j) := by
    intro x hx
    have hint : ∀ j, ∃ z : 𝓞 K, (z : K) = d * x j := fun j ↦
      FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦ by
        rw [map_mul]
        by_cases hv : v ∈ Sfin
        · calc v (d : K) * v (x j) ≤ (1 + R v)⁻¹ * R v :=
                mul_le_mul (hd v hv) (hbound x hx v hv j) (apply_nonneg _ _)
                  (inv_nonneg.2 (by linarith [hRnn v]))
            _ ≤ 1 := by
                rw [inv_mul_le_iff₀ (by linarith [hRnn v])]; linarith
        · exact (mul_le_mul (FinitePlace.apply_le_one v d) (hx.2 v hv j) (apply_nonneg _ _)
            zero_le_one).trans_eq (one_mul 1)
    choose z hz using hint
    have hsum : x = ∑ j, z j • ((d : K)⁻¹ • Pi.basisFun K ι j) := by
      funext k
      classical
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, Algebra.smul_def]
        change x k = (z k : K) * (d : K)⁻¹
        rw [hz k]
        field_simp
      · intro j _ hj
        rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hj),
          smul_zero, smul_zero]
      · simp
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : IsNoetherian (𝓞 K)
      (Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j)) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  exact Submodule.FG.of_le_of_isNoetherian hle

omit [Fintype ι] in
 
theorem span_approxModule [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) : Submodule.span K (approxModule Sfin L c Q : Set (ι → K)) = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  set S : FinitePlace K → ℝ :=
    fun v ↦ ∑ i, ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i with hS
  have hQc : ∀ (v : FinitePlace K) i, 0 < |Q| ^ c v.1 i := fun v i ↦
    Real.rpow_pos_of_pos (abs_pos.2 hQ) _
  have hS0 : ∀ v : FinitePlace K, ∀ i, 0 ≤ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i :=
    fun v i ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le
  have hSnn : ∀ v, 0 ≤ S v := fun v ↦ Finset.sum_nonneg fun i _ ↦ hS0 v i
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + S v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hSnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hmem : ∀ j, (d : K) • Pi.basisFun K ι j ∈ approxModule Sfin L c Q := by
    intro j
    refine ⟨fun v hv i ↦ ?_, fun v hv k ↦ ?_⟩
    · rw [map_smul, smul_eq_mul, map_mul]
      have h1 : v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i ≤ S v :=
        (Finset.single_le_sum (f := fun j ↦ v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
          (fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
            (fun i _ ↦ hS0 v i) (Finset.mem_univ i))
      rw [div_le_iff₀ (hQc v i)] at h1
      calc v (d : K) * v (L v.1 i (Pi.basisFun K ι j))
          ≤ (1 + S v)⁻¹ * v (L v.1 i (Pi.basisFun K ι j)) :=
            mul_le_mul_of_nonneg_right (hd v hv) (apply_nonneg _ _)
        _ ≤ |Q| ^ c v.1 i := by
            rw [inv_mul_le_iff₀ (by linarith [hSnn v])]
            nlinarith [hQc v i]
    · rw [Pi.smul_apply, smul_eq_mul, map_mul]
      refine (mul_le_mul (FinitePlace.apply_le_one v d) ?_ (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)
      classical
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs <;> simp
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have : Pi.basisFun K ι j = (d : K)⁻¹ • ((d : K) • Pi.basisFun K ι j) := by
    rw [inv_smul_smul₀ hdK]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

open scoped Classical in
 
private noncomputable def bp212_approxDetBound (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ)
    (v : FinitePlace K) : ℝ :=
  if v ∈ Sfin then (v (LinearMap.det (LinearMap.pi (L v.1))))⁻¹ * ∏ i, v.floorValue (Q ^ c v.1 i)
  else 1

omit [NumberField K] in
private theorem bp212_toMatrix__mul_transpose [DecidableEq ι] (l : ι → Dual K (ι → K))
    (x : ι → ι → K) :
    LinearMap.toMatrix' (LinearMap.pi l) * (Matrix.of x)ᵀ = Matrix.of fun i k ↦ l i (x k) := by
  ext i k
  have := congrFun (LinearMap.toMatrix'_mulVec (LinearMap.pi l) (x k)) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

private theorem bp212_apply_det_le_approxDetBound [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K)
    (x : ι → ι → K) (hx : ∀ k, x k ∈ approxModule Sfin L c Q) :
    v (Matrix.of x).det ≤ bp212_approxDetBound Sfin L c Q v := by
  classical
  unfold bp212_approxDetBound
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    have hbound : v (M * (Matrix.of x)ᵀ).det ≤ ∏ i, v.floorValue (Q ^ c v.1 i) := by
      rw [hM, bp212_toMatrix__mul_transpose]
      refine FinitePlace.apply_det_le_prod v _ (fun i ↦ (v.floorValue_pos _).le) fun i k ↦ ?_
      rw [Matrix.of_apply]
      exact v.apply_le_floorValue (((hx k).1 v hv i).trans_eq (by rw [abs_of_pos hQ]))
    rw [Matrix.det_mul, Matrix.det_transpose, map_mul] at hbound
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [← hdetM, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact hbound
  · refine (FinitePlace.apply_det_le_prod v _ (fun _ ↦ zero_le_one) fun k j ↦ ?_).trans_eq (by simp)
    exact (hx k).2 v hv j


omit [Fintype ι] in

 
private theorem bp212_exists_smul_mem_approxModule [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) (v : FinitePlace K) (u : ι → ι → K)
    (hv : v ∈ Sfin → ∀ i k, v (L v.1 i (u k)) ≤ Q ^ c v.1 i)
    (hv' : v ∉ Sfin → ∀ k j, v (u k j) ≤ 1) :
    ∃ s : 𝓞 K, v (s : K) = 1 ∧ ∀ k, (s : K) • u k ∈ approxModule Sfin L c Q := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  have hQc : ∀ (w : FinitePlace K) i, 0 < Q ^ c w.1 i := fun w i ↦ Real.rpow_pos_of_pos hQ _
  set S : FinitePlace K → ℝ := fun w ↦ ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i +
    ∑ k, ∑ j, w (u k j) with hS
  have hS0 : ∀ w, 0 ≤ S w := fun w ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
      (hQc w i).le)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _)
  have hSL : ∀ w i k, w (L w.1 i (u k)) ≤ (1 + S w) * Q ^ c w.1 i := by
    intro w i k
    have h1 : w (L w.1 i (u k)) / Q ^ c w.1 i ≤ S w := by
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _))
      refine (Finset.single_le_sum (f := fun k ↦ w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le) (Finset.mem_univ k)).trans ?_
      exact Finset.single_le_sum (f := fun i ↦ ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le)
        (Finset.mem_univ i)
    rw [div_le_iff₀ (hQc w i)] at h1
    nlinarith [hQc w i]
  have hSu : ∀ w k j, w (u k j) ≤ 1 + S w := by
    intro w k j
    have : w (u k j) ≤ ∑ k, ∑ j, w (u k j) :=
      (Finset.single_le_sum (f := fun j ↦ w (u k j)) (fun j _ ↦ apply_nonneg _ _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ j, w (u k j))
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) (Finset.mem_univ k))
    have : ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i ≥ 0 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
        (hQc w i).le
    simp only [hS]
    linarith
  
  have hbad : {w : FinitePlace K | ∃ k j, u k j ≠ 0 ∧ w (u k j) ≠ 1}.Finite := by
    refine (Set.finite_iUnion (ι := {p : ι × ι // u p.1 p.2 ≠ 0})
      fun p ↦ FinitePlace.hasFiniteMulSupport p.2).subset ?_
    rintro w ⟨k, j, hkj, hw⟩
    exact Set.mem_iUnion.2 ⟨⟨(k, j), hkj⟩, hw⟩
  set T : Finset (FinitePlace K) := (Sfin ∪ hbad.toFinset).erase v with hT
  obtain ⟨s, hs1, hsT⟩ := FinitePlace.exists_apply_eq_one_forall_apply_le v T
    (Finset.notMem_erase v _) (ε := fun w ↦ (1 + S w)⁻¹)
    fun w _ ↦ inv_pos.2 (by linarith [hS0 w])
  refine ⟨s, hs1, fun k ↦ ⟨fun w hw i ↦ ?_, fun w hw j ↦ ?_⟩⟩
  · rw [abs_of_pos hQ, map_smul, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv hw i k
    · have hwT : w ∈ T := by
        rw [hT, Finset.mem_erase]
        exact ⟨hwv, Finset.mem_union_left _ hw⟩
      calc w (s : K) * w (L w.1 i (u k)) ≤ (1 + S w)⁻¹ * ((1 + S w) * Q ^ c w.1 i) :=
            mul_le_mul (hsT w hwT) (hSL w i k) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = Q ^ c w.1 i := by
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith [hS0 w]), one_mul]
  · rw [Pi.smul_apply, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv' hw k j
    by_cases hwT : w ∈ T
    · calc w (s : K) * w (u k j) ≤ (1 + S w)⁻¹ * (1 + S w) :=
            mul_le_mul (hsT w hwT) (hSu w k j) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = 1 := inv_mul_cancel₀ (by linarith [hS0 w])
    · have hgood : w (u k j) ≤ 1 := by
        by_contra hcon
        push Not at hcon
        apply hwT
        rw [hT, Finset.mem_erase]
        refine ⟨hwv, Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨k, j, ?_, hcon.ne'⟩)⟩
        rintro h
        rw [h, map_zero] at hcon
        linarith
      exact (mul_le_mul (FinitePlace.apply_le_one w s) hgood (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)


private theorem bp212_exists_det_eq_approxDetBound [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K) :
    ∃ x : ι → ι → K, (∀ k, x k ∈ approxModule Sfin L c Q) ∧
      v (Matrix.of x).det = bp212_approxDetBound Sfin L c Q v := by
  classical
  unfold bp212_approxDetBound
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    choose π hπ using fun i ↦ v.exists_apply_eq_floorValue (Q ^ c v.1 i)
    set u : ι → ι → K := fun k ↦ M⁻¹ *ᵥ Pi.single k (π k) with hu
    have hMu : ∀ k, M *ᵥ u k = Pi.single k (π k) := fun k ↦ by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hne),
        Matrix.one_mulVec]
    have hLu : ∀ i k, L v.1 i (u k) = (Pi.single k (π k) : ι → K) i := fun i k ↦ by
      rw [← hMu k, hM, LinearMap.toMatrix'_mulVec]
      rfl
    have hdiag : M * (Matrix.of u)ᵀ = Matrix.diagonal π := by
      rw [hM, bp212_toMatrix__mul_transpose]
      ext i k
      rw [Matrix.of_apply, hLu, Matrix.diagonal_apply, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    obtain ⟨s, hs1, hsmem⟩ := bp212_exists_smul_mem_approxModule (Sfin := Sfin) (L := L) c hQ v u
      (fun _ i k ↦ by
        rw [hLu, Pi.single_apply]
        split_ifs with hik
        · subst hik
          rw [hπ]
          exact v.floorValue_le (Real.rpow_pos_of_pos hQ _)
        · rw [map_zero]
          exact (Real.rpow_pos_of_pos hQ _).le)
      fun h ↦ (h hv).elim
    refine ⟨fun k ↦ (s : K) • u k, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • u k) = (s : K) • Matrix.of u := by
      ext k j
      simp [Algebra.smul_def]
    have hU : M.det * (Matrix.of u).det = ∏ i, π i := by
      rw [← Matrix.det_transpose (Matrix.of u), ← Matrix.det_mul, hdiag, Matrix.det_diagonal]
    have hvU := congrArg v hU
    rw [map_mul, map_prod] at hvU
    simp_rw [hπ] at hvU
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [hsU, Matrix.det_smul, map_mul, map_pow, hs1, one_pow, one_mul, ← hdetM,
      eq_inv_mul_iff_mul_eq₀ hpos.ne']
    exact hvU
  · obtain ⟨s, hs1, hsmem⟩ := bp212_exists_smul_mem_approxModule (Sfin := Sfin) (L := L) c hQ v
      (fun k ↦ Pi.single k 1) (fun h ↦ (hv h).elim)
      (fun _ k j ↦ by
        rw [Pi.single_apply]
        split_ifs <;> simp)
    refine ⟨fun k ↦ (s : K) • Pi.single k 1, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • (Pi.single k 1 : ι → K)) = (s : K) • 1 := by
      ext k j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm, Algebra.smul_def]
    rw [hsU, Matrix.det_smul, Matrix.det_one, mul_one, map_pow, hs1, one_pow]

omit [Fintype ι] in
 
theorem discreteTopology_approxLattice [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    DiscreteTopology (approxLattice Sfin L c Q) :=
  (approxModule Sfin L c Q).discreteTopology_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in
 
theorem isZLattice_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0)
    [DiscreteTopology (approxLattice Sfin L c Q)] : IsZLattice ℝ (approxLattice Sfin L c Q) := by
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage :=
    ‹DiscreteTopology (approxLattice Sfin L c Q)›
  exact (approxModule Sfin L c Q).isZLattice_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in



 
theorem covolume_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ZLattice.covolume (approxLattice Sfin L c Q) =
      (∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) *
        ∏ i, (v.floorValue (Q ^ c v.1 i))⁻¹) *
      ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  rw [approxLattice, Submodule.covolume_mixedImage _ (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ.ne') (B := bp212_approxDetBound Sfin L c Q)
    (bp212_apply_det_le_approxDetBound hL c hQ) (bp212_exists_det_eq_approxDetBound hL c hQ)]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset (s := Sfin)]
  · rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [bp212_approxDetBound, hv, ↓reduceIte]
    rw [mul_inv, inv_inv, Finset.prod_inv_distrib]
  · intro v hv
    by_contra hvS
    exact hv (by simp only [bp212_approxDetBound, Finset.mem_coe.not.1 hvS, ↓reduceIte])

end NumberField
end
end BaysSec_212

section BaysSec_213




 

















































































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise Topology

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}



 
theorem linearIndependent_pi [Finite ι] {κ : Type*} {x : κ → ι → K}
    (hx : LinearIndependent ℚ x) : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (x k j)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set P := Pi.basis fun _ : ι ↦ latticeBasis K
  set Q := Pi.basis fun _ : ι ↦ integralBasis K
  have hc : LinearIndependent ℚ (fun k ↦ Q.equivFun (x k)) :=
    hx.map' Q.equivFun.toLinearMap Q.equivFun.ker
  have hR := (linearIndependent_algebraMap_comp_iff (S := ℝ)).2 hc
  refine LinearIndependent.of_comp P.equivFun.toLinearMap ?_
  convert hR using 1
  ext k ⟨j, r⟩
  simp [P, Q, latticeBasis_repr_apply]

 
theorem finrank_pi [Fintype ι] : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

end NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}




 
noncomputable def successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
    (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x}

variable {Λ : Submodule (𝓞 K) (ι → K)} {B : Set (ι → mixedSpace K)} {i : ℕ}

 
theorem successiveMinimum_le {t : ℝ} (ht : 0 < t) {x : Fin (i + 1) → ι → K}
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B)
    (hind : LinearIndependent K x) : successiveMinimum Λ B i ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, x, hx, hind⟩

 
theorem successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K)) (B : Set (ι → mixedSpace K))
    (i : ℕ) : 0 ≤ successiveMinimum Λ B i :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le


 
theorem successiveMinimum_eq_zero_of_le [Fintype ι] (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (hi : Fintype.card ι ≤ i) : successiveMinimum Λ B i = 0 := by
  have hempty : {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧
        LinearIndependent K x} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro - ⟨x, -, hind⟩
    have := hind.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this
    omega
  rw [successiveMinimum, hempty, Real.sInf_empty]

variable [NumberField K]

variable (K) in

 
noncomputable def reducedIntegralBasis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K) :=
  (exists_basis_house_le K).choose

variable (K) in


 
noncomputable def integralBasisHouse : ℝ :=
  ⨆ r, house (reducedIntegralBasis K r : K)

 
theorem house_integralBasis_le (r : Fin (finrank ℚ K)) :
    house (reducedIntegralBasis K r : K) ≤ integralBasisHouse K :=
  le_ciSup (f := fun r ↦ house (reducedIntegralBasis K r : K)) (Set.finite_range _).bddAbove r


 
theorem apply_integralBasis_le (w : InfinitePlace K) (r : Fin (finrank ℚ K)) :
    w (reducedIntegralBasis K r : K) ≤ integralBasisHouse K := by
  rw [← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (house_integralBasis_le r)

variable (K) in
 
theorem one_le_integralBasisHouse : 1 ≤ integralBasisHouse K := by
  have r : Fin (finrank ℚ K) := ⟨0, finrank_pos⟩
  refine le_trans ?_ (house_integralBasis_le r)
  refine one_le_house_of_isIntegral (reducedIntegralBasis K r).isIntegral_coe ?_
  exact_mod_cast (reducedIntegralBasis K).ne_zero r

variable (K) in
 
theorem integralBasisHouse_le : integralBasisHouse K ≤ reducedBasisBound K := by
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0, finrank_pos⟩⟩
  exact ciSup_le (exists_basis_house_le K).choose_spec

 
private noncomputable def bp213_embedQ : (ι → K) →ₗ[ℚ] (ι → mixedSpace K) :=
  LinearMap.pi fun j ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap ∘ₗ LinearMap.proj j

private theorem bp213_embedQ_apply (x : ι → K) :
    (bp213_embedQ x : ι → mixedSpace K) = fun j ↦ mixedEmbedding K (x j) := rfl



 
private theorem bp213_exists_linearIndependent_comp {m : ℕ} {u : Fin (finrank ℚ K * m) → ι → K}
    (h : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u k j))) :
    ∃ s : Fin m → Fin (finrank ℚ K * m), LinearIndependent K (u ∘ s) ∧
      ∀ j, (s j).val ≤ finrank ℚ K * j.val := by
  have h' : LinearIndependent ℝ (bp213_embedQ ∘ u) := by
    have : (bp213_embedQ ∘ u : Fin _ → ι → mixedSpace K) = fun k j ↦ mixedEmbedding K (u k j) :=
      funext fun k ↦ bp213_embedQ_apply (u k)
    rw [this]
    exact h
  exact LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) (K := K)
    (V := ι → K) (W := ι → mixedSpace K) bp213_embedQ h'

section Lattice

variable [Fintype ι]

open scoped Classical in

 
private theorem bp213_exists_extraction (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ∃ y : Fin (Fintype.card ι) → ι → K, LinearIndependent K y ∧ ∀ k, y k ∈ Λ ∧
      gauge B (fun j ↦ mixedEmbedding K (y k j)) ≤
        ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMinimum Λ.mixedImage hB₀ hB₁ hB₂ hB₃
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  choose u huΛ hu using fun j ↦ Submodule.mem_mixedImage.1 (hvL j)
  set u' : Fin (finrank ℚ K * Fintype.card ι) → ι → K := fun j ↦ u (Fin.cast hdim.symm j)
  have hu' : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u' k j)) := by
    have : (fun k j ↦ mixedEmbedding K (u' k j)) = v ∘ Fin.cast hdim.symm := by
      ext j : 1
      simp only [Function.comp_apply, u', hu]
    rw [this]
    exact hvind.comp _ (Fin.cast_injective _)
  obtain ⟨s, hsind, hsle⟩ := bp213_exists_linearIndependent_comp hu'
  refine ⟨u' ∘ s, hsind, fun k ↦ ⟨huΛ _, ?_⟩⟩
  have hk : finrank ℚ K * k < finrank ℝ (ι → mixedSpace K) := by
    rw [hdim]
    exact Nat.mul_lt_mul_of_pos_left k.isLt Module.finrank_pos
  calc gauge B (fun j ↦ mixedEmbedding K ((u' ∘ s) k j))
      = ZLattice.successiveMinimum Λ.mixedImage B (Fin.cast hdim.symm (s k)) := by
        rw [← hvg, ← hu]; rfl
    _ ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) :=
        ZLattice.successiveMinimum_le_of_le (by simpa using hsle k) hk hB₀ hB₁ hB₂

open scoped Classical in

 
private theorem bp213_exists_mem_admissible (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ∃ t : ℝ, 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := bp213_exists_extraction Λ hB₀ hB₁ hB₂ hB₃
  set x : Fin (i + 1) → ι → K := fun k ↦ y (Fin.castLE hi k)
  set t : ℝ := 1 + ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hlt : ∀ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) < t := fun k ↦ by
    have : gauge B (fun j ↦ mixedEmbedding K (x k j)) ≤
        ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.single_le_sum (f := fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
        (fun k _ ↦ gauge_nonneg _) (Finset.mem_univ k)
    linarith
  refine ⟨t, ?_, x, fun k ↦ ⟨(hy _).1, mem_smul_of_gauge_lt hB₀ h₀ (hlt k)⟩, ?_⟩
  · have : (0 : ℝ) ≤ ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.sum_nonneg fun k _ ↦ gauge_nonneg _
    linarith
  · exact hyind.comp _ (Fin.castLE_injective hi)

open scoped Classical in

 
theorem le_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hi : i < Fintype.card ι)
    {c : ℝ} (H : ∀ t : ℝ, 0 < t → ∀ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) → LinearIndependent K x →
        c ≤ t) :
    c ≤ successiveMinimum Λ B i :=
  le_csInf (bp213_exists_mem_admissible Λ hB₀ hB₁ hB₂ hB₃ hi) fun _ ht ↦
    H _ ht.1 _ ht.2.choose_spec.1 ht.2.choose_spec.2

open scoped Classical in

 
theorem successiveMinimum_le_of_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    {j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card ι) :
    successiveMinimum Λ B i ≤ successiveMinimum Λ B j := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hj fun t ht x hx hind ↦ ?_
  have hle : i + 1 ≤ j + 1 := by omega
  exact successiveMinimum_le ht (x := fun k ↦ x (k.castLE hle)) (fun k ↦ hx _)
    (hind.comp _ (Fin.castLE_injective hle))

open scoped Classical in

 
theorem successiveMinimum_mixedImage_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B i ≤ successiveMinimum Λ B i := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  exact ZLattice.successiveMinimum_le ht (v := fun k j ↦ mixedEmbedding K (x k j))
    (fun k ↦ ⟨(hx k).2, Submodule.mem_mixedImage.2 ⟨x k, (hx k).1, rfl⟩⟩)
    (mixedEmbedding.linearIndependent_pi (hind.restrict_scalars' ℚ))

open scoped Classical in
 
theorem successiveMinimum_pos (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) : 0 < successiveMinimum Λ B i := by
  have hi' : i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    nlinarith [Module.finrank_pos (R := ℚ) (M := K)]
  exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hi').trans_le
    (successiveMinimum_mixedImage_le Λ hB₀ hB₁ hB₂ hB₃ hi)

open scoped Classical in


 
theorem successiveMinimum_le_successiveMinimum_mixedImage (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * i) := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := bp213_exists_extraction Λ hB₀ hB₁ hB₂ hB₃
  have hdi : finrank ℚ K * i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    exact Nat.mul_lt_mul_of_pos_left hi Module.finrank_pos
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  have htpos : 0 < t := (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hdi).trans ht
  refine successiveMinimum_le htpos (x := fun k ↦ y (Fin.castLE hi k)) (fun k ↦ ⟨(hy _).1, ?_⟩)
    (hyind.comp _ (Fin.castLE_injective hi))
  refine mem_smul_of_gauge_lt hB₀ h₀ (lt_of_le_of_lt ((hy _).2.trans ?_) ht)
  refine ZLattice.successiveMinimum_le_of_le ?_ hdi hB₀ hB₁ hB₂
  have : (Fin.castLE hi k : ℕ) ≤ i := by simpa using Nat.lt_succ_iff.1 k.isLt
  exact Nat.mul_le_mul_left _ this

open scoped Classical in



 
theorem successiveMinimum_mixedImage_le_mul (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * (i + 1) - 1) ≤
      integralBasisHouse K * successiveMinimum Λ B i := by
  set c := integralBasisHouse K with hc
  have hc0 : 0 < c := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  rw [← div_le_iff₀' hc0]
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  rw [div_le_iff₀' hc0]
  set ω := (reducedIntegralBasis K).localizationLocalization ℚ (nonZeroDivisors ℤ) K
  set y : Fin (finrank ℚ K) × Fin (i + 1) → ι → K := fun p ↦ ω p.1 • x p.2
  have hyind : LinearIndependent ℚ y := linearIndependent_smul ω.linearIndependent hind
  have hcard : Fintype.card (Fin (finrank ℚ K * (i + 1) - 1 + 1)) =
      Fintype.card (Fin (finrank ℚ K) × Fin (i + 1)) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : 1 ≤ finrank ℚ K * (i + 1) := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero Module.finrank_pos.ne' (Nat.succ_ne_zero i))
    omega
  set e := Fintype.equivOfCardEq hcard
  refine ZLattice.successiveMinimum_le (mul_pos hc0 ht)
    (v := fun m j ↦ mixedEmbedding K (y (e m) j)) (fun m ↦ ⟨?_, ?_⟩)
    ((mixedEmbedding.linearIndependent_pi hyind).comp _ e.injective)
  · obtain ⟨z, hz, hzx⟩ := (hx (e m).2).2
    set a : mixedSpace K := c⁻¹ • mixedEmbedding K (ω (e m).1)
    have ha : ∀ w, normAtPlace w a ≤ 1 := fun w ↦ by
      rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos (inv_pos.2 hc0), inv_mul_le_one₀ hc0]
      rw [Basis.localizationLocalization_apply]
      exact apply_integralBasis_le w _
    have heq : (fun j ↦ mixedEmbedding K (y (e m) j)) = (c * t) • fun j ↦ a * z j := by
      ext1 j
      have hzj := congrFun hzx j
      simp only [Pi.smul_apply] at hzj
      simp only [y, a, Pi.smul_apply, smul_eq_mul, map_mul, ← hzj, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [mul_comm c t, mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]
    rw [heq]
    exact Set.smul_mem_smul_set (hBbal z hz a ha)
  · refine Submodule.mem_mixedImage.2 ⟨y (e m), ?_, rfl⟩
    have : y (e m) = (reducedIntegralBasis K (e m).1) • x (e m).2 := by
      simp only [y, ω, Basis.localizationLocalization_apply, algebraMap_smul]
    rw [this]
    exact Λ.smul_mem _ (hx _).1

omit [Fintype ι] in
open scoped Classical in

 
theorem finite_setOf_mem_of_isBounded [Finite ι] (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] (hB₃ : Bornology.IsBounded B) :
    {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}.Finite := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : (B ∩ (Λ.mixedImage : Set (ι → mixedSpace K))).Finite := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hB₃ ?_
    have : DiscreteTopology Λ.mixedImage.toAddSubgroup :=
      inferInstanceAs (DiscreteTopology Λ.mixedImage)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  refine (hfin.preimage ?_).subset fun x hx ↦ ⟨hx.2, Submodule.mem_mixedImage.2 ⟨x, hx.1, rfl⟩⟩
  intro x _ y _ hxy
  funext j
  exact mixedEmbedding_injective K (congrFun hxy j)

open scoped Classical in


 
private theorem bp213_exists_mem_smul_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    ∃ x : Fin (i + 1) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B i • B := by
  set m := successiveMinimum Λ B i with hmdef
  have hm : 0 < m := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ hi
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  have hne : {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧
        LinearIndependent K x}.Nonempty :=
    bp213_exists_mem_admissible Λ hB₀ hB₁ hB₂ hB₃ hi
  set T := m + 1
  have hmono : ∀ {t : ℝ}, 0 < t → t ≤ T → t • B ⊆ T • B := fun ht htT ↦
    hbal.smul_mono (by rw [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith)]; exact htT)
  set F := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ T • B}
  set S : Set (Fin (i + 1) → ι → K) := {x | (∀ k, x k ∈ F) ∧ LinearIndependent K x}
  have hSfin : S.Finite :=
    (Set.Finite.pi fun _ ↦ finite_setOf_mem_of_isBounded Λ (hB₃.smul₀ T)).subset fun x hx ↦
      Set.mem_univ_pi.2 hx.1
  set g : (Fin (i + 1) → ι → K) → ℝ := fun x ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hSne : S.Nonempty := by
    obtain ⟨t₀, ⟨ht₀, y, hy, hyind⟩, ht₀T⟩ := exists_lt_of_csInf_lt hne (lt_add_one m)
    exact ⟨y, fun k ↦ ⟨(hy k).1, hmono ht₀ ht₀T.le (hy k).2⟩, hyind⟩
  obtain ⟨x, hxS, hxmin⟩ := Set.exists_min_image S g hSfin hSne
  have hgx : g x ≤ m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ⟨ht, y, hy, hyind⟩, htlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_min hcon (lt_add_one m))
    have hyS : y ∈ S :=
      ⟨fun k ↦ ⟨(hy k).1, hmono ht (htlt.le.trans (min_le_right _ _)) (hy k).2⟩, hyind⟩
    have hgy : g y ≤ t := Finset.sup'_le _ _ fun k _ ↦ gauge_le_of_mem ht.le (hy k).2
    linarith [hxmin y hyS, min_le_left (g x) T]
  refine ⟨x, hxS.2, fun k ↦ ⟨(hxS.1 k).1, ?_⟩⟩
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ h₀ hm]
  exact (Finset.le_sup' (fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
    (Finset.mem_univ k)).trans hgx

open scoped Classical in



 
theorem exists_linearIndependent_mem_smul_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) :
    ∃ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B := by
  suffices H : ∀ m ≤ Fintype.card ι, ∃ x : Fin m → ι → K, LinearIndependent K x ∧
      ∀ k : Fin m, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B from
    H _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, hxind, hx⟩ := ih (by omega)
    obtain ⟨y, hyind, hy⟩ :=
      bp213_exists_mem_smul_successiveMinimum (i := m) Λ hB₀ hB₁ hB₂ hB₃ hB₄ (by omega)
    have hex : ∃ j, y j ∉ Submodule.span K (Set.range x) := by
      by_contra hcon
      push Not at hcon
      have hle : Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range x) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 hcon)
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hyind, Fintype.card_fin] at h1
      have h2 : finrank K (Submodule.span K (Set.range x)) ≤ Fintype.card (Fin m) :=
        finrank_range_le_card (R := K) x
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨Fin.snoc x (y j), linearIndependent_finSnoc.2 ⟨hxind, hj⟩, Fin.lastCases ?_ fun k ↦ ?_⟩
    · simpa using hy j
    · simpa using hx k

end Lattice

end NumberField
end
end BaysSec_213

section BaysSec_214




















 

open Real Filter Height NumberField Polynomial

namespace Matveev.Baker

 
lemma lemma8_exponent {N k : ℕ} (hk : 2 * N + 8 ≤ k) : (2 * k - 2) * (N + 4) + 1 ≤ k ^ 2 := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k1 + 1) - 2 = 2 * k1 by omega]
  nlinarith

 
noncomputable def lemma8Const (N : ℕ) (B D : ℝ) : ℝ := 2 ^ (N + 4) * (2 * (N + 1) * B + 2 + D)



 
lemma lemma8_numerics {N k : ℕ} {x B D Dg : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hDg0 : 0 ≤ Dg) (hDg : Dg ≤ 2 * (x ^ (2 * k - 2) + 1) ^ (N + 3)) :
    log (Dg + 1) + Dg * (log (1 + (N + 1) * x ^ (2 * k - 2) * B) +
        (log 2 + D * log 2 + x ^ (2 * k - 2) * ((N + 1) * B))) ≤
      lemma8Const N B D * x ^ ((2 * k - 2) * (N + 4)) := by
  unfold lemma8Const
  set L := x ^ (2 * k - 2) with hL_def
  have hL1 : 1 ≤ L := one_le_pow₀ hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : 0 ≤ B := by linarith
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : 0 ≤ log 2 := log_nonneg (by norm_num)
  
  have hDg' : Dg ≤ 2 ^ (N + 4) * L ^ (N + 3) := by
    refine hDg.trans ?_
    calc 2 * (L + 1) ^ (N + 3) ≤ 2 * (2 * L) ^ (N + 3) := by gcongr; linarith
      _ = 2 ^ (N + 4) * L ^ (N + 3) := by rw [mul_pow, pow_succ 2 (N + 3)]; ring
  
  have h1 : log (1 + (N + 1) * L * B) ≤ (N + 1) * L * B := by
    have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (N + 1) * L * B); linarith
  have hDl : D * log 2 ≤ D := by nlinarith
  have hbr : log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)) ≤
      (2 * (N + 1) * B + 1 + D) * L := by
    have hDL : D ≤ D * L := le_mul_of_one_le_right hD hL1
    have hNL : (N + 1) * L * B = L * ((N + 1) * B) := by ring
    nlinarith
  have hbr0 : 0 ≤ log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)) := by
    have hnn : 0 ≤ ((N : ℝ) + 1) * L * B :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hB0
    have h0 := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + (N + 1) * L * B)
    have h3 : 0 ≤ L * ((N + 1) * B) := by nlinarith
    linarith [mul_nonneg hD hlog2']
  have hlogDg : log (Dg + 1) ≤ Dg := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Dg + 1); linarith
  have hLpow : L ^ (N + 3) * L = x ^ ((2 * k - 2) * (N + 4)) := by
    rw [← pow_succ, hL_def, ← pow_mul]
  calc log (Dg + 1) + Dg * (log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)))
      ≤ Dg * L + Dg * ((2 * (N + 1) * B + 1 + D) * L) := by
        have : Dg ≤ Dg * L := le_mul_of_one_le_right hDg0 hL1
        nlinarith [mul_le_mul_of_nonneg_left hbr hDg0]
    _ = Dg * ((2 * (N + 1) * B + 2 + D) * L) := by ring
    _ ≤ (2 ^ (N + 4) * L ^ (N + 3)) * ((2 * (N + 1) * B + 2 + D) * L) :=
        mul_le_mul_of_nonneg_right hDg' (by positivity)
    _ = 2 ^ (N + 4) * (2 * (N + 1) * B + 2 + D) * (L ^ (N + 3) * L) := by ring
    _ = _ := by rw [hLpow]

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

 
def freqDiff (j j' : Idx N) : Fin (N + 1) → ℤ :=
  Fin.snoc (fun r ↦ (j.2.1 r : ℤ) - j'.2.1 r) ((j.2.2 : ℤ) - j'.2.2)

omit [NumberField K] in
lemma W_sub_W (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) (j j' : Idx N) :
    (A.toData σ ℓ).W j - (A.toData σ ℓ).W j' =
      ∑ i, (freqDiff j j' i : ℂ) * (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ) i := by
  rw [W_eq hrel, W_eq hrel, Fin.sum_univ_castSucc]
  simp only [freqDiff, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  rw [← sub_eq_zero]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

lemma freqDiff_ne_zero {j j' : Idx N} (h : j.2 ≠ j'.2) : freqDiff j j' ≠ 0 := by
  intro h0
  apply h
  refine Prod.ext (baysFunext fun r ↦ ?_) ?_
  · have := congrFun h0 r.castSucc
    simp only [freqDiff, Fin.snoc_castSucc, Pi.zero_apply] at this
    omega
  · have := congrFun h0 (Fin.last N)
    simp only [freqDiff, Fin.snoc_last, Pi.zero_apply] at this
    omega

lemma natAbs_freqDiff_le {L : ℕ} {j j' : Idx N} (hj : j ∈ box N L) (hj' : j' ∈ box N L)
    (i : Fin (N + 1)) : (freqDiff j j' i).natAbs ≤ L := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  obtain ⟨-, h1', h2'⟩ := mem_box.mp hj'
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [freqDiff, Fin.snoc_last]; omega
  · simp only [freqDiff, Fin.snoc_castSucc]; have := h1 r; have := h1' r; omega


 
lemma sep_le_norm_W_sub (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) {L : ℕ} {j j' : Idx N}
    (hj : j ∈ box N L) (hj' : j' ∈ box N L)
    (hne : (A.toData σ ℓ).W j ≠ (A.toData σ ℓ).W j') :
    1 / 2 * exp (-(Module.finrank ℚ K * log 2 +
        L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) ≤
      ‖(A.toData σ ℓ).W j - (A.toData σ ℓ).W j'‖ := by
  have h2 : j.2 ≠ j'.2 := by
    intro h; apply hne; rw [W_eq hrel, W_eq hrel, h]
  rw [W_sub_W hrel]
  refine half_mul_exp_le_norm_sum σ _ _ (fun i ↦ ?_) hind (freqDiff_ne_zero h2)
    (natAbs_freqDiff_le hj hj')
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simpa using hℓn
  · simpa using hℓ r

omit [NumberField K] in
 
lemma eq_of_W_eq (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) {j j' : Idx N}
    (h : (A.toData σ ℓ).W j = (A.toData σ ℓ).W j') : j.2 = j'.2 := by
  by_contra h2
  exact sum_intCast_mul_ne_zero hind (freqDiff_ne_zero h2) (by rw [← W_sub_W hrel, h, sub_self])

omit [NumberField K] in
lemma norm_W_le {B : ℝ} (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) (hℓc : ∀ r, ‖ℓ r‖ ≤ B)
    (hℓnc : ‖ℓn‖ ≤ B) {L : ℕ} {j : Idx N} (hj : j ∈ box N L) :
    ‖(A.toData σ ℓ).W j‖ ≤ (N + 1) * L * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hB : 0 ≤ B := (norm_nonneg _).trans hℓnc
  rw [W_eq hrel]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ r, (j.2.1 r : ℂ) * ℓ r‖ ≤ N * (L * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖(j.2.1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * B := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast h1 r) (hℓc r) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = N * (L * B) := by simp
  have hn : ‖(j.2.2 : ℂ) * ℓn‖ ≤ L * B := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast h2) hℓnc (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith

set_option maxHeartbeats 1000000 in




 
theorem lemma8 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ))
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hℓnc : ‖ℓn‖ ≤ B)
    (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 8 ≤ k) : False := by
  classical
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD_def
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hev := lemma2_to_lemma5 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hB hβc hβ₀c hℓc
    hlogℓ hα hαn hβ hβ₀ (by omega : 2 * N + 5 ≤ k)
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (N + 4) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, lemma8Const N B D < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨t, ⟨p, hp0, -, hder⟩, ht1, ht2⟩ := (hev.and (hev1.and hev2)).exists
  have ht0 : 1 ≤ t := le_trans (Nat.one_le_two_pow) ht1
  set L := t ^ (2 * k - 2) with hL_def
  set S := box N L
  set Wf := (A.toData σ ℓ).W
  
  have hφ := (A.toData σ ℓ).f_zero_zero S (fun j ↦ (p j : ℂ))
  
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (S.filter fun j ↦ p j ≠ 0) (fun j ↦ j.1)
    (by obtain ⟨j, hj, hpj⟩ := hp0; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hpj⟩⟩)
  obtain ⟨hi₀S, hpi₀⟩ := Finset.mem_filter.mp hi₀
  have hk' : ∀ j ∈ S, (p j : ℂ) ≠ 0 → j.1 ≤ i₀.1 := fun j hj hpj ↦
    hmax j (Finset.mem_filter.mpr ⟨hj, by exact_mod_cast hpj⟩)
  have hinj : ∀ j ∈ S, Wf j = Wf i₀ → j.1 = i₀.1 → j = i₀ := fun j _ hW h1 ↦
    Prod.ext h1 (eq_of_W_eq hrel hind hW)
  have hext := extraction S (fun j ↦ (p j : ℂ)) (fun j ↦ j.1) Wf hi₀S hk' hinj
  simp only at hext
  set Ψ := (S.image Wf).erase (Wf i₀) with hΨ
  set Wp := extractPoly (Wf i₀) i₀.1 Ψ
  set Dg := Wp.natDegree with hDg_def
  
  have hcardΨ : Ψ.card ≤ (L + 1) ^ (N + 2) :=
    (Finset.card_erase_le).trans (Finset.card_image_le.trans (card_box N L).le)
  have hk₀ : i₀.1 ≤ L := (mem_box.mp hi₀S).1
  have hDgle : Dg ≤ 2 * (L + 1) ^ (N + 3) := by
    rw [hDg_def, natDegree_extractPoly]
    calc i₀.1 + (i₀.1 + 1) * Ψ.card ≤ L + (L + 1) * (L + 1) ^ (N + 2) := by gcongr
      _ ≤ 2 * (L + 1) ^ (N + 3) := by
          have hM : 1 ≤ (L + 1) ^ (N + 2) := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ (L + 1) (N + 2)]; nlinarith
  have hDgt : Dg ≤ t ^ (k ^ 2) := by
    refine hDgle.trans ?_
    have hL1 : L + 1 ≤ 2 * L := by have := Nat.one_le_pow (2 * k - 2) t ht0; omega
    calc 2 * (L + 1) ^ (N + 3) ≤ 2 * (2 * L) ^ (N + 3) := by gcongr
      _ = 2 ^ (N + 4) * L ^ (N + 3) := by rw [mul_pow, pow_succ 2 (N + 3)]; ring
      _ ≤ t * L ^ (N + 3) := Nat.mul_le_mul_right _ ht1
      _ = t ^ ((2 * k - 2) * (N + 3) + 1) := by rw [hL_def, ← pow_mul, pow_succ, mul_comm]
      _ ≤ t ^ (k ^ 2) := Nat.pow_le_pow_right ht0 (by
          have := lemma8_exponent hk; nlinarith)
  
  set Ar : ℝ := (N + 1) * L * B with hAr_def
  have hroots : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ Ar := fun ψ hψ ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hψ)
    exact norm_W_le hrel hℓc hℓnc hj
  have hcoeff := fun n ↦ norm_coeff_extractPoly_le (k₀ := i₀.1)
    (norm_W_le hrel hℓc hℓnc hi₀S) hroots n
  rw [← natDegree_extractPoly] at hcoeff
  
  have hupper : ‖∑ n ∈ Finset.range (Dg + 1), Wp.coeff n *
      iteratedDeriv n (fun z ↦ ∑ j ∈ S, (p j : ℂ) * (z ^ j.1 * Complex.exp (z * Wf j))) 0‖ ≤
      (Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range (Dg + 1), ‖Wp.coeff n *
          iteratedDeriv n (fun z ↦ ∑ j ∈ S, (p j : ℂ) * (z ^ j.1 * Complex.exp (z * Wf j))) 0‖
        ≤ ∑ _n ∈ Finset.range (Dg + 1), (1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn' : n ≤ t ^ (k ^ 2) :=
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hDgt
          rw [norm_mul, ← hφ]
          exact mul_le_mul (hcoeff n) (hder n hn') (norm_nonneg _)
            (pow_nonneg (by positivity) _)
      _ = _ := by simp
  
  set sep : ℝ := 1 / 2 * exp (-(D * log 2 +
    L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) with hsep
  have hsep0 : 0 < sep := by positivity
  have hsep1 : sep ≤ 1 := by
    have : exp (-(D * log 2 + L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i)))
        ≤ 1 := exp_le_one_iff.mpr (by
          have := log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
          have : 0 ≤ ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) :=
            Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
          have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          nlinarith)
    rw [hsep]; linarith
  have hlower : sep ^ Dg ≤ ‖(p i₀ : ℂ) * (i₀.1.factorial : ℂ) *
      (∏ ψ ∈ Ψ, (Wf i₀ - ψ)) ^ (i₀.1 + 1)‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_natCast, Complex.norm_intCast]
    have hp1 : (1 : ℝ) ≤ |(p i₀ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hpi₀
    have hf1 : (1 : ℝ) ≤ i₀.1.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod : sep ^ Ψ.card ≤ ∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖ := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hsep0.le) fun ψ hψ ↦ ?_
      obtain ⟨hne, hψS⟩ := Finset.mem_erase.mp hψ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hψS
      have := sep_le_norm_W_sub hℓ hℓn hrel hind hi₀S hj (Ne.symm hne)
      simpa [hsep, hD_def] using this
    have hexp : Ψ.card * (i₀.1 + 1) ≤ Dg := by
      rw [hDg_def, natDegree_extractPoly]; nlinarith
    calc sep ^ Dg ≤ sep ^ (Ψ.card * (i₀.1 + 1)) := pow_le_pow_of_le_one hsep0.le hsep1 hexp
      _ = (sep ^ Ψ.card) ^ (i₀.1 + 1) := pow_mul _ _ _
      _ ≤ (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := pow_le_pow_left₀ (by positivity) hprod _
      _ ≤ |(p i₀ : ℝ)| * i₀.1.factorial * (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := by
          have h0 : 0 ≤ (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := by positivity
          nlinarith [mul_le_mul hp1 hf1 zero_le_one (by positivity)]
  
  have hmain : sep ^ Dg ≤ (Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2))) := by
    rw [← hext] at hlower
    exact hlower.trans hupper
  have hA0 : 0 ≤ Ar := by positivity
  
  have hlog := log_le_log (by positivity) hmain
  have hR : log ((Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2)))) =
      log (Dg + 1) + (Dg * log (1 + Ar) + -(t : ℝ) ^ (k ^ 2)) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp]
  rw [log_pow, hR] at hlog
  have hlogsep : log sep = -(log 2 + (D * log 2 +
      L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) := by
    rw [hsep, log_mul (by norm_num) (exp_pos _).ne', log_exp, one_div, log_inv]
    ring
  have hsumh : ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) ≤ (N + 1) * B := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    linarith
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hLcast : ((L : ℕ) : ℝ) = (t : ℝ) ^ (2 * k - 2) := by rw [hL_def]; push_cast; rfl
  have hDgR : (Dg : ℝ) ≤ 2 * ((t : ℝ) ^ (2 * k - 2) + 1) ^ (N + 3) := by
    rw [← hLcast]; exact_mod_cast hDgle
  have hnum := lemma8_numerics (N := N) (k := k) hx1 hB hD (Nat.cast_nonneg Dg) hDgR
  have hLB : (L : ℝ) * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) ≤
      (L : ℝ) * ((N + 1) * B) := mul_le_mul_of_nonneg_left hsumh (Nat.cast_nonneg _)
  
  have hpowE : (t : ℝ) * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) ≤ (t : ℝ) ^ (k ^ 2) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (lemma8_exponent hk)
  have hE1 : (1 : ℝ) ≤ (t : ℝ) ^ ((2 * k - 2) * (N + 4)) := one_le_pow₀ hx1
  have hC : lemma8Const N B D * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) <
      (t : ℝ) * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) :=
    mul_lt_mul_of_pos_right ht2 (by positivity)
  rw [hLcast] at hLB hlogsep
  have hDg0 : (0 : ℝ) ≤ Dg := Nat.cast_nonneg _
  have hkey : (Dg : ℝ) * log sep ≥
      -((Dg : ℝ) * (log 2 + D * log 2 + (t : ℝ) ^ (2 * k - 2) * ((N + 1) * B))) := by
    rw [hlogsep]
    nlinarith [mul_le_mul_of_nonneg_left hLB hDg0]
  rw [hAr_def, hLcast] at hlog
  linarith only [hlog, hkey, hnum, hC, hpowE]

end AlgData

end Matveev.Baker
end BaysSec_214
