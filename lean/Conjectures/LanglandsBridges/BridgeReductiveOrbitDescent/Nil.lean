import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.DX

noncomputable section
namespace ODesc
open Module Module.End LinearMap Algebra

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

-- Trace argument adapted from Mathlib.Algebra.Lie.CartanCriterion (Janos Wolosz).
private theorem traceTest [IsAlgClosed k] (T : Module.End k (Fin n → k))
    (ht : ∀ (I : Type) [Fintype I] (v : Basis I k (Fin n → k)) (μ : I → k),
      (∀ i, v i ∈ T.maxGenEigenspace (μ i)) →
      ∀ (f : Dual ℚ k) (y : Module.End k (Fin n → k)),
      (∀ i, y (v i) = (f (μ i) : k) • v i) → trace k _ (T * y) = 0) :
    IsNilpotent T := by
  classical
  obtain ⟨a, ha, s, hs, han, hss, he⟩ := T.exists_isNilpotent_isSemisimple
  have hc : Commute a s :=
    commute_of_mem_adjoin_singleton_of_commute hs (commute_of_mem_adjoin_self ha).symm
  let dec := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let I := (ν : k) × Fin (finrank k (s.eigenspace ν))
  let v : Basis I k (Fin n → k) := dec.collectedBasis fun μ ↦ finBasis k (s.eigenspace μ)
  let : Fintype I := FiniteDimensional.fintypeBasisIndex v
  let μ : I → k := Sigma.fst
  have hsv (i : I) : s (v i) = μ i • v i :=
    mem_eigenspace_iff.mp (dec.collectedBasis_mem _ i)
  have hv (i : I) : v i ∈ T.maxGenEigenspace (μ i) := by
    obtain ⟨m, hm⟩ := han
    rw [mem_maxGenEigenspace]
    refine ⟨m, ?_⟩
    have eq (r : ℕ) : ((T - μ i • 1) ^ r) (v i) = (a ^ r) (v i) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, he, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          one_apply_eq_self, ← mul_apply_eq_comp s, ← (hc.pow_left r).eq,
          mul_apply_eq_comp, hsv, map_smul, add_sub_cancel_right, pow_succ',
          mul_apply_eq_comp]
    rw [eq, hm, LinearMap.zero_apply]
  suffices h : ∀ i, μ i = 0 by
    have hz : s = 0 := v.ext fun i ↦ by rw [hsv, h, zero_smul, LinearMap.zero_apply]
    rwa [he, hz, add_zero]
  suffices h : ∀ f : Dual ℚ k, ∀ i, f (μ i) = 0 from
    fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun f => h f i
  intro f
  let fμ (i : I) : k := f (μ i)
  let y : Module.End k (Fin n → k) := (Matrix.diagonal fμ).toLin v v
  have hyv (i : I) : y (v i) = fμ i • v i :=
    mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal fμ i v).1
  have hny : Commute a y := by
    suffices y ∈ Algebra.adjoin k {s} from commute_of_mem_adjoin_singleton_of_commute this hc
    rw [adjoin_singleton_eq_range_aeval]
    obtain ⟨q, hq⟩ : ∃ q : Polynomial k, ∀ i, q.eval (μ i) = fμ i :=
      (Polynomial.exists_eval_eq_iff μ fμ).mpr <| by simp [fμ]; grind
    refine ⟨q, v.ext fun i ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hsv i), hq, hyv]
  have htr : trace k _ (a * y) = 0 :=
    (isNilpotent_trace_of_isNilpotent (hny.isNilpotent_mul_right han)).eq_zero
  have hts : trace k _ (s * y) = ∑ i, fμ i * μ i := by
    rw [trace_eq_matrix_trace _ v, Matrix.trace]
    exact Finset.sum_congr rfl <| by simp [toMatrix_apply, hyv, hsv]
  have hz := ht I v μ hv f y hyv
  rw [he, add_mul, map_add, htr, hts, zero_add] at hz
  have hz' : ∑ i, f (μ i) • μ i = 0 := by simpa [Rat.smul_def, fμ] using hz
  have hsq : ∑ i, f (μ i) ^ 2 = 0 := by
    simpa only [map_sum, map_zero, map_smul, smul_eq_mul, sq] using f.congr_arg hz'
  exact fun i ↦ eq_zero_of_pow_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq i (Finset.mem_univ _)

section
variable {R : Type} [CommRing R] [Algebra k R]

private def wt (D E : Module.End k R) (f : Dual ℚ k) (a : k) :=
  D.maxGenEigenspace a ⊓ E.eigenspace (f a : k)

private theorem preserve (D E : Module.End k R) (f : Dual ℚ k)
    (V : Submodule k R) (h : ∀ p ∈ V, D p ∈ V)
    (p : R) (hp : p ∈ V) (hs : p ∈ ⨆ a, wt D E f a) : E p ∈ V := by
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hs
  obtain ⟨v, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let F : Module.End k (R ⧸ V) := V.mapQ V D h
  have hv (i : k) : V.mkQ (v i) ∈ F.maxGenEigenspace i :=
    mapsTo_genEigenspace_of_comp (f := D) (g := F) V.mkQ (by ext; rfl) i ⊤ (v i).property.1
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp F.independent_maxGenEigenspace
    s (fun i => V.mkQ (v i)) (fun i _ => hv i) (by rw [← map_sum]; exact (Submodule.Quotient.mk_eq_zero V).mpr hp)
  rw [map_sum]
  refine V.sum_mem fun i hi => ?_
  rw [mem_eigenspace_iff.mp (v i).property.2]
  exact V.smul_mem _ ((Submodule.Quotient.mk_eq_zero V).mp (hz i hi))

omit [CharZero k] in
private theorem genProd (D : Module.End k R)
    (hd : ∀ p q, D (p*q) = D p*q + p*D q) (a b : k)
    (p q : R) (hp : p ∈ D.maxGenEigenspace a) (hq : q ∈ D.maxGenEigenspace b) :
    p*q ∈ D.maxGenEigenspace (a+b) := by
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace _ _ _).mp hp
  obtain ⟨l, hl⟩ := (mem_maxGenEigenspace _ _ _).mp hq
  clear hp hq
  induction m generalizing p q l with
  | zero => simp at hm; simp [hm]
  | succ m ih =>
    induction l generalizing q with
    | zero => simp at hl; simp [hl]
    | succ l jh =>
      have h1 := ih ((D - a • 1) p) q (by rw [← mul_apply_eq_comp, ← pow_succ]; exact hm) (l+1) hl
      have h2 := jh ((D - b • 1) q) (by rw [← mul_apply_eq_comp, ← pow_succ]; exact hl)
      have hh := (D.maxGenEigenspace (a+b)).add_mem h1 h2
      have eq : (D - (a+b) • 1) (p*q) =
          (D - a • 1) p * q + p * (D - b • 1) q := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hd,
          sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
        rw [add_smul]
        abel
      obtain ⟨r, hr⟩ := (mem_maxGenEigenspace _ _ _).mp hh
      exact (mem_maxGenEigenspace _ _ _).mpr ⟨r+1, by rw [pow_succ, mul_apply_eq_comp, eq, hr]⟩
end

open MvPolynomial

private def rowPoly (i : Fin n) : (Fin n → k) →ₗ[k] MvPolynomial (IX n) k where
  toFun v := ∑ j, X (i,j) * C (v j)
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Finset.smul_sum, smul_eq_C_mul, mul_left_comm]

omit [CharZero k] in
private theorem rowAct (A : Mat k n) (i : Fin n) :
    (DX A).comp (rowPoly i) = (rowPoly i).comp A.toLin' := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, rowPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    DX_mul, DX_X, DX_C, mul_zero, add_zero, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem wmul (A B : Mat k n) (f : Dual ℚ k)
    (p q : MvPolynomial (IX n) k) (hp : p ∈ ⨆ a, wt (DX A) (DX B) f a)
    (hq : q ∈ ⨆ a, wt (DX A) (DX B) f a) :
    p*q ∈ ⨆ a, wt (DX A) (DX B) f a := by
  let W := ⨆ a, wt (DX A) (DX B) f a
  refine Submodule.iSup_induction _ (motive := fun x => x*q ∈ W) hp ?_ (by simp) ?_
  · intro a x hx
    refine Submodule.iSup_induction _ (motive := fun y => x*y ∈ W) hq ?_ (by simp) ?_
    · intro b y hy
      refine Submodule.mem_iSup_of_mem (a+b) ⟨genProd _ (DX_mul A) a b x y hx.1 hy.1, ?_⟩
      apply mem_eigenspace_iff.mpr
      rw [DX_mul, mem_eigenspace_iff.mp hx.2, mem_eigenspace_iff.mp hy.2,
        map_add, Rat.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]
    · intro y z hy hz
      rw [mul_add]
      exact W.add_mem hy hz
  · intro x y hx hy
    rw [add_mul]
    exact W.add_mem hx hy

private theorem wspan (A B : Mat k n) (f : Dual ℚ k)
    {I : Type} [Fintype I] (v : Basis I k (Fin n → k)) (μ : I → k)
    (hv : ∀ i, v i ∈ maxGenEigenspace A.toLin' (μ i))
    (hy : ∀ i, B.toLin' (v i) = (f (μ i) : k) • v i)
    (p : MvPolynomial (IX n) k) : p ∈ ⨆ a, wt (DX A) (DX B) f a := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine Submodule.mem_iSup_of_mem (0 : k) ⟨?_, ?_⟩
    · apply (mem_maxGenEigenspace _ _ _).mpr
      exact ⟨1, by simp [DX_C]⟩
    · apply mem_eigenspace_iff.mpr
      simp [DX_C]
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    apply wmul _ _ _ _ _ hp
    obtain ⟨i,j⟩ := i
    have hh (x : Fin n → k) : rowPoly i x ∈ ⨆ a, wt (DX A) (DX B) f a := by
      rw [← v.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (μ t) ⟨?_, ?_⟩)
      · exact mapsTo_genEigenspace_of_comp _ (rowAct A i) _ ⊤ (hv t)
      · apply mem_eigenspace_iff.mpr
        rw [← LinearMap.comp_apply, rowAct, LinearMap.comp_apply, hy, map_smul]
    simpa [rowPoly, Pi.single_apply] using hh (Pi.single j 1)

theorem nil {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) (X : Mat k n) (hx : X ∈ alg H)
    (ht : ∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) : IsNilpotent X := by
  let e : Mat k n ≃ₐ[k] Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'
  suffices h : IsNilpotent (e X) by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, e.injective (by rw [map_pow, hm, map_zero])⟩
  apply traceTest
  intro I _ v μ hv f y hy
  let Y := e.symm y
  have ey : e Y = y := e.apply_symm_apply y
  have hy' : ∀ i, Y.toLin' (v i) = (f (μ i) : k) • v i := by
    change ∀ i, e Y (v i) = _
    rw [ey]
    exact hy
  let V : Submodule k (MvPolynomial (IX n) k) :=
    ⟨⟨⟨{p | Van (pts H) p}, by
        intro p q hp hq g hg
        rw [map_add, hp g hg, hq g hg, add_zero]⟩, by intro g _; simp⟩, by
        intro a p hp g hg
        rw [smul_eq_C_mul, map_mul, hp g hg, mul_zero]⟩
  have hY : Y ∈ alg H := by
    intro p hp
    have hvan : Van (pts H) (DX Y p) :=
      preserve (DX X) (DX Y) f V (DX_Van hx) p hp (wspan X Y f v μ hv hy' p)
    have h := hvan (mat 1) ⟨1, rfl⟩
    rwa [eval_DX, one_mul] at h
  rw [← ey, ← map_mul]
  change trace k _ (X * Y).toLin' = 0
  rw [Matrix.trace_toLin'_eq, ht Y hY]

end ODesc
