import Mathlib

namespace TJ

theorem nilpow {k : Type} [Field k] {n : ℕ} {X : Matrix (Fin n) (Fin n) k}
    (h : IsNilpotent X) : X ^ n = 0 := by
  have he := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have hc := X.aeval_self_charpoly
  rw [he, Fintype.card_fin, map_pow, Polynomial.aeval_X] at hc
  exact hc

-- Diagonalization adapted to k from WeilCuspidalTwistRetainsPlaces.
variable {k : Type} [Field k] [IsAlgClosed k]
private theorem isSemisimple_of_semi {d : ℕ} (X : Matrix (Fin d) (Fin d) k)
    (hX : ∃ (P : Matrix (Fin d) (Fin d) k) (b : Fin d → k),
      IsUnit P ∧ X * P = P * Matrix.diagonal b) :
    Module.End.IsSemisimple (Matrix.toLin' X) := by
  classical
  obtain ⟨P, b, hP, hXP⟩ := hX
  set p : Polynomial k := ∏ c ∈ Finset.univ.image b, (Polynomial.X - Polynomial.C c) with hp
  have hsep : p.Separable := by
    rw [hp]
    have hs := (Polynomial.separable_prod_X_sub_C_iff' (f := fun c : k => c)
      (s := Finset.univ.image b)).mpr (fun x _ y _ h => h)
    simpa using hs
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  have hcol : ∀ j, Matrix.toLin' X (P.col j) = b j • P.col j := by
    intro j
    funext i
    rw [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul]
    have h := congrFun (congrFun hXP i) j
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
    rw [h, mul_comm]
  have hli : LinearIndependent k P.col := Matrix.linearIndependent_col_iff_isUnit.mpr hP
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  apply LinearMap.ext_on_range hspan
  intro j
  rw [LinearMap.zero_apply]
  have hev : Module.End.HasEigenvector (Matrix.toLin' X) (b j) (P.col j) :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hcol j), hli.ne_zero j⟩
  rw [Module.End.aeval_apply_of_hasEigenvector hev]
  have hev0 : p.eval (b j) = 0 := by
    rw [hp, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem b (Finset.mem_univ j))
    simp
  rw [hev0, zero_smul]

private theorem semi_of_isSemisimple {d : ℕ} (X : Matrix (Fin d) (Fin d) k)
    (hX : Module.End.IsSemisimple (Matrix.toLin' X)) :
    ∃ (P : Matrix (Fin d) (Fin d) k) (b : Fin d → k),
      IsUnit P ∧ X * P = P * Matrix.diagonal b := by
  classical
  have htop : ⨆ μ : k, Module.End.eigenspace (Matrix.toLin' X) μ = ⊤ := hX.iSup_eigenspace_eq_top
  set s : Set (Fin d → k) := {v | ∃ μ : k, Matrix.toLin' X v = μ • v} with hs
  have hspan : Submodule.span k s = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun μ => ?_
    intro v hv
    exact Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.mp hv⟩
  obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent k s
  have hsp : ⊤ ≤ Submodule.span k (Set.range ((↑) : t → (Fin d → k))) := by
    rw [Subtype.range_coe, htspan, hspan]
  let bt : Module.Basis t k (Fin d → k) := Module.Basis.mk hli hsp
  let bb : Module.Basis (Fin d) k (Fin d → k) :=
    bt.reindex (bt.indexEquiv (Pi.basisFun k (Fin d)))
  have hbb : ∀ j, bb j ∈ s := by
    intro j
    simp only [bb, Module.Basis.reindex_apply, bt, Module.Basis.mk_apply]
    exact hts (Subtype.mem _)
  choose μ hμ using hbb
  refine ⟨Matrix.of fun i j => bb j i, μ, ?_, ?_⟩
  · rw [← Matrix.linearIndependent_col_iff_isUnit]
    have hc : (Matrix.of fun i j => bb j i).col = fun j => bb j := by
      funext j i
      rfl
    rw [hc]
    exact bb.linearIndependent
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have h := congrFun (hμ j) i
    rw [Matrix.toLin'_apply] at h
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.of_apply]
    rw [h, mul_comm]

theorem diag_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) k) :
    (∃ b : (Matrix (Fin n) (Fin n) k)ˣ, ∀ i j, i ≠ j → (b.val * X * b.inv) i j = 0) ↔
    Module.End.IsSemisimple X.toLin' := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    apply isSemisimple_of_semi
    let Y := b.val * X * b.inv
    have hy : Y = Matrix.diagonal (fun i => Y i i) := by
      ext i j
      by_cases h : i = j
      · subst j; simp
      · exact (hb i j h).trans (Matrix.diagonal_apply_ne _ h).symm
    refine ⟨b.inv, fun i => Y i i, b⁻¹.isUnit, ?_⟩
    rw [← hy]
    dsimp only [Y]
    rw [← mul_assoc, ← mul_assoc, b.inv_val, one_mul]
  · intro h
    obtain ⟨P,d,⟨b,rfl⟩,he⟩ := semi_of_isSemisimple X h
    refine ⟨b⁻¹,fun i j hij => ?_⟩
    change (b.inv * X * b.val) i j = 0
    rw [mul_assoc, he, ← mul_assoc, b.inv_val, one_mul, Matrix.diagonal_apply_ne _ hij]

end TJ
