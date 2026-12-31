import Mathlib


namespace L427

lemma left {I J : Type} [Fintype I] [DecidableEq I] (A : I → J → ℂ)
    (h : Function.Injective (fun (x : I → ℂ) (j : J) => ∑ i, A i j * x i)) :
    ∃ w : I → J →₀ ℂ, ∀ i k, (w i).sum (fun j a => a * A k j) = if i = k then 1 else 0 := by
  let e (i : I) : I → ℂ := Pi.single i 1
  let v (j : J) (i : I) := A i j
  let S := Submodule.span ℂ (Set.range v)
  have hs : S = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro φ hφ
    have hex (u : I → ℂ) : φ u = ∑ i, u i * φ (e i) := by
      have hu : ∑ i, u i • e i = u := by
        ext k
        simp [e, Finset.sum_apply, Pi.single_apply]
      calc
        φ u = φ (∑ i, u i • e i) := congrArg φ hu.symm
        _ = _ := by simp [map_sum, map_smul]
    have hz : (fun i => φ (e i)) = (0 : I → ℂ) := by
      apply h
      funext j
      have hh := (S.mem_dualAnnihilator φ).mp hφ (v j)
        (Submodule.subset_span (Set.mem_range_self j))
      rw [hex] at hh
      simpa [v] using hh
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro u
    rw [hex]
    simp [show ∀ i, φ (e i) = 0 from fun i => congrFun hz i]
  have he (i : I) : e i ∈ S := hs.symm ▸ Submodule.mem_top
  choose w hw using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (he i)
  refine ⟨w, fun i k => ?_⟩
  simpa [Finsupp.sum, Finset.sum_apply, v, e, Pi.single_apply, eq_comm] using congrFun (hw i) k

end L427


namespace L427

lemma adj {R I J : Type} [CommRing R] [Fintype I] [DecidableEq I]
    (A : I → J → R) (w : I → J →₀ R) :
    let M : Matrix I I R := Matrix.of fun i k => (w i).sum (fun j a => a * A k j)
    ∃ u : I → J →₀ R, ∀ i k, (u i).sum (fun j a => a * A k j) = if i = k then M.det else 0 := by
  intro M
  refine ⟨fun i => ∑ l, M.adjugate i l • w l, ?_⟩
  intro i k
  change Finsupp.linearCombination R (A k) (∑ l, M.adjugate i l • w l) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change (M.adjugate * M) i k = _
  rw [Matrix.adjugate_mul]
  simp [Matrix.one_apply, mul_ite]

end L427


namespace L427

lemma interp {R : Type} [CommRing R] [Algebra ℂ R] {J : Type}
    (S : Finset (R →ₐ[ℂ] ℂ)) (b : (R →ₐ[ℂ] ℂ) → J →₀ ℂ) :
    ∃ w : J →₀ R, ∀ t ∈ S, ∀ j, t (w j) = b t j := by
  classical
  have sep (t u : R →ₐ[ℂ] ℂ) : ∃ d : R, t ≠ u → t d = 1 ∧ u d = 0 := by
    by_cases h : t = u
    · exact ⟨0,fun hn => (hn h).elim⟩
    obtain ⟨x,hx⟩ : ∃ x, t x ≠ u x := by
      by_contra! H
      exact h (AlgHom.ext H)
    refine ⟨(x - algebraMap ℂ R (u x)) * algebraMap ℂ R (t x - u x)⁻¹, fun _ => ?_⟩
    simp [AlgHom.commutes, sub_ne_zero.mpr hx]
  choose d hd using sep
  let f (t : R →ₐ[ℂ] ℂ) := ∏ u ∈ S.erase t, d t u
  have h1 (t : R →ₐ[ℂ] ℂ) : t (f t) = 1 := by
    unfold f
    rw [map_prod]
    exact Finset.prod_eq_one (fun u hu => (hd t u (Finset.mem_erase.mp hu).1.symm).1)
  have h0 (t u : R →ₐ[ℂ] ℂ) (ht : t ∈ S) (hu : u ≠ t) : t (f u) = 0 := by
    unfold f
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu.symm,ht⟩) (hd u t hu).2
  let v (u : R →ₐ[ℂ] ℂ) := (b u).mapRange (algebraMap ℂ R) (map_zero _)
  refine ⟨∑ u ∈ S, f u • v u, ?_⟩
  intro t ht j
  rw [Finsupp.finsetSum_apply, map_sum, Finset.sum_eq_single_of_mem t ht]
  · simp [v, h1, AlgHom.commutes]
  · intro u _ hu
    simp [h0 t u ht hu]

end L427

namespace L427

lemma value {R I J : Type} [CommRing R] [Algebra ℂ R] [Fintype I] [DecidableEq I]
    (A : I → J → R) (w : I → J →₀ R) (t : R →ₐ[ℂ] ℂ)
    (u : I → J →₀ ℂ) (hw : ∀ i j, t (w i j) = u i j)
    (hu : ∀ i k, (u i).sum (fun j a => a * t (A k j)) = if i = k then 1 else 0) :
    (t (Matrix.of (fun i k => (w i).sum (fun j a => a * A k j))).det) = 1 := by
  classical
  rw [AlgHom.map_det, ← Matrix.det_one (n := I) (R := ℂ)]
  congr 1
  ext i k
  change t ((w i).sum (fun j a => a * A k j)) = _
  rw [Matrix.one_apply, ← hu]
  unfold Finsupp.sum
  simp only [map_sum, map_mul, hw]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro h
    exact hj (by rw [← hw, h, map_zero])
  · intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]

lemma recover {R I J : Type} [CommRing R] [Algebra ℂ R] [Fintype I] [DecidableEq I]
    (A : I → J → R) (w : I → J →₀ R) (d : R)
    (hw : ∀ i k, (w i).sum (fun j a => a * A k j) = if i = k then d else 0)
    (b : J → R) (t : R →ₐ[ℂ] ℂ) (x : I → ℂ)
    (hx : ∀ j, (∑ k, t (A k j) * x k) = t (b j)) (i : I) :
    t ((w i).sum (fun j a => a * b j)) = t d * x i := by
  classical
  unfold Finsupp.sum at *
  simp only [map_sum, map_mul, ← hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (k : I) := congrArg t (hw i k)
  simp only [map_sum, map_mul, apply_ite t, map_zero] at h
  simp_rw [← mul_assoc, ← Finset.sum_mul, h]
  simp

end L427


theorem Conjectures.Liuxiv.V1ConjugateTestDenominator : (∀ (r : ℕ) (I J : Type) [Fintype I] [DecidableEq I],
  let L := Fin r → ℤ
  let R := AddMonoidAlgebra ℂ L
  let D := R →ₐ[ℂ] ℂ
  let bar := AddMonoidAlgebra.mapRingHom L (starRingEnd ℂ)
  ∀ (A : I → J → R) (U : Set D),
    (∀ p : R, (∀ t ∈ U, t p = 0) → p = 0) →
    let T := fun (t : D) (x : I → ℂ) (j : J) => ∑ i, t (bar (A i j)) * x i
    (∀ t ∈ U, Function.Injective (T t)) →
    ∀ S : Finset D, (↑S : Set D) ⊆ U →
    ∃ (d : R) (w : I → J →₀ R), d ≠ 0 ∧ (∀ t ∈ S, t d ≠ 0) ∧
      (∀ i k, (w i).sum (fun j a => a * bar (A k j)) = if i = k then d else 0) ∧
      ∀ b : J → R, (∀ t ∈ U, ∃ x, T t x = fun j => t (b j)) →
        let y := fun i => (w i).sum (fun j a => a * b j)
        (∀ j, (∑ i, bar (A i j) * y i) = d * b j) ∧
        ∀ t ∈ U, ∀ x, T t x = (fun j => t (b j)) → ∀ i, t (y i) = t d * x i) := by

  classical
  intro r I J _ _ L R D bar A U hsep T hinj S hS
  let P : I → J → R := fun i j => bar (A i j)
  obtain ⟨a,ha⟩ : U.Nonempty := by
    by_contra h
    exact one_ne_zero (hsep 1 (fun t ht => (h ⟨t,ht⟩).elim))
  let B := insert a S
  have hB : (↑B : Set D) ⊆ U := by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq|hs
    · exact eq.symm ▸ ha
    · exact hS hs
  have ex (t : D) : ∃ v : I → J →₀ ℂ, t ∈ B → ∀ i k,
      (v i).sum (fun j z => z * t (P k j)) = if i = k then 1 else 0 := by
    by_cases ht : t ∈ B
    · obtain ⟨v,hv⟩ := L427.left (fun i j => t (P i j)) (hinj t (hB ht))
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose v hv using ex
  choose w hw using fun i => L427.interp B (fun t => v t i)
  let M : Matrix I I R := Matrix.of fun i k => (w i).sum (fun j z => z * P k j)
  have hdet (t : D) (ht : t ∈ B) : t M.det = 1 :=
    L427.value P w t (v t) (fun i => hw i t ht) (hv t ht)
  obtain ⟨u,hu⟩ := L427.adj P w
  change ∀ i k, (u i).sum (fun j z => z * P k j) = if i = k then M.det else 0 at hu
  refine ⟨M.det,u,?_,?_,hu,?_⟩
  · intro e
    simpa [e] using hdet a (Finset.mem_insert_self _ _)
  · intro t ht
    rw [hdet t (Finset.mem_insert_of_mem ht)]
    exact one_ne_zero
  intro b hb y
  have yes (t : D) (x : I → ℂ) (hx : T t x = fun j => t (b j)) : ∀ i, t (y i) = t M.det * x i :=
    L427.recover P u M.det hu b t x (fun j => congrFun hx j)
  refine ⟨?_,fun t _ => yes t⟩
  intro j
  apply sub_eq_zero.mp
  apply hsep
  intro t ht
  obtain ⟨x,hx⟩ := hb t ht
  have hh : (∑ i, t (bar (A i j)) * x i) = t (b j) := congrFun hx j
  rw [map_sub,map_sum,map_mul,← hh,Finset.mul_sum]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,yes t x hx]
  ring
