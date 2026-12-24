import Mathlib
import Conjectures.CenterManuscripts.PlaceUniformizerInverse

private theorem modelParameter {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] [CharZero K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra k F] [IsScalarTower k K F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (R : Subalgebra k F) (inc : ∀ x ∈ R, x ∈ V)
    (b : K) (gen : IntermediateField.adjoin k ({b} : Set K) = ⊤)
    (hb : algebraMap K F b ∈ R) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let A := Algebra.adjoin k ({b} : Set K)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := k) b).rangeRestrict_surjective
  have : IsFractionRing A K := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin k ({b} : Set K) := by rw [gen]; trivial
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  apply ModelPlace.extend A K V nt
  have le : A ≤ R.comap (IsScalarTower.toAlgHom k K F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)
  exact fun x => inc _ (le x.property)

/-- If the first omitted term has order at most n, the leading
    coefficient of a pole of order n+1 is unchanged. -/
private lemma leading_residue {K : Type} [Field K] {F : Type} [Field F] [Algebra K F]
    (R : Subalgebra K F) {t x : F} (ht : t ∉ R) (hi : t⁻¹ ∈ R)
    (n : ℕ) (c : K) (hc : c = 0 ∨ n ≠ 0)
    (hx : t^(n+1) - c • t - x ∈ R) :
    x / t^(n+1) ∈ R ∧ (x = t^(n+1) ∨ (x / t^(n+1) - 1)⁻¹ ∉ R) := by
  have nz : t ≠ 0 := fun h => ht (h.symm ▸ R.zero_mem)
  have small : (c • t) / t^n ∈ R := by
    rcases hc with rfl|h
    · simp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [Algebra.smul_def,pow_succ,mul_div_mul_right _ _ nz,div_eq_mul_inv,← inv_pow]
    exact R.mul_mem (R.algebraMap_mem _) (R.pow_mem hi _)
  let z := (x - t^(n+1)) / t^n
  have mem : z ∈ R := by
    have e : z = -((t^(n+1) - c • t - x) / t^n + (c • t) / t^n) := by
      rw [← add_div,← neg_div]
      unfold z
      congr 1
      abel
    rw [e]
    apply R.neg_mem
    apply R.add_mem _ small
    rw [div_eq_mul_inv,← inv_pow]
    exact R.mul_mem hx (R.pow_mem hi _)
  have eq : x / t^(n+1) - 1 = z * t⁻¹ := by
    unfold z
    field_simp
    ring
  constructor
  · rw [← sub_add_cancel (x / t^(n+1)) 1,eq]
    exact R.add_mem (R.mul_mem mem hi) R.one_mem
  by_cases zz : z = 0
  · left
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp zz).resolve_right (pow_ne_zero _ nz))
  right
  rw [eq]
  intro h
  apply ht
  have e : z * (z * t⁻¹)⁻¹ = t := by field_simp
  exact e ▸ R.mul_mem mem h

theorem Conjectures.CenterManuscripts.FieldPoleAlternatives : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let localParam := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) (n : ℕ) (x : F) => (∀ w : V K F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; FiniteDimensional K (A ⧸ B.comap A.subtype)) → (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ v ∈ R K F, genus K F ≤ 1 → ∃ t : F, localParam v t ∧ ((∃ x : F, pole v t 1 x) ∨ (∃ x y : F, pole v t 2 x ∧ pole v t 3 y)))) := by
  classical
  intro V R genus localParam pole finite K F _ _ _ _ _ _ _ v _ hg
  have par : ∃ t : F, localParam v t := by
    let W : ValuationSubring F := ⟨v.1.toSubring,v.2.2⟩
    have nt : W ≠ ⊤ := by
      intro h
      apply v.2.1
      apply top_unique
      intro z _
      change z ∈ W
      rw [h]
      trivial
    let X : RatFunc K := RatFunc.X
    have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
    rcases v.2.2 (algebraMap (RatFunc K) F X) with h|h
    · exact modelParameter _ W nt v.1 (fun _ hz => hz) X gen h
    have gen' : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
      apply top_unique
      rw [← gen]
      apply IntermediateField.adjoin_simple_le_iff.mpr
      have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
        (IntermediateField.mem_adjoin_simple_self K X⁻¹)
      rwa [inv_inv] at a
    exact modelParameter _ W nt v.1 (fun _ hz => hz) X⁻¹ gen' (by rwa [map_inv₀])
  obtain ⟨t,ht⟩ := par
  refine ⟨t,ht,?_⟩
  let A := Submodule.span K {f : V K F → F | {w | f w ∉ w.1}.Finite}
  let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ w, f w - c ∈ w.1}
  let M := B.comap A.subtype
  have : FiniteDimensional K (A ⧸ M) := finite K F
  let p (n : ℕ) : A := ⟨fun w => if w = v then t^n else 0, by
    apply Submodule.subset_span
    apply (Set.finite_singleton v).subset
    intro w hw
    by_contra ne
    have h : w ≠ v := ne
    exact hw (by simp [h])⟩
  have descend {f : V K F → F} (h : f ∈ B) : ∃ c : F, ∀ w, f w - c ∈ w.1 := by
    induction h using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0,fun w => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨x,hx⟩ := hf
      obtain ⟨y,hy⟩ := hg
      exact ⟨x+y,fun w => by
        rw [Pi.add_apply,add_sub_add_comm]
        exact w.1.add_mem (hx w) (hy w)⟩
    | smul a f _ hf =>
      obtain ⟨x,hx⟩ := hf
      exact ⟨a • x,fun w => by
        rw [Pi.smul_apply,Algebra.smul_def,Algebra.smul_def,← mul_sub]
        exact w.1.mul_mem (w.1.algebraMap_mem _) (hx w)⟩
  have recover (n : ℕ) (c : K) (hc : c = 0 ∨ n ≠ 0)
      (eq : c • M.mkQ (p 1) = M.mkQ (p (n+1))) : ∃ x, pole v t (n+1) x := by
    have ez : M.mkQ (p (n+1) - c • p 1) = 0 := by
      rw [map_sub,map_smul,eq,sub_self]
    obtain ⟨x,hx⟩ := descend (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero M).mp ez))
    refine ⟨x,fun w hw => ?_,leading_residue v.1 ht.1 ((v.2.2 t).resolve_left ht.1) n c hc ?_⟩
    · have g := hx w
      change ((if w = v then t^(n+1) else 0) - c • (if w = v then t^1 else 0)) - x ∈ w.1 at g
      simpa [hw,Algebra.smul_def] using g
    · have g := hx v
      change ((if v = v then t^(n+1) else 0) - c • (if v = v then t^1 else 0)) - x ∈ v.1 at g
      simpa using g
  by_cases eq : M.mkQ (p 1) = 0
  · exact .inl (recover 0 0 (.inl rfl) (by rw [zero_smul];exact eq.symm))
  have : Nontrivial (A ⧸ M) := ⟨_,_,eq⟩
  have dim : Module.finrank K (A ⧸ M) = 1 :=
    le_antisymm hg Module.finrank_pos
  have get (n : ℕ) (hn : n ≠ 0) : ∃ x, pole v t (n+1) x := by
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim eq (M.mkQ (p (n+1)))
    exact recover n c (.inr hn) hc
  obtain ⟨x,hx⟩ := get 1 (by decide)
  obtain ⟨y,hy⟩ := get 2 (by decide)
  exact .inr ⟨x,y,hx,hy⟩
