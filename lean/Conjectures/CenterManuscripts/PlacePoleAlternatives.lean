import Mathlib

/-- If the first omitted term has order at most n, the leading
    coefficient of a pole of order n+1 is unchanged. -/
private lemma leading_unit {F : Type} [Field F] [Algebra ℚ F]
    (R : Subalgebra ℚ F) {t x : F} (ht : t ∉ R) (hi : t⁻¹ ∈ R)
    (n : ℕ) (c : ℚ) (hc : c = 0 ∨ n ≠ 0)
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

theorem Conjectures.CenterManuscripts.PlacePoleAlternatives : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); let localParam := fun {F : Type} [Field F] [Algebra ℚ F] (v : V F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {F : Type} [Field F] [Algebra ℚ F] (v : V F) (t : F) (n : ℕ) (x : F) => (∀ w : V F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); (∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; FiniteDimensional ℚ (A ⧸ B.comap A.subtype)) → (∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], ∀ v ∈ R F, ∀ t : F, localParam v t → genus F ≤ 1 → (∃ x : F, pole v t 1 x) ∨ (∃ x y : F, pole v t 2 x ∧ pole v t 3 y))) := by
  classical
  intro V R genus localParam pole finite F _ _ _ _ _ v _ t ht hg
  let A := Submodule.span ℚ {f : V F → F | {w | f w ∉ w.1}.Finite}
  let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ w, f w - c ∈ w.1}
  let M := B.comap A.subtype
  have : FiniteDimensional ℚ (A ⧸ M) := finite F
  let p (n : ℕ) : A := ⟨fun w => if w = v then t^n else 0, by
    apply Submodule.subset_span
    apply (Set.finite_singleton v).subset
    intro w hw
    by_contra ne
    have h : w ≠ v := ne
    exact hw (by simp [h])⟩
  have descend {f : V F → F} (h : f ∈ B) : ∃ c : F, ∀ w, f w - c ∈ w.1 := by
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
  have recover (n : ℕ) (c : ℚ) (hc : c = 0 ∨ n ≠ 0)
      (eq : c • M.mkQ (p 1) = M.mkQ (p (n+1))) : ∃ x, pole v t (n+1) x := by
    have ez : M.mkQ (p (n+1) - c • p 1) = 0 := by
      rw [map_sub,map_smul,eq,sub_self]
    obtain ⟨x,hx⟩ := descend (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero M).mp ez))
    refine ⟨x,fun w hw => ?_,leading_unit v.1 ht.1 ((v.2.2 t).resolve_left ht.1) n c hc ?_⟩
    · have g := hx w
      change ((if w = v then t^(n+1) else 0) - c • (if w = v then t^1 else 0)) - x ∈ w.1 at g
      simpa [hw,Algebra.smul_def] using g
    · have g := hx v
      change ((if v = v then t^(n+1) else 0) - c • (if v = v then t^1 else 0)) - x ∈ v.1 at g
      simpa using g
  by_cases eq : M.mkQ (p 1) = 0
  · exact .inl (recover 0 0 (.inl rfl) (by rw [zero_smul];exact eq.symm))
  have : Nontrivial (A ⧸ M) := ⟨_,_,eq⟩
  have dim : Module.finrank ℚ (A ⧸ M) = 1 :=
    le_antisymm hg Module.finrank_pos
  have get (n : ℕ) (hn : n ≠ 0) : ∃ x, pole v t (n+1) x := by
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim eq (M.mkQ (p (n+1)))
    exact recover n c (.inr hn) hc
  obtain ⟨x,hx⟩ := get 1 (by decide)
  obtain ⟨y,hy⟩ := get 2 (by decide)
  exact .inr ⟨x,y,hx,hy⟩
