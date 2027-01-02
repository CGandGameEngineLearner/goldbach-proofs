import Mathlib
namespace LiuGlobalTransfer.TrivialSource
set_option maxHeartbeats 7000000
variable {k Γ : Type} [Field k] {n r : ℕ}
theorem diagComplete (stableAction : Γ → Prop) (ρ : Γ → Matrix (Fin n) (Fin n) k)
    (d : Γ → Fin n → k) (diag : ∀ g, ρ g = Matrix.diagonal (d g)) :
    let stable := fun Y : Submodule k (Fin n → k) =>
      ∀ g, stableAction g → ∀ x∈Y, (ρ g).mulVec x ∈ Y
    ∀ Y, stable Y → ∃ Z, stable Z ∧ IsCompl Y Z := by
  classical
  intro stable Y _
  let v : Fin n → Fin n → k := fun i : Fin n => Pi.single i (1:k)
  have step (s : Finset (Fin n)) : ∃ Z, stable Z ∧ Disjoint Y Z ∧ ∀ i ∈ s, v i ∈ Y ⊔ Z := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊥,?_,disjoint_bot_right,by simp⟩
      intro g hg x hx
      rw [Submodule.mem_bot] at hx
      simp [hx]
    | @insert i s hi ih =>
      obtain ⟨Z,hZ,dis,sub⟩ := ih
      by_cases h : v i ∈ Y ⊔ Z
      · exact ⟨Z,hZ,dis,by simpa using And.intro h sub⟩
      let A := Submodule.span k {v i}
      have ha : stable A := by
        intro g hg x hx
        have ht := diag g
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
        apply Submodule.mem_span_singleton.mpr
        refine ⟨d g i * c,?_⟩
        rw [ht]
        funext j
        by_cases e : j = i <;> simp [Matrix.mulVec_diagonal,v,e]
      refine ⟨Z ⊔ A,?_,dis.disjoint_sup_right_of_disjoint_sup_left
        (Submodule.disjoint_span_singleton_of_notMem h),?_⟩
      · intro g hg x hx
        obtain ⟨a,ha',b,hb,rfl⟩ := Submodule.mem_sup.mp hx
        rw [Matrix.mulVec_add]
        exact Submodule.mem_sup.mpr ⟨_,hZ g hg a ha',_,ha g hg b hb,rfl⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        exact (show Y ⊔ Z ≤ Y ⊔ (Z ⊔ A) from sup_le_sup_left le_sup_left _) (sub j hj)
  obtain ⟨Z,hZ,d,sub⟩ := step Finset.univ
  refine ⟨Z,hZ,d,codisjoint_iff.mpr ?_⟩
  apply top_unique
  intro x _
  have hx : x = ∑ i, x i • v i := by
    funext j
    simp [Finset.sum_apply,v,Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (sub i hi)

theorem expand (c : kˣ) (pos : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (e : Fin r → ℤ) :
    (∏ i, (c ^ (∑ d ∈ pos, d.1 i)) ^ e i) = c ^ (∑ d ∈ pos, ∑ i, d.1 i * e i) := by
  rw [Finset.sum_comm]
  simp only [← zpow_mul, ← Finset.sum_mul]
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,zpow_add]

theorem sqrtPower (p b m : ℕ) :
    (Real.sqrt ((p ^ b : ℕ) : ℝ) : ℂ) ^ m = (Real.sqrt (((p ^ b)^m : ℕ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, Nat.cast_pow (p ^ b)]
  congr 1
  symm
  induction m with
  | zero => simp
  | succ a ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]

theorem normalize (ι : k ≃+* ℂ) (c : kˣ) (m : ℤ) (q : ℕ)
    (hc : ι ((c ^ m).val) = (Real.sqrt (q:ℝ) : ℂ))
    (pos : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (e : Fin r → ℤ) :
    (1 : ℂ) = (∏ i, ι (((c ^ m) ^ (∑ d ∈ pos,d.1 i)).val) ^ e i) *
      (Real.sqrt (q:ℝ) : ℂ) ^ (-(∑ d ∈ pos, ∑ i, d.1 i * e i)) := by
  have hn : ι ((c ^ m).val) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr (Units.ne_zero _)
  have aux := congrArg (fun u : kˣ => ι u.val) (expand (c ^ m) pos e)
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀] at aux
  simp only [Units.val_zpow_eq_zpow_val,map_zpow₀] at hc hn ⊢
  rw [aux, ← hc,zpow_neg,mul_inv_cancel₀ (zpow_ne_zero _ hn)]

theorem finitePowers (l : ℕ) [Fact l.Prime] [Algebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    (c : kˣ) : ∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
      ∀ m n : ℤ, ((c ^ m) ^ n).val ∈ A := by
  let B := IntermediateField.adjoin (Padic l) ({c.val} : Set k)
  have hc : c.val ∈ B := IntermediateField.subset_adjoin _ _ (Set.mem_singleton c.val)
  refine ⟨B.toSubalgebra, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _),?_⟩
  intro m n
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  exact zpow_mem (zpow_mem hc m) n

theorem trivialEigen {A T : Type} (tr : A → (A → ℂ) → (A → ℂ))
    (x : A → ℂ) (N : Submodule ℂ (A → ℂ)) (h : ∀ a, tr a x - x ∈ N)
    (i : T → A) (R : Finset T) :
    (∑ y ∈ R, tr (i y) x) - (∑ _y ∈ R, (1 : ℂ)) • x ∈ N := by
  rw [Finset.sum_smul]
  simp only [one_smul]
  rw [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun y _ => h _

#print axioms trivialEigen
#print axioms diagComplete
#print axioms expand
#print axioms sqrtPower
#print axioms normalize
#print axioms finitePowers
end LiuGlobalTransfer.TrivialSource
