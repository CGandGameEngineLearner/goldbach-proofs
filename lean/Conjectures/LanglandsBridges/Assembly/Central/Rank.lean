import Conjectures.LanglandsBridges.Assembly.Central.Central

open LiuSynthesis LiuAssembly
namespace LiuCentral
noncomputable section

/-- Intersection of an arbitrary system of linear constraints is witnessed by
at most dim many of the original constraints. Selection is not effective. -/
theorem compactRows {R V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (constraints : R → Submodule ℂ V) (A : Submodule ℂ V) :
    ∃ F : Finset R, F.card ≤ Module.finrank ℂ A ∧
      ∀ x ∈ A, (∀ i ∈ F, x ∈ constraints i) → ∀ i, x ∈ constraints i := by
  classical
  by_cases h : ∀ i, A ≤ constraints i
  · exact ⟨∅,by simp,fun _ hx _ i => h i hx⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hlt : A ⊓ constraints i < A := lt_of_le_not_ge inf_le_left
    (fun hle => hi (hle.trans inf_le_right))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨F,hF,he⟩ := compactRows constraints (A ⊓ constraints i)
  refine ⟨insert i F,?_,fun x hx hh => he x ⟨hx,hh i (Finset.mem_insert_self _ _)⟩
    (fun j hj => hh j (Finset.mem_insert_of_mem hj))⟩
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt hF hr))
termination_by Module.finrank ℂ A

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I] (H : Subgroup (Adeles G K)) (χ : H →* ℂˣ)
  (D : Chart H (level G K Set.univ)) (U : Set I)
  (J : U → Type) (n : ∀ v, J v → ℕ)
  (b : ∀ v j, Fin (n v j) → G v.val)
  (e : ∀ v, J v → ℂ)

abbrev Row := (D.S × D.S × H × level G K Set.univ) ⊕ ((Σ v : U, J v) × D.S)

def constraint : Row G K H D U J → Submodule ℂ (D.S → ℂ)
  | .inl (s,t,h,k) =>
    { carrier := {c | s.val = h.val * t.val * k.val → c s = (χ h).val * c t}
      zero_mem' := by simp
      add_mem' := by
        intro c d hc hd eq
        simp only [Pi.add_apply,hc eq,hd eq,mul_add]
      smul_mem' := by
        intro a c hc eq
        simp only [Pi.smul_apply,smul_eq_mul,hc eq,mul_left_comm] }
  | .inr (z,s) =>
    { carrier := {c | ∑ i, extend D χ c
        (s.val * RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i)) = e z.1 z.2 * c s}
      zero_mem' := by simp [extend]
      add_mem' := by
        intro c d hc hd
        simp only [Set.mem_ofPred_eq, extend,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
        rw [hc,hd]
      smul_mem' := by
        intro a c hc
        simp only [Set.mem_ofPred_eq,extend,Pi.smul_apply,smul_eq_mul] at *
        simp_rw [mul_left_comm _ a,← Finset.mul_sum,hc] }

theorem finiteCertificate :
    ∃ F : Finset (Row G K H D U J), F.card ≤ D.S.card ∧
      ∀ c, (∀ i ∈ F, c ∈ constraint G K H χ D U J n b e i) →
        Compatible D χ c ∧ ∀ (z : Σ v : U, J v) (s : D.S),
          ∑ i, extend D χ c (s.val * RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i)) =
            e z.1 z.2 * c s := by
  obtain ⟨F,hF,ht⟩ := compactRows (constraint G K H χ D U J n b e) ⊤
  refine ⟨F,by simpa using hF,fun c hc => ?_⟩
  have all := ht c trivial hc
  exact ⟨fun s t h k => all (.inl (s,t,h,k)),fun z s => all (.inr (z,s))⟩

end
end LiuCentral
#print axioms LiuCentral.compactRows
#print axioms LiuCentral.finiteCertificate
