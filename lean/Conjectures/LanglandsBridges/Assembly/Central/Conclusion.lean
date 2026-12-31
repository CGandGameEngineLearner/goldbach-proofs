import Conjectures.LanglandsBridges.Assembly.Central.Rank
open LiuSynthesis LiuAssembly
namespace LiuCentral
noncomputable section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I] [∀ i, T2Space (G i)]

/-- Noncompact central character, finite rows and a common irreducible subquotient. -/
theorem centralRealization
    (Γ Z : Subgroup (Adeles G K)) (ω : Z →* ℂˣ)
    (hz : Z ≤ Subgroup.center (Adeles G K))
    (hw : ∀ z : Z, z.val ∈ Γ → ω z = 1)
    [CompactSpace (Adeles G K ⧸ (Γ ⊔ Z : Subgroup (Adeles G K)))]
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (U : Set I) (hU : (Uᶜ).Finite)
    (J X : U → Type) [∀ v, CommGroup (X v)]
    (a : ∀ v, J v → G v.val)
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
    (t : ∀ v, X v →* ℂˣ)
    (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j)) :
    ∃ χ : ↥(Γ ⊔ Z : Subgroup (Adeles G K)) →* ℂˣ,
      (∀ (h : ↥(Γ ⊔ Z : Subgroup (Adeles G K))) (γ : Γ) (z : Z),
        h.val = γ.val * z.val → χ h = ω z) ∧
      (∀ f : Forms (Γ ⊔ Z) χ, ∀ γ : Γ, ∀ g, f.val (γ.val * g) = f.val g) ∧
      (∀ (P : Type) [AddCommGroup P] [Module ℂ P] (π : Representation ℂ (Adeles G K) P),
        Occurs (act (Γ ⊔ Z) χ) π → ∀ z : Z, ∀ x : P, π z.val x = (ω z).val • x) ∧
      ∃ D : Chart (Γ ⊔ Z) (level G K Set.univ),
      ∃ F : Finset (Row G K (Γ ⊔ Z) D U J), F.card ≤ D.S.card ∧
        ((∃ c : D.S → ℂ, c ≠ 0 ∧ ∀ i ∈ F,
          c ∈ constraint G K (Γ ⊔ Z) χ D U J n b (fun v j => ev v j (t v)) i) →
            Realizes G K U (act (Γ ⊔ Z) χ) J X a ev t) := by
  obtain ⟨χ,hχ,_⟩ := centralExtension Γ Z ω hz hw
  obtain ⟨hl,hc⟩ := centralSubquotient Γ Z ω hz χ hχ
  obtain ⟨D⟩ := productChart G K (Γ ⊔ Z) hK
  obtain ⟨F,hF,he⟩ := finiteCertificate G K (Γ ⊔ Z) χ D U J n b (fun v j => ev v j (t v))
  refine ⟨χ,hχ,hl,hc,D,F,hF,?_⟩
  rintro ⟨c,hc0,ht⟩
  obtain ⟨hm,hs⟩ := he c ht
  exact byFiniteTables G K (Γ ⊔ Z) χ hK U hU J X a ev t n b cover hb D
    (fun _ => ⟨c,hc0,hm,fun z _ => hs z⟩)

end
end LiuCentral
#print axioms LiuCentral.centralRealization
