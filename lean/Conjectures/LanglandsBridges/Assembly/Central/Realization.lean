import Conjectures.LanglandsBridges.Assembly.Central.Chart
open LiuSynthesis LiuAssembly
namespace LiuCentral
noncomputable section

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]

omit [DecidableEq I] [∀ i, IsTopologicalGroup (G i)] in
theorem productOpen : IsOpen (level G K Set.univ : Set (Adeles G K)) := by
  have ho : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  have eq : (level G K Set.univ : Set (Adeles G K)) =
      {g : Adeles G K | ∀ i, g i ∈ K i} := by
    ext g
    exact ⟨fun h i => h.1 i trivial,fun h => ⟨fun i _ => h i,fun i hi => (hi trivial).elim⟩⟩
  rw [eq]
  exact RestrictedProduct.isOpen_forall_mem ho

variable (H : Subgroup (Adeles G K)) (χ : H →* ℂˣ)
  [∀ i, T2Space (G i)] [CompactSpace (Adeles G K ⧸ H)]

omit [DecidableEq I] [∀ i, T2Space (G i)] in
theorem productChart (hK : ∀ i, IsCompact (K i : Set (G i))) :
    Nonempty (Chart H (level G K Set.univ)) := by
  let : ∀ i, CompactSpace (K i : Set (G i)) :=
    fun i => isCompact_iff_compactSpace.mp (hK i)
  exact chartExists H _ (productOpen G K)

theorem byFiniteTables
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (U : Set I) (hU : (Uᶜ).Finite)
    (J X : U → Type) [∀ v, CommGroup (X v)]
    (a : ∀ v, J v → G v.val)
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
    (t : ∀ v, X v →* ℂˣ)
    (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (D : Chart H (level G K Set.univ))
    (tests : ∀ F : Finset (Σ v : U, J v), ∃ c : D.S → ℂ, c ≠ 0 ∧ Compatible D χ c ∧
      ∀ z ∈ F, ∀ s : D.S,
        ∑ i, extend D χ c (s.val * RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i)) =
          ev z.1 z.2 (t z.1) * c s) :
    Realizes G K U (act H χ) J X a ev t := by
  classical
  let : ∀ i, CompactSpace (K i : Set (G i)) :=
    fun i => isCompact_iff_compactSpace.mp (hK i)
  have ho : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  have had := admissible H χ
  apply realize G K U (act H χ) J X a ev t n b hK hU cover hb
  refine ⟨Forms H χ,inferInstance,inferInstance,act H χ,had,K,fun _ _ => rfl,
    fun i _ => ⟨ho i,hK i⟩,?_⟩
  intro F
  obtain ⟨c,hc,hc',ht⟩ := tests F
  obtain ⟨f,hf,hs,hfix⟩ := atLevel D χ (productOpen G K) c hc'
  have hcoord : LevelFixed G K (act H χ) K f :=
    fun i k hk => hfix _ (fixedSingle G K Set.univ ⟨i,trivial⟩ k hk)
  refine ⟨f,?_,hcoord,?_⟩
  · intro he
    apply hc
    funext s
    rw [← hs,he]
    rfl
  intro z hz
  rw [← heckeSum_apply]
  apply determined D χ
  · apply fixedProduct G K Set.univ (act H χ) _ (had.2.1 _)
    exact fun i _ => heckeSum_fixed G K (act H χ) z.1.val (a z.1 z.2)
      (b z.1 z.2) (hb z.1 z.2) K rfl f hcoord i
  · intro k hk
    rw [map_smul,hfix k hk]
  · intro s
    let e : Forms H χ →ₗ[ℂ] ℂ :=
      { toFun := fun y => y.val s.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change e (heckeSum G K (act H χ) z.1.val (b z.1 z.2) f) = e (ev z.1 z.2 (t z.1) • f)
    rw [heckeSum_apply,map_sum,map_smul]
    change (∑ i, f.val (s.val * RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i))) =
      ev z.1 z.2 (t z.1) * f.val s.val
    rw [hs,hf]
    exact ht z hz s

end
end LiuCentral
#print axioms LiuCentral.productChart
#print axioms LiuCentral.byFiniteTables
