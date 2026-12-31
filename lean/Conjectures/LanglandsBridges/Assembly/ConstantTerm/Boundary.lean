import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Period

open MeasureTheory LiuSynthesis

namespace LiuAssembly

section Words
variable {I V : Type} [AddCommGroup V] [Module ℂ V]

/-- The first letter acts last, allowing noncommuting operators. -/
noncomputable def wordAction (H : I → Module.End ℂ V) (w : List I) (x : V) : V :=
  w.foldr (fun i y => H i y) x

noncomputable def wordValue (c : I → ℂ) (w : List I) : ℂ := (w.map c).prod

/-- One finite linear combination separates this boundary space from c. -/
def SeparatesBoundary (H : I → Module.End ℂ V) (c : I → ℂ) (B : Submodule ℂ V) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → List I, ∃ a : Fin n → ℂ,
    (∀ y ∈ B, (∑ j, a j • wordAction H (w j) y) = 0) ∧
    (∑ j, a j * wordValue c (w j)) ≠ 0

theorem wordAction_eigen (H : I → Module.End ℂ V) (c : I → ℂ)
    (y : V) (he : ∀ i, H i y = c i • y) (w : List I) :
    wordAction H w y = wordValue c w • y := by
  induction w with
  | nil => simp [wordAction,wordValue]
  | cons i w ih =>
    change H i (wordAction H w y) = (c i * wordValue c w) • y
    rw [ih,map_smul,he,smul_smul,mul_comm]

theorem SeparatesBoundary.eq_zero {H : I → Module.End ℂ V} {c : I → ℂ}
    {B : Submodule ℂ V} (h : SeparatesBoundary H c B) (y : V) (hy : y ∈ B)
    (he : ∀ i, H i y = c i • y) : y = 0 := by
  obtain ⟨m,w,a,ha,hc⟩ := h
  have hz := ha y hy
  simp only [wordAction_eigen H c y he,smul_smul,← Finset.sum_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc

theorem wordAction_eigen_on (H : I → Module.End ℂ V) (c : I → ℂ)
    (y : V) (w : List I) (he : ∀ i ∈ w, H i y = c i • y) :
    wordAction H w y = wordValue c w • y := by
  induction w with
  | nil => simp [wordAction,wordValue]
  | cons i w ih =>
    change H i (wordAction H w y) = (c i * wordValue c w) • y
    rw [ih (fun j hj => he j (List.mem_cons_of_mem i hj)),map_smul,
      he i (List.mem_cons_self ..),smul_smul,mul_comm]

/-- A separating combination requires the eigenvalue equations only at its
finitely many letters. The test set is independent of the vector. -/
theorem SeparatesBoundary.finiteTest {H : I → Module.End ℂ V} {c : I → ℂ}
    {B : Submodule ℂ V} (h : SeparatesBoundary H c B) :
    ∃ S : Finset I, ∀ y ∈ B, (∀ i ∈ S, H i y = c i • y) → y = 0 := by
  classical
  obtain ⟨m,w,a,ha,hc⟩ := h
  refine ⟨Finset.univ.biUnion (fun j => (w j).toFinset),?_⟩
  intro y hy he
  have hw (j : Fin m) : wordAction H (w j) y = wordValue c (w j) • y := by
    apply wordAction_eigen_on
    intro i hi
    exact he i (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,List.mem_toFinset.mpr hi⟩)
  have hz := ha y hy
  simp only [hw,smul_smul,← Finset.sum_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc

end Words

attribute [local instance] periodMeasurable periodBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {P I : Type}

/-- The span of all constant terms coming from the given fixed level. -/
noncomputable def levelBoundary (d : Period Γ) (M : Subgroup G) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {y | ∃ f ∈ locallyConstantQuotient Γ,
    (∀ k ∈ M, ∀ g, f (g * k) = f g) ∧ y = d.term f}

namespace Period

variable (d : Period Γ)

/-- The orbit function of a finite right translation sum is integrable.
This uses the integrability of each translated summand on the compact quotient. -/
theorem integrable_translates {n : ℕ} (b : Fin n → G)
    (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ) (g : G) :
    Integrable (d.integrand (fun z => ∑ j, f (z * b j)) g) d.μ := by
  have hu : d.integrand (fun z => ∑ j, f (z * b j)) g =
      fun x => ∑ j, d.integrand f (g * b j) x := by
    funext x
    simp only [integrand,mul_assoc]
  rw [hu]
  exact integrable_finsetSum _ (fun j _ => d.integrable f hf (g * b j))

/-- Equality with the orbit average follows from the Bochner integral of a
finite sum, applied only after checking integrability for every translate. -/
theorem term_translates {n : ℕ} (b : Fin n → G)
    (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ) (g : G) :
    d.term (fun z => ∑ j, f (z * b j)) g = ∑ j, d.term f (g * b j) := by
  have hu : d.integrand (fun z => ∑ j, f (z * b j)) g =
      fun x => ∑ j, d.integrand f (g * b j) x := by
    funext x
    simp only [integrand,mul_assoc]
  unfold term
  rw [hu]
  exact integral_finsetSum Finset.univ (f := fun j => d.integrand f (g * b j))
    (fun j _ => d.integrable f hf (g * b j))

theorem term_comm (H : Module.End ℂ (G → ℂ)) {n : ℕ} (b : Fin n → G)
    (hH : ∀ u g, H u g = ∑ j, u (g * b j))
    (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ) :
    d.term (H f) = H (d.term f) := by
  funext g
  rw [funext (hH f),hH (d.term f),d.term_translates b f hf]

theorem term_eigen (H : Module.End ℂ (G → ℂ)) (c : ℂ) {n : ℕ} (b : Fin n → G)
    (hH : ∀ u g, H u g = ∑ j, u (g * b j))
    (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ) (he : H f = c • f) :
    H (d.term f) = c • d.term f := by
  rw [← d.term_comm H b hH f hf,he]
  funext g
  exact map_smul (d.termMap g) c ⟨f,hf⟩

end Period

variable (D : P → Period Γ) (H : I → Module.End ℂ (G → ℂ)) (c : I → ℂ)
    (n : I → ℕ) (b : ∀ i, Fin (n i) → G)
    (hH : ∀ i u g, H i u g = ∑ j, u (g * b i j))
    (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (he : ∀ i, H i f = c i • f)
include hH hf he

theorem periodVanishOfSeparation (B : P → Submodule ℂ (G → ℂ))
    (hB : ∀ p, (D p).term f ∈ B p) (hsep : ∀ p, SeparatesBoundary H c (B p)) :
    ∀ p g, (D p).term f g = 0 := by
  intro p g
  have hz := (hsep p).eq_zero _ (hB p)
    (fun i => (D p).term_eigen (H i) (c i) (b i) (hH i) f hf (he i))
  exact congrFun hz g

theorem periodVanishAtLevel (M : Subgroup G) (hfix : ∀ k ∈ M, ∀ g, f (g * k) = f g)
    (hsep : ∀ p, SeparatesBoundary H c (levelBoundary (D p) M)) :
    ∀ p g, (D p).term f g = 0 :=
  periodVanishOfSeparation D H c n b hH f hf he (fun p => levelBoundary (D p) M)
    (fun _ => Submodule.subset_span ⟨f,hf,hfix,rfl⟩) hsep

omit hf he in
/-- For finitely many boundary spaces enlarge any finite joint eigenvalue
test by a single finite set S. It works for all witnesses at this level. -/
theorem finitePeriodVanishAtLevel [Finite P] (M : Subgroup G)
    (hsep : ∀ p, SeparatesBoundary H c (levelBoundary (D p) M)) :
    ∃ S : Finset I, ∀ f ∈ locallyConstantQuotient Γ,
      (∀ k ∈ M, ∀ g, f (g * k) = f g) →
      (∀ i ∈ S, H i f = c i • f) → ∀ p g, (D p).term f g = 0 := by
  classical
  let _ := Fintype.ofFinite P
  choose T hT using fun p => (hsep p).finiteTest
  refine ⟨Finset.univ.biUnion T,?_⟩
  intro u hu hfix heig p g
  have hm : (D p).term u ∈ levelBoundary (D p) M :=
    Submodule.subset_span ⟨u,hu,hfix,rfl⟩
  refine congrFun (hT p _ hm ?_) g
  intro i hi
  exact (D p).term_eigen (H i) (c i) (b i) (hH i) u hu
    (heig i (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ p,hi⟩))

end LiuAssembly

#print axioms LiuAssembly.SeparatesBoundary.eq_zero
#print axioms LiuAssembly.Period.integrable_translates
#print axioms LiuAssembly.Period.term_comm
#print axioms LiuAssembly.Period.term_eigen
#print axioms LiuAssembly.periodVanishOfSeparation
#print axioms LiuAssembly.periodVanishAtLevel

#print axioms LiuAssembly.SeparatesBoundary.finiteTest
#print axioms LiuAssembly.finitePeriodVanishAtLevel
