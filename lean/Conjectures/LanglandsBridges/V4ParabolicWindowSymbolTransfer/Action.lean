import Mathlib
namespace PWS
theorem cm_mod {E I : Type} [AddCommMonoid E] [Module ℂ E] (T : I → Module.End ℂ E)
    (h : ∀ i j, T i * T j = T j * T i) :
    ∃ (_ : Module (MvPolynomial I ℂ) E) (_ : IsScalarTower ℂ (MvPolynomial I ℂ) E),
      ∀ i z, (MvPolynomial.X i : MvPolynomial I ℂ) • z = T i z := by
  classical
  haveI hc : IsMulCommutative (Algebra.adjoin ℂ (Set.range T)) := by
    refine Algebra.isMulCommutative_adjoin ℂ ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact h i j
  letI : CommSemiring (Algebra.adjoin ℂ (Set.range T)) :=
    { (inferInstance : Semiring (Algebra.adjoin ℂ (Set.range T))) with
      mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.2 b.2) }
  let ψ : MvPolynomial I ℂ →ₐ[ℂ] Algebra.adjoin ℂ (Set.range T) :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial I ℂ →+* Module.End ℂ E :=
    ((Algebra.adjoin ℂ (Set.range T)).val.comp ψ).toRingHom
  have hφ : ∀ (r : ℂ) p, φ (r • p) = r • φ p := by
    intro r p
    change ((ψ (r • p) : Algebra.adjoin ℂ (Set.range T)) : Module.End ℂ E) = r • (ψ p).val
    rw [map_smul]; rfl
  letI m : Module (MvPolynomial I ℂ) E := Module.compHom E φ
  refine ⟨m, ⟨fun r p z => ?_⟩, fun i z => ?_⟩
  · change φ (r • p) z = r • φ p z
    rw [hφ]; rfl
  · change ((ψ (MvPolynomial.X i) : Algebra.adjoin ℂ (Set.range T)) : Module.End ℂ E) z = T i z
    rw [MvPolynomial.aeval_X]


noncomputable def delta {A Ω : Type} (lab : A → Ω) (x : A) := (Finsupp.single (lab x) 1 : Ω →₀ ℂ)

set_option maxHeartbeats 400000 in
theorem act {A I Ω : Type} [Group A] (Δ D : Subgroup A) (lab : A → Ω) (R : I → Finset A)
    (honto : Function.Surjective lab)
    (hlab : ∀ x y, lab x = lab y ↔ ∃ γ∈Δ, ∃ a∈D, y = γ*x*a)
    (hr : ∀ i, ∀ a∈D, ∃ e : Equiv.Perm ↥(R i),
      ∀ h : ↥(R i), (e h).val⁻¹ * a * h.val ∈ D)
    (hc : ∀ i j x, (∑ a∈R i, ∑ b∈R j, delta lab (x*a*b)) =
      ∑ b∈R j, ∑ a∈R i, delta lab (x*b*a)) :
    ∃ mh : Module (MvPolynomial I ℂ) (Ω →₀ ℂ),
      letI := mh
      IsScalarTower ℂ (MvPolynomial I ℂ) (Ω →₀ ℂ) ∧ Submodule.span ℂ (Set.range (delta lab)) = ⊤ ∧
      ∀ i x, (MvPolynomial.X i : MvPolynomial I ℂ) • delta lab x = ∑ a∈R i, delta lab (x*a) := by
  classical
  choose b hb using honto
  let t := fun i x => ∑ a∈R i, delta lab (x*a)
  have tf (i : I) (x y : A) (h : lab x = lab y) : t i x = t i y := by
    obtain ⟨γ,hγ,a,ha,rfl⟩ := (hlab x y).mp h
    obtain ⟨e,he⟩ := hr i a ha
    unfold t
    rw [← Finset.sum_attach (R i) (fun s => delta lab (x*s)),
      ← Finset.sum_attach (R i) (fun s => delta lab (γ*x*a*s))]
    symm
    apply Fintype.sum_equiv e
    intro s
    have hl : lab (x*(e s).val) = lab (γ*x*a*s.val) :=
      (hlab _ _).mpr ⟨γ,hγ,_,he s,by group⟩
    simp only [delta,hl]
  let T : I → Module.End ℂ (Ω →₀ ℂ) :=
    fun i => Finsupp.linearCombination ℂ fun y => t i (b y)
  have hT (i : I) (x : A) : T i (delta lab x) = ∑ a∈R i, delta lab (x*a) := by
    unfold T delta
    rw [Finsupp.linearCombination_single, one_smul]
    exact tf _ _ _ (hb _)
  have comm (i j : I) : T i * T j = T j * T i := by
    apply Finsupp.basisSingleOne.ext
    intro y
    rw [Finsupp.coe_basisSingleOne,← hb y]
    change T i (T j (delta lab (b y))) = T j (T i (delta lab (b y)))
    simp only [hT,map_sum]
    exact hc j i _
  obtain ⟨m,hm,hx⟩ := cm_mod T comm
  refine ⟨m,hm,?_,fun i x => (hx _ _).trans (hT _ _)⟩
  apply top_unique
  rw [← (Finsupp.basisSingleOne (ι := Ω) (R := ℂ)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨b i,?_⟩
  rw [Finsupp.coe_basisSingleOne]
  simp [delta,hb]
end PWS