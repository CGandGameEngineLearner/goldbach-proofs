import Remove119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

variable (Λ : CenterLattice G.group k)
theorem hit (hs : PointEscape k P Λ K)
    (g : ℕ → G.group.adelic) (h : ∀ i j, i < j → ¬ repeats k P Λ K (g i) (g j)) :
    ∃ i, RadicalWitness (G := G) P k K (g i) := by
  obtain ⟨s,_,γ,R,U,j,hR,hB,hU,hu,hl⟩ := hs g h
  obtain ⟨C,hC,hr⟩ := split_compact k U hu
  obtain ⟨m,hm⟩ := (uniform_conjugation k P K j (fun m => (γ m).val * g (s m)) hl C hC).exists
  have hd : DeepCusp k P K.group ((γ m).val * g (s m)) := by
    refine ⟨R,U,hR,hB,hU,j,fun x => ?_⟩
    obtain ⟨r,hr⟩ := hr x
    exact ⟨r,hm _ hr⟩
  obtain ⟨_,⟨y,rfl⟩,he⟩ := (γ m).property
  change P.transfer (P.model.diagonal k y) = (γ m).val at he
  rw [← he] at hd
  exact ⟨s m,remove_translate P k K y _ hd⟩

theorem finite_representatives (hs : PointEscape k P Λ K) :
    ∃ C : Set G.group.adelic, C.Finite ∧ ∀ g : G.group.adelic,
      (∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ c ∈ C, ∃ u ∈ K.group,
        g = x * z * c * u) ∨ RadicalWitness (G := G) P k K g := by
  let S := {g | ¬ RadicalWitness (G := G) P k K g}
  have h (g : ℕ → G.group.adelic) (hg : ∀ m, g m ∈ S) :
      ∃ i j, i < j ∧ repeats k P Λ K (g i) (g j) := by
    by_contra! hn
    obtain ⟨m,hm⟩ := hit P k K Λ hs g hn
    exact hg m hm
  obtain ⟨C,hC,hf⟩ := finite_escape _ S h
  refine ⟨C,hC,fun g => or_iff_not_imp_right.mpr fun hg => ?_⟩
  obtain ⟨y,hy,x,hx,z,hz,u,hu,he⟩ := hf g hg
  exact ⟨x,hx,z,hz,y,hy,u,hu,he⟩

#print axioms finite_representatives
