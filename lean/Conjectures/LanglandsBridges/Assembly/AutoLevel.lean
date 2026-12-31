import Conjectures.LanglandsBridges.Assembly.DualLevel

open LiuAssembly

namespace LiuSynthesis

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]

omit [∀ i, T2Space (G i)] in
/-- A single vector fixed at the good places supplies suitable bad levels.
The levels may depend on that vector but not on any test operator. -/
theorem vectorLevel (U : Set I)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (x : V) (hx : IsLocallyConstant (fun g => τ g x))
    (hfix : ∀ i ∈ U, ∀ k ∈ K i, τ (RestrictedProduct.mulSingle K i k) x = x) :
    ∃ L : ∀ i, Subgroup (G i), (∀ i ∈ U, L i = K i) ∧
      (∀ i, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) ∧
      LevelFixed G K τ L x := by
  let f (i : I) := RestrictedProduct.mulSingleMonoidHom K i
  let L : ∀ i, Subgroup (G i) := fun i =>
    { carrier := {g | g ∈ K i ∧ τ (f i g) x = x}
      one_mem' := ⟨(K i).one_mem, by simp⟩
      mul_mem' := by
        intro g h hg hh
        refine ⟨(K i).mul_mem hg.1 hh.1, ?_⟩
        rw [map_mul, map_mul, mul_apply_eq_comp, hh.2, hg.2]
      inv_mem' := by
        intro g hg
        refine ⟨(K i).inv_mem hg.1, ?_⟩
        have h := congrArg (τ (f i g⁻¹)) hg.2
        rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel] at h
        simpa using h.symm }
  refine ⟨L, ?_, ?_, fun _ _ hk => hk.2⟩
  · intro i hi
    ext g
    exact ⟨fun hg => hg.1, fun hg => ⟨hg,hfix i hi g hg⟩⟩
  · intro i
    have ho : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
    have hsub : ∀ i, L i ≤ K i := fun _ _ h => h.1
    have hl : IsOpen (L i : Set (G i)) := by
      let D := {g : K i | τ (f i g.val) x = x}
      have hd : IsOpen D := (hx.comp_continuous (continuousOnLevel G K i)).isOpen_fiber x
      have hr : Subtype.val '' D = (L i : Set (G i)) := by
        ext z
        constructor
        · rintro ⟨g,hg,rfl⟩
          exact ⟨g.property, hg⟩
        · intro hz
          exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
      rw [← hr]
      exact (ho i).isOpenMap_subtype_val _ hd
    exact ⟨hl, (hK i).of_isClosed_subset ((L i).isClosed_of_isOpen hl) (hsub i)⟩

/-- Transfer from the contragredient without a prescribed bad level.
The only commutativity requirement is local, on the good-level fixed vectors. -/
theorem fromEigenfunctional
    (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (J : U → Type) (a : ∀ v, J v → G v.val) (n : ∀ v, J v → ℕ)
    (b : ∀ v j, Fin (n v j) → G v.val)
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hcomm : ∀ v j k x, (∀ g ∈ level G K U, τ g x = x) →
      heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
      heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x))
    (c : ∀ v, J v → ℂ) (φ : V →ₗ[ℂ] ℂ)
    (hφ : ∃ x, (∀ g ∈ level G K U, τ g x = x) ∧ φ x ≠ 0)
    (heigen : ∀ v j x, (∀ g ∈ level G K U, τ g x = x) →
      φ (heckeSum G K τ v.val (b v j) x) = c v j * φ x) :
    ∃ x : V, x ≠ 0 ∧ (∀ g ∈ level G K U, τ g x = x) ∧
      ∀ v j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = c v j • x := by
  obtain ⟨x,hx,hne⟩ := hφ
  obtain ⟨L,hgood,hbad,hfixed⟩ := vectorLevel G K U τ hK x (hτ.2.1 x)
    (fun i hi k hk => hx _ (fixedSingle G K U ⟨i,hi⟩ k hk))
  have toGood (y : V) (hy : LevelFixed G K τ L y) :
      ∀ g ∈ level G K U, τ g y = y :=
    fixedProduct G K U τ y (hτ.2.1 y) fun i hi k hk => hy i k (by rwa [hgood i hi])
  obtain ⟨z,hz,_,hf,he⟩ := eigenvectorAtLevel G K U ρ τ hτ hK hU L hgood
    (fun i _ => hbad i) J a n b hb (fun v j k y hy => hcomm v j k y (toGood y hy))
    c φ ⟨x,hfixed,hne⟩ (fun v j y hy => heigen v j y (toGood y hy))
  exact ⟨z,hz,hf,he⟩

end LiuSynthesis

#print axioms LiuSynthesis.vectorLevel
#print axioms LiuSynthesis.fromEigenfunctional
