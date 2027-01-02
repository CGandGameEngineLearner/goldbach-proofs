import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

noncomputable section
namespace Liuxiv.OrbitFieldSplitting
open scoped TensorProduct
open IntermediateField

variable {F K I : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    [Finite I] [MulAction (K ≃ₐ[F] K) I] (i : I)

abbrev stab := MulAction.stabilizer (K ≃ₐ[F] K) i
abbrev fieldOf := fixedField (stab (F := F) (K := K) i)
abbrev orb := MulAction.orbit (K ≃ₐ[F] K) i

theorem splitting (hop : IsOpen (stab (F := F) (K := K) i : Set (K ≃ₐ[F] K))) :
    let E := fieldOf (F := F) (K := K) i
    let O := orb (F := F) (K := K) i
    FiniteDimensional F E ∧ Algebra.IsSeparable F E ∧
    E.fixingSubgroup = stab (F := F) (K := K) i ∧
    Module.finrank F E = Nat.card O ∧
    ∃ (e : O ≃ (E →ₐ[F] K)) (s : (K ⊗[F] E) ≃ₐ[K] (O → K)),
      (∀ g : K ≃ₐ[F] K, ∀ x : E, e ⟨g • i, ⟨g, rfl⟩⟩ x = g x.val) ∧
      (∀ k x j, s (k ⊗ₜ[F] x) j = k * e j x) ∧
      (∀ (g : K ≃ₐ[F] K) (z : K ⊗[F] E) (j l : O), g • j.val = l.val →
        s (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id F E) z) l = g (s z j)) ∧
      (∀ H : Subgroup (K ≃ₐ[F] K),
        (∀ g ∈ H, ∀ j : O, g • j.val = j.val) ↔
        ∀ g ∈ H, ∀ φ : E →ₐ[F] K, ∀ x, g (φ x) = φ x) ∧
      ∀ (B : Type) [CommRing B] [Algebra F B] (p : O → (B →ₐ[F] K)),
        (∀ (g : K ≃ₐ[F] K) (j l : O), g • j.val = l.val →
          ∀ x, p l x = g (p j x)) ↔
        ∃! q : B →ₐ[F] E, ∀ j, p j = (e j).comp q := by
  classical
  dsimp only
  set E : IntermediateField F K := fieldOf (F := F) (K := K) i
  set O : Set I := orb (F := F) (K := K) i
  -- 1. stab i is closed (since it is an open subgroup), so E.fixingSubgroup = stab i
  have hclosed : IsClosed (stab (F := F) (K := K) i : Set (K ≃ₐ[F] K)) :=
    Subgroup.isClosed_of_isOpen (stab (F := F) (K := K) i) hop
  let Hc : ClosedSubgroup (K ≃ₐ[F] K) := ⟨stab (F := F) (K := K) i, hclosed⟩
  have hfix : E.fixingSubgroup = stab (F := F) (K := K) i :=
    InfiniteGalois.fixingSubgroup_fixedField (k := F) (K := K) Hc
  -- 2. FiniteDimensional F E and Algebra.IsSeparable F E
  have hFD : FiniteDimensional F E := by
    have hopE : IsOpen (E.fixingSubgroup : Set (K ≃ₐ[F] K)) := by
      rw [hfix]; exact hop
    exact (InfiniteGalois.isOpen_iff_finite E).mp hopE
  have : FiniteDimensional F E := hFD
  have hSep : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E K
  have : Algebra.IsSeparable F E := hSep
  -- 3. Equivariant bijection e : O ≃ (E →ₐ[F] K)
  have he_wd : ∀ (g₁ g₂ : K ≃ₐ[F] K), g₁ • i = g₂ • i →
      g₁.toAlgHom.comp E.val = g₂.toAlgHom.comp E.val := by
    intro g₁ g₂ hsmul
    have hmem : g₁⁻¹ * g₂ ∈ stab (F := F) (K := K) i := by
      change (g₁⁻¹ * g₂) • i = i
      rw [mul_smul, ← hsmul, inv_smul_smul]
    rw [← hfix] at hmem
    ext x
    have hx := hmem x
    change (g₁⁻¹ * g₂) x.val = x.val at hx
    have h1 := congrArg g₁ hx
    simpa using h1.symm
  let toEmb : O → (E →ₐ[F] K) := fun j => j.2.choose.toAlgHom.comp E.val
  have htoEmb_eq : ∀ (g : K ≃ₐ[F] K) (x : E), toEmb ⟨g • i, ⟨g, rfl⟩⟩ x = g x.val := by
    intro g x
    have hspec : (⟨g • i, ⟨g, rfl⟩⟩ : O).2.choose • i = g • i := (⟨g • i, ⟨g, rfl⟩⟩ : O).2.choose_spec
    have h1 := he_wd _ g hspec
    exact congrArg (fun f : E →ₐ[F] K => f x) h1
  have htoEmb_inj : Function.Injective toEmb := by
    intro j₁ j₂ heq
    rcases j₁ with ⟨y₁, g₁, rfl⟩
    rcases j₂ with ⟨y₂, g₂, rfl⟩
    have h1 : g₁⁻¹ * g₂ ∈ E.fixingSubgroup := by
      intro x
      change (g₁⁻¹ * g₂) x.val = x.val
      have h2 : toEmb ⟨g₁ • i, ⟨g₁, rfl⟩⟩ x = toEmb ⟨g₂ • i, ⟨g₂, rfl⟩⟩ x :=
        congrArg (fun f : E →ₐ[F] K => f x) heq
      rw [htoEmb_eq g₁ x, htoEmb_eq g₂ x] at h2
      have h3 := congrArg g₁.symm h2
      simpa using h3.symm
    rw [hfix] at h1
    change (g₁⁻¹ * g₂) • i = i at h1
    apply Subtype.ext
    have h2 := congrArg (g₁ • ·) h1
    simpa [mul_smul] using h2.symm
  have htoEmb_surj : Function.Surjective toEmb := by
    intro φ
    let flift : K →ₐ[F] K := φ.liftNormal K
    let g : K ≃ₐ[F] K := AlgEquiv.ofBijective flift (Algebra.IsAlgebraic.algHom_bijective flift)
    refine ⟨⟨g • i, ⟨g, rfl⟩⟩, ?_⟩
    ext x
    rw [htoEmb_eq g x]
    change flift (algebraMap E K x) = φ x
    simpa using AlgHom.liftNormal_commutes φ K x
  let e : O ≃ (E →ₐ[F] K) := Equiv.ofBijective toEmb ⟨htoEmb_inj, htoEmb_surj⟩
  have he_apply : ∀ (g : K ≃ₐ[F] K) (x : E), e ⟨g • i, ⟨g, rfl⟩⟩ x = g x.val := htoEmb_eq
  have he_equiv : ∀ (g : K ≃ₐ[F] K) (j l : O), g • j.val = l.val → ∀ x : E, e l x = g (e j x) := by
    intro g j l hgl x
    rcases j with ⟨_, g₁, rfl⟩
    rcases l with ⟨_, g₂, rfl⟩
    have hl : (⟨g₂ • i, ⟨g₂, rfl⟩⟩ : O) = ⟨(g * g₁) • i, ⟨g * g₁, rfl⟩⟩ := by
      apply Subtype.ext
      change g₂ • i = (g * g₁) • i
      rw [mul_smul, hgl]
    rw [hl, he_apply (g * g₁) x, he_apply g₁ x]
    rfl
  -- 4. Module.finrank F E = Nat.card O
  let _ : Fintype O := Fintype.ofFinite O
  have hcard_O : Module.finrank F E = Nat.card O := by
    have hsplits : ∀ x : E, ((minpoly F x).map (algebraMap F K)).Splits := by
      intro x
      have hmin : minpoly F x = minpoly F (x.val : K) :=
        (minpoly.algHom_eq E.val E.val.injective x).symm
      rw [hmin]
      exact Normal.splits (inferInstance : Normal F K) x.val
    have h1 : Nat.card (E →ₐ[F] K) = Module.finrank F E :=
      AlgHom.natCard_of_splits F E K hsplits
    rw [← h1]
    exact (Nat.card_congr e).symm
  -- 5. K-algebra isomorphism s : (K ⊗[F] E) ≃ₐ[K] (O → K)
  let piEmb : E →ₐ[F] (O → K) := AlgHom.pi (fun j : O => e j)
  let f : (K ⊗[F] E) →ₐ[K] (O → K) :=
    Algebra.TensorProduct.lift (Algebra.ofId K (O → K)) piEmb (fun _ _ => Commute.all _ _)
  have hf_tmul : ∀ (k : K) (x : E) (j : O), f (k ⊗ₜ[F] x) j = k * e j x := by
    intro k x j
    simp [f, piEmb]
  -- Prove f is surjective via linear independence of distinct F-algebra homs e j : E →ₐ[F] K!
  have hf_bijective : Function.Bijective f := by
    have hdim_lhs : Module.finrank K (K ⊗[F] E) = Module.finrank F E := by
      let b := Module.Free.chooseBasis F E
      rw [Module.finrank_eq_card_basis (b.baseChange K), Module.finrank_eq_card_basis b]
    have hdim_rhs : Module.finrank K (O → K) = Fintype.card O :=
      Module.finrank_fintype_fun_eq_card K
    have hdim_eq : Module.finrank K (K ⊗[F] E) = Module.finrank K (O → K) := by
      rw [hdim_lhs, hdim_rhs, hcard_O, Nat.card_eq_fintype_card]
    -- Show f.toLinearMap is surjective (equivalently its dual is injective, i.e., if ∑ j, c j * (f z j) = 0 for all z then c = 0!)
    have hsurj : Function.Surjective f.toLinearMap := by
      -- If f.toLinearMap is not surjective, there is a nonzero linear functional φ : (O → K) →ₗ[K] K vanishing on range f
      -- Even simpler: every functional on O → K has the form v ↦ ∑ j, c j * v j!
      -- If ∑ j, c j * (f (1 ⊗ₜ x) j) = 0 for all x : E, then ∑ j, c j • (e j : E → K) = 0, so c = 0 by Dedekind!
      rw [← LinearMap.range_eq_top]
      by_contra hne
      rcases Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne) with ⟨ψ, hψ_ne, hψ_ker⟩
      let c : O → K := fun j => ψ (Pi.single j 1)
      have hψ_eval : ∀ v : O → K, ψ v = ∑ j : O, c j * v j := by
        intro v
        have hv : v = ∑ j : O, v j • Pi.single j (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hcomb : ∑ j : O, c j • (e j : E → K) = 0 := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hmem : f (1 ⊗ₜ[F] x) ∈ LinearMap.range f.toLinearMap := ⟨1 ⊗ₜ[F] x, rfl⟩
        have h0 : ψ (f (1 ⊗ₜ[F] x)) = 0 := hψ_ker hmem
        rw [hψ_eval] at h0
        simpa [hf_tmul] using h0
      have hli : LinearIndependent K (fun j : O => (e j : E → K)) := by
        have h1 : LinearIndependent K (fun φ : E →* K => (φ : E → K)) :=
          linearIndependent_monoidHom E K
        have hinj_m : Function.Injective (fun j : O => (e j).toMonoidHom) := by
          intro j₁ j₂ h
          apply e.injective
          ext x
          exact congrArg (fun m : E →* K => m x) h
        exact h1.comp (fun j : O => (e j).toMonoidHom) hinj_m
      have hc0 : ∀ j : O, c j = 0 := fun j =>
        (Fintype.linearIndependent_iff.mp hli c hcomb) j
      apply hψ_ne
      apply LinearMap.ext
      intro v
      rw [hψ_eval, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [hc0 j, zero_mul]
    have hinj : Function.Injective f.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj
    exact ⟨hinj, hsurj⟩
  let s : (K ⊗[F] E) ≃ₐ[K] (O → K) := AlgEquiv.ofBijective f hf_bijective
  have hs_tmul : ∀ (k : K) (x : E) (j : O), s (k ⊗ₜ[F] x) j = k * e j x := hf_tmul
  -- 6. Equivariance of s
  have hs_equiv : ∀ (g : K ≃ₐ[F] K) (z : K ⊗[F] E) (j l : O), g • j.val = l.val →
      s (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id F E) z) l = g (s z j) := by
    intro g z j l hgl
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hs_tmul, map_mul,
        he_equiv g j l hgl x]
      rfl
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add, Pi.add_apply, ih₁, ih₂]
  -- 7. Subgroup triviality equivalence
  have hH_iff : ∀ H : Subgroup (K ≃ₐ[F] K),
      (∀ g ∈ H, ∀ j : O, g • j.val = j.val) ↔
      ∀ g ∈ H, ∀ φ : E →ₐ[F] K, ∀ x, g (φ x) = φ x := by
    intro H
    constructor
    · intro hH g hg φ x
      let j := e.symm φ
      have hφ : e j = φ := e.apply_symm_apply φ
      rw [← hφ]
      exact (he_equiv g j j (hH g hg j) x).symm
    · intro hH g hg j
      rcases j with ⟨y, g₁, rfl⟩
      have h1 : e ⟨(g * g₁) • i, ⟨g * g₁, rfl⟩⟩ = e ⟨g₁ • i, ⟨g₁, rfl⟩⟩ := by
        ext x
        rw [he_apply (g * g₁) x, he_apply g₁ x]
        have h2 := hH g hg (e ⟨g₁ • i, ⟨g₁, rfl⟩⟩) x
        rw [he_apply g₁ x] at h2
        exact h2
      have h2 := e.injective h1
      have h3 := congrArg Subtype.val h2
      simpa [mul_smul] using h3
  -- 8. Galois descent of compatible point families p : O → (B →ₐ[F] K)
  have hdescent : ∀ (B : Type) [CommRing B] [Algebra F B] (p : O → (B →ₐ[F] K)),
      (∀ (g : K ≃ₐ[F] K) (j l : O), g • j.val = l.val → ∀ x, p l x = g (p j x)) ↔
      ∃! q : B →ₐ[F] E, ∀ j, p j = (e j).comp q := by
    intro B _ _ p
    constructor
    · intro hcomp
      let j₀ : O := ⟨i, ⟨1, one_smul _ _⟩⟩
      have he_j0 : ∀ y : E, e j₀ y = y.val := fun y => by
        have h1 : j₀ = ⟨(1 : K ≃ₐ[F] K) • i, ⟨1, rfl⟩⟩ := by ext; simp [j₀]
        rw [h1, he_apply 1 y]; rfl
      have hmemE : ∀ x : B, p j₀ x ∈ E := by
        intro x
        change p j₀ x ∈ fixedField (stab (F := F) (K := K) i)
        intro ⟨g, hg⟩
        exact (hcomp g j₀ j₀ hg x).symm
      let q : B →ₐ[F] E :=
        { toFun := fun x => ⟨p j₀ x, hmemE x⟩
          map_one' := Subtype.ext (map_one (p j₀))
          map_mul' := fun x y => Subtype.ext (map_mul (p j₀) x y)
          map_zero' := Subtype.ext (map_zero (p j₀))
          map_add' := fun x y => Subtype.ext (map_add (p j₀) x y)
          commutes' := fun r => Subtype.ext (AlgHom.commutes (p j₀) r) }
      refine ⟨q, ?_, ?_⟩
      · intro j
        rcases j with ⟨_, g, rfl⟩
        ext x
        simp only [AlgHom.comp_apply, he_apply g (q x)]
        exact hcomp g j₀ ⟨g • i, ⟨g, rfl⟩⟩ rfl x
      · intro q' hq'
        ext x
        have h1 := congrArg (fun f : B →ₐ[F] K => f x) (hq' j₀)
        simp only [AlgHom.comp_apply, he_j0] at h1
        exact h1.symm
    · rintro ⟨q, hq, _⟩ g j l hgl x
      rw [hq l, hq j, AlgHom.comp_apply, AlgHom.comp_apply]
      exact he_equiv g j l hgl (q x)
  exact ⟨hFD, hSep, hfix, hcard_O, e, s, he_apply, hs_tmul, hs_equiv, hH_iff, hdescent⟩

end Liuxiv.OrbitFieldSplitting
end
