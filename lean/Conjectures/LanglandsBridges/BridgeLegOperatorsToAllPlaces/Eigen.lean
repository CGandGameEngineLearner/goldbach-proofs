import Mathlib

import Conjectures.LanglandsBridges.CuspidalExcursionCharacterAndMatchingWeilLabel
namespace GTable

variable {k R Z V J Γ : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem common [TopologicalSpace Γ] [TopologicalSpace k] (τ : Γ → R)
    (A : J → Module.End k Z) (T : J → Module.End k V) (S : R →ₐ[k] Module.End k V)
    (irr : ∀ B : Submodule k Z, (∀ i z, z ∈ B → A i z ∈ B) → B = ⊥ ∨ B = ⊤)
    (he : ∃ e : Z →ₗ[k] V, e ≠ 0 ∧ ∀ i z, e (A i z) = T i (e z))
    (comm : ∀ r i, Commute (S r) (T i)) (E : Subfield k)
    (cont : ∀ (v : V) (d : Module.Dual k V), Continuous (fun γ => d (S (τ γ) v)) ∧
      ∃ L : IntermediateField E k, FiniteDimensional E L ∧ ∀ γ, d (S (τ γ) v) ∈ L) :
    ∃ (χ : R →ₐ[k] k) (e : Z →ₗ[k] V),
      e ≠ 0 ∧ Function.Injective e ∧ (∀ i z, e (A i z) = T i (e z)) ∧
      (∀ r z, S r (e z) = χ r • e z) ∧
      (∀ i r, T i = S r → ∀ z, A i z = χ r • z) ∧
      Continuous (fun γ => χ (τ γ)) ∧
      ∃ L : IntermediateField E k, FiniteDimensional E L ∧ ∀ γ, χ (τ γ) ∈ L := by
  let W : Submodule k (Z →ₗ[k] V) := Submodule.ofLinearComb
    {e | ∀ i z, e (A i z) = T i (e z)}
    ⟨0,fun _ _ => (map_zero _).symm⟩ (by
      intro e hl f hf a b i z
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,hl i z,hf i z,
        LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,map_smul])
  have wn : W ≠ ⊥ := by
    obtain ⟨e,ne,hw⟩ := he
    intro h
    have eW : e ∈ W := hw
    rw [h,Submodule.mem_bot] at eW
    exact ne eW
  let D : R →ₐ[k] Module.End k (Z →ₗ[k] V) := {
    toFun := fun r => LinearMap.compRight k (S r)
    map_zero' := by rw [map_zero];rfl
    map_one' := by rw [map_one];rfl
    map_add' := fun a b => by rw [map_add];rfl
    map_mul' := fun a b => by rw [map_mul];rfl
    commutes' := fun a => by rw [S.commutes];rfl }
  have sw : ∀ r x, x ∈ W → D r x ∈ W := by
    intro r e hw i z
    change S r (e (A i z)) = T i (S r (e z))
    rw [hw i z,← mul_apply_eq_comp,(comm r i).eq,mul_apply_eq_comp]
  obtain ⟨χ,e,ne,hi,heig⟩ := ExcLabel.common D W wn sw
  have inj : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    apply Or.resolve_right (irr (LinearMap.ker e) ?_) (fun h => ne (LinearMap.ker_eq_top.mp h))
    intro i z hz
    rw [LinearMap.mem_ker,hi i z,LinearMap.mem_ker.mp hz,map_zero]
  have eig (r : R) (z : Z) : S r (e z) = χ r • e z :=
    LinearMap.congr_fun (heig r) z
  have test (i : J) (r : R) (h : T i = S r) (z : Z) : A i z = χ r • z := by
    apply inj
    rw [hi i z,h,eig,map_smul]
  refine ⟨χ,e,ne,inj,hi,eig,test,?_⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (show ⇑e ≠ ⇑(0 : Z →ₗ[k] V) from
    fun h => ne (LinearMap.ext (congrFun h)))
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one k (show e z ≠ 0 from hz)
  have eq (γ : Γ) : d (S (τ γ) (e z)) = χ (τ γ) := by
    rw [eig,map_smul,hd,smul_eq_mul,mul_one]
  simpa only [eq] using cont (e z) d

end GTable
namespace GTable

theorem realize {k Γ J : Type} [Field k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group J] {n : ℕ}
    (r : J →* Matrix (Fin n) (Fin n) k) (E : Subfield k) [Algebra.IsAlgebraic E k]
    (τ : Γ → k) (σ : Γ →* J) (hr : Function.Injective r)
    (hτ : Continuous τ)
    (he : ∃ L : IntermediateField E k, FiniteDimensional E L ∧ ∀ γ, τ γ ∈ L)
    (hrd : ExcLabel.red n (ExcLabel.alg J n r (Set.range σ)))
    (ht : ∀ γ η, (r (σ γ) * r (σ η)).trace = τ (γ*η)) :
    Continuous (fun γ => r (σ γ)) ∧
      ∃ L : IntermediateField E k, FiniteDimensional E L ∧ ∀ γ i j, r (σ γ) i j ∈ L := by
  let F := {L : Subfield k | ∃ B : IntermediateField E k, FiniteDimensional E B ∧ B.toSubfield = L}
  have hc : ∀ x : k, ∃ L ∈ F, x ∈ L := by
    intro x
    let B : IntermediateField E k := IntermediateField.adjoin E {x}
    have hb : FiniteDimensional E B := IntermediateField.finiteDimensional_adjoin
      (fun y _ => Algebra.IsIntegral.isIntegral y)
    exact ⟨B.toSubfield,⟨B,hb,rfl⟩,IntermediateField.mem_adjoin_simple_self E x⟩
  have hd : ∀ L ∈ F, ∀ M ∈ F, ∃ K ∈ F, L ≤ K ∧ M ≤ K := by
    rintro _ ⟨B,hb,rfl⟩ _ ⟨D,hd,rfl⟩
    have hb' : B ≤ B ⊔ D := le_sup_left
    have hd' : D ≤ B ⊔ D := le_sup_right
    exact ⟨(B ⊔ D).toSubfield,⟨B ⊔ D,IntermediateField.finiteDimensional_sup B D,rfl⟩,
      fun _ hx => hb' hx,fun _ hx => hd' hx⟩
  let : TopologicalSpace J := TopologicalSpace.induced r inferInstance
  have emb : Topology.IsEmbedding r := Topology.IsEmbedding.induced hr
  obtain ⟨B,hb,htb⟩ := he
  obtain ⟨c,L,⟨D,hd,rfl⟩,_,hdσ⟩ := ExcLabel.realize n r F B.toSubfield τ σ emb hτ
    htb ⟨B,hb,rfl⟩ hc hd hrd ht
  exact ⟨emb.continuous.comp c,D,hd,hdσ⟩

end GTable
