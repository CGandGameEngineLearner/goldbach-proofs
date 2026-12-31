import Conjectures.LanglandsBridges.Assembly.ChamberInputs
import Conjectures.LanglandsBridges.Assembly.OpenSection
import Conjectures.LanglandsBridges.Assembly.WeylFilter
namespace V1Assembly
set_option maxHeartbeats 3500000
theorem weylChamber : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      ∀ (D : Type) (δ : D → ↥Γ),
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) →

      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      ℓ ≠ 0 → (∀ v : V, v ≠ 0 → Submodule.span ℂ (Set.range (fun p => τ p v)) = ⊤) →
      ∀ (v : V), v ≠ 0 → (∀ p : ↥P, p.val ∈ L → h p = 1 ∧ τ p v = v) →
      ∀ (Z : Type) (z : Z → G) (ct : (G → ℂ) →ₗ[ℂ] (G → ℂ))
        (b : ℕ) (mu : Ω → Z → ℂ) (nu : Ω → Fin b → Z → ℂ),
      (∀ x f, sectionAt x f → ∀ a g, ℓ (f (z a * g)) = mu x a * ℓ (f g)) →
      (∀ x f, sectionAt x f → ∃ w : Fin b → G → ℂ,
        ct (fun g => ∑' i, ℓ (f ((δ i).val * g))) = (fun g => ℓ (f g)) + ∑ i, w i ∧
        ∀ i a g, w i (z a * g) = nu x i a * w i g) →
      (∀ i, ∃ (a : Z) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) →
      ∃ U : Set (Fin N → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
        ∃ ev' : U → O →ₐ[ℂ] ℂ,
        let sec := fun (x : U) (f : G → V) =>
          (∀ p : ↥P, ∀ a, f (p.val * a) = (ev' x (mon p) / pt (mon p)) • τ p (f a)) ∧
          ∀ a, ∀ k ∈ L, f (a*k) = f a
        (∀ x f, sec x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) ∧
        (∀ x f, sec x f → (∀ a, HasSum (fun i => ℓ (f ((δ i).val * a))) 0) → f = 0) ∧
        (∀ x, ∃ f, f 1 = v ∧ sec x f ∧ ∃ g, (∑' i, ℓ (f ((δ i).val * g))) ≠ 0) ∧
        (∀ (x : U) (j : Fin N), x.val j ≠ 0) ∧
        (∀ (x : U) (v : Fin N → ℤ) (a : ℂ),
          ev' x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j)) := by
  classical
  intro G V _ _ _ _ _ _ P L Γ τ ℓ N Ω O _ _ _ e ev pt h mon sectionAt D δ hsum
    ho hn h0 hev hℓ hir v nv lev Z z ct b mu nu hmu cell hexp
  let T : Z → Module.End ℂ (G → ℂ) := fun a =>
    { toFun := fun f g => f (z a * g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sep := separatedSummability G V P L Γ τ ℓ N Ω O e ev pt h D δ hsum ho hn h0 hev hℓ hir
    (G → ℂ) Z ct (fun _ f g => ℓ (f g)) T b mu nu
    (fun _ _ _ eq g => congrFun eq g) (fun x f hf a => funext (hmu x f hf a))
    (by
      intro x f hf a
      obtain ⟨w,hw,he⟩ := cell x f hf
      rw [hw,add_sub_cancel_left]
      exact weylFilter T b (nu x) w (fun i t => funext (he i t)) a) hexp
  obtain ⟨U,op,ne,sub,ev',sum,inj,rest⟩ := sep
  refine ⟨U,op,ne,sub,ev',sum,inj,?_,rest⟩
  intro x
  obtain ⟨f,atOne,hf⟩ := TraceRoute.flatSection P L τ v h e pt (ev' x) lev
  refine ⟨f,atOne,hf,?_⟩
  by_contra! hz
  have hf0 := inj x f hf fun g => (hz g) ▸ (sum x f hf g).hasSum
  exact nv (atOne.symm.trans (congrFun hf0 1))
#print axioms weylChamber
end V1Assembly
