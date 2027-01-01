import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.DenseSpan

set_option maxHeartbeats 400000 in
theorem CPR.dense (A : Type) [Group A] (Z V : Submodule ℂ (A → ℂ)) (h : A → ℂ)
    (hh : h ∈ Z) (hV : V ≤ Z) [FiniteDimensional ℂ V]
    (hs : ∀ g∈Z, ∀ a : A, (fun x => g (x*a)) ∈ Z)
    (hir : ∀ g∈Z, g ≠ 0 → Submodule.span ℂ (Set.range fun a : A => fun x : A => g (x*a)) = Z)
    (hne : h ≠ 0) (D : Subgroup A) (hD : ∀ a∈D, (fun x => h (x*a)) = h)
    (U : Submodule ℂ (A → ℂ)) [FiniteDimensional ℂ U]
    (hu : ∀ g∈Z, (∀ a∈D, (fun x => g (x*a)) = g) → g∈U) :
    ∃ (m : ℕ) (b : Fin m → A) (z : A → Fin m → ℂ), ∀ i x : A, ∀ g∈V,
      (∑ j, z i j * g (x*b j)) = g i * h x := by
  classical
  let ρ : A →* Module.End ℂ Z :=
    { toFun := fun a =>
        { toFun := fun g => ⟨fun x => g.val (x*a), hs g.val g.property a⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext g x; change g.val (x*1) = g.val x; rw [mul_one]
      map_mul' := by
        intro a b
        ext g x
        change g.val (x*(a*b)) = g.val (x*a*b)
        rw [mul_assoc] }
  let v : Z := ⟨h,hh⟩
  let U' := U.comap Z.subtype
  letI : FiniteDimensional ℂ U' :=
    Module.Finite.of_injective
      ((Z.subtype.comp U'.subtype).codRestrict U (fun x => x.property))
      (fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.val) he)))
  have he : ∀ e : Module.End ℂ Z, (∀ a w, ρ a (e w) = e (ρ a w)) → e v ∈ U' := by
    intro e he
    apply hu _ (e v).property
    intro a ha
    exact congrArg Subtype.val ((he a v).trans (congrArg e (Subtype.ext (hD a ha))))
  have hi : ∀ g : Z, g ≠ 0 → ∀ w : Z, w ∈ Submodule.span ℂ (Set.range fun a => ρ a g) := by
    intro g hg w
    suffices w.val ∈ (Submodule.span ℂ (Set.range fun a => ρ a g)).map Z.subtype by
      obtain ⟨u,hu,heu⟩ := this
      exact (show u = w from Subtype.ext heu) ▸ hu
    rw [Submodule.map_span, ← Set.range_comp]
    change w.val ∈ Submodule.span ℂ (Set.range fun a : A => fun x : A => g.val (x*a))
    rw [hir _ g.property (fun e => hg (Subtype.ext e))]
    exact w.property
  let j := Submodule.inclusion hV
  obtain ⟨m,b,hb⟩ := CPR.denseSpan ρ v (fun eq => hne (congrArg Subtype.val eq))
    U' he hi j (Submodule.inclusion_injective hV)
  let ev := fun i => (LinearMap.proj i : (A → ℂ) →ₗ[ℂ] ℂ).comp V.subtype
  choose z hz using fun i => hb (ev i)
  refine ⟨m,b,z,fun i x g hg => ?_⟩
  have eq := congrArg (fun u : Z => u.val x) (hz i ⟨g,hg⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply] at eq
  exact eq