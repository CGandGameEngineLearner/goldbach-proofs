import Conjectures.LanglandsBridges.V4SlBalancedTracesExcursionRestriction.Support

theorem BR.restrict : (by
  classical
  exact
    ∀ (k I A U V : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [CommRing A] [Algebra k A] [FiniteDimensional k A]
      [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] (n : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    let X := A →ₐ[k] k
    let wt : FreeGroup I →* Multiplicative (I →₀ ZMod n) :=
      FreeGroup.lift (fun i : I => Multiplicative.ofAdd (Finsupp.single i (1 : ZMod n)))
    let balanced := fun w : List (FreeGroup I) => (w.map (fun g => wt g)).prod = 1
    let ev := fun a : I → Mˣ => (FreeGroup.lift a : FreeGroup I →* Mˣ)
    let test := fun (a : I → Mˣ) (w : List (FreeGroup I)) =>
      (w.map (fun g => (ev a g).val.trace)).prod
    let good := fun a : I → Mˣ =>
      let stable := fun D : Submodule k (Fin n → k) => ∀ g x, x ∈ D → (ev a g).val.mulVec x ∈ D
      (∀ i, (a i).val.det = 1) ∧ ∀ D, stable D → ∃ D', stable D' ∧ IsCompl D D'
    let same := fun a b : I → Mˣ => ∃ (P : Mˣ) (z : I → kˣ),
      (∀ i, z i ^ n = 1) ∧ ∀ i, P.val * (a i).val = (z i : k) • ((b i).val * P.val)
    2 ≤ n →
    (∀ a b, good a → good b → (same a b ↔ (∀ w, balanced w → test a w = test b w))) →
    ∀ (a : I → Mˣ) (b : X → I → Mˣ) (T : List (FreeGroup I) → A)
      (S : List (FreeGroup I) → Module.End k U) (R : A →ₐ[k] Module.End k V)
      (res : U →ₗ[k] V) (f : U),
      good a → (∀ χ, good (b χ)) → (∀ χ η, same (b χ) (b η) → χ = η) →
      (∀ w, balanced w → ∀ χ : X, χ (T w) = test (b χ) w) →
      (∀ w, balanced w → ∀ x, res (S w x) = R (T w) (res x)) →
      (∀ w, balanced w → ∃ m : ℕ, 0 < m ∧
        ((S w - test a w • (1 : Module.End k U)) ^ m) f = 0) → res f ≠ 0 →
      ∃ χ : X, same a (b χ) ∧ (∀ η : X, same a (b η) → η = χ) ∧
        ∀ t : A, ((R t - χ t • (1 : Module.End k V)) ^ Module.finrank k A) (res f) = 0) := by
  classical
  intro k I A U V _ _ _ _ _ _ _ _ _ _ n M X wt balanced ev test good same hn eqv a b T S R res f ha hb hinj ht hs hf hres
  let Y := {w : List (FreeGroup I) // balanced w}
  let t := fun w : Y => T w.val
  let c := fun w : Y => test a w.val
  have hnil (w : Y) : ∃ m : ℕ, 0 < m ∧ ((R (t w) - c w • (1 : Module.End k V)) ^ m) (res f) = 0 := by
    obtain ⟨m,hm,h⟩ := hf _ w.property
    refine ⟨m,hm,?_⟩
    have hh (p : ℕ) : ((R (t w) - c w • (1 : Module.End k V)) ^ p) (res f) =
        res (((S w.val - c w • (1 : Module.End k U)) ^ p) f) := by
      induction p with
      | zero => rw [pow_zero,pow_zero];rfl
      | succ j ih =>
        rw [pow_succ',pow_succ' _ j,mul_apply_eq_comp,mul_apply_eq_comp,ih]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,map_sub,map_smul,hs _ w.property,t]
    rw [hh]
    unfold c
    rw [h,map_zero]
  have match' (χ : X) : same a (b χ) ↔ ∀ y, χ (t y) = c y := by
    rw [eqv _ _ ha (hb χ)]
    exact ⟨fun h y => (ht _ y.property χ).trans (h _ y.property).symm,
      fun h w hw => (h ⟨w,hw⟩).symm.trans (ht _ hw χ)⟩
  obtain ⟨χ,hχ,_⟩ := AR.support t c R (res f) hnil 1 (by rw [map_one]; exact hres)
  have uniq (η : X) (hη : ∀ y, η (t y) = c y) : η = χ := by
    apply hinj
    apply (eqv _ _ (hb η) (hb χ)).mpr
    intro w hw
    exact ((ht _ hw η).symm.trans (hη ⟨w,hw⟩)).trans ((hχ ⟨w,hw⟩).symm.trans (ht _ hw χ))
  refine ⟨χ,(match' χ).mpr hχ,fun η hη => uniq η ((match' η).mp hη),?_⟩
  obtain ⟨e,he⟩ := AR.idem χ
  have hfix := AR.restore t c R (res f) hnil e (AR.primary he).1 (by
    intro η hη; rw [(AR.primary he).2.1, if_pos (uniq η hη)])
  have hact := (AR.act R χ e he (res f)).2
  rwa [hfix] at hact
