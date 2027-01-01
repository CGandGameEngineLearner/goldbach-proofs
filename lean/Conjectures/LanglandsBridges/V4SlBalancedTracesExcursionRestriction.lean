import Conjectures.LanglandsBridges.V4SlBalancedTracesExcursionRestriction.Restrict
import Conjectures.LanglandsBridges.V4SlBalancedTracesExcursionRestriction.Ratio
import Conjectures.LanglandsBridges.V4SlBalancedTracesExcursionRestriction.Forward
import Conjectures.LanglandsBridges.V4SlBalancedTracesExcursionRestriction.Backward

theorem Conjectures.LanglandsBridges.V4SlBalancedTracesExcursionRestriction : (by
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
    (∀ a b, good a → good b → (same a b ↔ (∀ w, balanced w → test a w = test b w))) ∧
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
  intro k I A U V _ _ _ _ _ _ _ _ _ _ n M X wt balanced ev test good same hn
  have eqv (a b : I → Mˣ) (ha : good a) (hb : good b) :
      same a b ↔ (∀ w, balanced w → test a w = test b w) := by
    constructor
    · rintro ⟨P,z,hz,h⟩
      obtain ⟨χ,hχ⟩ := BR.lift z hz
      apply BR.forward wt χ P (ev a) (ev b)
      intro i
      unfold ev wt
      rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,hχ]
      exact h i
    · intro ht
      obtain ⟨χ,hχ⟩ := BR.ratio n hn wt BR.exponent
        (fun g => (ev a g).val.trace) (fun g => (ev b g).val.trace) ht
      obtain ⟨P,hP⟩ := BR.backward (χ.comp wt) (ev a) (ev b) ha.2 hb.2 hχ
      refine ⟨P,fun i => χ (wt (FreeGroup.of i)),fun i => ?_,fun i => ?_⟩
      · rw [← map_pow,BR.exponent,map_one]
      · have h := hP (FreeGroup.of i)
        unfold ev at h
        rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of] at h
        exact h
  exact ⟨eqv, BR.restrict k I A U V n hn eqv⟩
