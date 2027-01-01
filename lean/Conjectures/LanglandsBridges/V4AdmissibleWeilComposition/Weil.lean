import Mathlib

theorem AC.weilGroup (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    ∃ A : Subgroup Γ, (A : Set Γ) = W := by
  classical
  intro B Γ c W
  have hp : p.Prime := Fact.out
  haveI : CharP (RatFunc (ZMod p)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) _) p hp.ne_zero
  haveI : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) _) p hp.ne_zero
  haveI : CharP B p := CharP.of_ringHom_of_ne_zero (algebraMap F _) p hp.ne_zero
  let T := fun g : Γ => ∃ a b : ℕ, ∀ x, c x → (g x)^(p^a) = x^(p^b)
  have eq (g : Γ) : g ∈ W ↔ T g := by
    constructor
    · rintro ⟨d,h|h⟩
      · exact ⟨0,d,fun x hx => by simpa using h x hx⟩
      · refine ⟨d,0,fun x hx => ?_⟩
        rw [pow_zero,pow_one, ← map_pow, ← h x hx]
        exact g.apply_symm_apply x
    · rintro ⟨a,b,h⟩
      have cancel (i : ℕ) (x y : B) (e : x^(p^i) = y^(p^i)) : x = y := by
        apply sub_eq_zero.mp
        apply (pow_eq_zero_iff (pow_ne_zero i hp.ne_zero)).mp
        rw [sub_pow_char_pow,e,sub_self]
      rcases le_total a b with hle|hle
      · refine ⟨b-a,Or.inl (fun x hx => cancel a _ _ ?_)⟩
        rw [h x hx, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      · refine ⟨a-b,Or.inr (fun x hx => g.symm_apply_eq.mpr (cancel b _ _ ?_))⟩
        rw [map_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle, h x hx]
  refine ⟨{ carrier := W, one_mem' := ?_, mul_mem' := ?_, inv_mem' := ?_ },rfl⟩
  · intro g h hg hh
    obtain ⟨a,b,H⟩ := (eq g).mp hg
    obtain ⟨d,e,J⟩ := (eq h).mp hh
    refine (eq (g*h)).mpr ⟨d+a,b+e,?_⟩
    intro x hx
    change (g (h x)) ^ (p^(d+a)) = _
    rw [pow_add,pow_mul,← map_pow,J x hx,map_pow,← pow_mul,mul_comm (p^e),pow_mul,H x hx,
      ← pow_mul,← pow_add]
  · exact ⟨0,Or.inl (fun x _ => by rw [pow_zero,pow_one]; rfl)⟩
  · rintro g ⟨d,h|h⟩
    · exact ⟨d,Or.inr (by rw [inv_inv];exact h)⟩
    · exact ⟨d,Or.inl h⟩
