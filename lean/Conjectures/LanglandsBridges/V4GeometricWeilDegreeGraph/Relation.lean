import Mathlib

set_option maxHeartbeats 400000 in
theorem DG.relation : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := Nat.card k
    let size := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) =>
      T.comap (algebraMap F L) = v.val
    let stable := fun (L : Type) [Field L] [Algebra F L]
      (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      (∀ x : L, s x ∈ T ↔ x ∈ T)
    let geom := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      stable L T s ∧ ∀ x ∈ T, T.valuation ((s x) ^ size v - x) < 1
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let isConstElt := fun x : E => ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x
    let deg := fun (s : G) (n : ℕ) =>
      ∀ x : E, isConstElt x → (s x) ^ (q ^ n) = x
    let isLift := fun (v : P) (s : G) =>
      ∃ T : ValuationSubring E, above E v T ∧ geom E v T s
    let S := separableClosure F E
    let A := S ≃ₐ[F] S
    let res := AlgEquiv.restrictNormalHom (F := F) (K₁ := E) S
    let geomKer := {g : G | ∀ x, isConstElt x → g x = x}
    let weil := {g : G | ∃ j, deg g j ∨ deg g⁻¹ j}
    ∃ R : G → ℤ → Prop,
      R 1 0 ∧
      (∀ s t : G, ∀ u v : ℤ, R s u → R t v → R (s*t) (u+v)) ∧
      (∀ s : G, ∀ u : ℤ, R s u → R s⁻¹ (-u)) ∧
      (∀ s : G, ∀ n : ℕ, R s n ↔ deg s n)) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G c deg isLift S A res geomKer weil
  have cancel (m : ℕ) (x y : E) (h : x^(q^m) = y^(q^m)) : x = y := by
    let _ := Fintype.ofFinite k
    let p := ringChar k
    have hp : p = ringChar (AlgebraicClosure F) := by
      dsimp [p]
      rw [←Algebra.ringChar_eq F (AlgebraicClosure F),←Algebra.ringChar_eq (RatFunc k) F,
        ←Algebra.ringChar_eq k (RatFunc k)]
    haveI : CharP E p := hp.symm ▸ ringChar.charP _
    obtain ⟨d,hd,hc⟩ := FiniteField.card k p
    haveI : Fact p.Prime := ⟨hd⟩
    rw [show q = p^d.val from (Nat.card_eq_fintype_card.trans hc),←pow_mul] at h
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (pow_ne_zero (d.val*m) hd.ne_zero)).mp
    rw [sub_pow_char_pow,h,sub_self]
  let R := fun s : G => fun z : ℤ => ∃ a b : ℕ, z = (a : ℤ) - b ∧
    ∀ x, c x → (s x)^(q^a) = x^(q^b)
  refine ⟨R,⟨0,0,by simp,fun _ _ => rfl⟩,?_,?_,?_⟩
  · rintro s t u v ⟨a,b,hu,hs⟩ ⟨d,e,hv,ht⟩
    refine ⟨d+a,b+e,by omega,?_⟩
    intro x hx
    change (s (t x)) ^ (q^(d+a)) = _
    rw [pow_add,pow_mul,← map_pow,ht x hx,map_pow,← pow_mul,mul_comm (q^e),pow_mul,hs x hx,
      ← pow_mul,← pow_add]
  · rintro s u ⟨a,b,hu,hs⟩
    refine ⟨b,a,by omega,?_⟩
    intro x hx
    rw [← map_pow, ← hs x hx, ← map_pow]
    exact s.symm_apply_apply _
  · intro s n
    constructor
    · rintro ⟨a,b,he,h⟩ x hx
      apply cancel b
      rw [← pow_mul, ← pow_add,show n + b = a by omega,h _ hx]
    · intro h
      exact ⟨n,0,by simp,fun x hx => by rw [pow_zero,pow_one];exact h x hx⟩
