import Mathlib

open Polynomial in
private theorem solveCoord {k : Type} [Field k] [IsAlgClosed k] {q : ℕ}
    (hq : 1 < q) (c : k) : ∃ t : k, t - t^q = c := by
  let P : k[X] := X^q - X + C c
  have hd : P.natDegree = q := by
    have h : (X^q - X : k[X]).natDegree = q := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
      simpa using hq
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt, h]
    rw [h, natDegree_C]
    omega
  have hn : P ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hn, hd]
    exact_mod_cast (show q ≠ 0 by omega))
  change P.eval t = 0 at ht
  simp only [P, eval_add, eval_sub, eval_pow, eval_X, eval_C] at ht
  exact ⟨t, by linear_combination -ht⟩

theorem Conjectures.LanglandsBridges.BridgeV1LangFixedModificationCosets : (by
  classical
  exact
    ∀ (M N k : Type) [Group M] [Group N] [Field k] [IsAlgClosed k]
      (D : Subgroup M) (K : Subgroup N) (j : M →* N) (F : N →* N)
      (σ : K →* K) (q : ℕ) (G : ℕ → Type) [∀ n, Group (G n)]
      (p : ∀ n, G (n+1) →* G n) (r : ∀ n, K →* G n) (φ : ∀ n, G n →* G n)
      (d : ℕ → ℕ) (e : ∀ n, (p n).ker ≃* Multiplicative (Fin (d n) → k)),
    let fixed := {a : N ⧸ K | ∃ x : N, (x : N ⧸ K) = a ∧ (F x : N ⧸ K) = a}
    Function.Injective j →
    (∀ y, F y = y ↔ ∃ x, j x = y) →
    (∀ x, x ∈ D ↔ j x ∈ K) →
    (∀ x : K, (σ x).val = F x.val) →
    1 < q →
    (∀ n, Function.Surjective (p n)) →
    (∀ n x, p n (r (n+1) x) = r n x) →
    (∀ n x, p n (φ (n+1) x) = φ n (p n x)) →
    (∀ n x, r n (σ x) = φ n (r n x)) →
    (∀ x : ∀ n, G n, (∀ n, p n (x (n+1)) = x n) → ∃! a : K, ∀ n, r n a = x n) →
    (∀ n (x y : (p n).ker), φ (n+1) x.val = y.val →
      ∀ i, (e n y).toAdd i = ((e n x).toAdd i)^q) →
    (∀ b : G 0, ∃ x, x * (φ 0 x)⁻¹ = b) →
    (∀ b : K, ∀ a : G 0, a * (φ 0 a)⁻¹ = r 0 b →
      ∃ x : K, r 0 x = a ∧ x * (σ x)⁻¹ = b) ∧
    (∀ y : N, y⁻¹ * F y ∈ K →
      ∃ x : M, ∃ k₀ ∈ K, j x = y * k₀ ∧
        (∀ z : M, (j z : N ⧸ K) = (y : N ⧸ K) ↔ x⁻¹ * z ∈ D)) ∧
    ∃ E : (M ⧸ D) ≃ ↥fixed,
      (∀ x : M, (E (x : M ⧸ D)).val = (j x : N ⧸ K)) ∧
      (∀ (x : M) (a : M ⧸ D), (E (x • a)).val = j x • (E a).val) ∧
      ∀ T : Finset ↥fixed, ∃ R : Finset (M ⧸ D),
        (∀ a, a ∈ R ↔ E a ∈ T) ∧
        ∀ (V : Type) [AddCommMonoid V] (f : ↥fixed → V),
          ∑ a ∈ R, f (E a) = ∑ t ∈ T, f t) := by
  classical
  intro M N k _ _ _ _ D K j F σ q G _ p r φ d e fixed _ hF hD hσ hq hp hr hφ hs hlim he h0
  have liftLang : ∀ b : K, ∀ a : G 0, a * (φ 0 a)⁻¹ = r 0 b →
      ∃ x : K, r 0 x = a ∧ x * (σ x)⁻¹ = b := by
    intro b a ha
    let S := fun n => {x : G n // x * (φ n x)⁻¹ = r n b}
    have step : ∀ n, ∀ x : S n, ∃ z : S (n+1), p n z.val = x.val := by
      intro n x
      obtain ⟨y, hy⟩ := hp n x.val
      let u : (p n).ker := ⟨y⁻¹ * r (n+1) b * φ (n+1) y, by
        change p n (y⁻¹ * r (n+1) b * φ (n+1) y) = 1
        rw [map_mul, map_mul, map_inv, hr, hφ, hy]
        exact (congrArg (fun z => x.val⁻¹ * z * φ n x.val) x.property.symm).trans
          (by group)⟩
      choose t ht using fun i => solveCoord hq ((e n u).toAdd i)
      let v := (e n).symm (Multiplicative.ofAdd t)
      let w : (p n).ker := ⟨φ (n+1) v.val, by
        change p n (φ (n+1) v.val) = 1
        rw [hφ, show p n v.val = 1 from v.property, map_one]⟩
      have hv : v * w⁻¹ = u := by
        apply (e n).injective
        rw [map_mul, map_inv]
        apply Multiplicative.toAdd.injective
        funext i
        change (e n v).toAdd i + -(e n w).toAdd i = _
        rw [he n v w rfl i, ← sub_eq_add_neg]
        rw [show e n v = Multiplicative.ofAdd t from (e n).apply_symm_apply _]
        exact ht i
      have hv' : v.val * (φ (n+1) v.val)⁻¹ = y⁻¹ * r (n+1) b * φ (n+1) y :=
        congrArg Subtype.val hv
      refine ⟨⟨y * v.val, ?_⟩, ?_⟩
      · rw [map_mul, mul_inv_rev, ← mul_assoc, mul_assoc y, hv']
        group
      · rw [map_mul, show p n v.val = 1 from v.property, mul_one, hy]
    let seq : ∀ n, S n := Nat.rec (motive := S) ⟨a, ha⟩ (fun n x => (step n x).choose)
    obtain ⟨x, hx, _⟩ := hlim (fun n => (seq n).val)
      (fun n => (step n (seq n)).choose_spec)
    refine ⟨x, hx 0, ?_⟩
    obtain ⟨_, _, uniq⟩ := hlim (fun n => r n b) (fun n => hr n b)
    refine (uniq (x * (σ x)⁻¹) ?_).trans (uniq b (fun _ => rfl)).symm
    intro n
    rw [map_mul, map_inv, hs, hx]
    exact (seq n).property
  have cos : ∀ x z : M, (j x : N ⧸ K) = (j z : N ⧸ K) ↔ x⁻¹ * z ∈ D := by
    intro x z
    rw [QuotientGroup.eq, hD, map_mul, map_inv]
  have descend : ∀ y : N, y⁻¹ * F y ∈ K →
      ∃ x : M, ∃ k₀ ∈ K, j x = y * k₀ ∧
        (∀ z : M, (j z : N ⧸ K) = (y : N ⧸ K) ↔ x⁻¹ * z ∈ D) := by
    intro y hy
    let b : K := ⟨y⁻¹ * F y, hy⟩
    obtain ⟨a, ha⟩ := h0 (r 0 b)
    obtain ⟨v, _, hv⟩ := liftLang b a ha
    have hv' : v.val * (σ v).val⁻¹ = y⁻¹ * F y := congrArg Subtype.val hv
    have hf : F (y * v.val) = y * v.val := by
      rw [map_mul, ← hσ, show F y = y * (v.val * (σ v).val⁻¹) by rw [hv', mul_inv_cancel_left]]
      group
    obtain ⟨x, hx⟩ := (hF _).mp hf
    have hc : (y : N ⧸ K) = (j x : N ⧸ K) := by
      rw [QuotientGroup.eq, hx, inv_mul_cancel_left]
      exact v.property
    refine ⟨x, v.val, v.property, hx, fun z => ?_⟩
    rw [hc, eq_comm, cos]
  refine ⟨liftLang, descend, ?_⟩
  let f : M ⧸ D → ↥fixed := fun a =>
    ⟨(j (Quotient.out a) : N ⧸ K), j (Quotient.out a), rfl, by
      rw [(hF _).mpr ⟨Quotient.out a, rfl⟩]⟩
  have rep : ∀ x : M, (f (x : M ⧸ D)).val = (j x : N ⧸ K) := by
    intro x
    apply (cos (Quotient.out (x : M ⧸ D)) x).mpr
    exact QuotientGroup.eq.mp (Quotient.out_eq (x : M ⧸ D))
  have inj : Function.Injective f := by
    intro a b hab
    exact (Quotient.out_eq a).symm.trans ((QuotientGroup.eq.mpr
      ((cos (Quotient.out a) (Quotient.out b)).mp (congrArg Subtype.val hab))).trans
      (Quotient.out_eq b))
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨y, hy, hfy⟩ := a.property
    obtain ⟨x, _, _, _, hz⟩ := descend y (QuotientGroup.eq.mp (hy.trans hfy.symm))
    refine ⟨(x : M ⧸ D), Subtype.ext ?_⟩
    rw [rep, ← hy, hz, inv_mul_cancel]
    exact D.one_mem
  let E := Equiv.ofBijective f ⟨inj, sur⟩
  refine ⟨E, rep, ?_, ?_⟩
  · intro x a
    obtain ⟨z, rfl⟩ := Quotient.exists_rep a
    change (f ((x * z : M) : M ⧸ D)).val = j x • (f (z : M ⧸ D)).val
    rw [rep, rep, map_mul]
    rfl
  · intro T
    let R := T.image E.symm
    have mem : ∀ a, a ∈ R ↔ E a ∈ T := by
      intro a
      constructor
      · intro h
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
        simpa using ht
      · intro h
        exact Finset.mem_image.mpr ⟨E a, h, E.symm_apply_apply a⟩
    refine ⟨R, mem, ?_⟩
    intro V _ g
    refine Finset.sum_bij (fun a _ => E a) (fun a h => (mem a).mp h)
      (fun _ _ _ _ h => E.injective h) ?_ (fun _ _ => rfl)
    intro t ht
    exact ⟨E.symm t, (mem _).mpr (by simpa using ht), E.apply_symm_apply t⟩
