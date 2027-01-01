import Mathlib

private def bd {A B : Type} [CommRing B] {n : ℕ} (f : (Fin n → A) → B)
    (x : Fin (n+1) → A) : B :=
  ∑ j : Fin (n+1), (-1 : B)^j.val * f (x ∘ j.succAbove)

private theorem bd_cons {A B : Type} [CommRing B] {n : ℕ}
    (f : (Fin (n+1) → A) → B) (a : A) (x : Fin (n+1) → A) :
    bd f (Fin.cons a x) = f x - bd (fun y : Fin n → A => f (Fin.cons a y)) x := by
  have h (j : Fin (n+1)) : (Fin.cons a x : Fin (n+2) → A) ∘ j.succ.succAbove =
      Fin.cons a (x ∘ j.succAbove) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have hi : j.succ.succAbove i.succ = (j.succAbove i).succ := by
        have he : i.succ.castSucc < j.succ ↔ i.castSucc < j := by
          change i.val + 1 < j.val + 1 ↔ i.val < j.val
          omega
        unfold Fin.succAbove
        simp only [he]
        split <;> rfl
      simp only [Function.comp_apply, hi, Fin.cons_succ]
  have hz : (Fin.cons a x : Fin (n+2) → A) ∘ (0 : Fin (n+2)).succAbove = x := by
    funext i; simp
  unfold bd
  rw [Fin.sum_univ_succ, hz, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp [h, pow_succ]

private theorem bd_sq {A B : Type} [CommRing B] {n : ℕ}
    (f : (Fin n → A) → B) (x : Fin (n+2) → A) : bd (bd f) x = 0 := by
  induction n with
  | zero =>
    have hc (y : Fin 1 → A) : bd f y = f Fin.elim0 := by
      have e : y ∘ (0 : Fin 1).succAbove = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [bd, Fin.sum_univ_succ, e]
      simp
    rw [bd, Fin.sum_univ_two, hc, hc]
    simp
  | succ n ih =>
    let y : Fin (n+2) → A := fun i => x i.succ
    have e : x = Fin.cons (x 0) y := by funext i; cases i using Fin.cases <;> simp [y]
    rw [e, bd_cons]
    have he : (fun z : Fin (n+1) → A => bd f (Fin.cons (x 0) z)) =
        fun z => f z - bd (fun w : Fin n → A => f (Fin.cons (x 0) w)) z :=
      funext (bd_cons f (x 0))
    rw [he]
    have hs (g k : (Fin (n+1) → A) → B) : bd (fun z => g z - k z) y = bd g y - bd k y := by
      simp only [bd, mul_sub, Finset.sum_sub_distrib]
    rw [hs, ih, sub_zero, sub_self]

theorem Conjectures.LanglandsBridges.V3TraceDeepLevelBarContraction : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Finite R] [CharP R p]
      (J : Ideal R) (N : ℕ) (G : Type) [Group G] (d : ℕ)
      (D : G →* Matrix (Fin d) (Fin d) R),
      J ^ N = ⊥ → Function.Injective D →
      (∀ g i j, (D g - 1) i j ∈ J) →
      Finite G ∧ IsPGroup p G ∧ (∀ m : ℕ, N ≤ p ^ m → ∀ g : G, g ^ (p ^ m) = 1) ∧
      ∀ (H : Subgroup G) (Λ : Type) [CommRing Λ], IsUnit (p : Λ) →
      IsUnit (Nat.card H : Λ) ∧
      ∀ [Fintype H] (u : Λ) (_ : (Nat.card H : Λ) * u = 1),
        let C := fun n : ℕ => (Fin (n+1) → H) → Λ
        let inv := fun n (f : C n) => ∀ (g : H) x, f (fun i => g * x i) = f x
        let δ := fun n (f : C n) (x : Fin (n+2) → H) =>
          ∑ j : Fin (n+2), (-1 : Λ) ^ j.val * f (x ∘ j.succAbove)
        let s := fun n (f : C (n+1)) (x : Fin (n+1) → H) =>
          u * ∑ g : H, f (Fin.cons g x)
        (∀ f : C 0, inv 0 f ↔ ∃! a : Λ, ∀ x, f x = a) ∧
        (∀ n (f : C n), inv n f → inv (n+1) (δ n f) ∧ δ (n+1) (δ n f) = 0) ∧
        (∀ n (f : C (n+1)), inv (n+1) f →
          inv n (s n f) ∧ δ n (s n f) + s (n+1) (δ (n+1) f) = f) ∧
        ∀ (Λ' : Type) [CommRing Λ'] (φ : Λ →+* Λ') n (f : C (n+1)),
          ∀ x : Fin (n+1) → H, φ (s n f x) = φ u * ∑ g : H, φ (f (Fin.cons g x))) := by
  classical
  intro p hp R _ _ _ J N G _ d D hJ hD hmem
  let _ : Finite G := Finite.of_injective D hD
  have bound (m : ℕ) (hm : N ≤ p^m) (g : G) : g^(p^m) = 1 := by
    apply hD
    rw [map_pow, map_one]
    cases d with
    | zero => ext i; exact Fin.elim0 i
    | succ d =>
      let M := D g - 1
      have hpow (k : ℕ) (i j : Fin (d+1)) : (M^k) i j ∈ J^k := by
        induction k generalizing i j with
        | zero => simp
        | succ k ih =>
          rw [pow_succ M, Matrix.mul_apply, pow_succ J]
          exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih i l) (hmem g l j)
      have hz : M^(p^m) = 0 := by
        ext i j
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
        have h := hpow (p^m) i j
        have hj0 : J^N = 0 := hJ
        rw [hk, pow_add J, hj0, zero_mul] at h
        rw [hk]
        exact h
      have he : M + 1 = D g := sub_add_cancel _ _
      have hf : (M + 1)^(p^m) = M^(p^m) + 1^(p^m) := by
        apply add_pow_char_pow_of_commute
        exact Commute.one_right M
      rw [← he, hf, hz, one_pow, zero_add]
  have pg : IsPGroup p G := fun g => ⟨N, bound N (by
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.out.two_le N)) g⟩
  refine ⟨inferInstance, pg, bound, ?_⟩
  intro H Λ _ hu
  have ph : IsPGroup p H := by
    intro g
    obtain ⟨m, hm⟩ := pg g.val
    exact ⟨m, Subtype.ext (by simpa using hm)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp ph
  refine ⟨by rw [hk, Nat.cast_pow]; exact hu.pow k, ?_⟩
  intro inst u h C inv δ s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      refine ⟨f (fun _ => 1), ?_, fun b hb => (hb (fun _ => 1)).symm⟩
      intro x
      have e : (fun i : Fin 1 => x 0 * (1 : H)) = x := by
        funext i; rw [mul_one, Subsingleton.elim i 0]
      exact (congrArg f e).symm.trans (hf (x 0) (fun _ => 1))
    · rintro ⟨a, ha, _⟩ g x
      exact (ha _).trans (ha _).symm
  · intro n f hf
    refine ⟨?_, funext (bd_sq f)⟩
    intro g x
    unfold δ
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((-1 : Λ)^j.val * ·) (hf g (x ∘ j.succAbove))
  · intro n f hf
    constructor
    · intro a x
      unfold s
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ ?_
      intro g
      refine Eq.trans (congrArg f ?_) (hf a (Fin.cons (a⁻¹ * g) x))
      funext i
      cases i using Fin.cases <;> simp
    · funext x
      let F := fun g : H => fun y : Fin (n+1) → H => f (Fin.cons g y)
      have hd : δ n (s n f) x = u * ∑ g : H, bd (F g) x := by
        simp only [δ, s, bd, F, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro j _
        ring
      change δ n (s n f) x + u * ∑ g : H, bd f (Fin.cons g x) = f x
      rw [hd]
      simp only [bd_cons, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, F]
      rw [Nat.card_eq_fintype_card] at h
      linear_combination f x * h
  · intro Λ' _ φ n f x
    simp only [s, map_mul, map_sum]
