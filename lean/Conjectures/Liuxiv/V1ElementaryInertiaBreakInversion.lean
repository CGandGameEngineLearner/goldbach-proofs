import Mathlib

theorem eib_count (p : ℕ) [Fact p.Prime] (n : ℕ) (W : Submodule (ZMod p) (Fin n → ZMod p))
    (pr : (Fin n → ZMod p) → Prop) [DecidablePred pr]
    (h : ∀ g, pr g ↔ ∀ a ∈ W, ∑ i, a i * g i = 0) :
    (Finset.univ.filter pr).card = p ^ (n - Module.finrank (ZMod p) W) := by
  classical
  let P : LinearMap.BilinForm (ZMod p) (Fin n → ZMod p) :=
    LinearMap.mk₂ (ZMod p) (fun a g => ∑ i, a i * g i)
      (fun a a' g => by simp [add_mul, Finset.sum_add_distrib])
      (fun c a g => by simp [Finset.mul_sum, mul_assoc])
      (fun a g g' => by simp [mul_add, Finset.sum_add_distrib])
      (fun c a g => by simp [Finset.mul_sum, mul_left_comm])
  have hP : ∀ a g, P a g = ∑ i, a i * g i := fun _ _ => rfl
  have hs : ∀ a g, P a g = P g a := fun a g => by
    rw [hP, hP]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hl : ∀ a, (∀ g, P a g = 0) → a = 0 := by
    intro a ha
    funext i
    have h1 := ha (Pi.single i 1)
    rw [hP, Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro h2; exact absurd (Finset.mem_univ i) h2
  have hnd : P.Nondegenerate := ⟨hl, fun y hy => hl y fun x => by rw [hs]; exact hy x⟩
  have h1 := LinearMap.BilinForm.finrank_orthogonal hnd W
  rw [Module.finrank_fin_fun] at h1
  have h2 := Module.card_eq_pow_finrank (K := ZMod p) (V := P.orthogonal W)
  rw [ZMod.card, h1] at h2
  rw [← h2, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight h)

theorem eib_min (c : ℕ → ℕ) (T : ℕ → Prop) [DecidablePred T] (hT : ∀ j l, j ≤ l → T l → T j)
    (k M : ℕ) (hk : k ≤ M) :
    min (∑ j ∈ Finset.range k, c j) (∑ j ∈ Finset.range M, if T j then c j else 0) =
      ∑ j ∈ Finset.range k, if T j then c j else 0 := by
  have hle : ∑ j ∈ Finset.range k, (if T j then c j else 0) ≤ ∑ j ∈ Finset.range k, c j :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> omega
  have hsub : ∑ j ∈ Finset.range k, (if T j then c j else 0) ≤
      ∑ j ∈ Finset.range M, if T j then c j else 0 :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hk)
  by_cases h : ∀ j < k, T j
  · have h1 : ∑ j ∈ Finset.range k, (if T j then c j else 0) = ∑ j ∈ Finset.range k, c j :=
      Finset.sum_congr rfl fun j hj => if_pos (h j (Finset.mem_range.1 hj))
    rw [h1] at hsub ⊢
    exact min_eq_left hsub
  · push Not at h
    obtain ⟨j0, hj0, hn⟩ := h
    have h1 : ∑ j ∈ Finset.range k, (if T j then c j else 0) =
        ∑ j ∈ Finset.range M, if T j then c j else 0 := by
      apply Finset.sum_subset (Finset.range_subset_range.2 hk)
      intro j _ hj
      have hj' : k ≤ j := by simpa using hj
      exact if_neg fun h2 => hn (hT j0 j (by omega) h2)
    rw [← h1]
    exact min_eq_right hle

theorem eib_layer (X m : ℕ) : ∀ M, m ≤ M →
    ∑ j ∈ Finset.range M, (if m ≤ j then 0 else X) = X * m := by
  intro M hM
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hM)]
  · rw [Finset.sum_congr rfl fun j hj => if_neg (not_le.2 (Finset.mem_range.1 hj)),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · intro j _ hj
    exact if_pos (by simpa using hj)

theorem eib_radon (p : ℕ) [Fact p.Prime] (n : ℕ) (f : (Fin n → ZMod p) → ℤ) (h0 : f 0 = 0)
    (hc : ∀ c : ZMod p, c ≠ 0 → ∀ g, f (c • g) = f g) (S : ℤ)
    (hS : ∀ a : Fin n → ZMod p, ∑ g, (if ∑ i, a i * g i = 0 then f g else 0) = S) :
    ∀ g, f g = 0 := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  intro g0
  by_cases hg0 : g0 = 0
  · rw [hg0, h0]
  have hT : ∑ g, f g = S := by
    rw [← hS 0]
    exact Finset.sum_congr rfl fun g _ => (if_pos (by simp)).symm
  have hone : Module.finrank (ZMod p) (Submodule.span (ZMod p) {g0}) = 1 :=
    finrank_span_singleton hg0
  have hn1 : 1 ≤ n := by
    have h := Submodule.finrank_le (Submodule.span (ZMod p) {g0})
    rwa [hone, Module.finrank_fin_fun] at h
  have hcomm : ∀ a g : Fin n → ZMod p, ∑ i, a i * g i = ∑ i, g i * a i := fun a g =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcnt1 : ∀ g : Fin n → ZMod p, g ≠ 0 →
      (Finset.univ.filter fun a : Fin n → ZMod p => ∑ i, a i * g i = 0).card = p ^ (n - 1) := by
    intro g hg
    rw [eib_count p n (Submodule.span (ZMod p) {g}) _ (fun a => ?_), finrank_span_singleton hg]
    constructor
    · intro h b hb
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have h1 : ∑ i, (c • g) i * a i = c * ∑ i, a i * g i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, h, mul_zero]
    · intro h
      rw [hcomm]
      exact h g (Submodule.mem_span_singleton_self g)
  have hpow : p ^ n = p * p ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  have hS0 : S = 0 := by
    have h1 : ∑ a : Fin n → ZMod p, ∑ g, (if ∑ i, a i * g i = 0 then f g else 0) =
        (p : ℤ) ^ n * S := by
      rw [Finset.sum_congr rfl fun a _ => hS a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    rw [Finset.sum_comm] at h1
    have h2 : ∀ g : Fin n → ZMod p, ∑ a : Fin n → ZMod p, (if ∑ i, a i * g i = 0 then f g else 0) =
        (p : ℤ) ^ (n - 1) * f g := by
      intro g
      by_cases hg : g = 0
      · subst hg
        rw [h0, mul_zero]
        exact Finset.sum_eq_zero fun a _ => ite_self _
      · rw [← Finset.sum_filter, Finset.sum_const, hcnt1 g hg, nsmul_eq_mul]
        push_cast
        rfl
    rw [Finset.sum_congr rfl fun g _ => h2 g, ← Finset.mul_sum, hT] at h1
    have h3 : (p : ℤ) ^ n = p * p ^ (n - 1) := by exact_mod_cast hpow
    rw [h3] at h1
    have h4 : (p : ℤ) ^ (n - 1) * ((p : ℤ) - 1) * S = 0 := by linear_combination -h1
    have h5 : (p : ℤ) ^ (n - 1) * ((p : ℤ) - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
    exact (mul_eq_zero.1 h4).resolve_left h5
  have hcnt2 : ∃ e D : ℤ, D ≠ 0 ∧ ∀ g : Fin n → ZMod p,
      ((Finset.univ.filter fun a : Fin n → ZMod p =>
        ∑ i, a i * g0 i = 0 ∧ ∑ i, a i * g i = 0).card : ℤ) =
      e + if g ∈ Submodule.span (ZMod p) {g0} then D else 0 := by
    have hgen : ∀ g : Fin n → ZMod p, (Finset.univ.filter fun a : Fin n → ZMod p =>
        ∑ i, a i * g0 i = 0 ∧ ∑ i, a i * g i = 0).card =
        p ^ (n - Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {g0} ⊔ Submodule.span (ZMod p) {g} :
            Submodule (ZMod p) (Fin n → ZMod p))) := by
      intro g
      refine eib_count p n _ _ fun a => ?_
      constructor
      · rintro ⟨h1, h2⟩ b hb
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hv
        have h3 : ∑ i, (c • g0 + c' • g) i * a i =
            c * ∑ i, a i * g0 i + c' * ∑ i, a i * g i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [h3, h1, h2, mul_zero, mul_zero, zero_add]
      · intro h
        exact ⟨by rw [hcomm]; exact h g0 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g0)),
          by rw [hcomm]; exact h g (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g))⟩
    have hin : ∀ g ∈ Submodule.span (ZMod p) {g0}, Module.finrank (ZMod p)
        (Submodule.span (ZMod p) {g0} ⊔ Submodule.span (ZMod p) {g} :
            Submodule (ZMod p) (Fin n → ZMod p)) = 1 := by
      intro g hg
      rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hg), hone]
    have hout : ∀ g, g ∉ Submodule.span (ZMod p) {g0} → Module.finrank (ZMod p)
        (Submodule.span (ZMod p) {g0} ⊔ Submodule.span (ZMod p) {g} :
            Submodule (ZMod p) (Fin n → ZMod p)) = 2 := by
      intro g hg
      rw [Submodule.finrank_sup_span_singleton hg, hone]
    by_cases hn : n = 1
    · refine ⟨0, 1, one_ne_zero, fun g => ?_⟩
      have hg : g ∈ Submodule.span (ZMod p) {g0} := by
        by_contra hg
        have h1 := Submodule.finrank_le (Submodule.span (ZMod p) {g0} ⊔ Submodule.span (ZMod p) {g})
        rw [hout g hg, Module.finrank_fin_fun] at h1
        omega
      rw [hgen, hin g hg, if_pos hg, hn]
      norm_num
    · refine ⟨(p : ℤ) ^ (n - 2), (p : ℤ) ^ (n - 2) * (p - 1),
        mul_ne_zero (pow_ne_zero _ (by omega)) (by omega), fun g => ?_⟩
      rw [hgen]
      by_cases hg : g ∈ Submodule.span (ZMod p) {g0}
      · rw [hin g hg, if_pos hg, show n - 1 = (n - 2) + 1 by omega, pow_succ]
        push_cast
        ring
      · rw [hout g hg, if_neg hg]
        push_cast
        ring
  obtain ⟨e, D, hD, hcnt⟩ := hcnt2
  have h1 : ∑ a : Fin n → ZMod p, (if ∑ i, a i * g0 i = 0 then
      ∑ g, (if ∑ i, a i * g i = 0 then f g else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hS, hS0, ite_self]
  have h2 : ∑ a : Fin n → ZMod p, (if ∑ i, a i * g0 i = 0 then
      ∑ g, (if ∑ i, a i * g i = 0 then f g else 0) else 0) =
      ∑ g, f g * (e + if g ∈ Submodule.span (ZMod p) {g0} then D else 0) := by
    have h3 : ∀ a : Fin n → ZMod p, (if ∑ i, a i * g0 i = 0 then
        ∑ g, (if ∑ i, a i * g i = 0 then f g else 0) else 0) =
        ∑ g, (if ∑ i, a i * g0 i = 0 ∧ ∑ i, a i * g i = 0 then f g else 0) := by
      intro a
      by_cases h : ∑ i, a i * g0 i = 0
      · rw [if_pos h]
        exact Finset.sum_congr rfl fun g _ => if_congr (by simp [h]) rfl rfl
      · rw [if_neg h]
        exact (Finset.sum_eq_zero fun g _ => if_neg fun h' => h h'.1).symm
    rw [Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt, mul_comm]
  rw [h2] at h1
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at h1
  rw [← Finset.sum_mul, hT, hS0, zero_mul, zero_add, ← Finset.sum_filter, ← Finset.sum_mul] at h1
  have h4 := (mul_eq_zero.1 h1).resolve_right hD
  have h5 : ∑ g ∈ Finset.univ.filter (fun g => g ∈ Submodule.span (ZMod p) {g0}), f g =
      ∑ c : ZMod p, f (c • g0) := by
    symm
    apply Finset.sum_bij (fun c _ => c • g0)
    · intro c _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g0)⟩
    · intro c _ c' _ h
      exact smul_left_injective _ hg0 h
    · intro g hg
      obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 (Finset.mem_filter.1 hg).2
      exact ⟨c, Finset.mem_univ _, hc'⟩
    · intro c _; rfl
  rw [h5, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), zero_smul, h0,
    Finset.sum_congr rfl fun c hc' => hc c (Finset.ne_of_mem_erase hc') g0, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul] at h4
  have h6 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by
    have : p - 1 ≠ 0 := by omega
    exact_mod_cast this
  rw [add_comm, zero_add] at h4
  exact (mul_eq_zero.1 h4).resolve_left h6


theorem Conjectures.Liuxiv.V1ElementaryInertiaBreakInversion : (∀ (p : ℕ) [Fact p.Prime] (n M : ℕ),
  let V := Fin n → ZMod p
  let pair := fun a g : V => ∑ i, a i * g i
  ∀ b : V → ℕ, (∀ a, b a ≤ M) → (∀ a, b a = 0 ↔ a = 0) →
    (∀ a c, b (a+c) ≤ max (b a) (b c)) →
    let U := fun j => Finset.univ.filter fun a => b a ≤ j
    let ψ := fun k => ∑ j ∈ Finset.range k, (U j).card
    let i := fun g : V => ∑ j ∈ Finset.range M,
      if ∀ a ∈ U j, pair a g = 0 then (U j).card else 0
    let test := fun (h : V → ℕ) => ∀ a : V,
      p * (∑ g : V with pair a g ≠ 0, h g) = (p-1) * p^n * b a
    (∀ k ≤ M, (∑ g : V, min (ψ k) (i g)) = p^n * k) ∧
    (∑ g : V with g ≠ 0, (i g + 1)) = (∑ a : V with a ≠ 0, (b a + 1)) ∧
    test i ∧ ∀ h : V → ℕ, h 0 = ψ M →
      (∀ (c : ZMod p), c ≠ 0 → ∀ g, h (c • g) = h g) → test h → h = i) := by
  intro p _ n M V pair b hbM hb0 hbadd U ψ i test
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hU : ∀ j a, a ∈ U j ↔ b a ≤ j := fun j a => by simp [U]
  have hbn : ∀ (m : ℕ) a, b (m • a) ≤ b a := by
    intro m a
    induction m with
    | zero => rw [zero_smul, (hb0 0).2 rfl]; exact Nat.zero_le _
    | succ m ih => rw [succ_nsmul]; exact (hbadd _ _).trans (max_le ih le_rfl)
  have hbs : ∀ (c : ZMod p) a, b (c • a) ≤ b a := by
    intro c a
    have h : c • a = c.val • a := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [h]; exact hbn _ _
  let Us : ℕ → Submodule (ZMod p) V := fun j => Submodule.span (ZMod p) {a | b a ≤ j}
  have hUs : ∀ j a, a ∈ Us j ↔ b a ≤ j := by
    intro j a
    refine ⟨fun ha => ?_, fun ha => Submodule.subset_span ha⟩
    refine Submodule.span_induction (p := fun x _ => b x ≤ j) (fun x hx => hx) ?_ ?_ ?_ ha
    · rw [(hb0 0).2 rfl]; exact Nat.zero_le _
    · intro x y _ _ hx hy
      exact (hbadd x y).trans (max_le hx hy)
    · intro c x _ hx
      exact (hbs c x).trans hx
  have hUU : ∀ j a, a ∈ U j ↔ a ∈ Us j := fun j a => (hU j a).trans (hUs j a).symm
  let T : ℕ → V → Prop := fun j g => ∀ a ∈ U j, pair a g = 0
  let d : ℕ → ℕ := fun j => Module.finrank (ZMod p) (Us j)
  have hdn : ∀ j, d j ≤ n := fun j => by
    have h := Submodule.finrank_le (Us j)
    rwa [Module.finrank_fin_fun] at h
  have hcU : ∀ j, (U j).card = p ^ d j := by
    intro j
    have h2 := Module.card_eq_pow_finrank (K := ZMod p) (V := Us j)
    rw [ZMod.card] at h2
    rw [← h2, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => hUU j a)
  have hcT : ∀ j, (Finset.univ.filter (T j)).card = p ^ (n - d j) := by
    intro j
    refine eib_count p n (Us j) _ fun g => ?_
    exact ⟨fun h a ha => h a ((hUU j a).2 ha), fun h a ha => h a ((hUU j a).1 ha)⟩
  have hi : ∀ g, i g = ∑ j ∈ Finset.range M, if T j g then (U j).card else 0 := fun g =>
    Finset.sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl
  have hTm : ∀ g j l, j ≤ l → T l g → T j g := fun g j l hjl h a ha =>
    h a ((hU l a).2 (((hU j a).1 ha).trans hjl))
  have hsum : ∀ j, ∑ g : V, (if T j g then (U j).card else 0) = p ^ n := by
    intro j
    rw [← Finset.sum_filter, Finset.sum_const, hcT, hcU, smul_eq_mul, ← pow_add,
      Nat.sub_add_cancel (hdn j)]
  have hp0 : ∀ a : V, pair a 0 = 0 := fun a =>
    Finset.sum_eq_zero fun i _ => mul_zero _
  have hi0 : i 0 = ψ M := by
    rw [hi]
    exact Finset.sum_congr rfl fun j _ => if_pos fun a _ => hp0 a
  have hV : Fintype.card V = p ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have htest : test i := by
    intro a
    have h1 : ∑ g : V with pair a g ≠ 0, i g = ∑ j ∈ Finset.range M,
        ∑ g : V with pair a g ≠ 0, if T j g then (U j).card else 0 := by
      rw [Finset.sum_congr rfl fun g _ => hi g, Finset.sum_comm]
    rw [h1, Finset.mul_sum, ← eib_layer ((p - 1) * p ^ n) (b a) M (hbM a)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    by_cases ha : b a ≤ j
    · rw [if_pos ha, Finset.filter_filter, Finset.filter_eq_empty_iff.2, Finset.card_empty,
        zero_mul, mul_zero]
      rintro g _ ⟨h2, h3⟩
      exact h2 (h3 a ((hU j a).2 ha))
    · rw [if_neg ha]
      have hns : a ∉ Us j := fun h => ha ((hUs j a).1 h)
      have h2 : (Finset.univ.filter fun g : V => T j g ∧ pair a g = 0).card =
          p ^ (n - (d j + 1)) := by
        have h3 : Module.finrank (ZMod p) (Us j ⊔ Submodule.span (ZMod p) {a} : Submodule (ZMod p) V) =
            d j + 1 := Submodule.finrank_sup_span_singleton hns
        rw [← h3]
        refine eib_count p n _ _ fun g => ?_
        constructor
        · rintro ⟨h4, h5⟩ x hx
          obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
          have h6 : ∑ i, (u + c • a) i * g i = pair u g + c * pair a g := by
            change _ = ∑ i, u i * g i + c * ∑ i, a i * g i
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h6, h4 u ((hUU j u).2 hu), h5, mul_zero, zero_add]
        · intro h
          exact ⟨fun x hx => h x (Submodule.mem_sup_left ((hUU j x).1 hx)),
            h a (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))⟩
      have h3 : d j + 1 ≤ n := by
        have h4 := Submodule.finrank_le (Us j ⊔ Submodule.span (ZMod p) {a})
        rwa [Submodule.finrank_sup_span_singleton hns, Module.finrank_fin_fun] at h4
      have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (T j))
        (fun g => pair a g = 0)
      rw [Finset.filter_filter, Finset.filter_filter, h2, hcT] at h4
      have h5 : ((Finset.univ.filter fun g : V => pair a g ≠ 0).filter (T j)).card =
          (Finset.univ.filter fun g : V => T j g ∧ ¬ pair a g = 0).card := by
        rw [Finset.filter_filter]
        congr 1
        exact Finset.filter_congr fun g _ => and_comm
      rw [h5, hcU]
      generalize (Finset.univ.filter fun g : V => T j g ∧ ¬ pair a g = 0).card = x at h4
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h3
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp.le
      rw [show n - (d j + 1) = e by omega, show n - d j = e + 1 by omega, pow_succ] at h4
      have h6 : x = r * p ^ e := by
        have h7 : p ^ e * p = p ^ e + r * p ^ e := by
          calc p ^ e * p = p ^ e * (1 + r) := by rw [← hr]
            _ = _ := by ring
        omega
      rw [h6, show p - 1 = r by omega, he]
      ring
  refine ⟨?_, ?_, htest, ?_⟩
  · intro k hk
    have h1 : ∀ g : V, min (ψ k) (i g) =
        ∑ j ∈ Finset.range k, if T j g then (U j).card else 0 := by
      intro g
      rw [hi]
      exact eib_min (fun j => (U j).card) (fun j => T j g) (hTm g) k M hk
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_comm,
      Finset.sum_congr rfl fun j _ => hsum j, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_comm]
  · have h1 : ∑ g : V, (i g + 1) = p ^ n * M + p ^ n := by
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun g _ => hi g, Finset.sum_comm,
        Finset.sum_congr rfl fun j _ => hsum j]
      simp [hV, mul_comm]
    have h2 : ∑ a : V, (b a + 1) + ψ M = p ^ n * M + p ^ n := by
      have h3 : ψ M = ∑ a : V, ∑ j ∈ Finset.range M, if b a ≤ j then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.card_filter]
      have h4 : ∀ a : V, b a + ∑ j ∈ Finset.range M, (if b a ≤ j then 1 else 0) = M := by
        intro a
        have h5 := eib_layer 1 (b a) M (hbM a)
        rw [one_mul] at h5
        calc b a + ∑ j ∈ Finset.range M, (if b a ≤ j then 1 else 0) =
              ∑ j ∈ Finset.range M, (if b a ≤ j then 0 else 1) +
                ∑ j ∈ Finset.range M, (if b a ≤ j then 1 else 0) := by rw [h5]
          _ = M := ?_
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => (by
          split_ifs <;> rfl : (if b a ≤ j then 0 else 1) + (if b a ≤ j then 1 else 0) = 1)]
        simp
      rw [h3, Finset.sum_add_distrib, add_right_comm, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun a _ => h4 a]
      simp [hV]
    have h3 := Finset.sum_erase_add Finset.univ (fun g : V => i g + 1) (Finset.mem_univ 0)
    have h4 := Finset.sum_erase_add Finset.univ (fun g : V => b g + 1) (Finset.mem_univ 0)
    rw [Finset.filter_ne']
    simp only [hi0, (hb0 0).2 rfl] at h3 h4
    omega
  · intro h hh0 hhc hht
    have hTc : ∀ (c : ZMod p), c ≠ 0 → ∀ g j, T j (c • g) ↔ T j g := by
      intro c hc g j
      have h1 : ∀ a, pair a (c • g) = c * pair a g := by
        intro a
        change ∑ i, a i * (c • g) i = c * ∑ i, a i * g i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
      refine forall₂_congr fun a _ => ?_
      rw [h1]
      exact ⟨fun h2 => (mul_eq_zero.1 h2).resolve_left hc, fun h2 => by rw [h2, mul_zero]⟩
    let f : V → ℤ := fun g => (h g : ℤ) - (i g : ℤ)
    have key := eib_radon p n f
      (by change (h 0 : ℤ) - i 0 = 0; rw [hh0, hi0, sub_self])
      (fun c hc g => by
        change (h (c • g) : ℤ) - i (c • g) = h g - i g
        have h1 : i (c • g) = i g := by
          rw [hi, hi]
          exact Finset.sum_congr rfl fun j _ => if_congr (hTc c hc g j) rfl rfl
        rw [hhc c hc, h1])
      (∑ g, f g) (fun a => by
        have h1 : (∑ g : V with pair a g ≠ 0, h g) = ∑ g : V with pair a g ≠ 0, i g :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) ((hht a).trans (htest a).symm)
        have h2 : ∑ g : V with pair a g ≠ 0, f g = 0 := by
          change ∑ g : V with pair a g ≠ 0, ((h g : ℤ) - (i g : ℤ)) = 0
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact_mod_cast h1
        have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : V => pair a g = 0) f
        rw [← h3, ← Finset.sum_filter]
        change _ = _ + ∑ g : V with pair a g ≠ 0, f g
        rw [h2, ← sub_eq_iff_eq_add, sub_zero])
    funext g
    have h1 : (h g : ℤ) - i g = 0 := key g
    omega
