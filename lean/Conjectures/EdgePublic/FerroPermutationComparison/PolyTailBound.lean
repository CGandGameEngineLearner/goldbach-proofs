import Conjectures.EdgePublic.FerroPermutationComparison.WordBlock

namespace FerroPermCmp

open Finset BigOperators

section PolyRowReduction

private lemma exists_perm_of_same_colorCount {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (f g : α → Fin N)
    (hcnt : ∀ a : Fin N, (Finset.univ.filter fun x => f x = a).card =
                         (Finset.univ.filter fun x => g x = a).card) :
    ∃ σ : Equiv.Perm α, ∀ x : α, g x = f (σ x) := by
  classical
  have hequiv : ∀ a : Fin N,
      {x : α // g x = a} ≃ {x : α // f x = a} := fun a =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (hcnt a).symm)
  let σ : Equiv.Perm α :=
    { toFun := fun x => (hequiv (g x) ⟨x, rfl⟩).1
      invFun := fun y => ((hequiv (f y)).symm ⟨y, rfl⟩).1
      left_inv := fun x => by
        dsimp only
        have hfx : f (hequiv (g x) ⟨x, rfl⟩).1 = g x := (hequiv (g x) ⟨x, rfl⟩).2
        have h1 : ((hequiv (g x)).symm (hequiv (g x) ⟨x, rfl⟩)).1 = x := by simp
        have h2 : ∀ (a b : Fin N) (hab : a = b) (p : {z : α // f z = a}),
            ((hequiv a).symm p).1 = ((hequiv b).symm ⟨p.1, hab ▸ p.2⟩).1 := by
          rintro a _ rfl p; rfl
        rw [h2 (f (hequiv (g x) ⟨x, rfl⟩).1) (g x) hfx]
        exact h1
      right_inv := fun y => by
        dsimp only
        have hgy : g ((hequiv (f y)).symm ⟨y, rfl⟩).1 = f y := ((hequiv (f y)).symm ⟨y, rfl⟩).2
        have h1 : (hequiv (f y) ((hequiv (f y)).symm ⟨y, rfl⟩)).1 = y := by simp
        have h2 : ∀ (a b : Fin N) (hab : a = b) (p : {z : α // g z = a}),
            (hequiv a p).1 = (hequiv b ⟨p.1, hab ▸ p.2⟩).1 := by
          rintro a _ rfl p; rfl
        rw [h2 (g ((hequiv (f y)).symm ⟨y, rfl⟩).1) (f y) hgy]
        exact h1 }
  refine ⟨σ, fun x => ?_⟩
  exact ((hequiv (g x) ⟨x, rfl⟩).2).symm

private lemma evalP_rowOp {X : Type*} [Fintype X] [DecidableEq X] {N C : ℕ}
    (phi : X → Fin C) (w : ESpace (Word X N)) {i a : Fin N} (hia : i ≠ a)
    (hT : T_op X N i a w = 0) (c : ℝ) (M : Fin N × Fin C → ℝ) :
    let M' : Fin N × Fin C → ℝ := fun p =>
      if p.1 = a then M (a, p.2) + c * M (i, p.2) else M p
    ∑ u : Word X N, w.ofLp u * ∏ x : X, M' (u x, phi x) =
      ∑ u : Word X N, w.ofLp u * ∏ x : X, M (u x, phi x) := by
  intro M'
  have hexpand : ∀ u : Word X N,
      ∏ x : X, M' (u x, phi x) =
      ∑ A : Finset X, c ^ A.card *
        if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0 := by
    intro u
    have hpt : ∀ x : X, M' (u x, phi x) =
        (if u x = a then c * M (i, phi x) else 0) + M (u x, phi x) := by
      intro x
      dsimp only [M']
      split_ifs with h
      · rw [h, add_comm]
      · rw [zero_add]
    simp_rw [hpt]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl; intro A _
    split_ifs with hA
    · have h1 : ∏ x ∈ A, (if u x = a then c * M (i, phi x) else 0) =
          c ^ A.card * ∏ x ∈ A, M (i, phi x) := by
        have hcon : ∏ x ∈ A, (if u x = a then c * M (i, phi x) else 0) =
            ∏ x ∈ A, (c * M (i, phi x)) :=
          Finset.prod_congr rfl fun x hx => by simp [hA x hx]
        rw [hcon, Finset.prod_mul_distrib, Finset.prod_const]
      rw [h1, mul_assoc]
      congr 1
      have hsplit : ∏ x : X, M (if x ∈ A then i else u x, phi x) =
          (∏ x ∈ A, M (if x ∈ A then i else u x, phi x)) *
          (∏ x ∈ Finset.univ \ A, M (if x ∈ A then i else u x, phi x)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
      rw [hsplit]
      congr 1
      · exact Finset.prod_congr rfl fun x hx => by simp [hx]
      · exact Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
    · rw [mul_zero]
      push Not at hA
      obtain ⟨x₀, hx₀A, hx₀ne⟩ := hA
      have hzero : ∏ x ∈ A, (if u x = a then c * M (i, phi x) else 0) = 0 :=
        Finset.prod_eq_zero hx₀A (by simp [hx₀ne])
      rw [hzero, zero_mul]
  have hsum_k : ∀ k : ℕ, 1 ≤ k →
      ∑ A ∈ Finset.univ.filter (fun A : Finset X => A.card = k),
        ∑ u : Word X N, w.ofLp u *
          (if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) = 0 := by
    intro k hk
    have hmul : (k : ℝ) * ∑ A ∈ Finset.univ.filter (fun A : Finset X => A.card = k),
        ∑ u : Word X N, w.ofLp u *
          (if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) = 0 := by
      have hstep1 :
          (k : ℝ) * ∑ A ∈ Finset.univ.filter (fun A : Finset X => A.card = k),
            ∑ u : Word X N, w.ofLp u *
              (if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) =
          ∑ B ∈ Finset.univ.filter (fun B : Finset X => B.card = k - 1),
            ∑ u' : Word X N,
              (if ∀ x ∈ B, u' x = a then
                (T_op X N i a w).ofLp u' * ∏ x : X, M (if x ∈ B then i else u' x, phi x)
              else 0) := by
        have hLHS :
            (k : ℝ) * ∑ A ∈ Finset.univ.filter (fun A : Finset X => A.card = k),
              ∑ u : Word X N, w.ofLp u *
                (if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) =
            ∑ p ∈ (Finset.univ.filter (fun A : Finset X => A.card = k)).sigma (fun A => A),
              ∑ u : Word X N, if ∀ x ∈ p.1, u x = a then
                w.ofLp u * ∏ x : X, M (if x ∈ p.1 then i else u x, phi x) else 0 := by
          rw [Finset.mul_sum, Finset.sum_sigma]
          apply Finset.sum_congr rfl; intro A hA
          have hAcard : A.card = k := (Finset.mem_filter.mp hA).2
          have hc : ∑ _s ∈ A, (∑ u : Word X N, if ∀ x ∈ A, u x = a then
              w.ofLp u * ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) =
              (A.card : ℝ) * ∑ u : Word X N, if ∀ x ∈ A, u x = a then
                w.ofLp u * ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          dsimp only
          rw [hc, hAcard]
          congr 1
          apply Finset.sum_congr rfl; intro u _
          split_ifs <;> ring
        have hRHS :
            ∑ B ∈ Finset.univ.filter (fun B : Finset X => B.card = k - 1),
              ∑ u' : Word X N,
                (if ∀ x ∈ B, u' x = a then
                  (T_op X N i a w).ofLp u' * ∏ x : X, M (if x ∈ B then i else u' x, phi x)
                else 0) =
            ∑ p ∈ (Finset.univ.filter (fun B : Finset X => B.card = k - 1)).sigma (fun B => Bᶜ),
              ∑ u' : Word X N, if (∀ x ∈ p.1, u' x = a) ∧ u' p.2 = i then
                w.ofLp (Function.update u' p.2 a) * ∏ x : X, M (if x ∈ p.1 then i else u' x, phi x)
              else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_congr rfl; intro B _
          have hrew : ∀ u' : Word X N,
              (if ∀ x ∈ B, u' x = a then
                (T_op X N i a w).ofLp u' * ∏ x : X, M (if x ∈ B then i else u' x, phi x)
              else 0) =
              ∑ x₀ ∈ Bᶜ, if (∀ x ∈ B, u' x = a) ∧ u' x₀ = i then
                w.ofLp (Function.update u' x₀ a) * ∏ x : X, M (if x ∈ B then i else u' x, phi x)
              else 0 := by
            intro u'
            split_ifs with hB
            · rw [T_op_apply, Finset.sum_mul]
              have hzero_in : ∀ x₀ ∈ B,
                  (if u' x₀ = i then w.ofLp (Function.update u' x₀ a) else 0) *
                    ∏ x : X, M (if x ∈ B then i else u' x, phi x) = 0 := by
                intro x₀ hx₀
                have hne : u' x₀ ≠ i := by rw [hB x₀ hx₀]; exact hia.symm
                simp [hne]
              rw [← Finset.sum_add_sum_compl B, Finset.sum_eq_zero hzero_in, zero_add]
              apply Finset.sum_congr rfl; intro x₀ _
              by_cases h1 : u' x₀ = i
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
                    ite_eq_left_iff.mpr (fun hn => absurd ⟨hB, h1⟩ hn)]
              · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1), zero_mul,
                    ite_eq_right_iff.mpr (fun hp => absurd hp.2 h1)]
            · symm
              apply Finset.sum_eq_zero; intro x₀ _
              have hnot : ¬ ((∀ x ∈ B, u' x = a) ∧ u' x₀ = i) := fun h => hB h.1
              simp only [hnot, ite_false]
          simp_rw [hrew]
          exact Finset.sum_comm
        rw [hLHS, hRHS]
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨A, x₀⟩ hp
          obtain ⟨hA, hx₀A⟩ := Finset.mem_sigma.mp hp
          have hAcard : A.card = k := (Finset.mem_filter.mp hA).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_erase_of_mem hx₀A, hAcard]
          · simp
        · intro ⟨A₁, x₁⟩ hp₁ ⟨A₂, x₂⟩ hp₂ heq
          have hx₁ : x₁ ∈ A₁ := (Finset.mem_sigma.mp hp₁).2
          have hx₂ : x₂ ∈ A₂ := (Finset.mem_sigma.mp hp₂).2
          have hx_eq : x₁ = x₂ := congr_arg Sigma.snd heq
          subst hx_eq
          have herase : A₁.erase x₁ = A₂.erase x₁ := by
            have := congr_arg Sigma.fst heq
            exact this
          have hA : A₁ = A₂ := by
            rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, herase]
          subst hA; rfl
        · intro ⟨B, x₀⟩ hp
          obtain ⟨hB, hx₀Bc⟩ := Finset.mem_sigma.mp hp
          have hBcard : B.card = k - 1 := (Finset.mem_filter.mp hB).2
          have hx₀B : x₀ ∉ B := Finset.mem_compl.mp hx₀Bc
          refine ⟨⟨insert x₀ B, x₀⟩, ?_, ?_⟩
          · refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_insert_self x₀ B⟩
            rw [Finset.card_insert_of_notMem hx₀B, hBcard]; omega
          · refine Sigma.ext (by simp [Finset.erase_insert hx₀B]) (HEq.refl _)
        · intro ⟨A, x₀⟩ hp
          have hx₀A : x₀ ∈ A := (Finset.mem_sigma.mp hp).2
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun u _ => Function.update u x₀ i) ?_ ?_ ?_ ?_
          · intro u hu
            have huA := (Finset.mem_filter.mp hu).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun x hx => ?_, by simp⟩⟩
            have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
            rw [Function.update_of_ne hne]
            exact huA x (Finset.mem_of_mem_erase hx)
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 : u₁ x₀ = a := (Finset.mem_filter.mp hu₁).2 x₀ hx₀A
            have h2 : u₂ x₀ = a := (Finset.mem_filter.mp hu₂).2 x₀ hx₀A
            funext y
            by_cases hy : y = x₀
            · rw [hy, h1, h2]
            · have := congr_fun heq y
              simpa [Function.update_of_ne hy] using this
          · intro u' hu'
            obtain ⟨hu'B, hu'x₀⟩ := (Finset.mem_filter.mp hu').2
            refine ⟨Function.update u' x₀ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, ?_⟩
            · by_cases hxx : x = x₀
              · simp [hxx]
              · rw [Function.update_of_ne hxx]
                exact hu'B x (Finset.mem_erase.mpr ⟨hxx, hx⟩)
            · funext y
              by_cases hy : y = x₀
              · simp [hy, hu'x₀]
              · simp [Function.update_of_ne hy]
          · intro u hu
            have huA := (Finset.mem_filter.mp hu).2
            have hback : Function.update (Function.update u x₀ i) x₀ a = u := by
              funext y
              by_cases hy : y = x₀
              · simp [hy, huA x₀ hx₀A]
              · simp [Function.update_of_ne hy]
            rw [hback]
            congr 1
            apply Finset.prod_congr rfl; intro x _
            congr 1
            by_cases hxx : x = x₀
            · subst hxx; simp [hx₀A]
            · by_cases hxA : x ∈ A
              · have hxE : x ∈ A.erase x₀ := Finset.mem_erase.mpr ⟨hxx, hxA⟩
                simp [hxA, hxE]
              · have hxE : x ∉ A.erase x₀ := fun h => hxA (Finset.mem_of_mem_erase h)
                simp [hxA, hxE, Function.update_of_ne hxx]
      rw [hstep1]
      apply Finset.sum_eq_zero; intro B _
      apply Finset.sum_eq_zero; intro u' _
      simp [hT]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hkpos)
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset X))]
  have hzero_empty : ∑ u : Word X N, w.ofLp u * (c ^ (∅ : Finset X).card *
      if ∀ x ∈ (∅ : Finset X), u x = a then ∏ x : X, M (if x ∈ (∅ : Finset X) then i else u x, phi x) else 0) =
      ∑ u : Word X N, w.ofLp u * ∏ x : X, M (u x, phi x) := by
    apply Finset.sum_congr rfl; intro u _; simp
  rw [hzero_empty]
  have hrest_zero : ∑ A ∈ Finset.univ.erase (∅ : Finset X),
      ∑ u : Word X N, w.ofLp u * (c ^ A.card *
        if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) = 0 := by
    have hfib : ∑ A ∈ Finset.univ.erase (∅ : Finset X),
        ∑ u : Word X N, w.ofLp u * (c ^ A.card *
          if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) =
        ∑ k ∈ Finset.Icc 1 (Fintype.card X),
          ∑ A ∈ (Finset.univ.erase (∅ : Finset X)).filter (fun A : Finset X => A.card = k),
            ∑ u : Word X N, w.ofLp u * (c ^ A.card *
              if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) := by
      refine (Finset.sum_fiberwise_of_maps_to (g := fun A : Finset X => A.card) ?_ _).symm
      intro A hA
      have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
        Finset.card_le_univ A⟩
    rw [hfib]
    apply Finset.sum_eq_zero; intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt_eq : (Finset.univ.erase (∅ : Finset X)).filter (fun A : Finset X => A.card = k) =
        Finset.univ.filter (fun A : Finset X => A.card = k) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro hcard; refine ⟨fun h => by rw [h] at hcard; simp at hcard; omega, hcard⟩
    rw [hfilt_eq]
    have hpull : ∑ A ∈ Finset.univ.filter (fun A : Finset X => A.card = k),
        ∑ u : Word X N, w.ofLp u * (c ^ A.card *
          if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) =
        c ^ k * ∑ A ∈ Finset.univ.filter (fun A : Finset X => A.card = k),
          ∑ u : Word X N, w.ofLp u *
            (if ∀ x ∈ A, u x = a then ∏ x : X, M (if x ∈ A then i else u x, phi x) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro A hA
      have hAcard : A.card = k := (Finset.mem_filter.mp hA).2
      rw [hAcard, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hpull, hsum_k k hk1, mul_zero]
  rw [hrest_zero, add_zero]

private lemma evalP_multi_rowOp {X : Type*} [Fintype X] [DecidableEq X] {N C m : ℕ}
    (hmN : m ≤ N) (phi : X → Fin C) (w : ESpace (Word X N)) {nu : Fin N → ℕ}
    (hw_top : IsTopVec X N w nu) (coeff : Fin N → Fin m → ℝ) (M : Fin N × Fin C → ℝ) :
    let M' : Fin N × Fin C → ℝ := fun p =>
      if m ≤ p.1.1 then M p + ∑ i : Fin m, coeff p.1 i * M (Fin.castLE hmN i, p.2) else M p
    ∑ u : Word X N, w.ofLp u * ∏ x : X, M' (u x, phi x) =
      ∑ u : Word X N, w.ofLp u * ∏ x : X, M (u x, phi x) := by
  intro M'
  let Mstage : ℕ → Fin N × Fin C → ℝ := fun r p =>
    if m ≤ p.1.1 ∧ p.1.1 < r then M p + ∑ i : Fin m, coeff p.1 i * M (Fin.castLE hmN i, p.2)
    else M p
  have hstep_row : ∀ (a : Fin N), m ≤ a.1 →
      ∀ (M₀ : Fin N × Fin C → ℝ),
      (∀ (i : Fin m) (col : Fin C), M₀ (Fin.castLE hmN i, col) = M (Fin.castLE hmN i, col)) →
      ∀ (t : ℕ) (ht : t ≤ m),
        let Mt : Fin N × Fin C → ℝ := fun p =>
          if p.1 = a then M₀ (a, p.2) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < t),
            coeff a i * M (Fin.castLE hmN i, p.2)
          else M₀ p
        ∑ u : Word X N, w.ofLp u * ∏ x : X, Mt (u x, phi x) =
          ∑ u : Word X N, w.ofLp u * ∏ x : X, M₀ (u x, phi x) := by
    intro a ha M₀ hM₀_top t
    induction t with
    | zero =>
      intro _
      dsimp only
      apply Finset.sum_congr rfl; intro u _; congr 1
      apply Finset.prod_congr rfl; intro x _
      by_cases hx : u x = a
      · rw [hx]; simp
      · simp [hx]
    | succ t' ih =>
      intro ht
      dsimp only
      let it : Fin m := ⟨t', by omega⟩
      have hit_lt : Fin.castLE hmN it < a := by
        show t' < a.1; omega
      let Mprev : Fin N × Fin C → ℝ := fun p =>
        if p.1 = a then M₀ (a, p.2) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < t'),
          coeff a i * M (Fin.castLE hmN i, p.2)
        else M₀ p
      have hprev_eq := evalP_rowOp phi w (ne_of_lt hit_lt) (hw_top.2 _ _ hit_lt) (coeff a it) Mprev
      have hsame : ∀ p : Fin N × Fin C,
          (if p.1 = a then M₀ (a, p.2) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < t' + 1),
            coeff a i * M (Fin.castLE hmN i, p.2) else M₀ p) =
          (if p.1 = a then Mprev (a, p.2) + coeff a it * Mprev (Fin.castLE hmN it, p.2) else Mprev p) := by
        intro p
        by_cases hpa : p.1 = a
        · simp only [hpa, ite_true]
          have hne_it : Fin.castLE hmN it ≠ a := ne_of_lt hit_lt
          have hMprev_a : Mprev (a, p.2) = M₀ (a, p.2) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < t'),
              coeff a i * M (Fin.castLE hmN i, p.2) := by simp [Mprev]
          have hMprev_it : Mprev (Fin.castLE hmN it, p.2) = M (Fin.castLE hmN it, p.2) := by
            simp [Mprev, hne_it, hM₀_top it p.2]
          have hfilt_split : Finset.univ.filter (fun i : Fin m => i.1 < t' + 1) =
              insert it (Finset.univ.filter fun i : Fin m => i.1 < t') := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, it]
            omega
          have hnotmem : it ∉ Finset.univ.filter (fun i : Fin m => i.1 < t') := by simp [it]
          rw [hMprev_a, hMprev_it, hfilt_split, Finset.sum_insert hnotmem]
          ring
        · simp [Mprev, hpa]
      have hcongr : ∑ u : Word X N, w.ofLp u * ∏ x : X,
          (if u x = a then M₀ (a, phi x) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < t' + 1),
            coeff a i * M (Fin.castLE hmN i, phi x) else M₀ (u x, phi x)) =
          ∑ u : Word X N, w.ofLp u * ∏ x : X,
            (if u x = a then Mprev (a, phi x) + coeff a it * Mprev (Fin.castLE hmN it, phi x) else Mprev (u x, phi x)) := by
        apply Finset.sum_congr rfl; intro u _; congr 1
        apply Finset.prod_congr rfl; intro x _; exact hsame (u x, phi x)
      rw [hcongr, hprev_eq]
      exact ih (by omega)
  have hstage_eq : ∀ (r : ℕ) (hr : r ≤ N),
      ∑ u : Word X N, w.ofLp u * ∏ x : X, Mstage r (u x, phi x) =
        ∑ u : Word X N, w.ofLp u * ∏ x : X, M (u x, phi x) := by
    intro r
    induction r with
    | zero =>
      intro _
      apply Finset.sum_congr rfl; intro u _; congr 1
      apply Finset.prod_congr rfl; intro x _; simp [Mstage]
    | succ r' ih =>
      intro hr
      by_cases hrm : m ≤ r'
      · let ar : Fin N := ⟨r', by omega⟩
        have htop : ∀ (i : Fin m) (col : Fin C), Mstage r' (Fin.castLE hmN i, col) = M (Fin.castLE hmN i, col) := by
          intro i col
          have hlt : ¬ (m ≤ (Fin.castLE hmN i).1 ∧ (Fin.castLE hmN i).1 < r') := by
            intro h; have := i.2; exact absurd h.1 (not_le.mpr this)
          simp only [Mstage, hlt, ite_false]
        have hstep := hstep_row ar hrm (Mstage r') htop m le_rfl
        have hfilt_all : (Finset.univ.filter fun i : Fin m => i.1 < m) = Finset.univ := by
          ext i; simp
        have hsame : ∀ p : Fin N × Fin C,
            Mstage (r' + 1) p =
            if p.1 = ar then Mstage r' (ar, p.2) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < m),
              coeff ar i * M (Fin.castLE hmN i, p.2)
            else Mstage r' p := by
          intro p
          rw [hfilt_all]
          by_cases hpa : p.1 = ar
          · have hp_eq : p = (ar, p.2) := Prod.ext hpa rfl
            rw [hp_eq]
            have hm_ar : m ≤ ar.1 := hrm
            have hlt1 : ar.1 < r' + 1 := by dsimp [ar]; omega
            have hnot2 : ¬ ar.1 < r' := by dsimp [ar]; omega
            dsimp only [Mstage]
            simp only [hm_ar, hlt1, hnot2, and_self, and_false, ite_true, ite_false]
          · have hpne : p.1.1 ≠ r' := fun h => hpa (Fin.ext h)
            have hiff : (m ≤ p.1.1 ∧ p.1.1 < r' + 1) ↔ (m ≤ p.1.1 ∧ p.1.1 < r') := by omega
            dsimp only [Mstage]
            simp only [hpa, ite_false, hiff]
        have hcongr : ∑ u : Word X N, w.ofLp u * ∏ x : X, Mstage (r' + 1) (u x, phi x) =
            ∑ u : Word X N, w.ofLp u * ∏ x : X,
              (if u x = ar then Mstage r' (ar, phi x) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < m),
                coeff ar i * M (Fin.castLE hmN i, phi x)
              else Mstage r' (u x, phi x)) := by
          apply Finset.sum_congr rfl; intro u _; congr 1
          apply Finset.prod_congr rfl; intro x _; exact hsame (u x, phi x)
        rw [hcongr, hstep, ih (by omega)]
      · have hsame : ∀ p : Fin N × Fin C, Mstage (r' + 1) p = Mstage r' p := by
          intro p
          have h1 : ¬ (m ≤ p.1.1 ∧ p.1.1 < r' + 1) := by omega
          have h2 : ¬ (m ≤ p.1.1 ∧ p.1.1 < r') := by omega
          dsimp only [Mstage]
          simp only [h1, h2, ite_false]
        have hcongr : ∑ u : Word X N, w.ofLp u * ∏ x : X, Mstage (r' + 1) (u x, phi x) =
            ∑ u : Word X N, w.ofLp u * ∏ x : X, Mstage r' (u x, phi x) := by
          apply Finset.sum_congr rfl; intro u _; congr 1
          apply Finset.prod_congr rfl; intro x _; exact hsame (u x, phi x)
        rw [hcongr, ih (by omega)]
  have hfinal : ∀ p : Fin N × Fin C, M' p = Mstage N p := by
    intro p
    have hlt : p.1.1 < N := p.1.2
    simp [M', Mstage, hlt]
  have hcongr : ∑ u : Word X N, w.ofLp u * ∏ x : X, M' (u x, phi x) =
      ∑ u : Word X N, w.ofLp u * ∏ x : X, Mstage N (u x, phi x) := by
    apply Finset.sum_congr rfl; intro u _; congr 1
    apply Finset.prod_congr rfl; intro x _; exact hfinal (u x, phi x)
  rw [hcongr, hstage_eq N le_rfl]

theorem topVec_tail_le_exceptional {X : Type*} [Fintype X] [DecidableEq X] {N m : ℕ}
    (n : Fin m → ℕ) (B : ∀ r : Fin m, Fin (n r) ↪ X)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j, B r₁ i ≠ B r₂ j)
    (hcov : ∀ x : X, ∃ r : Fin m, ∃ i : Fin (n r), B r i = x)
    (S : ∀ r : Fin m, Finset (Fin (n r)))
    {w : ESpace (Word X N)} {nu : Fin N → ℕ}
    (hw_ne : w ≠ 0) (hw_top : IsTopVec X N w nu)
    (hw_sym : ∀ r : Fin m, w ∈ blockDepSubspace N (B r) (S r)) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin N => m ≤ a.1), nu a ≤ ∑ r : Fin m, (S r).card := by
  classical
  let K := ∑ r : Fin m, (S r).card
  by_cases hmN : m ≤ N
  · let Exc : Finset X := Finset.univ.filter fun x => ∃ r : Fin m, ∃ i ∈ S r, B r i = x
    have hExc_card : Exc.card = K := by
      have hbi : Exc = Finset.univ.biUnion fun r : Fin m => (S r).image (B r) := by
        ext x
        simp only [Exc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image]
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro r _
        exact Finset.card_image_of_injective (S r) (B r).injective
      · intro r₁ _ r₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx₂
        exact hdisj r₁ r₂ hne i₁ i₂ heq.symm
    let eExc : {x : X // x ∈ Exc} ≃ Fin K :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hExc_card])
    let blkOf : X → Fin m := fun x => Classical.choose (hcov x)
    have hblkOf_spec : ∀ x : X, ∃ i : Fin (n (blkOf x)), B (blkOf x) i = x :=
      fun x => Classical.choose_spec (hcov x)
    have hblkOf_B : ∀ (r : Fin m) (i : Fin (n r)), blkOf (B r i) = r := by
      intro r i
      obtain ⟨j, hj⟩ := hblkOf_spec (B r i)
      by_contra hne
      exact hdisj _ _ hne j i hj
    let phi : X → Fin (m + K) := fun x =>
      if hx : x ∈ Exc then Fin.natAdd m (eExc ⟨x, hx⟩) else Fin.castAdd K (blkOf x)
    let mon : Word X N → (Fin N × Fin (m + K) →₀ ℕ) := fun u =>
      ∑ x : X, Finsupp.single (u x, phi x) 1
    have hprod_mon : ∀ u : Word X N,
        ∏ x : X, (MvPolynomial.X (u x, phi x) : MvPolynomial (Fin N × Fin (m + K)) ℝ) =
        MvPolynomial.monomial (mon u) 1 := by
      intro u
      have hgen : ∀ s : Finset X,
          ∏ x ∈ s, (MvPolynomial.X (u x, phi x) : MvPolynomial (Fin N × Fin (m + K)) ℝ) =
          MvPolynomial.monomial (∑ x ∈ s, Finsupp.single (u x, phi x) 1) 1 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s' hx ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih]
          change MvPolynomial.monomial (Finsupp.single (u x, phi x) 1) 1 *
            MvPolynomial.monomial (∑ y ∈ s', Finsupp.single (u y, phi y) 1) 1 = _
          rw [MvPolynomial.monomial_mul_monomial, one_mul]
      exact hgen Finset.univ
    let Pw : MvPolynomial (Fin N × Fin (m + K)) ℝ :=
      ∑ u : Word X N, MvPolynomial.C (w.ofLp u) * ∏ x : X, MvPolynomial.X (u x, phi x)
    have hPw_eval : ∀ M : Fin N × Fin (m + K) → ℝ,
        MvPolynomial.eval M Pw = ∑ u : Word X N, w.ofLp u * ∏ x : X, M (u x, phi x) := by
      intro M
      simp [Pw, map_sum, map_mul, map_prod]
    have hmon_apply : ∀ (u : Word X N) (a : Fin N) (col : Fin (m + K)),
        mon u (a, col) = (Finset.univ.filter fun x : X => u x = a ∧ phi x = col).card := by
      intro u a col
      have hsum_app : ∀ s : Finset X,
          (∑ x ∈ s, (Finsupp.single (u x, phi x) 1 : Fin N × Fin (m + K) →₀ ℕ)) (a, col) =
          ∑ x ∈ s, (Finsupp.single (u x, phi x) 1 : Fin N × Fin (m + K) →₀ ℕ) (a, col) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s' hx ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
      dsimp only [mon]
      rw [hsum_app Finset.univ]
      have hterm : ∀ x : X, (Finsupp.single (u x, phi x) 1 : Fin N × Fin (m + K) →₀ ℕ) (a, col) =
          if u x = a ∧ phi x = col then 1 else 0 := by
        intro x
        rw [Finsupp.single_apply]
        by_cases h : u x = a ∧ phi x = col
        · simp [h]
        · have hne : (u x, phi x) ≠ (a, col) := fun heq => h ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
          simp [h, hne]
      simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
    have hw_same_mon : ∀ u₁ u₂ : Word X N, mon u₁ = mon u₂ → w.ofLp u₁ = w.ofLp u₂ := by
      intro u₁ u₂ hmon
      have hexc_eq : ∀ x ∈ Exc, u₁ x = u₂ x := by
        intro x hx
        have h1 := congr_fun (congr_arg DFunLike.coe hmon) (u₁ x, phi x)
        rw [hmon_apply, hmon_apply] at h1
        have hpos : 0 < (Finset.univ.filter fun y : X => u₂ y = u₁ x ∧ phi y = phi x).card := by
          rw [← h1]
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl, rfl⟩⟩
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hyu, hyphi⟩ := (Finset.mem_filter.mp hy).2
        have hyx : y = x := by
          by_cases hyE : y ∈ Exc
          · simp only [phi, hx, hyE, dite_true] at hyphi
            have hval : (eExc ⟨y, hyE⟩).1 = (eExc ⟨x, hx⟩).1 := by
              have := congr_arg Fin.val hyphi
              simp only [Fin.val_natAdd] at this
              omega
            have := eExc.injective (Fin.ext hval)
            exact congr_arg Subtype.val this
          · exfalso
            simp only [phi, hx, hyE, dite_true, dite_false] at hyphi
            have h1 := congr_arg Fin.val hyphi
            simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
            have := (blkOf y).2
            omega
        rw [hyx] at hyu
        exact hyu.symm
      have hblk_perm : ∀ r : Fin m, ∃ σ : Equiv.Perm (Fin (n r)),
          (∀ i ∈ S r, σ i = i) ∧ (∀ i : Fin (n r), u₂ (B r i) = u₁ (B r (σ i))) := by
        intro r
        let T := {i : Fin (n r) // i ∉ S r}
        have hcnt : ∀ a : Fin N,
            (Finset.univ.filter fun i : T => u₁ (B r i.1) = a).card =
            (Finset.univ.filter fun i : T => u₂ (B r i.1) = a).card := by
          intro a
          have hbij : ∀ u : Word X N,
              (Finset.univ.filter fun i : T => u (B r i.1) = a).card =
              (Finset.univ.filter fun x : X => u x = a ∧ phi x = Fin.castAdd K r).card := by
            intro u
            refine Finset.card_bij (fun i _ => B r i.1) ?_ ?_ ?_
            · intro i hi
              have hui : u (B r i.1) = a := (Finset.mem_filter.mp hi).2
              have hnotE : B r i.1 ∉ Exc := by
                simp only [Exc, Finset.mem_filter, Finset.mem_univ, true_and]
                rintro ⟨r', j, hjS, hEq⟩
                have hr' : r' = r := by
                  by_contra hne; exact hdisj r' r hne j i.1 hEq
                rcases hr' with rfl
                exact i.2 ((B r').injective hEq ▸ hjS)
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui, ?_⟩
              simp [phi, hnotE, hblkOf_B]
            · intro i₁ _ i₂ _ h
              exact Subtype.ext ((B r).injective h)
            · intro x hx
              obtain ⟨hux, hxphi⟩ := (Finset.mem_filter.mp hx).2
              have hnotE : x ∉ Exc := by
                intro hxE
                simp only [phi, hxE, dite_true] at hxphi
                have := congr_arg Fin.val hxphi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at this
                have := r.2; omega
              simp only [phi, hnotE, dite_false] at hxphi
              have hbr : blkOf x = r := Fin.castAdd_injective m K hxphi
              have hex_i : ∃ i : Fin (n r), B r i = x := by
                rw [← hbr]; exact hblkOf_spec x
              obtain ⟨i, hi⟩ := hex_i
              have hiS : i ∉ S r := fun hmem => hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ x, r, i, hmem, hi⟩)
              exact ⟨⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hux⟩, hi⟩
          rw [hbij u₁, hbij u₂, ← hmon_apply, ← hmon_apply, hmon]
        obtain ⟨σT, hσT⟩ := exists_perm_of_same_colorCount (fun i : T => u₁ (B r i.1))
          (fun i : T => u₂ (B r i.1)) hcnt
        let σ : Equiv.Perm (Fin (n r)) :=
          { toFun := fun i => if h : i ∈ S r then i else (σT ⟨i, h⟩).1
            invFun := fun i => if h : i ∈ S r then i else (σT.symm ⟨i, h⟩).1
            left_inv := fun i => by
              by_cases h : i ∈ S r
              · simp [h]
              · have h2 : (σT ⟨i, h⟩).1 ∉ S r := (σT ⟨i, h⟩).2
                simp [h, h2]
            right_inv := fun i => by
              by_cases h : i ∈ S r
              · simp [h]
              · have h2 : (σT.symm ⟨i, h⟩).1 ∉ S r := (σT.symm ⟨i, h⟩).2
                simp [h, h2] }
        refine ⟨σ, fun i hi => by simp [σ, hi], fun i => ?_⟩
        by_cases hi : i ∈ S r
        · simp only [σ, Equiv.coe_fn_mk, hi, dite_true]
          have hE : B r i ∈ Exc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, i, hi, rfl⟩
          exact (hexc_eq (B r i) hE).symm
        · simp only [σ, Equiv.coe_fn_mk, hi, dite_false]
          exact hσT ⟨i, hi⟩
      choose σ hσS hσu using hblk_perm
      have hwalk : ∀ (t : ℕ) (ht : t ≤ m),
          let ut : Word X N := fun x => if (blkOf x).1 < t then u₂ x else u₁ x
          w.ofLp ut = w.ofLp u₁ := by
        intro t
        induction t with
        | zero =>
          intro _; apply congr_arg w.ofLp; funext x; simp
        | succ t' ih =>
          intro ht
          let rt : Fin m := ⟨t', by omega⟩
          let uprev : Word X N := fun x => if (blkOf x).1 < t' then u₂ x else u₁ x
          let unext : Word X N := fun x => if (blkOf x).1 < t' + 1 then u₂ x else u₁ x
          have hstep : unext = uprev ∘ ⇑(embPerm (B rt) (σ rt)) := by
            funext x
            simp only [Function.comp_apply]
            by_cases hx : ∃ i : Fin (n rt), B rt i = x
            · obtain ⟨i, rfl⟩ := hx
              rw [embPerm_apply_mem]
              have hb1 : blkOf (B rt i) = rt := hblkOf_B rt i
              have hb2 : blkOf (B rt (σ rt i)) = rt := hblkOf_B rt (σ rt i)
              have hlt1 : (blkOf (B rt i)).1 < t' + 1 := by rw [hb1]; dsimp [rt]; omega
              have hnot2 : ¬ (blkOf (B rt (σ rt i))).1 < t' := by rw [hb2]; dsimp [rt]; omega
              simp only [unext, uprev, hlt1, hnot2, ite_true, ite_false]
              exact hσu rt i
            · have hnot : ∀ i : Fin (n rt), B rt i ≠ x := fun i hi => hx ⟨i, hi⟩
              rw [embPerm_apply_not_mem (B rt) (σ rt) hnot]
              have hne_rt : blkOf x ≠ rt := by
                intro heq
                have hex_i : ∃ i : Fin (n rt), B rt i = x := by
                  rw [← heq]; exact hblkOf_spec x
                obtain ⟨i, hi⟩ := hex_i
                exact hnot i hi
              have hval_ne : (blkOf x).1 ≠ t' := fun h => hne_rt (Fin.ext h)
              have hiff : (blkOf x).1 < t' + 1 ↔ (blkOf x).1 < t' := by omega
              dsimp only [unext, uprev]
              simp only [hiff]
          change w.ofLp unext = w.ofLp u₁
          rw [hstep, hw_sym rt (σ rt) (hσS rt) uprev]
          exact ih (by omega)
      have hfin := hwalk m le_rfl
      have hm_eq : (fun x : X => if (blkOf x).1 < m then u₂ x else u₁ x) = u₂ := by
        funext x; simp [(blkOf x).2]
      dsimp only at hfin
      rw [hm_eq] at hfin
      exact hfin.symm
    have hPw_ne : Pw ≠ 0 := by
      have hex : ∃ u₀ : Word X N, w.ofLp u₀ ≠ 0 := by
        by_contra h0; push Not at h0
        apply hw_ne; ext u; exact h0 u
      obtain ⟨u₀, hu₀⟩ := hex
      intro hPw0
      have hcoeff0 : Pw.coeff (mon u₀) = 0 := by rw [hPw0]; simp
      have hcoeff_val : Pw.coeff (mon u₀) =
          ((Finset.univ.filter fun u : Word X N => mon u = mon u₀).card : ℝ) * w.ofLp u₀ := by
        simp only [Pw, hprod_mon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_monomial]
        rw [← Finset.sum_filter]
        have hcon : ∀ u ∈ Finset.univ.filter (fun u : Word X N => mon u = mon u₀),
            w.ofLp u = w.ofLp u₀ := fun u hu => hw_same_mon u u₀ (Finset.mem_filter.mp hu).2
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
      rw [hcoeff_val] at hcoeff0
      have hcard_pos : (0 : ℝ) < ((Finset.univ.filter fun u : Word X N => mon u = mon u₀).card : ℝ) := by
        have hnat : 0 < (Finset.univ.filter fun u : Word X N => mon u = mon u₀).card :=
          Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, rfl⟩⟩
        exact_mod_cast hnat
      exact hu₀ ((mul_eq_zero.mp hcoeff0).resolve_left (ne_of_gt hcard_pos))
    let detPoly : MvPolynomial (Fin N × Fin (m + K)) ℝ :=
      Matrix.det (Matrix.of fun r c : Fin m => MvPolynomial.X (Fin.castLE hmN r, Fin.castAdd K c))
    let topLeft : (Fin N × Fin (m + K) → ℝ) → Matrix (Fin m) (Fin m) ℝ :=
      fun M => Matrix.of fun r c => M (Fin.castLE hmN r, Fin.castAdd K c)
    have hdet_eval : ∀ M : Fin N × Fin (m + K) → ℝ,
        MvPolynomial.eval M detPoly = (topLeft M).det := by
      intro M
      dsimp only [detPoly]
      rw [RingHom.map_det]
      congr 1; ext r c; simp [topLeft]
    have hdet_ne : detPoly ≠ 0 := by
      intro h0
      let Mid : Fin N × Fin (m + K) → ℝ := fun p => if p.1.1 = p.2.1 then 1 else 0
      have h1 : MvPolynomial.eval Mid detPoly = 0 := by rw [h0]; simp
      rw [hdet_eval] at h1
      have htop1 : topLeft Mid = 1 := by
        ext r c
        simp only [topLeft, Mid, Fin.val_castLE, Fin.val_castAdd, Matrix.one_apply]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : r.1 ≠ c.1 := fun h => hrc (Fin.ext h)
          simp [hrc, hne]
      rw [htop1, Matrix.det_one] at h1
      exact one_ne_zero h1
    by_contra hlt
    push Not at hlt
    have hprod_zero : ∀ M : Fin N × Fin (m + K) → ℝ, MvPolynomial.eval M (Pw * detPoly) = 0 := by
      intro M
      rw [map_mul, hdet_eval]
      by_cases hdet0 : (topLeft M).det = 0
      · rw [hdet0, mul_zero]
      · suffices hPwM : MvPolynomial.eval M Pw = 0 by rw [hPwM, zero_mul]
        rw [hPw_eval]
        have hunit : IsUnit (topLeft M).det := isUnit_iff_ne_zero.mpr hdet0
        let Ainv : Matrix (Fin m) (Fin m) ℝ := (topLeft M)⁻¹
        have hAinv_mul : Ainv * topLeft M = 1 := Matrix.nonsing_inv_mul (topLeft M) hunit
        let coeff : Fin N → Fin m → ℝ := fun a i =>
          - ∑ j : Fin m, M (a, Fin.castAdd K j) * Ainv j i
        let M' : Fin N × Fin (m + K) → ℝ := fun p =>
          if m ≤ p.1.1 then M p + ∑ i : Fin m, coeff p.1 i * M (Fin.castLE hmN i, p.2) else M p
        rw [← evalP_multi_rowOp hmN phi w hw_top coeff M]
        have hM'_zero : ∀ (a : Fin N) (c : Fin m), m ≤ a.1 → M' (a, Fin.castAdd K c) = 0 := by
          intro a c ha
          simp only [M', ha, ite_true, coeff]
          have hsum : ∑ i : Fin m, (- ∑ j : Fin m, M (a, Fin.castAdd K j) * Ainv j i) *
              M (Fin.castLE hmN i, Fin.castAdd K c) = - M (a, Fin.castAdd K c) := by
            have h1 : ∑ i : Fin m, (- ∑ j : Fin m, M (a, Fin.castAdd K j) * Ainv j i) *
                M (Fin.castLE hmN i, Fin.castAdd K c) =
                - ∑ j : Fin m, M (a, Fin.castAdd K j) *
                  ∑ i : Fin m, Ainv j i * topLeft M i c := by
              simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
              rw [Finset.sum_comm]
              congr 1; apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _; dsimp [topLeft]; ring
            rw [h1]
            have hmul_entry : ∀ j : Fin m, ∑ i : Fin m, Ainv j i * topLeft M i c =
                if j = c then 1 else 0 := by
              intro j
              have := congr_fun (congr_fun hAinv_mul j) c
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp_rw [hmul_entry]
            simp
          rw [hsum]; ring
        apply Finset.sum_eq_zero; intro u _
        by_cases hcc : colorCount u = nu
        · have hhigh_card : (Finset.univ.filter fun x : X => m ≤ (u x).1).card =
              ∑ a ∈ Finset.univ.filter (fun a : Fin N => m ≤ a.1), nu a := by
            have h1 := Finset.card_eq_sum_card_fiberwise
              (s := Finset.univ.filter fun x : X => m ≤ (u x).1)
              (t := Finset.univ.filter fun a : Fin N => m ≤ a.1) (f := u)
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            rw [h1]
            apply Finset.sum_congr rfl; intro a ha
            have ha_m : m ≤ a.1 := (Finset.mem_filter.mp ha).2
            have hfilt : (Finset.univ.filter fun x : X => m ≤ (u x).1).filter (fun x => u x = a) =
                Finset.univ.filter fun x : X => u x = a := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · exact fun h => h.2
              · intro h; exact ⟨h.symm ▸ ha_m, h⟩
            rw [hfilt, ← hcc]; rfl
          have hex_out : ∃ x₀ : X, m ≤ (u x₀).1 ∧ x₀ ∉ Exc := by
            by_contra hall; push Not at hall
            have hsub : Finset.univ.filter (fun x : X => m ≤ (u x).1) ⊆ Exc :=
              fun x hx => hall x (Finset.mem_filter.mp hx).2
            have hle := Finset.card_le_card hsub
            rw [hhigh_card, hExc_card] at hle
            omega
          obtain ⟨x₀, hx₀m, hx₀notE⟩ := hex_out
          have hphi_x₀ : phi x₀ = Fin.castAdd K (blkOf x₀) := by simp [phi, hx₀notE]
          have hprod0 : ∏ x : X, M' (u x, phi x) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ x₀)
            rw [hphi_x₀]
            exact hM'_zero (u x₀) (blkOf x₀) hx₀m
          rw [hprod0, mul_zero]
        · rw [hw_top.1 u hcc, zero_mul]
    have hpoly0 : Pw * detPoly = 0 := by
      apply MvPolynomial.funext
      intro M
      rw [hprod_zero M, map_zero]
    rcases mul_eq_zero.mp hpoly0 with h1 | h2
    · exact hPw_ne h1
    · exact hdet_ne h2
  · have hempty : Finset.univ.filter (fun a : Fin N => m ≤ a.1) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := a.2; omega
    rw [hempty, Finset.sum_empty]
    exact Nat.zero_le _

end PolyRowReduction

section TorusPartition

private def segLen (R q : ℕ) (t : Fin q) : ℕ :=
  if t.1 < R % q then R / q + 1 else R / q

private def segStart (R q : ℕ) (t : Fin q) : ℕ :=
  t.1 * (R / q) + min t.1 (R % q)

private lemma segLen_pos {R q : ℕ} (hq1 : 1 ≤ q) (hqR : q ≤ R) (t : Fin q) :
    1 ≤ segLen R q t := by
  have hd : 1 ≤ R / q := Nat.div_pos hqR (by omega)
  unfold segLen
  split_ifs <;> omega

private lemma segLen_le {R q : ℕ} (hq1 : 1 ≤ q) (t : Fin q) :
    segLen R q t ≤ (R + q - 1) / q := by
  unfold segLen
  have hdiv : R = q * (R / q) + R % q := (Nat.div_add_mod R q).symm
  have hmod : R % q < q := Nat.mod_lt R (by omega)
  split_ifs with hlt
  · have hge : q * (R / q + 1) ≤ R + q - 1 := by
      have : 1 ≤ R % q := by omega
      rw [mul_add, mul_one]
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  · exact Nat.div_le_div_right (by omega)

private lemma segStart_add_len {R q : ℕ} (t : Fin q) :
    segStart R q t + segLen R q t = (t.1 + 1) * (R / q) + min (t.1 + 1) (R % q) := by
  unfold segStart segLen
  split_ifs with hlt
  · have h1 : min t.1 (R % q) = t.1 := min_eq_left (by omega)
    have h2 : min (t.1 + 1) (R % q) = t.1 + 1 := min_eq_left (by omega)
    rw [h1, h2]; ring
  · have h1 : min t.1 (R % q) = R % q := min_eq_right (by omega)
    have h2 : min (t.1 + 1) (R % q) = R % q := min_eq_right (by omega)
    rw [h1, h2]; ring

private lemma segStart_add_len_le {R q : ℕ} (_hq1 : 1 ≤ q) (t : Fin q) :
    segStart R q t + segLen R q t ≤ R := by
  rw [segStart_add_len]
  have hdiv : q * (R / q) + R % q = R := Nat.div_add_mod R q
  have ht : t.1 + 1 ≤ q := t.2
  have h1 : (t.1 + 1) * (R / q) ≤ q * (R / q) := Nat.mul_le_mul_right _ ht
  have h2 : min (t.1 + 1) (R % q) ≤ R % q := min_le_right _ _
  omega

private lemma seg_disjoint {R q : ℕ} {t₁ t₂ : Fin q} (hne : t₁ ≠ t₂)
    (a₁ : Fin (segLen R q t₁)) (a₂ : Fin (segLen R q t₂)) :
    segStart R q t₁ + a₁.1 ≠ segStart R q t₂ + a₂.1 := by
  have hmono : ∀ {u v : Fin q}, u.1 < v.1 → segStart R q u + segLen R q u ≤ segStart R q v := by
    intro u v huv
    rw [segStart_add_len]
    unfold segStart
    have h1 : (u.1 + 1) * (R / q) ≤ v.1 * (R / q) := Nat.mul_le_mul_right _ (by omega)
    have h2 : min (u.1 + 1) (R % q) ≤ min v.1 (R % q) := min_le_min_right _ (by omega)
    omega
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have := hmono hlt; have := a₁.2; omega
  · have := hmono hgt; have := a₂.2; omega

private lemma seg_cover {R q : ℕ} (hq1 : 1 ≤ q) (_hqR : q ≤ R) (y : ℕ) (hy : y < R) :
    ∃ (t : Fin q) (a : Fin (segLen R q t)), segStart R q t + a.1 = y := by
  have hex : ∃ t : Fin q, segStart R q t ≤ y := ⟨⟨0, by omega⟩, by simp [segStart]⟩
  let S := Finset.univ.filter fun t : Fin q => segStart R q t ≤ y
  have hSne : S.Nonempty := by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t := S.max' hSne
  have ht_le : segStart R q t ≤ y := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hy_lt : y < segStart R q t + segLen R q t := by
    by_cases hlast : t.1 + 1 < q
    · let t' : Fin q := ⟨t.1 + 1, hlast⟩
      have ht'_not : t' ∉ S := fun h => by
        have hle := Finset.le_max' S t' h
        have : t'.1 ≤ t.1 := hle
        dsimp [t'] at this; omega
      have hgt : y < segStart R q t' := by
        by_contra hle; push Not at hle
        exact ht'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t', hle⟩)
      rw [segStart_add_len]
      exact hgt
    · have htq : t.1 + 1 = q := by have := t.2; omega
      rw [segStart_add_len, htq, min_eq_right (le_of_lt (Nat.mod_lt R (by omega))),
          Nat.div_add_mod R q]
      exact hy
  exact ⟨t, ⟨y - segStart R q t, by omega⟩, by dsimp only; omega⟩

noncomputable def torusEnergy (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) : ℝ :=
  ∑ e : Torus l × Fin 3, hForm (wordAction (Torus l) ((l + 3) ^ 3)) e.1 (edgeTip e.1 e.2) v.ofLp

noncomputable def d_weight {N : ℕ} (nu : Fin N → ℕ) : ℝ :=
  ∑ a : Fin N, (a.1 : ℝ) * (nu a : ℝ)

lemma torusEnergy_nonneg (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    0 ≤ torusEnergy l v :=
  Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _

lemma torus_topVec_tail_q (l q : ℕ) (hq1 : 1 ≤ q) (hqR : q ≤ l + 3)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_top : IsTopVec (Torus l) ((l + 3) ^ 3) v nu) (hv_ne : v ≠ 0) :
    ((∑ a ∈ Finset.univ.filter (fun a : Fin ((l + 3) ^ 3) => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 ≤
      12 * (((l + 3 + q - 1) / q : ℕ) : ℝ) ^ 2 * torusEnergy l v := by
  classical
  let R := l + 3
  let N := R ^ 3
  let L := (R + q - 1) / q
  let eIdx : Fin (q ^ 3) ≃ Fin q × Fin q × Fin q :=
    Fintype.equivOfCardEq (by simp [pow_three])
  let s0 : Fin (q ^ 3) → ℕ := fun r => segLen R q (eIdx r).1
  let s1 : Fin (q ^ 3) → ℕ := fun r => segLen R q (eIdx r).2.1
  let s2 : Fin (q ^ 3) → ℕ := fun r => segLen R q (eIdx r).2.2
  let orig : Fin (q ^ 3) → Torus l := fun r j => match j with
    | 0 => (segStart R q (eIdx r).1 : ZMod R)
    | 1 => (segStart R q (eIdx r).2.1 : ZMod R)
    | 2 => (segStart R q (eIdx r).2.2 : ZMod R)
  let n : Fin (q ^ 3) → ℕ := fun r => s0 r * s1 r * s2 r
  have hn : ∀ r : Fin (q ^ 3), 1 ≤ n r := fun r => by
    have h0 := segLen_pos hq1 hqR (eIdx r).1
    have h1 := segLen_pos hq1 hqR (eIdx r).2.1
    have h2 := segLen_pos hq1 hqR (eIdx r).2.2
    exact Nat.mul_pos (Nat.mul_pos h0 h1) h2
  let eBox : ∀ r : Fin (q ^ 3), Fin (n r) ≃ BoxPt (s0 r) (s1 r) (s2 r) := fun r =>
    Fintype.equivOfCardEq (by simp [n, BoxPt, mul_assoc])
  have hbox_inj : ∀ r : Fin (q ^ 3), Function.Injective (fun p : BoxPt (s0 r) (s1 r) (s2 r) => boxEmb (orig r) p) := by
    intro r
    exact boxEmb_injective (orig r)
      (le_trans (Nat.le_add_left _ _) (segStart_add_len_le hq1 (eIdx r).1))
      (le_trans (Nat.le_add_left _ _) (segStart_add_len_le hq1 (eIdx r).2.1))
      (le_trans (Nat.le_add_left _ _) (segStart_add_len_le hq1 (eIdx r).2.2))
  let B : ∀ r : Fin (q ^ 3), Fin (n r) ↪ Torus l := fun r =>
    ⟨fun i => boxEmb (orig r) (eBox r i), (hbox_inj r).comp (eBox r).injective⟩
  have hval_box : ∀ (r : Fin (q ^ 3)) (p : BoxPt (s0 r) (s1 r) (s2 r)),
      (boxEmb (orig r) p 0).val = segStart R q (eIdx r).1 + p.1.1 ∧
      (boxEmb (orig r) p 1).val = segStart R q (eIdx r).2.1 + p.2.1.1 ∧
      (boxEmb (orig r) p 2).val = segStart R q (eIdx r).2.2 + p.2.2.1 := by
    intro r ⟨a, b, c⟩
    have hlt0 : segStart R q (eIdx r).1 + a.1 < R :=
      lt_of_lt_of_le (Nat.add_lt_add_left a.2 _) (segStart_add_len_le hq1 (eIdx r).1)
    have hlt1 : segStart R q (eIdx r).2.1 + b.1 < R :=
      lt_of_lt_of_le (Nat.add_lt_add_left b.2 _) (segStart_add_len_le hq1 (eIdx r).2.1)
    have hlt2 : segStart R q (eIdx r).2.2 + c.1 < R :=
      lt_of_lt_of_le (Nat.add_lt_add_left c.2 _) (segStart_add_len_le hq1 (eIdx r).2.2)
    refine ⟨?_, ?_, ?_⟩
    · simp only [boxEmb, orig, ← Nat.cast_add]; exact ZMod.val_natCast_of_lt hlt0
    · simp only [boxEmb, orig, ← Nat.cast_add]; exact ZMod.val_natCast_of_lt hlt1
    · simp only [boxEmb, orig, ← Nat.cast_add]; exact ZMod.val_natCast_of_lt hlt2
  have hdisj : ∀ r₁ r₂ : Fin (q ^ 3), r₁ ≠ r₂ → ∀ i j, B r₁ i ≠ B r₂ j := by
    intro r₁ r₂ hne i j heq
    have hne_idx : eIdx r₁ ≠ eIdx r₂ := fun h => hne (eIdx.injective h)
    have h0 := hval_box r₁ (eBox r₁ i)
    have h1 := hval_box r₂ (eBox r₂ j)
    have hc0 : segStart R q (eIdx r₁).1 + (eBox r₁ i).1.1 = segStart R q (eIdx r₂).1 + (eBox r₂ j).1.1 := by
      rw [← h0.1, ← h1.1]; exact congr_arg (fun x : Torus l => (x 0).val) heq
    have hc1 : segStart R q (eIdx r₁).2.1 + (eBox r₁ i).2.1.1 = segStart R q (eIdx r₂).2.1 + (eBox r₂ j).2.1.1 := by
      rw [← h0.2.1, ← h1.2.1]; exact congr_arg (fun x : Torus l => (x 1).val) heq
    have hc2 : segStart R q (eIdx r₁).2.2 + (eBox r₁ i).2.2.1 = segStart R q (eIdx r₂).2.2 + (eBox r₂ j).2.2.1 := by
      rw [← h0.2.2, ← h1.2.2]; exact congr_arg (fun x : Torus l => (x 2).val) heq
    have he0 : (eIdx r₁).1 = (eIdx r₂).1 := by
      by_contra h; exact seg_disjoint h _ _ hc0
    have he1 : (eIdx r₁).2.1 = (eIdx r₂).2.1 := by
      by_contra h; exact seg_disjoint h _ _ hc1
    have he2 : (eIdx r₁).2.2 = (eIdx r₂).2.2 := by
      by_contra h; exact seg_disjoint h _ _ hc2
    exact hne_idx (Prod.ext he0 (Prod.ext he1 he2))
  have hcov : ∀ x : Torus l, ∃ r : Fin (q ^ 3), ∃ i : Fin (n r), B r i = x := by
    intro x
    obtain ⟨t0, a0, ha0⟩ := seg_cover hq1 hqR (x 0).val (ZMod.val_lt (x 0))
    obtain ⟨t1, a1, ha1⟩ := seg_cover hq1 hqR (x 1).val (ZMod.val_lt (x 1))
    obtain ⟨t2, a2, ha2⟩ := seg_cover hq1 hqR (x 2).val (ZMod.val_lt (x 2))
    let r : Fin (q ^ 3) := eIdx.symm (t0, t1, t2)
    have hr : eIdx r = (t0, t1, t2) := eIdx.apply_symm_apply _
    have hs0 : s0 r = segLen R q t0 := by simp [s0, hr]
    have hs1 : s1 r = segLen R q t1 := by simp [s1, hr]
    have hs2 : s2 r = segLen R q t2 := by simp [s2, hr]
    let p : BoxPt (s0 r) (s1 r) (s2 r) :=
      (⟨a0.1, by rw [hs0]; exact a0.2⟩, ⟨a1.1, by rw [hs1]; exact a1.2⟩, ⟨a2.1, by rw [hs2]; exact a2.2⟩)
    refine ⟨r, (eBox r).symm p, ?_⟩
    dsimp only [B, Function.Embedding.coeFn_mk]
    rw [(eBox r).apply_symm_apply p]
    funext j
    have hv := hval_box r p
    fin_cases j
    · exact ZMod.val_injective (l + 3) (by change (boxEmb (orig r) p 0).val = (x 0).val; rw [hv.1]; simp [p, hr]; exact ha0)
    · exact ZMod.val_injective (l + 3) (by change (boxEmb (orig r) p 1).val = (x 1).val; rw [hv.2.1]; simp [p, hr]; exact ha1)
    · exact ZMod.val_injective (l + 3) (by change (boxEmb (orig r) p 2).val = (x 2).val; rw [hv.2.2]; simp [p, hr]; exact ha2)
  let E_box : Fin (q ^ 3) → ℝ := fun r =>
    boxEnergy (wordAction (Torus l) N) (orig r) (s0 r) (s1 r) (s2 r) v.ofLp
  have hE_box : ∀ r : Fin (q ^ 3),
      ∑ i : Fin (n r), ∑ j : Fin (n r), hForm (wordAction (Torus l) N) (B r i) (B r j) v.ofLp ≤
        (3 * (L : ℝ) ^ 2) * (n r : ℝ) * E_box r := by
    intro r
    have hrew : ∑ i : Fin (n r), ∑ j : Fin (n r), hForm (wordAction (Torus l) N) (B r i) (B r j) v.ofLp =
        ∑ p₁ : BoxPt (s0 r) (s1 r) (s2 r), ∑ p₂ : BoxPt (s0 r) (s1 r) (s2 r),
          hForm (wordAction (Torus l) N) (boxEmb (orig r) p₁) (boxEmb (orig r) p₂) v.ofLp := by
      refine Fintype.sum_equiv (eBox r) _ _ fun i => ?_
      exact Fintype.sum_equiv (eBox r) _ _ fun j => rfl
    rw [hrew]
    exact box_complete_bound (wordAction (Torus l) N) (orig r)
      (segLen_le hq1 (eIdx r).1) (segLen_le hq1 (eIdx r).2.1) (segLen_le hq1 (eIdx r).2.2) v.ofLp
  have hsum_E : ∑ r : Fin (q ^ 3), E_box r ≤ torusEnergy l v := by
    have hbox_le : ∀ r : Fin (q ^ 3),
        E_box r ≤ ∑ i : Fin (n r), ∑ d : Fin 3,
          hForm (wordAction (Torus l) N) (B r i) (edgeTip (B r i) d) v.ofLp := by
      intro r
      have hrew : ∑ i : Fin (n r), ∑ d : Fin 3,
          hForm (wordAction (Torus l) N) (B r i) (edgeTip (B r i) d) v.ofLp =
          (∑ a : Fin (s0 r), ∑ b : Fin (s1 r), ∑ c : Fin (s2 r),
            hForm (wordAction (Torus l) N) (boxEmb (orig r) (a, b, c)) (edgeTip (boxEmb (orig r) (a, b, c)) 0) v.ofLp) +
          (∑ a : Fin (s0 r), ∑ b : Fin (s1 r), ∑ c : Fin (s2 r),
            hForm (wordAction (Torus l) N) (boxEmb (orig r) (a, b, c)) (edgeTip (boxEmb (orig r) (a, b, c)) 1) v.ofLp) +
          (∑ a : Fin (s0 r), ∑ b : Fin (s1 r), ∑ c : Fin (s2 r),
            hForm (wordAction (Torus l) N) (boxEmb (orig r) (a, b, c)) (edgeTip (boxEmb (orig r) (a, b, c)) 2) v.ofLp) := by
        have h1 : ∑ i : Fin (n r), ∑ d : Fin 3,
            hForm (wordAction (Torus l) N) (B r i) (edgeTip (B r i) d) v.ofLp =
            ∑ p : BoxPt (s0 r) (s1 r) (s2 r), ∑ d : Fin 3,
              hForm (wordAction (Torus l) N) (boxEmb (orig r) p) (edgeTip (boxEmb (orig r) p) d) v.ofLp :=
          Fintype.sum_equiv (eBox r) _ _ fun _ => rfl
        rw [h1]
        simp only [Fin.sum_univ_three, Finset.sum_add_distrib, Fintype.sum_prod_type]
      rw [hrew]
      dsimp only [E_box, boxEnergy]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
          split_ifs; exact le_rfl; exact hForm_nonneg _ _ _ _
      · exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
          split_ifs; exact le_rfl; exact hForm_nonneg _ _ _ _
      · exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
          split_ifs; exact le_rfl; exact hForm_nonneg _ _ _ _
    refine le_trans (Finset.sum_le_sum fun r _ => hbox_le r) (le_of_eq ?_)
    let f : Torus l → ℝ := fun x => ∑ d : Fin 3, hForm (wordAction (Torus l) N) x (edgeTip x d) v.ofLp
    have hpart : (Finset.univ : Finset (Torus l)) = Finset.univ.biUnion fun r : Fin (q ^ 3) => Finset.univ.image (B r) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_and, true_iff]
      exact hcov x
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (q ^ 3)))) (fun r => Finset.univ.image (B r)) := by
      intro r₁ _ r₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx₂
      exact hdisj r₁ r₂ hne i₁ i₂ heq.symm
    have hsum_eq : ∑ r : Fin (q ^ 3), ∑ i : Fin (n r), f (B r i) = ∑ x : Torus l, f x := by
      calc
        ∑ r : Fin (q ^ 3), ∑ i : Fin (n r), f (B r i)
            = ∑ r : Fin (q ^ 3), ∑ x ∈ Finset.univ.image (B r), f x := by
              apply Finset.sum_congr rfl; intro r _
              exact (Finset.sum_image (fun a _ b _ h => (B r).injective h)).symm
        _ = ∑ x ∈ Finset.univ.biUnion (fun r : Fin (q ^ 3) => Finset.univ.image (B r)), f x :=
              (Finset.sum_biUnion hpw).symm
        _ = ∑ x : Torus l, f x := by rw [← hpart]
    exact hsum_eq.trans (Fintype.sum_prod_type
      (fun e : Torus l × Fin 3 => hForm (wordAction (Torus l) N) e.1 (edgeTip e.1 e.2) v.ofLp)).symm
  obtain ⟨S, w, hw_ne, hw_top, hw_sym, hcard_bd⟩ :=
    block_sym_decomp N n hn B hdisj hv_top hv_ne (3 * (L : ℝ) ^ 2) E_box hE_box
  have htail_le := topVec_tail_le_exceptional n B hdisj hcov S hw_ne hw_top hw_sym
  have htailR : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) ≤
      ((∑ r : Fin (q ^ 3), (S r).card : ℕ) : ℝ) := by exact_mod_cast htail_le
  have h1 : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 ≤
      4 * (3 * (L : ℝ) ^ 2) * ∑ r : Fin (q ^ 3), E_box r :=
    le_trans (mul_le_mul_of_nonneg_right htailR (sq_nonneg _)) hcard_bd
  have hL_nn : (0 : ℝ) ≤ 12 * (L : ℝ) ^ 2 := by positivity
  calc
    ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2
        ≤ 12 * (L : ℝ) ^ 2 * ∑ r : Fin (q ^ 3), E_box r := by linarith
    _ ≤ 12 * (L : ℝ) ^ 2 * torusEnergy l v := mul_le_mul_of_nonneg_left hsum_E hL_nn

end TorusPartition

section TopVecDBound

private lemma rpow_neg_two_thirds_le_three_diff (b : ℕ) (hb : 1 ≤ b) :
    (b : ℝ) ^ (-(2 : ℝ) / 3) ≤
      3 * ((b : ℝ) ^ ((1 : ℝ) / 3) - ((b - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb1_nn : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  set x : ℝ := (b : ℝ) ^ ((1 : ℝ) / 3)
  set y : ℝ := ((b - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hb_pos _
  have hy_nn : 0 ≤ y := Real.rpow_nonneg hb1_nn _
  have hyx : y ≤ x := Real.rpow_le_rpow hb1_nn (by exact_mod_cast (by omega : b - 1 ≤ b)) (by norm_num)
  have hx3 : x ^ 3 = (b : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb_pos)]
    norm_num
  have hy3 : y ^ 3 = ((b - 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb1_nn]
    norm_num
  have hdiff3 : x ^ 3 - y ^ 3 = 1 := by
    rw [hx3, hy3]
    have : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by
      have : b = b - 1 + 1 := by omega
      exact_mod_cast this
    linarith
  have hfact : (x - y) * (x ^ 2 + x * y + y ^ 2) = 1 := by
    have : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
    linarith
  have hquad : x ^ 2 + x * y + y ^ 2 ≤ 3 * x ^ 2 := by nlinarith
  have hone_le : 1 ≤ 3 * x ^ 2 * (x - y) := by nlinarith
  have hx2_eq : x ^ 2 = (b : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb_pos)]
    norm_num
  have hneg : (b : ℝ) ^ (-(2 : ℝ) / 3) = (x ^ 2)⁻¹ := by
    rw [hx2_eq, ← Real.rpow_neg (le_of_lt hb_pos)]
    congr 1; ring
  rw [hneg]
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  rw [inv_le_iff_one_le_mul₀ hx2_pos]
  linarith

private lemma sum_rpow_neg_two_thirds_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ b ∈ Finset.Ico 1 N, (b : ℝ) ^ (-(2 : ℝ) / 3) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ∑ b ∈ Finset.Ico 1 k, (b : ℝ) ^ (-(2 : ℝ) / 3) ≤ 3 * ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k' ih =>
      intro _
      by_cases hk0 : k' = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k' := by omega
        have hsplit : Finset.Ico 1 (k' + 1) = insert k' (Finset.Ico 1 k') := by
          ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : k' ∉ Finset.Ico 1 k' := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have h1 := ih hk1
        have h2 := rpow_neg_two_thirds_le_three_diff k' hk1
        have hsub : k' + 1 - 1 = k' := by omega
        rw [hsub]
        linarith
  have h := hstep N hN
  have hmono : ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : N - 1 ≤ N)) (by norm_num)
  linarith

theorem topVec_d_bound (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_top : IsTopVec (Torus l) ((l + 3) ^ 3) v nu) (hv_ne : v ≠ 0) :
    d_weight nu * ‖v‖ ^ 2 ≤ 576 * (((l + 3) ^ 3 : ℕ) : ℝ) * torusEnergy l v := by
  let R := l + 3
  let N := R ^ 3
  have hR1 : 1 ≤ R := by omega
  have hN1 : 1 ≤ N := by dsimp [N]; exact Nat.one_le_pow 3 R hR1
  have hd_eq : d_weight nu =
      ∑ b ∈ Finset.Ico 1 N, ((∑ a ∈ Finset.univ.filter (fun a : Fin N => b ≤ a.1), nu a : ℕ) : ℝ) := by
    unfold d_weight
    simp_rw [Nat.cast_sum]
    have hrew : ∑ b ∈ Finset.Ico 1 N, ∑ a ∈ Finset.univ.filter (fun a : Fin N => b ≤ a.1), (nu a : ℝ) =
        ∑ b ∈ Finset.Ico 1 N, ∑ a : Fin N, if b ≤ a.1 then (nu a : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_filter]
    rw [hrew, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.Ico 1 N).filter fun b => b ≤ a.1).card = a.1 := by
      have heq : (Finset.Ico 1 N).filter (fun b => b ≤ a.1) = Finset.Icc 1 a.1 := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        have ha2 : a.1 < N := a.2
        omega
      rw [heq, Nat.card_Icc]; omega
    exact_mod_cast hcard.symm
  have htail_b : ∀ b ∈ Finset.Ico 1 N,
      ((∑ a ∈ Finset.univ.filter (fun a : Fin N => b ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 ≤
        192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) * torusEnergy l v := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
    have hbN : b < N := (Finset.mem_Ico.mp hb).2
    let S := (Finset.Icc 1 R).filter fun t => t ^ 3 ≤ b
    have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, by simpa using hb1⟩⟩
    let q := S.max' hSne
    have hq_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
    have hqR : q ≤ R := (Finset.mem_Icc.mp hq_mem.1).2
    have hq3_le : q ^ 3 ≤ b := hq_mem.2
    have hb_le_8q3 : b ≤ 8 * q ^ 3 := by
      by_cases hq_lt : q < R
      · have hnot : q + 1 ∉ S := fun h => by
          have := Finset.le_max' S (q + 1) h; omega
        have hgt : b < (q + 1) ^ 3 := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
        have hcub : (q + 1) ^ 3 ≤ 8 * q ^ 3 := by
          have hq2 : q + 1 ≤ 2 * q := by omega
          calc
            (q + 1) ^ 3 ≤ (2 * q) ^ 3 := Nat.pow_le_pow_left hq2 3
            _ = 8 * q ^ 3 := by ring
        omega
      · have hqeq : q = R := by omega
        rw [hqeq]
        have : b ≤ R ^ 3 := le_of_lt hbN
        nlinarith
    have hsub : Finset.univ.filter (fun a : Fin N => b ≤ a.1) ⊆
        Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      omega
    have hmono_tail : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => b ≤ a.1), nu a : ℕ) : ℝ) ≤
        ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have hq_bd := torus_topVec_tail_q l q hq1 hqR hv_top hv_ne
    have hconst : 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 ≤
        192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) := by
      have hL_le : (((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (R : ℝ) := by
        have hnat : ((R + q - 1) / q) * q ≤ 2 * R := by
          have h1 : ((R + q - 1) / q) * q ≤ R + q - 1 := Nat.div_mul_le_self (R + q - 1) q
          omega
        exact_mod_cast hnat
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
      have hL_sq : (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ 4 * (R : ℝ) ^ 2 := by
        have hsq : (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 =
            ((((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ)) ^ 2 := by ring
        rw [hsq]
        have hnn : 0 ≤ (((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
      have hb23_le : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 * (q : ℝ) ^ 2 := by
        have h8 : (b : ℝ) ≤ 8 * (q : ℝ) ^ 3 := by exact_mod_cast hb_le_8q3
        have h1 : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ (8 * (q : ℝ) ^ 3) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (le_of_lt hb_pos) h8 (by norm_num)
        have h8_eq : (8 * (q : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = 4 * (q : ℝ) ^ 2 := by
          have h8p : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [h8p, ← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
          ring
        linarith
      have hmul : 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ ((2 : ℝ) / 3) ≤
          192 * (R : ℝ) ^ 2 := by
        have h1 : 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ ((2 : ℝ) / 3) ≤
            12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (4 * (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hb23_le (by positivity)
        nlinarith
      have hb23_pos : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hb_pos _
      have hneg : (b : ℝ) ^ (-(2 : ℝ) / 3) = ((b : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hb_pos)]; congr 1; ring
      rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hb23_pos]
      linarith
    have hE_nn : 0 ≤ torusEnergy l v := torusEnergy_nonneg l v
    calc
      ((∑ a ∈ Finset.univ.filter (fun a : Fin N => b ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2
          ≤ ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmono_tail (sq_nonneg _)
      _ ≤ 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * torusEnergy l v := hq_bd
      _ ≤ 192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) * torusEnergy l v :=
        mul_le_mul_of_nonneg_right hconst hE_nn
  rw [hd_eq, Finset.sum_mul]
  have hsum := Finset.sum_le_sum htail_b
  have hN13 : (N : ℝ) ^ ((1 : ℝ) / 3) = (R : ℝ) := by
    have hN_eq : (N : ℝ) = (R : ℝ) ^ (3 : ℕ) := by dsimp [N]; push_cast; rfl
    rw [hN_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]
    norm_num
  have htele := sum_rpow_neg_two_thirds_le N hN1
  rw [hN13] at htele
  have hR2E_nn : 0 ≤ 192 * (R : ℝ) ^ 2 * torusEnergy l v :=
    mul_nonneg (by positivity) (torusEnergy_nonneg l v)
  have hrhs : ∑ b ∈ Finset.Ico 1 N, 192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) * torusEnergy l v =
      (192 * (R : ℝ) ^ 2 * torusEnergy l v) * ∑ b ∈ Finset.Ico 1 N, (b : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring
  rw [hrhs] at hsum
  have hfinal := le_trans hsum (mul_le_mul_of_nonneg_left htele hR2E_nn)
  have hN_cast : (((l + 3) ^ 3 : ℕ) : ℝ) = (R : ℝ) ^ 3 := by dsimp [R]; push_cast; rfl
  rw [hN_cast]
  linarith

end TopVecDBound

end FerroPermCmp
