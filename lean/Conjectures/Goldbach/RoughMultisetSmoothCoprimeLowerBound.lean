import Mathlib

theorem Conjectures.Goldbach.RoughMultisetSmoothCoprimeLowerBound : (by
  classical
  exact
    (∀ (B X y q : ℕ) (I : Fin B → Finset ℕ) (U m : Fin B → ℕ),
      1 ≤ X →
      (∀ b : Fin B, 1 ≤ (I b).card) →
      (∀ b : Fin B, ∀ p ∈ I b, Nat.Prime p ∧ p ≤ y ∧ p ≤ U b ∧ Nat.Coprime p q) →
      (∀ b₁ b₂ : Fin B, b₁ ≠ b₂ → Disjoint (I b₁) (I b₂)) →
      (∏ b : Fin B, (U b) ^ (m b)) ≤ X →
      (∏ b : Fin B, Nat.choose ((I b).card + m b - 1) (m b)) ≤
        ((Finset.Icc 1 X).filter (fun n =>
          (∀ p ∈ n.primeFactors, p ≤ y) ∧ Nat.Coprime n q)).card) ∧
    (∀ (N m : ℕ), 1 ≤ N → 1 ≤ m →
      ((N : ℝ) / (((N + m : ℕ) : ℝ) * ((N + m + 1 : ℕ) : ℝ))) *
          (1 + (m : ℝ) / (N : ℝ)) ^ N * (1 + (N : ℝ) / (m : ℝ)) ^ m ≤
        (Nat.choose (N + m - 1) m : ℝ)) ∧
    (∀ (η K N Ψ L₁ L₂ C_E c : ℝ),
      0 < η → η ≤ 1 →
      1 < K →
      1 - 1 / K = 1 / (2 * (1 + η)) →
      0 < N → 0 < Ψ → 0 < L₁ → 0 < L₂ → 0 < C_E → 0 < c →
      (L₁ ^ ((1 : ℝ) / 2) * L₂ ^ ((1 : ℝ) / 2) * C_E ^ ((1 : ℝ) / 4)) / (c * N) <
        Ψ ^ ((1 + η) / 4) →
      K = (2 + 2 * η) / (1 + 2 * η) ∧
      K < 2 ∧
      L₁ ^ ((1 : ℝ) / 2) * L₂ ^ ((1 : ℝ) / 2) *
        (C_E * Ψ ^ (3 - η)) ^ ((1 : ℝ) / 4) < c * N * Ψ)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: multiset lower bound
    intro B X y q I U m hX hI_card hI_prop hdisj hprod_le
    set S : Finset ℕ := (Finset.Icc 1 X).filter (fun n =>
      (∀ p ∈ n.primeFactors, p ≤ y) ∧ Nat.Coprime n q)
    let blk (b : Fin B) (s : Sym (I b) (m b)) : ℕ := (s.val.map Subtype.val).prod
    let φ (f : ∀ b : Fin B, Sym (I b) (m b)) : ℕ := ∏ b : Fin B, blk b (f b)
    have hmult_pos : ∀ {M : Multiset ℕ}, (∀ p ∈ M, Nat.Prime p) → 1 ≤ M.prod := by
      intro M
      exact Multiset.induction_on M (by simp) fun a s ih h => by
        have ha : 1 ≤ a := (h a (by simp)).pos
        have hs : 1 ≤ s.prod := ih (fun p hp => h p (by simp [hp]))
        simp only [Multiset.prod_cons]
        exact Nat.mul_le_mul ha hs
    have hmult_le : ∀ {M : Multiset ℕ} {u : ℕ}, (∀ p ∈ M, p ≤ u) → M.prod ≤ u ^ M.card := by
      intro M u
      exact Multiset.induction_on M (by simp) fun a s ih h => by
        simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact Nat.mul_le_mul (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))
    have hmult_cop : ∀ {M : Multiset ℕ}, (∀ p ∈ M, Nat.Coprime p q) → Nat.Coprime M.prod q := by
      intro M
      exact Multiset.induction_on M (by simp) fun a s ih h => by
        simp only [Multiset.prod_cons]
        exact Nat.Coprime.mul_left (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))
    have hmult_pf : ∀ {M : Multiset ℕ}, (∀ r ∈ M, Nat.Prime r ∧ r ≤ y) →
        ∀ p ∈ M.prod.primeFactors, p ≤ y := by
      intro M
      exact Multiset.induction_on M (by simp) fun r s ih h p hp => by
        rw [Multiset.prod_cons] at hp
        have hr_ne : r ≠ 0 := (h r (by simp)).1.ne_zero
        have hs_ne : s.prod ≠ 0 := by
          have := hmult_pos (M := s) (fun t ht => (h t (by simp [ht])).1)
          omega
        rw [Nat.primeFactors_mul hr_ne hs_ne, Finset.mem_union] at hp
        rcases hp with hpr | hps
        · rw [(h r (by simp)).1.primeFactors, Finset.mem_singleton] at hpr
          subst hpr
          exact (h p (by simp)).2
        · exact ih (fun t ht => h t (by simp [ht])) p hps
    have hmult_fac : ∀ {M : Multiset ℕ}, (∀ r ∈ M, Nat.Prime r) →
        ∀ p : ℕ, M.prod.factorization p = M.count p := by
      intro M
      exact Multiset.induction_on M (by simp) fun a s ih h p => by
        have ha : Nat.Prime a := h a (by simp)
        have hs_ne : s.prod ≠ 0 := by
          have := hmult_pos (M := s) (fun r hr => h r (by simp [hr]))
          omega
        rw [Multiset.prod_cons, Nat.factorization_mul ha.ne_zero hs_ne, Finsupp.add_apply,
          ha.factorization, Finsupp.single_apply, ih (fun r hr => h r (by simp [hr])) p,
          Multiset.count_cons]
        by_cases hpa : a = p
        · subst hpa; simp; ring
        · simp [hpa, Ne.symm hpa]
    have hmem : ∀ f : ∀ b : Fin B, Sym (I b) (m b), φ f ∈ S := by
      intro f
      have hblk_pos : ∀ b, 1 ≤ blk b (f b) := fun b =>
        hmult_pos (fun p hp => by
          rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩
          exact (hI_prop b x.1 x.2).1)
      have hblk_le : ∀ b, blk b (f b) ≤ (U b) ^ (m b) := fun b => by
        have := hmult_le (M := (f b).val.map Subtype.val) (u := U b) (fun p hp => by
          rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩
          exact (hI_prop b x.1 x.2).2.2.1)
        simpa [blk, Sym.card_coe] using this
      have hblk_cop : ∀ b, Nat.Coprime (blk b (f b)) q := fun b =>
        hmult_cop (fun p hp => by
          rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩
          exact (hI_prop b x.1 x.2).2.2.2)
      have hblk_pf : ∀ b p, p ∈ (blk b (f b)).primeFactors → p ≤ y := fun b =>
        hmult_pf (fun p hp => by
          rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩
          exact ⟨(hI_prop b x.1 x.2).1, (hI_prop b x.1 x.2).2.1⟩)
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact Finset.one_le_prod fun b _ => hblk_pos b
      · exact le_trans (Finset.prod_le_prod fun b _ => hblk_le b) hprod_le
      · intro p hp
        have hprod_pf : ∀ (s : Finset (Fin B)),
            p ∈ (∏ b ∈ s, blk b (f b)).primeFactors →
              ∃ b ∈ s, p ∈ (blk b (f b)).primeFactors := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            intro hp'
            rw [Finset.prod_insert has] at hp'
            have ha_ne : blk a (f a) ≠ 0 := by have := hblk_pos a; omega
            have hs_ne : (∏ b ∈ s, blk b (f b)) ≠ 0 := by
              have : 1 ≤ ∏ b ∈ s, blk b (f b) := Finset.one_le_prod fun b _ => hblk_pos b
              omega
            rw [Nat.primeFactors_mul ha_ne hs_ne, Finset.mem_union] at hp'
            rcases hp' with hpa | hps
            · exact ⟨a, by simp, hpa⟩
            · rcases ih hps with ⟨b, hbs, hpb⟩
              exact ⟨b, by simp [hbs], hpb⟩
        rcases hprod_pf Finset.univ hp with ⟨b, _, hpb⟩
        exact hblk_pf b p hpb
      · exact Nat.coprime_prod_left_iff.mpr fun b _ => hblk_cop b
    let ψ : (∀ b : Fin B, Sym (I b) (m b)) → S := fun f => ⟨φ f, hmem f⟩
    have hψ_inj : Function.Injective ψ := by
      intro f₁ f₂ hEq
      have hφ : φ f₁ = φ f₂ := congrArg Subtype.val hEq
      funext b
      apply Sym.ext
      apply Multiset.ext.mpr
      intro x
      have hfac_eq : ∀ f : ∀ b : Fin B, Sym (I b) (m b),
          (φ f).factorization x.1 = (f b).val.count x := by
        intro f
        have hne : ∀ b' ∈ (Finset.univ : Finset (Fin B)), blk b' (f b') ≠ 0 := by
          intro b' _
          have : 1 ≤ blk b' (f b') := hmult_pos (M := (f b').val.map Subtype.val) (fun p hp => by
            rcases Multiset.mem_map.mp hp with ⟨z, _, rfl⟩
            exact (hI_prop b' z.1 z.2).1)
          omega
        change (∏ b' : Fin B, blk b' (f b')).factorization x.1 = (f b).val.count x
        have hsum_apply : ∀ (s : Finset (Fin B)) (g : Fin B → ℕ →₀ ℕ),
            (∑ b' ∈ s, g b') x.1 = ∑ b' ∈ s, g b' x.1 := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s has ih => simp [Finset.sum_insert has, ih]
        rw [Nat.factorization_prod hne, hsum_apply]
        rw [Finset.sum_eq_single b]
        · rw [hmult_fac (fun r hr => by
            rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
            exact (hI_prop b z.1 z.2).1) x.1]
          exact Multiset.count_map_eq_count' Subtype.val _ Subtype.val_injective x
        · intro b' _ hb'
          rw [hmult_fac (fun r hr => by
            rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
            exact (hI_prop b' z.1 z.2).1) x.1]
          refine Multiset.count_eq_zero.mpr ?_
          intro hx_mem
          rcases Multiset.mem_map.mp hx_mem with ⟨z, _, hz⟩
          have : x.1 ∈ I b' := hz ▸ z.2
          exact Finset.disjoint_left.mp (hdisj b b' hb'.symm) x.2 this
        · simp
      have h1 := hfac_eq f₁
      have h2 := hfac_eq f₂
      rw [hφ] at h1
      exact h1.symm.trans h2
    have hcard_le : Fintype.card (∀ b : Fin B, Sym (I b) (m b)) ≤ Fintype.card S :=
      Fintype.card_le_of_injective ψ hψ_inj
    have hcard_lhs : Fintype.card (∀ b : Fin B, Sym (I b) (m b)) =
        ∏ b : Fin B, Nat.choose ((I b).card + m b - 1) (m b) := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [Sym.card_sym_eq_multichoose, Fintype.card_coe, Nat.multichoose_eq]
    simpa [hcard_lhs, Fintype.card_coe] using hcard_le
  · -- Part 2: binomial lower bound
    intro N m hN hm
    set n : ℕ := N + m
    set t : ℕ → ℕ := fun k => Nat.choose n k * N ^ (n - k) * m ^ k
    have hstep : ∀ k < n, t (k + 1) * ((k + 1) * N) = t k * ((n - k) * m) := by
      intro k hk
      have hpow : N ^ (n - k) = N ^ (n - (k + 1)) * N := by
        have : n - k = (n - (k + 1)) + 1 := by omega
        rw [this, pow_succ]
      have hch : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq n k
      dsimp only [t]
      calc Nat.choose n (k + 1) * N ^ (n - (k + 1)) * m ^ (k + 1) * ((k + 1) * N)
          = (Nat.choose n (k + 1) * (k + 1)) * (N ^ (n - (k + 1)) * N) * m ^ k * m := by ring
        _ = (Nat.choose n k * (n - k)) * N ^ (n - k) * m ^ k * m := by rw [hch, hpow]
        _ = Nat.choose n k * N ^ (n - k) * m ^ k * ((n - k) * m) := by ring
    have hup : ∀ k ≤ m, t k ≤ t m := by
      have hstep_up : ∀ j < m, t j ≤ t (j + 1) := by
        intro j hj
        have hjn : j < n := by omega
        have heq := hstep j hjn
        have hpos : 0 < (j + 1) * N := by positivity
        have hineq : (j + 1) * N ≤ (n - j) * m := by
          dsimp only [n]
          zify [show j ≤ N + m by omega]
          nlinarith
        have hmul : t j * ((j + 1) * N) ≤ t (j + 1) * ((j + 1) * N) := by
          rw [heq]
          exact Nat.mul_le_mul_left _ hineq
        exact Nat.le_of_mul_le_mul_right hmul hpos
      intro k hk
      have hchain : ∀ d, k + d ≤ m → t k ≤ t (k + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (hstep_up (k + d) (by omega))
      have := hchain (m - k) (by omega)
      rwa [Nat.add_sub_cancel' hk] at this
    have hdown : ∀ k, m ≤ k → k ≤ n → t k ≤ t m := by
      intro k hmk hkn
      have hchain : ∀ d, m + d ≤ n → t (m + d) ≤ t m := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have heq := hstep (m + d) (by omega)
          have hpos : 0 < (m + d + 1) * N := by positivity
          have hineq : (n - (m + d)) * m ≤ (m + d + 1) * N := by
            dsimp only [n]
            zify [show m + d ≤ N + m by omega]
            nlinarith
          have hmul : t (m + d + 1) * ((m + d + 1) * N) ≤ t (m + d) * ((m + d + 1) * N) := by
            rw [heq]
            exact Nat.mul_le_mul_left _ hineq
          exact le_trans (Nat.le_of_mul_le_mul_right hmul hpos) (ih (by omega))
      have := hchain (k - m) (by omega)
      rwa [Nat.add_sub_cancel' hmk] at this
    have hmax : ∀ k ∈ Finset.range (n + 1), t k ≤ t m := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkm : k ≤ m
      · exact hup k hkm
      · exact hdown k (by omega) hkn
    have hbin : n ^ n = ∑ k ∈ Finset.range (n + 1), t k := by
      have := add_pow m N n
      rw [add_comm m N] at this
      simpa [t, n, mul_comm, mul_left_comm, mul_assoc] using this
    have hnat_bound : n ^ n ≤ (n + 1) * t m := by
      calc n ^ n = ∑ k ∈ Finset.range (n + 1), t k := hbin
        _ ≤ ∑ _k ∈ Finset.range (n + 1), t m := Finset.sum_le_sum hmax
        _ = (n + 1) * t m := by simp
    have hchoose_rel : n * Nat.choose (n - 1) m = N * Nat.choose n m := by
      have hn_pos : n = (n - 1) + 1 := by omega
      have h1 : (n - 1 + 1) * Nat.choose (n - 1) (N - 1) = N * Nat.choose (n - 1 + 1) N := by
        have := Nat.add_one_mul_choose_eq (n - 1) (N - 1)
        have hN_eq : (N - 1) + 1 = N := by omega
        rw [hN_eq] at this
        linarith
      rw [← hn_pos] at h1
      have hsym1 : Nat.choose (n - 1) (N - 1) = Nat.choose (n - 1) m := by
        have : n - 1 - (N - 1) = m := by omega
        rw [← Nat.choose_symm (by omega : N - 1 ≤ n - 1), this]
      have hsym2 : Nat.choose n N = Nat.choose n m := by
        have : n - N = m := by omega
        rw [← Nat.choose_symm (by omega : N ≤ n), this]
      rw [hsym1, hsym2] at h1
      exact h1
    have hnat_final : N * n ^ n ≤ n * (n + 1) * Nat.choose (n - 1) m * N ^ N * m ^ m := by
      have htm : t m = Nat.choose n m * N ^ N * m ^ m := by
        simp [t, n]
      calc N * n ^ n ≤ N * ((n + 1) * t m) := Nat.mul_le_mul_left N hnat_bound
        _ = (n + 1) * (N * Nat.choose n m) * N ^ N * m ^ m := by rw [htm]; ring
        _ = (n + 1) * (n * Nat.choose (n - 1) m) * N ^ N * m ^ m := by rw [hchoose_rel]
        _ = n * (n + 1) * Nat.choose (n - 1) m * N ^ N * m ^ m := by ring
    have hreal_final : (N : ℝ) * (n : ℝ) ^ n ≤
        (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.choose (n - 1) m : ℝ) * (N : ℝ) ^ N * (m : ℝ) ^ m := by
      exact_mod_cast hnat_final
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow_eq : (1 + (m : ℝ) / (N : ℝ)) ^ N * (1 + (N : ℝ) / (m : ℝ)) ^ m =
        (n : ℝ) ^ n / ((N : ℝ) ^ N * (m : ℝ) ^ m) := by
      have h1 : 1 + (m : ℝ) / (N : ℝ) = (n : ℝ) / (N : ℝ) := by
        push_cast [n]; field_simp
      have h2 : 1 + (N : ℝ) / (m : ℝ) = (n : ℝ) / (m : ℝ) := by
        push_cast [n]; field_simp; ring
      rw [h1, h2, div_pow, div_pow, div_mul_div_comm, ← pow_add]
    rw [mul_assoc, hpow_eq]
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((N : ℝ) ^ N * (m : ℝ) ^ m) := by
      positivity
    rw [div_mul_div_comm, div_le_iff₀ hden_pos]
    linarith
  · -- Part 3: real exponent algebra
    intro η K N Ψ L₁ L₂ C_E c hη_pos _hη_le hK_gt hK_eq hN hΨ hL₁ hL₂ hC_E hc hbound
    have h1η : (0 : ℝ) < 1 + η := by linarith
    have h12η : (0 : ℝ) < 1 + 2 * η := by linarith
    have hK_val : K = (2 + 2 * η) / (1 + 2 * η) := by
      have hK_pos : 0 < K := by linarith
      have : 1 / K = (1 + 2 * η) / (2 * (1 + η)) := by
        have := hK_eq
        field_simp at this ⊢
        linarith
      field_simp at this ⊢
      linarith
    have hK_lt2 : K < 2 := by
      rw [hK_val, div_lt_iff₀ h12η]
      linarith
    refine ⟨hK_val, hK_lt2, ?_⟩
    have hcN_pos : 0 < c * N := mul_pos hc hN
    have h1 : L₁ ^ ((1 : ℝ) / 2) * L₂ ^ ((1 : ℝ) / 2) * C_E ^ ((1 : ℝ) / 4) <
        c * N * Ψ ^ ((1 + η) / 4) := by
      have := (div_lt_iff₀ hcN_pos).mp hbound
      linarith
    have hΨ_pos : 0 < Ψ ^ ((3 - η) / 4) := Real.rpow_pos_of_pos hΨ _
    have h2 : L₁ ^ ((1 : ℝ) / 2) * L₂ ^ ((1 : ℝ) / 2) * C_E ^ ((1 : ℝ) / 4) *
        Ψ ^ ((3 - η) / 4) < c * N * Ψ ^ ((1 + η) / 4) * Ψ ^ ((3 - η) / 4) :=
      mul_lt_mul_of_pos_right h1 hΨ_pos
    have hlhs : (C_E * Ψ ^ (3 - η)) ^ ((1 : ℝ) / 4) =
        C_E ^ ((1 : ℝ) / 4) * Ψ ^ ((3 - η) / 4) := by
      rw [Real.mul_rpow hC_E.le (Real.rpow_pos_of_pos hΨ _).le, ← Real.rpow_mul hΨ.le]
      congr 2; ring
    have hrhs : Ψ ^ ((1 + η) / 4) * Ψ ^ ((3 - η) / 4) = Ψ := by
      rw [← Real.rpow_add hΨ]
      have : (1 + η) / 4 + (3 - η) / 4 = 1 := by ring
      rw [this, Real.rpow_one]
    calc L₁ ^ ((1 : ℝ) / 2) * L₂ ^ ((1 : ℝ) / 2) * (C_E * Ψ ^ (3 - η)) ^ ((1 : ℝ) / 4)
        = L₁ ^ ((1 : ℝ) / 2) * L₂ ^ ((1 : ℝ) / 2) * C_E ^ ((1 : ℝ) / 4) *
            Ψ ^ ((3 - η) / 4) := by rw [hlhs]; ring
      _ < c * N * Ψ ^ ((1 + η) / 4) * Ψ ^ ((3 - η) / 4) := h2
      _ = c * N * (Ψ ^ ((1 + η) / 4) * Ψ ^ ((3 - η) / 4)) := by ring
      _ = c * N * Ψ := by rw [hrhs]
