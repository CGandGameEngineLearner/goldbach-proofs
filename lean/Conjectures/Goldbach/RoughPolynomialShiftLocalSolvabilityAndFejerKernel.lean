import Mathlib

theorem Conjectures.Goldbach.RoughPolynomialShiftLocalSolvabilityAndFejerKernel : (by
  classical
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  let distInt : ℝ → ℝ := fun t => |t - (round t : ℝ)|
  exact
    (∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (N : ZMod p), 3 ≤ p →
      let Lf : ℕ :=
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * f t.2.2 = 2 * N)).card
      Lf = p * (p - 2) + (Finset.univ.filter (fun m : ZMod p => f m = N)).card ∧
      3 ≤ Lf) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) (N : ZMod p),
      3 ≤ p → 1 ≤ f.natDegree →
      let Lf : ℕ :=
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧
            t.1 + t.2.1 + 2 * f.eval t.2.2 = 2 * N)).card
      |(Lf : ℝ) / (((p : ℝ) - 1) ^ 2) - 1| ≤
        ((max 1 (f.natDegree - 1) : ℕ) : ℝ) / (((p : ℝ) - 1) ^ 2)) ∧
    (∀ (H : ℕ) (α : ℝ), 1 ≤ H →
      ((‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h ∈ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) - 1),
          (((H : ℤ) - |h| : ℤ) : ℂ) * e ((h : ℝ) * α) ∧
      ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ^ 2 ≤
        (if distInt α = 0 then ((H : ℝ) ^ 2)
          else min ((H : ℝ) ^ 2) (1 / (4 * (distInt α) ^ 2))) ∧
      (∑ s ∈ Finset.Icc 1 (2 * H - 1),
          (H - Int.natAbs ((s : ℤ) - (H : ℤ)))) = H ^ 2)) := by
  classical
  dsimp only
  have hpart1 :
      ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (N : ZMod p), 3 ≤ p →
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * f t.2.2 = 2 * N)).card =
          p * (p - 2) + (Finset.univ.filter (fun m : ZMod p => f m = N)).card ∧
        3 ≤ ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * f t.2.2 = 2 * N)).card := by
    intro p hp f N hp3
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := by
        exact (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hpair_card : ∀ c : ZMod p,
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 + uv.2 = c)).card =
          (p - 2) + if c = 0 then 1 else 0 := by
      intro c
      have hcard_eq :
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 + uv.2 = c)).card =
          (((Finset.univ : Finset (ZMod p)).erase 0).erase c).card := by
        refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
        · intro uv huv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, huv.1⟩
          intro heq
          apply huv.2.1
          have : c = uv.1 + uv.2 := huv.2.2.symm
          rw [heq] at this
          simpa using this.symm.symm
        · intro uv₁ h₁ uv₂ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          ext
          · exact heq
          · have : uv₁.1 + uv₁.2 = uv₂.1 + uv₂.2 := by rw [h₁.2.2, h₂.2.2]
            rw [heq] at this
            exact add_left_cancel this
        · intro u hu
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
          refine ⟨(u, c - u), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hu.2, sub_ne_zero.mpr (Ne.symm hu.1), ?_⟩
          ring
      rw [hcard_eq]
      by_cases hc : c = 0
      · subst hc
        simp only [Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
          Finset.card_univ, ZMod.card, ↓reduceIte]
        omega
      · have hmem : c ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
          Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
        rw [Finset.card_erase_of_mem hmem,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
          Finset.card_univ, ZMod.card, ite_eq_right hc]
        omega
    have htotal :
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * f t.2.2 = 2 * N)).card =
        p * (p - 2) + (Finset.univ.filter (fun m : ZMod p => f m = N)).card := by
      have hsum :
          ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
            (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * f t.2.2 = 2 * N)).card =
          ∑ m : ZMod p,
            ((Finset.univ : Finset (ZMod p × ZMod p)).filter
              (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 + uv.2 = 2 * (N - f m))).card := by
        rw [Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (g := fun t : ZMod p × ZMod p × ZMod p => t.2.2)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.card_eq_sum_ones]
        refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases ht with ⟨⟨h1, h2, h3⟩, hm⟩
          rw [hm] at h3
          refine ⟨h1, h2, ?_⟩
          linear_combination h3
        · intro t₁ h₁ t₂ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨h1', h2'⟩
          have h3' : t₁.2.2 = t₂.2.2 := by rw [h₁.2, h₂.2]
          exact Prod.ext h1' (Prod.ext h2' h3')
        · intro uv huv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
          refine ⟨(uv.1, uv.2, m), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨huv.1, huv.2.1, ?_⟩, trivial⟩
          linear_combination huv.2.2
      rw [hsum]
      have hrewrite : ∀ m : ZMod p,
          (2 * (N - f m) = 0) ↔ (f m = N) := by
        intro m
        rw [mul_eq_zero, or_iff_right h2ne, sub_eq_zero, eq_comm]
      calc
        ∑ m : ZMod p,
            ((Finset.univ : Finset (ZMod p × ZMod p)).filter
              (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 + uv.2 = 2 * (N - f m))).card
          = ∑ m : ZMod p, ((p - 2) + if f m = N then 1 else 0) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [hpair_card]
              simp only [hrewrite m]
        _ = (∑ _m : ZMod p, (p - 2)) + ∑ m : ZMod p, (if f m = N then 1 else 0) :=
              Finset.sum_add_distrib
        _ = p * (p - 2) + (Finset.univ.filter (fun m : ZMod p => f m = N)).card := by
              simp [ZMod.card, Finset.sum_boole]
    refine ⟨htotal, ?_⟩
    rw [htotal]
    have hmul : 3 * 1 ≤ p * (p - 2) := Nat.mul_le_mul hp3 (by omega)
    omega
  refine ⟨hpart1, ?_, ?_⟩
  · intro p hp f N hp3 hd
    have h1 := (hpart1 p f.eval N hp3).1
    set Lf := ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * f.eval t.2.2 = 2 * N)).card
    set k := (Finset.univ.filter (fun m : ZMod p => f.eval m = N)).card
    have hdeg_eq : (f - Polynomial.C N).natDegree = f.natDegree := by
      have hlt : (Polynomial.C N).natDegree < f.natDegree := by
        rw [Polynomial.natDegree_C]; omega
      exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
    have hne : f - Polynomial.C N ≠ 0 := by
      intro hz
      have := congrArg Polynomial.natDegree hz
      rw [hdeg_eq, Polynomial.natDegree_zero] at this
      omega
    have hk_le : k ≤ f.natDegree := by
      have hsub : Finset.univ.filter (fun m : ZMod p => f.eval m = N) ⊆
          (f - Polynomial.C N).roots.toFinset := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_C, hm, sub_self]
      calc
        k ≤ (f - Polynomial.C N).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (f - Polynomial.C N).roots.card := Multiset.toFinset_card_le _
        _ ≤ (f - Polynomial.C N).natDegree := Polynomial.card_roots' _
        _ = f.natDegree := hdeg_eq
    have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hden_pos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hLf_real : (Lf : ℝ) = ((p : ℝ) - 1) ^ 2 + ((k : ℝ) - 1) := by
      have hcast : (Lf : ℝ) = (p : ℝ) * ((p : ℝ) - 2) + (k : ℝ) := by
        rw [h1]
        push_cast [Nat.cast_sub (by omega : 2 ≤ p)]
        ring
      rw [hcast]
      ring
    have habs : |(k : ℝ) - 1| ≤ ((max 1 (f.natDegree - 1) : ℕ) : ℝ) := by
      by_cases hk0 : k = 0
      · rw [hk0]
        have : (1 : ℕ) ≤ max 1 (f.natDegree - 1) := le_max_left _ _
        have : (1 : ℝ) ≤ ((max 1 (f.natDegree - 1) : ℕ) : ℝ) := by exact_mod_cast this
        simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hsub_le : k - 1 ≤ max 1 (f.natDegree - 1) :=
          le_trans (by omega) (le_max_right _ _)
        have hsub_real : (k : ℝ) - 1 ≤ ((max 1 (f.natDegree - 1) : ℕ) : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hsub_le
          rwa [Nat.cast_sub hk1, Nat.cast_one] at this
        have hnonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        rw [abs_of_nonneg hnonneg]
        exact hsub_real
    have hdiv_eq : (Lf : ℝ) / (((p : ℝ) - 1) ^ 2) - 1 =
        ((k : ℝ) - 1) / (((p : ℝ) - 1) ^ 2) := by
      rw [hLf_real, add_div, div_self (ne_of_gt hden_pos)]
      ring
    rw [hdiv_eq, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right habs hden_pos.le
  · intro H α hH
    set e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
    set distInt : ℝ → ℝ := fun t => |t - (round t : ℝ)|
    have he_add : ∀ s t : ℝ, e (s + t) = e s * e t := by
      intro s t
      dsimp only [e]
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    have he_conj : ∀ t : ℝ, starRingEnd ℂ (e t) = e (-t) := by
      intro t
      dsimp only [e]
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := by
      intro t
      dsimp only [e]
      have : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have he_int : ∀ k : ℤ, e (k : ℝ) = 1 := by
      intro k
      dsimp only [e]
      have : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have he_nat_mul : ∀ (m : ℕ) (t : ℝ), e ((m : ℝ) * t) = (e t) ^ m := by
      intro m t
      dsimp only [e]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · -- (3a) Expansion into Fejér kernel
      have hsq : ((‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
          (∑ m ∈ Finset.range H, e ((m : ℝ) * α)) *
            starRingEnd ℂ (∑ m ∈ Finset.range H, e ((m : ℝ) * α)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, he_conj, ← he_add]
      rw [← Finset.sum_product']
      have hmaps : ∀ p ∈ (Finset.range H ×ˢ Finset.range H),
          ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Icc (-(H : ℤ) + 1) ((H : ℤ) - 1) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Icc]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun h hh => ?_
      simp only [Finset.mem_Icc] at hh
      have hconst :
          ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter
              (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
              e ((p.1 : ℝ) * α + -((p.2 : ℝ) * α)) =
          ∑ _p ∈ (Finset.range H ×ˢ Finset.range H).filter
              (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
              e ((h : ℝ) * α) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter] at hp
        congr 1
        have hp' : (p.1 : ℝ) - (p.2 : ℝ) = (h : ℝ) := by exact_mod_cast hp.2
        linear_combination α * hp'
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard :
          ((Finset.range H ×ˢ Finset.range H).filter
            (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
          (H - Int.natAbs h) := by
        by_cases hh0 : 0 ≤ h
        · have hnat : h.natAbs < H := by omega
          refine (Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_).trans (Finset.card_range (H - h.natAbs))
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega
          · intro p₁ h₁ p₂ h₂ heq
            simp only [Finset.mem_filter] at h₁ h₂
            ext
            · omega
            · exact heq
          · intro m hm
            simp only [Finset.mem_range] at hm
            refine ⟨(m + h.natAbs, m), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        · have hnat : h.natAbs < H := by omega
          refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).trans (Finset.card_range (H - h.natAbs))
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega
          · intro p₁ h₁ p₂ h₂ heq
            simp only [Finset.mem_filter] at h₁ h₂
            ext
            · exact heq
            · omega
          · intro m hm
            simp only [Finset.mem_range] at hm
            refine ⟨(m, m + h.natAbs), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
      rw [hcard]
      have habs_le : h.natAbs ≤ H := by omega
      have hcast : ((H - h.natAbs : ℕ) : ℤ) = (H : ℤ) - |h| := by
        rw [Nat.cast_sub habs_le, Int.natCast_natAbs]
      exact_mod_cast hcast
    · -- (3b) Geometric sum upper bound
      have htriv : ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ^ 2 ≤ (H : ℝ) ^ 2 := by
        have h1 : ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ≤ (H : ℝ) := by
          calc
            ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖
              ≤ ∑ m ∈ Finset.range H, ‖e ((m : ℝ) * α)‖ := norm_sum_le _ _
            _ = ∑ _m ∈ Finset.range H, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun m _ => he_norm _
            _ = (H : ℝ) := by simp
        nlinarith [norm_nonneg (∑ m ∈ Finset.range H, e ((m : ℝ) * α))]
      by_cases h0 : distInt α = 0
      · rw [ite_eq_left h0]
        exact htriv
      · rw [ite_eq_right h0]
        refine le_min htriv ?_
        set δ : ℝ := α - (round α : ℝ)
        have hδ_abs : |δ| = distInt α := rfl
        have hδ_pos : 0 < |δ| := lt_of_le_of_ne (abs_nonneg δ) (Ne.symm (by rwa [hδ_abs]))
        have hδ_le_half : |δ| ≤ 1 / 2 := abs_sub_round α
        have he_shift : ∀ m : ℕ, e ((m : ℝ) * α) = (e δ) ^ m := by
          intro m
          rw [← he_nat_mul]
          have : (m : ℝ) * α = (m : ℝ) * δ + ((m : ℤ) * round α : ℤ) := by
            dsimp only [δ]; push_cast; ring
          rw [this, he_add, he_int, mul_one]
        have hsum_eq : ∑ m ∈ Finset.range H, e ((m : ℝ) * α) = ∑ m ∈ Finset.range H, (e δ) ^ m :=
          Finset.sum_congr rfl fun m _ => he_shift m
        have hgeom : (∑ m ∈ Finset.range H, (e δ) ^ m) * (e δ - 1) = (e δ) ^ H - 1 :=
          geom_sum_mul (e δ) H
        have hnum : ‖(e δ) ^ H - 1‖ ≤ 2 := by
          calc
            ‖(e δ) ^ H - 1‖ ≤ ‖(e δ) ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 1 + 1 := by rw [norm_pow, he_norm, one_pow, norm_one]
            _ = 2 := by norm_num
        have hden_eq : ‖e δ - 1‖ = 2 * |Real.sin (Real.pi * δ)| := by
          have hfac : e δ - 1 = e (δ / 2) * (2 * Complex.I * Real.sin (Real.pi * δ)) := by
            have h1 : e δ = e (δ / 2) * e (δ / 2) := by rw [← he_add]; congr 1; ring
            have h2 : (1 : ℂ) = e (δ / 2) * e (-(δ / 2)) := by rw [← he_add]; simp [e]
            rw [h1, h2, ← mul_sub]
            congr 1
            dsimp only [e]
            have ha : (2 * Real.pi * Complex.I * ((δ / 2 : ℝ) : ℂ)) =
                ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            have hb : (2 * Real.pi * Complex.I * ((-(δ / 2) : ℝ) : ℂ)) =
                -(((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [ha, hb]
            have hsin : (Real.sin (Real.pi * δ) : ℂ) = Complex.sin (Real.pi * δ : ℂ) := by
              rw [Complex.ofReal_sin, Complex.ofReal_mul]
            rw [hsin, Complex.sin]
            have hI : Complex.I ^ 2 = -1 := Complex.I_sq
            have he1 : ((Real.pi * δ : ℝ) : ℂ) * Complex.I = Complex.I * ↑Real.pi * ↑δ := by
              push_cast; ring
            have he2 : -(((Real.pi * δ : ℝ) : ℂ) * Complex.I) = -(Complex.I * ↑Real.pi * ↑δ) := by
              push_cast; ring
            rw [he1]
            rw [show -(↑Real.pi * ↑δ) * Complex.I = -(Complex.I * ↑Real.pi * ↑δ) by ring,
                show ↑Real.pi * ↑δ * Complex.I = Complex.I * ↑Real.pi * ↑δ by ring]
            field_simp [Complex.I_ne_zero]
            ring_nf
            rw [hI]
            ring
          rw [hfac, norm_mul, he_norm, one_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hsin_lb : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
          have hx0 : 0 ≤ Real.pi * |δ| := by positivity
          have hx1 : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
          have hsin_eq : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
            by_cases hδ0 : 0 ≤ δ
            · rw [abs_of_nonneg hδ0] at hx1 ⊢
              exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
                (by positivity) (by linarith [Real.pi_pos]))
            · have hδ0' : δ < 0 := lt_of_not_ge hδ0
              rw [abs_of_neg hδ0'] at hx1 ⊢
              have hnonneg : 0 ≤ Real.sin (Real.pi * (-δ)) :=
                Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])
              rw [show Real.pi * δ = -(Real.pi * (-δ)) by ring, Real.sin_neg, abs_neg,
                abs_of_nonneg hnonneg]
          have hjordan : 2 / Real.pi * (Real.pi * |δ|) ≤ Real.sin (Real.pi * |δ|) :=
            Real.mul_le_sin hx0 hx1
          have : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by
            field_simp [Real.pi_ne_zero]
          rw [hsin_eq, ← this]
          exact hjordan
        have hden_lb : 4 * distInt α ≤ ‖e δ - 1‖ := by
          rw [hden_eq, ← hδ_abs]
          linarith
        have hprod : ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ * (4 * distInt α) ≤ 2 := by
          calc
            ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ * (4 * distInt α)
              ≤ ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ * ‖e δ - 1‖ :=
                mul_le_mul_of_nonneg_left hden_lb (norm_nonneg _)
            _ = ‖(∑ m ∈ Finset.range H, (e δ) ^ m) * (e δ - 1)‖ := by
                rw [hsum_eq, norm_mul]
            _ = ‖(e δ) ^ H - 1‖ := by rw [hgeom]
            _ ≤ 2 := hnum
        have hS_lb : ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ≤ 1 / (2 * distInt α) := by
          have hdpos : 0 < 4 * distInt α := by linarith [hδ_pos, hδ_abs]
          have : ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ≤ 2 / (4 * distInt α) :=
            (le_div_iff₀ hdpos).mpr hprod
          have heq : 2 / (4 * distInt α) = 1 / (2 * distInt α) := by
            field_simp [ne_of_gt (by linarith [hδ_pos, hδ_abs] : 0 < distInt α)]
            ring
          rwa [heq] at this
        have hsq_le : ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ^ 2 ≤ (1 / (2 * distInt α)) ^ 2 := by
          nlinarith [norm_nonneg (∑ m ∈ Finset.range H, e ((m : ℝ) * α))]
        calc
          ‖∑ m ∈ Finset.range H, e ((m : ℝ) * α)‖ ^ 2
            ≤ (1 / (2 * distInt α)) ^ 2 := hsq_le
          _ = 1 / (4 * distInt α ^ 2) := by
              field_simp [ne_of_gt (by linarith [hδ_pos, hδ_abs] : 0 < distInt α)]
              ring
    · -- (3c) Normalization identity by induction on H
      clear α e distInt he_add he_conj he_norm he_int he_nat_mul
      induction H with
      | zero => omega
      | succ n ih =>
        by_cases hn : n = 0
        · subst hn
          norm_num
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          have hIcc1 : Finset.Icc 1 (2 * (n + 1) - 1) =
              insert 1 (insert (2 * n + 1) (Finset.Icc 2 (2 * n))) := by
            ext s
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc1]
          rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
          have hmid :
              ∑ s ∈ Finset.Icc 2 (2 * n), (n + 1 - Int.natAbs ((s : ℤ) - ((n + 1 : ℕ) : ℤ))) =
              ∑ t ∈ Finset.Icc 1 (2 * n - 1), (n + 1 - Int.natAbs ((t : ℤ) - (n : ℤ))) := by
            refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
            · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
            · intro s₁ h₁ s₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
            · intro t ht; simp only [Finset.mem_Icc] at ht
              exact ⟨t + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
            · intro s hs; simp only [Finset.mem_Icc] at hs
              congr 2; omega
          rw [hmid]
          have hinc :
              ∑ t ∈ Finset.Icc 1 (2 * n - 1), (n + 1 - Int.natAbs ((t : ℤ) - (n : ℤ))) =
              ∑ t ∈ Finset.Icc 1 (2 * n - 1), ((n - Int.natAbs ((t : ℤ) - (n : ℤ))) + 1) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            omega
          rw [hinc, Finset.sum_add_distrib, ih hn1]
          simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
          have h1 : n + 1 - Int.natAbs (((1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = 1 := by omega
          have h2 : n + 1 - Int.natAbs (((2 * n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = 1 := by omega
          rw [h1, h2]
          have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
          rw [hsq]
          omega
