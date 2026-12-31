import Mathlib

private lemma perm3_even_eq_one_or_self_or_inv (σ τ : Equiv.Perm (Fin 3))
    (hσ : Equiv.Perm.sign σ = 1) (hσ1 : σ ≠ 1) (hτ : Equiv.Perm.sign τ = 1) :
    τ = 1 ∨ τ = σ ∨ τ = σ⁻¹ := by
  revert σ τ hσ hσ1 hτ
  decide

private lemma perm3_trans_has_even_ne_one (σ₁ σ₂ : Equiv.Perm (Fin 3))
    (h1 : σ₁ 0 = 1) (h2 : σ₂ 0 = 2) :
    (Equiv.Perm.sign σ₁ = 1 ∧ σ₁ ≠ 1) ∨
    (Equiv.Perm.sign σ₂ = 1 ∧ σ₂ ≠ 1) ∨
    (Equiv.Perm.sign (σ₁ * σ₂) = 1 ∧ σ₁ * σ₂ ≠ 1) := by
  revert σ₁ σ₂ h1 h2
  decide

private lemma perm3_odd_mul_even (τ ρ : Equiv.Perm (Fin 3))
    (hτ : Equiv.Perm.sign τ ≠ 1) :
    Equiv.Perm.sign ρ = 1 ∨ Equiv.Perm.sign (τ⁻¹ * ρ) = 1 := by
  revert τ ρ hτ
  decide

private lemma perm3_odd_conj_comm (τ : Equiv.Perm (Fin 3))
    (hτ : Equiv.Perm.sign τ ≠ 1) :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    Equiv.Perm.sign c = 1 ∧
    Equiv.Perm.sign (τ * (c * τ * c⁻¹)) = 1 ∧
    τ * (c * τ * c⁻¹) ≠ 1 := by
  revert τ hτ
  decide

private lemma perm3_even_trans (i j : Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 ∧ σ i = j := by
  revert i j
  decide

private lemma perm3_not_comm :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
  decide

private lemma perm3_even_pow_three (σ : Equiv.Perm (Fin 3))
    (hσ : Equiv.Perm.sign σ = 1) : σ ^ 3 = 1 := by
  revert σ hσ
  decide

private lemma perm3_sign_eq_neg_one (σ : Equiv.Perm (Fin 3))
    (hσ : Equiv.Perm.sign σ ≠ 1) : Equiv.Perm.sign σ = -1 := by
  revert σ hσ
  decide

private lemma perm2_sign_eq_one_iff (τ : Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign τ = 1 ↔ τ = 1 := by
  revert τ
  decide

private lemma perm2_pow_three_eq_one (τ : Equiv.Perm (Fin 2))
    (hτ : τ ^ 3 = 1) : τ = 1 := by
  revert τ hτ
  decide

private lemma perm2_sign_eq_neg_one (τ : Equiv.Perm (Fin 2))
    (hτ : τ ≠ 1) : Equiv.Perm.sign τ = -1 := by
  revert τ hτ
  decide

private lemma perm3_A3_le_of_mem_even_ne_one (H : Subgroup (Equiv.Perm (Fin 3)))
    {σ : Equiv.Perm (Fin 3)} (hσH : σ ∈ H) (hσ : Equiv.Perm.sign σ = 1) (hσ1 : σ ≠ 1) :
    alternatingGroup (Fin 3) ≤ H := by
  intro τ hτ
  rw [Equiv.Perm.mem_alternatingGroup] at hτ
  rcases perm3_even_eq_one_or_self_or_inv σ τ hσ hσ1 hτ with rfl | rfl | rfl
  · exact H.one_mem
  · exact hσH
  · exact H.inv_mem hσH

private lemma perm3_eq_A3_or_top_of_A3_le (H : Subgroup (Equiv.Perm (Fin 3)))
    (hA : alternatingGroup (Fin 3) ≤ H) :
    H = alternatingGroup (Fin 3) ∨ H = ⊤ := by
  by_cases h : ∀ τ ∈ H, Equiv.Perm.sign τ = 1
  · left
    exact le_antisymm (fun τ hτ => Equiv.Perm.mem_alternatingGroup.mpr (h τ hτ)) hA
  · right
    push Not at h
    rcases h with ⟨τ, hτH, hτ⟩
    rw [eq_top_iff]
    intro ρ _
    rcases perm3_odd_mul_even τ ρ hτ with hρ | hρ
    · exact hA (Equiv.Perm.mem_alternatingGroup.mpr hρ)
    · have h1 : τ⁻¹ * ρ ∈ H := hA (Equiv.Perm.mem_alternatingGroup.mpr hρ)
      simpa using H.mul_mem hτH h1

theorem Conjectures.Liuxiv.V1TrialityJointLoopIndex : (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
  (z : G) (p : G →* Equiv.Perm (Fin 3)) (q : G →* Equiv.Perm (Fin 2)),
  (∀ g, ∃ i : ℕ, g * (z ^ i)⁻¹ ∈ N) →
  (∀ i j, ∃ g, p g i = j) → Function.Surjective q →
  let f := p.prod q
  let D := N.map f
  let E := N.map p
  let linked := ∀ g, Equiv.Perm.sign (p g) = Equiv.Perm.sign (q g)
  (E = ⊥ ∨ E = alternatingGroup (Fin 3) ∨ E = ⊤) ∧
  (p.range = ⊤ → alternatingGroup (Fin 3) ≤ E) ∧
  (E ≠ ⊥ ↔ ∀ i j, ∃ g ∈ N, p g i = j) ∧
  (Nat.card f.range = Nat.card p.range ↔ linked) ∧
  (¬ linked → Nat.card f.range = 2 * Nat.card p.range) ∧
  ∀ (m n : ℕ) (a b : G), a * (z ^ m)⁻¹ ∈ N → b * (z ^ n)⁻¹ ∈ N →
    let H := D ⊔ Subgroup.closure {f a, f b}
    Nat.card H * Nat.gcd (Nat.gcd m n) (Nat.card f.range / Nat.card D) =
      Nat.card f.range ∧ (Nat.Coprime m n → H = f.range)) := by
  intro G _ _ N hN z p q hz htrans hq_surj
  dsimp only
  set f := p.prod q
  set D := N.map f
  set E := N.map p
  -- Step 1: A_3 ≤ p.range
  have hA3_le_range : alternatingGroup (Fin 3) ≤ p.range := by
    rcases htrans 0 1 with ⟨g₁, hg₁⟩
    rcases htrans 0 2 with ⟨g₂, hg₂⟩
    rcases perm3_trans_has_even_ne_one (p g₁) (p g₂) hg₁ hg₂ with
      ⟨hs, hne⟩ | ⟨hs, hne⟩ | ⟨hs, hne⟩
    · exact perm3_A3_le_of_mem_even_ne_one p.range ⟨g₁, rfl⟩ hs hne
    · exact perm3_A3_le_of_mem_even_ne_one p.range ⟨g₂, rfl⟩ hs hne
    · exact perm3_A3_le_of_mem_even_ne_one p.range (p.range.mul_mem ⟨g₁, rfl⟩ ⟨g₂, rfl⟩) hs hne
  -- E is closed under conjugation by p.range
  have hE_conj : ∀ σ ∈ p.range, ∀ τ ∈ E, σ * τ * σ⁻¹ ∈ E := by
    rintro _ ⟨g, rfl⟩ _ ⟨n, hn, rfl⟩
    refine ⟨g * n * g⁻¹, hN.conj_mem n hn g, ?_⟩
    simp
  -- If E ≠ ⊥ then A_3 ≤ E
  have hA3_le_E : E ≠ ⊥ → alternatingGroup (Fin 3) ≤ E := by
    intro hEne
    have hex : ∃ τ ∈ E, τ ≠ 1 := by
      by_contra h
      push Not at h
      apply hEne
      exact eq_bot_iff.mpr (fun τ hτ => Subgroup.mem_bot.mpr (h τ hτ))
    rcases hex with ⟨τ, hτE, hτ1⟩
    by_cases hs : Equiv.Perm.sign τ = 1
    · exact perm3_A3_le_of_mem_even_ne_one E hτE hs hτ1
    · rcases perm3_odd_conj_comm τ hs with ⟨hc_sign, hprod_sign, hprod_ne⟩
      set c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hc_range : c ∈ p.range := hA3_le_range (Equiv.Perm.mem_alternatingGroup.mpr hc_sign)
      have hconj : c * τ * c⁻¹ ∈ E := hE_conj c hc_range τ hτE
      have hprod : τ * (c * τ * c⁻¹) ∈ E := E.mul_mem hτE hconj
      exact perm3_A3_le_of_mem_even_ne_one E hprod hprod_sign hprod_ne
  -- Part 1: E = ⊥ ∨ E = A_3 ∨ E = ⊤
  have hPart1 : E = ⊥ ∨ E = alternatingGroup (Fin 3) ∨ E = ⊤ := by
    by_cases hEbot : E = ⊥
    · exact Or.inl hEbot
    · exact Or.inr (perm3_eq_A3_or_top_of_A3_le E (hA3_le_E hEbot))
  -- Part 2: p.range = ⊤ → A_3 ≤ E
  have hPart2 : p.range = ⊤ → alternatingGroup (Fin 3) ≤ E := by
    intro htop
    apply hA3_le_E
    intro hEbot
    have hpow : ∀ g : G, ∃ i : ℕ, p g = (p z) ^ i := by
      intro g
      rcases hz g with ⟨i, hi⟩
      have hmem : p (g * (z ^ i)⁻¹) ∈ E := ⟨g * (z ^ i)⁻¹, hi, rfl⟩
      rw [hEbot, Subgroup.mem_bot, map_mul, map_inv, map_pow, mul_inv_eq_one] at hmem
      exact ⟨i, hmem⟩
    have hcomm : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by
      intro x y
      have hx : x ∈ p.range := by rw [htop]; trivial
      have hy : y ∈ p.range := by rw [htop]; trivial
      rcases hx with ⟨g₁, rfl⟩
      rcases hy with ⟨g₂, rfl⟩
      rcases hpow g₁ with ⟨i, hi⟩
      rcases hpow g₂ with ⟨j, hj⟩
      rw [hi, hj, ← pow_add, ← pow_add, add_comm]
    exact perm3_not_comm (hcomm _ _)
  -- Part 3: E ≠ ⊥ ↔ ∀ i j, ∃ g ∈ N, p g i = j
  have hPart3 : E ≠ ⊥ ↔ ∀ i j, ∃ g ∈ N, p g i = j := by
    constructor
    · intro hEne i j
      rcases perm3_even_trans i j with ⟨σ, hσ, hσij⟩
      have hσE : σ ∈ E := hA3_le_E hEne (Equiv.Perm.mem_alternatingGroup.mpr hσ)
      rcases hσE with ⟨g, hgN, rfl⟩
      exact ⟨g, hgN, hσij⟩
    · intro htr hEbot
      rcases htr 0 1 with ⟨g, hgN, hpg⟩
      have hmem : p g ∈ E := ⟨g, hgN, rfl⟩
      rw [hEbot, Subgroup.mem_bot] at hmem
      rw [hmem] at hpg
      exact absurd hpg (by decide)
  -- Parts 4 & 5: Nat.card f.range vs Nat.card p.range
  let π : f.range →* p.range :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.1, by rcases hx with ⟨g, rfl⟩; exact ⟨g, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨x, ⟨g, rfl⟩⟩
    exact ⟨⟨f g, ⟨g, rfl⟩⟩, rfl⟩
  have hcard_prod : Nat.card f.range = Nat.card p.range * Nat.card π.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    have h2 : Nat.card (f.range ⧸ π.ker) = Nat.card p.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv
    rw [h2] at h1
    exact h1
  let ψ : π.ker →* Equiv.Perm (Fin 2) :=
    { toFun := fun ⟨⟨x, _⟩, _⟩ => x.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨⟨x₁, y₁⟩, hx₁⟩, hk₁⟩ ⟨⟨⟨x₂, y₂⟩, hx₂⟩, hk₂⟩ hxy
    dsimp [ψ] at hxy
    have hx1 : x₁ = 1 := congrArg Subtype.val hk₁
    have hx2 : x₂ = 1 := congrArg Subtype.val hk₂
    subst hx1; subst hx2; subst hxy
    rfl
  have hker_dvd : Nat.card π.ker ∣ 2 := by
    have hcard_eq : Nat.card π.ker = Nat.card ψ.range :=
      Nat.card_congr (Equiv.ofBijective (ψ.rangeRestrict) ⟨fun a b h => hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩)
    rw [hcard_eq]
    have hdvd := Subgroup.card_subgroup_dvd_card ψ.range
    have hperm2 : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    rwa [hperm2] at hdvd
  have hker_cases : Nat.card π.ker = 1 ∨ Nat.card π.ker = 2 := by
    have hpos : 0 < Nat.card π.ker := Nat.card_pos
    have hle : Nat.card π.ker ≤ 2 := Nat.le_of_dvd (by decide) hker_dvd
    omega
  have hker_iff_linked : Nat.card π.ker = 1 ↔ ∀ g, Equiv.Perm.sign (p g) = Equiv.Perm.sign (q g) := by
    constructor
    · intro hker1
      have hker_bot : ∀ g : G, p g = 1 → q g = 1 := by
        intro g hpg
        have hmem : (⟨f g, ⟨g, rfl⟩⟩ : f.range) ∈ π.ker := by
          change (⟨p g, _⟩ : p.range) = 1
          exact Subtype.ext hpg
        have hsub : Subsingleton π.ker := Nat.card_eq_one_iff_unique.mp hker1 |>.1
        have heq : (⟨⟨f g, ⟨g, rfl⟩⟩, hmem⟩ : π.ker) = 1 := Subsingleton.elim _ _
        exact congrArg (fun u => u.1.1.2) heq
      have heven : ∀ g : G, Equiv.Perm.sign (p g) = 1 → q g = 1 := by
        intro g hpg
        have hp3 : p (g ^ 3) = 1 := by rw [map_pow]; exact perm3_even_pow_three (p g) hpg
        have hq3 : (q g) ^ 3 = 1 := by rw [← map_pow]; exact hker_bot (g ^ 3) hp3
        exact perm2_pow_three_eq_one (q g) hq3
      rcases hq_surj (Equiv.swap 0 1) with ⟨h, hh⟩
      have hqh_ne : q h ≠ 1 := by rw [hh]; decide
      have hph_odd : Equiv.Perm.sign (p h) ≠ 1 := fun hs => hqh_ne (heven h hs)
      intro g
      by_cases hpg : Equiv.Perm.sign (p g) = 1
      · rw [hpg, heven g hpg, map_one]
      · have hgh_sign : Equiv.Perm.sign (p (g * h⁻¹)) = 1 := by
          rw [map_mul, map_inv, map_mul, map_inv, perm3_sign_eq_neg_one (p g) hpg,
            perm3_sign_eq_neg_one (p h) hph_odd]
          decide
        have hqgh : q (g * h⁻¹) = 1 := heven (g * h⁻¹) hgh_sign
        rw [map_mul, map_inv, mul_inv_eq_one] at hqgh
        have hqg_ne : q g ≠ 1 := by rw [hqgh]; exact hqh_ne
        rw [perm3_sign_eq_neg_one (p g) hpg, perm2_sign_eq_neg_one (q g) hqg_ne]
    · intro hlinked
      have hsub : Subsingleton π.ker := by
        refine ⟨fun a b => ?_⟩
        have ha1 : a = 1 := by
          rcases a with ⟨⟨⟨x, y⟩, ⟨g, hg⟩⟩, hk⟩
          have hpg : p g = 1 := by
            have hx : x = 1 := congrArg Subtype.val hk
            have h1 : p g = x := congrArg Prod.fst hg
            rw [h1, hx]
          have hqg : q g = y := congrArg Prod.snd hg
          have hys : Equiv.Perm.sign y = 1 := by
            rw [← hqg, ← hlinked g, hpg, map_one]
          have hy1 : y = 1 := (perm2_sign_eq_one_iff y).mp hys
          have hx1 : x = 1 := congrArg Subtype.val hk
          apply Subtype.ext; apply Subtype.ext
          exact Prod.ext hx1 hy1
        have hb1 : b = 1 := by
          rcases b with ⟨⟨⟨x, y⟩, ⟨g, hg⟩⟩, hk⟩
          have hpg : p g = 1 := by
            have hx : x = 1 := congrArg Subtype.val hk
            have h1 : p g = x := congrArg Prod.fst hg
            rw [h1, hx]
          have hqg : q g = y := congrArg Prod.snd hg
          have hys : Equiv.Perm.sign y = 1 := by
            rw [← hqg, ← hlinked g, hpg, map_one]
          have hy1 : y = 1 := (perm2_sign_eq_one_iff y).mp hys
          have hx1 : x = 1 := congrArg Subtype.val hk
          apply Subtype.ext; apply Subtype.ext
          exact Prod.ext hx1 hy1
        rw [ha1, hb1]
      exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
  have hPart4 : Nat.card f.range = Nat.card p.range ↔
      ∀ g, Equiv.Perm.sign (p g) = Equiv.Perm.sign (q g) := by
    rw [← hker_iff_linked, hcard_prod]
    have hpos : 0 < Nat.card p.range := Nat.card_pos
    constructor
    · intro h
      have h' : Nat.card p.range * Nat.card π.ker = Nat.card p.range * 1 := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left hpos h'
    · intro h
      rw [h, mul_one]
  have hPart5 : ¬ (∀ g, Equiv.Perm.sign (p g) = Equiv.Perm.sign (q g)) →
      Nat.card f.range = 2 * Nat.card p.range := by
    intro hnl
    have hne1 : Nat.card π.ker ≠ 1 := fun h1 => hnl (hker_iff_linked.mp h1)
    have h2 : Nat.card π.ker = 2 := hker_cases.resolve_left hne1
    rw [hcard_prod, h2, mul_comm]
  -- Part 6: Two-loop index formula
  have hD_le : D ≤ f.range := by
    rintro _ ⟨n, _, rfl⟩
    exact ⟨n, rfl⟩
  let D' : Subgroup f.range := D.subgroupOf f.range
  have hD'_norm : D'.Normal := by
    constructor
    rintro ⟨y, hy⟩ hyD' ⟨x, hx⟩
    rcases hyD' with ⟨n, hn, rfl⟩
    rcases hx with ⟨g, rfl⟩
    refine ⟨g * n * g⁻¹, hN.conj_mem n hn g, ?_⟩
    simp
  have hcard_D' : Nat.card D' = Nat.card D := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, hD_le hx⟩, hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  let φ : f.range →* f.range ⧸ D' := QuotientGroup.mk' D'
  let u : f.range ⧸ D' := φ ⟨f z, ⟨z, rfl⟩⟩
  set k := Nat.card (f.range ⧸ D')
  have hcard_f_eq : k * Nat.card D = Nat.card f.range := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup D'
    rw [hcard_D'] at h1
    exact h1.symm
  have hk_eq : Nat.card f.range / Nat.card D = k := by
    rw [← hcard_f_eq, Nat.mul_div_cancel _ Nat.card_pos]
  have hQ_gen : ∀ x : f.range ⧸ D', ∃ i : ℕ, x = u ^ i := by
    intro x
    rcases QuotientGroup.mk'_surjective D' x with ⟨⟨y, ⟨g, rfl⟩⟩, rfl⟩
    rcases hz g with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hpow : (⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ i = ⟨f (z ^ i), ⟨z ^ i, rfl⟩⟩ := by
      apply Subtype.ext; simp
    have hmem : (⟨f g, ⟨g, rfl⟩⟩ : f.range) * ((⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ i)⁻¹ ∈ D' := by
      rw [hpow]
      refine ⟨g * (z ^ i)⁻¹, hi, ?_⟩
      simp
    have hker : φ ((⟨f g, ⟨g, rfl⟩⟩ : f.range) * ((⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ i)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at hker
    exact hker
  have hord_u : orderOf u = k := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers u = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases hQ_gen x with ⟨i, rfl⟩
      exact ⟨(i : ℤ), by simp⟩
    rw [htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hPart6 : ∀ (m n : ℕ) (a b : G), a * (z ^ m)⁻¹ ∈ N → b * (z ^ n)⁻¹ ∈ N →
      let H := D ⊔ Subgroup.closure {f a, f b}
      Nat.card H * Nat.gcd (Nat.gcd m n) (Nat.card f.range / Nat.card D) =
        Nat.card f.range ∧ (Nat.Coprime m n → H = f.range) := by
    intro m n a b ha hb
    dsimp only
    set H := D ⊔ Subgroup.closure {f a, f b}
    have hH_le : H ≤ f.range := by
      refine sup_le hD_le ((Subgroup.closure_le _).mpr ?_)
      rintro x (rfl | rfl)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
    let H' : Subgroup f.range := H.subgroupOf f.range
    have hcard_H' : Nat.card H' = Nat.card H := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hH_le hx⟩, hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hφa : φ ⟨f a, ⟨a, rfl⟩⟩ = u ^ m := by
      have hpow : (⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ m = ⟨f (z ^ m), ⟨z ^ m, rfl⟩⟩ := by
        apply Subtype.ext; simp
      have hmem : (⟨f a, ⟨a, rfl⟩⟩ : f.range) * ((⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ m)⁻¹ ∈ D' := by
        rw [hpow]
        exact ⟨a * (z ^ m)⁻¹, ha, by simp⟩
      have hker : φ ((⟨f a, ⟨a, rfl⟩⟩ : f.range) * ((⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ m)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at hker
      exact hker
    have hφb : φ ⟨f b, ⟨b, rfl⟩⟩ = u ^ n := by
      have hpow : (⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ n = ⟨f (z ^ n), ⟨z ^ n, rfl⟩⟩ := by
        apply Subtype.ext; simp
      have hmem : (⟨f b, ⟨b, rfl⟩⟩ : f.range) * ((⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ n)⁻¹ ∈ D' := by
        rw [hpow]
        exact ⟨b * (z ^ n)⁻¹, hb, by simp⟩
      have hker : φ ((⟨f b, ⟨b, rfl⟩⟩ : f.range) * ((⟨f z, ⟨z, rfl⟩⟩ : f.range) ^ n)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at hker
      exact hker
    set K := H'.map φ
    have hK_eq : K = Subgroup.closure {u ^ m, u ^ n} := by
      apply le_antisymm
      · rintro _ ⟨⟨x, hx⟩, hxH, rfl⟩
        -- show φ ⟨x, hx⟩ ∈ Subgroup.closure {u ^ m, u ^ n}
        have hmem_comap : x ∈ ((Subgroup.closure {u ^ m, u ^ n}).comap φ).map f.range.subtype := by
          have hle : H ≤ ((Subgroup.closure {u ^ m, u ^ n}).comap φ).map f.range.subtype := by
            refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
            · intro y hyD
              refine ⟨⟨y, hD_le hyD⟩, ?_, rfl⟩
              change φ ⟨y, hD_le hyD⟩ ∈ Subgroup.closure {u ^ m, u ^ n}
              have : φ ⟨y, hD_le hyD⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hyD
              rw [this]
              exact Subgroup.one_mem _
            · rintro y (rfl | rfl)
              · refine ⟨⟨f a, ⟨a, rfl⟩⟩, ?_, rfl⟩
                change φ ⟨f a, ⟨a, rfl⟩⟩ ∈ Subgroup.closure {u ^ m, u ^ n}
                rw [hφa]
                exact Subgroup.subset_closure (by simp)
              · refine ⟨⟨f b, ⟨b, rfl⟩⟩, ?_, rfl⟩
                change φ ⟨f b, ⟨b, rfl⟩⟩ ∈ Subgroup.closure {u ^ m, u ^ n}
                rw [hφb]
                exact Subgroup.subset_closure (by simp)
          exact hle hxH
        rcases hmem_comap with ⟨⟨y, hy⟩, hyc, rfl⟩
        exact hyc
      · refine (Subgroup.closure_le _).mpr ?_
        rintro x (rfl | rfl)
        · exact ⟨⟨f a, ⟨a, rfl⟩⟩, Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)), hφa⟩
        · exact ⟨⟨f b, ⟨b, rfl⟩⟩, Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)), hφb⟩
    set d := Nat.gcd m n
    have hK_zpow : K = Subgroup.zpowers (u ^ d) := by
      rw [hK_eq]
      apply le_antisymm
      · refine (Subgroup.closure_le _).mpr ?_
        rintro x (rfl | rfl)
        · rcases Nat.gcd_dvd_left m n with ⟨q₁, hq₁⟩
          refine ⟨(q₁ : ℤ), ?_⟩
          dsimp only; rw [zpow_natCast, ← pow_mul, ← hq₁]
        · rcases Nat.gcd_dvd_right m n with ⟨q₂, hq₂⟩
          refine ⟨(q₂ : ℤ), ?_⟩
          dsimp only; rw [zpow_natCast, ← pow_mul, ← hq₂]
      · rw [Subgroup.zpowers_le]
        have hbez : (d : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n :=
          Nat.gcd_eq_gcd_ab m n
        have hu_eq : u ^ d = (u ^ m) ^ (Nat.gcdA m n) * (u ^ n) ^ (Nat.gcdB m n) := by
          rw [← zpow_natCast u d, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        rw [hu_eq]
        exact Subgroup.mul_mem _
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
    have hcard_K : Nat.card K = k / Nat.gcd d k := by
      rw [hK_zpow, Nat.card_zpowers, orderOf_pow, hord_u, Nat.gcd_comm]
    -- Relate Nat.card H to Nat.card K * Nat.card D
    let φH : H' →* K :=
      { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1) }
    have hφH_surj : Function.Surjective φH := by
      rintro ⟨y, ⟨x, hxH, rfl⟩⟩
      exact ⟨⟨x, hxH⟩, rfl⟩
    have hD'_le_H' : D' ≤ H' := fun x hx => Subgroup.mem_sup_left hx
    have hcard_ker : Nat.card φH.ker = Nat.card D := by
      rw [← hcard_D']
      refine Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, hxker⟩ => ⟨x, by
            have h1 : φ x = 1 := congrArg Subtype.val hxker
            exact (QuotientGroup.eq_one_iff x).mp h1⟩
          invFun := fun ⟨x, hxD'⟩ => ⟨⟨x, hD'_le_H' hxD'⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hxD')⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_H_eq : Nat.card H = Nat.card K * Nat.card D := by
      rw [← hcard_H']
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φH.ker
      have h2 : Nat.card (H' ⧸ φH.ker) = Nat.card K :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φH hφH_surj).toEquiv
      rw [h2, hcard_ker] at h1
      exact h1
    have hformula : Nat.card H * Nat.gcd d (Nat.card f.range / Nat.card D) = Nat.card f.range := by
      rw [hk_eq, hcard_H_eq, hcard_K]
      calc (k / Nat.gcd d k * Nat.card D) * Nat.gcd d k
          = (k / Nat.gcd d k * Nat.gcd d k) * Nat.card D := by ring
        _ = k * Nat.card D := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d k)]
        _ = Nat.card f.range := hcard_f_eq
    refine ⟨hformula, ?_⟩
    intro hcop
    have hd1 : d = 1 := hcop
    have hcard_eq : Nat.card H = Nat.card f.range := by
      have hf' := hformula
      rw [hd1, Nat.gcd_one_left, mul_one] at hf'
      exact hf'
    have hcard_H'_eq : Nat.card H' = Nat.card f.range := by rw [hcard_H', hcard_eq]
    have hH'_top : H' = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      exact hcard_H'_eq
    apply le_antisymm hH_le
    intro x hx
    have : (⟨x, hx⟩ : f.range) ∈ H' := by rw [hH'_top]; trivial
    exact this
  exact ⟨hPart1, hPart2, hPart3, hPart4, hPart5, hPart6⟩
