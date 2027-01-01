import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection.Conj
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Bound
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Zero
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Total
import Conjectures.LanglandsBridges.V29Part9UnitaryWhittakerCocharacter

set_option maxHeartbeats 400000 in

theorem SU.finish : (by
  classical
  exact
    ∀ (E : Type) [Field E] (O : ValuationSubring E) (σ : E ≃+* E)
      (ϖ : Eˣ) (ψ : E → ℂˣ) (n : ℕ),
    let G := (Matrix (Fin n) (Fin n) E)ˣ
    let J := Matrix.of fun i j : Fin n =>
      if i.val + j.val + 1 = n then (-1 : E) ^ i.val else 0
    let U := fun g : G => (g.val.map σ).transpose * J * g.val = J
    let K := fun k : G => U k ∧ ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let N := fun u : G => U u ∧ (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ j : Fin n,
      if i.val + 1 = j.val then u.val i j else 0)
    let diag := fun (a : Fin n → ℤ) (d : G) =>
      (∀ i, a i.rev = -a i) ∧ d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E))
    3 ≤ n → Function.Involutive σ → (∀ x ∈ O, σ x ∈ O) → σ ϖ.val = ϖ.val →
    (∃ c ∈ O, c + σ c = 1) →
    (∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a) →
    (∀ x y, ψ (x + y) = ψ x * ψ y) →
    (∀ x : E, σ x = x → ((∀ t ∈ O, σ t = t → ψ (x*t) = 1) ↔ x ∈ O)) →
    (∀ (a : Fin n → ℤ) (d : G), diag a d → ¬ Antitone a →
      ∃ u : G, N u ∧ θ u ≠ 1 ∧ K (d⁻¹ * u * d)) →
    ((∀ g : G, U g → ∃ (a : Fin n → ℤ) (d u k : G),
      diag a d ∧ N u ∧ K k ∧ g = u * d * k) →
      ∀ W : G → ℂ,
      (∀ u g k : G, N u → U g → K k → W (u * g * k) = (θ u : ℂ) * W g) →
      (∀ (a : Fin n → ℤ) (d : G), diag a d → Antitone a →
        ∃ (m : ℕ) (k : Fin m → G) (c : ℂ), 0 < m ∧ (∀ i, K (k i)) ∧
          (∃ i, k i = 1) ∧ (∀ g : G, U g → (∑ i, W (g * k i * d)) = c * W g)) →
      (∀ (a : Fin n → ℤ) (d : G), diag a d → W d ≠ 0 → Antitone a) ∧
      (W 1 = 0 ↔ (∀ g : G, U g → W g = 0)))) := by
  classical
  intro E _ O σ ϖ ψ n G J U K N θ diag hn hinv hO hϖ hc hv hadd hψ hroot hiwa W hw hsum
  have hJ : ∀ i j : Fin n, J i j ≠ 0 → i.val + j.val + 1 = n := by
    intro i j h
    by_contra h'
    exact h (if_neg h')
  have u1 : U 1 := by
    change ((1 : Matrix (Fin n) (Fin n) E).map σ).transpose * J * 1 = J
    simp
  have n1 : N 1 := by
    refine ⟨u1, ?_, ?_⟩
    · intro i j h
      simp [Matrix.one_apply,h.ne.symm]
    · intro i
      simp
  have k1 : K 1 := by
    refine ⟨u1, ?_⟩
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have huD (a : Fin n → ℤ) (d : G) (hd : diag a d) : U d :=
    SU.udiag σ ϖ hϖ a d hd.1 hd.2 J hJ
  have ht (u : G) (hu : N u)
      (hm : ∀ i j : Fin n, i.val + 1 = j.val → u.val i j ∈ O) : θ u = 1 := by
    have hσ := (Conjectures.LanglandsBridges.V29Part9UnitaryWhittakerCocharacter E σ n
      ϖ u.val hinv hϖ hu.2.1 hu.2.2 hu.1).2.1
    have hh := (hψ 1 (map_one σ)).mpr O.one_mem
    simp only [one_mul] at hh
    apply hh _ _ hσ
    apply O.sum_mem
    intro i _
    apply O.sum_mem
    intro j _
    split
    · exact hm i j (by assumption)
    · exact O.zero_mem
  have ht1 : θ 1 = 1 := ht 1 n1 (fun i j _ => (k1.2 i j).1)
  have hdom (a : Fin n → ℤ) (d : G) (hd : diag a d) (hne : W d ≠ 0) : Antitone a := by
    by_contra h
    obtain ⟨u, hu, hθ, hk⟩ := hroot a d hd h
    have hl := hw u d 1 hu (huD _ _ hd) k1
    have hr := hw 1 d _ n1 (huD _ _ hd) hk
    rw [mul_one] at hl
    rw [one_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, ht1,
        Units.val_one, one_mul] at hr
    apply hθ
    apply Units.ext
    exact mul_right_cancel₀ hne ((hl.symm.trans hr).trans (one_mul _).symm)
  refine ⟨hdom, ?_, fun h => h 1 u1⟩
  intro hzero
  have hdiag (t : ℕ) : ∀ (a : Fin n → ℤ) (d : G), diag a d → TW.score a = t → W d = 0 := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro a d hd ht'
      by_contra hne
      have ha := hdom a d hd hne
      obtain ⟨m,k,c,_,hk,⟨i₀,hi₀⟩,hs⟩ := hsum a d hd ha
      have hz := hs 1 u1
      simp only [one_mul,hzero,mul_zero] at hz
      let s := Finset.univ.filter (fun i => W (k i * d) ≠ 0)
      have hs' : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi₀, one_mul]⟩⟩
      have he (i : Fin m) (h : i ∈ s) : W (k i * d) = W d := by
        have hne' := (Finset.mem_filter.mp h).2
        have hud : U (k i * d) := SU.umul (σ := σ) (J := J) (hk i).1 (huD _ _ hd)
        obtain ⟨b, D, u, l, hD, hu, hl, eg⟩ := hiwa (k i * d) hud
        rw [eg, hw u D l hu (huD _ _ hD) hl] at hne' ⊢
        have hb : W D ≠ 0 := fun e => hne' (by rw [e, mul_zero])
        have hinvl : TW.K O l⁻¹ := by
          intro x y
          rw [inv_inv]
          exact (hl.2 x y).symm
        have ed : d = TW.D ϖ a := Units.ext hd.2
        have eD : D = TW.D ϖ b := Units.ext hD.2
        have eq : k i * TW.D ϖ a * l⁻¹ = u * TW.D ϖ b := by
          rw [← ed, ← eD, eg, mul_inv_cancel_right]
        obtain ⟨hbound,heq⟩ := TW.bound O ϖ hv a b ha u (k i) l⁻¹ hu.2 (hk i).2 hinvl eq
        by_cases e : b = a
        · have hθ := ht u hu (heq e)
          rw [hθ,Units.val_one,one_mul,eD,e,← ed]
        · have total := TW.total O ϖ hv a b u (k i) l⁻¹ hu.2 (hk i).2 hinvl eq
          have hlt := TW.decrease a b (hdom b D hD hb) total hbound e
          exact (hb (ih _ (hlt.trans_eq ht') b D hD rfl)).elim
      have H : (s.card : ℂ) * W d = 0 := by
        calc
          _ = ∑ _i ∈ s, W d := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ i ∈ s, W (k i * d) := Finset.sum_congr rfl (fun i hi => (he i hi).symm)
          _ = ∑ i, W (k i * d) := by
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i hi hi'
            exact not_not.mp (fun h => hi' (Finset.mem_filter.mpr ⟨hi,h⟩))
          _ = 0 := hz
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hs'.card_pos.ne') hne H
  intro g hg
  obtain ⟨a,d,u,k,hd,hu,hk,rfl⟩ := hiwa g hg
  rw [hw _ _ _ hu (huD _ _ hd) hk,hdiag _ a d hd rfl,mul_zero]
