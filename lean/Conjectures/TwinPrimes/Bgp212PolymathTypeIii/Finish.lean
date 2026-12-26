import Conjectures.TwinPrimes.Bgp212PolymathTypeIii.Profile

open BgpSingle PrimeGap186 Finset

theorem BgpSingle.finish (h3 : RankThreeKloostermanBound186)
    (h2 : RankTwoKloostermanCorrelationBound186) : (by
  classical
  exact
    let AsympEq (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y
    let IsCoefficientSequence (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
      ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l
    let LocatedAtScale (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N
    let dconv (α β : ℕ → ℂ) : ℕ → ℂ :=
      fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)
    let sumError (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
      (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
        (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n
    let CoprimeBelow (a : ℕ) (x : ℝ) : Prop :=
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p
    let HasEquidistribution (x : ℝ) (D : Finset ℕ) (f : ℕ → ℂ) (a : ℕ) (A C : ℝ) : Prop :=
      ∑ d ∈ D with Squarefree d, ‖sumError f d a‖ ≤ C * x / (Real.log x) ^ A
    let moduliRange (x ω : ℝ) : Finset ℕ :=
      Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * ω)⌋₊
    let IsSmoothAtScale (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
        (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
        ∀ n : ℕ, α n = ψ ((n : ℝ) / N)
    let moduliIII (x ω δ : ℝ) : Finset ℕ :=
      {d ∈ moduliRange x ω | ∃ r : ℕ, r ∣ d ∧
          x ^ (1 / 3 + 4 * δ / 3 - 4 * ω / 3 - δ) < r ∧ r < x ^ (1 / 3 + 4 * δ / 3 - 4 * ω / 3)}
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi),
      ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 12), ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ δ ∈ Set.Ioo 0 (1 / 4 + ω),
      ∀ θ > (0 : ℝ),
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ α ψ₁ ψ₂ ψ₃ : ℕ → ℂ,
      ∀ M ≥ (1 : ℝ), ∀ N₁ ≥ (1 : ℝ), ∀ N₂ ≥ (1 : ℝ), ∀ N₃ ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α →
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₁ → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₂ → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₃ →
      LocatedAtScale scaleLo scaleHi α M →
      IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₁ N₁ → IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₂ N₂ → IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₃ N₃ →
      AsympEq asympLo asympHi (M * N₁ * N₂ * N₃) x →
      asympLo * x ^ (1 - κ) ≤ N₁ * N₂ →
      asympLo * x ^ (1 - κ) ≤ N₁ * N₃ →
      asympLo * x ^ (1 - κ) ≤ N₂ * N₃ →
      asympLo * x ^ (1 - 2 * κ) ≤ N₁ → N₁ ≤ asympHi * x ^ κ →
      asympLo * x ^ (1 - 2 * κ) ≤ N₂ → N₂ ≤ asympHi * x ^ κ →
      asympLo * x ^ (1 - 2 * κ) ≤ N₃ → N₃ ≤ asympHi * x ^ κ →
      28 * ω + 9 * κ + 8 * δ + θ ≤ 4 →
      CoprimeBelow a x →
      HasEquidistribution x (moduliIII x ω δ) (dconv (dconv (dconv α ψ₁) ψ₂) ψ₃) a A C) := by
  classical
  dsimp only
  intro D k l c b a H B m _ _ hc hb ha hH om ho κ _ δ hd θ hθ
  obtain ⟨ho0,ho1⟩ := ho
  have hd0 := hd.1
  have hb0 := hc.trans hb
  have hH0 := ha.trans hH
  refine ⟨1, one_pos, ?_⟩
  intro _ _ A hA
  by_cases hbudget : 28 * om + 9 * κ + 8 * δ + θ ≤ 4
  · have hs : 1/18 + 28/9*om + 2/9*(4*δ) < 1/2 - κ := by linarith
    let C := max 1 (max (max b H) (max (1/c) (1/a)))
    have hC : 1 ≤ C := le_max_left _ _
    have hC0 := zero_lt_one.trans_le hC
    have hc' : 1/C ≤ c := (div_le_iff₀ hC0).mpr (by
      have hl : 1/c ≤ C := (le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      rw [mul_comm]; exact (div_le_iff₀ hc).mp hl)
    have ha' : 1/C ≤ a := (div_le_iff₀ hC0).mpr (by
      have hl : 1/a ≤ C := (le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      rw [mul_comm]; exact (div_le_iff₀ ha).mp hl)
    have hb' : b ≤ C := (le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have hH' : H ≤ C := (le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have hΔ : 0 < 4*δ := by positivity
    let e := min (1/100 : ℝ) (min ((3*(1/2-κ)/4 - 7*om/3 - (4*δ)/6 - 1/24)/8)
      ((1/2 + 4*δ - 6*om)/12))
    let J := Nat.ceil (22/e) + 2
    let E : ℕ := (range (J+1)).sup m
    let L : ℝ := ∑ j ∈ range (J+1), |B j| * 2 ^ m j
    let Lα : ℝ := |D| * 3^l
    have hmain := globalCut ⟨h3,h2⟩ om (4*δ) (1/2-κ) C (E:ℝ) (l:ℝ) k ho0 ho1 hΔ hC hs
    have he : 0 < e := hmain.1
    obtain ⟨K,X,hK,hX,hm⟩ := hmain.2 e he le_rfl A hA
    let Z := max X (max H (b*H))
    have hXZ : X ≤ Z := le_max_left _ _
    have hz : 1 < Z := (Real.one_lt_exp_iff.mpr one_pos).trans_le (hX.trans hXZ)
    obtain ⟨W,hw⟩ := smallRange D k l c b H A Z hb0 hH0 hA hz
    refine ⟨max W (K*(Lα*L*L*L)), ?_⟩
    intro x hx α f g h M hM R hR S hS T hT u iα if' ig ih lα sf sg sh ht
      hrs hrt hst _ hr _ hs' _ ht' _ hu
    change AsympEq' a H (M*R*S*T) x at ht
    change ∑ q ∈ mods x om δ with Squarefree q,
        ‖SumErr' (DConv' (DConv' (DConv' α f) g) h) q u‖ ≤ _
    have hx1 : 1 ≤ x := by linarith
    have hx0 := zero_lt_one.trans_le hx1
    have hl := Real.rpow_nonneg (Real.log_nonneg hx1) A
    by_cases hxZ : x ≤ Z
    · exact (hw x hx hxZ om δ ho1 α f g h M R S T u hM hR hS hT ht.2 iα if' ig ih lα
        (smoothLoc hR sf) (smoothLoc hS sg) (smoothLoc hT sh)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) hl)
    have hzx := le_of_not_ge hxZ
    have hXx := hXZ.trans hzx
    have hxexp := hX.trans hXx
    have hxH : H ≤ x := (le_max_left _ _).trans ((le_max_right X _).trans hzx)
    have hxbH : b*H ≤ x := (le_max_right _ _).trans ((le_max_right X _).trans hzx)
    have hnx : H*x ≤ x^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hxH hx0.le
    obtain ⟨m0,r0,s0,t0⟩ := scale_bounds hM hR hS hT ht.2
    have hbM : b*M ≤ x^2 := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left m0 hb0.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hxbH hx0.le)
    obtain ⟨F,hF0,hF,ls,lc⟩ := mark hc' hb' hC hxexp hM hbM iα lα
    obtain ⟨p,cp,sp,dp,ap,fp⟩ := profile J hc hC hc' hb' hxexp hR (r0.trans hnx) sf
    obtain ⟨q,cq,sq',dq,aq,gq⟩ := profile J hc hC hc' hb' hxexp hS (s0.trans hnx) sg
    obtain ⟨r,cr,sr,dr,ar,hr0⟩ := profile J hc hC hc' hb' hxexp hT (t0.trans hnx) sh
    have hmn : x/C ≤ M*(R*S*T) := by
      rw [div_eq_mul_one_div,mul_comm,← mul_assoc,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ha' hx0.le).trans ht.1
    have hmn' : M*(R*S*T) ≤ C*x := by
      rw [← mul_assoc,← mul_assoc]
      exact ht.2.trans (mul_le_mul_of_nonneg_right hH' hx0.le)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hLα : 0 ≤ Lα := by dsimp [Lα]; positivity
    have bound := hm x hXx M R S T hM hR hS hT hmn hmn'
      (pad hx1 hC ha' he hrs) (pad hx1 hC ha' he hrt) (pad hx1 hC ha' he hst)
      (padUp hx1 hC hH' he hr) (padUp hx1 hC hH' he hs') (padUp hx1 hC hH' he ht')
      ⟨x^(4*δ), Real.one_le_rpow hx1 hΔ.le⟩ rfl (qset x om δ) (geom hx1 ho1 hC he)
      Lα L L L hLα hL hL hL F ls lc p q r cp cq cr sp sq' sr dp dq dr u (qUnit hx1 ho1 hu)
    rw [← fourConv F _ _ _ α f g h hF0 hF ap aq ar fp gq hr0, sumQ]
    exact bound.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le) hl)
  · refine ⟨0, ?_⟩
    intros
    exact False.elim (hbudget (by assumption))
