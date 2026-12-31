import Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika.Formulas

open LSGL in
set_option maxHeartbeats 1800000 in
theorem Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika : (∀ (k : Type) [Field k] [Fintype k] (n : ℕ), 1 ≤ n →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let G := Matrix.GeneralLinearGroup (Fin n) F
let K : Subgroup G := (Matrix.GeneralLinearGroup.map (Subring.subtype O)).range
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin n, g.val i i = 1) ∧ (∀ i j : Fin n, j < i → g.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin n → ℤ) → G := fun μ =>
  Units.mk
    (Matrix.diagonal (fun i : Fin n => (HahnSeries.single (μ i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin n => (HahnSeries.single (-(μ i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl)
let Dom : (Fin n → ℤ) → Prop := fun μ => ∀ i j : Fin n, i ≤ j → μ j ≤ μ i
let deltaHalf : (Fin n → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℝ) ^ (-(Finset.sum Finset.univ (fun i : Fin n =>
    Finset.sum (Finset.filter (fun j : Fin n => i < j) Finset.univ) (fun j => ((μ i - μ j : ℤ) : ℝ))) / 2)) : ℝ)
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin n → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin n → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin n → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin n → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin n => (z i : ℂ) ^ (μ i))
(∀ g : G, ∃! μ : Fin n → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin n → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin n → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin n → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ σ : Equiv.Perm (Fin n), ∀ μ : Fin n → ℤ, satCoeff f (μ ∘ σ) = satCoeff f μ)) ∧
(∀ c : (Fin n → ℤ) → ℂ, Set.Finite { μ : Fin n → ℤ | c μ ≠ 0 } →
  (∀ σ : Equiv.Perm (Fin n), ∀ μ : Fin n → ℤ, c (μ ∘ σ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin n → ℤ, satCoeff f μ = c μ) ∧
(∀ (ψ₀ : AddChar k ℂ), (∃ a : k, ψ₀ a ≠ 1) →
  ∀ z : Fin n → ℂˣ, Function.Injective z →
    ∃! W : G → ℂ,
      W 1 = 1 ∧
      (∀ (u : N) (g : G), ∀ h ∈ K,
        W (u.1 * g * h) =
          (Finset.prod Finset.univ (fun i : Fin (n - 1) =>
            ψ₀ (HahnSeries.coeff (u.1.val ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (-1)))) * W g) ∧
      (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f W g = satEval f z * W g) ∧
      (∀ μ : Fin n → ℤ, ¬ Dom μ → W (diagPow μ) = 0) ∧
      (∀ μ : Fin n → ℤ, Dom μ →
        W (diagPow μ) * Matrix.det (Matrix.of fun i j : Fin n => (z i : ℂ) ^ (n - 1 - j.1)) =
          deltaHalf μ * Matrix.det (Matrix.of fun i j : Fin n => (z i : ℂ) ^ (μ j + ((n - 1 - j.1 : ℕ) : ℤ))))) ∧
(∀ z : Fin n → ℂˣ, Function.Injective z →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin n → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : Equiv.Perm (Fin n) =>
        ((Fintype.card k : ℂ)⁻¹) ^ (Finset.card (Finset.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) Finset.univ)))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : Equiv.Perm (Fin n) =>
        (Finset.prod Finset.univ (fun i : Fin n =>
          Finset.prod (Finset.filter (fun j : Fin n => i < j) Finset.univ) (fun j =>
            (1 - (Fintype.card k : ℂ)⁻¹ * (z (w j) : ℂ) * (z (w i) : ℂ)⁻¹) /
            (1 - (z (w j) : ℂ) * (z (w i) : ℂ)⁻¹)))) *
        Finset.prod Finset.univ (fun i : Fin n => (z (w i) : ℂ) ^ (μ i)))))) := by
  intro k _ _ n hn F O G K N
  let D := series k
  have ek : K = D.K n := LocalData.compact_eq O n
  have en : N = LocalData.U F n := LocalData.closure_eq n
  rw [ek,en]
  intro N_O diagPow Dom deltaHalf
  have ed : diagPow = D.t := by
    funext μ
    apply Units.ext
    change Matrix.diagonal (fun i => (HahnSeries.single (μ i) (1 : k) : F)) =
      Matrix.diagonal (fun i => (X k) ^ μ i)
    exact congrArg Matrix.diagonal (funext fun i => RatFunc.single_zpow (μ i))
  have eh : deltaHalf = D.delta := by
    funext μ
    unfold deltaHalf
    rw [← neg_div]
    exact half_eq k μ
  have em : Dom = (Antitone : Wt n → Prop) := by
    funext μ
    exact propext ⟨fun h i j hij => h i j hij,fun h i j hij => h hij⟩
  rw [ed,eh,em]
  intro H conv act sc ev
  have good {f : G → ℂ} (hf : H f) : D.Good f := by
    obtain ⟨_,_,ha⟩ := D.HC_ad hn (f := f) hf
    exact ha.1
  have he {f : G → ℂ} (hf : H f) : sc f = D.sc f :=
    funext (D.sc_eq (good hf))
  have eval {f : G → ℂ} (hf : H f) (z : Param n) : ev f z = D.ev f z := by
    change (∑' μ, sc f μ * mon z μ) = _
    rw [he hf,D.push_sum (good hf)]
    rfl
  have eigen (z : Param n) (W : G → ℂ) :
      (∀ f : G → ℂ, H f → ∀ g : G, act f W g = ev f z * W g) ↔
        (∀ f, D.HC f → D.Eig z W f) := by
    apply forall_congr'
    intro f
    apply forall_congr'
    intro hf
    have ea : act f W = D.act f W := funext (D.act_eq (good hf))
    rw [ea,eval hf]
    rfl
  refine ⟨fun g => D.cartan g, D.cell_fin hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    have ec : conv f g = D.CV f g := funext fun x => D.total_tsum (good hf) (fun y => g (y⁻¹*x))
    have hc : H (conv f g) := ec.symm ▸ D.good_HC (SatakeGen.cvbi (good hf) (good hg))
    refine ⟨hc,fun z => ?_⟩
    rw [eval hc,eval hf,eval hg,ec,D.ev_mul (good hf) (good hg)]
  · intro f hf
    obtain ⟨_,_,ha⟩ := D.HC_ad hn (f := f) hf
    rw [he hf]
    exact ⟨Set.Finite.subset (Finset.finite_toSet _) (D.sc_support ha.1),ha.2.2.1⟩
  · intro c hc hs
    obtain ⟨f,⟨hf,h⟩,hu⟩ := D.sc_bij hn c hc hs
    refine ⟨f,⟨hf,by rw [he hf];exact h⟩,?_⟩
    rintro g ⟨hg,eg⟩
    exact hu g ⟨hg,by rwa [he hg] at eg⟩
  · intro p hp z hi
    have h := D.wh hn (psi_add p) (psi_triv p) (psi_detect hp) z hi
    simp only [psi_phase] at h
    simp only [eigen]
    exact h
  · intro z hi
    have h := D.omega_full hn (show 1 < Fintype.card k from Fintype.one_lt_card) z hi
    have es : D.size = Fintype.card k := rfl
    simp only [es, Mac.raw, Mac.cf_eq] at h
    simp only [eigen]
    exact h
