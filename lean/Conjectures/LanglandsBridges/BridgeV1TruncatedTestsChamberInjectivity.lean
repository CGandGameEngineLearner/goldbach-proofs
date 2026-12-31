import Mathlib
import Conjectures.LanglandsBridges.DanusChamberRegularPoint

theorem tt_int {G : Type} [Group G] (L : Subgroup G) {D : Type} [TopologicalSpace D]
    [CompactSpace D] [MeasurableSpace D] [BorelSpace D] (μ : MeasureTheory.Measure D)
    (w : D → ℂ) (g : D → G) (hw : MeasureTheory.Integrable w μ)
    (hg : IsLocallyConstant (fun t => (g t : G ⧸ L))) :
    ∃ θ : G →₀ ℂ, ∀ f : G → ℂ, (∀ k ∈ L, ∀ x, f (x * k) = f x) →
      Finsupp.linearCombination ℂ f θ = ∫ t, w t * f (g t) ∂μ := by
  classical
  let S : G ⧸ L → Set D := fun c => {t | (g t : G ⧸ L) = c}
  have hS : ∀ c, MeasurableSet (S c) := fun c => (hg.isOpen_fiber c).measurableSet
  refine ⟨∑ c ∈ hg.range_finite.toFinset, Finsupp.single c.out (∫ t, (S c).indicator w t ∂μ), ?_⟩
  intro f hf
  rw [map_sum]
  have h1 : ∀ c ∈ hg.range_finite.toFinset, Finsupp.linearCombination ℂ f
      (Finsupp.single c.out (∫ t, (S c).indicator w t ∂μ)) =
      ∫ t, (S c).indicator w t * f c.out ∂μ := by
    intro c _
    rw [Finsupp.linearCombination_single, smul_eq_mul, MeasureTheory.integral_mul_const]
  rw [Finset.sum_congr rfl h1, ← MeasureTheory.integral_finsetSum _
    (fun c _ => (hw.indicator (hS c)).mul_const _)]
  congr 1
  funext t
  rw [Finset.sum_eq_single (g t : G ⧸ L)]
  · have h2 : t ∈ S (g t : G ⧸ L) := rfl
    rw [Set.indicator_of_mem h2]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L (g t)
    rw [hk, hf _ k.2]
  · intro c _ hc
    have h2 : t ∉ S c := fun h => hc (Eq.symm h)
    rw [Set.indicator_of_notMem h2, zero_mul]
  · intro h
    exact absurd (hg.range_finite.mem_toFinset.2 ⟨t, rfl⟩) h

theorem tt_fold {A Y : Type} [AddCommGroup A] [AddCommGroup Y] [Module ℂ Y]
    (T : Representation ℂ (Multiplicative A) Y) (p : Y →ₗ[ℂ] ℂ) (l : List (A × ℂ)) :
    ∀ y : Y, l.foldl (fun (g : A → ℂ) (p : A × ℂ) (u : A) => g (u + p.1) - p.2 * g u)
        (fun u => p (T (Multiplicative.ofAdd u) y)) =
      fun u => p (T (Multiplicative.ofAdd u)
        (l.foldl (fun y p => T (Multiplicative.ofAdd p.1) y - p.2 • y) y)) := by
  induction l with
  | nil => intro y; rfl
  | cons a l ih =>
    intro y
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    funext u
    have h : T (Multiplicative.ofAdd (u + a.1)) y =
        T (Multiplicative.ofAdd u) (T (Multiplicative.ofAdd a.1) y) := by
      rw [ofAdd_add, map_mul]; rfl
    change p (T (Multiplicative.ofAdd (u + a.1)) y) - a.2 * p (T (Multiplicative.ofAdd u) y) = _
    rw [h, map_sub, map_sub, map_smul, map_smul, smul_eq_mul]

theorem tt_eig {A Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (T : A → Y →ₗ[ℂ] Y) (m : A → ℂ) (l : List (A × ℂ)) (hl : ∀ p ∈ l, m p.1 ≠ p.2) :
    ∀ y : Y, (∀ a, T a y = m a • y) →
      l.foldl (fun y p => T p.1 y - p.2 • y) y = 0 → y = 0 := by
  induction l with
  | nil => intro y _ h; exact h
  | cons a l ih =>
    intro y hy h
    rw [List.foldl_cons] at h
    have h1 := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (T a.1 y - a.2 • y)
      (fun b => by rw [hy a.1, map_sub, map_smul, map_smul, hy b, smul_sub, smul_comm (m b),
        smul_comm (m b)]) h
    rw [hy, ← sub_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (hl a List.mem_cons_self))

theorem tt_open {N b : ℕ} (Ω : Set (Fin N → ℂ)) (hΩ : IsOpen Ω) (h0 : ∀ x ∈ Ω, ∀ j, x j ≠ 0)
    (m n : Fin b → Fin N → ℤ) (c k : Fin b → ℂ) :
    IsOpen {x | x ∈ Ω ∧ ∀ i, c i * ∏ j, x j ^ m i j ≠ k i * ∏ j, x j ^ n i j} := by
  have hz : ∀ v : Fin N → ℤ, ContinuousOn (fun x : Fin N → ℂ => ∏ j, x j ^ v j) Ω := fun v =>
    continuousOn_finsetProd _ fun j _ =>
      ContinuousOn.zpow₀ (continuous_apply j).continuousOn _ fun x hx => Or.inl (h0 x hx j)
  have hc : ContinuousOn (fun (x : Fin N → ℂ) (i : Fin b) =>
      c i * ∏ j, x j ^ m i j - k i * ∏ j, x j ^ n i j) Ω :=
    continuousOn_pi.2 fun i => (continuousOn_const.mul (hz _)).sub (continuousOn_const.mul (hz _))
  have ho : IsOpen {y : Fin b → ℂ | ∀ i, y i ≠ 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage (continuous_apply i)
  have h := hc.isOpen_inter_preimage hΩ ho
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, sub_ne_zero]

theorem Conjectures.LanglandsBridges.BridgeV1TruncatedTestsChamberInjectivity : (by
  classical
  exact
    ∀ (G : Type) [Group G] (L Γ : Subgroup G) (B : Submodule ℂ (G → ℂ))
      (σ : Representation ℂ G (G → ℂ)) (N d : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (E : Fin d → Ω → G → ℂ) (Q : Type) (P : Q) (r : Q → ℕ) (β Y : Q → Type)
      [∀ q, AddCommGroup (Y q)] [∀ q, Module ℂ (Y q)],
      let Z := fun q : Q => Fin (r q) → ℤ
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧ ∀ k ∈ L, σ k f = f
      let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
      ∀ (C : ∀ q, (G → ℂ) →ₗ[ℂ] Y q)
        (T : ∀ q, Representation ℂ (Multiplicative (Z q)) (Y q))
        (pair : ∀ q, β q → Y q →ₗ[ℂ] ℂ),
      let diff := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : Y q) =>
        ∀ a : Fin s → Z q,
          (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
            (fun y p => T q (Multiplicative.ofAdd p.1) y - p.2 • y) v = 0
      (∀ a f x, σ a f x = f (x*a)) →
      (∀ q y, (∀ j, pair q j y = 0) → y = 0) →
      (∀ q j z, ∃ (D : Type) (_ : TopologicalSpace D) (_ : CompactSpace D)
        (_ : MeasurableSpace D) (_ : BorelSpace D) (μ : MeasureTheory.Measure D)
        (w : D → ℂ) (g : D → G),
        MeasureTheory.Integrable w μ ∧ IsLocallyConstant (fun t => (g t : G ⧸ L)) ∧
        ∀ f, fixed f → pair q j (T q (Multiplicative.ofAdd z) (C q f)) =
          ∫ t, w t * f (g t) ∂μ) →
      (∀ f, fixed f → (∀ q, ∃ (s : ℕ) (η : Fin s → (Multiplicative (Z q) →* ℂˣ)),
        diff q s (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) (C q f)) → f ∈ B) →
      (∀ i x, fixed (E i x)) →
      (∀ (i : Fin d) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Oˣ)),
        ∀ x : Ω, diff q s
          (fun l a => ev x (χ l (Multiplicative.ofAdd a) : O)) (C q (E i x))) →
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
        ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
      ∀ (b : ℕ) (φ : Ω → (Fin d → ℂ) →ₗ[ℂ] Y P)
        (mu : Ω → Z P → ℂ) (nu : Ω → Fin b → Z P → ℂ),
      (∀ x u, u ≠ 0 → ∃ j, pair P j (φ x u) ≠ 0) →
      (∀ x u a, T P (Multiplicative.ofAdd a) (φ x u) = mu x a • φ x u) →
      (∀ x u, diff P b (nu x) (C P (F x u) - φ x u)) →
      (∀ i, ∃ (a : Z P) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) →
      ∃ θ : (q : Q) → β q → Z q → (G →₀ ℂ),
        let kills := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : G → ℂ) =>
          ∀ (j : β q) (a : Fin s → Z q) (z : Z q),
            (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
              (fun (g : Z q → ℂ) (p : Z q × ℂ) (u : Z q) => g (u + p.1) - p.2 * g u)
              (fun u => Finsupp.linearCombination ℂ v (θ q j u)) z = 0
        (∀ q j z f, fixed f → Finsupp.linearCombination ℂ f (θ q j z) =
          pair q j (T q (Multiplicative.ofAdd z) (C q f))) ∧
        (∀ (i : Fin d) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Oˣ)),
          ∀ x : Ω, kills q s
            (fun l a => ev x (χ l (Multiplicative.ofAdd a) : O)) (E i x)) ∧
        (∀ f, fixed f → (∀ q, ∃ (s : ℕ) (η : Fin s → (Multiplicative (Z q) →* ℂˣ)),
          kills q s (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) f) → f ∈ B) ∧
        ∃ U : Set (Fin N → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
          ∀ x : Ω, x.val ∈ U → Function.Injective (F x)) := by
  classical
  intro G _ L Γ B σ N d Ω O _ _ _ e ev E Q P r β Y _ _ Z fixed F C T pair diff hσ hsep hpair haut
    hE hEdiff hΩ hne h0 hev b φ mu nu hφ hmu hnu hexp
  have hex : ∀ (q : Q) (j : β q) (z : Z q), ∃ θ : G →₀ ℂ, ∀ f, fixed f →
      Finsupp.linearCombination ℂ f θ = pair q j (T q (Multiplicative.ofAdd z) (C q f)) := by
    intro q j z
    obtain ⟨D, _, _, _, _, μ, w, g, hw, hg, h⟩ := hpair q j z
    obtain ⟨θ, hθ⟩ := tt_int L μ w g hw hg
    refine ⟨θ, fun f hf => (hθ f ?_).trans (h f hf).symm⟩
    intro k hk x
    exact (hσ k f x).symm.trans (congrFun (hf.2 k hk) x)
  choose θ hθ using hex
  refine ⟨θ, ?_⟩
  intro kills
  have key : ∀ (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (f : G → ℂ), fixed f →
      (kills q s h f ↔ diff q s h (C q f)) := by
    intro q s h f hf
    have e1 : ∀ j, (fun u => Finsupp.linearCombination ℂ f (θ q j u)) =
        fun u => pair q j (T q (Multiplicative.ofAdd u) (C q f)) :=
      fun j => funext fun u => hθ q j u f hf
    have e2 : ∀ (j : β q) (a : Fin s → Z q) (z : Z q),
        (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
          (fun (g : Z q → ℂ) (p : Z q × ℂ) (u : Z q) => g (u + p.1) - p.2 * g u)
          (fun u => Finsupp.linearCombination ℂ f (θ q j u)) z =
        pair q j (T q (Multiplicative.ofAdd z)
          ((List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
            (fun y p => T q (Multiplicative.ofAdd p.1) y - p.2 • y) (C q f))) := by
      intro j a z
      rw [e1 j]
      exact congrFun (tt_fold (T q) (pair q j) _ (C q f)) z
    constructor
    · intro hk a
      apply hsep
      intro j
      have h1 := (e2 j a 0).symm.trans (hk j a 0)
      have h3 : T q (Multiplicative.ofAdd (0 : Z q)) = 1 := map_one (T q)
      rw [h3] at h1
      exact h1
    · intro hd j a z
      refine (e2 j a z).trans ?_
      refine (congrArg (fun y => pair q j (T q (Multiplicative.ofAdd z) y)) (hd a)).trans ?_
      change pair q j (T q (Multiplicative.ofAdd z) 0) = 0
      rw [map_zero, map_zero]
  refine ⟨hθ, ?_, ?_, ?_⟩
  · intro i q
    obtain ⟨s, χ, h⟩ := hEdiff i q
    exact ⟨s, χ, fun x => (key q s (fun l a => (ev x (χ l (Multiplicative.ofAdd a) : O) : ℂ)) _ (hE i x)).2 (h x)⟩
  · intro f hf h
    refine haut f hf fun q => ?_
    obtain ⟨s, η, h1⟩ := h q
    exact ⟨s, η, (key q s (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) _ hf).1 h1⟩
  · choose a m n c k hmn hmk using hexp
    obtain ⟨x0, hx0, _, hx1, _⟩ := Conjectures.LanglandsBridges.DanusChamberRegularPoint N Ω
      (Fin b) (Finsupp.single 0 1) m n c k hΩ hne (fun x hx j => h0 ⟨x, hx⟩ j)
      (Finsupp.single_ne_zero.2 one_ne_zero) hmn
    refine ⟨{x | x ∈ Ω ∧ ∀ i, (c i : ℂ) * ∏ j, x j ^ m i j ≠ (k i : ℂ) * ∏ j, x j ^ n i j},
      tt_open Ω hΩ (fun x hx j => h0 ⟨x, hx⟩ j) m n _ _, ⟨x0, hx0, hx1⟩, fun x hx => hx.1, ?_⟩
    intro x hx
    have hker : ∀ u, F x u = 0 → u = 0 := by
      intro u hu
      by_contra hu0
      obtain ⟨j, hj⟩ := hφ x u hu0
      apply hj
      have h1 := hnu x u a
      rw [hu, map_zero, zero_sub] at h1
      have h2 := tt_eig (fun z : Z P => T P (Multiplicative.ofAdd z)) (mu x)
        (List.ofFn (fun l : Fin b => (a l, nu x l (a l)))) (by
          intro p hp
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
          change mu x (a i) ≠ nu x i (a i)
          rw [(hmk i x).1, (hmk i x).2, hev, hev]
          exact hx.2 i) (-φ x u) (fun z => by
            change T P (Multiplicative.ofAdd z) (-φ x u) = _
            rw [map_neg, hmu, smul_neg]) h1
      rw [neg_eq_zero.1 h2, map_zero]
    intro u v huv
    have h3 : F x (u - v) = 0 := by
      have h4 : F x (u - v) = F x u - F x v := by
        change ∑ i, (u - v) i • E i x = ∑ i, u i • E i x - ∑ i, v i • E i x
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
      rw [h4, huv, sub_self]
    exact sub_eq_zero.1 (hker _ h3)
