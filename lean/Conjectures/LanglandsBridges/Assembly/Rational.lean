import Conjectures.LanglandsBridges.Assembly.Join
namespace V1Assembly
set_option maxHeartbeats 2400000
theorem rationalTestsToQuotient : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →

      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      IsClosed (P : Set G) →
      ∀ (L Γ : Subgroup G), L ≤ J → IsCompact (L : Set G) → IsOpen (L : Set G) →
      ∀ (B : Submodule ℂ (G → ℂ)) (σ : Representation ℂ G (G → ℂ)),
      (∀ a f x, σ a f x = f (x * a)) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        IsLocallyConstant (fun a => σ a f)) →
      ∀ (m : G → ℕ) (t : ∀ a, Fin (m a) → G),
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) →
      ∀ (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ),
      Function.Injective ι →
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) →
      ∀ (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
        [CommRing O] [IsDomain O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
        (pt : O →ₐ[ℂ] ℂ) (p : O) (num : Fin d → G → O) (E : Fin d → Ω → G → ℂ)
      (Q : Type) (P₀ : Q) (r : Q → ℕ) (β Y : Q → Type)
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
      ∀ (b : ℕ) (φ : Ω → (Fin d → ℂ) →ₗ[ℂ] Y P₀)
        (mu : Ω → Z P₀ → ℂ) (nu : Ω → Fin b → Z P₀ → ℂ),
      (∀ x u, u ≠ 0 → ∃ j, pair P₀ j (φ x u) ≠ 0) →
      (∀ x u a, T P₀ (Multiplicative.ofAdd a) (φ x u) = mu x a • φ x u) →
      (∀ x u, diff P₀ b (nu x) (C P₀ (F x u) - φ x u)) →
      (∀ i, ∃ (a : Z P₀) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) →
        (∀ x, ev x p ≠ 0) →
        (∀ x i a, ev x (num i a) = ev x p * E i x a) →
        (∀ x u, (∀ γ ∈ Γ, ∀ a, F x u (γ*a) = F x u a) ∧ ∀ l ∈ L, σ l (F x u) = F x u) →
        ∀ Hk : G → Matrix (Fin d) (Fin d) O,
        (∀ a x u, (∑ j, σ (t a j) (F x u)) = F x (((Hk a).map (ev x)).mulVec u)) →
        (∀ a u, ι (((Hk a).map pt).mulVec u) = ∑ j, R (t a j) (ι u)) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        (∀ i, ∑ l, w i l • R (g i l) s = c i • s) ∧
      let U := Submodule.span ℂ (Set.range (fun a => R a s))
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = R a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x)) ∧
        ∃ (Z₁ : Submodule ℂ (G → ℂ)) (e : Z₁ →ₗ[ℂ] W), Z₁ ≤ B ∧
          (∀ a, ∀ f ∈ Z₁, σ a f ∈ Z₁) ∧ Function.Surjective e ∧
          ∀ a (f h : Z₁), h.val = σ a f.val → e h = π a (e f)
) := by
  classical
  intro G V I _ _ _ _ _ _ P J H τ v n g w c R hJ hv hp hi hj hg hw hc hcov had hclosed
    L Γ hL hcomp hopen B σ hσ hB m t ht d ι hinj hfix N Ω O _ _ _ e ev pt p num E
    Q P₀ r β Y _ _ Z fixed F C T pair diff hsep hpair hcrit hE hd ho hn hne hev
    b φ mu nu hφ hmu hnu hex hden hnum hF Hk hH hpt

  refine testsToQuotient G V I P J H τ v n g w c hJ hv hp hi hj hg hw hc hcov had hclosed
    L Γ hL hcomp hopen B σ hσ hB m t ht d ι hinj hfix N Ω O e ev pt Unit O
    (fun _ => p) (fun _ => 1) num E Q P₀ r β Y C T pair hsep hpair hcrit hE hd ho hn hne
    hev b φ mu nu hφ hmu hnu hex ?_ hF Hk hH hpt
  intro x
  refine ⟨fun a => ev x a / ev x p, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a d
    simp [add_div]
  · intro a d
    simp [smul_eq_mul, mul_div_assoc]
  · intro w
    simp [hden x]
  · intro l hl
    funext a
    have h₁ : l p = 1 := by simpa using hl.2.2 ()
    have h₂ : l (p * a) = ev x p * l a := hl.2.1 p a
    have h₃ : l (a * p) = ev x a * l p := hl.2.1 a p
    apply (eq_div_iff (hden x)).2
    rw [mul_comm, ← h₂, mul_comm, h₃, h₁, mul_one]
  · intro i a
    change ev x (num i a) / ev x p = E i x a
    rw [hnum, mul_comm, mul_div_cancel_right₀ _ (hden x)]
#print axioms rationalTestsToQuotient
end V1Assembly
