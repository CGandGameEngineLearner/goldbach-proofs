import Conjectures.LanglandsBridges.BridgeV1AdelicFlagHeightAndGrowth
import Conjectures.LanglandsBridges.BridgeV1FunctionFieldChamberConvergence
import Conjectures.LanglandsBridges.BridgeV1TruncatedTestsChamberInjectivity

open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
theorem flagToSummability : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      IsCompact (C : Set G) → (∀ g : G, ∃ p : ↥P, ∃ c : ↥C, g = p.val*c.val) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ j, IsLocallyConstant (fun p : ↥P => Multiplicative.toAdd (h p) j)) →
      (∀ v, IsLocallyConstant (fun p : ↥P => τ p v)) →
      ∀ (Z₀ : Subgroup (↥P)) (χ : ↥Z₀ →* ℂˣ) (u : Fin N → ℝ),
      (∀ z : ↥Z₀, (∀ v, τ z.val v = (χ z : ℂ) • v) ∧
        ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * (Multiplicative.toAdd (h z.val) j : ℝ))) →
      (∀ v : V, ∃ A : Set (↥P), IsCompact A ∧ ∀ p : ↥P, ℓ (τ p v) ≠ 0 →
        ∃ (q : ↥P) (z : ↥Z₀) (a : ↥P), q.val ∈ Γ ∧ a ∈ A ∧ p = q*z.val*a) →
      ∀ (K S : Type) [Field K] (F : S → Type) [∀ s, Field (F s)]
        (ι : ∀ s, K →+* F s) (ν : ∀ s, F s → ℤ) (div : K → S →₀ ℤ),
      (∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y)) →
      (∀ x s, div x s = ν s (ι s x)) → (∀ x, (div x).sum (fun _ z => z) = 0) →
      ∀ (r d : ℕ) (o : Fin d)
        (ρ : Fin r → ↥Γ →* Matrix (Fin d) (Fin d) K)
        (R : ∀ s, Fin r → G →* Matrix (Fin d) (Fin d) (F s)),
      (∀ s j γ a b, R s j γ.val a b = ι s (ρ j γ a b)) →
      (∀ γ : ↥Γ, Iff (γ.val ∈ P) (∀ j i, i ≠ o → ρ j γ o i = 0)) →
      (∀ g : G, ∃ A : S →₀ ℕ, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j g a b)) →
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧
        ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) →
      ∀ (W : Matrix (Fin r) (Fin N) ℝ) (D₀ : Matrix (Fin N) (Fin r) ℝ),
      D₀ * W = 1 →
      (∀ (p : ↥P) (j : Fin r), (∀ s i, i ≠ o → R s j p.val o i = 0) ∧
        (∀ s, R s j p.val o o ≠ 0) ∧
        ∃ l : S →₀ ℤ, (∀ s, l s = ν s (R s j p.val o o)) ∧
          (l.sum (fun _ z => z) : ℝ) = ∑ i, W j i * (Multiplicative.toAdd (h p) i : ℝ)) →
      ∀ (D : Type) (δ : D → ↥Γ), (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) →

      ∀ (k : Type) [Field k] [Fintype k] (v₀ : S) (deg : ℕ) (ι₀ : K →+* HahnSeries ℤ k),
      0 < deg → div 0 = 0 →
      (∀ x, div x v₀ = (deg : ℤ) * (ι₀ x).order) →
      (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
      IsOpen (L : Set G) → L ≤ C →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      ∃ Ω : Set (Fin N → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧ (∀ x : Ω, ∀ j, x.val j ≠ 0) ∧
        ∃ ev : Ω → O →ₐ[ℂ] ℂ,
        (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) ∧
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a))))
) := by
  classical
  intro G V _ _ _ _ _ _ P C L Γ τ ℓ N O _ _ _ e pt h hc hi hr hh ht Z₀ χ u hz hs
    K S _ F _ ι ν div hn hd hp r d o ρ R hρ hP hg hJ W D₀ hw hl D δ hδ
    k _ _ v₀ deg ι₀ hdeg h0 hι hsub hL hLC hC
  obtain ⟨m, coord, inj, w, B, b, hB, hb, growth, cmp⟩ :=
    BridgeV1AdelicFlagHeightAndGrowth G V P C Γ τ ℓ N h hc hi hr hh ht Z₀ χ u hz hs
      K S F ι ν div hn hd hp r d o ρ R hρ hP hg hJ W D₀ hw hl D δ hδ
  obtain ⟨_, T, hT⟩ :=
    BridgeV1FunctionFieldChamberConvergence G V P C L Γ τ ℓ N O e pt h K k S div v₀ deg ι₀
      hdeg h0 hp hι hsub hc hL hLC hC D δ m coord hδ inj w B b hB hb growth cmp
  obtain ⟨ho, he, ev, hev, hsum⟩ := hT (T+1) (lt_add_one T)

  exact ⟨_, ho, he, fun x j => (x.property j).1, ev, hev,
    fun x f hf a => (hsum x f hf.1 hf.2 a).2⟩
#print axioms flagToSummability
theorem separatedSummability : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      ∀ (D : Type) (δ : D → ↥Γ),
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) →

      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      ℓ ≠ 0 → (∀ v : V, v ≠ 0 → Submodule.span ℂ (Set.range (fun p => τ p v)) = ⊤) →
      ∀ (Y Z : Type) [AddCommGroup Y] [Module ℂ Y] (ct : (G → ℂ) →ₗ[ℂ] Y)
        (φ : Ω → (G → V) → Y) (T : Z → Module.End ℂ Y)
        (b : ℕ) (mu : Ω → Z → ℂ) (nu : Ω → Fin b → Z → ℂ),
      (∀ x f, sectionAt x f → φ x f = 0 → ∀ g, ℓ (f g) = 0) →
      (∀ x f, sectionAt x f → ∀ a, T a (φ x f) = mu x a • φ x f) →
      (∀ x f, sectionAt x f → ∀ a : Fin b → Z,
        (List.ofFn (fun i => (a i, nu x i (a i)))).foldl
          (fun y p => T p.1 y - p.2 • y)
          (ct (fun g => ∑' i, ℓ (f ((δ i).val * g))) - φ x f) = 0) →
      (∀ i, ∃ (a : Z) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) →
      ∃ U : Set (Fin N → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
        ∃ ev' : U → O →ₐ[ℂ] ℂ,
        let sec := fun (x : U) (f : G → V) =>
          (∀ p : ↥P, ∀ a, f (p.val * a) = (ev' x (mon p) / pt (mon p)) • τ p (f a)) ∧
          ∀ a, ∀ k ∈ L, f (a*k) = f a
        (∀ x f, sec x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) ∧
        (∀ x f, sec x f → (∀ a, HasSum (fun i => ℓ (f ((δ i).val * a))) 0) → f = 0) ∧
        (∀ (x : U) (j : Fin N), x.val j ≠ 0) ∧
        (∀ (x : U) (v : Fin N → ℤ) (a : ℂ),
          ev' x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j)) := by
  classical
  intro G V _ _ _ _ _ _ P L Γ τ ℓ N Ω O _ _ _ e ev pt h mon sectionAt D δ hsum
    ho hn h0 hev hℓ hir Y Z _ _ ct φ T b mu nu hdet hmu hnu hexp
  choose a m n c k hmn hmk using hexp
  obtain ⟨x0,hx0,_,hx1,_⟩ := DanusChamberRegularPoint N Ω (Fin b)
    (Finsupp.single 0 1) m n c k ho hn (fun x hx j => h0 ⟨x,hx⟩ j)
    (Finsupp.single_ne_zero.2 one_ne_zero) hmn
  let U := {x | x ∈ Ω ∧ ∀ i, (c i : ℂ) * ∏ j, x j ^ m i j ≠ (k i : ℂ) * ∏ j, x j ^ n i j}
  let j : U → Ω := fun x => ⟨x.val,x.property.1⟩
  refine ⟨U, tt_open Ω ho (fun x hx l => h0 ⟨x,hx⟩ l) m n _ _, ⟨x0,hx0,hx1⟩, fun _ hx => hx.1,
    fun x => ev (j x), fun x => hsum (j x), ?_, fun x => h0 (j x), fun x => hev (j x)⟩
  intro x f hf hz
  have hs : sectionAt (j x) f := hf
  have hvan : (fun g => ∑' i, ℓ (f ((δ i).val * g))) = 0 :=
    funext fun g => (hz g).tsum_eq
  have hkill := hnu (j x) f hs a
  rw [hvan, map_zero, zero_sub] at hkill
  have hneg := tt_eig T (mu (j x))
    (List.ofFn (fun l : Fin b => (a l, nu (j x) l (a l)))) (by
      intro p hp
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      change mu (j x) (a i) ≠ nu (j x) i (a i)
      rw [(hmk i (j x)).1, (hmk i (j x)).2, hev, hev]
      exact x.property.2 i) (-φ (j x) f) (fun z => by
        rw [map_neg, hmu _ _ hs, smul_neg]) hkill
  have hz' := hdet _ _ hs (neg_eq_zero.1 hneg)
  have hmon (p : ↥P) (χ : O →ₐ[ℂ] ℂ) : χ (mon p) ≠ 0 := by
    have hm : χ (mon p) * χ (mon p⁻¹) = 1 := by
      simp [mon, ← map_mul, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
    exact left_ne_zero_of_mul_eq_one hm
  funext g
  change f g = 0
  by_contra hfg
  have hker : Submodule.span ℂ (Set.range (fun p => τ p (f g))) ≤ LinearMap.ker ℓ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    have hv := hz' (p.val * g)
    rw [hs.1, map_smul, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (div_ne_zero (hmon p _) (hmon p _))
  rw [hir _ hfg, top_le_iff, LinearMap.ker_eq_top] at hker
  exact hℓ hker
#print axioms separatedSummability
end V1Assembly
