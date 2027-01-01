import Conjectures.LanglandsBridges.Assembly.AllFixed
import Conjectures.LanglandsBridges.Assembly.GoodLevel
import Conjectures.LanglandsBridges.Assembly.Detect
namespace V1Assembly
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500
theorem orbitTransfer : (by
  classical
  exact
    ∀ (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      ∀ U₀ : Set X, U₀.Infinite → ∀ incl : U₀ ⊆ U,
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →

      let lift := fun i : U₀ => (⟨i.val, incl i.property⟩ : U)
      let I := Σ i : U, G i.val
      ∀ (Γ : Subgroup A) [DiscreteTopology (↥Γ)] (σ : Representation ℂ A (A → ℂ))
        (n : I → ℕ) (p : ∀ (i : U) (h : G i.val), Fin (n ⟨i,h⟩) → G i.val),
      ∀ (Dsrc Hdual : Type) [Group Dsrc] [Group Hdual] (Fdual : Dsrc →* Hdual)
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (chart : ∀ i : U, SatakeChart (G i.val) (Λ i) (Ω i) Dsrc Hdual Fdual),
      let c := fun t : I => (chart t.1).eval t.2 (chart t.1).z
      let g := fun (t : I) (j : Fin (n t)) => loc t.1.val (p t.1 t.2 j)
      let _w := fun (t : I) (_ : Fin (n t)) => (1 : ℂ)
      let _rev := fun t : I => (⟨t.1,t.2⁻¹⟩ : I)
      let pts := fun L : Subgroup A => DoubleCoset.Quotient (Γ : Set A) (L : Set A)
      let δ := fun (L : Subgroup A) (a : A) => Finsupp.single (DoubleCoset.mk Γ L a) (1 : ℂ)
      (∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
        ∃ D : Subgroup (G i), IsOpen (D : Set (G i)) ∧ (D : Set (G i)) ⊆ O) →
      (∀ a f x, σ a f x = f (x*a)) →

      (∀ i : U, ∃ ι : G i.val → G i.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K i.val) (K i.val)) →
      (∀ i h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i.val) (K i.val))
          (∃ j, (p i h j)⁻¹*x ∈ K i.val)) ∧
        (∀ j k, (p i h j)⁻¹*p i h k ∈ K i.val → j = k)) →
      ∀ (V₀ : Type) [AddCommGroup V₀] [Module ℂ V₀] (P : Subgroup A)
        (τ : Representation ℂ (↥P) V₀) (v : V₀),
      v ≠ 0 → IsLocallyConstant (fun p => τ p v) →
      (∀ a : ↥P, ∀ i ∈ U, loc i (a.val i) ∈ P) →

      (∀ (i : U) (x : G i.val), ∃ y : G i.val, loc i.val y ∈ P ∧ y⁻¹*x ∈ K i.val) →
      (∀ i : U, (chart i).LeviData (P.comap (loc i.val)) (K i.val) v
        (fun x => τ ⟨loc i.val x.val,x.property⟩ v)) →
      ∃ J : Subgroup A, IsOpen (J : Set A) ∧ IsCompact (J : Set A) ∧
      (∀ a ∈ J, ∀ i, a i ∈ K i) ∧
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) ∧
      (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → a ∈ J) ∧
      (∀ p : ↥P, p.val ∈ J → τ p v = v) ∧
      (U = Set.univ → ∀ a : A, Iff (a ∈ J) (∀ i, a i ∈ K i)) ∧
      let fixed := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : A → ℂ) => ∑ l, σ (g i l) f
      ∀ (C : Subgroup A) (ℓ : V₀ →ₗ[ℂ] ℂ) (N : ℕ) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      IsCompact (C : Set A) → J ≤ C → IsClosed (P : Set A) →
      (∀ a : A, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V₀, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      ∀ (D : Type) (rep : D → ↥Γ),
      (∀ γ : ↥Γ, ∃! i, γ.val * (rep i).val⁻¹ ∈ P) →
      (∀ j, IsLocallyConstant (fun p : ↥P => Multiplicative.toAdd (h p) j)) →
      (∀ v, IsLocallyConstant (fun p : ↥P => τ p v)) →
      ∀ (Z₀ : Subgroup (↥P)) (χ : ↥Z₀ →* ℂˣ) (u : Fin N → ℝ),
      (∀ z : ↥Z₀, (∀ v, τ z.val v = (χ z : ℂ) • v) ∧
        ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * (Multiplicative.toAdd (h z.val) j : ℝ))) →
      (∀ v : V₀, ∃ bounds : Set (↥P), IsCompact bounds ∧ ∀ p : ↥P, ℓ (τ p v) ≠ 0 →
        ∃ (q : ↥P) (z : ↥Z₀) (a : ↥P), q.val ∈ Γ ∧ a ∈ bounds ∧ p = q*z.val*a) →
      ∀ (F₀ S : Type) [Field F₀] (F : S → Type) [∀ s, Field (F s)]
        (ι : ∀ s, F₀ →+* F s) (ν : ∀ s, F s → ℤ) (div : F₀ → S →₀ ℤ),
      (∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y)) →
      (∀ x s, div x s = ν s (ι s x)) → (∀ x, (div x).sum (fun _ z => z) = 0) →
      ∀ (r d : ℕ) (o : Fin d)
        (ρ : Fin r → ↥Γ →* Matrix (Fin d) (Fin d) F₀)
        (R : ∀ s, Fin r → A →* Matrix (Fin d) (Fin d) (F s)),
      (∀ s j γ a b, R s j γ.val a b = ι s (ρ j γ a b)) →
      (∀ γ : ↥Γ, Iff (γ.val ∈ P) (∀ j i, i ≠ o → ρ j γ o i = 0)) →
      (∀ g : A, ∃ bounds : S →₀ ℕ, ∀ s j a b, -(bounds s : ℤ) ≤ ν s (R s j g a b)) →
      (∃ J : Subgroup A, IsOpen (J : Set A) ∧
        ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) →
      ∀ (W : Matrix (Fin r) (Fin N) ℝ) (D₀ : Matrix (Fin N) (Fin r) ℝ),
      D₀ * W = 1 →
      (∀ (p : ↥P) (j : Fin r), (∀ s i, i ≠ o → R s j p.val o i = 0) ∧
        (∀ s, R s j p.val o o ≠ 0) ∧
        ∃ l : S →₀ ℤ, (∀ s, l s = ν s (R s j p.val o o)) ∧
          (l.sum (fun _ z => z) : ℝ) = ∑ i, W j i * (Multiplicative.toAdd (h p) i : ℝ)) →
      ∀ (k : Type) [Field k] [Fintype k] (v₀ : S) (deg : ℕ) (ι₀ : F₀ →+* HahnSeries ℤ k),
      0 < deg → div 0 = 0 →
      (∀ x, div x v₀ = (deg : ℤ) * (ι₀ x).order) →
      (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
      ℓ ≠ 0 → (∀ v : V₀, v ≠ 0 → Submodule.span ℂ (Set.range (fun p => τ p v)) = ⊤) →
      (∀ (Ω : Set (Fin N → ℂ)) (ev : Ω → O →ₐ[ℂ] ℂ),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : A → V₀) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ J, f (a*k) = f a
      (∀ x f, sectionAt x f → ∀ a : A, Summable (fun i => ℓ (f ((rep i).val * a)))) →

      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      ∃ (Y Z : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (ct : (A → ℂ) →ₗ[ℂ] Y)
        (φ : Ω → (A → V₀) → Y) (T : Z → Module.End ℂ Y)
        (b : ℕ) (mu : Ω → Z → ℂ) (nu : Ω → Fin b → Z → ℂ),
      (∀ x f, sectionAt x f → φ x f = 0 → ∀ g, ℓ (f g) = 0) ∧
      (∀ x f, sectionAt x f → ∀ a, T a (φ x f) = mu x a • φ x f) ∧
      (∀ x f, sectionAt x f → ∀ a : Fin b → Z,
        (List.ofFn (fun i => (a i, nu x i (a i)))).foldl
          (fun y p => T p.1 y - p.2 • y)
          (ct (fun g => ∑' i, ℓ (f ((rep i).val * g))) - φ x f) = 0) ∧
      (∀ i, ∃ (a : Z) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ))))) →
      ∀ B : Submodule ℂ (A → ℂ),
      let cyc := fun f : A → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ IsLocallyConstant (fun a => σ a f)) →
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) →
        IntegralInput A Γ L σ B (G i.val) (fun h => n ⟨lift i,h⟩)
          (fun h j => loc i.val (p (lift i) h j)) Inv.inv) →
      ∃ (_ : Module (MvPolynomial I ℂ) (pts J →₀ ℂ))
        (_ : IsScalarTower ℂ (MvPolynomial I ℂ) (pts J →₀ ℂ)),
      Module.Finite (MvPolynomial I ℂ) (pts J →₀ ℂ) ∧
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ J a = ∑ l, δ J (a * g i l)) ∧
      (∀ p : MvPolynomial I ℂ, (∀ z : pts J →₀ ℂ, p • z = 0) → MvPolynomial.aeval c p = 0) ∧
      ∃ f : A → ℂ, f ≠ 0 ∧ fixed f ∧ f ∈ B ∧ (∀ i, op i f = c i • f) ∧
      let orbit := cyc f
      orbit ≤ B ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ A W) (q : orbit →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : orbit), y.val = σ a x.val → q y = π a (q x)) ∧
        (∃ x : orbit, x.val = f ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → π a v = v) ∧
        (∀ i : U, ∀ k ∈ K i.val, π (loc i.val k) v = v) ∧
        (∀ i, ∑ l, π (g i l) v = c i • v) ∧
        (∀ i : U,
          let T := chart i
          let sat := T.Spherical (K i.val) (fun u => π (loc i.val u))
          sat T.z ∧
          (∀ t, sat t ↔ ∃ w, ∀ m, t m = T.z (T.σ w m)) ∧
          ∀ t, sat t → ∀ s, Twisted T.frob T.source s →
            Twisted T.phi (T.torus t) (Fdual s * T.twist)) ∧
        (∀ K : Subgroup A, IsOpen (K : Set A) → IsCompact (K : Set A) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))

) := by
  classical
  intro X G _ _ _ _ K U A loc U₀ hU₀ incl hK lift I Γ _ σ n p Dsrc Hdual _ _ Fdual Λ Ω _ _ _ chart c g w rev pts δ hU hσ anti reps
    V₀ _ _ Q τ v hv hlc hproj hlocal hsat
  obtain ⟨J,ho,hc,hJK,hKJ,hprodK,hfixJ,hall,main⟩ :=
    goodLevelTransfer X G K U U₀ hU₀ incl hK Γ σ n p c hU hσ anti reps
      V₀ Q τ v hv hlc hproj hlocal (fun i => (chart i).leviInput (hsat i))
  refine ⟨J,ho,hc,hJK,hKJ,hprodK,hfixJ,hall,?_⟩
  intro fixed op C ℓ N O _ _ _ e pt h hC hJC hclosed hiw htr hrat had D rep hrepD
    hh ht Z₀ χ u hz hs F₀ S _ E _ ι ν div hn hd hprod r d o ρ R hρ hP hg hop W D₀ hw hl
    k _ _ v₀ deg ι₀ hdeg h0 hι hsub hℓ hir hsep B cyc hsmooth hdata
  obtain ⟨m,st,hfin,law,hann,f,nz,hf,mem,eig,sub,Y,add,smul,π,q,z,sur,eq,im,ne,smooth,irr,fix,prod,localfix,eigen,adm⟩ :=
    main C ℓ N O e pt h hC hJC hclosed hiw htr hrat had D rep hrepD hh ht Z₀ χ u hz hs
      F₀ S E ι ν div hn hd hprod r d o ρ R hρ hP hg hop W D₀ hw hl k v₀ deg ι₀
      hdeg h0 hι hsub hℓ hir hsep B hsmooth hdata
  refine ⟨m,st,hfin,law,hann,f,nz,hf,mem,eig,sub,Y,add,smul,π,q,z,sur,eq,im,ne,smooth,irr,fix,
    prod,localfix,eigen,?_,adm⟩
  let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
  intro i
  have sph : (chart i).Spherical (K i.val) (fun u => π (loc i.val u)) (chart i).z :=
    allFixedScalar G K i.val Y π z (fun h => n ⟨i,h⟩) (p i) (fun h => c ⟨i,h⟩)
      (hK i.val) smooth (irr z ne) (reps i) (localfix i) (fun h => eigen ⟨i,h⟩)
  exact ⟨sph,(chart i).identify (K i.val) (fun u => π (loc i.val u)) z ne
    (localfix i) (fun h => n ⟨i,h⟩) (p i) (reps i) sph⟩
#print axioms orbitTransfer
end V1Assembly
