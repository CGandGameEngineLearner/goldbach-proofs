import Conjectures.LanglandsBridges.Assembly.IwasawaRealization
import Conjectures.LanglandsBridges.Assembly.PlacePeriods
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000
def PlaceRealization
    (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X)
    (Dsrc Hdual Lw : Type) [Group Dsrc] [Group Hdual] [Group Lw] (Rmap : WeilMap Dsrc Hdual Lw)
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (places : ∀ i : U, UnramifiedChart Rmap (G i.val) (Λ i) (Ω i)) (cl : U → Dsrc) : Prop := by
  classical
  exact
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      ∀ U₀ : Set X, U₀.Infinite → ∀ incl : U₀ ⊆ U,
      ∀ hK : ∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i)),

      let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
      let lift := fun i : U₀ => (⟨i.val, incl i.property⟩ : U)
      let I := Σ i : U, G i.val
      ∀ (Γ : Subgroup A) [DiscreteTopology (↥Γ)],
      let σ := rightTranslate A
      let B := fun (i : U) (h : G i.val) => LiuAssembly.partition (K i.val) h
        (LiuAssembly.small _ (hK i.val).1 (hK i.val).2)
      let n := fun t : I => (B t.1 t.2).n
      let p := fun i h => (B i h).b
      let chart := fun i => (places i).chart
      let c := fun t : I => (chart t.1).eval t.2 (chart t.1).z
      let g := fun (t : I) (j : Fin (n t)) => loc t.1.val (p t.1 t.2 j)
      let _w := fun (t : I) (_ : Fin (n t)) => (1 : ℂ)
      let _rev := fun t : I => (⟨t.1,t.2⁻¹⟩ : I)
      let pts := fun L : Subgroup A => DoubleCoset.Quotient (Γ : Set A) (L : Set A)
      let δ := fun (L : Subgroup A) (a : A) => Finsupp.single (DoubleCoset.mk Γ L a) (1 : ℂ)
      (∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
        ∃ D : Subgroup (G i), IsOpen (D : Set (G i)) ∧ (D : Set (G i)) ⊆ O) →

      (∀ i : U, ∃ ι : G i.val → G i.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K i.val) (K i.val)) →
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
      let D := (rationalReps Γ P).choose
      let rep := (rationalReps Γ P).choose_spec.choose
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
      0 < deg →
      (∀ x, div x v₀ = (deg : ℤ) * (ι₀ x).order) →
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
      let B := smoothQuotient Γ
      let cyc := fun f : A → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) →
        GeometricLevel A Γ L (G i.val) (fun h => n ⟨lift i,h⟩)
          (fun h j => loc i.val (p (lift i) h j)) Inv.inv) →
      ∃ (_ : Module (MvPolynomial I ℂ) (pts J →₀ ℂ))
        (_ : IsScalarTower ℂ (MvPolynomial I ℂ) (pts J →₀ ℂ)),
      Module.Finite (MvPolynomial I ℂ) (pts J →₀ ℂ) ∧
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ J a = ∑ l, δ J (a * g i l)) ∧
      (∀ p : MvPolynomial I ℂ, (∀ z : pts J →₀ ℂ, p • z = 0) → MvPolynomial.aeval c p = 0) ∧
      ∃ f : A → ℂ, f ≠ 0 ∧ fixed f ∧ f ∈ B ∧ (∀ i, op i f = c i • f) ∧
      let orbit := cyc f
      orbit ≤ B ∧
      (∀ i : U, PlacePeriods Γ J (G i.val) (K i.val) (loc i.val) (fun h => n ⟨i,h⟩)
        (p i) (chart i).poly f (fun h => c ⟨i,h⟩)) ∧
      (∀ i : U, IwasawaPeriods Γ J (G i.val) (fun h => n ⟨i,h⟩)
        (fun h j => loc i.val (p i h j)) (chart i).poly f (fun h => c ⟨i,h⟩)) ∧
      (∀ i : U, KernelPeriods Γ J (G i.val) (fun h => n ⟨i,h⟩)
        (fun h j => loc i.val (p i h j)) (chart i).poly f (fun h => c ⟨i,h⟩)) ∧
      (∀ i : U, GraphPeriods Γ J (G i.val) (fun h => n ⟨i,h⟩)
        (fun h j => loc i.val (p i h j)) (chart i).poly f (fun h => c ⟨i,h⟩)) ∧
      (∀ i : U, LeviPeriodLaw Γ J (G i.val) (fun h => n ⟨i,h⟩)
        (fun h j => loc i.val (p i h j)) f (fun h => c ⟨i,h⟩)) ∧
      (∀ i : U, FullTermLaw A Γ J (G i.val) (fun h => n ⟨i,h⟩)
        (fun h j => loc i.val (p i h j)) Inv.inv f (fun h => c ⟨i,h⟩)) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) ∧
        let ns := fun h => n ⟨lift i,h⟩
        let gs := fun h j => loc i.val (p (lift i) h j)
        GeometricLevel A Γ (L ⊓ J) (G i.val) ns gs Inv.inv ∧
        ∀ y ∈ orbit, (∀ k ∈ L, σ k y = y) →
          FullTermLaw A Γ (L ⊓ J) (G i.val) ns gs Inv.inv y (fun h => c ⟨lift i,h⟩)) ∧
      (∀ y ∈ orbit, ∃ L : Subgroup A, L ≤ J ∧ IsOpen (L : Set A) ∧ IsCompact (L : Set A) ∧
        (∀ k ∈ L, σ k y = y) ∧
        ∃ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) ∧
        let ns := fun h => n ⟨lift i,h⟩
        let gs := fun h j => loc i.val (p (lift i) h j)
        GeometricLevel A Γ L (G i.val) ns gs Inv.inv ∧
        FullTermLaw A Γ L (G i.val) ns gs Inv.inv y (fun h => c ⟨lift i,h⟩)) ∧
      (∀ (Aut : Submodule ℂ (A → ℂ)), (∀ y ∈ Aut, ∀ a, σ a y ∈ Aut) →
        ∀ i : U, IntegralInput A Γ J σ Aut (G i.val) (fun h => n ⟨i,h⟩)
          (fun h j => loc i.val (p i h j)) Inv.inv → f ∈ Aut ∧ orbit ≤ Aut) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ D : Submodule ℂ (A → ℂ), FiniteDimensional ℂ D ∧
          ∀ y, Iff (y ∈ D) (y ∈ orbit ∧ ∀ k ∈ L, σ k y = y)) ∧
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
          ∀ t, sat t → ∀ u : Lw, (places i).fr⁻¹ * u ∈ (places i).inertia →
            Twisted (Rmap.β u) (T.torus t) (Rmap.r ⟨cl i,u⟩).left ∧
            ∀ s, Twisted (Rmap.α u) T.source s →
              Twisted (Rmap.β u) (T.torus t) (Rmap.r ⟨s,u⟩).left) ∧
        (∀ K : Subgroup A, IsOpen (K : Set A) → IsCompact (K : Set A) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))

theorem placeRealize
    (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X)
    (Dsrc Hdual Lw : Type) [Group Dsrc] [Group Hdual] [Group Lw] (Rmap : WeilMap Dsrc Hdual Lw)
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (places : ∀ i : U, UnramifiedChart Rmap (G i.val) (Λ i) (Ω i)) (cl : U → Dsrc)
    (matchSrc : ∀ i, ∀ w : Lw, (places i).fr⁻¹ * w ∈ (places i).inertia →
      Twisted (Rmap.α w) (places i).chart.source (cl i))
    : PlaceRealization X G K U Dsrc Hdual Lw Rmap Λ Ω places cl := by
  classical
  unfold PlaceRealization
  intro A loc U₀ hU incl hK openK lift I Γ _ σ part n p chart c g w rev pts δ bad anti V₀ _ _ P τ v hv lc inside cover levi
  obtain ⟨J,hJ,hjc,hJK,hKJ,prodK,fixJ,allJ,rest⟩ :=
    iwasawaRealize X G K U Dsrc Hdual Lw Rmap Λ Ω places cl matchSrc U₀ hU incl hK Γ
      bad anti V₀ P τ v hv lc inside cover levi
  refine ⟨J,hJ,hjc,hJK,hKJ,prodK,fixJ,allJ,?_⟩
  intro fixed op C ℓ N O _ _ _ iso pt h compact sub closed decomp trivialH rat adm
    D rep hloc hτ Z₀ χ u hz bounds F₀ S _ F _ ι ν div hv₀ hd prod r d₀ o ρ R
    compat stab denom uniform W D₀ left weights k _ _ v₀ deg ι₀ pos order
    hn hir sep B cyc geom
  obtain ⟨m,tower,fin,law,ann,f,nz,hf,mem,eig,orbit,iw,ker,period,tail⟩ :=
    rest C ℓ N O iso pt h compact sub closed decomp trivialH rat adm
      hloc hτ Z₀ χ u hz bounds F₀ S F ι ν div hv₀ hd prod r d₀ o ρ R compat stab denom uniform
      W D₀ left weights k v₀ deg ι₀ pos order hn hir sep geom
  have cosets := (BridgeV1AdelicCosetModuleAndInverseConvolution X I G K U hK Γ J σ hjc
    (fun a ha i _ => hJK a ha i) hKJ (fun _ _ _ => rfl) anti
    (fun t => t.1) (fun t => t.2) n (fun t => p t.1 t.2) rev
    (fun t => (part t.1 t.2).reps) (fun t => map_inv (loc t.1.val) t.2)).1
  refine ⟨m,tower,fin,law,ann,f,nz,hf,mem,eig,orbit,?_,iw,ker,period,tail⟩
  intro i
  let ev : A →* G i.val := { toFun := fun x => x i.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have atPlace (a : X) (x : G a) (j : X) : loc a x j = Pi.mulSingle a x j := rfl
  have split (x : G i.val) : ev (loc i.val x) = x := by
    change loc i.val x i.val = x
    rw [atPlace, Pi.mulSingle_eq_same]
  have comm (b : A) (hb : ev b = 1) (x : G i.val) : Commute b (loc i.val x) := by
    change b i.val = 1 at hb
    show b * loc i.val x = loc i.val x * b
    ext j
    change b j * loc i.val x j = loc i.val x j * b j
    by_cases hj : j = i.val
    · subst j
      rw [hb, one_mul, mul_one]
    · rw [atPlace, Pi.mulSingle_eq_of_ne hj, one_mul, mul_one]
  exact placePeriods Γ J (K i.val) (loc i.val) ev split comm (hKJ i.val i.property)
    (fun x hx => hJK x hx i.val) _ (p i) (chart i).poly f _ (period i)
    (fun j => (cosets ⟨i,j⟩).2.2)
#print axioms placeRealize
end V1Assembly
