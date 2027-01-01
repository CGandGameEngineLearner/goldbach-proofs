import Conjectures.LanglandsBridges.Assembly.ConstantTermLaw
import Conjectures.LanglandsBridges.Assembly.SmallerLevel
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000
def ExponentRealization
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
      (∀ i : U, ConstantTermLaw A Γ J (G i.val) (fun h => n ⟨i,h⟩)
        (fun h j => loc i.val (p i h j)) Inv.inv f (fun h => c ⟨i,h⟩)) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) ∧
        let ns := fun h => n ⟨lift i,h⟩
        let gs := fun h j => loc i.val (p (lift i) h j)
        GeometricLevel A Γ (L ⊓ J) (G i.val) ns gs Inv.inv ∧
        ∀ y ∈ orbit, (∀ k ∈ L, σ k y = y) →
          ConstantTermLaw A Γ (L ⊓ J) (G i.val) ns gs Inv.inv y (fun h => c ⟨lift i,h⟩)) ∧
      (∀ y ∈ orbit, ∃ L : Subgroup A, L ≤ J ∧ IsOpen (L : Set A) ∧ IsCompact (L : Set A) ∧
        (∀ k ∈ L, σ k y = y) ∧
        ∃ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) ∧
        let ns := fun h => n ⟨lift i,h⟩
        let gs := fun h j => loc i.val (p (lift i) h j)
        GeometricLevel A Γ L (G i.val) ns gs Inv.inv ∧
        ConstantTermLaw A Γ L (G i.val) ns gs Inv.inv y (fun h => c ⟨lift i,h⟩)) ∧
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

theorem exponentRealize
    (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X)
    (Dsrc Hdual Lw : Type) [Group Dsrc] [Group Hdual] [Group Lw] (Rmap : WeilMap Dsrc Hdual Lw)
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (places : ∀ i : U, UnramifiedChart Rmap (G i.val) (Λ i) (Ω i)) (cl : U → Dsrc)
    (matchSrc : ∀ i, ∀ w : Lw, (places i).fr⁻¹ * w ∈ (places i).inertia →
      Twisted (Rmap.α w) (places i).chart.source (cl i))
    : ExponentRealization X G K U Dsrc Hdual Lw Rmap Λ Ω places cl := by
  classical
  unfold ExponentRealization
  intro A loc U₀ hU incl hK lift I Γ _ σ part n p chart c g w rev pts δ bad anti V₀ _ _ P τ v hv lc inside cover levi
  obtain ⟨J,hJ,hjc,hJK,hKJ,prodK,fixJ,allJ,rest⟩ :=
    canonicalRealize X G K U Dsrc Hdual Lw Rmap Λ Ω places U₀ hU incl hK Γ
      bad anti V₀ P τ v hv lc inside cover levi
  refine ⟨J,hJ,hjc,hJK,hKJ,prodK,fixJ,allJ,?_⟩
  intro fixed op C ℓ N O _ _ _ iso pt h compact sub closed decomp trivialH rat adm
    D rep hloc hτ Z₀ χ u hz bounds F₀ S _ F _ ι ν div hv₀ hd prod r d₀ o ρ R
    compat stab denom uniform W D₀ left weights k _ _ v₀ deg ι₀ pos order
    hn hir sep B cyc geom
  let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
  have hσ : ∀ a f x, σ a f x = f (x*a) := fun _ _ _ => rfl
  have reps := fun i h => (part i h).reps
  have hdata := fun (L : Subgroup A) (hl : L ≤ J) (ho : IsOpen (L : Set A)) (i : U₀)
      (hh : ∀ k ∈ K i.val, loc i.val k ∈ L) =>
    smoothLevel Γ L ho _ _ _ _ (geom L hl ho i hh)
  have small :
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) →
        ∃ (_ : Module (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ))
          (_ : IsScalarTower ℂ (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ)),
          Module.Finite (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ) ∧
          ∀ h a, (MvPolynomial.X h : MvPolynomial (G i.val) ℂ) • δ L a =
            ∑ j, δ L (a * loc i.val (p (lift i) h j))) := by
    intro L' hsub hlo i hfull
    let u : G i.val → ↥({i.val} : Set X) := fun _ => ⟨i.val,rfl⟩
    have ha : ∀ j : ↥({i.val} : Set X), ∃ ι : G j.val → G j.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K j.val) (K j.val) := by
      rintro ⟨j,hj'⟩
      change j = i.val at hj'
      subst j
      exact anti (lift i)
    have hclosedL : IsClosed (L' : Set A) := Subgroup.isClosed_of_isOpen L' hlo
    obtain ⟨_, _, _, _, m, st, μ, hmass, _, hμ, _⟩ :=
      BridgeV1AdelicCosetModuleAndInverseConvolution X (G i.val) G K {i.val} hK Γ L' σ
        (hjc.of_isClosed_subset hclosedL (show (L' : Set A) ⊆ J from hsub))
        (by intro x hx j hj'; obtain rfl : j = i.val := hj'; exact hJK x (hsub hx) _)
        (by intro j hj'; obtain rfl : j = i.val := hj'; exact hfull)
        hσ ha u (fun x => x) (fun x => n ⟨lift i,x⟩) (p (lift i)) Inv.inv (reps (lift i))
        (fun x => map_inv (loc i.val) x)
    refine ⟨m, st, ?_, hmass⟩
    exact (finiteFromData A Γ L' σ B (G i.val) (G i.val) (fun h => n ⟨lift i,h⟩)
      (fun h j => loc i.val (p (lift i) h j)) id Inv.inv
      (hdata L' hsub hlo i hfull) hlo hσ hmass).1
  have hadmissible := BridgeV1RestrictedProductCyclicAdmissibility X I G K U₀ hU hK Γ J σ n g w c hJ hjc
    (fun x hx i _ => hJK x hx i) (fun i hi => hKJ i (incl hi)) hσ
    (fun i h => ⟨lift i,h⟩) (fun i => p (lift i))
    (fun i h => ⟨(reps (lift i) h).1, (reps (lift i) h).2, fun _ => ⟨rfl, rfl⟩⟩)
    small

  obtain ⟨m,tower,fin,law,ann,f,nz,hf,mem,eig,orbit,Y,add,smul,π,q,z,sur,eq,im,ne,smooth,irr,
    fix,pr,localfix,eigen,sat,ad⟩ :=
    rest C ℓ N O iso pt h compact sub closed decomp trivialH rat adm
      hloc hτ Z₀ χ u hz bounds F₀ S F ι ν div hv₀ hd prod r d₀ o ρ R compat stab denom uniform
      W D₀ left weights k v₀ deg ι₀ pos order hn hir sep B (smoothAction Γ) hdata
  refine ⟨m,tower,fin,law,ann,f,nz,hf,mem,eig,orbit,?_,?_,?_,?_,?_,Y,add,smul,π,q,z,sur,eq,im,ne,smooth,
    irr,fix,pr,localfix,eigen,?_,ad⟩
  · intro i
    exact constantTermLaw Γ J hJ _ _ _ _ f _ hf (fun j => eig ⟨i,j⟩)
  · intro L ho hc
    obtain ⟨i,_,_,full,_⟩ := hadmissible.2.1 L ho hc
    refine ⟨i,full,geom (L ⊓ J) inf_le_right (ho.inter hJ) i
      (fun k hk => ⟨full k hk,hKJ _ (incl i.property) k hk⟩),?_⟩
    intro y hy fixL
    have he := hadmissible.1 i f ⟨hf.1,hf.2,by simpa only [w,one_smul,op] using eig⟩ y hy
      (fun k hk => fixL _ (full k hk))
    exact constantTermLaw Γ (L ⊓ J) (ho.inter hJ) _ _ _ _ y _
      ⟨(show y ∈ smoothQuotient Γ from orbit hy).1,fun k hk => fixL k hk.1⟩ he
  · intro y hy
    obtain ⟨L,le,ho,hc,fixL⟩ := smallerLevel (Γ:=Γ) J hJ hjc y (orbit hy)
    obtain ⟨i,_,_,full,_⟩ := hadmissible.2.1 L ho hc
    have he := hadmissible.1 i f ⟨hf.1,hf.2,by simpa only [w,one_smul,op] using eig⟩ y hy
      (fun k hk => fixL _ (full k hk))
    exact ⟨L,le,ho,hc,fixL,i,full,geom L le ho i full,
      constantTermLaw Γ L ho _ _ _ _ y _ ⟨(show y ∈ smoothQuotient Γ from orbit hy).1,fixL⟩ he⟩
  · intro Aut stable i data
    have ha := (finiteFromData A Γ J σ Aut (G i.val) I n g
      (fun h => ⟨i,h⟩) Inv.inv data hJ hσ law).2
    have belongs : f ∈ Aut := by
      apply ha f hf
      refine ⟨Submodule.span ℂ {f},inferInstance,Submodule.subset_span (by simp),?_⟩
      intro j y hy
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
      have h : (∑ l, σ (g j l) (t • f)) = t • (c j • f) := by
        simp only [map_smul, ← Finset.smul_sum]
        exact congrArg (fun z => t • z) (eig j)
      change (∑ l, σ (g j l) (t • f)) ∈ Submodule.span ℂ {f}
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    refine ⟨belongs,Submodule.span_le.mpr ?_⟩
    rintro _ ⟨a,rfl⟩
    exact stable f belongs a
  · exact hadmissible.2.2 f ⟨hf.1,hf.2,by simpa only [w,one_smul,op] using eig⟩
  · intro i
    obtain ⟨hs,he,ht⟩ := sat i
    exact ⟨hs,he,fun t ht' a ha => ⟨ht t ht' a ha _ (matchSrc i a ha),ht t ht' a ha⟩⟩
#print axioms exponentRealize
end V1Assembly
