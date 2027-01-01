import Conjectures.LanglandsBridges.Assembly.MassTransfer
import Conjectures.LanglandsBridges.Assembly.LevelInput
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500
theorem integralAdelicTransfer : (by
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
      ∀ (Γ J : Subgroup A) [DiscreteTopology (↥Γ)] (σ : Representation ℂ A (A → ℂ))
        (n : I → ℕ) (p : ∀ (i : U) (h : G i.val), Fin (n ⟨i,h⟩) → G i.val) (c : I → ℂ),
      let g := fun (t : I) (j : Fin (n t)) => loc t.1.val (p t.1 t.2 j)
      let w := fun (t : I) (_ : Fin (n t)) => (1 : ℂ)
      let rev := fun t : I => (⟨t.1,t.2⁻¹⟩ : I)
      let pts := fun L : Subgroup A => DoubleCoset.Quotient (Γ : Set A) (L : Set A)
      let δ := fun (L : Subgroup A) (a : A) => Finsupp.single (DoubleCoset.mk Γ L a) (1 : ℂ)
      IsOpen (J : Set A) → IsCompact (J : Set A) →
      (∀ a ∈ J, ∀ i ∈ U, a i ∈ K i) →
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) →
      (∀ a f x, σ a f x = f (x*a)) →

      (∀ i : U, ∃ ι : G i.val → G i.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K i.val) (K i.val)) →
      (∀ i h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i.val) (K i.val))
          (∃ j, (p i h j)⁻¹*x ∈ K i.val)) ∧
        (∀ j k, (p i h j)⁻¹*p i h k ∈ K i.val → j = k)) →
      let fixed := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : A → ℂ) => ∑ l, σ (g i l) f
      ∀ (V₀ : Type) [AddCommGroup V₀] [Module ℂ V₀] (P : Subgroup A)
        (τ : Representation ℂ (↥P) V₀) (v : V₀),
      v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →

      (∀ (i : U) (x : G i.val), ∃ y : G i.val, loc i.val y ∈ P ∧ y⁻¹*x ∈ K i.val) →
      (∀ i : I, ∃ r : Fin (n i) → ↥P, (∀ l, (r l).val⁻¹ * g i l ∈ J) ∧
        ∑ l, τ (r l) v = c i • v) →
      ∀ (C : Subgroup A) (ℓ : V₀ →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : A → V₀) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ J, f (a*k) = f a
      IsCompact (C : Set A) → J ≤ C → IsClosed (P : Set A) →
      (∀ a : A, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V₀, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      ∀ (D : Type) (rep : D → ↥Γ),
      (∀ γ : ↥Γ, ∃! i, γ.val * (rep i).val⁻¹ ∈ P) →
      (∀ x f, sectionAt x f → ∀ a : A, Summable (fun i => ℓ (f ((rep i).val * a)))) →

      (∃ Ω' : Set (Fin N → ℂ), IsOpen Ω' ∧ Ω'.Nonempty ∧ Ω' ⊆ Ω ∧
        ∀ x : Ω, x.val ∈ Ω' → ∀ f, sectionAt x f → (∀ a, HasSum (fun i => ℓ (f ((rep i).val * a))) 0) → f = 0) →
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →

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
        (∀ i : U, ∀ k ∈ K i.val, π (loc i.val k) v = v) ∧
        (∀ i, ∑ l, π (g i l) v = c i • v) ∧
        (∀ K : Subgroup A, IsOpen (K : Set A) → IsCompact (K : Set A) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))

) := by
  classical
  intro X G _ _ _ _ K U A loc U₀ hU incl hK lift I Γ J _ σ n p c g w rev pts δ hJ hjc hJK hKJ hσ anti reps fixed op
  let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
  let _ : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup (R := G) (B := K)
  obtain ⟨cosets, stable, commute, _, M, tower, μ₀, law, hwt, hrev, pair⟩ :=
    BridgeV1AdelicCosetModuleAndInverseConvolution X I G K U hK Γ J σ hjc hJK hKJ hσ anti
      (fun t => t.1) (fun t => t.2) n (fun t => p t.1 t.2) rev (fun t => reps t.1 t.2)
      (fun t => map_inv (loc t.1.val) t.2)
  intro V₀ _ _ P τ v hv hp hlocal hscalar C ℓ N Ω O _ _ _ e ev pt h mon sectionAt hC hJC hclosed hiw htr
    hrat had D rep hrepD hsum hzero ho hn hne hev B cyc hsmooth hdata
  let a : I → A := fun t => loc t.1.val t.2
  let H : I → Subgroup A := fun i => (loc i.1.val).range
  have hi : ∀ i, ∀ x ∈ H i, ∃ y : ↥P, ∃ j : ↥J, x = y.val * j.val := by
    rintro i _ ⟨x,rfl⟩
    obtain ⟨y,hy,hx⟩ := hlocal i.1 x
    refine ⟨⟨_,hy⟩,⟨_,hKJ _ i.1.property _ hx⟩,?_⟩
    change loc i.1.val x = loc i.1.val y * loc i.1.val (y⁻¹*x)
    rw [← map_mul, mul_inv_cancel_left]
  have hj : ∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i := by
    rintro i j _ _ ⟨x,rfl⟩
    refine ⟨j i.1.val * x * (j i.1.val)⁻¹, ?_⟩
    refine RestrictedProduct.ext _ _ fun k => ?_
    change Pi.mulSingle i.1.val _ k = j k * Pi.mulSingle i.1.val x k * (j k)⁻¹
    by_cases hk : k = i.1.val
    · subst k; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk, mul_one, mul_inv_cancel]
  have hg : ∀ i l, g i l ∈ H i := fun i l => ⟨p i.1 i.2 l,rfl⟩
  have hc : ∀ i, ∀ r : Fin (n i) → ↥P, (∀ l, (r l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (r l) v = c i • v := by
    intro i r hr
    obtain ⟨s,hs,he⟩ := hscalar i
    rw [← he]
    apply Finset.sum_congr rfl
    intro l _
    have hmul : ((r l)⁻¹ * s l).val ∈ J := by
      simpa [mul_assoc] using J.mul_mem (hr l) (J.inv_mem (hs l))
    have hact := congrArg (τ (r l)) (hp _ hmul)
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at hact
    exact (one_smul ℂ _).trans hact.symm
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
        (by intro x hx j hj'; obtain rfl : j = i.val := hj'; exact hJK x (hsub hx) _ (incl i.property))
        (by intro j hj'; obtain rfl : j = i.val := hj'; exact hfull)
        hσ ha u (fun x => x) (fun x => n ⟨lift i,x⟩) (p (lift i)) Inv.inv (reps (lift i))
        (fun x => map_inv (loc i.val) x)
    refine ⟨m, st, ?_, hmass⟩
    exact (finiteFromData A Γ L' σ B (G i.val) (G i.val) (fun h => n ⟨lift i,h⟩)
      (fun h j => loc i.val (p (lift i) h j)) id Inv.inv
      (hdata L' hsub hlo i hfull) hlo hσ hmass).1
  have hadmissible := BridgeV1RestrictedProductCyclicAdmissibility X I G K U₀ hU hK Γ J σ n g w c hJ hjc
    (fun x hx i hi => hJK x hx i (incl hi)) (fun i hi => hKJ i (incl hi)) hσ
    (fun i h => ⟨lift i,h⟩) (fun i => p (lift i))
    (fun i h => ⟨(reps (lift i) h).1, (reps (lift i) h).2, fun _ => ⟨rfl, rfl⟩⟩)
    small
  obtain ⟨x,hx⟩ := hU.nonempty
  let i : U₀ := ⟨x,hx⟩
  obtain ⟨hfinite,hauto⟩ := finiteFromData A Γ J σ B (G i.val) I n g
    (fun h => ⟨lift i,h⟩) Inv.inv
    (hdata J le_rfl hJ i (hKJ i.val (incl i.property))) hJ hσ law
  let _ := hfinite
  refine ⟨M,tower,hfinite,law,?_⟩
  obtain ⟨Ω',ho',hn',hsub',hinj⟩ := hzero
  let ι : Ω' → Ω := fun x => ⟨x.val,hsub' x.property⟩
  have trf := seriesToQuotient A V₀ I P J H τ v n g w c hJ hv hp hi hj hg
    (fun i j hj => by
      obtain ⟨s,hs⟩ := (cosets i).2.2 j hj
      exact ⟨s,fun l => ⟨rfl, hs l⟩⟩)
    hc a (fun _ _ => rfl) (fun i => ⟨(cosets i).1,(cosets i).2.1⟩)
    C Γ ℓ N Ω' O e (fun x => ev (ι x)) pt h hC hJC hclosed hiw htr hrat had D rep hrepD
    (fun x => hsum (ι x)) (fun x => hinj (ι x) x.property)
    (pts J) (DoubleCoset.mk Γ J) σ B (fun q => ⟨q.out, DoubleCoset.out_eq' q⟩)
    (by
        intro x y
        rw [DoubleCoset.eq]
        constructor
        · rintro ⟨γ,hγ,j,hj',he⟩
          exact ⟨⟨γ,hγ⟩,⟨j,hj'⟩,he⟩
        · rintro ⟨γ,j,he⟩
          exact ⟨γ.val,γ.property,j.val,j.property,he⟩) hσ (by simpa only [w,one_smul] using hauto) hsmooth (fun f _ hf he => hadmissible.2.2 f ⟨hf.1,hf.2,he⟩)
    (by simpa only [w,one_smul] using law) ho' hn' (fun x => hne (ι x)) (fun x => hev (ι x))
  obtain ⟨hann,f,nz,hf,mem,eig,sub,W,add,smul,π,q,z,sur,eq,im,ne,smooth,irr,fix,eigen,adm⟩ := trf
  refine ⟨hann,f,nz,hf,mem,?_,sub,W,add,smul,π,q,z,sur,eq,im,ne,smooth,irr,fix,
    fun i k hk => fix _ (hKJ i.val i.property k hk),?_,adm⟩
  · simpa only [w,one_smul,op] using eig
  · simpa only [w,one_smul] using eigen
#print axioms integralAdelicTransfer
end V1Assembly
