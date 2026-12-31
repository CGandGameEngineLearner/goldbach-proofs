import Conjectures.LanglandsBridges.Assembly.SatakeTransfer
import Conjectures.LanglandsBridges.BridgeV1HyperspecialLevelAndParabolicTransfer
namespace V1Assembly
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500
theorem goodLevelTransfer : (by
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
        (n : I → ℕ) (p : ∀ (i : U) (h : G i.val), Fin (n ⟨i,h⟩) → G i.val) (c : I → ℂ),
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
      (∀ i : U, LocalSatakeInput (G i.val) V₀ (P.comap (loc i.val)) (K i.val) v
        (fun x => τ ⟨loc i.val x.val,x.property⟩ v) (fun h => c ⟨i,h⟩)) →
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
        (∀ K : Subgroup A, IsOpen (K : Set A) → IsCompact (K : Set A) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))

) := by
  classical
  intro X G _ _ _ _ K U A loc U₀ hU₀ incl hK lift I Γ _ σ n p c g w rev pts δ hU hσ anti reps
    V₀ _ _ Q τ v hv hlc hproj hlocal hsat
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hlc.isOpen_fiber v)
  have hO' : ∀ p : Q, p.val ∈ O ↔ τ p v = v := fun p => by
    change p ∈ Subtype.val ⁻¹' O ↔ _
    rw [hOe]; rfl
  have h1O : (1 : A) ∈ O := (hO' 1).2 (by rw [map_one]; rfl)
  obtain ⟨F, L, hL1, hL2, hL3, hL4⟩ := pt_level G K U (fun i => (hK i).1) hU O hO h1O
  let J : Subgroup A :=
    { carrier := {a | ∀ i, a i ∈ L i}
      mul_mem' := fun {a b} ha hb i => (L i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (L i).one_mem
      inv_mem' := fun {a} ha i => (L i).inv_mem (ha i) }
  have hJ : ∀ a : A, a ∈ J ↔ ∀ i, a i ∈ L i := fun a => Iff.rfl
  have hle : ∀ (i : X) (x : G i) (i' : X), loc i x i' = Pi.mulSingle i x i' := fun _ _ _ => rfl
  have hlJ : ∀ (i : X) (x : G i), i ∈ U → (loc i x ∈ J ↔ x ∈ K i) := by
    intro i x hi
    rw [hJ]
    constructor
    · intro h
      have h1 := h i
      rw [hle, Pi.mulSingle_eq_same, hL2 i hi] at h1
      exact h1
    · intro h i'
      rw [hle]
      by_cases h' : i' = i
      · subst h'; rw [Pi.mulSingle_eq_same, hL2 _ hi]; exact h
      · rw [Pi.mulSingle_eq_of_ne h']; exact (L i').one_mem
  have hfixl : ∀ (i : U) (x : G i.val) (hx : loc i.val x ∈ Q), x ∈ K i.val →
      τ ⟨loc i.val x,hx⟩ v = v := by
    intro i x hx hk
    obtain ⟨M,Λ,_,_,D,N,q,s,d,b,dG,dM,z,π,hqs,hq,hs,hu,hd,hi,hlev,hF,hc⟩ := hsat i
    let y : ↥(Q.comap (loc i.val)) := ⟨x,hx⟩
    obtain ⟨_,h2,h3⟩ := hs _ (hq y hk)
    exact (hF y).trans (by rw [h2,h3,Units.val_one,one_smul])
  have hfix : ∀ S : Finset X, (∀ i ∈ S, i ∈ U) → ∀ a : Q, a.val ∈ J →
      (∀ i ∈ F, i ∈ U → i ∉ S → a.val i = 1) → τ a v = v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ a ha h
      exact (hO' a).1 (hL4 a.val ha fun i hi hiU => h i hi hiU (Finset.notMem_empty i))
    | insert i S hiS ih =>
      intro hS a ha h
      have hiU := hS i (Finset.mem_insert_self _ _)
      have haP := hproj a i hiU
      have haK : a.val i ∈ K i := (hL1 i).1 (ha i)
      let b : Q := ⟨loc i (a.val i), haP⟩
      have hb : τ b v = v := hfixl ⟨i, hiU⟩ (a.val i) haP haK
      have hab : τ (a * b⁻¹) v = v := by
        refine ih (fun i hi => hS i (Finset.mem_insert_of_mem hi)) _
          (J.mul_mem ha (J.inv_mem ((hlJ i _ hiU).2 haK))) fun i' hi' hU' hS' => ?_
        change a.val i' * (loc i (a.val i) i')⁻¹ = 1
        rw [hle]
        by_cases h' : i' = i
        · subst h'; rw [Pi.mulSingle_eq_same, mul_inv_cancel]
        · rw [Pi.mulSingle_eq_of_ne h', inv_one, mul_one]
          exact h i' hi' hU' fun h2 => (Finset.mem_insert.1 h2).elim h' hS'
      have e : a = (a * b⁻¹) * b := (inv_mul_cancel_right a b).symm
      rw [e, map_mul]
      change τ (a * b⁻¹) (τ b v) = v
      rw [hb, hab]
  have hfixJ : ∀ p : Q, p.val ∈ J → τ p v = v := fun p hp =>
    hfix (F.filter fun i => i ∈ U) (fun i hi => (Finset.mem_filter.1 hi).2) p hp
      fun i hi hiU h => absurd (Finset.mem_filter.2 ⟨hi, hiU⟩) h
  obtain ⟨ho,hc⟩ := pt_top G K L hK hL1 hL3
  have hJK : ∀ a ∈ J, ∀ i, a i ∈ K i := fun a ha i => (hL1 i).1 (ha i)
  have hKJ : ∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J := fun i hi k => (hlJ i k hi).2
  have hprodK : ∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → a ∈ J := by
    intro a hon hoff i
    by_cases hi : i ∈ U
    · rw [hL2 i hi]; exact hon i hi
    · rw [hoff i hi]; exact (L i).one_mem
  refine ⟨J,ho,hc,hJK,hKJ,hprodK,hfixJ,?_,?_⟩
  · intro hall a
    exact ⟨hJK a,fun ha i => by rw [hL2 i (hall.symm ▸ Set.mem_univ i)]; exact ha i⟩
  · intro fixed op C ℓ N O _ _ _ e pt h hC hJC hclosed hiw htr hrat had D rep hrepD
      hh ht Z₀ χ u hz hs F₀ S _ E _ ι ν div hn hd hprod r d o ρ R hρ hP hg hop W D₀ hw hl
      k _ _ v₀ deg ι₀ hdeg h0 hι hsub hℓ hir hsep B cyc hsmooth hdata
    obtain ⟨m,st,hfin,law,hann,f,nz,hf,mem,eig,sub,Y,add,smul,π,q,z,sur,eq,im,ne,smooth,irr,fix,localfix,eigen,adm⟩ :=
      satakeAdelicTransfer X G K U U₀ hU₀ incl hK Γ J σ n p c ho hc
        (fun a ha i _ => hJK a ha i) hKJ hσ anti reps V₀ Q τ v hv hfixJ hlocal hsat
        C ℓ N O e pt h hC hJC hclosed hiw htr hrat had D rep hrepD hh ht Z₀ χ u hz hs
        F₀ S E ι ν div hn hd hprod r d o ρ R hρ hP hg hop W D₀ hw hl k v₀ deg ι₀
        hdeg h0 hι hsub hℓ hir hsep B hsmooth hdata
    exact ⟨m,st,hfin,law,hann,f,nz,hf,mem,eig,sub,Y,add,smul,π,q,z,sur,eq,im,ne,smooth,irr,fix,
      fun a ha hb => fix a (hprodK a ha hb),localfix,eigen,adm⟩
#print axioms goodLevelTransfer
end V1Assembly
