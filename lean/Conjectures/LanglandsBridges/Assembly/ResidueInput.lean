import Conjectures.LanglandsBridges.Assembly.SmoothJets
import Conjectures.LanglandsBridges.Assembly.AffineResidue
import Conjectures.LanglandsBridges.Assembly.FixedInput
open LiuSynthesis
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 2600000
def ResidueLaw : Prop := (by
  classical
  exact
    ∀ (k G : Type) [Field k] [IsAlgClosed k] [Group G]
      (n q : ℕ) (ρ : G →* (Matrix (Fin n) (Fin n) k)ˣ) (F : G →* G),
    let coord := fun (i j : Fin n) (x : G) => (ρ x).val i j
    let R := Algebra.adjoin k {f : G → k | ∃ i j, f = coord i j ∨ f = fun x => coord i j x⁻¹}
    let L := fun x => x * (F x)⁻¹
    1 < q →
    Function.Injective ρ →
    (∀ x i j, coord i j (F x) = (coord i j x)^q) →
    IsDomain ↥R →
    (∀ χ : (↥R) →ₐ[k] k, ∃ x : G, ∀ f : ↥R, χ f = f.val x) →
    (∃ P : (↥R) →ₐ[k] (↥R), (∀ f x, (P f).val x = f.val (L x)) ∧
      Function.Injective P ∧ Module.Finite (↥P.range) (↥R)) ∧
    (∀ b : G, ∃ x : G, x * (F x)⁻¹ = b) ∧
    (∀ x y : G, L x = L y ↔ F (x⁻¹*y) = x⁻¹*y))

def AffineResidueTower {M N : Type} [Group M] [Group N] (D : Subgroup M) (K : Subgroup N)
    (j : M →* N) (F : N →* N) : Prop :=
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k)
      (σ : K →* K) (q : ℕ) (G : ℕ → Type) (_ : ∀ n, Group (G n))
      (p : ∀ n, G (n+1) →* G n) (r : ∀ n, K →* G n) (φ : ∀ n, G n →* G n)
      (d : ℕ → ℕ) (e : ∀ n, (p n).ker ≃* Multiplicative (Fin (d n) → k)),
    Function.Injective j ∧
    (∀ y, F y = y ↔ ∃ x, j x = y) ∧
    (∀ x, x ∈ D ↔ j x ∈ K) ∧
    (∀ x : K, (σ x).val = F x.val) ∧
    1 < q ∧
    ArcChart k p r ∧
    (∀ n x, p n (φ (n+1) x) = φ n (p n x)) ∧
    (∀ n x, r n (σ x) = φ n (r n x)) ∧
    (∀ n (x y : (p n).ker), φ (n+1) x.val = y.val →
      ∀ i, (e n y).toAdd i = ((e n x).toAdd i)^q) ∧
    ∃ (m : ℕ) (ρ : G 0 →* (Matrix (Fin m) (Fin m) k)ˣ), Function.Injective ρ ∧
      (∀ x i j, (ρ (φ 0 x)).val i j = ((ρ x).val i j)^q) ∧ PrimeModel (matrixCoords ρ)

section
variable {k M V Z L : Type} [Field k] [Group M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module k Z] [AddCommGroup L] [Module k L]
  (ι : k ≃+* ℂ) (D : Subgroup M) (h : M → ℂ) (π : Representation ℂ M V)
  (E : Z →+ V) (u : Z) (A : Module.End k Z) (T S : Module.End k L)

def ResidueLeg : Prop :=
  ∃ (N : Type) (_ : Group N) (K : Subgroup N) (j₀ : M →* N) (φ : N →* N),
  AffineResidueTower D K j₀ φ ∧
  let fixed := {a : N ⧸ K | ∃ x : N, (x : N ⧸ K) = a ∧ (φ x : N ⧸ K) = a}
  ∃ (X H C : Type) (_ : AddCommGroup H) (_ : Module k H)
    (_ : AddCommGroup C) (_ : Module k C) (_ : FiniteDimensional k C)
    (ev : X → Module.Dual k L) (ev' : X → Module.Dual ℂ V)
    (j : Z →ₗ[k] L) (R : Finset ↥fixed) (shift : X → ↥fixed → X)
    (go : X → M → X) (n : ℕ) (cr : L →ₗ[k] H) (an : H →ₗ[k] L) (F : ℕ → Module.End k H)
    (U : ↥fixed → ℕ → Module.End k C) (P : ↥fixed → Module.End k C)
    (Q : ℕ → X → ↥fixed → H →ₗ[k] Module.End k C),
    let r := fun a : M ⧸ D => Quotient.out a
    Function.Injective (fun y => fun x => ev x y) ∧
    Function.Injective (fun y => fun x => ev' x y) ∧
    (∀ y, j (A y) = T (j y)) ∧
    (∀ x y, ev' x (E y) = ι (ev x (j y))) ∧
    (∀ m, h m ≠ 0 → ∀ a : ↥fixed, a.val = (j₀ m : N ⧸ K) → a ∈ R) ∧
    (∀ x m, ∀ a ∈ R, a.val = (j₀ m : N ⧸ K) → ev' x (π m (E u)) = ι (ev (shift x a) (j u))) ∧
    (∀ x y, ev x (T y) = ∑ᶠ a, ι.symm (h (r a)) * ev (go x (r a)) y) ∧
    (∀ x m, ∀ a ∈ R, a.val = (j₀ m : N ⧸ K) → ∀ y, ev (shift x a) y = ev (go x m) y) ∧
    (∀ y, S y = an (ordered F n (cr y))) ∧
    (∀ x, ∀ a ∈ R, ∀ y, Q 0 x a (cr y) = ev (shift x a) y • (1 : Module.End k C)) ∧
    (∀ i < n, ∀ x, ∀ a ∈ R, ∀ y, Q (i+1) x a (F i y) = U a i * Q i x a y) ∧
    (∀ x y, ev x (an y) = ∑ a ∈ R, LinearMap.trace k C (P a * Q n x a y)) ∧
    (∀ m, ∀ a ∈ R, a.val = (j₀ m : N ⧸ K) → ι (LinearMap.trace k C (P a * ordered (U a) n)) = h m)



theorem getFixedLeg (law : ResidueLaw) (data : ResidueLeg ι D h π E u A T S) :
    FixedLeg ι D h π E u A T S := by
  obtain ⟨N,gn,K,j,φ,tower,leg⟩ := data
  refine ⟨N,gn,K,j,φ,?_,leg⟩
  obtain ⟨k₀,field,closed,σ,q,G,gr,p,r,ψ,d,e,ij,fix,mem,sig,hq,arc,pp,rs,ker,
    m,ρ,inj,frob,aff⟩ := tower
  obtain ⟨sur,pr,lim⟩ := arcTower arc
  obtain ⟨dom,point⟩ := matrixPoints _ (primeModel_image _ aff)
  exact ⟨k₀,field,closed,σ,q,G,gr,p,r,ψ,d,e,ij,fix,mem,sig,hq,sur,pr,pp,rs,lim,ker,
    (law k₀ (G 0) m q ρ (ψ 0) hq inj frob dom point).2.1⟩
#print axioms getFixedLeg
end
variable {H W : Type} [Group H] [Group W] {α : W →* MulAut H}
  (B₀ : LeviPacket α) (w : W)
  (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
  (P K : Subgroup G) (v : V) (F : ↥P → V) (c : G → B₀.J → ℂ)

/-- Spherical Hecke operators on the inducing space are compared to excursion
operators on the full block, before any common character is selected. -/
def ResidueInput : Prop := by
  classical
  exact
    ∃ (M Λ : Type) (_ : Group M) (_ : AddCommGroup Λ) (D U : Subgroup M)
      (q : ↥P →* M) (s : M →* ↥P) (d : M →* ℂˣ)
      (b₀ : Multiplicative Λ →* M) (dG : Λ → ℂˣ) (δ : Multiplicative Λ →* ℂˣ) (z : B₀.J → Multiplicative Λ →* ℂˣ)
      (π : Representation ℂ M V),
      let b := fun l => b₀ (Multiplicative.ofAdd l)
      let dM := fun l => δ (Multiplicative.ofAdd l)
      let J := K.comap P.subtype
      let B := U.comap q
      let bi := fun {A : Type} [Group A] (H : Subgroup A) (h : A → ℂ) =>
        ∀ x, ∀ k ∈ H, h (k*x) = h x ∧ h (x*k) = h x
      let avg := fun {A : Type} [Group A] (N H : Subgroup A) (g : A → ℂ) =>
        ∑ᶠ a : ↥N ⧸ (H.comap N.subtype), g (Quotient.out a).val
      let satG := fun (f : G → ℂ) (l : Λ) =>
        (dG l : ℂ) * avg B J (fun n => f (s (b l) * n).val)
      let satM := fun (h : M → ℂ) (l : Λ) =>
        (dM l : ℂ) * avg U D (fun u => h (b l * u))
      let value := fun (x : B₀.J) (a : Λ → ℂ) => ∑ᶠ l, a l * (z x (Multiplicative.ofAdd l) : ℂ)
      let Q := B₀.spectrum
      ∃ (E : Q.Z →+ V) (u : Q.Z), E u = v ∧
      (∀ a t, E (a • t) = Q.ι a • E t) ∧
      (∀ m, q (s m) = m) ∧
      (∀ p ∈ J, q p ∈ D) ∧
      (∀ m ∈ D, s m ∈ J ∧ d m = 1 ∧ π m v = v) ∧
      (∀ u ∈ U, d u = 1) ∧
      (∀ l, dG l = dM l * d (b l)) ∧
      (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) ∧
      (∀ l, ∀ t ∈ U, (b₀ l)⁻¹ * t * b₀ l ∈ U) ∧
      (∀ x : M, ∃ l, ∃ t ∈ U, ∃ k ∈ D, x = b₀ l * t * k) ∧
      ∃ S : Set (M → ℂ),
      CartanFamily M D S ∧
      (∀ h ∈ S,
        ∃ (i : Q.I) (f : (Fin 1 → B₀.J) → Q.k), f ∈ Q.D.inv 1 ∧
          ResidueLeg Q.ι D h π E u (Q.A i) (Q.T i) (Q.S (Q.D.ev 1 (fun _ => B₀.res w) f)) ∧
          WeightData Q.ι (satM h) {x : B₀.J | x.right = B₀.δ (B₀.res w)} z f) ∧
      (∀ x, F x = (d (q x) : ℂ) • π (q x) v) ∧
      ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) → ∀ h, c h x = value x (satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)))






theorem residueFixed (law : ResidueLaw) (hi : ResidueInput B₀ w G V P K v F c) :
    FixedInput B₀ w G V P K v F c := by
  unfold ResidueInput at hi
  unfold FixedInput
  dsimp only at hi ⊢
  obtain ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,norm,iw,S,cart,act,fac,ev⟩ := hi
  refine ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,norm,iw,S,cart,?_,fac,ev⟩
  intro h hh
  obtain ⟨i,f,hf,leg,wt⟩ := act h hh
  exact ⟨i,f,hf,getFixedLeg _ _ _ _ _ _ _ _ _ law leg,wt⟩
#print axioms residueFixed
end V1Assembly
