import Conjectures.LanglandsBridges.Assembly.CartanPole
import Conjectures.LanglandsBridges.Assembly.GeneratedInput
import Conjectures.LanglandsBridges.BridgeV1SatakeConvolutionGenerators
open LiuSynthesis
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 2000000
def CartanLaw : Prop := (by
  classical
  exact
    ∀ (M A F I J : Type) [Group M] [AddCommMonoid A] [Field F] [Fintype I]
      (D : Subgroup M) (b : Multiplicative A →* M) (p : M → A)
      (ν : F → ℤ) (n : I → ℕ) (ρ : ∀ i, M →* Matrix (Fin (n i)) (Fin (n i)) F)
      (w : I → A →+ ℤ) (g : J → A) (H : J → M → ℂ),
    let t := fun a => b (Multiplicative.ofAdd a)
    let ht := fun a => ∑ i, w i a
    let r := fun a : M ⧸ D => Quotient.out a
    let good := fun h : M → ℂ =>
      (∀ x, ∀ k ∈ D, h (k*x) = h x ∧ h (x*k) = h x) ∧
      (Function.support (fun a => h (r a))).Finite
    let conv := fun (f h : M → ℂ) (x : M) => ∑ᶠ a, f (r a) * h ((r a)⁻¹*x)
    let one := Set.indicator (D : Set M) (fun _ => (1 : ℂ))
    let leading := fun (f : M → ℂ) (a : A) =>
      good f ∧ f (t a) ≠ 0 ∧ ∀ x, f x ≠ 0 → p x = a ∨ ht (p x) < ht a
    (∀ x a, p x = a ↔ ∃ k ∈ D, ∃ l ∈ D, x = k * t a * l) →
    (∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y) →
    (∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y)) →
    (∀ i x, (∀ a c, ρ i x a c ≠ 0 → -w i (p x) ≤ ν (ρ i x a c)) ∧
      ∃ a c, ρ i x a c ≠ 0 ∧ ν (ρ i x a c) = -w i (p x)) →
    (∀ a, 0 ≤ ht a) → (∀ a c, (∀ i, w i a = w i c) → a = c) →
    (∀ f h, good f → good h → good (conv f h)) →
    AddSubmonoid.closure (Set.range g) = ⊤ →
    (∀ j, leading (H j) (g j)) →
    (∀ x y i, w i (p (x*y)) ≤ w i (p x) + w i (p y)) ∧
    (∀ f h a c, leading f a → leading h c →
      leading (conv f h) (a+c) ∧ ∃ m : ℕ, 0 < m ∧
        conv f h (t (a+c)) = m * f (t a) * h (t c)) ∧
    ∀ C : Set (M → ℂ), Set.range H ⊆ C → one ∈ C →
      (∀ f ∈ C, ∀ h ∈ C, f + h ∈ C) →
      (∀ a : ℂ, ∀ f ∈ C, a • f ∈ C) →
      (∀ f ∈ C, ∀ h ∈ C, conv f h ∈ C) →
      ∀ h, good h → h ∈ C)

def CartanFamily (M : Type) [Group M] (D : Subgroup M) (S : Set (M → ℂ)) : Prop :=
    ∃ (A F I J : Type) (_ : AddCommMonoid A) (_ : Field F) (_ : Fintype I)
      (b : Multiplicative A →* M) (p : M → A)
      (ν : F → ℤ) (n : I → ℕ) (ρ : ∀ i, M →* Matrix (Fin (n i)) (Fin (n i)) F)
      (w : I → A →+ ℤ) (g : J → A) (H : J → M → ℂ),
    let t := fun a => b (Multiplicative.ofAdd a)
    let ht := fun a => ∑ i, w i a
    let r := fun a : M ⧸ D => Quotient.out a
    let good := fun h : M → ℂ =>
      (∀ x, ∀ k ∈ D, h (k*x) = h x ∧ h (x*k) = h x) ∧
      (Function.support (fun a => h (r a))).Finite
    let leading := fun (f : M → ℂ) (a : A) =>
      good f ∧ f (t a) ≠ 0 ∧ ∀ x, f x ≠ 0 → p x = a ∨ ht (p x) < ht a
    (∀ x a, p x = a ↔ ∃ k ∈ D, ∃ l ∈ D, x = k * t a * l) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y)) ∧
    (∀ i, ∀ k ∈ D, lower ν (ρ i) k 0) ∧
    (∀ i a, lower ν (ρ i) (t a) (-w i a) ∧
      ∃ j k, ρ i (t a) j k ≠ 0 ∧ ν (ρ i (t a) j k) = -w i a) ∧
    (∀ a, 0 ≤ ht a) ∧ (∀ a c, (∀ i, w i a = w i c) → a = c) ∧
    AddSubmonoid.closure (Set.range g) = ⊤ ∧
    (∀ j, leading (H j) (g j)) ∧ S = Set.range H

variable {H W : Type} [Group H] [Group W] {α : W →* MulAut H}
  (B₀ : LeviPacket α) (w : W)
  (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
  (P K : Subgroup G) (v : V) (F : ↥P → V) (c : G → B₀.J → ℂ)

/-- Spherical Hecke operators on the inducing space are compared to excursion
operators on the full block, before any common character is selected. -/
def CartanInput : Prop := by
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
      let r := fun a : M ⧸ D => Quotient.out a
      CartanFamily M D S ∧
      (∀ h ∈ S,
        ∃ (i : Q.I) (f : (Fin 1 → B₀.J) → Q.k), f ∈ Q.D.inv 1 ∧
          Q.T i = Q.S (Q.D.ev 1 (fun _ => B₀.res w) f) ∧
          (∑ᶠ a, h (r a) • π (r a) v) = E (Q.A i u) ∧
          ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) →
            Q.ι (f (fun _ => x)) = value x (satM h)) ∧
      (∀ x, F x = (d (q x) : ℂ) • π (q x) v) ∧
      ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) → ∀ h, c h x = value x (satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)))




theorem cartanInput (law : CartanLaw) (hi : CartanInput B₀ w G V P K v F c) :
    GeneratedInput B₀ w G V P K v F c := by
  classical
  unfold CartanInput at hi
  unfold GeneratedInput
  dsimp only at hi ⊢
  obtain ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,norm,iw,S,cart,act,fac,ev⟩ := hi
  obtain ⟨A,F₀,I,J,_,_,_,b₁,p,ν,n,ρ,w₁,g,H₁,dec,mul,add,intg,coeff,nonneg,sep,gen,lead,rfl⟩ := cart
  refine ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,norm,iw,
    Set.range H₁,?_,?_,fac,ev⟩
  · exact (law M A F₀ I J D b₁ p ν n ρ w₁ g H₁ dec mul add
      (fun i x => exactCartan ν mul add (ρ i) D (intg i) ((dec x (p x)).mp rfl) (coeff i (p x)))
      nonneg sep
      (fun _ _ hf hg => SatakeGen.cvbi hf hg) gen lead).2.2
  · rintro _ ⟨j,rfl⟩
    exact ⟨(lead j).1,act _ ⟨j,rfl⟩⟩
#print axioms cartanInput
end V1Assembly
