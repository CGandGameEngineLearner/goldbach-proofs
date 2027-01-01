import Conjectures.LanglandsBridges.Assembly.LegComparison
import Conjectures.LanglandsBridges.Assembly.CartanInput
open LiuSynthesis
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 2000000
def WeightLaw : Prop := (by
  classical
  exact
    ∀ (k C Y Λ J : Type) [Field k] [AddCommGroup C] [Module k C] [FiniteDimensional k C]
      [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] [AddCommGroup Λ] [Group J]
      (ι : k ≃+* ℂ) (d : Module.End k C) (B : Λ → Module.End k C)
      (a : Λ → ℂ) (X : Set J) (z : J → Multiplicative Λ →* ℂˣ)
      (ρ : Representation k J Y),
    let twist := fun x => ∑ᶠ l, (ι.symm (z x (Multiplicative.ofAdd l) : ℂ)) • B l
    d * d = 0 →
    (Function.support B).Finite →
    (∀ l, d * B l = -(B l * d)) →
    (∀ l, ι (LinearMap.trace k C (B l)) = a l) →
    (∀ x ∈ X, ∃ q : C →ₗ[k] Y,
      (∀ y, ∃ u, d u = 0 ∧ q u = y) ∧
      (∀ u, d u = 0 → (q u = 0 ↔ ∃ t, d t = u)) ∧
      ∀ u, d u = 0 → q (twist x u) = ρ x (q u)) →
    (Function.support a).Finite ∧
    ∀ x ∈ X,
      (∃ (s : Y →ₗ[k] C) (r : C →ₗ[k] Y) (H : Module.End k C),
        d.comp s = 0 ∧ r.comp d = 0 ∧ r.comp s = ρ x ∧
        twist x = s.comp r + (d * H - H * d)) ∧
      ι (LinearMap.trace k Y (ρ x)) =
        ∑ᶠ l, a l * (z x (Multiplicative.ofAdd l) : ℂ))

def WeightData {k Λ J : Type} [Field k] [AddCommGroup Λ] [Group J]
    (ι : k ≃+* ℂ) (a : Λ → ℂ) (X : Set J) (z : J → Multiplicative Λ →* ℂˣ)
    (f : (Fin 1 → J) → k) : Prop :=
    ∃ (C Y : Type) (_ : AddCommGroup C) (_ : Module k C) (_ : FiniteDimensional k C)
      (_ : AddCommGroup Y) (_ : Module k Y) (_ : FiniteDimensional k Y)
      (d : Module.End k C) (B : Λ → Module.End k C) (ρ : Representation k J Y),
    (∀ x, f (fun _ => x) = LinearMap.trace k Y (ρ x)) ∧
    let twist := fun x => ∑ᶠ l, (ι.symm (z x (Multiplicative.ofAdd l) : ℂ)) • B l
    d * d = 0 ∧
    (Function.support B).Finite ∧
    (∀ l, d * B l = -(B l * d)) ∧
    (∀ l, ι (LinearMap.trace k C (B l)) = a l) ∧
    ∃ X₀ : Set J, X₀ ⊆ X ∧
    (∀ x ∈ X, ∃ y ∈ X₀, z x = z y ∧ IsNilpotent (ρ x - ρ y)) ∧
    (∀ x ∈ X₀, ∃ q : C →ₗ[k] Y,
      (∀ y, ∃ u, d u = 0 ∧ q u = y) ∧
      (∀ u, d u = 0 → (q u = 0 ↔ ∃ t, d t = u)) ∧
      ∀ u, d u = 0 → q (twist x u) = ρ x (q u))

variable {H W : Type} [Group H] [Group W] {α : W →* MulAut H}
  (B₀ : LeviPacket α) (w : W)
  (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
  (P K : Subgroup G) (v : V) (F : ↥P → V) (c : G → B₀.J → ℂ)

/-- Spherical Hecke operators on the inducing space are compared to excursion
operators on the full block, before any common character is selected. -/
def WeightInput : Prop := by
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
          LegComparison Q.ι D h π E u (Q.A i) (Q.T i) (Q.S (Q.D.ev 1 (fun _ => B₀.res w) f)) ∧
          WeightData Q.ι (satM h) {x : B₀.J | x.right = B₀.δ (B₀.res w)} z f) ∧
      (∀ x, F x = (d (q x) : ℂ) • π (q x) v) ∧
      ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) → ∀ h, c h x = value x (satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)))





theorem weightCartan (law : WeightLaw) (hi : WeightInput B₀ w G V P K v F c) :
    CartanInput B₀ w G V P K v F c := by
  unfold WeightInput at hi
  unfold CartanInput
  dsimp only at hi ⊢
  obtain ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,norm,iw,S,cart,act,fac,ev⟩ := hi
  refine ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,norm,iw,S,cart,?_,fac,ev⟩
  intro h hh
  obtain ⟨i,f,hf,leg,wt⟩ := act h hh
  obtain ⟨op,he⟩ := compareLeg _ _ _ _ _ _ _ _ _ leg
  refine ⟨i,f,hf,op,?_,?_⟩
  · rw [← eu]
    exact he
  · intro x hx
    obtain ⟨C,Y,_,_,_,_,_,_,δ,B,ρ,ch,sq,fin,anti,tr,X₀,_,red,cycles⟩ := wt
    obtain ⟨y,hy,hz,hn⟩ := red x hx
    have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
    rw [map_sub,sub_eq_zero] at ht
    rw [ch,ht,hz]
    exact ((law _ C Y Λ B₀.J B₀.spectrum.ι δ B _ _ z ρ sq fin anti tr cycles).2 y hy).2
#print axioms weightCartan
end V1Assembly
