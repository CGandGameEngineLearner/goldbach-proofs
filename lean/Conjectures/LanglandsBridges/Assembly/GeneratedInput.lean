import Conjectures.LanglandsBridges.Assembly.BlockSatake
open LiuSynthesis
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 1300000
def GeneratorLaw : Prop := (by
  classical
  exact
    ∀ (M Λ V : Type) [Group M] [AddCommGroup Λ] [AddCommGroup V] [Module ℂ V]
      (D U : Subgroup M) (b : Multiplicative Λ →* M)
      (d z : Multiplicative Λ →* ℂˣ)
      (π : Representation ℂ M V) (v : V) (S : Set (M → ℂ)),
    let r := fun a : M ⧸ D => Quotient.out a
    let s := fun a : ↥U ⧸ (D.comap U.subtype) => (Quotient.out a).val
    let good := fun h : M → ℂ =>
      (∀ x, ∀ k ∈ D, h (k*x) = h x ∧ h (x*k) = h x) ∧
      (Function.support (fun a => h (r a))).Finite
    let conv := fun (f g : M → ℂ) (x : M) => ∑ᶠ a, f (r a) * g ((r a)⁻¹*x)
    let one := Set.indicator (D : Set M) (fun _ => (1 : ℂ))
    let sat := fun (h : M → ℂ) (l : Λ) =>
      (d (Multiplicative.ofAdd l) : ℂ) *
        ∑ᶠ a, h (b (Multiplicative.ofAdd l) * s a)
    let val := fun h => ∑ᶠ l, sat h l * (z (Multiplicative.ofAdd l) : ℂ)
    let act := fun (h : M → ℂ) (u : V) => ∑ᶠ a, h (r a) • π (r a) u
    (∀ l, ∀ u ∈ U, (b l)⁻¹ * u * b l ∈ U) →
    (∀ x : M, ∃ l, ∃ u ∈ U, ∃ k ∈ D, x = b l * u * k) →
    (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) →
    (∀ k ∈ D, π k v = v) →
    (∀ h ∈ S, good h ∧ act h v = val h • v) →
    (∀ C : Set (M → ℂ), S ⊆ C → one ∈ C →
      (∀ f ∈ C, ∀ g ∈ C, f + g ∈ C) →
      (∀ a : ℂ, ∀ f ∈ C, a • f ∈ C) →
      (∀ f ∈ C, ∀ g ∈ C, conv f g ∈ C) →
      ∀ h, good h → h ∈ C) →
    (∀ f g, good f → good g → good (conv f g) ∧
      val (conv f g) = val f * val g ∧ act (conv f g) v = act f (act g v)) ∧
    ∀ h, good h → (Function.support (sat h)).Finite ∧ act h v = val h • v ∧
      ∀ T : Finset M, (∀ x ∈ T, ∀ y ∈ T, x⁻¹*y ∈ D → x = y) →
        (∀ x, h x ≠ 0 → ∃ y ∈ T, y⁻¹*x ∈ D) →
        (∑ x ∈ T, h x • π x v) = val h • v)
variable {H W : Type} [Group H] [Group W] {α : W →* MulAut H}
  (B₀ : LeviPacket α) (w : W)
  (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
  (P K : Subgroup G) (v : V) (F : ↥P → V) (c : G → B₀.J → ℂ)

/-- Spherical Hecke operators on the inducing space are compared to excursion
operators on the full block, before any common character is selected. -/
def GeneratedInput : Prop := by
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
      let goodM := fun h => bi D h ∧ (Function.support (fun a => h (r a))).Finite
      let conv := fun (f g : M → ℂ) (x : M) => ∑ᶠ a, f (r a) * g ((r a)⁻¹*x)
      let one := Set.indicator (D : Set M) (fun _ => (1 : ℂ))
    (∀ C : Set (M → ℂ), S ⊆ C → one ∈ C →
      (∀ f ∈ C, ∀ g ∈ C, f + g ∈ C) →
      (∀ a : ℂ, ∀ f ∈ C, a • f ∈ C) →
      (∀ f ∈ C, ∀ g ∈ C, conv f g ∈ C) →
      ∀ h, goodM h → h ∈ C) ∧
      (∀ h ∈ S, goodM h ∧
        ∃ (i : Q.I) (f : (Fin 1 → B₀.J) → Q.k), f ∈ Q.D.inv 1 ∧
          Q.T i = Q.S (Q.D.ev 1 (fun _ => B₀.res w) f) ∧
          (∑ᶠ a, h (r a) • π (r a) v) = E (Q.A i u) ∧
          ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) →
            Q.ι (f (fun _ => x)) = value x (satM h)) ∧
      (∀ x, F x = (d (q x) : ℂ) • π (q x) v) ∧
      ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) → ∀ h, c h x = value x (satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)))



theorem fromGenerators (law : GeneratorLaw) (hi : GeneratedInput B₀ w G V P K v F c) (l : B₀.Label) :
    LocalSatakeInput G V P K v F (fun a => c a (l.σ (B₀.res w))) := by
  classical
  unfold GeneratedInput at hi
  unfold LocalSatakeInput
  dsimp only at hi ⊢
  obtain ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,norm,iw,S,gen,act,fac,ev⟩ := hi
  have proj : (l.σ (B₀.res w)).right = B₀.δ (B₀.res w) := l.law.1 _
  refine ⟨M,Λ,gm,gl,D,U,q,s,d,(fun a => b (Multiplicative.ofAdd a)),dG,
    (fun a => dM (Multiplicative.ofAdd a)),z (l.σ (B₀.res w)),π,qs,qj,sd,du,dd,disj,?_,fac,ev _ proj⟩
  have all := law M Λ V D U b dM (z (l.σ (B₀.res w))) π v S norm iw
    (fun i j a ha c hc h => congrArg Multiplicative.ofAdd (disj i.toAdd j.toAdd a ha c hc h))
    (fun k hk => (sd k hk).2.2) (by
      intro h hh
      obtain ⟨good,i,f,hf,op,eq,form⟩ := act h hh
      exact ⟨good,eq.trans ((blockScalar B₀ w V l E u es i f hf op).trans
        (congrArg₂ (fun (t : ℂ) (x : V) => t • x) (form _ proj) eu))⟩) gen
  intro h T bi reps
  apply (all.2 h ⟨bi,?_⟩).2.2 T reps.1 reps.2
  apply (T.finite_toSet.image (fun m : M => (m : M ⧸ D))).subset
  intro a ha
  obtain ⟨y,hy,he⟩ := reps.2 (Quotient.out a) ha
  exact ⟨y,hy,(QuotientGroup.eq.mpr he).trans (Quotient.out_eq a)⟩
#print axioms fromGenerators
end V1Assembly
