import Conjectures.LanglandsBridges.Assembly.SourceScalar
import Conjectures.LanglandsBridges.Assembly.Core.LeviPacket
open LiuSynthesis
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 1300000
variable {H W : Type} [Group H] [Group W] {α : W →* MulAut H}
  (B₀ : LeviPacket α) (w : W)
  (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
  (P K : Subgroup G) (v : V) (F : ↥P → V) (c : G → B₀.J → ℂ)

/-- Spherical Hecke operators on the inducing space are compared to excursion
operators on the full block, before any common character is selected. -/
def ExcursionSatakeInput : Prop := by
  classical
  exact
    ∃ (M Λ : Type) (_ : Group M) (_ : AddCommGroup Λ) (D U : Subgroup M)
      (q : ↥P →* M) (s : M →* ↥P) (d : M →* ℂˣ)
      (b : Λ → M) (dG dM : Λ → ℂˣ) (z : B₀.J → Multiplicative Λ →* ℂˣ)
      (π : Representation ℂ M V),
      let J := K.comap P.subtype
      let B := U.comap q
      let supportReps := fun {A : Type} [Group A] (H : Subgroup A)
        (h : A → ℂ) (S : Finset A) =>
        (∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ H → x = y) ∧
        (∀ x, h x ≠ 0 → ∃ y ∈ S, y⁻¹*x ∈ H)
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
      (∀ (h : M → ℂ) (T : Finset M), bi D h → supportReps D h T →
        ∃ (i : Q.I) (f : (Fin 1 → B₀.J) → Q.k), f ∈ Q.D.inv 1 ∧
          Q.T i = Q.S (Q.D.ev 1 (fun _ => B₀.res w) f) ∧
          (∑ m ∈ T, h m • π m v) = E (Q.A i u) ∧
          ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) →
            Q.ι (f (fun _ => x)) = value x (satM h)) ∧
      (∀ x, F x = (d (q x) : ℂ) • π (q x) v) ∧
      ∀ x : B₀.J, x.right = B₀.δ (B₀.res w) → ∀ h, c h x = value x (satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)))


theorem blockScalar (l : B₀.Label) (E : B₀.spectrum.Z →+ V)
    (u : B₀.spectrum.Z) (es : ∀ a t, E (a • t) = B₀.spectrum.ι a • E t)
    (i : B₀.spectrum.I) (f : (Fin 1 → B₀.J) → B₀.spectrum.k)
    (hf : f ∈ B₀.spectrum.D.inv 1)
    (op : B₀.spectrum.T i = B₀.spectrum.S (B₀.spectrum.D.ev 1 (fun _ => B₀.res w) f)) :
    E (B₀.spectrum.A i u) = B₀.spectrum.ι (f (fun _ => l.σ (B₀.res w))) • E u := by
  have eig := l.law.2.2.2.2.2.2 i _ op u
  have val := l.law.2.2.2.2.1 1 (fun _ => B₀.res w) f hf
  rw [eig,es,← val]

theorem excursionSatake (hi : ExcursionSatakeInput B₀ w G V P K v F c) (l : B₀.Label) :
    LocalSatakeInput G V P K v F (fun a => c a (l.σ (B₀.res w))) := by
  classical
  unfold ExcursionSatakeInput at hi
  unfold LocalSatakeInput
  dsimp only at hi ⊢
  obtain ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z,π,E,u,eu,es,qs,qj,sd,du,dd,disj,act,fac,ev⟩ := hi
  have proj : (l.σ (B₀.res w)).right = B₀.δ (B₀.res w) := l.law.1 _
  refine ⟨M,Λ,gm,gl,D,U,q,s,d,b,dG,dM,z (l.σ (B₀.res w)),π,
    qs,qj,sd,du,dd,disj,?_,fac,ev _ proj⟩
  intro h T bi reps
  obtain ⟨i,f,hf,op,eq,form⟩ := act h T bi reps
  exact eq.trans ((blockScalar B₀ w V l E u es i f hf op).trans (congrArg₂ (fun (t : ℂ) (x : V) => t • x) (form _ proj) eu))
#print axioms excursionSatake
end V1Assembly
