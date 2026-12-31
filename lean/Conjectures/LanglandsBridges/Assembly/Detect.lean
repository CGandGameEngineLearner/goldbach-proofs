import Conjectures.LanglandsBridges.Assembly.Chart
namespace V1Assembly.SatakeChart
open Conjectures.LanglandsBridges
set_option maxHeartbeats 4000000
variable {G Λ W D₀ H : Type} [Group G] [AddCommGroup Λ] [Group W] [Fintype W]
  [Group D₀] [Group H] {f : D₀ →* H} (C : SatakeChart G Λ W D₀ H f)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def LeviData (P K : Subgroup G) (v : V) (F : ↥P → V) : Prop := by
  classical
  exact
    let z := C.z
    ∃ (M : Type) (_ : Group M) (D U : Subgroup M)
      (q : ↥P →* M) (s : M →* ↥P) (d : M →* ℂˣ)
      (b : Λ → M) (dG dM : Λ → ℂˣ)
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
      let value := fun a : Λ → ℂ => ∑ᶠ l, a l * (z (Multiplicative.ofAdd l) : ℂ)
      (∀ m, q (s m) = m) ∧
      (∀ p ∈ J, q p ∈ D) ∧
      (∀ m ∈ D, s m ∈ J ∧ d m = 1 ∧ π m v = v) ∧
      (∀ u ∈ U, d u = 1) ∧
      (∀ l, dG l = dM l * d (b l)) ∧
      (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) ∧
      (∀ (h : M → ℂ) (T : Finset M), bi D h → supportReps D h T →
        (∑ m ∈ T, h m • π m v) = value (satM h) • v) ∧
      (∀ x, F x = (d (q x) : ℂ) • π (q x) v) ∧
      ∀ h l, (C.poly h).coeff (Multiplicative.ofAdd l) =
        satG (Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => 1)) l

theorem leviInput {P K : Subgroup G} {v : V} {F : ↥P → V}
    (a : C.LeviData P K v F) :
    LocalSatakeInput G V P K v F (fun h => C.eval h C.z) := by
  classical
  obtain ⟨M,_,D,U,q,s,d,b,dG,dM,π,hqs,hq,hs,hu,hd,hi,hlev,hF,hpoly⟩ := a
  refine ⟨M,Λ,_,_,D,U,q,s,d,b,dG,dM,C.z,π,hqs,hq,hs,hu,hd,hi,hlev,hF,?_⟩
  intro h
  refine (C.evalFormula h).trans ?_
  exact finsum_congr fun l => congrArg (· * (C.z (Multiplicative.ofAdd l) : ℂ)) (hpoly h l)

def Spherical (K : Subgroup G) (π : G → Module.End ℂ V) (t : Multiplicative Λ →* ℂˣ) : Prop :=
  ∀ y : V, (∀ k ∈ K, π k y = y) →
  ∀ (h : G) (m : ℕ) (q : Fin m → G),
    ((∀ x, Iff (x ∈ DoubleCoset.doubleCoset h K K) (∃ j, (q j)⁻¹*x ∈ K)) ∧
    (∀ j k, (q j)⁻¹*q k ∈ K → j = k)) →
    ∑ j, π (q j) y = C.eval h t • y

theorem identify (K : Subgroup G) (π : G → Module.End ℂ V) (z : V)
    (hz : z ≠ 0) (hf : ∀ k ∈ K, π k z = z)
    (n : G → ℕ) (p : ∀ h, Fin (n h) → G)
    (hp : ∀ h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h K K) (∃ j, (p h j)⁻¹*x ∈ K)) ∧
      (∀ j k, (p h j)⁻¹*p h k ∈ K → j = k))
    (hs : C.Spherical K π C.z) :
    (∀ t, C.Spherical K π t ↔ ∃ w, ∀ m, t m = C.z (C.σ w m)) ∧
    (∀ t, C.Spherical K π t → ∀ s, Twisted C.frob C.source s →
      Twisted C.phi (C.torus t) (f s * C.twist)) := by
  have hiff : ∀ t, C.Spherical K π t ↔ ∃ w, ∀ m, t m = C.z (C.σ w m) := by
    intro t
    rw [← AssemblySatakeTriangularOrbits (Multiplicative Λ) W G C.σ C.poly C.ht C.stable C.inv C.tri t C.z]
    constructor
    · intro ht h
      apply smul_left_injective ℂ hz
      exact (ht z hf h _ _ (hp h)).symm.trans (hs z hf h _ _ (hp h))
    · intro he y hy h m q hq
      rw [hs y hy h m q hq,show C.eval h t = C.eval h C.z from he h]
  exact ⟨hiff,fun t ht => C.twistedTransfer ((hiff t).mp ht)⟩
#print axioms leviInput
#print axioms identify
end V1Assembly.SatakeChart
