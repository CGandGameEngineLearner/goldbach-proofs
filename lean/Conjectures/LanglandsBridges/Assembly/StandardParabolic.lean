import Conjectures.LanglandsBridges.Assembly.MinimalChart
import Conjectures.LanglandsBridges.BridgeV1CartanIwasawaLeadingCells
namespace V1Assembly
open Conjectures.LanglandsBridges
set_option maxHeartbeats 4700000
variable {T M Λ S Z : Type} [Group T] [Group M] [CommGroup Λ] [Group Z]

def CartanBounds (K R : Subgroup M) (l : R →* Λ) : Prop :=
  ∃ (_ : TopologicalSpace M) (_ : IsTopologicalGroup M)
    (D F I : Type) (_ : Field F) (_ : Fintype I) (t : D → R)
      (ht : D → ℕ) (w : I → Λ →* Multiplicative ℤ)
      (ν : F → ℤ) (n : I → ℕ) (ρ : ∀ i, M →* Matrix (Fin (n i)) (Fin (n i)) F),
    IsCompact (K : Set M) ∧ IsOpen (K : Set M) ∧
    (∀ x : M, ∃! d, ∃ a ∈ K, ∃ c ∈ K, x = a * (t d).val * c) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y)) ∧
    let W := fun i a => Multiplicative.toAdd (w i a)
    let lead := fun d => l (t d)
    (∀ i k, k ∈ K → ∀ a c, ρ i k a c ≠ 0 → 0 ≤ ν (ρ i k a c)) ∧
    (∀ i d a c, ρ i (t d).val a c ≠ 0 → -W i (lead d) ≤ ν (ρ i (t d).val a c)) ∧
    (∀ i (r : R), ∃ a c, ρ i r.val a c ≠ 0 ∧ ν (ρ i r.val a c) = -W i (l r)) ∧
    (∀ d e, (∀ i, W i (lead d) ≤ W i (lead e)) → d = e ∨ ht d < ht e)

def StandardParabolic (U K₀ B : Subgroup T) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → T) (c : MinimalChart K₀ B P n g)
    (z : Z →* T) : Prop :=
  ∃ (M : Type) (_ : Group M) (A : Subgroup T) (π : A →* M) (sec : M →* A),
    let ι := A.subtype.comp sec
    let R := B.comap ι
    U = π.ker.map A.subtype ∧
    (∀ m, π (sec m) = m) ∧ B ≤ A ∧ U ≤ B ∧
    (∀ u : B, u.val ∈ U → c.l u = 1 ∧ c.d u = 1) ∧
    (∀ a : A, a.val ∈ K₀ → (sec (π a)).val ∈ K₀) ∧
    CartanBounds (K₀.comap ι) R (c.l.comp (restrictB B ι)) ∧
    ∃ s : Z →* R, (∀ t m, m * (s t).val = (s t).val * m) ∧
      ∀ t, z t = ι (s t).val

theorem standardParabolic (U K₀ B : Subgroup T) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → T) (c : MinimalChart K₀ B P n g)
    (z : Z →* T) (data : StandardParabolic U K₀ B P n g c z) :
    ParabolicData U K₀ P n g z := by
  classical
  obtain ⟨M,gm,A,π,sec,h,hs,hBA,hu,triv,cap,bounds,s,cent,hz⟩ := data
  subst U
  let ι := A.subtype.comp sec
  let K := K₀.comap ι
  let R := B.comap ι
  let l := c.l.comp (restrictB B ι)
  let d := c.d.comp (restrictB B ι)
  obtain ⟨b,dec,unit,pos,base⟩ := minimalDescent K₀ B P n g c A π sec hs hBA hu triv cap
  obtain ⟨top,tg,D,F,I,ff,fi,t,ht,w,ν,N,ρ,hc,ho,cart,mul,add,int,bd,att,ord⟩ := bounds
  obtain ⟨cell,part,orb,lead,low,_⟩ := BridgeV1CartanIwasawaLeadingCells M Λ D F I K R
    b l t ht w ν N ρ hc ho dec (fun x hx => (unit x hx).1) cart mul add int bd att ord
  let lift := fun x => (⟨(c.rep x).val,hBA (c.rep x).property⟩ : A)
  exact ⟨M,gm,K,A,π,sec,lift,R,b,s,l,d,D,cell,ht,(fun i => l (t i)),rfl,hs,cap,c.dec,
    (fun _ hk => hk),dec,unit,pos,cent,hz,part,orb,lead,low,base⟩
#print axioms BridgeV1CartanIwasawaLeadingCells
#print axioms standardParabolic
end V1Assembly
