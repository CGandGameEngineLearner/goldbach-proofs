import Conjectures.LanglandsBridges.Assembly.LegComparison
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 2500000
def LangLaw : Prop := (by
  classical
  exact
    ∀ (M N k : Type) [Group M] [Group N] [Field k] [IsAlgClosed k]
      (D : Subgroup M) (K : Subgroup N) (j : M →* N) (F : N →* N)
      (σ : K →* K) (q : ℕ) (G : ℕ → Type) [∀ n, Group (G n)]
      (p : ∀ n, G (n+1) →* G n) (r : ∀ n, K →* G n) (φ : ∀ n, G n →* G n)
      (d : ℕ → ℕ) (e : ∀ n, (p n).ker ≃* Multiplicative (Fin (d n) → k)),
    let fixed := {a : N ⧸ K | ∃ x : N, (x : N ⧸ K) = a ∧ (F x : N ⧸ K) = a}
    Function.Injective j →
    (∀ y, F y = y ↔ ∃ x, j x = y) →
    (∀ x, x ∈ D ↔ j x ∈ K) →
    (∀ x : K, (σ x).val = F x.val) →
    1 < q →
    (∀ n, Function.Surjective (p n)) →
    (∀ n x, p n (r (n+1) x) = r n x) →
    (∀ n x, p n (φ (n+1) x) = φ n (p n x)) →
    (∀ n x, r n (σ x) = φ n (r n x)) →
    (∀ x : ∀ n, G n, (∀ n, p n (x (n+1)) = x n) → ∃! a : K, ∀ n, r n a = x n) →
    (∀ n (x y : (p n).ker), φ (n+1) x.val = y.val →
      ∀ i, (e n y).toAdd i = ((e n x).toAdd i)^q) →
    (∀ b : G 0, ∃ x, x * (φ 0 x)⁻¹ = b) →
    (∀ b : K, ∀ a : G 0, a * (φ 0 a)⁻¹ = r 0 b →
      ∃ x : K, r 0 x = a ∧ x * (σ x)⁻¹ = b) ∧
    (∀ y : N, y⁻¹ * F y ∈ K →
      ∃ x : M, ∃ k₀ ∈ K, j x = y * k₀ ∧
        (∀ z : M, (j z : N ⧸ K) = (y : N ⧸ K) ↔ x⁻¹ * z ∈ D)) ∧
    ∃ E : (M ⧸ D) ≃ ↥fixed,
      (∀ x : M, (E (x : M ⧸ D)).val = (j x : N ⧸ K)) ∧
      (∀ (x : M) (a : M ⧸ D), (E (x • a)).val = j x • (E a).val) ∧
      ∀ T : Finset ↥fixed, ∃ R : Finset (M ⧸ D),
        (∀ a, a ∈ R ↔ E a ∈ T) ∧
        ∀ (V : Type) [AddCommMonoid V] (f : ↥fixed → V),
          ∑ a ∈ R, f (E a) = ∑ t ∈ T, f t)

def LangTower {M N : Type} [Group M] [Group N] (D : Subgroup M) (K : Subgroup N)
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
    (∀ n, Function.Surjective (p n)) ∧
    (∀ n x, p n (r (n+1) x) = r n x) ∧
    (∀ n x, p n (φ (n+1) x) = φ n (p n x)) ∧
    (∀ n x, r n (σ x) = φ n (r n x)) ∧
    (∀ x : ∀ n, G n, (∀ n, p n (x (n+1)) = x n) → ∃! a : K, ∀ n, r n a = x n) ∧
    (∀ n (x y : (p n).ker), φ (n+1) x.val = y.val →
      ∀ i, (e n y).toAdd i = ((e n x).toAdd i)^q) ∧
    (∀ b : G 0, ∃ x, x * (φ 0 x)⁻¹ = b)

variable {k M V Z L : Type} [Field k] [Group M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module k Z] [AddCommGroup L] [Module k L]
  (ι : k ≃+* ℂ) (D : Subgroup M) (h : M → ℂ) (π : Representation ℂ M V)
  (E : Z →+ V) (u : Z) (A : Module.End k Z) (T S : Module.End k L)

def FixedLeg : Prop :=
  ∃ (N : Type) (_ : Group N) (K : Subgroup N) (j₀ : M →* N) (φ : N →* N),
  LangTower D K j₀ φ ∧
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


theorem legDescent (law : LangLaw) (data : FixedLeg ι D h π E u A T S) :
    LegComparison ι D h π E u A T S := by
  unfold FixedLeg at data
  dsimp only at data
  obtain ⟨N,gn,K,j₀,φ,tower,X,H,C,ah,mh,ac,mc,fc,ev,ev',j,R,sh,go,n,cr,an,F,U,P,Q,
    inj,inj',jt,ej,supp,trans,hecke,shift,exc,start,step,finish,tr⟩ := data
  obtain ⟨k₀,_,_,σ,q,G,_,p,r,ψ,d,e,ij,fix,mem,sig,hq,sur,pr,pp,rs,lim,ker,base⟩ := tower
  obtain ⟨_,_,eqv,rep,_,pull⟩ := law M N k₀ D K j₀ φ σ q G p r ψ d e ij fix mem sig hq sur pr pp rs lim ker base
  obtain ⟨R₀,memR,sumR⟩ := pull R
  have hr (a : M ⧸ D) : (eqv a).val = (j₀ (Quotient.out a) : N ⧸ K) := by
    simpa only [Quotient.out_eq] using rep (Quotient.out a)
  have incl (a : M ⧸ D) (ha : h (Quotient.out a) ≠ 0) : a ∈ R₀ :=
    (memR a).mpr (supp _ ha _ (hr a))
  unfold LegComparison
  dsimp only
  refine ⟨X,H,C,ah,mh,ac,mc,fc,ev,ev',j,R₀,fun x a => sh x (eqv a),n,cr,an,F,
    U ∘ eqv,P ∘ eqv,fun i x a => Q i x (eqv a),inj,inj',jt,ej,incl,
    fun x a ha => trans x _ _ ((memR a).mp ha) (hr a),?_,exc,
    fun x a ha => start x _ ((memR a).mp ha),
    fun i hi x a ha => step i hi x _ ((memR a).mp ha),?_,
    fun a ha => tr _ _ ((memR a).mp ha) (hr a)⟩
  · intro x y
    rw [hecke,finsum_eq_sum_of_support_subset _ (s := R₀) (by
      intro a ha
      apply incl
      intro he
      exact ha (by simp [he]))]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [← shift x _ _ ((memR a).mp ha) (hr a) y]
  · intro x y
    exact (finish x y).trans (sumR k (fun a => LinearMap.trace k C (P a * Q n x a y))).symm
#print axioms legDescent
end V1Assembly
