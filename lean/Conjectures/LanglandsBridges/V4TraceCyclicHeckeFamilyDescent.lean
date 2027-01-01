import Conjectures.LanglandsBridges.V4TraceCyclicHeckeFamilyDescent.Pack
import Conjectures.LanglandsBridges.V4TraceCyclicHeckeFamilyDescent.Separation
import Conjectures.LanglandsBridges.V4TraceCyclicHeckeFamilyDescent.Weight

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4TraceCyclicHeckeFamilyDescent : (by
  classical
  exact
    ∀ (k Z P X : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group Z] [Group P] [Fintype P] (π : Z →* P) (α : MulAut Z) (β : MulAut P)
      (d n : ℕ) (ρ : Fin (d+1) → Z →* Matrix (Fin n) (Fin n) k)
      (D : Fin (d+1) → Matrix (Fin n) (Fin n) k),
    let rot := finRotate (d+1)
    let J := Fin (d+1) → Fin n
    let I := P ⊕ (P × J)
    let M := Matrix I I k
    let N := Matrix P P k
    let reg := fun z : Z => Matrix.of fun i j : P => if i = π z * j then (1 : k) else 0
    let B₀ : N := Matrix.of fun i j => if i = β.symm j then (1 : k) else 0
    let L := fun b : N => (Matrix.fromBlocks b 0 0 0 : M)
    let C := fun b : N => (Matrix.fromBlocks 0 0 0 (Matrix.of fun u v : P × J =>
      b u.1 v.1 * ∏ i, D i (u.2 i) (v.2 (rot i))) : M)
    let R := fun z : Z => (Matrix.fromBlocks (reg z) 0 0 (Matrix.of fun u v : P × J =>
      reg z u.1 v.1 * ∏ i, ρ i z (u.2 i) (v.2 i)) : M)
    let test := fun b : N => ∀ z, b * reg (α z) = reg z * b
    let datum := fun b : M => ∀ z, b * R (α z) = R z * b
    let coeff := fun b : M => fun z => Matrix.trace (R z * b)
    let mon := fun z => (List.ofFn fun i : Fin (d+1) => ρ i z * D i).prod
    let δ := (List.ofFn D).prod
    Function.Surjective π → (∀ z, π (α z) = β (π z)) →
    (∀ t ∈ π.ker, ∃ s ∈ π.ker, α s * s⁻¹ = t) →
    (∀ i z, D i * ρ (rot i) (α z) = ρ i z * D i) →
    (∀ S : Submodule k (I → k), (∀ z v, v ∈ S → (R z).mulVec v ∈ S) →
      ∃ U : Submodule k (I → k), IsCompl S U ∧ ∀ z v, v ∈ U → (R z).mulVec v ∈ U) →
    ∀ (E : X → Type) [∀ x, Fintype (E x)] (t : ∀ x, E x → X)
      (m : X → ℕ) (s : ∀ x, E x → ℕ) (w : ∀ x, E x → k)
      (a h : X → Bool → ℕ),
    let Mat := fun u v : ℕ => Matrix (Fin u) (Fin v) k
    let str := fun f : Bool → k => f false - f true
    ∀ (A : ∀ x p, M →ₗ[k] Mat (a x p) (a x p))
      (H : ∀ x p, N →ₗ[k] Mat (h x p) (h x p))
      (ins : ∀ x p, Mat (a x p) (h x p)) (pr : ∀ x p, Mat (h x p) (a x p)),
    let raw := fun x b => str fun p => Matrix.trace (A x p b)
    let f := fun x => raw x (L B₀)
    let T := fun g : X →₀ k => g.sum fun x c =>
      ∑ e : E x, Finsupp.single (t x e) (c * w x e * (m (t x e) : k) / (s x e : k))
    let pair := fun g : X →₀ k => g.sum fun x c => c * f x / (m x : k)
    (∀ x, 0 < m x) → (∀ x e, 0 < s x e) →
    (∀ x p (U : M), (∀ z, U * R z = R z * U) →
      ∃ u : Mat (a x p) (a x p), ∀ b, datum b →
        A x p (U*b) = u * A x p b ∧ A x p (b*U) = A x p b * u) →
    (∀ x p, pr x p * ins x p = 1) →
    (∀ x p b, test b → A x p (C b) = ins x p * H x p b * pr x p) →
    (∀ x b, test b → (str fun p => Matrix.trace (H x p b)) =
      ∑ e : E x, w x e * (m x : k) / (s x e : k) * raw (t x e) (L b)) →
    (∀ x, ∃ Q : Module.Dual k (Z → k), ∀ b, datum b → raw x b = Q (coeff b)) ∧
    (∀ b, test b → datum (L b) ∧ datum (C b) ∧
      ∀ z, coeff (C b) z = coeff (L b) z * Matrix.trace (mon z)) ∧
    coeff (C B₀) = Matrix.trace δ • coeff (L B₀) ∧
    ∀ g : X →₀ k, pair (T g) = Matrix.trace δ * pair g) := by
  classical
  intro k Z P X _ _ _ _ _ _ π α β d n ρ D rot J I M N reg B₀ L C R test datum coeff mon δ hπ he hs hd hss E _ t m s w a h Mat str A H ins pr raw f T pair hm hsp hnat hsplit hc hloc
  obtain ⟨⟨r,hr⟩,hb,part,hco⟩ := CH.blocks k Z P X π α β d n ρ D hπ he hs hd
  have hf (x : X) : ∃ Q : Module.Dual k (Z → k), ∀ b, datum b → raw x b = Q (coeff b) := by
    let l : Module.Dual k M :=
      ((Matrix.traceLinearMap _ k k).comp (A x false)) - ((Matrix.traceLinearMap _ k k).comp (A x true))
    have hsr : ∀ S : Submodule k (I → k), (∀ z v, v ∈ S → (r z).mulVec v ∈ S) →
        ∃ U : Submodule k (I → k), IsCompl S U ∧ ∀ z v, v ∈ U → (r z).mulVec v ∈ U := by
      intro S hS
      simp only [hr] at hS ⊢
      exact hss S hS
    have hl (U : M) (hu : ∀ z, U * r z = r z * U) (b : M) (hbe : ∀ z, b * r (α z) = r z * b) :
        l (U*b) = l (b*U) := by
      simp only [hr] at hu hbe
      have e (p : Bool) : (A x p (U*b)).trace = (A x p (b*U)).trace := by
        obtain ⟨u,hu'⟩ := hnat x p U hu
        rw [(hu' b hbe).1,(hu' b hbe).2,Matrix.trace_mul_comm]
      exact congrArg₂ (fun i j : k => i-j) (e false) (e true)
    obtain ⟨Q,hQ⟩ := CH.factor α r hsr l hl
    simp only [hr] at hQ
    exact ⟨Q,hQ⟩
  refine ⟨hf,part,hco,?_⟩
  have hrel (x : X) : Matrix.trace δ * f x = ∑ e : E x, w x e * (m x : k) / (s x e : k) * f (t x e) := by
    obtain ⟨Q,hQ⟩ := hf x
    obtain ⟨hL,hC,_⟩ := part B₀ hb
    have ht (p : Bool) : (A x p (C B₀)).trace = (H x p B₀).trace := by
      rw [hc x p B₀ hb,Matrix.trace_mul_cycle,hsplit,Matrix.one_mul]
    have e : raw x (C B₀) = (str fun p => Matrix.trace (H x p B₀)) :=
      congrArg₂ (fun i j : k => i-j) (ht false) (ht true)
    have eg : raw x (C B₀) = Matrix.trace δ * raw x (L B₀) := by
      rw [hQ (C B₀) hC,hQ (L B₀) hL]
      exact (congrArg Q hco).trans (Q.map_smul δ.trace (coeff (L B₀)))
    exact eg.symm.trans (e.trans (hloc x B₀ hb))
  exact CH.weight E t m s w f δ.trace hm hrel
