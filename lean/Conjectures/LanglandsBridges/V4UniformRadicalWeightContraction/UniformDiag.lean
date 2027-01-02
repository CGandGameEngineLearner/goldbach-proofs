import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Descent
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Poles
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Ramification

open Filter SatakeData LiuWeyl LiuWeyl.WG LiuWeyl.WY

namespace UniformDiag

noncomputable section

private def emb {B : Type} [Field B] (V : ValuationSubring B) :
    B →+* V.valuation.Completion :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom

set_option maxHeartbeats 400000 in

theorem diagPoint : (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    ∀ Q : Subgroup A, (∀ x, x ∈ Q ↔ rat x) →
    ∀ (s : Fˣ) (b : X), fix b →
      ∃ θ ∈ Q, ∀ v, (θ v).val.val =
        Matrix.diagonal (fun i => inc v (algebraMap F B (↑(s ^ (deg b i)) : F)))) := by
  classical
  intro p n r _ F _ _ _ I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix _ hg hm _ _ hv H K A rat rad hl hk Q hQ s b hb
  let f := algebraMap F B
  have hm₀ : SatakeData.model G w D := hm
  obtain ⟨y,hy,ey⟩ := hm₀.grade_co b (Units.map f.toMonoidHom s)
  have ey' : y.val = Matrix.diagonal (fun i => f (s ^ deg b i).val) := by
    rw [ey,pt]
    congr 1
    funext i
    rw [←map_zpow]
    rfl
  have hd : desc y.val := by
    rw [ey']
    constructor
    · intro i j
      rw [←mem_separableClosure_iff]
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
        exact IntermediateField.algebraMap_mem _ _
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact zero_mem _
    · intro g i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,hb]
        exact (g.commutes _).symm
      · rw [Matrix.diagonal_apply_ne _ ((σ g).injective.ne hij), Matrix.diagonal_apply_ne _ hij,
          map_zero]
  have hm' : ICv.good S y := (hg y).mp hy
  have inH (v : P) : ICv.mp (emb (V v)) y ∈ H v := by
    exact (hl v _).mpr ⟨ICv.go _ hm', subset_closure ⟨y.val,hd,fun _ _ => rfl⟩⟩
  let z := fun v => (⟨_,inH v⟩ : H v)
  have ereg (x : M B) : ∀ᶠ v in cofinite, ∀ i j, inc v (x i j) ∈ O v := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [WP.integralAt V hv (WP.poles p F) (x i j)] with v ht
    change Valued.v (↑(WithVal.toVal (V v).valuation (x i j)) : E v) ≤ 1
    rwa [Valued.valuedCompletion_apply, WithVal.valued_toVal, (V v).valuation_le_one_iff]
  have hz : ∀ᶠ v in cofinite, z v ∈ K v := by
    filter_upwards [ereg y.val,ereg y.inv] with v hu hu'
    exact (hk v _).mpr fun i j => ⟨hu i j,hu' i j⟩
  let θ : A := ⟨z,hz⟩
  have he (v : P) (i j : I) : (θ v).val.val i j = inc v (y.val i j) := rfl
  refine ⟨θ,(hQ _).mpr ⟨y.val,hd,he⟩,?_⟩
  intro v
  ext i j
  rw [he,ey']
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ hij]
    exact map_zero (emb (V v))

end
end UniformDiag
