import Mathlib
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.AwayUR
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.FieldUR
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.TopologyUR
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.PoleUR
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.UniformDiag

open UniformRad Filter Topology

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction : (by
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
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∀ Q : Subgroup A, (∀ x, x∈Q ↔ rat x) → DiscreteTopology Q →
    let stepAt := fun (v₀ : P) (s : Fˣ) (a : X) (t : A) =>
      (∀ v, v ≠ v₀ → t v = 1) ∧
      (t v₀).val.val = Matrix.diagonal (fun i : I =>
        inc v₀ (algebraMap F B (↑(s ^ (-(deg a i))) : F)))
    ∀ (v₀ : P) (s : Fˣ), (↑(s⁻¹) : F) ∉ v₀.val →
      ∀ (L : Subgroup A), IsOpen (L : Set A) →
      ∀ (C : Set A), IsCompact C → ∀ b : B₁,
      ∃ m : ℕ, ∀ a : X, fix a →
        (∀ i j : I, deg b.val j < deg b.val i →
          (m : ℤ) ≤ deg a i - deg a j) →
        ∀ t : A, stepAt v₀ s a t → ∀ y ∈ C, ∀ u : A, N b u →
          ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*(t*y) = δ*(t*y)*j) := by
  classical
  intro p n r hpr F _ _ _ I J X M pair ev T Z coord pin model B Γ P S w D G V σ
    E O inc desc loc eqs deg fix hn hg hm ho hp hv H K A rat rad hl hk B₁ N hreg hK Q hQ hQd
    stepAt v₀ s hs L hL C hC b
  obtain ⟨_,_,_,D₀,_,_,_,_,_,hfac,_⟩ :=
    Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages p n r F S w D G V σ hn hg hm ho hp hv H K hl hk
  obtain ⟨hD,hN,hcover⟩ := hfac b
  obtain ⟨T₀,W,hW,hInt,hbox⟩ := uniformBox K (fun v => (hK v).1) hC hD L hL
  obtain ⟨f,hf,hsmall⟩ := UR.pole (p:=p) v₀ T₀
  obtain ⟨θ,hθ,hθe⟩ := UniformDiag.diagPoint p n r F S w D G V σ hn hg hm ho hp hv H K hl hk Q hQ f b.val b.property.1
  let d := deg b.val
  have hθ' (v:P) : (θ v).val.val = Matrix.diagonal (fun i => (unitInc (V v) f).val ^ d i) := by
    rw [hθe v]
    exact congrArg Matrix.diagonal (funext fun i => unitInc_zpow (V v) f (d i))
  have awayAll : ∀ᶠ m : ℕ in atTop, ∀ v ∈ T₀, v ≠ v₀ →
      ∀ z ∈ D₀ b, (θ v)^m * z v * ((θ v)^m)⁻¹ ∈ W v := by
    apply (eventually_all_finset T₀).mpr
    intro v hvT
    by_cases h : v = v₀
    · exact Eventually.of_forall fun _ he => (he h).elim
    letI : IsDiscreteValuationRing v.val := v.property
    have hc : IsCompact ((fun z : A => z v) '' (D₀ b : Set A)) :=
      hD.image (RestrictedProduct.continuous_eval v)
    obtain ⟨m,hm⟩ := away d _ (W v) hc (hW v) _
      (unitInc_tendsto v.val (V v) (hv v) f (hsmall v hvT h)) (θ v) (hθ' v)
    filter_upwards [eventually_ge_atTop m] with l hl'
    exact fun _ z hz => hm l hl' (z v) ⟨z,hz,rfl⟩ (hN z hz v)
  obtain ⟨m,hm'⟩ := awayAll.exists
  let τ : A := θ^m
  have hτ : τ ∈ Q := Q.pow_mem hθ m
  let tf (v:P) := (unitInc (V v) f)^m
  have hτe (v : P) : (τ v).val.val = Matrix.diagonal (fun i => (tf v).val ^ d i) :=
    diagPowSame (θ v) _ d (hθ' v) m
  let C₀ := (fun z : A => (τ v₀) * z v₀ * (τ v₀)⁻¹) '' (D₀ b : Set A)
  have hc₀ : IsCompact C₀ := hD.image (((RestrictedProduct.continuous_eval v₀).const_mul _).mul_const _)
  letI : IsDiscreteValuationRing v₀.val := v₀.property
  obtain ⟨k,hk₀⟩ := local_contraction d C₀ (W v₀ ∩ (K v₀:Set (H v₀))) hc₀
    (Filter.inter_mem (hW v₀) ((hK v₀).1.mem_nhds (K v₀).one_mem)) _
    (unitInc_tendsto v₀.val (V v₀) (hv v₀) s hs)
  refine ⟨k,?_⟩
  intro a _ ha t ht y hy u hu
  have hti : ((t v₀)⁻¹).val.val = Matrix.diagonal (fun i => (unitInc (V v₀) s).val ^ deg a i) := by
    have he : (t v₀).val.val = Matrix.diagonal (fun i => (unitInc (V v₀) s).val ^ (-(deg a i))) := by
      rw [ht.2]
      exact congrArg Matrix.diagonal (funext fun i => unitInc_zpow (V v₀) s (-(deg a i)))
    simpa only [neg_neg] using diag_inv (t v₀) (unitInc (V v₀) s) (fun i => -(deg a i)) he
  have hu' : N b (τ⁻¹*u*τ) := by
    intro v
    change UniformRad.rad d ((τ v)⁻¹*u v*τ v)
    simpa only [inv_inv] using rad_conj (τ v)⁻¹ (tf v) (fun i => -d i)
      (diag_inv (τ v) (tf v) d (hτe v)) (d:=d) (z:=u v) (hu v)
  obtain ⟨δ,hδ,hdn,z,hz,e⟩ := hcover _ hu'
  let z' : A := τ*z*τ⁻¹
  have hr (v:P) : UniformRad.rad d (z' v) :=
    rad_conj (τ v) (tf v) d (hτe v) (d:=d) (z:=z v) (hN z hz v)
  have hv0 : (t⁻¹*z'*t) v₀ ∈ W v₀ ∩ (K v₀ : Set (H v₀)) := by
    change (t v₀)⁻¹ * z' v₀ * t v₀ ∈ _
    simpa only [inv_inv] using hk₀ (deg a) ha _ hti (z' v₀) ⟨z,hz,rfl⟩ (hr v₀)
  have off (v : P) (hne:v ≠ v₀) : (t⁻¹*z'*t) v = z' v := by
    change (t v)⁻¹ * z' v * t v = _
    rw [ht.1 v hne, inv_one,one_mul,mul_one]
  have hj : y⁻¹ * (t⁻¹*z'*t) * y ∈ L := by
    refine hbox _ ?_ ?_ y hy
    · intro v hvT
      by_cases h : v = v₀
      · subst v
        exact hv0.1
      rw [off v h]
      exact hm' v hvT h z hz
    · intro v hvT
      by_cases h : v = v₀
      · subst v
        exact hv0.2
      rw [off v h]
      have htf : Valued.v (tf v).val ≤ 1 := by
        dsimp only [tf]
        rw [Units.val_pow_eq_pow_val, map_pow]
        exact pow_le_one₀ zero_le (unitInc_le v.val (V v) (hv v) f (hf v h))
      exact conj_mem (K v) (hk v) (τ v) (tf v) d (hτe v) htf (z:=z v) (hInt z hz v hvT) (hN z hz v)
  refine ⟨τ*δ*τ⁻¹,Q.mul_mem (Q.mul_mem hτ ((hQ δ).mpr hδ)) (Q.inv_mem hτ),
    fun v => rad_conj (τ v) (tf v) d (hτe v) (d:=d) (z:=δ v) (hdn v), _,hj,?_⟩
  have he : u = (τ*δ*τ⁻¹)*z' := by
    dsimp only [z']
    calc
      u = τ*(τ⁻¹*u*τ)*τ⁻¹ := by group
      _ = _ := by rw [e]; group
  rw [he]
  group

