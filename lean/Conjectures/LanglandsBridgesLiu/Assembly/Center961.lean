import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice
namespace LiuGlobalTransfer
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 160000
def QuasiCenter : Prop := (by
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
  ∃ m:ℕ,
  let Λ:=Multiplicative (Fin m → ℤ)
  ∃ (deg:A →* Λ) (z:Λ →* Subgroup.center A) (T₀:Set (Subgroup.center A)),
  IsLocallyConstant deg ∧
  (∀ b:A,rat b → deg b=1) ∧
  (∀ x:A,(∀ v,x v ∈ K v) → deg x=1) ∧
  Function.Injective (fun t:Λ => deg (z t).val) ∧
  IsCompact T₀ ∧ (∀ c∈T₀,deg c.val=1) ∧
  ∀ a:Subgroup.center A, ∃ b c:Subgroup.center A, ∃ t:Λ,
    rat b.val ∧ c∈T₀ ∧ a=b*c*z t)

theorem quasiCenter : QuasiCenter := by
  classical
  intro p n r hp F hf alg ff I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc eqs deg fix hn heq gm op equiv hv H K A rat rad hh hk B₁ N reg top Q hQ disc
  let tw := fun (g : Γ) (x : M B) => (1 : M B) *
    (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * 1
  let ds := fun x : M B => (∀ i j, IsSeparable F (x i j)) ∧ ∀ g : Γ, tw g x = x
  have hds : ds = desc := by
    funext a
    apply propext
    apply and_congr_right
    intro _
    constructor
    · intro h g i j
      have he := congrArg (fun x : M B => x (σ g i) (σ g j)) (h g)
      simpa [tw] using he.symm
    · intro h g
      ext i j
      simpa [tw] using (h g (σ g⁻¹ i) (σ g⁻¹ j)).symm
  have hsep : ∀ (g : Γ) (x : (M B)ˣ), x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F (tw g x.val i j) := by
    intro g x _ hx i j
    simpa [tw] using (hx (σ g⁻¹ i) (σ g⁻¹ j)).map g.toAlgHom g.injective
  have hmul : ∀ g h : Γ, ∀ x ∈ G, tw (g*h) x.val = tw g (tw h x.val) := by
    intro g h x _
    ext i j
    simp [tw]
    rfl
  have hj : ∀ v, eqs (1 : (M (E v))ˣ) := fun v => ((hh v 1).mp (H v).one_mem).1
  have ho : ∀ᶠ v in Filter.cofinite, ∀ a b, (1 : M (E v)) a b ∈ O v ∧
      (1 : M (E v)) a b ∈ O v := by
    filter_upwards with v a b
    unfold M
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  let lc := fun v => closure {a : M (E v) | ∃ b, ds b ∧ ∀ i j, a i j = inc v (b i j)}
  have hloc : lc = loc := by unfold lc; rw [hds]
  have hH : ∀ v g, g ∈ H v ↔ eqs g ∧ (1 : M (E v))*g.val*1 ∈ lc v := by
    intro v g
    rw [hloc, one_mul, mul_one, hh]
  let rt := fun x : A => ∃ y, ds y ∧ ∀ v, (x v).val.val =
    (1 : M (E v)) * (Matrix.of fun a b => inc v (y a b)) * 1
  have hrat : rat = rt := by
    funext x
    unfold rt rat
    rw [hds]
    simp only [one_mul, mul_one]
    apply propext
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    constructor
    · exact fun h v => Matrix.ext (h v)
    · exact fun h v i j => congrArg (fun a : M (E v) => a i j) (h v)
  rw [hrat]
  exact Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice p n r F S w D G (fun _ => 1) V σ hn heq gm op equiv
    (IsLocallyConstant.const _) hsep hmul hv (fun _ => 1) H K hj ho hH hk

#print axioms quasiCenter
end LiuGlobalTransfer
