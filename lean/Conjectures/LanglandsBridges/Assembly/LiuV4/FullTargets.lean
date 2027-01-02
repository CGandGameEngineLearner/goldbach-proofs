import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetRootDatum
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspIntrinsicRoutes
import Conjectures.LanglandsBridges.Assembly.LiuV4.SixInputs
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspMeasuredChart
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspEveryVector
import Conjectures.LanglandsBridges.Assembly.LiuV4.RepCharts
import Conjectures.LanglandsBridges.Assembly.LiuV4.AllTargets
import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetCharts
import Conjectures.LanglandsBridges.Assembly.LiuV4.GivenFour
namespace LiuGlobalTransfer
set_option maxHeartbeats 85000000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 200000
def FullTargets (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k] [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    [IsAlgClosed k] (ι : k ≃+* ℂ) {m : ℕ} {G₀ : Subgroup (Dual.M k m)ˣ}
    (δ : LB4.Aut F →* Equiv.Perm (Fin m)) (r₀ : LB4.Aut F → G₀)
    (V : Dual.Places F → ValuationSubring (AlgebraicClosure F))
    (orig : Set (Dual.Places F)) : Prop := by
  classical
  exact
    ∀ n r : ℕ,
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v: ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v: P => Nat.card (IsLocalRing.ResidueField v.val)
    let c := fun x: B => ∃ d: ℕ, 0 < d ∧ x ^ (p ^ d)=x
    let geom := {g: Γ | ∀ x, c x → g x=x}
    let W := {g: Γ | ∃ d: ℕ, (∀ x, c x → g x=x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (σ τ: Γ →* Equiv.Perm I),
    ∀ (φ : G₀ →* L) (a : Γ → L),
    let ρ := fun g => φ (r₀ g) * a g
    let good := {v ∈ orig | ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1 ∧ a g.val = 1}
    let E := fun v: P => (V v).valuation.Completion
    let O := fun v: P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    Dual.RegularHom φ → Dual.Compatible W δ τ φ a → Dual.Cocy W τ a →
    (∀ i j, ContinuousOn (fun g => ι ((a g).val.val i j)) geom) →
    (∀ g ∈ W, Dual.TwSS τ g (a g).val.val) →
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    goodᶜ.Finite ∧ good ⊆ U ∧ Uᶜ.Finite ∧
    (∀ g ∈ W, ∀ b z u c t v,
      let x := (b : G₀).val.val * Matrix.diagonal (fun i => ((z : Fin m → kˣ) i).val) *
        PinEquivariant.act (δ g) b.val.inv
      let y := (c : L).val.val * Matrix.diagonal (fun i => ((t : I → kˣ) i).val) *
        PinEquivariant.act (τ g) c.val.inv
      ((u : G₀).val.val - 1)^m = 0 → u.val.val*x = x*PinEquivariant.act (δ g) u.val.val →
      (r₀ g).val.val = u.val.val*x →
      ((v : L).val.val - 1)^n = 0 → v.val.val*y = y*PinEquivariant.act (τ g) v.val.val →
      (ρ g).val.val = v.val.val*y →
      ∃ s : G₀, s.val.val = x ∧ (φ s * a g).val.val = y) ∧
    (∀ g ∈ W, ∀ u s, Dual.Jord δ g (r₀ g) u s → Dual.Jord τ g (ρ g) (φ u) (φ s * a g)) ∧
    ∃ (H: ∀ v, Subgroup (M (E v))ˣ) (K: ∀ v, Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v: Set (H v))) Filter.cofinite
    let rat := fun x: A => ∃ y, desc y ∧ ∀ v i j, (x v).val.val i j=inc v (y i j)
    let tr := fun (a: A) (f: A → ℂ) (x: A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let rad := fun b (x: A) => ∀ v i j, deg b i ≤ deg b j →
      (x v).val.val i j=(1: M (E v)) i j
    (∀ v g, g∈H v ↔ eqs g ∧ g.val∈loc v) ∧
    (∀ v, ∀ g: H v, g∈K v ↔ ∀ i j, g.val.val i j∈O v ∧ g.val.inv i j∈O v) ∧
    ∃ (f: A → ℂ) (N: Submodule ℂ (A → ℂ)),
      Form.RealizedQuotient K rat f N ∧ Form.RepCharts G σ V H K f N ∧
      N ≤ span f ∧ f ∉ N ∧ (∀ g∈N, ∀ a, tr a g∈N) ∧ (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ a: A, (∀ v∈U, a v∈K v) → (∀ v ∉ U, a v=1) → tr a f=f) ∧
      (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g ∉ N → span g ⊔ N=span f)) ∧
      (∀ J: Subgroup A, IsOpen (J: Set A) → ∃ Y: Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y) ∧
      (elliptic → (Parabolic.WeightTask ∨ Parabolic.InnerParabolicTask) → Parabolic.IntrinsicCusp G σ V H K rat f) ∧
      (elliptic → N=⊥ ∧ ∀ g ∈ span f,
      (∀ b, fix b → (∃ d∈D, pair d.1 b ≠ 0) → (∀ x: A, ∃ R: Finset A,
        R.Nonempty ∧ (∀ y∈R, rad b y) ∧ ∀ z, rad b z → (∑ y∈R, g (y*z*x))=0) ∧
        ∀ y ∈ G, desc y.val →
          Parabolic.MeasuredRadical rat (fun x : A => ∀ v,
            let C := ICv.mp (TMA.coeV (V v)) y⁻¹
            Parabolic.Radical (deg b) (C.inv * (x v).val.val * C.val)) f) ∧
      let Par:=fun (e:Fin n→ℤ) (x:M B)=>∀ i j,e i < e j → x i j=0
      let act:=fun (g:Γ) (x:M B)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
      ∀ (c:(M B)ˣ) (e:Fin n→ℤ),
      let chart:=fun x:M B=>c.inv*x*c.val
      (∀ i j,IsSeparable F (c.val i j)) →
      (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
      (∃ x∈G,¬Par e (chart x.val)) →
      (∀ g:Γ,∀ x∈G,Par e (chart x.val) ↔ Par e (chart (act g x.val))) →
      Parabolic.Vanishes g (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Parabolic.Radical e (C.inv * (x v).val.val * C.val)) ∧
      Parabolic.MeasuredRadical rat (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Parabolic.Radical e (C.inv * (x v).val.val * C.val)) f) ∧
      ∀ v∈U,
        let fr := fun g: (V v).decompositionSubgroup F =>
          ∀ x: V v, (V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base := closure (Set.range fun x: F => inc v (algebraMap F B x))
        let unif := fun t: E v => t∈base ∧ t ≠ 0 ∧ (∀ x∈base,
          (x∈O v ∧ (x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base, y∈O v ∧ x=t*y)
        (∃ g, fr g) ∧ (∃ t, unif t) ∧ ∀ g, fr g → g.val∈W ∧ ∀ t, unif t →
        let upper := fun (b: H v) (e: X) => ∀ i j, deg h i ≤ deg h j →
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x: H v, ∃ b e, upper b e ∧ ∃ a∈K v, x=b*a) ∧
        ∃ (z: J → kˣ) (φ: H v → ℂ),
          (∃ a b: L, let s := a.val.val * T u z * act g.val a.val.inv
            (b.val.val-1)^n=0 ∧ b.val.val*s=s*act g.val b.val.val ∧ (ρ g.val).val.val=b.val.val*s) ∧
          (∀ b e, upper b e →
            ∀ a∈K v, φ (b*a)=(∏ i, ι (z i).val ^ e i) *
              (Real.sqrt (q v: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))) ∧
          ∀ b: H v,
            let reps := fun R: Finset (H v) =>
              (∀ a∈R, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
              ∀ a: H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
                ∃! y: ↥R, y.val⁻¹ * a∈K v
            (∃ R, reps R) ∧ ∀ R, reps R →
              (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N

theorem fullTargets (root : RootedTask) (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k] [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    [IsAlgClosed k] (ι : k ≃+* ℂ) {m : ℕ} {G₀ : Subgroup (Dual.M k m)ˣ}
    (δ : LB4.Aut F →* Equiv.Perm (Fin m)) (r₀ : LB4.Aut F → G₀)
    (V : Dual.Places F → ValuationSubring (AlgebraicClosure F))
    (orig : Set (Dual.Places F)) (hpl : p ≠ l) (hm : 0 < m) (A : Dual.Stable G₀ δ)
    (hv : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F))=v.val)
    (pr : Dual.Param (Padic l) (LB4.Weil p F) (LB4.Geometric p F) δ r₀)
    (fin : origᶜ.Finite) (ur : ∀ v ∈ orig, ∀ g ∈ (V v).inertiaSubgroup F, r₀ g.val = 1) :
    FullTargets p l F k ι δ r₀ V orig := by
  classical
  unfold FullTargets
  intro n r I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L σ τ φ a ρ good E O inc desc loc act C eqs U deg pos fix simple
    hn eq gm lm reg op fx equiv pinL pinG hf₀ compat ca ct ss elliptic
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero
  obtain ⟨fg,sub,fu,matchSat,jord,H,K,hH,hK,f,N,ns,fn,nt,ratf,invar,lc,adm,cusp,spec⟩ :=
    crossTransfer root p l n r F k ι S w u D h G L V σ τ m G₀ δ r₀ orig φ a
      hpl hn eq gm lm reg op fx equiv pinL pinG hm A pr.1 pr.2.1 pr.2.2.2 fin ur hf₀ compat ca ct ss hv
  obtain ⟨two,unique,reflD,reduced⟩ := RootS.model_data (G:=G) (w:=w) (D:=D) gm
  obtain ⟨α,β,dual,stable,fixed,finite,opα,wt,ker⟩ :=
    Target.datum (G:=G) (w:=w) (u:=u) (D:=D) (σ:=σ) (τ:=τ) (h:=h)
      gm lm.2.2.2.1 (fun g => (equiv g).2.2.2.1) (fun g => (equiv g).2.1) fx
      (fun g => (equiv g).2.2.2.2) op
  have pins := fun a ha t ht g (hg : α g a.1 = a.1) =>
    pinG a ha t ht g (fun i => by
      rw [(wt g i).2]
      have ee := dual g a.1 (u i)
      rw [hg] at ee
      exact ee)
  have par := parabolicDone p F r D h α β two unique reflD reduced reg dual stable fixed finite opα
    n w G σ hn gm ⟨S,eq⟩ (fun g i => (wt g i).1) ker (fun g => (equiv g).2.1) pins
  refine ⟨fg,sub,fu,matchSat,jord,H,K,hH,hK,f,N,Form.realizeQuotient ⟨ns,fn,nt,ratf,lc,adm⟩,?_,ns,fn,nt,ratf,invar,lc,adm,by
      intro hel weights
      apply Parabolic.intrinsicRoutes weights p F r D h α β two unique reflD reduced reg dual stable fixed
        finite opα n w G σ hn gm S eq (fun g i => (wt g i).1) ker (fun g => (equiv g).2.1)
        pins V H K (fun v x hx => ((hH v x).mp hx).1) _ f
      intro c e chart hc ht hp hs
      obtain ⟨y,b,hy,sy,gy,_,fixb,_,noncent,compare⟩ := par c e hc ht hp hs
      have dy : desc y.val := by
        refine ⟨sy,?_⟩
        intro g i j
        have hh := congrArg (fun z : Matrix (Fin n) (Fin n) B => z (σ g i) (σ g j)) (gy g)
        simpa only [Matrix.of_apply,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] using hh.symm
      have measure := Parabolic.measuredChart p n r F S w D G V σ hn eq gm op
        (fun g => (equiv g).2.1) hv H K hH hK b fixb noncent c y e hy dy compare f N
        ⟨ns,fn,nt,ratf,lc,adm⟩ ((cusp hel).2 b fixb noncent)
      exact measure,fun hel => ⟨(cusp hel).1,fun g hg => ⟨fun b hb hd =>
    ⟨Parabolic.everyStandard V H K p (deg b) ((cusp hel).2 b hb hd) hg,by
      intro y hy dy
      exact Parabolic.measuredChart p n r F S w D G V σ hn eq gm op
        (fun g => (equiv g).2.1) hv H K hH hK b hb hd y⁻¹ y (deg b) hy dy
        (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩) f N ⟨ns,fn,nt,ratf,lc,adm⟩
        ((cusp hel).2 b hb hd)⟩,by
      intro Par act' c e chart hc ht hp hs
      obtain ⟨y,b,hy,sy,gy,_,fixb,_,noncent,compare⟩ := par c e hc ht hp hs
      have dy : desc y.val := by
        refine ⟨sy,?_⟩
        intro g i j
        have hh := congrArg (fun z : Matrix (Fin n) (Fin n) B => z (σ g i) (σ g j)) (gy g)
        simpa only [Matrix.of_apply,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] using hh.symm
      have measure := Parabolic.measuredChart p n r F S w D G V σ hn eq gm op
        (fun g => (equiv g).2.1) hv H K hH hK b fixb noncent c y e hy dy compare f N
        ⟨ns,fn,nt,ratf,lc,adm⟩ ((cusp hel).2 b fixb noncent)
      refine ⟨Parabolic.everyVector V H K p c e ?_ hg,measure⟩
      have hy' (v) : ICv.mp (TMA.coeV (V v)) y ∈ H v := by
        apply (hH v _).mpr
        exact ⟨ICv.go _ (show ICv.good S y from (eq y).mp hy),subset_closure ⟨y.val,dy,fun _ _ => rfl⟩⟩
      obtain ⟨z,hz⟩ := Parabolic.rationalAdele V H K (ZMod p) hv hK y hy'
      have al := ratf z ⟨y.val,dy,fun v i j => congrArg (fun x : (Matrix (Fin n) (Fin n) (E v))ˣ => x.val i j) (hz v)⟩
      exact Parabolic.adelicRadical V H K (S:=S) (G₀:=G) eq (fun v x hx => ((hH v x).mp hx).1)
        e (deg b) c y compare z hz f al ((cusp hel).2 b fixb noncent)⟩⟩,spec⟩
  exact Form.repCharts <| Form.inEveryChart p (S := S) op gm.2.1 eq (fun g => (equiv g).2.1) V hv H K hH hK f N
    ⟨ns,fn,nt,ratf,lc,adm⟩
#print axioms fullTargets
end LiuGlobalTransfer
