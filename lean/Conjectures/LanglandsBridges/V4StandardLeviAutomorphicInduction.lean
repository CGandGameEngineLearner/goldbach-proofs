import Mathlib
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.Height
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.Specialization

/-!
Formal Eisenstein induction over a function field.

The height gives a well-defined Laurent series over the rational flags with
a nonzero leading coefficient at a suitable argument. Spherical translation
acts by Laurent polynomials, with the required eigenvalues at one. At one
good place a finite set detects all values, also modulo their span. This
gives finite generation over the Laurent-polynomial ring, so specialization
produces a nonzero complex vector. The same detection after averaging at a
place outside any fixed level establishes admissibility.
-/

section
namespace EisSum
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection
open EisRep EisSat EisSeries USieg
open scoped Classical

variable {n r : ℕ} {F k : Type} [Field F] [Field k]
    {ι : k ≃+* ℂ} {w u : Fin n → Lattice r} {h : Lattice r}
    {V : Place F → ValuationSubring (TMA.B F)} {τ : TMA.G F →* Equiv.Perm (Fin n)}
    {W : Set (TMA.G F)} {U : Set (Place F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))} {K : ∀ v, Subgroup ↥(H v)}
    {L : Subgroup (TMA.U (Fin n) k)} {ρ : TMA.G F → L}
    {D : Finset (Lattice r × Lattice r)}
    {Q₀ P J : Subgroup (Ad K)}

theorem global_form (ho : ∀ v, IsOpen (K v : Set (H v)))
    (hK : ∀ v, IsCompact (K v : Set (H v))) (hu : Uᶜ.Finite)
    (hd : ∀ I : Set (Place F), Iᶜ.Finite → ∃ v ∈ I, EisFlag.Detect Q₀ K v)
    (a : Ad K → ℤ) (S : Ad K → ℂ)
    (hf : Proper Q₀ P a)
    (hp : ∀ b∈P, ∀ x, a (b*x) = a b + a x) (hz : ∀ b∈Q₀ ⊓ P, a b = 0)
    (hr : ∀ x b : Ad K, (∀ v, b v ∈ K v) → a (x*b) = a x)
    (hJ : IsOpen (J : Set (Ad K))) (hjk : ∀ b∈J, ∀ v, b v ∈ K v)
    (hgood : ∀ b : Ad K, (∀ v∈U, b v∈K v) → (∀ v∉U, b v=1) → b∈J)
    (hs : ∀ b∈Q₀ ⊓ P, ∀ x, S (b*x) = S x) (hsj : ∀ b∈J, ∀ x, S (x*b) = S x)
    (hne : ∃ x, S x ≠ 0 ∧ ∀ q ∈ Q₀, q ∉ P → a x < a (q*x))
    (he : sat ι w u h V τ W U H K L ρ D (HeckeCoeff K a S)) :
    ∃ (f : Ad K → ℂ) (N : Submodule ℂ (Ad K → ℂ)),
      N ≤ span f ∧ f ∉ N ∧ (∀ g ∈ N, ∀ b, tr b g ∈ N) ∧
      (∀ q∈Q₀, ∀ x, f (q*x) = f x) ∧
      (∀ b : Ad K, (∀ v∈U, b v∈K v) → (∀ v∉U, b v=1) → tr b f = f) ∧
      (∀ g∈span f, IsLocallyConstant (fun b => tr b g) ∧ (g ∉ N → span g ⊔ N=span f)) ∧
      (∀ I : Subgroup (Ad K), IsOpen (I : Set (Ad K)) →
        ∃ Y : Submodule ℂ (Ad K → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ span f, (∀ j ∈ I, tr j g = g) → g ∈ Y) ∧
      sat ι w u h V τ W U H K L ρ D (leviEig K f) := by
  let _ : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨ho⟩
  let _ : IsTopologicalGroup (Ad K) := inferInstance
  let r := series Q₀ P hf S
  have hq' (q) (hq : q ∈ Q₀ ⊓ P) (x) : a (q*x) = a x := by
    rw [hp q hq.2,hz _ hq,zero_add]
  have hq : ∀ q∈Q₀, ∀ x, r (q*x) = r x := left_invariant Q₀ P hf hq' hs
  have hj : ∀ j∈J, ∀ x, r (x*j) = r x :=
    fun j hj => right_invariant Q₀ P hf (fun x => hr x j (hjk j hj)) (hsj j hj)
  have hn : ∃ x, r x ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hne
    exact ⟨x,has_value Q₀ P hf hq' hs x hx hx'⟩
  have hev : sat ι w u h V τ W U H K L ρ D (eigenSeries K r) := by
    apply he.mono
    rintro v _ R e ⟨φ,d,rfl,hφ⟩
    exact hecke Q₀ P hf R (RestrictedProduct.mulSingle K v) φ d hφ
  obtain ⟨v,hv,hdet⟩ := hd U hu
  have hi (w) (hw : w ∈ U) (b) (hb : b ∈ K w) : RestrictedProduct.mulSingle K w b ∈ J :=
    hgood _ (single_good K hw hb).1 (single_good K hw hb).2
  have hfg := finite_values hv hdet hJ (hi v hv) hq hj hev
  obtain ⟨g,hg,hge⟩ := specialize_sat hn hfg hev
  let f := g ∘ r
  have hqf : ∀ q ∈ Q₀, ∀ x, f (q*x) = f x :=
    fun q h x => congrArg g (hq q h x)
  have hjf : ∀ b ∈ J, tr b f = f := fun b h => funext fun x => congrArg g (hj b h x)
  have hsm : IsLocallyConstant (fun b => tr b f) :=
    smooth f J hJ (fun b h x => congrFun (hjf b h) x)
  obtain ⟨N,hN,hfN,hsN,hirr⟩ := EisRep.quotient f hg hsm
  refine ⟨f,N,hN,hfN,hsN,hqf,fun b hb hb' => hjf b (hgood b hb hb'),hirr,?_,hge⟩
  refine admissible K ho hK Q₀ U hu (fun I _ => hd I) f hsm hqf
    (fun w hw b hb => hjf _ (hi w hw b hb)) ?_
  intro w hw b R hR
  obtain ⟨e,he⟩ := (sat_all hge w hw b).2 R hR
  refine ⟨e,fun x => ?_⟩
  have he' := congrFun he x
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he'
  exact he'

end
end EisSum
end

theorem EisSum.eigen_eq {n : ℕ} {F : Type} [Field F]
    {V : ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    (K : ∀ v, Subgroup ↥(H v)) (f : USieg.Ad K → ℂ)
    (v : ResearchSupport.Defs.Ramanujan.Place F) (R : Finset (H v)) (e : ℂ)
    (d : DecidableEq (ResearchSupport.Defs.Ramanujan.Place F)) :
    EisSat.leviEig K f v R e ↔
    (∑ y∈R, fun x => f (x * @RestrictedProduct.mulSingle _ _ _ _ K d _ _ v y)) = e • f := by
  classical
  have hd : d = (fun a b => Classical.propDecidable (a=b)) :=
    Subsingleton.elim _ _
  rw [hd]
  rfl

set_option maxHeartbeats 3400000 in
theorem Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction : (by
  classical
  exact
  ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:= Fin n
  let J:= Fin r
  let X:= J → ℤ
  let M:= fun R:Type => Matrix I I R
  let pair:= fun a b:X => ∑ i,a i * b i
  let ev:= fun {R:Type} [Field R] (t:J → Rˣ) (x:X) => ∏ i,t i ^ x i
  let T:= fun {R:Type} [Field R] (w:I → X) (t:J → Rˣ) =>
  Matrix.diagonal fun i => (ev t (w i)).val
  let Z:= Bool × I × I
  let coord:= fun {R:Type} (a b:M R) (i:Z) =>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:= fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I → X) a (t:M R) => t ≠ 0∧
  (∀ i j,t i j ≠ 0 → m i - m j=a)∧
  ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
  (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
  (fun i => Polynomial.C (coord (1:M R) 1 i) +
  (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:= fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I → X) (D:Finset (X × X)) =>
  let van:= fun f:MvPolynomial Z R =>
  ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:= fun a:X => a ≠ 0∧∃ A,pin G w a A
  (∀ f h,van (f*h) → van f ∨ van h)∧
  (∀ g:(M R)ˣ,(∀ f,van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G)∧
  (∀ N:Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥)∧
  (∀ a:X,∃ e:I → ℤ,∀ j,a j=∑ i,e i * w i j)∧
  (∀ t:(J → Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J → Rˣ),Commute g.val (T w t)) → ∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D ↔ (root a∧pair a b=2∧
  ∃ g∈G,∀ t:(J → Rˣ),g.val * T w t * g.inv =
  T w (fun i => t i / ev t a ^ b i)))
  let B:= AlgebraicClosure F
  let Γ:= B ≃ₐ[F] B
  let P:= {v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:= fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
  let c:= fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
  let geom:= {g:Γ | ∀ x,c x → g x=x}
  let W:= {g:Γ | ∃ d:ℕ,(∀ x,c x → g x=x ^ (p ^ d)) ∨
  (∀ x,c x → (g⁻¹) x=x ^ (p ^ d))}
  ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I → X) (D:Finset (X × X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
  (V:P → ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
  let E:= fun v:P => (V v).valuation.Completion
  let O:= fun v:P => (Valued.v (R:= E v)).valuationSubring
  let inc:= fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
  let desc:= fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  let loc:= fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
  let act:= fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:= fun g => σ g=1
  let eqs:= fun {R:Type} [Field R] (g:(M R)ˣ) =>
  ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
  let deg:= fun (a:X) i => pair (w i) a
  let pos:= D.filter fun d => 0 < pair d.1 h
  let fix:= fun a => ∀ g i,deg a (σ g i)=deg a i
  let simple:= fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1 ≠ a.1 + b.1
  D ≠ ∅ → p ≠ l → 0 < n → (∀ g,g∈G ↔ eqs g) →
  model B G w D → model k L u (D.image Prod.swap) →
  (∀ d∈D,pair d.1 h ≠ 0) →
  IsOpen (σ.ker:Set Γ) → fix h →
  (∀ g:Γ,(C g ↔ τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
  ((∀ i,w (σ g i)=w i) → C g)) →
  (∀ d,simple d → ∀ t,pin L u d.2 t → ∀ g,
  (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
  (∀ d,simple d → ∀ t,pin G w d.1 t → ∀ g,
  (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j,t (σ g i) (σ g j)=t i j) →
  ∀ (b c:X) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ),
  let wt:=fun i=>pair b (u i)
  let D₀:=D.filter fun d=>pair b d.2=0
  let cut:=fun v (x:(M (E v))ˣ)=> (eqs x∧x.val∈loc v)∧
  ∀ i j,deg c i ≠ deg c j → x.val i j=0
  fix c → (∀ g i,wt (τ g i)=wt i) →
  (∀ d∈pos,0 ≤ pair d.1 c∧0 ≤ pair b d.2) →
  (∀ d∈D,pair d.1 c=0 ↔ pair b d.2=0) →
  (∀ x,x∈G₀ ↔ (x∈G∧(∀ i j,deg c i ≠ deg c j → x.val i j=0))) →
  (∀ x,x∈L₀ ↔ (x∈L∧(∀ i j,wt i ≠ wt j → x.val i j=0))) →
  model B G₀ w D₀ → model k L₀ u (D₀.image Prod.swap) →
  D₀ ≠ D →
  ∀ (ρ:Γ→L) (ψ:Γ→L₀) (a:L),
  (∀ g∈W,(ψ g).val.val=a.val.val * (ρ g).val.val * act g a.val.inv) →
  let U:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  (∀ v,(V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
  let occurs:=fun (test:∀ v,(M (E v))ˣ→Prop) (D:Finset (X×X)) (L:Subgroup (M k)ˣ)
  (ρ:Γ→L) (cusp:Prop)=>
  let pos:=D.filter fun d=>0 < pair d.1 h
  ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let A:= RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  let rat:= fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
  let tr:= fun (a:A) (f:A → ℂ) (x:A) => f (x*a)
  let span:= fun f => Submodule.span ℂ (Set.range fun a => tr a f)
  let rad:= fun b (x:A) => ∀ v i j,deg b i ≤ deg b j →
  (x v).val.val i j=(1:M (E v)) i j
  (∀ v g,g∈H v ↔ test v g)∧
  (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  ∃ (f:A → ℂ) (N:Submodule ℂ (A → ℂ)),
  N ≤ span f∧f ∉ N∧(∀ g∈N,∀ a,tr a g∈N)∧(∀ b,rat b → ∀ x,f (b*x)=f x)∧
  (∀ a:A,(∀ v∈U,a v∈K v) → (∀ v ∉ U,a v=1) → tr a f=f)∧
  (∀ g∈span f,IsLocallyConstant (fun a => tr a g)∧(g ∉ N → span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A) → ∃ Y:Submodule ℂ (A → ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g) → g∈Y)∧
  (cusp → N=⊥∧
  (∀ b,fix b → (∃ d∈D,pair d.1 b ≠ 0) → ∀ x:A,∃ R:Finset A,
  R.Nonempty∧(∀ y∈R,rad b y)∧∀ z,rad b z → (∑ y∈R,f (y*z*x))=0))∧
  ∀ v∈U,
  let fr:= fun g:(V v).decompositionSubgroup F =>
  ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
  let base:= closure (Set.range fun x:F => inc v (algebraMap F B x))
  let unif:= fun t:E v => t∈base∧t ≠ 0∧(∀ x∈base,
  (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base,y∈O v∧x=t*y)
  (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g → g.val∈W∧∀ t,unif t →
  let upper:= fun (b:H v) (e:X) => ∀ i j,deg h i ≤ deg h j →
  b.val.val i j=if i=j then t ^ deg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
  ∃ (z:J → kˣ) (φ:H v → ℂ),
  (∃ a b:L,let s:= a.val.val * T u z * act g.val a.val.inv
  (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
  (∀ b e,upper b e →
  ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
  (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e)))∧
  ∀ b:H v,
  let reps:= fun R:Finset (H v) =>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
  ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
  ∃! y:↥R,y.val⁻¹ * a∈K v
  (∃ R,reps R)∧∀ R,reps R →
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) f) = (∑ y∈R,φ y) • f
  occurs cut D₀ L₀ ψ True →
  occurs (fun v x=>eqs x∧x.val∈loc v) D L ρ False) := by
  classical
  intro p l n r hp hl F k iF aF fF ik ak alg ick ι I J X M pr ev T Z cd pin md B Γ P q
      cst gm W S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix si
      nd pl hn hg hm hm' hr ho hf hdual hpL hpG b c G1 L1 wt D1 cut hfix hwt hpos hzero
      hG1 hL1 hgm1 hlm1 hneq ρ ψ a htwist U hv hu occurs hsrc
  obtain ⟨H₀,K₀,hH₀,hk₀,f₀,N₀,_,hf₀,_,hrat,hgood,hsm,hadm,hcusp,hs⟩ := hsrc
  obtain ⟨H,K,hH,hk,hK⟩ := EisMod.groups p σ hg hv
  obtain ⟨hG₀,hhl₀⟩ := EisMod.splitLocal (c := c) hg hG1 hH₀
  have hbot : N₀ = ⊥ := (hcusp trivial).1
  have hne₀ : f₀ ≠ 0 := fun e => hf₀ (e.symm ▸ N₀.zero_mem)
  have hirr (g) (hmem : g ∈ EisRep.span f₀) (hne : g ≠ 0) :
      EisRep.span g = EisRep.span f₀ := by
    have hnot : g ∉ N₀ := by rw [hbot]; exact hne
    have hi : EisRep.span g ⊔ N₀ = EisRep.span f₀ := (hsm g hmem).2 hnot
    rwa [hbot,sup_bot_eq] at hi
  have hsmooth := (hsm f₀ (EisRep.mem_span f₀)).1
  have hc (v : P) : EisSat.Cut (H v) (H₀ v) (deg c) :=
    EisSat.makeCut (V:=V v) (c:=c) hg hm hfix (hH v) (hH₀ v)
  have hi : ∀ v∈U, ∀ γ∈(V v).inertiaSubgroup F, σ γ.val = 1 :=
    fun v h γ hγ => (h γ hγ).1
  have hdom : SatakeData.Cartan.Dominant D h c :=
    fun d hd hp => (hpos d (Finset.mem_filter.mpr ⟨hd,hp⟩)).1
  have hsub : D1 ⊆ D := Finset.filter_subset _ _
  have hL : L1 ≤ L := fun x hx => ((hL1 _).mp hx).1
  have hD : D1 = D.filter (fun d => SatakeData.pairing d.1 c = 0) := by
    ext d
    simp only [D1,Finset.mem_filter]
    exact and_congr_right fun ha => (hzero d ha).symm
  have hperm := fun g : Γ => (hdual g).2.1
  obtain ⟨δ,Δ,hδ,hΔ,hΔq,hΔs,hδe⟩ :=
    EisMod.modulus p hm hr hperm hfix hdom hD hG₀ hgm1 hv hhl₀ hk₀
  obtain ⟨Q,hQ,_⟩ := EisMod.getQ p σ hv hk hK
  have hKo := fun v => (hK v).1
  have hKc := fun v => (hK v).2
  have hdet := EisFlag.detect p hg hm ho hperm ⟨h,hf,hr⟩ hv hH hk hKc Q hQ hKo
  obtain ⟨v₀,_,_⟩ := hdet U hu
  obtain ⟨d,hp',hz,hr',hfinite,hpeak⟩ := EisFlag.geometry p hg hm ho hv hH hk hKc Q hQ c hfix
  have hsat : EisSat.sat ι w u h V τ W U H₀ K₀ L1 ψ D1 (EisSat.leviEig K₀ f₀) := by
    intro v hvery
    obtain ⟨hfr,ht,h₁⟩ := hs v hvery
    refine ⟨hfr,ht,fun g hg' => ⟨(h₁ g hg').1,fun t ht' => ?_⟩⟩
    obtain ⟨hiw,z,φ,hz,hφ,he⟩ := (h₁ g hg').2 t ht'
    refine ⟨hiw,z,φ,hz,hφ,fun b => ⟨(he b).1,fun R hR => ?_⟩⟩
    exact (EisSum.eigen_eq K₀ f₀ v R _ _).mpr ((he b).2 R hR)
  have htrans := EisSat.transfer p ι hn hg hm hm' hr ho hf hdual hpL hpG hv hi hH hk hk₀
    hL htwist hdom hsub hc (fun v => δ v) (EisSat.shift hc K d)
    (fun v _ => EisSat.delta_bi (δ v) (hδ v))
    (fun v _ => EisSat.shift_bi hc hk hk₀ hp' hr' v) (fun v _ => hδe v)
    (eig := EisSat.leviEig K₀ f₀) hsat
  obtain ⟨J₁,S₁,hJ,hjk,hju,hsq,hsj,hsec,he⟩ :=
    EisSat.section_exists p hc hk hk₀ hK hu hfix Q (fun q hq => (hQ q).mp hq)
      d hp' hr' δ Δ hΔ hΔq hΔs f₀ hrat
      (fun t ht ht' x => congrFun (hgood t ht ht') x) hsmooth
  have hnz := EisRep.nonzero hc hk hk₀ Q d hpeak v₀ S₁ Δ f₀ hsec hne₀ hsmooth hirr hadm
  obtain ⟨f,N,hN,hnf,ht,hfq,hfk,hsf,hfd,hes⟩ :=
    EisSum.global_form hKo hKc hu hdet d S₁ hfinite hp' hz hr' hJ hjk hju hsq hsj hnz
      (htrans.mono he)
  refine ⟨H,K,hH,hk,f,N,hN,hnf,ht,fun b hb => hfq b ((hQ b).mpr hb),hfk,hsf,hfd,
    fun h => h.elim,?_⟩
  intro v hvery
  obtain ⟨hfr,ht,h₁⟩ := hes v hvery
  refine ⟨hfr,ht,fun g hg' => ⟨(h₁ g hg').1,fun t ht' => ?_⟩⟩
  obtain ⟨hiw,z,φ,hz,hφ,he⟩ := (h₁ g hg').2 t ht'
  refine ⟨hiw,z,φ,hz,hφ,fun b => ⟨(he b).1,fun R hR => ?_⟩⟩
  exact (EisSum.eigen_eq K f v R _ _).mp ((he b).2 R hR)
