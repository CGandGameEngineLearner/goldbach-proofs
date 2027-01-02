import Mathlib
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction

/- The automorphic induction vector already carries all the specified
spherical eigenvalues.  Include it as a constant power series. Averaging
over the finite orbit of a translate under a smaller compact open group
puts it in the finite-dimensional space given by admissibility. -/
namespace EisPower
noncomputable section
open EisRep PowerSeries
open scoped Classical
variable {A : Type} [Group A]

def liftC : (A → ℂ) →ₗ[ℂ] (A → PowerSeries ℂ) where
  toFun f x := C (f x)
  map_add' f g := funext fun x => map_add C (f x) (g x)
  map_smul' c f := by
    funext x
    change C (c*f x) = c • C (f x)
    rw [map_mul,smul_eq_C_mul]

def shift (a : A) (φ : A → PowerSeries ℂ) (x : A) := φ (x*a)

def generated (φ : A → PowerSeries ℂ) : Submodule ℂ (A → PowerSeries ℂ) :=
  Submodule.span ℂ (Set.range fun a => shift a φ)

lemma lift_span {f : A → ℂ} {φ : A → PowerSeries ℂ} (h : φ ∈ generated (liftC f)) :
    ∃ g ∈ span f, liftC g = φ := by
  have hs : generated (liftC f) ≤ (span f).map liftC := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.mem_map.mpr ⟨tr a f,tr_mem f a,rfl⟩
  exact Submodule.mem_map.mp (hs h)

omit [Group A] in
lemma lift_ne {f : A → ℂ} (hf : f ≠ 0) : liftC f ≠ 0 := by
  intro h
  apply hf
  funext x
  exact C_injective ((congrFun h x : C (f x) = 0).trans C.map_zero.symm)

lemma lift_eigen {B : Type} (s : B → A) (f : A → ℂ) (R : Finset B) (e : ℂ)
    (he : (∑ y∈R, tr (s y) f) = e • f) :
    ∃ evl : PowerSeries ℂ, coeff 0 evl = e ∧
      ∀ x, (∑ y∈R, liftC f (x*s y)) = evl * liftC f x := by
  refine ⟨C e,coeff_zero_C e,fun x => ?_⟩
  have h := congrFun he x
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  change (∑ y∈R, C (tr (s y) f x)) = C e * C (f x)
  rw [←map_sum,h,map_mul]

variable [TopologicalSpace A]

lemma lift_smooth {f : A → ℂ}
    (hs : ∀ g ∈ span f, IsLocallyConstant (fun a => tr a g)) :
    ∀ φ∈generated (liftC f), IsLocallyConstant (fun a => shift a φ) := by
  intro φ hφ
  obtain ⟨g,hg,rfl⟩ := lift_span hφ
  exact (hs g hg).comp liftC

lemma finite_orbit {g : A → ℂ} (hs : IsLocallyConstant (fun a => tr a g))
    (B : Subgroup A) (hc : IsCompact (B : Set A)) :
    ∃ S : Finset A, S.Nonempty ∧ (∀ a∈S, a∈B) ∧
      ∀ b∈B, tr b (∑ a∈S, tr a g) = ∑ a∈S, tr a g := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hc
  let o := fun a : A => tr a g
  have hf : (o '' (B : Set A)).Finite := by
    have ht : IsLocallyConstant (fun a : B => o a.val) := fun X =>
      (hs X).preimage continuous_subtype_val
    exact ht.range_finite.subset (by rintro _ ⟨a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩)
  obtain ⟨T,ht,hb⟩ := Set.exists_subset_bijOn (B : Set A) o
  have hT : T.Finite := hb.finite_iff_finite.mpr hf
  let S := hT.toFinset
  have hs' (x) : x ∈ S ↔ x ∈ T := hT.mem_toFinset
  obtain ⟨a,ha,_⟩ := hb.surjOn (Set.mem_image_of_mem o B.one_mem)
  refine ⟨S,⟨a,(hs' a).mpr ha⟩,fun a ha => ht ((hs' a).mp ha),fun b h => ?_⟩
  have lift (a : A) (ha : a∈S) : ∃ y∈S, o y = o (b*a) := by
    have hm := B.mul_mem h (ht ((hs' a).mp ha))
    obtain ⟨y,hy,e⟩ := hb.surjOn (Set.mem_image_of_mem o hm)
    exact ⟨y,(hs' y).mpr hy,e⟩
  choose i hi he using lift
  have repr (a : A) (ha : a∈S) : tr b (o a) = o (i a ha) :=
    (tr_mul b a g).trans (he a ha).symm
  change trLin b (∑ a∈S, o a) = ∑ a∈S, o a
  rw [map_sum]
  refine Finset.sum_bij i hi ?_ ?_ (fun a ha => repr a ha)
  · intro a ha c hc e
    have he : tr b (o a) = tr b (o c) := (repr a ha).trans
      ((congrArg o e).trans (repr c hc).symm)
    have h' := congrArg (tr b⁻¹) he
    rw [tr_mul b⁻¹ b _,tr_mul b⁻¹ b _,inv_mul_cancel,tr_one,tr_one] at h'
    exact hb.injOn ((hs' a).mp ha) ((hs' c).mp hc) h'
  intro c hc
  have hm := B.mul_mem (B.inv_mem h) (ht ((hs' c).mp hc))
  obtain ⟨a,ha,he⟩ := hb.surjOn (Set.mem_image_of_mem o hm)
  have ha' := (hs' a).mpr ha
  refine ⟨a,ha',hb.injOn ((hs' _).mp (hi _ ha')) ((hs' c).mp hc) ?_⟩
  rw [←repr,he]
  exact (tr_mul b (b⁻¹*c) g).trans (congrArg o (mul_inv_cancel_left b c))

omit [Group A] [TopologicalSpace A] in
lemma average_basis (Y : Submodule ℂ (A → ℂ)) [FiniteDimensional ℂ Y] :
    ∃ (d : ℕ) (B : Fin d → A → PowerSeries ℂ), ∀ w∈Y, ∃ r : Fin d → PowerSeries ℂ,
      ∀ x : A, C (w x) = ∑ i, r i * B i x := by
  let b := Module.finBasis ℂ Y
  refine ⟨_,fun i => liftC (b i).val,fun w hw => ?_⟩
  let y : Y := ⟨w,hw⟩
  refine ⟨fun i => C (b.repr y i),fun x => ?_⟩
  have eq := congrArg (fun z : Y => z.val x) (b.sum_repr y)
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] at eq
  change (∑ i, b.repr y i * (b i).val x) = w x at eq
  change C (w x) = ∑ i, C (b.repr y i) * C ((b i).val x)
  rw [←eq,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul C _ _

variable [IsTopologicalGroup A]

lemma lift_average {f : A → ℂ} (K : Subgroup A) (ho : IsOpen (K : Set A))
    (hc : IsCompact (K : Set A))
    (hs : ∀ g ∈ span f, IsLocallyConstant (fun a => tr a g))
    (hadm : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g∈span f, (∀ j∈J, tr j g = g) → g∈Y) :
    ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ (d : ℕ) (B : Fin d → A → PowerSeries ℂ), ∀ φ∈generated (liftC f),
      ∃ (S : Finset A) (r : Fin d → PowerSeries ℂ), S.Nonempty ∧ (∀ a∈S, a∈J) ∧
        ∀ x, (∑ a∈S, φ (x*a)) = ∑ i, r i * B i x := by
  intro J hJ
  have hp : IsOpen (↑(K ⊓ J) : Set A) := ho.inter hJ
  have hk : IsCompact (↑(K ⊓ J) : Set A) := hc.inter_right (J.isClosed_of_isOpen hJ)
  obtain ⟨Y,hY,hy⟩ := hadm _ hp
  obtain ⟨d,B,hB⟩ := average_basis Y
  refine ⟨d,B,?_⟩
  intro φ hφ
  obtain ⟨g,hg,rfl⟩ := lift_span hφ
  obtain ⟨S,hn,hS,he⟩ := finite_orbit (hs g hg) _ hk
  have hsum : (∑ a∈S, tr a g) ∈ span f :=
    Submodule.sum_mem _ (fun a _ => span_stable hg a)
  obtain ⟨r,hr⟩ := hB _ (hy _ hsum he)
  refine ⟨S,r,hn,fun a ha => (hS _ ha).2,fun x => ?_⟩
  rw [←hr,Finset.sum_apply,map_sum]
  rfl

end

open ResearchSupport.Defs.Ramanujan USieg RestrictedProduct EisRep

lemma compact_box {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)}
    (hK : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) :
    IsCompact (EisFlag.box K : Set (Ad K)) := by
  let _ : ∀ v, CompactSpace ↥(K v : Set (H v)) := fun v =>
    isCompact_iff_compactSpace.mp (hK v).2
  have e : (EisFlag.box K : Set (Ad K)) =
      Set.range (structureMap (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun v => ⟨x v,hx v⟩,rfl⟩
    rintro ⟨y,rfl⟩ v
    exact (y v).property
  rw [e]
  exact isCompact_range (isOpenEmbedding_structureMap (fun v => (hK v).1)).continuous

open LiuWeyl.WY SatakeData
open scoped Classical

set_option maxHeartbeats 1000000 in
lemma convert_ad {F k : Type} [Field F] [Field k] {n r : ℕ}
    {ι : k ≃+* ℂ} {w u : Fin n → Lattice r} {h : Lattice r}
    {V : Place F → ValuationSubring (TMA.B F)} {τ : TMA.G F →* Equiv.Perm (Fin n)}
    {W : Set (TMA.G F)} {U : Set (Place F)}
    {H : ∀ v, Subgroup (M (TMA.E (V v)) n)ˣ} {K : ∀ v, Subgroup ↥(H v)}
    {L : Subgroup (M k n)ˣ} {ρ : TMA.G F → L} {D : Finset (Lattice r × Lattice r)}
    (hoc : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v)))
    (s : ∀ v, H v → Ad K) (rat : Ad K → Prop) (f : Ad K → ℂ) (hf : f ≠ 0)
    (hrat : ∀ b, rat b → ∀ x, f (b*x) = f x)
    (hgood : ∀ a : Ad K, (∀ v∈U, a v∈K v) → (∀ v∉U, a v=1) → tr a f = f)
    (hs : ∀ g∈span f, IsLocallyConstant (fun a => tr a g))
    (hadm : ∀ J : Subgroup (Ad K), IsOpen (J : Set (Ad K)) →
      ∃ Y : Submodule ℂ (Ad K → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g∈span f, (∀ j∈J, tr j g = g) → g∈Y)
    (he : EisSat.sat ι w u h V τ W U H K L ρ D
      (fun v R e => (∑ y∈R, tr (s v y) f) = e • f)) :
    ∃ Φ : Ad K → PowerSeries ℂ, Φ ≠ 0 ∧
    (∀ b, rat b → ∀ x, Φ (b*x) = Φ x) ∧
    (∀ a : Ad K, (∀ v∈U, a v∈K v) → (∀ v∉U, a v=1) → shift a Φ = Φ) ∧
    (∀ g∈generated Φ, IsLocallyConstant (fun a => shift a g)) ∧
    (∀ J : Subgroup (Ad K), IsOpen (J : Set (Ad K)) →
      ∃ (d : ℕ) (B : Fin d → Ad K → PowerSeries ℂ), ∀ φ∈generated Φ,
      ∃ (S : Finset (Ad K)) (r : Fin d → PowerSeries ℂ), S.Nonempty ∧ (∀ a∈S, a∈J) ∧
        ∀ x, (∑ a∈S, φ (x*a)) = ∑ i, r i * B i x) ∧
    EisSat.sat ι w u h V τ W U H K L ρ D (fun v R e =>
      ∃ evl : PowerSeries ℂ, PowerSeries.coeff 0 evl = e ∧
        ∀ x, (∑ y∈R, Φ (x * s v y)) = evl * Φ x) := by
  let _ : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨fun v => (hoc v).1⟩
  let _ : IsTopologicalGroup (Ad K) := inferInstance
  have ho' : IsOpen (EisFlag.box K : Set (Ad K)) := isOpen_forall_mem (fun v => (hoc v).1)
  refine ⟨liftC f,lift_ne hf,?_,?_,lift_smooth hs,
    lift_average _ ho' (compact_box hoc) hs hadm,?_⟩
  · intro b hb x
    exact congrArg PowerSeries.C (hrat b hb x)
  · intro a ha ha'
    exact congrArg liftC (hgood a ha ha')
  exact EisSat.sat.mono he (fun v _ R e h => lift_eigen (s v) f R e h)

end EisPower

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.V4StandardLeviEisensteinSeries : (by
  classical
  exact
  ∀(p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→X) (t:J→Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→X) a (t:M R)=>t≠0∧
  (∀i j,t i j≠0→ m i - m j=a)∧
  ∀f:MvPolynomial Z R,(∀x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→X) (D:Finset (X×X))=>
  let van:=fun f:MvPolynomial Z R=>
  ∀g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let root:=fun a:X=>a≠0∧∃A,pin G w a A
  (∀f h,van (f*h)→van f ∨ van h)∧
  (∀g:(M R)ˣ,(∀f,van f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀N:Subgroup G,N.Normal→(∀g∈N,(g.val.val-1)^n=0)→N=⊥)∧
  (∀a:X,∃e:I→ℤ,∀j,a j=∑ i,e i*w i j)∧
  (∀t:(J→Rˣ),∃g∈G,g.val=T w t)∧
  (∀g∈G,(∀t:(J→Rˣ),Commute g.val (T w t))→∃t,g.val=T w t)∧
  (∀a b:X,(a,b)∈D↔(root a∧pr a b=2∧
  ∃g∈G,∀t:(J→Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i)))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀ x,c x→ g x=x}
  let W:={g:Γ | ∃ d:ℕ,(∀x,c x→ g x=x^(p^d)) ∨
  (∀x,c x→(g⁻¹) x=x^(p^d))}
  ∀(S:Set (MvPolynomial Z ℤ)) (w u:I→X) (D:Finset (X×X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
  (V:P→ValuationSubring B) (σ τ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let desc:=fun a:M B=>(∀i j,IsSeparable F (a i j))∧∀g:Γ,∀i j,a (σ g i) (σ g j)=g (a i j)
  let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
  ∀f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let deg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀g i,deg a (σ g i)=deg a i
  let si:=fun d:X×X=>d∈pos∧∀a∈pos,∀b∈pos,d.1≠a.1 + b.1
  D≠∅→p≠l→0 < n→(∀g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→fix h→
  (∀g:Γ,(C g↔τ g=1)∧
  (∀x∈G,∃y∈G,∀i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀x∈L,∃y∈L,y.val=act g x.val)∧
  (∀i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀i,w (σ g i)=w i)→C g))→
  (∀d,si d→∀t,pin L u d.2 t→∀g,
  (∀i,pr (w (σ g i)) d.2=pr (w i) d.2)→act g t=t)→
  (∀d,si d→∀t,pin G w d.1 t→∀g,
  (∀i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀i j,t (σ g i) (σ g j)=t i j)→
  ∀(b c:X) (G1:Subgroup (M B)ˣ) (L1:Subgroup (M k)ˣ),
  let wt:=fun i=>pr b (u i)
  let D1:=D.filter fun d=>pr b d.2=0
  let cut:=fun v (x:(M (E v))ˣ)=>(eqs x∧x.val∈loc v)∧
  ∀i j,deg c i≠deg c j→x.val i j=0
  fix c→(∀g i,wt (τ g i)=wt i)→
  (∀d∈pos,0≤pr d.1 c∧0≤pr b d.2)→
  (∀d∈D,pr d.1 c=0↔pr b d.2=0)→
  (∀x,x∈G1↔(x∈G∧(∀i j,deg c i≠deg c j→x.val i j=0)))→
  (∀x,x∈L1↔(x∈L∧(∀i j,wt i≠wt j→x.val i j=0)))→
  md B G1 w D1→ md k L1 u (D1.image Prod.swap)→
  D1≠D→
  ∀(ρ:Γ→ L) (ψ:Γ→ L1) (a:L),
  (∀g∈W,(ψ g).val.val=a.val.val*(ρ g).val.val*act g a.val.inv)→
  let U:={v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  (∀v,(V v).comap (algebraMap F B)=v.val)→Uᶜ.Finite→
  let sat:=fun (H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v))
    (L:Subgroup (M k)ˣ) (ρ:Γ→ L) (D:Finset (X×X))
    (eig:∀v,Finset (H v)→ℂ→Prop)=>
  let pos:=D.filter fun d=>0 < pr d.1 h
  ∀v∈U,
  let fr:=fun g:(V v).decompositionSubgroup F=>
  ∀x:V v,(V v).valuation ((g⁻¹).val x.val - x.val^q v) < 1
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀x∈base,
  (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v))↔∃y∈base,y∈O v∧x=t*y)
  (∃g,fr g)∧(∃t,unif t)∧∀g,fr g→ g.val∈W∧∀t,unif t→
  let up:=fun (b:H v) (e:X)=>∀i j,deg h i≤deg h j→
  b.val.val i j=if i=j then t^deg e i else 0
  (∀x:H v,∃b e,up b e∧∃a∈K v,x=b*a)∧
  ∃(z:J→kˣ) (φ:H v→ℂ),
  (∃a b:L,let s:=a.val.val*T u z*act g.val a.val.inv
  (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
  (∀b e,up b e→
  ∀a∈K v,φ (b*a)=(∏ i,ι (z i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
  ∀b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
  ∀a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
  ∃! y:↥R,y.val⁻¹*a∈K v
  (∃R,reps R)∧∀R,reps R→
  eig v R (∑ y∈R,φ y)
  let occ:=fun (test:∀v,(M (E v))ˣ→Prop) (D:Finset (X×X)) (L:Subgroup (M k)ˣ)
  (ρ:Γ→ L) (cusp:Prop)=>
  ∃(H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,desc y∧∀v i j,(x v).val.val i j=inc v (y i j)
  let tr:=fun (a:A) (f:A→ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
  let rad:=fun b (x:A)=>∀v i j,deg b i≤deg b j→
  (x v).val.val i j=(1:M (E v)) i j
  (∀v g,g∈H v↔test v g)∧
  (∀v,∀g:H v,g∈K v↔∀i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  ∃(f:A→ℂ) (N:Submodule ℂ (A→ℂ)),
  N≤ span f∧f ∉ N∧(∀g∈N,∀a,tr a g∈N)∧(∀b,rat b→∀x,f (b*x)=f x)∧
  (∀a:A,(∀v∈U,a v∈K v)→(∀v ∉ U,a v=1)→tr a f=f)∧
  (∀g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g ∉ N→span g ⊔ N=span f))∧
  (∀J:Subgroup A,IsOpen (J:Set A)→∃Y:Submodule ℂ (A→ℂ),
  FiniteDimensional ℂ Y∧∀g∈span f,(∀j∈J,tr j g=g)→ g∈Y)∧
  (cusp→N=⊥∧
  (∀b,fix b→(∃d∈D,pr d.1 b≠0)→∀x:A,∃R:Finset A,
  R.Nonempty∧(∀y∈R,rad b y)∧∀z,rad b z→(∑ y∈R,f (y*z*x))=0))∧
  sat H K L ρ D fun v R e=>(∑ y∈R,tr (RestrictedProduct.mulSingle K v y) f)=e • f
  occ cut D1 L1 ψ True→
  ∃(H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,desc y∧∀v i j,(x v).val.val i j=inc v (y i j)
  (∀v g,g∈H v↔eqs g∧g.val∈loc v)∧
  (∀v,∀g:H v,g∈K v↔∀i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  let R1:=PowerSeries ℂ
  ∃Φ:A→R1,
  let tr:=fun (a:A) (f:A→R1) (x:A)=>f (x*a)
  let W1:=Submodule.span ℂ (Set.range fun a=>tr a Φ)
  Φ≠0∧(∀b,rat b→∀x,Φ (b*x)=Φ x)∧
  (∀a:A,(∀v∈U,a v∈K v)→(∀v∉U,a v=1)→tr a Φ=Φ)∧
  (∀f∈W1,IsLocallyConstant (fun a=>tr a f))∧
  (∀J1:Subgroup A,IsOpen (J1:Set A)→
    ∃(d:ℕ) (B1:Fin d→A→R1),∀f∈W1,∃(S:Finset A) (r:Fin d→R1),
    S.Nonempty∧(∀a∈S,a∈J1)∧∀x:A,(∑ a∈S,f (x*a))=∑ i,r i*B1 i x)∧
  sat H K L ρ D fun v R e=>
  ∃evl:R1,PowerSeries.coeff 0 evl=e∧
    ∀x:A,(∑ y∈R,Φ (x*RestrictedProduct.mulSingle K v y))=evl*Φ x) := by
  classical
  intro p l n r hp hl F k iF aF fF ik ak alg ick ι I J X M pr ev T Z cd pin md B Γ P q
      cst gm W S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix si
      nd pl hn hg hm hm' hr ho hf hdual hpL hpG b c G1 L1 wt D1 cut hfix hwt hpos hzero
      hG1 hL1 hgm1 hlm1 hneq ρ ψ a htwist U hv hu sat occ hocc
  have amb : occ (fun v x => eqs x ∧ x.val ∈ loc v) D L ρ False :=
    Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction p l n r F k ι S w u D h G L V σ τ nd pl hn hg hm hm' hr ho hf hdual hpL hpG
      b c G1 L1 hfix hwt hpos hzero hG1 hL1 hgm1 hlm1 hneq ρ ψ a htwist hv hu hocc
  obtain ⟨H,K,hH,hK,f,N,_,hfn,_,hrat,hgood,hsm,hadm,_,heig⟩ := amb
  have hoc := EisMod.compactLevel (H:=H) (K:=K) (σ:=σ) p hg hv hH hK
  have hn : f ≠ 0 := fun he => hfn (he.symm ▸ N.zero_mem)
  exact ⟨H,K,hH,hK,EisPower.convert_ad (F:=F) (n:=n) (V:=V) (r:=r)
    (ι:=ι) (w:=w) (u:=u) (h:=h) (τ:=τ) (W:=W) (U:=U) (H:=H) (K:=K)
    (L:=L) (ρ:=ρ) (D:=D) hoc (fun v y => RestrictedProduct.mulSingle K v y) (EisSat.rationalAd σ) f hn hrat hgood
    (fun g hg => (hsm g hg).1) hadm heig⟩
