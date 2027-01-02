import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Levi
import Mathlib
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Cuspidal
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.CenterReduction
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Models
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Satake
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Radical

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
/-!
Cuspidal support by induction on the number of roots. A nonzero constant term
reduces the number of roots, with the same good-place Hecke characters.
In the cuspidal case, compactness modulo the center, followed by central
specialization and spherical projection, gives the desired packet.
-/

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData Filter TopologicalSpace
open scoped Classical

variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 2400000 in
private theorem kernelCompact {G : Type} [Group G] {Λ : Type} [CommGroup Λ]
    (Q : Subgroup G) (d : G →* Λ) (z : Λ →* Subgroup.center G)
    (T : Set (Subgroup.center G)) (hq : ∀ b ∈ Q, d b = 1)
    (hinj : Function.Injective fun t => d (z t).val)
    (hzero : ∀ c ∈ T, d c.val = 1)
    (hdec : ∀ a : Subgroup.center G, ∃ b c : Subgroup.center G, ∃ t : Λ,
      b.val ∈ Q ∧ c ∈ T ∧ a = b*c*z t) :
    ∀ x ∈ Subgroup.center G, d x = 1 →
      ∃ q ∈ Q, ∃ t ∈ Subtype.val '' T, x = q*t := by
  intro x hx he
  obtain ⟨b,c,t,hb,hc',ht⟩ := hdec ⟨x,hx⟩
  have hxt : x = b.val*c.val*(z t).val := congrArg Subtype.val ht
  have eq : t = 1 := by
    apply hinj
    change d (z t).val = d (z 1).val
    rw [hxt,map_mul,map_mul,hq _ hb,hzero _ hc',one_mul,one_mul] at he
    rw [map_one,Subgroup.coe_one,map_one,he]
  refine ⟨b.val,hb,c.val,⟨c,hc',rfl⟩,?_⟩
  simpa only [eq,map_one,Subgroup.coe_one,mul_one] using hxt

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 2400000 in
theorem Valid.cuspDegree (hc : Valid A C)
    (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hp : Pinned A u τ L) :
    ∃ (s : ℕ) (d : C.Ad →* Multiplicative (Fin s → ℤ)),
      IsLocallyConstant d ∧ C.rational A ≤ d.ker ∧
      ∃ D : Set C.Ad, IsCompact D ∧ ∀ z ∈ Subgroup.center C.Ad, d z = 1 →
        ∃ q ∈ C.rational A, ∃ t ∈ D, z = q*t := by
  obtain ⟨s,d,z,T,hd,hq,_,hinj,ht,hzero,hdec⟩ := CBridge.central
    p n r F A.S A.w A.D A.G A.d V A.σ hp.dim hp.equations hp.modelG hp.openKer
    (fun g => (hp.stable g).2.1) hp.locallyConstant hp.sep hp.law hc.comap
    C.j C.H C.K (fun v => (hc.chart v).1) hc.integral hc.subgroup hc.level
  refine ⟨s,d,hd,fun q h => hq q h,Subtype.val '' T,ht.image continuous_subtype_val,?_⟩
  exact kernelCompact (C.rational A) d z T hq hinj hzero hdec

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData Filter TopologicalSpace
open DuSat Cusp
open scoped Classical

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 2200000 in
theorem cuspidalStep : CuspidalStep := by
  intro p _ F k _ _ _ _ _ ι n r u V τ L U B z A C f hp hc _ hf hU hsmall hcus
  obtain ⟨v,hv⟩ := hU
  let _ : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  let _ : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  let _ : Fact (∀ v, IsOpen (C.K v : Set (C.H v))) := ⟨fun v => (hc.topology p hp v).2.1⟩
  let _ : IsTopologicalGroup C.Ad := inferInstance
  obtain ⟨hsc,hlc,hdisc,K,ho,hk⟩ := hc.cuspTopology p hp
  obtain ⟨s,d,hd,hq,hker⟩ := hc.cuspDegree p hp
  have hσ := hf.sphere v hv
  have ha := at_of p ι hp hc hσ.qs hσ.inertia
  obtain ⟨g,hg,y,hy,hy0,hirr,⟨T,hT⟩,hadm⟩ :=
    extract (C.rational A) (C.oneCenter v) K (C.oneCenter_le v) ho hk d hd hq hker
      hf.nonzero hf.smooth (fun _ h => Sites.left_cyc hf.left h)
      (hσ.finite_center ha) (hsmall.local_cover v p hf.left hcus)
  have hy' : y ∈ cyc f := EisRep.span_le_of_mem (central_le _ hg) hy
  have hleft := Sites.left_cyc hf.left hy'
  have hsy : IsLocallyConstant (fun a => tr a y) := EisRep.smooth_span hf.smooth hy'
  have he : T g = y := by
    have h := hT 1
    rwa [show tr (1 : C.Ad) g = g from EisRep.tr_one g,
      show tr (1 : C.Ad) y = y from EisRep.tr_one y] at h
  refine ⟨y,⟨bot_le,by simpa using hy0,?_,hleft,?_,hadm⟩,hcus.cyc p hy',
    ⟨hy0,hleft,hsy,?_⟩⟩
  · intro w hw a
    rw [Submodule.mem_bot] at hw ⊢
    rw [hw]
    rfl
  · intro w hw
    refine ⟨EisRep.smooth_span hsy hw,fun hn => ?_⟩
    rw [sup_bot_eq,hirr w hw (by simpa using hn)]
  intro w hw
  have h := (hf.sphere w hw).central_orbit hg
  rw [←he]
  exact h.map T fun b => by rw [he,hT]

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open DuSat Conjectures.LanglandsBridges
variable {ι : k ≃+* ℂ} {U : Set (Place F)} {z : Place F → Z k r}
    {B : Place F → Subalgebra ℂ (Z k r → ℂ)}
    {f : C.Ad → ℂ} {N : Submodule ℂ (C.Ad → ℂ)} {v : Place F}
variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

include p in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1700000 in
theorem descend [IsAlgClosed k] (step : ReductionStep)
    (hp : Pinned A u τ L) (hc : Valid A C) (hU : Uᶜ.Finite)
    (ha : Active A C ι U B z f) :
    ∃ L₀ U₀ z₀, Packet ι u V τ True L₀ U₀ z₀ ∧ L₀ ≤ L ∧ U ⊆ U₀ ∧
      ∀ v ∈ U, ∀ a ∈ B v, a (z₀ v) = a (z v) := by
  generalize he : A.D.card = m
  induction m using Nat.strong_induction_on generalizing A C L f with
  | ind m ih =>
    by_cases h : C.cusp A f
    · have hsm := smallModCenter hc p hp (boundedRad p hp hc)
      obtain ⟨g,hg,hcg,hag⟩ := cuspidalStep p F k ι n r u V τ L U B z A C f hp hc
        hU ha (Places.cofinite_nonempty p U hU) hsm h
      obtain ⟨U₀,z₀,hP,hsub,hmatch⟩ := hag.end_packet p hp hc hU hg hcg
      exact ⟨L,U₀,z₀,hP,le_rfl,hsub,hmatch⟩
    obtain ⟨A',C',L',f',hlt,hL',hp',hc',ha'⟩ :=
      step p F k ι n r u V τ L U B z A C f hp hc hU ha h
    obtain ⟨L₀,U₀,z₀,hP,hL,hsub,hmatch⟩ :=
      ih A'.D.card (hlt.trans_eq he) hp' hc' ha' rfl
    exact ⟨L₀,U₀,z₀,hP,hL.trans hL',hsub,hmatch⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1700000 in
theorem target_of_reduction (step : ReductionStep) : Target := by
  intro p _ F k _ _ _ _ _ ι n r u V τ L U z hs
  obtain ⟨A,C,f,N,hp,hc,hf,hU,hfin,hsat,_⟩ := hs
  have hgood : ∀ v ∈ U, v ∈ C.good A f N := by
    intro v hv
    rwa [hU]
  obtain ⟨g,hg⟩ := autoActive p ι hp hc hf hfin
    (fun v hv => ⟨hgood v hv,hsat v hv⟩)
  obtain ⟨L₀,U₀,z₀,hP,hL,hsub,he⟩ := descend p step hp hc hfin hg
  refine ⟨L₀,U₀,z₀,hP,hL,hsub,fun v hv => ?_⟩
  have ht := hg.sphere v hv
  exact DuSat.twisted p ι hp hc ht.qs ht.inertia (he v hv)

end
end DualSupport
end

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support : (by
  classical
  exact
∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,vn (f*h)→ vn f∨vn h)∧
  (∀ g:(M R)ˣ,(∀ f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
∀ (u:I→ X) (V:P→ ValuationSubring B) (τ:Γ→* Equiv.Perm I),
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let packet:=fun (cp:Prop) (L:Subgroup (M k)ˣ) (U₀:Set P) (z:P→ J→ kˣ) =>
  ∃ (S:Set (MvPolynomial Z ℤ)) (w:I→ X) (D:Finset (X×X)) (h:X)
    (G:Subgroup (M B)ˣ) (d:Γ→ G) (σ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l∧ 0 < n∧ (∀ g,g∈G↔eqs g)∧
  md B G w D∧ md k L u (D.image Prod.swap)∧
  (∀ d∈D,pr d.1 h≠0)∧
  IsOpen (σ.ker:Set Γ)∧ fix h∧
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))∧
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)∧
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)∧
  IsLocallyConstant d∧
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))∧
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))∧
  (∀ v,(V v).comap (algebraMap F B)=v.val)∧
∃ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))∧
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)∧
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)∧
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)∧
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,ds d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
∃ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
  let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val)∧
∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  N≤ span f∧ f∉N∧ (∀ g∈N,∀ a,tr a g∈N)∧ (∀ b,rat b→∀ x,f (b*x)=f x)∧
  (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A)→∃ Y:Submodule ℂ (A→ ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y)∧
  U = U₀ ∧ Uᶜ.Finite ∧ (∀ v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  (∃ t,unif t)∧∀ t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
  (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀ b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)∧
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀ v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀ i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  (cp→N=⊥ ∧ ∀ b:X,(∃ e∈D,pr e.1 b ≠ 0)→∀ a:G,
  sep a.val.val→(∀ t:Fˣ,ds d (ch b a t))→∀ x:A,∃ R:Finset A,
  R.Nonempty ∧ (∀ y∈R,rad b a y) ∧ ∀ z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)
  ∀ L U z,packet False L U z→
  ∃ L₀ U₀ z₀,packet True L₀ U₀ z₀ ∧ L₀ ≤ L ∧ U ⊆ U₀ ∧
  ∀ v∈U,∀ g:(V v).decompositionSubgroup F,
    (∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) →
    ∃ a:L,T u (z₀ v)=a.val.val * T u (z v) * act g.val a.val.inv) := by
  exact DualSupport.of_target (DualSupport.target_of_reduction DualSupport.reductionStep)
