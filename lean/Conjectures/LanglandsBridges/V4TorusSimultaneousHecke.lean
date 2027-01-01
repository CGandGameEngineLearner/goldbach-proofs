import Mathlib
import Conjectures.LanglandsBridges.V4IntegralInnerTwistTrivialization
open Filter Topology
namespace ThH
noncomputable section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {B : Type} [Group B]

lemma little (N : Set L) (ho : IsOpen N) (h1 : 1 ∈ N) :
    ∃ M : Subgroup Lˣ, IsOpen (M : Set Lˣ) ∧ ∀ x ∈ M, x.val ∈ N := by
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp (ho.mem_nhds h1)
  let v := Valued.v (R:=L) |>.restrict
  let r := min 1 γ.val
  have hr : 0 < r := lt_min zero_lt_one (Units.zero_lt γ)
  have unit (x : Lˣ) (hx : v (x.val-1) < r) : v x.val = 1 := by
    have h := v.map_add_eq_of_lt_left (x:=1) (y:=x.val-1) (by rw [map_one];exact hx.trans_le (min_le_left _ _))
    simpa using h
  let M : Subgroup Lˣ := by
    refine ⟨⟨⟨{x | v (x.val-1) < r},?_⟩,?_⟩,?_⟩
    · intro x y hx hy
      change v (x.val*y.val-1) < r
      rw [show x.val*y.val-1 = x.val*(y.val-1)+(x.val-1) by ring]
      apply (v.map_add _ _).trans_lt
      rw [map_mul,unit _ hx,one_mul]
      exact max_lt hy hx
    · change v (1-1) < r
      rwa [sub_self,map_zero]
    · intro x hx
      change v ((↑x⁻¹:L)-1) < r
      rw [Units.val_inv_eq_inv_val,show x.val⁻¹-1 = -(x.val-1)*x.val⁻¹ by
        field_simp;ring, map_mul,v.map_neg,map_inv₀,unit _ hx,inv_one,mul_one]
      exact hx
  exact ⟨M,(Valued.isOpen_ball L r).preimage (show Continuous (fun x : Lˣ => x.val-1) by fun_prop),
    fun x hx => hγ (show v (x.val-1) < γ.val from lt_of_lt_of_le hx (min_le_right _ _))⟩

lemma spanAll {R : Type} [Group R] (f : (J → ℤ) → R) (hf : ∀ x y, f (x+y) = f x * f y)
    (H : Subgroup R) (he : ∀ i : J, f (Pi.single i 1) ∈ H) (x : J → ℤ) : f x ∈ H := by
  have h0 : f 0 = 1 := mul_left_cancel (show f 0 * f 0 = f 0 * 1 by rw [←hf,add_zero,mul_one])
  let S : AddSubgroup (J → ℤ) :=
    ⟨⟨⟨{y | f y ∈ H},fun {a b} ha hb => show f (a+b) ∈ H by rw [hf];exact H.mul_mem ha hb⟩,
       show f 0 ∈ H by rw [h0];exact H.one_mem⟩,
     fun {a} ha => show f (-a) ∈ H by
       rw [show f (-a) = (f a)⁻¹ from eq_inv_of_mul_eq_one_left (by rw [←hf,neg_add_cancel,h0])]
       exact H.inv_mem ha⟩
  change x ∈ S
  have ex : ∑ j, x j • (Pi.single j 1 : J → ℤ) = x := by
    ext j;simp [Finset.sum_apply,Pi.single_apply]
  rw [← ex]
  exact S.sum_mem fun i _ => S.zsmul_mem (he i) _

lemma near_all {A : Type} [TopologicalSpace A] [Group A] (e : A →* ((J → ℤ) → Lˣ))
    (ce : Continuous e) (ha : ∀ a x y, e a (x+y) = e a x * e a y)
    (N : Set L) (ho : IsOpen N) (h1 : 1 ∈ N) :
    ∀ᶠ a in 𝓝 (1:A), ∀ x, (e a x).val ∈ N := by
  obtain ⟨M,op,hM⟩ := little N ho h1
  have g : ∀ᶠ a in 𝓝 (1:A), ∀ j, e a (Pi.single j 1) ∈ M := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply _ |>.comp ce).tendsto _).eventually
      (op.eventually_mem (by rw [Function.comp_apply,map_one];exact M.one_mem))
  exact g.mono fun a h x => hM _ (spanAll (e a) (ha a) M h x)

lemma weights (w : I → J → ℤ) (hw : ∀ m : J → ℤ, ∃ e : I → ℤ, ∀ j, m j = ∑ i, e i * w i j)
    (μ : (J → ℤ) →+ ℤ) (d : J → ℤ) (he : ∀ i, μ (w i) = ∑ j, w i j * d j) :
    (fun j => μ (Pi.single j 1)) = d := by
  funext j
  obtain ⟨e,he'⟩ := hw (Pi.single j 1)
  have eq : (Pi.single j 1 : J → ℤ) = ∑ i, e i • w i := by
    ext t;simpa [Finset.sum_apply] using he' t
  rw [eq,map_sum]
  simp only [AddMonoidHom.map_zsmul,he]
  simp only [zsmul_eq_mul,Int.cast_id,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←mul_assoc,← Finset.sum_mul,← he']
  simp [Pi.single_apply]

lemma val_iff (x : L) : Valued.v x < 1 ↔
    x ∈ (Valued.v (R:=L)).valuationSubring ∧ (x=0 ∨ x⁻¹ ∉ (Valued.v (R:=L)).valuationSubring) := by
  change Valued.v x < 1 ↔ Valued.v x ≤ 1 ∧ (x=0 ∨ ¬ Valued.v x⁻¹ ≤ 1)
  rw [map_inv₀]
  by_cases hx : x = 0
  · simp [hx]
  have h0 : 0 < Valued.v x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [or_iff_right hx,not_le,one_lt_inv₀ h0]
  exact ⟨fun h => ⟨h.le,h⟩,fun h => h.2⟩

lemma dc_single (K : Subgroup B) (hc : ∀ x y : B, x*y = y*x) (b : B) :
    ∃ R : Finset B, (∀ u ∈ R, u ∈ DoubleCoset.doubleCoset b (K : Set B) K) ∧
      ∀ u : B, u ∈ DoubleCoset.doubleCoset b (K : Set B) K →
        ∃! y : ↥R, y.val⁻¹ * u ∈ K := by
  classical
  refine ⟨{b},?_,?_⟩
  · intro u hu
    rw [Finset.mem_singleton] at hu
    exact DoubleCoset.mem_doubleCoset.mpr ⟨1,K.one_mem,1,K.one_mem,by simp [hu]⟩
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hu
  refine ⟨⟨b,Finset.mem_singleton_self _⟩,?_,fun z _ => Subtype.ext (Finset.mem_singleton.mp z.property)⟩
  change b⁻¹ * (x*b*y) ∈ K
  rw [hc x b,mul_assoc,inv_mul_cancel_left]
  exact K.mul_mem hx hy

lemma diagComm (H : Subgroup (Matrix I I L)ˣ) (e : H →* ((J → ℤ) → Lˣ)) (w : I → J → ℤ)
    (h : ∀ x : H, ∀ i j, x.val.val i j = if i=j then (e x (w i)).val else 0) :
    ∀ x y : H, x*y = y*x := by
  intro x y
  apply Subtype.ext;apply Units.ext
  change x.val.val * y.val.val = y.val.val * x.val.val
  have d (x : H) : x.val.val = Matrix.diagonal (fun i => (e x (w i)).val) := by
    ext i j;rw [h,Matrix.diagonal_apply]
  rw [d x,d y,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  exact funext fun i => mul_comm _ _

section Prod
variable {P : Type} {R : P → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
    [∀ v, IsTopologicalGroup (R v)]
abbrev RP (K : ∀ v, Subgroup (R v)) := RestrictedProduct R (fun v => (K v : Set (R v))) cofinite
def box (K : ∀ v, Subgroup (R v)) : Subgroup (RP K) :=
  ⟨⟨⟨{x | ∀ v, x v ∈ K v},fun {_ _} a b v => (K v).mul_mem (a v) (b v)⟩,
    fun v => (K v).one_mem⟩,fun {_} a v => (K v).inv_mem (a v)⟩
lemma bcp (K : ∀ v, Subgroup (R v)) (hk : ∀ v, IsCompact (K v : Set (R v))) :
    IsCompact (box K : Set (RP K)) := by
  letI : ∀ v, CompactSpace ↥(K v : Set (R v)) := fun v => isCompact_iff_compactSpace.mp (hk v)
  let f := RestrictedProduct.structureMap R (fun v => (K v : Set (R v))) cofinite
  have e : (box K : Set (RP K)) = Set.range f :=
    (RestrictedProduct.range_structureMap R (fun v => (K v : Set (R v)))).symm
  rw [e]
  exact isCompact_range (show Continuous f from RestrictedProduct.isEmbedding_structureMap.continuous)
lemma level (K : ∀ v, Subgroup (R v)) (hc : ∀ v, IsCompact (K v : Set (R v)))
    (ho : ∀ v, IsOpen (K v : Set (R v))) (f : RP K →* ℂˣ)
    (h : ∀ᶠ x in 𝓝 (1:RP K), x ∈ box K → f x = 1) :
    IsOpen (↑(box K ⊓ f.ker) : Set (RP K)) ∧ IsCompact (↑(box K ⊓ f.ker) : Set (RP K)) := by
  letI : Fact (∀ v, IsOpen (K v : Set (R v))) := ⟨ho⟩
  have op : IsOpen (box K : Set (RP K)) := RestrictedProduct.isOpen_forall_mem ho
  have oo : IsOpen (↑(box K ⊓ f.ker) : Set (RP K)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
    exact (h.and (op.eventually_mem (box K).one_mem)).mono fun x hx => ⟨hx.2,hx.1 hx.2⟩
  exact ⟨oo,(bcp K hc).of_isClosed_subset ((box K ⊓ f.ker).isClosed_of_isOpen oo) (fun _ h => h.1)⟩

open scoped Classical in
lemma eigen (K : ∀ v, Subgroup (R v)) [DecidableEq P] (f : RP K →* ℂˣ) (v : P)
    (R₀ : Finset (R v)) (x : RP K) :
    (∑ b ∈ R₀.image (RestrictedProduct.mulSingle K v), (f (x*b)).val) =
      (∑ y ∈ R₀, (f (RestrictedProduct.mulSingle K v y)).val) * (f x).val := by
  rw [Finset.sum_image (RestrictedProduct.mulSingle_injective K v).injOn,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul,Units.val_mul,mul_comm]
end Prod
lemma desc (D : Subgroup B) (f : B →* ℂˣ) (h : D ≤ f.ker) :
    ∃ y : B ⧸ D → ℂ, ∀ x, y (QuotientGroup.mk x) = (f x).val := by
  refine ⟨Quotient.lift (fun x => (f x).val) ?_, fun _ => rfl⟩
  intro a b hab
  have ee : f (a⁻¹*b) = 1 := h (QuotientGroup.leftRel_apply.mp hab)
  rw [map_mul,map_inv,inv_mul_eq_one] at ee
  rw [ee]
lemma scalars (f : B →* ℂˣ) : ∃ g : B →* (⊤ : Subring ℂ)ˣ, ∀ x, (g x).val.val = (f x).val :=
  ⟨(Units.map (Subring.topEquiv (R:=ℂ)).symm.toMonoidHom).comp f,fun _ => rfl⟩


end
end ThH
open ThH

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4TorusSimultaneousHecke : (by
  classical
  exact
    ∀ (n r:ℕ) (F k:Type) [Field F] [Field k] (ι:k ≃+* ℂ),
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let Y:=X →+ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    ∀ (w:I→ X) (h:X) (a:Γ →* (X ≃ₗ[ℤ] X)) (c:Γ→ Y→ kˣ)
      (z:Γ→ J→ kˣ) (V:P→ ValuationSubring B) (U:Set P) (W:Set Γ),
    let deg:=fun (e:X) i=>pair (w i) e
    let D:=fun v:P=>(V v).decompositionSubgroup F
    let fr:=fun (v:P) (g:D v)=>∀ x:V v,
      (V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R := E v)).valuationSubring
    let base:=fun v:P=>closure (Set.range fun x:F=>
      (↑(WithVal.toVal (V v).valuation (algebraMap F B x)):E v))
    let uniform:=fun (v:P) (t:E v)=>t∈base v ∧ t≠0 ∧
      (∀ x∈base v,Valued.v (R := E v) x < 1 ↔
        ∃ y∈base v,Valued.v (R := E v) y ≤ 1 ∧ x=t*y)
    let Z:=(v:P) → X → (E v)ˣ
    let integral:=fun (v:P) (x:X → (E v)ˣ)=>
      ∀ m:X,Valued.v (R := E v) (x m).val=1
    let inv:=fun (v:P) (μ:Y)=>∀ (δ:D v) (m:X),μ (a δ.val m)=μ m
    let single:=fun (v:P) (μ:Y) (t:E v) (x:Z)=>
      (∀ u,u≠v→ x u=1) ∧ ∀ m,(x v m).val=t ^ μ m
    Uᶜ.Finite →
    (∀ m:X,∃ e:I→ ℤ,∀ j,m j=∑ i,e i * w i j) →
    (∀ g:Γ,∀ μ:Y,c g μ=∏ i,z g i ^ μ (Pi.single i 1)) →
    (∀ μ:Y,∀ m:X,μ m=pair m (fun i=>μ (Pi.single i 1))) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    ∀ (A':Subgroup Z) (H':Subgroup A') (χ:(A' ⧸ H') →* ℂˣ)
      (e:∀ v,H v →* (X → (E v)ˣ)) (Φ:A →* A'),
    let f:=fun x:A'=>χ (QuotientGroup.mk' H' x)
    (∀ v,Continuous (e v) ∧ IsCompact (K v:Set (H v)) ∧ IsOpen (K v:Set (H v)) ∧
      (∀ x:H v,∀ m m':X,e v x (m+m')=e v x m * e v x m') ∧
      (∀ x:H v,x∈K v ↔ integral v (e v x)) ∧
      (∀ x:H v,∀ i j,x.val.val i j=if i=j then (e v x (w i)).val else 0)) →
    (∀ x:A,∀ v,(Φ x).val v=e v (x v)) →
    (∀ v∈U,∀ t,uniform v t→ ∀ x:H v,∃ μ:Y,inv v μ ∧
      ∃ b:H v,(∀ m:X,(e v b m).val=t ^ μ m) ∧ ∃ u∈K v,x=b*u) →
    (∃ N:∀ v,Set (E v),(∀ v,IsOpen (N v) ∧ 1∈N v) ∧
      ∀ x:A',(∀ v∈U,integral v (x.val v)) →
        (∀ v∉U,∀ m,(x.val v m).val∈N v) → f x=1) →
    (∀ v∈U,(∃ g:D v,fr v g ∧ g.val∈W) ∧ (∃ t,uniform v t) ∧
      ∀ g:D v,fr v g→ g.val∈W ∧
      ∀ μ:Y,inv v μ→ ∀ t,uniform v t→
      ∀ x:A',single v μ t x.val→ (f x).val=ι (c g.val μ).val) →
    ∀ Δ:Subgroup A,
    ∃ (Λ:Set (Finset A × ℂ)) (J₀:Subgroup A) (C₀:Subring ℂ) (ξ:Δ →* C₀ˣ)
      (y:(A ⧸ J₀)→ ℂ),
    let ψ:=fun x:A=>y (QuotientGroup.mk x)
    IsOpen (J₀:Set A) ∧ IsCompact (J₀:Set A) ∧ (∀ i:Λ,i.val.2∈C₀) ∧
    (∀ x:A,(∀ v∈U,x v∈K v)→ (∀ v∉U,x v=1)→ x∈J₀) ∧
    (∀ d:Δ,Φ d.val∈H'→ ξ d=1) ∧
    (∀ x:A,ψ x=(f (Φ x)).val) ∧ ψ 1=1 ∧
    (∀ d:Δ,∀ x:A,ψ (d.val*x)=((ξ d).val:ℂ)*ψ x) ∧
    (∀ i:Λ,∀ x:A,(∑ b∈i.val.1,ψ (x*b))=i.val.2*ψ x) ∧
    ∀ v∈U,
      let unif:=fun t:E v=>t∈base v ∧ t≠0 ∧ (∀ x∈base v,
        (x∈O v ∧ (x=0 ∨ x⁻¹∉O v)) ↔ ∃ y∈base v,y∈O v ∧ x=t*y)
      (∃ g,fr v g) ∧ (∃ t,unif t) ∧ ∀ g,fr v g→ g.val∈W ∧ ∀ t,unif t→
      let upper:=fun (b:H v) (d:X)=>∀ i j,deg h i≤deg h j→
        b.val.val i j=if i=j then t ^ deg d i else 0
      (∀ x:H v,∃ b d,upper b d ∧ ∃ u∈K v,x=b*u) ∧
      ∃ φ:H v→ ℂ,
        (∀ b,φ b=ψ (RestrictedProduct.mulSingle K v b)) ∧
        (∀ b d,upper b d→ ∀ u∈K v,φ (b*u)=∏ i,ι (z g.val i).val ^ d i) ∧
        ∀ b:H v,
          let reps:=fun R:Finset (H v)=>
            (∀ u∈R,u∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
            ∀ u:H v,u∈DoubleCoset.doubleCoset b (K v) (K v)→
              ∃! y:↥R,y.val⁻¹*u∈K v
          (∃ R,reps R) ∧ ∀ R,reps R→
            (R.image (RestrictedProduct.mulSingle K v),∑ y∈R,φ y)∈Λ) := by
  classical
  intro n r F k _ _ ι I J X Y M pair B Γ P q w h a c z V U W deg D fr E O base uniform
    Z integral inv single hU hw hc hp H K A A' H' χ e Φ f he hΦ hd hN hf Δ
  obtain ⟨N,hN,hfN⟩ := hN
  let f₀ := (χ.comp (QuotientGroup.mk' H')).comp Φ
  have fe (x : A) : f₀ x = f (Φ x) := rfl
  have hec (v : P) := (he v).1
  have hK (v : P) := (he v).2.2.2.2.1
  have hmat (v : P) := (he v).2.2.2.2.2
  have ho (v : P) := (he v).2.2.1
  have hk (v : P) := (he v).2.1
  have near (v : P) : ∀ᶠ x : A in 𝓝 1, ∀ m, (e v (x v) m).val ∈ N v := by
    have hloc := near_all (e v) (hec v) (he v).2.2.2.1 (N v) (hN v).1 (hN v).2
    have c : Continuous (fun x : A => x v) := RestrictedProduct.continuous_eval _
    exact (c.tendsto (1:A)).eventually hloc
  have near' : ∀ᶠ x : A in 𝓝 1, x ∈ box K → f₀ x = 1 := by
    have all : ∀ᶠ x : A in 𝓝 1, ∀ v ∈ Uᶜ, ∀ m, (e v (x v) m).val ∈ N v :=
      (hU.eventually_all).mpr fun v _ => near v
    filter_upwards [all] with x hx hbox
    apply hfN
    · intro v _
      rw [hΦ]
      exact (hK v _).mp (hbox v)
    intro v hv m
    rw [hΦ];exact hx v hv m
  let J₀ : Subgroup A := box K ⊓ f₀.ker
  obtain ⟨hJo,hJc⟩ := level K hk ho f₀ near'
  obtain ⟨y,hy⟩ := ThH.desc J₀ f₀ inf_le_right
  obtain ⟨ξ,hξ⟩ := scalars (f₀.comp Δ.subtype)
  let Λ := {i : Finset A × ℂ | ∀ x : A,
    (∑ b ∈ i.1, (f₀ (x*b)).val) = i.2*(f₀ x).val}
  have jmem (x : A) (hg : ∀ v ∈ U, x v ∈ K v) (hb : ∀ v ∉ U, x v = 1) : x ∈ J₀ := by
    refine ⟨fun v => ?_,show f₀ x = 1 from ?_⟩
    · by_cases hv : v ∈ U
      · exact hg v hv
      rw [hb v hv];exact (K v).one_mem
    apply hfN
    · intro v hv
      rw [hΦ];exact (hK v _).mp (hg v hv)
    intro v hv m
    rw [hΦ,hb v hv,map_one]
    exact (hN v).2
  refine ⟨Λ,J₀,⊤,ξ,y,hJo,hJc,fun _ => trivial,jmem,?_,hy,?_,?_,?_,?_⟩
  · intro d hd
    apply Units.ext;apply Subtype.ext
    change (ξ d).val.val = 1
    rw [hξ]
    have e1 : QuotientGroup.mk' H' (Φ d.val) = 1 := QuotientGroup.eq_one_iff _ |>.mpr hd
    change (χ (QuotientGroup.mk' H' (Φ d.val))).val = _
    rw [e1,map_one];rfl
  · dsimp only;rw [hy,map_one];rfl
  · intro d x
    dsimp only;rw [hy,hy,hξ,map_mul];rfl
  · intro i x
    simp only [hy]
    exact i.property x
  intro v hv
  obtain ⟨⟨g₀,hg₀,_⟩,⟨t₀,ht₀⟩,hrec⟩ := hf v hv

  intro unif
  have heq (t : E v) : unif t ↔ uniform v t := by
    unfold unif uniform O
    simp only [val_iff];rfl
  refine ⟨⟨g₀,hg₀⟩,⟨t₀,(heq _).mpr ht₀⟩,?_⟩
  intro g hg
  obtain ⟨gw,hr⟩ := hrec g hg
  refine ⟨gw,?_⟩
  intro t ht upper
  have hu := (heq t).mp ht
  have h1 : (1:E v) ∈ base v := subset_closure ⟨1,by simp⟩
  have lt : Valued.v t < 1 := (hu.2.2 t hu.1).mpr ⟨1,h1,by simp,by simp⟩
  have inj : Function.Injective (fun n : ℤ => (Valued.v t)^n) :=
    zpow_right_injective₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hu.2.1)) lt.ne
  have diag (b : H v) (μ : Y) (hb : ∀ m : X, (e v b m).val = t ^ μ m) :
      upper b (fun j => μ (Pi.single j 1)) := by
    intro i j _
    rw [hmat v]
    split
    · exact (hb _).trans (congrArg (fun s : ℤ => t ^ s) (hp _ _))
    · rfl
  let s := RestrictedProduct.mulSingle K v
  have hu0 (u : H v) (hum : u ∈ K v) : f₀ (s u) = 1 := by
    have jm : s u ∈ J₀ := by
      apply jmem
      · intro w _
        by_cases ew : w = v
        · subst w;rw [show s u v = u from RestrictedProduct.mulSingle_eq_same K v u];exact hum
        rw [show s u w = 1 from RestrictedProduct.mulSingle_eq_of_ne K u ew]
        exact (K w).one_mem
      intro w hw
      exact RestrictedProduct.mulSingle_eq_of_ne K u (show w ≠ v from fun e => hw (e.symm ▸ hv))
    exact jm.2
  have hmul (b u : H v) (hum : u ∈ K v) : f₀ (s (b*u)) = f₀ (s b) := by
    unfold s
    rw [RestrictedProduct.mulSingle_mul,map_mul,hu0 u hum,mul_one]
  refine ⟨?_,fun b => (f₀ (s b)).val,fun b => (hy _).symm,?_,?_⟩
  · intro x
    obtain ⟨μ,_,b,hb,u,huk,eq⟩ := hd v hv t hu x
    exact ⟨b,_,diag b μ hb,u,huk,eq⟩
  · intro b d hup u hum
    obtain ⟨μ,hi,x,hx,u',hu',eb⟩ := hd v hv t hu b
    have ed : (fun j => μ (Pi.single j 1)) = d := by
      apply weights w hw
      intro i
      have ee := hup i i le_rfl
      rw [hmat v,if_pos rfl,if_pos rfl,eb,map_mul,Pi.mul_apply,Units.val_mul,hx] at ee
      have eq := congrArg (Valued.v (R:=E v)) ee
      rw [map_mul,map_zpow₀,map_zpow₀,((hK v u').mp hu') (w i),mul_one] at eq
      exact inj eq
    have hs : single v μ t (Φ (s x)).val := by
      constructor
      · intro j hj
        rw [hΦ,show s x j = 1 from RestrictedProduct.mulSingle_eq_of_ne K x hj,map_one]
      intro m
      rw [hΦ,show s x v = x from RestrictedProduct.mulSingle_eq_same K v x,hx]
    have vp (s : J → kˣ) : (∏ j, s j).val = ∏ j, (s j).val := map_prod (Units.coeHom k) s _
    dsimp only;rw [hmul b u hum,eb,hmul x u' hu',fe,hr μ hi t hu _ hs,hc,vp,map_prod]
    rw [←ed]
    apply Finset.prod_congr rfl
    intro i _
    rw [Units.val_zpow_eq_zpow_val,map_zpow₀]
  intro b reps
  exact ⟨dc_single (K v) (diagComm (H v) (e v) w (hmat v)) b,fun R _ x => eigen K f₀ v R x⟩
