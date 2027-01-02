-- Adapted from community proof Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.
-- Source revision 5e523a54c5ddaa4a4edeeb699cae2b2a4b769e27, original SHA256 f935db4b2d23537b0212402220f25a2c87444df325c33dec5f68b22b31f0062b.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.V2CentralLatticeUntwisting
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting
import Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.CentralUntwist
import Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.DegreeSection
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.PicardCompact
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.CenterTorus
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.BlockDegree
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.CompactCover

set_option maxHeartbeats 4800000 in
theorem Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter : (by
  classical
  exact
  let claim :Prop→Prop:=fun cp => (
∀(p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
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
  (∀i j,t i j≠0→ m i - m j=a)∧
∀f:MvPolynomial Z R,(∀x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃A,pin G w a A
  (∀f h,vn (f*h)→ vn f∨vn h)∧
  (∀g:(M R)ˣ,(∀f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀N:Subgroup G,N.Normal→ (∀g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀a:X,∃e:I→ ℤ,∀j,a j=∑ i,e i*w i j)∧
  (∀t:(J→ Rˣ),∃g∈G,g.val=T w t)∧
  (∀g∈G,(∀t:(J→ Rˣ),Commute g.val (T w t))→∃t,g.val=T w t)∧
  (∀a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃g∈G,∀t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀x,c x→ g x=x}
  let W:={g:Γ | ∃d:ℕ,(∀x,c x→ g x=x^(p^d)) ∨
  (∀x,c x→ (g⁻¹) x=x^(p^d))}
∀(S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X×X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
  (V:P→ ValuationSubring B) (σ τ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃b,ds e b∧∀i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀a∈pos,∀b∈pos,d.1≠a.1 + b.1
  p≠l→ 0 < n→ (∀g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀g:Γ,(C g↔τ g=1)∧
  (∀x∈G,∃y∈G,∀i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀x∈L,∃y∈L,y.val=act g x.val)∧
  (∀i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀i,w (σ g i)=w i)→ C g))→
  (∀d,si d→∀t,pin L u d.2 t→∀g,
  (∀i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)→
  (∀d,si d→∀t,pin G w d.1 t→∀g,
  (∀i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀g h,∀x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀v,(V v).comap (algebraMap F B)=v.val)→
∀(j:∀v,(M (E v))ˣ) (H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀v,eqs (j v)∧((∃a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀v,∀g:H v,g∈K v↔∀a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,ds d y∧∀v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
∀(f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
  let U:={v:P | qs v (j v)∧(∀g∈(V v).inertiaSubgroup F,C g.val)∧
∃z∈span f,z∉N∧∀b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  N≤ span f→ f∉N→ (∀g∈N,∀a,tr a g∈N)→ (∀b,rat b→∀x,f (b*x)=f x)→
  (∀g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))→
  (∀J:Subgroup A,IsOpen (J:Set A)→∃Y:Submodule ℂ (A→ ℂ),
  FiniteDimensional ℂ Y∧∀g∈span f,(∀j∈J,tr j g=g)→ g∈Y)→
  Uᶜ.Finite→∀z:P→ J→ kˣ,(∀v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃y∈base,y∈O v∧x=t*y)
  (∃t,unif t)∧∀t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀x:H v,∃b e,upper b e∧∃a∈K v,x=b*a)∧
∃φ:H v→ ℂ,
  (∀b e,upper b e→
∀a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃R,reps R)∧∀R,reps R→
∀z∈span f,(∀b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)→
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  (N=⊥∧∀b:X,(∃e∈D,pr e.1 b ≠ 0)→∀a:G,
  sep a.val.val→(∀t:Fˣ,ds d (ch b a t))→∀x:A,∃R:Finset A,
  R.Nonempty∧(∀y∈R,rad b a y)∧∀z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)→
  (cp→∃m:ℕ,0 < m∧∀a:A,(∀b:A,Commute a b)→tr (a^m) f=f)→
  let M:=M k
  let cd:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃a:(V v.val).decompositionSubgroup F,a.val=g∧
∀x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃p:MvPolynomial (Fin m × Z) k,∀x:X m,
  f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀(a:L) (x b:X m),
  (∀i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃(t:U→ L) (tr:Γ→ k),
  (∀v:U,(t v).val.val=T u (z v.val))∧
  (∀a∈W,ContinuousOn (fun x=> tr (x*a)) gm)∧
  (∀v,∀g∈inertia v,∀a∈W,tr (g*a)=tr a)∧
  ∀m,∀y:Fin m→Γ,(∀i,y i∈W)→∃x:X m,
  (∀w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod)=tr ((w.map y).prod))∧
  ∀i v,y i∈fr v→∀f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v))
  claim True → claim False) := by
  classical
  intro claim hClaimTrue
  intro p l n r hp hl F k _ _ _ _ _ _ _ ι
  intro I J X M pr ev T Z cd pin md B Γ P q c gm W
  intro S w u D h G L d V σ τ E O inc tw sep ds lc act C eqs dg pos fix si
  intro hpl hn hG hMG hML hreg hopen hfix hdual hpinL hpinG hdl hsep hact hV
  intro j H K qs hj hj_int hH hK A rat tr span f N U
  intro hNle hfN hNtr hfrat hsmooth_irred hadm hUfin z hsat ch rad hCusp _
  have hNbot : N = ⊥ := hCusp.1
  have hf_ne : f ≠ 0 := fun h0 => hfN (h0 ▸ N.zero_mem)
  -- Step 1: Extract locally constant central character `ω : Subgroup.center A →* ℂˣ` via Schur's lemma
  have htr_eq : tr = V4RFCC.tr := rfl
  have hspan_eq : ∀ g : A → ℂ, span g = V4RFCC.spanA g := fun _ => rfl
  obtain ⟨ω, hω_loc, hω_act⟩ := V4RFCC.schur_central_character f hf_ne
    (fun g hg => (hsmooth_irred g hg).1)
    (fun g hg hg0 => by
      have h1 := (hsmooth_irred g hg).2 (by rw [hNbot]; exact hg0)
      rw [hNbot, sup_bot_eq] at h1
      exact h1)
    hadm
  have hω_rat : ∀ b : Subgroup.center A, rat b.val → ω b = 1 := by
    intro b hb
    apply Units.ext
    have htrb : tr b.val f = f := by
      ext x
      change f (x * b.val) = f x
      rw [Subgroup.mem_center_iff.mp b.property x]
      exact hfrat b.val hb x
    have h1 : (ω b).val • f = (1 : ℂ) • f := by
      rw [← hω_act b f (V4RFCC.mem_spanA_self f), one_smul]
      exact htrb
    exact smul_left_injective ℂ hf_ne h1
  -- Step 2: Apply `V4ICCDL.build_degRaw_and_compact_cover` + `V4ICCDL.extract_degree_section`
  obtain ⟨d0, degRaw, T0, hdegRaw_loc, hdegRaw_rat, hdegRaw_K, hT0_comp, hT0_deg1, hcov_raw,
      hdegRaw_unip, hdegRaw_upper⟩ :=
    V4ICCDL.build_degRaw_and_compact_cover p n r F S w D G d V σ
      hn hG hMG hopen (fun g => (hdual g).2.1) hdl hsep hact hV
      j H K (fun v => (hj v).1) hj_int hH hK
  have hZ_comm : ∀ x y : Subgroup.center A, x * y = y * x := fun x y =>
    Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val)
  obtain ⟨m, proj, z_c, hdeg_inj, hdeg_sec⟩ :=
    V4ICCDL.extract_degree_section (Subgroup.center A) hZ_comm degRaw
  let Λ := Multiplicative (Fin m → ℤ)
  let deg : A →* Λ := proj.comp degRaw
  have hdeg_loc : IsLocallyConstant deg := hdegRaw_loc.comp proj
  have hdeg_rat : ∀ b : A, rat b → deg b = 1 := fun b hb => by
    change proj (degRaw b) = 1; rw [hdegRaw_rat b hb, map_one]
  have hdeg_K : ∀ x : A, (∀ v, x v ∈ K v) → deg x = 1 := fun x hx => by
    change proj (degRaw x) = 1; rw [hdegRaw_K x hx, map_one]
  -- Step 3: Extend `ω ∘ z_c` through `deg` via `V2CentralLatticeUntwisting`
  let πSpan : Representation ℂ A ↥(span f) :=
    { toFun := fun a =>
        { toFun := fun g => ⟨tr a g.val, V4RFCC.tr_mem_spanA g.property a⟩
          map_add' := fun g₁ g₂ => Subtype.ext (V4RFCC.tr_add a g₁.val g₂.val)
          map_smul' := fun r g => Subtype.ext (V4RFCC.tr_smul a r g.val) }
      map_one' := by ext g x; exact congrFun (V4RFCC.tr_one g.val) x
      map_mul' := fun a b => by ext g x; exact congrFun (V4RFCC.tr_mul a b g.val) x }
  let zA : Λ →* A := (Subgroup.center A).subtype.comp z_c
  obtain ⟨χ, _, hχ_comp, _, _, _, _⟩ :=
    Conjectures.LanglandsBridges.V2CentralLatticeUntwisting A Λ Λ ↥(span f)
      πSpan deg zA (ω.comp z_c) hdeg_inj
      (fun l v => Subtype.ext (hω_act (z_c l) v.val v.property))
  let ψ : A →* ℂˣ := χ.comp deg
  let ψ_inv : A →* ℂˣ :=
    { toFun := fun a => (ψ a)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, mul_comm] }
  have hψ_loc : IsLocallyConstant ψ := hdeg_loc.comp χ
  have hψ_rat : ∀ b : A, rat b → ψ b = 1 := fun b hb => by
    change χ (deg b) = 1; rw [hdeg_rat b hb, map_one]
  have hψ_K : ∀ x : A, (∀ v, x v ∈ K v) → ψ x = 1 := fun x hx => by
    change χ (deg x) = 1; rw [hdeg_K x hx, map_one]
  have hψ_inv_loc : IsLocallyConstant ψ_inv := hψ_loc.comp Inv.inv
  have hψ_inv_rat : ∀ b : A, rat b → ψ_inv b = 1 := fun b hb => by
    change (ψ b)⁻¹ = 1; rw [hψ_rat b hb, inv_one]
  have hψ_inv_K : ∀ x : A, (∀ v, x v ∈ K v) → ψ_inv x = 1 := fun x hx => by
    change (ψ x)⁻¹ = 1; rw [hψ_K x hx, inv_one]
  have hψ_inv_tors : ∀ a : A, ∀ k_n : ℕ, 0 < k_n → a ^ k_n = 1 → ψ_inv a = 1 := by
    intro a k_n hk_n ha_pow
    have hdeg1 : deg a = 1 := by
      have hpow : (deg a) ^ k_n = 1 := by rw [← map_pow, ha_pow, map_one]
      apply Multiplicative.toAdd.injective
      ext i
      have hi := congrFun (congrArg Multiplicative.toAdd hpow) i
      rw [toAdd_pow, toAdd_one, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hk_n.ne')
    change (χ (deg a))⁻¹ = 1
    rw [hdeg1, map_one, inv_one]
  -- Step 4: Construct `shift : P → J → kˣ` from `hdegRaw_upper`
  choose c_v hc_v using hdegRaw_upper
  let gen_v (v : P) (i : J) : ℂˣ :=
    (χ (proj (Multiplicative.ofAdd fun α : Fin d0 => c_v v α i)))⁻¹
  let shift (v : P) (i : J) : kˣ := Units.map ι.symm.toMonoidHom (gen_v v i)
  -- Helper lemmas for `RestrictedProduct.mulSingle K v`
  have hmulSingle_mul : ∀ (v : P) (x y : H v),
      RestrictedProduct.mulSingle K v (x * y) =
      RestrictedProduct.mulSingle K v x * RestrictedProduct.mulSingle K v y := by
    intro v x y
    ext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  have hmulSingle_mem_K : ∀ (v : P) (a : H v), a ∈ K v →
      ∀ w : P, RestrictedProduct.mulSingle K v a w ∈ K w := by
    intro v a ha w
    by_cases hw : w = v
    · subst hw
      rw [RestrictedProduct.mulSingle_eq_same]
      exact ha
    · have h1 : RestrictedProduct.mulSingle K v a w = 1 := by
        simp [hw]
      rw [h1]
      exact (K w).one_mem
  have hshift_eval : ∀ (v : P) (t : E v),
      (let base := closure (Set.range fun x : F => inc v (algebraMap F B x))
       t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
         (x ∈ O v ∧ (x = 0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y ∈ base, y ∈ O v ∧ x = t * y) →
      ∀ (b : H v) (e : X),
        (∀ i l, dg h i ≤ dg h l → b.val.val i l = if i = l then t ^ dg e i else 0) →
        ∀ a ∈ K v,
          (ψ_inv (RestrictedProduct.mulSingle K v (b * a))).val =
            ∏ i : J, ι (shift v i).val ^ e i := by
    intro v t ht b e hb a haK
    rw [hmulSingle_mul v b a, map_mul, hψ_inv_K _ (hmulSingle_mem_K v a haK), mul_one]
    have hdeg_b : degRaw (RestrictedProduct.mulSingle K v b) =
        ∏ i : J, (Multiplicative.ofAdd fun α : Fin d0 => c_v v α i) ^ e i := by
      apply Multiplicative.toAdd.injective
      ext α
      rw [hc_v v t ht (dg h) b e hb α, toAdd_prod, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [toAdd_zpow, mul_comm]
    change ((χ (proj (degRaw (RestrictedProduct.mulSingle K v b))))⁻¹).val = _
    rw [hdeg_b, map_prod, map_prod, ← Finset.prod_inv_distrib, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, ← inv_zpow, Units.val_zpow_eq_zpow_val]
    congr 1
    simp [shift, gen_v]
  -- Step 5: Twist `f` to `f' = twistEquiv ψ f` and prove all hypotheses of `claim True`!
  let f' : A → ℂ := V4RFCC.twistEquiv ψ f
  have hf'_ne : f' ≠ 0 := fun h0 => hf_ne ((V4RFCC.twistEquiv ψ).injective (h0.trans (map_zero _).symm))
  -- Show `U' = U`!
  let U' : Set P := {v : P | qs v (j v) ∧ (∀ g ∈ (V v).inertiaSubgroup F, C g.val) ∧
    ∃ z ∈ span f', z ∉ (⊥ : Submodule ℂ (A → ℂ)) ∧
      ∀ b ∈ K v, tr (RestrictedProduct.mulSingle K v b) z - z ∈ (⊥ : Submodule ℂ (A → ℂ))}
  have hU_eq : U' = U := by
    ext v
    simp only [U', U, Set.mem_ofPred_eq, hNbot, Submodule.mem_bot, sub_eq_zero]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    constructor
    · rintro ⟨z', hz', hz'0, hz'K⟩
      rw [hspan_eq, V4RFCC.spanA_twistEquiv] at hz'
      obtain ⟨z₀, hz₀, rfl⟩ := hz'
      refine ⟨z₀, hz₀, fun h0 => hz'0 (by rw [h0, map_zero]), fun b hbK => ?_⟩
      have hb1 : ψ (RestrictedProduct.mulSingle K v b) = 1 := hψ_K _ (hmulSingle_mem_K v b hbK)
      have h1 := hz'K b hbK
      change V4RFCC.tr (RestrictedProduct.mulSingle K v b) (V4RFCC.twistEquiv ψ z₀) =
        V4RFCC.twistEquiv ψ z₀ at h1
      rw [V4RFCC.tr_twistEquiv, hb1, inv_one, Units.val_one, one_smul] at h1
      exact (V4RFCC.twistEquiv ψ).injective h1
    · rintro ⟨z₀, hz₀, hz₀0, hz₀K⟩
      refine ⟨V4RFCC.twistEquiv ψ z₀, ?_, fun h0 => hz₀0 ((V4RFCC.twistEquiv ψ).injective
        (h0.trans (map_zero _).symm)), fun b hbK => ?_⟩
      · rw [hspan_eq, V4RFCC.spanA_twistEquiv]
        exact ⟨z₀, hz₀, rfl⟩
      · have hb1 : ψ (RestrictedProduct.mulSingle K v b) = 1 := hψ_K _ (hmulSingle_mem_K v b hbK)
        change V4RFCC.tr (RestrictedProduct.mulSingle K v b) (V4RFCC.twistEquiv ψ z₀) =
          V4RFCC.twistEquiv ψ z₀
        rw [V4RFCC.tr_twistEquiv, hb1, inv_one, Units.val_one, one_smul]
        exact congrArg (V4RFCC.twistEquiv ψ) (hz₀K b hbK)
  -- Finite-order central character for `f'`!
  have hf'_fin_cent : ∃ m_ord : ℕ, 0 < m_ord ∧ ∀ a : A, (∀ b : A, Commute a b) → tr (a ^ m_ord) f' = f' := by
    let ω' : Subgroup.center A →* ℂˣ :=
      { toFun := fun a => (ψ a.val)⁻¹ * ω a
        map_one' := by simp
        map_mul' := fun a b => by
          change (ψ (a.val * b.val))⁻¹ * ω (a * b) = _
          rw [map_mul, map_mul, mul_inv_rev]
          ac_rfl }
    have hω'_loc : IsLocallyConstant ω' :=
      ((hψ_loc.comp_continuous continuous_subtype_val).comp Inv.inv).mul hω_loc
    have hω'_rat : ∀ b : Subgroup.center A, rat b.val → ω' b = 1 := fun b hb => by
      change (ψ b.val)⁻¹ * ω b = 1
      rw [hψ_rat b.val hb, hω_rat b hb, inv_one, one_mul]
    have hω'_z : ∀ t : Λ, ω' (z_c t) = 1 := fun t => by
      change (χ (deg (z_c t).val))⁻¹ * ω (z_c t) = 1
      have h1 : χ (deg (z_c t).val) = ω (z_c t) := DFunLike.congr_fun hχ_comp t
      rw [h1, inv_mul_cancel]
    have hcov_all : ∀ a : Subgroup.center A, ∃ (b c : Subgroup.center A) (t : Λ),
        rat b.val ∧ c ∈ T0 ∧ a = b * c * z_c t := by
      intro a
      obtain ⟨t, ht⟩ := hdeg_sec a
      obtain ⟨b, c, hb_rat, hc_T0, hbc⟩ := hcov_raw (a * (z_c t)⁻¹) ht
      exact ⟨b, c, t, hb_rat, hc_T0, by calc a = a * (z_c t)⁻¹ * z_c t := by group
                                             _ = b * c * z_c t := by rw [hbc]⟩
    obtain ⟨M_ord, hM_pos, hM_pow⟩ :=
      V4RFCC.finite_order_of_compact_cover ω' hω'_loc (fun b => rat b.val) hω'_rat
        z_c hω'_z T0 hT0_comp hcov_all
    refine ⟨M_ord, hM_pos, fun a ha_comm => ?_⟩
    let aC : Subgroup.center A := ⟨a, Subgroup.mem_center_iff.mpr fun b => (ha_comm b).symm⟩
    have htr_a : ∀ k_n : ℕ, tr (aC.val ^ k_n) f' = ((ω' aC) ^ k_n).val • f' := by
      intro k_n
      induction k_n with
      | zero =>
        change V4RFCC.tr (1 : A) f' = ((1 : ℂˣ).val : ℂ) • f'
        rw [V4RFCC.tr_one, Units.val_one, one_smul]
      | succ k_n ih =>
        rw [pow_succ]
        change V4RFCC.tr (aC.val ^ k_n * aC.val) f' = _
        rw [V4RFCC.tr_mul]
        have hstep : V4RFCC.tr aC.val f' = (ω' aC).val • f' := by
          change V4RFCC.tr aC.val (V4RFCC.twistEquiv ψ f) = _
          rw [V4RFCC.tr_twistEquiv, hω_act aC f (V4RFCC.mem_spanA_self f), map_smul, smul_smul]
          congr 1
        rw [hstep, V4RFCC.tr_smul]
        change (ω' aC).val • tr (aC.val ^ k_n) f' = _
        rw [ih, smul_smul, pow_succ, Units.val_mul, mul_comm]
    rw [htr_a M_ord, hM_pow aC, Units.val_one, one_smul]
  -- Apply `hClaimTrue` to `f'`, `⊥`, `fun v => shift v * z v`!
  have hwin_shift :
      let M_k := M k
      let cd_k := fun (a : M_kˣ) (i : Z) => if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
      let inertia := fun v : U => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g}
      let fr := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
        ∀ x : V v.val, (V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
      let pm := fun g : Γ => (Matrix.of fun i j => if i = τ g j then 1 else 0 : M_k)
      let Xm := fun m : ℕ => Fin m → L
      let reg := fun (m : ℕ) (y : Fin m → Γ) (f : Xm m → k) =>
        (∃ p : MvPolynomial (Fin m × Z) k, ∀ x : Xm m,
          f x = MvPolynomial.eval (fun a => cd_k (x a.1).val a.2) p) ∧
        ∀ (a : L) (x b : Xm m),
          (∀ i, (b i).val.val = a.val.val * (x i).val.val * act (y i) a.val.inv) → f b = f x
      ∃ (t : U → L) (tr_w : Γ → k),
        (∀ v : U, (t v).val.val = T u (shift v.val * z v.val)) ∧
        (∀ a ∈ W, ContinuousOn (fun x => tr_w (x * a)) gm) ∧
        (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr_w (g * a) = tr_w a) ∧
        ∀ m, ∀ y : Fin m → Γ, (∀ i, y i ∈ W) → ∃ x : Xm m,
          (∀ w : List (Fin m), w.length ≤ n ^ 2 + 2 →
            Matrix.trace ((w.map (fun i => (x i).val.val * pm (y i))).prod) = tr_w ((w.map y).prod)) ∧
          ∀ i v, y i ∈ fr v → ∀ f, reg 1 (fun _ => y i) f → f (fun _ => x i) = f (fun _ => t v) := by
    have hraw := hClaimTrue p l n r F k ι S w u D h G L d V σ τ
      hpl hn hG hMG hML hreg hopen hfix hdual hpinL hpinG hdl hsep hact hV
      j H K hj hj_int hH hK f' ⊥ bot_le
      (by simp [hf'_ne])
      (fun g hg a => by rw [Submodule.mem_bot] at hg ⊢; rw [hg]; ext x; simp)
      (fun (b : A) (hb : rat b) (x : A) => by
        change ((ψ (b * x))⁻¹).val * f (b * x) = ((ψ x)⁻¹).val * f x
        rw [map_mul, hψ_rat b hb, one_mul, hfrat b hb x])
      (fun g' hg' => by
        change g' ∈ V4RFCC.spanA f' at hg'
        rw [V4RFCC.spanA_twistEquiv] at hg'
        obtain ⟨g, hg, rfl⟩ := hg'
        refine ⟨V4RFCC.twist_isLocallyConstant ψ hψ_loc g (hsmooth_irred g hg).1, fun hg'0 => ?_⟩
        rw [Submodule.mem_bot] at hg'0
        have hg0 : g ≠ 0 := fun h0 => hg'0 (by rw [h0, map_zero])
        have hsp := (hsmooth_irred g hg).2 (by rw [hNbot]; exact hg0)
        rw [hNbot, sup_bot_eq] at hsp
        change V4RFCC.spanA g = V4RFCC.spanA f at hsp
        change V4RFCC.spanA (V4RFCC.twistEquiv ψ g) ⊔ ⊥ = V4RFCC.spanA f'
        rw [sup_bot_eq, V4RFCC.spanA_twistEquiv, V4RFCC.spanA_twistEquiv, hsp])
      (V4RFCC.twist_admissible ψ hψ_loc f hadm)
      (by rw [show {v : P | qs v (j v) ∧ (∀ g ∈ (V v).inertiaSubgroup F, C g.val) ∧
          ∃ z ∈ span f', z ∉ (⊥ : Submodule ℂ (A → ℂ)) ∧
          ∀ b ∈ K v, tr (RestrictedProduct.mulSingle K v b) z - z ∈ (⊥ : Submodule ℂ (A → ℂ))} = U from hU_eq]; exact hUfin)
      (fun v => shift v * z v)
      (fun v hv' => by
        have hv : v ∈ U := by rw [← hU_eq]; exact hv'
        obtain ⟨ht_ex, hsat_v⟩ := hsat v hv
        refine ⟨ht_ex, fun t ht => ?_⟩
        obtain ⟨hIwa, φ, hφ_norm, hHecke⟩ := hsat_v t ht
        refine ⟨hIwa, fun x => (ψ_inv (RestrictedProduct.mulSingle K v x)).val * φ x, ?_, ?_⟩
        · intro b e hb a haK
          dsimp only
          rw [hshift_eval v t ht b e hb a haK, hφ_norm b e hb a haK, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← mul_zpow, ← map_mul, ← Units.val_mul]
          rfl
        · intro b
          obtain ⟨hR_ex, hR_act⟩ := hHecke b
          refine ⟨hR_ex, fun R hR z' hz' hz'K => ?_⟩
          change z' ∈ V4RFCC.spanA f' at hz'
          rw [V4RFCC.spanA_twistEquiv] at hz'
          obtain ⟨z₀, hz₀, rfl⟩ := hz'
          have hz₀K : ∀ c ∈ K v, tr (RestrictedProduct.mulSingle K v c) z₀ - z₀ ∈ N := by
            intro c hcK
            rw [hNbot, Submodule.mem_bot, sub_eq_zero]
            have h1 := hz'K c hcK
            rw [Submodule.mem_bot, sub_eq_zero] at h1
            have hc1 : ψ (RestrictedProduct.mulSingle K v c) = 1 := hψ_K _ (hmulSingle_mem_K v c hcK)
            change V4RFCC.tr (RestrictedProduct.mulSingle K v c) (V4RFCC.twistEquiv ψ z₀) =
              V4RFCC.twistEquiv ψ z₀ at h1
            rw [V4RFCC.tr_twistEquiv, hc1, inv_one, Units.val_one, one_smul] at h1
            exact (V4RFCC.twistEquiv ψ).injective h1
          have hact0 := hR_act R hR z₀ hz₀ hz₀K
          rw [hNbot, Submodule.mem_bot, sub_eq_zero] at hact0
          rw [Submodule.mem_bot, sub_eq_zero]
          -- Every `y ∈ R` lies in `K v * b * K v`, so `ψ_inv (mulSingle K v y) = ψ_inv (mulSingle K v b)`!
          have hψ_const : ∀ y ∈ R,
              ψ_inv (RestrictedProduct.mulSingle K v y) = ψ_inv (RestrictedProduct.mulSingle K v b) := by
            intro y hyR
            have hdc := hR.1 y hyR
            rw [DoubleCoset.mem_doubleCoset] at hdc
            obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hdc
            have hk_triv : ∀ k ∈ K v, ψ_inv (RestrictedProduct.mulSingle K v k) = 1 := fun k hk =>
              hψ_inv_K _ (hmulSingle_mem_K v k hk)
            rw [hmulSingle_mul v (k₁ * b) k₂, hmulSingle_mul v k₁ b,
              map_mul, map_mul, hk_triv k₁ hk₁, hk_triv k₂ hk₂, one_mul, mul_one]
          have hL : (∑ y ∈ R, tr (RestrictedProduct.mulSingle K v y) (V4RFCC.twistEquiv ψ z₀)) =
              (ψ_inv (RestrictedProduct.mulSingle K v b)).val •
                V4RFCC.twistEquiv ψ (∑ y ∈ R, tr (RestrictedProduct.mulSingle K v y) z₀) := by
            rw [map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun y hy => ?_
            change V4RFCC.tr (RestrictedProduct.mulSingle K v y) (V4RFCC.twistEquiv ψ z₀) = _
            rw [V4RFCC.tr_twistEquiv, ← hψ_const y hy]; rfl
          have hR_sum : (∑ y ∈ R, (ψ_inv (RestrictedProduct.mulSingle K v y)).val * φ y) =
              (ψ_inv (RestrictedProduct.mulSingle K v b)).val * ∑ y ∈ R, φ y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y hy => by rw [hψ_const y hy]
          change (∑ y ∈ R, tr (RestrictedProduct.mulSingle K v y) (V4RFCC.twistEquiv ψ z₀)) =
            (∑ y ∈ R, (ψ_inv (RestrictedProduct.mulSingle K v y)).val * φ y) • V4RFCC.twistEquiv ψ z₀
          rw [hL, hact0, map_smul, hR_sum, smul_smul])
      ⟨rfl, fun b_c hb_c a ha_sep ha_ch x => by
        obtain ⟨R, hR_ne, hR_rad, hR_sum⟩ := hCusp.2 b_c hb_c a ha_sep ha_ch x
        refine ⟨R, hR_ne, hR_rad, fun z_r hz_r => ?_⟩
        -- Every `y` with `rad b_c a y` satisfies `degRaw y = 1`, hence `ψ y = 1`!
        have hψ_rad : ∀ u : A, rad b_c a u → ψ u = 1 := by
          intro u hu
          have hd1 : degRaw u = 1 := hdegRaw_unip u fun v => by
            let aE : (Matrix (Fin n) (Fin n) (E v))ˣ :=
              Units.map (RingHom.mapMatrix (LB4.inc (V v))).toMonoidHom a.val
            let : Algebra B (E v) := (LB4.inc (V v)).toAlgebra
            obtain ⟨P_E, hPE⟩ := ICv.groupE (LB4.inc (V v)) S G hG
            have haE_eqs : eqs aE := by
              intro f hf
              have h1 := (hG a.val).mp a.property f hf
              have h2 : MvPolynomial.eval₂ (Int.castRingHom (E v)) (cd aE.val aE.inv) f =
                  LB4.inc (V v) (MvPolynomial.eval₂ (Int.castRingHom B) (cd a.val.val a.val.inv) f) := by
                rw [MvPolynomial.hom_eval₂]
                congr 1
                · ext; simp
                · ext z_i
                  rcases z_i with ⟨b_i, i, l⟩
                  cases b_i <;> rfl
              rw [h2, h1, map_zero]
            let gv : (Matrix (Fin n) (Fin n) (E v))ˣ := j v * aE
            have hgv_eqs : eqs gv :=
              (hPE gv).mp (P_E.mul_mem ((hPE (j v)).mpr (hj v).1) ((hPE aE).mpr haE_eqs))
            refine ⟨gv, dg b_c, hgv_eqs, fun i l hil => ?_⟩
            have h1 : (gv.inv * (u v).val.val * gv.val) i l = (1 : Matrix (Fin n) (Fin n) (E v)) i l :=
              hu v i l hil
            exact h1.trans (Matrix.one_apply)
          change χ (proj (degRaw u)) = 1
          rw [hd1, map_one, map_one]
        have hterm : ∀ y ∈ R, f' (y * z_r * x) = ((ψ x)⁻¹).val * f (y * z_r * x) := fun y hy => by
          change ((ψ (y * z_r * x))⁻¹).val * f (y * z_r * x) = _
          rw [map_mul, map_mul, hψ_rad y (hR_rad y hy), hψ_rad z_r hz_r, one_mul, one_mul]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hR_sum z_r hz_r, mul_zero]⟩
      (fun _ => hf'_fin_cent)
    -- Transport `U'` back to `U` via `hU_eq`
    have hvU' : ∀ v : U, v.val ∈ U' := fun v => by rw [hU_eq]; exact v.property
    obtain ⟨t', tr_w, ht'_diag, htr_cont, htr_in, htr_win⟩ := hraw
    refine ⟨fun v => t' ⟨v.val, hvU' v⟩, tr_w,
      fun v => ht'_diag ⟨v.val, hvU' v⟩, htr_cont,
      fun v g hg a ha => htr_in ⟨v.val, hvU' v⟩ g hg a ha,
      fun m_w y hy => ?_⟩
    obtain ⟨x, hx_tr, hx_fr⟩ := htr_win m_w y hy
    exact ⟨x, hx_tr, fun i v hfr f_r hreg_r => hx_fr i ⟨v.val, hvU' v⟩ hfr f_r hreg_r⟩
  -- Step 6: Untwist `windows (fun v => shift v * z v)` back to `windows z` via `V4WeilTraceDegreeUntwisting`!
  let χ_inv : Λ →* ℂˣ :=
    { toFun := fun t => (χ t)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, mul_comm] }
  exact Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting
    p l n r F k ι S w u D h G L d V σ τ
    hpl hn hG hMG hML hreg hopen hfix hdual hpinL hpinG hdl hsep hact hV
    j H K hj hj_int hH hK
    U hUfin (fun v hv => ⟨hv.1, hv.2.1⟩) z ψ_inv shift
    ⟨hψ_inv_loc, hψ_inv_rat, hψ_inv_K, hψ_inv_tors,
      ⟨m, deg, χ_inv, hdeg_loc, hdeg_rat, hdeg_K, MonoidHom.ext fun _ => rfl⟩,
      fun v _ _ t ht z_loc φ hnorm b e hb a haK => by
        dsimp only
        rw [hshift_eval v t ht b e hb a haK, hnorm b e hb a haK, ← mul_assoc,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← mul_zpow, ← map_mul, ← Units.val_mul]
        rfl⟩
    hwin_shift
