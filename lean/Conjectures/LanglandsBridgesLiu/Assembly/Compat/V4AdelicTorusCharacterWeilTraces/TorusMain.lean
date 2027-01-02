-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusMain.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 6cbc5a0fe3d5fe5cbddf1fd7b57ef410a574b9901e87be719925aba49818f35c.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.WeilDegree
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusWeilTrace
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ExistenceKummer
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.TorusMatrixReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.TorusChebotarevPatch
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.TorusAssembly

namespace TorusMain

set_option maxHeartbeats 2400000 in
theorem main_proof : (by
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
  let pair:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let coord:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (coord (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let van:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,van (f*h)→ van f∨van h)∧
  (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃ d:ℕ,0 < d∧x^(p^d)=x
  let geom:={g:Γ | ∀ x,c x→ g x=x}
  let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x^(p^d)) ∨
  (∀ x,c x→ (g⁻¹) x=x^(p^d))}
∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X×X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
  (V:P→ ValuationSubring B) (σ τ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
  let deg:=fun (a:X) i=>pair (w i) a
  let pos:=D.filter fun d=>0 < pair d.1 h
  let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
  let simple:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  D=∅→ p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
  model B G w D→ model k L u (D.image Prod.swap)→
  (∀ d∈D,pair d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))→
  (∀ d,simple d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t)→
  (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀ v,(V v).comap (algebraMap F B)=v.val)→
∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈loc d v↔x.val∈loc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈loc d v)→
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,desc d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  ∀ U:Set P,Uᶜ.Finite→(∀ v∈U,qs v (j v)∧∀ g∈(V v).inertiaSubgroup F,C g.val)→
  ∀ χ:A→*ℂˣ,IsLocallyConstant χ→(∀ a,rat a→χ a=1)→
  (∀ v∈U,∀ a∈K v,χ (RestrictedProduct.mulSingle K v a)=1)→
  ∀ z:P→ J→ kˣ,(∀ v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  (∃ t,unif t)∧∀ t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i≤deg h j→
  b.val.val i j=if i=j then t^deg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
  ∀ b e,upper b e→∀ a∈K v,
  (χ (RestrictedProduct.mulSingle K v (b*a))).val=∏ i,ι (z v i).val^e i)→
  let M:=M k
  let coord:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃ a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃ a:(V v.val).decompositionSubgroup F,a.val=g∧
∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let perm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃ p:MvPolynomial (Fin m × Z) k,∀ x:X m,
  f x=MvPolynomial.eval (fun a=> coord (x a.1).val a.2) p)∧
∀ (a:L) (x b:X m),
  (∀ i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃ (t:U→ L) (tr:Γ→ k),
  (∀ v:U,(t v).val.val=T u (z v.val))∧
  (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) geom)∧
  (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
  ∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * perm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v)) := by
  classical
  intro p l n r hp hl F k _ _ _ _ _ _ _ ι
  intro I J X M pair ev T Z coord pin model B Γ P q c geom W
  intro S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
  intro hD hpl hn hG hMG hML _ hσ_open _ hgal _ _ _ _ _ hV
  intro j H K qs hj _ hH hK A rat U hUc hU_qs χ hχ_lc hχ_rat hχ_unram z hz_spec
  intro Mk coordk inertia fr perm Xm reg
  subst hD
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  -- Step 1: Inner torus equals untwisted quasi-split torus!
  have hMG_mod : TcV.Model G w := hMG
  have hML_mod : TcV.Model L u := by simp only [Finset.image_empty] at hML; exact hML
  obtain ⟨htrans, hloc_eq, hrat_eq⟩ :=
    TorusMatrixReduction.inner_torus_eq_quasisplit p n r S w G d V σ hG hMG_mod j (fun v => (hj v).1)
  have hH_qs (v : P) (g : (Matrix (Fin n) (Fin n) (E v))ˣ) : g ∈ H v ↔ eqs g ∧ g.val ∈ TorD.loc (V v) σ := by
    rw [hH v g]
    exact ⟨fun ⟨he, hl⟩ => ⟨he, (hloc_eq v g he).2.mp hl⟩, fun ⟨he, hl⟩ => ⟨he, (hloc_eq v g he).2.mpr hl⟩⟩
  have hrat_qs (x : A) : rat x ↔ ∃ y, TorD.desc σ y ∧ ∀ v i m, (x v).val.val i m = inc v (y i m) :=
    hrat_eq H K (fun v g hg => ((hH v g).mp hg).1) x
  -- Step 2: Build exact splitting field `L₀`, Galois action `a`, global function fields `(k_F, hF)` and `(K₀, h₀)`.
  obtain ⟨L₀, hL0_fd, hL0_gal, hL0_fix⟩ :=
    V4WTDU.GlobalNormCenter.exists_exact_splitting_field p n F σ hσ_open
  obtain ⟨a, ha_w, ha_pair⟩ :=
    TcV.action hMG_mod.2.2.2.1 hML_mod.2.2.2.1 (fun g => (hgal g).2.2.2.1)
  have ha_ker (g : Γ) : a g = 1 ↔ σ g = 1 :=
    TcV.kernel hMG_mod.2.2.2.1 ha_w (fun g => (hgal g).2.2.2.2) g
  have ha_L0 (g : Γ) (hg : g ∈ L₀.fixingSubgroup) : a g = 1 := (ha_ker g).mpr ((hL0_fix g).mp hg)
  have hcompat (g : Γ) : TcV.Compat (a g) (τ g⁻¹) u := fun x i => by
    simpa only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      using ha_pair g x (τ g⁻¹ i)
  have hτ_open : IsOpen (τ.ker : Set Γ) := by
    have heq : (τ.ker : Set Γ) = (σ.ker : Set Γ) := by
      ext g; exact ((hgal g).1).symm
    rw [heq]; exact hσ_open
  obtain ⟨k_F, _, _, _, hF, _, _, _⟩ := V4WTDU.GlobalNormCenter.mk_global_function_field p F F
  obtain ⟨K₀, _, _, _, h₀, d₀, hd₀_pos, hd₀_card⟩ := V4WTDU.GlobalNormCenter.mk_global_function_field p F L₀
  -- Step 3: Apply `V4TorusAdelicMatrixDescent`!
  let A' : Subgroup ((v : P) → (Fin r → ℤ) → (E v)ˣ) :=
    { carrier := {x | (∀ v, TorD.points (V v) L₀ a (x v)) ∧ Set.Finite {v | ¬ TorD.integral (V v) (x v)}}
      one_mem' := ⟨fun v => ⟨fun _ _ => (one_mul 1).symm, fun _ _ => subset_closure ⟨1, by simp⟩⟩,
        Set.finite_empty.subset fun v hv => (hv fun _ => by simp).elim⟩
      mul_mem' := fun {x y} hx hy => ⟨fun v => ⟨fun m₁ m₂ => by
          change x v (m₁ + m₂) * y v (m₁ + m₂) = (x v m₁ * y v m₁) * (x v m₂ * y v m₂)
          rw [(hx.1 v).1, (hy.1 v).1]; ac_rfl,
        fun δ m => by
          have h1 := (hx.1 v).2 δ m; have h2 := (hy.1 v).2 δ m
          exact TorusAssembly.mul_pair_mem_closure_range
            ((LB4.inc (V v)).comp L₀.val.toRingHom)
            (((LB4.inc (V v)).comp δ.val.toRingHom).comp L₀.val.toRingHom)
            (x v m).val (x v (a δ.val m)).val (y v m).val (y v (a δ.val m)).val h1 h2⟩,
        (hx.2.union hy.2).subset fun v hv => by
          by_contra hnot
          have h1 : TorD.integral (V v) (x v) := by by_contra h; exact hnot (Or.inl h)
          have h2 : TorD.integral (V v) (y v) := by by_contra h; exact hnot (Or.inr h)
          apply hv; intro m
          change Valued.v (R := E v) ((x v m).val * (y v m).val) = 1
          rw [map_mul, h1 m, h2 m, mul_one]⟩
      inv_mem' := fun {x} hx => ⟨fun v => ⟨fun m₁ m₂ => by
          change (x v (m₁ + m₂))⁻¹ = (x v m₁)⁻¹ * (x v m₂)⁻¹
          rw [(hx.1 v).1, mul_inv],
        fun δ m => by
          have h1 := (hx.1 v).2 δ m
          change ((x v m)⁻¹.val, (x v (a δ.val m))⁻¹.val) ∈ _
          rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
          exact TorusAssembly.inv_pair_mem_closure_range
            ((LB4.inc (V v)).comp L₀.val.toRingHom)
            (((LB4.inc (V v)).comp δ.val.toRingHom).comp L₀.val.toRingHom)
            (x v m).val (x v (a δ.val m)).val (x v m).ne_zero (x v (a δ.val m)).ne_zero h1⟩,
        hx.2.subset fun v hv hni => hv fun m => by
          change Valued.v (R := E v) ((x v m)⁻¹.val) = 1
          rw [Units.val_inv_eq_inv_val, map_inv₀, hni m, inv_one]⟩ }
  let H' : Subgroup A' :=
    { carrier := {x : A' | TorD.rational V L₀ a x.val}
      one_mem' := ⟨fun _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => map_one _, fun _ _ => (map_one _).symm⟩
      mul_mem' := fun {x y} ⟨bx, hbx1, hbx2, hbx3⟩ ⟨by_, hby1, hby2, hby3⟩ =>
        ⟨fun m => bx m * by_ m, fun m₁ m₂ => by dsimp only; rw [hbx1, hby1]; ac_rfl,
          fun g m => by
            change g ((bx m).val.val * (by_ m).val.val) = (bx (a g m)).val.val * (by_ (a g m)).val.val
            rw [map_mul, hbx2, hby2],
          fun v m => by
            change (x.val v m).val * (y.val v m).val = inc v ((bx m).val.val * (by_ m).val.val)
            rw [hbx3, hby3]; exact (map_mul (LB4.inc (V v)) _ _).symm⟩
      inv_mem' := fun {x} ⟨bx, hbx1, hbx2, hbx3⟩ =>
        ⟨fun m => (bx m)⁻¹, fun m₁ m₂ => by dsimp only; rw [hbx1, mul_inv],
          fun g m => by
            dsimp only
            rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
            change g (L₀.val (bx m).val⁻¹) = L₀.val (bx (a g m)).val⁻¹
            rw [map_inv₀, map_inv₀, map_inv₀]
            exact congrArg Inv.inv (hbx2 g m),
          fun v m => by
            change (x.val v m)⁻¹.val = LB4.inc (V v) (L₀.val (bx m)⁻¹.val)
            rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, hbx3]; rfl⟩ }
  obtain ⟨e, Φ, he_prop, hΦ_bij, hΦ_eval, hΦ_rat, hpolar⟩ :=
    Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent p n r F S w V σ L₀ a hn
      htrans hMG_mod.2.2.2.1 hσ_open ha_w (fun g hg => ha_L0 g ((IntermediateField.mem_fixingSubgroup_iff L₀ g).mpr fun x hx => hg ⟨x, hx⟩))
      hV H K hH_qs hK A' (fun _ => Iff.rfl) H' (fun _ => Iff.rfl)
  let Φ_eq := MulEquiv.ofBijective Φ hΦ_bij
  have hχ'_rat (x : A') (hx : x ∈ H') : χ (Φ_eq.symm x) = 1 := by
    apply hχ_rat (Φ_eq.symm x)
    refine (hrat_qs (Φ_eq.symm x)).mpr ((hΦ_rat (Φ_eq.symm x)).mpr ?_)
    have : Φ (Φ_eq.symm x) = x := Φ_eq.apply_symm_apply x
    rwa [this]
  have hχ'_open := TorusAssembly.adelic_char_open_kernel w V H K A' e
    (fun v y => (((he_prop v).2.2.2.2.1 (e v y)).mpr ⟨y, rfl⟩).1)
    (fun v => (he_prop v).2.2.2.2.2.1)
    (fun v => (he_prop v).2.2.2.2.2.2.2)
    Φ hΦ_bij hΦ_eval U χ hχ_lc hχ_unram
  -- Step 4: Build Weil section `s_sec` and TWO auxiliary places `v₁ ≠ v₂`!
  obtain ⟨s_sec, hs_res, hs_W⟩ := TorusAssembly.exists_weil_section p L₀
  obtain ⟨v1_gff, _⟩ := GL1ExistenceKummer.exists_place_not_mem p hF ∅
  obtain ⟨v2_gff, hv2_ne⟩ := GL1ExistenceKummer.exists_place_not_mem p hF {v1_gff}
  let v₁ : P := GL1NormAndReciprocity.placeEquiv hF v1_gff
  let v₂ : P := GL1NormAndReciprocity.placeEquiv hF v2_gff
  have hv12_ne : v₁ ≠ v₂ := fun heq => hv2_ne (Finset.mem_singleton.mpr ((GL1NormAndReciprocity.placeEquiv hF).injective heq).symm)
  have hunram_L0 : ∀ v ∈ U, ∀ s ∈ (V v).inertiaSubgroup F, s.val ∈ L₀.fixingSubgroup :=
    fun v hv s hs => (hL0_fix s.val).mpr ((hU_qs v hv).2 s hs)
  have hz_upper_clean : ∀ v ∈ U,
      let base := closure (Set.range fun x : F => V4WTDU.GlobalNormCenter.incV (V v) (algebraMap F B x))
      let unif := fun t : E v => t ∈ base ∧ t ≠ 0 ∧ (∀ x ∈ base,
        (x ∈ O v ∧ (x = 0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y ∈ base, y ∈ O v ∧ x = t * y)
      (∃ t, unif t) ∧ ∀ t, unif t →
        ∀ (b : H v) (e_vec : Fin r → ℤ),
          (∀ i m, b.val.val i m = if i = m then t ^ (∑ j, w i j * e_vec j) else 0) →
          (χ (RestrictedProduct.mulSingle K v b)).val = ∏ i, ι (z v i).val ^ e_vec i := by
    intro v hv
    obtain ⟨hunif_ex, hunif_all⟩ := hz_spec v hv
    refine ⟨hunif_ex, fun t ht b e_vec hb => ?_⟩
    have h1 := (hunif_all t ht).2 b e_vec (fun i m _ => hb i m) 1 (K v).one_mem
    simpa only [mul_one] using h1
  -- Construct L-parameters `(ρ₁, z₁)` for `v₁` and `(ρ₂, z₂)` for `v₂`!
  obtain ⟨M₁, hM1_fd, hM1_gal, μ₁, η₁_fin, z₁, ρ₁, hL0_M1, hη1_1, hη1_mul, hη1_fac,
      hρ1_val, hρ1_eval, hρ1_one, hρ1_mul, hρ1_cont, hρ1_unram, hρ1_frob⟩ :=
    TorusAssembly.build_cocycle_for_vstar p l n r hpl ι hF L₀ h₀ d₀ hd₀_pos hd₀_card w u L hML_mod τ a ha_L0
      hcompat s_sec hs_res hs_W V hV H K A' (fun _ => Iff.rfl) H' (fun _ => Iff.rfl)
      e (fun v => (he_prop v).2.2.2.2.2.2.2) Φ hΦ_bij hΦ_eval hpolar
      (fun v => (he_prop v).2.2.2.2.1) U hUc hunram_L0 χ hχ'_rat hχ'_open z hz_upper_clean v₁
  obtain ⟨M₂, hM2_fd, hM2_gal, μ₂, η₂_fin, z₂, ρ₂, hL0_M2, hη2_1, hη2_mul, hη2_fac,
      hρ2_val, hρ2_eval, hρ2_one, hρ2_mul, hρ2_cont, hρ2_unram, hρ2_frob⟩ :=
    TorusAssembly.build_cocycle_for_vstar p l n r hpl ι hF L₀ h₀ d₀ hd₀_pos hd₀_card w u L hML_mod τ a ha_L0
      hcompat s_sec hs_res hs_W V hV H K A' (fun _ => Iff.rfl) H' (fun _ => Iff.rfl)
      e (fun v => (he_prop v).2.2.2.2.2.2.2) Φ hΦ_bij hΦ_eval hpolar
      (fun v => (he_prop v).2.2.2.2.1) U hUc hunram_L0 χ hχ'_rat hχ'_open z hz_upper_clean v₂
  -- Step 5: Patch `(ρ₁, tr₁)` and `(ρ₂, tr₂)` via `TorusChebotarevPatch.shapiro_eval_eq_of_two_places`!
  let M_joint : IntermediateField F B := M₁ ⊔ M₂
  have : FiniteDimensional F M_joint := IntermediateField.finiteDimensional_sup M₁ M₂
  have : IsGalois F M_joint := GL1ExistenceCFT.isGalois_sup M₁ M₂
  let U₀ : Set P := U \ {v₁, v₂}
  have hU0_fin : U₀ᶜ.Finite := by
    have heq : U₀ᶜ = Uᶜ ∪ {v₁, v₂} := by ext v; simp [U₀]; tauto
    rw [heq]; exact hUc.union ((Set.finite_singleton v₁).union (Set.finite_singleton v₂))
  have hc_eq_all : ∀ g ∈ W, ∀ μ : TorusWeilTrace.DualY r, (∀ x : Fin r → ℤ, μ (a g x) = μ x) →
      TorusWeilTrace.shapiroCocycle L₀ a s_sec (fun j x => (μ₁ j) ^ (-(WeilDegree.weilDegTotal p F x)) * η₁_fin j x) g μ =
      TorusWeilTrace.shapiroCocycle L₀ a s_sec (fun j x => (μ₂ j) ^ (-(WeilDegree.weilDegTotal p F x)) * η₂_fin j x) g μ := by
    apply TorusChebotarevPatch.shapiro_eval_eq_of_two_places p r L₀ a ha_L0 s_sec hs_res hs_W V hV
      U₀ hU0_fin M_joint (hL0_M1.trans (le_sup_left : M₁ ≤ M_joint)) μ₁ μ₂ η₁_fin η₂_fin
      hη1_mul hη2_mul
      (fun j h hh => hη1_fac j h (IntermediateField.fixingSubgroup_antitone (le_sup_left : M₁ ≤ M_joint) hh))
      (fun j h hh => hη2_fac j h (IntermediateField.fixingSubgroup_antitone (le_sup_right : M₂ ≤ M_joint) hh))
      hη1_1 hη2_1
    intro v hv γ hγ μ hμ
    have hvU : v ∈ U := hv.1
    have hvne1 : v ≠ v₁ := fun h1 => hv.2 (Or.inl h1)
    have hvne2 : v ≠ v₂ := fun h2 => hv.2 (Or.inr h2)
    rw [hρ1_frob v hvU hvne1 γ hγ μ hμ, hρ2_frob v hvU hvne2 γ hγ μ hμ]
  -- Define `t` and `tr` from `ρ₁`!
  choose t_val ht_mem ht_eq using fun v : U => hML_mod.2.2.2.2.1 (z v.val)
  let t_fun : U → L := fun v => ⟨t_val v, ht_mem v⟩
  let tr₁ : Γ → k := fun g => Matrix.trace ((ρ₁ g).val.val * perm g)
  let tr₂ : Γ → k := fun g => Matrix.trace ((ρ₂ g).val.val * perm g)
  have htr_eq (g : Γ) (hg : g ∈ W) : tr₁ g = tr₂ g := by
    have hconj := TorusWeilTrace.twisted_conj_of_eval_eq hML_mod hn hcompat (hρ1_val g) (z := z₂ g)
      (fun μ hμ => by rw [hρ1_eval g hg μ, hc_eq_all g hg μ hμ, ← hρ2_eval g hg μ])
    obtain ⟨d_L, hd_L⟩ := hconj
    rw [← hρ2_val g] at hd_L
    exact TorusWeilTrace.trace_twisted_conj τ g d_L.val (ρ₁ g).val (ρ₂ g).val hd_L
  refine ⟨t_fun, tr₁, fun v => ht_eq v, ?_, ?_, ?_⟩
  · -- Continuity on `geom`-cosets!
    intro a_w haW
    exact TorusWeilTrace.trace_continuousOn_coset τ hτ_open hρ1_val (hρ1_cont a_w haW)
  · -- Inertia invariance at EVERY `v : U` (including `v₁` via `tr₁ = tr₂`!)
    intro v g ⟨s, hs, hsg⟩ a_w haW
    subst hsg
    have hτs : τ s.val = 1 := ((hgal s.val).1).mp ((hU_qs v.val v.property).2 s hs)
    have hs_geom : s.val ∈ WeilDegree.gmSubgroup p F := by
      intro x ⟨r_d, hr_pos, hxr⟩
      have hxV : x ∈ V v.val := by
        by_cases hx0 : x = 0
        · rw [hx0]; exact (V v.val).zero_mem
        · have h1 : (V v.val).valuation x ^ (p ^ r_d) = (V v.val).valuation x := by rw [← map_pow, hxr]
          have hle : (V v.val).valuation x ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact (lt_self_pow₀ hgt (one_lt_pow₀ hp.out.one_lt hr_pos.ne')).ne' h1
          exact ((V v.val).valuation_le_one_iff x).mp hle
      have hres : IsLocalRing.residue (V v.val) ⟨s.val x, (s • (⟨x, hxV⟩ : V v.val)).property⟩ =
          IsLocalRing.residue (V v.val) ⟨x, hxV⟩ := by
        have hker : MulSemiringAction.toRingAut ((V v.val).decompositionSubgroup F) (IsLocalRing.ResidueField (V v.val)) s = 1 := hs
        exact congrArg (fun f => f (IsLocalRing.residue (V v.val) ⟨x, hxV⟩)) hker
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, (V v.val).valuation_lt_one_iff] at hres
      have : CharP B p := CharP.of_ringHom_of_ne_zero (algebraMap F B) p hp.out.ne_zero
      have : ExpChar B p := ExpChar.prime hp.out
      have hpow : (s.val x - x) ^ (p ^ r_d) = s.val x - x := by
        rw [sub_pow_char_pow (R := B) (p := p) _ _ r_d, ← map_pow, hxr]
      by_contra hne_x
      have hne0 : s.val x - x ≠ 0 := sub_ne_zero.mpr hne_x
      have hpos : 0 < (V v.val).valuation (s.val x - x) := zero_lt_iff.mpr ((map_ne_zero _).mpr hne0)
      exact (pow_lt_self_of_lt_one₀ hpos hres (one_lt_pow₀ hp.out.one_lt hr_pos.ne')).ne (by rw [← map_pow, hpow])
    have hsW : s.val ∈ W := WeilDegree.gm_le_weil p F hs_geom
    have hsaW : s.val * a_w ∈ W := (WeilDegree.weilSubgroup p F).mul_mem hsW haW
    by_cases hv1 : v.val = v₁
    · have hvne2 : v.val ≠ v₂ := hv1 ▸ hv12_ne
      rw [htr_eq (s.val * a_w) hsaW, htr_eq a_w haW]
      exact TorusWeilTrace.trace_inertia_inv τ hρ2_mul hsW haW hτs (hρ2_unram v.val v.property hvne2 s hs)
    · exact TorusWeilTrace.trace_inertia_inv τ hρ1_mul hsW haW hτs (hρ1_unram v.val v.property hv1 s hs)
  · -- Word traces and `reg 1` matching at EVERY `v : U` (including `v₁` via `c₁ = c₂`!)
    intro m y hy
    refine ⟨fun i => ρ₁ (y i), ?_, ?_⟩
    · intro word _
      have hprod := TorusWeilTrace.cocycle_word_prod (W := W)
        (WeilDegree.gm_le_weil p F (WeilDegree.gmSubgroup p F).one_mem)
        (fun a_1 ha_1 a_2 ha_2 => (WeilDegree.weilSubgroup p F).mul_mem ha_1 ha_2)
        τ ρ₁ hρ1_one hρ1_mul y hy word
      exact congrArg Matrix.trace hprod
    · intro i v ⟨γ, hγ_eq, hγ_frob⟩ f ⟨_, hf_inv⟩
      have hγW : γ.val ∈ W := hγ_eq.symm ▸ hy i
      have hconj : ∃ a_L : L, (ρ₁ (y i)).val.val = a_L.val.val * (t_fun v).val.val * act (y i) a_L.val.inv := by
        rw [← hγ_eq, ht_eq v]
        apply TorusWeilTrace.twisted_conj_of_eval_eq hML_mod hn hcompat (hρ1_val γ.val)
        intro μ hμ
        rw [hρ1_eval γ.val hγW μ]
        by_cases hv1 : v.val = v₁
        · have hvne2 : v.val ≠ v₂ := hv1 ▸ hv12_ne
          rw [hc_eq_all γ.val hγW μ hμ, hρ2_frob v.val v.property hvne2 γ hγ_frob μ hμ]; rfl
        · rw [hρ1_frob v.val v.property hv1 γ hγ_frob μ hμ]; rfl
      exact TorusWeilTrace.reg1_eq_of_twisted_conj hconj f hf_inv

end TorusMain
