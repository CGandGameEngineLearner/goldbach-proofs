-- Adapted from community proof Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.
-- Source revision da4c652d57551e422ac6a4b3a34e0672214c5ec9, original SHA256 2f193e1491686735df8c13184bf99db4cb71396ecd80fb19e7f11f1ec74bafa3.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.TracePipeline
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.CenterChar
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.PicardFinite
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.LocalExtraction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenter

namespace V4WTDU
noncomputable section

open scoped Classical
open Filter Topology SatakeData SatakeData.Reverse SatakeData.Frozen SatakeCount

/-- At a quasi-split unramified place `v` with Frobenius `g`, any `g`-fixed cocharacter `e`
and any uniformizer `t : E v` yield a diagonal element `b : H v` with entries `t ^ pr (w i) e`. -/
lemma exists_diag_in_H_local
    (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → (Fin r → ℤ)) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hG : ∀ g, g ∈ G ↔ ICv.good S g)
    (hMG : SatakeData.model G w D)
    (hopen : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hvv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (hi : ∀ a ∈ V.inertiaSubgroup F, σ a.val = 1)
    (H : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (K : Subgroup H)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ SatakeData.Frozen.locus V σ)
    (hK : ∀ x : H, x ∈ K ↔ ∀ i j,
      x.val.val i j ∈ (Valued.v (R := V.valuation.Completion)).valuationSubring ∧
      x.val.inv i j ∈ (Valued.v (R := V.valuation.Completion)).valuationSubring)
    (g : V.decompositionSubgroup F)
    (hfr : ∀ x : V,
      V.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1)
    (t : V.valuation.Completion)
    (ht :
      let base := closure (Set.range fun x : F =>
        (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion))
      let O := (Valued.v (R := V.valuation.Completion)).valuationSubring
      t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
        (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ base, y ∈ O ∧ x = t * y)
    {e : Fin r → ℤ}
    (he_fix : ∀ i, prZ (w (σ g.val i)) e = prZ (w i) e) :
    ∃ b : H, b.val.val = Matrix.diagonal fun i => t ^ prZ (w i) e := by
  let : IsDiscreteValuationRing v.val := v.property
  let : Finite (IsLocalRing.ResidueField v.val) :=
    ResearchSupport.Defs.Ramanujan.C3.FrobWork.residue_finite F (ZMod p) v
  let : CharP F p :=
    CharP.of_ringHom_of_ne_zero
      ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p))))
      p (Fact.out : p.Prime).ne_zero
  let δFrob : V.decompositionSubgroup F := g⁻¹
  obtain ⟨d_deg, α, W, θ, hcard, hq_pm, hcst, hact, hinj, hfld, hint, hlocal⟩ :=
    SatakeData.Frozen.descentProof p F v.val V n S G σ δFrob H
      hvv hopen hG hs hi hfr hH
  let q := Nat.card (IsLocalRing.ResidueField v.val)
  have hq : 1 < q := lt_of_lt_of_eq hq_pm hcard.symm
  let j := incl V
  let f := iterateFrobenius (AC (ZMod p)) p d_deg
  have kfrob (z : AC (ZMod p)) : f z = z ^ q := by
    rw [show f = iterateFrobenius (AC (ZMod p)) p d_deg from rfl, iterateFrobenius_def, ← hcard]
  let := j.toAlgebra
  obtain ⟨Q, hQ⟩ := ICv.groupE j S G hG
  obtain ⟨hmin, hmax⟩ := lang_ring W (j.comp α) θ f q hq kfrob hcst hact hinj
  have cst : ∀ c, θ (j.comp α c) = (j.comp α) (f c) := by
    intro c
    rw [RingHom.comp_apply, ← hcst, hact, PowerSeries.map_C, hcst]; rfl
  let P : PlaceData (AC (ZMod p)) (Space V) n :=
    { ρ := j.comp α, f := f, g := θ, σ := σ δFrob.val, const := cst
      A := (Subfield.closure (Set.range W)).toSubring
      O := (integers V).toSubring
      F := fieldBase V
      fixed := hfld, fieldLang := hmax, ringLang := hint.symm ▸ hmin
      S := S, Q := Q, good := hQ
      stable := fun x he =>
        (hQ _).mpr (twist_good S hG j (σ δFrob.val) (hs δFrob.val) θ x ((hQ _).mp he))
      H := H, C := K, local_mem := hlocal, compact_mem := hK }
  have hd : P.Diagonals w := P.diagonals hMG hG j
  have he_stab : StableDegree w P.σ e := by
    intro i
    change prZ (w (σ g⁻¹.val i)) e = prZ (w i) e
    have h1 := (he_fix (σ g⁻¹.val i)).symm
    have h2 : σ g.val (σ g⁻¹.val i) = i := by
      rw [← Equiv.Perm.mul_apply, ← map_mul]
      change σ (g * g⁻¹).val i = i
      rw [mul_inv_cancel]; simp
    rwa [h2] at h1
  let eIdx : Index w P.σ := ⟨e, he_stab⟩
  let t_u := asUnit (fieldBase V) ht.1 ht.2.1
  refine ⟨P.torEl hd t_u eIdx, ?_⟩
  change (P.torEl hd t_u eIdx).val.val = _
  rw [P.torEl_val hd t_u eIdx]
  change Matrix.diagonal (fun u => (upUnit P.F t_u ^ grade w eIdx.val u).val) =
    Matrix.diagonal fun i => t ^ prZ (w i) e
  ext i k'
  by_cases hik : i = k'
  · subst hik
    simp only [Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]
    rfl
  · simp [Matrix.diagonal_apply_ne _ hik]

end
end V4WTDU

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting : (by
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
  let c:=fun x:B=>∃ d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀ x,c x→ g x=x}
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
  let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀ d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))→
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)→
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀ v,(V v).comap (algebraMap F B)=v.val)→
∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,ds d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  ∀ U : Set P, Uᶜ.Finite → (∀ v∈U, qs v (j v) ∧ (∀ g∈(V v).inertiaSubgroup F,C g.val)) →
  ∀ z : P → J → kˣ,
  ∀ (ψ : A →* ℂˣ) (shift : P → J → kˣ),
    IsLocallyConstant ψ ∧ (∀ b, rat b → ψ b = 1) ∧
    (∀ a : A, (∀ v, a v ∈ K v) → ψ a = 1) ∧
    (∀ a : A, ∀ m : ℕ, 0 < m → a^m=1 → ψ a=1) ∧
    (∃ m : ℕ, let Λ := Multiplicative (Fin m → ℤ)
              ∃ (δ : A →* Λ) (χ : Λ →* ℂˣ), IsLocallyConstant δ ∧
                (∀ b, rat b → δ b = 1) ∧ (∀ b:A,(∀ v,b v∈K v) → δ b=1) ∧ ψ=χ.comp δ) ∧
    (∀ v:P, qs v (j v) → (∀ g∈(V v).inertiaSubgroup F,C g.val) →
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  ∀ t, unif t →
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  let norm := fun (z:J → kˣ) (φ:H v → ℂ) =>
    ∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val^e i) *
      (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e))
  ∀ z φ, norm z φ → norm (shift v*z)
    (fun x => (ψ (RestrictedProduct.mulSingle K v x)).val * φ x)) →
  let windows := fun (z:P → J → kˣ) =>
  let M:=M k
  let cd:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃ a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃ a:(V v.val).decompositionSubgroup F,a.val=g∧
∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃ p:MvPolynomial (Fin m × Z) k,∀ x:X m,
  f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀ (a:L) (x b:X m),
  (∀ i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃ (t:U→ L) (tr:Γ→ k),
  (∀ v:U,(t v).val.val=T u (z v.val))∧
  (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) gm)∧
  (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
  ∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v)
  windows (fun v => shift v * z v) → windows z) := by
  classical
  intro p l n r hp hl F k _ _ _ _ _ _ _ ι
  intro I J X M pr ev T Z cd pin md B Γ P q c gm W
  intro S w u D h G L d V σ τ E O inc tw sep ds lc act C eqs dg pos fix si
  intro _ hn hG hMG hML hreg hopen hfix hdual _ _ _ _ _ hV
  intro j H K qs hj _ hH hK A rat U _ hU z ψ shift
  rintro ⟨_, _, _, _, ⟨m, δ, χ, _, hδ_rat, hδ_K, hψ_eq⟩, hshift⟩ windows hwin
  -- Cast models to `SatakeData.model` and `V4WTDU.md`
  have hMG_S : SatakeData.model G w D := hMG
  have hML_S : SatakeData.model L u (D.image Prod.swap) := hML
  have hMG_V : V4WTDU.md B G w D := hMG
  have hML_V : V4WTDU.md k L u (D.image Prod.swap) := hML
  have hw_span : ∀ a : X, ∃ e : I → ℤ, ∀ j₁, a j₁ = ∑ i, e i * w i j₁ := hMG.2.2.2.1
  have hu_span : ∀ a : X, ∃ e : I → ℤ, ∀ j₁, a j₁ = ∑ i, e i * u i j₁ := hML.2.2.2.1
  have hpair_du : ∀ g : Γ, ∀ i₁ j₁, V4WTDU.prZ (w (σ g i₁)) (u (τ g j₁)) = V4WTDU.prZ (w i₁) (u j₁) :=
    fun g => (hdual g).2.2.2.1
  have hG_sym : ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i₁ j₁, y.val (σ g i₁) (σ g j₁) = x.val i₁ j₁ :=
    fun g => (hdual g).2.1
  -- Set up `R`, `P_Z`, and the bounded-denominator integral decomposition
  let R := V4WTDU.gammaAction w u hw_span hu_span σ τ hpair_du
  let P_Z := V4WTDU.projCenter w hw_span D
  obtain ⟨M_den, hM_pos, hM_raw⟩ :=
    V4WTDU.orth_split_coroot_center hMG_S hu_span σ τ hpair_du hG_sym
  have hspan_eq :
      Submodule.span ℚ ((fun d₀ : X × X => fun j₁ : J => (d₀.2 j₁ : ℚ)) '' (D : Set (X × X))) =
        V4WTDU.VCoroot D := by
    unfold V4WTDU.VCoroot
    congr 1
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨b, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨⟨a, b'⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact ⟨(a, b'), hab, rfl⟩
  -- Helper: at `v ∈ U`, `H v` matches `SatakeData.Frozen.locus (V v) σ`
  have hH_loc (v : P) (hv : v ∈ U) :
      ∀ x, x ∈ H v ↔ ICv.good S x ∧ x.val ∈ SatakeData.Frozen.locus (V v) σ := by
    have hlc_eq : lc (fun _ => 1) v = SatakeData.Frozen.locus (V v) σ :=
      V4WTDU.lc_one_eq_locus G (V v) σ
    intro x
    rw [hH v x]
    constructor
    · rintro ⟨hx, hlc⟩
      refine ⟨hx, ?_⟩
      have h1 := ((hU v hv).1.2 x hx).mp hlc
      rwa [hlc_eq] at h1
    · rintro ⟨hx, hlc⟩
      refine ⟨hx, ?_⟩
      rw [← hlc_eq] at hlc
      exact ((hU v hv).1.2 x hx).mpr hlc
  -- Step 1–4: Construct the central Weil 1-cocycle `η : Γ → L`
  obtain ⟨η, hη_cent, hη_coc, hη_gm, hU_sub, hη_match⟩ :=
    V4WTDU.construct_central_weil_cocycle p l n r F k ι S w u D G L d V σ τ j H K U z shift m ψ δ χ
      hG hw_span hMG.2.2.2.2.1 hu_span hML.2.2.2.2.1 hopen
      (fun g => (hdual g).2.2.2.1) hV (fun v => (hj v).1) hH hK
      (fun v hv => (hU v hv).2) hδ_rat hδ_K hψ_eq
      -- Modular Hypothesis 1 (`h_picard`):
      (fun k₀ L₀ _ _ _ _ h₀ φ hp hi => V4WTDU.idele_hom_factors_through_degree h₀ φ hp hi)
      -- Modular Hypothesis 2 (`h_center_G`):
      ⟨fun e he v s g hg => by
        let incHom : B →+* E v :=
          (UniformSpace.Completion.coeRingHom (α := WithVal (V v).valuation)).comp
            (WithVal.equiv (V v).valuation).symm.toRingHom
        exact V4WTDU.central_torus_commute_of_eqs n r B (E v) incHom S G w D hG hMG_V e he s g hg,
       fun e he s g hg => by
        have h_ev : ∀ d₀ ∈ D, V4WTDU.ev (fun j₁ => s ^ e j₁) d₀.1 = 1 := by
          intro d₀ hd₀
          change (∏ j₁, (s ^ e j₁) ^ d₀.1 j₁) = 1
          simp only [← zpow_mul]
          have hprod : ∀ (s₀ : Finset J) (f : J → ℤ), (∏ j₁ ∈ s₀, s ^ f j₁) = s ^ (∑ j₁ ∈ s₀, f j₁) := by
            intro s₀ f
            induction s₀ using Finset.induction_on with
            | empty => simp
            | @insert a s₀ ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
          rw [hprod]
          have hsum : (∑ j₁ : J, e j₁ * d₀.1 j₁) = 0 := by
            have := he d₀ hd₀
            simpa [mul_comm] using this
          rw [hsum, zpow_zero]
        exact V4WTDU.central_torus_of_eval_roots_eq_one n r B G w D hMG_V (fun j₁ => s ^ e j₁) h_ev g hg⟩
      -- Modular Hypothesis 3 (`h_center_L`):
      (fun c₀ hc₀ x => by
        have h_ev : ∀ d₀ ∈ D.image Prod.swap, V4WTDU.ev c₀ d₀.1 = 1 := by
          intro d₀ hd₀
          obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hd₀
          exact hc₀ d₁ hd₁
        exact V4WTDU.central_torus_of_eval_roots_eq_one n r k L u (D.image Prod.swap) hML_V c₀ h_ev x.val x.property)
      -- Modular Hypothesis 4 (`h_local_extract`):
      ⟨R, P_Z, M_den,
        fun g i e => V4WTDU.gammaAction_spec w u hw_span hu_span σ τ hpair_du g e i,
        fun x d₀ hd₀ => V4WTDU.projCenter_mem_center hMG_S x d₀ hd₀,
        fun x hx => V4WTDU.projCenter_eq_self_of_mem_center hMG_S hx,
        fun d₀ hd₀ => V4WTDU.projCenter_eq_zero_of_mem_coroot w hw_span D
          (Submodule.subset_span ⟨d₀.2, Finset.mem_image_of_mem _ hd₀, rfl⟩),
        fun g e => by
          have h1 := V4WTDU.projCenter_comm_gamma hMG_S hu_span σ τ hpair_du hG_sym g (V4WTDU.toRat e)
          have h2 := V4WTDU.gammaActionQ_toRat w u hw_span hu_span σ τ hpair_du g e
          rw [h2] at h1
          funext j₁
          have h3 := congrFun h1 j₁
          change P_Z (fun j₁ => (R g e j₁ : ℚ)) j₁ =
            (V4WTDU.gammaActionQ w u hw_span hu_span σ τ hpair_du g (P_Z (V4WTDU.toRat e))) j₁ at h3
          rw [h3]
          let y := P_Z (V4WTDU.toRat e)
          have hy_sum : y = ∑ k₁ : J, y k₁ • Pi.single k₁ (1 : ℚ) := by
            funext a; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [show P_Z (V4WTDU.toRat e) = y from rfl, hy_sum, map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          have hsingle : V4WTDU.toRat (Pi.single k₁ (1 : ℤ)) = Pi.single k₁ (1 : ℚ) := by
            funext a; by_cases ha : a = k₁ <;> simp [V4WTDU.toRat, ha]
          have hgk := congrFun (V4WTDU.gammaActionQ_toRat w u hw_span hu_span σ τ hpair_du g (Pi.single k₁ 1)) j₁
          rw [hsingle] at hgk
          rw [hgk]
          change y k₁ * ((R g (Pi.single k₁ 1)) j₁ : ℚ) = ((R g (Pi.single k₁ 1)) j₁ : ℚ) * y k₁
          ring,
        hM_pos,
        fun e => by
          obtain ⟨e_c, e_z, hsum, hz_orth, hc_cor, _⟩ := hM_raw e
          refine ⟨e_c, e_z, ?_, ?_, ?_⟩
          · exact_mod_cast hsum
          · have hq_sum : (M_den : ℚ) • V4WTDU.toRat e = V4WTDU.toRat e_c + V4WTDU.toRat e_z := by
              funext j₁
              have h1 := congrFun hsum j₁
              change M_den * e j₁ = e_c j₁ + e_z j₁ at h1
              have h2 := congrArg (Int.cast (R := ℚ)) h1
              simpa [V4WTDU.toRat] using h2
            have hpz : P_Z (V4WTDU.toRat e_z) = V4WTDU.toRat e_z :=
              V4WTDU.projCenter_eq_self_of_mem_center hMG_S (fun d₀ hd₀ => by
                change ∑ j₁, (d₀.1 j₁ : ℚ) * (e_z j₁ : ℚ) = 0
                exact_mod_cast hz_orth d₀ hd₀)
            have hp_app := congrArg P_Z hq_sum
            rw [map_smul, map_add, V4WTDU.projCenter_eq_zero_of_mem_coroot w hw_span D hc_cor,
              zero_add, hpz] at hp_app
            exact hp_app.symm
          · rwa [hspan_eq],
        fun v g hg e he_fix t ht => by
          obtain ⟨aD, rfl, ha_frob⟩ := hg
          have he_fix' : ∀ i, V4WTDU.prZ (w (σ aD.val i)) e = V4WTDU.prZ (w i) e :=
            (V4WTDU.gammaAction_fix_iff w u hw_span hu_span σ τ hpair_du aD.val e).mp he_fix
          obtain ⟨b, hb_mat⟩ := V4WTDU.exists_diag_in_H_local p n r F S w D G v.val (V v.val) σ
            hG hMG_S hopen hG_sym (hV v.val) (hU v.val v.property).2 (H v.val) (K v.val)
            (hH_loc v.val v.property) (hK v.val) aD ha_frob t ht he_fix'
          have h1_base : (1 : E v.val) ∈ closure (Set.range fun x : F => inc v.val (algebraMap F B x)) :=
            subset_closure ⟨1, by simp [inc]⟩
          have hq_pos : 0 < q v.val := by
            have : IsDiscreteValuationRing v.val.val := v.val.property
            have : Finite (IsLocalRing.ResidueField v.val.val) :=
              ResearchSupport.Defs.Ramanujan.C3.FrobWork.residue_finite F (ZMod p) v.val
            exact Nat.card_pos
          have hψ_eval := V4WTDU.shift_eval_eq_psi_diag ι (O v.val) w D h hw_span
            (H v.val) (K v.val) (hK v.val)
            (closure (Set.range fun x : F => inc v.val (algebraMap F B x))) h1_base
            (q v.val) hq_pos t ht
            (fun x => (ψ (RestrictedProduct.mulSingle K v.val x)).val) (shift v.val)
            (hshift v.val (hU v.val v.property).1 (hU v.val v.property).2 t ht)
            hb_mat
          exact ⟨b, hb_mat, hψ_eval⟩,
        fun v g hg e he_fix he_cor t ht b hb_mat => by
          obtain ⟨aD, rfl, ha_frob⟩ := hg
          have he_fix' : ∀ i, V4WTDU.prZ (w (σ aD.val i)) e = V4WTDU.prZ (w i) e :=
            (V4WTDU.gammaAction_fix_iff w u hw_span hu_span σ τ hpair_du aD.val e).mp he_fix
          have he_cor' : V4WTDU.toRat e ∈ V4WTDU.VCoroot D := by rwa [← hspan_eq]
          let δ_v : H v.val →* Multiplicative (Fin m → ℤ) :=
            { toFun := fun x => δ (RestrictedProduct.mulSingle K v.val x)
              map_one' := by
                have h1 : RestrictedProduct.mulSingle K v.val (1 : H v.val) = 1 := by
                  apply RestrictedProduct.ext
                  intro v'
                  by_cases hvv' : v' = v.val
                  · subst hvv'; simp
                  · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hvv']
                rw [h1, map_one]
              map_mul' := fun x y => by
                have hm : RestrictedProduct.mulSingle K v.val (x * y) =
                    RestrictedProduct.mulSingle K v.val x *
                    RestrictedProduct.mulSingle K v.val y := by
                  apply RestrictedProduct.ext
                  intro v'
                  rw [RestrictedProduct.mul_apply]
                  by_cases hvv' : v' = v.val
                  · subst hvv'; simp
                  · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hvv']
                rw [hm, map_mul] }
          have hδ_vK : ∀ x ∈ K v.val, δ_v x = 1 := by
            intro x hx
            apply hδ_K
            intro v'
            by_cases hvv' : v' = v.val
            · subst hvv'; rw [RestrictedProduct.mulSingle_eq_same]; exact hx
            · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hvv']; exact (K v').one_mem
          exact V4WTDU.delta_coroot_eq_one p n r F k S w u D h G L v.val (V v.val) σ τ
            hG hMG_S hML_S hreg hopen hfix hG_sym hpair_du (hV v.val) (hU v.val v.property).2
            (H v.val) (K v.val) (hH_loc v.val v.property) (hK v.val) aD ha_frob t ht
            δ_v hδ_vK he_fix' he_cor' hb_mat⟩
  -- Step 5: Apply the Trace & Reconstruction untwisting pipeline!
  have hτ_open : IsOpen (τ.ker : Set Γ) := by
    have heq : (τ.ker : Set Γ) = (σ.ker : Set Γ) := by
      ext g
      change τ g = 1 ↔ σ g = 1
      exact (hdual g).1.symm
    rwa [heq]
  exact V4WTDU.trace_pipeline_untwist p l n r F k u L τ U
    (fun v => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g})
    (fun v => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
      ∀ x : V v.val, (V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1})
    (fun v => z v.val) (fun v => shift v.val) η
    hn
    (fun f₁ f₂ hmul => (hML.1 f₁ f₂ (fun g hg => hmul ⟨g, hg⟩)).imp
      (fun h x => h x.val x.property) (fun h x => h x.val x.property))
    (fun x hx => hML.2.1 x (fun f hf => hx f (fun y => hf y.val y.property)))
    hML.2.2.1
    hML.2.2.2.2.1
    (fun g x => by
      obtain ⟨y, hy, hyval⟩ := (hdual g).2.2.1 x.val x.property
      exact ⟨⟨y, hy⟩, hyval⟩)
    hτ_open
    (fun v => (hU_sub v).1)
    (fun v => (hU_sub v).2)
    (fun v g hg => by
      rcases hg with ⟨a, ha, rfl⟩
      exact (hdual a.val).1.mp ((hU v.val v.property).2 a ha))
    hη_cent hη_coc hη_gm hη_match hwin
