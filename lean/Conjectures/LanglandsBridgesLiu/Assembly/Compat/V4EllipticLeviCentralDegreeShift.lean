-- Adapted from community proof Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.
-- Source revision 33b4372d79e9d87ee3c8f186045fc2a43d5b03f6, original SHA256 4e9daff78bd41049136030fb19c7989cf4d7fd12cce73e78e4cee2e345dd8447.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.Abelianization
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4EllipticLeviCentralDegreeShift.DegreeTwist
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4EllipticLeviCentralDegreeShift.AdelicChar

theorem Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift : (by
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
  ∀ ρ:Γ→L₀,
  let U:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  let stable:= fun Y:Submodule k (I → k) =>
  ∀ g∈W,C g → ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
  (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) →
  (∀ i j,ContinuousOn (fun g => (ρ g).val.val i j) geom) →
  let elliptic:= ∃ R:Finset L₀,∀ b:L₀,
  (∀ g∈W,b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
  ∃ a∈R,b*a⁻¹∈Subgroup.center L₀∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
  (∀ v,(V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
  (∀ Y,stable Y→∃ Y',stable Y'∧IsCompl Y Y') → elliptic →
  ∃ (η:Γ→L₀) (z:Γ→J→kˣ),
  let Uη:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧η g.val=1}
  let stableη:= fun Y:Submodule k (I → k) =>
  ∀ g∈W,C g → ∀ x∈Y,(η g).val.val.mulVec x∈Y
  (∀ g∈W,∀ a∈W,(η (g*a)).val.val=(η g).val.val * act g (η a).val.val) ∧
  (∀ i j,ContinuousOn (fun g => (η g).val.val i j) geom) ∧
  let ellipticη:= ∃ R:Finset L₀,∀ b:L₀,
  (∀ g∈W,b.val.val * (η g).val.val=(η g).val.val * act g b.val.val) →
  ∃ a∈R,b*a⁻¹∈Subgroup.center L₀∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
  Uη=U ∧ (∀ Y,stableη Y→∃ Y',stableη Y'∧IsCompl Y Y') ∧ ellipticη ∧
  (∃ R:Finset L₀,∀ g∈W,C g → ∃ a∈R,η g*a⁻¹∈commutator L₀) ∧
  (∀ g∈W,(ρ g).val.val=T u (z g)*(η g).val.val ∧
    ∀ a:L₀,T u (z g)*a.val.val=a.val.val*T u (z g)) ∧
  ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let A:= RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  let rat:= fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
  let rad:= fun b (x:A) => ∀ v i j,deg b i ≤ deg b j →
    (x v).val.val i j=(1:M (E v)) i j
  (∀ v g,g∈H v ↔ cut v g) →
  (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v) →
  ∃ ψ:A→*ℂˣ, IsLocallyConstant ψ ∧ (∀ x,rat x→ψ x=1) ∧
    (∀ x:A,(∀ v,x v∈K v)→ψ x=1) ∧ (∀ b x,rad b x→ψ x=1) ∧
    ∀ v∈U,
    let fr:= fun g:(V v).decompositionSubgroup F =>
      ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
    let base:= closure (Set.range fun x:F => inc v (algebraMap F B x))
    let unif:= fun t:E v => t∈base∧t ≠ 0∧(∀ x∈base,
      (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base,y∈O v∧x=t*y)
    ∀ g,fr g→∀ t,unif t→∀ (a:H v) (e:X),
    (∀ i j,deg h i ≤ deg h j → a.val.val i j=if i=j then t ^ deg e i else 0) →
    (ψ (RestrictedProduct.mulSingle K v a)).val=∏ i,ι (z g.val i).val ^ e i) := by
  intro p l n r _ _ F k _ _ _ _ _ _ _ ι I J X M pair ev T Z coord pin model B Γ P q c_const geom W
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hDne hpl hn hG_eqs hG_md hL_md hD_h hσ_open hfix_h hgal _ _
    b c G₀ L₀ wt D₀ cut hfix_c hwt_inv _ _ hG₀_iff hL₀_iff hG₀_md hL₀_md
    ρ U stable hρ_cc hρ_cont elliptic hV hU_fin hρ_ss hρ_ell
  have hL₀_act : ∀ g : LB4.Aut F, ∀ x ∈ L₀, ∃ y ∈ L₀,
      y.val = Matrix.of fun i j => x.val (τ g⁻¹ i) (τ g⁻¹ j) := by
    intro g x hx
    have ⟨hxL, hxwt⟩ := (hL₀_iff x).mp hx
    obtain ⟨y, hyL, hyv⟩ := (hgal g).2.2.1 x hxL
    refine ⟨y, (hL₀_iff y).mpr ⟨hyL, fun i j hij => ?_⟩, hyv⟩
    rw [hyv]
    exact hxwt (τ g⁻¹ i) (τ g⁻¹ j) (by rw [hwt_inv, hwt_inv]; exact hij)
  obtain ⟨b_deg, degW, c₀, η, hb_pos, hdeg_mul, hdeg_geom, hdeg_frob, hc₀_sat, hc₀_cent,
      hρ_twist, hη_cc, hη_geom, hη_fin⟩ :=
    V4ELCDS.construct_central_degree_shift p l n r F k hpl hn w u D₀ L₀ hL₀_md V hV σ τ
      hσ_open (fun g => (hgal g).1) hG_md.2.2.2.1 (fun g => (hgal g).2.2.2.1) hL₀_act
      ρ hU_fin hρ_cc hρ_cont
  let z : LB4.Aut F → Fin r → kˣ := fun g j => c₀ j ^ degW g
  refine ⟨η, z, ?_⟩
  intro Uη stableη
  refine ⟨hη_cc, ?_, ?_⟩
  · intro i j
    exact (hρ_cont i j).congr fun g hg => by rw [hη_geom g hg]
  · intro ellipticη
    refine ⟨?_, ?_, ?_, hη_fin, hρ_twist, ?_⟩
    · ext v
      refine ⟨fun hv g hg => ?_, fun hv g hg => ?_⟩
      · have hgeom : g.val ∈ LB4.Geometric p F := LB4.inertia_geometric p (V v) g hg
        obtain ⟨h1, h2⟩ := hv g hg
        exact ⟨h1, by rw [← hη_geom g.val hgeom]; exact h2⟩
      · have hgeom : g.val ∈ LB4.Geometric p F := LB4.inertia_geometric p (V v) g hg
        obtain ⟨h1, h2⟩ := hv g hg
        exact ⟨h1, by rw [hη_geom g.val hgeom]; exact h2⟩
    · exact V4ELCDS.stable_twist_semisimple c₀ degW
        (fun g hg => (hρ_twist g hg).1)
        hc₀_cent
        (fun g _ => by
          unfold V4WTDU.T
          congr 1; funext i; congr 1
          unfold V4WTDU.ev
          rw [← Finset.prod_zpow]
          exact Finset.prod_congr rfl fun j _ => by
            dsimp only [z]; rw [← zpow_mul, ← zpow_mul, mul_comm])
        hρ_ss
    · obtain ⟨R, hR⟩ := hρ_ell
      refine ⟨R, fun b hb => hR b fun g hg => ?_⟩
      obtain ⟨hfac, hcent⟩ := hρ_twist g hg
      calc b.val.val * (ρ g).val.val
          = b.val.val * (V4WTDU.T u (z g) * (η g).val.val) := by rw [hfac]
        _ = (V4WTDU.T u (z g) * b.val.val) * (η g).val.val := by rw [← Matrix.mul_assoc, ← hcent b]
        _ = V4WTDU.T u (z g) * (b.val.val * (η g).val.val) := Matrix.mul_assoc _ _ _
        _ = V4WTDU.T u (z g) * ((η g).val.val * act g b.val.val) := by rw [hb g hg]
        _ = (V4WTDU.T u (z g) * (η g).val.val) * act g b.val.val := (Matrix.mul_assoc _ _ _).symm
        _ = (ρ g).val.val * act g b.val.val := by rw [← hfac]
    · intro H K A rat rad hH hK
      obtain ⟨ψ, hloc, hrat, hKv, hrad, hsat⟩ :=
        V4ELCDS.build_adelic_degree_character p n r F k ι S w u D₀ h c G G₀ V σ τ
          hG_eqs hG₀_iff hG₀_md hL₀_md.2.2.2.1 hσ_open (fun g => (hgal g).2.1)
          hfix_c (fun g => (hgal g).2.2.2.1) hV c₀ hc₀_sat b_deg degW hb_pos
          (fun v a ha => ⟨(hdeg_frob v a ha).2.1, (hdeg_frob v a ha).2.2⟩)
          H K hH hK
      refine ⟨ψ, hloc, hrat, hKv, hrad, ?_⟩
      intro v _ fr base unif g hg t ht a e hup
      exact hsat v g hg t ht a e hup
